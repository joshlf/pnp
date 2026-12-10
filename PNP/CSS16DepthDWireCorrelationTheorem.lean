/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CSS16Depth2AndABFRCore
import PNP.TC0WireVsGateFrontierAtlas

/-!
# CSS '16 Section 4.1: Superlinear `n^{1 + 64^{-(2d-1)}}` Depth-`d` `TC^0` Wire Correlation Bounds

This module formalizes Section 4.1 (`Fact 4.2`, `Proposition 4.3`, and `Theorem 4.4`) of Ruiwen
Chen, Rahul Santhanam, and Srikanth Srinivasan, *Average-Case Lower Bounds and Satisfiability
Algorithms for Small Threshold Circuits* (*CCC 2016*, LIPIcs Vol. 50, pp. 1:1–1:35,
`https://doi.org/10.4230/LIPIcs.CCC.2016.1`; ECCC `TR15-191`), and bridges `ThresholdCircuit n d`
to the integer-weight DAG model `PNP.ThresholdGateRestrictionCore.Circuit` and the `S_5` word
problem (`PNP.TC0WireVsGateFrontierAtlas.ComputesS5Word`) with zero black-boxes and zero `Spec`
wrappers.

## Main Results

1. **Bounded-Read Elimination (`Fact 4.2`), Co-Occurrence Independent Set (`Proposition 4.3`),
   and 1-Variable Gate Collapse (`Section 1`):**
   - `css16_fact_4_2_wire_to_bounded_reads`: restricting at most `n / 2` variables leaves a subset
     `I1` of size `≥ n - n / 2` on which every input variable has `C.varReads i ≤ 2 c`.
   - `css16_proposition_4_3_small_fanin_indep_set`: for any read-`K` family of `LTFGate N`s of
     fan-in at most `T` (`K, T ≥ 1`), greedy co-occurrence elimination produces `S : Finset (Fin N)`
     with `N ≤ S.card * (K * T)` such that every gate depends on at most one variable in `S`.
   - `exists_inputLit_of_fanIn_le_one`: every `LTFGate m` of fan-in at most `1` computes an
     `InputLit m`, enabling exact depth collapse via `collapseBottom`.
2. **Depth-`d` Superlinear Wire-Complexity `Parity_n` Correlation Lower Bound (`Section 2`,
   `Theorem 4.4`):**
   - Sets explicit base `B = 64`, `css16WireExp d = 64^{-(2d - 1)}` (`δ_d = 64 ε_d`), accompanied
     by `css16_thm_4_4_b16_sqrt_q_too_slow` explaining why `B ≤ 16` fails `√q ≪ n^{-ε_d}`.
   - Proves **`Theorem 4.4` (`css16_theorem_4_4_depth_d_wire_parity`)** by induction on `d ≥ 1`
     with universal depth-independent constant `6`: for every `d ≥ 1`, there is an explicit `N_0`
     such that for all `n ≥ N_0` and every `C : ThresholdCircuit n d` with
     `(C.wireCount : ℝ) ≤ n^{1 + 64^{-(2d - 1)}}`,
     `boolCorr C.eval parityBool ≤ 6 · n^{-64^{-(2d - 1)}}`.
3. **Unconditional `ThresholdGateRestrictionCore` and `S_5` Word-Problem Wire Lower Bounds
   (`Section 3`):**
   - Compiles any `PNP.ThresholdGateRestrictionCore.Circuit n` of depth `≤ d` into an equivalent
     `ThresholdCircuit n d` with `gateCount ≤ C.size` and `wireCount ≤ C.wires`
     (`compileTGRCircuit_spec`).
   - Derives unconditional average-case `Parity_n` correlation bounds (`css16_tgr_depth_d_parity_corr`,
     `css16_tgr_depth2_parity_corr`) and unconditional worst-case superlinear wire lower bounds for
     `PARITY_n` (`css16_unconditional_parity_superlinear_wire_lb`) and the `S_5` word problem
     (`css16_unconditional_s5_word_superlinear_wire_lb`), removing `IPSLayerCollapse`.

## References

- Ruiwen Chen, Rahul Santhanam, and Srikanth Srinivasan (2016), *Average-Case Lower Bounds and
  Satisfiability Algorithms for Small Threshold Circuits*, *CCC 2016*, LIPIcs Vol. 50, pp. 1:1–1:35
  (`https://doi.org/10.4230/LIPIcs.CCC.2016.1`).
- Russell Impagliazzo, Ramamohan Paturi, and Michael E. Saks (1997), *Size-depth tradeoffs for
  threshold circuits*, *SIAM J. Comput.* 26(3):693–707 (`https://doi.org/10.1137/S0097539792282965`).
-/

set_option autoImplicit false

namespace PNP.CSS16DepthDWireCorrelationTheorem

open scoped BigOperators
open Classical
open Finset
open PNP.KOS04PeresHalfspaceNoiseCore
open PNP.CSS16ThresholdNoiseCore
open PNP.CSS16LTFRegularAntiConcCore
open PNP.CSS16Depth2AndABFRCore

/-! ## Section 1: `Fact 4.2`, `Proposition 4.3`, and 1-Variable Gate Collapse -/

/-- **CSS '16 `Fact 4.2` (`css16_fact_4_2_wire_to_bounded_reads`):**
For any read-count vector `reads : Fin n → ℕ` and `0 ≤ c` with `∑_i (reads i : ℝ) ≤ c · n`, the
subset `I = { i : Fin n | (reads i : ℝ) ≤ 2 c }` eliminates at most `n / 2` variables
(`n - n / 2 ≤ I.card`) and bounds every surviving variable's read count by `2 c`. -/
theorem css16_fact_4_2_wire_to_bounded_reads {n : ℕ} (reads : Fin n → ℕ) {c : ℝ}
    (hc : 0 ≤ c) (hsum : (∑ i : Fin n, (reads i : ℝ)) ≤ c * (n : ℝ)) :
    ∃ I : Finset (Fin n),
      n - n / 2 ≤ I.card ∧ ∀ i ∈ I, (reads i : ℝ) ≤ 2 * c := by
  let I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (reads i : ℝ) ≤ 2 * c)
  let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ¬ ((reads i : ℝ) ≤ 2 * c))
  have hpart : I.card + B.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => (reads i : ℝ) ≤ 2 * c)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hB_half : B.card ≤ n / 2 := by
    by_cases hB : B.Nonempty
    · by_cases hc0 : c = 0
      · subst hc0
        obtain ⟨i0, hi0⟩ := hB
        have hgt : 0 < (reads i0 : ℝ) := by
          have hnot := (Finset.mem_filter.mp hi0).2
          linarith
        have hle_sum : (reads i0 : ℝ) ≤ ∑ i : Fin n, (reads i : ℝ) :=
          Finset.single_le_sum (f := fun i : Fin n => (reads i : ℝ))
            (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i0)
        linarith
      · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have hstrict : (B.card : ℝ) * (2 * c) < c * (n : ℝ) := by
          have h1 : ∑ _i ∈ B, (2 * c) < ∑ i ∈ B, (reads i : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hB (fun i hi => not_le.mp (Finset.mem_filter.mp hi).2)
          have h2 : ∑ i ∈ B, (reads i : ℝ) ≤ ∑ i : Fin n, (reads i : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
          simp only [Finset.sum_const, nsmul_eq_mul] at h1
          linarith
        have h2B_lt : 2 * (B.card : ℝ) < (n : ℝ) := by
          have hmul : c * (2 * (B.card : ℝ)) < c * (n : ℝ) := by linarith
          exact lt_of_mul_lt_mul_left hmul hc_pos.le
        have hnat : 2 * B.card < n := by exact_mod_cast h2B_lt
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      rw [hB, Finset.card_empty]
      exact Nat.zero_le _
  refine ⟨I, by omega, fun i hi => (Finset.mem_filter.mp hi).2⟩

/--Circuit-specialized `Fact 4.2`: for every `C : ThresholdCircuit n d` with
`(C.wireCount : ℝ) ≤ c · n` (`0 ≤ c`), there exists `I : Finset (Fin n)` with `n - n / 2 ≤ I.card`
and `∀ i ∈ I, (C.varReads i : ℝ) ≤ 2 c`. -/
theorem css16_fact_4_2_circuit {n d : ℕ} (C : ThresholdCircuit n d) {c : ℝ}
    (hc : 0 ≤ c) (hwires : (C.wireCount : ℝ) ≤ c * (n : ℝ)) :
    ∃ I : Finset (Fin n),
      n - n / 2 ≤ I.card ∧ ∀ i ∈ I, (C.varReads i : ℝ) ≤ 2 * c := by
  have hreads : (∑ i : Fin n, (C.varReads i : ℝ)) ≤ c * (n : ℝ) := by
    have h1 : (∑ i : Fin n, (C.varReads i : ℝ)) ≤ (C.wireCount : ℝ) := by
      exact_mod_cast C.sum_varReads_le_wireCount
    exact h1.trans hwires
  exact css16_fact_4_2_wire_to_bounded_reads C.varReads hc hreads

/-- Closed co-occurrence neighborhood of variable `i : Fin N` in a gate family `bot`:
`{i} ∪ ⋃_{j : i ∈ supp(bot_j)} supp(bot_j)`. -/
noncomputable def coNhbd {N m : ℕ} (bot : Fin m → LTFGate N) (i : Fin N) : Finset (Fin N) :=
  insert i ((Finset.univ.filter (fun j : Fin m => i ∈ (bot j).supp)).biUnion
    (fun j => (bot j).supp))

/-- If `i` lies in at most `K` gates (`K ≥ 1`) and every gate has fan-in at most `T` (`T ≥ 1`),
then `(coNhbd bot i).card ≤ K * T`. -/
theorem card_coNhbd_le {N m K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    (bot : Fin m → LTFGate N)
    (hread : ∀ i : Fin N, (Finset.univ.filter (fun j : Fin m => i ∈ (bot j).supp)).card ≤ K)
    (hfan : ∀ j : Fin m, (bot j).fanIn ≤ T) (i : Fin N) :
    (coNhbd bot i).card ≤ K * T := by
  let G : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => i ∈ (bot j).supp)
  have heq : coNhbd bot i = insert i (G.biUnion (fun j => (bot j).supp.erase i)) := by
    ext u
    simp only [coNhbd, G, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hui : u = i
    · subst hui
      simp
    · simp [hui]
  rw [heq]
  have h1 : (insert i (G.biUnion (fun j => (bot j).supp.erase i))).card ≤
      1 + (G.biUnion (fun j => (bot j).supp.erase i)).card := by
    have hc := Finset.card_insert_le i (G.biUnion (fun j => (bot j).supp.erase i))
    omega
  have h2 : (G.biUnion (fun j => (bot j).supp.erase i)).card ≤ K * (T - 1) := by
    calc (G.biUnion (fun j => (bot j).supp.erase i)).card
        ≤ ∑ j ∈ G, ((bot j).supp.erase i).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ G, (T - 1) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hi_mem : i ∈ (bot j).supp := (Finset.mem_filter.mp hj).2
          rw [Finset.card_erase_of_mem hi_mem]
          have hf : (bot j).supp.card ≤ T := hfan j
          omega
      _ = G.card * (T - 1) := by simp
      _ ≤ K * (T - 1) := Nat.mul_le_mul_right _ (hread i)
  have h3 : 1 + K * (T - 1) ≤ K * T := by
    have hKT : K * (T - 1) + K = K * T := by
      cases T with
      | zero => omega
      | succ T' =>
          simp only [Nat.add_sub_cancel]
          ring
    omega
  omega

/-- **CSS '16 `Proposition 4.3` (`css16_proposition_4_3_small_fanin_indep_set`):**
Let `bot : Fin m → LTFGate N` be a family of threshold gates where each variable `i : Fin N`
appears in at most `K` gates (`K ≥ 1`) and every gate `j : Fin m` has `fanIn ≤ T` (`T ≥ 1`). Then
there exists an independent variable subset `S : Finset (Fin N)` such that:
1. `N ≤ S.card * (K * T)`, and
2. For every gate `j : Fin m`, `(S ∩ (bot j).supp).card ≤ 1`. -/
theorem css16_proposition_4_3_small_fanin_indep_set {N m K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    (bot : Fin m → LTFGate N)
    (hread : ∀ i : Fin N, (Finset.univ.filter (fun j : Fin m => i ∈ (bot j).supp)).card ≤ K)
    (hfan : ∀ j : Fin m, (bot j).fanIn ≤ T) :
    ∃ S : Finset (Fin N),
      N ≤ S.card * (K * T) ∧ ∀ j : Fin m, (S ∩ (bot j).supp).card ≤ 1 := by
  -- Greedy independent-set extraction on arbitrary `rem : Finset (Fin N)`.
  have hgreedy : ∀ rem : Finset (Fin N),
      ∃ S : Finset (Fin N), S ⊆ rem ∧ rem.card ≤ S.card * (K * T) ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ j : Fin m, ¬ (u ∈ (bot j).supp ∧ v ∈ (bot j).supp)) := by
    intro rem
    induction hcard : rem.card using Nat.strong_induction_on generalizing rem with
    | h c ih =>
      subst hcard
      by_cases hne : rem.Nonempty
      · let i0 : Fin N := rem.min' hne
        have hi0_rem : i0 ∈ rem := Finset.min'_mem rem hne
        let rem' : Finset (Fin N) := rem \ coNhbd bot i0
        have hi0_nhbd : i0 ∈ coNhbd bot i0 := Finset.mem_insert_self i0 _
        have hrem'_lt : rem'.card < rem.card := by
          refine Finset.card_lt_card ⟨Finset.sdiff_subset, ?_⟩
          intro hsub
          have hmem : i0 ∈ rem' := hsub hi0_rem
          exact (Finset.mem_sdiff.mp hmem).2 hi0_nhbd
        obtain ⟨S', hS'_sub, hS'_card, hS'_indep⟩ := ih rem'.card hrem'_lt rem' rfl
        have hi0_notS' : i0 ∉ S' :=
          fun hmem => (Finset.mem_sdiff.mp (hS'_sub hmem)).2 hi0_nhbd
        refine ⟨insert i0 S', ?_, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hi0_rem
          · exact Finset.sdiff_subset (hS'_sub hu')
        · rw [Finset.card_insert_of_notMem hi0_notS', Nat.add_mul, one_mul]
          have hrem_le : rem.card ≤ rem'.card + (coNhbd bot i0).card := by
            have hunion : rem ⊆ rem' ∪ coNhbd bot i0 := by
              intro x hx
              by_cases hxn : x ∈ coNhbd bot i0
              · exact Finset.mem_union_right _ hxn
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxn⟩)
            exact (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
          have hc_le := card_coNhbd_le hK hT bot hread hfan i0
          omega
        · intro u hu v hv huv j ⟨hu_j, hv_j⟩
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact huv rfl
            · have hv_not : v ∉ coNhbd bot i0 := (Finset.mem_sdiff.mp (hS'_sub hv')).2
              apply hv_not
              exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hu_j⟩, hv_j⟩)
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · have hu_not : u ∉ coNhbd bot i0 := (Finset.mem_sdiff.mp (hS'_sub hu')).2
              apply hu_not
              exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv_j⟩, hu_j⟩)
            · exact hS'_indep u hu' v hv' huv j ⟨hu_j, hv_j⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨∅, Finset.Subset.refl _, by simp, fun _ hu => absurd hu (Finset.notMem_empty _)⟩
  obtain ⟨S, _, hS_card, hS_indep⟩ := hgreedy Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hS_card
  refine ⟨S, hS_card, fun j => Finset.card_le_one.mpr (fun u hu v hv => ?_)⟩
  by_contra huv
  obtain ⟨huS, hu_j⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvS, hv_j⟩ := Finset.mem_inter.mp hv
  exact hS_indep u huS v hvS huv j ⟨hu_j, hv_j⟩

/-- Every `LTFGate m` of fan-in at most `1` computes an `InputLit m` identically on `Cube m`. -/
theorem exists_inputLit_of_fanIn_le_one {m : ℕ} (φ : LTFGate m) (hfan : φ.fanIn ≤ 1) :
    ∃ l0 : InputLit m, ∀ x : Cube m, φ.eval x = l0.eval x := by
  have hcard : φ.supp.card ≤ 1 := hfan
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hemp : φ.supp = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨.const (decide (φ.θ ≤ 0)), fun x => ?_⟩
    have hw0 : ∀ i : Fin m, φ.w i = 0 := by
      intro i
      by_contra hne
      have hmem : i ∈ φ.supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty i hmem
    simp [LTFGate.eval, ltf, linForm, InputLit.eval, hw0]
  · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp h1
    have hlin : ∀ x : Cube m, linForm φ.w x = φ.w i0 * sgn (x i0) := by
      intro x
      unfold linForm
      rw [Finset.sum_eq_single i0]
      · intro i _ hne
        have hnot : i ∉ φ.supp := by
          rw [hi0, Finset.mem_singleton]
          exact hne
        have hw0 : φ.w i = 0 := by
          by_contra hw_ne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hw_ne⟩)
        rw [hw0, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ i0) hnot
    let bT : Bool := decide (φ.θ ≤ φ.w i0 * (-1))
    let bF : Bool := decide (φ.θ ≤ φ.w i0 * 1)
    let l0 : InputLit m :=
      match bT, bF with
      | true, true => .const true
      | false, false => .const false
      | true, false => .pos i0
      | false, true => .neg i0
    refine ⟨l0, fun x => ?_⟩
    have hev : φ.eval x = (if x i0 then bT else bF) := by
      unfold LTFGate.eval ltf
      rw [hlin x]
      cases hxi : x i0 <;> simp [bT, bF, sgn]
    rw [hev]
    by_cases hbT : bT = true <;> by_cases hbF : bF = true <;> by_cases hxi : x i0 = true
    all_goals
      try replace hbT : bT = false := Bool.eq_false_iff.mpr hbT
      try replace hbF : bF = false := Bool.eq_false_iff.mpr hbF
      try replace hxi : x i0 = false := Bool.eq_false_iff.mpr hxi
      simp [l0, hbT, hbF, hxi, InputLit.eval]

/-! ## Section 2: `Theorem 4.4` — Superlinear `n^{1 + 64^{-(2d-1)}}` Wire LB for All Depths `d` -/

/-- Explicit depth-`d` wire exponent `ε_d = 64^{-(2d - 1)}` (`B = 64`) of CSS '16 `Theorem 4.4`. -/
noncomputable def css16WireExp (d : ℕ) : ℝ :=
  (64 : ℝ) ^ (- ((2 * d - 1 : ℕ) : ℝ))

/-- Basic positivity and recursive `4096 ×` scaling of `css16WireExp`. -/
theorem css16WireExp_props {d : ℕ} (hd : 1 ≤ d) :
    css16WireExp 1 = 1 / 64 ∧
      css16WireExp (d + 1) = 1 / ((64 ^ (2 * d + 1) : ℕ) : ℝ) ∧
      0 < css16WireExp (d + 1) ∧
      css16WireExp (d + 1) ≤ 1 / 262144 ∧
      css16WireExp d = 4096 * css16WireExp (d + 1) := by
  have hc1 : css16WireExp 1 = 1 / 64 := by
    unfold css16WireExp
    norm_num
  have hsub1 : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
  have hc_succ : css16WireExp (d + 1) = 1 / ((64 ^ (2 * d + 1) : ℕ) : ℝ) := by
    unfold css16WireExp
    rw [hsub1, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    push_cast
    rfl
  have hpos : 0 < css16WireExp (d + 1) := by
    rw [hc_succ]
    positivity
  have hle : css16WireExp (d + 1) ≤ 1 / 262144 := by
    rw [hc_succ]
    have hpow : (262144 : ℝ) ≤ ((64 ^ (2 * d + 1) : ℕ) : ℝ) := by
      have hnat : 262144 ≤ 64 ^ (2 * d + 1) := by
        calc 262144 = 64 ^ 3 := by norm_num
          _ ≤ 64 ^ (2 * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast hnat
    exact one_div_le_one_div_of_le (by norm_num) hpow
  have hrec : css16WireExp d = 4096 * css16WireExp (d + 1) := by
    unfold css16WireExp
    have hsub_d : 2 * d + 1 = (2 * d - 1) + 2 := by omega
    rw [hsub1, hsub_d, Nat.cast_add, Nat.cast_ofNat, neg_add,
      Real.rpow_add (by norm_num : (0 : ℝ) < 64)]
    have h64_neg2 : (64 : ℝ) ^ (- (2 : ℝ)) = 1 / 4096 := by norm_num
    rw [h64_neg2]
    ring
  exact ⟨hc1, hc_succ, hpos, hle, hrec⟩

/-- **Threshold Justification Witness (`css16_thm_4_4_b16_sqrt_q_too_slow`):**
With `p = n^{-B ε_d / 2}` and `Lemma 4.1`'s `q = C · p^{1/8} = C · n^{-B ε_d / 16}`, Phase 2's
Markov tail `√q ∝ n^{-B ε_d / 32}` decays slower than `n^{-ε_d}` whenever `B ≤ 16`
(`B / 32 ≤ 1 / 2 < 1`), whereas `B = 64` achieves `B / 32 = 2 > 1` (`√q = √22 · n^{-2 ε_d}`). -/
theorem css16_thm_4_4_b16_sqrt_q_too_slow {ε : ℝ} (hε : 0 < ε) :
    (16 : ℝ) * ε / 32 < ε ∧ ε < (64 : ℝ) * ε / 32 := by
  constructor <;> linarith

/-- **CSS '16 `Theorem 4.4` (`css16_theorem_4_4_depth_d_wire_parity`):**
For every constant depth `d ≥ 1`, there exists an explicit threshold `N_0 : ℕ` (`2 ≤ N_0`) such
that for all `n ≥ N_0` and every depth-`d` arbitrary-real-weight threshold circuit
`C : ThresholdCircuit n d` with at most `n^{1 + 64^{-(2d - 1)}}` wires,
`boolCorr C.eval parityBool ≤ 6 · n^{-64^{-(2d - 1)}}`. -/
theorem css16_theorem_4_4_depth_d_wire_parity :
    ∀ d : ℕ, 1 ≤ d →
      ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ n ≥ N0, ∀ C : ThresholdCircuit n d,
        (C.wireCount : ℝ) ≤ (n : ℝ) ^ (1 + css16WireExp d) →
          boolCorr C.eval parityBool ≤ 6 * (n : ℝ) ^ (- css16WireExp d) := by
  intro d hd
  induction d with
  | zero => exact absurd hd (by omega)
  | succ d ih =>
      by_cases hd0 : d = 0
      · -- Base case `d + 1 = 1`: `depth1_hasPTFDegree_one` + `Theorem B.2` (`ABFR94`) at `N_0 = 2`.
        subst hd0
        refine ⟨2, le_refl 2, fun n hn C _hwires => ?_⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hptf := depth1_hasPTFDegree_one C
        have habfr := (css16_theorem_b_2_abfr hptf).2
        have hc1 : css16WireExp 1 = 1 / 64 := (css16WireExp_props (le_refl 1)).1
        rw [hc1]
        calc boolCorr C.eval parityBool
            ≤ (((1 : ℕ) : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) := habfr
          _ ≤ 2 / Real.sqrt (n : ℝ) := by
              have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
                Real.sqrt_le_sqrt (by linarith)
              have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
              have h2 : ((1 : ℕ) : ℝ) + 1 ≤ 2 := by norm_num
              exact div_le_div₀ (by norm_num) h2 hs_pos h1
          _ = 2 * (n : ℝ) ^ (- (1 / 2 : ℝ)) := by
              rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
          _ ≤ 2 * (n : ℝ) ^ (- (1 / 64 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) (by norm_num)
          _ ≤ 6 * (n : ℝ) ^ (- (1 / 64 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hn_pos.le _)
      · -- Inductive step `d → d + 1` with `1 ≤ d`.
        have hd1 : 1 ≤ d := by omega
        obtain ⟨N0_prev, hN0_prev2, h_ih⟩ := ih hd1
        obtain ⟨_, hε_inv, hε_pos, hε_le, hε_prev⟩ := css16WireExp_props hd1
        set ε : ℝ := css16WireExp (d + 1)
        obtain ⟨M, hM_pos, hM_eps⟩ : ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) * ε = 1 := by
          refine ⟨64 ^ (2 * d + 1), Nat.one_le_pow _ 64 (by omega), ?_⟩
          rw [hε_inv]
          exact mul_one_div_cancel (by positivity)
        clear hε_inv
        obtain ⟨N0, hN0_ge2, h80M_le, hprev_sq_le, h24M_le⟩ :
            ∃ N0 : ℕ, 2 ≤ N0 ∧ 80 ^ M ≤ N0 ∧ N0_prev ^ 2 ≤ N0 ∧ 4 * (24 * M) ^ M ≤ N0 := by
          refine ⟨max (80 ^ M) (max (N0_prev ^ 2) (4 * (24 * M) ^ M)), ?_,
            le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
            (le_max_right _ _).trans (le_max_right _ _)⟩
          have h80 : 80 ≤ 80 ^ M := by
            calc 80 = 80 ^ 1 := (pow_one 80).symm
              _ ≤ 80 ^ M := Nat.pow_le_pow_right (by omega) hM_pos
          exact (by omega : 2 ≤ 80).trans (h80.trans (le_max_left _ _))
        refine ⟨N0, hN0_ge2, fun n hn C hwires => ?_⟩
        have hn80 : 80 ≤ n := by
          have h80 : 80 ≤ 80 ^ M := by
            calc 80 = 80 ^ 1 := (pow_one 80).symm
              _ ≤ 80 ^ M := Nat.pow_le_pow_right (by omega) hM_pos
          exact (h80.trans h80M_le).trans hn
        have hn_prev_sq : N0_prev ^ 2 ≤ n := hprev_sq_le.trans hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
          have : (80 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn80
          linarith
        -- Key growth milestone: `80 ≤ n^ε`.
        have hn_eps_ge80 : (80 : ℝ) ≤ (n : ℝ) ^ ε := by
          have hpow : ((80 : ℝ) ^ M) ≤ (n : ℝ) := by
            have hnat : 80 ^ M ≤ n := h80M_le.trans hn
            exact_mod_cast hnat
          calc (80 : ℝ)
              = ((80 : ℝ) ^ M) ^ ε := by
                rw [← Real.rpow_natCast 80 M, ← Real.rpow_mul (by norm_num), hM_eps,
                  Real.rpow_one]
            _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hpow hε_pos.le
        -- Precompute exponential tail bounds using `exp_neg_le_pow_div` at integer degree `M`.
        have hexp_tail_24 : Real.exp (- (n : ℝ) ^ (4 * ε) / 24) ≤
            (1 / 2 : ℝ) * (n : ℝ) ^ (- ε) := by
          have hu_pos : 0 < (n : ℝ) ^ (4 * ε) / 24 := by positivity
          have h1 := exp_neg_le_pow_div hu_pos hM_pos
          have hneg : - ((n : ℝ) ^ (4 * ε) / 24) = - (n : ℝ) ^ (4 * ε) / 24 := by ring
          rw [hneg] at h1
          have hrew : (M : ℝ) ^ M / ((n : ℝ) ^ (4 * ε) / 24) ^ M =
              (24 * (M : ℝ)) ^ M * (n : ℝ) ^ (- (4 : ℝ)) := by
            rw [div_pow, div_div_eq_mul_div, ← mul_pow, mul_comm (M : ℝ) 24, div_eq_mul_inv,
              ← Real.rpow_natCast ((n : ℝ) ^ (4 * ε)) M, ← Real.rpow_mul hn_pos.le,
              ← Real.rpow_neg hn_pos.le]
            congr 2
            calc - (4 * ε * (M : ℝ)) = - 4 * ((M : ℝ) * ε) := by ring
              _ = - 4 := by rw [hM_eps]; ring
          rw [hrew] at h1
          have hrpow : (n : ℝ) ^ (- (4 : ℝ)) ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ (- ε) := by
            calc (n : ℝ) ^ (- (4 : ℝ))
                ≤ (n : ℝ) ^ (- 1 + (- ε)) :=
                  Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
              _ = (n : ℝ) ^ (- 1 : ℝ) * (n : ℝ) ^ (- ε) := Real.rpow_add hn_pos _ _
              _ = (n : ℝ)⁻¹ * (n : ℝ) ^ (- ε) := by rw [Real.rpow_neg_one]
          have hn_M : 4 * (24 * (M : ℝ)) ^ M ≤ (n : ℝ) := by
            have hnat : 4 * (24 * M) ^ M ≤ n := h24M_le.trans hn
            exact_mod_cast hnat
          have hcoeff : (24 * (M : ℝ)) ^ M * (n : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [mul_inv_le_iff₀ hn_pos]
            have : 0 ≤ (24 * (M : ℝ)) ^ M := by positivity
            linarith
          calc Real.exp (- (n : ℝ) ^ (4 * ε) / 24)
              ≤ (24 * (M : ℝ)) ^ M * ((n : ℝ)⁻¹ * (n : ℝ) ^ (- ε)) :=
                h1.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
            _ = ((24 * (M : ℝ)) ^ M * (n : ℝ)⁻¹) * (n : ℝ) ^ (- ε) := by ring
            _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (- ε) :=
                mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hn_pos.le _)
        have hexp_tail_n4 : (n : ℝ) * Real.exp (- (n : ℝ) ^ (4 * ε) / 4) ≤
            (1 / 2 : ℝ) * (n : ℝ) ^ (- ε) := by
          have hu_pos : 0 < (n : ℝ) ^ (4 * ε) / 4 := by positivity
          have h1 := exp_neg_le_pow_div hu_pos hM_pos
          have hneg : - ((n : ℝ) ^ (4 * ε) / 4) = - (n : ℝ) ^ (4 * ε) / 4 := by ring
          rw [hneg] at h1
          have hrew : (M : ℝ) ^ M / ((n : ℝ) ^ (4 * ε) / 4) ^ M =
              (4 * (M : ℝ)) ^ M * (n : ℝ) ^ (- (4 : ℝ)) := by
            rw [div_pow, div_div_eq_mul_div, ← mul_pow, mul_comm (M : ℝ) 4, div_eq_mul_inv,
              ← Real.rpow_natCast ((n : ℝ) ^ (4 * ε)) M, ← Real.rpow_mul hn_pos.le,
              ← Real.rpow_neg hn_pos.le]
            congr 2
            calc - (4 * ε * (M : ℝ)) = - 4 * ((M : ℝ) * ε) := by ring
              _ = - 4 := by rw [hM_eps]; ring
          rw [hrew] at h1
          have hrpow : (n : ℝ) * (n : ℝ) ^ (- (4 : ℝ)) ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ (- ε) := by
            calc (n : ℝ) * (n : ℝ) ^ (- (4 : ℝ))
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (- (4 : ℝ)) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ (- (3 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
              _ ≤ (n : ℝ) ^ (- 1 + (- ε)) :=
                  Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
              _ = (n : ℝ)⁻¹ * (n : ℝ) ^ (- ε) := by
                  rw [Real.rpow_add hn_pos, Real.rpow_neg_one]
          have hn_M : 2 * (4 * (M : ℝ)) ^ M ≤ (n : ℝ) := by
            have h4_le_24 : (4 * (M : ℝ)) ^ M ≤ (24 * (M : ℝ)) ^ M :=
              pow_le_pow_left₀ (by positivity) (by linarith) M
            have hnat : 4 * (24 * M) ^ M ≤ n := h24M_le.trans hn
            have hreal : 4 * (24 * (M : ℝ)) ^ M ≤ (n : ℝ) := by exact_mod_cast hnat
            linarith
          have hcoeff : (4 * (M : ℝ)) ^ M * (n : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [mul_inv_le_iff₀ hn_pos]
            linarith
          calc (n : ℝ) * Real.exp (- (n : ℝ) ^ (4 * ε) / 4)
              ≤ (n : ℝ) * ((4 * (M : ℝ)) ^ M * (n : ℝ) ^ (- (4 : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 hn_pos.le
            _ = (4 * (M : ℝ)) ^ M * ((n : ℝ) * (n : ℝ) ^ (- (4 : ℝ))) := by ring
            _ ≤ (4 * (M : ℝ)) ^ M * ((n : ℝ)⁻¹ * (n : ℝ) ^ (- ε)) :=
                mul_le_mul_of_nonneg_left hrpow (by positivity)
            _ = ((4 * (M : ℝ)) ^ M * (n : ℝ)⁻¹) * (n : ℝ) ^ (- ε) := by ring
            _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (- ε) :=
                mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hn_pos.le _)
        clear h80M_le hprev_sq_le h24M_le hn hN0_ge2 N0 hM_pos hM_eps M
        have hexp_tail_n2 : 2 * (n : ℝ) * Real.exp (- (n : ℝ) ^ (4 * ε) / 2) ≤
            (n : ℝ) ^ (- ε) := by
          have hle_exp : Real.exp (- (n : ℝ) ^ (4 * ε) / 2) ≤
              Real.exp (- (n : ℝ) ^ (4 * ε) / 4) := by
            refine Real.exp_le_exp.mpr ?_
            have : 0 ≤ (n : ℝ) ^ (4 * ε) := Real.rpow_nonneg hn_pos.le _
            linarith
          calc 2 * (n : ℝ) * Real.exp (- (n : ℝ) ^ (4 * ε) / 2)
              ≤ 2 * ((n : ℝ) * Real.exp (- (n : ℝ) ^ (4 * ε) / 4)) := by
                have := mul_le_mul_of_nonneg_left hle_exp (by positivity : 0 ≤ 2 * (n : ℝ))
                linarith
            _ ≤ 2 * ((1 / 2 : ℝ) * (n : ℝ) ^ (- ε)) :=
                mul_le_mul_of_nonneg_left hexp_tail_n4 (by norm_num)
            _ = (n : ℝ) ^ (- ε) := by ring
        -- Phase 1: Apply `Fact 4.2` to obtain `I1` of size `n1 ≥ n - n / 2` with reads `≤ 2 n^ε`.
        have hwires_cn : (C.wireCount : ℝ) ≤ (n : ℝ) ^ ε * (n : ℝ) := by
          calc (C.wireCount : ℝ)
              ≤ (n : ℝ) ^ (1 + ε) := hwires
            _ = (n : ℝ) ^ (ε + 1) := by ring_nf
            _ = (n : ℝ) ^ ε * (n : ℝ) ^ (1 : ℝ) := Real.rpow_add hn_pos ε 1
            _ = (n : ℝ) ^ ε * (n : ℝ) := by rw [Real.rpow_one]
        obtain ⟨I1, hI1_card, hI1_reads⟩ :=
          css16_fact_4_2_circuit C (Real.rpow_nonneg hn_pos.le ε) hwires_cn
        set n1 : ℕ := I1.card
        have hn1_ge_half : (n : ℝ) / 2 ≤ (n1 : ℝ) := by
          have hnat : n ≤ 2 * n1 := by omega
          have hreal : (n : ℝ) ≤ 2 * (n1 : ℝ) := by exact_mod_cast hnat
          linarith
        -- By `boolCorr_parity_le_avg_restrictSubcube`, bound `C.restrict I1 z1` for every `z1`.
        have hz1_bound : ∀ z1 : Cube n,
            boolCorr (C.restrict I1 z1).eval parityBool ≤ 6 * (n : ℝ) ^ (- ε) := by
          intro z1
          -- Unpack `C = .layer (m := m0) bot0 top0` so `C1 = C.restrict I1 z1 = .layer bot1 top1`.
          rcases C with _| ⟨bot0, top0⟩
          rename_i m0
          let bot1 : Fin m0 → LTFGate n1 := fun j => (bot0 j).restrict I1 z1
          let top1 : ThresholdCircuit (n1 + m0) d :=
            top0.subst (liftSubst (subcubeSubst I1 z1) m0)
          have hC1_eq : (ThresholdCircuit.layer bot0 top0).restrict I1 z1 =
              ThresholdCircuit.layer bot1 top1 := rfl
          rw [hC1_eq]
          have hbot1_wires : ∑ j : Fin m0, ((bot1 j).fanIn : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
            have hnat : ∑ j : Fin m0, (bot1 j).fanIn ≤
                (ThresholdCircuit.layer bot0 top0).wireCount := by
              have h1 : ∑ j : Fin m0, (bot1 j).fanIn ≤
                  ((ThresholdCircuit.layer bot0 top0).restrict I1 z1).wireCount :=
                Nat.le_add_right _ _
              exact h1.trans ((ThresholdCircuit.layer bot0 top0).restrict_wireCount_le I1 z1)
            exact (show (∑ j : Fin m0, ((bot1 j).fanIn : ℝ)) ≤
              ((ThresholdCircuit.layer bot0 top0).wireCount : ℝ) by
                exact_mod_cast hnat).trans hwires
          have hbot1_reads : ∀ u : Fin n1,
              ((Finset.univ.filter (fun j : Fin m0 => u ∈ (bot1 j).supp)).card : ℝ) ≤
                2 * (n : ℝ) ^ ε := by
            intro u
            let i_orig : Fin n := I1.orderEmbOfFin rfl u
            have hi_mem : i_orig ∈ I1 := (I1.orderIsoOfFin rfl u).2
            have heq_set : Finset.univ.filter (fun j : Fin m0 => u ∈ (bot1 j).supp) =
                Finset.univ.filter (fun j : Fin m0 => (bot0 j).w i_orig ≠ 0) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, LTFGate.supp, bot1]
              rw [((restrict_w_and_θ (bot0 j) I1 z1).1 u)]
            have hle_vr : (Finset.univ.filter (fun j : Fin m0 => u ∈ (bot1 j).supp)).card ≤
                (ThresholdCircuit.layer bot0 top0).varReads i_orig := by
              rw [heq_set]
              exact Nat.le_add_right _ _
            exact (show ((Finset.univ.filter (fun j : Fin m0 => u ∈ (bot1 j).supp)).card : ℝ) ≤
              ((ThresholdCircuit.layer bot0 top0).varReads i_orig : ℝ) by
                exact_mod_cast hle_vr).trans (hI1_reads i_orig hi_mem)
          -- Phase 2: Random restriction `(I2, z2) ∼ R_p^{n1}` with `p = n^{-32 ε}`.
          set p : ℝ := (n : ℝ) ^ (- 32 * ε)
          have hp_pos : 0 < p := Real.rpow_pos_of_pos hn_pos _
          have hp_le1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
          set t : ℝ := p ^ (- (1 / 16 : ℝ))
          set q : ℝ := 22 * p ^ (1 / 8 : ℝ)
          have ht_pos : 0 < t := Real.rpow_pos_of_pos hp_pos _
          have hq_pos : 0 < q := by positivity
          have ht_eq : t = (n : ℝ) ^ (2 * ε) := by
            dsimp [t, p]
            rw [← Real.rpow_mul hn_pos.le]
            congr 1
            ring
          have hq_eq : q = 22 * (n : ℝ) ^ (- 4 * ε) := by
            dsimp [q, p]
            rw [← Real.rpow_mul hn_pos.le]
            congr 2
            ring
          let L : Finset (Fin m0) :=
            Finset.univ.filter (fun j : Fin m0 => (n : ℝ) ^ (64 * ε) < ((bot1 j).fanIn : ℝ))
          have hL_card_le_n : (L.card : ℝ) ≤ (n : ℝ) := by
            have hmul : (L.card : ℝ) * (n : ℝ) ^ (64 * ε) ≤ (n : ℝ) ^ (1 + ε) := by
              calc (L.card : ℝ) * (n : ℝ) ^ (64 * ε)
                  = ∑ _j ∈ L, (n : ℝ) ^ (64 * ε) := by simp [nsmul_eq_mul]
                _ ≤ ∑ j ∈ L, ((bot1 j).fanIn : ℝ) :=
                    Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2.le)
                _ ≤ ∑ j : Fin m0, ((bot1 j).fanIn : ℝ) :=
                    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
                _ ≤ (n : ℝ) ^ (1 + ε) := hbot1_wires
            have hinv := mul_le_mul_of_nonneg_right hmul
              (Real.rpow_pos_of_pos hn_pos (- 64 * ε)).le
            have hlhs : ((L.card : ℝ) * (n : ℝ) ^ (64 * ε)) * (n : ℝ) ^ (- 64 * ε) =
                (L.card : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hn_pos]
              have hz : 64 * ε + (- 64 * ε) = 0 := by ring
              rw [hz, Real.rpow_zero, mul_one]
            rw [hlhs, ← Real.rpow_add hn_pos] at hinv
            refine hinv.trans ?_
            conv_rhs => rw [← Real.rpow_one (n : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
          let Generic : Finset (Fin n1) → Prop := fun I2 =>
            ((1 / 2 : ℝ) * (p * (n1 : ℝ)) ≤ (I2.card : ℝ)) ∧
              (∀ j ∈ L, ((I2 ∩ (bot1 j).supp).card : ℝ) ≤ 2 * (p * ((bot1 j).fanIn : ℝ)))
          let YG : Finset (Fin n1) → Cube n1 → ℝ := fun I2 z2 =>
            if Generic I2 then
              ∑ j ∈ L, if IsTBalanced ((bot1 j).restrict I2 z2) t
                then ((I2 ∩ (bot1 j).supp).card : ℝ) else 0
            else 0
          set thrY : ℝ := 2 * p * Real.sqrt q * (n : ℝ) ^ (1 + ε)
          have hthrY_pos : 0 < thrY := by positivity
          -- Bound `Pr[¬ Generic]` by `(n : ℝ) ^ (- ε)`.
          have hGen_bad :
              ∑ I2 : Finset (Fin n1), setWeight p I2 * (if ¬ Generic I2 then (1 : ℝ) else 0) ≤
                (n : ℝ) ^ (- ε) := by
            have hpt : ∀ I2 : Finset (Fin n1),
                setWeight p I2 * (if ¬ Generic I2 then (1 : ℝ) else 0) ≤
                  setWeight p I2 * (if (I2.card : ℝ) < (p * (n1 : ℝ)) / 2 then (1 : ℝ) else 0) +
                    ∑ j ∈ L, setWeight p I2 *
                      (if 2 * (p * ((bot1 j).fanIn : ℝ)) ≤ ((I2 ∩ (bot1 j).supp).card : ℝ)
                        then (1 : ℝ) else 0) := by
              intro I2
              have hsw := setWeight_nonneg hp_pos.le hp_le1 I2
              by_cases hG : Generic I2
              · have hnotG : ¬ (¬ Generic I2) := not_not.mpr hG
                rw [ite_false_of hnotG, mul_zero]
                exact add_nonneg (mul_nonneg hsw (by split_ifs <;> norm_num))
                  (Finset.sum_nonneg (fun _ _ => mul_nonneg hsw (by split_ifs <;> norm_num)))
              · rw [ite_true_of hG, mul_one]
                by_cases hcard_ok : (1 / 2 : ℝ) * (p * (n1 : ℝ)) ≤ (I2.card : ℝ)
                · have hexL : ∃ j0 ∈ L,
                      2 * (p * ((bot1 j0).fanIn : ℝ)) < ((I2 ∩ (bot1 j0).supp).card : ℝ) := by
                    by_contra hall
                    push Not at hall
                    exact hG ⟨hcard_ok, hall⟩
                  obtain ⟨j0, hj0L, hj0_gt⟩ := hexL
                  have hnn0 : 0 ≤ setWeight p I2 *
                      (if (I2.card : ℝ) < (p * (n1 : ℝ)) / 2 then (1 : ℝ) else 0) :=
                    mul_nonneg hsw (by split_ifs <;> norm_num)
                  have hle_sum : setWeight p I2 ≤ ∑ j ∈ L, setWeight p I2 *
                      (if 2 * (p * ((bot1 j).fanIn : ℝ)) ≤ ((I2 ∩ (bot1 j).supp).card : ℝ)
                        then (1 : ℝ) else 0) := by
                    calc setWeight p I2
                        = setWeight p I2 *
                            (if 2 * (p * ((bot1 j0).fanIn : ℝ)) ≤
                                ((I2 ∩ (bot1 j0).supp).card : ℝ) then (1 : ℝ) else 0) := by
                          rw [ite_true_of hj0_gt.le, mul_one]
                      _ ≤ ∑ j ∈ L, setWeight p I2 *
                            (if 2 * (p * ((bot1 j).fanIn : ℝ)) ≤
                                ((I2 ∩ (bot1 j).supp).card : ℝ) then (1 : ℝ) else 0) :=
                          Finset.single_le_sum
                            (f := fun j : Fin m0 => setWeight p I2 *
                              (if 2 * (p * ((bot1 j).fanIn : ℝ)) ≤
                                  ((I2 ∩ (bot1 j).supp).card : ℝ) then (1 : ℝ) else 0))
                            (fun _ _ => mul_nonneg hsw (by split_ifs <;> norm_num)) hj0L
                  linarith
                · have hlt : (I2.card : ℝ) < (p * (n1 : ℝ)) / 2 := by linarith
                  rw [ite_true_of hlt, mul_one]
                  have hnnS : 0 ≤ ∑ j ∈ L, setWeight p I2 *
                      (if 2 * (p * ((bot1 j).fanIn : ℝ)) ≤ ((I2 ∩ (bot1 j).supp).card : ℝ)
                        then (1 : ℝ) else 0) :=
                    Finset.sum_nonneg (fun _ _ => mul_nonneg hsw (by split_ifs <;> norm_num))
                  linarith
            have hlow_ch :
                ∑ I2 : Finset (Fin n1),
                  setWeight p I2 * (if (I2.card : ℝ) < (p * (n1 : ℝ)) / 2 then (1 : ℝ) else 0) ≤
                Real.exp (- (n : ℝ) ^ (4 * ε) / 24) := by
              refine (setWeight_card_lt_half_le hp_pos.le hp_le1 (le_refl (p * (n1 : ℝ)))).trans ?_
              refine Real.exp_le_exp.mpr ?_
              have hpn1 : (1 / 2 : ℝ) * (n : ℝ) ^ (4 * ε) ≤ p * (n1 : ℝ) := by
                calc (1 / 2 : ℝ) * (n : ℝ) ^ (4 * ε)
                    ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - 32 * ε) :=
                      mul_le_mul_of_nonneg_left
                        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (by norm_num)
                  _ = p * ((n : ℝ) / 2) := by
                      dsimp [p]
                      have h1 : (n : ℝ) ^ (1 - 32 * ε) =
                          (n : ℝ) ^ (- 32 * ε) * (n : ℝ) ^ (1 : ℝ) := by
                        rw [← Real.rpow_add hn_pos]
                        congr 1
                        ring
                      rw [h1, Real.rpow_one]
                      ring
                  _ ≤ p * (n1 : ℝ) := mul_le_mul_of_nonneg_left hn1_ge_half hp_pos.le
              linarith
            have hhigh_ch : ∀ j ∈ L,
                ∑ I2 : Finset (Fin n1), setWeight p I2 *
                  (if 2 * (p * ((bot1 j).fanIn : ℝ)) ≤ ((I2 ∩ (bot1 j).supp).card : ℝ)
                    then (1 : ℝ) else 0) ≤
                Real.exp (- (n : ℝ) ^ (4 * ε) / 4) := by
              intro j hjL
              have h1 := setWeight_card_inter_ge_two_mul_le hp_pos.le hp_le1 (bot1 j).supp
                (le_refl (p * ((bot1 j).supp.card : ℝ)))
              refine h1.trans (Real.exp_le_exp.mpr ?_)
              have hj_gt : (n : ℝ) ^ (64 * ε) ≤ ((bot1 j).supp.card : ℝ) :=
                (Finset.mem_filter.mp hjL).2.le
              have hp_fan : (n : ℝ) ^ (4 * ε) ≤ p * ((bot1 j).supp.card : ℝ) := by
                calc (n : ℝ) ^ (4 * ε)
                    ≤ (n : ℝ) ^ (32 * ε) :=
                      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
                  _ = (n : ℝ) ^ (- 32 * ε) * (n : ℝ) ^ (64 * ε) := by
                      rw [← Real.rpow_add hn_pos]
                      congr 1
                      ring
                  _ ≤ p * ((bot1 j).supp.card : ℝ) :=
                      mul_le_mul_of_nonneg_left hj_gt hp_pos.le
              linarith
            calc ∑ I2 : Finset (Fin n1), setWeight p I2 * (if ¬ Generic I2 then (1 : ℝ) else 0)
                ≤ (∑ I2 : Finset (Fin n1),
                    setWeight p I2 * (if (I2.card : ℝ) < (p * (n1 : ℝ)) / 2 then (1 : ℝ) else 0)) +
                  ∑ j ∈ L, ∑ I2 : Finset (Fin n1), setWeight p I2 *
                    (if 2 * (p * ((bot1 j).fanIn : ℝ)) ≤ ((I2 ∩ (bot1 j).supp).card : ℝ)
                      then (1 : ℝ) else 0) := by
                  refine (Finset.sum_le_sum (fun I2 _ => hpt I2)).trans (le_of_eq ?_)
                  rw [Finset.sum_add_distrib, Finset.sum_comm]
              _ ≤ Real.exp (- (n : ℝ) ^ (4 * ε) / 24) +
                    ∑ _j ∈ L, Real.exp (- (n : ℝ) ^ (4 * ε) / 4) :=
                  add_le_add hlow_ch (Finset.sum_le_sum hhigh_ch)
              _ = Real.exp (- (n : ℝ) ^ (4 * ε) / 24) +
                    (L.card : ℝ) * Real.exp (- (n : ℝ) ^ (4 * ε) / 4) := by
                  simp [nsmul_eq_mul]
              _ ≤ Real.exp (- (n : ℝ) ^ (4 * ε) / 24) +
                    (n : ℝ) * Real.exp (- (n : ℝ) ^ (4 * ε) / 4) :=
                  add_le_add (le_refl _)
                    (mul_le_mul_of_nonneg_right hL_card_le_n (Real.exp_pos _).le)
              _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (- ε) + (1 / 2 : ℝ) * (n : ℝ) ^ (- ε) :=
                  add_le_add hexp_tail_24 hexp_tail_n4
              _ = (n : ℝ) ^ (- ε) := by ring
          -- Bound `Pr[thrY < YG]` by `√q ≤ (n : ℝ) ^ (- ε)` using `Lemma 4.1`.
          have hYG_bad : expectRestrict p (fun I2 z2 => if thrY < YG I2 z2 then (1 : ℝ) else 0) ≤
              (n : ℝ) ^ (- ε) := by
            have hYG_pt : ∀ (I2 : Finset (Fin n1)) (z2 : Cube n1),
                YG I2 z2 ≤ ∑ j ∈ L, (2 * p * ((bot1 j).fanIn : ℝ)) *
                  (if IsTBalanced ((bot1 j).restrict I2 z2) t then (1 : ℝ) else 0) := by
              intro I2 z2
              dsimp [YG]
              by_cases hG : Generic I2
              · rw [ite_true_of hG]
                refine Finset.sum_le_sum (fun j hjL => ?_)
                by_cases hb : IsTBalanced ((bot1 j).restrict I2 z2) t
                · rw [ite_true_of hb, ite_true_of hb, mul_one]
                  linarith [hG.2 j hjL]
                · rw [ite_false_of hb, ite_false_of hb, mul_zero]
              · rw [ite_false_of hG]
                exact Finset.sum_nonneg (fun _ _ =>
                  mul_nonneg (by positivity) (by split_ifs <;> norm_num))
            have hexp_YG : expectRestrict p YG ≤ 2 * p * q * (n : ℝ) ^ (1 + ε) := by
              calc expectRestrict p YG
                  ≤ expectRestrict p (fun I2 z2 => ∑ j ∈ L, (2 * p * ((bot1 j).fanIn : ℝ)) *
                      (if IsTBalanced ((bot1 j).restrict I2 z2) t then (1 : ℝ) else 0)) :=
                    expectRestrict_mono hp_pos.le hp_le1 hYG_pt
                _ = ∑ j ∈ L, (2 * p * ((bot1 j).fanIn : ℝ)) *
                      expectRestrict p (fun I2 z2 =>
                        if IsTBalanced ((bot1 j).restrict I2 z2) t then (1 : ℝ) else 0) := by
                    rw [expectRestrict_finset_sum]
                    refine Finset.sum_congr rfl (fun j _ => ?_)
                    unfold expectRestrict
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl (fun I2 _ => ?_)
                    rw [← Finset.mul_sum]
                    ring
                _ ≤ ∑ j ∈ L, (2 * p * ((bot1 j).fanIn : ℝ)) * q := by
                    refine Finset.sum_le_sum (fun j _ => ?_)
                    exact mul_le_mul_of_nonneg_left
                      (css16_lemma_4_1 (bot1 j) hp_pos hp_le1) (by positivity)
                _ = (2 * p * q) * ∑ j ∈ L, ((bot1 j).fanIn : ℝ) := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl (fun _ _ => by ring)
                _ ≤ 2 * p * q * (n : ℝ) ^ (1 + ε) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    exact (Finset.sum_le_univ_sum_of_nonneg
                      (fun _ => Nat.cast_nonneg _)).trans hbot1_wires
            have hmark_pt : ∀ (I2 : Finset (Fin n1)) (z2 : Cube n1),
                thrY * (if thrY < YG I2 z2 then (1 : ℝ) else 0) ≤ YG I2 z2 := by
              intro I2 z2
              by_cases hgt : thrY < YG I2 z2
              · rw [ite_true_of hgt, mul_one]
                exact hgt.le
              · rw [ite_false_of hgt, mul_zero]
                dsimp [YG]
                split_ifs
                · exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
                · exact le_refl 0
            have hmark : thrY *
                expectRestrict p (fun I2 z2 => if thrY < YG I2 z2 then (1 : ℝ) else 0) ≤
                2 * p * q * (n : ℝ) ^ (1 + ε) := by
              have hlin : thrY *
                  expectRestrict p (fun I2 z2 => if thrY < YG I2 z2 then (1 : ℝ) else 0) =
                  expectRestrict p
                    (fun I2 z2 => thrY * (if thrY < YG I2 z2 then (1 : ℝ) else 0)) := by
                unfold expectRestrict
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun I2 _ => ?_)
                rw [← Finset.mul_sum]
                ring
              rw [hlin]
              exact (expectRestrict_mono hp_pos.le hp_le1 hmark_pt).trans hexp_YG
            have hsqrt_q_le : Real.sqrt q ≤ (n : ℝ) ^ (- ε) := by
              rw [hq_eq, Real.sqrt_mul (by norm_num)]
              have hs22 : Real.sqrt 22 ≤ 5 := by
                rw [Real.sqrt_le_iff]
                constructor <;> norm_num
              have hrp : Real.sqrt ((n : ℝ) ^ (- 4 * ε)) = (n : ℝ) ^ (- 2 * ε) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
                congr 1
                ring
              rw [hrp]
              have h5 : (5 : ℝ) ≤ (n : ℝ) ^ ε := by linarith
              have h5_inv : (5 : ℝ) * (n : ℝ) ^ (- ε) ≤ 1 := by
                have hmul := mul_le_mul_of_nonneg_right h5 (Real.rpow_pos_of_pos hn_pos (- ε)).le
                rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero] at hmul
                linarith
              calc Real.sqrt 22 * (n : ℝ) ^ (- 2 * ε)
                  ≤ 5 * (n : ℝ) ^ (- 2 * ε) :=
                    mul_le_mul_of_nonneg_right hs22 (Real.rpow_nonneg hn_pos.le _)
                _ = (5 * (n : ℝ) ^ (- ε)) * (n : ℝ) ^ (- ε) := by
                    have hsplit : (n : ℝ) ^ (- 2 * ε) = (n : ℝ) ^ (- ε) * (n : ℝ) ^ (- ε) := by
                      rw [← Real.rpow_add hn_pos]
                      congr 1
                      ring
                    rw [hsplit]
                    ring
                _ ≤ 1 * (n : ℝ) ^ (- ε) :=
                    mul_le_mul_of_nonneg_right h5_inv (Real.rpow_nonneg hn_pos.le _)
                _ = (n : ℝ) ^ (- ε) := one_mul _
            have hprob_le_sq :
                expectRestrict p (fun I2 z2 => if thrY < YG I2 z2 then (1 : ℝ) else 0) ≤
                  Real.sqrt q := by
              have hdiv := (le_div_iff₀' hthrY_pos).mpr hmark
              refine hdiv.trans (le_of_eq ?_)
              dsimp [thrY]
              have hsq : q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq_pos.le).symm
              conv_lhs => enter [1, 1, 2]; rw [hsq]
              field_simp
            exact hprob_le_sq.trans hsqrt_q_le
          -- Phase 3: Bound `((.layer bot1 top1).restrict I2 z2)` on good leaves
          -- (`Generic I2 ∧ YG I2 z2 ≤ thrY`).
          have hgood_leaf : ∀ (I2 : Finset (Fin n1)) (z2 : Cube n1),
              Generic I2 → YG I2 z2 ≤ thrY →
              boolCorr ((ThresholdCircuit.layer bot1 top1).restrict I2 z2).eval parityBool ≤
                2 * (n : ℝ) ^ (- ε) := by
            intro I2 z2 hGen hYG_le
            set n2 : ℕ := I2.card
            let bot2 : Fin m0 → LTFGate n2 := fun j => (bot1 j).restrict I2 z2
            let top2 : ThresholdCircuit (n2 + m0) d :=
              top1.subst (liftSubst (subcubeSubst I2 z2) m0)
            have hC2_eq : (ThresholdCircuit.layer bot1 top1).restrict I2 z2 =
                ThresholdCircuit.layer bot2 top2 := rfl
            rw [hC2_eq]
            -- Step 3a: Replace large `t`-imbalanced gates by `constLTFGate`.
            let bot2' : Fin m0 → LTFGate n2 := fun j =>
              if j ∈ L ∧ IsTImbalanced (bot2 j) t then
                constLTFGate n2 (imbalancedConst (bot2 j))
              else bot2 j
            let C2' : ThresholdCircuit n2 (d + 1) := .layer bot2' top2
            have hC2'_wires : C2'.wireCount ≤ (ThresholdCircuit.layer bot1 top1).wireCount := by
              have h1 : C2'.wireCount ≤ (ThresholdCircuit.layer bot2 top2).wireCount := by
                simp only [C2', ThresholdCircuit.wireCount]
                refine Nat.add_le_add_right (Finset.sum_le_sum (fun j _ => ?_)) _
                dsimp [bot2']
                split_ifs
                · rw [constLTFGate_fanIn]
                  exact Nat.zero_le _
                · exact le_refl _
              exact h1.trans ((ThresholdCircuit.layer bot1 top1).restrict_wireCount_le I2 z2)
            have hdist_2 : fracDist (ThresholdCircuit.layer bot2 top2).eval C2'.eval ≤
                (n : ℝ) * Real.exp (- (n : ℝ) ^ (4 * ε) / 2) := by
              let L_imb : Finset (Fin m0) :=
                L.filter (fun j : Fin m0 => IsTImbalanced (bot2 j) t)
              have hpt_u : ∀ u : Cube n2,
                  (if (ThresholdCircuit.layer bot2 top2).eval u = C2'.eval u
                    then (0 : ℝ) else 1) ≤
                  ∑ j ∈ L_imb,
                    (if (bot2 j).eval u = imbalancedConst (bot2 j) then (0 : ℝ) else 1) := by
                intro u
                by_cases heq_u : (ThresholdCircuit.layer bot2 top2).eval u = C2'.eval u
                · rw [ite_true_of heq_u]
                  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
                · rw [ite_false_of heq_u]
                  have hex : ∃ j ∈ L_imb, (bot2 j).eval u ≠ imbalancedConst (bot2 j) := by
                    by_contra hall
                    push Not at hall
                    apply heq_u
                    change top2.eval (Fin.addCases u (fun j => (bot2 j).eval u)) =
                      top2.eval (Fin.addCases u (fun j => (bot2' j).eval u))
                    congr 1
                    funext w
                    refine Fin.addCases (fun _ => by simp [Fin.addCases_left]) (fun j => ?_) w
                    simp only [Fin.addCases_right]
                    dsimp [bot2']
                    by_cases hj : j ∈ L ∧ IsTImbalanced (bot2 j) t
                    · rw [ite_true_of hj, constLTFGate_eval]
                      exact hall j (Finset.mem_filter.mpr hj)
                    · rw [ite_false_of hj]
                  obtain ⟨j0, hj0, hne0⟩ := hex
                  calc (1 : ℝ)
                      = (if (bot2 j0).eval u = imbalancedConst (bot2 j0) then (0 : ℝ) else 1) :=
                        (ite_false_of hne0).symm
                    _ ≤ ∑ j ∈ L_imb,
                          (if (bot2 j).eval u = imbalancedConst (bot2 j) then (0 : ℝ) else 1) :=
                        Finset.single_le_sum
                          (f := fun j : Fin m0 =>
                            if (bot2 j).eval u = imbalancedConst (bot2 j) then (0 : ℝ) else 1)
                          (fun _ _ => by split_ifs <;> norm_num) hj0
              have h2_n2_pos : (0 : ℝ) < 2 ^ n2 := by positivity
              have htsq : - t ^ 2 / 2 = - (n : ℝ) ^ (4 * ε) / 2 := by
                have hpow2 : t ^ 2 = (n : ℝ) ^ (4 * ε) := by
                  rw [ht_eq, ← Real.rpow_natCast ((n : ℝ) ^ (2 * ε)) 2, ← Real.rpow_mul hn_pos.le]
                  congr 1
                  push_cast
                  ring
                rw [hpow2]
              calc fracDist (ThresholdCircuit.layer bot2 top2).eval C2'.eval
                  ≤ (∑ u : Cube n2, ∑ j ∈ L_imb,
                      (if (bot2 j).eval u = imbalancedConst (bot2 j) then (0 : ℝ) else 1)) /
                      2 ^ n2 :=
                    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun u _ => hpt_u u)) h2_n2_pos.le
                _ = ∑ j ∈ L_imb,
                      fracDist (bot2 j).eval (fun _ => imbalancedConst (bot2 j)) := by
                    rw [Finset.sum_comm, Finset.sum_div]
                    rfl
                _ ≤ ∑ _j ∈ L_imb, Real.exp (- (n : ℝ) ^ (4 * ε) / 2) := by
                    refine Finset.sum_le_sum (fun j hj => ?_)
                    have himb : IsTImbalanced (bot2 j) t := (Finset.mem_filter.mp hj).2
                    have happ := imbalanced_gate_const_approx ht_pos himb
                    rwa [htsq] at happ
                _ = (L_imb.card : ℝ) * Real.exp (- (n : ℝ) ^ (4 * ε) / 2) := by
                    simp [nsmul_eq_mul]
                _ ≤ (n : ℝ) * Real.exp (- (n : ℝ) ^ (4 * ε) / 2) := by
                    have hsub_card : (L_imb.card : ℝ) ≤ (L.card : ℝ) := by
                      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ L)
                    exact mul_le_mul_of_nonneg_right
                      (hsub_card.trans hL_card_le_n) (Real.exp_pos _).le
            -- Step 3b: Restrict `U_bal` (all variables feeding large `t`-balanced gates).
            let L_bal : Finset (Fin m0) :=
              L.filter (fun j : Fin m0 => IsTBalanced (bot2 j) t)
            let U_bal : Finset (Fin n2) := L_bal.biUnion (fun j => (bot2 j).supp)
            have hU_bal_le : (U_bal.card : ℝ) ≤ thrY := by
              have hnat : U_bal.card ≤ ∑ j ∈ L_bal, (bot2 j).supp.card := Finset.card_biUnion_le
              have hreal : (U_bal.card : ℝ) ≤ ∑ j ∈ L_bal, ((bot2 j).supp.card : ℝ) := by
                exact_mod_cast hnat
              have hsum_eq : ∑ j ∈ L_bal, ((bot2 j).supp.card : ℝ) = YG I2 z2 := by
                dsimp [YG, L_bal]
                rw [ite_true_of hGen, Finset.sum_filter]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                by_cases hb : IsTBalanced (bot2 j) t
                · rw [ite_true_of hb, ite_true_of hb]
                  exact_mod_cast restrict_fanIn_eq_card_inter (bot1 j) I2 z2
                · rw [ite_false_of hb, ite_false_of hb]
              exact (hreal.trans (le_of_eq hsum_eq)).trans hYG_le
            have hn2_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (1 - 32 * ε) ≤ (n2 : ℝ) := by
              have h1 : (1 / 2 : ℝ) * (p * (n1 : ℝ)) ≤ (n2 : ℝ) := hGen.1
              have h2 : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - 32 * ε) ≤ p * (n1 : ℝ) := by
                calc (1 / 2 : ℝ) * (n : ℝ) ^ (1 - 32 * ε)
                    = p * ((n : ℝ) / 2) := by
                      dsimp [p]
                      have hrp : (n : ℝ) ^ (1 - 32 * ε) =
                          (n : ℝ) ^ (- 32 * ε) * (n : ℝ) ^ (1 : ℝ) := by
                        rw [← Real.rpow_add hn_pos]
                        congr 1
                        ring
                      rw [hrp, Real.rpow_one]
                      ring
                  _ ≤ p * (n1 : ℝ) := mul_le_mul_of_nonneg_left hn1_ge_half hp_pos.le
              linarith
            have hthrY_le_half_n2 : thrY ≤ (n2 : ℝ) / 2 := by
              have hs22 : Real.sqrt 22 ≤ 5 := by
                rw [Real.sqrt_le_iff]
                constructor <;> norm_num
              have hsq_q : Real.sqrt q ≤ 5 * (n : ℝ) ^ (- 2 * ε) := by
                rw [hq_eq, Real.sqrt_mul (by norm_num)]
                have hrp : Real.sqrt ((n : ℝ) ^ (- 4 * ε)) = (n : ℝ) ^ (- 2 * ε) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
                  congr 1
                  ring
                rw [hrp]
                exact mul_le_mul_of_nonneg_right hs22 (Real.rpow_nonneg hn_pos.le _)
              have hthr1 : thrY ≤ 10 * (n : ℝ) ^ (- ε) * (n : ℝ) ^ (1 - 32 * ε) := by
                calc thrY
                    ≤ 2 * p * (5 * (n : ℝ) ^ (- 2 * ε)) * (n : ℝ) ^ (1 + ε) := by
                      dsimp [thrY]
                      have := mul_le_mul_of_nonneg_left hsq_q (by positivity : 0 ≤ 2 * p)
                      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hn_pos.le _)
                  _ = 10 * (p * (n : ℝ) ^ (- 2 * ε) * (n : ℝ) ^ (1 + ε)) := by ring
                  _ = 10 * (n : ℝ) ^ (- ε) * (n : ℝ) ^ (1 - 32 * ε) := by
                      dsimp [p]
                      rw [mul_assoc (10 : ℝ), ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
                        ← Real.rpow_add hn_pos]
                      congr 2
                      ring
              have h10_inv : 10 * (n : ℝ) ^ (- ε) ≤ 1 / 8 := by
                have hmul := mul_le_mul_of_nonneg_right hn_eps_ge80
                  (Real.rpow_pos_of_pos hn_pos (- ε)).le
                rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero] at hmul
                linarith
              calc thrY
                  ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (1 - 32 * ε) :=
                    hthr1.trans (mul_le_mul_of_nonneg_right h10_inv
                      (Real.rpow_nonneg hn_pos.le _))
                _ ≤ (n2 : ℝ) / 2 := by linarith
            let I3 : Finset (Fin n2) := Finset.univ \ U_bal
            set n3 : ℕ := I3.card
            have hn3_ge : (1 / 8 : ℝ) * (n : ℝ) ^ (1 - 32 * ε) ≤ (n3 : ℝ) := by
              have hcard3 : n3 + U_bal.card = n2 := by
                dsimp [n3, I3]
                have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U_bal)
                rw [Finset.card_univ, Fintype.card_fin] at hc
                exact hc
              have hreal3 : (n3 : ℝ) + (U_bal.card : ℝ) = (n2 : ℝ) := by exact_mod_cast hcard3
              have hU_half : (U_bal.card : ℝ) ≤ (n2 : ℝ) / 2 := hU_bal_le.trans hthrY_le_half_n2
              linarith
            -- Bound `C2'.restrict I3 z3` for every `z3 : Cube n2` via `Proposition 4.3` + IH.
            have hz3_bound : ∀ z3 : Cube n2,
                boolCorr (C2'.restrict I3 z3).eval parityBool ≤ (n : ℝ) ^ (- ε) := by
              intro z3
              let bot3 : Fin m0 → LTFGate n3 := fun j => (bot2' j).restrict I3 z3
              let top3 : ThresholdCircuit (n3 + m0) d :=
                top2.subst (liftSubst (subcubeSubst I3 z3) m0)
              have hC3_eq : C2'.restrict I3 z3 = ThresholdCircuit.layer bot3 top3 := rfl
              rw [hC3_eq]
              let Kmax : ℕ := Nat.floor (2 * (n : ℝ) ^ ε)
              let Tmax : ℕ := Nat.floor ((n : ℝ) ^ (64 * ε))
              have hKmax_ge1 : 1 ≤ Kmax := by
                have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) ^ ε := by linarith
                exact Nat.le_floor (by exact_mod_cast h1)
              have hTmax_ge1 : 1 ≤ Tmax := by
                have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (64 * ε) :=
                  Real.one_le_rpow hn_ge1 (by positivity)
                exact Nat.le_floor (by exact_mod_cast h1)
              have hbot3_fan : ∀ j : Fin m0, (bot3 j).fanIn ≤ Tmax := by
                intro j
                by_cases hjL : j ∈ L
                · by_cases himb : IsTImbalanced (bot2 j) t
                  · have hb2' : bot2' j = constLTFGate n2 (imbalancedConst (bot2 j)) :=
                      ite_true_of ⟨hjL, himb⟩
                    have hf0 : (bot3 j).fanIn = 0 := by
                      dsimp [bot3]
                      rw [restrict_fanIn_eq_card_inter, hb2']
                      have hs0 : (constLTFGate n2 (imbalancedConst (bot2 j))).supp = ∅ :=
                        Finset.card_eq_zero.mp (constLTFGate_fanIn n2 _)
                      simp [hs0]
                    omega
                  · have hbal : IsTBalanced (bot2 j) t :=
                      (isTBalanced_iff_not_isTImbalanced (bot2 j) t).mpr himb
                    have hj_bal : j ∈ L_bal := Finset.mem_filter.mpr ⟨hjL, hbal⟩
                    have hb2' : bot2' j = bot2 j :=
                      ite_false_of (fun h => himb h.2)
                    have hdisj : I3 ∩ (bot2 j).supp = ∅ := by
                      ext u
                      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and, I3,
                        Finset.mem_sdiff, Finset.mem_univ, true_and]
                      intro hnotU hu_supp
                      exact hnotU (Finset.mem_biUnion.mpr ⟨j, hj_bal, hu_supp⟩)
                    have hf0 : (bot3 j).fanIn = 0 := by
                      dsimp [bot3]
                      rw [hb2', restrict_fanIn_eq_card_inter, hdisj, Finset.card_empty]
                    omega
                · have hb2' : bot2' j = bot2 j :=
                    ite_false_of (fun h => hjL h.1)
                  have hsmall : ((bot1 j).fanIn : ℝ) ≤ (n : ℝ) ^ (64 * ε) := by
                    by_contra hgt
                    exact hjL (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hgt⟩)
                  have hle1 : (bot3 j).fanIn ≤ (bot1 j).fanIn := by
                    dsimp [bot3]
                    rw [hb2']
                    exact ((bot2 j).subst_fanIn_le _).trans ((bot1 j).subst_fanIn_le _)
                  exact hle1.trans (Nat.le_floor hsmall)
              have hbot3_reads : ∀ v : Fin n3,
                  (Finset.univ.filter (fun j : Fin m0 => v ∈ (bot3 j).supp)).card ≤ Kmax := by
                intro v
                let u2 : Fin n2 := I3.orderEmbOfFin rfl v
                let u1 : Fin n1 := I2.orderEmbOfFin rfl u2
                have hsub : Finset.univ.filter (fun j : Fin m0 => v ∈ (bot3 j).supp) ⊆
                    Finset.univ.filter (fun j : Fin m0 => u1 ∈ (bot1 j).supp) := by
                  intro j hj
                  have hv : (bot3 j).w v ≠ 0 :=
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
                  rw [(restrict_w_and_θ (bot2' j) I3 z3).1 v] at hv
                  have hu2_ne : (bot2 j).w u2 ≠ 0 := by
                    dsimp [bot2'] at hv
                    split_ifs at hv with hcond
                    · simp [constLTFGate] at hv
                    · exact hv
                  rw [(restrict_w_and_θ (bot1 j) I2 z2).1 u2] at hu2_ne
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ u1, hu2_ne⟩⟩
                exact (Finset.card_le_card hsub).trans (Nat.le_floor (hbot1_reads u1))
              -- Step 3c: Apply `Proposition 4.3` on `bot3 : Fin m0 → LTFGate n3`.
              obtain ⟨I4, hI4_size, hI4_indep⟩ :=
                css16_proposition_4_3_small_fanin_indep_set hKmax_ge1 hTmax_ge1 bot3
                  hbot3_reads hbot3_fan
              set n4 : ℕ := I4.card
              have hn4_ge_rpow : (n : ℝ) ^ (1 - 98 * ε) ≤ (n4 : ℝ) := by
                have hKT_le : (Kmax : ℝ) * (Tmax : ℝ) ≤ 2 * (n : ℝ) ^ (65 * ε) := by
                  have hK_le : (Kmax : ℝ) ≤ 2 * (n : ℝ) ^ ε := Nat.floor_le (by positivity)
                  have hT_le : (Tmax : ℝ) ≤ (n : ℝ) ^ (64 * ε) := Nat.floor_le (by positivity)
                  calc (Kmax : ℝ) * (Tmax : ℝ)
                      ≤ (2 * (n : ℝ) ^ ε) * (n : ℝ) ^ (64 * ε) :=
                        mul_le_mul hK_le hT_le (Nat.cast_nonneg _) (by positivity)
                    _ = 2 * ((n : ℝ) ^ ε * (n : ℝ) ^ (64 * ε)) := by ring
                    _ = 2 * (n : ℝ) ^ (65 * ε) := by
                        rw [← Real.rpow_add hn_pos]
                        congr 2
                        ring
                have hn3_le : (n3 : ℝ) ≤ (n4 : ℝ) * (2 * (n : ℝ) ^ (65 * ε)) := by
                  have hnat_r : (n3 : ℝ) ≤ (n4 : ℝ) * ((Kmax : ℝ) * (Tmax : ℝ)) := by
                    exact_mod_cast hI4_size
                  exact hnat_r.trans (mul_le_mul_of_nonneg_left hKT_le (Nat.cast_nonneg _))
                have hdiv := mul_le_mul_of_nonneg_right (hn3_ge.trans hn3_le)
                  (by positivity : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (- 65 * ε))
                have hrhs_canc : ((n4 : ℝ) * (2 * (n : ℝ) ^ (65 * ε))) *
                    ((1 / 2 : ℝ) * (n : ℝ) ^ (- 65 * ε)) = (n4 : ℝ) := by
                  have hcomm : ((n4 : ℝ) * (2 * (n : ℝ) ^ (65 * ε))) *
                      ((1 / 2 : ℝ) * (n : ℝ) ^ (- 65 * ε)) =
                      (n4 : ℝ) * ((n : ℝ) ^ (65 * ε) * (n : ℝ) ^ (- 65 * ε)) := by ring
                  rw [hcomm, ← Real.rpow_add hn_pos]
                  have hz : 65 * ε + (- 65 * ε) = 0 := by ring
                  rw [hz, Real.rpow_zero, mul_one]
                rw [hrhs_canc] at hdiv
                have hlhs_eq : ((1 / 8 : ℝ) * (n : ℝ) ^ (1 - 32 * ε)) *
                    ((1 / 2 : ℝ) * (n : ℝ) ^ (- 65 * ε)) =
                    (1 / 16 : ℝ) * (n : ℝ) ^ (1 - 97 * ε) := by
                  have hcomm : ((1 / 8 : ℝ) * (n : ℝ) ^ (1 - 32 * ε)) *
                      ((1 / 2 : ℝ) * (n : ℝ) ^ (- 65 * ε)) =
                      (1 / 16 : ℝ) * ((n : ℝ) ^ (1 - 32 * ε) * (n : ℝ) ^ (- 65 * ε)) := by ring
                  rw [hcomm, ← Real.rpow_add hn_pos]
                  congr 2
                  ring
                rw [hlhs_eq] at hdiv
                have h16_inv : (n : ℝ) ^ (- ε) ≤ 1 / 16 := by
                  have h16 : (16 : ℝ) ≤ (n : ℝ) ^ ε := by linarith
                  have hmul := mul_le_mul_of_nonneg_right h16
                    (Real.rpow_pos_of_pos hn_pos (- ε)).le
                  rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero] at hmul
                  linarith
                calc (n : ℝ) ^ (1 - 98 * ε)
                    = (n : ℝ) ^ (- ε) * (n : ℝ) ^ (1 - 97 * ε) := by
                      rw [← Real.rpow_add hn_pos]
                      congr 1
                      ring
                  _ ≤ (1 / 16 : ℝ) * (n : ℝ) ^ (1 - 97 * ε) :=
                      mul_le_mul_of_nonneg_right h16_inv (Real.rpow_nonneg hn_pos.le _)
                  _ ≤ (n4 : ℝ) := hdiv
              have hn4_ge_prev : N0_prev ≤ n4 := by
                have hhalf : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n4 : ℝ) :=
                  (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)).trans hn4_ge_rpow
                have hn_sq : ((N0_prev : ℝ) ^ 2) ≤ (n : ℝ) := by
                  exact_mod_cast hn_prev_sq
                have hprev_r : (N0_prev : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
                  rw [← Real.sqrt_eq_rpow]
                  exact (Real.sqrt_sq (Nat.cast_nonneg N0_prev)).symm.le.trans
                    (Real.sqrt_le_sqrt hn_sq)
                exact_mod_cast (hprev_r.trans hhalf)
              -- Average over `z4 : Cube n3` and collapse height-1 gates via `collapseBottom`.
              have hz4_bound : ∀ z4 : Cube n3,
                  boolCorr ((ThresholdCircuit.layer bot3 top3).restrict I4 z4).eval parityBool ≤
                    (n : ℝ) ^ (- ε) := by
                intro z4
                let bot4 : Fin m0 → LTFGate n4 := fun j => (bot3 j).restrict I4 z4
                let top4 : ThresholdCircuit (n4 + m0) d :=
                  top3.subst (liftSubst (subcubeSubst I4 z4) m0)
                have hfan1 : ∀ j : Fin m0, (bot4 j).fanIn ≤ 1 := by
                  intro j
                  dsimp [bot4]
                  rw [restrict_fanIn_eq_card_inter]
                  exact hI4_indep j
                let rep4 : Fin m0 → InputLit n4 :=
                  fun j => Classical.choose (exists_inputLit_of_fanIn_le_one (bot4 j) (hfan1 j))
                have hrep4_spec : ∀ (j : Fin m0) (x : Cube n4),
                    (bot4 j).eval x = (rep4 j).eval x :=
                  fun j => Classical.choose_spec
                    (exists_inputLit_of_fanIn_le_one (bot4 j) (hfan1 j))
                let C4 : ThresholdCircuit n4 d := collapseBottom top4 rep4
                have hC4_eval : C4.eval =
                    ((ThresholdCircuit.layer bot3 top3).restrict I4 z4).eval := by
                  funext x
                  rw [collapseBottom_eval]
                  change top4.eval (Fin.addCases x (fun j => (rep4 j).eval x)) =
                    top4.eval (Fin.addCases x (fun j => (bot4 j).eval x))
                  congr 1
                  funext w
                  refine Fin.addCases (fun _ => by simp [Fin.addCases_left]) (fun j => ?_) w
                  simp [hrep4_spec j x]
                have hC4_wires : (C4.wireCount : ℝ) ≤ (n4 : ℝ) ^ (1 + css16WireExp d) := by
                  have hnat4 : C4.wireCount ≤ (ThresholdCircuit.layer bot0 top0).wireCount := by
                    calc C4.wireCount
                        ≤ top4.wireCount := collapseBottom_wireCount_le top4 rep4
                      _ ≤ ((ThresholdCircuit.layer bot3 top3).restrict I4 z4).wireCount :=
                          Nat.le_add_left _ _
                      _ ≤ (ThresholdCircuit.layer bot3 top3).wireCount :=
                          (ThresholdCircuit.layer bot3 top3).restrict_wireCount_le I4 z4
                      _ ≤ C2'.wireCount := C2'.restrict_wireCount_le I3 z3
                      _ ≤ (ThresholdCircuit.layer bot1 top1).wireCount := hC2'_wires
                      _ ≤ (ThresholdCircuit.layer bot0 top0).wireCount :=
                          (ThresholdCircuit.layer bot0 top0).restrict_wireCount_le I1 z1
                  have h1 : (C4.wireCount : ℝ) ≤ (n : ℝ) ^ (1 + ε) :=
                    (show (C4.wireCount : ℝ) ≤
                      ((ThresholdCircuit.layer bot0 top0).wireCount : ℝ) by
                        exact_mod_cast hnat4).trans hwires
                  have hexp_prod : 1 + ε ≤ (1 - 98 * ε) * (1 + 4096 * ε) := by
                    have hε2 : 401408 * (ε * ε) ≤ 2 * ε := by
                      calc 401408 * (ε * ε)
                          ≤ 401408 * ((1 / 262144 : ℝ) * ε) :=
                            mul_le_mul_of_nonneg_left
                              (mul_le_mul_of_nonneg_right hε_le hε_pos.le) (by norm_num)
                        _ ≤ 2 * ε := by
                            rw [← mul_assoc]
                            exact mul_le_mul_of_nonneg_right (by norm_num) hε_pos.le
                    have hring : (1 - 98 * ε) * (1 + 4096 * ε) - (1 + ε) =
                        3997 * ε - 401408 * (ε * ε) := by ring
                    have hsub : 0 ≤ (1 - 98 * ε) * (1 + 4096 * ε) - (1 + ε) := by
                      rw [hring]
                      have hpos : 2 * ε ≤ 3997 * ε :=
                        mul_le_mul_of_nonneg_right (by norm_num) hε_pos.le
                      exact sub_nonneg.mpr (hε2.trans hpos)
                    exact sub_nonneg.mp hsub
                  calc (C4.wireCount : ℝ)
                      ≤ (n : ℝ) ^ (1 + ε) := h1
                    _ ≤ (n : ℝ) ^ ((1 - 98 * ε) * (1 + 4096 * ε)) :=
                        Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_prod
                    _ = ((n : ℝ) ^ (1 - 98 * ε)) ^ (1 + css16WireExp d) := by
                        rw [hε_prev, Real.rpow_mul hn_pos.le]
                    _ ≤ (n4 : ℝ) ^ (1 + css16WireExp d) :=
                        Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hn4_ge_rpow
                          (by rw [hε_prev]; positivity)
                have hih4 := h_ih n4 hn4_ge_prev C4 hC4_wires
                rw [← hC4_eval]
                have hn4_pos : (0 : ℝ) < (n4 : ℝ) :=
                  Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < N0_prev) hn4_ge_prev)
                calc boolCorr C4.eval parityBool
                    ≤ 6 * (n4 : ℝ) ^ (- css16WireExp d) := hih4
                  _ ≤ 6 * ((n : ℝ) ^ (1 - 98 * ε)) ^ (- (4096 * ε)) := by
                      rw [hε_prev]
                      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                      rw [Real.rpow_neg hn4_pos.le,
                        Real.rpow_neg (Real.rpow_nonneg hn_pos.le _)]
                      exact inv_anti₀
                        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hn_pos _) _)
                        (Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hn4_ge_rpow
                          (by positivity))
                  _ = 6 * (n : ℝ) ^ (- ((1 - 98 * ε) * (4096 * ε))) := by
                      rw [← Real.rpow_mul hn_pos.le]
                      congr 2
                      ring
                  _ ≤ 6 * (n : ℝ) ^ (- 2 * ε) := by
                      refine mul_le_mul_of_nonneg_left
                        (Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_) (by norm_num)
                      have hprod_ge : 2 * ε ≤ (1 - 98 * ε) * (4096 * ε) := by
                        have hhalf : (1 / 2 : ℝ) ≤ 1 - 98 * ε := by
                          have h98 : 98 * ε ≤ 1 / 2 :=
                            (mul_le_mul_of_nonneg_left hε_le (by norm_num)).trans (by norm_num)
                          exact (by norm_num : (1 / 2 : ℝ) ≤ 1 - 1 / 2).trans
                            (sub_le_sub_left h98 1)
                        calc 2 * ε ≤ 2048 * ε :=
                              mul_le_mul_of_nonneg_right (by norm_num) hε_pos.le
                          _ = (1 / 2 : ℝ) * (4096 * ε) := by ring
                          _ ≤ (1 - 98 * ε) * (4096 * ε) :=
                              mul_le_mul_of_nonneg_right hhalf (by positivity)
                      have hneg2 : - 2 * ε = - (2 * ε) := by ring
                      rw [hneg2]
                      exact neg_le_neg hprod_ge
                  _ = (6 * (n : ℝ) ^ (- ε)) * (n : ℝ) ^ (- ε) := by
                      have hsp : (n : ℝ) ^ (- 2 * ε) = (n : ℝ) ^ (- ε) * (n : ℝ) ^ (- ε) := by
                        rw [← Real.rpow_add hn_pos]
                        congr 1
                        ring
                      rw [hsp]
                      ring
                  _ ≤ 1 * (n : ℝ) ^ (- ε) := by
                      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
                      have h6 : (6 : ℝ) ≤ (n : ℝ) ^ ε := by linarith
                      have hmul := mul_le_mul_of_nonneg_right h6
                        (Real.rpow_pos_of_pos hn_pos (- ε)).le
                      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero] at hmul
                      linarith
                  _ = (n : ℝ) ^ (- ε) := one_mul _
              have h2_n3_pos : (0 : ℝ) < 2 ^ n3 := by positivity
              calc boolCorr (ThresholdCircuit.layer bot3 top3).eval parityBool
                  ≤ (∑ z4 : Cube n3,
                      boolCorr (restrictSubcube (ThresholdCircuit.layer bot3 top3).eval I4 z4)
                        parityBool) / 2 ^ n3 :=
                    boolCorr_parity_le_avg_restrictSubcube _ I4
                _ ≤ (∑ _z4 : Cube n3, (n : ℝ) ^ (- ε)) / 2 ^ n3 := by
                    refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun z4 _ => ?_))
                      h2_n3_pos.le
                    rw [← ThresholdCircuit.restrict_eval]
                    exact hz4_bound z4
                _ = (n : ℝ) ^ (- ε) := by
                    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                    rw [card_cube, mul_div_cancel_left₀ _ h2_n3_pos.ne']
            have hC2'_corr : boolCorr C2'.eval parityBool ≤ (n : ℝ) ^ (- ε) := by
              have h2_n2_pos : (0 : ℝ) < 2 ^ n2 := by positivity
              calc boolCorr C2'.eval parityBool
                  ≤ (∑ z3 : Cube n2,
                      boolCorr (restrictSubcube C2'.eval I3 z3) parityBool) / 2 ^ n2 :=
                    boolCorr_parity_le_avg_restrictSubcube C2'.eval I3
                _ ≤ (∑ _z3 : Cube n2, (n : ℝ) ^ (- ε)) / 2 ^ n2 := by
                    refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun z3 _ => ?_))
                      h2_n2_pos.le
                    rw [← ThresholdCircuit.restrict_eval]
                    exact hz3_bound z3
                _ = (n : ℝ) ^ (- ε) := by
                    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                    rw [card_cube, mul_div_cancel_left₀ _ h2_n2_pos.ne']
            -- Combine `C2'` correlation (`≤ n^{-ε}`) with `Step 3a` distance `hdist_2`.
            have hC2'_symm : boolCorr parityBool C2'.eval ≤ (n : ℝ) ^ (- ε) := by
              rw [boolCorr_symm]
              exact hC2'_corr
            have hdist_symm : fracDist C2'.eval (ThresholdCircuit.layer bot2 top2).eval ≤
                (n : ℝ) * Real.exp (- (n : ℝ) ^ (4 * ε) / 2) := by
              rw [fracDist_symm]
              exact hdist_2
            have htri := boolCorr_triangle_dist hC2'_symm hdist_symm
            rw [boolCorr_symm] at htri
            linarith
          -- Average across `(I2, z2) ∼ R_p^{n1}` to close `boolCorr (.layer bot1 top1) ≤ 6 n^{-ε}`.
          have hcorr1_exp :
              boolCorr (ThresholdCircuit.layer bot1 top1).eval parityBool ≤
                expectRestrict p (fun I2 z2 =>
                  boolCorr ((ThresholdCircuit.layer bot1 top1).restrict I2 z2).eval parityBool) := by
            calc boolCorr (ThresholdCircuit.layer bot1 top1).eval parityBool
                = (∑ I2 : Finset (Fin n1), setWeight p I2) *
                    boolCorr (ThresholdCircuit.layer bot1 top1).eval parityBool := by
                  rw [sum_setWeight, one_mul]
              _ = ∑ I2 : Finset (Fin n1), setWeight p I2 *
                    boolCorr (ThresholdCircuit.layer bot1 top1).eval parityBool :=
                  Finset.sum_mul _ _ _
              _ ≤ ∑ I2 : Finset (Fin n1), setWeight p I2 *
                    ((∑ z2 : Cube n1,
                      boolCorr (restrictSubcube (ThresholdCircuit.layer bot1 top1).eval I2 z2)
                        parityBool) / 2 ^ n1) :=
                  Finset.sum_le_sum (fun I2 _ => mul_le_mul_of_nonneg_left
                    (boolCorr_parity_le_avg_restrictSubcube _ I2)
                    (setWeight_nonneg hp_pos.le hp_le1 I2))
              _ = expectRestrict p (fun I2 z2 =>
                    boolCorr ((ThresholdCircuit.layer bot1 top1).restrict I2 z2).eval parityBool) := by
                  unfold expectRestrict
                  simp only [ThresholdCircuit.restrict_eval]
          have hpt_leaf : ∀ (I2 : Finset (Fin n1)) (z2 : Cube n1),
              boolCorr ((ThresholdCircuit.layer bot1 top1).restrict I2 z2).eval parityBool ≤
                (2 * (n : ℝ) ^ (- ε) + (if ¬ Generic I2 then (1 : ℝ) else 0)) +
                  (if thrY < YG I2 z2 then (1 : ℝ) else 0) := by
            intro I2 z2
            have hle1 := (boolCorr_mem_Icc
              ((ThresholdCircuit.layer bot1 top1).restrict I2 z2).eval parityBool).2
            have hnn_eps : 0 ≤ (n : ℝ) ^ (- ε) := Real.rpow_nonneg hn_pos.le _
            by_cases hG : Generic I2
            · have hnotG : ¬ (¬ Generic I2) := not_not.mpr hG
              rw [ite_false_of hnotG, add_zero]
              by_cases hY : thrY < YG I2 z2
              · rw [ite_true_of hY]
                linarith
              · rw [ite_false_of hY, add_zero]
                exact hgood_leaf I2 z2 hG (not_lt.mp hY)
            · rw [ite_true_of hG]
              have h0 : 0 ≤ (if thrY < YG I2 z2 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
              linarith
          have hconst_Gen :
              expectRestrict p (fun I2 _z2 => if ¬ Generic I2 then (1 : ℝ) else 0) =
                ∑ I2 : Finset (Fin n1), setWeight p I2 * (if ¬ Generic I2 then (1 : ℝ) else 0) := by
            unfold expectRestrict
            refine Finset.sum_congr rfl (fun I2 _ => ?_)
            congr 1
            have h2_ne : (2 : ℝ) ^ n1 ≠ 0 := by positivity
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [card_cube, mul_div_cancel_left₀ _ h2_ne]
          calc boolCorr (ThresholdCircuit.layer bot1 top1).eval parityBool
              ≤ expectRestrict p (fun I2 z2 =>
                  (2 * (n : ℝ) ^ (- ε) + (if ¬ Generic I2 then (1 : ℝ) else 0)) +
                    (if thrY < YG I2 z2 then (1 : ℝ) else 0)) :=
                hcorr1_exp.trans (expectRestrict_mono hp_pos.le hp_le1 hpt_leaf)
            _ = 2 * (n : ℝ) ^ (- ε) +
                  expectRestrict p (fun I2 _z2 => if ¬ Generic I2 then (1 : ℝ) else 0) +
                  expectRestrict p (fun I2 z2 => if thrY < YG I2 z2 then (1 : ℝ) else 0) := by
                rw [expectRestrict_add, expectRestrict_add, expectRestrict_const]
            _ ≤ 2 * (n : ℝ) ^ (- ε) + (n : ℝ) ^ (- ε) + (n : ℝ) ^ (- ε) := by
                rw [hconst_Gen]
                linarith
            _ ≤ 6 * (n : ℝ) ^ (- ε) := by
                have : 0 ≤ (n : ℝ) ^ (- ε) := Real.rpow_nonneg hn_pos.le _
                linarith
        -- Average `hz1_bound` over `z1 : Cube n` to close `boolCorr C.eval parityBool ≤ 6 n^{-ε}`.
        have h2_n_pos : (0 : ℝ) < 2 ^ n := by positivity
        calc boolCorr C.eval parityBool
            ≤ (∑ z1 : Cube n, boolCorr (restrictSubcube C.eval I1 z1) parityBool) / 2 ^ n :=
              boolCorr_parity_le_avg_restrictSubcube C.eval I1
          _ ≤ (∑ _z1 : Cube n, 6 * (n : ℝ) ^ (- ε)) / 2 ^ n := by
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun z1 _ => ?_)) h2_n_pos.le
              rw [← ThresholdCircuit.restrict_eval]
              exact hz1_bound z1
          _ = 6 * (n : ℝ) ^ (- ε) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              rw [card_cube, mul_div_cancel_left₀ _ h2_n_pos.ne']

/-! ## Section 3: Bridge to `ThresholdGateRestrictionCore.Circuit` and `S_5` Word Problem -/

/-- Exact agreement between `PNP.ThresholdGateRestrictionCore.parity` and `parityBool`. -/
theorem tgrParity_eq_parityBool {n : ℕ} (x : Cube n) :
    PNP.ThresholdGateRestrictionCore.parity x = parityBool x := by
  have hsgn_zmod : ∀ a : ZMod 2,
      sgn (decide (a = 1)) = (if a = 1 then (-1 : ℝ) else 1) := by
    intro a
    by_cases h : a = 1 <;> simp [h, sgn]
  have hzmod_mul : ∀ a b : ZMod 2,
      (if a + b = 1 then (-1 : ℝ) else 1) =
        (if a = 1 then (-1 : ℝ) else 1) * (if b = 1 then (-1 : ℝ) else 1) := by
    have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h11 : (1 : ZMod 2) + 1 ≠ 1 := by decide
    intro a b
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
    · simp [h01]
    · simp [h01]
    · simp [h01]
    · simp [h11]
  have hsum_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → ZMod 2),
      (if (∑ i ∈ s, f i) = 1 then (-1 : ℝ) else 1) =
        ∏ i ∈ s, (if f i = 1 then (-1 : ℝ) else 1) := by
    intro ι s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi, hzmod_mul, ih]
  have hsgn_eq : sgn (PNP.ThresholdGateRestrictionCore.parity x) = sgn (parityBool x) := by
    unfold PNP.ThresholdGateRestrictionCore.parity PNP.ThresholdGateRestrictionCore.paritySum
    rw [hsgn_zmod, hsum_prod, sgn_parityBool]
    unfold chi
    refine Finset.prod_congr rfl (fun i _ => ?_)
    cases x i <;> simp [sgn]
  cases h1 : PNP.ThresholdGateRestrictionCore.parity x <;>
    cases h2 : parityBool x <;>
    simp [h1, h2, sgn] at hsgn_eq ⊢ <;>
    norm_num at hsgn_eq

/-- Compile a single `ThresholdGateRestrictionCore.Gate n` into an `LTFGate N` under a source-to-wire
map `srcToWire : Src n → Option (Fin N)` (`none` representing dangling `false` sources). -/
noncomputable def compileTGRGate {n N : ℕ}
    (srcToWire : PNP.ThresholdGateRestrictionCore.Src n → Option (Fin N))
    (g : PNP.ThresholdGateRestrictionCore.Gate n) : LTFGate N where
  w := fun u =>
    (g.wires.map (fun p => if srcToWire p.1 = some u then - ((p.2 : ℝ) / 2) else 0)).sum
  θ := (g.thr : ℝ) -
    (g.wires.map (fun p =>
      match srcToWire p.1 with
      | some _ => (p.2 : ℝ) / 2
      | none => 0)).sum

/-- `compileTGRGate` preserves firing semantics and has `fanIn ≤ g.wires.length`. -/
theorem compileTGRGate_spec {n N : ℕ}
    (srcToWire : PNP.ThresholdGateRestrictionCore.Src n → Option (Fin N))
    (g : PNP.ThresholdGateRestrictionCore.Gate n) :
    (compileTGRGate srcToWire g).fanIn ≤ g.wires.length ∧
      ∀ (y : Cube N) (v : PNP.ThresholdGateRestrictionCore.Src n → Bool),
        (∀ p ∈ g.wires, v p.1 = match srcToWire p.1 with | some u => y u | none => false) →
        (compileTGRGate srcToWire g).eval y = g.fire v := by
  refine ⟨?_, ?_⟩
  · -- Support is contained in `(g.wires.filterMap (fun p => srcToWire p.1)).toFinset`.
    have hsub : (compileTGRGate srcToWire g).supp ⊆
        (g.wires.filterMap (fun p => srcToWire p.1)).toFinset := by
      intro u hu
      have hne : (compileTGRGate srcToWire g).w u ≠ 0 := (Finset.mem_filter.mp hu).2
      rw [List.mem_toFinset, List.mem_filterMap]
      by_contra hnone
      push Not at hnone
      apply hne
      dsimp [compileTGRGate]
      have hzero : g.wires.map (fun p => if srcToWire p.1 = some u then - ((p.2 : ℝ) / 2) else 0) =
          g.wires.map (fun _ => (0 : ℝ)) :=
        List.map_congr_left (fun p hp => ite_false_of (hnone p hp))
      rw [hzero]
      simp
    calc (compileTGRGate srcToWire g).fanIn
        ≤ (g.wires.filterMap (fun p => srcToWire p.1)).toFinset.card := Finset.card_le_card hsub
      _ ≤ (g.wires.filterMap (fun p => srcToWire p.1)).length := List.toFinset_card_le _
      _ ≤ g.wires.length := List.length_filterMap_le _ _
  · intro y v hv
    unfold LTFGate.eval ltf PNP.ThresholdGateRestrictionCore.Gate.fire
    -- Prove `linForm w y - θ = wsum v g.wires - g.thr` by induction on `g.wires`.
    have hsum_id : ∀ ws : List (PNP.ThresholdGateRestrictionCore.Src n × Int),
        (∀ p ∈ ws, v p.1 = match srcToWire p.1 with | some u => y u | none => false) →
        (∑ u : Fin N,
          (ws.map (fun p => if srcToWire p.1 = some u then - ((p.2 : ℝ) / 2) else 0)).sum *
            sgn (y u)) +
          (ws.map (fun p =>
            match srcToWire p.1 with
            | some _ => (p.2 : ℝ) / 2
            | none => 0)).sum =
        (PNP.ThresholdGateRestrictionCore.wsum v ws : ℝ) := by
      intro ws
      induction ws with
      | nil => intro _; simp
      | cons p ps ih =>
          intro hps
          have hp0 : v p.1 = match srcToWire p.1 with | some u => y u | none => false :=
            hps p List.mem_cons_self
          have htail := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
          simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib,
            PNP.ThresholdGateRestrictionCore.wsum_cons, Int.cast_add]
          have hhead : (∑ u : Fin N,
              (if srcToWire p.1 = some u then - ((p.2 : ℝ) / 2) else 0) * sgn (y u)) +
              (match srcToWire p.1 with | some _ => (p.2 : ℝ) / 2 | none => 0) =
              ((if v p.1 then p.2 else 0 : Int) : ℝ) := by
            cases hs : srcToWire p.1 with
            | none =>
                rw [hs] at hp0
                simp [hp0]
            | some u0 =>
                rw [hs] at hp0
                dsimp only at hp0
                rw [hp0, Finset.sum_eq_single u0]
                · simp only [ite_true]
                  by_cases hy : y u0 = true
                  · rw [hy, sgn_true]
                    simp
                  · have hyf : y u0 = false := Bool.eq_false_iff.mpr hy
                    rw [hyf, sgn_false]
                    simp
                · intro u _ hne
                  have hne' : some u0 ≠ some u := fun h => hne (Option.some.inj h).symm
                  rw [ite_false_of hne', zero_mul]
                · intro hnot
                  exact absurd (Finset.mem_univ u0) hnot
          linarith
    have hid := hsum_id g.wires hv
    have hiff : ((compileTGRGate srcToWire g).θ ≤ linForm (compileTGRGate srcToWire g).w y) ↔
        (g.thr ≤ PNP.ThresholdGateRestrictionCore.wsum v g.wires) := by
      have hreal : ((compileTGRGate srcToWire g).θ ≤ linForm (compileTGRGate srcToWire g).w y) ↔
          ((g.thr : ℝ) ≤ (PNP.ThresholdGateRestrictionCore.wsum v g.wires : ℝ)) := by
        unfold linForm
        dsimp [compileTGRGate]
        constructor <;> (intro h; linarith)
      exact hreal.trans Int.cast_le
    exact decide_eq_decide.mpr hiff

/-- Depth-slice `S_ℓ = { r : Fin C.gates.length | C.gateDepth r = ℓ }` of gates at exact depth `ℓ`.
-/
def tgrDepthSlice {n : ℕ} (C : PNP.ThresholdGateRestrictionCore.Circuit n) (ℓ : ℕ) :
    Finset (Fin C.gates.length) :=
  Finset.univ.filter (fun r : Fin C.gates.length => C.gateDepth r.1 = ℓ)

/-- Auxiliary layered compiler from `ThresholdGateRestrictionCore.Circuit n` starting at depth
level `ℓ` with `rem` remaining layers (`rem + ℓ = d + 1`). -/
noncomputable def compileTGRAux {n : ℕ} (C : PNP.ThresholdGateRestrictionCore.Circuit n) :
    ∀ (rem ℓ N : ℕ) (_inWire : Fin n → Fin N)
      (_gateWire : (r : Fin C.gates.length) → C.gateDepth r.1 < ℓ → Fin N),
      ThresholdCircuit N rem
  | 0, ℓ, N, _, gateWire =>
      if hout : C.out < C.gates.length then
        if hdep : C.gateDepth C.out < ℓ then
          .base (.pos (gateWire ⟨C.out, hout⟩ hdep))
        else .base (.const false)
      else .base (.const false)
  | rem + 1, ℓ, N, inWire, gateWire =>
      let S := tgrDepthSlice C ℓ
      let bot : Fin S.card → LTFGate N := fun idx =>
        let r : Fin C.gates.length := S.orderEmbOfFin rfl idx
        let srcMap : PNP.ThresholdGateRestrictionCore.Src n → Option (Fin N) := fun s =>
          match s with
          | .input i => some (inWire i)
          | .gate k =>
              if hk : k < r.1 then
                if hkd : C.gateDepth k < ℓ then
                  some (gateWire ⟨k, Nat.lt_trans hk r.2⟩ hkd)
                else none
              else none
        compileTGRGate srcMap C.gates[r.1]
      let inWire' : Fin n → Fin (N + S.card) := fun i => Fin.castAdd S.card (inWire i)
      let gateWire' : (r : Fin C.gates.length) → C.gateDepth r.1 < ℓ + 1 → Fin (N + S.card) :=
        fun r hr =>
          if hlt : C.gateDepth r.1 < ℓ then
            Fin.castAdd S.card (gateWire r hlt)
          else
            have heq : C.gateDepth r.1 = ℓ := by omega
            have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩
            Fin.natAdd N ((S.orderIsoOfFin rfl).symm ⟨r, hmem⟩)
      .layer bot (compileTGRAux C rem (ℓ + 1) (N + S.card) inWire' gateWire')

/-- Compile any `PNP.ThresholdGateRestrictionCore.Circuit n` into a `ThresholdCircuit n d`. -/
noncomputable def compileTGRCircuit {n : ℕ} (C : PNP.ThresholdGateRestrictionCore.Circuit n)
    (d : ℕ) : ThresholdCircuit n d :=
  compileTGRAux C d 1 n id (fun r hr =>
    absurd hr (not_lt.mpr (PNP.ThresholdGateRestrictionCore.gateDepth_pos C r.2)))

/-- Inductive correctness, gate-count, and wire-count specification of `compileTGRAux`. -/
theorem compileTGRAux_spec {n : ℕ} (C : PNP.ThresholdGateRestrictionCore.Circuit n) :
    ∀ (rem ℓ N : ℕ) (inWire : Fin n → Fin N)
      (gateWire : (r : Fin C.gates.length) → C.gateDepth r.1 < ℓ → Fin N),
      (compileTGRAux C rem ℓ N inWire gateWire).gateCount =
        ∑ m ∈ Finset.Ico ℓ (ℓ + rem), (tgrDepthSlice C m).card ∧
      (compileTGRAux C rem ℓ N inWire gateWire).wireCount ≤
        ∑ m ∈ Finset.Ico ℓ (ℓ + rem),
          ∑ r ∈ tgrDepthSlice C m, C.gates[r.1].wires.length ∧
      (C.depth < ℓ + rem →
        ∀ (x : Cube n) (y : Cube N),
          (∀ i : Fin n, y (inWire i) = x i) →
          (∀ (r : Fin C.gates.length) (hr : C.gateDepth r.1 < ℓ),
            y (gateWire r hr) = C.gateVal r.1 x) →
          (compileTGRAux C rem ℓ N inWire gateWire).eval y = C.eval x) := by
  intro rem
  induction rem with
  | zero =>
      intro ℓ N inWire gateWire
      simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
      refine ⟨by unfold compileTGRAux; split_ifs <;> rfl,
        by unfold compileTGRAux; split_ifs <;> exact le_refl 0, ?_⟩
      intro hdep x y _ hgw
      unfold compileTGRAux
      by_cases hout : C.out < C.gates.length
      · have hdep_out : C.gateDepth C.out < ℓ := hdep
        simp only [hout, hdep_out, ↓reduceDIte, ThresholdCircuit.eval, InputLit.eval]
        rw [hgw ⟨C.out, hout⟩ hdep_out]
        rfl
      · simp only [hout, ↓reduceDIte, ThresholdCircuit.eval, InputLit.eval]
        have hge : C.gates.length ≤ C.out := not_lt.mp hout
        exact (PNP.ThresholdGateRestrictionCore.gateVal_of_ge C hge x).symm
  | succ rem ih =>
      intro ℓ N inWire gateWire
      let S := tgrDepthSlice C ℓ
      let bot : Fin S.card → LTFGate N := fun idx =>
        let r : Fin C.gates.length := S.orderEmbOfFin rfl idx
        let srcMap : PNP.ThresholdGateRestrictionCore.Src n → Option (Fin N) := fun s =>
          match s with
          | .input i => some (inWire i)
          | .gate k =>
              if hk : k < r.1 then
                if hkd : C.gateDepth k < ℓ then
                  some (gateWire ⟨k, Nat.lt_trans hk r.2⟩ hkd)
                else none
              else none
        compileTGRGate srcMap C.gates[r.1]
      let inWire' : Fin n → Fin (N + S.card) := fun i => Fin.castAdd S.card (inWire i)
      let gateWire' : (r : Fin C.gates.length) → C.gateDepth r.1 < ℓ + 1 → Fin (N + S.card) :=
        fun r hr =>
          if hlt : C.gateDepth r.1 < ℓ then
            Fin.castAdd S.card (gateWire r hlt)
          else
            have heq : C.gateDepth r.1 = ℓ := by omega
            have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩
            Fin.natAdd N ((S.orderIsoOfFin rfl).symm ⟨r, hmem⟩)
      obtain ⟨hgc_ih, hwc_ih, hev_ih⟩ := ih (ℓ + 1) (N + S.card) inWire' gateWire'
      have hrange_eq : ℓ + (rem + 1) = (ℓ + 1) + rem := by omega
      have hIco_head : ∀ f : ℕ → ℕ,
          ∑ m ∈ Finset.Ico ℓ (ℓ + (rem + 1)), f m =
            f ℓ + ∑ m ∈ Finset.Ico (ℓ + 1) ((ℓ + 1) + rem), f m := by
        intro f
        rw [hrange_eq, Finset.sum_eq_sum_Ico_succ_bot (by omega : ℓ < (ℓ + 1) + rem)]
      refine ⟨?_, ?_, ?_⟩
      · change S.card + (compileTGRAux C rem (ℓ + 1) (N + S.card) inWire' gateWire').gateCount = _
        rw [hgc_ih, hIco_head]
      · change (∑ idx : Fin S.card, (bot idx).fanIn) +
            (compileTGRAux C rem (ℓ + 1) (N + S.card) inWire' gateWire').wireCount ≤ _
        rw [hIco_head]
        have hbot_le : ∑ idx : Fin S.card, (bot idx).fanIn ≤ ∑ r ∈ S, C.gates[r.1].wires.length := by
          have h1 : ∑ idx : Fin S.card, (bot idx).fanIn ≤
              ∑ idx : Fin S.card, C.gates[(S.orderEmbOfFin rfl idx).1].wires.length :=
            Finset.sum_le_sum (fun idx _ => (compileTGRGate_spec _ _).1)
          have h2 : ∑ idx : Fin S.card, C.gates[(S.orderEmbOfFin rfl idx).1].wires.length =
              ∑ r ∈ S, C.gates[r.1].wires.length := by
            rw [← Finset.sum_coe_sort S (fun r => C.gates[r.1].wires.length)]
            exact Fintype.sum_equiv (S.orderIsoOfFin rfl).toEquiv _ _ (fun _ => rfl)
          exact h1.trans h2.le
        exact Nat.add_le_add hbot_le hwc_ih
      · intro hdep x y hin hgw
        change (compileTGRAux C rem (ℓ + 1) (N + S.card) inWire' gateWire').eval
          (Fin.addCases y (fun idx => (bot idx).eval y)) = C.eval x
        let y' : Cube (N + S.card) := Fin.addCases y (fun idx => (bot idx).eval y)
        have hbot_eval : ∀ idx : Fin S.card,
            (bot idx).eval y = C.gateVal (S.orderEmbOfFin rfl idx).1 x := by
          intro idx
          let r : Fin C.gates.length := S.orderEmbOfFin rfl idx
          have hr_mem : r ∈ S := (S.orderIsoOfFin rfl idx).2
          have hr_dep : C.gateDepth r.1 = ℓ := (Finset.mem_filter.mp hr_mem).2
          rw [PNP.ThresholdGateRestrictionCore.gateVal_eq C r.2 x]
          refine (compileTGRGate_spec _ C.gates[r.1]).2 y _ (fun p hp => ?_)
          rcases p with ⟨s, pw⟩
          rw [PNP.ThresholdGateRestrictionCore.srcVal_take]
          cases s with
          | input i => exact (hin i).symm
          | gate k =>
              dsimp only [r]
              by_cases hk : k < (S.orderEmbOfFin rfl idx).1
              · have hkd : C.gateDepth k < ℓ := by
                  have h1 := PNP.ThresholdGateRestrictionCore.gateDepth_src_lt C r.2 hp hk
                  omega
                simp only [hk, hkd, ↓reduceIte, ↓reduceDIte]
                exact (hgw ⟨k, Nat.lt_trans hk r.2⟩ hkd).symm
              · simp only [hk, ↓reduceIte, ↓reduceDIte]
        refine hev_ih (by omega) x y' (fun i => ?_) (fun r hr => ?_)
        · simp [y', inWire', hin i]
        · dsimp [gateWire']
          by_cases hlt : C.gateDepth r.1 < ℓ
          · simp only [hlt, ↓reduceDIte]
            simp [y', hgw r hlt]
          · simp only [hlt, ↓reduceDIte]
            have heq : C.gateDepth r.1 = ℓ := by omega
            have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩
            simp only [y', Fin.addCases_right]
            rw [hbot_eval]
            have hidx : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨r, hmem⟩) = r := by
              change ((S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨r, hmem⟩) : ↥S) :
                Fin C.gates.length) = r
              simp
            rw [hidx]

/-- Sum of `gs[r].wires.length` over `Fin gs.length` equals `(gs.map (·.wires.length)).sum`. -/
theorem sum_fin_wires_length {n : ℕ} :
    ∀ gs : List (PNP.ThresholdGateRestrictionCore.Gate n),
      ∑ r : Fin gs.length, gs[r.1].wires.length = (gs.map (fun g => g.wires.length)).sum
  | [] => by simp
  | g :: gs => by
      simp only [List.length_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ, Fin.val_zero,
        List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [sum_fin_wires_length gs]

/-- **Faithful Compilation from `ThresholdGateRestrictionCore.Circuit` to `ThresholdCircuit`
(`compileTGRCircuit_spec`):**
For every `C : PNP.ThresholdGateRestrictionCore.Circuit n` with `C.depth ≤ d`,
`compileTGRCircuit C d` has `gateCount ≤ C.size`, `wireCount ≤ C.wires`, and computes `C.eval`
identically on `Cube n`. -/
theorem compileTGRCircuit_spec {n d : ℕ} (C : PNP.ThresholdGateRestrictionCore.Circuit n)
    (hd : C.depth ≤ d) :
    (compileTGRCircuit C d).gateCount ≤ C.size ∧
      (compileTGRCircuit C d).wireCount ≤ C.wires ∧
      (∀ x : Cube n, (compileTGRCircuit C d).eval x = C.eval x) := by
  obtain ⟨hgc, hwc, hev⟩ := compileTGRAux_spec C d 1 n id (fun r hr =>
    absurd hr (not_lt.mpr (PNP.ThresholdGateRestrictionCore.gateDepth_pos C r.2)))
  have hdisj : (Finset.Ico 1 (1 + d) : Set ℕ).PairwiseDisjoint (tgrDepthSlice C) := by
    intro m1 _ m2 _ hne
    refine Finset.disjoint_left.mpr (fun r hr1 hr2 => hne ?_)
    have h1 := (Finset.mem_filter.mp hr1).2
    have h2 := (Finset.mem_filter.mp hr2).2
    omega
  have hgc_le : ∑ m ∈ Finset.Ico 1 (1 + d), (tgrDepthSlice C m).card ≤ C.size := by
    rw [← Finset.card_biUnion hdisj]
    calc ((Finset.Ico 1 (1 + d)).biUnion (tgrDepthSlice C)).card
        ≤ (Finset.univ : Finset (Fin C.gates.length)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = C.size := by simp [PNP.ThresholdGateRestrictionCore.Circuit.size]
  have hwc_le : ∑ m ∈ Finset.Ico 1 (1 + d),
      ∑ r ∈ tgrDepthSlice C m, C.gates[r.1].wires.length ≤ C.wires := by
    rw [← Finset.sum_biUnion hdisj]
    calc ∑ r ∈ (Finset.Ico 1 (1 + d)).biUnion (tgrDepthSlice C), C.gates[r.1].wires.length
        ≤ ∑ r : Fin C.gates.length, C.gates[r.1].wires.length :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = C.wires := sum_fin_wires_length C.gates
  refine ⟨hgc.le.trans hgc_le, hwc.trans hwc_le, fun x => ?_⟩
  exact hev (by omega) x x (fun _ => rfl) (fun r hr =>
    absurd hr (not_lt.mpr (PNP.ThresholdGateRestrictionCore.gateDepth_pos C r.2)))

/-- **Unconditional Depth-`d` `ThresholdGateRestrictionCore.Circuit` Parity Correlation Bound:**
For every `d ≥ 1`, there exists `N_0` (`2 ≤ N_0`) such that for all `n ≥ N_0` and every
integer-weight `C : PNP.ThresholdGateRestrictionCore.Circuit n` with `C.depth ≤ d` and
`(C.wires : ℝ) ≤ n^{1 + 64^{-(2d - 1)}}`,
`boolCorr C.eval PNP.ThresholdGateRestrictionCore.parity ≤ 6 · n^{-64^{-(2d - 1)}}`. -/
theorem css16_tgr_depth_d_parity_corr {d : ℕ} (hd : 1 ≤ d) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ n ≥ N0, ∀ C : PNP.ThresholdGateRestrictionCore.Circuit n,
      C.depth ≤ d → (C.wires : ℝ) ≤ (n : ℝ) ^ (1 + css16WireExp d) →
        boolCorr C.eval PNP.ThresholdGateRestrictionCore.parity ≤
          6 * (n : ℝ) ^ (- css16WireExp d) := by
  obtain ⟨N0, hN0_2, hthm⟩ := css16_theorem_4_4_depth_d_wire_parity d hd
  refine ⟨N0, hN0_2, fun n hn C hdep hw => ?_⟩
  obtain ⟨_, hwc, hev⟩ := compileTGRCircuit_spec C hdep
  have hcw : ((compileTGRCircuit C d).wireCount : ℝ) ≤ (n : ℝ) ^ (1 + css16WireExp d) :=
    (show ((compileTGRCircuit C d).wireCount : ℝ) ≤ (C.wires : ℝ) by exact_mod_cast hwc).trans hw
  have hmain := hthm n hn (compileTGRCircuit C d) hcw
  have heq_c : C.eval = (compileTGRCircuit C d).eval := funext (fun x => (hev x).symm)
  have heq_p : (PNP.ThresholdGateRestrictionCore.parity : Cube n → Bool) = parityBool :=
    funext tgrParity_eq_parityBool
  rwa [heq_c, heq_p]

/-- **Unconditional Near-Optimal Depth-2 `ThresholdGateRestrictionCore.Circuit` Parity Correlation
Bound:**
For every `0 < γ ≤ 1`, there exists `N_0` (`2 ≤ N_0`) such that for all `n ≥ N_0` and every
`C : PNP.ThresholdGateRestrictionCore.Circuit n` with `C.depth ≤ 2` and
`(C.wires : ℝ) ≤ n^{3/2 - γ}`,
`boolCorr C.eval PNP.ThresholdGateRestrictionCore.parity ≤ 9 · n^{-γ / 12}`. -/
theorem css16_tgr_depth2_parity_corr {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ n ≥ N0, ∀ C : PNP.ThresholdGateRestrictionCore.Circuit n,
      C.depth ≤ 2 → (C.wires : ℝ) ≤ (n : ℝ) ^ ((3 / 2 : ℝ) - γ) →
        boolCorr C.eval PNP.ThresholdGateRestrictionCore.parity ≤ 9 * (n : ℝ) ^ (- γ / 12) := by
  obtain ⟨N0, hN0_2, hthm⟩ := css16_theorem_b_1_depth2_wire_parity hγ0 hγ1
  refine ⟨N0, hN0_2, fun n hn C hdep hw => ?_⟩
  obtain ⟨_, hwc, hev⟩ := compileTGRCircuit_spec C hdep
  have hcw : ((compileTGRCircuit C 2).wireCount : ℝ) ≤ (n : ℝ) ^ ((3 / 2 : ℝ) - γ) :=
    (show ((compileTGRCircuit C 2).wireCount : ℝ) ≤ (C.wires : ℝ) by exact_mod_cast hwc).trans hw
  have hmain := hthm n hn (compileTGRCircuit C 2) hcw
  have heq_c : C.eval = (compileTGRCircuit C 2).eval := funext (fun x => (hev x).symm)
  have heq_p : (PNP.ThresholdGateRestrictionCore.parity : Cube n → Bool) = parityBool :=
    funext tgrParity_eq_parityBool
  rwa [heq_c, heq_p]

/-- **Unconditional Superlinear `TC^0` Wire Lower Bound for `PARITY_n`
(`css16_unconditional_parity_superlinear_wire_lb`):**
For every constant depth `d ≥ 1`, there exists `N_0` (`2 ≤ N_0`) such that for all `n ≥ N_0`,
every arbitrary-integer-weight `C : PNP.ThresholdGateRestrictionCore.Circuit n` of depth `≤ d`
computing `PARITY_n ⊕ b` has strictly more than `n^{1 + 64^{-(2d - 1)}}` wires (with zero
`IPSLayerCollapse` hypothesis). -/
theorem css16_unconditional_parity_superlinear_wire_lb (d : ℕ) (hd : 1 ≤ d) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ n ≥ N0, ∀ C : PNP.ThresholdGateRestrictionCore.Circuit n, ∀ b : Bool,
      C.depth ≤ d → (∀ x, C.eval x = xor (PNP.ThresholdGateRestrictionCore.parity x) b) →
        (n : ℝ) ^ (1 + css16WireExp d) < (C.wires : ℝ) := by
  obtain ⟨N0_corr, hN0_2, hcorr⟩ := css16_tgr_depth_d_parity_corr hd
  let M : ℕ := 64 ^ (2 * d - 1)
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ 64 (by omega)
  let N0 : ℕ := max N0_corr (7 ^ M)
  refine ⟨N0, hN0_2.trans (le_max_left _ _), fun n hn C b hdep hexact => ?_⟩
  by_contra hle
  have hw : (C.wires : ℝ) ≤ (n : ℝ) ^ (1 + css16WireExp d) := not_lt.mp hle
  have hub := hcorr n ((le_max_left _ _).trans hn) C hdep hw
  have heq_p : (PNP.ThresholdGateRestrictionCore.parity : Cube n → Bool) = parityBool :=
    funext tgrParity_eq_parityBool
  rw [heq_p] at hub
  have hc1 : boolCorr C.eval parityBool = 1 :=
    boolCorr_eq_one_of_eq_xor_parity C.eval b (fun x => by rw [hexact x, ← tgrParity_eq_parityBool])
  rw [hc1] at hub
  -- Show `6 * n^{-ε_d} ≤ 6 / 7 < 1` since `n ≥ 7^M` and `M * ε_d = 1`.
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := hN0_2.trans ((le_max_left _ _).trans hn)
    positivity
  have hM_eps : (M : ℝ) * css16WireExp d = 1 := by
    unfold css16WireExp
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    dsimp [M]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have h7_le : (7 : ℝ) ≤ (n : ℝ) ^ css16WireExp d := by
    have hpow : ((7 : ℝ) ^ M) ≤ (n : ℝ) := by
      have hnat : 7 ^ M ≤ n := (le_max_right _ _).trans hn
      exact_mod_cast hnat
    calc (7 : ℝ)
        = ((7 : ℝ) ^ M) ^ css16WireExp d := by
          rw [← Real.rpow_natCast 7 M, ← Real.rpow_mul (by norm_num), hM_eps, Real.rpow_one]
      _ ≤ (n : ℝ) ^ css16WireExp d :=
          Real.rpow_le_rpow (by positivity) hpow (by unfold css16WireExp; positivity)
  have hmul := mul_le_mul_of_nonneg_right h7_le
    (Real.rpow_pos_of_pos hn_pos (- css16WireExp d)).le
  rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero] at hmul
  linarith

/-- **Unconditional Superlinear `TC^0` Wire Lower Bound for the `S_5` Word Problem
(`css16_unconditional_s5_word_superlinear_wire_lb`):**
For every constant depth `d ≥ 1`, there exists `N_0` (`2 ≤ N_0`) such that for all `n ≥ N_0`,
every arbitrary-integer-weight `C : PNP.ThresholdGateRestrictionCore.Circuit (7 * n)` of depth
`≤ d` computing `wordProblemS5Word` (`ComputesS5Word C`) has strictly more than
`n^{1 + 64^{-(2d - 1)}}` wires (unconditionally, with zero `IPSLayerCollapse` hypothesis). -/
theorem css16_unconditional_s5_word_superlinear_wire_lb (d : ℕ) (hd : 1 ≤ d) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ n ≥ N0,
      ∀ C : PNP.ThresholdGateRestrictionCore.Circuit (7 * n),
        C.depth ≤ d → PNP.TC0WireVsGateFrontierAtlas.ComputesS5Word C →
          (n : ℝ) ^ (1 + css16WireExp d) < (C.wires : ℝ) := by
  obtain ⟨N0, hN0_2, hpar⟩ := css16_unconditional_parity_superlinear_wire_lb d hd
  refine ⟨N0, hN0_2, fun n hn C hdep hS5 => ?_⟩
  obtain ⟨hdep_r, hw_r, hev_r⟩ := PNP.TC0WireVsGateFrontierAtlas.s5_restrict_parity C hS5
  have hlt := hpar n hn (PNP.ThresholdGateRestrictionCore.restrict C
    (PNP.TC0WireVsGateFrontierAtlas.s5Proj n)) false (hdep_r.trans hdep) hev_r
  exact lt_of_lt_of_le hlt (by exact_mod_cast hw_r)

end PNP.CSS16DepthDWireCorrelationTheorem
