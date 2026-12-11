/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EGMR20HoeffdingBernoulliMidCore
import PNP.KP17HypergeometricBoundsCore
import PNP.CSS16Depth2AndABFRCore

/-!
# EGMR '20 Beck–Fiala Discrepancy & Hypergeometric Resampling (`Lemma 6`, `Lemma 7`, `Claim 8`)

This module formalizes Section 3.1 (`Lemma 6`, `Claim 8`) and Section 4 (`Lemma 7`) of
Christian Engels, Mohit Garg, Kazuhisa Makino, and Anup Rao, *On Expressing Majority as a
Majority of Majorities* (*SIAM J. Discrete Math.* 34(2):1303–1314, 2020,
`https://doi.org/10.1137/18m1223599`; ECCC `TR17-174`,
`https://eccc.weizmann.ac.il/report/2017/174/`), with zero external black-boxes and zero `Spec`
wrappers.

## Architecture and Verified Repairs

1. **Multiplicity-Preserving `Fin t` Gate Families & Criticality (`Section 1`):**
   - Represents the `t` bottom majority gates as an explicit `Fin t`-indexed family
     `S : Fin t → Finset (Fin n)`, preserving wire multiplicity `m = ∑ g, (S g).card` even when
     distinct bottom gates share identical variable sets.
   - Defines `signedGateSum`, `IsBalanced` (`signedSum x ∈ {0, 1}` iff `hammingWeight x = (n + 1) / 2`),
     `criticalGates S x u r`, and `criticalCount S x u r`.
2. **Beck–Fiala Iterative Coordinate Fixing & `Lemma 7` (`Section 2`, `[TR17-174-E2]`):**
   - Replaces unguarded rank arguments with `Nat.strong_rec` over unfixed variables in
     `Finset.univ.erase u` using `CSS16Depth2AndABFRCore.exists_nonzero_kernel_vec`, automatically
     terminating whenever `|(G u)| ≥ n - 1` (`[TR17-174-E2]` guard).
   - Evaluates the randomized rounding distribution on `T ∩ R(g)` (`bernoulliProb_signedSubsetSum_near_mean_ge`),
     handling empty intersections `T ∩ R(g) = ∅` directly with probability `1` (`[TR17-174-E2]`).
   - Averages and flips non-`u` coordinates if needed to obtain `y : Assign n` with `y u = false` and
     `criticalCount S y u (-1) ≥ (1 / 10) * √(m / n)`.
3. **Hypergeometric Resampling, `Claim 8`, and Repaired `Lemma 6` (`Section 3`, `[TR17-174-E3]`):**
   - Picks `Q ⊆ criticalGates S y u (-1)` of size `min ⌈(1/10)√(m/n)⌉ ⌊n/(8k)⌋` (`≥ 1` when
     `8k ≤ n` and `m ≥ 1`), ensuring `u ∉ U` (`v, w ≠ u`).
   - Proves `Claim 8` via parity-uniqueness of critical intersection size `|T ∩ S(g)_U|` and
     `KP17HypergeometricBoundsCore.lemma3_hypergeom_le` (`ε = 1/4`, `c₃ = 384/7`), combined with
     Markov (`c₄ = 23040/7`), `(t_U / M)² ≥ 1/9`, and `1/9 - 8/(7n) > 1/10` for all `n ≥ 103`
     (`[TR17-174-E3]` repair, alongside the `n = 102` falsification boundary check).
-/

set_option autoImplicit false

namespace PNP.EGMR20BeckFialaCriticalDiscrepancyCore

open scoped BigOperators
open Finset
open PNP.IK10MomentMethodChernoffCore (probEvent unifProbDist)
open PNP.KP17MajorityFormulaPrelimsCore
open PNP.KP17HypergeometricBoundsCore
open PNP.CSS16Depth2AndABFRCore (exists_nonzero_kernel_vec)
open PNP.EGMR20HoeffdingBernoulliMidCore

/-! ## Section 1: Gate Families, Wire Multiplicity, Balance, and Criticality -/

section Prelims

/-- Indices of bottom gates `g : Fin t` that read input variable `u : Fin n`. -/
def gateReads {n t : Nat} (S : Fin t → Finset (Fin n)) (u : Fin n) : Finset (Fin t) :=
  Finset.univ.filter fun g : Fin t => u ∈ S g

/-- Total number of bottom wires `m = ∑ g, |S(g)|`, counted with gate multiplicity. -/
def wireCount {n t : Nat} (S : Fin t → Finset (Fin n)) : Nat :=
  ∑ g : Fin t, (S g).card

/-- Double-counting identity `∑ u, |G(u)| = ∑ g, |S(g)| = m`. -/
theorem sum_card_gateReads_eq_wireCount {n t : Nat} (S : Fin t → Finset (Fin n)) :
    ∑ u : Fin n, (gateReads S u).card = wireCount S := by
  unfold gateReads wireCount
  have hl : ∑ u : Fin n, (Finset.univ.filter fun g : Fin t => u ∈ S g).card =
      ∑ u : Fin n, ∑ g : Fin t, if u ∈ S g then 1 else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp
  have hr : ∑ g : Fin t, (S g).card = ∑ g : Fin t, ∑ u : Fin n, if u ∈ S g then 1 else 0 := by
    refine Finset.sum_congr rfl fun g _ => ?_
    have hflt : Finset.univ.filter (fun u : Fin n => u ∈ S g) = S g := by
      ext u; simp
    rw [← hflt]
    simp
  rw [hl, hr, Finset.sum_comm]

/-- Averaging existence: for `1 ≤ n`, some variable `u` is read by at least `m / n` gates. -/
theorem exists_var_gateReads_ge_avg {n t : Nat} (hn : 1 ≤ n)
    (S : Fin t → Finset (Fin n)) :
    ∃ u : Fin n, (wireCount S : ℝ) / (n : ℝ) ≤ ((gateReads S u).card : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_contra hnot
  push Not at hnot
  have hlt : ∑ u : Fin n, ((gateReads S u).card : ℝ) <
      ∑ _u : Fin n, (wireCount S : ℝ) / (n : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ => hnot u
  have hsum_eq : ∑ u : Fin n, ((gateReads S u).card : ℝ) = (wireCount S : ℝ) := by
    exact_mod_cast sum_card_gateReads_eq_wireCount S
  have havg_eq : ∑ _u : Fin n, (wireCount S : ℝ) / (n : ℝ) = (wireCount S : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  linarith [hlt, hsum_eq, havg_eq]

/-- Signed `{+1, -1}` sum `∑_{j ∈ T} (if x j then +1 else -1)` over a coordinate set `T`. -/
def signedGateSum {n : Nat} (x : Assign n) (T : Finset (Fin n)) : Int :=
  ∑ j ∈ T, if x j then (1 : Int) else -1

/-- Relates `signedGateSum x T` to `2 * weightOn T x - |T|`. -/
theorem signedGateSum_eq_two_mul_weightOn_sub {n : Nat} (x : Assign n) (T : Finset (Fin n)) :
    signedGateSum x T = 2 * (weightOn T x : Int) - (T.card : Int) := by
  unfold signedGateSum weightOn
  have h1 : ∑ j ∈ T, (if x j then (1 : Int) else -1) =
      ∑ j ∈ T, (2 * (if x j then (1 : Int) else 0) - 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    cases x j <;> simp
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hflt : (∑ j ∈ T, (if x j then (1 : Int) else 0)) =
      ((T.filter fun i => x i = true).card : Int) := by
    simp
  rw [hflt]

/-- Complementing `x` negates `signedGateSum x T`. -/
theorem signedGateSum_compAssign {n : Nat} (x : Assign n) (T : Finset (Fin n)) :
    signedGateSum (compAssign x) T = -signedGateSum x T := by
  unfold signedGateSum compAssign
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases x j <;> simp

/-- Splits `signedGateSum x T` across `T ∩ F` and `T \ F`. -/
theorem signedGateSum_split {n : Nat} (x : Assign n) (T F : Finset (Fin n)) :
    signedGateSum x T = signedGateSum x (T ∩ F) + signedGateSum x (T \ F) := by
  unfold signedGateSum
  have hdisj : Disjoint (T ∩ F) (T \ F) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
  have hunion : (T ∩ F) ∪ (T \ F) = T := by
    ext j; by_cases hj : j ∈ F <;> simp [hj]
  conv_lhs => rw [← hunion]
  exact Finset.sum_union hdisj

/-- Splits out coordinate `u ∈ T` from `signedGateSum x T`. -/
theorem signedGateSum_insert_erase {n : Nat} (x : Assign n) {T : Finset (Fin n)} {u : Fin n}
    (hu : u ∈ T) :
    signedGateSum x T = (if x u then (1 : Int) else -1) + signedGateSum x (T.erase u) := by
  unfold signedGateSum
  exact (Finset.add_sum_erase T (fun j => if x j then (1 : Int) else -1) hu).symm

/-- `majOn T x = true` iff `0 ≤ signedGateSum x T`. -/
theorem majOn_iff_signedGateSum_nonneg {n : Nat} (x : Assign n) (T : Finset (Fin n)) :
    majOn T x = true ↔ 0 ≤ signedGateSum x T := by
  unfold majOn
  rw [decide_eq_true_eq, signedGateSum_eq_two_mul_weightOn_sub]
  omega

/-- `majN n x = true` iff `0 ≤ signedSum x`. -/
theorem majN_iff_signedSum_nonneg {n : Nat} (x : Assign n) :
    majN n x = true ↔ 0 ≤ signedSum x := by
  rw [majN_eq_true_iff]
  unfold signedSum
  omega

/-- Balanced input predicate (`∑_i x_i ∈ {0, 1}` in `{+1, -1}` encoding). -/
def IsBalanced {n : Nat} (x : Assign n) : Prop :=
  signedSum x = 0 ∨ signedSum x = 1

/-- `IsBalanced x` iff `hammingWeight x = (n + 1) / 2`. -/
theorem isBalanced_iff_hammingWeight {n : Nat} (x : Assign n) :
    IsBalanced x ↔ hammingWeight x = (n + 1) / 2 := by
  unfold IsBalanced signedSum
  omega

/-- Every balanced input evaluates `majN n` to `true`. -/
theorem isBalanced_majN_true {n : Nat} {x : Assign n} (hx : IsBalanced x) :
    majN n x = true := by
  rw [majN_eq_true_iff, (isBalanced_iff_hammingWeight x).mp hx]

/-- Flipping any `true` coordinate in a balanced input yields `majN n = false` for `1 ≤ n`. -/
theorem isBalanced_flip_true_false {n : Nat} (hn : 1 ≤ n) {x : Assign n} (hx : IsBalanced x)
    {u : Fin n} (hu : x u = true) :
    majN n (flipCoord x u) = false := by
  rw [majN, decide_eq_false_iff_not, not_le, hammingWeight_flipCoord,
    ite_eq_left_of_eq_true _ _ (eq_true hu), (isBalanced_iff_hammingWeight x).mp hx]
  omega

/-- `r`-critical bottom gates reading `u` under `x`: `g ∈ G(u)` with `∑_{S(g)} x_j - 2r ∈ {0, 1}`. -/
def criticalGates {n t : Nat} (S : Fin t → Finset (Fin n)) (x : Assign n) (u : Fin n)
    (r : Int) : Finset (Fin t) :=
  (gateReads S u).filter fun g : Fin t =>
    signedGateSum x (S g) - 2 * r = 0 ∨ signedGateSum x (S g) - 2 * r = 1

/-- Number `C(x, u, r)` of `r`-critical gates reading `u` under assignment `x`. -/
def criticalCount {n t : Nat} (S : Fin t → Finset (Fin n)) (x : Assign n) (u : Fin n)
    (r : Int) : Nat :=
  (criticalGates S x u r).card

/-- Shifting one coordinate `u` from `false` (`-1`) to `true` (`+1`) keeps `r`-critical gates
contained in `(r)`- or `(r - 1)`-critical gates of the original assignment. -/
theorem criticalGates_flipCoord_false_subset {n t : Nat} (S : Fin t → Finset (Fin n))
    {x : Assign n} {u : Fin n} (hu : x u = false) (z : Fin n) (r : Int) :
    criticalGates S (flipCoord x u) z r ⊆
      criticalGates S x z r ∪ criticalGates S x z (r - 1) := by
  intro g hg
  simp only [criticalGates, Finset.mem_filter, Finset.mem_union] at hg ⊢
  rcases hg with ⟨hg_reads, hg_sum⟩
  have hdiff : signedGateSum (flipCoord x u) (S g) =
      signedGateSum x (S g) + (if u ∈ S g then (2 : Int) else 0) := by
    by_cases hug : u ∈ S g
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hug),
        signedGateSum_insert_erase (flipCoord x u) hug,
        signedGateSum_insert_erase x hug, flipCoord_self, hu]
      have hcongr : signedGateSum (flipCoord x u) ((S g).erase u) =
          signedGateSum x ((S g).erase u) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [flipCoord_ne x (Finset.ne_of_mem_erase hj)]
      have h1 : (if (!false) = true then (1 : Int) else -1) = 1 := rfl
      have h2 : (if false = true then (1 : Int) else -1) = -1 := rfl
      rw [hcongr, h1, h2]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hug)]
      have hcongr : signedGateSum (flipCoord x u) (S g) = signedGateSum x (S g) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ u := fun heq => hug (heq ▸ hj)
        rw [flipCoord_ne x hne]
      rw [hcongr, add_zero]
  by_cases hug : u ∈ S g
  · right
    refine ⟨hg_reads, ?_⟩
    rw [hdiff, ite_eq_left_of_eq_true _ _ (eq_true hug)] at hg_sum
    omega
  · left
    refine ⟨hg_reads, ?_⟩
    rw [hdiff, ite_eq_right_of_eq_false _ _ (eq_false hug), add_zero] at hg_sum
    exact hg_sum

end Prelims

/-! ## Section 2: Beck–Fiala Discrepancy & `[TR17-174-E2]` Repaired `Lemma 7` -/

section Lemma7

/-- Explicit constant `c₂ = c₀ / 2 = 1 / 10` for `Lemma 7`. -/
noncomputable def beckFialaConst : ℝ := hoeffdingConst0 / 2

/-- `beckFialaConst > 0`. -/
theorem beckFialaConst_pos : 0 < beckFialaConst := by
  dsimp only [beckFialaConst]
  exact div_pos hoeffdingConst0_pos (by norm_num)

private theorem sum_finset_indicator_eq {n : Nat} (R T : Finset (Fin n)) (c : Fin n → ℝ)
    (hc_supp : ∀ j, j ∉ T → c j = 0) :
    ∑ j ∈ R, c j = ∑ j ∈ T, c j * (if j ∈ R then (1 : ℝ) else 0) := by
  have hl : ∑ j ∈ R, c j = ∑ j ∈ R ∩ T, c j := by
    rw [← Finset.sum_sdiff Finset.inter_subset_left]
    have hdiff_eq : R \ (R ∩ T) = R \ T := by ext j; simp
    have hz : ∑ j ∈ R \ T, c j = 0 := Finset.sum_eq_zero fun j hj =>
      hc_supp j (Finset.mem_sdiff.mp hj).2
    rw [hdiff_eq, hz, zero_add]
  have hr : ∑ j ∈ T, c j * (if j ∈ R then (1 : ℝ) else 0) = ∑ j ∈ R ∩ T, c j := by
    have hsplit : ∑ j ∈ T, c j * (if j ∈ R then (1 : ℝ) else 0) =
        ∑ j ∈ T ∩ R, c j * (if j ∈ R then (1 : ℝ) else 0) +
          ∑ j ∈ T \ R, c j * (if j ∈ R then (1 : ℝ) else 0) := by
      have hdisj : Disjoint (T ∩ R) (T \ R) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 =>
          (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
      have hun : (T ∩ R) ∪ (T \ R) = T := by
        ext j; by_cases hj : j ∈ R <;> simp [hj]
      conv_lhs => rw [← hun]
      exact Finset.sum_union hdisj
    rw [hsplit]
    have h1 : ∑ j ∈ T ∩ R, c j * (if j ∈ R then (1 : ℝ) else 0) = ∑ j ∈ R ∩ T, c j := by
      rw [Finset.inter_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_inter.mp hj).1), mul_one]
    have h2 : ∑ j ∈ T \ R, c j * (if j ∈ R then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.mem_sdiff.mp hj).2), mul_zero]
    rw [h1, h2, add_zero]
  rw [hl, hr]

private theorem beckFiala_round_step {n t : Nat} (u : Fin n) (G : Finset (Fin t))
    (R : Fin t → Finset (Fin n)) (xv : Fin n → ℝ)
    (hxv : ∀ j, -1 ≤ xv j ∧ xv j ≤ 1)
    (hsum : ∀ g ∈ G, ∑ j ∈ R g, xv j = 0)
    (hlt : G.card < ((Finset.univ.erase u).filter fun j => -1 < xv j ∧ xv j < 1).card) :
    ∃ xv' : Fin n → ℝ,
      (∀ j, -1 ≤ xv' j ∧ xv' j ≤ 1) ∧
      (∀ g ∈ G, ∑ j ∈ R g, xv' j = 0) ∧
      ((Finset.univ.erase u).filter fun j => -1 < xv' j ∧ xv' j < 1).card <
        ((Finset.univ.erase u).filter fun j => -1 < xv j ∧ xv j < 1).card := by
  let T := (Finset.univ.erase u).filter fun j => -1 < xv j ∧ xv j < 1
  let M : Fin t → Fin n → ℝ := fun g j => if j ∈ R g then (1 : ℝ) else 0
  obtain ⟨c, ⟨b0, hb0_T, hcb0⟩, hc_supp, hc_zero⟩ := exists_nonzero_kernel_vec M G T hlt
  let nz := T.filter fun j => c j ≠ 0
  have hnz_ne : nz.Nonempty := ⟨b0, Finset.mem_filter.mpr ⟨hb0_T, hcb0⟩⟩
  let stepLen : Fin n → ℝ := fun j =>
    if 0 < c j then (1 - xv j) / c j else (1 + xv j) / (-c j)
  have hstep_pos : ∀ j ∈ nz, 0 < stepLen j := by
    intro j hj
    have hjT : j ∈ T := (Finset.mem_filter.mp hj).1
    have hc_ne : c j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hxv_j : -1 < xv j ∧ xv j < 1 := (Finset.mem_filter.mp hjT).2
    dsimp only [stepLen]
    by_cases hcp : 0 < c j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcp)]
      exact div_pos (by linarith) hcp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcp)]
      have hcn : c j < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc_ne
      exact div_pos (by linarith) (by linarith)
  obtain ⟨j0, hj0_nz, hj0_min⟩ := Finset.exists_min_image nz stepLen hnz_ne
  let δ : ℝ := stepLen j0
  have hδ_pos : 0 < δ := hstep_pos j0 hj0_nz
  let xv' : Fin n → ℝ := fun j => xv j + δ * c j
  have hxv'_bounds : ∀ j, -1 ≤ xv' j ∧ xv' j ≤ 1 := by
    intro j
    by_cases hj_nz : j ∈ nz
    · have hj_le : δ ≤ stepLen j := hj0_min j hj_nz
      have hc_ne : c j ≠ 0 := (Finset.mem_filter.mp hj_nz).2
      dsimp only [xv', stepLen] at hj_le ⊢
      by_cases hcp : 0 < c j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcp)] at hj_le
        have hδc : δ * c j ≤ 1 - xv j := (le_div_iff₀ hcp).mp hj_le
        have h1 : -1 ≤ xv j + δ * c j := by nlinarith [(hxv j).1]
        have h2 : xv j + δ * c j ≤ 1 := by linarith
        exact ⟨h1, h2⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcp)] at hj_le
        have hcn : 0 < -c j := by linarith [lt_of_le_of_ne (not_lt.mp hcp) hc_ne]
        have hδc : δ * (-c j) ≤ 1 + xv j := (le_div_iff₀ hcn).mp hj_le
        have h1 : -1 ≤ xv j + δ * c j := by linarith
        have h2 : xv j + δ * c j ≤ 1 := by nlinarith [(hxv j).2]
        exact ⟨h1, h2⟩
    · have hcj : c j = 0 := by
        by_cases hjT : j ∈ T
        · by_contra hc_ne; exact hj_nz (Finset.mem_filter.mpr ⟨hjT, hc_ne⟩)
        · exact hc_supp j hjT
      dsimp only [xv']
      rw [hcj, mul_zero, add_zero]
      exact hxv j
  have hxv'_sum : ∀ g ∈ G, ∑ j ∈ R g, xv' j = 0 := by
    intro g hg
    dsimp only [xv']
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum g hg, zero_add]
    rw [sum_finset_indicator_eq (R g) T c hc_supp]
    have hker := hc_zero g hg
    dsimp only [M] at hker
    rw [hker, mul_zero]
  let T' := (Finset.univ.erase u).filter fun j => -1 < xv' j ∧ xv' j < 1
  have hsub : T' ⊆ T.erase j0 := by
    intro j hj
    have hj_mem := Finset.mem_filter.mp hj
    have hj_u : j ∈ Finset.univ.erase u := hj_mem.1
    have hj_rng : -1 < xv' j ∧ xv' j < 1 := hj_mem.2
    have hjj0 : j ≠ j0 := by
      intro heq
      subst heq
      have hj0_ne : c j ≠ 0 := (Finset.mem_filter.mp hj0_nz).2
      dsimp only [xv', δ, stepLen] at hj_rng
      by_cases hcp : 0 < c j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcp)] at hj_rng
        have heq1 : xv j + (1 - xv j) / c j * c j = 1 := by
          field_simp [hcp.ne']; ring
        linarith [hj_rng.2, heq1]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcp)] at hj_rng
        have hcn : -c j ≠ 0 := by linarith [lt_of_le_of_ne (not_lt.mp hcp) hj0_ne]
        have heq1 : xv j + (1 + xv j) / (-c j) * c j = -1 := by
          field_simp [hcn]; ring
        linarith [hj_rng.1, heq1]
    have hjT : j ∈ T := by
      by_contra hnot
      have hcj : c j = 0 := hc_supp j hnot
      have hxv_eq : xv' j = xv j := by dsimp only [xv']; rw [hcj, mul_zero, add_zero]
      rw [hxv_eq] at hj_rng
      exact hnot (Finset.mem_filter.mpr ⟨hj_u, hj_rng⟩)
    exact Finset.mem_erase.mpr ⟨hjj0, hjT⟩
  have hj0_T : j0 ∈ T := (Finset.mem_filter.mp hj0_nz).1
  have hcard_lt : T'.card < T.card := by
    refine lt_of_le_of_lt (Finset.card_le_card hsub) ?_
    exact Finset.card_erase_lt_of_mem hj0_T
  exact ⟨xv', hxv'_bounds, hxv'_sum, hcard_lt⟩

private theorem beckFiala_fixing_exists {n t : Nat} (u : Fin n) (G : Finset (Fin t))
    (R : Fin t → Finset (Fin n)) :
    ∃ xv : Fin n → ℝ,
      (∀ j, -1 ≤ xv j ∧ xv j ≤ 1) ∧
      (∀ g ∈ G, ∑ j ∈ R g, xv j = 0) ∧
      ((Finset.univ.erase u).filter fun j => -1 < xv j ∧ xv j < 1).card ≤ G.card := by
  have hrec : ∀ k : Nat, ∀ xv : Fin n → ℝ,
      (∀ j, -1 ≤ xv j ∧ xv j ≤ 1) →
      (∀ g ∈ G, ∑ j ∈ R g, xv j = 0) →
      ((Finset.univ.erase u).filter fun j => -1 < xv j ∧ xv j < 1).card ≤ k →
      ∃ xv' : Fin n → ℝ,
        (∀ j, -1 ≤ xv' j ∧ xv' j ≤ 1) ∧
        (∀ g ∈ G, ∑ j ∈ R g, xv' j = 0) ∧
        ((Finset.univ.erase u).filter fun j => -1 < xv' j ∧ xv' j < 1).card ≤ G.card := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro xv hxv hsum hle
        by_cases hgt : G.card < ((Finset.univ.erase u).filter fun j => -1 < xv j ∧ xv j < 1).card
        · obtain ⟨xv1, hxv1, hsum1, hcard1⟩ := beckFiala_round_step u G R xv hxv hsum hgt
          have hcard1_le : ((Finset.univ.erase u).filter fun j => -1 < xv1 j ∧ xv1 j < 1).card ≤
              ((Finset.univ.erase u).filter fun j => -1 < xv j ∧ xv j < 1).card - 1 := by
            omega
          have hlt_k : ((Finset.univ.erase u).filter fun j => -1 < xv j ∧ xv j < 1).card - 1 < k := by
            omega
          exact ih _ hlt_k xv1 hxv1 hsum1 hcard1_le
        · exact ⟨xv, hxv, hsum, not_lt.mp hgt⟩
  exact hrec n (fun _ => 0) (fun _ => by norm_num) (fun _ _ => by simp)
    (le_trans (Finset.card_filter_le _ _) (le_trans Finset.card_erase_le (by simp)))

/-- **`TR17-174` Lemma 7 (`beckFiala_lemma7_critical_lb`, `[TR17-174-E2]` Repaired):**
For any `1 ≤ n`, `1 ≤ t`, and bottom gate family `S : Fin t → Finset (Fin n)` with nonempty
support on every gate, there exist a coordinate `u : Fin n` and an assignment `y : Assign n` such
that `y u = false` and `criticalCount S y u (-1) ≥ (1 / 10) * √(m / n)`. -/
theorem beckFiala_lemma7_critical_lb {n t : Nat} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (S : Fin t → Finset (Fin n)) (hS_pos : ∀ g : Fin t, 0 < (S g).card) :
    ∃ (u : Fin n) (y : Assign n),
      y u = false ∧
      beckFialaConst * Real.sqrt ((wireCount S : ℝ) / (n : ℝ)) ≤
        (criticalCount S y u (-1) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨u, hu_avg⟩ := exists_var_gateReads_ge_avg hn S
  let G := gateReads S u
  let l := G.card
  have hm_pos : 1 ≤ wireCount S := by
    let g0 : Fin t := ⟨0, ht⟩
    have hmem : g0 ∈ Finset.univ := Finset.mem_univ g0
    calc 1 ≤ (S g0).card := hS_pos g0
      _ ≤ ∑ g : Fin t, (S g).card :=
          Finset.single_le_sum (f := fun g : Fin t => (S g).card) (fun _ _ => Nat.zero_le _) hmem
  have hl_pos : 1 ≤ l := by
    have h0 : (0 : ℝ) < (wireCount S : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hm_pos) hn_pos
    have h0' : (0 : ℝ) < (l : ℝ) := lt_of_lt_of_le h0 hu_avg
    exact_mod_cast h0'
  have hl_pos_r : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_pos
  let R : Fin t → Finset (Fin n) := fun g => (S g).erase u
  obtain ⟨xv, hxv_bounds, hxv_sum, hT_le⟩ := beckFiala_fixing_exists u G R
  let T := (Finset.univ.erase u).filter fun j => -1 < xv j ∧ xv j < 1
  change T.card ≤ l at hT_le
  let pv : Fin n → ℝ := fun j => (xv j + 1) / 2
  have hpv : ∀ j, 0 ≤ pv j ∧ pv j ≤ 1 := fun j => by
    dsimp only [pv]; constructor <;> linarith [(hxv_bounds j).1, (hxv_bounds j).2]
  have hsupp_fix : ∀ (z : Assign n), bernoulliPMF pv z ≠ 0 →
      ∀ j, j ≠ u → j ∉ T → (if z j then (1 : ℝ) else -1) = xv j := by
    intro z hpmf j hju hjT
    have hbd : xv j = -1 ∨ xv j = 1 := by
      by_contra hnot
      push Not at hnot
      have h1 : -1 < xv j := lt_of_le_of_ne (hxv_bounds j).1 (Ne.symm hnot.1)
      have h2 : xv j < 1 := lt_of_le_of_ne (hxv_bounds j).2 hnot.2
      exact hjT (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hju, Finset.mem_univ j⟩, h1, h2⟩)
    rcases hbd with hneg | hpos
    · have hpj : pv j = 0 := by dsimp only [pv]; rw [hneg]; ring
      have hzf : z j = false := by
        by_contra hzt
        have hzt' : z j = true := Bool.eq_true_of_not_eq_false hzt
        apply hpmf
        unfold bernoulliPMF
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [ite_eq_left_of_eq_true _ _ (eq_true hzt'), hpj]
      simp [hzf, hneg]
    · have hpj : pv j = 1 := by dsimp only [pv]; rw [hpos]; ring
      have hzt : z j = true := by
        by_contra hzf
        have hzf' : z j = false := Bool.eq_false_iff.mpr hzf
        apply hpmf
        unfold bernoulliPMF
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hzf'])), hpj]
        ring
      simp [hzt, hpos]
  have hgate_prob : ∀ g ∈ G,
      hoeffdingConst0 / Real.sqrt (l : ℝ) ≤
        bernoulliEventProb pv (fun z => |signedGateSum z (R g)| ≤ 1) := by
    intro g hg
    by_cases hTR : (T ∩ R g).Nonempty
    · have hTR_le : (T ∩ R g).card ≤ l := le_trans (Finset.card_le_card Finset.inter_subset_left) hT_le
      have hTR_pos : 1 ≤ (T ∩ R g).card := Finset.card_pos.mpr hTR
      let zfix : Fin n → Int := fun j => if xv j = 1 then 1 else -1
      have hzfix_eq : ∀ j ∈ R g \ T, (zfix j : ℝ) = xv j := by
        intro j hj
        have hjR : j ∈ R g := (Finset.mem_sdiff.mp hj).1
        have hjT : j ∉ T := (Finset.mem_sdiff.mp hj).2
        have hju : j ≠ u := Finset.ne_of_mem_erase hjR
        have hbd : xv j = -1 ∨ xv j = 1 := by
          by_contra hnot
          push Not at hnot
          exact hjT (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hju, Finset.mem_univ j⟩,
            lt_of_le_of_ne (hxv_bounds j).1 (Ne.symm hnot.1),
            lt_of_le_of_ne (hxv_bounds j).2 hnot.2⟩)
        rcases hbd with hneg | hpos
        · have hneg1 : xv j ≠ 1 := by linarith
          have hz : zfix j = -1 := by
            dsimp only [zfix]
            split_ifs with h
            · exact absurd h hneg1
            · rfl
          rw [hz, hneg]
          norm_num
        · have hz : zfix j = 1 := by
            dsimp only [zfix]
            simp [hpos]
          rw [hz, hpos]
          norm_num
      let μ : Int := - ∑ j ∈ R g \ T, zfix j
      have hμ : ∑ j ∈ T ∩ R g, (2 * pv j - 1) = (μ : ℝ) := by
        have h2p : ∀ j, 2 * pv j - 1 = xv j := fun j => by dsimp only [pv]; ring
        have hsplit : ∑ j ∈ R g, xv j =
            ∑ j ∈ T ∩ R g, xv j + ∑ j ∈ R g \ T, xv j := by
          have hdisj : Disjoint (T ∩ R g) (R g \ T) :=
            Finset.disjoint_left.mpr fun j h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
          have hun : (T ∩ R g) ∪ (R g \ T) = R g := by
            ext j; by_cases hj : j ∈ T <;> simp [hj]
          conv_lhs => rw [← hun]
          exact Finset.sum_union hdisj
        have h0 := hxv_sum g hg
        rw [hsplit] at h0
        have hsum_eq : ∑ j ∈ T ∩ R g, (2 * pv j - 1) = - ∑ j ∈ R g \ T, xv j := by
          calc ∑ j ∈ T ∩ R g, (2 * pv j - 1)
              = ∑ j ∈ T ∩ R g, xv j := Finset.sum_congr rfl fun j _ => h2p j
            _ = - ∑ j ∈ R g \ T, xv j := by linarith
        rw [hsum_eq]
        dsimp only [μ]
        push_cast
        rw [Finset.sum_congr rfl fun j hj => (hzfix_eq j hj).symm]
      have hthm4 := bernoulliProb_signedSubsetSum_near_mean_ge (T ∩ R g) hTR pv hpv μ hμ
      have hsqrt_le : hoeffdingConst0 / Real.sqrt (l : ℝ) ≤
          hoeffdingConst0 / Real.sqrt ((T ∩ R g).card : ℝ) :=
        div_le_div_of_nonneg_left hoeffdingConst0_pos.le (by positivity)
          (Real.sqrt_le_sqrt (by exact_mod_cast hTR_le))
      refine le_trans hsqrt_le (le_trans hthm4 ?_)
      unfold bernoulliEventProb
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hpmf : bernoulliPMF pv z = 0
      · simp [hpmf]
      · have hsum_z : signedGateSum z (R g) =
            -(μ - ∑ j ∈ T ∩ R g, if z j then (1 : Int) else -1) := by
          have hdisj : Disjoint (T ∩ R g) (R g \ T) :=
            Finset.disjoint_left.mpr fun j h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
          have hun : (T ∩ R g) ∪ (R g \ T) = R g := by
            ext j; by_cases hj : j ∈ T <;> simp [hj]
          unfold signedGateSum
          conv_lhs => rw [← hun]
          rw [Finset.sum_union hdisj]
          have hrest : ∑ j ∈ R g \ T, (if z j then (1 : Int) else -1) = -μ := by
            have hz_fix : ∀ j ∈ R g \ T,
                (if z j = true then (1 : ℝ) else -1) = (zfix j : ℝ) := by
              intro j hj
              have hjR : j ∈ R g := (Finset.mem_sdiff.mp hj).1
              have hjT : j ∉ T := (Finset.mem_sdiff.mp hj).2
              exact (hsupp_fix z hpmf j (Finset.ne_of_mem_erase hjR) hjT).trans
                (hzfix_eq j hj).symm
            have hr : (∑ j ∈ R g \ T, (if z j then (1 : Int) else -1 : Int) : Int) =
                ∑ j ∈ R g \ T, zfix j := by
              have hrr : ((∑ j ∈ R g \ T, if z j then (1 : Int) else -1 : Int) : ℝ) =
                  ((∑ j ∈ R g \ T, zfix j : Int) : ℝ) := by
                push_cast
                exact Finset.sum_congr rfl hz_fix
              exact_mod_cast hrr
            dsimp only [μ]
            omega
          rw [hrest]
          omega
        by_cases hcond : |μ - ∑ j ∈ T ∩ R g, if z j then (1 : Int) else -1| ≤ 1
        · have hcond2 : |signedGateSum z (R g)| ≤ 1 := by rw [hsum_z, abs_neg]; exact hcond
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
            ite_eq_left_of_eq_true _ _ (eq_true hcond2)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
          split_ifs
          · exact bernoulliPMF_nonneg hpv z
          · exact le_rfl
    · have hTR_empty : T ∩ R g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTR
      have hev1 : bernoulliEventProb pv (fun z => |signedGateSum z (R g)| ≤ 1) = 1 := by
        rw [← sum_bernoulliPMF_eq_one pv]
        unfold bernoulliEventProb
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hpmf : bernoulliPMF pv z = 0
        · split_ifs <;> simp [hpmf]
        · have hsum_r : ((signedGateSum z (R g) : Int) : ℝ) = 0 := by
            unfold signedGateSum
            push_cast
            have hcongr : ∀ j ∈ R g, (if z j = true then (1 : ℝ) else -1) = xv j := by
              intro j hjR
              have hju : j ≠ u := Finset.ne_of_mem_erase hjR
              have hjT : j ∉ T := fun h => by
                have hmem : j ∈ T ∩ R g := Finset.mem_inter.mpr ⟨h, hjR⟩
                rw [hTR_empty] at hmem
                simp at hmem
              simpa using hsupp_fix z hpmf j hju hjT
            rw [Finset.sum_congr rfl hcongr, hxv_sum g hg]
          have hsum_int : signedGateSum z (R g) = 0 := by exact_mod_cast hsum_r
          have hcond : |signedGateSum z (R g)| ≤ 1 := by rw [hsum_int]; norm_num
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      rw [hev1]
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (l : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hl_pos)
      have hdiv : hoeffdingConst0 / Real.sqrt (l : ℝ) ≤ hoeffdingConst0 :=
        div_le_self hoeffdingConst0_pos.le hsqrt1
      have hle1 : hoeffdingConst0 ≤ 1 := by dsimp only [hoeffdingConst0]; norm_num
      exact le_trans hdiv hle1
  let goodFn : Assign n → Finset (Fin t) := fun z =>
    G.filter fun g => |signedGateSum z (R g)| ≤ 1
  have hexp_sum : hoeffdingConst0 * Real.sqrt (l : ℝ) ≤
      ∑ z : Assign n, bernoulliPMF pv z * ((goodFn z).card : ℝ) := by
    have hsum_g : (l : ℝ) * (hoeffdingConst0 / Real.sqrt (l : ℝ)) ≤
        ∑ g ∈ G, bernoulliEventProb pv (fun z => |signedGateSum z (R g)| ≤ 1) := by
      have hconst := Finset.sum_le_sum hgate_prob
      simpa [l, Finset.sum_const, nsmul_eq_mul] using hconst
    have hlhs_eq : (l : ℝ) * (hoeffdingConst0 / Real.sqrt (l : ℝ)) =
        hoeffdingConst0 * Real.sqrt (l : ℝ) := by
      have hsq := Real.mul_self_sqrt hl_pos_r.le
      have hne : Real.sqrt (l : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hl_pos_r).ne'
      calc (l : ℝ) * (hoeffdingConst0 / Real.sqrt (l : ℝ))
          = (Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ)) * (hoeffdingConst0 / Real.sqrt (l : ℝ)) := by
            rw [hsq]
        _ = hoeffdingConst0 * Real.sqrt (l : ℝ) := by field_simp [hne]
    have hrhs_eq : ∑ g ∈ G, bernoulliEventProb pv (fun z => |signedGateSum z (R g)| ≤ 1) =
        ∑ z : Assign n, bernoulliPMF pv z * ((goodFn z).card : ℝ) := by
      unfold bernoulliEventProb
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hterm : ∑ g ∈ G, (if |signedGateSum z (R g)| ≤ 1 then bernoulliPMF pv z else 0) =
          bernoulliPMF pv z *
            ((G.filter fun g => |signedGateSum z (R g)| ≤ 1).card : ℝ) := by
        have h1 : ∑ g ∈ G, (if |signedGateSum z (R g)| ≤ 1 then bernoulliPMF pv z else 0) =
            ∑ g ∈ G, bernoulliPMF pv z * (if |signedGateSum z (R g)| ≤ 1 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
        rw [h1, ← Finset.mul_sum]
        congr 1
        simp
      exact hterm
    rw [hlhs_eq, hrhs_eq] at hsum_g
    exact hsum_g
  have havg_exists : ∃ z : Assign n,
      hoeffdingConst0 * Real.sqrt (l : ℝ) ≤ ((goodFn z).card : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hsum_lt : ∑ z : Assign n, bernoulliPMF pv z * ((goodFn z).card : ℝ) <
        ∑ z : Assign n, bernoulliPMF pv z * (hoeffdingConst0 * Real.sqrt (l : ℝ)) := by
      let z0 : Assign n := fun _ => false
      have hex_pos : ∃ z : Assign n, 0 < bernoulliPMF pv z := by
        by_contra hall0
        push Not at hall0
        have hall_eq : ∀ z : Assign n, bernoulliPMF pv z = 0 := fun z =>
          le_antisymm (hall0 z) (bernoulliPMF_nonneg hpv z)
        have hsum0 : ∑ z : Assign n, bernoulliPMF pv z = 0 :=
          Finset.sum_eq_zero fun z _ => hall_eq z
        linarith [sum_bernoulliPMF_eq_one pv]
      obtain ⟨zpos, hzpos⟩ := hex_pos
      refine Finset.sum_lt_sum ?_ ⟨zpos, Finset.mem_univ zpos, ?_⟩
      · intro z _
        exact mul_le_mul_of_nonneg_left (hnot z).le (bernoulliPMF_nonneg hpv z)
      · exact mul_lt_mul_of_pos_left (hnot zpos) hzpos
    have hsum1 : ∑ z : Assign n, bernoulliPMF pv z * (hoeffdingConst0 * Real.sqrt (l : ℝ)) =
        hoeffdingConst0 * Real.sqrt (l : ℝ) := by
      rw [← Finset.sum_mul, sum_bernoulliPMF_eq_one pv, one_mul]
    linarith [hexp_sum, hsum_lt, hsum1]
  obtain ⟨z, hz_ge⟩ := havg_exists
  let goodNeg := (goodFn z).filter fun g => signedGateSum z (R g) ≤ 0
  let goodPos := (goodFn z).filter fun g => 0 ≤ signedGateSum z (R g)
  have hsplit_good : (goodFn z).card ≤ goodNeg.card + goodPos.card := by
    have hsub : goodFn z ⊆ goodNeg ∪ goodPos := by
      intro g hg
      simp only [goodNeg, goodPos, Finset.mem_union, Finset.mem_filter]
      rcases le_total (signedGateSum z (R g)) 0 with hle | hge
      · exact Or.inl ⟨hg, hle⟩
      · exact Or.inr ⟨hg, hge⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hsqrt_mn : hoeffdingConst0 * Real.sqrt ((wireCount S : ℝ) / (n : ℝ)) ≤
      hoeffdingConst0 * Real.sqrt (l : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_avg) hoeffdingConst0_pos.le
  by_cases hneg_maj : (goodFn z).card ≤ 2 * goodNeg.card
  · let y : Assign n := fun j => if j = u then false else z j
    have hyu : y u = false := by simp [y]
    have hcrit_sub : goodNeg ⊆ criticalGates S y u (-1) := by
      intro g hg
      have hg_f := Finset.mem_filter.mp hg
      have hg_G : g ∈ G := (Finset.mem_filter.mp hg_f.1).1
      have hg_abs : |signedGateSum z (R g)| ≤ 1 := (Finset.mem_filter.mp hg_f.1).2
      have hg_neg : signedGateSum z (R g) ≤ 0 := hg_f.2
      have hug : u ∈ S g := (Finset.mem_filter.mp hg_G).2
      have hcongr : signedGateSum y (R g) = signedGateSum z (R g) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hju : j ≠ u := Finset.ne_of_mem_erase hj
        simp [y, hju]
      have hsum_y : signedGateSum y (S g) = -1 + signedGateSum z (R g) := by
        rw [signedGateSum_insert_erase y hug, ite_eq_right_of_eq_false _ _ (eq_false (by simp [hyu]))]
        change (-1 : Int) + signedGateSum y (R g) = -1 + signedGateSum z (R g)
        rw [hcongr]
      rw [criticalGates, Finset.mem_filter]
      refine ⟨hg_G, ?_⟩
      rw [abs_le] at hg_abs
      rw [hsum_y]
      omega
    have hcard_crit : ((goodFn z).card : ℝ) / 2 ≤ (criticalCount S y u (-1) : ℝ) := by
      have h1 : (goodFn z).card ≤ 2 * criticalCount S y u (-1) :=
        le_trans hneg_maj (Nat.mul_le_mul_left 2 (Finset.card_le_card hcrit_sub))
      have h1r : ((goodFn z).card : ℝ) ≤ 2 * (criticalCount S y u (-1) : ℝ) := by exact_mod_cast h1
      linarith
    refine ⟨u, y, hyu, ?_⟩
    dsimp only [beckFialaConst]
    linarith [hsqrt_mn, hz_ge, hcard_crit]
  · have hpos_maj : (goodFn z).card ≤ 2 * goodPos.card := by omega
    let y : Assign n := fun j => if j = u then false else !z j
    have hyu : y u = false := by simp [y]
    have hcrit_sub : goodPos ⊆ criticalGates S y u (-1) := by
      intro g hg
      have hg_f := Finset.mem_filter.mp hg
      have hg_G : g ∈ G := (Finset.mem_filter.mp hg_f.1).1
      have hg_abs : |signedGateSum z (R g)| ≤ 1 := (Finset.mem_filter.mp hg_f.1).2
      have hg_pos : 0 ≤ signedGateSum z (R g) := hg_f.2
      have hug : u ∈ S g := (Finset.mem_filter.mp hg_G).2
      have hcongr : signedGateSum y (R g) = -signedGateSum z (R g) := by
        calc signedGateSum y (R g)
            = signedGateSum (compAssign z) (R g) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hju : j ≠ u := Finset.ne_of_mem_erase hj
                simp [y, compAssign, hju]
          _ = -signedGateSum z (R g) := signedGateSum_compAssign z (R g)
      have hsum_y : signedGateSum y (S g) = -1 - signedGateSum z (R g) := by
        rw [signedGateSum_insert_erase y hug, ite_eq_right_of_eq_false _ _ (eq_false (by simp [hyu]))]
        change (-1 : Int) + signedGateSum y (R g) = -1 - signedGateSum z (R g)
        rw [hcongr]
        ring
      rw [criticalGates, Finset.mem_filter]
      refine ⟨hg_G, ?_⟩
      rw [abs_le] at hg_abs
      rw [hsum_y]
      omega
    have hcard_crit : ((goodFn z).card : ℝ) / 2 ≤ (criticalCount S y u (-1) : ℝ) := by
      have h1 : (goodFn z).card ≤ 2 * criticalCount S y u (-1) :=
        le_trans hpos_maj (Nat.mul_le_mul_left 2 (Finset.card_le_card hcrit_sub))
      have h1r : ((goodFn z).card : ℝ) ≤ 2 * (criticalCount S y u (-1) : ℝ) := by exact_mod_cast h1
      linarith
    refine ⟨u, y, hyu, ?_⟩
    dsimp only [beckFialaConst]
    linarith [hsqrt_mn, hz_ge, hcard_crit]

end Lemma7

/-! ## Section 3: Hypergeometric Resampling, `Claim 8`, and `[TR17-174-E3]` Repaired `Lemma 6` -/

section Lemma6

/-- Explicit constant `c₃ = 384 / 7` for `Claim 8`. -/
noncomputable def egmrConstC3 : ℝ := 384 / 7

/-- Explicit constant `c₄ = 60 * c₃ = 23040 / 7` for `Lemma 6` Markov tail bound. -/
noncomputable def egmrConstC4 : ℝ := 60 * egmrConstC3

/-- Explicit polynomial lower-bound constant `c = 1 / 10^50` for `Lemma 6` and `Theorem 1`. -/
noncomputable def egmrConstPoly : ℝ := 1 / 10 ^ 50

/-- `egmrConstC3 > 0`, `egmrConstC4 > 0`, and `egmrConstPoly > 0`. -/
theorem egmrConst_pos :
    0 < egmrConstC3 ∧ 0 < egmrConstC4 ∧ 0 < egmrConstPoly := by
  dsimp only [egmrConstC3, egmrConstC4, egmrConstPoly]
  norm_num

private theorem finset_sum_sqrt_le {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, Real.sqrt (f i) ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, f i) := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]
    simp
  · have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    let A : ℝ := ∑ i ∈ s, Real.sqrt (f i)
    let B : ℝ := ∑ i ∈ s, f i
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i hi => hf i hi
    have hvar : 0 ≤ ∑ i ∈ s, (Real.sqrt (f i) - A / (s.card : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ i ∈ s, (Real.sqrt (f i) - A / (s.card : ℝ)) ^ 2 =
        B - A ^ 2 / (s.card : ℝ) := by
      have hterm : ∀ i ∈ s, (Real.sqrt (f i) - A / (s.card : ℝ)) ^ 2 =
          f i - 2 * (A / (s.card : ℝ)) * Real.sqrt (f i) + (A / (s.card : ℝ)) ^ 2 := by
        intro i hi
        rw [sub_sq, Real.sq_sqrt (hf i hi)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      change B - 2 * (A / (s.card : ℝ)) * A + (s.card : ℝ) * (A / (s.card : ℝ)) ^ 2 =
        B - A ^ 2 / (s.card : ℝ)
      field_simp [hs_pos.ne']
      ring
    rw [hexpand] at hvar
    have hA2_le : A ^ 2 ≤ (s.card : ℝ) * B := by
      have : A ^ 2 / (s.card : ℝ) ≤ B := by linarith
      rwa [div_le_iff₀ hs_pos, mul_comm] at this
    calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA_nn).symm
      _ ≤ Real.sqrt ((s.card : ℝ) * B) := Real.sqrt_le_sqrt hA2_le
      _ = Real.sqrt (s.card : ℝ) * Real.sqrt B := Real.sqrt_mul hs_pos.le B

private noncomputable def sampleAssign {n M t_U : Nat} (y : Assign n) (U_set : Finset (Fin n))
    (eU : Fin M ≃ { j : Fin n // j ∈ U_set }) (T : SubsetCard M t_U) : Assign n :=
  fun i => if hi : i ∈ U_set then decide (eU.symm ⟨i, hi⟩ ∈ T.1) else y i

private theorem sampleAssign_fixed {n M t_U : Nat} (y : Assign n) {F_Q U_set : Finset (Fin n)}
    (hUF : U_set = Finset.univ \ F_Q) (eU : Fin M ≃ { j : Fin n // j ∈ U_set })
    (T : SubsetCard M t_U) {i : Fin n} (hi : i ∈ F_Q) :
    sampleAssign y U_set eU T i = y i := by
  have hnot : i ∉ U_set := by rw [hUF]; simp [hi]
  simp [sampleAssign, hnot]

private theorem sampleAssign_hammingWeight {n M t_U : Nat} (y : Assign n)
    {F_Q U_set : Finset (Fin n)} (hUF : U_set = Finset.univ \ F_Q)
    (eU : Fin M ≃ { j : Fin n // j ∈ U_set }) (T : SubsetCard M t_U) :
    hammingWeight (sampleAssign y U_set eU T) = weightOn F_Q y + t_U := by
  unfold hammingWeight weightOn
  have hpart :
      (Finset.univ.filter fun i : Fin n => sampleAssign y U_set eU T i = true) =
        (F_Q.filter fun i => y i = true) ∪
          (U_set.filter fun i => sampleAssign y U_set eU T i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hi : i ∈ F_Q
    · have hnot : i ∉ U_set := by rw [hUF]; simp [hi]
      simp [hi, hnot, sampleAssign_fixed y hUF eU T hi]
    · have hiU : i ∈ U_set := by rw [hUF]; simp [hi]
      simp [hi, hiU]
  have hdisj : Disjoint (F_Q.filter fun i => y i = true)
      (U_set.filter fun i => sampleAssign y U_set eU T i = true) := by
    refine Finset.disjoint_left.mpr fun i hiF hiU => ?_
    have hm := (Finset.mem_filter.mp hiU).1
    rw [hUF] at hm
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mp hiF).1
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  have hbij : (U_set.filter fun i => sampleAssign y U_set eU T i = true).card = T.1.card := by
    refine Finset.card_bij (fun i hi => eU.symm ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi
      have hm := Finset.mem_filter.mp hi
      have hs := hm.2
      simp only [sampleAssign, hm.1, ↓reduceDIte, decide_eq_true_eq] at hs
      exact hs
    · intro i₁ hi₁ i₂ hi₂ h
      have h' := congrArg (fun j => (eU j).1) h
      simpa using h'
    · intro j hj
      refine ⟨(eU j).1, Finset.mem_filter.mpr ⟨(eU j).2, ?_⟩, ?_⟩
      · simp [sampleAssign, (eU j).2, hj]
      · simp
  rw [hbij, T.2]

private theorem sampleAssign_signedGateSum {n M t_U : Nat} (y : Assign n)
    {F_Q U_set : Finset (Fin n)} (hUF : U_set = Finset.univ \ F_Q)
    (eU : Fin M ≃ { j : Fin n // j ∈ U_set }) (T : SubsetCard M t_U) (Sg : Finset (Fin n)) :
    let SgU : Finset (Fin M) := Finset.univ.filter fun j : Fin M => (eU j).1 ∈ Sg
    signedGateSum (sampleAssign y U_set eU T) Sg =
      signedGateSum y (Sg ∩ F_Q) + 2 * ((T.1 ∩ SgU).card : Int) - (SgU.card : Int) := by
  intro SgU
  rw [signedGateSum_split (sampleAssign y U_set eU T) Sg F_Q]
  have hfixed : signedGateSum (sampleAssign y U_set eU T) (Sg ∩ F_Q) =
      signedGateSum y (Sg ∩ F_Q) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [sampleAssign_fixed y hUF eU T (Finset.mem_inter.mp hj).2]
  have hdiff_eq : Sg \ F_Q = Sg ∩ U_set := by
    ext i; rw [hUF]; simp
  have hU : signedGateSum (sampleAssign y U_set eU T) (Sg \ F_Q) =
      2 * ((T.1 ∩ SgU).card : Int) - (SgU.card : Int) := by
    rw [hdiff_eq]
    unfold signedGateSum
    have heq_sub : ∑ i ∈ Sg ∩ U_set, (if sampleAssign y U_set eU T i then (1 : Int) else -1) =
        ∑ j ∈ SgU, (if j ∈ T.1 then (1 : Int) else -1) := by
      refine Finset.sum_bij (fun i hi => eU.symm ⟨i, (Finset.mem_inter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i hi
        have hm := Finset.mem_inter.mp hi
        simp [SgU, hm.1]
      · intro i₁ hi₁ i₂ hi₂ h
        have h' := congrArg (fun j => (eU j).1) h
        simpa using h'
      · intro j hj
        have hm := (Finset.mem_filter.mp hj).2
        exact ⟨(eU j).1, Finset.mem_inter.mpr ⟨hm, (eU j).2⟩, by simp⟩
      · intro i hi
        have hm := Finset.mem_inter.mp hi
        simp [sampleAssign, hm.2]
    rw [heq_sub]
    have h1 : ∑ j ∈ SgU, (if j ∈ T.1 then (1 : Int) else -1) =
        ∑ j ∈ SgU, (2 * (if j ∈ T.1 then (1 : Int) else 0) - 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ T.1 <;> simp [hj]
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_inter : (∑ j ∈ SgU, (if j ∈ T.1 then (1 : Int) else 0)) =
        ((T.1 ∩ SgU).card : Int) := by
      rw [Finset.sum_boole]
      congr 2
      ext j
      simp [and_comm]
    rw [hcard_inter]
  rw [hfixed, hU]
  ring

private theorem egmr20_claim8_gate_prob_le {n M t_U : Nat} (hn : 4 ≤ n) (_hk1 : 1 ≤ n)
    {k : Nat} (hk_pos : 1 ≤ k) (h8k : 8 * k ≤ n) (y : Assign n)
    {F_Q U_set : Finset (Fin n)} (hUF : U_set = Finset.univ \ F_Q)
    (hFQ_le : 8 * F_Q.card ≤ n)
    (hM_eq : M = U_set.card) (htU_eq : t_U = (n + 1) / 2 - weightOn F_Q y)
    (htM : t_U ≤ M)
    (eU : Fin M ≃ { j : Fin n // j ∈ U_set })
    (Sg : Finset (Fin n)) (hSg_le : Sg.card ≤ k) (r : Int)
    (h_g_pos : 1 ≤ (Sg ∩ U_set).card) :
    let SgU : Finset (Fin M) := Finset.univ.filter fun j : Fin M => (eU j).1 ∈ Sg
    ((Finset.univ.filter fun T : SubsetCard M t_U =>
        signedGateSum (sampleAssign y U_set eU T) Sg - 2 * r = 0 ∨
          signedGateSum (sampleAssign y U_set eU T) Sg - 2 * r = 1).card : ℝ) /
      (Fintype.card (SubsetCard M t_U) : ℝ) ≤
      48 / Real.sqrt (SgU.card : ℝ) := by
  intro SgU
  have hM_ge : n - F_Q.card = M := by
    rw [hM_eq, hUF, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  have hSgU_card : SgU.card = (Sg ∩ U_set).card := by
    refine Finset.card_bij (fun j _ => (eU j).1) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2, (eU j).2⟩
    · intro j₁ _ j₂ _ h
      exact eU.injective (Subtype.ext h)
    · intro i hi
      have hm := Finset.mem_inter.mp hi
      exact ⟨eU.symm ⟨i, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hm.1]⟩,
        by simp⟩
  have hSgU_pos : 1 ≤ SgU.card := by omega
  have hSgU_le_k : SgU.card ≤ k := by
    rw [hSgU_card]
    exact le_trans (Finset.card_le_card Finset.inter_subset_left) hSg_le
  have hSgU_le_half : SgU.card ≤ M / 2 := by
    have : 2 * k ≤ M := by omega
    omega
  have hw_le_FQ : weightOn F_Q y ≤ F_Q.card := Finset.card_filter_le _ _
  have hε_lo : (1 / 4 : ℝ) * (M : ℝ) ≤ (t_U : ℝ) := by
    have hnat : M ≤ 4 * t_U := by omega
    have hr : (M : ℝ) ≤ 4 * (t_U : ℝ) := by exact_mod_cast hnat
    linarith
  have hε_hi : (t_U : ℝ) ≤ (1 - 1 / 4 : ℝ) * (M : ℝ) := by
    have hnat : 4 * t_U ≤ 3 * M := by omega
    have hr : 4 * (t_U : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hnat
    linarith
  let critSet := Finset.univ.filter fun T : SubsetCard M t_U =>
    signedGateSum (sampleAssign y U_set eU T) Sg - 2 * r = 0 ∨
      signedGateSum (sampleAssign y U_set eU T) Sg - 2 * r = 1
  by_cases hne : critSet.Nonempty
  · obtain ⟨T0, hT0⟩ := hne
    let l : Nat := (T0.1 ∩ SgU).card
    have hsub : critSet ⊆ Finset.univ.filter fun T : SubsetCard M t_U => (T.1 ∩ SgU).card = l := by
      intro T hT
      have hc0 := (Finset.mem_filter.mp hT0).2
      have hcT := (Finset.mem_filter.mp hT).2
      have he0 := sampleAssign_signedGateSum y hUF eU T0 Sg
      have heT := sampleAssign_signedGateSum y hUF eU T Sg
      change signedGateSum (sampleAssign y U_set eU T0) Sg =
        signedGateSum y (Sg ∩ F_Q) + 2 * ((T0.1 ∩ SgU).card : Int) - (SgU.card : Int) at he0
      change signedGateSum (sampleAssign y U_set eU T) Sg =
        signedGateSum y (Sg ∩ F_Q) + 2 * ((T.1 ∩ SgU).card : Int) - (SgU.card : Int) at heT
      rw [he0] at hc0
      rw [heT] at hcT
      have hcard_eq : (T.1 ∩ SgU).card = l := by
        dsimp only [l]
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_eq⟩
    have hcard_le : (critSet.card : ℝ) ≤
        ((Finset.univ.filter fun T : SubsetCard M t_U => (T.1 ∩ SgU).card = l).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hprob_eq : ((Finset.univ.filter fun T : SubsetCard M t_U =>
        (T.1 ∩ SgU).card = l).card : ℝ) / (Fintype.card (SubsetCard M t_U) : ℝ) =
        probEvent (subsetCardDist htM) (fun T => (T.1 ∩ SgU).card = l) := by
      unfold probEvent subsetCardDist unifProbDist
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    have hprob_hyper : ((Finset.univ.filter fun T : SubsetCard M t_U =>
        (T.1 ∩ SgU).card = l).card : ℝ) / (Fintype.card (SubsetCard M t_U) : ℝ) =
        hypergeomProb M SgU.card t_U l :=
      hprob_eq.trans (probEvent_sub_hypergeom_eq htM SgU)
    have hhyp := lemma3_hypergeom_le (l := l) (by norm_num : (0 : ℝ) < 1 / 4) hSgU_pos
      hSgU_le_half hε_lo hε_hi
    have h48 : (3 : ℝ) / (1 / 4 : ℝ) ^ 2 = 48 := by norm_num
    rw [h48] at hhyp
    calc (critSet.card : ℝ) / (Fintype.card (SubsetCard M t_U) : ℝ)
        ≤ ((Finset.univ.filter fun T : SubsetCard M t_U =>
            (T.1 ∩ SgU).card = l).card : ℝ) / (Fintype.card (SubsetCard M t_U) : ℝ) :=
          div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)
      _ = hypergeomProb M SgU.card t_U l := hprob_hyper
      _ ≤ 48 / Real.sqrt (SgU.card : ℝ) := hhyp
  · have hempty : critSet = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [show (Finset.univ.filter fun T : SubsetCard M t_U =>
      signedGateSum (sampleAssign y U_set eU T) Sg - 2 * r = 0 ∨
        signedGateSum (sampleAssign y U_set eU T) Sg - 2 * r = 1) = critSet from rfl,
      hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-- **`TR17-174` Claim 8 (`egmr20_claim8_expected_critical_le`):**
Under fixed `F_Q = ⋃_{g ∈ Q} S(g)` with `|F_Q| ≤ n / 8` (`n ≥ 4`, `8k ≤ n`), uniformly sampling
balanced `T ∈ SubsetCard M t_U` and coordinate `iv ∈ Fin M` gives
`𝔼[C(x, v, r)] ≤ c₃ * √(t * m) / n` for every `r : Int`. -/
theorem egmr20_claim8_expected_critical_le {n t k M t_U : Nat} (hn : 4 ≤ n) (hk_pos : 1 ≤ k)
    (h8k : 8 * k ≤ n) (S : Fin t → Finset (Fin n)) (hS_le : ∀ g, (S g).card ≤ k)
    (y : Assign n) {F_Q U_set : Finset (Fin n)} (hUF : U_set = Finset.univ \ F_Q)
    (hFQ_le : 8 * F_Q.card ≤ n) (hM_eq : M = U_set.card)
    (htU_eq : t_U = (n + 1) / 2 - weightOn F_Q y) (htM : t_U ≤ M)
    (eU : Fin M ≃ { j : Fin n // j ∈ U_set }) (r : Int) :
    (∑ T : SubsetCard M t_U, ∑ iv : Fin M,
        (criticalCount S (sampleAssign y U_set eU T) (eU iv).1 r : ℝ)) /
      ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ)) ≤
      egmrConstC3 * Real.sqrt ((t : ℝ) * (wireCount S : ℝ)) / (n : ℝ) := by
  have hM_ge_nat : n - F_Q.card = M := by
    rw [hM_eq, hUF, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hM_pos_nat : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have h78 : (7 / 8 : ℝ) * (n : ℝ) ≤ (M : ℝ) := by
    have h1 : 7 * n ≤ 8 * M := by omega
    have h1r : 7 * (n : ℝ) ≤ 8 * (M : ℝ) := by exact_mod_cast h1
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card (SubsetCard M t_U) : ℝ) := by
    rw [card_subsetCard]
    exact Nat.cast_pos.mpr (Nat.choose_pos htM)
  let hg : Fin t → Nat := fun g => ((S g) ∩ U_set).card
  have hswap :
      (∑ T : SubsetCard M t_U, ∑ iv : Fin M,
        (criticalCount S (sampleAssign y U_set eU T) (eU iv).1 r : ℝ)) /
      ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ)) =
      ∑ g : Fin t, ((hg g : ℝ) / (M : ℝ)) *
        (((Finset.univ.filter fun T : SubsetCard M t_U =>
          signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
            signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1).card : ℝ) /
          (Fintype.card (SubsetCard M t_U) : ℝ)) := by
    have hinner : ∀ T : SubsetCard M t_U, ∀ iv : Fin M,
        (criticalCount S (sampleAssign y U_set eU T) (eU iv).1 r : ℝ) =
        ∑ g : Fin t, (if (eU iv).1 ∈ S g then (1 : ℝ) else 0) *
          (if signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
              signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1
            then (1 : ℝ) else 0) := by
      intro T iv
      unfold criticalCount criticalGates gateReads
      rw [Finset.filter_filter]
      have hcard_eq : (Finset.univ.filter fun g : Fin t =>
          (eU iv).1 ∈ S g ∧
          (signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
            signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1)).card =
          ∑ g : Fin t, if (eU iv).1 ∈ S g ∧
              (signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
                signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1) then 1 else 0 := by
        simp
      rw [hcard_eq]
      push_cast
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hp : (eU iv).1 ∈ S g <;>
        by_cases hq : (signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
          signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1) <;>
        simp [hp, hq]
    have hsum_all :
        ∑ T : SubsetCard M t_U, ∑ iv : Fin M,
          (criticalCount S (sampleAssign y U_set eU T) (eU iv).1 r : ℝ) =
        ∑ g : Fin t, (hg g : ℝ) *
          ((Finset.univ.filter fun T : SubsetCard M t_U =>
            signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
              signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1).card : ℝ) := by
      have h1 :
          ∑ T : SubsetCard M t_U, ∑ iv : Fin M,
            (criticalCount S (sampleAssign y U_set eU T) (eU iv).1 r : ℝ) =
          ∑ T : SubsetCard M t_U, ∑ iv : Fin M, ∑ g : Fin t,
            (if (eU iv).1 ∈ S g then (1 : ℝ) else 0) *
              (if signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
                  signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1
                then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun iv _ => hinner T iv
      rw [h1]
      have h2 : ∑ T : SubsetCard M t_U, ∑ iv : Fin M, ∑ g : Fin t,
          (if (eU iv).1 ∈ S g then (1 : ℝ) else 0) *
            (if signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
                signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1
              then (1 : ℝ) else 0) =
          ∑ g : Fin t,
            (∑ iv : Fin M, if (eU iv).1 ∈ S g then (1 : ℝ) else 0) *
              (∑ T : SubsetCard M t_U,
                if signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
                    signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1
                  then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        have hswap2 : ∑ iv : Fin M, ∑ T : SubsetCard M t_U, ∑ g : Fin t,
            (if (eU iv).1 ∈ S g then (1 : ℝ) else 0) *
              (if signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
                  signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1
                then (1 : ℝ) else 0) =
            ∑ iv : Fin M, ∑ g : Fin t, ∑ T : SubsetCard M t_U,
              (if (eU iv).1 ∈ S g then (1 : ℝ) else 0) *
                (if signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
                    signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1
                  then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun iv _ => ?_
        rw [Finset.mul_sum]
      rw [h2]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hiv_eq : ∑ iv : Fin M, (if (eU iv).1 ∈ S g then (1 : ℝ) else 0) = (hg g : ℝ) := by
        have hflt : (Finset.univ.filter fun iv : Fin M => (eU iv).1 ∈ S g).card = hg g := by
          dsimp only [hg]
          refine Finset.card_bij (fun iv _ => (eU iv).1) ?_ ?_ ?_
          · intro iv hiv
            exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hiv).2, (eU iv).2⟩
          · intro iv₁ _ iv₂ _ h
            exact eU.injective (Subtype.ext h)
          · intro i hi
            have hm := Finset.mem_inter.mp hi
            exact ⟨eU.symm ⟨i, hm.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hm.1]⟩, by simp⟩
        rw [← hflt]
        simp
      have hT_eq : ∑ T : SubsetCard M t_U,
          (if signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
              signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1
            then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun T : SubsetCard M t_U =>
            signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
              signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1).card : ℝ) := by
        simp
      rw [hiv_eq, hT_eq]
    rw [hsum_all, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => ?_
    field_simp [hcard_pos.ne', hM_pos.ne']
  rw [hswap]
  have hterm_le : ∀ g : Fin t,
      ((hg g : ℝ) / (M : ℝ)) *
        (((Finset.univ.filter fun T : SubsetCard M t_U =>
          signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
            signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1).card : ℝ) /
          (Fintype.card (SubsetCard M t_U) : ℝ)) ≤
        (egmrConstC3 / (n : ℝ)) * Real.sqrt (hg g : ℝ) := by
    intro g
    by_cases hg0 : hg g = 0
    · rw [hg0]
      simp
    · have hg1 : 1 ≤ hg g := Nat.pos_of_ne_zero hg0
      have hbd := egmr20_claim8_gate_prob_le hn (by omega : 1 ≤ n) hk_pos h8k y hUF hFQ_le hM_eq
        htU_eq htM eU (S g) (hS_le g) r hg1
      have hcard_eq : (Finset.univ.filter fun j : Fin M => (eU j).1 ∈ S g).card = hg g := by
        dsimp only [hg]
        refine Finset.card_bij (fun j _ => (eU j).1) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2, (eU j).2⟩
        · intro j₁ _ j₂ _ h; exact eU.injective (Subtype.ext h)
        · intro i hi
          have hm := Finset.mem_inter.mp hi
          exact ⟨eU.symm ⟨i, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hm.1]⟩,
            by simp⟩
      dsimp only at hbd
      rw [hcard_eq] at hbd
      have hsqrt_pos : 0 < Real.sqrt (hg g : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hmul_sq : (hg g : ℝ) / Real.sqrt (hg g : ℝ) = Real.sqrt (hg g : ℝ) := by
        rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have hc3_M : 48 / (M : ℝ) ≤ egmrConstC3 / (n : ℝ) := by
        dsimp only [egmrConstC3]
        rw [div_le_div_iff₀ hM_pos hn_pos]
        nlinarith [h78]
      calc ((hg g : ℝ) / (M : ℝ)) *
            (((Finset.univ.filter fun T : SubsetCard M t_U =>
              signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
                signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1).card : ℝ) /
              (Fintype.card (SubsetCard M t_U) : ℝ))
          ≤ ((hg g : ℝ) / (M : ℝ)) * (48 / Real.sqrt (hg g : ℝ)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (48 / (M : ℝ)) * ((hg g : ℝ) / Real.sqrt (hg g : ℝ)) := by ring
        _ = (48 / (M : ℝ)) * Real.sqrt (hg g : ℝ) := by rw [hmul_sq]
        _ ≤ (egmrConstC3 / (n : ℝ)) * Real.sqrt (hg g : ℝ) :=
            mul_le_mul_of_nonneg_right hc3_M (Real.sqrt_nonneg _)
  have hsum_bd : ∑ g : Fin t, ((hg g : ℝ) / (M : ℝ)) *
        (((Finset.univ.filter fun T : SubsetCard M t_U =>
          signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
            signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1).card : ℝ) /
          (Fintype.card (SubsetCard M t_U) : ℝ)) ≤
      (egmrConstC3 / (n : ℝ)) * ∑ g : Fin t, Real.sqrt (hg g : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ => hterm_le g
  have hcs := finset_sum_sqrt_le Finset.univ (fun g : Fin t => (hg g : ℝ))
    (fun _ _ => Nat.cast_nonneg _)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hm_ge : ∑ g : Fin t, (hg g : ℝ) ≤ (wireCount S : ℝ) := by
    have hnat : ∑ g : Fin t, hg g ≤ wireCount S := by
      unfold wireCount
      exact Finset.sum_le_sum fun g _ => Finset.card_le_card Finset.inter_subset_left
    exact_mod_cast hnat
  have hsqrt_prod : ∑ g : Fin t, Real.sqrt (hg g : ℝ) ≤
      Real.sqrt ((t : ℝ) * (wireCount S : ℝ)) := by
    calc ∑ g : Fin t, Real.sqrt (hg g : ℝ)
        ≤ Real.sqrt (t : ℝ) * Real.sqrt (∑ g : Fin t, (hg g : ℝ)) := hcs
      _ ≤ Real.sqrt (t : ℝ) * Real.sqrt (wireCount S : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm_ge) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((t : ℝ) * (wireCount S : ℝ)) :=
          (Real.sqrt_mul (Nat.cast_nonneg t) _).symm
  calc ∑ g : Fin t, ((hg g : ℝ) / (M : ℝ)) *
        (((Finset.univ.filter fun T : SubsetCard M t_U =>
          signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 0 ∨
            signedGateSum (sampleAssign y U_set eU T) (S g) - 2 * r = 1).card : ℝ) /
          (Fintype.card (SubsetCard M t_U) : ℝ))
      ≤ (egmrConstC3 / (n : ℝ)) * ∑ g : Fin t, Real.sqrt (hg g : ℝ) := hsum_bd
    _ ≤ (egmrConstC3 / (n : ℝ)) * Real.sqrt ((t : ℝ) * (wireCount S : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_prod (div_nonneg egmrConst_pos.1.le hn_pos.le)
    _ = egmrConstC3 * Real.sqrt ((t : ℝ) * (wireCount S : ℝ)) / (n : ℝ) := by ring

/-- **`[TR17-174-E3]` Numerical Boundary Check:**
For `n ≥ 103` and `|F_Q| ≤ n / 8`, `(t_U / M)² - 1 / M > 1 / 10`. At `n = 102`, `1/9 - 8/(7n) < 1/10`. -/
theorem lemma6_n103_threshold_ineq {n M t_U : Nat} (hn : 103 ≤ n) (h78 : 7 * n ≤ 8 * M)
    (h3t : M ≤ 3 * t_U) (hM_pos : 1 ≤ M) :
    (1 / 10 : ℝ) < ((t_U : ℝ) / (M : ℝ)) ^ 2 - 1 / (M : ℝ) := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have h13 : (1 / 3 : ℝ) ≤ (t_U : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMr]
    have : (M : ℝ) ≤ 3 * (t_U : ℝ) := by exact_mod_cast h3t
    linarith
  have h19 : (1 / 9 : ℝ) ≤ ((t_U : ℝ) / (M : ℝ)) ^ 2 := by nlinarith
  have hM721 : (721 : ℝ) ≤ 8 * (M : ℝ) := by
    have : 721 ≤ 7 * n := by omega
    exact_mod_cast le_trans this h78
  have hM_lt : 1 / (M : ℝ) ≤ 8 / 721 := by
    rw [div_le_div_iff₀ hMr (by norm_num)]
    linarith
  linarith

/-- Concrete `[TR17-174-E3]` boundary contrast: `1/9 - 8/(7 * 102) < 1/10 < 1/9 - 8/(7 * 103)`. -/
theorem lemma6_e3_n102_vs_n103_boundary :
    (1 / 9 : ℝ) - 8 / (7 * 102) < 1 / 10 ∧
    (1 / 10 : ℝ) < (1 / 9 : ℝ) - 8 / (7 * 103) := by
  norm_num

private theorem lemma6_poly_dominates {n t k m : Nat} (hk1 : 1 ≤ k) (ht1 : 1 ≤ t) (htk : t ≤ k)
    (hm1 : 1 ≤ m) (hmk : m ≤ t * k) (hk5 : (k : ℝ) ^ 5 ≤ egmrConstPoly * (n : ℝ) ^ 4) :
    1 ≤ n / (8 * k) ∧
    egmrConstC4 * Real.sqrt ((t : ℝ) * (m : ℝ)) / (n : ℝ) ≤
      ((min (Nat.ceil (beckFialaConst * Real.sqrt ((m : ℝ) / (n : ℝ)))) (n / (8 * k)) : Nat) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h4 : (0 : ℝ) < egmrConstPoly * (n : ℝ) ^ 4 :=
      lt_of_lt_of_le (pow_pos hk_pos 5) hk5
    have hpow : (0 : ℝ) < (n : ℝ) ^ 4 := by
      have hc := egmrConst_pos.2.2
      nlinarith
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn0
    · simp at hpow
    · exact Nat.cast_pos.mpr hn0
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < (n : ℝ) := hn_pos
    exact_mod_cast this
  have h8k_le : 8 * k ≤ n := by
    have h5 : ((8 * k : Nat) : ℝ) ^ 5 ≤ (n : ℝ) ^ 5 := by
      have h85 : (8 : ℝ) ^ 5 * egmrConstPoly ≤ 1 := by
        dsimp only [egmrConstPoly]; norm_num
      have hn45 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        calc (n : ℝ) ^ 4 = (n : ℝ) ^ 4 * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) ^ 4 * (n : ℝ) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = (n : ℝ) ^ 5 := by ring
      calc ((8 * k : Nat) : ℝ) ^ 5 = (8 : ℝ) ^ 5 * (k : ℝ) ^ 5 := by push_cast; ring
        _ ≤ (8 : ℝ) ^ 5 * (egmrConstPoly * (n : ℝ) ^ 4) := by
            refine mul_le_mul_of_nonneg_left hk5 (by positivity)
        _ = ((8 : ℝ) ^ 5 * egmrConstPoly) * (n : ℝ) ^ 4 := by ring
        _ ≤ 1 * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_right h85 (by positivity)
        _ ≤ (n : ℝ) ^ 5 := by linarith
    have hle_r : ((8 * k : Nat) : ℝ) ≤ (n : ℝ) := by
      by_contra hlt
      have h1 : (n : ℝ) < ((8 * k : Nat) : ℝ) := lt_of_not_ge hlt
      have hpow_lt : (n : ℝ) ^ 5 < ((8 * k : Nat) : ℝ) ^ 5 :=
        pow_lt_pow_left₀ h1 hn_pos.le (by omega)
      linarith
    exact_mod_cast hle_r
  have hq_nat_pos : 1 ≤ n / (8 * k) := Nat.div_pos h8k_le (by omega)
  have hbound1 : egmrConstC4 * Real.sqrt ((t : ℝ) * (m : ℝ)) / (n : ℝ) ≤
      (Nat.ceil (beckFialaConst * Real.sqrt ((m : ℝ) / (n : ℝ))) : ℝ) := by
    let A : ℝ := egmrConstC4 / beckFialaConst
    have hA_pos : 0 < A := div_pos egmrConst_pos.2.1 beckFialaConst_pos
    have hA_bnd : (A ^ 2) ^ 5 ≤ 1 / egmrConstPoly := by
      dsimp only [A, egmrConstC4, egmrConstC3, beckFialaConst, hoeffdingConst0, egmrConstPoly]
      norm_num
    have hAk : (A ^ 2 * (k : ℝ)) ^ 5 ≤ (n : ℝ) ^ 5 := by
      have hn45 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 4 by positivity]
      calc (A ^ 2 * (k : ℝ)) ^ 5 = (A ^ 2) ^ 5 * (k : ℝ) ^ 5 := by ring
        _ ≤ (1 / egmrConstPoly) * (egmrConstPoly * (n : ℝ) ^ 4) :=
            mul_le_mul hA_bnd hk5 (by positivity) (div_nonneg (by norm_num) egmrConst_pos.2.2.le)
        _ = (n : ℝ) ^ 4 := by
            have hc := egmrConst_pos.2.2
            field_simp [hc.ne']
        _ ≤ (n : ℝ) ^ 5 := hn45
    have hAk_le : A ^ 2 * (k : ℝ) ≤ (n : ℝ) := by
      by_contra hlt
      have h1 : (n : ℝ) < A ^ 2 * (k : ℝ) := lt_of_not_ge hlt
      linarith [pow_lt_pow_left₀ h1 hn_pos.le (by omega : 5 ≠ 0)]
    have hAt_le : A ^ 2 * (t : ℝ) ≤ (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast htk) (by positivity)) hAk_le
    have hAt_sq : A * Real.sqrt (t : ℝ) ≤ Real.sqrt (n : ℝ) := by
      calc A * Real.sqrt (t : ℝ) = Real.sqrt (A ^ 2) * Real.sqrt (t : ℝ) := by
            rw [Real.sqrt_sq hA_pos.le]
        _ = Real.sqrt (A ^ 2 * (t : ℝ)) := (Real.sqrt_mul (by positivity) _).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hAt_le
    have h1_le : egmrConstC4 * Real.sqrt ((t : ℝ) * (m : ℝ)) / (n : ℝ) ≤
        beckFialaConst * Real.sqrt ((m : ℝ) / (n : ℝ)) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [Real.sqrt_mul (Nat.cast_nonneg t) (m : ℝ), Real.sqrt_div hm_nn (n : ℝ)]
      have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hn_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt hn_pos.le
      have hkey : egmrConstC4 * Real.sqrt (t : ℝ) ≤ beckFialaConst * Real.sqrt (n : ℝ) := by
        have : egmrConstC4 = beckFialaConst * A := by
          dsimp only [A]; field_simp [beckFialaConst_pos.ne']
        rw [this, mul_assoc]
        exact mul_le_mul_of_nonneg_left hAt_sq beckFialaConst_pos.le
      calc egmrConstC4 * (Real.sqrt (t : ℝ) * Real.sqrt (m : ℝ)) / (n : ℝ)
          = (egmrConstC4 * Real.sqrt (t : ℝ)) * Real.sqrt (m : ℝ) /
              (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hn_sq]; ring
        _ ≤ (beckFialaConst * Real.sqrt (n : ℝ)) * Real.sqrt (m : ℝ) /
              (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hkey (Real.sqrt_nonneg _)) (by positivity)
        _ = beckFialaConst * (Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ)) := by
            field_simp [hsn_pos.ne']
    exact le_trans h1_le (Nat.le_ceil _)
  have hbound2 : egmrConstC4 * Real.sqrt ((t : ℝ) * (m : ℝ)) / (n : ℝ) ≤
      ((n / (8 * k) : Nat) : ℝ) := by
    have hdiv_ge : (n : ℝ) / (16 * (k : ℝ)) ≤ ((n / (8 * k) : Nat) : ℝ) := by
      have hnat : n ≤ 2 * (8 * k) * (n / (8 * k)) := by
        have hrem : n % (8 * k) < 8 * k := Nat.mod_lt n (by omega)
        have hdiv : n = (8 * k) * (n / (8 * k)) + n % (8 * k) := (Nat.div_add_mod n (8 * k)).symm
        nlinarith [hq_nat_pos]
      have hnat' : n ≤ 16 * k * (n / (8 * k)) := by linarith
      have hr : (n : ℝ) ≤ 16 * (k : ℝ) * ((n / (8 * k) : Nat) : ℝ) := by
        exact_mod_cast hnat'
      rw [div_le_iff₀ (by positivity)]
      linarith
    have htm_k3 : (t : ℝ) * (m : ℝ) ≤ (k : ℝ) ^ 3 := by
      have hnat : t * m ≤ k ^ 3 := by
        calc t * m ≤ t * (t * k) := Nat.mul_le_mul_left t hmk
          _ ≤ k * (k * k) := Nat.mul_le_mul htk (Nat.mul_le_mul_right k htk)
          _ = k ^ 3 := by ring
      exact_mod_cast hnat
    have hc4_256 : 256 * egmrConstC4 ^ 2 ≤ 1 / egmrConstPoly := by
      dsimp only [egmrConstC4, egmrConstC3, egmrConstPoly]; norm_num
    have hsq_le : (16 * egmrConstC4 * (k : ℝ)) ^ 2 * ((t : ℝ) * (m : ℝ)) ≤ (n : ℝ) ^ 4 := by
      have hc4_nn : 0 ≤ egmrConstC4 := egmrConst_pos.2.1.le
      calc (16 * egmrConstC4 * (k : ℝ)) ^ 2 * ((t : ℝ) * (m : ℝ))
          ≤ (16 * egmrConstC4 * (k : ℝ)) ^ 2 * (k : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left htm_k3 (by positivity)
        _ = (256 * egmrConstC4 ^ 2) * (k : ℝ) ^ 5 := by ring
        _ ≤ (1 / egmrConstPoly) * (egmrConstPoly * (n : ℝ) ^ 4) :=
            mul_le_mul hc4_256 hk5 (by positivity) (div_nonneg (by norm_num) egmrConst_pos.2.2.le)
        _ = (n : ℝ) ^ 4 := by
            have hc := egmrConst_pos.2.2; field_simp [hc.ne']
    have hlhs_le : 16 * egmrConstC4 * (k : ℝ) * Real.sqrt ((t : ℝ) * (m : ℝ)) ≤ (n : ℝ) ^ 2 := by
      have hmul : (16 * egmrConstC4 * (k : ℝ) * Real.sqrt ((t : ℝ) * (m : ℝ))) ^ 2 ≤
          ((n : ℝ) ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      have hc4_nn : 0 ≤ egmrConstC4 := egmrConst_pos.2.1.le
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 16 by norm_num) hc4_nn)
        (Nat.cast_nonneg k)) (Real.sqrt_nonneg ((t : ℝ) * (m : ℝ))),
        show 0 ≤ (n : ℝ) ^ 2 by positivity]
    have hdiv_le : egmrConstC4 * Real.sqrt ((t : ℝ) * (m : ℝ)) / (n : ℝ) ≤
        (n : ℝ) / (16 * (k : ℝ)) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      linarith
    exact le_trans hdiv_le hdiv_ge
  refine ⟨hq_nat_pos, ?_⟩
  rcases min_cases (Nat.ceil (beckFialaConst * Real.sqrt ((m : ℝ) / (n : ℝ))))
      (n / (8 * k)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]; exact hbound1
  · rw [hmin]; exact hbound2

/-- **`TR17-174` Lemma 6 (`egmr20_lemma6_critical_witness`, `[TR17-174-E3]` Repaired):**
For any `n ≥ 103`, `1 ≤ t ≤ k`, and `S : Fin t → Finset (Fin n)` with `1 ≤ |S(g)| ≤ k`
and `k^5 ≤ egmrConstPoly * n^4`, there exist a balanced assignment `x : Assign n` and three
distinct coordinates `u, v, w : Fin n` with `x u = false`, `x v = true`, `x w = true`, and
`∑_{z ∈ {v, w}, r ∈ {-1, 0, 1}} C(x, z, r) ≤ C(x, u, -1)`. -/
theorem egmr20_lemma6_critical_witness {n t k : Nat} (hn : 103 ≤ n) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (htk : t ≤ k) (S : Fin t → Finset (Fin n)) (hS_pos : ∀ g, 0 < (S g).card)
    (hS_le : ∀ g, (S g).card ≤ k) (hk5 : (k : ℝ) ^ 5 ≤ egmrConstPoly * (n : ℝ) ^ 4) :
    ∃ (x : Assign n) (u v w : Fin n),
      IsBalanced x ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      x u = false ∧ x v = true ∧ x w = true ∧
      ∑ r ∈ ({(-1 : Int), 0, 1} : Finset Int), (criticalCount S x v r + criticalCount S x w r) ≤
        criticalCount S x u (-1) := by
  have hm_pos : 1 ≤ wireCount S := by
    let g0 : Fin t := ⟨0, ht⟩
    unfold wireCount
    calc 1 ≤ (S g0).card := hS_pos g0
      _ ≤ ∑ g : Fin t, (S g).card :=
          Finset.single_le_sum (f := fun g : Fin t => (S g).card) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ g0)
  have hm_le : wireCount S ≤ t * k := by
    unfold wireCount
    calc ∑ g : Fin t, (S g).card ≤ ∑ _g : Fin t, k := Finset.sum_le_sum fun g _ => hS_le g
      _ = t * k := by simp
  obtain ⟨u, y, hyu, hy_lb⟩ := beckFiala_lemma7_critical_lb (by omega : 1 ≤ n) ht S hS_pos
  obtain ⟨hq_pos_div, hq_dom⟩ := lemma6_poly_dominates hk ht htk hm_pos hm_le hk5
  have h8k : 8 * k ≤ n := by
    have : 1 ≤ n / (8 * k) := hq_pos_div
    have := Nat.div_mul_le_self n (8 * k)
    nlinarith
  let m : Nat := wireCount S
  let qTarget : Nat := min (Nat.ceil (beckFialaConst * Real.sqrt ((m : ℝ) / (n : ℝ))))
    (n / (8 * k))
  have hq_pos : 1 ≤ qTarget := by
    dsimp only [qTarget]
    refine le_min ?_ hq_pos_div
    exact Nat.ceil_pos.mpr (mul_pos beckFialaConst_pos
      (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hm_pos) (by positivity))))
  have hq_le_crit : qTarget ≤ criticalCount S y u (-1) := by
    have hle_ceil : qTarget ≤ Nat.ceil (beckFialaConst * Real.sqrt ((m : ℝ) / (n : ℝ))) :=
      min_le_left _ _
    by_cases hceil : beckFialaConst * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤
        (criticalCount S y u (-1) : ℝ)
    · have hle_n : Nat.ceil (beckFialaConst * Real.sqrt ((m : ℝ) / (n : ℝ))) ≤
          criticalCount S y u (-1) :=
        Nat.ceil_le.mpr hy_lb
      exact le_trans hle_ceil hle_n
    · exact absurd hy_lb hceil
  obtain ⟨Q, hQ_sub, hQ_card⟩ :=
    Finset.exists_subset_card_eq (s := criticalGates S y u (-1)) hq_le_crit
  have hQ_ne : Q.Nonempty := Finset.card_pos.mp (by rw [hQ_card]; exact hq_pos)
  have hQ_8k : k * Q.card ≤ n / 8 := by
    have hq_div : Q.card ≤ n / (8 * k) := by rw [hQ_card]; exact min_le_right _ _
    have hmul : k * Q.card ≤ k * (n / (8 * k)) := Nat.mul_le_mul_left k hq_div
    have hdiv_le : 8 * (k * (n / (8 * k))) ≤ n := by
      calc 8 * (k * (n / (8 * k))) = (8 * k) * (n / (8 * k)) := by ring
        _ ≤ n := Nat.mul_div_le n (8 * k)
    omega
  let F_Q : Finset (Fin n) := Q.biUnion S
  have hu_mem_FQ : u ∈ F_Q := by
    obtain ⟨g0, hg0⟩ := hQ_ne
    have hg0_G : g0 ∈ gateReads S u := (Finset.mem_filter.mp (hQ_sub hg0)).1
    exact Finset.mem_biUnion.mpr ⟨g0, hg0, (Finset.mem_filter.mp hg0_G).2⟩
  have hFQ_card : F_Q.card ≤ n / 8 := by
    have h1 : F_Q.card ≤ ∑ g ∈ Q, (S g).card := Finset.card_biUnion_le
    have h2 : ∑ g ∈ Q, (S g).card ≤ ∑ _g ∈ Q, k := Finset.sum_le_sum fun g _ => hS_le g
    have h3 : (∑ _g ∈ Q, k) = Q.card * k := by simp
    have h4 : Q.card * k ≤ n / 8 := by linarith [hQ_8k]
    exact le_trans h1 (le_trans h2 (by rw [h3]; exact h4))
  have hFQ_8 : 8 * F_Q.card ≤ n := by omega
  let U_set : Finset (Fin n) := Finset.univ \ F_Q
  let M : Nat := U_set.card
  have hM_eq_sub : M = n - F_Q.card := by
    dsimp only [M, U_set]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  have h78 : 7 * n ≤ 8 * M := by omega
  let t_U : Nat := (n + 1) / 2 - weightOn F_Q y
  have hw_le_FQ : weightOn F_Q y ≤ F_Q.card := Finset.card_filter_le _ _
  have h3t : M ≤ 3 * t_U := by omega
  have htM : t_U ≤ M := by omega
  have hM_pos : 1 ≤ M := by omega
  let eU : Fin M ≃ { j : Fin n // j ∈ U_set } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe U_set)).symm
  have hev_lb : (1 / 10 : ℝ) <
      ((Finset.univ.filter fun ω : SubsetCard M t_U × Fin M × Fin M =>
        ω.2.1 ≠ ω.2.2 ∧
        sampleAssign y U_set eU ω.1 (eU ω.2.1).1 = true ∧
        sampleAssign y U_set eU ω.1 (eU ω.2.2).1 = true).card : ℝ) /
      ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ)) := by
    have hgood_T : ∀ T : SubsetCard M t_U,
        (Finset.univ.filter fun vw : Fin M × Fin M =>
          vw.1 ≠ vw.2 ∧
          sampleAssign y U_set eU T (eU vw.1).1 = true ∧
          sampleAssign y U_set eU T (eU vw.2).1 = true).card + M ≥ t_U * t_U := by
      intro T
      let onesU : Finset (Fin M) := Finset.univ.filter fun iv : Fin M =>
        sampleAssign y U_set eU T (eU iv).1 = true
      have honesU_eq : onesU = T.1 := by
        ext iv
        simp [onesU, sampleAssign]
      have honesU_card : onesU.card = t_U := by rw [honesU_eq, T.2]
      let allPairs := onesU ×ˢ onesU
      let diagPairs := allPairs.filter fun vw : Fin M × Fin M => vw.1 = vw.2
      let offPairs := allPairs.filter fun vw : Fin M × Fin M => vw.1 ≠ vw.2
      have hpart : allPairs.card = diagPairs.card + offPairs.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext vw; by_cases h : vw.1 = vw.2 <;> simp [diagPairs, offPairs, h]
        · rw [Finset.disjoint_filter]; intro vw _ h1 h2; exact h2 h1
      have hdiag_le : diagPairs.card ≤ M := by
        have hsub_d : diagPairs ⊆ (Finset.univ : Finset (Fin M)).image (fun i => (i, i)) := by
          intro vw hvw
          have hm := Finset.mem_filter.mp hvw
          refine Finset.mem_image.mpr ⟨vw.1, Finset.mem_univ _, ?_⟩
          ext <;> simp [hm.2]
        exact le_trans (Finset.card_le_card hsub_d)
          (le_trans Finset.card_image_le (by simp))
      have hoff_le : offPairs ⊆ Finset.univ.filter fun vw : Fin M × Fin M =>
          vw.1 ≠ vw.2 ∧
          sampleAssign y U_set eU T (eU vw.1).1 = true ∧
          sampleAssign y U_set eU T (eU vw.2).1 = true := by
        intro vw hvw
        have hm := Finset.mem_filter.mp hvw
        have ha := Finset.mem_product.mp hm.1
        have h1 := (Finset.mem_filter.mp ha.1).2
        have h2 := (Finset.mem_filter.mp ha.2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2, h1, h2⟩
      have hall_card : allPairs.card = t_U * t_U := by
        rw [Finset.card_product, honesU_card]
      have hoff_card := Finset.card_le_card hoff_le
      omega
    have htot :
        (Finset.univ.filter fun ω : SubsetCard M t_U × Fin M × Fin M =>
          ω.2.1 ≠ ω.2.2 ∧
          sampleAssign y U_set eU ω.1 (eU ω.2.1).1 = true ∧
          sampleAssign y U_set eU ω.1 (eU ω.2.2).1 = true).card =
        ∑ T : SubsetCard M t_U, (Finset.univ.filter fun vw : Fin M × Fin M =>
          vw.1 ≠ vw.2 ∧
          sampleAssign y U_set eU T (eU vw.1).1 = true ∧
          sampleAssign y U_set eU T (eU vw.2).1 = true).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (s := Finset.univ.filter _) (t := (Finset.univ : Finset (SubsetCard M t_U)))]
      · refine Finset.sum_congr rfl fun T _ => ?_
        refine Finset.card_bij (fun ω _ => ω.2) ?_ ?_ ?_
        · intro ω hω
          have hm := Finset.mem_filter.mp hω
          have hT := hm.2
          have hf := (Finset.mem_filter.mp hm.1).2
          rw [hT] at hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
        · intro ω₁ hω₁ ω₂ hω₂ h
          have h1 := (Finset.mem_filter.mp hω₁).2
          have h2 := (Finset.mem_filter.mp hω₂).2
          exact Prod.ext (h1.trans h2.symm)
            (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
        · intro vw hvw
          have hm := Finset.mem_filter.mp hvw
          exact ⟨(T, vw), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hm.2⟩, rfl⟩, rfl⟩
      · intro _ _; exact Finset.mem_univ _
    have hcard_pos : (0 : ℝ) < (Fintype.card (SubsetCard M t_U) : ℝ) := by
      rw [card_subsetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos htM)
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hsum_lb : ((Fintype.card (SubsetCard M t_U) : ℝ) * ((t_U : ℝ) * (t_U : ℝ) - (M : ℝ))) ≤
        ((Finset.univ.filter fun ω : SubsetCard M t_U × Fin M × Fin M =>
          ω.2.1 ≠ ω.2.2 ∧
          sampleAssign y U_set eU ω.1 (eU ω.2.1).1 = true ∧
          sampleAssign y U_set eU ω.1 (eU ω.2.2).1 = true).card : ℝ) := by
      rw [htot, Nat.cast_sum]
      have hterm : ∀ T ∈ (Finset.univ : Finset (SubsetCard M t_U)),
          (t_U : ℝ) * (t_U : ℝ) - (M : ℝ) ≤
            ((Finset.univ.filter fun vw : Fin M × Fin M =>
              vw.1 ≠ vw.2 ∧
              sampleAssign y U_set eU T (eU vw.1).1 = true ∧
              sampleAssign y U_set eU T (eU vw.2).1 = true).card : ℝ) := by
        intro T _
        have h1 : t_U * t_U ≤ (Finset.univ.filter fun vw : Fin M × Fin M =>
            vw.1 ≠ vw.2 ∧
            sampleAssign y U_set eU T (eU vw.1).1 = true ∧
            sampleAssign y U_set eU T (eU vw.2).1 = true).card + M := hgood_T T
        have h1r : (t_U : ℝ) * (t_U : ℝ) ≤
            ((Finset.univ.filter fun vw : Fin M × Fin M =>
              vw.1 ≠ vw.2 ∧
              sampleAssign y U_set eU T (eU vw.1).1 = true ∧
              sampleAssign y U_set eU T (eU vw.2).1 = true).card : ℝ) + (M : ℝ) := by
          exact_mod_cast h1
        linarith
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      exact hsum
    have hprob_ge : ((t_U : ℝ) / (M : ℝ)) ^ 2 - 1 / (M : ℝ) ≤
        ((Finset.univ.filter fun ω : SubsetCard M t_U × Fin M × Fin M =>
          ω.2.1 ≠ ω.2.2 ∧
          sampleAssign y U_set eU ω.1 (eU ω.2.1).1 = true ∧
          sampleAssign y U_set eU ω.1 (eU ω.2.2).1 = true).card : ℝ) /
        ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ)) := by
      have hlhs_eq : ((t_U : ℝ) / (M : ℝ)) ^ 2 - 1 / (M : ℝ) =
          ((Fintype.card (SubsetCard M t_U) : ℝ) * ((t_U : ℝ) * (t_U : ℝ) - (M : ℝ))) /
          ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ)) := by
        field_simp [hcard_pos.ne', hM_pos_r.ne']
      rw [hlhs_eq]
      exact div_le_div_of_nonneg_right hsum_lb (by positivity)
    exact lt_of_lt_of_le (lemma6_n103_threshold_ineq hn h78 h3t hM_pos) hprob_ge
  let boundR : ℝ := egmrConstC4 * Real.sqrt ((t : ℝ) * (m : ℝ)) / (n : ℝ)
  have hboundR_pos : 0 < boundR := by
    dsimp only [boundR]
    exact div_pos (mul_pos egmrConst_pos.2.1 (Real.sqrt_pos.mpr
      (mul_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hm_pos)))) (by positivity)
  let sumCrit : SubsetCard M t_U × Fin M × Fin M → ℝ := fun ω =>
    ∑ r ∈ ({(-1 : Int), 0, 1} : Finset Int),
      ((criticalCount S (sampleAssign y U_set eU ω.1) (eU ω.2.1).1 r : ℝ) +
        (criticalCount S (sampleAssign y U_set eU ω.1) (eU ω.2.2).1 r : ℝ))
  have hexp_sum_crit :
      (∑ ω : SubsetCard M t_U × Fin M × Fin M, sumCrit ω) /
        ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ)) ≤
      (1 / 10 : ℝ) * boundR := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (SubsetCard M t_U) : ℝ) := by
      rw [card_subsetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos htM)
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hr_bd : ∀ r ∈ ({(-1 : Int), 0, 1} : Finset Int),
        (∑ ω : SubsetCard M t_U × Fin M × Fin M,
          ((criticalCount S (sampleAssign y U_set eU ω.1) (eU ω.2.1).1 r : ℝ) +
            (criticalCount S (sampleAssign y U_set eU ω.1) (eU ω.2.2).1 r : ℝ))) /
          ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ)) ≤
        2 * (egmrConstC3 * Real.sqrt ((t : ℝ) * (m : ℝ)) / (n : ℝ)) := by
      intro r _
      have hcl8 := egmr20_claim8_expected_critical_le (by omega : 4 ≤ n) hk h8k S hS_le y
        rfl hFQ_8 rfl rfl htM eU r
      have hprod_split :
          ∑ ω : SubsetCard M t_U × Fin M × Fin M,
            ((criticalCount S (sampleAssign y U_set eU ω.1) (eU ω.2.1).1 r : ℝ) +
              (criticalCount S (sampleAssign y U_set eU ω.1) (eU ω.2.2).1 r : ℝ)) =
          (M : ℝ) * ∑ T : SubsetCard M t_U, ∑ iv : Fin M,
            (criticalCount S (sampleAssign y U_set eU T) (eU iv).1 r : ℝ) +
          (M : ℝ) * ∑ T : SubsetCard M t_U, ∑ iw : Fin M,
            (criticalCount S (sampleAssign y U_set eU T) (eU iw).1 r : ℝ) := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun iv _ => Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl fun T _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun iv _ => ?_
          simp [Finset.sum_const, nsmul_eq_mul]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun iw _ => ?_
          simp [Finset.sum_const, nsmul_eq_mul]
      rw [hprod_split, add_div]
      have hhalf : ((M : ℝ) * ∑ T : SubsetCard M t_U, ∑ iv : Fin M,
            (criticalCount S (sampleAssign y U_set eU T) (eU iv).1 r : ℝ)) /
            ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ)) =
          (∑ T : SubsetCard M t_U, ∑ iv : Fin M,
            (criticalCount S (sampleAssign y U_set eU T) (eU iv).1 r : ℝ)) /
            ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ)) := by
        field_simp [hcard_pos.ne', hM_pos_r.ne']
      rw [hhalf]
      change _ ≤ 2 * (egmrConstC3 * Real.sqrt ((t : ℝ) * (wireCount S : ℝ)) / (n : ℝ))
      linarith [hcl8]
    have hswap_r :
        (∑ ω : SubsetCard M t_U × Fin M × Fin M, sumCrit ω) /
          ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ)) =
        ∑ r ∈ ({(-1 : Int), 0, 1} : Finset Int),
          (∑ ω : SubsetCard M t_U × Fin M × Fin M,
            ((criticalCount S (sampleAssign y U_set eU ω.1) (eU ω.2.1).1 r : ℝ) +
              (criticalCount S (sampleAssign y U_set eU ω.1) (eU ω.2.2).1 r : ℝ))) /
            ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ)) := by
      dsimp only [sumCrit]
      rw [Finset.sum_comm, Finset.sum_div]
    rw [hswap_r]
    have hsum_3 := Finset.sum_le_sum hr_bd
    have hcard3 : (({(-1 : Int), 0, 1} : Finset Int).card : ℝ) = 3 := by norm_num
    have hrhs3 : ∑ _r ∈ ({(-1 : Int), 0, 1} : Finset Int),
        2 * (egmrConstC3 * Real.sqrt ((t : ℝ) * (m : ℝ)) / (n : ℝ)) =
        (1 / 10 : ℝ) * boundR := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard3]
      dsimp only [boundR, egmrConstC4]
      ring
    linarith [hsum_3, hrhs3]
  have hmarkov :
      ((Finset.univ.filter fun ω : SubsetCard M t_U × Fin M × Fin M =>
        boundR < sumCrit ω).card : ℝ) /
      ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ)) ≤ 1 / 10 := by
    have hsum_nn : ∑ ω ∈ Finset.univ.filter (fun ω : SubsetCard M t_U × Fin M × Fin M =>
          boundR < sumCrit ω), boundR ≤
        ∑ ω : SubsetCard M t_U × Fin M × Fin M, sumCrit ω := by
      have h1 : ∑ ω ∈ Finset.univ.filter (fun ω : SubsetCard M t_U × Fin M × Fin M =>
            boundR < sumCrit ω), boundR ≤
          ∑ ω ∈ Finset.univ.filter (fun ω : SubsetCard M t_U × Fin M × Fin M =>
            boundR < sumCrit ω), sumCrit ω :=
        Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2.le
      have h2 : ∑ ω ∈ Finset.univ.filter (fun ω : SubsetCard M t_U × Fin M × Fin M =>
            boundR < sumCrit ω), sumCrit ω ≤
          ∑ ω : SubsetCard M t_U × Fin M × Fin M, sumCrit ω := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ => ?_
        dsimp only [sumCrit]
        exact Finset.sum_nonneg fun _ _ => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact le_trans h1 h2
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_nn
    have hden_pos : (0 : ℝ) < (Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ) := by
      rw [card_subsetCard]
      exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos htM)) (Nat.cast_pos.mpr hM_pos))
        (Nat.cast_pos.mpr hM_pos)
    have h1' : ((Finset.univ.filter fun ω : SubsetCard M t_U × Fin M × Fin M =>
          boundR < sumCrit ω).card : ℝ) * boundR ≤
        (((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ)) * (1 / 10 : ℝ)) * boundR := by
      have hm := mul_le_mul_of_nonneg_right hexp_sum_crit hden_pos.le
      rw [div_mul_cancel₀ _ hden_pos.ne'] at hm
      calc ((Finset.univ.filter fun ω : SubsetCard M t_U × Fin M × Fin M =>
              boundR < sumCrit ω).card : ℝ) * boundR
          ≤ ∑ ω, sumCrit ω := hsum_nn
        _ ≤ (1 / 10 : ℝ) * boundR * ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ)) := hm
        _ = (((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ)) * (1 / 10 : ℝ)) * boundR := by
            ring
    have h2 : ((Finset.univ.filter fun ω : SubsetCard M t_U × Fin M × Fin M =>
          boundR < sumCrit ω).card : ℝ) ≤
        ((Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ)) * (1 / 10 : ℝ) :=
      le_of_mul_le_mul_right h1' hboundR_pos
    rwa [div_le_iff₀ hden_pos, mul_comm (1 / 10 : ℝ) _]
  have hwitness_ω : ∃ ω : SubsetCard M t_U × Fin M × Fin M,
      ω.2.1 ≠ ω.2.2 ∧
      sampleAssign y U_set eU ω.1 (eU ω.2.1).1 = true ∧
      sampleAssign y U_set eU ω.1 (eU ω.2.2).1 = true ∧
      sumCrit ω ≤ boundR := by
    by_contra hnot
    push Not at hnot
    have hsub : (Finset.univ.filter fun ω : SubsetCard M t_U × Fin M × Fin M =>
        ω.2.1 ≠ ω.2.2 ∧
        sampleAssign y U_set eU ω.1 (eU ω.2.1).1 = true ∧
        sampleAssign y U_set eU ω.1 (eU ω.2.2).1 = true) ⊆
        (Finset.univ.filter fun ω : SubsetCard M t_U × Fin M × Fin M => boundR < sumCrit ω) := by
      intro ω hω
      have hm := (Finset.mem_filter.mp hω).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot ω hm.1 hm.2.1 hm.2.2⟩
    have hcard_le : ((Finset.univ.filter fun ω : SubsetCard M t_U × Fin M × Fin M =>
          ω.2.1 ≠ ω.2.2 ∧
          sampleAssign y U_set eU ω.1 (eU ω.2.1).1 = true ∧
          sampleAssign y U_set eU ω.1 (eU ω.2.2).1 = true).card : ℝ) ≤
        ((Finset.univ.filter fun ω : SubsetCard M t_U × Fin M × Fin M =>
          boundR < sumCrit ω).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    have hden_pos : (0 : ℝ) < (Fintype.card (SubsetCard M t_U) : ℝ) * (M : ℝ) * (M : ℝ) := by
      rw [card_subsetCard]
      exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos htM)) (Nat.cast_pos.mpr hM_pos))
        (Nat.cast_pos.mpr hM_pos)
    have hdiv_le := div_le_div_of_nonneg_right hcard_le hden_pos.le
    linarith [hev_lb, hdiv_le, hmarkov]
  obtain ⟨⟨T, iv, iw⟩, hivw, hxv, hxw, hcrit_ub⟩ := hwitness_ω
  let x := sampleAssign y U_set eU T
  let v := (eU iv).1
  let w := (eU iw).1
  have hv_U : v ∈ U_set := (eU iv).2
  have hw_U : w ∈ U_set := (eU iw).2
  have huv : u ≠ v := fun heq => (Finset.mem_sdiff.mp hv_U).2 (heq ▸ hu_mem_FQ)
  have huw : u ≠ w := fun heq => (Finset.mem_sdiff.mp hw_U).2 (heq ▸ hu_mem_FQ)
  have hvw : v ≠ w := fun heq => hivw (eU.injective (Subtype.ext heq))
  have hxu : x u = false := by
    dsimp only [x]
    rw [sampleAssign_fixed y rfl eU T hu_mem_FQ, hyu]
  have hbal : IsBalanced x := by
    rw [isBalanced_iff_hammingWeight]
    dsimp only [x]
    rw [sampleAssign_hammingWeight y rfl eU T]
    omega
  have hQ_still : Q ⊆ criticalGates S x u (-1) := by
    intro g hg
    have hg0 := Finset.mem_filter.mp (hQ_sub hg)
    have hS_sub : S g ⊆ F_Q := Finset.subset_biUnion_of_mem S hg
    have hcongr : signedGateSum x (S g) = signedGateSum y (S g) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hxj : x j = y j := sampleAssign_fixed y rfl eU T (hS_sub hj)
      simp only [hxj]
    rw [criticalGates, Finset.mem_filter]
    refine ⟨hg0.1, ?_⟩
    rw [hcongr]
    exact hg0.2
  have hu_lb : boundR ≤ (criticalCount S x u (-1) : ℝ) := by
    have h1 : (Q.card : ℝ) ≤ (criticalCount S x u (-1) : ℝ) :=
      by exact_mod_cast Finset.card_le_card hQ_still
    rw [hQ_card] at h1
    exact le_trans hq_dom h1
  have hfinal : (∑ r ∈ ({(-1 : Int), 0, 1} : Finset Int),
      (criticalCount S x v r + criticalCount S x w r) : Nat) ≤ criticalCount S x u (-1) := by
    have hr_le : ((∑ r ∈ ({(-1 : Int), 0, 1} : Finset Int),
        (criticalCount S x v r + criticalCount S x w r) : Nat) : ℝ) ≤
        (criticalCount S x u (-1) : ℝ) := by
      push_cast
      exact le_trans hcrit_ub hu_lb
    exact_mod_cast hr_le
  exact ⟨x, u, v, w, hbal, huv, huw, hvw, hxu, hxv, hxw, hfinal⟩

end Lemma6

end PNP.EGMR20BeckFialaCriticalDiscrepancyCore
