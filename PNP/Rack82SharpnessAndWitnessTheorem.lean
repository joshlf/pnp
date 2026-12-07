/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rack82TwoOracleSeparationsCore

/-!
# Rackoff (1982) Sharpness Contrasts and Executable Finite Witnesses

This module complements `PNP.Rack82RelativizedRPModelCore` and
`PNP.Rack82TwoOracleSeparationsCore` with exact sharpness theorems demonstrating why every
quantitative hypothesis in Charles Rackoff (1982), *"Relativized Questions Involving Probabilistic
Algorithms"*, *Journal of the ACM* **29**(1):261–268 (`doi:10.1145/322290.322306`), is tight,
together with four finite, kernel-checked `by decide` witnesses.

## Main Contents

1. **Sharpness Contrasts (Section 1):**
   - **Tightness of the Heavy-Query Double-Counting Bound (`rack82_heavy_query_count_tight`):**
     For any query-set family with `≤ t` queries per coin outcome and threshold `p = 1 / k`, the
     heavy-query set has size at most `k * t = t / p`, and this bound is attained with exact
     equality by a uniform disjoint partition (`uniformPartitionBlocks`) whenever `k * t ≤ 2 ^ n`.
   - **Why `≥ 2 ^ (n - 1)` Witnesses Are Required for One-Sample `RP`
     (`rack82_singleton_witness_fails_one_sample_rp`):**
     A singleton witness set `{w₀} ⊆ {0, 1}^n` (`n ≥ 2`) has uniform single-sample hit probability
     `1 / 2 ^ n ≤ 1 / 4 < 1 / 2`, directly contrasting `oracleA` (singleton witnesses → `NP \ RP`)
     with `oracleB` (`≥ 2 ^ (n - 1)` witnesses → `RP \ P`).
   - **One-Sided (`RP`) vs. Two-Sided (`BPP`) Error Contrast
     (`rack82_one_sided_vs_two_sided_error_contrast`):**
     Exhibits an explicit 2-coin machine (`twoSidedFalseMach`) that is a valid `BPP^O` decider for
     the empty language (`accProb = 1 / 4 ≤ 1 / 3`) yet violates `RP^O` zero-false-positive
     soundness on every input, alongside an explicit 1-coin machine (`halfOneSidedMach`) that is
     a valid `RP^O` decider (`accProb = 1 / 2 < 2 / 3`) requiring 2-run amplification
     (`3 / 4 ≥ 2 / 3`) to enter `BPP^O`.
2. **Executable `by decide` Witnesses (Section 2):**
   - `rack82_witness_heavy_query_fin8`: exact tight `t = 2`, `p = 1 / 4`, `|Heavy| = 8` witness on
     `Fin 8`.
   - `rack82_witness_oracleB_dense_cube3`: exact `oracleB` dense-vs-empty diagonalization witness
     on `{0, 1}^3` (`8 - 2 = 6 ≥ 4 = 2 ^ 2`).
   - `rack82_witness_oracleA_singleton_nonheavy_cube3`: exact `oracleA` singleton unqueried
     non-heavy witness selection on `{0, 1}^3`.
   - `rack82_witness_rp_amplification_1_2_3`: exact `RP` `1/2 → 3/4 → 7/8` amplification witness.
-/

set_option autoImplicit false

namespace PNP.Rack82SharpnessAndWitnessTheorem

open scoped BigOperators
open PNP.Rack82RelativizedRPModelCore PNP.Rack82TwoOracleSeparationsCore

/-! ## Section 1: Quantitative Sharpness Contrasts -/

/-- Hit count of `w : Fin (2 ^ n)` under an abstract query-set family `Q : Fin m → Finset (Fin (2 ^ n))`. -/
def familyHitCount {m n : Nat} (Q : Fin m → Finset (Fin (2 ^ n))) (w : Fin (2 ^ n)) : Nat :=
  (Finset.univ.filter fun r : Fin m => w ∈ Q r).card

/-- Rational hit probability `|{r | w ∈ Q r}| / m` under a query-set family `Q`. -/
def familyHitProb {m n : Nat} (Q : Fin m → Finset (Fin (2 ^ n))) (w : Fin (2 ^ n)) : ℚ :=
  (familyHitCount Q w : ℚ) / (m : ℚ)

/-- Heavy-query set `{w : Fin (2 ^ n) | p ≤ familyHitProb Q w}` for an abstract query-set family. -/
def familyHeavySet {m n : Nat} (Q : Fin m → Finset (Fin (2 ^ n))) (p : ℚ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun w : Fin (2 ^ n) => p ≤ familyHitProb Q w

/-- Uniform disjoint partition of `k * t` strings in `Fin (2 ^ n)` into `k` blocks of size `t`. -/
def uniformPartitionBlocks (n k t : Nat) (r : Fin k) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun w : Fin (2 ^ n) => r.val * t ≤ w.val ∧ w.val < (r.val + 1) * t

/-- Every block in `uniformPartitionBlocks n k t` has exact cardinality `t` when `k * t ≤ 2 ^ n`. -/
theorem uniformPartitionBlocks_card {n k t : Nat} (hkt : k * t ≤ 2 ^ n) (r : Fin k) :
    (uniformPartitionBlocks n k t r).card = t := by
  have hbij : (uniformPartitionBlocks n k t r).card = (Finset.univ : Finset (Fin t)).card := by
    refine Finset.card_bij (fun w hw => ⟨w.val - r.val * t, by
        have hmem := (Finset.mem_filter.mp hw).2
        have hmul : (r.val + 1) * t = r.val * t + t := by rw [Nat.add_mul, Nat.one_mul]
        omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (Finset.mem_filter.mp hw₁).2
      have h2 := (Finset.mem_filter.mp hw₂).2
      have hv := congrArg Fin.val heq
      dsimp only at hv
      ext; omega
    · intro j _
      have hlt : r.val * t + j.val < 2 ^ n := by
        have hr1 : r.val + 1 ≤ k := r.isLt
        have hmul : (r.val + 1) * t ≤ k * t := Nat.mul_le_mul_right t hr1
        have hexp : (r.val + 1) * t = r.val * t + t := by rw [Nat.add_mul, Nat.one_mul]
        omega
      refine ⟨⟨r.val * t + j.val, hlt⟩, ?_, ?_⟩
      · simp only [uniformPartitionBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
        have hexp : (r.val + 1) * t = r.val * t + t := by rw [Nat.add_mul, Nat.one_mul]
        omega
      · ext; dsimp only; omega
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- **Tightness of Rackoff Heavy-Query Double Counting (`rack82_heavy_query_count_tight`):**
1. **Upper bound:** For every `m ≥ 1`, `t : Nat`, `p > 0`, and query-set family
   `Q : Fin m → Finset (Fin (2 ^ n))` with `∀ r, (Q r).card ≤ t`, we have
   `p * |(familyHeavySet Q p)| ≤ t`.
2. **Exact attainment:** Whenever `1 ≤ k`, `1 ≤ t`, and `k * t ≤ 2 ^ n`, the uniform partition
   `uniformPartitionBlocks n k t` makes exactly `t` queries per coin outcome and attains
   `|(familyHeavySet (uniformPartitionBlocks n k t) (1 / k))| = k * t` with exact equality. -/
theorem rack82_heavy_query_count_tight (n : Nat) :
    (∀ {m t : Nat} {p : ℚ}, 1 ≤ m → 0 < p → ∀ (Q : Fin m → Finset (Fin (2 ^ n))),
      (∀ r : Fin m, (Q r).card ≤ t) →
      p * ((familyHeavySet Q p).card : ℚ) ≤ (t : ℚ)) ∧
    (∀ {k t : Nat}, 1 ≤ k → 1 ≤ t → k * t ≤ 2 ^ n →
      (∀ r : Fin k, (uniformPartitionBlocks n k t r).card = t) ∧
      (familyHeavySet (uniformPartitionBlocks n k t) (1 / (k : ℚ))).card = k * t) := by
  constructor
  · intro m t p hm _hp Q hQ
    have hswap : ∑ w : Fin (2 ^ n), familyHitCount Q w = ∑ r : Fin m, (Q r).card := by
      simp only [familyHitCount, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.card_filter]
      congr 1; ext w; simp
    have hnat : ∑ w : Fin (2 ^ n), familyHitCount Q w ≤ m * t := by
      rw [hswap]
      calc ∑ r : Fin m, (Q r).card
          ≤ ∑ _r : Fin m, t := Finset.sum_le_sum fun r _ => hQ r
        _ = m * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    have hsum_le : ∑ w : Fin (2 ^ n), familyHitProb Q w ≤ (t : ℚ) := by
      unfold familyHitProb
      have hdiv : (∑ w : Fin (2 ^ n), (familyHitCount Q w : ℚ) / (m : ℚ)) =
          (∑ w : Fin (2 ^ n), (familyHitCount Q w : ℚ)) / (m : ℚ) := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [hdiv, div_le_iff₀ hm_pos]
      have hq : (∑ w : Fin (2 ^ n), (familyHitCount Q w : ℚ)) ≤ (m : ℚ) * (t : ℚ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hnat
      linarith
    have h1 : p * ((familyHeavySet Q p).card : ℚ) ≤
        ∑ w ∈ familyHeavySet Q p, familyHitProb Q w := by
      calc p * ((familyHeavySet Q p).card : ℚ)
          = ∑ _w ∈ familyHeavySet Q p, p := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ w ∈ familyHeavySet Q p, familyHitProb Q w :=
              Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
    have h2 : ∑ w ∈ familyHeavySet Q p, familyHitProb Q w ≤
        ∑ w : Fin (2 ^ n), familyHitProb Q w :=
      Finset.sum_le_univ_sum_of_nonneg fun w => by unfold familyHitProb; positivity
    exact le_trans h1 (le_trans h2 hsum_le)
  · intro k t hk ht hkt
    refine ⟨fun r => uniformPartitionBlocks_card hkt r, ?_⟩
    have hhit : ∀ w : Fin (2 ^ n),
        familyHitCount (uniformPartitionBlocks n k t) w = if w.val < k * t then 1 else 0 := by
      intro w
      unfold familyHitCount
      split_ifs with hlt
      · let r0 : Fin k := ⟨w.val / t, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        have hflt : (Finset.univ.filter fun r : Fin k => w ∈ uniformPartitionBlocks n k t r) =
            {r0} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, uniformPartitionBlocks,
            Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩
            ext
            have hmul : (r.val + 1) * t = r.val * t + t := by rw [Nat.add_mul, Nat.one_mul]
            have hdiv : w.val / t = r.val := by
              have hge : r.val ≤ w.val / t := (Nat.le_div_iff_mul_le (by omega)).mpr h1
              have hlt' : w.val / t < r.val + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
              omega
            exact hdiv.symm
          · rintro rfl
            dsimp only [r0]
            have hmod : w.val % t < t := Nat.mod_lt _ (by omega)
            have hmul : (w.val / t + 1) * t = (w.val / t) * t + t := by rw [Nat.add_mul, Nat.one_mul]
            have hdivmod : t * (w.val / t) + w.val % t = w.val := Nat.div_add_mod w.val t
            have hcomm : (w.val / t) * t = t * (w.val / t) := Nat.mul_comm _ _
            exact ⟨by omega, by omega⟩
        rw [hflt, Finset.card_singleton]
      · have hemp : (Finset.univ.filter fun r : Fin k => w ∈ uniformPartitionBlocks n k t r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro r _ hmem
          simp only [uniformPartitionBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have hle : (r.val + 1) * t ≤ k * t := Nat.mul_le_mul_right t r.isLt
          omega
        rw [hemp, Finset.card_empty]
    have hheavy_eq : familyHeavySet (uniformPartitionBlocks n k t) (1 / (k : ℚ)) =
        Finset.univ.filter fun w : Fin (2 ^ n) => w.val < k * t := by
      ext w
      unfold familyHeavySet familyHitProb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hhit w]
      have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
      split_ifs with hlt
      · simp [hlt]
      · simp [hlt]; omega
    rw [hheavy_eq]
    have hbij : (Finset.univ.filter fun w : Fin (2 ^ n) => w.val < k * t).card =
        (Finset.univ : Finset (Fin (k * t))).card := by
      refine Finset.card_bij (fun w hw => ⟨w.val, (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ _ w₂ _ heq
        ext
        exact Fin.mk.inj heq
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hkt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Singleton oracle containing only `finToWord n w₀`. -/
def singletonOracle (n : Nat) (w₀ : Fin (2 ^ n)) : Oracle :=
  fun q => decide (q = finToWord n w₀)

/-- **Singleton Witness Fails One-Sample `RP` (`rack82_singleton_witness_fails_one_sample_rp`):**
For every `n ≥ 2` and every singleton witness `w₀ : Fin (2 ^ n)`:
1. `unaryWord n` lies in `diagTestLang (singletonOracle n w₀)`;
2. The canonical one-sample `RP` machine `diagTestRPMach` accepts `unaryWord n` with probability
   exactly `1 / 2 ^ n ≤ 1 / 4 < 1 / 2`.
This quantitatively explains why `oracleA` (singleton witnesses) yields `NP \ RP` while `oracleB`
(`≥ 2 ^ (n - 1)` witnesses) yields `RP \ P`. -/
theorem rack82_singleton_witness_fails_one_sample_rp {n : Nat} (hn : 2 ≤ n)
    (w₀ : Fin (2 ^ n)) :
    diagTestLang (singletonOracle n w₀) (unaryWord n) = true ∧
    diagTestRPMach.accProb (singletonOracle n w₀) (unaryWord n) = 1 / (2 ^ n : ℚ) ∧
    diagTestRPMach.accProb (singletonOracle n w₀) (unaryWord n) ≤ 1 / 4 ∧
    diagTestRPMach.accProb (singletonOracle n w₀) (unaryWord n) < 1 / 2 := by
  have hunary : isUnary (unaryWord n) = true :=
    (isUnary_iff_eq_unaryWord (unaryWord n)).mpr (by simp)
  have hL : diagTestLang (singletonOracle n w₀) (unaryWord n) = true := by
    unfold diagTestLang singletonOracle
    simp only [hunary, Bool.true_and, decide_eq_true_eq]
    refine ⟨w₀.cast (by rw [unaryWord_length]), ?_⟩
    rw [finToWord_cast (unaryWord_length n).symm w₀]
  have hprob : diagTestRPMach.accProb (singletonOracle n w₀) (unaryWord n) = 1 / (2 ^ n : ℚ) := by
    unfold ProbOracleMach.accProb ProbOracleMach.accCount
    have hcoin : diagTestRPMach.coinBound.eval (unaryWord n).length = n := by
      simp [diagTestRPMach, PolyBound.eval_id]
    have htime : diagTestRPMach.timeBound.eval (unaryWord n).length = 1 * n + 1 := by
      simp [diagTestRPMach, PolyBound.eval_linear]
    have hflt : (Finset.univ.filter fun r : Fin (2 ^ (diagTestRPMach.coinBound.eval (unaryWord n).length)) =>
        diagTestRPMach.evalAt (singletonOracle n w₀) (unaryWord n) r = true).card = 1 := by
      let r₀ : Fin (2 ^ (diagTestRPMach.coinBound.eval (unaryWord n).length)) :=
        w₀.cast (by rw [hcoin])
      have heq_set : (Finset.univ.filter fun r : Fin (2 ^ (diagTestRPMach.coinBound.eval (unaryWord n).length)) =>
          diagTestRPMach.evalAt (singletonOracle n w₀) (unaryWord n) r = true) = {r₀} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hr_cast : finToWord (diagTestRPMach.coinBound.eval (unaryWord n).length) r =
            finToWord n (r.cast (by rw [hcoin])) := (finToWord_cast hcoin r).symm
        have hlen : (finToWord n (r.cast (by rw [hcoin]))).length ≤ 1 * n + 1 := by
          rw [finToWord_length]; omega
        unfold ProbOracleMach.evalAt
        have hprog : diagTestRPMach.prog = .andP .isUnaryX (.query .varAux) := rfl
        rw [htime, hprog, hr_cast]
        simp only [evalProg, evalWordExpr, hunary, Bool.true_and, hlen, ↓reduceIte,
          singletonOracle]
        change decide (finToWord n (r.cast (by rw [hcoin])) = finToWord n w₀) = true ↔ r = r₀
        rw [decide_eq_true_eq]
        constructor
        · intro heq
          have hfin := finToWord_injective heq
          ext; simpa [r₀] using congrArg Fin.val hfin
        · rintro rfl
          rfl
      rw [heq_set, Finset.card_singleton]
    rw [hflt, hcoin]
    simp
  have hpow4 : (4 : ℚ) ≤ (2 ^ n : ℚ) := by
    have hnat : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    exact_mod_cast hnat
  have hle4 : 1 / (2 ^ n : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpow4
  exact ⟨hL, hprob, by rw [hprob]; exact hle4, by rw [hprob]; linarith⟩

/-- Explicit 2-coin machine deciding `fun _ => false` with `1 / 4` false-positive rate (valid
`BPP^O`, invalid `RP^O`). -/
def twoSidedFalseMach : ProbOracleMach where
  prog := .eqExpr .varAux (.constW [false, false])
  timeBound := PolyBound.ofConst 1
  coinBound := PolyBound.ofConst 2

/-- Explicit 1-coin machine deciding `fun _ => true` with exact acceptance probability `1 / 2`
(valid `RP^O`, below raw `BPP^O` threshold `2 / 3` prior to amplification). -/
def halfOneSidedMach : ProbOracleMach where
  prog := .eqExpr .varAux (.constW [true])
  timeBound := PolyBound.ofConst 1
  coinBound := PolyBound.ofConst 1

/-- **One-Sided (`RP`) vs. Two-Sided (`BPP`) Error Contrast
(`rack82_one_sided_vs_two_sided_error_contrast`):**
For every oracle `O`:
1. `twoSidedFalseMach` achieves acceptance probability `1 / 4 ≤ 1 / 3` on every input `x` (so it
   is a valid `BPP^O` decider for the empty language `fun _ => false`), yet violates `RP^O`
   zero-false-positive soundness on every `x` (`∃ r, evalAt = true`).
2. `halfOneSidedMach` achieves acceptance probability `1 / 2 < 2 / 3` on every input `x` (valid
   `RP^O` decider for `fun _ => true`, failing raw `BPP` threshold `2 / 3`), while 2-run
   `OR`-amplification (`orAmplifyMach`) boosts its acceptance probability to `3 / 4 ≥ 2 / 3`. -/
theorem rack82_one_sided_vs_two_sided_error_contrast (O : Oracle) (x : Word) :
    (twoSidedFalseMach.accProb O x = 1 / 4 ∧
      twoSidedFalseMach.accProb O x ≤ 1 / 3 ∧
      ∃ r : Fin (2 ^ (twoSidedFalseMach.coinBound.eval x.length)),
        twoSidedFalseMach.evalAt O x r = true) ∧
    (halfOneSidedMach.accProb O x = 1 / 2 ∧
      halfOneSidedMach.accProb O x < 2 / 3 ∧
      (orAmplifyMach halfOneSidedMach (PolyBound.ofConst 2)).accProb O x = 3 / 4 ∧
      (2 / 3 : ℚ) ≤ (orAmplifyMach halfOneSidedMach (PolyBound.ofConst 2)).accProb O x) := by
  have h2_coin : twoSidedFalseMach.coinBound.eval x.length = 2 := PolyBound.eval_ofConst 2 x.length
  have h2_eval : ∀ r : Fin (2 ^ (twoSidedFalseMach.coinBound.eval x.length)),
      twoSidedFalseMach.evalAt O x r =
        decide (finToWord 2 (r.cast (by rw [h2_coin])) = [false, false]) := by
    intro r
    unfold ProbOracleMach.evalAt
    have hprog : twoSidedFalseMach.prog = .eqExpr .varAux (.constW [false, false]) := rfl
    rw [hprog]
    simp only [evalProg, evalWordExpr, finToWord_cast h2_coin r]
    rfl
  have h2_prob : twoSidedFalseMach.accProb O x = 1 / 4 := by
    unfold ProbOracleMach.accProb ProbOracleMach.accCount
    have hbij : (Finset.univ.filter fun r : Fin (2 ^ (twoSidedFalseMach.coinBound.eval x.length)) =>
        twoSidedFalseMach.evalAt O x r = true).card =
        (Finset.univ.filter fun u : Fin (2 ^ 2) => finToWord 2 u = [false, false]).card := by
      refine Finset.card_bij (fun r _ => r.cast (by rw [h2_coin])) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h2_eval r, decide_eq_true_eq] at hr ⊢
        exact hr
      · intro r₁ _ r₂ _ heq; ext; simpa using congrArg Fin.val heq
      · intro u hu
        refine ⟨u.cast (by rw [h2_coin]), ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h2_eval, decide_eq_true_eq] at hu ⊢
        simpa using hu
    have hcard1 : (Finset.univ.filter fun u : Fin (2 ^ 2) => finToWord 2 u = [false, false]).card = 1 := by
      decide
    rw [hbij, hcard1, h2_coin]; norm_num
  have h2_fp : ∃ r : Fin (2 ^ (twoSidedFalseMach.coinBound.eval x.length)),
      twoSidedFalseMach.evalAt O x r = true := by
    let r0 : Fin (2 ^ (twoSidedFalseMach.coinBound.eval x.length)) :=
      (⟨0, by decide⟩ : Fin (2 ^ 2)).cast (by rw [h2_coin])
    refine ⟨r0, ?_⟩
    rw [h2_eval r0]
    have hcast0 : r0.cast (by rw [h2_coin]) = (⟨0, by decide⟩ : Fin (2 ^ 2)) := by ext; rfl
    rw [hcast0]
    decide
  have h1_coin : halfOneSidedMach.coinBound.eval x.length = 1 := PolyBound.eval_ofConst 1 x.length
  have h1_eval : ∀ r : Fin (2 ^ (halfOneSidedMach.coinBound.eval x.length)),
      halfOneSidedMach.evalAt O x r =
        decide (finToWord 1 (r.cast (by rw [h1_coin])) = [true]) := by
    intro r
    unfold ProbOracleMach.evalAt
    have hprog : halfOneSidedMach.prog = .eqExpr .varAux (.constW [true]) := rfl
    rw [hprog]
    simp only [evalProg, evalWordExpr, finToWord_cast h1_coin r]
    rfl
  have h1_prob : halfOneSidedMach.accProb O x = 1 / 2 := by
    unfold ProbOracleMach.accProb ProbOracleMach.accCount
    have hbij : (Finset.univ.filter fun r : Fin (2 ^ (halfOneSidedMach.coinBound.eval x.length)) =>
        halfOneSidedMach.evalAt O x r = true).card =
        (Finset.univ.filter fun u : Fin (2 ^ 1) => finToWord 1 u = [true]).card := by
      refine Finset.card_bij (fun r _ => r.cast (by rw [h1_coin])) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1_eval r, decide_eq_true_eq] at hr ⊢
        exact hr
      · intro r₁ _ r₂ _ heq; ext; simpa using congrArg Fin.val heq
      · intro u hu
        refine ⟨u.cast (by rw [h1_coin]), ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1_eval, decide_eq_true_eq] at hu ⊢
        simpa using hu
    have hcard1 : (Finset.univ.filter fun u : Fin (2 ^ 1) => finToWord 1 u = [true]).card = 1 := by
      decide
    rw [hbij, hcard1, h1_coin]; norm_num
  have hamp : (orAmplifyMach halfOneSidedMach (PolyBound.ofConst 2)).accProb O x = 3 / 4 := by
    have hform := orAmplifyMach_accProb halfOneSidedMach (PolyBound.ofConst 2) O x
    simp only [PolyBound.eval_ofConst, h1_prob] at hform
    linarith
  exact ⟨⟨h2_prob, by linarith, h2_fp⟩, ⟨h1_prob, by linarith, hamp, by linarith⟩⟩

/-! ## Section 2: Executable `by decide` Finite Witnesses -/

/-- **Executable Witness 1 (`rack82_witness_heavy_query_fin8`):**
Exact double-counting heavy-query cardinality witness on `Fin 8` with `4` coin outcomes and `t = 2`
queries per coin (`Q r = {2 * r, 2 * r + 1}`): total query hits equal `8 = 4 * 2`, every `w : Fin 8`
has hit count `1`, and `|Heavy(1 / 4)| = 8 = 2 / (1 / 4)` (exact sharpness attainment). -/
theorem rack82_witness_heavy_query_fin8 :
    let Q : Fin 4 → List (Fin 8) := fun r =>
      [⟨2 * r.val, by omega⟩, ⟨2 * r.val + 1, by omega⟩]
    let hitCount : Fin 8 → Nat := fun w =>
      ((List.finRange 4).filter fun r => decide (w ∈ Q r)).length
    ((List.finRange 8).map hitCount).sum = 4 * 2 ∧
    (∀ w : Fin 8, hitCount w = 1) ∧
    ((List.finRange 8).filter fun w => decide (1 ≤ hitCount w)).length = 8 := by
  decide

/-- **Executable Witness 2 (`rack82_witness_oracleB_dense_cube3`):**
Exact `oracleB` dense-vs-empty diagonalization witness on `{0, 1}^3` (`Fin 8`) with a deterministic
query trace of length `t = 2`: leaving the `2` queried strings `false` and setting all remaining `6`
unqueried strings `true` yields `6 ≥ 4 = 2 ^ 2` (`≥ 1 / 2` density) while preserving every queried
string as `false`. -/
theorem rack82_witness_oracleB_dense_cube3 :
    let detTrace : List (Fin 8) := [⟨0, by decide⟩, ⟨5, by decide⟩]
    let oracleB3 : Fin 8 → Bool := fun w => decide (w ∉ detTrace)
    ((List.finRange 8).filter fun w => oracleB3 w).length = 6 ∧
    2 * ((List.finRange 8).filter fun w => oracleB3 w).length ≥ 8 ∧
    (∀ q ∈ detTrace, oracleB3 q = false) := by
  decide

/-- **Executable Witness 3 (`rack82_witness_oracleA_singleton_nonheavy_cube3`):**
Exact `oracleA` singleton non-heavy witness selection on `{0, 1}^3` (`Fin 8`) with deterministic
trace `[0]` and a 4-coin machine whose heavy set (`hitCount ≥ 2`, i.e., prob `≥ 1 / 2`) is
`{1, 2, 3, 4}`: the explicit witness `5 : Fin 8` lies outside both `detTrace` and `Heavy`, with
hit count `0 < 2`. -/
theorem rack82_witness_oracleA_singleton_nonheavy_cube3 :
    let detTrace : List (Fin 8) := [⟨0, by decide⟩]
    let probTraces : Fin 4 → List (Fin 8) := fun r =>
      match r.val with
      | 0 => [⟨1, by decide⟩, ⟨2, by decide⟩]
      | 1 => [⟨1, by decide⟩, ⟨2, by decide⟩]
      | 2 => [⟨3, by decide⟩, ⟨4, by decide⟩]
      | _ => [⟨3, by decide⟩, ⟨4, by decide⟩]
    let hitCount : Fin 8 → Nat := fun w =>
      ((List.finRange 4).filter fun r => decide (w ∈ probTraces r)).length
    let heavy : List (Fin 8) := (List.finRange 8).filter fun w => decide (2 ≤ hitCount w)
    let wStar : Fin 8 := ⟨5, by decide⟩
    heavy.length = 4 ∧ wStar ∉ detTrace ∧ wStar ∉ heavy ∧ hitCount wStar = 0 := by
  decide

/-- **Executable Witness 4 (`rack82_witness_rp_amplification_1_2_3`):**
Exact `RP` error amplification witness across `1`, `2`, and `3` independent runs of a `1 / 2`-sound
`RP` coin predicate over `Fin 2`, `Fin 4`, and `Fin 8`: accepting counts are `1 / 2`, `3 / 4`, and
`7 / 8`, with `2` runs already clearing `BPP`'s `2 / 3` threshold (`3 * 3 ≥ 2 * 4`). -/
theorem rack82_witness_rp_amplification_1_2_3 :
    let acc1 := ((List.finRange 2).filter fun r => decide (r.val % 2 = 1)).length
    let acc2 := ((List.finRange 4).filter fun r =>
      decide (r.val % 2 = 1 ∨ (r.val / 2) % 2 = 1)).length
    let acc3 := ((List.finRange 8).filter fun r =>
      decide (r.val % 2 = 1 ∨ (r.val / 2) % 2 = 1 ∨ (r.val / 4) % 2 = 1)).length
    acc1 = 1 ∧ acc2 = 3 ∧ acc3 = 7 ∧ 3 * acc2 ≥ 2 * 4 ∧ 8 * acc3 = 7 * 8 := by
  decide

end PNP.Rack82SharpnessAndWitnessTheorem
