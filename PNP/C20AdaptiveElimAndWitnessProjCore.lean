/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.C20SmallClauseAndGreedyElimCore

/-!
# Adaptive Large-Clause Elimination & Witness-Projection Core (`Cook '20`)

This module extends `PNP.C20SmallClauseAndGreedyElimCore` with the large-clause covering lemmas,
witness-projection repair, and adaptive biased-restriction Martingale Chernoff bounds of
Joshua Cook, *Size Bounds on Low Depth Circuits for Promise Majority*, **FSTTCS 2020**, LIPIcs
Vol. 182, pp. 19:1–19:14 (`https://doi.org/10.4230/LIPIcs.FSTTCS.2020.19`):

1. **Corollary 14, Covering Lemmas (`Lemma 15`–`Corollary 17`), & Monotone DNF Bound (`Lemma 18`):**
   - Instantiates `cor14_elim_small_clauses` (`[Cook20-E2]` positive base-`1/ε` width) and its
     monotone zero-only specialization `cor14_monotone_elim_small_clauses`.
   - Proves `lemma15_monotone_cover` and `cor16_monotone_cover_exp` for monotone DNFs, plus the
     repaired `[Cook20-E6]` non-monotone large-clause elimination `cor17_nonmonotone_width_reduction`
     with threshold `⌈4 p ln |F|⌉ + 1`.
   - Proves `lemma18_monotone_dnf_lb`, bounding every monotone DNF solving `MajOne n q_maj` that
     rejects `D_q` (`q ≤ q_maj`) with probability at least `1 / n^α`.
2. **Witness Projection, Adaptive Tree Chernoff, & General DNF Bound (`Lemma 19`, `[Cook20-E4]`):**
   - Proves `witness_projection_lemma` (repairing `[Cook20-E4]` against negative literals) and
     `nonempty_false_majOne_card_gt` for restricted DNFs.
   - Defines deterministic-choice adaptive `D_q` restriction sampling `adaptRestr`, proves exact
     sampling invariance `dEpsExpect_adaptRestr_prob`, derives an elementary finite-tree Doob-
     martingale Chernoff bound `adaptHitCount_chernoff`, and concludes `lemma19_general_dnf_lb`.
-/

set_option autoImplicit false

namespace PNP.C20AdaptiveElimAndWitnessProjCore

open scoped BigOperators
open Finset
open PNP.C20SmallClauseAndGreedyElimCore

/-! ## Section 1: Shared Double-Counting, `Corollary 14`–`Corollary 17`, & `Lemma 18` -/

section CoveringAndMonotoneLB

-- Shared product comparison over `Finset.range k` without `gcongr` binder ambiguity.
private theorem prod_range_le_prod_range {k : ℕ} {f g : ℕ → ℝ}
    (hf0 : ∀ i < k, 0 ≤ f i) (hfg : ∀ i < k, f i ≤ g i) :
    (∏ i ∈ Finset.range k, f i) ≤ ∏ i ∈ Finset.range k, g i := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have ihm := ih (fun i hi => hf0 i (Nat.lt_succ_of_lt hi))
        (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
      have hp0 : 0 ≤ ∏ i ∈ Finset.range m, f i :=
        Finset.prod_nonneg fun i hi => hf0 i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
      exact mul_le_mul ihm (hfg m (Nat.lt_succ_self m)) (hf0 m (Nat.lt_succ_self m)) (hp0.trans ihm)

-- Shared `2 * ln x ≤ x` bound for all `6 ≤ ln x`.
private theorem two_log_le_self {x : ℝ} (hx_pos : 0 < x) (hlog : 6 ≤ Real.log x) :
    2 * Real.log x ≤ x := by
  have hexp := Real.add_one_le_exp (Real.log x / 2)
  have hsq : (Real.log x / 2 + 1) ^ 2 ≤ (Real.exp (Real.log x / 2)) ^ 2 := by
    nlinarith [Real.exp_pos (Real.log x / 2)]
  have hpow : (Real.exp (Real.log x / 2)) ^ 2 = x := by
    rw [← Real.exp_nat_mul]
    have heq : (↑(2 : ℕ) : ℝ) * (Real.log x / 2) = Real.log x := by norm_num; ring
    rw [heq, Real.exp_log hx_pos]
  nlinarith

-- Shared positivity from logarithmic lower bound `2 ≤ ln n`.
private theorem nat_pos_of_two_le_log {n : ℕ} (hlog : 2 ≤ Real.log (n : ℝ)) : (0 : ℝ) < n := by
  by_contra hle
  have hn0 : n = 0 := by exact_mod_cast le_antisymm (le_of_not_gt hle) (Nat.cast_nonneg n)
  subst hn0; simp at hlog; linarith only [hlog]

-- Shared `-ln q ≥ 1/2` bound for `0 < q ≤ 1/2`.
private theorem half_le_neg_log_of_le_half {q : ℝ} (hq0 : 0 < q) (hq_half : q ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ -Real.log q := by
  have hle := Real.log_le_log hq0 hq_half
  rw [one_div, Real.log_inv] at hle; linarith only [hle, half_le_log_two]

-- Shared double-counting step for `monotone_cover_step`, `nonmonotone_width_step`, & `remClauses_adapt_step`.
private theorem double_count_step_shrink {n w mult : ℕ} {U : Finset (Fin n)} {G : NormDNF n}
    {v : Fin n} (s₁ : Restriction n) (_hm_pos : 0 < mult) (hU_ne : U.Nonempty)
    (hG_min : ∀ C ∈ G, w ≤ C.width) (hU_sub : ∀ C ∈ G, C.vars ⊆ U)
    (hv_max : ∀ u ∈ U, (G.filter fun C => u ∈ C.vars).card ≤ (G.filter fun C => v ∈ C.vars).card)
    (hkill : (G.filter fun C => v ∈ C.vars).card ≤ mult * (G.filter fun C => C.killedBy s₁).card) :
    ((restrictDNF s₁ G).card : ℝ) ≤ (G.card : ℝ) * (1 - (w : ℝ) / ((mult : ℝ) * (U.card : ℝ))) := by
  let hitCnt : Fin n → ℕ := fun u => (G.filter fun C => u ∈ C.vars).card
  have hsum_dc : (∑ C ∈ G, C.width) = ∑ u ∈ U, hitCnt u := by
    calc (∑ C ∈ G, C.width)
        = ∑ C ∈ G, (C.vars ∩ U).card :=
            Finset.sum_congr rfl fun C hCG => by rw [Clause.width, Finset.inter_eq_left.mpr (hU_sub C hCG)]
      _ = ∑ C ∈ G, ∑ u ∈ U, (if u ∈ C.vars then 1 else 0) := Finset.sum_congr rfl fun C _ => by
            rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ u ∈ U, ∑ C ∈ G, (if u ∈ C.vars then 1 else 0) := Finset.sum_comm
      _ = ∑ u ∈ U, hitCnt u := Finset.sum_congr rfl fun u _ => by
            dsimp [hitCnt]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hpig : w * G.card ≤ U.card * hitCnt v := by
    calc w * G.card = ∑ _C ∈ G, w := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ C ∈ G, C.width := Finset.sum_le_sum fun C hCG => hG_min C hCG
      _ = ∑ u ∈ U, hitCnt u := hsum_dc
      _ ≤ ∑ _u ∈ U, hitCnt v := Finset.sum_le_sum fun u hu => hv_max u hu
      _ = U.card * hitCnt v := by rw [Finset.sum_const, smul_eq_mul]
  have hdisj : Disjoint (G.filter fun C => !C.killedBy s₁) (G.filter fun C => C.killedBy s₁) := by
    rw [Finset.disjoint_left]; intro C h1 h2; rw [Finset.mem_filter] at h1 h2; simp [h2.2] at h1
  have hunion : (G.filter fun C => !C.killedBy s₁) ∪ (G.filter fun C => C.killedBy s₁) = G := by
    ext C; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (⟨hCG, _⟩ | ⟨hCG, _⟩) <;> exact hCG
    · intro hCG; by_cases hk : C.killedBy s₁ = true; exact Or.inr ⟨hCG, hk⟩
      exact Or.inl ⟨hCG, by simp [Bool.eq_false_of_not_eq_true hk]⟩
  have hpart : (G.filter fun C => !C.killedBy s₁).card + (G.filter fun C => C.killedBy s₁).card = G.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hrestr_le : (restrictDNF s₁ G).card ≤ (G.filter fun C => !C.killedBy s₁).card := by
    unfold restrictDNF; exact Finset.card_image_le
  have hmul_kill : w * G.card ≤ (mult * U.card) * (G.filter fun C => C.killedBy s₁).card :=
    hpig.trans ((Nat.mul_le_mul_left _ hkill).trans_eq (by ring))
  have hcard_mul : (mult * U.card) * (restrictDNF s₁ G).card + w * G.card ≤ (mult * U.card) * G.card := by
    have hle_sum : (restrictDNF s₁ G).card + (G.filter fun C => C.killedBy s₁).card ≤ G.card := by omega
    calc (mult * U.card) * (restrictDNF s₁ G).card + w * G.card
        ≤ (mult * U.card) * ((restrictDNF s₁ G).card + (G.filter fun C => C.killedBy s₁).card) := by
            rw [Nat.mul_add]; exact Nat.add_le_add_left hmul_kill _
      _ ≤ (mult * U.card) * G.card := Nat.mul_le_mul_left _ hle_sum
  have hU_card_pos : 0 < U.card := Finset.card_pos.mpr hU_ne
  have hden_pos : (0 : ℝ) < (mult : ℝ) * (U.card : ℝ) := by positivity
  have hcard_r : ((mult : ℝ) * (U.card : ℝ)) * ((restrictDNF s₁ G).card : ℝ) + (w : ℝ) * (G.card : ℝ) ≤
      ((mult : ℝ) * (U.card : ℝ)) * (G.card : ℝ) := by exact_mod_cast hcard_mul
  have hdiv : ((restrictDNF s₁ G).card : ℝ) ≤
      (((mult : ℝ) * (U.card : ℝ)) * (G.card : ℝ) - (w : ℝ) * (G.card : ℝ)) /
        ((mult : ℝ) * (U.card : ℝ)) := by rw [le_div_iff₀ hden_pos]; linarith only [hcard_r]
  exact hdiv.trans_eq (by field_simp [hden_pos.ne'])

/-- Uniform bound `q * (ln q)^2 ≤ 4` for all `0 < q ≤ 1`, obtained from `u/2 ≤ exp(u/2)` with
`u = -ln q ≥ 0`. -/
theorem q_log_q_sq_le_four {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    q * (Real.log q) ^ 2 ≤ 4 := by
  let u : ℝ := -Real.log q
  have hu0 : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos hq0.le hq1)
  have hexp_half : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hsq : (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := by nlinarith [Real.exp_pos (u / 2)]
  have hexp_u : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_inv : Real.exp u = q⁻¹ := by simp only [u, Real.exp_neg, Real.exp_log hq0]
  rw [hexp_u, hexp_inv] at hsq
  have hmul : q * ((u / 2) ^ 2) ≤ q * q⁻¹ := mul_le_mul_of_nonneg_left hsq hq0.le
  rw [mul_inv_cancel₀ hq0.ne'] at hmul
  have hsq_u : (Real.log q) ^ 2 = u ^ 2 := by dsimp [u]; ring
  rw [hsq_u]; linarith

/-- Upper bound `cor14Width n q ≤ ln n / (-ln q)` whenever `0 < q ≤ 1/2` and `2 ≤ ln n`. -/
theorem cor14Width_le_log_div {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq_half : q ≤ 1 / 2)
    (hlogn : 2 ≤ Real.log (n : ℝ)) :
    (cor14Width n q : ℝ) ≤ Real.log (n : ℝ) / (-Real.log q) := by
  have hq1 : q ≤ 1 := by linarith
  have hqln_pos : 0 < -Real.log q := by have := Real.log_neg hq0 (by linarith); linarith
  have hn_pos := nat_pos_of_two_le_log hlogn
  have hpow5_pos : 0 < (Real.log (n : ℝ)) ^ 5 := pow_pos (by linarith) 5
  have h4_le : (4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 5 := by
    have h32 : (32 : ℝ) ≤ (Real.log (n : ℝ)) ^ 5 := by
      calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.log (n : ℝ)) ^ 5 := by gcongr
    linarith
  have hq_sq4 := q_log_q_sq_le_four hq0 hq1
  have harg_le : q * (n : ℝ) * (Real.log q) ^ 2 / (Real.log (n : ℝ)) ^ 5 ≤ (n : ℝ) := by
    rw [div_le_iff₀ hpow5_pos]
    calc q * (n : ℝ) * (Real.log q) ^ 2 = (q * (Real.log q) ^ 2) * (n : ℝ) := by ring
      _ ≤ 4 * (n : ℝ) := mul_le_mul_of_nonneg_right hq_sq4 hn_pos.le
      _ ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 5 := by nlinarith
  have harg_pos : 0 < q * (n : ℝ) * (Real.log q) ^ 2 / (Real.log (n : ℝ)) ^ 5 := by
    have hsq_pos : 0 < (Real.log q) ^ 2 := sq_pos_of_ne_zero (by linarith)
    positivity
  have hlogb_le : Real.logb (1 / q) (q * (n : ℝ) * (Real.log q) ^ 2 / (Real.log (n : ℝ)) ^ 5) ≤
      Real.log (n : ℝ) / (-Real.log q) := by
    rw [Real.logb, one_div, Real.log_inv]
    exact div_le_div_of_nonneg_right (Real.log_le_log harg_pos harg_le) hqln_pos.le
  unfold cor14Width
  by_cases hnonneg : 0 ≤ Real.logb (1 / q) (q * (n : ℝ) * (Real.log q) ^ 2 / (Real.log (n : ℝ)) ^ 5)
  · exact (Nat.floor_le hnonneg).trans hlogb_le
  · rw [Nat.floor_of_nonpos (le_of_not_ge hnonneg)]; simp only [Nat.cast_zero]; positivity

/-- Lower bound on `q ^ (cor14Width n q)` from `Nat.floor_le` (`[Cook20-E2]`). -/
theorem cor14Width_pow_ge {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq_half : q ≤ 1 / 2)
    (hlogn : 2 ≤ Real.log (n : ℝ)) (hw1 : 1 ≤ cor14Width n q) :
    (Real.log (n : ℝ)) ^ 5 / (q * (n : ℝ) * (Real.log q) ^ 2) ≤ q ^ cor14Width n q := by
  let arg : ℝ := q * (n : ℝ) * (Real.log q) ^ 2 / (Real.log (n : ℝ)) ^ 5
  have hqln_pos : 0 < -Real.log q := by have := Real.log_neg hq0 (by linarith); linarith
  have hn_pos := nat_pos_of_two_le_log hlogn
  have harg_pos : 0 < arg := by
    have hsq_pos : 0 < (Real.log q) ^ 2 := sq_pos_of_ne_zero (by linarith)
    dsimp [arg]; positivity
  have hlogb_nonneg : 0 ≤ Real.logb (1 / q) arg := by
    by_contra hneg
    have hfl0 : cor14Width n q = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
    omega
  have hw_le : (cor14Width n q : ℝ) ≤ Real.log arg / (-Real.log q) := by
    simpa [cor14Width, Real.logb, one_div, Real.log_inv, arg] using Nat.floor_le hlogb_nonneg
  have hmul : (cor14Width n q : ℝ) * (-Real.log q) ≤ Real.log arg := (le_div_iff₀ hqln_pos).mp hw_le
  have hexp_le := Real.exp_le_exp.mpr (by linarith : -Real.log arg ≤ (cor14Width n q : ℝ) * Real.log q)
  rw [Real.exp_neg, Real.exp_log harg_pos] at hexp_le
  have hpow : q ^ cor14Width n q = Real.exp ((cor14Width n q : ℝ) * Real.log q) := by
    rw [← Real.rpow_natCast q (cor14Width n q), Real.rpow_def_of_pos hq0]; congr 1; ring
  have hinv_arg : arg⁻¹ = (Real.log (n : ℝ)) ^ 5 / (q * (n : ℝ) * (Real.log q) ^ 2) := by
    dsimp [arg]; rw [inv_div]
  rw [← hpow, hinv_arg] at hexp_le
  exact hexp_le

/-- **Repaired `Corollary 14` (General DNF Small-Clause Elimination, `[Cook20-E2]`):**
With `w = cor14Width n q ≥ 1` and `m ≥ q n / (2 ln n)`, if `Pr[F(D_q) = 0] ≥ exp(-(ln n)^2 / 2)`,
there exists a restriction `ρ` of size `≤ m` eliminating EVERY clause of width `≤ w` from
`F ↾ ρ` without decreasing `Pr[(F ↾ ρ)(D_q) = 0]`. -/
theorem cor14_elim_small_clauses {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq_half : q ≤ 1 / 2)
    (F : NormDNF n) {m : ℕ} (hlogn : 2 ≤ Real.log (n : ℝ)) (hw1 : 1 ≤ cor14Width n q)
    (hm_lb : q * (n : ℝ) / (2 * Real.log (n : ℝ)) ≤ (m : ℝ))
    (hprob : Real.exp (-((Real.log (n : ℝ)) ^ 2) / 2) ≤ dEpsProb n q (fun x => !(evalDNF F x))) :
    ∃ ρ : Restriction n,
      (restrSize ρ : ℝ) ≤ (m : ℝ) ∧
      (∀ C ∈ restrictDNF ρ F, cor14Width n q < C.width) ∧
      dEpsProb n q (fun x => !(evalDNF F x)) ≤
        dEpsProb n q (fun x => !(evalDNF (restrictDNF ρ F) x)) := by
  let w := cor14Width n q
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hqln_pos : 0 < -Real.log q := by have := Real.log_neg hq0 (by linarith); linarith
  have hqw := cor14Width_pow_ge hq0 hq_half hlogn hw1
  have hw_ub := cor14Width_le_log_div hq0 hq_half hlogn
  have hw_pos_r : (0 : ℝ) < w := by exact_mod_cast hw1
  have hn_pos := nat_pos_of_two_le_log hlogn
  have hw2_ub : (w : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 / (Real.log q) ^ 2 := by
    calc (w : ℝ) ^ 2 ≤ (Real.log (n : ℝ) / (-Real.log q)) ^ 2 :=
          sq_le_sq' (by linarith [hw_pos_r]) hw_ub
      _ = (Real.log (n : ℝ)) ^ 2 / (Real.log q) ^ 2 := by ring
  have hw2_pos : 0 < (w : ℝ) ^ 2 := sq_pos_of_pos hw_pos_r
  have hcoeff_pos : 0 < q ^ w / (w : ℝ) ^ 2 := by positivity
  let E : ℝ := (Real.log (n : ℝ)) ^ 2 / 2
  have hE0 : 0 ≤ E := by positivity
  have hprobE : Real.exp (-E) ≤ dEpsProb n q (fun x => !(evalDNF F x)) := by
    simpa [E, neg_div] using hprob
  obtain ⟨ρ, hρE, hwide, hmono⟩ := greedy_elim_all_small_by_vars hq0 hq_half w hw1
    (F.biUnion Clause.vars).card F E hE0 le_rfl hprobE
  have hln_ne : Real.log q ≠ 0 := by linarith
  have hprod_lb : E ≤ (q ^ w / (w : ℝ) ^ 2) * (m : ℝ) := by
    have h1 : (Real.log (n : ℝ)) ^ 5 / (q * (n : ℝ) * (Real.log q) ^ 2) *
        (q * (n : ℝ) / (2 * Real.log (n : ℝ))) ≤ q ^ w * (m : ℝ) :=
      mul_le_mul hqw hm_lb (by positivity) (pow_nonneg hq0.le _)
    have h2 : (Real.log (n : ℝ)) ^ 5 / (q * (n : ℝ) * (Real.log q) ^ 2) *
        (q * (n : ℝ) / (2 * Real.log (n : ℝ))) =
        ((Real.log (n : ℝ)) ^ 2 / 2) * ((Real.log (n : ℝ)) ^ 2 / (Real.log q) ^ 2) := by
      field_simp [hq0.ne', hn_pos.ne', hlog_pos.ne', hln_ne]
    rw [h2] at h1
    have h3 : ((Real.log (n : ℝ)) ^ 2 / 2) * (w : ℝ) ^ 2 ≤
        ((Real.log (n : ℝ)) ^ 2 / 2) * ((Real.log (n : ℝ)) ^ 2 / (Real.log q) ^ 2) :=
      mul_le_mul_of_nonneg_left hw2_ub (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hw2_pos]
    exact h3.trans h1
  have hmul : (q ^ w / (w : ℝ) ^ 2) * (restrSize ρ : ℝ) ≤ (q ^ w / (w : ℝ) ^ 2) * (m : ℝ) :=
    hρE.trans hprod_lb
  exact ⟨ρ, (mul_le_mul_iff_of_pos_left hcoeff_pos).mp hmul, hwide, hmono⟩

/-- Monotone zero-only variant of `Corollary 14` (`[Cook20-E2]`, `[Cook20-E3]`). -/
theorem cor14_monotone_elim_small_clauses {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq_half : q ≤ 1 / 2)
    {F : NormDNF n} (hF_mono : IsMonotoneDNF F) {m : ℕ} (hlogn : 2 ≤ Real.log (n : ℝ))
    (hw1 : 1 ≤ cor14Width n q) (hm_lb : q * (n : ℝ) / (2 * Real.log (n : ℝ)) ≤ (m : ℝ))
    (hprob : Real.exp (-((Real.log (n : ℝ)) ^ 2) / 2) ≤ dEpsProb n q (fun x => !(evalDNF F x))) :
    ∃ ρ : Restriction n,
      IsZeroOnlyRestr ρ ∧
      (restrSize ρ : ℝ) ≤ (m : ℝ) ∧
      (∀ C ∈ restrictDNF ρ F, cor14Width n q < C.width) ∧
      dEpsProb n q (fun x => !(evalDNF F x)) ≤
        dEpsProb n q (fun x => !(evalDNF (restrictDNF ρ F) x)) := by
  obtain ⟨ρ, hsz, hwide, hmono⟩ := cor14_elim_small_clauses hq0 hq_half F hlogn hw1 hm_lb hprob
  let τ := clampZeroRestr ρ
  obtain ⟨hτ_zero, hτ_sz⟩ := clampZeroRestr_spec ρ
  have hwide_τ : ∀ C' ∈ restrictDNF τ F, cor14Width n q < C'.width := by
    intro C' hC'
    simp only [restrictDNF, Finset.mem_image, Finset.mem_filter, Bool.not_eq_true'] at hC'
    rcases hC' with ⟨C, ⟨hCF, hkτ⟩, rfl⟩
    have hnot_ρ : C.killedBy ρ = false := by
      by_contra hk
      rcases (Clause.killedBy_eq_true_iff C ρ).mp (Bool.eq_true_of_not_eq_false hk) with
        ⟨i, b, c, hCi, hρi, hbc⟩
      have hb_true : b = true := by
        cases b with
        | false => exact absurd hCi (hF_mono C hCF i)
        | true => rfl
      have hc_false : c = false := by cases c <;> simp_all
      have hkτ_true : C.killedBy τ = true :=
        (Clause.killedBy_eq_true_iff C τ).mpr
          ⟨i, true, false, hb_true ▸ hCi, by simp [τ, clampZeroRestr, hρi, hc_false], by decide⟩
      simp [hkτ_true] at hkτ
    have hmem_ρ : C.restrict ρ ∈ restrictDNF ρ F := by
      simp only [restrictDNF, Finset.mem_image, Finset.mem_filter, Bool.not_eq_true']
      exact ⟨C, ⟨hCF, hnot_ρ⟩, rfl⟩
    have hlt_ρ := hwide (C.restrict ρ) hmem_ρ
    have hle_width := Clause.width_restrict_le ρ C
    rw [Clause.restrict_eq_self_of_monotone_zeroOnly (hF_mono C hCF) hτ_zero hkτ]
    omega
  have hprob_τ : dEpsProb n q (fun x => !(evalDNF (restrictDNF ρ F) x)) ≤
      dEpsProb n q (fun x => !(evalDNF (restrictDNF τ F) x)) := by
    apply dEpsProb_mono hq0.le (by linarith)
    intro x hx
    rw [evalDNF_restrictDNF] at hx ⊢
    by_contra hnot
    have htrue : evalDNF F (fillRestr τ x) = true := by
      cases hval : evalDNF F (fillRestr τ x) <;> simp_all
    have htrue_ρ := evalDNF_monotone hF_mono (fillRestr_clampZero_le ρ x) htrue
    simp [htrue_ρ] at hx
  exact ⟨τ, hτ_zero, by rw [hτ_sz]; exact hsz, hwide_τ, hmono.trans hprob_τ⟩

/-- Single greedy step for monotone DNFs over a nonempty free-variable pool `U`: setting one
`v ∈ U` to `false` shrinks `F` to at most `(1 - w / |U|) |F|`. -/
theorem monotone_cover_step {n w : ℕ} {U : Finset (Fin n)} {F : NormDNF n}
    (hF_mono : IsMonotoneDNF F) (hU_ne : U.Nonempty)
    (hmin : ∀ C ∈ F, w ≤ C.width) (hU : ∀ C ∈ F, C.vars ⊆ U) :
    ∃ v ∈ U,
      ((restrictDNF (setVar emptyRestr v false) F).card : ℝ) ≤
        (F.card : ℝ) * (1 - (w : ℝ) / (U.card : ℝ)) := by
  let hitCnt : Fin n → ℕ := fun u => (F.filter fun C => u ∈ C.vars).card
  obtain ⟨v, hvU, hv_max⟩ := Finset.exists_max_image U hitCnt hU_ne
  let ρ : Restriction n := setVar emptyRestr v false
  have hkill : hitCnt v ≤ 1 * (F.filter fun C => C.killedBy ρ).card := by
    rw [one_mul]
    refine Finset.card_le_card fun C hC => ?_
    rw [Finset.mem_filter] at hC ⊢
    refine ⟨hC.1, (Clause.killedBy_eq_true_iff C ρ).mpr ?_⟩
    obtain ⟨b, hCb⟩ := Option.isSome_iff_exists.mp (by simpa [Clause.vars] using hC.2 : (C v).isSome)
    have hb_true : b = true := by
      cases b with
      | false => exact absurd hCb (hF_mono C hC.1 v)
      | true => rfl
    exact ⟨v, true, false, hb_true ▸ hCb, by simp [ρ, setVar], by decide⟩
  have hshr := double_count_step_shrink (mult := 1) ρ (by decide) hU_ne hmin hU hv_max hkill
  refine ⟨v, hvU, ?_⟩
  simpa [ρ] using hshr

/-- Inductive product shrinking bound for monotone DNFs over a pool `U` (`Lemma 15` core). -/
theorem lemma15_exp_sum {n w : ℕ} :
    ∀ (k : ℕ) (U : Finset (Fin n)) (F : NormDNF n),
      IsMonotoneDNF F → (∀ C ∈ F, w ≤ C.width) → (∀ C ∈ F, C.vars ⊆ U) →
      k ≤ U.card → w + k ≤ U.card + 1 →
      ∃ ρ : Restriction n,
        IsZeroOnlyRestr ρ ∧
        fixedVars ρ ⊆ U ∧
        restrSize ρ ≤ k ∧
        ((restrictDNF ρ F).card : ℝ) ≤
          (F.card : ℝ) * ∏ i ∈ Finset.range k, (1 - (w : ℝ) / ((U.card : ℝ) - (i : ℝ)))
  | 0, _, _, _, _, _, _, _ =>
      ⟨emptyRestr, fun _ => by simp [emptyRestr], by simp [fixedVars_empty],
        by simp [restrSize_empty], by simp⟩
  | k + 1, U, F, hF_mono, hmin, hU, hk, hwk => by
      have hU_pos_nat : 1 ≤ U.card := by omega
      have hU_ne : U.Nonempty := Finset.card_pos.mp hU_pos_nat
      obtain ⟨v, hvU, hstep⟩ := monotone_cover_step hF_mono hU_ne hmin hU
      let ρ₀ : Restriction n := setVar emptyRestr v false
      have hρ₀_zero : IsZeroOnlyRestr ρ₀ := by
        intro i hi
        by_cases hiv : i = v
        · simp [ρ₀, setVar, hiv] at hi
        · simp [ρ₀, setVar, hiv, emptyRestr] at hi
      let F' := restrictDNF ρ₀ F
      have hF'_mono : IsMonotoneDNF F' := isMonotoneDNF_restrictDNF ρ₀ hF_mono
      have hF'_min : ∀ C ∈ F', w ≤ C.width := monotone_zeroOnly_preserves_min_width hF_mono hρ₀_zero hmin
      have hF'_U : ∀ C' ∈ F', C'.vars ⊆ U.erase v := by
        intro C' hC'
        simp only [F', restrictDNF, Finset.mem_image, Finset.mem_filter] at hC'
        rcases hC' with ⟨C, ⟨hCF, _⟩, rfl⟩
        intro i hi
        have hi_vars : i ∈ C.vars := by
          simp only [Clause.vars, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          unfold Clause.restrict at hi
          by_cases hs : (ρ₀ i).isSome <;> simp_all
        have hi_free : i ∈ freeVars ρ₀ := Clause.restrict_vars_subset_freeVars ρ₀ C hi
        have hiv : i ≠ v := fun heq => by subst heq; simp [freeVars, ρ₀, setVar] at hi_free
        exact Finset.mem_erase.mpr ⟨hiv, hU C hCF hi_vars⟩
      have hU_erase_card : (U.erase v).card = U.card - 1 := Finset.card_erase_of_mem hvU
      have hk' : k ≤ (U.erase v).card := by omega
      have hwk' : w + k ≤ (U.erase v).card + 1 := by omega
      obtain ⟨ρ', hρ'_zero, hρ'_fix, hρ'_sz, hρ'_card⟩ :=
        lemma15_exp_sum k (U.erase v) F' hF'_mono hF'_min hF'_U hk' hwk'
      let ρ := composeRestr ρ₀ ρ'
      have hρ_zero : IsZeroOnlyRestr ρ := isZeroOnlyRestr_compose hρ₀_zero hρ'_zero
      have hρ_fix : fixedVars ρ ⊆ U := by
        intro i hi
        simp only [ρ, fixedVars, composeRestr, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h0 : ρ₀ i with
        | some _ =>
            by_cases hiv : i = v
            · exact hiv ▸ hvU
            · simp [ρ₀, setVar, hiv, emptyRestr] at h0
        | none =>
            simp only [h0] at hi
            exact Finset.erase_subset v U
              (hρ'_fix (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      have hρ_sz : restrSize ρ ≤ k + 1 := by
        have h1 : restrSize ρ ≤ restrSize ρ₀ + restrSize ρ' := restrSize_composeRestr_le ρ₀ ρ'
        have h0_sz : restrSize ρ₀ = 1 := by
          unfold restrSize; rw [fixedVars_setVar, fixedVars_empty]; simp
        omega
      have hprod_nonneg :
          0 ≤ ∏ i ∈ Finset.range k, (1 - (w : ℝ) / (((U.erase v).card : ℝ) - (i : ℝ))) := by
        refine Finset.prod_nonneg fun i hi => ?_
        have hi_lt : i < k := Finset.mem_range.mp hi
        have hden_pos : (0 : ℝ) < ((U.erase v).card : ℝ) - (i : ℝ) := by
          have : (i : ℝ) < ((U.erase v).card : ℝ) := by exact_mod_cast (lt_of_lt_of_le hi_lt hk')
          linarith
        have hw_le_den : (w : ℝ) ≤ ((U.erase v).card : ℝ) - (i : ℝ) := by
          have : (w : ℝ) + (i : ℝ) ≤ ((U.erase v).card : ℝ) := by exact_mod_cast (by omega : w + i ≤ (U.erase v).card)
          linarith
        rw [sub_nonneg, div_le_one hden_pos]; exact hw_le_den
      have hprod_eq :
          (1 - (w : ℝ) / (U.card : ℝ)) *
            ∏ i ∈ Finset.range k, (1 - (w : ℝ) / (((U.erase v).card : ℝ) - (i : ℝ))) =
          ∏ i ∈ Finset.range (k + 1), (1 - (w : ℝ) / ((U.card : ℝ) - (i : ℝ))) := by
        rw [Finset.prod_range_succ', mul_comm]
        simp only [Nat.cast_zero, sub_zero]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have hcast1 : ((U.erase v).card : ℝ) = (U.card : ℝ) - 1 := by
          rw [hU_erase_card, Nat.cast_sub hU_pos_nat]; simp
        rw [hcast1]; congr 2; push_cast; ring
      have hcard_eq : restrictDNF ρ F = restrictDNF ρ' F' := by simp only [ρ, F', restrictDNF_composeRestr]
      refine ⟨ρ, hρ_zero, hρ_fix, hρ_sz, ?_⟩
      rw [hcard_eq]
      calc ((restrictDNF ρ' F').card : ℝ)
          ≤ (F'.card : ℝ) *
              ∏ i ∈ Finset.range k, (1 - (w : ℝ) / (((U.erase v).card : ℝ) - (i : ℝ))) := hρ'_card
        _ ≤ ((F.card : ℝ) * (1 - (w : ℝ) / (U.card : ℝ))) *
              ∏ i ∈ Finset.range k, (1 - (w : ℝ) / (((U.erase v).card : ℝ) - (i : ℝ))) :=
            mul_le_mul_of_nonneg_right hstep hprod_nonneg
        _ = (F.card : ℝ) *
              ∏ i ∈ Finset.range (k + 1), (1 - (w : ℝ) / ((U.card : ℝ) - (i : ℝ))) := by
            rw [← hprod_eq]; ring

/-- Telescoping integral/harmonic lower bound:
`ln (N + 1) - ln (N + 1 - k) ≤ ∑_{i < k} 1 / (N - i)` for all `k ≤ N`. -/
theorem neg_log_one_sub_le_inv_sum (N : ℕ) :
    ∀ k ≤ N,
      Real.log ((N : ℝ) + 1) - Real.log (((N + 1 - k : ℕ) : ℝ)) ≤
        ∑ i ∈ Finset.range k, (1 / ((N : ℝ) - (i : ℝ))) := by
  intro k hk
  have htel :
      (∑ i ∈ Finset.range k,
        (Real.log ((N + 1 - i : ℕ) : ℝ) - Real.log ((N - i : ℕ) : ℝ))) =
      Real.log ((N : ℝ) + 1) - Real.log ((N + 1 - k : ℕ) : ℝ) := by
    induction k with
    | zero => simp
    | succ m hm =>
        have hmN : m ≤ N := Nat.le_of_succ_le hk
        have hm_sub : N - m = N + 1 - (m + 1) := by omega
        rw [Finset.sum_range_succ, hm hmN, ← hm_sub]; ring
  rw [← htel]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi_lt : i < k := Finset.mem_range.mp hi
  have hiN : 1 ≤ N - i := by omega
  have hden_pos : (0 : ℝ) < ((N - i : ℕ) : ℝ) := Nat.cast_pos.mpr hiN
  have hden_eq : ((N - i : ℕ) : ℝ) = (N : ℝ) - (i : ℝ) := by rw [Nat.cast_sub (by omega)]
  have hnum_eq : ((N + 1 - i : ℕ) : ℝ) = ((N - i : ℕ) : ℝ) + 1 := by
    have : N + 1 - i = (N - i) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  have hnum_pos : (0 : ℝ) < ((N - i : ℕ) : ℝ) + 1 := by positivity
  rw [hnum_eq, ← Real.log_div hnum_pos.ne' hden_pos.ne']
  have hlog_le := Real.log_le_sub_one_of_pos (by positivity : 0 < (((N - i : ℕ) : ℝ) + 1) / ((N - i : ℕ) : ℝ))
  have hid : (((N - i : ℕ) : ℝ) + 1) / ((N - i : ℕ) : ℝ) - 1 = 1 / ((N : ℝ) - (i : ℝ)) := by
    rw [← hden_eq]; field_simp [hden_pos.ne']; ring
  linarith

-- Auxiliary zero-only empty restriction of cardinality `b ≤ n` killing every monotone clause of width `≥ w > n - b`.
private theorem monotone_zero_subset_kill {n w b : ℕ} {F : NormDNF n} (hF_mono : IsMonotoneDNF F)
    (hmin : ∀ C ∈ F, w ≤ C.width) (hbn : b ≤ n) (hnwb : n + 1 < w + b) :
    ∃ ρ : Restriction n, IsZeroOnlyRestr ρ ∧ restrSize ρ ≤ b ∧ restrictDNF ρ F = ∅ := by
  obtain ⟨S, _, hS_card⟩ :=
    Finset.exists_subset_card_eq (by simpa using hbn : b ≤ (Finset.univ : Finset (Fin n)).card)
  let ρ : Restriction n := fun i => if i ∈ S then some false else none
  have hρ_zero : IsZeroOnlyRestr ρ := fun i hi => by by_cases hiS : i ∈ S <;> simp [ρ, hiS] at hi
  have hρ_fix : fixedVars ρ = S := by
    ext i; simp only [fixedVars, Finset.mem_filter, Finset.mem_univ, true_and, ρ]
    by_cases hiS : i ∈ S <;> simp [hiS]
  have hF_empty : restrictDNF ρ F = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨C', hC'⟩
    simp only [restrictDNF, Finset.mem_image, Finset.mem_filter, Bool.not_eq_true'] at hC'
    rcases hC' with ⟨C, ⟨hCF, hk⟩, _⟩
    have hsub_free : C.vars ⊆ Finset.univ \ S := by
      intro i hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiS => ?_⟩
      obtain ⟨bit, hCib⟩ := Option.isSome_iff_exists.mp (by simpa [Clause.vars] using hi : (C i).isSome)
      have hbit : bit = true := by
        cases bit with
        | false => exact absurd hCib (hF_mono C hCF i)
        | true => rfl
      have hk_true : C.killedBy ρ = true :=
        (Clause.killedBy_eq_true_iff C ρ).mpr ⟨i, true, false, hbit ▸ hCib, by simp [ρ, hiS], by decide⟩
      simp [hk_true] at hk
    have hcard_le := Finset.card_le_card hsub_free
    have hcard_sdiff : (Finset.univ \ S).card = n - b := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card]
    have hCw := hmin C hCF; rw [Clause.width] at hCw; omega
  exact ⟨ρ, hρ_zero, by rw [restrSize, hρ_fix, hS_card], hF_empty⟩

-- Shared product nonnegativity helper (`0 ≤ 1 - w / (mult * (N - i))`).
private theorem prod_sub_div_nonneg {k w mult : ℕ} {N : ℝ}
    (hk : (k : ℝ) ≤ N) (hw : (w : ℝ) ≤ (mult : ℝ) * (N + 1 - (k : ℝ))) (hm : 0 < mult) :
    ∀ i < k, 0 ≤ 1 - (w : ℝ) / ((mult : ℝ) * (N - (i : ℝ))) := by
  intro i hi
  have hik : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
  have hni : 0 < N - (i : ℝ) := by linarith only [hk, hik]
  have hden : 0 < (mult : ℝ) * (N - (i : ℝ)) := by positivity
  have hm0 : (0 : ℝ) ≤ mult := Nat.cast_nonneg mult
  have hnum : (w : ℝ) ≤ (mult : ℝ) * (N - (i : ℝ)) := by nlinarith only [hw, hik, hm0]
  rw [sub_nonneg, div_le_one hden]; exact hnum

-- Shared harmonic-product to `exp((w / mult) * ln(1 - k / (N + 1)))` bound for `Lemma 15` and `Lemma 19`.
private theorem prod_sub_div_le_exp_log {N k w mult : ℕ} (hm : 0 < mult) (hkn : k ≤ N)
    (hw : (w : ℝ) ≤ (mult : ℝ) * ((N : ℝ) + 1 - (k : ℝ))) :
    (∏ i ∈ Finset.range k, (1 - (w : ℝ) / ((mult : ℝ) * ((N : ℝ) - (i : ℝ))))) ≤
      Real.exp (((w : ℝ) / (mult : ℝ)) * Real.log (1 - (k : ℝ) / ((N : ℝ) + 1))) := by
  have hfac0 := prod_sub_div_nonneg (show (k : ℝ) ≤ N by exact_mod_cast hkn) hw hm
  have hfac_le : ∀ i < k,
      1 - (w : ℝ) / ((mult : ℝ) * ((N : ℝ) - (i : ℝ))) ≤
        Real.exp (-((w : ℝ) / (mult : ℝ) / ((N : ℝ) - (i : ℝ)))) := fun i _ => by
    have hexp := Real.add_one_le_exp (-((w : ℝ) / (mult : ℝ) / ((N : ℝ) - (i : ℝ))))
    have heq : (w : ℝ) / ((mult : ℝ) * ((N : ℝ) - (i : ℝ))) =
        (w : ℝ) / (mult : ℝ) / ((N : ℝ) - (i : ℝ)) :=
      (div_div (w : ℝ) (mult : ℝ) ((N : ℝ) - (i : ℝ))).symm
    linarith only [hexp, heq]
  have hn1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsub_pos : (0 : ℝ) < ((N + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_arg : 1 - (k : ℝ) / ((N : ℝ) + 1) = ((N + 1 - k : ℕ) : ℝ) / ((N : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega : k ≤ N + 1)]; field_simp [hn1.ne']; push_cast; ring
  have hlog_sub : Real.log (1 - (k : ℝ) / ((N : ℝ) + 1)) =
      Real.log ((N + 1 - k : ℕ) : ℝ) - Real.log ((N : ℝ) + 1) := by
    rw [hlog_arg, Real.log_div hsub_pos.ne' hn1.ne']
  have hinv_sum := neg_log_one_sub_le_inv_sum N k hkn
  calc (∏ i ∈ Finset.range k, (1 - (w : ℝ) / ((mult : ℝ) * ((N : ℝ) - (i : ℝ)))))
      ≤ ∏ i ∈ Finset.range k, Real.exp (-((w : ℝ) / (mult : ℝ) / ((N : ℝ) - (i : ℝ)))) :=
        prod_range_le_prod_range hfac0 hfac_le
    _ = Real.exp (∑ i ∈ Finset.range k, -((w : ℝ) / (mult : ℝ) / ((N : ℝ) - (i : ℝ)))) := by rw [Real.exp_sum]
    _ = Real.exp (-((w : ℝ) / (mult : ℝ)) * ∑ i ∈ Finset.range k, (1 / ((N : ℝ) - (i : ℝ)))) := by
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ Real.exp (((w : ℝ) / (mult : ℝ)) * Real.log (1 - (k : ℝ) / ((N : ℝ) + 1))) := by
        apply Real.exp_le_exp.mpr; rw [hlog_sub]
        have hwm : 0 ≤ (w : ℝ) / (mult : ℝ) := by positivity
        nlinarith only [hinv_sum, hwm]

/-- **`Lemma 15` (Monotone DNF Covering Bound):**
If `F` is a monotone DNF over `Fin n` with every clause of width `≥ w`, then for every
`b ≤ n`, there exists a zero-only restriction `ρ` with `restrSize ρ ≤ b` and
`|F ↾ ρ| ≤ |F| exp(w ln(1 - b / (n + 1)))`. -/
theorem lemma15_monotone_cover {n w b : ℕ} {F : NormDNF n} (hF_mono : IsMonotoneDNF F)
    (hmin : ∀ C ∈ F, w ≤ C.width) (hbn : b ≤ n) :
    ∃ ρ : Restriction n,
      IsZeroOnlyRestr ρ ∧
      restrSize ρ ≤ b ∧
      ((restrictDNF ρ F).card : ℝ) ≤
        (F.card : ℝ) * Real.exp ((w : ℝ) * Real.log (1 - (b : ℝ) / ((n : ℝ) + 1))) := by
  by_cases hwb : w + b ≤ n + 1
  · obtain ⟨ρ, hρ_zero, _, hρ_sz, hprod⟩ :=
      lemma15_exp_sum b Finset.univ F hF_mono hmin (fun _ _ => Finset.subset_univ _)
        (by simpa using hbn) (by simpa using hwb)
    simp only [Finset.card_univ, Fintype.card_fin] at hprod
    have hwb_r : (w : ℝ) ≤ (1 : ℕ) * ((n : ℝ) + 1 - (b : ℝ)) := by
      have hsub : (n + 1 - b : ℕ) = n + 1 - b := rfl
      have : (w : ℝ) + (b : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hwb
      norm_num; linarith
    have hprod_exp := prod_sub_div_le_exp_log (N := n) (k := b) (w := w) (mult := 1)
      (by decide) hbn hwb_r
    simp only [Nat.cast_one, one_mul, div_one] at hprod_exp
    exact ⟨ρ, hρ_zero, hρ_sz, hprod.trans (mul_le_mul_of_nonneg_left hprod_exp (Nat.cast_nonneg _))⟩
  · obtain ⟨ρ, hρ_zero, hρ_sz, hF_empty⟩ :=
      monotone_zero_subset_kill hF_mono hmin hbn (lt_of_not_ge hwb)
    refine ⟨ρ, hρ_zero, hρ_sz, ?_⟩
    rw [hF_empty, Finset.card_empty, Nat.cast_zero]; positivity

/-- **`Corollary 16` (Exponential Monotone Cover):**
For any monotone DNF `F` with every clause of width `≥ w` and `b ≤ n`, there exists a zero-only
restriction `ρ` with `restrSize ρ ≤ b` and `|F ↾ ρ| ≤ |F| exp(-w b / n)`. -/
theorem cor16_monotone_cover_exp {n w b : ℕ} {F : NormDNF n} (hF_mono : IsMonotoneDNF F)
    (hmin : ∀ C ∈ F, w ≤ C.width) (hn_pos : 0 < n) (hbn : b ≤ n) :
    ∃ ρ : Restriction n,
      IsZeroOnlyRestr ρ ∧
      restrSize ρ ≤ b ∧
      ((restrictDNF ρ F).card : ℝ) ≤
        (F.card : ℝ) * Real.exp (-(w : ℝ) * (b : ℝ) / (n : ℝ)) := by
  by_cases hwb : w + b ≤ n + 1
  · obtain ⟨ρ, hρ_zero, _, hρ_sz, hprod⟩ :=
      lemma15_exp_sum b Finset.univ F hF_mono hmin (fun _ _ => Finset.subset_univ _)
        (by simpa using hbn) (by simpa using hwb)
    simp only [Finset.card_univ, Fintype.card_fin] at hprod
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hwb_r : (w : ℝ) ≤ (1 : ℕ) * ((n : ℝ) + 1 - (b : ℝ)) := by
      have : (w : ℝ) + (b : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hwb
      norm_num; linarith
    have hfactor_nonneg : ∀ i < b, 0 ≤ 1 - (w : ℝ) / ((n : ℝ) - (i : ℝ)) := fun i hi => by
      simpa using prod_sub_div_nonneg (show (b : ℝ) ≤ n by exact_mod_cast hbn) hwb_r (by decide) i hi
    have hfactor_le : ∀ i < b, 1 - (w : ℝ) / ((n : ℝ) - (i : ℝ)) ≤ Real.exp (-(w : ℝ) / (n : ℝ)) := fun i hi => by
      have hden_pos : (0 : ℝ) < (n : ℝ) - (i : ℝ) := by
        have : (i : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hi hbn)
        linarith
      have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (w : ℝ)) hden_pos
        (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ))] : (n : ℝ) - (i : ℝ) ≤ (n : ℝ))
      have hexp := Real.add_one_le_exp (-(w : ℝ) / (n : ℝ))
      have hneg : -(w : ℝ) / (n : ℝ) = -((w : ℝ) / (n : ℝ)) := neg_div _ _
      linarith
    have hprod_le : (∏ i ∈ Finset.range b, (1 - (w : ℝ) / ((n : ℝ) - (i : ℝ)))) ≤
        Real.exp (-(w : ℝ) * (b : ℝ) / (n : ℝ)) :=
      (prod_range_le_prod_range hfactor_nonneg hfactor_le).trans_eq (by
        rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]; congr 1; ring)
    exact ⟨ρ, hρ_zero, hρ_sz, hprod.trans (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _))⟩
  · obtain ⟨ρ, hρ_zero, hρ_sz, hF_empty⟩ :=
      monotone_zero_subset_kill hF_mono hmin hbn (lt_of_not_ge hwb)
    refine ⟨ρ, hρ_zero, hρ_sz, ?_⟩
    rw [hF_empty, Finset.card_empty, Nat.cast_zero]; positivity

/-- **`[Cook20-E6]` Algebraic Witness:**
If `w ≥ 4 p ln M + 1`, `M ≥ 1`, `p ≥ 1`, and `b ≥ n / (2 p)`, then
`w * b / (2 * n) ≥ ln M + 1 / (4 * p) > ln M`, avoiding the tight `w = 2 p ln M` defect
where `|F| exp(-ln |F|) = 1` fails strict `< 1`. -/
theorem e6_cor17_algebraic_threshold_eq {n M p w b : ℝ} (hn : 0 < n) (hp : 1 ≤ p)
    (hM : 0 ≤ Real.log M) (hw : 4 * p * Real.log M + 1 ≤ w) (hb : n / (2 * p) ≤ b) :
    Real.log M < w * b / (2 * n) := by
  have hp0 : 0 < p := by linarith
  have hnp0 : 0 ≤ n / (2 * p) := div_nonneg hn.le (by linarith)
  have h0_prod : 0 ≤ 4 * p * Real.log M := by positivity
  have hmul : (4 * p * Real.log M + 1) * (n / (2 * p)) ≤ w * b := mul_le_mul hw hb hnp0 (by linarith)
  have hval : (4 * p * Real.log M + 1) * (n / (2 * p)) / (2 * n) = Real.log M + 1 / (4 * p) := by
    field_simp [hn.ne', hp0.ne']; ring
  have h14 : 0 < 1 / (4 * p) := by positivity
  have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * n)
  linarith

/-- Single halving step for non-monotone DNFs over a nonempty pool `U`: if every clause in `F`
has width `> w`, there exist `v ∈ U` and `bit : Bool` killing at least half the incident
clauses, shrinking `|F ↾ (v ↦ bit)| ≤ (1 - w / (2 |U|)) |F|`. -/
theorem nonmonotone_width_step {n w : ℕ} {U : Finset (Fin n)} {F : NormDNF n}
    (hU_ne : U.Nonempty) (hmin : ∀ C ∈ F, w < C.width) (hU : ∀ C ∈ F, C.vars ⊆ U) :
    ∃ v ∈ U, ∃ bit : Bool,
      ((restrictDNF (setVar emptyRestr v bit) F).card : ℝ) ≤
        (F.card : ℝ) * (1 - (w : ℝ) / (2 * (U.card : ℝ))) := by
  let hitCnt : Fin n → ℕ := fun u => (F.filter fun C => u ∈ C.vars).card
  obtain ⟨v, hvU, hv_max⟩ := Finset.exists_max_image U hitCnt hU_ne
  let posF := F.filter fun C => C v = some true
  let negF := F.filter fun C => C v = some false
  have hdisj_pn : Disjoint posF negF := by
    rw [Finset.disjoint_left]; intro C h1 h2; rw [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; simp at h2
  have hunion_pn : posF ∪ negF = F.filter (fun C => v ∈ C.vars) := by
    ext C; simp only [Finset.mem_union, Finset.mem_filter, posF, negF]
    constructor
    · rintro (⟨hCF, hT⟩ | ⟨hCF, hF⟩)
      · exact ⟨hCF, by simp [Clause.vars, hT]⟩
      · exact ⟨hCF, by simp [Clause.vars, hF]⟩
    · rintro ⟨hCF, hv⟩
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (by simpa [Clause.vars] using hv : (C v).isSome)
      cases b <;> [exact Or.inr ⟨hCF, hb⟩; exact Or.inl ⟨hCF, hb⟩]
  have hsplit_pn : posF.card + negF.card = hitCnt v := by
    rw [← Finset.card_union_of_disjoint hdisj_pn, hunion_pn]
  have hhalf : ∃ bit : Bool,
      hitCnt v ≤ 2 * (F.filter fun C => C.killedBy (setVar emptyRestr v bit)).card := by
    by_cases hcmp : posF.card ≤ negF.card
    · refine ⟨true, ?_⟩
      have hle := Finset.card_le_card (by
        intro C hC; rw [Finset.mem_filter] at hC ⊢
        exact ⟨hC.1, (Clause.killedBy_eq_true_iff C _).mpr
          ⟨v, false, true, hC.2, by simp [setVar], by decide⟩⟩ :
        negF ⊆ F.filter fun C => C.killedBy (setVar emptyRestr v true))
      dsimp [posF, negF] at hcmp hsplit_pn hle; omega
    · refine ⟨false, ?_⟩
      have hle := Finset.card_le_card (by
        intro C hC; rw [Finset.mem_filter] at hC ⊢
        exact ⟨hC.1, (Clause.killedBy_eq_true_iff C _).mpr
          ⟨v, true, false, hC.2, by simp [setVar], by decide⟩⟩ :
        posF ⊆ F.filter fun C => C.killedBy (setVar emptyRestr v false))
      dsimp [posF, negF] at hcmp hsplit_pn hle; omega
  rcases hhalf with ⟨bit, hkill⟩
  have hshr := double_count_step_shrink (mult := 2) (setVar emptyRestr v bit) (by decide) hU_ne
    (fun C hC => (hmin C hC).le) hU hv_max hkill
  refine ⟨v, hvU, bit, ?_⟩
  simpa using hshr

/-- Inductive `b`-step pool shrinkage for the heavy sub-DNF `(F ↾ ρ).filter (w < width)` of a
general non-monotone DNF (`Corollary 17` core, `[Cook20-E6]`). -/
theorem cor17_greedy_pool_step {n w : ℕ} (hn_pos : 0 < n) :
    ∀ (k : ℕ) (ρ₀ : Restriction n) (F : NormDNF n),
      k ≤ (freeVars ρ₀).card →
      ∃ σ : Restriction n,
        fixedVars σ ⊆ freeVars ρ₀ ∧
        restrSize σ ≤ k ∧
        ((((restrictDNF (composeRestr ρ₀ σ) F).filter fun C => decide (w < C.width)).card : ℝ)) ≤
          ((((restrictDNF ρ₀ F).filter fun C => decide (w < C.width)).card : ℝ)) *
            Real.exp (-(w : ℝ) * (k : ℝ) / (2 * (n : ℝ)))
  | 0, ρ₀, F, _ => by
      have hcomp : composeRestr ρ₀ emptyRestr = ρ₀ := by
        funext i; cases h : ρ₀ i <;> simp [composeRestr, emptyRestr, h]
      exact ⟨emptyRestr, by simp [fixedVars_empty], by simp [restrSize_empty], by simp [hcomp]⟩
  | k + 1, ρ₀, F, hk => by
      let U := freeVars ρ₀
      let G := (restrictDNF ρ₀ F).filter fun C => decide (w < C.width)
      have hU_card : 1 ≤ U.card := by dsimp [U]; omega
      have hU_ne : U.Nonempty := Finset.card_pos.mp hU_card
      have hmin : ∀ C ∈ G, w < C.width := fun C hC => by
        simp only [G, Finset.mem_filter, decide_eq_true_eq] at hC; exact hC.2
      have hU : ∀ C ∈ G, C.vars ⊆ U := by
        intro C hC; rw [Finset.mem_filter] at hC
        simp only [restrictDNF, Finset.mem_image, Finset.mem_filter] at hC
        rcases hC.1 with ⟨C₀, _, rfl⟩; exact Clause.restrict_vars_subset_freeVars ρ₀ C₀
      obtain ⟨v, hvU, bit, hstep⟩ := nonmonotone_width_step hU_ne hmin hU
      let s₁ : Restriction n := setVar emptyRestr v bit
      let ρ₁ : Restriction n := composeRestr ρ₀ s₁
      have hρ₀_v : ρ₀ v = none := by
        simp only [U, freeVars, Finset.mem_filter, Finset.mem_univ, true_and] at hvU
        cases h : ρ₀ v <;> simp_all
      have hfree_eq : freeVars ρ₁ = U.erase v := by
        ext i; simp only [U, freeVars, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          ρ₁, composeRestr, s₁, setVar, emptyRestr]
        by_cases hiv : i = v
        · subst hiv; simp [hρ₀_v]
        · cases h : ρ₀ i <;> simp [hiv]
      have hfree_card_eq : (freeVars ρ₁).card = U.card - 1 := by
        rw [hfree_eq, Finset.card_erase_of_mem hvU]
      have hk_U : k + 1 ≤ U.card := hk
      have hk' : k ≤ (freeVars ρ₁).card := by omega
      obtain ⟨σ', hσ'_fix, hσ'_sz, hσ'_card⟩ := cor17_greedy_pool_step (w := w) hn_pos k ρ₁ F hk'
      let σ := composeRestr s₁ σ'
      have hcompose_assoc : composeRestr ρ₀ σ = composeRestr ρ₁ σ' := by
        funext i; cases h0 : ρ₀ i <;> cases h1 : s₁ i <;> simp [ρ₁, σ, composeRestr, h0, h1]
      have hσ_fix : fixedVars σ ⊆ U := by
        intro i hi; simp only [σ, fixedVars, composeRestr, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases hiv : i = v
        · exact hiv ▸ hvU
        · have hs1 : s₁ i = none := by simp [s₁, setVar, hiv, emptyRestr]
          simp only [hs1] at hi
          exact Finset.erase_subset v U (hfree_eq ▸ hσ'_fix (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      have hσ_sz : restrSize σ ≤ k + 1 := by
        have h1 : restrSize σ ≤ restrSize s₁ + restrSize σ' := restrSize_composeRestr_le s₁ σ'
        have hs1_sz : restrSize s₁ = 1 := by unfold restrSize; rw [fixedVars_setVar, fixedVars_empty]; simp
        omega
      have hG_next_sub : ((restrictDNF ρ₁ F).filter fun C => decide (w < C.width)) ⊆ restrictDNF s₁ G := by
        intro C'' hC''; rw [Finset.mem_filter, decide_eq_true_eq] at hC''
        rcases hC'' with ⟨hC''_mem, hC''_w⟩
        have hcomp : restrictDNF ρ₁ F = restrictDNF s₁ (restrictDNF ρ₀ F) := by
          simpa [ρ₁] using (restrictDNF_composeRestr ρ₀ s₁ F).symm
        rw [hcomp] at hC''_mem
        rcases Finset.mem_image.mp hC''_mem with ⟨C', hC'f, hC'eq⟩
        rcases Finset.mem_filter.mp hC'f with ⟨hC'mem, hk'f⟩
        have hC'w : w < C'.width := by
          rw [← hC'eq] at hC''_w; exact lt_of_lt_of_le hC''_w (Clause.width_restrict_le s₁ C')
        exact Finset.mem_image.mpr
          ⟨C', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hC'mem, decide_eq_true hC'w⟩, hk'f⟩, hC'eq⟩
      have hG_next_le :
          (((restrictDNF ρ₁ F).filter fun C => decide (w < C.width)).card : ℝ) ≤
            ((restrictDNF s₁ G).card : ℝ) := by exact_mod_cast Finset.card_le_card hG_next_sub
      have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hU_le_n : (U.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin n)
      have hU_pos : (0 : ℝ) < U.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hU_ne)
      have hstep_exp : 1 - (w : ℝ) / (2 * (U.card : ℝ)) ≤ Real.exp (-(w : ℝ) / (2 * (n : ℝ))) := by
        have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (w : ℝ)) (by positivity)
          (by linarith : 2 * (U.card : ℝ) ≤ 2 * (n : ℝ))
        have h2 := Real.add_one_le_exp (-(w : ℝ) / (2 * (n : ℝ)))
        have hneg : -(w : ℝ) / (2 * (n : ℝ)) = -((w : ℝ) / (2 * (n : ℝ))) := neg_div _ _
        linarith
      have hstep_r : ((restrictDNF s₁ G).card : ℝ) ≤ (G.card : ℝ) * Real.exp (-(w : ℝ) / (2 * (n : ℝ))) :=
        hstep.trans (mul_le_mul_of_nonneg_left hstep_exp (Nat.cast_nonneg _))
      have hfinal_card :
          ((((restrictDNF (composeRestr ρ₀ σ) F).filter fun C => decide (w < C.width)).card : ℝ)) ≤
            (G.card : ℝ) * Real.exp (-(w : ℝ) * ((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) := by
        rw [hcompose_assoc]
        calc ((((restrictDNF (composeRestr ρ₁ σ') F).filter fun C => decide (w < C.width)).card : ℝ))
            ≤ ((((restrictDNF ρ₁ F).filter fun C => decide (w < C.width)).card : ℝ)) *
                Real.exp (-(w : ℝ) * (k : ℝ) / (2 * (n : ℝ))) := hσ'_card
          _ ≤ ((G.card : ℝ) * Real.exp (-(w : ℝ) / (2 * (n : ℝ)))) *
                Real.exp (-(w : ℝ) * (k : ℝ) / (2 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right (hG_next_le.trans hstep_r) (Real.exp_pos _).le
          _ = (G.card : ℝ) * Real.exp (-(w : ℝ) * ((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      exact ⟨σ, hσ_fix, hσ_sz, hfinal_card⟩

/-- **Repaired `Corollary 17` (`[Cook20-E6]` Non-Monotone Large-Clause Elimination):**
For any normalized DNF `F` and `p ≥ 1` with `p ≤ n`, fixing at most `n / p` variables reduces
all surviving clause widths to at most `w = ⌈4 p ln |F|⌉ + 1`. -/
theorem cor17_nonmonotone_width_reduction {n : ℕ} {p : ℝ} (hn_pos : 0 < n) (hp1 : 1 ≤ p)
    (hpn : p ≤ (n : ℝ)) (F : NormDNF n) :
    let b : ℕ := Nat.floor ((n : ℝ) / p)
    let w : ℕ := Nat.ceil (4 * p * Real.log (F.card : ℝ)) + 1
    ∃ ρ : Restriction n,
      restrSize ρ ≤ b ∧
      (b : ℝ) ≤ (n : ℝ) / p ∧
      ∀ C ∈ restrictDNF ρ F, C.width ≤ w := by
  intro b w
  by_cases hF0 : F = ∅
  · subst hF0
    have hdiv0 : 0 ≤ (n : ℝ) / p := div_nonneg (Nat.cast_nonneg n) (by linarith)
    exact ⟨emptyRestr, by simp [restrSize_empty], Nat.floor_le hdiv0, fun C hC => by simp [restrictDNF] at hC⟩
  · have hF_pos_nat : 1 ≤ F.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hF0)
    have hF_r : (1 : ℝ) ≤ F.card := by exact_mod_cast hF_pos_nat
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hp0 : 0 < p := by linarith
    have hnp_ge1 : 1 ≤ (n : ℝ) / p := (one_le_div hp0).mpr hpn
    have hb_le : (b : ℝ) ≤ (n : ℝ) / p := Nat.floor_le (by positivity)
    have hb_nat : b ≤ n := by
      have : (n : ℝ) / p ≤ (n : ℝ) := div_le_self hn_r.le hp1
      exact_mod_cast hb_le.trans this
    have hfree_card : (freeVars (emptyRestr : Restriction n)).card = n := by simp [freeVars, emptyRestr]
    obtain ⟨ρ, _, hρ_sz, hcard⟩ := cor17_greedy_pool_step (w := w) hn_pos b emptyRestr F
      (by simpa [hfree_card] using hb_nat)
    have hcomp_eq : composeRestr (emptyRestr : Restriction n) ρ = ρ := by
      funext i; simp [composeRestr, emptyRestr]
    rw [hcomp_eq] at hcard
    have hw_ge : 4 * p * Real.log (F.card : ℝ) + 1 ≤ (w : ℝ) := by
      have hceil := Nat.le_ceil (4 * p * Real.log (F.card : ℝ))
      dsimp [w]; push_cast; linarith
    have hb_half : (n : ℝ) / (2 * p) ≤ (b : ℝ) := by
      by_cases h2 : 2 ≤ (n : ℝ) / p
      · have hgt' : (n : ℝ) / p - 1 < (b : ℝ) := by linarith [Nat.lt_floor_add_one ((n : ℝ) / p)]
        have : (n : ℝ) / (2 * p) = ((n : ℝ) / p) / 2 := by ring
        linarith
      · have hlt : (n : ℝ) / p < 2 := lt_of_not_ge h2
        have hb1r : (1 : ℝ) ≤ b := by exact_mod_cast Nat.floor_pos.mpr hnp_ge1
        have : (n : ℝ) / (2 * p) = ((n : ℝ) / p) / 2 := by ring
        linarith
    have hlog_lt := e6_cor17_algebraic_threshold_eq hn_r hp1 (Real.log_nonneg hF_r) hw_ge hb_half
    have hinit_le : ((((restrictDNF (emptyRestr : Restriction n) F).filter
        fun C => decide (w < C.width)).card : ℝ)) ≤ (F.card : ℝ) := by
      rw [restrictDNF_empty]; exact_mod_cast Finset.card_filter_le F _
    have hlt1 : ((((restrictDNF ρ F).filter fun C => decide (w < C.width)).card : ℝ)) < 1 := by
      have hexp_lt : Real.exp (-(w : ℝ) * (b : ℝ) / (2 * (n : ℝ))) < (F.card : ℝ)⁻¹ := by
        have hneg : -(w : ℝ) * (b : ℝ) / (2 * (n : ℝ)) < -Real.log (F.card : ℝ) := by
          have : -(w : ℝ) * (b : ℝ) / (2 * (n : ℝ)) = -((w : ℝ) * (b : ℝ) / (2 * (n : ℝ))) := by ring
          linarith
        calc Real.exp (-(w : ℝ) * (b : ℝ) / (2 * (n : ℝ)))
            < Real.exp (-Real.log (F.card : ℝ)) := Real.exp_lt_exp.mpr hneg
          _ = (F.card : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      calc ((((restrictDNF ρ F).filter fun C => decide (w < C.width)).card : ℝ))
          ≤ ((((restrictDNF (emptyRestr : Restriction n) F).filter
              fun C => decide (w < C.width)).card : ℝ)) *
              Real.exp (-(w : ℝ) * (b : ℝ) / (2 * (n : ℝ))) := hcard
        _ ≤ (F.card : ℝ) * Real.exp (-(w : ℝ) * (b : ℝ) / (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hinit_le (Real.exp_pos _).le
        _ < (F.card : ℝ) * (F.card : ℝ)⁻¹ := mul_lt_mul_of_pos_left hexp_lt (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hcard_zero : ((restrictDNF ρ F).filter fun C => decide (w < C.width)).card = 0 := by
      have : ((restrictDNF ρ F).filter fun C => decide (w < C.width)).card < 1 := by exact_mod_cast hlt1
      omega
    refine ⟨ρ, hρ_sz, hb_le, fun C hCF => ?_⟩
    by_contra hgt
    have hmem : C ∈ (restrictDNF ρ F).filter fun C => decide (w < C.width) :=
      Finset.mem_filter.mpr ⟨hCF, decide_eq_true (lt_of_not_ge hgt)⟩
    rw [Finset.card_eq_zero.mp hcard_zero] at hmem
    exact Finset.notMem_empty _ hmem

/-- For any zero-only restriction `ρ` and monotone DNF `F` solving `MajOne n q_maj` that is not
identically `1`, `q_maj * n < restrSize ρ + |F ↾ ρ|`. -/
theorem monotone_majOne_card_gt {n : ℕ} {q_maj : ℝ} {F : NormDNF n} {ρ : Restriction n}
    (hF_mono : IsMonotoneDNF F) (hρ_zero : IsZeroOnlyRestr ρ)
    (hmaj : ∀ x : BoolVec n, MajOne n q_maj x → evalDNF F x = true)
    (hnon1 : ∃ y : BoolVec n, evalDNF F y = false) :
    q_maj * (n : ℝ) < (restrSize ρ : ℝ) + ((restrictDNF ρ F).card : ℝ) := by
  let F' := restrictDNF ρ F
  have hF'_mono : IsMonotoneDNF F' := isMonotoneDNF_restrictDNF ρ hF_mono
  have hwidth1 : ∀ C' ∈ F', 1 ≤ C'.width := by
    intro C' hC'
    by_contra h0
    have hw0 : C'.width = 0 := by omega
    have hCall : ∀ z : BoolVec n, C'.eval z = true := fun z => by
      rw [Clause.eval_eq_true_iff]; intro i b hCi
      have hi : i ∈ C'.vars := by simp [Clause.vars, hCi]
      rw [Finset.card_eq_zero.mp hw0] at hi; exact absurd hi (Finset.notMem_empty _)
    simp only [F', restrictDNF, Finset.mem_image, Finset.mem_filter] at hC'
    rcases hC' with ⟨C, ⟨hCF, hk⟩, rfl⟩
    have hk' : C.killedBy ρ = false := by cases h : C.killedBy ρ <;> simp_all
    have hself := Clause.restrict_eq_self_of_monotone_zeroOnly (hF_mono C hCF) hρ_zero hk'
    rcases hnon1 with ⟨y, hy⟩
    have hCy := (evalDNF_eq_false_iff F y).mp hy C hCF
    have hC'y := hCall y
    rw [hself] at hC'y; simp [hCy] at hC'y
  let witnessVar : ∀ C' : Clause n, C' ∈ F' → Fin n := fun C' hC' =>
    Classical.choose ((Finset.card_pos.mp (hwidth1 C' hC')) : C'.vars.Nonempty)
  have hwitness_spec : ∀ C' (hC' : C' ∈ F'), C' (witnessVar C' hC') = some true := by
    intro C' hC'; dsimp only [witnessVar]
    have hmem := Classical.choose_spec (Finset.card_pos.mp (hwidth1 C' hC') : C'.vars.Nonempty)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (by simpa [Clause.vars] using hmem :
      (C' (Classical.choose ((Finset.card_pos.mp (hwidth1 C' hC')) : C'.vars.Nonempty))).isSome)
    cases b with
    | false => exact absurd hb (hF'_mono C' hC' _)
    | true => exact hb
  let S : Finset (Fin n) := F'.attach.image fun ⟨C', hC'⟩ => witnessVar C' hC'
  have hS_le : S.card ≤ F'.card := (Finset.card_image_le).trans_eq Finset.card_attach
  let x : BoolVec n := fun i => if i ∈ S ∨ ρ i = some false then false else true
  have hfill : fillRestr ρ x = x := by
    funext i; unfold fillRestr
    cases hρi : ρ i with
    | none => rfl
    | some c =>
        cases c with
        | true => exact absurd hρi (hρ_zero i)
        | false => simp [x, hρi]
  have hFx_false : evalDNF F x = false := by
    rw [← hfill, ← evalDNF_restrictDNF, evalDNF_eq_false_iff]
    intro C' hC'; rw [Clause.eval_eq_false_iff]
    have hvS : witnessVar C' hC' ∈ S := Finset.mem_image.mpr ⟨⟨C', hC'⟩, Finset.mem_attach _ _, rfl⟩
    exact ⟨witnessVar C' hC', true, hwitness_spec C' hC', by simp [x, hvS]⟩
  have hzeros_le : n - hamWeight x ≤ restrSize ρ + F'.card := by
    have heq_zeros : n - hamWeight x = (Finset.univ.filter fun i : Fin n => x i = false).card := by
      rw [← hamWeight_not]; unfold hamWeight; refine congrArg Finset.card ?_; ext i; simp
    rw [heq_zeros]
    have hsub : (Finset.univ.filter fun i : Fin n => x i = false) ⊆ fixedVars ρ ∪ S := by
      intro i hi; rw [Finset.mem_filter] at hi
      by_cases hiS : i ∈ S
      · exact Finset.mem_union_right _ hiS
      · by_cases hρi : ρ i = some false
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hρi]⟩)
        · exfalso; have hxtrue : x i = true := by simp [x, hiS, hρi]
          have hf := hi.2; rw [hxtrue] at hf; cases hf
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hS_le _))
  by_contra hnot
  have hzeros_r : ((n - hamWeight x : ℕ) : ℝ) ≤ q_maj * (n : ℝ) :=
    (by exact_mod_cast hzeros_le : ((n - hamWeight x : ℕ) : ℝ) ≤ (restrSize ρ : ℝ) + (F'.card : ℝ)).trans
      (le_of_not_gt hnot)
  have htrue := hmaj x ((majOne_iff_zeros_le x).mpr hzeros_r)
  rw [hFx_false] at htrue; cases htrue

-- Shared `cor14Width` lower bound from `Nat.lt_floor_add_one` and `-ln q ≥ 1/2`.
private theorem cor14Width_lb {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq_lt_half : q < 1 / 2) :
    Real.log (q * (n : ℝ) * (Real.log q) ^ 2 / (Real.log (n : ℝ)) ^ 5) / (-Real.log q) - 1 <
      (cor14Width n q : ℝ) ∧ (1 / 2 : ℝ) ≤ -Real.log q := by
  let arg : ℝ := q * (n : ℝ) * (Real.log q) ^ 2 / (Real.log (n : ℝ)) ^ 5
  have hlt := Nat.lt_floor_add_one (Real.logb (1 / q) arg)
  have hb_eq : Real.logb (1 / q) arg = Real.log arg / (-Real.log q) := by
    rw [Real.logb, one_div, Real.log_inv]
  change Real.logb (1 / q) arg < (cor14Width n q : ℝ) + 1 at hlt
  rw [hb_eq] at hlt
  have hle := Real.log_le_log hq0 hq_lt_half.le
  rw [one_div, Real.log_inv] at hle
  exact ⟨by dsimp [arg] at hlt; linarith, by linarith [half_le_log_two]⟩

-- Shared exponent simplification for both `Lemma 18` (`s = 1, S = 1 - q`) and `Lemma 19` (`s = 1/2, S = 1 - q^2`).
private theorem cor14_exp_exponent_bound {n_r q cardF S s c_rem K_rem B : ℝ} {w : ℕ}
    (hn_pos : 0 < n_r) (hq0 : 0 < q) (hq_lt_half : q < 1 / 2) (hlogn : 6 ≤ Real.log n_r)
    (hS_half : 1 / 2 ≤ S) (hS_lt1 : S < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs_ge_lnq : Real.log q ≤ s * Real.log S)
    (hw_lb : Real.log (q * n_r * (Real.log q) ^ 2 / (Real.log n_r) ^ 5) / (-Real.log q) - 1 < (w : ℝ))
    (hlog_B_le : Real.log B ≤ Real.log S + c_rem / Real.log n_r)
    (hw_term2 : (w : ℝ) * s * (c_rem / Real.log n_r) ≤ K_rem)
    (hcov : q * n_r / Real.log n_r < cardF * Real.exp (((w : ℝ) * s) * Real.log B)) :
    q * n_r ^ (1 + s * Real.log S / Real.log q) /
      (Real.exp (6 + K_rem) * (Real.log n_r) ^ 6) ≤ cardF := by
  have hlog_pos : 0 < Real.log n_r := by linarith
  have hqln_pos : 0 < -Real.log q := by have := Real.log_neg hq0 (by linarith); linarith
  have hln_ne : Real.log q ≠ 0 := by linarith
  have hsq_pos : 0 < (Real.log q) ^ 2 := sq_pos_of_ne_zero hln_ne
  have hqln_ge_half : (1 / 2 : ℝ) ≤ -Real.log q := by
    have hle := Real.log_le_log hq0 hq_lt_half.le
    rw [one_div, Real.log_inv] at hle; linarith [half_le_log_two]
  have hS_pos : 0 < S := by linarith
  have hlogS_neg : Real.log S < 0 := Real.log_neg hS_pos hS_lt1
  let γ : ℝ := s * Real.log S / Real.log q
  have hγ0 : 0 ≤ γ := by
    dsimp [γ]; rw [show s * Real.log S / Real.log q = s * (-Real.log S) / (-Real.log q) by ring]
    have hms0 : 0 ≤ -Real.log S := by linarith
    positivity
  have hγ_le1 : γ ≤ 1 := by dsimp [γ]; rw [div_le_one_of_neg (by linarith)]; exact hs_ge_lnq
  have h2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hm_sS : -s * Real.log S ≤ 1 := by
    have hle := Real.log_le_log (by norm_num) hS_half; rw [one_div, Real.log_inv] at hle
    have h1 : -Real.log S ≤ 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hs1 (by linarith : 0 ≤ -Real.log S)]
  have hneg_ln_qlnq : -Real.log (q * (Real.log q) ^ 2) / (-Real.log q) ≤ 5 := by
    rw [Real.log_mul hq0.ne' hsq_pos.ne', show (Real.log q) ^ 2 = (-Real.log q) ^ 2 by ring,
      Real.log_pow, Nat.cast_ofNat]
    have hlog_ge : -1 ≤ Real.log (-Real.log q) := by
      have h1 := Real.log_le_log (by norm_num) hqln_ge_half; rw [one_div, Real.log_inv] at h1; linarith
    calc -(Real.log q + 2 * Real.log (-Real.log q)) / (-Real.log q)
        ≤ (-Real.log q + 2) / (-Real.log q) := div_le_div_of_nonneg_right (by linarith) hqln_pos.le
      _ = 1 + 2 / (-Real.log q) := by field_simp [hqln_pos.ne']; ring
      _ ≤ 5 := by linarith [show 2 / (-Real.log q) ≤ 4 by rw [div_le_iff₀ hqln_pos]; linarith]
  have harg_num_pos : 0 < q * n_r * (Real.log q) ^ 2 := by positivity
  have harg_den_pos : 0 < (Real.log n_r) ^ 5 := by positivity
  have hlog_arg_exp : Real.log (q * n_r * (Real.log q) ^ 2 / (Real.log n_r) ^ 5) =
      Real.log n_r + Real.log (q * (Real.log q) ^ 2) - 5 * Real.log (Real.log n_r) := by
    rw [Real.log_div harg_num_pos.ne' harg_den_pos.ne',
      show q * n_r * (Real.log q) ^ 2 = n_r * (q * (Real.log q) ^ 2) by ring,
      Real.log_mul hn_pos.ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
  have hw_term1_pre : ((w : ℝ) * s) * Real.log S ≤
      (Real.log (q * n_r * (Real.log q) ^ 2 / (Real.log n_r) ^ 5) / (-Real.log q) - 1) * (s * Real.log S) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonpos_right hw_lb.le (mul_nonpos_of_nonneg_of_nonpos hs0 hlogS_neg.le)
  have hterm1_id :
      (Real.log (q * n_r * (Real.log q) ^ 2 / (Real.log n_r) ^ 5) / (-Real.log q) - 1) * (s * Real.log S) =
        -γ * Real.log n_r + (-Real.log (q * (Real.log q) ^ 2) / (-Real.log q)) * (-s * Real.log S) +
          5 * γ * Real.log (Real.log n_r) + (-s * Real.log S) := by
    rw [hlog_arg_exp]; dsimp [γ]; field_simp [hqln_pos.ne', hln_ne]; ring
  have hln_log_pos : 0 ≤ Real.log (Real.log n_r) := Real.log_nonneg (by linarith)
  have hterm1_ub : ((w : ℝ) * s) * Real.log S ≤ -γ * Real.log n_r + 5 * Real.log (Real.log n_r) + 6 := by
    have hmid : (-Real.log (q * (Real.log q) ^ 2) / (-Real.log q)) * (-s * Real.log S) ≤ 5 := by
      have h1 := mul_le_mul_of_nonneg_right hneg_ln_qlnq (by linarith [mul_nonneg hs0 (neg_nonneg.mpr hlogS_neg.le)])
      nlinarith [hm_sS]
    linarith [hw_term1_pre, hterm1_id, hmid, mul_le_mul_of_nonneg_right (by linarith : 5 * γ ≤ 5) hln_log_pos, hm_sS]
  have hw_exp_ub : ((w : ℝ) * s) * Real.log B ≤ -γ * Real.log n_r + 5 * Real.log (Real.log n_r) + (6 + K_rem) := by
    have := mul_le_mul_of_nonneg_left hlog_B_le (mul_nonneg (Nat.cast_nonneg w) hs0); linarith [hterm1_ub, hw_term2]
  have hexp_ub : Real.exp (((w : ℝ) * s) * Real.log B) ≤ Real.exp (6 + K_rem) * (Real.log n_r) ^ 5 * n_r ^ (-γ) := by
    have hpow5 : Real.exp (5 * Real.log (Real.log n_r)) = (Real.log n_r) ^ 5 := by
      rw [← Real.rpow_natCast (Real.log n_r) 5, Real.rpow_def_of_pos hlog_pos]; congr 1; norm_num; ring
    have hn_pow : Real.exp (-γ * Real.log n_r) = n_r ^ (-γ) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (-γ) (Real.log n_r)]
    calc Real.exp (((w : ℝ) * s) * Real.log B)
        ≤ Real.exp (-γ * Real.log n_r + 5 * Real.log (Real.log n_r) + (6 + K_rem)) := Real.exp_le_exp.mpr hw_exp_ub
      _ = Real.exp (6 + K_rem) * Real.exp (5 * Real.log (Real.log n_r)) * Real.exp (-γ * Real.log n_r) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ = Real.exp (6 + K_rem) * (Real.log n_r) ^ 5 * n_r ^ (-γ) := by rw [hpow5, hn_pow]
  have hcard_nonneg : 0 ≤ cardF := by
    have hexp_pos : 0 < Real.exp (((w : ℝ) * s) * Real.log B) := Real.exp_pos _
    have hpos : 0 < q * n_r / Real.log n_r := by positivity
    by_contra hlt; nlinarith [mul_neg_of_neg_of_pos (lt_of_not_ge hlt) hexp_pos]
  have hcov_r : q * n_r / Real.log n_r ≤ cardF * (Real.exp (6 + K_rem) * (Real.log n_r) ^ 5 * n_r ^ (-γ)) :=
    hcov.le.trans (mul_le_mul_of_nonneg_left hexp_ub hcard_nonneg)
  have hpow_neg_pos : 0 < n_r ^ (-γ) := Real.rpow_pos_of_pos hn_pos (-γ)
  have hden_pos : 0 < Real.exp (6 + K_rem) * (Real.log n_r) ^ 5 * n_r ^ (-γ) := by positivity
  rw [← div_le_iff₀ hden_pos] at hcov_r
  have hlhs_eq : (q * n_r / Real.log n_r) / (Real.exp (6 + K_rem) * (Real.log n_r) ^ 5 * n_r ^ (-γ)) =
      q * n_r ^ (1 + γ) / (Real.exp (6 + K_rem) * (Real.log n_r) ^ 6) := by
    have hsplit : n_r ^ (1 + γ) = n_r / n_r ^ (-γ) := by
      rw [Real.rpow_add hn_pos, Real.rpow_one, Real.rpow_neg hn_pos.le, div_inv_eq_mul]
    rw [hsplit]; field_simp [hlog_pos.ne', hpow_neg_pos.ne', (Real.exp_pos (6 + K_rem)).ne']
  rw [hlhs_eq] at hcov_r; simpa [γ] using hcov_r

/-- Combinatorial core of `Lemma 18`: produces a parameter `b ≤ n` around `q n (1 - 2 / ln n)`
whose `Lemma 15` shrinking bound is strictly larger than `q n / ln n`. -/
theorem lemma18_card_setup {n : ℕ} {q q_maj α : ℝ} {F : NormDNF n}
    (hq0 : 0 < q) (hq_maj : q ≤ q_maj) (hq_half : q_maj < 1 / 2)
    (hF_mono : IsMonotoneDNF F)
    (hmaj : ∀ x : BoolVec n, MajOne n q_maj x → evalDNF F x = true)
    (hprob : (1 : ℝ) / (n : ℝ) ^ α ≤ dEpsProb n q (fun x => !(evalDNF F x)))
    (hlogn : 6 ≤ Real.log (n : ℝ))
    (hα : α * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / 2)
    (hw1 : 1 ≤ cor14Width n q)
    (hqn : 2 ≤ q * (n : ℝ) / Real.log (n : ℝ)) :
    ∃ b : ℕ,
      (b : ℝ) ≤ q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)) ∧
      q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)) - 1 < (b : ℝ) ∧
      b ≤ n ∧
      q * (n : ℝ) / Real.log (n : ℝ) <
        (F.card : ℝ) * Real.exp ((cor14Width n q : ℝ) * Real.log (1 - (b : ℝ) / ((n : ℝ) + 1))) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : 0 < n := Nat.cast_pos.mp (nat_pos_of_two_le_log (by linarith only [hlogn]))
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hq_half' : q ≤ 1 / 2 := by linarith
  have hprob_exp : Real.exp (-((Real.log (n : ℝ)) ^ 2) / 2) ≤ dEpsProb n q (fun x => !(evalDNF F x)) := by
    have hpow_le : (n : ℝ) ^ α ≤ Real.exp ((Real.log (n : ℝ)) ^ 2 / 2) := by
      rw [Real.rpow_def_of_pos hn_r]; exact Real.exp_le_exp.mpr (by linarith)
    have hinv_le : Real.exp (-((Real.log (n : ℝ)) ^ 2) / 2) ≤ (1 : ℝ) / (n : ℝ) ^ α := by
      rw [neg_div, Real.exp_neg, one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos hn_r α) hpow_le
    exact hinv_le.trans hprob
  let m₁ := Nat.floor (q * (n : ℝ) / Real.log (n : ℝ))
  have hm₁_ub : (m₁ : ℝ) ≤ q * (n : ℝ) / Real.log (n : ℝ) := Nat.floor_le (by positivity)
  have hm₁_lb : q * (n : ℝ) / (2 * Real.log (n : ℝ)) ≤ (m₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (q * (n : ℝ) / Real.log (n : ℝ))
    have hdiv2 : q * (n : ℝ) / (2 * Real.log (n : ℝ)) = (q * (n : ℝ) / Real.log (n : ℝ)) / 2 := by ring
    linarith
  obtain ⟨ρ₁, hρ₁_zero, hρ₁_sz, hρ₁_wide, _⟩ :=
    cor14_monotone_elim_small_clauses hq0 hq_half' hF_mono (by linarith) hw1 hm₁_lb hprob_exp
  let F₂ := restrictDNF ρ₁ F
  have h1sub_pos : 0 < 1 - 2 / Real.log (n : ℝ) := by rw [sub_pos, div_lt_one hlog_pos]; linarith
  let b := Nat.floor (q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)))
  have hb_ub : (b : ℝ) ≤ q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)) := Nat.floor_le (by positivity)
  have hb_lb : q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)) - 1 < (b : ℝ) := by
    linarith [Nat.lt_floor_add_one (q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)))]
  have hb_nat : b ≤ n := by
    have h1 := hb_ub.trans (mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity)) (by positivity))
    have hqn_le : q * (n : ℝ) * 1 ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h1.trans hqn_le
  obtain ⟨ρ₂, hρ₂_zero, hρ₂_sz, hcov⟩ := lemma15_monotone_cover
    (isMonotoneDNF_restrictDNF ρ₁ hF_mono) (fun C hC => (hρ₁_wide C hC).le) hb_nat
  let σ := composeRestr ρ₁ ρ₂
  have hnon1 : ∃ y : BoolVec n, evalDNF F y = false := by
    by_contra hall
    have htrue : ∀ y : BoolVec n, evalDNF F y = true := fun y => by
      cases hval : evalDNF F y; exact absurd ⟨y, hval⟩ hall; rfl
    have h0 : dEpsProb n q (fun x => !(evalDNF F x)) = 0 := by unfold dEpsProb; simp [htrue]
    rw [h0] at hprob; have hpos : (0 : ℝ) < (1 : ℝ) / (n : ℝ) ^ α := by positivity
    linarith
  have hm_card := monotone_majOne_card_gt hF_mono (isZeroOnlyRestr_compose hρ₁_zero hρ₂_zero) hmaj hnon1
  have hσ_sz : (restrSize σ : ℝ) ≤ q * (n : ℝ) * (1 - 1 / Real.log (n : ℝ)) := by
    have h1 : (restrSize σ : ℝ) ≤ (restrSize ρ₁ : ℝ) + (restrSize ρ₂ : ℝ) := by
      exact_mod_cast restrSize_composeRestr_le ρ₁ ρ₂
    have h2 : (restrSize ρ₂ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hρ₂_sz
    linarith [show q * (n : ℝ) / Real.log (n : ℝ) + q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)) =
      q * (n : ℝ) * (1 - 1 / Real.log (n : ℝ)) by ring]
  have hrem_lb : q * (n : ℝ) / Real.log (n : ℝ) < ((restrictDNF σ F).card : ℝ) := by
    have hqm := mul_le_mul_of_nonneg_right hq_maj hn_r.le
    linarith [show q * (n : ℝ) * (1 - 1 / Real.log (n : ℝ)) + q * (n : ℝ) / Real.log (n : ℝ) =
      q * (n : ℝ) by ring]
  have hF₂_le : (F₂.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast restrictDNF_card_le ρ₁ F
  have hcomp_eq : restrictDNF σ F = restrictDNF ρ₂ F₂ := by simp only [σ, F₂, restrictDNF_composeRestr]
  rw [hcomp_eq] at hrem_lb
  refine ⟨b, hb_ub, hb_lb, hb_nat, hrem_lb.trans_le (hcov.trans
    (mul_le_mul_of_nonneg_right hF₂_le (Real.exp_pos _).le))⟩

-- Shared `log(1 - k / (n + 1)) ≤ log S + K_out / ln n` bound for `Lemma 18` & `Lemma 19`.
private theorem log_one_sub_floor_gap {n k : ℕ} {p c S M_y K_out : ℝ}
    (hn_pos : 0 < (n : ℝ)) (hlogn : 6 ≤ Real.log (n : ℝ)) (hkn : k ≤ n)
    (hp0 : 0 ≤ p) (hc0 : 0 ≤ c) (hS_pos : 0 < S) (hS_eq : S = 1 - p) (hS_inv : M_y / S ≤ K_out)
    (hcp : c * p * (n : ℝ) ≤ (n : ℝ) + 1) (hMp : p + 1 ≤ M_y - 1)
    (hk_lb : p * (n : ℝ) * (1 - c / Real.log (n : ℝ)) - 1 < (k : ℝ)) :
    Real.log (1 - (k : ℝ) / ((n : ℝ) + 1)) ≤ Real.log S + K_out / Real.log (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlogn_le_n : Real.log (n : ℝ) + 1 ≤ (n : ℝ) := by
    simpa [Real.exp_log hn_pos] using Real.add_one_le_exp (Real.log (n : ℝ))
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let y : ℝ := (p + 1 + c * p * (n : ℝ) / Real.log (n : ℝ)) / ((n : ℝ) + 1)
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy_ub : y ≤ M_y / Real.log (n : ℝ) := by
    have hM1 : (M_y - 1) / ((n : ℝ) + 1) ≤ (M_y - 1) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_left (by linarith only [hp0, hMp]) hlog_pos (by linarith only [hlogn_le_n])
    calc y = (p + 1) / ((n : ℝ) + 1) + (c * p * (n : ℝ) / Real.log (n : ℝ)) / ((n : ℝ) + 1) := by
            dsimp [y]; ring
      _ ≤ (M_y - 1) / ((n : ℝ) + 1) + (((n : ℝ) + 1) / Real.log (n : ℝ)) / ((n : ℝ) + 1) :=
            add_le_add (div_le_div_of_nonneg_right hMp hn1_pos.le)
              (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hcp hlog_pos.le) hn1_pos.le)
      _ = (M_y - 1) / ((n : ℝ) + 1) + 1 / Real.log (n : ℝ) := by
            congr 1; field_simp [hn1_pos.ne', hlog_pos.ne']
      _ ≤ (M_y - 1) / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) := by linarith only [hM1]
      _ = M_y / Real.log (n : ℝ) := by ring
  have h1mk_le : 1 - (k : ℝ) / ((n : ℝ) + 1) ≤ S + y := by
    have hnum_lt : (n : ℝ) + 1 - (p * (n : ℝ) * (1 - c / Real.log (n : ℝ)) - 1) =
        S * ((n : ℝ) + 1) + (p + 1 + c * p * (n : ℝ) / Real.log (n : ℝ)) := by rw [hS_eq]; ring
    have hdiv : (p * (n : ℝ) * (1 - c / Real.log (n : ℝ)) - 1) / ((n : ℝ) + 1) ≤
        (k : ℝ) / ((n : ℝ) + 1) := div_le_div_of_nonneg_right hk_lb.le hn1_pos.le
    calc 1 - (k : ℝ) / ((n : ℝ) + 1)
        ≤ ((n : ℝ) + 1 - (p * (n : ℝ) * (1 - c / Real.log (n : ℝ)) - 1)) / ((n : ℝ) + 1) := by
            have hle1 : 1 - (k : ℝ) / ((n : ℝ) + 1) ≤
                1 - (p * (n : ℝ) * (1 - c / Real.log (n : ℝ)) - 1) / ((n : ℝ) + 1) := by linarith only [hdiv]
            rwa [show 1 - (p * (n : ℝ) * (1 - c / Real.log (n : ℝ)) - 1) / ((n : ℝ) + 1) =
              ((n : ℝ) + 1 - (p * (n : ℝ) * (1 - c / Real.log (n : ℝ)) - 1)) / ((n : ℝ) + 1) by
              field_simp [hn1_pos.ne']] at hle1
      _ = S + y := by rw [hnum_lt]; dsimp [y]; field_simp [hn1_pos.ne']
  have h1mk_pos : 0 < 1 - (k : ℝ) / ((n : ℝ) + 1) := by
    rw [sub_pos, div_lt_one hn1_pos]; have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    linarith only [hkn_r]
  have h1 := Real.log_le_log h1mk_pos h1mk_le
  have hlog_ratio := Real.log_le_sub_one_of_pos (by positivity : 0 < (S + y) / S)
  have hlog_sub : Real.log (S + y) - Real.log S = Real.log ((S + y) / S) :=
    (Real.log_div (by positivity) hS_pos.ne').symm
  have hterm : (S + y) / S - 1 = y / S := by field_simp [hS_pos.ne']; ring
  have hdiv_le : y / S ≤ K_out / Real.log (n : ℝ) :=
    (div_le_div_of_nonneg_right hy_ub hS_pos.le).trans_eq (by ring) |>.trans
      (div_le_div_of_nonneg_right hS_inv hlog_pos.le)
  rw [← hlog_sub, hterm] at hlog_ratio
  calc Real.log (1 - (k : ℝ) / ((n : ℝ) + 1))
      ≤ Real.log (S + y) := h1
    _ = Real.log S + (Real.log (S + y) - Real.log S) := by ring
    _ ≤ Real.log S + y / S := add_le_add le_rfl hlog_ratio
    _ ≤ Real.log S + K_out / Real.log (n : ℝ) := add_le_add le_rfl hdiv_le

/-- **`Lemma 18` (Monotone DNF Lower Bound, `[Cook20-E2]`, `[Cook20-E3]`):**
If a monotone DNF `F` satisfies `F(Maj_q_maj^1) = 1` and `Pr[F(D_q) = 0] ≥ 1 / n^α` with
`0 < q ≤ q_maj < 1/2`, then `|F| ≥ q n^{1 + ln(1 - q) / ln q} / (e^{16} (ln n)^6)`. -/
theorem lemma18_monotone_dnf_lb {n : ℕ} {q q_maj α : ℝ} {F : NormDNF n}
    (hq0 : 0 < q) (hq_maj : q ≤ q_maj) (hq_half : q_maj < 1 / 2)
    (hF_mono : IsMonotoneDNF F)
    (hmaj : ∀ x : BoolVec n, MajOne n q_maj x → evalDNF F x = true)
    (hprob : (1 : ℝ) / (n : ℝ) ^ α ≤ dEpsProb n q (fun x => !(evalDNF F x)))
    (hlogn : 6 ≤ Real.log (n : ℝ))
    (hα : α * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / 2)
    (hw1 : 1 ≤ cor14Width n q)
    (hqn : 2 ≤ q * (n : ℝ) / Real.log (n : ℝ)) :
    q * (n : ℝ) ^ (1 + Real.log (1 - q) / Real.log q) /
      (Real.exp 16 * (Real.log (n : ℝ)) ^ 6) ≤ (F.card : ℝ) := by
  obtain ⟨b, _, hb_lb, hb_nat, hcov⟩ :=
    lemma18_card_setup hq0 hq_maj hq_half hF_mono hmaj hprob hlogn hα hw1 hqn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hn_pos := nat_pos_of_two_le_log (by linarith only [hlogn])
  have hq_lt_half : q < 1 / 2 := by linarith only [hq_maj, hq_half]
  have h1mq_pos : 0 < 1 - q := by linarith only [hq_lt_half]
  have hS_inv : (2.5 : ℝ) / (1 - q) ≤ 5 := by rw [div_le_iff₀ h1mq_pos]; nlinarith only [hq_lt_half]
  have hlog_b_le := log_one_sub_floor_gap (n := n) (k := b) (p := q) (c := 2) (S := 1 - q)
    (M_y := 2.5) (K_out := 5) hn_pos hlogn hb_nat hq0.le (by norm_num) h1mq_pos rfl hS_inv
    (by nlinarith only [hq_lt_half, hn_pos]) (by linarith only [hq_lt_half]) hb_lb
  have hw_ub := cor14Width_le_log_div hq0 hq_lt_half.le (by linarith only [hlogn])
  have hw_lb := (cor14Width_lb (n := n) hq0 hq_lt_half).1
  have hqln_ge_half := half_le_neg_log_of_le_half hq0 hq_lt_half.le
  have hqln_pos : 0 < -Real.log q := by linarith only [hqln_ge_half]
  have hw_term2 : (cor14Width n q : ℝ) * 1 * (5 / Real.log (n : ℝ)) ≤ 10 := by
    have h1 := mul_le_mul_of_nonneg_right hw_ub (by positivity : 0 ≤ 5 / Real.log (n : ℝ))
    have h2 : (Real.log (n : ℝ) / (-Real.log q)) * (5 / Real.log (n : ℝ)) = 5 / (-Real.log q) := by
      field_simp [hlog_pos.ne', hqln_pos.ne']
    have h3 : 5 / (-Real.log q) ≤ 10 := by rw [div_le_iff₀ hqln_pos]; linarith only [hqln_ge_half]
    linarith only [h1, h2, h3]
  have hs_ge : Real.log q ≤ 1 * Real.log (1 - q) := by
    rw [one_mul]; exact Real.log_le_log hq0 (by linarith only [hq_lt_half])
  have hres := cor14_exp_exponent_bound hn_pos hq0 hq_lt_half hlogn
    (by linarith only [hq_lt_half] : (1 / 2 : ℝ) ≤ 1 - q)
    (by linarith only [hq0]) zero_le_one le_rfl hs_ge hw_lb hlog_b_le hw_term2 (by simpa using hcov)
  rw [one_mul] at hres
  rw [show (6 + 10 : ℝ) = 16 by norm_num] at hres; exact hres

end CoveringAndMonotoneLB

/-! ## Section 2: Witness Projection (`[Cook20-E4]`), Adaptive Martingale Chernoff, & `Lemma 19` -/

section AdaptiveElimAndLemma19

/-- **`[Cook20-E4]` Witness-Projection Lemma:**
For ANY non-tautological normalized DNF `F` falsified at `y : BoolVec n`, keeping one falsified
literal variable per clause and forcing all remaining coordinates to `true` yields a witness `z`
still falsifying `F` with at most `|F|` zeros (`0`-coordinates). -/
theorem witness_projection_lemma {n : ℕ} (F : NormDNF n) {y : BoolVec n}
    (hy : evalDNF F y = false) :
    ∃ z : BoolVec n,
      evalDNF F z = false ∧
      (Finset.univ.filter fun i : Fin n => z i = false).card ≤ F.card := by
  have hall : ∀ C : Clause n, C ∈ F → ∃ i : Fin n, ∃ b : Bool, C i = some b ∧ y i ≠ b :=
    fun C hCF => (Clause.eval_eq_false_iff C y).mp ((evalDNF_eq_false_iff F y).mp hy C hCF)
  let K : Finset (Fin n) := F.attach.image fun ⟨C, hC⟩ => Classical.choose (hall C hC)
  have hK_le : K.card ≤ F.card := (Finset.card_image_le).trans_eq Finset.card_attach
  let z : BoolVec n := fun i => if i ∈ K then y i else true
  refine ⟨z, ?_, ?_⟩
  · rw [evalDNF_eq_false_iff]
    intro C hCF; rw [Clause.eval_eq_false_iff]
    let v := Classical.choose (hall C hCF)
    rcases Classical.choose_spec (hall C hCF) with ⟨b, hCvb, hyvb⟩
    have hvK : v ∈ K := Finset.mem_image.mpr ⟨⟨C, hCF⟩, Finset.mem_attach _ _, rfl⟩
    exact ⟨v, b, hCvb, by simp only [z]; split_ifs; exact hyvb⟩
  · have hsub : (Finset.univ.filter fun i : Fin n => z i = false) ⊆ K := by
      intro i hi; rw [Finset.mem_filter] at hi
      by_contra hiK
      have hzt : z i = true := by simp [z, hiK]
      have hf := hi.2; rw [hzt] at hf; cases hf
    exact (Finset.card_le_card hsub).trans hK_le

/-- Restricted non-tautological DNFs solving `MajOne n q_maj` satisfy
`q_maj * n < restrSize σ + |F ↾ σ|` (`[Cook20-E4]`). -/
theorem nonempty_false_majOne_card_gt {n : ℕ} {q_maj : ℝ} {F : NormDNF n} (σ : Restriction n)
    (hmaj : ∀ x : BoolVec n, MajOne n q_maj x → evalDNF F x = true)
    (hnon1 : ∃ y : BoolVec n, evalDNF (restrictDNF σ F) y = false) :
    q_maj * (n : ℝ) < (restrSize σ : ℝ) + ((restrictDNF σ F).card : ℝ) := by
  rcases hnon1 with ⟨y, hy⟩
  obtain ⟨z, hz_false, hz_zeros⟩ := witness_projection_lemma (restrictDNF σ F) hy
  let w : BoolVec n := fillRestr σ z
  have hFw_false : evalDNF F w = false := by rw [← evalDNF_restrictDNF σ F z]; exact hz_false
  have hzeros_le : n - hamWeight w ≤ restrSize σ + (restrictDNF σ F).card := by
    have heq_zeros : n - hamWeight w = (Finset.univ.filter fun i : Fin n => w i = false).card := by
      rw [← hamWeight_not]; unfold hamWeight; refine congrArg Finset.card ?_; ext i; simp
    rw [heq_zeros]
    have hsub : (Finset.univ.filter fun i : Fin n => w i = false) ⊆
        fixedVars σ ∪ (Finset.univ.filter fun i : Fin n => z i = false) := by
      intro i hi; rw [Finset.mem_filter] at hi
      have hwf := hi.2; unfold w fillRestr at hwf
      cases hσi : σ i with
      | some _ => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hσi]⟩)
      | none => rw [hσi] at hwf; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwf⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hz_zeros _))
  by_contra hnot
  have hzeros_r : ((n - hamWeight w : ℕ) : ℝ) ≤ q_maj * (n : ℝ) :=
    (by exact_mod_cast hzeros_le :
      ((n - hamWeight w : ℕ) : ℝ) ≤ (restrSize σ : ℝ) + ((restrictDNF σ F).card : ℝ)).trans
      (le_of_not_gt hnot)
  have htrue := hmaj w ((majOne_iff_zeros_le w).mpr hzeros_r)
  rw [hFw_false] at htrue; cases htrue

/-- Remaining clauses of `F ↾ ρ` strictly wider than `w`. -/
def remClauses {n : ℕ} (F : NormDNF n) (w : ℕ) (ρ : Restriction n) : NormDNF n :=
  (restrictDNF ρ F).filter fun C => decide (w < C.width)

-- Fast `Finset.exists_max_image` selector isolated from `remClauses` unfolding.
private def hitCount {n : ℕ} (G : NormDNF n) (u : Fin n) : ℕ :=
  (G.filter fun C => u ∈ C.vars).card

private theorem maxHitVar_ex {n : ℕ} (U : Finset (Fin n)) (G : NormDNF n) (h : U.Nonempty) :
    ∃ v ∈ U, ∀ u ∈ U, hitCount G u ≤ hitCount G v :=
  Finset.exists_max_image U (hitCount G) h

private noncomputable def maxHitVar {n : ℕ} (U : Finset (Fin n)) (G : NormDNF n)
    (h : U.Nonempty) : Fin n :=
  Classical.choose (maxHitVar_ex U G h)

private theorem maxHitVar_spec {n : ℕ} (U : Finset (Fin n)) (G : NormDNF n) (h : U.Nonempty) :
    maxHitVar U G h ∈ U ∧ ∀ u ∈ U, hitCount G u ≤ hitCount G (maxHitVar U G h) := by
  dsimp only [maxHitVar]
  exact Classical.choose_spec (maxHitVar_ex U G h)

/-- Deterministic greedy variable selector over `freeVars ρ` maximizing incidence in
`remClauses F w ρ`. -/
noncomputable def chooseGreedyVar {n : ℕ} (F : NormDNF n) (w : ℕ) (ρ : Restriction n) :
    Option (Fin n) :=
  if h : (freeVars ρ).Nonempty then some (maxHitVar (freeVars ρ) (remClauses F w ρ) h) else none

/-- Bit choice for `v` killing at least half of incident clauses in `remClauses F w ρ`. -/
def greedyGoodBit {n : ℕ} (F : NormDNF n) (w : ℕ) (ρ : Restriction n) (v : Fin n) : Bool :=
  let G := remClauses F w ρ
  decide ((G.filter fun C => C v = some true).card ≤ (G.filter fun C => C v = some false).card)

/-- Adaptive `k`-step `D_q` restriction sampler driven by an ambient Boolean vector `x`. -/
noncomputable def adaptRestr {n : ℕ} (F : NormDNF n) (w : ℕ) :
    ℕ → Restriction n → BoolVec n → Restriction n
  | 0, ρ, _ => ρ
  | k + 1, ρ, x =>
      match chooseGreedyVar F w ρ with
      | none => ρ
      | some v => adaptRestr F w k (setVar ρ v (x v)) x

/-- Number of greedy good-bit hits along the `k`-step adaptive sampling path. -/
noncomputable def adaptHitCount {n : ℕ} (F : NormDNF n) (w : ℕ) :
    ℕ → Restriction n → BoolVec n → ℕ
  | 0, _, _ => 0
  | k + 1, ρ, x =>
      match chooseGreedyVar F w ρ with
      | none => 0
      | some v =>
          (if x v = greedyGoodBit F w ρ v then 1 else 0) +
          adaptHitCount F w k (setVar ρ v (x v)) x

/-- Specification of `chooseGreedyVar`: yields a free variable maximizing incident clauses. -/
theorem chooseGreedyVar_spec {n : ℕ} (F : NormDNF n) (w : ℕ) (ρ : Restriction n) {v : Fin n}
    (hv : chooseGreedyVar F w ρ = some v) :
    v ∈ freeVars ρ ∧
      ∀ u ∈ freeVars ρ,
        ((remClauses F w ρ).filter fun C => u ∈ C.vars).card ≤
          ((remClauses F w ρ).filter fun C => v ∈ C.vars).card := by
  unfold chooseGreedyVar at hv
  split_ifs at hv with hne
  have heq : v = maxHitVar (freeVars ρ) (remClauses F w ρ) hne := (Option.some.inj hv).symm
  rw [heq]
  exact maxHitVar_spec (freeVars ρ) (remClauses F w ρ) hne

/-- Nonempty `freeVars ρ` guarantees `chooseGreedyVar` returns `some v`. -/
theorem chooseGreedyVar_some_of_nonempty {n : ℕ} (F : NormDNF n) (w : ℕ) {ρ : Restriction n}
    (hne : (freeVars ρ).Nonempty) : ∃ v : Fin n, chooseGreedyVar F w ρ = some v := by
  unfold chooseGreedyVar; split_ifs; exact ⟨_, rfl⟩

/-- Free-variable pool loses one coordinate when setting a previously free variable `v`. -/
theorem freeVars_setVar_of_mem {n : ℕ} {ρ : Restriction n} {v : Fin n} (hv : v ∈ freeVars ρ)
    (b : Bool) :
    freeVars (setVar ρ v b) = (freeVars ρ).erase v ∧
      (freeVars (setVar ρ v b)).card = (freeVars ρ).card - 1 := by
  have heq : freeVars (setVar ρ v b) = (freeVars ρ).erase v := by
    ext i; simp only [freeVars, setVar, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hiv : i = v
    · subst hiv; simp
    · simp [hiv]
  exact ⟨heq, by rw [heq, Finset.card_erase_of_mem hv]⟩

/-- `adaptRestr` fixes at most `k` additional variables. -/
theorem adaptRestr_size_le {n : ℕ} (F : NormDNF n) (w : ℕ) :
    ∀ (k : ℕ) (ρ : Restriction n) (x : BoolVec n),
      restrSize (adaptRestr F w k ρ x) ≤ restrSize ρ + k
  | 0, _, _ => by simp [adaptRestr]
  | k + 1, ρ, x => by
      cases hch : chooseGreedyVar F w ρ with
      | none => simp [adaptRestr, hch]
      | some v =>
          have hsz : restrSize (setVar ρ v (x v)) ≤ restrSize ρ + 1 := by
            unfold restrSize; rw [fixedVars_setVar]
            exact (Finset.card_insert_le v (fixedVars ρ)).trans (by omega)
          have ih := adaptRestr_size_le F w k (setVar ρ v (x v)) x
          simp only [adaptRestr, hch]; omega

/-- `adaptHitCount` is at most `k`. -/
theorem adaptHitCount_le {n : ℕ} (F : NormDNF n) (w : ℕ) :
    ∀ (k : ℕ) (ρ : Restriction n) (x : BoolVec n),
      adaptHitCount F w k ρ x ≤ k
  | 0, _, _ => by simp [adaptHitCount]
  | k + 1, ρ, x => by
      cases hch : chooseGreedyVar F w ρ with
      | none => simp [adaptHitCount, hch]
      | some v =>
          have ih := adaptHitCount_le F w k (setVar ρ v (x v)) x
          simp only [adaptHitCount, hch]; split_ifs <;> omega

/-- Already-fixed coordinate `ρ v = some c` is never queried by `adaptRestr` or `adaptHitCount`. -/
theorem adaptRestr_eval_indep {n : ℕ} (F : NormDNF n) (w : ℕ) :
    ∀ (k : ℕ) {ρ : Restriction n} {v : Fin n} {c : Bool} (_ : ρ v = some c)
      (x : BoolVec n) (b : Bool),
      adaptRestr F w k ρ (Function.update x v b) = adaptRestr F w k ρ x ∧
      adaptHitCount F w k ρ (Function.update x v b) = adaptHitCount F w k ρ x
  | 0, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, ρ, v, c, hρv, x, b => by
      cases hch : chooseGreedyVar F w ρ with
      | none => simp [adaptRestr, adaptHitCount, hch]
      | some u =>
          have hu_free := (chooseGreedyVar_spec F w ρ hch).1
          have hρu : ρ u = none := by
            simp only [freeVars, Finset.mem_filter, Finset.mem_univ, true_and] at hu_free
            cases h : ρ u <;> simp_all
          have huv : u ≠ v := fun heq => by subst heq; rw [hρv] at hρu; cases hρu
          have hxu : Function.update x v b u = x u := Function.update_of_ne huv b x
          have hρ'_v : setVar ρ u (x u) v = some c := by simp [setVar, huv.symm, hρv]
          have ih := adaptRestr_eval_indep F w k hρ'_v x b
          simp only [adaptRestr, adaptHitCount, hch, hxu]
          exact ⟨ih.1, congrArg (_ + ·) ih.2⟩

/-- **Adaptive Sampling Invariance (`[Cook20-E4]`):**
Averaging `Pr_y [(F ↾ ρ_k)(y) = 0]` over the adaptive `D_q` tree equals `Pr[(F ↾ ρ)(D_q) = 0]`. -/
theorem dEpsExpect_adaptRestr_prob {n : ℕ} (q : ℝ) (F : NormDNF n) (w : ℕ) :
    ∀ (k : ℕ) (ρ : Restriction n),
      dEpsExpect n q (fun x =>
        dEpsProb n q (fun y => !(evalDNF (restrictDNF (adaptRestr F w k ρ x) F) y))) =
      dEpsProb n q (fun y => !(evalDNF (restrictDNF ρ F) y))
  | 0, _ => by simp [adaptRestr]
  | k + 1, ρ => by
      cases hch : chooseGreedyVar F w ρ with
      | none =>
          have hconst : (fun x : BoolVec n =>
              dEpsProb n q (fun y => !(evalDNF (restrictDNF (adaptRestr F w (k + 1) ρ x) F) y))) =
              fun _ => dEpsProb n q (fun y => !(evalDNF (restrictDNF ρ F) y)) := by
            funext x; simp [adaptRestr, hch]
          rw [hconst, dEpsExpect_const]
      | some v =>
          have hv_free := (chooseGreedyVar_spec F w ρ hch).1
          have hρv : ρ v = none := by
            simp only [freeVars, Finset.mem_filter, Finset.mem_univ, true_and] at hv_free
            cases h : ρ v <;> simp_all
          have hbranch : ∀ bit : Bool,
              dEpsExpect n q (fun x =>
                dEpsProb n q (fun y =>
                  !(evalDNF (restrictDNF (adaptRestr F w (k + 1) ρ (Function.update x v bit)) F) y))) =
              dEpsProb n q (fun y => !(evalDNF (restrictDNF (setVar ρ v bit) F) y)) := by
            intro bit
            have hind : (fun x : BoolVec n =>
                dEpsProb n q (fun y =>
                  !(evalDNF (restrictDNF (adaptRestr F w (k + 1) ρ (Function.update x v bit)) F) y))) =
                fun x => dEpsProb n q (fun y =>
                  !(evalDNF (restrictDNF (adaptRestr F w k (setVar ρ v bit) x) F) y)) := by
              funext x
              have hup : adaptRestr F w (k + 1) ρ (Function.update x v bit) =
                  adaptRestr F w k (setVar ρ v bit) (Function.update x v bit) := by
                simp [adaptRestr, hch]
              rw [hup, (adaptRestr_eval_indep F w k (by simp [setVar] : setVar ρ v bit v = some bit)
                x bit).1]
            rw [hind]
            exact dEpsExpect_adaptRestr_prob q F w k (setVar ρ v bit)
          rw [dEpsExpect_split q v (fun x => dEpsProb n q (fun y =>
            !(evalDNF (restrictDNF (adaptRestr F w (k + 1) ρ x) F) y))), hbranch true, hbranch false]
          have hprob_upd : ∀ bit : Bool,
              dEpsProb n q (fun y => !(evalDNF (restrictDNF (setVar ρ v bit) F) y)) =
                dEpsProb n q (fun y => !(evalDNF (restrictDNF ρ F) (Function.update y v bit))) := by
            intro bit; congr 1; funext y
            rw [evalDNF_restrictDNF, evalDNF_restrictDNF, fillRestr_setVar_of_none hρv bit y]
            have hcomm : Function.update (fillRestr ρ y) v bit = fillRestr ρ (Function.update y v bit) := by
              funext i
              by_cases hiv : i = v
              · subst hiv; simp [fillRestr, hρv]
              · simp only [Function.update, hiv, fillRestr]
                cases ρ i <;> rfl
            rw [hcomm]
          rw [hprob_upd true, hprob_upd false]
          exact (dEpsProb_split q v (fun y => !(evalDNF (restrictDNF ρ F) y))).symm

/-- **Finite-Tree Doob-Martingale MGF Bound (`[Cook20-E4]`):**
For `0 ≤ q ≤ 1/2`, `r ≥ 0`, and `k ≤ (freeVars ρ).card`,
`𝔼_x [exp(-r * adaptHitCount(x))] ≤ (1 - q (1 - exp(-r)))^k`. -/
theorem dEpsExpect_adaptHitCount_mgf {n : ℕ} {q r : ℝ} (hq0 : 0 ≤ q) (hq_half : q ≤ 1 / 2)
    (hr0 : 0 ≤ r) (F : NormDNF n) (w : ℕ) :
    ∀ (k : ℕ) (ρ : Restriction n), k ≤ (freeVars ρ).card →
      dEpsExpect n q (fun x => Real.exp (-r * (adaptHitCount F w k ρ x : ℝ))) ≤
        (1 - q * (1 - Real.exp (-r))) ^ k
  | 0, _, _ => by simp [adaptHitCount]
  | k + 1, ρ, hk => by
      have hne : (freeVars ρ).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hch⟩ := chooseGreedyVar_some_of_nonempty F w hne
      have hv_free := (chooseGreedyVar_spec F w ρ hch).1
      let bit := greedyGoodBit F w ρ v
      have hbranch : ∀ c : Bool,
          dEpsExpect n q (fun x =>
            Real.exp (-r * (adaptHitCount F w (k + 1) ρ (Function.update x v c) : ℝ))) ≤
          (if c = bit then Real.exp (-r) else 1) * (1 - q * (1 - Real.exp (-r))) ^ k := by
        intro c
        have hk' : k ≤ (freeVars (setVar ρ v c)).card := by
          rw [(freeVars_setVar_of_mem hv_free c).2]; omega
        have heq_f : (fun x : BoolVec n =>
            Real.exp (-r * (adaptHitCount F w (k + 1) ρ (Function.update x v c) : ℝ))) =
            fun x => (if c = bit then Real.exp (-r) else 1) *
              Real.exp (-r * (adaptHitCount F w k (setVar ρ v c) x : ℝ)) := by
          funext x
          have h1 : adaptHitCount F w (k + 1) ρ (Function.update x v c) =
              (if c = bit then 1 else 0) + adaptHitCount F w k (setVar ρ v c) x := by
            simp only [adaptHitCount, hch, Function.update_self, bit]
            rw [(adaptRestr_eval_indep F w k (by simp [setVar] : setVar ρ v c v = some c) x c).2]
          rw [h1, Nat.cast_add, mul_add, Real.exp_add]
          by_cases hc : c = bit <;> simp [hc]
        rw [heq_f, dEpsExpect_const_mul]
        have hcoeff0 : 0 ≤ (if c = bit then Real.exp (-r) else (1 : ℝ)) := by
          split_ifs; exact (Real.exp_pos _).le; exact zero_le_one
        exact mul_le_mul_of_nonneg_left
          (dEpsExpect_adaptHitCount_mgf hq0 hq_half hr0 F w k (setVar ρ v c) hk') hcoeff0
      have hM_nonneg : 0 ≤ (1 - q * (1 - Real.exp (-r))) ^ k := by
        apply pow_nonneg
        have hexp_pos : 0 < Real.exp (-r) := Real.exp_pos _
        have hexp_le1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
      rw [dEpsExpect_split q v (fun x => Real.exp (-r * (adaptHitCount F w (k + 1) ρ x : ℝ)))]
      have hcomb :
          q * ((if true = bit then Real.exp (-r) else 1) * (1 - q * (1 - Real.exp (-r))) ^ k) +
          (1 - q) * ((if false = bit then Real.exp (-r) else 1) * (1 - q * (1 - Real.exp (-r))) ^ k) ≤
          (1 - q * (1 - Real.exp (-r))) ^ (k + 1) := by
        rw [pow_succ']
        have hstep : q * (if true = bit then Real.exp (-r) else 1) +
            (1 - q) * (if false = bit then Real.exp (-r) else 1) ≤
            1 - q * (1 - Real.exp (-r)) := by
          have hexp_le1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          cases bit <;> simp <;> nlinarith
        linarith [mul_le_mul_of_nonneg_right hstep hM_nonneg]
      have h1_le := mul_le_mul_of_nonneg_left (hbranch true) hq0
      have h2_le := mul_le_mul_of_nonneg_left (hbranch false) (by linarith : 0 ≤ 1 - q)
      linarith

/-- Elementary bound `exp(-r) ≤ 1 - r + r^2` for all `r ≥ 0` from `(1 + r)(1 - r + r^2) = 1 + r^3`. -/
theorem exp_neg_le_one_sub_add_sq {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-r) ≤ 1 - r + r ^ 2 := by
  have h1r_pos : 0 < 1 + r := by linarith
  have hinv_le : Real.exp (-r) ≤ (1 + r)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ h1r_pos (by linarith [Real.add_one_le_exp r])
  have halg : (1 + r)⁻¹ ≤ 1 - r + r ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' h1r_pos]
    have hcube : 0 ≤ r ^ 3 := pow_nonneg hr 3
    linarith [show (1 + r) * (1 - r + r ^ 2) = 1 + r ^ 3 by ring]
  exact hinv_le.trans halg

/-- **Adaptive Doob-Martingale Chernoff Bound (`[Cook20-E4]`):**
For `0 < q ≤ 1/2`, `0 < δ ≤ 1`, and `k ≤ (freeVars ρ).card`,
`Pr[adaptHitCount ≤ (1 - δ) q k] ≤ exp(-k q δ^2 / 4)`. -/
theorem adaptHitCount_chernoff {n : ℕ} {q δ : ℝ} (hq0 : 0 < q) (hq_half : q ≤ 1 / 2)
    (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) (F : NormDNF n) (w : ℕ) {k : ℕ} {ρ : Restriction n}
    (hk : k ≤ (freeVars ρ).card) :
    dEpsProb n q (fun x => decide ((adaptHitCount F w k ρ x : ℝ) ≤ (1 - δ) * q * (k : ℝ))) ≤
      Real.exp (-(k : ℝ) * q * δ ^ 2 / 4) := by
  let r : ℝ := δ / 2
  have hr0 : 0 ≤ r := by positivity
  have hsub : ∀ x : BoolVec n,
      decide ((adaptHitCount F w k ρ x : ℝ) ≤ (1 - δ) * q * (k : ℝ)) = true →
        decide (Real.exp (-r * ((1 - δ) * q * (k : ℝ))) ≤
          Real.exp (-r * (adaptHitCount F w k ρ x : ℝ))) = true := by
    intro x hx; simp only [decide_eq_true_eq] at hx ⊢
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (by linarith))
  have hthresh_pos : 0 < Real.exp (-r * ((1 - δ) * q * (k : ℝ))) := Real.exp_pos _
  have hmarkov := dEps_markov hq0.le (by linarith)
    (fun x => (Real.exp_pos (-r * (adaptHitCount F w k ρ x : ℝ))).le) hthresh_pos
  have hmgf := dEpsExpect_adaptHitCount_mgf hq0.le hq_half hr0 F w k ρ hk
  have hexp_sq := exp_neg_le_one_sub_add_sq hr0
  have hbase_le : 1 - q * (1 - Real.exp (-r)) ≤ Real.exp (-q * (r - r ^ 2)) :=
    (by nlinarith : 1 - q * (1 - Real.exp (-r)) ≤ 1 - q * (r - r ^ 2)).trans
      (by linarith [Real.add_one_le_exp (-q * (r - r ^ 2))])
  have hbase0 : 0 ≤ 1 - q * (1 - Real.exp (-r)) := by
    have hexp_pos : 0 < Real.exp (-r) := Real.exp_pos _
    have hexp_le1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hpow_le : (1 - q * (1 - Real.exp (-r))) ^ k ≤ Real.exp (-q * (r - r ^ 2) * (k : ℝ)) := by
    calc (1 - q * (1 - Real.exp (-r))) ^ k
        ≤ (Real.exp (-q * (r - r ^ 2))) ^ k := pow_le_pow_left₀ hbase0 hbase_le k
      _ = Real.exp ((k : ℝ) * (-q * (r - r ^ 2))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-q * (r - r ^ 2) * (k : ℝ)) := by congr 1; ring
  have hprob_le :
      dEpsProb n q (fun x => decide ((adaptHitCount F w k ρ x : ℝ) ≤ (1 - δ) * q * (k : ℝ))) ≤
        Real.exp (-q * (r - r ^ 2) * (k : ℝ)) / Real.exp (-r * ((1 - δ) * q * (k : ℝ))) := by
    calc dEpsProb n q (fun x => decide ((adaptHitCount F w k ρ x : ℝ) ≤ (1 - δ) * q * (k : ℝ)))
        ≤ dEpsProb n q (fun x => decide (Real.exp (-r * ((1 - δ) * q * (k : ℝ))) ≤
            Real.exp (-r * (adaptHitCount F w k ρ x : ℝ)))) := dEpsProb_mono hq0.le (by linarith) hsub
      _ ≤ dEpsExpect n q (fun x => Real.exp (-r * (adaptHitCount F w k ρ x : ℝ))) /
            Real.exp (-r * ((1 - δ) * q * (k : ℝ))) := hmarkov
      _ ≤ Real.exp (-q * (r - r ^ 2) * (k : ℝ)) / Real.exp (-r * ((1 - δ) * q * (k : ℝ))) :=
          div_le_div_of_nonneg_right (hmgf.trans hpow_le) hthresh_pos.le
  rw [← Real.exp_sub] at hprob_le
  rwa [show -q * (r - r ^ 2) * (k : ℝ) - (-r * ((1 - δ) * q * (k : ℝ))) =
    -(k : ℝ) * q * δ ^ 2 / 4 by dsimp [r]; ring] at hprob_le

/-- Single-step shrinkage of `remClauses F w` along `chooseGreedyVar` (`Lemma 19`). -/
theorem remClauses_adapt_step {n : ℕ} (F : NormDNF n) (w : ℕ) (ρ : Restriction n) {v : Fin n}
    (hch : chooseGreedyVar F w ρ = some v) (bit : Bool) :
    (remClauses F w (setVar ρ v bit)).card ≤ (remClauses F w ρ).card ∧
      (bit = greedyGoodBit F w ρ v →
        ((remClauses F w (setVar ρ v bit)).card : ℝ) ≤
          ((remClauses F w ρ).card : ℝ) * (1 - (w : ℝ) / (2 * ((freeVars ρ).card : ℝ)))) := by
  have hspec := chooseGreedyVar_spec F w ρ hch
  have hv_free := hspec.1
  have hv_max := hspec.2
  have hρv : ρ v = none := by
    simp only [freeVars, Finset.mem_filter, Finset.mem_univ, true_and] at hv_free
    cases h : ρ v <;> simp_all
  let s₁ : Restriction n := setVar emptyRestr v bit
  have hset_eq : setVar ρ v bit = composeRestr ρ s₁ := by
    funext i
    by_cases hiv : i = v
    · subst hiv; simp [setVar, composeRestr, hρv, s₁]
    · cases hρi : ρ i <;> simp [setVar, composeRestr, s₁, emptyRestr, hiv, hρi]
  let G := remClauses F w ρ
  have hsub_next : remClauses F w (setVar ρ v bit) ⊆ restrictDNF s₁ G := by
    intro C'' hC''; rw [remClauses, Finset.mem_filter, decide_eq_true_eq] at hC''
    rcases hC'' with ⟨hC''_mem, hC''_w⟩
    rw [hset_eq, ← restrictDNF_composeRestr] at hC''_mem
    rcases Finset.mem_image.mp hC''_mem with ⟨C', hC'f, hC'eq⟩
    rcases Finset.mem_filter.mp hC'f with ⟨hC'mem, hk'f⟩
    have hC'w : w < C'.width := by rw [← hC'eq] at hC''_w; exact lt_of_lt_of_le hC''_w (Clause.width_restrict_le s₁ C')
    exact Finset.mem_image.mpr
      ⟨C', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hC'mem, decide_eq_true hC'w⟩, hk'f⟩, hC'eq⟩
  refine ⟨(Finset.card_le_card hsub_next).trans (restrictDNF_card_le s₁ G), fun hbit => ?_⟩
  have hU_sub : ∀ C ∈ G, C.vars ⊆ freeVars ρ := by
    intro C hC; dsimp [G] at hC; rw [remClauses, Finset.mem_filter] at hC
    rcases Finset.mem_image.mp hC.1 with ⟨C₀, _, rfl⟩
    exact Clause.restrict_vars_subset_freeVars ρ C₀
  have hG_min : ∀ C ∈ G, w ≤ C.width := fun C hC => by
    simp only [G, remClauses, Finset.mem_filter, decide_eq_true_eq] at hC; exact hC.2.le
  let posG := G.filter fun C => C v = some true
  let negG := G.filter fun C => C v = some false
  have hdisj_pn : Disjoint posG negG := by
    rw [Finset.disjoint_left]; intro C h1 h2; rw [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; simp at h2
  have hunion_pn : posG ∪ negG = G.filter (fun C => v ∈ C.vars) := by
    ext C; simp only [Finset.mem_union, Finset.mem_filter, posG, negG]
    constructor
    · rintro (⟨hCG, hT⟩ | ⟨hCG, hF⟩)
      · exact ⟨hCG, by simp [Clause.vars, hT]⟩
      · exact ⟨hCG, by simp [Clause.vars, hF]⟩
    · rintro ⟨hCG, hv⟩
      obtain ⟨cb, hcb⟩ := Option.isSome_iff_exists.mp (by simpa [Clause.vars] using hv : (C v).isSome)
      cases cb <;> [exact Or.inr ⟨hCG, hcb⟩; exact Or.inl ⟨hCG, hcb⟩]
  have hsplit_pn : posG.card + negG.card = (G.filter fun C => v ∈ C.vars).card := by
    rw [← Finset.card_union_of_disjoint hdisj_pn, hunion_pn]
  have hkill_ge : (G.filter fun C => v ∈ C.vars).card ≤ 2 * (G.filter fun C => C.killedBy s₁).card := by
    by_cases hcmp : posG.card ≤ negG.card
    · have hbt : bit = true := by rw [hbit, greedyGoodBit]; exact decide_eq_true hcmp
      have hle := Finset.card_le_card (by
        intro C hC; rw [Finset.mem_filter] at hC ⊢
        exact ⟨hC.1, (Clause.killedBy_eq_true_iff C _).mpr
          ⟨v, false, true, hC.2, by simp [s₁, hbt, setVar], by decide⟩⟩ :
        negG ⊆ G.filter fun C => C.killedBy s₁)
      dsimp [posG, negG] at hcmp hsplit_pn hle; omega
    · have hbf : bit = false := by rw [hbit, greedyGoodBit]; exact decide_eq_false hcmp
      have hle := Finset.card_le_card (by
        intro C hC; rw [Finset.mem_filter] at hC ⊢
        exact ⟨hC.1, (Clause.killedBy_eq_true_iff C _).mpr
          ⟨v, true, false, hC.2, by simp [s₁, hbf, setVar], by decide⟩⟩ :
        posG ⊆ G.filter fun C => C.killedBy s₁)
      dsimp [posG, negG] at hcmp hsplit_pn hle; omega
  have hshr := double_count_step_shrink (mult := 2) s₁ (by decide) ⟨v, hv_free⟩ hG_min hU_sub hv_max hkill_ge
  simpa using (by exact_mod_cast Finset.card_le_card hsub_next :
    ((remClauses F w (setVar ρ v bit)).card : ℝ) ≤ ((restrictDNF s₁ G).card : ℝ)).trans hshr

/-- Multi-step adaptive shrinking bound (`Lemma 19`):
along `adaptRestr F w k ρ x` with `hits := adaptHitCount F w k ρ x`,
`|remClauses(final)| ≤ |remClauses(ρ)| * ∏_{i < hits} (1 - w / (2 (|freeVars ρ| - i)))`. -/
theorem remClauses_adapt_shrink {n : ℕ} (F : NormDNF n) (w : ℕ) :
    ∀ (k : ℕ) (ρ : Restriction n) (x : BoolVec n),
      k ≤ (freeVars ρ).card →
      (w : ℝ) ≤ 2 * ((freeVars ρ).card - k : ℝ) →
      ((remClauses F w (adaptRestr F w k ρ x)).card : ℝ) ≤
        ((remClauses F w ρ).card : ℝ) *
          ∏ i ∈ Finset.range (adaptHitCount F w k ρ x),
            (1 - (w : ℝ) / (2 * (((freeVars ρ).card : ℝ) - (i : ℝ))))
  | 0, ρ, x, _, _ => by simp [adaptRestr, adaptHitCount]
  | k + 1, ρ, x, hk, hw_le => by
      have hne : (freeVars ρ).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hch⟩ := chooseGreedyVar_some_of_nonempty F w hne
      have hv_free := (chooseGreedyVar_spec F w ρ hch).1
      let ρ' := setVar ρ v (x v)
      have hfree_eq := freeVars_setVar_of_mem hv_free (x v)
      have hU_ge1 : 1 ≤ (freeVars ρ).card := by omega
      have hfree_card_sub : (freeVars ρ').card = (freeVars ρ).card - 1 := hfree_eq.2
      have hU'_r : ((freeVars ρ').card : ℝ) = ((freeVars ρ).card : ℝ) - 1 := by
        rw [hfree_card_sub, Nat.cast_sub hU_ge1]; simp
      have hk' : k ≤ (freeVars ρ').card := by omega
      have hw_le' : (w : ℝ) ≤ 2 * ((freeVars ρ').card - k : ℝ) := by
        have h1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [h1] at hw_le
        linarith
      have ih := remClauses_adapt_shrink F w k ρ' x hk' hw_le'
      have hstep := remClauses_adapt_step F w ρ hch (x v)
      have hU'_prod_nonneg : 0 ≤ ∏ i ∈ Finset.range (adaptHitCount F w k ρ' x),
          (1 - (w : ℝ) / (2 * (((freeVars ρ').card : ℝ) - (i : ℝ)))) :=
        Finset.prod_nonneg fun i hi => by
          have hk'r : (k : ℝ) ≤ ((freeVars ρ').card : ℝ) := by exact_mod_cast hk'
          have hw'r : (w : ℝ) ≤ (2 : ℕ) * (((freeVars ρ').card : ℝ) + 1 - (k : ℝ)) := by norm_num; linarith
          simpa using prod_sub_div_nonneg hk'r hw'r (by decide) i
            ((Finset.mem_range.mp hi).trans_le (adaptHitCount_le F w k ρ' x))
      by_cases hhit : x v = greedyGoodBit F w ρ v
      · have had_eq : adaptRestr F w (k + 1) ρ x = adaptRestr F w k ρ' x := by simp [adaptRestr, hch, ρ']
        have hhit_eq : adaptHitCount F w (k + 1) ρ x = adaptHitCount F w k ρ' x + 1 := by
          simp [adaptHitCount, hch, hhit, ρ']; omega
        rw [had_eq, hhit_eq, Finset.prod_range_succ']
        have hprod_id :
            (∏ i ∈ Finset.range (adaptHitCount F w k ρ' x),
              (1 - (w : ℝ) / (2 * (((freeVars ρ').card : ℝ) - (i : ℝ))))) =
            ∏ i ∈ Finset.range (adaptHitCount F w k ρ' x),
              (1 - (w : ℝ) / (2 * (((freeVars ρ).card : ℝ) - ((i + 1 : ℕ) : ℝ)))) :=
          Finset.prod_congr rfl fun i _ => by rw [hU'_r]; congr 3; push_cast; ring
        rw [← hprod_id]; simp only [Nat.cast_zero, sub_zero]
        exact ih.trans ((mul_le_mul_of_nonneg_right (hstep.2 hhit) hU'_prod_nonneg).trans_eq (by ring))
      · have had_eq : adaptRestr F w (k + 1) ρ x = adaptRestr F w k ρ' x := by simp [adaptRestr, hch, ρ']
        have hhit_eq : adaptHitCount F w (k + 1) ρ x = adaptHitCount F w k ρ' x := by
          simp [adaptHitCount, hch, hhit, ρ']
        rw [had_eq, hhit_eq]
        have hprod_le :
            (∏ i ∈ Finset.range (adaptHitCount F w k ρ' x),
              (1 - (w : ℝ) / (2 * (((freeVars ρ').card : ℝ) - (i : ℝ))))) ≤
            ∏ i ∈ Finset.range (adaptHitCount F w k ρ' x),
              (1 - (w : ℝ) / (2 * (((freeVars ρ).card : ℝ) - (i : ℝ)))) := by
          refine prod_range_le_prod_range ?_ ?_
          · intro i hi
            have hk'r : (k : ℝ) ≤ ((freeVars ρ').card : ℝ) := by exact_mod_cast hk'
            have hw'r : (w : ℝ) ≤ (2 : ℕ) * (((freeVars ρ').card : ℝ) + 1 - (k : ℝ)) := by norm_num; linarith
            simpa using prod_sub_div_nonneg hk'r hw'r (by decide) i (hi.trans_le (adaptHitCount_le F w k ρ' x))
          · intro i hi
            have hden_pos : (0 : ℝ) < 2 * (((freeVars ρ').card : ℝ) - (i : ℝ)) := by
              have : (i : ℝ) < ((freeVars ρ').card : ℝ) := by
                exact_mod_cast (lt_of_lt_of_le (lt_of_lt_of_le hi (adaptHitCount_le F w k ρ' x)) hk')
              linarith
            have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (w : ℝ)) hden_pos
              (by linarith : 2 * (((freeVars ρ').card : ℝ) - (i : ℝ)) ≤ 2 * (((freeVars ρ).card : ℝ) - (i : ℝ)))
            linarith
        exact ih.trans (mul_le_mul (by exact_mod_cast hstep.1) hprod_le hU'_prod_nonneg (Nat.cast_nonneg _))

/-- Combinatorial probabilistic setup for `Lemma 19`: selects a good restriction path
`ρ = adaptRestr F w m emptyRestr x₀` surviving `Cor 14` + witness projection with `k` hits. -/
theorem lemma19_card_setup {n : ℕ} {q q_maj α : ℝ} {F : NormDNF n}
    (hq0 : 0 < q) (hq_maj : q ≤ q_maj) (hq_half : q_maj < 1 / 2) (hα1 : 1 ≤ α)
    (hmaj : ∀ x : BoolVec n, MajOne n q_maj x → evalDNF F x = true)
    (hprob : (1 : ℝ) / (n : ℝ) ^ α ≤ dEpsProb n q (fun x => !(evalDNF F x)))
    (hlogn : 6 ≤ Real.log (n : ℝ)) (hα : 4 * α ≤ Real.log (n : ℝ))
    (hw1 : 1 ≤ cor14Width n q)
    (hchern : 16 * (α + 1) * (Real.log (n : ℝ)) ^ 3 ≤ q ^ 2 * (n : ℝ)) :
    let m := Nat.floor (q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)))
    ∃ k : ℕ, k ≤ n ∧
      (1 - 1 / Real.log (n : ℝ)) * q * (m : ℝ) < (k : ℝ) ∧
      q * (n : ℝ) / Real.log (n : ℝ) <
        (F.card : ℝ) * Real.exp (((cor14Width n q : ℝ) / 2) *
          Real.log (1 - (k : ℝ) / ((n : ℝ) + 1))) := by
  intro m
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0; simp at hlogn; linarith
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hq_lt_half : q < 1 / 2 := by linarith
  have hqn_lb : 2 ≤ q * (n : ℝ) / Real.log (n : ℝ) := by
    have hq2_le : q ^ 2 * (n : ℝ) ≤ (1 / 2 : ℝ) * (q * (n : ℝ)) := by
      have : q * q ≤ (1 / 2 : ℝ) * q := mul_le_mul_of_nonneg_right hq_lt_half.le hq0.le
      nlinarith
    have hpow3 : 16 * (1 + 1 : ℝ) * 6 ^ 2 * Real.log (n : ℝ) ≤
        16 * (α + 1) * (Real.log (n : ℝ)) ^ 3 := by
      have h1 : (6 : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have h2 : (1 + 1 : ℝ) ≤ α + 1 := by linarith
      have h3 : 16 * (1 + 1 : ℝ) * (6 : ℝ) ^ 2 ≤ 16 * (α + 1) * (Real.log (n : ℝ)) ^ 2 := by gcongr
      calc 16 * (1 + 1 : ℝ) * 6 ^ 2 * Real.log (n : ℝ)
          ≤ 16 * (α + 1) * (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right h3 hlog_pos.le
        _ = 16 * (α + 1) * (Real.log (n : ℝ)) ^ 3 := by ring
    rw [le_div_iff₀ hlog_pos]
    linarith [hpow3.trans hchern, hq2_le]
  have hm_ub : (m : ℝ) ≤ q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)) := by
    have h1m2 : 0 ≤ 1 - 2 / Real.log (n : ℝ) := by rw [sub_nonneg, div_le_one hlog_pos]; linarith
    exact Nat.floor_le (mul_nonneg (mul_nonneg hq0.le hn_r.le) h1m2)
  have hm_lb_half : q * (n : ℝ) / 2 ≤ (m : ℝ) := by
    have h1 : 2 / Real.log (n : ℝ) ≤ 1 / 3 := by rw [div_le_div_iff₀ hlog_pos (by norm_num)]; linarith
    have hlt := Nat.lt_floor_add_one (q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)))
    have hmul : q * (n : ℝ) * (2 / 3) ≤ q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hqn12 : 12 ≤ q * (n : ℝ) := by have := (le_div_iff₀ hlog_pos).mp hqn_lb; linarith
    linarith
  have hm_nat : m ≤ n := by
    have hsub1 : 1 - 2 / Real.log (n : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
    have h1 : (m : ℝ) ≤ q * (n : ℝ) * 1 := hm_ub.trans (mul_le_mul_of_nonneg_left hsub1 (by positivity))
    exact_mod_cast h1.trans (by nlinarith : q * (n : ℝ) * 1 ≤ (n : ℝ))
  let w := cor14Width n q
  let δ : ℝ := 1 / Real.log (n : ℝ)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [div_le_one hlog_pos]; linarith
  have hfree_empty : (freeVars (emptyRestr : Restriction n)).card = n := by simp [freeVars, emptyRestr]
  have hchern_m := adaptHitCount_chernoff hq0 hq_lt_half.le hδ0 hδ1 F w
    (by simpa [hfree_empty] using hm_nat : m ≤ (freeVars (emptyRestr : Restriction n)).card)
  have htail_le : Real.exp (-(m : ℝ) * q * δ ^ 2 / 4) ≤ 1 / (n : ℝ) ^ (α + 1) := by
    have hpow_le : (α + 1) * Real.log (n : ℝ) ≤ (m : ℝ) * q * δ ^ 2 / 4 := by
      have h1 : q ^ 2 * (n : ℝ) / (8 * (Real.log (n : ℝ)) ^ 2) ≤ (m : ℝ) * q * δ ^ 2 / 4 := by
        dsimp [δ]
        have heq1 : q ^ 2 * (n : ℝ) / (8 * (Real.log (n : ℝ)) ^ 2) =
            (q * (n : ℝ) / 2) * q * (1 / Real.log (n : ℝ)) ^ 2 / 4 := by
          field_simp [hlog_pos.ne']; ring
        rw [heq1]; gcongr
      have h2 : (α + 1) * Real.log (n : ℝ) ≤ q ^ 2 * (n : ℝ) / (8 * (Real.log (n : ℝ)) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [hchern]
      exact h2.trans h1
    have hneg : -(m : ℝ) * q * δ ^ 2 / 4 ≤ -(α + 1) * Real.log (n : ℝ) := by linarith
    have hpow_r : Real.exp (-(α + 1) * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ (α + 1) := by
      rw [one_div, ← Real.rpow_neg hn_r.le, Real.rpow_def_of_pos hn_r, mul_comm (-(α + 1))]
    exact (Real.exp_le_exp.mpr hneg).trans_eq hpow_r
  have hinv_inv := dEpsExpect_adaptRestr_prob q F w m emptyRestr
  rw [restrictDNF_empty] at hinv_inv
  have hexist_x : ∃ x₀ : BoolVec n,
      (1 - δ) * q * (m : ℝ) < (adaptHitCount F w m emptyRestr x₀ : ℝ) ∧
      (1 : ℝ) / (n : ℝ) ^ (2 * α) ≤
        dEpsProb n q (fun y => !(evalDNF (restrictDNF (adaptRestr F w m emptyRestr x₀) F) y)) := by
    by_contra hnone; push Not at hnone
    let pFn : BoolVec n → ℝ :=
      fun x => dEpsProb n q (fun y => !(evalDNF (restrictDNF (adaptRestr F w m emptyRestr x) F) y))
    let A : BoolVec n → Bool := fun x => decide ((adaptHitCount F w m emptyRestr x : ℝ) ≤ (1 - δ) * q * (m : ℝ))
    have hpt : ∀ x : BoolVec n, pFn x ≤ (if A x = true then (1 : ℝ) else 0) + 1 / (n : ℝ) ^ (2 * α) := by
      intro x
      by_cases hAx : (adaptHitCount F w m emptyRestr x : ℝ) ≤ (1 - δ) * q * (m : ℝ)
      · have hp1 : pFn x ≤ 1 := (dEpsProb_bounds hq0.le (by linarith) _).2
        have hpos : 0 ≤ (1 : ℝ) / (n : ℝ) ^ (2 * α) := by positivity
        simp only [A, hAx, decide_true, ↓reduceIte]; linarith
      · have hlt_p := hnone x (lt_of_not_ge hAx)
        simp only [A, hAx, decide_false, Bool.false_eq_true, ↓reduceIte]; dsimp [pFn]; linarith
    have hexp_bound : dEpsExpect n q pFn ≤ dEpsProb n q A + (1 : ℝ) / (n : ℝ) ^ (2 * α) := by
      have h1 := dEpsExpect_mono hq0.le (by linarith) hpt
      have h2 := dEpsExpect_add n q (fun x => if A x = true then (1 : ℝ) else 0)
        (fun _ => (1 : ℝ) / (n : ℝ) ^ (2 * α))
      rw [dEpsExpect_const] at h2; exact h1.trans_eq h2
    have h4_le_n : (4 : ℝ) ≤ n := by
      have := Real.add_one_le_exp (Real.log (n : ℝ)); rw [Real.exp_log hn_r] at this; linarith
    have hn_α_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_r α
    have hn_α_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ α := by
      calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := by norm_num
        _ ≤ (n : ℝ) ^ (1 : ℝ) := by simpa using h4_le_n
        _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) hα1
    have ht1 : (1 : ℝ) / (n : ℝ) ^ (α + 1) ≤ (1 / 4) * ((1 : ℝ) / (n : ℝ) ^ α) := by
      rw [Real.rpow_add hn_r, Real.rpow_one,
        show (1 : ℝ) / ((n : ℝ) ^ α * (n : ℝ)) = ((1 : ℝ) / (n : ℝ)) * ((1 : ℝ) / (n : ℝ) ^ α) by ring]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hn_r).mpr (by linarith)) (by positivity)
    have ht2 : (1 : ℝ) / (n : ℝ) ^ (2 * α) ≤ (1 / 4) * ((1 : ℝ) / (n : ℝ) ^ α) := by
      rw [show (n : ℝ) ^ (2 * α) = (n : ℝ) ^ α * (n : ℝ) ^ α by rw [← Real.rpow_add hn_r]; congr 1; ring,
        show (1 : ℝ) / ((n : ℝ) ^ α * (n : ℝ) ^ α) = ((1 : ℝ) / (n : ℝ) ^ α) * ((1 : ℝ) / (n : ℝ) ^ α) by ring]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hn_α_pos).mpr (by linarith)) (by positivity)
    have hprob_A : dEpsProb n q A ≤ 1 / (n : ℝ) ^ (α + 1) := hchern_m.trans htail_le
    have hhalf_sum : (1 / 4 : ℝ) * ((1 : ℝ) / (n : ℝ) ^ α) + (1 / 4 : ℝ) * ((1 : ℝ) / (n : ℝ) ^ α) =
        (1 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ) ^ α) := by ring
    have hpos_p : 0 < (1 : ℝ) / (n : ℝ) ^ α := by positivity
    linarith [hprob, hinv_inv, hexp_bound, hprob_A, ht1, ht2, hhalf_sum, hpos_p]
  have hw_ub := cor14Width_le_log_div hq0 hq_lt_half.le (by linarith only [hlogn])
  have hqln_ge_half := half_le_neg_log_of_le_half hq0 hq_lt_half.le
  have hw_le_2logn : (w : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h1 := div_le_div_of_nonneg_left hlog_pos.le (by norm_num : (0 : ℝ) < 1 / 2) hqln_ge_half
    linarith only [hw_ub, h1]
  have hm_half_n : (m : ℝ) ≤ (n : ℝ) / 2 :=
    hm_ub.trans ((mul_le_of_le_one_right (mul_nonneg hq0.le hn_r.le)
      (sub_le_self 1 (by positivity))).trans (by nlinarith only [hq_lt_half, hn_r]))
  have hquad := two_log_le_self hn_r hlogn
  -- Pack `adaptRestr` & `adaptHitCount` into opaque FVars so downstream tactics never unfold recursive `adaptHitCount`.
  have hpack : ∃ (ρ : Restriction n) (k : ℕ),
      k ≤ m ∧
      (1 - δ) * q * (m : ℝ) < (k : ℝ) ∧
      (restrSize ρ : ℝ) ≤ (m : ℝ) ∧
      (1 : ℝ) / (n : ℝ) ^ (2 * α) ≤ dEpsProb n q (fun y => !(evalDNF (restrictDNF ρ F) y)) ∧
      ((remClauses F w ρ).card : ℝ) ≤ ((remClauses F w emptyRestr).card : ℝ) *
        ∏ i ∈ Finset.range k, (1 - (w : ℝ) / (2 * ((n : ℝ) - (i : ℝ)))) := by
    rcases hexist_x with ⟨x₀, hx₀_hit, hx₀_prob⟩
    have hw_le_rem : (w : ℝ) ≤ 2 * ((freeVars (emptyRestr : Restriction n)).card - m : ℝ) := by
      rw [hfree_empty]; linarith only [hw_le_2logn, hquad, hm_half_n]
    have hshrink := remClauses_adapt_shrink F w m emptyRestr x₀
      (by simpa [hfree_empty] using hm_nat) hw_le_rem
    rw [hfree_empty] at hshrink
    have hρ_sz : (restrSize (adaptRestr F w m emptyRestr x₀) : ℝ) ≤ (m : ℝ) := by
      have h := adaptRestr_size_le F w m emptyRestr x₀; rw [restrSize_empty, zero_add] at h
      exact_mod_cast h
    exact ⟨adaptRestr F w m emptyRestr x₀, adaptHitCount F w m emptyRestr x₀,
      adaptHitCount_le F w m emptyRestr x₀, hx₀_hit, hρ_sz, hx₀_prob, hshrink⟩
  rcases hpack with ⟨ρ, k, hk_le_m, hk_hit, hρ_sz, hx₀_prob, hshrink⟩
  have hprob_exp : Real.exp (-((Real.log (n : ℝ)) ^ 2) / 2) ≤
      dEpsProb n q (fun y => !(evalDNF (restrictDNF ρ F) y)) := by
    have hpow_le : (n : ℝ) ^ (2 * α) ≤ Real.exp ((Real.log (n : ℝ)) ^ 2 / 2) := by
      rw [Real.rpow_def_of_pos hn_r]; exact Real.exp_le_exp.mpr (by nlinarith [hα, hlog_pos])
    have hinv_le : Real.exp (-((Real.log (n : ℝ)) ^ 2) / 2) ≤ (1 : ℝ) / (n : ℝ) ^ (2 * α) := by
      rw [neg_div, Real.exp_neg, one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos hn_r (2 * α)) hpow_le
    exact hinv_le.trans hx₀_prob
  let m₁ := Nat.floor (q * (n : ℝ) / Real.log (n : ℝ))
  have hm₁_ub : (m₁ : ℝ) ≤ q * (n : ℝ) / Real.log (n : ℝ) := Nat.floor_le (by positivity)
  have hm₁_lb : q * (n : ℝ) / (2 * Real.log (n : ℝ)) ≤ (m₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (q * (n : ℝ) / Real.log (n : ℝ))
    have hdiv2 : q * (n : ℝ) / (2 * Real.log (n : ℝ)) = (q * (n : ℝ) / Real.log (n : ℝ)) / 2 := by ring
    linarith
  obtain ⟨ρ', hρ'_sz, hρ'_wide, hρ'_prob⟩ :=
    cor14_elim_small_clauses hq0 hq_lt_half.le (restrictDNF ρ F) (by linarith) hw1 hm₁_lb hprob_exp
  let σ := composeRestr ρ ρ'
  have hF'_eq : restrictDNF σ F = restrictDNF ρ' (restrictDNF ρ F) := (restrictDNF_composeRestr ρ ρ' F).symm
  have hσ_sz : (restrSize σ : ℝ) ≤ q * (n : ℝ) * (1 - 1 / Real.log (n : ℝ)) := by
    have h1 : (restrSize σ : ℝ) ≤ (restrSize ρ : ℝ) + (restrSize ρ' : ℝ) := by
      exact_mod_cast restrSize_composeRestr_le ρ ρ'
    linarith [show q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)) + q * (n : ℝ) / Real.log (n : ℝ) =
      q * (n : ℝ) * (1 - 1 / Real.log (n : ℝ)) by ring]
  have hF'_non1 : ∃ y : BoolVec n, evalDNF (restrictDNF σ F) y = false := by
    have hpos : 0 < dEpsProb n q (fun y => !(evalDNF (restrictDNF σ F) y)) := by
      rw [hF'_eq]; exact lt_of_lt_of_le (Real.exp_pos _) (hprob_exp.trans hρ'_prob)
    by_contra hall
    have htrue : ∀ y : BoolVec n, evalDNF (restrictDNF σ F) y = true := fun y => by
      cases h : evalDNF (restrictDNF σ F) y; exact absurd ⟨y, h⟩ hall; rfl
    have h0 : dEpsProb n q (fun y => !(evalDNF (restrictDNF σ F) y)) = 0 := by unfold dEpsProb; simp [htrue]
    linarith
  have hm_card := nonempty_false_majOne_card_gt σ hmaj hF'_non1
  have hrem_lb : q * (n : ℝ) / Real.log (n : ℝ) < ((restrictDNF σ F).card : ℝ) := by
    have hqm := mul_le_mul_of_nonneg_right hq_maj hn_r.le
    linarith [show q * (n : ℝ) * (1 - 1 / Real.log (n : ℝ)) + q * (n : ℝ) / Real.log (n : ℝ) =
      q * (n : ℝ) by ring]
  have hF'_sub_rem : (restrictDNF σ F).card ≤ (remClauses F w ρ).card := by
    rw [hF'_eq]
    have hsurj : ∀ C'' ∈ restrictDNF ρ' (restrictDNF ρ F), ∃ C' ∈ remClauses F w ρ,
        C'.restrict ρ' = C'' := fun C'' hC'' => by
      rcases Finset.mem_image.mp hC'' with ⟨C', hC'f, hC'eq⟩
      rcases Finset.mem_filter.mp hC'f with ⟨hC'mem, _⟩
      exact ⟨C', Finset.mem_filter.mpr ⟨hC'mem, decide_eq_true
        (lt_of_lt_of_le (hρ'_wide C'' hC'') (hC'eq ▸ Clause.width_restrict_le ρ' C'))⟩, hC'eq⟩
    exact (Finset.card_le_card fun C'' hC'' =>
      let ⟨C', hC', hC'eq⟩ := hsurj C'' hC''; Finset.mem_image.mpr ⟨C', hC', hC'eq⟩).trans
      Finset.card_image_le
  have hk_nat : k ≤ n := hk_le_m.trans hm_nat
  have hw_le_nmk : (w : ℝ) ≤ (2 : ℕ) * ((n : ℝ) + 1 - (k : ℝ)) := by
    have hkm_r : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le_m
    norm_num; linarith only [hw_le_2logn, hquad, hm_half_n, hkm_r]
  have hprod_exp := prod_sub_div_le_exp_log (N := n) (k := k) (w := w) (mult := 2)
    (by decide) hk_nat hw_le_nmk
  have hrem0_le : ((remClauses F w emptyRestr).card : ℝ) ≤ (F.card : ℝ) := by
    rw [remClauses, restrictDNF_empty]; exact_mod_cast Finset.card_filter_le F _
  have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range k, (1 - (w : ℝ) / (2 * ((n : ℝ) - (i : ℝ)))) :=
    Finset.prod_nonneg fun i hi => by
      simpa using prod_sub_div_nonneg (show (k : ℝ) ≤ n by exact_mod_cast hk_nat)
        hw_le_nmk (by decide) i (Finset.mem_range.mp hi)
  exact ⟨k, hk_nat, hk_hit, hrem_lb.trans_le ((by exact_mod_cast hF'_sub_rem :
    ((restrictDNF σ F).card : ℝ) ≤ ((remClauses F w ρ).card : ℝ)).trans (hshrink.trans (by
    simpa using mul_le_mul hrem0_le (by simpa using hprod_exp) hprod_nonneg (Nat.cast_nonneg _))))⟩

/-- **`Lemma 19` (General Non-Monotone DNF Lower Bound, `[Cook20-E2]`, `[Cook20-E4]`):**
If a normalized DNF `F` satisfies `F(Maj_q_maj^1) = 1` and `Pr[F(D_q) = 0] ≥ 1 / n^α` with
`0 < q ≤ q_maj < 1/2`, then `|F| ≥ q n^{1 + ln(1 - q^2) / (2 ln q)} / (e^9 (ln n)^6)`. -/
theorem lemma19_general_dnf_lb {n : ℕ} {q q_maj α : ℝ} {F : NormDNF n}
    (hq0 : 0 < q) (hq_maj : q ≤ q_maj) (hq_half : q_maj < 1 / 2) (hα1 : 1 ≤ α)
    (hmaj : ∀ x : BoolVec n, MajOne n q_maj x → evalDNF F x = true)
    (hprob : (1 : ℝ) / (n : ℝ) ^ α ≤ dEpsProb n q (fun x => !(evalDNF F x)))
    (hlogn : 6 ≤ Real.log (n : ℝ)) (hα : 4 * α ≤ Real.log (n : ℝ))
    (hw1 : 1 ≤ cor14Width n q)
    (hchern : 16 * (α + 1) * (Real.log (n : ℝ)) ^ 3 ≤ q ^ 2 * (n : ℝ)) :
    q * (n : ℝ) ^ (1 + Real.log (1 - q ^ 2) / (2 * Real.log q)) /
      (Real.exp 9 * (Real.log (n : ℝ)) ^ 6) ≤ (F.card : ℝ) := by
  obtain ⟨k, hk_nat, hk_hit, hcov⟩ :=
    lemma19_card_setup hq0 hq_maj hq_half hα1 hmaj hprob hlogn hα hw1 hchern
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < n := by
    by_contra hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm (le_of_not_gt hle) (Nat.cast_nonneg n)
    subst hn0; simp at hlogn; linarith
  have hq_lt_half : q < 1 / 2 := by linarith
  let m := Nat.floor (q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)))
  have hm_lb : q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)) - 1 < (m : ℝ) := by
    linarith [Nat.lt_floor_add_one (q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)))]
  have h1mq2_pos : 0 < 1 - q ^ 2 := by nlinarith
  have h1mq2_ge : (3 / 4 : ℝ) ≤ 1 - q ^ 2 := by nlinarith
  have hk_lb : q ^ 2 * (n : ℝ) * (1 - 3 / Real.log (n : ℝ)) - 1 < (k : ℝ) := by
    have h1m : 0 < 1 - 1 / Real.log (n : ℝ) := by rw [sub_pos, div_lt_one hlog_pos]; linarith
    have hmul := mul_lt_mul_of_pos_left hm_lb (mul_pos h1m hq0)
    have hgap : (1 - 1 / Real.log (n : ℝ)) * q * (q * (n : ℝ) * (1 - 2 / Real.log (n : ℝ)) - 1) -
        (q ^ 2 * (n : ℝ) * (1 - 3 / Real.log (n : ℝ)) - 1) =
        (1 - q + q / Real.log (n : ℝ)) + 2 * q ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
    have hpos1 : 0 ≤ 1 - q + q / Real.log (n : ℝ) := by
      have : 0 ≤ q / Real.log (n : ℝ) := by positivity
      linarith
    have hpos2 : 0 ≤ 2 * q ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by positivity
    linarith only [hk_hit, hmul, hgap, hpos1, hpos2]
  have hS_inv : (2.25 : ℝ) / (1 - q ^ 2) ≤ 3 := by rw [div_le_iff₀ h1mq2_pos]; nlinarith
  have hlog_k_le := log_one_sub_floor_gap (n := n) (k := k) (p := q ^ 2) (c := 3) (S := 1 - q ^ 2)
    (M_y := 2.25) (K_out := 3) hn_pos hlogn hk_nat (sq_nonneg q) (by norm_num) h1mq2_pos rfl hS_inv
    (by nlinarith) (by nlinarith) hk_lb
  have hw_ub := cor14Width_le_log_div hq0 hq_lt_half.le (by linarith only [hlogn])
  have hw_lb := (cor14Width_lb (n := n) hq0 hq_lt_half).1
  have hqln_ge_half := half_le_neg_log_of_le_half hq0 hq_lt_half.le
  have hqln_pos : 0 < -Real.log q := by linarith only [hqln_ge_half]
  have hw_term2 : (cor14Width n q : ℝ) * (1 / 2) * (3 / Real.log (n : ℝ)) ≤ 3 := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw_ub (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (by positivity : 0 ≤ 3 / Real.log (n : ℝ))
    have h2 : (Real.log (n : ℝ) / (-Real.log q)) * (1 / 2) * (3 / Real.log (n : ℝ)) =
        3 / (2 * (-Real.log q)) := by field_simp [hlog_pos.ne', hqln_pos.ne']
    have h3 : 3 / (2 * (-Real.log q)) ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith only [hqln_ge_half]
    linarith only [h1, h2, h3]
  have hs_ge : Real.log q ≤ (1 / 2 : ℝ) * Real.log (1 - q ^ 2) := by
    have hq2_le : q ^ 2 ≤ 1 - q ^ 2 := by nlinarith only [hq0, hq_lt_half]
    have h2 := Real.log_le_log (sq_pos_of_ne_zero hq0.ne') hq2_le
    rw [Real.log_pow, Nat.cast_ofNat] at h2; linarith only [h2]
  have hcov' : q * (n : ℝ) / Real.log (n : ℝ) <
      (F.card : ℝ) * Real.exp (((cor14Width n q : ℝ) * (1 / 2)) * Real.log (1 - (k : ℝ) / ((n : ℝ) + 1))) := by
    simpa [div_eq_mul_inv] using hcov
  have hres := cor14_exp_exponent_bound hn_pos hq0 hq_lt_half hlogn
    (by linarith only [h1mq2_ge] : (1 / 2 : ℝ) ≤ 1 - q ^ 2) (by nlinarith only [hq0])
    (by norm_num) (by norm_num) hs_ge hw_lb hlog_k_le hw_term2 hcov'
  rw [show (6 + 3 : ℝ) = 9 by norm_num,
    show (1 / 2 : ℝ) * Real.log (1 - q ^ 2) / Real.log q =
      Real.log (1 - q ^ 2) / (2 * Real.log q) by ring] at hres
  exact hres

end AdaptiveElimAndLemma19

end PNP.C20AdaptiveElimAndWitnessProjCore
