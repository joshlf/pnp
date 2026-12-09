/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import PNP.AGGM25LocalCouplingCore

/-!
# Random DNF Refutation of the Generalised Linial–Nisan Conjecture (`AGGM25RandomDNFRefutationCore`)

This module formalizes Section 2 of Alekseev, Göös, Guan, Maystre, Riazanov, Sokolov, and Yuan
(*CCC 2025*, `doi:10.4230/LIPIcs.CCC.2025.29`), constructing an explicit `O(log³ n)`-width
monotone DNF and an `(n^{-1/5}, ⌊n^{1/5}⌋)`-independent distribution that distinguish from uniform
with constant advantage `≥ 3 / 4`, together with the `w`-XOR width–error tradeoff (`Theorem 14`):

1. **Balanced `Tribes` & Elementary/Exponential Width Bounds (`Section 1`):**
   - Defines `tribesCols m := Nat.find { r ≥ 1 | (1 - 2^{-m})^r ≤ 1/2 }`, proving
     `2^{m-1} ≤ tribesCols m ≤ 2^m`, exact `Pr[Tribes = 1] ∈ [1/2, 1/2 + 2^{-(m+1)}]`,
     and exponential refinements `⌈0.7 · 2^m⌉` / `⌊0.693 · 2^m⌋` via `Real.log_two_lt_d9` and
     `Real.log_two_gt_d9`, plus a general conditioned column-removal bound.
2. **Construction, Odd-`m` Repair, & Constructive `O(log² n)`-DNF (`Section 2`):**
   - Explicitly witnesses why odd `m` yields `0` advantage (triviality witness at `m = 3`) and
     fixes `m = 2 * h` (`h ≥ 1`) throughout.
   - Defines `mAddr`, `aggmF`, and a constructive positive-literal `DNF` `aggmDNF h` (`Claim 4`)
     of width `≤ (h + 1) * (2 * h) + 1 = O(log² n)`.
3. **Definition 5 Distribution, `Lemma 7`, Repaired `Lemma 8`, & `Lemma 6` (`Section 3`):**
   - Defines `aggmDist h` (`Def 5`), proves `aggm25_lemma7` (`adv ≥ 1 / (8 √h)` for all `h ≥ 1`),
     refutes the unguarded `k = 2^m` form of `Lemma 8` at `m = 2, k = 4`, proves `Claim 10` and
     repaired `aggm25_lemma8` for `k ≤ 2^{2h-1}`, and derives `aggm25_lemma6` (`40 ≤ h`).
4. **Constructive `Lemma 12` DNF Compiler & Universal `Theorem 1` (`Section 4`):**
   - Compiles `g ◦ D^t` for any monotone outer Boolean function `g` and `ℓ`-DNF `D` into a concrete
     `(t * ℓ)`-DNF preserving positivity, proves `padPrefixDist` padding invariance, and
     establishes universal `aggm25_thm1_gln_refutation_dnf` for all `N ≥ 2 ^ 380` (while the
     `w`-XOR width–error tradeoff `Theorem 14` continues directly in Section 1 of
     `AGGM25MonotoneCircuitSeparations`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AGGM25RandomDNFRefutationCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.IK10ReadOnceKWiseConcentrationCore
open PNP.BassilySmithShuffleSeparationCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.AGGM25LocalCouplingCore

/-! ## Section 1: Balanced `Tribes`, Elementary Bounds, and Conditioned Column Estimates -/

section TribesAndCols

private theorem prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private theorem sum_ite_eq_single {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (f : α → ℝ) : (∑ z : α, if z = a then f z else 0) = f a := by
  rw [Finset.sum_eq_single a (fun z _ hz => by simp [hz])
    (fun ha => absurd (Finset.mem_univ a) ha)]
  simp

/-- Uniform pushforward under any bijection `e : α ≃ β` equals `unifProbDist β`. -/
theorem mapProbDist_equiv_unif {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [DecidableEq β] (e : α ≃ β) : mapProbDist e (unifProbDist α) = unifProbDist β := by
  ext b
  unfold mapProbDist unifProbDist
  dsimp only
  rw [Fintype.sum_equiv e
    (fun a => if e a = b then ((Fintype.card α : ℝ))⁻¹ else 0)
    (fun y => if y = b then ((Fintype.card α : ℝ))⁻¹ else 0)
    (fun _ => rfl)]
  rw [sum_ite_eq_single b (fun _ => ((Fintype.card α : ℝ))⁻¹), Fintype.card_congr e]

/-- Uniform distribution on `α × β` equals `prodJoint (unifProbDist α) (unifProbDist β)`. -/
theorem unifProbDist_prod_eq_prodJoint (α β : Type*) [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    unifProbDist (α × β) = prodJoint (unifProbDist α) (unifProbDist β) := by
  ext ⟨a, b⟩
  unfold unifProbDist prodJoint
  dsimp only
  rw [Fintype.card_prod]
  push_cast
  ring_nf

/-- Uniform distribution on `Fin r → α` equals the `r`-fold product `prodSeqProbDist`. -/
theorem unifProbDist_fin_eq_prodSeq (α : Type*) [Fintype α] [Nonempty α] (r : ℕ) :
    unifProbDist (Fin r → α) = prodSeqProbDist α r (fun _ => unifProbDist α) := by
  ext f
  rw [prodSeqProbDist_p]
  have hpt : ∀ i : Fin r, (unifProbDist α).p (f i) = ((Fintype.card α : ℝ))⁻¹ := fun _ => rfl
  rw [Finset.prod_congr rfl (fun i _ => hpt i), Finset.prod_const, Finset.card_fin]
  change ((Fintype.card (Fin r → α) : ℝ))⁻¹ = _
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [inv_pow]

/-- Reverse Bernoulli inequality in `ℝ`: `(1 - x) ^ r * (1 + r * x) ≤ 1` for `0 ≤ x ≤ 1`. -/
theorem real_one_sub_pow_mul_one_add_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ r : ℕ, (1 - x) ^ r * (1 + (r : ℝ) * x) ≤ 1
  | 0 => by simp
  | r + 1 => by
      have ih := real_one_sub_pow_mul_one_add_le_one hx0 hx1 r
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have hquad : (1 - x) * (1 + ((r + 1 : ℕ) : ℝ) * x) ≤ 1 + (r : ℝ) * x := by
        push_cast
        have hsq : 0 ≤ ((r : ℝ) + 1) * x ^ 2 := by positivity
        nlinarith
      calc
        (1 - x) ^ (r + 1) * (1 + ((r + 1 : ℕ) : ℝ) * x)
            = (1 - x) ^ r * ((1 - x) * (1 + ((r + 1 : ℕ) : ℝ) * x)) := by
              rw [pow_succ']; ring
        _ ≤ (1 - x) ^ r * (1 + (r : ℝ) * x) :=
              mul_le_mul_of_nonneg_left hquad (pow_nonneg h1x r)
        _ ≤ 1 := ih

/-- Existence of a positive column count `r` making `(1 - 2^{-m})^r ≤ 1/2`. -/
theorem exists_tribesCols (m : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ (1 - (1 / 2 : ℝ) ^ m) ^ r ≤ 1 / 2 := by
  refine ⟨2 ^ m, Nat.one_le_pow m 2 (by omega), ?_⟩
  have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  have hx1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hmul := real_one_sub_pow_mul_one_add_le_one hx0 hx1 (2 ^ m)
  have hprod : ((2 ^ m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = 1 := by
    push_cast
    rw [← mul_pow]
    norm_num
  rw [hprod] at hmul
  linarith

/-- Minimal positive column count `r_m := min { r ≥ 1 | (1 - 2^{-m})^r ≤ 1/2 }`. -/
noncomputable def tribesCols (m : ℕ) : ℕ :=
  @Nat.find (fun r => 1 ≤ r ∧ (1 - (1 / 2 : ℝ) ^ m) ^ r ≤ 1 / 2)
    (Classical.decPred _) (exists_tribesCols m)

/-- `tribesCols m` is at least `1`. -/
theorem tribesCols_pos (m : ℕ) : 1 ≤ tribesCols m :=
  (@Nat.find_spec (fun r => 1 ≤ r ∧ (1 - (1 / 2 : ℝ) ^ m) ^ r ≤ 1 / 2)
    (Classical.decPred _) (exists_tribesCols m)).1

/-- `(1 - 2^{-m}) ^ (tribesCols m) ≤ 1 / 2`. -/
theorem tribesCols_pow_le (m : ℕ) :
    (1 - (1 / 2 : ℝ) ^ m) ^ tribesCols m ≤ 1 / 2 :=
  (@Nat.find_spec (fun r => 1 ≤ r ∧ (1 - (1 / 2 : ℝ) ^ m) ^ r ≤ 1 / 2)
    (Classical.decPred _) (exists_tribesCols m)).2

/-- Elementary upper bound `tribesCols m ≤ 2 ^ m` (zero `ln 2` required). -/
theorem tribesCols_le_two_pow (m : ℕ) : tribesCols m ≤ 2 ^ m := by
  refine @Nat.find_min' (fun r => 1 ≤ r ∧ (1 - (1 / 2 : ℝ) ^ m) ^ r ≤ 1 / 2)
    (Classical.decPred _) (exists_tribesCols m) (2 ^ m) ⟨Nat.one_le_pow m 2 (by omega), ?_⟩
  have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  have hx1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hmul := real_one_sub_pow_mul_one_add_le_one hx0 hx1 (2 ^ m)
  have hprod : ((2 ^ m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = 1 := by
    push_cast; rw [← mul_pow]; norm_num
  rw [hprod] at hmul
  linarith

/-- Minimality lower bound: for `1 ≤ m`, `(1 - 2^{-m}) ^ (tribesCols m - 1) > 1 / 2`. -/
theorem tribesCols_pred_pow_gt {m : ℕ} (_hm : 1 ≤ m) :
    1 / 2 < (1 - (1 / 2 : ℝ) ^ m) ^ (tribesCols m - 1) := by
  have hpos : 1 ≤ tribesCols m := tribesCols_pos m
  rcases eq_or_lt_of_le hpos with h1 | _
  · rw [← h1]
    norm_num
  · have hlt : tribesCols m - 1 < tribesCols m := by omega
    have hmin := @Nat.find_min (fun r => 1 ≤ r ∧ (1 - (1 / 2 : ℝ) ^ m) ^ r ≤ 1 / 2)
      (Classical.decPred _) (exists_tribesCols m) (tribesCols m - 1) hlt
    have hge1 : 1 ≤ tribesCols m - 1 := by omega
    by_contra hle
    push Not at hle
    exact hmin ⟨hge1, hle⟩

/-- Elementary lower bound `2 ^ (m - 1) ≤ tribesCols m` for `1 ≤ m`. -/
theorem two_pow_pred_le_tribesCols {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (m - 1) ≤ tribesCols m := by
  by_contra hlt
  push Not at hlt
  have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  have hx1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hbern := real_one_sub_pow_ge hx0 hx1 (tribesCols m)
  have hle_spec := tribesCols_pow_le m
  have hltR : (tribesCols m : ℝ) < ((2 ^ (m - 1) : ℕ) : ℝ) := by exact_mod_cast hlt
  have hhalf : ((2 ^ (m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = 1 / 2 := by
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    rw [hm1]
    push_cast
    rw [pow_succ (1 / 2 : ℝ) (m - 1)]
    have hcancel : (2 : ℝ) ^ (m - 1) * (1 / 2 : ℝ) ^ (m - 1) = 1 := by
      rw [← mul_pow]; norm_num
    linarith
  have hprod : (tribesCols m : ℝ) * (1 / 2 : ℝ) ^ m < 1 / 2 := by
    calc
      (tribesCols m : ℝ) * (1 / 2 : ℝ) ^ m < ((2 ^ (m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m :=
        mul_lt_mul_of_pos_right hltR (by positivity)
      _ = 1 / 2 := hhalf
  linarith

/-- Sharp exponential upper bound `tribesCols m ≤ (7 * 2 ^ m + 9) / 10` for `2 ≤ m`
(`⌈0.7 · 2^m⌉`), via `Real.log_two_lt_d9`. -/
theorem tribesCols_le_zero_seven {m : ℕ} (hm : 2 ≤ m) :
    tribesCols m ≤ (7 * 2 ^ m + 9) / 10 := by
  set r₀ : ℕ := (7 * 2 ^ m + 9) / 10
  have hr₀_pos : 1 ≤ r₀ := by
    have h4 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hr₀_ge : (7 / 10 : ℝ) ≤ (r₀ : ℝ) * (1 / 2 : ℝ) ^ m := by
    have hmul : 7 * 2 ^ m ≤ 10 * r₀ := by
      dsimp only [r₀]
      omega
    have hmulR : (7 : ℝ) * (2 ^ m : ℝ) ≤ 10 * (r₀ : ℝ) := by exact_mod_cast hmul
    have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    rw [show (1 / 2 : ℝ) ^ m = ((2 ^ m : ℝ))⁻¹ by rw [one_div, inv_pow]]
    rw [← div_eq_mul_inv, le_div_iff₀ h2m_pos]
    linarith
  have hpow_le : (1 - (1 / 2 : ℝ) ^ m) ^ r₀ ≤ 1 / 2 := by
    have hx0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ m := by
      have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hstep : 1 - (1 / 2 : ℝ) ^ m ≤ Real.exp (-((1 / 2 : ℝ) ^ m)) := by
      have h := Real.add_one_le_exp (-((1 / 2 : ℝ) ^ m))
      linarith
    have hpow1 : (1 - (1 / 2 : ℝ) ^ m) ^ r₀ ≤ (Real.exp (-((1 / 2 : ℝ) ^ m))) ^ r₀ :=
      pow_le_pow_left₀ hx0 hstep r₀
    have hexp_mul : (Real.exp (-((1 / 2 : ℝ) ^ m))) ^ r₀ =
        Real.exp (-((r₀ : ℝ) * (1 / 2 : ℝ) ^ m)) := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hexp_le : Real.exp (-((r₀ : ℝ) * (1 / 2 : ℝ) ^ m)) ≤ Real.exp (-(7 / 10 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_half : Real.exp (-(7 / 10 : ℝ)) ≤ 1 / 2 := by
      have hlog : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
      rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
      have h2eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      conv_lhs => rw [h2eq]
      exact Real.exp_le_exp.mpr hlog.le
    exact (hpow1.trans (hexp_mul ▸ hexp_le)).trans hexp_half
  exact @Nat.find_min' (fun r => 1 ≤ r ∧ (1 - (1 / 2 : ℝ) ^ m) ^ r ≤ 1 / 2)
    (Classical.decPred _) (exists_tribesCols m) r₀ ⟨hr₀_pos, hpow_le⟩

/-- Sharp exponential lower bound `(693 * 2 ^ m) / 1000 ≤ tribesCols m` for `15 ≤ m`,
via `Real.log_two_gt_d9`. -/
theorem tribesCols_ge_0693 {m : ℕ} (hm : 15 ≤ m) :
    (693 * 2 ^ m) / 1000 ≤ tribesCols m := by
  set r₁ : ℕ := (693 * 2 ^ m) / 1000
  set x : ℝ := (1 / 2 : ℝ) ^ m
  have hx0 : 0 < x := by positivity
  have hx_le15 : x ≤ (1 / 2 : ℝ) ^ 15 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hx_half : x ≤ 1 / 2 := hx_le15.trans (by norm_num)
  have h1x_pos : 0 < 1 - x := by linarith
  have hpoly : 1 ≤ (1 + x + 2 * x ^ 2) * (1 - x) := by
    have : (1 + x + 2 * x ^ 2) * (1 - x) = 1 + x ^ 2 * (1 - 2 * x) := by ring
    rw [this]
    have hnonneg : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    linarith
  have hexp_inv : Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
    have hadd := Real.add_one_le_exp (x + 2 * x ^ 2)
    have hle1 : (Real.exp (x + 2 * x ^ 2))⁻¹ ≤ (1 + x + 2 * x ^ 2)⁻¹ :=
      inv_anti₀ (by nlinarith) (by linarith)
    have hle2 : (1 + x + 2 * x ^ 2)⁻¹ ≤ 1 - x := by
      rw [inv_le_iff_one_le_mul₀' (by nlinarith)]
      exact hpoly
    rw [Real.exp_neg]
    exact hle1.trans hle2
  have hr₁_le : (r₁ : ℝ) ≤ (693 / 1000 : ℝ) * (2 ^ m : ℝ) := by
    have hnat : 1000 * r₁ ≤ 693 * 2 ^ m := Nat.mul_div_le (693 * 2 ^ m) 1000
    have hR : 1000 * (r₁ : ℝ) ≤ 693 * (2 ^ m : ℝ) := by exact_mod_cast hnat
    linarith
  have hprod_lt : (r₁ : ℝ) * (x + 2 * x ^ 2) < Real.log 2 := by
    have hrx : (r₁ : ℝ) * x ≤ 693 / 1000 := by
      have h2x : (2 ^ m : ℝ) * x = 1 := by
        dsimp only [x]; rw [← mul_pow]; norm_num
      calc
        (r₁ : ℝ) * x ≤ ((693 / 1000 : ℝ) * (2 ^ m : ℝ)) * x :=
          mul_le_mul_of_nonneg_right hr₁_le hx0.le
        _ = (693 / 1000 : ℝ) * ((2 ^ m : ℝ) * x) := by ring
        _ = 693 / 1000 := by rw [h2x, mul_one]
    have hrx2 : (r₁ : ℝ) * (2 * x ^ 2) ≤ (693 / 1000 : ℝ) * (2 * (1 / 2 : ℝ) ^ 15) := by
      calc
        (r₁ : ℝ) * (2 * x ^ 2) = 2 * ((r₁ : ℝ) * x) * x := by ring
        _ ≤ 2 * (693 / 1000 : ℝ) * (1 / 2 : ℝ) ^ 15 := by
          have h1 : 2 * ((r₁ : ℝ) * x) ≤ 2 * (693 / 1000 : ℝ) := by linarith
          exact mul_le_mul h1 hx_le15 hx0.le (by norm_num)
        _ = (693 / 1000 : ℝ) * (2 * (1 / 2 : ℝ) ^ 15) := by ring
    have hnum : (693 / 1000 : ℝ) + (693 / 1000 : ℝ) * (2 * (1 / 2 : ℝ) ^ 15) < 0.6931471803 := by
      norm_num
    have hsum : (r₁ : ℝ) * (x + 2 * x ^ 2) = (r₁ : ℝ) * x + (r₁ : ℝ) * (2 * x ^ 2) := by ring
    rw [hsum]
    exact (add_le_add hrx hrx2).trans_lt (hnum.trans Real.log_two_gt_d9)
  have hpow_gt : 1 / 2 < (1 - x) ^ r₁ := by
    have hexp_pos : (Real.exp (-(x + 2 * x ^ 2))) ^ r₁ =
        Real.exp (-((r₁ : ℝ) * (x + 2 * x ^ 2))) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h1 : 1 / 2 < Real.exp (-((r₁ : ℝ) * (x + 2 * x ^ 2))) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.exp_neg,
        inv_lt_inv₀ (by norm_num) (Real.exp_pos _)]
      have h2eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      conv_rhs => rw [h2eq]
      exact Real.exp_lt_exp.mpr hprod_lt
    have h2 : Real.exp (-((r₁ : ℝ) * (x + 2 * x ^ 2))) ≤ (1 - x) ^ r₁ := by
      rw [← hexp_pos]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_inv r₁
    exact h1.trans_le h2
  by_contra hlt
  push Not at hlt
  have hmono : (1 - x) ^ r₁ ≤ (1 - x) ^ tribesCols m :=
    pow_le_pow_of_le_one h1x_pos.le (by linarith) hlt.le
  have hspec := tribesCols_pow_le m
  change (1 - x) ^ tribesCols m ≤ 1 / 2 at hspec
  linarith

/-- Central binomial lower bound `16 ^ h ≤ 4 * h * (Nat.choose (2 * h) h) ^ 2` for `1 ≤ h`. -/
theorem central_binom_bound : ∀ {h : ℕ}, 1 ≤ h → 16 ^ h ≤ 4 * h * (Nat.choose (2 * h) h) ^ 2
  | 0, hh => absurd hh (by omega)
  | 1, _ => by decide
  | h + 2, _ => by
      have hh1 : 1 ≤ h + 1 := by omega
      have ih := central_binom_bound hh1
      set k := h + 1
      have hC_step : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
          2 * (2 * k + 1) * Nat.choose (2 * k) k := by
        have h1 := Nat.add_one_mul_choose_eq (2 * k + 1) k
        have h2 : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
          rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
          congr 1; omega
        have h3 := Nat.add_one_mul_choose_eq (2 * k) k
        have hLHS : (2 * k + 1 + 1) * Nat.choose (2 * k + 1) k =
            2 * (2 * k + 1) * Nat.choose (2 * k) k := by
          rw [h2, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
          calc
            2 * (k + 1) * Nat.choose (2 * k + 1) (k + 1)
                = 2 * (Nat.choose (2 * k + 1) (k + 1) * (k + 1)) := by ring
            _ = 2 * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [← h3]
            _ = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by ring
        rw [hLHS] at h1
        rw [Nat.mul_comm]
        exact h1.symm
      have hquad : 4 * k * (k + 1) ≤ (2 * k + 1) ^ 2 := by nlinarith
      have hmul_eq : (k + 1) ^ 2 * (4 * (k + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2) =
          16 * (k + 1) * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2 := by
        calc
          (k + 1) ^ 2 * (4 * (k + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2)
              = 4 * (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) ^ 2 := by
                rw [show 2 * (k + 1) = 2 * k + 2 by ring]; ring
          _ = 4 * (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) ^ 2 := by rw [hC_step]
          _ = 16 * (k + 1) * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2 := by ring
      have hscaled : (k + 1) ^ 2 * 16 ^ (k + 1) ≤
          (k + 1) ^ 2 * (4 * (k + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2) := by
        calc
          (k + 1) ^ 2 * 16 ^ (k + 1) = (k + 1) ^ 2 * (16 * 16 ^ k) := by
            rw [pow_succ]; ring
          _ ≤ (k + 1) ^ 2 * (16 * (4 * k * (Nat.choose (2 * k) k) ^ 2)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 ih)
          _ = 16 * (k + 1) * (4 * k * (k + 1)) * (Nat.choose (2 * k) k) ^ 2 := by ring
          _ ≤ 16 * (k + 1) * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2 := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hquad)
          _ = (k + 1) ^ 2 * (4 * (k + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2) :=
                hmul_eq.symm
      exact Nat.le_of_mul_le_mul_left hscaled (by positivity)

/-- Polynomial domination `16 * h ^ 3 ≤ 16 ^ h` for all `1 ≤ h`. -/
theorem sixteen_mul_cube_le_pow : ∀ {h : ℕ}, 1 ≤ h → 16 * h ^ 3 ≤ 16 ^ h
  | 0, hh => absurd hh (by omega)
  | 1, _ => by decide
  | h + 2, _ => by
      have hh1 : 1 ≤ h + 1 := by omega
      have ih := sixteen_mul_cube_le_pow hh1
      set k := h + 1
      have hk1 : 1 ≤ k := hh1
      have hcube : (k + 1) ^ 3 ≤ 8 * k ^ 3 := by
        have hk2 : k ^ 2 ≤ k ^ 3 := by
          calc k ^ 2 = 1 * k ^ 2 := by ring
          _ ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk1
          _ = k ^ 3 := by ring
        have hk1' : k ≤ k ^ 3 := by
          calc k = 1 * k := by ring
          _ ≤ k ^ 2 * k := Nat.mul_le_mul_right _ (by nlinarith)
          _ = k ^ 3 := by ring
        have h1' : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk1
        nlinarith
      calc
        16 * (k + 1) ^ 3 ≤ 16 * (8 * k ^ 3) := Nat.mul_le_mul_left 16 hcube
        _ = 8 * (16 * k ^ 3) := by ring
        _ ≤ 8 * 16 ^ k := Nat.mul_le_mul_left 8 ih
        _ ≤ 16 * 16 ^ k := Nat.mul_le_mul_right _ (by decide)
        _ = 16 ^ (k + 1) := (pow_succ' 16 k).symm

/-- `Tribes` predicate on an `m × r` Boolean matrix: `1` iff some column is all `true`. -/
def tribesBool (m r : ℕ) (A : Fin m → Fin r → Bool) : Bool :=
  decide (∃ j : Fin r, ∀ i : Fin m, A i j = true)

/-- Matrix transpose equivalence `(Fin m → Fin r → Bool) ≃ (Fin r → Fin m → Bool)`. -/
def matTransposeEquiv (m r : ℕ) : (Fin m → Fin r → Bool) ≃ (Fin r → Fin m → Bool) where
  toFun A j i := A i j
  invFun B i j := B j i
  left_inv _ := rfl
  right_inv _ := rfl

/-- Column-independent event factorization on uniform `m × r` Boolean matrices. -/
theorem probEvent_unif_mat_forall_cols (m r : ℕ) (P : Fin r → (Fin m → Bool) → Prop)
    [∀ j, DecidablePred (P j)] :
    probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun A => ∀ j : Fin r, P j (fun i => A i j)) =
      ∏ j : Fin r, probEvent (unifProbDist (Fin m → Bool)) (P j) := by
  have hmap : mapProbDist (matTransposeEquiv m r) (unifProbDist (Fin m → Fin r → Bool)) =
      prodSeqProbDist (Fin m → Bool) r (fun _ => unifProbDist (Fin m → Bool)) := by
    rw [mapProbDist_equiv_unif (matTransposeEquiv m r), unifProbDist_fin_eq_prodSeq]
  have hev := probEvent_mapProbDist (matTransposeEquiv m r) (unifProbDist (Fin m → Fin r → Bool))
    (fun B => ∀ j : Fin r, P j (B j))
  rw [hmap, probEvent_prodSeq_forall] at hev
  exact hev.symm

/-- Exact failure probability `Pr[Tribes(A) = false] = (1 - 2^{-m})^r` under uniform `A`. -/
theorem tribesBool_false_prob (m r : ℕ) :
    probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun A => tribesBool m r A = false) =
      (1 - (1 / 2 : ℝ) ^ m) ^ r := by
  let P : Fin r → (Fin m → Bool) → Prop := fun _ col => ∃ i : Fin m, col i = false
  have hrewrite :
      probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun A => tribesBool m r A = false) =
        probEvent (unifProbDist (Fin m → Fin r → Bool))
          (fun A => ∀ j : Fin r, P j (fun i => A i j)) := by
    unfold probEvent
    refine Finset.sum_congr rfl fun A _ => ?_
    have hiff : tribesBool m r A = false ↔ ∀ j : Fin r, P j (fun i => A i j) := by
      simp [tribesBool, P]
    by_cases h1 : tribesBool m r A = false
    · simp only [eq_true h1, eq_true (hiff.mp h1), ite_true]
    · simp only [eq_false h1, eq_false (mt hiff.mpr h1), ite_false]
  rw [hrewrite]
  have hfac_eq := probEvent_unif_mat_forall_cols m r P
  have hcol : probEvent (unifProbDist (Fin m → Bool)) (fun col => ∃ i : Fin m, col i = false) =
      1 - (1 / 2 : ℝ) ^ m := by
    have hnot := probEvent_not (unifProbDist (Fin m → Bool)) (fun col => ∀ i : Fin m, col i = true)
    have hneg_eq :
        probEvent (unifProbDist (Fin m → Bool)) (fun col => ¬ ∀ i : Fin m, col i = true) =
          probEvent (unifProbDist (Fin m → Bool)) (fun col => ∃ i : Fin m, col i = false) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun col _ => ?_
      have hiff : (¬ ∀ i : Fin m, col i = true) ↔ ∃ i : Fin m, col i = false := by
        constructor
        · intro h
          by_contra h'
          push Not at h'
          exact h fun i => Bool.eq_true_of_not_eq_false (fun hc => h' i hc)
        · rintro ⟨i, hi⟩ hall
          exact absurd (hall i) (by simp [hi])
      by_cases h1 : ¬ ∀ i : Fin m, col i = true
      · simp only [eq_true h1, eq_true (hiff.mp h1), ite_true]
      · simp only [eq_false h1, eq_false (mt hiff.mpr h1), ite_false]
    have hall1 : probEvent (unifProbDist (Fin m → Bool)) (fun col => ∀ i : Fin m, col i = true) =
        (1 / 2 : ℝ) ^ m := by
      rw [unifProbDist_fin_bool_eq_prodSeq]
      have hp := probEvent_prodSeq_forall m (fun _ => unifProbDist Bool) (fun _ b => b = true)
      have hbit : probEvent (unifProbDist Bool) (fun b => b = true) = 1 / 2 := by
        unfold probEvent unifProbDist
        norm_num [Fintype.sum_bool]
      calc
        probEvent (prodSeqProbDist Bool m (fun _ => unifProbDist Bool))
            (fun col => ∀ i : Fin m, col i = true)
            = ∏ _i : Fin m, probEvent (unifProbDist Bool) (fun b => b = true) := by convert hp
        _ = (1 / 2 : ℝ) ^ m := by simp [hbit]
    rw [← hneg_eq, hnot, hall1]
  have hfac : ∀ j : Fin r, probEvent (unifProbDist (Fin m → Bool)) (P j) = 1 - (1 / 2 : ℝ) ^ m :=
    fun _ => hcol
  calc
    probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun A => ∀ j : Fin r, P j (fun i => A i j))
        = ∏ j : Fin r, probEvent (unifProbDist (Fin m → Bool)) (P j) := by
          convert hfac_eq
    _ = ∏ _j : Fin r, (1 - (1 / 2 : ℝ) ^ m) := Finset.prod_congr rfl fun j _ => hfac j
    _ = (1 - (1 / 2 : ℝ) ^ m) ^ r := by simp

/-- Exact acceptance probability `Pr[Tribes(A) = true] = 1 - (1 - 2^{-m})^r` under uniform `A`. -/
theorem tribesBool_true_prob (m r : ℕ) :
    probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun A => tribesBool m r A = true) =
      1 - (1 - (1 / 2 : ℝ) ^ m) ^ r := by
  have hnot := probEvent_not (unifProbDist (Fin m → Fin r → Bool))
    (fun A => tribesBool m r A = false)
  have heq : probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun A => ¬ tribesBool m r A = false) =
      probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun A => tribesBool m r A = true) := by
    unfold probEvent
    refine Finset.sum_congr rfl fun A _ => ?_
    cases h : tribesBool m r A <;> simp [h]
  rw [← heq, hnot, tribesBool_false_prob]

/-- Balanced probability bounds for `tribesCols m`: for `1 ≤ m`,
`1/2 ≤ Pr[Tribes = true] ≤ 1/2 + 2^{-(m+1)}` (`|Pr - 1/2| ≤ 2^{-(m+1)}`). -/
theorem tribesBool_prob_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 / 2 ≤ probEvent (unifProbDist (Fin m → Fin (tribesCols m) → Bool))
        (fun A => tribesBool m (tribesCols m) A = true) ∧
      probEvent (unifProbDist (Fin m → Fin (tribesCols m) → Bool))
        (fun A => tribesBool m (tribesCols m) A = true) ≤ 1 / 2 + (1 / 2 : ℝ) ^ (m + 1) ∧
      |probEvent (unifProbDist (Fin m → Fin (tribesCols m) → Bool))
        (fun A => tribesBool m (tribesCols m) A = true) - 1 / 2| ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  rw [tribesBool_true_prob]
  have hlo : 1 / 2 ≤ 1 - (1 - (1 / 2 : ℝ) ^ m) ^ tribesCols m := by
    linarith [tribesCols_pow_le m]
  have hpos := tribesCols_pos m
  have h1m : (1 - (1 / 2 : ℝ) ^ m) ^ tribesCols m =
      (1 - (1 / 2 : ℝ) ^ m) ^ (tribesCols m - 1) * (1 - (1 / 2 : ℝ) ^ m) := by
    conv_lhs => rw [show tribesCols m = (tribesCols m - 1) + 1 by omega, pow_succ]
  have hpred := tribesCols_pred_pow_gt hm
  have h1x_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ m := by
    have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hmul : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ m) ≤
      (1 - (1 / 2 : ℝ) ^ m) ^ tribesCols m := by
    rw [h1m]
    exact mul_le_mul_of_nonneg_right hpred.le h1x_nn
  have hhi : 1 - (1 / 2 : ℝ) ^ m ^ 0 ≤ 1 := by norm_num
  have hhi' : 1 - (1 - (1 / 2 : ℝ) ^ m) ^ tribesCols m ≤ 1 / 2 + (1 / 2 : ℝ) ^ (m + 1) := by
    have hpow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
      rw [pow_succ']
    linarith
  have habs : |1 - (1 - (1 / 2 : ℝ) ^ m) ^ tribesCols m - 1 / 2| ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    rw [abs_le]
    constructor <;> linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity]
  exact ⟨hlo, hhi', habs⟩

/-- Conditioned `Tribes` failure bound (`[AGGM25-E3]` column removal with `r - min r |I|`):
restricting to an assignment pattern `α` on `I ⊆ Fin m × Fin r` forces `Pr[E ∧ Tribes=0]`
to be at most `(1 - 2^{-m}) ^ (r - min r |I|) * Pr[E]`. -/
theorem tribesBool_cond_false_prob_le {m r : ℕ}
    (I : Finset (Fin m × Fin r)) (α : Fin m × Fin r → Bool) :
    probEvent (unifProbDist (Fin m → Fin r → Bool))
        (fun A => (∀ p ∈ I, A p.1 p.2 = α p) ∧ tribesBool m r A = false) ≤
      (1 - (1 / 2 : ℝ) ^ m) ^ (r - min r I.card) *
        probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun A => ∀ p ∈ I, A p.1 p.2 = α p) := by
  let freeCols : Finset (Fin r) := Finset.univ.filter fun j : Fin r => ∀ i : Fin m, (i, j) ∉ I
  let condJ : Fin r → (Fin m → Bool) → Prop :=
    fun j col => ∀ i : Fin m, (i, j) ∈ I → col i = α (i, j)
  let condAndFail : Fin r → (Fin m → Bool) → Prop :=
    fun j col => condJ j col ∧ ∃ i : Fin m, col i = false
  have hcond_eq :
      probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun A => ∀ p ∈ I, A p.1 p.2 = α p) =
        ∏ j : Fin r, probEvent (unifProbDist (Fin m → Bool)) (condJ j) := by
    have hr :
        probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun A => ∀ p ∈ I, A p.1 p.2 = α p) =
          probEvent (unifProbDist (Fin m → Fin r → Bool))
            (fun A => ∀ j : Fin r, condJ j (fun i => A i j)) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun A _ => ?_
      have hiff : (∀ p ∈ I, A p.1 p.2 = α p) ↔ ∀ j : Fin r, condJ j (fun i => A i j) := by
        constructor
        · intro h j i hij; exact h (i, j) hij
        · intro h p hp; exact h p.2 p.1 hp
      by_cases h1 : ∀ p ∈ I, A p.1 p.2 = α p
      · simp only [eq_true h1, eq_true (hiff.mp h1), ite_true]
      · simp only [eq_false h1, eq_false (mt hiff.mpr h1), ite_false]
    rw [hr]
    convert probEvent_unif_mat_forall_cols m r condJ
  have hboth_eq :
      probEvent (unifProbDist (Fin m → Fin r → Bool))
          (fun A => (∀ p ∈ I, A p.1 p.2 = α p) ∧ tribesBool m r A = false) =
        ∏ j : Fin r, probEvent (unifProbDist (Fin m → Bool)) (condAndFail j) := by
    have hr :
        probEvent (unifProbDist (Fin m → Fin r → Bool))
            (fun A => (∀ p ∈ I, A p.1 p.2 = α p) ∧ tribesBool m r A = false) =
          probEvent (unifProbDist (Fin m → Fin r → Bool))
            (fun A => ∀ j : Fin r, condAndFail j (fun i => A i j)) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun A _ => ?_
      have hiff : ((∀ p ∈ I, A p.1 p.2 = α p) ∧ tribesBool m r A = false) ↔
          ∀ j : Fin r, condAndFail j (fun i => A i j) := by
        constructor
        · rintro ⟨h1, h2⟩ j
          have hf : ∀ j' : Fin r, ∃ i : Fin m, A i j' = false := by
            simpa [tribesBool] using h2
          exact ⟨fun i hij => h1 (i, j) hij, hf j⟩
        · intro h
          refine ⟨fun p hp => (h p.2).1 p.1 hp, ?_⟩
          simp [tribesBool]
          intro j
          exact (h j).2
      by_cases h1 : (∀ p ∈ I, A p.1 p.2 = α p) ∧ tribesBool m r A = false
      · simp only [eq_true h1, eq_true (hiff.mp h1), ite_true]
      · simp only [eq_false h1, eq_false (mt hiff.mpr h1), ite_false]
    rw [hr]
    convert probEvent_unif_mat_forall_cols m r condAndFail
  have hfail1 : probEvent (unifProbDist (Fin m → Bool)) (fun col => ∃ i : Fin m, col i = false) =
      1 - (1 / 2 : ℝ) ^ m := by
    have h := tribesBool_false_prob m 1
    let e1 : (Fin m → Fin 1 → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun A i => A i 0
        invFun := fun col i _ => col i
        left_inv := fun A => by funext i j; rw [Fin.eq_zero j]
        right_inv := fun _ => rfl }
    have hm1 : mapProbDist e1 (unifProbDist (Fin m → Fin 1 → Bool)) = unifProbDist (Fin m → Bool) :=
      mapProbDist_equiv_unif e1
    have hev : probEvent (unifProbDist (Fin m → Bool)) (fun col => ∃ i : Fin m, col i = false) =
        probEvent (unifProbDist (Fin m → Fin 1 → Bool)) (fun A => tribesBool m 1 A = false) := by
      rw [← hm1, probEvent_mapProbDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun A _ => ?_
      have hiff : (∃ i : Fin m, e1 A i = false) ↔ tribesBool m 1 A = false := by
        simp [e1, tribesBool]
      by_cases h1 : ∃ i : Fin m, e1 A i = false
      · simp only [eq_true h1, eq_true (hiff.mp h1), ite_true]
      · simp only [eq_false h1, eq_false (mt hiff.mpr h1), ite_false]
    rw [hev, h, pow_one]
  have hsplit_both :
      (∏ j : Fin r, probEvent (unifProbDist (Fin m → Bool)) (condAndFail j)) =
        (∏ j ∈ freeCols, probEvent (unifProbDist (Fin m → Bool)) (condAndFail j)) *
          (∏ j ∈ Finset.univ \ freeCols, probEvent (unifProbDist (Fin m → Bool)) (condAndFail j)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r => j ∈ freeCols)]
    congr 1
    · congr 1; ext j; simp
    · congr 1; ext j; simp
  have hsplit_cond :
      (∏ j : Fin r, probEvent (unifProbDist (Fin m → Bool)) (condJ j)) =
        (∏ j ∈ freeCols, probEvent (unifProbDist (Fin m → Bool)) (condJ j)) *
          (∏ j ∈ Finset.univ \ freeCols, probEvent (unifProbDist (Fin m → Bool)) (condJ j)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r => j ∈ freeCols)]
    congr 1
    · congr 1; ext j; simp
    · congr 1; ext j; simp
  have hfree_both :
      (∏ j ∈ freeCols, probEvent (unifProbDist (Fin m → Bool)) (condAndFail j)) =
        (1 - (1 / 2 : ℝ) ^ m) ^ freeCols.card := by
    have hpt : ∀ j ∈ freeCols,
        probEvent (unifProbDist (Fin m → Bool)) (condAndFail j) = 1 - (1 / 2 : ℝ) ^ m := by
      intro j hj
      have hj' : ∀ i : Fin m, (i, j) ∉ I := (Finset.mem_filter.mp hj).2
      have heq : probEvent (unifProbDist (Fin m → Bool)) (condAndFail j) =
          probEvent (unifProbDist (Fin m → Bool)) (fun col => ∃ i : Fin m, col i = false) := by
        unfold probEvent
        refine Finset.sum_congr rfl fun col _ => ?_
        have htriv : condJ j col := fun i hij => absurd hij (hj' i)
        have hiff : condAndFail j col ↔ ∃ i : Fin m, col i = false := by
          simp [condAndFail, htriv]
        by_cases h1 : condAndFail j col
        · simp only [eq_true h1, eq_true (hiff.mp h1), ite_true]
        · simp only [eq_false h1, eq_false (mt hiff.mpr h1), ite_false]
      rw [heq, hfail1]
    rw [Finset.prod_congr rfl hpt, Finset.prod_const]
  have hfree_cond :
      (∏ j ∈ freeCols, probEvent (unifProbDist (Fin m → Bool)) (condJ j)) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hj' : ∀ i : Fin m, (i, j) ∉ I := (Finset.mem_filter.mp hj).2
    unfold probEvent
    have hsum1 : (∑ col : Fin m → Bool, if condJ j col then (unifProbDist (Fin m → Bool)).p col else 0) =
        ∑ col : Fin m → Bool, (unifProbDist (Fin m → Bool)).p col := by
      refine Finset.sum_congr rfl fun col _ => ?_
      have htriv : condJ j col := fun i hij => absurd hij (hj' i)
      simp only [eq_true htriv, ite_true]
    rw [hsum1, (unifProbDist (Fin m → Bool)).sum_one]
  have hnonfree_le :
      (∏ j ∈ Finset.univ \ freeCols, probEvent (unifProbDist (Fin m → Bool)) (condAndFail j)) ≤
        ∏ j ∈ Finset.univ \ freeCols, probEvent (unifProbDist (Fin m → Bool)) (condJ j) :=
    prod_le_prod_nonneg (Finset.univ \ freeCols)
      (fun j => probEvent (unifProbDist (Fin m → Bool)) (condAndFail j))
      (fun j => probEvent (unifProbDist (Fin m → Bool)) (condJ j))
      (fun j _ => probEvent_nonneg _ _)
      (fun j _ => probEvent_mono _ fun _ hc => hc.1)
  have hcard_ge : r - min r I.card ≤ freeCols.card := by
    have hsub : Finset.univ \ (I.image Prod.snd) ⊆ freeCols := by
      intro j hj
      rw [Finset.mem_sdiff] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun i hij => hj.2 ?_⟩
      exact Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
    have hcard_im : (I.image Prod.snd).card ≤ I.card := Finset.card_image_le
    have hcard_sdiff : r - (I.image Prod.snd).card ≤ (Finset.univ \ (I.image Prod.snd)).card := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin r)) (I.image Prod.snd)
      have hle : (Finset.univ ∩ I.image Prod.snd).card ≤ (I.image Prod.snd).card :=
        Finset.card_le_card Finset.inter_subset_right
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hle_fc := Finset.card_le_card hsub
    omega
  have hpow_mono : (1 - (1 / 2 : ℝ) ^ m) ^ freeCols.card ≤
      (1 - (1 / 2 : ℝ) ^ m) ^ (r - min r I.card) := by
    have hx0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ m := by
      have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hx1 : 1 - (1 / 2 : ℝ) ^ m ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      linarith
    exact pow_le_pow_of_le_one hx0 hx1 hcard_ge
  rw [hboth_eq, hcond_eq, hsplit_both, hsplit_cond, hfree_both, hfree_cond, one_mul]
  have hpow_nn : 0 ≤ (1 - (1 / 2 : ℝ) ^ m) ^ freeCols.card := by
    have hx0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ m := by
      have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    exact pow_nonneg hx0 _
  have hrest_nn : 0 ≤ ∏ j ∈ Finset.univ \ freeCols, probEvent (unifProbDist (Fin m → Bool)) (condJ j) :=
    Finset.prod_nonneg fun _ _ => probEvent_nonneg _ _
  calc
    (1 - (1 / 2 : ℝ) ^ m) ^ freeCols.card *
        ∏ j ∈ Finset.univ \ freeCols, probEvent (unifProbDist (Fin m → Bool)) (condAndFail j)
        ≤ (1 - (1 / 2 : ℝ) ^ m) ^ freeCols.card *
            ∏ j ∈ Finset.univ \ freeCols, probEvent (unifProbDist (Fin m → Bool)) (condJ j) :=
          mul_le_mul_of_nonneg_left hnonfree_le hpow_nn
    _ ≤ (1 - (1 / 2 : ℝ) ^ m) ^ (r - min r I.card) *
          ∏ j ∈ Finset.univ \ freeCols, probEvent (unifProbDist (Fin m → Bool)) (condJ j) :=
          mul_le_mul_of_nonneg_right hpow_mono hrest_nn

end TribesAndCols

/-! ## Section 2: Construction, Odd-`m` Repair (`[AGGM25-E1]`), & Constructive `O(log² n)`-DNF (`Claim 4`) -/

section ConstructionAndClaim4

/-- Explicit equivalence `(Fin m → Bool) ≃ Fin (2 ^ m)` via recursive binary product splitting. -/
def bitAddrEquiv : (m : ℕ) → (Fin m → Bool) ≃ Fin (2 ^ m)
  | 0 =>
      { toFun := fun _ => 0
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun f => by funext i; exact Fin.elim0 i
        right_inv := fun k => (Fin.eq_zero k).symm }
  | m + 1 =>
      let headEquiv : Bool ≃ Fin 2 :=
        { toFun := fun b => if b then 1 else 0
          invFun := fun k => k.val == 1
          left_inv := fun b => by cases b <;> rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      let tailEquiv := bitAddrEquiv m
      let pairEquiv : Bool × (Fin m → Bool) ≃ Fin 2 × Fin (2 ^ m) :=
        Equiv.prodCongr headEquiv tailEquiv
      let splitVec : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun v => (v 0, fun i => v i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun v => by funext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      let prodEquiv : Fin 2 × Fin (2 ^ m) ≃ Fin (2 * 2 ^ m) := finProdFinEquiv
      let castEquiv : Fin (2 * 2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
        finCongr (by rw [pow_succ'])
      splitVec.trans (pairEquiv.trans (prodEquiv.trans castEquiv))

/-- Total input bit-length `m * (m * r) + 2 ^ m` for the AGGM '25 construction. -/
def aggmSize (m r : ℕ) : ℕ :=
  m * (m * r) + 2 ^ m

/-- Structured AGGM '25 input `(A_1, ..., A_m, p)` with `m` `m × r` matrices and table `p`. -/
abbrev AGGMInput (m r : ℕ) :=
  (Fin m → Fin m → Fin r → Bool) × ((Fin m → Bool) → Bool)

/-- Flattening bijection `(Fin m → Fin m → Fin r → Bool) ≃ (Fin (m * (m * r)) → Bool)`. -/
def matTupleEquiv (m r : ℕ) :
    (Fin m → Fin m → Fin r → Bool) ≃ (Fin (m * (m * r)) → Bool) where
  toFun A u :=
    let p1 := finProdFinEquiv.symm u
    let p2 := finProdFinEquiv.symm p1.2
    A p1.1 p2.1 p2.2
  invFun v i k j := v (finProdFinEquiv (i, finProdFinEquiv (k, j)))
  left_inv A := by
    funext i k j
    simp only [finProdFinEquiv.symm_apply_apply]
  right_inv v := by
    funext u
    have h2 : finProdFinEquiv ((finProdFinEquiv.symm u).1,
        finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm u).2)) = u := by
      rw [finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]
    exact congrArg v h2

/-- Flattening bijection `((Fin m → Bool) → Bool) ≃ (Fin (2 ^ m) → Bool)`. -/
def ptrTableEquiv (m : ℕ) : ((Fin m → Bool) → Bool) ≃ (Fin (2 ^ m) → Bool) where
  toFun p k := p ((bitAddrEquiv m).symm k)
  invFun v a := v (bitAddrEquiv m a)
  left_inv p := by
    funext a
    exact congrArg p ((bitAddrEquiv m).symm_apply_apply a)
  right_inv v := by
    funext k
    exact congrArg v ((bitAddrEquiv m).apply_symm_apply k)

/-- Explicit bijection `AGGMInput m r ≃ (Fin (aggmSize m r) → Bool)`. -/
def aggmInputEquiv (m r : ℕ) :
    AGGMInput m r ≃ (Fin (aggmSize m r) → Bool) :=
  (Equiv.prodCongr (matTupleEquiv m r) (ptrTableEquiv m)).trans
    (padBitsEquiv (m * (m * r)) (2 ^ m))

/-- Index in `Fin (aggmSize m r)` corresponding to matrix entry `A i k j`. -/
def matCoordIdx (m r : ℕ) (i k : Fin m) (j : Fin r) : Fin (aggmSize m r) :=
  let u : Fin (m * (m * r)) := finProdFinEquiv (i, finProdFinEquiv (k, j))
  ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩

/-- Index in `Fin (aggmSize m r)` corresponding to pointer bit `p a`. -/
def ptrCoordIdx (m r : ℕ) (a : Fin m → Bool) : Fin (aggmSize m r) :=
  ⟨m * (m * r) + (bitAddrEquiv m a).val, by
    have hlt := (bitAddrEquiv m a).isLt
    unfold aggmSize
    omega⟩

/-- Coordinate recovery: reading `aggmInputEquiv m r (A, p)` at `matCoordIdx` yields `A i k j`. -/
@[simp]
theorem aggmInputEquiv_matCoordIdx (m r : ℕ) (A : Fin m → Fin m → Fin r → Bool)
    (p : (Fin m → Bool) → Bool) (i k : Fin m) (j : Fin r) :
    aggmInputEquiv m r (A, p) (matCoordIdx m r i k j) = A i k j := by
  let u := finProdFinEquiv (i, finProdFinEquiv (k, j))
  change (if h : u.val < m * (m * r) then matTupleEquiv m r A ⟨u.val, h⟩
      else ptrTableEquiv m p ⟨u.val - m * (m * r),
        by have := u.isLt; omega⟩) = A i k j
  split_ifs with h
  · have hu' : (⟨u.val, h⟩ : Fin (m * (m * r))) = u := Fin.ext rfl
    rw [hu']
    dsimp only [matTupleEquiv, Equiv.coe_fn_mk, u]
    simp only [finProdFinEquiv.symm_apply_apply]
  · exact absurd u.isLt h

/-- Coordinate recovery: reading `aggmInputEquiv m r (A, p)` at `ptrCoordIdx` yields `p a`. -/
@[simp]
theorem aggmInputEquiv_ptrCoordIdx (m r : ℕ) (A : Fin m → Fin m → Fin r → Bool)
    (p : (Fin m → Bool) → Bool) (a : Fin m → Bool) :
    aggmInputEquiv m r (A, p) (ptrCoordIdx m r a) = p a := by
  let idx := m * (m * r) + (bitAddrEquiv m a).val
  change (if h : idx < m * (m * r) then matTupleEquiv m r A ⟨idx, h⟩
      else ptrTableEquiv m p ⟨idx - m * (m * r),
        by have := (bitAddrEquiv m a).isLt; omega⟩) = p a
  split_ifs with h
  · omega
  · have heq : (⟨idx - m * (m * r),
        by have := (bitAddrEquiv m a).isLt; omega⟩ : Fin (2 ^ m)) = bitAddrEquiv m a :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [heq]
    dsimp only [ptrTableEquiv, Equiv.coe_fn_mk]
    exact congrArg p ((bitAddrEquiv m).symm_apply_apply a)

/-- Inverse-coordinate recovery for `aggmInputEquiv`. -/
theorem aggmInputEquiv_symm_eq (m r : ℕ) (x : Fin (aggmSize m r) → Bool) :
    (aggmInputEquiv m r).symm x =
      (fun i k j => x (matCoordIdx m r i k j), fun a => x (ptrCoordIdx m r a)) := by
  apply (aggmInputEquiv m r).injective
  rw [(aggmInputEquiv m r).apply_symm_apply x]
  funext u
  by_cases hu : u.val < m * (m * r)
  · have hm : u = matCoordIdx m r
        (finProdFinEquiv.symm ⟨u.val, hu⟩).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm ⟨u.val, hu⟩).2).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm ⟨u.val, hu⟩).2).2 := by
      ext
      simp only [matCoordIdx, finProdFinEquiv.apply_symm_apply]
    conv_rhs => rw [hm]
    rw [aggmInputEquiv_matCoordIdx, ← hm]
  · have hu_lt : u.val < m * (m * r) + 2 ^ m := u.isLt
    let a := (bitAddrEquiv m).symm ⟨u.val - m * (m * r), by omega⟩
    have hp : u = ptrCoordIdx m r a := by
      ext
      simp only [ptrCoordIdx, a, Equiv.apply_symm_apply]
      omega
    conv_rhs => rw [hp]
    rw [aggmInputEquiv_ptrCoordIdx, ← hp]

/-- Injectivity of `matCoordIdx`: distinct triples `(i, k, j)` map to distinct bit indices. -/
theorem matCoordIdx_injective (m r : ℕ) :
    Function.Injective (fun p : Fin m × Fin m × Fin r => matCoordIdx m r p.1 p.2.1 p.2.2) := by
  rintro ⟨i₁, k₁, j₁⟩ ⟨i₂, k₂, j₂⟩ h
  dsimp only at h
  have hval : (finProdFinEquiv (i₁, finProdFinEquiv (k₁, j₁))).val =
      (finProdFinEquiv (i₂, finProdFinEquiv (k₂, j₂))).val := by
    simpa [matCoordIdx] using congrArg Fin.val h
  have heq := finProdFinEquiv.injective (Fin.ext hval)
  have hi : i₁ = i₂ := congrArg Prod.fst heq
  have hkj := finProdFinEquiv.injective (congrArg Prod.snd heq)
  subst hi
  have hk : k₁ = k₂ := congrArg Prod.fst hkj
  have hj : j₁ = j₂ := congrArg Prod.snd hkj
  subst hk; subst hj; rfl

/-- Disjointness of matrix indices from pointer indices. -/
theorem matCoordIdx_ne_ptrCoordIdx (m r : ℕ) (i k : Fin m) (j : Fin r) (a : Fin m → Bool) :
    matCoordIdx m r i k j ≠ ptrCoordIdx m r a := by
  intro h
  have h1 : (matCoordIdx m r i k j).val < m * (m * r) :=
    (finProdFinEquiv (i, finProdFinEquiv (k, j))).isLt
  have h2 : m * (m * r) ≤ (ptrCoordIdx m r a).val := Nat.le_add_right _ _
  have hv := congrArg Fin.val h
  omega

/-- Injectivity of `ptrCoordIdx`: distinct addresses map to distinct pointer coordinates. -/
theorem ptrCoordIdx_injective (m r : ℕ) :
    Function.Injective (ptrCoordIdx m r) := by
  intro a₁ a₂ h
  have hv : (ptrCoordIdx m r a₁).val = (ptrCoordIdx m r a₂).val := congrArg Fin.val h
  dsimp only [ptrCoordIdx] at hv
  exact (bitAddrEquiv m).injective (Fin.ext (by omega))

/-- Hamming weight `|{ i : Fin m | a i = true }|` of a Boolean vector. -/
def hammingWeight {m : ℕ} (a : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m => a i = true).card

/-- `hammingWeight a ≤ m`. -/
theorem hammingWeight_le {m : ℕ} (a : Fin m → Bool) : hammingWeight a ≤ m := by
  unfold hammingWeight
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Uniform probability `Pr_{a ~ {0,1}^n}[|a| = k] = C(n, k) / 2^n`. -/
theorem unif_hammingWeight_prob (n k : ℕ) :
    probEvent (unifProbDist (Fin n → Bool)) (fun a => hammingWeight a = k) =
      (Nat.choose n k : ℝ) / (2 ^ n : ℝ) := by
  unfold probEvent unifProbDist
  have hcard_fn : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hsum :
      (∑ a : Fin n → Bool, if hammingWeight a = k then ((Fintype.card (Fin n → Bool) : ℝ))⁻¹ else 0) =
        ((Finset.univ.filter fun a : Fin n → Bool => hammingWeight a = k).card : ℝ) *
          ((2 ^ n : ℝ))⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_fn]
    push_cast; rfl
  let e : { a : Fin n → Bool // hammingWeight a = k } ≃
      { S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k } :=
    { toFun := fun ⟨a, ha⟩ =>
        ⟨Finset.univ.filter (fun i => a i = true),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ha⟩⟩
      invFun := fun ⟨S, hS⟩ =>
        ⟨fun i => decide (i ∈ S), by
          unfold hammingWeight
          convert (Finset.mem_powersetCard.mp hS).2 using 2
          ext i; simp⟩
      left_inv := fun ⟨a, ha⟩ => by
        ext i; simp
      right_inv := fun ⟨S, hS⟩ => by
        ext i; simp }
  have hcount : (Finset.univ.filter fun a : Fin n → Bool => hammingWeight a = k).card =
      Nat.choose n k := by
    have h1 : Fintype.card { a : Fin n → Bool // hammingWeight a = k } = Nat.choose n k := by
      have h2 := Fintype.card_congr e
      simpa [Fintype.card_coe, Finset.card_powersetCard] using h2
    rwa [Fintype.card_subtype] at h1
  rw [hsum, hcount, div_eq_mul_inv]

/-- **`[AGGM25-E1]` Odd-`m` Parity Obstruction:**
When `m` is odd (`m % 2 = 1`), no Boolean vector `a : Fin m → Bool` can satisfy `2 * |a| = m`. -/
theorem odd_m_no_half_weight {m : ℕ} (hm : m % 2 = 1) (a : Fin m → Bool) :
    2 * hammingWeight a ≠ m := by
  omega

/-- Generic Definition 5 distribution parameterized by arbitrary `m` (using `2 * |a| = m`). -/
noncomputable def aggmDistGen (m : ℕ) :
    ProbDist (Fin (aggmSize m (tribesCols m)) → Bool) :=
  mapProbDist
    (fun Ap : AGGMInput m (tribesCols m) =>
      let a : Fin m → Bool := fun i => tribesBool m (tribesCols m) (Ap.1 i)
      let p' := if 2 * hammingWeight a = m then Function.update Ap.2 a true else Ap.2
      aggmInputEquiv m (tribesCols m) (Ap.1, p'))
    (unifProbDist (AGGMInput m (tribesCols m)))

/-- For every odd `m`, `aggmDistGen m` is identically uniform (advantage `= 0`, `[AGGM25-E1]`). -/
theorem aggmDistGen_odd_eq_unif {m : ℕ} (hm : m % 2 = 1) :
    aggmDistGen m = unifProbDist (Fin (aggmSize m (tribesCols m)) → Bool) := by
  have hfun :
      (fun Ap : AGGMInput m (tribesCols m) =>
        let a : Fin m → Bool := fun i => tribesBool m (tribesCols m) (Ap.1 i)
        let p' := if 2 * hammingWeight a = m then Function.update Ap.2 a true else Ap.2
        aggmInputEquiv m (tribesCols m) (Ap.1, p')) =
        aggmInputEquiv m (tribesCols m) := by
    funext Ap
    have hne := odd_m_no_half_weight hm (fun i => tribesBool m (tribesCols m) (Ap.1 i))
    simp [hne]
  unfold aggmDistGen
  rw [hfun, mapProbDist_equiv_unif]

/-- Concrete `[AGGM25-E1]` counterexample at `m = 3`: the odd-`m` AGGM distribution equals
uniform and therefore achieves `0` distinguishing advantage against *every* Boolean distinguisher. -/
theorem aggm25_odd_m_trivial_witness :
    aggmDistGen 3 = unifProbDist (Fin (aggmSize 3 (tribesCols 3)) → Bool) ∧
      ∀ g : (Fin (aggmSize 3 (tribesCols 3)) → Bool) → Bool,
        probEvent (aggmDistGen 3) (fun x => g x = true) -
          probEvent (unifProbDist (Fin (aggmSize 3 (tribesCols 3)) → Bool)) (fun u => g u = true) = 0 := by
  have heq := aggmDistGen_odd_eq_unif (m := 3) (by decide)
  exact ⟨heq, fun g => by rw [heq, sub_self]⟩

/-- Monotone address function `mAddr : {0,1}^{2h} × {0,1}^{2^{2h}} → {0,1}` (`§2.1`). -/
def mAddr (h : ℕ) (a : Fin (2 * h) → Bool) (p : (Fin (2 * h) → Bool) → Bool) : Bool :=
  if hammingWeight a < h then false
  else if hammingWeight a = h then p a
  else true

/-- Target AGGM '25 random-DNF distinguishing function `f(A₁, ..., A_{2h}, p)` for even `m = 2h`. -/
noncomputable def aggmF (h : ℕ) (x : Fin (aggmSize (2 * h) (tribesCols (2 * h))) → Bool) : Bool :=
  let Ap := (aggmInputEquiv (2 * h) (tribesCols (2 * h))).symm x
  mAddr h (fun i => tribesBool (2 * h) (tribesCols (2 * h)) (Ap.1 i)) Ap.2

/-- Computable enumeration of all Boolean vectors `Fin n → Bool`. -/
def allVecs : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 =>
      (allVecs n).map (Fin.cons false) ++ (allVecs n).map (Fin.cons true)

/-- Every `v : Fin n → Bool` lies in `allVecs n`. -/
theorem mem_allVecs : ∀ {n : ℕ} (v : Fin n → Bool), v ∈ allVecs n
  | 0, v => by
      have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
      simp [allVecs, hv]
  | n + 1, v => by
      let tail : Fin n → Bool := fun i => v i.succ
      have htail : tail ∈ allVecs n := mem_allVecs tail
      have hv_eq : v = Fin.cons (v 0) tail := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rw [hv_eq, allVecs, List.mem_append]
      cases h0 : v 0
      · left; exact List.mem_map.mpr ⟨tail, htail, rfl⟩
      · right; exact List.mem_map.mpr ⟨tail, htail, rfl⟩

/-- Computable enumeration of all length-`k` sublists of `xs`. -/
def sublistsOfLen {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (sublistsOfLen k xs).map (x :: ·) ++ sublistsOfLen (k + 1) xs

/-- Every list in `sublistsOfLen k xs` has length `k` and is a sublist of `xs`. -/
theorem sublistsOfLen_spec {α : Type*} :
    ∀ (k : ℕ) (xs l : List α), l ∈ sublistsOfLen k xs → l.length = k ∧ l.Sublist xs
  | 0, _, l, hl => by
      simp [sublistsOfLen] at hl
      subst hl; exact ⟨rfl, List.nil_sublist _⟩
  | _ + 1, [], _, hl => by simp [sublistsOfLen] at hl
  | k + 1, x :: xs, l, hl => by
      simp only [sublistsOfLen, List.mem_append, List.mem_map] at hl
      rcases hl with ⟨l', hl', rfl⟩ | hl
      · obtain ⟨hlen, hsub⟩ := sublistsOfLen_spec k xs l' hl'
        exact ⟨by simp [hlen], List.Sublist.cons_cons x hsub⟩
      · obtain ⟨hlen, hsub⟩ := sublistsOfLen_spec (k + 1) xs l hl
        exact ⟨hlen, List.Sublist.cons x hsub⟩

/-- Any sublist of `xs` of length `k` appears in `sublistsOfLen k xs`. -/
theorem mem_sublistsOfLen_of_sublist {α : Type*} :
    ∀ {k : ℕ} {l xs : List α}, l.Sublist xs → l.length = k → l ∈ sublistsOfLen k xs
  | 0, [], _, _, _ => by simp [sublistsOfLen]
  | 0, _ :: _, _, _, hlen => by simp at hlen
  | _ + 1, _, [], hsub, hlen => by
      cases hsub
      simp at hlen
  | k + 1, l, x :: xs, hsub, hlen => by
      cases hsub with
      | cons _ hsub' =>
          simp only [sublistsOfLen, List.mem_append]
          right
          exact mem_sublistsOfLen_of_sublist hsub' hlen
      | cons_cons _ hsub' =>
          simp only [sublistsOfLen, List.mem_append, List.mem_map]
          left
          refine ⟨_, mem_sublistsOfLen_of_sublist hsub' (by simp at hlen; omega), rfl⟩

/-- Conjunction of positive literals asserting column `j` of matrix `i` is all `true`. -/
def colTerm (m r : ℕ) (i : Fin m) (j : Fin r) : Term (aggmSize m r) :=
  (List.finRange m).map fun k => ⟨matCoordIdx m r i k j, true⟩

/-- Every literal in `colTerm m r i j` is positive (`pos = true`), and its length is `m`. -/
theorem colTerm_spec (m r : ℕ) (i : Fin m) (j : Fin r) (x : Fin (aggmSize m r) → Bool) :
    (colTerm m r i j).length = m ∧
      (∀ l ∈ colTerm m r i j, l.pos = true) ∧
      ((colTerm m r i j).eval x = true ↔ ∀ k : Fin m, x (matCoordIdx m r i k j) = true) := by
  refine ⟨by simp [colTerm], ?_, ?_⟩
  · intro l hl
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
    rfl
  · simp [colTerm, Term.eval, Lit.eval]

/-- Cartesian product of witness-column terms across a list `H` of `Tribes` instances. -/
def colChoices (m r : ℕ) : List (Fin m) → List (Term (aggmSize m r))
  | [] => [[]]
  | i :: rest =>
      (List.finRange r).flatMap fun j => (colChoices m r rest).map fun t => colTerm m r i j ++ t

/-- Length, positivity, and exact evaluation characterization of `colChoices m r H`. -/
theorem colChoices_spec (m r : ℕ) :
    ∀ (H : List (Fin m)) (x : Fin (aggmSize m r) → Bool),
      (∀ t ∈ colChoices m r H, t.length = H.length * m ∧ ∀ l ∈ t, l.pos = true) ∧
      ((∃ t ∈ colChoices m r H, t.eval x = true) ↔
        ∀ i ∈ H, ∃ j : Fin r, ∀ k : Fin m, x (matCoordIdx m r i k j) = true)
  | [], x => by
      refine ⟨fun t ht => ?_, ?_⟩
      · simp [colChoices] at ht; subst ht; simp
      · simp [colChoices, Term.eval]
  | i :: rest, x => by
      have ih := colChoices_spec m r rest x
      refine ⟨fun t ht => ?_, ?_⟩
      · simp only [colChoices, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at ht
        obtain ⟨j, t', ht', rfl⟩ := ht
        obtain ⟨hlen', hpos'⟩ := ih.1 t' ht'
        have hc := (colTerm_spec m r i j x)
        refine ⟨?_, ?_⟩
        · rw [List.length_append, hc.1, hlen', List.length_cons]
          ring
        · intro l hl
          rcases List.mem_append.mp hl with h1 | h2
          · exact hc.2.1 l h1
          · exact hpos' l h2
      · constructor
        · rintro ⟨t, ht, hev⟩ i' hi'
          simp only [colChoices, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at ht
          obtain ⟨j, t', ht', rfl⟩ := ht
          have hev_app : (colTerm m r i j).eval x = true ∧ t'.eval x = true := by
            simpa [Term.eval] using hev
          rcases List.mem_cons.mp hi' with rfl | hrest
          · exact ⟨j, (colTerm_spec m r i' j x).2.2.mp hev_app.1⟩
          · exact ih.2.mp ⟨t', ht', hev_app.2⟩ i' hrest
        · intro hall
          obtain ⟨j, hj⟩ := hall i (List.mem_cons_self)
          obtain ⟨t', ht', ht'_ev⟩ := ih.2.mpr fun i' hi' => hall i' (List.mem_cons_of_mem _ hi')
          refine ⟨colTerm m r i j ++ t', ?_, ?_⟩
          · simp only [colChoices, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
            exact ⟨j, t', ht', rfl⟩
          · have h1 := (colTerm_spec m r i j x).2.2.mpr hj
            simpa [Term.eval] using And.intro h1 ht'_ev

/-- **Constructive `O(log² n)`-Width Monotone DNF (`Claim 4`):**
Encodes `aggmF h` using only positive literals and width `≤ (h + 1) * (2 * h) + 1`. -/
noncomputable def aggmDNF (h : ℕ) :
    DNF (aggmSize (2 * h) (tribesCols (2 * h))) :=
  let m := 2 * h
  let r := tribesCols m
  let gtTerms := (sublistsOfLen (h + 1) (List.finRange m)).flatMap (colChoices m r)
  let eqTerms := ((allVecs m).filter (fun a => decide (hammingWeight a = h))).flatMap fun a =>
    let H := (List.finRange m).filter (fun i => a i)
    (colChoices m r H).map fun t => ⟨ptrCoordIdx m r a, true⟩ :: t
  gtTerms ++ eqTerms

/-- **Claim 4 (`aggmDNF_spec`):**
For every `h ≥ 1`, `aggmDNF h` computes `aggmF h` identically, has width at most
`(h + 1) * (2 * h) + 1` (hence `≤ 4 * h^2 + 1`), and uses strictly positive literals. -/
theorem aggmDNF_spec {h : ℕ} (hh : 1 ≤ h) :
    (∀ x, (aggmDNF h).eval x = aggmF h x) ∧
      (aggmDNF h).hasWidth ((h + 1) * (2 * h) + 1) ∧
      ∀ T ∈ aggmDNF h, ∀ l ∈ T, l.pos = true := by
  set m := 2 * h
  set r := tribesCols m
  have hwidth_pos : (aggmDNF h).hasWidth ((h + 1) * m + 1) ∧
      ∀ T ∈ aggmDNF h, ∀ l ∈ T, l.pos = true := by
    have h1 : ∀ T ∈ aggmDNF h, T.length ≤ (h + 1) * m + 1 ∧ ∀ l ∈ T, l.pos = true := by
      intro T hT
      unfold aggmDNF at hT
      dsimp only at hT
      rcases List.mem_append.mp hT with hgt | heq
      · simp only [List.mem_flatMap] at hgt
        obtain ⟨H, hH, hTc⟩ := hgt
        have hHlen := (sublistsOfLen_spec (h + 1) (List.finRange m) H hH).1
        obtain ⟨hTlen, hTpos⟩ := (colChoices_spec m r H (fun _ => false)).1 T hTc
        exact ⟨by rw [hTlen, hHlen]; omega, hTpos⟩
      · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_map] at heq
        obtain ⟨a, ⟨_, ha_wt⟩, t, ht, rfl⟩ := heq
        set H := (List.finRange m).filter (fun i => a i)
        have hHlen : H.length = h := by
          have hnd : H.Nodup := (List.nodup_finRange m).filter _
          have hto : H.toFinset = Finset.univ.filter fun i : Fin m => a i = true := by
            ext i; simp [H]
          rw [← List.toFinset_card_of_nodup hnd, hto]
          exact ha_wt
        obtain ⟨htlen, htpos⟩ := (colChoices_spec m r H (fun _ => false)).1 t ht
        refine ⟨?_, ?_⟩
        · rw [List.length_cons, htlen, hHlen]
          have hm_pos : 1 ≤ m := by omega
          calc
            h * m + 1 ≤ h * m + m := Nat.add_le_add_left hm_pos (h * m)
            _ = (h + 1) * m := by ring
            _ ≤ (h + 1) * m + 1 := Nat.le_succ _
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · rfl
          · exact htpos l hl'
    exact ⟨fun T hT => (h1 T hT).1, fun T hT => (h1 T hT).2⟩
  refine ⟨?_, hwidth_pos.1, hwidth_pos.2⟩
  intro x
  set Ap := (aggmInputEquiv m r).symm x
  let a : Fin m → Bool := fun i => tribesBool m r (Ap.1 i)
  have hx_mat : ∀ i k : Fin m, ∀ j : Fin r, x (matCoordIdx m r i k j) = Ap.1 i k j := by
    intro i k j
    have hsym := aggmInputEquiv_symm_eq m r x
    have hfst : Ap.1 = fun i k j => x (matCoordIdx m r i k j) := congrArg Prod.fst hsym
    rw [hfst]
  have hx_ptr : ∀ a₀ : Fin m → Bool, x (ptrCoordIdx m r a₀) = Ap.2 a₀ := by
    intro a₀
    have hsym := aggmInputEquiv_symm_eq m r x
    have hsnd : Ap.2 = fun a₀ => x (ptrCoordIdx m r a₀) := congrArg Prod.snd hsym
    rw [hsnd]
  have hev_iff : (aggmDNF h).eval x = true ↔ aggmF h x = true := by
    constructor
    · intro hd
      unfold aggmDNF DNF.eval at hd
      simp only [List.any_eq_true] at hd
      obtain ⟨T, hT, hTev⟩ := hd
      rcases List.mem_append.mp hT with hgt | heq
      · simp only [List.mem_flatMap] at hgt
        obtain ⟨H, hH, hTc⟩ := hgt
        obtain ⟨hHlen, hHsub⟩ := sublistsOfLen_spec (h + 1) (List.finRange m) H hH
        have hHnd : H.Nodup := hHsub.nodup (List.nodup_finRange m)
        have hcols := (colChoices_spec m r H x).2.mp ⟨T, hTc, hTev⟩
        have hsub_fin : H.toFinset ⊆ Finset.univ.filter fun i : Fin m => a i = true := by
          intro i hi
          rw [List.mem_toFinset] at hi
          obtain ⟨j, hj⟩ := hcols i hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [a, tribesBool, decide_eq_true_eq]
          exact ⟨j, fun k => by rw [← hx_mat i k j]; exact hj k⟩
        have hwt : h + 1 ≤ hammingWeight a := by
          unfold hammingWeight
          calc
            h + 1 = H.length := hHlen.symm
            _ = H.toFinset.card := (List.toFinset_card_of_nodup hHnd).symm
            _ ≤ (Finset.univ.filter fun i : Fin m => a i = true).card :=
                Finset.card_le_card hsub_fin
        unfold aggmF mAddr
        change (if hammingWeight a < h then false else if hammingWeight a = h then Ap.2 a else true) = true
        split_ifs with hlt heq'
        · omega
        · omega
        · rfl
      · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_map] at heq
        obtain ⟨a₀, ⟨_, ha₀_wt⟩, t, ht, rfl⟩ := heq
        set H := (List.finRange m).filter (fun i => a₀ i)
        have hcons' : Lit.eval x ⟨ptrCoordIdx m r a₀, true⟩ = true ∧ Term.eval x t = true := by
          simpa [Term.eval] using hTev
        have hptr : Ap.2 a₀ = true := by
          rw [← hx_ptr a₀]
          simpa [Lit.eval] using hcons'.1
        have htev : Term.eval x t = true := hcons'.2
        have hcols := (colChoices_spec m r H x).2.mp ⟨t, ht, htev⟩
        have hsub_set : (Finset.univ.filter fun i : Fin m => a₀ i = true) ⊆
            Finset.univ.filter fun i : Fin m => a i = true := by
          intro i hi
          have ha₀i : a₀ i = true := (Finset.mem_filter.mp hi).2
          have hiH : i ∈ H := List.mem_filter.mpr ⟨List.mem_finRange i, ha₀i⟩
          obtain ⟨j, hj⟩ := hcols i hiH
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [a, tribesBool, decide_eq_true_eq]
          exact ⟨j, fun k => by rw [← hx_mat i k j]; exact hj k⟩
        have hwt_ge : h ≤ hammingWeight a := by
          rw [← ha₀_wt]
          exact Finset.card_le_card hsub_set
        unfold aggmF mAddr
        change (if hammingWeight a < h then false else if hammingWeight a = h then Ap.2 a else true) = true
        by_cases heq_wt : hammingWeight a = h
        · have hset_eq : (Finset.univ.filter fun i : Fin m => a₀ i = true) =
              Finset.univ.filter fun i : Fin m => a i = true :=
            Finset.eq_of_subset_of_card_le hsub_set (by
              change hammingWeight a ≤ hammingWeight a₀
              omega)
          have ha_eq : a = a₀ := by
            funext i
            have hm1 : i ∈ (Finset.univ.filter fun i => a i = true) ↔
                i ∈ (Finset.univ.filter fun i => a₀ i = true) := by rw [hset_eq]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1
            cases ha1 : a i <;> cases ha2 : a₀ i <;> simp_all
          split_ifs
          · omega
          · rw [ha_eq]; exact hptr
        · split_ifs
          · omega
          · rfl
    · intro hf
      unfold aggmF mAddr at hf
      change (if hammingWeight a < h then false else if hammingWeight a = h then Ap.2 a else true) = true at hf
      unfold aggmDNF DNF.eval
      simp only [List.any_eq_true]
      by_cases hlt : hammingWeight a < h
      · simp [hlt] at hf
      · by_cases heq_wt : hammingWeight a = h
        · simp [hlt, heq_wt] at hf
          set H := (List.finRange m).filter (fun i => a i)
          have hcols_sat : ∀ i ∈ H, ∃ j : Fin r, ∀ k : Fin m, x (matCoordIdx m r i k j) = true := by
            intro i hi
            have hai : a i = true := by simpa [H] using (List.mem_filter.mp hi).2
            simp only [a, tribesBool, decide_eq_true_eq] at hai
            obtain ⟨j, hj⟩ := hai
            exact ⟨j, fun k => by rw [hx_mat i k j]; exact hj k⟩
          obtain ⟨t, ht, htev⟩ := (colChoices_spec m r H x).2.mpr hcols_sat
          refine ⟨⟨ptrCoordIdx m r a, true⟩ :: t, List.mem_append_right _ ?_, ?_⟩
          · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_map]
            exact ⟨a, ⟨mem_allVecs a, heq_wt⟩, t, ht, rfl⟩
          · have hpt : Lit.eval x ⟨ptrCoordIdx m r a, true⟩ = true := by
              simp [Lit.eval, hx_ptr a, hf]
            simpa [Term.eval] using And.intro hpt htev
        · have hgt : h + 1 ≤ hammingWeight a := by omega
          set Hfull := (List.finRange m).filter (fun i => a i)
          have hHfull_len : Hfull.length = hammingWeight a := by
            have hnd : Hfull.Nodup := (List.nodup_finRange m).filter _
            have hto : Hfull.toFinset = Finset.univ.filter fun i : Fin m => a i = true := by
              ext i; simp [Hfull]
            rw [← List.toFinset_card_of_nodup hnd, hto]
            rfl
          let H := Hfull.take (h + 1)
          have hH_sub : H.Sublist (List.finRange m) :=
            (List.take_sublist _ _).trans (List.filter_sublist)
          have hH_len : H.length = h + 1 := by
            rw [List.length_take, hHfull_len, Nat.min_eq_left hgt]
          have hH_mem : H ∈ sublistsOfLen (h + 1) (List.finRange m) :=
            mem_sublistsOfLen_of_sublist hH_sub hH_len
          have hcols_sat : ∀ i ∈ H, ∃ j : Fin r, ∀ k : Fin m, x (matCoordIdx m r i k j) = true := by
            intro i hi
            have hi_full := (List.take_sublist (h + 1) Hfull).mem hi
            have hai : a i = true := by simpa [Hfull] using (List.mem_filter.mp hi_full).2
            simp only [a, tribesBool, decide_eq_true_eq] at hai
            obtain ⟨j, hj⟩ := hai
            exact ⟨j, fun k => by rw [hx_mat i k j]; exact hj k⟩
          obtain ⟨T, hT, hTev⟩ := (colChoices_spec m r H x).2.mpr hcols_sat
          refine ⟨T, List.mem_append_left _ ?_, hTev⟩
          exact List.mem_flatMap.mpr ⟨H, hH_mem, hT⟩
  cases h1 : (aggmDNF h).eval x <;> cases h2 : aggmF h x
  · rfl
  · exact absurd (hev_iff.mpr h2) (by simp [h1])
  · exact absurd (hev_iff.mp h1) (by simp [h2])
  · rfl

end ConstructionAndClaim4

/-! ## Section 3: Definition 5 Distribution, `Lemma 7`, Repaired `Lemma 8`, & `Lemma 6` -/

section DistributionAndLemmas

/-- **Definition 5 (`aggmDist h`):**
The non-uniform distribution for even block parameter `m = 2 * h`: samples matrices `A_i` and
pointer table `p` uniformly, then fixes `p_a := 1` whenever `|Tribes(A)| = h`. -/
noncomputable def aggmDist (h : ℕ) :
    ProbDist (Fin (aggmSize (2 * h) (tribesCols (2 * h))) → Bool) :=
  aggmDistGen (2 * h)

/-- Uniform restriction probability: for any finite index set `α`, subset `I : Finset α`, and
pattern `β : α → Bool`, `Pr_{p ~ {0,1}^α}[∀ i ∈ I, p i = β i] = 2^{-|I|}`. -/
theorem probEvent_unif_fun_restrict {α : Type*} [Fintype α] [DecidableEq α]
    (I : Finset α) (β : α → Bool) :
    probEvent (unifProbDist (α → Bool)) (fun p => ∀ i ∈ I, p i = β i) =
      (1 / 2 : ℝ) ^ I.card := by
  let splitEquiv : (α → Bool) ≃ ((x : { a : α // a ∈ I }) → Bool) ×
      ((y : { a : α // a ∉ I }) → Bool) :=
    { toFun := fun p => (fun x => p x.1, fun y => p y.1)
      invFun := fun fg a => if h : a ∈ I then fg.1 ⟨a, h⟩ else fg.2 ⟨a, h⟩
      left_inv := fun p => by
        funext a
        by_cases h : a ∈ I <;> simp [h]
      right_inv := fun ⟨f, g⟩ => by
        ext x
        · simp [x.2]
        · simp [x.2] }
  have hmap : mapProbDist splitEquiv (unifProbDist (α → Bool)) =
      prodJoint (unifProbDist ({ a : α // a ∈ I } → Bool))
        (unifProbDist ({ a : α // a ∉ I } → Bool)) := by
    rw [mapProbDist_equiv_unif splitEquiv, unifProbDist_prod_eq_prodJoint]
  let target : { a : α // a ∈ I } → Bool := fun x => β x.1
  have hev : probEvent (unifProbDist (α → Bool)) (fun p => ∀ i ∈ I, p i = β i) =
      probEvent (mapProbDist splitEquiv (unifProbDist (α → Bool)))
        (fun fg => fg.1 = target) := by
    rw [probEvent_mapProbDist]
    unfold probEvent
    refine Finset.sum_congr rfl fun p _ => ?_
    have hiff : (∀ i ∈ I, p i = β i) ↔ (splitEquiv p).1 = target := by
      constructor
      · intro h
        funext ⟨i, hi⟩
        exact h i hi
      · intro h i hi
        exact congrFun h ⟨i, hi⟩
    by_cases h1 : ∀ i ∈ I, p i = β i
    · simp only [eq_true h1, eq_true (hiff.mp h1), ite_true]
    · simp only [eq_false h1, eq_false (mt hiff.mpr h1), ite_false]
  rw [hev, hmap, ← probEvent_fstMargin _ (fun f => f = target), fstMargin_prodJoint]
  unfold probEvent unifProbDist
  rw [sum_ite_eq_single target]
  change ((Fintype.card ({ a : α // a ∈ I } → Bool) : ℝ))⁻¹ = (1 / 2 : ℝ) ^ I.card
  have hcard : Fintype.card ({ a : α // a ∈ I } → Bool) = 2 ^ I.card := by
    simp [Fintype.card_fun, Fintype.card_coe]
  rw [hcard]
  push_cast
  rw [one_div, inv_pow]

/-- For any single coordinate `a : α` and Boolean target `b`, `Pr_{p ~ {0,1}^α}[p a = b] = 1 / 2`. -/
theorem probEvent_unif_fun_eval_eq {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (b : Bool) :
    probEvent (unifProbDist (α → Bool)) (fun p => p a = b) = 1 / 2 := by
  have h := probEvent_unif_fun_restrict ({a} : Finset α) (fun _ => b)
  simpa using h

/-- Conditioning `unifProbDist (AGGMInput m r)` into outer matrix-tuple expectation and inner
uniform table expectation. -/
theorem probEvent_unif_aggmInput_prod {m r : ℕ}
    (E : (Fin m → Fin m → Fin r → Bool) → ((Fin m → Bool) → Bool) → Prop)
    [DecidablePred fun Ap : AGGMInput m r => E Ap.1 Ap.2]
    [∀ A, DecidablePred (E A)] :
    probEvent (unifProbDist (AGGMInput m r)) (fun Ap => E Ap.1 Ap.2) =
      ∑ A : Fin m → Fin m → Fin r → Bool,
        (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A *
          probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => E A p) := by
  rw [unifProbDist_prod_eq_prodJoint]
  unfold probEvent prodJoint
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : E A p
  · simp only [eq_true hp, ite_true]
  · simp only [eq_false hp, ite_false, mul_zero]

/-- Exact distinguishing identity: `Pr_{aggmDist h}[aggmF h = 1] - Pr_U[aggmF h = 1]` equals
`(1 / 2) * Pr_A[|Tribes(A)| = h]`. -/
theorem aggm25_advantage_eq_half_prob_halfWeight (h : ℕ) :
    probEvent (aggmDist h) (fun x => aggmF h x = true) -
        probEvent (unifProbDist (Fin (aggmSize (2 * h) (tribesCols (2 * h))) → Bool))
          (fun u => aggmF h u = true) =
      (1 / 2 : ℝ) * probEvent (unifProbDist (Fin (2 * h) → Fin (2 * h) → Fin (tribesCols (2 * h)) → Bool))
        (fun A => hammingWeight (fun i => tribesBool (2 * h) (tribesCols (2 * h)) (A i)) = h) := by
  set m := 2 * h
  set r := tribesCols m
  let distMap : AGGMInput m r → (Fin (aggmSize m r) → Bool) := fun Ap =>
    let a : Fin m → Bool := fun i => tribesBool m r (Ap.1 i)
    let p' := if 2 * hammingWeight a = m then Function.update Ap.2 a true else Ap.2
    aggmInputEquiv m r (Ap.1, p')
  have hD : probEvent (aggmDist h) (fun x => aggmF h x = true) =
      probEvent (unifProbDist (AGGMInput m r)) (fun Ap =>
        aggmF h (distMap Ap) = true) := by
    unfold aggmDist aggmDistGen
    exact probEvent_mapProbDist distMap (unifProbDist (AGGMInput m r)) (fun x => aggmF h x = true)
  have hU : probEvent (unifProbDist (Fin (aggmSize m r) → Bool)) (fun u => aggmF h u = true) =
      probEvent (unifProbDist (AGGMInput m r)) (fun Ap =>
        aggmF h (aggmInputEquiv m r Ap) = true) := by
    rw [← mapProbDist_equiv_unif (aggmInputEquiv m r)]
    exact probEvent_mapProbDist (aggmInputEquiv m r) (unifProbDist (AGGMInput m r))
      (fun x => aggmF h x = true)
  let evalD : (Fin m → Fin m → Fin r → Bool) → ((Fin m → Bool) → Bool) → Prop :=
    fun A p => mAddr h (fun i => tribesBool m r (A i))
      (if hammingWeight (fun i => tribesBool m r (A i)) = h then
        Function.update p (fun i => tribesBool m r (A i)) true else p) = true
  let evalU : (Fin m → Fin m → Fin r → Bool) → ((Fin m → Bool) → Bool) → Prop :=
    fun A p => mAddr h (fun i => tribesBool m r (A i)) p = true
  have hD' : probEvent (aggmDist h) (fun x => aggmF h x = true) =
      probEvent (unifProbDist (AGGMInput m r)) (fun Ap => evalD Ap.1 Ap.2) := by
    rw [hD]
    unfold probEvent
    refine Finset.sum_congr rfl fun Ap _ => ?_
    have hiff : aggmF h (distMap Ap) = true ↔ evalD Ap.1 Ap.2 := by
      unfold aggmF distMap evalD
      dsimp only
      rw [(aggmInputEquiv m r).symm_apply_apply]
      have h2m : (2 * hammingWeight (fun i => tribesBool m r (Ap.1 i)) = m) ↔
          hammingWeight (fun i => tribesBool m r (Ap.1 i)) = h := by
        dsimp only [m]; omega
      simp only [h2m]
      rfl
    by_cases h1 : aggmF h (distMap Ap) = true
    · simp only [eq_true h1, eq_true (hiff.mp h1), ite_true]
    · simp only [eq_false h1, eq_false (mt hiff.mpr h1), ite_false]
  have hU' : probEvent (unifProbDist (Fin (aggmSize m r) → Bool)) (fun u => aggmF h u = true) =
      probEvent (unifProbDist (AGGMInput m r)) (fun Ap => evalU Ap.1 Ap.2) := by
    rw [hU]
    unfold probEvent
    refine Finset.sum_congr rfl fun Ap _ => ?_
    have hiff : aggmF h (aggmInputEquiv m r Ap) = true ↔ evalU Ap.1 Ap.2 := by
      unfold aggmF evalU
      dsimp only
      rw [(aggmInputEquiv m r).symm_apply_apply]
    by_cases h1 : aggmF h (aggmInputEquiv m r Ap) = true
    · simp only [eq_true h1, eq_true (hiff.mp h1), ite_true]
    · simp only [eq_false h1, eq_false (mt hiff.mpr h1), ite_false]
  rw [hD', hU', probEvent_unif_aggmInput_prod evalD, probEvent_unif_aggmInput_prod evalU,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ A : Fin m → Fin m → Fin r → Bool,
      (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A *
          probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => evalD A p) -
        (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A *
          probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => evalU A p) =
      (1 / 2 : ℝ) *
        (if hammingWeight (fun i => tribesBool m r (A i)) = h
          then (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A else 0) := by
    intro A
    let a : Fin m → Bool := fun i => tribesBool m r (A i)
    by_cases heq : hammingWeight a = h
    · have h1 : probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => evalD A p) = 1 := by
        unfold probEvent
        have hall : ∀ p : (Fin m → Bool) → Bool, evalD A p := by
          intro p
          unfold evalD mAddr
          change (if hammingWeight a < h then false else if hammingWeight a = h then
            (if hammingWeight a = h then Function.update p a true else p) a else true) = true
          simp [heq]
        simp_rw [fun p => eq_true (hall p), ite_true]
        exact (unifProbDist ((Fin m → Bool) → Bool)).sum_one
      have h2 : probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => evalU A p) = 1 / 2 := by
        have hev : probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => evalU A p) =
            probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => p a = true) := by
          unfold probEvent
          refine Finset.sum_congr rfl fun p _ => ?_
          have hiff : evalU A p ↔ p a = true := by
            unfold evalU mAddr
            change (if hammingWeight a < h then false else if hammingWeight a = h then p a else true) =
                true ↔ p a = true
            simp [heq]
          by_cases hc : evalU A p
          · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
          · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
        rw [hev, probEvent_unif_fun_eval_eq a true]
      simp only [a] at heq
      rw [h1, h2]
      simp only [heq, ↓reduceIte]
      ring
    · have hsame : ∀ p, evalD A p = evalU A p := by
        intro p
        unfold evalD evalU
        change (mAddr h a (if hammingWeight a = h then Function.update p a true else p) = true) =
          (mAddr h a p = true)
        simp [heq]
      have hpeq : probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => evalD A p) =
          probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => evalU A p) := by
        unfold probEvent
        simp_rw [hsame]
      simp only [a] at heq
      rw [hpeq]
      simp only [heq, ↓reduceIte]
      ring
  rw [Finset.sum_congr rfl (fun A _ => hterm A), ← Finset.mul_sum]
  rfl

/-- Auxiliary bound `4 * h ≤ 4 ^ h` for all `h ≥ 1`. -/
theorem four_mul_le_four_pow : ∀ {h : ℕ}, 1 ≤ h → 4 * h ≤ 4 ^ h
  | 0, hh => absurd hh (by omega)
  | 1, _ => by decide
  | h + 2, _ => by
      have ih := four_mul_le_four_pow (h := h + 1) (by omega)
      calc
        4 * (h + 2) ≤ 4 * (4 * (h + 1)) := by omega
        _ ≤ 4 * 4 ^ (h + 1) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (h + 2) := (pow_succ' 4 (h + 1)).symm

/-- **Lemma 7 (`aggm25_lemma7`):**
For every `h ≥ 1`, `aggmF h` distinguishes `aggmDist h` from uniform on `aggmSize (2*h) r`
bits with advantage at least `1 / (8 * √h)`. -/
theorem aggm25_lemma7 {h : ℕ} (hh : 1 ≤ h) :
    1 / (8 * Real.sqrt (h : ℝ)) ≤
      probEvent (aggmDist h) (fun x => aggmF h x = true) -
        probEvent (unifProbDist (Fin (aggmSize (2 * h) (tribesCols (2 * h))) → Bool))
          (fun u => aggmF h u = true) := by
  rw [aggm25_advantage_eq_half_prob_halfWeight]
  set m := 2 * h
  set r := tribesCols m
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  obtain ⟨ht_lo, ht_hi, _⟩ := tribesBool_prob_bounds hm_pos
  have hf_lo : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ m) ≤
      probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun M => tribesBool m r M = false) := by
    have hnot := probEvent_not (unifProbDist (Fin m → Fin r → Bool))
      (fun M => tribesBool m r M = true)
    have heq : probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun M => ¬ tribesBool m r M = true) =
        probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun M => tribesBool m r M = false) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun M _ => ?_
      cases hM : tribesBool m r M <;> simp [hM]
    rw [← heq, hnot]
    have hpow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := pow_succ' (1 / 2 : ℝ) m
    linarith
  have hpoint : ∀ a : Fin m → Bool, hammingWeight a = h →
      (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ m ≤
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
          (fun A => ∀ i : Fin m, tribesBool m r (A i) = a i) := by
    intro a ha
    rw [unifProbDist_fin_eq_prodSeq]
    rw [probEvent_prodSeq_forall m (fun _ => unifProbDist (Fin m → Fin r → Bool))
      (fun i M => tribesBool m r M = a i)]
    let f_lo : Fin m → ℝ := fun i =>
      if a i = true then (1 / 2 : ℝ) else (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ m)
    have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ f_lo i := by
      intro i _
      dsimp only [f_lo]
      split_ifs
      · positivity
      · have hle : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
    have hf_le : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        f_lo i ≤ probEvent (unifProbDist (Fin m → Fin r → Bool))
          (fun M => tribesBool m r M = a i) := by
      intro i _
      dsimp only [f_lo]
      cases hai : a i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hf_lo
      · simp only [↓reduceIte]
        exact ht_lo
    have hprod_le : ∏ i : Fin m, f_lo i ≤
        ∏ i : Fin m, probEvent (unifProbDist (Fin m → Fin r → Bool))
          (fun M => tribesBool m r M = a i) :=
      prod_le_prod_nonneg Finset.univ f_lo _ hf_nn hf_le
    let S1 := Finset.univ.filter fun i : Fin m => a i = true
    let S0 := Finset.univ.filter fun i : Fin m => ¬ a i = true
    have hS1 : S1.card = h := ha
    have hS0 : S0.card = h := by
      have hc := Finset.card_filter_add_card_filter_not (fun i : Fin m => a i = true)
        (s := Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      change S1.card + S0.card = m at hc
      omega
    have hprod_eq : ∏ i : Fin m, f_lo i =
        (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ m) ^ h := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => a i = true)]
      have p1 : (∏ i ∈ S1, f_lo i) = (1 / 2 : ℝ) ^ h := by
        have hpt : ∀ i ∈ S1, f_lo i = 1 / 2 := fun i hi => by
          simp [(Finset.mem_filter.mp hi).2, f_lo]
        rw [Finset.prod_congr rfl hpt, Finset.prod_const, hS1]
      have p0 : (∏ i ∈ S0, f_lo i) = ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ m)) ^ h := by
        have hpt : ∀ i ∈ S0, f_lo i = (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ m) := fun i hi => by
          have hnt : ¬ a i = true := (Finset.mem_filter.mp hi).2
          simp [hnt, f_lo]
        rw [Finset.prod_congr rfl hpt, Finset.prod_const, hS0]
      change (∏ i ∈ S1, f_lo i) * (∏ i ∈ S0, f_lo i) = _
      rw [p1, p0, mul_pow]
      have hm2 : (1 / 2 : ℝ) ^ h * (1 / 2 : ℝ) ^ h = (1 / 2 : ℝ) ^ m := by
        rw [← pow_add, show h + h = m by omega]
      rw [← mul_assoc, hm2]
    have hbern : (3 / 4 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ m) ^ h := by
      have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      have hx1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hb := real_one_sub_pow_ge hx0 hx1 h
      have h4 := four_mul_le_four_pow hh
      have h4R : (4 * h : ℝ) ≤ (4 ^ h : ℕ) := by exact_mod_cast h4
      have hpow4 : ((4 ^ h : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = 1 := by
        have hm2 : m = 2 * h := rfl
        rw [hm2, show (4 ^ h : ℕ) = 2 ^ (2 * h) by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]]
        push_cast
        rw [← mul_pow]
        norm_num
      have hmul : (h : ℝ) * (1 / 2 : ℝ) ^ m ≤ 1 / 4 := by nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ m by positivity]
      linarith
    have hlast : (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ m) ^ h := by
      calc
        (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m * (3 / 4 : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ m) ^ h :=
              mul_le_mul_of_nonneg_left hbern (by positivity)
    exact (hlast.trans hprod_eq.symm.le).trans hprod_le
  let W := Finset.univ.filter fun a : Fin m → Bool => hammingWeight a = h
  have hsum_eq :
      probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
          (fun A => hammingWeight (fun i => tribesBool m r (A i)) = h) =
        ∑ a ∈ W, probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
          (fun A => ∀ i : Fin m, tribesBool m r (A i) = a i) := by
    unfold probEvent
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only
    by_cases hA : hammingWeight (fun i => tribesBool m r (A i)) = h
    · have hmem : (fun i => tribesBool m r (A i)) ∈ W :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
      have hsumW : (∑ a ∈ W, if ∀ i : Fin m, tribesBool m r (A i) = a i
          then (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A else 0) =
          (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A := by
        rw [Finset.sum_eq_single (fun i => tribesBool m r (A i))]
        · simp
        · intro a _ hne
          have hf : ¬ ∀ i : Fin m, tribesBool m r (A i) = a i :=
            fun h => hne (funext h).symm
          simp [hf]
        · intro hnot
          exact absurd hmem hnot
      simp only [hA, ↓reduceIte, hsumW]
    · have hzero : ∀ a ∈ W, (if ∀ i : Fin m, tribesBool m r (A i) = a i
          then (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A else 0) = 0 := by
        intro a ha
        have hne : ¬ (∀ i : Fin m, tribesBool m r (A i) = a i) := by
          intro heq
          have heq' : (fun i => tribesBool m r (A i)) = a := funext heq
          rw [← heq'] at ha
          exact hA (Finset.mem_filter.mp ha).2
        simp [hne]
      simp only [hA, ↓reduceIte, Finset.sum_eq_zero hzero]
  have hW_card : W.card = Nat.choose m h := by
    have hprob := unif_hammingWeight_prob m h
    unfold probEvent unifProbDist at hprob
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool] at hprob
    change (W.card : ℝ) * ((2 ^ m : ℕ) : ℝ)⁻¹ = (Nat.choose m h : ℝ) / (2 ^ m : ℝ) at hprob
    have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    rw [div_eq_mul_inv] at hprob
    push_cast at hprob
    have heqR : (W.card : ℝ) = (Nat.choose m h : ℝ) := mul_right_cancel₀ (inv_ne_zero h2pos.ne') hprob
    exact_mod_cast heqR
  have hprob_ge : (Nat.choose m h : ℝ) * ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ m) ≤
      probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
        (fun A => hammingWeight (fun i => tribesBool m r (A i)) = h) := by
    rw [hsum_eq]
    calc
      (Nat.choose m h : ℝ) * ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ m)
          = ∑ _a ∈ W, (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by
            rw [Finset.sum_const, nsmul_eq_mul, hW_card]
      _ ≤ ∑ a ∈ W, probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => ∀ i : Fin m, tribesBool m r (A i) = a i) :=
            Finset.sum_le_sum fun a ha => hpoint a (Finset.mem_filter.mp ha).2
  have hcb := central_binom_bound hh
  have hcb_R : (4 ^ m : ℝ) ≤ 4 * (h : ℝ) * (Nat.choose m h : ℝ) ^ 2 := by
    have hnat : (4 : ℕ) ^ m ≤ 4 * h * (Nat.choose m h) ^ 2 := by
      have h16 : (16 : ℕ) ^ h = 4 ^ m := by
        dsimp only [m]
        rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]
      rwa [← h16]
    exact_mod_cast hnat
  have hsqrt_pos : 0 < 2 * Real.sqrt (h : ℝ) := by
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    positivity
  have hsq_le : ((1 : ℝ) / (2 * Real.sqrt (h : ℝ))) ^ 2 ≤
      ((Nat.choose m h : ℝ) * (1 / 2 : ℝ) ^ m) ^ 2 := by
    have hh_nn : (0 : ℝ) ≤ (h : ℝ) := by positivity
    rw [div_pow, mul_pow, Real.sq_sqrt hh_nn, one_pow]
    have h2m_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    have hpow2m : ((1 / 2 : ℝ) ^ m) ^ 2 = ((4 : ℝ) ^ m)⁻¹ := by
      rw [← pow_mul, mul_comm m 2, pow_mul]
      norm_num
      rw [← inv_pow]
      congr 1
      norm_num
    rw [mul_pow, hpow2m, ← div_eq_mul_inv, one_div, le_div_iff₀ h2m_pos,
      mul_comm _ ((4 : ℝ) ^ m), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h4eq : (2 : ℝ) ^ 2 * (h : ℝ) = 4 * (h : ℝ) := by norm_num
    rw [h4eq]
    calc
      (4 : ℝ) ^ m ≤ 4 * (h : ℝ) * (Nat.choose m h : ℝ) ^ 2 := hcb_R
      _ = (Nat.choose m h : ℝ) ^ 2 * (4 * (h : ℝ)) := by ring
  have hbin_ge : 1 / (2 * Real.sqrt (h : ℝ)) ≤ (Nat.choose m h : ℝ) * (1 / 2 : ℝ) ^ m := by
    nlinarith [sq_nonneg ((Nat.choose m h : ℝ) * (1 / 2 : ℝ) ^ m - 1 / (2 * Real.sqrt (h : ℝ))),
      show (0 : ℝ) ≤ (Nat.choose m h : ℝ) * (1 / 2 : ℝ) ^ m by positivity]
  calc
    1 / (8 * Real.sqrt (h : ℝ))
        ≤ (1 / 2 : ℝ) * ((3 / 4 : ℝ) * (1 / (2 * Real.sqrt (h : ℝ)))) := by
          have hnn : (0 : ℝ) ≤ 1 / Real.sqrt (h : ℝ) := by positivity
          have heq1 : 1 / (8 * Real.sqrt (h : ℝ)) = (1 / 8 : ℝ) * (1 / Real.sqrt (h : ℝ)) := by ring
          have heq2 : (1 / 2 : ℝ) * ((3 / 4 : ℝ) * (1 / (2 * Real.sqrt (h : ℝ)))) =
              (3 / 16 : ℝ) * (1 / Real.sqrt (h : ℝ)) := by ring
          rw [heq1, heq2]
          nlinarith
    _ ≤ (1 / 2 : ℝ) * ((3 / 4 : ℝ) * ((Nat.choose m h : ℝ) * (1 / 2 : ℝ) ^ m)) := by
          nlinarith
    _ = (1 / 2 : ℝ) * ((Nat.choose m h : ℝ) * ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ m)) := by ring
    _ ≤ (1 / 2 : ℝ) * probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
          (fun A => hammingWeight (fun i => tribesBool m r (A i)) = h) :=
          mul_le_mul_of_nonneg_left hprob_ge (by norm_num)

/-- **`[AGGM25-E3]` Unguarded Lemma 8 Refutation:**
At `m = 2, k = 4 = 2^m`, `(1 - 2^{-m})^{-k} = (3/4)^{-4} = 256 / 81 > 2`, refuting the paper's
claimed `(1 - 2^{-m})^{-k} ≤ 2` bound for unguarded `k ≤ 2^m`. -/
theorem aggm25_lemma8_unguarded_refutation :
    (2 : ℝ) < ((1 - (1 / 2 : ℝ) ^ 2) ^ 4)⁻¹ := by
  norm_num

/-- **Claim 10 (`aggm25_claim10`):**
Exact conditioning decomposition of `aggmDist h` on any subset `I ⊆ Fin (aggmSize (2*h) r)` and
pattern `α`: decomposing matrix queries `E_mat` vs pointer queries `I_ptr`, the total deviation
from uniform `(1 / 2)^|I|` is controlled strictly by `Pr[E_mat ∧ |a(A)| = h ∧ a(A) ∈ I_ptr]`. -/
theorem aggm25_claim10 (h : ℕ) (I : Finset (Fin (aggmSize (2 * h) (tribesCols (2 * h)))))
    (α : Fin (aggmSize (2 * h) (tribesCols (2 * h))) → Bool) :
    let m := 2 * h
    let r := tribesCols m
    let I_ptr : Finset (Fin m → Bool) := Finset.univ.filter fun a => ptrCoordIdx m r a ∈ I
    let I_mat (i : Fin m) : Finset (Fin m × Fin r) :=
      Finset.univ.filter fun kj => matCoordIdx m r i kj.1 kj.2 ∈ I
    let E_mat (A : Fin m → Fin m → Fin r → Bool) : Prop :=
      ∀ i : Fin m, ∀ kj ∈ I_mat i, A i kj.1 kj.2 = α (matCoordIdx m r i kj.1 kj.2)
    (1 - probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
        (fun A => E_mat A ∧ hammingWeight (fun i => tribesBool m r (A i)) = h ∧
          (fun i => tribesBool m r (A i)) ∈ I_ptr) /
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat) *
          ((1 / 2 : ℝ) ^ I.card) ≤
      probEvent (aggmDist h) (fun x => ∀ u ∈ I, x u = α u) ∧
    probEvent (aggmDist h) (fun x => ∀ u ∈ I, x u = α u) ≤
      (1 + probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
        (fun A => E_mat A ∧ hammingWeight (fun i => tribesBool m r (A i)) = h ∧
          (fun i => tribesBool m r (A i)) ∈ I_ptr) /
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat) *
          ((1 / 2 : ℝ) ^ I.card) := by
  intro m r I_ptr I_mat E_mat
  let I_ptr1 : Finset (Fin m → Bool) := I_ptr.filter fun a => α (ptrCoordIdx m r a) = true
  let I_ptr0 : Finset (Fin m → Bool) := I_ptr.filter fun a => α (ptrCoordIdx m r a) = false
  let aOf : (Fin m → Fin m → Fin r → Bool) → Fin m → Bool :=
    fun A i => tribesBool m r (A i)
  have hcard : (∑ i : Fin m, (I_mat i).card) + I_ptr.card = I.card := by
    let eI : { u : Fin (aggmSize m r) // u ∈ I } ≃
        ({ p : Fin m × Fin m × Fin r // p.2 ∈ I_mat p.1 } ⊕
          { a : Fin m → Bool // a ∈ I_ptr }) :=
      { toFun := fun ⟨u, hu⟩ =>
          if hlt : u.val < m * (m * r) then
            let p1 := finProdFinEquiv.symm ⟨u.val, hlt⟩
            let p2 := finProdFinEquiv.symm p1.2
            have heq : matCoordIdx m r p1.1 p2.1 p2.2 = u := by
              ext
              change (finProdFinEquiv (p1.1, finProdFinEquiv (p2.1, p2.2))).val = u.val
              rw [finProdFinEquiv.apply_symm_apply p1.2,
                finProdFinEquiv.apply_symm_apply ⟨u.val, hlt⟩]
            Sum.inl ⟨(p1.1, p2.1, p2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩⟩
          else
            have hlt_tot : u.val < m * (m * r) + 2 ^ m := u.isLt
            let a := (bitAddrEquiv m).symm ⟨u.val - m * (m * r), by omega⟩
            have heq : ptrCoordIdx m r a = u := by
              ext
              simp only [ptrCoordIdx, a, Equiv.apply_symm_apply]
              omega
            Sum.inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩⟩
        invFun := fun s => match s with
          | Sum.inl ⟨p, hp⟩ => ⟨matCoordIdx m r p.1 p.2.1 p.2.2, (Finset.mem_filter.mp hp).2⟩
          | Sum.inr ⟨a, ha⟩ => ⟨ptrCoordIdx m r a, (Finset.mem_filter.mp ha).2⟩
        left_inv := fun ⟨u, hu⟩ => by
          by_cases hlt : u.val < m * (m * r)
          · simp only [hlt, ↓reduceDIte]
            ext
            change (finProdFinEquiv ((finProdFinEquiv.symm ⟨u.val, hlt⟩).1,
              finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm ⟨u.val, hlt⟩).2))).val = u.val
            rw [finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]
          · simp only [hlt, ↓reduceDIte]
            ext
            have hlt_tot : u.val < m * (m * r) + 2 ^ m := u.isLt
            simp only [ptrCoordIdx, Equiv.apply_symm_apply]
            omega
        right_inv := fun s => by
          cases s with
          | inl p =>
              rcases p with ⟨⟨i, k, j⟩, hp⟩
              have hlt : (matCoordIdx m r i k j).val < m * (m * r) :=
                (finProdFinEquiv (i, finProdFinEquiv (k, j))).isLt
              simp only [hlt, ↓reduceDIte]
              congr 1
              apply Subtype.ext
              dsimp only [matCoordIdx]
              simp only [finProdFinEquiv.symm_apply_apply]
          | inr a =>
              rcases a with ⟨a, ha⟩
              have hnlt : ¬ (ptrCoordIdx m r a).val < m * (m * r) := by
                simp only [ptrCoordIdx]; omega
              simp only [hnlt, ↓reduceDIte]
              congr 1
              apply Subtype.ext
              dsimp only [ptrCoordIdx]
              have heq : (⟨m * (m * r) + (bitAddrEquiv m a).val - m * (m * r),
                  by have := (bitAddrEquiv m a).isLt; omega⟩ : Fin (2 ^ m)) =
                  bitAddrEquiv m a := Fin.ext (Nat.add_sub_cancel_left _ _)
              rw [heq]
              exact (bitAddrEquiv m).symm_apply_apply a }
    have hcc := Fintype.card_congr eI
    have hmat_card : Fintype.card { p : Fin m × Fin m × Fin r // p.2 ∈ I_mat p.1 } =
        ∑ i : Fin m, (I_mat i).card := by
      let eMat : { p : Fin m × Fin m × Fin r // p.2 ∈ I_mat p.1 } ≃
          (Σ i : Fin m, { kj : Fin m × Fin r // kj ∈ I_mat i }) :=
        { toFun := fun ⟨⟨i, kj⟩, h⟩ => ⟨i, ⟨kj, h⟩⟩
          invFun := fun ⟨i, ⟨kj, h⟩⟩ => ⟨(i, kj), h⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      rw [Fintype.card_congr eMat, Fintype.card_sigma]
      simp [Fintype.card_coe]
    simpa [Fintype.card_sum, Fintype.card_coe, hmat_card] using hcc.symm
  have hE_prob : probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat =
      (1 / 2 : ℝ) ^ (∑ i : Fin m, (I_mat i).card) := by
    rw [unifProbDist_fin_eq_prodSeq, probEvent_prodSeq_forall m
      (fun _ => unifProbDist (Fin m → Fin r → Bool))
      (fun i M => ∀ kj ∈ I_mat i, M kj.1 kj.2 = α (matCoordIdx m r i kj.1 kj.2))]
    have hfac : ∀ i : Fin m,
        probEvent (unifProbDist (Fin m → Fin r → Bool))
          (fun M => ∀ kj ∈ I_mat i, M kj.1 kj.2 = α (matCoordIdx m r i kj.1 kj.2)) =
          (1 / 2 : ℝ) ^ (I_mat i).card := by
      intro i
      let eMat : (Fin m → Fin r → Bool) ≃ (Fin m × Fin r → Bool) :=
        { toFun := fun M kj => M kj.1 kj.2
          invFun := fun g k j => g (k, j)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hev : probEvent (unifProbDist (Fin m → Fin r → Bool))
          (fun M => ∀ kj ∈ I_mat i, M kj.1 kj.2 = α (matCoordIdx m r i kj.1 kj.2)) =
          probEvent (unifProbDist (Fin m × Fin r → Bool))
            (fun g => ∀ kj ∈ I_mat i, g kj = α (matCoordIdx m r i kj.1 kj.2)) := by
        rw [← mapProbDist_equiv_unif eMat, probEvent_mapProbDist]
        rfl
      rw [hev]
      exact probEvent_unif_fun_restrict (I_mat i) (fun kj => α (matCoordIdx m r i kj.1 kj.2))
    rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_pow_eq_pow_sum]
  have hE_pos : 0 < probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat := by
    rw [hE_prob]; positivity
  have hdiv_pow : (1 / 2 : ℝ) ^ I_ptr.card *
      probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat = (1 / 2 : ℝ) ^ I.card := by
    rw [hE_prob, ← pow_add, add_comm, hcard]
  have hdiv_pow' : (1 / 2 : ℝ) ^ I_ptr.card =
      ((1 / 2 : ℝ) ^ I.card) / probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat := by
    rw [eq_div_iff hE_pos.ne', hdiv_pow]
  have hD_eval : probEvent (aggmDist h) (fun x => ∀ u ∈ I, x u = α u) =
      (1 / 2 : ℝ) ^ I_ptr.card *
        (probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat +
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr1) -
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr0)) := by
    let distMap : AGGMInput m r → (Fin (aggmSize m r) → Bool) := fun Ap =>
      let a := aOf Ap.1
      let p' := if 2 * hammingWeight a = m then Function.update Ap.2 a true else Ap.2
      aggmInputEquiv m r (Ap.1, p')
    unfold aggmDist aggmDistGen
    rw [probEvent_mapProbDist]
    let pred : (Fin m → Fin m → Fin r → Bool) → ((Fin m → Bool) → Bool) → Prop :=
      fun A p => E_mat A ∧ ∀ a₀ ∈ I_ptr,
        (if hammingWeight (aOf A) = h then Function.update p (aOf A) true else p) a₀ =
          α (ptrCoordIdx m r a₀)
    have hcong : probEvent (unifProbDist (AGGMInput m r)) (fun Ap => ∀ u ∈ I, distMap Ap u = α u) =
        probEvent (unifProbDist (AGGMInput m r)) (fun Ap => pred Ap.1 Ap.2) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun Ap _ => ?_
      have hiff : (∀ u ∈ I, distMap Ap u = α u) ↔ pred Ap.1 Ap.2 := by
        let p' := if hammingWeight (aOf Ap.1) = h then Function.update Ap.2 (aOf Ap.1) true else Ap.2
        have h2m : (2 * hammingWeight (aOf Ap.1) = m) ↔ hammingWeight (aOf Ap.1) = h := by
          dsimp only [m]; omega
        have hdm : distMap Ap = aggmInputEquiv m r (Ap.1, p') := by
          unfold distMap p'
          simp [h2m]
        constructor
        · intro hI
          refine ⟨fun i kj hkj => ?_, fun a₀ ha₀ => ?_⟩
          · have hu := hI (matCoordIdx m r i kj.1 kj.2) (Finset.mem_filter.mp hkj).2
            rw [hdm, aggmInputEquiv_matCoordIdx] at hu
            exact hu
          · have hu := hI (ptrCoordIdx m r a₀) (Finset.mem_filter.mp ha₀).2
            rw [hdm, aggmInputEquiv_ptrCoordIdx] at hu
            exact hu
        · rintro ⟨hmat, hptr⟩ u hu
          by_cases hlt : u.val < m * (m * r)
          · let p1 := finProdFinEquiv.symm ⟨u.val, hlt⟩
            let p2 := finProdFinEquiv.symm p1.2
            have heq : matCoordIdx m r p1.1 p2.1 p2.2 = u := by
              ext
              change (finProdFinEquiv (p1.1, finProdFinEquiv (p2.1, p2.2))).val = u.val
              rw [finProdFinEquiv.apply_symm_apply p1.2,
                finProdFinEquiv.apply_symm_apply ⟨u.val, hlt⟩]
            have hkj : (p2.1, p2.2) ∈ I_mat p1.1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩
            rw [← heq, hdm, aggmInputEquiv_matCoordIdx]
            exact hmat p1.1 (p2.1, p2.2) hkj
          · have hlt_tot : u.val < m * (m * r) + 2 ^ m := u.isLt
            let a₀ := (bitAddrEquiv m).symm ⟨u.val - m * (m * r), by omega⟩
            have heq : ptrCoordIdx m r a₀ = u := by
              ext
              simp only [ptrCoordIdx, a₀, Equiv.apply_symm_apply]
              omega
            have ha₀ : a₀ ∈ I_ptr :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩
            rw [← heq, hdm, aggmInputEquiv_ptrCoordIdx]
            exact hptr a₀ ha₀
      by_cases hc : ∀ u ∈ I, distMap Ap u = α u
      · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
      · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
    rw [hcong, probEvent_unif_aggmInput_prod pred]
    have hinner : ∀ A : Fin m → Fin m → Fin r → Bool,
        (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A *
            probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => pred A p) =
          (1 / 2 : ℝ) ^ I_ptr.card *
            ((if E_mat A then (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A else 0) +
              (if E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr1
                then (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A else 0) -
              (if E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr0
                then (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A else 0)) := by
      intro A
      by_cases hEA : E_mat A
      · simp only [eq_true hEA, true_and, ite_true]
        by_cases hcond : hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr
        · have hmem : aOf A ∈ I_ptr := hcond.2
          have hwt : hammingWeight (aOf A) = h := hcond.1
          cases hα : α (ptrCoordIdx m r (aOf A))
          · have h0 : aOf A ∈ I_ptr0 := Finset.mem_filter.mpr ⟨hmem, hα⟩
            have h1_not : aOf A ∉ I_ptr1 := fun hh => by
              have := (Finset.mem_filter.mp hh).2; rw [hα] at this; exact Bool.false_ne_true this
            have hpr0 : probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => pred A p) = 0 := by
              unfold probEvent
              refine Finset.sum_eq_zero fun p _ => ?_
              have hf : ¬ pred A p := by
                intro hp
                have := hp.2 (aOf A) hmem
                simp [hwt, hα] at this
              simp [hf]
            rw [hpr0]
            simp [hcond.1, h0, h1_not]
          · have h1 : aOf A ∈ I_ptr1 := Finset.mem_filter.mpr ⟨hmem, hα⟩
            have h0_not : aOf A ∉ I_ptr0 := fun hh => by
              have := (Finset.mem_filter.mp hh).2; rw [hα] at this; exact Bool.false_ne_true this.symm
            have hpr2 : probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => pred A p) =
                2 * (1 / 2 : ℝ) ^ I_ptr.card := by
              have hcong' : probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => pred A p) =
                  probEvent (unifProbDist ((Fin m → Bool) → Bool))
                    (fun p => ∀ a₀ ∈ I_ptr.erase (aOf A), p a₀ = α (ptrCoordIdx m r a₀)) := by
                unfold probEvent
                refine Finset.sum_congr rfl fun p _ => ?_
                have hiff : pred A p ↔
                    ∀ a₀ ∈ I_ptr.erase (aOf A), p a₀ = α (ptrCoordIdx m r a₀) := by
                  constructor
                  · intro hp a₀ ha₀
                    have hne := (Finset.mem_erase.mp ha₀).1
                    have hi := (Finset.mem_erase.mp ha₀).2
                    have hpa := hp.2 a₀ hi
                    simpa [hwt, Function.update_of_ne hne] using hpa
                  · intro hp
                    refine ⟨hEA, fun a₀ ha₀ => ?_⟩
                    by_cases heqa : a₀ = aOf A
                    · subst heqa; simp [hwt, hα]
                    · have hi := Finset.mem_erase.mpr ⟨heqa, ha₀⟩
                      simpa [hwt, Function.update_of_ne heqa] using hp a₀ hi
                by_cases hc : pred A p
                · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
                · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
              rw [hcong', probEvent_unif_fun_restrict]
              have hcard_pos : 1 ≤ I_ptr.card := Finset.card_pos.mpr ⟨aOf A, hmem⟩
              rw [Finset.card_erase_of_mem hmem]
              have hpow : (1 / 2 : ℝ) ^ I_ptr.card =
                  (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (I_ptr.card - 1) := by
                conv_lhs => rw [show I_ptr.card = (I_ptr.card - 1) + 1 by omega, pow_succ']
              linarith [hpow]
            rw [hpr2]
            simp [hcond.1, h1, h0_not]
            ring
        · have hn1 : ¬ (hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr1) :=
            fun hc => hcond ⟨hc.1, (Finset.mem_filter.mp hc.2).1⟩
          have hn0 : ¬ (hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr0) :=
            fun hc => hcond ⟨hc.1, (Finset.mem_filter.mp hc.2).1⟩
          have hpr1 : probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => pred A p) =
              (1 / 2 : ℝ) ^ I_ptr.card := by
            have hcong' : probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => pred A p) =
                probEvent (unifProbDist ((Fin m → Bool) → Bool))
                  (fun p => ∀ a₀ ∈ I_ptr, p a₀ = α (ptrCoordIdx m r a₀)) := by
              unfold probEvent
              refine Finset.sum_congr rfl fun p _ => ?_
              have hiff : pred A p ↔ ∀ a₀ ∈ I_ptr, p a₀ = α (ptrCoordIdx m r a₀) := by
                constructor
                · intro hp a₀ ha₀
                  have hpa := hp.2 a₀ ha₀
                  by_cases hwt : hammingWeight (aOf A) = h
                  · have hne : a₀ ≠ aOf A := fun heq => hcond ⟨hwt, heq ▸ ha₀⟩
                    simpa [hwt, Function.update_of_ne hne] using hpa
                  · simpa [hwt] using hpa
                · intro hp
                  refine ⟨hEA, fun a₀ ha₀ => ?_⟩
                  by_cases hwt : hammingWeight (aOf A) = h
                  · have hne : a₀ ≠ aOf A := fun heq => hcond ⟨hwt, heq ▸ ha₀⟩
                    simpa [hwt, Function.update_of_ne hne] using hp a₀ ha₀
                  · simpa [hwt] using hp a₀ ha₀
              by_cases hc : pred A p
              · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
              · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
            rw [hcong', probEvent_unif_fun_restrict]
          rw [hpr1]
          simp [hn1, hn0]
          ring
      · have hpr0 : probEvent (unifProbDist ((Fin m → Bool) → Bool)) (fun p => pred A p) = 0 := by
          unfold probEvent
          refine Finset.sum_eq_zero fun p _ => ?_
          have hf : ¬ pred A p := fun hp => hEA hp.1
          simp [hf]
        simp only [eq_false hEA, false_and, ite_false, hpr0, mul_zero, add_zero, sub_zero]
    rw [Finset.sum_congr rfl (fun A _ => hinner A), ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rfl
  have hle0 : probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
        (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr0) ≤
      probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
        (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr) :=
    probEvent_mono _ fun A hc => ⟨hc.1, hc.2.1, (Finset.mem_filter.mp hc.2.2).1⟩
  have hle1 : probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
        (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr1) ≤
      probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
        (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr) :=
    probEvent_mono _ fun A hc => ⟨hc.1, hc.2.1, (Finset.mem_filter.mp hc.2.2).1⟩
  have hnn0 : 0 ≤ probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
      (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr0) := probEvent_nonneg _ _
  have hnn1 : 0 ≤ probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
      (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr1) := probEvent_nonneg _ _
  rw [hD_eval]
  constructor
  · rw [hdiv_pow']
    have hsub :
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat -
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr) ≤
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat +
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr1) -
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr0) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ I_ptr.card by positivity)
    have hid : ((1 / 2 : ℝ) ^ I.card) / probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat *
        (probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat -
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr)) =
        (1 - probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr) /
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat) * ((1 / 2 : ℝ) ^ I.card) := by
      field_simp [hE_pos.ne']
    rw [hdiv_pow'] at hmul
    linarith [hmul, hid]
  · rw [hdiv_pow']
    have hadd :
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat +
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr1) -
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr0) ≤
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat +
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hadd (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ I_ptr.card by positivity)
    have hid : ((1 / 2 : ℝ) ^ I.card) / probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat *
        (probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat +
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr)) =
        (1 + probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => E_mat A ∧ hammingWeight (aOf A) = h ∧ aOf A ∈ I_ptr) /
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat) * ((1 / 2 : ℝ) ^ I.card) := by
      field_simp [hE_pos.ne']
    rw [hdiv_pow'] at hmul
    linarith [hmul, hid]

/-- Conditioning lemma for a fixed target vector `a₀` of weight `h` under `E_mat`:
`Pr[E_mat ∧ a(A) = a₀] ≤ 2 * 2^{-h} * Pr[E_mat]` whenever `∑ i, (I_mat i).card ≤ 2^(2h - 1)`. -/
theorem aggm25_cond_a_prob_le {h : ℕ} (hh : 1 ≤ h)
    (I_mat : Fin (2 * h) → Finset (Fin (2 * h) × Fin (tribesCols (2 * h))))
    (α_mat : Fin (2 * h) → Fin (2 * h) → Fin (tribesCols (2 * h)) → Bool)
    (hle_k : (∑ i : Fin (2 * h), (I_mat i).card) ≤ 2 ^ (2 * h - 1))
    (a₀ : Fin (2 * h) → Bool) (ha₀ : hammingWeight a₀ = h) :
    let m := 2 * h
    let r := tribesCols m
    let E_i (i : Fin m) (M : Fin m → Fin r → Bool) : Prop :=
      ∀ kj ∈ I_mat i, M kj.1 kj.2 = α_mat i kj.1 kj.2
    probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
        (fun A => (∀ i : Fin m, E_i i (A i)) ∧ ∀ i : Fin m, tribesBool m r (A i) = a₀ i) ≤
      2 * (1 / 2 : ℝ) ^ h *
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) (fun A => ∀ i : Fin m, E_i i (A i)) := by
  intro m r E_i
  have hL : probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
        (fun A => (∀ i : Fin m, E_i i (A i)) ∧ ∀ i : Fin m, tribesBool m r (A i) = a₀ i) =
      ∏ i : Fin m, probEvent (unifProbDist (Fin m → Fin r → Bool))
        (fun M => E_i i M ∧ tribesBool m r M = a₀ i) := by
    have hr : probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
          (fun A => (∀ i : Fin m, E_i i (A i)) ∧ ∀ i : Fin m, tribesBool m r (A i) = a₀ i) =
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
          (fun A => ∀ i : Fin m, E_i i (A i) ∧ tribesBool m r (A i) = a₀ i) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun A _ => ?_
      simp [forall_and]
    rw [hr, unifProbDist_fin_eq_prodSeq]
    exact probEvent_prodSeq_forall m (fun _ => unifProbDist (Fin m → Fin r → Bool))
      (fun i M => E_i i M ∧ tribesBool m r M = a₀ i)
  have hR : probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) (fun A => ∀ i : Fin m, E_i i (A i)) =
      ∏ i : Fin m, probEvent (unifProbDist (Fin m → Fin r → Bool)) (E_i i) := by
    rw [unifProbDist_fin_eq_prodSeq]
    exact probEvent_prodSeq_forall m (fun _ => unifProbDist (Fin m → Fin r → Bool)) E_i
  let factor : Fin m → ℝ := fun i =>
    if a₀ i = true then 1 else (1 - (1 / 2 : ℝ) ^ m) ^ (r - min r (I_mat i).card)
  have hfac_nn : ∀ i : Fin m, 0 ≤ factor i := by
    intro i
    dsimp only [factor]
    split_ifs
    · norm_num
    · have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact pow_nonneg (by linarith) _
  have hpt : ∀ i : Fin m,
      probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun M => E_i i M ∧ tribesBool m r M = a₀ i) ≤
        factor i * probEvent (unifProbDist (Fin m → Fin r → Bool)) (E_i i) := by
    intro i
    cases hai : a₀ i
    · have hc := tribesBool_cond_false_prob_le (I_mat i) (fun kj => α_mat i kj.1 kj.2)
      simp only [factor, hai, Bool.false_eq_true, ↓reduceIte]
      exact hc
    · simp only [factor, hai, ↓reduceIte, one_mul]
      exact probEvent_mono _ fun _ h => h.1
  have hprod_le :
      (∏ i : Fin m, probEvent (unifProbDist (Fin m → Fin r → Bool))
          (fun M => E_i i M ∧ tribesBool m r M = a₀ i)) ≤
        (∏ i : Fin m, factor i) * ∏ i : Fin m, probEvent (unifProbDist (Fin m → Fin r → Bool)) (E_i i) := by
    rw [← Finset.prod_mul_distrib]
    exact prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => probEvent_nonneg _ _) (fun i _ => hpt i)
  let S0 := Finset.univ.filter fun i : Fin m => a₀ i = false
  have hS0_card : S0.card = h := by
    have h1 := Finset.card_filter_add_card_filter_not (fun i : Fin m => a₀ i = true)
      (s := Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have hS0_eq : S0 = Finset.univ.filter fun i : Fin m => ¬ a₀ i = true := by
      ext i; cases ha : a₀ i <;> simp [S0, ha]
    change hammingWeight a₀ + (Finset.univ.filter fun i : Fin m => ¬ a₀ i = true).card = m at h1
    rw [← hS0_eq, ha₀] at h1
    omega
  have hfac_prod : (∏ i : Fin m, factor i) =
      (1 - (1 / 2 : ℝ) ^ m) ^ (∑ i ∈ S0, (r - min r (I_mat i).card)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => a₀ i = false)]
    have p1 : (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ a₀ i = false), factor i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hnt : a₀ i = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hi).2
      simp [factor, hnt]
    have p0 : (∏ i ∈ S0, factor i) =
        (1 - (1 / 2 : ℝ) ^ m) ^ (∑ i ∈ S0, (r - min r (I_mat i).card)) := by
      have hpt0 : ∀ i ∈ S0, factor i = (1 - (1 / 2 : ℝ) ^ m) ^ (r - min r (I_mat i).card) := by
        intro i hi
        have hf : a₀ i = false := (Finset.mem_filter.mp hi).2
        simp [factor, hf]
      rw [Finset.prod_congr rfl hpt0, Finset.prod_pow_eq_pow_sum]
    change (∏ i ∈ S0, factor i) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ a₀ i = false), factor i) = _
    rw [p1, p0, mul_one]
  set s := ∑ i ∈ S0, (r - min r (I_mat i).card)
  have hs_ge : h * r ≤ s + 2 ^ (m - 1) := by
    have hsum_min : ∑ i ∈ S0, min r (I_mat i).card ≤ 2 ^ (m - 1) := by
      calc
        ∑ i ∈ S0, min r (I_mat i).card ≤ ∑ i ∈ S0, (I_mat i).card :=
          Finset.sum_le_sum fun i _ => Nat.min_le_right _ _
        _ ≤ ∑ i : Fin m, (I_mat i).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ ≤ 2 ^ (m - 1) := hle_k
    have hadd : (∑ i ∈ S0, (r - min r (I_mat i).card)) + (∑ i ∈ S0, min r (I_mat i).card) =
        ∑ i ∈ S0, r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Nat.sub_add_cancel (Nat.min_le_left _ _)
    rw [Finset.sum_const, nsmul_eq_mul, hS0_card] at hadd
    change s + ∑ i ∈ S0, min r (I_mat i).card = h * r at hadd
    omega
  have h1x0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ m := by
    have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h1x1 : 1 - (1 / 2 : ℝ) ^ m ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith
  have hbern : (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ m) ^ (2 ^ (m - 1)) := by
    have hb := real_one_sub_pow_ge (x := (1 / 2 : ℝ) ^ m) (by positivity) (by linarith) (2 ^ (m - 1))
    have hhalf : ((2 ^ (m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = 1 / 2 := by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
      calc
        ((2 ^ (m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m
            = ((2 ^ (m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ ((m - 1) + 1) := by
              congr 2
        _ = (2 : ℝ) ^ (m - 1) * ((1 / 2 : ℝ) ^ (m - 1) * (1 / 2 : ℝ)) := by
              push_cast; rw [pow_succ]
        _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (m - 1) * (1 / 2 : ℝ) := by rw [mul_pow]; ring
        _ = 1 / 2 := by norm_num
    linarith
  have hpow_hi : (1 - (1 / 2 : ℝ) ^ m) ^ s * (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ h := by
    calc
      (1 - (1 / 2 : ℝ) ^ m) ^ s * (1 / 2 : ℝ)
          ≤ (1 - (1 / 2 : ℝ) ^ m) ^ s * (1 - (1 / 2 : ℝ) ^ m) ^ (2 ^ (m - 1)) :=
            mul_le_mul_of_nonneg_left hbern (pow_nonneg h1x0 _)
      _ = (1 - (1 / 2 : ℝ) ^ m) ^ (s + 2 ^ (m - 1)) := (pow_add _ _ _).symm
      _ ≤ (1 - (1 / 2 : ℝ) ^ m) ^ (h * r) := pow_le_pow_of_le_one h1x0 h1x1 hs_ge
      _ = ((1 - (1 / 2 : ℝ) ^ m) ^ r) ^ h := by rw [mul_comm h r, pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ h := pow_le_pow_left₀ (pow_nonneg h1x0 r) (tribesCols_pow_le m) h
  have hfac_le : ∏ i : Fin m, factor i ≤ 2 * (1 / 2 : ℝ) ^ h := by
    rw [hfac_prod]; linarith
  rw [hL, hR]
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hfac_le (Finset.prod_nonneg fun _ _ => probEvent_nonneg _ _))

/-- **Repaired Lemma 8 (`aggm25_lemma8`, `[AGGM25-E3]`):**
For every `h ≥ 1` and every `k ≤ 2 ^ (2 * h - 1)`, `aggmDist h` is multiplicative
`(k * 2^{-(h - 1)}, k)`-independent. -/
theorem aggm25_lemma8 {h k : ℕ} (hh : 1 ≤ h) (hk : k ≤ 2 ^ (2 * h - 1)) :
    IsMultEpsKIndep (aggmDist h) ((k : ℝ) * (1 / 2 : ℝ) ^ (h - 1)) k := by
  intro I hI α
  let m := 2 * h
  let r := tribesCols m
  let I_ptr : Finset (Fin m → Bool) := Finset.univ.filter fun a => ptrCoordIdx m r a ∈ I
  let I_mat (i : Fin m) : Finset (Fin m × Fin r) :=
    Finset.univ.filter fun kj => matCoordIdx m r i kj.1 kj.2 ∈ I
  let E_mat (A : Fin m → Fin m → Fin r → Bool) : Prop :=
    ∀ i : Fin m, ∀ kj ∈ I_mat i, A i kj.1 kj.2 = α (matCoordIdx m r i kj.1 kj.2)
  have hc10 := aggm25_claim10 h I α
  dsimp only at hc10
  change (1 - probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
        (fun A => E_mat A ∧ hammingWeight (fun i => tribesBool m r (A i)) = h ∧
          (fun i => tribesBool m r (A i)) ∈ I_ptr) /
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat) *
          ((1 / 2 : ℝ) ^ I.card) ≤ _ ∧ _ at hc10
  have hcard_le : (∑ i : Fin m, (I_mat i).card) + I_ptr.card ≤ k := by
    let eI : { p : Fin m × Fin m × Fin r // p.2 ∈ I_mat p.1 } ⊕
          { a : Fin m → Bool // a ∈ I_ptr } ↪ { u : Fin (aggmSize m r) // u ∈ I } :=
      { toFun := fun s => match s with
          | Sum.inl ⟨p, hp⟩ => ⟨matCoordIdx m r p.1 p.2.1 p.2.2, (Finset.mem_filter.mp hp).2⟩
          | Sum.inr ⟨a, ha⟩ => ⟨ptrCoordIdx m r a, (Finset.mem_filter.mp ha).2⟩
        inj' := by
          intro s₁ s₂ h12
          cases s₁ with
          | inl p₁ =>
              cases s₂ with
              | inl p₂ =>
                  have hm := matCoordIdx_injective m r (congrArg Subtype.val h12)
                  congr 1; exact Subtype.ext hm
              | inr a₂ =>
                  exact absurd (congrArg Subtype.val h12)
                    (matCoordIdx_ne_ptrCoordIdx m r p₁.1.1 p₁.1.2.1 p₁.1.2.2 a₂.1)
          | inr a₁ =>
              cases s₂ with
              | inl p₂ =>
                  exact absurd (congrArg Subtype.val h12).symm
                    (matCoordIdx_ne_ptrCoordIdx m r p₂.1.1 p₂.1.2.1 p₂.1.2.2 a₁.1)
              | inr a₂ =>
                  have hp : a₁.1 = a₂.1 := ptrCoordIdx_injective m r (congrArg Subtype.val h12)
                  congr 1; exact Subtype.ext hp }
    have hle := Fintype.card_le_of_embedding eI
    have hmat_card : Fintype.card { p : Fin m × Fin m × Fin r // p.2 ∈ I_mat p.1 } =
        ∑ i : Fin m, (I_mat i).card := by
      let eMat : { p : Fin m × Fin m × Fin r // p.2 ∈ I_mat p.1 } ≃
          (Σ i : Fin m, { kj : Fin m × Fin r // kj ∈ I_mat i }) :=
        { toFun := fun ⟨⟨i, kj⟩, hp⟩ => ⟨i, ⟨kj, hp⟩⟩
          invFun := fun ⟨i, ⟨kj, hp⟩⟩ => ⟨(i, kj), hp⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      rw [Fintype.card_congr eMat, Fintype.card_sigma]
      simp [Fintype.card_coe]
    have hsum : (∑ i : Fin m, (I_mat i).card) + I_ptr.card ≤ I.card := by
      simpa [Fintype.card_sum, Fintype.card_coe, hmat_card] using hle
    exact hsum.trans hI
  have hmat_le : ∑ i : Fin m, (I_mat i).card ≤ 2 ^ (m - 1) := by
    dsimp only [m] at *
    omega
  have hptr_le : I_ptr.card ≤ k := by omega
  let W_ptr := I_ptr.filter fun a => hammingWeight a = h
  have hsum_ptr :
      probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
          (fun A => E_mat A ∧ hammingWeight (fun i => tribesBool m r (A i)) = h ∧
            (fun i => tribesBool m r (A i)) ∈ I_ptr) =
        ∑ a₀ ∈ W_ptr, probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
          (fun A => E_mat A ∧ ∀ i : Fin m, tribesBool m r (A i) = a₀ i) := by
    unfold probEvent
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only
    by_cases hA : E_mat A ∧ hammingWeight (fun i => tribesBool m r (A i)) = h ∧
        (fun i => tribesBool m r (A i)) ∈ I_ptr
    · have hmem : (fun i => tribesBool m r (A i)) ∈ W_ptr :=
        Finset.mem_filter.mpr ⟨hA.2.2, hA.2.1⟩
      have hsumW : (∑ a₀ ∈ W_ptr, if E_mat A ∧ ∀ i : Fin m, tribesBool m r (A i) = a₀ i
          then (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A else 0) =
          (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A := by
        rw [Finset.sum_eq_single (fun i => tribesBool m r (A i))]
        · simp [hA.1]
        · intro a₀ _ hne
          have hf : ¬ (E_mat A ∧ ∀ i : Fin m, tribesBool m r (A i) = a₀ i) :=
            fun hg => hne (funext hg.2).symm
          simp [hf]
        · intro hnot
          exact absurd hmem hnot
      have hleft : (if E_mat A ∧ hammingWeight (fun i => tribesBool m r (A i)) = h ∧
          (fun i => tribesBool m r (A i)) ∈ I_ptr
          then (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A else 0) =
          (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A := by
        simp [hA]
      exact hleft.trans hsumW.symm
    · have hzero : ∀ a₀ ∈ W_ptr, (if E_mat A ∧ ∀ i : Fin m, tribesBool m r (A i) = a₀ i
          then (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A else 0) = 0 := by
        intro a₀ ha₀
        have hf : ¬ (E_mat A ∧ ∀ i : Fin m, tribesBool m r (A i) = a₀ i) := by
          intro hgood
          have heq : (fun i => tribesBool m r (A i)) = a₀ := funext hgood.2
          rw [← heq] at ha₀
          exact hA ⟨hgood.1, (Finset.mem_filter.mp ha₀).2, (Finset.mem_filter.mp ha₀).1⟩
        simp [hf]
      have hleft0 : (if E_mat A ∧ hammingWeight (fun i => tribesBool m r (A i)) = h ∧
          (fun i => tribesBool m r (A i)) ∈ I_ptr
          then (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A else 0) = 0 := by
        simp [hA]
      exact hleft0.trans (Finset.sum_eq_zero hzero).symm
  have hE_pos : 0 < probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat := by
    rw [unifProbDist_fin_eq_prodSeq, probEvent_prodSeq_forall m
      (fun _ => unifProbDist (Fin m → Fin r → Bool))
      (fun i M => ∀ kj ∈ I_mat i, M kj.1 kj.2 = α (matCoordIdx m r i kj.1 kj.2))]
    refine Finset.prod_pos fun i _ => ?_
    let eMat : (Fin m → Fin r → Bool) ≃ (Fin m × Fin r → Bool) :=
      { toFun := fun M kj => M kj.1 kj.2
        invFun := fun g k j => g (k, j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hev : probEvent (unifProbDist (Fin m → Fin r → Bool))
        (fun M => ∀ kj ∈ I_mat i, M kj.1 kj.2 = α (matCoordIdx m r i kj.1 kj.2)) =
        probEvent (unifProbDist (Fin m × Fin r → Bool))
          (fun g => ∀ kj ∈ I_mat i, g kj = α (matCoordIdx m r i kj.1 kj.2)) := by
      rw [← mapProbDist_equiv_unif eMat, probEvent_mapProbDist]; rfl
    rw [hev, probEvent_unif_fun_restrict]
    positivity
  have hterm_le : ∀ a₀ ∈ W_ptr,
      probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
          (fun A => E_mat A ∧ ∀ i : Fin m, tribesBool m r (A i) = a₀ i) ≤
        2 * (1 / 2 : ℝ) ^ h * probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat := by
    intro a₀ ha₀
    exact aggm25_cond_a_prob_le hh I_mat (fun i k j => α (matCoordIdx m r i k j)) hmat_le a₀
      (Finset.mem_filter.mp ha₀).2
  have hratio_le :
      probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
          (fun A => E_mat A ∧ hammingWeight (fun i => tribesBool m r (A i)) = h ∧
            (fun i => tribesBool m r (A i)) ∈ I_ptr) /
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat ≤
        (k : ℝ) * (1 / 2 : ℝ) ^ (h - 1) := by
    rw [div_le_iff₀ hE_pos, hsum_ptr]
    have hsum_le :
        ∑ a₀ ∈ W_ptr, probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => E_mat A ∧ ∀ i : Fin m, tribesBool m r (A i) = a₀ i) ≤
          (W_ptr.card : ℝ) * (2 * (1 / 2 : ℝ) ^ h *
            probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat) := by
      calc
        ∑ a₀ ∈ W_ptr, _ ≤ ∑ _a₀ ∈ W_ptr, (2 * (1 / 2 : ℝ) ^ h *
            probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat) :=
          Finset.sum_le_sum hterm_le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hW_le : (W_ptr.card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hptr_le
    have hpow_h : (1 / 2 : ℝ) ^ (h - 1) = 2 * (1 / 2 : ℝ) ^ h := by
      conv_rhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
      ring
    rw [hpow_h]
    have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ h *
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat := by
      exact mul_nonneg (by positivity) hE_pos.le
    calc
      ∑ a₀ ∈ W_ptr, _ ≤ (W_ptr.card : ℝ) * (2 * (1 / 2 : ℝ) ^ h *
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat) := hsum_le
      _ ≤ (k : ℝ) * (2 * (1 / 2 : ℝ) ^ h *
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat) :=
          mul_le_mul_of_nonneg_right hW_le hnn
      _ = (k : ℝ) * (2 * (1 / 2 : ℝ) ^ h) *
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat := by ring
  have hpowI : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ I.card := by positivity
  have hsub1 : 1 - (k : ℝ) * (1 / 2 : ℝ) ^ (h - 1) ≤
      1 - probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
          (fun A => E_mat A ∧ hammingWeight (fun i => tribesBool m r (A i)) = h ∧
            (fun i => tribesBool m r (A i)) ∈ I_ptr) /
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat := by
    linarith [hratio_le]
  have hadd1 : 1 + probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
          (fun A => E_mat A ∧ hammingWeight (fun i => tribesBool m r (A i)) = h ∧
            (fun i => tribesBool m r (A i)) ∈ I_ptr) /
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool)) E_mat ≤
      1 + (k : ℝ) * (1 / 2 : ℝ) ^ (h - 1) := by
    linarith [hratio_le]
  exact ⟨(mul_le_mul_of_nonneg_right hsub1 hpowI).trans hc10.1,
    hc10.2.trans (mul_le_mul_of_nonneg_right hadd1 hpowI)⟩

/-- Helper lifting integer power bound `(k ^ p : ℕ) ≤ N` to `(k : ℝ) ≤ (N : ℝ) ^ (1 / (p : ℝ))`. -/
theorem nat_le_rpow_of_pow_le {k N p : ℕ} (hp : 1 ≤ p) (hk : k ^ p ≤ N) :
    (k : ℝ) ≤ (N : ℝ) ^ (1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hr_nn : 0 ≤ (N : ℝ) ^ (1 / (p : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  refine le_of_pow_le_pow_left₀ (by omega : p ≠ 0) hr_nn ?_
  rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / (p : ℝ))) p,
    ← Real.rpow_mul (Nat.cast_nonneg N), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  exact_mod_cast hk

/-- Helper lifting `((num : ℝ) / den) ^ p * (N : ℝ) ^ w ≤ 1` (`1 ≤ p, N, den`) to
`num / den ≤ (N : ℝ) ^ (-(w : ℝ) / p)`. -/
theorem div_le_rpow_neg_of_pow_mul_le {num den : ℝ} {N p w : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N)
    (_hnum : 0 ≤ num) (_hden : 0 < den)
    (hpow : (num / den) ^ p * (N : ℝ) ^ w ≤ 1) :
    num / den ≤ (N : ℝ) ^ (-(w : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hr_nn : 0 ≤ (N : ℝ) ^ (-(w : ℝ) / (p : ℝ)) := Real.rpow_nonneg hN_pos.le _
  refine le_of_pow_le_pow_left₀ (by omega : p ≠ 0) hr_nn ?_
  rw [← Real.rpow_natCast ((N : ℝ) ^ (-(w : ℝ) / (p : ℝ))) p,
    ← Real.rpow_mul hN_pos.le]
  have hexp : (-(w : ℝ) / (p : ℝ)) * (p : ℝ) = -(w : ℝ) := by
    field_simp [hp_pos.ne']
  rw [hexp, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
  have hNw_pos : (0 : ℝ) < (N : ℝ) ^ w := by positivity
  rw [← one_div, le_div_iff₀ hNw_pos]
  exact hpow

/-- Polynomial bound for `Lemma 6`: `32 * ((4 * h^2 + 1) * 2^(2h))^2 ≤ 2^(5 * (h - 1))` for `40 ≤ h`. -/
theorem lemma6_block_sq_le : ∀ {h : ℕ}, 40 ≤ h →
    32 * ((4 * h ^ 2 + 1) * 2 ^ (2 * h)) ^ 2 ≤ 2 ^ (5 * (h - 1))
  | h, hh => by
      have hsub : ∀ {t : ℕ}, 40 ≤ t → 32 * (4 * t ^ 2 + 1) ^ 2 ≤ 2 ^ (t - 5) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => decide
        | succ t ht ih =>
            have hstep : 32 * (4 * (t + 1) ^ 2 + 1) ^ 2 ≤ 2 * (32 * (4 * t ^ 2 + 1) ^ 2) := by
              nlinarith
            have heq : (t + 1 - 5) = (t - 5) + 1 := by omega
            rw [heq, pow_succ' 2 (t - 5)]
            exact hstep.trans (Nat.mul_le_mul_left 2 ih)
      have h1 := hsub hh
      calc
        32 * ((4 * h ^ 2 + 1) * 2 ^ (2 * h)) ^ 2
            = 32 * (4 * h ^ 2 + 1) ^ 2 * 2 ^ (4 * h) := by
              rw [mul_pow, ← pow_mul]
              ring_nf
        _ ≤ 2 ^ (h - 5) * 2 ^ (4 * h) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (5 * (h - 1)) := by
              rw [← pow_add]
              congr 1; omega

/-- **Weak Refutation Lemma (`Lemma 6`, `aggm25_lemma6`):**
For all `h ≥ 40`, letting `n := aggmSize (2 * h) (tribesCols (2 * h))` and
`k := ⌊n^{1/5}⌋`, `aggmDist h` is multiplicative `(n^{-1/5}, k)`-independent (and
`AlmostKWiseIndep` at `(1 + 2 k) * k * 2^{-(h-1)}`), while the constructive `O(log² n)`-width
monotone DNF `aggmDNF h` distinguishes it from uniform with advantage at least `1 / (8 * √h)`. -/
theorem aggm25_lemma6 {h : ℕ} (hh : 40 ≤ h) :
    let m := 2 * h
    let n := aggmSize m (tribesCols m)
    let k := Nat.floor ((n : ℝ) ^ (1 / 5 : ℝ))
    let ε₀ : ℝ := (k : ℝ) * (1 / 2 : ℝ) ^ (h - 1)
    IsMultEpsKIndep (aggmDist h) ((n : ℝ) ^ (-(1 / 5 : ℝ))) k ∧
      AlmostKWiseIndep (aggmDist h) (fun i x => x i) k ((1 + 2 * (k : ℝ)) * ε₀) ∧
      (∀ x, (aggmDNF h).eval x = aggmF h x) ∧
      (aggmDNF h).hasWidth ((h + 1) * (2 * h) + 1) ∧
      1 / (8 * Real.sqrt (h : ℝ)) ≤
        probEvent (aggmDist h) (fun x => (aggmDNF h).eval x = true) -
          probEvent (unifProbDist (Fin n → Bool)) (fun u => (aggmDNF h).eval u = true) := by
  intro m n k ε₀
  have hh1 : 1 ≤ h := by omega
  have hrm : tribesCols m ≤ 2 ^ m := tribesCols_le_two_pow m
  have hn_hi : n ≤ (4 * h ^ 2 + 1) * 2 ^ m := by
    dsimp only [n, aggmSize]
    calc
      m * (m * tribesCols m) + 2 ^ m ≤ m * (m * 2 ^ m) + 2 ^ m := by gcongr
      _ = (4 * h ^ 2 + 1) * 2 ^ m := by dsimp only [m]; ring
  have hn_lo : 2 ^ m ≤ n := by
    dsimp only [n, aggmSize]; omega
  have hn_pos : 1 ≤ n := (Nat.one_le_pow m 2 (by omega)).trans hn_lo
  have hblk := lemma6_block_sq_le hh
  have hn_sq32 : 32 * n ^ 2 ≤ 2 ^ (5 * (h - 1)) :=
    (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hn_hi 2)).trans hblk
  have hn_sq : n ^ 2 ≤ 2 ^ (5 * (h - 1)) := (Nat.le_mul_of_pos_left _ (by omega)).trans hn_sq32
  have hk_pow : k ^ 5 ≤ n := by
    have hk_r : (k : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
    have hpow5 : ((k : ℝ) ^ 5) ≤ ((n : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) hk_r 5
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 5,
      ← Real.rpow_mul (Nat.cast_nonneg n), show (1 / 5 : ℝ) * ((5 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one] at hpow5
    exact_mod_cast hpow5
  have hk_le_2m1 : k ≤ 2 ^ (m - 1) := by
    have h_k5 : k ^ 5 ≤ (2 ^ (2 * h - 1)) ^ 5 := by
      calc
        k ^ 5 ≤ n := hk_pow
        _ ≤ n ^ 2 := Nat.le_self_pow (by omega) n
        _ ≤ 2 ^ (5 * (h - 1)) := hn_sq
        _ ≤ 2 ^ (5 * (2 * h - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2 ^ (2 * h - 1)) ^ 5 := by rw [← pow_mul, mul_comm 5 _]
    have hk_r : (k : ℝ) ≤ ((2 ^ (2 * h - 1) : ℕ) : ℝ) :=
      le_of_pow_le_pow_left₀ (by omega : (5 : ℕ) ≠ 0) (by positivity) (by exact_mod_cast h_k5)
    exact_mod_cast hk_r
  have hmult := aggm25_lemma8 hh1 hk_le_2m1
  have heps_le : ε₀ ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    have hden : (0 : ℝ) < (2 ^ (h - 1) : ℕ) := by positivity
    have heq0 : ε₀ = (k : ℝ) / ((2 ^ (h - 1) : ℕ) : ℝ) := by
      dsimp only [ε₀]; push_cast; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [heq0]
    have hsub := div_le_rpow_neg_of_pow_mul_le (p := 5) (w := 1) (by omega) hn_pos
      (Nat.cast_nonneg k) hden (by
        have hpowN : (k ^ 5 * n : ℝ) ≤ ((2 ^ (h - 1) : ℕ) ^ 5 : ℝ) := by
          have hnat : k ^ 5 * n ≤ (2 ^ (h - 1)) ^ 5 := by
            calc
              k ^ 5 * n ≤ n * n := Nat.mul_le_mul_right n hk_pow
              _ = n ^ 2 := by ring
              _ ≤ 2 ^ (5 * (h - 1)) := hn_sq
              _ = (2 ^ (h - 1)) ^ 5 := by rw [← pow_mul, mul_comm]
          exact_mod_cast hnat
        rw [pow_one, div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
        exact hpowN)
    convert hsub using 2
    norm_num
  have hmult_n : IsMultEpsKIndep (aggmDist h) ((n : ℝ) ^ (-(1 / 5 : ℝ))) k :=
    hmult.mono heps_le le_rfl
  have hk_eps0_half : (k : ℝ) * ε₀ ≤ 1 / 2 := by
    refine le_of_pow_le_pow_left₀ (by omega : (5 : ℕ) ≠ 0) (by norm_num) ?_
    have hnat : 32 * k ^ 10 ≤ 2 ^ (5 * (h - 1)) := by
      calc
        32 * k ^ 10 = 32 * (k ^ 5) ^ 2 := by ring
        _ ≤ 32 * n ^ 2 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hk_pow 2)
        _ ≤ 2 ^ (5 * (h - 1)) := hn_sq32
    have hR : (32 : ℝ) * (k : ℝ) ^ 10 ≤ (2 : ℝ) ^ (5 * (h - 1)) := by exact_mod_cast hnat
    have hinv : ((1 / 2 : ℝ) ^ (h - 1)) ^ 5 = ((2 : ℝ) ^ (5 * (h - 1)))⁻¹ := by
      rw [← pow_mul, mul_comm (h - 1) 5, one_div, inv_pow]
    have hpow_lhs : ((k : ℝ) * ε₀) ^ 5 = (k : ℝ) ^ 10 / (2 : ℝ) ^ (5 * (h - 1)) := by
      dsimp only [ε₀]
      rw [mul_pow, mul_pow, hinv, div_eq_mul_inv]
      ring
    rw [hpow_lhs, div_le_iff₀ (by positivity)]
    have hhalf5 : (1 / 2 : ℝ) ^ 5 = (32 : ℝ)⁻¹ := by norm_num
    rw [hhalf5]
    nlinarith
  have hε₀_nn : 0 ≤ ε₀ := by dsimp only [ε₀]; positivity
  have hak := hmult.toAlmostKWiseIndep hε₀_nn hk_eps0_half
  obtain ⟨hspec_ev, hspec_w, _⟩ := aggmDNF_spec hh1
  have hadv := aggm25_lemma7 hh1
  have hev_d : probEvent (aggmDist h) (fun x => (aggmDNF h).eval x = true) =
      probEvent (aggmDist h) (fun x => aggmF h x = true) := by
    unfold probEvent; simp_rw [hspec_ev]
  have hev_u : probEvent (unifProbDist (Fin n → Bool)) (fun u => (aggmDNF h).eval u = true) =
      probEvent (unifProbDist (Fin n → Bool)) (fun u => aggmF h u = true) := by
    unfold probEvent; simp_rw [hspec_ev]
  rw [hev_d, hev_u]
  exact ⟨hmult_n, hak, hspec_ev, hspec_w, hadv⟩

end DistributionAndLemmas

/-! ## Section 4: Constructive `Lemma 12` DNF Compiler & Universal `Theorem 1` (`∀ N ≥ 2^380`) -/

section AmplificationAndTheorem1

/-- Majority/threshold indicator `threshBool t α v` checking `t * α ≤ ∑ b, boolInd (v b)`. -/
noncomputable def threshBool (t : ℕ) (α : ℝ) (v : Fin t → Bool) : Bool :=
  decide ((t : ℝ) * α ≤ ∑ b : Fin t, boolInd (v b))

/-- `threshBool t α` is monotone on `{0,1}^t`. -/
theorem threshBool_monotone (t : ℕ) (α : ℝ) {v₁ v₂ : Fin t → Bool}
    (hle : ∀ b : Fin t, v₁ b = true → v₂ b = true)
    (h1 : threshBool t α v₁ = true) : threshBool t α v₂ = true := by
  unfold threshBool at h1 ⊢
  rw [decide_eq_true_eq] at h1 ⊢
  refine h1.trans (Finset.sum_le_sum fun b _ => ?_)
  cases hb1 : v₁ b
  · cases hb2 : v₂ b <;> simp [boolInd]
  · simp [hle b hb1, boolInd]

/-- Embed a term `T : Term n` into block `b : Fin t` of a flattened `t * n`-bit vector. -/
def liftBlockTerm (t n : ℕ) (b : Fin t) (T : Term n) : Term (t * n) :=
  T.map fun l => ⟨finProdFinEquiv (b, l.var), l.pos⟩

/-- Exact evaluation and literal-polarity preservation of `liftBlockTerm`. -/
theorem liftBlockTerm_spec (t n : ℕ) (b : Fin t) (T : Term n) (xs : Fin t → Fin n → Bool) :
    (liftBlockTerm t n b T).length = T.length ∧
      ((∀ l ∈ T, l.pos = true) → ∀ l ∈ liftBlockTerm t n b T, l.pos = true) ∧
      Term.eval (flattenFunEquiv t n xs) (liftBlockTerm t n b T) = Term.eval (xs b) T := by
  refine ⟨by simp [liftBlockTerm], ?_, ?_⟩
  · intro hpos l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    exact hpos l₀ hl₀
  · unfold liftBlockTerm Term.eval Lit.eval
    rw [List.all_map]
    congr 1
    funext l
    dsimp only [Function.comp_apply, flattenFunEquiv, Equiv.coe_fn_mk]
    rw [finProdFinEquiv.symm_apply_apply]

/-- Conjunction of lifted block DNF choices across a list `H : List (Fin t)` of active blocks. -/
def dnfChoices (t n : ℕ) (D : DNF n) : List (Fin t) → List (Term (t * n))
  | [] => [[]]
  | b :: rest =>
      (D.map (liftBlockTerm t n b)).flatMap fun T =>
        (dnfChoices t n D rest).map fun T' => T ++ T'

/-- Specification of `dnfChoices`: width `≤ |H| * ℓ`, positive literals, and exact evaluation. -/
theorem dnfChoices_spec (t n ℓ : ℕ) (D : DNF n) (hw : D.hasWidth ℓ)
    (hpos : ∀ T ∈ D, ∀ l ∈ T, l.pos = true) :
    ∀ (H : List (Fin t)) (xs : Fin t → Fin n → Bool),
      (∀ T ∈ dnfChoices t n D H, T.length ≤ H.length * ℓ ∧ ∀ l ∈ T, l.pos = true) ∧
      ((∃ T ∈ dnfChoices t n D H, Term.eval (flattenFunEquiv t n xs) T = true) ↔
        ∀ b ∈ H, D.eval (xs b) = true)
  | [], xs => by
      refine ⟨fun T hT => ?_, ?_⟩
      · simp [dnfChoices] at hT; subst hT; simp
      · simp [dnfChoices, Term.eval]
  | b :: rest, xs => by
      have ih := dnfChoices_spec t n ℓ D hw hpos rest xs
      refine ⟨fun T hT => ?_, ?_⟩
      · simp only [dnfChoices, List.mem_flatMap, List.mem_map] at hT
        obtain ⟨Tb, ⟨T₀, hT₀, rfl⟩, T', hT', rfl⟩ := hT
        obtain ⟨hlen', hpos'⟩ := ih.1 T' hT'
        have hsp := liftBlockTerm_spec t n b T₀ xs
        refine ⟨?_, ?_⟩
        · have hT₀_le : T₀.length ≤ ℓ := hw T₀ hT₀
          rw [List.length_append, hsp.1, List.length_cons]
          calc
            T₀.length + T'.length ≤ ℓ + rest.length * ℓ := Nat.add_le_add hT₀_le hlen'
            _ = (rest.length + 1) * ℓ := by ring
        · intro l hl
          rcases List.mem_append.mp hl with h1 | h2
          · exact hsp.2.1 (hpos T₀ hT₀) l h1
          · exact hpos' l h2
      · constructor
        · rintro ⟨T, hT, hTev⟩ b' hb'
          simp only [dnfChoices, List.mem_flatMap, List.mem_map] at hT
          obtain ⟨Tb, ⟨T₀, hT₀, rfl⟩, T', hT', rfl⟩ := hT
          have hev_app : Term.eval (flattenFunEquiv t n xs) (liftBlockTerm t n b T₀) = true ∧
              Term.eval (flattenFunEquiv t n xs) T' = true := by
            simpa [Term.eval] using hTev
          rcases List.mem_cons.mp hb' with hbeq | hrest
          · rw [hbeq]
            have hsp := (liftBlockTerm_spec t n b T₀ xs).2.2
            rw [hsp] at hev_app
            exact List.any_eq_true.mpr ⟨T₀, hT₀, hev_app.1⟩
          · exact ih.2.mp ⟨T', hT', hev_app.2⟩ b' hrest
        · intro hall
          have hDb := hall b (List.mem_cons_self)
          obtain ⟨T₀, hT₀, hT₀_ev⟩ := List.any_eq_true.mp hDb
          obtain ⟨T', hT', hT'_ev⟩ := ih.2.mpr fun b' hb' => hall b' (List.mem_cons_of_mem _ hb')
          refine ⟨liftBlockTerm t n b T₀ ++ T', ?_, ?_⟩
          · simp only [dnfChoices, List.mem_flatMap, List.mem_map]
            exact ⟨liftBlockTerm t n b T₀, ⟨T₀, hT₀, rfl⟩, T', hT', rfl⟩
          · have hsp := (liftBlockTerm_spec t n b T₀ xs).2.2
            rw [← hsp] at hT₀_ev
            simpa [Term.eval] using And.intro hT₀_ev hT'_ev

/-- **Constructive `Lemma 12` DNF Compiler (`compDNF`):**
Compiles `g ◦ D^t` for any monotone outer `g` and `ℓ`-DNF `D` into a concrete `(t * ℓ)`-DNF
preserving positive literals. -/
def compDNF (t n : ℕ) (g : (Fin t → Bool) → Bool) (D : DNF n) : DNF (t * n) :=
  ((allVecs t).filter g).flatMap fun v =>
    dnfChoices t n D ((List.finRange t).filter (fun b => v b))

/-- **Lemma 12 (`aggm25_lemma12_compDNF`):**
`compDNF t n g D` computes `g ◦ D^t`, has width `≤ t * ℓ`, and preserves positive literals. -/
theorem aggm25_lemma12_compDNF (t n ℓ : ℕ) (g : (Fin t → Bool) → Bool) (D : DNF n)
    (hg_mono : ∀ v₁ v₂ : Fin t → Bool, (∀ b, v₁ b = true → v₂ b = true) → g v₁ = true → g v₂ = true)
    (hw : D.hasWidth ℓ) (hpos : ∀ T ∈ D, ∀ l ∈ T, l.pos = true) :
    (∀ xs : Fin t → Fin n → Bool,
      (compDNF t n g D).eval (flattenFunEquiv t n xs) = g (fun b => D.eval (xs b))) ∧
      (compDNF t n g D).hasWidth (t * ℓ) ∧
      ∀ T ∈ compDNF t n g D, ∀ l ∈ T, l.pos = true := by
  have hwp : (compDNF t n g D).hasWidth (t * ℓ) ∧
      ∀ T ∈ compDNF t n g D, ∀ l ∈ T, l.pos = true := by
    have h1 : ∀ T ∈ compDNF t n g D, T.length ≤ t * ℓ ∧ ∀ l ∈ T, l.pos = true := by
      intro T hT
      unfold compDNF at hT
      simp only [List.mem_flatMap, List.mem_filter] at hT
      obtain ⟨v, _, hTc⟩ := hT
      set H := (List.finRange t).filter (fun b => v b)
      have hHlen : H.length ≤ t := ((List.filter_sublist).length_le).trans (by simp)
      obtain ⟨hlen, hpl⟩ := (dnfChoices_spec t n ℓ D hw hpos H (fun _ _ => false)).1 T hTc
      exact ⟨hlen.trans (Nat.mul_le_mul_right ℓ hHlen), hpl⟩
    exact ⟨fun T hT => (h1 T hT).1, fun T hT => (h1 T hT).2⟩
  refine ⟨?_, hwp.1, hwp.2⟩
  intro xs
  have hev_iff : (compDNF t n g D).eval (flattenFunEquiv t n xs) = true ↔
      g (fun b => D.eval (xs b)) = true := by
    constructor
    · intro h
      unfold compDNF DNF.eval at h
      simp only [List.any_eq_true, List.mem_flatMap, List.mem_filter] at h
      obtain ⟨T, ⟨v, ⟨_, hgv⟩, hTc⟩, hTev⟩ := h
      set H := (List.finRange t).filter (fun b => v b)
      have hblocks := (dnfChoices_spec t n ℓ D hw hpos H xs).2.mp ⟨T, hTc, hTev⟩
      refine hg_mono v (fun b => D.eval (xs b)) (fun b hb => ?_) hgv
      exact hblocks b (List.mem_filter.mpr ⟨List.mem_finRange b, hb⟩)
    · intro hg
      let v : Fin t → Bool := fun b => D.eval (xs b)
      set H := (List.finRange t).filter (fun b => v b)
      have hblocks : ∀ b ∈ H, D.eval (xs b) = true := fun b hb => by
        simpa [H, v] using (List.mem_filter.mp hb).2
      obtain ⟨T, hT, hTev⟩ := (dnfChoices_spec t n ℓ D hw hpos H xs).2.mpr hblocks
      unfold compDNF DNF.eval
      refine List.any_eq_true.mpr ⟨T, List.mem_flatMap.mpr ⟨v, ?_, hT⟩, hTev⟩
      exact List.mem_filter.mpr ⟨mem_allVecs v, hg⟩
  cases h1 : (compDNF t n g D).eval (flattenFunEquiv t n xs) <;> cases h2 : g (fun b => D.eval (xs b))
  · rfl
  · exact absurd (hev_iff.mpr h2) (by simp [h1])
  · exact absurd (hev_iff.mp h1) (by simp [h2])
  · rfl

/-- Embed an `n₀`-variable DNF `F` into `N ≥ n₀` variables via prefix inclusion `i ↦ ⟨i.val, _⟩`. -/
def liftPrefixDNF {n₀ N : ℕ} (hle : n₀ ≤ N) (F : DNF n₀) : DNF N :=
  F.map (List.map fun l => ⟨⟨l.var.val, lt_of_lt_of_le l.var.isLt hle⟩, l.pos⟩)

/-- Exact prefix evaluation invariance of `liftPrefixDNF`. -/
theorem liftPrefixDNF_eval {n₀ N : ℕ} (hle : n₀ ≤ N) (F : DNF n₀) (z : Fin N → Bool) :
    (liftPrefixDNF hle F).eval z =
      F.eval (fun i : Fin n₀ => z ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) := by
  unfold liftPrefixDNF DNF.eval Term.eval Lit.eval
  rw [List.any_map]
  congr 1
  funext T
  simp only [Function.comp_def, List.all_map]

/-- `liftPrefixDNF` preserves DNF width, positive literals, and evaluation on the prefix. -/
theorem liftPrefixDNF_spec {n₀ N : ℕ} (hle : n₀ ≤ N) (F : DNF n₀) (k : ℕ)
    (hw : F.hasWidth k) (hpos : ∀ T ∈ F, ∀ l ∈ T, l.pos = true) :
    (liftPrefixDNF hle F).hasWidth k ∧
      (∀ T ∈ liftPrefixDNF hle F, ∀ l ∈ T, l.pos = true) ∧
      ∀ z : Fin N → Bool, (liftPrefixDNF hle F).eval z =
        F.eval (fun i : Fin n₀ => z ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) := by
  refine ⟨?_, ?_, liftPrefixDNF_eval hle F⟩
  · intro T hT
    obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp hT
    rw [List.length_map]
    exact hw T₀ hT₀
  · intro T hT l hl
    obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp hT
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    exact hpos T₀ hT₀ l₀ hl₀

/-- Coordinate-reindexing equivalence `(Fin (n₀ + (N - n₀)) → Bool) ≃ (Fin N → Bool)` for `n₀ ≤ N`. -/
def padMapEquiv {n₀ N : ℕ} (hle : n₀ ≤ N) :
    (Fin (n₀ + (N - n₀)) → Bool) ≃ (Fin N → Bool) :=
  Equiv.piCongrLeft (fun _ => Bool) (finCongr (Nat.add_sub_of_le hle))

/-- Padding a distribution `D` on `n₀` bits to `N ≥ n₀` bits with independent uniform bits. -/
noncomputable def padPrefixDist {n₀ N : ℕ} (hle : n₀ ≤ N) (D : ProbDist (Fin n₀ → Bool)) :
    ProbDist (Fin N → Bool) :=
  mapProbDist (padMapEquiv hle) (padUniformDist n₀ (N - n₀) D)

/-- Specification of `padPrefixDist`: preserves `IsMultEpsKIndep` and preserves the acceptance
probability of `liftPrefixDNF hle F` against both `D` and uniform. -/
theorem padPrefixDist_spec {n₀ N k : ℕ} (hle : n₀ ≤ N) {D : ProbDist (Fin n₀ → Bool)}
    {ε : ℝ} (hD : IsMultEpsKIndep D ε k) (F : DNF n₀) :
    IsMultEpsKIndep (padPrefixDist hle D) ε k ∧
      probEvent (padPrefixDist hle D) (fun z => (liftPrefixDNF hle F).eval z = true) =
        probEvent D (fun x => F.eval x = true) ∧
      probEvent (unifProbDist (Fin N → Bool)) (fun u => (liftPrefixDNF hle F).eval u = true) =
        probEvent (unifProbDist (Fin n₀ → Bool)) (fun x => F.eval x = true) := by
  let idxEq : Fin (n₀ + (N - n₀)) ≃ Fin N := finCongr (Nat.add_sub_of_le hle)
  have hpad : IsMultEpsKIndep (padUniformDist n₀ (N - n₀) D) ε k :=
    padUniformDist_isMultEpsKIndep hD
  have hmult : IsMultEpsKIndep (padPrefixDist hle D) ε k := by
    unfold padPrefixDist
    intro I hI α
    let I' : Finset (Fin (n₀ + (N - n₀))) := Finset.univ.filter fun j => idxEq j ∈ I
    have hcard : I'.card = I.card := by
      let eI : { j // j ∈ I' } ≃ { u // u ∈ I } :=
        { toFun := fun ⟨j, hj⟩ => ⟨idxEq j, (Finset.mem_filter.mp hj).2⟩
          invFun := fun ⟨u, hu⟩ => ⟨idxEq.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using hu⟩⟩
          left_inv := fun ⟨j, _⟩ => Subtype.ext (idxEq.symm_apply_apply j)
          right_inv := fun ⟨u, _⟩ => Subtype.ext (idxEq.apply_symm_apply u) }
      simpa [Fintype.card_coe] using Fintype.card_congr eI
    have hev : probEvent (mapProbDist (padMapEquiv hle) (padUniformDist n₀ (N - n₀) D))
          (fun z => ∀ u ∈ I, z u = α u) =
        probEvent (padUniformDist n₀ (N - n₀) D)
          (fun w => ∀ j ∈ I', w j = α (idxEq j)) := by
      rw [probEvent_mapProbDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun w _ => ?_
      have hiff : (∀ u ∈ I, padMapEquiv hle w u = α u) ↔ ∀ j ∈ I', w j = α (idxEq j) := by
        constructor
        · intro h j hj
          have hu := h (idxEq j) (Finset.mem_filter.mp hj).2
          have hbw : padMapEquiv hle w (idxEq j) = w j := by
            change w (idxEq.symm (idxEq j)) = w j
            rw [idxEq.symm_apply_apply]
          rwa [hbw] at hu
        · intro h u hu
          have hj : idxEq.symm u ∈ I' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩
          have h1 := h (idxEq.symm u) hj
          simpa [padMapEquiv, Equiv.piCongrLeft, idxEq] using h1
      by_cases h1 : ∀ u ∈ I, padMapEquiv hle w u = α u
      · simp only [eq_true h1, eq_true (hiff.mp h1), ite_true]
      · simp only [eq_false h1, eq_false (mt hiff.mpr h1), ite_false]
    rw [hev, ← hcard]
    exact hpad I' (by omega) (fun j => α (idxEq j))
  have heval_fn : ∀ (x : Fin n₀ → Bool) (y : Fin (N - n₀) → Bool),
      (liftPrefixDNF hle F).eval (padMapEquiv hle (padBitsEquiv n₀ (N - n₀) (x, y))) = F.eval x := by
    intro x y
    rw [liftPrefixDNF_eval]
    congr 1
    funext i
    change padBitsEquiv n₀ (N - n₀) (x, y) (idxEq.symm ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) = x i
    have hidx : idxEq.symm ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ =
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ :=
      Fin.ext rfl
    rw [hidx]
    simp [padBitsEquiv, i.isLt]
  have hprob_pad : ∀ P : ProbDist (Fin n₀ → Bool),
      probEvent (padPrefixDist hle P) (fun z => (liftPrefixDNF hle F).eval z = true) =
        probEvent P (fun x => F.eval x = true) := by
    intro P
    unfold padPrefixDist padUniformDist
    rw [probEvent_mapProbDist, probEvent_mapProbDist]
    have hcong : probEvent (prodJoint P (unifProbDist (Fin (N - n₀) → Bool)))
          (fun xy => (liftPrefixDNF hle F).eval (padMapEquiv hle (padBitsEquiv n₀ (N - n₀) xy)) = true) =
        probEvent (prodJoint P (unifProbDist (Fin (N - n₀) → Bool)))
          (fun xy => F.eval xy.1 = true) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
      dsimp only
      simp only [heval_fn x y]
    rw [hcong, ← probEvent_fstMargin _ (fun x => F.eval x = true), fstMargin_prodJoint]
  have hunif_eq : padPrefixDist hle (unifProbDist (Fin n₀ → Bool)) = unifProbDist (Fin N → Bool) := by
    unfold padPrefixDist padUniformDist
    rw [← unifProbDist_prod_eq_prodJoint, mapProbDist_equiv_unif (padBitsEquiv n₀ (N - n₀)),
      mapProbDist_equiv_unif (padMapEquiv hle)]
  have hprob_u := hprob_pad (unifProbDist (Fin n₀ → Bool))
  rw [hunif_eq] at hprob_u
  exact ⟨hmult, hprob_pad D, hprob_u⟩

/-- Total non-padded bit-length `(512 * h) * aggmSize (2 * h) (tribesCols (2 * h))` in `Thm 1`. -/
noncomputable def blockBits (h : ℕ) : ℕ :=
  (512 * h) * aggmSize (2 * h) (tribesCols (2 * h))

/-- Explicit elementary upper envelope for `blockBits h`. -/
def blockBitsBound (h : ℕ) : ℕ :=
  512 * h * (4 * h ^ 2 + 1) * 2 ^ (2 * h)

/-- Elementary bounds `2^(2h) ≤ blockBits h ≤ blockBitsBound h` for `1 ≤ h`. -/
theorem blockBits_bounds {h : ℕ} (hh : 1 ≤ h) :
    2 ^ (2 * h) ≤ blockBits h ∧ blockBits h ≤ blockBitsBound h := by
  have hr : tribesCols (2 * h) ≤ 2 ^ (2 * h) := tribesCols_le_two_pow (2 * h)
  have h1 : 2 ^ (2 * h) ≤ aggmSize (2 * h) (tribesCols (2 * h)) := by
    unfold aggmSize; omega
  have h2 : aggmSize (2 * h) (tribesCols (2 * h)) ≤ (4 * h ^ 2 + 1) * 2 ^ (2 * h) := by
    unfold aggmSize
    calc
      2 * h * (2 * h * tribesCols (2 * h)) + 2 ^ (2 * h)
          ≤ 2 * h * (2 * h * 2 ^ (2 * h)) + 2 ^ (2 * h) := by gcongr
      _ = (4 * h ^ 2 + 1) * 2 ^ (2 * h) := by ring
  refine ⟨?_, ?_⟩
  · unfold blockBits
    calc
      2 ^ (2 * h) ≤ aggmSize (2 * h) (tribesCols (2 * h)) := h1
      _ = 1 * aggmSize (2 * h) (tribesCols (2 * h)) := by ring
      _ ≤ (512 * h) * aggmSize (2 * h) (tribesCols (2 * h)) :=
          Nat.mul_le_mul_right _ (by omega)
  · unfold blockBits blockBitsBound
    calc
      (512 * h) * aggmSize (2 * h) (tribesCols (2 * h))
          ≤ (512 * h) * ((4 * h ^ 2 + 1) * 2 ^ (2 * h)) := Nat.mul_le_mul_left _ h2
      _ = 512 * h * (4 * h ^ 2 + 1) * 2 ^ (2 * h) := by ring

/-- Base value: `blockBitsBound 170 ≤ 2 ^ 380`. -/
theorem blockBitsBound_170_le : blockBitsBound 170 ≤ 2 ^ 380 := by
  have hcoeff : 512 * 170 * (4 * 170 ^ 2 + 1) ≤ 2 ^ 40 := by decide
  calc
    blockBitsBound 170 = (512 * 170 * (4 * 170 ^ 2 + 1)) * 2 ^ (2 * 170) := rfl
    _ ≤ 2 ^ 40 * 2 ^ (2 * 170) := Nat.mul_le_mul_right _ hcoeff
    _ = 2 ^ 380 := by rw [← pow_add]

/-- Inductive bound for `Theorem 1`: for all `h ≥ 170`, letting `N_next = blockBitsBound (h + 1)`,
both `((2 * (512 * h)) ^ 5) * N_next ^ 2 ≤ 2 ^ (5 * (h - 1))` and
`N_next < 2 ^ (5 * (2 * h - 1))` hold. -/
theorem thm1_poly_bounds : ∀ {h : ℕ}, 170 ≤ h →
    let N_next := blockBitsBound (h + 1)
    (2 * (512 * h)) ^ 5 * N_next ^ 2 ≤ 2 ^ (5 * (h - 1)) ∧
      N_next < 2 ^ (5 * (2 * h - 1))
  | h, hh => by
      intro N_next
      have hpoly : ∀ {t : ℕ}, 170 ≤ t →
          (2 * (512 * t)) ^ 5 * (512 * (t + 1) * (4 * (t + 1) ^ 2 + 1)) ^ 2 ≤
            2 ^ (t - 9) := by
        intro t ht
        have hup : ∀ {u : ℕ}, 170 ≤ u → 2 ^ 73 * u ^ 11 ≤ 2 ^ (u - 9) := by
          intro u hu
          induction u, hu using Nat.le_induction with
          | base => decide
          | succ u hu ih =>
              have hrat : 17 * (u + 1) ≤ 18 * u := by omega
              have h11 : (u + 1) ^ 11 ≤ 2 * u ^ 11 := by
                have hpow := Nat.pow_le_pow_left hrat 11
                rw [mul_pow, mul_pow] at hpow
                have hc : (18 : ℕ) ^ 11 ≤ 2 * 17 ^ 11 := by decide
                have h2 : (17 : ℕ) ^ 11 * (u + 1) ^ 11 ≤ (17 : ℕ) ^ 11 * (2 * u ^ 11) := by
                  calc
                    17 ^ 11 * (u + 1) ^ 11 ≤ 18 ^ 11 * u ^ 11 := hpow
                    _ ≤ (2 * 17 ^ 11) * u ^ 11 := Nat.mul_le_mul_right _ hc
                    _ = 17 ^ 11 * (2 * u ^ 11) := by ring
                exact Nat.le_of_mul_le_mul_left h2 (by positivity)
              have heq : (u + 1 - 9) = (u - 9) + 1 := by omega
              rw [heq, pow_succ' 2 (u - 9)]
              calc
                2 ^ 73 * (u + 1) ^ 11 ≤ 2 ^ 73 * (2 * u ^ 11) := Nat.mul_le_mul_left _ h11
                _ = 2 * (2 ^ 73 * u ^ 11) := by ring
                _ ≤ 2 * 2 ^ (u - 9) := Nat.mul_le_mul_left 2 ih
        have hdom : (2 * (512 * t)) ^ 5 * (512 * (t + 1) * (4 * (t + 1) ^ 2 + 1)) ^ 2 ≤
            2 ^ 73 * (t + 1) ^ 11 := by
          have ht1 : t ≤ t + 1 := Nat.le_succ t
          have h41 : 4 * (t + 1) ^ 2 + 1 ≤ 5 * (t + 1) ^ 2 := by nlinarith
          have hc : 2 ^ 68 * 5 ^ 2 ≤ 2 ^ 73 := by decide
          calc
            (2 * (512 * t)) ^ 5 * (512 * (t + 1) * (4 * (t + 1) ^ 2 + 1)) ^ 2
                = 2 ^ 68 * t ^ 5 * (t + 1) ^ 2 * (4 * (t + 1) ^ 2 + 1) ^ 2 := by ring
            _ ≤ 2 ^ 68 * (t + 1) ^ 5 * (t + 1) ^ 2 * (5 * (t + 1) ^ 2) ^ 2 := by
                gcongr
            _ = (2 ^ 68 * 5 ^ 2) * (t + 1) ^ 11 := by ring
            _ ≤ 2 ^ 73 * (t + 1) ^ 11 := Nat.mul_le_mul_right _ hc
        have hu1 : 170 ≤ t + 1 := by omega
        have hlast := (hdom.trans (hup hu1))
        have heq1 : t + 1 - 9 = (t - 9) + 1 := by omega
        rw [heq1, pow_succ' 2 (t - 9)] at hlast
        have hsmall : ∀ {u : ℕ}, 170 ≤ u →
            (2 * (512 * u)) ^ 5 * (512 * (u + 1) * (4 * (u + 1) ^ 2 + 1)) ^ 2 ≤
              2 ^ (u - 9) := by
          intro u hu
          have hstep : 2 ^ 73 * (u + 1) ^ 11 ≤ 2 ^ (u - 9) := by
            have h11' : (u + 1) ^ 11 ≤ 2 * u ^ 11 := by
              have hrat : 17 * (u + 1) ≤ 18 * u := by omega
              have hpow := Nat.pow_le_pow_left hrat 11
              rw [mul_pow, mul_pow] at hpow
              have hc' : (18 : ℕ) ^ 11 ≤ 2 * 17 ^ 11 := by decide
              have h2 : (17 : ℕ) ^ 11 * (u + 1) ^ 11 ≤ (17 : ℕ) ^ 11 * (2 * u ^ 11) := by
                calc
                  17 ^ 11 * (u + 1) ^ 11 ≤ 18 ^ 11 * u ^ 11 := hpow
                  _ ≤ (2 * 17 ^ 11) * u ^ 11 := Nat.mul_le_mul_right _ hc'
                  _ = 17 ^ 11 * (2 * u ^ 11) := by ring
              exact Nat.le_of_mul_le_mul_left h2 (by positivity)
            have h74 : 2 ^ 74 * u ^ 11 ≤ 2 ^ (u - 9) := by
              clear hlast hdom hu1 h11'
              induction u, hu using Nat.le_induction with
              | base => decide
              | succ u hu ih =>
                  have hrat : 17 * (u + 1) ≤ 18 * u := by omega
                  have h11 : (u + 1) ^ 11 ≤ 2 * u ^ 11 := by
                    have hpow := Nat.pow_le_pow_left hrat 11
                    rw [mul_pow, mul_pow] at hpow
                    have hc' : (18 : ℕ) ^ 11 ≤ 2 * 17 ^ 11 := by decide
                    have h2 : (17 : ℕ) ^ 11 * (u + 1) ^ 11 ≤ (17 : ℕ) ^ 11 * (2 * u ^ 11) := by
                      calc
                        17 ^ 11 * (u + 1) ^ 11 ≤ 18 ^ 11 * u ^ 11 := hpow
                        _ ≤ (2 * 17 ^ 11) * u ^ 11 := Nat.mul_le_mul_right _ hc'
                        _ = 17 ^ 11 * (2 * u ^ 11) := by ring
                    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
                  have heq : (u + 1 - 9) = (u - 9) + 1 := by omega
                  rw [heq, pow_succ' 2 (u - 9)]
                  calc
                    2 ^ 74 * (u + 1) ^ 11 ≤ 2 ^ 74 * (2 * u ^ 11) := Nat.mul_le_mul_left _ h11
                    _ = 2 * (2 ^ 74 * u ^ 11) := by ring
                    _ ≤ 2 * 2 ^ (u - 9) := Nat.mul_le_mul_left 2 ih
            calc
              2 ^ 73 * (u + 1) ^ 11 ≤ 2 ^ 73 * (2 * u ^ 11) := Nat.mul_le_mul_left _ h11'
              _ = 2 ^ 74 * u ^ 11 := by ring
              _ ≤ 2 ^ (u - 9) := h74
          have hdom' : (2 * (512 * u)) ^ 5 * (512 * (u + 1) * (4 * (u + 1) ^ 2 + 1)) ^ 2 ≤
              2 ^ 73 * (u + 1) ^ 11 := by
            have hu1' : u ≤ u + 1 := Nat.le_succ u
            have h41' : 4 * (u + 1) ^ 2 + 1 ≤ 5 * (u + 1) ^ 2 := by nlinarith
            have hc' : 2 ^ 68 * 5 ^ 2 ≤ 2 ^ 73 := by decide
            calc
              (2 * (512 * u)) ^ 5 * (512 * (u + 1) * (4 * (u + 1) ^ 2 + 1)) ^ 2
                  = 2 ^ 68 * u ^ 5 * (u + 1) ^ 2 * (4 * (u + 1) ^ 2 + 1) ^ 2 := by ring
              _ ≤ 2 ^ 68 * (u + 1) ^ 5 * (u + 1) ^ 2 * (5 * (u + 1) ^ 2) ^ 2 := by
                  gcongr
              _ = (2 ^ 68 * 5 ^ 2) * (u + 1) ^ 11 := by ring
              _ ≤ 2 ^ 73 * (u + 1) ^ 11 := Nat.mul_le_mul_right _ hc'
          exact hdom'.trans hstep
        exact hsmall ht
      have h1 := hpoly hh
      have hb1 : (2 * (512 * h)) ^ 5 * N_next ^ 2 ≤ 2 ^ (5 * (h - 1)) := by
        dsimp only [N_next, blockBitsBound]
        have hpow2 : (2 ^ (2 * (h + 1))) ^ 2 = 2 ^ (4 * h + 4) := by
          rw [← pow_mul]
          congr 1; ring
        calc
          (2 * (512 * h)) ^ 5 * (512 * (h + 1) * (4 * (h + 1) ^ 2 + 1) * 2 ^ (2 * (h + 1))) ^ 2
              = ((2 * (512 * h)) ^ 5 * (512 * (h + 1) * (4 * (h + 1) ^ 2 + 1)) ^ 2) *
                  (2 ^ (2 * (h + 1))) ^ 2 := by ring
          _ = ((2 * (512 * h)) ^ 5 * (512 * (h + 1) * (4 * (h + 1) ^ 2 + 1)) ^ 2) *
                  2 ^ (4 * h + 4) := by rw [hpow2]
          _ ≤ 2 ^ (h - 9) * 2 ^ (4 * h + 4) := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (5 * (h - 1)) := by
                rw [← pow_add]
                congr 1; omega
      have hb2 : N_next < 2 ^ (5 * (2 * h - 1)) := by
        have hpos_t : 1 ≤ (2 * (512 * h)) ^ 5 := Nat.one_le_pow 5 _ (by omega)
        have hlt_sq : N_next < N_next ^ 2 := by
          have hbig : 2 ≤ N_next := by
            dsimp only [N_next, blockBitsBound]
            have : 1 ≤ 512 * (h + 1) * (4 * (h + 1) ^ 2 + 1) :=
              Nat.succ_le_of_lt (by positivity)
            have : 2 ≤ 2 ^ (2 * (h + 1)) := Nat.le_self_pow (by omega) 2
            nlinarith
          nlinarith
        calc
          N_next < N_next ^ 2 := hlt_sq
          _ ≤ (2 * (512 * h)) ^ 5 * N_next ^ 2 := Nat.le_mul_of_pos_left _ hpos_t
          _ ≤ 2 ^ (5 * (h - 1)) := hb1
          _ ≤ 2 ^ (5 * (2 * h - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact ⟨hb1, hb2⟩

/-- **Parametric Theorem 1 (`aggm25_thm1_parametric`):**
For any `h ≥ 170`, amplifying `aggmDist h` across `t = 512 * h` blocks yields a positive-literal
`(t * ((h + 1) * (2 * h) + 1))`-DNF and an `(ε_tot, k)`-independent distribution with constant
advantage `≥ 3 / 4` whenever `k ≤ ⌊N_bound^{1/5}⌋` and `(2 * t)^5 * N_bound^2 ≤ 2^{5*(h-1)}`. -/
theorem aggm25_thm1_parametric {h N : ℕ} (hh : 170 ≤ h) (hle : blockBits h ≤ N)
    (hN_ub : N ≤ blockBitsBound (h + 1)) :
    let t := 512 * h
    let n := aggmSize (2 * h) (tribesCols (2 * h))
    let k := Nat.floor ((N : ℝ) ^ (1 / 5 : ℝ))
    let D₀ := prodBoolDist t n (aggmDist h)
    let D := padPrefixDist hle D₀
    let α := (probEvent (aggmDist h) (fun x => (aggmDNF h).eval x = true) +
        probEvent (unifProbDist (Fin n → Bool)) (fun u => (aggmDNF h).eval u = true)) / 2
    let F₀ := compDNF t n (threshBool t α) (aggmDNF h)
    let F := liftPrefixDNF hle F₀
    IsMultEpsKIndep D ((N : ℝ) ^ (-(1 / 5 : ℝ))) k ∧
      F.hasWidth (t * ((h + 1) * (2 * h) + 1)) ∧
      (∀ T ∈ F, ∀ l ∈ T, l.pos = true) ∧
      (3 / 4 : ℝ) ≤
        probEvent D (fun x => F.eval x = true) -
          probEvent (unifProbDist (Fin N → Bool)) (fun u => F.eval u = true) := by
  intro t n k D₀ D α F₀ F
  have hh1 : 1 ≤ h := by omega
  have ht1 : 1 ≤ t := by dsimp only [t]; omega
  obtain ⟨hb1, hb2⟩ := thm1_poly_bounds hh
  have hk_pow : k ^ 5 ≤ N := by
    have hk_r : (k : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
    have hpow5 : ((k : ℝ) ^ 5) ≤ ((N : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) hk_r 5
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 5 : ℝ)) 5,
      ← Real.rpow_mul (Nat.cast_nonneg N), show (1 / 5 : ℝ) * ((5 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one] at hpow5
    exact_mod_cast hpow5
  have hk_2m1 : k ≤ 2 ^ (2 * h - 1) := by
    have hk5 : k ^ 5 ≤ (2 ^ (2 * h - 1)) ^ 5 := by
      calc
        k ^ 5 ≤ N := hk_pow
        _ ≤ blockBitsBound (h + 1) := hN_ub
        _ ≤ 2 ^ (5 * (2 * h - 1)) := hb2.le
        _ = (2 ^ (2 * h - 1)) ^ 5 := by rw [← pow_mul, mul_comm 5 _]
    have hkr : (k : ℝ) ≤ ((2 ^ (2 * h - 1) : ℕ) : ℝ) :=
      le_of_pow_le_pow_left₀ (by omega : (5 : ℕ) ≠ 0) (by positivity) (by exact_mod_cast hk5)
    exact_mod_cast hkr
  set ε₀ : ℝ := (k : ℝ) * (1 / 2 : ℝ) ^ (h - 1)
  have hε₀_nn : 0 ≤ ε₀ := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hmult_blk : IsMultEpsKIndep (aggmDist h) ε₀ k := aggm25_lemma8 hh1 hk_2m1
  have htε₀_half : (t : ℝ) * ε₀ ≤ 1 / 2 := by
    refine le_of_pow_le_pow_left₀ (by omega : (5 : ℕ) ≠ 0) (by norm_num) ?_
    have hnat : (2 * t) ^ 5 * k ^ 5 ≤ 2 ^ (5 * (h - 1)) := by
      have hN_ge1 : 1 ≤ N := (Nat.one_le_pow (2 * h) 2 (by omega)).trans
        ((blockBits_bounds hh1).1.trans hle)
      calc
        (2 * t) ^ 5 * k ^ 5 ≤ (2 * t) ^ 5 * N := Nat.mul_le_mul_left _ hk_pow
        _ ≤ (2 * t) ^ 5 * N ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) N)
        _ ≤ (2 * t) ^ 5 * (blockBitsBound (h + 1)) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_ub 2)
        _ ≤ 2 ^ (5 * (h - 1)) := hb1
    have hR : ((2 * t : ℕ) : ℝ) ^ 5 * (k : ℝ) ^ 5 ≤ (2 : ℝ) ^ (5 * (h - 1)) := by
      exact_mod_cast hnat
    have hinv : ((1 / 2 : ℝ) ^ (h - 1)) ^ 5 = ((2 : ℝ) ^ (5 * (h - 1)))⁻¹ := by
      rw [← pow_mul, mul_comm (h - 1) 5, one_div, inv_pow]
    have hpow_lhs : ((t : ℝ) * ε₀) ^ 5 =
        ((2 * (t : ℝ)) * (k : ℝ)) ^ 5 / ((32 : ℝ) * (2 : ℝ) ^ (5 * (h - 1))) := by
      dsimp only [ε₀]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hinv, div_eq_mul_inv]
      ring
    rw [hpow_lhs, div_le_iff₀ (by positivity)]
    have hhalf5 : (1 / 2 : ℝ) ^ 5 = (32 : ℝ)⁻¹ := by norm_num
    rw [hhalf5]
    have hR' : (2 * (t : ℝ)) ^ 5 * (k : ℝ) ^ 5 ≤ (2 : ℝ) ^ (5 * (h - 1)) := by
      push_cast at hR; exact hR
    calc
      (2 * (t : ℝ) * (k : ℝ)) ^ 5
          = (2 * (t : ℝ)) ^ 5 * (k : ℝ) ^ 5 := by ring
      _ ≤ (2 : ℝ) ^ (5 * (h - 1)) := hR'
      _ = 32⁻¹ * (32 * (2 : ℝ) ^ (5 * (h - 1))) := by ring
  have hD₀_indep : IsMultEpsKIndep D₀ (2 * (t : ℝ) * ε₀) k :=
    aggm25_lemma13_prod hε₀_nn htε₀_half hmult_blk
  have hN_pos : 1 ≤ N := (Nat.one_le_pow (2 * h) 2 (by omega)).trans
    ((blockBits_bounds hh1).1.trans hle)
  have heps_N : 2 * (t : ℝ) * ε₀ ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
    have heq : 2 * (t : ℝ) * ε₀ = ((2 * t * k : ℕ) : ℝ) / ((2 ^ (h - 1) : ℕ) : ℝ) := by
      dsimp only [ε₀]; push_cast; rw [one_div, inv_pow, div_eq_mul_inv]; ring
    rw [heq]
    have hden_pos : (0 : ℝ) < ((2 ^ (h - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow (h - 1) 2 (by omega)
    have hsub := div_le_rpow_neg_of_pow_mul_le (num := ((2 * t * k : ℕ) : ℝ))
      (den := ((2 ^ (h - 1) : ℕ) : ℝ)) (p := 5) (w := 1) (by omega) hN_pos
      (Nat.cast_nonneg _) hden_pos (by
        have hnat : (2 * t * k) ^ 5 * N ≤ (2 ^ (h - 1)) ^ 5 := by
          calc
            (2 * t * k) ^ 5 * N = (2 * t) ^ 5 * (k ^ 5 * N) := by ring
            _ ≤ (2 * t) ^ 5 * (N * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk_pow)
            _ = (2 * t) ^ 5 * N ^ 2 := by ring
            _ ≤ (2 * t) ^ 5 * (blockBitsBound (h + 1)) ^ 2 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_ub 2)
            _ ≤ 2 ^ (5 * (h - 1)) := hb1
            _ = (2 ^ (h - 1)) ^ 5 := by rw [← pow_mul, mul_comm]
        have hR : ((2 * t * k : ℕ) : ℝ) ^ 5 * (N : ℝ) ≤ ((2 ^ (h - 1) : ℕ) ^ 5 : ℝ) := by
          exact_mod_cast hnat
        have hden5_pos : (0 : ℝ) < ((2 ^ (h - 1) : ℕ) : ℝ) ^ 5 := pow_pos hden_pos 5
        rw [pow_one, div_pow, div_mul_eq_mul_div, div_le_one hden5_pos]
        exact hR)
    convert hsub using 2
    norm_num
  have hD₀_N : IsMultEpsKIndep D₀ ((N : ℝ) ^ (-(1 / 5 : ℝ))) k := hD₀_indep.mono heps_N le_rfl
  obtain ⟨hdnf_ev, hdnf_w, hdnf_pos⟩ := aggmDNF_spec hh1
  obtain ⟨hF₀_ev, hF₀_w, hF₀_pos⟩ :=
    aggm25_lemma12_compDNF t n ((h + 1) * (2 * h) + 1) (threshBool t α) (aggmDNF h)
      (fun _ _ hle' h1 => threshBool_monotone t α hle' h1) hdnf_w hdnf_pos
  obtain ⟨hF_w, hF_pos, _⟩ := liftPrefixDNF_spec hle F₀ (t * ((h + 1) * (2 * h) + 1)) hF₀_w hF₀_pos
  obtain ⟨hD_indep, hD_prob, hU_prob⟩ := padPrefixDist_spec hle hD₀_N F₀
  have hamp : (3 / 4 : ℝ) ≤
      probEvent D₀ (fun x => F₀.eval x = true) -
        probEvent (unifProbDist (Fin (t * n) → Bool)) (fun u => F₀.eval u = true) := by
    have hδ_pos : (0 : ℝ) < 1 / (8 * Real.sqrt (h : ℝ)) := by positivity
    have h7 := aggm25_lemma7 hh1
    have hadv : 1 / (8 * Real.sqrt (h : ℝ)) ≤
        probEvent (aggmDist h) (fun x => (aggmDNF h).eval x = true) -
          probEvent (unifProbDist (Fin n → Bool)) (fun u => (aggmDNF h).eval u = true) := by
      have he1 : probEvent (aggmDist h) (fun x => (aggmDNF h).eval x = true) =
          probEvent (aggmDist h) (fun x => aggmF h x = true) := by
        unfold probEvent; simp_rw [hdnf_ev]
      have he2 : probEvent (unifProbDist (Fin n → Bool)) (fun u => (aggmDNF h).eval u = true) =
          probEvent (unifProbDist (Fin n → Bool)) (fun u => aggmF h u = true) := by
        unfold probEvent; simp_rw [hdnf_ev]
      rw [he1, he2]
      exact h7
    have ht_ge : (8 : ℝ) ≤ (t : ℝ) * (1 / (8 * Real.sqrt (h : ℝ))) ^ 2 := by
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hh_pos.le]
      have heq : (t : ℝ) * (1 / (8 ^ 2 * (h : ℝ))) = 8 := by
        dsimp only [t]; push_cast; field_simp [hh_pos.ne']; ring
      linarith
    have hcheb := aggm25_lemma11_rational_chebyshev_amp (aggmDist h) (unifProbDist (Fin n → Bool))
      (fun x => (aggmDNF h).eval x) hδ_pos hadv ht1 ht_ge
    dsimp only at hcheb
    have hmap_D : probEvent D₀ (fun x => F₀.eval x = true) =
        probEvent (prodSeqProbDist (Fin n → Bool) t (fun _ => aggmDist h))
          (fun xs => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd ((aggmDNF h).eval (xs b))) := by
      unfold D₀ prodBoolDist
      rw [probEvent_mapProbDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun xs _ => ?_
      have hiff : F₀.eval (flattenFunEquiv t n xs) = true ↔
          (t : ℝ) * α ≤ ∑ b : Fin t, boolInd ((aggmDNF h).eval (xs b)) := by
        rw [hF₀_ev xs]
        unfold threshBool
        rw [decide_eq_true_eq]
      by_cases hc : F₀.eval (flattenFunEquiv t n xs) = true
      · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
      · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
    have hmap_U : probEvent (unifProbDist (Fin (t * n) → Bool)) (fun u => F₀.eval u = true) =
        probEvent (prodSeqProbDist (Fin n → Bool) t (fun _ => unifProbDist (Fin n → Bool)))
          (fun us => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd ((aggmDNF h).eval (us b))) := by
      have hflat : mapProbDist (flattenFunEquiv t n)
            (prodSeqProbDist (Fin n → Bool) t (fun _ => unifProbDist (Fin n → Bool))) =
          unifProbDist (Fin (t * n) → Bool) := by
        rw [← unifProbDist_fin_eq_prodSeq (Fin n → Bool) t,
          mapProbDist_equiv_unif (flattenFunEquiv t n)]
      rw [← hflat, probEvent_mapProbDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun us _ => ?_
      have hiff : F₀.eval (flattenFunEquiv t n us) = true ↔
          (t : ℝ) * α ≤ ∑ b : Fin t, boolInd ((aggmDNF h).eval (us b)) := by
        rw [hF₀_ev us]
        unfold threshBool
        rw [decide_eq_true_eq]
      by_cases hc : F₀.eval (flattenFunEquiv t n us) = true
      · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
      · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
    rw [hmap_D, hmap_U]
    exact hcheb
  rw [hD_prob, hU_prob]
  exact ⟨hD_indep, hF_w, hF_pos, hamp⟩

/-- **Universal Theorem 1 (`aggm25_thm1_gln_refutation_dnf`, GLN Conjecture Refutation for DNFs):**
For **every** integer input dimension `N ≥ 2 ^ 380`, there explicitly exists a distribution
`D : ProbDist (Fin N → Bool)` and a constructive positive-literal DNF `F : DNF N` of width
at most `256 * (Nat.log 2 N) ^ 3` such that `D` is multiplicative `(N^{-1/5}, ⌊N^{1/5}⌋)`-independent
(and `AlmostKWiseIndep`), yet `F` distinguishes `D` from uniform with advantage `≥ 3 / 4`. -/
theorem aggm25_thm1_gln_refutation_dnf :
    ∀ N : ℕ, 2 ^ 380 ≤ N →
      ∃ (D : ProbDist (Fin N → Bool)) (F : DNF N),
        IsMultEpsKIndep D ((N : ℝ) ^ (-(1 / 5 : ℝ))) (Nat.floor ((N : ℝ) ^ (1 / 5 : ℝ))) ∧
        F.hasWidth (256 * (Nat.log 2 N) ^ 3) ∧
        (∀ T ∈ F, ∀ l ∈ T, l.pos = true) ∧
        (3 / 4 : ℝ) ≤
          probEvent D (fun x => F.eval x = true) -
            probEvent (unifProbDist (Fin N → Bool)) (fun u => F.eval u = true) := by
  intro N hN
  have hex : ∃ h : ℕ, N < blockBitsBound (h + 1) := by
    refine ⟨N, ?_⟩
    have hpow : N < 2 ^ (2 * (N + 1)) :=
      Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (show N ≤ 2 * (N + 1) by omega))
    unfold blockBitsBound
    have hcoeff : 1 ≤ 512 * (N + 1) * (4 * (N + 1) ^ 2 + 1) :=
      Nat.succ_le_of_lt (by positivity)
    exact hpow.trans_le (Nat.le_mul_of_pos_left _ hcoeff)
  let h : ℕ := @Nat.find (fun h => N < blockBitsBound (h + 1)) (Classical.decPred _) hex
  have hN_lt : N < blockBitsBound (h + 1) :=
    @Nat.find_spec (fun h => N < blockBitsBound (h + 1)) (Classical.decPred _) hex
  have hh_ge : 170 ≤ h := by
    by_contra hlt
    push Not at hlt
    have hmono : blockBitsBound (h + 1) ≤ blockBitsBound 170 := by
      unfold blockBitsBound
      have h1 : h + 1 ≤ 170 := by omega
      gcongr
    have hbad := hN_lt.trans_le (hmono.trans blockBitsBound_170_le)
    omega
  have hh_pos : 1 ≤ h := by omega
  have hpred_lt : h - 1 < h := by omega
  have hmin := @Nat.find_min (fun h => N < blockBitsBound (h + 1)) (Classical.decPred _) hex (h - 1) hpred_lt
  have hbound_le : blockBitsBound h ≤ N := by
    have : ¬ N < blockBitsBound (h - 1 + 1) := hmin
    have hid : h - 1 + 1 = h := by omega
    rw [hid] at this
    omega
  have hbits_le : blockBits h ≤ N := (blockBits_bounds hh_pos).2.trans hbound_le
  have h2h_le : 2 * h ≤ Nat.log 2 N := by
    refine Nat.le_log_of_pow_le (by omega) ?_
    exact (blockBits_bounds hh_pos).1.trans hbits_le
  have hw_le : (512 * h) * ((h + 1) * (2 * h) + 1) ≤ 256 * (Nat.log 2 N) ^ 3 := by
    have h1 : (512 * h) * ((h + 1) * (2 * h) + 1) ≤ 256 * (2 * h) ^ 3 := by
      have hsq : h ≤ h ^ 2 := Nat.le_self_pow (by omega) h
      have hcube : h ^ 2 ≤ h ^ 3 := by
        calc
          h ^ 2 = 1 * h ^ 2 := by ring
          _ ≤ h * h ^ 2 := Nat.mul_le_mul_right _ hh_pos
          _ = h ^ 3 := by ring
      nlinarith [hh_ge]
    have h2 : 256 * (2 * h) ^ 3 ≤ 256 * (Nat.log 2 N) ^ 3 := by gcongr
    exact h1.trans h2
  obtain ⟨hD_indep, hF_w, hF_pos, hF_adv⟩ := aggm25_thm1_parametric hh_ge hbits_le hN_lt.le
  refine ⟨_, _, hD_indep, ?_, hF_pos, hF_adv⟩
  intro T hT
  exact (hF_w T hT).trans hw_le

end AmplificationAndTheorem1

end PNP.AGGM25RandomDNFRefutationCore
