/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SW19CompressorAndEncodingCore
import PNP.RS10SmoothDualMPPolyCore
import PNP.SherstovDiscrepancyAndCommLB
import PNP.SherstovDirectionalDerivNOFDisjCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherstov–Wu Local Smoothness, Weight Transfer, and Locally Smooth `MP*` Dual

This module formalizes Lemma 3.6 and Sections 5.2–5.5 (Propositions 5.3–5.6, Lemmas 5.7–5.9,
Corollaries 5.10–5.11, Lemma 5.12, and Theorem 5.13 with Claims 5.14–5.17) of
Alexander A. Sherstov and Pei Wu, *Near-Optimal Lower Bounds on the Threshold Degree and
Sign-Rank of `AC⁰`* (*STOC 2019*, `doi:10.1145/3313276.3316408`; *SIAM J. Comput.*
52(2):367–436, 2023, `doi:10.1137/20M1312459`), unconditionally using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Product Tail Concentration (`Lemma 3.6`):** proves the exponential `ℓ₁`-weight tail bound
   `P[‖v‖₁ ≥ θ] ≤ α^{θ / 2}` for heavy-tailed product distributions on `ℕⁿ` via
   `dominantComponents_ext`.
2. **Smooth Threshold Degree & Local Smoothness (`Sections 5.2–5.3`):** defines
   `HasSmoothThresholdDegGe` (`deg_±(f, γ) ≥ D`), defines `K`-local smoothness `IsLocallySmooth`
   and `InSmoothDistDelta`, and proves closure and metric bounds (`Propositions 5.3–5.6`).
3. **Locally Smooth Weight Transfer (`Section 5.4`):** constructs shifted orthogonality correctors
   (`Lemma 5.7`), locally smooth spike functions (`Lemma 5.8`), weight-tail zeroing on boxes,
   shifted boxes, and convex hulls (`Lemma 5.9`, `Corollaries 5.10–5.11`), and global
   min-smoothing relative to any target distribution (`Lemma 5.12`).
4. **Locally Smooth `MP*_{m,R}` Dual (`Section 5.5`):** constructs the locally smooth dual
   distributions `Λ₀, Λ₁` for `MP*_{m,R}` (`Theorem 5.13`, `Claims 5.14–5.17`).
-/

set_option autoImplicit false

namespace PNP.SW19LocalSmoothnessWeightTransferCore

open scoped BigOperators
open Finset
open PNP.AC0ParityLowerBound
open PNP.SherstovApproxDegreeDualCore
open PNP.SherstovPatternMatrixSpectrumCore
open PNP.SherstovDiscrepancyAndCommLB
open PNP.SW19SmoothORDualCore
open PNP.SW19MassShiftingAndBoundedMPDualCore
open PNP.SW19CompressorAndEncodingCore

/-! ## Section 1: Product Tail Concentration (`Lemma 3.6`) -/

/-- Integral-free telescoping inverse-square tail bound: for every positive integer `M ≥ 1` and
every `R : ℕ`, `∑ t ∈ Icc M R, 1 / (t + 1)² ≤ 1 / M`. -/
private theorem sum_inv_succ_sq_le (M R : ℕ) (hM : 1 ≤ M) :
    (∑ t ∈ Finset.Icc M R, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
  by_cases hMR : R < M
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hle : M ≤ R := Nat.le_of_not_lt hMR
    have hstep : ∀ t ∈ Finset.Icc M R,
        (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ) := fun t ht => by
      have ht1 : 1 ≤ t := le_trans hM (Finset.mem_Icc.mp ht).1
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
      have hdiff : 1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ) = 1 / ((t : ℝ) * ((t + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [ht_pos.ne', ht1_pos.ne']; ring
      rw [hdiff]
      refine div_le_div_of_nonneg_left zero_le_one (mul_pos ht_pos ht1_pos) ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith) ht1_pos.le
    refine (Finset.sum_le_sum hstep).trans ?_
    have htel : ∀ k : ℕ, (∑ t ∈ Finset.Icc M (M + k), (1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ))) =
        1 / (M : ℝ) - 1 / ((M + k + 1 : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          have hdisj : Disjoint (Finset.Icc M (M + k)) {M + k + 1} :=
            Finset.disjoint_singleton_right.mpr (by simp)
          have hunion : Finset.Icc M (M + (k + 1)) = Finset.Icc M (M + k) ∪ {M + k + 1} := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
          rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton, ih]
          push_cast; ring
    have hEq : R = M + (R - M) := by omega
    rw [hEq, htel (R - M)]
    have hnn : 0 ≤ (1 : ℝ) / ((M + (R - M) + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- Elementary Stirling-free binomial bound: `(n.choose s : ℝ) * (s : ℝ) ^ s ≤ (Real.exp 1 * n) ^ s`
for all `n, s : ℕ`. -/
private theorem choose_mul_pow_le_exp_pow (n s : ℕ) :
    ((n.choose s : ℕ) : ℝ) * (s : ℝ) ^ s ≤ (Real.exp 1 * (n : ℝ)) ^ s := by
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have h1 : ((n.choose s : ℕ) : ℝ) * (s.factorial : ℝ) ≤ (n : ℝ) ^ s := by
    have hnat : n.choose s * s.factorial ≤ n ^ s := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n s
    exact_mod_cast hnat
  have h2 : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ (Real.exp 1) ^ s := by
    have hsum := Real.pow_div_factorial_le_exp (s : ℝ) (Nat.cast_nonneg s) s
    rw [show Real.exp (s : ℝ) = (Real.exp 1) ^ s by rw [← Real.exp_nat_mul, mul_one]] at hsum
    exact hsum
  have h2' : (s : ℝ) ^ s ≤ (Real.exp 1) ^ s * (s.factorial : ℝ) := (div_le_iff₀ hfac_pos).mp h2
  have hmul : (((n.choose s : ℕ) : ℝ) * (s : ℝ) ^ s) * (s.factorial : ℝ) ≤
      (Real.exp 1 * (n : ℝ)) ^ s * (s.factorial : ℝ) := by
    calc (((n.choose s : ℕ) : ℝ) * (s : ℝ) ^ s) * (s.factorial : ℝ)
        = (((n.choose s : ℕ) : ℝ) * (s.factorial : ℝ)) * (s : ℝ) ^ s := by ring
      _ ≤ (n : ℝ) ^ s * ((Real.exp 1) ^ s * (s.factorial : ℝ)) :=
          mul_le_mul h1 h2' (by positivity) (by positivity)
      _ = (Real.exp 1 * (n : ℝ)) ^ s * (s.factorial : ℝ) := by rw [mul_pow]; ring
  exact le_of_mul_le_mul_right hmul hfac_pos

/-- Product-of-sums factorization over a `Fintype.piFinset` box on `Fin n → ℕ`. -/
theorem piFinset_prod_sum {n : ℕ} (dom : Fin n → Finset ℕ) (f : Fin n → ℕ → ℝ) :
    (∑ v ∈ Fintype.piFinset dom, ∏ i : Fin n, f i (v i)) =
      ∏ i : Fin n, ∑ t ∈ dom i, f i t := by
  induction n with
  | zero =>
      have h1 : Fintype.piFinset dom = {Fin.elim0} := by
        ext v; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        constructor
        · intro _; exact funext fun i => i.elim0
        · intro _ i; exact i.elim0
      rw [h1]; simp
  | succ m ih =>
      have hbij : (∑ v ∈ Fintype.piFinset dom, ∏ i : Fin (m + 1), f i (v i)) =
          ∑ p ∈ dom 0 ×ˢ Fintype.piFinset (fun i : Fin m => dom i.succ),
            f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i) := by
        refine Finset.sum_bij (fun v _ => (v 0, fun i : Fin m => v i.succ))
          (fun v hv => Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hv 0,
            Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hv i.succ⟩)
          (fun v₁ _ v₂ _ h => funext fun i =>
            Fin.cases (congrArg Prod.fst h) (fun j => congrFun (congrArg Prod.snd h) j) i)
          (fun p hp => ⟨Fin.cons p.1 p.2, Fintype.mem_piFinset.mpr
            (Fin.cases (Finset.mem_product.mp hp).1 fun j =>
              Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2 j), rfl⟩)
          (fun v _ => Fin.prod_univ_succ _)
      rw [hbij, Finset.sum_product, Fin.prod_univ_succ]
      simp_rw [← Finset.mul_sum, ih]
      rw [← Finset.sum_mul]

/-- Pointwise monotonicity of finite products of nonnegative reals. -/
theorem prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Union bound for finite sums of nonnegative functions over a `Finset.biUnion`. -/
private theorem sum_biUnion_le_nn {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hun : (∑ b ∈ t a ∪ s.biUnion t, f b) ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
        have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
        linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun b _ => hf b]
      linarith

/-- **Lemma 3.6 of Sherstov–Wu (Concentration of Measure for Heavy-Tailed Product Distributions):**
Let `λ₁, ..., λₙ` be probability distributions on `{0, ..., R}` satisfying
`λ_i(t) ≤ C · α^t / (t + 1)²` for all `t ≤ R` with `C ≥ 0` and `α ∈ [0, 1]`. Then for every
integer `θ ≥ 8 C e n (1 + log n)`, the probability under `λ₁ × ⋯ × λₙ` that `vecWeight v ≥ θ` is
at most `α ^ (θ / 2)`. -/
theorem lemma36_product_tail_bound {n R θ : ℕ} {C α : ℝ} (hn : 1 ≤ n)
    (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (lam : Fin n → ℕ → ℝ)
    (hnn : ∀ i t, 0 ≤ lam i t)
    (hsum1 : ∀ i, (∑ t ∈ Finset.range (R + 1), lam i t) = 1)
    (hub : ∀ i t, t ≤ R → lam i t ≤ C * α ^ t / ((t + 1 : ℕ) : ℝ) ^ 2)
    (hθ : 8 * C * Real.exp 1 * (n : ℝ) * (1 + Real.log (n : ℝ)) ≤ (θ : ℝ)) :
    (∑ v ∈ (boxSet (fun _ : Fin n => R)).filter (fun v => θ ≤ vecWeight v),
      ∏ i : Fin n, lam i (v i)) ≤ α ^ ((θ : ℝ) / 2) := by
  classical
  by_cases hθ0 : θ = 0
  · subst hθ0
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
    have hsub : (∑ v ∈ (boxSet (fun _ : Fin n => R)).filter (fun v => 0 ≤ vecWeight v),
        ∏ i : Fin n, lam i (v i)) ≤
        ∑ v ∈ boxSet (fun _ : Fin n => R), ∏ i : Fin n, lam i (v i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Finset.prod_nonneg fun i _ => hnn i _)
    have hbox1 : (∑ v ∈ boxSet (fun _ : Fin n => R), ∏ i : Fin n, lam i (v i)) = 1 := by
      dsimp only [boxSet]
      rw [piFinset_prod_sum]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [show Finset.Icc 0 R = Finset.range (R + 1) by ext t; simp]
      exact hsum1 i
    exact hsub.trans hbox1.le
  · have hθ_pos : (0 : ℝ) < (θ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hθ0)
    have hLn_ge1 : 1 ≤ 1 + Real.log (n : ℝ) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)]
    have hLn_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
    -- For each nonempty `S : Finset (Fin n)`, define the `S`-heavy event:
    let IsHeavy (S : Finset (Fin n)) (v : Fin n → ℕ) : Prop :=
      (∀ i ∈ S, (θ : ℝ) / ((S.card : ℝ) * (4 * (1 + Real.log (n : ℝ)))) ≤ (v i : ℝ)) ∧
      (θ : ℝ) / 2 < ∑ i ∈ S, (v i : ℝ)
    -- Every `v` with `vecWeight v ≥ θ` is `S`-heavy for some nonempty `S`:
    have hex_heavy : ∀ v : Fin n → ℕ, θ ≤ vecWeight v →
        ∃ S : Finset (Fin n), S.Nonempty ∧ IsHeavy S v := fun v hv => by
      have hnorm : (∑ i : Fin n, |(v i : ℝ)|) = (vecWeight v : ℝ) := by
        dsimp only [vecWeight]; rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (Nat.cast_nonneg _)
      have hθ_le : (θ : ℝ) ≤ (vecWeight v : ℝ) := by exact_mod_cast hv
      have hhalf_le : (θ : ℝ) / 2 ≤ ∑ i : Fin n, |(v i : ℝ)| := by rw [hnorm]; linarith
      obtain ⟨S, hSne, _, hSmin, hScomp⟩ :=
        dominantComponents_ext (by positivity : (0 : ℝ) < (θ : ℝ) / 2) (fun i => (v i : ℝ)) hhalf_le
      have hSc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
      refine ⟨S, hSne, fun i hi => ?_, ?_⟩
      · have h1 := hSmin i hi
        rw [abs_of_nonneg (Nat.cast_nonneg _)] at h1
        rw [div_le_iff₀ (by positivity)]
        have h2 : (θ : ℝ) / 2 / (2 * (1 + Real.log (n : ℝ))) = (θ : ℝ) / (4 * (1 + Real.log (n : ℝ))) := by
          field_simp [hLn_pos.ne']; ring
        rw [h2] at h1
        have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + Real.log (n : ℝ)))).mp h1
        linarith
      · have hsplit : (∑ i ∈ S, (v i : ℝ)) + (∑ i ∈ Finset.univ.filter (fun i => i ∉ S), (v i : ℝ)) =
            (vecWeight v : ℝ) := by
          have h1 : (∑ i ∈ S, (v i : ℝ)) = ∑ i ∈ Finset.univ.filter (fun i => i ∈ S), (v i : ℝ) :=
            Finset.sum_congr (by ext i; simp) fun _ _ => rfl
          rw [h1, Finset.sum_filter_add_sum_filter_not]; dsimp only [vecWeight]; rw [Nat.cast_sum]
        have hcomp' : (∑ i ∈ Finset.univ.filter (fun i => i ∉ S), (v i : ℝ)) < (θ : ℝ) / 2 := by
          have h1 : (∑ i ∈ Finset.univ.filter (fun i => i ∉ S), (v i : ℝ)) =
              ∑ i ∈ Finset.univ \ S, |(v i : ℝ)| := by
            refine Finset.sum_congr (by ext i; simp) fun i _ => (abs_of_nonneg (Nat.cast_nonneg _)).symm
          rw [h1]; exact hScomp
        linarith
    -- Union bound over all nonempty `S ⊆ Fin n`:
    have hunion : (∑ v ∈ (boxSet (fun _ : Fin n => R)).filter (fun v => θ ≤ vecWeight v),
        ∏ i : Fin n, lam i (v i)) ≤
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
          ∑ v ∈ (boxSet (fun _ : Fin n => R)).filter (fun v => IsHeavy S v),
            ∏ i : Fin n, lam i (v i) := by
      have hsub : (boxSet (fun _ : Fin n => R)).filter (fun v => θ ≤ vecWeight v) ⊆
          ((Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty).biUnion
            (fun S => (boxSet (fun _ : Fin n => R)).filter (fun v => IsHeavy S v)) := by
        intro v hv
        obtain ⟨hvB, hvw⟩ := Finset.mem_filter.mp hv
        obtain ⟨S, hSne, hSh⟩ := hex_heavy v hvw
        exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne⟩,
          Finset.mem_filter.mpr ⟨hvB, hSh⟩⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
        Finset.prod_nonneg fun i _ => hnn i _)).trans
        (sum_biUnion_le_nn _ _ _ (fun _ => Finset.prod_nonneg fun i _ => hnn i _))
    -- Bound each `S`-heavy event by `α^(θ/2) * (C * |S| * 4 * (1 + log n) / θ)^|S|`:
    have hS_bd : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
        (∑ v ∈ (boxSet (fun _ : Fin n => R)).filter (fun v => IsHeavy S v),
          ∏ i : Fin n, lam i (v i)) ≤
        α ^ ((θ : ℝ) / 2) * (C * (S.card : ℝ) * (4 * (1 + Real.log (n : ℝ))) / (θ : ℝ)) ^ S.card := by
      intro S hS
      have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
      have hSc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
      let T : ℝ := (θ : ℝ) / ((S.card : ℝ) * (4 * (1 + Real.log (n : ℝ))))
      have hT_pos : 0 < T := by dsimp only [T]; positivity
      let M : ℕ := Nat.ceil T
      have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have : T ≤ 0 := by
          have := Nat.le_ceil T; change T ≤ (M : ℝ) at this; rw [h0] at this; simpa using this
        linarith)
      -- Pointwise upper bound on `∏_i lam i (v i)` for `v ∈ boxSet` with `IsHeavy S v`:
      have hpt : ∀ v ∈ (boxSet (fun _ : Fin n => R)).filter (fun v => IsHeavy S v),
          (∏ i : Fin n, lam i (v i)) ≤
          α ^ ((θ : ℝ) / 2) *
            (∏ i : Fin n, if i ∈ S then C / ((v i + 1 : ℕ) : ℝ) ^ 2 else lam i (v i)) := fun v hv => by
        obtain ⟨hvB, hmin, hsum_S⟩ := Finset.mem_filter.mp hv
        have hsplit_prod : (∏ i : Fin n, lam i (v i)) =
            (∏ i ∈ S, lam i (v i)) * ∏ i ∈ Finset.univ.filter (fun i => i ∉ S), lam i (v i) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
          congr 1; exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
        have hsplit_rhs : (∏ i : Fin n, if i ∈ S then C / ((v i + 1 : ℕ) : ℝ) ^ 2 else lam i (v i)) =
            (∏ i ∈ S, C / ((v i + 1 : ℕ) : ℝ) ^ 2) *
              ∏ i ∈ Finset.univ.filter (fun i => i ∉ S), lam i (v i) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
          congr 1
          · refine Finset.prod_congr (by ext i; simp) fun i hi => by simp [hi]
          · refine Finset.prod_congr rfl fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
        rw [hsplit_prod, hsplit_rhs, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => hnn i _)
        have hS_ub : (∏ i ∈ S, lam i (v i)) ≤ ∏ i ∈ S, (C * α ^ (v i) / ((v i + 1 : ℕ) : ℝ) ^ 2) :=
          prod_le_prod_nn S _ _ (fun i _ => hnn i _) (fun i _ => hub i (v i) ((mem_boxSet _ _).mp hvB i))
        refine hS_ub.trans ?_
        have hfac : (∏ i ∈ S, (C * α ^ (v i) / ((v i + 1 : ℕ) : ℝ) ^ 2)) =
            α ^ (∑ i ∈ S, v i) * ∏ i ∈ S, (C / ((v i + 1 : ℕ) : ℝ) ^ 2) := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => by ring
        rw [hfac]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => by positivity)
        by_cases hαz : α = 0
        · subst hαz
          have hSsum_pos : 0 < ∑ i ∈ S, v i := by
            have : (0 : ℝ) < ((∑ i ∈ S, v i : ℕ) : ℝ) := by rw [Nat.cast_sum]; linarith
            exact_mod_cast this
          rw [zero_pow hSsum_pos.ne', Real.zero_rpow (by positivity)]
        · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
          rw [← Real.rpow_natCast α]
          refine Real.rpow_le_rpow_of_exponent_ge hα_pos hα1 ?_
          rw [Nat.cast_sum]; exact hsum_S.le
      -- Enlarge the domain to the product box `∏_{i ∈ S} Icc M R × ∏_{i ∉ S} range (R + 1)`:
      let dom : Fin n → Finset ℕ := fun i => if i ∈ S then Finset.Icc M R else Finset.range (R + 1)
      have hsub_dom : (boxSet (fun _ : Fin n => R)).filter (fun v => IsHeavy S v) ⊆ Fintype.piFinset dom := by
        intro v hv
        obtain ⟨hvB, hmin, _⟩ := Finset.mem_filter.mp hv
        rw [Fintype.mem_piFinset]
        intro i; dsimp only [dom]
        split_ifs with hi
        · exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hmin i hi), (mem_boxSet _ _).mp hvB i⟩
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_boxSet _ _).mp hvB i))
      calc (∑ v ∈ (boxSet (fun _ : Fin n => R)).filter (fun v => IsHeavy S v), ∏ i : Fin n, lam i (v i))
          ≤ ∑ v ∈ (boxSet (fun _ : Fin n => R)).filter (fun v => IsHeavy S v),
              α ^ ((θ : ℝ) / 2) *
                (∏ i : Fin n, if i ∈ S then C / ((v i + 1 : ℕ) : ℝ) ^ 2 else lam i (v i)) :=
            Finset.sum_le_sum hpt
        _ = α ^ ((θ : ℝ) / 2) *
              ∑ v ∈ (boxSet (fun _ : Fin n => R)).filter (fun v => IsHeavy S v),
                ∏ i : Fin n, if i ∈ S then C / ((v i + 1 : ℕ) : ℝ) ^ 2 else lam i (v i) := by
            rw [Finset.mul_sum]
        _ ≤ α ^ ((θ : ℝ) / 2) *
              ∑ v ∈ Fintype.piFinset dom,
                ∏ i : Fin n, if i ∈ S then C / ((v i + 1 : ℕ) : ℝ) ^ 2 else lam i (v i) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_dom
              (fun v _ _ => Finset.prod_nonneg fun i _ => by split_ifs <;> [positivity; exact hnn i _]))
              (Real.rpow_nonneg hα0 _)
        _ = α ^ ((θ : ℝ) / 2) *
              ∏ i : Fin n, ∑ t ∈ dom i, if i ∈ S then C / ((t + 1 : ℕ) : ℝ) ^ 2 else lam i t := by
            rw [piFinset_prod_sum dom (fun i t => if i ∈ S then C / ((t + 1 : ℕ) : ℝ) ^ 2 else lam i t)]
        _ ≤ α ^ ((θ : ℝ) / 2) * (C * (S.card : ℝ) * (4 * (1 + Real.log (n : ℝ))) / (θ : ℝ)) ^ S.card := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hα0 _)
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
            have hnotS : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ S),
                ∑ t ∈ dom i, if i ∈ S then C / ((t + 1 : ℕ) : ℝ) ^ 2 else lam i t) = 1 :=
              Finset.prod_eq_one fun i hi => by
                have hni := (Finset.mem_filter.mp hi).2
                simp only [dom, hni, ↓reduceIte]; exact hsum1 i
            rw [hnotS, mul_one]
            have hS_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ S),
                ∑ t ∈ dom i, if i ∈ S then C / ((t + 1 : ℕ) : ℝ) ^ 2 else lam i t) =
                (∑ t ∈ Finset.Icc M R, C / ((t + 1 : ℕ) : ℝ) ^ 2) ^ S.card := by
              have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
              rw [hfilt]
              have hcongr : (∏ i ∈ S, ∑ t ∈ dom i, if i ∈ S then C / ((t + 1 : ℕ) : ℝ) ^ 2 else lam i t) =
                  ∏ _i ∈ S, ∑ t ∈ Finset.Icc M R, C / ((t + 1 : ℕ) : ℝ) ^ 2 :=
                Finset.prod_congr rfl fun i hi => by simp only [dom, hi, ↓reduceIte]
              rw [hcongr, Finset.prod_const]
            rw [hS_eq]
            refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ?_ S.card
            have hsum_C : (∑ t ∈ Finset.Icc M R, C / ((t + 1 : ℕ) : ℝ) ^ 2) =
                C * ∑ t ∈ Finset.Icc M R, 1 / ((t + 1 : ℕ) : ℝ) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hsum_C]
            have hinv : 1 / (M : ℝ) ≤ 1 / T :=
              div_le_div_of_nonneg_left zero_le_one hT_pos (Nat.le_ceil T)
            have hC_inv : C * (1 / T) = C * (S.card : ℝ) * (4 * (1 + Real.log (n : ℝ))) / (θ : ℝ) := by
              dsimp only [T]; field_simp [hθ_pos.ne', hSc_pos.ne', hLn_pos.ne']
            calc C * ∑ t ∈ Finset.Icc M R, 1 / ((t + 1 : ℕ) : ℝ) ^ 2
                ≤ C * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_succ_sq_le M R hM1) hC
              _ ≤ C * (1 / T) := mul_le_mul_of_nonneg_left hinv hC
              _ = C * (S.card : ℝ) * (4 * (1 + Real.log (n : ℝ))) / (θ : ℝ) := hC_inv
    -- Group nonempty `S` by cardinality `s ∈ Icc 1 n` and sum the geometric series `∑ (1/2)^s ≤ 1`:
    refine hunion.trans ((Finset.sum_le_sum hS_bd).trans ?_)
    rw [← Finset.mul_sum]
    have hsum_le1 : (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
        (C * (S.card : ℝ) * (4 * (1 + Real.log (n : ℝ))) / (θ : ℝ)) ^ S.card) ≤ 1 := by
      have hfib : (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
          (C * (S.card : ℝ) * (4 * (1 + Real.log (n : ℝ))) / (θ : ℝ)) ^ S.card) =
          ∑ s ∈ Finset.Icc 1 n, ((n.choose s : ℕ) : ℝ) *
            (C * (s : ℝ) * (4 * (1 + Real.log (n : ℝ))) / (θ : ℝ)) ^ s := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 n)
          (fun S hS => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2.card_pos,
            (Finset.card_le_univ S).trans (by simp)⟩)]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hfs : ((Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty).filter
            (fun S => S.card = s) = Finset.powersetCard s Finset.univ := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          constructor
          · intro ⟨_, hc⟩; exact hc
          · intro hc; exact ⟨Finset.card_pos.mp (by rw [hc]; exact (Finset.mem_Icc.mp hs).1), hc⟩
        rw [hfs, Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2],
          Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hfib]
      have hterm : ∀ s ∈ Finset.Icc 1 n,
          ((n.choose s : ℕ) : ℝ) * (C * (s : ℝ) * (4 * (1 + Real.log (n : ℝ))) / (θ : ℝ)) ^ s ≤
          (1 / 2 : ℝ) ^ s := fun s _ => by
        have hrew : ((n.choose s : ℕ) : ℝ) * (C * (s : ℝ) * (4 * (1 + Real.log (n : ℝ))) / (θ : ℝ)) ^ s =
            (((n.choose s : ℕ) : ℝ) * (s : ℝ) ^ s) * (4 * C * (1 + Real.log (n : ℝ)) / (θ : ℝ)) ^ s := by
          rw [show C * (s : ℝ) * (4 * (1 + Real.log (n : ℝ))) / (θ : ℝ) =
              (s : ℝ) * (4 * C * (1 + Real.log (n : ℝ)) / (θ : ℝ)) by ring, mul_pow]; ring
        rw [hrew]
        calc (((n.choose s : ℕ) : ℝ) * (s : ℝ) ^ s) * (4 * C * (1 + Real.log (n : ℝ)) / (θ : ℝ)) ^ s
            ≤ (Real.exp 1 * (n : ℝ)) ^ s * (4 * C * (1 + Real.log (n : ℝ)) / (θ : ℝ)) ^ s :=
              mul_le_mul_of_nonneg_right (choose_mul_pow_le_exp_pow n s) (by positivity)
          _ = ((Real.exp 1 * (n : ℝ)) * (4 * C * (1 + Real.log (n : ℝ)) / (θ : ℝ))) ^ s :=
              (mul_pow _ _ _).symm
          _ ≤ (1 / 2 : ℝ) ^ s := by
              refine pow_le_pow_left₀ (by positivity) ?_ s
              rw [← mul_div_assoc, div_le_iff₀ hθ_pos]; linarith
      refine (Finset.sum_le_sum hterm).trans ?_
      have hshift : (∑ s ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ s) =
          (1 / 2 : ℝ) * ∑ t ∈ Finset.range n, (1 / 2 : ℝ) ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun s _ => s - 1)
          (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
          (fun s₁ hs₁ s₂ hs₂ h => by
            have := Finset.mem_Icc.mp hs₁; have := Finset.mem_Icc.mp hs₂; omega)
          (fun t ht => ⟨t + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp ht; omega), by omega⟩)
          (fun s hs => by
            have := Finset.mem_Icc.mp hs; rw [← pow_succ', Nat.sub_add_cancel this.1])
      rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hsimp : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ n := by ring
      rw [hsimp]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    calc α ^ ((θ : ℝ) / 2) *
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
              (C * (S.card : ℝ) * (4 * (1 + Real.log (n : ℝ))) / (θ : ℝ)) ^ S.card
        ≤ α ^ ((θ : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left hsum_le1 (Real.rpow_nonneg hα0 _)
      _ = α ^ ((θ : ℝ) / 2) := mul_one _

/-! ## Section 2: Smooth Threshold Degree Interface & Local Smoothness (`Sections 5.1–5.3`) -/

/-- Smooth threshold degree lower bound `deg_±(f, γ) ≥ D` (Sherstov–Wu Definition in Section 2.5):
there exists a probability distribution `μ` on `{0, 1}ⁿ` with pointwise lower bound `μ(z) ≥ γ / 2ⁿ`
whose signed distribution `z ↦ μ(z) · (-1)^{f(z)}` is orthogonal to every polynomial of degree `< D`. -/
def HasSmoothThresholdDegGe {n : ℕ} (f : (Fin n → Bool) → Bool) (γ : ℝ) (D : ℕ) : Prop :=
  ∃ μ : (Fin n → Bool) → ℝ,
    (∀ z, 0 ≤ μ z) ∧
    (∑ z : Fin n → Bool, μ z) = 1 ∧
    (∀ z, γ / ((2 ^ n : ℕ) : ℝ) ≤ μ z) ∧
    ∀ S : Finset (Fin n), S.card < D →
      (∑ z : Fin n → Bool, μ z * sgn (f z) * walshChi S z) = 0

/-- Monotonicity of `HasSmoothThresholdDegGe` in both `γ` and `D`. -/
theorem hasSmoothThresholdDegGe_mono {n : ℕ} {f : (Fin n → Bool) → Bool}
    {γ₁ γ₂ : ℝ} {D₁ D₂ : ℕ} (hγ : γ₁ ≤ γ₂) (hD : D₁ ≤ D₂)
    (h : HasSmoothThresholdDegGe f γ₂ D₂) : HasSmoothThresholdDegGe f γ₁ D₁ := by
  obtain ⟨μ, hnn, hsum, hlow, horth⟩ := h
  exact ⟨μ, hnn, hsum, fun z => (div_le_div_of_nonneg_right hγ (by positivity)).trans (hlow z),
    fun S hS => horth S (lt_of_lt_of_le hS hD)⟩

/-- Any coordinate projection `x ↦ x₀` (`1 ≤ n`) has `(1 / 2)`-smooth threshold degree `≥ 1`
(Fact 2.8 of Sherstov–Wu: uniform distribution on `{0, 1}ⁿ` witnesses `γ = 1 ≥ 1 / 2`, `D = 1`). -/
theorem dictator_hasSmoothThresholdDegGe {n : ℕ} (hn : 1 ≤ n) :
    HasSmoothThresholdDegGe (fun x : Fin n → Bool => x ⟨0, hn⟩) (1 / 2) 1 := by
  let μ : (Fin n → Bool) → ℝ := fun _ => ((2 ^ n : ℕ) : ℝ)⁻¹
  refine ⟨μ, fun _ => by positivity, ?_, fun _ => ?_, fun S hS => ?_⟩
  · simp only [μ, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  · dsimp only [μ]; rw [div_eq_mul_inv]
    linarith [show (0 : ℝ) < ((2 ^ n : ℕ) : ℝ)⁻¹ by positivity]
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    have hchi : ∀ z : Fin n → Bool, walshChi ∅ z = 1 := fun _ => by simp [walshChi]
    simp_rw [hchi, mul_one]
    dsimp only [μ]; rw [← Finset.mul_sum]
    have hbal : (∑ z : Fin n → Bool, sgn (z ⟨0, hn⟩)) = 0 := by
      let flip (z : Fin n → Bool) : Fin n → Bool := Function.update z ⟨0, hn⟩ (!(z ⟨0, hn⟩))
      let eF : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := flip, invFun := flip
          left_inv := fun z => funext fun i => by
            dsimp only [flip]; by_cases h : i = ⟨0, hn⟩ <;> simp [h]
          right_inv := fun z => funext fun i => by
            dsimp only [flip]; by_cases h : i = ⟨0, hn⟩ <;> simp [h] }
      have hneg : (∑ z : Fin n → Bool, sgn (z ⟨0, hn⟩)) =
          -(∑ z : Fin n → Bool, sgn (z ⟨0, hn⟩)) := by
        rw [← Finset.sum_neg_distrib]
        exact Fintype.sum_equiv eF _ _ fun z => by
          change sgn (z ⟨0, hn⟩) = -sgn (Function.update z ⟨0, hn⟩ (!(z ⟨0, hn⟩)) ⟨0, hn⟩)
          simp only [Function.update_self]
          cases z ⟨0, hn⟩ <;> norm_num [sgn]
      linarith
    rw [hbal, mul_zero]

/-- Negating the output or all input bits preserves `HasSmoothThresholdDegGe`. -/
theorem hasSmoothThresholdDegGe_neg_out {n : ℕ} {f : (Fin n → Bool) → Bool} {γ : ℝ} {D : ℕ}
    (h : HasSmoothThresholdDegGe f γ D) :
    HasSmoothThresholdDegGe (fun x => !f x) γ D := by
  obtain ⟨μ, hnn, hsum, hlow, horth⟩ := h
  refine ⟨μ, hnn, hsum, hlow, fun S hS => ?_⟩
  have hrw : ∀ z, μ z * sgn (!f z) * walshChi S z = -(μ z * sgn (f z) * walshChi S z) := fun z => by
    cases f z <;> simp [sgn]
  simp_rw [hrw, Finset.sum_neg_distrib, horth S hS, neg_zero]

/-- Negating all input bits preserves `HasSmoothThresholdDegGe`. -/
theorem hasSmoothThresholdDegGe_neg_in {n : ℕ} {f : (Fin n → Bool) → Bool} {γ : ℝ} {D : ℕ}
    (h : HasSmoothThresholdDegGe f γ D) :
    HasSmoothThresholdDegGe (fun x => f (fun i => !x i)) γ D := by
  obtain ⟨μ, hnn, hsum, hlow, horth⟩ := h
  let eNeg : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x i => !x i, invFun := fun x i => !x i
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  refine ⟨fun z => μ (eNeg z), fun z => hnn _, ?_, fun z => hlow _, fun S hS => ?_⟩
  · exact Fintype.sum_equiv eNeg _ _ (fun _ => rfl) |>.trans hsum
  · have hchi : ∀ z : Fin n → Bool, walshChi S (eNeg z) = (-1 : ℝ) ^ S.card * walshChi S z := fun z => by
      dsimp only [walshChi]
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by
        change sgn (!z i) = -1 * sgn (z i)
        cases z i <;> norm_num [sgn]
    have hrew : (∑ z : Fin n → Bool, μ (eNeg z) * sgn (f (fun i => !z i)) * walshChi S z) =
        (-1 : ℝ) ^ S.card * ∑ w : Fin n → Bool, μ w * sgn (f w) * walshChi S w := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv eNeg _ _ fun z => ?_
      change μ (eNeg z) * sgn (f (eNeg z)) * walshChi S z =
        (-1 : ℝ) ^ S.card * (μ (eNeg z) * sgn (f (eNeg z)) * walshChi S (eNeg z))
      rw [hchi z]
      have hsq : ((-1 : ℝ) ^ S.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc μ (eNeg z) * sgn (f (eNeg z)) * walshChi S z
          = ((-1 : ℝ) ^ S.card) ^ 2 * (μ (eNeg z) * sgn (f (eNeg z)) * walshChi S z) := by rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ S.card * (μ (eNeg z) * sgn (f (eNeg z)) * ((-1 : ℝ) ^ S.card * walshChi S z)) := by ring
    rw [hrew, horth S hS, mul_zero]

/-- Padding a Boolean function with unused trailing variables (`n ≤ N`) preserves
`HasSmoothThresholdDegGe` (Proposition 2.9 of Sherstov–Wu). -/
theorem hasSmoothThresholdDegGe_of_pad {n N D : ℕ} (hnN : n ≤ N) {γ : ℝ}
    {f : (Fin n → Bool) → Bool} {F : (Fin N → Bool) → Bool}
    (hF : ∀ x : Fin N → Bool, F x = f (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩))
    (hf : HasSmoothThresholdDegGe f γ D) :
    HasSmoothThresholdDegGe F γ D := by
  classical
  obtain ⟨μ, hnn, hsum, hlow, horth⟩ := hf
  let proj (x : Fin N → Bool) : Fin n → Bool := fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩
  let tail (x : Fin N → Bool) : Fin (N - n) → Bool := fun j => x ⟨n + j.val, by omega⟩
  let eSplit : (Fin N → Bool) ≃ (Fin n → Bool) × (Fin (N - n) → Bool) :=
    { toFun := fun x => (proj x, tail x)
      invFun := fun p k => if hk : k.val < n then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - n, by omega⟩
      left_inv := fun x => funext fun k => by
        dsimp only [proj, tail]; split_ifs with hk
        · rfl
        · congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun i => by dsimp only [proj]; simp [i.isLt])
        (funext fun j => by
          dsimp only [tail]; have hnot : ¬ n + j.val < n := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)) }
  let ν : (Fin N → Bool) → ℝ := fun x => μ (proj x) / ((2 ^ (N - n) : ℕ) : ℝ)
  refine ⟨ν, fun x => div_nonneg (hnn _) (by positivity), ?_, fun x => ?_, fun S hS => ?_⟩
  · rw [Fintype.sum_equiv eSplit _ (fun p => μ p.1 / ((2 ^ (N - n) : ℕ) : ℝ))
        (fun x => by dsimp only [ν, eSplit]; rfl), Fintype.sum_prod_type]
    have hcard_tail : ((Finset.univ : Finset (Fin (N - n) → Bool)).card : ℝ) = ((2 ^ (N - n) : ℕ) : ℝ) := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have hinner : ∀ a : Fin n → Bool,
        (∑ _b : Fin (N - n) → Bool, μ a / ((2 ^ (N - n) : ℕ) : ℝ)) = μ a := fun a => by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_tail]
      field_simp [show ((2 ^ (N - n) : ℕ) : ℝ) ≠ 0 by positivity]
    simp_rw [hinner]; exact hsum
  · dsimp only [ν]
    have h2eq : ((2 ^ N : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) * ((2 ^ (N - n) : ℕ) : ℝ) := by
      have : 2 ^ N = 2 ^ n * 2 ^ (N - n) := by rw [← pow_add, Nat.add_sub_of_le hnN]
      exact_mod_cast this
    rw [h2eq, ← div_div]
    exact div_le_div_of_nonneg_right (hlow (proj x)) (by positivity)
  · -- Split `S` into coordinates `< n` and `≥ n`; if any coordinate `≥ n` lies in `S`, tail sum vanishes:
    rw [Fintype.sum_equiv eSplit _ (fun p => (μ p.1 / ((2 ^ (N - n) : ℕ) : ℝ)) * sgn (f p.1) *
          walshChi S (eSplit.symm p))
        (fun x => by dsimp only [ν]; rw [hF x, eSplit.symm_apply_apply]; rfl),
      Fintype.sum_prod_type]
    by_cases htail_mem : ∃ j : Fin (N - n), (⟨n + j.val, by omega⟩ : Fin N) ∈ S
    · obtain ⟨j0, hj0⟩ := htail_mem
      refine Finset.sum_eq_zero fun a _ => ?_
      dsimp only
      rw [← Finset.mul_sum]
      have hzero : (∑ b : Fin (N - n) → Bool, walshChi S (eSplit.symm (a, b))) = 0 := by
        let eFlip : (Fin (N - n) → Bool) ≃ (Fin (N - n) → Bool) :=
          { toFun := fun b => Function.update b j0 (!(b j0))
            invFun := fun b => Function.update b j0 (!(b j0))
            left_inv := fun b => funext fun j => by by_cases h : j = j0 <;> simp [h]
            right_inv := fun b => funext fun j => by by_cases h : j = j0 <;> simp [h] }
        have hneg : (∑ b : Fin (N - n) → Bool, walshChi S (eSplit.symm (a, b))) =
            -(∑ b : Fin (N - n) → Bool, walshChi S (eSplit.symm (a, b))) := by
          rw [← Finset.sum_neg_distrib]
          refine Fintype.sum_equiv eFlip _ _ fun b => ?_
          dsimp only [walshChi]
          rw [← Finset.mul_prod_erase S _ hj0, ← Finset.mul_prod_erase S _ hj0]
          have h1 : sgn (eSplit.symm (a, eFlip b) ⟨n + j0.val, by omega⟩) =
              -sgn (eSplit.symm (a, b) ⟨n + j0.val, by omega⟩) := by
            have hnot : ¬ n + j0.val < n := by omega
            have hidx : (⟨n + j0.val - n, by omega⟩ : Fin (N - n)) = j0 := Fin.ext (by dsimp only; omega)
            simp only [eSplit, eFlip, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hnot, ↓reduceDIte, hidx,
              Function.update_self]
            cases b j0 <;> norm_num [sgn]
          have h2 : (∏ k ∈ S.erase ⟨n + j0.val, by omega⟩, sgn (eSplit.symm (a, eFlip b) k)) =
              ∏ k ∈ S.erase ⟨n + j0.val, by omega⟩, sgn (eSplit.symm (a, b) k) :=
            Finset.prod_congr rfl fun k hk => by
              have hne : k ≠ ⟨n + j0.val, by omega⟩ := (Finset.mem_erase.mp hk).1
              simp only [eSplit, eFlip, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
              split_ifs with hlt
              · rfl
              · have hne' : (⟨k.val - n, by omega⟩ : Fin (N - n)) ≠ j0 := fun heq =>
                  hne (Fin.ext (by have := congrArg Fin.val heq; dsimp only at this ⊢; omega))
                simp [Function.update_of_ne hne']
          rw [h1, h2, neg_mul, neg_neg]
        linarith
      rw [hzero, mul_zero]
    · push Not at htail_mem
      let S' : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (⟨i.val, lt_of_lt_of_le i.isLt hnN⟩ : Fin N) ∈ S
      have hS'_card : S'.card = S.card :=
        Finset.card_bij (fun i _ => ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩)
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k hk => by
            have hk_lt : k.val < n := by
              by_contra hge
              have heq : (⟨n + (k.val - n), by omega⟩ : Fin N) = k := Fin.ext (by dsimp only; omega)
              exact htail_mem ⟨k.val - n, by omega⟩ (heq.symm ▸ hk)
            exact ⟨⟨k.val, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, Fin.ext rfl⟩)
      have hchi_eq : ∀ (a : Fin n → Bool) (b : Fin (N - n) → Bool),
          walshChi S (eSplit.symm (a, b)) = walshChi S' a := fun a b => by
        dsimp only [walshChi]
        symm
        refine Finset.prod_bij (fun i _ => ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩)
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k hk => by
            have hk_lt : k.val < n := by
              by_contra hge
              have heq : (⟨n + (k.val - n), by omega⟩ : Fin N) = k := Fin.ext (by dsimp only; omega)
              exact htail_mem ⟨k.val - n, by omega⟩ (heq.symm ▸ hk)
            exact ⟨⟨k.val, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, Fin.ext rfl⟩)
          (fun i _ => by dsimp only [eSplit]; simp [i.isLt])
      have hcard_tail : ((Finset.univ : Finset (Fin (N - n) → Bool)).card : ℝ) = ((2 ^ (N - n) : ℕ) : ℝ) := by
        simp [Fintype.card_pi, Fintype.card_bool]
      have hinner : ∀ a : Fin n → Bool,
          (∑ b : Fin (N - n) → Bool, μ a / ((2 ^ (N - n) : ℕ) : ℝ) * sgn (f a) * walshChi S (eSplit.symm (a, b))) =
          μ a * sgn (f a) * walshChi S' a := fun a => by
        simp_rw [hchi_eq a]
        rw [Finset.sum_const, nsmul_eq_mul, hcard_tail]
        field_simp [show ((2 ^ (N - n) : ℕ) : ℝ) ≠ 0 by positivity]
      simp_rw [hinner]
      exact horth S' (by rw [hS'_card]; exact hS)

/-- **Local `K`-Smoothness on `X ⊆ ℕⁿ` (Sherstov–Wu Section 5.2):**
`|Φ(x)| ≤ K^{|x - x'|} · |Φ(x')|` for all `x, x' ∈ X`. -/
def IsLocallySmooth {n : ℕ} (K : ℝ) (X : Finset (Fin n → ℕ)) (Φ : (Fin n → ℕ) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, |Φ x| ≤ K ^ vecDist x x' * |Φ x'|

/-- **Proposition 5.3(i) (Restriction):** local smoothness passes to subsets `X' ⊆ X`. -/
theorem isLocallySmooth_subset {n : ℕ} {K : ℝ} {X X' : Finset (Fin n → ℕ)}
    {Φ : (Fin n → ℕ) → ℝ} (hsub : X' ⊆ X) (h : IsLocallySmooth K X Φ) :
    IsLocallySmooth K X' Φ := fun x hx x' hx' => h x (hsub hx) x' (hsub hx')

/-- **Proposition 5.3(ii) (Scaling):** scaling preserves local smoothness. -/
theorem isLocallySmooth_smul {n : ℕ} {K : ℝ} {X : Finset (Fin n → ℕ)}
    {Φ : (Fin n → ℕ) → ℝ} (a : ℝ) (h : IsLocallySmooth K X Φ) :
    IsLocallySmooth K X (fun x => a * Φ x) := fun x hx x' hx' => by
  rw [abs_mul, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h x hx x' hx') (abs_nonneg a)

/-- **Proposition 5.3(iv) (Conical Combination):** nonnegative linear combinations of nonnegative
`K`-smooth functions on `X` are `K`-smooth on `X`. -/
theorem isLocallySmooth_cone_add {n : ℕ} {K : ℝ} {X : Finset (Fin n → ℕ)}
    {Φ Ψ : (Fin n → ℕ) → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hΦ_nn : ∀ x ∈ X, 0 ≤ Φ x) (hΨ_nn : ∀ x ∈ X, 0 ≤ Ψ x)
    (hΦ : IsLocallySmooth K X Φ) (hΨ : IsLocallySmooth K X Ψ) :
    IsLocallySmooth K X (fun x => a * Φ x + b * Ψ x) := fun x hx x' hx' => by
  have h1 := hΦ x hx x' hx'
  have h2 := hΨ x hx x' hx'
  rw [abs_of_nonneg (hΦ_nn x hx), abs_of_nonneg (hΦ_nn x' hx')] at h1
  rw [abs_of_nonneg (hΨ_nn x hx), abs_of_nonneg (hΨ_nn x' hx')] at h2
  rw [abs_of_nonneg (add_nonneg (mul_nonneg ha (hΦ_nn x hx)) (mul_nonneg hb (hΨ_nn x hx))),
    abs_of_nonneg (add_nonneg (mul_nonneg ha (hΦ_nn x' hx')) (mul_nonneg hb (hΨ_nn x' hx')))]
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have h4 := mul_le_mul_of_nonneg_left h2 hb
  linarith

/-- **Proposition 5.3(iii) (Tensor Product):** tensoring `K`-smooth functions `Φ i` on `X i ⊆ ℕᵐ`
preserves `K`-smoothness on any finite subset `Y ⊆ ℕ^{n * m}` whose `i`-th block lies in `X i`. -/
theorem isLocallySmooth_piTensor {n m : ℕ} {K : ℝ}
    {X : Fin n → Finset (Fin m → ℕ)} {Φ : Fin n → (Fin m → ℕ) → ℝ}
    {Y : Finset (Fin (n * m) → ℕ)}
    (hY : ∀ v ∈ Y, ∀ i : Fin n, (fun j : Fin m => v (finProdFinEquiv (i, j))) ∈ X i)
    (h : ∀ i : Fin n, IsLocallySmooth K (X i) (Φ i)) :
    IsLocallySmooth K Y
      (fun v => ∏ i : Fin n, Φ i (fun j : Fin m => v (finProdFinEquiv (i, j)))) := by
  intro v hv v' hv'
  have hvX := hY v hv
  have hv'X := hY v' hv'
  have hdist : vecDist v v' = ∑ i : Fin n, vecDist
      (fun j : Fin m => v (finProdFinEquiv (i, j)))
      (fun j : Fin m => v' (finProdFinEquiv (i, j))) := by
    dsimp only [vecDist]
    rw [← Fintype.sum_equiv finProdFinEquiv (fun p : Fin n × Fin m =>
      natDist (v (finProdFinEquiv p)) (v' (finProdFinEquiv p)))
      (fun k => natDist (v k) (v' k)) (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.abs_prod, Finset.abs_prod, hdist, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact prod_le_prod_nn Finset.univ _ _ (fun _ _ => abs_nonneg _) fun i _ => h i _ (hvX i) _ (hv'X i)

/-- Monotonicity of local smoothness in `K`. -/
theorem isLocallySmooth_mono_K {n : ℕ} {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK : K₁ ≤ K₂)
    {X : Finset (Fin n → ℕ)} {Φ : (Fin n → ℕ) → ℝ} (h : IsLocallySmooth K₁ X Φ) :
    IsLocallySmooth K₂ X Φ := fun x hx x' hx' =>
  (h x hx x' hx').trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₁ hK _) (abs_nonneg _))

/-- If `Φ` is `K`-smooth on `X` and nonzero at some point `x₀ ∈ X`, then `Φ(x) ≠ 0` for every
`x ∈ X` (and `0 < |Φ(x)|`). -/
theorem isLocallySmooth_ne_zero_of_exists {n : ℕ} {K : ℝ}
    {X : Finset (Fin n → ℕ)} {Φ : (Fin n → ℕ) → ℝ} (h : IsLocallySmooth K X Φ)
    {x₀ : Fin n → ℕ} (hx₀ : x₀ ∈ X) (hne : Φ x₀ ≠ 0) :
    ∀ x ∈ X, Φ x ≠ 0 := fun x hx hzero => by
  have hle := h x₀ hx₀ x hx
  rw [hzero, abs_zero, mul_zero] at hle
  exact hne (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

/-- The class `S(n, K, Δ)` of shifted locally smooth probability distributions on `ℕⁿ` (Sherstov–Wu
Section 5.2): supported on a shifted box `∏_i {a_i, ..., a_i + r_i}` with `vecWeight a ≤ Δ`,
nonnegative, summing to `1`, and `K`-smooth on that shifted box. -/
def InSmoothDistDelta (n : ℕ) (K : ℝ) (Δ : ℕ) (Λ : (Fin n → ℕ) → ℝ) : Prop :=
  ∃ (a r : Fin n → ℕ),
    vecWeight a ≤ Δ ∧
    (∀ x, Λ x ≠ 0 → ∀ i, a i ≤ x i ∧ x i ≤ a i + r i) ∧
    (∀ x, 0 ≤ Λ x) ∧
    (∑ x ∈ Fintype.piFinset (fun i => Finset.Icc (a i) (a i + r i)), Λ x) = 1 ∧
    IsLocallySmooth K (Fintype.piFinset (fun i => Finset.Icc (a i) (a i + r i))) Λ

/-- Stars-and-bars exact cardinality: the number of vectors `v ∈ ℕⁿ` with `vecWeight v ≤ d` is
`(n + d).choose d`. -/
theorem card_weight_le_eq_choose (n d : ℕ) :
    ((boxSet (fun _ : Fin n => d)).filter fun v => vecWeight v ≤ d).card = (n + d).choose d := by
  induction n generalizing d with
  | zero =>
      have h1 : (boxSet (fun _ : Fin 0 => d)).filter (fun v => vecWeight v ≤ d) = {Fin.elim0} := by
        ext v; simp only [Finset.mem_filter, mem_boxSet, Finset.mem_singleton]
        constructor
        · intro _; exact funext fun i => i.elim0
        · intro hv; refine ⟨fun i => i.elim0, by simp [vecWeight]⟩
      rw [h1, Finset.card_singleton]; simp
  | succ n ih =>
      induction d with
      | zero =>
          have h1 : (boxSet (fun _ : Fin (n + 1) => 0)).filter (fun v => vecWeight v ≤ 0) =
              {fun _ => 0} := by
            ext v; simp only [Finset.mem_filter, mem_boxSet, Finset.mem_singleton]
            constructor
            · intro ⟨hb, _⟩; exact funext fun i => Nat.le_zero.mp (hb i)
            · intro hv; subst hv; refine ⟨fun _ => le_rfl, by simp [vecWeight]⟩
          rw [h1, Finset.card_singleton]; simp
      | succ d ihd =>
          -- Partition `vecWeight v ≤ d + 1` by whether `v 0 = 0` or `1 ≤ v 0`:
          let S := (boxSet (fun _ : Fin (n + 1) => d + 1)).filter fun v => vecWeight v ≤ d + 1
          let S0 := S.filter fun v => v 0 = 0
          let S1 := S.filter fun v => ¬ v 0 = 0
          have hpart : S.card = S0.card + S1.card :=
            (Finset.card_filter_add_card_filter_not (fun v : Fin (n + 1) → ℕ => v 0 = 0)).symm
          have hS0 : S0.card = (n + (d + 1)).choose (d + 1) := by
            rw [← ih (d + 1)]
            refine Finset.card_bij (fun v _ => fun i : Fin n => v i.succ)
              (fun v hv => ?_) (fun v₁ hv₁ v₂ hv₂ h => ?_) (fun u hu => ?_)
            · obtain ⟨hvS, hv0⟩ := Finset.mem_filter.mp hv
              obtain ⟨hvB, hvw⟩ := Finset.mem_filter.mp hvS
              refine Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun i => (mem_boxSet _ _).mp hvB i.succ, ?_⟩
              dsimp only [vecWeight] at hvw ⊢
              rw [Fin.sum_univ_succ, hv0, zero_add] at hvw; exact hvw
            · funext i
              refine Fin.cases ?_ (fun j => congrFun h j) i
              exact (Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm
            · obtain ⟨huB, huw⟩ := Finset.mem_filter.mp hu
              let v : Fin (n + 1) → ℕ := Fin.cons 0 u
              refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun i =>
                Fin.cases (Nat.zero_le _) (fun j => (mem_boxSet _ _).mp huB j) i, ?_⟩, rfl⟩,
                funext fun j => rfl⟩
              dsimp only [vecWeight, v]; rw [Fin.sum_univ_succ]; simpa [vecWeight] using huw
          have hS1 : S1.card = (n + 1 + d).choose d := by
            rw [← ihd]
            refine Finset.card_bij (fun v _ => Function.update v 0 (v 0 - 1))
              (fun v hv => ?_) (fun v₁ hv₁ v₂ hv₂ h => ?_) (fun u hu => ?_)
            · obtain ⟨hvS, hv0⟩ := Finset.mem_filter.mp hv
              obtain ⟨hvB, hvw⟩ := Finset.mem_filter.mp hvS
              have hv0p : 1 ≤ v 0 := Nat.pos_of_ne_zero hv0
              have hw_sub : vecWeight (Function.update v 0 (v 0 - 1)) ≤ d := by
                dsimp only [vecWeight] at hvw ⊢
                rw [Fin.sum_univ_succ] at hvw ⊢
                simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
                omega
              refine Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun i =>
                (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hw_sub, hw_sub⟩
            · have hv1p : 1 ≤ v₁ 0 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hv₁).2
              have hv2p : 1 ≤ v₂ 0 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hv₂).2
              funext i
              by_cases hi : i = 0
              · subst hi; have := congrFun h 0; simp only [Function.update_self] at this; omega
              · have := congrFun h i; simpa [Function.update_of_ne hi] using this
            · obtain ⟨huB, huw⟩ := Finset.mem_filter.mp hu
              let v : Fin (n + 1) → ℕ := Function.update u 0 (u 0 + 1)
              have hw_add : vecWeight v ≤ d + 1 := by
                dsimp only [vecWeight, v] at huw ⊢
                rw [Fin.sum_univ_succ] at huw ⊢
                simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
                omega
              refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun i =>
                (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hw_add, hw_add⟩,
                by simp [v]⟩, funext fun i => by by_cases hi : i = 0 <;> simp [v, hi]⟩
          rw [hpart, hS0, hS1, show n + 1 + (d + 1) = (n + 1 + d) + 1 by omega, Nat.choose_succ_succ]
          rw [show n + (d + 1) = n + 1 + d by omega]; ring

/-- Discrete `ℓ₁`-ball cardinality upper bound (Equation (5.1) of Sherstov–Wu):
for any `u ∈ ℕⁿ` and `d : ℕ`, the set `{v ∈ ℕⁿ : vecDist u v ≤ d}` has cardinality at most
`2 ^ d * (n + d).choose d`. -/
theorem card_l1Ball_le (n d : ℕ) (u : Fin n → ℕ) (X : Finset (Fin n → ℕ)) :
    (X.filter fun v => vecDist u v ≤ d).card ≤ 2 ^ d * (n + d).choose d := by
  classical
  let W := (boxSet (fun _ : Fin n => d)).filter fun w => vecWeight w ≤ d
  have hmaps : ∀ v ∈ X.filter (fun v => vecDist u v ≤ d), vecAbsSub u v ∈ W := fun v hv => by
    have hd : vecDist u v ≤ d := (Finset.mem_filter.mp hv).2
    have hwt : vecWeight (vecAbsSub u v) ≤ d := hd
    exact Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun i =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hwt, hwt⟩
  have hfib_sum : (X.filter fun v => vecDist u v ≤ d).card =
      ∑ w ∈ W, ((X.filter fun v => vecDist u v ≤ d).filter fun v => vecAbsSub u v = w).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hv; exact ⟨vecAbsSub u v, hmaps v (Finset.mem_filter.mpr hv), hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    · intro w₁ _ w₂ _ hne
      exact Finset.disjoint_left.mpr fun v h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hfib_sum]
  have hfib_le : ∀ w ∈ W,
      ((X.filter fun v => vecDist u v ≤ d).filter fun v => vecAbsSub u v = w).card ≤ 2 ^ d := fun w hw => by
    let suppW : Finset (Fin n) := Finset.univ.filter fun i => w i ≠ 0
    have hsupp_le : suppW.card ≤ d := by
      have h1 : suppW.card ≤ vecWeight w := by
        dsimp only [vecWeight]
        calc suppW.card = ∑ _i ∈ suppW, 1 := by simp
          _ ≤ ∑ i ∈ suppW, w i := Finset.sum_le_sum fun i hi =>
              Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
          _ ≤ ∑ i : Fin n, w i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      exact h1.trans (Finset.mem_filter.mp hw).2
    have hinj : ((X.filter fun v => vecDist u v ≤ d).filter fun v => vecAbsSub u v = w).card ≤
        (Finset.univ : Finset ({i : Fin n // i ∈ suppW} → Bool)).card := by
      refine Finset.card_le_card_of_injOn (fun v i => decide (v i.1 < u i.1))
        (fun _ _ => Finset.mem_univ _) (fun v₁ hv₁ v₂ hv₂ heq => ?_)
      have hw1 : vecAbsSub u v₁ = w := (Finset.mem_filter.mp hv₁).2
      have hw2 : vecAbsSub u v₂ = w := (Finset.mem_filter.mp hv₂).2
      funext i
      have hd1 : natDist (u i) (v₁ i) = w i := congrFun hw1 i
      have hd2 : natDist (u i) (v₂ i) = w i := congrFun hw2 i
      by_cases hwi : w i = 0
      · dsimp only [natDist] at hd1 hd2; omega
      · have hi_mem : i ∈ suppW := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩
        have hlt_eq : decide (v₁ i < u i) = decide (v₂ i < u i) := congrFun heq ⟨i, hi_mem⟩
        dsimp only [natDist] at hd1 hd2
        by_cases h1 : v₁ i < u i
        · have h2 : v₂ i < u i := by rw [decide_eq_true h1] at hlt_eq; exact of_decide_eq_true hlt_eq.symm
          omega
        · have h2 : ¬ v₂ i < u i := by
            rw [decide_eq_false h1] at hlt_eq; exact of_decide_eq_false hlt_eq.symm
          omega
    refine hinj.trans ?_
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) hsupp_le
  refine (Finset.sum_le_sum hfib_le).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm, card_weight_le_eq_choose]

/-- Decreasing-weight vector helper: given `x : Fin n → ℕ` and `Δ ≤ vecWeight x`, there exists
`x' : Fin n → ℕ` with `∀ i, x' i ≤ x i` and `vecWeight x' = vecWeight x - Δ`. -/
private theorem exists_le_vecWeight_sub {n : ℕ} (x : Fin n → ℕ) :
    ∀ Δ : ℕ, Δ ≤ vecWeight x →
      ∃ x' : Fin n → ℕ, (∀ i, x' i ≤ x i) ∧ vecWeight x' = vecWeight x - Δ := by
  intro Δ
  induction Δ with
  | zero => intro _; exact ⟨x, fun _ => le_rfl, by simp⟩
  | succ Δ ih =>
      intro hle
      obtain ⟨x', hx'le, hx'wt⟩ := ih (Nat.le_of_succ_le hle)
      have hpos : 0 < vecWeight x' := by omega
      have hex : ∃ i₀ : Fin n, 0 < x' i₀ := by
        by_contra hall; push Not at hall
        have h0 : vecWeight x' = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hall i)
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨Function.update x' i₀ (x' i₀ - 1), fun i => ?_, ?_⟩
      · by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self]; exact le_trans (Nat.sub_le _ 1) (hx'le i)
        · simp only [Function.update_of_ne hi]; exact hx'le i
      · dsimp only [vecWeight] at hx'wt ⊢
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hx'wt ⊢
        simp only [Function.update_self]
        have hrest : (∑ i ∈ Finset.univ.erase i₀, Function.update x' i₀ (x' i₀ - 1) i) =
            ∑ i ∈ Finset.univ.erase i₀, x' i :=
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
        rw [hrest]; omega

/-- **Proposition 5.5 of Sherstov–Wu (Truncated Mass Ratio for Locally Smooth Functions):**
For any box `X = boxSet r`, `d ≤ θ`, and nonnegative `K`-smooth function `Λ` on `X|_{≤ θ}` (`K ≥ 1`),
`Λ(X|_{≤ θ}) ≤ K ^ d · (n + d).choose d · Λ(X|_{≤ θ - d})`. -/
theorem prop55_smooth_weight_step {n θ d : ℕ} {K : ℝ} (hK : 1 ≤ K) (hdθ : d ≤ θ)
    (r : Fin n → ℕ) (Λ : (Fin n → ℕ) → ℝ)
    (hnn : ∀ x ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), 0 ≤ Λ x)
    (hsm : IsLocallySmooth K ((boxSet r).filter fun v => vecWeight v ≤ θ) Λ) :
    (∑ x ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), Λ x) ≤
      K ^ d * ((n + d).choose d : ℝ) *
        ∑ x' ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ - d), Λ x' := by
  classical
  let Xθ := (boxSet r).filter fun v => vecWeight v ≤ θ
  let Xθd := (boxSet r).filter fun v => vecWeight v ≤ θ - d
  have hpick : ∀ x ∈ Xθ, ∃ x' ∈ Xθd, (∀ i, x' i ≤ x i) ∧ vecDist x x' ≤ d := fun x hx => by
    obtain ⟨hxB, hxw⟩ := Finset.mem_filter.mp hx
    by_cases hle : vecWeight x ≤ θ - d
    · exact ⟨x, Finset.mem_filter.mpr ⟨hxB, hle⟩, fun _ => le_rfl, by simp [vecDist, natDist]⟩
    · let Δ := vecWeight x - (θ - d)
      have hΔ_le : Δ ≤ vecWeight x := Nat.sub_le _ _
      obtain ⟨x', hx'le, hx'wt⟩ := exists_le_vecWeight_sub x Δ hΔ_le
      refine ⟨x', Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun i =>
          le_trans (hx'le i) ((mem_boxSet _ _).mp hxB i), by omega⟩, hx'le, ?_⟩
      have hdist : vecDist x x' = Δ := by
        dsimp only [vecDist]
        have heq : ∀ i : Fin n, natDist (x i) (x' i) = x i - x' i := fun i => by
          have := hx'le i; dsimp only [natDist]; omega
        simp_rw [heq]
        have hadd : (∑ i : Fin n, (x i - x' i)) + vecWeight x' = vecWeight x := by
          dsimp only [vecWeight]; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hx'le i)
        omega
      rw [hdist]; dsimp only [Δ]; omega
  let pick (x : Fin n → ℕ) : Fin n → ℕ :=
    if hx : x ∈ Xθ then Classical.choose (hpick x hx) else fun _ => 0
  have hfib : (∑ x ∈ Xθ, Λ x) = ∑ x' ∈ Xθd, ∑ x ∈ Xθ.filter (fun x => pick x = x'), Λ x := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun x hx => by
      dsimp only [pick]; simp only [hx, ↓reduceDIte]; exact (Classical.choose_spec (hpick x hx)).1) _
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x' hx' => ?_
  have hx'θ : x' ∈ Xθ := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1,
    le_trans (Finset.mem_filter.mp hx').2 (Nat.sub_le θ d)⟩
  have hterm : ∀ x ∈ Xθ.filter (fun x => pick x = x'), Λ x ≤ K ^ d * Λ x' := fun x hx => by
    obtain ⟨hxθ, hpx⟩ := Finset.mem_filter.mp hx
    have hspec := Classical.choose_spec (hpick x hxθ)
    have hx'eq : Classical.choose (hpick x hxθ) = x' := by
      dsimp only [pick] at hpx; simpa only [hxθ, ↓reduceDIte] using hpx
    have hdist : vecDist x x' ≤ d := by rw [← hx'eq]; exact hspec.2.2
    have hsm_x := hsm x hxθ x' hx'θ
    rw [abs_of_nonneg (hnn x hxθ), abs_of_nonneg (hnn x' hx'θ)] at hsm_x
    exact hsm_x.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hdist) (hnn x' hx'θ))
  have hcard : (Xθ.filter fun x => pick x = x').card ≤ (n + d).choose d := by
    rw [← card_weight_le_eq_choose n d]
    refine Finset.card_le_card_of_injOn (fun x i => x i - x' i) (fun x hx => ?_)
      (fun x₁ hx₁ x₂ hx₂ heq => ?_)
    · obtain ⟨hxθ, hpx⟩ := Finset.mem_filter.mp hx
      have hspec := Classical.choose_spec (hpick x hxθ)
      have hx'eq : Classical.choose (hpick x hxθ) = x' := by
        dsimp only [pick] at hpx; simpa only [hxθ, ↓reduceDIte] using hpx
      have hle : ∀ i, x' i ≤ x i := by rw [← hx'eq]; exact hspec.2.1
      have hdist : vecDist x x' ≤ d := by rw [← hx'eq]; exact hspec.2.2
      have hwt : vecWeight (fun i => x i - x' i) ≤ d := by
        have : vecWeight (fun i => x i - x' i) = vecDist x x' := by
          dsimp only [vecWeight, vecDist]
          exact Finset.sum_congr rfl fun i _ => by have := hle i; dsimp only [natDist]; omega
        rw [this]; exact hdist
      exact Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun i =>
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hwt, hwt⟩
    · have h1 := (Classical.choose_spec (hpick x₁ (Finset.mem_filter.mp hx₁).1)).2.1
      have h2 := (Classical.choose_spec (hpick x₂ (Finset.mem_filter.mp hx₂).1)).2.1
      have he1 : Classical.choose (hpick x₁ (Finset.mem_filter.mp hx₁).1) = x' := by
        have := (Finset.mem_filter.mp hx₁).2; dsimp only [pick] at this
        simpa only [(Finset.mem_filter.mp hx₁).1, ↓reduceDIte] using this
      have he2 : Classical.choose (hpick x₂ (Finset.mem_filter.mp hx₂).1) = x' := by
        have := (Finset.mem_filter.mp hx₂).2; dsimp only [pick] at this
        simpa only [(Finset.mem_filter.mp hx₂).1, ↓reduceDIte] using this
      rw [he1] at h1; rw [he2] at h2
      funext i; have hsub : x₁ i - x' i = x₂ i - x' i := congrFun heq i
      have := h1 i; have := h2 i; omega
  calc (∑ x ∈ Xθ.filter (fun x => pick x = x'), Λ x)
      ≤ ∑ _x ∈ Xθ.filter (fun x => pick x = x'), K ^ d * Λ x' := Finset.sum_le_sum hterm
    _ = ((Xθ.filter (fun x => pick x = x')).card : ℝ) * (K ^ d * Λ x') := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n + d).choose d : ℝ) * (K ^ d * Λ x') :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by positivity) (hnn x' hx'θ))
    _ = K ^ d * ((n + d).choose d : ℝ) * Λ x' := by ring

/-- **Proposition 5.6 of Sherstov–Wu (Punctured-Ball Mass Bound for Locally Smooth Functions):**
For `X = boxSet r`, `2 * d < θ`, `2 * d < vecWeight r`, `K ≥ 1`, and nonnegative `K`-smooth `Λ`
on `X|_{≤ θ}`, every point `u ∈ X` satisfies
`Λ(X|_{≤ θ}) ≤ 2^{d + 1} · K^{2 d + 1} · (n + d).choose d · Λ(X|_{≤ θ} \ B_d(u))`. -/
theorem prop56_smooth_ball_complement {n θ d : ℕ} {K : ℝ} (r : Fin n → ℕ) (hK : 1 ≤ K)
    (hdθ : 2 * d < θ) (hdr : 2 * d < vecWeight r)
    (Λ : (Fin n → ℕ) → ℝ)
    (hnn : ∀ x ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), 0 ≤ Λ x)
    (hsm : IsLocallySmooth K ((boxSet r).filter fun v => vecWeight v ≤ θ) Λ)
    (u : Fin n → ℕ) (hu : u ∈ boxSet r) :
    (∑ x ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), Λ x) ≤
      (2 : ℝ) ^ (d + 1) * K ^ (2 * d + 1) * ((n + d).choose d : ℝ) *
        ∑ x ∈ ((boxSet r).filter (fun v => vecWeight v ≤ θ)).filter (fun v => d < vecDist u v), Λ x := by
  classical
  let Xθ := (boxSet r).filter fun v => vecWeight v ≤ θ
  let B := Xθ.filter fun v => vecDist u v ≤ d
  let Bc := Xθ.filter fun v => d < vecDist u v
  have hsplit : (∑ x ∈ Xθ, Λ x) = (∑ x ∈ B, Λ x) + (∑ x ∈ Bc, Λ x) := by
    rw [← Finset.sum_filter_add_sum_filter_not Xθ (fun v => vecDist u v ≤ d)]
    congr 1; exact Finset.sum_congr (by ext v; simp only [Bc, Finset.mem_filter, not_le]) fun _ _ => rfl
  have hBc_nn : 0 ≤ ∑ x ∈ Bc, Λ x := Finset.sum_nonneg fun x hx => hnn x (Finset.mem_filter.mp hx).1
  by_cases hfar : θ + d < vecWeight u
  · -- `B = ∅`, so `Bc = Xθ`:
    have hB0 : B = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨hxθ, hxd⟩ := Finset.mem_filter.mp hx
      have hxw : vecWeight x ≤ θ := (Finset.mem_filter.mp hxθ).2
      have htri : vecWeight u ≤ vecWeight x + vecDist u x := by
        dsimp only [vecWeight, vecDist]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by dsimp only [natDist]; omega
      omega
    rw [hsplit, hB0, Finset.sum_empty, zero_add]
    have hfac1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) * K ^ (2 * d + 1) * ((n + d).choose d : ℝ) := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
      have hK1 : (1 : ℝ) ≤ K ^ (2 * d + 1) := one_le_pow₀ hK
      have hc1 : (1 : ℝ) ≤ ((n + d).choose d : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_add_left d n)
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ (2 : ℝ) ^ (d + 1) * K ^ (2 * d + 1) * ((n + d).choose d : ℝ) := by gcongr
    exact le_mul_of_one_le_left hBc_nn hfac1
  · -- Construct `u' ∈ Bc` with `vecDist u u' = d + 1`:
    have hu_le : vecWeight u ≤ θ + d := Nat.le_of_not_lt hfar
    have hex_u' : ∃ u' ∈ Bc, vecDist u u' = d + 1 := by
      by_cases hu_gt : d < vecWeight u
      · obtain ⟨u', hu'le, hu'wt⟩ := exists_le_vecWeight_sub u (d + 1) (by omega)
        have hu'dist : vecDist u u' = d + 1 := by
          dsimp only [vecDist]
          have heq : ∀ i, natDist (u i) (u' i) = u i - u' i := fun i => by
            have := hu'le i; dsimp only [natDist]; omega
          simp_rw [heq]
          have hadd : (∑ i : Fin n, (u i - u' i)) + vecWeight u' = vecWeight u := by
            dsimp only [vecWeight]; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hu'le i)
          omega
        refine ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun i =>
            le_trans (hu'le i) ((mem_boxSet _ _).mp hu i), by omega⟩, by omega⟩, hu'dist⟩
      · -- `vecWeight u ≤ d`: increase coordinates inside `boxSet r` by `d + 1` using `r - u`:
        let gap : Fin n → ℕ := fun i => r i - u i
        have hgap_wt : d + 1 ≤ vecWeight gap := by
          have hadd : vecWeight gap + vecWeight u = vecWeight r := by
            dsimp only [vecWeight, gap]; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel ((mem_boxSet _ _).mp hu i)
          omega
        obtain ⟨g', hg'le, hg'wt⟩ := exists_le_vecWeight_sub gap (vecWeight gap - (d + 1)) (Nat.sub_le _ _)
        let u' : Fin n → ℕ := fun i => u i + g' i
        have hg'_eq : vecWeight g' = d + 1 := by omega
        have hu'dist : vecDist u u' = d + 1 := by
          have : vecDist u u' = vecWeight g' := by
            dsimp only [vecDist, vecWeight, u']
            exact Finset.sum_congr rfl fun i _ => by dsimp only [natDist]; omega
          rw [this, hg'_eq]
        have hu'wt : vecWeight u' = vecWeight u + (d + 1) := by
          dsimp only [vecWeight, u']; rw [Finset.sum_add_distrib]; exact congrArg (vecWeight u + ·) hg'_eq
        refine ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun i => by
            have := (mem_boxSet _ _).mp hu i; have := hg'le i; dsimp only [u', gap] at *; omega,
            by omega⟩, by omega⟩, hu'dist⟩
    obtain ⟨u', hu'Bc, hu'dist⟩ := hex_u'
    have hu'θ : u' ∈ Xθ := (Finset.mem_filter.mp hu'Bc).1
    have hB_le : (∑ x ∈ B, Λ x) ≤
        (2 : ℝ) ^ d * K ^ (2 * d + 1) * ((n + d).choose d : ℝ) * ∑ x ∈ Bc, Λ x := by
      have hpt : ∀ x ∈ B, Λ x ≤ K ^ (2 * d + 1) * Λ u' := fun x hx => by
        obtain ⟨hxθ, hxd⟩ := Finset.mem_filter.mp hx
        have hsm_x := hsm x hxθ u' hu'θ
        rw [abs_of_nonneg (hnn x hxθ), abs_of_nonneg (hnn u' hu'θ)] at hsm_x
        have htri : vecDist x u' ≤ 2 * d + 1 := by
          have ht : vecDist x u' ≤ vecDist u x + vecDist u u' := by
            dsimp only [vecDist]; rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun i _ => by dsimp only [natDist]; omega
          omega
        exact hsm_x.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK htri) (hnn u' hu'θ))
      have hBcard : (B.card : ℝ) ≤ (2 : ℝ) ^ d * ((n + d).choose d : ℝ) := by
        exact_mod_cast card_l1Ball_le n d u Xθ
      have hu'_le_sum : Λ u' ≤ ∑ x ∈ Bc, Λ x :=
        Finset.single_le_sum (fun x hx => hnn x (Finset.mem_filter.mp hx).1) hu'Bc
      calc (∑ x ∈ B, Λ x) ≤ ∑ _x ∈ B, K ^ (2 * d + 1) * Λ u' := Finset.sum_le_sum hpt
        _ = (B.card : ℝ) * (K ^ (2 * d + 1) * Λ u') := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ d * ((n + d).choose d : ℝ)) * (K ^ (2 * d + 1) * ∑ x ∈ Bc, Λ x) :=
            mul_le_mul hBcard (mul_le_mul_of_nonneg_left hu'_le_sum (by positivity))
              (mul_nonneg (by positivity) (hnn u' hu'θ)) (by positivity)
        _ = (2 : ℝ) ^ d * K ^ (2 * d + 1) * ((n + d).choose d : ℝ) * ∑ x ∈ Bc, Λ x := by ring
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ d * K ^ (2 * d + 1) * ((n + d).choose d : ℝ) := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have hK1 : (1 : ℝ) ≤ K ^ (2 * d + 1) := one_le_pow₀ hK
      have hc1 : (1 : ℝ) ≤ ((n + d).choose d : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_add_left d n)
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ (2 : ℝ) ^ d * K ^ (2 * d + 1) * ((n + d).choose d : ℝ) := by gcongr
    rw [hsplit, pow_succ]
    have h2' : ∑ x ∈ Bc, Λ x ≤ (2 : ℝ) ^ d * K ^ (2 * d + 1) * ((n + d).choose d : ℝ) * ∑ x ∈ Bc, Λ x :=
      le_mul_of_one_le_left hBc_nn h1_le
    linarith

/-! ## Section 4: Locally Smooth Weight Transfer (`Lemmas 5.7–5.9`, `Corollaries 5.10–5.11`, `Lemma 5.12`) -/

/-- The coordinate-wise bounding box `cube(u, v) = ∏_i [min(u_i, v_i), max(u_i, v_i)]`
(Sherstov–Wu Section 5.4). -/
def intCube {n : ℕ} (u v : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i : Fin n => Finset.Icc (min (u i) (v i)) (max (u i) (v i))

/-- Membership characterization for `intCube u v`. -/
theorem mem_intCube {n : ℕ} {u v x : Fin n → ℕ} :
    x ∈ intCube u v ↔ ∀ i : Fin n, min (u i) (v i) ≤ x i ∧ x i ≤ max (u i) (v i) := by
  simp [intCube, Fintype.mem_piFinset, Finset.mem_Icc]

/-- **Lemma 5.7 of Sherstov–Wu (Shifted Orthogonality Corrector `ζ_{u,v}` on `cube(u, v)`):**
For any `u, v : Fin n → ℕ` and `d < vecDist u v`, there exists `ζ : (Fin n → ℕ) → ℝ` supported on
`{u} ∪ {x ∈ cube(u, v) : vecDist x v ≤ d}` with `ζ u = 1`, `∑_{x ∈ cube(u, v)} |ζ x| ≤ 1 + 2^d *
(vecDist u v).choose d`, and `HasOrthGeOn (intCube u v) (d + 1) ζ`. -/
theorem lemma57_shifted_corrector {n : ℕ} (u v : Fin n → ℕ) (d : ℕ) (hd : d < vecDist u v) :
    ∃ ζ : (Fin n → ℕ) → ℝ,
      (∀ x, ζ x ≠ 0 → x = u ∨ (x ∈ intCube u v ∧ vecDist x v ≤ d)) ∧
      ζ u = 1 ∧
      (∑ x ∈ intCube u v, |ζ x|) ≤ 1 + (2 : ℝ) ^ d * ((vecDist u v).choose d : ℝ) ∧
      HasOrthGeOn (intCube u v) (d + 1) ζ := by
  classical
  let uStar : Fin n → ℕ := vecAbsSub u v
  have hwt_eq : vecWeight uStar = vecDist u v := rfl
  obtain ⟨hsupp, hval_u, hl1, horth⟩ := rsCorrectorNat_spec uStar d (by rwa [hwt_eq])
  -- Bijection `φ : boxSet uStar ≃ intCube u v` via `w ↦ (if v i ≤ u i then v i + w i else v i - w i)`:
  let toCube (w : Fin n → ℕ) : Fin n → ℕ := fun i => if v i ≤ u i then v i + w i else v i - w i
  let fromCube (x : Fin n → ℕ) : Fin n → ℕ := vecAbsSub x v
  have hto_mem : ∀ w ∈ boxSet uStar, toCube w ∈ intCube u v := fun w hw => by
    rw [mem_intCube]; intro i
    have hwi := (mem_boxSet _ _).mp hw i
    dsimp only [toCube, uStar, vecAbsSub, natDist] at hwi ⊢
    split_ifs <;> omega
  have hfrom_mem : ∀ x ∈ intCube u v, fromCube x ∈ boxSet uStar := fun x hx => by
    rw [mem_boxSet]; intro i
    have hxi := mem_intCube.mp hx i
    dsimp only [fromCube, uStar, vecAbsSub, natDist] at hxi ⊢
    omega
  have hleft : ∀ w ∈ boxSet uStar, fromCube (toCube w) = w := fun w hw => funext fun i => by
    have hwi := (mem_boxSet _ _).mp hw i
    dsimp only [fromCube, toCube, uStar, vecAbsSub, natDist] at hwi ⊢
    split_ifs <;> omega
  have hright : ∀ x ∈ intCube u v, toCube (fromCube x) = x := fun x hx => funext fun i => by
    have hxi := mem_intCube.mp hx i
    dsimp only [fromCube, toCube, vecAbsSub, natDist] at hxi ⊢
    split_ifs <;> omega
  let ζ (x : Fin n → ℕ) : ℝ := if x ∈ intCube u v then rsCorrectorNat uStar d (fromCube x) else 0
  have hu_mem : u ∈ intCube u v := mem_intCube.mpr fun i => ⟨min_le_left _ _, le_max_left _ _⟩
  refine ⟨ζ, fun x hx => ?_, ?_, ?_, ?_⟩
  · have hxC : x ∈ intCube u v := by by_contra h; exact hx (by simp [ζ, h])
    have hne : rsCorrectorNat uStar d (fromCube x) ≠ 0 := by simpa [ζ, hxC] using hx
    rcases hsupp (fromCube x) hne with heq | ⟨_, hwt⟩
    · left
      have h1 : toCube (fromCube x) = toCube uStar := congrArg toCube heq
      have hu_to : toCube uStar = u := funext fun i => by
        dsimp only [toCube, uStar, vecAbsSub, natDist]; split_ifs <;> omega
      rw [hright x hxC, hu_to] at h1; exact h1
    · right; exact ⟨hxC, hwt⟩
  · simp only [ζ, hu_mem, ↓reduceIte]
    have : fromCube u = uStar := rfl
    rw [this]; exact hval_u
  · have hsum_eq : (∑ x ∈ intCube u v, |ζ x|) = l1On (boxSet uStar) (rsCorrectorNat uStar d) := by
      dsimp only [l1On]
      refine Finset.sum_bij (fun x _ => fromCube x) hfrom_mem
        (fun x₁ hx₁ x₂ hx₂ h => by rw [← hright x₁ hx₁, ← hright x₂ hx₂, h])
        (fun w hw => ⟨toCube w, hto_mem w hw, hleft w hw⟩)
        (fun x hx => by simp [ζ, hx])
    rw [hsum_eq, ← hwt_eq]; exact hl1
  · -- Orthogonality: on `intCube u v`, `x i = v i + s_i * fromCube x i` (degree-1 affine map!):
    refine ⟨fun x hx => by by_contra h; exact hx (by simp [ζ, h]), fun P hP => ?_⟩
    dsimp only [innerPolyOn]
    let subMap : Fin n → MvPolynomial (Fin n) ℝ := fun i =>
      if v i ≤ u i then MvPolynomial.C (v i : ℝ) + MvPolynomial.X i
      else MvPolynomial.C (v i : ℝ) - MvPolynomial.X i
    let Q : MvPolynomial (Fin n) ℝ := MvPolynomial.aeval subMap P
    have hQ_eval : ∀ w ∈ boxSet uStar,
        MvPolynomial.eval (fun i => (w i : ℝ)) Q =
        MvPolynomial.eval (fun i => (toCube w i : ℝ)) P := fun w hw => by
      dsimp only [Q]
      have hcoord : ∀ i : Fin n, MvPolynomial.eval (fun j => (w j : ℝ)) (subMap i) = (toCube w i : ℝ) := fun i => by
        have hwi := (mem_boxSet _ _).mp hw i
        dsimp only [subMap, toCube, uStar, vecAbsSub, natDist] at hwi ⊢
        split_ifs with hle
        · simp [Nat.cast_add]
        · simp only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
          rw [Nat.cast_sub (by omega)]
      clear hP
      induction P using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.eval_X, MvPolynomial.aeval_X, hcoord i]
    have hQ_deg : Q.totalDegree < d + 1 := by
      have hsub_deg : ∀ i : Fin n, (subMap i).totalDegree ≤ 1 := fun i => by
        dsimp only [subMap]; split_ifs
        · exact (MvPolynomial.totalDegree_add _ _).trans
            (max_le (by rw [MvPolynomial.totalDegree_C]; omega) (MvPolynomial.totalDegree_X (R := ℝ) _).le)
        · exact (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (by rw [MvPolynomial.totalDegree_C]; omega) (MvPolynomial.totalDegree_X (R := ℝ) _).le)
      have hle : Q.totalDegree ≤ P.totalDegree := by
        dsimp only [Q]; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
        have hgen : ∀ s : Finset (Fin n →₀ ℕ), (∀ m' ∈ s, m'.sum (fun _ k => k) ≤ P.totalDegree) →
            (∑ m' ∈ s, (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) (P.coeff m') *
              ∏ i : Fin n, (subMap i) ^ m' i).totalDegree ≤ P.totalDegree := fun s hs => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert m' s hm' ih =>
              rw [Finset.sum_insert hm']
              refine (MvPolynomial.totalDegree_add _ _).trans
                (max_le ?_ (ih fun m'' hm'' => hs m'' (Finset.mem_insert_of_mem hm'')))
              refine (MvPolynomial.totalDegree_mul _ _).trans ?_
              rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.totalDegree_C, zero_add]
              refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
              have hsum : (∑ i : Fin n, ((subMap i) ^ m' i).totalDegree) ≤ ∑ i : Fin n, m' i :=
                Finset.sum_le_sum fun i _ =>
                  (MvPolynomial.totalDegree_pow _ _).trans
                    ((Nat.mul_le_mul_left _ (hsub_deg i)).trans (by simp))
              exact hsum.trans ((Finsupp.sum_fintype m' (fun _ k => k) (fun _ => rfl)).symm.trans_le
                (hs m' (Finset.mem_insert_self m' s)))
        exact hgen P.support fun m' hm' => MvPolynomial.le_totalDegree hm'
      omega
    have hsum_eq : (∑ x ∈ intCube u v, ζ x * MvPolynomial.eval (fun i => (x i : ℝ)) P) =
        ∑ w ∈ boxSet uStar, rsCorrectorNat uStar d w * MvPolynomial.eval (fun i => (w i : ℝ)) Q := by
      refine Finset.sum_bij (fun x _ => fromCube x) hfrom_mem
        (fun x₁ hx₁ x₂ hx₂ h => by rw [← hright x₁ hx₁, ← hright x₂ hx₂, h])
        (fun w hw => ⟨toCube w, hto_mem w hw, hleft w hw⟩)
        (fun x hx => by
          simp only [ζ, hx, ↓reduceIte]
          rw [hQ_eval (fromCube x) (hfrom_mem x hx), hright x hx])
    rw [hsum_eq]; exact horth.2 Q hQ_deg

/-- **Lemma 5.8 of Sherstov–Wu (Locally Smooth Point-Spike Transfer Function `Z_u`):**
Given a box `X = boxSet r`, `3 * d < θ`, `3 * d < vecWeight r`, `K ≥ 1`, a `K`-smooth probability
distribution `Λ` on `X|_{≤ θ}`, a point `u ∈ X`, and a diameter upper bound `Δ` with
`∀ v ∈ X|_{≤ θ}, vecDist u v ≤ Δ`, there exists `Z : (Fin n → ℕ) → ℝ` such that:
1. `Z x ≠ 0 → x ∈ X|_{≤ θ} ∨ x = u`,
2. `Z u = 1`,
3. `HasOrthGeOn (boxSet r) (d + 1) Z`,
4. `∑_{x ∈ X} |Z x| ≤ 2^d * Δ.choose d + 1`,
5. `∀ x ∈ X, x ≠ u → |Z x| ≤ 2^{3d+1} * K^{4d+1} * ((n+d).choose d)^3 * (Δ.choose d) * Λ x`. -/
theorem lemma58_smooth_spike {n θ d Δ : ℕ} {K : ℝ} (r : Fin n → ℕ) (hK : 1 ≤ K)
    (hdθ : 3 * d < θ) (hdr : 3 * d < vecWeight r)
    (Λ : (Fin n → ℕ) → ℝ)
    (hΛ_nn : ∀ x ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), 0 ≤ Λ x)
    (hΛ_sum : (∑ x ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), Λ x) = 1)
    (hΛ_sm : IsLocallySmooth K ((boxSet r).filter fun v => vecWeight v ≤ θ) Λ)
    (u : Fin n → ℕ) (hu : u ∈ boxSet r)
    (hΔ : ∀ v ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), vecDist u v ≤ Δ) :
    ∃ Z : (Fin n → ℕ) → ℝ,
      (∀ x, Z x ≠ 0 → x ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ) ∨ x = u) ∧
      Z u = 1 ∧
      HasOrthGeOn (boxSet r) (d + 1) Z ∧
      (∑ x ∈ boxSet r, |Z x|) ≤ (2 : ℝ) ^ d * (Δ.choose d : ℝ) + 1 ∧
      ∀ x ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), x ≠ u →
        |Z x| ≤ (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
          ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) * Λ x := by
  classical
  let Xθ := (boxSet r).filter fun v => vecWeight v ≤ θ
  let Xθd := (boxSet r).filter fun v => vecWeight v ≤ θ - d
  let V := Xθd.filter fun v => d < vecDist u v
  -- Equation (5.36): `1 ≤ 2^{d+1} K^{3d+1} ((n+d).choose d)^2 * Λ(V)`:
  have hmass_V : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) * K ^ (3 * d + 1) * ((n + d).choose d : ℝ) ^ 2 *
      ∑ v ∈ V, Λ v := by
    have h1 := prop55_smooth_weight_step hK (by omega : d ≤ θ) r Λ hΛ_nn hΛ_sm
    have hsub_θd : Xθd ⊆ Xθ := fun v hv => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hv).1, le_trans (Finset.mem_filter.mp hv).2 (Nat.sub_le θ d)⟩
    have h2 := prop56_smooth_ball_complement r hK (by omega : 2 * d < θ - d) (by omega : 2 * d < vecWeight r)
      Λ (fun x hx => hΛ_nn x (hsub_θd hx)) (isLocallySmooth_subset hsub_θd hΛ_sm) u hu
    rw [hΛ_sum] at h1
    have hcomb := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc (1 : ℝ) ≤ K ^ d * ((n + d).choose d : ℝ) *
            ((2 : ℝ) ^ (d + 1) * K ^ (2 * d + 1) * ((n + d).choose d : ℝ) * ∑ v ∈ V, Λ v) := hcomb
      _ = (2 : ℝ) ^ (d + 1) * (K ^ d * K ^ (2 * d + 1)) * ((n + d).choose d : ℝ) ^ 2 * ∑ v ∈ V, Λ v := by ring
      _ = (2 : ℝ) ^ (d + 1) * K ^ (3 * d + 1) * ((n + d).choose d : ℝ) ^ 2 * ∑ v ∈ V, Λ v := by
          rw [← pow_add, show d + (2 * d + 1) = 3 * d + 1 by omega]
  have hΛV_pos : 0 < ∑ v ∈ V, Λ v := by
    by_contra hle; push Not at hle
    have hfac_nn : 0 ≤ (2 : ℝ) ^ (d + 1) * K ^ (3 * d + 1) * ((n + d).choose d : ℝ) ^ 2 := by positivity
    have : (2 : ℝ) ^ (d + 1) * K ^ (3 * d + 1) * ((n + d).choose d : ℝ) ^ 2 * ∑ v ∈ V, Λ v ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfac_nn hle
    linarith
  -- For each `v ∈ V`, extract `ζ_v` via Lemma 5.7 (extended by `0` outside `intCube u v`):
  have hζ_ex : ∀ v : Fin n → ℕ, v ∈ V →
      ∃ ζ : (Fin n → ℕ) → ℝ,
        (∀ x, ζ x ≠ 0 → x = u ∨ (x ∈ intCube u v ∧ vecDist x v ≤ d)) ∧
        ζ u = 1 ∧
        (∑ x ∈ intCube u v, |ζ x|) ≤ 1 + (2 : ℝ) ^ d * ((vecDist u v).choose d : ℝ) ∧
        HasOrthGeOn (intCube u v) (d + 1) ζ :=
    fun v hv => lemma57_shifted_corrector u v d (Finset.mem_filter.mp hv).2
  let ζ (v : Fin n → ℕ) (x : Fin n → ℕ) : ℝ :=
    if hv : v ∈ V then Classical.choose (hζ_ex v hv) x else 0
  have hζ_supp : ∀ v ∈ V, ∀ x, ζ v x ≠ 0 → x = u ∨ (x ∈ intCube u v ∧ vecDist x v ≤ d) := fun v hv x hx => by
    dsimp only [ζ] at hx; simp only [hv, ↓reduceDIte] at hx
    exact (Classical.choose_spec (hζ_ex v hv)).1 x hx
  have hζ_u : ∀ v ∈ V, ζ v u = 1 := fun v hv => by
    dsimp only [ζ]; simp only [hv, ↓reduceDIte]; exact (Classical.choose_spec (hζ_ex v hv)).2.1
  have hζ_cube_sub : ∀ v ∈ V, intCube u v ⊆ boxSet r := fun v hv x hx => by
    rw [mem_boxSet]; intro i
    have hxi := (mem_intCube.mp hx i).2
    have hui := (mem_boxSet _ _).mp hu i
    have hvi := (mem_boxSet _ _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1 i
    exact hxi.trans (max_le hui hvi)
  have hζ_supp_Xθ : ∀ v ∈ V, ∀ x, ζ v x ≠ 0 → x ∈ Xθ ∨ x = u := fun v hv x hx => by
    rcases hζ_supp v hv x hx with rfl | ⟨hxC, hxd⟩
    · exact Or.inr rfl
    · left
      have hvw : vecWeight v ≤ θ - d := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hxw : vecWeight x ≤ vecWeight v + vecDist x v := by
        dsimp only [vecWeight, vecDist]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by dsimp only [natDist]; omega
      exact Finset.mem_filter.mpr ⟨hζ_cube_sub v hv hxC, by omega⟩
  have hζ_l1 : ∀ v ∈ V, (∑ x ∈ boxSet r, |ζ v x|) ≤ (2 : ℝ) ^ d * (Δ.choose d : ℝ) + 1 := fun v hv => by
    have hvθ : v ∈ Xθ := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1,
      le_trans (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2 (Nat.sub_le θ d)⟩
    have hsum_cube : (∑ x ∈ boxSet r, |ζ v x|) = ∑ x ∈ intCube u v, |ζ v x| := by
      symm
      refine Finset.sum_subset (hζ_cube_sub v hv) fun x _ hnx => ?_
      have hz : ζ v x = 0 := by
        by_contra hne
        rcases hζ_supp v hv x hne with rfl | ⟨hxC, _⟩
        · exact hnx (mem_intCube.mpr fun i => ⟨min_le_left _ _, le_max_left _ _⟩)
        · exact hnx hxC
      simp [hz]
    rw [hsum_cube]
    have hspec := (Classical.choose_spec (hζ_ex v hv)).2.2.1
    have hch : ((vecDist u v).choose d : ℝ) ≤ (Δ.choose d : ℝ) :=
      by exact_mod_cast Nat.choose_le_choose d (hΔ v hvθ)
    have hrew : (∑ x ∈ intCube u v, |ζ v x|) = ∑ x ∈ intCube u v, |Classical.choose (hζ_ex v hv) x| :=
      Finset.sum_congr rfl fun _ _ => by simp [ζ, hv]
    rw [hrew]
    calc (∑ x ∈ intCube u v, |Classical.choose (hζ_ex v hv) x|)
        ≤ 1 + (2 : ℝ) ^ d * ((vecDist u v).choose d : ℝ) := hspec
      _ ≤ 1 + (2 : ℝ) ^ d * (Δ.choose d : ℝ) := by gcongr
      _ = (2 : ℝ) ^ d * (Δ.choose d : ℝ) + 1 := by ring
  have hζ_inf : ∀ v ∈ V, ∀ x ∈ boxSet r, x ≠ u → |ζ v x| ≤ (2 : ℝ) ^ d * (Δ.choose d : ℝ) :=
    fun v hv x hx hxu => by
      have hpair : |ζ v u| + |ζ v x| ≤ ∑ y ∈ boxSet r, |ζ v y| := by
        rw [← Finset.add_sum_erase _ _ hu]
        exact add_le_add le_rfl (Finset.single_le_sum (f := fun y => |ζ v y|) (fun _ _ => abs_nonneg _)
          (Finset.mem_erase.mpr ⟨hxu, hx⟩))
      rw [hζ_u v hv, abs_one] at hpair
      linarith [hζ_l1 v hv]
  -- Define `Z x = (∑_{v ∈ V} Λ v * ζ v x) / (∑_{v ∈ V} Λ v)`:
  let W : ℝ := ∑ v ∈ V, Λ v
  let Z (x : Fin n → ℕ) : ℝ := W⁻¹ * ∑ v ∈ V, Λ v * ζ v x
  have hZ_supp : ∀ x, Z x ≠ 0 → x ∈ Xθ ∨ x = u := fun x hx => by
    by_contra hnot; push Not at hnot
    have h0 : (∑ v ∈ V, Λ v * ζ v x) = 0 := Finset.sum_eq_zero fun v hv => by
      have hζ0 : ζ v x = 0 := by
        by_contra hne
        rcases hζ_supp_Xθ v hv x hne with h1 | h2
        · exact hnot.1 h1
        · exact hnot.2 h2
      rw [hζ0, mul_zero]
    exact hx (by dsimp only [Z]; rw [h0, mul_zero])
  refine ⟨Z, hZ_supp, ?_, ?_, ?_, ?_⟩
  · dsimp only [Z]
    rw [Finset.sum_congr rfl fun v hv => by rw [hζ_u v hv, mul_one]]
    exact inv_mul_cancel₀ hΛV_pos.ne'
  · refine ⟨fun x hx => by
      rcases hZ_supp x hx with hxθ | rfl
      · exact (Finset.mem_filter.mp hxθ).1
      · exact hu, fun P hP => ?_⟩
    dsimp only [innerPolyOn, Z]
    have hrew : (∑ x ∈ boxSet r, (W⁻¹ * ∑ v ∈ V, Λ v * ζ v x) * MvPolynomial.eval (fun i => (x i : ℝ)) P) =
        W⁻¹ * ∑ v ∈ V, Λ v * ∑ x ∈ boxSet r, ζ v x * MvPolynomial.eval (fun i => (x i : ℝ)) P := by
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun v _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    have hzero : ∀ v ∈ V, (∑ x ∈ boxSet r, ζ v x * MvPolynomial.eval (fun i => (x i : ℝ)) P) = 0 := fun v hv => by
      have hsub_eq : (∑ x ∈ boxSet r, ζ v x * MvPolynomial.eval (fun i => (x i : ℝ)) P) =
          ∑ x ∈ intCube u v, Classical.choose (hζ_ex v hv) x * MvPolynomial.eval (fun i => (x i : ℝ)) P := by
        symm
        refine Finset.sum_subset_zero_on_sdiff (hζ_cube_sub v hv) (fun x hx => ?_)
          (fun x _ => by simp [ζ, hv])
        have hnx : x ∉ intCube u v := (Finset.mem_sdiff.mp hx).2
        have hζ0 : ζ v x = 0 := by
          by_contra hne
          rcases hζ_supp v hv x hne with rfl | ⟨hxC, _⟩
          · exact hnx (mem_intCube.mpr fun i => ⟨min_le_left _ _, le_max_left _ _⟩)
          · exact hnx hxC
        rw [hζ0, zero_mul]
      rw [hsub_eq]
      exact (Classical.choose_spec (hζ_ex v hv)).2.2.2.2 P hP
    rw [Finset.sum_eq_zero fun v hv => by rw [hzero v hv, mul_zero], mul_zero]
  · -- `ℓ₁` bound (eq. 5.34):
    have hpt : ∀ x ∈ boxSet r, |Z x| ≤ W⁻¹ * ∑ v ∈ V, Λ v * |ζ v x| := fun x _ => by
      dsimp only [Z]; rw [abs_mul, abs_of_pos (inv_pos.mpr hΛV_pos)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (inv_nonneg.mpr hΛV_pos.le)
      exact Finset.sum_le_sum fun v hv => by
        have hvθ : v ∈ Xθ := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1,
          le_trans (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2 (Nat.sub_le θ d)⟩
        rw [abs_mul, abs_of_nonneg (hΛ_nn v hvθ)]
    calc (∑ x ∈ boxSet r, |Z x|)
        ≤ ∑ x ∈ boxSet r, W⁻¹ * ∑ v ∈ V, Λ v * |ζ v x| := Finset.sum_le_sum hpt
      _ = W⁻¹ * ∑ v ∈ V, Λ v * ∑ x ∈ boxSet r, |ζ v x| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ ≤ W⁻¹ * ∑ v ∈ V, Λ v * ((2 : ℝ) ^ d * (Δ.choose d : ℝ) + 1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (inv_nonneg.mpr hΛV_pos.le)
          have hvθ : v ∈ Xθ := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1,
            le_trans (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2 (Nat.sub_le θ d)⟩
          exact mul_le_mul_of_nonneg_left (hζ_l1 v hv) (hΛ_nn v hvθ)
      _ = W⁻¹ * (W * ((2 : ℝ) ^ d * (Δ.choose d : ℝ) + 1)) := by rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ d * (Δ.choose d : ℝ) + 1 := by rw [← mul_assoc, inv_mul_cancel₀ hΛV_pos.ne', one_mul]
  · -- Pointwise bound (eq. 5.35) for `x ∈ Xθ`, `x ≠ u`:
    intro x hxθ hxu
    have hx : x ∈ boxSet r := (Finset.mem_filter.mp hxθ).1
    have hV_filt : (∑ v ∈ V, Λ v * |ζ v x|) = ∑ v ∈ V.filter (fun v => vecDist x v ≤ d), Λ v * |ζ v x| := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnv => ?_
      have hgt : ¬ vecDist x v ≤ d := fun hle => hnv (Finset.mem_filter.mpr ⟨hv, hle⟩)
      have hζ0 : ζ v x = 0 := by
        by_contra hne
        rcases hζ_supp v hv x hne with rfl | ⟨_, hle⟩
        · exact hxu rfl
        · exact hgt hle
      rw [hζ0, abs_zero, mul_zero]
    have hterm : ∀ v ∈ V.filter (fun v => vecDist x v ≤ d),
        Λ v * |ζ v x| ≤ K ^ d * Λ x * ((2 : ℝ) ^ d * (Δ.choose d : ℝ)) := fun v hv => by
      obtain ⟨hvV, hdv⟩ := Finset.mem_filter.mp hv
      have hvθ : v ∈ Xθ := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hvV).1).1,
        le_trans (Finset.mem_filter.mp (Finset.mem_filter.mp hvV).1).2 (Nat.sub_le θ d)⟩
      have hsm := hΛ_sm v hvθ x hxθ
      rw [abs_of_nonneg (hΛ_nn v hvθ), abs_of_nonneg (hΛ_nn x hxθ)] at hsm
      have hdist_symm : vecDist v x = vecDist x v := by
        dsimp only [vecDist]; exact Finset.sum_congr rfl fun i _ => by dsimp only [natDist]; omega
      rw [hdist_symm] at hsm
      have hΛ_le : Λ v ≤ K ^ d * Λ x :=
        hsm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hdv) (hΛ_nn x hxθ))
      exact mul_le_mul hΛ_le (hζ_inf v hvV x hx hxu) (abs_nonneg _) (mul_nonneg (by positivity) (hΛ_nn x hxθ))
    have hcard_ball : ((V.filter fun v => vecDist x v ≤ d).card : ℝ) ≤
        (2 : ℝ) ^ d * ((n + d).choose d : ℝ) := by
      exact_mod_cast card_l1Ball_le n d x V
    have hWinv : W⁻¹ ≤ (2 : ℝ) ^ (d + 1) * K ^ (3 * d + 1) * ((n + d).choose d : ℝ) ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hΛV_pos]; exact hmass_V
    have hZ_abs : |Z x| ≤ W⁻¹ * ∑ v ∈ V, Λ v * |ζ v x| := by
      dsimp only [Z]; rw [abs_mul, abs_of_pos (inv_pos.mpr hΛV_pos)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (inv_nonneg.mpr hΛV_pos.le)
      exact Finset.sum_le_sum fun v hv => by
        have hvθ : v ∈ Xθ := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1,
          le_trans (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2 (Nat.sub_le θ d)⟩
        rw [abs_mul, abs_of_nonneg (hΛ_nn v hvθ)]
    calc |Z x| ≤ W⁻¹ * ∑ v ∈ V.filter (fun v => vecDist x v ≤ d), Λ v * |ζ v x| := by
            rw [← hV_filt]; exact hZ_abs
      _ ≤ W⁻¹ * ∑ _v ∈ V.filter (fun v => vecDist x v ≤ d),
            K ^ d * Λ x * ((2 : ℝ) ^ d * (Δ.choose d : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hΛV_pos.le)
      _ = W⁻¹ * (((V.filter fun v => vecDist x v ≤ d).card : ℝ) *
            (K ^ d * Λ x * ((2 : ℝ) ^ d * (Δ.choose d : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ (d + 1) * K ^ (3 * d + 1) * ((n + d).choose d : ℝ) ^ 2) *
            (((2 : ℝ) ^ d * ((n + d).choose d : ℝ)) *
              (K ^ d * Λ x * ((2 : ℝ) ^ d * (Δ.choose d : ℝ)))) := by
          refine mul_le_mul hWinv
            (mul_le_mul_of_nonneg_right hcard_ball (mul_nonneg (mul_nonneg (by positivity) (hΛ_nn x hxθ))
              (by positivity)))
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (hΛ_nn x hxθ)) (by positivity)))
            (by positivity)
      _ = ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ d * (2 : ℝ) ^ d) * (K ^ (3 * d + 1) * K ^ d) *
            ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) * Λ x := by ring
      _ = (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
            ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) * Λ x := by
          rw [← pow_add, ← pow_add, ← pow_add,
            show d + 1 + d + d = 3 * d + 1 by omega, show 3 * d + 1 + d = 4 * d + 1 by omega]

/-- **Lemma 5.9 of Sherstov–Wu (Locally Smooth Weight-Tail Zeroing on a Box):**
Given `X = boxSet r`, `3 * d < θ`, `K ≥ 1`, and `Φ : (Fin n → ℕ) → ℝ` supported on `X`, `K`-smooth
on `X|_{≤ θ}` with `0 < ∑_{x ∈ X|_{≤ θ}} |Φ x|`, and diameter bound `Δ` between `X|_{> θ} ∩ supp Φ`
and `X|_{≤ θ}`, there exists `Φ̃` supported on `X|_{≤ θ}` such that
`HasOrthGeOn X (d + 1) (Φ - Φ̃)` and on `X|_{≤ θ}`,
`|Φ x - Φ̃ x| ≤ 2^{3d+1} K^{4d+1} ((n+d).choose d)^3 (Δ.choose d) (‖Φ|_{> θ}‖₁ / ‖Φ|_{≤ θ}‖₁) |Φ x|`. -/
theorem lemma59_zero_tail {n θ d Δ : ℕ} {K : ℝ} (r : Fin n → ℕ) (hK : 1 ≤ K)
    (hdθ : 3 * d < θ) (Φ : (Fin n → ℕ) → ℝ)
    (hΦ_supp : ∀ x, Φ x ≠ 0 → x ∈ boxSet r)
    (hΦ_sm : IsLocallySmooth K ((boxSet r).filter fun v => vecWeight v ≤ θ) Φ)
    (hΦ_pos : 0 < ∑ x ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), |Φ x|)
    (hΔ : ∀ u ∈ (boxSet r).filter (fun v => θ < vecWeight v), Φ u ≠ 0 →
      ∀ v ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), vecDist u v ≤ Δ) :
    ∃ Φt : (Fin n → ℕ) → ℝ,
      (∀ x, Φt x ≠ 0 → x ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ)) ∧
      HasOrthGeOn (boxSet r) (d + 1) (fun x => Φ x - Φt x) ∧
      ∀ x ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ),
        |Φ x - Φt x| ≤ (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
          ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) *
          ((∑ u ∈ (boxSet r).filter (fun v => θ < vecWeight v), |Φ u|) /
            (∑ v ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), |Φ v|)) * |Φ x| := by
  classical
  let Xθ := (boxSet r).filter fun v => vecWeight v ≤ θ
  let Xhi := (boxSet r).filter fun v => θ < vecWeight v
  by_cases hr_lt : vecWeight r < θ
  · -- `Xhi = ∅`, so `Φt = Φ` works trivially!
    have hhi_empty : ∀ x ∈ boxSet r, vecWeight x ≤ θ := fun x hx => by
      have hle : vecWeight x ≤ vecWeight r := Finset.sum_le_sum fun i _ => (mem_boxSet _ _).mp hx i
      omega
    refine ⟨Φ, fun x hx => Finset.mem_filter.mpr ⟨hΦ_supp x hx, hhi_empty x (hΦ_supp x hx)⟩,
      ⟨fun x hx => False.elim (hx (sub_self _)), fun P _ => by
        dsimp only [innerPolyOn]; exact Finset.sum_eq_zero fun _ _ => by simp⟩,
      fun x _ => ?_⟩
    rw [sub_self, abs_zero]
    have hnum_nn : 0 ≤ ∑ u ∈ Xhi, |Φ u| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hden_nn : 0 ≤ ∑ v ∈ Xθ, |Φ v| := hΦ_pos.le
    positivity
  · have hdr : 3 * d < vecWeight r := by omega
    let M : ℝ := ∑ v ∈ Xθ, |Φ v|
    let Λ (x : Fin n → ℕ) : ℝ := |Φ x| / M
    have hΛ_nn : ∀ x ∈ Xθ, 0 ≤ Λ x := fun x _ => div_nonneg (abs_nonneg _) hΦ_pos.le
    have hΛ_sum : (∑ x ∈ Xθ, Λ x) = 1 := by
      dsimp only [Λ]; rw [← Finset.sum_div]; exact div_self hΦ_pos.ne'
    have hΛ_sm : IsLocallySmooth K Xθ Λ := fun x hx x' hx' => by
      dsimp only [Λ]
      rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hΦ_pos.le),
        abs_of_nonneg (div_nonneg (abs_nonneg _) hΦ_pos.le), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hΦ_sm x hx x' hx') hΦ_pos.le
    let U : Finset (Fin n → ℕ) := Xhi.filter fun u => Φ u ≠ 0
    have hZ_ex : ∀ u ∈ U, ∃ Z : (Fin n → ℕ) → ℝ,
        (∀ x, Z x ≠ 0 → x ∈ Xθ ∨ x = u) ∧ Z u = 1 ∧ HasOrthGeOn (boxSet r) (d + 1) Z ∧
        ∀ x ∈ Xθ, x ≠ u → |Z x| ≤ (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
          ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) * Λ x := fun u hu => by
      obtain ⟨hu_hi, hu_ne⟩ := Finset.mem_filter.mp hu
      obtain ⟨Z, h1, h2, h3, _, h5⟩ := lemma58_smooth_spike r hK hdθ hdr Λ hΛ_nn hΛ_sum hΛ_sm
        u (Finset.mem_filter.mp hu_hi).1 (hΔ u hu_hi hu_ne)
      exact ⟨Z, h1, h2, h3, h5⟩
    let Z (u : Fin n → ℕ) (x : Fin n → ℕ) : ℝ :=
      if hu : u ∈ U then Classical.choose (hZ_ex u hu) x else 0
    have hZ_supp : ∀ u ∈ U, ∀ x, Z u x ≠ 0 → x ∈ Xθ ∨ x = u := fun u hu x hx => by
      dsimp only [Z] at hx; simp only [hu, ↓reduceDIte] at hx
      exact (Classical.choose_spec (hZ_ex u hu)).1 x hx
    have hZ_u : ∀ u ∈ U, Z u u = 1 := fun u hu => by
      dsimp only [Z]; simp only [hu, ↓reduceDIte]; exact (Classical.choose_spec (hZ_ex u hu)).2.1
    have hZ_orth : ∀ u ∈ U, HasOrthGeOn (boxSet r) (d + 1) (Z u) := fun u hu => by
      have heq : Z u = Classical.choose (hZ_ex u hu) := funext fun x => by simp [Z, hu]
      rw [heq]; exact (Classical.choose_spec (hZ_ex u hu)).2.2.1
    have hZ_pt : ∀ u ∈ U, ∀ x ∈ Xθ, x ≠ u →
        |Z u x| ≤ (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
          ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) * Λ x := fun u hu x hx hxu => by
      dsimp only [Z]; simp only [hu, ↓reduceDIte]
      exact (Classical.choose_spec (hZ_ex u hu)).2.2.2 x hx hxu
    let Φt (x : Fin n → ℕ) : ℝ := Φ x - ∑ u ∈ U, Φ u * Z u x
    refine ⟨Φt, fun x hx => ?_, ?_, fun x hx => ?_⟩
    · by_contra hnot
      have hΦt0 : Φt x = 0 := by
        by_cases hxB : x ∈ boxSet r
        · have hx_hi : x ∈ Xhi := by
            have hgt : θ < vecWeight x := by
              by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hxB, Nat.le_of_not_lt hle⟩)
            exact Finset.mem_filter.mpr ⟨hxB, hgt⟩
          by_cases hΦx : Φ x = 0
          · have hsum0 : (∑ u ∈ U, Φ u * Z u x) = 0 := Finset.sum_eq_zero fun u hu => by
              have hux : x ≠ u := fun h => by subst h; exact (Finset.mem_filter.mp hu).2 hΦx
              have hZ0 : Z u x = 0 := by
                by_contra hne
                rcases hZ_supp u hu x hne with h1 | h2
                · exact hnot h1
                · exact hux h2
              rw [hZ0, mul_zero]
            dsimp only [Φt]; rw [hΦx, hsum0, sub_zero]
          · have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hx_hi, hΦx⟩
            have hsum_x : (∑ u ∈ U, Φ u * Z u x) = Φ x := by
              rw [← Finset.add_sum_erase _ _ hxU, hZ_u x hxU, mul_one]
              have hrest : (∑ u ∈ U.erase x, Φ u * Z u x) = 0 := Finset.sum_eq_zero fun u hu => by
                have hne : u ≠ x := (Finset.mem_erase.mp hu).1
                have huU : u ∈ U := (Finset.mem_erase.mp hu).2
                have hZ0 : Z u x = 0 := by
                  by_contra hnz
                  rcases hZ_supp u huU x hnz with h1 | h2
                  · exact hnot h1
                  · exact hne h2.symm
                rw [hZ0, mul_zero]
              rw [hrest, add_zero]
            dsimp only [Φt]; rw [hsum_x, sub_self]
        · have hΦx0 : Φ x = 0 := by by_contra hne; exact hxB (hΦ_supp x hne)
          have hsum0 : (∑ u ∈ U, Φ u * Z u x) = 0 := Finset.sum_eq_zero fun u hu => by
            have hZ0 : Z u x = 0 := by by_contra hne; exact hxB ((hZ_orth u hu).1 x hne)
            rw [hZ0, mul_zero]
          dsimp only [Φt]; rw [hΦx0, hsum0, sub_zero]
      exact hx hΦt0
    · have hdiff : (fun x => Φ x - Φt x) = fun x => ∑ u ∈ U, Φ u * Z u x := funext fun x => by
        dsimp only [Φt]; ring
      rw [hdiff]
      refine ⟨fun x hx => ?_, fun P hP => ?_⟩
      · by_contra hnx
        have h0 : (∑ u ∈ U, Φ u * Z u x) = 0 := Finset.sum_eq_zero fun u hu => by
          have hZ0 : Z u x = 0 := by by_contra hne; exact hnx ((hZ_orth u hu).1 x hne)
          rw [hZ0, mul_zero]
        exact hx h0
      · dsimp only [innerPolyOn]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hfac : (∑ x ∈ boxSet r, Φ u * Z u x * MvPolynomial.eval (fun i => (x i : ℝ)) P) =
            Φ u * innerPolyOn (boxSet r) (Z u) P := by
          dsimp only [innerPolyOn]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hfac, (hZ_orth u hu).2 P hP, mul_zero]
    · have hdiff_x : Φ x - Φt x = ∑ u ∈ U, Φ u * Z u x := by dsimp only [Φt]; ring
      rw [hdiff_x]
      have hterm : ∀ u ∈ U, |Φ u * Z u x| ≤ |Φ u| * ((2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
          ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) * Λ x) := fun u hu => by
        have hxu : x ≠ u := fun h => by
          subst h
          have h1 : vecWeight x ≤ θ := (Finset.mem_filter.mp hx).2
          have h2 : θ < vecWeight x := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          omega
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hZ_pt u hu x hx hxu) (abs_nonneg _)
      have hU_sum : (∑ u ∈ U, |Φ u|) = ∑ u ∈ Xhi, |Φ u| := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnu => ?_
        have h0 : Φ u = 0 := by by_contra hne; exact hnu (Finset.mem_filter.mpr ⟨hu, hne⟩)
        rw [h0, abs_zero]
      calc |∑ u ∈ U, Φ u * Z u x|
          ≤ ∑ u ∈ U, |Φ u * Z u x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ U, |Φ u| * ((2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
              ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) * Λ x) := Finset.sum_le_sum hterm
        _ = (∑ u ∈ U, |Φ u|) * ((2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
              ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) * Λ x) := (Finset.sum_mul _ _ _).symm
        _ = (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) * ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) *
              ((∑ u ∈ Xhi, |Φ u|) / M) * |Φ x| := by rw [hU_sum]; dsimp only [Λ]; ring

/-- Shifted box `∏_i {a_i, ..., a_i + r_i}` in `Fin n → ℕ`. -/
def shiftedBox {n : ℕ} (a r : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i : Fin n => Finset.Icc (a i) (a i + r i)

/-- **Corollary 5.10 of Sherstov–Wu (Locally Smooth Weight-Tail Zeroing on a Shifted Box):**
For `X = shiftedBox a r`, `vecWeight a ≤ θ`, `3 * d < θ - vecWeight a`, `K ≥ 1`, and `Φ`
supported on `X`, `K`-smooth on `X|_{≤ θ}` with `0 < ∑_{x ∈ X|_{≤ θ}} |Φ x|`, and diameter bound
`Δ`, there exists `Φ̃` supported on `X|_{≤ θ}` with `HasOrthGeOn X (d + 1) (Φ - Φ̃)` and the same
pointwise bound on `X|_{≤ θ}`. -/
theorem cor510_zero_tail_shifted {n θ d Δ : ℕ} {K : ℝ} (a r : Fin n → ℕ) (hK : 1 ≤ K)
    (haθ : vecWeight a ≤ θ) (hdθ : 3 * d < θ - vecWeight a) (Φ : (Fin n → ℕ) → ℝ)
    (hΦ_supp : ∀ x, Φ x ≠ 0 → x ∈ shiftedBox a r)
    (hΦ_sm : IsLocallySmooth K ((shiftedBox a r).filter fun v => vecWeight v ≤ θ) Φ)
    (hΦ_pos : 0 < ∑ x ∈ (shiftedBox a r).filter (fun v => vecWeight v ≤ θ), |Φ x|)
    (hΔ : ∀ u ∈ (shiftedBox a r).filter (fun v => θ < vecWeight v), Φ u ≠ 0 →
      ∀ v ∈ (shiftedBox a r).filter (fun v => vecWeight v ≤ θ), vecDist u v ≤ Δ) :
    ∃ Φt : (Fin n → ℕ) → ℝ,
      (∀ x, Φt x ≠ 0 → x ∈ (shiftedBox a r).filter (fun v => vecWeight v ≤ θ)) ∧
      HasOrthGeOn (shiftedBox a r) (d + 1) (fun x => Φ x - Φt x) ∧
      ∀ x ∈ (shiftedBox a r).filter (fun v => vecWeight v ≤ θ),
        |Φ x - Φt x| ≤ (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
          ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) *
          ((∑ u ∈ (shiftedBox a r).filter (fun v => θ < vecWeight v), |Φ u|) /
            (∑ v ∈ (shiftedBox a r).filter (fun v => vecWeight v ≤ θ), |Φ v|)) * |Φ x| := by
  classical
  let θ' := θ - vecWeight a
  let shift (y : Fin n → ℕ) : Fin n → ℕ := fun i => y i + a i
  let unshift (x : Fin n → ℕ) : Fin n → ℕ := fun i => x i - a i
  have hwt_shift : ∀ y : Fin n → ℕ, vecWeight (shift y) = vecWeight y + vecWeight a := fun y => by
    dsimp only [vecWeight, shift]; exact Finset.sum_add_distrib
  have hdist_shift : ∀ y₁ y₂ : Fin n → ℕ, vecDist (shift y₁) (shift y₂) = vecDist y₁ y₂ := fun y₁ y₂ => by
    dsimp only [vecDist, shift]; exact Finset.sum_congr rfl fun i _ => by dsimp only [natDist]; omega
  have hsh_mem : ∀ y, y ∈ boxSet r ↔ shift y ∈ shiftedBox a r := fun y => by
    simp only [mem_boxSet, shiftedBox, Fintype.mem_piFinset, Finset.mem_Icc, shift]
    exact ⟨fun h i => ⟨by omega, by have := h i; omega⟩, fun h i => by have := (h i).2; omega⟩
  let Φ' (y : Fin n → ℕ) : ℝ := if y ∈ boxSet r then Φ (shift y) else 0
  have hsum_le_eq : (∑ y ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ'), |Φ' y|) =
      ∑ x ∈ (shiftedBox a r).filter (fun v => vecWeight v ≤ θ), |Φ x| := by
    refine Finset.sum_bij (fun y _ => shift y) (fun y hy => ?_)
      (fun y₁ _ y₂ _ h => funext fun i => by have := congrFun h i; dsimp only [shift] at this; omega)
      (fun x hx => ?_) (fun y hy => by dsimp only [Φ']; simp [(Finset.mem_filter.mp hy).1])
    · obtain ⟨hyB, hyw⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨(hsh_mem y).mp hyB, by rw [hwt_shift]; omega⟩
    · obtain ⟨hxB, hxw⟩ := Finset.mem_filter.mp hx
      have hge : ∀ i, a i ≤ x i := fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxB i)).1
      have hle : ∀ i, x i ≤ a i + r i := fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxB i)).2
      have hsh_un : shift (unshift x) = x := funext fun i => Nat.sub_add_cancel (hge i)
      refine ⟨unshift x, Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun i => by
        have := hge i; have := hle i; dsimp only [unshift]; omega, ?_⟩, hsh_un⟩
      have := hwt_shift (unshift x); rw [hsh_un] at this; omega
  have hsum_gt_eq : (∑ y ∈ (boxSet r).filter (fun v => θ' < vecWeight v), |Φ' y|) =
      ∑ x ∈ (shiftedBox a r).filter (fun v => θ < vecWeight v), |Φ x| := by
    refine Finset.sum_bij (fun y _ => shift y) (fun y hy => ?_)
      (fun y₁ _ y₂ _ h => funext fun i => by have := congrFun h i; dsimp only [shift] at this; omega)
      (fun x hx => ?_) (fun y hy => by dsimp only [Φ']; simp [(Finset.mem_filter.mp hy).1])
    · obtain ⟨hyB, hyw⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨(hsh_mem y).mp hyB, by rw [hwt_shift]; omega⟩
    · obtain ⟨hxB, hxw⟩ := Finset.mem_filter.mp hx
      have hge : ∀ i, a i ≤ x i := fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxB i)).1
      have hle : ∀ i, x i ≤ a i + r i := fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxB i)).2
      have hsh_un : shift (unshift x) = x := funext fun i => Nat.sub_add_cancel (hge i)
      refine ⟨unshift x, Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun i => by
        have := hge i; have := hle i; dsimp only [unshift]; omega, ?_⟩, hsh_un⟩
      have := hwt_shift (unshift x); rw [hsh_un] at this; omega
  obtain ⟨Φt', hΦt'_supp, hΦt'_orth, hΦt'_pt⟩ := lemma59_zero_tail (θ := θ') (d := d) (Δ := Δ) r hK hdθ Φ'
    (fun y hy => by by_contra h; exact hy (by dsimp only [Φ']; simp [h]))
    (fun y₁ hy₁ y₂ hy₂ => by
      obtain ⟨hy1B, hy1w⟩ := Finset.mem_filter.mp hy₁
      obtain ⟨hy2B, hy2w⟩ := Finset.mem_filter.mp hy₂
      simp only [Φ', hy1B, hy2B, ↓reduceIte]
      rw [← hdist_shift y₁ y₂]
      exact hΦ_sm (shift y₁) (Finset.mem_filter.mpr ⟨(hsh_mem _).mp hy1B, by rw [hwt_shift]; omega⟩)
        (shift y₂) (Finset.mem_filter.mpr ⟨(hsh_mem _).mp hy2B, by rw [hwt_shift]; omega⟩))
    (by rw [hsum_le_eq]; exact hΦ_pos)
    (fun u hu hu_ne v hv => by
      obtain ⟨huB, huw⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvB, hvw⟩ := Finset.mem_filter.mp hv
      have hu_ne' : Φ (shift u) ≠ 0 := by dsimp only [Φ'] at hu_ne; simpa [huB] using hu_ne
      rw [← hdist_shift u v]
      exact hΔ (shift u) (Finset.mem_filter.mpr ⟨(hsh_mem _).mp huB, by rw [hwt_shift]; omega⟩) hu_ne'
        (shift v) (Finset.mem_filter.mpr ⟨(hsh_mem _).mp hvB, by rw [hwt_shift]; omega⟩))
  let Φt (x : Fin n → ℕ) : ℝ := if x ∈ shiftedBox a r then Φt' (unshift x) else 0
  refine ⟨Φt, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · have hxB : x ∈ shiftedBox a r := by by_contra h; exact hx (by simp [Φt, h])
    have hne : Φt' (unshift x) ≠ 0 := by simpa [Φt, hxB] using hx
    have hmem := hΦt'_supp (unshift x) hne
    have hge : ∀ i, a i ≤ x i := fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxB i)).1
    have hsh_un : shift (unshift x) = x := funext fun i => Nat.sub_add_cancel (hge i)
    have hwt := hwt_shift (unshift x); rw [hsh_un] at hwt
    exact Finset.mem_filter.mpr ⟨hxB, by have := (Finset.mem_filter.mp hmem).2; omega⟩
  · refine ⟨fun x hx => by
      by_contra hnx
      have h1 : Φ x = 0 := by by_contra h; exact hnx (hΦ_supp x h)
      have h2 : Φt x = 0 := by dsimp only [Φt]; simp [hnx]
      have h0 : Φ x - Φt x = 0 := by rw [h1, h2, sub_self]
      exact hx h0, fun P hP => ?_⟩
    dsimp only [innerPolyOn]
    let subMap : Fin n → MvPolynomial (Fin n) ℝ := fun i => MvPolynomial.X i + MvPolynomial.C (a i : ℝ)
    let Q : MvPolynomial (Fin n) ℝ := MvPolynomial.aeval subMap P
    have hQ_eval : ∀ y : Fin n → ℕ,
        MvPolynomial.eval (fun i => (y i : ℝ)) Q = MvPolynomial.eval (fun i => (shift y i : ℝ)) P := fun y => by
      dsimp only [Q]; clear hP
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p i hp =>
          rw [map_mul, map_mul, map_mul, hp, MvPolynomial.eval_X, MvPolynomial.aeval_X]
          simp [subMap, shift, Nat.cast_add]
    have hQ_deg : Q.totalDegree < d + 1 := by
      have hsub_deg : ∀ i : Fin n, (subMap i).totalDegree ≤ 1 := fun i =>
        (MvPolynomial.totalDegree_add _ _).trans
          (max_le (MvPolynomial.totalDegree_X (R := ℝ) _).le (by rw [MvPolynomial.totalDegree_C]; omega))
      have hle : Q.totalDegree ≤ P.totalDegree := by
        dsimp only [Q]; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
        have hgen : ∀ s : Finset (Fin n →₀ ℕ), (∀ m' ∈ s, m'.sum (fun _ k => k) ≤ P.totalDegree) →
            (∑ m' ∈ s, (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) (P.coeff m') *
              ∏ i : Fin n, (subMap i) ^ m' i).totalDegree ≤ P.totalDegree := fun s hs => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert m' s hm' ih =>
              rw [Finset.sum_insert hm']
              refine (MvPolynomial.totalDegree_add _ _).trans
                (max_le ?_ (ih fun m'' hm'' => hs m'' (Finset.mem_insert_of_mem hm'')))
              refine (MvPolynomial.totalDegree_mul _ _).trans ?_
              rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.totalDegree_C, zero_add]
              refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
              have hsum : (∑ i : Fin n, ((subMap i) ^ m' i).totalDegree) ≤ ∑ i : Fin n, m' i :=
                Finset.sum_le_sum fun i _ =>
                  (MvPolynomial.totalDegree_pow _ _).trans
                    ((Nat.mul_le_mul_left _ (hsub_deg i)).trans (by simp))
              exact hsum.trans ((Finsupp.sum_fintype m' (fun _ k => k) (fun _ => rfl)).symm.trans_le
                (hs m' (Finset.mem_insert_self m' s)))
        exact hgen P.support fun m' hm' => MvPolynomial.le_totalDegree hm'
      omega
    have hsum_bij : (∑ x ∈ shiftedBox a r, (Φ x - Φt x) * MvPolynomial.eval (fun i => (x i : ℝ)) P) =
        ∑ y ∈ boxSet r, (Φ' y - Φt' y) * MvPolynomial.eval (fun i => (y i : ℝ)) Q := by
      symm
      refine Finset.sum_bij (fun y _ => shift y) (fun y hy => (hsh_mem y).mp hy)
        (fun y₁ _ y₂ _ h => funext fun i => by have := congrFun h i; dsimp only [shift] at this; omega)
        (fun x hx => by
          have hge : ∀ i, a i ≤ x i := fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).1
          have hle : ∀ i, x i ≤ a i + r i := fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).2
          exact ⟨unshift x, (mem_boxSet _ _).mpr fun i => by
            have := hge i; have := hle i; dsimp only [unshift]; omega,
            funext fun i => Nat.sub_add_cancel (hge i)⟩)
        (fun y hy => by
          have hsh := (hsh_mem y).mp hy
          have hun : unshift (shift y) = y := funext fun i => by dsimp only [unshift, shift]; omega
          simp only [Φ', Φt, hy, hsh, hun, ↓reduceIte, hQ_eval y])
    rw [hsum_bij]; exact hΦt'_orth.2 Q hQ_deg
  · obtain ⟨hxB, hxw⟩ := Finset.mem_filter.mp hx
    have hge : ∀ i, a i ≤ x i := fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxB i)).1
    have hle : ∀ i, x i ≤ a i + r i := fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxB i)).2
    have hsh_un : shift (unshift x) = x := funext fun i => Nat.sub_add_cancel (hge i)
    have hunB : unshift x ∈ boxSet r := (mem_boxSet _ _).mpr fun i => by
      have := hge i; have := hle i; dsimp only [unshift]; omega
    have hwt := hwt_shift (unshift x); rw [hsh_un] at hwt
    have hpt := hΦt'_pt (unshift x) (Finset.mem_filter.mpr ⟨hunB, by omega⟩)
    simp only [Φ', hunB, ↓reduceIte, hsh_un, hsum_gt_eq, hsum_le_eq] at hpt
    simpa only [Φt, hxB, ↓reduceIte] using hpt

/-- **Corollary 5.11 of Sherstov–Wu (Locally Smooth Weight-Tail Zeroing for Convex Combinations):**
Given a finite convex combination `Λ = ∑_{j ∈ J} w_j · Λ_j` of distributions `Λ_j ∈ S(n, K, Δ_a)`
all supported in `boxSet R_max` with tail mass `Λ_j(weight > θ) ≤ δ < 1`, where `Δ_a ≤ θ` and
`3 * d < θ - Δ_a`, there exists `Λ̃` supported on `(boxSet R_max)|_{≤ θ}` with
`HasOrthGeOn (boxSet R_max) (d + 1) (Λ - Λ̃)` and, on `(boxSet R_max)|_{≤ θ}`,
`|Λ x - Λ̃ x| ≤ 2^{3d+1} K^{4d+1} ((n+d).choose d)^3 (Δ.choose d) (δ / (1 - δ)) · Λ x`
(for `Δ = vecWeight R_max`). -/
theorem cor511_zero_tail_conv {n θ d Δ_a : ℕ} {K δ : ℝ} {ι : Type*} (R_max : Fin n → ℕ)
    (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hΔθ : Δ_a ≤ θ) (hdθ : 3 * d < θ - Δ_a)
    (J : Finset ι) (w : ι → ℝ) (hw_nn : ∀ j ∈ J, 0 ≤ w j)
    (comp : ι → (Fin n → ℕ) → ℝ)
    (hcomp_smooth : ∀ j ∈ J, InSmoothDistDelta n K Δ_a (comp j))
    (hcomp_box : ∀ j ∈ J, ∀ x, comp j x ≠ 0 → x ∈ boxSet R_max)
    (hcomp_tail : ∀ j ∈ J,
      (∑ x ∈ (boxSet R_max).filter (fun v => θ < vecWeight v), comp j x) ≤ δ) :
    let Λ : (Fin n → ℕ) → ℝ := fun x => ∑ j ∈ J, w j * comp j x
    ∃ Λt : (Fin n → ℕ) → ℝ,
      (∀ x, Λt x ≠ 0 → x ∈ (boxSet R_max).filter (fun v => vecWeight v ≤ θ)) ∧
      (∀ x, Λt x ≠ 0 → Λ x ≠ 0) ∧
      HasOrthGeOn (boxSet R_max) (d + 1) (fun x => Λ x - Λt x) ∧
      ∀ x ∈ (boxSet R_max).filter (fun v => vecWeight v ≤ θ),
        |Λ x - Λt x| ≤ (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
          ((n + d).choose d : ℝ) ^ 3 * ((vecWeight R_max).choose d : ℝ) *
          (δ / (1 - δ)) * Λ x := by
  classical
  intro Λ
  let Δ := vecWeight R_max
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hex_j : ∀ j ∈ J, ∃ Φt : (Fin n → ℕ) → ℝ,
      (∀ x, Φt x ≠ 0 → x ∈ (boxSet R_max).filter (fun v => vecWeight v ≤ θ)) ∧
      (∀ x, Φt x ≠ 0 → comp j x ≠ 0) ∧
      HasOrthGeOn (boxSet R_max) (d + 1) (fun x => comp j x - Φt x) ∧
      ∀ x ∈ (boxSet R_max).filter (fun v => vecWeight v ≤ θ),
        |comp j x - Φt x| ≤ (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
          ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) * (δ / (1 - δ)) * comp j x := fun j hj => by
    obtain ⟨a, r, ha_le, hsupp_ar, hnn, hsum1, hsm⟩ := hcomp_smooth j hj
    have hbox_eq_s : ∀ x, comp j x ≠ 0 → x ∈ shiftedBox a r := fun x hx =>
      Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hsupp_ar x hx i)
    -- Because `comp j` sums to `1` and is `K`-smooth on `shiftedBox a r`, it is nonzero there:
    have hex_nz : ∃ x₀ ∈ shiftedBox a r, comp j x₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (∑ x ∈ shiftedBox a r, comp j x) = 0 := Finset.sum_eq_zero hall
      change (∑ x ∈ shiftedBox a r, comp j x) = 1 at hsum1; linarith
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hex_nz
    have hall_nz : ∀ x ∈ shiftedBox a r, comp j x ≠ 0 :=
      isLocallySmooth_ne_zero_of_exists hsm hx₀ hx₀_ne
    have hsh_sub_R : shiftedBox a r ⊆ boxSet R_max := fun x hx => hcomp_box j hj x (hall_nz x hx)
    have hgt_eq : (∑ x ∈ (shiftedBox a r).filter (fun v => θ < vecWeight v), |comp j x|) =
        ∑ x ∈ (boxSet R_max).filter (fun v => θ < vecWeight v), comp j x := by
      rw [Finset.sum_congr rfl fun x _ => abs_of_nonneg (hnn x)]
      refine Finset.sum_subset (Finset.filter_subset_filter _ hsh_sub_R) fun x hx hnx => ?_
      by_contra hne
      exact hnx (Finset.mem_filter.mpr ⟨hbox_eq_s x hne, (Finset.mem_filter.mp hx).2⟩)
    have hle_eq : (∑ x ∈ (shiftedBox a r).filter (fun v => vecWeight v ≤ θ), |comp j x|) =
        1 - ∑ x ∈ (boxSet R_max).filter (fun v => θ < vecWeight v), comp j x := by
      rw [Finset.sum_congr rfl fun x _ => abs_of_nonneg (hnn x)]
      have hpart : (∑ x ∈ (shiftedBox a r).filter (fun v => vecWeight v ≤ θ), comp j x) +
          (∑ x ∈ (shiftedBox a r).filter (fun v => θ < vecWeight v), comp j x) = 1 := by
        have hnot : (shiftedBox a r).filter (fun v => ¬ vecWeight v ≤ θ) =
            (shiftedBox a r).filter (fun v => θ < vecWeight v) := by
          ext v; simp only [Finset.mem_filter, not_le]
        rw [← hnot, Finset.sum_filter_add_sum_filter_not]; exact hsum1
      have hgt' : (∑ x ∈ (shiftedBox a r).filter (fun v => θ < vecWeight v), comp j x) =
          ∑ x ∈ (boxSet R_max).filter (fun v => θ < vecWeight v), comp j x := by
        rw [← hgt_eq]; exact Finset.sum_congr rfl fun x _ => (abs_of_nonneg (hnn x)).symm
      linarith
    have htail_j := hcomp_tail j hj
    have hpos_j : 0 < ∑ x ∈ (shiftedBox a r).filter (fun v => vecWeight v ≤ θ), |comp j x| := by
      rw [hle_eq]; linarith
    have hratio : (∑ u ∈ (shiftedBox a r).filter (fun v => θ < vecWeight v), |comp j u|) /
        (∑ v ∈ (shiftedBox a r).filter (fun v => vecWeight v ≤ θ), |comp j v|) ≤ δ / (1 - δ) := by
      rw [hgt_eq, hle_eq]
      have ht_nn : 0 ≤ ∑ x ∈ (boxSet R_max).filter (fun v => θ < vecWeight v), comp j x :=
        Finset.sum_nonneg fun x _ => hnn x
      exact div_le_div₀ hδ0 htail_j h1mδ_pos (by linarith)
    have hΔ_j : ∀ u ∈ (shiftedBox a r).filter (fun v => θ < vecWeight v), comp j u ≠ 0 →
        ∀ v ∈ (shiftedBox a r).filter (fun v => vecWeight v ≤ θ), vecDist u v ≤ Δ := fun u hu _ v hv => by
      have huR : u ∈ boxSet R_max := hsh_sub_R (Finset.mem_filter.mp hu).1
      have hvR : v ∈ boxSet R_max := hsh_sub_R (Finset.mem_filter.mp hv).1
      dsimp only [vecDist, Δ, vecWeight]
      refine Finset.sum_le_sum fun i _ => ?_
      have := (mem_boxSet _ _).mp huR i; have := (mem_boxSet _ _).mp hvR i
      dsimp only [natDist]; omega
    obtain ⟨Φt, hΦt_supp, hΦt_orth, hΦt_pt⟩ := cor510_zero_tail_shifted a r hK (le_trans ha_le hΔθ)
      (by omega : 3 * d < θ - vecWeight a) (comp j) hbox_eq_s
      (isLocallySmooth_subset (Finset.filter_subset _ _) hsm) hpos_j hΔ_j
    refine ⟨Φt, fun x hx => Finset.mem_filter.mpr ⟨hsh_sub_R (Finset.mem_filter.mp (hΦt_supp x hx)).1,
        (Finset.mem_filter.mp (hΦt_supp x hx)).2⟩,
      fun x hx => hall_nz x (Finset.mem_filter.mp (hΦt_supp x hx)).1,
      ⟨fun x hx => hsh_sub_R (hΦt_orth.1 x hx), fun P hP => by
        dsimp only [innerPolyOn]
        rw [← Finset.sum_subset hsh_sub_R (fun x _ hnx => by
          have hz : comp j x - Φt x = 0 := by by_contra hne; exact hnx (hΦt_orth.1 x hne)
          rw [hz, zero_mul])]
        exact hΦt_orth.2 P hP⟩,
      fun x hx => ?_⟩
    by_cases hxS : x ∈ shiftedBox a r
    · have hpt := hΦt_pt x (Finset.mem_filter.mpr ⟨hxS, (Finset.mem_filter.mp hx).2⟩)
      rw [abs_of_nonneg (hnn x)] at hpt
      refine hpt.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) (hnn x)
    · have hc0 : comp j x = 0 := by by_contra hne; exact hxS (hbox_eq_s x hne)
      have hφ0 : Φt x = 0 := by by_contra hne; exact hxS (Finset.mem_filter.mp (hΦt_supp x hne)).1
      rw [hc0, hφ0, sub_self, abs_zero, mul_zero]
  let Λj (j : ι) (x : Fin n → ℕ) : ℝ := if hj : j ∈ J then Classical.choose (hex_j j hj) x else 0
  let Λt (x : Fin n → ℕ) : ℝ := ∑ j ∈ J, w j * Λj j x
  refine ⟨Λt, fun x hx => ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · by_contra hnot
    have h0 : Λt x = 0 := Finset.sum_eq_zero fun j hj => by
      have h1 : Λj j x = 0 := by
        by_contra hne
        dsimp only [Λj] at hne; simp only [hj, ↓reduceDIte] at hne
        exact hnot ((Classical.choose_spec (hex_j j hj)).1 x hne)
      rw [h1, mul_zero]
    exact hx h0
  · by_contra hΛ0
    have h0 : Λt x = 0 := Finset.sum_eq_zero fun j hj => by
      by_cases hw0 : w j = 0
      · rw [hw0, zero_mul]
      · have hcomp_nn : ∀ k ∈ J, 0 ≤ w k * comp k x := fun k hk =>
          mul_nonneg (hw_nn k hk) (by obtain ⟨_, _, _, _, hnn, _, _⟩ := hcomp_smooth k hk; exact hnn x)
        have hterm0 : w j * comp j x = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hcomp_nn).mp hΛ0 j hj
        have hcj0 : comp j x = 0 := (mul_eq_zero.mp hterm0).resolve_left hw0
        have h1 : Λj j x = 0 := by
          by_contra hne
          dsimp only [Λj] at hne; simp only [hj, ↓reduceDIte] at hne
          exact (Classical.choose_spec (hex_j j hj)).2.1 x hne hcj0
        rw [h1, mul_zero]
    exact hx h0
  · refine ⟨fun x hx => ?_, fun P hP => ?_⟩
    · by_contra hnx
      have h0 : Λ x - Λt x = 0 := by
        dsimp only [Λ, Λt]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hdiff0 : comp j x - Λj j x = 0 := by
          by_contra hne
          have hne' : comp j x - Classical.choose (hex_j j hj) x ≠ 0 := by
            simpa only [Λj, hj, ↓reduceDIte] using hne
          exact hnx ((Classical.choose_spec (hex_j j hj)).2.2.1.1 x hne')
        have : w j * comp j x - w j * Λj j x = w j * (comp j x - Λj j x) := by ring
        rw [this, hdiff0, mul_zero]
      exact hx h0
    · dsimp only [innerPolyOn, Λ, Λt]
      have hrew' : (∑ x ∈ boxSet R_max,
          ((∑ j ∈ J, w j * comp j x) - (∑ j ∈ J, w j * Λj j x)) * MvPolynomial.eval (fun i => (x i : ℝ)) P) =
          ∑ j ∈ J, w j * ∑ x ∈ boxSet R_max,
            (comp j x - Λj j x) * MvPolynomial.eval (fun i => (x i : ℝ)) P := by
        have h1 : ∀ x ∈ boxSet R_max,
            ((∑ j ∈ J, w j * comp j x) - (∑ j ∈ J, w j * Λj j x)) * MvPolynomial.eval (fun i => (x i : ℝ)) P =
            ∑ j ∈ J, w j * ((comp j x - Λj j x) * MvPolynomial.eval (fun i => (x i : ℝ)) P) := fun x _ => by
          rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hrew']
      refine Finset.sum_eq_zero fun j hj => ?_
      have hcon : (∑ x ∈ boxSet R_max, (comp j x - Λj j x) * MvPolynomial.eval (fun i => (x i : ℝ)) P) =
          innerPolyOn (boxSet R_max) (fun x => comp j x - Classical.choose (hex_j j hj) x) P :=
        Finset.sum_congr rfl fun _ _ => by simp [Λj, hj]
      rw [hcon, (Classical.choose_spec (hex_j j hj)).2.2.1.2 P hP, mul_zero]
  · dsimp only [Λ, Λt]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hfac : w j * comp j x - w j * Λj j x = w j * (comp j x - Λj j x) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (hw_nn j hj)]
    have hpt := (Classical.choose_spec (hex_j j hj)).2.2.2 x hx
    have hpt' : |comp j x - Λj j x| ≤ (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
        ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) * (δ / (1 - δ)) * comp j x := by
      simpa only [Λj, hj, ↓reduceDIte] using hpt
    calc w j * |comp j x - Λj j x|
        ≤ w j * ((2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
            ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) * (δ / (1 - δ)) * comp j x) :=
          mul_le_mul_of_nonneg_left hpt' (hw_nn j hj)
      _ = (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
            ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) * (δ / (1 - δ)) * (w j * comp j x) := by ring

/-- **Lemma 5.12 of Sherstov–Wu (Global Min-Smoothing Relative to Any Distribution `Λ*`):**
Given `X = boxSet r`, `3 * d < θ`, `3 * d < vecWeight r`, `K ≥ 1`, a function `Φ` supported on
`X|_{≤ θ}` that is `K`-smooth on `X|_{≤ θ}`, a diameter upper bound `Δ` for `X|_{≤ θ}`, and any
probability distribution `Λ*` on `X|_{≤ θ}`, there exists `Φ*` supported on `X|_{≤ θ}` such that:
1. `HasOrthGeOn X (d + 1) (Φ - Φ*)`,
2. `∑_{x ∈ X|_{≤ θ}} |Φ* x| ≤ 2 * ∑_{x ∈ X|_{≤ θ}} |Φ x|`,
3. `∀ x ∈ X|_{≤ θ}, 0 ≤ Φ x * Φ* x`,
4. `∀ x ∈ X|_{≤ θ}, (2^{3d+1} K^{4d+1} ((n+d).choose d)^3 (Δ.choose d))⁻¹ * (∑ |Φ|) * Λ* x ≤ |Φ* x|`. -/
theorem lemma512_global_min_smooth {n θ d Δ : ℕ} {K : ℝ} (r : Fin n → ℕ) (hK : 1 ≤ K)
    (hdθ : 3 * d < θ) (hdr : 3 * d < vecWeight r) (Φ : (Fin n → ℕ) → ℝ)
    (hΦ_supp : ∀ x, Φ x ≠ 0 → x ∈ (boxSet r).filter fun v => vecWeight v ≤ θ)
    (hΦ_sm : IsLocallySmooth K ((boxSet r).filter fun v => vecWeight v ≤ θ) Φ)
    (hΔ : ∀ u ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ),
      ∀ v ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), vecDist u v ≤ Δ)
    (hΔ_ge_d : d ≤ Δ)
    (Λstar : (Fin n → ℕ) → ℝ)
    (hΛs_nn : ∀ x ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), 0 ≤ Λstar x)
    (hΛs_sum : (∑ x ∈ (boxSet r).filter (fun v => vecWeight v ≤ θ), Λstar x) = 1) :
    let Xθ := (boxSet r).filter fun v => vecWeight v ≤ θ
    let N : ℝ := (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) *
      ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ)
    ∃ Φs : (Fin n → ℕ) → ℝ,
      (∀ x, Φs x ≠ 0 → x ∈ Xθ) ∧
      HasOrthGeOn (boxSet r) (d + 1) (fun x => Φ x - Φs x) ∧
      (∑ x ∈ Xθ, |Φs x|) ≤ 2 * ∑ x ∈ Xθ, |Φ x| ∧
      (∀ x ∈ Xθ, 0 ≤ Φ x * Φs x) ∧
      (∀ x ∈ Xθ, N⁻¹ * (∑ v ∈ Xθ, |Φ v|) * Λstar x ≤ |Φs x|) := by
  classical
  intro Xθ N
  let M : ℝ := ∑ v ∈ Xθ, |Φ v|
  by_cases hM0 : M = 0
  · refine ⟨Φ, hΦ_supp, ⟨fun x hx => False.elim (hx (sub_self _)), fun _ _ => by
        dsimp only [innerPolyOn]; exact Finset.sum_eq_zero fun _ _ => by simp⟩,
      by dsimp only [M] at hM0; linarith,
      fun x _ => mul_self_nonneg (Φ x), fun x _ => by
        change N⁻¹ * M * Λstar x ≤ |Φ x|; rw [hM0, mul_zero, zero_mul]; exact abs_nonneg _⟩
  · have hM_pos : 0 < M := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Ne.symm hM0)
    have hN_pos : 0 < N := by
      have hc1 : (1 : ℝ) ≤ ((n + d).choose d : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left d n)
      have hc2 : (1 : ℝ) ≤ (Δ.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hΔ_ge_d
      dsimp only [N]; positivity
    have hN_ge2 : (2 : ℝ) ≤ N := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (3 * d + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (3 * d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hK1 : (1 : ℝ) ≤ K ^ (4 * d + 1) := one_le_pow₀ hK
      have hc1 : (1 : ℝ) ≤ ((n + d).choose d : ℝ) ^ 3 :=
        one_le_pow₀ (by exact_mod_cast Nat.choose_pos (Nat.le_add_left d n))
      have hc2 : (1 : ℝ) ≤ (Δ.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hΔ_ge_d
      dsimp only [N]
      calc (2 : ℝ) = 2 * 1 * 1 * 1 := by ring
        _ ≤ (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) * ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) := by gcongr
    let Λ (x : Fin n → ℕ) : ℝ := |Φ x| / M
    have hΛ_nn : ∀ x ∈ Xθ, 0 ≤ Λ x := fun x _ => div_nonneg (abs_nonneg _) hM_pos.le
    have hΛ_sum : (∑ x ∈ Xθ, Λ x) = 1 := by dsimp only [Λ]; rw [← Finset.sum_div]; exact div_self hM_pos.ne'
    have hΛ_sm : IsLocallySmooth K Xθ Λ := fun x hx x' hx' => by
      dsimp only [Λ]
      rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hM_pos.le),
        abs_of_nonneg (div_nonneg (abs_nonneg _) hM_pos.le), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hΦ_sm x hx x' hx') hM_pos.le
    have hZ_ex : ∀ u ∈ Xθ, ∃ Z : (Fin n → ℕ) → ℝ,
        (∀ x, Z x ≠ 0 → x ∈ Xθ) ∧ Z u = 1 ∧ HasOrthGeOn (boxSet r) (d + 1) Z ∧
        (∑ x ∈ Xθ, |Z x|) ≤ N / 2 + 1 ∧
        ∀ x ∈ Xθ, x ≠ u → |Z x| ≤ N * (|Φ x| / M) := fun u hu => by
      obtain ⟨Z, h1, h2, h3, h4, h5⟩ := lemma58_smooth_spike r hK hdθ hdr Λ hΛ_nn hΛ_sum hΛ_sm
        u (Finset.mem_filter.mp hu).1 (hΔ u hu)
      have h1' : ∀ x, Z x ≠ 0 → x ∈ Xθ := fun x hx => by
        rcases h1 x hx with h | rfl; exact h; exact hu
      have h4' : (∑ x ∈ Xθ, |Z x|) ≤ N / 2 + 1 := by
        have hsub : (∑ x ∈ Xθ, |Z x|) ≤ ∑ x ∈ boxSet r, |Z x| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
        have hpow_le : (2 : ℝ) ^ d * (Δ.choose d : ℝ) ≤ N / 2 := by
          have h2a : (2 : ℝ) * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (3 * d + 1) := by
            rw [← pow_succ']
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hK1 : (1 : ℝ) ≤ K ^ (4 * d + 1) := one_le_pow₀ hK
          have hc1 : (1 : ℝ) ≤ ((n + d).choose d : ℝ) ^ 3 :=
            one_le_pow₀ (by exact_mod_cast Nat.choose_pos (Nat.le_add_left d n))
          have hmul : (2 : ℝ) * ((2 : ℝ) ^ d * (Δ.choose d : ℝ)) ≤ N := by
            dsimp only [N]
            calc (2 : ℝ) * ((2 : ℝ) ^ d * (Δ.choose d : ℝ))
                = ((2 : ℝ) * (2 : ℝ) ^ d) * 1 * 1 * (Δ.choose d : ℝ) := by ring
              _ ≤ (2 : ℝ) ^ (3 * d + 1) * K ^ (4 * d + 1) * ((n + d).choose d : ℝ) ^ 3 * (Δ.choose d : ℝ) := by
                  gcongr
          linarith
        linarith
      exact ⟨Z, h1', h2, h3, h4', h5⟩
    let Z (u : Fin n → ℕ) (x : Fin n → ℕ) : ℝ :=
      if hu : u ∈ Xθ then Classical.choose (hZ_ex u hu) x else 0
    have hZ_supp : ∀ u ∈ Xθ, ∀ x, Z u x ≠ 0 → x ∈ Xθ := fun u hu x hx => by
      dsimp only [Z] at hx; simp only [hu, ↓reduceDIte] at hx
      exact (Classical.choose_spec (hZ_ex u hu)).1 x hx
    have hZ_u : ∀ u ∈ Xθ, Z u u = 1 := fun u hu => by
      dsimp only [Z]; simp only [hu, ↓reduceDIte]; exact (Classical.choose_spec (hZ_ex u hu)).2.1
    have hZ_orth : ∀ u ∈ Xθ, HasOrthGeOn (boxSet r) (d + 1) (Z u) := fun u hu => by
      have heq : Z u = Classical.choose (hZ_ex u hu) := funext fun x => by simp [Z, hu]
      rw [heq]; exact (Classical.choose_spec (hZ_ex u hu)).2.2.1
    have hZ_l1 : ∀ u ∈ Xθ, (∑ x ∈ Xθ, |Z u x|) ≤ N / 2 + 1 := fun u hu => by
      have heq : (∑ x ∈ Xθ, |Z u x|) = ∑ x ∈ Xθ, |Classical.choose (hZ_ex u hu) x| :=
        Finset.sum_congr rfl fun _ _ => by simp [Z, hu]
      rw [heq]; exact (Classical.choose_spec (hZ_ex u hu)).2.2.2.1
    have hZ_pt : ∀ u ∈ Xθ, ∀ x ∈ Xθ, x ≠ u → |Z u x| ≤ N * (|Φ x| / M) := fun u hu x hx hxu => by
      dsimp only [Z]; simp only [hu, ↓reduceDIte]
      exact (Classical.choose_spec (hZ_ex u hu)).2.2.2.2 x hx hxu
    let sgnR (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1
    have hsgnR_abs : ∀ a : ℝ, |sgnR a| = 1 := fun a => by dsimp only [sgnR]; split_ifs <;> norm_num
    have hsgnR_mul : ∀ a : ℝ, sgnR a * a = |a| := fun a => by
      dsimp only [sgnR]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    let Φs (x : Fin n → ℕ) : ℝ := Φ x + (M / N) * ∑ u ∈ Xθ, sgnR (Φ u) * Λstar u * Z u x
    -- Key pointwise lower bound (eq. 5.70): `sgnR (Φ x) * Φs x ≥ (M / N) * Λstar x`:
    have hpt_lb : ∀ x ∈ Xθ, (M / N) * Λstar x ≤ sgnR (Φ x) * Φs x := fun x hx => by
      dsimp only [Φs]
      rw [mul_add, hsgnR_mul, ← mul_assoc, mul_comm (sgnR (Φ x)) (M / N), mul_assoc, Finset.mul_sum]
      rw [← Finset.add_sum_erase _ _ hx]
      have hdiag : sgnR (Φ x) * (sgnR (Φ x) * Λstar x * Z x x) = Λstar x := by
        rw [hZ_u x hx, mul_one, ← mul_assoc]
        have hsq : sgnR (Φ x) * sgnR (Φ x) = 1 := by dsimp only [sgnR]; split_ifs <;> norm_num
        rw [hsq, one_mul]
      rw [hdiag, mul_add]
      have hoff_ub : -(∑ u ∈ Xθ.erase x, sgnR (Φ x) * (sgnR (Φ u) * Λstar u * Z u x)) ≤
          N * (|Φ x| / M) * (1 - Λstar x) := by
        have h1 : |∑ u ∈ Xθ.erase x, sgnR (Φ x) * (sgnR (Φ u) * Λstar u * Z u x)| ≤
            ∑ u ∈ Xθ.erase x, Λstar u * (N * (|Φ x| / M)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
          have hux : u ≠ x := (Finset.mem_erase.mp hu).1
          have huθ : u ∈ Xθ := (Finset.mem_erase.mp hu).2
          rw [abs_mul, abs_mul, abs_mul, hsgnR_abs, hsgnR_abs, one_mul, one_mul,
            abs_of_nonneg (hΛs_nn u huθ)]
          exact mul_le_mul_of_nonneg_left (hZ_pt u huθ x hx hux.symm) (hΛs_nn u huθ)
        have hsum_er : (∑ u ∈ Xθ.erase x, Λstar u) = 1 - Λstar x := by
          have := Finset.add_sum_erase Xθ Λstar hx
          linarith
        have h2 : (∑ u ∈ Xθ.erase x, Λstar u * (N * (|Φ x| / M))) = N * (|Φ x| / M) * (1 - Λstar x) := by
          rw [← Finset.sum_mul, hsum_er, mul_comm]
        have hneg_le : -(∑ u ∈ Xθ.erase x, sgnR (Φ x) * (sgnR (Φ u) * Λstar u * Z u x)) ≤
            |∑ u ∈ Xθ.erase x, sgnR (Φ x) * (sgnR (Φ u) * Λstar u * Z u x)| := neg_le_abs _
        linarith
      have hmul_off := mul_le_mul_of_nonneg_left hoff_ub (div_nonneg hM_pos.le hN_pos.le)
      have hsimp : (M / N) * (N * (|Φ x| / M) * (1 - Λstar x)) = |Φ x| * (1 - Λstar x) := by
        field_simp [hM_pos.ne', hN_pos.ne']
      rw [hsimp] at hmul_off
      have hΛ_ge0 : 0 ≤ |Φ x| * Λstar x := mul_nonneg (abs_nonneg _) (hΛs_nn x hx)
      linarith
    refine ⟨Φs, fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · by_contra hnot
      have hΦ0 : Φ x = 0 := by by_contra hne; exact hnot (hΦ_supp x hne)
      have hsum0 : (∑ u ∈ Xθ, sgnR (Φ u) * Λstar u * Z u x) = 0 := Finset.sum_eq_zero fun u hu => by
        have hZ0 : Z u x = 0 := by by_contra hne; exact hnot (hZ_supp u hu x hne)
        rw [hZ0, mul_zero]
      exact hx (by dsimp only [Φs]; rw [hΦ0, hsum0, mul_zero, add_zero])
    · have hdiff : (fun x => Φ x - Φs x) = fun x => -(M / N) * ∑ u ∈ Xθ, sgnR (Φ u) * Λstar u * Z u x :=
        funext fun x => by dsimp only [Φs]; ring
      rw [hdiff]
      refine ⟨fun x hx => ?_, fun P hP => ?_⟩
      · by_contra hnx
        have h0 : (∑ u ∈ Xθ, sgnR (Φ u) * Λstar u * Z u x) = 0 := Finset.sum_eq_zero fun u hu => by
          have hZ0 : Z u x = 0 := by by_contra hne; exact hnx ((hZ_orth u hu).1 x hne)
          rw [hZ0, mul_zero]
        exact hx (by dsimp only; rw [h0, mul_zero])
      · dsimp only [innerPolyOn]
        have hrew : (∑ x ∈ boxSet r, (-(M / N) * ∑ u ∈ Xθ, sgnR (Φ u) * Λstar u * Z u x) *
              MvPolynomial.eval (fun i => (x i : ℝ)) P) =
            -(M / N) * ∑ u ∈ Xθ, (sgnR (Φ u) * Λstar u) * innerPolyOn (boxSet r) (Z u) P := by
          dsimp only [innerPolyOn]
          have h1 : ∀ x ∈ boxSet r, (-(M / N) * ∑ u ∈ Xθ, sgnR (Φ u) * Λstar u * Z u x) *
                MvPolynomial.eval (fun i => (x i : ℝ)) P =
              ∑ u ∈ Xθ, (-(M / N)) * ((sgnR (Φ u) * Λstar u) *
                (Z u x * MvPolynomial.eval (fun i => (x i : ℝ)) P)) := fun x _ => by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ => by ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
        rw [hrew, Finset.sum_eq_zero fun u hu => by rw [(hZ_orth u hu).2 P hP, mul_zero], mul_zero]
    · -- `ℓ₁` bound `∑ |Φs| ≤ 2 * M` (eq. 5.69):
      have hpt : ∀ x ∈ Xθ, |Φs x| ≤ |Φ x| + (M / N) * ∑ u ∈ Xθ, Λstar u * |Z u x| := fun x _ => by
        dsimp only [Φs]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_nonneg (div_nonneg hM_pos.le hN_pos.le)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          (div_nonneg hM_pos.le hN_pos.le)
        exact Finset.sum_le_sum fun u hu => by
          rw [abs_mul, abs_mul, hsgnR_abs, one_mul, abs_of_nonneg (hΛs_nn u hu)]
      calc (∑ x ∈ Xθ, |Φs x|)
          ≤ ∑ x ∈ Xθ, (|Φ x| + (M / N) * ∑ u ∈ Xθ, Λstar u * |Z u x|) := Finset.sum_le_sum hpt
        _ = M + (M / N) * ∑ u ∈ Xθ, Λstar u * ∑ x ∈ Xθ, |Z u x| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
            congr 2; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ ≤ M + (M / N) * ∑ u ∈ Xθ, Λstar u * (N / 2 + 1) := by
            gcongr with u hu
            · exact hΛs_nn u hu
            · exact hZ_l1 u hu
        _ = M + (M / N) * (N / 2 + 1) := by rw [← Finset.sum_mul, hΛs_sum, one_mul]
        _ ≤ 2 * M := by
            have h1 : (M / N) * (N / 2 + 1) ≤ M := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
              have : N / 2 + 1 ≤ N := by linarith
              nlinarith
            linarith
    · -- Sign agreement `0 ≤ Φ x * Φs x`:
      have h1 := hpt_lb x hx
      have h2 : 0 ≤ sgnR (Φ x) * Φs x := le_trans (mul_nonneg (div_nonneg hM_pos.le hN_pos.le) (hΛs_nn x hx)) h1
      have heq : Φ x * Φs x = |Φ x| * (sgnR (Φ x) * Φs x) := by
        rw [← hsgnR_mul (Φ x)]; dsimp only [sgnR]; split_ifs <;> ring
      rw [heq]; exact mul_nonneg (abs_nonneg _) h2
    · -- Pointwise lower bound `N⁻¹ * M * Λstar x ≤ |Φs x|`:
      have h1 := hpt_lb x hx
      have h2 : sgnR (Φ x) * Φs x ≤ |Φs x| := by
        have := le_abs_self (sgnR (Φ x) * Φs x)
        rwa [abs_mul, hsgnR_abs, one_mul] at this
      have heq : N⁻¹ * M * Λstar x = (M / N) * Λstar x := by ring
      rw [heq]; exact h1.trans h2

/-! ## Section 5: Locally Smooth Dual Polynomial for `MP*_{m,R}` (`Theorem 5.13`, `Claims 5.14–5.17`) -/

/-- One-dimensional consecutive-step criterion for local `K`-smoothness on an integer interval
`{a, ..., a + r}` (Sherstov–Wu Section 5.5). -/
private theorem isLocallySmooth_1d_of_step {a r : ℕ} {K : ℝ} (hK : 1 ≤ K) {f : ℕ → ℝ}
    (hnn : ∀ t, a ≤ t → t ≤ a + r → 0 ≤ f t)
    (hstep : ∀ t, a ≤ t → t < a + r → f t ≤ K * f (t + 1) ∧ f (t + 1) ≤ K * f t) :
    IsLocallySmooth K (shiftedBox (fun _ : Fin 1 => a) (fun _ : Fin 1 => r)) (fun v => f (v 0)) := by
  have hwalk : ∀ d : ℕ, ∀ x y : ℕ, a ≤ x → x ≤ a + r → a ≤ y → y ≤ a + r →
      natDist x y = d → f x ≤ K ^ d * f y := fun d => by
    induction d with
    | zero =>
        intro x y _ _ _ _ hd
        have hxy : x = y := by dsimp only [natDist] at hd; omega
        subst hxy; simp
    | succ d ih =>
        intro x y hax hxr hay hyr hd
        by_cases hlt : x < y
        · have hdist : natDist (x + 1) y = d := by dsimp only [natDist] at hd ⊢; omega
          have h1 := (hstep x hax (by omega)).1
          have h2 := ih (x + 1) y (by omega) (by omega) hay hyr hdist
          calc f x ≤ K * f (x + 1) := h1
            _ ≤ K * (K ^ d * f y) := mul_le_mul_of_nonneg_left h2 (by linarith)
            _ = K ^ (d + 1) * f y := by rw [pow_succ']; ring
        · have hgt : y < x := by dsimp only [natDist] at hd; omega
          have hdist : natDist (x - 1) y = d := by dsimp only [natDist] at hd ⊢; omega
          have h1 := (hstep (x - 1) (by omega) (by omega)).2
          rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at h1
          have h2 := ih (x - 1) y (by omega) (by omega) hay hyr hdist
          calc f x ≤ K * f (x - 1) := h1
            _ ≤ K * (K ^ d * f y) := mul_le_mul_of_nonneg_left h2 (by linarith)
            _ = K ^ (d + 1) * f y := by rw [pow_succ']; ring
  intro v hv v' hv'
  have hv0 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv 0)
  have hv'0 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv' 0)
  rw [abs_of_nonneg (hnn (v 0) hv0.1 hv0.2), abs_of_nonneg (hnn (v' 0) hv'0.1 hv'0.2)]
  have hdist : vecDist v v' = natDist (v 0) (v' 0) := by simp [vecDist]
  rw [hdist]
  exact hwalk (natDist (v 0) (v' 0)) (v 0) (v' 0) hv0.1 hv0.2 hv'0.1 hv'0.2 rfl

/-- Adjacent ratio bound for any distribution `lam ∈ InBStarRCA R c α` (`0 < c ≤ 1`, `0 ≤ α ≤ 1`):
for consecutive points `t, t + 1 ≤ r'`, `lam t ≤ (8 / c^2) * lam (t + 1)` and
`lam (t + 1) ≤ (8 / c^2) * lam t`. -/
private theorem inBStarRCA_step_ratio {r' : ℕ} {c α : ℝ} (hc0 : 0 < c) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {lam : ℕ → ℝ}
    (hbd : ∀ t ≤ r', c / (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ))) ≤ lam t ∧
      lam t ≤ 1 / (c * ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ))))
    {t : ℕ} (ht : t < r') :
    lam t ≤ (8 / c ^ 2) * lam (t + 1) ∧ lam (t + 1) ≤ (8 / c ^ 2) * lam t := by
  have hlo0 := (hbd t ht.le).1
  have hhi0 := (hbd t ht.le).2
  have hlo1 := (hbd (t + 1) ht).1
  have hhi1 := (hbd (t + 1) ht).2
  have h2α_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα0
  have h2α_le2 : (2 : ℝ) ^ α ≤ 2 := by
    calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = 2 := Real.rpow_one 2
  have h2split : (2 : ℝ) ^ (α * ((t + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (α * (t : ℝ)) * (2 : ℝ) ^ α := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
  have hsq_le : (((t + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((t : ℝ) + 1) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hsq_ge : ((t : ℝ) + 1) ^ 2 ≤ (((t + 1 : ℕ) : ℝ) + 1) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hden0_pos : (0 : ℝ) < ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ)) := by positivity
  have hden1_pos : (0 : ℝ) < (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * ((t + 1 : ℕ) : ℝ)) := by positivity
  constructor
  · have hden_ratio : (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * ((t + 1 : ℕ) : ℝ)) ≤
        8 * (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ))) := by
      rw [h2split]
      calc (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (α * (t : ℝ)) * (2 : ℝ) ^ α)
          ≤ (4 * ((t : ℝ) + 1) ^ 2) * ((2 : ℝ) ^ (α * (t : ℝ)) * 2) :=
            mul_le_mul hsq_le (mul_le_mul_of_nonneg_left h2α_le2 (by positivity)) (by positivity) (by positivity)
        _ = 8 * (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ))) := by ring
    calc lam t ≤ 1 / (c * ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ))) := hhi0
      _ = (8 / c ^ 2) * (c / (8 * (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ))))) := by
          field_simp [hc0.ne', hden0_pos.ne']
      _ ≤ (8 / c ^ 2) * (c / ((((t + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * ((t + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc0.le hden1_pos hden_ratio) (by positivity)
      _ ≤ (8 / c ^ 2) * lam (t + 1) := mul_le_mul_of_nonneg_left hlo1 (by positivity)
  · have hden_ge : ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ)) ≤
        (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * ((t + 1 : ℕ) : ℝ)) := by
      rw [h2split]
      calc ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ))
          = ((t : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (α * (t : ℝ)) * 1) := by ring
        _ ≤ (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (α * (t : ℝ)) * (2 : ℝ) ^ α) :=
            mul_le_mul hsq_ge (mul_le_mul_of_nonneg_left h2α_ge1 (by positivity)) (by positivity) (by positivity)
    calc lam (t + 1) ≤ 1 / (c * (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * ((t + 1 : ℕ) : ℝ))) := hhi1
      _ ≤ 1 / (c * ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ))) := by
          rw [mul_assoc c, mul_assoc c]
          exact div_le_div_of_nonneg_left zero_le_one (mul_pos hc0 hden0_pos)
            (mul_le_mul_of_nonneg_left hden_ge hc0.le)
      _ = (1 / c ^ 2) * (c / (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ)))) := by
          field_simp [hc0.ne', hden0_pos.ne']
      _ ≤ (8 / c ^ 2) * (c / (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ)))) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ ≤ (8 / c ^ 2) * lam t := mul_le_mul_of_nonneg_left hlo0 (by positivity)

/-- Elementary exponential sandwich for `(m / (m + 1)) ^ m`: `1 / 3 ≤ (m / (m + 1)) ^ m < 1`
for every `m ≥ 1`. -/
private theorem ratio_pow_bounds {m : ℕ} (hm : 1 ≤ m) :
    (1 / 3 : ℝ) ≤ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m ∧
      ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m < 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  constructor
  · have hinv : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m ≤ 3 := by
      have h1 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
        push_cast; field_simp [hm_pos.ne']
      rw [h1]
      have hle1 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (m : ℝ))]
      have hexp := pow_le_pow_left₀ (by positivity) hle1 m
      rw [← Real.exp_nat_mul] at hexp
      have hmul : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [hm_pos.ne']
      rw [hmul] at hexp
      exact hexp.trans (by linarith [Real.exp_one_lt_d9])
    have hrec : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m = ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hrec, one_div]
    exact inv_anti₀ (by positivity) hinv
  · have hlt : (m : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 := (div_lt_one hm1_pos).mpr (by push_cast; linarith)
    exact pow_lt_one₀ (by positivity) hlt (by omega)

/-- Claim 5.15 coefficient bound for `ε = 1 / 6` and `1 ≤ s ≤ m`:
`1 / 3 ≤ 2 - 2 * (-1 / 5) ^ s - (1 + 1 / (5 * (m + 1))) ^ s * (m / (m + 1)) ^ (m - s) ≤ 3`. -/
private theorem claim515_coeff_bounds {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    let coeff : ℝ := 2 - 2 * (-(1 / 5 : ℝ)) ^ s -
      (1 + 1 / (5 * ((m + 1 : ℕ) : ℝ))) ^ s * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m - s)
    (1 / 3 : ℝ) ≤ coeff ∧ coeff ≤ 3 := by
  intro coeff
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hneg_abs : |(-(1 / 5 : ℝ)) ^ s| ≤ 1 / 5 := by
    rw [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
    calc (1 / 5 : ℝ) ^ s ≤ (1 / 5 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs1
      _ = 1 / 5 := pow_one _
  have hterm3_nn : 0 ≤ (1 + 1 / (5 * ((m + 1 : ℕ) : ℝ))) ^ s *
      ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m - s) := by positivity
  constructor
  · have hterm3_le : (1 + 1 / (5 * ((m + 1 : ℕ) : ℝ))) ^ s *
        ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m - s) ≤ 5 / 4 := by
      have hratio_le1 : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m - s) ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one hm1_pos).mpr (by push_cast; linarith))
      have h1_le : (1 + 1 / (5 * ((m + 1 : ℕ) : ℝ))) ^ s ≤ 5 / 4 := by
        have hle1 : 1 + 1 / (5 * ((m + 1 : ℕ) : ℝ)) ≤ Real.exp (1 / (5 * ((m + 1 : ℕ) : ℝ))) := by
          linarith [Real.add_one_le_exp (1 / (5 * ((m + 1 : ℕ) : ℝ)))]
        have hstep1 := pow_le_pow_left₀ (by positivity) hle1 s
        rw [← Real.exp_nat_mul] at hstep1
        have hexp_le : (s : ℝ) * (1 / (5 * ((m + 1 : ℕ) : ℝ))) ≤ 1 / 5 := by
          have hs_le : (s : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ m + 1)
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hexp5 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
          -- `exp(1/5) ≤ 1 / (1 - 1/5) = 5/4` via `1 - 1/5 ≤ exp(-1/5)`:
          have h := Real.add_one_le_exp (-(1 / 5 : ℝ))
          rw [Real.exp_neg] at h
          have hpos : (0 : ℝ) < 1 - 1 / 5 := by norm_num
          have hinv := inv_anti₀ hpos (by linarith : 1 - 1 / 5 ≤ (Real.exp (1 / 5 : ℝ))⁻¹)
          rw [inv_inv] at hinv
          linarith
        exact hstep1.trans ((Real.exp_le_exp.mpr hexp_le).trans hexp5)
      calc (1 + 1 / (5 * ((m + 1 : ℕ) : ℝ))) ^ s * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m - s)
          ≤ (5 / 4 : ℝ) * 1 := mul_le_mul h1_le hratio_le1 (by positivity) (by norm_num)
        _ = 5 / 4 := mul_one _
    have hneg_ub : (-(1 / 5 : ℝ)) ^ s ≤ 1 / 5 := (le_abs_self _).trans hneg_abs
    dsimp only [coeff]; linarith
  · have hneg_lb : -(1 / 5 : ℝ) ≤ (-(1 / 5 : ℝ)) ^ s := by
      have := neg_abs_le ((-(1 / 5 : ℝ)) ^ s); linarith
    dsimp only [coeff]; linarith

/-- Helper for Theorem 5.13: unpack `InBStarRCADelta R c₁ (c₂ / √r) 1 lam` (supported on
`{1, ..., R}`) into nonnegativity, normalization, boundary bounds at `t = 1`, consecutive-step
ratio `8 / c₁ ^ 2`, and exponential tail bound `(1 / c) * (2 ^ (-(c / √r))) ^ t / (t + 1) ^ 2`. -/
private theorem thm513_extract_lam {r R : ℕ} {c c₁ c₂ : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R)
    (hc0 : 0 < c) (hc₁0 : 0 < c₁) (hc₂1 : c₂ < 1) (hc_le_c2 : c ≤ c₂)
    (h8c : 8 * c ≤ c₁) (lam : ℕ → ℝ) (hsupp : ∀ t, lam t ≠ 0 ↔ 1 ≤ t ∧ t ≤ R)
    (hB : InBStarRCADelta R c₁ (c₂ / Real.sqrt (r : ℝ)) 1 lam) :
    (∀ t, 0 ≤ lam t) ∧ (∑ t ∈ Finset.range (R + 1), lam t) = 1 ∧
    (c₁ ≤ lam 1 ∧ lam 1 ≤ 1 / c₁) ∧
    (∀ t, 1 ≤ t → t < R → lam t ≤ (8 / c₁ ^ 2) * lam (t + 1) ∧ lam (t + 1) ≤ (8 / c₁ ^ 2) * lam t) ∧
    (∀ t ≤ R, lam t ≤ (1 / c) * ((2 : ℝ) ^ (-(c / Real.sqrt (r : ℝ)))) ^ t / ((t + 1 : ℕ) : ℝ) ^ 2) := by
  have hα_le1 : c₂ / Real.sqrt (r : ℝ) ≤ 1 := by
    have hsr : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
    exact (div_le_one (by positivity)).mpr (hc₂1.le.trans hsr)
  obtain ⟨lam', a, ⟨r', hr'R, hsupp', hnn', hsum', hbd'⟩, ha1, hlam_eq⟩ := hB
  have ha_eq : a = 1 := by
    have h0 : lam 0 = 0 := by by_contra h; exact absurd ((hsupp 0).mp h).1 (by omega)
    have ha_ne0 : a ≠ 0 := by
      intro ha0; subst ha0
      have hlo := (hbd' 0 (Nat.zero_le r')).1
      have h0' : lam 0 = lam' 0 := by simp [hlam_eq]
      rw [← h0', h0] at hlo
      simp at hlo; linarith
    omega
  subst ha_eq
  have hr'_eq : r' = R - 1 := by
    have hle : r' ≤ R - 1 := by
      by_contra hgt
      have hR1 : lam (r' + 1) ≠ 0 := by
        rw [hlam_eq]; simp only [show 1 ≤ r' + 1 by omega, ↓reduceIte, show r' + 1 - 1 = r' by omega]
        have hlo := (hbd' r' le_rfl).1
        have hpos : 0 < c₁ / (((r' : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c₂ / Real.sqrt (r : ℝ) * (r' : ℝ))) :=
          div_pos hc₁0 (mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _))
        linarith
      have := ((hsupp (r' + 1)).mp hR1).2; omega
    have hge : R - 1 ≤ r' := by
      have hR : lam R ≠ 0 := (hsupp R).mpr ⟨by omega, le_rfl⟩
      rw [hlam_eq] at hR; simp only [show 1 ≤ R by omega, ↓reduceIte] at hR
      by_contra hlt; exact hR (hsupp' (R - 1) (by omega))
    omega
  subst hr'_eq
  refine ⟨fun t => by rw [hlam_eq]; split_ifs; exact hnn' _; rfl, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ R))]
    have h0 : lam 0 = 0 := by simp [hlam_eq]
    rw [h0, zero_add]
    have hbij : (∑ t ∈ (Finset.range (R + 1)).erase 0, lam t) = ∑ s ∈ Finset.range (R - 1 + 1), lam' s :=
      Finset.sum_bij (fun t _ => t - 1)
        (fun t ht => Finset.mem_range.mpr (by
          have h1 := Finset.mem_erase.mp ht; have h2 := Finset.mem_range.mp h1.2; omega))
        (fun t₁ ht₁ t₂ ht₂ h => by
          have := (Finset.mem_erase.mp ht₁).1; have := (Finset.mem_erase.mp ht₂).1; omega)
        (fun s hs => ⟨s + 1, Finset.mem_erase.mpr ⟨by omega,
          Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega)⟩, by omega⟩)
        (fun t ht => by
          have hne := (Finset.mem_erase.mp ht).1
          rw [hlam_eq]; simp [show 1 ≤ t by omega])
    rw [hbij]; exact hsum'
  · have h0 := hbd' 0 (Nat.zero_le _)
    have h1 : lam 1 = lam' 0 := by simp [hlam_eq]
    rw [h1]; simpa using h0
  · intro t ht1 htR
    have hc₂0 : 0 < c₂ := lt_of_lt_of_le hc0 hc_le_c2
    have hst := inBStarRCA_step_ratio hc₁0 (by positivity) hα_le1 hbd' (t := t - 1) (by omega)
    have h1 : lam t = lam' (t - 1) := by rw [hlam_eq]; simp [ht1]
    have h2 : lam (t + 1) = lam' (t - 1 + 1) := by
      rw [hlam_eq]; simp only [show 1 ≤ t + 1 by omega, ↓reduceIte, show t + 1 - 1 = t - 1 + 1 by omega]
    rwa [h1, h2]
  · intro t htR
    by_cases ht0 : t = 0
    · subst ht0; rw [hlam_eq]; simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte]; positivity
    · have ht1 : 1 ≤ t := by omega
      have hhi := (hbd' (t - 1) (by omega)).2
      have heq : lam t = lam' (t - 1) := by rw [hlam_eq]; simp [ht1]
      rw [heq]
      have hsq : (((t + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (((t - 1 : ℕ) : ℝ) + 1) ^ 2 := by
        have : ((t + 1 : ℕ) : ℝ) ≤ 2 * (((t - 1 : ℕ) : ℝ) + 1) := by
          have : t + 1 ≤ 2 * ((t - 1) + 1) := by omega
          exact_mod_cast this
        nlinarith
      have h2pow : (2 : ℝ) ^ (c / Real.sqrt (r : ℝ) * (t : ℝ)) ≤
          2 * (2 : ℝ) ^ (c₂ / Real.sqrt (r : ℝ) * ((t - 1 : ℕ) : ℝ)) := by
        have hexp : c / Real.sqrt (r : ℝ) * (t : ℝ) ≤ 1 + c₂ / Real.sqrt (r : ℝ) * ((t - 1 : ℕ) : ℝ) := by
          have h1 : c / Real.sqrt (r : ℝ) * (t : ℝ) =
              c / Real.sqrt (r : ℝ) + c / Real.sqrt (r : ℝ) * ((t - 1 : ℕ) : ℝ) := by
            have : (t : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : t = (t - 1) + 1)
            rw [this]; ring
          have h2 : c / Real.sqrt (r : ℝ) ≤ 1 :=
            (div_le_div_of_nonneg_right hc_le_c2 (by positivity)).trans hα_le1
          have h3 : c / Real.sqrt (r : ℝ) * ((t - 1 : ℕ) : ℝ) ≤
              c₂ / Real.sqrt (r : ℝ) * ((t - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc_le_c2 (by positivity)) (Nat.cast_nonneg _)
          linarith
        calc (2 : ℝ) ^ (c / Real.sqrt (r : ℝ) * (t : ℝ))
            ≤ (2 : ℝ) ^ (1 + c₂ / Real.sqrt (r : ℝ) * ((t - 1 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 2 * (2 : ℝ) ^ (c₂ / Real.sqrt (r : ℝ) * ((t - 1 : ℕ) : ℝ)) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one]
      have hneg_pow : ((2 : ℝ) ^ (-(c / Real.sqrt (r : ℝ)))) ^ t =
          ((2 : ℝ) ^ (c / Real.sqrt (r : ℝ) * (t : ℝ)))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, Real.rpow_neg (by norm_num)]
      rw [hneg_pow]
      refine hhi.trans ?_
      have hden_cmp : c * ((t + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (c / Real.sqrt (r : ℝ) * (t : ℝ)) ≤
          c₁ * (((t - 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c₂ / Real.sqrt (r : ℝ) * ((t - 1 : ℕ) : ℝ)) := by
        calc c * ((t + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (c / Real.sqrt (r : ℝ) * (t : ℝ))
            ≤ c * (4 * (((t - 1 : ℕ) : ℝ) + 1) ^ 2) *
                (2 * (2 : ℝ) ^ (c₂ / Real.sqrt (r : ℝ) * ((t - 1 : ℕ) : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq hc0.le) h2pow (by positivity) (by positivity)
          _ = (8 * c) * (((t - 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c₂ / Real.sqrt (r : ℝ) * ((t - 1 : ℕ) : ℝ)) := by
              ring
          _ ≤ c₁ * (((t - 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c₂ / Real.sqrt (r : ℝ) * ((t - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8c (by positivity)) (by positivity)
      have hrhs_eq : (1 / c) * ((2 : ℝ) ^ (c / Real.sqrt (r : ℝ) * (t : ℝ)))⁻¹ / ((t + 1 : ℕ) : ℝ) ^ 2 =
          1 / (c * ((t + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (c / Real.sqrt (r : ℝ) * (t : ℝ))) := by
        field_simp [hc0.ne', show ((t + 1 : ℕ) : ℝ) ≠ 0 by positivity,
          show (2 : ℝ) ^ (c / Real.sqrt (r : ℝ) * (t : ℝ)) ≠ 0 by positivity]
      rw [hrhs_eq]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden_cmp

/-- Helper for Theorem 5.13 (Claim 5.17): orthogonality of `Ψ₁ + Ψ₂` on `{0, ..., R}ᵐ` up to
degree `D` whenever `D ≤ m` and `D ≤ D₀`, given `HasOrthGeOn` for the 1-D difference
`(5/6) * lam₀ + (1/6) * lam₂ - lam₁`. -/
private theorem thm513_orth_proof {m R D D₀ : ℕ} (hm : 1 ≤ m) (hDm : D ≤ m) (hD_le_D0 : D ≤ D₀)
    (lam₀ lam₁ lam₂ : ℕ → ℝ) (hlam₀_eq : ∀ t, lam₀ t = if t = 0 then 1 else 0)
    (hlam₀_sum : (∑ t ∈ Finset.range (R + 1), lam₀ t) = 1)
    (hlam₂_sum : (∑ t ∈ Finset.range (R + 1), lam₂ t) = 1)
    (hlam₁_supp : ∀ t, lam₁ t ≠ 0 ↔ 1 ≤ t ∧ t ≤ R)
    (hlam₂_supp : ∀ t, lam₂ t ≠ 0 ↔ 1 ≤ t ∧ t ≤ R)
    (hD₀_orth : HasOrthGeOn (boxSet (fun _ : Fin 1 => R)) D₀
      (fun u : Fin 1 → ℕ => (1 - (1 / 6 : ℝ)) * lam₀ (u 0) + (1 / 6 : ℝ) * lam₂ (u 0) - lam₁ (u 0))) :
    let q₁ (t : ℕ) : ℝ := (1 / ((m + 1 : ℕ) : ℝ)) * lam₀ t + ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ t
    let q₂ (t : ℕ) : ℝ := (5 / 6 : ℝ) * lam₀ t + (1 / 6 : ℝ) * lam₂ t
    let q₃ (t : ℕ) : ℝ := -(1 / 6 : ℝ) * lam₀ t + (1 / 6 : ℝ) * lam₂ t
    let q₄ (t : ℕ) : ℝ := (1 / ((m + 1 : ℕ) : ℝ)) * lam₀ t + ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * q₂ t
    let Ψ₁ (v : Fin m → ℕ) : ℝ := (∏ i : Fin m, q₁ (v i)) - 2 * ∏ i : Fin m, lam₁ (v i)
    let Ψ₂ (v : Fin m → ℕ) : ℝ :=
      2 * (∏ i : Fin m, q₂ (v i)) - 2 * (∏ i : Fin m, q₃ (v i)) - ∏ i : Fin m, q₄ (v i)
    HasOrthGeOn (boxSet (fun _ : Fin m => R)) D
      (fun v => if v ∈ boxSet (fun _ : Fin m => R) then Ψ₁ v + Ψ₂ v else 0) := by
  classical
  intro q₁ q₂ q₃ q₄ Ψ₁ Ψ₂
  let B := boxSet (fun _ : Fin m => R)
  let A (v : Fin m → ℕ) : ℝ := (∏ i : Fin m, q₁ (v i)) - ∏ i : Fin m, q₄ (v i)
  let Bt (v : Fin m → ℕ) : ℝ := 2 * ((∏ i : Fin m, q₂ (v i)) - ∏ i : Fin m, lam₁ (v i))
  let Ct (v : Fin m → ℕ) : ℝ := -2 * (∏ i : Fin m, q₃ (v i))
  have hsum_ABC : ∀ v, Ψ₁ v + Ψ₂ v = A v + Bt v + Ct v := fun v => by
    dsimp only [Ψ₁, Ψ₂, A, Bt, Ct]; ring
  have hsupp_1d : ∀ f : ℕ → ℝ, (∀ t, f t ≠ 0 → t ≤ R) →
      ∀ u : Fin 1 → ℕ, f (u 0) ≠ 0 → u ∈ boxSet (fun _ : Fin 1 => R) := fun f hf u hu =>
    (mem_boxSet _ _).mpr fun i => by rw [Fin.eq_zero i]; exact hf (u 0) hu
  have hsupp_unit : ∀ f : ℕ → ℝ, (∀ t, f t ≠ 0 → t ≤ R) →
      ∀ u : Unit → ℕ, f (u ()) ≠ 0 → u ∈ Fintype.piFinset (fun _ : Unit => Finset.Icc 0 R) := fun f hf u hu =>
    Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr ⟨Nat.zero_le _, hf (u ()) hu⟩
  let e1 : Fin 1 ≃ Unit :=
    { toFun := fun _ => (), invFun := fun _ => 0, left_inv := fun i => (Fin.eq_zero i).symm, right_inv := fun _ => rfl }
  let eProd : Fin m × Unit ≃ Fin m :=
    { toFun := fun p => p.1, invFun := fun i => (i, ()), left_inv := fun ⟨_, ()⟩ => rfl, right_inv := fun _ => rfl }
  have hToUnit : ∀ {d : ℕ} {f : ℕ → ℝ},
      HasOrthGeOn (boxSet (fun _ : Fin 1 => R)) d (fun u : Fin 1 → ℕ => f (u 0)) →
      HasOrthGe d (fun u : Unit → ℕ => f (u ())) := fun {_ f} h => by
    have hren := hasOrthGe_rename e1 ⟨boxSet (fun _ : Fin 1 => R), h⟩
    convert hren using 1
  have hToB : ∀ {f : (Fin m → ℕ) → ℝ}, (∀ x, f x ≠ 0 → x ∈ B) → HasOrthGe D f → HasOrthGeOn B D f := by
    rintro f hsupp ⟨S, hS⟩
    refine ⟨hsupp, fun P hP => ?_⟩
    have h1 := (hasOrthGeOn_superset (S := S) (T := S ∪ B) Finset.subset_union_left hS).2 P hP
    have h2 : innerPolyOn B f P = innerPolyOn (S ∪ B) f P :=
      Finset.sum_subset Finset.subset_union_right fun x _ hnx => by
        have hf0 : f x = 0 := by by_contra h; exact hnx (hsupp x h)
        rw [hf0, zero_mul]
    rw [h2]; exact h1
  have htensorSub : ∀ {f g : ℕ → ℝ}, (∀ t, f t ≠ 0 → t ≤ R) → (∀ t, g t ≠ 0 → t ≤ R) →
      HasOrthGeOn (boxSet (fun _ : Fin 1 => R)) D (fun u : Fin 1 → ℕ => f (u 0) - g (u 0)) →
      HasOrthGeOn B D (fun v : Fin m → ℕ => (∏ i : Fin m, f (v i)) - ∏ i : Fin m, g (v i)) :=
    fun {f g} hf hg hfg => by
      have hdiffU : HasOrthGe D (fun u : Unit → ℕ => f (u ()) - g (u ())) :=
        hToUnit (f := fun t => f t - g t) hfg
      have hsubP := hasOrthGe_tensorPow_sub (n := m) hm
        (Fintype.piFinset fun _ : Unit => Finset.Icc 0 R) (hsupp_unit f hf) (hsupp_unit g hg) hdiffU
      have hren := hasOrthGe_rename eProd hsubP
      refine hToB (fun v hv => ?_) (by convert hren using 1)
      by_contra hnv
      have hex : ∃ i : Fin m, R < v i := by
        by_contra hall; push Not at hall; exact hnv ((mem_boxSet _ _).mpr hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hf0 : f (v i₀) = 0 := by by_contra h; exact absurd (hf _ h) (by omega)
      have hg0 : g (v i₀) = 0 := by by_contra h; exact absurd (hg _ h) (by omega)
      have hp1 : (∏ i : Fin m, f (v i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hf0
      have hp2 : (∏ i : Fin m, g (v i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hg0
      exact hv (by rw [hp1, hp2, sub_self])
  have hq₁_supp : ∀ t, q₁ t ≠ 0 → t ≤ R := fun t ht => by
    by_contra hgt
    have h0 : lam₀ t = 0 := by rw [hlam₀_eq]; simp [show t ≠ 0 by omega]
    have h1 : lam₁ t = 0 := by by_contra h; exact hgt ((hlam₁_supp t).mp h).2
    exact ht (by simp [q₁, h0, h1])
  have hq₂_supp : ∀ t, q₂ t ≠ 0 → t ≤ R := fun t ht => by
    by_contra hgt
    have h0 : lam₀ t = 0 := by rw [hlam₀_eq]; simp [show t ≠ 0 by omega]
    have h2 : lam₂ t = 0 := by by_contra h; exact hgt ((hlam₂_supp t).mp h).2
    exact ht (by simp [q₂, h0, h2])
  have hq₃_supp : ∀ t, q₃ t ≠ 0 → t ≤ R := fun t ht => by
    by_contra hgt
    have h0 : lam₀ t = 0 := by rw [hlam₀_eq]; simp [show t ≠ 0 by omega]
    have h2 : lam₂ t = 0 := by by_contra h; exact hgt ((hlam₂_supp t).mp h).2
    exact ht (by simp [q₃, h0, h2])
  have hq₄_supp : ∀ t, q₄ t ≠ 0 → t ≤ R := fun t ht => by
    by_contra hgt
    have h0 : lam₀ t = 0 := by rw [hlam₀_eq]; simp [show t ≠ 0 by omega]
    have h2 : q₂ t = 0 := by by_contra h; exact hgt (hq₂_supp t h)
    exact ht (by simp [q₄, h0, h2])
  have hlam₁_suppR : ∀ t, lam₁ t ≠ 0 → t ≤ R := fun t ht => ((hlam₁_supp t).mp ht).2
  have hdiff_q2_l1 : HasOrthGeOn (boxSet (fun _ : Fin 1 => R)) D (fun u : Fin 1 → ℕ => q₂ (u 0) - lam₁ (u 0)) :=
    ⟨fun u hu => hsupp_1d _ (fun t ht => by
        by_contra hgt
        have h1 : q₂ t = 0 := by by_contra h; exact hgt (hq₂_supp t h)
        have h2 : lam₁ t = 0 := by by_contra h; exact hgt (hlam₁_suppR t h)
        have h0 : q₂ t - lam₁ t = 0 := by rw [h1, h2, sub_self]
        exact ht h0) u hu,
      fun P hP => by
        have heq : (fun u : Fin 1 → ℕ => q₂ (u 0) - lam₁ (u 0)) =
            (fun u : Fin 1 → ℕ => (1 - (1 / 6 : ℝ)) * lam₀ (u 0) + (1 / 6 : ℝ) * lam₂ (u 0) - lam₁ (u 0)) :=
          funext fun u => by dsimp only [q₂]; ring
        rw [heq]; exact hD₀_orth.2 P (lt_of_lt_of_le hP hD_le_D0)⟩
  have hdiff_q1_q4 : HasOrthGeOn (boxSet (fun _ : Fin 1 => R)) D (fun u : Fin 1 → ℕ => q₁ (u 0) - q₄ (u 0)) := by
    have heq : (fun u : Fin 1 → ℕ => q₁ (u 0) - q₄ (u 0)) =
        fun u => -((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (q₂ (u 0) - lam₁ (u 0)) :=
      funext fun u => by dsimp only [q₁, q₄]; ring
    rw [heq]
    exact ⟨fun u hu => hdiff_q2_l1.1 u (fun h => hu (by dsimp only at h ⊢; rw [h, mul_zero])), fun P hP => by
      dsimp only [innerPolyOn]
      have hrew : (∑ x ∈ boxSet (fun _ : Fin 1 => R),
          (-((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (q₂ (x 0) - lam₁ (x 0))) * MvPolynomial.eval (fun i => (x i : ℝ)) P) =
          -((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * innerPolyOn (boxSet (fun _ : Fin 1 => R))
            (fun u : Fin 1 → ℕ => q₂ (u 0) - lam₁ (u 0)) P := by
        dsimp only [innerPolyOn]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew, hdiff_q2_l1.2 P hP, mul_zero]⟩
  have hA_orth : HasOrthGeOn B D A := htensorSub hq₁_supp hq₄_supp hdiff_q1_q4
  have hB_orth : HasOrthGeOn B D Bt := by
    have hsub := htensorSub hq₂_supp hlam₁_suppR hdiff_q2_l1
    refine ⟨fun v hv => hsub.1 v (fun h => hv (by dsimp only [Bt] at ⊢; dsimp only at h; rw [h, mul_zero])),
      fun P hP => ?_⟩
    dsimp only [innerPolyOn, Bt]
    have hrew : (∑ x ∈ B, 2 * ((∏ i, q₂ (x i)) - ∏ i, lam₁ (x i)) * MvPolynomial.eval (fun i => (x i : ℝ)) P) =
        2 * innerPolyOn B (fun x => (∏ i, q₂ (x i)) - ∏ i, lam₁ (x i)) P := by
      dsimp only [innerPolyOn]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, hsub.2 P hP, mul_zero]
  have hq₃_orth1 : HasOrthGeOn (boxSet (fun _ : Fin 1 => R)) 1 (fun u : Fin 1 → ℕ => q₃ (u 0)) := by
    refine hasOrthGeOn_fin1_of_poly1D hq₃_supp fun P hP => ?_
    have hdeg0 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    simp only [Polynomial.eval_C]
    rw [← Finset.sum_mul]
    have hq3_sum : (∑ t ∈ Finset.range (R + 1), q₃ t) = 0 := by
      dsimp only [q₃]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hlam₀_sum, hlam₂_sum]; ring
    rw [hq3_sum, zero_mul]
  have hC_orth : HasOrthGeOn B D Ct := by
    have ht0 := hasOrthGe_vecTensor (fun _ : Fin m => 1) (fun _ => q₃) (fun _ => hToUnit hq₃_orth1)
    have hsum_d : (∑ _i : Fin m, 1) = m := by simp
    rw [hsum_d] at ht0
    have ht : HasOrthGeOn B D (vecTensorFun (fun _ : Fin m => q₃)) :=
      hToB (fun v hv => by
        by_contra hnv
        have hex : ∃ i : Fin m, R < v i := by
          by_contra hall; push Not at hall; exact hnv ((mem_boxSet _ _).mpr hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have h0 : q₃ (v i₀) = 0 := by by_contra h; exact absurd (hq₃_supp _ h) (by omega)
        exact hv (Finset.prod_eq_zero (Finset.mem_univ i₀) h0)) (hasOrthGe_mono hDm ht0)
    refine ⟨fun v hv => ht.1 v (fun h => hv (by
        dsimp only [Ct]; change -2 * vecTensorFun (fun _ => q₃) v = 0; rw [h, mul_zero])),
      fun P hP => ?_⟩
    dsimp only [innerPolyOn, Ct]
    have hrew : (∑ x ∈ B, -2 * (∏ i, q₃ (x i)) * MvPolynomial.eval (fun i => (x i : ℝ)) P) =
        -2 * innerPolyOn B (vecTensorFun (fun _ => q₃)) P := by
      dsimp only [innerPolyOn, vecTensorFun]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, ht.2 P hP, mul_zero]
  refine ⟨fun v hv => by by_contra h; exact hv (by simp [h]), fun P hP => ?_⟩
  dsimp only [innerPolyOn]
  have hrew : (∑ x ∈ B, (if x ∈ B then Ψ₁ x + Ψ₂ x else 0) * MvPolynomial.eval (fun i => (x i : ℝ)) P) =
      innerPolyOn B A P + innerPolyOn B Bt P + innerPolyOn B Ct P := by
    dsimp only [innerPolyOn]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx => by simp only [hx, ↓reduceIte, hsum_ABC x]; ring
  rw [hrew, hA_orth.2 P hP, hB_orth.2 P hP, hC_orth.2 P hP, add_zero, add_zero]

/-- Helper for Theorem 5.13 (eq. 5.104): local smoothness of `(1 / M) * |Ψ₁| + (1 / M) * |Ψ₂|`
with smoothness constant `m / c`, given the pointwise sandwich bounds against `∏ q₁` and `∏ q₂`. -/
private theorem thm513_smooth_half {m R : ℕ} {c c₁ M : ℝ} (hm : 1 ≤ m) (_hR : 1 ≤ R)
    (_hc0 : 0 < c) (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hM_pos : 0 < M)
    (h25K_le : 25 * (96 / c₁ ^ 2) ≤ 1 / c)
    (lam₀ lam₁ lam₂ : ℕ → ℝ) (Ψ₁ Ψ₂ : (Fin m → ℕ) → ℝ)
    (hlam₀_eq : ∀ t, lam₀ t = if t = 0 then 1 else 0)
    (hlam₀_nn : ∀ t, 0 ≤ lam₀ t) (hlam₁_nn : ∀ t, 0 ≤ lam₁ t) (hlam₂_nn : ∀ t, 0 ≤ lam₂ t)
    (hlam₁_supp : ∀ t, lam₁ t ≠ 0 ↔ 1 ≤ t ∧ t ≤ R)
    (hlam₂_supp : ∀ t, lam₂ t ≠ 0 ↔ 1 ≤ t ∧ t ≤ R)
    (hlam₁_at1 : c₁ ≤ lam₁ 1 ∧ lam₁ 1 ≤ 1 / c₁) (hlam₂_at1 : c₁ ≤ lam₂ 1 ∧ lam₂ 1 ≤ 1 / c₁)
    (hlam₁_step : ∀ t, 1 ≤ t → t < R → lam₁ t ≤ (8 / c₁ ^ 2) * lam₁ (t + 1) ∧ lam₁ (t + 1) ≤ (8 / c₁ ^ 2) * lam₁ t)
    (hlam₂_step : ∀ t, 1 ≤ t → t < R → lam₂ t ≤ (8 / c₁ ^ 2) * lam₂ (t + 1) ∧ lam₂ (t + 1) ≤ (8 / c₁ ^ 2) * lam₂ t)
    (hΨ₁_sand : ∀ v ∈ boxSet (fun _ : Fin m => R),
      (1 / 5 : ℝ) * |Ψ₁ v| ≤ (∏ i : Fin m, ((1 / ((m + 1 : ℕ) : ℝ)) * lam₀ (v i) +
        ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ (v i))) ∧
      (∏ i : Fin m, ((1 / ((m + 1 : ℕ) : ℝ)) * lam₀ (v i) +
        ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ (v i))) ≤ |Ψ₁ v|)
    (hΨ₂_sand : ∀ v ∈ boxSet (fun _ : Fin m => R),
      (1 / 3 : ℝ) * |Ψ₂ v| ≤ (∏ i : Fin m, ((5 / 6 : ℝ) * lam₀ (v i) + (1 / 6 : ℝ) * lam₂ (v i))) ∧
      (∏ i : Fin m, ((5 / 6 : ℝ) * lam₀ (v i) + (1 / 6 : ℝ) * lam₂ (v i))) ≤ 3 * |Ψ₂ v|) :
    IsLocallySmooth ((m : ℝ) / c) (boxSet (fun _ : Fin m => R))
      (fun v => (1 / M) * |Ψ₁ v| + (1 / M) * |Ψ₂ v|) := by
  let K : ℝ := 96 / c₁ ^ 2
  have hK_ge1 : 1 ≤ K := by
    have hsq : c₁ ^ 2 ≤ 1 := by nlinarith
    dsimp only [K]; rw [le_div_iff₀ (by positivity)]; linarith
  let B := boxSet (fun _ : Fin m => R)
  let q₁ (t : ℕ) : ℝ := (1 / ((m + 1 : ℕ) : ℝ)) * lam₀ t + ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ t
  let q₂ (t : ℕ) : ℝ := (5 / 6 : ℝ) * lam₀ t + (1 / 6 : ℝ) * lam₂ t
  have hq₁_sm : IsLocallySmooth (K * (m : ℝ)) (boxSet (fun _ : Fin 1 => R)) (fun u => q₁ (u 0)) := by
    have hsh : boxSet (fun _ : Fin 1 => R) = shiftedBox (fun _ : Fin 1 => 0) (fun _ : Fin 1 => R) := by
      ext u; simp [boxSet, shiftedBox]
    rw [hsh]
    refine isLocallySmooth_1d_of_step (f := q₁)
      (by nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])
      (fun t _ _ => by
        dsimp only [q₁]
        exact add_nonneg (mul_nonneg (by positivity) (hlam₀_nn t)) (mul_nonneg (by positivity) (hlam₁_nn t)))
      (fun t _ htR => ?_)
    by_cases ht0 : t = 0
    · subst ht0
      have hl1_0 : lam₁ 0 = 0 := by by_contra h; exact absurd ((hlam₁_supp 0).mp h).1 (by omega)
      have hl0_0 : lam₀ 0 = 1 := by simp [hlam₀_eq]
      have hl0_1 : lam₀ 1 = 0 := by simp [hlam₀_eq]
      have hq0 : q₁ 0 = 1 / ((m + 1 : ℕ) : ℝ) := by simp [q₁, hl0_0, hl1_0]
      have hq1 : q₁ 1 = ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ 1 := by simp [q₁, hl0_1]
      rw [hq0, hq1]
      have h1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ K * (m : ℝ) * (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ 1) := by
        have hcm : (1 : ℝ) ≤ K * (m : ℝ) * ((m : ℝ) * lam₁ 1) := by
          have h1a : (1 : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast Nat.mul_pos hm hm
          have h1b : (1 : ℝ) ≤ K * lam₁ 1 := by
            have : 1 / c₁ ≤ K := by dsimp only [K]; rw [div_le_div_iff₀ hc₁0 (by positivity)]; nlinarith
            calc (1 : ℝ) = (1 / c₁) * c₁ := by field_simp [hc₁0.ne']
              _ ≤ K * lam₁ 1 := mul_le_mul this hlam₁_at1.1 hc₁0.le (by linarith)
          nlinarith
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        calc 1 / ((m + 1 : ℕ) : ℝ) ≤ (K * (m : ℝ) * ((m : ℝ) * lam₁ 1)) / ((m + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hcm hm1_pos.le
          _ = K * (m : ℝ) * (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ 1) := by ring
      have h2 : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ 1 ≤ K * (m : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) := by
        have : lam₁ 1 ≤ K :=
          hlam₁_at1.2.trans (by dsimp only [K]; rw [div_le_div_iff₀ hc₁0 (by positivity)]; nlinarith)
        have hmul := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity)
        exact hmul.trans_eq (by ring)
      exact ⟨h1, h2⟩
    · have ht1 : 1 ≤ t := by omega
      have hl0_t : lam₀ t = 0 := by simp [hlam₀_eq, ht0]
      have hl0_t1 : lam₀ (t + 1) = 0 := by simp [hlam₀_eq]
      have hqt : q₁ t = ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ t := by simp [q₁, hl0_t]
      have hqt1 : q₁ (t + 1) = ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ (t + 1) := by simp [q₁, hl0_t1]
      rw [hqt, hqt1]
      have h8K : 8 / c₁ ^ 2 ≤ K * (m : ℝ) := by
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        calc 8 / c₁ ^ 2 ≤ 96 / c₁ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
          _ = K * 1 := by dsimp only [K]; ring
          _ ≤ K * (m : ℝ) := mul_le_mul_of_nonneg_left hm1R (by positivity)
      obtain ⟨hs1, hs2⟩ := hlam₁_step t ht1 (by omega)
      constructor
      · calc ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ t
            ≤ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((8 / c₁ ^ 2) * lam₁ (t + 1)) :=
              mul_le_mul_of_nonneg_left hs1 (by positivity)
          _ = (8 / c₁ ^ 2) * (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ (t + 1)) := by ring
          _ ≤ (K * (m : ℝ)) * (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ (t + 1)) :=
              mul_le_mul_of_nonneg_right h8K (mul_nonneg (by positivity) (hlam₁_nn _))
      · calc ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ (t + 1)
            ≤ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((8 / c₁ ^ 2) * lam₁ t) :=
              mul_le_mul_of_nonneg_left hs2 (by positivity)
          _ = (8 / c₁ ^ 2) * (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ t) := by ring
          _ ≤ (K * (m : ℝ)) * (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ t) :=
              mul_le_mul_of_nonneg_right h8K (mul_nonneg (by positivity) (hlam₁_nn _))
  have hq₂_sm : IsLocallySmooth K (boxSet (fun _ : Fin 1 => R)) (fun u => q₂ (u 0)) := by
    have hsh : boxSet (fun _ : Fin 1 => R) = shiftedBox (fun _ : Fin 1 => 0) (fun _ : Fin 1 => R) := by
      ext u; simp [boxSet, shiftedBox]
    rw [hsh]
    refine isLocallySmooth_1d_of_step (f := q₂) hK_ge1
      (fun t _ _ => by
        dsimp only [q₂]
        exact add_nonneg (mul_nonneg (by norm_num) (hlam₀_nn t)) (mul_nonneg (by norm_num) (hlam₂_nn t)))
      (fun t _ htR => ?_)
    by_cases ht0 : t = 0
    · subst ht0
      have hl2_0 : lam₂ 0 = 0 := by by_contra h; exact absurd ((hlam₂_supp 0).mp h).1 (by omega)
      have hl0_0 : lam₀ 0 = 1 := by simp [hlam₀_eq]
      have hl0_1 : lam₀ 1 = 0 := by simp [hlam₀_eq]
      have hq0 : q₂ 0 = 5 / 6 := by simp [q₂, hl0_0, hl2_0]
      have hq1 : q₂ 1 = (1 / 6 : ℝ) * lam₂ 1 := by simp [q₂, hl0_1]
      rw [hq0, hq1]
      have h5K : 5 / c₁ ≤ K := by dsimp only [K]; rw [div_le_div_iff₀ hc₁0 (by positivity)]; nlinarith
      constructor
      · calc (5 / 6 : ℝ) = (5 / c₁) * ((1 / 6 : ℝ) * c₁) := by field_simp [hc₁0.ne']
          _ ≤ K * ((1 / 6 : ℝ) * lam₂ 1) :=
              mul_le_mul h5K (mul_le_mul_of_nonneg_left hlam₂_at1.1 (by norm_num)) (by positivity) (by linarith)
      · calc (1 / 6 : ℝ) * lam₂ 1 ≤ (1 / 6 : ℝ) * (1 / c₁) := mul_le_mul_of_nonneg_left hlam₂_at1.2 (by norm_num)
          _ = (1 / (5 * c₁)) * (5 / 6 : ℝ) := by field_simp [hc₁0.ne']
          _ ≤ K * (5 / 6 : ℝ) := mul_le_mul_of_nonneg_right
              (by dsimp only [K]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith) (by norm_num)
    · have ht1 : 1 ≤ t := by omega
      have hl0_t : lam₀ t = 0 := by simp [hlam₀_eq, ht0]
      have hl0_t1 : lam₀ (t + 1) = 0 := by simp [hlam₀_eq]
      have hqt : q₂ t = (1 / 6 : ℝ) * lam₂ t := by simp [q₂, hl0_t]
      have hqt1 : q₂ (t + 1) = (1 / 6 : ℝ) * lam₂ (t + 1) := by simp [q₂, hl0_t1]
      rw [hqt, hqt1]
      have h8K : 8 / c₁ ^ 2 ≤ K := by dsimp only [K]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      obtain ⟨hs1, hs2⟩ := hlam₂_step t ht1 (by omega)
      constructor
      · calc (1 / 6 : ℝ) * lam₂ t ≤ (1 / 6 : ℝ) * ((8 / c₁ ^ 2) * lam₂ (t + 1)) :=
              mul_le_mul_of_nonneg_left hs1 (by norm_num)
          _ = (8 / c₁ ^ 2) * ((1 / 6 : ℝ) * lam₂ (t + 1)) := by ring
          _ ≤ K * ((1 / 6 : ℝ) * lam₂ (t + 1)) :=
              mul_le_mul_of_nonneg_right h8K (mul_nonneg (by norm_num) (hlam₂_nn _))
      · calc (1 / 6 : ℝ) * lam₂ (t + 1) ≤ (1 / 6 : ℝ) * ((8 / c₁ ^ 2) * lam₂ t) :=
              mul_le_mul_of_nonneg_left hs2 (by norm_num)
          _ = (8 / c₁ ^ 2) * ((1 / 6 : ℝ) * lam₂ t) := by ring
          _ ≤ K * ((1 / 6 : ℝ) * lam₂ t) := mul_le_mul_of_nonneg_right h8K (mul_nonneg (by norm_num) (hlam₂_nn _))
  have hsm_prod : ∀ {K0 : ℝ} {f : ℕ → ℝ},
      IsLocallySmooth K0 (boxSet (fun _ : Fin 1 => R)) (fun u => f (u 0)) →
      IsLocallySmooth K0 B (fun v => ∏ i : Fin m, f (v i)) := fun {K0 f} hf v hv v' hv' => by
    rw [Finset.abs_prod, Finset.abs_prod]
    dsimp only [vecDist]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine prod_le_prod_nn Finset.univ _ _ (fun _ _ => abs_nonneg _) fun i _ => ?_
    have h1 := hf (fun _ => v i) ((mem_boxSet _ _).mpr fun _ => (mem_boxSet _ _).mp hv i)
      (fun _ => v' i) ((mem_boxSet _ _).mpr fun _ => (mem_boxSet _ _).mp hv' i)
    simpa [vecDist] using h1
  have hsm_Ψ₁ : IsLocallySmooth (25 * K * (m : ℝ)) B (fun v => |Ψ₁ v|) := fun v hv v' hv' => by
    by_cases hvv' : v = v'
    · subst hvv'; simp [vecDist, natDist]
    · have hdist1 : 1 ≤ vecDist v v' := by
        have hex : ∃ i : Fin m, v i ≠ v' i := by by_contra h; push Not at h; exact hvv' (funext h)
        obtain ⟨i₀, hi₀⟩ := hex
        have h1 : 1 ≤ natDist (v i₀) (v' i₀) := by dsimp only [natDist]; omega
        exact h1.trans (Finset.single_le_sum (f := fun i => natDist (v i) (v' i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
      have hq1_p := hsm_prod hq₁_sm v hv v' hv'
      have hnn_q1 : ∀ w : Fin m → ℕ, 0 ≤ ∏ i : Fin m, q₁ (w i) := fun w => Finset.prod_nonneg fun i _ => by
        dsimp only [q₁]
        exact add_nonneg (mul_nonneg (by positivity) (hlam₀_nn _)) (mul_nonneg (by positivity) (hlam₁_nn _))
      rw [abs_of_nonneg (hnn_q1 v), abs_of_nonneg (hnn_q1 v')] at hq1_p
      rw [abs_abs, abs_abs]
      have h5_le : (5 : ℝ) ≤ (25 : ℝ) ^ vecDist v v' := by
        calc (5 : ℝ) ≤ 25 ^ 1 := by norm_num
          _ ≤ (25 : ℝ) ^ vecDist v v' := pow_le_pow_right₀ (by norm_num) hdist1
      calc |Ψ₁ v| ≤ 5 * (∏ i : Fin m, q₁ (v i)) := by linarith [(hΨ₁_sand v hv).1]
        _ ≤ 5 * ((K * (m : ℝ)) ^ vecDist v v' * ∏ i : Fin m, q₁ (v' i)) :=
            mul_le_mul_of_nonneg_left hq1_p (by norm_num)
        _ ≤ (25 : ℝ) ^ vecDist v v' * ((K * (m : ℝ)) ^ vecDist v v' * |Ψ₁ v'|) :=
            mul_le_mul h5_le (mul_le_mul_of_nonneg_left (hΨ₁_sand v' hv').2 (by positivity))
              (mul_nonneg (by positivity) (hnn_q1 v')) (by positivity)
        _ = (25 * K * (m : ℝ)) ^ vecDist v v' * |Ψ₁ v'| := by
            rw [← mul_assoc, ← mul_pow, mul_assoc (25 : ℝ)]
  have hsm_Ψ₂ : IsLocallySmooth (25 * K * (m : ℝ)) B (fun v => |Ψ₂ v|) := fun v hv v' hv' => by
    by_cases hvv' : v = v'
    · subst hvv'; simp [vecDist, natDist]
    · have hdist1 : 1 ≤ vecDist v v' := by
        have hex : ∃ i : Fin m, v i ≠ v' i := by by_contra h; push Not at h; exact hvv' (funext h)
        obtain ⟨i₀, hi₀⟩ := hex
        have h1 : 1 ≤ natDist (v i₀) (v' i₀) := by dsimp only [natDist]; omega
        exact h1.trans (Finset.single_le_sum (f := fun i => natDist (v i) (v' i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
      have hq2_p := hsm_prod hq₂_sm v hv v' hv'
      have hnn_q2 : ∀ w : Fin m → ℕ, 0 ≤ ∏ i : Fin m, q₂ (w i) := fun w => Finset.prod_nonneg fun i _ => by
        dsimp only [q₂]
        exact add_nonneg (mul_nonneg (by norm_num) (hlam₀_nn _)) (mul_nonneg (by norm_num) (hlam₂_nn _))
      rw [abs_of_nonneg (hnn_q2 v), abs_of_nonneg (hnn_q2 v')] at hq2_p
      rw [abs_abs, abs_abs]
      have h9_le : (9 : ℝ) ≤ (25 * (m : ℝ)) ^ vecDist v v' := by
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        calc (9 : ℝ) ≤ (25 * (m : ℝ)) ^ 1 := by rw [pow_one]; linarith
          _ ≤ (25 * (m : ℝ)) ^ vecDist v v' := pow_le_pow_right₀ (by linarith) hdist1
      calc |Ψ₂ v| ≤ 3 * (∏ i : Fin m, q₂ (v i)) := by linarith [(hΨ₂_sand v hv).1]
        _ ≤ 3 * (K ^ vecDist v v' * ∏ i : Fin m, q₂ (v' i)) := mul_le_mul_of_nonneg_left hq2_p (by norm_num)
        _ ≤ 3 * (K ^ vecDist v v' * (3 * |Ψ₂ v'|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΨ₂_sand v' hv').2 (by positivity)) (by norm_num)
        _ = 9 * (K ^ vecDist v v' * |Ψ₂ v'|) := by ring
        _ ≤ (25 * (m : ℝ)) ^ vecDist v v' * (K ^ vecDist v v' * |Ψ₂ v'|) :=
            mul_le_mul_of_nonneg_right h9_le (by positivity)
        _ = (25 * K * (m : ℝ)) ^ vecDist v v' * |Ψ₂ v'| := by
            rw [← mul_assoc, ← mul_pow, show (25 * (m : ℝ)) * K = 25 * K * (m : ℝ) by ring]
  have hcone := isLocallySmooth_cone_add (a := 1 / M) (b := 1 / M) (by positivity) (by positivity)
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _) hsm_Ψ₁ hsm_Ψ₂
  exact isLocallySmooth_mono_K (K₂ := (m : ℝ) / c) (by positivity)
    (by
      have := mul_le_mul_of_nonneg_right h25K_le (Nat.cast_nonneg (α := ℝ) m)
      rwa [one_div_mul_eq_div] at this) hcone

/-- **Theorem 5.13 of Sherstov–Wu (Locally Smooth Dual Polynomial for `MP*_{m,R}`):**
There exists an absolute constant `c ∈ (0, 1)` such that for all positive integers `1 ≤ m` and
`1 ≤ r ≤ R`, there exist probability distributions `Λ₀, Λ₁` on `{0, ..., R}ᵐ` (supported on
`MP*⁻¹(0)` and `MP*⁻¹(1)` respectively) such that:
1. `HasOrthGeOn (boxSet (fun _ => R)) D (Λ₀ - Λ₁)` for every `D ≤ m` with `(D : ℝ) ≤ c * √r`,
2. `(Λ₀ + Λ₁) / 2` is `(m / c)`-locally smooth on `{0, ..., R}ᵐ`,
3. Each `Λ_b` (`b ∈ {false, true}`) is an explicit finite convex combination of product
   distributions `∏_{i < m} λ_i` whose factors satisfy `InSmoothDistDelta 1 (1 / c) 1 (fun v => λ_i (v 0))`
   and `λ_i(t) ≤ (1 / c) * (2 ^ (-(c / √r))) ^ t / (t + 1)²` for all `t ≤ R`. -/
theorem sw19_theorem_5_13_locally_smooth_mp_dual :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (m r R : ℕ), 1 ≤ m → 1 ≤ r → r ≤ R →
        ∃ (Λ₀ Λ₁ : (Fin m → ℕ) → ℝ),
          (∀ v, 0 ≤ Λ₀ v) ∧ (∀ v, 0 ≤ Λ₁ v) ∧
          (∀ v, Λ₀ v ≠ 0 ↔ v ∈ boxSet (fun _ : Fin m => R) ∧ ¬ mpStarFun v) ∧
          (∀ v, Λ₁ v ≠ 0 ↔ v ∈ boxSet (fun _ : Fin m => R) ∧ mpStarFun v) ∧
          (∑ v ∈ boxSet (fun _ : Fin m => R), Λ₀ v) = 1 ∧
          (∑ v ∈ boxSet (fun _ : Fin m => R), Λ₁ v) = 1 ∧
          (∀ D : ℕ, D ≤ m → (D : ℝ) ≤ c * Real.sqrt (r : ℝ) →
            HasOrthGeOn (boxSet (fun _ : Fin m => R)) D (fun v => Λ₀ v - Λ₁ v)) ∧
          IsLocallySmooth ((m : ℝ) / c) (boxSet (fun _ : Fin m => R)) (fun v => (Λ₀ v + Λ₁ v) / 2) ∧
          (∃ (w₀ w₁ : Fin 2 × Finset (Fin m) → ℝ) (fac : Fin 2 × Finset (Fin m) → Fin m → ℕ → ℝ),
            (∀ idx, 0 ≤ w₀ idx) ∧ (∑ idx : Fin 2 × Finset (Fin m), w₀ idx) = 1 ∧
            (∀ idx, 0 ≤ w₁ idx) ∧ (∑ idx : Fin 2 × Finset (Fin m), w₁ idx) = 1 ∧
            (∀ v ∈ boxSet (fun _ : Fin m => R),
              Λ₀ v = ∑ idx : Fin 2 × Finset (Fin m), w₀ idx * ∏ i : Fin m, fac idx i (v i)) ∧
            (∀ v ∈ boxSet (fun _ : Fin m => R),
              Λ₁ v = ∑ idx : Fin 2 × Finset (Fin m), w₁ idx * ∏ i : Fin m, fac idx i (v i)) ∧
            (∀ idx i, (∀ t, 0 ≤ fac idx i t) ∧
              (∑ t ∈ Finset.range (R + 1), fac idx i t) = 1 ∧
              (∀ t, fac idx i t ≠ 0 → t ≤ R) ∧
              InSmoothDistDelta 1 (1 / c) 1 (fun u : Fin 1 → ℕ => fac idx i (u 0)) ∧
              ∀ t ≤ R, fac idx i t ≤ (1 / c) * ((2 : ℝ) ^ (-(c / Real.sqrt (r : ℝ)))) ^ t /
                ((t + 1 : ℕ) : ℝ) ^ 2)) := by
  classical
  obtain ⟨c₁, c₂, hc₁0, hc₁1, hc₂0, hc₂1, hL43⟩ := lemma43_dual (ε := 1 / 6) (by norm_num) (by norm_num)
  let K : ℝ := 96 / c₁ ^ 2
  have hK_ge1 : 1 ≤ K := by
    have hsq : c₁ ^ 2 ≤ 1 := by nlinarith
    dsimp only [K]; rw [le_div_iff₀ (by positivity)]; linarith
  -- Choose `c` small enough so `25 * K ≤ 1 / c`, `c ≤ c₁`, `c ≤ c₂`, and `1 / (c₁ / 8) ≤ 1 / c`:
  let c : ℝ := min (min c₁ c₂) (c₁ ^ 2 / 3000)
  have hc0 : 0 < c := by dsimp only [c]; positivity
  have hc1 : c < 1 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) hc₁1
  have hc_le_c1 : c ≤ c₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc_le_c2 : c ≤ c₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have h25K_le : 25 * K ≤ 1 / c := by
    have h1 : 25 * K = 2400 / c₁ ^ 2 := by dsimp only [K]; ring
    have h2 : c ≤ c₁ ^ 2 / 3000 := min_le_right _ _
    rw [h1, le_div_iff₀ hc0]
    have h3 : (2400 / c₁ ^ 2) * c ≤ (2400 / c₁ ^ 2) * (c₁ ^ 2 / 3000) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (2400 / c₁ ^ 2) * (c₁ ^ 2 / 3000) = 4 / 5 := by field_simp [hc₁0.ne']; norm_num
    linarith
  refine ⟨c, hc0, hc1, fun m r R hm hr hrR => ?_⟩
  obtain ⟨lam₀, lam₁, lam₂, hlam₀_eq, hlam₁_supp, hlam₂_supp, _, hB₁, hB₂, ⟨D₀, hD₀_gt, hD₀_orth⟩⟩ :=
    hL43 R r hr hrR
  have h8c : 8 * c ≤ c₁ := by
    have h1 : c ≤ c₁ ^ 2 / 3000 := min_le_right _ _
    nlinarith
  obtain ⟨hlam₁_nn, hlam₁_sum, hlam₁_at1, hlam₁_step, hlam₁_tail⟩ :=
    thm513_extract_lam hr hrR hc0 hc₁0 hc₂1 hc_le_c2 h8c lam₁ hlam₁_supp hB₁
  obtain ⟨hlam₂_nn, hlam₂_sum, hlam₂_at1, hlam₂_step, hlam₂_tail⟩ :=
    thm513_extract_lam hr hrR hc0 hc₁0 hc₂1 hc_le_c2 h8c lam₂ hlam₂_supp hB₂
  have hlam₀_nn : ∀ t, 0 ≤ lam₀ t := fun t => by rw [hlam₀_eq]; split_ifs <;> norm_num
  have hlam₀_sum : (∑ t ∈ Finset.range (R + 1), lam₀ t) = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ R)), hlam₀_eq]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_zero fun t ht => by rw [hlam₀_eq]; simp [(Finset.mem_erase.mp ht).1], add_zero]
  -- Define `q₁, q₂, Ψ₁, Ψ₂`:
  let q₁ (t : ℕ) : ℝ := (1 / ((m + 1 : ℕ) : ℝ)) * lam₀ t + ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * lam₁ t
  let q₂ (t : ℕ) : ℝ := (5 / 6 : ℝ) * lam₀ t + (1 / 6 : ℝ) * lam₂ t
  let q₃ (t : ℕ) : ℝ := -(1 / 6 : ℝ) * lam₀ t + (1 / 6 : ℝ) * lam₂ t
  let q₄ (t : ℕ) : ℝ := (1 / ((m + 1 : ℕ) : ℝ)) * lam₀ t + ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * q₂ t
  let Ψ₁ (v : Fin m → ℕ) : ℝ := (∏ i : Fin m, q₁ (v i)) - 2 * ∏ i : Fin m, lam₁ (v i)
  let Ψ₂ (v : Fin m → ℕ) : ℝ :=
    2 * (∏ i : Fin m, q₂ (v i)) - 2 * (∏ i : Fin m, q₃ (v i)) - ∏ i : Fin m, q₄ (v i)
  let B := boxSet (fun _ : Fin m => R)
  -- Explicit disjoint-support expansions of `Ψ₁` and `Ψ₂` (Claims 5.14 & 5.15):
  let zeroSet (v : Fin m → ℕ) : Finset (Fin m) := Finset.univ.filter fun i => v i = 0
  let pProd (lam : ℕ → ℝ) (S : Finset (Fin m)) (v : Fin m → ℕ) : ℝ :=
    ∏ i : Fin m, if i ∈ S then lam₀ (v i) else lam (v i)
  have hpProd_eq : ∀ (lam : ℕ → ℝ) (S : Finset (Fin m)) (v : Fin m → ℕ),
      (∀ t, lam t ≠ 0 ↔ 1 ≤ t ∧ t ≤ R) → v ∈ B →
      pProd lam S v = if zeroSet v = S then ∏ i ∈ Finset.univ \ S, lam (v i) else 0 := fun lam S v hsp hvB => by
    by_cases hS : zeroSet v = S
    · simp only [hS, ↓reduceIte, pProd]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i ∈ S)]
      have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin m => i ∈ S), if i ∈ S then lam₀ (v i) else lam (v i)) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hiS : i ∈ S := (Finset.mem_filter.mp hi).2
          have hv0 : v i = 0 := (Finset.mem_filter.mp (by rwa [hS] : i ∈ zeroSet v)).2
          simp [hiS, hlam₀_eq, hv0]
      have h2 : Finset.univ.filter (fun i : Fin m => ¬ i ∈ S) = Finset.univ \ S := by ext i; simp
      rw [h1, one_mul, h2]
      exact Finset.prod_congr rfl fun i hi => by
        have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2; simp [hni]
    · simp only [hS, ↓reduceIte, pProd]
      have hex : ∃ i : Fin m, (i ∈ S ∧ v i ≠ 0) ∨ (i ∉ S ∧ v i = 0) := by
        by_contra hall; push Not at hall
        exact hS (Finset.ext fun i => by
          simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have := hall i; tauto)
      obtain ⟨i₀, ⟨hiS, hvne⟩ | ⟨hniS, hv0⟩⟩ := hex
      · exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hiS, hlam₀_eq, hvne])
      · have hl0 : lam 0 = 0 := by by_contra h; exact absurd ((hsp 0).mp h).1 (by omega)
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hniS, hv0, hl0])
  -- Helper: expand `∏_i (a * lam₀ (v i) + b * lam (v i))` at `v ∈ B` via `S = zeroSet v`:
  have hlin_prod : ∀ (a b : ℝ) (lam : ℕ → ℝ) (v : Fin m → ℕ),
      (∀ t, lam t ≠ 0 ↔ 1 ≤ t ∧ t ≤ R) → v ∈ B →
      (∏ i : Fin m, (a * lam₀ (v i) + b * lam (v i))) =
        a ^ (zeroSet v).card * b ^ (m - (zeroSet v).card) * ∏ i ∈ Finset.univ \ zeroSet v, lam (v i) := by
    intro a b lam v hsp _
    have hl0 : lam 0 = 0 := by by_contra h; exact absurd ((hsp 0).mp h).1 (by omega)
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => v i = 0)]
    have h1 : (∏ i ∈ zeroSet v, (a * lam₀ (v i) + b * lam (v i))) = a ^ (zeroSet v).card := by
      have hcon : (∏ i ∈ zeroSet v, (a * lam₀ (v i) + b * lam (v i))) = ∏ _i ∈ zeroSet v, a :=
        Finset.prod_congr rfl fun i hi => by
          rw [(Finset.mem_filter.mp hi).2, hlam₀_eq, hl0]; simp
      rw [hcon, Finset.prod_const]
    have h2 : Finset.univ.filter (fun i : Fin m => ¬ v i = 0) = Finset.univ \ zeroSet v := by
      ext i; simp [zeroSet]
    have hcard : (Finset.univ \ zeroSet v).card = m - (zeroSet v).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h3 : (∏ i ∈ Finset.univ \ zeroSet v, (a * lam₀ (v i) + b * lam (v i))) =
        b ^ (m - (zeroSet v).card) * ∏ i ∈ Finset.univ \ zeroSet v, lam (v i) := by
      have hcon : (∏ i ∈ Finset.univ \ zeroSet v, (a * lam₀ (v i) + b * lam (v i))) =
          ∏ i ∈ Finset.univ \ zeroSet v, (b * lam (v i)) :=
        Finset.prod_congr rfl fun i hi => by
          have hne : v i ≠ 0 := by simpa [zeroSet] using (Finset.mem_sdiff.mp hi).2
          rw [hlam₀_eq]; simp [hne]
      rw [hcon, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    change (∏ i ∈ zeroSet v, _) * _ = _
    rw [h1, h2, h3]; ring
  -- Coefficients for Claim 5.14 & Claim 5.15:
  let c1Pos (s : ℕ) : ℝ :=
    if s = 0 then 0 else (1 / ((m + 1 : ℕ) : ℝ)) ^ s * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m - s)
  let c1Neg : ℝ := 2 - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m
  let c2Pos (s : ℕ) : ℝ :=
    if s = 0 then 0 else
      2 * (5 / 6 : ℝ) ^ s * (1 / 6 : ℝ) ^ (m - s) -
      2 * (-(1 / 6 : ℝ)) ^ s * (1 / 6 : ℝ) ^ (m - s) -
      (1 / ((m + 1 : ℕ) : ℝ) + (m : ℝ) / ((m + 1 : ℕ) : ℝ) * (5 / 6 : ℝ)) ^ s *
        ((m : ℝ) / ((m + 1 : ℕ) : ℝ) * (1 / 6 : ℝ)) ^ (m - s)
  let c2Neg : ℝ := ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m * (1 / 6 : ℝ) ^ m
  have hm_rat := ratio_pow_bounds hm
  have hc1Neg_pos : 1 < c1Neg ∧ c1Neg ≤ 5 / 3 := by dsimp only [c1Neg]; constructor <;> linarith
  have hc2Neg_pos : 0 < c2Neg := by dsimp only [c2Neg]; positivity
  have hc2Pos_bds : ∀ s : ℕ, 1 ≤ s → s ≤ m →
      (1 / 3 : ℝ) * ((5 / 6 : ℝ) ^ s * (1 / 6 : ℝ) ^ (m - s)) ≤ c2Pos s ∧
      c2Pos s ≤ 3 * ((5 / 6 : ℝ) ^ s * (1 / 6 : ℝ) ^ (m - s)) := fun s hs1 hsm => by
    have hcb := claim515_coeff_bounds hs1 hsm
    have heq : c2Pos s = (2 - 2 * (-(1 / 5 : ℝ)) ^ s -
        (1 + 1 / (5 * ((m + 1 : ℕ) : ℝ))) ^ s * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m - s)) *
        ((5 / 6 : ℝ) ^ s * (1 / 6 : ℝ) ^ (m - s)) := by
      dsimp only [c2Pos]; simp only [show s ≠ 0 by omega, ↓reduceIte]
      have h1 : (-(1 / 6 : ℝ)) ^ s = (-(1 / 5 : ℝ)) ^ s * (5 / 6 : ℝ) ^ s := by rw [← mul_pow]; norm_num
      have h2 : (1 / ((m + 1 : ℕ) : ℝ) + (m : ℝ) / ((m + 1 : ℕ) : ℝ) * (5 / 6 : ℝ)) ^ s =
          (1 + 1 / (5 * ((m + 1 : ℕ) : ℝ))) ^ s * (5 / 6 : ℝ) ^ s := by
        rw [← mul_pow]; congr 1
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm1]; push_cast; ring
      have h3 : ((m : ℝ) / ((m + 1 : ℕ) : ℝ) * (1 / 6 : ℝ)) ^ (m - s) =
          ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m - s) * (1 / 6 : ℝ) ^ (m - s) := mul_pow _ _ _
      rw [h1, h2, h3]; ring
    rw [heq]
    exact ⟨mul_le_mul_of_nonneg_right hcb.1 (by positivity), mul_le_mul_of_nonneg_right hcb.2 (by positivity)⟩
  -- Pointwise formulas for `Ψ₁ v`, `Ψ₂ v` on `v ∈ B`:
  have hΨ₁_val : ∀ v ∈ B,
      Ψ₁ v = (if zeroSet v = ∅ then -c1Neg * ∏ i : Fin m, lam₁ (v i)
        else c1Pos (zeroSet v).card * ∏ i ∈ Finset.univ \ zeroSet v, lam₁ (v i)) := fun v hvB => by
    have hq1 := hlin_prod (1 / ((m + 1 : ℕ) : ℝ)) ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) lam₁ v hlam₁_supp hvB
    have hlam1_p : (∏ i : Fin m, lam₁ (v i)) =
        if zeroSet v = ∅ then ∏ i : Fin m, lam₁ (v i) else 0 := by
      by_cases h0 : zeroSet v = ∅
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        have hv0 : v i₀ = 0 := (Finset.mem_filter.mp hi₀).2
        have hl0 : lam₁ 0 = 0 := by by_contra h; exact absurd ((hlam₁_supp 0).mp h).1 (by omega)
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hv0, hl0])
    dsimp only [Ψ₁]; rw [hq1, hlam1_p]
    by_cases h0 : zeroSet v = ∅
    · simp only [h0, ↓reduceIte, Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, Finset.sdiff_empty, c1Neg]
      ring
    · have hne : (zeroSet v).card ≠ 0 := (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)).ne'
      simp only [h0, ↓reduceIte, mul_zero, sub_zero, c1Pos, hne]
  have hΨ₂_val : ∀ v ∈ B,
      Ψ₂ v = (if zeroSet v = ∅ then -c2Neg * ∏ i : Fin m, lam₂ (v i)
        else c2Pos (zeroSet v).card * ∏ i ∈ Finset.univ \ zeroSet v, lam₂ (v i)) := fun v hvB => by
    have hq2 := hlin_prod (5 / 6 : ℝ) (1 / 6 : ℝ) lam₂ v hlam₂_supp hvB
    have hq3 := hlin_prod (-(1 / 6 : ℝ)) (1 / 6 : ℝ) lam₂ v hlam₂_supp hvB
    have hq4_eq : ∀ t, q₄ t = (1 / ((m + 1 : ℕ) : ℝ) + (m : ℝ) / ((m + 1 : ℕ) : ℝ) * (5 / 6 : ℝ)) * lam₀ t +
        ((m : ℝ) / ((m + 1 : ℕ) : ℝ) * (1 / 6 : ℝ)) * lam₂ t := fun t => by dsimp only [q₄, q₂]; ring
    have hq4 : (∏ i : Fin m, q₄ (v i)) =
        (1 / ((m + 1 : ℕ) : ℝ) + (m : ℝ) / ((m + 1 : ℕ) : ℝ) * (5 / 6 : ℝ)) ^ (zeroSet v).card *
        ((m : ℝ) / ((m + 1 : ℕ) : ℝ) * (1 / 6 : ℝ)) ^ (m - (zeroSet v).card) *
        ∏ i ∈ Finset.univ \ zeroSet v, lam₂ (v i) := by
      simp_rw [hq4_eq]; exact hlin_prod _ _ lam₂ v hlam₂_supp hvB
    dsimp only [Ψ₂]; rw [hq2, hq3, hq4]
    by_cases h0 : zeroSet v = ∅
    · simp only [h0, ↓reduceIte, Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, Finset.sdiff_empty,
        c2Neg, mul_pow]
      ring
    · have hne : (zeroSet v).card ≠ 0 := (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)).ne'
      simp only [h0, ↓reduceIte, c2Pos, hne]; ring
  -- Positivity of `∏_{i ∉ zeroSet v} lam_k (v i)` for `v ∈ B`:
  have hprod_pos : ∀ (lam : ℕ → ℝ), (∀ t, 0 ≤ lam t) → (∀ t, lam t ≠ 0 ↔ 1 ≤ t ∧ t ≤ R) →
      ∀ v ∈ B, 0 < ∏ i ∈ Finset.univ \ zeroSet v, lam (v i) := fun lam hnn hsp v hvB =>
    Finset.prod_pos fun i hi => by
      have hne : v i ≠ 0 := by simpa [zeroSet] using (Finset.mem_sdiff.mp hi).2
      have hle : v i ≤ R := (mem_boxSet _ _).mp hvB i
      exact lt_of_le_of_ne (hnn _) (Ne.symm ((hsp (v i)).mpr ⟨by omega, hle⟩))
  -- Sign & Claim 5.14–5.16 sandwich inequalities on `v ∈ B`:
  have hmp_iff_empty : ∀ v : Fin m → ℕ, mpStarFun v = true ↔ zeroSet v = ∅ := fun v => by
    dsimp only [mpStarFun, zeroSet]
    rw [decide_eq_true_iff, Finset.eq_empty_iff_forall_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i hi => by have := h i; omega, fun h i => by have := h i; omega⟩
  have hΨ_signs : ∀ v ∈ B,
      (mpStarFun v = true → Ψ₁ v < 0 ∧ Ψ₂ v < 0) ∧
      (mpStarFun v = false → 0 < Ψ₁ v ∧ 0 < Ψ₂ v) := fun v hvB => by
    constructor
    · intro hmp
      have h0 := (hmp_iff_empty v).mp hmp
      have hp1 : 0 < ∏ i : Fin m, lam₁ (v i) := by
        have := hprod_pos lam₁ hlam₁_nn hlam₁_supp v hvB; rwa [h0, Finset.sdiff_empty] at this
      have hp2 : 0 < ∏ i : Fin m, lam₂ (v i) := by
        have := hprod_pos lam₂ hlam₂_nn hlam₂_supp v hvB; rwa [h0, Finset.sdiff_empty] at this
      rw [hΨ₁_val v hvB, hΨ₂_val v hvB]; simp only [h0, ↓reduceIte]
      exact ⟨mul_neg_of_neg_of_pos (by linarith) hp1, mul_neg_of_neg_of_pos (by linarith) hp2⟩
    · intro hmp
      have hne : zeroSet v ≠ ∅ := fun h0 => by
        have := (hmp_iff_empty v).mpr h0; rw [hmp] at this; exact Bool.noConfusion this
      have hs1 : 1 ≤ (zeroSet v).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hsm : (zeroSet v).card ≤ m := (Finset.card_le_univ _).trans (by simp)
      have hp1 := hprod_pos lam₁ hlam₁_nn hlam₁_supp v hvB
      have hp2 := hprod_pos lam₂ hlam₂_nn hlam₂_supp v hvB
      rw [hΨ₁_val v hvB, hΨ₂_val v hvB]; simp only [hne, ↓reduceIte]
      have hc1p : 0 < c1Pos (zeroSet v).card := by
        dsimp only [c1Pos]; simp only [show (zeroSet v).card ≠ 0 by omega, ↓reduceIte]; positivity
      have hc2p : 0 < c2Pos (zeroSet v).card :=
        lt_of_lt_of_le (by positivity) (hc2Pos_bds _ hs1 hsm).1
      exact ⟨mul_pos hc1p hp1, mul_pos hc2p hp2⟩
  -- Sandwich bounds `(1/5)|Ψ₁| ≤ ∏ q₁ ≤ |Ψ₁|` and `(1/3)|Ψ₂| ≤ ∏ q₂ ≤ 3|Ψ₂|` on `v ∈ B`:
  have hΨ₁_sand : ∀ v ∈ B, (1 / 5 : ℝ) * |Ψ₁ v| ≤ (∏ i : Fin m, q₁ (v i)) ∧
      (∏ i : Fin m, q₁ (v i)) ≤ |Ψ₁ v| := fun v hvB => by
    have hq1 := hlin_prod (1 / ((m + 1 : ℕ) : ℝ)) ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) lam₁ v hlam₁_supp hvB
    rw [hΨ₁_val v hvB, hq1]
    by_cases h0 : zeroSet v = ∅
    · simp only [h0, ↓reduceIte, Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, Finset.sdiff_empty]
      have hp1 : 0 ≤ ∏ i : Fin m, lam₁ (v i) := Finset.prod_nonneg fun _ _ => hlam₁_nn _
      rw [abs_mul, abs_neg, abs_of_pos (by linarith : 0 < c1Neg), abs_of_nonneg hp1, ← mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_right (by linarith [hc1Neg_pos.2, hm_rat.1]) hp1,
        mul_le_mul_of_nonneg_right (by linarith [hc1Neg_pos.1, hm_rat.2]) hp1⟩
    · have hne : (zeroSet v).card ≠ 0 := (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)).ne'
      simp only [h0, ↓reduceIte, c1Pos, hne]
      have hnn : 0 ≤ (1 / ((m + 1 : ℕ) : ℝ)) ^ (zeroSet v).card *
          ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m - (zeroSet v).card) *
          ∏ i ∈ Finset.univ \ zeroSet v, lam₁ (v i) :=
        mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => hlam₁_nn _)
      rw [abs_of_nonneg hnn]; exact ⟨by linarith, le_rfl⟩
  have hΨ₂_sand : ∀ v ∈ B, (1 / 3 : ℝ) * |Ψ₂ v| ≤ (∏ i : Fin m, q₂ (v i)) ∧
      (∏ i : Fin m, q₂ (v i)) ≤ 3 * |Ψ₂ v| := fun v hvB => by
    have hq2 := hlin_prod (5 / 6 : ℝ) (1 / 6 : ℝ) lam₂ v hlam₂_supp hvB
    rw [hΨ₂_val v hvB, hq2]
    by_cases h0 : zeroSet v = ∅
    · simp only [h0, ↓reduceIte, Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, Finset.sdiff_empty]
      have hp2 : 0 ≤ ∏ i : Fin m, lam₂ (v i) := Finset.prod_nonneg fun _ _ => hlam₂_nn _
      rw [abs_mul, abs_neg, abs_of_pos hc2Neg_pos, abs_of_nonneg hp2, ← mul_assoc]
      have hfac1 : (1 / 3 : ℝ) * c2Neg ≤ (1 / 6 : ℝ) ^ m := by
        dsimp only [c2Neg]
        have h1 : (1 / 3 : ℝ) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m ≤ 1 := by linarith [hm_rat.2]
        calc (1 / 3 : ℝ) * (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m * (1 / 6 : ℝ) ^ m)
            = ((1 / 3 : ℝ) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m) * (1 / 6 : ℝ) ^ m := by ring
          _ ≤ 1 * (1 / 6 : ℝ) ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (1 / 6 : ℝ) ^ m := one_mul _
      have hfac2 : (1 / 6 : ℝ) ^ m ≤ 3 * c2Neg := by
        dsimp only [c2Neg]
        have h1 : (1 : ℝ) ≤ 3 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m := by linarith [hm_rat.1]
        calc (1 / 6 : ℝ) ^ m = 1 * (1 / 6 : ℝ) ^ m := (one_mul _).symm
          _ ≤ (3 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m) * (1 / 6 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 3 * (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m * (1 / 6 : ℝ) ^ m) := by ring
      have h1_le : (1 / 3 : ℝ) * (c2Neg * ∏ i : Fin m, lam₂ (v i)) ≤
          (1 / 6 : ℝ) ^ m * ∏ i : Fin m, lam₂ (v i) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfac1 hp2
      have h2_le : (1 / 6 : ℝ) ^ m * ∏ i : Fin m, lam₂ (v i) ≤
          3 * (c2Neg * ∏ i : Fin m, lam₂ (v i)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfac2 hp2
      exact ⟨by linarith, h2_le⟩
    · have hs1 : 1 ≤ (zeroSet v).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have hsm : (zeroSet v).card ≤ m := (Finset.card_le_univ _).trans (by simp)
      have hp2 : 0 ≤ ∏ i ∈ Finset.univ \ zeroSet v, lam₂ (v i) := Finset.prod_nonneg fun _ _ => hlam₂_nn _
      have hbds := hc2Pos_bds _ hs1 hsm
      simp only [h0, ↓reduceIte]
      rw [abs_mul, abs_of_nonneg (le_trans (by positivity) hbds.1), abs_of_nonneg hp2, ← mul_assoc, ← mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_right (by linarith [hbds.2]) hp2,
        mul_le_mul_of_nonneg_right (by linarith [hbds.1]) hp2⟩
  -- Claim 5.17: Orthogonality of `Ψ₁ + Ψ₂` for `D ≤ m`, `D ≤ c * √r`:
  have hΨ_orth : ∀ D : ℕ, D ≤ m → (D : ℝ) ≤ c * Real.sqrt (r : ℝ) →
      HasOrthGeOn B D (fun v => if v ∈ B then Ψ₁ v + Ψ₂ v else 0) := fun D hDm hDr => by
    have hD_le_D0 : D ≤ D₀ := by
      have : (D : ℝ) < (D₀ : ℝ) :=
        lt_of_le_of_lt (hDr.trans (mul_le_mul_of_nonneg_right hc_le_c1 (by positivity))) hD₀_gt
      exact_mod_cast this.le
    exact thm513_orth_proof hm hDm hD_le_D0 lam₀ lam₁ lam₂ hlam₀_eq hlam₀_sum hlam₂_sum
      hlam₁_supp hlam₂_supp hD₀_orth
  -- Normalize `Λ₀, Λ₁` from `Ψ₁ + Ψ₂`:
  let M : ℝ := (∑ v ∈ B, |Ψ₁ v|) + ∑ v ∈ B, |Ψ₂ v|
  have hM_pos : 0 < M := by
    have h0B : (fun _ : Fin m => (0 : ℕ)) ∈ B := (mem_boxSet _ _).mpr fun _ => Nat.zero_le _
    have hmp0 : mpStarFun (fun _ : Fin m => (0 : ℕ)) = false :=
      decide_eq_false fun h => by have := h ⟨0, hm⟩; simp at this
    have hpos1 := (hΨ_signs _ h0B).2 hmp0
    have h1 : |Ψ₁ (fun _ => 0)| ≤ ∑ v ∈ B, |Ψ₁ v| :=
      Finset.single_le_sum (f := fun v => |Ψ₁ v|) (fun _ _ => abs_nonneg _) h0B
    have h2 : 0 ≤ ∑ v ∈ B, |Ψ₂ v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 0 < |Ψ₁ (fun _ => 0)| := abs_pos.mpr hpos1.1.ne'
    dsimp only [M]; linarith
  let Λ₀ (v : Fin m → ℕ) : ℝ := if v ∈ B then (2 / M) * max (Ψ₁ v + Ψ₂ v) 0 else 0
  let Λ₁ (v : Fin m → ℕ) : ℝ := if v ∈ B then (2 / M) * max (-(Ψ₁ v + Ψ₂ v)) 0 else 0
  have hΛ_sub : ∀ v, Λ₀ v - Λ₁ v = if v ∈ B then (2 / M) * (Ψ₁ v + Ψ₂ v) else 0 := fun v => by
    dsimp only [Λ₀, Λ₁]; split_ifs with hv
    · by_cases h : 0 ≤ Ψ₁ v + Ψ₂ v
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
    · simp
  have hΛ_add : ∀ v ∈ B, (Λ₀ v + Λ₁ v) / 2 = (1 / M) * |Ψ₁ v| + (1 / M) * |Ψ₂ v| := fun v hvB => by
    dsimp only [Λ₀, Λ₁]; simp only [hvB, ↓reduceIte]
    have hsame : |Ψ₁ v + Ψ₂ v| = |Ψ₁ v| + |Ψ₂ v| := by
      cases hmp : mpStarFun v
      · obtain ⟨h1, h2⟩ := (hΨ_signs v hvB).2 hmp
        rw [abs_of_pos (by linarith), abs_of_pos h1, abs_of_pos h2]
      · obtain ⟨h1, h2⟩ := (hΨ_signs v hvB).1 hmp
        rw [abs_of_neg (by linarith), abs_of_neg h1, abs_of_neg h2]; ring
    have hmax : max (Ψ₁ v + Ψ₂ v) 0 + max (-(Ψ₁ v + Ψ₂ v)) 0 = |Ψ₁ v + Ψ₂ v| := by
      by_cases h : 0 ≤ Ψ₁ v + Ψ₂ v
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith), abs_of_neg (not_le.mp h)]; ring
    calc ((2 / M) * max (Ψ₁ v + Ψ₂ v) 0 + (2 / M) * max (-(Ψ₁ v + Ψ₂ v)) 0) / 2
        = (1 / M) * (max (Ψ₁ v + Ψ₂ v) 0 + max (-(Ψ₁ v + Ψ₂ v)) 0) := by ring
      _ = (1 / M) * |Ψ₁ v + Ψ₂ v| := by rw [hmax]
      _ = (1 / M) * |Ψ₁ v| + (1 / M) * |Ψ₂ v| := by rw [hsame]; ring
  have hsum_add : (∑ v ∈ B, Λ₀ v) + (∑ v ∈ B, Λ₁ v) = 2 := by
    have h1 : (∑ v ∈ B, Λ₀ v) + (∑ v ∈ B, Λ₁ v) = 2 * ∑ v ∈ B, (Λ₀ v + Λ₁ v) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, Finset.sum_congr rfl hΛ_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change 2 * ((1 / M) * (∑ v ∈ B, |Ψ₁ v|) + (1 / M) * (∑ v ∈ B, |Ψ₂ v|)) = 2
    have : (1 / M) * (∑ v ∈ B, |Ψ₁ v|) + (1 / M) * (∑ v ∈ B, |Ψ₂ v|) = 1 := by
      rw [← mul_add]; exact one_div_mul_cancel hM_pos.ne'
    rw [this, mul_one]
  have hsum_sub : (∑ v ∈ B, Λ₀ v) - (∑ v ∈ B, Λ₁ v) = 0 := by
    have hC0 : (∑ v ∈ B, (Ψ₁ v + Ψ₂ v)) = 0 := by
      have hq₁_sum : (∑ t ∈ Finset.range (R + 1), q₁ t) = 1 := by
        dsimp only [q₁]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlam₀_sum, hlam₁_sum]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm1]; push_cast; ring
      have hq₂_sum : (∑ t ∈ Finset.range (R + 1), q₂ t) = 1 := by
        dsimp only [q₂]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlam₀_sum, hlam₂_sum]; ring
      have hq₃_sum : (∑ t ∈ Finset.range (R + 1), q₃ t) = 0 := by
        dsimp only [q₃]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlam₀_sum, hlam₂_sum]; ring
      have hq₄_sum : (∑ t ∈ Finset.range (R + 1), q₄ t) = 1 := by
        dsimp only [q₄]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlam₀_sum, hq₂_sum]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm1]; push_cast; ring
      have hprod_B : ∀ f : ℕ → ℝ, (∑ v ∈ B, ∏ i : Fin m, f (v i)) = (∑ t ∈ Finset.range (R + 1), f t) ^ m := fun f => by
        dsimp only [B, boxSet]; rw [piFinset_prod_sum]
        have hIcc : Finset.Icc 0 R = Finset.range (R + 1) := by ext t; simp
        simp_rw [hIcc]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      dsimp only [Ψ₁, Ψ₂]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hprod_B]
      rw [hq₁_sum, hlam₁_sum, hq₂_sum, hq₃_sum, hq₄_sum, one_pow, zero_pow (by omega : m ≠ 0)]
      ring
    have hrew : (∑ v ∈ B, (Λ₀ v - Λ₁ v)) = ∑ v ∈ B, (2 / M) * (Ψ₁ v + Ψ₂ v) :=
      Finset.sum_congr rfl fun v hv => by rw [hΛ_sub v]; simp only [hv, ↓reduceIte]
    rw [← Finset.sum_sub_distrib, hrew, ← Finset.mul_sum, hC0, mul_zero]
  -- Smoothness of `(Λ₀ + Λ₁) / 2` (eq. 5.104):
  have hsm_half : IsLocallySmooth ((m : ℝ) / c) B (fun v => (Λ₀ v + Λ₁ v) / 2) := by
    have hsm_abs := thm513_smooth_half hm (by omega : 1 ≤ R) hc0 hc₁0 hc₁1 hM_pos h25K_le
      lam₀ lam₁ lam₂ Ψ₁ Ψ₂ hlam₀_eq hlam₀_nn hlam₁_nn hlam₂_nn hlam₁_supp hlam₂_supp
      hlam₁_at1 hlam₂_at1 hlam₁_step hlam₂_step hΨ₁_sand hΨ₂_sand
    intro v hv v' hv'
    change |(Λ₀ v + Λ₁ v) / 2| ≤ ((m : ℝ) / c) ^ vecDist v v' * |(Λ₀ v' + Λ₁ v') / 2|
    rw [hΛ_add v hv, hΛ_add v' hv']
    exact hsm_abs v hv v' hv'
  -- Build explicit convex hull representation over `Fin 2 × Finset (Fin m)`:
  let fac (idx : Fin 2 × Finset (Fin m)) (i : Fin m) : ℕ → ℝ :=
    if i ∈ idx.2 then lam₀ else if idx.1 = 0 then lam₁ else lam₂
  let w₀ (idx : Fin 2 × Finset (Fin m)) : ℝ :=
    if idx.2 = ∅ then 0 else (2 / M) * (if idx.1 = 0 then c1Pos idx.2.card else c2Pos idx.2.card)
  let w₁ (idx : Fin 2 × Finset (Fin m)) : ℝ :=
    if idx.2 = ∅ then (2 / M) * (if idx.1 = 0 then c1Neg else c2Neg) else 0
  have hΛ₀_conv : ∀ v ∈ B, Λ₀ v = ∑ idx : Fin 2 × Finset (Fin m), w₀ idx * ∏ i : Fin m, fac idx i (v i) := by
    intro v hvB
    rw [Fintype.sum_prod_type]
    have hterm : ∀ tag : Fin 2, (∑ S : Finset (Fin m), w₀ (tag, S) * ∏ i : Fin m, fac (tag, S) i (v i)) =
        if zeroSet v = ∅ then 0
        else (2 / M) * (if tag = 0 then Ψ₁ v else Ψ₂ v) := fun tag => by
      have hfac_eq : ∀ S : Finset (Fin m),
          (∏ i : Fin m, fac (tag, S) i (v i)) =
            pProd (if tag = 0 then lam₁ else lam₂) S v := fun S => by
        dsimp only [fac, pProd]; exact Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
      simp_rw [hfac_eq]
      have hsp_tag : ∀ t, (if tag = 0 then lam₁ else lam₂) t ≠ 0 ↔ 1 ≤ t ∧ t ≤ R := by
        fin_cases tag <;> simp [hlam₁_supp, hlam₂_supp]
      simp_rw [fun S => hpProd_eq _ S v hsp_tag hvB]
      rw [Finset.sum_eq_single (zeroSet v)
        (fun S _ hSne => by simp [Ne.symm hSne]) (fun h => False.elim (h (Finset.mem_univ _)))]
      simp only [↓reduceIte, w₀]
      by_cases h0 : zeroSet v = ∅
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        fin_cases tag
        · simp [hΨ₁_val v hvB, h0]; ring
        · simp [hΨ₂_val v hvB, h0]; ring
    rw [Finset.sum_congr rfl fun tag _ => hterm tag, Fin.sum_univ_two]
    dsimp only [Λ₀]; simp only [hvB, ↓reduceIte]
    by_cases h0 : zeroSet v = ∅
    · simp only [h0, ↓reduceIte, add_zero]
      have hmp : mpStarFun v = true := (hmp_iff_empty v).mpr h0
      obtain ⟨h1, h2⟩ := (hΨ_signs v hvB).1 hmp
      rw [max_eq_right (by linarith), mul_zero]
    · simp only [h0, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      have hmp : mpStarFun v = false := by
        cases h : mpStarFun v; rfl; exact False.elim (h0 ((hmp_iff_empty v).mp h))
      obtain ⟨h1, h2⟩ := (hΨ_signs v hvB).2 hmp
      rw [max_eq_left (by linarith)]; ring
  have hΛ₁_conv : ∀ v ∈ B, Λ₁ v = ∑ idx : Fin 2 × Finset (Fin m), w₁ idx * ∏ i : Fin m, fac idx i (v i) := by
    intro v hvB
    rw [Fintype.sum_prod_type]
    have hterm : ∀ tag : Fin 2, (∑ S : Finset (Fin m), w₁ (tag, S) * ∏ i : Fin m, fac (tag, S) i (v i)) =
        if zeroSet v = ∅ then (2 / M) * (if tag = 0 then -Ψ₁ v else -Ψ₂ v) else 0 := fun tag => by
      have hfac_eq : ∀ S : Finset (Fin m),
          (∏ i : Fin m, fac (tag, S) i (v i)) = pProd (if tag = 0 then lam₁ else lam₂) S v := fun S => by
        dsimp only [fac, pProd]; exact Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
      simp_rw [hfac_eq]
      have hsp_tag : ∀ t, (if tag = 0 then lam₁ else lam₂) t ≠ 0 ↔ 1 ≤ t ∧ t ≤ R := by
        fin_cases tag <;> simp [hlam₁_supp, hlam₂_supp]
      simp_rw [fun S => hpProd_eq _ S v hsp_tag hvB]
      rw [Finset.sum_eq_single (zeroSet v)
        (fun S _ hSne => by simp [Ne.symm hSne]) (fun h => False.elim (h (Finset.mem_univ _)))]
      simp only [↓reduceIte, w₁]
      by_cases h0 : zeroSet v = ∅
      · simp only [h0, ↓reduceIte, Finset.sdiff_empty]
        fin_cases tag
        · simp [hΨ₁_val v hvB, h0]; ring
        · simp [hΨ₂_val v hvB, h0]; ring
      · simp [h0]
    rw [Finset.sum_congr rfl fun tag _ => hterm tag, Fin.sum_univ_two]
    dsimp only [Λ₁]; simp only [hvB, ↓reduceIte]
    by_cases h0 : zeroSet v = ∅
    · simp only [h0, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      have hmp : mpStarFun v = true := (hmp_iff_empty v).mpr h0
      obtain ⟨h1, h2⟩ := (hΨ_signs v hvB).1 hmp
      rw [max_eq_left (by linarith)]; ring
    · simp only [h0, ↓reduceIte, add_zero]
      have hmp : mpStarFun v = false := by
        cases h : mpStarFun v; rfl; exact False.elim (h0 ((hmp_iff_empty v).mp h))
      obtain ⟨h1, h2⟩ := (hΨ_signs v hvB).2 hmp
      rw [max_eq_right (by linarith), mul_zero]
  have hfac_props : ∀ idx i, (∀ t, 0 ≤ fac idx i t) ∧
      (∑ t ∈ Finset.range (R + 1), fac idx i t) = 1 ∧ (∀ t, fac idx i t ≠ 0 → t ≤ R) ∧
      InSmoothDistDelta 1 (1 / c) 1 (fun u : Fin 1 → ℕ => fac idx i (u 0)) ∧
      ∀ t ≤ R, fac idx i t ≤ (1 / c) * ((2 : ℝ) ^ (-(c / Real.sqrt (r : ℝ)))) ^ t / ((t + 1 : ℕ) : ℝ) ^ 2 := by
    intro idx i
    have hK_le_invc : K ≤ 1 / c := by linarith [h25K_le, hK_ge1]
    have h8_le_invc : 8 / c₁ ^ 2 ≤ 1 / c := by
      have : 8 / c₁ ^ 2 ≤ K := by dsimp only [K]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact this.trans hK_le_invc
    have h1_le_invc : 1 ≤ 1 / c := (one_le_div hc0).mpr hc1.le
    dsimp only [fac]
    by_cases hi : i ∈ idx.2
    · simp only [hi, ↓reduceIte]
      refine ⟨hlam₀_nn, hlam₀_sum, fun t ht => by
        have ht0 : t = 0 := by by_contra h; exact ht (by simp [hlam₀_eq, h])
        omega, ?_, fun t _ => ?_⟩
      · refine ⟨fun _ => 0, fun _ => 0, by simp [vecWeight],
          fun u hu j => by
            have hu0 : u 0 = 0 := by by_contra h; exact hu (by simp [hlam₀_eq, h])
            rw [Fin.eq_zero j, hu0]; simp,
          fun u => hlam₀_nn _, ?_, ?_⟩
        · have hsing : Fintype.piFinset (fun _ : Fin 1 => Finset.Icc 0 (0 + 0)) = {fun _ => 0} := by
            ext u; simp only [Fintype.mem_piFinset, Finset.mem_Icc, add_zero, Finset.mem_singleton]
            exact ⟨fun h => funext fun j => Nat.le_zero.mp (h j).2, fun h j => by rw [h]; simp⟩
          rw [hsing, Finset.sum_singleton, hlam₀_eq]; simp
        · exact isLocallySmooth_1d_of_step h1_le_invc (fun t _ _ => hlam₀_nn t) (fun t h1 h2 => by omega)
      · by_cases ht0 : t = 0
        · subst ht0; rw [hlam₀_eq]; simp only [↓reduceIte, pow_zero, mul_one, zero_add, Nat.cast_one, one_pow, div_one]
          exact h1_le_invc
        · rw [hlam₀_eq]; simp only [ht0, ↓reduceIte]; positivity
    · simp only [hi, ↓reduceIte]
      have hmk : ∀ lam : ℕ → ℝ, (∀ t, 0 ≤ lam t) → (∑ t ∈ Finset.range (R + 1), lam t) = 1 →
          (∀ t, lam t ≠ 0 ↔ 1 ≤ t ∧ t ≤ R) →
          (∀ t, 1 ≤ t → t < R → lam t ≤ (8 / c₁ ^ 2) * lam (t + 1) ∧ lam (t + 1) ≤ (8 / c₁ ^ 2) * lam t) →
          (∀ t ≤ R, lam t ≤ (1 / c) * ((2 : ℝ) ^ (-(c / Real.sqrt (r : ℝ)))) ^ t / ((t + 1 : ℕ) : ℝ) ^ 2) →
          (∀ t, 0 ≤ lam t) ∧ (∑ t ∈ Finset.range (R + 1), lam t) = 1 ∧ (∀ t, lam t ≠ 0 → t ≤ R) ∧
          InSmoothDistDelta 1 (1 / c) 1 (fun u : Fin 1 → ℕ => lam (u 0)) ∧
          ∀ t ≤ R, lam t ≤ (1 / c) * ((2 : ℝ) ^ (-(c / Real.sqrt (r : ℝ)))) ^ t / ((t + 1 : ℕ) : ℝ) ^ 2 := by
        intro lam hnn hsum hsp hst htl
        refine ⟨hnn, hsum, fun t ht => ((hsp t).mp ht).2, ?_, htl⟩
        refine ⟨fun _ => 1, fun _ => R - 1, by simp [vecWeight],
          fun u hu j => by
            have := (hsp (u 0)).mp hu; rw [Fin.eq_zero j]; dsimp only; omega,
          fun u => hnn _, ?_, ?_⟩
        · have hbij : (∑ u ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc 1 (1 + (R - 1))), lam (u 0)) =
              ∑ t ∈ Finset.range (R + 1), lam t := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ R))]
            have hl0 : lam 0 = 0 := by by_contra h; exact absurd ((hsp 0).mp h).1 (by omega)
            rw [hl0, zero_add]
            refine Finset.sum_bij (fun u _ => u 0)
              (fun u hu => by
                have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu 0)
                exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩)
              (fun u₁ _ u₂ _ h => funext fun j => by rw [Fin.eq_zero j]; exact h)
              (fun t ht => ⟨fun _ => t, Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr (by
                have h1 := Finset.mem_erase.mp ht; have h2 := Finset.mem_range.mp h1.2; omega), rfl⟩)
              (fun _ _ => rfl)
          rw [hbij]; exact hsum
        · refine isLocallySmooth_1d_of_step h1_le_invc (fun t _ _ => hnn t) fun t ht1 htR => ?_
          obtain ⟨h1, h2⟩ := hst t ht1 (by omega)
          exact ⟨h1.trans (mul_le_mul_of_nonneg_right h8_le_invc (hnn _)),
            h2.trans (mul_le_mul_of_nonneg_right h8_le_invc (hnn _))⟩
      by_cases htag : idx.1 = 0
      · simp only [htag, ↓reduceIte]; exact hmk lam₁ hlam₁_nn hlam₁_sum hlam₁_supp hlam₁_step hlam₁_tail
      · simp only [htag, ↓reduceIte]; exact hmk lam₂ hlam₂_nn hlam₂_sum hlam₂_supp hlam₂_step hlam₂_tail
  have hprod_sum1 : ∀ idx : Fin 2 × Finset (Fin m),
      (∑ v ∈ B, ∏ i : Fin m, fac idx i (v i)) = 1 := fun idx => by
    dsimp only [B, boxSet]; rw [piFinset_prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [show Finset.Icc 0 R = Finset.range (R + 1) by ext t; simp]
    exact (hfac_props idx i).2.1
  have hΛ₀_sum1 : (∑ v ∈ B, Λ₀ v) = 1 := by linarith
  have hΛ₁_sum1 : (∑ v ∈ B, Λ₁ v) = 1 := by linarith
  have hw₀_sum1 : (∑ idx : Fin 2 × Finset (Fin m), w₀ idx) = 1 := by
    have h1 := hΛ₀_sum1
    rw [Finset.sum_congr rfl hΛ₀_conv] at h1
    rw [Finset.sum_comm] at h1
    simp_rw [← Finset.mul_sum, hprod_sum1, mul_one] at h1
    exact h1
  have hw₁_sum1 : (∑ idx : Fin 2 × Finset (Fin m), w₁ idx) = 1 := by
    have h1 := hΛ₁_sum1
    rw [Finset.sum_congr rfl hΛ₁_conv] at h1
    rw [Finset.sum_comm] at h1
    simp_rw [← Finset.mul_sum, hprod_sum1, mul_one] at h1
    exact h1
  have h2M_pos : 0 < 2 / M := div_pos (by norm_num) hM_pos
  refine ⟨Λ₀, Λ₁,
    fun v => by dsimp only [Λ₀]; split_ifs; exact mul_nonneg h2M_pos.le (le_max_right _ _); rfl,
    fun v => by dsimp only [Λ₁]; split_ifs; exact mul_nonneg h2M_pos.le (le_max_right _ _); rfl,
    fun v => ?_, fun v => ?_, hΛ₀_sum1, hΛ₁_sum1,
    fun D hDm hDr => ?_, hsm_half,
    ⟨w₀, w₁, fac, fun idx => ?_, hw₀_sum1, fun idx => ?_, hw₁_sum1, hΛ₀_conv, hΛ₁_conv, hfac_props⟩⟩
  · constructor
    · intro hne
      have hvB : v ∈ B := by by_contra h; exact hne (by simp [Λ₀, h])
      refine ⟨hvB, fun hmp => hne ?_⟩
      obtain ⟨h1, h2⟩ := (hΨ_signs v hvB).1 hmp
      dsimp only [Λ₀]; simp only [hvB, ↓reduceIte, max_eq_right (by linarith : Ψ₁ v + Ψ₂ v ≤ 0), mul_zero]
    · rintro ⟨hvB, hmp⟩
      have hvB' : v ∈ B := hvB
      have hmpf : mpStarFun v = false := by cases h : mpStarFun v; rfl; exact False.elim (hmp h)
      obtain ⟨h1, h2⟩ := (hΨ_signs v hvB').2 hmpf
      change (if v ∈ B then (2 / M) * max (Ψ₁ v + Ψ₂ v) 0 else 0) ≠ 0
      simp only [hvB', ↓reduceIte, max_eq_left (by linarith : 0 ≤ Ψ₁ v + Ψ₂ v)]
      exact (mul_pos h2M_pos (by linarith)).ne'
  · constructor
    · intro hne
      have hvB : v ∈ B := by by_contra h; exact hne (by simp [Λ₁, h])
      refine ⟨hvB, ?_⟩
      by_contra hmp
      have hmpf : mpStarFun v = false := by cases h : mpStarFun v; rfl; exact False.elim (hmp h)
      obtain ⟨h1, h2⟩ := (hΨ_signs v hvB).2 hmpf
      exact hne (by
        dsimp only [Λ₁]
        simp only [hvB, ↓reduceIte, max_eq_right (by linarith : -(Ψ₁ v + Ψ₂ v) ≤ 0), mul_zero])
    · rintro ⟨hvB, hmp⟩
      have hvB' : v ∈ B := hvB
      obtain ⟨h1, h2⟩ := (hΨ_signs v hvB').1 hmp
      change (if v ∈ B then (2 / M) * max (-(Ψ₁ v + Ψ₂ v)) 0 else 0) ≠ 0
      simp only [hvB', ↓reduceIte, max_eq_left (by linarith : 0 ≤ -(Ψ₁ v + Ψ₂ v))]
      exact (mul_pos h2M_pos (by linarith)).ne'
  · have hO := hΨ_orth D hDm hDr
    refine ⟨fun v hv => by
      by_contra h
      have hnv : v ∉ B := h
      exact hv (by dsimp only; rw [hΛ_sub v]; simp only [hnv, ↓reduceIte]), fun P hP => ?_⟩
    dsimp only [innerPolyOn]
    have hrew : (∑ x ∈ B, (Λ₀ x - Λ₁ x) * MvPolynomial.eval (fun i => (x i : ℝ)) P) =
        (2 / M) * innerPolyOn B (fun v => if v ∈ B then Ψ₁ v + Ψ₂ v else 0) P := by
      dsimp only [innerPolyOn]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => by rw [hΛ_sub x]; simp only [hx, ↓reduceIte]; ring
    rw [hrew, hO.2 P hP, mul_zero]
  · dsimp only [w₀]; split_ifs with h0 htag
    · rfl
    · have hs1 : 1 ≤ idx.2.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      dsimp only [c1Pos]; simp only [show idx.2.card ≠ 0 by omega, ↓reduceIte]
      exact mul_nonneg h2M_pos.le (mul_nonneg (pow_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) _)
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _))
    · have hs1 : 1 ≤ idx.2.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have hsm : idx.2.card ≤ m := (Finset.card_le_univ _).trans (by simp)
      have hlo : (0 : ℝ) ≤ (1 / 3 : ℝ) * ((5 / 6 : ℝ) ^ idx.2.card * (1 / 6 : ℝ) ^ (m - idx.2.card)) :=
        mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
      exact mul_nonneg h2M_pos.le (le_trans hlo (hc2Pos_bds _ hs1 hsm).1)
  · dsimp only [w₁]; split_ifs with h0 htag
    · exact mul_nonneg h2M_pos.le (by linarith [hc1Neg_pos.1])
    · exact mul_nonneg h2M_pos.le hc2Neg_pos.le
    · rfl

end PNP.SW19LocalSmoothnessWeightTransferCore
