/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.SV21ProbDegreeAndSensitivityORCore
import PNP.SV21CramerCountingAndPseudoAddrCore

/-!
# Probabilistic Degree of Truly `n`-Variate Boolean Functions: Main Lower and Upper Bounds (SV21)
Formalizes Sections 3.2–3.3 (`Lemma 16`, `Remark 8`, `Theorem 4`, conditional `Corollary 6`) and
Section 4 (`[SV21-E5]` repaired Hadamard-addressed function for all `n ≥ 10`, unconditional
`Corollary 7` via Tarui's `OR` polynomial, and conditional `Theorem 5`) of Srikanth Srinivasan and
S. Venkitesh, *"On the Probabilistic Degree of an `n`-variate Boolean Function"*, *APPROX/RANDOM
2021*, LIPIcs Vol. 207, pp. 42:1–42:18 (`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2021.42`;
`arXiv:2107.03171v1`, `https://doi.org/10.48550/arXiv.2107.03171`).
-/
set_option autoImplicit false
namespace PNP.SV21TrulyNVariateProbDegreeTheorem
open scoped BigOperators
open Finset PNP.FiniteSearch PNP.BBCMWQuantumQueryPolyCore PNP.BBCMWBlockSensitivityDegreeCore
open PNP.SpectralSensitivityAdv1EquivCore PNP.DeterministicQueryLiftingCore
open PNP.SV21ProbDegreeAndSensitivityORCore PNP.SV21CramerCountingAndPseudoAddrCore

/-! ## Section 1: `Lemma 16`, Sensitivity Tradeoff, `Remark 8`, `Theorem 4`, and `Corollary 6` -/
/-- **`Lemma 16` (`SV21` Section 3.2):** large `n` vs `maxSens f` yields `D < pdeg_{1/10}(f) ≤ 41 pdeg(f)`. -/
theorem sv21_lem16_small_sens_pdeg_lower {n : ℕ} (hn : 1 ≤ n) {f : Assignment n → Bool} (hf : TrulyNVariate f)
    (D : ℕ) (hN : 5 * maxSens f ^ 6 * max 14 (100 * (10 * maxSens f ^ 12 + 1) ^ (3 * D)) ≤ n) :
    D < pdegEps f (1 / 10) ∧ D < 41 * pdeg f := by
  let s := maxSens f; let d := s ^ 6; have hd1 : 1 ≤ d := Nat.one_le_pow 6 s (one_le_maxSens_of_trulyNVariate hn hf)
  obtain ⟨t, _, _, ν, -, -, -, h5dt, hpseudo⟩ :=
    sv21_claim19_pseudoAddressing_of_dtDepth hn hd1 hf (sv21_thm13_hasDTDepth_maxSens_pow6 f)
  have hr_eq : 10 * d ^ 2 = 10 * s ^ 12 := by dsimp only [d]; ring
  let M₀ := max 14 (100 * (10 * d ^ 2 + 1) ^ (3 * D))
  have ht_ge : M₀ ≤ t := Nat.le_of_lt
    (Nat.lt_of_mul_lt_mul_left ((by simpa only [d, s, M₀, hr_eq] using hN : 5 * d * M₀ ≤ n).trans_lt h5dt))
  obtain ⟨h10_g, _⟩ := (sv21_claim20_pseudoAddressing_pdeg_lower hpseudo).2 D ht_ge
  have h10_f : D < pdegEps f (1 / 10) := lt_of_lt_of_le h10_g (sv21_fact9_2_project f ν (by norm_num))
  exact ⟨h10_f, lt_of_lt_of_le h10_f (sv21_fact9_3_one_tenth_le_41_pdeg f)⟩
/-- Every truly `n`-variate Boolean function with `n ≥ 1` has `1 ≤ pdeg f`. -/
theorem one_le_pdeg_of_trulyNVariate {n : ℕ} (hn : 1 ≤ n) {f : Assignment n → Bool} (hf : TrulyNVariate f) :
    1 ≤ pdeg f := by
  by_contra hlt; have h0 : pdeg f = 0 := by omega
  obtain ⟨P, hPd, hPc⟩ := hasProbDeg_pdegEps f (ε := 1 / 3) (by norm_num)
  obtain ⟨a, ha⟩ := hf ⟨0, hn⟩; let b := flipBit a ⟨0, hn⟩
  have hconst : ∀ (ω : Fin P.supp) (x : Assignment n), (P.poly ω).eval x = (P.poly ω).coeff ∅ := fun ω x => by
    unfold MLPoly.eval MLPoly.evalR
    rw [Finset.sum_eq_single ∅ (fun S _ hS => by
      have hcard : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      rw [MLPoly.degLe_mono (P.deg_le ω) (by unfold pdeg at h0; omega : P.degBound ≤ 0) S hcard, zero_mul])
      (fun h => (h (mem_univ _)).elim)]; simp
  have hbv_ne : bitVal ℝ (f b) ≠ bitVal ℝ (f a) := by cases h1 : f b <;> cases h2 : f a <;> simp_all [bitVal, b]
  have hsum1 : (1 : ℝ) ≤ P.errProb f a + P.errProb f b := by
    rw [← P.sum_weight]; unfold ProbPoly.errProb; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_; rw [hconst ω a, hconst ω b]
    by_cases h : (P.poly ω).coeff ∅ = bitVal ℝ (f a)
    · rw [ite_eq_right (not_not.mpr h), ite_eq_left (fun h' => hbv_ne (h'.symm.trans h)), zero_add]
    · rw [ite_eq_left h]; have := P.weight_nonneg ω; split_ifs <;> linarith
  linarith only [hsum1, hPc a, hPc b]
private theorem eval_eq_of_dtDepth_zero {n : ℕ} : ∀ {T : QueryDT n Bool},
    dtDepth T = 0 → ∀ x y : Assignment n, T.eval x = T.eval y
  | .leaf _, _, _, _ => rfl | .branch _ _, h, _, _ => by simp [dtDepth] at h
/-- Every truly `n`-variate Boolean function with `n ≥ 2` has sensitivity `2 ≤ maxSens f`. -/
theorem two_le_maxSens_of_trulyNVariate {n : ℕ} (hn : 2 ≤ n) {f : Assignment n → Bool} (hf : TrulyNVariate f) :
    2 ≤ maxSens f := by
  have h1 : 1 ≤ maxSens f := one_le_maxSens_of_trulyNVariate (by omega) hf
  by_contra hlt; have hs1 : maxSens f = 1 := by omega
  obtain ⟨T, hTd, hTf⟩ := sv21_thm13_hasDTDepth_maxSens_pow6 f; rw [hs1, one_pow] at hTd
  cases T with
  | leaf v => obtain ⟨a, ha⟩ := hf ⟨0, by omega⟩; exact ha (by rw [← hTf, ← hTf]; rfl)
  | branch q k =>
    simp only [dtDepth] at hTd
    have hk0 : ∀ b, dtDepth (k b) = 0 := fun b => by
      have : dtDepth (k b) ≤ max (dtDepth (k false)) (dtDepth (k true)) := by
        cases b <;> [exact le_max_left _ _; exact le_max_right _ _]
      omega
    let i : Fin n := if q.val = 0 then ⟨1, hn⟩ else ⟨0, by omega⟩
    have hiq : q ≠ i := fun h => by
      have hv := congrArg Fin.val h; dsimp only [i] at hv; by_cases hq0 : q.val = 0 <;> simp [hq0] at hv
    obtain ⟨a, ha⟩ := hf i; refine ha ?_
    rw [← hTf, ← hTf]; simp only [PNP.QueryTFNP.QueryDT.eval, flipBit_ne_coord a hiq]
    exact eval_eq_of_dtDepth_zero (hk0 (a q)) _ _
/-- Maximum sensitivity is achieved at some input and never exceeds `n`. -/
theorem exists_sensAt_eq_maxSens_and_le_n {n : ℕ} (f : Assignment n → Bool) :
    (∃ a : Assignment n, maxSens f = sensAt f a) ∧ maxSens f ≤ n := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' (univ_nonempty : (univ : Finset (Assignment n)).Nonempty)
    (fun x : Assignment n => sensAt f x)
  exact ⟨⟨a, ha⟩, Finset.sup'_le _ _ fun x _ => (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)⟩
/-- Clean exponential form of `Lemma 16`: for `n ≥ 2` and truly `n`-variate `f`, `n < (maxSens f)^{1984 pdeg f}`. -/
theorem sv21_lem16_exp_upper_n {n : ℕ} (hn : 2 ≤ n) {f : Assignment n → Bool} (hf : TrulyNVariate f) :
    n < maxSens f ^ (1984 * pdeg f) := by
  by_contra hge; push Not at hge; let s := maxSens f; let D := 41 * pdeg f
  have hs2 : 2 ≤ s := two_le_maxSens_of_trulyNVariate hn hf
  have hp1 : 1 ≤ pdeg f := one_le_pdeg_of_trulyNVariate (by omega) hf
  have hs3 : 5 ≤ s ^ 3 := (by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hs2 3)
  have hs4 : 11 ≤ s ^ 4 := (by decide : 11 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hs2 4)
  have hs7 : 100 ≤ s ^ 7 := (by decide : 100 ≤ 2 ^ 7).trans (Nat.pow_le_pow_left hs2 7)
  have h12 : 10 * s ^ 12 + 1 ≤ s ^ 16 := by
    have h1 : 1 ≤ s ^ 12 := Nat.one_le_pow 12 s (by omega)
    have h2 : 11 * s ^ 12 ≤ s ^ 16 := (Nat.mul_le_mul_right _ hs4).trans_eq (by rw [← pow_add])
    omega
  have h3D : (10 * s ^ 12 + 1) ^ (3 * D) ≤ s ^ (48 * D) :=
    (Nat.pow_le_pow_left h12 (3 * D)).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have hmax : max 14 (100 * (10 * s ^ 12 + 1) ^ (3 * D)) ≤ s ^ 7 * s ^ (48 * D) := by
    have h1 : 1 ≤ (10 * s ^ 12 + 1) ^ (3 * D) := Nat.one_le_pow _ _ (by omega)
    rw [max_eq_right (by omega)]; exact Nat.mul_le_mul hs7 h3D
  have hprod : 5 * s ^ 6 * max 14 (100 * (10 * s ^ 12 + 1) ^ (3 * D)) ≤ s ^ (1984 * pdeg f) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hs3) hmax).trans
      ((by simp only [← pow_add]; congr 1; ring : s ^ 3 * s ^ 6 * (s ^ 7 * s ^ (48 * D)) = s ^ (16 + 48 * D)).trans_le
        (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)))
  exact Nat.lt_irrefl D ((sv21_lem16_small_sens_pdeg_lower (by omega) hf D (hprod.trans hge)).2)
/-- Elementary real inequality `Real.log u ≤ u ^ β / β` for all `u ≥ 1` and `β > 0`. -/
theorem log_le_rpow_div {u β : ℝ} (hu : 1 ≤ u) (hβ : 0 < β) : Real.log u ≤ u ^ β / β := by
  have hu0 : 0 < u := by linarith
  have hexp := Real.add_one_le_exp (Real.log (u ^ β))
  rw [Real.exp_log (Real.rpow_pos_of_pos hu0 β), Real.log_rpow hu0] at hexp
  rw [le_div_iff₀ hβ, mul_comm]; linarith only [hexp]
private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [div_lt_iff₀ (by norm_num), ← Real.exp_lt_exp,
    show Real.log 2 * 2 = Real.log ((2 : ℝ) ^ 2) by rw [Real.log_pow]; ring,
    Real.exp_log (by norm_num)]; exact Real.exp_one_lt_d9.trans (by norm_num)
private theorem nat_log2_le_two_real_log {m : ℕ} (hm : 1 ≤ m) : (Nat.log 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have hpow : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) hpow; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  nlinarith [half_lt_log_two, show (0 : ℝ) ≤ (Nat.log 2 m : ℝ) by positivity]
private theorem nat_clog2_le_log2_succ (m : ℕ) : Nat.clog 2 m ≤ Nat.log 2 m + 1 :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) m).le
private theorem two_le_real_log_of_ge16 {n : ℕ} (hn : 16 ≤ n) : (2 : ℝ) ≤ Real.log (n : ℝ) := by
  have hl := Real.log_le_log (by norm_num) (show (16 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow] at hl; norm_num at hl; linarith only [hl, half_lt_log_two]
private theorem lt_real_log_of_ceil_exp_lt {X : ℝ} {n : ℕ} (hn : Nat.ceil (Real.exp X) + 1 ≤ n) :
    X < Real.log (n : ℝ) := by
  have h1 : (Nat.ceil (Real.exp X) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos X) (by linarith only [h1, Nat.le_ceil (Real.exp X)])
private theorem le_rpow_of_rpow_inv_le {K u α : ℝ} (hK : 0 < K) (hα : 0 < α) (h : K ^ (1 / α) ≤ u) : K ≤ u ^ α := by
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) h hα.le
  rwa [← Real.rpow_mul hK.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hr
/-- **`Lemma 14` + `Lemma 16` Real Tradeoff (`n ≥ 16`)**: `log n ≤ 1984 pdeg(f) log s` and `pdeg(OR_s)` bound. -/
theorem sv21_real_sens_tradeoff {n : ℕ} (hn : 16 ≤ n) {f : Assignment n → Bool} (hf : TrulyNVariate f) :
    Real.log (n : ℝ) ≤ 1984 * (pdeg f : ℝ) * Real.log (maxSens f : ℝ) ∧
    (pdeg (orFn (maxSens f)) : ℝ) ≤ 150000 * (Real.log (Real.log (n : ℝ))) ^ 2 * (pdeg f : ℝ) := by
  let s := maxSens f; have hs2 : 2 ≤ s := two_le_maxSens_of_trulyNVariate (by omega) hf
  obtain ⟨⟨a, hsa⟩, hs_le_n⟩ := exists_sensAt_eq_maxSens_and_le_n f; refine ⟨?_, ?_⟩
  · have hexp : (n : ℝ) < ((s ^ (1984 * pdeg f) : ℕ) : ℝ) := by exact_mod_cast sv21_lem16_exp_upper_n (by omega) hf
    have hlog := (Real.log_lt_log (by positivity) hexp).le
    rw [Nat.cast_pow, Real.log_pow] at hlog; push_cast at hlog; linarith only [hlog]
  · let ℓ := 13 * (Nat.clog 2 s + 1)
    have hlog_n_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := two_le_real_log_of_ge16 hn
    have hll_ge_half : (1 / 2 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
      half_lt_log_two.le.trans (Real.log_le_log (by norm_num) hlog_n_ge2)
    have hlog2_s_pos : 1 ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by decide) (by simpa using hs2)
    have h10ℓ_le : 10 * ℓ ≤ 390 * Nat.log 2 n := by
      have hc := nat_clog2_le_log2_succ s; have hls := @Nat.log_mono_right 2 s n hs_le_n; dsimp only [ℓ]; omega
    have h10ℓ_r : ((10 * ℓ : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ 11 := by
      have h1 : ((10 * ℓ : ℕ) : ℝ) ≤ 390 * (Nat.log 2 n : ℝ) := by exact_mod_cast h10ℓ_le
      have h2 : 390 * (Nat.log 2 n : ℝ) ≤ 780 * Real.log (n : ℝ) := by
        linarith only [nat_log2_le_two_real_log (show 1 ≤ n by omega)]
      have h3 : (780 : ℝ) ≤ (Real.log (n : ℝ)) ^ 10 :=
        (by norm_num : (780 : ℝ) ≤ 2 ^ 10).trans (pow_le_pow_left₀ (by norm_num) hlog_n_ge2 10)
      exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_right h3 (by linarith only [hlog_n_ge2])).trans_eq (by ring))
    have hlog_10ℓ : Real.log ((10 * ℓ : ℕ) : ℝ) ≤ 11 * Real.log (Real.log (n : ℝ)) :=
      (Real.log_le_log (by exact_mod_cast (show 0 < 10 * ℓ by dsimp only [ℓ]; omega)) h10ℓ_r).trans_eq
        (by rw [Real.log_pow]; ring)
    have hle10 : (Nat.log 2 (10 * ℓ) : ℝ) ≤ 2 * Real.log ((10 * ℓ : ℕ) : ℝ) :=
      nat_log2_le_two_real_log (show 1 ≤ 10 * ℓ by dsimp only [ℓ]; omega)
    have hf1 : ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) ≤ 24 * Real.log (Real.log (n : ℝ)) := by
      have h1 : (Nat.log 2 ℓ : ℝ) ≤ (Nat.log 2 (10 * ℓ) : ℝ) := by
        exact_mod_cast @Nat.log_mono_right 2 ℓ (10 * ℓ) (by omega)
      push_cast; linarith only [h1, hle10, hlog_10ℓ, hll_ge_half]
    have hf2 : ((12 * Nat.clog 2 (10 * ℓ) + 1 : ℕ) : ℝ) ≤ 312 * Real.log (Real.log (n : ℝ)) := by
      have hcR : (Nat.clog 2 (10 * ℓ) : ℝ) ≤ (Nat.log 2 (10 * ℓ) : ℝ) + 1 := by
        exact_mod_cast nat_clog2_le_log2_succ (10 * ℓ)
      push_cast; linarith only [hcR, hle10, hlog_10ℓ, hll_ge_half]
    have h14R : (pdeg (orFn s) : ℝ) ≤
        18 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * ((12 * Nat.clog 2 (10 * ℓ) + 1 : ℕ) : ℝ) * (pdeg f : ℝ) := by
      exact_mod_cast sv21_lem14_or_pdeg_le_sens f ⟨a, hsa.le⟩
    have hm := mul_le_mul hf1 hf2 (by positivity) (by linarith only [hll_ge_half])
    refine h14R.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith only [hm, show (0 : ℝ) ≤ (Real.log (Real.log (n : ℝ))) ^ 2 by positivity]
/-- **`Remark 8` Lower Bound (`SV21` Section 1.2):** `pdeg(OR_m) ≥ C₀ (log m)^c` implies
`pdeg(f) ≥ C₁ (log n)^{c/(c+1)} / (log log n)^2` for all large truly `n`-variate `f`. -/
theorem sv21_remark8_loglog_lower {c C₀ : ℝ} (hc : 0 < c) (hC₀ : 0 < C₀) {M₀ : ℕ}
    (hor : ∀ m ≥ M₀, C₀ * (Real.log (m : ℝ)) ^ c ≤ (pdeg (orFn m) : ℝ)) :
    ∃ (C₁ : ℝ) (N₀ : ℕ), 0 < C₁ ∧ ∀ n ≥ N₀, ∀ f : Assignment n → Bool, TrulyNVariate f →
      C₁ * (Real.log (n : ℝ)) ^ (c / (c + 1)) / (Real.log (Real.log (n : ℝ))) ^ 2 ≤ (pdeg f : ℝ) := by
  let C₁ : ℝ := min (1 / 1984) (C₀ / 150000); have hC₁ : 0 < C₁ := lt_min (by norm_num) (by positivity)
  let B : ℝ := max 3 (Real.log ((M₀ + 2 : ℕ) : ℝ))
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C₁, max 20 (Nat.ceil (Real.exp (B ^ (c + 1))) + 1), hC₁, fun n hn f hf => ?_⟩
  have hn16 : 16 ≤ n := (by decide : 16 ≤ 20).trans ((le_max_left _ _).trans hn)
  obtain ⟨hlow, hhigh⟩ := sv21_real_sens_tradeoff hn16 hf
  have hlogn_gt : B ^ (c + 1) < Real.log (n : ℝ) := lt_real_log_of_ceil_exp_lt ((le_max_right _ _).trans hn)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans (Real.rpow_pos_of_pos hB_pos _) hlogn_gt
  have hth_gt_B : B < (Real.log (n : ℝ)) ^ (1 / (c + 1)) := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hB_pos.le _) hlogn_gt (show (0 : ℝ) < 1 / (c + 1) by positivity)
    rwa [← Real.rpow_mul hB_pos.le, mul_one_div_cancel (by linarith only [hc]), Real.rpow_one] at h1
  have hlogn_ge3 : 3 ≤ Real.log (n : ℝ) := by
    have h1 : (3 : ℝ) ^ (c + 1) ≤ B ^ (c + 1) := Real.rpow_le_rpow (by norm_num) (le_max_left _ _) (by linarith)
    have h3 := (Real.rpow_one (3 : ℝ)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (show (1 : ℝ) ≤ c + 1 by linarith))
    linarith only [h1, h3, hlogn_gt]
  have hll_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.le.trans (by linarith only [hlogn_ge3]))
  let s := maxSens f; let T := (Real.log (n : ℝ)) ^ (1 / (c + 1))
  by_cases hcase : Real.log (s : ℝ) ≤ T
  · have hT_pos : 0 < T := Real.rpow_pos_of_pos hlogn_pos _
    have h1 : Real.log (n : ℝ) ≤ 1984 * (pdeg f : ℝ) * T := hlow.trans (mul_le_mul_of_nonneg_left hcase (by positivity))
    have hpow_split : Real.log (n : ℝ) / T = (Real.log (n : ℝ)) ^ (c / (c + 1)) := by
      conv_lhs => rw [← Real.rpow_one (Real.log (n : ℝ))]
      rw [← Real.rpow_sub hlogn_pos, show 1 - 1 / (c + 1) = c / (c + 1) by field_simp; ring]
    have h2 : (1 / 1984) * (Real.log (n : ℝ)) ^ (c / (c + 1)) ≤ (pdeg f : ℝ) := by
      rw [← hpow_split]; rw [← div_le_iff₀ hT_pos] at h1; linarith only [h1]
    exact (div_le_self (by positivity) (by nlinarith [hll_ge1])).trans
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h2)
  · push Not at hcase
    have hs_ge_M0 : M₀ ≤ s := by
      have hlogM : Real.log ((M₀ + 2 : ℕ) : ℝ) < Real.log (s : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) (lt_trans hth_gt_B hcase)
      have hs2 := two_le_maxSens_of_trulyNVariate (by omega) hf
      have hltN : M₀ + 2 < s := by
        exact_mod_cast (Real.log_lt_log_iff (by positivity) (by exact_mod_cast (show 0 < s by omega))).mp hlogM
      omega
    have hor_T : C₀ * (Real.log (n : ℝ)) ^ (c / (c + 1)) ≤ (pdeg (orFn s) : ℝ) := by
      have hTc : T ^ c = (Real.log (n : ℝ)) ^ (c / (c + 1)) := by
        dsimp only [T]; rw [← Real.rpow_mul hlogn_pos.le, one_div_mul_eq_div]
      rw [← hTc]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hcase.le hc.le) hC₀.le).trans (hor s hs_ge_M0)
    have hcomb := hor_T.trans hhigh
    rw [div_le_iff₀ (show 0 < (Real.log (Real.log (n : ℝ))) ^ 2 by positivity)]
    have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 1984) (C₀ / 150000))
      (show 0 ≤ (Real.log (n : ℝ)) ^ (c / (c + 1)) by positivity)
    dsimp only [C₁]; linarith only [hcomb, hmul]
/-- **`Theorem 4` (`SV21` Section 3.3):** `pdeg(OR_m) ≥ (log m)^{c-o(1)}` implies `pdeg(f) ≥ (log n)^{c/(c+1)-o(1)}`. -/
theorem sv21_thm4_conditional_pdeg_lower {c : ℝ} (hc : 0 < c)
    (hor : ∀ δ > 0, ∃ M₀ : ℕ, ∀ m ≥ M₀, (Real.log (m : ℝ)) ^ (c - δ) ≤ (pdeg (orFn m) : ℝ)) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ f : Assignment n → Bool, TrulyNVariate f →
      (Real.log (n : ℝ)) ^ (c / (c + 1) - ε) ≤ (pdeg f : ℝ) := by
  intro ε hε; by_cases hce : c / (c + 1) ≤ ε
  · refine ⟨3, fun n hn f hf => ?_⟩
    have hlog1 : 1 ≤ Real.log (n : ℝ) := by
      have h3 : Real.exp 1 ≤ (n : ℝ) :=
        (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))).trans (by exact_mod_cast (show 3 ≤ n from hn))
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
    have hrle1 : (Real.log (n : ℝ)) ^ (c / (c + 1) - ε) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hlog1 (show c / (c + 1) - ε ≤ 0 by linarith only [hce])).trans_eq
        (Real.rpow_zero _)
    exact hrle1.trans (by exact_mod_cast one_le_pdeg_of_trulyNVariate (by omega) hf)
  · push Not at hce; let δ : ℝ := min (c / 2) (ε / 2); have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨M₀, hM₀⟩ := hor δ hδ; let c' : ℝ := c - δ
    have hc' : 0 < c' := by have : δ ≤ c / 2 := min_le_left _ _; dsimp only [c']; linarith
    obtain ⟨C₁, N₁, hC₁, hR8⟩ := sv21_remark8_loglog_lower hc' (C₀ := 1) (by norm_num)
      (M₀ := M₀) (fun m hm => by simpa [one_mul, c'] using hM₀ m hm)
    let K : ℝ := (8 / ε) ^ 2 / C₁; have hK_pos : 0 < K := by positivity
    refine ⟨max N₁ (Nat.ceil (Real.exp (max 3 (K ^ (4 / ε)))) + 1), fun n hn f hf => ?_⟩
    have h8 := hR8 n ((le_max_left _ _).trans hn) f hf
    have hlog_gt : max 3 (K ^ (4 / ε)) < Real.log (n : ℝ) := lt_real_log_of_ceil_exp_lt ((le_max_right _ _).trans hn)
    have hlog_ge3 : 3 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog_gt.le
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith only [hlog_ge3]
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith only [hlog_ge3])
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ (8 / ε) * (Real.log (n : ℝ)) ^ (ε / 8) :=
      (log_le_rpow_div hlog_ge1 (show 0 < ε / 8 by positivity)).trans_eq (by ring)
    have hll_sq : (Real.log (Real.log (n : ℝ))) ^ 2 ≤ (8 / ε) ^ 2 * (Real.log (n : ℝ)) ^ (ε / 4) := by
      calc (Real.log (Real.log (n : ℝ))) ^ 2
          ≤ ((8 / ε) * (Real.log (n : ℝ)) ^ (ε / 8)) * ((8 / ε) * (Real.log (n : ℝ)) ^ (ε / 8)) := by
            rw [sq]; exact mul_self_le_mul_self hll_pos.le hll_le
        _ = (8 / ε) ^ 2 * ((Real.log (n : ℝ)) ^ (ε / 8) * (Real.log (n : ℝ)) ^ (ε / 8)) := by ring
        _ = (8 / ε) ^ 2 * (Real.log (n : ℝ)) ^ (ε / 4) := by
            rw [← Real.rpow_add (by linarith only [hlog_ge1])]; congr 2; ring
    have hK_le : K ≤ (Real.log (n : ℝ)) ^ (ε / 4) := le_rpow_of_rpow_inv_le hK_pos (by positivity)
      (by simpa [one_div_div] using ((le_max_right _ _).trans hlog_gt.le))
    have habsorb : (Real.log (Real.log (n : ℝ))) ^ 2 ≤ C₁ * (Real.log (n : ℝ)) ^ (ε / 2) := by
      have hC1K : (8 / ε) ^ 2 = C₁ * K := by dsimp only [K]; field_simp [hC₁.ne']
      calc (Real.log (Real.log (n : ℝ))) ^ 2 ≤ C₁ * K * (Real.log (n : ℝ)) ^ (ε / 4) := by rwa [← hC1K]
        _ ≤ C₁ * (Real.log (n : ℝ)) ^ (ε / 4) * (Real.log (n : ℝ)) ^ (ε / 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le hC₁.le) (by positivity)
        _ = C₁ * (Real.log (n : ℝ)) ^ (ε / 2) := by
            rw [mul_assoc, ← Real.rpow_add (by linarith only [hlog_ge1])]; congr 2; ring
    have hexp_ge : c / (c + 1) - ε / 2 ≤ c' / (c' + 1) := by
      have hdiff : c / (c + 1) - c' / (c' + 1) = δ / ((c + 1) * (c' + 1)) := by
        dsimp only [c']; field_simp [show c + 1 ≠ 0 by linarith, show c - δ + 1 ≠ 0 by linarith]; ring
      have hle_δ : δ / ((c + 1) * (c' + 1)) ≤ δ := div_le_self hδ.le (by nlinarith [hc, hc'])
      linarith only [hdiff, hle_δ, show δ ≤ ε / 2 from min_le_right _ _]
    have hrpow_ge := Real.rpow_le_rpow_of_exponent_le hlog_ge1 hexp_ge
    refine (?_ : (Real.log (n : ℝ)) ^ (c / (c + 1) - ε) ≤ _).trans h8; rw [le_div_iff₀ (by positivity)]
    calc (Real.log (n : ℝ)) ^ (c / (c + 1) - ε) * (Real.log (Real.log (n : ℝ))) ^ 2
        ≤ (Real.log (n : ℝ)) ^ (c / (c + 1) - ε) * (C₁ * (Real.log (n : ℝ)) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left habsorb (by positivity)
      _ = C₁ * ((Real.log (n : ℝ)) ^ (c / (c + 1) - ε) * (Real.log (n : ℝ)) ^ (ε / 2)) := by ring
      _ = C₁ * (Real.log (n : ℝ)) ^ (c / (c + 1) - ε / 2) := by
          rw [← Real.rpow_add (by linarith only [hlog_ge1])]; congr 2; ring
      _ ≤ C₁ * (Real.log (n : ℝ)) ^ (c' / (c' + 1)) := mul_le_mul_of_nonneg_left hrpow_ge hC₁.le
/-- **`Corollary 6` (`SV21` Section 1.2):** `Theorem 4` at `c = 1/2` gives `pdeg(f) ≥ (log n)^{1/3 - ε}` eventually. -/
theorem sv21_cor6_conditional_one_third_lower
    (hor : ∀ δ > 0, ∃ M₀ : ℕ, ∀ m ≥ M₀, (Real.log (m : ℝ)) ^ ((1 : ℝ) / 2 - δ) ≤ (pdeg (orFn m) : ℝ)) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ f : Assignment n → Bool, TrulyNVariate f →
      (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3 - ε) ≤ (pdeg f : ℝ) := by
  intro ε hε; obtain ⟨N₀, hN₀⟩ := sv21_thm4_conditional_pdeg_lower (c := 1 / 2) (by norm_num) hor ε hε
  refine ⟨N₀, fun n hn f hf => ?_⟩
  rw [show (1 : ℝ) / 3 - ε = ((1 : ℝ) / 2) / ((1 : ℝ) / 2 + 1) - ε by ring]; exact hN₀ n hn f hf

/-! ## Section 2: `Section 4` Hadamard-Addressed Function (`[SV21-E5]` Repaired, `t ≥ 2`, `S_T`) -/
/-- Integer `±1` encoding (`+1` for `false`, `-1` for `true`). -/
def pm1Sign (b : Bool) : ℤ := if b then -1 else 1
/-- Real `±1` encoding `1 - 2 * bitVal ℝ b` (`+1` for `false`, `-1` for `true`). -/
def pm1Bit (b : Bool) : ℝ := 1 - 2 * bitVal ℝ b
private theorem pm1Bit_eq_sign (b : Bool) : pm1Bit b = (pm1Sign b : ℝ) := by
  cases b <;> norm_num [pm1Bit, pm1Sign, bitVal]
private theorem pm1Bit_xor (a b : Bool) : pm1Bit (xor a b) = pm1Bit a * pm1Bit b := by
  cases a <;> cases b <;> norm_num [pm1Bit, bitVal]
private theorem pm1Bit_inj {a b : Bool} (h : pm1Bit a = pm1Bit b) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; norm_num [pm1Bit, bitVal] at h)
/-- Coordinatewise `𝔽_2`-addition (`xor`) on `Assignment t`. -/
def gf2Xor {t : ℕ} (α β : Assignment t) : Assignment t := fun k => xor (α k) (β k)
/-- Computable integer `±1` character `(-1)^{⟨u, α⟩}` on `Assignment t`. -/
def hadamardSign {t : ℕ} (u α : Assignment t) : ℤ := ∏ k : Fin t, pm1Sign (u k && α k)
/-- Real `±1` character `(-1)^{⟨u, α⟩}` on `Assignment t`. -/
def hadamardChar {t : ℕ} (u α : Assignment t) : ℝ := (hadamardSign u α : ℝ)
/-- Computable Boolean Hadamard codeword `h_u : Assignment t → Bool` (`⟨u, α⟩ mod 2`). -/
def hadamardWord {t : ℕ} (u α : Assignment t) : Bool := decide (hadamardSign u α = -1)
/-- Flip a single entry `α₀` of a Boolean truth table `g : Assignment t → Bool`. -/
def flipTruthBit {t : ℕ} (g : Assignment t → Bool) (α₀ : Assignment t) : Assignment t → Bool :=
  Function.update g α₀ (!g α₀)
/-- `𝔽_2`-linearity predicate `g(α ⊕ β) = g(α) ⊕ g(β)` characterizing Hadamard codewords `H`. -/
def IsLinearGF2 {t : ℕ} (g : Assignment t → Bool) : Prop := ∀ α β : Assignment t, g (gf2Xor α β) = xor (g α) (g β)
/-- Direct `𝔽_2`-linear decoder `u_k = g(e_k)`. -/
def decodeLinear {t : ℕ} (g : Assignment t → Bool) : Assignment t := fun k => g (unitVec k)
private theorem hadamardSign_eq_one_or_neg_one {t : ℕ} (u α : Assignment t) :
    hadamardSign u α = 1 ∨ hadamardSign u α = -1 := by
  unfold hadamardSign; refine Finset.prod_induction _ (fun x => x = 1 ∨ x = -1)
    (fun a b ha hb => by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide)
    (Or.inl rfl) fun k _ => by cases u k && α k <;> decide
/-- `pm1Bit (hadamardWord u α) = hadamardChar u α`. -/
theorem pm1Bit_hadamardWord {t : ℕ} (u α : Assignment t) : pm1Bit (hadamardWord u α) = hadamardChar u α := by
  unfold hadamardWord hadamardChar
  rcases hadamardSign_eq_one_or_neg_one u α with h | h <;> norm_num [h, pm1Bit, bitVal]
/-- Every Hadamard codeword `hadamardWord u` is `𝔽_2`-linear and decodes back to `u`. -/
theorem hadamardWord_isLinear_and_decode {t : ℕ} (u : Assignment t) :
    IsLinearGF2 (hadamardWord u) ∧ decodeLinear (hadamardWord u) = u := by
  refine ⟨fun α β => pm1Bit_inj ?_, funext fun k => pm1Bit_inj ?_⟩
  · rw [pm1Bit_xor, pm1Bit_hadamardWord, pm1Bit_hadamardWord, pm1Bit_hadamardWord]
    unfold hadamardChar hadamardSign; push_cast; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by
      dsimp only [gf2Xor]; cases u k <;> cases α k <;> cases β k <;> norm_num [pm1Sign]
  · dsimp only [decodeLinear]; rw [pm1Bit_hadamardWord]; unfold hadamardChar hadamardSign; push_cast
    rw [Finset.prod_eq_single k (fun j _ hj => by simp [unitVec, hj, pm1Sign]) (fun h => (h (mem_univ k)).elim)]
    simp only [unitVec, decide_true, Bool.and_true]; cases u k <;> norm_num [pm1Bit, pm1Sign, bitVal]
/-- Exact characterization `IsLinearGF2 g ↔ g = hadamardWord (decodeLinear g)`. -/
theorem isLinearGF2_iff_eq_hadamardWord {t : ℕ} (g : Assignment t → Bool) :
    IsLinearGF2 g ↔ g = hadamardWord (decodeLinear g) := by
  refine ⟨fun hlin => funext fun α => pm1Bit_inj ?_, fun h => h ▸ (hadamardWord_isLinear_and_decode _).1⟩
  let ind : Finset (Fin t) → Assignment t := fun S k => decide (k ∈ S)
  have hind : ∀ S : Finset (Fin t), pm1Bit (g (ind S)) = ∏ k ∈ S, (pm1Sign (decodeLinear g k) : ℝ) := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      have h0 := hlin (ind ∅) (ind ∅)
      have he0 : gf2Xor (ind ∅) (ind ∅) = ind ∅ := funext fun k => by simp [gf2Xor, ind]
      rw [he0] at h0; have hg0 : g (ind ∅) = false := by cases hb : g (ind ∅) <;> simp [hb] at h0 ⊢
      simp [hg0, pm1Bit, bitVal]
    | @insert k S hk ih =>
      have hsplit : ind (insert k S) = gf2Xor (unitVec k) (ind S) := funext fun j => by
        by_cases hj : j = k <;> [subst hj; skip] <;> simp [ind, gf2Xor, unitVec, *]
      rw [hsplit, hlin, pm1Bit_xor, ih, Finset.prod_insert hk]; congr 1; exact pm1Bit_eq_sign (decodeLinear g k)
  have hα : ind (univ.filter fun k => α k = true) = α := funext fun k => by simp [ind]
  conv_lhs => rw [← hα]
  rw [hind, pm1Bit_hadamardWord]; unfold hadamardChar hadamardSign; push_cast
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun k : Fin t => α k = true)]
  have hrest : ∏ k ∈ univ.filter (fun k : Fin t => ¬ α k = true), (pm1Sign (decodeLinear g k && α k) : ℝ) = 1 :=
    Finset.prod_eq_one fun k hk => by simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hk).2, pm1Sign]
  rw [hrest, mul_one]; exact Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
/-- Hadamard character orthogonality (`SV21` Section 4): `∑ α, ĥ_u(α) ĥ_v(α) = if u = v then 2^t else 0`. -/
theorem sum_hadamardWord_orthog {t : ℕ} (u v : Assignment t) :
    ∑ α : Assignment t, pm1Bit (hadamardWord u α) * pm1Bit (hadamardWord v α) =
      if u = v then (2 : ℝ) ^ t else 0 := by
  simp_rw [pm1Bit_hadamardWord]; unfold hadamardChar hadamardSign; push_cast; simp_rw [← Finset.prod_mul_distrib]
  have hterm : ∀ α : Assignment t, (∏ k : Fin t, (pm1Sign (u k && α k) : ℝ) * (pm1Sign (v k && α k) : ℝ)) =
      ∏ k : Fin t, (pm1Sign (xor (u k) (v k) && α k) : ℝ) := fun α =>
    Finset.prod_congr rfl fun k _ => by cases u k <;> cases v k <;> cases α k <;> norm_num [pm1Sign]
  simp_rw [hterm, (Fintype.prod_sum fun (k : Fin t) (b : Bool) => (pm1Sign (xor (u k) (v k) && b) : ℝ)).symm]
  by_cases huv : u = v
  · subst huv; simp [pm1Sign, Finset.prod_const]
  · rw [ite_eq_right huv]
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin t, u k₀ ≠ v k₀ := by by_contra hall; push Not at hall; exact huv (funext hall)
    refine Finset.prod_eq_zero (mem_univ k₀) ?_
    have hxor : xor (u k₀) (v k₀) = true := by cases h1 : u k₀ <;> cases h2 : v k₀ <;> simp_all
    simp [hxor, pm1Sign]
/-- Minimum Hamming distance `2^{t-1}` of Hadamard code; single-bit flips leave `H` for `t ≥ 2`. -/
theorem hadamardWord_dist_and_single_flip_nonLinear {t : ℕ} (u : Assignment t) :
    (∀ v ≠ u, 2 * (univ.filter fun α : Assignment t => hadamardWord u α ≠ hadamardWord v α).card = 2 ^ t) ∧
    (2 ≤ t → ∀ α₀ : Assignment t, ¬ IsLinearGF2 (flipTruthBit (hadamardWord u) α₀)) := by
  have hdist : ∀ v ≠ u, 2 * (univ.filter fun α => hadamardWord u α ≠ hadamardWord v α).card = 2 ^ t := fun v hvu => by
    have horth := sum_hadamardWord_orthog u v; rw [ite_eq_right hvu.symm] at horth
    have hpt : ∀ α : Assignment t, pm1Bit (hadamardWord u α) * pm1Bit (hadamardWord v α) =
        1 - 2 * (if hadamardWord u α ≠ hadamardWord v α then (1 : ℝ) else 0) := fun α => by
      cases hadamardWord u α <;> cases hadamardWord v α <;> norm_num [pm1Bit, bitVal]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum] at horth
    have hcard : (∑ _α : Assignment t, (1 : ℝ)) = ((2 ^ t : ℕ) : ℝ) := by simp [Fintype.card_bool, Fintype.card_fin]
    have hfilt : (∑ α : Assignment t, if hadamardWord u α ≠ hadamardWord v α then (1 : ℝ) else 0) =
        ((univ.filter fun α : Assignment t => hadamardWord u α ≠ hadamardWord v α).card : ℝ) := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [hcard, hfilt] at horth
    exact_mod_cast (by linarith only [horth] : (2 : ℝ) *
      ((univ.filter fun α : Assignment t => hadamardWord u α ≠ hadamardWord v α).card : ℝ) = ((2 ^ t : ℕ) : ℝ))
  refine ⟨hdist, fun ht2 α₀ hlin => ?_⟩
  let v := decodeLinear (flipTruthBit (hadamardWord u) α₀)
  have heq : flipTruthBit (hadamardWord u) α₀ = hadamardWord v := (isLinearGF2_iff_eq_hadamardWord _).mp hlin
  have hdiff_set : (univ.filter fun α : Assignment t => hadamardWord u α ≠ hadamardWord v α) = {α₀} := by
    ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ← heq, flipTruthBit]
    by_cases hα : α = α₀
    · subst hα; simp
    · rw [Function.update_of_ne hα]; simp [hα]
  by_cases hvu : v = u
  · rw [hvu] at hdiff_set; have := congrArg Finset.card hdiff_set; simp at this
  · have hd := hdist v hvu; rw [hdiff_set, Finset.card_singleton] at hd
    have h4 : 4 ≤ 2 ^ t := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) ht2)
    omega
/-- `[SV21-E5]` Refutation at `t = 1`: `d_min(H) = 1`, so flipping `(true)` on `hadamardWord 0` stays in `H`. -/
theorem sv21_e5_hadamard_t1_refutation :
    let u₀ : Assignment 1 := fun _ => false; let u₁ : Assignment 1 := fun _ => true
    flipTruthBit (hadamardWord u₀) (fun _ => true) = hadamardWord u₁ ∧
    IsLinearGF2 (flipTruthBit (hadamardWord u₀) (fun _ => true)) := by
  have heq : flipTruthBit (hadamardWord (fun _ : Fin 1 => false)) (fun _ => true) =
      hadamardWord (fun _ => true) := funext fun α => by
    by_cases h : α 0 = true
    · rw [show α = fun _ => true from funext fun i => by fin_cases i; exact h]; decide
    · rw [show α = fun _ => false from funext fun i => by fin_cases i; exact Bool.eq_false_iff.mpr h]; decide
  exact ⟨heq, heq.symm ▸ (hadamardWord_isLinear_and_decode _).1⟩
/-- Variable index type `(Fin r × Assignment t) ⊕ S_T ⊕ Unit` of cardinality `r * 2^t + |S_T| + 1`. -/
abbrev HadVar (t r : ℕ) (S_T : Finset (Fin r → Assignment t)) := (Fin r × Assignment t) ⊕ S_T ⊕ Unit
/-- Canonical bijection `HadVar t r S_T ≃ Fin (r * 2^t + S_T.card + 1)`. -/
noncomputable def hadVarEquiv (t r : ℕ) (S_T : Finset (Fin r → Assignment t)) :
    HadVar t r S_T ≃ Fin (r * 2 ^ t + S_T.card + 1) :=
  Fintype.equivFinOfCardEq (by simp [HadVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_subtype, add_assoc])
/-- Extract the `j`-th candidate truth table `g_j : Assignment t → Bool` from `a`. -/
noncomputable def hadG {t r : ℕ} {S_T : Finset (Fin r → Assignment t)} (a : Assignment (r * 2 ^ t + S_T.card + 1))
    (j : Fin r) (α : Assignment t) : Bool := a (hadVarEquiv t r S_T (.inl (j, α)))
/-- Extract the subset table `T : S_T → Bool` from `a`. -/
noncomputable def hadT {t r : ℕ} {S_T : Finset (Fin r → Assignment t)} (a : Assignment (r * 2 ^ t + S_T.card + 1))
    (w : S_T) : Bool := a (hadVarEquiv t r S_T (.inr (.inl w)))
/-- Extract the fallback bit `b : Bool` from `a`. -/
noncomputable def hadB {t r : ℕ} {S_T : Finset (Fin r → Assignment t)}
    (a : Assignment (r * 2 ^ t + S_T.card + 1)) : Bool :=
  a (hadVarEquiv t r S_T (.inr (.inr ())))
/-- **`Section 4` Hadamard-Addressed Function (`[SV21-E5]`):** `T(idx)` on `S_T`, `false` off `S_T`, `b` off `H^r`. -/
noncomputable def sv21HadFn (t r : ℕ) (S_T : Finset (Fin r → Assignment t))
    (a : Assignment (r * 2 ^ t + S_T.card + 1)) : Bool := by
  classical
  exact if ∀ j : Fin r, IsLinearGF2 (hadG a j) then
    if h : (fun j => decodeLinear (hadG a j)) ∈ S_T then hadT a ⟨_, h⟩ else false
  else hadB a
/-- For every `t ≥ 2`, `r ≥ 1`, and nonempty `S_T`, `sv21HadFn t r S_T` is truly `n`-variate. -/
theorem sv21HadFn_trulyNVariate {t r : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r)
    {S_T : Finset (Fin r → Assignment t)} (hST : S_T.Nonempty) :
    TrulyNVariate (sv21HadFn t r S_T) := fun i => by
  classical
  let e := hadVarEquiv t r S_T
  let mkA : (Fin r → Assignment t → Bool) → (S_T → Bool) → Bool →
      Assignment (r * 2 ^ t + S_T.card + 1) := fun g T b idx =>
    match e.symm idx with | .inl (j, α) => g j α | .inr (.inl w) => T w | .inr (.inr ()) => b
  have hmkG : ∀ g T b, hadG (S_T := S_T) (mkA g T b) = g := fun g T b =>
    funext fun j => funext fun α => by dsimp only [hadG, mkA]; simp [e]
  have hmkT : ∀ g T b, hadT (S_T := S_T) (mkA g T b) = T := fun g T b =>
    funext fun w => by dsimp only [hadT, mkA]; simp [e]
  have hmkB : ∀ g T b, hadB (S_T := S_T) (mkA g T b) = b := fun g T b => by dsimp only [hadB, mkA]; simp [e]
  have hall_mk : ∀ (w : Fin r → Assignment t) T b (j : Fin r),
      IsLinearGF2 (hadG (S_T := S_T) (mkA (fun j => hadamardWord (w j)) T b) j) := fun w T b j => by
    rw [hmkG]; exact (hadamardWord_isLinear_and_decode _).1
  have hdec_mk : ∀ (w : Fin r → Assignment t) T b,
      (fun j => decodeLinear (hadG (S_T := S_T) (mkA (fun j => hadamardWord (w j)) T b) j)) = w :=
    fun w T b => funext fun j => by rw [hmkG]; exact (hadamardWord_isLinear_and_decode _).2
  rcases hv : e.symm i with ⟨j₀, α₀⟩ | ⟨w₀ | ⟨⟩⟩
  · obtain ⟨w, hw⟩ := hST; let a := mkA (fun j => hadamardWord (w j)) (fun _ => false) true; refine ⟨a, ?_⟩
    have hi : i = e (.inl (j₀, α₀)) := (Equiv.symm_apply_eq e).mp hv
    have hval_a : sv21HadFn t r S_T a = false := by
      unfold sv21HadFn; rw [ite_eq_left (hall_mk w _ _)]; simp [a, hdec_mk, hw, hmkT]
    have hflip_G : hadG (flipBit a i) j₀ = flipTruthBit (hadamardWord (w j₀)) α₀ := funext fun α => by
      dsimp only [hadG, flipTruthBit]; rw [hi]
      by_cases hα : α = α₀
      · subst hα; rw [flipBit_self, Function.update_self]; simp [a, mkA, e]
      · have hne : e (.inl (j₀, α)) ≠ e (.inl (j₀, α₀)) := fun h => hα (Prod.mk.inj (Sum.inl.inj (e.injective h))).2
        rw [flipBit_ne_coord a hne, Function.update_of_ne hα]; simp [a, mkA, e]
    have hnot_lin : ¬ ∀ j : Fin r, IsLinearGF2 (hadG (flipBit a i) j) := fun hall =>
      (hadamardWord_dist_and_single_flip_nonLinear (w j₀)).2 ht α₀ (hflip_G ▸ hall j₀)
    have hflip_B : hadB (flipBit a i) = true := by
      dsimp only [hadB]; rw [hi, flipBit_ne_coord a (fun h => by have := e.injective h; cases this)]; exact hmkB _ _ _
    have hval_f : sv21HadFn t r S_T (flipBit a i) = true := by unfold sv21HadFn; rw [ite_eq_right hnot_lin, hflip_B]
    rw [hval_f, hval_a]; decide
  · let a := mkA (fun j => hadamardWord (w₀.1 j)) (fun _ => false) false; refine ⟨a, ?_⟩
    have hi : i = e (.inr (.inl w₀)) := (Equiv.symm_apply_eq e).mp hv
    have hval_a : sv21HadFn t r S_T a = false := by
      unfold sv21HadFn; rw [ite_eq_left (hall_mk w₀.1 _ _)]; simp [a, hdec_mk, w₀.2, hmkT]
    have hsame_G : hadG (flipBit a i) = hadG a := funext fun j => funext fun α => by
      dsimp only [hadG]; rw [hi, flipBit_ne_coord a (fun h => by have := e.injective h; cases this)]
    have hT_flip : hadT (flipBit a i) w₀ = true := by dsimp only [hadT]; rw [hi, flipBit_self]; simp [a, mkA, e]
    have hval_f : sv21HadFn t r S_T (flipBit a i) = true := by
      unfold sv21HadFn; rw [hsame_G, ite_eq_left (hall_mk w₀.1 _ _)]; simp [a, hdec_mk, w₀.2, hT_flip]
    rw [hval_f, hval_a]; decide
  · let a := mkA (fun _ _ => true) (fun _ => false) false; refine ⟨a, ?_⟩
    have hi : i = e (.inr (.inr ())) := (Equiv.symm_apply_eq e).mp hv
    have hnot_lin : ¬ ∀ j : Fin r, IsLinearGF2 (hadG a j) := fun hall => by
      have h0 := hall ⟨0, hr⟩ (fun _ => false) (fun _ => false); rw [hmkG] at h0; simp at h0
    have hsame_G : hadG (flipBit a i) = hadG a := funext fun j => funext fun α => by
      dsimp only [hadG]; rw [hi, flipBit_ne_coord a (fun h => by have := e.injective h; cases this)]
    have hval_a : sv21HadFn t r S_T a = false := by unfold sv21HadFn; rw [ite_eq_right hnot_lin, hmkB]
    have hB_flip : hadB (flipBit a i) = true := by dsimp only [hadB]; rw [hi, flipBit_self]; simp [a, mkA, e]
    have hval_f : sv21HadFn t r S_T (flipBit a i) = true := by
      unfold sv21HadFn; rw [hsame_G, ite_eq_right hnot_lin, hB_flip]
    rw [hval_f, hval_a]; decide
/-- Exact degree-`3` multilinear polynomial `q(z_1, z_2, z_3) = 1 ⊕ z_1 ⊕ z_2 ⊕ z_3` (`deg(q) = 3`). -/
noncomputable def parity3Poly : MLPoly 3 :=
  MLPoly.interp (fun z : Assignment 3 => bitVal ℝ (!(xor (xor (z 0) (z 1)) (z 2))))
/-- **`Section 4` Exact Probabilistic Polynomial Degree Theorem (`3 * Q1.degBound + r + 1`):**
Eq. (4) computes `sv21HadFn t r S_T` to error `ε` with degree `≤ 3 * Q1.degBound + r + 1`. -/
theorem sv21_sec4_hadamard_prob_poly {t r : ℕ} (S_T : Finset (Fin r → Assignment t)) :
    (∀ (Q1 : ProbPoly (r * 2 ^ (2 * t))) (ε : ℝ), Q1.Computes (andFn (r * 2 ^ (2 * t))) ε →
      HasProbDeg (sv21HadFn t r S_T) ε (3 * Q1.degBound + r + 1)) ∧
    pdeg (sv21HadFn t r S_T) ≤ 3 * pdeg (orFn (r * 2 ^ (2 * t))) + r + 1 := by
  classical
  let n := r * 2 ^ t + S_T.card + 1; let e := hadVarEquiv t r S_T
  have hcard_lin : Fintype.card (Fin r × Assignment t × Assignment t) = r * 2 ^ (2 * t) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rw [← pow_add, two_mul]
  let eLin : Fin (r * 2 ^ (2 * t)) ≃ Fin r × Assignment t × Assignment t := (Fintype.equivFinOfCardEq hcard_lin).symm
  let qVars : Fin (r * 2 ^ (2 * t)) → Fin 3 → MLPoly n := fun u idx =>
    if idx.val = 0 then MLPoly.var (e (.inl ((eLin u).1, (eLin u).2.1)))
    else if idx.val = 1 then MLPoly.var (e (.inl ((eLin u).1, (eLin u).2.2)))
    else MLPoly.var (e (.inl ((eLin u).1, gf2Xor (eLin u).2.1 (eLin u).2.2)))
  let qCheck : Fin (r * 2 ^ (2 * t)) → MLPoly n := fun u => MLPoly.comp parity3Poly (qVars u)
  have hq_deg : ∀ u, (qCheck u).degLe 3 := fun u =>
    MLPoly.degLe_comp (d₁ := 3) (d₂ := 1) (MLPoly.degLe_interp _) fun _ => by
      dsimp only [qVars]; split_ifs <;> exact MLPoly.degLe_var _
  have hq_eval : ∀ u (a : Assignment n), (qCheck u).eval a =
      bitVal ℝ (!(xor (xor (hadG a (eLin u).1 (eLin u).2.1) (hadG a (eLin u).1 (eLin u).2.2))
        (hadG a (eLin u).1 (gf2Xor (eLin u).2.1 (eLin u).2.2)))) := fun u a => by
    dsimp only [qCheck]; rw [MLPoly.eval_comp]
    let b3 : Assignment 3 := fun idx =>
      if idx.val = 0 then hadG a (eLin u).1 (eLin u).2.1
      else if idx.val = 1 then hadG a (eLin u).1 (eLin u).2.2
      else hadG a (eLin u).1 (gf2Xor (eLin u).2.1 (eLin u).2.2)
    have hvars : (fun idx : Fin 3 => (qVars u idx).eval a) = fun idx : Fin 3 => bitVal ℝ (b3 idx) :=
      funext fun idx => by fin_cases idx <;> simp [qVars, b3, hadG, e]
    rw [hvars]; change parity3Poly.eval b3 = _; unfold parity3Poly; rw [MLPoly.eval_interp]; rfl
  let deltaFactor : (Fin r → Assignment t) → Fin r → MLPoly n := fun w j =>
    (MLPoly.sumFinset univ fun α : Assignment t =>
      ((MLPoly.const 1).add ((MLPoly.var (e (.inl (j, α)))).smul (-2))).smul
        (pm1Bit (hadamardWord (w j) α))).smul (1 / (2 : ℝ) ^ t)
  have hdf_deg : ∀ w j, (deltaFactor w j).degLe 1 := fun w j =>
    MLPoly.degLe_smul _ (MLPoly.degLe_sumFinset fun _ _ =>
      MLPoly.degLe_smul _ (MLPoly.degLe_add (MLPoly.degLe_mono (MLPoly.degLe_const 1) (by decide))
        (MLPoly.degLe_smul _ (MLPoly.degLe_var _))))
  let Rpoly : (Fin r → Assignment t) → MLPoly n := fun w => MLPoly.prodFinset univ fun j : Fin r => deltaFactor w j
  have hR_deg : ∀ w, (Rpoly w).degLe r := fun w => by
    simpa using MLPoly.degLe_prodFinset (s := (univ : Finset (Fin r))) (d := 1) fun j _ => hdf_deg w j
  have hR_eval : ∀ (w : Fin r → Assignment t) (a : Assignment n), (∀ j : Fin r, IsLinearGF2 (hadG a j)) →
      (Rpoly w).eval a = if w = (fun j => decodeLinear (hadG a j)) then 1 else 0 := fun w a hall => by
    dsimp only [Rpoly]; rw [MLPoly.eval_prodFinset]
    have hfac : ∀ j : Fin r, (deltaFactor w j).eval a = if w j = decodeLinear (hadG a j) then 1 else 0 := fun j => by
      dsimp only [deltaFactor]; rw [MLPoly.eval_smul, MLPoly.eval_sumFinset]
      have hsum_eq : (∑ α : Assignment t,
          (((MLPoly.const 1).add ((MLPoly.var (e (.inl (j, α)))).smul (-2))).smul
            (pm1Bit (hadamardWord (w j) α))).eval a) =
          ∑ α : Assignment t, pm1Bit (hadamardWord (w j) α) *
            pm1Bit (hadamardWord (decodeLinear (hadG a j)) α) :=
        Finset.sum_congr rfl fun α _ => by
          have hgj_α : hadG a j α = hadamardWord (decodeLinear (hadG a j)) α :=
            congrFun ((isLinearGF2_iff_eq_hadamardWord _).mp (hall j)) α
          simp only [MLPoly.eval_smul, MLPoly.eval_add, MLPoly.eval_const, MLPoly.eval_var]
          change pm1Bit (hadamardWord (w j) α) * (1 + -2 * bitVal ℝ (hadG a j α)) = _
          rw [hgj_α]; dsimp only [pm1Bit]; ring
      rw [hsum_eq, sum_hadamardWord_orthog]
      by_cases hwj : w j = decodeLinear (hadG a j)
      · rw [ite_eq_left hwj, ite_eq_left hwj]; exact one_div_mul_cancel (pow_ne_zero t (by norm_num : (2 : ℝ) ≠ 0))
      · rw [ite_eq_right hwj, ite_eq_right hwj, mul_zero]
    simp_rw [hfac]
    by_cases hw : w = fun j => decodeLinear (hadG a j)
    · rw [ite_eq_left hw]; exact Finset.prod_eq_one fun j _ => by simp [congrFun hw j]
    · rw [ite_eq_right hw]
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin r, w j₀ ≠ decodeLinear (hadG a j₀) := by
        by_contra hall'; push Not at hall'; exact hw (funext hall')
      exact Finset.prod_eq_zero (mem_univ j₀) (by simp [hj₀])
  let Tpoly : MLPoly n := MLPoly.sumFinset (univ : Finset S_T) fun w =>
    (Rpoly w.1).mul (MLPoly.var (e (.inr (.inl w))))
  have hT_deg : Tpoly.degLe (r + 1) :=
    MLPoly.degLe_sumFinset fun w _ => MLPoly.degLe_mul (hR_deg w.1) (MLPoly.degLe_var _)
  have hT_eval : ∀ a : Assignment n, (∀ j : Fin r, IsLinearGF2 (hadG a j)) →
      Tpoly.eval a = bitVal ℝ (sv21HadFn t r S_T a) := fun a hall => by
    dsimp only [Tpoly]; rw [MLPoly.eval_sumFinset]; let u := fun j : Fin r => decodeLinear (hadG a j)
    have hterm : ∀ w : S_T, ((Rpoly w.1).mul (MLPoly.var (e (.inr (.inl w))))).eval a =
        if w.1 = u then bitVal ℝ (hadT a w) else 0 := fun w => by
      rw [MLPoly.eval_mul, hR_eval w.1 a hall, MLPoly.eval_var]
      change (if w.1 = u then (1 : ℝ) else 0) * bitVal ℝ (hadT a w) = _; by_cases h : w.1 = u <;> simp [h]
    simp_rw [hterm]
    rw [show sv21HadFn t r S_T a = if h : u ∈ S_T then hadT a ⟨u, h⟩ else false from by
      unfold sv21HadFn; exact ite_eq_left hall]
    by_cases hu : u ∈ S_T
    · rw [dite_eq_left hu, Finset.sum_eq_single ⟨u, hu⟩
        (fun w _ hw => ite_eq_right fun h => hw (Subtype.ext h)) (fun h => (h (mem_univ _)).elim)]; simp
    · rw [dite_eq_right hu, Finset.sum_eq_zero fun w _ => by
        by_cases hw : w.1 = u
        · exact (hu (hw ▸ w.2)).elim
        · simp [hw]]; simp [bitVal]
  have hmain : ∀ (Q1 : ProbPoly (r * 2 ^ (2 * t))) (ε : ℝ), Q1.Computes (andFn (r * 2 ^ (2 * t))) ε →
      HasProbDeg (sv21HadFn t r S_T) ε (3 * Q1.degBound + r + 1) := fun Q1 ε hQ1 => by
    let F : MLPoly (r * 2 ^ (2 * t)) → MLPoly n := fun p =>
      let Q := MLPoly.comp p qCheck
      (Q.mul Tpoly).add (Q.oneMinus.mul (MLPoly.var (e (.inr (.inr ())))))
    have hF_deg : ∀ p, p.degLe Q1.degBound → (F p).degLe (3 * Q1.degBound + r + 1) := fun p hp => by
      have hQ : (MLPoly.comp p qCheck).degLe (3 * Q1.degBound) :=
        MLPoly.degLe_mono (MLPoly.degLe_comp hp hq_deg) (by omega)
      exact MLPoly.degLe_add (MLPoly.degLe_mono (MLPoly.degLe_mul hQ hT_deg) (by omega))
        (MLPoly.degLe_mono (MLPoly.degLe_mul (MLPoly.degLe_oneMinus hQ) (MLPoly.degLe_var _)) (by omega))
    let P : ProbPoly n :=
      { supp := Q1.supp, weight := Q1.weight, poly := fun ω => F (Q1.poly ω)
        degBound := 3 * Q1.degBound + r + 1, weight_nonneg := Q1.weight_nonneg
        sum_weight := Q1.sum_weight, deg_le := fun ω => hF_deg _ (Q1.deg_le ω) }
    refine ⟨P, le_rfl, fun a => ?_⟩
    let z : Assignment (r * 2 ^ (2 * t)) := fun u =>
      !(xor (xor (hadG a (eLin u).1 (eLin u).2.1) (hadG a (eLin u).1 (eLin u).2.2))
        (hadG a (eLin u).1 (gf2Xor (eLin u).2.1 (eLin u).2.2)))
    have hand_iff : andFn (r * 2 ^ (2 * t)) z = decide (∀ j : Fin r, IsLinearGF2 (hadG a j)) := by
      simp only [andFn]; congr 1; apply propext; refine ⟨fun hz j α β => ?_, fun hall u => ?_⟩
      · have hu := hz (eLin.symm (j, α, β)); dsimp only [z] at hu; rw [eLin.apply_symm_apply] at hu; dsimp only at hu
        cases h1 : hadG a j α <;> cases h2 : hadG a j β <;> cases h3 : hadG a j (gf2Xor α β) <;> simp_all
      · have hlin := hall (eLin u).1 (eLin u).2.1 (eLin u).2.2; dsimp only [z]; rw [hlin]
        cases hadG a (eLin u).1 (eLin u).2.1 <;> cases hadG a (eLin u).1 (eLin u).2.2 <;> rfl
    refine (Finset.sum_le_sum fun ω _ => ?_).trans (hQ1 z)
    by_cases hgood : (Q1.poly ω).eval z = bitVal ℝ (andFn (r * 2 ^ (2 * t)) z)
    · have hQev : (MLPoly.comp (Q1.poly ω) qCheck).eval a = bitVal ℝ (andFn (r * 2 ^ (2 * t)) z) := by
        rw [MLPoly.eval_comp, show (fun u => (qCheck u).eval a) = fun u => bitVal ℝ (z u) from
          funext fun u => hq_eval u a]; exact hgood
      have hPev : (P.poly ω).eval a = bitVal ℝ (sv21HadFn t r S_T a) := by
        dsimp only [P, F]
        simp only [MLPoly.eval_add, MLPoly.eval_mul, MLPoly.eval_oneMinus, MLPoly.eval_var, hQev, hand_iff]
        by_cases hall : ∀ j : Fin r, IsLinearGF2 (hadG a j)
        · rw [decide_eq_true hall, hT_eval a hall]; simp [bitVal]
        · rw [decide_eq_false hall, show sv21HadFn t r S_T a = hadB a from by unfold sv21HadFn; exact ite_eq_right hall]
          dsimp only [hadB, e]; simp [bitVal]
      rw [ite_eq_right (not_not.mpr hPev), ite_eq_right (not_not.mpr hgood)]
    · rw [ite_eq_left hgood]; dsimp only [P]; split_ifs <;> [exact le_rfl; exact Q1.weight_nonneg ω]
  refine ⟨hmain, ?_⟩
  obtain ⟨Q1, hQ1d, hQ1c⟩ := hasProbDeg_pdegEps (andFn (r * 2 ^ (2 * t))) (ε := 1 / 3) (by norm_num)
  have hp := pdegEps_le_of_hasProbDeg (hmain Q1 (1 / 3) hQ1c)
  rw [pdegEps_andFn_eq_orFn _ (by norm_num)] at hQ1d; unfold pdeg at *; omega

/-! ## Section 3: All-`n ≥ 10` Parameter Schedule, Unconditional `Corollary 7`, and `Theorem 5` -/
private theorem two_mul_add_one_le_two_pow : ∀ {m : ℕ}, 4 ≤ m → 2 * m + 1 ≤ 2 ^ m
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => by decide
  | m + 5, _ => by have := two_mul_add_one_le_two_pow (m := m + 4) (by omega); rw [pow_succ']; omega
private theorem five_mul_lt_eight_pow : ∀ {t : ℕ}, 2 ≤ t → 5 * t < 8 ^ t
  | 0, h | 1, h => by omega
  | 2, _ => by decide
  | m + 3, _ => by have := five_mul_lt_eight_pow (t := m + 2) (by omega); rw [pow_succ']; omega
private theorem div_add_two_le_of_ge_eight {k t : ℕ} (hk8 : 8 ≤ k) (ht2 : 2 ≤ t) : k / t + 2 ≤ k := by
  have : k / t ≤ k / 2 := Nat.div_le_div_left ht2 (by decide : 0 < 2)
  omega
/-- Reindex a truly `n'`-variate function along `n' = n` while preserving `TrulyNVariate` and `pdeg`. -/
theorem exists_reindex_trulyNVariate_pdeg {n' n : ℕ} (h : n' = n) {g : Assignment n' → Bool}
    (hg : TrulyNVariate g) : ∃ f : Assignment n → Bool, TrulyNVariate f ∧ pdeg f ≤ pdeg g := by
  subst h; exact ⟨g, hg, le_rfl⟩
/-- Core Hadamard instantiation helper on `r * 2^t + 2 ≤ n ≤ r * 2^t + (2^t)^r + 1`. -/
theorem sv21_hadamard_exists_of_range {n t r : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r)
    (hlo : r * 2 ^ t + 2 ≤ n) (hhi : n ≤ r * 2 ^ t + (2 ^ t) ^ r + 1) :
    ∃ f : Assignment n → Bool, TrulyNVariate f ∧ pdeg f ≤ 3 * pdeg (orFn (r * 2 ^ (2 * t))) + r + 1 := by
  let m := n - r * 2 ^ t - 1; have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hm_le : m ≤ (univ : Finset (Fin r → Assignment t)).card := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; dsimp only [m]; omega
  obtain ⟨S_T, -, hScard⟩ := Finset.exists_subset_card_eq hm_le
  have hlen : r * 2 ^ t + S_T.card + 1 = n := by rw [hScard]; dsimp only [m]; omega
  obtain ⟨f, hf_truly, hf_pdeg⟩ :=
    exists_reindex_trulyNVariate_pdeg hlen (sv21HadFn_trulyNVariate ht hr (Finset.card_pos.mp (by omega)))
  exact ⟨f, hf_truly, hf_pdeg.trans (sv21_sec4_hadamard_prob_poly S_T).2⟩
/-- General `k = Nat.log 2 n ≥ 8` helper: for `2 ≤ t ≤ k / 2`, `r := k / t + 2` satisfies both range bounds. -/
theorem sv21_hadamard_exists_of_t_bounds {n t : ℕ} (hk8 : 8 ≤ Nat.log 2 n)
    (ht2 : 2 ≤ t) (ht_hi : t ≤ Nat.log 2 n / 2) :
    let r := Nat.log 2 n / t + 2
    ∃ f : Assignment n → Bool, TrulyNVariate f ∧ pdeg f ≤ 3 * pdeg (orFn (r * 2 ^ (2 * t))) + r + 1 := by
  let k := Nat.log 2 n; let r := k / t + 2
  have hn_pos : n ≠ 0 := fun h0 => by subst h0; simp at hk8
  have hr_le_k : r ≤ k := div_add_two_le_of_ge_eight hk8 ht2
  have hlo : r * 2 ^ t + 2 ≤ n := by
    let m := k - k / 2; have hm4 : 4 ≤ m := by dsimp only [m]; omega
    have hkm : k + 1 ≤ 2 * m + 1 := by dsimp only [m]; omega
    have hpow_t : 2 ^ t ≤ 2 ^ (k / 2) := Nat.pow_le_pow_right (by decide) ht_hi
    have h2 : 2 ≤ 2 ^ (k / 2) := (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
    calc r * 2 ^ t + 2 ≤ k * 2 ^ (k / 2) + 2 ^ (k / 2) := Nat.add_le_add (Nat.mul_le_mul hr_le_k hpow_t) h2
      _ = (k + 1) * 2 ^ (k / 2) := by ring
      _ ≤ (2 * m + 1) * 2 ^ (k / 2) := Nat.mul_le_mul_right _ hkm
      _ ≤ 2 ^ m * 2 ^ (k / 2) := Nat.mul_le_mul_right _ (two_mul_add_one_le_two_pow hm4)
      _ = 2 ^ k := by rw [← pow_add]; congr 1; dsimp only [m]; omega
      _ ≤ n := Nat.pow_log_le_self 2 hn_pos
  have hhi : n ≤ r * 2 ^ t + (2 ^ t) ^ r + 1 := by
    have htr : k + 1 ≤ t * r := by
      have hdiv := Nat.div_add_mod k t; have hmod := Nat.mod_lt k (by omega : 0 < t); dsimp only [r]; nlinarith
    have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hpow : 2 ^ (k + 1) ≤ (2 ^ t) ^ r := (Nat.pow_le_pow_right (by decide) htr).trans_eq (pow_mul 2 t r)
    omega
  exact sv21_hadamard_exists_of_range ht2 (Nat.le_add_left 1 (k / t + 1)) hlo hhi
/-- **`Corollary 7` All-`n ≥ 10` (`SV21` Section 4, `[SV21-E5]`):** `pdeg f ≤ 194 * (Nat.sqrt (Nat.log 2 n) + 1)`. -/
theorem sv21_cor7_unconditional_sqrt_log_upper {n : ℕ} (hn : 10 ≤ n) :
    ∃ f : Assignment n → Bool, TrulyNVariate f ∧ pdeg f ≤ 194 * (Nat.sqrt (Nat.log 2 n) + 1) := by
  have hsmall : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → r * 4 + 2 ≤ n → n ≤ r * 4 + 4 ^ r + 1 →
      ∃ f : Assignment n → Bool, TrulyNVariate f ∧ pdeg f ≤ 194 * (Nat.sqrt (Nat.log 2 n) + 1) :=
    fun r hr1 hr4 h1 h2 => by
      obtain ⟨f, hf, hp⟩ := sv21_hadamard_exists_of_range (n := n) (t := 2) (r := r) (by decide) hr1 h1 h2
      have hor := sv21_thm10_tarui93_or_one_third (r * 2 ^ (2 * 2))
      have hlog : Nat.log 2 (r * 2 ^ (2 * 2)) ≤ 6 :=
        Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) (by omega))
      exact ⟨f, hf, by omega⟩
  by_cases h25 : n ≤ 25
  · exact hsmall 2 (by decide) (by decide) (by omega) (by omega)
  · by_cases h77 : n ≤ 77
    · exact hsmall 3 (by decide) (by decide) (by omega) (by omega)
    · by_cases h255 : n ≤ 255
      · exact hsmall 4 (by decide) (by decide) (by omega) (by omega)
      · have hn256 : 256 ≤ n := by omega
        let k := Nat.log 2 n; let t := Nat.sqrt k; let r := k / t + 2
        have hk8 : 8 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hn256)
        have ht2 : 2 ≤ t := Nat.le_sqrt.mpr (by omega)
        have ht_hi : t ≤ k / 2 := by
          have hsq : t * t ≤ k := Nat.sqrt_le k; have hk2 : 8 * k ≤ k * k := Nat.mul_le_mul_right k hk8
          by_contra hgt; have hkt : k + 1 ≤ 2 * t := by omega
          have hmul : (k + 1) * (k + 1) ≤ (2 * t) * (2 * t) := Nat.mul_le_mul hkt hkt
          nlinarith
        obtain ⟨f, hf, hp⟩ := sv21_hadamard_exists_of_t_bounds hk8 ht2 ht_hi; refine ⟨f, hf, hp.trans ?_⟩
        have hr_le : r ≤ 5 * t := by
          have hlt := Nat.lt_succ_sqrt k; have hdiv : k / t < 4 * t := Nat.div_lt_of_lt_mul (by nlinarith)
          dsimp only [r]; omega
        have hr_pow : r < 2 ^ (3 * t) := lt_of_le_of_lt hr_le
          ((five_mul_lt_eight_pow ht2).trans_eq (by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]))
        have hlog_or : Nat.log 2 (r * 2 ^ (2 * t)) ≤ 5 * t := by
          refine Nat.le_of_lt_succ
            (Nat.log_lt_of_lt_pow (ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _))) ?_)
          calc r * 2 ^ (2 * t) < 2 ^ (3 * t) * 2 ^ (2 * t) := Nat.mul_lt_mul_of_pos_right hr_pow (Nat.two_pow_pos _)
            _ = 2 ^ (5 * t) := by rw [← pow_add]; congr 1; ring
            _ ≤ 2 ^ (5 * t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hor := sv21_thm10_tarui93_or_one_third (r * 2 ^ (2 * t))
        change 3 * pdeg (orFn (r * 2 ^ (2 * t))) + r + 1 ≤ 194 * (t + 1); omega
/-- **`Corollary 7` Asymptotic Form (`SV21` Section 1.2):** `∃ f, pdeg f ≤ (log n)^{1/2 + ε}` for all large `n`. -/
theorem sv21_cor7_unconditional_asymptotic_upper : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∃ f : Assignment n → Bool, TrulyNVariate f ∧ (pdeg f : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2 + ε) := by
  intro ε hε; let K : ℝ := (600 : ℝ) ^ (1 / ε); refine ⟨max 16 (Nat.ceil (Real.exp K) + 1), fun n hn => ?_⟩
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hn
  obtain ⟨f, hf, hp⟩ := sv21_cor7_unconditional_sqrt_log_upper (n := n) (by omega); refine ⟨f, hf, ?_⟩
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := two_le_real_log_of_ge16 hn16
  have h600 : (600 : ℝ) ≤ (Real.log (n : ℝ)) ^ ε :=
    le_rpow_of_rpow_inv_le (by norm_num) hε (lt_real_log_of_ceil_exp_lt ((le_max_right _ _).trans hn)).le
  have hsqrt_le : ((Nat.sqrt (Nat.log 2 n) : ℕ) : ℝ) ≤ (2 * Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
    have h1 : ((Nat.sqrt (Nat.log 2 n) * Nat.sqrt (Nat.log 2 n) : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) := by
      exact_mod_cast Nat.sqrt_le (Nat.log 2 n)
    push_cast at h1; rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by nlinarith [h1, nat_log2_le_two_real_log (show 1 ≤ n by omega)])
  have h2sqrt : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (3 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1_le : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
    simpa using Real.rpow_le_rpow (by norm_num) (by linarith only [hlog_ge2] : (1 : ℝ) ≤ Real.log (n : ℝ)) (by norm_num)
  have hpR : (pdeg f : ℝ) ≤ 194 * (((Nat.sqrt (Nat.log 2 n) : ℕ) : ℝ) + 1) := by exact_mod_cast hp
  have hm := Real.mul_rpow (x := 2) (y := Real.log (n : ℝ)) (z := 1 / 2) (by norm_num) (by linarith only [hlog_ge2])
  have hmul2 := mul_le_mul_of_nonneg_right h2sqrt (show 0 ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) by positivity)
  have h600_bound : (pdeg f : ℝ) ≤ 600 * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
    linarith only [hpR, hsqrt_le, hm, hmul2, h1_le]
  exact h600_bound.trans ((mul_le_mul_of_nonneg_right h600 (by positivity)).trans_eq
    (by rw [← Real.rpow_add (by linarith only [hlog_ge2]), add_comm]))
/-- **`Theorem 5` (`SV21` Sec. 4):** `pdeg(OR_m) ≤ (log m)^{c+o(1)}` implies `∃ f, pdeg(f) ≤ (log n)^{c/(c+1)+o(1)}`. -/
theorem sv21_thm5_conditional_pdeg_upper {c : ℝ} (hc : 0 < c)
    (hor : ∀ δ > 0, ∃ M₀ : ℕ, ∀ m ≥ M₀, (pdeg (orFn m) : ℝ) ≤ (Real.log (m : ℝ)) ^ (c + δ)) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ f : Assignment n → Bool,
      TrulyNVariate f ∧ (pdeg f : ℝ) ≤ (Real.log (n : ℝ)) ^ (c / (c + 1) + ε) := by
  intro ε hε; let δ : ℝ := (c + 1) * (ε / 2); have hδ : 0 < δ := by positivity
  obtain ⟨M₀, hM₀⟩ := hor δ hδ; let β : ℝ := c / (c + 1); have hβ_pos : 0 < β := by positivity
  let Cpow : ℝ := 3 * ((c + 3) * 2) ^ (c + δ) + 15; have hCpow_pos : 0 < Cpow := by positivity
  let B : ℝ := max (max 16 (4 * (M₀ : ℝ) + 4)) (max (2 * (4 : ℝ) ^ (1 / β)) (Cpow ^ (2 / ε)))
  refine ⟨max 256 (Nat.ceil (Real.exp (B ^ (c + 1))) + 1), fun n hn => ?_⟩
  have hn256 : 256 ≤ n := (le_max_left _ _).trans hn
  let k := Nat.log 2 n; have hk8 : 8 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hn256)
  have hlogn_gt : B ^ (c + 1) < Real.log (n : ℝ) := lt_real_log_of_ceil_exp_lt ((le_max_right _ _).trans hn)
  have hB_ge16 : (16 : ℝ) ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB_le_log : B ≤ Real.log (n : ℝ) := by
    have hb1 := (Real.rpow_one B).symm.trans_le (Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ B by linarith only [hB_ge16]) (show (1 : ℝ) ≤ c + 1 by linarith only [hc]))
    linarith only [hb1, hlogn_gt]
  have hlogn_ge16 : (16 : ℝ) ≤ Real.log (n : ℝ) := hB_ge16.trans hB_le_log
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
  have hk_gt_log : Real.log (n : ℝ) ≤ (k : ℝ) + 1 := by
    have hlt : (n : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) n
    have hl := (Real.log_lt_log (by positivity) hlt).le
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hl; push_cast at hl
    have hmul1 : ((k : ℝ) + 1) * Real.log 2 ≤ (k : ℝ) + 1 := by
      simpa using mul_le_mul_of_nonneg_left hlog2_le1 (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
    linarith only [hl, hmul1]
  have hk_ge_half_log : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ) := by linarith only [hk_gt_log, hlogn_ge16]
  have hk_le_2log : (k : ℝ) ≤ 2 * Real.log (n : ℝ) := nat_log2_le_two_real_log (by omega)
  let u : ℝ := (k : ℝ) ^ (1 / (c + 1)); let t : ℕ := Nat.floor u
  have hB_lt_log_pow : B < (Real.log (n : ℝ)) ^ (1 / (c + 1)) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hlogn_gt (show 0 < 1 / (c + 1) by positivity)
    rwa [← Real.rpow_mul (by linarith only [hB_ge16]), mul_one_div_cancel (by linarith only [hc]), Real.rpow_one] at h1
  have hu_ge_half_B : (1 / 2 : ℝ) * B ≤ u := by
    have hhalf_pow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / (c + 1)) := by
      have : (1 / (c + 1) : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith only [hc]) (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) this
    calc (1 / 2 : ℝ) * B ≤ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (1 / (c + 1)) :=
          mul_le_mul_of_nonneg_left hB_lt_log_pow.le (by norm_num)
      _ ≤ (1 / 2 : ℝ) ^ (1 / (c + 1)) * (Real.log (n : ℝ)) ^ (1 / (c + 1)) :=
          mul_le_mul_of_nonneg_right hhalf_pow (by positivity)
      _ = ((1 / 2 : ℝ) * Real.log (n : ℝ)) ^ (1 / (c + 1)) :=
          (Real.mul_rpow (by norm_num) (by linarith only [hlogn_ge16])).symm
      _ ≤ u := Real.rpow_le_rpow (by positivity) hk_ge_half_log (by positivity)
  have hu_ge8 : (8 : ℝ) ≤ u := by linarith only [hB_ge16, hu_ge_half_B]
  have ht2 : 2 ≤ t := Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ u by push_cast; linarith only [hu_ge8])
  have ht_le_u : (t : ℝ) ≤ u := Nat.floor_le (by positivity)
  have ht_ge_half_u : (1 / 2 : ℝ) * u ≤ (t : ℝ) := by linarith only [Nat.lt_floor_add_one u, hu_ge8]
  have hk_beta_ge4 : (4 : ℝ) ≤ (k : ℝ) ^ β := by
    have hB_pow : 2 * (4 : ℝ) ^ (1 / β) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    exact le_rpow_of_rpow_inv_le (by norm_num) hβ_pos (by linarith only [hB_pow, hB_le_log, hk_ge_half_log])
  have hk_split : u * (k : ℝ) ^ β = (k : ℝ) := by
    dsimp only [u, β]; rw [← Real.rpow_add (by exact_mod_cast (show 0 < k by omega)),
      show 1 / (c + 1) + c / (c + 1) = 1 by field_simp; ring, Real.rpow_one]
  have ht_hi : t ≤ k / 2 := by
    have h4t : 4 * (t : ℝ) ≤ (k : ℝ) :=
      (mul_le_mul hk_beta_ge4 ht_le_u (by positivity) (by positivity)).trans_eq (by rw [mul_comm, hk_split])
    have h4tN : 4 * t ≤ k := by exact_mod_cast h4t
    omega
  obtain ⟨f, hf, hp⟩ := sv21_hadamard_exists_of_t_bounds hk8 ht2 ht_hi
  let r := k / t + 2; refine ⟨f, hf, ?_⟩
  have hm_ge_M0 : M₀ ≤ r * 2 ^ (2 * t) := by
    have hB_M0 : 4 * (M₀ : ℝ) + 4 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
    have hM0_t : M₀ ≤ t := by
      exact_mod_cast (show (M₀ : ℝ) ≤ (t : ℝ) by linarith only [hB_M0, hu_ge_half_B, ht_ge_half_u])
    exact (hM0_t.trans ((by omega : t ≤ 2 * t).trans Nat.lt_two_pow_self.le)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hor_m := hM₀ (r * 2 ^ (2 * t)) hm_ge_M0
  have hr_le_k : r ≤ k := div_add_two_le_of_ge_eight hk8 ht2
  have hu_le_2log : u ≤ 2 * (Real.log (n : ℝ)) ^ (1 / (c + 1)) := by
    have h1 : u ≤ (2 * Real.log (n : ℝ)) ^ (1 / (c + 1)) := Real.rpow_le_rpow (by positivity) hk_le_2log (by positivity)
    have h2 : (2 : ℝ) ^ (1 / (c + 1)) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (div_le_one_of_le₀ (by linarith only [hc]) (by positivity))).trans_eq (Real.rpow_one 2)
    rw [Real.mul_rpow (by norm_num) (by linarith only [hlogn_ge16])] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hlog_arg : Real.log ((r * 2 ^ (2 * t) : ℕ) : ℝ) ≤ ((c + 3) * 2) * (Real.log (n : ℝ)) ^ (1 / (c + 1)) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.succ_pos (k / t + 1) : 0 < r)
    rw [Nat.cast_mul, Real.log_mul hr_pos.ne' (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog_u : Real.log u ≤ u := by
      simpa [Real.rpow_one] using log_le_rpow_div (show 1 ≤ u by linarith only [hu_ge8]) (by norm_num : (0 : ℝ) < 1)
    have hk_eq_u : (k : ℝ) = u ^ (c + 1) := by
      dsimp only [u]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith only [hc]), Real.rpow_one]
    have hlog_r : Real.log (r : ℝ) ≤ (c + 1) * u := by
      have h1 : Real.log (r : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hr_pos (by exact_mod_cast hr_le_k)
      rw [hk_eq_u, Real.log_rpow (by linarith only [hu_ge8])] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hlog_u (by positivity))
    have hlog_2t : ((2 * t : ℕ) : ℝ) * Real.log 2 ≤ 2 * u := by
      have h1 := mul_le_mul_of_nonneg_left hlog2_le1 (show (0 : ℝ) ≤ ((2 * t : ℕ) : ℝ) by positivity)
      push_cast at h1 ⊢; linarith only [h1, ht_le_u]
    calc Real.log (r : ℝ) + ↑(2 * t) * Real.log 2 ≤ (c + 1) * u + 2 * u := add_le_add hlog_r hlog_2t
      _ = (c + 3) * u := by ring
      _ ≤ (c + 3) * (2 * (Real.log (n : ℝ)) ^ (1 / (c + 1))) :=
          mul_le_mul_of_nonneg_left hu_le_2log (by linarith only [hc])
      _ = ((c + 3) * 2) * (Real.log (n : ℝ)) ^ (1 / (c + 1)) := by ring
  have hor_upper : (pdeg (orFn (r * 2 ^ (2 * t))) : ℝ) ≤
      ((c + 3) * 2) ^ (c + δ) * (Real.log (n : ℝ)) ^ (β + ε / 2) := by
    have h1le : 1 ≤ r * 2 ^ (2 * t) := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
    have hr1 := Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast h1le)) hlog_arg (show 0 ≤ c + δ by positivity)
    have hexp_eq : (1 / (c + 1)) * (c + δ) = β + ε / 2 := by
      dsimp only [δ, β]; field_simp [show c + 1 ≠ 0 by linarith]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith only [hlogn_ge16]), hexp_eq] at hr1
    exact hor_m.trans hr1
  have hr1_upper : (r : ℝ) + 1 ≤ 15 * (Real.log (n : ℝ)) ^ (β + ε / 2) := by
    have hdiv_le : ((k / t : ℕ) : ℝ) ≤ (k : ℝ) / (t : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < t by omega))]; exact_mod_cast Nat.div_mul_le_self k t
    have hk_div_t : (k : ℝ) / (t : ℝ) ≤ 2 * (k : ℝ) ^ β :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) ht_ge_half_u).trans_eq <| by
        rw [div_eq_iff (by linarith only [hu_ge8])]
        calc (k : ℝ) = u * (k : ℝ) ^ β := hk_split.symm
          _ = 2 * (k : ℝ) ^ β * (1 / 2 * u) := by ring
    have hk_beta_le : (k : ℝ) ^ β ≤ 2 * (Real.log (n : ℝ)) ^ (β + ε / 2) := by
      have h1 : (k : ℝ) ^ β ≤ (2 * Real.log (n : ℝ)) ^ β := Real.rpow_le_rpow (by positivity) hk_le_2log hβ_pos.le
      rw [Real.mul_rpow (by norm_num) (by linarith only [hlogn_ge16])] at h1
      have h2b : (2 : ℝ) ^ β ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (div_le_one_of_le₀ (by linarith only [hc]) (by positivity))).trans_eq (Real.rpow_one 2)
      have hlog_mono : (Real.log (n : ℝ)) ^ β ≤ (Real.log (n : ℝ)) ^ (β + ε / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogn_ge16]) (show β ≤ β + ε / 2 by linarith only [hε])
      exact h1.trans (mul_le_mul h2b hlog_mono (by positivity) (by norm_num))
    have h1_le : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (β + ε / 2) := (Real.rpow_zero (Real.log (n : ℝ))).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogn_ge16]) (show (0 : ℝ) ≤ β + ε / 2 by positivity))
    have hr_eq : (r : ℝ) + 1 = ((k / t : ℕ) : ℝ) + 3 := by dsimp only [r]; push_cast; ring
    linarith only [hr_eq, hdiv_le, hk_div_t, hk_beta_le, h1_le]
  have hpR : (pdeg f : ℝ) ≤ 3 * (pdeg (orFn (r * 2 ^ (2 * t))) : ℝ) + ((r : ℝ) + 1) := by
    have hcast : (pdeg f : ℝ) ≤ ((3 * pdeg (orFn (r * 2 ^ (2 * t))) + r + 1 : ℕ) : ℝ) := by exact_mod_cast hp
    push_cast at hcast; linarith only [hcast]
  have hCpow_le : Cpow ≤ (Real.log (n : ℝ)) ^ (ε / 2) := le_rpow_of_rpow_inv_le hCpow_pos (by positivity)
    (by simpa [one_div_div] using ((le_max_right _ _).trans (le_max_right _ _)).trans hB_le_log)
  have hcomb : (pdeg f : ℝ) ≤ Cpow * (Real.log (n : ℝ)) ^ (β + ε / 2) :=
    hpR.trans (by dsimp only [Cpow]; linarith only [hor_upper, hr1_upper])
  exact hcomb.trans ((mul_le_mul_of_nonneg_right hCpow_le (by positivity)).trans_eq
    (by rw [← Real.rpow_add (by linarith only [hlogn_ge16])]; dsimp only [β]; congr 1; ring))
end PNP.SV21TrulyNVariateProbDegreeTheorem
