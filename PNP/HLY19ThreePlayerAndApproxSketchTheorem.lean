/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HLY19AbelianChangAndFourierCore
import PNP.HLY19ModularTurnstileSketchCore
import PNP.CrootSisaskAlmostPeriodCore
import PNP.SandersBogolyubovRuzsaTheorem
import PNP.XORCommFourierSparsityCore
import PNP.HHLAffineSubspaceFourierCore
import PNP.INW94ROBPAndNetworkFoolingTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Three-Player `O(c^4)` Collapse, Purely-Real `ℓ₂` Sketching, & Appendix A PRG Order-Invariance

This module completes the formalization of Hosseini, Lovett, and Yaroslavtsev (*Optimality of
Linear Sketching Under Modular Updates*, *CCC 2019*, LIPIcs Vol. 137, Art. 13,
`doi:10.4230/LIPIcs.CCC.2019.13`, `doi:10.48550/arXiv.1809.09063`):

1. **Inlined Zero-Black-Box Schoen–Sisask `L^∞` Almost-Periodicity (`Lemma 13`, `[HLY19-E4]`):**
   - Proves `hly19_lemma13_schoen_sisask_linf` directly from
     `PNP.CrootSisaskAlmostPeriodCore` (`croot_sisask_almost_periods`,
     `avgMoment2m_iterConvUniform_sub_le`, `avg_pow_two_mul_le`),
     `PNP.SandersBogolyubovRuzsaTheorem` (`fourierCoeff_iterConvUniform`, `parseval_normInd`), and
     `PNP.HHLAffineSubspaceFourierCore.changs_lemma` with zero `Real.rpow` and zero external
     citations, bounding `‖h' * φ_{A₁} * φ_{A₂} * φ_V - h' * φ_{A₁} * φ_{A₂}‖_∞ ≤ ε` with
     `subspaceCodim V ≤ 65536 * ε⁻¹ ^ 2 * (Real.log (1 / (ε * α)) + 2) ^ 4`.
2. **Three-Player `O(c^4)` Exact `𝔽₂` Collapse (`Theorem 12`, `Theorem 3`):**
   - Generalizes transcript averaging to arbitrary `δ ∈ (0, 1]` (`transcript_averaging_delta`) and
     combines `Lemma 13` with coset majority derandomization and Yao minimax to prove
     `hly19_theorem12_three_player_f2_sketch_general` (`N = 2` prefix + referee = `3` players,
     error `≤ ε`), `hly19_theorem12_three_player_f2_sketch` (`ε = 1 / 100`, linear-junta cost
     `O((c + 1)^4)`), and linear-length (`3 * n`) XOR streaming collapse
     (`hly19_theorem3_linear_len_xor_streaming`).
3. **Purely-Real `ℓ₂` Approximate Sketching & `Q_M` Yao Minimax (`[HLY19-E2]`, `[HLY19-E6]`):**
   - Exhibits `thm14_published_complex_bug_witness` refuting the published `Theorem 14` complex
     phase mismatch (`cos(1 - π) < -1/2`) and `1 - 4 Re(...) = -3 < 0` inequality.
   - Replaces complex exponentials with purely-real `ℓ₂` expansion + Jensen's inequality +
     finite-grid `Q_M = {0, 1/M, ..., 1}` discretization (`M = 2 ^ N`), proving factor-1 MSE
     guarantees `ε + 6 * 2^{-(N / 8)}` in `hly19_theorem18_abelian_l2_approx_sketch`,
     `hly19_theorem14_f2_l2_approx_sketch`, and `hly19_theorem7_mod_p_l2_streaming`.
4. **Appendix A Commutative Permutation-Invariance & `INW '94` Contrast (`[HLY19-E6]`):**
   - Proves permutation invariance of modular linear sketches (`modular_sketch_permutation_invariant`,
     `appendixA_sorted_order_equivalence`), exhibits an order-sensitive streaming witness
     (`coordOrderWitness`), and bridges to `PNP.INW94ROBPAndNetworkFoolingTheorem`
     (`doi:10.1145/195058.195190`, `doi:10.1145/1147954.1147955`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HLY19ThreePlayerAndApproxSketchTheorem

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.HLY19AbelianChangAndFourierCore
open PNP.HLY19ModularTurnstileSketchCore
open PNP.XORCommFourierSparsityCore (vecZero vecXor vecZMod zmodToVec vecZModEquiv
  vecXor_comm vecXor_assoc vecXor_self vecXor_zero_left vecXor_zero_right vecXor_cancel_left
  vecXor_cancel_right sum_xor_shift walshCharF walshCharF_zero_left walshCharF_zero_right
  walshCharF_mul_right fourierCoeff fourier_inversion conv fourierCoeff_conv parseval_identity
  card_assignment f2Dot walshSignF boolZeroOne)
open PNP.CrootSisaskAlmostPeriodCore (supportFinset normInd convUniform iterConvUniform
  avgMoment2m avgMoment2m_nonneg translateFn sumsetBool fourierCoeff_boolZeroOne_zero_eq_card
  supportFinset_nonempty_iff convUniform_eq_conv_normInd avg_pow_two_mul_le
  croot_sisask_almost_periods avgMoment2m_iterConvUniform_sub_le)
open PNP.SandersBogolyubovRuzsaTheorem (fourierCoeff_normInd fourierCoeff_iterConvUniform
  parseval_normInd)
open PNP.HHLAffineSubspaceFourierCore (LinearSubspace subspaceDim subspaceCodim
  subspaceDim_add_subspaceCodim orthComp subspaceDim_orthComp orthComp_orthComp
  card_linearSubspace changs_lemma fourierCoeff_boolZeroOne_zero_bounds)
open PNP.INW94SpectralExpanderCore (avg)
open PNP.INW94RecursiveGeneratorCore (INWTower boolReal)
open PNP.INW94ROBPAndNetworkFoolingTheorem (ChainNetwork
  inw94_fools_bounded_comm_network inw94_rl_deterministic_space_sim
  inwEnumerationRegisterBits_le_sq)

/-! ## Section 1: Inlined Zero-Black-Box Schoen–Sisask `L^∞` Almost-Periodicity (`[HLY19-E4]`) -/

section SchoenSisaskLInf

/-- Right-inverse cancellation `vecZMod (zmodToVec v) = v` from `vecZModEquiv`. -/
@[simp] theorem vecZMod_zmodToVec {n : ℕ} (v : Fin n → ZMod 2) :
    vecZMod (zmodToVec v) = v :=
  (vecZModEquiv n).right_inv v

/-- Left-inverse cancellation `zmodToVec (vecZMod u) = u` from `vecZModEquiv`. -/
@[simp] theorem zmodToVec_vecZMod {n : ℕ} (u : Assignment n) :
    zmodToVec (vecZMod u) = u :=
  (vecZModEquiv n).left_inv u

/-- Normalized indicator of a linear subspace `V ⊆ 𝔽₂^n` over `Assignment n`. -/
noncomputable def subspaceBool {n : ℕ} (V : LinearSubspace n) : Assignment n → Bool :=
  fun x => @decide (vecZMod x ∈ V) (Classical.propDecidable _)

/-- Membership equivalence for `subspaceBool V x = true`. -/
theorem subspaceBool_eq_true_iff {n : ℕ} (V : LinearSubspace n) (x : Assignment n) :
    subspaceBool V x = true ↔ vecZMod x ∈ V := by
  dsimp only [subspaceBool]
  exact @decide_eq_true_iff (vecZMod x ∈ V) (Classical.propDecidable _)

/-- `subspaceBool V` is always nonempty because `0 ∈ V`. -/
theorem supportFinset_subspaceBool_nonempty {n : ℕ} (V : LinearSubspace n) :
    (supportFinset (subspaceBool V)).Nonempty := by
  refine ⟨vecZero n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [subspaceBool_eq_true_iff, XORCommFourierSparsityCore.vecZMod_zero]
  exact V.zero_mem

/-- Numerical bound `Real.exp 1 < 3`. -/
theorem exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

/-- Numerical bound `1 / 2 < Real.log 2`. -/
theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Numerical bound `Real.log 2 ≤ 1`. -/
theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_two_lt_d9]

/-- Numerical bound `Real.log 6 < 2` via `6 < 2.7^2 < exp 2`. -/
theorem log_six_lt_two : Real.log 6 < 2 := by
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp2 : (6 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2

/-- Numerical bound `Real.log 100 < 5` via `100 < 2.7^5 < exp 5`. -/
theorem log_hundred_lt_five : Real.log 100 < 5 := by
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp5 : (2.7 : ℝ) ^ 5 < Real.exp 5 := by
    calc
      (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      _ = Real.exp ((5 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 5).symm
      _ = Real.exp 5 := by norm_num
  have h100 : (100 : ℝ) < (2.7 : ℝ) ^ 5 := by norm_num
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (h100.trans hexp5)

/-- Commutativity of `conv ℝ` over `Assignment n` (`vecXor x y = vecXor y x`). -/
theorem conv_comm_f2 {n : ℕ} (f g : Assignment n → ℝ) (x : Assignment n) :
    conv ℝ f g x = conv ℝ g f x := by
  dsimp only [conv]
  congr 1
  rw [← sum_xor_shift x (fun z => f z * g (vecXor z x))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [vecXor_cancel_right y x, vecXor_comm y x, mul_comm]

/-- Function-level commutativity of `conv ℝ` over `Assignment n`. -/
theorem conv_comm_f2_fn {n : ℕ} (f g : Assignment n → ℝ) :
    conv ℝ f g = conv ℝ g f :=
  funext (conv_comm_f2 f g)

/-- Associativity of `conv ℝ` over `Assignment n` via Fourier inversion. -/
theorem conv_assoc_f2 {n : ℕ} (f g k : Assignment n → ℝ) (x : Assignment n) :
    conv ℝ (conv ℝ f g) k x = conv ℝ f (conv ℝ g k) x := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [fourier_inversion h2 (conv ℝ (conv ℝ f g) k) x,
    fourier_inversion h2 (conv ℝ f (conv ℝ g k)) x]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_conv, fourierCoeff_conv, fourierCoeff_conv, fourierCoeff_conv]
  ring

/-- Function-level associativity of `conv ℝ` over `Assignment n`. -/
theorem conv_assoc_f2_fn {n : ℕ} (f g k : Assignment n → ℝ) :
    conv ℝ (conv ℝ f g) k = conv ℝ f (conv ℝ g k) :=
  funext (conv_assoc_f2 f g k)

/-- Convolution with `normInd (subspaceBool V)` equals uniform expectation over
`supportFinset (subspaceBool V)`. -/
theorem conv_normInd_subspaceBool_eq_avg {n : ℕ} (F : Assignment n → ℝ) (V : LinearSubspace n)
    (w : Assignment n) :
    conv ℝ F (normInd (subspaceBool V)) w =
      ((supportFinset (subspaceBool V)).card : ℝ)⁻¹ *
        ∑ v ∈ supportFinset (subspaceBool V), F (vecXor w v) :=
  (convUniform_eq_conv_normInd F (subspaceBool V) (supportFinset_subspaceBool_nonempty V) w).symm

/-- Convolution with `normInd (subspaceBool V)` is invariant under XOR-shifts in `V`. -/
theorem conv_subspaceBool_invariant {n : ℕ} (F : Assignment n → ℝ) (V : LinearSubspace n)
    (w : Assignment n) (h : Fin n → ZMod 2) (hh : h ∈ V) :
    conv ℝ F (normInd (subspaceBool V)) (vecXor w (zmodToVec h)) =
      conv ℝ F (normInd (subspaceBool V)) w := by
  rw [conv_normInd_subspaceBool_eq_avg, conv_normInd_subspaceBool_eq_avg]
  congr 1
  refine Finset.sum_bij (fun v _ => vecXor v (zmodToVec h))
    (fun v hv => by
      rw [supportFinset, Finset.mem_filter, subspaceBool_eq_true_iff] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [XORCommFourierSparsityCore.vecZMod_xor, vecZMod_zmodToVec]
      exact V.add_mem hv.2 hh)
    (fun _ _ _ _ heq => by
      have h' := congrArg (fun u => vecXor u (zmodToVec h)) heq
      simpa [vecXor_cancel_right] using h')
    (fun v hv => ⟨vecXor v (zmodToVec h), by
      rw [supportFinset, Finset.mem_filter, subspaceBool_eq_true_iff] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [XORCommFourierSparsityCore.vecZMod_xor, vecZMod_zmodToVec]
      exact V.add_mem hv.2 hh, by rw [vecXor_cancel_right]⟩)
    (fun v _ => by
      congr 1
      rw [vecXor_assoc, vecXor_comm (zmodToVec h) v])

/-- **Inlined Zero-Black-Box Schoen–Sisask `L^∞` Almost-Periodicity (`Lemma 13`, `[HLY19-E4]`):**
For any `h' : Assignment n → ℝ` with `|h' x| ≤ 1`, nonempty `A₁, A₂ : Assignment n → Bool`
both of density `≥ α > 0`, and any `ε ∈ (0, 1]`, there exists a linear subspace
`V : LinearSubspace n` of codimension
`subspaceCodim V ≤ 65536 * ε⁻¹ ^ 2 * (Real.log (1 / (ε * α)) + 2) ^ 4` such that for every
`w : Assignment n`, `|(h' * φ_{A₁} * φ_{A₂} * φ_V)(w) - (h' * φ_{A₁} * φ_{A₂})(w)| ≤ ε`. -/
theorem hly19_lemma13_schoen_sisask_linf {n : ℕ} (h' : Assignment n → ℝ)
    (hh' : ∀ x : Assignment n, |h' x| ≤ 1) (A₁ A₂ : Assignment n → Bool)
    (hA₁ : (supportFinset A₁).Nonempty) (hA₂ : (supportFinset A₂).Nonempty)
    {α ε : ℝ} (hα_pos : 0 < α)
    (hα₁ : α ≤ fourierCoeff ℝ (boolZeroOne ℝ A₁) (vecZero n))
    (hα₂ : α ≤ fourierCoeff ℝ (boolZeroOne ℝ A₂) (vecZero n))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ V : LinearSubspace n,
      (subspaceCodim V : ℝ) ≤
        65536 * ε⁻¹ ^ 2 * (Real.log (1 / (ε * α)) + 2) ^ 4 ∧
      ∀ w : Assignment n,
        |conv ℝ (conv ℝ (conv ℝ h' (normInd A₁)) (normInd A₂)) (normInd (subspaceBool V)) w -
          conv ℝ (conv ℝ h' (normInd A₁)) (normInd A₂) w| ≤ ε := by
  classical
  let α₁ := fourierCoeff ℝ (boolZeroOne ℝ A₁) (vecZero n)
  let α₂ := fourierCoeff ℝ (boolZeroOne ℝ A₂) (vecZero n)
  have hα₁_le : α₁ ≤ 1 := (fourierCoeff_boolZeroOne_zero_bounds A₁).2
  have hα₂_le : α₂ ≤ 1 := (fourierCoeff_boolZeroOne_zero_bounds A₂).2
  have hα_le : α ≤ 1 := hα₁.trans hα₁_le
  have hα₁_pos : 0 < α₁ := lt_of_lt_of_le hα_pos hα₁
  have hα₂_pos : 0 < α₂ := lt_of_lt_of_le hα_pos hα₂
  have hεα_pos : 0 < ε * α := mul_pos hε_pos hα_pos
  have hεα_le : ε * α ≤ 1 := by
    calc
      ε * α ≤ 1 * α := mul_le_mul_of_nonneg_right hε_le hα_pos.le
      _ = α := one_mul _
      _ ≤ 1 := hα_le
  have hlogα_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα_pos).mpr hα_le)
  have hlogεα_nn : 0 ≤ Real.log (1 / (ε * α)) :=
    Real.log_nonneg ((one_le_div hεα_pos).mpr hεα_le)
  have hlog_mono : Real.log (1 / α) ≤ Real.log (1 / (ε * α)) :=
    Real.log_le_log (one_div_pos.mpr hα_pos)
      (one_div_le_one_div_of_le hεα_pos (mul_le_of_le_one_left hα_pos.le hε_le))
  set L : ℝ := Real.log (1 / (ε * α)) + 2
  have hL_ge2 : 2 ≤ L := by dsimp only [L]; linarith
  have hlog2_le1 : Real.log 2 ≤ 1 := log_two_le_one
  have hlogα_le_L : Real.log (1 / α) ≤ L := by dsimp only [L]; linarith
  set m : ℕ := Nat.floor (Real.log (2 / α)) + 1
  set r : ℕ := Nat.floor (Real.log (6 / (ε * α)) / Real.log 2) + 1
  set k : ℕ := Nat.ceil (864 * (m : ℝ) * (r : ℝ) ^ 2 / ε ^ 2) + 1
  have hm_pos : 1 ≤ m := by omega
  have hr_pos : 1 ≤ r := by omega
  have hk_pos : 1 ≤ k := by omega
  have hm_ge_log : Real.log (2 / α) ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log (2 / α))
    dsimp only [m]; push_cast; linarith
  have hm_le_L : (m : ℝ) ≤ L := by
    have h2α_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg ((one_le_div hα_pos).mpr (by linarith))
    have hfl := Nat.floor_le h2α_nn
    have hsplit : Real.log (2 / α) = Real.log 2 + Real.log (1 / α) := by
      rw [show (2 / α : ℝ) = 2 * (1 / α) by ring, Real.log_mul (by norm_num) (by positivity)]
    dsimp only [m, L]; push_cast; linarith
  have hr_ge_div : Real.log (6 / (ε * α)) / Real.log 2 ≤ (r : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log (6 / (ε * α)) / Real.log 2)
    dsimp only [r]; push_cast; linarith
  have hr_le_3L : (r : ℝ) ≤ 3 * L := by
    have h6_pos : (1 : ℝ) ≤ 6 / (ε * α) := (one_le_div hεα_pos).mpr (by linarith)
    have h6_nn : 0 ≤ Real.log (6 / (ε * α)) := Real.log_nonneg h6_pos
    have hlog2_pos : 0 < Real.log 2 := by linarith [half_lt_log_two]
    have hdiv_nn : 0 ≤ Real.log (6 / (ε * α)) / Real.log 2 := div_nonneg h6_nn hlog2_pos.le
    have hfl := Nat.floor_le hdiv_nn
    have hsplit : Real.log (6 / (ε * α)) = Real.log 6 + Real.log (1 / (ε * α)) := by
      rw [show (6 / (ε * α) : ℝ) = 6 * (1 / (ε * α)) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    have hnum_lt : Real.log (6 / (ε * α)) < L := by
      have h6 := log_six_lt_two
      dsimp only [L]; linarith
    have hdiv_lt : Real.log (6 / (ε * α)) / Real.log 2 < 2 * L := by
      have hhalf : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
      have hinv : (Real.log 2)⁻¹ < 2 := by
        rw [inv_lt_iff_one_lt_mul₀ hlog2_pos]
        linarith
      calc
        Real.log (6 / (ε * α)) / Real.log 2
            = Real.log (6 / (ε * α)) * (Real.log 2)⁻¹ := div_eq_mul_inv _ _
        _ < L * 2 := mul_lt_mul' hnum_lt.le hinv (by positivity) (by linarith)
        _ = 2 * L := mul_comm _ _
    dsimp only [r]; push_cast; linarith
  have hinvα_le_3m : 2 / α ≤ (3 : ℝ) ^ m := by
    have hexp : 2 / α = Real.exp (Real.log (2 / α)) := (Real.exp_log (by positivity)).symm
    rw [hexp]
    calc
      Real.exp (Real.log (2 / α)) ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr hm_ge_log
      _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_three.le m
  have htwo_r_ge : 6 / (ε * α) ≤ (2 : ℝ) ^ r := by
    have hlog2_pos : 0 < Real.log 2 := by linarith [half_lt_log_two]
    have hmul : Real.log (6 / (ε * α)) ≤ (r : ℝ) * Real.log 2 := by
      rwa [div_le_iff₀ hlog2_pos] at hr_ge_div
    have hexp_le := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp_le
    exact hexp_le
  have hhalf_r_le : (1 / 2 : ℝ) ^ r ≤ ε * α / 6 := by
    calc
      (1 / 2 : ℝ) ^ r = ((2 : ℝ) ^ r)⁻¹ := by simp [one_div, inv_pow]
      _ ≤ (6 / (ε * α))⁻¹ := inv_anti₀ (by positivity) htwo_r_ge
      _ = ε * α / 6 := by field_simp [hε_pos.ne', hα_pos.ne']
  have hsqrt_le : Real.sqrt (1 / α₁) ≤ 1 / α := by
    have h1 : 1 / α₁ ≤ 1 / α := one_div_le_one_div_of_le hα_pos hα₁
    have h2 : 1 / α ≤ (1 / α) ^ 2 := by
      have hge1 : 1 ≤ 1 / α := (one_le_div hα_pos).mpr hα_le
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h1.trans h2⟩
  let S_all : Assignment n → Bool := fun _ => true
  have hS_all : (supportFinset S_all).Nonempty := ⟨vecZero n, by simp [supportFinset, S_all]⟩
  have hS_all_card : (supportFinset S_all).card = 2 ^ n := by
    have hfilt : supportFinset S_all = Finset.univ := by
      ext x; simp [supportFinset, S_all]
    rw [hfilt, Finset.card_univ, card_assignment]
  let g : Assignment n → ℝ := convUniform h' A₂
  obtain ⟨T, hT, _, hTcard_nat, hTalmost⟩ :=
    croot_sisask_almost_periods h' A₂ S_all hA₂ hS_all hk_pos hm_pos
  set τ : ℝ := fourierCoeff ℝ (boolZeroOne ℝ T) (vecZero n)
  have hτ_pos : 0 < τ := (supportFinset_nonempty_iff T).mp hT
  have hτ_lb : (1 / 2 : ℝ) * α ^ k ≤ τ := by
    have hsumset_le : (supportFinset (sumsetBool A₂ S_all)).card ≤ 2 ^ n := by
      calc
        (supportFinset (sumsetBool A₂ S_all)).card ≤ Fintype.card (Assignment n) :=
          Finset.card_le_univ _
        _ = 2 ^ n := card_assignment n
    have hnat : (2 ^ n) * (supportFinset A₂).card ^ k ≤
        2 * (supportFinset T).card * (2 ^ n) ^ k := by
      calc
        2 ^ n * (supportFinset A₂).card ^ k
            = (supportFinset S_all).card * (supportFinset A₂).card ^ k := by rw [hS_all_card]
        _ ≤ 2 * (supportFinset T).card * (supportFinset (sumsetBool A₂ S_all)).card ^ k :=
            hTcard_nat
        _ ≤ 2 * (supportFinset T).card * (2 ^ n) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsumset_le k)
    have hreal : (2 ^ n : ℝ) * ((supportFinset A₂).card : ℝ) ^ k ≤
        2 * ((supportFinset T).card : ℝ) * (2 ^ n : ℝ) ^ k := by exact_mod_cast hnat
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hα₂_eq : α₂ = ((supportFinset A₂).card : ℝ) / (2 ^ n : ℝ) := by
      dsimp only [α₂]; exact fourierCoeff_boolZeroOne_zero_eq_card A₂
    have hτ_eq : τ = ((supportFinset T).card : ℝ) / (2 ^ n : ℝ) := by
      dsimp only [τ]; exact fourierCoeff_boolZeroOne_zero_eq_card T
    have hτ_α₂ : (1 / 2 : ℝ) * α₂ ^ k ≤ τ := by
      rw [hτ_eq, hα₂_eq, div_pow, le_div_iff₀ h2n_pos]
      have h2nk_pos : (0 : ℝ) < (2 ^ n : ℝ) ^ k := by positivity
      calc
        (1 / 2 : ℝ) * (((supportFinset A₂).card : ℝ) ^ k / (2 ^ n : ℝ) ^ k) * (2 ^ n : ℝ)
            = ((2 ^ n : ℝ) * ((supportFinset A₂).card : ℝ) ^ k) / (2 * (2 ^ n : ℝ) ^ k) := by
              field_simp [h2nk_pos.ne']
        _ ≤ (2 * ((supportFinset T).card : ℝ) * (2 ^ n : ℝ) ^ k) / (2 * (2 ^ n : ℝ) ^ k) :=
              div_le_div_of_nonneg_right hreal (by positivity)
        _ = ((supportFinset T).card : ℝ) := by field_simp [h2nk_pos.ne']
    have hpow : α ^ k ≤ α₂ ^ k := pow_le_pow_left₀ hα_pos.le hα₂ k
    exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans hτ_α₂
  let Λ : Finset (Assignment n) :=
    Finset.univ.filter fun S : Assignment n =>
      (1 / 2 : ℝ) * τ ≤ |fourierCoeff ℝ (boolZeroOne ℝ T) S|
  let W : LinearSubspace n :=
    Submodule.span (ZMod 2) ((Λ.image vecZMod : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2))
  let V : LinearSubspace n := orthComp W
  refine ⟨V, ?_, ?_⟩
  · have hcodim_eq : subspaceCodim V = subspaceDim W := by
      rw [← subspaceDim_orthComp V, orthComp_orthComp W]
    have hchang := changs_lemma T (by norm_num : (0 : ℝ) ≤ 1 / 2) Λ hτ_pos
      (fun S hS => (Finset.mem_filter.mp hS).2)
    change (subspaceDim W : ℝ) * (1 / 2 : ℝ) ^ 2 ≤ 2 * Real.log (1 / τ) at hchang
    have hcod_8 : (subspaceCodim V : ℝ) ≤ 8 * Real.log (1 / τ) := by
      rw [hcodim_eq]
      linarith [hchang]
    have hk_ub : (k : ℝ) ≤ 7776 * ε⁻¹ ^ 2 * L ^ 3 + 2 := by
      have harg_nn : 0 ≤ 864 * (m : ℝ) * (r : ℝ) ^ 2 / ε ^ 2 := by positivity
      have hceil := Nat.ceil_lt_add_one harg_nn
      have hratio : 864 * (m : ℝ) * (r : ℝ) ^ 2 / ε ^ 2 ≤ 7776 * ε⁻¹ ^ 2 * L ^ 3 := by
        have hr2 : (r : ℝ) ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ (by positivity) hr_le_3L 2
        have hmr : (m : ℝ) * (r : ℝ) ^ 2 ≤ L * (3 * L) ^ 2 :=
          mul_le_mul hm_le_L hr2 (by positivity) (by positivity)
        calc
          864 * (m : ℝ) * (r : ℝ) ^ 2 / ε ^ 2
              = 864 * ε⁻¹ ^ 2 * ((m : ℝ) * (r : ℝ) ^ 2) := by
                rw [div_eq_mul_inv, inv_pow]; ring
          _ ≤ 864 * ε⁻¹ ^ 2 * (L * (3 * L) ^ 2) :=
              mul_le_mul_of_nonneg_left hmr (by positivity)
          _ = 7776 * ε⁻¹ ^ 2 * L ^ 3 := by ring
      have hceil_le : (Nat.ceil (864 * (m : ℝ) * (r : ℝ) ^ 2 / ε ^ 2) : ℝ) ≤
          7776 * ε⁻¹ ^ 2 * L ^ 3 + 1 := hceil.le.trans (add_le_add hratio le_rfl)
      calc
        (k : ℝ) = (Nat.ceil (864 * (m : ℝ) * (r : ℝ) ^ 2 / ε ^ 2) : ℝ) + 1 := by
          dsimp only [k]; push_cast; rfl
        _ ≤ 7776 * ε⁻¹ ^ 2 * L ^ 3 + 2 := by linarith
    have hinvτ : 1 / τ ≤ 2 * (1 / α) ^ k := by
      have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) * α ^ k := by positivity
      have h1 := one_div_le_one_div_of_le hpos1 hτ_lb
      have h2 : 1 / ((1 / 2 : ℝ) * α ^ k) = 2 * (1 / α) ^ k := by
        rw [one_div_pow]; field_simp [hα_pos.ne']
      rwa [h2] at h1
    have hlogτ : Real.log (1 / τ) ≤ Real.log 2 + (k : ℝ) * Real.log (1 / α) := by
      have hl := Real.log_le_log (by positivity) hinvτ
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
      exact hl
    have hinvε_ge1 : 1 ≤ ε⁻¹ ^ 2 := by
      have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε_le
      exact one_le_pow₀ h1
    have hL_ge1 : 1 ≤ L := by linarith [hL_ge2]
    have hL3_ge1 : 1 ≤ L ^ 3 := one_le_pow₀ hL_ge1
    have hL4_ge1 : 1 ≤ L ^ 4 := one_le_pow₀ hL_ge1
    have h1_le : 1 ≤ ε⁻¹ ^ 2 * L ^ 4 :=
      one_le_mul_of_one_le_of_one_le hinvε_ge1 hL4_ge1
    have hεL3_ge1 : 1 ≤ ε⁻¹ ^ 2 * L ^ 3 :=
      one_le_mul_of_one_le_of_one_le hinvε_ge1 hL3_ge1
    have hL_nn : 0 ≤ L := by positivity
    have h2L_le : 2 * L ≤ 2 * ε⁻¹ ^ 2 * L ^ 4 := by
      calc
        2 * L = 2 * 1 * L := by ring
        _ ≤ 2 * (ε⁻¹ ^ 2 * L ^ 3) * L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεL3_ge1 (by norm_num)) hL_nn
        _ = 2 * ε⁻¹ ^ 2 * L ^ 4 := by ring
    have hk_log : (k : ℝ) * Real.log (1 / α) ≤ (7776 * ε⁻¹ ^ 2 * L ^ 3 + 2) * L :=
      mul_le_mul hk_ub hlogα_le_L hlogα_nn (by positivity)
    have hcomb : Real.log (1 / τ) ≤ 7779 * ε⁻¹ ^ 2 * L ^ 4 := by
      calc
        Real.log (1 / τ) ≤ Real.log 2 + (k : ℝ) * Real.log (1 / α) := hlogτ
        _ ≤ 1 + (7776 * ε⁻¹ ^ 2 * L ^ 3 + 2) * L := add_le_add hlog2_le1 hk_log
        _ = 7776 * ε⁻¹ ^ 2 * L ^ 4 + 2 * L + 1 := by ring
        _ ≤ 7776 * ε⁻¹ ^ 2 * L ^ 4 + 2 * ε⁻¹ ^ 2 * L ^ 4 + ε⁻¹ ^ 2 * L ^ 4 :=
            add_le_add (add_le_add le_rfl h2L_le) h1_le
        _ = 7779 * ε⁻¹ ^ 2 * L ^ 4 := by ring
    calc
      (subspaceCodim V : ℝ) ≤ 8 * Real.log (1 / τ) := hcod_8
      _ ≤ 8 * (7779 * ε⁻¹ ^ 2 * L ^ 4) := mul_le_mul_of_nonneg_left hcomb (by norm_num)
      _ = 62232 * ε⁻¹ ^ 2 * L ^ 4 := by ring
      _ ≤ 65536 * ε⁻¹ ^ 2 * L ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
            (by positivity)
  · intro w
    let gr : Assignment n → ℝ := iterConvUniform g T r
    let Q1 : Assignment n → ℝ := fun u => conv ℝ g (normInd A₁) u
    let Q2 : Assignment n → ℝ := fun u => conv ℝ gr (normInd A₁) u
    have hQ12_diff : ∀ u : Assignment n, |Q1 u - Q2 u| ≤ ε / 3 := by
      intro u
      have hdiff_eq : Q1 u - Q2 u =
          ((supportFinset A₁).card : ℝ)⁻¹ *
            ∑ a ∈ supportFinset A₁, (g (vecXor u a) - gr (vecXor u a)) := by
        dsimp only [Q1, Q2]
        rw [← convUniform_eq_conv_normInd g A₁ hA₁ u, ← convUniform_eq_conv_normInd gr A₁ hA₁ u]
        dsimp only [convUniform]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hpow_le : (Q1 u - Q2 u) ^ (2 * m) ≤
          (1 / α₁) * avgMoment2m m (fun x => gr x - g x) := by
        rw [hdiff_eq]
        refine (avg_pow_two_mul_le (supportFinset A₁) hA₁ m _).trans ?_
        have hcardA₁_pos : (0 : ℝ) < ((supportFinset A₁).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hA₁
        have hsum_le : ∑ a ∈ supportFinset A₁, (g (vecXor u a) - gr (vecXor u a)) ^ (2 * m) ≤
            ∑ x : Assignment n, (gr (vecXor x u) - g (vecXor x u)) ^ (2 * m) := by
          have hflip : ∀ a : Assignment n,
              (g (vecXor u a) - gr (vecXor u a)) ^ (2 * m) =
              (gr (vecXor a u) - g (vecXor a u)) ^ (2 * m) := by
            intro a
            rw [vecXor_comm u a, ← neg_sub (gr (vecXor a u)), pow_mul, pow_mul, neg_sq]
          simp_rw [hflip]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)
        rw [sum_xor_shift u (fun x => (gr x - g x) ^ (2 * m))] at hsum_le
        have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcardA₁_pos.le)
        refine hmul.trans_eq ?_
        dsimp only [α₁, avgMoment2m]
        rw [fourierCoeff_boolZeroOne_zero_eq_card A₁]
        have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
        field_simp [hcardA₁_pos.ne', h2n]
      have hmom_h' : avgMoment2m m h' ≤ 1 := by
        dsimp only [avgMoment2m]
        have hle : ∑ x : Assignment n, h' x ^ (2 * m) ≤ ∑ _x : Assignment n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [pow_mul, ← sq_abs, ← pow_mul]
          exact pow_le_one₀ (abs_nonneg _) (hh' x)
        rw [Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul, mul_one] at hle
        push_cast at hle
        calc
          (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, h' x ^ (2 * m)
              ≤ (2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ) := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      have hmom_gr : avgMoment2m m (fun x => gr x - g x) ≤
          2 * ((32 * (m : ℝ) * (r : ℝ) ^ 2 / (k : ℝ)) ^ m) := by
        have hiter := avgMoment2m_iterConvUniform_sub_le g T hT
          (2 * (32 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m h')
          (mul_nonneg (by positivity) (avgMoment2m_nonneg m h')) hTalmost r hr_pos
        refine hiter.trans ?_
        have h1 : (r : ℝ) ^ (2 * m) * (2 * (32 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m h') ≤
            (r : ℝ) ^ (2 * m) * (2 * (32 * (m : ℝ) / (k : ℝ)) ^ m * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmom_h' (by positivity))
            (by positivity)
        refine h1.trans_eq ?_
        calc
          (r : ℝ) ^ (2 * m) * (2 * (32 * (m : ℝ) / (k : ℝ)) ^ m * 1)
              = 2 * (((r : ℝ) ^ 2) ^ m * (32 * (m : ℝ) / (k : ℝ)) ^ m) := by rw [pow_mul]; ring
          _ = 2 * ((32 * (m : ℝ) * (r : ℝ) ^ 2 / (k : ℝ)) ^ m) := by
              rw [← mul_pow]; congr 2; ring
      have hratio_k : 96 * (m : ℝ) * (r : ℝ) ^ 2 / (k : ℝ) ≤ (ε / 3) ^ 2 := by
        have hk_ge : 864 * (m : ℝ) * (r : ℝ) ^ 2 / ε ^ 2 ≤ (k : ℝ) := by
          have h1 : 864 * (m : ℝ) * (r : ℝ) ^ 2 / ε ^ 2 ≤
              (Nat.ceil (864 * (m : ℝ) * (r : ℝ) ^ 2 / ε ^ 2) : ℝ) := Nat.le_ceil _
          dsimp only [k]; push_cast; linarith
        have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
        have hmul_k := mul_le_mul_of_nonneg_left hk_ge (by positivity : 0 ≤ ε ^ 2 / 9)
        have hcalc : (ε ^ 2 / 9) * (864 * (m : ℝ) * (r : ℝ) ^ 2 / ε ^ 2) =
            96 * (m : ℝ) * (r : ℝ) ^ 2 := by
          field_simp [hε_pos.ne']; ring
        rw [hcalc] at hmul_k
        rw [div_le_iff₀ hk_pos_r]
        linarith
      have h2α₁ : 2 / α₁ ≤ (3 : ℝ) ^ m :=
        (div_le_div_of_nonneg_left (by norm_num) hα_pos hα₁).trans hinvα_le_3m
      have hpow_eps : (Q1 u - Q2 u) ^ (2 * m) ≤ (ε / 3) ^ (2 * m) := by
        calc
          (Q1 u - Q2 u) ^ (2 * m)
              ≤ (1 / α₁) * (2 * ((32 * (m : ℝ) * (r : ℝ) ^ 2 / (k : ℝ)) ^ m)) :=
                hpow_le.trans (mul_le_mul_of_nonneg_left hmom_gr (by positivity))
          _ = (2 / α₁) * ((32 * (m : ℝ) * (r : ℝ) ^ 2 / (k : ℝ)) ^ m) := by ring
          _ ≤ (3 : ℝ) ^ m * ((32 * (m : ℝ) * (r : ℝ) ^ 2 / (k : ℝ)) ^ m) :=
                mul_le_mul_of_nonneg_right h2α₁ (by positivity)
          _ = (96 * (m : ℝ) * (r : ℝ) ^ 2 / (k : ℝ)) ^ m := by
                rw [← mul_pow]; congr 1; ring
          _ ≤ ((ε / 3) ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hratio_k m
          _ = (ε / 3) ^ (2 * m) := (pow_mul _ 2 m).symm
      have habs_pow : |Q1 u - Q2 u| ^ (2 * m) ≤ (ε / 3) ^ (2 * m) := by
        rwa [pow_mul, sq_abs, ← pow_mul]
      by_contra hgt
      push Not at hgt
      have hlt : (ε / 3) ^ (2 * m) < |Q1 u - Q2 u| ^ (2 * m) :=
        pow_lt_pow_left₀ hgt (by positivity) (by omega)
      linarith
    have hQ2_fourier : ∀ u : Assignment n,
        Q2 u = ∑ S : Assignment n,
          fourierCoeff ℝ g S * fourierCoeff ℝ (normInd A₁) S *
            fourierCoeff ℝ (normInd T) S ^ r * walshCharF ℝ S u := by
      intro u
      have hconv_eq : Q2 u = conv ℝ (normInd A₁) gr u := conv_comm_f2 _ _ _
      rw [hconv_eq, fourier_inversion (by norm_num : (2 : ℝ) ≠ 0) (conv ℝ (normInd A₁) gr) u]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [fourierCoeff_conv, fourierCoeff_iterConvUniform g T hT S r]
      ring
    have hQ2_diff : ∀ (u v : Assignment n), vecZMod v ∈ V →
        |Q2 u - Q2 (vecXor u v)| ≤ ε / 3 := by
      intro u v hv
      rw [hQ2_fourier u, hQ2_fourier (vecXor u v), ← Finset.sum_sub_distrib]
      have hchar_Λ : ∀ S ∈ Λ, walshCharF ℝ S v = 1 := by
        intro S hS
        have hSspan : vecZMod S ∈ W :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem vecZMod hS))
        have hdot0 : dotProduct (vecZMod v) (vecZMod S) = 0 := hv (vecZMod S) hSspan
        have hdotf : f2Dot S v = false := by
          dsimp only [f2Dot]
          rw [dotProduct_comm, hdot0]; decide
        simp [walshCharF, walshSignF, hdotf]
      have hterm_le : ∀ S : Assignment n,
          |fourierCoeff ℝ g S * fourierCoeff ℝ (normInd A₁) S *
              fourierCoeff ℝ (normInd T) S ^ r * walshCharF ℝ S u -
           fourierCoeff ℝ g S * fourierCoeff ℝ (normInd A₁) S *
              fourierCoeff ℝ (normInd T) S ^ r * walshCharF ℝ S (vecXor u v)| ≤
          2 * (1 / 2 : ℝ) ^ r * (|fourierCoeff ℝ g S| * |fourierCoeff ℝ (normInd A₁) S|) := by
        intro S
        have hfac : fourierCoeff ℝ g S * fourierCoeff ℝ (normInd A₁) S *
              fourierCoeff ℝ (normInd T) S ^ r * walshCharF ℝ S u -
            fourierCoeff ℝ g S * fourierCoeff ℝ (normInd A₁) S *
              fourierCoeff ℝ (normInd T) S ^ r * walshCharF ℝ S (vecXor u v) =
            fourierCoeff ℝ g S * fourierCoeff ℝ (normInd A₁) S *
              fourierCoeff ℝ (normInd T) S ^ r *
              (walshCharF ℝ S u * (1 - walshCharF ℝ S v)) := by
          rw [← walshCharF_mul_right ℝ S u v]; ring
        rw [hfac]
        by_cases hS : S ∈ Λ
        · rw [hchar_Λ S hS, sub_self, mul_zero, mul_zero, abs_zero]
          positivity
        · have hlt_half : |fourierCoeff ℝ (normInd T) S| ≤ 1 / 2 := by
            have hnot : ¬ ((1 / 2 : ℝ) * τ ≤ |fourierCoeff ℝ (boolZeroOne ℝ T) S|) := by
              simpa [Λ] using hS
            rw [fourierCoeff_normInd T hT S, abs_div, abs_of_pos hτ_pos, div_le_iff₀ hτ_pos]
            linarith
          have hpow_half : |fourierCoeff ℝ (normInd T) S| ^ r ≤ (1 / 2 : ℝ) ^ r :=
            pow_le_pow_left₀ (abs_nonneg _) hlt_half r
          have hwu : |walshCharF ℝ S u| = 1 := by
            dsimp only [walshCharF, walshSignF]; cases f2Dot S u <;> simp
          have hwv : |walshCharF ℝ S v| = 1 := by
            dsimp only [walshCharF, walshSignF]; cases f2Dot S v <;> simp
          have h1sub : |walshCharF ℝ S u * (1 - walshCharF ℝ S v)| ≤ 2 := by
            rw [abs_mul, hwu, one_mul]
            exact (abs_sub 1 _).trans (by rw [abs_one, hwv]; norm_num)
          rw [abs_mul, abs_mul, abs_mul, abs_pow]
          have h1 := mul_le_mul hpow_half h1sub (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg (fourierCoeff ℝ g S))
            (abs_nonneg (fourierCoeff ℝ (normInd A₁) S)))
          linarith
      have hcs : ∑ S : Assignment n, |fourierCoeff ℝ g S| * |fourierCoeff ℝ (normInd A₁) S| ≤
          Real.sqrt (1 / α₁) := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Assignment n))
          (fun S => |fourierCoeff ℝ g S|) (fun S => |fourierCoeff ℝ (normInd A₁) S|)
        have hg_l2 : ∑ S : Assignment n, |fourierCoeff ℝ g S| ^ 2 ≤ 1 := by
          simp_rw [sq_abs]
          rw [parseval_identity (by norm_num : (2 : ℝ) ≠ 0)]
          have hsum_le : ∑ x : Assignment n, g x ^ 2 ≤ ∑ _x : Assignment n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hgx_abs : |g x| ≤ 1 := by
              dsimp only [g, convUniform]
              have hcard_pos : (0 : ℝ) < ((supportFinset A₂).card : ℝ) := by
                exact_mod_cast Finset.card_pos.mpr hA₂
              rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
              have hsum : |∑ b ∈ supportFinset A₂, h' (vecXor x b)| ≤
                  ∑ _b ∈ supportFinset A₂, (1 : ℝ) :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hh' _)
              rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
              calc
                ((supportFinset A₂).card : ℝ)⁻¹ * |∑ b ∈ supportFinset A₂, h' (vecXor x b)|
                    ≤ ((supportFinset A₂).card : ℝ)⁻¹ * ((supportFinset A₂).card : ℝ) :=
                      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
                _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
            rw [← sq_abs]
            nlinarith [abs_nonneg (g x)]
          rw [Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul, mul_one] at hsum_le
          push_cast at hsum_le
          calc
            (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, g x ^ 2
                ≤ (2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = 1 := inv_mul_cancel₀ (by positivity)
        have hA₁_l2 : ∑ S : Assignment n, |fourierCoeff ℝ (normInd A₁) S| ^ 2 = 1 / α₁ := by
          simp_rw [sq_abs]
          exact parseval_normInd A₁ hA₁
        have hprod_le : (∑ S : Assignment n,
            |fourierCoeff ℝ g S| * |fourierCoeff ℝ (normInd A₁) S|) ^ 2 ≤ 1 / α₁ := by
          rw [hA₁_l2] at hsq
          have h1 := mul_le_mul_of_nonneg_right hg_l2 (by positivity : (0 : ℝ) ≤ 1 / α₁)
          linarith
        exact Real.le_sqrt_of_sq_le hprod_le
      calc
        |∑ S : Assignment n, _|
            ≤ ∑ S : Assignment n, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ S : Assignment n,
              2 * (1 / 2 : ℝ) ^ r * (|fourierCoeff ℝ g S| * |fourierCoeff ℝ (normInd A₁) S|) :=
              Finset.sum_le_sum fun S _ => hterm_le S
        _ = 2 * (1 / 2 : ℝ) ^ r *
              ∑ S : Assignment n, |fourierCoeff ℝ g S| * |fourierCoeff ℝ (normInd A₁) S| := by
              rw [← Finset.mul_sum]
        _ ≤ 2 * (1 / 2 : ℝ) ^ r * Real.sqrt (1 / α₁) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ 2 * (1 / 2 : ℝ) ^ r * (1 / α) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ ≤ 2 * (ε * α / 6) * (1 / α) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hhalf_r_le (by norm_num)) (by positivity)
        _ = ε / 3 := by field_simp [hα_pos.ne']; ring
    have hpt_diff : ∀ v ∈ supportFinset (subspaceBool V), |Q1 (vecXor w v) - Q1 w| ≤ ε := by
      intro v hv
      have hvV : vecZMod v ∈ V := by
        rw [supportFinset, Finset.mem_filter, subspaceBool_eq_true_iff] at hv
        exact hv.2
      have h1 := hQ12_diff (vecXor w v)
      have h2 := hQ2_diff w v hvV
      have h3 := hQ12_diff w
      have hadd : |Q1 (vecXor w v) - Q1 w| ≤
          |Q1 (vecXor w v) - Q2 (vecXor w v)| + |Q2 (vecXor w v) - Q2 w| + |Q2 w - Q1 w| := by
        calc
          |Q1 (vecXor w v) - Q1 w|
              = |((Q1 (vecXor w v) - Q2 (vecXor w v)) + (Q2 (vecXor w v) - Q2 w)) +
                  (Q2 w - Q1 w)| := by ring_nf
          _ ≤ |(Q1 (vecXor w v) - Q2 (vecXor w v)) + (Q2 (vecXor w v) - Q2 w)| +
                |Q2 w - Q1 w| := abs_add_le _ _
          _ ≤ |Q1 (vecXor w v) - Q2 (vecXor w v)| + |Q2 (vecXor w v) - Q2 w| +
                |Q2 w - Q1 w| := add_le_add (abs_add_le _ _) le_rfl
      rw [abs_sub_comm (Q2 (vecXor w v)) (Q2 w), abs_sub_comm (Q2 w) (Q1 w)] at hadd
      linarith [h1, h2, h3, hadd]
    have hV_ne := supportFinset_subspaceBool_nonempty V
    have hV_card_pos : (0 : ℝ) < ((supportFinset (subspaceBool V)).card : ℝ) := by
      exact_mod_cast hV_ne.card_pos
    have hid : conv ℝ (conv ℝ h' (normInd A₁)) (normInd A₂) = Q1 := by
      calc
        conv ℝ (conv ℝ h' (normInd A₁)) (normInd A₂)
            = conv ℝ h' (conv ℝ (normInd A₁) (normInd A₂)) := conv_assoc_f2_fn _ _ _
        _ = conv ℝ h' (conv ℝ (normInd A₂) (normInd A₁)) := by
            rw [conv_comm_f2_fn (normInd A₁) (normInd A₂)]
        _ = conv ℝ (conv ℝ h' (normInd A₂)) (normInd A₁) := (conv_assoc_f2_fn _ _ _).symm
        _ = Q1 := by
            funext u
            dsimp only [Q1, g]
            congr 2
            funext z
            exact (convUniform_eq_conv_normInd h' A₂ hA₂ z).symm
    rw [hid, conv_normInd_subspaceBool_eq_avg]
    have hsub_eq : ((supportFinset (subspaceBool V)).card : ℝ)⁻¹ *
          ∑ v ∈ supportFinset (subspaceBool V), Q1 (vecXor w v) - Q1 w =
        ((supportFinset (subspaceBool V)).card : ℝ)⁻¹ *
          ∑ v ∈ supportFinset (subspaceBool V), (Q1 (vecXor w v) - Q1 w) := by
      rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hV_card_pos.ne', one_mul]
    rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hV_card_pos)]
    calc
      ((supportFinset (subspaceBool V)).card : ℝ)⁻¹ *
          |∑ v ∈ supportFinset (subspaceBool V), (Q1 (vecXor w v) - Q1 w)|
          ≤ ((supportFinset (subspaceBool V)).card : ℝ)⁻¹ *
              ∑ v ∈ supportFinset (subspaceBool V), |Q1 (vecXor w v) - Q1 w| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr hV_card_pos.le)
      _ ≤ ((supportFinset (subspaceBool V)).card : ℝ)⁻¹ *
            ∑ _v ∈ supportFinset (subspaceBool V), ε :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_diff) (inv_nonneg.mpr hV_card_pos.le)
      _ = ε := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hV_card_pos.ne', one_mul]

end SchoenSisaskLInf

/-! ## Section 2: Three-Player `O(c^4)` Exact `𝔽₂` Collapse (`Theorem 12`, `Theorem 3`) -/

section ThreePlayerF2Collapse

/-- Constant `68000000` for general `ε ∈ (0, 1]` in `Theorem 12`. -/
def threePlayerGeneralConst : ℕ := 68000000

/-- Constant `881280000000000` for the specialized `ε = 1 / 100` `O((c + 1)^4)` collapse. -/
def threePlayerConst : ℕ := 881280000000000

/-- Over `ZMod 2`, negation is the identity (`-v = v` coordinatewise). -/
@[simp] theorem f2_neg_eq_self {n : ℕ} (v : Fin n → ZMod 2) : -v = v := by
  funext i
  rw [Pi.neg_apply]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (v i) with h | h <;> simp [h]

/-- Over `ZMod 2`, subtraction equals addition (`x - v = x + v`). -/
@[simp] theorem f2_sub_eq_add {n : ℕ} (x v : Fin n → ZMod 2) : x - v = x + v := by
  rw [sub_eq_add_neg, f2_neg_eq_self]

/-- **General-`δ` Transcript Averaging (`δ ∈ (0, 1]`):**
For any probability distribution `a : ι → ℝ` (`|ι| = M ≥ 1`) and bounded scores `b : ι → ℝ`
(`0 ≤ b π ≤ 1`) with `q ≤ ∑ π, a π * b π`, any `δ ∈ (0, 1]` yields `π₀ : ι` satisfying
`δ / (M : ℝ) ≤ a π₀` and `q - δ ≤ b π₀`. -/
theorem transcript_averaging_delta {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : ℕ} (hcard : Fintype.card ι = M) (hM : 1 ≤ M) (a b : ι → ℝ)
    (ha_nn : ∀ π, 0 ≤ a π) (ha_sum : ∑ π : ι, a π = 1)
    (hb_bd : ∀ π, 0 ≤ b π ∧ b π ≤ 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (q : ℝ) (havg : q ≤ ∑ π : ι, a π * b π) :
    ∃ π₀ : ι, δ / (M : ℝ) ≤ a π₀ ∧ q - δ ≤ b π₀ := by
  classical
  let thresh : ℝ := δ / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hth_pos : 0 < thresh := div_pos hδ_pos hM_pos
  by_cases hq_le : q ≤ δ
  · obtain ⟨π₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι) a Finset.univ_nonempty
    have ha_ge : thresh ≤ a π₀ := by
      have hsum_le : ∑ π : ι, a π ≤ ∑ _π : ι, a π₀ :=
        Finset.sum_le_sum fun π _ => hmax π (Finset.mem_univ π)
      rw [ha_sum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hsum_le
      have ha1 : (M : ℝ)⁻¹ ≤ a π₀ := by
        rw [inv_le_iff_one_le_mul₀' hM_pos]; exact hsum_le
      have hth : thresh ≤ (M : ℝ)⁻¹ := by
        dsimp only [thresh]
        rw [div_le_iff₀ hM_pos, inv_mul_cancel₀ hM_pos.ne']
        exact hδ_le
      exact hth.trans ha1
    exact ⟨π₀, ha_ge, by linarith [(hb_bd π₀).1]⟩
  · have hq_gt : δ < q := lt_of_not_ge hq_le
    by_contra hnone
    push Not at hnone
    let heavy : Finset ι := Finset.univ.filter fun π => thresh ≤ a π
    let light : Finset ι := Finset.univ.filter fun π => a π < thresh
    have hsplit : ∑ π : ι, a π * b π =
        (∑ π ∈ light, a π * b π) + ∑ π ∈ heavy, a π * b π := by
      have hdisj : Disjoint light heavy := by
        rw [Finset.disjoint_left]
        intro π h1 h2
        simp only [light, heavy, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        linarith
      have hunion : light ∪ heavy = Finset.univ := by
        ext π
        simp only [light, heavy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => lt_or_ge (a π) thresh⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hlight_le : ∑ π ∈ light, a π * b π ≤ δ := by
      have h1 : ∑ π ∈ light, a π * b π ≤ ∑ _π ∈ light, thresh := by
        refine Finset.sum_le_sum fun π hπ => ?_
        have hlt : a π < thresh := (Finset.mem_filter.mp hπ).2
        calc
          a π * b π ≤ a π * 1 := mul_le_mul_of_nonneg_left (hb_bd π).2 (ha_nn π)
          _ = a π := mul_one _
          _ ≤ thresh := hlt.le
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_le : (light.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
        exact_mod_cast Finset.card_le_univ light
      have hcard_prod : (Fintype.card ι : ℝ) * thresh = δ := by
        rw [hcard]; dsimp only [thresh]; field_simp [hM_pos.ne']
      have h2 := mul_le_mul_of_nonneg_right hcard_le hth_pos.le
      linarith
    have hheavy_sum_le : ∑ π ∈ heavy, a π ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun π _ _ => ha_nn π).trans_eq
        ha_sum
    by_cases hhe : heavy.Nonempty
    · have hlt_heavy : ∑ π ∈ heavy, a π * b π < ∑ π ∈ heavy, a π * (q - δ) := by
        refine Finset.sum_lt_sum ?_ ?_
        · intro π hπ
          exact mul_le_mul_of_nonneg_left (hnone π (Finset.mem_filter.mp hπ).2).le (ha_nn π)
        · obtain ⟨p1, hp1⟩ := hhe
          refine ⟨p1, hp1, ?_⟩
          have hth := (Finset.mem_filter.mp hp1).2
          exact mul_lt_mul_of_pos_left (hnone p1 hth) (lt_of_lt_of_le hth_pos hth)
      have hmul_eq : ∑ π ∈ heavy, a π * (q - δ) = (∑ π ∈ heavy, a π) * (q - δ) :=
        (Finset.sum_mul _ _ _).symm
      have hbound : (∑ π ∈ heavy, a π) * (q - δ) ≤ q - δ := by nlinarith [hheavy_sum_le, hq_gt]
      rw [hmul_eq] at hlt_heavy
      linarith [hsplit, hlight_le, hlt_heavy, hbound, havg]
    · have hlight_univ : light = Finset.univ := by
        ext π
        simp only [light, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_contra hnot
        exact hhe ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩⟩
      have hsum_light : ∑ π ∈ light, a π = 1 := by rw [hlight_univ, ha_sum]
      have h1_lt : 1 < δ := by
        calc
          1 = ∑ π ∈ light, a π := hsum_light.symm
          _ < ∑ _π ∈ light, thresh := by
              refine Finset.sum_lt_sum ?_ ?_
              · intro π hπ; exact (Finset.mem_filter.mp hπ).2.le
              · obtain ⟨π₀⟩ := ‹Nonempty ι›
                have hπ₀ : π₀ ∈ light := by rw [hlight_univ]; exact Finset.mem_univ _
                exact ⟨π₀, hπ₀, (Finset.mem_filter.mp hπ₀).2⟩
          _ = δ := by
              rw [Finset.sum_const, hlight_univ, Finset.card_univ, hcard, nsmul_eq_mul]
              dsimp only [thresh]; field_simp [hM_pos.ne']
      linarith [h1_lt, hδ_le]

/-- Shared randomized-seed averaging lemma: given a probability distribution over `r : R`,
if `q ≤ ∑ r, dist r * score r` (respectively `∑ r, dist r * err r ≤ ε`), there exists a deterministic
seed `r₀ : R` achieving at least `q` (respectively at most `ε`). -/
theorem exists_seed_ge_of_prob_avg {R : Type*} [Fintype R] [Nonempty R]
    (dist : R → ℝ) (hdist : IsProbDist dist) (score : R → ℝ) (q : ℝ)
    (havg : q ≤ ∑ r : R, dist r * score r) :
    ∃ r₀ : R, q ≤ score r₀ := by
  by_contra hnot
  push Not at hnot
  have hsum_lt : ∑ r : R, dist r * score r ≤ ∑ r : R, dist r * q :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hnot r).le (hdist.1 r)
  have hq_eq : ∑ r : R, dist r * q = q := by rw [← Finset.sum_mul, hdist.2, one_mul]
  have heq : ∑ r : R, dist r * score r = ∑ r : R, dist r * q := le_antisymm hsum_lt (by linarith)
  have hdiff0 : ∑ r : R, dist r * (q - score r) = 0 := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, heq, sub_self]
  have hpt0 : ∀ r : R, dist r * (q - score r) = 0 := fun r =>
    le_antisymm ((Finset.single_le_sum
      (fun r' _ => mul_nonneg (hdist.1 r') (sub_pos.mpr (hnot r')).le)
      (Finset.mem_univ r)).trans hdiff0.le)
      (mul_nonneg (hdist.1 r) (sub_pos.mpr (hnot r)).le)
  have hdist0 : ∀ r : R, dist r = 0 := fun r => by
    rcases mul_eq_zero.mp (hpt0 r) with h0 | hq0
    · exact h0
    · exfalso; linarith [hnot r]
  have hsum0 : ∑ r : R, dist r = 0 := Finset.sum_eq_zero fun r _ => hdist0 r
  linarith [hdist.2, hsum0]

/-- Dual minimization form of `exists_seed_ge_of_prob_avg`. -/
theorem exists_seed_le_of_prob_avg {R : Type*} [Fintype R] [Nonempty R]
    (dist : R → ℝ) (hdist : IsProbDist dist) (err : R → ℝ) (ε : ℝ)
    (havg : ∑ r : R, dist r * err r ≤ ε) :
    ∃ r₀ : R, err r₀ ≤ ε := by
  have hneg : -ε ≤ ∑ r : R, dist r * (-err r) := by
    have : ∑ r : R, dist r * (-err r) = -(∑ r : R, dist r * err r) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    linarith
  obtain ⟨r₀, hr₀⟩ := exists_seed_ge_of_prob_avg dist hdist (fun r => -err r) (-ε) hneg
  exact ⟨r₀, by linarith⟩

/-- Arithmetic codimension bound extracting the `O(ε⁻² (c + log(1/ε) + 1)^4)` estimate
from Lemma 13 (`Schoen–Sisask L^∞`) inside `distributional_three_player_f2_extraction`. -/
private theorem three_player_codim_arith {c k : ℕ} {ε α α₁ : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hα_eq : α = (ε / 2) / (2 ^ (2 * c) : ℝ)) (hα₁_le : α₁ ≤ 1) (hα_le_α₁ : α ≤ α₁)
    (hk : (k : ℝ) ≤ 65536 * (ε / 2 : ℝ)⁻¹ ^ 2 * (Real.log (1 / ((ε / 2) * α)) + 2) ^ 4) :
    (k : ℝ) ≤ (threePlayerGeneralConst : ℝ) * ε⁻¹ ^ 2 * ((c : ℝ) + Real.log (1 / ε) + 1) ^ 4 := by
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hbound_log : Real.log (1 / ((ε / 2) * α)) + 2 ≤
      4 * ((c : ℝ) + Real.log (1 / ε) + 1) := by
    have hdiv : 1 / ((ε / 2) * α) = 4 * (1 / ε) ^ 2 * (2 : ℝ) ^ (2 * c) := by
      rw [hα_eq]
      field_simp [hε_pos.ne']
      ring
    have hlog_eq : Real.log (4 * (1 / ε) ^ 2 * (2 : ℝ) ^ (2 * c)) =
        Real.log 4 + 2 * Real.log (1 / ε) + (2 * (c : ℝ)) * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlog4_lt : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_lt_d9]
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hlogε_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε_pos).mpr hε_le)
    have h2c : (2 * (c : ℝ)) * Real.log 2 ≤ 2 * (c : ℝ) := by
      calc
        (2 * (c : ℝ)) * Real.log 2 ≤ (2 * (c : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left log_two_le_one (by positivity)
        _ = 2 * (c : ℝ) := mul_one _
    rw [hdiv, hlog_eq]
    calc
      Real.log 4 + 2 * Real.log (1 / ε) + 2 * (c : ℝ) * Real.log 2 + 2
          ≤ 2 + 2 * Real.log (1 / ε) + 2 * (c : ℝ) + 2 := by
            exact add_le_add (add_le_add (add_le_add hlog4_lt.le le_rfl) h2c) le_rfl
      _ ≤ 4 * ((c : ℝ) + Real.log (1 / ε) + 1) := by
            have hle2 : 2 * (c : ℝ) + 2 * Real.log (1 / ε) + 4 ≤
                4 * (c : ℝ) + 4 * Real.log (1 / ε) + 4 :=
              add_le_add (add_le_add (by linarith [hc_nn]) (by linarith [hlogε_nn])) le_rfl
            linarith only [hle2]
  have heps_inv : (ε / 2 : ℝ)⁻¹ ^ 2 = 4 * ε⁻¹ ^ 2 := by field_simp [hε_pos.ne']; ring
  have hpow4 : (Real.log (1 / ((ε / 2) * α)) + 2) ^ 4 ≤
      (4 * ((c : ℝ) + Real.log (1 / ε) + 1)) ^ 4 := by
    have hε2 : ε / 2 ≤ 1 := (div_le_self hε_pos.le (by norm_num)).trans hε_le
    have hα1 : α ≤ 1 := hα_le_α₁.trans hα₁_le
    have hεα_le : (ε / 2) * α ≤ 1 :=
      (mul_le_of_le_one_left hα_pos.le hε2).trans hα1
    have hpos1 : (1 : ℝ) ≤ 1 / ((ε / 2) * α) := (one_le_div (by positivity)).mpr hεα_le
    exact pow_le_pow_left₀ (add_nonneg (Real.log_nonneg hpos1) (by norm_num)) hbound_log 4
  have hmul_le : 65536 * (ε / 2 : ℝ)⁻¹ ^ 2 * (Real.log (1 / ((ε / 2) * α)) + 2) ^ 4 ≤
      65536 * (4 * ε⁻¹ ^ 2) * (4 * ((c : ℝ) + Real.log (1 / ε) + 1)) ^ 4 := by
    rw [heps_inv]
    exact mul_le_mul_of_nonneg_left hpow4 (by positivity)
  have hconst_le : 65536 * (4 * ε⁻¹ ^ 2) * (4 * ((c : ℝ) + Real.log (1 / ε) + 1)) ^ 4 ≤
      (threePlayerGeneralConst : ℝ) * ε⁻¹ ^ 2 * ((c : ℝ) + Real.log (1 / ε) + 1) ^ 4 := by
    dsimp only [threePlayerGeneralConst]
    have harg_nn : 0 ≤ ε⁻¹ ^ 2 * ((c : ℝ) + Real.log (1 / ε) + 1) ^ 4 := by positivity
    calc
      65536 * (4 * ε⁻¹ ^ 2) * (4 * ((c : ℝ) + Real.log (1 / ε) + 1)) ^ 4
          = 67108864 * (ε⁻¹ ^ 2 * ((c : ℝ) + Real.log (1 / ε) + 1) ^ 4) := by ring
      _ ≤ 68000000 * (ε⁻¹ ^ 2 * ((c : ℝ) + Real.log (1 / ε) + 1) ^ 4) :=
            mul_le_mul_of_nonneg_right (by norm_num) harg_nn
      _ = (68000000 : ℝ) * ε⁻¹ ^ 2 * ((c : ℝ) + Real.log (1 / ε) + 1) ^ 4 := by ring
  exact hk.trans (hmul_le.trans hconst_le)

/-- Distributional three-player `O(ε⁻² (c + log(1/ε) + 1)^4)` exact `𝔽₂` extraction (`Theorem 12`). -/
theorem distributional_three_player_f2_extraction {n c : ℕ}
    (P : OneWayDetBroadcast (Fin n → ZMod 2) 2 c Bool)
    (f : (Fin n → ZMod 2) → Bool) (q : ℝ) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (D : (Fin n → ZMod 2) → ℝ) (hD : IsProbDist D)
    (havg : q ≤ ∑ x : Fin n → ZMod 2, D x *
      (((Fintype.card (Fin n → ZMod 2) : ℝ) ^ 2)⁻¹ *
        ∑ y : Fin 2 → (Fin n → ZMod 2), if P.evalSum y x = f x then (1 : ℝ) else 0)) :
    ∃ (V : LinearSubspace n) (g : (Fin n → ZMod 2) → Bool),
      (subspaceCodim V : ℝ) ≤
        (threePlayerGeneralConst : ℝ) * ε⁻¹ ^ 2 *
          ((c : ℝ) + Real.log (1 / ε) + 1) ^ 4 ∧
      (∀ x h : Fin n → ZMod 2, h ∈ V → g (x + h) = g x) ∧
      q - ε ≤ ∑ x : Fin n → ZMod 2, D x * (if g x = f x then (1 : ℝ) else 0) := by
  classical
  let G := Fin n → ZMod 2
  have hG2n : Fintype.card G = 2 ^ n := by
    dsimp only [G]; rw [Fintype.card_fun, Fintype.card_fin, ZMod.card 2]
  have hG2n_r : (Fintype.card G : ℝ) = (2 ^ n : ℝ) := by exact_mod_cast hG2n
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hG2_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2 := by positivity
  let scoreY : (Fin 2 → G) → ℝ := fun y =>
    ∑ x : G, D x * (if P.evalSum y x = f x then (1 : ℝ) else 0)
  have hscore_sum : q ≤ ((Fintype.card G : ℝ) ^ 2)⁻¹ * ∑ y : Fin 2 → G, scoreY y := by
    have hswap : (∑ x : G, D x * (((Fintype.card G : ℝ) ^ 2)⁻¹ * ∑ y : Fin 2 → G,
          if P.evalSum y x = f x then (1 : ℝ) else 0)) =
        ((Fintype.card G : ℝ) ^ 2)⁻¹ * ∑ y : Fin 2 → G, scoreY y := by
      simp_rw [mul_left_comm (D _), ← Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [scoreY]
      rw [← Finset.mul_sum]
    exact havg.trans_eq hswap
  let a : (Fin 2 → Fin (2 ^ c)) → ℝ := fun π =>
    ((Fintype.card G : ℝ) ^ 2)⁻¹ * ((fiberBox P π).card : ℝ)
  let b : (Fin 2 → Fin (2 ^ c)) → ℝ := fun π =>
    if hne : (fiberBox P π).Nonempty then
      ((fiberBox P π).card : ℝ)⁻¹ * ∑ y ∈ fiberBox P π, scoreY y
    else 0
  have ha_nn : ∀ π, 0 ≤ a π := fun π => by dsimp only [a]; positivity
  have ha_sum : ∑ π : Fin 2 → Fin (2 ^ c), a π = 1 := by
    have hcnt := sum_eq_sum_fiberBox P (fun _ => (1 : ℝ))
    have h2G : (Fintype.card (Fin 2 → G) : ℝ) = (Fintype.card G : ℝ) ^ 2 := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hcnt
    dsimp only [a]
    rw [← Finset.mul_sum, hcnt, h2G, inv_mul_cancel₀ hG2_pos.ne']
  have hscoreY_bd : ∀ y : Fin 2 → G, 0 ≤ scoreY y ∧ scoreY y ≤ 1 := by
    intro y
    constructor
    · refine Finset.sum_nonneg fun x _ => mul_nonneg (hD.1 x) (by split_ifs <;> norm_num)
    · calc
        ∑ x : G, D x * (if P.evalSum y x = f x then (1 : ℝ) else 0)
            ≤ ∑ x : G, D x := Finset.sum_le_sum fun x _ => by
                by_cases he : P.evalSum y x = f x <;> simp [he, hD.1 x]
        _ = 1 := hD.2
  have hb_bd : ∀ π, 0 ≤ b π ∧ b π ≤ 1 := by
    intro π
    dsimp only [b]
    split_ifs with hne
    · have hcard_pos : (0 : ℝ) < ((fiberBox P π).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      constructor
      · refine mul_nonneg (inv_nonneg.mpr hcard_pos.le)
          (Finset.sum_nonneg fun y _ => (hscoreY_bd y).1)
      · have hle : ∑ y ∈ fiberBox P π, scoreY y ≤ ∑ _y ∈ fiberBox P π, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => (hscoreY_bd y).2
        rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
        calc
          ((fiberBox P π).card : ℝ)⁻¹ * ∑ y ∈ fiberBox P π, scoreY y
              ≤ ((fiberBox P π).card : ℝ)⁻¹ * ((fiberBox P π).card : ℝ) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard_pos.le)
          _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
    · norm_num
  have havg_ab : q ≤ ∑ π : Fin 2 → Fin (2 ^ c), a π * b π := by
    have hsum_ab : ∑ π : Fin 2 → Fin (2 ^ c), a π * b π =
        ((Fintype.card G : ℝ) ^ 2)⁻¹ * ∑ y : Fin 2 → G, scoreY y := by
      have hterm : ∀ π : Fin 2 → Fin (2 ^ c),
          a π * b π = ((Fintype.card G : ℝ) ^ 2)⁻¹ * ∑ y ∈ fiberBox P π, scoreY y := by
        intro π
        dsimp only [a, b]
        split_ifs with hne
        · have hne0 : ((fiberBox P π).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
          field_simp [hne0]
        · have hemp : fiberBox P π = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          rw [hemp]; simp
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_eq_sum_fiberBox P scoreY]
    exact hscore_sum.trans_eq hsum_ab.symm
  have hcard_trans : Fintype.card (Fin 2 → Fin (2 ^ c)) = 2 ^ (2 * c) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  have hM1 : 1 ≤ 2 ^ (2 * c) := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨π₀, haπ₀, hbπ₀⟩ := transcript_averaging_delta hcard_trans hM1 a b ha_nn ha_sum hb_bd
    (by positivity : 0 < ε / 2) (by linarith) q havg_ab
  have hbox_ne : (fiberBox P π₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have ha0 : a π₀ = 0 := by simp [a, hemp]
    have hpos : (0 : ℝ) < (ε / 2) / ((2 ^ (2 * c) : ℕ) : ℝ) := by positivity
    linarith
  let S₀ : Finset G := fiberSlice P π₀ 0
  let S₁ : Finset G := fiberSlice P π₀ 1
  have hS_ne : ∀ i : Fin 2, (fiberSlice P π₀ i).Nonempty := Fintype.piFinset_nonempty.mp hbox_ne
  have hS₀_ne : S₀.Nonempty := hS_ne 0
  have hS₁_ne : S₁.Nonempty := hS_ne 1
  let B₁ : Assignment n → Bool := fun u => decide (vecZMod u ∈ S₀)
  let B₂ : Assignment n → Bool := fun u => decide (vecZMod u ∈ S₁)
  have hB₁_card : (supportFinset B₁).card = S₀.card := by
    refine Finset.card_bij (fun u _ => vecZMod u)
      (fun u hu => by
        rw [supportFinset, Finset.mem_filter] at hu
        simpa [B₁] using hu.2)
      (fun _ _ _ _ h => XORCommFourierSparsityCore.vecZMod_injective n h)
      (fun y hy => ⟨zmodToVec y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [B₁]; rw [vecZMod_zmodToVec y, decide_eq_true_iff]; exact hy⟩,
        vecZMod_zmodToVec y⟩)
  have hB₂_card : (supportFinset B₂).card = S₁.card := by
    refine Finset.card_bij (fun u _ => vecZMod u)
      (fun u hu => by
        rw [supportFinset, Finset.mem_filter] at hu
        simpa [B₂] using hu.2)
      (fun _ _ _ _ h => XORCommFourierSparsityCore.vecZMod_injective n h)
      (fun y hy => ⟨zmodToVec y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [B₂]; rw [vecZMod_zmodToVec y, decide_eq_true_iff]; exact hy⟩,
        vecZMod_zmodToVec y⟩)
  have hB₁_ne : (supportFinset B₁).Nonempty := Finset.card_pos.mp (hB₁_card ▸ hS₀_ne.card_pos)
  have hB₂_ne : (supportFinset B₂).Nonempty := Finset.card_pos.mp (hB₂_card ▸ hS₁_ne.card_pos)
  let α₀ : ℝ := (S₀.card : ℝ) / (2 ^ n : ℝ)
  let α₁ : ℝ := (S₁.card : ℝ) / (2 ^ n : ℝ)
  have ha_eq : a π₀ = α₀ * α₁ := by
    dsimp only [a, α₀, α₁]
    rw [card_fiberBox, Fin.prod_univ_two, hG2n_r]
    change ((2 ^ n : ℝ) ^ 2)⁻¹ * ((S₀.card * S₁.card : ℕ) : ℝ) = _
    push_cast; ring
  have hα₀_le1 : α₀ ≤ 1 := by
    dsimp only [α₀]
    rw [div_le_one (by positivity), ← hG2n_r]
    exact_mod_cast Finset.card_le_univ S₀
  have hα₁_le1 : α₁ ≤ 1 := by
    dsimp only [α₁]
    rw [div_le_one (by positivity), ← hG2n_r]
    exact_mod_cast Finset.card_le_univ S₁
  have hα₀_nn : 0 ≤ α₀ := by dsimp only [α₀]; positivity
  have hα₁_nn : 0 ≤ α₁ := by dsimp only [α₁]; positivity
  let α : ℝ := (ε / 2) / (2 ^ (2 * c) : ℝ)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_B₁ : α ≤ fourierCoeff ℝ (boolZeroOne ℝ B₁) (vecZero n) := by
    rw [fourierCoeff_boolZeroOne_zero_eq_card, hB₁_card]
    have hprod : a π₀ ≤ α₀ := by rw [ha_eq]; exact mul_le_of_le_one_right hα₀_nn hα₁_le1
    have ha' : α ≤ a π₀ := by dsimp only [α]; push_cast at haπ₀ ⊢; exact haπ₀
    exact ha'.trans hprod
  have hα_B₂ : α ≤ fourierCoeff ℝ (boolZeroOne ℝ B₂) (vecZero n) := by
    rw [fourierCoeff_boolZeroOne_zero_eq_card, hB₂_card]
    have hprod : a π₀ ≤ α₁ := by rw [ha_eq]; exact mul_le_of_le_one_left hα₁_nn hα₀_le1
    have ha' : α ≤ a π₀ := by dsimp only [α]; push_cast at haπ₀ ⊢; exact haπ₀
    exact ha'.trans hprod
  let h01 : G → ℝ := fun z => if P.referee π₀ z = true then 1 else 0
  let h' : Assignment n → ℝ := fun u => h01 (vecZMod u)
  have hh'_bd : ∀ u, |h' u| ≤ 1 := fun u => by dsimp only [h', h01]; split_ifs <;> norm_num
  obtain ⟨V, hV_cod, hV_linf⟩ := hly19_lemma13_schoen_sisask_linf h' hh'_bd B₁ B₂ hB₁_ne hB₂_ne
    hα_pos hα_B₁ hα_B₂ (by positivity : 0 < ε / 2) (by linarith)
  let Q₁ : Assignment n → ℝ := fun u => conv ℝ (conv ℝ h' (normInd B₁)) (normInd B₂) u
  let w : G → ℝ := fun x => conv ℝ Q₁ (normInd (subspaceBool V)) (zmodToVec x)
  have hw_inv : IsSubgroupInvariant V.toAddSubgroup w := by
    intro x h hh
    dsimp only [w]
    have hxor : zmodToVec (x + h) = vecXor (zmodToVec x) (zmodToVec h) := by
      apply XORCommFourierSparsityCore.vecZMod_injective n
      rw [XORCommFourierSparsityCore.vecZMod_xor, vecZMod_zmodToVec, vecZMod_zmodToVec,
        vecZMod_zmodToVec]
    rw [hxor]
    exact conv_subspaceBool_invariant Q₁ V (zmodToVec x) h hh
  have hQ₁_bd : ∀ u, 0 ≤ Q₁ u ∧ Q₁ u ≤ 1 := by
    intro u
    have hQ₁_eq : Q₁ u = conv ℝ (convUniform h' B₂) (normInd B₁) u := by
      dsimp only [Q₁]
      rw [conv_assoc_f2_fn, conv_comm_f2_fn (normInd B₁) (normInd B₂), ← conv_assoc_f2_fn]
      congr 2
      funext z
      exact (convUniform_eq_conv_normInd h' B₂ hB₂_ne z).symm
    rw [hQ₁_eq, ← convUniform_eq_conv_normInd (convUniform h' B₂) B₁ hB₁_ne]
    have hconv2 : ∀ z, 0 ≤ convUniform h' B₂ z ∧ convUniform h' B₂ z ≤ 1 := by
      intro z
      dsimp only [convUniform, h', h01]
      have hcard_pos : (0 : ℝ) < ((supportFinset B₂).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hB₂_ne
      constructor
      · refine mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun b _ => ?_)
        split_ifs <;> norm_num
      · have hle : ∑ b ∈ supportFinset B₂,
            (if P.referee π₀ (vecZMod (vecXor z b)) = true then (1 : ℝ) else 0) ≤
            ∑ _b ∈ supportFinset B₂, (1 : ℝ) :=
          Finset.sum_le_sum fun b _ => by split_ifs <;> norm_num
        rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
        calc
          ((supportFinset B₂).card : ℝ)⁻¹ * ∑ b ∈ supportFinset B₂, _
              ≤ ((supportFinset B₂).card : ℝ)⁻¹ * ((supportFinset B₂).card : ℝ) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard_pos.le)
          _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
    dsimp only [convUniform]
    have hcard_pos : (0 : ℝ) < ((supportFinset B₁).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hB₁_ne
    constructor
    · refine mul_nonneg (inv_nonneg.mpr hcard_pos.le)
        (Finset.sum_nonneg fun a _ => (hconv2 _).1)
    · have hle : ∑ a ∈ supportFinset B₁, convUniform h' B₂ (vecXor u a) ≤
          ∑ _a ∈ supportFinset B₁, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => (hconv2 _).2
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
      calc
        ((supportFinset B₁).card : ℝ)⁻¹ * ∑ a ∈ supportFinset B₁, convUniform h' B₂ (vecXor u a)
            ≤ ((supportFinset B₁).card : ℝ)⁻¹ * ((supportFinset B₁).card : ℝ) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard_pos.le)
        _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
  have hw_bd : ∀ x : G, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x
    dsimp only [w]
    rw [conv_normInd_subspaceBool_eq_avg]
    have hV_ne := supportFinset_subspaceBool_nonempty V
    have hcard_pos : (0 : ℝ) < ((supportFinset (subspaceBool V)).card : ℝ) := by
      exact_mod_cast hV_ne.card_pos
    constructor
    · refine mul_nonneg (inv_nonneg.mpr hcard_pos.le)
        (Finset.sum_nonneg fun v _ => (hQ₁_bd _).1)
    · have hle : ∑ v ∈ supportFinset (subspaceBool V), Q₁ (vecXor (zmodToVec x) v) ≤
          ∑ _v ∈ supportFinset (subspaceBool V), (1 : ℝ) :=
        Finset.sum_le_sum fun v _ => (hQ₁_bd _).2
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
      calc
        ((supportFinset (subspaceBool V)).card : ℝ)⁻¹ *
            ∑ v ∈ supportFinset (subspaceBool V), Q₁ (vecXor (zmodToVec x) v)
            ≤ ((supportFinset (subspaceBool V)).card : ℝ)⁻¹ *
                ((supportFinset (subspaceBool V)).card : ℝ) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard_pos.le)
        _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
  have hQ₁_expect : ∀ x : G,
      Q₁ (zmodToVec x) = ((fiberBox P π₀).card : ℝ)⁻¹ *
        ∑ y ∈ fiberBox P π₀, h01 (x - (y 0 + y 1)) := by
    intro x
    have hQ₁_eq : Q₁ (zmodToVec x) = convUniform (convUniform h' B₂) B₁ (zmodToVec x) := by
      dsimp only [Q₁]
      rw [conv_assoc_f2_fn, conv_comm_f2_fn (normInd B₁) (normInd B₂), ← conv_assoc_f2_fn]
      have hid : conv ℝ h' (normInd B₂) = convUniform h' B₂ :=
        funext fun z => (convUniform_eq_conv_normInd h' B₂ hB₂_ne z).symm
      rw [hid, convUniform_eq_conv_normInd (convUniform h' B₂) B₁ hB₁_ne]
    rw [hQ₁_eq]
    dsimp only [convUniform]
    rw [Finset.mul_sum]
    have hmul_sum : ∑ b₁ ∈ supportFinset B₁,
          ((supportFinset B₁).card : ℝ)⁻¹ *
            (((supportFinset B₂).card : ℝ)⁻¹ *
              ∑ b₂ ∈ supportFinset B₂, h' (vecXor (vecXor (zmodToVec x) b₁) b₂)) =
        (((supportFinset B₁).card : ℝ) * ((supportFinset B₂).card : ℝ))⁻¹ *
          ∑ b₁ ∈ supportFinset B₁, ∑ b₂ ∈ supportFinset B₂,
            h' (vecXor (vecXor (zmodToVec x) b₁) b₂) := by
      simp_rw [← mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      rw [mul_inv, mul_comm]
    rw [hmul_sum, hB₁_card, hB₂_card, card_fiberBox, Fin.prod_univ_two, Nat.cast_mul]
    congr 1
    let eBox : (supportFinset B₁ ×ˢ supportFinset B₂) ≃ fiberBox P π₀ :=
      { toFun := fun p => ⟨Fin.cons (vecZMod p.1.1) (Fin.cons (vecZMod p.1.2) finZeroElim), by
          rw [mem_fiberBox_iff, transcript_eq_iff_forall_msg]
          intro i
          have hp := Finset.mem_product.mp p.2
          fin_cases i
          · have h1 := (Finset.mem_filter.mp hp.1).2
            simp only [B₁, decide_eq_true_iff] at h1
            exact (Finset.mem_filter.mp h1).2
          · have h2 := (Finset.mem_filter.mp hp.2).2
            simp only [B₂, decide_eq_true_iff] at h2
            exact (Finset.mem_filter.mp h2).2⟩
        invFun := fun y => ⟨(zmodToVec (y.1 0), zmodToVec (y.1 1)), by
          have hy := (mem_fiberBox_iff P π₀ y.1).mp y.2
          rw [transcript_eq_iff_forall_msg] at hy
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · dsimp only [B₁]; rw [vecZMod_zmodToVec, decide_eq_true_iff]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy 0⟩
          · dsimp only [B₂]; rw [vecZMod_zmodToVec, decide_eq_true_iff]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy 1⟩⟩
        left_inv := fun p => by
          apply Subtype.ext
          ext <;> simp
        right_inv := fun y => by
          apply Subtype.ext
          funext i
          fin_cases i <;> simp }
    have hprod_sum : (∑ b₁ ∈ supportFinset B₁, ∑ b₂ ∈ supportFinset B₂,
          h' (vecXor (vecXor (zmodToVec x) b₁) b₂)) =
        ∑ p : (supportFinset B₁ ×ˢ supportFinset B₂),
          h' (vecXor (vecXor (zmodToVec x) p.1.1) p.1.2) := by
      rw [← Finset.sum_product']
      exact (Finset.sum_coe_sort (supportFinset B₁ ×ˢ supportFinset B₂)
        (fun p => h' (vecXor (vecXor (zmodToVec x) p.1) p.2))).symm
    have hbox_sum : (∑ y ∈ fiberBox P π₀, h01 (x - (y 0 + y 1))) =
        ∑ y : fiberBox P π₀, h01 (x - (y.1 0 + y.1 1)) :=
      (Finset.sum_coe_sort (fiberBox P π₀) _).symm
    rw [hprod_sum, hbox_sum]
    refine Fintype.sum_equiv eBox _ _ fun p => ?_
    dsimp only [h', eBox]
    congr 1
    rw [XORCommFourierSparsityCore.vecZMod_xor, XORCommFourierSparsityCore.vecZMod_xor,
      vecZMod_zmodToVec, f2_sub_eq_add, add_assoc]
    rfl
  have hfiber_score : ∀ x : G,
      ((fiberBox P π₀).card : ℝ)⁻¹ *
        ∑ y ∈ fiberBox P π₀, (if P.evalSum y x = f x then (1 : ℝ) else 0) =
      if f x = true then Q₁ (zmodToVec x) else 1 - Q₁ (zmodToVec x) := by
    intro x
    have hcard_pos : (0 : ℝ) < ((fiberBox P π₀).card : ℝ) := Nat.cast_pos.mpr hbox_ne.card_pos
    have hbool_id : ∀ y ∈ fiberBox P π₀,
        (if P.evalSum y x = f x then (1 : ℝ) else 0) =
          if f x = true then h01 (x - (y 0 + y 1)) else 1 - h01 (x - (y 0 + y 1)) := by
      intro y hy
      have hy_trans : P.transcript y = π₀ := (mem_fiberBox_iff P π₀ y).mp hy
      have heval : P.evalSum y x = P.referee π₀ (x - (y 0 + y 1)) := by
        dsimp only [OneWayDetBroadcast.evalSum, OneWayDetBroadcast.eval]
        rw [hy_trans, Fin.sum_univ_two]
      rw [heval]
      dsimp only [h01]
      cases P.referee π₀ (x - (y 0 + y 1)) <;> cases f x <;> norm_num
    rw [Finset.sum_congr rfl hbool_id, hQ₁_expect x]
    cases hfx : f x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
        inv_mul_cancel₀ hcard_pos.ne']
    · simp only [↓reduceIte]
  have hw_score : q - ε ≤ ∑ x : G, D x * (if f x = true then w x else 1 - w x) := by
    have hbπ_eq : b π₀ = ∑ x : G, D x *
        (if f x = true then Q₁ (zmodToVec x) else 1 - Q₁ (zmodToVec x)) := by
      dsimp only [b]
      rw [dite_eq_left_iff.mpr fun h => absurd hbox_ne h]
      dsimp only [scoreY]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, mul_left_comm, hfiber_score x]
    have hdiff_le : ∑ x : G, D x *
        (if f x = true then Q₁ (zmodToVec x) else 1 - Q₁ (zmodToVec x)) -
        ∑ x : G, D x * (if f x = true then w x else 1 - w x) ≤ ε / 2 := by
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ x : G, (D x * _ - D x * _)
            ≤ ∑ x : G, D x * (ε / 2) := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [← mul_sub]
              refine mul_le_mul_of_nonneg_left ?_ (hD.1 x)
              have hpt := hV_linf (zmodToVec x)
              change |w x - Q₁ (zmodToVec x)| ≤ ε / 2 at hpt
              have hsub_pt : |(if f x = true then Q₁ (zmodToVec x) else 1 - Q₁ (zmodToVec x)) -
                  (if f x = true then w x else 1 - w x)| ≤ ε / 2 := by
                cases hfx : f x
                · have hneg : (1 - Q₁ (zmodToVec x)) - (1 - w x) = w x - Q₁ (zmodToVec x) := by ring
                  change |(1 - Q₁ (zmodToVec x)) - (1 - w x)| ≤ ε / 2
                  rwa [hneg]
                · change |Q₁ (zmodToVec x) - w x| ≤ ε / 2
                  rwa [abs_sub_comm]
              exact (le_abs_self _).trans hsub_pt
        _ = ε / 2 := by rw [← Finset.sum_mul, hD.2, one_mul]
    linarith [hbπ₀, hbπ_eq, hdiff_le]
  obtain ⟨g, hg_inv, hg_ge⟩ := coset_majority_derandomize V.toAddSubgroup D hD w hw_inv hw_bd f
  refine ⟨V, g, ?_, fun x h hh => hg_inv x h hh, hw_score.trans hg_ge⟩
  exact three_player_codim_arith hε_pos hε_le rfl (fourierCoeff_boolZeroOne_zero_bounds B₁).2
    hα_B₁ hV_cod

/-- Shared distributional-to-worst-case broadcast reduction for 3-player `𝔽₂` exact sketches. -/
private theorem three_player_f2_sketch_of_codim_bound {n c : ℕ} {R : Type*}
    [Fintype R] [Nonempty R]
    (P : RandOneWayBroadcast (Fin n → ZMod 2) 2 c R Bool)
    (f : (Fin n → ZMod 2) → Bool) (q ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hcorr : ∀ (y : Fin 2 → (Fin n → ZMod 2)) (sumX : Fin n → ZMod 2),
      q ≤ ∑ r : R, P.dist r *
        (if (P.proto r).evalSum y sumX = f sumX then (1 : ℝ) else 0))
    (kBound : ℕ)
    (hk_ge : (threePlayerGeneralConst : ℝ) * ε⁻¹ ^ 2 *
      ((c : ℝ) + Real.log (1 / ε) + 1) ^ 4 ≤ (kBound : ℝ)) :
    ∃ μ : LinearHyp (Fin n → ZMod 2) (2 ^ kBound) Bool → ℝ, IsProbDist μ ∧
      (∀ x : Fin n → ZMod 2, q - ε ≤
        ∑ h : LinearHyp (Fin n → ZMod 2) (2 ^ kBound) Bool,
          μ h * (if h.1 x = f x then (1 : ℝ) else 0)) ∧
      (∀ h : LinearHyp (Fin n → ZMod 2) (2 ^ kBound) Bool,
        ∃ V : LinearSubspace n, subspaceCodim V ≤ kBound ∧
          ∃ (ℓ : Fin (subspaceCodim V) → ((Fin n → ZMod 2) →+ ZMod 2))
            (dec : (Fin (subspaceCodim V) → ZMod 2) → Bool),
            ∀ x : Fin n → ZMod 2, h.1 x = dec (fun j => ℓ j x)) := by
  let G := Fin n → ZMod 2
  have hpow_pos : 1 ≤ 2 ^ kBound := Nat.one_le_pow _ _ (by norm_num)
  have : Nonempty (LinearHyp G (2 ^ kBound) Bool) := linearHyp_nonempty (Out := Bool) hpow_pos
  have hdist : ∀ D : G → ℝ, IsProbDist D →
      ∃ h : LinearHyp G (2 ^ kBound) Bool,
        q - ε ≤ ∑ x : G, D x * (if h.1 x = f x then (1 : ℝ) else 0) := by
    intro D hD
    have hG2_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2 :=
      pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
    let scoreR : R → ℝ := fun r =>
      ∑ x : G, D x * (((Fintype.card G : ℝ) ^ 2)⁻¹ *
        ∑ y : Fin 2 → G, if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0)
    have hR_ge : q ≤ ∑ r : R, P.dist r * scoreR r := by
      have hswap : ∑ r : R, P.dist r * scoreR r =
          ∑ x : G, D x * (((Fintype.card G : ℝ) ^ 2)⁻¹ *
            ∑ y : Fin 2 → G, ∑ r : R,
              P.dist r * (if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0)) := by
        dsimp only [scoreR]
        rw [Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : ∀ r : R, P.dist r * (D x * (((Fintype.card G : ℝ) ^ 2)⁻¹ *
            ∑ y : Fin 2 → G, if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0)) =
            (D x * ((Fintype.card G : ℝ) ^ 2)⁻¹) * (P.dist r *
              ∑ y : Fin 2 → G, if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0) :=
          fun r => by ring
        rw [Finset.sum_congr rfl fun r _ => h1 r, ← Finset.mul_sum, mul_assoc]
        congr 2
        have h2 : ∀ r : R, P.dist r * ∑ y : Fin 2 → G,
            (if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0) =
            ∑ y : Fin 2 → G, P.dist r *
              (if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0) :=
          fun r => Finset.mul_sum _ _ _
        rw [Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_comm]
      have h2G : (Fintype.card (Fin 2 → G) : ℝ) = (Fintype.card G : ℝ) ^ 2 := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      have hlb : q ≤ ∑ x : G, D x * (((Fintype.card G : ℝ) ^ 2)⁻¹ *
          ∑ y : Fin 2 → G, ∑ r : R,
            P.dist r * (if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0)) := by
        calc
          q = ∑ x : G, D x * (((Fintype.card G : ℝ) ^ 2)⁻¹ * ∑ _y : Fin 2 → G, q) := by
              have hc : ((Fintype.card G : ℝ) ^ 2)⁻¹ * ∑ _y : Fin 2 → G, q = q := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h2G, ← mul_assoc,
                  inv_mul_cancel₀ hG2_pos.ne', one_mul]
              simp_rw [hc, ← Finset.sum_mul, hD.2, one_mul]
          _ ≤ ∑ x : G, D x * (((Fintype.card G : ℝ) ^ 2)⁻¹ *
              ∑ y : Fin 2 → G, ∑ r : R,
                P.dist r * (if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0)) := by
              refine Finset.sum_le_sum fun x _ => ?_
              refine mul_le_mul_of_nonneg_left ?_ (hD.1 x)
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hG2_pos.le)
              exact Finset.sum_le_sum fun y _ => hcorr y x
      exact hlb.trans_eq hswap.symm
    obtain ⟨r₀, hr₀⟩ := exists_seed_ge_of_prob_avg P.dist P.dist_prob scoreR q hR_ge
    obtain ⟨V, g, hV_cod, hg_inv, hg_ge⟩ :=
      distributional_three_player_f2_extraction (P.proto r₀) f q hε_pos hε_le D hD hr₀
    have hcod_nat : subspaceCodim V ≤ kBound := by exact_mod_cast hV_cod.trans hk_ge
    have hcomp : HasLinearComplexity (2 ^ kBound) g :=
      (f2_subgroup_complexity_iff_linearSubspace_codim g).mpr ⟨V, hcod_nat, hg_inv⟩
    exact ⟨⟨g, hcomp⟩, hg_ge⟩
  obtain ⟨μ, hμ, hpt⟩ :=
    yao_minimax_exact_bool (fun (h : LinearHyp G (2 ^ kBound) Bool) x => h.1 x) f (q - ε) hdist
  refine ⟨μ, hμ, hpt, fun h => ?_⟩
  obtain ⟨V, hcod, hinv⟩ := (f2_subgroup_complexity_iff_linearSubspace_codim h.1).mp h.2
  obtain ⟨ℓ, dec, hfac⟩ := f2_linearSubspace_factors_through_linear_forms V h.1 hinv
  exact ⟨V, hcod, ℓ, dec, hfac⟩

/-- **HLY '19 `Theorem 12` (General `ε`):**
Every randomized `3`-player (`N = 2` prefix players + referee) `c`-bit one-way broadcast
protocol over `𝔽₂^n` solving `f(x_0 + x_1 + x_2)` with probability `≥ q` compresses to a
randomized `k`-linear-junta sketch with `k ≤ ⌈6.8e7 * ε⁻² * (c + ln(1/ε) + 1)^4⌉` and
pointwise success probability `≥ q - ε`. -/
theorem hly19_theorem12_three_player_f2_sketch_general {n c : ℕ} {R : Type*}
    [Fintype R] [Nonempty R]
    (P : RandOneWayBroadcast (Fin n → ZMod 2) 2 c R Bool)
    (f : (Fin n → ZMod 2) → Bool) (q ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hcorr : ∀ (y : Fin 2 → (Fin n → ZMod 2)) (sumX : Fin n → ZMod 2),
      q ≤ ∑ r : R, P.dist r *
        (if (P.proto r).evalSum y sumX = f sumX then (1 : ℝ) else 0)) :
    let kBound : ℕ :=
      Nat.ceil ((threePlayerGeneralConst : ℝ) * ε⁻¹ ^ 2 *
        ((c : ℝ) + Real.log (1 / ε) + 1) ^ 4)
    ∃ μ : LinearHyp (Fin n → ZMod 2) (2 ^ kBound) Bool → ℝ, IsProbDist μ ∧
      (∀ x : Fin n → ZMod 2, q - ε ≤
        ∑ h : LinearHyp (Fin n → ZMod 2) (2 ^ kBound) Bool,
          μ h * (if h.1 x = f x then (1 : ℝ) else 0)) ∧
      (∀ h : LinearHyp (Fin n → ZMod 2) (2 ^ kBound) Bool,
        ∃ V : LinearSubspace n, subspaceCodim V ≤ kBound ∧
          ∃ (ℓ : Fin (subspaceCodim V) → ((Fin n → ZMod 2) →+ ZMod 2))
            (dec : (Fin (subspaceCodim V) → ZMod 2) → Bool),
            ∀ x : Fin n → ZMod 2, h.1 x = dec (fun j => ℓ j x)) := by
  intro kBound
  exact three_player_f2_sketch_of_codim_bound P f q ε hε_pos hε_le hcorr kBound (Nat.le_ceil _)

/-- **HLY '19 `Theorem 12` (`O((c + 1)^4)` Polynomial Bound at `ε = 1 / 100`):**
Specialization of `three_player_f2_sketch_of_codim_bound` at `ε = 1 / 100`: any `3`-player
(`N = 2` prefix + referee) `c`-bit broadcast protocol solving `f(x_0 + x_1 + x_2)` with
probability `≥ q` compresses to a randomized `k`-linear-junta sketch with
`k ≤ threePlayerConst * (c + 1) ^ 4` (`O(c^4)`) and success probability `≥ q - 1 / 100`. -/
theorem hly19_theorem12_three_player_f2_sketch {n c : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (P : RandOneWayBroadcast (Fin n → ZMod 2) 2 c R Bool)
    (f : (Fin n → ZMod 2) → Bool) (q : ℝ)
    (hcorr : ∀ (y : Fin 2 → (Fin n → ZMod 2)) (sumX : Fin n → ZMod 2),
      q ≤ ∑ r : R, P.dist r *
        (if (P.proto r).evalSum y sumX = f sumX then (1 : ℝ) else 0)) :
    let kPoly : ℕ := threePlayerConst * (c + 1) ^ 4
    ∃ μ : LinearHyp (Fin n → ZMod 2) (2 ^ kPoly) Bool → ℝ, IsProbDist μ ∧
      (∀ x : Fin n → ZMod 2, q - 1 / 100 ≤
        ∑ h : LinearHyp (Fin n → ZMod 2) (2 ^ kPoly) Bool,
          μ h * (if h.1 x = f x then (1 : ℝ) else 0)) ∧
      (∀ h : LinearHyp (Fin n → ZMod 2) (2 ^ kPoly) Bool,
        ∃ V : LinearSubspace n, subspaceCodim V ≤ kPoly ∧
          ∃ (ℓ : Fin (subspaceCodim V) → ((Fin n → ZMod 2) →+ ZMod 2))
            (dec : (Fin (subspaceCodim V) → ZMod 2) → Bool),
            ∀ x : Fin n → ZMod 2, h.1 x = dec (fun j => ℓ j x)) := by
  intro kPoly
  have hlog100 : Real.log (1 / (1 / 100 : ℝ)) < 5 := by
    rw [one_div_one_div]; exact log_hundred_lt_five
  have hc_le : (c : ℝ) + Real.log (1 / (1 / 100 : ℝ)) + 1 ≤ 6 * ((c : ℝ) + 1) := by
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    linarith
  have hpow4 : ((c : ℝ) + Real.log (1 / (1 / 100 : ℝ)) + 1) ^ 4 ≤
      (6 * ((c : ℝ) + 1)) ^ 4 := by
    refine pow_le_pow_left₀ ?_ hc_le 4
    have hlog_nn : 0 ≤ Real.log (1 / (1 / 100 : ℝ)) := Real.log_nonneg (by norm_num)
    linarith
  have hk_real : (threePlayerGeneralConst : ℝ) * (1 / 100 : ℝ)⁻¹ ^ 2 *
      ((c : ℝ) + Real.log (1 / (1 / 100 : ℝ)) + 1) ^ 4 ≤ (kPoly : ℝ) := by
    dsimp only [kPoly, threePlayerGeneralConst, threePlayerConst]
    push_cast
    calc
      (68000000 : ℝ) * (1 / 100 : ℝ)⁻¹ ^ 2 *
          ((c : ℝ) + Real.log (1 / (1 / 100 : ℝ)) + 1) ^ 4
          ≤ 68000000 * 10000 * (6 * ((c : ℝ) + 1)) ^ 4 := by
            rw [show (1 / 100 : ℝ)⁻¹ ^ 2 = 10000 by norm_num]
            exact mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ = 881280000000000 * ((c : ℝ) + 1) ^ 4 := by ring
  exact three_player_f2_sketch_of_codim_bound P f q (1 / 100) (by norm_num) (by norm_num)
    hcorr kPoly hk_real

/-- **HLY '19 `Theorem 3` (`3 * n` Linear-Length XOR Streaming Collapse):**
Any randomized `c`-bit XOR turnstile streaming algorithm `A` over `𝔽₂^n` computing
`f(coordFreqSum σ)` with probability `≥ q` on all coordinate streams `σ` of linear length `3 * n`
collapses to a randomized `O((c + 1)^4)`-linear-junta sketch with error at most `1 / 100`. -/
theorem hly19_theorem3_linear_len_xor_streaming {n : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (A : RandCoordStreamAlgo n 2 R Bool)
    (f : (Fin n → ZMod 2) → Bool) (q : ℝ)
    (hcorr : ∀ σ : List (CoordUpdate n 2), σ.length = 3 * n →
      q ≤ ∑ r : R, A.dist r * (if (A.algo r).eval σ = f (coordFreqSum σ) then (1 : ℝ) else 0)) :
    let kPoly : ℕ := threePlayerConst * (A.spaceBits + 1) ^ 4
    ∃ μ : LinearHyp (Fin n → ZMod 2) (2 ^ kPoly) Bool → ℝ, IsProbDist μ ∧
      (∀ x : Fin n → ZMod 2, q - 1 / 100 ≤
        ∑ h : LinearHyp (Fin n → ZMod 2) (2 ^ kPoly) Bool,
          μ h * (if h.1 x = f x then (1 : ℝ) else 0)) ∧
      (∀ h : LinearHyp (Fin n → ZMod 2) (2 ^ kPoly) Bool,
        ∃ V : LinearSubspace n, subspaceCodim V ≤ kPoly ∧
          ∃ (ℓ : Fin (subspaceCodim V) → ((Fin n → ZMod 2) →+ ZMod 2))
            (dec : (Fin (subspaceCodim V) → ZMod 2) → Bool),
            ∀ x : Fin n → ZMod 2, h.1 x = dec (fun j => ℓ j x)) := by
  let P := randModularAlgo_to_oneWayBroadcast A.toRandModularAlgo 2
  have hP_corr : ∀ (y : Fin 2 → (Fin n → ZMod 2)) (sumX : Fin n → ZMod 2),
      q ≤ ∑ r : R, P.dist r * (if (P.proto r).evalSum y sumX = f sumX then (1 : ℝ) else 0) := by
    intro y sumX
    let vs : List (Fin n → ZMod 2) := List.ofFn y ++ [sumX - ∑ i : Fin 2, y i]
    let σ : List (CoordUpdate n 2) := vs.flatMap coordStreamOfVec
    have hlen : σ.length = 3 * n := by
      dsimp only [σ, vs]
      rw [List.length_flatMap, List.map_append, List.map_ofFn, List.sum_append]
      simp [coordStreamOfVec_length, List.sum_ofFn]
      ring
    have hfreq : coordFreqSum σ = sumX := by
      dsimp only [σ, vs]
      rw [coordFreqSum_flatMap_coordStreamOfVec]
      dsimp only [freqSum]
      rw [List.sum_append, List.sum_ofFn]
      simp only [List.sum_cons, List.sum_nil, add_zero, sum_add_sub_eq_target]
    have hsim : ∀ r : R, (P.proto r).evalSum y sumX = (A.algo r).eval σ := by
      intro r
      dsimp only [P]
      rw [OneWayDetBroadcast.evalSum, randModularAlgo_to_oneWayBroadcast_eval]
      exact (A.algo r).toModularAlgo_eval vs
    have hrand := hcorr σ hlen
    refine hrand.trans_eq (Finset.sum_congr rfl fun r _ => ?_)
    rw [hsim r, hfreq]
    rfl
  exact hly19_theorem12_three_player_f2_sketch P f q hP_corr

end ThreePlayerF2Collapse

/-! ## Section 3: Purely-Real `ℓ₂` Approximate Sketching & `Q_M` Yao Minimax (`[HLY19-E2]`, `[HLY19-E6]`) -/

section RealL2ApproxSketching

/-- **Published Complex Phase Bug Witness (`[HLY19-E2]`):**
Directly refutes the published arXiv `Theorem 14` complex-phase argument on two fronts:
1. `(Complex.exp ((1 - Real.pi : ℝ) * Complex.I)).re = Real.cos (1 - Real.pi) < -(1 / 2)`
   (contradicting `Re(e^{i(a - b)}) ≥ 0` when `a = 1`, `b = π`), and
2. `(1 : ℝ) - 4 * 1 = -3 < 0` (contradicting the published nonnegativity step `1 - 4 Re(...) ≥ 0`). -/
theorem thm14_published_complex_bug_witness :
    (Complex.exp (((1 - Real.pi : ℝ) : ℂ) * Complex.I)).re = Real.cos (1 - Real.pi) ∧
    Real.cos (1 - Real.pi) < -(1 / 2 : ℝ) ∧
    (1 : ℝ) - 4 * 1 = -(3 : ℝ) := by
  have hre : (Complex.exp (((1 - Real.pi : ℝ) : ℂ) * Complex.I)).re = Real.cos (1 - Real.pi) := by
    rw [Complex.exp_ofReal_mul_I_re]
  have hcos_eq : Real.cos (1 - Real.pi) = -Real.cos 1 := by
    rw [← Real.cos_neg, neg_sub, Real.cos_pi_sub]
  have hpi3 : (1 : ℝ) < Real.pi / 3 := by linarith [Real.pi_gt_three]
  have h1_mem : (1 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
  have hpi3_mem : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hcos1 : (1 / 2 : ℝ) < Real.cos 1 := by
    have hlt := Real.strictAntiOn_cos h1_mem hpi3_mem hpi3
    rwa [Real.cos_pi_div_three] at hlt
  refine ⟨hre, ?_, by norm_num⟩
  linarith [hcos_eq, hcos1]

/-- Finite grid quantization onto `Q_M = {0, 1/M, ..., M/M}` represented by `Fin (M + 1)`. -/
noncomputable def gridQuantize (M : ℕ) (u : ℝ) : Fin (M + 1) :=
  ⟨min (Nat.floor ((M : ℝ) * u)) M, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Decode a grid element `g x : Fin (M + 1)` to its real rational value `((g x).1 : ℝ) / M`. -/
noncomputable def gridEval {X : Type*} (M : ℕ) (g : X → Fin (M + 1)) (x : X) : ℝ :=
  ((g x).1 : ℝ) / (M : ℝ)

/-- Every grid evaluation lies in `[0, 1]` when `1 ≤ M`. -/
theorem gridEval_bounds {X : Type*} {M : ℕ} (hM : 1 ≤ M) (g : X → Fin (M + 1)) (x : X) :
    0 ≤ gridEval M g x ∧ gridEval M g x ≤ 1 := by
  dsimp only [gridEval]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hle : ((g x).1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (g x).isLt
  exact ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_le_one hM_pos).mpr hle⟩

/-- Rounding any `u ∈ [0, 1]` to `Q_M` introduces error at most `1 / M` when `1 ≤ M`. -/
theorem gridQuantize_approx {M : ℕ} (hM : 1 ≤ M) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |((gridQuantize M u).1 : ℝ) / (M : ℝ) - u| ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hprod_le : (M : ℝ) * u ≤ (M : ℝ) := mul_le_of_le_one_right hM_pos.le hu1
  have hfl_le : Nat.floor ((M : ℝ) * u) ≤ M := Nat.floor_le_of_le hprod_le
  have hmin : (gridQuantize M u).1 = Nat.floor ((M : ℝ) * u) := min_eq_left hfl_le
  rw [hmin]
  have hfl1 : (Nat.floor ((M : ℝ) * u) : ℝ) ≤ (M : ℝ) * u := Nat.floor_le (mul_nonneg hM_pos.le hu0)
  have hfl2 : (M : ℝ) * u < (Nat.floor ((M : ℝ) * u) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiv1 : (Nat.floor ((M : ℝ) * u) : ℝ) / (M : ℝ) ≤ u := by
    rw [div_le_iff₀ hM_pos]; linarith
  have hdiv2 : u - 1 / (M : ℝ) < (Nat.floor ((M : ℝ) * u) : ℝ) / (M : ℝ) := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hM_pos]
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Purely-Real Distributional `ℓ₂` Abelian Extraction (`[HLY19-E2]`, `[HLY19-E6]`):**
Given an `[0, 1]`-bounded one-way broadcast protocol `P : OneWayDetBroadcast G N c ℝ`, target
`f : G → [0, 1]`, and distribution `D` with average MSE `≤ ε`, replaces complex Fourier bounds
with two purely-real applications of `claim20_abelian_multiconv_fourier_decay_real` (for `h`
and `h^2`) plus even-moment Jensen (`avg_pow_two_mul_le`) and `Q_{2^N}` discretization,
yielding an `H`-invariant `g : LinearHyp G (m ^ (12 * (c + 1))) (Fin (2 ^ N + 1))` with MSE
at most `ε + 6 * 2^{-(N / 8)}`. -/
theorem l2_distributional_abelian_approx_extraction {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {m N c : ℕ} (hm_pos : 1 ≤ m) (hm_exp : ∀ x : G, m • x = 0)
    (hN_pos : 0 < N) (hN : 10 * Nat.clog 2 (Fintype.card G) ≤ N)
    (P : OneWayDetBroadcast G N c ℝ) (hP_bd : ∀ π z, 0 ≤ P.referee π z ∧ P.referee π z ≤ 1)
    (f : G → ℝ) (hf_bd : ∀ x : G, 0 ≤ f x ∧ f x ≤ 1) {ε : ℝ}
    (D : G → ℝ) (hD : IsProbDist D)
    (hmse : ∑ x : G, D x *
      (((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y : Fin N → G, (P.evalSum y x - f x) ^ 2) ≤ ε) :
    ∃ g : LinearHyp G (m ^ (12 * (c + 1))) (Fin (2 ^ N + 1)),
      ∑ x : G, D x * (gridEval (2 ^ N) g.1 x - f x) ^ 2 ≤ ε + 6 * (1 / 2 : ℝ) ^ (N / 8) := by
  classical
  have hGN_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ N :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) N
  have hsq_bd : ∀ (y : Fin N → G) (x : G), (P.evalSum y x - f x) ^ 2 ≤ 1 := by
    intro y x
    dsimp only [OneWayDetBroadcast.evalSum, OneWayDetBroadcast.eval]
    have hp := hP_bd (P.transcript y) (x - ∑ i : Fin N, y i)
    have hf := hf_bd x
    have habs : |P.referee (P.transcript y) (x - ∑ i : Fin N, y i) - f x| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [← sq_abs]
    nlinarith [abs_nonneg (P.referee (P.transcript y) (x - ∑ i : Fin N, y i) - f x)]
  let errY : (Fin N → G) → ℝ := fun y => ∑ x : G, D x * (P.evalSum y x - f x) ^ 2
  let scoreY : (Fin N → G) → ℝ := fun y => 1 - errY y
  have herrY_bd : ∀ y : Fin N → G, 0 ≤ errY y ∧ errY y ≤ 1 := by
    intro y
    constructor
    · refine Finset.sum_nonneg fun x _ => mul_nonneg (hD.1 x) (sq_nonneg _)
    · calc
        ∑ x : G, D x * (P.evalSum y x - f x) ^ 2
            ≤ ∑ x : G, D x := Finset.sum_le_sum fun x _ =>
                mul_le_of_le_one_right (hD.1 x) (hsq_bd y x)
        _ = 1 := hD.2
  have hscoreY_bd : ∀ y : Fin N → G, 0 ≤ scoreY y ∧ scoreY y ≤ 1 := fun y => by
    dsimp only [scoreY]; constructor <;> linarith [(herrY_bd y).1, (herrY_bd y).2]
  have hscore_sum : 1 - ε ≤ ((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y : Fin N → G, scoreY y := by
    have herr_eq : ((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y : Fin N → G, errY y =
        ∑ x : G, D x * (((Fintype.card G : ℝ) ^ N)⁻¹ *
          ∑ y : Fin N → G, (P.evalSum y x - f x) ^ 2) := by
      dsimp only [errY]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, mul_left_comm]
    have havg_err : ((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y : Fin N → G, errY y ≤ ε :=
      herr_eq.trans_le hmse
    have hsplit : ((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y : Fin N → G, scoreY y =
        1 - ((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y : Fin N → G, errY y := by
      dsimp only [scoreY]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, mul_sub,
        inv_mul_cancel₀ hGN_pos.ne']
    linarith
  let a : (Fin N → Fin (2 ^ c)) → ℝ := fun π =>
    ((Fintype.card G : ℝ) ^ N)⁻¹ * ((fiberBox P π).card : ℝ)
  let b : (Fin N → Fin (2 ^ c)) → ℝ := fun π =>
    if hne : (fiberBox P π).Nonempty then
      ((fiberBox P π).card : ℝ)⁻¹ * ∑ y ∈ fiberBox P π, scoreY y
    else 0
  have ha_nn : ∀ π, 0 ≤ a π := fun π => by dsimp only [a]; positivity
  have ha_sum : ∑ π : Fin N → Fin (2 ^ c), a π = 1 := by
    have hcnt := sum_eq_sum_fiberBox P (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hcnt
    dsimp only [a]
    rw [← Finset.mul_sum, hcnt, inv_mul_cancel₀ hGN_pos.ne']
  have hb_bd : ∀ π, 0 ≤ b π ∧ b π ≤ 1 := by
    intro π
    dsimp only [b]
    split_ifs with hne
    · have hcard_pos : (0 : ℝ) < ((fiberBox P π).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      constructor
      · refine mul_nonneg (inv_nonneg.mpr hcard_pos.le)
          (Finset.sum_nonneg fun y _ => (hscoreY_bd y).1)
      · have hle : ∑ y ∈ fiberBox P π, scoreY y ≤ ∑ _y ∈ fiberBox P π, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => (hscoreY_bd y).2
        rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
        calc
          ((fiberBox P π).card : ℝ)⁻¹ * ∑ y ∈ fiberBox P π, scoreY y
              ≤ ((fiberBox P π).card : ℝ)⁻¹ * ((fiberBox P π).card : ℝ) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard_pos.le)
          _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
    · norm_num
  have havg_ab : 1 - ε ≤ ∑ π : Fin N → Fin (2 ^ c), a π * b π := by
    have hsum_ab : ∑ π : Fin N → Fin (2 ^ c), a π * b π =
        ((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y : Fin N → G, scoreY y := by
      have hterm : ∀ π : Fin N → Fin (2 ^ c),
          a π * b π = ((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y ∈ fiberBox P π, scoreY y := by
        intro π
        dsimp only [a, b]
        split_ifs with hne
        · have hne0 : ((fiberBox P π).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
          field_simp [hne0]
        · have hemp : fiberBox P π = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          rw [hemp]; simp
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_eq_sum_fiberBox P scoreY]
    exact hscore_sum.trans_eq hsum_ab.symm
  have hcard_trans : Fintype.card (Fin N → Fin (2 ^ c)) = 2 ^ (c * N) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  obtain ⟨π₀, haπ₀, hbπ₀⟩ :=
    transcript_averaging_good_heavy hcard_trans a b ha_nn ha_sum hb_bd (1 - ε) havg_ab
  let A : Fin N → Finset G := fiberSlice P π₀
  have haπ₀_pos : 0 < a π₀ := lt_of_lt_of_le (by positivity) haπ₀
  have hbox_ne : (fiberBox P π₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : a π₀ = 0 := by simp [a, hemp]
    linarith
  have hA : ∀ i : Fin N, (A i).Nonempty := Fintype.piFinset_nonempty.mp hbox_ne
  let α : Fin N → ℝ := fun i => ((A i).card : ℝ) / (Fintype.card G : ℝ)
  have hα_bd : ∀ i, 0 ≤ α i ∧ α i ≤ 1 := fun i => by
    dsimp only [α]
    have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact ⟨div_nonneg (Nat.cast_nonneg _) hGpos.le,
      div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ (A i)) hGpos.le⟩
  have ha_eq_prod : a π₀ = ∏ i : Fin N, α i := by
    dsimp only [a, α]
    rw [card_fiberBox, Nat.cast_prod]
    have hprod_div : ∏ i : Fin N, ((A i).card : ℝ) / (Fintype.card G : ℝ) =
        (∏ i : Fin N, ((A i).card : ℝ)) / (Fintype.card G : ℝ) ^ N := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_div, div_eq_inv_mul]
  have hprod_ge : (1 / 2 : ℝ) ^ ((c + 1) * N) ≤ ∏ i : Fin N, α i := ha_eq_prod ▸ haπ₀
  let B := Finset.univ.filter fun i : Fin N => (1 / 2 : ℝ) ^ (2 * (c + 1)) ≤ α i
  have hB_size : N ≤ 2 * B.card := heavy_set_card_ge_half α hα_bd hprod_ge
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  let S : Finset (AddChar G Circle) := Finset.univ.filter fun γ =>
    (B.card : ℝ) / 2 ≤ ∑ i ∈ B, ‖abelianFourierCoeff (fun x => (normIndG G (A i) x : ℂ)) γ‖ ^ 2
  have hS : ∀ γ : AddChar G Circle,
      (B.card : ℝ) / 2 ≤ ∑ i ∈ B,
        ‖abelianFourierCoeff (fun x => (normIndG G (A i) x : ℂ)) γ‖ ^ 2 → γ ∈ S :=
    fun γ hγ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ⟩
  obtain ⟨Γ₀, hΓ₀_sub, hΓ₀_diss, hΓ₀_cov⟩ := exists_max_dissociated_subset S
  have hΓ₀_card : Γ₀.card ≤ 12 * (c + 1) :=
    heavy_chang_dissociated_bound A hA B hB_ne
      (fun i hi => (Finset.mem_filter.mp hi).2) Γ₀ hΓ₀_diss
      (fun γ hγ => (Finset.mem_filter.mp (hΓ₀_sub hγ)).2)
  let H := annihilatorSubgroup (S : Set (AddChar G Circle))
  have hH_quot : Nat.card (G ⧸ H) ≤ m ^ (12 * (c + 1)) := by
    have h1 := card_quotient_annihilator_le_exponent_pow hm_pos hm_exp S Γ₀ hΓ₀_cov
    exact h1.trans (Nat.pow_le_pow_right hm_pos hΓ₀_card)
  let h : G → ℝ := fun z => P.referee π₀ z
  let hsq : G → ℝ := fun z => (h z) ^ 2
  have hh_bd : ∀ z, |h z| ≤ 1 := fun z => by
    have hz := hP_bd π₀ z
    rw [abs_le]; constructor <;> linarith
  have hhsq_bd : ∀ z, |hsq z| ≤ 1 := fun z => by
    have hz := hP_bd π₀ z
    dsimp only [hsq]
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hdec1 := claim20_abelian_multiconv_fourier_decay_real hN_pos A hA B hB_size S hS h hh_bd
  have hdec2 := claim20_abelian_multiconv_fourier_decay_real hN_pos A hA B hB_size S hS hsq hhsq_bd
  let w0 : G → ℝ := fun x => (iterAbelianConv (fun z => (h z : ℂ)) (List.ofFn A) x).re
  let w1 : G → ℝ := fun x =>
    (abelianConv (iterAbelianConv (fun z => (h z : ℂ)) (List.ofFn A))
      (fun v => (normIndG G (subgroupFinset H) v : ℂ)) x).re
  let w2raw : G → ℝ := fun x => (iterAbelianConv (fun z => (hsq z : ℂ)) (List.ofFn A) x).re
  let w2 : G → ℝ := fun x =>
    (abelianConv (iterAbelianConv (fun z => (hsq z : ℂ)) (List.ofFn A))
      (fun v => (normIndG G (subgroupFinset H) v : ℂ)) x).re
  have hconv_real_gen : ∀ (fn : G → ℝ) (x : G),
      (iterAbelianConv (fun z => (fn z : ℂ)) (List.ofFn A) x).re =
        ((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ *
          ∑ y : ((i : Fin N) → A i), fn (x - ∑ i : Fin N, (y i).1) := by
    intro fn x
    rw [iterAbelianConv_listOfFn_eq_expect (fun z => (fn z : ℂ)) A hA x]
    have hcast : (((∏ i : Fin N, (A i).card : ℕ) : ℂ)⁻¹) =
        (((((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ : ℝ)) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hab_real_gen : ∀ (fn : G → ℝ) (x : G),
      (abelianConv (iterAbelianConv (fun z => (fn z : ℂ)) (List.ofFn A))
        (fun v => (normIndG G (subgroupFinset H) v : ℂ)) x).re =
      ((subgroupFinset H).card : ℝ)⁻¹ *
        ∑ v ∈ subgroupFinset H, (iterAbelianConv (fun z => (fn z : ℂ)) (List.ofFn A) (x - v)).re := by
    intro fn x
    dsimp only [abelianConv]
    have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hHc : ((subgroupFinset H).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (subgroupFinset_nonempty H).card_pos.ne'
    have hGinv : ((Fintype.card G : ℂ)⁻¹) = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hGinv, Complex.re_ofReal_mul, Complex.re_sum]
    have hterm : ∀ y : G,
        (iterAbelianConv (fun z => (fn z : ℂ)) (List.ofFn A) y *
          (normIndG G (subgroupFinset H) (x - y) : ℂ)).re =
        if x - y ∈ subgroupFinset H then
          ((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ)) *
            (iterAbelianConv (fun z => (fn z : ℂ)) (List.ofFn A) y).re
        else 0 := by
      intro y
      dsimp only [normIndG]
      by_cases hy : x - y ∈ subgroupFinset H
      · rw [ite_eq_left_iff.mpr fun h => absurd hy h, ite_eq_left_iff.mpr fun h => absurd hy h]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hy, ite_eq_right_iff.mpr fun h => absurd h hy]
        simp
    simp_rw [hterm]
    have hshift : ∑ y : G, (if x - y ∈ subgroupFinset H then
          ((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ)) *
            (iterAbelianConv (fun z => (fn z : ℂ)) (List.ofFn A) y).re else 0) =
        ((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ)) *
          ∑ v ∈ subgroupFinset H,
            (iterAbelianConv (fun z => (fn z : ℂ)) (List.ofFn A) (x - v)).re := by
      have hbij := Fintype.sum_equiv (Equiv.subLeft x)
        (fun y => if x - y ∈ subgroupFinset H then
          ((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ)) *
            (iterAbelianConv (fun z => (fn z : ℂ)) (List.ofFn A) y).re else 0)
        (fun v => if v ∈ subgroupFinset H then
          ((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ)) *
            (iterAbelianConv (fun z => (fn z : ℂ)) (List.ofFn A) (x - v)).re else 0)
        (fun y => by simp [Equiv.subLeft_apply, sub_sub_cancel])
      rw [hbij, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.mul_sum]
    rw [hshift, ← mul_assoc]
    have hcoeff : (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ)) =
        ((subgroupFinset H).card : ℝ)⁻¹ := by
      field_simp [hG_ne, hHc]
    rw [hcoeff]
  have hw1_inv : IsSubgroupInvariant H w1 := by
    intro x h₀ hh₀
    dsimp only [w1]
    rw [hab_real_gen h (x + h₀), hab_real_gen h x]
    congr 1
    refine Finset.sum_bij (fun v _ => v - h₀)
      (fun v hv => by
        rw [subgroupFinset, Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_univ _, H.sub_mem hv.2 hh₀⟩)
      (fun _ _ _ _ h => sub_left_inj.mp h)
      (fun v hv => ⟨v + h₀, by
        rw [subgroupFinset, Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_univ _, H.add_mem hv.2 hh₀⟩, by abel⟩)
      (fun v _ => by
        have hx : (x + h₀) - v = x - (v - h₀) := by abel
        rw [hx])
  have hw1_bd : ∀ x : G, 0 ≤ w1 x ∧ w1 x ≤ 1 := by
    intro x
    have hw0_bd : ∀ z : G, 0 ≤ w0 z ∧ w0 z ≤ 1 := by
      intro z
      dsimp only [w0]
      rw [hconv_real_gen h z]
      have hcnt : ((∏ i : Fin N, (A i).card : ℕ) : ℝ) =
          (Fintype.card ((i : Fin N) → A i) : ℝ) := by
        rw [Fintype.card_pi]; simp only [Fintype.card_coe, Nat.cast_prod]
      have hpos_p : (0 : ℝ) < ((∏ i : Fin N, (A i).card : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (hA i).card_pos)
      constructor
      · refine mul_nonneg (inv_nonneg.mpr hpos_p.le)
          (Finset.sum_nonneg fun y _ => (hP_bd π₀ _).1)
      · have hle : ∑ y : ((i : Fin N) → A i), h (z - ∑ i : Fin N, (y i).1) ≤
            ∑ _y : ((i : Fin N) → A i), (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => (hP_bd π₀ _).2
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hcnt] at hle
        calc
          ((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ *
              ∑ y : ((i : Fin N) → A i), h (z - ∑ i : Fin N, (y i).1)
              ≤ ((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ *
                  ((∏ i : Fin N, (A i).card : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos_p.le)
          _ = 1 := inv_mul_cancel₀ hpos_p.ne'
    dsimp only [w1]
    rw [hab_real_gen h x]
    have hHpos : (0 : ℝ) < ((subgroupFinset H).card : ℝ) :=
      Nat.cast_pos.mpr (subgroupFinset_nonempty H).card_pos
    constructor
    · refine mul_nonneg (inv_nonneg.mpr hHpos.le)
        (Finset.sum_nonneg fun v _ => (hw0_bd (x - v)).1)
    · have hle : ∑ v ∈ subgroupFinset H, w0 (x - v) ≤ ∑ _v ∈ subgroupFinset H, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ => (hw0_bd (x - v)).2
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
      calc
        ((subgroupFinset H).card : ℝ)⁻¹ * ∑ v ∈ subgroupFinset H, w0 (x - v)
            ≤ ((subgroupFinset H).card : ℝ)⁻¹ * ((subgroupFinset H).card : ℝ) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hHpos.le)
        _ = 1 := inv_mul_cancel₀ hHpos.ne'
  have hw1_sq_le_w2 : ∀ x : G, w1 x ^ 2 ≤ w2 x := by
    intro x
    have hw0_sq : ∀ z : G, w0 z ^ 2 ≤ w2raw z := by
      intro z
      dsimp only [w0, w2raw]
      rw [hconv_real_gen h z, hconv_real_gen hsq z]
      have hcnt : ((∏ i : Fin N, (A i).card : ℕ) : ℝ) =
          ((Finset.univ : Finset ((i : Fin N) → A i)).card : ℝ) := by
        rw [Finset.card_univ, Fintype.card_pi]
        simp only [Fintype.card_coe, Nat.cast_prod]
      have hnePi : (Finset.univ : Finset ((i : Fin N) → A i)).Nonempty :=
        ⟨fun i => ⟨(hA i).choose, (hA i).choose_spec⟩, Finset.mem_univ _⟩
      rw [hcnt]
      have hj := avg_pow_two_mul_le (Finset.univ : Finset ((i : Fin N) → A i))
        hnePi 1 (fun y => h (z - ∑ i : Fin N, (y i).1))
      simpa only [mul_one, hsq] using hj
    dsimp only [w1, w2]
    rw [hab_real_gen h x, hab_real_gen hsq x]
    have hHne := subgroupFinset_nonempty H
    have hHpos : (0 : ℝ) < ((subgroupFinset H).card : ℝ) := Nat.cast_pos.mpr hHne.card_pos
    have hj := avg_pow_two_mul_le (subgroupFinset H) hHne 1 (fun v => w0 (x - v))
    have hsum_le : ((subgroupFinset H).card : ℝ)⁻¹ * ∑ v ∈ subgroupFinset H, w0 (x - v) ^ 2 ≤
        ((subgroupFinset H).card : ℝ)⁻¹ * ∑ v ∈ subgroupFinset H, w2raw (x - v) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hw0_sq (x - v))
        (inv_nonneg.mpr hHpos.le)
    calc
      (((subgroupFinset H).card : ℝ)⁻¹ * ∑ v ∈ subgroupFinset H, w0 (x - v)) ^ 2
          ≤ ((subgroupFinset H).card : ℝ)⁻¹ * ∑ v ∈ subgroupFinset H, w0 (x - v) ^ 2 := by
            simpa only [mul_one] using hj
      _ ≤ ((subgroupFinset H).card : ℝ)⁻¹ * ∑ v ∈ subgroupFinset H, w2raw (x - v) := hsum_le
  have hbox_mse : ∀ x : G,
      ((fiberBox P π₀).card : ℝ)⁻¹ * ∑ y ∈ fiberBox P π₀, (P.evalSum y x - f x) ^ 2 =
      w2raw x - 2 * f x * w0 x + f x ^ 2 := by
    intro x
    let eBox : ((i : Fin N) → A i) ≃ fiberBox P π₀ :=
      { toFun := fun y => ⟨fun i => (y i).1, by
          rw [mem_fiberBox_iff, transcript_eq_iff_forall_msg]
          intro i
          exact (Finset.mem_filter.mp (y i).2).2⟩
        invFun := fun y i => ⟨y.1 i, by
          have hy := y.2
          rw [mem_fiberBox_iff, transcript_eq_iff_forall_msg] at hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy i⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext rfl }
    have hcard_box : ((fiberBox P π₀).card : ℝ) = ((∏ i : Fin N, (A i).card : ℕ) : ℝ) := by
      rw [card_fiberBox]
    have hsum_box : ∑ y ∈ fiberBox P π₀, (P.evalSum y x - f x) ^ 2 =
        ∑ y : ((i : Fin N) → A i), (h (x - ∑ i : Fin N, (y i).1) - f x) ^ 2 := by
      have h1 : ∑ y ∈ fiberBox P π₀, (P.evalSum y x - f x) ^ 2 =
          ∑ y : fiberBox P π₀, (P.evalSum y.1 x - f x) ^ 2 :=
        (Finset.sum_coe_sort (fiberBox P π₀) _).symm
      rw [h1]
      refine (Fintype.sum_equiv eBox _ _ fun y => ?_).symm
      have hy_trans : P.transcript (eBox y).1 = π₀ := (mem_fiberBox_iff P π₀ _).mp (eBox y).2
      simp only [OneWayDetBroadcast.evalSum, OneWayDetBroadcast.eval, h, hy_trans]
      rfl
    have hcnt : (Fintype.card ((i : Fin N) → A i) : ℝ) =
        ((∏ i : Fin N, (A i).card : ℕ) : ℝ) := by
      rw [Fintype.card_pi]; simp only [Fintype.card_coe, Nat.cast_prod]
    have hprod_pos : (0 : ℝ) < ((∏ i : Fin N, (A i).card : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (hA i).card_pos)
    have hexpand : ∑ y : ((i : Fin N) → A i), (h (x - ∑ i : Fin N, (y i).1) - f x) ^ 2 =
        (∑ y : ((i : Fin N) → A i), hsq (x - ∑ i : Fin N, (y i).1)) -
        2 * f x * (∑ y : ((i : Fin N) → A i), h (x - ∑ i : Fin N, (y i).1)) +
        ((∏ i : Fin N, (A i).card : ℕ) : ℝ) * f x ^ 2 := by
      have hpt : ∀ y : ((i : Fin N) → A i), (h (x - ∑ i : Fin N, (y i).1) - f x) ^ 2 =
          hsq (x - ∑ i : Fin N, (y i).1) +
          (-(2 * f x * h (x - ∑ i : Fin N, (y i).1)) + f x ^ 2) := by
        intro y; dsimp only [hsq]; ring
      rw [Finset.sum_congr rfl fun y _ => hpt y, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcnt]
      ring
    rw [hsum_box, hcard_box, hexpand]
    dsimp only [w2raw, w0]
    rw [hconv_real_gen hsq x, hconv_real_gen h x]
    have hinv : ((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ *
        ((∏ i : Fin N, (A i).card : ℕ) : ℝ) = 1 := inv_mul_cancel₀ hprod_pos.ne'
    calc
      ((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ *
          ((∑ y : ((i : Fin N) → A i), hsq (x - ∑ i : Fin N, (y i).1)) -
            2 * f x * (∑ y : ((i : Fin N) → A i), h (x - ∑ i : Fin N, (y i).1)) +
            ((∏ i : Fin N, (A i).card : ℕ) : ℝ) * f x ^ 2)
          = ((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ *
              (∑ y : ((i : Fin N) → A i), hsq (x - ∑ i : Fin N, (y i).1)) -
            2 * f x * (((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ *
              (∑ y : ((i : Fin N) → A i), h (x - ∑ i : Fin N, (y i).1))) +
            (((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ *
              ((∏ i : Fin N, (A i).card : ℕ) : ℝ)) * f x ^ 2 := by ring
      _ = ((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ *
              (∑ y : ((i : Fin N) → A i), hsq (x - ∑ i : Fin N, (y i).1)) -
            2 * f x * (((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ *
              (∑ y : ((i : Fin N) → A i), h (x - ∑ i : Fin N, (y i).1))) +
            1 * f x ^ 2 := by rw [hinv]
      _ = _ := by ring
  have errBox_le :
      ∑ x : G, D x * (w2raw x - 2 * f x * w0 x + f x ^ 2) ≤ ε + (1 / 2 : ℝ) ^ N := by
    have hleft_eq : ∑ x : G, D x * (w2raw x - 2 * f x * w0 x + f x ^ 2) = 1 - b π₀ := by
      dsimp only [b]
      rw [dite_eq_left_iff.mpr fun h => absurd hbox_ne h]
      dsimp only [scoreY, errY]
      have hcard_pos : (0 : ℝ) < ((fiberBox P π₀).card : ℝ) := Nat.cast_pos.mpr hbox_ne.card_pos
      have h1 : ((fiberBox P π₀).card : ℝ)⁻¹ * ∑ y ∈ fiberBox P π₀, (1 - errY y) =
          1 - ((fiberBox P π₀).card : ℝ)⁻¹ * ∑ y ∈ fiberBox P π₀, errY y := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
          inv_mul_cancel₀ hcard_pos.ne']
      rw [h1, sub_sub_cancel]
      dsimp only [errY]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, mul_left_comm, hbox_mse x]
    rw [hleft_eq]
    linarith
  have hw1_mse : ∑ x : G, D x * (w1 x - f x) ^ 2 ≤
      ε + (1 / 2 : ℝ) ^ N + 3 * ((Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4)) := by
    have hpt : ∀ x : G,
        (w1 x - f x) ^ 2 ≤ (w2raw x - 2 * f x * w0 x + f x ^ 2) +
          3 * ((Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4)) := by
      intro x
      have hw12 : w1 x ^ 2 ≤ w2 x := hw1_sq_le_w2 x
      have hd1 : |w0 x - w1 x| ≤ (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) := hdec1 x
      have hd2 : |w2raw x - w2 x| ≤ (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) := hdec2 x
      have hw2_sub : w2 x - w2raw x ≤ (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) :=
        (abs_sub_le_iff.mp hd2).2
      have hw0_sub : w0 x - w1 x ≤ (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) :=
        (abs_sub_le_iff.mp hd1).1
      have hfx := hf_bd x
      have h2fx : 2 * f x * (w0 x - w1 x) ≤
          2 * ((Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4)) := by
        calc
          2 * f x * (w0 x - w1 x) ≤ 2 * f x * ((Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4)) :=
              mul_le_mul_of_nonneg_left hw0_sub (by linarith)
          _ ≤ 2 * 1 * ((Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 2 * ((Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4)) := by ring
      calc
        (w1 x - f x) ^ 2 = w1 x ^ 2 - 2 * f x * w1 x + f x ^ 2 := by ring
        _ ≤ w2 x - 2 * f x * w1 x + f x ^ 2 := by linarith
        _ = (w2raw x - 2 * f x * w0 x + f x ^ 2) + (w2 x - w2raw x) +
              2 * f x * (w0 x - w1 x) := by ring
        _ ≤ (w2raw x - 2 * f x * w0 x + f x ^ 2) +
              (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) +
              2 * ((Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4)) := by linarith
        _ = (w2raw x - 2 * f x * w0 x + f x ^ 2) +
              3 * ((Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4)) := by ring
    calc
      ∑ x : G, D x * (w1 x - f x) ^ 2
          ≤ ∑ x : G, D x * ((w2raw x - 2 * f x * w0 x + f x ^ 2) +
              3 * ((Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4))) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hD.1 x)
      _ = (∑ x : G, D x * (w2raw x - 2 * f x * w0 x + f x ^ 2)) +
            3 * ((Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hD.2, one_mul]
      _ ≤ ε + (1 / 2 : ℝ) ^ N + 3 * ((Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4)) := by
            linarith [errBox_le]
  let gQ : G → Fin (2 ^ N + 1) := fun x => gridQuantize (2 ^ N) (w1 x)
  have hgQ_inv : IsSubgroupInvariant H gQ := by
    intro x h₀ hh₀
    dsimp only [gQ]
    rw [hw1_inv x h₀ hh₀]
  have h2N_pos : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
  have hgQ_pt : ∀ x : G, (gridEval (2 ^ N) gQ x - f x) ^ 2 ≤
      (w1 x - f x) ^ 2 + 2 * (1 / 2 : ℝ) ^ N := by
    intro x
    have hdiff : |gridEval (2 ^ N) gQ x - w1 x| ≤ (1 / 2 : ℝ) ^ N := by
      have h1 := gridQuantize_approx h2N_pos (hw1_bd x).1 (hw1_bd x).2
      have hcast : 1 / ((2 ^ N : ℕ) : ℝ) = (1 / 2 : ℝ) ^ N := by
        push_cast; simp [one_div, inv_pow]
      dsimp only [gridEval, gQ] at h1 ⊢
      rwa [← hcast]
    have hge_bd := gridEval_bounds h2N_pos gQ x
    have hw_bd := hw1_bd x
    have hf_b := hf_bd x
    have hsum_abs : |gridEval (2 ^ N) gQ x + w1 x - 2 * f x| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have hprod_le : (gridEval (2 ^ N) gQ x - f x) ^ 2 - (w1 x - f x) ^ 2 ≤
        2 * (1 / 2 : ℝ) ^ N := by
      have hfac : (gridEval (2 ^ N) gQ x - f x) ^ 2 - (w1 x - f x) ^ 2 =
          (gridEval (2 ^ N) gQ x - w1 x) * (gridEval (2 ^ N) gQ x + w1 x - 2 * f x) := by ring
      rw [hfac]
      calc
        (gridEval (2 ^ N) gQ x - w1 x) * (gridEval (2 ^ N) gQ x + w1 x - 2 * f x)
            ≤ |(gridEval (2 ^ N) gQ x - w1 x) * (gridEval (2 ^ N) gQ x + w1 x - 2 * f x)| :=
              le_abs_self _
        _ = |gridEval (2 ^ N) gQ x - w1 x| * |gridEval (2 ^ N) gQ x + w1 x - 2 * f x| :=
              abs_mul _ _
        _ ≤ (1 / 2 : ℝ) ^ N * 2 := mul_le_mul hdiff hsum_abs (abs_nonneg _) (by positivity)
        _ = 2 * (1 / 2 : ℝ) ^ N := by ring
    linarith
  have hgQ_mse : ∑ x : G, D x * (gridEval (2 ^ N) gQ x - f x) ^ 2 ≤
      ε + 6 * (1 / 2 : ℝ) ^ (N / 8) := by
    have herr := abelian_error_decay_combine hN
    calc
      ∑ x : G, D x * (gridEval (2 ^ N) gQ x - f x) ^ 2
          ≤ ∑ x : G, D x * ((w1 x - f x) ^ 2 + 2 * (1 / 2 : ℝ) ^ N) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hgQ_pt x) (hD.1 x)
      _ = (∑ x : G, D x * (w1 x - f x) ^ 2) + 2 * (1 / 2 : ℝ) ^ N := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hD.2, one_mul]
      _ ≤ ε + 3 * ((1 / 2 : ℝ) ^ N + (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4)) := by
            linarith [hw1_mse]
      _ ≤ ε + 3 * (2 * (1 / 2 : ℝ) ^ (N / 8)) := by linarith
      _ = ε + 6 * (1 / 2 : ℝ) ^ (N / 8) := by ring
  exact ⟨⟨gQ, H, hH_quot, hgQ_inv⟩, hgQ_mse⟩

/-- **HLY '19 `Theorem 18` (Purely-Real Abelian `ℓ₂` Approximate Sketching, `[HLY19-E2]`,
`[HLY19-E6]`):**
For any finite abelian group `G` of exponent `m ≥ 1`, `N ≥ 10 * Nat.clog 2 |G|` (`N ≥ 1`), and
any `[0, 1]`-bounded randomized `(N + 1)`-player one-way broadcast protocol solving `f(∑ x_i)`
with expected squared error `≤ ε`, there exists a randomized linear sketch `μ` supported on
finite-grid functions `LinearHyp G (m ^ (12 * (c + 1))) (Fin (2 ^ N + 1))` (with explicit
quotient factoring `AbelianLinearSketch G (G ⧸ H) ℝ`) achieving pointwise MSE
`≤ ε + 6 * 2^{-(N / 8)}` (factor-1 in `ε`). -/
theorem hly19_theorem18_abelian_l2_approx_sketch {G R : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Fintype R] [Nonempty R] {m N c : ℕ} (hm_pos : 1 ≤ m)
    (hm_exp : ∀ x : G, m • x = 0) (hN_pos : 0 < N)
    (hN : 10 * Nat.clog 2 (Fintype.card G) ≤ N)
    (P : RandOneWayBroadcast G N c R ℝ)
    (hP_bd : ∀ r π z, 0 ≤ (P.proto r).referee π z ∧ (P.proto r).referee π z ≤ 1)
    (f : G → ℝ) (hf_bd : ∀ x : G, 0 ≤ f x ∧ f x ≤ 1) (ε : ℝ)
    (hmse : ∀ (y : Fin N → G) (sumX : G),
      ∑ r : R, P.dist r * ((P.proto r).evalSum y sumX - f sumX) ^ 2 ≤ ε) :
    ∃ μ : LinearHyp G (m ^ (12 * (c + 1))) (Fin (2 ^ N + 1)) → ℝ, IsProbDist μ ∧
      (∀ x : G, ∑ h : LinearHyp G (m ^ (12 * (c + 1))) (Fin (2 ^ N + 1)),
          μ h * (gridEval (2 ^ N) h.1 x - f x) ^ 2 ≤ ε + 6 * (1 / 2 : ℝ) ^ (N / 8)) ∧
      (∀ h : LinearHyp G (m ^ (12 * (c + 1))) (Fin (2 ^ N + 1)),
        ∃ (H : AddSubgroup G) (L : AbelianLinearSketch G (G ⧸ H) ℝ),
          Nat.card (G ⧸ H) ≤ m ^ (12 * (c + 1)) ∧ ∀ x : G, L.eval x = gridEval (2 ^ N) h.1 x) := by
  have hm_pow_pos : 1 ≤ m ^ (12 * (c + 1)) := Nat.one_le_pow _ _ hm_pos
  have : Nonempty (LinearHyp G (m ^ (12 * (c + 1))) (Fin (2 ^ N + 1))) :=
    linearHyp_nonempty (Out := Fin (2 ^ N + 1)) hm_pow_pos
  have hdist : ∀ D : G → ℝ, IsProbDist D →
      ∃ h : LinearHyp G (m ^ (12 * (c + 1))) (Fin (2 ^ N + 1)),
        ∑ x : G, D x * (gridEval (2 ^ N) h.1 x - f x) ^ 2 ≤ ε + 6 * (1 / 2 : ℝ) ^ (N / 8) := by
    intro D hD
    have hGN_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ N :=
      pow_pos (Nat.cast_pos.mpr Fintype.card_pos) N
    let errR : R → ℝ := fun r =>
      ∑ x : G, D x * (((Fintype.card G : ℝ) ^ N)⁻¹ *
        ∑ y : Fin N → G, ((P.proto r).evalSum y x - f x) ^ 2)
    have hR_le : ∑ r : R, P.dist r * errR r ≤ ε := by
      have hswap : ∑ r : R, P.dist r * errR r =
          ∑ x : G, D x * (((Fintype.card G : ℝ) ^ N)⁻¹ *
            ∑ y : Fin N → G, ∑ r : R,
              P.dist r * ((P.proto r).evalSum y x - f x) ^ 2) := by
        dsimp only [errR]
        rw [Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : ∀ r : R, P.dist r * (D x * (((Fintype.card G : ℝ) ^ N)⁻¹ *
            ∑ y : Fin N → G, ((P.proto r).evalSum y x - f x) ^ 2)) =
            (D x * ((Fintype.card G : ℝ) ^ N)⁻¹) * (P.dist r *
              ∑ y : Fin N → G, ((P.proto r).evalSum y x - f x) ^ 2) :=
          fun r => by ring
        rw [Finset.sum_congr rfl fun r _ => h1 r, ← Finset.mul_sum, mul_assoc]
        congr 2
        have h2 : ∀ r : R, P.dist r * ∑ y : Fin N → G, ((P.proto r).evalSum y x - f x) ^ 2 =
            ∑ y : Fin N → G, P.dist r * ((P.proto r).evalSum y x - f x) ^ 2 :=
          fun r => Finset.mul_sum _ _ _
        rw [Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_comm]
      rw [hswap]
      calc
        ∑ x : G, D x * (((Fintype.card G : ℝ) ^ N)⁻¹ *
            ∑ y : Fin N → G, ∑ r : R, P.dist r * ((P.proto r).evalSum y x - f x) ^ 2)
            ≤ ∑ x : G, D x * (((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ _y : Fin N → G, ε) := by
              refine Finset.sum_le_sum fun x _ => ?_
              refine mul_le_mul_of_nonneg_left ?_ (hD.1 x)
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hGN_pos.le)
              exact Finset.sum_le_sum fun y _ => hmse y x
        _ = ε := by
              have hc : ((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ _y : Fin N → G, ε = ε := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                  nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, inv_mul_cancel₀ hGN_pos.ne', one_mul]
              simp_rw [hc, ← Finset.sum_mul, hD.2, one_mul]
    obtain ⟨r₀, hr₀⟩ := exists_seed_le_of_prob_avg P.dist P.dist_prob errR ε hR_le
    exact l2_distributional_abelian_approx_extraction hm_pos hm_exp hN_pos hN
      (P.proto r₀) (hP_bd r₀) f hf_bd D hD hr₀
  obtain ⟨μ, hμ, hpt⟩ :=
    yao_minimax_l2_grid (fun (h : LinearHyp G (m ^ (12 * (c + 1))) (Fin (2 ^ N + 1))) x =>
      gridEval (2 ^ N) h.1 x) f (ε + 6 * (1 / 2 : ℝ) ^ (N / 8)) hdist
  refine ⟨μ, hμ, hpt, fun h => ?_⟩
  rcases h.2 with ⟨H, hcard, hinv⟩
  let gR : G → ℝ := fun x => gridEval (2 ^ N) h.1 x
  have hgR_inv : IsSubgroupInvariant H gR := fun x h₀ hh₀ => by
    dsimp only [gR, gridEval]; rw [hinv x h₀ hh₀]
  exact ⟨H, abelianLinearSketchOfSubgroup H gR hgR_inv, hcard, fun x => rfl⟩

/-- **HLY '19 `Theorem 14` (Repaired Purely-Real `𝔽₂` `ℓ₂` Approximate Sketching):**
Specialization of `hly19_theorem18_abelian_l2_approx_sketch` to `G = Fin n → ZMod 2` (`m = 2`,
`N ≥ 10 * n`), compressing `[0, 1]`-valued `(N + 1)`-player `c`-bit protocols to randomized
`k`-linear-junta real sketches (`k ≤ 12 * (c + 1)`) with factor-1 MSE `≤ ε + 6 * 2^{-(N / 8)}`. -/
theorem hly19_theorem14_f2_l2_approx_sketch {n N c : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (hN_pos : 0 < N) (hN : 10 * n ≤ N)
    (P : RandOneWayBroadcast (Fin n → ZMod 2) N c R ℝ)
    (hP_bd : ∀ r π z, 0 ≤ (P.proto r).referee π z ∧ (P.proto r).referee π z ≤ 1)
    (f : (Fin n → ZMod 2) → ℝ) (hf_bd : ∀ x : Fin n → ZMod 2, 0 ≤ f x ∧ f x ≤ 1) (ε : ℝ)
    (hmse : ∀ (y : Fin N → (Fin n → ZMod 2)) (sumX : Fin n → ZMod 2),
      ∑ r : R, P.dist r * ((P.proto r).evalSum y sumX - f sumX) ^ 2 ≤ ε) :
    ∃ μ : LinearHyp (Fin n → ZMod 2) (2 ^ (12 * (c + 1))) (Fin (2 ^ N + 1)) → ℝ,
      IsProbDist μ ∧
      (∀ x : Fin n → ZMod 2,
        ∑ h : LinearHyp (Fin n → ZMod 2) (2 ^ (12 * (c + 1))) (Fin (2 ^ N + 1)),
          μ h * (gridEval (2 ^ N) h.1 x - f x) ^ 2 ≤ ε + 6 * (1 / 2 : ℝ) ^ (N / 8)) ∧
      (∀ h : LinearHyp (Fin n → ZMod 2) (2 ^ (12 * (c + 1))) (Fin (2 ^ N + 1)),
        ∃ V : LinearSubspace n, subspaceCodim V ≤ 12 * (c + 1) ∧
          ∃ (ℓ : Fin (subspaceCodim V) → ((Fin n → ZMod 2) →+ ZMod 2))
            (dec : (Fin (subspaceCodim V) → ZMod 2) → ℝ),
            ∀ x : Fin n → ZMod 2, gridEval (2 ^ N) h.1 x = dec (fun j => ℓ j x)) := by
  have hm_exp : ∀ x : Fin n → ZMod 2, 2 • x = 0 := by
    intro x; funext i
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    rfl
  have hclog : Nat.clog 2 (Fintype.card (Fin n → ZMod 2)) ≤ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card 2, Nat.clog_pow _ _ (by norm_num)]
  have hN_log : 10 * Nat.clog 2 (Fintype.card (Fin n → ZMod 2)) ≤ N := by omega
  obtain ⟨μ, hμ, hpt, _⟩ :=
    hly19_theorem18_abelian_l2_approx_sketch (by norm_num : 1 ≤ 2) hm_exp hN_pos hN_log
      P hP_bd f hf_bd ε hmse
  refine ⟨μ, hμ, hpt, fun h => ?_⟩
  obtain ⟨V, hcod, hinv⟩ := (f2_subgroup_complexity_iff_linearSubspace_codim h.1).mp h.2
  have hinv_real : ∀ x h₀ : Fin n → ZMod 2, h₀ ∈ V →
      gridEval (2 ^ N) h.1 (x + h₀) = gridEval (2 ^ N) h.1 x := by
    intro x h₀ hh₀
    dsimp only [gridEval]
    rw [hinv x h₀ hh₀]
  obtain ⟨ℓ, dec, hfac⟩ :=
    f2_linearSubspace_factors_through_linear_forms V (fun x => gridEval (2 ^ N) h.1 x) hinv_real
  exact ⟨V, hcod, ℓ, dec, hfac⟩

/-- **HLY '19 `Theorem 7` (`Ω(n^2 log p)` `ℓ₂`-Approximate Modular Streaming Collapse):**
Any `[0, 1]`-bounded `c`-bit randomized coordinate streaming algorithm over `𝔽_p^n` (`p ≥ 2`,
`n ≥ 1`) achieving MSE `≤ ε` on all streams of length `(10 * n * ⌈log₂ p⌉ + 1) * n` collapses
to a randomized `p ^ (12 * (c + 1))`-complexity linear sketch with pointwise MSE
`≤ ε + 6 * 2^{-(10 * n * ⌈log₂ p⌉ / 8)}`. -/
theorem hly19_theorem7_mod_p_l2_streaming {n p : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (hn : 1 ≤ n) [NeZero p] (hp : 2 ≤ p) (A : RandCoordStreamAlgo n p R ℝ)
    (hA_bd : ∀ r q, 0 ≤ (A.algo r).decode q ∧ (A.algo r).decode q ≤ 1)
    (f : (Fin n → ZMod p) → ℝ) (hf_bd : ∀ x : Fin n → ZMod p, 0 ≤ f x ∧ f x ≤ 1) (ε : ℝ)
    (hmse : ∀ σ : List (CoordUpdate n p), σ.length = (10 * (n * Nat.clog 2 p) + 1) * n →
      ∑ r : R, A.dist r * ((A.algo r).eval σ - f (coordFreqSum σ)) ^ 2 ≤ ε) :
    let N := 10 * (n * Nat.clog 2 p)
    ∃ μ : LinearHyp (Fin n → ZMod p) (p ^ (12 * (A.spaceBits + 1))) (Fin (2 ^ N + 1)) → ℝ,
      IsProbDist μ ∧
      (∀ x : Fin n → ZMod p,
        ∑ h : LinearHyp (Fin n → ZMod p) (p ^ (12 * (A.spaceBits + 1))) (Fin (2 ^ N + 1)),
          μ h * (gridEval (2 ^ N) h.1 x - f x) ^ 2 ≤ ε + 6 * (1 / 2 : ℝ) ^ (N / 8)) ∧
      (∀ h : LinearHyp (Fin n → ZMod p) (p ^ (12 * (A.spaceBits + 1))) (Fin (2 ^ N + 1)),
        ∃ (H : AddSubgroup (Fin n → ZMod p))
          (L : AbelianLinearSketch (Fin n → ZMod p) ((Fin n → ZMod p) ⧸ H) ℝ),
          Nat.card ((Fin n → ZMod p) ⧸ H) ≤ p ^ (12 * (A.spaceBits + 1)) ∧
          ∀ x : Fin n → ZMod p, L.eval x = gridEval (2 ^ N) h.1 x) := by
  intro N
  have hclog_pos : 1 ≤ Nat.clog 2 p := by
    have : 0 < Nat.clog 2 p := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hN_pos : 0 < N := by
    dsimp only [N]
    have hnp : 1 ≤ n * Nat.clog 2 p := Nat.mul_pos hn hclog_pos
    omega
  have hm_exp : ∀ x : Fin n → ZMod p, p • x = 0 := by
    intro x; funext i; simp [nsmul_eq_mul]
  have hclog : Nat.clog 2 (Fintype.card (Fin n → ZMod p)) ≤ n * Nat.clog 2 p := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card p]
    have hp_le : p ^ n ≤ (2 ^ Nat.clog 2 p) ^ n :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) p) n
    rw [← pow_mul, mul_comm (Nat.clog 2 p) n] at hp_le
    exact Nat.clog_le_of_le_pow hp_le
  have hN_log : 10 * Nat.clog 2 (Fintype.card (Fin n → ZMod p)) ≤ N := by
    dsimp only [N]
    exact Nat.mul_le_mul_left 10 hclog
  let P := randModularAlgo_to_oneWayBroadcast A.toRandModularAlgo N
  have hP_bd : ∀ r π z, 0 ≤ (P.proto r).referee π z ∧ (P.proto r).referee π z ≤ 1 := by
    intro r π z
    exact hA_bd r _
  have hP_mse : ∀ (y : Fin N → (Fin n → ZMod p)) (sumX : Fin n → ZMod p),
      ∑ r : R, P.dist r * ((P.proto r).evalSum y sumX - f sumX) ^ 2 ≤ ε := by
    intro y sumX
    let vs : List (Fin n → ZMod p) := List.ofFn y ++ [sumX - ∑ i : Fin N, y i]
    let σ : List (CoordUpdate n p) := vs.flatMap coordStreamOfVec
    have hlen : σ.length = (10 * (n * Nat.clog 2 p) + 1) * n := by
      dsimp only [σ, vs]
      rw [List.length_flatMap, List.map_append, List.map_ofFn, List.sum_append]
      simp [coordStreamOfVec_length, List.sum_ofFn, N, add_mul]
    have hfreq : coordFreqSum σ = sumX := by
      dsimp only [σ, vs]
      rw [coordFreqSum_flatMap_coordStreamOfVec]
      dsimp only [freqSum]
      rw [List.sum_append, List.sum_ofFn]
      simp only [List.sum_cons, List.sum_nil, add_zero, sum_add_sub_eq_target]
    have hsim : ∀ r : R, (P.proto r).evalSum y sumX = (A.algo r).eval σ := by
      intro r
      dsimp only [P]
      rw [OneWayDetBroadcast.evalSum, randModularAlgo_to_oneWayBroadcast_eval]
      exact (A.algo r).toModularAlgo_eval vs
    have hrand := hmse σ hlen
    refine le_trans (Finset.sum_congr rfl fun r _ => ?_).le hrand
    rw [hsim r, hfreq]
    rfl
  exact hly19_theorem18_abelian_l2_approx_sketch (by omega : 1 ≤ p) hm_exp hN_pos hN_log
    P hP_bd f hf_bd ε hP_mse

end RealL2ApproxSketching

/-! ## Section 4: Appendix A Commutative Permutation-Invariance & `INW '94` Contrast (`[HLY19-E6]`) -/

section AppendixAPermutationAndINW94

/-- **Appendix A Commutative Permutation-Invariance (`modular_sketch_permutation_invariant`):**
Every `AbelianLinearSketch G Γ Out` is invariant under arbitrary permutations of stream updates
(both `List.Perm` on `ModularStream G` and `Equiv.Perm (Fin k)` on fixed-length batches). -/
theorem modular_sketch_permutation_invariant {G Γ Out : Type*} [AddCommGroup G] [AddCommGroup Γ]
    (L : AbelianLinearSketch G Γ Out) :
    (∀ {σ₁ σ₂ : ModularStream G}, σ₁.Perm σ₂ →
      freqSum σ₁ = freqSum σ₂ ∧ L.eval (freqSum σ₁) = L.eval (freqSum σ₂)) ∧
    (∀ {k : ℕ} (v : Fin k → G) (π : Equiv.Perm (Fin k)),
      L.eval (∑ i : Fin k, v (π i)) = L.eval (∑ i : Fin k, v i)) := by
  constructor
  · intro σ₁ σ₂ hperm
    have hsum : freqSum σ₁ = freqSum σ₂ := by
      dsimp only [freqSum]
      induction hperm with
      | nil => rfl
      | cons x _ ih => simp [ih]
      | swap x y l => simp [add_left_comm]
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact ⟨hsum, by rw [hsum]⟩
  · intro k v π
    congr 1
    exact Equiv.sum_comp π v

/-- **Appendix A Coordinate-Stream Permutation Equivalence:**
Permuting coordinate updates `(i, δ)` leaves `coordFreqSum` invariant, so every `AbelianLinearSketch`
over `Fin n → ZMod p` produces identical output on canonical sorted streams and permuted streams. -/
theorem appendixA_sorted_order_equivalence {n p : ℕ} {Γ Out : Type*} [AddCommGroup Γ]
    (L : AbelianLinearSketch (Fin n → ZMod p) Γ Out)
    {σ₁ σ₂ : List (CoordUpdate n p)} (hperm : σ₁.Perm σ₂) :
    coordFreqSum σ₁ = coordFreqSum σ₂ ∧
      L.eval (coordFreqSum σ₁) = L.eval (coordFreqSum σ₂) := by
  have hfreq : coordFreqSum σ₁ = coordFreqSum σ₂ := by
    induction hperm with
    | nil => rfl
    | cons u _ ih =>
        funext i
        change (if i = u.1 then u.2 + coordFreqSum _ i else coordFreqSum _ i) =
          (if i = u.1 then u.2 + coordFreqSum _ i else coordFreqSum _ i)
        rw [ih]
    | swap u v l =>
        funext i
        change (if i = v.1 then v.2 + (if i = u.1 then u.2 + coordFreqSum l i else coordFreqSum l i)
          else (if i = u.1 then u.2 + coordFreqSum l i else coordFreqSum l i)) =
          (if i = u.1 then u.2 + (if i = v.1 then v.2 + coordFreqSum l i else coordFreqSum l i)
            else (if i = v.1 then v.2 + coordFreqSum l i else coordFreqSum l i))
        by_cases hi1 : i = u.1
        · subst hi1
          by_cases huv : u.1 = v.1
          · simp [huv, add_left_comm]
          · simp [huv]
        · by_cases hi2 : i = v.1
          · subst hi2
            have huv : v.1 ≠ u.1 := hi1
            rw [ite_eq_right_iff.mpr fun h => absurd h huv, add_comm,
              ite_eq_right_iff.mpr fun h => absurd h huv]
          · simp [hi1, hi2]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact ⟨hfreq, by rw [hfreq]⟩

/-- Concrete 3-state coordinate streaming algorithm over `𝔽₂^2` recording whether coordinate `0`
arrived before coordinate `1` (explicit counterexample showing general streams need not be
permutation-invariant). -/
def coordOrderWitness : CoordStreamAlgo 2 2 Bool where
  numStates := 3
  numStates_pos := by norm_num
  init := 0
  step := fun q u =>
    if q.1 = 0 then
      if u.1 = 0 then 1 else 2
    else q
  decode := fun q => decide (q.1 = 1)

/-- Concrete permutation separating `coordOrderWitness` despite identical `coordFreqSum`:
`σ₁ = [(0, 1), (1, 1)]` and `σ₂ = [(1, 1), (0, 1)]` satisfy `σ₁.Perm σ₂` and
`coordFreqSum σ₁ = coordFreqSum σ₂`, yet `coordOrderWitness.eval σ₁ = true` and
`coordOrderWitness.eval σ₂ = false`. -/
theorem coordOrderWitness_separates_perm :
    let σ₁ : List (CoordUpdate 2 2) := [(0, 1), (1, 1)]
    let σ₂ : List (CoordUpdate 2 2) := [(1, 1), (0, 1)]
    σ₁.Perm σ₂ ∧ coordFreqSum σ₁ = coordFreqSum σ₂ ∧
      coordOrderWitness.eval σ₁ = true ∧ coordOrderWitness.eval σ₂ = false := by
  intro σ₁ σ₂
  refine ⟨List.Perm.swap (1, 1) (0, 1) [], ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> decide
  · decide
  · decide

/-- **HLY '19 Appendix A vs. `INW '94` Structural Synthesis (`[HLY19-E6]`):**
Bridges HLY '19's commutative permutation invariance (`modular_sketch_permutation_invariant` and
`coordOrderWitness_separates_perm`) with `PNP.INW94ROBPAndNetworkFoolingTheorem`:
1. `inw94_fools_bounded_comm_network`: INW PRG fools arbitrary bounded-communication pipelines of
   `2 ^ k` processors with `c`-bit links within `inwErr T.lam (2 ^ c) k`;
2. `inw94_rl_deterministic_space_sim` & `inwEnumerationRegisterBits_le_sq`: INW derandomizes general
   read-once branching programs in `O(log² n)` register bits without requiring permutation
   invariance, whereas HLY '19 linear-sketch collapse applies precisely to permutation-invariant
   modular-sum evaluators. -/
theorem hly19_appendixA_prg_and_inw94_contrast :
    (∀ {Sym : Type} [Fintype Sym] [Nonempty Sym] {Lab : ℕ → Type} [∀ k, Fintype (Lab k)]
      [∀ k, Nonempty (Lab k)] (T : INWTower Sym Lab) {c k : ℕ} (N : ChainNetwork c Sym),
      N.procs.length = 2 ^ k →
      |avg (fun z : PNP.INW94RecursiveGeneratorCore.Seed Sym Lab k =>
            boolReal (N.eval (PNP.INW94RecursiveGeneratorCore.Word.toList
              (PNP.INW94RecursiveGeneratorCore.inwGen T k z)))) -
        avg (fun v : List.Vector Sym (2 ^ k) => boolReal (N.eval v.toList))| ≤
          PNP.INW94ROBPAndNetworkFoolingTheorem.inwErr T.lam (2 ^ c) k) ∧
    (∀ (C b k c : ℕ), b ≤ C * (k + 1) → c ≤ C * (k + 1) →
      PNP.INW94ROBPAndNetworkFoolingTheorem.inwEnumerationRegisterBits b k c ≤
        (76 * C + 346) * (k + 1) ^ 2) ∧
    (∀ {G Γ Out : Type*} [AddCommGroup G] [AddCommGroup Γ]
      (L : AbelianLinearSketch G Γ Out) {σ₁ σ₂ : ModularStream G},
      σ₁.Perm σ₂ → L.eval (freqSum σ₁) = L.eval (freqSum σ₂)) ∧
    (let σ₁ : List (CoordUpdate 2 2) := [(0, 1), (1, 1)]
     let σ₂ : List (CoordUpdate 2 2) := [(1, 1), (0, 1)]
     σ₁.Perm σ₂ ∧ coordFreqSum σ₁ = coordFreqSum σ₂ ∧
       coordOrderWitness.eval σ₁ = true ∧ coordOrderWitness.eval σ₂ = false) :=
  ⟨by intro Sym _ _ Lab _ _ T c k N hN; exact inw94_fools_bounded_comm_network T N hN,
   fun C b k c hb hc => inwEnumerationRegisterBits_le_sq C b k c hb hc,
   by intro G Γ Out _ _ L σ₁ σ₂ hperm; exact ((modular_sketch_permutation_invariant L).1 hperm).2,
   coordOrderWitness_separates_perm⟩

end AppendixAPermutationAndINW94

end PNP.HLY19ThreePlayerAndApproxSketchTheorem
