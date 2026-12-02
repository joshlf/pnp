/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KSSFormulaToDepth4ReductionCore
import PNP.FLMSShiftedPDIMMLowerBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A Super-Polynomial Lower Bound for Regular Arithmetic Formulas

This module proves an unconditional super-polynomial lower bound for the regular arithmetic
formulas of Neeraj Kayal, Chandan Saha and Ramprasad Saptharishi (*A super-polynomial lower
bound for regular arithmetic formulas*, *STOC 2014*, pp. 146–153, `doi:10.1145/2591796.2591847`),
over **every** field. It combines the exact depth-4 cuts of
`PNP.KSSFormulaToDepth4ReductionCore` at **all** blocks of the formula with the
shifted-partial-derivative lower bound for iterated matrix multiplication of
`PNP.FLMSShiftedPDIMMLowerBound`.

1. **A telescoping identity (Section 1).** For product fan-ins `p_i ≥ 1`, weights
   `W_j = ∏_{i < j} p_i`, reals `λ_i`, and normalized partial sums
   `r_j = (∑_{i < j} W_i λ_i) / W_j`, the identity
   `∑_{i < m} λ_i = ∑_{j < m} (p_j - 1) · r_{j+1} + r_m` holds (`sum_eq_telescope`). If every
   `λ_i ≥ 0` and `r_{j+1} ≥ κ` for the blocks `j` in a set `V`, then
   `κ · ∑_{j ∈ V} (p_j - 1) ≤ ∑_{i < m} λ_i` (`kappa_mul_sum_le`). A counting lemma
   (`weight_le_mul_two_pow`) shows `W_m ≤ 24 · 2^Q` for
   `Q = ∑ {p_j - 1 | j < m, W_{j+1} ≥ 24}`.
2. **The shifted-PD upper bound for regular formulas (Section 2).** With `t = profDeg P c` and
   `a = W(0, c)`, every formula conforming to `P` satisfies
   `spdDim F k ℓ (eval Φ) ≤ cutSize P 0 c · C(a, k) · C(N + ℓ + k(t - 1), N)` for `k ≤ a`
   (`spdDim_regular_le`), and the degree-sum variant with no restriction on `k`
   (`spdDim_regular_degSum_le`).
3. **One cut, one inequality (Section 3).** For a regular formula computing `IMM_{n,d}` with
   `n ≥ 2^104`, every block boundary `c` with `W(0, c) ≥ 24` gives
   `W(0, c) · log n / 96 ≤ ∑_{i < c} W(0, i) · log (sumFan i)` (`cut_log_ineq`). This follows
   from the FLMS-type bound `n^m ≤ 12^m · max(1, C(a, m))² · s²` applied to the cut circuit, the
   regularity bound `W(0, c) · t ≤ 2d`, and `m = ⌊(d - 1)/(2t + 1)⌋ ≥ W(0, c) / 24`.
4. **The lower bound (Section 4).** Feeding these inequalities into the telescoping identity gives
   `kss_regular_imm_lb`: every regular formula computing `IMM_{n,d}` over any field, with
   `n ≥ 2^104` and `d ≥ 1`, satisfies `n^Q ≤ s^96` for some `Q` with `d ≤ 24 · 2^Q`. Here `s`
   is the number of leaves. Thus `s ≥ n^{log₂(d / 24) / 96} = n^{Ω(log d)}`. The corollary
   `kss_regular_imm_superpoly` makes this explicit: `n^c ≤ s` as soon as `d ≥ 24 · 2^{96c}`.
   At `d = n` (`kss_regular_imm_square_superpoly`) this is `n^{Ω(log n)}` for the
   `n³`-variate polynomial `IMM_{n,n}`, which has a polynomial-size algebraic branching program.

## Scope

* **Hard polynomial.** KSS prove their `n^{Ω(log n)}` bound for an explicit Nisan–Wigderson-type
  design polynomial in `VNP`, using shifted partial derivatives. This module uses instead
  iterated matrix multiplication `IMM_{n,d}`, a polynomial in `VP`, together with the
  characteristic-free FLMS-type bound of the library. The resulting statement is a separation of
  regular formulas from `VP` (algebraic branching programs). Fournier, Limaye, Malod and
  Srinivasan observe that their `n^{Ω(d/t)}` depth-4 bound for `IMM` strengthens the KSS depth-4
  bound; here that bound is fed through the KSS regular-formula argument. The KSS design
  polynomial and its shifted-partial lower bound are not formalized here.
* **Constants.** The constants `96`, `24` and the threshold `n ≥ 2^104` come from the library's
  explicit FLMS bound and are not optimized.
* **Model.** A regular formula is a formula conforming from the root to a layer profile with
  uniform fan-in per layer (`Conforms P 0 Φ`) whose formal degree is at most twice the degree of
  its output (`IsRegular`). Sum gates carry arbitrary scalars on their incoming edges. Size is
  the number of leaves.
-/

namespace PNP.KSSRegularFormulaSuperpolyLB

open scoped BigOperators
open PNP.ShiftedPartialDerivativesCore
open PNP.KSSRegularArithmeticFormulaCore
open PNP.KSSRegularArithmeticFormulaCore.AFormula
open PNP.KSSFormulaToDepth4ReductionCore
open PNP.IteratedMatrixMultCore
open PNP.FLMSShiftedPDIMMLowerBound

/-! ## Section 1: A telescoping identity for weighted partial sums -/

/-- The weight `W_j = ∏_{i < j} p_i`, as a natural number. -/
def weightN (p : Nat → Nat) (j : Nat) : Nat := ∏ i ∈ Finset.range j, p i

/-- The normalized weighted partial sum `r_j = (∑_{i < j} W_i λ_i) / W_j`. -/
noncomputable def ratio (p : Nat → Nat) (lam : Nat → ℝ) (j : Nat) : ℝ :=
  (∑ i ∈ Finset.range j, (weightN p i : ℝ) * lam i) / (weightN p j : ℝ)

/-- `W_{j+1} = W_j · p_j`. -/
theorem weightN_succ (p : Nat → Nat) (j : Nat) : weightN p (j + 1) = weightN p j * p j := by
  simp [weightN, Finset.prod_range_succ]

/-- The weights are positive when the fan-ins are. -/
theorem weightN_pos (p : Nat → Nat) {m : Nat} (hp : ∀ i, i < m → 1 ≤ p i) :
    0 < weightN p m :=
  Finset.prod_pos fun i hi => hp i (Finset.mem_range.mp hi)

/-- **Telescoping identity:** `∑_{i < m} λ_i = ∑_{j < m} (p_j - 1) · r_{j+1} + r_m` whenever
`p_i ≥ 1` for `i < m`. -/
theorem sum_eq_telescope (p : Nat → Nat) (lam : Nat → ℝ) :
    ∀ m : Nat, (∀ i, i < m → 1 ≤ p i) →
      ∑ i ∈ Finset.range m, lam i =
        ∑ j ∈ Finset.range m, ((p j : ℝ) - 1) * ratio p lam (j + 1) + ratio p lam m
  | 0, _ => by simp [ratio]
  | m + 1, hp => by
      have ih := sum_eq_telescope p lam m fun i hi => hp i (by omega)
      have hW : (weightN p m : ℝ) ≠ 0 := by
        exact_mod_cast (weightN_pos p fun i hi => hp i (by omega)).ne'
      have hpm : (p m : ℝ) ≠ 0 := by
        have := hp m (by omega)
        exact_mod_cast (show p m ≠ 0 by omega)
      have key : (p m : ℝ) * ratio p lam (m + 1) = ratio p lam m + lam m := by
        unfold ratio
        rw [Finset.sum_range_succ, weightN_succ]
        push_cast
        field_simp
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      linarith

/-- The normalized partial sums are nonnegative when the `λ_i` are. -/
theorem ratio_nonneg (p : Nat → Nat) (lam : Nat → ℝ) (hlam : ∀ i, 0 ≤ lam i) (j : Nat) :
    0 ≤ ratio p lam j := by
  unfold ratio
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hlam i))
    (Nat.cast_nonneg _)

/-- **Weighted averaging:** if `λ_i ≥ 0`, `p_i ≥ 1`, and `r_{j+1} ≥ κ ≥ 0` for every `j < m` in
`V`, then `κ · ∑_{j < m, j ∈ V} (p_j - 1) ≤ ∑_{i < m} λ_i`. -/
theorem kappa_mul_sum_le (p : Nat → Nat) (lam : Nat → ℝ) (m : Nat) (hp : ∀ i, i < m → 1 ≤ p i)
    (hlam : ∀ i, 0 ≤ lam i) (V : Nat → Prop) [DecidablePred V] (κ : ℝ)
    (hV : ∀ j, j < m → V j → κ ≤ ratio p lam (j + 1)) :
    κ * ∑ j ∈ (Finset.range m).filter V, ((p j : ℝ) - 1) ≤ ∑ i ∈ Finset.range m, lam i := by
  rw [sum_eq_telescope p lam m hp, Finset.mul_sum]
  have hnn : ∀ j ∈ Finset.range m, 0 ≤ ((p j : ℝ) - 1) * ratio p lam (j + 1) := by
    intro j hj
    have h1 : (1 : ℝ) ≤ p j := by exact_mod_cast hp j (Finset.mem_range.mp hj)
    exact mul_nonneg (by linarith) (ratio_nonneg p lam hlam _)
  have hsub : ∑ j ∈ (Finset.range m).filter V, ((p j : ℝ) - 1) * ratio p lam (j + 1) ≤
      ∑ j ∈ Finset.range m, ((p j : ℝ) - 1) * ratio p lam (j + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ => hnn j hj
  have hterm : ∑ j ∈ (Finset.range m).filter V, κ * ((p j : ℝ) - 1) ≤
      ∑ j ∈ (Finset.range m).filter V, ((p j : ℝ) - 1) * ratio p lam (j + 1) := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have h1 : (1 : ℝ) ≤ p j := by exact_mod_cast hp j hj.1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hV j hj.1 hj.2) (by linarith)
  have hr := ratio_nonneg p lam hlam m
  linarith

/-- `p ≤ 2^(p - 1)` for every `p ≥ 1`. -/
theorem le_two_pow_pred {p : Nat} (hp : 1 ≤ p) : p ≤ 2 ^ (p - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simpa using Nat.lt_two_pow_self (n := q)

/-- **Counting the large blocks:** `W_m ≤ 24 · 2^Q` with
`Q = ∑ {p_j - 1 | j < m, W_{j+1} ≥ 24}`, whenever `p_i ≥ 1` for `i < m`. -/
theorem weight_le_mul_two_pow (p : Nat → Nat) :
    ∀ m : Nat, (∀ i, i < m → 1 ≤ p i) →
      weightN p m ≤
        24 * 2 ^ ∑ j ∈ (Finset.range m).filter (fun j => 24 ≤ weightN p (j + 1)), (p j - 1)
  | 0, _ => by
      rw [show weightN p 0 = 1 by simp [weightN]]
      have := Nat.one_le_two_pow (n := ∑ j ∈ (Finset.range 0).filter
        (fun j => 24 ≤ weightN p (j + 1)), (p j - 1))
      omega
  | m + 1, hp => by
      have ih := weight_le_mul_two_pow p m fun i hi => hp i (by omega)
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hV
      · rw [Finset.sum_insert (by simp), pow_add, weightN_succ]
        have h2 := le_two_pow_pred (hp m (by omega))
        calc weightN p m * p m ≤ (24 * 2 ^ ∑ j ∈ (Finset.range m).filter
              (fun j => 24 ≤ weightN p (j + 1)), (p j - 1)) * 2 ^ (p m - 1) :=
              Nat.mul_le_mul ih h2
          _ = _ := by ring
      · have : weightN p (m + 1) < 24 := by omega
        have h1 : 1 ≤ 2 ^ ∑ j ∈ (Finset.range m).filter (fun j => 24 ≤ weightN p (j + 1)),
            (p j - 1) := Nat.one_le_two_pow
        omega

/-! ## Section 2: The shifted-PD upper bound for regular formulas -/

/-- `cutFanin P 0 c` is the weight `W_c` of the product fan-ins. -/
theorem cutFanin_zero_eq_weightN (P : RegProfile) (c : Nat) :
    cutFanin P 0 c = weightN P.prodFan c := by
  unfold cutFanin weightN
  rw [Nat.Ico_zero_eq_range]

/-- **Shifted-PD upper bound for regular formulas.** For a formula conforming to `P` from the
root and any block boundary `c ≤ depth`, with `a = W(0, c)` and `t = profDeg P c`,
`spdDim F k ℓ (eval Φ) ≤ cutSize P 0 c · (C(a, k) · C(N + ℓ + k(t - 1), N))` for `k ≤ a`. -/
theorem spdDim_regular_le {F : Type} [Field F] {N : Nat} {P : RegProfile} {Φ : AFormula F N}
    (h : Conforms P 0 Φ) {c : Nat} (hc : c ≤ P.depth) {k : Nat} (hk : k ≤ cutFanin P 0 c)
    (ℓ : Nat) :
    spdDim F k ℓ Φ.eval ≤ cutSize P 0 c *
      (Nat.choose (cutFanin P 0 c) k * Nat.choose (N + ℓ + k * (P.profDeg c - 1)) N) := by
  obtain ⟨C, hCe, hCs, hCb⟩ := exists_cut_depth4 h c (Nat.zero_le c) hc
  rw [← hCe]
  exact (spdDim_depth4_le C hCb hk ℓ).trans (Nat.mul_le_mul_right _ hCs)

/-- **Degree-sum shifted-PD upper bound for regular formulas**, valid for every `k`:
`spdDim F k ℓ (eval Φ) ≤ cutSize P 0 c · max(1, C(2D/(t+1) + 1, k)) · C(N + ℓ + k(t - 1), N)`
with `D = profDeg P 0` and `t = profDeg P c`. -/
theorem spdDim_regular_degSum_le {F : Type} [Field F] {N : Nat} {P : RegProfile}
    {Φ : AFormula F N} (h : Conforms P 0 Φ) {c : Nat} (hc : c ≤ P.depth) (k ℓ : Nat) :
    spdDim F k ℓ Φ.eval ≤ cutSize P 0 c *
      (max 1 (Nat.choose (2 * P.profDeg 0 / (P.profDeg c + 1) + 1) k) *
        Nat.choose (N + ℓ + k * (P.profDeg c - 1)) N) := by
  obtain ⟨C, hCe, hCs, _, hCd⟩ := exists_cut_depth4_degSum h (Nat.zero_le c) hc
  rw [← hCe]
  exact (spdDim_degSum_depth4_le C hCd k ℓ).trans (Nat.mul_le_mul_right _ hCs)

/-! ## Section 3: One inequality per cut -/

/-- Arithmetic core of the per-cut bound: if `t ≥ 1`, `a ≥ 24`, and `a · t ≤ 2d`, then
`2t + 2 ≤ d` and `a ≤ 24 · ⌊(d - 1)/(2t + 1)⌋`. -/
theorem cut_arith {a t d : Nat} (ht : 1 ≤ t) (ha : 24 ≤ a) (hat : a * t ≤ 2 * d) :
    2 * t + 2 ≤ d ∧ a ≤ 24 * ((d - 1) / (2 * t + 1)) := by
  have h24 : 24 * t ≤ 2 * d := le_trans (Nat.mul_le_mul_right t ha) hat
  have hd12 : 12 * t ≤ d := by omega
  refine ⟨by omega, ?_⟩
  have hdiv := Nat.div_add_mod (d - 1) (2 * t + 1)
  have hmod := Nat.mod_lt (d - 1) (show 0 < 2 * t + 1 by omega)
  generalize (d - 1) / (2 * t + 1) = q at hdiv ⊢
  generalize (d - 1) % (2 * t + 1) = r at hdiv hmod
  -- `d ≤ (2t + 1) q + 2t + 1`; if `24 q < a` then `(24 q + 1)(2t + 1) ≤ a (2t + 1) ≤ 3 a t ≤ 6 d`,
  -- which is incompatible with `12 t ≤ d` and `t ≥ 1`.
  have hq : d ≤ 2 * t * q + q + 2 * t + 1 := by
    have : (2 * t + 1) * q = 2 * t * q + q := by ring
    omega
  by_contra hlt'
  have hlt : 24 * q < a := by omega
  have hB : (24 * q + 1) * (2 * t + 1) ≤ a * (2 * t + 1) := Nat.mul_le_mul_right _ hlt
  have hat' : a ≤ a * t := Nat.le_mul_of_pos_right _ ht
  nlinarith

/-- `log (2^104) ≥ 2 log 12 + 48 log 4`: the threshold used in `cut_log_ineq`. -/
theorem log_threshold : 2 * Real.log 12 + 48 * Real.log 4 ≤ Real.log ((2 : ℝ) ^ 104) := by
  have h1 : 2 * Real.log 12 = Real.log ((12 : ℝ) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have h2 : 48 * Real.log 4 = Real.log ((4 : ℝ) ^ 48) := by
    rw [Real.log_pow]; norm_num
  rw [h1, h2, ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by norm_num)

/-- **Per-cut inequality (`cut_log_ineq`).** Let `Φ` be a regular formula over a field computing
`IMM_{n,d}` with `n ≥ 2^104` and `d ≥ 1`. For every block boundary `c ≤ depth` with
`W(0, c) ≥ 24`, the normalized weighted sum of the logarithms of the sum fan-ins is at least
`log n / 96`: `log n / 96 ≤ r_c`. -/
theorem cut_log_ineq {F : Type} [Field F] {n d : Nat} [NeZero n] (hn : 2 ^ 104 ≤ n)
    {P : RegProfile} {Φ : AFormula F (d * (n * n))} (hreg : IsRegular P Φ)
    (heval : Φ.eval = immPoly F n d) (hd : 1 ≤ d) {c : Nat} (hc : c ≤ P.depth)
    (hW : 24 ≤ cutFanin P 0 c) :
    Real.log n / 96 ≤ ratio P.prodFan (fun i => Real.log (P.sumFan i)) c := by
  have hdegE : Φ.eval.totalDegree = d := by rw [heval]; exact immPoly_totalDegree F n d
  have hdeg : 0 < Φ.eval.totalDegree := by omega
  have hp := hreg.1.prodFan_pos_of_totalDegree_pos hdeg
  have hs := hreg.1.sumFan_pos_of_totalDegree_pos hdeg
  set a := cutFanin P 0 c with ha_def
  set t := P.profDeg c with ht_def
  have hat : a * t = P.profDeg 0 := cutFanin_mul_profDeg P (Nat.zero_le c) hc
  have ht1 : 1 ≤ t := by
    rw [ht_def]
    unfold RegProfile.profDeg
    show 0 < _
    exact Finset.prod_pos fun i hi => by
      rw [Finset.mem_Ico] at hi
      exact hp i (Nat.zero_le _) hi.2
  have hat2 : a * t ≤ 2 * d := by rw [hat, ← hdegE]; exact hreg.2
  obtain ⟨hd2, hm⟩ := cut_arith ht1 hW hat2
  obtain ⟨C, hCe, hCs, hCb⟩ := exists_cut_depth4 hreg.1 c (Nat.zero_le c) hc
  set m := (d - 1) / (2 * t + 1) with hm_def
  have hflms := flms_imm_fanin_depth4_lb F (by omega : 4 ≤ n) ht1 hd2 C hCb (hCe.trans heval)
  -- Natural-number form: `n^m ≤ 12^m · 4^a · cutSize²`.
  have hmax : (max 1 (Nat.choose a m)) ^ 2 ≤ 4 ^ a := by
    calc (max 1 (Nat.choose a m)) ^ 2 ≤ (2 ^ a) ^ 2 :=
          Nat.pow_le_pow_left (max_one_choose_le_two_pow a m) 2
      _ = 4 ^ a := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hnat : n ^ m ≤ 12 ^ m * 4 ^ a * cutSize P 0 c ^ 2 :=
    hflms.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hmax) (Nat.pow_le_pow_left hCs 2))
  -- The sum fan-ins are positive, so `cutSize` is positive.
  have hcs_pos : 0 < cutSize P 0 c := by
    unfold cutSize
    exact Finset.prod_pos fun i hi => by
      rw [Finset.mem_Ico] at hi
      exact pow_pos (hs i (Nat.zero_le _) (by omega)) _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- Logarithmic form.
  have hlog : (m : ℝ) * Real.log n ≤
      (m : ℝ) * Real.log 12 + (a : ℝ) * Real.log 4 + 2 * Real.log (cutSize P 0 c) := by
    have hcast : ((n : ℝ)) ^ m ≤ (12 : ℝ) ^ m * (4 : ℝ) ^ a * ((cutSize P 0 c : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hnat
    have := Real.log_le_log (by positivity) hcast
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at this
    push_cast at this
    linarith
  -- `log cutSize = ∑_{i < c} W_i log sumFan i`.
  have hlogcs : Real.log (cutSize P 0 c) =
      ∑ i ∈ Finset.range c, (weightN P.prodFan i : ℝ) * Real.log (P.sumFan i) := by
    unfold cutSize
    rw [Nat.Ico_zero_eq_range, Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_pow, Real.log_pow, cutFanin_zero_eq_weightN]
    · intro i hi
      rw [Finset.mem_range] at hi
      have := hs i (Nat.zero_le _) (by omega)
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))
  -- Threshold on `log n`.
  have hLn : 2 * Real.log 12 + 48 * Real.log 4 ≤ Real.log n := by
    refine log_threshold.trans (Real.log_le_log (by positivity) ?_)
    exact_mod_cast hn
  have hlog12 : 0 ≤ Real.log n - Real.log 12 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
    linarith
  have hma : (a : ℝ) ≤ 24 * m := by exact_mod_cast hm
  have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  -- Combine: `a log n / 96 ≤ log cutSize`.
  have hkey : (a : ℝ) * Real.log n / 96 ≤ Real.log (cutSize P 0 c) := by
    have h1 : (a : ℝ) / 24 * (Real.log n - Real.log 12) ≤ (m : ℝ) * (Real.log n - Real.log 12) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog12
    nlinarith
  unfold ratio
  rw [← hlogcs, ← cutFanin_zero_eq_weightN, ← ha_def, le_div_iff₀ hapos]
  linarith

/-! ## Section 4: The super-polynomial lower bound -/

/-- **Super-polynomial lower bound for regular formulas (`kss_regular_imm_lb`).** Over every
field, for `n ≥ 2^104` and `d ≥ 1`, every regular formula `Φ` computing `IMM_{n,d}` satisfies
`n^Q ≤ (leafCount Φ)^96` for some `Q` with `d ≤ 24 · 2^Q`; that is,
`leafCount Φ ≥ n^{log₂(d / 24) / 96}`. -/
theorem kss_regular_imm_lb {F : Type} [Field F] {n d : Nat} [NeZero n] (hn : 2 ^ 104 ≤ n)
    (hd : 1 ≤ d) {P : RegProfile} {Φ : AFormula F (d * (n * n))} (hreg : IsRegular P Φ)
    (heval : Φ.eval = immPoly F n d) :
    ∃ Q : Nat, d ≤ 24 * 2 ^ Q ∧ n ^ Q ≤ Φ.leafCount ^ 96 := by
  have hdegE : Φ.eval.totalDegree = d := by rw [heval]; exact immPoly_totalDegree F n d
  have hdeg : 0 < Φ.eval.totalDegree := by omega
  have hp := hreg.1.prodFan_pos_of_totalDegree_pos hdeg
  have hs := hreg.1.sumFan_pos_of_totalDegree_pos hdeg
  have hp' : ∀ i, i < P.depth → 1 ≤ P.prodFan i := fun i hi => hp i (Nat.zero_le _) hi
  set V : Nat → Prop := fun j => 24 ≤ weightN P.prodFan (j + 1) with hV_def
  set Q := ∑ j ∈ (Finset.range P.depth).filter V, (P.prodFan j - 1) with hQ_def
  refine ⟨Q, ?_, ?_⟩
  · -- `d ≤ profDeg P 0 = W_depth ≤ 24 · 2^Q`.
    have h1 : d ≤ P.profDeg 0 := by
      rw [← hdegE]; exact hreg.1.totalDegree_eval_le_profDeg
    have h2 : P.profDeg 0 = weightN P.prodFan P.depth := by
      unfold RegProfile.profDeg weightN
      rw [Nat.Ico_zero_eq_range]
    exact h1.trans (h2 ▸ weight_le_mul_two_pow P.prodFan P.depth hp')
  · set lam : Nat → ℝ := fun i => Real.log (P.sumFan i) with hlam_def
    have hlam : ∀ i, 0 ≤ lam i := fun i => Real.log_natCast_nonneg _
    have hmain := kappa_mul_sum_le P.prodFan lam P.depth hp' hlam V (Real.log n / 96)
      fun j hj hVj => by
        refine cut_log_ineq hn hreg heval hd (c := j + 1) (by omega) ?_
        rw [cutFanin_zero_eq_weightN]; exact hVj
    -- Cast the natural-number sum `Q`.
    have hQcast : ((Q : Nat) : ℝ) = ∑ j ∈ (Finset.range P.depth).filter V,
        ((P.prodFan j : ℝ) - 1) := by
      rw [hQ_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Nat.cast_sub (hp' j hj.1)]
      simp
    -- `∑ λ_i = log ∏ sumFan i ≤ log leafCount`.
    have hprod : ∏ i ∈ Finset.Ico 0 P.depth, P.sumFan i ≤ Φ.leafCount :=
      hreg.1.prod_sumFan_le_leafCount hdeg
    have hprodpos : 0 < ∏ i ∈ Finset.Ico 0 P.depth, P.sumFan i :=
      Finset.prod_pos fun i hi => hs i (Nat.zero_le _) (Finset.mem_Ico.mp hi).2
    have hsum : ∑ i ∈ Finset.range P.depth, lam i ≤ Real.log Φ.leafCount := by
      have heq : ∑ i ∈ Finset.range P.depth, lam i =
          Real.log ((∏ i ∈ Finset.Ico 0 P.depth, P.sumFan i : Nat) : ℝ) := by
        rw [Nat.Ico_zero_eq_range, Nat.cast_prod, Real.log_prod]
        intro i hi
        have := hs i (Nat.zero_le _) (Finset.mem_range.mp hi)
        exact Nat.cast_ne_zero.mpr (by omega)
      rw [heq]
      exact Real.log_le_log (by exact_mod_cast hprodpos) (by exact_mod_cast hprod)
    have hspos : 0 < Φ.leafCount := lt_of_lt_of_le hprodpos hprod
    have hfin : (Q : ℝ) * Real.log n ≤ 96 * Real.log Φ.leafCount := by
      rw [hQcast]
      nlinarith
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hreal : ((n : ℝ)) ^ Q ≤ ((Φ.leafCount : ℕ) : ℝ) ^ 96 := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      linarith
    exact_mod_cast hreal

/-- **Explicit super-polynomiality (`kss_regular_imm_superpoly`).** For every exponent `c`, every
regular formula computing `IMM_{n,d}` over a field has at least `n^c` leaves once `n ≥ 2^104` and
`d ≥ 24 · 2^{96 c}`. -/
theorem kss_regular_imm_superpoly {F : Type} [Field F] {n d : Nat} [NeZero n] (c : Nat)
    (hn : 2 ^ 104 ≤ n) (hd : 24 * 2 ^ (96 * c) ≤ d) {P : RegProfile}
    {Φ : AFormula F (d * (n * n))} (hreg : IsRegular P Φ) (heval : Φ.eval = immPoly F n d) :
    n ^ c ≤ Φ.leafCount := by
  have hd1 : 1 ≤ d := by
    have : 0 < 24 * 2 ^ (96 * c) := by positivity
    omega
  obtain ⟨Q, hdQ, hnQ⟩ := kss_regular_imm_lb hn hd1 hreg heval
  have h2 : 2 ^ (96 * c) ≤ 2 ^ Q := by omega
  have hcQ : 96 * c ≤ Q := (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  have hn1 : 1 ≤ n := by omega
  have h3 : (n ^ c) ^ 96 ≤ Φ.leafCount ^ 96 := by
    calc (n ^ c) ^ 96 = n ^ (96 * c) := by rw [← pow_mul, mul_comm]
      _ ≤ n ^ Q := Nat.pow_le_pow_right hn1 hcQ
      _ ≤ _ := hnQ
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h3

/-- **`n^{Ω(log n)}` for `IMM_{n,n}` (`kss_regular_imm_square_superpoly`).** For every exponent
`c`, every regular formula over a field computing the `n³`-variate polynomial `IMM_{n,n}` has
at least `n^c` leaves once `n ≥ 2^104` and `n ≥ 24 · 2^{96 c}`. -/
theorem kss_regular_imm_square_superpoly {F : Type} [Field F] {n : Nat} [NeZero n] (c : Nat)
    (hn : 2 ^ 104 ≤ n) (hnc : 24 * 2 ^ (96 * c) ≤ n) {P : RegProfile}
    {Φ : AFormula F (n * (n * n))} (hreg : IsRegular P Φ) (heval : Φ.eval = immPoly F n n) :
    n ^ c ≤ Φ.leafCount :=
  kss_regular_imm_superpoly c hn hnc hreg heval

end PNP.KSSRegularFormulaSuperpolyLB
