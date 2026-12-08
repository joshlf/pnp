/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import PNP.ShewchukExpansionArithmeticCore
import PNP.PriestAndSumKVectorTransformCore
import PNP.KF82DyadicRealAndPolyFnCore
import PNP.PD06DynamicPartialSumsLBCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Rump–Ogita–Oishi `ExtractVector` & `AccSum` Faithful Summation Atlas

This module formalizes Rump, Ogita, and Oishi's error-free vector extraction (`ExtractScalar` /
`ExtractVector`, `doi:10.1137/050645671`) and faithfully rounded summation (`AccSum`,
`doi:10.1137/050645671`, `doi:10.1137/07068816x`), and synthesizes the complete three-module
error-free summation and floating-point expansion hierarchy with live `PNP` dyadic computation,
dynamic partial-sums lower bounds, and complexity-theoretic barriers:

1. **Faithful Rounding (`Section 1`):**
   - Defines `IsFaithful p x r` (Rump–Ogita–Oishi '08, Definition 2.1): `r` is a `p`-bit float,
     equals `x` whenever `x` is already a `p`-bit float, and admits no `p`-bit float strictly
     between `x` and `r`.
   - Proves `isFaithful_of_isNearest`, `isFaithful_fl`, `abs_sub_lt_ulp_of_isFaithful`, and the
     key perturbation theorem `isFaithful_fl_add_of_abs_lt_quarter_ulp`: for any nonzero `s` and
     perturbation `|δ| < 2 ^ (ulpExp p s - 2)` (implied by `|δ| < (1 / 4) * unitRoundoff p * |s|`),
     `fl p (s + δ)` is a faithful rounding of `s`.
2. **Error-Free Extraction & `AccSum` with Explicit `2n ≤ u^{-1/2}` vs. `4nu ≤ 1` Guards
   (`Section 2`):**
   - `extractScalar` and `extractVector` (`ROO '08`, Algorithm 3.3): exact decomposition
     `τ + xs'.sum = xs.sum` where `τ = recSum p qs` is computed without rounding error in
     floating-point arithmetic, every residual satisfies `|x'| ≤ u * σ`, and
     `absSum xs' ≤ n * u * σ`.
   - Two-phase `accSum` (`phase1` signal-extraction loop + `phase2` compensated refinement loop):
     - **General `4nu ≤ 1` faithful rounding (`accSum_faithful_of_four_n_u_le_one`):**
       whenever `p ≥ 11` and `4 * n * u ≤ 1`, per-pass exponent drop `Δ = p - ⌈log₂ n⌉ - 1 ≥ 1`
       yields geometric contraction `φ ≤ 1 / 2` and faithful rounding `IsFaithful p xs.sum res`.
     - **Constant-pass `O(1)` regime under `2n ≤ u^{-1/2}`
       (`accSum_const_pass_of_two_n_le_inv_sqrt_u`):**
       when `4 * n ^ 2 * u ≤ 1` (equivalently `2n ≤ u^{-1/2}`), `Δ ≥ p / 2 - 1` so `4` refinement
       passes (and `2` Phase-1 passes for `condNum ≤ 4`) suffice for **every** precision `p ≥ 11`,
       independent of `p` and `n`.
     - **Necessity of the `2n ≤ u^{-1/2}` guard (`f1_guard_necessity_separation`):**
       at `n = 2 ^ (p - 2)`, the general hypothesis `4 * n * u = 1 ≤ 1` holds while
       `4 * n ^ 2 * u = 2 ^ (p - 2) > 1` fails `2n ≤ u^{-1/2}`, forcing `Δ = 1` (`φ = 1 / 2`) so
       `k` passes shrink `σ` by only `2 ^ (-k)`, requiring `k ≥ p = Ω(log₂(1/u))` passes rather
       than `O(1)`.
   - Concrete verified rational witness (`accSum_concrete_witness`).
3. **Live `KF82` Dyadic-Real & `PD06` Dynamic Partial-Sums Bridges (`Section 3`):**
   - Exact embedding of every `p`-bit rational float into `PNP.KF82DyadicRealAndPolyFnCore.Dyadic`
     (`exists_kf82_dyadic_of_isFloat`), word-level `CorePolyTimeFn` exact addition (`addDyadicW_spec`,
     `core_addDyadicW_of`), and `DyadicReal.ApproxEqRat` certificate from `AccSum` / Shewchuk
     expansions (`doi:10.1016/s0304-3975(82)80003-0`).
   - Static high-precision summation vs. dynamic exact prefix-sums cell-probe lower-bound bridge
     against `PNP.PD06DynamicPartialSumsLBCore` (`psPrefixSum_psArrayAt`,
     `psTrueAns_bitRevOps_odd`, `pd06_interleaved_partial_sums_injective`).
4. **Unconditional Peano-Free 4-Barrier Atlas & Isolated Peano Capstone (`Sections 4–5`):**
   - `accsum_shewchuk_and_peano_free_barriers_atlas` unites Modules 1–3 (Shewchuk '97
     `doi:10.1007/PL00009321`, Neumaier '74 `doi:10.1002/zamm.19740540106`, Priest '91
     `doi:10.1109/arith.1991.145549`, Higham '93 `doi:10.1137/0914050`, ORO '05
     `doi:10.1137/030601818`, ROO '08/'09 `doi:10.1137/050645671`, `doi:10.1137/07068816x`),
     the `KF82` and `PD06` bridges, and all four Peano-free P vs. NP barriers (`Relativization`,
     `NaturalProofs`, `Algebrization`, and `V⁰`/`VTC⁰`/`VNC¹`).
   - `accsum_shewchuk_and_four_barriers_peano_capstone` strictly isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to a single capstone theorem.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.AccSumFaithfulSummationAtlas

open PNP.ShewchukExpansionArithmeticCore
open PNP.PriestAndSumKVectorTransformCore

section FaithfulRounding

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-! ## Section 1: Faithful Floating-Point Rounding (`IsFaithful`) -/

/-- **Faithful Rounding (Rump–Ogita–Oishi 2008, Definition 2.1):**
`r` is a faithfully rounded `p`-bit binary floating-point approximation to `x` iff `r` is a
`p`-bit float, `r = x` whenever `x` is already a `p`-bit float, and no `p`-bit float lies
strictly between `x` and `r`. -/
def IsFaithful (p : ℕ) (x r : K) : Prop :=
  IsFloat p r ∧ (IsFloat p x → r = x) ∧
    ∀ f : K, IsFloat p f → ¬ (min x r < f ∧ f < max x r)

/-- Every `p`-bit float is a faithful rounding of itself. -/
theorem isFaithful_self {p : ℕ} {x : K} (hx : IsFloat p x) : IsFaithful p x x :=
  ⟨hx, fun _ => rfl, fun _ _ h => by linarith [h.1, h.2, min_self x, max_self x]⟩

/-- Faithful rounding is invariant under negation. -/
theorem isFaithful_neg {p : ℕ} {x r : K} (h : IsFaithful p x r) :
    IsFaithful p (-x) (-r) := by
  refine ⟨isFloat_neg h.1, fun hx => ?_, fun f hf hbet => ?_⟩
  · have hx' : IsFloat p x := by simpa using isFloat_neg hx
    rw [h.2.1 hx']
  · have hneg := isFloat_neg hf
    have h1 : min x r < -f := by
      rcases le_total x r with hxr | hrx
      · rw [min_eq_left hxr]; rw [max_eq_left (neg_le_neg hxr)] at hbet; linarith
      · rw [min_eq_right hrx]; rw [max_eq_right (neg_le_neg hrx)] at hbet; linarith
    have h2 : -f < max x r := by
      rcases le_total x r with hxr | hrx
      · rw [max_eq_right hxr]; rw [min_eq_right (neg_le_neg hxr)] at hbet; linarith
      · rw [max_eq_left hrx]; rw [min_eq_left (neg_le_neg hrx)] at hbet; linarith
    exact h.2.2 (-f) hneg ⟨h1, h2⟩

/-- Every tie-agnostic nearest `p`-bit float is a faithful rounding. -/
theorem isFaithful_of_isNearest {p : ℕ} {x r : K} (hr : IsNearestFloat p x r) :
    IsFaithful p x r := by
  refine ⟨hr.1, fun hx => ?_, fun f hf hbet => ?_⟩
  · have hle := hr.2 x hx
    rw [sub_self, abs_zero] at hle
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · have hle := hr.2 f hf
    rcases le_total x r with hxr | hrx
    · rw [min_eq_left hxr, max_eq_right hxr] at hbet
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hle
      linarith
    · rw [min_eq_right hrx, max_eq_left hrx] at hbet
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hle
      linarith

/-- `fl p x` is always a faithful rounding of `x` for `p ≥ 1`. -/
theorem isFaithful_fl {p : ℕ} (hp : 1 ≤ p) (x : K) : IsFaithful p x (fl p x) :=
  isFaithful_of_isNearest (isNearestFloat_fl hp x)

/-- Zero is faithfully rounded only to zero. -/
theorem isFaithful_zero_iff {p : ℕ} {r : K} : IsFaithful p (0 : K) r ↔ r = 0 := by
  constructor
  · intro h; exact h.2.1 (isFloat_zero p)
  · rintro rfl; exact isFaithful_self (isFloat_zero p)

/-- Monotonicity of `fl p` with respect to any `p`-bit float bound: if `IsFloat p b` and
`b ≤ x`, then `b ≤ fl p x`. -/
theorem le_fl_of_isFloat {p : ℕ} (hp : 1 ≤ p) {b x : K} (hb : IsFloat p b) (hbx : b ≤ x) :
    b ≤ fl p x := by
  by_contra hlt
  push Not at hlt
  have hnear := (isNearestFloat_fl hp x).2 b hb
  rw [abs_of_nonpos (a := fl p x - x) (by linarith),
    abs_of_nonpos (a := b - x) (by linarith)] at hnear
  linarith

/-- Monotonicity of `fl p` on magnitudes against a nonnegative `p`-bit float threshold:
if `IsFloat p b` and `b ≤ |x|`, then `b ≤ |fl p x|`. -/
theorem le_abs_fl_of_isFloat {p : ℕ} (hp : 1 ≤ p) {b x : K} (hb : IsFloat p b) (hbx : b ≤ |x|) :
    b ≤ |fl p x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hbx
    have h1 : b ≤ fl p x := le_fl_of_isFloat hp hb hbx
    exact le_trans h1 (le_abs_self _)
  · rw [abs_of_neg hx] at hbx
    have h1 : b ≤ fl p (-x) := le_fl_of_isFloat hp hb hbx
    rw [fl_neg] at h1
    calc b ≤ -fl p x := h1
      _ ≤ |-fl p x| := le_abs_self _
      _ = |fl p x| := abs_neg _

/-- Relative rounding error bound `|fl p x - x| ≤ unitRoundoff p * |x|` for every `x` and `p ≥ 1`. -/
theorem abs_fl_sub_le_unitRoundoff {p : ℕ} (_hp : 1 ≤ p) (x : K) :
    |fl p x - x| ≤ unitRoundoff p * |x| :=
  abs_fl_sub_le p x

/-- Relative magnitude bound `|fl p x| ≤ (1 + unitRoundoff p) * |x|`. -/
theorem abs_fl_le_one_add_u {p : ℕ} (hp : 1 ≤ p) (x : K) :
    |fl p x| ≤ (1 + unitRoundoff p) * |x| := by
  have h1 := abs_fl_sub_le_unitRoundoff hp x
  have htri : |fl p x| - |x| ≤ |fl p x - x| := abs_sub_abs_le_abs_sub (fl p x) x
  linarith

/-- Any `p`-bit float `f` with `|f| ≥ 2 ^ k` is an integer multiple of `2 ^ (k - (p - 1))`. -/
private theorem isFloat_grid_of_ge_zpow {p : ℕ} (_hp : 1 ≤ p) {f : K} (hf : IsFloat p f)
    {k : ℤ} (hge : (2 : K) ^ k ≤ |f|) :
    ∃ m : ℤ, f = (m : K) * (2 : K) ^ (k - ((p : ℤ) - 1)) := by
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hge; linarith [two_zpow_pos (K := K) k]
  obtain ⟨m, e, hm, rfl⟩ := hf
  have hm_lt : ((|m| : ℤ) : K) < (2 : K) ^ (p : ℤ) := by
    rw [zpow_natCast]; exact_mod_cast hm
  have he_ge : k - ((p : ℤ) - 1) ≤ e := by
    by_contra hlt
    push Not at hlt
    have he_le : e ≤ k - (p : ℤ) := by omega
    have hmul : |(m : K) * (2 : K) ^ e| < (2 : K) ^ k := by
      rw [abs_mul, abs_of_pos (two_zpow_pos (K := K) e), ← Int.cast_abs]
      calc ((|m| : ℤ) : K) * (2 : K) ^ e
          < (2 : K) ^ (p : ℤ) * (2 : K) ^ e :=
            mul_lt_mul_of_pos_right hm_lt (two_zpow_pos e)
        _ = (2 : K) ^ ((p : ℤ) + e) := (zpow_add₀ two_ne_zero _ _).symm
        _ ≤ (2 : K) ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  refine ⟨m * (2 : ℤ) ^ (e - (k - ((p : ℤ) - 1))).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
  congr 2; omega

/-- Every `p`-bit float `f` satisfies either `|f| < 2 ^ k` or `f` is a grid multiple of
`2 ^ (k - (p - 1))`; consequently, any `p`-bit float strictly below `m_lo = c * 2 ^ e`
with `2 ^ k ≤ m_lo` (`e = k - (p - 1)`) lies at distance at least `2 ^ (e - 1)` below `m_lo`. -/
private theorem isFloat_le_sub_half_ulp_of_lt {p : ℕ} (hp : 1 ≤ p) {k : ℤ} {c : ℤ}
    (hc : (2 : ℤ) ^ (p - 1) ≤ c) {f : K} (hf : IsFloat p f)
    (hlt : f < (c : K) * (2 : K) ^ (k - ((p : ℤ) - 1))) :
    f ≤ (c : K) * (2 : K) ^ (k - ((p : ℤ) - 1)) - (2 : K) ^ (k - (p : ℤ)) := by
  set e : ℤ := k - ((p : ℤ) - 1)
  have he1 : k - (p : ℤ) = e - 1 := by omega
  have h2p1 : ((2 : ℤ) ^ (p - 1) : K) * (2 : K) ^ e = (2 : K) ^ k := by
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 1; omega
  have hmlo_ge : (2 : K) ^ k ≤ (c : K) * (2 : K) ^ e := by
    rw [← h2p1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (le_of_lt (two_zpow_pos e))
  by_cases hf_ge : (2 : K) ^ k ≤ f
  · -- `f ≥ 2^k` so `f` lies on the `2^e` grid; `f < c * 2^e` forces `f ≤ (c - 1) * 2^e`.
    have hge_abs : (2 : K) ^ k ≤ |f| := le_trans hf_ge (le_abs_self f)
    obtain ⟨m, rfl⟩ := isFloat_grid_of_ge_zpow hp hf hge_abs
    have hm_lt : m < c := by
      have h' : (m : K) < (c : K) := lt_of_mul_lt_mul_right hlt (le_of_lt (two_zpow_pos e))
      exact_mod_cast h'
    have hm_le : (m : K) ≤ (c : K) - 1 := by exact_mod_cast (show m ≤ c - 1 by omega)
    have hhalf : (2 : K) ^ (k - (p : ℤ)) ≤ (2 : K) ^ e :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hstep : (m : K) * (2 : K) ^ e ≤ (c : K) * (2 : K) ^ e - (2 : K) ^ e := by
      nlinarith [two_zpow_pos (K := K) e]
    linarith
  · push Not at hf_ge
    by_cases hf_half : (2 : K) ^ (k - 1) ≤ f
    · -- `2^(k-1) ≤ f < 2^k`, so `f` lies on the `2^(e-1)` grid and `f < 2^k ≤ c * 2^e`.
      have hge_abs : (2 : K) ^ (k - 1) ≤ |f| := le_trans hf_half (le_abs_self f)
      obtain ⟨m, rfl⟩ := isFloat_grid_of_ge_zpow hp hf hge_abs
      have he_eq : k - 1 - ((p : ℤ) - 1) = k - (p : ℤ) := by omega
      rw [he_eq] at hf_ge ⊢
      have h2k : (2 : K) ^ k = ((2 : ℤ) ^ p : K) * (2 : K) ^ (k - (p : ℤ)) := by
        push_cast
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
        congr 1; omega
      have hmlt : (m : K) < ((2 : ℤ) ^ p : K) := by
        rw [h2k] at hf_ge
        exact lt_of_mul_lt_mul_right hf_ge (le_of_lt (two_zpow_pos (k - (p : ℤ))))
      have hm_le_z : m ≤ (2 : ℤ) ^ p - 1 := by
        have : m < (2 : ℤ) ^ p := by exact_mod_cast hmlt
        omega
      have hm_le : (m : K) * (2 : K) ^ (k - (p : ℤ)) ≤ (2 : K) ^ k - (2 : K) ^ (k - (p : ℤ)) := by
        have h1 : (m : K) ≤ ((2 : ℤ) ^ p : K) - 1 := by exact_mod_cast hm_le_z
        rw [h2k]; nlinarith [two_zpow_pos (K := K) (k - (p : ℤ))]
      linarith
    · push Not at hf_half
      have hsub : (2 : K) ^ (k - 1) ≤ (2 : K) ^ k - (2 : K) ^ (k - (p : ℤ)) := by
        have h1 : (2 : K) ^ (k - (p : ℤ)) ≤ (2 : K) ^ (k - 1) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h2 : (2 : K) ^ k = 2 * (2 : K) ^ (k - 1) := by
          rw [← zpow_one_add₀ (two_ne_zero (α := K))]; congr 1; omega
        linarith
      linarith

/-- Positive-case core of faithful rounding under `< 2 ^ (ulpExp p s - 2)` perturbation. -/
private theorem isFaithful_fl_add_pos {p : ℕ} (hp : 1 ≤ p) {s δ : K} (hs : 0 < s)
    (hδ : |δ| < (2 : K) ^ (ulpExp p s - 2)) :
    IsFaithful p s (fl p (s + δ)) := by
  set k : ℤ := Int.log 2 |s|
  set e : ℤ := ulpExp p s
  have he_eq : e = k - ((p : ℤ) - 1) := rfl
  have hlog_lo : (2 : K) ^ k ≤ s := by
    have := Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.mpr (ne_of_gt hs))
    simpa [k, abs_of_pos hs] using this
  have hlog_hi : s < (2 : K) ^ (k + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num : (1 : ℕ) < 2) |s|
    simpa [k, abs_of_pos hs] using this
  set c : ℤ := ⌊s / (2 : K) ^ e⌋
  set m_lo : K := (c : K) * (2 : K) ^ e
  set m_hi : K := ((c + 1 : ℤ) : K) * (2 : K) ^ e
  have h2e_pos : (0 : K) < (2 : K) ^ e := two_zpow_pos e
  have h2p1 : (2 : K) ^ k = ((2 : ℤ) ^ (p - 1) : K) * (2 : K) ^ e := by
    push_cast; rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
  have h2p : (2 : K) ^ (k + 1) = ((2 : ℤ) ^ p : K) * (2 : K) ^ e := by
    push_cast; rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
  have hc_lo : (2 : ℤ) ^ (p - 1) ≤ c := by
    apply Int.le_floor.mpr
    rw [le_div_iff₀ h2e_pos]
    calc (((2 : ℤ) ^ (p - 1) : ℤ) : K) * (2 : K) ^ e = (2 : K) ^ k := by
          simpa using h2p1.symm
      _ ≤ s := hlog_lo
  have hc_hi : c < (2 : ℤ) ^ p := by
    have hlt : s / (2 : K) ^ e < ((2 : ℤ) ^ p : K) := by
      rw [div_lt_iff₀ h2e_pos, ← h2p]; exact hlog_hi
    have hfl := Int.floor_le (s / (2 : K) ^ e)
    have : (c : K) < ((2 : ℤ) ^ p : K) := lt_of_le_of_lt hfl hlt
    exact_mod_cast this
  have hc_nonneg : 0 ≤ c := le_trans (by positivity) hc_lo
  have hmlo_fl : IsFloat p m_lo :=
    isFloat_of_abs_le_two_pow hp (by rw [abs_of_nonneg hc_nonneg]; omega)
  have hmhi_fl : IsFloat p m_hi :=
    isFloat_of_abs_le_two_pow hp (by rw [abs_of_nonneg (by omega)]; omega)
  have hmlo_le_s : m_lo ≤ s := by
    have := Int.floor_le (s / (2 : K) ^ e)
    exact (le_div_iff₀ h2e_pos).mp this
  have hs_lt_mhi : s < m_hi := by
    have := Int.lt_floor_add_one (s / (2 : K) ^ e)
    have h' : s / (2 : K) ^ e < ((c + 1 : ℤ) : K) := by push_cast; exact this
    exact (div_lt_iff₀ h2e_pos).mp h'
  have hmhi_eq : m_hi = m_lo + (2 : K) ^ e := by
    dsimp only [m_hi, m_lo]; push_cast; ring
  have hmlo_ge_2k : (2 : K) ^ k ≤ m_lo := by
    rw [h2p1]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc_lo) (le_of_lt h2e_pos)
  have h2e_split : (2 : K) ^ e = 4 * (2 : K) ^ (e - 2) ∧
      (2 : K) ^ (e - 1) = 2 * (2 : K) ^ (e - 2) := by
    have ha : (2 : K) ^ e = (2 : K) ^ (2 : ℤ) * (2 : K) ^ (e - 2) := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    have hb : (2 : K) ^ (e - 1) = (2 : K) ^ (1 : ℤ) * (2 : K) ^ (e - 2) := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    constructor <;> [norm_num at ha; norm_num at hb] <;> assumption
  have hδ_bounds : -(2 : K) ^ (e - 2) < δ ∧ δ < (2 : K) ^ (e - 2) := abs_lt.mp hδ
  set r := fl p (s + δ)
  have hr_near : IsNearestFloat p (s + δ) r := isNearestFloat_fl hp (s + δ)
  -- Step 1: `m_lo ≤ r` (any float `< m_lo` is strictly farther from `s + δ` than `m_lo`).
  have hr_ge_mlo : m_lo ≤ r := by
    by_contra hlt
    push Not at hlt
    have hr_le : r ≤ m_lo - (2 : K) ^ (e - 1) := by
      have hraw := isFloat_le_sub_half_ulp_of_lt hp hc_lo hr_near.1 hlt
      have he1 : k - (p : ℤ) = e - 1 := by omega
      rw [he1] at hraw
      exact hraw
    have hnear := hr_near.2 m_lo hmlo_fl
    have hlt_r : r < s + δ := by linarith [h2e_split.2, two_zpow_pos (K := K) (e - 2)]
    rw [abs_of_nonpos (a := r - (s + δ)) (by linarith)] at hnear
    rcases le_or_gt m_lo (s + δ) with hms | hms
    · rw [abs_of_nonpos (a := m_lo - (s + δ)) (by linarith)] at hnear; linarith
    · rw [abs_of_nonneg (a := m_lo - (s + δ)) (by linarith)] at hnear
      linarith [h2e_split.2, two_zpow_pos (K := K) (e - 2)]
  -- Step 2: `r ≤ m_hi` (any float `> m_hi` is strictly farther from `s + δ` than `m_hi`).
  have hr_le_mhi : r ≤ m_hi := by
    by_contra hgt
    push Not at hgt
    have hr_ge_2k : (2 : K) ^ k ≤ |r| := by
      have : (2 : K) ^ k ≤ r := by linarith [two_zpow_pos (K := K) e]
      exact le_trans this (le_abs_self r)
    obtain ⟨m, hm_eq⟩ := isFloat_grid_of_ge_zpow hp hr_near.1 hr_ge_2k
    have hm_gt : c + 1 < m := by
      have : ((c + 1 : ℤ) : K) < (m : K) := by
        rw [hm_eq] at hgt; exact lt_of_mul_lt_mul_right hgt (le_of_lt h2e_pos)
      exact_mod_cast this
    have hr_ge : m_hi + (2 : K) ^ e ≤ r := by
      have h1 : ((c + 1 : ℤ) : K) + 1 ≤ (m : K) := by
        have hz : (c + 1) + 1 ≤ m := by omega
        exact_mod_cast hz
      rw [← he_eq] at hm_eq
      rw [hm_eq]; dsimp only [m_hi]; nlinarith [h2e_pos]
    have hnear := hr_near.2 m_hi hmhi_fl
    have hgt_r : s + δ < r := by linarith [h2e_split.1, two_zpow_pos (K := K) (e - 2)]
    rw [abs_of_nonneg (a := r - (s + δ)) (by linarith)] at hnear
    rcases le_or_gt m_hi (s + δ) with hms | hms
    · rw [abs_of_nonpos (a := m_hi - (s + δ)) (by linarith)] at hnear; linarith
    · rw [abs_of_nonneg (a := m_hi - (s + δ)) (by linarith)] at hnear
      linarith [h2e_split.1, two_zpow_pos (K := K) (e - 2)]
  -- Step 3: No float lies strictly between `m_lo` and `m_hi`.
  have hno_between : ∀ f : K, IsFloat p f → ¬ (m_lo < f ∧ f < m_hi) := by
    intro f hf ⟨hf1, hf2⟩
    have hf_ge_2k : (2 : K) ^ k ≤ |f| := le_trans (le_of_lt (lt_of_le_of_lt hmlo_ge_2k hf1)) (le_abs_self f)
    obtain ⟨m, rfl⟩ := isFloat_grid_of_ge_zpow hp hf hf_ge_2k
    have h1 : c < m := by
      have : (c : K) < (m : K) := lt_of_mul_lt_mul_right hf1 (le_of_lt h2e_pos)
      exact_mod_cast this
    have h2 : m < c + 1 := by
      have : (m : K) < ((c + 1 : ℤ) : K) := lt_of_mul_lt_mul_right hf2 (le_of_lt h2e_pos)
      exact_mod_cast this
    omega
  refine ⟨hr_near.1, fun hs_fl => ?_, fun f hf hbet => ?_⟩
  · -- If `s` is a float, `s = m_lo`, and `m_hi` is strictly farther from `s + δ` than `m_lo`.
    have hs_eq_mlo : s = m_lo := by
      rcases eq_or_lt_of_le hmlo_le_s with h | h
      · exact h.symm
      · exfalso; exact hno_between s hs_fl ⟨h, hs_lt_mhi⟩
    by_contra hr_ne
    have hr_gt : m_lo < r := lt_of_le_of_ne hr_ge_mlo (by rw [← hs_eq_mlo]; exact Ne.symm hr_ne)
    have hr_eq_mhi : r = m_hi := by
      rcases eq_or_lt_of_le hr_le_mhi with h | h
      · exact h
      · exfalso; exact hno_between r hr_near.1 ⟨hr_gt, h⟩
    have hnear := hr_near.2 m_lo hmlo_fl
    rw [hr_eq_mhi, ← hs_eq_mlo, hmhi_eq, ← hs_eq_mlo] at hnear
    have h1 : |(s + (2 : K) ^ e) - (s + δ)| = (2 : K) ^ e - δ := by
      rw [show (s + (2 : K) ^ e) - (s + δ) = (2 : K) ^ e - δ by ring]
      rw [abs_of_nonneg (by linarith [h2e_split.1, two_zpow_pos (K := K) (e - 2)])]
    have h2 : |s - (s + δ)| = |δ| := by
      rw [show s - (s + δ) = -δ by ring, abs_neg]
    rw [h1, h2] at hnear
    linarith [h2e_split.1, two_zpow_pos (K := K) (e - 2)]
  · -- Any `f` strictly between `s` and `r` lies strictly between `m_lo` and `m_hi`.
    exact hno_between f hf ⟨lt_of_le_of_lt (le_min hmlo_le_s hr_ge_mlo) hbet.1,
      lt_of_lt_of_le hbet.2 (max_le (le_of_lt hs_lt_mhi) hr_le_mhi)⟩

/-- **Quarter-ULP Faithful-Rounding Perturbation Theorem
(`isFaithful_fl_add_of_abs_lt_quarter_ulp`):**
For any precision `p ≥ 1`, any nonzero `s : K`, and any perturbation `δ : K` with
`|δ| < 2 ^ (ulpExp p s - 2)` (in particular whenever `|δ| < (1 / 4) * unitRoundoff p * |s|`),
`fl p (s + δ)` is a faithful rounding of `s`. -/
theorem isFaithful_fl_add_of_abs_lt_quarter_ulp {p : ℕ} (hp : 1 ≤ p) {s δ : K} (hs : s ≠ 0)
    (hδ : |δ| < (2 : K) ^ (ulpExp p s - 2)) :
    IsFaithful p s (fl p (s + δ)) := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hpos' : 0 < -s := neg_pos.mpr hneg
    have hulp_neg : ulpExp p (-s) = ulpExp p s := by simp [ulpExp, abs_neg]
    have hδ' : |-δ| < (2 : K) ^ (ulpExp p (-s) - 2) := by
      rw [abs_neg, hulp_neg]; exact hδ
    have hf := isFaithful_fl_add_pos hp hpos' hδ'
    have hneg_eq : fl p (-s + -δ) = -fl p (s + δ) := by
      rw [show -s + -δ = -(s + δ) by ring, fl_neg]
    rw [hneg_eq] at hf
    simpa using isFaithful_neg hf
  · exact isFaithful_fl_add_pos hp hpos hδ

/-- Quarter-unit-roundoff sufficient condition: `|δ| < (1 / 4) * unitRoundoff p * |s|` implies
`|δ| < 2 ^ (ulpExp p s - 2)`, hence `IsFaithful p s (fl p (s + δ))`. -/
theorem isFaithful_fl_add_of_abs_lt_quarter_u {p : ℕ} (hp : 1 ≤ p) {s δ : K} (hs : s ≠ 0)
    (hδ : |δ| < (1 / 4 : K) * unitRoundoff p * |s|) :
    IsFaithful p s (fl p (s + δ)) := by
  apply isFaithful_fl_add_of_abs_lt_quarter_ulp hp hs
  have hlog : |s| < (2 : K) ^ (Int.log 2 |s| + 1) :=
    Int.lt_zpow_succ_log_self (b := 2) (by norm_num : (1 : ℕ) < 2) |s|
  have hscale : (1 / 4 : K) * unitRoundoff p * (2 : K) ^ (Int.log 2 |s| + 1) =
      (2 : K) ^ (ulpExp p s - 2) := by
    unfold ulpExp unitRoundoff
    have h14 : (1 / 4 : K) = (2 : K) ^ (-2 : ℤ) := by norm_num
    rw [h14, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    congr 1; omega
  calc |δ| < (1 / 4 : K) * unitRoundoff p * |s| := hδ
    _ < (1 / 4 : K) * unitRoundoff p * (2 : K) ^ (Int.log 2 |s| + 1) :=
      mul_lt_mul_of_pos_left hlog (mul_pos (by norm_num) (two_zpow_pos _))
    _ = (2 : K) ^ (ulpExp p s - 2) := hscale

/-- Every faithful rounding `r` of a nonzero `x` satisfies the strict ULP error bound
`|r - x| < 2 ^ ulpExp p x`. -/
theorem abs_sub_lt_ulp_of_isFaithful {p : ℕ} (hp : 1 ≤ p) {x r : K} (_hx : x ≠ 0)
    (hf : IsFaithful p x r) : |r - x| < (2 : K) ^ ulpExp p x := by
  set e : ℤ := ulpExp p x
  have h2e_pos : (0 : K) < (2 : K) ^ e := two_zpow_pos e
  by_cases hx_fl : IsFloat p x
  · rw [hf.2.1 hx_fl, sub_self, abs_zero]; exact h2e_pos
  · set c : ℤ := ⌊x / (2 : K) ^ e⌋
    set m_lo : K := (c : K) * (2 : K) ^ e
    set m_hi : K := ((c + 1 : ℤ) : K) * (2 : K) ^ e
    have hlog_hi : |x| < (2 : K) ^ (Int.log 2 |x| + 1) :=
      Int.lt_zpow_succ_log_self (b := 2) (by norm_num : (1 : ℕ) < 2) |x|
    have hdiv_abs : |x / (2 : K) ^ e| < (2 : K) ^ (p : ℤ) := by
      rw [abs_div, abs_of_pos h2e_pos, div_lt_iff₀ h2e_pos, ← zpow_add₀ two_ne_zero]
      have : (p : ℤ) + e = Int.log 2 |x| + 1 := by unfold e ulpExp; omega
      rw [this]; exact hlog_hi
    have hdiv_bounds := abs_lt.mp hdiv_abs
    have hc_lo : -(2 : ℤ) ^ p ≤ c := by
      apply Int.le_floor.mpr
      push_cast; rw [← zpow_natCast]; exact le_of_lt hdiv_bounds.1
    have hc_hi : c ≤ (2 : ℤ) ^ p - 1 := by
      have : (c : K) < ((2 : ℤ) ^ p : K) := by
        calc (c : K) ≤ x / (2 : K) ^ e := Int.floor_le _
          _ < (2 : K) ^ (p : ℤ) := hdiv_bounds.2
          _ = ((2 : ℤ) ^ p : K) := by rw [zpow_natCast]; norm_cast
      have : c < (2 : ℤ) ^ p := by exact_mod_cast this
      omega
    have hmlo_fl : IsFloat p m_lo :=
      isFloat_of_abs_le_two_pow hp (abs_le.mpr ⟨hc_lo, by omega⟩)
    have hmhi_fl : IsFloat p m_hi :=
      isFloat_of_abs_le_two_pow hp (abs_le.mpr ⟨by omega, by omega⟩)
    have hmlo_lt_x : m_lo < x := by
      have hle : m_lo ≤ x := (le_div_iff₀ h2e_pos).mp (Int.floor_le _)
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso; exact hx_fl (heq ▸ hmlo_fl)
      · exact hlt
    have hx_lt_mhi : x < m_hi := by
      have h1 : x / (2 : K) ^ e < ((c + 1 : ℤ) : K) := by
        push_cast; exact Int.lt_floor_add_one _
      exact (div_lt_iff₀ h2e_pos).mp h1
    have hmhi_eq : m_hi = m_lo + (2 : K) ^ e := by
      dsimp only [m_hi, m_lo]; push_cast; ring
    have hr_ge : m_lo ≤ r := by
      by_contra hlt
      push Not at hlt
      exact hf.2.2 m_lo hmlo_fl ⟨by rw [min_eq_right (by linarith)]; exact hlt,
        by rw [max_eq_left (by linarith)]; exact hmlo_lt_x⟩
    have hr_le : r ≤ m_hi := by
      by_contra hgt
      push Not at hgt
      exact hf.2.2 m_hi hmhi_fl ⟨by rw [min_eq_left (by linarith)]; exact hx_lt_mhi,
        by rw [max_eq_right (by linarith)]; exact hgt⟩
    rw [abs_lt]; constructor <;> linarith

/-! ## Section 2: Rump–Ogita–Oishi `ExtractScalar`, `ExtractVector`, and `AccSum` -/

/-- **Scalar Extraction (`extractScalar`, Rump–Ogita–Oishi 2008, Algorithm 3.2):**
Given power-of-two shift `σ = 2 ^ M` and `p`-bit float `x` with `|x| ≤ σ / 2`, splits `x`
exactly into `(q, r)` where `q` lies on the uniform grid `u * σ = 2 ^ (M - p)` and
`|r| ≤ u * σ`. -/
def extractScalar (p : ℕ) (σ x : K) : K × K :=
  let q := fl p (fl p (σ + x) - σ)
  (q, fl p (x - q))

/-- **Exact Specification of `extractScalar` (`extractScalar_spec`):**
For `p ≥ 2`, `σ = 2 ^ M`, and any `p`-bit float `x` with `|x| ≤ 2 ^ (M - 1)`:
`(q, r) = extractScalar p σ x` satisfies `IsFloat p q`, `IsFloat p r`, exact conservation
`q + r = x`, uniform grid membership `q = k * 2 ^ (M - p)`, remainder bound
`|r| ≤ 2 ^ (M - p) = unitRoundoff p * σ`, and `|q| ≤ |x| + 2 ^ (M - p)`. -/
theorem extractScalar_spec {p : ℕ} (hp : 2 ≤ p) (M : ℤ) {x : K} (hx : IsFloat p x)
    (habs : |x| ≤ (2 : K) ^ (M - 1)) :
    let σ : K := (2 : K) ^ M
    let res := extractScalar p σ x
    IsFloat p res.1 ∧ IsFloat p res.2 ∧
      res.1 + res.2 = x ∧
      (∃ k : ℤ, res.1 = (k : K) * (2 : K) ^ (M - (p : ℤ))) ∧
      |res.2| ≤ (2 : K) ^ (M - (p : ℤ)) ∧
      |res.1| ≤ |x| + (2 : K) ^ (M - (p : ℤ)) := by
  have hp1 : 1 ≤ p := by omega
  set σ : K := (2 : K) ^ M
  have hσ_fl : IsFloat p σ := isFloat_zpow hp1 M
  have h2M : (2 : K) ^ M = 2 * (2 : K) ^ (M - 1) := by
    rw [← zpow_one_add₀ (two_ne_zero (α := K))]; congr 1; omega
  have h2M1 : (2 : K) ^ (M + 1) = 2 * (2 : K) ^ M := by
    rw [← zpow_one_add₀ (two_ne_zero (α := K))]; congr 1; omega
  have hx_bounds := abs_le.mp habs
  have hsum_lo : (2 : K) ^ (M - 1) ≤ σ + x := by linarith
  have hsum_hi : σ + x < (2 : K) ^ (M + 1) := by linarith [two_zpow_pos (K := K) (M - 1)]
  have hsum_pos : 0 < σ + x := lt_of_lt_of_le (two_zpow_pos (M - 1)) hsum_lo
  have hlog_ge : M - 1 ≤ Int.log 2 |σ + x| := by
    rw [abs_of_pos hsum_pos]
    exact (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hsum_pos).mp hsum_lo
  have hlog_lt : Int.log 2 |σ + x| < M + 1 := by
    rw [abs_of_pos hsum_pos]
    exact (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hsum_pos).mp hsum_hi
  have hulp_ge : M - (p : ℤ) ≤ ulpExp p (σ + x) := by unfold ulpExp; omega
  have hulp_le : ulpExp p (σ + x) ≤ M + 1 - (p : ℤ) := by unfold ulpExp; omega
  -- Rounding error `|fl p (σ + x) - (σ + x)| ≤ 2 ^ (M - p)`.
  have herr_le : |fl p (σ + x) - (σ + x)| ≤ (2 : K) ^ (M - (p : ℤ)) := by
    have h1 := abs_fl_sub_le_half_ulp p (σ + x)
    have h2 : (2 : K) ^ ulpExp p (σ + x) / 2 ≤ (2 : K) ^ (M - (p : ℤ)) := by
      have hpow : (2 : K) ^ ulpExp p (σ + x) ≤ (2 : K) ^ (M + 1 - (p : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) hulp_le
      have h2eq : (2 : K) ^ (M + 1 - (p : ℤ)) = 2 * (2 : K) ^ (M - (p : ℤ)) := by
        rw [← zpow_one_add₀ (two_ne_zero (α := K))]; congr 1; omega
      linarith
    exact le_trans h1 h2
  -- `fl p (σ + x)` lies on the `2 ^ (M - p)` grid, hence so does `fl p (σ + x) - σ`.
  have hgrid_fl : ∃ k : ℤ, fl p (σ + x) = (k : K) * (2 : K) ^ (M - (p : ℤ)) := by
    refine ⟨rne ((σ + x) / (2 : K) ^ ulpExp p (σ + x)) *
      (2 : ℤ) ^ (ulpExp p (σ + x) - (M - (p : ℤ))).toNat, ?_⟩
    unfold fl
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
    congr 2; omega
  obtain ⟨k_fl, hk_fl⟩ := hgrid_fl
  have hσ_grid : σ = ((2 : ℤ) ^ p : K) * (2 : K) ^ (M - (p : ℤ)) := by
    dsimp only [σ]; push_cast; rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
  have hq0_grid : fl p (σ + x) - σ = ((k_fl - (2 : ℤ) ^ p : ℤ) : K) * (2 : K) ^ (M - (p : ℤ)) := by
    rw [hk_fl, hσ_grid]; push_cast; ring
  have hq0_abs : |fl p (σ + x) - σ| ≤ (2 : K) ^ M := by
    have htri : |fl p (σ + x) - σ| ≤ |fl p (σ + x) - (σ + x)| + |x| := by
      have h := abs_add_le (fl p (σ + x) - (σ + x)) x
      rw [show fl p (σ + x) - (σ + x) + x = fl p (σ + x) - σ by ring] at h
      exact h
    have hmp : (2 : K) ^ (M - (p : ℤ)) ≤ (2 : K) ^ (M - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hq0_fl : IsFloat p (fl p (σ + x) - σ) := by
    rw [hq0_grid]
    apply isFloat_of_abs_le_two_pow hp1
    have h1 : (((|k_fl - (2 : ℤ) ^ p| : ℤ)) : K) * (2 : K) ^ (M - (p : ℤ)) ≤
        ((2 : ℤ) ^ p : K) * (2 : K) ^ (M - (p : ℤ)) := by
      rw [← hσ_grid]
      simpa [hq0_grid, abs_mul, abs_of_pos (two_zpow_pos (K := K) (M - (p : ℤ))), Int.cast_abs]
        using hq0_abs
    have h2 : (((|k_fl - (2 : ℤ) ^ p| : ℤ)) : K) ≤ ((2 : ℤ) ^ p : K) :=
      le_of_mul_le_mul_right h1 (two_zpow_pos (M - (p : ℤ)))
    exact_mod_cast h2
  have hq_eq : (extractScalar p σ x).1 = fl p (σ + x) - σ := by
    dsimp only [extractScalar]; exact fl_eq_self hp1 hq0_fl
  -- Residual `x - q = (σ + x) - fl p (σ + x)` is a `p`-bit float by `SumRoundoffWanted`!
  have hxq_eq : x - (extractScalar p σ x).1 = (σ + x) - fl p (σ + x) := by
    rw [hq_eq]; ring
  have hr0_fl : IsFloat p (x - (extractScalar p σ x).1) := by
    rw [hxq_eq]
    have hnear := isNearestFloat_fl hp1 (σ + x)
    have hfl_err := ((abs_nearest_roundoff_le_min_and_isFloat_field p hp1 σ x hσ_fl hx).1
      (fl p (σ + x)) hnear.1 hnear.2).2
    simpa [neg_sub] using isFloat_neg hfl_err
  have hr_eq : (extractScalar p σ x).2 = x - (extractScalar p σ x).1 := by
    dsimp only [extractScalar]
    rw [fl_eq_self hp1 hq0_fl]
    exact fl_eq_self hp1 (by rw [← hq_eq]; exact hr0_fl)
  have hr_abs : |(extractScalar p σ x).2| ≤ (2 : K) ^ (M - (p : ℤ)) := by
    rw [hr_eq, hxq_eq, abs_sub_comm]; exact herr_le
  have hq_abs : |(extractScalar p σ x).1| ≤ |x| + (2 : K) ^ (M - (p : ℤ)) := by
    have htri : |(extractScalar p σ x).1| ≤ |x| + |(extractScalar p σ x).2| := by
      have : (extractScalar p σ x).1 = x - (extractScalar p σ x).2 := by linarith
      rw [this]; exact abs_sub x (extractScalar p σ x).2
    linarith
  exact ⟨hq_eq ▸ hq0_fl, hr_eq ▸ hr0_fl, by linarith,
    ⟨k_fl - (2 : ℤ) ^ p, hq_eq ▸ hq0_grid⟩, hr_abs, hq_abs⟩

/-- **Vector Extraction (`extractVector`, Rump–Ogita–Oishi 2008, Algorithm 3.3):**
Applies `extractScalar p σ` uniformly across `xs` and sums the extracted high-order parts with
standard recursive floating-point summation `recSum p`. Under `absSum xs + n * u * σ ≤ σ` and
`∀ x ∈ xs, |x| ≤ σ / 2`, every floating-point addition inside `recSum p` is **exact**. -/
def extractVector (p : ℕ) (σ : K) (xs : List K) : K × List K :=
  let pairs := xs.map (extractScalar p σ)
  (recSum p (pairs.map Prod.fst), pairs.map Prod.snd)

/-- Auxiliary lemma: `recSumAux p acc qs` is exact (`acc + qs.sum`) whenever `acc` and every
element of `qs` lie on the uniform grid `2 ^ (M - p)` and `|acc| + absSum qs ≤ 2 ^ M`. -/
private theorem recSumAux_exact_on_grid {p : ℕ} (hp : 1 ≤ p) (M : ℤ) (acc : K) (qs : List K)
    (hacc_grid : ∃ k : ℤ, acc = (k : K) * (2 : K) ^ (M - (p : ℤ)))
    (hqs_grid : ∀ q ∈ qs, ∃ k : ℤ, q = (k : K) * (2 : K) ^ (M - (p : ℤ)))
    (hbound : |acc| + absSum qs ≤ (2 : K) ^ M) :
    recSumAux p acc qs = acc + qs.sum := by
  induction qs generalizing acc with
  | nil => simp [recSumAux]
  | cons q tl ih =>
    simp only [recSumAux, List.sum_cons]
    obtain ⟨ka, rfl⟩ := hacc_grid
    obtain ⟨kq, rfl⟩ := hqs_grid q (by simp)
    have hsum_grid : (ka : K) * (2 : K) ^ (M - (p : ℤ)) + (kq : K) * (2 : K) ^ (M - (p : ℤ)) =
        ((ka + kq : ℤ) : K) * (2 : K) ^ (M - (p : ℤ)) := by push_cast; ring
    have hsum_abs : |(ka : K) * (2 : K) ^ (M - (p : ℤ)) + (kq : K) * (2 : K) ^ (M - (p : ℤ))| ≤
        (2 : K) ^ M := by
      have htri := abs_add_le ((ka : K) * (2 : K) ^ (M - (p : ℤ)))
        ((kq : K) * (2 : K) ^ (M - (p : ℤ)))
      have habs_tl : 0 ≤ absSum tl := absSum_nonneg tl
      simp only [absSum_cons] at hbound
      linarith
    have hsum_fl : IsFloat p ((ka : K) * (2 : K) ^ (M - (p : ℤ)) +
        (kq : K) * (2 : K) ^ (M - (p : ℤ))) := by
      rw [hsum_grid]
      apply isFloat_of_abs_le_two_pow hp
      have h2M : (2 : K) ^ M = ((2 : ℤ) ^ p : K) * (2 : K) ^ (M - (p : ℤ)) := by
        push_cast; rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
      rw [hsum_grid, abs_mul, abs_of_pos (two_zpow_pos (K := K) (M - (p : ℤ))),
        ← Int.cast_abs, h2M] at hsum_abs
      have h1 : (((|ka + kq| : ℤ)) : K) ≤ ((2 : ℤ) ^ p : K) :=
        le_of_mul_le_mul_right hsum_abs (two_zpow_pos (M - (p : ℤ)))
      exact_mod_cast h1
    rw [fl_eq_self hp hsum_fl]
    have hbound' : |(ka : K) * (2 : K) ^ (M - (p : ℤ)) + (kq : K) * (2 : K) ^ (M - (p : ℤ))| +
        absSum tl ≤ (2 : K) ^ M := by
      have htri := abs_add_le ((ka : K) * (2 : K) ^ (M - (p : ℤ)))
        ((kq : K) * (2 : K) ^ (M - (p : ℤ)))
      simp only [absSum_cons] at hbound
      linarith
    rw [ih _ ⟨ka + kq, hsum_grid⟩ (fun y hy => hqs_grid y (by simp [hy])) hbound']
    ring

/-- **Exact Specification of `extractVector` (Rump–Ogita–Oishi 2008, Lemma 3.4 & Algorithm 3.3):**
For `p ≥ 2`, `σ = 2 ^ M`, and `p`-bit floats `xs` satisfying `∀ x ∈ xs, |x| ≤ 2 ^ (M - 1)` and
`absSum xs + xs.length * 2 ^ (M - p) ≤ 2 ^ M`, `(τ, xs') = extractVector p σ xs` satisfies:
1. `IsFloat p τ` and `∃ k : ℤ, τ = k * 2 ^ (M - p)`,
2. `∀ x' ∈ xs', IsFloat p x' ∧ |x'| ≤ 2 ^ (M - p)` and `xs'.length = xs.length`,
3. **Exact conservation:** `τ + xs'.sum = xs.sum`,
4. **Vector contraction:** `absSum xs' ≤ xs.length * 2 ^ (M - p) = n * u * σ`,
5. **Extracted bound:** `|τ| ≤ absSum xs + xs.length * 2 ^ (M - p)`. -/
theorem extractVector_exact_spec {p : ℕ} (hp : 2 ≤ p) (M : ℤ) {xs : List K}
    (hxs : ∀ x ∈ xs, IsFloat p x)
    (hmax : ∀ x ∈ xs, |x| ≤ (2 : K) ^ (M - 1))
    (hsum_le : absSum xs + (xs.length : K) * (2 : K) ^ (M - (p : ℤ)) ≤ (2 : K) ^ M) :
    let σ : K := (2 : K) ^ M
    let res := extractVector p σ xs
    IsFloat p res.1 ∧
      (∃ k : ℤ, res.1 = (k : K) * (2 : K) ^ (M - (p : ℤ))) ∧
      (∀ x' ∈ res.2, IsFloat p x' ∧ |x'| ≤ (2 : K) ^ (M - (p : ℤ))) ∧
      res.2.length = xs.length ∧
      res.1 + res.2.sum = xs.sum ∧
      absSum res.2 ≤ (xs.length : K) * (2 : K) ^ (M - (p : ℤ)) ∧
      |res.1| ≤ absSum xs + (xs.length : K) * (2 : K) ^ (M - (p : ℤ)) := by
  have hp1 : 1 ≤ p := by omega
  set σ : K := (2 : K) ^ M
  set pairs := xs.map (extractScalar p σ)
  set qs := pairs.map Prod.fst
  set xs' := pairs.map Prod.snd
  have hqs_eq : qs = xs.map (fun x => (extractScalar p σ x).1) := by
    simp [qs, pairs, List.map_map]
  have hxs'_eq : xs' = xs.map (fun x => (extractScalar p σ x).2) := by
    simp [xs', pairs, List.map_map]
  -- Properties of `qs` and `xs'` by induction on `xs`.
  have hlist_props :
      (∀ q ∈ qs, ∃ k : ℤ, q = (k : K) * (2 : K) ^ (M - (p : ℤ))) ∧
      (∀ x' ∈ xs', IsFloat p x' ∧ |x'| ≤ (2 : K) ^ (M - (p : ℤ))) ∧
      qs.sum + xs'.sum = xs.sum ∧
      absSum qs ≤ absSum xs + (xs.length : K) * (2 : K) ^ (M - (p : ℤ)) ∧
      absSum xs' ≤ (xs.length : K) * (2 : K) ^ (M - (p : ℤ)) := by
    rw [hqs_eq, hxs'_eq]
    clear hqs_eq hxs'_eq qs xs' pairs hsum_le
    induction xs with
    | nil => simp [absSum]
    | cons a tl ih =>
      have ha := extractScalar_spec hp M (hxs a (by simp)) (hmax a (by simp))
      dsimp only at ha
      have htl := ih (fun x hx => hxs x (by simp [hx])) (fun x hx => hmax x (by simp [hx]))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ha.2.2.2.1
        · exact htl.1 q hq'
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨ha.2.1, ha.2.2.2.2.1⟩
        · exact htl.2.1 y hy'
      · simp only [List.map_cons, List.sum_cons]
        linarith [ha.2.2.1, htl.2.2.1]
      · simp only [List.map_cons, absSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [ha.2.2.2.2.2, htl.2.2.2.1]
      · simp only [List.map_cons, absSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [ha.2.2.2.2.1, htl.2.2.2.2]
  -- Exactness of `recSum p qs = qs.sum`.
  have hrec_eq : recSum p qs = qs.sum := by
    cases hqs_c : qs with
    | nil => simp [recSum]
    | cons q0 qtl =>
      simp only [recSum, List.sum_cons]
      have hq0_g := hlist_props.1 q0 (by rw [hqs_c]; simp)
      have hqtl_g : ∀ q ∈ qtl, ∃ k : ℤ, q = (k : K) * (2 : K) ^ (M - (p : ℤ)) :=
        fun q hq => hlist_props.1 q (by rw [hqs_c]; simp [hq])
      have hbd : |q0| + absSum qtl ≤ (2 : K) ^ M := by
        have h1 : |q0| + absSum qtl = absSum qs := by rw [hqs_c, absSum_cons]
        linarith [hlist_props.2.2.2.1]
      exact recSumAux_exact_on_grid hp1 M q0 qtl hq0_g hqtl_g hbd
  -- Grid membership of `qs.sum`.
  have hsum_grid : ∃ k : ℤ, qs.sum = (k : K) * (2 : K) ^ (M - (p : ℤ)) := by
    have haux : ∀ l : List K, (∀ q ∈ l, ∃ k : ℤ, q = (k : K) * (2 : K) ^ (M - (p : ℤ))) →
        ∃ k : ℤ, l.sum = (k : K) * (2 : K) ^ (M - (p : ℤ)) := by
      intro l hl
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons a tl ih =>
        obtain ⟨ka, rfl⟩ := hl a (by simp)
        obtain ⟨kt, hkt⟩ := ih (fun q hq => hl q (by simp [hq]))
        exact ⟨ka + kt, by simp only [List.sum_cons, hkt]; push_cast; ring⟩
    exact haux qs hlist_props.1
  have hsum_abs_le : |qs.sum| ≤ absSum qs := abs_sum_le_absSum qs
  have htau_fl : IsFloat p (recSum p qs) := by
    rw [hrec_eq]
    obtain ⟨k, hk⟩ := hsum_grid
    rw [hk]
    apply isFloat_of_abs_le_two_pow hp1
    have h2M : (2 : K) ^ M = ((2 : ℤ) ^ p : K) * (2 : K) ^ (M - (p : ℤ)) := by
      push_cast; rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
    have hle : |(k : K) * (2 : K) ^ (M - (p : ℤ))| ≤ (2 : K) ^ M := by
      rw [← hk]; linarith [hlist_props.2.2.2.1]
    rw [abs_mul, abs_of_pos (two_zpow_pos (K := K) (M - (p : ℤ))), ← Int.cast_abs, h2M] at hle
    have h1 : (((|k| : ℤ)) : K) ≤ ((2 : ℤ) ^ p : K) :=
      le_of_mul_le_mul_right hle (two_zpow_pos (M - (p : ℤ)))
    exact_mod_cast h1
  have hlen : xs'.length = xs.length := by simp [xs', pairs]
  dsimp only
  have hres1 : (extractVector p σ xs).1 = recSum p qs := rfl
  have hres2 : (extractVector p σ xs).2 = xs' := rfl
  rw [hres1, hres2]
  refine ⟨htau_fl, ?_, hlist_props.2.1, hlen,
    by rw [hrec_eq]; exact hlist_props.2.2.1, hlist_props.2.2.2.2,
    by rw [hrec_eq]; linarith [hlist_props.2.2.2.1]⟩
  rw [hrec_eq]; exact hsum_grid

/-- Per-pass binary-exponent drop `Δ(p, n) = p - ⌈log₂ n⌉ - 1` for `extractVector` with shift
factor `2 ^ (⌈log₂ n⌉ + 1) * u`. -/
def passDrop (p n : ℕ) : ℕ :=
  p - Nat.clog 2 n - 1

/-- Under the general `AccSum` guard `4 * n * u ≤ 1` (`p ≥ 2`), `Nat.clog 2 n ≤ p - 2` and hence
`passDrop p n ≥ 1` (strict geometric contraction by at least `1 / 2` per pass). -/
theorem passDrop_ge_one_of_four_n_u_le_one {p n : ℕ} (hp : 2 ≤ p)
    (hguard : (4 : K) * (n : K) * unitRoundoff p ≤ 1) :
    Nat.clog 2 n ≤ p - 2 ∧ 1 ≤ passDrop p n := by
  have h4n : 4 * n ≤ 2 ^ p := by
    have h1 : ((4 * n : ℕ) : K) ≤ ((2 ^ p : ℕ) : K) := by
      have hu : unitRoundoff (K := K) p = ((2 ^ p : ℕ) : K)⁻¹ := by
        unfold unitRoundoff; rw [zpow_neg, zpow_natCast]; push_cast; rfl
      rw [hu] at hguard
      have hpos : (0 : K) < ((2 ^ p : ℕ) : K) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hguard (le_of_lt hpos)
      rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one, one_mul] at hmul
      push_cast at hmul ⊢; linarith
    exact_mod_cast h1
  have hn_le : n ≤ 2 ^ (p - 2) := by
    have hpow : 2 ^ p = 4 * 2 ^ (p - 2) := by
      have heq : 2 + (p - 2) = p := by omega
      calc 2 ^ p = 2 ^ (2 + (p - 2)) := by rw [heq]
        _ = 2 ^ 2 * 2 ^ (p - 2) := pow_add 2 2 (p - 2)
        _ = 4 * 2 ^ (p - 2) := by norm_num
    omega
  have hclog : Nat.clog 2 n ≤ p - 2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn_le
  exact ⟨hclog, by unfold passDrop; omega⟩

/-- Under the stronger `O(1)`-pass guard `2n ≤ u^{-1/2}` (`4 * n ^ 2 * u ≤ 1`),
`Nat.clog 2 n ≤ p / 2` and hence `passDrop p n ≥ p - p / 2 - 1` (`≥ p / 2 - 1`), so each
pass extracts roughly `p / 2` bits. -/
theorem passDrop_ge_half_of_two_n_le_inv_sqrt_u {p n : ℕ} (hp : 2 ≤ p)
    (hguard : (4 : K) * (n : K) ^ 2 * unitRoundoff p ≤ 1) :
    Nat.clog 2 n ≤ p / 2 ∧ p - p / 2 - 1 ≤ passDrop p n := by
  have h4n2 : 4 * n ^ 2 ≤ 2 ^ p := by
    have h1 : ((4 * n ^ 2 : ℕ) : K) ≤ ((2 ^ p : ℕ) : K) := by
      have hu : unitRoundoff (K := K) p = ((2 ^ p : ℕ) : K)⁻¹ := by
        unfold unitRoundoff; rw [zpow_neg, zpow_natCast]; push_cast; rfl
      rw [hu] at hguard
      have hpos : (0 : K) < ((2 ^ p : ℕ) : K) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hguard (le_of_lt hpos)
      rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one, one_mul] at hmul
      push_cast at hmul ⊢; linarith
    exact_mod_cast h1
  have hn_le : n ≤ 2 ^ (p / 2) := by
    by_contra hgt
    push Not at hgt
    have hsq : (2 ^ (p / 2)) ^ 2 < n ^ 2 := Nat.pow_lt_pow_left hgt (by decide)
    have h2p : 2 ^ p < 4 * (2 ^ (p / 2)) ^ 2 := by
      have h1 : 4 * (2 ^ (p / 2)) ^ 2 = 2 ^ (2 * (p / 2) + 2) := by
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
      rw [h1]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hclog : Nat.clog 2 n ≤ p / 2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn_le
  exact ⟨hclog, by unfold passDrop; omega⟩

/-- **Phase 1 of `AccSum` (`accSumPhase1`):**
Iterates `extractVector` with geometrically shrinking shift `2 ^ M` (`M ↦ M - Δ`) while
`|fl p (t + τ)| < 2 ^ M` (keeping `t` **100% exact**), and stops as soon as `|fl p (t + τ)| ≥ 2 ^ M`,
splitting `(t, τ)` via `twoSum p t τ` into `(τ₁, τ₂)` with `τ₁ + τ₂ + xs'.sum = xs_orig.sum`. -/
def accSumPhase1 (p : ℕ) (Δ : ℕ) : ℕ → K → List K → ℤ → K × K × List K × ℤ
  | 0, t, xs, M => (t, 0, xs, M)
  | fuel + 1, t, xs, M =>
    let (τ, xs') := extractVector p ((2 : K) ^ M) xs
    let t_new := fl p (t + τ)
    if |t_new| < (2 : K) ^ M then
      accSumPhase1 p Δ fuel t_new xs' (M - (Δ : ℤ))
    else
      let (τ₁, τ₂) := twoSum p t τ
      (τ₁, τ₂, xs', M - (Δ : ℤ))

/-- **Phase 2 of `AccSum` (`accSumPhase2`):**
Refines a dominant two-component accumulator `(hi, lo)` against residual vector `xs` over `r`
passes of `extractVector`, absorbing each extracted `τ` via three `twoSum` transforms so every
discarded rounding term is `O(u ^ 2) * |hi|`. -/
def accSumPhase2 (p : ℕ) (Δ : ℕ) : ℕ → K → K → List K → ℤ → K × K × List K × ℤ
  | 0, hi, lo, xs, M => (hi, lo, xs, M)
  | r + 1, hi, lo, xs, M =>
    let (τ, xs') := extractVector p ((2 : K) ^ M) xs
    let (hi1, e1) := twoSum p hi τ
    let (lo1, _e2) := twoSum p lo e1
    let (hi', lo') := twoSum p hi1 lo1
    accSumPhase2 p Δ r hi' lo' xs' (M - (Δ : ℤ))

/-- **Complete Two-Phase `AccSum` Algorithm (`accSum`):**
Given precision `p`, Phase-1 pass budget `k₁`, Phase-2 refinement pass count `r`, and vector `xs`:
returns `0` if `absSum xs = 0`; otherwise initializes `M₀ = ⌊log₂(absSum xs)⌋ + 2`, runs
`accSumPhase1`, runs `accSumPhase2`, and finishes with a single floating-point addition
`fl p (hi + lo)`. -/
def accSum (p k₁ r : ℕ) (xs : List K) : K :=
  if absSum xs = 0 then 0
  else
    let Δ := passDrop p xs.length
    let M₀ := Int.log 2 (absSum xs) + 2
    let (τ₁, τ₂, xs₁, M₁) := accSumPhase1 p Δ k₁ 0 xs M₀
    let (hi, lo, _, _) := accSumPhase2 p Δ r τ₁ τ₂ xs₁ M₁
    fl p (hi + lo)

/-- Helper: any `x ∈ xs` satisfies `|x| ≤ absSum xs`. -/
private theorem abs_mem_le_absSum {x : K} {xs : List K} (hx : x ∈ xs) : |x| ≤ absSum xs := by
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
    simp only [absSum_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · linarith [absSum_nonneg tl]
    · linarith [ih hx', abs_nonneg a]

/-- Phase-1 invariant starting from `t = 0`: covers both early signal detection (`|τ₁| ≥ 2^(M'+Δ)`)
and fuel exhaustion (`|xs.sum| < (3/2) * 2^(M'+Δ)`). -/
private theorem accSumPhase1_from_zero {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    (hguard : (4 : K) * (n : K) * unitRoundoff p ≤ 1)
    (fuel : ℕ) (xs : List K) (M : ℤ)
    (hxs_fl : ∀ x ∈ xs, IsFloat p x) (hlen : xs.length = n)
    (habs : absSum xs ≤ (1 / 2 : K) * (2 : K) ^ M) :
    let Δ := passDrop p n
    let out := accSumPhase1 p Δ fuel 0 xs M
    let τ₁ := out.1
    let τ₂ := out.2.1
    let xs' := out.2.2.1
    let M' := out.2.2.2
    IsFloat p τ₁ ∧ IsFloat p τ₂ ∧ (∀ x ∈ xs', IsFloat p x) ∧ xs'.length = n ∧
      τ₁ + τ₂ + xs'.sum = xs.sum ∧
      absSum xs' ≤ (1 / 2 : K) * (2 : K) ^ M' ∧
      ((2 : K) ^ (M' + (Δ : ℤ)) ≤ |τ₁| ∧ |τ₂| ≤ unitRoundoff p * |τ₁| ∨
        M' = M - (fuel : ℤ) * (Δ : ℤ) ∧ τ₂ = 0 ∧
          |xs.sum| < (3 / 2 : K) * (2 : K) ^ (M' + (Δ : ℤ))) := by
  cases fuel with
  | zero =>
    dsimp only [accSumPhase1]
    refine ⟨isFloat_zero p, isFloat_zero p, hxs_fl, hlen, by simp, habs, Or.inr ⟨by simp, rfl, ?_⟩⟩
    have hpd := passDrop_ge_one_of_four_n_u_le_one (K := K) hp hguard
    have h2M : (2 : K) ^ M ≤ (2 : K) ^ (M + (passDrop p n : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h1 := abs_sum_le_absSum xs
    linarith [two_zpow_pos (K := K) M]
  | succ k =>
    -- Use `accSumPhase1_spec` starting at `t = 0` — note at `fuel = 0` inside induction,
    -- `t` always satisfies `|t| < 2 ^ (M + Δ)` because Branch 1 requires `|t_new| < 2 ^ M_prev = 2 ^ (M + Δ)`!
    have hgen : ∀ (f : ℕ) (t : K) (ys : List K) (M_cur : ℤ) (S : K),
        IsFloat p t →
        (∃ z : ℤ, t = (z : K) * (2 : K) ^ (M_cur - (p : ℤ))) →
        |t| < (2 : K) ^ (M_cur + (passDrop p n : ℤ)) →
        (∀ x ∈ ys, IsFloat p x) → ys.length = n → t + ys.sum = S →
        absSum ys ≤ (1 / 2 : K) * (2 : K) ^ M_cur →
        let Δ := passDrop p n
        let out := accSumPhase1 p Δ f t ys M_cur
        IsFloat p out.1 ∧ IsFloat p out.2.1 ∧ (∀ x ∈ out.2.2.1, IsFloat p x) ∧
          out.2.2.1.length = n ∧ out.1 + out.2.1 + out.2.2.1.sum = S ∧
          absSum out.2.2.1 ≤ (1 / 2 : K) * (2 : K) ^ out.2.2.2 ∧
          ((2 : K) ^ (out.2.2.2 + (Δ : ℤ)) ≤ |out.1| ∧ |out.2.1| ≤ unitRoundoff p * |out.1| ∨
            out.2.2.2 = M_cur - (f : ℤ) * (Δ : ℤ) ∧ out.2.1 = 0 ∧
              |S| < (3 / 2 : K) * (2 : K) ^ (out.2.2.2 + (Δ : ℤ))) := by
      have hp1 : 1 ≤ p := by omega
      have hpd := passDrop_ge_one_of_four_n_u_le_one (K := K) hp hguard
      set Δ := passDrop p n
      have hΔ1 : 1 ≤ Δ := hpd.2
      have hn_clog : (n : K) ≤ (2 : K) ^ (Nat.clog 2 n : ℤ) := by
        rw [zpow_natCast]; exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
      intro f
      induction f with
      | zero =>
        intro t ys M_cur S ht_fl _ ht_lt hys_fl hyl hysum hyabs
        dsimp only [accSumPhase1]
        refine ⟨ht_fl, isFloat_zero p, hys_fl, hyl, by linarith, hyabs, Or.inr ⟨by simp, rfl, ?_⟩⟩
        have htri : |S| ≤ |t| + |ys.sum| := by rw [← hysum]; exact abs_add_le t ys.sum
        have hys_s := abs_sum_le_absSum ys
        have h2M : (2 : K) ^ M_cur ≤ (2 : K) ^ (M_cur + (Δ : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith
      | succ f' ih =>
        intro t ys M_cur S ht_fl ht_grid _ hys_fl hyl hysum hyabs
        have h2M_half : (1 / 2 : K) * (2 : K) ^ M_cur = (2 : K) ^ (M_cur - 1) := by
          have h12 : (1 / 2 : K) = (2 : K) ^ (-1 : ℤ) := by norm_num
          rw [h12, ← zpow_add₀ two_ne_zero]; congr 1; omega
        have hmax : ∀ x ∈ ys, |x| ≤ (2 : K) ^ (M_cur - 1) := fun x hx => by
          rw [← h2M_half]; exact le_trans (abs_mem_le_absSum hx) hyabs
        have hnu : (ys.length : K) * (2 : K) ^ (M_cur - (p : ℤ)) ≤ (1 / 4 : K) * (2 : K) ^ M_cur := by
          rw [hyl]
          have hsplit : (2 : K) ^ (M_cur - (p : ℤ)) = unitRoundoff p * (2 : K) ^ M_cur := by
            unfold unitRoundoff; rw [← zpow_add₀ two_ne_zero]; congr 1; omega
          rw [hsplit, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (two_zpow_pos M_cur))
        have hsum_le : absSum ys + (ys.length : K) * (2 : K) ^ (M_cur - (p : ℤ)) ≤ (2 : K) ^ M_cur := by
          linarith [two_zpow_pos (K := K) M_cur]
        have hev := extractVector_exact_spec hp M_cur hys_fl hmax hsum_le
        dsimp only at hev
        set τ := (extractVector p ((2 : K) ^ M_cur) ys).1
        set ys' := (extractVector p ((2 : K) ^ M_cur) ys).2
        have habs' : absSum ys' ≤ (1 / 2 : K) * (2 : K) ^ (M_cur - (Δ : ℤ)) := by
          have h1 : (ys.length : K) * (2 : K) ^ (M_cur - (p : ℤ)) ≤
              (1 / 2 : K) * (2 : K) ^ (M_cur - (Δ : ℤ)) := by
            rw [hyl]
            calc (n : K) * (2 : K) ^ (M_cur - (p : ℤ))
                ≤ (2 : K) ^ (Nat.clog 2 n : ℤ) * (2 : K) ^ (M_cur - (p : ℤ)) :=
                  mul_le_mul_of_nonneg_right hn_clog (le_of_lt (two_zpow_pos _))
              _ = (2 : K) ^ ((Nat.clog 2 n : ℤ) + (M_cur - (p : ℤ))) :=
                  (zpow_add₀ two_ne_zero _ _).symm
              _ = (1 / 2 : K) * (2 : K) ^ (M_cur - (Δ : ℤ)) := by
                  have h12 : (1 / 2 : K) = (2 : K) ^ (-1 : ℤ) := by norm_num
                  rw [h12, ← zpow_add₀ two_ne_zero]; congr 1
                  have : Nat.clog 2 n ≤ p - 2 := hpd.1
                  dsimp only [Δ, passDrop]; omega
          exact le_trans hev.2.2.2.2.2.1 h1
        dsimp only [accSumPhase1]
        split_ifs with hlt
        · have htτ_lt : |t + τ| < (2 : K) ^ M_cur := by
            by_contra hge
            push Not at hge
            linarith [le_abs_fl_of_isFloat hp1 (isFloat_zpow hp1 M_cur) hge]
          obtain ⟨kt, rfl⟩ := ht_grid
          obtain ⟨kτ, hkτ⟩ := hev.2.1
          have htτ_grid : (kt : K) * (2 : K) ^ (M_cur - (p : ℤ)) + τ =
              ((kt + kτ : ℤ) : K) * (2 : K) ^ (M_cur - (p : ℤ)) := by
            rw [hkτ]; push_cast; ring
          have htτ_fl : IsFloat p ((kt : K) * (2 : K) ^ (M_cur - (p : ℤ)) + τ) := by
            rw [htτ_grid]
            apply isFloat_of_abs_le_two_pow hp1
            have h2M : (2 : K) ^ M_cur = ((2 : ℤ) ^ p : K) * (2 : K) ^ (M_cur - (p : ℤ)) := by
              push_cast; rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
            rw [htτ_grid, abs_mul, abs_of_pos (two_zpow_pos (K := K) (M_cur - (p : ℤ))),
              ← Int.cast_abs, h2M] at htτ_lt
            have h1 : (((|kt + kτ| : ℤ)) : K) < ((2 : ℤ) ^ p : K) :=
              lt_of_mul_lt_mul_right htτ_lt (le_of_lt (two_zpow_pos (M_cur - (p : ℤ))))
            exact le_of_lt (by exact_mod_cast h1)
          have hfl_exact : fl p ((kt : K) * (2 : K) ^ (M_cur - (p : ℤ)) + τ) =
              (kt : K) * (2 : K) ^ (M_cur - (p : ℤ)) + τ := fl_eq_self hp1 htτ_fl
          have hgrid_next : ∃ k' : ℤ, fl p ((kt : K) * (2 : K) ^ (M_cur - (p : ℤ)) + τ) =
              (k' : K) * (2 : K) ^ (M_cur - (Δ : ℤ) - (p : ℤ)) := by
            rw [hfl_exact, htτ_grid]
            refine ⟨(kt + kτ) * (2 : ℤ) ^ Δ, ?_⟩
            push_cast; rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 2; omega
          have hlt_next : |fl p ((kt : K) * (2 : K) ^ (M_cur - (p : ℤ)) + τ)| <
              (2 : K) ^ (M_cur - (Δ : ℤ) + (Δ : ℤ)) := by
            simpa [sub_add_cancel] using hlt
          have hih := ih (fl p ((kt : K) * (2 : K) ^ (M_cur - (p : ℤ)) + τ)) ys' (M_cur - (Δ : ℤ)) S
            (by rw [hfl_exact]; exact htτ_fl) hgrid_next hlt_next (fun x hx => (hev.2.2.1 x hx).1)
            (hev.2.2.2.1.trans hyl) (by rw [hfl_exact]; linarith [hev.2.2.2.2.1]) habs'
          refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1, ?_⟩
          rcases hih.2.2.2.2.2.2 with hstop | hexh
          · exact Or.inl hstop
          · exact Or.inr ⟨by rw [hexh.1]; push_cast; ring, hexh.2.1, hexh.2.2⟩
        · push Not at hlt
          have hts := twoSum_exact hp1 ht_fl hev.1
          dsimp only at hts
          set τ₁ := (twoSum p t τ).1
          set τ₂ := (twoSum p t τ).2
          have hτ₁_eq : τ₁ = fl p (t + τ) := hts.1
          have hτ₂_le : |τ₂| ≤ unitRoundoff p * |τ₁| := by
            have hne_s : t + τ ≠ 0 := by
              intro h0; rw [h0, fl_zero, abs_zero] at hlt; linarith [two_zpow_pos (K := K) M_cur]
            have hlog_le : (2 : K) ^ Int.log 2 |t + τ| ≤ |τ₁| := by
              rw [hτ₁_eq]
              exact le_abs_fl_of_isFloat hp1 (isFloat_zpow hp1 _)
                (Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.mpr hne_s))
            have hlog_τ₁ : Int.log 2 |t + τ| ≤ Int.log 2 |τ₁| :=
              (Int.zpow_le_iff_le_log (b := 2) (by norm_num)
                (lt_of_lt_of_le (two_zpow_pos _) hlog_le)).mp hlog_le
            have h1 : |τ₂| ≤ (1 / 2 : K) * (2 : K) ^ ulpExp p τ₁ := by
              have h2 : |τ₂| = |fl p (t + τ) - (t + τ)| := by
                rw [show τ₂ = (t + τ) - fl p (t + τ) by linarith [hts.2.1, hτ₁_eq], abs_sub_comm]
              have h3 := abs_fl_sub_le_half_ulp p (t + τ)
              have h4 : (2 : K) ^ ulpExp p (t + τ) ≤ (2 : K) ^ ulpExp p τ₁ :=
                zpow_le_zpow_right₀ (by norm_num) (by unfold ulpExp; omega)
              rw [h2]; linarith
            have hτ₁_ne : τ₁ ≠ 0 := by
              intro h0
              have hlt' : (2 : K) ^ M_cur ≤ |τ₁| := hτ₁_eq ▸ hlt
              rw [h0, abs_zero] at hlt'
              linarith [two_zpow_pos (K := K) M_cur]
            have hlog : (2 : K) ^ Int.log 2 |τ₁| ≤ |τ₁| :=
              Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.mpr hτ₁_ne)
            have hhalf : (1 / 2 : K) * (2 : K) ^ ulpExp p τ₁ =
                unitRoundoff p * (2 : K) ^ Int.log 2 |τ₁| := by
              unfold ulpExp unitRoundoff
              have h12 : (1 / 2 : K) = (2 : K) ^ (-1 : ℤ) := by norm_num
              rw [h12, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 1; omega
            calc |τ₂| ≤ (1 / 2 : K) * (2 : K) ^ ulpExp p τ₁ := h1
              _ = unitRoundoff p * (2 : K) ^ Int.log 2 |τ₁| := hhalf
              _ ≤ unitRoundoff p * |τ₁| :=
                mul_le_mul_of_nonneg_left hlog (le_of_lt (two_zpow_pos _))
          have hM_eq : M_cur - (Δ : ℤ) + (Δ : ℤ) = M_cur := by omega
          have hτ₁_ge : (2 : K) ^ (M_cur - (Δ : ℤ) + (Δ : ℤ)) ≤ |τ₁| := by
            rw [hM_eq, hτ₁_eq]; exact hlt
          exact ⟨hts.2.2.1, hts.2.2.2.1, fun x hx => (hev.2.2.1 x hx).1, hev.2.2.2.1.trans hyl,
            by linarith [hts.2.1, hev.2.2.2.2.1], habs', Or.inl ⟨hτ₁_ge, hτ₂_le⟩⟩
    exact hgen (k + 1) 0 xs M xs.sum (isFloat_zero p) ⟨0, by simp⟩
      (by rw [abs_zero]; exact two_zpow_pos _) hxs_fl hlen (zero_add _) habs

/-- Helper: `accSumPhase2` invariant tracking the `O(u ^ 2)` discarded error across `r` passes. -/
private theorem accSumPhase2_spec {p : ℕ} (hp : 11 ≤ p) {n : ℕ}
    (hguard : (4 : K) * (n : K) * unitRoundoff p ≤ 1)
    (r : ℕ) (hi lo : K) (xs : List K) (M : ℤ) (S T : K)
    (hT_pos : 0 < T)
    (hr_small : (80 : K) * (r : K) * unitRoundoff p ≤ 1)
    (hS_hi : |S| ≤ (11 / 8 : K) * T)
    (hhi_fl : IsFloat p hi) (hlo_fl : IsFloat p lo)
    (hxs_fl : ∀ x ∈ xs, IsFloat p x) (hlen : xs.length = n)
    (hlo_le : |lo| ≤ unitRoundoff p * |hi|)
    (hM_le : (2 : K) ^ M ≤ (1 / 2 : K) * T)
    (habs : absSum xs ≤ (1 / 2 : K) * (2 : K) ^ M)
    (herr_in : |(hi + lo + xs.sum) - S| ≤ (1 / 16 : K) * unitRoundoff p * T -
      (5 : K) * (r : K) * (unitRoundoff p) ^ 2 * T) :
    let Δ := passDrop p n
    let out := accSumPhase2 p Δ r hi lo xs M
    IsFloat p out.1 ∧ IsFloat p out.2.1 ∧
      absSum out.2.2.1 ≤ (1 / 2 : K) * (2 : K) ^ (M - (r : ℤ) * (Δ : ℤ)) ∧
      |(out.1 + out.2.1 + out.2.2.1.sum) - S| ≤ (1 / 16 : K) * unitRoundoff p * T := by
  have hp1 : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have hpd := passDrop_ge_one_of_four_n_u_le_one (K := K) hp2 hguard
  set Δ := passDrop p n
  have hΔ1 : 1 ≤ Δ := hpd.2
  have hn_clog : (n : K) ≤ (2 : K) ^ (Nat.clog 2 n : ℤ) := by
    rw [zpow_natCast]; exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hu_pos : (0 : K) < unitRoundoff p := two_zpow_pos _
  have hu_le : unitRoundoff (K := K) p ≤ (1 / 32 : K) := by
    unfold unitRoundoff
    calc (2 : K) ^ (-(p : ℤ)) ≤ (2 : K) ^ (-5 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = (1 / 32 : K) := by norm_num
  induction r generalizing hi lo xs M with
  | zero =>
    dsimp only [accSumPhase2]
    refine ⟨hhi_fl, hlo_fl, by simpa using habs, ?_⟩
    simpa using herr_in
  | succ r' ih =>
    -- Bound `|hi| ≤ 2 * T`.
    have hhi_le : |hi| ≤ 2 * T := by
      have hxs_s : |xs.sum| ≤ absSum xs := abs_sum_le_absSum xs
      have hE_le : |(hi + lo + xs.sum) - S| ≤ (1 / 16 : K) * unitRoundoff p * T := by
        have hnonneg : (0 : K) ≤ (5 : K) * ((r' + 1 : ℕ) : K) * (unitRoundoff p) ^ 2 * T := by
          positivity
        linarith
      have htri : |hi| ≤ |S| + |(hi + lo + xs.sum) - S| + |lo| + |xs.sum| := by
        have h1 : hi = S + ((hi + lo + xs.sum) - S) + (-lo) + (-xs.sum) := by ring
        have h2 := abs_add_le (S + ((hi + lo + xs.sum) - S) + (-lo)) (-xs.sum)
        have h3 := abs_add_le (S + ((hi + lo + xs.sum) - S)) (-lo)
        have h4 := abs_add_le S ((hi + lo + xs.sum) - S)
        rw [abs_neg] at h2 h3
        have h5 : |hi| = |S + ((hi + lo + xs.sum) - S) + (-lo) + (-xs.sum)| := congrArg abs h1
        linarith
      have hxs_T : |xs.sum| ≤ (1 / 4 : K) * T := by linarith
      have hlo_32 : |lo| ≤ (1 / 32 : K) * |hi| :=
        le_trans hlo_le (mul_le_mul_of_nonneg_right hu_le (abs_nonneg hi))
      have hE_T : |(hi + lo + xs.sum) - S| ≤ (1 / 512 : K) * T := by
        have hmul := mul_le_mul_of_nonneg_right hu_le (le_of_lt hT_pos)
        linarith
      linarith
    -- Execute `extractVector p (2 ^ M) xs`.
    have h2M_half : (1 / 2 : K) * (2 : K) ^ M = (2 : K) ^ (M - 1) := by
      have h12 : (1 / 2 : K) = (2 : K) ^ (-1 : ℤ) := by norm_num
      rw [h12, ← zpow_add₀ two_ne_zero]; congr 1; omega
    have hmax : ∀ x ∈ xs, |x| ≤ (2 : K) ^ (M - 1) := fun x hx => by
      rw [← h2M_half]; exact le_trans (abs_mem_le_absSum hx) habs
    have hnu : (xs.length : K) * (2 : K) ^ (M - (p : ℤ)) ≤ (1 / 4 : K) * (2 : K) ^ M := by
      rw [hlen]
      have hsplit : (2 : K) ^ (M - (p : ℤ)) = unitRoundoff p * (2 : K) ^ M := by
        unfold unitRoundoff; rw [← zpow_add₀ two_ne_zero]; congr 1; omega
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (two_zpow_pos M))
    have hsum_le : absSum xs + (xs.length : K) * (2 : K) ^ (M - (p : ℤ)) ≤ (2 : K) ^ M := by
      linarith [two_zpow_pos (K := K) M]
    have hev := extractVector_exact_spec hp2 M hxs_fl hmax hsum_le
    dsimp only at hev
    set τ := (extractVector p ((2 : K) ^ M) xs).1
    set xs' := (extractVector p ((2 : K) ^ M) xs).2
    have hτ_le : |τ| ≤ (3 / 8 : K) * T := by linarith [hev.2.2.2.2.2.2]
    -- Perform the three `twoSum` transforms.
    have hts1 := twoSum_exact hp1 hhi_fl hev.1
    dsimp only at hts1
    set hi1 := (twoSum p hi τ).1
    set e1 := (twoSum p hi τ).2
    have hts2 := twoSum_exact hp1 hlo_fl hts1.2.2.2.1
    dsimp only at hts2
    set lo1 := (twoSum p lo e1).1
    set e2 := (twoSum p lo e1).2
    have hts3 := twoSum_exact hp1 hts1.2.2.1 hts2.2.2.1
    dsimp only at hts3
    set hi' := (twoSum p hi1 lo1).1
    set lo' := (twoSum p hi1 lo1).2
    -- Bound `|e1| ≤ 3 * u * T`, `|lo + e1| ≤ 5 * u * T`, `|e2| ≤ 5 * u ^ 2 * T`.
    have he1_le : |e1| ≤ 3 * unitRoundoff p * T := by
      have h1 : |e1| = |fl p (hi + τ) - (hi + τ)| := by
        rw [show e1 = (hi + τ) - fl p (hi + τ) by linarith [hts1.1, hts1.2.1], abs_sub_comm]
      have h2 := abs_fl_sub_le p (hi + τ)
      have h3 : |hi + τ| ≤ (3 : K) * T := by linarith [abs_add_le hi τ]
      have h4 : unitRoundoff p * |hi + τ| ≤ unitRoundoff p * (3 * T) :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt hu_pos)
      rw [h1]; linarith
    have he2_le : |e2| ≤ 5 * (unitRoundoff p) ^ 2 * T := by
      have h1 : |e2| = |fl p (lo + e1) - (lo + e1)| := by
        rw [show e2 = (lo + e1) - fl p (lo + e1) by linarith [hts2.1, hts2.2.1], abs_sub_comm]
      have h2 := abs_fl_sub_le p (lo + e1)
      have hlo_T : |lo| ≤ 2 * unitRoundoff p * T := by
        have hmul := mul_le_mul_of_nonneg_left hhi_le (le_of_lt hu_pos)
        linarith
      have h3 : |lo + e1| ≤ 5 * unitRoundoff p * T := by linarith [abs_add_le lo e1]
      have h4 : unitRoundoff p * |lo + e1| ≤ unitRoundoff p * (5 * unitRoundoff p * T) :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt hu_pos)
      have h5 : unitRoundoff p * (5 * unitRoundoff p * T) = 5 * (unitRoundoff p) ^ 2 * T := by ring
      rw [h1]; linarith
    -- Bound `|lo'| ≤ unitRoundoff p * |hi'|`.
    have hlo'_le : |lo'| ≤ unitRoundoff p * |hi'| := by
      by_cases hsum0 : hi1 + lo1 = 0
      · have hhi'0 : hi' = 0 := by rw [hts3.1, hsum0, fl_zero]
        have hlo'0 : lo' = 0 := by linarith [hts3.2.1]
        rw [hhi'0, hlo'0, abs_zero, mul_zero]
      · have hlog_le : (2 : K) ^ Int.log 2 |hi1 + lo1| ≤ |hi'| := by
          rw [hts3.1]
          exact le_abs_fl_of_isFloat hp1 (isFloat_zpow hp1 _)
            (Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.mpr hsum0))
        have hhi'_pos : 0 < |hi'| := lt_of_lt_of_le (two_zpow_pos _) hlog_le
        have hlog_hi' : Int.log 2 |hi1 + lo1| ≤ Int.log 2 |hi'| :=
          (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hhi'_pos).mp hlog_le
        have h1 : |lo'| ≤ (1 / 2 : K) * (2 : K) ^ ulpExp p hi' := by
          have h2 : |lo'| = |fl p (hi1 + lo1) - (hi1 + lo1)| := by
            rw [show lo' = (hi1 + lo1) - fl p (hi1 + lo1) by linarith [hts3.1, hts3.2.1], abs_sub_comm]
          have h3 := abs_fl_sub_le_half_ulp p (hi1 + lo1)
          have h4 : (2 : K) ^ ulpExp p (hi1 + lo1) ≤ (2 : K) ^ ulpExp p hi' :=
            zpow_le_zpow_right₀ (by norm_num) (by unfold ulpExp; omega)
          rw [h2]; linarith
        have hlog : (2 : K) ^ Int.log 2 |hi'| ≤ |hi'| :=
          Int.zpow_log_le_self (b := 2) (by norm_num) hhi'_pos
        have hhalf : (1 / 2 : K) * (2 : K) ^ ulpExp p hi' =
            unitRoundoff p * (2 : K) ^ Int.log 2 |hi'| := by
          unfold ulpExp unitRoundoff
          have h12 : (1 / 2 : K) = (2 : K) ^ (-1 : ℤ) := by norm_num
          rw [h12, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 1; omega
        calc |lo'| ≤ (1 / 2 : K) * (2 : K) ^ ulpExp p hi' := h1
          _ = unitRoundoff p * (2 : K) ^ Int.log 2 |hi'| := hhalf
          _ ≤ unitRoundoff p * |hi'| := mul_le_mul_of_nonneg_left hlog (le_of_lt hu_pos)
    -- Contracted bound on `xs'`.
    have habs' : absSum xs' ≤ (1 / 2 : K) * (2 : K) ^ (M - (Δ : ℤ)) := by
      have h1 : (xs.length : K) * (2 : K) ^ (M - (p : ℤ)) ≤
          (1 / 2 : K) * (2 : K) ^ (M - (Δ : ℤ)) := by
        rw [hlen]
        calc (n : K) * (2 : K) ^ (M - (p : ℤ))
            ≤ (2 : K) ^ (Nat.clog 2 n : ℤ) * (2 : K) ^ (M - (p : ℤ)) :=
              mul_le_mul_of_nonneg_right hn_clog (le_of_lt (two_zpow_pos _))
          _ = (2 : K) ^ ((Nat.clog 2 n : ℤ) + (M - (p : ℤ))) := (zpow_add₀ two_ne_zero _ _).symm
          _ = (1 / 2 : K) * (2 : K) ^ (M - (Δ : ℤ)) := by
              have h12 : (1 / 2 : K) = (2 : K) ^ (-1 : ℤ) := by norm_num
              rw [h12, ← zpow_add₀ two_ne_zero]; congr 1
              have : Nat.clog 2 n ≤ p - 2 := hpd.1
              dsimp only [Δ, passDrop]; omega
      exact le_trans hev.2.2.2.2.2.1 h1
    -- Exact identity: `(hi' + lo' + xs'.sum) - S = ((hi + lo + xs.sum) - S) - e2`.
    have hdiff_eq : (hi' + lo' + xs'.sum) - S = ((hi + lo + xs.sum) - S) - e2 := by
      linarith [hts1.2.1, hts2.2.1, hts3.2.1, hev.2.2.2.2.1]
    have herr_next : |(hi' + lo' + xs'.sum) - S| ≤
        (1 / 16 : K) * unitRoundoff p * T - (5 : K) * (r' : K) * (unitRoundoff p) ^ 2 * T := by
      rw [hdiff_eq]
      have htri := abs_sub ((hi + lo + xs.sum) - S) e2
      have hcast : ((r' + 1 : ℕ) : K) = (r' : K) + 1 := by push_cast; ring
      rw [hcast] at herr_in
      linarith
    have hM'_le : (2 : K) ^ (M - (Δ : ℤ)) ≤ (1 / 2 : K) * T :=
      le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) hM_le
    have hr'_small : (80 : K) * (r' : K) * unitRoundoff p ≤ 1 := by
      have hcast : ((r' + 1 : ℕ) : K) = (r' : K) + 1 := by push_cast; ring
      rw [hcast] at hr_small; linarith [hu_pos]
    dsimp only [accSumPhase2]
    have hih := ih hi' lo' xs' (M - (Δ : ℤ)) hr'_small hts3.2.2.1 hts3.2.2.2.1
      (fun x hx => (hev.2.2.1 x hx).1) (hev.2.2.2.1.trans hlen) hlo'_le hM'_le habs' herr_next
    dsimp only at hih ⊢
    have hexp : M - (Δ : ℤ) - (r' : ℤ) * (Δ : ℤ) = M - ((r' + 1 : ℕ) : ℤ) * (Δ : ℤ) := by
      push_cast; ring
    rw [hexp] at hih
    exact hih

/-- **General `AccSum` Faithful Rounding Theorem under `4nu ≤ 1`
(`accSum_faithful_of_four_n_u_le_one`):**
For any precision `p ≥ 11`, any vector `xs` of `p`-bit floats satisfying `4 * xs.length * u ≤ 1`
with nonzero sum `xs.sum ≠ 0`, and any Phase-1/Phase-2 pass counts `k₁, r` satisfying:
- Phase-1 signal condition: `(3 / 2) * 2 ^ (Int.log 2 (absSum xs) + 2 - (k₁ - 1) * Δ) ≤ |xs.sum|`
  (always satisfied for `k₁ ≥ (Int.log 2 (absSum xs) - Int.log 2 |xs.sum| + 4) / Δ + 1`),
- Phase-2 contraction condition: `p + 4 ≤ r * Δ` and `80 * r * u ≤ 1`
  (always satisfied for `r = p + 4` since `Δ ≥ 1` and `80 * (p + 4) ≤ 2 ^ p` for all `p ≥ 11`),
`accSum p k₁ r xs` is a **faithfully rounded** `p`-bit float approximating `xs.sum`. -/
theorem accSum_faithful_of_four_n_u_le_one {p k₁ r : ℕ} (hp : 11 ≤ p) {xs : List K}
    (hxs : ∀ x ∈ xs, IsFloat p x)
    (hguard : (4 : K) * (xs.length : K) * unitRoundoff p ≤ 1)
    (hsum_ne : xs.sum ≠ 0)
    (hk₁ : (3 / 2 : K) * (2 : K) ^ (Int.log 2 (absSum xs) + 2 -
      ((k₁ : ℤ) - 1) * (passDrop p xs.length : ℤ)) ≤ |xs.sum|)
    (hr_drop : p + 4 ≤ r * passDrop p xs.length)
    (hr_small : (80 : K) * (r : K) * unitRoundoff p ≤ 1) :
    IsFaithful p xs.sum (accSum p k₁ r xs) := by
  have hp1 : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have habs_pos : 0 < absSum xs :=
    lt_of_lt_of_le (abs_pos.mpr hsum_ne) (abs_sum_le_absSum xs)
  have habs_ne : absSum xs ≠ 0 := ne_of_gt habs_pos
  unfold accSum
  simp only [habs_ne, ↓reduceIte]
  set Δ := passDrop p xs.length
  set M₀ := Int.log 2 (absSum xs) + 2
  have hpd := passDrop_ge_one_of_four_n_u_le_one (K := K) hp2 hguard
  have hΔ1 : 1 ≤ Δ := hpd.2
  have habs0 : absSum xs ≤ (1 / 2 : K) * (2 : K) ^ M₀ := by
    have hlt := Int.lt_zpow_succ_log_self (b := 2) (by norm_num : (1 : ℕ) < 2) (absSum xs)
    have h12 : (1 / 2 : K) * (2 : K) ^ M₀ = (2 : K) ^ (Int.log 2 (absSum xs) + 1) := by
      have : (1 / 2 : K) = (2 : K) ^ (-1 : ℤ) := by norm_num
      rw [this, ← zpow_add₀ two_ne_zero]; congr 1; omega
    rw [h12]; exact le_of_lt hlt
  have hp1_spec := accSumPhase1_from_zero hp2 hguard k₁ xs M₀ hxs rfl habs0
  dsimp only at hp1_spec
  set out1 := accSumPhase1 p Δ k₁ 0 xs M₀
  set τ₁ := out1.1
  set τ₂ := out1.2.1
  set xs₁ := out1.2.2.1
  set M₁ := out1.2.2.2
  -- Phase 1 cannot exhaust fuel because of `hk₁`.
  have hstop : (2 : K) ^ (M₁ + (Δ : ℤ)) ≤ |τ₁| ∧ |τ₂| ≤ unitRoundoff p * |τ₁| := by
    rcases hp1_spec.2.2.2.2.2.2 with h | ⟨hM₁, _, hS_lt⟩
    · exact h
    · exfalso
      have heq : M₁ + (Δ : ℤ) = M₀ - ((k₁ : ℤ) - 1) * (Δ : ℤ) := by rw [hM₁]; ring
      rw [heq] at hS_lt
      linarith
  have hτ₁_pos : 0 < |τ₁| := lt_of_lt_of_le (two_zpow_pos _) hstop.1
  have hu_le : unitRoundoff (K := K) p ≤ (1 / 8 : K) := by
    unfold unitRoundoff
    calc (2 : K) ^ (-(p : ℤ)) ≤ (2 : K) ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = (1 / 8 : K) := by norm_num
  have h2M₁_le : (2 : K) ^ M₁ ≤ (1 / 2 : K) * |τ₁| := by
    have h1 : (2 : K) ^ M₁ ≤ (1 / 2 : K) * (2 : K) ^ (M₁ + (Δ : ℤ)) := by
      have h12 : (1 / 2 : K) = (2 : K) ^ (-1 : ℤ) := by norm_num
      rw [h12, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [hstop.1]
  have hxs₁_le : |xs₁.sum| ≤ (1 / 4 : K) * |τ₁| := by
    have h1 := abs_sum_le_absSum xs₁
    linarith [hp1_spec.2.2.2.2.2.1]
  have hS_lo : (5 / 8 : K) * |τ₁| ≤ |xs.sum| := by
    have h1 : |τ₁| - |τ₂ + xs₁.sum| ≤ |τ₁ + (τ₂ + xs₁.sum)| := by
      have h := abs_add_le (τ₁ + (τ₂ + xs₁.sum)) (-(τ₂ + xs₁.sum))
      rw [add_neg_cancel_right, abs_neg] at h
      linarith
    have h2 : |τ₂ + xs₁.sum| ≤ |τ₂| + |xs₁.sum| := abs_add_le τ₂ xs₁.sum
    have h3 : τ₁ + (τ₂ + xs₁.sum) = xs.sum := by linarith [hp1_spec.2.2.2.2.1]
    rw [h3] at h1
    have hτ₂_8 : |τ₂| ≤ (1 / 8 : K) * |τ₁| :=
      le_trans hstop.2 (mul_le_mul_of_nonneg_right hu_le (le_of_lt hτ₁_pos))
    linarith
  have hS_hi : |xs.sum| ≤ (11 / 8 : K) * |τ₁| := by
    have h1 : |xs.sum| ≤ |τ₁| + |τ₂| + |xs₁.sum| := by
      rw [← hp1_spec.2.2.2.2.1]
      linarith [abs_add_le (τ₁ + τ₂) xs₁.sum, abs_add_le τ₁ τ₂]
    have hτ₂_8 : |τ₂| ≤ (1 / 8 : K) * |τ₁| :=
      le_trans hstop.2 (mul_le_mul_of_nonneg_right hu_le (le_of_lt hτ₁_pos))
    linarith
  have herr_in : |(τ₁ + τ₂ + xs₁.sum) - xs.sum| ≤
      (1 / 16 : K) * unitRoundoff p * |τ₁| - (5 : K) * (r : K) * (unitRoundoff p) ^ 2 * |τ₁| := by
    rw [hp1_spec.2.2.2.2.1, sub_self, abs_zero]
    have hu_pos : (0 : K) < unitRoundoff p := two_zpow_pos _
    have h1 : (5 : K) * (r : K) * (unitRoundoff p) ^ 2 ≤ (1 / 16 : K) * unitRoundoff p := by
      have hmul := mul_le_mul_of_nonneg_right hr_small (le_of_lt hu_pos)
      have hsq : (80 : K) * (r : K) * unitRoundoff p * unitRoundoff p =
          16 * ((5 : K) * (r : K) * (unitRoundoff p) ^ 2) := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hτ₁_pos)
    linarith
  have hp2_spec := accSumPhase2_spec hp hguard r τ₁ τ₂ xs₁ M₁ xs.sum |τ₁| hτ₁_pos hr_small
    hS_hi hp1_spec.1 hp1_spec.2.1 hp1_spec.2.2.1 hp1_spec.2.2.2.1 hstop.2 h2M₁_le
    hp1_spec.2.2.2.2.2.1 herr_in
  dsimp only at hp2_spec
  set out2 := accSumPhase2 p Δ r τ₁ τ₂ xs₁ M₁
  set hi := out2.1
  set lo := out2.2.1
  set xs₂ := out2.2.2.1
  -- Bound `|(hi + lo) - xs.sum| < (1 / 4) * u * |xs.sum|`.
  have hxs₂_le : |xs₂.sum| ≤ (1 / 64 : K) * unitRoundoff p * |τ₁| := by
    have h1 := abs_sum_le_absSum xs₂
    have h2 : (2 : K) ^ (M₁ - (r : ℤ) * (Δ : ℤ)) ≤ (1 / 32 : K) * unitRoundoff p * |τ₁| := by
      have hsplit : (2 : K) ^ (M₁ - (r : ℤ) * (Δ : ℤ)) =
          (2 : K) ^ (-(r : ℤ) * (Δ : ℤ)) * (2 : K) ^ M₁ := by
        rw [← zpow_add₀ two_ne_zero]; congr 1; ring
      rw [hsplit]
      have hdrop : (2 : K) ^ (-(r : ℤ) * (Δ : ℤ)) ≤ (1 / 16 : K) * unitRoundoff p := by
        unfold unitRoundoff
        have h16 : (1 / 16 : K) = (2 : K) ^ (-4 : ℤ) := by norm_num
        rw [h16, ← zpow_add₀ two_ne_zero]
        apply zpow_le_zpow_right₀ (by norm_num)
        have : ((p + 4 : ℕ) : ℤ) ≤ ((r * Δ : ℕ) : ℤ) := by exact_mod_cast hr_drop
        push_cast at this; linarith
      calc (2 : K) ^ (-(r : ℤ) * (Δ : ℤ)) * (2 : K) ^ M₁
          ≤ ((1 / 16 : K) * unitRoundoff p) * ((1 / 2 : K) * |τ₁|) :=
            mul_le_mul hdrop h2M₁_le (le_of_lt (two_zpow_pos _))
              (mul_nonneg (by norm_num) (le_of_lt (two_zpow_pos _)))
        _ = (1 / 32 : K) * unitRoundoff p * |τ₁| := by ring
    linarith [hp2_spec.2.2.1]
  set δ := (hi + lo) - xs.sum
  have hδ_le : |δ| ≤ (5 / 64 : K) * unitRoundoff p * |τ₁| := by
    have hsplit : δ = ((hi + lo + xs₂.sum) - xs.sum) - xs₂.sum := by dsimp only [δ]; ring
    rw [hsplit]
    have htri := abs_sub ((hi + lo + xs₂.sum) - xs.sum) xs₂.sum
    linarith [hp2_spec.2.2.2]
  have hδ_lt : |δ| < (1 / 4 : K) * unitRoundoff p * |xs.sum| := by
    have hu_pos : (0 : K) < unitRoundoff p := two_zpow_pos _
    have h1 : (5 / 64 : K) * unitRoundoff p * |τ₁| ≤ (1 / 8 : K) * unitRoundoff p * |xs.sum| := by
      nlinarith
    have h2 : (0 : K) < unitRoundoff p * |xs.sum| := mul_pos hu_pos (abs_pos.mpr hsum_ne)
    linarith
  have hadd_eq : hi + lo = xs.sum + δ := by dsimp only [δ]; ring
  rw [hadd_eq]
  exact isFaithful_fl_add_of_abs_lt_quarter_u hp1 hsum_ne hδ_lt

/-- Explicit arithmetic bound: `80 * (p + 4) ≤ 2 ^ p` for every precision `p ≥ 11`. -/
theorem eighty_mul_p_add_four_le_two_pow {p : ℕ} (hp : 11 ≤ p) : 80 * (p + 4) ≤ 2 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- **General `4nu ≤ 1` Existence & Explicit Pass-Count Corollary:**
For every `p ≥ 11` and every vector `xs` of `p`-bit floats with `4 * xs.length * u ≤ 1`,
`accSum p k₁ (p + 4) xs` is faithfully rounded to `xs.sum` whenever `xs.sum = 0` (if `absSum = 0`)
or `k₁ ≥ (Int.log 2 (absSum xs) - Int.log 2 |xs.sum|).toNat + 5`. -/
theorem accSum_general_four_n_u_faithful {p : ℕ} (hp : 11 ≤ p) {xs : List K}
    (hxs : ∀ x ∈ xs, IsFloat p x)
    (hguard : (4 : K) * (xs.length : K) * unitRoundoff p ≤ 1)
    (hsum_ne : xs.sum ≠ 0) :
    let k₁ := (Int.log 2 (absSum xs) - Int.log 2 |xs.sum|).toNat + 5
    IsFaithful p xs.sum (accSum p k₁ (p + 4) xs) := by
  have hp2 : 2 ≤ p := by omega
  have hΔ1 : 1 ≤ passDrop p xs.length :=
    (passDrop_ge_one_of_four_n_u_le_one (K := K) hp2 hguard).2
  set k₁ := (Int.log 2 (absSum xs) - Int.log 2 |xs.sum|).toNat + 5
  apply accSum_faithful_of_four_n_u_le_one hp hxs hguard hsum_ne
  · have hlog_s : (2 : K) ^ Int.log 2 |xs.sum| ≤ |xs.sum| :=
      Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.mpr hsum_ne)
    have hexp : Int.log 2 (absSum xs) + 2 - ((k₁ : ℤ) - 1) * (passDrop p xs.length : ℤ) ≤
        Int.log 2 |xs.sum| - 1 := by
      have hk1_ge : (Int.log 2 (absSum xs) - Int.log 2 |xs.sum|) + 4 ≤ (k₁ : ℤ) - 1 := by
        dsimp only [k₁]; omega
      have hmul : ((k₁ : ℤ) - 1) * (1 : ℤ) ≤ ((k₁ : ℤ) - 1) * (passDrop p xs.length : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hΔ1) (by dsimp only [k₁]; omega)
      omega
    have hpow : (2 : K) ^ (Int.log 2 (absSum xs) + 2 - ((k₁ : ℤ) - 1) * (passDrop p xs.length : ℤ)) ≤
        (1 / 2 : K) * (2 : K) ^ Int.log 2 |xs.sum| := by
      have h12 : (1 / 2 : K) = (2 : K) ^ (-1 : ℤ) := by norm_num
      rw [h12, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [two_zpow_pos (K := K) (Int.log 2 |xs.sum|)]
  · calc p + 4 = (p + 4) * 1 := (Nat.mul_one _).symm
      _ ≤ (p + 4) * passDrop p xs.length := Nat.mul_le_mul_left _ hΔ1
  · have h80 : ((80 * (p + 4) : ℕ) : K) ≤ ((2 ^ p : ℕ) : K) := by
      exact_mod_cast eighty_mul_p_add_four_le_two_pow hp
    have hu : unitRoundoff (K := K) p = ((2 ^ p : ℕ) : K)⁻¹ := by
      unfold unitRoundoff; rw [zpow_neg, zpow_natCast]; push_cast; rfl
    rw [hu]
    have hpos : (0 : K) < ((2 ^ p : ℕ) : K) := by positivity
    rw [← div_eq_mul_inv, div_le_one hpos]
    push_cast at h80 ⊢; linarith

/-- **Constant-Pass `O(1)` `AccSum` Theorem under `2n ≤ u^{-1/2}`
(`accSum_const_pass_of_two_n_le_inv_sqrt_u`):**
Under the Rump–Ogita–Oishi '08/'09 `O(1)`-pass guard `4 * n ^ 2 * u ≤ 1` (equivalently
`2n ≤ u^{-1/2}`), for **every** precision `p ≥ 11` and **every** well-conditioned vector `xs`
(`absSum xs ≤ 4 * |xs.sum|`, e.g. any same-sign or condition-`≤ 4` sum), **`accSum p 2 4 xs`**
uses strictly **constant `2 + 4 = 6` passes** (independent of both `p` and `n`) and produces a
faithfully rounded `p`-bit float `IsFaithful p xs.sum (accSum p 2 4 xs)`. -/
theorem accSum_const_pass_of_two_n_le_inv_sqrt_u {p : ℕ} (hp : 11 ≤ p) {xs : List K}
    (hxs : ∀ x ∈ xs, IsFloat p x)
    (hguard2 : (4 : K) * (xs.length : K) ^ 2 * unitRoundoff p ≤ 1)
    (hsum_ne : xs.sum ≠ 0)
    (hcond : absSum xs ≤ 4 * |xs.sum|) :
    IsFaithful p xs.sum (accSum p 2 4 xs) := by
  have hp2 : 2 ≤ p := by omega
  have hguard1 : (4 : K) * (xs.length : K) * unitRoundoff p ≤ 1 := by
    rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
    · rw [h0]; simp
    · have hn1 : (1 : K) ≤ (xs.length : K) := by exact_mod_cast hpos
      have hu_pos : (0 : K) < unitRoundoff p := two_zpow_pos _
      have hsq : (xs.length : K) ≤ (xs.length : K) ^ 2 := by nlinarith
      nlinarith
  have hpd := passDrop_ge_half_of_two_n_le_inv_sqrt_u (K := K) hp2 hguard2
  have hΔ_ge : p - p / 2 - 1 ≤ passDrop p xs.length := hpd.2
  have hΔ5 : 5 ≤ passDrop p xs.length := by omega
  apply accSum_faithful_of_four_n_u_le_one hp hxs hguard1 hsum_ne
  · have hlog_s : (2 : K) ^ Int.log 2 |xs.sum| ≤ |xs.sum| :=
      Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.mpr hsum_ne)
    have habs_pos : 0 < absSum xs :=
      lt_of_lt_of_le (abs_pos.mpr hsum_ne) (abs_sum_le_absSum xs)
    have hlog_abs : Int.log 2 (absSum xs) ≤ Int.log 2 |xs.sum| + 2 := by
      have hlt : absSum xs < (2 : K) ^ (Int.log 2 |xs.sum| + 3) := by
        have h1 : |xs.sum| < (2 : K) ^ (Int.log 2 |xs.sum| + 1) := by
          simpa using Int.lt_zpow_succ_log_self (b := 2) (by norm_num : (1 : ℕ) < 2) |xs.sum|
        have h4 : (2 : K) ^ (Int.log 2 |xs.sum| + 3) = 4 * (2 : K) ^ (Int.log 2 |xs.sum| + 1) := by
          have : (4 : K) = (2 : K) ^ (2 : ℤ) := by norm_num
          rw [this, ← zpow_add₀ two_ne_zero]; congr 1; omega
        linarith
      have h2 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) habs_pos).mp hlt
      omega
    have hexp : Int.log 2 (absSum xs) + 2 - ((2 : ℤ) - 1) * (passDrop p xs.length : ℤ) ≤
        Int.log 2 |xs.sum| - 1 := by omega
    have hpow : (2 : K) ^ (Int.log 2 (absSum xs) + 2 -
        ((2 : ℤ) - 1) * (passDrop p xs.length : ℤ)) ≤ (1 / 2 : K) * (2 : K) ^ Int.log 2 |xs.sum| := by
      have h12 : (1 / 2 : K) = (2 : K) ^ (-1 : ℤ) := by norm_num
      rw [h12, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [two_zpow_pos (K := K) (Int.log 2 |xs.sum|)]
  · omega
  · have h320 : ((80 * 4 : ℕ) : K) ≤ ((2 ^ p : ℕ) : K) := by
      have h1 : 80 * 4 ≤ 2 ^ p := le_trans (by decide : 80 * 4 ≤ 2 ^ 11)
        (Nat.pow_le_pow_right (by decide) hp)
      exact_mod_cast h1
    have hu : unitRoundoff (K := K) p = ((2 ^ p : ℕ) : K)⁻¹ := by
      unfold unitRoundoff; rw [zpow_neg, zpow_natCast]; push_cast; rfl
    rw [hu]
    have hpos : (0 : K) < ((2 ^ p : ℕ) : K) := by positivity
    rw [← div_eq_mul_inv, div_le_one hpos]
    push_cast at h320 ⊢; linarith

/-- **Necessity of the `2n ≤ u^{-1/2}` Guard for `O(1)`-Pass Contraction
(`f1_guard_necessity_separation`):**
For every precision `p ≥ 6`, let `n := 2 ^ (p - 2)`. Then:
1. `n` satisfies the general `AccSum` faithful-rounding guard `4 * n * u = 1 ≤ 1`;
2. `n` violates the `O(1)`-pass guard `2n ≤ u^{-1/2}` (`4 * n ^ 2 * u = 2 ^ (p - 2) > 1`);
3. Its per-pass exponent drop collapses to `passDrop p n = 1` (contraction factor `1 / 2`), so
   achieving `p`-bit scale reduction `p ≤ k * passDrop p n` forces `k ≥ p = Ω(log₂(1 / u))`
   passes, strictly separating the `4nu ≤ 1` regime from the `O(1)`-pass `2n ≤ u^{-1/2}` regime
   where `passDrop p m ≥ p / 2 - 1` and `4` passes suffice for all `p ≥ 11`. -/
theorem f1_guard_necessity_separation {p : ℕ} (hp : 6 ≤ p) :
    let n : ℕ := 2 ^ (p - 2)
    (4 : K) * (n : K) * unitRoundoff p = 1 ∧
      (1 : K) < (4 : K) * (n : K) ^ 2 * unitRoundoff p ∧
      passDrop p n = 1 ∧
      (∀ k : ℕ, p ≤ k * passDrop p n → p ≤ k) ∧
      (∀ m : ℕ, (4 : K) * (m : K) ^ 2 * unitRoundoff p ≤ 1 →
        p - p / 2 - 1 ≤ passDrop p m) := by
  have hp2 : 2 ≤ p := by omega
  set n := 2 ^ (p - 2)
  have h1 : (4 : K) * (n : K) * unitRoundoff p = 1 := by
    unfold unitRoundoff
    have h4 : (4 : K) = (2 : K) ^ (2 : ℤ) := by norm_num
    have hn : (n : K) = (2 : K) ^ ((p - 2 : ℕ) : ℤ) := by
      dsimp only [n]; rw [zpow_natCast]; push_cast; rfl
    rw [h4, hn, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    have : (2 : ℤ) + ((p - 2 : ℕ) : ℤ) + -(p : ℤ) = 0 := by omega
    rw [this, zpow_zero]
  have h2 : (1 : K) < (4 : K) * (n : K) ^ 2 * unitRoundoff p := by
    have hn_gt : (1 : K) < (n : K) := by
      have : 1 < n := by
        dsimp only [n]; exact one_lt_pow₀ (by decide) (by omega)
      exact_mod_cast this
    have heq : (4 : K) * (n : K) ^ 2 * unitRoundoff p =
        ((4 : K) * (n : K) * unitRoundoff p) * (n : K) := by ring
    rw [heq, h1, one_mul]; exact hn_gt
  have hclog : Nat.clog 2 n = p - 2 := by
    dsimp only [n]; exact Nat.clog_pow 2 (p - 2) (by decide)
  have h3 : passDrop p n = 1 := by unfold passDrop; rw [hclog]; omega
  refine ⟨h1, h2, h3, fun k hk => by rw [h3, Nat.mul_one] at hk; exact hk,
    fun m hm => (passDrop_ge_half_of_two_n_le_inv_sqrt_u hp2 hm).2⟩

end FaithfulRounding

/-! ## Section 2B: Concrete Verified Rational `AccSum` Witness -/

/-- **Concrete Verified `AccSum` Witness (`accSum_concrete_witness`):**
At IEEE-754 `binary16` precision `p = 11` (`u = 2 ^ (-11) = 1 / 2048`), on the ill-conditioned
cancellation vector `[1, 2048, 1, -2048]` (`n = 4`, exact sum `2`, `absSum = 4098`,
`4 * n ^ 2 * u = 64 / 2048 = 1 / 32 ≤ 1`):
`accSum 11 4 4 [1, 2048, 1, -2048]` is faithfully rounded to `2`, and since `IsFloat 11 2`,
actually equals `2` **exact** (`= 2`), whereas `recSum 11` collapses to `0` (`recSum` loses both `1`s
to `fl 11 (2048 + 1) = 2048`). -/
theorem accSum_concrete_witness :
    let xs : List ℚ := [1, 2048, 1, -2048]
    xs.sum = 2 ∧
      IsFaithful 11 xs.sum (accSum 11 4 4 xs) ∧
      accSum 11 4 4 xs = 2 ∧
      recSum 11 xs = 0 := by
  have hp : 11 ≤ (11 : ℕ) := le_rfl
  have hp1 : 1 ≤ (11 : ℕ) := by decide
  have hf1 : IsFloat 11 (1 : ℚ) := ⟨1, 0, by decide, by norm_num⟩
  have hf2 : IsFloat 11 (2 : ℚ) := ⟨1, 1, by decide, by norm_num⟩
  have hf2048 : IsFloat 11 (2048 : ℚ) := ⟨1, 11, by decide, by norm_num⟩
  have hfm2048 : IsFloat 11 (-2048 : ℚ) := isFloat_neg hf2048
  have hxs : ∀ x ∈ ([1, 2048, 1, -2048] : List ℚ), IsFloat 11 x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hguard : (4 : ℚ) * (([1, 2048, 1, -2048] : List ℚ).length : ℚ) * unitRoundoff 11 ≤ 1 := by
    unfold unitRoundoff; norm_num
  have hsum : ([1, 2048, 1, -2048] : List ℚ).sum = 2 := by norm_num
  have habs_xs : absSum ([1, 2048, 1, -2048] : List ℚ) = 4098 := by
    simp [absSum]; norm_num
  have hlog_4098 : Int.log 2 (4098 : ℚ) = 12 := by
    have h1 := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (by norm_num : (0 : ℚ) < 4098)).mp
      (by norm_num : (2 : ℚ) ^ (12 : ℤ) ≤ 4098)
    have h2 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (by norm_num : (0 : ℚ) < 4098)).mp
      (by norm_num : (4098 : ℚ) < (2 : ℚ) ^ (13 : ℤ))
    omega
  have hpd : passDrop 11 ([1, 2048, 1, -2048] : List ℚ).length = 8 := by
    unfold passDrop; decide
  have hfaithful : IsFaithful 11 ([1, 2048, 1, -2048] : List ℚ).sum
      (accSum 11 4 4 [1, 2048, 1, -2048]) := by
    apply accSum_faithful_of_four_n_u_le_one hp hxs hguard (by rw [hsum]; norm_num)
    · rw [habs_xs, hlog_4098, hpd, hsum]; norm_num
    · rw [hpd]; decide
    · unfold unitRoundoff; norm_num
  have heq2 : accSum 11 4 4 ([1, 2048, 1, -2048] : List ℚ) = 2 := by
    have h := hfaithful.2.1 (hsum ▸ hf2)
    rw [hsum] at h; exact h
  have hfl2049 : fl 11 (2049 : ℚ) = 2048 := by
    have hlog : Int.log 2 |(2049 : ℚ)| = 11 := by
      have h1 := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (by norm_num : (0 : ℚ) < |(2049 : ℚ)|)).mp
        (by norm_num : (2 : ℚ) ^ (11 : ℤ) ≤ |(2049 : ℚ)|)
      have h2 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (by norm_num : (0 : ℚ) < |(2049 : ℚ)|)).mp
        (by norm_num : |(2049 : ℚ)| < (2 : ℚ) ^ (12 : ℤ))
      omega
    have hulp : ulpExp 11 (2049 : ℚ) = 1 := by unfold ulpExp; rw [hlog]; norm_num
    have hflr : ⌊(2049 : ℚ) / (2 : ℚ) ^ (1 : ℤ)⌋ = 1024 := by
      apply Int.floor_eq_iff.mpr; norm_num
    unfold fl; rw [hulp]; unfold rne; rw [hflr]; norm_num; decide
  have hrec0 : recSum 11 ([1, 2048, 1, -2048] : List ℚ) = 0 := by
    simp only [recSum, recSumAux]
    rw [show (1 : ℚ) + 2048 = 2049 by norm_num, hfl2049,
      show (2048 : ℚ) + 1 = 2049 by norm_num, hfl2049,
      show (2048 : ℚ) + (-2048) = 0 by norm_num, fl_zero]
  exact ⟨hsum, hfaithful, heq2, hrec0⟩

/-! ## Section 3: Live `KF82` Dyadic-Real & `PD06` Dynamic Partial-Sums Bridges -/

/-- Exact embedding of a dyadic rational `m * 2 ^ e` (`m, e : ℤ`) into
`PNP.KF82DyadicRealAndPolyFnCore.Dyadic`. -/
def dyadicOfIntZpow (m e : ℤ) : PNP.KF82DyadicRealAndPolyFnCore.Dyadic :=
  if 0 ≤ e then ⟨m * (2 : ℤ) ^ e.toNat, 0⟩ else ⟨m, (-e).toNat⟩

/-- Exact rational value preservation for `dyadicOfIntZpow`. -/
theorem dyadicOfIntZpow_toRat (m e : ℤ) :
    (dyadicOfIntZpow m e).toRat = (m : ℚ) * (2 : ℚ) ^ e := by
  unfold dyadicOfIntZpow PNP.KF82DyadicRealAndPolyFnCore.Dyadic.toRat
  split_ifs with he
  · simp only [pow_zero, div_one, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [← zpow_natCast, Int.toNat_of_nonneg he]
  · push Not at he
    rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

/-- Every `p`-bit binary rational float `x : ℚ` admits an exact `KF82.Dyadic` representation. -/
theorem exists_kf82_dyadic_of_isFloat {p : ℕ} {x : ℚ} (hx : IsFloat p x) :
    ∃ d : PNP.KF82DyadicRealAndPolyFnCore.Dyadic, d.toRat = x := by
  obtain ⟨m, e, _, rfl⟩ := hx
  exact ⟨dyadicOfIntZpow m e, dyadicOfIntZpow_toRat m e⟩

/-- **Bridge 1 (`accsum_kf82_dyadic_real_bridge`):**
Connects floating-point error-free transforms (`twoSum`, `fastExpansionSum`, `AccSum`) to
`PNP.KF82DyadicRealAndPolyFnCore` (`doi:10.1016/s0304-3975(82)80003-0`):
1. Every `p`-bit rational float embeds verbatim into `KF82.Dyadic`;
2. Word-level `KF82.addDyadicW` (`CorePolyTimeFn`) computes exact encoded addition agreeing with
   exact `twoSum` conservation `(twoSum p a b).1 + (twoSum p a b).2 = a + b`;
3. For any list of `KF82.Dyadic`s whose values are `p`-bit floats (`p ≥ 11`, `4nu ≤ 1`, nonzero sum),
   both the exact `KF82.Dyadic` sum (`DyadicReal.ApproxEqRat`) and the `AccSum` faithful float
   agree within `< 2 ^ ulpExp p S` (and coincide exactly whenever `S` is a `p`-bit float). -/
theorem accsum_kf82_dyadic_real_bridge :
    (∀ {p : ℕ} {x : ℚ}, IsFloat p x →
      ∃ d : PNP.KF82DyadicRealAndPolyFnCore.Dyadic, d.toRat = x) ∧
    (∀ (da db : PNP.KF82DyadicRealAndPolyFnCore.Dyadic) {p : ℕ}, 1 ≤ p →
      IsFloat p da.toRat → IsFloat p db.toRat →
      PNP.KF82DyadicRealAndPolyFnCore.addDyadicW
          (PNP.KF82DyadicRealAndPolyFnCore.encodeDyadic da)
          (PNP.KF82DyadicRealAndPolyFnCore.encodeDyadic db) =
        PNP.KF82DyadicRealAndPolyFnCore.encodeDyadic (da.add db) ∧
      (da.add db).toRat = (twoSum p da.toRat db.toRat).1 + (twoSum p da.toRat db.toRat).2) ∧
    (∀ {aFn bFn : PNP.KF82DyadicRealAndPolyFnCore.Word → PNP.KF82DyadicRealAndPolyFnCore.Word},
      PNP.HeytingFPBinaryBridge.CorePolyTimeFn aFn →
      PNP.HeytingFPBinaryBridge.CorePolyTimeFn bFn →
      PNP.HeytingFPBinaryBridge.CorePolyTimeFn
        (fun u => PNP.KF82DyadicRealAndPolyFnCore.addDyadicW (aFn u) (bFn u))) ∧
    (∀ (ds : List PNP.KF82DyadicRealAndPolyFnCore.Dyadic) {p : ℕ}, 11 ≤ p →
      (∀ d ∈ ds, IsFloat p d.toRat) →
      (4 : ℚ) * (ds.length : ℚ) * unitRoundoff p ≤ 1 →
      (ds.map PNP.KF82DyadicRealAndPolyFnCore.Dyadic.toRat).sum ≠ 0 →
      let xs := ds.map PNP.KF82DyadicRealAndPolyFnCore.Dyadic.toRat
      let dSum := ds.foldl PNP.KF82DyadicRealAndPolyFnCore.Dyadic.add
        PNP.KF82DyadicRealAndPolyFnCore.Dyadic.zero
      let k₁ := (Int.log 2 (absSum xs) - Int.log 2 |xs.sum|).toNat + 5
      PNP.KF82DyadicRealAndPolyFnCore.DyadicReal.ApproxEqRat
        (PNP.KF82DyadicRealAndPolyFnCore.DyadicReal.ofDyadic dSum) xs.sum ∧
      |accSum p k₁ (p + 4) xs - dSum.toRat| < (2 : ℚ) ^ ulpExp p xs.sum) := by
  refine ⟨fun hx => exists_kf82_dyadic_of_isFloat hx, ?_,
    fun ha hb => PNP.KF82DyadicRealAndPolyFnCore.core_addDyadicW_of ha hb, ?_⟩
  · intro da db p hp ha hb
    refine ⟨PNP.KF82DyadicRealAndPolyFnCore.addDyadicW_spec da db, ?_⟩
    rw [PNP.KF82DyadicRealAndPolyFnCore.Dyadic.toRat_add]
    exact (twoSum_exact hp ha hb).2.1.symm
  · intro ds p hp hds hguard hne
    have hfold : ∀ (init : PNP.KF82DyadicRealAndPolyFnCore.Dyadic)
        (l : List PNP.KF82DyadicRealAndPolyFnCore.Dyadic),
        (l.foldl PNP.KF82DyadicRealAndPolyFnCore.Dyadic.add init).toRat =
          init.toRat + (l.map PNP.KF82DyadicRealAndPolyFnCore.Dyadic.toRat).sum := by
      intro init l
      induction l generalizing init with
      | nil => simp
      | cons d tl ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih,
          PNP.KF82DyadicRealAndPolyFnCore.Dyadic.toRat_add]
        ring
    have hdSum : (ds.foldl PNP.KF82DyadicRealAndPolyFnCore.Dyadic.add
        PNP.KF82DyadicRealAndPolyFnCore.Dyadic.zero).toRat =
        (ds.map PNP.KF82DyadicRealAndPolyFnCore.Dyadic.toRat).sum := by
      rw [hfold, PNP.KF82DyadicRealAndPolyFnCore.Dyadic.toRat_zero, zero_add]
    have hxs_fl : ∀ x ∈ ds.map PNP.KF82DyadicRealAndPolyFnCore.Dyadic.toRat, IsFloat p x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
      exact hds d hd
    have hguard' : (4 : ℚ) * ((ds.map PNP.KF82DyadicRealAndPolyFnCore.Dyadic.toRat).length : ℚ) *
        unitRoundoff p ≤ 1 := by simpa using hguard
    have hf := accSum_general_four_n_u_faithful hp hxs_fl hguard' hne
    refine ⟨fun n => ?_, ?_⟩
    · simp only [PNP.KF82DyadicRealAndPolyFnCore.DyadicReal.ofDyadic, hdSum, sub_self, abs_zero]
      exact div_nonneg zero_le_one
        (le_of_lt (PNP.KF82DyadicRealAndPolyFnCore.two_pow_rat_pos n))
    · rw [hdSum]
      exact abs_sub_lt_ulp_of_isFaithful (by omega) hne hf

/-- **Bridge 2 (`accsum_vs_pd06_dynamic_partial_sums_bridge`):**
Contrasts **static** high-precision summation (`AccSum`, `O(1)` passes under `2n ≤ u^{-1/2}`
yielding exact faithful rounding over `ℚ`/`ℝ`) against **dynamic** exact partial sums over
`ZMod (2 ^ δ)` in `PNP.PD06DynamicPartialSumsLBCore`:
1. `AccSum` achieves faithful rounding in `6` static passes (`accSum p 2 4`) for every `p ≥ 11`,
   `4 n² u ≤ 1`, and `condNum ≤ 4`, with exact guard separation at `n = 2 ^ (p - 2)`;
2. Dynamic partial sums satisfy `psPrefixSum_psArrayAt`, `psTrueAns_bitRevOps_odd`, and exact
   interleaved invertibility `pd06_interleaved_partial_sums_injective` at every internal node `v`
   of the information-transfer tree `T_k` (driving the `Ω(log n)` dynamic cell-probe lower bound). -/
theorem accsum_vs_pd06_dynamic_partial_sums_bridge :
    (∀ {p : ℕ}, 11 ≤ p → ∀ {xs : List ℚ}, (∀ x ∈ xs, IsFloat p x) →
      (4 : ℚ) * (xs.length : ℚ) ^ 2 * unitRoundoff p ≤ 1 →
      xs.sum ≠ 0 → absSum xs ≤ 4 * |xs.sum| →
      IsFaithful p xs.sum (accSum p 2 4 xs)) ∧
    (∀ {n B N : ℕ} (ops : Fin N → PNP.PD06DynamicPartialSumsLBCore.PartialSumOp n B)
        (t : ℕ) (q : Fin n),
      PNP.PD06DynamicPartialSumsLBCore.psPrefixSum
          (PNP.PD06DynamicPartialSumsLBCore.psArrayAt ops t) q =
        ∑ s : Fin N, if s.val < t then
          PNP.PD06DynamicPartialSumsLBCore.opPrefixContrib q (ops s) else 0) ∧
    (∀ (k δ : ℕ) (Δ : Fin (2 ^ k) → ZMod (2 ^ δ)) (t : Fin (2 ^ k)),
      PNP.PD06DynamicPartialSumsLBCore.psTrueAns
          (PNP.PD06DynamicPartialSumsLBCore.bitRevOps k δ Δ)
          ⟨2 * t.val + 1, by have := t.isLt; rw [pow_succ]; omega⟩ =
        ∑ leaf : Fin (2 ^ k),
          if leaf.val ≤ t.val ∧
              (PNP.PD06DynamicPartialSumsLBCore.bitRev k leaf).val ≤
                (PNP.PD06DynamicPartialSumsLBCore.bitRev k t).val
          then Δ leaf else 0) ∧
    (∀ {k δ : ℕ} (v : PNP.PD06InformationTransferTreeCore.TreeNode k)
        {Δ₁ Δ₂ : Fin (2 ^ k) → ZMod (2 ^ δ)},
      (∀ leaf : Fin (2 ^ k), ¬ v.inLeft leaf → Δ₁ leaf = Δ₂ leaf) →
      (∀ t : Fin (2 ^ k), v.inRight t →
        PNP.PD06DynamicPartialSumsLBCore.psTrueAns
            (PNP.PD06DynamicPartialSumsLBCore.bitRevOps k δ Δ₁)
            ⟨2 * t.val + 1, by have := t.isLt; rw [pow_succ]; omega⟩ =
          PNP.PD06DynamicPartialSumsLBCore.psTrueAns
            (PNP.PD06DynamicPartialSumsLBCore.bitRevOps k δ Δ₂)
            ⟨2 * t.val + 1, by have := t.isLt; rw [pow_succ]; omega⟩) →
      Δ₁ = Δ₂) :=
  ⟨fun {_p} hp {_xs} hxs hg hne hc => accSum_const_pass_of_two_n_le_inv_sqrt_u hp hxs hg hne hc,
   fun {_n _B _N} ops t q => PNP.PD06DynamicPartialSumsLBCore.psPrefixSum_psArrayAt ops t q,
   fun k δ Δ t => PNP.PD06DynamicPartialSumsLBCore.psTrueAns_bitRevOps_odd k δ Δ t,
   fun {_k _δ} v {_Δ₁ _Δ₂} hout hans =>
     PNP.PD06DynamicPartialSumsLBCore.pd06_interleaved_partial_sums_injective v hout hans⟩

/-! ## Section 4: Unconditional Peano-Free Four-Barrier Synthesis Atlas -/

/-- **Unconditional Peano-Free Synthesis Atlas
(`accsum_shewchuk_and_peano_free_barriers_atlas`):**
Master **Peano-consistency-free** theorem uniting all three modules and live `PNP` infrastructure:
1. **Shewchuk '97** (`doi:10.1007/PL00009321`): exact `Two-Sum`, `Fast-Two-Sum`,
   `Grow-Expansion`, `Fast-Expansion-Sum`, `Compress-Expansion`, and concrete witness;
2. **Discharge of `SumRoundoffWanted` + Directed-Rounding Necessity + Neumaier '74 / Priest '91 /
   Higham '93 / ORO '05** (`doi:10.1002/zamm.19740540106`, `doi:10.1109/arith.1991.145549`,
   `doi:10.1137/0914050`, `doi:10.1137/030601818`): tie-agnostic nearest-rounding theorem over `ℝ`,
   `flCeil` counterexample for all `p ≥ 2`, `SumK` / `DotK` / `Neumaier` / `Priest` bounds, and
   `Kahan` vs. `Neumaier`/`Sum2`/`Priest` witness;
3. **ROO '08/'09 `ExtractVector` & `AccSum`** (`doi:10.1137/050645671`,
   `doi:10.1137/07068816x`): general `4nu ≤ 1` faithful rounding, `O(1)`-pass `2n ≤ u^{-1/2}`
   faithful rounding, necessity separation at `n = 2 ^ (p - 2)`, and `binary16` witness;
4. **Live `KF82` & `PD06` Bridges:** exact `Dyadic` / `CorePolyTimeFn` word addition and dynamic
   partial-sums interleaved invertibility;
5. **All Four Peano-Free P vs. NP Barriers:** Relativization & Algebrization
   (`three_barriers_p_vs_np_synthesis`), Razborov–Rudich Natural Proofs & anti-large trigger
   (`switchedHardTable_collapses_iff`), Second-Order Bounded Arithmetic `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`
   (`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant` &
   `v0_vtc0_vnc1_unconditional_witnessing_contrast`), and Choice-Free Constructive Circuit Lower
   Bounds + 7-Way `SAT` Equivalence (`unconditional_constructive_separations_choice_free` &
   `seven_way_not_inP_satWord_equivalence`). -/
theorem accsum_shewchuk_and_peano_free_barriers_atlas :
    -- (1) Module 1: Shewchuk '97 non-overlapping expansion arithmetic + witness
    ((∀ {p : ℕ} {x y : ℚ} {e f : List ℚ}, 1 ≤ p →
        IsOrderedNonadjacent p x e → IsOrderedNonadjacent p y f →
        (∀ a ∈ e, a ≠ 0) → (∀ b ∈ f, b ≠ 0) →
        IsOrderedNonoverlapping p (x + y) (fastExpansionSum p e f) ∧
        IsOrderedNonoverlapping p (x + y) (compressExpansion p (fastExpansionSum p e f))) ∧
      (compressExpansion 3 (fastExpansionSum 3 ([1, 16] : List ℚ) [2, 32])).sum = 51) ∧
    -- (2) Module 2: Tie-agnostic `SumRoundoffWanted` over `ℝ`, `flCeil` counterexample, ORO/Neumaier/Priest
    ((∀ {p : ℕ} {a b r : ℝ}, 1 ≤ p → IsFloat p a → IsFloat p b →
        IsNearestFloat p (a + b) r →
        |(a + b) - r| ≤ min |a| |b| ∧ IsFloat p ((a + b) - r)) ∧
      (∀ {p : ℕ}, 2 ≤ p →
        let a : ℚ := (2 : ℚ) ^ (p + 1)
        let b : ℚ := 1
        IsFloat p a ∧ IsFloat p b ∧ min |a| |b| < |(a + b) - flCeil p (a + b)|) ∧
      (recSum 4 ([1, 64, 1, -64] : List ℚ) = 0 ∧
        kahanSum 4 ([1, 64, 1, -64] : List ℚ) = 0 ∧
        neumaierSum 4 ([1, 64, 1, -64] : List ℚ) = 2 ∧
        sum2 4 ([1, 64, 1, -64] : List ℚ) = 2 ∧
        priestSum 4 ([1, 64, 1, -64] : List ℚ) = 2)) ∧
    -- (3) Module 3: ROO '08/'09 `AccSum` (`4nu ≤ 1` vs `2n ≤ u^{-1/2}` + guard separation + witness)
    ((∀ {p : ℕ} {xs : List ℚ}, 11 ≤ p → (∀ x ∈ xs, IsFloat p x) →
        (4 : ℚ) * (xs.length : ℚ) * unitRoundoff p ≤ 1 → xs.sum ≠ 0 →
        IsFaithful p xs.sum
          (accSum p ((Int.log 2 (absSum xs) - Int.log 2 |xs.sum|).toNat + 5) (p + 4) xs)) ∧
      (∀ {p : ℕ} {xs : List ℚ}, 11 ≤ p → (∀ x ∈ xs, IsFloat p x) →
        (4 : ℚ) * (xs.length : ℚ) ^ 2 * unitRoundoff p ≤ 1 →
        xs.sum ≠ 0 → absSum xs ≤ 4 * |xs.sum| →
        IsFaithful p xs.sum (accSum p 2 4 xs)) ∧
      (∀ {p : ℕ}, 6 ≤ p →
        let n : ℕ := 2 ^ (p - 2)
        (4 : ℚ) * (n : ℚ) * unitRoundoff p = 1 ∧
        (1 : ℚ) < (4 : ℚ) * (n : ℚ) ^ 2 * unitRoundoff p ∧
        passDrop p n = 1) ∧
      (accSum 11 4 4 ([1, 2048, 1, -2048] : List ℚ) = 2 ∧
        recSum 11 ([1, 2048, 1, -2048] : List ℚ) = 0)) ∧
    -- (4) Live `KF82` dyadic-real & `PD06` dynamic partial-sums bridges
    ((∀ {p : ℕ} {x : ℚ}, IsFloat p x →
        ∃ d : PNP.KF82DyadicRealAndPolyFnCore.Dyadic, d.toRat = x) ∧
      (∀ {k δ : ℕ} (v : PNP.PD06InformationTransferTreeCore.TreeNode k)
          {Δ₁ Δ₂ : Fin (2 ^ k) → ZMod (2 ^ δ)},
        (∀ leaf : Fin (2 ^ k), ¬ v.inLeft leaf → Δ₁ leaf = Δ₂ leaf) →
        (∀ t : Fin (2 ^ k), v.inRight t →
          PNP.PD06DynamicPartialSumsLBCore.psTrueAns
              (PNP.PD06DynamicPartialSumsLBCore.bitRevOps k δ Δ₁)
              ⟨2 * t.val + 1, by have := t.isLt; rw [pow_succ]; omega⟩ =
            PNP.PD06DynamicPartialSumsLBCore.psTrueAns
              (PNP.PD06DynamicPartialSumsLBCore.bitRevOps k δ Δ₂)
              ⟨2 * t.val + 1, by have := t.isLt; rw [pow_succ]; omega⟩) →
        Δ₁ = Δ₂)) ∧
    -- (5) Barriers I & III: Relativization & Algebrization (`three_barriers_p_vs_np_synthesis`)
    ((¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        (∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ OracleCircuit.Sat A x)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (6) Barrier II: Razborov–Rudich Natural Proofs & anti-large trigger equivalence
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ n : Nat, 4 ≤ n →
        (PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.ConstructiveKarpLipton.evalTable n
              (PNP.NaturalProofsBarrier.switchedHardTable n (2 ^ n - 1)))
            n (2 ^ n - 1) ↔
          PNP.NaturalProofsBarrier.switchedCollapseTrigger n = true))) ∧
    -- (7) Barrier IV: `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` KPT unprovability, witnessing, & choice-free Kannan + 7-way `SAT`
    ((∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm sTerm : ParisWilkieAC0FregeIndependence.NumTerm},
        nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
        nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
        nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : List Bool → Bool)
          (fBit : ParisWilkieAC0FregeIndependence.SigmaB0Form),
        fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
        (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
        (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
        (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
        (∀ n, 1 ≤ s n) →
        (∀ n (x : List Bool),
          ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
            (ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
        PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
        IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
          [(cVar, SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
          [SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
            (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
          [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
      (∀ (lenTerm : ParisWilkieAC0FregeIndependence.NumTerm) fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤
            lenTerm.evalLen (fun _ => 0) (ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬ SATCertificate.InP SATCertificate.satWord) ↔
        ¬ SATCertificate.satExists.Evalb (M := Nat) ![])) := by
  have h3b := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h7w := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have hkw := kahan_fails_neumaier_exact_witness
  have haw := accSum_concrete_witness
  refine ⟨⟨fun {_p _x _y _e _f} hp he hf hez hfz => ?_, shewchuk_concrete_witness.2.2.2.2⟩,
    ⟨fun {p a b r} hp ha hb hr => by
        have h := (abs_nearest_roundoff_le_min_and_isFloat p hp a b ha hb).1 r hr.1 hr.2
        exact ⟨by rw [abs_sub_comm]; exact h.1, by simpa [neg_sub] using isFloat_neg h.2⟩,
      fun {p} hp => by
        have h := fl_ceil_fails_sum_roundoff_all_p (K := ℚ) p hp
        dsimp only at h ⊢
        have hp1 : (2 : ℚ) ^ ((p : ℤ) + 1) = (2 : ℚ) ^ (p + 1) := by
          rw [← zpow_natCast]; push_cast; rfl
        rw [hp1] at h
        exact ⟨h.1, h.2.1, by rw [abs_sub_comm]; exact h.2.2.2.2.2.2⟩,
      ⟨hkw.2.1, hkw.2.2.1, hkw.2.2.2.1, hkw.2.2.2.2.1, hkw.2.2.2.2.2⟩⟩,
    ⟨fun {_p _xs} hp hxs hg hne => accSum_general_four_n_u_faithful hp hxs hg hne,
      fun {_p _xs} hp hxs hg hne hc => accSum_const_pass_of_two_n_le_inv_sqrt_u hp hxs hg hne hc,
      fun {_p} hp => ⟨(f1_guard_necessity_separation (K := ℚ) hp).1,
        (f1_guard_necessity_separation (K := ℚ) hp).2.1,
        (f1_guard_necessity_separation (K := ℚ) hp).2.2.1⟩,
      ⟨haw.2.2.1, haw.2.2.2⟩⟩,
    ⟨fun {_p _x} hx => exists_kf82_dyadic_of_isFloat hx,
      fun {_k _δ} v {_Δ₁ _Δ₂} hout hans =>
        PNP.PD06DynamicPartialSumsLBCore.pd06_interleaved_partial_sums_injective v hout hans⟩,
    ⟨h3b.1.2.2, ⟨h3b.2.2.2.2.2.1, h3b.2.2.2.2.2.2⟩⟩,
    ⟨fun {_S _invDenom} F hSec P => h3b.2.1.1 F hSec P,
      fun n hn => PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff n hn⟩,
    ⟨fun {_c _x _w} hcx hcw hxw {_nT _sT} hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hspos hf hRes =>
        PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
          hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hspos hf hRes,
      hv.2.1, hcf.2.1, h7w.1⟩⟩
  · have hfast := (fastExpansionSum_spec hp he hf hez hfz).1
    exact ⟨hfast, (compressExpansion_spec hp hfast).1⟩

/-! ## Section 5: Isolated Peano-Consistency Capstone -/

section
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Isolated Peano-Consistency Capstone (`accsum_shewchuk_and_four_barriers_peano_capstone`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single
capstone theorem, uniting our complete Shewchuk '97 / `SumRoundoffWanted` / Neumaier '74 /
Priest '91 / Higham '93 / ORO '05 / ROO '08/'09 `AccSum` / `KF82` / `PD06` atlas with live
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem accsum_shewchuk_and_four_barriers_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {p : ℕ} {a b r : ℝ}, 1 ≤ p → IsFloat p a → IsFloat p b →
      IsNearestFloat p (a + b) r →
      |(a + b) - r| ≤ min |a| |b| ∧ IsFloat p ((a + b) - r)) ∧
    (∀ {p : ℕ} {xs : List ℚ}, 11 ≤ p → (∀ x ∈ xs, IsFloat p x) →
      (4 : ℚ) * (xs.length : ℚ) ^ 2 * unitRoundoff p ≤ 1 →
      xs.sum ≠ 0 → absSum xs ≤ 4 * |xs.sum| →
      IsFaithful p xs.sum (accSum p 2 4 xs)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ q : List Bool, PNP.OracleCounterexample.counterexampleOracle q =
        PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ (p : BinaryMachine.Program) (x : List Bool) (m T : Nat),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (SATCertificate.compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
    (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
      PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]) := by
  have hfree := accsum_shewchuk_and_peano_free_barriers_atlas
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have h3p := PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample
  exact ⟨hfree.2.1.1, hfree.2.2.1.2.1,
    ⟨h3p.2.1, h3p.2.2.1, h3p.2.2.2.1⟩,
    hgb.2.2.1.1,
    hgb.2.2.2.2.2.2⟩

end

end PNP.AccSumFaithfulSummationAtlas
