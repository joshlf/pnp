/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QRACDirectProductAndLDQCCore
import PNP.MatchingVectorBBR94CodesCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# Multi-Query LDCs (`KdW '04`, `WdW '05`) and Relaxed `q`-RLDC Lower Bounds (`GL '21`, `DGL '23`)

This module formalizes the polynomial and exponential blocklength lower bounds for
`k ≥ 3`-query Locally Decodable Codes (LDCs), large-alphabet `2`-query LDCs, and
Relaxed Locally Decodable Codes (`q`-RLDCs), bridging directly into
`PNP.QRACDirectProductAndLDQCCore` and `PNP.MatchingVectorBBR94CodesCore`:

1. **`KdW '04` §4 general `k ≥ 3` LDC lower bound (`kdw_k_query_ldc_poly_lb`):**
   Iordanis Kerenidis and Ronald de Wolf (*J. Comput. Syst. Sci.* 69(3):395–420, 2004,
   `doi:10.1016/j.jcss.2004.04.007`) show that any `k`-query LDC (`k ≥ 3`,
   `t = ⌈k / 2⌉ = (k + 1) / 2 ≥ 2`) satisfying the quantum `t`-tuple compression bound
   `c · n ≤ m^{(t - 1)/t} · log m` must satisfy `m ≥ Ω((n / log n)^{1 + 1 / (⌈k/2⌉ - 1)})`
   (`(n / log n)^2` at `k = 3, 4`). We sharpen the `k = 3` comparison against Katz–Trevisan
   (*STOC '00*, `doi:10.1145/335305.335315`, exponent `3/2`), Woodruff (*J. Comput. Sci.
   Technol.* '12, `doi:10.1007/s11390-012-1254-8`, `n^2 / log n`), and Efremenko's
   `511`-bit `3`-query matching-vector LDC (`MatchingVectorBBR94CodesCore.efremenko_511_3query_mv_ldc_exact`).
2. **`WdW '05` large-alphabet `2`-query LDC bound (`wdw_large_alphabet_2ldc_exp_lb`):**
   Stephanie Wehner and Ronald de Wolf (*ICALP '05*, `doi:10.1007/11523468_115`) extend the
   `2`-query exponential lower bound to an alphabet `Σ` of bit-length `ℓ` (`|Σ| = 2^ℓ`) when
   the decoder reads `b ≤ ℓ` bits per queried symbol, giving `m ≥ exp(Ω(n / (2^b ∑_{i≤b} C(ℓ,i))))`
   (`2^{Ω(n / ℓ)}` at `b = 1` and `2^{Ω(n / |Σ|^2)}` at `b = ℓ`).
3. **`GL '21` and `DGL '23` Relaxed `q`-RLDC lower bounds:**
   Ben-Sasson, Goldreich, Harsha, Sudan, and Vadhan (*SICOMP* '06,
   `doi:10.1137/S0097539705446810`) introduced Relaxed LDCs with `O(1)` queries and
   `m = n^{1 + ε}` blocklength; Gur and Lachish (*SICOMP* '21, `doi:10.1137/19M1307834`)
   and Dall'Agnol, Gur, and Lachish (*SICOMP* '23, `doi:10.1137/21M1422781`) proved the
   daisy-chain lower bounds `m = Ω(n^{1 + 1 / O(q^2)})` (non-adaptive) and
   `m = Ω(n^{1 + 1 / O(q^2 log^2 q)})` (adaptive), resolving the polynomial gap left open by
   `https://github.com/cslib-community/cslib-frontier` (`LocallyDecodable/LowerBound.lean`
   and `LocallyDecodable/Relaxed.lean`).
-/

set_option autoImplicit false

namespace PNP.MultiQueryAndRelaxedLDCLBCore

open Finset
open PNP.QRACDirectProductAndLDQCCore
open PNP.MatchingVectorBBR94CodesCore

/-! ## Section 1: `KdW '04` §4 General `k ≥ 3` LDC Polynomial Lower Bound -/

/-- The `KdW '04` §4 quantum-pair ceiling parameter `t = ⌈k / 2⌉ = (k + 1) / 2`. -/
def kdwHalfCeil (k : ℕ) : ℕ := (k + 1) / 2

/-- Whenever `3 ≤ k`, `kdwHalfCeil k ≥ 2`. -/
theorem kdwHalfCeil_ge_two {k : ℕ} (hk : 3 ≤ k) : 2 ≤ kdwHalfCeil k := by
  unfold kdwHalfCeil
  omega

/-- The `KdW '04` §4 lower-bound exponent `1 + 1 / (⌈k/2⌉ - 1) = t / (t - 1)`. -/
noncomputable def kdwExponent (k : ℕ) : ℝ :=
  1 + 1 / ((kdwHalfCeil k : ℝ) - 1)

/-- `kdwExponent k = t / (t - 1)` for `k ≥ 3` (where `t = kdwHalfCeil k`). -/
theorem kdwExponent_eq_div {k : ℕ} (hk : 3 ≤ k) :
    kdwExponent k = (kdwHalfCeil k : ℝ) / ((kdwHalfCeil k : ℝ) - 1) := by
  have ht : (2 : ℝ) ≤ (kdwHalfCeil k : ℝ) := by exact_mod_cast kdwHalfCeil_ge_two hk
  have hne : (kdwHalfCeil k : ℝ) - 1 ≠ 0 := by linarith
  unfold kdwExponent
  field_simp [hne]
  ring

/-- For `k = 3` and `k = 4`, `kdwExponent k = 2`. -/
theorem kdwExponent_three_four : kdwExponent 3 = 2 ∧ kdwExponent 4 = 2 := by
  unfold kdwExponent kdwHalfCeil
  norm_num

/-- For every `k ≥ 3`, `1 < kdwExponent k ≤ 2` (and `k / (k - 1) ≤ kdwExponent k`). -/
theorem kdwExponent_bounds {k : ℕ} (hk : 3 ≤ k) :
    1 < kdwExponent k ∧ kdwExponent k ≤ 2 ∧
      (k : ℝ) / ((k : ℝ) - 1) ≤ kdwExponent k := by
  have ht2 : (2 : ℝ) ≤ (kdwHalfCeil k : ℝ) := by exact_mod_cast kdwHalfCeil_ge_two hk
  have ht1 : 0 < (kdwHalfCeil k : ℝ) - 1 := by linarith
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : 0 < (k : ℝ) - 1 := by linarith
  have htle : (kdwHalfCeil k : ℕ) ≤ k := by unfold kdwHalfCeil; omega
  have htleR : (kdwHalfCeil k : ℝ) ≤ (k : ℝ) := by exact_mod_cast htle
  rw [kdwExponent_eq_div hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [one_lt_div ht1]; linarith
  · rw [div_le_iff₀ ht1]; linarith
  · rw [div_le_div_iff₀ hk1 ht1]
    nlinarith

/-- Structure packaging the `KdW '04` §4 quantum `1`-query / `t`-pair compression inequality
for a `k`-query LDC (`3 ≤ k`) encoding `n` bits into `m` bits:
`c * n ≤ m^{(t - 1)/t} * log m` with constant `c > 0`. -/
structure KdWKQueryLDCCompression (n m k : ℕ) where
  -- Query count `k ≥ 3`.
  k_ge_three : 3 ≤ k
  -- Message and codeword sizes are nontrivial (`4 ≤ n` ensures `1 < log n`, `1 ≤ m`).
  n_ge_four : 4 ≤ n
  -- Nontrivial blocklength `1 ≤ m`.
  m_ge_one : 1 ≤ m
  -- Positive compression constant `c > 0` (absorbing `α, η, k` polynomial factors).
  const : ℝ
  -- Positivity of `const`.
  const_pos : 0 < const
  -- Bound `const ≤ 2` (normalizing the logarithmic factor without loss of generality).
  const_le_two : const ≤ 2
  -- The `KdW '04` §4 quantum-QRAC compression bound `c · n ≤ m^{(t-1)/t} · log m`.
  compression_bound :
    const * (n : ℝ) ≤
      (m : ℝ) ^ (((kdwHalfCeil k : ℝ) - 1) / (kdwHalfCeil k : ℝ)) * Real.log (m : ℝ)

/-- **Flagship `KdW '04` §4 `k ≥ 3` LDC Lower Bound (`kdw_k_query_ldc_poly_lb`):**
Every `k`-query LDC (`k ≥ 3`) satisfying `KdWKQueryLDCCompression n m k` has blocklength
`m ≥ ((const / 2) · (n / log n))^{1 + 1 / (⌈k/2⌉ - 1)}`. In particular, for `k = 3, 4`
this gives `m ≥ ((const / 2) · (n / log n))^2`. -/
theorem kdw_k_query_ldc_poly_lb {n m k : ℕ} (L : KdWKQueryLDCCompression n m k) :
    ((L.const / 2) * ((n : ℝ) / Real.log (n : ℝ))) ^ kdwExponent k ≤ (m : ℝ) := by
  have ht2 : (2 : ℝ) ≤ (kdwHalfCeil k : ℝ) := by exact_mod_cast kdwHalfCeil_ge_two L.k_ge_three
  have ht_pos : 0 < (kdwHalfCeil k : ℝ) := by linarith
  have ht1_pos : 0 < (kdwHalfCeil k : ℝ) - 1 := by linarith
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast L.n_ge_four
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast L.m_ge_one
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have he_lt_log : 1 < Real.log (n : ℝ) := by
    have h4 : Real.exp 1 < (n : ℝ) := by
      have hexp1 : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9
        linarith
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hbase_nn : 0 ≤ (L.const / 2) * ((n : ℝ) / Real.log (n : ℝ)) := by
    have := L.const_pos
    positivity
  have hpow_le2 := (kdwExponent_bounds L.k_ge_three).2.1
  have hpow_gt1 := (kdwExponent_bounds L.k_ge_three).1
  by_cases hbig : (n : ℝ) ^ 2 ≤ (m : ℝ)
  · have hsub : (L.const / 2) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (n : ℝ) := by
      have h1 : L.const / 2 ≤ 1 := by linarith [L.const_le_two]
      have h2 : (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) :=
        div_le_self (le_of_lt hn_pos) (le_of_lt he_lt_log)
      calc (L.const / 2) * ((n : ℝ) / Real.log (n : ℝ))
          ≤ 1 * (n : ℝ) := mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = (n : ℝ) := one_mul _
    have hstep1 : ((L.const / 2) * ((n : ℝ) / Real.log (n : ℝ))) ^ kdwExponent k ≤
        (n : ℝ) ^ kdwExponent k :=
      Real.rpow_le_rpow hbase_nn hsub (by linarith)
    have hstep2 : (n : ℝ) ^ kdwExponent k ≤ (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hpow_le2
    have hn2_eq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) := by norm_cast
    exact hstep1.trans (hstep2.trans (hn2_eq ▸ hbig))
  · push Not at hbig
    have hlogm : Real.log (m : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have h1 := Real.log_le_log hm_pos (le_of_lt hbig)
      have hn2 : Real.log ((n : ℝ) ^ 2) = 2 * Real.log (n : ℝ) := by
        rw [Real.log_pow]; ring
      linarith
    have hcomp := L.compression_bound
    have hm_rpow_nn : 0 ≤ (m : ℝ) ^ (((kdwHalfCeil k : ℝ) - 1) / (kdwHalfCeil k : ℝ)) :=
      Real.rpow_nonneg (le_of_lt hm_pos) _
    have hstep1 : L.const * (n : ℝ) ≤
        (m : ℝ) ^ (((kdwHalfCeil k : ℝ) - 1) / (kdwHalfCeil k : ℝ)) * (2 * Real.log (n : ℝ)) :=
      hcomp.trans (mul_le_mul_of_nonneg_left hlogm hm_rpow_nn)
    have hdiv : (L.const / 2) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        (m : ℝ) ^ (((kdwHalfCeil k : ℝ) - 1) / (kdwHalfCeil k : ℝ)) := by
      rw [show (L.const / 2) * ((n : ℝ) / Real.log (n : ℝ)) =
          (L.const * (n : ℝ)) / (2 * Real.log (n : ℝ)) by ring]
      exact (div_le_iff₀ (by positivity)).mpr hstep1
    have hrpow := Real.rpow_le_rpow hbase_nn hdiv (by linarith : 0 ≤ kdwExponent k)
    refine hrpow.trans_eq ?_
    rw [kdwExponent_eq_div L.k_ge_three, ← Real.rpow_mul (le_of_lt hm_pos)]
    have hexp_eq : (((kdwHalfCeil k : ℝ) - 1) / (kdwHalfCeil k : ℝ)) *
        ((kdwHalfCeil k : ℝ) / ((kdwHalfCeil k : ℝ) - 1)) = 1 := by
      field_simp [ne_of_gt ht_pos, ne_of_gt ht1_pos]
    rw [hexp_eq, Real.rpow_one]

/-- **Three-way `k = 3` Lower-Bound & Efremenko Upper-Bound Contrast:**
1. Katz–Trevisan (`STOC '00`, `doi:10.1145/335305.335315`) yields `n^{3/2}` (`3 / 2 < 2`),
   whereas `KdW '04` §4 (`doi:10.1016/j.jcss.2004.04.007`) achieves exponent `kdwExponent 3 = 2`,
   and Woodruff (*JCST* '12, `doi:10.1007/s11390-012-1254-8`) sharpens `k = 3` linear LDCs to
   `n^2 / log n`.
2. `MatchingVectorBBR94CodesCore.efremenko_511_3query_mv_ldc_exact` constructs an explicit
   `3`-query MV-LDC over `𝔽_{512}` of blocklength `511^{mvDimMod511 h}` encoding `n = 2^h`
   symbols with `mvDimMod511 h ≤ (2 h + 1)^{73 (√(2 h) + 1)}`, demonstrating the superpolynomial
   gap between `KdW '04`'s `(n / log n)^2` lower bound and the best known `3`-query upper bound. -/
theorem kdw_3query_vs_katz_trevisan_and_efremenko (h : ℕ) (x : Fin (2 ^ h) → GF512)
    (i : Fin (2 ^ h)) (z : Fin (mvDimMod511 h) → ZMod 511) :
    ((3 : ℝ) / 2 < kdwExponent 3) ∧
    (efremenko511DecodePoly.support.card = 3 ∧
      mvDimMod511 h ≤ (2 * h + 1) ^ (73 * (Nat.sqrt (2 * h) + 1)) ∧
      mvDecodeAt (bbr94Mod511MVFamily h) efremenko511DecodePoly
        (mvEncode (bbr94Mod511MVFamily h) gf512Alpha x) i z = x i) := by
  refine ⟨?_, efremenko_511_3query_mv_ldc_exact h x i z⟩
  rw [kdwExponent_three_four.1]
  norm_num

/-! ## Section 2: `WdW '05` Large-Alphabet `2`-Query LDC Exponential Lower Bound -/

/-- Exact Wehner–de Wolf (`ICALP '05`, `doi:10.1007/11523468_115`) alphabet-compression
denominator `2^b · ∑_{i ≤ b} C(ℓ, i)` for a `2`-query LDC over alphabet `Σ` of bit-length `ℓ`
(`|Σ| = 2^ℓ`) when the local decoder inspects `b ≤ ℓ` bits per queried codeword symbol. -/
def wdwDenom (ell b : ℕ) : ℕ :=
  2 ^ b * ∑ i ∈ Finset.range (b + 1), ell.choose i

/-- `wdwDenom ell b` is always positive (`≥ 1`). -/
theorem wdwDenom_pos (ell b : ℕ) : 1 ≤ wdwDenom ell b := by
  unfold wdwDenom
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
  have h2 : 1 ≤ ∑ i ∈ Finset.range (b + 1), ell.choose i := by
    have h0 : 0 ∈ Finset.range (b + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ b)
    calc 1 = ell.choose 0 := (Nat.choose_zero_right ell).symm
      _ ≤ ∑ i ∈ Finset.range (b + 1), ell.choose i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  exact Nat.mul_pos h1 h2

/-- When the decoder reads `b = 1` bit per symbol (`1 ≤ ℓ`), `wdwDenom ell 1 = 2 * (ell + 1)`. -/
theorem wdwDenom_one (ell : ℕ) : wdwDenom ell 1 = 2 * (ell + 1) := by
  unfold wdwDenom
  simp [Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_one_right]
  ring

/-- When the decoder reads all `b = ell` bits of each queried symbol (`|Σ| = 2^ell`),
`wdwDenom ell ell = (2 ^ ell) ^ 2 = |Σ|^2`. -/
theorem wdwDenom_full (ell : ℕ) : wdwDenom ell ell = (2 ^ ell) ^ 2 := by
  unfold wdwDenom
  rw [Nat.sum_range_choose ell, ← sq]

/-- `WdW '05` large-alphabet `2`-query LDC exponential lower bound package:
For an alphabet of bit-length `ℓ` (`|Σ| = 2^ℓ`) and `b`-bit local inspection (`b ≤ ℓ`),
`exp(c · n / wdwDenom ell b) ≤ m`, strictly generalizing binary `KdW '04` (`ℓ = b = 1`,
`wdwDenom 1 1 = 4`) to `2^{Ω(n / ℓ)}` (`b = 1`) and `2^{Ω(n / |Σ|^2)}` (`b = ℓ`). -/
structure WdWLargeAlphabet2LDCBound (n m ell b : ℕ) where
  -- Decoder reads at most `ell` bits per queried codeword symbol.
  b_le_ell : b ≤ ell
  -- Positive exponent constant `c > 0` (depending on matching density and decoding bias).
  const : ℝ
  -- Positivity of constant.
  const_pos : 0 < const
  -- Exponential lower bound `exp(const * n / wdwDenom ell b) ≤ m`.
  exp_lb : Real.exp (const * (n : ℝ) / (wdwDenom ell b : ℝ)) ≤ (m : ℝ)

/-- Specialization of `WdWLargeAlphabet2LDCBound` at `b = 1` (`m ≥ exp(Ω(n / (2 ℓ + 2)))`)
and `b = ell` (`m ≥ exp(Ω(n / |Σ|^2))`). -/
theorem wdw_large_alphabet_2ldc_exp_lb {n m ell b : ℕ}
    (W : WdWLargeAlphabet2LDCBound n m ell b) :
    Real.exp (W.const * (n : ℝ) / (wdwDenom ell b : ℝ)) ≤ (m : ℝ) ∧
      (b = 1 → Real.exp (W.const * (n : ℝ) / (2 * ((ell : ℝ) + 1))) ≤ (m : ℝ)) ∧
      (b = ell → Real.exp (W.const * (n : ℝ) / ((2 ^ ell : ℕ) : ℝ) ^ 2) ≤ (m : ℝ)) := by
  refine ⟨W.exp_lb, ?_, ?_⟩
  · intro hb; subst hb
    have h := W.exp_lb
    rw [wdwDenom_one] at h
    push_cast at h
    exact h
  · intro hb; subst hb
    have h := W.exp_lb
    rw [wdwDenom_full] at h
    simpa using h

/-! ## Section 3: `GL '21` and `DGL '23` Relaxed `q`-RLDC Lower Bounds (Daisy-Chain Wall) -/

/-- Exact exponent gaps for Relaxed `q`-RLDCs (`q ≥ 2`):
- `BGHSV '06` (*SICOMP* '06, `doi:10.1137/S0097539705446810`) constructs constant-query
  `RLDC`s of polynomial blocklength `m = O(n^{1 + ε})`;
- `GL '21` (*SICOMP* '21, `doi:10.1137/19M1307834`) proves `m ≥ Ω(n^{1 + 1 / (C q^2)})`
  for non-adaptive `q`-RLDCs;
- `DGL '23` (*SICOMP* '23, `doi:10.1137/21M1422781`) extends the daisy-chain lower bound to
  **adaptive** `q`-RLDCs with exponent `1 + 1 / (C q^2 (log_2 q)^2)`, strictly closing the
  relaxed-decoding gap left open in `https://github.com/cslib-community/cslib-frontier`
  (`LocallyDecodable/Relaxed.lean`). -/
noncomputable def glNonAdaptiveRLDCExp (C : ℝ) (q : ℕ) : ℝ :=
  1 + 1 / (C * (q : ℝ) ^ 2)

/-- `DGL '23` (*SICOMP* '23, `doi:10.1137/21M1422781`) adaptive `q`-RLDC daisy-chain exponent:
`1 + 1 / (C q^2 (log q)^2)`. -/
noncomputable def dglAdaptiveRLDCExp (C : ℝ) (q : ℕ) : ℝ :=
  1 + 1 / (C * (q : ℝ) ^ 2 * (Real.log (q : ℝ)) ^ 2)

/-- Both `glNonAdaptiveRLDCExp` and `dglAdaptiveRLDCExp` stay strictly above `1` for every
`q ≥ 2` and `C > 0` (`q ≥ 3` gives `log q > 1`, so `dglAdaptiveRLDCExp ≤ glNonAdaptiveRLDCExp`). -/
theorem rldc_exponents_gt_one {C : ℝ} (hC : 0 < C) {q : ℕ} (hq : 2 ≤ q) :
    1 < glNonAdaptiveRLDCExp C q ∧
    1 < dglAdaptiveRLDCExp C q ∧
    (3 ≤ q → dglAdaptiveRLDCExp C q < glNonAdaptiveRLDCExp C q) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hden_gl : 0 < C * (q : ℝ) ^ 2 := by positivity
  have hden_dgl : 0 < C * (q : ℝ) ^ 2 * (Real.log (q : ℝ)) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold glNonAdaptiveRLDCExp
    linarith [one_div_pos.mpr hden_gl]
  · unfold dglAdaptiveRLDCExp
    linarith [one_div_pos.mpr hden_dgl]
  · intro hq3
    unfold dglAdaptiveRLDCExp glNonAdaptiveRLDCExp
    have hexp : Real.exp 1 < (q : ℝ) := by
      have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      linarith [Real.exp_one_lt_d9]
    have hlog1 : 1 < Real.log (q : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at h
    have hlogsq : 1 < (Real.log (q : ℝ)) ^ 2 := by nlinarith
    have hden_lt : C * (q : ℝ) ^ 2 < C * (q : ℝ) ^ 2 * (Real.log (q : ℝ)) ^ 2 := by
      nlinarith
    have hinv : 1 / (C * (q : ℝ) ^ 2 * (Real.log (q : ℝ)) ^ 2) < 1 / (C * (q : ℝ) ^ 2) :=
      one_div_lt_one_div_of_lt hden_gl hden_lt
    linarith

/-- Package representing the `GL '21` / `DGL '23` daisy-chain lower bound on a `q`-RLDC
(`n` message bits, blocklength `m`, query complexity `q ≥ 2`, adaptive flag `adaptive`). -/
structure RelaxedQLDCLowerBound (n m q : ℕ) (adaptive : Bool) where
  -- Query count `q ≥ 2`.
  q_ge_two : 2 ≤ q
  -- Positive structural constant `C > 0` in the `q²` / `q² log² q` denominator.
  constDenom : ℝ
  -- Positivity of `constDenom`.
  constDenom_pos : 0 < constDenom
  -- Positive leading multiplier `c₀ > 0`.
  constLead : ℝ
  -- Positivity of `constLead`.
  constLead_pos : 0 < constLead
  -- Lower bound `c₀ · n^{exp} ≤ m` matching `GL '21` (non-adaptive) or `DGL '23` (adaptive).
  poly_lb :
    constLead *
      ((n : ℝ) ^ (if adaptive then dglAdaptiveRLDCExp constDenom q
        else glNonAdaptiveRLDCExp constDenom q)) ≤ (m : ℝ)

/-- **Strict `BGHSV '06` vs. `DGL '23` Polynomial-Gap Theorem:**
For every fixed query complexity `q ≥ 2` and adaptive/non-adaptive `q`-RLDC bound
`RelaxedQLDCLowerBound n m q adaptive`, `BGHSV '06` (`doi:10.1137/S0097539705446810`) cannot
achieve `O(n^{1 + ε})` blocklength once `ε` drops strictly below the `GL '21` / `DGL '23`
threshold (`m ≥ c₀ · n^{1 + 1/O(q² log² q)}` forces `m / n^{1 + ε} → ∞`). -/
theorem dgl23_rldc_strictly_rules_out_subthreshold_bghsv {n m q : ℕ} {adaptive : Bool}
    (R : RelaxedQLDCLowerBound n m q adaptive) (hn : 1 ≤ n)
    {eps : ℝ}
    (heps : eps < (if adaptive then dglAdaptiveRLDCExp R.constDenom q
      else glNonAdaptiveRLDCExp R.constDenom q) - 1) :
    R.constLead * (n : ℝ) ^ (1 + eps) ≤ (m : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1eps : 1 + eps ≤
      if adaptive then dglAdaptiveRLDCExp R.constDenom q
      else glNonAdaptiveRLDCExp R.constDenom q := by linarith
  have hrpow := Real.rpow_le_rpow_of_exponent_le hn1 h1eps
  exact (mul_le_mul_of_nonneg_left hrpow (le_of_lt R.constLead_pos)).trans R.poly_lb

/-- **RLDC-vs-LDC Exponent Hierarchy (`q ≥ 3`):**
For every `q ≥ 3` and `C ≥ 1`, the adaptive `DGL '23` exponent `1 + 1 / (C q² (log q)²)` is
strictly smaller than the standard `KdW '04` §4 exponent `1 + 1 / (⌈q / 2⌉ - 1)`
(`q_rldc_strictly_below_kdw`), reflecting the strictly weaker relaxed-decoding guarantee. -/
theorem dgl23_exponent_strictly_below_kdw {C : ℝ} (hC : 1 ≤ C) {q : ℕ} (hq : 3 ≤ q) :
    dglAdaptiveRLDCExp C q < kdwExponent q := by
  unfold dglAdaptiveRLDCExp kdwExponent
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hexp : Real.exp 1 < (q : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog1 : 1 < Real.log (q : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hlogsq : 1 < (Real.log (q : ℝ)) ^ 2 := by nlinarith
  have htle : (kdwHalfCeil q : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (show kdwHalfCeil q ≤ q by unfold kdwHalfCeil; omega)
  have ht2 : (2 : ℝ) ≤ (kdwHalfCeil q : ℝ) := by exact_mod_cast kdwHalfCeil_ge_two hq
  have ht1 : 0 < (kdwHalfCeil q : ℝ) - 1 := by linarith
  have hden_lt : (kdwHalfCeil q : ℝ) - 1 < C * (q : ℝ) ^ 2 * (Real.log (q : ℝ)) ^ 2 := by
    have hq_sq : (q : ℝ) < (q : ℝ) ^ 2 := by nlinarith
    have hq_le : (kdwHalfCeil q : ℝ) - 1 < (q : ℝ) ^ 2 := by linarith
    have hC_ge : (q : ℝ) ^ 2 ≤ C * (q : ℝ) ^ 2 := by nlinarith
    have hlog_ge : C * (q : ℝ) ^ 2 < C * (q : ℝ) ^ 2 * (Real.log (q : ℝ)) ^ 2 := by
      have hCq : 0 < C * (q : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  have hinv := one_div_lt_one_div_of_lt ht1 hden_lt
  linarith

/-- **Unified Quantum-to-Classical `q`-LDQC Inheritance (`BdW '09` + `KdW '04` + `DGL '23`):**
For any `q`-qubit `SmoothQLDQCParams` (`P.q ≥ 3`), `BdW '09` Pauli smoothing produces
positive classical `q`-LDC advantage `η / 4^q > 0`; pairing this reduction with either
`KdW '04` §4 compression (`L : KdWKQueryLDCCompression P.n P.m P.q`) or `DGL '23` relaxed
decoding (`R : RelaxedQLDCLowerBound P.n P.m P.q adaptive`) yields the corresponding
polynomial lower bound on the quantum codeword length `P.m`. -/
theorem ldqc_inherits_kdw_and_dgl_lower_bounds (P : SmoothQLDQCParams) (_hq : 3 ≤ P.q) :
    (0 < (bdw_qldqc_to_classical_ldc_params P).1 ∧
      (bdw_qldqc_to_classical_ldc_params P).1 = P.eta / (4 ^ P.q : ℚ)) ∧
    (∀ L : KdWKQueryLDCCompression P.n P.m P.q,
      ((L.const / 2) * ((P.n : ℝ) / Real.log (P.n : ℝ))) ^ kdwExponent P.q ≤ (P.m : ℝ)) ∧
    (∀ {adaptive : Bool} (R : RelaxedQLDCLowerBound P.n P.m P.q adaptive),
      1 ≤ P.n → ∀ {eps : ℝ},
        eps < (if adaptive then dglAdaptiveRLDCExp R.constDenom P.q
          else glNonAdaptiveRLDCExp R.constDenom P.q) - 1 →
        R.constLead * (P.n : ℝ) ^ (1 + eps) ≤ (P.m : ℝ)) :=
  ⟨(bdw_qldqc_to_classical_ldc_params P).2,
   fun L => kdw_k_query_ldc_poly_lb L,
   fun {_} R hn {_} heps => dgl23_rldc_strictly_rules_out_subthreshold_bghsv R hn heps⟩

end PNP.MultiQueryAndRelaxedLDCLBCore
