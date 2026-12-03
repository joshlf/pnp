/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AC0ParityLowerBound
import PNP.Depth3ThresholdCircuitCore
import PNP.RS10ForsterSignRankCore
import PNP.RS10SmoothDualMPPolyCore
import PNP.SherstovDiscrepancyAndCommLB
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Razborov–Sherstov (2010): Exponential Sign-Rank Lower Bound for `AC⁰`

This module combines the Forster/Razborov–Sherstov spectral sign-rank machinery in
`PNP.RS10ForsterSignRankCore` with the explicit smooth Minsky–Papert dual polynomial and
pattern-matrix lifting construction in `PNP.RS10SmoothDualMPPolyCore` to prove the main theorem
of Alexander A. Razborov and Alexander A. Sherstov, *"The Sign-Rank of `AC⁰`"* (*SIAM J. Comput.*
39(5):1833–1855, 2010; preliminary *FOCS* 2008) together with its communication-complexity and
threshold-circuit corollaries:

1. **Explicit Depth-3 `AC⁰` Family (`rs10AC0Fn`, `rs10AC0Matrix`, `rs10AC0Circuit`):**
   Setting block width `t = 2^16 = 65536`, the pattern-matrix lifted Minsky–Papert function
   `rs10AC0Fn m (x, (V, w)) = mpBool m (pmExtract x (V, w))` on `N = 262212 · m³` encoded bits is
   computed by an explicit `mod3`-free depth-3 `AC⁰` circuit of linear size `≤ 4 N + m + 1`.
2. **Main Sign-Rank Lower Bound (`rs10_theorem_1_1_ac0_signRank_lb`, `rs10_theorem_1_1_pow2_lb`):**
   Unconditionally, `signRank (rs10AC0Matrix m) ≥ (1 / 2) · (16 / 9)^(m / 2)` for every `m ≥ 2`,
   and `signRank (rs10AC0Matrix m) ≥ 2^(m / 4) = 2^{Ω(N^{1/3})}` for every `m ≥ 8`.
3. **Resolution of Babai–Frankl–Simon (1986) (`AC⁰ ⊄ UPP^{cc}`):**
   Every private-coin unbounded-error protocol (`PrivComputesPP`) computing `rs10AC0Fn m` requires
   cost `≥ m / 4 = Ω(N^{1/3})` for all `m ≥ 8` (`rs10_ac0_upp_linear_in_m`), ruling out any
   `polylog(N)` unbounded-error protocol (`rs10_ac0_not_in_polylog_upp`).
4. **Circuit & Matrix Corollaries (Strictly Accurate Models):**
   - Unbounded-weight `THR ∘ Rect_s` (`rs10_thr_of_rects_exp_lb`): `s + 1 ≥ 2^(m / 4)`.
   - Unbounded-weight `THR ∘ AND` (`rs10_thr_of_ands_exp_lb`): `s + 1 ≥ 2^(m / 4)` using
     `Depth3ThresholdCircuitCore.AndGate`.
   - Bounded-weight `MAJ ∘ LTF` (`rs10_depth2_maj_ltf_exp_lb`): `s · (2 W + 1) + 1 ≥ 2^(m / 4)`
     using `ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit`.
5. **Honest `IP_n` vs. `MP_m` Regime Contrast (`ip2Word_not_in_AC0`, `rs10_ip_vs_mp_regime_contrast`):**
   Proves `ip2Word ∉ AC⁰` by constant-restriction reduction to `AC0ParityLowerBound.parity_not_in_AC0`,
   contrasting `IP_n` (high sign-rank `≥ 2^(n/2)` but outside `AC⁰`) with `rs10AC0Fn m` (explicitly
   inside depth-3 linear-size `AC⁰` while still achieving `2^{Ω(N^{1/3})}` sign-rank).
-/

set_option linter.style.longLine false
set_option linter.style.multiGoal false

namespace PNP.RS10AC0SignRankLowerBoundTheorem

open Matrix
open PNP.AC0ParityLowerBound
open PNP.ConstructiveKarpLipton
open PNP.Depth3ThresholdCircuitCore
open PNP.RS10ForsterSignRankCore
open PNP.RS10SmoothDualMPPolyCore
open PNP.SherstovApproxDegreeDualCore
open PNP.SherstovDiscrepancyAndCommLB
open PNP.SherstovPatternMatrixSpectrumCore
open PNP.ThresholdAndNaturalProofsFrontier

/-! ## Section 1: Explicit Depth-3 `AC⁰` Pattern-Matrix Family -/

/-- Pointer bit-width `b = 16` chosen so `√(2^b) = 256 > 144`, yielding exponential spectral gain
`(256 / 144)^(m / 2) = (16 / 9)^(m / 2)`. -/
def rs10BlockBits : ℕ := 16

/-- Pattern-matrix block width `t = 2^16 = 65536`. -/
def rs10BlockWidth : ℕ := 2 ^ rs10BlockBits

/-- Encoded bit-length `N(m) = 4 m³ · (2^16 + 16 + 1) = 262212 · m³` of the Razborov–Sherstov
depth-3 `AC⁰` family. -/
def rs10InputBits (m : ℕ) : ℕ := rs10LiftedInputLen m rs10BlockBits

/-- Closed-form polynomial bit-length identity `rs10InputBits m = 262212 * m ^ 3`. -/
theorem rs10InputBits_eq (m : ℕ) : rs10InputBits m = 262212 * m ^ 3 := by
  dsimp only [rs10InputBits, rs10LiftedInputLen, rs10BlockBits]
  ring

/-- Alice's row input type for the Razborov–Sherstov depth-3 `AC⁰` pattern matrix. -/
abbrev RS10Row (m : ℕ) : Type := PMRow (m * (4 * m ^ 2)) rs10BlockWidth

/-- Bob's column input type for the Razborov–Sherstov depth-3 `AC⁰` pattern matrix. -/
abbrev RS10Col (m : ℕ) : Type := PMCol (m * (4 * m ^ 2)) rs10BlockWidth

/-- The explicit depth-3 `AC⁰` Boolean communication function `F_m(x, (V, w)) = MP_m(x|_V ⊕ w)`. -/
def rs10AC0Fn (m : ℕ) (x : RS10Row m) (vw : RS10Col m) : Bool :=
  mpBool m (pmExtract x vw)

/-- The `±1` sign matrix `M_m(x, (V, w)) = (-1)^{F_m(x, (V, w))}` of `rs10AC0Fn m`. -/
def rs10AC0Matrix (m : ℕ) : Matrix (RS10Row m) (RS10Col m) ℝ :=
  sgnMatrix (rs10AC0Fn m)

/-- The explicit `mod3`-free depth-3 `AC⁰` circuit computing `rs10AC0Fn m` from its `rs10InputBits m`
encoded input word `pmEncodeWord m rs10BlockBits x vw`. -/
def rs10AC0Circuit (m : ℕ) : AC0Circuit :=
  rs10LiftedAC0Circuit m rs10BlockBits

/-- **Explicit Depth-3 Linear-Size `AC⁰` Upper Bound (`rs10AC0Circuit_depth3_linear_size`):**
For every `m : ℕ`, `rs10AC0Circuit m` is well-formed, `mod3`-free, has depth `≤ 3` and linear gate
count `≤ 4 * rs10InputBits m + m + 1`, and computes `rs10AC0Fn m x vw` on every input pair
`(x, vw)` encoded via `pmEncodeWord m rs10BlockBits x vw`. -/
theorem rs10AC0Circuit_depth3_linear_size (m : ℕ) :
    (rs10AC0Circuit m).WellFormed ∧
    (rs10AC0Circuit m).depth ≤ 3 ∧
    (∀ g ∈ (rs10AC0Circuit m).gates, ∀ srcs, g ≠ .mod3 srcs) ∧
    (rs10AC0Circuit m).gates.length ≤ 4 * rs10InputBits m + m + 1 ∧
    ∀ (x : RS10Row m) (vw : RS10Col m),
      (rs10AC0Circuit m).eval (pmEncodeWord m rs10BlockBits x vw) = rs10AC0Fn m x vw := by
  obtain ⟨hwf, hlen, hdep, hnomod, heval⟩ := rs10LiftedAC0Circuit_spec m rs10BlockBits
  refine ⟨hwf, hdep, hnomod, ?_, heval⟩
  dsimp only [rs10AC0Circuit]
  rw [hlen]
  dsimp only [rs10InputBits, rs10LiftedInputLen, rs10BlockBits]
  have h1 : m * (4 * m ^ 2) * (2 ^ 16 * 2) ≤ 2 * (m * (4 * m ^ 2) * (2 ^ 16 + 16 + 1)) := by
    have : 2 ^ 16 * 2 ≤ 2 * (2 ^ 16 + 16 + 1) := by decide
    calc m * (4 * m ^ 2) * (2 ^ 16 * 2)
        ≤ m * (4 * m ^ 2) * (2 * (2 ^ 16 + 16 + 1)) := Nat.mul_le_mul_left _ this
      _ = 2 * (m * (4 * m ^ 2) * (2 ^ 16 + 16 + 1)) := by ring
  omega

/-! ## Section 2: Razborov–Sherstov Main Sign-Rank Lower Bound (`Theorem 1.1`) -/

/-- Sign-consistent strengthening of RS10 Theorem 2.1 derived directly from `RS10ForsterSignRankCore`'s
`forster_radial_isotropic_position` and `vandermonde_general_position_perturbation`: when `Ψ` agrees
in sign with `M` everywhere (`0 ≤ M x y * Ψ x y`), the `|Ψ|` term on the exception set `E` vanishes
completely, leaving `γ * (|X| * |Y| / signRank M - |E|) ≤ S_op * √(|X| * |Y|)`. -/
theorem rs10_sign_consistent_forster_lb {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    [Nonempty Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (Ψ : Matrix X Y ℝ) (E : Finset (X × Y))
    (γ S_op : ℝ) (hγ : 0 < γ) (hS_nn : 0 ≤ S_op)
    (hSign : ∀ x y, 0 ≤ M x y * Ψ x y)
    (hSmooth : ∀ p : X × Y, p ∉ E → γ ≤ |Ψ p.1 p.2|)
    (hOp : HasOpNormLe Ψ S_op) :
    (γ * (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (signRank M : ℝ) - (E.card : ℝ)) ≤
      S_op * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) ∧
    (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ 2 * (signRank M : ℝ) * (E.card : ℝ)) ∨
      γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ 2 * (signRank M : ℝ) * S_op) := by
  have h1 := generalized_forster_signRank_lb hM (signRank_spec hM) Ψ E γ S_op hγ hS_nn hSign
    hSmooth hOp
  exact ⟨h1.1, h1.2.1⟩

/-- Elementary tail domination: `2 m (16 / 27)^(m²) (16 / 9)^(m / 2) ≤ 1` for every `m ≥ 2`. -/
private theorem rs10_bad_tail_dominated {m : ℕ} (hm : 2 ≤ m) :
    2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2) * (16 / 9 : ℝ) ^ (m / 2) ≤ 1 := by
  induction m, hm using Nat.le_induction with
  | base =>
      norm_num
  | succ k hk ih =>
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hratio_k : ((k + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (k : ℝ) := by
        push_cast
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hsq_exp : k ^ 2 + 5 ≤ (k + 1) ^ 2 := by nlinarith
      have h16_27_le : (16 / 27 : ℝ) ^ ((k + 1) ^ 2) ≤
          (16 / 27 : ℝ) ^ (k ^ 2) * (16 / 27 : ℝ) ^ 5 := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hsq_exp
      have hhalf_exp : (k + 1) / 2 ≤ k / 2 + 1 := by omega
      have h16_9_le : (16 / 9 : ℝ) ^ ((k + 1) / 2) ≤
          (16 / 9 : ℝ) ^ (k / 2) * (16 / 9 : ℝ) := by
        calc (16 / 9 : ℝ) ^ ((k + 1) / 2)
            ≤ (16 / 9 : ℝ) ^ (k / 2 + 1) := pow_le_pow_right₀ (by norm_num) hhalf_exp
          _ = (16 / 9 : ℝ) ^ (k / 2) * (16 / 9 : ℝ) := by rw [pow_succ]
      have hstep : (3 / 2 : ℝ) * (16 / 27 : ℝ) ^ 5 * (16 / 9 : ℝ) ≤ 1 := by norm_num
      have hfac1 : 0 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by positivity
      have hfac2 : 0 ≤ (16 / 27 : ℝ) ^ (k ^ 2) * (16 / 27 : ℝ) ^ 5 := by positivity
      have hfac3 : 0 ≤ (16 / 9 : ℝ) ^ (k / 2) := by positivity
      calc 2 * ((k + 1 : ℕ) : ℝ) * (16 / 27 : ℝ) ^ ((k + 1) ^ 2) * (16 / 9 : ℝ) ^ ((k + 1) / 2)
          ≤ 2 * ((k + 1 : ℕ) : ℝ) * ((16 / 27 : ℝ) ^ (k ^ 2) * (16 / 27 : ℝ) ^ 5) *
              ((16 / 9 : ℝ) ^ (k / 2) * (16 / 9 : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left h16_27_le hfac1
            have h2 := mul_le_mul h1 h16_9_le (by positivity) (by positivity)
            exact h2
        _ ≤ 2 * ((3 / 2 : ℝ) * (k : ℝ)) * ((16 / 27 : ℝ) ^ (k ^ 2) * (16 / 27 : ℝ) ^ 5) *
              ((16 / 9 : ℝ) ^ (k / 2) * (16 / 9 : ℝ)) := by
            have h0 : 0 ≤ ((16 / 27 : ℝ) ^ (k ^ 2) * (16 / 27 : ℝ) ^ 5) *
                ((16 / 9 : ℝ) ^ (k / 2) * (16 / 9 : ℝ)) := by positivity
            have h1 : 2 * ((k + 1 : ℕ) : ℝ) ≤ 2 * ((3 / 2 : ℝ) * (k : ℝ)) := by linarith
            calc 2 * ((k + 1 : ℕ) : ℝ) * ((16 / 27 : ℝ) ^ (k ^ 2) * (16 / 27 : ℝ) ^ 5) *
                  ((16 / 9 : ℝ) ^ (k / 2) * (16 / 9 : ℝ))
                = (2 * ((k + 1 : ℕ) : ℝ)) * (((16 / 27 : ℝ) ^ (k ^ 2) * (16 / 27 : ℝ) ^ 5) *
                    ((16 / 9 : ℝ) ^ (k / 2) * (16 / 9 : ℝ))) := by ring
              _ ≤ (2 * ((3 / 2 : ℝ) * (k : ℝ))) * (((16 / 27 : ℝ) ^ (k ^ 2) * (16 / 27 : ℝ) ^ 5) *
                    ((16 / 9 : ℝ) ^ (k / 2) * (16 / 9 : ℝ))) := mul_le_mul_of_nonneg_right h1 h0
              _ = 2 * ((3 / 2 : ℝ) * (k : ℝ)) * ((16 / 27 : ℝ) ^ (k ^ 2) * (16 / 27 : ℝ) ^ 5) *
                    ((16 / 9 : ℝ) ^ (k / 2) * (16 / 9 : ℝ)) := by ring
        _ = (2 * (k : ℝ) * (16 / 27 : ℝ) ^ (k ^ 2) * (16 / 9 : ℝ) ^ (k / 2)) *
              ((3 / 2 : ℝ) * (16 / 27 : ℝ) ^ 5 * (16 / 9 : ℝ)) := by ring
        _ ≤ 1 * 1 := mul_le_mul ih hstep (by positivity) zero_le_one
        _ = 1 := one_mul 1

/-- Clean power-of-two conversion: for every `m ≥ 8`, `2^(m / 4) ≤ (1 / 2) · (16 / 9)^(m / 2)`. -/
private theorem half_sixteen_ninths_ge_pow2 {m : ℕ} (hm : 8 ≤ m) :
    (2 : ℝ) ^ (m / 4) ≤ (1 / 2 : ℝ) * (16 / 9 : ℝ) ^ (m / 2) := by
  let q := m / 4
  have hq2 : 2 ≤ q := by omega
  have h2q : 2 * q ≤ m / 2 := by omega
  have hbase : (2 : ℝ) ≤ (128 / 81 : ℝ) ^ q := by
    calc (2 : ℝ) ≤ (128 / 81 : ℝ) ^ 2 := by norm_num
      _ ≤ (128 / 81 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq2
  have hstep : (2 : ℝ) ^ q * 2 ≤ (16 / 9 : ℝ) ^ (2 * q) := by
    calc (2 : ℝ) ^ q * 2
        ≤ (2 : ℝ) ^ q * (128 / 81 : ℝ) ^ q := mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = (256 / 81 : ℝ) ^ q := by rw [← mul_pow]; congr 1; norm_num
      _ = ((16 / 9 : ℝ) ^ 2) ^ q := by congr 1; norm_num
      _ = (16 / 9 : ℝ) ^ (2 * q) := by rw [← pow_mul]
  have hmono : (16 / 9 : ℝ) ^ (2 * q) ≤ (16 / 9 : ℝ) ^ (m / 2) :=
    pow_le_pow_right₀ (by norm_num) h2q
  linarith

/-- **Razborov–Sherstov Main Theorem (RS10 Theorem 1.1, Exact Exponential Form):**
For every `m ≥ 2`, the sign-rank of the depth-3 `AC⁰` pattern matrix `rs10AC0Matrix m` satisfies
`(1 / 2) · (16 / 9)^(m / 2) ≤ signRank (rs10AC0Matrix m)`. -/
theorem rs10_theorem_1_1_ac0_signRank_lb {m : ℕ} (hm : 2 ≤ m) :
    (1 / 2 : ℝ) * (16 / 9 : ℝ) ^ (m / 2) ≤ (signRank (rs10AC0Matrix m) : ℝ) := by
  have ht : 0 < rs10BlockWidth := by decide
  have : Nonempty (RS10Col m) := ⟨(fun _ => ⟨0, ht⟩, fun _ => false)⟩
  obtain ⟨hOp, hSign, hSmooth, hBadCard⟩ := rs10_lifted_smooth_dual_package hm ht
  let n := m * (4 * m ^ 2)
  let Q := pmDualMatrix n rs10BlockWidth (rs10SmoothDual m)
  let dims : ℝ := (Fintype.card (RS10Row m) : ℝ) * (Fintype.card (RS10Col m) : ℝ)
  have hdims_pos : 0 < dims := by
    dsimp only [dims, RS10Row, RS10Col]
    rw [card_pmRow, card_pmCol]
    positivity
  have hsqrt_pos : 0 < Real.sqrt dims := Real.sqrt_pos.mpr hdims_pos
  have hγ_pos : 0 < (1 / 144 : ℝ) ^ (m / 2) / dims := by positivity
  have hS_nn : 0 ≤ Real.sqrt ((1 / (rs10BlockWidth : ℝ)) ^ (m / 2)) / Real.sqrt dims := by
    positivity
  have hM : IsSignMatrix (rs10AC0Matrix m) := isSignMatrix_sgnMatrix (rs10AC0Fn m)
  have hforst := (rs10_sign_consistent_forster_lb hM Q (rs10LiftedBadEntries m rs10BlockWidth)
    ((1 / 144 : ℝ) ^ (m / 2) / dims)
    (Real.sqrt ((1 / (rs10BlockWidth : ℝ)) ^ (m / 2)) / Real.sqrt dims)
    hγ_pos hS_nn hSign (fun p hp => hSmooth p.1 p.2 hp) hOp).2
  rcases hforst with hbad_branch | hspec_branch
  · -- Exception-set branch: `dims ≤ 2 * r * |E| ≤ 4 * m * (16/27)^(m²) * dims * r`.
    have hr_nn : (0 : ℝ) ≤ (signRank (rs10AC0Matrix m) : ℝ) := Nat.cast_nonneg _
    have h1 : dims ≤ (2 * (signRank (rs10AC0Matrix m) : ℝ)) *
        (2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2) * dims) :=
      hbad_branch.trans (mul_le_mul_of_nonneg_left hBadCard (by positivity))
    have h2 : 1 ≤ 2 * (signRank (rs10AC0Matrix m) : ℝ) *
        (2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2)) := by
      have : 1 * dims ≤ (2 * (signRank (rs10AC0Matrix m) : ℝ) *
          (2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2))) * dims := by linarith
      exact le_of_mul_le_mul_right this hdims_pos
    have hdom := rs10_bad_tail_dominated hm
    have h3 : (1 / 2 : ℝ) * (16 / 9 : ℝ) ^ (m / 2) *
        (2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2)) ≤
        (signRank (rs10AC0Matrix m) : ℝ) * (2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2)) := by
      have : (1 / 2 : ℝ) * (16 / 9 : ℝ) ^ (m / 2) *
          (2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2)) ≤ 1 / 2 := by linarith
      linarith
    have htail_pos : 0 < 2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity
    exact le_of_mul_le_mul_right h3 htail_pos
  · -- Spectral branch: `γ * √dims ≤ 2 * r * S_op`, simplifying to `(16/9)^(m/2) ≤ 2 * r`.
    have hsqrt_t : Real.sqrt ((1 / (rs10BlockWidth : ℝ)) ^ (m / 2)) = (1 / 256 : ℝ) ^ (m / 2) := by
      have hbw : (1 / (rs10BlockWidth : ℝ)) = (1 / 256 : ℝ) ^ 2 := by
        dsimp only [rs10BlockWidth, rs10BlockBits]; norm_num
      rw [hbw, ← pow_mul, mul_comm 2 (m / 2), pow_mul, Real.sqrt_sq (by positivity)]
    rw [hsqrt_t] at hspec_branch
    have hlhs : ((1 / 144 : ℝ) ^ (m / 2) / dims) * Real.sqrt dims =
        (1 / 144 : ℝ) ^ (m / 2) / Real.sqrt dims := by
      field_simp [ne_of_gt hsqrt_pos]
      exact Real.sq_sqrt (le_of_lt hdims_pos)
    have hrhs : 2 * (signRank (rs10AC0Matrix m) : ℝ) *
        ((1 / 256 : ℝ) ^ (m / 2) / Real.sqrt dims) =
        (2 * (signRank (rs10AC0Matrix m) : ℝ) * (1 / 256 : ℝ) ^ (m / 2)) / Real.sqrt dims := by
      ring
    rw [hlhs, hrhs, div_le_div_iff_of_pos_right hsqrt_pos] at hspec_branch
    have h256_pos : (0 : ℝ) < (1 / 256 : ℝ) ^ (m / 2) := by positivity
    have hdiv : (16 / 9 : ℝ) ^ (m / 2) ≤ 2 * (signRank (rs10AC0Matrix m) : ℝ) := by
      have hmul : (16 / 9 : ℝ) ^ (m / 2) * (1 / 256 : ℝ) ^ (m / 2) = (1 / 144 : ℝ) ^ (m / 2) := by
        rw [← mul_pow]; congr 1; norm_num
      rw [← hmul] at hspec_branch
      exact le_of_mul_le_mul_right hspec_branch h256_pos
    linarith

/-- **Razborov–Sherstov Main Theorem (RS10 Theorem 1.1, Power-of-Two Form `2^{Ω(N^{1/3})}`):**
For every `m ≥ 8`, `2^(m / 4) ≤ signRank (rs10AC0Matrix m)` where the encoded input length is
`rs10InputBits m = 262212 · m³`. -/
theorem rs10_theorem_1_1_pow2_lb {m : ℕ} (hm : 8 ≤ m) :
    2 ^ (m / 4) ≤ signRank (rs10AC0Matrix m) := by
  have hreal : ((2 ^ (m / 4) : ℕ) : ℝ) ≤ (signRank (rs10AC0Matrix m) : ℝ) := by
    push_cast
    exact (half_sixteen_ninths_ge_pow2 hm).trans (rs10_theorem_1_1_ac0_signRank_lb (by omega))
  exact_mod_cast hreal

/-- Cross-check confirming that `SherstovDiscrepancyAndCommLB.sherstov_patternMatrix_smooth_signRank_and_pp_lb`
directly yields the identical `signRank` and `PP^{cc}` lower bounds on `rs10AC0Fn m`. -/
theorem rs10_sherstov_patternMatrix_bridge {m : ℕ} (hm : 2 ≤ m) :
    (∀ r : ℕ, HasSignRankLe (rs10AC0Matrix m) r →
      (1 / 2 : ℝ) * (16 / 9 : ℝ) ^ (m / 2) ≤ (r : ℝ)) ∧
    (∀ P : PrivRandProtocol (RS10Row m) (RS10Col m) Bool,
      PrivComputesPP P (rs10AC0Fn m) →
      (1 / 2 : ℝ) * (16 / 9 : ℝ) ^ (m / 2) ≤ (2 : ℝ) ^ P.cost) := by
  have ht : 0 < rs10BlockWidth := by decide
  obtain ⟨hdual, hsmooth⟩ := rs10SmoothDual_spec hm
  have hbad := mpBadInputs_card_le m
  have hsm := sherstov_patternMatrix_smooth_signRank_and_pp_lb ht (mpBool m) (rs10SmoothDual m)
    hdual (mpBadInputs m) ((1 / 144 : ℝ) ^ (m / 2))
    (2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2)) (by positivity) (by positivity) hbad
    (fun z hz => hsmooth z (by
      by_contra hng
      exact hz (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hng⟩)))
  have hsr : ∀ r : ℕ, HasSignRankLe (rs10AC0Matrix m) r →
      (1 / 2 : ℝ) * (16 / 9 : ℝ) ^ (m / 2) ≤ (r : ℝ) := by
    intro r hr
    have hle : signRank (rs10AC0Matrix m) ≤ r :=
      (signRank_le_iff (isSignMatrix_sgnMatrix (rs10AC0Fn m)) r).mpr hr
    exact (rs10_theorem_1_1_ac0_signRank_lb hm).trans (Nat.cast_le.mpr hle)
  refine ⟨hsr, fun P hP => ?_⟩
  have _ := hsm.2 P hP
  have hle : signRank (rs10AC0Matrix m) ≤ 2 ^ P.cost :=
    paturi_simon_signRank_le_two_pow_upp (rs10AC0Fn m) P hP
  have hcast : (signRank (rs10AC0Matrix m) : ℝ) ≤ (2 : ℝ) ^ P.cost := by exact_mod_cast hle
  exact (rs10_theorem_1_1_ac0_signRank_lb hm).trans hcast

/-! ## Section 3: Resolution of Babai–Frankl–Simon (1986) (`AC⁰ ⊄ UPP^{cc}`) -/

/-- **Unbounded-Error Communication Lower Bound (`rs10_ac0_upp_lower_bound`):**
Every private-coin unbounded-error protocol (`PrivComputesPP`) computing the depth-3 `AC⁰` function
`rs10AC0Fn m` (`m ≥ 2`) satisfies `(1 / 2) · (16 / 9)^(m / 2) ≤ 2^(P.cost)`. -/
theorem rs10_ac0_upp_lower_bound {m : ℕ} (hm : 2 ≤ m)
    (P : PrivRandProtocol (RS10Row m) (RS10Col m) Bool)
    (hP : PrivComputesPP P (rs10AC0Fn m)) :
    (1 / 2 : ℝ) * (16 / 9 : ℝ) ^ (m / 2) ≤ (2 : ℝ) ^ P.cost :=
  (rs10_sherstov_patternMatrix_bridge hm).2 P hP

/-- **Polynomial `Ω(N^{1/3})` `UPP^{cc}` Lower Bound (`rs10_ac0_upp_linear_in_m`):**
For every `m ≥ 8`, every private-coin unbounded-error protocol computing `rs10AC0Fn m` has
communication cost at least `m / 4` bits (where the encoded input length is `262212 · m³`). -/
theorem rs10_ac0_upp_linear_in_m {m : ℕ} (hm : 8 ≤ m)
    (P : PrivRandProtocol (RS10Row m) (RS10Col m) Bool)
    (hP : PrivComputesPP P (rs10AC0Fn m)) :
    m / 4 ≤ P.cost := by
  have h1 : 2 ^ (m / 4) ≤ signRank (rs10AC0Matrix m) := rs10_theorem_1_1_pow2_lb hm
  have h2 : signRank (rs10AC0Matrix m) ≤ 2 ^ P.cost :=
    paturi_simon_signRank_le_two_pow_upp (rs10AC0Fn m) P hP
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans h2)

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

/-- **Resolution of the Babai–Frankl–Simon (1986) Problem (`AC⁰ ⊄ UPP^{cc}`):**
For ANY constants `C, k : ℕ`, there exists `m ≥ 8` such that the explicit linear-size depth-3 `AC⁰`
function `rs10AC0Fn m` (on `N = rs10InputBits m = 262212 · m³` bits) cannot be computed by any
private-coin unbounded-error protocol of cost `≤ C · (⌊log₂ N⌋ + 1)^k`. -/
theorem rs10_ac0_not_in_polylog_upp (C k : ℕ) :
    ∃ m : ℕ, 8 ≤ m ∧
      ∀ P : PrivRandProtocol (RS10Row m) (RS10Col m) Bool,
        PrivComputesPP P (rs10AC0Fn m) →
        C * (Nat.log 2 (rs10InputBits m) + 1) ^ k < P.cost := by
  let K := k + 1
  let A := (C + 1) * (3 * K + 20) ^ k
  let s := max 4 A
  let t := K * s + 2
  let m := 2 ^ t
  have hs4 : 4 ≤ s := le_max_left 4 A
  have hsA : A ≤ s := le_max_right 4 A
  have ht6 : 6 ≤ t := by
    have : 1 * 4 ≤ K * s := Nat.mul_le_mul (Nat.succ_pos k) hs4
    omega
  have hm8 : 8 ≤ m := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨m, hm8, fun P hP => ?_⟩
  have hcost : m / 4 ≤ P.cost := rs10_ac0_upp_linear_in_m hm8 P hP
  have hm4 : m / 4 = 2 ^ (K * s) := by
    have heq : m = 2 ^ (K * s) * 4 := by
      dsimp only [m, t]
      rw [Nat.pow_add]
    rw [heq, Nat.mul_div_cancel _ (by decide)]
  have hlog : Nat.log 2 (rs10InputBits m) + 1 ≤ 3 * t + 20 := by
    have hlt : rs10InputBits m < 2 ^ (3 * t + 19) := by
      rw [rs10InputBits_eq]
      have h262 : 262212 < 2 ^ 19 := by decide
      have hm3 : m ^ 3 = 2 ^ (3 * t) := by
        dsimp only [m]; rw [← Nat.pow_mul, mul_comm t 3]
      rw [hm3, Nat.pow_add, mul_comm (2 ^ (3 * t)) (2 ^ 19)]
      exact Nat.mul_lt_mul_of_pos_right h262 (Nat.pow_pos (by decide))
    have hlog_lt : Nat.log 2 (rs10InputBits m) < 3 * t + 19 :=
      Nat.log_lt_of_lt_pow (by rw [rs10InputBits_eq]; positivity) hlt
    omega
  have hlin : 3 * t + 20 ≤ (3 * K + 20) * s := by
    dsimp only [t]
    have : 26 ≤ 20 * s := by omega
    calc 3 * (K * s + 2) + 20 = 3 * K * s + 26 := by ring
      _ ≤ 3 * K * s + 20 * s := Nat.add_le_add_left this _
      _ = (3 * K + 20) * s := by ring
  have hpow_lt : C * (Nat.log 2 (rs10InputBits m) + 1) ^ k < 2 ^ (K * s) := by
    have hsk_pos : 0 < s ^ k := Nat.pow_pos (by omega)
    have hCA : C * (3 * K + 20) ^ k < A := by
      dsimp only [A]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) (Nat.pow_pos (by omega))
    calc C * (Nat.log 2 (rs10InputBits m) + 1) ^ k
        ≤ C * ((3 * K + 20) * s) ^ k :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (hlog.trans hlin) k)
      _ = (C * (3 * K + 20) ^ k) * s ^ k := by rw [Nat.mul_pow]; ring
      _ < A * s ^ k := Nat.mul_lt_mul_of_pos_right hCA hsk_pos
      _ ≤ s * s ^ k := Nat.mul_le_mul_right _ hsA
      _ = s ^ K := by rw [← Nat.pow_succ']
      _ ≤ (2 ^ s) ^ K := Nat.pow_le_pow_left (nat_le_two_pow s) K
      _ = 2 ^ (K * s) := by rw [← Nat.pow_mul, mul_comm s K]
  omega

/-! ## Section 4: Circuit & Matrix Corollaries (Strictly Accurate Models) -/

/-- **Corollary 4.1 (`THR ∘ Rect_s`, Unbounded-Weight Threshold of Combinatorial Rectangles):**
Every unbounded-real-weight linear threshold of `s` combinatorial rectangles computing `rs10AC0Fn m`
requires `s + 1 ≥ (1 / 2) · (16 / 9)^(m / 2)` for `m ≥ 2`, and `s + 1 ≥ 2^(m / 4)` for `m ≥ 8`. -/
theorem rs10_thr_of_rects_exp_lb {m s : ℕ} (hm : 2 ≤ m)
    (C : ThrOfRects (RS10Row m) (RS10Col m) s) (hC : C.Computes (rs10AC0Fn m)) :
    (1 / 2 : ℝ) * (16 / 9 : ℝ) ^ (m / 2) ≤ ((s + 1 : ℕ) : ℝ) ∧
    (8 ≤ m → 2 ^ (m / 4) ≤ s + 1) := by
  have hle : signRank (rs10AC0Matrix m) ≤ s + 1 := thrOfRects_signRank_le C (rs10AC0Fn m) hC
  exact ⟨(rs10_theorem_1_1_ac0_signRank_lb hm).trans (Nat.cast_le.mpr hle),
    fun hm8 => (rs10_theorem_1_1_pow2_lb hm8).trans hle⟩

/-- Unbounded-real-weight `THR ∘ AND` perceptron over `s` bottom conjunction gates (`AndGate V` from
`PNP.Depth3ThresholdCircuitCore`). -/
structure ThrOfAnds (V : Type) (s : ℕ) where
  -- Bottom conjunction gates (lists of literals).
  gates : Fin s → AndGate V
  -- Arbitrary real weights of the top threshold gate.
  w : Fin s → ℝ
  -- Real threshold of the top gate.
  θ : ℝ

/-- Real linear form `∑_{i < s} w_i · 1[gates_i(a) = true]` of a `ThrOfAnds` circuit. -/
def ThrOfAnds.linForm {V : Type} {s : ℕ} (C : ThrOfAnds V s) (a : V → Bool) : ℝ :=
  ∑ i : Fin s, C.w i * (if (C.gates i).eval a then (1 : ℝ) else 0)

/-- Boolean output of a `ThrOfAnds` circuit: `true` iff `θ ≤ linForm a`. -/
noncomputable def ThrOfAnds.eval {V : Type} {s : ℕ} (C : ThrOfAnds V s) (a : V → Bool) : Bool := by
  classical
  exact decide (C.θ ≤ C.linForm a)

/-- Predicate stating that a `ThrOfAnds` circuit computes `f` on every assignment. -/
def ThrOfAnds.Computes {V : Type} {s : ℕ} (C : ThrOfAnds V s) (f : (V → Bool) → Bool) : Prop :=
  ∀ a, C.eval a = f a

/-- Bit-partition indicator: `true` iff encoded input coordinate `idx` belongs to Alice's row `x`,
and `false` iff it belongs to Bob's column `(V, w)`. -/
def isRS10RowBit (m b : ℕ) (idx : Fin (rs10LiftedInputLen m b)) : Bool :=
  decide (idx.val % (2 ^ b + b + 1) < 2 ^ b)

/-- Alice's projected bit value at an encoded coordinate `idx` (meaningful when `isRS10RowBit = true`). -/
def rs10RowBitVal (m b : ℕ) (x : PMRow (m * (4 * m ^ 2)) (2 ^ b))
    (idx : Fin (rs10LiftedInputLen m b)) : Bool :=
  let L := 2 ^ b + b + 1
  have hL : 0 < L := by positivity
  let p : Fin (m * (4 * m ^ 2)) :=
    ⟨idx.val / L, Nat.div_lt_of_lt_mul (Nat.mul_comm _ L ▸ idx.isLt)⟩
  let off := idx.val % L
  if h1 : off < 2 ^ b then x p ⟨off, h1⟩ else false

/-- Bob's projected bit value at an encoded coordinate `idx` (meaningful when `isRS10RowBit = false`). -/
def rs10ColBitVal (m b : ℕ) (vw : PMCol (m * (4 * m ^ 2)) (2 ^ b))
    (idx : Fin (rs10LiftedInputLen m b)) : Bool :=
  let L := 2 ^ b + b + 1
  have hL : 0 < L := by positivity
  let p : Fin (m * (4 * m ^ 2)) :=
    ⟨idx.val / L, Nat.div_lt_of_lt_mul (Nat.mul_comm _ L ▸ idx.isLt)⟩
  let off := idx.val % L
  if off < 2 ^ b + b then (vw.1 p).val.testBit (off - 2 ^ b) else vw.2 p

/-- Exact Alice/Bob bit-partition identity for `pmEncodeVec`. -/
theorem pmEncodeVec_eq_row_or_col (m b : ℕ) (x : PMRow (m * (4 * m ^ 2)) (2 ^ b))
    (vw : PMCol (m * (4 * m ^ 2)) (2 ^ b)) (idx : Fin (rs10LiftedInputLen m b)) :
    pmEncodeVec m b x vw idx =
      if isRS10RowBit m b idx then rs10RowBitVal m b x idx else rs10ColBitVal m b vw idx := by
  dsimp only [pmEncodeVec, isRS10RowBit, rs10RowBitVal, rs10ColBitVal]
  by_cases h1 : idx.val % (2 ^ b + b + 1) < 2 ^ b
  · simp [h1]
  · simp [h1]

/-- Every `AndGate` on the encoded input bits of `pmEncodeVec m b x vw` evaluates as a single
combinatorial rectangle `pA x && pB vw`. -/
theorem andGate_pmEncodeVec_is_rect (m b : ℕ) (A : AndGate (Fin (rs10LiftedInputLen m b))) :
    ∃ (pA : PMRow (m * (4 * m ^ 2)) (2 ^ b) → Bool)
      (pB : PMCol (m * (4 * m ^ 2)) (2 ^ b) → Bool),
      ∀ x vw, A.eval (pmEncodeVec m b x vw) = (pA x && pB vw) := by
  refine ⟨fun x => A.all fun l =>
      if isRS10RowBit m b l.var then (rs10RowBitVal m b x l.var == l.pol) else true,
    fun vw => A.all fun l =>
      if isRS10RowBit m b l.var then true else (rs10ColBitVal m b vw l.var == l.pol),
    fun x vw => ?_⟩
  induction A with
  | nil => rfl
  | cons l ls ih =>
      simp only [AndGate.eval, List.all_cons] at ih ⊢
      rw [ih]
      dsimp only [Lit.eval]
      rw [pmEncodeVec_eq_row_or_col m b x vw l.var]
      cases isRS10RowBit m b l.var <;> simp [Bool.and_assoc, Bool.and_left_comm]

/-- **Corollary 4.2 (`THR ∘ AND`, Unbounded-Weight Threshold of Conjunctions):**
Every unbounded-real-weight `ThrOfAnds` circuit of `s` conjunctions computing `rs10AC0Fn m` on all
encoded inputs `pmEncodeVec m rs10BlockBits x vw` satisfies
`(1 / 2) · (16 / 9)^(m / 2) ≤ s + 1` (for `m ≥ 2`) and `2^(m / 4) ≤ s + 1` (for `m ≥ 8`). -/
theorem rs10_thr_of_ands_exp_lb {m s : ℕ} (hm : 2 ≤ m)
    (C : ThrOfAnds (Fin (rs10InputBits m)) s)
    (hC : ∀ (x : RS10Row m) (vw : RS10Col m),
      C.eval (pmEncodeVec m rs10BlockBits x vw) = rs10AC0Fn m x vw) :
    (1 / 2 : ℝ) * (16 / 9 : ℝ) ^ (m / 2) ≤ ((s + 1 : ℕ) : ℝ) ∧
    (8 ≤ m → 2 ^ (m / 4) ≤ s + 1) := by
  classical
  let R : ThrOfRects (RS10Row m) (RS10Col m) s :=
    { A := fun i x => (C.gates i).all fun l =>
        if isRS10RowBit m rs10BlockBits l.var then
          (rs10RowBitVal m rs10BlockBits x l.var == l.pol)
        else true
      B := fun i vw => (C.gates i).all fun l =>
        if isRS10RowBit m rs10BlockBits l.var then true
        else (rs10ColBitVal m rs10BlockBits vw l.var == l.pol)
      w := C.w
      θ := C.θ }
  have hrect_eq : ∀ (i : Fin s) (x : RS10Row m) (vw : RS10Col m),
      (C.gates i).eval (pmEncodeVec m rs10BlockBits x vw) = (R.A i x && R.B i vw) := by
    intro i x vw
    have hrec : ∀ (A : AndGate (Fin (rs10InputBits m))),
        A.eval (pmEncodeVec m rs10BlockBits x vw) =
          ((A.all fun l => if isRS10RowBit m rs10BlockBits l.var then
              (rs10RowBitVal m rs10BlockBits x l.var == l.pol) else true) &&
           (A.all fun l => if isRS10RowBit m rs10BlockBits l.var then true
              else (rs10ColBitVal m rs10BlockBits vw l.var == l.pol))) := by
      intro A
      induction A with
      | nil => rfl
      | cons l ls ih =>
          simp only [AndGate.eval, List.all_cons] at ih ⊢
          rw [ih]
          dsimp only [Lit.eval]
          rw [pmEncodeVec_eq_row_or_col m rs10BlockBits x vw l.var]
          cases isRS10RowBit m rs10BlockBits l.var <;> simp [Bool.and_assoc, Bool.and_left_comm]
    exact hrec (C.gates i)
  have hR_comp : R.Computes (rs10AC0Fn m) := by
    intro x vw
    have hlin : R.linForm x vw = C.linForm (pmEncodeVec m rs10BlockBits x vw) := by
      dsimp only [ThrOfRects.linForm, ThrOfAnds.linForm, R]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrect_eq i x vw]
    have hev : R.eval x vw = C.eval (pmEncodeVec m rs10BlockBits x vw) := by
      classical
      dsimp only [ThrOfRects.eval, ThrOfAnds.eval]
      rw [hlin]
    rw [hev, hC x vw]
  exact rs10_thr_of_rects_exp_lb hm R hR_comp

/-- Helper: `wordAssignment (pmEncodeWord m b x vw) = pmEncodeVec m b x vw`. -/
private theorem wordAssignment_pmEncodeWord (m b : ℕ)
    (x : PMRow (m * (4 * m ^ 2)) (2 ^ b)) (vw : PMCol (m * (4 * m ^ 2)) (2 ^ b)) :
    wordAssignment (m := rs10LiftedInputLen m b) (pmEncodeWord m b x vw) =
      pmEncodeVec m b x vw := by
  funext i
  dsimp only [wordAssignment, OracleCircuit.lookup, pmEncodeWord]
  rw [List.getElem?_ofFn]
  simp [i.isLt]

/-- Helper: `intSum` over any list splits pointwise under addition. -/
private theorem intSum_add_local {α : Type} (l : List α) (f g : α → Int) :
    intSum l (fun a => f a + g a) = intSum l f + intSum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [intSum_cons, ih]; omega

/-- Helper: absolute-value bound for `intSum` over any list bounded by `natSum`. -/
private theorem intSum_abs_bounds_local {α : Type} (l : List α) (f : α → Int) (h : α → Nat)
    (hb : ∀ a ∈ l, -(h a : Int) ≤ f a ∧ f a ≤ (h a : Int)) :
    -(natSum l h : Int) ≤ intSum l f ∧ intSum l f ≤ (natSum l h : Int) := by
  induction l with
  | nil =>
      change -(0 : Int) ≤ 0 ∧ (0 : Int) ≤ 0
      omega
  | cons a l ih =>
      have ha := hb a List.mem_cons_self
      have hl := ih fun b hbl => hb b (List.mem_cons_of_mem a hbl)
      have hns : natSum (a :: l) h = h a + natSum l h := by
        have hshift : ∀ (xs : List α) (init : Nat),
            xs.foldl (fun acc x => acc + h x) init = init + natSum xs h := by
          intro xs
          induction xs with
          | nil => intro init; exact (Nat.add_zero init).symm
          | cons b xs ihx =>
              intro init
              simp only [natSum, List.foldl_cons, Nat.zero_add] at ihx ⊢
              rw [ihx (init + h b), ihx (h b), Nat.add_assoc]
        simp only [natSum, List.foldl_cons, Nat.zero_add]
        exact hshift l (h a)
      rw [intSum_cons, hns]
      omega

/-- **Corollary 4.3 (`MAJ ∘ LTF`, Bounded-Weight Depth-2 `TC⁰` Lower Bound):**
Every depth-2 `MAJ ∘ LTF` circuit (`Depth2MAJLTFCircuit (rs10InputBits m)` from
`PNP.ThresholdAndNaturalProofsFrontier`) whose bottom `LTFGate`s have `L¹` weight sum `≤ W` and
which computes `rs10AC0Fn m` on all encoded inputs `pmEncodeWord m rs10BlockBits x vw` satisfies
`(1 / 2) · (16 / 9)^(m / 2) ≤ s · (2 W + 1) + 1` (for `m ≥ 2`) and
`2^(m / 4) ≤ s · (2 W + 1) + 1` (for `m ≥ 8`), where `s = C.gates.length`. -/
theorem rs10_depth2_maj_ltf_exp_lb {m W : ℕ} (hm : 2 ≤ m)
    (C : Depth2MAJLTFCircuit (rs10InputBits m))
    (hW : ∀ g ∈ C.gates, g.weightSum ≤ W)
    (hC : ∀ (x : RS10Row m) (vw : RS10Col m),
      C.eval (pmEncodeWord m rs10BlockBits x vw) = rs10AC0Fn m x vw) :
    (1 / 2 : ℝ) * (16 / 9 : ℝ) ^ (m / 2) ≤
      ((C.gates.length * (2 * W + 1) + 1 : ℕ) : ℝ) ∧
    (8 ≤ m → 2 ^ (m / 4) ≤ C.gates.length * (2 * W + 1) + 1) := by
  classical
  let N := rs10InputBits m
  let s := C.gates.length
  let K := 2 * W + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  -- Split each `LTFGate`'s weighted sum into Alice's row contribution and Bob's column contribution.
  let rowSum (g : LTFGate N) (x : RS10Row m) : Int :=
    intSum (List.finRange N) fun i =>
      if isRS10RowBit m rs10BlockBits i then
        if rs10RowBitVal m rs10BlockBits x i then g.weights i else 0
      else 0
  let colSum (g : LTFGate N) (vw : RS10Col m) : Int :=
    intSum (List.finRange N) fun i =>
      if isRS10RowBit m rs10BlockBits i then 0
      else if rs10ColBitVal m rs10BlockBits vw i then g.weights i else 0
  have hsplit : ∀ (g : LTFGate N) (x : RS10Row m) (vw : RS10Col m),
      g.weightedSum (pmEncodeVec m rs10BlockBits x vw) = rowSum g x + colSum g vw := by
    intro g x vw
    dsimp only [LTFGate.weightedSum, rowSum, colSum]
    rw [← intSum_add_local]
    congr 1; funext i
    rw [pmEncodeVec_eq_row_or_col m rs10BlockBits x vw i]
    cases isRS10RowBit m rs10BlockBits i <;> simp
  have hrow_bounds : ∀ (g : LTFGate N), g ∈ C.gates → ∀ (x : RS10Row m),
      -(W : Int) ≤ rowSum g x ∧ rowSum g x ≤ (W : Int) := by
    intro g hg x
    have hgb := intSum_abs_bounds_local (List.finRange N)
      (fun i => if isRS10RowBit m rs10BlockBits i then
          if rs10RowBitVal m rs10BlockBits x i then g.weights i else 0 else 0)
      (fun i => (g.weights i).natAbs)
      (fun i _ => by
        have hwi : -((g.weights i).natAbs : Int) ≤ g.weights i ∧
            g.weights i ≤ ((g.weights i).natAbs : Int) := by
          cases g.weights i with
          | ofNat k => omega
          | negSucc k =>
              change -(((k + 1 : ℕ) : Int)) ≤ -((k + 1 : ℕ) : Int) ∧
                -((k + 1 : ℕ) : Int) ≤ ((k + 1 : ℕ) : Int)
              omega
        split_ifs <;> omega)
    have hgw : g.weightSum ≤ W := hW g hg
    change -(g.weightSum : Int) ≤ rowSum g x ∧ rowSum g x ≤ (g.weightSum : Int) at hgb
    omega
  -- Construct a `ThrOfRects` with `s * K` rectangles: `(j, t)` fires iff `rowSum g_j x = t - W`
  -- and `g_j.threshold ≤ (t - W) + colSum g_j vw`.
  let R : ThrOfRects (RS10Row m) (RS10Col m) (s * K) :=
    { A := fun q x =>
        let j : Fin s := ⟨q.val / K, Nat.div_lt_of_lt_mul (Nat.mul_comm s K ▸ q.isLt)⟩
        let t := q.val % K
        decide (rowSum (C.gates[j.val]'j.isLt) x = (t : Int) - (W : Int))
      B := fun q vw =>
        let j : Fin s := ⟨q.val / K, Nat.div_lt_of_lt_mul (Nat.mul_comm s K ▸ q.isLt)⟩
        let t := q.val % K
        decide ((C.gates[j.val]'j.isLt).threshold ≤
          ((t : Int) - (W : Int)) + colSum (C.gates[j.val]'j.isLt) vw)
      w := fun _ => 1
      θ := ((s + 1 : ℕ) : ℝ) / 2 }
  -- Show `R.linForm x vw` equals the exact number of bottom `LTFGate`s evaluating to `true`.
  have hR_linForm : ∀ (x : RS10Row m) (vw : RS10Col m),
      R.linForm x vw =
        ((C.gates.filter fun g => g.eval (pmEncodeVec m rs10BlockBits x vw)).length : ℝ) := by
    intro x vw
    let e : Fin s × Fin K ≃ Fin (s * K) :=
      { toFun := fun p => ⟨p.1.val * K + p.2.val, by
          calc p.1.val * K + p.2.val < p.1.val * K + K := Nat.add_lt_add_left p.2.isLt _
            _ = (p.1.val + 1) * K := (Nat.succ_mul _ _).symm
            _ ≤ s * K := Nat.mul_le_mul_right K p.1.isLt⟩
        invFun := fun q =>
          (⟨q.val / K, Nat.div_lt_of_lt_mul (Nat.mul_comm s K ▸ q.isLt)⟩,
           ⟨q.val % K, Nat.mod_lt q.val hK_pos⟩)
        left_inv := fun ⟨j, t⟩ => by
          ext
          · dsimp only
            rw [Nat.mul_comm j.val K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
          · dsimp only
            rw [Nat.mul_comm j.val K, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
        right_inv := fun q => by
          apply Fin.ext; dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod q.val K }
    have hreidx : R.linForm x vw =
        ∑ j : Fin s, ∑ t : Fin K,
          if (decide (rowSum (C.gates[j.val]'j.isLt) x = (t.val : Int) - (W : Int)) &&
              decide ((C.gates[j.val]'j.isLt).threshold ≤
                ((t.val : Int) - (W : Int)) + colSum (C.gates[j.val]'j.isLt) vw)) then
            (1 : ℝ) else 0 := by
      dsimp only [ThrOfRects.linForm, R]
      simp_rw [one_mul]
      exact (Fintype.sum_equiv e.symm _ (fun p =>
          if (decide (rowSum (C.gates[p.1.val]'p.1.isLt) x = (p.2.val : Int) - (W : Int)) &&
              decide ((C.gates[p.1.val]'p.1.isLt).threshold ≤
                ((p.2.val : Int) - (W : Int)) + colSum (C.gates[p.1.val]'p.1.isLt) vw)) then
            (1 : ℝ) else 0) (fun _ => rfl)).trans (Fintype.sum_prod_type _)
    have hgate_sum : ∀ j : Fin s,
        (∑ t : Fin K,
          if (decide (rowSum (C.gates[j.val]'j.isLt) x = (t.val : Int) - (W : Int)) &&
              decide ((C.gates[j.val]'j.isLt).threshold ≤
                ((t.val : Int) - (W : Int)) + colSum (C.gates[j.val]'j.isLt) vw)) then
            (1 : ℝ) else 0) =
          if (C.gates[j.val]'j.isLt).eval (pmEncodeVec m rs10BlockBits x vw) then (1 : ℝ) else 0 := by
      intro j
      let g := C.gates[j.val]'j.isLt
      have hg_mem : g ∈ C.gates := List.getElem_mem j.isLt
      obtain ⟨hlo, hhi⟩ := hrow_bounds g hg_mem x
      let t0_val : ℕ := (rowSum g x + (W : Int)).toNat
      have ht0_lt : t0_val < K := by dsimp only [t0_val, K]; omega
      let t0 : Fin K := ⟨t0_val, ht0_lt⟩
      have ht0_eq : rowSum g x = (t0.val : Int) - (W : Int) := by dsimp only [t0, t0_val]; omega
      rw [Finset.sum_eq_single t0]
      · simp only [g, ht0_eq, decide_true, Bool.true_and, LTFGate.eval, hsplit g x vw]
      · intro t _ hne
        have hne_val : rowSum g x ≠ (t.val : Int) - (W : Int) := by
          intro heq
          apply hne
          apply Fin.ext
          dsimp only [t0, t0_val]; omega
        simp [g, hne_val]
      · intro hnot; exact absurd (Finset.mem_univ t0) hnot
    have hlist_count : ∀ (l : List (LTFGate N)) (p : LTFGate N → Bool),
        (∑ j : Fin l.length, if p (l[j.val]'j.isLt) then (1 : ℝ) else 0) =
          ((l.filter p).length : ℝ) := by
      intro l p
      induction l with
      | nil => simp
      | cons g gs ih =>
          simp only [List.length_cons]
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
            ih, List.filter_cons]
          by_cases hpg : p g = true <;> simp [hpg, add_comm]
    rw [hreidx]
    simp_rw [hgate_sum]
    exact hlist_count C.gates (fun g => g.eval (pmEncodeVec m rs10BlockBits x vw))
  have hR_comp : R.Computes (rs10AC0Fn m) := by
    intro x vw
    have hev := hC x vw
    dsimp only [Depth2MAJLTFCircuit.eval] at hev
    have hwa : wordAssignment (m := N) (pmEncodeWord m rs10BlockBits x vw) =
        pmEncodeVec m rs10BlockBits x vw := wordAssignment_pmEncodeWord m rs10BlockBits x vw
    rw [hwa] at hev
    rw [← hev]
    classical
    dsimp only [ThrOfRects.eval]
    rw [hR_linForm x vw]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hcast : ((s + 1 : ℕ) : ℝ) / 2 ≤
        ((C.gates.filter fun g => g.eval (pmEncodeVec m rs10BlockBits x vw)).length : ℝ) ↔
        s + 1 ≤ 2 * (C.gates.filter fun g => g.eval (pmEncodeVec m rs10BlockBits x vw)).length := by
      constructor
      · intro h
        have h2 : ((s + 1 : ℕ) : ℝ) ≤
            ((2 * (C.gates.filter fun g => g.eval (pmEncodeVec m rs10BlockBits x vw)).length : ℕ) : ℝ) := by
          push_cast at h ⊢; linarith
        exact_mod_cast h2
      · intro h
        have h2 : ((s + 1 : ℕ) : ℝ) ≤
            ((2 * (C.gates.filter fun g => g.eval (pmEncodeVec m rs10BlockBits x vw)).length : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at h2 ⊢; linarith
    exact hcast
  exact rs10_thr_of_rects_exp_lb hm R hR_comp

/-! ## Section 5: Honest `IP_n` vs. `MP_m` Regime Contrast (`IP_n ∉ AC⁰` vs. `MP_m ∈ AC⁰_3`) -/

/-- Constant-restriction of an `AC0GateOp` fixing every input variable with index `≥ n` to `true`. -/
private def ac0GateRestrictRight (n : ℕ) : AC0GateOp → AC0GateOp
  | .const b => .const b
  | .input idx => if idx < n then .input idx else .const true
  | .neg s => .neg s
  | .andGate srcs => .andGate srcs
  | .orGate srcs => .orGate srcs
  | .mod3 srcs => .mod3 srcs

/-- Constant-restriction of an `AC0Circuit` from `2 n` variables down to `n` variables by fixing
variables `n, ..., 2n - 1` to `true`. Preserves gate count and circuit depth identically. -/
private def ac0RestrictRight (n : ℕ) (C : AC0Circuit) : AC0Circuit :=
  { varCount := n
    gates := C.gates.map (ac0GateRestrictRight n)
    output := C.output }

private theorem ac0RestrictRight_wellFormed (n : ℕ) (C : AC0Circuit) (hwf : C.WellFormed) :
    (ac0RestrictRight n C).WellFormed := by
  refine ⟨by simpa [ac0RestrictRight] using hwf.1, fun i => ?_⟩
  have hi : i.val < C.gates.length := by simpa [ac0RestrictRight] using i.isLt
  have hv := hwf.2 ⟨i.val, hi⟩
  simp only [ac0RestrictRight, List.getElem_map]
  cases hg : C.gates[i.val] with
  | const b => rfl
  | input idx =>
      dsimp only [ac0GateRestrictRight]
      split_ifs with hlt
      · simp [AC0GateOp.valid, hlt]
      · rfl
  | neg s => rw [hg] at hv; exact hv
  | andGate srcs => rw [hg] at hv; exact hv
  | orGate srcs => rw [hg] at hv; exact hv
  | mod3 srcs => rw [hg] at hv; exact hv

private theorem ac0Depths_restrictRight (n : ℕ) (gs : List AC0GateOp) :
    ac0Depths (gs.map (ac0GateRestrictRight n)) = ac0Depths gs := by
  have hfold : ∀ (l : List AC0GateOp) (ds : List ℕ),
      (l.map (ac0GateRestrictRight n)).foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds =
        l.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds := by
    intro l
    induction l with
    | nil => intro ds; rfl
    | cons g gs ih =>
        intro ds
        simp only [List.map_cons, List.foldl_cons]
        have hgd : ac0GateDepth ds (ac0GateRestrictRight n g) = ac0GateDepth ds g := by
          cases g with
          | const _ => rfl
          | input idx => dsimp only [ac0GateRestrictRight]; split_ifs <;> rfl
          | neg _ => rfl
          | andGate _ => rfl
          | orGate _ => rfl
          | mod3 _ => rfl
        rw [hgd]
        exact ih _
  exact hfold gs []

private theorem ac0RestrictRight_depth (n : ℕ) (C : AC0Circuit) :
    (ac0RestrictRight n C).depth = C.depth := by
  dsimp only [AC0Circuit.depth, ac0RestrictRight]
  rw [ac0Depths_restrictRight]

private theorem ac0RestrictRight_eval (n : ℕ) (C : AC0Circuit)
    (hvc : C.varCount = 2 * n) (hwf : C.WellFormed)
    (x : List Bool) (hx : x.length = n) :
    (ac0RestrictRight n C).eval x = C.eval (x ++ List.replicate n true) := by
  have hgate_eq : ∀ (g : AC0GateOp) (prev : List Bool),
      g.valid (2 * n) prev.length = true →
      (ac0GateRestrictRight n g).eval x prev = g.eval (x ++ List.replicate n true) prev := by
    intro g prev hv
    cases g with
    | const b => rfl
    | input idx =>
        have hidx : idx < 2 * n := decide_eq_true_eq.mp hv
        dsimp only [ac0GateRestrictRight]
        split_ifs with hlt
        · dsimp only [AC0GateOp.eval, OracleCircuit.lookup]
          rw [List.getElem?_append_left (by omega)]
        · dsimp only [AC0GateOp.eval, OracleCircuit.lookup]
          rw [List.getElem?_append_right (by omega), hx, List.getElem?_replicate]
          have hsub : idx - n < n := by omega
          simp [hsub]
    | neg s => rfl
    | andGate srcs => rfl
    | orGate srcs => rfl
    | mod3 srcs => rfl
  have hfold : ∀ (gs : List AC0GateOp) (prev : List Bool),
      (∀ (k : ℕ) (hk : k < gs.length), (gs[k]'hk).valid (2 * n) (prev.length + k) = true) →
      ac0EvalGates x (gs.map (ac0GateRestrictRight n)) prev =
        ac0EvalGates (x ++ List.replicate n true) gs prev := by
    intro gs
    induction gs with
    | nil => intro prev _; rfl
    | cons g gs ih =>
        intro prev hv
        simp only [ac0EvalGates, List.map_cons, List.foldl_cons]
        have hg0 : g.valid (2 * n) prev.length = true := by
          have := hv 0 (Nat.succ_pos _)
          simpa using this
        rw [hgate_eq g prev hg0]
        refine ih (prev ++ [g.eval (x ++ List.replicate n true) prev]) fun k hk => ?_
        have hvk := hv (k + 1) (Nat.succ_lt_succ hk)
        simp only [List.length_append, List.length_singleton]
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hvk
  dsimp only [AC0Circuit.eval, ac0RestrictRight]
  rw [hfold C.gates [] (fun k hk => by
    have := hwf.2 ⟨k, hk⟩
    rw [hvc] at this
    simpa using this)]

private theorem ip2_replicate_true (x : List Bool) :
    ip2 x (List.replicate x.length true) = parityWord x := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
      simp only [List.length_cons, List.replicate_succ, ip2, Bool.and_true, parityWord_cons, ih]

/-- **Honest Regime Fact (`ip2Word_not_in_AC0`):**
The inner-product-mod-2 family `ip2Word` (whose Walsh–Hadamard sign matrix has optimal `2^(n/2)`
sign-rank via Forster's theorem) does **not** belong to `AC⁰` (and not even to `AC⁰[3]`): any
constant-depth polynomial-size `AC0Circuit` family computing `ip2Word` restricts via `y = 1^n` to a
constant-depth polynomial-size `AC0Circuit` family computing `parityWord`, contradicting
`AC0ParityLowerBound.parity_not_in_AC0`. -/
theorem ip2Word_not_in_AC0 (d A k : ℕ) (C : ℕ → AC0Circuit)
    (hwf : ∀ n, (C n).WellFormed)
    (hvc : ∀ n, (C n).varCount = n)
    (hdepth : ∀ n, (C n).depth ≤ d)
    (hsize : ∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) :
    ¬ (∀ n, ∀ z ∈ wordsOfLen n, (C n).eval z = ip2Word z) := by
  intro hcomp
  let C' : ℕ → AC0Circuit := fun n => ac0RestrictRight n (C (2 * n))
  have hwf' : ∀ n, (C' n).WellFormed := fun n => ac0RestrictRight_wellFormed n (C (2 * n)) (hwf _)
  have hvc' : ∀ n, (C' n).varCount = n := fun _ => rfl
  have hdep' : ∀ n, (C' n).depth ≤ d := fun n => by
    dsimp only [C']; rw [ac0RestrictRight_depth]; exact hdepth (2 * n)
  have hsize' : ∀ n, (C' n).gates.length ≤ (A * 2 ^ k) * (n + 2) ^ k := fun n => by
    dsimp only [C', ac0RestrictRight]
    rw [List.length_map]
    calc (C (2 * n)).gates.length
        ≤ A * (2 * n + 2) ^ k := hsize (2 * n)
      _ ≤ A * (2 * (n + 2)) ^ k := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) k)
      _ = (A * 2 ^ k) * (n + 2) ^ k := by rw [Nat.mul_pow]; ring
  apply parity_not_in_AC0 d (A * 2 ^ k) k C' hwf' hvc' hdep' hsize'
  intro n x hx
  have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
  have hrep : (List.replicate n true).length = n := List.length_replicate
  have hmem : x ++ List.replicate n true ∈ wordsOfLen (2 * n) :=
    (mem_wordsOfLen_iff (2 * n) _).mpr (by rw [List.length_append, hxlen, hrep]; omega)
  dsimp only [C']
  rw [ac0RestrictRight_eval n (C (2 * n)) (hvc (2 * n)) (hwf (2 * n)) x hxlen,
    hcomp (2 * n) _ hmem, ip2Word_append_eq hxlen hrep, ← hxlen, ip2_replicate_true]

/-- **Explicit `IP_n` vs. `MP_m` Regime Contrast (`rs10_ip_vs_mp_regime_contrast`):**
Unites both sides of the complexity contrast:
1. **`IP_n` (Forster 2002):** achieves optimal `2^(n/2)` sign-rank (`hadamard_ip_signRank_lb`),
   lies in depth-3 `TC⁰` (`ip2Word_in_TC0`), and requires exponential depth-2 `MAJ ∘ LTF` circuits
   (`ip2_depth2_tc0_exp_lower_bound`), **but is strictly outside `AC⁰`** (`ip2Word_not_in_AC0`).
2. **`MP_m ∘ pmExtract` (Razborov–Sherstov 2010):** **lies inside depth-3 linear-size `mod3`-free
   `AC⁰`** (`rs10AC0Circuit_depth3_linear_size`) while still achieving unconditional `2^{Ω(N^{1/3})}`
   sign-rank (`rs10_theorem_1_1_pow2_lb`), `Ω(N^{1/3})` `UPP^{cc}` complexity
   (`rs10_ac0_upp_linear_in_m`), and `2^{Ω(N^{1/3})}` lower bounds against `THR ∘ Rect_s`,
   `THR ∘ AND`, and bounded-weight `MAJ ∘ LTF`. -/
theorem rs10_ip_vs_mp_regime_contrast :
    (∀ n : ℕ, 2 ^ (n / 2) ≤ signRank (hadamardMatrix n)) ∧
    InTC0 ip2Word ∧
    (∀ (d A k : ℕ) (C : ℕ → AC0Circuit), (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ ∀ n, ∀ z ∈ wordsOfLen n, (C n).eval z = ip2Word z) ∧
    (∀ m : ℕ, (rs10AC0Circuit m).WellFormed ∧ (rs10AC0Circuit m).depth ≤ 3 ∧
      (∀ g ∈ (rs10AC0Circuit m).gates, ∀ srcs, g ≠ .mod3 srcs) ∧
      (rs10AC0Circuit m).gates.length ≤ 4 * rs10InputBits m + m + 1 ∧
      ∀ x vw, (rs10AC0Circuit m).eval (pmEncodeWord m rs10BlockBits x vw) = rs10AC0Fn m x vw) ∧
    (∀ m : ℕ, 8 ≤ m → 2 ^ (m / 4) ≤ signRank (rs10AC0Matrix m)) ∧
    (∀ m : ℕ, 8 ≤ m → ∀ P : PrivRandProtocol (RS10Row m) (RS10Col m) Bool,
      PrivComputesPP P (rs10AC0Fn m) → m / 4 ≤ P.cost) :=
  ⟨fun n => (hadamard_ip_signRank_lb n).2,
    ip2Word_in_TC0,
    fun d A k C hwf hvc hdep hsize => ip2Word_not_in_AC0 d A k C hwf hvc hdep hsize,
    rs10AC0Circuit_depth3_linear_size,
    fun _ hm => rs10_theorem_1_1_pow2_lb hm,
    fun _ hm P hP => rs10_ac0_upp_linear_in_m hm P hP⟩

end PNP.RS10AC0SignRankLowerBoundTheorem
