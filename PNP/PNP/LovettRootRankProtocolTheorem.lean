/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import PNP.LovettDiscrepancyAndRankCore
import PNP.LovettLargeMonochromaticRectCore

/-!
# Lovett's Root-of-Rank Communication Protocol, Partition/Cover Bounds & Exact Family Benchmarks

This module connects Lovett's unconditional `2^{-O(√r)}` monochromatic rectangle theorem
(`PNP.LovettLargeMonochromaticRectCore`) with Nisan–Wigderson rank-halving and Mehlhorn–Schmidt
(`PNP.LovettDiscrepancyAndRankCore`) to establish the unconditional communication, partition,
and cover upper bounds from Shachar Lovett (*J. ACM* 63(1):1–9, 2016, `doi:10.1145/2724704`;
*STOC* 2014, pp. 842–846, `doi:10.1145/2591796.2591799`):

1. **Protocol Upper Bound (`lovett_root_rank_upper_bound`):**
   - Every Boolean matrix `M : X → Y → Bool` of real rank `r = matRank M` has deterministic
     communication complexity at most `lovettCCConst * (Nat.sqrt r + 1) * (Nat.clog 2 (r + 2) + 1)`
     (`= O(√r · log r)`), with `lovettCCConst = 5008`.
2. **Partition-Number & Cover-Number `2^{O(√r)}` Bounds (`lovett_partition_number_upper_bound`):**
   - Telescopes Nisan–Wigderson's recursive bound `nwPartBound` using the potential
     `Φ(s) = 5 * C₀ * √s + 4 * C₀ * ⌈log₂ s⌉ + 2` (`C₀ = lovettRectConst + 4`), proving both
     `χ(M) ≤ 2 ^ (lovettPartConst * (Nat.sqrt r + 1))` (`lovettPartConst = 32554`) and
     `C(M) ≤ 2 ^ (lovettPartConst * (Nat.sqrt r + 1))` for monochromatic covers (`MonoCover`),
     alongside `log_rank_sandwich` combining Mehlhorn–Schmidt and Lovett.
3. **Linear-Algebraic Rank Tools & Concrete Communication Families:**
   - Proves general lower/upper triangular rank lower bounds (`matRank_ge_of_lower_tri`,
     `matRank_ge_of_upper_tri`) and zero-row rank upper bounds
     (`matRank_le_card_sub_one_of_zero_row`).
   - Instantiates exact real ranks and tight deterministic protocol bounds for four fundamental
     families:
     - Equality (`eqMatrix n`): `matRank = 2 ^ n`, `n ≤ D^{cc} ≤ n + 1`.
     - Disjointness (`disjMatrix n`): `matRank = 2 ^ n`, `n ≤ D^{cc} ≤ n + 1`.
     - Greater-Than (`gtMatrix n`): `matRank = 2 ^ n - 1`, `n - 1 ≤ D^{cc} ≤ n + 1`
       (`n ≤ D^{cc}` for `2 ≤ n`).
     - Inner Product mod 2 (`ipMatrix n`): Hadamard orthogonality
       `signedMatrix (ipMatrix n) * (signedMatrix (ipMatrix n))ᵀ = 2^n • I`, giving
       `signedRank = 2 ^ n`, `matRank = 2 ^ n - 1`, and `n - 1 ≤ D^{cc} ≤ n + 1`
       (`n ≤ D^{cc}` for `2 ≤ n`).

## References

- Shachar Lovett (2016), *Communication is Bounded by Root of Rank*, *J. ACM* 63(1):1–9,
  `doi:10.1145/2724704`; preliminary version in *STOC 2014*, pp. 842–846,
  `doi:10.1145/2591796.2591799`.
- Kurt Mehlhorn and Erik M. Schmidt (1982), *Las Vegas is better than determinism in VLSI and
  distributed computing*, *STOC 1982*, pp. 330–337.
- Noam Nisan and Avi Wigderson (1995), *On rank vs. communication complexity*, *Combinatorica*
  15(4):557–565.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LovettRootRankProtocolTheorem

open scoped BigOperators
open Matrix
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost MonoRect MonoRectPartition
  HasRectPartition rectPartition_le_two_pow_ccCost)
open PNP.LovettDiscrepancyAndRankCore
open PNP.LovettLargeMonochromaticRectCore

/-! ## Section 1: Monotonicity Helpers, Protocol `O(√r · log r)`, and `2^{O(√r)}` Partition/Cover -/

/-- Explicit multiplicative constant `5008` in Lovett's deterministic protocol upper bound
`D^{cc}(M) ≤ lovettCCConst * (Nat.sqrt r + 1) * (Nat.clog 2 (r + 2) + 1)`. -/
def lovettCCConst : Nat := 2 * lovettRectConst + 8

/-- Explicit exponent constant `32554` in Lovett's partition-number and cover-number bounds
`χ(M), C(M) ≤ 2 ^ (lovettPartConst * (Nat.sqrt r + 1))`. -/
def lovettPartConst : Nat := 13 * (lovettRectConst + 4) + 2

/-- Monotonicity of `HasCCCost` in the communication budget. -/
theorem hasCCCost_mono {X Y α : Type} {F : X → Y → α} {c₁ c₂ : Nat}
    (h : HasCCCost F c₁) (hle : c₁ ≤ c₂) : HasCCCost F c₂ := by
  obtain ⟨π, hcost, hcomp⟩ := h
  exact ⟨π, hcost.trans hle, hcomp⟩

/-- Monotonicity of `HasRectPartition` in the partition budget. -/
theorem hasRectPartition_mono {X Y α : Type} {F : X → Y → α} {k₁ k₂ : Nat}
    (h : HasRectPartition F k₁) (hle : k₁ ≤ k₂) : HasRectPartition F k₂ := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P, hP.trans hle⟩

private theorem two_mul_succ_sq_le_pow2 (m : Nat) : 2 * (m + 1) ^ 2 ≤ 2 ^ (2 * (m + 1)) := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hlin : m + 2 ≤ 2 * (m + 1) := by omega
      have hsq : (m + 2) ^ 2 ≤ (2 * (m + 1)) ^ 2 := Nat.pow_le_pow_left hlin 2
      have hpow : 2 * (m + 2) ^ 2 ≤ 4 * (2 * (m + 1) ^ 2) := by
        calc 2 * (m + 2) ^ 2 ≤ 2 * (2 * (m + 1)) ^ 2 := Nat.mul_le_mul_left 2 hsq
          _ = 4 * (2 * (m + 1) ^ 2) := by ring
      calc 2 * (m + 2) ^ 2 ≤ 4 * (2 * (m + 1) ^ 2) := hpow
        _ ≤ 4 * 2 ^ (2 * (m + 1)) := Nat.mul_le_mul_left 4 ih
        _ = 2 ^ (2 * (m + 2)) := by
            rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, pow_add]
            ring

private theorem succ_sq_le_pow2_two_mul {m : Nat} (hm : 1 ≤ m) :
    (m + 1) ^ 2 ≤ 2 ^ (2 * m) := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  clear hm
  induction k with
  | zero => decide
  | succ k ih =>
      have hlin : k + 1 + 2 ≤ 2 * (k + 1 + 1) := by omega
      have hsq : (k + 1 + 2) ^ 2 ≤ (2 * (k + 1 + 1)) ^ 2 := Nat.pow_le_pow_left hlin 2
      have h4 : (2 * (k + 1 + 1)) ^ 2 = 4 * (k + 1 + 1) ^ 2 := by ring
      calc (k + 1 + 2) ^ 2 ≤ 4 * (k + 1 + 1) ^ 2 := hsq.trans_eq h4
        _ ≤ 4 * 2 ^ (2 * (k + 1)) := Nat.mul_le_mul_left 4 ih
        _ = 2 ^ (2 * (k + 2)) := by
            rw [show 2 * (k + 2) = 2 * (k + 1) + 2 by omega, pow_add]
            ring

private theorem clog2_two_mul_add_two_le_two_sqrt (r : Nat) :
    Nat.clog 2 (2 * r + 2) ≤ 2 * (Nat.sqrt r + 1) := by
  refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
  have hlt : r + 1 ≤ (Nat.sqrt r + 1) * (Nat.sqrt r + 1) := Nat.lt_succ_sqrt r
  have hsq : r + 1 ≤ (Nat.sqrt r + 1) ^ 2 := by simpa [sq] using hlt
  calc 2 * r + 2 = 2 * (r + 1) := by ring
    _ ≤ 2 * (Nat.sqrt r + 1) ^ 2 := Nat.mul_le_mul_left 2 hsq
    _ ≤ 2 ^ (2 * (Nat.sqrt r + 1)) := two_mul_succ_sq_le_pow2 (Nat.sqrt r)

private theorem clog2_le_two_mul_sqrt (s : Nat) : Nat.clog 2 s ≤ 2 * Nat.sqrt s := by
  by_cases hs : s = 0
  · subst hs; simp
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs
    have hsqrt1 : 1 ≤ Nat.sqrt s := (Nat.sqrt_pos).mpr hs1
    refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
    have hlt : s < (Nat.sqrt s + 1) * (Nat.sqrt s + 1) := Nat.lt_succ_sqrt s
    have hsq : s ≤ (Nat.sqrt s + 1) ^ 2 := by
      have : s ≤ (Nat.sqrt s + 1) * (Nat.sqrt s + 1) := hlt.le
      simpa [sq] using this
    exact hsq.trans (succ_sq_le_pow2_two_mul hsqrt1)

/-- Relating `Nat.clog 2 (r + 2)` to `Nat.log 2 r + 2` for arbitrary `r : Nat`. -/
theorem clog2_add_two_le_log2_add_two (r : Nat) :
    Nat.clog 2 (r + 2) ≤ Nat.log 2 r + 2 := by
  refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
  have hlt : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self (by decide) r
  have hp : 2 ≤ 2 ^ (Nat.log 2 r + 1) := by
    rw [pow_succ']
    have hpos : 1 ≤ 2 ^ Nat.log 2 r := Nat.one_le_pow _ _ (by decide)
    omega
  rw [pow_succ']
  omega

/-- **Lovett (2016) Unconditional `O(√r · log r)` Protocol Theorem (`lovett_root_rank_upper_bound`):**
Every Boolean communication matrix `M : X → Y → Bool` with real rank `r = matRank M` has a
deterministic communication protocol of cost at most
`lovettCCConst * (Nat.sqrt r + 1) * (Nat.clog 2 (r + 2) + 1)`. -/
theorem lovett_root_rank_upper_bound {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) :
    HasCCCost M (lovettCCConst * (Nat.sqrt (matRank M) + 1) * (Nat.clog 2 (matRank M + 2) + 1)) := by
  classical
  let φ : Nat → Nat := fun s => lovettRectConst * (Nat.sqrt s + 1)
  have hnw := nisan_wigderson_protocol_of_rect_density M φ lovett_density_exponent_mono
    fun A B hAne hBne _ => lovett_large_monochromatic_subrectangle M A B hAne hBne
  refine hasCCCost_mono hnw ?_
  set r := matRank M
  have hclog_r : Nat.clog 2 r ≤ Nat.clog 2 (r + 2) := Nat.clog_mono_right 2 (by omega)
  have hclog_2r : Nat.clog 2 (2 * r + 2) ≤ 2 * (Nat.sqrt r + 1) :=
    clog2_two_mul_add_two_le_two_sqrt r
  have h1 : 1 ≤ Nat.sqrt r + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h2 : 1 ≤ Nat.clog 2 (r + 2) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hsq : 1 ≤ (Nat.sqrt r + 1) * (Nat.clog 2 (r + 2) + 1) := Nat.mul_pos h1 h2
  calc 2 * Nat.clog 2 r * (φ r + Nat.clog 2 (2 * r + 2)) + 2
      ≤ 2 * Nat.clog 2 (r + 2) * (lovettRectConst * (Nat.sqrt r + 1) + 2 * (Nat.sqrt r + 1)) + 2 := by
        gcongr
    _ = (2 * lovettRectConst + 4) * (Nat.sqrt r + 1) * Nat.clog 2 (r + 2) + 2 := by ring
    _ ≤ (2 * lovettRectConst + 4) * (Nat.sqrt r + 1) * (Nat.clog 2 (r + 2) + 1) +
          4 * ((Nat.sqrt r + 1) * (Nat.clog 2 (r + 2) + 1)) := by
        have hle1 : (2 * lovettRectConst + 4) * (Nat.sqrt r + 1) * Nat.clog 2 (r + 2) ≤
            (2 * lovettRectConst + 4) * (Nat.sqrt r + 1) * (Nat.clog 2 (r + 2) + 1) := by
          gcongr; omega
        omega
    _ = lovettCCConst * (Nat.sqrt r + 1) * (Nat.clog 2 (r + 2) + 1) := by
        dsimp only [lovettCCConst]; ring

/-- Log-form corollary of `lovett_root_rank_upper_bound`:
`D^{cc}(M) ≤ lovettCCConst * (Nat.sqrt r + 1) * (Nat.log 2 r + 3)`. -/
theorem lovett_root_rank_upper_bound_log {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) :
    HasCCCost M (lovettCCConst * (Nat.sqrt (matRank M) + 1) * (Nat.log 2 (matRank M) + 3)) := by
  refine hasCCCost_mono (lovett_root_rank_upper_bound M) ?_
  have hlog := clog2_add_two_le_log2_add_two (matRank M)
  have hle : Nat.clog 2 (matRank M + 2) + 1 ≤ Nat.log 2 (matRank M) + 3 := by omega
  exact Nat.mul_le_mul_left _ hle

private theorem nwPartBound_lovett_pot (s : Nat) :
    let φ : Nat → Nat := fun k => lovettRectConst * (Nat.sqrt k + 1)
    let C0 : Nat := lovettRectConst + 4
    nwPartBound φ s ≤ 2 ^ (5 * C0 * Nat.sqrt s + 4 * C0 * Nat.clog 2 s + 2) := by
  intro φ C0
  induction s using Nat.strong_induction_on with
  | h s ih =>
      rcases s with _ | _ | m
      · simp [nwPartBound]
      · refine (show nwPartBound φ 1 ≤ 2 ^ 2 by simp [nwPartBound]).trans ?_
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · let r := m + 2
        let s' := (r + 1) / 2
        have hs'_lt : s' < r := by dsimp only [r, s']; omega
        have hih := ih s' hs'_lt
        have hr_gt1 : 1 < r := by dsimp only [r]; omega
        have hclog_step : Nat.clog 2 r = Nat.clog 2 s' + 1 := by
          rw [Nat.clog_of_one_lt (by decide : 1 < 2) hr_gt1]
          have hsub : (r + 2 - 1) / 2 = s' := by dsimp only [r, s']; omega
          rw [hsub]
        have h5sqrt : 5 * Nat.sqrt s' ≤ 4 * Nat.sqrt r + 3 := by
          by_cases hr4 : r < 4
          · have hr_cases : r = 2 ∨ r = 3 := by dsimp only [r] at hr4 ⊢; omega
            have hsq1 : Nat.sqrt 1 = 1 := by
              have ha := Nat.sqrt_le 1
              have hb := Nat.lt_succ_sqrt 1
              nlinarith
            have hsq2 : Nat.sqrt 2 = 1 := by
              have ha := Nat.sqrt_le 2
              have hb := Nat.lt_succ_sqrt 2
              nlinarith
            rcases hr_cases with h2 | h3
            · have hs'1 : s' = 1 := by dsimp only [s']; omega
              rw [h2, hs'1, hsq1, hsq2]
              decide
            · have hs'2 : s' = 2 := by dsimp only [s']; omega
              have hsq3 : Nat.sqrt 3 = 1 := by
                have ha := Nat.sqrt_le 3
                have hb := Nat.lt_succ_sqrt 3
                nlinarith
              rw [h3, hs'2, hsq2, hsq3]
              decide
          · have hr4_ge : 4 ≤ r := by omega
            have h25s' : 25 * s' ≤ 16 * r := by
              have h2s' : 2 * s' ≤ r + 1 := by dsimp only [s']; omega
              nlinarith
            have hsq_s' : (Nat.sqrt s') ^ 2 ≤ s' := by
              simpa [sq] using Nat.sqrt_le s'
            have hlt_r : r < (Nat.sqrt r + 1) ^ 2 := by
              simpa [sq] using Nat.lt_succ_sqrt r
            have hsq_lt : (5 * Nat.sqrt s') ^ 2 < (4 * Nat.sqrt r + 4) ^ 2 := by
              calc (5 * Nat.sqrt s') ^ 2
                  = 25 * (Nat.sqrt s') ^ 2 := by ring
                _ ≤ 25 * s' := Nat.mul_le_mul_left 25 hsq_s'
                _ ≤ 16 * r := h25s'
                _ < 16 * (Nat.sqrt r + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hlt_r (by decide)
                _ = (4 * Nat.sqrt r + 4) ^ 2 := by ring
            have hlt_lin : 5 * Nat.sqrt s' < 4 * Nat.sqrt r + 4 := by nlinarith
            omega
        have h2r_pow : 2 * r + 1 ≤ 2 ^ (Nat.clog 2 r + 2) := by
          have hr_pow : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog (by decide) r
          calc 2 * r + 1 ≤ 4 * r := by dsimp only [r]; omega
            _ ≤ 4 * 2 ^ Nat.clog 2 r := Nat.mul_le_mul_left 4 hr_pow
            _ = 2 ^ (Nat.clog 2 r + 2) := by rw [pow_add]; ring
        have hclog_le : Nat.clog 2 r ≤ 2 * Nat.sqrt r := clog2_le_two_mul_sqrt r
        have hnw_eq : nwPartBound φ r = 2 ^ φ r * (2 * r + 1) * nwPartBound φ s' := by
          dsimp only [r, s']
          rw [nwPartBound]
        have hmul_pow : nwPartBound φ r ≤
            2 ^ (φ r + (Nat.clog 2 r + 2) + (5 * C0 * Nat.sqrt s' + 4 * C0 * Nat.clog 2 s' + 2)) := by
          rw [hnw_eq]
          calc 2 ^ φ r * (2 * r + 1) * nwPartBound φ s'
              ≤ 2 ^ φ r * 2 ^ (Nat.clog 2 r + 2) *
                  2 ^ (5 * C0 * Nat.sqrt s' + 4 * C0 * Nat.clog 2 s' + 2) := by gcongr
            _ = 2 ^ (φ r + (Nat.clog 2 r + 2) +
                  (5 * C0 * Nat.sqrt s' + 4 * C0 * Nat.clog 2 s' + 2)) := by
                rw [← pow_add, ← pow_add]
        refine hmul_pow.trans (Nat.pow_le_pow_right (by decide) ?_)
        have h5_mul : 5 * C0 * Nat.sqrt s' ≤ 4 * C0 * Nat.sqrt r + 3 * C0 := by
          calc 5 * C0 * Nat.sqrt s' = C0 * (5 * Nat.sqrt s') := by ring
            _ ≤ C0 * (4 * Nat.sqrt r + 3) := Nat.mul_le_mul_left C0 h5sqrt
            _ = 4 * C0 * Nat.sqrt r + 3 * C0 := by ring
        have hclog_eq : 4 * C0 * Nat.clog 2 s' + 4 * C0 = 4 * C0 * Nat.clog 2 r := by
          rw [hclog_step]; ring
        have hφ_eq : φ r = lovettRectConst * Nat.sqrt r + lovettRectConst := by
          dsimp only [φ]; ring
        have hcoeff : lovettRectConst + 2 + 4 * C0 ≤ 5 * C0 := by
          dsimp only [C0, lovettRectConst]; omega
        have hconst : lovettRectConst + 4 + 3 * C0 = 4 * C0 := by
          dsimp only [C0]
          ring
        calc φ r + (Nat.clog 2 r + 2) + (5 * C0 * Nat.sqrt s' + 4 * C0 * Nat.clog 2 s' + 2)
            ≤ (lovettRectConst * Nat.sqrt r + lovettRectConst) + (2 * Nat.sqrt r + 2) +
                ((4 * C0 * Nat.sqrt r + 3 * C0) + 4 * C0 * Nat.clog 2 s' + 2) := by
              rw [hφ_eq]; gcongr
          _ = (lovettRectConst + 2 + 4 * C0) * Nat.sqrt r +
                (4 * C0 * Nat.clog 2 s' + (lovettRectConst + 4 + 3 * C0)) := by ring
          _ = (lovettRectConst + 2 + 4 * C0) * Nat.sqrt r +
                (4 * C0 * Nat.clog 2 s' + 4 * C0) := by rw [hconst]
          _ = (lovettRectConst + 2 + 4 * C0) * Nat.sqrt r + 4 * C0 * Nat.clog 2 r := by
              rw [hclog_eq]
          _ ≤ 5 * C0 * Nat.sqrt r + 4 * C0 * Nat.clog 2 r + 2 := by
              calc (lovettRectConst + 2 + 4 * C0) * Nat.sqrt r + 4 * C0 * Nat.clog 2 r
                  ≤ (5 * C0) * Nat.sqrt r + 4 * C0 * Nat.clog 2 r :=
                    Nat.add_le_add_right (Nat.mul_le_mul_right _ hcoeff) _
                _ ≤ 5 * C0 * Nat.sqrt r + 4 * C0 * Nat.clog 2 r + 2 := Nat.le_add_right _ 2

/-- **Lovett (2016) Partition-Number Upper Bound (`lovett_partition_number_upper_bound`):**
Every Boolean matrix `M : X → Y → Bool` has a monochromatic rectangle partition of size at most
`2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1))`. -/
theorem lovett_partition_number_upper_bound {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) :
    HasRectPartition M (2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1))) := by
  classical
  let φ : Nat → Nat := fun s => lovettRectConst * (Nat.sqrt s + 1)
  have hnw := nisan_wigderson_partition_of_rect_density M φ lovett_density_exponent_mono
    fun A B hAne hBne _ => lovett_large_monochromatic_subrectangle M A B hAne hBne
  refine hasRectPartition_mono hnw ?_
  set r := matRank M
  refine (nwPartBound_lovett_pot r).trans (Nat.pow_le_pow_right (by decide) ?_)
  have hclog := clog2_le_two_mul_sqrt r
  dsimp only [lovettPartConst]
  calc 5 * (lovettRectConst + 4) * Nat.sqrt r + 4 * (lovettRectConst + 4) * Nat.clog 2 r + 2
      ≤ 5 * (lovettRectConst + 4) * Nat.sqrt r +
          4 * (lovettRectConst + 4) * (2 * Nat.sqrt r) + 2 := by gcongr
    _ = 13 * (lovettRectConst + 4) * Nat.sqrt r + 2 := by ring
    _ ≤ 13 * (lovettRectConst + 4) * Nat.sqrt r + 13 * (lovettRectConst + 4) +
          2 * Nat.sqrt r + 2 := by omega
    _ = (13 * (lovettRectConst + 4) + 2) * (Nat.sqrt r + 1) := by ring

/-- Non-disjoint monochromatic rectangle cover of `F : X → Y → α`. -/
structure MonoCover {X Y α : Type} (F : X → Y → α) where
  parts : List (MonoRect X Y α)
  covers : ∀ x y, ∃ r ∈ parts, r.mem x y = true
  monochromatic : ∀ r ∈ parts, ∀ x y, r.mem x y = true → F x y = r.val

/-- Number of rectangles in a monochromatic cover `C`. -/
def MonoCover.size {X Y α : Type} {F : X → Y → α} (C : MonoCover F) : Nat :=
  C.parts.length

/-- Predicate asserting `F` has a monochromatic cover of size at most `k` (`C(F) ≤ k`). -/
def HasMonoCover {X Y α : Type} (F : X → Y → α) (k : Nat) : Prop :=
  ∃ C : MonoCover F, C.size ≤ k

/-- Every monochromatic partition is in particular a monochromatic cover of identical size
(`C(F) ≤ χ(F)`). -/
theorem hasMonoCover_of_hasRectPartition {X Y α : Type} {F : X → Y → α} {k : Nat}
    (h : HasRectPartition F k) : HasMonoCover F k := by
  obtain ⟨P, hP⟩ := h
  exact ⟨⟨P.parts, P.covers, P.monochromatic⟩, hP⟩

/-- Every deterministic communication protocol computing `F` gives a monochromatic cover of
size at most `2 ^ ccCost`. -/
theorem monoCover_le_two_pow_ccCost {X Y α : Type} {F : X → Y → α}
    (π : DetCommProtocol X Y α) (hcomp : π.ComputesFn F) :
    ∃ C : MonoCover F, C.size ≤ 2 ^ π.ccCost := by
  obtain ⟨P, hP⟩ := rectPartition_le_two_pow_ccCost π hcomp
  exact ⟨⟨P.parts, P.covers, P.monochromatic⟩, hP⟩

/-- **Lovett (2016) Cover-Number Upper Bound (`lovett_cover_number_upper_bound`):**
Every Boolean matrix `M : X → Y → Bool` has a monochromatic cover of size at most
`2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1))`. -/
theorem lovett_cover_number_upper_bound {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) :
    HasMonoCover M (2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1))) :=
  hasMonoCover_of_hasRectPartition (lovett_partition_number_upper_bound M)

/-- **Two-Sided Log-Rank Sandwich Theorem (`log_rank_sandwich`):**
Bundles all unconditional bounds between real matrix rank `r = matRank M`, partition number `χ(M)`,
cover number `C(M)`, monochromatic rectangle density, and deterministic communication complexity
`D^{cc}(M)` for every finite Boolean matrix `M`. -/
theorem log_rank_sandwich {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) :
    (∀ c : Nat, HasCCCost M c → Nat.clog 2 (matRank M) ≤ c ∧ Nat.log 2 (matRank M) ≤ c) ∧
    (∀ P : MonoRectPartition M, matRank M ≤ P.size) ∧
    HasCCCost M (lovettCCConst * (Nat.sqrt (matRank M) + 1) * (Nat.clog 2 (matRank M + 2) + 1)) ∧
    HasRectPartition M (2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1))) ∧
    HasMonoCover M (2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1))) :=
  ⟨fun _ hcc => ⟨mehlhorn_schmidt_clog2_rank_le_ccCost hcc, mehlhorn_schmidt_log2_rank_le_ccCost hcc⟩,
   fun P => matRank_le_rectPartition_size P,
   lovett_root_rank_upper_bound M,
   lovett_partition_number_upper_bound M,
   lovett_cover_number_upper_bound M⟩

/-! ## Section 2: General Triangular Rank Bounds, Zero-Row Upper Bounds, and Prefix Protocols -/

/-- Any `N × N` lower-triangular Boolean submatrix (`1` on the diagonal, `0` strictly above the
diagonal) certifies `N ≤ matRank M`. -/
theorem matRank_ge_of_lower_tri {X Y : Type*} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (N : Nat) (r : Fin N → X) (c : Fin N → Y)
    (hdiag : ∀ i : Fin N, M (r i) (c i) = true)
    (htri : ∀ i j : Fin N, i.val < j.val → M (r i) (c j) = false) :
    N ≤ matRank M := by
  classical
  let S : Matrix (Fin N) (Fin N) ℝ := (boolMatrix M).submatrix r c
  have hli : LinearIndependent ℝ (fun j : Fin N => S.col j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    let J : Finset (Fin N) := Finset.univ.filter (fun j => g j ≠ 0)
    have hJne : J.Nonempty := by
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ : Fin N := J.min' hJne
    have hj₀_mem : j₀ ∈ J := Finset.min'_mem J hJne
    have hj₀_ne : g j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hrow : (∑ j : Fin N, g j • S.col j) j₀ = 0 := by rw [hg]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul] at hrow
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin N => g j * S j₀ j)
      (Finset.mem_univ j₀)
    have hrest : ∑ j ∈ Finset.univ.erase j₀, g j * S j₀ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne_j : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_j) with hlt | hgt
      · have hj_not : j ∉ J := fun hm =>
          Nat.not_lt.mpr (Fin.val_le_of_le (Finset.min'_le J j hm)) hlt
        have hgj : g j = 0 := by
          by_contra hnz
          exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩)
        rw [hgj, zero_mul]
      · have hzero : S j₀ j = 0 := by
          simp only [S, Matrix.submatrix_apply, boolMatrix, Matrix.of_apply, htri j₀ j hgt,
            Bool.false_eq_true, ↓reduceIte]
        rw [hzero, mul_zero]
    have hdiag0 : S j₀ j₀ = 1 := by
      simp only [S, Matrix.submatrix_apply, boolMatrix, Matrix.of_apply, hdiag j₀, ↓reduceIte]
    rw [← hsplit, hrest, add_zero, hdiag0, mul_one] at hrow
    exact hj₀_ne hrow
  have hS_rank : S.rank = N := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]
  have hS_le : S.rank ≤ matRank M := Matrix.rank_submatrix_le (boolMatrix M) r c
  omega

/-- Upper-triangular variant of `matRank_ge_of_lower_tri` (`0` strictly below the diagonal). -/
theorem matRank_ge_of_upper_tri {X Y : Type*} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (N : Nat) (r : Fin N → X) (c : Fin N → Y)
    (hdiag : ∀ i : Fin N, M (r i) (c i) = true)
    (htri : ∀ i j : Fin N, j.val < i.val → M (r i) (c j) = false) :
    N ≤ matRank M := by
  refine matRank_ge_of_lower_tri M N (fun i => r i.rev) (fun j => c j.rev)
    (fun i => hdiag i.rev) (fun i j hij => htri i.rev j.rev ?_)
  simp only [Fin.val_rev]
  omega

/-- If row `x₀` of `M : X → Y → Bool` is identically `false`, then `matRank M ≤ Fintype.card X - 1`. -/
theorem matRank_le_card_sub_one_of_zero_row {X Y : Type*} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (x₀ : X) (hz : ∀ y : Y, M x₀ y = false) :
    matRank M ≤ Fintype.card X - 1 := by
  classical
  let X' := {x : X // x ≠ x₀}
  let extLin : (X' → ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun f x => if hx : x = x₀ then 0 else f ⟨x, hx⟩
      map_add' := fun f g => by
        ext x
        by_cases hx : x = x₀ <;> simp [hx]
      map_smul' := fun c f => by
        ext x
        by_cases hx : x = x₀ <;> simp [hx] }
  let S : Matrix X' Y ℝ := (boolMatrix M).submatrix (Subtype.val : X' → X) id
  have hfac : (boolMatrix M).mulVecLin = extLin.comp S.mulVecLin := by
    ext v x
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      extLin, LinearMap.coe_mk, AddHom.coe_mk, S, Matrix.submatrix_apply, id_eq,
      boolMatrix, Matrix.of_apply]
    by_cases hx : x = x₀
    · subst hx
      simp only [↓reduceDIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hz y]
    · simp only [hx, ↓reduceDIte]
  have hrange_le : LinearMap.range (boolMatrix M).mulVecLin ≤ LinearMap.range extLin := by
    rw [hfac]
    exact LinearMap.range_comp_le_range S.mulVecLin extLin
  have hfin_ext : Module.finrank ℝ (LinearMap.range extLin) ≤ Fintype.card X' :=
    (LinearMap.finrank_range_le extLin).trans (by rw [Module.finrank_pi ℝ])
  have hcardX' : Fintype.card X' = Fintype.card X - 1 := by
    have h1eq : Fintype.card {x : X // x = x₀} = 1 :=
      @Fintype.card_unique {x : X // x = x₀} ⟨⟨⟨x₀, rfl⟩⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩ _
    rw [Fintype.card_subtype_compl (fun x => x = x₀), h1eq]
  unfold matRank
  rw [Matrix.rank]
  exact (Submodule.finrank_mono hrange_le).trans (hfin_ext.trans_eq hcardX')

private def natPrefixProto {X Y α : Type} (f : X → Nat) :
    Nat → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, leaf => leaf 0
  | j + 1, leaf =>
      .alice (fun x => Nat.testBit (f x) j)
        (natPrefixProto f j leaf)
        (natPrefixProto f j (fun low => leaf (2 ^ j + low)))

private theorem natPrefixProto_eval {X Y α : Type} (f : X → Nat) (x : X) (y : Y) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α),
      (natPrefixProto f j leaf).eval x y = (leaf (f x % 2 ^ j)).eval x y
  | 0, leaf => by simp [natPrefixProto, DetCommProtocol.eval, Nat.mod_one]
  | j + 1, leaf => by
      dsimp only [natPrefixProto, DetCommProtocol.eval]
      have hdiv : (f x / 2 ^ j) % 2 = if Nat.testBit (f x) j then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases hmod : (f x / 2 ^ j) % 2 == 1 with
        | true => simp [eq_of_beq hmod]
        | false =>
            have h2 : (f x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hne : (f x / 2 ^ j) % 2 ≠ 1 := fun h => by
              have : (((f x / 2 ^ j) % 2 == 1) = true) := beq_iff_eq.mpr h
              rw [this] at hmod; cases hmod
            have h0 : (f x / 2 ^ j) % 2 = 0 := by omega
            simp [h0]
      have hsplit : f x % 2 ^ (j + 1) =
          f x % 2 ^ j + 2 ^ j * ((f x / 2 ^ j) % 2) := by
        have hdm := (Nat.div_add_mod (f x % 2 ^ (j + 1)) (2 ^ j)).symm
        have hmod : (f x % 2 ^ (j + 1)) % 2 ^ j = f x % 2 ^ j := by
          rw [Nat.pow_succ]; exact Nat.mod_mod_of_dvd _ (dvd_mul_right (2 ^ j) 2)
        have hdiv' : (f x % 2 ^ (j + 1)) / 2 ^ j = (f x / 2 ^ j) % 2 := by
          rw [Nat.pow_succ]; exact Nat.mod_mul_right_div_self (f x) (2 ^ j) 2
        rw [hdiv', hmod, Nat.add_comm (2 ^ j * (f x / 2 ^ j % 2))] at hdm
        exact hdm
      by_cases htb : Nat.testBit (f x) j = true
      · simp only [htb, ↓reduceIte]
        rw [natPrefixProto_eval f x y j (fun low => leaf (2 ^ j + low))]
        rw [htb] at hdiv; simp only [↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_one] at hsplit; rw [hsplit, Nat.add_comm]
      · have htbf : Nat.testBit (f x) j = false := Bool.eq_false_iff.mpr htb
        simp only [htbf, Bool.false_eq_true, ↓reduceIte]
        rw [natPrefixProto_eval f x y j leaf]
        rw [htbf] at hdiv; simp only [Bool.false_eq_true, ↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_zero] at hsplit; rw [hsplit, Nat.add_zero]

private theorem natPrefixProto_ccCost_le {X Y α : Type} (f : X → Nat) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α) (d : Nat),
      (∀ k, (leaf k).ccCost ≤ d) → (natPrefixProto f j leaf).ccCost ≤ d + j
  | 0, leaf, d, h => h 0
  | j + 1, leaf, d, h => by
      dsimp only [natPrefixProto, DetCommProtocol.ccCost]
      have hL := natPrefixProto_ccCost_le f j leaf d h
      have hR := natPrefixProto_ccCost_le f j (fun low => leaf (2 ^ j + low)) d fun k =>
        h (2 ^ j + k)
      omega

/-- Any matrix `M : X → Y → Bool` whose Alice input has an `n`-bit encoding `(enc, dec)` has
deterministic communication complexity `HasCCCost M (n + 1)`. -/
theorem hasCCCost_of_nat_encoding {X Y : Type} (M : X → Y → Bool) (n : Nat)
    (enc : X → Nat) (dec : Nat → X) (hlt : ∀ x, enc x < 2 ^ n) (hinv : ∀ x, dec (enc x) = x) :
    HasCCCost M (n + 1) := by
  let leaf : Nat → DetCommProtocol X Y Bool := fun k =>
    .bob (fun y => M (dec k) y) (.leaf false) (.leaf true)
  refine ⟨natPrefixProto enc n leaf, ?_, fun x y => ?_⟩
  · have h1 := natPrefixProto_ccCost_le enc n leaf 1 (fun _ => by simp [leaf, DetCommProtocol.ccCost])
    omega
  · rw [natPrefixProto_eval, Nat.mod_eq_of_lt (hlt x)]
    dsimp only [leaf, DetCommProtocol.eval]
    rw [hinv x]
    by_cases hM : M x y = true <;> simp [hM]

/-- Little-endian binary encoding of `x : Fin n → Bool`. -/
def assignToNat : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, x => (if x 0 then 1 else 0) + 2 * assignToNat (fun i => x i.succ)

/-- Decoding of a natural number into `Fin n → Bool`. -/
def natToAssign : (n : Nat) → Nat → (Fin n → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, m => Fin.cases (m % 2 == 1) (natToAssign n (m / 2))

/-- Range bound `assignToNat x < 2 ^ n`. -/
theorem assignToNat_lt : ∀ {n : Nat} (x : Fin n → Bool), assignToNat x < 2 ^ n
  | 0, _ => by simp [assignToNat]
  | n + 1, x => by
      have ih := assignToNat_lt (fun i : Fin n => x i.succ)
      dsimp only [assignToNat]
      rw [Nat.pow_succ']
      cases x 0 <;> simp <;> omega

/-- Left-inverse property `natToAssign n (assignToNat x) = x`. -/
theorem natToAssign_assignToNat : ∀ {n : Nat} (x : Fin n → Bool),
    natToAssign n (assignToNat x) = x
  | 0, x => funext fun i => Fin.elim0 i
  | n + 1, x => by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · dsimp only [natToAssign, assignToNat, Fin.cases_zero]
        cases hx0 : x 0 <;> simp
      · dsimp only [natToAssign, assignToNat, Fin.cases_succ]
        have hdiv : ((if x 0 then 1 else 0) + 2 * assignToNat fun i => x i.succ) / 2 =
            assignToNat (fun i => x i.succ) := by
          (cases x 0 <;> simp)
          omega
        rw [hdiv]
        exact congrFun (natToAssign_assignToNat (fun k => x k.succ)) j

/-- Right-inverse property `assignToNat (natToAssign n m) = m` for `m < 2 ^ n`. -/
theorem assignToNat_natToAssign : ∀ (n m : Nat), m < 2 ^ n →
    assignToNat (natToAssign n m) = m
  | 0, m, hm => by simp at hm; simp [assignToNat, hm]
  | n + 1, m, hm => by
      have hm2 : m / 2 < 2 ^ n := by
        rw [Nat.pow_succ'] at hm
        omega
      have ih := assignToNat_natToAssign n (m / 2) hm2
      change (if natToAssign (n + 1) m 0 then 1 else 0) +
          2 * assignToNat (fun i : Fin n => natToAssign (n + 1) m i.succ) = m
      simp only [natToAssign, Fin.cases_zero, Fin.cases_succ]
      rw [ih]
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Monotonicity of `assignToNat` under coordinatewise inclusion `∀ i, x i = true → x' i = true`. -/
theorem assignToNat_le_of_subset : ∀ {n : Nat} {x x' : Fin n → Bool},
    (∀ i : Fin n, x i = true → x' i = true) → assignToNat x ≤ assignToNat x'
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, x, x', hsub => by
      dsimp only [assignToNat]
      have ih := assignToNat_le_of_subset (fun j hj => hsub j.succ hj)
      have h0 : (if x 0 = true then 1 else 0) ≤ if x' 0 = true then 1 else 0 := by
        cases hx0 : x 0
        · simp
        · have hx'0 := hsub 0 hx0
          simp [hx'0]
      omega

/-! ## Section 3: Exact Rank and Communication Bounds for Benchmark Families -/

/-- Equality matrix `EQ_n` on `n`-bit Boolean strings. -/
def eqMatrix (n : Nat) (x y : Fin n → Bool) : Bool :=
  decide (x = y)

/-- Set Disjointness matrix `DISJ_n` on `n`-bit Boolean subsets (`1` iff disjoint). -/
def disjMatrix (n : Nat) (x y : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, !(x i && y i))

/-- Greater-Than matrix `GT_n` on `Fin (2 ^ n)` (`1` iff `y < x`). -/
def gtMatrix (n : Nat) (x y : Fin (2 ^ n)) : Bool :=
  decide (y.val < x.val)

/-- Inner Product mod 2 matrix `IP_n` on `n`-bit Boolean strings. -/
def ipMatrix (n : Nat) (x y : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter (fun i : Fin n => x i && y i)).card % 2 = 1)

/-- **Equality Exact Rank & Communication Bounds (`eqMatrix`):**
`matRank (eqMatrix n) = 2 ^ n`, every deterministic protocol requires cost `≥ n`, and
`HasCCCost (eqMatrix n) (n + 1)`. -/
theorem eqMatrix_rank_eq (n : Nat) : matRank (eqMatrix n) = 2 ^ n := by
  classical
  have hid : boolMatrix (eqMatrix n) = (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) := by
    ext x y
    simp only [boolMatrix, eqMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases h : x = y <;> simp [h]
  unfold matRank
  rw [hid, Matrix.rank, Matrix.mulVecLin_one, LinearMap.range_id, finrank_top,
    Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- Lower and upper communication complexity bounds for `eqMatrix n`. -/
theorem eqMatrix_comm_bounds (n : Nat) :
    (∀ π : DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
      π.ComputesFn (eqMatrix n) → n ≤ π.ccCost) ∧
    HasCCCost (eqMatrix n) (n + 1) := by
  refine ⟨fun π hcomp => ?_, ?_⟩
  · have h := mehlhorn_schmidt_clog2_rank_le_ccCost ⟨π, Nat.le_refl _, hcomp⟩
    rw [eqMatrix_rank_eq, Nat.clog_pow _ _ (by decide)] at h
    exact h
  · exact hasCCCost_of_nat_encoding (eqMatrix n) n assignToNat (natToAssign n)
      assignToNat_lt natToAssign_assignToNat

/-- **Disjointness Exact Rank (`disjMatrix`):** `matRank (disjMatrix n) = 2 ^ n`. -/
theorem disjMatrix_rank_eq (n : Nat) : matRank (disjMatrix n) = 2 ^ n := by
  classical
  have hub : matRank (disjMatrix n) ≤ 2 ^ n := by
    unfold matRank
    rw [Matrix.rank]
    calc Module.finrank ℝ (LinearMap.range (boolMatrix (disjMatrix n)).mulVecLin)
        ≤ Module.finrank ℝ ((Fin n → Bool) → ℝ) := Submodule.finrank_le _
      _ = Fintype.card (Fin n → Bool) := Module.finrank_pi ℝ
      _ = 2 ^ n := by simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hlb : 2 ^ n ≤ matRank (disjMatrix n) := by
    let r : Fin (2 ^ n) → (Fin n → Bool) := fun i => natToAssign n i.val
    let c : Fin (2 ^ n) → (Fin n → Bool) := fun j k => !natToAssign n j.val k
    refine matRank_ge_of_upper_tri (disjMatrix n) (2 ^ n) r c ?_ ?_
    · intro i
      simp [disjMatrix, r, c]
    · intro i j hji
      simp only [disjMatrix, r, c, decide_eq_false_iff_not, not_forall, Bool.not_eq_true]
      by_contra hsub
      push Not at hsub
      have hinc : ∀ k : Fin n, natToAssign n i.val k = true → natToAssign n j.val k = true := by
        intro k hik
        cases hjk : natToAssign n j.val k
        · exfalso; exact (hsub k) (by simp [hik, hjk])
        · rfl
      have hle := assignToNat_le_of_subset hinc
      rw [assignToNat_natToAssign n i.val i.isLt, assignToNat_natToAssign n j.val j.isLt] at hle
      omega
  omega

/-- Lower and upper communication complexity bounds for `disjMatrix n`. -/
theorem disjMatrix_comm_bounds (n : Nat) :
    (∀ π : DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
      π.ComputesFn (disjMatrix n) → n ≤ π.ccCost) ∧
    HasCCCost (disjMatrix n) (n + 1) := by
  refine ⟨fun π hcomp => ?_, ?_⟩
  · have h := mehlhorn_schmidt_clog2_rank_le_ccCost ⟨π, Nat.le_refl _, hcomp⟩
    rw [disjMatrix_rank_eq, Nat.clog_pow _ _ (by decide)] at h
    exact h
  · exact hasCCCost_of_nat_encoding (disjMatrix n) n assignToNat (natToAssign n)
      assignToNat_lt natToAssign_assignToNat

/-- **Greater-Than Exact Rank (`gtMatrix`):** `matRank (gtMatrix n) = 2 ^ n - 1`. -/
theorem gtMatrix_rank_eq (n : Nat) : matRank (gtMatrix n) = 2 ^ n - 1 := by
  have hub : matRank (gtMatrix n) ≤ 2 ^ n - 1 := by
    have h := matRank_le_card_sub_one_of_zero_row (gtMatrix n)
      ⟨0, Nat.pow_pos (by decide)⟩ fun y => by simp [gtMatrix]
    simpa [Fintype.card_fin] using h
  have hlb : 2 ^ n - 1 ≤ matRank (gtMatrix n) := by
    let r : Fin (2 ^ n - 1) → Fin (2 ^ n) := fun i => ⟨i.val + 1, by omega⟩
    let c : Fin (2 ^ n - 1) → Fin (2 ^ n) := fun j => ⟨j.val, by omega⟩
    refine matRank_ge_of_lower_tri (gtMatrix n) (2 ^ n - 1) r c ?_ ?_
    · intro i
      simp [gtMatrix, r, c]
    · intro i j hij
      simp only [gtMatrix, r, c, decide_eq_false_iff_not]
      omega
  omega

/-- Lower and upper communication complexity bounds for `gtMatrix n`. -/
theorem gtMatrix_comm_bounds (n : Nat) :
    (1 ≤ n → ∀ π : DetCommProtocol (Fin (2 ^ n)) (Fin (2 ^ n)) Bool,
      π.ComputesFn (gtMatrix n) → n - 1 ≤ π.ccCost) ∧
    (2 ≤ n → ∀ π : DetCommProtocol (Fin (2 ^ n)) (Fin (2 ^ n)) Bool,
      π.ComputesFn (gtMatrix n) → n ≤ π.ccCost) ∧
    HasCCCost (gtMatrix n) (n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hn π hcomp
    have h := mehlhorn_schmidt_log2_rank_le_ccCost ⟨π, Nat.le_refl _, hcomp⟩
    rw [gtMatrix_rank_eq] at h
    have hpow : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
      rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
      simp only [Nat.add_sub_cancel]
      rw [Nat.pow_succ']
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      omega
    have hlog : n - 1 ≤ Nat.log 2 (2 ^ n - 1) :=
      (Nat.le_log_iff_pow_le (by decide) (by
        have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
        omega)).mpr hpow
    exact hlog.trans h
  · intro hn π hcomp
    have h := mehlhorn_schmidt_clog2_rank_le_ccCost ⟨π, Nat.le_refl _, hcomp⟩
    rw [gtMatrix_rank_eq] at h
    have hlt : 2 ^ (n - 1) < 2 ^ n - 1 := by
      rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
      have hk1 : 2 ≤ 2 ^ (k + 1) := by
        rw [Nat.pow_succ']
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
        omega
      rw [show k + 2 - 1 = k + 1 by omega, show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by rw [Nat.pow_succ']]
      omega
    have hclog : n ≤ Nat.clog 2 (2 ^ n - 1) := by
      by_contra hlt_n
      have hle : Nat.clog 2 (2 ^ n - 1) ≤ n - 1 := by omega
      have hpow := (Nat.clog_le_iff_le_pow (by decide)).mp hle
      omega
    exact hclog.trans h
  · exact hasCCCost_of_nat_encoding (gtMatrix n) n (fun x => x.val)
      (fun k => ⟨k % 2 ^ n, Nat.mod_lt k (Nat.pow_pos (by decide))⟩)
      (fun x => x.isLt) (fun x => Fin.ext (Nat.mod_eq_of_lt x.isLt))

private theorem ipMatrix_flip_toggle {n : Nat} (x y : Fin n → Bool) (i₀ : Fin n)
    (hx0 : x i₀ = true) :
    ipMatrix n x (fun i => if i = i₀ then !y i else y i) = !(ipMatrix n x y) := by
  classical
  let y' : Fin n → Bool := fun i => if i = i₀ then !y i else y i
  let s₁ := Finset.univ.filter (fun i : Fin n => x i && y' i)
  let s₂ := Finset.univ.filter (fun i : Fin n => x i && y i)
  have hdiff : s₁.card = s₂.card + 1 ∨ s₂.card = s₁.card + 1 := by
    cases hy0 : y i₀
    · left
      have heq : s₁ = insert i₀ s₂ := by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [s₁, s₂, y', hx0, hy0]
        · simp [s₁, s₂, y', hi]
      have hnot : i₀ ∉ s₂ := by simp [s₂, hy0]
      rw [heq, Finset.card_insert_of_notMem hnot]
    · right
      have heq : s₂ = insert i₀ s₁ := by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [s₁, s₂, y', hx0, hy0]
        · simp [s₁, s₂, y', hi]
      have hnot : i₀ ∉ s₁ := by simp [s₁, y', hy0]
      rw [heq, Finset.card_insert_of_notMem hnot]
  change decide (s₁.card % 2 = 1) = !(decide (s₂.card % 2 = 1))
  rcases hdiff with h | h <;> rw [h]
  · rcases Nat.mod_two_eq_zero_or_one s₂.card with hm | hm
    · have hm1 : (s₂.card + 1) % 2 = 1 := by omega
      simp [hm, hm1]
    · have hm1 : (s₂.card + 1) % 2 = 0 := by omega
      simp [hm, hm1]
  · rcases Nat.mod_two_eq_zero_or_one s₁.card with hm | hm
    · have hm1 : (s₁.card + 1) % 2 = 1 := by omega
      simp [hm, hm1]
    · have hm1 : (s₁.card + 1) % 2 = 0 := by omega
      simp [hm, hm1]

private theorem ipMatrix_flip_same {n : Nat} (x y : Fin n → Bool) (i₀ : Fin n)
    (hx0 : x i₀ = false) :
    ipMatrix n x (fun i => if i = i₀ then !y i else y i) = ipMatrix n x y := by
  have heq : (Finset.univ.filter fun i : Fin n => x i && (if i = i₀ then !y i else y i)) =
      Finset.univ.filter fun i : Fin n => x i && y i := by
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [hx0]
    · simp [hi]
  simp only [ipMatrix, heq]

/-- **Hadamard Orthogonality of `signedMatrix (ipMatrix n)`:**
`signedMatrix (ipMatrix n) * (signedMatrix (ipMatrix n))ᵀ = (2 ^ n : ℝ) • 1`. -/
theorem signedMatrix_ipMatrix_mul_transpose (n : Nat) :
    signedMatrix (ipMatrix n) * (signedMatrix (ipMatrix n))ᵀ =
      (2 ^ n : ℝ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) := by
  classical
  let H := signedMatrix (ipMatrix n)
  ext x x'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hxx' : x = x'
  · subst hxx'
    simp only [↓reduceIte, mul_one]
    have hsq : ∀ y : Fin n → Bool, H x y * H x y = 1 := fun y => by
      dsimp only [H, signedMatrix, Matrix.of_apply]
      cases ipMatrix n x y <;> norm_num
    have hsum : (∑ y : Fin n → Bool, H x y * H x y) = ∑ _y : Fin n → Bool, (1 : ℝ) :=
      Finset.sum_congr rfl fun y _ => hsq y
    change (∑ y : Fin n → Bool, H x y * H x y) = (2 ^ n : ℝ)
    rw [hsum]
    simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  · simp only [hxx', ↓reduceIte, mul_zero]
    have hdiff : ∃ i₀ : Fin n, x i₀ ≠ x' i₀ := by
      by_contra hsame
      push Not at hsame
      exact hxx' (funext hsame)
    obtain ⟨i₀, hi₀⟩ := hdiff
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun y i => if i = i₀ then !y i else y i
    refine Finset.sum_ninvolution flip ?_ ?_ (fun _ => Finset.mem_univ _) ?_
    · intro y
      dsimp only [H, signedMatrix, Matrix.of_apply, flip]
      rcases hx0 : x i₀ <;> rcases hx'0 : x' i₀
      · exfalso; exact hi₀ (hx0.trans hx'0.symm)
      · rw [ipMatrix_flip_same x y i₀ hx0, ipMatrix_flip_toggle x' y i₀ hx'0]
        cases ipMatrix n x y <;> cases ipMatrix n x' y <;> norm_num
      · rw [ipMatrix_flip_toggle x y i₀ hx0, ipMatrix_flip_same x' y i₀ hx'0]
        cases ipMatrix n x y <;> cases ipMatrix n x' y <;> norm_num
      · exfalso; exact hi₀ (hx0.trans hx'0.symm)
    · intro y _ hfix
      have hbit := congrFun hfix i₀
      simp only [flip, ↓reduceIte] at hbit
      cases hy : y i₀ <;> simp [hy] at hbit
    · intro y
      ext i
      by_cases hi : i = i₀ <;> simp [flip, hi]

/-- **Inner-Product Exact Signed & Boolean Ranks (`ipMatrix`):**
`signedRank (ipMatrix n) = 2 ^ n` and `matRank (ipMatrix n) = 2 ^ n - 1`. -/
theorem ipMatrix_ranks_eq (n : Nat) :
    signedRank (ipMatrix n) = 2 ^ n ∧ matRank (ipMatrix n) = 2 ^ n - 1 := by
  classical
  have hprod_rank :
      (signedMatrix (ipMatrix n) * (signedMatrix (ipMatrix n))ᵀ).rank = 2 ^ n := by
    rw [signedMatrix_ipMatrix_mul_transpose n]
    have hnz : (2 ^ n : ℝ) ∈ nonZeroDivisors ℝ :=
      mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (by norm_num))
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ hnz, Matrix.rank, Matrix.mulVecLin_one,
      LinearMap.range_id, finrank_top, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
  have hs_lb : 2 ^ n ≤ signedRank (ipMatrix n) := by
    rw [← hprod_rank]
    exact Matrix.rank_mul_le_left _ _
  have hs_ub : signedRank (ipMatrix n) ≤ 2 ^ n := by
    unfold signedRank
    rw [Matrix.rank]
    calc Module.finrank ℝ (LinearMap.range (signedMatrix (ipMatrix n)).mulVecLin)
        ≤ Module.finrank ℝ ((Fin n → Bool) → ℝ) := Submodule.finrank_le _
      _ = Fintype.card (Fin n → Bool) := Module.finrank_pi ℝ
      _ = 2 ^ n := by simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hs_eq : signedRank (ipMatrix n) = 2 ^ n := Nat.le_antisymm hs_ub hs_lb
  have hm_lb : 2 ^ n - 1 ≤ matRank (ipMatrix n) := by
    have h := signedRank_le_matRank_add_one (ipMatrix n)
    omega
  have hm_ub : matRank (ipMatrix n) ≤ 2 ^ n - 1 := by
    have h := matRank_le_card_sub_one_of_zero_row (ipMatrix n) (fun _ => false) fun y => by
      simp [ipMatrix]
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using h
  exact ⟨hs_eq, Nat.le_antisymm hm_ub hm_lb⟩

/-- Lower and upper communication complexity bounds for `ipMatrix n`. -/
theorem ipMatrix_comm_bounds (n : Nat) :
    (1 ≤ n → ∀ π : DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
      π.ComputesFn (ipMatrix n) → n - 1 ≤ π.ccCost) ∧
    (2 ≤ n → ∀ π : DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
      π.ComputesFn (ipMatrix n) → n ≤ π.ccCost) ∧
    HasCCCost (ipMatrix n) (n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hn π hcomp
    have h := mehlhorn_schmidt_log2_rank_le_ccCost ⟨π, Nat.le_refl _, hcomp⟩
    rw [(ipMatrix_ranks_eq n).2] at h
    have hpow : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
      rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
      simp only [Nat.add_sub_cancel]
      rw [Nat.pow_succ']
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      omega
    have hlog : n - 1 ≤ Nat.log 2 (2 ^ n - 1) :=
      (Nat.le_log_iff_pow_le (by decide) (by
        have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
        omega)).mpr hpow
    exact hlog.trans h
  · intro hn π hcomp
    have h := mehlhorn_schmidt_clog2_rank_le_ccCost ⟨π, Nat.le_refl _, hcomp⟩
    rw [(ipMatrix_ranks_eq n).2] at h
    have hlt : 2 ^ (n - 1) < 2 ^ n - 1 := by
      rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
      have hk1 : 2 ≤ 2 ^ (k + 1) := by
        rw [Nat.pow_succ']
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
        omega
      rw [show k + 2 - 1 = k + 1 by omega, show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by rw [Nat.pow_succ']]
      omega
    have hclog : n ≤ Nat.clog 2 (2 ^ n - 1) := by
      by_contra hlt_n
      have hle : Nat.clog 2 (2 ^ n - 1) ≤ n - 1 := by omega
      have hpow := (Nat.clog_le_iff_le_pow (by decide)).mp hle
      omega
    exact hclog.trans h
  · exact hasCCCost_of_nat_encoding (ipMatrix n) n assignToNat (natToAssign n)
      assignToNat_lt natToAssign_assignToNat

end PNP.LovettRootRankProtocolTheorem
