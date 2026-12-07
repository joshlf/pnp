/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GM07CodeRedundancyTradeoffCore

/-!
# Flagship Redundancy–Query Lower Bounds for Succinct Data Structures (Gál & Miltersen, 2007)

This module assembles the flagship redundancy–query trade-off theorems from:
- Anna Gál and Peter Bro Miltersen, *The cell probe complexity of succinct data structures*,
  Theoretical Computer Science 379(3):405–417, 2007, `doi:10.1016/j.tcs.2007.02.047`.

## Main Theorems

1. **Systematic Polynomial Evaluation Trade-Off (`gm07_systematic_polyEval_tradeoff`):**
   For every prime `p ≥ 4 n`, probe budget `t ≥ 1` with `8 t ≤ n`, and fully adaptive systematic
   cell-probe data structure evaluating degree-`< n` polynomials over `ZMod p` with `r` bits of
   auxiliary redundancy (`Aux = Fin (2 ^ r)`):
   `n * Nat.log 2 p ≤ (r + 1) * (4 * t)` (i.e. `r · t = Ω(n log p)`).
   Also includes an unconditional product form valid for all `t ≥ 1` and `p ≥ 2 n`, plus the
   `FullSystematicDS` corollary counting auxiliary probes.
2. **General Systematic Error-Correcting Code Trade-Off (`gm07_systematic_ecc_tradeoff`):**
   Generalizes Theorem 1 to every `(N, K, D_min)` error-correcting code over any finite alphabet
   `W` (`|W| = q`): `Nat.log 2 q * ((K * D_min) / (2 * N * t)) ≤ r + 1` for all `1 ≤ D_min ≤ N`,
   and `K * Nat.log 2 q ≤ (r + 1) * (4 * t)` whenever `3 * N ≤ 4 * D_min` and `8 * t ≤ K`.
3. **Tight Systematic Prefix-Sum & Bit-Vector `Rank` Trade-Off
   (`gm07_systematic_prefix_sum_and_rank_tradeoff`):**
   - Lower bounds: for `PrefixSum` over `ZMod m` (`m ≥ 2`), `n * Nat.log 2 m ≤ 24 * t * (r + 1)`
     whenever `8 * t ≤ n` (and unconditionally `n * Nat.log 2 m ≤ 16 * t * (r + 1) + 8 * t * Nat.log 2 m`);
     for binary `PrefixParity` and integer bit-vector `Rank`, `n ≤ 24 * t * (r + 1)` whenever
     `8 * t ≤ n` (and `n ≤ 16 * t * (r + 2)` for all `t ≥ 1`).
   - Matching constructive block-checkpoint upper bounds (`r = n / t` bits for `PrefixParity`,
     `n / t` checkpoints for `PrefixSum` and `BitRank`), proving `r · t = Θ(n)` is tight.
4. **Non-Systematic Succinct Barrier & Systematic vs. Non-Systematic Separation
   (`gm07_nonsystematic_succinct_barrier`, `gm07_systematic_vs_nonsystematic_separation`):**
   - Non-systematic `PolyEval(n, p)` adaptive cell-probe lower bound for arbitrary cell word
     size `w`: `n * Nat.log 2 p ≤ (r + 1) * (4 * t)` whenever `p ≥ 4 n`, `t ≥ 1`, `8 * t ≤ s`.
   - Monte Carlo randomized (`ε ≤ 1 / 16`) non-systematic `PolyEval(n, p)` lower bound.
   - Explicit separation between systematic and non-systematic storage: `PrefixSum` and
     `PrefixParity` allow non-systematic `r = 0, t = 1` structures, whereas systematic `t = 1`
     structures require `r = Ω(n)` bits, and `PolyEval(n, p)` resists both models.
-/

namespace PNP.GM07SuccinctRedundancyLBTheorem

open PNP.GM07SuccinctCellProbeCore
open PNP.GM07CodeRedundancyTradeoffCore

/-! ### Arithmetic Helpers for Explicit Constants -/

/-- Ceiling-division helper: when `1 ≤ t`, `8 * t ≤ m`, and `3 * N ≤ 4 * B`, the integer
`d = (m + 4 * t - 1) / (4 * t)` satisfies `m ≤ 4 * t * d`, `d ≤ m`, and `2 * N * t * d ≤ m * B`. -/
private theorem ceil_div_4t_props {m t N B : Nat} (ht : 1 ≤ t) (hm : 8 * t ≤ m)
    (hNB : 3 * N ≤ 4 * B) :
    let d := (m + 4 * t - 1) / (4 * t)
    m ≤ 4 * t * d ∧ d ≤ m ∧ 2 * N * t * d ≤ m * B := by
  intro d
  have h4t : 0 < 4 * t := by omega
  have hdm : 4 * t * d + (m + 4 * t - 1) % (4 * t) = m + 4 * t - 1 := by
    have h := Nat.div_add_mod (m + 4 * t - 1) (4 * t)
    simpa [d] using h
  have hmod : (m + 4 * t - 1) % (4 * t) < 4 * t := Nat.mod_lt _ h4t
  have hge : m ≤ 4 * t * d := by omega
  have hle : 4 * t * d ≤ m + 4 * t - 1 := by omega
  have h8td : 8 * t * d ≤ 3 * m := by
    have h2 : 8 * t * d = 2 * (4 * t * d) := by ring
    omega
  have hdm_le : d ≤ m := by
    have h1 : 8 * d ≤ 8 * t * d := by
      calc 8 * d = 8 * 1 * d := by ring
        _ ≤ 8 * t * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 8 ht)
    omega
  have hcond4 : 4 * (2 * N * t * d) ≤ 4 * (m * B) := by
    calc 4 * (2 * N * t * d)
        = (8 * t * d) * N := by ring
      _ ≤ (3 * m) * N := Nat.mul_le_mul_right N h8td
      _ = m * (3 * N) := by ring
      _ ≤ m * (4 * B) := Nat.mul_le_mul_left m hNB
      _ = 4 * (m * B) := by ring
  have hcond : 2 * N * t * d ≤ m * B := Nat.le_of_mul_le_mul_left hcond4 (by omega)
  exact ⟨hge, hdm_le, hcond⟩

/-- Helper: for any `n, t ≥ 1` with `8 * t ≤ n`, `n ≤ 24 * t * ((n / (8 * t) + 1) / 2)`. -/
private theorem le_mul_24t_half_ceil {n t : Nat} (ht : 1 ≤ t) (hnt : 8 * t ≤ n) :
    n ≤ 24 * t * ((n / (8 * t) + 1) / 2) := by
  have h8t : 0 < 8 * t := by omega
  set k := n / (8 * t)
  set c := (k + 1) / 2
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le h8t).2 (by simpa using hnt)
  have hc1 : 1 ≤ c := by omega
  have hkc : k + 1 ≤ 3 * c := by omega
  have hnlt : n < (k + 1) * (8 * t) := by
    have hdm : 8 * t * k + n % (8 * t) = n := Nat.div_add_mod n (8 * t)
    have hmod := Nat.mod_lt n h8t
    have hexp : (k + 1) * (8 * t) = 8 * t * k + 8 * t := by ring
    omega
  calc n ≤ (k + 1) * (8 * t) := Nat.le_of_lt hnlt
    _ ≤ (3 * c) * (8 * t) := Nat.mul_le_mul_right (8 * t) hkc
    _ = 24 * t * c := by ring

/-- Helper: for all `n, t ≥ 1`, `n ≤ 16 * t * ((n / (8 * t) + 1) / 2) + 8 * t`. -/
private theorem le_mul_16t_half_ceil_add {n t : Nat} (ht : 1 ≤ t) :
    n ≤ 16 * t * ((n / (8 * t) + 1) / 2) + 8 * t := by
  have h8t : 0 < 8 * t := by omega
  set k := n / (8 * t)
  set c := (k + 1) / 2
  have hkc : k ≤ 2 * c := by omega
  have hdm : 8 * t * k + n % (8 * t) = n := Nat.div_add_mod n (8 * t)
  have hmod := Nat.mod_lt n h8t
  have hmul : 8 * t * k ≤ 16 * t * c := by
    calc 8 * t * k ≤ 8 * t * (2 * c) := Nat.mul_le_mul_left (8 * t) hkc
      _ = 16 * t * c := by ring
  omega

/-! ### Theorem 1: Systematic Polynomial Evaluation Redundancy–Query Trade-Off -/

/-- **Gál–Miltersen (2007) Theorem 1 — Systematic Polynomial Evaluation (Sharp Exponential Form):**
For prime `p ≥ 2 * n`, any adaptive `t`-probe systematic data structure evaluating
degree-`< n` polynomials over `ZMod p` with `r` bits of redundancy satisfies
`p ^ (n / (4 * t)) ≤ 2 ^ (r + 1)` and `Nat.log 2 p * (n / (4 * t)) ≤ r + 1`. -/
theorem gm07_systematic_polyEval_floor_bound {n p r t : Nat} [Fact p.Prime]
    (hp : 2 * n ≤ p)
    (ds : SystematicDS n (ZMod p) (ZMod p) (ZMod p) (Fin (2 ^ r)) t (polyEvalTarget n p)) :
    p ^ (n / (4 * t)) ≤ 2 ^ (r + 1) ∧ Nat.log 2 p * (n / (4 * t)) ≤ r + 1 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  have : Nonempty (ZMod p) := ⟨0⟩
  let d := n / (4 * t)
  have hdn : d ≤ n := Nat.div_le_self n (4 * t)
  have h4td : 4 * t * d ≤ n := by
    simpa [d, Nat.mul_comm] using Nat.div_mul_le_self n (4 * t)
  have hB : p ≤ 2 * (p - n + 1) := by omega
  have hcond : 2 * Fintype.card (ZMod p) * t * d ≤ n * (Fintype.card (ZMod p) - n + 1) := by
    rw [ZMod.card p]
    have h2 : 2 * (2 * p * t * d) ≤ 2 * (n * (p - n + 1)) := by
      calc 2 * (2 * p * t * d) = (4 * t * d) * p := by ring
        _ ≤ n * (2 * (p - n + 1)) := Nat.mul_le_mul h4td hB
        _ = 2 * (n * (p - n + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hpow := gm07_systematic_ecc_pow_bound ds (polyEval_agreement_threshold n p)
    (by rw [ZMod.card p]; omega) hdn hcond
  have hpow' : p ^ d ≤ 2 ^ (r + 1) := by
    rw [ZMod.card p, Fintype.card_fin] at hpow
    rw [pow_succ, Nat.mul_comm _ 2]
    exact hpow
  exact ⟨hpow', log2_mul_le_of_pow_le_two_pow hp_pos hpow'⟩

/-- **Gál–Miltersen (2007) Theorem 1 — Unconditional Product Form (All `t ≥ 1`):**
For every prime `p ≥ 2 * n` and every `t ≥ 1`, any adaptive `t`-probe systematic data structure
for `PolyEval(n, p)` with `r` bits of redundancy satisfies
`n * Nat.log 2 p ≤ 4 * t * (r + 1 + Nat.log 2 p)`. -/
theorem gm07_systematic_polyEval_tradeoff_unconditional {n p r t : Nat} [Fact p.Prime]
    (hp : 2 * n ≤ p) (ht : 1 ≤ t)
    (ds : SystematicDS n (ZMod p) (ZMod p) (ZMod p) (Fin (2 ^ r)) t (polyEvalTarget n p)) :
    n * Nat.log 2 p ≤ 4 * t * (r + 1 + Nat.log 2 p) := by
  have hlog := (gm07_systematic_polyEval_floor_bound hp ds).2
  have h4t : 0 < 4 * t := by omega
  have hdm := Nat.div_add_mod n (4 * t)
  have hmod := Nat.mod_lt n h4t
  have hn_le : n ≤ 4 * t * (n / (4 * t)) + 4 * t := by omega
  calc n * Nat.log 2 p
      ≤ (4 * t * (n / (4 * t)) + 4 * t) * Nat.log 2 p := Nat.mul_le_mul_right _ hn_le
    _ = 4 * t * (Nat.log 2 p * (n / (4 * t)) + Nat.log 2 p) := by ring
    _ ≤ 4 * t * (r + 1 + Nat.log 2 p) :=
        Nat.mul_le_mul_left (4 * t) (Nat.add_le_add_right hlog _)

/-- **Gál–Miltersen (2007) Theorem 1 — Flagship Systematic Polynomial Evaluation Trade-Off:**
For every prime `p ≥ 4 * n`, probe budget `t ≥ 1` with `8 * t ≤ n`, and fully adaptive systematic
cell-probe data structure evaluating degree-`< n` polynomials over `ZMod p` with `r` bits of
auxiliary redundancy (`Aux = Fin (2 ^ r)`),
`n * Nat.log 2 p ≤ (r + 1) * (4 * t)` (i.e. `r · t = Ω(n log p)`). -/
theorem gm07_systematic_polyEval_tradeoff {n p r t : Nat} [Fact p.Prime]
    (hp : 4 * n ≤ p) (ht : 1 ≤ t) (hnt : 8 * t ≤ n)
    (ds : SystematicDS n (ZMod p) (ZMod p) (ZMod p) (Fin (2 ^ r)) t (polyEvalTarget n p)) :
    n * Nat.log 2 p ≤ (r + 1) * (4 * t) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  have : Nonempty (ZMod p) := ⟨0⟩
  let d := (n + 4 * t - 1) / (4 * t)
  have hNB : 3 * p ≤ 4 * (p - n + 1) := by omega
  have ⟨hge, hdn, hcond0⟩ := ceil_div_4t_props ht hnt hNB
  have hcond : 2 * Fintype.card (ZMod p) * t * d ≤ n * (Fintype.card (ZMod p) - n + 1) := by
    simpa [ZMod.card p] using hcond0
  have hpow := gm07_systematic_ecc_pow_bound ds (polyEval_agreement_threshold n p)
    (by rw [ZMod.card p]; omega) hdn hcond
  have hpow' : p ^ d ≤ 2 ^ (r + 1) := by
    rw [ZMod.card p, Fintype.card_fin] at hpow
    rw [pow_succ, Nat.mul_comm _ 2]
    exact hpow
  have hlog : Nat.log 2 p * d ≤ r + 1 := log2_mul_le_of_pow_le_two_pow hp_pos hpow'
  calc n * Nat.log 2 p
      ≤ (4 * t * d) * Nat.log 2 p := Nat.mul_le_mul_right _ hge
    _ = (Nat.log 2 p * d) * (4 * t) := by ring
    _ ≤ (r + 1) * (4 * t) := Nat.mul_le_mul_right (4 * t) hlog

/-- **Full-Systematic Polynomial Evaluation Corollary:**
For a `FullSystematicDS` storing `n` raw coefficients in `ZMod p` plus `s_aux` auxiliary words
of `w_aux` bits each (`Fin (2 ^ w_aux)`), counting both raw and auxiliary probes,
`n * Nat.log 2 p ≤ (s_aux * w_aux + 1) * (4 * t)`. -/
theorem gm07_fullSystematic_polyEval_tradeoff {n s_aux w_aux p t : Nat} [Fact p.Prime]
    (hp : 4 * n ≤ p) (ht : 1 ≤ t) (hnt : 8 * t ≤ n)
    (ds : FullSystematicDS n s_aux (ZMod p) (Fin (2 ^ w_aux)) (ZMod p) (ZMod p) t
      (polyEvalTarget n p)) :
    n * Nat.log 2 p ≤ (s_aux * w_aux + 1) * (4 * t) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  have : Nonempty (ZMod p) := ⟨0⟩
  let d := (n + 4 * t - 1) / (4 * t)
  have hNB : 3 * p ≤ 4 * (p - n + 1) := by omega
  have ⟨hge, hdn, hcond0⟩ := ceil_div_4t_props ht hnt hNB
  have hcond : 2 * Fintype.card (ZMod p) * t * d ≤ n * (Fintype.card (ZMod p) - n + 1) := by
    simpa [ZMod.card p] using hcond0
  have hpow := gm07_fullSystematic_ecc_pow_bound ds (polyEval_agreement_threshold n p)
    (by rw [ZMod.card p]; omega) hdn hcond
  have hpow' : p ^ d ≤ 2 ^ (s_aux * w_aux + 1) := by
    rw [ZMod.card p, Fintype.card_fin, ← Nat.pow_mul] at hpow
    have hcomm : w_aux * s_aux = s_aux * w_aux := Nat.mul_comm _ _
    rw [hcomm] at hpow
    rw [pow_succ, Nat.mul_comm _ 2]
    exact hpow
  have hlog : Nat.log 2 p * d ≤ s_aux * w_aux + 1 := log2_mul_le_of_pow_le_two_pow hp_pos hpow'
  calc n * Nat.log 2 p
      ≤ (4 * t * d) * Nat.log 2 p := Nat.mul_le_mul_right _ hge
    _ = (Nat.log 2 p * d) * (4 * t) := by ring
    _ ≤ (s_aux * w_aux + 1) * (4 * t) := Nat.mul_le_mul_right (4 * t) hlog

/-! ### Theorem 2: General Systematic `(N, K, D)` Error-Correcting Code Trade-Off -/

/-- **General Systematic ECC Trade-Off (Arbitrary Distance `D_min`):**
For any `(N, K, D_min)` error-correcting code `target : (Fin K → W) → Q → A` (`N = |Q|`,
`1 ≤ D_min ≤ N`) and any adaptive `t`-probe (`t ≥ 1`) systematic data structure with `r` bits
of redundancy:
`Fintype.card W ^ ((K * D_min) / (2 * N * t)) ≤ 2 ^ (r + 1)` and
`Nat.log 2 (Fintype.card W) * ((K * D_min) / (2 * N * t)) ≤ r + 1`. -/
theorem gm07_systematic_ecc_general_distance {K r t D_min : Nat} {W Q A : Type}
    [Fintype W] [Nonempty W] [Fintype Q] [DecidableEq A]
    {target : (Fin K → W) → Q → A}
    (hD : HasMinDistance target D_min) (hDpos : 1 ≤ D_min) (hDN : D_min ≤ Fintype.card Q)
    (ht : 1 ≤ t)
    (ds : SystematicDS K W Q A (Fin (2 ^ r)) t target) :
    Fintype.card W ^ ((K * D_min) / (2 * Fintype.card Q * t)) ≤ 2 ^ (r + 1) ∧
    Nat.log 2 (Fintype.card W) * ((K * D_min) / (2 * Fintype.card Q * t)) ≤ r + 1 := by
  let N := Fintype.card Q
  let M := N - D_min + 1
  have hM : HasAgreementThreshold target M := hasAgreementThreshold_of_minDistance hD
  have hMN : M ≤ N := by omega
  have hB : N - M + 1 = D_min := by omega
  let d := (K * D_min) / (2 * N * t)
  have h2Nt_pos : 0 < 2 * N * t := by
    have hNpos : 0 < N := lt_of_lt_of_le hDpos hDN
    exact Nat.mul_pos (Nat.mul_pos (by omega) hNpos) ht
  have hdK : d ≤ K := by
    rw [Nat.div_le_iff_le_mul_add_pred h2Nt_pos]
    have h1 : K * D_min ≤ 2 * N * t * K := by
      have hcomm : 2 * N * t * K = K * (2 * N * t) := by ring
      rw [hcomm]
      refine Nat.mul_le_mul_left K ?_
      have : D_min * 1 ≤ N * (2 * t) := Nat.mul_le_mul hDN (by omega)
      linarith
    exact le_trans h1 (Nat.le_add_right _ _)
  have hcond : 2 * N * t * d ≤ K * (N - M + 1) := by
    rw [hB]
    simpa [d, Nat.mul_comm] using Nat.div_mul_le_self (K * D_min) (2 * N * t)
  have hpow := gm07_systematic_ecc_pow_bound ds hM hMN hdK hcond
  have hpow' : Fintype.card W ^ d ≤ 2 ^ (r + 1) := by
    rw [Fintype.card_fin] at hpow
    rw [pow_succ, Nat.mul_comm _ 2]
    exact hpow
  exact ⟨hpow', log2_mul_le_of_pow_le_two_pow Fintype.card_pos hpow'⟩

/-- **Flagship Systematic ECC Trade-Off (`gm07_systematic_ecc_tradeoff`):**
For any `(N, K, D_min)` error-correcting code over alphabet `W` (`|W| = q`) with high relative
distance `3 * N ≤ 4 * D_min` (equivalently `N ≥ 4 * (N - D_min)`) and `1 ≤ D_min ≤ N`,
every adaptive `t`-probe (`t ≥ 1`, `8 * t ≤ K`) systematic data structure with `r` bits of
redundancy satisfies `K * Nat.log 2 (Fintype.card W) ≤ (r + 1) * (4 * t)`. -/
theorem gm07_systematic_ecc_tradeoff {K r t D_min : Nat} {W Q A : Type}
    [Fintype W] [Nonempty W] [Fintype Q] [DecidableEq A]
    {target : (Fin K → W) → Q → A}
    (hD : HasMinDistance target D_min) (hDpos : 1 ≤ D_min) (hDN : D_min ≤ Fintype.card Q)
    (hhigh : 3 * Fintype.card Q ≤ 4 * D_min) (ht : 1 ≤ t) (hKt : 8 * t ≤ K)
    (ds : SystematicDS K W Q A (Fin (2 ^ r)) t target) :
    K * Nat.log 2 (Fintype.card W) ≤ (r + 1) * (4 * t) := by
  let N := Fintype.card Q
  let M := N - D_min + 1
  have hM : HasAgreementThreshold target M := hasAgreementThreshold_of_minDistance hD
  have hMN : M ≤ N := by omega
  have hB : N - M + 1 = D_min := by omega
  let d := (K + 4 * t - 1) / (4 * t)
  have ⟨hge, hdK, hcond0⟩ := ceil_div_4t_props ht hKt hhigh
  have hcond : 2 * N * t * d ≤ K * (N - M + 1) := by rw [hB]; exact hcond0
  have hpow := gm07_systematic_ecc_pow_bound ds hM hMN hdK hcond
  have hpow' : Fintype.card W ^ d ≤ 2 ^ (r + 1) := by
    rw [Fintype.card_fin] at hpow
    rw [pow_succ, Nat.mul_comm _ 2]
    exact hpow
  have hlog : Nat.log 2 (Fintype.card W) * d ≤ r + 1 :=
    log2_mul_le_of_pow_le_two_pow Fintype.card_pos hpow'
  calc K * Nat.log 2 (Fintype.card W)
      ≤ (4 * t * d) * Nat.log 2 (Fintype.card W) := Nat.mul_le_mul_right _ hge
    _ = (Nat.log 2 (Fintype.card W) * d) * (4 * t) := by ring
    _ ≤ (r + 1) * (4 * t) := Nat.mul_le_mul_right (4 * t) hlog

/-! ### Theorem 3: Tight Systematic Prefix-Sum & Bit-Vector `Rank` Trade-Off -/

/-- **Systematic Prefix-Sum Lower Bound over `ZMod m` (`m ≥ 2`):**
Any adaptive `t`-probe (`t ≥ 1`) systematic data structure for `prefixSumTarget n m` with `r`
bits of redundancy satisfies `Nat.log 2 m * ((n / (8 * t) + 1) / 2) ≤ r + 1`, and:
- unconditionally `n * Nat.log 2 m ≤ 16 * t * (r + 1) + 8 * t * Nat.log 2 m`;
- whenever `8 * t ≤ n`, `n * Nat.log 2 m ≤ 24 * t * (r + 1)`. -/
theorem gm07_systematic_prefixSum_tradeoff {n m r t : Nat} (hm : 2 ≤ m) (ht : 1 ≤ t)
    (ds : SystematicDS n (ZMod m) (Fin n) (ZMod m) (Fin (2 ^ r)) t (prefixSumTarget n m)) :
    Nat.log 2 m * ((n / (8 * t) + 1) / 2) ≤ r + 1 ∧
    n * Nat.log 2 m ≤ 16 * t * (r + 1) + 8 * t * Nat.log 2 m ∧
    (8 * t ≤ n → n * Nat.log 2 m ≤ 24 * t * (r + 1)) := by
  have hpow := gm07_systematic_prefixSum_pow_bound hm ht ds
  have hpow' : m ^ ((n / (8 * t) + 1) / 2) ≤ 2 ^ (r + 1) := by
    rw [Fintype.card_fin] at hpow
    simpa [pow_succ, Nat.mul_comm] using hpow
  have hlog : Nat.log 2 m * ((n / (8 * t) + 1) / 2) ≤ r + 1 :=
    log2_mul_le_of_pow_le_two_pow (by omega) hpow'
  refine ⟨hlog, ?_, ?_⟩
  · have h1 := le_mul_16t_half_ceil_add (n := n) ht
    calc n * Nat.log 2 m
        ≤ (16 * t * ((n / (8 * t) + 1) / 2) + 8 * t) * Nat.log 2 m := Nat.mul_le_mul_right _ h1
      _ = 16 * t * (Nat.log 2 m * ((n / (8 * t) + 1) / 2)) + 8 * t * Nat.log 2 m := by ring
      _ ≤ 16 * t * (r + 1) + 8 * t * Nat.log 2 m :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (16 * t) hlog) _
  · intro hnt
    have h2 := le_mul_24t_half_ceil ht hnt
    calc n * Nat.log 2 m
        ≤ (24 * t * ((n / (8 * t) + 1) / 2)) * Nat.log 2 m := Nat.mul_le_mul_right _ h2
      _ = 24 * t * (Nat.log 2 m * ((n / (8 * t) + 1) / 2)) := by ring
      _ ≤ 24 * t * (r + 1) := Nat.mul_le_mul_left (24 * t) hlog

/-- **Systematic Binary `PrefixParity` Lower Bound (`r · t = Ω(n)`):**
Any adaptive `t`-probe (`t ≥ 1`) systematic data structure for `prefixParityTarget n` with `r`
bits of redundancy satisfies `(n / (8 * t) + 1) / 2 ≤ r + 1`, unconditionally
`n ≤ 16 * t * (r + 2)`, and whenever `8 * t ≤ n`, `n ≤ 24 * t * (r + 1)`. -/
theorem gm07_systematic_prefixParity_tradeoff {n r t : Nat} (ht : 1 ≤ t)
    (ds : SystematicDS n Bool (Fin n) (ZMod 2) (Fin (2 ^ r)) t (prefixParityTarget n)) :
    (n / (8 * t) + 1) / 2 ≤ r + 1 ∧
    n ≤ 16 * t * (r + 2) ∧
    (8 * t ≤ n → n ≤ 24 * t * (r + 1)) := by
  have hpow := gm07_systematic_prefixParity_pow_bound ht ds
  have hpow' : 2 ^ ((n / (8 * t) + 1) / 2) ≤ 2 ^ (r + 1) := by
    rw [Fintype.card_fin] at hpow
    simpa [pow_succ, Nat.mul_comm] using hpow
  have hle : (n / (8 * t) + 1) / 2 ≤ r + 1 :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hpow'
  refine ⟨hle, ?_, ?_⟩
  · have h1 := le_mul_16t_half_ceil_add (n := n) ht
    calc n ≤ 16 * t * ((n / (8 * t) + 1) / 2) + 8 * t := h1
      _ ≤ 16 * t * (r + 1) + 16 * t := by
          have := Nat.mul_le_mul_left (16 * t) hle
          omega
      _ = 16 * t * (r + 2) := by ring
  · intro hnt
    have h2 := le_mul_24t_half_ceil ht hnt
    exact le_trans h2 (Nat.mul_le_mul_left (24 * t) hle)

/-- **Systematic Bit-Vector `Rank` Lower Bound (`r · t = Ω(n)`):**
Any adaptive `t`-probe (`t ≥ 1`) systematic data structure for `bitRankTarget n` with `r` bits
of redundancy satisfies `(n / (8 * t) + 1) / 2 ≤ r + 1`, unconditionally `n ≤ 16 * t * (r + 2)`,
and whenever `8 * t ≤ n`, `n ≤ 24 * t * (r + 1)`. -/
theorem gm07_systematic_bitRank_tradeoff {n r t : Nat} (ht : 1 ≤ t)
    (ds : SystematicDS n Bool (Fin n) Nat (Fin (2 ^ r)) t (bitRankTarget n)) :
    (n / (8 * t) + 1) / 2 ≤ r + 1 ∧
    n ≤ 16 * t * (r + 2) ∧
    (8 * t ≤ n → n ≤ 24 * t * (r + 1)) := by
  have hpow := gm07_systematic_bitRank_pow_bound ht ds
  have hpow' : 2 ^ ((n / (8 * t) + 1) / 2) ≤ 2 ^ (r + 1) := by
    rw [Fintype.card_fin] at hpow
    simpa [pow_succ, Nat.mul_comm] using hpow
  have hle : (n / (8 * t) + 1) / 2 ≤ r + 1 :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hpow'
  refine ⟨hle, ?_, ?_⟩
  · have h1 := le_mul_16t_half_ceil_add (n := n) ht
    calc n ≤ 16 * t * ((n / (8 * t) + 1) / 2) + 8 * t := h1
      _ ≤ 16 * t * (r + 1) + 16 * t := by
          have := Nat.mul_le_mul_left (16 * t) hle
          omega
      _ = 16 * t * (r + 2) := by ring
  · intro hnt
    have h2 := le_mul_24t_half_ceil ht hnt
    exact le_trans h2 (Nat.mul_le_mul_left (24 * t) hle)

/-- **Flagship Tightness Package for Systematic Prefix-Sum, Prefix-Parity, and Bit-Vector `Rank`
(`gm07_systematic_prefix_sum_and_rank_tradeoff`):**
Establishes that the systematic redundancy–query trade-off `r · t = Θ(n)` (and `Θ(n log m)`
over `ZMod m`) is tight up to explicit constant factors, pairing the unconditional lower bounds
with constructive block-checkpoint upper bounds. -/
theorem gm07_systematic_prefix_sum_and_rank_tradeoff (n t : Nat) (ht : 1 ≤ t) :
    -- (1) Lower bound for systematic `PrefixParity`: `r · t = Ω(n)`.
    (∀ r : Nat, SystematicDS n Bool (Fin n) (ZMod 2) (Fin (2 ^ r)) t (prefixParityTarget n) →
      n ≤ 16 * t * (r + 2) ∧ (8 * t ≤ n → n ≤ 24 * t * (r + 1))) ∧
    -- (2) Lower bound for systematic bit-vector `Rank`: `r · t = Ω(n)`.
    (∀ r : Nat, SystematicDS n Bool (Fin n) Nat (Fin (2 ^ r)) t (bitRankTarget n) →
      n ≤ 16 * t * (r + 2) ∧ (8 * t ≤ n → n ≤ 24 * t * (r + 1))) ∧
    -- (3) Lower bound for systematic `PrefixSum` over `ZMod m` (`m ≥ 2`): `r · t = Ω(n log m)`.
    (∀ (m r : Nat), 2 ≤ m →
      SystematicDS n (ZMod m) (Fin n) (ZMod m) (Fin (2 ^ r)) t (prefixSumTarget n m) →
      n * Nat.log 2 m ≤ 16 * t * (r + 1) + 8 * t * Nat.log 2 m ∧
      (8 * t ≤ n → n * Nat.log 2 m ≤ 24 * t * (r + 1))) ∧
    -- (4) Matching constructive systematic upper bound for `PrefixParity`: `r = n / t` bits!
    (∃ (Aux : Type) (_ : Fintype Aux), Fintype.card Aux = 2 ^ (n / t) ∧
      Nonempty (SystematicDS n Bool (Fin n) (ZMod 2) Aux t (prefixParityTarget n))) ∧
    -- (5) Matching constructive systematic upper bound for `PrefixSum` over `ZMod m`: `m^(n/t)` states!
    (∀ m : Nat, [NeZero m] →
      ∃ (Aux : Type) (_ : Fintype Aux), Fintype.card Aux = m ^ (n / t) ∧
        Nonempty (SystematicDS n (ZMod m) (Fin n) (ZMod m) Aux t (prefixSumTarget n m))) ∧
    -- (6) Constructive systematic block-checkpoint upper bound for `BitRank`: `(n + 1)^(n/t)` states!
    (∃ (Aux : Type) (_ : Fintype Aux), Fintype.card Aux = (n + 1) ^ (n / t) ∧
      Nonempty (SystematicDS n Bool (Fin n) Nat Aux t (bitRankTarget n))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r ds
    have h := gm07_systematic_prefixParity_tradeoff ht ds
    exact ⟨h.2.1, h.2.2⟩
  · intro r ds
    have h := gm07_systematic_bitRank_tradeoff ht ds
    exact ⟨h.2.1, h.2.2⟩
  · intro m r hm ds
    have h := gm07_systematic_prefixSum_tradeoff hm ht ds
    exact ⟨h.2.1, h.2.2⟩
  · refine ⟨Fin (n / t) → Bool, inferInstance, ?_,
      ⟨prefixParity_systematic_upper_bound n t ht⟩⟩
    simp [Fintype.card_fin]
  · intro m _
    refine ⟨Fin (n / t) → ZMod m, inferInstance, ?_,
      ⟨prefixSum_systematic_upper_bound n m t ht⟩⟩
    simp [Fintype.card_fin, ZMod.card]
  · refine ⟨Fin (n / t) → Fin (n + 1), inferInstance, ?_,
      ⟨bitRank_systematic_upper_bound n t ht⟩⟩
    simp [Fintype.card_fin]

/-! ### Theorem 4: Non-Systematic Succinct Barrier & Systematic vs. Non-Systematic Separation -/

/-- **Non-Systematic `PolyEval(n, p)` Adaptive Cell-Probe Lower Bound (Arbitrary Word Size `w`):**
For any prime `p ≥ 4 * n`, any cell word width `w : Nat`, table size `s` with `8 * t ≤ s`
(`t ≥ 1`), and any general (non-systematic) adaptive `t`-probe `SuccinctDS` solving
`polyEvalTarget n p` with at most `r` bits of redundancy (`2^(w * s) ≤ p^n * 2^r`):
`n * Nat.log 2 p ≤ (r + 1) * (4 * t)`. -/
theorem gm07_nonsystematic_polyEval_tradeoff {n p s w r t : Nat} [Fact p.Prime]
    (hp : 4 * n ≤ p) (ht : 1 ≤ t) (hst : 8 * t ≤ s)
    (ds : SuccinctDS (Fin n → ZMod p) (ZMod p) (ZMod p) s (Fin (2 ^ w)) t (polyEvalTarget n p))
    (hred : HasRedundancyBits (Fin n → ZMod p) s (Fin (2 ^ w)) r) :
    n * Nat.log 2 p ≤ (r + 1) * (4 * t) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  have : Nonempty (Fin n → ZMod p) := ⟨fun _ => 0⟩
  -- Information-theoretic space bound: `p^n ≤ 2^(w * s)` gives `n * Nat.log 2 p ≤ w * s`.
  have hsep : IsSeparating (polyEvalTarget n p) :=
    isSeparating_of_agreementThreshold (polyEval_agreement_threshold n p)
      (by rw [ZMod.card p]; omega)
  have hmem := ds.card_le_mem_card hsep
  have hmem' : p ^ n ≤ 2 ^ (w * s) := by
    simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.pow_mul] using hmem
  have hws_lb : n * Nat.log 2 p ≤ w * s := by
    have h := log2_mul_le_of_pow_le_two_pow hp_pos hmem'
    simpa [Nat.mul_comm] using h
  -- Adaptive publishing bound on `s` cells with `d = ⌈s / (4 * t)⌉`.
  let d := (s + 4 * t - 1) / (4 * t)
  have hNB : 3 * p ≤ 4 * (p - n + 1) := by omega
  have ⟨hge, hds, hcond0⟩ := ceil_div_4t_props ht hst hNB
  have hcond : 2 * Fintype.card (ZMod p) * t * d ≤ s * (Fintype.card (ZMod p) - n + 1) := by
    simpa [ZMod.card p] using hcond0
  have hpow := gm07_nonsystematic_ecc_redundancy_bound ds hred
    (polyEval_agreement_threshold n p) (by rw [ZMod.card p]; omega) hds hcond
  have hwd : w * d ≤ r + 1 := by
    rw [Fintype.card_fin] at hpow
    exact mul_le_of_pow_le_two_pow hpow
  calc n * Nat.log 2 p
      ≤ w * s := hws_lb
    _ ≤ w * (4 * t * d) := Nat.mul_le_mul_left w hge
    _ = (w * d) * (4 * t) := by ring
    _ ≤ (r + 1) * (4 * t) := Nat.mul_le_mul_right (4 * t) hwd

/-- **General Non-Systematic ECC Barrier (Arbitrary Word Size `w`):**
For any code `target : D → Q → A` with minimum distance `D_min` (`1 ≤ D_min ≤ N`,
`3 * N ≤ 4 * D_min`), any nonempty finite input space `D`, and any non-systematic adaptive
`t`-probe `SuccinctDS` over `s` cells of `w` bits (`8 * t ≤ s`, `t ≥ 1`) with `r` bits of
redundancy (`(2^w)^s ≤ |D| · 2^r`),
`Nat.log 2 (Fintype.card D) ≤ (r + 1) * (4 * t)`. -/
theorem gm07_nonsystematic_ecc_tradeoff {D Q A : Type}
    [Fintype D] [Nonempty D] [Fintype Q] [DecidableEq A]
    {s w r t D_min : Nat} {target : D → Q → A}
    (hD : HasMinDistance target D_min) (hDpos : 1 ≤ D_min) (hDN : D_min ≤ Fintype.card Q)
    (hhigh : 3 * Fintype.card Q ≤ 4 * D_min) (ht : 1 ≤ t) (hst : 8 * t ≤ s)
    (ds : SuccinctDS D Q A s (Fin (2 ^ w)) t target)
    (hred : HasRedundancyBits D s (Fin (2 ^ w)) r) :
    Nat.log 2 (Fintype.card D) ≤ (r + 1) * (4 * t) := by
  let N := Fintype.card Q
  let M := N - D_min + 1
  have hM : HasAgreementThreshold target M := hasAgreementThreshold_of_minDistance hD
  have hMN : M ≤ N := by omega
  have hB : N - M + 1 = D_min := by omega
  have hsep : IsSeparating target := isSeparating_of_minDistance hD hDpos
  have hmem := ds.card_le_mem_card hsep
  have hmem' : Fintype.card D ≤ 2 ^ (w * s) := by
    simpa [Fintype.card_fin, Nat.pow_mul] using hmem
  have hws_lb : Nat.log 2 (Fintype.card D) ≤ w * s := by
    have h := log2_mul_le_of_pow_le_two_pow (d := 1) Fintype.card_pos (by simpa using hmem')
    simpa using h
  let d := (s + 4 * t - 1) / (4 * t)
  have ⟨hge, hds, hcond0⟩ := ceil_div_4t_props ht hst hhigh
  have hcond : 2 * N * t * d ≤ s * (N - M + 1) := by rw [hB]; exact hcond0
  have hpow := gm07_nonsystematic_ecc_redundancy_bound ds hred hM hMN hds hcond
  have hwd : w * d ≤ r + 1 := by
    rw [Fintype.card_fin] at hpow
    exact mul_le_of_pow_le_two_pow hpow
  calc Nat.log 2 (Fintype.card D)
      ≤ w * s := hws_lb
    _ ≤ w * (4 * t * d) := Nat.mul_le_mul_left w hge
    _ = (w * d) * (4 * t) := by ring
    _ ≤ (r + 1) * (4 * t) := Nat.mul_le_mul_right (4 * t) hwd

/-- **Monte Carlo Randomized (`ε ≤ 1 / 16`) Non-Systematic `PolyEval(n, p)` Lower Bound:**
For prime `p ≥ 4 * n`, cell width `w`, table size `s` (`8 * t ≤ s`, `t ≥ 1`), and any finite
randomized adaptive `t`-probe cell-probe ensemble with worst-case error `≤ 1 / 16` per `(x, q)`
and `r` bits of redundancy,
`w * (s / (4 * t)) ≤ r + 2` and `n * Nat.log 2 p ≤ 8 * t * (r + 2) + 2`. -/
theorem gm07_randomized_polyEval_tradeoff {n p s w r t K : Nat} [Fact p.Prime]
    (hp : 4 * n ≤ p) (ht : 1 ≤ t) (hst : 8 * t ≤ s)
    (rds : RandCellProbeDS (Fin n → ZMod p) (ZMod p) (ZMod p) s (Fin (2 ^ w)) t K)
    (herr : rds.HasErrorLe (polyEvalTarget n p) 1 16)
    (hred : HasRedundancyBits (Fin n → ZMod p) s (Fin (2 ^ w)) r) :
    w * (s / (4 * t)) ≤ r + 2 ∧ n * Nat.log 2 p ≤ 8 * t * (r + 2) + 2 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  have : Nonempty (Fin n → ZMod p) := ⟨fun _ => 0⟩
  have h4M : 4 * n ≤ Fintype.card (ZMod p) := by rw [ZMod.card p]; exact hp
  -- Apply randomized bound at `d = 0` to get `p^n ≤ 4 * 2^(w * s) = 2^(w * s + 2)`.
  have hmem0 := gm07_randomized_ecc_pow_bound rds herr
    (polyEval_agreement_threshold n p) h4M (Nat.zero_le s) (by simp)
  have hmem0' : p ^ n ≤ 2 ^ (w * s + 2) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_zero, mul_one,
      ← Nat.pow_mul] at hmem0
    have h4 : 4 * 2 ^ (w * s) = 2 ^ (w * s + 2) := by
      rw [pow_succ, pow_succ]; ring
    omega
  have hws_lb : n * Nat.log 2 p ≤ w * s + 2 := by
    have h := log2_mul_le_of_pow_le_two_pow hp_pos hmem0'
    simpa [Nat.mul_comm] using h
  -- Apply randomized redundancy bound at `d = s / (4 * t)`.
  let d := s / (4 * t)
  have hds : d ≤ s := Nat.div_le_self s (4 * t)
  have h4td : 4 * t * d ≤ s := by
    simpa [d, Nat.mul_comm] using Nat.div_mul_le_self s (4 * t)
  have hpow := gm07_randomized_ecc_redundancy_bound rds herr hred
    (polyEval_agreement_threshold n p) h4M hds h4td
  have hwd : w * d ≤ r + 2 := by
    rw [Fintype.card_fin] at hpow
    exact mul_le_of_pow_le_two_pow hpow
  -- Since `8 * t ≤ s`, `d ≥ 1`, so `s ≤ 8 * t * d`.
  have h4t : 0 < 4 * t := by omega
  have hd1 : 1 ≤ d := (Nat.le_div_iff_mul_le h4t).2 (by omega)
  have hs_le : s ≤ 8 * t * d := by
    have hdm : 4 * t * d + s % (4 * t) = s := Nat.div_add_mod s (4 * t)
    have hmod := Nat.mod_lt s h4t
    have h1 : 4 * t * d + 4 * t ≤ 8 * t * d := by
      have : 4 * t * 1 ≤ 4 * t * d := Nat.mul_le_mul_left (4 * t) hd1
      linarith
    omega
  refine ⟨hwd, ?_⟩
  calc n * Nat.log 2 p
      ≤ w * s + 2 := hws_lb
    _ ≤ w * (8 * t * d) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left w hs_le) 2
    _ = 8 * t * (w * d) + 2 := by ring
    _ ≤ 8 * t * (r + 2) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left (8 * t) hwd) 2

/-- **Flagship Non-Systematic Succinct Barrier (`gm07_nonsystematic_succinct_barrier`):**
Bundles the deterministic and Monte Carlo randomized non-systematic cell-probe lower bounds
for `PolyEval(n, p)` (arbitrary cell width `w`) and general high-distance error-correcting codes. -/
theorem gm07_nonsystematic_succinct_barrier :
    -- (1) Deterministic non-systematic `PolyEval(n, p)` lower bound for arbitrary cell width `w`.
    (∀ (n p s w r t : Nat) [Fact p.Prime], 4 * n ≤ p → 1 ≤ t → 8 * t ≤ s →
      SuccinctDS (Fin n → ZMod p) (ZMod p) (ZMod p) s (Fin (2 ^ w)) t (polyEvalTarget n p) →
      HasRedundancyBits (Fin n → ZMod p) s (Fin (2 ^ w)) r →
      n * Nat.log 2 p ≤ (r + 1) * (4 * t)) ∧
    -- (2) Monte Carlo randomized (`ε ≤ 1/16`) non-systematic `PolyEval(n, p)` lower bound.
    (∀ (n p s w r t K : Nat) [Fact p.Prime], 4 * n ≤ p → 1 ≤ t → 8 * t ≤ s →
      ∀ rds : RandCellProbeDS (Fin n → ZMod p) (ZMod p) (ZMod p) s (Fin (2 ^ w)) t K,
      rds.HasErrorLe (polyEvalTarget n p) 1 16 →
      HasRedundancyBits (Fin n → ZMod p) s (Fin (2 ^ w)) r →
      w * (s / (4 * t)) ≤ r + 2 ∧ n * Nat.log 2 p ≤ 8 * t * (r + 2) + 2) ∧
    -- (3) Zero-redundancy bijection principle for separating targets.
    (∀ (D Q A W : Type) [Fintype D] [Fintype W] (s t : Nat) (target : D → Q → A)
      (ds : SuccinctDS D Q A s W t target),
      IsSeparating target → Fintype.card W ^ s = Fintype.card D →
      Function.Bijective ds.encode) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n p s w r t _ hp ht hst ds hred
    exact gm07_nonsystematic_polyEval_tradeoff hp ht hst ds hred
  · intro n p s w r t K _ hp ht hst rds herr hred
    exact gm07_randomized_polyEval_tradeoff hp ht hst rds herr hred
  · intro D Q A W _ _ s t target ds hsep hzero
    exact ds.zero_redundancy_bijective hsep hzero

/-- **Explicit Systematic vs. Non-Systematic Separation
(`gm07_systematic_vs_nonsystematic_separation`):**
Demonstrates the fundamental structural contrast established in Gál & Miltersen (2007):
1. For `PrefixSum` over `ZMod m` (`m ≥ 2`) and binary `PrefixParity`, **non-systematic**
   storage achieves **zero redundancy (`r = 0`) and `t = 1` cell probe** (by storing the
   prefix sums directly), whereas **every systematic `t = 1`** structure requires **`r = Ω(n)`**
   bits (`n ≤ 24 * (r + 1)` for `PrefixParity` with `n ≥ 8`, and `n * Nat.log 2 m ≤ 24 * (r + 1)`
   for `PrefixSum`).
2. In stark contrast, for `PolyEval(n, p)` (`p ≥ 4 n` prime), **both** systematic and
   non-systematic adaptive cell-probe structures obey `n * Nat.log 2 p ≤ (r + 1) * (4 * t)`. -/
theorem gm07_systematic_vs_nonsystematic_separation :
    -- (a) Non-systematic `PrefixParity`: `r = 0` bits of redundancy and `t = 1` bit probe!
    (∀ n : Nat,
      HasRedundancyBits (Fin n → Bool) n Bool 0 ∧
      Nonempty (SuccinctDS (Fin n → Bool) (Fin n) (ZMod 2) n Bool 1 (prefixParityTarget n))) ∧
    -- (b) Non-systematic `PrefixSum` over `ZMod m`: `r = 0` bits and `t = 1` cell probe!
    (∀ (n m : Nat) [NeZero m],
      HasRedundancyBits (Fin n → ZMod m) n (ZMod m) 0 ∧
      Nonempty (SuccinctDS (Fin n → ZMod m) (Fin n) (ZMod m) n (ZMod m) 1 (prefixSumTarget n m))) ∧
    -- (c) Systematic `t = 1` `PrefixParity` forces linear redundancy `n ≤ 24 * (r + 1)` (`n ≥ 8`).
    (∀ (n r : Nat), 8 ≤ n →
      SystematicDS n Bool (Fin n) (ZMod 2) (Fin (2 ^ r)) 1 (prefixParityTarget n) →
      n ≤ 24 * (r + 1)) ∧
    -- (d) Systematic `t = 1` `PrefixSum` over `ZMod m` forces `n * Nat.log 2 m ≤ 24 * (r + 1)`.
    (∀ (n m r : Nat), 2 ≤ m → 8 ≤ n →
      SystematicDS n (ZMod m) (Fin n) (ZMod m) (Fin (2 ^ r)) 1 (prefixSumTarget n m) →
      n * Nat.log 2 m ≤ 24 * (r + 1)) ∧
    -- (e) `PolyEval(n, p)` resists BOTH systematic AND non-systematic succinct structures!
    (∀ (n p r t : Nat) [Fact p.Prime], 4 * n ≤ p → 1 ≤ t → 8 * t ≤ n →
      (SystematicDS n (ZMod p) (ZMod p) (ZMod p) (Fin (2 ^ r)) t (polyEvalTarget n p) →
        n * Nat.log 2 p ≤ (r + 1) * (4 * t)) ∧
      (∀ (s w : Nat), 8 * t ≤ s →
        SuccinctDS (Fin n → ZMod p) (ZMod p) (ZMod p) s (Fin (2 ^ w)) t (polyEvalTarget n p) →
        HasRedundancyBits (Fin n → ZMod p) s (Fin (2 ^ w)) r →
        n * Nat.log 2 p ≤ (r + 1) * (4 * t))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨prefixParity_nonsystematic_has_zero_redundancy n,
      ⟨prefixParity_nonsystematic_zero_redundancy n⟩⟩
  · intro n m _
    exact ⟨prefixSum_nonsystematic_has_zero_redundancy n m,
      ⟨prefixSum_nonsystematic_zero_redundancy n m⟩⟩
  · intro n r hn ds
    have h := (gm07_systematic_prefixParity_tradeoff (t := 1) (by omega) ds).2.2 (by omega)
    simpa using h
  · intro n m r hm hn ds
    have h := (gm07_systematic_prefixSum_tradeoff hm (t := 1) (by omega) ds).2.2 (by omega)
    simpa using h
  · intro n p r t _ hp ht hnt
    exact ⟨fun ds => gm07_systematic_polyEval_tradeoff hp ht hnt ds,
      fun s w hst ds hred => gm07_nonsystematic_polyEval_tradeoff hp ht hst ds hred⟩

end PNP.GM07SuccinctRedundancyLBTheorem
