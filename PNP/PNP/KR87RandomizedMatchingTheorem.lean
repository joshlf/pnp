/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KR87PrimeFalsePositiveCore
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic.Positivity

/-!
# Karp–Rabin (1987) Randomized Pattern-Matching Flagship Theorems

Formalization of the three flagship theorems for Richard M. Karp and Michael O. Rabin,
*"Efficient randomized pattern-matching algorithms"*, *IBM Journal of Research and Development*
31(2):249–260 (1987), `doi:10.1147/rd.312.0249`:

1. **Flagship Theorem 1 (`kr87_monte_carlo_matching_theorem`):**
   Streaming `O(n)`-step, `O(log M)`-bit-space Monte Carlo pattern matcher with zero false
   negatives, exact false-positive probability bounded by
   `((n - m + 1) * (m * Nat.clog 2 B)) / π(M)`, explicit Chebyshev-substituted rational bound
   without unevaluated `π(M)`, and a polynomial prime ceiling `M = O((k · n · m · log B)²)`
   achieving error `≤ 1 / k` (`O(log(k · n · m · log B))` bits of state).
2. **Flagship Theorem 2 (`kr87_las_vegas_expected_time_theorem`):**
   Exact 100%-correct Las Vegas matcher whose expected total work over uniform `p ∈ primesUpTo M`
   decomposes into `(n - m + 1) + m * #occ` plus expected spurious verification work, bounded by
   `2 * (n - m + 1) + m * #occ` (`O(n + m)` for at-most-one occurrence) with a polynomial prime
   ceiling `M = O((m² · log B)²)` requiring only `O(log(m · log B))` bits.
3. **Flagship Theorem 3 (`kr87_sharpness_and_kernel_witnesses`):**
   Sharpness lower bounds justifying randomization:
   - Pigeonhole collision for ANY deterministic `p`-valued hash on length `Nat.log B p + 1`.
   - Explicit adversarial family `(P, T)` forcing ALL `n - m + 1` windows to collide with zero
     true occurrences, yielding exact `(m + 1) * (n - m + 1)` (`Ω(n · m)`) Las Vegas work for ANY
     fixed modulus `p ≥ 1`.
   - Pure kernel-checked `rfl`/`decide` witnesses for `rollingNext`, Monte Carlo vs. Las Vegas
     collision rejection, and the `SL₂(ℤ/pℤ)` homomorphism `fpMat`.
-/

namespace PNP.KR87RandomizedMatchingTheorem

open PNP.KR87RollingFingerprintCore
open PNP.KR87PrimeFalsePositiveCore
open scoped BigOperators

/-! ## Section 1: Polynomial Prime Threshold Helper & Monte Carlo Theorem -/

/-- Uniform false-positive probability over `p ∈ primesUpTo M`: the fraction of primes up to `M`
causing at least one spurious fingerprint match along text `T`. -/
def falsePositiveProb (B : ℕ) (P T : List (Fin B)) (M : ℕ) : ℚ :=
  ((badPrimes B P T M).card : ℚ) / (primeCounting M : ℚ)

/-- Elementary polynomial prime ceiling `polyPrimeBound C := 16 * (C + 1) ^ 2` guaranteeing
`C * (Nat.log 2 M + 1) ≤ M / 2` with bit-length `O(log C)`. -/
def polyPrimeBound (C : ℕ) : ℕ :=
  16 * (C + 1) ^ 2

private theorem sixteen_mul_le_sixteen_pow (n : ℕ) (hn : 1 ≤ n) : 16 * n ≤ 16 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hk : 1 ≤ k' + 1 := by omega
      have h1 := ih hk
      have hpow : 16 ≤ 16 ^ (k' + 1) := by
        calc
          16 = 16 ^ 1 := by decide
          _ ≤ 16 ^ (k' + 1) := Nat.pow_le_pow_right (by decide : 0 < 16) hk
      calc
        16 * (k' + 1 + 1) = 16 * (k' + 1) + 16 := by ring
        _ ≤ 16 ^ (k' + 1) + 16 ^ (k' + 1) := Nat.add_le_add h1 hpow
        _ ≤ 16 * 16 ^ (k' + 1) := by omega
        _ = 16 ^ (k' + 1 + 1) := by ring

/-- For every `C : ℕ`, `M := polyPrimeBound C` satisfies `2 ≤ M` and
`C * (Nat.log 2 M + 1) ≤ M / 2`. -/
theorem polyPrimeBound_spec (C : ℕ) :
    2 ≤ polyPrimeBound C ∧
      C * (Nat.log 2 (polyPrimeBound C) + 1) ≤ polyPrimeBound C / 2 := by
  unfold polyPrimeBound
  refine ⟨by have : 1 ≤ (C + 1) ^ 2 := Nat.one_le_pow 2 (C + 1) (by omega); omega, ?_⟩
  set n := C + 1
  have hn : 1 ≤ n := by omega
  have h16 : 16 * n ≤ 16 ^ n := sixteen_mul_le_sixteen_pow n hn
  have hlt : 16 * n ^ 2 < 2 ^ (8 * n) := by
    have hsq : (16 * n) ^ 2 ≤ (16 ^ n) ^ 2 := Nat.pow_le_pow_left h16 2
    have hpow2 : (16 ^ n) ^ 2 = 2 ^ (8 * n) := by
      calc
        (16 ^ n) ^ 2 = (2 ^ 4) ^ (2 * n) := by
          rw [← pow_mul, mul_comm n 2]; norm_num
        _ = 2 ^ (4 * (2 * n)) := by rw [← pow_mul]
        _ = 2 ^ (8 * n) := by congr 1; ring
    have hstrict : 16 * n ^ 2 < (16 * n) ^ 2 := by nlinarith
    omega
  have hlog : Nat.log 2 (16 * n ^ 2) < 8 * n :=
    Nat.log_lt_of_lt_pow (by positivity) hlt
  have hlog1 : Nat.log 2 (16 * n ^ 2) + 1 ≤ 8 * n := hlog
  have hdiv : 16 * n ^ 2 / 2 = 8 * n ^ 2 := by omega
  rw [hdiv]
  calc
    C * (Nat.log 2 (16 * n ^ 2) + 1) ≤ C * (8 * n) := Nat.mul_le_mul_left C hlog1
    _ ≤ n * (8 * n) := Nat.mul_le_mul_right _ (by omega)
    _ = 8 * n ^ 2 := by ring

/-- Every streaming fingerprint for `p ∈ primesUpTo M` fits strictly within `Nat.log 2 M + 1`
bits (`fingerprint B p w < 2 ^ (Nat.log 2 M + 1)`). -/
theorem fingerprint_lt_two_pow_log {B p M : ℕ} (hp : p ∈ primesUpTo M) (w : List (Fin B)) :
    fingerprint B p w < 2 ^ (Nat.log 2 M + 1) := by
  have hp_lt : fingerprint B p w < p := fingerprint_lt (pos_of_mem_primesUpTo hp) w
  have hp_le : p ≤ M := (mem_primesUpTo.mp hp).1
  have hM_lt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  omega

/-- **Flagship Theorem 1 (`kr87_monte_carlo_matching_theorem`):**
Monte Carlo Karp–Rabin streaming pattern matching over radix `B` and uniform random prime
`p ∈ primesUpTo M` (`M ≥ 2`) simultaneously achieves:
1. Zero false negatives (`occursAt P T i → i ∈ krScanMonteCarlo B p P T`).
2. `O(log M)`-bit fingerprint state (`fingerprint B p w < 2 ^ (Nat.log 2 M + 1)`).
3. Exact prime-counting false-positive probability bound
   `falsePositiveProb B P T M ≤ ((n - m + 1) * (m * Nat.clog 2 B)) / π(M)`.
4. Explicit Chebyshev-substituted rational error bound without unevaluated `π(M)`. -/
theorem kr87_monte_carlo_matching_theorem {B M : ℕ} (hM : 2 ≤ M)
    {P T : List (Fin B)} (hm : 0 < P.length) :
    (∀ p ∈ primesUpTo M, ∀ i, occursAt P T i → i ∈ krScanMonteCarlo B p P T) ∧
    (∀ p ∈ primesUpTo M, ∀ w : List (Fin B),
      fingerprint B p w < 2 ^ (Nat.log 2 M + 1)) ∧
    falsePositiveProb B P T M ≤
      (((T.length - P.length + 1) * (P.length * Nat.clog 2 B) : ℕ) : ℚ) /
        (primeCounting M : ℚ) ∧
    falsePositiveProb B P T M ≤
      (((T.length - P.length + 1) * (P.length * Nat.clog 2 B) * (Nat.log 2 M + 1) : ℕ) : ℚ) /
        ((M / 2 : ℕ) : ℚ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp i hocc
    exact krScanMonteCarlo_complete (pos_of_mem_primesUpTo hp) hm hocc
  · intro p hp w
    exact fingerprint_lt_two_pow_log hp w
  · unfold falsePositiveProb
    have hpi_pos : (0 : ℚ) < (primeCounting M : ℚ) := by
      exact_mod_cast primeCounting_pos hM
    exact div_le_div_of_nonneg_right (by exact_mod_cast badPrimes_card_le B P T M)
      (le_of_lt hpi_pos)
  · exact badPrimes_ratio_le_chebyshev B P T hM

/-- **Explicit `1 / k` Error Guarantee with Polynomial Prime Ceiling (`kr87_monte_carlo_error_le`):**
For any target reciprocal error bound `1 / k` (`k ≥ 1`), setting
`M := polyPrimeBound (k * (T.length - P.length + 1) * (P.length * Nat.clog 2 B))` yields
`falsePositiveProb B P T M ≤ 1 / k` with bit-width `O(log(k · n · m · log B))`. -/
theorem kr87_monte_carlo_error_le {B k : ℕ} (hk : 1 ≤ k) (P T : List (Fin B)) :
    let C := k * ((T.length - P.length + 1) * (P.length * Nat.clog 2 B))
    let M := polyPrimeBound C
    2 ≤ M ∧ falsePositiveProb B P T M ≤ (1 : ℚ) / (k : ℚ) := by
  dsimp only
  set W := (T.length - P.length + 1) * (P.length * Nat.clog 2 B)
  set C := k * W
  set M := polyPrimeBound C
  have ⟨hM2, hC⟩ := polyPrimeBound_spec C
  refine ⟨hM2, ?_⟩
  have hcheb := badPrimes_ratio_le_chebyshev B P T hM2
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hhalf_pos : (0 : ℚ) < ((M / 2 : ℕ) : ℚ) := by
    have : 0 < M / 2 := by omega
    exact_mod_cast this
  refine le_trans hcheb ?_
  rw [div_le_div_iff₀ hhalf_pos hk_pos]
  have hnat : W * (Nat.log 2 M + 1) * k ≤ 1 * (M / 2) := by
    have hmul : W * (Nat.log 2 M + 1) * k = C * (Nat.log 2 M + 1) := by ring
    rw [hmul, one_mul]
    exact hC
  exact_mod_cast hnat

/-! ## Section 2: Las Vegas Expected-Time Theorem -/

/-- The finite set of true occurrence offsets of `P` in `T`. -/
def trueOccurrences {B : ℕ} (P T : List (Fin B)) : Finset ℕ :=
  (Finset.range (T.length - P.length + 1)).filter (fun i => occursAt P T i)

/-- Exact Las Vegas work count (rolling-hash steps plus exact verification comparisons):
`T.length - P.length + 1` sliding-window hash steps plus `P.length` character comparisons for
each window reported by `krScanMonteCarlo B p P T`. -/
def krLasVegasCost (B p : ℕ) (P T : List (Fin B)) : ℕ :=
  (T.length - P.length + 1) + P.length * (krScanMonteCarlo B p P T).length

/-- Uniform expected Las Vegas work over `p ∈ primesUpTo M`. -/
def expectedLasVegasCost (B : ℕ) (P T : List (Fin B)) (M : ℕ) : ℚ :=
  (∑ p ∈ primesUpTo M, (krLasVegasCost B p P T : ℚ)) / (primeCounting M : ℚ)

/-- Exact partition of `krScanMonteCarlo` hits into true occurrences and false-positive windows. -/
theorem krScanMonteCarlo_length_eq_true_add_false {B p : ℕ} (hp : 0 < p)
    {P T : List (Fin B)} (hm : 0 < P.length) :
    (krScanMonteCarlo B p P T).length =
      (trueOccurrences P T).card + (falsePositiveWindows B P T p).card := by
  have hnod := krScanMonteCarlo_nodup B p P T
  have htoFinset : (krScanMonteCarlo B p P T).toFinset.card = (krScanMonteCarlo B p P T).length :=
    List.toFinset_card_of_nodup hnod
  rw [← htoFinset]
  have hdisj : Disjoint (trueOccurrences P T) (falsePositiveWindows B P T p) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [trueOccurrences, Finset.mem_filter] at hi1
    rw [falsePositiveWindows, Finset.mem_filter] at hi2
    exact hi2.2.2.1 hi1.2.2
  have hunion :
      (krScanMonteCarlo B p P T).toFinset =
        trueOccurrences P T ∪ falsePositiveWindows B P T p := by
    ext i
    rw [List.mem_toFinset, mem_krScanMonteCarlo_iff hp hm, Finset.mem_union,
      trueOccurrences, falsePositiveWindows, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_range, occursAt]
    constructor
    · rintro ⟨hle, hfp⟩
      by_cases hw : window T i P.length = P
      · exact Or.inl ⟨by omega, hle, hw⟩
      · exact Or.inr ⟨by omega, hle, hw, hfp⟩
    · rintro (⟨_, hle, hw⟩ | ⟨_, hle, _, hfp⟩)
      · exact ⟨hle, fingerprint_eq_of_eq hw⟩
      · exact ⟨hle, hfp⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- **Exact Las Vegas Expected-Cost Bound (`expectedLasVegasCost_le`):**
For every `M ≥ 2` and nonempty pattern `P`, the uniform expected Las Vegas work is bounded by
`(n - m + 1) + m * #occ + (m * (n - m + 1) * (m * Nat.clog 2 B)) / π(M)`. -/
theorem expectedLasVegasCost_le {B M : ℕ} (hM : 2 ≤ M)
    {P T : List (Fin B)} (hm : 0 < P.length) :
    expectedLasVegasCost B P T M ≤
      ((T.length - P.length + 1 + P.length * (trueOccurrences P T).card : ℕ) : ℚ) +
        ((P.length * ((T.length - P.length + 1) * (P.length * Nat.clog 2 B)) : ℕ) : ℚ) /
          (primeCounting M : ℚ) := by
  unfold expectedLasVegasCost
  set base := T.length - P.length + 1 + P.length * (trueOccurrences P T).card
  have hpi_pos : (0 : ℚ) < (primeCounting M : ℚ) := by
    exact_mod_cast primeCounting_pos hM
  have hpi_ne : (primeCounting M : ℚ) ≠ 0 := ne_of_gt hpi_pos
  have hsum_nat :
      ∑ p ∈ primesUpTo M, krLasVegasCost B p P T =
        primeCounting M * base +
          P.length * ∑ p ∈ primesUpTo M, (falsePositiveWindows B P T p).card := by
    have hterm : ∀ p ∈ primesUpTo M,
        krLasVegasCost B p P T = base + P.length * (falsePositiveWindows B P T p).card := by
      intro p hp
      unfold krLasVegasCost
      rw [krScanMonteCarlo_length_eq_true_add_false (pos_of_mem_primesUpTo hp) hm]
      simp only [base]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      ← Finset.mul_sum]
    rfl
  have hfp_sum : ∑ p ∈ primesUpTo M, (falsePositiveWindows B P T p).card ≤
      (T.length - P.length + 1) * (P.length * Nat.clog 2 B) :=
    sum_falsePositiveWindows_le B P T M
  have hsum_q :
      (∑ p ∈ primesUpTo M, (krLasVegasCost B p P T : ℚ)) =
        (primeCounting M : ℚ) * (base : ℚ) +
          (P.length : ℚ) * (∑ p ∈ primesUpTo M, ((falsePositiveWindows B P T p).card : ℚ)) := by
    have := congrArg (Nat.cast (R := ℚ)) hsum_nat
    simpa [Nat.cast_sum] using this
  rw [hsum_q, add_div, mul_div_cancel_left₀ _ hpi_ne]
  have hfp_q :
      (P.length : ℚ) * (∑ p ∈ primesUpTo M, ((falsePositiveWindows B P T p).card : ℚ)) ≤
        ((P.length * ((T.length - P.length + 1) * (P.length * Nat.clog 2 B)) : ℕ) : ℚ) := by
    have hnat : P.length * ∑ p ∈ primesUpTo M, (falsePositiveWindows B P T p).card ≤
        P.length * ((T.length - P.length + 1) * (P.length * Nat.clog 2 B)) :=
      Nat.mul_le_mul_left P.length hfp_sum
    have := Nat.cast_le (α := ℚ).mpr hnat
    simpa [Nat.cast_sum] using this
  gcongr

/-- **Flagship Theorem 2 (`kr87_las_vegas_expected_time_theorem`):**
Las Vegas Karp–Rabin with polynomial prime ceiling
`M := polyPrimeBound (P.length * (P.length * Nat.clog 2 B))` achieves:
1. Exact 100% soundness and completeness (`i ∈ krScanLasVegas B p P T ↔ occursAt P T i`) for
   every `p ∈ primesUpTo M`.
2. Output-sensitive linear expected work
   `expectedLasVegasCost B P T M ≤ 2 * (T.length - P.length + 1) + P.length * #occ`.
3. Pure `O(n + m)` expected work (`≤ 2 * (T.length - P.length + 1) + P.length`) whenever
   `(trueOccurrences P T).card ≤ 1`. -/
theorem kr87_las_vegas_expected_time_theorem {B : ℕ} {P T : List (Fin B)} (hm : 0 < P.length) :
    let M := polyPrimeBound (P.length * (P.length * Nat.clog 2 B))
    2 ≤ M ∧
    (∀ p ∈ primesUpTo M, ∀ i, i ∈ krScanLasVegas B p P T ↔ occursAt P T i) ∧
    expectedLasVegasCost B P T M ≤
      ((2 * (T.length - P.length + 1) + P.length * (trueOccurrences P T).card : ℕ) : ℚ) ∧
    ((trueOccurrences P T).card ≤ 1 →
      expectedLasVegasCost B P T M ≤
        ((2 * (T.length - P.length + 1) + P.length : ℕ) : ℚ)) := by
  dsimp only
  set C := P.length * (P.length * Nat.clog 2 B)
  set M := polyPrimeBound C
  have ⟨hM2, hC⟩ := polyPrimeBound_spec C
  have hpi_ge : C ≤ primeCounting M := by
    have hcheb := chebyshev_primeCounting_lower hM2
    have hlog_pos : 0 < Nat.log 2 M + 1 := Nat.succ_pos _
    have hmul : C * (Nat.log 2 M + 1) ≤ primeCounting M * (Nat.log 2 M + 1) :=
      le_trans hC hcheb
    exact Nat.le_of_mul_le_mul_right hmul hlog_pos
  have hlin : expectedLasVegasCost B P T M ≤
      ((2 * (T.length - P.length + 1) + P.length * (trueOccurrences P T).card : ℕ) : ℚ) := by
    have hexp := expectedLasVegasCost_le (B := B) hM2 (P := P) (T := T) hm
    have hpi_pos : (0 : ℚ) < (primeCounting M : ℚ) := by
      exact_mod_cast primeCounting_pos hM2
    have hspurious :
        ((P.length * ((T.length - P.length + 1) * (P.length * Nat.clog 2 B)) : ℕ) : ℚ) /
            (primeCounting M : ℚ) ≤ ((T.length - P.length + 1 : ℕ) : ℚ) := by
      rw [div_le_iff₀ hpi_pos]
      have hnat : P.length * ((T.length - P.length + 1) * (P.length * Nat.clog 2 B)) ≤
          (T.length - P.length + 1) * primeCounting M := by
        calc
          P.length * ((T.length - P.length + 1) * (P.length * Nat.clog 2 B))
              = (T.length - P.length + 1) * C := by ring
          _ ≤ (T.length - P.length + 1) * primeCounting M :=
                Nat.mul_le_mul_left _ hpi_ge
      exact_mod_cast hnat
    have hsum :
        ((T.length - P.length + 1 + P.length * (trueOccurrences P T).card : ℕ) : ℚ) +
            ((T.length - P.length + 1 : ℕ) : ℚ) =
          ((2 * (T.length - P.length + 1) + P.length * (trueOccurrences P T).card : ℕ) : ℚ) := by
      push_cast; ring
    linarith
  refine ⟨hM2, ?_, hlin, ?_⟩
  · intro p hp i
    exact krScanLasVegas_iff_occurs (pos_of_mem_primesUpTo hp) hm i
  · intro hocc
    have hle : 2 * (T.length - P.length + 1) + P.length * (trueOccurrences P T).card ≤
        2 * (T.length - P.length + 1) + P.length := by
      have : P.length * (trueOccurrences P T).card ≤ P.length * 1 :=
        Nat.mul_le_mul_left P.length hocc
      omega
    exact le_trans hlin (by exact_mod_cast hle)

/-! ## Section 3: Sharpness — Deterministic Collision Lower Bounds & Kernel Witnesses -/

/-- Constructive fixed-length big-endian radix-`B` encoder `encodeNat B hB len v : List (Fin B)`. -/
def encodeNat (B : ℕ) (hB : 0 < B) : ℕ → ℕ → List (Fin B)
  | 0, _ => []
  | len + 1, v => encodeNat B hB len (v / B) ++ [⟨v % B, Nat.mod_lt v hB⟩]

/-- `encodeNat B hB len v` always has exact length `len`. -/
theorem encodeNat_length (B : ℕ) (hB : 0 < B) (len v : ℕ) :
    (encodeNat B hB len v).length = len := by
  induction len generalizing v with
  | zero => rfl
  | succ k ih =>
    simp [encodeNat, ih]

/-- Whenever `v < B ^ len`, `wordVal B (encodeNat B hB len v) = v`. -/
theorem wordVal_encodeNat (B : ℕ) (hB : 0 < B) (len v : ℕ) (hv : v < B ^ len) :
    wordVal B (encodeNat B hB len v) = v := by
  induction len generalizing v with
  | zero =>
    simp only [pow_zero] at hv
    simp [encodeNat]
    omega
  | succ k ih =>
    simp only [encodeNat, wordVal_append_singleton]
    have hdiv_lt : v / B < B ^ k := by
      rw [Nat.div_lt_iff_lt_mul hB]
      simpa [pow_succ] using hv
    rw [ih (v / B) hdiv_lt]
    exact Nat.div_add_mod v B

/-- **Generic Pigeonhole Collision (`deterministic_hash_pigeonhole_collision`):**
For ANY fixed modulus `p : ℕ`, radix `B ≥ 2`, length `L := Nat.log B p + 1`, and ANY deterministic
`p`-valued hash function `h : (Fin L → Fin B) → Fin p`, there exist two distinct strings `x ≠ y`
of length `L` with `h x = h y`. -/
theorem deterministic_hash_pigeonhole_collision {B p : ℕ} (hB : 2 ≤ B)
    (h : (Fin (Nat.log B p + 1) → Fin B) → Fin p) :
    ∃ x y : Fin (Nat.log B p + 1) → Fin B, x ≠ y ∧ h x = h y := by
  have hcard_lt : Fintype.card (Fin p) < Fintype.card (Fin (Nat.log B p + 1) → Fin B) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.lt_pow_succ_log_self (by omega : 1 < B) p
  exact Fintype.exists_ne_map_eq_of_card_lt h hcard_lt

/-- **Adversarial Deterministic-Prime `Ω(n · m)` Lower Bound (`deterministic_prime_omega_nm_lb`):**
For ANY fixed modulus `p ≥ 1`, radix `B ≥ 2`, pattern length `m ≥ Nat.log B p + 1`, and text length
`n ≥ m`, there exist explicit strings `P` (length `m`) and `T` (length `n`) such that:
1. `P` has ZERO true occurrences in `T` (`(trueOccurrences P T).card = 0`).
2. `krScanMonteCarlo B p P T` reports ALL `n - m + 1` sliding windows as spurious collisions.
3. Deterministic single-prime Las Vegas Karp–Rabin incurs exact `(m + 1) * (n - m + 1)` (`Ω(nm)`)
   total steps/comparisons. -/
theorem deterministic_prime_omega_nm_lb {B p m n : ℕ} (hB : 2 ≤ B) (hp : 1 ≤ p)
    (hm : Nat.log B p + 1 ≤ m) (hnm : m ≤ n) :
    ∃ P T : List (Fin B),
      P.length = m ∧
      T.length = n ∧
      (trueOccurrences P T).card = 0 ∧
      (krScanMonteCarlo B p P T).length = n - m + 1 ∧
      krLasVegasCost B p P T = (m + 1) * (n - m + 1) := by
  have hBpos : 0 < B := by omega
  let P : List (Fin B) := encodeNat B hBpos m p
  let T : List (Fin B) := List.replicate n ⟨0, hBpos⟩
  have hPlen : P.length = m := encodeNat_length B hBpos m p
  have hTlen : T.length = n := List.length_replicate
  have hp_lt : p < B ^ m := by
    calc
      p < B ^ (Nat.log B p + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < B) p
      _ ≤ B ^ m := Nat.pow_le_pow_right hBpos hm
  have hPval : wordVal B P = p := wordVal_encodeNat B hBpos m p hp_lt
  have hPfp : fingerprint B p P = 0 := by
    unfold fingerprint
    rw [hPval, Nat.mod_self]
  have hzero_val : ∀ k : ℕ, wordVal B (List.replicate k ⟨0, hBpos⟩) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k' ih =>
      rw [List.replicate_succ, wordVal_cons, ih]
      simp
  have hwin_eq : ∀ i, i + m ≤ n → window T i m = List.replicate m ⟨0, hBpos⟩ := by
    intro i hi
    apply List.ext_getElem
    · rw [window_length (by omega), List.length_replicate]
    · intro j hj1 _
      rw [window_getElem hj1]
      simp [T]
  have hno_occ : trueOccurrences P T = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [trueOccurrences, Finset.mem_filter] at hi
    have hle : i + m ≤ n := by
      have h' : i + P.length ≤ T.length := hi.2.1
      rw [hPlen, hTlen] at h'
      exact h'
    have hw : window T i P.length = List.replicate m ⟨0, hBpos⟩ := by
      rw [hPlen]; exact hwin_eq i hle
    have hEq : P = List.replicate m ⟨0, hBpos⟩ := hw ▸ hi.2.2.symm
    have hval0 : wordVal B P = 0 := by rw [hEq]; exact hzero_val m
    omega
  have hall_fp : falsePositiveWindows B P T p = Finset.range (n - m + 1) := by
    ext i
    simp only [falsePositiveWindows, Finset.mem_filter, Finset.mem_range, hPlen, hTlen,
      and_iff_left_iff_imp]
    intro hi
    have hle : i + m ≤ n := by omega
    have hw : window T i m = List.replicate m ⟨0, hBpos⟩ := hwin_eq i hle
    refine ⟨hle, ?_, ?_⟩
    · intro hEq
      have hval0 : wordVal B P = 0 := by rw [← hEq, hw]; exact hzero_val m
      omega
    · unfold fingerprint
      rw [hw, hzero_val m, Nat.zero_mod, hPval, Nat.mod_self]
  have hmc_len : (krScanMonteCarlo B p P T).length = n - m + 1 := by
    rw [krScanMonteCarlo_length_eq_true_add_false hp (by omega : 0 < P.length),
      hno_occ, Finset.card_empty, Nat.zero_add, hall_fp, Finset.card_range]
  have hcost : krLasVegasCost B p P T = (m + 1) * (n - m + 1) := by
    unfold krLasVegasCost
    rw [hPlen, hTlen, hmc_len]
    ring
  exact ⟨P, T, hPlen, hTlen, by rw [hno_occ, Finset.card_empty], hmc_len, hcost⟩

/-! ### Kernel-Checked Concrete Witnesses (`rfl` / `decide`) -/

/-- Concrete binary digits `0, 1 : Fin 2` for kernel-checked witnesses. -/
def bit0 : Fin 2 := ⟨0, by decide⟩

/-- Concrete binary digit `1 : Fin 2` for kernel-checked witnesses. -/
def bit1 : Fin 2 := ⟨1, by decide⟩

/-- Kernel-verified rolling-hash transition witness: over `B = 2`, `p = 13`, sliding window
`[1, 0, 1, 1]` (`11`) to `[0, 1, 1, 0]` (`6`) via `rollingNext` matches `fingerprint` by `rfl`. -/
theorem witness_rollingNext_bin_mod13 :
    rollingNext 2 13 (fingerprint 2 13 [bit1, bit0, bit1, bit1]) bit1 bit0 (2 ^ 3 % 13) =
      fingerprint 2 13 [bit0, bit1, bit1, bit0] :=
  rfl

/-- Kernel-verified Monte Carlo vs. Las Vegas separation witness: with `B = 2`, `p = 5`, pattern
`P = [1, 0, 1]` (`5 ≡ 0 mod 5`) in text `T = [0, 0, 0, 1, 0, 1]` produces a spurious Monte Carlo
hit at offset `0` (`[0, 0, 0]`) which `krScanLasVegas` rejects, while `p = 7` produces zero false
positives even in Monte Carlo mode. -/
theorem witness_mc_collision_vs_las_vegas :
    krScanMonteCarlo 2 5 [bit1, bit0, bit1] [bit0, bit0, bit0, bit1, bit0, bit1] = [0, 3] ∧
    krScanLasVegas 2 5 [bit1, bit0, bit1] [bit0, bit0, bit0, bit1, bit0, bit1] = [3] ∧
    krScanMonteCarlo 2 7 [bit1, bit0, bit1] [bit0, bit0, bit0, bit1, bit0, bit1] = [3] := by
  decide

/-- Kernel-verified `SL₂(ℤ/7ℤ)` matrix-homomorphism and unimodularity witness on binary words
`u = [true, false, true]` and `v = [false, true]`. -/
theorem witness_sl2_homomorphism_mod7 :
    fpMat 7 ([true, false, true] ++ [false, true]) =
      fpMat 7 [true, false, true] * fpMat 7 [false, true] ∧
    (fpMat 7 [true, false, true, false, true]).det = 1 := by
  decide

/-- **Flagship Theorem 3 (`kr87_sharpness_and_kernel_witnesses`):**
Bundles the generic pigeonhole deterministic-hash collision bound, the explicit `Ω(n · m)`
deterministic-prime Las Vegas worst-case lower bound, and the kernel-verified rolling-hash,
Monte Carlo vs. Las Vegas, and `SL₂(ℤ/7ℤ)` homomorphism witnesses. -/
theorem kr87_sharpness_and_kernel_witnesses :
    (∀ {B p : ℕ}, 2 ≤ B → 1 ≤ p →
      ∀ h : (Fin (Nat.log B p + 1) → Fin B) → Fin p,
        ∃ x y : Fin (Nat.log B p + 1) → Fin B, x ≠ y ∧ h x = h y) ∧
    (∀ {B p m n : ℕ}, 2 ≤ B → 1 ≤ p → Nat.log B p + 1 ≤ m → m ≤ n →
      ∃ P T : List (Fin B),
        P.length = m ∧ T.length = n ∧ (trueOccurrences P T).card = 0 ∧
        (krScanMonteCarlo B p P T).length = n - m + 1 ∧
        krLasVegasCost B p P T = (m + 1) * (n - m + 1)) ∧
    (rollingNext 2 13 (fingerprint 2 13 [bit1, bit0, bit1, bit1]) bit1 bit0 (2 ^ 3 % 13) =
      fingerprint 2 13 [bit0, bit1, bit1, bit0]) ∧
    (krScanMonteCarlo 2 5 [bit1, bit0, bit1] [bit0, bit0, bit0, bit1, bit0, bit1] = [0, 3] ∧
      krScanLasVegas 2 5 [bit1, bit0, bit1] [bit0, bit0, bit0, bit1, bit0, bit1] = [3] ∧
      krScanMonteCarlo 2 7 [bit1, bit0, bit1] [bit0, bit0, bit0, bit1, bit0, bit1] = [3]) ∧
    (fpMat 7 ([true, false, true] ++ [false, true]) =
      fpMat 7 [true, false, true] * fpMat 7 [false, true] ∧
      (fpMat 7 [true, false, true, false, true]).det = 1) :=
  ⟨fun hB _ h => deterministic_hash_pigeonhole_collision hB h,
   fun hB hp hm hnm => deterministic_prime_omega_nm_lb hB hp hm hnm,
   witness_rollingNext_bin_mod13,
   witness_mc_collision_vs_las_vegas,
   witness_sl2_homomorphism_mod7⟩

end PNP.KR87RandomizedMatchingTheorem
