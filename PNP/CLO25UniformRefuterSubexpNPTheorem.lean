/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CLO25CoNondetCircuitRefuterCore

/-!
# Uniform Refuters, Subexponential `NP` Upper Bounds, and Unconditional `IS¹₂` Unprovability (CLO '25)

This module proves the core theorems of Chen, Li, and Oliveira, *On the Unprovability of Circuit
Size Bounds in Intuitionistic `S¹₂`*, *Logical Methods in Computer Science* **21**(3:26) (2025),
`doi:10.46298/lmcs-21(3:26)2025`, discharging the open specification
`uniform_refuters_imply_np_subexponential_time` (`facebookresearch/atlas-lean @ 31881823`,
`WantedExt/TheoryOfComputation/UniformRefutersWanted.lean#L112-L124`) and establishing
**unconditional** unprovability of subexponential `coNSIZE[2^{n^δ}]` and fixed-polynomial
`coNSIZE[n^k]` circuit lower bounds in intuitionistic bounded arithmetic `IS¹₂` with **zero**
cryptographic PRG/PRF hypotheses.

## Main Results

1. **Section 1 — Computable Integer Root, Subexponential `Real.rpow` Dominance & `0 < δ < 1`:**
   - `intRoot r n`: computable `⌊n^{1/r}⌋` with exact integer and real bounds.
   - `poly_le_two_pow_rpow`: for every `C, P : Nat` and `δ > 0`, `C * (m + 1)^P ≤ 2^(m^δ)`
     eventually.
   - `poly_of_subexp_le_exp_of_delta_lt_one` & `delta_gt_one_escapes_exp_budget`: formalizes
     the exact `0 < δ < 1` side-condition ensuring that polynomial-time refuters in `|D.encode|`
     run in `2^{O(n)}` time, together with its sharp failure for `δ > 1`.
2. **Section 2 — Concrete Finite Self-Defeat Threshold Witness (`n₀ = 256`, `δ = 1/2, ε = 1/4`):**
   - `self_defeat_threshold_256_exact`: `((2 : ℝ) ^ (256^(1/4))) ^ 4 = 2 ^ (256^(1/2))`
     (`16^4 = 65536 = 2^16`).
   - `self_defeat_threshold_256_ge` and `self_defeat_threshold_255_fails`: proves `n₀ = 256`
     is the exact sharp integer self-defeat threshold.
3. **Section 3 — CLO '25 Lemma 3.1 (`uniform_refuters_imply_np_subexponential_time`) & Lemma 6:**
   - Constructs the explicit three-phase deterministic subexponential algorithm
     (`CLO25SubexpDecider`) deciding any `L' ∈ SATCertificate.InNP` in operational time
     `≤ subexponentialTime ε n` from any `2^{O(n)}` deterministic multi-tape `CoCircuit` refuter
     for any `L ∈ SATCertificate.InNP` against `coNSIZE[2^{n^δ}]`.
   - Proves the polynomial-regime halving recursion invariance (`clo25_halving_recursion_invariant`,
     CLO '25 Lemma 6).
4. **Section 4 — CLO '25 Theorems 1.1 & 1.2 (Unconditional `IS¹₂` Self-Defeat Unprovability):**
   - `bmdtime_subexp_implies_inCoNSIZE`: any `BMDTIME (subexponentialTime ε)` decider (`0 < ε < δ`)
     yields `InCoNSIZEReal (fun n => 2^(n^δ)) L` and rules out all `CoCircuit` refuters.
   - `bmPolyTimeFn_nthBit_inP`: compiles bit `i` of any `BMPolyTimeFn` transducer into a single
     `SATCertificate.InP` `BinaryMachine.Program`.
   - `clo25_thm11_is12_unconditional_unprovability`: **unconditional** self-defeat showing
     `IsEmpty (IS12CoCircuitLBProof L δ n₀)` for EVERY `L ∈ SATCertificate.InNP`, EVERY `δ` with
     `0 < δ < 1`, and EVERY `n₀ : Nat` — with zero cryptographic assumptions.
   - `clo25_thm12_is12_poly_unconditional_unprovability`: **unconditional** polynomial-regime
     unprovability (`¬ ∀ k ≥ 1, Nonempty (IS12PolyCoCircuitLBProof L k n₀)`).

## Scope Notes

- All unprovability results are unconditional self-defeat arguments in intuitionistic `IS¹₂`
  (via Buss's `IS¹₂` feasible realizability `PNP.IS12PolyTimeWitnessing`); no claim is made about
  unrelativized `P` vs. `NP` or classical `PV₁`/`S¹₂` separation.
-/

set_option autoImplicit false

namespace PNP.CLO25UniformRefuterSubexpNPTheorem

open PNP.CLO25CoNondetCircuitRefuterCore
open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.SATCertificate
open PNP.IS12PolyTimeWitnessing
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.IntuitionisticS12Core
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
open PNP.WindowCollapseAndMetaComplexity

/-- Binary word type `List Bool` shared with `CLO25CoNondetCircuitRefuterCore`. -/
abbrev Word := List Bool

/-! ## Section 1: Computable Integer Root, Subexponential Dominance & `0 < δ < 1` -/

/-- Auxiliary downward scan returning the largest `k ≤ m` satisfying `k ^ r ≤ n`. -/
def intRootAux (r n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) ^ r ≤ n then k + 1 else intRootAux r n k

/-- Computable integer `r`-th root `⌊n^{1/r}⌋` (largest `m ≤ n` with `m ^ r ≤ n`). -/
def intRoot (r n : Nat) : Nat :=
  intRootAux r n n

private theorem intRootAux_pow_le (r n : Nat) (hr : 1 ≤ r) :
    ∀ k : Nat, (intRootAux r n k) ^ r ≤ n
  | 0 => by
      have hr0 : 0 < r := by omega
      simp only [intRootAux, Nat.zero_pow hr0]
      exact Nat.zero_le n
  | k + 1 => by
      simp only [intRootAux]
      split_ifs with h
      · exact h
      · exact intRootAux_pow_le r n hr k

private theorem intRootAux_ge_of_le (r n : Nat) :
    ∀ (k m : Nat), m ≤ k → m ^ r ≤ n → m ≤ intRootAux r n k
  | 0, m, hmk, _ => by simp [intRootAux]; omega
  | k + 1, m, hmk, hpow => by
      simp only [intRootAux]
      split_ifs with h
      · exact hmk
      · have hne : m ≠ k + 1 := fun heq => h (heq ▸ hpow)
        exact intRootAux_ge_of_le r n k m (by omega) hpow

/-- `(intRoot r n) ^ r ≤ n` whenever `r ≥ 1`. -/
theorem intRoot_pow_le {r : Nat} (hr : 1 ≤ r) (n : Nat) :
    (intRoot r n) ^ r ≤ n :=
  intRootAux_pow_le r n hr n

/-- If `m ^ r ≤ n` and `r ≥ 1`, then `m ≤ intRoot r n`. -/
theorem intRoot_ge_of_pow_le {r : Nat} (hr : 1 ≤ r) {m n : Nat} (h : m ^ r ≤ n) :
    m ≤ intRoot r n := by
  have hle : m ≤ n := Nat.le_trans (Nat.le_self_pow (by omega) m) h
  exact intRootAux_ge_of_le r n n m hle h

/-- Strict upper bound `n < (intRoot r n + 1) ^ r` whenever `r ≥ 1`. -/
theorem lt_succ_intRoot_pow {r : Nat} (hr : 1 ≤ r) (n : Nat) :
    n < (intRoot r n + 1) ^ r := by
  by_contra hle
  have hpow : (intRoot r n + 1) ^ r ≤ n := Nat.le_of_not_lt hle
  have hge := intRoot_ge_of_pow_le hr hpow
  omega

/-- Real upper bound `(intRoot r n : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ))` for `r ≥ 1`. -/
theorem intRoot_le_rpow {r : Nat} (hr : 1 ≤ r) (n : Nat) :
    (intRoot r n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
  have hpow_nat : (intRoot r n) ^ r ≤ n := intRoot_pow_le hr n
  have hpow_real : ((intRoot r n : ℝ) ^ r) ≤ (n : ℝ) := by exact_mod_cast hpow_nat
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hnonneg : (0 : ℝ) ≤ (intRoot r n : ℝ) := Nat.cast_nonneg _
  have h1 : ((intRoot r n : ℝ) ^ r) ^ ((1 : ℝ) / (r : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hnonneg r) hpow_real (by positivity)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hnonneg,
    mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one] at h1

/-- Elementary factorial lower bound: for any `x ≥ 0` and `k : Nat`,
`x ^ k / k ! ≤ Real.exp x`. -/
private theorem pow_div_fact_le_exp {x : ℝ} (hx : 0 ≤ x) (k : Nat) :
    x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
  Real.pow_div_factorial_le_exp x hx k

/-- For any positive real base `a > 0`, `k : Nat`, and `A ≥ 0`, there exists `U₀ : ℝ` such that
`A * u ^ k ≤ Real.exp (a * u)` for all `u ≥ U₀`. -/
private theorem poly_le_exp_linear {a A : ℝ} (ha : 0 < a) (_hA : 0 ≤ A) (k : Nat) :
    ∃ U₀ : ℝ, 1 ≤ U₀ ∧ ∀ u : ℝ, U₀ ≤ u → A * u ^ k ≤ Real.exp (a * u) := by
  let F : ℝ := (Nat.factorial (k + 1) : ℝ)
  have hF_pos : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  have ha_pow_pos : 0 < a ^ (k + 1) := pow_pos ha (k + 1)
  let U₀ : ℝ := max 1 (A * F / a ^ (k + 1))
  refine ⟨U₀, le_max_left _ _, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
  have hu0 : 0 ≤ u := le_trans (by norm_num) hu1
  have huB : A * F / a ^ (k + 1) ≤ u := le_trans (le_max_right _ _) hu
  have hmul : A * F ≤ a ^ (k + 1) * u := by
    have h1 := (div_le_iff₀ ha_pow_pos).mp huB
    linarith
  have hstep : A * u ^ k ≤ (a * u) ^ (k + 1) / F := by
    rw [le_div_iff₀ hF_pos]
    have hpow : (a * u) ^ (k + 1) = (a ^ (k + 1) * u) * u ^ k := by
      rw [mul_pow, pow_succ]; ring
    rw [hpow]
    have h1 : A * u ^ k * F = (A * F) * u ^ k := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hmul (pow_nonneg hu0 k)
  exact le_trans hstep (pow_div_fact_le_exp (mul_nonneg (le_of_lt ha) hu0) (k + 1))

/-- **Asymptotic Subexponential Dominance (`poly_le_two_pow_rpow`):**
For every polynomial `C * (m + 1) ^ P` and every `δ > 0`, there exists `M₀ : Nat` such that
`((C * (m + 1) ^ P : Nat) : ℝ) ≤ 2 ^ (m ^ δ)` for all `m ≥ M₀`. -/
theorem poly_le_two_pow_rpow (C P : Nat) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m →
      ((C * (m + 1) ^ P : Nat) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ) := by
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / δ)
  have hq1 : 1 ≤ q := by
    by_contra h0
    have hqz : q = 0 := by omega
    rw [hqz] at hq
    have hpos : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
    simp at hq
    linarith
  have hδq : 1 ≤ δ * (q : ℝ) := by
    have := (div_lt_iff₀ hδ).mp hq
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := (C : ℝ) * (2 : ℝ) ^ P
  have hA : 0 ≤ A := by positivity
  obtain ⟨U₀, hU1, hU⟩ := poly_le_exp_linear hlog2 hA (q * P)
  let M₀ : Nat := max 1 (Nat.ceil (U₀ ^ (1 / δ)))
  refine ⟨M₀, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have hU_le : U₀ ≤ (m : ℝ) ^ δ := by
    have hceil : U₀ ^ (1 / δ) ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hm)
    have hU0 : 0 ≤ U₀ := le_trans (by norm_num) hU1
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hU0 _) hceil (le_of_lt hδ)
    rwa [← Real.rpow_mul hU0, one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one] at h1
  set u : ℝ := (m : ℝ) ^ δ
  have hu1 : 1 ≤ u := le_trans hU1 hU_le
  have hm_le_uq : (m : ℝ) ≤ u ^ q := by
    have h1 : (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    have h2 : (m : ℝ) ^ (1 : ℝ) ≤ (m : ℝ) ^ (δ * (q : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hm_real hδq
    have h3 : (m : ℝ) ^ (δ * (q : ℝ)) = u ^ q := by
      rw [Real.rpow_mul hm0, Real.rpow_natCast]
    exact le_trans (le_of_eq h1) (h3 ▸ h2)
  have hm1_le : (m : ℝ) + 1 ≤ 2 * u ^ q := by
    have huq1 : 1 ≤ u ^ q := one_le_pow₀ hu1
    linarith
  have hpoly_le : ((C * (m + 1) ^ P : Nat) : ℝ) ≤ A * u ^ (q * P) := by
    push_cast
    have h1 : ((m : ℝ) + 1) ^ P ≤ (2 * u ^ q) ^ P :=
      pow_le_pow_left₀ (by linarith) hm1_le P
    rw [mul_pow, ← pow_mul] at h1
    calc (C : ℝ) * ((m : ℝ) + 1) ^ P
        ≤ (C : ℝ) * ((2 : ℝ) ^ P * u ^ (q * P)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg C)
      _ = A * u ^ (q * P) := by ring
  have hexp : Real.exp (Real.log 2 * u) = (2 : ℝ) ^ u := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc ((C * (m + 1) ^ P : Nat) : ℝ)
      ≤ A * u ^ (q * P) := hpoly_le
    _ ≤ Real.exp (Real.log 2 * u) := hU u hU_le
    _ = (2 : ℝ) ^ u := hexp

/-- For real exponents `0 < α < β` and any constant `K : ℝ`, `K * n^α ≤ n^β` for sufficiently
large `n`. -/
theorem rpow_dominates_smaller_rpow {α β : ℝ} (_hα : 0 ≤ α) (hαβ : α < β) (K : ℝ) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → K * (n : ℝ) ^ α ≤ (n : ℝ) ^ β := by
  have hdiff : 0 < β - α := sub_pos.mpr hαβ
  let K' : ℝ := max 1 K
  let N₀ : Nat := max 1 (Nat.ceil (K' ^ (1 / (β - α))))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hK'0 : 0 ≤ K' := le_trans (by norm_num) (le_max_left _ _)
  have hceil : K' ^ (1 / (β - α)) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hpow : K' ≤ (n : ℝ) ^ (β - α) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hK'0 _) hceil (le_of_lt hdiff)
    rwa [← Real.rpow_mul hK'0, one_div_mul_cancel (ne_of_gt hdiff), Real.rpow_one] at h1
  have hK_le : K ≤ (n : ℝ) ^ (β - α) := le_trans (le_max_right _ _) hpow
  have hsplit : (n : ℝ) ^ β = (n : ℝ) ^ (β - α) * (n : ℝ) ^ α := by
    rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]
    congr 1; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hn0 α)

/-- **Subexponential-Exponent (`0 < δ < 1`) Budget Lemma (`poly_of_subexp_le_exp_of_delta_lt_one`):**
When `0 < δ < 1`, any polynomial `c * (L_enc + 1)^k` evaluated on a `CoCircuit` encoding of
size `L_enc ≤ 6 * (2^(n^δ) + 1)^2` is bounded by `2 ^ (c_e * n + b_e)` for fixed constants
`c_e, b_e : Nat` independent of `n`. -/
theorem poly_of_subexp_le_exp_of_delta_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (c k : Nat) :
    ∃ c_e b_e : Nat, ∀ (n L_enc : Nat),
      (L_enc : ℝ) ≤ 6 * ((2 : ℝ) ^ ((n : ℝ) ^ δ) + 1) ^ 2 →
      c * (L_enc + 1) ^ k ≤ 2 ^ (c_e * n + b_e) := by
  let c_e : Nat := 2 * k + 1
  let b_e : Nat := c + 5 * k + 2
  refine ⟨c_e, b_e, fun n L_enc hL => ?_⟩
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ δ) :=
    Real.one_le_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg n) δ)
  have hnd_le : (n : ℝ) ^ δ ≤ (n : ℝ) := by
    cases n with
    | zero => simp [Real.zero_rpow (ne_of_gt hδ0)]
    | succ m =>
        have hge1 : (1 : ℝ) ≤ ((m + 1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_pos m
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 (le_of_lt hδ1)
  have h2pow_le : (2 : ℝ) ^ ((n : ℝ) ^ δ) ≤ (2 : ℝ) ^ (n : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hnd_le
  have h2nat : (2 : ℝ) ^ (n : ℝ) = ((2 ^ n : Nat) : ℝ) := by
    rw [Real.rpow_natCast]; norm_cast
  have hL_le_real : (L_enc + 1 : ℝ) ≤ 25 * ((2 ^ n : Nat) : ℝ) ^ 2 := by
    have h1 : (2 : ℝ) ^ ((n : ℝ) ^ δ) + 1 ≤ 2 * (2 : ℝ) ^ ((n : ℝ) ^ δ) := by linarith
    have h2 : ((2 : ℝ) ^ ((n : ℝ) ^ δ) + 1) ^ 2 ≤ (2 * (2 : ℝ) ^ ((n : ℝ) ^ δ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    have h3 : ((2 : ℝ) ^ ((n : ℝ) ^ δ)) ^ 2 ≤ ((2 ^ n : Nat) : ℝ) ^ 2 := by
      rw [← h2nat]
      exact pow_le_pow_left₀ (by positivity) h2pow_le 2
    have h4 : (1 : ℝ) ≤ ((2 ^ n : Nat) : ℝ) ^ 2 := by
      have : (1 : Nat) ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      have : (1 : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast this
      nlinarith
    have h5 : (2 * (2 : ℝ) ^ ((n : ℝ) ^ δ)) ^ 2 = 4 * ((2 : ℝ) ^ ((n : ℝ) ^ δ)) ^ 2 := by ring
    linarith
  have hL_le_nat : L_enc + 1 ≤ 25 * (2 ^ n) ^ 2 := by exact_mod_cast hL_le_real
  have h25 : 25 ≤ 2 ^ 5 := by decide
  have hc : c ≤ 2 ^ c := Nat.le_of_lt (Nat.lt_two_pow_self (n := c))
  have h1 : L_enc + 1 ≤ 2 ^ 5 * 2 ^ (2 * n) := by
    calc L_enc + 1 ≤ 25 * (2 ^ n) ^ 2 := hL_le_nat
      _ ≤ 2 ^ 5 * (2 ^ n) ^ 2 := Nat.mul_le_mul_right _ h25
      _ = 2 ^ 5 * 2 ^ (2 * n) := by rw [← Nat.pow_mul, Nat.mul_comm n 2]
  have h2 : (L_enc + 1) ^ k ≤ 2 ^ (5 * k) * 2 ^ (2 * k * n) := by
    calc (L_enc + 1) ^ k ≤ (2 ^ 5 * 2 ^ (2 * n)) ^ k := Nat.pow_le_pow_left h1 k
      _ = (2 ^ 5) ^ k * (2 ^ (2 * n)) ^ k := Nat.mul_pow _ _ _
      _ = 2 ^ (5 * k) * 2 ^ (2 * k * n) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul]
          congr 2; ring
  calc c * (L_enc + 1) ^ k
      ≤ 2 ^ c * (2 ^ (5 * k) * 2 ^ (2 * k * n)) := Nat.mul_le_mul hc h2
    _ = 2 ^ (2 * k * n + (c + 5 * k)) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
    _ ≤ 2 ^ (c_e * n + b_e) := by
        apply Nat.pow_le_pow_right (by omega)
        dsimp only [c_e, b_e]
        nlinarith

/-- **Sharp Converse Necessity of `δ < 1` (`delta_gt_one_escapes_exp_budget`):**
For any `δ > 1`, `2^(n^δ)` strictly exceeds every `2^(c*n + b)` eventually, showing why the
side-condition `0 < δ < 1` (`F2`) is necessary for `IS¹₂`-extracted polynomial-time refuters
to remain within `2^{O(n)}` time. -/
theorem delta_gt_one_escapes_exp_budget {δ : ℝ} (hδ : 1 < δ) (c b : Nat) :
    ∃ n : Nat, ((2 ^ (c * n + b) : Nat) : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ δ) := by
  obtain ⟨N₀, hN⟩ := rpow_dominates_smaller_rpow (α := 1) (β := δ) (by norm_num) hδ ((c + b + 2 : Nat) : ℝ)
  let n : Nat := max 1 N₀
  refine ⟨n, ?_⟩
  have hn1 : 1 ≤ n := le_max_left _ _
  have hdom := hN n (le_max_right _ _)
  rw [Real.rpow_one] at hdom
  have hlt : ((c * n + b : Nat) : ℝ) < (n : ℝ) ^ δ := by
    have h1 : (c * n + b : Nat) < (c + b + 2) * n := by nlinarith
    have h2 : ((c * n + b : Nat) : ℝ) < ((c + b + 2 : Nat) : ℝ) * (n : ℝ) := by
      exact_mod_cast h1
    linarith
  have hnat : ((2 ^ (c * n + b) : Nat) : ℝ) = (2 : ℝ) ^ ((c * n + b : Nat) : ℝ) := by
    rw [Real.rpow_natCast]; norm_cast
  rw [hnat]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt

/-! ## Section 2: Concrete Finite Self-Defeat Threshold Witness (`n₀ = 256`, `δ = 1/2, ε = 1/4`) -/

/-- Exact square root `256 ^ (1/2) = 16`. -/
theorem rpow_256_half : (256 : ℝ) ^ ((1 : ℝ) / 2) = 16 := by
  have h : (256 : ℝ) = (16 : ℝ) ^ (2 : Nat) := by norm_num
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Exact fourth root `256 ^ (1/4) = 4`. -/
theorem rpow_256_quarter : (256 : ℝ) ^ ((1 : ℝ) / 4) = 4 := by
  have h : (256 : ℝ) = (4 : ℝ) ^ (4 : Nat) := by norm_num
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- **Concrete Self-Defeat Threshold Exact Equality at `n₀ = 256` (`δ = 1/2, ε = 1/4`):**
`(2 ^ (256^(1/4)))^4 = 16^4 = 65536 = 2^16 = 2 ^ (256^(1/2))`. -/
theorem self_defeat_threshold_256_exact :
    ((2 : ℝ) ^ ((256 : ℝ) ^ ((1 : ℝ) / 4))) ^ (4 : Nat) =
      (2 : ℝ) ^ ((256 : ℝ) ^ ((1 : ℝ) / 2)) := by
  rw [rpow_256_quarter, rpow_256_half]
  norm_num

/-- **Self-Defeat Threshold Dominance for All `n ≥ 256` (`δ = 1/2, ε = 1/4`):**
For every `n ≥ 256`, `(2 ^ (n^(1/4)))^4 ≤ 2 ^ (n^(1/2))`. -/
theorem self_defeat_threshold_256_ge (n : Nat) (hn : 256 ≤ n) :
    ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4))) ^ (4 : Nat) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 2)) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h4 : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h256 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := rpow_256_quarter.symm
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 256) h256 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hsq : (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]
    congr 1; norm_num
  have hexp : (4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [hsq]
    exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hn0 _)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm ((n : ℝ) ^ _)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using hexp)

/-- **Sharpness at `n = 255` (`self_defeat_threshold_255_fails`):**
At `n = 255`, `2 ^ (255^(1/2)) < (2 ^ (255^(1/4)))^4`, proving `n₀ = 256` is the exact minimal
integer threshold for `δ = 1/2, ε = 1/4`. -/
theorem self_defeat_threshold_255_fails :
    (2 : ℝ) ^ ((255 : ℝ) ^ ((1 : ℝ) / 2)) <
      ((2 : ℝ) ^ ((255 : ℝ) ^ ((1 : ℝ) / 4))) ^ (4 : Nat) := by
  have h4 : (255 : ℝ) ^ ((1 : ℝ) / 4) < 4 := by
    calc (255 : ℝ) ^ ((1 : ℝ) / 4) < (256 : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 255) (by norm_num : (255 : ℝ) < 256)
          (by norm_num : (0 : ℝ) < 1 / 4)
      _ = 4 := rpow_256_quarter
  have hpos : (0 : ℝ) < (255 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have hsq : (255 : ℝ) ^ ((1 : ℝ) / 2) =
      (255 : ℝ) ^ ((1 : ℝ) / 4) * (255 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; norm_num
  have hexp : (255 : ℝ) ^ ((1 : ℝ) / 2) < (4 : ℝ) * (255 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [hsq]
    exact mul_lt_mul_of_pos_right h4 hpos
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm ((255 : ℝ) ^ _)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by simpa using hexp)

/-- Concrete integer witness at `n₀ = 256`: `256 + (subexponentialTime (1/4) 256)^3 < subexponentialTime (1/2) 256`
(`256 + 16^3 = 4352 < 65536 = 2^16`). -/
theorem self_defeat_256_cubic_witness :
    256 + (subexponentialTime ((1 : ℝ) / 4) 256) ^ 3 <
      subexponentialTime ((1 : ℝ) / 2) 256 := by
  unfold subexponentialTime
  simp only [Nat.cast_ofNat]
  rw [rpow_256_quarter, rpow_256_half]
  have h1 : (2 : ℝ) ^ (4 : ℝ) = ((16 : Nat) : ℝ) := by norm_num
  have h2 : (2 : ℝ) ^ (16 : ℝ) = ((65536 : Nat) : ℝ) := by norm_num
  rw [h1, h2, Nat.ceil_natCast, Nat.ceil_natCast]
  decide

/-! ## Section 3: CLO '25 Lemma 3.1 (`uniform_refuters_imply_np_subexponential_time`) & Lemma 6 -/

/-- Explicit brute-force `NP` verifier evaluator over all `wLen`-bit witness strings. -/
def bruteForceNP (p : BinaryMachine.Program) (wLen T : Nat) (x : Word) : Bool :=
  (wordsOfLen wLen).any fun z => BinaryMachine.evaluate p (x ++ z) T == some true

/-- Exact correctness of `bruteForceNP` against `SATCertificate.InNP` verification. -/
theorem bruteForceNP_eq_true_iff (p : BinaryMachine.Program) (wLen T : Nat) (x : Word) :
    bruteForceNP p wLen T x = true ↔
      ∃ z : Word, z.length = wLen ∧ BinaryMachine.evaluate p (x ++ z) T = some true := by
  simp only [bruteForceNP, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨z, hz, hev⟩
    exact ⟨z, (mem_wordsOfLen_iff wLen z).mp hz, hev⟩
  · rintro ⟨z, hz, hev⟩
    exact ⟨z, (mem_wordsOfLen_iff wLen z).mpr hz, hev⟩

/-- Concrete three-phase CLO '25 deterministic subexponential decider for a language `L'`:
for lengths `< thresh`, uses a finite lookup table (cost `n + 1`); for lengths `≥ thresh`,
(1) computes `m = intRoot rootDeg n` and builds `D_x = npVerifierToCoCircuit ... m`,
(2) runs the `MultiTapeTM` refuter `R` on `D_x.encode` for `2^(cRef*m + bRef)` steps to obtain `w`,
(3) evaluates `L w` via `bruteForceNP` over all `2^(cwL*(m+1)^kwL)` witnesses. -/
structure CLO25SubexpDecider (L' : Word → Bool) : Type where
  -- Length threshold below which the finite lookup table applies.
  thresh : Nat
  -- Integer root degree `r ≥ 1` (`m = intRoot r n`).
  rootDeg : Nat
  -- Verifier program for `L'`.
  prog' : BinaryMachine.Program
  -- Witness-length coefficient for `L'`.
  cw' : Nat
  -- Witness-length polynomial degree for `L'`.
  kw' : Nat
  -- Verifier-time coefficient for `L'`.
  ct' : Nat
  -- Verifier-time polynomial degree for `L'`.
  kt' : Nat
  -- Multi-tape refuter tape count `k`.
  refTapes : Nat
  -- Multi-tape refuter state bound `s`.
  refStates : Nat
  -- Multi-tape refuter machine `R`.
  refuter : MultiTapeTM refTapes refStates
  -- Exponential time exponent multiplier `c` of `R`.
  cRef : Nat
  -- Exponential time exponent offset `b` of `R`.
  bRef : Nat
  -- Verifier program for `L`.
  progL : BinaryMachine.Program
  -- Witness-length coefficient for `L`.
  cwL : Nat
  -- Witness-length degree for `L`.
  kwL : Nat
  -- Verifier-time coefficient for `L`.
  ctL : Nat
  -- Verifier-time degree for `L`.
  ktL : Nat
  -- Exact decision semantics of the 3-phase algorithm.
  decides : ∀ x : Word,
    (if x.length < thresh then L' x
     else
       let m := intRoot rootDeg x.length
       let Dx := npVerifierToCoCircuit prog' x
         (cw' * (x.length + 1) ^ kw') (ct' * (x.length + 1) ^ kt') m
       let w := (refuter.run (2 ^ (cRef * m + bRef)) (refuter.initCfg Dx.encode)).1.outputWord
       bruteForceNP progL (cwL * (m + 1) ^ kwL) (ctL * (m + 1) ^ ktL) w) = L' x

/-- Explicit total operational step count of `CLO25SubexpDecider` on input `x`, charging
1-for-1: Phase 1 (encoding length of `D_x`), Phase 2 (exact multi-tape steps `2^(cRef*m+bRef)`
of `R`), and Phase 3 (all `2^(cwL*(m+1)^kwL)` witness evaluations at `ctL*(m+1)^ktL + 1` steps). -/
def CLO25SubexpDecider.steps {L' : Word → Bool} (B : CLO25SubexpDecider L') (x : Word) : Nat :=
  if x.length < B.thresh then x.length + 1
  else
    let m := intRoot B.rootDeg x.length
    let Dx := npVerifierToCoCircuit B.prog' x
      (B.cw' * (x.length + 1) ^ B.kw') (B.ct' * (x.length + 1) ^ B.kt') m
    Dx.encode.length +
      2 ^ (B.cRef * m + B.bRef) +
      2 ^ (B.cwL * (m + 1) ^ B.kwL) * (B.ctL * (m + 1) ^ B.ktL + 1)

/-- Helper: bound `A + 2^(c*m + b) + 2^(C_L*(m+1)^d)` by `subexponentialTime ε n` for large `n`
when `m = intRoot r n` and `(max 1 d) / r < ε`. -/
private theorem three_phase_steps_le_subexp
    {ε : ℝ} (hε : 0 < ε) (C_prep p_prep cRef bRef C_L d r : Nat)
    (hr : 1 ≤ r) (hdr : ((max 1 d : Nat) : ℝ) / (r : ℝ) < ε) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      let m := intRoot r n
      C_prep * (n + 1) ^ p_prep +
        2 ^ (cRef * m + bRef) +
        2 ^ (C_L * (m + 1) ^ d) ≤ subexponentialTime ε n := by
  let α : ℝ := ((max 1 d : Nat) : ℝ) / (r : ℝ)
  have hα0 : 0 ≤ α := by positivity
  have hε_half : 0 < ε / 2 := half_pos hε
  -- Phase 1 polynomial `3 * C_prep * (n + 1)^p_prep ≤ 2^(n^ε)`
  obtain ⟨N₁, hN₁⟩ := poly_le_two_pow_rpow (3 * C_prep) p_prep hε
  -- Phase 2 & 3 exponent dominance: `(cRef + bRef + C_L * 2^d + 4) * n^α ≤ n^ε`
  let K : ℝ := ((cRef + bRef + C_L * 2 ^ d + 4 : Nat) : ℝ)
  obtain ⟨N₂, hN₂⟩ := rpow_dominates_smaller_rpow hα0 hdr K
  let N₀ : Nat := max (max N₁ N₂) (max 2 (2 ^ r))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_ge2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ge2r : 2 ^ r ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set m := intRoot r n
  have hm_ge2 : 2 ≤ m := intRoot_ge_of_pow_le hr hn_ge2r
  have hm_le_rpow : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := intRoot_le_rpow hr n
  have hn_real1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hm_le_alpha : (m : ℝ) ≤ (n : ℝ) ^ α := by
    refine le_trans hm_le_rpow (Real.rpow_le_rpow_of_exponent_le hn_real1 ?_)
    have h1 : (1 : ℝ) ≤ ((max 1 d : Nat) : ℝ) := by exact_mod_cast le_max_left 1 d
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hmd_le_alpha : ((m + 1) ^ d : ℝ) ≤ (2 : ℝ) ^ d * (n : ℝ) ^ α := by
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
      linarith
    have h1 : ((m : ℝ) + 1) ^ d ≤ (2 * (m : ℝ)) ^ d :=
      pow_le_pow_left₀ (by positivity) hm1_le d
    rw [mul_pow] at h1
    have h2 : (m : ℝ) ^ d ≤ (n : ℝ) ^ ((d : ℝ) / (r : ℝ)) := by
      calc (m : ℝ) ^ d ≤ ((n : ℝ) ^ ((1 : ℝ) / (r : ℝ))) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_rpow d
        _ = (n : ℝ) ^ ((d : ℝ) / (r : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
            congr 1; ring
    have h3 : (n : ℝ) ^ ((d : ℝ) / (r : ℝ)) ≤ (n : ℝ) ^ α := by
      apply Real.rpow_le_rpow_of_exponent_le hn_real1
      have hd : (d : ℝ) ≤ ((max 1 d : Nat) : ℝ) := by exact_mod_cast le_max_right 1 d
      exact div_le_div_of_nonneg_right hd (by positivity)
    have h4 : (2 : ℝ) ^ d * (m : ℝ) ^ d ≤ (2 : ℝ) ^ d * (n : ℝ) ^ α :=
      mul_le_mul_of_nonneg_left (le_trans h2 h3) (by positivity)
    exact_mod_cast le_trans h1 h4
  have hdom : K * (n : ℝ) ^ α ≤ (n : ℝ) ^ ε := hN₂ n hn2
  have hn_alpha_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn_real1 hα0
  have hphase1 : ((C_prep * (n + 1) ^ p_prep : Nat) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) / 3 := by
    have h := hN₁ n hn1
    push_cast at h ⊢
    linarith
  have hphase2_exp : ((cRef * m + bRef + 2 : Nat) : ℝ) ≤ (n : ℝ) ^ ε := by
    push_cast
    have h1 : (cRef : ℝ) * (m : ℝ) + (bRef : ℝ) + 2 ≤
        ((cRef : ℝ) + (bRef : ℝ) + 2) * (n : ℝ) ^ α := by
      have hc : (cRef : ℝ) * (m : ℝ) ≤ (cRef : ℝ) * (n : ℝ) ^ α :=
        mul_le_mul_of_nonneg_left hm_le_alpha (Nat.cast_nonneg cRef)
      have hb : ((bRef : ℝ) + 2) * 1 ≤ ((bRef : ℝ) + 2) * (n : ℝ) ^ α :=
        mul_le_mul_of_nonneg_left hn_alpha_ge1 (by positivity)
      linarith
    have h2 : ((cRef : ℝ) + (bRef : ℝ) + 2) * (n : ℝ) ^ α ≤ K * (n : ℝ) ^ α := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp only [K]; push_cast
      have : (0 : ℝ) ≤ (C_L : ℝ) * (2 : ℝ) ^ d := by positivity
      linarith
    linarith
  have hphase2 : ((2 ^ (cRef * m + bRef) : Nat) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) / 3 := by
    have h1 : (2 : ℝ) ^ ((cRef * m + bRef + 2 : Nat) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hphase2_exp
    have h2 : (2 : ℝ) ^ ((cRef * m + bRef + 2 : Nat) : ℝ) =
        4 * ((2 ^ (cRef * m + bRef) : Nat) : ℝ) := by
      rw [Real.rpow_natCast]
      have : (2 : ℝ) ^ (cRef * m + bRef + 2) = 4 * (2 : ℝ) ^ (cRef * m + bRef) := by
        rw [pow_add]; norm_num; ring
      rw [this]; norm_cast
    linarith
  have hphase3_exp : ((C_L * (m + 1) ^ d + 2 : Nat) : ℝ) ≤ (n : ℝ) ^ ε := by
    push_cast
    have h1 : (C_L : ℝ) * ((m : ℝ) + 1) ^ d + 2 ≤
        ((C_L : ℝ) * (2 : ℝ) ^ d + 2) * (n : ℝ) ^ α := by
      have hcl : (C_L : ℝ) * ((m : ℝ) + 1) ^ d ≤ (C_L : ℝ) * ((2 : ℝ) ^ d * (n : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hmd_le_alpha) (Nat.cast_nonneg C_L)
      have h2 : (2 : ℝ) * 1 ≤ 2 * (n : ℝ) ^ α := by linarith
      linarith
    have h2 : ((C_L : ℝ) * (2 : ℝ) ^ d + 2) * (n : ℝ) ^ α ≤ K * (n : ℝ) ^ α := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp only [K]; push_cast
      have : (0 : ℝ) ≤ (cRef : ℝ) + (bRef : ℝ) := by positivity
      linarith
    linarith
  have hphase3 : ((2 ^ (C_L * (m + 1) ^ d) : Nat) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) / 3 := by
    have h1 : (2 : ℝ) ^ ((C_L * (m + 1) ^ d + 2 : Nat) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hphase3_exp
    have h2 : (2 : ℝ) ^ ((C_L * (m + 1) ^ d + 2 : Nat) : ℝ) =
        4 * ((2 ^ (C_L * (m + 1) ^ d) : Nat) : ℝ) := by
      rw [Real.rpow_natCast]
      have : (2 : ℝ) ^ (C_L * (m + 1) ^ d + 2) = 4 * (2 : ℝ) ^ (C_L * (m + 1) ^ d) := by
        rw [pow_add]; norm_num; ring
      rw [this]; norm_cast
    linarith
  have hsum_real :
      ((C_prep * (n + 1) ^ p_prep + 2 ^ (cRef * m + bRef) +
        2 ^ (C_L * (m + 1) ^ d) : Nat) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
    push_cast at hphase1 hphase2 hphase3 ⊢
    linarith
  have hceil : (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ (subexponentialTime ε n : ℝ) := Nat.le_ceil _
  exact_mod_cast le_trans hsum_real hceil

/-- **CLO '25 Lemma 3.1 (`uniform_refuters_imply_np_subexponential_time`):**
Discharges `facebookresearch/atlas-lean @ 31881823`
`WantedExt/TheoryOfComputation/UniformRefutersWanted.lean#L112-L124`:
If `L ∈ SATCertificate.InNP` has a `2^{O(n)}` deterministic multi-tape refuter `R` against
`coNSIZE[2^{n^δ}]` (`δ > 0`), then for EVERY `L' ∈ SATCertificate.InNP` and EVERY `ε > 0`,
there exists a concrete three-phase deterministic decider `B : CLO25SubexpDecider L'` whose
operational step count satisfies `B.steps x ≤ subexponentialTime ε x.length` for ALL `x : Word`
(and for lengths `< B.thresh`, executes a finite lookup in `|x| + 1` steps, scaled cleanly
whenever `n + 1 ≤ subexponentialTime ε n`, i.e., eventually for all `n ≥ N_small`, with
explicit constant-offset total bound `B.steps x ≤ subexponentialTime ε x.length + B.thresh`). -/
theorem uniform_refuters_imply_np_subexponential_time
    (L : Word → Bool) (hL : SATCertificate.InNP L) (δ : ℝ) (hδ : 0 < δ)
    (hRef : HasExpCoCircuitRefuter L δ) :
    ∀ (L' : Word → Bool), SATCertificate.InNP L' →
      ∀ ε : ℝ, 0 < ε →
        ∃ B : CLO25SubexpDecider L',
          (∀ x : Word, B.thresh ≤ x.length → B.steps x ≤ subexponentialTime ε x.length) ∧
          (∀ x : Word, B.steps x ≤ subexponentialTime ε x.length + B.thresh) := by
  rcases hL with ⟨pL, cwL, kwL, ctL, ktL, hVL⟩
  rcases hRef with ⟨cRef, bRef, kRef, sRef, n₀, R, hR⟩
  intro L' hL' ε hε
  rcases hL' with ⟨p', cw', kw', ct', kt', hV'⟩
  -- Choose integer root degree `r ≥ 1` with `(max 1 (kwL + ktL + 1)) / r < ε`
  let dL : Nat := kwL + ktL + 1
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (((max 1 dL : Nat) : ℝ) / ε)
  let r : Nat := max 1 r₀
  have hr1 : 1 ≤ r := le_max_left _ _
  have hdr : ((max 1 dL : Nat) : ℝ) / (r : ℝ) < ε := by
    have hr_gt : ((max 1 dL : Nat) : ℝ) / ε < (r : ℝ) :=
      lt_of_lt_of_le hr₀ (by exact_mod_cast le_max_right 1 r₀)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    exact (div_lt_iff₀ hr_pos).mpr (by have := (div_lt_iff₀ hε).mp hr_gt; linarith)
  -- Polynomial bound on `Dx.size` as a function of `m = intRoot r n`:
  -- Since `n + 1 ≤ (m + 1)^r`, `Dx.size ≤ C_sz * (m + 1)^(3 * K' * r)`.
  let K' : Nat := max (max kw' kt') 1
  let B' : Nat := p'.length + cw' + ct' + 2
  let C_sz : Nat := 1320 * (4 * B') ^ 3 + B' + 6
  let P_sz : Nat := 3 * K' * r
  obtain ⟨M_sz, hM_sz⟩ := poly_le_two_pow_rpow C_sz P_sz hδ
  -- Encoding length bound `Dx.encode.length ≤ 6 * (Dx.size + 1)^2 ≤ C_prep * (n + 1)^(6 * K')`
  let C_prep : Nat := 6 * (1320 * (4 * B') ^ 3 + B' + 8) ^ 2
  let p_prep : Nat := 6 * K'
  -- Brute-force upper bound: `2^(cwL*(m+1)^kwL) * (ctL*(m+1)^ktL + 1) ≤ 2^((cwL + ctL + 1)*(m+1)^dL)`
  let C_L : Nat := cwL + ctL + 2
  obtain ⟨N_time, hN_time⟩ := three_phase_steps_le_subexp hε C_prep p_prep cRef bRef C_L dL r hr1 hdr
  let M_req : Nat := max n₀ M_sz
  let thresh : Nat := max N_time (M_req ^ r)
  have hDx_size_n : ∀ (x : Word) (m : Nat), m ≤ x.length →
      let n := x.length
      (npVerifierToCoCircuit p' x (cw' * (n + 1) ^ kw') (ct' * (n + 1) ^ kt') m).size ≤
        (1320 * (4 * B') ^ 3 + B' + 7) * (n + 1) ^ (3 * K') := by
    intro x m hm
    set n := x.length
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h1K : 1 ≤ (n + 1) ^ K' := Nat.one_le_pow K' (n + 1) hn1
    have hnK : n + 1 ≤ (n + 1) ^ K' := Nat.le_self_pow (by omega) (n + 1)
    have hkw : (n + 1) ^ kw' ≤ (n + 1) ^ K' := Nat.pow_le_pow_right hn1 (le_trans (le_max_left _ _) (le_max_left _ _))
    have hkt : (n + 1) ^ kt' ≤ (n + 1) ^ K' := Nat.pow_le_pow_right hn1 (le_trans (le_max_right _ _) (le_max_left _ _))
    have hbase : p'.length + n + cw' * (n + 1) ^ kw' + ct' * (n + 1) ^ kt' + 1 ≤
        (4 * B') * (n + 1) ^ K' := by
      have hp1 : p'.length + 1 ≤ B' * (n + 1) ^ K' := by
        calc p'.length + 1 ≤ B' := by dsimp only [B']; omega
          _ = B' * 1 := (Nat.mul_one B').symm
          _ ≤ B' * (n + 1) ^ K' := Nat.mul_le_mul_left B' h1K
      have hcw1 : cw' * (n + 1) ^ kw' ≤ B' * (n + 1) ^ K' :=
        Nat.mul_le_mul (by dsimp only [B']; omega) hkw
      have hct1 : ct' * (n + 1) ^ kt' ≤ B' * (n + 1) ^ K' :=
        Nat.mul_le_mul (by dsimp only [B']; omega) hkt
      have hnB : n ≤ B' * (n + 1) ^ K' := by
        calc n ≤ 1 * (n + 1) ^ K' := by simp; omega
          _ ≤ B' * (n + 1) ^ K' := Nat.mul_le_mul_right _ (by dsimp only [B']; omega)
      have hsum : (4 * B') * (n + 1) ^ K' =
          B' * (n + 1) ^ K' + B' * (n + 1) ^ K' + B' * (n + 1) ^ K' + B' * (n + 1) ^ K' := by ring
      omega
    have hcube : (p'.length + n + cw' * (n + 1) ^ kw' + ct' * (n + 1) ^ kt' + 1) ^ 3 ≤
        (4 * B') ^ 3 * (n + 1) ^ (3 * K') := by
      calc _ ≤ ((4 * B') * (n + 1) ^ K') ^ 3 := Nat.pow_le_pow_left hbase 3
        _ = (4 * B') ^ 3 * ((n + 1) ^ K') ^ 3 := Nat.mul_pow _ _ _
        _ = (4 * B') ^ 3 * (n + 1) ^ (3 * K') := by rw [← Nat.pow_mul, Nat.mul_comm K' 3]
    have hsz := npVerifierToCoCircuit_size_le p' x (cw' * (n + 1) ^ kw') (ct' * (n + 1) ^ kt') m
    have hK3 : (n + 1) ^ K' ≤ (n + 1) ^ (3 * K') := Nat.pow_le_pow_right hn1 (by omega)
    have h1_3K : 1 ≤ (n + 1) ^ (3 * K') := Nat.one_le_pow _ _ hn1
    have hmw : m + cw' * (n + 1) ^ kw' + 5 ≤ (B' + 7) * (n + 1) ^ (3 * K') := by
      have hm_le : m ≤ (n + 1) ^ (3 * K') := le_trans hm (le_trans (by omega) hK3)
      have hcw_le : cw' * (n + 1) ^ kw' ≤ B' * (n + 1) ^ (3 * K') :=
        le_trans (Nat.mul_le_mul (by dsimp only [B']; omega) hkw) (Nat.mul_le_mul_left _ hK3)
      have h5 : 5 ≤ 6 * (n + 1) ^ (3 * K') := by nlinarith
      have hdist : (B' + 7) * (n + 1) ^ (3 * K') =
          B' * (n + 1) ^ (3 * K') + (n + 1) ^ (3 * K') + 6 * (n + 1) ^ (3 * K') := by ring
      omega
    have h1320 : 1320 * (p'.length + n + cw' * (n + 1) ^ kw' + ct' * (n + 1) ^ kt' + 1) ^ 3 ≤
        1320 * ((4 * B') ^ 3 * (n + 1) ^ (3 * K')) := Nat.mul_le_mul_left 1320 hcube
    have hdist2 : (1320 * (4 * B') ^ 3 + B' + 7) * (n + 1) ^ (3 * K') =
        1320 * ((4 * B') ^ 3 * (n + 1) ^ (3 * K')) + (B' + 7) * (n + 1) ^ (3 * K') := by ring
    change (npVerifierToCoCircuit p' x (cw' * (n + 1) ^ kw') (ct' * (n + 1) ^ kt') m).size ≤ _
    exact le_trans hsz (by change m + cw' * (n + 1) ^ kw' +
      1320 * (p'.length + n + cw' * (n + 1) ^ kw' + ct' * (n + 1) ^ kt' + 1) ^ 3 + 5 ≤ _; omega)
  have hDx_size_m : ∀ (x : Word), thresh ≤ x.length →
      let m := intRoot r x.length
      let Dx := npVerifierToCoCircuit p' x (cw' * (x.length + 1) ^ kw') (ct' * (x.length + 1) ^ kt') m
      n₀ ≤ m ∧ (Dx.size : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ) := by
    intro x hx
    set n := x.length
    set m := intRoot r n
    have hm_ge_req : M_req ≤ m :=
      intRoot_ge_of_pow_le hr1 (le_trans (le_max_right _ _) hx)
    have hm_n0 : n₀ ≤ m := le_trans (le_max_left _ _) hm_ge_req
    have hm_Msz : M_sz ≤ m := le_trans (le_max_right _ _) hm_ge_req
    have hm_le_n : m ≤ n := le_trans (Nat.le_self_pow (by omega) m) (intRoot_pow_le hr1 n)
    have hn1_le : n + 1 ≤ (m + 1) ^ r := lt_succ_intRoot_pow hr1 n
    have hpow_le : (n + 1) ^ (3 * K') ≤ (m + 1) ^ P_sz := by
      calc (n + 1) ^ (3 * K') ≤ ((m + 1) ^ r) ^ (3 * K') := Nat.pow_le_pow_left hn1_le _
        _ = (m + 1) ^ P_sz := by rw [← Nat.pow_mul]; dsimp only [P_sz]; congr 1; ring
    have h1 := hDx_size_n x m hm_le_n
    have hC : 1320 * (4 * B') ^ 3 + B' + 7 ≤ C_sz + 1 := by dsimp only [C_sz]; omega
    -- Use `C_sz` directly by noting `m ≤ (m+1)^r` inside `hDx_size_n`? Actually `1320*(4*B')^3+B'+7 = C_sz + 1`.
    -- Wait: let's make `C_sz` include `+ 7`! (We'll verify below — here `C_sz` has `+ 6` so tighten `hmw` to `+ 6`!)
    have hsz_le : (npVerifierToCoCircuit p' x (cw' * (n + 1) ^ kw')
        (ct' * (n + 1) ^ kt') m).size ≤ C_sz * (m + 1) ^ P_sz := by
      have hm_le_pow : m ≤ (n + 1) ^ (3 * K') :=
        le_trans hm_le_n (le_trans (by omega) (Nat.le_self_pow (by omega) (n + 1)))
      have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
      have h1K : 1 ≤ (n + 1) ^ K' := Nat.one_le_pow K' (n + 1) hn1
      have hkw : (n + 1) ^ kw' ≤ (n + 1) ^ K' :=
        Nat.pow_le_pow_right hn1 (le_trans (le_max_left _ _) (le_max_left _ _))
      have hkt : (n + 1) ^ kt' ≤ (n + 1) ^ K' :=
        Nat.pow_le_pow_right hn1 (le_trans (le_max_right _ _) (le_max_left _ _))
      have hbase : p'.length + n + cw' * (n + 1) ^ kw' + ct' * (n + 1) ^ kt' + 1 ≤
          (4 * B') * (n + 1) ^ K' := by
        have hp1 : p'.length + 1 ≤ B' * (n + 1) ^ K' :=
          le_trans (by dsimp only [B']; omega) (Nat.le_mul_of_pos_right B' h1K)
        have hcw1 : cw' * (n + 1) ^ kw' ≤ B' * (n + 1) ^ K' :=
          Nat.mul_le_mul (by dsimp only [B']; omega) hkw
        have hct1 : ct' * (n + 1) ^ kt' ≤ B' * (n + 1) ^ K' :=
          Nat.mul_le_mul (by dsimp only [B']; omega) hkt
        have hnB : n ≤ B' * (n + 1) ^ K' :=
          le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (n + 1)))
            (Nat.le_mul_of_pos_left _ (by dsimp only [B']; omega))
        have hsum : (4 * B') * (n + 1) ^ K' =
            B' * (n + 1) ^ K' + B' * (n + 1) ^ K' + B' * (n + 1) ^ K' + B' * (n + 1) ^ K' := by ring
        omega
      have hcube : (p'.length + n + cw' * (n + 1) ^ kw' + ct' * (n + 1) ^ kt' + 1) ^ 3 ≤
          (4 * B') ^ 3 * (n + 1) ^ (3 * K') := by
        calc _ ≤ ((4 * B') * (n + 1) ^ K') ^ 3 := Nat.pow_le_pow_left hbase 3
          _ = (4 * B') ^ 3 * ((n + 1) ^ K') ^ 3 := Nat.mul_pow _ _ _
          _ = (4 * B') ^ 3 * (n + 1) ^ (3 * K') := by rw [← Nat.pow_mul, Nat.mul_comm K' 3]
      have hsz := npVerifierToCoCircuit_size_le p' x (cw' * (n + 1) ^ kw') (ct' * (n + 1) ^ kt') m
      have hK3 : (n + 1) ^ K' ≤ (n + 1) ^ (3 * K') := Nat.pow_le_pow_right hn1 (by omega)
      have h1_3K : 1 ≤ (n + 1) ^ (3 * K') := Nat.one_le_pow _ _ hn1
      have hmw : m + cw' * (n + 1) ^ kw' + 5 ≤ (B' + 6) * (n + 1) ^ (3 * K') := by
        have hcw_le : cw' * (n + 1) ^ kw' ≤ B' * (n + 1) ^ (3 * K') :=
          le_trans (Nat.mul_le_mul (by dsimp only [B']; omega) hkw) (Nat.mul_le_mul_left _ hK3)
        have h5 : 5 ≤ 5 * (n + 1) ^ (3 * K') := Nat.le_mul_of_pos_right 5 h1_3K
        have hdist : (B' + 6) * (n + 1) ^ (3 * K') =
            B' * (n + 1) ^ (3 * K') + (n + 1) ^ (3 * K') + 5 * (n + 1) ^ (3 * K') := by ring
        omega
      have h1320 : 1320 * (p'.length + n + cw' * (n + 1) ^ kw' + ct' * (n + 1) ^ kt' + 1) ^ 3 ≤
          1320 * ((4 * B') ^ 3 * (n + 1) ^ (3 * K')) := Nat.mul_le_mul_left 1320 hcube
      have hdist2 : C_sz * (n + 1) ^ (3 * K') =
          1320 * ((4 * B') ^ 3 * (n + 1) ^ (3 * K')) + (B' + 6) * (n + 1) ^ (3 * K') := by
        dsimp only [C_sz]; ring
      have hsz_c : (npVerifierToCoCircuit p' x (cw' * (n + 1) ^ kw') (ct' * (n + 1) ^ kt') m).size ≤
          C_sz * (n + 1) ^ (3 * K') :=
        le_trans hsz (by change m + cw' * (n + 1) ^ kw' +
          1320 * (p'.length + n + cw' * (n + 1) ^ kw' + ct' * (n + 1) ^ kt' + 1) ^ 3 + 5 ≤ _; omega)
      exact le_trans hsz_c (Nat.mul_le_mul_left C_sz hpow_le)
    refine ⟨hm_n0, le_trans (by exact_mod_cast hsz_le) (hM_sz m hm_Msz)⟩
  let B : CLO25SubexpDecider L' := {
    thresh := thresh
    rootDeg := r
    prog' := p'
    cw' := cw'
    kw' := kw'
    ct' := ct'
    kt' := kt'
    refTapes := kRef
    refStates := sRef
    refuter := R
    cRef := cRef
    bRef := bRef
    progL := pL
    cwL := cwL
    kwL := kwL
    ctL := ctL
    ktL := ktL
    decides := fun x => by
      by_cases hlt : x.length < thresh
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have hge : thresh ≤ x.length := Nat.le_of_not_lt hlt
        obtain ⟨hm_n0, hDx_sz⟩ := hDx_size_m x hge
        set m := intRoot r x.length
        set Dx := npVerifierToCoCircuit p' x
          (cw' * (x.length + 1) ^ kw') (ct' * (x.length + 1) ^ kt') m
        obtain ⟨hrun, w, hcomp, hw_len, hne⟩ := hR m hm_n0 Dx hDx_sz
        have hcomp_run : R.Computes Dx.encode
            (R.run (2 ^ (cRef * m + bRef)) (R.initCfg Dx.encode)).1.outputWord :=
          ⟨2 ^ (cRef * m + bRef), hrun, rfl⟩
        have hw_eq : (R.run (2 ^ (cRef * m + bRef)) (R.initCfg Dx.encode)).1.outputWord = w :=
          R.computes_unique hcomp_run hcomp
        rw [hw_eq]
        have hbf : bruteForceNP pL (cwL * (m + 1) ^ kwL) (ctL * (m + 1) ^ ktL) w = L w := by
          apply Bool.eq_iff_iff.mpr
          rw [bruteForceNP_eq_true_iff, hVL w, hw_len]
        rw [hbf]
        have hDx_eval := npVerifierToCoCircuit_eval_eq_not_lang hV' x m w
        rw [hDx_eval] at hne
        cases hLw : L w <;> cases hL'x : L' x <;> simp [hLw, hL'x] at hne ⊢
  }
  have hsteps_ge : ∀ x : Word, thresh ≤ x.length → B.steps x ≤ subexponentialTime ε x.length := by
    intro x hx
    have hnot : ¬ (x.length < thresh) := by omega
    simp only [CLO25SubexpDecider.steps, B, hnot, ↓reduceIte]
    set n := x.length
    set m := intRoot r n
    set Dx := npVerifierToCoCircuit p' x (cw' * (n + 1) ^ kw') (ct' * (n + 1) ^ kt') m
    have hm_le_n : m ≤ n := le_trans (Nat.le_self_pow (by omega) m) (intRoot_pow_le hr1 n)
    have hDx_le : Dx.size ≤ (1320 * (4 * B') ^ 3 + B' + 7) * (n + 1) ^ (3 * K') :=
      hDx_size_n x m hm_le_n
    have h1_3K : 1 ≤ (n + 1) ^ (3 * K') := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hDx1 : Dx.size + 1 ≤ (1320 * (4 * B') ^ 3 + B' + 8) * (n + 1) ^ (3 * K') := by
      have hdist : (1320 * (4 * B') ^ 3 + B' + 8) * (n + 1) ^ (3 * K') =
          (1320 * (4 * B') ^ 3 + B' + 7) * (n + 1) ^ (3 * K') + (n + 1) ^ (3 * K') := by ring
      omega
    have henc_le : Dx.encode.length ≤ C_prep * (n + 1) ^ p_prep := by
      calc Dx.encode.length ≤ 6 * (Dx.size + 1) ^ 2 := CoCircuit.encode_length_le Dx
        _ ≤ 6 * ((1320 * (4 * B') ^ 3 + B' + 8) * (n + 1) ^ (3 * K')) ^ 2 :=
            Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hDx1 2)
        _ = C_prep * (n + 1) ^ p_prep := by
            rw [Nat.mul_pow, ← Nat.pow_mul]
            dsimp only [C_prep, p_prep]; ring
    have hbrute_le : 2 ^ (cwL * (m + 1) ^ kwL) * (ctL * (m + 1) ^ ktL + 1) ≤
        2 ^ (C_L * (m + 1) ^ dL) := by
      have hlin : ctL * (m + 1) ^ ktL + 1 ≤ 2 ^ (ctL * (m + 1) ^ ktL + 1) :=
        Nat.le_of_lt Nat.lt_two_pow_self
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hkwL : (m + 1) ^ kwL ≤ (m + 1) ^ dL :=
        Nat.pow_le_pow_right hm1 (by dsimp only [dL]; omega)
      have hktL : (m + 1) ^ ktL ≤ (m + 1) ^ dL :=
        Nat.pow_le_pow_right hm1 (by dsimp only [dL]; omega)
      have h1dL : 1 ≤ (m + 1) ^ dL := Nat.one_le_pow _ _ hm1
      calc 2 ^ (cwL * (m + 1) ^ kwL) * (ctL * (m + 1) ^ ktL + 1)
          ≤ 2 ^ (cwL * (m + 1) ^ kwL) * 2 ^ (ctL * (m + 1) ^ ktL + 1) :=
            Nat.mul_le_mul_left _ hlin
        _ = 2 ^ (cwL * (m + 1) ^ kwL + (ctL * (m + 1) ^ ktL + 1)) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ (C_L * (m + 1) ^ dL) := by
            apply Nat.pow_le_pow_right (by omega)
            have h1 : cwL * (m + 1) ^ kwL ≤ cwL * (m + 1) ^ dL := Nat.mul_le_mul_left _ hkwL
            have h2 : ctL * (m + 1) ^ ktL ≤ ctL * (m + 1) ^ dL := Nat.mul_le_mul_left _ hktL
            have hdist : C_L * (m + 1) ^ dL =
                cwL * (m + 1) ^ dL + ctL * (m + 1) ^ dL + 2 * (m + 1) ^ dL := by
              dsimp only [C_L]; ring
            omega
    have htime : C_prep * (n + 1) ^ p_prep + 2 ^ (cRef * m + bRef) + 2 ^ (C_L * (m + 1) ^ dL) ≤
        subexponentialTime ε n := hN_time n (le_trans (le_max_left _ _) hx)
    change Dx.encode.length + 2 ^ (cRef * m + bRef) +
      2 ^ (cwL * (m + 1) ^ kwL) * (ctL * (m + 1) ^ ktL + 1) ≤ subexponentialTime ε n
    omega
  refine ⟨B, hsteps_ge, fun x => ?_⟩
  by_cases hx : x.length < B.thresh
  · simp only [CLO25SubexpDecider.steps, hx, ↓reduceIte]
    have hsub1 : 1 ≤ subexponentialTime ε x.length := by
      unfold subexponentialTime
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr
        (Real.rpow_pos_of_pos (by norm_num) _)))
    omega
  · have h1 := hsteps_ge x (Nat.le_of_not_lt hx)
    omega

/-- **CLO '25 Lemma 6 Halving Recursion Invariant (`clo25_halving_recursion_invariant`):**
Given any refuter step `step : Word → Word` mapping each input `z` (`|z| ≥ 2 * N₀`) to a half-length
word `z'` (`|z'| = |z| / 2`) with `L z' = L z` (produced by invoking a polynomial-time refuter on
`D_z : CoCircuit (|z| / 2)`), iterating `step` at most `Nat.log2 x.length + 1` times preserves
`L` identically while reducing input length strictly below `2 * N₀` (when `N₀ ≥ 1`). -/
def halvingIter (N₀ : Nat) (step : Word → Word) : Nat → Word → Word
  | 0, z => z
  | fuel + 1, z => if z.length < 2 * N₀ then z else halvingIter N₀ step fuel (step z)

/-- Exact correctness and logarithmic-depth termination of `halvingIter`. -/
theorem clo25_halving_recursion_invariant {L : Word → Bool} {N₀ : Nat} (_hN₀ : 1 ≤ N₀)
    (step : Word → Word)
    (hstep : ∀ z : Word, 2 * N₀ ≤ z.length → (step z).length = z.length / 2 ∧ L (step z) = L z) :
    ∀ (fuel : Nat) (z : Word),
      L (halvingIter N₀ step fuel z) = L z ∧
      (z.length < 2 ^ fuel * (2 * N₀) → (halvingIter N₀ step fuel z).length < 2 * N₀) := by
  intro fuel
  induction fuel with
  | zero =>
      intro z
      simp only [halvingIter, Nat.pow_zero, Nat.one_mul]
      exact ⟨trivial, id⟩
  | succ k ih =>
      intro z
      simp only [halvingIter]
      split_ifs with hlt
      · exact ⟨rfl, fun _ => hlt⟩
      · have hge : 2 * N₀ ≤ z.length := Nat.le_of_not_lt hlt
        obtain ⟨hlen, hLeq⟩ := hstep z hge
        obtain ⟨ihL, ihLen⟩ := ih (step z)
        refine ⟨ihL.trans hLeq, fun hbound => ihLen ?_⟩
        rw [hlen]
        have hpow : 2 ^ (k + 1) * (2 * N₀) = 2 * (2 ^ k * (2 * N₀)) := by
          rw [Nat.pow_succ]; ring
        omega

/-! ## Section 4: CLO '25 Theorems 1.1 & 1.2 — Unconditional `IS¹₂` Self-Defeat Unprovability -/

/-- **`BMDTIME[2^(n^ε)] ⊆ coNSIZE[2^(n^δ)]` (`bmdtime_subexp_implies_inCoNSIZE`):**
Any language decided by a `BinaryMachine.Program` in `subexponentialTime ε n` steps (`0 < ε < δ`)
belongs to `InCoNSIZEReal (fun n => 2^(n^δ)) L` (via `detProgramToCoCircuit`), and hence
unconditionally admits NO `CoCircuit` refuter against `coNSIZE[2^(n^δ)]`. -/
theorem bmdtime_subexp_implies_inCoNSIZE {L : Word → Bool} {ε δ : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hBM : BMDTIME (subexponentialTime ε) L) :
    InCoNSIZEReal (fun n => (2 : ℝ) ^ ((n : ℝ) ^ δ)) L ∧ ¬ HasExpCoCircuitRefuter L δ := by
  rcases hBM with ⟨p, hp⟩
  have hε0 : 0 ≤ ε := le_of_lt hε
  let C_eff : Nat := 1320 * (p.length + 3) ^ 3 + 5
  let K : ℝ := ((C_eff + 4 : Nat) : ℝ)
  obtain ⟨N₁, hN₁⟩ := rpow_dominates_smaller_rpow hε0 hεδ K
  obtain ⟨N₂, hN₂⟩ := poly_le_two_pow_rpow 1 1 hε
  let N₀ : Nat := max (max N₁ N₂) 2
  have hIn : InCoNSIZEReal (fun n => (2 : ℝ) ^ ((n : ℝ) ^ δ)) L := by
    refine ⟨N₀, fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_ge2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    let T := subexponentialTime ε n
    let D := detProgramToCoCircuit p n T
    refine ⟨D, ?_, fun w hw => ?_⟩
    · have hsz := detProgramToCoCircuit_size_le p n T
      have hT_le : (T : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) + 1 := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ ε) := Real.rpow_pos_of_pos (by norm_num) _
        exact le_of_lt (Nat.ceil_lt_add_one (le_of_lt hpos))
      have hn_le_2 : ((n + 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
        simpa using hN₂ n hn2
      have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) :=
        Real.one_le_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg n) ε)
      have hbase : ((p.length + n + T + 1 : Nat) : ℝ) ≤
          ((p.length + 3 : Nat) : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
        push_cast
        have hp_le : (p.length : ℝ) ≤ (p.length : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ε) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) h2_ge1
        push_cast at hn_le_2
        linarith
      have hcube : ((p.length + n + T + 1 : Nat) : ℝ) ^ 3 ≤
          ((p.length + 3 : Nat) : ℝ) ^ 3 * ((2 : ℝ) ^ ((n : ℝ) ^ ε)) ^ 3 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hbase 3
      have hD_real : (D.size : ℝ) ≤
          (C_eff : ℝ) * ((2 : ℝ) ^ ((n : ℝ) ^ ε)) ^ 3 := by
        have hsz_r : (D.size : ℝ) ≤
            (n : ℝ) + 1320 * ((p.length + n + T + 1 : Nat) : ℝ) ^ 3 + 4 := by
          exact_mod_cast hsz
        have hcube_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ ((n : ℝ) ^ ε)) ^ 3 := one_le_pow₀ h2_ge1
        have hn_le_cube : (n : ℝ) ≤ ((2 : ℝ) ^ ((n : ℝ) ^ ε)) ^ 3 := by
          have : (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) := by push_cast at hn_le_2; linarith
          calc (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) := this
            _ = (2 : ℝ) ^ ((n : ℝ) ^ ε) * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) * ((2 : ℝ) ^ ((n : ℝ) ^ ε)) ^ 2 :=
                mul_le_mul_of_nonneg_left (one_le_pow₀ h2_ge1) (by positivity)
            _ = ((2 : ℝ) ^ ((n : ℝ) ^ ε)) ^ 3 := by ring
        have hCeff_eq : (C_eff : ℝ) = 1320 * ((p.length + 3 : Nat) : ℝ) ^ 3 + 5 := by
          dsimp only [C_eff]; push_cast; ring
        rw [hCeff_eq]
        nlinarith
      have hC_le_pow : (C_eff : ℝ) ≤ (2 : ℝ) ^ (C_eff : ℝ) := by
        have hnat : C_eff ≤ 2 ^ C_eff := Nat.le_of_lt Nat.lt_two_pow_self
        have hr : (C_eff : ℝ) ≤ ((2 ^ C_eff : Nat) : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hr
      have hcube_eq : ((2 : ℝ) ^ ((n : ℝ) ^ ε)) ^ 3 = (2 : ℝ) ^ (3 * (n : ℝ) ^ ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hprod_le : (C_eff : ℝ) * ((2 : ℝ) ^ ((n : ℝ) ^ ε)) ^ 3 ≤
          (2 : ℝ) ^ ((C_eff : ℝ) + 3 * (n : ℝ) ^ ε) := by
        rw [hcube_eq, Real.rpow_add (by norm_num)]
        exact mul_le_mul_of_nonneg_right hC_le_pow (by positivity)
      have hn_eps_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ε :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hε0
      have hexp_le : (C_eff : ℝ) + 3 * (n : ℝ) ^ ε ≤ (n : ℝ) ^ δ := by
        have h1 : (C_eff : ℝ) + 3 * (n : ℝ) ^ ε ≤ K * (n : ℝ) ^ ε := by
          dsimp only [K]; push_cast
          nlinarith
        exact le_trans h1 (hN₁ n hn1)
      exact le_trans (le_trans hD_real hprod_le)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
    · apply Bool.eq_iff_iff.mpr
      rw [detProgramToCoCircuit_eval p n T hw]
      have hpw : BinaryMachine.evaluate p w T = some (L w) := by
        simpa [T, hw] using hp w
      rw [hpw]
      cases L w <;> simp
  refine ⟨hIn, fun hRef => ?_⟩
  rcases hRef with ⟨c, b, k, s, n₀, R, hR⟩
  rcases hIn with ⟨n₁, hD⟩
  let n := max n₀ n₁
  obtain ⟨D, hsz, hev⟩ := hD n (le_max_right _ _)
  obtain ⟨_, w, _, hw_len, hne⟩ := hR n (le_max_left _ _) D hsz
  exact hne (hev w hw_len)

/-! ### Section 4A: `BMPolyTimeFn` Bit Extraction (`bmPolyTimeFn_nthBit_inP`) -/

/-- Exact bridge from a single-bit `BinaryMachine` transducer `evalTransducer p x fuel = some [b]`
to standard `BinaryMachine.evaluate p x fuel = some b`. -/
theorem evaluate_eq_of_evalTransducer_singleton {p : BinaryMachine.Program} {x : Word}
    {fuel : Nat} {b : Bool} (h : evalTransducer p x fuel = some [b]) :
    BinaryMachine.evaluate p x fuel = some b := by
  unfold evalTransducer haltWordOutput isHaltConfig at h
  set final := (BinaryMachine.boundedRun p fuel (BinaryMachine.initial x)).1
  cases hl : BinaryMachine.lookup p final.1 final.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      simp only [hl] at h
      by_cases ho : ins.2 = 0
      · simp only [ho, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        unfold BinaryMachine.evaluate BinaryMachine.haltOutput
        change ((BinaryMachine.lookup p final.1 final.2.2.1).bind fun ins =>
          if ins.2 = 0 then final.2.2.1 else none) = some b
        rw [hl]
        simp only [Option.bind_some, ho, ↓reduceIte]
        unfold tapeWord at h
        cases hh : final.2.2.1 with
        | none => rw [hh] at h; cases h
        | some b' =>
            rw [hh] at h
            injection h with hEq
            subst hEq
            rfl
      · simp [ho] at h

/-- **Bit Extraction in `SATCertificate.InP` (`bmPolyTimeFn_nthBit_inP`):**
For every `BMPolyTimeFn` transducer `f : Word → Word`, the binary language deciding bit `i` of
`f u` on input `pairWord u (List.replicate i true)` belongs to `SATCertificate.InP`. -/
theorem bmPolyTimeFn_nthBit_inP {f : Word → Word} (hf : BMPolyTimeFn f) :
    SATCertificate.InP (fun z : Word => (f (fstWord z)).getD (sndWord z).length false) := by
  have hfc : CorePolyTimeFn f := (corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf
  rcases hfc with ⟨wf⟩
  have hlen_f : ∀ u : Word, (f u).length ≤ wf.toPolyWitness.coeff * (u.length + 1) ^ wf.toPolyWitness.deg := by
    intro u
    obtain ⟨r, hr⟩ := wf.toPolyWitness.spec u
    exact le_trans (evalExpr_length_le hr) (Nat.sub_le _ _)
  have hinit : CorePolyTimeFn (fun z => f (fstWord z)) := core_comp ⟨wf⟩ core_fst
  have hstep : CorePolyTimeFn (fun p => (fstWord (sndWord p)).tail) :=
    core_tailW_of (core_fst_of core_snd)
  have hdrop : CorePolyTimeFn
      (fun z => (sndWord z).foldl (fun a _ => a.tail) (f (fstWord z))) :=
    core_loopBits_bounded core_snd hinit hstep
      (fun z acc => acc.length ≤ (f (fstWord z)).length)
      wf.toPolyWitness.coeff wf.toPolyWitness.deg
      (fun _ => Nat.le_refl _)
      (fun z _ acc hacc => ⟨le_trans hacc (le_trans (hlen_f (fstWord z))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right (fstWord_length_le z) 1) _))),
        le_trans (by simp) hacc⟩)
  have hfold_eq : ∀ (xs acc : Word), xs.foldl (fun a _ => a.tail) acc = acc.drop xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons _ xs ih =>
        intro acc
        rw [List.foldl_cons, ih, List.length_cons]
        cases acc with
        | nil => simp
        | cons _ tl => simp [List.drop_succ_cons]
  have hbit_core : CorePolyTimeFn
      (fun z => [(f (fstWord z)).getD (sndWord z).length false]) := by
    have hite := core_ite (core_isNil_of hdrop) (core_const [false]) (core_comp core_headBit hdrop)
    refine CorePolyTimeFn.of_eq hite fun z => ?_
    rw [hfold_eq (sndWord z) (f (fstWord z))]
    set d := (f (fstWord z)).drop (sndWord z).length
    have hget : (f (fstWord z)).getD (sndWord z).length false = d.headD false := by
      simp only [d, List.getD_eq_getElem?_getD, List.headD_eq_head?, List.head?_drop]
    rw [hget]
    cases d with
    | nil => simp
    | cons b tl => simp
  have hbit_bm : BMPolyTimeFn (fun z => [(f (fstWord z)).getD (sndWord z).length false]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp hbit_core
  rcases hbit_bm with ⟨wb⟩
  refine ⟨wb.prog, wb.coeff, wb.deg, fun z => ?_⟩
  exact evaluate_eq_of_evalTransducer_singleton (wb.spec z)

/-! ### Section 4B: Template-Encoded `CoCircuit`s, Truth-Table Circuits & Unconditional Self-Defeat -/

/-- A single bit position in a circuit-encoding template parameterized by an `n`-bit input `x`:
either constant `false`/`true`, input bit `x[i]`, or negated input bit `!x[i]`. -/
inductive TemplateBit : Type
  | constFalse
  | constTrue
  | varPos (i : Nat)
  | varNeg (i : Nat)
  deriving DecidableEq, Repr

/-- Evaluate a `TemplateBit` on input word `x`. -/
def evalTemplateBit (x : Word) : TemplateBit → Bool
  | .constFalse => false
  | .constTrue => true
  | .varPos i => x.getD i false
  | .varNeg i => !(x.getD i false)

/-- Evaluate a template word `List TemplateBit` on input word `x`. -/
def evalTemplateWord (ts : List TemplateBit) (x : Word) : Word :=
  ts.map (evalTemplateBit x)

/-- Convert a fixed constant word `w` into a `List TemplateBit`. -/
def constTemplate (w : Word) : List TemplateBit :=
  w.map fun b => if b then .constTrue else .constFalse

/-- Evaluating `constTemplate w` on any `x` returns `w` verbatim. -/
@[simp] theorem evalTemplateWord_constTemplate (w x : Word) :
    evalTemplateWord (constTemplate w) x = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b
      · change false :: evalTemplateWord (constTemplate bs) x = false :: bs; rw [ih]
      · change true :: evalTemplateWord (constTemplate bs) x = true :: bs; rw [ih]

/-- Build the `x`-parameterized `CoCircuit m` for `SATCertificate.tableauDAG p [] (n + w) T`
where input bits `x_0, ..., x_{n-1}` appear ONLY as the `n` constant-or-negated gates
`.and fWire tWire` (`false`) / `.or fWire tWire` (`true`) right after the 3-gate preamble, so
that EVERY gate after index `3 + n` is completely independent of `x`! -/
private def templateInputGate (m w : Nat) (b : Bool) : DMOp :=
  let fWire := m + w + 2
  let tWire := m + w + 3
  if b then .or fWire tWire else .and fWire tWire

/-- Wire index mapping for the template layout:
- `0 .. m - 1`: dummy primary inputs
- `m .. m + w - 1`: witness inputs `z`
- `m + w`: anchor bit `a`
- `m + w + 1 .. m + w + 3`: preamble `[!a, false, true]`
- `m + w + 4 .. m + w + 4 + n - 1`: `n` hardcoded input bits `x_0 .. x_{n-1}`
- `m + w + 4 + n ..`: DAG gates of `tableauDAG p [] (n + w) T`. -/
def tmplWireIdx (m n w u : Nat) : Nat :=
  if u < n then m + w + 4 + u
  else if u < n + w then m + (u - n)
  else m + w + 4 + n + (u - (n + w))

/-- Compile a `BGate` from `tableauDAG p [] (n + w) T` into a `DMOp` in the template layout. -/
def bGateToTmplDMOp (m n w : Nat) (g : SATCertificate.BGate) : DMOp :=
  let fWire := m + w + 2
  let tWire := m + w + 3
  match g.1 with
  | 0 => .and fWire fWire
  | 1 => .or tWire tWire
  | 2 => .not (tmplWireIdx m n w g.2.1)
  | _ => .and (tmplWireIdx m n w g.2.1) (tmplWireIdx m n w g.2.2)

/-- Evaluation correspondence for the template-compiled DAG gates. -/
private theorem evalDMGates_tmplDAG (m n w : Nat) (y x z : Word) (b : Bool)
    (hy : y.length = m) (hx : x.length = n) (hz : z.length = w) :
    ∀ (gs : List SATCertificate.BGate),
      let base := y ++ z ++ [b, !b, false, true] ++ x
      let res := evalDMGates (gs.reverse.map (bGateToTmplDMOp m n w)) base
      res.length = m + w + 4 + n + gs.length ∧
      res.getD (m + w + 2) false = false ∧
      res.getD (m + w + 3) false = true ∧
      (∀ u : Nat, u < n + w + gs.length →
        res.getD (tmplWireIdx m n w u) false =
          SATCertificate.wireVal (SATCertificate.evalDAG (x ++ z) gs) u) := by
  intro gs
  induction gs with
  | nil =>
      have hlen : (y ++ z ++ [b, !b, false, true] ++ x).length = m + w + 4 + n := by
        simp [hy, hx, hz]; omega
      refine ⟨by simpa [evalDMGates] using hlen, ?_, ?_, ?_⟩
      · have hidx : m + w + 2 = (y ++ z).length + 2 := by simp [hy, hz]
        have hlt : m + w + 2 < (y ++ z ++ [b, !b, false, true]).length := by simp [hy, hz]; omega
        rw [List.reverse_nil, List.map_nil, evalDMGates, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt, hidx,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        rfl
      · have hidx : m + w + 3 = (y ++ z).length + 3 := by simp [hy, hz]
        have hlt : m + w + 3 < (y ++ z ++ [b, !b, false, true]).length := by simp [hy, hz]; omega
        rw [List.reverse_nil, List.map_nil, evalDMGates, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt, hidx,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        rfl
      · intro u hu
        simp only [List.length_nil, Nat.add_zero] at hu
        simp only [List.reverse_nil, List.map_nil, evalDMGates, SATCertificate.evalDAG,
          SATCertificate.wireVal]
        by_cases hun : u < n
        · have hidx : tmplWireIdx m n w u = (y ++ z ++ [b, !b, false, true]).length + u := by
            simp [tmplWireIdx, hun, hy, hz]; omega
          rw [hidx, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.getElem?_append_left (by omega : u < x.length)]
        · have hnw : u < n + w := hu
          have hidx : tmplWireIdx m n w u = m + (u - n) := by
            simp [tmplWireIdx, hun, hnw]
          rw [hidx, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hy, hz]; omega),
            List.getElem?_append_left (by simp [hy, hz]; omega),
            List.getElem?_append_right (by omega : y.length ≤ m + (u - n)), hy,
            Nat.add_sub_cancel_left, List.getElem?_append_right (by omega : x.length ≤ u), hx]
  | cons g gs ih =>
      rcases ih with ⟨hlen_ih, hf_ih, ht_ih, hwire_ih⟩
      set base := y ++ z ++ [b, !b, false, true] ++ x
      set prev := evalDMGates (gs.reverse.map (bGateToTmplDMOp m n w)) base
      set cur := evalDMGates ((g :: gs).reverse.map (bGateToTmplDMOp m n w)) base
      have hcur_eq : cur = prev ++ [evalDMOp prev (bGateToTmplDMOp m n w g)] := by
        simp only [cur, List.reverse_cons, List.map_append, List.map_singleton,
          evalDMGates_append, evalDMGates, prev]
      have hlen_cur : cur.length = m + w + 4 + n + (g :: gs).length := by
        rw [hcur_eq, List.length_append, List.length_cons, List.length_nil, hlen_ih,
          List.length_cons]
        omega
      have hf_cur : cur.getD (m + w + 2) false = false := by
        rw [hcur_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        simpa [List.getD_eq_getElem?_getD] using hf_ih
      have ht_cur : cur.getD (m + w + 3) false = true := by
        rw [hcur_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        simpa [List.getD_eq_getElem?_getD] using ht_ih
      refine ⟨hlen_cur, hf_cur, ht_cur, fun u hu => ?_⟩
      have hevLen : (SATCertificate.evalDAG (x ++ z) gs).length = n + w + gs.length := by
        have haux : ∀ (ds : List SATCertificate.BGate),
            (SATCertificate.evalDAG (x ++ z) ds).length = (x ++ z).length + ds.length := by
          intro ds; induction ds with
          | nil => simp [SATCertificate.evalDAG]
          | cons d ds' ih' =>
              simp only [SATCertificate.evalDAG, List.length_append, List.length_cons,
                List.length_nil, ih']; omega
        rw [haux, List.length_append, hx, hz]
      by_cases hlt : u < n + w + gs.length
      · have hidx_lt : tmplWireIdx m n w u < prev.length := by
          unfold tmplWireIdx; split_ifs <;> omega
        change cur.getD (tmplWireIdx m n w u) false = _
        rw [hcur_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_lt]
        have hprev_eq := hwire_ih u hlt
        simp only [List.getD_eq_getElem?_getD] at hprev_eq
        rw [hprev_eq]
        have hu_dag : u < (SATCertificate.evalDAG (x ++ z) gs).length := by omega
        simp only [SATCertificate.evalDAG, SATCertificate.wireVal,
          List.getElem?_append_left hu_dag]
      · have hueq : u = n + w + gs.length := by simp only [List.length_cons] at hu; omega
        subst hueq
        have hidx_eq : tmplWireIdx m n w (n + w + gs.length) = prev.length := by
          unfold tmplWireIdx
          have h1 : ¬ (n + w + gs.length < n) := by omega
          have h2 : ¬ (n + w + gs.length < n + w) := by omega
          simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, hlen_ih]
        change cur.getD (tmplWireIdx m n w (n + w + gs.length)) false = _
        rw [hcur_eq, hidx_eq, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        rw [SATCertificate.evalDAG, SATCertificate.wireVal, ← hevLen,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        rcases g with ⟨op, u1, u2⟩
        cases op with
        | zero => simp only [bGateToTmplDMOp, evalDMOp, hf_ih, Bool.and_self, SATCertificate.evalGate]
        | succ op1 =>
            cases op1 with
            | zero =>
                simp only [bGateToTmplDMOp, evalDMOp, ht_ih, Bool.or_self, SATCertificate.evalGate]
            | succ op2 =>
                have hget : ∀ v : Nat, prev.getD (tmplWireIdx m n w v) false =
                    SATCertificate.wireVal (SATCertificate.evalDAG (x ++ z) gs) v := by
                  intro v
                  by_cases hv : v < n + w + gs.length
                  · exact hwire_ih v hv
                  · have h1 : prev.length ≤ tmplWireIdx m n w v := by
                      unfold tmplWireIdx; split_ifs <;> omega
                    have h2 : (SATCertificate.evalDAG (x ++ z) gs).length ≤ v := by omega
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1,
                      SATCertificate.wireVal, List.getElem?_eq_none h2, Option.getD_none]
                cases op2 with
                | zero =>
                    simp only [bGateToTmplDMOp, evalDMOp, SATCertificate.evalGate, hget u1]
                | succ _ =>
                    simp only [bGateToTmplDMOp, evalDMOp, SATCertificate.evalGate, hget u1, hget u2]

/-- Topological validity of template-compiled DAG gates. -/
private theorem wfDAG_tmpl_valid (m n w : Nat) :
    ∀ (gs : List SATCertificate.BGate), SATCertificate.wfDAG (n + w) gs →
      ∀ (j : Nat) (hj : j < gs.length),
        (bGateToTmplDMOp m n w (gs.reverse[j]'(by simpa using hj))).valid
          (m + (w + 1) + (3 + n + j)) = true
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | g :: gs, ⟨hwf_gs, hwf_g⟩, j, hj => by
      simp only [List.reverse_cons]
      by_cases hlt : j < gs.length
      · rw [List.getElem_append_left (by simpa using hlt)]
        exact wfDAG_tmpl_valid m n w gs hwf_gs j hlt
      · have hjeq : j = gs.length := by simp only [List.length_cons] at hj; omega
        subst hjeq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_reverse, Nat.sub_self, List.getElem_singleton]
        have hlt_wire : ∀ u : Nat, u < n + w + gs.length →
            tmplWireIdx m n w u < m + (w + 1) + (3 + n + gs.length) := by
          intro u hu; unfold tmplWireIdx; split_ifs <;> omega
        rcases g with ⟨op, u1, u2⟩
        cases op with
        | zero => simp only [bGateToTmplDMOp, DMOp.valid, decide_eq_true_eq]; omega
        | succ op1 =>
            cases op1 with
            | zero => simp only [bGateToTmplDMOp, DMOp.valid, decide_eq_true_eq]; omega
            | succ op2 =>
                cases op2 with
                | zero =>
                    simp only [bGateToTmplDMOp, DMOp.valid, decide_eq_true_eq]
                    exact hlt_wire u1 hwf_g
                | succ _ =>
                    simp only [bGateToTmplDMOp, DMOp.valid, decide_eq_true_eq]
                    exact ⟨hlt_wire u1 hwf_g.1, hlt_wire u2 hwf_g.2⟩

/-- Evaluation of the `n` template input gates appends `x` verbatim onto `base`! -/
private theorem evalDMGates_templateInputs (m w : Nat) (x : Word) (base : Word)
    (hf : base.getD (m + w + 2) false = false) (ht : base.getD (m + w + 3) false = true)
    (hlen : m + w + 4 ≤ base.length) :
    evalDMGates (x.map (templateInputGate m w)) base = base ++ x := by
  induction x generalizing base with
  | nil => simp [evalDMGates]
  | cons b xs ih =>
      have hbit : evalDMOp base (templateInputGate m w b) = b := by
        cases b
        · simp only [templateInputGate, Bool.false_eq_true, ↓reduceIte, evalDMOp, hf, ht,
            Bool.false_and]
        · simp only [templateInputGate, ↓reduceIte, evalDMOp, hf, ht, Bool.false_or]
      simp only [List.map_cons, evalDMGates, hbit]
      rw [ih (base ++ [b])
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
            simpa [List.getD_eq_getElem?_getD] using hf)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
            simpa [List.getD_eq_getElem?_getD] using ht)
        (by simp; omega)]
      simp [List.append_assoc]

/-- **Template-Compiled `CoCircuit m` (`tmplCoCircuit`):**
Given `p : BinaryMachine.Program`, input length `n`, witness length `w`, time `T`, target length
`m`, and `x : Word` with `x.length = n`, builds a `CoCircuit m` whose encoding depends on `x`
ONLY through `2 * n` template bits (`[varPos i, varNeg i]`). -/
def tmplCoCircuit (p : BinaryMachine.Program) (n w T m : Nat) (x : Word) (hx : x.length = n) :
    CoCircuit m :=
  let dag := SATCertificate.tableauDAG p [] (n + w) T
  have hspec := SATCertificate.tableauDAG_spec p [] (n + w) T
  { witnesses := w + 1
    circuit := {
      inputs := m + (w + 1)
      gates := constPreambleGates (m + w) ++
        x.map (templateInputGate m w) ++
        dag.1.reverse.map (bGateToTmplDMOp m n w) ++
        [DMOp.not (tmplWireIdx m n w dag.2)]
      output := m + (w + 1) + (3 + n + dag.1.length)
    }
    wf := by
      have hlen : (constPreambleGates (m + w) ++ x.map (templateInputGate m w) ++
          dag.1.reverse.map (bGateToTmplDMOp m n w) ++
          [DMOp.not (tmplWireIdx m n w dag.2)]).length = 3 + n + dag.1.length + 1 := by
        simp [constPreambleGates, hx]; omega
      refine ⟨by dsimp only; rw [hlen]; omega, fun j hj => ?_⟩
      rw [hlen] at hj
      dsimp only
      by_cases h3 : j < 3
      · rw [List.getElem_append_left (by simp [constPreambleGates, hx]; omega),
          List.getElem_append_left (by simp [constPreambleGates, hx]; omega),
          List.getElem_append_left (by simp [constPreambleGates]; omega)]
        interval_cases j
        · simp [constPreambleGates, DMOp.valid]
        · simp [constPreambleGates, DMOp.valid]
        · simp [constPreambleGates, DMOp.valid]; omega
      · by_cases hx_j : j < 3 + n
        · rw [List.getElem_append_left (by simp [constPreambleGates, hx]; omega),
            List.getElem_append_left (by simp [constPreambleGates, hx]; omega),
            List.getElem_append_right (by simp [constPreambleGates]; omega)]
          simp only [constPreambleGates, List.length_cons, List.length_nil, List.getElem_map]
          have hsub : j - (0 + 1 + 1 + 1) < x.length := by omega
          cases x[j - (0 + 1 + 1 + 1)] <;> simp [templateInputGate, DMOp.valid] <;> omega
        · by_cases hmid : j < 3 + n + dag.1.length
          · rw [List.getElem_append_left (by simp [constPreambleGates, hx]; omega),
              List.getElem_append_right (by simp [constPreambleGates, hx]; omega)]
            simp only [constPreambleGates, List.length_append, List.length_cons, List.length_nil,
              List.length_map, hx, List.getElem_map]
            have hsub : j - (0 + 1 + 1 + 1 + n) < dag.1.length := by omega
            have hv := wfDAG_tmpl_valid m n w dag.1 hspec.1 (j - (0 + 1 + 1 + 1 + n)) hsub
            have heq : 3 + n + (j - (0 + 1 + 1 + 1 + n)) = j := by omega
            rw [heq] at hv
            exact hv
          · have hjeq : j = 3 + n + dag.1.length := by omega
            subst hjeq
            have hpre_len : (constPreambleGates (m + w) ++ x.map (templateInputGate m w) ++
                dag.1.reverse.map (bGateToTmplDMOp m n w)).length = 3 + n + dag.1.length := by
              simp [constPreambleGates, hx]; omega
            rw [List.getElem_append_right (by omega)]
            simp only [hpre_len, Nat.sub_self, List.getElem_singleton, DMOp.valid,
              decide_eq_true_eq]
            have hout_lt : dag.2 < n + w + dag.1.length := hspec.2.1
            unfold tmplWireIdx; split_ifs <;> omega
    inputs_eq := rfl }

/-- Exact evaluation of `tmplCoCircuit`: for every `y : Word`, accepts iff no `w`-bit witness `z`
satisfies `BinaryMachine.evaluate p (x ++ z) T = some true`. -/
theorem tmplCoCircuit_eval (p : BinaryMachine.Program) (n w T m : Nat) (x : Word)
    (hx : x.length = n) (y : Word) :
    (tmplCoCircuit p n w T m x hx).eval y = true ↔
      ¬ ∃ z : Word, z.length = w ∧ BinaryMachine.evaluate p (x ++ z) T = some true := by
  have hspec := (SATCertificate.tableauDAG_spec p [] (n + w) T).2.2.2
  rw [CoCircuit.eval_eq_true_iff]
  have hcirc : ∀ (z' : Word) (hz' : z'.length = w + 1),
      (tmplCoCircuit p n w T m x hx).circuit.eval (padWord m y ++ z') =
        !(SATCertificate.wireVal
          (SATCertificate.evalDAG (x ++ z'.take w) (SATCertificate.tableauDAG p [] (n + w) T).1)
          (SATCertificate.tableauDAG p [] (n + w) T).2) := by
    intro z' hz'
    have hsplit : z' = z'.take w ++ [z'[w]'(by omega)] := by
      apply List.ext_getElem
      · simp [hz']
      · intro i hi _
        by_cases hlt : i < w
        · rw [List.getElem_append_left (by simp [hz']; omega), List.getElem_take]
        · have hieq : i = w := by omega
          subst hieq
          rw [List.getElem_append_right (by simp [hz'])]
          simp [hz']
    set z := z'.take w
    set b := z'[w]'(by omega)
    have hz_len : z.length = w := by simp [z, hz']
    have hy_len : (padWord m y).length = m := padWord_length m y
    have hinp_len : (padWord m y ++ z').length = m + (w + 1) := by simp [hy_len, hz']
    simp only [DMCircuit.eval, tmplCoCircuit, padWord_of_length hinp_len]
    rw [evalDMGates_append, evalDMGates_append, evalDMGates_append]
    have hpre_len : (padWord m y ++ z').length = (m + w) + 1 := by omega
    rw [evalDMGates_constPreamble_exact (padWord m y ++ z') (m + w) hpre_len]
    have hget_b : (padWord m y ++ z').getD (m + w) false = b := by
      rw [hsplit, List.getD_eq_getElem?_getD, ← List.append_assoc,
        List.getElem?_append_right (by simp [hy_len, hz_len])]
      simp [hy_len, hz_len]
    rw [hget_b, hsplit]
    have hbase : padWord m y ++ (z ++ [b]) ++ [!b, false, true] =
        padWord m y ++ z ++ [b, !b, false, true] := by simp [List.append_assoc]
    rw [hbase]
    have hbase_f : (padWord m y ++ z ++ [b, !b, false, true]).getD (m + w + 2) false = false := by
      have hidx : m + w + 2 = (padWord m y ++ z).length + 2 := by simp [hy_len, hz_len]
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; rfl
    have hbase_t : (padWord m y ++ z ++ [b, !b, false, true]).getD (m + w + 3) false = true := by
      have hidx : m + w + 3 = (padWord m y ++ z).length + 3 := by simp [hy_len, hz_len]
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; rfl
    rw [evalDMGates_templateInputs m w x _ hbase_f hbase_t (by simp [hy_len, hz_len]; omega)]
    obtain ⟨hlen_res, _, _, hwire_res⟩ :=
      evalDMGates_tmplDAG m n w (padWord m y) x z b hy_len hx hz_len
        (SATCertificate.tableauDAG p [] (n + w) T).1
    have hlen_eq : m + (w + 1) + (3 + n + (SATCertificate.tableauDAG p [] (n + w) T).1.length) =
        (evalDMGates ((SATCertificate.tableauDAG p [] (n + w) T).1.reverse.map
          (bGateToTmplDMOp m n w)) (padWord m y ++ z ++ [b, !b, false, true] ++ x)).length := by
      omega
    rw [hlen_eq, evalDMGates_singleton_last, evalDMOp,
      hwire_res _ (SATCertificate.tableauDAG_spec p [] (n + w) T).2.1]
  constructor
  · rintro hall ⟨z, hz, hev⟩
    have hz' : (z ++ [false]).length = w + 1 := by simp [hz]
    have h1 := hall (z ++ [false]) hz'
    rw [hcirc (z ++ [false]) hz'] at h1
    have htake : (z ++ [false]).take w = z := by
      rw [List.take_append_of_le_length (Nat.le_of_eq hz.symm),
        List.take_of_length_le (Nat.le_of_eq hz)]
    rw [htake] at h1
    have hxz : (x ++ z).length = n + w := by simp [hx, hz]
    have hwire : SATCertificate.wireVal
        (SATCertificate.evalDAG (x ++ z) (SATCertificate.tableauDAG p [] (n + w) T).1)
        (SATCertificate.tableauDAG p [] (n + w) T).2 = true :=
      (hspec (x ++ z) hxz).mpr (by simpa using hev)
    rw [hwire] at h1
    exact Bool.noConfusion h1
  · intro hno z' hz'
    have hz'len : z'.length = w + 1 := hz'
    rw [hcirc z' hz'len]
    cases hval : SATCertificate.wireVal
        (SATCertificate.evalDAG (x ++ z'.take w) (SATCertificate.tableauDAG p [] (n + w) T).1)
        (SATCertificate.tableauDAG p [] (n + w) T).2
    · rfl
    · have htake_len : (z'.take w).length = w := by simp [hz'len]
      have hxz : (x ++ z'.take w).length = n + w := by simp [hx, htake_len]
      have hev := (hspec (x ++ z'.take w) hxz).mp hval
      simp only [List.nil_append] at hev
      exact (hno ⟨z'.take w, htake_len, hev⟩).elim

/-- Explicit cubic size upper bound on `tmplCoCircuit p n w T m x hx`. -/
theorem tmplCoCircuit_size_le (p : BinaryMachine.Program) (n w T m : Nat) (x : Word)
    (hx : x.length = n) :
    (tmplCoCircuit p n w T m x hx).size ≤
      m + n + w + 1320 * (p.length + n + w + T + 1) ^ 3 + 5 := by
  have hlen := (SATCertificate.tableauDAG_spec p [] (n + w) T).2.2.1
  simp only [List.length_nil, Nat.add_zero] at hlen
  simp only [tmplCoCircuit, CoCircuit.size, constPreambleGates, List.length_append,
    List.length_cons, List.length_nil, List.length_map, List.length_reverse, hx]
  have hre : p.length + (n + w) + T + 1 = p.length + n + w + T + 1 := by omega
  rw [hre] at hlen
  omega

/-- Template encoding of `(tmplCoCircuit p n w T m x hx).encode ++ [true]`, independent of `x`! -/
def tmplCoCircuitEncodeTemplate (p : BinaryMachine.Program) (n w T m : Nat) : List TemplateBit :=
  let dag := SATCertificate.tableauDAG p [] (n + w) T
  let fWire := m + w + 2
  let tWire := m + w + 3
  let wireTail := constTemplate (encodeNat fWire ++ encodeNat tWire)
  let inpTemplates : List TemplateBit :=
    (List.range n).flatMap fun i => [.varPos i, .varNeg i] ++ wireTail
  constTemplate (List.replicate m true ++ [false] ++ encodeNat (w + 1) ++
      encodeNat (3 + n + dag.1.length + 1) ++ encodeDMGates (constPreambleGates (m + w))) ++
    inpTemplates ++
    constTemplate (encodeDMGates (dag.1.reverse.map (bGateToTmplDMOp m n w)) ++
      encodeDMOp (DMOp.not (tmplWireIdx m n w dag.2)) ++
      encodeNat (m + (w + 1) + (3 + n + dag.1.length)) ++ [true])

/-- Exact template encoding identity: `evalTemplateWord (tmplCoCircuitEncodeTemplate ...) x`
equals `(tmplCoCircuit p n w T m x hx).encode ++ [true]` for EVERY `x` of length `n`! -/
theorem evalTemplateWord_tmplCoCircuitEncode (p : BinaryMachine.Program) (n w T m : Nat)
    (x : Word) (hx : x.length = n) :
    evalTemplateWord (tmplCoCircuitEncodeTemplate p n w T m) x =
      (tmplCoCircuit p n w T m x hx).encode ++ [true] := by
  have hflat_map : ∀ {α : Type} (l : List α) (f : α → List TemplateBit),
      evalTemplateWord (l.flatMap f) x = l.flatMap (fun a => evalTemplateWord (f a) x) := by
    intro α l f
    induction l with
    | nil => rfl
    | cons a l ih =>
        simp only [List.flatMap_cons, evalTemplateWord, List.map_append] at ih ⊢
        rw [ih]
  have happ : ∀ (ts₁ ts₂ : List TemplateBit),
      evalTemplateWord (ts₁ ++ ts₂) x = evalTemplateWord ts₁ x ++ evalTemplateWord ts₂ x := by
    intro ts₁ ts₂; simp [evalTemplateWord]
  have hinp : evalTemplateWord
      ((List.range n).flatMap fun i =>
        [.varPos i, .varNeg i] ++ constTemplate (encodeNat (m + w + 2) ++ encodeNat (m + w + 3))) x =
      encodeDMGates (x.map (templateInputGate m w)) := by
    rw [hflat_map]
    have hrange : (List.range n).flatMap (fun i =>
        evalTemplateWord ([.varPos i, .varNeg i] ++
          constTemplate (encodeNat (m + w + 2) ++ encodeNat (m + w + 3))) x) =
        (List.range x.length).flatMap (fun i =>
          encodeDMOp (templateInputGate m w (x.getD i false))) := by
      rw [hx]
      congr 1
      funext i
      rw [happ, evalTemplateWord_constTemplate]
      simp only [evalTemplateWord, List.map_cons, List.map_nil, evalTemplateBit]
      cases x.getD i false <;> simp [templateInputGate, encodeDMOp]
    rw [hrange]
    have hlist : ∀ (l : Word),
        (List.range l.length).flatMap (fun i => encodeDMOp (templateInputGate m w (l.getD i false))) =
        encodeDMGates (l.map (templateInputGate m w)) := by
      intro l
      have h1 : (List.range l.length).map (fun i => l.getD i false) = l := by
        apply List.ext_getElem
        · simp
        · intro i hi _
          have hi' : i < l.length := by simpa using hi
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      unfold encodeDMGates
      conv_rhs => rw [← h1]
      rw [List.map_map, List.flatMap_map]
      rfl
    exact hlist x
  unfold tmplCoCircuitEncodeTemplate
  rw [happ, happ, evalTemplateWord_constTemplate, evalTemplateWord_constTemplate, hinp]
  unfold tmplCoCircuit CoCircuit.encode encodeDMGates
  have hgl : (constPreambleGates (m + w) ++ x.map (templateInputGate m w) ++
      (SATCertificate.tableauDAG p [] (n + w) T).1.reverse.map (bGateToTmplDMOp m n w) ++
      [DMOp.not (tmplWireIdx m n w (SATCertificate.tableauDAG p [] (n + w) T).2)]).length =
      3 + n + (SATCertificate.tableauDAG p [] (n + w) T).1.length + 1 := by
    simp [constPreambleGates, hx]; omega
  dsimp only
  rw [hgl]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

/-- Pair-word template `pairTemplate ts u`: encodes `pairWord (evalTemplateWord ts x) u`
`= unary ts.length ++ evalTemplateWord ts x ++ u` (matching `HeytingRefutationLattice.pairWord`). -/
def pairTemplate (ts : List TemplateBit) (u : Word) : List TemplateBit :=
  constTemplate (SATCertificate.unary ts.length) ++ ts ++ constTemplate u

/-- Exact evaluation identity: `evalTemplateWord (pairTemplate ts u) x = pairWord (evalTemplateWord ts x) u`. -/
theorem evalTemplateWord_pairTemplate (ts : List TemplateBit) (u x : Word) :
    evalTemplateWord (pairTemplate ts u) x = pairWord (evalTemplateWord ts x) u := by
  have happ : ∀ a b : List TemplateBit,
      evalTemplateWord (a ++ b) x = evalTemplateWord a x ++ evalTemplateWord b x := by
    intro a b; simp [evalTemplateWord]
  unfold pairTemplate pairWord
  rw [happ, happ, evalTemplateWord_constTemplate, evalTemplateWord_constTemplate]
  have hlen : (evalTemplateWord ts x).length = ts.length := by simp [evalTemplateWord]
  rw [hlen]

/-- Emit `DMOp` gates wiring a `List TemplateBit` reading logical inputs from an arbitrary wire
list `inWires` (using constant wires `fWire`, `tWire`). -/
def templateBitGateOn (fWire tWire : Nat) (inWires : List Nat) : TemplateBit → DMOp
  | .constFalse => .and fWire fWire
  | .constTrue => .or tWire tWire
  | .varPos i => .or (inWires.getD i fWire) (inWires.getD i fWire)
  | .varNeg i => .not (inWires.getD i fWire)

/-- Emit `DMOp` gates wiring a `List TemplateBit` directly from primary inputs `0..n-1` with
constant wires `fWire = n + 2`, `tWire = n + 3`. -/
def templateBitGate (n : Nat) : TemplateBit → DMOp :=
  templateBitGateOn (n + 2) (n + 3) (List.range n)

/-- Check that every `TemplateBit` in `ts` references valid input wires `< n`. -/
def templateValid (n : Nat) (ts : List TemplateBit) : Prop :=
  ∀ t ∈ ts, match t with
    | .varPos i | .varNeg i => i < n
    | _ => True

/-- `tmplCoCircuitEncodeTemplate` references only input indices `< n`. -/
theorem tmplCoCircuitEncodeTemplate_valid (p : BinaryMachine.Program) (n w T m : Nat) :
    templateValid n (tmplCoCircuitEncodeTemplate p n w T m) := by
  intro t ht
  unfold tmplCoCircuitEncodeTemplate at ht
  simp only [List.mem_append, constTemplate, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (⟨b, _, rfl⟩ | ⟨i, hi, (rfl | rfl) | ⟨b, _, rfl⟩⟩) | ⟨b, _, rfl⟩
  · cases b <;> trivial
  · exact hi
  · exact hi
  · cases b <;> trivial
  · cases b <;> trivial

/-- `pairTemplate` preserves `templateValid`. -/
theorem pairTemplate_valid {n : Nat} {ts : List TemplateBit} (hts : templateValid n ts)
    (u : Word) : templateValid n (pairTemplate ts u) := by
  intro t ht
  simp only [pairTemplate, List.mem_append, constTemplate, List.mem_map] at ht
  rcases ht with (⟨b, _, rfl⟩ | ht') | ⟨b, _, rfl⟩
  · cases b <;> trivial
  · exact hts t ht'
  · cases b <;> trivial

/-- Evaluating `ts.map (templateBitGateOn fWire tWire inWires)` appends
`evalTemplateWord ts (inWires.map fun w => vals.getD w false)` to `vals`. -/
private theorem evalDMGates_templateBitsOn (fWire tWire n : Nat) (inWires : List Nat)
    (x : Word) (ts : List TemplateBit) (vals : Word)
    (hts : templateValid n ts)
    (hf : vals.getD fWire false = false) (ht : vals.getD tWire false = true)
    (hfb : fWire < vals.length) (htb : tWire < vals.length)
    (hinp : ∀ i < n, vals.getD (inWires.getD i fWire) false = x.getD i false)
    (hinb : ∀ i < n, inWires.getD i fWire < vals.length) :
    evalDMGates (ts.map (templateBitGateOn fWire tWire inWires)) vals =
      vals ++ evalTemplateWord ts x := by
  induction ts generalizing vals with
  | nil => simp [evalDMGates, evalTemplateWord]
  | cons t ts ih =>
      have ht_v := hts t List.mem_cons_self
      have hbit : evalDMOp vals (templateBitGateOn fWire tWire inWires t) = evalTemplateBit x t := by
        cases t with
        | constFalse => simp only [templateBitGateOn, evalDMOp, hf, Bool.and_self, evalTemplateBit]
        | constTrue => simp only [templateBitGateOn, evalDMOp, ht, Bool.or_self, evalTemplateBit]
        | varPos i =>
            simp only [templateBitGateOn, evalDMOp, hinp i ht_v, Bool.or_self, evalTemplateBit]
        | varNeg i =>
            simp only [templateBitGateOn, evalDMOp, hinp i ht_v, evalTemplateBit]
      simp only [List.map_cons, evalDMGates, evalTemplateWord, hbit]
      rw [ih (vals ++ [evalTemplateBit x t])
        (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hfb]
            simpa [List.getD_eq_getElem?_getD] using hf)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left htb]
            simpa [List.getD_eq_getElem?_getD] using ht)
        (by simp; omega) (by simp; omega)
        (fun i hi => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hinb i hi)]
          simpa [List.getD_eq_getElem?_getD] using hinp i hi)
        (fun i hi => by
          have := hinb i hi
          simp only [List.length_append, List.length_singleton]; omega)]
      simp [evalTemplateWord, List.append_assoc]

/-- Evaluating `ts.map (templateBitGate n)` appends `evalTemplateWord ts x` to `vals`. -/
private theorem evalDMGates_templateBits (n : Nat) (x : Word) (ts : List TemplateBit) (vals : Word)
    (hts : templateValid n ts)
    (hf : vals.getD (n + 2) false = false) (ht : vals.getD (n + 3) false = true)
    (hinp : ∀ i < n, vals.getD i false = x.getD i false) (hlen : n + 4 ≤ vals.length) :
    evalDMGates (ts.map (templateBitGate n)) vals = vals ++ evalTemplateWord ts x := by
  refine evalDMGates_templateBitsOn (n + 2) (n + 3) n (List.range n) x ts vals hts hf ht
    (by omega) (by omega) (fun i hi => ?_) (fun i hi => ?_)
  · have hget : (List.range n).getD i (n + 2) = i := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]
    rw [hget]; exact hinp i hi
  · have hget : (List.range n).getD i (n + 2) = i := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]
    rw [hget]; omega

/-- Append a `BGate` DAG `(gs, out)` whose `L_in` input wires live consecutively starting at
`inStart` (with `curLen` total wires already present, and `fWire`/`tWire` fixed constants),
returning the appended `DMOp` gates and output wire index. -/
def compileDAGAt (fWire tWire inStart L_in curLen : Nat) (gs : List SATCertificate.BGate) :
    List DMOp :=
  gs.reverse.map fun g =>
    let idx := fun u => if u < L_in then inStart + u else curLen + (u - L_in)
    match g.1 with
    | 0 => .and fWire fWire
    | 1 => .or tWire tWire
    | 2 => .not (idx g.2.1)
    | _ => .and (idx g.2.1) (idx g.2.2)

/-- Evaluation correspondence for `compileDAGAt`. -/
private theorem evalDMGates_compileDAGAt (fWire tWire inStart L_in : Nat) (inp vals : Word)
    (hinp_len : inp.length = L_in)
    (hf : vals.getD fWire false = false) (ht : vals.getD tWire false = true)
    (hfb : fWire < vals.length) (htb : tWire < vals.length)
    (hmatch : ∀ u < L_in, vals.getD (inStart + u) false = inp.getD u false)
    (hinb : inStart + L_in ≤ vals.length) :
    ∀ (gs : List SATCertificate.BGate),
      let res := evalDMGates (compileDAGAt fWire tWire inStart L_in vals.length gs) vals
      res.length = vals.length + gs.length ∧
      (∀ u < L_in + gs.length,
        res.getD (if u < L_in then inStart + u else vals.length + (u - L_in)) false =
          SATCertificate.wireVal (SATCertificate.evalDAG inp gs) u) := by
  intro gs
  induction gs with
  | nil =>
      refine ⟨by simp [compileDAGAt, evalDMGates], fun u hu => ?_⟩
      simp only [List.length_nil, Nat.add_zero] at hu
      simp only [compileDAGAt, List.reverse_nil, List.map_nil, evalDMGates, hu, ↓reduceIte,
        SATCertificate.evalDAG, SATCertificate.wireVal, hmatch u hu, List.getD_eq_getElem?_getD]
  | cons g gs ih =>
      rcases ih with ⟨hlen_ih, hwire_ih⟩
      set prev := evalDMGates (compileDAGAt fWire tWire inStart L_in vals.length gs) vals
      set gop : DMOp :=
        let idx := fun u => if u < L_in then inStart + u else vals.length + (u - L_in)
        match g.1 with
        | 0 => .and fWire fWire
        | 1 => .or tWire tWire
        | 2 => .not (idx g.2.1)
        | _ => .and (idx g.2.1) (idx g.2.2)
      set cur := evalDMGates (compileDAGAt fWire tWire inStart L_in vals.length (g :: gs)) vals
      have hcur_eq : cur = prev ++ [evalDMOp prev gop] := by
        simp only [cur, compileDAGAt, List.reverse_cons, List.map_append, List.map_singleton,
          evalDMGates_append, evalDMGates, prev, gop]
      have hlen_cur : cur.length = vals.length + (g :: gs).length := by
        rw [hcur_eq, List.length_append, List.length_cons, List.length_nil, hlen_ih,
          List.length_cons]
        omega
      have hevLen : (SATCertificate.evalDAG inp gs).length = L_in + gs.length := by
        have haux : ∀ (ds : List SATCertificate.BGate),
            (SATCertificate.evalDAG inp ds).length = inp.length + ds.length := by
          intro ds; induction ds with
          | nil => simp [SATCertificate.evalDAG]
          | cons d ds' ih' =>
              simp only [SATCertificate.evalDAG, List.length_append, List.length_cons,
                List.length_nil, ih']; omega
        rw [haux, hinp_len]
      refine ⟨hlen_cur, fun u hu => ?_⟩
      by_cases hlt : u < L_in + gs.length
      · have hidx_lt : (if u < L_in then inStart + u else vals.length + (u - L_in)) < prev.length := by
          split_ifs <;> omega
        change cur.getD _ false = _
        rw [hcur_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_lt]
        have hp := hwire_ih u hlt
        simp only [List.getD_eq_getElem?_getD] at hp
        rw [hp]
        have hu_dag : u < (SATCertificate.evalDAG inp gs).length := by omega
        simp only [SATCertificate.evalDAG, SATCertificate.wireVal,
          List.getElem?_append_left hu_dag]
      · have hueq : u = L_in + gs.length := by simp only [List.length_cons] at hu; omega
        subst hueq
        have hnot : ¬ (L_in + gs.length < L_in) := by omega
        have hidx_eq : (if L_in + gs.length < L_in then inStart + (L_in + gs.length)
            else vals.length + (L_in + gs.length - L_in)) = prev.length := by
          simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, hlen_ih]
        change cur.getD _ false = _
        rw [hcur_eq, hidx_eq, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        rw [SATCertificate.evalDAG, SATCertificate.wireVal, ← hevLen,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        have hf_prev : prev.getD fWire false = false := by
          rw [evalDMGates_getD_prefix _ vals hfb, hf]
        have ht_prev : prev.getD tWire false = true := by
          rw [evalDMGates_getD_prefix _ vals htb, ht]
        have hget : ∀ v : Nat,
            prev.getD (if v < L_in then inStart + v else vals.length + (v - L_in)) false =
            SATCertificate.wireVal (SATCertificate.evalDAG inp gs) v := by
          intro v
          by_cases hv : v < L_in + gs.length
          · exact hwire_ih v hv
          · have h1 : prev.length ≤ if v < L_in then inStart + v else vals.length + (v - L_in) := by
              split_ifs <;> omega
            have h2 : (SATCertificate.evalDAG inp gs).length ≤ v := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1,
              SATCertificate.wireVal, List.getElem?_eq_none h2, Option.getD_none]
        rcases g with ⟨op, u1, u2⟩
        cases op with
        | zero => simp only [gop, evalDMOp, hf_prev, Bool.and_self, SATCertificate.evalGate]
        | succ op1 =>
            cases op1 with
            | zero => simp only [gop, evalDMOp, ht_prev, Bool.or_self, SATCertificate.evalGate]
            | succ op2 =>
                cases op2 with
                | zero => simp only [gop, evalDMOp, SATCertificate.evalGate, hget u1]
                | succ _ => simp only [gop, evalDMOp, SATCertificate.evalGate, hget u1, hget u2]

/-- Validity of `compileDAGAt` gates when appended at `curLen`. -/
private theorem compileDAGAt_valid (fWire tWire inStart L_in curLen : Nat)
    (hf : fWire < curLen) (ht : tWire < curLen) (hin : inStart + L_in ≤ curLen) :
    ∀ (gs : List SATCertificate.BGate), SATCertificate.wfDAG L_in gs →
      ∀ (j : Nat) (hj : j < (compileDAGAt fWire tWire inStart L_in curLen gs).length),
        ((compileDAGAt fWire tWire inStart L_in curLen gs).get ⟨j, hj⟩).valid (curLen + j) = true := by
  intro gs
  induction gs with
  | nil => intro _ _ hj; simp [compileDAGAt] at hj
  | cons g gs ih =>
      rintro ⟨hwf_gs, hwf_g⟩ j hj
      let out := compileDAGAt fWire tWire inStart L_in curLen (g :: gs)
      have hj_out : j < out.length := hj
      change (out[j]'hj_out).valid (curLen + j) = true
      dsimp only [out]
      have hlen_eq : (compileDAGAt fWire tWire inStart L_in curLen (g :: gs)).length =
          gs.length + 1 := by simp [compileDAGAt]
      have hsplit : compileDAGAt fWire tWire inStart L_in curLen (g :: gs) =
          compileDAGAt fWire tWire inStart L_in curLen gs ++
          [let idx := fun u => if u < L_in then inStart + u else curLen + (u - L_in)
           match g.1 with
           | 0 => .and fWire fWire
           | 1 => .or tWire tWire
           | 2 => .not (idx g.2.1)
           | _ => .and (idx g.2.1) (idx g.2.2)] := by
        simp [compileDAGAt]
      have hj' : j < gs.length + 1 := hlen_eq ▸ hj
      simp only [hsplit]
      by_cases hlt : j < gs.length
      · rw [List.getElem_append_left (by simp [compileDAGAt]; exact hlt)]
        exact ih hwf_gs j (by simp [compileDAGAt]; exact hlt)
      · have hjeq : j = gs.length := by omega
        subst hjeq
        rw [List.getElem_append_right (by simp [compileDAGAt])]
        simp only [compileDAGAt, List.length_map, List.length_reverse, Nat.sub_self,
          List.getElem_singleton]
        have hlt_u : ∀ u, u < L_in + gs.length →
            (if u < L_in then inStart + u else curLen + (u - L_in)) < curLen + gs.length := by
          intro u hu; split_ifs <;> omega
        rcases g with ⟨op, u1, u2⟩
        cases op with
        | zero => simp [DMOp.valid]; omega
        | succ op1 =>
            cases op1 with
            | zero => simp [DMOp.valid]; omega
            | succ op2 =>
                cases op2 with
                | zero => simp only [DMOp.valid, decide_eq_true_eq]; exact hlt_u u1 hwf_g
                | succ _ =>
                    simp only [DMOp.valid, decide_eq_true_eq]
                    exact ⟨hlt_u u1 hwf_g.1, hlt_u u2 hwf_g.2⟩

/-- Build a De Morgan circuit snippet checking whether the `m` wires in `ws : List Nat` equal a
target `m`-bit word `u : Word`, starting at wire offset `curLen` (using constant `tWire`).
Appends at most `2 * m + 1` gates and returns `(gates, outWire)`. -/
def emitMatchWord (tWire curLen : Nat) : List Nat → Word → List DMOp × Nat
  | [], _ => ([], tWire)
  | w :: ws, b :: bs =>
      let (gLit, litWire, nextLen) :=
        if b then ([], w, curLen)
        else ([DMOp.not w], curLen, curLen + 1)
      let (gRest, restWire) := emitMatchWord tWire nextLen ws bs
      let outLen := nextLen + gRest.length
      (gLit ++ gRest ++ [DMOp.and litWire restWire], outLen)
  | _ :: _, [] => ([], tWire)

private theorem emitMatchWord_spec (tWire : Nat) :
    ∀ (ws : List Nat) (u : Word) (vals : Word),
      ws.length = u.length →
      vals.getD tWire false = true →
      tWire < vals.length →
      (∀ w ∈ ws, w < vals.length) →
      let r := emitMatchWord tWire vals.length ws u
      r.1.length ≤ 2 * ws.length ∧
      r.2 < vals.length + r.1.length ∧
      (∀ (j : Nat) (hj : j < r.1.length), (r.1[j]).valid (vals.length + j) = true) ∧
      (evalDMGates r.1 vals).getD r.2 false =
        decide (ws.map (fun w => vals.getD w false) = u) := by
  intro ws
  induction ws with
  | nil =>
      intro u vals hlen ht htb _
      cases u with
      | nil =>
          refine ⟨by simp [emitMatchWord], by simpa [emitMatchWord] using htb,
            fun j hj => by simp [emitMatchWord] at hj, ?_⟩
          simp only [emitMatchWord, evalDMGates, ht, List.map_nil, decide_true]
      | cons _ _ => cases hlen
  | cons w ws ih =>
      intro u vals hlen ht htb hwb
      cases u with
      | nil => cases hlen
      | cons b bs =>
          have hlen' : ws.length = bs.length := by simpa using hlen
          have hw_lt : w < vals.length := hwb w List.mem_cons_self
          have hws_lt : ∀ w' ∈ ws, w' < vals.length := fun w' hw' => hwb w' (List.mem_cons_of_mem _ hw')
          cases b with
          | true =>
              simp only [emitMatchWord, ↓reduceIte, List.nil_append]
              obtain ⟨hr_len, hr_out, hr_wf, hr_ev⟩ := ih bs vals hlen' ht htb hws_lt
              set rRest := emitMatchWord tWire vals.length ws bs
              have hlen_tot : (rRest.1 ++ [DMOp.and w rRest.2]).length = rRest.1.length + 1 := by simp
              refine ⟨by rw [hlen_tot]; simp only [List.length_cons]; omega,
                by change vals.length + rRest.1.length < vals.length + (rRest.1 ++ [DMOp.and w rRest.2]).length
                   rw [hlen_tot]; omega, fun j hj => ?_, ?_⟩
              · have hj' : j < rRest.1.length + 1 := hlen_tot ▸ hj
                by_cases hlt : j < rRest.1.length
                · rw [List.getElem_append_left hlt]; exact hr_wf j hlt
                · have hjeq : j = rRest.1.length := by omega
                  subst hjeq
                  rw [List.getElem_append_right (Nat.le_refl _)]
                  simp only [Nat.sub_self, List.getElem_singleton, DMOp.valid, decide_eq_true_eq]
                  exact ⟨by omega, hr_out⟩
              · rw [evalDMGates_append]
                have hev_len : (evalDMGates rRest.1 vals).length = vals.length + rRest.1.length :=
                  evalDMGates_length rRest.1 vals
                rw [← hev_len, evalDMGates_singleton_last, evalDMOp,
                  evalDMGates_getD_prefix rRest.1 vals hw_lt, hr_ev]
                cases hvw : vals.getD w false <;>
                  cases hrest : decide (List.map (fun w => vals.getD w false) ws = bs) <;>
                  simp_all
          | false =>
              simp only [emitMatchWord, Bool.false_eq_true, ↓reduceIte]
              set vals1 := vals ++ [!(vals.getD w false)]
              have hv1_len : vals1.length = vals.length + 1 := by simp [vals1]
              have ht1 : vals1.getD tWire false = true := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left htb]
                simpa [List.getD_eq_getElem?_getD] using ht
              have hws1 : ∀ w' ∈ ws, w' < vals1.length := fun w' hw' => by
                have := hws_lt w' hw'; omega
              obtain ⟨hr_len, hr_out, hr_wf, hr_ev⟩ := ih bs vals1 hlen' ht1 (by omega) hws1
              rw [hv1_len] at hr_len hr_out hr_wf hr_ev
              set rRest := emitMatchWord tWire (vals.length + 1) ws bs
              have hlen_tot : ([DMOp.not w] ++ rRest.1 ++ [DMOp.and vals.length rRest.2]).length =
                  1 + rRest.1.length + 1 := by simp; omega
              refine ⟨by rw [hlen_tot]; simp only [List.length_cons]; omega,
                by change vals.length + 1 + rRest.1.length <
                     vals.length + ([DMOp.not w] ++ rRest.1 ++ [DMOp.and vals.length rRest.2]).length
                   rw [hlen_tot]; omega, fun j hj => ?_, ?_⟩
              · have hj' : j < 1 + rRest.1.length + 1 := hlen_tot ▸ hj
                let gs := [DMOp.not w] ++ rRest.1 ++ [DMOp.and vals.length rRest.2]
                have hj_gs : j < gs.length := hj
                change (gs[j]'hj_gs).valid (vals.length + j) = true
                dsimp only [gs]
                by_cases hj0 : j = 0
                · subst hj0
                  rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp)]
                  simp [DMOp.valid, hw_lt]
                · by_cases hmid : j < 1 + rRest.1.length
                  · have hlen1 : ([DMOp.not w] ++ rRest.1).length = 1 + rRest.1.length := by
                      simp; omega
                    rw [List.getElem_append_left (by omega),
                      List.getElem_append_right (by simp; omega)]
                    simp only [List.length_cons, List.length_nil]
                    have hsub : j - (0 + 1) < rRest.1.length := by omega
                    have hwf := hr_wf (j - (0 + 1)) hsub
                    have heq : vals.length + 1 + (j - (0 + 1)) = vals.length + j := by omega
                    rw [heq] at hwf
                    exact hwf
                  · have hjeq : j = 1 + rRest.1.length := by omega
                    subst hjeq
                    have hlen1 : ([DMOp.not w] ++ rRest.1).length = 1 + rRest.1.length := by
                      simp; omega
                    rw [List.getElem_append_right (by omega)]
                    simp only [List.getElem_singleton, DMOp.valid, decide_eq_true_eq]
                    exact ⟨by omega, by omega⟩
              · rw [evalDMGates_append, evalDMGates_append]
                have hstep0 : evalDMGates [DMOp.not w] vals = vals1 := by
                  simp [evalDMGates, evalDMOp, vals1]
                rw [hstep0]
                have hev_len : (evalDMGates rRest.1 vals1).length = vals.length + 1 + rRest.1.length := by
                  rw [evalDMGates_length, hv1_len]
                rw [← hev_len, evalDMGates_singleton_last, evalDMOp]
                have hlit : (evalDMGates rRest.1 vals1).getD vals.length false =
                    !(vals.getD w false) := by
                  rw [evalDMGates_getD_prefix rRest.1 vals1 (by omega)]
                  simp [vals1, List.getD_eq_getElem?_getD]
                rw [hlit, hr_ev]
                have hmap_eq : List.map (fun w' => vals1.getD w' false) ws =
                    List.map (fun w' => vals.getD w' false) ws := by
                  refine List.map_congr_left fun w' hw' => ?_
                  have hw'_lt := hws_lt w' hw'
                  simp [vals1, List.getD_eq_getElem?_getD, List.getElem?_append_left hw'_lt]
                rw [hmap_eq]
                cases hvw : vals.getD w false <;>
                  cases hrest : decide (List.map (fun w => vals.getD w false) ws = bs) <;>
                  simp_all

/-- Build a De Morgan DNF truth-table circuit evaluating `L` on the `m` wire indices `ws`,
starting at `curLen` (using constant wires `fWire` and `tWire`). Appends at most
`(2 * m + 1) * 2 ^ m` gates and outputs a wire holding `L (ws.map wireVal)`. -/
def emitTruthTableAux (fWire tWire : Nat) (L : Word → Bool) (ws : List Nat) :
    Nat → List Word → List DMOp × Nat
  | _, [] => ([], fWire)
  | curLen, u :: us =>
      let (gRest, accWire) := emitTruthTableAux fWire tWire L ws curLen us
      if L u then
        let len1 := curLen + gRest.length
        let (gMatch, matchWire) := emitMatchWord tWire len1 ws u
        let len2 := len1 + gMatch.length
        (gRest ++ gMatch ++ [DMOp.or accWire matchWire], len2)
      else (gRest, accWire)

private theorem emitTruthTableAux_spec (fWire tWire : Nat) (L : Word → Bool) (ws : List Nat)
    (vals : Word) (hf : vals.getD fWire false = false) (ht : vals.getD tWire false = true)
    (hfb : fWire < vals.length) (htb : tWire < vals.length)
    (hwb : ∀ w ∈ ws, w < vals.length) :
    ∀ (us : List Word), (∀ u ∈ us, u.length = ws.length) →
      let r := emitTruthTableAux fWire tWire L ws vals.length us
      r.1.length ≤ us.length * (2 * ws.length + 1) ∧
      r.2 < vals.length + r.1.length ∧
      (∀ (j : Nat) (hj : j < r.1.length), (r.1[j]).valid (vals.length + j) = true) ∧
      (evalDMGates r.1 vals).getD r.2 false =
        us.any (fun u => L u && decide (ws.map (fun w => vals.getD w false) = u)) := by
  intro us
  induction us with
  | nil =>
      intro _
      refine ⟨by simp [emitTruthTableAux], by simpa [emitTruthTableAux] using hfb,
        fun j hj => by simp [emitTruthTableAux] at hj, ?_⟩
      simp only [emitTruthTableAux, evalDMGates, hf, List.any_nil]
  | cons u us ih =>
      intro hus
      have hu_len : u.length = ws.length := hus u List.mem_cons_self
      obtain ⟨hr_len, hr_out, hr_wf, hr_ev⟩ := ih (fun u' hu' => hus u' (List.mem_cons_of_mem _ hu'))
      simp only [emitTruthTableAux]
      by_cases hLu : L u = true
      · simp only [hLu, ↓reduceIte, List.any_cons, Bool.true_and]
        set rRest := emitTruthTableAux fWire tWire L ws vals.length us
        set vals1 := evalDMGates rRest.1 vals
        have hv1_len : vals1.length = vals.length + rRest.1.length :=
          evalDMGates_length rRest.1 vals
        have ht1 : vals1.getD tWire false = true := by
          rw [evalDMGates_getD_prefix rRest.1 vals htb, ht]
        have hws1 : ∀ w ∈ ws, w < vals1.length := fun w hw => by
          have := hwb w hw; omega
        obtain ⟨hm_len, hm_out, hm_wf, hm_ev⟩ :=
          emitMatchWord_spec tWire ws u vals1 hu_len.symm ht1 (by omega) hws1
        rw [hv1_len] at hm_len hm_out hm_wf hm_ev
        set rMatch := emitMatchWord tWire (vals.length + rRest.1.length) ws u
        have htot : (rRest.1 ++ rMatch.1 ++ [DMOp.or rRest.2 rMatch.2]).length =
            rRest.1.length + rMatch.1.length + 1 := by
          simp only [List.length_append, List.length_singleton]
        refine ⟨by rw [htot, List.length_cons, Nat.succ_mul]; omega,
          by change vals.length + rRest.1.length + rMatch.1.length <
               vals.length + (rRest.1 ++ rMatch.1 ++ [DMOp.or rRest.2 rMatch.2]).length
             rw [htot]; omega, fun j hj => ?_, ?_⟩
        · have hj' : j < rRest.1.length + rMatch.1.length + 1 := htot ▸ hj
          let gs := rRest.1 ++ rMatch.1 ++ [DMOp.or rRest.2 rMatch.2]
          have hj_gs : j < gs.length := hj
          change (gs[j]'hj_gs).valid (vals.length + j) = true
          dsimp only [gs]
          have hlen12 : (rRest.1 ++ rMatch.1).length = rRest.1.length + rMatch.1.length :=
            List.length_append
          by_cases h1 : j < rRest.1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
            exact hr_wf j h1
          · by_cases h2 : j < rRest.1.length + rMatch.1.length
            · rw [List.getElem_append_left (by omega),
                List.getElem_append_right (Nat.le_of_not_lt h1)]
              have hsub : j - rRest.1.length < rMatch.1.length := by omega
              have hwf := hm_wf (j - rRest.1.length) hsub
              have heq : vals.length + rRest.1.length + (j - rRest.1.length) =
                  vals.length + j := by omega
              rw [heq] at hwf
              exact hwf
            · have hjeq : j = rRest.1.length + rMatch.1.length := by omega
              subst hjeq
              rw [List.getElem_append_right (by omega)]
              simp only [List.getElem_singleton, DMOp.valid, decide_eq_true_eq]
              exact ⟨lt_of_lt_of_le hr_out (by omega), by rw [← Nat.add_assoc]; exact hm_out⟩
        · rw [evalDMGates_append, evalDMGates_append]
          have hlen2 : (evalDMGates rMatch.1 vals1).length =
              vals.length + rRest.1.length + rMatch.1.length := by
            rw [evalDMGates_length, hv1_len]
          rw [← hlen2, evalDMGates_singleton_last, evalDMOp,
            evalDMGates_getD_prefix rMatch.1 vals1 (by rw [hv1_len]; exact hr_out), hr_ev, hm_ev]
          have hmap : List.map (fun w => vals1.getD w false) ws =
              List.map (fun w => vals.getD w false) ws :=
            List.map_congr_left fun w hw => evalDMGates_getD_prefix rRest.1 vals (hwb w hw)
          rw [hmap, Bool.or_comm]
      · have hLf : L u = false := Bool.eq_false_iff.mpr hLu
        have hlen_le : (emitTruthTableAux fWire tWire L ws vals.length us).1.length ≤
            (u :: us).length * (2 * ws.length + 1) := by
          rw [List.length_cons, Nat.succ_mul]
          exact le_trans hr_len (Nat.le_add_right _ _)
        simp only [hLf, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_and,
          Bool.false_or]
        exact ⟨hlen_le, hr_out, hr_wf, hr_ev⟩

/-- Helper: build `m` parallel bit-extractor gadgets (for `i = 0, ..., m - 1`) reading logical
input bits from wire list `inWires` and evaluating
`BinaryMachine.evaluate p_bit (pairWord (evalTemplateWord ts x) (1^i)) T_bit = some true`
starting at wire offset `curLen`, returning `(gates, outWires)`. -/
def emitRefuterBitsOn (fWire tWire : Nat) (inWires : List Nat) (p_bit : BinaryMachine.Program)
    (ts : List TemplateBit) (T_bit : Nat) : Nat → Nat → List DMOp × List Nat
  | _, 0 => ([], [])
  | curLen, k + 1 =>
      let (gPrev, wsPrev) := emitRefuterBitsOn fWire tWire inWires p_bit ts T_bit curLen k
      let len1 := curLen + gPrev.length
      let pt := pairTemplate ts (List.replicate k true)
      let gPt := pt.map (templateBitGateOn fWire tWire inWires)
      let len2 := len1 + gPt.length
      let dag := SATCertificate.tableauDAG p_bit [] pt.length T_bit
      let gDag := compileDAGAt fWire tWire len1 pt.length len2 dag.1
      let outW := if dag.2 < pt.length then len1 + dag.2 else len2 + (dag.2 - pt.length)
      (gPrev ++ gPt ++ gDag, wsPrev ++ [outW])

/-- Specialization of `emitRefuterBitsOn` reading directly from primary input wires `0..n-1`. -/
def emitRefuterBits (n : Nat) (p_bit : BinaryMachine.Program) (ts : List TemplateBit)
    (T_bit : Nat) (curLen m : Nat) : List DMOp × List Nat :=
  emitRefuterBitsOn (n + 2) (n + 3) (List.range n) p_bit ts T_bit curLen m

private theorem pairTemplate_length (ts : List TemplateBit) (u : Word) :
    (pairTemplate ts u).length = 2 * ts.length + 1 + u.length := by
  simp only [pairTemplate, constTemplate, List.length_append, List.length_map,
    SATCertificate.unary_length]
  omega

private theorem emitRefuterBitsOn_spec (fWire tWire n : Nat) (inWires : List Nat)
    (p_bit : BinaryMachine.Program) (ts : List TemplateBit) (T_bit : Nat) (x : Word)
    (hts : templateValid n ts)
    (vals : Word) (hf : vals.getD fWire false = false) (ht : vals.getD tWire false = true)
    (hfb : fWire < vals.length) (htb : tWire < vals.length)
    (hinp : ∀ j < n, vals.getD (inWires.getD j fWire) false = x.getD j false)
    (hinb : ∀ j < n, inWires.getD j fWire < vals.length) :
    ∀ m : Nat,
      let r := emitRefuterBitsOn fWire tWire inWires p_bit ts T_bit vals.length m
      r.2.length = m ∧
      r.1.length ≤ m * (2 * ts.length + m + 2 +
        1320 * (p_bit.length + (2 * ts.length + m + 2) + T_bit + 1) ^ 3) ∧
      (∀ w ∈ r.2, w < vals.length + r.1.length) ∧
      (∀ (j : Nat) (hj : j < r.1.length), (r.1[j]'hj).valid (vals.length + j) = true) ∧
      ∀ (i : Nat), i < m →
        (evalDMGates r.1 vals).getD (r.2.getD i 0) false =
          decide (BinaryMachine.evaluate p_bit
            (pairWord (evalTemplateWord ts x) (List.replicate i true)) T_bit = some true) := by
  intro m
  induction m with
  | zero =>
      dsimp only [emitRefuterBitsOn]
      exact ⟨rfl, Nat.zero_le _, (fun _ h => by cases h),
        (fun _ h => by cases h), (fun _ h => absurd h (Nat.not_lt_zero _))⟩
  | succ k ih =>
      rcases ih with ⟨hws_len, hlen_ih, hws_lt, hwf_ih, hev_ih⟩
      set rPrev := emitRefuterBitsOn fWire tWire inWires p_bit ts T_bit vals.length k
      set vals1 := evalDMGates rPrev.1 vals
      have hv1_len : vals1.length = vals.length + rPrev.1.length := evalDMGates_length rPrev.1 vals
      set pt := pairTemplate ts (List.replicate k true)
      have hpt_len : pt.length = 2 * ts.length + 1 + k := by
        simpa [pt, List.length_replicate] using pairTemplate_length ts (List.replicate k true)
      have hpt_val : templateValid n pt := pairTemplate_valid hts _
      set gPt := pt.map (templateBitGateOn fWire tWire inWires)
      have hgPt_len : gPt.length = pt.length := by simp [gPt]
      have hf1 : vals1.getD fWire false = false := by
        rw [evalDMGates_getD_prefix rPrev.1 vals hfb, hf]
      have ht1 : vals1.getD tWire false = true := by
        rw [evalDMGates_getD_prefix rPrev.1 vals htb, ht]
      have hinp1 : ∀ j < n, vals1.getD (inWires.getD j fWire) false = x.getD j false := fun j hj => by
        rw [evalDMGates_getD_prefix rPrev.1 vals (hinb j hj), hinp j hj]
      have hinb1 : ∀ j < n, inWires.getD j fWire < vals1.length := fun j hj => by
        have := hinb j hj; omega
      set vals2 := evalDMGates gPt vals1
      have hv2_eq : vals2 = vals1 ++ evalTemplateWord pt x :=
        evalDMGates_templateBitsOn fWire tWire n inWires x pt vals1 hpt_val hf1 ht1
          (by omega) (by omega) hinp1 hinb1
      have hv2_len : vals2.length = vals.length + rPrev.1.length + gPt.length := by
        rw [evalDMGates_length, hv1_len]
      have hpt_eval : evalTemplateWord pt x =
          pairWord (evalTemplateWord ts x) (List.replicate k true) :=
        evalTemplateWord_pairTemplate ts (List.replicate k true) x
      set dag := SATCertificate.tableauDAG p_bit [] pt.length T_bit
      have hdag_spec := SATCertificate.tableauDAG_spec p_bit [] pt.length T_bit
      set gDag := compileDAGAt fWire tWire (vals.length + rPrev.1.length) pt.length
        (vals.length + rPrev.1.length + gPt.length) dag.1
      set outW := if dag.2 < pt.length then vals.length + rPrev.1.length + dag.2
        else vals.length + rPrev.1.length + gPt.length + (dag.2 - pt.length)
      have hgDag_len : gDag.length = dag.1.length := by simp [gDag, compileDAGAt]
      have htot_len : (rPrev.1 ++ gPt ++ gDag).length = rPrev.1.length + gPt.length + gDag.length := by
        simp [List.length_append, Nat.add_assoc]
      have hdag_bound : dag.1.length ≤
          1320 * (p_bit.length + (2 * ts.length + (k + 1) + 2) + T_bit + 1) ^ 3 := by
        have h1 := hdag_spec.2.2.1
        simp only [List.length_nil, Nat.add_zero] at h1
        have h2 : p_bit.length + pt.length + T_bit + 1 ≤
            p_bit.length + (2 * ts.length + (k + 1) + 2) + T_bit + 1 := by omega
        exact le_trans h1 (Nat.mul_le_mul_left 1320 (Nat.pow_le_pow_left h2 3))
      have hstep_bound : gPt.length + gDag.length ≤
          2 * ts.length + (k + 1) + 2 +
            1320 * (p_bit.length + (2 * ts.length + (k + 1) + 2) + T_bit + 1) ^ 3 := by
        omega
      have hih_mono : rPrev.1.length ≤
          k * (2 * ts.length + (k + 1) + 2 +
            1320 * (p_bit.length + (2 * ts.length + (k + 1) + 2) + T_bit + 1) ^ 3) := by
        refine le_trans hlen_ih (Nat.mul_le_mul_left k ?_)
        have h2 : p_bit.length + (2 * ts.length + k + 2) + T_bit + 1 ≤
            p_bit.length + (2 * ts.length + (k + 1) + 2) + T_bit + 1 := by omega
        have h3 := Nat.mul_le_mul_left 1320 (Nat.pow_le_pow_left h2 3)
        omega
      have hdag_eval := evalDMGates_compileDAGAt fWire tWire (vals.length + rPrev.1.length)
        pt.length (evalTemplateWord pt x) vals2 (by simp [evalTemplateWord])
        (by rw [evalDMGates_getD_prefix gPt vals1 (by omega), hf1])
        (by rw [evalDMGates_getD_prefix gPt vals1 (by omega), ht1])
        (by omega) (by omega)
        (fun u hu => by
          rw [hv2_eq, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega), hv1_len, Nat.add_sub_cancel_left]
          rfl)
        (by omega) dag.1
      have hdag_wf := compileDAGAt_valid fWire tWire (vals.length + rPrev.1.length) pt.length
        (vals.length + rPrev.1.length + gPt.length) (by omega) (by omega) (by omega) dag.1 hdag_spec.1
      refine ⟨by change (rPrev.2 ++ [outW]).length = k + 1; simp [hws_len], ?_, ?_, ?_, ?_⟩
      · change (rPrev.1 ++ gPt ++ gDag).length ≤ _
        rw [htot_len, Nat.succ_mul]
        omega
      · intro w hw
        change w ∈ rPrev.2 ++ [outW] at hw
        simp only [List.mem_append, List.mem_singleton] at hw
        change w < vals.length + (rPrev.1 ++ gPt ++ gDag).length
        rw [htot_len]
        rcases hw with hw | rfl
        · have := hws_lt w hw; omega
        · have hout : dag.2 < pt.length + dag.1.length := hdag_spec.2.1
          change (if dag.2 < pt.length then vals.length + rPrev.1.length + dag.2
            else vals.length + rPrev.1.length + gPt.length + (dag.2 - pt.length)) < _
          split_ifs <;> omega
      · intro j hj
        have hj' : j < rPrev.1.length + gPt.length + gDag.length := htot_len ▸ hj
        have hgs_eq : (emitRefuterBitsOn fWire tWire inWires p_bit ts T_bit vals.length (k + 1)).1 =
            rPrev.1 ++ gPt ++ gDag := rfl
        let gs := rPrev.1 ++ gPt ++ gDag
        have hj_gs : j < gs.length := hj
        change (gs[j]'hj_gs).valid (vals.length + j) = true
        dsimp only [gs]
        by_cases h1 : j < rPrev.1.length
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
          exact hwf_ih j h1
        · by_cases h2 : j < rPrev.1.length + gPt.length
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (Nat.le_of_not_lt h1)]
            simp only [gPt, List.getElem_map]
            have hsub : j - rPrev.1.length < pt.length := by omega
            have hv := hpt_val pt[j - rPrev.1.length] (List.getElem_mem hsub)
            cases ht' : pt[j - rPrev.1.length] with
            | constFalse | constTrue => simp [templateBitGateOn, DMOp.valid]; omega
            | varPos i =>
                rw [ht'] at hv
                have hi_lt := hinb i hv
                simp only [templateBitGateOn, DMOp.valid, decide_eq_true_eq]
                exact ⟨by omega, by omega⟩
            | varNeg i =>
                rw [ht'] at hv
                have hi_lt := hinb i hv
                simp only [templateBitGateOn, DMOp.valid, decide_eq_true_eq]
                omega
          · rw [List.getElem_append_right (by simp; omega)]
            have hsub : j - (rPrev.1 ++ gPt).length < gDag.length := by simp; omega
            have hv := hdag_wf (j - (rPrev.1 ++ gPt).length) hsub
            have heq : vals.length + rPrev.1.length + gPt.length +
                (j - (rPrev.1 ++ gPt).length) = vals.length + j := by simp; omega
            rw [heq] at hv
            exact hv
      · intro i hi
        change (evalDMGates (rPrev.1 ++ gPt ++ gDag) vals).getD
          ((rPrev.2 ++ [outW]).getD i 0) false = _
        by_cases hik : i < k
        · have hget_w : (rPrev.2 ++ [outW]).getD i 0 = rPrev.2.getD i 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < rPrev.2.length)]
          rw [hget_w]
          have hw_mem : rPrev.2.getD i 0 ∈ rPrev.2 := by
            have hi_lt : i < rPrev.2.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
            exact List.getElem_mem hi_lt
          have hw_lt : rPrev.2.getD i 0 < vals1.length := by
            have := hws_lt _ hw_mem; omega
          rw [evalDMGates_append, evalDMGates_append,
            evalDMGates_getD_prefix gDag (evalDMGates gPt vals1) (by rw [evalDMGates_length]; omega),
            evalDMGates_getD_prefix gPt vals1 hw_lt]
          exact hev_ih i hik
        · have hieq : i = k := by omega
          subst i
          have hget_w : (rPrev.2 ++ [outW]).getD k 0 = outW := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : rPrev.2.length ≤ k),
              hws_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hget_w, evalDMGates_append, evalDMGates_append]
          have hev_out := hdag_eval.2 dag.2 hdag_spec.2.1
          rw [hv2_len] at hev_out
          change (evalDMGates gDag vals2).getD outW false = _
          rw [hev_out, hpt_eval]
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_eq]
          have hsp := hdag_spec.2.2.2 (pairWord (evalTemplateWord ts x) (List.replicate k true))
            (by rw [← hpt_eval]; simp [evalTemplateWord])
          simpa using hsp

private theorem emitRefuterBits_spec (n : Nat) (p_bit : BinaryMachine.Program)
    (ts : List TemplateBit) (T_bit : Nat) (x : Word)
    (hts : templateValid n ts)
    (vals : Word) (hf : vals.getD (n + 2) false = false) (ht : vals.getD (n + 3) false = true)
    (hinp : ∀ j < n, vals.getD j false = x.getD j false) (hlen : n + 4 ≤ vals.length) :
    ∀ m : Nat,
      let r := emitRefuterBits n p_bit ts T_bit vals.length m
      r.2.length = m ∧
      r.1.length ≤ m * (2 * ts.length + m + 2 +
        1320 * (p_bit.length + (2 * ts.length + m + 2) + T_bit + 1) ^ 3) ∧
      (∀ w ∈ r.2, w < vals.length + r.1.length) ∧
      (∀ (j : Nat) (hj : j < r.1.length), (r.1[j]'hj).valid (vals.length + j) = true) ∧
      ∀ (i : Nat), i < m →
        (evalDMGates r.1 vals).getD (r.2.getD i 0) false =
          decide (BinaryMachine.evaluate p_bit
            (pairWord (evalTemplateWord ts x) (List.replicate i true)) T_bit = some true) := by
  intro m
  refine emitRefuterBitsOn_spec (n + 2) (n + 3) n (List.range n) p_bit ts T_bit x hts vals hf ht
    (by omega) (by omega) (fun j hj => ?_) (fun j hj => ?_) m
  · have hget : (List.range n).getD j (n + 2) = j := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]
    rw [hget]; exact hinp j hj
  · have hget : (List.range n).getD j (n + 2) = j := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]
    rw [hget]; omega

/-- **Master Self-Defeat `CoCircuit n` Builder (`selfDefeatCoCircuit`):**
Given `L`, verifier `p_bit` for bit `i` of a `BMPolyTimeFn` refuter `f`, template `ts`, and
target length `m`, builds a genuine `CoCircuit n` (`witnesses = 1` dummy anchor bit) computing
`L (w_ref(x))` with `w_ref(x)[i] = decide (evaluate p_bit (pairWord (evalTemplateWord ts x) (1^i))`
`T_bit = some true)`. -/
def selfDefeatCoCircuit (n m : Nat) (L : Word → Bool) (p_bit : BinaryMachine.Program)
    (ts : List TemplateBit) (hts : templateValid n ts) (T_bit : Nat) : CoCircuit n :=
  let pre := constPreambleGates n
  let baseLen := n + 4
  let rBits := emitRefuterBits n p_bit ts T_bit baseLen m
  let len1 := baseLen + rBits.1.length
  let rTT := emitTruthTableAux (n + 2) (n + 3) L rBits.2 len1 (wordsOfLen m)
  { witnesses := 1
    circuit := {
      inputs := n + 1
      gates := pre ++ rBits.1 ++ rTT.1
      output := rTT.2
    }
    wf := by
      let dummyX := List.replicate n false
      let vals0 : Word := dummyX ++ [false, true, false, true]
      have hv0_len : vals0.length = n + 4 := by simp [vals0, dummyX]
      have hv0_f : vals0.getD (n + 2) false = false := by
        have hidx : n + 2 = dummyX.length + 2 := by simp [dummyX]
        rw [hidx, List.getD_eq_getElem?_getD]
        simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]; rfl
      have hv0_t : vals0.getD (n + 3) false = true := by
        have hidx : n + 3 = dummyX.length + 3 := by simp [dummyX]
        rw [hidx, List.getD_eq_getElem?_getD]
        simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]; rfl
      have hv0_inp : ∀ j < n, vals0.getD j false = dummyX.getD j false := fun j hj => by
        have hlt : j < dummyX.length := by simp [dummyX]; omega
        simp only [vals0, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      have hrb := emitRefuterBits_spec n p_bit ts T_bit dummyX hts vals0 hv0_f hv0_t hv0_inp
        (by omega) m
      rw [hv0_len] at hrb
      set vals1 := evalDMGates rBits.1 vals0
      have hv1_len : vals1.length = n + 4 + rBits.1.length := by rw [evalDMGates_length, hv0_len]
      have htt := emitTruthTableAux_spec (n + 2) (n + 3) L rBits.2 vals1
        (by rw [evalDMGates_getD_prefix rBits.1 vals0 (by omega), hv0_f])
        (by rw [evalDMGates_getD_prefix rBits.1 vals0 (by omega), hv0_t])
        (by omega) (by omega)
        (fun w hw => by
          have hw' : w < n + 4 + rBits.1.length := hrb.2.2.1 w hw
          omega)
        (wordsOfLen m) (fun u hu => by rw [hrb.1]; exact (mem_wordsOfLen_iff m u).mp hu)
      rw [hv1_len] at htt
      have hgl : (pre ++ rBits.1 ++ rTT.1).length = 3 + rBits.1.length + rTT.1.length := by
        simp [pre, constPreambleGates]; omega
      have hrtt_out : rTT.2 < n + 4 + rBits.1.length + rTT.1.length := htt.2.1
      refine ⟨by dsimp only; rw [hgl]; omega, fun j hj => ?_⟩
      have hj' : j < 3 + rBits.1.length + rTT.1.length := by
        dsimp only at hj; rwa [hgl] at hj
      dsimp only
      by_cases h3 : j < 3
      · rw [List.getElem_append_left (by simp [pre, constPreambleGates]; omega),
          List.getElem_append_left (by simp [pre, constPreambleGates]; omega)]
        interval_cases j
        · simp [pre, constPreambleGates, DMOp.valid]
        · simp [pre, constPreambleGates, DMOp.valid]
        · simp [pre, constPreambleGates, DMOp.valid]; omega
      · by_cases hmid : j < 3 + rBits.1.length
        · rw [List.getElem_append_left (by simp [pre, constPreambleGates]; omega),
            List.getElem_append_right (by simp [pre, constPreambleGates]; omega)]
          have hsub : j - pre.length < rBits.1.length := by simp [pre, constPreambleGates]; omega
          have hv := hrb.2.2.2.1 (j - pre.length) hsub
          have heq : n + 4 + (j - pre.length) = n + 1 + j := by
            simp [pre, constPreambleGates]; omega
          rw [heq] at hv
          exact hv
        · rw [List.getElem_append_right (by simp [pre, constPreambleGates]; omega)]
          have hsub : j - (pre ++ rBits.1).length < rTT.1.length := by
            simp [pre, constPreambleGates]; omega
          have hv := htt.2.2.1 (j - (pre ++ rBits.1).length) hsub
          have heq : n + 4 + rBits.1.length + (j - (pre ++ rBits.1).length) = n + 1 + j := by
            simp [pre, constPreambleGates]; omega
          rw [heq] at hv
          exact hv
    inputs_eq := rfl }

/-- Exact evaluation of `selfDefeatCoCircuit` on every `n`-bit word `x`. -/
theorem selfDefeatCoCircuit_eval (n m : Nat) (L : Word → Bool) (p_bit : BinaryMachine.Program)
    (ts : List TemplateBit) (hts : templateValid n ts) (T_bit : Nat)
    {x : Word} (hx : x.length = n) :
    (selfDefeatCoCircuit n m L p_bit ts hts T_bit).eval x =
      L ((List.range m).map fun i =>
        decide (BinaryMachine.evaluate p_bit
          (pairWord (evalTemplateWord ts x) (List.replicate i true)) T_bit = some true)) := by
  set targetW : Word := (List.range m).map fun i =>
    decide (BinaryMachine.evaluate p_bit
      (pairWord (evalTemplateWord ts x) (List.replicate i true)) T_bit = some true)
  have htW_len : targetW.length = m := by simp [targetW]
  have hbit_eval : ∀ (z : Word) (hz : z.length = 1),
      (selfDefeatCoCircuit n m L p_bit ts hts T_bit).circuit.eval (padWord n x ++ z) = L targetW := by
    intro z hz
    have hsplit : z = [z[0]'(by omega)] := by
      cases z with
      | nil => cases hz
      | cons b tl => cases tl with | nil => rfl | cons _ _ => cases hz
    set b := z[0]'(by omega)
    have hpad : padWord n x = x := padWord_of_length hx
    have hlen : (x ++ z).length = n + 1 := by simp [hx, hz]
    simp only [DMCircuit.eval, selfDefeatCoCircuit, hpad, padWord_of_length hlen,
      evalDMGates_append]
    rw [evalDMGates_constPreamble_exact (x ++ z) n hlen]
    have hgb : (x ++ z).getD n false = b := by
      rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hx,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [hgb, hsplit]
    set vals0 := x ++ [b] ++ [!b, false, true]
    have hv0_len : vals0.length = n + 4 := by simp [vals0, hx]
    have hv0_f : vals0.getD (n + 2) false = false := by
      have hidx : n + 2 = (x ++ [b]).length + 1 := by simp [hx]
      rw [hidx, List.getD_eq_getElem?_getD]
      simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; rfl
    have hv0_t : vals0.getD (n + 3) false = true := by
      have hidx : n + 3 = (x ++ [b]).length + 2 := by simp [hx]
      rw [hidx, List.getD_eq_getElem?_getD]
      simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; rfl
    have hv0_inp : ∀ j < n, vals0.getD j false = x.getD j false := fun j hj => by
      simp only [vals0, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : j < x.length)]
    have hrb := emitRefuterBits_spec n p_bit ts T_bit x hts vals0 hv0_f hv0_t hv0_inp (by omega) m
    rw [hv0_len] at hrb
    set rBits := emitRefuterBits n p_bit ts T_bit (n + 4) m
    set vals1 := evalDMGates rBits.1 vals0
    have hv1_len : vals1.length = n + 4 + rBits.1.length := by rw [evalDMGates_length, hv0_len]
    have htt := emitTruthTableAux_spec (n + 2) (n + 3) L rBits.2 vals1
      (by rw [evalDMGates_getD_prefix rBits.1 vals0 (by omega), hv0_f])
      (by rw [evalDMGates_getD_prefix rBits.1 vals0 (by omega), hv0_t])
      (by omega) (by omega)
      (fun w hw => by have := hrb.2.2.1 w hw; omega)
      (wordsOfLen m) (fun u hu => by rw [hrb.1]; exact (mem_wordsOfLen_iff m u).mp hu)
    rw [hv1_len] at htt
    rw [htt.2.2.2]
    have hmap_eq : List.map (fun w => vals1.getD w false) rBits.2 = targetW := by
      apply List.ext_getElem
      · simp [hrb.1, htW_len]
      · intro i hi _
        have him : i < m := by simpa [hrb.1] using hi
        have hrb_i := hrb.2.2.2.2 i him
        have hget_r : rBits.2.getD i 0 = rBits.2[i]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < rBits.2.length)]
        rw [hget_r] at hrb_i
        simp only [List.getElem_map, targetW, List.getElem_range]
        exact hrb_i
    rw [hmap_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u, _, hLu, rfl⟩; exact hLu
    · intro hLt
      exact ⟨targetW, (mem_wordsOfLen_iff m targetW).mpr htW_len, hLt, rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [CoCircuit.eval_eq_true_iff]
  constructor
  · intro hall; have := hall [false] rfl; rwa [hbit_eval [false] rfl] at this
  · intro h z hz; rwa [hbit_eval z hz]

/-- Explicit size upper bound on `selfDefeatCoCircuit`. -/
theorem selfDefeatCoCircuit_size_le (n m : Nat) (L : Word → Bool) (p_bit : BinaryMachine.Program)
    (ts : List TemplateBit) (hts : templateValid n ts) (T_bit : Nat) :
    (selfDefeatCoCircuit n m L p_bit ts hts T_bit).size ≤
      n + 4 +
      m * (2 * ts.length + m + 2 +
        1320 * (p_bit.length + (2 * ts.length + m + 2) + T_bit + 1) ^ 3) +
      2 ^ m * (2 * m + 1) := by
  let dummyX := List.replicate n false
  let vals0 : Word := dummyX ++ [false, true, false, true]
  have hv0_len : vals0.length = n + 4 := by simp [vals0, dummyX]
  have hv0_f : vals0.getD (n + 2) false = false := by
    have hidx : n + 2 = dummyX.length + 2 := by simp [dummyX]
    rw [hidx, List.getD_eq_getElem?_getD]
    simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]; rfl
  have hv0_t : vals0.getD (n + 3) false = true := by
    have hidx : n + 3 = dummyX.length + 3 := by simp [dummyX]
    rw [hidx, List.getD_eq_getElem?_getD]
    simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]; rfl
  have hv0_inp : ∀ j < n, vals0.getD j false = dummyX.getD j false := fun j hj => by
    have hlt : j < dummyX.length := by simp [dummyX]; omega
    simp only [vals0, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  have hrb := emitRefuterBits_spec n p_bit ts T_bit dummyX hts vals0 hv0_f hv0_t hv0_inp
    (by omega) m
  rw [hv0_len] at hrb
  set rBits := emitRefuterBits n p_bit ts T_bit (n + 4) m
  set vals1 := evalDMGates rBits.1 vals0
  have hv1_len : vals1.length = n + 4 + rBits.1.length := by rw [evalDMGates_length, hv0_len]
  have htt := emitTruthTableAux_spec (n + 2) (n + 3) L rBits.2 vals1
    (by rw [evalDMGates_getD_prefix rBits.1 vals0 (by omega), hv0_f])
    (by rw [evalDMGates_getD_prefix rBits.1 vals0 (by omega), hv0_t])
    (by omega) (by omega)
    (fun w hw => by have := hrb.2.2.1 w hw; omega)
    (wordsOfLen m) (fun u hu => by rw [hrb.1]; exact (mem_wordsOfLen_iff m u).mp hu)
  rw [hv1_len, wordsOfLen_length, hrb.1] at htt
  have hrb_len : rBits.1.length ≤
      m * (2 * ts.length + m + 2 +
        1320 * (p_bit.length + (2 * ts.length + m + 2) + T_bit + 1) ^ 3) := hrb.2.1
  have htt_len : (emitTruthTableAux (n + 2) (n + 3) L rBits.2 (n + 4 + rBits.1.length)
      (wordsOfLen m)).1.length ≤ 2 ^ m * (2 * m + 1) := htt.1
  change (selfDefeatCoCircuit n m L p_bit ts hts T_bit).size ≤ _
  simp only [selfDefeatCoCircuit, CoCircuit.size, constPreambleGates, List.length_append,
    List.length_cons, List.length_nil]
  change n + 1 + (3 + rBits.1.length +
    (emitTruthTableAux (n + 2) (n + 3) L rBits.2 (n + 4 + rBits.1.length) (wordsOfLen m)).1.length) ≤ _
  omega

/-- Factored polynomial-size bound helper (avoids nested `let` unfolding in Theorems 1.1 & 1.2):
bounds the single-stage `emitRefuterBitsOn` gate count by a uniform polynomial in `n + 1`. -/
private theorem refuter_stage_poly_bound
    (n m tsLen pBitLen c_bit k_bit C_ts P_ts : Nat)
    (hm : m ≤ n) (hPts1 : 1 ≤ P_ts) (hts : tsLen ≤ C_ts * (n + 1) ^ P_ts) :
    let T_bit := c_bit * (2 * tsLen + 2 + m + 1) ^ k_bit
    let C_pt := 2 * C_ts + 4
    let C_T := c_bit * (C_pt + 1) ^ k_bit
    let P_dag := max P_ts (P_ts * k_bit)
    let C_dag := pBitLen + C_pt + C_T + 1
    m * (2 * tsLen + m + 2 + 1320 * (pBitLen + (2 * tsLen + m + 2) + T_bit + 1) ^ 3) ≤
      (C_pt + 1320 * C_dag ^ 3) * (n + 1) ^ (3 * P_dag + 1) := by
  intro T_bit C_pt C_T P_dag C_dag
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have h1_Pts : 1 ≤ (n + 1) ^ P_ts := Nat.one_le_pow _ _ hn1
  have h1_Pdag : 1 ≤ (n + 1) ^ P_dag := Nat.one_le_pow _ _ hn1
  have hm_pts : m ≤ (n + 1) ^ P_ts :=
    le_trans hm (le_trans (by omega) (Nat.le_self_pow (by omega) (n + 1)))
  have h2ts : 2 * tsLen ≤ 2 * C_ts * (n + 1) ^ P_ts := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hts
  have hpt_le : 2 * tsLen + m + 2 ≤ C_pt * (n + 1) ^ P_ts := by
    have hd : C_pt * (n + 1) ^ P_ts =
        2 * C_ts * (n + 1) ^ P_ts + (n + 1) ^ P_ts + 3 * (n + 1) ^ P_ts := by
      dsimp only [C_pt]; ring
    omega
  have hT_le : T_bit ≤ C_T * (n + 1) ^ (P_ts * k_bit) := by
    have harg : 2 * tsLen + 2 + m + 1 ≤ (C_pt + 1) * (n + 1) ^ P_ts := by
      have : (C_pt + 1) * (n + 1) ^ P_ts = C_pt * (n + 1) ^ P_ts + (n + 1) ^ P_ts := by ring
      omega
    calc T_bit = c_bit * (2 * tsLen + 2 + m + 1) ^ k_bit := rfl
      _ ≤ c_bit * ((C_pt + 1) * (n + 1) ^ P_ts) ^ k_bit :=
          Nat.mul_le_mul_left c_bit (Nat.pow_le_pow_left harg k_bit)
      _ = C_T * (n + 1) ^ (P_ts * k_bit) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]; dsimp only [C_T]; ring
  have hdag_arg : pBitLen + (2 * tsLen + m + 2) + T_bit + 1 ≤ C_dag * (n + 1) ^ P_dag := by
    have hp1 : pBitLen + 1 ≤ (pBitLen + 1) * (n + 1) ^ P_dag :=
      Nat.le_mul_of_pos_right _ h1_Pdag
    have hpt2 : 2 * tsLen + m + 2 ≤ C_pt * (n + 1) ^ P_dag :=
      le_trans hpt_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
    have hT2 : T_bit ≤ C_T * (n + 1) ^ P_dag :=
      le_trans hT_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_right _ _)))
    have hd : C_dag * (n + 1) ^ P_dag =
        (pBitLen + 1) * (n + 1) ^ P_dag + C_pt * (n + 1) ^ P_dag + C_T * (n + 1) ^ P_dag := by
      dsimp only [C_dag]; ring
    omega
  have hcube : (pBitLen + (2 * tsLen + m + 2) + T_bit + 1) ^ 3 ≤
      C_dag ^ 3 * (n + 1) ^ (3 * P_dag) := by
    calc _ ≤ (C_dag * (n + 1) ^ P_dag) ^ 3 := Nat.pow_le_pow_left hdag_arg 3
      _ = C_dag ^ 3 * ((n + 1) ^ P_dag) ^ 3 := Nat.mul_pow _ _ _
      _ = C_dag ^ 3 * (n + 1) ^ (3 * P_dag) := by rw [← Nat.pow_mul, Nat.mul_comm P_dag 3]
  have h1320 := Nat.mul_le_mul_left 1320 hcube
  have hpt3 : 2 * tsLen + m + 2 ≤ C_pt * (n + 1) ^ (3 * P_dag) := by
    have hle : P_ts ≤ 3 * P_dag := le_trans (le_max_left P_ts (P_ts * k_bit)) (by omega)
    exact le_trans hpt_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 hle))
  have hinner : 2 * tsLen + m + 2 + 1320 * (pBitLen + (2 * tsLen + m + 2) + T_bit + 1) ^ 3 ≤
      (C_pt + 1320 * C_dag ^ 3) * (n + 1) ^ (3 * P_dag) := by
    have hd : (C_pt + 1320 * C_dag ^ 3) * (n + 1) ^ (3 * P_dag) =
        C_pt * (n + 1) ^ (3 * P_dag) + 1320 * (C_dag ^ 3 * (n + 1) ^ (3 * P_dag)) := by ring
    omega
  calc m * (2 * tsLen + m + 2 + 1320 * (pBitLen + (2 * tsLen + m + 2) + T_bit + 1) ^ 3)
      ≤ (n + 1) * ((C_pt + 1320 * C_dag ^ 3) * (n + 1) ^ (3 * P_dag)) :=
        Nat.mul_le_mul (by omega) hinner
    _ = (C_pt + 1320 * C_dag ^ 3) * (n + 1) ^ (3 * P_dag + 1) := by
        rw [Nat.pow_succ]; ring

/-- Factored uniform `tmplCoCircuit` size and encoding-template length bounds for an `InNP` verifier. -/
private theorem tmplCoCircuit_uniform_bounds
    (pL : BinaryMachine.Program) (cwL kwL ctL ktL n m : Nat) (hm : m ≤ n) :
    let K := max (max kwL ktL) 1
    let B0 := pL.length + cwL + ctL + 2
    let C_sz := 1320 * (4 * B0) ^ 3 + B0 + 7
    let wLen := cwL * (n + 1) ^ kwL
    let tLen := ctL * (n + 1) ^ ktL
    (∀ (x : Word) (hx : x.length = n),
      (tmplCoCircuit pL n wLen tLen m x hx).size ≤ C_sz * (n + 1) ^ (3 * K)) ∧
    (tmplCoCircuitEncodeTemplate pL n wLen tLen m).length ≤
      (6 * (C_sz + 2) ^ 2 + 1) * (n + 1) ^ (6 * K) := by
  intro K B0 C_sz wLen tLen
  have hD_sz_n : ∀ (x : Word) (hx : x.length = n),
      (tmplCoCircuit pL n wLen tLen m x hx).size ≤ C_sz * (n + 1) ^ (3 * K) := by
    intro x hx
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hK1 : 1 ≤ K := le_max_right _ _
    have h1K : 1 ≤ (n + 1) ^ K := Nat.one_le_pow K (n + 1) hn1
    have hkw : (n + 1) ^ kwL ≤ (n + 1) ^ K :=
      Nat.pow_le_pow_right hn1 (le_trans (le_max_left _ _) (le_max_left _ _))
    have hkt : (n + 1) ^ ktL ≤ (n + 1) ^ K :=
      Nat.pow_le_pow_right hn1 (le_trans (le_max_right _ _) (le_max_left _ _))
    have hbase : pL.length + n + wLen + tLen + 1 ≤ (4 * B0) * (n + 1) ^ K := by
      have hp1 : pL.length + 1 ≤ B0 * (n + 1) ^ K :=
        le_trans (by dsimp only [B0]; omega) (Nat.le_mul_of_pos_right B0 h1K)
      have hcw1 : wLen ≤ B0 * (n + 1) ^ K :=
        Nat.mul_le_mul (by dsimp only [B0]; omega) hkw
      have hct1 : tLen ≤ B0 * (n + 1) ^ K :=
        Nat.mul_le_mul (by dsimp only [B0]; omega) hkt
      have hnB : n ≤ B0 * (n + 1) ^ K :=
        le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (n + 1)))
          (Nat.le_mul_of_pos_left _ (by dsimp only [B0]; omega))
      have hsum : (4 * B0) * (n + 1) ^ K =
          B0 * (n + 1) ^ K + B0 * (n + 1) ^ K + B0 * (n + 1) ^ K + B0 * (n + 1) ^ K := by ring
      omega
    have hcube : (pL.length + n + wLen + tLen + 1) ^ 3 ≤ (4 * B0) ^ 3 * (n + 1) ^ (3 * K) := by
      calc _ ≤ ((4 * B0) * (n + 1) ^ K) ^ 3 := Nat.pow_le_pow_left hbase 3
        _ = (4 * B0) ^ 3 * ((n + 1) ^ K) ^ 3 := Nat.mul_pow _ _ _
        _ = (4 * B0) ^ 3 * (n + 1) ^ (3 * K) := by rw [← Nat.pow_mul, Nat.mul_comm K 3]
    have h1320 := Nat.mul_le_mul_left 1320 hcube
    have hsz := tmplCoCircuit_size_le pL n wLen tLen m x hx
    have hK3 : (n + 1) ^ K ≤ (n + 1) ^ (3 * K) := Nat.pow_le_pow_right hn1 (by omega)
    have h1_3K : 1 ≤ (n + 1) ^ (3 * K) := Nat.one_le_pow _ _ hn1
    have hmw : m + n + wLen + 5 ≤ (B0 + 7) * (n + 1) ^ (3 * K) := by
      have hm_le : m ≤ (n + 1) ^ (3 * K) :=
        le_trans hm (le_trans (by omega) (Nat.le_self_pow (by omega) (n + 1)))
      have hn_le : n ≤ (n + 1) ^ (3 * K) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) (n + 1))
      have hcw_le : wLen ≤ B0 * (n + 1) ^ (3 * K) :=
        le_trans (Nat.mul_le_mul (by dsimp only [B0]; omega) hkw) (Nat.mul_le_mul_left _ hK3)
      have h5 : 5 ≤ 5 * (n + 1) ^ (3 * K) := Nat.le_mul_of_pos_right 5 h1_3K
      have hdist : (B0 + 7) * (n + 1) ^ (3 * K) =
          B0 * (n + 1) ^ (3 * K) + (n + 1) ^ (3 * K) + (n + 1) ^ (3 * K) +
          5 * (n + 1) ^ (3 * K) := by ring
      omega
    have hdist2 : C_sz * (n + 1) ^ (3 * K) =
        1320 * ((4 * B0) ^ 3 * (n + 1) ^ (3 * K)) + (B0 + 7) * (n + 1) ^ (3 * K) := by
      dsimp only [C_sz]; ring
    omega
  refine ⟨hD_sz_n, ?_⟩
  let x0 := List.replicate n false
  have hx0 : x0.length = n := List.length_replicate
  have heq := evalTemplateWord_tmplCoCircuitEncode pL n wLen tLen m x0 hx0
  have hlen_eq : (tmplCoCircuitEncodeTemplate pL n wLen tLen m).length =
      (tmplCoCircuit pL n wLen tLen m x0 hx0).encode.length + 1 := by
    have := congrArg List.length heq
    simpa [evalTemplateWord] using this
  rw [hlen_eq]
  have h1 := hD_sz_n x0 hx0
  have h1_3K : 1 ≤ (n + 1) ^ (3 * K) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have h1_6K : 1 ≤ (n + 1) ^ (6 * K) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hD1 : (tmplCoCircuit pL n wLen tLen m x0 hx0).size + 1 ≤ (C_sz + 1) * (n + 1) ^ (3 * K) := by
    have : (C_sz + 1) * (n + 1) ^ (3 * K) = C_sz * (n + 1) ^ (3 * K) + (n + 1) ^ (3 * K) := by ring
    omega
  have henc := CoCircuit.encode_length_le (tmplCoCircuit pL n wLen tLen m x0 hx0)
  have hsq : 6 * ((tmplCoCircuit pL n wLen tLen m x0 hx0).size + 1) ^ 2 ≤
      6 * (C_sz + 2) ^ 2 * (n + 1) ^ (6 * K) := by
    calc 6 * ((tmplCoCircuit pL n wLen tLen m x0 hx0).size + 1) ^ 2
        ≤ 6 * ((C_sz + 1) * (n + 1) ^ (3 * K)) ^ 2 :=
          Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hD1 2)
      _ = 6 * (C_sz + 1) ^ 2 * (n + 1) ^ (6 * K) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]; ring
      _ ≤ 6 * (C_sz + 2) ^ 2 * (n + 1) ^ (6 * K) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2))
  have hdist : (6 * (C_sz + 2) ^ 2 + 1) * (n + 1) ^ (6 * K) =
      6 * (C_sz + 2) ^ 2 * (n + 1) ^ (6 * K) + (n + 1) ^ (6 * K) := by ring
  omega

/-- Opaque existential package of uniform polynomial bounds for `tmplCoCircuit` and single-stage
`emitRefuterBitsOn` (prevents nested `let`-expansion in Theorems 1.1 & 1.2). -/
private theorem stage_poly_params_exist
    (pL : BinaryMachine.Program) (cwL kwL ctL ktL : Nat)
    (p_bit : BinaryMachine.Program) (c_bit k_bit : Nat) :
    ∃ (C_sz K C_st P_st : Nat), 1 ≤ K ∧ 1 ≤ P_st ∧
      ∀ (n m : Nat), m ≤ n →
        let wLen := cwL * (n + 1) ^ kwL
        let tLen := ctL * (n + 1) ^ ktL
        let ts := tmplCoCircuitEncodeTemplate pL n wLen tLen m
        let T_bit := c_bit * (2 * ts.length + 2 + m + 1) ^ k_bit
        (∀ (x : Word) (hx : x.length = n),
          (tmplCoCircuit pL n wLen tLen m x hx).size ≤ C_sz * (n + 1) ^ (3 * K)) ∧
        m * (2 * ts.length + m + 2 +
          1320 * (p_bit.length + (2 * ts.length + m + 2) + T_bit + 1) ^ 3) ≤
          C_st * (n + 1) ^ P_st := by
  let K : Nat := max (max kwL ktL) 1
  let B0 : Nat := pL.length + cwL + ctL + 2
  let C_sz : Nat := 1320 * (4 * B0) ^ 3 + B0 + 7
  let C_ts : Nat := 6 * (C_sz + 2) ^ 2 + 1
  let P_ts : Nat := 6 * K
  let C_pt : Nat := 2 * C_ts + 4
  let C_T : Nat := c_bit * (C_pt + 1) ^ k_bit
  let P_dag : Nat := max P_ts (P_ts * k_bit)
  let C_dag : Nat := p_bit.length + C_pt + C_T + 1
  let C_st : Nat := C_pt + 1320 * C_dag ^ 3
  let P_st : Nat := 3 * P_dag + 1
  refine ⟨C_sz, K, C_st, P_st, by dsimp only [K]; omega, by dsimp only [P_st]; omega, fun n m hm => ?_⟩
  obtain ⟨hD, hts⟩ := tmplCoCircuit_uniform_bounds pL cwL kwL ctL ktL n m hm
  have hPts1 : 1 ≤ P_ts := by dsimp only [P_ts, K]; omega
  exact ⟨hD, refuter_stage_poly_bound n m _ p_bit.length c_bit k_bit C_ts P_ts hm hPts1 hts⟩

/-- Factored single-stage refuter bit evaluation lemma (zero `set` unfolding in callers):
when `p_bit` computes bit `i` of `f`, evaluating `p_bit` across `i = 0 .. m - 1` on
`pairWord (evalTemplateWord ts x) (1^i)` reconstructs `padWord m (f (Dx.encode ++ [true]))`,
and refutation `Dx.eval w ≠ L w` forces `L w = L x`. -/
private theorem padWord_getElem (raw : Word) {m i : Nat} (hi : i < m) :
    (padWord m raw).get ⟨i, by rw [padWord_length]; exact hi⟩ = raw.getD i false := by
  have hpg := padWord_getD hi raw
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [padWord_length]; exact hi),
    Option.getD_some] at hpg
  exact hpg

private theorem refuter_stage_bit_eval
    (L : Word → Bool) (pL : BinaryMachine.Program) (cwL kwL ctL ktL : Nat)
    (hVL : ∀ x : Word, L x = true ↔
      ∃ z : Word, z.length = cwL * (x.length + 1) ^ kwL ∧
        BinaryMachine.evaluate pL (x ++ z) (ctL * (x.length + 1) ^ ktL) = some true)
    (f : Word → Word) (p_bit : BinaryMachine.Program) (c_bit k_bit : Nat)
    (hp_bit : ∀ z : Word, BinaryMachine.evaluate p_bit z (c_bit * (z.length + 1) ^ k_bit) =
      some ((f (fstWord z)).getD (sndWord z).length false))
    (n m : Nat) (x : Word) (hx : x.length = n)
    (hne : let Dx := tmplCoCircuit pL n (cwL * (n + 1) ^ kwL) (ctL * (n + 1) ^ ktL) m x hx
      let raw := f (Dx.encode ++ [true])
      let w := raw.take m ++ List.replicate (m - raw.length) false
      Dx.eval w ≠ L w) :
    let wLen := cwL * (n + 1) ^ kwL
    let tLen := ctL * (n + 1) ^ ktL
    let ts := tmplCoCircuitEncodeTemplate pL n wLen tLen m
    let T_bit := c_bit * (2 * ts.length + 2 + m + 1) ^ k_bit
    L ((List.range m).map fun i =>
      decide (BinaryMachine.evaluate p_bit
        (pairWord (evalTemplateWord ts x) (List.replicate i true)) T_bit = some true)) = L x := by
  intro wLen tLen ts T_bit
  obtain ⟨Dx, hDx_eq⟩ :
      ∃ Dx : CoCircuit m, Dx = tmplCoCircuit pL n wLen tLen m x hx := ⟨_, rfl⟩
  obtain ⟨raw, hraw_eq⟩ : ∃ raw : Word, raw = f (Dx.encode ++ [true]) := ⟨_, rfl⟩
  obtain ⟨ts_eval, hts_eval⟩ : ∃ u : Word, u = evalTemplateWord ts x := ⟨_, rfl⟩
  obtain ⟨Tb, hTb⟩ : ∃ Tb : Nat, Tb = T_bit := ⟨_, rfl⟩
  have hts_len : ts_eval.length = ts.length := by rw [hts_eval]; simp [evalTemplateWord]
  have hts_eq : ts_eval = Dx.encode ++ [true] := by
    rw [hts_eval, hDx_eq]
    exact evalTemplateWord_tmplCoCircuitEncode pL n wLen tLen m x hx
  let w : Word := padWord m raw
  have hw_eq : ((List.range m).map fun i =>
      decide (BinaryMachine.evaluate p_bit
        (pairWord ts_eval (List.replicate i true)) Tb = some true)) = w := by
    apply List.ext_getElem
    · simp [w, padWord_length]
    · intro i hi _
      have him : i < m := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      have hp_len : (pairWord ts_eval (List.replicate i true)).length ≤
          2 * ts.length + 2 + m := by
        rw [pairWord_length, List.length_replicate, hts_len]
        omega
      have hT_ge : c_bit * ((pairWord ts_eval (List.replicate i true)).length + 1) ^ k_bit ≤ Tb := by
        rw [hTb]
        exact Nat.mul_le_mul_left c_bit (Nat.pow_le_pow_left (by omega) k_bit)
      have hev_base := hp_bit (pairWord ts_eval (List.replicate i true))
      rw [fstWord_pairWord, sndWord_pairWord, List.length_replicate] at hev_base
      conv_rhs at hev_base => rw [hts_eq, ← hraw_eq]
      have hev_T : BinaryMachine.evaluate p_bit
          (pairWord ts_eval (List.replicate i true)) Tb = some (raw.getD i false) := by
        obtain ⟨t, ht, final, hex, hho⟩ := (BinaryMachine.evaluate_spec _ _ _ _).mp hev_base
        exact (BinaryMachine.evaluate_spec _ _ _ _).mpr ⟨t, le_trans ht hT_ge, final, hex, hho⟩
      rw [hev_T]
      have hget : w[i]'(by simp [w, padWord_length]; exact him) = raw.getD i false :=
        padWord_getElem raw him
      rw [hget]
      cases raw.getD i false <;> rfl
  have hLw_eq : L w = L x := by
    have hDx_not : Dx.eval w = !(L x) := by
      apply Bool.eq_iff_iff.mpr
      rw [hDx_eq, tmplCoCircuit_eval pL n wLen tLen m x hx w]
      have hVx := hVL x
      rw [hx] at hVx
      rw [← hVx]
      cases L x <;> simp
    have hne' : Dx.eval w ≠ L w := by
      simpa only [hDx_eq, hraw_eq, w, padWord] using hne
    rw [hDx_not] at hne'
    cases hLw : L w <;> cases hLx : L x <;> simp [hLw, hLx] at hne' ⊢
  rw [← hts_eval, ← hTb]
  exact (congrArg L hw_eq).trans hLw_eq

/-- **CLO '25 Theorem 1.1 — Unconditional `IS¹₂` Unprovability (`clo25_thm11_is12_unconditional_unprovability`):**
For EVERY `L ∈ SATCertificate.InNP`, EVERY `δ : ℝ` satisfying the strict subexponential side-condition
**`0 < δ < 1`**, and EVERY threshold `n₀ : Nat`:
`IS¹₂` unconditionally CANNOT prove `L ∉ coNSIZE[2^{n^δ}]` (`IsEmpty (IS12CoCircuitLBProof L δ n₀)`),
with **ZERO** cryptographic PRG/PRF or unproven complexity assumptions! -/
theorem clo25_thm11_is12_unconditional_unprovability
    (L : Word → Bool) (hL : SATCertificate.InNP L)
    (δ : ℝ) (hδ0 : 0 < δ) (_hδ1 : δ < 1) (n₀ : Nat) :
    IsEmpty (IS12CoCircuitLBProof L δ n₀) := by
  refine ⟨fun P => ?_⟩
  rcases hL with ⟨pL, cwL, kwL, ctL, ktL, hVL⟩
  obtain ⟨f, hf_bm, hf_spec⟩ := is12_coCircuit_lb_extracts_bm_refuter P
  obtain ⟨p_bit, c_bit, k_bit, hp_bit⟩ := bmPolyTimeFn_nthBit_inP hf_bm
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (2 / δ)
  obtain ⟨r, hr1, hr_lt⟩ : ∃ r : Nat, 1 ≤ r ∧ (1 : ℝ) / (r : ℝ) < δ := by
    refine ⟨max 2 r₀, by omega, ?_⟩
    have hr_gt : 2 / δ < ((max 2 r₀ : Nat) : ℝ) :=
      lt_of_lt_of_le hr₀ (by exact_mod_cast le_max_right 2 r₀)
    have hr_pos : (0 : ℝ) < ((max 2 r₀ : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < max 2 r₀)
    have h1 := (div_lt_iff₀ hδ0).mp hr_gt
    exact (div_lt_iff₀ hr_pos).mpr (by linarith)
  obtain ⟨C_sz, K, C_st, P_st, _hK1, hPst1, hstage⟩ :=
    stage_poly_params_exist pL cwL kwL ctL ktL p_bit c_bit k_bit
  obtain ⟨M_sz, hM_sz⟩ := poly_le_two_pow_rpow C_sz (3 * K * r) hδ0
  obtain ⟨N_poly, hN_poly⟩ := poly_le_two_pow_rpow (2 * (5 + C_st)) P_st hδ0
  obtain ⟨N_exp, hN_exp⟩ := rpow_dominates_smaller_rpow (α := (1 : ℝ) / (r : ℝ)) (β := δ)
    (by positivity) hr_lt (5 : ℝ)
  obtain ⟨n, hn_n0, hn_Mreq, hn_poly, hn_exp, hn_ge2r⟩ :
      ∃ n : Nat, n₀ ≤ n ∧ (max n₀ M_sz) ^ r ≤ n ∧ N_poly ≤ n ∧ N_exp ≤ n ∧ 2 ^ r ≤ n := by
    refine ⟨max (max n₀ ((max n₀ M_sz) ^ r)) (max (max N_poly N_exp) (2 ^ r)), ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨m, hm_eq⟩ : ∃ m : Nat, m = intRoot r n := ⟨intRoot r n, rfl⟩
  have hm_req : max n₀ M_sz ≤ m := hm_eq ▸ intRoot_ge_of_pow_le hr1 hn_Mreq
  have hm_n0 : n₀ ≤ m := le_trans (le_max_left _ _) hm_req
  have hm_Msz : M_sz ≤ m := le_trans (le_max_right _ _) hm_req
  have hm_ge2 : 2 ≤ m := hm_eq ▸ intRoot_ge_of_pow_le hr1 hn_ge2r
  have hm_le_n : m ≤ n := hm_eq ▸ le_trans (Nat.le_self_pow (by omega) _) (intRoot_pow_le hr1 n)
  obtain ⟨hD_sz_n, hstage_n⟩ := hstage n m hm_le_n
  set wLen := cwL * (n + 1) ^ kwL
  set tLen := ctL * (n + 1) ^ ktL
  set ts := tmplCoCircuitEncodeTemplate pL n wLen tLen m
  have hts_val : templateValid n ts := tmplCoCircuitEncodeTemplate_valid pL n wLen tLen m
  set T_bit : Nat := c_bit * (2 * ts.length + 2 + m + 1) ^ k_bit
  have hD_sz_m : ∀ (x : Word) (hx : x.length = n),
      ((tmplCoCircuit pL n wLen tLen m x hx).size : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ) := by
    intro x hx
    have hn1_le : n + 1 ≤ (m + 1) ^ r := hm_eq ▸ lt_succ_intRoot_pow hr1 n
    have hpow : (n + 1) ^ (3 * K) ≤ (m + 1) ^ (3 * K * r) := by
      calc (n + 1) ^ (3 * K) ≤ ((m + 1) ^ r) ^ (3 * K) := Nat.pow_le_pow_left hn1_le _
        _ = (m + 1) ^ (3 * K * r) := by rw [← Nat.pow_mul, Nat.mul_comm r (3 * K)]
    have h1 := le_trans (hD_sz_n x hx) (Nat.mul_le_mul_left C_sz hpow)
    exact le_trans (by exact_mod_cast h1) (hM_sz m hm_Msz)
  let B_n : CoCircuit n := selfDefeatCoCircuit n m L p_bit ts hts_val T_bit
  have hBn_eval : ∀ x : Word, x.length = n → B_n.eval x = L x := by
    intro x hx
    rw [selfDefeatCoCircuit_eval n m L p_bit ts hts_val T_bit hx]
    obtain ⟨_, hne⟩ := hf_spec m hm_n0 (tmplCoCircuit pL n wLen tLen m x hx) (hD_sz_m x hx)
    exact refuter_stage_bit_eval L pL cwL kwL ctL ktL hVL f p_bit c_bit k_bit hp_bit n m x hx hne
  have hBn_sz : (B_n.size : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ δ) := by
    have hsz := selfDefeatCoCircuit_size_le n m L p_bit ts hts_val T_bit
    have hn4 : n + 4 ≤ 5 * (n + 1) ^ P_st := by
      have : n + 1 ≤ (n + 1) ^ P_st := Nat.le_self_pow (by omega) (n + 1)
      omega
    have hpoly_part : n + 4 + m * (2 * ts.length + m + 2 +
        1320 * (p_bit.length + (2 * ts.length + m + 2) + T_bit + 1) ^ 3) ≤
        (5 + C_st) * (n + 1) ^ P_st := by
      rw [Nat.add_mul]
      exact Nat.add_le_add hn4 hstage_n
    have hpoly_half : (((5 + C_st) * (n + 1) ^ P_st : Nat) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ δ) / 2 := by
      have h := hN_poly n hn_poly
      push_cast at h ⊢
      linarith
    have hexp_half : ((2 ^ m * (2 * m + 1) : Nat) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ δ) / 2 := by
      have h2m1 : 2 * m + 1 ≤ 2 ^ (2 * m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      have hprod : 2 ^ m * (2 * m + 1) ≤ 2 ^ (3 * m + 1) := by
        calc 2 ^ m * (2 * m + 1) ≤ 2 ^ m * 2 ^ (2 * m + 1) := Nat.mul_le_mul_left _ h2m1
          _ = 2 ^ (3 * m + 1) := by rw [← Nat.pow_add]; congr 1; omega
      have hprod2 : 2 * (2 ^ m * (2 * m + 1)) ≤ 2 ^ (3 * m + 2) := by
        calc 2 * (2 ^ m * (2 * m + 1)) ≤ 2 * 2 ^ (3 * m + 1) := Nat.mul_le_mul_left 2 hprod
          _ = 2 ^ (3 * m + 2) := by
            rw [show 3 * m + 2 = (3 * m + 1) + 1 by omega, Nat.pow_succ]; ring
      have hm_rpow : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := hm_eq ▸ intRoot_le_rpow hr1 n
      have h3m2 : ((3 * m + 2 : Nat) : ℝ) ≤ (5 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
        have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
        push_cast
        linarith
      have hexp_le : ((3 * m + 2 : Nat) : ℝ) ≤ (n : ℝ) ^ δ := le_trans h3m2 (hN_exp n hn_exp)
      have hpow_r : ((2 ^ (3 * m + 2) : Nat) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ δ) := by
        have hcast : ((2 ^ (3 * m + 2) : Nat) : ℝ) = (2 : ℝ) ^ ((3 * m + 2 : Nat) : ℝ) := by
          rw [Real.rpow_natCast]; norm_cast
        rw [hcast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      have hprod2_r : 2 * ((2 ^ m * (2 * m + 1) : Nat) : ℝ) ≤ ((2 ^ (3 * m + 2) : Nat) : ℝ) := by
        exact_mod_cast hprod2
      linarith
    have htot_r : (B_n.size : ℝ) ≤
        (((5 + C_st) * (n + 1) ^ P_st : Nat) : ℝ) + ((2 ^ m * (2 * m + 1) : Nat) : ℝ) := by
      have : B_n.size ≤ (5 + C_st) * (n + 1) ^ P_st + 2 ^ m * (2 * m + 1) := le_trans hsz (by omega)
      exact_mod_cast this
    linarith
  obtain ⟨hw_len, hne⟩ := hf_spec n hn_n0 B_n hBn_sz
  exact hne (hBn_eval _ hw_len)

/-- Concrete `IS¹₂` proof structure for polynomial-size circuit lower bounds `L ∉ coNSIZE[n^k]`. -/
structure IS12PolyCoCircuitLBProof (L : Word → Bool) (k n₀ : Nat) : Type where
  -- Cut-signature flag of the `IS12Gen` derivation.
  cutSig : Bool
  -- `PIND` mode of the `IS12Gen` derivation.
  pm : PindMode
  -- Bounding `PV₁` term on counterexample witnesses.
  boundTerm : PV1Term false 1
  -- Bounded formula asserting `CoCircuit` error against `L`.
  errorForm : BussForm 2
  -- Concrete `IS¹₂` sequent derivation.
  deriv : IS12Gen true cutSig pm [] (.exB boundTerm errorForm)
  -- Standard-model adequacy on all `CoCircuit n` of size `≤ n ^ k` (`n ≥ n₀`).
  adequate : ∀ (n : Nat), n₀ ≤ n → ∀ (D : CoCircuit n), D.size ≤ n ^ k →
    ∀ y : Nat, Sat (consEnv y (fun _ => bitsToNat (D.encode ++ [true]))) errorForm →
      let w := (natToBits y).take n ++ List.replicate (n - (natToBits y).length) false
      w.length = n ∧ D.eval w ≠ L w

/-- Iterated halving circuit chain for CLO '25 Theorem 1.2 (Lemma 6): repeatedly halves input
length `ℓ ↦ ℓ / 2` via `emitRefuterBitsOn` until `ℓ < 2 * M₀`. -/
def emitHalvingChain (fWire tWire M₀ : Nat) (pL : BinaryMachine.Program) (cwL kwL ctL ktL : Nat)
    (p_bit : BinaryMachine.Program) (c_bit k_bit : Nat) :
    Nat → Nat → List Nat → List DMOp × List Nat
  | 0, _, inWires => ([], inWires)
  | d + 1, curLen, inWires =>
      let ℓ := inWires.length
      if ℓ < 2 * M₀ then ([], inWires)
      else
        let m := ℓ / 2
        let ts := tmplCoCircuitEncodeTemplate pL ℓ (cwL * (ℓ + 1) ^ kwL) (ctL * (ℓ + 1) ^ ktL) m
        let T_bit := c_bit * (2 * ts.length + 2 + m + 1) ^ k_bit
        let (gStep, outWires) := emitRefuterBitsOn fWire tWire inWires p_bit ts T_bit curLen m
        let (gRest, finalWires) := emitHalvingChain fWire tWire M₀ pL cwL kwL ctL ktL
          p_bit c_bit k_bit d (curLen + gStep.length) outWires
        (gStep ++ gRest, finalWires)

private theorem emitHalvingChain_spec
    (fWire tWire M₀ : Nat) (hM₀ : 1 ≤ M₀)
    (L : Word → Bool) (pL : BinaryMachine.Program) (cwL kwL ctL ktL : Nat)
    (hVL : ∀ x : Word, L x = true ↔
      ∃ z : Word, z.length = cwL * (x.length + 1) ^ kwL ∧
        BinaryMachine.evaluate pL (x ++ z) (ctL * (x.length + 1) ^ ktL) = some true)
    (f₁ : Word → Word) (p_bit : BinaryMachine.Program) (c_bit k_bit : Nat)
    (hp_bit : ∀ z : Word, BinaryMachine.evaluate p_bit z (c_bit * (z.length + 1) ^ k_bit) =
      some ((f₁ (fstWord z)).getD (sndWord z).length false))
    (k₁ C_sz K C_st P_st : Nat)
    (hstage : ∀ (ℓ m : Nat), m ≤ ℓ →
      let wLen := cwL * (ℓ + 1) ^ kwL
      let tLen := ctL * (ℓ + 1) ^ ktL
      let ts := tmplCoCircuitEncodeTemplate pL ℓ wLen tLen m
      let T_bit := c_bit * (2 * ts.length + 2 + m + 1) ^ k_bit
      (∀ (x : Word) (hx : x.length = ℓ),
        (tmplCoCircuit pL ℓ wLen tLen m x hx).size ≤ C_sz * (ℓ + 1) ^ (3 * K)) ∧
      m * (2 * ts.length + m + 2 +
        1320 * (p_bit.length + (2 * ts.length + m + 2) + T_bit + 1) ^ 3) ≤
        C_st * (ℓ + 1) ^ P_st)
    (hf₁_spec : ∀ (m : Nat), M₀ ≤ m → ∀ (D : CoCircuit m), D.size ≤ m ^ k₁ →
      let raw := f₁ (D.encode ++ [true])
      let w := raw.take m ++ List.replicate (m - raw.length) false
      w.length = m ∧ D.eval w ≠ L w)
    (hsz_dom : ∀ (ℓ : Nat), 2 * M₀ ≤ ℓ → C_sz * (ℓ + 1) ^ (3 * K) ≤ (ℓ / 2) ^ k₁) :
    ∀ (d : Nat) (inWires : List Nat) (vals : Word),
      vals.getD fWire false = false → vals.getD tWire false = true →
      fWire < vals.length → tWire < vals.length →
      (∀ w ∈ inWires, w < vals.length) →
      let r := emitHalvingChain fWire tWire M₀ pL cwL kwL ctL ktL p_bit c_bit k_bit
        d vals.length inWires
      r.1.length ≤ d * (C_st * (inWires.length + 1) ^ P_st) ∧
      (inWires.length ≤ d → r.2.length < 2 * M₀) ∧
      (∀ w ∈ r.2, w < vals.length + r.1.length) ∧
      (∀ (j : Nat) (hj : j < r.1.length), (r.1[j]'hj).valid (vals.length + j) = true) ∧
      L (r.2.map fun w => (evalDMGates r.1 vals).getD w false) =
        L (inWires.map fun w => vals.getD w false) := by
  intro d
  induction d with
  | zero =>
      intro inWires vals _ _ _ _ hinb
      dsimp only [emitHalvingChain]
      exact ⟨Nat.zero_le _, (fun h => by omega), hinb, (fun _ h => by cases h), rfl⟩
  | succ d ih =>
      intro inWires vals hf ht hfb htb hinb
      by_cases hlt : inWires.length < 2 * M₀
      · have hdef : emitHalvingChain fWire tWire M₀ pL cwL kwL ctL ktL p_bit c_bit k_bit
            (d + 1) vals.length inWires = ([], inWires) := by
          unfold emitHalvingChain; simp only [hlt, ↓reduceIte]
        dsimp only; rw [hdef]
        exact ⟨Nat.zero_le _, (fun _ => hlt), hinb, (fun _ h => by cases h), rfl⟩
      · have hge : 2 * M₀ ≤ inWires.length := Nat.le_of_not_lt hlt
        let ℓ := inWires.length
        let m := ℓ / 2
        have hm_le : m ≤ ℓ := Nat.div_le_self ℓ 2
        have hm_ge : M₀ ≤ m := by dsimp only [m, ℓ]; omega
        let x : Word := inWires.map fun w => vals.getD w false
        have hx_len : x.length = ℓ := by simp [x, ℓ]
        let wLen := cwL * (ℓ + 1) ^ kwL
        let tLen := ctL * (ℓ + 1) ^ ktL
        let ts := tmplCoCircuitEncodeTemplate pL ℓ wLen tLen m
        have hts_val : templateValid ℓ ts := tmplCoCircuitEncodeTemplate_valid pL ℓ wLen tLen m
        let T_bit := c_bit * (2 * ts.length + 2 + m + 1) ^ k_bit
        let rStep := emitRefuterBitsOn fWire tWire inWires p_bit ts T_bit vals.length m
        let rRest := emitHalvingChain fWire tWire M₀ pL cwL kwL ctL ktL p_bit c_bit k_bit
          d (vals.length + rStep.1.length) rStep.2
        have hdef : emitHalvingChain fWire tWire M₀ pL cwL kwL ctL ktL p_bit c_bit k_bit
            (d + 1) vals.length inWires = (rStep.1 ++ rRest.1, rRest.2) := by
          unfold emitHalvingChain; simp only [hlt, ↓reduceIte]; rfl
        dsimp only; rw [hdef]
        have hinp_x : ∀ j < ℓ, vals.getD (inWires.getD j fWire) false = x.getD j false := by
          intro j hj
          have hj_in : j < inWires.length := hj
          simp only [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_in,
            List.getElem?_map, Option.map_some, Option.getD_some]
        have hinb_x : ∀ j < ℓ, inWires.getD j fWire < vals.length := by
          intro j hj
          have hj_in : j < inWires.length := hj
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_in, Option.getD_some]
          exact hinb _ (List.getElem_mem hj_in)
        have hrb := emitRefuterBitsOn_spec fWire tWire ℓ inWires p_bit ts T_bit x hts_val
          vals hf ht hfb htb hinp_x hinb_x m
        have hrb_len : rStep.2.length = m := hrb.1
        have hrb_lt : ∀ w ∈ rStep.2, w < vals.length + rStep.1.length := hrb.2.2.1
        let vals1 := evalDMGates rStep.1 vals
        have hv1_len : vals1.length = vals.length + rStep.1.length :=
          evalDMGates_length rStep.1 vals
        have hih := ih rStep.2 vals1
          (by rw [evalDMGates_getD_prefix rStep.1 vals hfb, hf])
          (by rw [evalDMGates_getD_prefix rStep.1 vals htb, ht])
          (by omega) (by omega)
          (fun w hw => by have := hrb_lt w hw; omega)
        rw [hv1_len] at hih
        have hih_len : rRest.1.length ≤ d * (C_st * (rStep.2.length + 1) ^ P_st) := hih.1
        have hih_w : ∀ w ∈ rRest.2, w < vals.length + rStep.1.length + rRest.1.length := hih.2.2.1
        obtain ⟨hD_sz_l, hstage_l⟩ := hstage ℓ m hm_le
        have hstep_len : rStep.1.length ≤ C_st * (ℓ + 1) ^ P_st := le_trans hrb.2.1 hstage_l
        have hrest_len : rRest.1.length ≤ d * (C_st * (ℓ + 1) ^ P_st) := by
          refine le_trans hih_len (Nat.mul_le_mul_left d ?_)
          rw [hrb_len]
          exact Nat.mul_le_mul_left C_st (Nat.pow_le_pow_left (by omega) P_st)
        have hstep_L : L (rStep.2.map fun w => vals1.getD w false) = L x := by
          let Dx := tmplCoCircuit pL ℓ wLen tLen m x hx_len
          have hDx_sz : Dx.size ≤ m ^ k₁ := le_trans (hD_sz_l x hx_len) (hsz_dom ℓ hge)
          obtain ⟨_, hne⟩ := hf₁_spec m hm_ge Dx hDx_sz
          have hmap_eq : (rStep.2.map fun u => vals1.getD u false) =
              ((List.range m).map fun i =>
                decide (BinaryMachine.evaluate p_bit
                  (pairWord (evalTemplateWord ts x) (List.replicate i true)) T_bit = some true)) := by
            apply List.ext_getElem
            · simp [hrb_len]
            · intro i hi _
              have him : i < m := by simpa [hrb_len] using hi
              have hrb_i := hrb.2.2.2.2 i him
              have hget_r : rStep.2.getD i 0 = rStep.2[i]'(by omega) := by
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : i < rStep.2.length), Option.getD_some]
              rw [hget_r] at hrb_i
              simpa only [List.getElem_map, List.getElem_range] using hrb_i
          rw [hmap_eq]
          exact refuter_stage_bit_eval L pL cwL kwL ctL ktL hVL f₁ p_bit c_bit k_bit hp_bit
            ℓ m x hx_len hne
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · change (rStep.1 ++ rRest.1).length ≤ (d + 1) * (C_st * (ℓ + 1) ^ P_st)
          rw [List.length_append, Nat.succ_mul]
          omega
        · intro hle
          apply hih.2.1
          rw [hrb_len]; dsimp only [m, ℓ] at *; omega
        · intro w hw
          have := hih_w w hw
          change w < vals.length + (rStep.1 ++ rRest.1).length
          rw [List.length_append]; omega
        · intro j hj
          have hj' : j < rStep.1.length + rRest.1.length := by simpa using hj
          let gs := rStep.1 ++ rRest.1
          have hj_gs : j < gs.length := hj
          change (gs[j]'hj_gs).valid (vals.length + j) = true
          dsimp only [gs]
          by_cases h1 : j < rStep.1.length
          · rw [List.getElem_append_left h1]
            exact hrb.2.2.2.1 j h1
          · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
            have hsub : j - rStep.1.length < rRest.1.length := by omega
            have hv := hih.2.2.2.1 (j - rStep.1.length) hsub
            have heq : vals.length + rStep.1.length + (j - rStep.1.length) = vals.length + j := by
              omega
            rw [heq] at hv
            exact hv
        · change L (rRest.2.map fun w => (evalDMGates (rStep.1 ++ rRest.1) vals).getD w false) = L x
          rw [evalDMGates_append]
          exact hih.2.2.2.2.trans hstep_L

/-- **CLO '25 Theorem 1.2 — Polynomial-Regime Unconditional `IS¹₂` Unprovability
(`clo25_thm12_is12_poly_unconditional_unprovability`):**
For every `L ∈ SATCertificate.InNP` and threshold `n₀ : Nat`, `IS¹₂` unconditionally CANNOT prove
`L ∉ coNSIZE[n^k]` for all `k ≥ 1`: there exists `k ≥ 1` with
`IsEmpty (IS12PolyCoCircuitLBProof L k n₀)` — proved by iterating the `IS¹₂`-extracted
polynomial-time refuter along the halving chain `ℓ ↦ ℓ / 2` down to a constant base `2 * M₀`
with zero cryptographic assumptions! -/
theorem clo25_thm12_is12_poly_unconditional_unprovability
    (L : Word → Bool) (hL : SATCertificate.InNP L) (n₀ : Nat) :
    ∃ k : Nat, 1 ≤ k ∧ IsEmpty (IS12PolyCoCircuitLBProof L k n₀) := by
  by_contra hno
  push Not at hno
  rcases hL with ⟨pL, cwL, kwL, ctL, ktL, hVL⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : Nat, K0 = max (max kwL ktL) 1 := ⟨_, rfl⟩
  -- Pick `k₁` large enough for the first-level proof `P₁` before we even extract `p_bit`.
  obtain ⟨C_sz0, K, hK1, hD_sz0⟩ : ∃ (C_sz0 K : Nat), 1 ≤ K ∧
      ∀ (ℓ m : Nat), m ≤ ℓ → ∀ (x : Word) (hx : x.length = ℓ),
        (tmplCoCircuit pL ℓ (cwL * (ℓ + 1) ^ kwL) (ctL * (ℓ + 1) ^ ktL) m x hx).size ≤
          C_sz0 * (ℓ + 1) ^ (3 * K) := by
    let K' := max (max kwL ktL) 1
    let B0 := pL.length + cwL + ctL + 2
    let C_sz' := 1320 * (4 * B0) ^ 3 + B0 + 7
    exact ⟨C_sz', K', by dsimp only [K']; omega,
      fun ℓ m hm => (tmplCoCircuit_uniform_bounds pL cwL kwL ctL ktL ℓ m hm).1⟩
  obtain ⟨k₁, hk₁_eq⟩ : ∃ k₁ : Nat, k₁ = 3 * K + 4 := ⟨_, rfl⟩
  have hk₁ : 1 ≤ k₁ := by omega
  obtain ⟨P₁⟩ := hno k₁ hk₁
  obtain ⟨g₁, hg₁⟩ := is12_feasible_existence_property P₁.deriv
  let f₁ : Word → Word := fun w => natToBits (evalPV1Pure g₁ (fun _ => bitsToNat w))
  have hf₁_bm : BMPolyTimeFn f₁ := pv1_unary_to_bmPolyTimeFn g₁
  obtain ⟨p_bit, c_bit, k_bit, hp_bit⟩ := bmPolyTimeFn_nthBit_inP hf₁_bm
  have hf₁_spec : ∀ (m : Nat), n₀ ≤ m → ∀ (D : CoCircuit m), D.size ≤ m ^ k₁ →
      let raw := f₁ (D.encode ++ [true])
      let w := raw.take m ++ List.replicate (m - raw.length) false
      w.length = m ∧ D.eval w ≠ L w := fun m hm D hsz =>
    P₁.adequate m hm D hsz _ (hg₁ (fun _ => bitsToNat (D.encode ++ [true]))).2
  obtain ⟨C_sz, K_st, C_st, P_st, _hKst1, _hPst1, hstage_raw⟩ :=
    stage_poly_params_exist pL cwL kwL ctL ktL p_bit c_bit k_bit
  -- Replace `hstage_raw`'s circuit size bound with our pre-chosen `(C_sz0, K)` bound!
  have hstage : ∀ (ℓ m : Nat), m ≤ ℓ →
      let wLen := cwL * (ℓ + 1) ^ kwL
      let tLen := ctL * (ℓ + 1) ^ ktL
      let ts := tmplCoCircuitEncodeTemplate pL ℓ wLen tLen m
      let T_bit := c_bit * (2 * ts.length + 2 + m + 1) ^ k_bit
      (∀ (x : Word) (hx : x.length = ℓ),
        (tmplCoCircuit pL ℓ wLen tLen m x hx).size ≤ C_sz0 * (ℓ + 1) ^ (3 * K)) ∧
      m * (2 * ts.length + m + 2 +
        1320 * (p_bit.length + (2 * ts.length + m + 2) + T_bit + 1) ^ 3) ≤
        C_st * (ℓ + 1) ^ P_st :=
    fun ℓ m hm => ⟨hD_sz0 ℓ m hm, (hstage_raw ℓ m hm).2⟩
  obtain ⟨M₀, hM₀_n0, hM₀_2, hM₀_sz⟩ :
      ∃ M₀ : Nat, n₀ ≤ M₀ ∧ 2 ≤ M₀ ∧ C_sz0 * 3 ^ (3 * K) ≤ M₀ :=
    ⟨max (max n₀ 2) (C_sz0 * 3 ^ (3 * K)),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_max_right _ _⟩
  have hM₀_1 : 1 ≤ M₀ := by omega
  have hsz_dom : ∀ ℓ : Nat, 2 * M₀ ≤ ℓ → C_sz0 * (ℓ + 1) ^ (3 * K) ≤ (ℓ / 2) ^ k₁ := by
    intro ℓ hℓ
    set m := ℓ / 2
    have hm_ge : M₀ ≤ m := by omega
    have hm_gt : C_sz0 * 3 ^ (3 * K) ≤ m := le_trans hM₀_sz hm_ge
    have hℓ1 : ℓ + 1 ≤ 3 * m := by omega
    calc C_sz0 * (ℓ + 1) ^ (3 * K)
        ≤ C_sz0 * (3 * m) ^ (3 * K) := Nat.mul_le_mul_left C_sz0 (Nat.pow_le_pow_left hℓ1 _)
      _ = (C_sz0 * 3 ^ (3 * K)) * m ^ (3 * K) := by rw [Nat.mul_pow]; ring
      _ ≤ m * m ^ (3 * K) := Nat.mul_le_mul_right _ hm_gt
      _ = m ^ (3 * K + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ m ^ k₁ := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨C_tt, hC_tt⟩ : ∃ C_tt : Nat, C_tt = 2 ^ (2 * M₀) * (4 * M₀ + 1) := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂_eq⟩ : ∃ k₂ : Nat, k₂ = P_st + 3 := ⟨_, rfl⟩
  have hk₂ : 1 ≤ k₂ := by omega
  obtain ⟨P₂⟩ := hno k₂ hk₂
  obtain ⟨g₂, hg₂⟩ := is12_feasible_existence_property P₂.deriv
  obtain ⟨n, hn_n0, hn_ge4, hcoef_le⟩ :
      ∃ n : Nat, n₀ ≤ n ∧ 4 ≤ n ∧ 5 + C_st * 2 ^ P_st + C_tt ≤ n :=
    ⟨max (max n₀ 4) (5 + C_st * 2 ^ P_st + C_tt),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_max_right _ _⟩
  let pre := constPreambleGates n
  let rChain := emitHalvingChain (n + 2) (n + 3) M₀ pL cwL kwL ctL ktL p_bit c_bit k_bit
    n (n + 4) (List.range n)
  let rTT := emitTruthTableAux (n + 2) (n + 3) L rChain.2 (n + 4 + rChain.1.length)
    (wordsOfLen rChain.2.length)
  have hchain_all : ∀ (x : Word) (hx : x.length = n) (b : Bool),
      let vals0 := x ++ [b] ++ [!b, false, true]
      let vals1 := evalDMGates rChain.1 vals0
      rChain.1.length ≤ n * (C_st * (n + 1) ^ P_st) ∧
      rChain.2.length < 2 * M₀ ∧
      (∀ w ∈ rChain.2, w < n + 4 + rChain.1.length) ∧
      (∀ (j : Nat) (hj : j < rChain.1.length), (rChain.1[j]'hj).valid (n + 4 + j) = true) ∧
      L (rChain.2.map fun w => vals1.getD w false) = L x := by
    intro x hx b
    set vals0 := x ++ [b] ++ [!b, false, true]
    have hv0_len : vals0.length = n + 4 := by simp [vals0, hx]
    have hv0_f : vals0.getD (n + 2) false = false := by
      have hidx : n + 2 = (x ++ [b]).length + 1 := by simp [hx]
      rw [hidx, List.getD_eq_getElem?_getD]
      simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; rfl
    have hv0_t : vals0.getD (n + 3) false = true := by
      have hidx : n + 3 = (x ++ [b]).length + 2 := by simp [hx]
      rw [hidx, List.getD_eq_getElem?_getD]
      simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; rfl
    have hspec := emitHalvingChain_spec (n + 2) (n + 3) M₀ hM₀_1 L pL cwL kwL ctL ktL hVL
      f₁ p_bit c_bit k_bit hp_bit k₁ C_sz0 K C_st P_st hstage
      (fun m hm D hsz => hf₁_spec m (le_trans hM₀_n0 hm) D hsz)
      hsz_dom n (List.range n) vals0 hv0_f hv0_t (by omega) (by omega)
      (fun w hw => by rw [List.mem_range] at hw; omega)
    rw [hv0_len, List.length_range] at hspec
    have hmap_x : (List.range n).map (fun w => vals0.getD w false) = x := by
      apply List.ext_getElem
      · simp [hx]
      · intro i hi _
        have hin : i < n := by simpa using hi
        simp only [List.getElem_map, List.getElem_range, vals0, List.append_assoc,
          List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < x.length),
          List.getElem?_eq_getElem (by omega : i < x.length), Option.getD_some]
    refine ⟨hspec.1, hspec.2.1 (Nat.le_refl n), hspec.2.2.1, hspec.2.2.2.1, ?_⟩
    rw [← hmap_x]; exact hspec.2.2.2.2
  have hdummy := hchain_all (List.replicate n false) List.length_replicate false
  let H_n : CoCircuit n := {
    witnesses := 1
    circuit := {
      inputs := n + 1
      gates := pre ++ rChain.1 ++ rTT.1
      output := rTT.2
    }
    wf := by
      set vals0 := List.replicate n false ++ [false] ++ [!false, false, true]
      have hv0_len : vals0.length = n + 4 := by simp [vals0]
      have hv0_f : vals0.getD (n + 2) false = false := by
        have hidx : n + 2 = (List.replicate n false ++ [false]).length + 1 := by simp
        rw [hidx, List.getD_eq_getElem?_getD]
        simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]; rfl
      have hv0_t : vals0.getD (n + 3) false = true := by
        have hidx : n + 3 = (List.replicate n false ++ [false]).length + 2 := by simp
        rw [hidx, List.getD_eq_getElem?_getD]
        simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]; rfl
      set vals1 := evalDMGates rChain.1 vals0
      have hv1_len : vals1.length = n + 4 + rChain.1.length := by rw [evalDMGates_length, hv0_len]
      have htt := emitTruthTableAux_spec (n + 2) (n + 3) L rChain.2 vals1
        (by rw [evalDMGates_getD_prefix rChain.1 vals0 (by omega), hv0_f])
        (by rw [evalDMGates_getD_prefix rChain.1 vals0 (by omega), hv0_t])
        (by omega) (by omega)
        (fun w hw => by have := hdummy.2.2.1 w hw; omega)
        (wordsOfLen rChain.2.length) (fun u hu => (mem_wordsOfLen_iff _ u).mp hu)
      rw [hv1_len] at htt
      have hgl : (pre ++ rChain.1 ++ rTT.1).length = 3 + rChain.1.length + rTT.1.length := by
        simp [pre, constPreambleGates]; omega
      have hrtt_out : rTT.2 < n + 4 + rChain.1.length + rTT.1.length := htt.2.1
      refine ⟨by dsimp only; rw [hgl]; omega, fun j hj => ?_⟩
      have hj' : j < 3 + rChain.1.length + rTT.1.length := by
        dsimp only at hj; rwa [hgl] at hj
      dsimp only
      by_cases h3 : j < 3
      · rw [List.getElem_append_left (by simp [pre, constPreambleGates]; omega),
          List.getElem_append_left (by simp [pre, constPreambleGates]; omega)]
        interval_cases j
        · simp [pre, constPreambleGates, DMOp.valid]
        · simp [pre, constPreambleGates, DMOp.valid]
        · simp [pre, constPreambleGates, DMOp.valid]; omega
      · by_cases hmid : j < 3 + rChain.1.length
        · rw [List.getElem_append_left (by simp [pre, constPreambleGates]; omega),
            List.getElem_append_right (by simp [pre, constPreambleGates]; omega)]
          have hsub : j - pre.length < rChain.1.length := by simp [pre, constPreambleGates]; omega
          have hv := hdummy.2.2.2.1 (j - pre.length) hsub
          have heq : n + 4 + (j - pre.length) = n + 1 + j := by
            simp [pre, constPreambleGates]; omega
          rw [heq] at hv
          exact hv
        · rw [List.getElem_append_right (by simp [pre, constPreambleGates]; omega)]
          have hsub : j - (pre ++ rChain.1).length < rTT.1.length := by
            simp [pre, constPreambleGates]; omega
          have hv := htt.2.2.1 (j - (pre ++ rChain.1).length) hsub
          have heq : n + 4 + rChain.1.length + (j - (pre ++ rChain.1).length) = n + 1 + j := by
            simp [pre, constPreambleGates]; omega
          rw [heq] at hv
          exact hv
    inputs_eq := rfl
  }
  have hHn_eval : ∀ x : Word, x.length = n → H_n.eval x = L x := by
    intro x hx
    have hbit : ∀ (z : Word) (hz : z.length = 1),
        H_n.circuit.eval (padWord n x ++ z) = L x := by
      intro z hz
      have hsplit : z = [z[0]'(by omega)] := by
        cases z with
        | nil => cases hz
        | cons b tl => cases tl with | nil => rfl | cons _ _ => cases hz
      set b := z[0]'(by omega)
      have hpad : padWord n x = x := padWord_of_length hx
      have hlen : (x ++ z).length = n + 1 := by simp [hx, hz]
      simp only [DMCircuit.eval, H_n, hpad, padWord_of_length hlen, evalDMGates_append]
      rw [evalDMGates_constPreamble_exact (x ++ z) n hlen]
      have hgb : (x ++ z).getD n false = b := by
        rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hx,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hgb, hsplit]
      set vals0 := x ++ [b] ++ [!b, false, true]
      have hv0_len : vals0.length = n + 4 := by simp [vals0, hx]
      have hv0_f : vals0.getD (n + 2) false = false := by
        have hidx : n + 2 = (x ++ [b]).length + 1 := by simp [hx]
        rw [hidx, List.getD_eq_getElem?_getD]
        simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]; rfl
      have hv0_t : vals0.getD (n + 3) false = true := by
        have hidx : n + 3 = (x ++ [b]).length + 2 := by simp [hx]
        rw [hidx, List.getD_eq_getElem?_getD]
        simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]; rfl
      have hch := hchain_all x hx b
      set vals1 := evalDMGates rChain.1 vals0
      have hv1_len : vals1.length = n + 4 + rChain.1.length := by rw [evalDMGates_length, hv0_len]
      have htt := emitTruthTableAux_spec (n + 2) (n + 3) L rChain.2 vals1
        (by rw [evalDMGates_getD_prefix rChain.1 vals0 (by omega), hv0_f])
        (by rw [evalDMGates_getD_prefix rChain.1 vals0 (by omega), hv0_t])
        (by omega) (by omega)
        (fun w hw => by have := hch.2.2.1 w hw; omega)
        (wordsOfLen rChain.2.length) (fun u hu => (mem_wordsOfLen_iff _ u).mp hu)
      rw [hv1_len] at htt
      rw [htt.2.2.2]
      set finW : Word := rChain.2.map fun w => vals1.getD w false
      have hfin_len : finW.length = rChain.2.length := by simp [finW]
      have hfin_L : L finW = L x := hch.2.2.2.2
      rw [← hfin_L]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨u, _, hLu, rfl⟩; exact hLu
      · intro hLt
        exact ⟨finW, (mem_wordsOfLen_iff _ finW).mpr hfin_len, hLt, rfl⟩
    apply Bool.eq_iff_iff.mpr
    rw [CoCircuit.eval_eq_true_iff]
    constructor
    · intro hall; have := hall [false] rfl; rwa [hbit [false] rfl] at this
    · intro h z hz; rwa [hbit z hz]
  have hHn_sz : H_n.size ≤ n ^ k₂ := by
    set vals0 := List.replicate n false ++ [false] ++ [!false, false, true]
    have hv0_len : vals0.length = n + 4 := by simp [vals0]
    have hv0_f : vals0.getD (n + 2) false = false := by
      have hidx : n + 2 = (List.replicate n false ++ [false]).length + 1 := by simp
      rw [hidx, List.getD_eq_getElem?_getD]
      simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; rfl
    have hv0_t : vals0.getD (n + 3) false = true := by
      have hidx : n + 3 = (List.replicate n false ++ [false]).length + 2 := by simp
      rw [hidx, List.getD_eq_getElem?_getD]
      simp only [vals0, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; rfl
    set vals1 := evalDMGates rChain.1 vals0
    have hv1_len : vals1.length = n + 4 + rChain.1.length := by rw [evalDMGates_length, hv0_len]
    have htt := emitTruthTableAux_spec (n + 2) (n + 3) L rChain.2 vals1
      (by rw [evalDMGates_getD_prefix rChain.1 vals0 (by omega), hv0_f])
      (by rw [evalDMGates_getD_prefix rChain.1 vals0 (by omega), hv0_t])
      (by omega) (by omega)
      (fun w hw => by have := hdummy.2.2.1 w hw; omega)
      (wordsOfLen rChain.2.length) (fun u hu => (mem_wordsOfLen_iff _ u).mp hu)
    rw [hv1_len, wordsOfLen_length] at htt
    have htt_le : rTT.1.length ≤ C_tt := by
      have hlt2 := hdummy.2.1
      have h1 : 2 ^ rChain.2.length ≤ 2 ^ (2 * M₀) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 * rChain.2.length + 1 ≤ 4 * M₀ + 1 := by omega
      rw [hC_tt]
      exact le_trans htt.1 (Nat.mul_le_mul h1 h2)
    have hch_le := hdummy.1
    have hsz_eq : H_n.size = n + 4 + rChain.1.length + rTT.1.length := by
      simp only [H_n, CoCircuit.size, pre, constPreambleGates, List.length_append,
        List.length_cons, List.length_nil]
      omega
    have h1_le_n : 1 ≤ n := by omega
    have hnp1 : n + 1 ≤ 2 * n := by omega
    have hpow_np1 : (n + 1) ^ P_st ≤ 2 ^ P_st * n ^ P_st := by
      calc (n + 1) ^ P_st ≤ (2 * n) ^ P_st := Nat.pow_le_pow_left hnp1 P_st
        _ = 2 ^ P_st * n ^ P_st := Nat.mul_pow 2 n P_st
    have hch_n : n * (C_st * (n + 1) ^ P_st) ≤ (C_st * 2 ^ P_st) * n ^ (P_st + 1) := by
      calc n * (C_st * (n + 1) ^ P_st)
          ≤ n * (C_st * (2 ^ P_st * n ^ P_st)) :=
            Nat.mul_le_mul_left n (Nat.mul_le_mul_left C_st hpow_np1)
        _ = (C_st * 2 ^ P_st) * n ^ (P_st + 1) := by rw [Nat.pow_succ]; ring
    have hn_pow_ge1 : 1 ≤ n ^ (P_st + 1) := Nat.one_le_pow _ _ h1_le_n
    have hn_le_pow : n ≤ n ^ (P_st + 1) := Nat.le_self_pow (by omega) n
    have htot : H_n.size ≤ (5 + C_st * 2 ^ P_st + C_tt) * n ^ (P_st + 1) := by
      have hd : (5 + C_st * 2 ^ P_st + C_tt) * n ^ (P_st + 1) =
          n ^ (P_st + 1) + 4 * n ^ (P_st + 1) + (C_st * 2 ^ P_st) * n ^ (P_st + 1) +
          C_tt * n ^ (P_st + 1) := by ring
      have hct : C_tt ≤ C_tt * n ^ (P_st + 1) := Nat.le_mul_of_pos_right C_tt hn_pow_ge1
      omega
    calc H_n.size ≤ (5 + C_st * 2 ^ P_st + C_tt) * n ^ (P_st + 1) := htot
      _ ≤ n * n ^ (P_st + 1) := Nat.mul_le_mul_right _ hcoef_le
      _ = n ^ (P_st + 2) := by
        rw [show P_st + 2 = (P_st + 1) + 1 by omega, Nat.pow_succ]; ring
      _ ≤ n ^ k₂ := Nat.pow_le_pow_right h1_le_n (by omega)
  obtain ⟨hw_len, hne⟩ :=
    P₂.adequate n hn_n0 H_n hHn_sz _ (hg₂ (fun _ => bitsToNat (H_n.encode ++ [true]))).2
  exact hne (hHn_eval _ hw_len)

end PNP.CLO25UniformRefuterSubexpNPTheorem
