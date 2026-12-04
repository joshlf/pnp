/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FL93IPToAlternatingSimCore
import PNP.FL93PublicCoinInteractiveCore

/-!
# Fortnow–Lund (1993) Flagship Theorems: Interactive Proofs and Alternating Time–Space

This module assembles the flagship theorems, corollaries, concrete witnesses, and sharpness
results for Lance Fortnow and Carsten Lund, *Interactive proof systems and alternating
time—space complexity* (*Theoretical Computer Science* 113(1):55–73, 1993,
`doi:10.1016/0304-3975(93)90210-k`).

## Contents

1. **`NC ⊆ IP(poly, log)` (`fl93_nc_in_ip_poly_logspace`, `fl93_nc_hypercube_in_ip`):**
   Every polylog-depth, polynomial-width bounded-fan-in alternating circuit family (`NC^k`,
   equivalently `ATISP(O((log n)^k), O(log n))`) admits a public-coin interactive proof with
   perfect completeness (`= 1`), soundness `≤ 1 / 3`, polynomial verifier time, and
   **logarithmic verifier space `O(log n)`** (in univariate low-space mode), together with the
   `O(d · log W)`-round Boolean-hypercube variant.
2. **Simultaneous Alternating Time–Space Embedding (`fl93_atisp_subseteq_ip`,
   `fl93_atisp_hypercube_in_ip`, `fl93_pspace_in_ip`):**
   Embeds `ATISP(T, S)` into perfect-completeness public-coin `IP` with simultaneous time and
   space bounds via the block-radix `(m, B)` specialization (`O(S + log T)` space when
   `S ≤ poly(T)` and `poly(T, S)` time), recovering `PSPACE = ATIME(poly) ⊆ IP(poly, poly)` and
   `NC ⊆ IP(poly, log)` as specializations.
3. **Converse Simulation & Deterministic Upper Bounds (`fl93_ip_subseteq_atisp`,
   `fl93_ip_poly_in_atisp_poly`, `fl93_ip_deterministic_bellman_ub`):**
   Bounds public-coin `IP` inside `ATISP` via the exact binary-tree budget-splitting simulator
   from `PNP.FL93IPToAlternatingSimCore`, and establishes the exact deterministic Bellman
   evaluation upper bound (`DTIME((M · C)^r)` / `DSPACE(O(r · (log M + log C)))`).
4. **Concrete Witness & Sharpness Separations:**
   - `fl93_concrete_qbf_ip_witness`: explicit non-vacuous `T = 2, m = 2, B = 2` alternating
     circuit over prime field `ZMod 61` with completeness `= 1` on the YES instance and explicit
     soundness `≤ 20 / 61 < 1 / 3` on the NO instance.
   - `fl93_threshold_sharpness`: when soundness threshold `s ≥ c`, every language collapses into
     trivial 1-round `InPublicCoinIP`.
   - `fl93_small_prime_identity_cheating_prover` & `fl93_sumcheck_small_prime_soundness_failure`:
     when `p ≤ d`, the nonzero Frobenius-vanishing polynomial `X ^ p - X` fools formal polynomial
     identity testing with probability `1`, and a concrete `p = 2, d = 2` cheating prover fools
     sum-check with probability `1 / 2 > 1 / 3`.
   - `fl93_degree_blowup_without_linearization`: unlinearized `k`-fold universal quantification
     doubles polynomial degree to exactly `2 ^ k`, exceeding any fixed modulus `p` once
     `2 ^ k ≥ p`, witnessing why Fortnow–Lund's line-linearization operator is essential.
-/

namespace PNP.FL93InteractiveAlternationTheorem

open PNP.FL93PublicCoinInteractiveCore
open PNP.FL93IPToAlternatingSimCore

/-! ## Section 1: Logarithmic-Space Arithmetic Helpers & `NC ⊆ IP(poly, log)` -/

/-- Convenience shorthand for `L(n) = Nat.clog 2 (n + 2) + 1`, the positive log-length of `n`. -/
def logLen (n : Nat) : Nat := Nat.clog 2 (n + 2) + 1

/-- `logLen n` is always at least `2`. -/
theorem logLen_ge_two (n : Nat) : 2 ≤ logLen n := by
  unfold logLen
  have h1 : 1 ≤ Nat.clog 2 (n + 2) := by
    by_contra h
    have h0 : Nat.clog 2 (n + 2) = 0 := by omega
    have hle := Nat.le_pow_clog Nat.one_lt_two (n + 2)
    rw [h0, pow_zero] at hle
    omega
  omega

/-- Monotonicity of `Nat.clog 2` under `≤`. -/
theorem clog_two_mono {a b : Nat} (h : a ≤ b) : Nat.clog 2 a ≤ Nat.clog 2 b :=
  Nat.clog_mono_right 2 h

/-- Upper bound `Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b`. -/
theorem clog_two_mul_le (a b : Nat) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  refine Nat.clog_le_of_le_pow ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two a) (Nat.le_pow_clog Nat.one_lt_two b)

/-- Upper bound `Nat.clog 2 (a ^ k) ≤ k * Nat.clog 2 a`. -/
theorem clog_two_pow_le (a k : Nat) : Nat.clog 2 (a ^ k) ≤ k * Nat.clog 2 a := by
  refine Nat.clog_le_of_le_pow ?_
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two a) k

/-- Upper bound `Nat.clog 2 (2 ^ k) = k`. -/
theorem clog_two_two_pow (k : Nat) : Nat.clog 2 (2 ^ k) = k :=
  Nat.clog_pow 2 k Nat.one_lt_two

/-- Bound `Nat.clog 2 (n + 2) ≤ n + 2`. -/
theorem clog_two_le_self (a : Nat) : Nat.clog 2 a ≤ a := by
  refine Nat.clog_le_of_le_pow ?_
  exact le_of_lt (Nat.lt_two_pow_self)

/-- Concrete `NC^k` language: decided by a family of layered width-`W(n)`, depth-`T(n)` fan-in-2
alternating circuits (`AltGridMachine 1 (W n)`) with `T(n) ≤ c * (logLen n)^k` and
`1 ≤ W(n) ≤ (n + 2)^c`. -/
def InNC (L : BoolLang) (k c : Nat) : Prop :=
  ∃ (W : Nat → Nat) (G : (n : Nat) → (Fin n → Bool) → AltGridMachine 1 (W n)),
    (∀ n, 1 ≤ W n) ∧
    (∀ n, W n ≤ (n + 2) ^ c) ∧
    (∀ n x, (G n x).timeBound ≤ c * (logLen n) ^ k) ∧
    (∀ n x, (G n x).accepts = true ↔ L n x)

/-- Every `ATISP(c * (logLen n)^k, c * Nat.clog 2 (n + 2))` language lies in `InNC L k (c + 1)`
(using width `W(n) = 2 ^ (c * Nat.clog 2 (n + 2)) ≤ (2 * (n + 2)) ^ c ≤ (n + 2) ^ (2 * c)`). -/
theorem atisp_polylog_log_subseteq_nc {L : BoolLang} {k c : Nat}
    (h : InATISP L (fun n => c * (logLen n) ^ k) (fun n => c * Nat.clog 2 (n + 2))) :
    InNC L k (2 * c + 1) := by
  obtain ⟨M, hMt, hMs, hMa⟩ := h
  let W : Nat → Nat := fun n => 2 ^ (c * Nat.clog 2 (n + 2))
  have hWpos : ∀ n, 1 ≤ W n := fun n => Nat.one_le_two_pow
  have hWle : ∀ n, W n ≤ (n + 2) ^ (2 * c + 1) := by
    intro n
    have hlog : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := by
      have hge1 : 1 ≤ Nat.clog 2 (n + 2) := by
        have := logLen_ge_two n; unfold logLen at this; omega
      have hpred : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 := by
        have := Nat.pow_pred_clog_lt_self Nat.one_lt_two (by omega : 1 < n + 2)
        exact this
      have hpow : 2 ^ Nat.clog 2 (n + 2) = 2 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
        have hsub : Nat.clog 2 (n + 2) = (Nat.clog 2 (n + 2) - 1) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ']
      omega
    have h2le : 2 * (n + 2) ≤ (n + 2) ^ 2 := by
      have : 2 ≤ n + 2 := by omega
      nlinarith
    calc
      W n = (2 ^ Nat.clog 2 (n + 2)) ^ c := by
        dsimp only [W]; rw [Nat.mul_comm, pow_mul]
      _ ≤ (2 * (n + 2)) ^ c := Nat.pow_le_pow_left hlog c
      _ ≤ ((n + 2) ^ 2) ^ c := Nat.pow_le_pow_left h2le c
      _ = (n + 2) ^ (2 * c) := by rw [← pow_mul]
      _ ≤ (n + 2) ^ (2 * c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hCard : ∀ n x, Fintype.card (M n x).Cfg ≤ (W n) ^ 1 := by
    intro n x
    rw [pow_one]
    exact le_trans (M n x).card_le (Nat.pow_le_pow_right (by omega) (hMs n x))
  refine ⟨W, fun n x => (M n x).toAltGridMachine (hWpos n) (hCard n x), hWpos, hWle, ?_, ?_⟩
  · intro n x
    change (M n x).timeBound ≤ (2 * c + 1) * (logLen n) ^ k
    exact le_trans (hMt n x) (Nat.mul_le_mul_right _ (by omega))
  · intro n x
    rw [AltTimeSpaceMachine.toAltGridMachine_accepts]
    exact hMa n x

/-- **Flagship Theorem 1 (`fl93_nc_in_ip_poly_logspace`):**
Every `NC^k` language (`InNC L k c`) admits a public-coin interactive proof with:
- **perfect completeness `= 1`** and **soundness `≤ 1 / 3`**,
- **polynomial verifier time** (`≤ C_t * (n + 2) ^ d_t`),
- **logarithmic verifier space** (`≤ C_s * logLen n`), and
- **polylogarithmic rounds** (`≤ 3 * c * (logLen n) ^ k`). -/
theorem fl93_nc_in_ip_poly_logspace {L : BoolLang} {k c : Nat} (hNC : InNC L k c) :
    ∃ (T_ip S_ip R_ip : Nat → Nat) (C_t d_t C_s : Nat),
      InPublicCoinIP_Perfect L T_ip S_ip R_ip ∧
      (∀ n, T_ip n ≤ C_t * (n + 2) ^ d_t) ∧
      (∀ n, S_ip n ≤ C_s * logLen n) ∧
      (∀ n, R_ip n ≤ 3 * c * (logLen n) ^ k) := by
  obtain ⟨W, G, hWpos, hWle, hGtime, hGacc⟩ := hNC
  let Tmax : Nat → Nat := fun n => c * (logLen n) ^ k
  -- Choose one prime per input length via Bertrand's postulate.
  have hPrimeEx : ∀ n : Nat, ∃ p : Nat, Nat.Prime p ∧
      W n ≤ p ∧
      15 * Tmax n * 1 * (W n - 1) < p ∧
      p ≤ 2 * max 2 (max (W n) (15 * Tmax n * 1 * (W n - 1))) :=
    fun n => exists_fl93_prime (Tmax n) 1 (W n)
  choose p hpPrime hWp hpGt hpLe using hPrimeEx
  have : ∀ n, Fact (Nat.Prime (p n)) := fun n => ⟨hpPrime n⟩
  let V : (n : Nat) → (Fin n → Bool) → PublicCoinVerifier :=
    fun n x => fl93ArithVerifier (G n x) (p n)
  let T_ip : Nat → Nat := fun n => fl93VerifierTime (Tmax n) 1 (W n) (p n)
  let S_ip : Nat → Nat := fun n => fl93VerifierSpace (Tmax n) 1 (p n)
  let R_ip : Nat → Nat := fun n => Tmax n * 3
  -- Upper bound `p n ≤ 32 * (c + 1) * (n + 2) ^ (k + c)` so `log₂(p n) = O(log n)`.
  have hlogLeSelf : ∀ n, logLen n ≤ n + 2 := by
    intro n
    unfold logLen
    have h1 : Nat.clog 2 (n + 2) < n + 2 := by
      have hlt : n + 2 ≤ 2 ^ (n + 1) := by
        induction n with
        | zero => decide
        | succ m ih =>
            have : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
            omega
      have := Nat.clog_le_of_le_pow (b := 2) hlt
      omega
    omega
  have hTmaxPoly : ∀ n, Tmax n ≤ c * (n + 2) ^ k := fun n =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (hlogLeSelf n) k)
  have hpPoly : ∀ n, p n ≤ 32 * (c + 1) * (n + 2) ^ (k + c) := by
    intro n
    have h1 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ (n + 2) ^ c := Nat.one_le_pow _ _ (by omega)
    have h3 : 2 ≤ (n + 2) ^ (k + c) * 2 := by
      have : 1 ≤ (n + 2) ^ (k + c) := Nat.one_le_pow _ _ (by omega)
      omega
    have hWbound : W n ≤ (n + 2) ^ (k + c) := by
      calc
        W n ≤ (n + 2) ^ c := hWle n
        _ = 1 * (n + 2) ^ c := (Nat.one_mul _).symm
        _ ≤ (n + 2) ^ k * (n + 2) ^ c := Nat.mul_le_mul_right _ h1
        _ = (n + 2) ^ (k + c) := (pow_add _ _ _).symm
    have hProdBound : 15 * Tmax n * 1 * (W n - 1) ≤ 15 * c * (n + 2) ^ (k + c) := by
      calc
        15 * Tmax n * 1 * (W n - 1)
            ≤ 15 * (c * (n + 2) ^ k) * 1 * (n + 2) ^ c := by
              have hWsub : W n - 1 ≤ (n + 2) ^ c := le_trans (Nat.sub_le _ _) (hWle n)
              exact Nat.mul_le_mul (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left 15 (hTmaxPoly n)))
                hWsub
        _ = 15 * c * ((n + 2) ^ k * (n + 2) ^ c) := by ring
        _ = 15 * c * (n + 2) ^ (k + c) := by rw [pow_add]
    have hMaxBound : max 2 (max (W n) (15 * Tmax n * 1 * (W n - 1))) ≤
        16 * (c + 1) * (n + 2) ^ (k + c) := by
      apply max_le
      · have : 1 ≤ (n + 2) ^ (k + c) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      · apply max_le
        · exact le_trans hWbound (by
            have : 1 ≤ 16 * (c + 1) := by omega
            nlinarith)
        · exact le_trans hProdBound (by
            have : 15 * c ≤ 16 * (c + 1) := by omega
            exact Nat.mul_le_mul_right _ this)
    calc
      p n ≤ 2 * max 2 (max (W n) (15 * Tmax n * 1 * (W n - 1))) := hpLe n
      _ ≤ 2 * (16 * (c + 1) * (n + 2) ^ (k + c)) := Nat.mul_le_mul_left 2 hMaxBound
      _ = 32 * (c + 1) * (n + 2) ^ (k + c) := by ring
  -- Logarithmic bound on `Nat.clog 2 (p n)`.
  have hlogP : ∀ n, Nat.clog 2 (p n) ≤ (Nat.clog 2 (32 * (c + 1)) + k + c) * logLen n := by
    intro n
    have h1 : Nat.clog 2 (p n) ≤ Nat.clog 2 (32 * (c + 1) * (n + 2) ^ (k + c)) :=
      clog_two_mono (hpPoly n)
    have h2 : Nat.clog 2 (32 * (c + 1) * (n + 2) ^ (k + c)) ≤
        Nat.clog 2 (32 * (c + 1)) + (k + c) * Nat.clog 2 (n + 2) :=
      le_trans (clog_two_mul_le _ _) (Nat.add_le_add_left (clog_two_pow_le _ _) _)
    have hL2 : 1 ≤ logLen n := le_trans (by decide) (logLen_ge_two n)
    have hclogLe : Nat.clog 2 (n + 2) ≤ logLen n := by unfold logLen; omega
    calc
      Nat.clog 2 (p n)
          ≤ Nat.clog 2 (32 * (c + 1)) * 1 + (k + c) * logLen n := by
            have := Nat.mul_le_mul_left (k + c) hclogLe; omega
      _ ≤ Nat.clog 2 (32 * (c + 1)) * logLen n + (k + c) * logLen n :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hL2) _
      _ = (Nat.clog 2 (32 * (c + 1)) + k + c) * logLen n := by ring
  -- Logarithmic bound on `Nat.clog 2 (Tmax n + 1)`.
  have hlogT : ∀ n, Nat.clog 2 (Tmax n + 1) ≤ (Nat.clog 2 (c + 1) + k) * logLen n := by
    intro n
    have hTle : Tmax n + 1 ≤ (c + 1) * (n + 2) ^ k := by
      have hpow1 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
      have h1 := hTmaxPoly n
      nlinarith
    have h1 : Nat.clog 2 (Tmax n + 1) ≤ Nat.clog 2 (c + 1) + k * Nat.clog 2 (n + 2) :=
      le_trans (clog_two_mono hTle)
        (le_trans (clog_two_mul_le _ _) (Nat.add_le_add_left (clog_two_pow_le _ _) _))
    have hL1 : 1 ≤ logLen n := le_trans (by decide) (logLen_ge_two n)
    have hclogLe : Nat.clog 2 (n + 2) ≤ logLen n := by unfold logLen; omega
    calc
      Nat.clog 2 (Tmax n + 1)
          ≤ Nat.clog 2 (c + 1) * 1 + k * logLen n := by
            have := Nat.mul_le_mul_left k hclogLe; omega
      _ ≤ Nat.clog 2 (c + 1) * logLen n + k * logLen n :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hL1) _
      _ = (Nat.clog 2 (c + 1) + k) * logLen n := by ring
  -- Assemble polynomial time bound and logarithmic space bound.
  let C_s : Nat := 10 * (Nat.clog 2 (32 * (c + 1)) + k + c + 1) + (Nat.clog 2 (c + 1) + k) + 2
  let C_t : Nat := 3 * (c + 1) * 4 * 2 * (32 * (c + 1) + 1)
  let d_t : Nat := k + c + c + (k + c)
  refine ⟨T_ip, S_ip, R_ip, C_t, d_t, C_s, ?_, ?_, ?_, ?_⟩
  · -- `InPublicCoinIP_Perfect L T_ip S_ip R_ip`
    refine ⟨⟨V, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro n x
      unfold V fl93ArithVerifier fl93VerifierTime T_ip
      simp only
      have ht := hGtime n x
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right ht 1))))
    · intro n x
      unfold V fl93ArithVerifier fl93VerifierSpace S_ip
      simp only
      have ht := hGtime n x
      exact Nat.add_le_add_right (Nat.add_le_add_left (clog_two_mono (Nat.add_le_add_right ht 1)) _) _
    · intro n x
      unfold V fl93ArithVerifier R_ip
      simp only
      exact Nat.mul_le_mul_right 3 (hGtime n x)
    · intro n x hx
      have hacc : (G n x).accepts = true := (hGacc n x).mpr hx
      rw [fl93ArithVerifier_completeness (hWpos n) (hWp n) (G n x) hacc]
    · intro n x hnx
      have hrej : (G n x).accepts = false := by
        cases h : (G n x).accepts
        · rfl
        · exfalso; exact hnx ((hGacc n x).mp h)
      have hpB : 15 * (G n x).timeBound * 1 * (W n - 1) < p n := by
        have hle : 15 * (G n x).timeBound * 1 * (W n - 1) ≤ 15 * Tmax n * 1 * (W n - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 (hGtime n x)))
        exact lt_of_le_of_lt hle (hpGt n)
      exact fl93ArithVerifier_soundness_le_third (hWpos n) (hWp n) (G n x) hpB hrej
  · -- Polynomial time bound `T_ip n ≤ C_t * (n + 2) ^ d_t`
    intro n
    unfold T_ip fl93VerifierTime fl93MsgDeg C_t d_t
    have h1 : Tmax n + 1 ≤ (c + 1) * (n + 2) ^ k := by
      have hp1 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
      have := hTmaxPoly n
      nlinarith
    have h2 : max (2 * (W n - 1)) (1 * (W n - 1)) + 1 ≤ 4 * (n + 2) ^ c := by
      have hW := hWle n
      have h1c : 1 ≤ (n + 2) ^ c := Nat.one_le_pow _ _ (by omega)
      have hmax : max (2 * (W n - 1)) (1 * (W n - 1)) ≤ 2 * (W n) := by
        apply max_le <;> omega
      omega
    have h3 : W n + 1 ≤ 2 * (n + 2) ^ c := by
      have hW := hWle n
      have h1c : 1 ≤ (n + 2) ^ c := Nat.one_le_pow _ _ (by omega)
      omega
    have h4 : Nat.clog 2 (p n) + 1 ≤ (32 * (c + 1) + 1) * (n + 2) ^ (k + c) := by
      have hcle := clog_two_le_self (p n)
      have hpp := hpPoly n
      have h1kc : 1 ≤ (n + 2) ^ (k + c) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hprod :
        (Tmax n + 1) * 3 * (max (2 * (W n - 1)) (1 * (W n - 1)) + 1) * (W n + 1) *
          (Nat.clog 2 (p n) + 1) ≤
        ((c + 1) * (n + 2) ^ k) * 3 * (4 * (n + 2) ^ c) * (2 * (n + 2) ^ c) *
          ((32 * (c + 1) + 1) * (n + 2) ^ (k + c)) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 3 h1) h2) h3) h4
    refine le_trans hprod ?_
    simp only [pow_add]
    exact le_of_eq (by ring)
  · -- Logarithmic space bound `S_ip n ≤ C_s * logLen n`
    intro n
    unfold S_ip fl93VerifierSpace C_s
    have hL1 : 1 ≤ logLen n := le_trans (by decide) (logLen_ge_two n)
    have hclog4 : Nat.clog 2 4 = 2 := by decide
    have hpB := hlogP n
    have htB := hlogT n
    have h1 : (4 * 1 + 6) * (Nat.clog 2 (p n) + 1) ≤
        10 * (Nat.clog 2 (32 * (c + 1)) + k + c + 1) * logLen n := by
      have : Nat.clog 2 (p n) + 1 ≤ (Nat.clog 2 (32 * (c + 1)) + k + c + 1) * logLen n := by
        nlinarith
      nlinarith
    have h2 : Nat.clog 2 (2 * 1 + 2) ≤ 2 * logLen n := by
      change Nat.clog 2 4 ≤ 2 * logLen n
      rw [hclog4]
      nlinarith
    nlinarith
  · -- Polylogarithmic round bound `R_ip n ≤ 3 * c * (logLen n) ^ k`
    intro n
    unfold R_ip Tmax
    exact le_of_eq (by ring)

/-- **Boolean-Hypercube `NC^k` Variant (`fl93_nc_hypercube_in_ip`):**
Using `B = 2, m = S(n)` on `ATISP(T, S)`, yields `T(n) * (2 * S(n) + 1)` (`O(d · log W)`) rounds
with completeness `= 1`, soundness `≤ 1 / 3`, and degree `≤ max 2 S(n)` per round. -/
theorem fl93_nc_hypercube_in_ip {L : BoolLang} {T S : Nat → Nat} (h : InATISP L T S) :
    ∃ (p : Nat → Nat),
      (∀ n, Nat.Prime (p n) ∧ p n ≤ 2 * max 2 (max 2 (15 * T n * S n))) ∧
      InPublicCoinIP_Perfect L
        (fun n => fl93VerifierTime (T n) (S n) 2 (p n))
        (fun n => fl93VerifierSpace (T n) (S n) (p n))
        (fun n => T n * (2 * S n + 1)) := by
  obtain ⟨M, hMt, hMs, hMa⟩ := h
  have hPrimeEx : ∀ n : Nat, ∃ p : Nat, Nat.Prime p ∧
      2 ≤ p ∧ 15 * T n * S n * (2 - 1) < p ∧
      p ≤ 2 * max 2 (max 2 (15 * T n * S n * (2 - 1))) :=
    fun n => exists_fl93_prime (T n) (S n) 2
  choose p hpPrime h2p hpGt hpLe using hPrimeEx
  have : ∀ n, Fact (Nat.Prime (p n)) := fun n => ⟨hpPrime n⟩
  have hCard : ∀ n x, Fintype.card (M n x).Cfg ≤ 2 ^ (S n) := fun n x =>
    le_trans (M n x).card_le (Nat.pow_le_pow_right (by omega) (hMs n x))
  let G : (n : Nat) → (Fin n → Bool) → AltGridMachine (S n) 2 :=
    fun n x => (M n x).toAltGridMachine (by omega) (hCard n x)
  let V : (n : Nat) → (Fin n → Bool) → PublicCoinVerifier :=
    fun n x => fl93ArithVerifier (G n x) (p n)
  refine ⟨p, fun n => ⟨hpPrime n, by simpa using hpLe n⟩, ⟨V, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n x
    unfold V fl93ArithVerifier fl93VerifierTime G
    simp only [AltTimeSpaceMachine.toAltGridMachine]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hMt n x) 1))))
  · intro n x
    unfold V fl93ArithVerifier fl93VerifierSpace G
    simp only [AltTimeSpaceMachine.toAltGridMachine]
    exact Nat.add_le_add_right
      (Nat.add_le_add_left (clog_two_mono (Nat.add_le_add_right (hMt n x) 1)) _) _
  · intro n x
    unfold V fl93ArithVerifier G
    simp only [AltTimeSpaceMachine.toAltGridMachine]
    exact Nat.mul_le_mul_right _ (hMt n x)
  · intro n x hx
    have hacc : (G n x).accepts = true := by
      unfold G
      rw [AltTimeSpaceMachine.toAltGridMachine_accepts]
      exact (hMa n x).mpr hx
    rw [fl93ArithVerifier_completeness (by omega) (h2p n) (G n x) hacc]
  · intro n x hnx
    have hrej : (G n x).accepts = false := by
      unfold G
      rw [AltTimeSpaceMachine.toAltGridMachine_accepts]
      cases h : (M n x).accepts
      · rfl
      · exfalso; exact hnx ((hMa n x).mp h)
    have hpB : 15 * (G n x).timeBound * S n * (2 - 1) < p n := by
      have htb : (G n x).timeBound = (M n x).timeBound := rfl
      rw [htb]
      have hle : 15 * (M n x).timeBound * S n * (2 - 1) ≤ 15 * T n * S n * (2 - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 (hMt n x)))
      exact lt_of_le_of_lt hle (hpGt n)
    exact fl93ArithVerifier_soundness_le_third (by omega) (h2p n) (G n x) hpB hrej

/-! ## Section 2: Simultaneous `ATISP(T, S) ⊆ IP(poly(T), O(S + log T))` & `PSPACE ⊆ IP` -/

/-- Block-radix bit-width `b(T) = max 1 (Nat.clog 2 (T + 2))` for the Fortnow–Lund
simultaneous time–space embedding. -/
def fl93BlockBits (T : Nat) : Nat := max 1 (Nat.clog 2 (T + 2))

/-- Block dimension `m(T, S) = max 1 ((S + b - 1) / b)` ensuring `2 ^ S ≤ (2 ^ b) ^ m`. -/
def fl93BlockDim (T S : Nat) : Nat :=
  let b := fl93BlockBits T
  max 1 ((S + b - 1) / b)

/-- `fl93BlockBits T ≥ 1`. -/
theorem fl93BlockBits_pos (T : Nat) : 1 ≤ fl93BlockBits T := le_max_left _ _

/-- `2 ^ S ≤ (2 ^ fl93BlockBits T) ^ fl93BlockDim T S`. -/
theorem two_pow_le_block_grid (T S : Nat) :
    2 ^ S ≤ (2 ^ fl93BlockBits T) ^ fl93BlockDim T S := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  let b := fl93BlockBits T
  have hb : 1 ≤ b := fl93BlockBits_pos T
  have hceil : S ≤ b * ((S + b - 1) / b) := by
    have hdiv := Nat.div_add_mod (S + b - 1) b
    have hmod : (S + b - 1) % b < b := Nat.mod_lt _ (by omega)
    omega
  exact le_trans hceil (Nat.mul_le_mul_left b (le_max_right 1 _))

/-- Product bound `fl93BlockDim T S * fl93BlockBits T ≤ S + fl93BlockBits T`. -/
theorem blockDim_mul_blockBits_le (T S : Nat) :
    fl93BlockDim T S * fl93BlockBits T ≤ S + fl93BlockBits T := by
  unfold fl93BlockDim
  dsimp only
  let b := fl93BlockBits T
  change max 1 ((S + b - 1) / b) * b ≤ S + b
  have hb : 1 ≤ b := fl93BlockBits_pos T
  by_cases h1 : (S + b - 1) / b ≤ 1
  · have hmax : max 1 ((S + b - 1) / b) = 1 := max_eq_left h1
    rw [hmax, Nat.one_mul]
    omega
  · have hmax : max 1 ((S + b - 1) / b) = (S + b - 1) / b := max_eq_right (by omega)
    rw [hmax, Nat.mul_comm]
    have hmul : b * ((S + b - 1) / b) ≤ S + b - 1 := Nat.mul_div_le (S + b - 1) b
    omega

/-- **Flagship Theorem 2 (`fl93_atisp_subseteq_ip`):**
Simultaneous alternating time–space `ATISP(T, S)` embeds into perfect-completeness public-coin
`IP` via the block-radix `(m, B)` Fortnow–Lund protocol (`B = 2 ^ fl93BlockBits (T n)`,
`m = fl93BlockDim (T n) (S n)`). When `S n ≤ T n + 2`, verifier space is **`O(S n + log(T n + 2))`**
and verifier time is polynomial in `T n`! -/
theorem fl93_atisp_subseteq_ip {L : BoolLang} {T S : Nat → Nat} (h : InATISP L T S) :
    ∃ (p : Nat → Nat),
      let b : Nat → Nat := fun n => fl93BlockBits (T n)
      let B : Nat → Nat := fun n => 2 ^ b n
      let m : Nat → Nat := fun n => fl93BlockDim (T n) (S n)
      (∀ n, Nat.Prime (p n) ∧
        p n ≤ 2 * max 2 (max (B n) (15 * T n * m n * (B n - 1)))) ∧
      InPublicCoinIP_Perfect L
        (fun n => fl93VerifierTime (T n) (m n) (B n) (p n))
        (fun n => fl93VerifierSpace (T n) (m n) (p n))
        (fun n => T n * (2 * m n + 1)) := by
  obtain ⟨M, hMt, hMs, hMa⟩ := h
  let b : Nat → Nat := fun n => fl93BlockBits (T n)
  let B : Nat → Nat := fun n => 2 ^ b n
  let m : Nat → Nat := fun n => fl93BlockDim (T n) (S n)
  have hBpos : ∀ n, 0 < B n := fun n => Nat.two_pow_pos (b n)
  have hPrimeEx : ∀ n : Nat, ∃ p : Nat, Nat.Prime p ∧
      B n ≤ p ∧ 15 * T n * m n * (B n - 1) < p ∧
      p ≤ 2 * max 2 (max (B n) (15 * T n * m n * (B n - 1))) :=
    fun n => exists_fl93_prime (T n) (m n) (B n)
  choose p hpPrime hBp hpGt hpLe using hPrimeEx
  have : ∀ n, Fact (Nat.Prime (p n)) := fun n => ⟨hpPrime n⟩
  have hCard : ∀ n x, Fintype.card (M n x).Cfg ≤ (B n) ^ (m n) := fun n x =>
    le_trans (M n x).card_le
      (le_trans (Nat.pow_le_pow_right (by omega) (hMs n x)) (two_pow_le_block_grid (T n) (S n)))
  let G : (n : Nat) → (Fin n → Bool) → AltGridMachine (m n) (B n) :=
    fun n x => (M n x).toAltGridMachine (hBpos n) (hCard n x)
  let V : (n : Nat) → (Fin n → Bool) → PublicCoinVerifier :=
    fun n x => fl93ArithVerifier (G n x) (p n)
  refine ⟨p, fun n => ⟨hpPrime n, hpLe n⟩, ⟨V, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n x
    unfold V fl93ArithVerifier fl93VerifierTime G
    simp only [AltTimeSpaceMachine.toAltGridMachine]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hMt n x) 1))))
  · intro n x
    unfold V fl93ArithVerifier fl93VerifierSpace G
    simp only [AltTimeSpaceMachine.toAltGridMachine]
    exact Nat.add_le_add_right
      (Nat.add_le_add_left (clog_two_mono (Nat.add_le_add_right (hMt n x) 1)) _) _
  · intro n x
    unfold V fl93ArithVerifier G
    simp only [AltTimeSpaceMachine.toAltGridMachine]
    exact Nat.mul_le_mul_right _ (hMt n x)
  · intro n x hx
    have hacc : (G n x).accepts = true := by
      unfold G
      rw [AltTimeSpaceMachine.toAltGridMachine_accepts]
      exact (hMa n x).mpr hx
    rw [fl93ArithVerifier_completeness (hBpos n) (hBp n) (G n x) hacc]
  · intro n x hnx
    have hrej : (G n x).accepts = false := by
      unfold G
      rw [AltTimeSpaceMachine.toAltGridMachine_accepts]
      cases h : (M n x).accepts
      · rfl
      · exfalso; exact hnx ((hMa n x).mp h)
    have hpB : 15 * (G n x).timeBound * m n * (B n - 1) < p n := by
      have htb : (G n x).timeBound = (M n x).timeBound := rfl
      rw [htb]
      have hle : 15 * (M n x).timeBound * m n * (B n - 1) ≤ 15 * T n * m n * (B n - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 (hMt n x)))
      exact lt_of_le_of_lt hle (hpGt n)
    exact fl93ArithVerifier_soundness_le_third (hBpos n) (hBp n) (G n x) hpB hrej

/-- Explicit `O(S + log T)` space bound for the block-radix Fortnow–Lund verifier whenever
`S ≤ T + 2`: `fl93VerifierSpace T (fl93BlockDim T S) p ≤ 100 * (S + Nat.clog 2 (T + 2) + 1)`. -/
theorem fl93_atisp_space_linear_bound {T S p : Nat} (hST : S ≤ T + 2)
    (hpLe : p ≤ 2 * max 2 (max (2 ^ fl93BlockBits T)
      (15 * T * fl93BlockDim T S * (2 ^ fl93BlockBits T - 1)))) :
    fl93VerifierSpace T (fl93BlockDim T S) p ≤ 100 * (S + Nat.clog 2 (T + 2) + 1) := by
  let b := fl93BlockBits T
  let B := 2 ^ b
  let m := fl93BlockDim T S
  have hb1 : 1 ≤ b := fl93BlockBits_pos T
  have hblog : Nat.clog 2 (T + 2) ≤ b := le_max_right 1 _
  have hbLe : b ≤ Nat.clog 2 (T + 2) + 1 := by
    unfold b fl93BlockBits
    exact max_le (by omega) (Nat.le_succ _)
  have hTleB : T + 2 ≤ B := by
    change T + 2 ≤ 2 ^ b
    exact le_trans (Nat.le_pow_clog Nat.one_lt_two (T + 2)) (Nat.pow_le_pow_right (by omega) hblog)
  have hmLeB : m ≤ B := by
    change max 1 ((S + b - 1) / b) ≤ B
    apply max_le (by omega)
    by_cases hS0 : S = 0
    · subst hS0
      have : (0 + b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · have : (S + b - 1) / b ≤ S := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have : S ≤ b * S := Nat.le_mul_of_pos_left S (by omega)
        omega
      omega
  have hpBound : p ≤ 32 * B ^ 3 := by
    have h1B : 1 ≤ B := Nat.one_le_two_pow
    have hB3 : 2 ≤ 16 * B ^ 3 := by
      have : 1 ≤ B ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    have hmax : max 2 (max B (15 * T * m * (B - 1))) ≤ 16 * B ^ 3 := by
      apply max_le hB3
      apply max_le
      · calc B = B * 1 := (Nat.mul_one B).symm
          _ ≤ B * B ^ 2 := Nat.mul_le_mul_left B (Nat.one_le_pow _ _ (by omega))
          _ = B ^ 3 := by ring
          _ ≤ 16 * B ^ 3 := by omega
      · calc
          15 * T * m * (B - 1) ≤ 15 * B * B * B := by
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 (by omega)) hmLeB)
              (Nat.sub_le B 1)
          _ = 15 * B ^ 3 := by ring
          _ ≤ 16 * B ^ 3 := by omega
    calc
      p ≤ 2 * max 2 (max B (15 * T * m * (B - 1))) := hpLe
      _ ≤ 2 * (16 * B ^ 3) := Nat.mul_le_mul_left 2 hmax
      _ = 32 * B ^ 3 := by ring
  have hlogP : Nat.clog 2 p ≤ 3 * b + 5 := by
    calc
      Nat.clog 2 p ≤ Nat.clog 2 (32 * B ^ 3) := clog_two_mono hpBound
      _ = Nat.clog 2 (2 ^ (3 * b + 5)) := by
        congr 1; unfold B; rw [← pow_mul, pow_add]; ring
      _ = 3 * b + 5 := clog_two_two_pow _
  have hmb : m * b ≤ S + b := blockDim_mul_blockBits_le T S
  have hmLe : m ≤ S + b := le_trans (Nat.le_mul_of_pos_right m (by omega)) hmb
  have hlogT : Nat.clog 2 (T + 1) ≤ b := le_trans (clog_two_mono (by omega)) hblog
  have hlogM : Nat.clog 2 (2 * m + 2) ≤ 2 * m + 2 := clog_two_le_self _
  unfold fl93VerifierSpace
  have hterm1 : (4 * m + 6) * (Nat.clog 2 p + 1) ≤ (4 * m + 6) * (3 * b + 6) :=
    Nat.mul_le_mul_left _ (by omega)
  have hmul : (4 * m + 6) * (3 * b + 6) = 12 * (m * b) + 24 * m + 18 * b + 36 := by ring
  nlinarith

/-- **PSPACE Specialization (`fl93_pspace_in_ip`):**
Every language in `ATISP(C * (n + 2)^k, C * (n + 2)^k)` (polynomial alternating time and space,
characterizing `PSPACE = AP`) admits a polynomial-time, polynomial-space, polynomial-round
public-coin interactive proof with completeness `= 1` and soundness `≤ 1 / 3`. -/
theorem fl93_pspace_in_ip {L : BoolLang} {C k : Nat}
    (h : InATISP L (fun n => C * (n + 2) ^ k) (fun n => C * (n + 2) ^ k)) :
    ∃ (T_ip S_ip R_ip : Nat → Nat) (C_t d_t C_s d_s C_r d_r : Nat),
      InPublicCoinIP_Perfect L T_ip S_ip R_ip ∧
      (∀ n, T_ip n ≤ C_t * (n + 2) ^ d_t) ∧
      (∀ n, S_ip n ≤ C_s * (n + 2) ^ d_s) ∧
      (∀ n, R_ip n ≤ C_r * (n + 2) ^ d_r) := by
  obtain ⟨p, hpProps, hIP⟩ := fl93_nc_hypercube_in_ip h
  let P : Nat → Nat := fun n => C * (n + 2) ^ k
  let T_ip : Nat → Nat := fun n => fl93VerifierTime (P n) (P n) 2 (p n)
  let S_ip : Nat → Nat := fun n => fl93VerifierSpace (P n) (P n) (p n)
  let R_ip : Nat → Nat := fun n => P n * (2 * P n + 1)
  have h1pow : ∀ n, 1 ≤ (n + 2) ^ k := fun n => Nat.one_le_pow _ _ (by omega)
  have hpPoly : ∀ n, p n ≤ 32 * (C + 1) ^ 2 * (n + 2) ^ (2 * k) := by
    intro n
    have hle := (hpProps n).2
    have h12k : 1 ≤ (n + 2) ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
    have h15 : 15 * P n * P n ≤ 15 * (C + 1) ^ 2 * (n + 2) ^ (2 * k) := by
      have hP : P n ≤ (C + 1) * (n + 2) ^ k := Nat.mul_le_mul_right _ (by omega)
      calc
        15 * P n * P n ≤ 15 * ((C + 1) * (n + 2) ^ k) * ((C + 1) * (n + 2) ^ k) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 15 hP) hP
        _ = 15 * (C + 1) ^ 2 * ((n + 2) ^ k * (n + 2) ^ k) := by ring
        _ = 15 * (C + 1) ^ 2 * (n + 2) ^ (2 * k) := by rw [← pow_add, two_mul]
    have hmax : max 2 (max 2 (15 * P n * P n)) ≤ 16 * (C + 1) ^ 2 * (n + 2) ^ (2 * k) := by
      have h1C : 1 ≤ (C + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hprod : 16 ≤ 16 * (C + 1) ^ 2 * (n + 2) ^ (2 * k) := by
        calc
          16 = 16 * 1 * 1 := by ring
          _ ≤ 16 * (C + 1) ^ 2 * (n + 2) ^ (2 * k) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1C) h12k
      apply max_le (by omega)
      apply max_le (by omega)
      exact le_trans h15 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    calc
      p n ≤ 2 * max 2 (max 2 (15 * P n * P n)) := hle
      _ ≤ 2 * (16 * (C + 1) ^ 2 * (n + 2) ^ (2 * k)) := Nat.mul_le_mul_left 2 hmax
      _ = 32 * (C + 1) ^ 2 * (n + 2) ^ (2 * k) := by ring
  refine ⟨T_ip, S_ip, R_ip,
    (C + 1) * (2 * C + 1) * (C + 3) * 3 * (32 * (C + 1) ^ 2 + 1), k + k + k + 2 * k,
    (4 * C + 6) * (32 * (C + 1) ^ 2 + 1) + (C + 1) + (2 * C + 2), k + 2 * k,
    C * (2 * C + 1), k + k,
    hIP, ?_, ?_, ?_⟩
  · intro n
    unfold T_ip fl93VerifierTime fl93MsgDeg
    have h1 : P n + 1 ≤ (C + 1) * (n + 2) ^ k := by have := h1pow n; dsimp [P]; nlinarith
    have h2 : 2 * P n + 1 ≤ (2 * C + 1) * (n + 2) ^ k := by have := h1pow n; dsimp [P]; nlinarith
    have h3 : max (2 * (2 - 1)) (P n * (2 - 1)) + 1 ≤ (C + 3) * (n + 2) ^ k := by
      have := h1pow n
      have hmax : max (2 * (2 - 1)) (P n * (2 - 1)) ≤ P n + 2 := by apply max_le <;> omega
      have hP : P n = C * (n + 2) ^ k := rfl
      nlinarith
    have h4 : Nat.clog 2 (p n) + 1 ≤ (32 * (C + 1) ^ 2 + 1) * (n + 2) ^ (2 * k) := by
      have hcle := clog_two_le_self (p n)
      have hpp := hpPoly n
      have h12k : 1 ≤ (n + 2) ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul_right 3
      (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)) h4
    refine le_trans hprod ?_
    simp only [pow_add]
    exact le_of_eq (by ring)
  · intro n
    unfold S_ip fl93VerifierSpace
    have h1k := h1pow n
    have h12k : 1 ≤ (n + 2) ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
    have h13k : 1 ≤ (n + 2) ^ (k + 2 * k) := Nat.one_le_pow _ _ (by omega)
    have hA : 4 * P n + 6 ≤ (4 * C + 6) * (n + 2) ^ k := by dsimp [P]; nlinarith
    have hB : Nat.clog 2 (p n) + 1 ≤ (32 * (C + 1) ^ 2 + 1) * (n + 2) ^ (2 * k) := by
      have hcle := clog_two_le_self (p n)
      have hpp := hpPoly n
      nlinarith
    have hC : Nat.clog 2 (P n + 1) ≤ (C + 1) * (n + 2) ^ (k + 2 * k) := by
      have hcle := clog_two_le_self (P n + 1)
      have hle : P n + 1 ≤ (C + 1) * (n + 2) ^ k := by dsimp [P]; nlinarith
      have hpow : (n + 2) ^ k ≤ (n + 2) ^ (k + 2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans hcle (le_trans hle (Nat.mul_le_mul_left _ hpow))
    have hD : Nat.clog 2 (2 * P n + 2) ≤ (2 * C + 2) * (n + 2) ^ (k + 2 * k) := by
      have hcle := clog_two_le_self (2 * P n + 2)
      have hle : 2 * P n + 2 ≤ (2 * C + 2) * (n + 2) ^ k := by dsimp [P]; nlinarith
      have hpow : (n + 2) ^ k ≤ (n + 2) ^ (k + 2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans hcle (le_trans hle (Nat.mul_le_mul_left _ hpow))
    have hAB : (4 * P n + 6) * (Nat.clog 2 (p n) + 1) ≤
        (4 * C + 6) * (32 * (C + 1) ^ 2 + 1) * (n + 2) ^ (k + 2 * k) := by
      calc
        _ ≤ ((4 * C + 6) * (n + 2) ^ k) * ((32 * (C + 1) ^ 2 + 1) * (n + 2) ^ (2 * k)) :=
          Nat.mul_le_mul hA hB
        _ = (4 * C + 6) * (32 * (C + 1) ^ 2 + 1) * ((n + 2) ^ k * (n + 2) ^ (2 * k)) := by ring
        _ = (4 * C + 6) * (32 * (C + 1) ^ 2 + 1) * (n + 2) ^ (k + 2 * k) := by rw [pow_add]
    have hsum : (4 * P n + 6) * (Nat.clog 2 (p n) + 1) + Nat.clog 2 (P n + 1) +
        Nat.clog 2 (2 * P n + 2) ≤
        ((4 * C + 6) * (32 * (C + 1) ^ 2 + 1) + (C + 1) + (2 * C + 2)) * (n + 2) ^ (k + 2 * k) := by
      nlinarith
    exact hsum
  · intro n
    unfold R_ip
    have h1k := h1pow n
    have h2 : 2 * P n + 1 ≤ (2 * C + 1) * (n + 2) ^ k := by dsimp [P]; nlinarith
    calc
      P n * (2 * P n + 1) ≤ (C * (n + 2) ^ k) * ((2 * C + 1) * (n + 2) ^ k) :=
        Nat.mul_le_mul le_rfl h2
      _ = C * (2 * C + 1) * ((n + 2) ^ k * (n + 2) ^ k) := by ring
      _ = C * (2 * C + 1) * (n + 2) ^ (k + k) := by rw [pow_add]

/-! ## Section 3: Converse Simulation (`IP ⊆ ATISP`) and Deterministic Bellman Upper Bounds -/

/-- Explicit upper bound on `simTimeBound V` in terms of rounds `R`, message bits `bM`, and coin
bits `bC`. -/
theorem simTimeBound_le_of_bounds (V : PublicCoinVerifier) {R bM bC : Nat}
    (hR : V.rounds ≤ R) (hM : msgBits V.msgCard ≤ bM) (hC : coinBits V.coinCard ≤ bC) :
    simTimeBound V ≤ R * (bM + bC * (R * bC + 2)) := by
  have hbK : budgetBits V.coinCard V.rounds ≤ R * bC + 1 := by
    unfold budgetBits
    have hpow : V.coinCard ^ V.rounds + 1 ≤ 2 ^ (R * bC + 1) := by
      have h1 : V.coinCard ^ V.rounds ≤ 2 ^ (R * bC) := by
        calc
          V.coinCard ^ V.rounds ≤ (2 ^ bC) ^ V.rounds :=
            Nat.pow_le_pow_left
              (le_trans (Nat.le_pow_clog Nat.one_lt_two V.coinCard)
                (Nat.pow_le_pow_right (by omega) hC)) _
          _ = 2 ^ (bC * V.rounds) := (pow_mul 2 bC V.rounds).symm
          _ ≤ 2 ^ (R * bC) := Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right bC hR)
      have hpos : 1 ≤ 2 ^ (R * bC) := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    exact Nat.clog_le_of_le_pow hpow
  unfold simTimeBound simStepsPerRound
  exact Nat.mul_le_mul hR (Nat.add_le_add hM (Nat.mul_le_mul hC (by omega)))

/-- Explicit upper bound on `simSpaceBound V` in terms of rounds `R`, message bits `bM`, and coin
bits `bC`. -/
theorem simSpaceBound_le_of_bounds (V : PublicCoinVerifier) {R bM bC : Nat}
    (hR : V.rounds ≤ R) (hM : msgBits V.msgCard ≤ bM) (hC : coinBits V.coinCard ≤ bC) :
    simSpaceBound V ≤
      (R + 1) + R * bM + R * bC + (R * bC + 1) + 3 +
      (max bM (R * bC + 1) + 1) + max bM (R * bC + 1) + (bC + 1) + bC := by
  have hbK : budgetBits V.coinCard V.rounds ≤ R * bC + 1 := by
    unfold budgetBits
    have hpow : V.coinCard ^ V.rounds + 1 ≤ 2 ^ (R * bC + 1) := by
      have h1 : V.coinCard ^ V.rounds ≤ 2 ^ (R * bC) := by
        calc
          V.coinCard ^ V.rounds ≤ (2 ^ bC) ^ V.rounds :=
            Nat.pow_le_pow_left
              (le_trans (Nat.le_pow_clog Nat.one_lt_two V.coinCard)
                (Nat.pow_le_pow_right (by omega) hC)) _
          _ = 2 ^ (bC * V.rounds) := (pow_mul 2 bC V.rounds).symm
          _ ≤ 2 ^ (R * bC) := Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right bC hR)
      have hpos : 1 ≤ 2 ^ (R * bC) := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    exact Nat.clog_le_of_le_pow hpow
  have hmax : max (msgBits V.msgCard) (budgetBits V.coinCard V.rounds) ≤ max bM (R * bC + 1) :=
    max_le_max hM hbK
  unfold simSpaceBound
  dsimp only
  have h1 : Nat.clog 2 (V.rounds + 1) ≤ R + 1 :=
    le_trans (clog_two_le_self _) (Nat.add_le_add_right hR 1)
  have h2 : V.rounds * msgBits V.msgCard ≤ R * bM := Nat.mul_le_mul hR hM
  have h3 : V.rounds * coinBits V.coinCard ≤ R * bC := Nat.mul_le_mul hR hC
  have h4 : Nat.clog 2 (max (msgBits V.msgCard) (budgetBits V.coinCard V.rounds) + 1) ≤
      max bM (R * bC + 1) + 1 :=
    le_trans (clog_two_le_self _) (Nat.add_le_add_right hmax 1)
  have h5 : Nat.clog 2 (coinBits V.coinCard + 1) ≤ bC + 1 :=
    le_trans (clog_two_le_self _) (Nat.add_le_add_right hC 1)
  omega

/-- **Flagship Theorem 3 (`fl93_ip_subseteq_atisp`):**
Converse simulation: every public-coin interactive proof with completeness `c ≤ 1`, soundness
`s < c`, rounds `≤ R n`, message bit-width `≤ bM n`, and coin bit-width `≤ bC n` is decided by an
alternating machine in `ATISP(T_alt, S_alt)` with `T_alt = R · (bM + bC · (R · bC + 2))` and
`S_alt = O(R · (bM + bC) + bM + bC)`. -/
theorem fl93_ip_subseteq_atisp {L : BoolLang} {T S R bM bC : Nat → Nat} {c s : ℚ}
    (P : PublicCoinIPFamily T S R) (hDec : P.Decides L c s) (hsc : s < c) (hc1 : c ≤ 1)
    (hMsg : ∀ n x, msgBits (P.verifier n x).msgCard ≤ bM n)
    (hCoin : ∀ n x, coinBits (P.verifier n x).coinCard ≤ bC n) :
    InATISP L
      (fun n => R n * (bM n + bC n * (R n * bC n + 2)))
      (fun n =>
        (R n + 1) + R n * bM n + R n * bC n + (R n * bC n + 1) + 3 +
        (max (bM n) (R n * bC n + 1) + 1) + max (bM n) (R n * bC n + 1) + (bC n + 1) + bC n) :=
  fl93_ip_to_alternating_sim P hDec hsc hc1 _ _
    (fun n x => simTimeBound_le_of_bounds (P.verifier n x) (P.rounds_le n x) (hMsg n x) (hCoin n x))
    (fun n x => simSpaceBound_le_of_bounds (P.verifier n x) (P.rounds_le n x) (hMsg n x) (hCoin n x))

/-- Exact deterministic Bellman tree evaluation cost for an `r`-round public-coin protocol with
message alphabet `M` and coin alphabet `C`: visits `(M * C) ^ r` leaf transcripts using recursion
stack depth `r` (`r * (msgBits M + coinBits C)` bits of transcript storage). -/
def bellmanEvalNodes (M C r : Nat) : Nat := (M * C) ^ r

/-- Deterministic Bellman decision predicate for a `PublicCoinVerifier V` at ceiling threshold
`K = ⌈c · C ^ r⌉`. -/
def bellmanDecide (V : PublicCoinVerifier) (c : ℚ) : Bool :=
  decide (Nat.ceil (c * ((V.coinCard ^ V.rounds : Nat) : ℚ)) ≤
    bellmanCount V.msgCard V.coinCard V.msgCard_pos V.rounds V.decideTranscript)

/-- **Deterministic Bellman Upper Bound (`fl93_ip_upper_bound`):**
Every public-coin interactive proof with gap `s < c ≤ 1` is decided deterministically by
`bellmanDecide`, whose recursion tree has size `(M * C) ^ r ≤ 2 ^ (r * (bM + bC))` (`DTIME(2^{O(T)})`)
and recursion stack space `O(r * (bM + bC))` (`PSPACE` for polynomial-transcript `IP`). -/
theorem fl93_ip_upper_bound {L : BoolLang} {T S R bM bC : Nat → Nat} {c s : ℚ}
    (P : PublicCoinIPFamily T S R) (hDec : P.Decides L c s) (hsc : s < c) (hc1 : c ≤ 1)
    (hMsg : ∀ n x, msgBits (P.verifier n x).msgCard ≤ bM n)
    (hCoin : ∀ n x, coinBits (P.verifier n x).coinCard ≤ bC n) :
    (∀ n x, bellmanDecide (P.verifier n x) c = true ↔ L n x) ∧
    (∀ n x,
      bellmanEvalNodes (P.verifier n x).msgCard (P.verifier n x).coinCard (P.verifier n x).rounds ≤
        2 ^ (R n * (bM n + bC n))) := by
  obtain ⟨hcomp, hsound⟩ := hDec
  constructor
  · intro n x
    unfold bellmanDecide
    rw [decide_eq_true_iff]
    have hsep := ceil_threshold_separates hsc hc1
      ((P.verifier n x).coinCard ^ (P.verifier n x).rounds)
      (Nat.pow_pos (P.verifier n x).coinCard_pos)
    constructor
    · intro hle
      by_contra hnx
      have hs := hsound n x hnx
      unfold optProverProb bellmanVal at hs
      exact hsep.2.2 _ (by simpa [Nat.cast_pow] using hs) hle
    · intro hx
      have hc := hcomp n x hx
      unfold optProverProb bellmanVal at hc
      exact hsep.2.1 _ (by simpa [Nat.cast_pow] using hc)
  · intro n x
    unfold bellmanEvalNodes
    have hM : (P.verifier n x).msgCard ≤ 2 ^ bM n :=
      le_trans (Nat.le_pow_clog Nat.one_lt_two _) (Nat.pow_le_pow_right (by omega) (hMsg n x))
    have hC : (P.verifier n x).coinCard ≤ 2 ^ bC n :=
      le_trans (Nat.le_pow_clog Nat.one_lt_two _) (Nat.pow_le_pow_right (by omega) (hCoin n x))
    calc
      ((P.verifier n x).msgCard * (P.verifier n x).coinCard) ^ (P.verifier n x).rounds
          ≤ (2 ^ bM n * 2 ^ bC n) ^ (P.verifier n x).rounds :=
        Nat.pow_le_pow_left (Nat.mul_le_mul hM hC) _
      _ = (2 ^ (bM n + bC n)) ^ (P.verifier n x).rounds := by rw [pow_add]
      _ = 2 ^ ((bM n + bC n) * (P.verifier n x).rounds) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (R n * (bM n + bC n)) := by
        apply Nat.pow_le_pow_right (by omega)
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (P.rounds_le n x)

/-! ## Section 4: Concrete Witness, Sharpness Separations, and Degree-Blowup Necessity -/

/-- Explicit concrete 2-layer alternating circuit (`T = 2`, `m = 2`, `B = 2`) parameterized by
`flag : Bool`: layer 2 is universal (`∀`), layer 1 is existential (`∃`), and leaf `(1, 1)` carries
`flag`, so `(concreteAltCircuit true).accepts = true` while
`(concreteAltCircuit false).accepts = false`. -/
def concreteAltCircuit (flag : Bool) : AltGridMachine 2 2 where
  timeBound := 2
  mode := fun t _ => if t = 1 then .forallMode else .existsMode
  leftNext := fun t u =>
    if t = 1 then (fun _ => 0)
    else (fun i => if i = 0 then u 0 else 0)
  rightNext := fun t u =>
    if t = 1 then (fun _ => 1)
    else (fun i => if i = 0 then u 0 else 1)
  leafVal := fun u =>
    if u 0 = 0 then (u 1 == 1)
    else if u 1 = 1 then flag else false
  startCfg := fun _ => 0

/-- Concrete evaluation of `concreteAltCircuit true` is `true`. -/
theorem concreteAltCircuit_true_accepts : (concreteAltCircuit true).accepts = true := by decide

/-- Concrete evaluation of `concreteAltCircuit false` is `false`. -/
theorem concreteAltCircuit_false_accepts : (concreteAltCircuit false).accepts = false := by decide

/-- Verified primality of `61` (`61 > 15 * 2 * 2 * 1 = 60`). -/
theorem prime_61 : Nat.Prime 61 := by decide

/-- **Concrete Non-Vacuous Fortnow–Lund Witness (`fl93_concrete_qbf_ip_witness`):**
Over the verified prime field `ZMod 61`, `fl93ArithVerifier (concreteAltCircuit flag) 61` achieves
exact completeness `= 1` on the accepting instance `flag = true` and explicit soundness
`≤ 20 / 61 < 1 / 3` on the rejecting instance `flag = false`, in `10` public-coin rounds. -/
theorem fl93_concrete_qbf_ip_witness :
    letI : Fact (Nat.Prime 61) := ⟨prime_61⟩
    (fl93ArithVerifier (concreteAltCircuit true) 61).rounds = 10 ∧
    optProverProb (fl93ArithVerifier (concreteAltCircuit true) 61) = 1 ∧
    optProverProb (fl93ArithVerifier (concreteAltCircuit false) 61) ≤ (20 / 61 : ℚ) ∧
    ((20 / 61 : ℚ) < 1 / 3) := by
  have : Fact (Nat.Prime 61) := ⟨prime_61⟩
  refine ⟨rfl, ?_, ?_, by norm_num⟩
  · exact fl93ArithVerifier_completeness (p := 61) (by omega) (by omega)
      (concreteAltCircuit true) concreteAltCircuit_true_accepts
  · have h := fl93ArithVerifier_soundness (p := 61) (by omega) (by omega)
      (concreteAltCircuit false) concreteAltCircuit_false_accepts
    have htb : (concreteAltCircuit false).timeBound = 2 := rfl
    rw [htb] at h
    exact le_trans h (by norm_num)

/-- **Soundness-Threshold Sharpness (`fl93_threshold_sharpness`):**
Whenever the soundness threshold meets or exceeds completeness (`0 ≤ c ≤ s` and `c ≤ 1`),
**every** Boolean language `L : BoolLang` (without any computability or complexity assumption)
lies in `InPublicCoinIP L (fun _ => 1) (fun _ => 1) (fun _ => 1) c s` via a trivial silent-prover
verifier accepting an exact `c`-fraction of coins independently of the input. -/
theorem fl93_threshold_sharpness {c s : ℚ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hcs : c ≤ s)
    (L : BoolLang) :
    InPublicCoinIP L (fun _ => 1) (fun _ => 1) (fun _ => 1) c s := by
  let a : Nat := c.num.toNat
  let d : Nat := c.den
  have hdPos : 0 < d := c.den_pos
  have haNonneg : (0 : ℤ) ≤ c.num := Rat.num_nonneg.mpr hc0
  have haCast : (a : ℤ) = c.num := Int.toNat_of_nonneg haNonneg
  have hcd : (a : ℚ) / (d : ℚ) = c := by
    have h1 : ((a : ℤ) : ℚ) = (c.num : ℚ) := by exact_mod_cast haCast
    have h2 : (a : ℚ) = (c.num : ℚ) := by simpa using h1
    rw [h2]
    exact Rat.num_div_den c
  have haLe : a ≤ d := by
    have hdq : (0 : ℚ) < (d : ℚ) := by positivity
    have hle : (a : ℚ) / (d : ℚ) ≤ 1 := by rw [hcd]; exact hc1
    rw [div_le_one hdq] at hle
    exact_mod_cast hle
  let V : PublicCoinVerifier :=
    { rounds := 1
      msgCard := 1
      coinCard := d
      msgCard_pos := Nat.one_pos
      coinCard_pos := hdPos
      timeBound := 1
      spaceBound := 1
      decideTranscript := fun _ cs => decide ((cs 0).val < a) }
  have hprob : optProverProb V = c := by
    unfold optProverProb bellmanVal
    simp only [V, pow_one]
    have hcnt : bellmanCount 1 d Nat.one_pos 1 (fun _ cs => decide ((cs 0).val < a)) = a := by
      rw [bellmanCount_succ]
      have hconst : ∀ m : Fin 1,
          (∑ coin : Fin d,
            bellmanCount 1 d Nat.one_pos 0
              (fun _ cs =>
                decide (((Fin.cons (α := fun _ => Fin d) coin cs) 0).val < a))) = a := by
        intro m
        simp only [bellmanCount_zero, Fin.cons_zero]
        have hsum :
            (∑ coin : Fin d, if decide (coin.val < a) = true then 1 else 0) =
            (Finset.univ.filter (fun coin : Fin d => coin.val < a)).card := by
          simp
        rw [hsum]
        have hbij :
            (Finset.univ.filter (fun coin : Fin d => coin.val < a)).card =
            (Finset.range a).card := by
          refine Finset.card_bij (fun coin _ => coin.val) ?_ ?_ ?_
          · intro coin hcoin
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hcoin).2
          · intro c₁ _ c₂ _ h
            exact Fin.ext h
          · intro x hx
            have hxa : x < a := Finset.mem_range.mp hx
            exact ⟨⟨x, lt_of_lt_of_le hxa haLe⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩, rfl⟩
        rw [hbij, Finset.card_range]
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun m _ => le_of_eq (hconst m))
      · exact le_trans (le_of_eq (hconst ⟨0, Nat.one_pos⟩).symm)
          (Finset.le_sup' (f := fun _ : Fin 1 =>
            ∑ coin : Fin d,
              bellmanCount 1 d Nat.one_pos 0
                (fun _ cs =>
                  decide (((Fin.cons (α := fun _ => Fin d) coin cs) 0).val < a)))
            (Finset.mem_univ (⟨0, Nat.one_pos⟩ : Fin 1)))
    rw [hcnt, hcd]
  refine ⟨⟨fun _ _ => V, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩, ?_, ?_⟩
  · intro _ _ _; rw [hprob]
  · intro _ _ _; rw [hprob]; exact hcs

/-- **Small-Prime Cheating Prover (`fl93_small_prime_identity_cheating_prover`):**
Over any prime field `ZMod p`, if the allowed polynomial degree bound satisfies `p ≤ d`, the
explicit nonzero Frobenius polynomial `X ^ p - X` has degree `p ≤ d` yet evaluates to `0` at every
`α : ZMod p`. Consequently, an explicit cheating prover fools the 1-round random-evaluation
zero-test verifier on a nonzero polynomial with **probability `1`**. -/
theorem fl93_small_prime_identity_cheating_prover {p d : Nat} [Fact (Nat.Prime p)] (hpd : p ≤ d) :
    let frobPoly : Polynomial (ZMod p) := Polynomial.X ^ p - Polynomial.X
    let zeroTestV : PublicCoinVerifier :=
      { rounds := 1
        msgCard := p ^ (d + 1)
        coinCard := p
        msgCard_pos := Nat.pow_pos (Fact.out : Nat.Prime p).pos
        coinCard_pos := (Fact.out : Nat.Prime p).pos
        timeBound := d + 1
        spaceBound := Nat.clog 2 p + 1
        decideTranscript := fun ms cs =>
          let g := decodePoly p d (ms 0)
          decide (g ≠ 0 ∧ g.eval (coinToZMod (cs 0)) = 0) }
    frobPoly ≠ 0 ∧
    frobPoly.natDegree ≤ d ∧
    (∀ α : ZMod p, frobPoly.eval α = 0) ∧
    (∃ P : ProverStrategy zeroTestV.rounds zeroTestV.msgCard zeroTestV.coinCard,
      accProb zeroTestV P = 1) ∧
    optProverProb zeroTestV = 1 := by
  intro frobPoly zeroTestV
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hdeg : frobPoly.natDegree = p := by
    unfold frobPoly
    have hlt : (Polynomial.X : Polynomial (ZMod p)).natDegree <
        (Polynomial.X ^ p : Polynomial (ZMod p)).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hne : frobPoly ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have heval : ∀ α : ZMod p, frobPoly.eval α = 0 := by
    intro α
    simp only [frobPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      ZMod.pow_card, sub_self]
  let cheatMsg : Fin (p ^ (d + 1)) := encodePoly p d frobPoly
  let cheatP : ProverStrategy zeroTestV.rounds zeroTestV.msgCard zeroTestV.coinCard :=
    fun _ _ => cheatMsg
  have hdec : decodePoly p d cheatMsg = frobPoly :=
    decodePoly_encodePoly p d frobPoly (by omega)
  have hall : ∀ coins, zeroTestV.decideTranscript (strategyMsgs cheatP coins) coins = true := by
    intro coins
    simp only [zeroTestV, strategyMsgs, cheatP, hdec, decide_eq_true_eq]
    exact ⟨hne, heval _⟩
  have hopt : optProverProb zeroTestV = 1 :=
    (optProverProb_eq_one_iff zeroTestV).mpr ⟨cheatP, hall⟩
  have hacc : accProb zeroTestV cheatP = 1 := by
    unfold accProb accCount stratAccCount
    have hfilt :
        Finset.univ.filter (fun coins : Fin zeroTestV.rounds → Fin zeroTestV.coinCard =>
          zeroTestV.decideTranscript (strategyMsgs cheatP coins) coins = true) = Finset.univ := by
      ext coins; simp [hall coins]
    rw [hfilt]
    have hcard : (Finset.univ : Finset (Fin zeroTestV.rounds → Fin zeroTestV.coinCard)).card =
        zeroTestV.coinCard ^ zeroTestV.rounds := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hpos : (zeroTestV.coinCard : ℚ) ^ zeroTestV.rounds ≠ 0 := by
      have := zeroTestV.coinCard_pos; positivity
    rw [hcard, Nat.cast_pow, div_self hpos]
  exact ⟨hne, by omega, heval, ⟨cheatP, hacc⟩, hopt⟩

/-- **Small-Prime Sum-Check Soundness Failure (`fl93_sumcheck_small_prime_soundness_failure`):**
For `p = 2` and `d = 2` (violating `p > 3 * d`), on a 1-round sum-check over `Fin 2` against the
constant-zero polynomial (`trueSum = 0`) with FALSE claim `claim = 1`, an explicit cheating prover
sending `g(X) = X` passes the sum check and fools the verifier with probability **`1 / 2 > 1 / 3`**. -/
theorem fl93_sumcheck_small_prime_soundness_failure :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let scV : PublicCoinVerifier :=
      { rounds := 1
        msgCard := 2 ^ 3
        coinCard := 2
        msgCard_pos := by decide
        coinCard_pos := by decide
        timeBound := 4
        spaceBound := 4
        decideTranscript :=
          sumCheckPred 2 2 2 2 1 0
            (fun _ c _ _ => decide (c = 0))
            (1 : ZMod 2) }
    ∃ P : ProverStrategy scV.rounds scV.msgCard scV.coinCard,
      (1 / 3 : ℚ) < accProb scV P ∧ accProb scV P = 1 / 2 ∧ (1 / 2 : ℚ) ≤ optProverProb scV := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let scV : PublicCoinVerifier :=
    { rounds := 1
      msgCard := 2 ^ 3
      coinCard := 2
      msgCard_pos := by decide
      coinCard_pos := by decide
      timeBound := 4
      spaceBound := 4
      decideTranscript :=
        sumCheckPred 2 2 2 2 1 0
          (fun _ c _ _ => decide (c = 0))
          (1 : ZMod 2) }
  let gCheat : Polynomial (ZMod 2) := Polynomial.X
  have hdeg : gCheat.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_X]; decide
  have hdec : decodePoly 2 2 (encodePoly 2 2 gCheat) = gCheat :=
    decodePoly_encodePoly 2 2 gCheat hdeg
  let cheatP : ProverStrategy scV.rounds scV.msgCard scV.coinCard :=
    fun _ _ => encodePoly 2 2 gCheat
  have hsum : (∑ a : Fin 2, gCheat.eval (a.val : ZMod 2)) = (1 : ZMod 2) := by
    simp [gCheat, Fin.sum_univ_two]
  have hevalCoin : ∀ coins : Fin 1 → Fin 2,
      scV.decideTranscript (strategyMsgs cheatP coins) coins = decide (coins 0 = 0) := by
    intro coins
    dsimp only [scV, sumCheckPred, strategyMsgs, cheatP]
    simp only [hdec, hdeg, hsum, and_self, ↓reduceIte]
    have h0 : (gCheat.eval (coinToZMod (coins 0)) = 0) ↔ (coins 0 = 0) := by
      simp only [gCheat, Polynomial.eval_X, coinToZMod]
      generalize coins 0 = x
      fin_cases x <;> simp
    exact decide_eq_decide.mpr h0
  have hcount : accCount scV cheatP = 1 := by
    unfold accCount stratAccCount
    have hfilt :
        Finset.univ.filter (fun coins : Fin 1 → Fin 2 =>
          scV.decideTranscript (strategyMsgs cheatP coins) coins = true) =
        {fun _ => 0} := by
      ext coins
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        hevalCoin coins, decide_eq_true_eq]
      constructor
      · intro h0; funext i; fin_cases i; exact h0
      · intro h; rw [h]
    rw [hfilt, Finset.card_singleton]
  have hprob : accProb scV cheatP = 1 / 2 := by
    unfold accProb
    rw [hcount]
    norm_num [scV]
  refine ⟨cheatP, by rw [hprob]; norm_num, hprob, ?_⟩
  rw [← hprob]
  exact accProb_le_optProverProb scV cheatP

/-- Unlinearized `k`-fold universal quantification polynomial over any commutative ring `R`:
starts at `P_0(X) = X` and replaces each universal quantifier by `P_{k+1}(X) = P_k(X) · P_k(X + 1)`
without applying Fortnow–Lund's linearization operator. -/
noncomputable def unlinearizedPoly (R : Type) [CommRing R] : Nat → Polynomial R
  | 0 => Polynomial.X
  | k + 1 => unlinearizedPoly R k * (unlinearizedPoly R k).comp (Polynomial.X + 1)

/-- Over any nontrivial commutative ring `R` without zero divisors (in particular every prime field
`ZMod p` and `ℚ`), `unlinearizedPoly R k` is monic of exact degree `2 ^ k`. -/
theorem unlinearizedPoly_monic_and_natDegree
    (R : Type) [CommRing R] [Nontrivial R] [NoZeroDivisors R] :
    ∀ k : Nat, (unlinearizedPoly R k).Monic ∧ (unlinearizedPoly R k).natDegree = 2 ^ k
  | 0 => ⟨Polynomial.monic_X, by simp [unlinearizedPoly]⟩
  | k + 1 => by
      obtain ⟨hmon, hdeg⟩ := unlinearizedPoly_monic_and_natDegree R k
      have hX1mon : (Polynomial.X + 1 : Polynomial R).Monic := Polynomial.monic_X_add_C 1
      have hX1deg : (Polynomial.X + 1 : Polynomial R).natDegree = 1 := Polynomial.natDegree_X_add_C 1
      have hcompMon : ((unlinearizedPoly R k).comp (Polynomial.X + 1)).Monic :=
        hmon.comp hX1mon (by omega)
      have hcompDeg : ((unlinearizedPoly R k).comp (Polynomial.X + 1)).natDegree = 2 ^ k := by
        rw [Polynomial.natDegree_comp, hdeg, hX1deg, Nat.mul_one]
      refine ⟨hmon.mul hcompMon, ?_⟩
      unfold unlinearizedPoly
      rw [hmon.natDegree_mul hcompMon, hdeg, hcompDeg]
      ring

/-- **Degree-Blowup Necessity Witness (`fl93_degree_blowup_without_linearization`):**
Without Fortnow–Lund's linearization operator, `k` nested universal quantifiers blow up polynomial
degree exponentially to `2 ^ k` over every prime field `ZMod p`. In particular, for any fixed
prime modulus `p`, at depth `k = Nat.clog 2 p` the unlinearized degree already satisfies
`p ≤ (unlinearizedPoly (ZMod p) k).natDegree`, rendering Schwartz–Zippel soundness `d / p ≥ 1`
vacuous and entering the probability-`1` cheating-prover regime of
`fl93_small_prime_identity_cheating_prover` — whereas `ldeLinePoly` maintains degree
`≤ m * (B - 1)` uniformly across all depths `T`. -/
theorem fl93_degree_blowup_without_linearization (p : Nat) [Fact (Nat.Prime p)] :
    (∀ k : Nat, (unlinearizedPoly (ZMod p) k).natDegree = 2 ^ k) ∧
    (∃ k : Nat, k = Nat.clog 2 p ∧ p ≤ (unlinearizedPoly (ZMod p) k).natDegree) := by
  refine ⟨fun k => (unlinearizedPoly_monic_and_natDegree (ZMod p) k).2,
    ⟨Nat.clog 2 p, rfl, ?_⟩⟩
  rw [(unlinearizedPoly_monic_and_natDegree (ZMod p) (Nat.clog 2 p)).2]
  exact Nat.le_pow_clog Nat.one_lt_two p

end PNP.FL93InteractiveAlternationTheorem
