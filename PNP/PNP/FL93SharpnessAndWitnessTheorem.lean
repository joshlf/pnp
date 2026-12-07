/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FL93ATISPToIPAndUpperBoundCore
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.Finite.Basic

/-!
# Fortnow–Lund (1993) Sharpness Contrasts and Executable `decide` Witnesses

This module proves three structural sharpness theorems showing why each component of the
Fortnow–Lund (1993) `ATISP(T, S) ⊆ IP(poly(T), O(S + log T))` protocol is forced, together with
five kernel-checked `decide` witnesses exercising the live algebraic and game-theoretic definitions.

## Main Results

1. **Sharpness Contrast 1 — Unlinearized Degree Blowup (`fl93_unlinearized_degree_blowup`):**
   - Without random-line degree reduction (`linePt`), `t`-step iterated squaring (`iterSquarePoly`)
     multiplies polynomial degree by `2 ^ t` (`natDegree_iterSquarePoly`), overtaking every
     polynomial prime modulus bound `c * (t + 1) ^ k` (`exists_two_pow_gt_poly`), whereas
     Fortnow–Lund's affine line restriction keeps degree uniformly `≤ m * (D - 1)` regardless of `t`.

2. **Sharpness Contrast 2 — Small-Field Soundness Breakdown (`fl93_small_field_soundness_failure`):**
   - Over every prime field `ZMod p`, the nonzero monic polynomial `X ^ p - X` of degree `p`
     vanishes at every field element (`eval_X_pow_prime_sub_X`), causing soundness `1` whenever
     message degree reaches `p`.
   - Over `ZMod 2`, a concrete cheating prover sending `q(x) = x² - x` matches the zero polynomial
     everywhere (`accProb = 1`), and even a degree-`1` sumcheck round over `ZMod 2` admits
     soundness error `1 / 2 > 1 / 3` (`zmod2_degree1_sumcheck_soundness_half`).

3. **Sharpness Contrast 3 — Step-Counter Space Lower Bound (`fl93_step_counter_space_lower_bound`):**
   - Any autonomous (round-oblivious) finite-state verifier with `Fintype.card State < t` repeats
     a state within `t` transitions by pigeonhole (`autonomous_pigeonhole_cycle`), so tracking
     exact depth `t` forces `t ≤ Fintype.card State` and hence `Nat.log 2 t ≤ spaceBits` (and
     `Nat.clog 2 t ≤ spaceBits`), matching the `+ log T` term in `O(S + log T)`.

4. **Executable `decide` Witnesses (`Section 4`):**
   - `fl93_witness_zmod7_random_line`: `ZMod 7` random-line combination reducing 2 evaluations of a
     concrete bilinear transition predicate to 1 evaluation with exact root-count soundness `≤ 2 / 7`.
   - `fl93_witness_val2_zmod11_completeness`: `2`-step alternating `∃`/`∀` game tree (`Val_2`)
     verified identically by direct evaluation and by a `ZMod 11` `2`-round Fortnow–Lund verifier
     with `100%` completeness (`121 / 121` coin pairs).
   - `fl93_witness_zmod2_soundness_breakdown`: `ZMod 2` `x² - x ≡ 0` soundness collapse (`decide`).
   - `fl93_witness_optAccProb_two_round`: exact `optAccProb = 3 / 4` optimal-prover `max`-over-`avg`
     value on a `2`-round public-coin protocol (`decide`), strictly beating every memoryless
     non-adaptive strategy.
   - `fl93_witness_bit_packing_roundtrip`: exact `packBits`/`unpackBits` roundtrip on a `6`-bit
     configuration (`decide`).
-/

set_option autoImplicit false

namespace PNP.FL93SharpnessAndWitnessTheorem

open scoped BigOperators
open Polynomial Finset
open PNP.FL93PublicCoinIPAndAltSpaceCore
open PNP.FL93ATISPToIPAndUpperBoundCore

/-! ## Section 1: Sharpness Contrast 1 — Unlinearized Degree Blowup -/

/-- Naive unlinearized `t`-step recursive squaring `P ↦ P * P` modeling unreduced alternating
conjunction (`arithAnd`) without degree linearization or random-line reduction. -/
noncomputable def iterSquarePoly {p : ℕ} : ℕ → Polynomial (ZMod p) → Polynomial (ZMod p)
  | 0, P => P
  | t + 1, P => iterSquarePoly t P * iterSquarePoly t P

/-- Iterated squaring preserves nonzeroness over any prime field `ZMod p`. -/
theorem iterSquarePoly_ne_zero {p : ℕ} [Fact p.Prime] {P : Polynomial (ZMod p)} (hP : P ≠ 0) :
    ∀ t : ℕ, iterSquarePoly t P ≠ 0
  | 0 => hP
  | t + 1 => mul_ne_zero (iterSquarePoly_ne_zero hP t) (iterSquarePoly_ne_zero hP t)

/-- Exact exponential degree blowup: `(iterSquarePoly t P).natDegree = 2 ^ t * P.natDegree`. -/
theorem natDegree_iterSquarePoly {p : ℕ} [Fact p.Prime] {P : Polynomial (ZMod p)} (hP : P ≠ 0) :
    ∀ t : ℕ, (iterSquarePoly t P).natDegree = 2 ^ t * P.natDegree
  | 0 => by simp [iterSquarePoly]
  | t + 1 => by
    have hne := iterSquarePoly_ne_zero hP t
    simp only [iterSquarePoly]
    rw [Polynomial.natDegree_mul hne hne, natDegree_iterSquarePoly hP t, pow_succ']
    ring

/-- For `P = X`, `iterSquarePoly t X` has exact degree `2 ^ t`. -/
theorem natDegree_iterSquarePoly_X {p : ℕ} [Fact p.Prime] (t : ℕ) :
    (iterSquarePoly t (Polynomial.X : Polynomial (ZMod p))).natDegree = 2 ^ t := by
  rw [natDegree_iterSquarePoly Polynomial.X_ne_zero t, Polynomial.natDegree_X, Nat.mul_one]

/-- Strong exponential-over-polynomial dominance: for EVERY constant `c` and exponent `k`,
there exists `t₀` such that for all `t ≥ t₀`, `c * (t + 1) ^ k < 2 ^ t`. -/
theorem exists_two_pow_gt_poly (c k : ℕ) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → c * (t + 1) ^ k < 2 ^ t := by
  have hlin : ∀ b : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m → b * (m + 1) < 2 ^ m := by
    intro b
    refine ⟨max (b + 1) 5, fun m hm => ?_⟩
    have hsq : ∀ a : ℕ, 5 ≤ a → a * a < 2 ^ a := by
      intro a ha
      induction a, ha using Nat.le_induction with
      | base => decide
      | succ d hd ihd =>
        have hlin2 : 2 * d + 1 < d * d := by nlinarith
        rw [pow_succ']
        nlinarith
    have hm5 : 5 ≤ m := le_trans (le_max_right _ _) hm
    have hbm : b + 1 ≤ m := le_trans (le_max_left _ _) hm
    have h1 : b * (m + 1) ≤ m * m := by nlinarith
    exact lt_of_le_of_lt h1 (hsq m hm5)
  induction k generalizing c with
  | zero =>
    refine ⟨c + 1, fun t ht => ?_⟩
    rw [pow_zero, Nat.mul_one]
    exact lt_of_le_of_lt (by omega : c ≤ t) Nat.lt_two_pow_self
  | succ k ih =>
    obtain ⟨M₁, hM₁⟩ := ih (c * 2 ^ (k + 1))
    obtain ⟨M₂, hM₂⟩ := hlin 2
    refine ⟨2 * max M₁ M₂, fun t ht => ?_⟩
    set m := t / 2
    have hm1 : M₁ ≤ m := by omega
    have hm2 : M₂ ≤ m := by omega
    have h2m : 2 * m ≤ t := by omega
    have ht1 : t + 1 ≤ 2 * (m + 1) := by omega
    have hA : c * 2 ^ (k + 1) * (m + 1) ^ k < 2 ^ m := hM₁ m hm1
    have hB : 2 * (m + 1) < 2 ^ m := hM₂ m hm2
    have hpow_le : c * (t + 1) ^ (k + 1) ≤ c * 2 ^ (k + 1) * (m + 1) ^ k * (2 * (m + 1)) := by
      have h1 : (t + 1) ^ (k + 1) ≤ (2 * (m + 1)) ^ (k + 1) := Nat.pow_le_pow_left ht1 (k + 1)
      have h2 : (2 * (m + 1)) ^ (k + 1) = 2 ^ (k + 1) * (m + 1) ^ (k + 1) := Nat.mul_pow _ _ _
      have h3 : (m + 1) ^ (k + 1) = (m + 1) ^ k * (m + 1) := pow_succ _ _
      have h4 : c * (t + 1) ^ (k + 1) ≤ c * (2 ^ (k + 1) * ((m + 1) ^ k * (m + 1))) := by
        rw [← h3, ← h2]
        exact Nat.mul_le_mul_left c h1
      have h5 : c * (2 ^ (k + 1) * ((m + 1) ^ k * (m + 1))) ≤
          c * 2 ^ (k + 1) * (m + 1) ^ k * (2 * (m + 1)) := by
        have : c * 2 ^ (k + 1) * (m + 1) ^ k * (2 * (m + 1)) =
            2 * (c * (2 ^ (k + 1) * ((m + 1) ^ k * (m + 1)))) := by ring
        omega
      exact le_trans h4 h5
    have hprod : c * 2 ^ (k + 1) * (m + 1) ^ k * (2 * (m + 1)) < 2 ^ m * 2 ^ m :=
      Nat.mul_lt_mul'' hA hB
    have h2pow : 2 ^ m * 2 ^ m ≤ 2 ^ t := by
      rw [← pow_add, show m + m = 2 * m by omega]
      exact Nat.pow_le_pow_right (by omega) h2m
    exact lt_of_le_of_lt hpow_le (lt_of_lt_of_le hprod h2pow)

/-- **Sharpness Theorem 1 (`fl93_unlinearized_degree_blowup`):**
Without Fortnow–Lund's random-line degree reduction (`linePt`), `t`-step iterated squaring blows
polynomial degree up to `2 ^ t`, strictly exceeding any polynomial prime modulus `c * (t + 1) ^ k`
for all sufficiently large `t` (making Schwartz–Zippel error `deg / p > 1`), whereas Fortnow–Lund's
line restriction `ldeLinePoly` keeps degree bounded by `m * (D - 1)` uniformly in `t`. -/
theorem fl93_unlinearized_degree_blowup (c k : ℕ) :
    (∀ (p : ℕ) [Fact p.Prime] (t : ℕ),
      (iterSquarePoly t (Polynomial.X : Polynomial (ZMod p))).natDegree = 2 ^ t) ∧
    (∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ (p : ℕ) [Fact p.Prime], p ≤ c * (t + 1) ^ k →
        (1 : ℚ) < ((iterSquarePoly t (Polynomial.X : Polynomial (ZMod p))).natDegree : ℚ) /
          (p : ℚ)) ∧
    (∀ (p m D : ℕ) (f : Cfg m D → ZMod p) (xL xR : Fin m → ZMod p),
      (ldeLinePoly f xL xR).natDegree ≤ m * (D - 1)) := by
  refine ⟨fun p _ t => natDegree_iterSquarePoly_X t, ?_,
    fun p m D f xL xR => natDegree_ldeLinePoly_le f xL xR⟩
  obtain ⟨t₀, ht₀⟩ := exists_two_pow_gt_poly c k
  refine ⟨t₀, fun t ht p hp hp_le => ?_⟩
  rw [natDegree_iterSquarePoly_X t]
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.out.pos
  rw [one_lt_div hp_pos]
  exact Nat.cast_lt.mpr (lt_of_le_of_lt hp_le (ht₀ t ht))

/-! ## Section 2: Sharpness Contrast 2 — Small-Field Soundness Failure -/

/-- Over every prime field `ZMod p`, the monic degree-`p` polynomial `X ^ p - X` is nonzero yet
vanishes at EVERY element of `ZMod p`. -/
theorem eval_X_pow_prime_sub_X {p : ℕ} [hp : Fact p.Prime] :
    ((Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ≠ 0) ∧
    ((Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).natDegree = p) ∧
    (∀ x : ZMod p, (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).eval x = 0) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hdeg : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).natDegree = p := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow p
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
  have hne : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  refine ⟨hne, hdeg, fun x => ?_⟩
  simp [ZMod.pow_card]

/-- Concrete 1-round zero-test public-coin verifier over `ZMod p` for degree-`≤ d` polynomials:
accepts a prover message `q` on coin `r : ZMod p` iff `evalCoeffs q r = 0`. -/
def zeroTestVerifier (p d : ℕ) :
    StreamingPublicCoinVerifier Bool (Fin (d + 1) → ZMod p) (ZMod p) where
  rounds := 1
  initState := true
  step _ s q r := s && decide (evalCoeffs q r = 0)
  finalAccept s := s
  spaceBits := 1
  timeSteps := 1

/-- Cheating coefficient vector for `X ^ 2 - X` (equivalently `X ^ 2 + X`) over `ZMod 2`. -/
def zmod2CheatingCoeffs : Fin 3 → ZMod 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

/-- `zmod2CheatingCoeffs` represents a nonzero degree-`2` polynomial (`coeff 2 = 1 ≠ 0`) that
evaluates to `0` at every element of `ZMod 2`, achieving exact soundness `1` against
`zeroTestVerifier 2 2`. -/
theorem zmod2_cheating_prover_soundness_one :
    coeffsToPoly zmod2CheatingCoeffs ≠ 0 ∧
    (∀ x : ZMod 2, evalCoeffs zmod2CheatingCoeffs x = 0) ∧
    accProb (zeroTestVerifier 2 2) (fun _ => zmod2CheatingCoeffs) = 1 := by
  have hne : coeffsToPoly zmod2CheatingCoeffs ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : Polynomial (ZMod 2) => P.coeff 2) h0
    simp only [coeffsToPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
    rw [Fin.sum_univ_three] at hc
    norm_num [zmod2CheatingCoeffs] at hc
  have heval : ∀ x : ZMod 2, evalCoeffs zmod2CheatingCoeffs x = 0 := by decide
  have hnum : accNum (zeroTestVerifier 2 2) (fun _ => zmod2CheatingCoeffs) = 2 := by decide
  have hacc : accProb (zeroTestVerifier 2 2) (fun _ => zmod2CheatingCoeffs) = 1 := by
    rw [accProb_eq_div, hnum]
    simp [zeroTestVerifier, ZMod.card]
  exact ⟨hne, heval, hacc⟩

/-- Even for a degree-`1` sumcheck round over `ZMod 2`, a cheating prover claiming `1` when the
true polynomial is `0` (sum `0`) sends `q(x) = x`, passes `q(0) + q(1) = 1`, and matches `0` on
half the field (`1 / 2 > 1 / 3`). -/
theorem zmod2_degree1_sumcheck_soundness_half :
    let q : Fin 2 → ZMod 2 := ![0, 1]
    sumcheckRoundCheck (p := 2) 2 (1 : ZMod 2) q = true ∧
    ((Finset.univ.filter fun r : ZMod 2 => evalCoeffs q r = 0).card : ℚ) / (2 : ℚ) = (1 : ℚ) / 2 ∧
    (1 : ℚ) / 3 < ((Finset.univ.filter fun r : ZMod 2 => evalCoeffs q r = 0).card : ℚ) / (2 : ℚ) := by
  have hchk : sumcheckRoundCheck (p := 2) 2 (1 : ZMod 2) ![0, 1] = true := by decide
  have hcard : (Finset.univ.filter fun r : ZMod 2 => evalCoeffs (![0, 1] : Fin 2 → ZMod 2) r = 0).card = 1 := by
    decide
  refine ⟨hchk, ?_, ?_⟩ <;> rw [hcard] <;> norm_num

/-- **Sharpness Theorem 2 (`fl93_small_field_soundness_failure`):**
Unifies the general `ZMod p` degree-`p` soundness-`1` breakdown (`X ^ p - X`), the concrete
`ZMod 2` degree-`2` cheating prover achieving `accProb = 1`, and the `ZMod 2` degree-`1` sumcheck
soundness breach `1 / 2 > 1 / 3`. -/
theorem fl93_small_field_soundness_failure :
    (∀ (p : ℕ) [Fact p.Prime],
      (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ≠ 0 ∧
      ∀ x : ZMod p, (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).eval x = 0) ∧
    (coeffsToPoly zmod2CheatingCoeffs ≠ 0 ∧
      accProb (zeroTestVerifier 2 2) (fun _ => zmod2CheatingCoeffs) = 1) ∧
    (∃ q : Fin 2 → ZMod 2,
      sumcheckRoundCheck (p := 2) 2 (1 : ZMod 2) q = true ∧
      (1 : ℚ) / 3 <
        ((Finset.univ.filter fun r : ZMod 2 => evalCoeffs q r = 0).card : ℚ) / (2 : ℚ)) := by
  refine ⟨fun p _ => ⟨(eval_X_pow_prime_sub_X (p := p)).1, (eval_X_pow_prime_sub_X (p := p)).2.2⟩,
    ⟨zmod2_cheating_prover_soundness_one.1, zmod2_cheating_prover_soundness_one.2.2⟩, ?_⟩
  exact ⟨![0, 1], zmod2_degree1_sumcheck_soundness_half.1, zmod2_degree1_sumcheck_soundness_half.2.2⟩

/-! ## Section 3: Sharpness Contrast 3 — Step-Counter Space Lower Bound (`+ log T`) -/

/-- Iterates an autonomous (round-oblivious) transition function `δ : State → State` for `k` steps
from initial state `s₀`. -/
def runAuto {State : Type} (δ : State → State) (s₀ : State) : ℕ → State
  | 0 => s₀
  | k + 1 => δ (runAuto δ s₀ k)

/-- Autonomous transition iteration satisfies the shift identity
`runAuto δ s₀ (a + b) = runAuto δ (runAuto δ s₀ a) b`. -/
theorem runAuto_add {State : Type} (δ : State → State) (s₀ : State) (a : ℕ) :
    ∀ b : ℕ, runAuto δ s₀ (a + b) = runAuto δ (runAuto δ s₀ a) b
  | 0 => rfl
  | b + 1 => congrArg δ (runAuto_add δ s₀ a b)

/-- **Autonomous Pigeonhole Cycle Lemma:** if `Fintype.card State < t`, then any autonomous
transition function `δ : State → State` visits the exact same state at two distinct steps
`0 ≤ i < j < t`, and therefore reaches the exact same terminal state at strictly shorter depth
`t - (j - i) < t` as at depth `t`. -/
theorem autonomous_pigeonhole_cycle {State : Type} [Fintype State]
    (δ : State → State) (s₀ : State) {t : ℕ} (hlt : Fintype.card State < t) :
    ∃ t' : ℕ, t' < t ∧ runAuto δ s₀ t' = runAuto δ s₀ t := by
  have hcard : Fintype.card State < Fintype.card (Fin t) := by simpa using hlt
  obtain ⟨a, b, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin t => runAuto δ s₀ i.val) hcard
  have hord : a.val < b.val ∨ b.val < a.val := by
    have hval_ne : a.val ≠ b.val := fun h => hne (Fin.ext h)
    omega
  rcases hord with hab | hba
  · refine ⟨t - (b.val - a.val), by omega, ?_⟩
    have hsplit1 : t - (b.val - a.val) = a.val + (t - b.val) := by omega
    have hsplit2 : t = b.val + (t - b.val) := by omega
    rw [hsplit1, runAuto_add, heq]
    conv_rhs => rw [hsplit2, runAuto_add]
  · refine ⟨t - (a.val - b.val), by omega, ?_⟩
    have hsplit1 : t - (a.val - b.val) = b.val + (t - a.val) := by omega
    have hsplit2 : t = a.val + (t - a.val) := by omega
    rw [hsplit1, runAuto_add, ← heq]
    conv_rhs => rw [hsplit2, runAuto_add]

/-- **Sharpness Theorem 3 (`fl93_step_counter_space_lower_bound`):**
If an autonomous (round-oblivious) finite-state verifier with `Fintype.card State ≤ 2 ^ spaceBits`
distinguishes depth `t` from every strictly smaller depth `t' < t` (i.e., `finalAccept` evaluates
differently at step `t` than at every `t' < t`), then `t ≤ Fintype.card State`, forcing
`Nat.clog 2 t ≤ spaceBits` and (for `t ≥ 1`) `Nat.log 2 t ≤ spaceBits`.
Thus `O(1)` space without a `Θ(log T)` step counter cannot track protocol depth `T`. -/
theorem fl93_step_counter_space_lower_bound {State : Type} [Fintype State]
    (δ : State → State) (s₀ : State) (accept : State → Bool) (spaceBits t : ℕ)
    (hcard : Fintype.card State ≤ 2 ^ spaceBits)
    (hdist : ∀ t' : ℕ, t' < t → accept (runAuto δ s₀ t') ≠ accept (runAuto δ s₀ t)) :
    t ≤ Fintype.card State ∧ Nat.clog 2 t ≤ spaceBits ∧ (1 ≤ t → Nat.log 2 t ≤ spaceBits) := by
  have hge : t ≤ Fintype.card State := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t', ht'_lt, ht'_eq⟩ := autonomous_pigeonhole_cycle δ s₀ hlt
    exact hdist t' ht'_lt (congrArg accept ht'_eq)
  have hpow : t ≤ 2 ^ spaceBits := le_trans hge hcard
  have hclog : Nat.clog 2 t ≤ spaceBits := Nat.clog_le_of_le_pow hpow
  refine ⟨hge, hclog, fun ht1 => ?_⟩
  have hlog_mono := Nat.log_mono_right (b := 2) hpow
  rw [Nat.log_pow (by omega)] at hlog_mono
  exact hlog_mono

/-! ## Section 4: Executable `decide` Witnesses (`≥ 5` Kernel-Checked Witnesses) -/

/-- Concrete bilinear transition predicate `f(x₀, x₁) = x₀ * x₁ + x₀ + 2` over `(Fin 2 → ZMod 7)`. -/
def zmod7BilinearPred (x : Fin 2 → ZMod 7) : ZMod 7 :=
  x 0 * x 1 + x 0 + 2

/-- Left endpoint `(1, 2) ∈ (ZMod 7)²` for Witness 1. -/
def zmod7LeftPt : Fin 2 → ZMod 7 := ![1, 2]

/-- Right endpoint `(3, 5) ∈ (ZMod 7)²` for Witness 1. -/
def zmod7RightPt : Fin 2 → ZMod 7 := ![3, 5]

/-- Honest quadratic restriction of `zmod7BilinearPred` along `linePt zmod7LeftPt zmod7RightPt`:
`(1 + 2u)(2 + 3u) + (3 + 2u) = 5 + 9u + 6u² ≡ 5 + 2u + 6u² (mod 7)`. -/
def zmod7HonestLineCoeffs : Fin 3 → ZMod 7 := ![5, 2, 6]

/-- Cheating quadratic polynomial over `ZMod 7` with wrong left endpoint (`6 ≠ 5`) and distinct
coefficients. -/
def zmod7CheatLineCoeffs : Fin 3 → ZMod 7 := ![6, 2, 1]

/-- **Executable `decide` Witness 1 (`fl93_witness_zmod7_random_line`):**
Exact `ZMod 7` random-line combination `linePt c_L c_R r = (1 - r) c_L + r c_R` reducing 2
evaluations of the concrete bilinear predicate `zmod7BilinearPred` to 1 evaluation with exact
honest agreement on all `7` field points and exact cheating root-count `≤ 2` (`≤ 2 / 7`). -/
theorem fl93_witness_zmod7_random_line :
    zmod7BilinearPred (linePt zmod7LeftPt zmod7RightPt 0) = zmod7BilinearPred zmod7LeftPt ∧
    zmod7BilinearPred (linePt zmod7LeftPt zmod7RightPt 1) = zmod7BilinearPred zmod7RightPt ∧
    (∀ r : ZMod 7,
      evalCoeffs zmod7HonestLineCoeffs r =
        zmod7BilinearPred (linePt zmod7LeftPt zmod7RightPt r)) ∧
    evalCoeffs zmod7CheatLineCoeffs 0 ≠ zmod7BilinearPred zmod7LeftPt ∧
    (Finset.univ.filter fun r : ZMod 7 =>
      evalCoeffs zmod7CheatLineCoeffs r =
        zmod7BilinearPred (linePt zmod7LeftPt zmod7RightPt r)).card ≤ 2 := by
  decide

/-- Rational soundness corollary of `fl93_witness_zmod7_random_line`: cheating agreement fraction
over `ZMod 7` is at most `2 / 7`. -/
theorem fl93_witness_zmod7_random_line_prob :
    ((Finset.univ.filter fun r : ZMod 7 =>
      evalCoeffs zmod7CheatLineCoeffs r =
        zmod7BilinearPred (linePt zmod7LeftPt zmod7RightPt r)).card : ℚ) / (7 : ℚ) ≤
      (2 : ℚ) / 7 := by
  have hc : (Finset.univ.filter fun r : ZMod 7 =>
      evalCoeffs zmod7CheatLineCoeffs r =
        zmod7BilinearPred (linePt zmod7LeftPt zmod7RightPt r)).card ≤ 2 :=
    fl93_witness_zmod7_random_line.2.2.2.2
  have hcast : ((Finset.univ.filter fun r : ZMod 7 =>
      evalCoeffs zmod7CheatLineCoeffs r =
        zmod7BilinearPred (linePt zmod7LeftPt zmod7RightPt r)).card : ℚ) ≤ 2 :=
    Nat.cast_le.mpr hc
  linarith

/-- Concrete `4`-state (`m = 1, D = 4`) depth-`2` alternating `∃`/`∀` machine:
- `0` (init): `.exist` with children `leftSucc = 1`, `rightSucc = 2`;
- `1`: `.univ` with children `(3, 3)` (accepts at depth `1`);
- `2`: `.univ` with children `(3, 0)` (rejects at depth `1`, since `0` is non-accepting at depth `0`);
- `3`: `.acc` (halting accept). -/
def witnessVal2Machine : BinaryAltMachine 1 4 where
  mode c :=
    match (c 0).val with
    | 0 => .exist
    | 1 => .univ
    | 2 => .univ
    | _ => .acc
  leftSucc c :=
    match (c 0).val with
    | 0 => fun _ => ⟨1, by omega⟩
    | 1 => fun _ => ⟨3, by omega⟩
    | 2 => fun _ => ⟨3, by omega⟩
    | _ => fun _ => ⟨3, by omega⟩
  rightSucc c :=
    match (c 0).val with
    | 0 => fun _ => ⟨2, by omega⟩
    | 1 => fun _ => ⟨3, by omega⟩
    | 2 => fun _ => ⟨0, by omega⟩
    | _ => fun _ => ⟨3, by omega⟩
  init := fun _ => ⟨0, by omega⟩

/-- Exact degree-`≤ 3` coefficients of `u ↦ lagrange1D 11 4 d u` over `ZMod 11`:
- `L_0(u) = 1 + u² + 9u³` (`(u-1)(u-2)(u-3)/(-6)`),
- `L_1(u) = 3u + 3u² + 6u³` (`u(u-2)(u-3)/2`),
- `L_2(u) = 4u + 2u² + 5u³` (`u(u-1)(u-3)/(-2)`),
- `L_3(u) = 4u + 5u² + 2u³` (`u(u-1)(u-2)/6`). -/
def lagrange1D11Coeffs : Fin 4 → Fin 4 → ZMod 11
  | ⟨0, _⟩ => ![1, 0, 1, 9]
  | ⟨1, _⟩ => ![0, 3, 3, 6]
  | ⟨2, _⟩ => ![0, 4, 2, 5]
  | ⟨3, _⟩ => ![0, 4, 5, 2]

/-- Computable `ZMod 11` 1D Lagrange basis evaluation via `lagrange1D11Coeffs`. -/
def lagrange1D11 (d : Fin 4) (x : ZMod 11) : ZMod 11 :=
  evalCoeffs (lagrange1D11Coeffs d) x

/-- Honest coefficient vector of `u ↦ eqLDE 11 4 ![x] ![u]` over `ZMod 11`. -/
def eqLDE11Coeffs (x : ZMod 11) : Fin 4 → ZMod 11 :=
  fun k => ∑ d : Fin 4, lagrange1D11 d x * lagrange1D11Coeffs d k

/-- Honest coefficient vector of `u ↦ valLDE witnessVal2Machine 11 1 ![u]` over `ZMod 11`
(`Val_1(0) = 0, Val_1(1) = 1, Val_1(2) = 0, Val_1(3) = 1`, i.e., `L_1 + L_3`). -/
def val1LDE11Coeffs : Fin 4 → ZMod 11 :=
  fun k => lagrange1D11Coeffs ⟨1, by omega⟩ k + lagrange1D11Coeffs ⟨3, by omega⟩ k

/-- Degree-`3` univariate polynomial over `ZMod 11` equal to `evalCoeffs val1LDE11Coeffs` along
the affine line `u ↦ linePt ![1] ![2] u = ![1 + u]`:
- At `u = 0`: `1` (`Val_1(1) = true`),
- At `u = 1`: `0` (`Val_1(2) = false`),
- At `u = 2`: `1` (`Val_1(3) = true`),
- At `u = 10 = -1`: `0` (`Val_1(0) = false`).
Exact cubic interpolant over `ZMod 11`: `1 + 3 u + 10 u² + 8 u³`. -/
def witnessVal2Round0Coeffs : Fin 4 → ZMod 11 := ![1, 3, 10, 8]

/-- Computes the exact degree-`≤ 6` coefficient vector of the product of two degree-`≤ 3`
univariate polynomials over `ZMod 11`. -/
def mulCoeffs3 (a b : Fin 4 → ZMod 11) : Fin 7 → ZMod 11 :=
  fun k => ∑ i : Fin 4, ∑ j : Fin 4, if i.val + j.val = k.val then a i * b j else 0

/-- Concrete `2`-round Fortnow–Lund `ZMod 11` verifier for `witnessVal2Machine` (`Val_2`):
- Round 0 (random-line reduction of the top `∃` node `0` with children `1, 2`): prover sends
  degree-`≤ 3` line polynomial `q₀`; verifier checks `arithOr (q₀ 0) (q₀ 1) = 1`, draws `r₀ : ZMod 11`,
  and transitions to `(x₁, v₁) = (linePt ![1] ![2] r₀, q₀ r₀)`.
- Round 1 (arithmetized `1`-variable step sumcheck at `x₁` over `b ∈ Fin 4`): prover sends
  degree-`≤ 6` univariate polynomial `q₁` representing `eqLDE 11 4 x₁ b * valLDE M 11 1 b`;
  verifier checks `∑ b : Fin 4, q₁(b) = v₁`, draws `r₁ : ZMod 11`, and checks
  `q₁(r₁) = eqLDE11(x₁, r₁) * val1LDE11(r₁)`. -/
def witnessVal2ZMod11Verifier :
    StreamingPublicCoinVerifier (Bool × ZMod 11 × ZMod 11 × ZMod 11) (Fin 7 → ZMod 11) (ZMod 11) where
  rounds := 2
  initState := (true, 0, 1, 0)
  step rIdx s q coin :=
    if rIdx = 0 then
      let q3 : Fin 4 → ZMod 11 := fun i => q ⟨i.val, by omega⟩
      let ok' := s.1 && decide (arithOr (evalCoeffs q3 0) (evalCoeffs q3 1) = s.2.2.1)
      let x1 := linePt (p := 11) (m := 1) ![1] ![2] coin 0
      let v1 := evalCoeffs q3 coin
      (ok', x1, v1, 0)
    else
      let ok' := s.1 && sumcheckRoundCheck (p := 11) 4 s.2.2.1 q &&
        decide (evalCoeffs q coin =
          evalCoeffs (eqLDE11Coeffs s.2.1) coin * evalCoeffs val1LDE11Coeffs coin)
      (ok', s.2.1, evalCoeffs q coin, coin)
  finalAccept s := s.1
  spaceBits := 13
  timeSteps := 2

/-- Concrete computable honest prover for `witnessVal2ZMod11Verifier`. -/
def witnessVal2HonestProver : Prover (Fin 7 → ZMod 11) (ZMod 11)
  | [] => fun i => if h : i.val < 4 then witnessVal2Round0Coeffs ⟨i.val, h⟩ else 0
  | r0 :: _ =>
    let x1 := linePt (p := 11) (m := 1) ![1] ![2] r0 0
    mulCoeffs3 (eqLDE11Coeffs x1) val1LDE11Coeffs

/-- **Executable `decide` Witness 2 (`fl93_witness_val2_zmod11_completeness`):**
Exact `2`-step alternating `∃`/`∀` game tree (`witnessVal2Machine`, `Val_2`) verified identically by
direct evaluation (`true`), by the exact `ZMod 11` LDE line identity on all `11` field points, and
by `witnessVal2ZMod11Verifier` achieving `100%` completeness (`121 / 121` coin pairs), all checked
by `decide`. -/
theorem fl93_witness_val2_zmod11_completeness :
    witnessVal2Machine.val 2 witnessVal2Machine.init = true ∧
    witnessVal2Machine.val 1 (fun _ => ⟨1, by omega⟩) = true ∧
    witnessVal2Machine.val 1 (fun _ => ⟨2, by omega⟩) = false ∧
    (∀ a b : Fin 4, lagrange1D11 a (embedDigit 11 b) = if a = b then 1 else 0) ∧
    (∀ u : ZMod 11,
      evalCoeffs witnessVal2Round0Coeffs u =
        evalCoeffs val1LDE11Coeffs (linePt ![1] ![2] u 0)) ∧
    accNum witnessVal2ZMod11Verifier witnessVal2HonestProver = 121 := by
  decide

/-- Rational `100%` completeness corollary of `fl93_witness_val2_zmod11_completeness`. -/
theorem fl93_witness_val2_zmod11_prob_one :
    accProb witnessVal2ZMod11Verifier witnessVal2HonestProver = 1 := by
  rw [accProb_eq_div, fl93_witness_val2_zmod11_completeness.2.2.2.2.2]
  simp [witnessVal2ZMod11Verifier, ZMod.card]
  norm_num

/-- **Executable `decide` Witness 3 (`fl93_witness_zmod2_soundness_breakdown`):**
Exact `ZMod 2` soundness breakdown witness: `x² - x = 0` for all `x ∈ ZMod 2`, `zmod2CheatingCoeffs`
is nonzero at degree `2` yet passes `zeroTestVerifier 2 2` on both coins (`accNum = 2`), checked
by `decide`. -/
theorem fl93_witness_zmod2_soundness_breakdown :
    (∀ x : ZMod 2, x ^ 2 - x = 0) ∧
    zmod2CheatingCoeffs ⟨2, by omega⟩ ≠ 0 ∧
    (∀ x : ZMod 2, evalCoeffs zmod2CheatingCoeffs x = 0) ∧
    accNum (zeroTestVerifier 2 2) (fun _ => zmod2CheatingCoeffs) = 2 := by
  decide

/-- Concrete `2`-round public-coin verifier over `State = Fin 5`, `Msg = Fin 2`, `Coin = Fin 2`:
- Round 0 from state `0`:
  - `m₀ = 0, c₀ = 0 ↦ 1`; `m₀ = 0, c₀ = 1 ↦ 2`;
  - `m₀ = 1, c₀ = _ ↦ 3`.
- Round 1 (accepts iff terminal state is `4`):
  - from `1`: `m₁ = 0` accepts on both `c₁ ∈ {0, 1}` (`2 / 2`); `m₁ = 1` rejects;
  - from `2`: `m₁ = 1` accepts on `c₁ = 1` (`1 / 2`); `m₁ = 0` rejects;
  - from `3`: `m₁ = _` accepts only on `c₁ = 0` (`1 / 2`). -/
def witnessTwoRoundVerifier : StreamingPublicCoinVerifier (Fin 5) (Fin 2) (Fin 2) where
  rounds := 2
  initState := 0
  step rIdx s m c :=
    if rIdx = 0 then
      if m = 0 then (if c = 0 then 1 else 2) else 3
    else if s = 1 then
      if m = 0 then 4 else 0
    else if s = 2 then
      if m = 1 && c = 1 then 4 else 0
    else if s = 3 then
      if c = 0 then 4 else 0
    else 0
  finalAccept s := decide (s = 4)
  spaceBits := 3
  timeSteps := 2

/-- Optimal adaptive prover for `witnessTwoRoundVerifier`: sends `0` in round 0, then `0` if
`c₀ = 0` and `1` if `c₀ = 1`. -/
def witnessTwoRoundOptProver : Prover (Fin 2) (Fin 2)
  | [] => 0
  | c0 :: _ => if c0 = 0 then 0 else 1

/-- **Executable `decide` Witness 4 (`fl93_witness_optAccProb_two_round`):**
Exact `optAccNum = 3` (`optAccProb = 3 / 4`) optimal-prover `max`-over-`avg` game value on the
concrete `2`-round public-coin protocol `witnessTwoRoundVerifier`, attained by
`witnessTwoRoundOptProver` and strictly exceeding every history-oblivious prover (`≤ 2 / 4`),
all checked by `decide`. -/
theorem fl93_witness_optAccProb_two_round :
    optAccNum witnessTwoRoundVerifier 2 0 = 3 ∧
    accNum witnessTwoRoundVerifier witnessTwoRoundOptProver = 3 ∧
    (∀ m0 m1 : Fin 2,
      accNum witnessTwoRoundVerifier (fun h => if h.isEmpty then m0 else m1) ≤ 2) := by
  decide

/-- Rational optimal-prover value corollary of `fl93_witness_optAccProb_two_round`:
`optAccProb witnessTwoRoundVerifier = 3 / 4` and `witnessTwoRoundOptProver` attains it. -/
theorem fl93_witness_optAccProb_two_round_prob :
    optAccProb witnessTwoRoundVerifier = (3 : ℚ) / 4 ∧
    accProb witnessTwoRoundVerifier witnessTwoRoundOptProver = (3 : ℚ) / 4 := by
  constructor
  · rw [optAccProb_eq_div]
    change (optAccNum witnessTwoRoundVerifier 2 0 : ℚ) / (Fintype.card (Fin 2) : ℚ) ^ 2 = 3 / 4
    rw [fl93_witness_optAccProb_two_round.1]
    norm_num
  · rw [accProb_eq_div, fl93_witness_optAccProb_two_round.2.1]
    simp [witnessTwoRoundVerifier]
    norm_num

/-- Concrete `6`-bit configuration `101101` for Witness 5. -/
def witnessSixBitCfg : Cfg 6 2 :=
  fun i => if i.val % 2 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- **Executable `decide` Witness 5 (`fl93_witness_bit_packing_roundtrip`):**
Exact lossless `packBits`/`unpackBits` roundtrip on a `6`-bit configuration packed into `3`
`2`-bit blocks over `Fin 4`, checked by `decide`. -/
theorem fl93_witness_bit_packing_roundtrip :
    blockCount 6 2 = 3 ∧
    unpackBits 6 2 (by omega) (packBits 6 2 witnessSixBitCfg) = witnessSixBitCfg := by
  decide

end PNP.FL93SharpnessAndWitnessTheorem
