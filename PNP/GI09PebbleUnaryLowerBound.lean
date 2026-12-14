/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Nth
import PNP.GI09PebbleTwoWayCore

/-!
# Geffert–Ištoňová (2009) Theorem 1: Exponential Unary Separation (`pebble-2DFA` vs `2NFA`)

This module proves Theorem 1 of Viliam Geffert and Ľubomíra Ištoňová,
*"Translation from Classical Two-Way Automata to Pebble Two-Way Automata"*,
*EPTCS* 3:131–140 (2009), `doi:10.4204/EPTCS.3.12`, together with completely self-contained
elementary `ℕ`-only prime bounds:

1. **Elementary `ℕ`-Only Chebyshev & Primorial Bounds (`Section 1`):**
   Using only `Nat.four_pow_le_two_mul_self_mul_centralBinom` and `Nat.pow_factorization_choose_le`,
   proves `nthPrime i ≤ 2 * (i + 1) * (Nat.log 2 (i + 3) + 4)`,
   `2 + ∑_{i < m} p_i ≤ 2 + 2 * m^2 * (Nat.log 2 (m + 2) + 4)`, and
   `primorial m - 1 ≥ m! ≥ 2^((m / 2) * Nat.log 2 (m / 2))` (for `m ≥ 2`), using purely
   natural-number arithmetic without real numbers, rationals, or measure theory. Also explicitly
   witnesses that `p_6 = 13 ≠ 30 = p_1 p_2 p_3`, clarifying the subscript typographical slip in
   the paper's proof of Theorem 1.
2. **Explicit `(2 + ∑ p_i)`-State `pebble-2DFA` (`Section 2`):**
   Constructs `unaryPebbleAut m` recognizing `L_m = {1^ℓ : ℓ < M}` (`M = ∏_{i < m} p_i`) with
   exact state count `2 + ∑_{i < m} p_i`, handling both `w = ε` (`ℓ = 0`) and the direct `+1•`
   pebble advance on even-indexed (left-to-right) prime mismatches.
3. **Classical `2NFA` Lower Bound `|Q| ≥ M - 1` (`Section 3`):**
   Implements the `n → n + n!` endmarker-crossing pumping argument: U-turns and the post-endmarker
   accepting suffix embed verbatim, while full `⊢ ↔ ⊣` crossings repeat a pigeonhole loop of
   displacement `d ∣ n!` to stretch `1^{M - 1}` into `1^{(M - 1) + (M - 1)!}`.
-/

set_option autoImplicit false

namespace PNP.GI09PebbleUnaryLowerBound

open PNP.RS59FiniteAutomataCore
open PNP.GI09PebbleTwoWayCore

/-! ## Section 1: Elementary `ℕ`-Only Chebyshev Prime & Primorial Bounds -/

/-- The `i`-th prime number (`0`-indexed: `nthPrime 0 = 2`, `nthPrime 1 = 3`, ...). -/
noncomputable def nthPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

/-- Every `nthPrime i` is prime. -/
theorem nthPrime_prime (i : ℕ) : (nthPrime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

/-- `nthPrime i` is strictly positive. -/
theorem nthPrime_pos (i : ℕ) : 0 < nthPrime i :=
  (nthPrime_prime i).pos

/-- `nthPrime i ≥ 2`. -/
theorem two_le_nthPrime (i : ℕ) : 2 ≤ nthPrime i :=
  (nthPrime_prime i).two_le

/-- `nthPrime` is strictly increasing. -/
theorem nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- `nthPrime i ≥ i + 2` for every `i : ℕ`. -/
theorem add_two_le_nthPrime : ∀ i : ℕ, i + 2 ≤ nthPrime i
  | 0 => by simp [nthPrime]
  | i + 1 => by
      have ih := add_two_le_nthPrime i
      have hlt : nthPrime i < nthPrime (i + 1) := nthPrime_strictMono (Nat.lt_succ_self i)
      omega

/-- Product of the first `m` primes: `M = ∏_{i = 0}^{m - 1} p_i`. -/
noncomputable def primorial (m : ℕ) : ℕ :=
  ∏ i ∈ Finset.range m, nthPrime i

/-- Sum of the first `m` primes: `∑_{i = 0}^{m - 1} p_i`. -/
noncomputable def primeSum (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, nthPrime i

/-- `primorial 0 = 1`. -/
@[simp] theorem primorial_zero : primorial 0 = 1 := by
  simp [primorial]

/-- Recurrence `primorial (m + 1) = primorial m * nthPrime m`. -/
theorem primorial_succ (m : ℕ) : primorial (m + 1) = primorial m * nthPrime m := by
  simp [primorial, Finset.prod_range_succ]

/-- `primorial m > 0` for all `m`. -/
theorem primorial_pos (m : ℕ) : 0 < primorial m := by
  induction m with
  | zero => simp
  | succ m ih => rw [primorial_succ]; exact Nat.mul_pos ih (nthPrime_pos m)

/-- For `m ≥ 1`, `primorial m ≥ 2`. -/
theorem two_le_primorial {m : ℕ} (hm : 1 ≤ m) : 2 ≤ primorial m := by
  cases m with
  | zero => omega
  | succ k =>
      rw [primorial_succ]
      have h1 : 1 ≤ primorial k := primorial_pos k
      have h2 : 2 ≤ nthPrime k := two_le_nthPrime k
      nlinarith

/-- Lower bound `primorial m ≥ (m + 1)!`. -/
theorem factorial_succ_le_primorial : ∀ m : ℕ, (m + 1).factorial ≤ primorial m
  | 0 => by simp
  | m + 1 => by
      rw [primorial_succ, Nat.factorial_succ]
      have ih := factorial_succ_le_primorial m
      have hp := add_two_le_nthPrime m
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul ih hp

/-- Lower bound `primorial m - 1 ≥ m!` for every `m ≥ 1`. -/
theorem factorial_le_primorial_sub_one {m : ℕ} (hm : 1 ≤ m) :
    m.factorial ≤ primorial m - 1 := by
  have h1 : (m + 1).factorial ≤ primorial m := factorial_succ_le_primorial m
  rw [Nat.factorial_succ] at h1
  have hf : 1 ≤ m.factorial := Nat.factorial_pos m
  have h2 : 2 * m.factorial ≤ (m + 1) * m.factorial := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Factorial as a `Finset.range` product. -/
theorem factorial_eq_prod_range : ∀ m : ℕ, m.factorial = ∏ i ∈ Finset.range m, (i + 1)
  | 0 => by simp
  | r + 1 => by rw [Nat.factorial_succ, Finset.prod_range_succ, ← factorial_eq_prod_range r, Nat.mul_comm]

/-- Elementary Stirling-free lower bound `(m / 2) ^ (m / 2) ≤ m!`. -/
theorem half_pow_half_le_factorial (m : ℕ) : (m / 2) ^ (m / 2) ≤ m.factorial := by
  set k := m / 2
  have hk : k ≤ m := Nat.div_le_self m 2
  rw [factorial_eq_prod_range m]
  have hsub : Finset.Ico (m - k) m ⊆ Finset.range m := by
    intro x hx
    simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
    exact hx.2
  have h1 : ∏ i ∈ Finset.Ico (m - k) m, (i + 1) ≤ ∏ i ∈ Finset.range m, (i + 1) := by
    refine Finset.prod_le_prod_of_subset_of_one_le hsub ?_
    intro i _ _
    omega
  have h2 : ∏ _i ∈ Finset.Ico (m - k) m, k ≤ ∏ i ∈ Finset.Ico (m - k) m, (i + 1) := by
    refine Finset.prod_le_prod ?_
    intro i hi
    simp only [Finset.mem_Ico] at hi
    omega
  have hcard : (Finset.Ico (m - k) m).card = k := by
    rw [Nat.card_Ico]; omega
  rw [Finset.prod_const, hcard] at h2
  exact h2.trans h1

/-- Pure `ℕ` superexponential lower bound `2 ^ ((m / 2) * Nat.log 2 (m / 2)) ≤ primorial m - 1`
for every `m ≥ 2`. -/
theorem two_pow_log_le_primorial_sub_one {m : ℕ} (hm : 2 ≤ m) :
    2 ^ ((m / 2) * Nat.log 2 (m / 2)) ≤ primorial m - 1 := by
  have hpos : m / 2 ≠ 0 := by omega
  have hlog : 2 ^ Nat.log 2 (m / 2) ≤ m / 2 := Nat.pow_log_le_self 2 hpos
  calc
    2 ^ ((m / 2) * Nat.log 2 (m / 2)) = (2 ^ Nat.log 2 (m / 2)) ^ (m / 2) := by
      rw [← pow_mul, Nat.mul_comm]
    _ ≤ (m / 2) ^ (m / 2) := Nat.pow_le_pow_left hlog (m / 2)
    _ ≤ m.factorial := half_pow_half_le_factorial m
    _ ≤ primorial m - 1 := factorial_le_primorial_sub_one (by omega)

/-- `primorial k` is coprime to `nthPrime m` whenever `k ≤ m`. -/
theorem primorial_coprime_nthPrime : ∀ k m : ℕ, k ≤ m → Nat.Coprime (primorial k) (nthPrime m)
  | 0, _, _ => by simp
  | k + 1, m, hkm => by
      rw [primorial_succ]
      have h1 := primorial_coprime_nthPrime k m (by omega)
      have hne : nthPrime k ≠ nthPrime m := ne_of_lt (nthPrime_strictMono (by omega))
      have h2 : Nat.Coprime (nthPrime k) (nthPrime m) :=
        (Nat.coprime_primes (nthPrime_prime k) (nthPrime_prime m)).mpr hne
      exact h1.mul_left h2

/-- Divisibility by `primorial m` is equivalent to divisibility by each of the first `m` primes. -/
theorem primorial_dvd_iff_forall_prime_dvd (m x : ℕ) :
    primorial m ∣ x ↔ ∀ i < m, nthPrime i ∣ x := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [primorial_succ]
      have hcop : Nat.Coprime (primorial m) (nthPrime m) :=
        primorial_coprime_nthPrime m m le_rfl
      constructor
      · intro hdvd i hi
        by_cases him : i < m
        · exact (ih.mp (dvd_of_mul_right_dvd hdvd)) i him
        · have heq : i = m := by omega
          subst heq
          exact dvd_of_mul_left_dvd hdvd
      · intro hall
        exact hcop.mul_dvd_of_dvd_of_dvd
          (ih.mpr (fun i hi => hall i (by omega)))
          (hall m (Nat.lt_succ_self m))

/-- Concrete witness refuting the paper's typographical subscript `p_{1·2·3} = p_6` vs
`p_1 · p_2 · p_3 = 30`. -/
theorem gi09_e1_subscript_erratum_witness :
    nthPrime 0 * nthPrime 1 * nthPrime 2 = 30 ∧ nthPrime 5 = 13 := by
  have h0 : nthPrime 0 = 2 := by simp [nthPrime]
  have h1 : nthPrime 1 = 3 := by simp [nthPrime]
  have h2 : nthPrime 2 = 5 := by simp [nthPrime]
  have h5 : nthPrime 5 = 13 := by
    have hc : Nat.count Nat.Prime 13 = 5 := by decide
    have h := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 13)
    rw [hc] at h
    exact h
  exact ⟨by rw [h0, h1, h2], h5⟩

/-- Prime counting function `π(N) = #{p ≤ N : p prime}`. -/
def primeCount (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter Nat.Prime).card

/-- `primeCount N` equals `Nat.count Nat.Prime (N + 1)`. -/
theorem primeCount_eq_count (N : ℕ) : primeCount N = Nat.count Nat.Prime (N + 1) := by
  rw [primeCount, Nat.count_eq_card_filter_range]

/-- Elementary `ℕ`-only upper bound on the central binomial coefficient via Legendre/Kummer
factorization: `C(2n, n) ≤ (2n)^{π(2n)}`. -/
theorem centralBinom_le_pow_primeCount {n : ℕ} (hn : 1 ≤ n) :
    Nat.centralBinom n ≤ (2 * n) ^ primeCount (2 * n) := by
  have hne : Nat.centralBinom n ≠ 0 := Nat.centralBinom_ne_zero n
  have hprod : ∏ p ∈ (Nat.centralBinom n).factorization.support,
      p ^ (Nat.centralBinom n).factorization p = Nat.centralBinom n :=
    Nat.prod_factorization_pow_eq_self hne
  have hsub : (Nat.centralBinom n).factorization.support ⊆
      (Finset.range (2 * n + 1)).filter Nat.Prime := by
    intro p hp
    have hmemPF : p ∈ (Nat.centralBinom n).primeFactors := by
      rwa [← Nat.support_factorization]
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hmemPF
    have hpow : p ^ (Nat.centralBinom n).factorization p ≤ 2 * n :=
      Nat.pow_factorization_choose_le (by omega)
    have hne0 : (Nat.centralBinom n).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hge1 : 1 ≤ (Nat.centralBinom n).factorization p := Nat.pos_of_ne_zero hne0
    have hple : p ≤ p ^ (Nat.centralBinom n).factorization p := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (Nat.centralBinom n).factorization p := Nat.pow_le_pow_right hprime.pos hge1
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hprime⟩
  calc
    Nat.centralBinom n =
        ∏ p ∈ (Nat.centralBinom n).factorization.support,
          p ^ (Nat.centralBinom n).factorization p := hprod.symm
    _ ≤ ∏ _p ∈ (Nat.centralBinom n).factorization.support, (2 * n) := by
      refine Finset.prod_le_prod ?_
      intro p _
      exact Nat.pow_factorization_choose_le (by omega)
    _ = (2 * n) ^ (Nat.centralBinom n).factorization.support.card := by
      rw [Finset.prod_const]
    _ ≤ (2 * n) ^ primeCount (2 * n) := by
      exact Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)

/-- Combined elementary Chebyshev inequality `4 ^ n ≤ (2 * n) ^ (π(2n) + 1)` for `n ≥ 1`. -/
theorem four_pow_le_two_mul_pow_primeCount_succ {n : ℕ} (hn : 1 ≤ n) :
    4 ^ n ≤ (2 * n) ^ (primeCount (2 * n) + 1) := by
  calc
    4 ^ n ≤ 2 * n * Nat.centralBinom n :=
      Nat.four_pow_le_two_mul_self_mul_centralBinom n (by omega)
    _ ≤ 2 * n * (2 * n) ^ primeCount (2 * n) :=
      Nat.mul_le_mul_left (2 * n) (centralBinom_le_pow_primeCount hn)
    _ = (2 * n) ^ (primeCount (2 * n) + 1) := by
      rw [pow_succ, Nat.mul_comm]

/-- Elementary exponential bound `L + 4 ≤ 2 ^ (L + 2)` for every `L : ℕ`. -/
theorem add_four_le_two_pow_add_two : ∀ L : ℕ, L + 4 ≤ 2 ^ (L + 2)
  | 0 => by decide
  | L + 1 => by
      have ih := add_four_le_two_pow_add_two L
      have hpos : 1 ≤ 2 ^ (L + 2) := Nat.one_le_two_pow
      rw [show L + 1 + 2 = (L + 2) + 1 by omega, pow_succ]
      omega

/-- Elementary `0`-MT `ℕ`-only upper bound on the `i`-th prime:
`nthPrime i ≤ 2 * (i + 1) * (Nat.log 2 (i + 3) + 4)`. -/
theorem nthPrime_le_chebyshev (i : ℕ) :
    nthPrime i ≤ 2 * (i + 1) * (Nat.log 2 (i + 3) + 4) := by
  set m := i + 1
  set L := Nat.log 2 (m + 2)
  set n := m * (L + 4)
  have hm : 1 ≤ m := by omega
  have hn : 1 ≤ n := Nat.mul_pos (by omega) (by omega)
  have hcount : m ≤ primeCount (2 * n) := by
    by_contra hlt
    push Not at hlt
    have hle : primeCount (2 * n) + 1 ≤ m := hlt
    have h4 : 4 ^ n ≤ (2 * n) ^ m := by
      calc
        4 ^ n ≤ (2 * n) ^ (primeCount (2 * n) + 1) :=
          four_pow_le_two_mul_pow_primeCount_succ hn
        _ ≤ (2 * n) ^ m := Nat.pow_le_pow_right (by omega) hle
    have hm_lt : m < 2 ^ (L + 1) := by
      have hlog : m + 2 < 2 ^ (L + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2)
      omega
    have hL_le : L + 4 ≤ 2 ^ (L + 2) := add_four_le_two_pow_add_two L
    have h2n_lt : 2 * n < 2 ^ (2 * L + 8) := by
      have hmul : m * (L + 4) < 2 ^ (L + 1) * 2 ^ (L + 2) :=
        Nat.mul_lt_mul_of_lt_of_le hm_lt hL_le (by omega)
      have hpow1 : 2 ^ (L + 1) * 2 ^ (L + 2) = 2 ^ (2 * L + 3) := by
        rw [← pow_add]; congr 1; omega
      have hpow2 : 2 * 2 ^ (2 * L + 3) = 2 ^ (2 * L + 4) := by
        exact (pow_succ' 2 (2 * L + 3)).symm
      have hpow3 : 2 ^ (2 * L + 4) ≤ 2 ^ (2 * L + 8) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h2m : 2 * n < 2 * 2 ^ (2 * L + 3) := by
        rw [← hpow1]; dsimp [n]; omega
      omega
    have hpow_lt : (2 * n) ^ m < 4 ^ n := by
      have h4eq : 4 ^ n = (2 ^ (2 * L + 8)) ^ m := by
        have h42 : (4 : ℕ) = 2 ^ 2 := by decide
        rw [h42, ← pow_mul, ← pow_mul]
        congr 1
        dsimp [n]
        ring
      rw [h4eq]
      exact Nat.pow_lt_pow_left h2n_lt (by omega)
    omega
  have hi_lt : i < Nat.count Nat.Prime (2 * n + 1) := by
    rw [← primeCount_eq_count]; omega
  have hnth_lt : nthPrime i < 2 * n + 1 := Nat.nth_lt_of_lt_count hi_lt
  have h2n_eq : 2 * n = 2 * (i + 1) * (Nat.log 2 (i + 3) + 4) := by
    dsimp [n, L, m]
    have h3 : i + 1 + 2 = i + 3 := by omega
    rw [h3, Nat.mul_assoc]
  rw [← h2n_eq]
  omega

/-- Elementary `O(m^2 log m)` upper bound on `2 + ∑_{i < m} p_i`. -/
theorem two_add_primeSum_le (m : ℕ) :
    2 + primeSum m ≤ 2 + 2 * m * m * (Nat.log 2 (m + 2) + 4) := by
  have hsum : primeSum m ≤ ∑ _i ∈ Finset.range m, (2 * m * (Nat.log 2 (m + 2) + 4)) := by
    unfold primeSum
    refine Finset.sum_le_sum ?_
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 := nthPrime_le_chebyshev i
    have h2 : i + 1 ≤ m := by omega
    have h3 : Nat.log 2 (i + 3) ≤ Nat.log 2 (m + 2) := Nat.log_mono_right (by omega)
    calc
      nthPrime i ≤ 2 * (i + 1) * (Nat.log 2 (i + 3) + 4) := h1
      _ ≤ 2 * m * (Nat.log 2 (m + 2) + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) (by omega)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have hmul : m * (2 * m * (Nat.log 2 (m + 2) + 4)) =
      2 * m * m * (Nat.log 2 (m + 2) + 4) := by ring
  omega

/-! ## Section 2: Exact `(2 + ∑ p_i)`-State `pebble-2DFA` for `L_m = {1^ℓ : ℓ < M}` -/

/-- Witness unary language `L_m = {1^ℓ : ℓ < M}` over alphabet `Unit`. -/
def unaryLang (m : ℕ) (w : List Unit) : Prop :=
  w.length < primorial m

/-- State space of size `2 + ∑_{i < m} p_i` for the Theorem 1 `pebble-2DFA`. -/
inductive UnaryState (m : ℕ) where
  -- Initial / pebble-search state `q_I`.
  | init
  -- Accepting sink state `q_F`.
  | acc
  -- Modulo-`p_i` remainder state `r_{i, r}` for `i < m` and `r < p_i`.
  | count (i : Fin m) (r : Fin (nthPrime i.val))

/-- `DecidableEq` instance for `UnaryState m`. -/
noncomputable
instance instDecidableEqUnaryState (m : ℕ) : DecidableEq (UnaryState m) :=
  Classical.decEq _

/-- `Fintype` instance for `UnaryState m`. -/
noncomputable
instance instFintypeUnaryState (m : ℕ) : Fintype (UnaryState m) :=
  Fintype.ofEquiv (Bool ⊕ (i : Fin m) × Fin (nthPrime i.val))
    ⟨fun x => match x with
      | .inl false => .init
      | .inl true => .acc
      | .inr ⟨i, r⟩ => .count i r,
     fun s => match s with
      | .init => .inl false
      | .acc => .inl true
      | .count i r => .inr ⟨i, r⟩,
     fun x => by rcases x with (_ | _) | ⟨i, r⟩ <;> rfl,
     fun s => by cases s <;> rfl⟩

/-- Exact state count `Fintype.card (UnaryState m) = 2 + ∑_{i < m} p_i`. -/
theorem card_unaryState (m : ℕ) :
    Fintype.card (UnaryState m) = 2 + primeSum m := by
  let e : UnaryState m ≃ Bool ⊕ (i : Fin m) × Fin (nthPrime i.val) :=
    ⟨fun s => match s with
      | .init => .inl false | .acc => .inl true | .count i r => .inr ⟨i, r⟩,
     fun x => match x with
      | .inl false => .init | .inl true => .acc | .inr ⟨i, r⟩ => .count i r,
     fun s => by cases s <;> rfl,
     fun x => by rcases x with (_ | _) | ⟨i, r⟩ <;> rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_bool, Fintype.card_sigma]
  simp only [Fintype.card_fin, primeSum]
  rw [Fin.sum_univ_eq_sum_range (fun i => nthPrime i) m]

/-- Helper starting remainder state `(0, 0)` for prime `p_0 = 2`. -/
noncomputable def startCount (m : ℕ) (hm : 1 ≤ m) : UnaryState m :=
  .count ⟨0, hm⟩ ⟨0, nthPrime_pos 0⟩

/-- Deterministic partial transition table for `unaryPebbleAut m` (`m ≥ 1`).
Even `i.val` sweeps right-to-left (`pebble → ⊢`); odd `i.val` sweeps left-to-right (`⊢ → pebble`)
and directly executes `+1•` upon mismatch at the pebble (preventing pebble loss on even-indexed
mismatches). On `w = ε`, `init` moves `⊢• → ⊣•` into `startCount`, which immediately accepts. -/
noncomputable def unaryPebbleStep (m : ℕ) (hm : 1 ≤ m)
    (q : UnaryState m) (s : TapeSym Unit) (b : Bool) :
    Option (UnaryState m × PebbleMove) :=
  match q with
  | .init =>
      match s, b with
      | .leftEnd, true => some (startCount m hm, .rightPeb)
      | .leftEnd, false => none
      | .sym _, false => some (.init, .right)
      | .sym _, true => some (startCount m hm, .rightPeb)
      | .rightEnd, _ => none
  | .acc => none
  | .count i r =>
      if i.val % 2 = 0 then
        match s, b with
        | .rightEnd, true =>
            if i.val = 0 ∧ r.val = 0 then some (.acc, .stay) else none
        | .rightEnd, false => none
        | .sym _, _ =>
            some (.count i ⟨(r.val + 1) % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩, .left)
        | .leftEnd, false =>
            if r.val ≠ 0 then some (.init, .right)
            else if hi : i.val + 1 < m then
              some (.count ⟨i.val + 1, hi⟩
                ⟨1 % nthPrime (i.val + 1), Nat.mod_lt _ (nthPrime_pos (i.val + 1))⟩, .right)
            else none
        | .leftEnd, true => none
      else
        match s, b with
        | .sym _, false =>
            some (.count i ⟨(r.val + 1) % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩,
              .right)
        | .sym _, true =>
            if r.val ≠ 0 then some (startCount m hm, .rightPeb)
            else if hi : i.val + 1 < m then
              some (.count ⟨i.val + 1, hi⟩ ⟨0, nthPrime_pos (i.val + 1)⟩, .stay)
            else none
        | .leftEnd, _ => none
        | .rightEnd, _ => none

/-- `unaryPebbleStep` never executes pebble moves when `hasPeb = false`. -/
theorem unaryPebbleStep_validNoPeb (m : ℕ) (hm : 1 ≤ m) (q : UnaryState m)
    (a : TapeSym Unit) (q' : UnaryState m) :
    unaryPebbleStep m hm q a false ≠ some (q', .leftPeb) ∧
    unaryPebbleStep m hm q a false ≠ some (q', .rightPeb) := by
  cases q with
  | init => cases a <;> simp [unaryPebbleStep]
  | acc => simp [unaryPebbleStep]
  | count i r =>
      dsimp only [unaryPebbleStep]
      by_cases hev : i.val % 2 = 0
      · simp only [hev, ↓reduceIte]
        cases a with
        | leftEnd =>
            by_cases hr : r.val ≠ 0
            · simp [hr]
            · by_cases hi : i.val + 1 < m <;> simp [hr, hi]
        | sym u => simp
        | rightEnd => simp
      · simp only [hev, ↓reduceIte]
        cases a <;> simp

/-- `unaryPebbleStep` never moves left off `.leftEnd`. -/
theorem unaryPebbleStep_validLeft (m : ℕ) (hm : 1 ≤ m) (q : UnaryState m) (b : Bool)
    (q' : UnaryState m) :
    unaryPebbleStep m hm q .leftEnd b ≠ some (q', .left) ∧
    unaryPebbleStep m hm q .leftEnd b ≠ some (q', .leftPeb) := by
  cases q with
  | init => cases b <;> simp [unaryPebbleStep]
  | acc => simp [unaryPebbleStep]
  | count i r =>
      dsimp only [unaryPebbleStep]
      by_cases hev : i.val % 2 = 0
      · simp only [hev, ↓reduceIte]
        cases b with
        | false =>
            by_cases hr : r.val ≠ 0
            · simp [hr]
            · by_cases hi : i.val + 1 < m <;> simp [hr, hi]
        | true => simp
      · simp only [hev, ↓reduceIte]
        cases b <;> simp

/-- `unaryPebbleStep` never moves right off `.rightEnd`. -/
theorem unaryPebbleStep_validRight (m : ℕ) (hm : 1 ≤ m) (q : UnaryState m) (b : Bool)
    (q' : UnaryState m) :
    unaryPebbleStep m hm q .rightEnd b ≠ some (q', .right) ∧
    unaryPebbleStep m hm q .rightEnd b ≠ some (q', .rightPeb) := by
  cases q with
  | init => cases b <;> simp [unaryPebbleStep]
  | acc => simp [unaryPebbleStep]
  | count i r =>
      dsimp only [unaryPebbleStep]
      by_cases hev : i.val % 2 = 0
      · simp only [hev, ↓reduceIte]
        cases b with
        | false => simp
        | true =>
            by_cases h0 : i.val = 0 ∧ r.val = 0 <;> simp [h0]
      · simp only [hev, ↓reduceIte]
        cases b <;> simp

/-- The explicit `(2 + ∑_{i < m} p_i)`-state deterministic `pebble-2DFA` recognizing `L_m`. -/
noncomputable def unaryPebbleAut (m : ℕ) (hm : 1 ≤ m) : Pebble2FA (UnaryState m) Unit :=
  Pebble2FA.ofDet .init (fun q => match q with | .acc => true | _ => false)
    (unaryPebbleStep m hm)
    (unaryPebbleStep_validNoPeb m hm)
    (unaryPebbleStep_validLeft m hm)
    (unaryPebbleStep_validRight m hm)

/-- `unaryPebbleAut m hm` is deterministic. -/
theorem unaryPebbleAut_isDet (m : ℕ) (hm : 1 ≤ m) : (unaryPebbleAut m hm).IsDet :=
  Pebble2FA.ofDet_isDet _ _ _ _ _ _

/-- Auxiliary reachability without visiting `.acc`: every intermediate configuration on the path
has `accept = false`. -/
def ReachNoAcc {Q α : Type} (M : Pebble2FA Q α) (w : List α) :
    ℕ → Pebble2FA.Cfg Q (w.length + 2) → Pebble2FA.Cfg Q (w.length + 2) → Prop
  | 0, c₁, c₂ => c₁ = c₂ ∧ M.accept c₁.1 = false
  | t + 1, c₁, c₃ =>
      M.accept c₁.1 = false ∧ ∃ c₂, M.Step w c₁ c₂ ∧ ReachNoAcc M w t c₂ c₃

/-- `ReachNoAcc` implies `ReachIn` and `accept = false` at every prefix step `s ≤ t`. -/
theorem reachNoAcc_spec {Q α : Type} {M : Pebble2FA Q α} (hDet : M.IsDet) (w : List α) :
    ∀ {t c₁ c₂}, ReachNoAcc M w t c₁ c₂ →
      M.ReachIn w t c₁ c₂ ∧
        ∀ s ≤ t, ∀ mid, M.ReachIn w s c₁ mid → M.accept mid.1 = false
  | 0, c₁, c₂, ⟨heq, hacc⟩ => by
      subst heq
      refine ⟨.zero c₁, ?_⟩
      intro s hs mid hmid
      have hs0 : s = 0 := by omega
      subst hs0
      cases hmid
      exact hacc
  | t + 1, c₁, c₃, ⟨hacc, c₂, hst, hrest⟩ => by
      obtain ⟨hR, hNo⟩ := reachNoAcc_spec hDet w hrest
      refine ⟨.step hst hR, ?_⟩
      intro s hs mid hmid
      cases hmid with
      | zero _ => exact hacc
      | step h1 h2 =>
          have heq := Pebble2FA.step_unique_of_isDet hDet h1 hst
          subst heq
          exact hNo _ (Nat.le_of_succ_le_succ hs) mid h2

/-- Transitivity of `ReachNoAcc`. -/
theorem reachNoAcc_trans {Q α : Type} {M : Pebble2FA Q α} {w : List α} :
    ∀ {t₁ t₂ c₁ c₂ c₃}, ReachNoAcc M w t₁ c₁ c₂ → ReachNoAcc M w t₂ c₂ c₃ →
      ReachNoAcc M w (t₁ + t₂) c₁ c₃
  | 0, t₂, c₁, c₂, c₃, ⟨heq, _⟩, h2 => by subst heq; simpa using h2
  | t₁ + 1, t₂, c₁, c₂, c₃, ⟨hacc, cm, hst, h1⟩, h2 => by
      rw [Nat.succ_add]
      exact ⟨hacc, cm, hst, reachNoAcc_trans h1 h2⟩

/-- Single non-accepting step lifts into `ReachNoAcc`. -/
theorem reachNoAcc_single {Q α : Type} {M : Pebble2FA Q α} {w : List α}
    {c₁ c₂ : Pebble2FA.Cfg Q (w.length + 2)}
    (h1 : M.accept c₁.1 = false) (h2 : M.accept c₂.1 = false) (hst : M.Step w c₁ c₂) :
    ReachNoAcc M w 1 c₁ c₂ :=
  ⟨h1, c₂, hst, rfl, h2⟩

/-- Right-to-left sweep for even `i.val`: from `(count i r, h, x)` down to
`(count i ((r + h) % p_i), 0, x)` without visiting `.acc`. -/
theorem unary_sweep_even (m : ℕ) (hm : 1 ≤ m) (w : List Unit) (x : Fin (w.length + 2))
    (hx : x.val ≤ w.length) (i : Fin m) (hev : i.val % 2 = 0) :
    ∀ (h : ℕ) (hh : h ≤ x.val) (r : Fin (nthPrime i.val)),
      ReachNoAcc (unaryPebbleAut m hm) w h
        (.count i r, ⟨h, by omega⟩, x)
        (.count i ⟨(r.val + h) % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩,
          ⟨0, by omega⟩, x)
  | 0, _, r => by
      refine ⟨?_, rfl⟩
      simp only [Nat.add_zero, Nat.mod_eq_of_lt r.isLt, Fin.eta]
  | h + 1, hh, r => by
      have hsym : tapeSymAt w ⟨h + 1, by omega⟩ = .sym () :=
        tapeSymAt_interior w ⟨h + 1, by omega⟩ (by simp) (by dsimp; omega)
      have hstep : (unaryPebbleAut m hm).Step w
          (.count i r, ⟨h + 1, by omega⟩, x)
          (.count i ⟨(r.val + 1) % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩,
            ⟨h, by omega⟩, x) := by
        rw [unaryPebbleAut, Pebble2FA.ofDet_step_iff]
        refine ⟨.left, ?_, by simp [applyPebbleMove]⟩
        dsimp only
        rw [hsym]
        simp [unaryPebbleStep, hev]
      have h1 := reachNoAcc_single (M := unaryPebbleAut m hm) (w := w) rfl rfl hstep
      have h2 := unary_sweep_even m hm w x hx i hev h (by omega)
        ⟨(r.val + 1) % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩
      have hmod : ((r.val + 1) % nthPrime i.val + h) % nthPrime i.val =
          (r.val + (h + 1)) % nthPrime i.val := by
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 h]
      have h2' : ReachNoAcc (unaryPebbleAut m hm) w h
          (.count i ⟨(r.val + 1) % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩,
            ⟨h, by omega⟩, x)
          (.count i ⟨(r.val + (h + 1)) % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩,
            ⟨0, by omega⟩, x) := by
        simpa [hmod] using h2
      simpa [Nat.add_comm] using reachNoAcc_trans h1 h2'

/-- Left-to-right sweep for odd `i.val`: from `(count i (h % p_i), h, x)` to
`(count i (x % p_i), x, x)` for `1 ≤ h ≤ x ≤ w.length`. -/
theorem unary_sweep_odd (m : ℕ) (hm : 1 ≤ m) (w : List Unit) (x : Fin (w.length + 2))
    (hx : x.val ≤ w.length) (i : Fin m) (hodd : i.val % 2 ≠ 0) :
    ∀ (d : ℕ) (hd : d < x.val),
      ReachNoAcc (unaryPebbleAut m hm) w d
        (.count i ⟨(x.val - d) % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩,
          ⟨x.val - d, by omega⟩, x)
        (.count i ⟨x.val % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩, x, x)
  | 0, _ => by
      refine ⟨?_, rfl⟩
      simp
  | d + 1, hd => by
      have hsym : tapeSymAt w ⟨x.val - (d + 1), by omega⟩ = .sym () :=
        tapeSymAt_interior w ⟨x.val - (d + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hne : (⟨x.val - (d + 1), by omega⟩ : Fin (w.length + 2)) ≠ x := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      have hnext_val : x.val - (d + 1) + 1 = x.val - d := by omega
      have hstep : (unaryPebbleAut m hm).Step w
          (.count i ⟨(x.val - (d + 1)) % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩,
            ⟨x.val - (d + 1), by omega⟩, x)
          (.count i ⟨(x.val - d) % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩,
            ⟨x.val - d, by omega⟩, x) := by
        rw [unaryPebbleAut, Pebble2FA.ofDet_step_iff]
        refine ⟨.right, ?_, ?_⟩
        · dsimp only
          rw [hsym, decide_eq_false hne]
          have hmod : ((x.val - (d + 1)) % nthPrime i.val + 1) % nthPrime i.val =
              (x.val - d) % nthPrime i.val := by
            rw [Nat.mod_add_mod, hnext_val]
          simp [unaryPebbleStep, hodd, hmod]
        · simp only [applyPebbleMove, show x.val - (d + 1) + 1 < w.length + 2 by omega,
            ↓reduceDIte, Option.some.injEq]
          exact Prod.ext (Fin.ext hnext_val) rfl
      have h1 := reachNoAcc_single (M := unaryPebbleAut m hm) (w := w) rfl rfl hstep
      have h2 := unary_sweep_odd m hm w x hx i hodd d (by omega)
      simpa [Nat.add_comm] using reachNoAcc_trans h1 h2

/-- Pebble-search scan in state `init`: from `(.init, h, x)` (`1 ≤ h ≤ x ≤ w.length`) to
`(startCount m hm, x + 1, x + 1)` without visiting `.acc`. -/
theorem unary_init_scan (m : ℕ) (hm : 1 ≤ m) (w : List Unit) (x : Fin (w.length + 2))
    (hx : x.val ≤ w.length) :
    ∀ (d : ℕ) (hd : d < x.val),
      ReachNoAcc (unaryPebbleAut m hm) w (d + 1)
        (.init, ⟨x.val - d, by omega⟩, x)
        (startCount m hm, ⟨x.val + 1, by omega⟩, ⟨x.val + 1, by omega⟩)
  | 0, hd => by
      have hsym : tapeSymAt w x = .sym () :=
        tapeSymAt_interior w x (by omega) hx
      have hstep : (unaryPebbleAut m hm).Step w
          (.init, x, x)
          (startCount m hm, ⟨x.val + 1, by omega⟩, ⟨x.val + 1, by omega⟩) := by
        rw [unaryPebbleAut, Pebble2FA.ofDet_step_iff]
        refine ⟨.rightPeb, ?_, ?_⟩
        · dsimp only; rw [hsym, decide_eq_true rfl]; rfl
        · simp [applyPebbleMove, show x.val + 1 < w.length + 2 by omega]
      simpa using reachNoAcc_single (M := unaryPebbleAut m hm) (w := w) rfl rfl hstep
  | d + 1, hd => by
      have hsym : tapeSymAt w ⟨x.val - (d + 1), by omega⟩ = .sym () :=
        tapeSymAt_interior w ⟨x.val - (d + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hne : (⟨x.val - (d + 1), by omega⟩ : Fin (w.length + 2)) ≠ x := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      have hnext_val : x.val - (d + 1) + 1 = x.val - d := by omega
      have hstep : (unaryPebbleAut m hm).Step w
          (.init, ⟨x.val - (d + 1), by omega⟩, x)
          (.init, ⟨x.val - d, by omega⟩, x) := by
        rw [unaryPebbleAut, Pebble2FA.ofDet_step_iff]
        refine ⟨.right, ?_, ?_⟩
        · dsimp only; rw [hsym, decide_eq_false hne]; rfl
        · simp only [applyPebbleMove, show x.val - (d + 1) + 1 < w.length + 2 by omega,
            ↓reduceDIte, Option.some.injEq]
          exact Prod.ext (Fin.ext hnext_val) rfl
      have h1 := reachNoAcc_single (M := unaryPebbleAut m hm) (w := w) rfl rfl hstep
      have h2 := unary_init_scan m hm w x hx d (by omega)
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using reachNoAcc_trans h1 h2

/-- Starting at prime index `i < m` on position `x` (`1 ≤ x ≤ w.length`), checking primes
`i, i + 1, ..., m - 1` either advances the pebble to `(startCount m hm, x + 1, x + 1)` if some
`j ∈ [i, m)` fails to divide `x`, or halts in a non-accepting state if every `j ∈ [i, m)` divides
`x`. -/
theorem unary_check_from (m : ℕ) (hm : 1 ≤ m) (w : List Unit) (x : Fin (w.length + 2))
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ w.length) :
    ∀ (rem : ℕ) (i : Fin m) (hrem : i.val + rem = m),
      let entryCfg : Pebble2FA.Cfg (UnaryState m) (w.length + 2) :=
        if i.val % 2 = 0 then (.count i ⟨0, nthPrime_pos i.val⟩, x, x)
        else (.count i ⟨1 % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩,
          ⟨1, by omega⟩, x)
      ((∃ j : Fin m, i.val ≤ j.val ∧ ¬ (nthPrime j.val ∣ x.val)) →
        ∃ t, ReachNoAcc (unaryPebbleAut m hm) w t entryCfg
          (startCount m hm, ⟨x.val + 1, by omega⟩, ⟨x.val + 1, by omega⟩)) ∧
      ((∀ j : Fin m, i.val ≤ j.val → nthPrime j.val ∣ x.val) →
        ∃ t hCfg, ReachNoAcc (unaryPebbleAut m hm) w t entryCfg hCfg ∧
          ∀ c', ¬ (unaryPebbleAut m hm).Step w hCfg c')
  | 0, i, hrem => by omega
  | rem + 1, i, hrem => by
      dsimp only
      by_cases hev : i.val % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hsweep := unary_sweep_even m hm w x hx2 i hev x.val le_rfl ⟨0, nthPrime_pos i.val⟩
        simp only [Nat.zero_add] at hsweep
        have hne0x : (⟨0, by omega⟩ : Fin (w.length + 2)) ≠ x := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        by_cases hdvd : nthPrime i.val ∣ x.val
        · have hmod0 : x.val % nthPrime i.val = 0 := Nat.mod_eq_zero_of_dvd hdvd
          by_cases hnext : i.val + 1 < m
          · have hodd_next : (i.val + 1) % 2 ≠ 0 := by omega
            have hstep : (unaryPebbleAut m hm).Step w
                (.count i ⟨x.val % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩,
                  ⟨0, by omega⟩, x)
                (.count ⟨i.val + 1, hnext⟩
                  ⟨1 % nthPrime (i.val + 1), Nat.mod_lt _ (nthPrime_pos (i.val + 1))⟩,
                  ⟨1, by omega⟩, x) := by
              rw [unaryPebbleAut, Pebble2FA.ofDet_step_iff]
              refine ⟨.right, ?_, by simp [applyPebbleMove, show (1 : ℕ) < w.length + 2 by omega]⟩
              dsimp only
              rw [tapeSymAt_zero, decide_eq_false hne0x]
              simp [unaryPebbleStep, hev, hmod0, hnext]
            have hpre := reachNoAcc_trans hsweep
              (reachNoAcc_single (M := unaryPebbleAut m hm) (w := w) rfl rfl hstep)
            have ih := unary_check_from m hm w x hx1 hx2 rem ⟨i.val + 1, hnext⟩ (by dsimp; omega)
            simp only [hodd_next, ↓reduceIte] at ih
            constructor
            · rintro ⟨j, hle, hnd⟩
              have hjgt : i.val + 1 ≤ j.val := by
                by_contra hlt
                have heq : j.val = i.val := by omega
                rw [heq] at hnd; exact hnd hdvd
              obtain ⟨t, ht⟩ := ih.1 ⟨j, hjgt, hnd⟩
              exact ⟨_, reachNoAcc_trans hpre ht⟩
            · intro hall
              obtain ⟨t, hCfg, ht, hhalt⟩ := ih.2 (fun j hj => hall j (by omega))
              exact ⟨_, hCfg, reachNoAcc_trans hpre ht, hhalt⟩
          · constructor
            · rintro ⟨j, hle, hnd⟩
              have heq : j.val = i.val := by have := j.isLt; omega
              rw [heq] at hnd; exact (hnd hdvd).elim
            · intro _
              refine ⟨x.val, _, hsweep, ?_⟩
              intro c' hc'
              rw [unaryPebbleAut, Pebble2FA.ofDet_step_iff] at hc'
              rcases hc' with ⟨d, hd, _⟩
              dsimp only at hd
              rw [tapeSymAt_zero, decide_eq_false hne0x] at hd
              simp [unaryPebbleStep, hev, hmod0, hnext] at hd
        · have hmodne : x.val % nthPrime i.val ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
          have hstep : (unaryPebbleAut m hm).Step w
              (.count i ⟨x.val % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩,
                ⟨0, by omega⟩, x)
              (.init, ⟨1, by omega⟩, x) := by
            rw [unaryPebbleAut, Pebble2FA.ofDet_step_iff]
            refine ⟨.right, ?_, by simp [applyPebbleMove, show (1 : ℕ) < w.length + 2 by omega]⟩
            dsimp only
            rw [tapeSymAt_zero, decide_eq_false hne0x]
            simp [unaryPebbleStep, hev, hmodne]
          have hscan := unary_init_scan m hm w x hx2 (x.val - 1) (by omega)
          have hsub : x.val - (x.val - 1) = 1 := by omega
          have hscan' : ReachNoAcc (unaryPebbleAut m hm) w (x.val - 1 + 1)
              (.init, ⟨1, by omega⟩, x)
              (startCount m hm, ⟨x.val + 1, by omega⟩, ⟨x.val + 1, by omega⟩) := by
            simpa [hsub] using hscan
          constructor
          · intro _
            exact ⟨_, reachNoAcc_trans (reachNoAcc_trans hsweep
              (reachNoAcc_single (M := unaryPebbleAut m hm) (w := w) rfl rfl hstep)) hscan'⟩
          · intro hall
            exact (hdvd (hall i le_rfl)).elim
      · simp only [hev, ↓reduceIte]
        have hsweep := unary_sweep_odd m hm w x hx2 i hev (x.val - 1) (by omega)
        have hsub : x.val - (x.val - 1) = 1 := by omega
        have hsweep' : ReachNoAcc (unaryPebbleAut m hm) w (x.val - 1)
            (.count i ⟨1 % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩, ⟨1, by omega⟩, x)
            (.count i ⟨x.val % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩, x, x) := by
          simpa [hsub] using hsweep
        have hsymx : tapeSymAt w x = .sym () := tapeSymAt_interior w x (by omega) hx2
        by_cases hdvd : nthPrime i.val ∣ x.val
        · have hmod0 : x.val % nthPrime i.val = 0 := Nat.mod_eq_zero_of_dvd hdvd
          by_cases hnext : i.val + 1 < m
          · have hev_next : (i.val + 1) % 2 = 0 := by omega
            have hstep : (unaryPebbleAut m hm).Step w
                (.count i ⟨x.val % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩, x, x)
                (.count ⟨i.val + 1, hnext⟩ ⟨0, nthPrime_pos (i.val + 1)⟩, x, x) := by
              rw [unaryPebbleAut, Pebble2FA.ofDet_step_iff]
              refine ⟨.stay, ?_, rfl⟩
              dsimp only
              rw [hsymx, decide_eq_true rfl]
              simp [unaryPebbleStep, hev, hmod0, hnext]
            have hpre := reachNoAcc_trans hsweep'
              (reachNoAcc_single (M := unaryPebbleAut m hm) (w := w) rfl rfl hstep)
            have ih := unary_check_from m hm w x hx1 hx2 rem ⟨i.val + 1, hnext⟩ (by dsimp; omega)
            simp only [hev_next, ↓reduceIte] at ih
            constructor
            · rintro ⟨j, hle, hnd⟩
              have hjgt : i.val + 1 ≤ j.val := by
                by_contra hlt
                have heq : j.val = i.val := by omega
                rw [heq] at hnd; exact hnd hdvd
              obtain ⟨t, ht⟩ := ih.1 ⟨j, hjgt, hnd⟩
              exact ⟨_, reachNoAcc_trans hpre ht⟩
            · intro hall
              obtain ⟨t, hCfg, ht, hhalt⟩ := ih.2 (fun j hj => hall j (by omega))
              exact ⟨_, hCfg, reachNoAcc_trans hpre ht, hhalt⟩
          · constructor
            · rintro ⟨j, hle, hnd⟩
              have heq : j.val = i.val := by have := j.isLt; omega
              rw [heq] at hnd; exact (hnd hdvd).elim
            · intro _
              refine ⟨x.val - 1, _, hsweep', ?_⟩
              intro c' hc'
              rw [unaryPebbleAut, Pebble2FA.ofDet_step_iff] at hc'
              rcases hc' with ⟨d, hd, _⟩
              dsimp only at hd
              rw [hsymx, decide_eq_true rfl] at hd
              simp [unaryPebbleStep, hev, hmod0, hnext] at hd
        · have hmodne : x.val % nthPrime i.val ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
          have hstep : (unaryPebbleAut m hm).Step w
              (.count i ⟨x.val % nthPrime i.val, Nat.mod_lt _ (nthPrime_pos i.val)⟩, x, x)
              (startCount m hm, ⟨x.val + 1, by omega⟩, ⟨x.val + 1, by omega⟩) := by
            rw [unaryPebbleAut, Pebble2FA.ofDet_step_iff]
            refine ⟨.rightPeb, ?_, by simp [applyPebbleMove, show x.val + 1 < w.length + 2 by omega]⟩
            dsimp only
            rw [hsymx, decide_eq_true rfl]
            simp [unaryPebbleStep, hev, hmodne]
          constructor
          · intro _
            exact ⟨_, reachNoAcc_trans hsweep'
              (reachNoAcc_single (M := unaryPebbleAut m hm) (w := w) rfl rfl hstep)⟩
          · intro hall
            exact (hdvd (hall i le_rfl)).elim

/-- Outer pebble-advance invariant: if no `1 ≤ y < x` is divisible by `primorial m`, then
`unaryPebbleAut m` reaches `(startCount m hm, x, x)` from `initCfg` without visiting `.acc`. -/
theorem unary_reach_pebble (m : ℕ) (hm : 1 ≤ m) (w : List Unit) :
    ∀ (x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ w.length + 1),
      (∀ y, 1 ≤ y → y < x → ¬ (primorial m ∣ y)) →
      ∃ t, ReachNoAcc (unaryPebbleAut m hm) w t
        ((unaryPebbleAut m hm).initCfg w)
        (startCount m hm, ⟨x, by omega⟩, ⟨x, by omega⟩)
  | 0, hx1, _, _ => by omega
  | 1, _, hx2, _ => by
      have hstep : (unaryPebbleAut m hm).Step w
          ((unaryPebbleAut m hm).initCfg w)
          (startCount m hm, ⟨1, by omega⟩, ⟨1, by omega⟩) := by
        rw [unaryPebbleAut, Pebble2FA.ofDet_step_iff]
        refine ⟨.rightPeb, ?_, ?_⟩
        · change unaryPebbleStep m hm .init (tapeSymAt w ⟨0, by omega⟩)
            (decide ((⟨0, by omega⟩ : Fin (w.length + 2)) = ⟨0, by omega⟩)) =
            some (startCount m hm, .rightPeb)
          rw [tapeSymAt_zero, decide_eq_true rfl]; rfl
        · simp [Pebble2FA.initCfg, applyPebbleMove, show (1 : ℕ) < w.length + 2 by omega]
      exact ⟨1, reachNoAcc_single (M := unaryPebbleAut m hm) (w := w) rfl rfl hstep⟩
  | x + 2, _, hx2, hno => by
      obtain ⟨t₁, ht₁⟩ := unary_reach_pebble m hm w (x + 1) (by omega) (by omega)
        (fun y hy1 hy2 => hno y hy1 (by omega))
      have hndvd : ¬ (primorial m ∣ x + 1) := hno (x + 1) (by omega) (by omega)
      have hex : ∃ j : Fin m, (0 : ℕ) ≤ j.val ∧ ¬ (nthPrime j.val ∣ x + 1) := by
        rw [primorial_dvd_iff_forall_prime_dvd] at hndvd
        push Not at hndvd
        obtain ⟨j, hjm, hjnd⟩ := hndvd
        exact ⟨⟨j, hjm⟩, Nat.zero_le _, hjnd⟩
      have hchk := (unary_check_from m hm w ⟨x + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        m ⟨0, hm⟩ (by simp)).1 hex
      simp only [Nat.zero_mod, ↓reduceIte] at hchk
      obtain ⟨t₂, ht₂⟩ := hchk
      exact ⟨t₁ + t₂, reachNoAcc_trans ht₁ ht₂⟩

/-- Exact language recognition of `unaryPebbleAut m`: accepts `w` iff `w.length < primorial m`. -/
theorem unaryPebbleAut_accepts_iff (m : ℕ) (hm : 1 ≤ m) (w : List Unit) :
    (unaryPebbleAut m hm).Accepts w ↔ unaryLang m w := by
  unfold unaryLang
  constructor
  · intro hacc
    by_contra hge
    push Not at hge
    set M := primorial m
    have hM1 : 1 ≤ M := primorial_pos m
    have hno : ∀ y, 1 ≤ y → y < M → ¬ (M ∣ y) := by
      intro y hy1 hy2 hdvd
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    obtain ⟨t₁, ht₁⟩ := unary_reach_pebble m hm w M hM1 (by omega) hno
    have hall : ∀ j : Fin m, (0 : ℕ) ≤ j.val → nthPrime j.val ∣ M := by
      intro j _
      exact (primorial_dvd_iff_forall_prime_dvd m M).mp dvd_rfl j.val j.isLt
    have hchk := (unary_check_from m hm w ⟨M, by omega⟩ hM1 hge m ⟨0, hm⟩ (by simp)).2 hall
    simp only [Nat.zero_mod, ↓reduceIte] at hchk
    obtain ⟨t₂, hCfg, ht₂, hhalt⟩ := hchk
    have hcomb := reachNoAcc_trans ht₁ ht₂
    obtain ⟨hRin, hNo⟩ := reachNoAcc_spec (unaryPebbleAut_isDet m hm) w hcomb
    rcases hacc with ⟨q, h, p, hReach, hqacc⟩
    have hfalse := Pebble2FA.not_accept_of_det_halt (unaryPebbleAut_isDet m hm) w
      hRin hhalt hNo q h p hReach
    rw [hfalse] at hqacc
    cases hqacc
  · intro hlt
    have hno : ∀ y, 1 ≤ y → y < w.length + 1 → ¬ (primorial m ∣ y) := by
      intro y hy1 hy2 hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    obtain ⟨t₁, ht₁⟩ := unary_reach_pebble m hm w (w.length + 1) (by omega) le_rfl hno
    obtain ⟨hRin, _⟩ := reachNoAcc_spec (unaryPebbleAut_isDet m hm) w ht₁
    have hReach : (unaryPebbleAut m hm).Reach w ((unaryPebbleAut m hm).initCfg w)
        (startCount m hm, ⟨w.length + 1, by omega⟩, ⟨w.length + 1, by omega⟩) :=
      (Pebble2FA.reach_iff_exists_reachIn _ _ _ _).mpr ⟨t₁, hRin⟩
    have hstep : (unaryPebbleAut m hm).Step w
        (startCount m hm, ⟨w.length + 1, by omega⟩, ⟨w.length + 1, by omega⟩)
        (.acc, ⟨w.length + 1, by omega⟩, ⟨w.length + 1, by omega⟩) := by
      rw [unaryPebbleAut, Pebble2FA.ofDet_step_iff]
      refine ⟨.stay, ?_, rfl⟩
      dsimp only
      rw [tapeSymAt_last, decide_eq_true rfl]
      simp [startCount, unaryPebbleStep]
    exact ⟨.acc, ⟨w.length + 1, by omega⟩, ⟨w.length + 1, by omega⟩, hReach.tail hstep, rfl⟩

/-! ## Section 3: Classical `2NFA` Lower Bound `|Q| ≥ M - 1` (`n → n + n!` Pumping) -/

/-- Unary tape symbol at position `i : Fin (n + 2)` of `⊢ 1^n ⊣`. -/
def uSym (n : ℕ) (i : Fin (n + 2)) : TapeSym Unit :=
  if i.val = 0 then .leftEnd else if i.val ≤ n then .sym () else .rightEnd

/-- `uSym` at position `0` is `.leftEnd`. -/
theorem uSym_zero {n : ℕ} (i : Fin (n + 2)) (h : i.val = 0) : uSym n i = .leftEnd := by
  simp [uSym, h]

/-- `uSym` at any interior position `1 ≤ i ≤ n` is `.sym ()`. -/
theorem uSym_interior {n : ℕ} (i : Fin (n + 2)) (h1 : 1 ≤ i.val) (h2 : i.val ≤ n) :
    uSym n i = .sym () := by
  have hne : i.val ≠ 0 := by omega
  simp [uSym, hne, h2]

/-- `uSym` at position `n + 1` is `.rightEnd`. -/
theorem uSym_last {n : ℕ} (i : Fin (n + 2)) (h : i.val = n + 1) : uSym n i = .rightEnd := by
  have hne : i.val ≠ 0 := by omega
  have hnot : ¬ (i.val ≤ n) := by omega
  simp [uSym, hne, hnot]

/-- `tapeSymAt w i` on any unary word `w : List Unit` agrees with `uSym w.length i`. -/
theorem tapeSymAt_eq_uSym (w : List Unit) (i : Fin (w.length + 2)) :
    tapeSymAt w i = uSym w.length i := by
  unfold tapeSymAt uSym
  split_ifs <;> rfl

/-- Single-step relation on `⊢ 1^n ⊣` indexed directly by `Fin (n + 2)`. -/
def uStep {Q : Type} (A : Classical2FA Q Unit) (n : ℕ) (c₁ c₂ : Q × Fin (n + 2)) : Prop :=
  ∃ d : MoveDir, A.delta c₁.1 (uSym n c₁.2) c₂.1 d = true ∧ applyMove c₁.2 d = some c₂.2

/-- `A.Step w` agrees identically with `uStep A w.length`. -/
theorem step_iff_uStep {Q : Type} (A : Classical2FA Q Unit) (w : List Unit)
    (c₁ c₂ : Q × Fin (w.length + 2)) :
    A.Step w c₁ c₂ ↔ uStep A w.length c₁ c₂ := by
  unfold Classical2FA.Step uStep
  rw [tapeSymAt_eq_uSym]

/-- Multi-step reachability on `⊢ 1^n ⊣` under `uStep`. -/
def uReach {Q : Type} (A : Classical2FA Q Unit) (n : ℕ) (c₁ c₂ : Q × Fin (n + 2)) : Prop :=
  Relation.ReflTransGen (uStep A n) c₁ c₂

/-- `A.Reach w` agrees identically with `uReach A w.length`. -/
theorem reach_iff_uReach {Q : Type} (A : Classical2FA Q Unit) (w : List Unit)
    (c₁ c₂ : Q × Fin (w.length + 2)) :
    A.Reach w c₁ c₂ ↔ uReach A w.length c₁ c₂ := by
  unfold Classical2FA.Reach uReach
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail ((step_iff_uStep A w _ _).mp hs)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail ((step_iff_uStep A w _ _).mpr hs)

/-- A valid computation trace of length `T` of a unary `Classical2FA` on `⊢ 1^n ⊣`. -/
def UnaryTrace {Q : Type} (A : Classical2FA Q Unit) (n T : ℕ)
    (tr : Fin (T + 1) → Q × Fin (n + 2)) : Prop :=
  ∀ t : Fin T, uStep A n (tr ⟨t.val, by omega⟩) (tr ⟨t.val + 1, by omega⟩)

/-- `uReach` is equivalent to the existence of a valid `UnaryTrace`. -/
theorem uReach_iff_exists_unaryTrace {Q : Type} (A : Classical2FA Q Unit) (n : ℕ)
    (c₁ c₂ : Q × Fin (n + 2)) :
    uReach A n c₁ c₂ ↔
      ∃ (T : ℕ) (tr : Fin (T + 1) → Q × Fin (n + 2)),
        UnaryTrace A n T tr ∧ tr ⟨0, by omega⟩ = c₁ ∧ tr ⟨T, by omega⟩ = c₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ => c₁, fun t => Fin.elim0 t, rfl, rfl⟩
    | @tail cm c₃ _ hst ih =>
        obtain ⟨T, tr, htr, h0, hT⟩ := ih
        refine ⟨T + 1, fun i => if hlt : i.val ≤ T then tr ⟨i.val, by omega⟩ else c₃, ?_, ?_, ?_⟩
        · intro t
          by_cases ht : t.val + 1 ≤ T
          · have ht0 : t.val ≤ T := by omega
            simp only [ht0, ht, ↓reduceDIte]
            exact htr ⟨t.val, by omega⟩
          · have hteq : t.val = T := by have := t.isLt; omega
            have ht0 : t.val ≤ T := by omega
            simp only [ht0, ht, ↓reduceDIte]
            have hget : tr ⟨t.val, by omega⟩ = cm := by
              have : (⟨t.val, by omega⟩ : Fin (T + 1)) = ⟨T, by omega⟩ := Fin.ext hteq
              rw [this, hT]
            rw [hget]; exact hst
        · simp only [Nat.zero_le, ↓reduceDIte]; exact h0
        · simp only [show ¬ (T + 1 ≤ T) by omega, ↓reduceDIte]
  · rintro ⟨T, tr, htr, h0, hT⟩
    have hwalk : ∀ k (hk : k ≤ T), uReach A n (tr ⟨0, by omega⟩) (tr ⟨k, by omega⟩) := by
      intro k
      induction k with
      | zero => intro _; exact .refl
      | succ k ih =>
          intro hk
          exact (ih (by omega)).tail (htr ⟨k, by omega⟩)
    rw [← h0, ← hT]
    exact hwalk T le_rfl

/-- Every `uStep` changes the head position by at most `1`. -/
theorem uStep_pos_diff_le_one {Q : Type} {A : Classical2FA Q Unit} {n : ℕ}
    {c₁ c₂ : Q × Fin (n + 2)} (hst : uStep A n c₁ c₂) :
    c₁.2.val ≤ c₂.2.val + 1 ∧ c₂.2.val ≤ c₁.2.val + 1 := by
  rcases hst with ⟨d, _, hm⟩
  cases d <;> simp only [applyMove] at hm
  · by_cases hz : c₁.2.val = 0
    · simp [hz] at hm
    · simp only [hz, ↓reduceDIte, Option.some.injEq] at hm
      have hv := congrArg Fin.val hm; dsimp only at hv; omega
  · simp only [Option.some.injEq] at hm
    have hv := congrArg Fin.val hm; omega
  · by_cases hr : c₁.2.val + 1 < n + 2
    · simp only [hr, ↓reduceDIte, Option.some.injEq] at hm
      have hv := congrArg Fin.val hm; dsimp only at hv; omega
    · simp [hr] at hm

/-- Shifted step transfer for `uStep`: if `uSym N (h₁ + s) = uSym n h₁`, then `uStep A n` shifts
by `+ s` into `uStep A N`. -/
theorem uStep_shift {Q : Type} {A : Classical2FA Q Unit} {n N s : ℕ}
    {q₁ q₂ : Q} {h₁ h₂ : Fin (n + 2)} (hs : n + s ≤ N)
    (hsym : uSym N ⟨h₁.val + s, by have := h₁.isLt; omega⟩ = uSym n h₁)
    (hst : uStep A n (q₁, h₁) (q₂, h₂)) :
    uStep A N (q₁, ⟨h₁.val + s, by have := h₁.isLt; omega⟩)
      (q₂, ⟨h₂.val + s, by have := h₂.isLt; omega⟩) := by
  rcases hst with ⟨d, hd, hm⟩
  refine ⟨d, by rw [hsym]; exact hd, ?_⟩
  cases d <;> simp only [applyMove] at hm ⊢
  · by_cases hz : h₁.val = 0
    · simp [hz] at hm
    · simp only [hz, ↓reduceDIte, Option.some.injEq] at hm
      have hne : h₁.val + s ≠ 0 := by omega
      simp only [hne, ↓reduceDIte, Option.some.injEq]
      apply Fin.ext
      have hv := congrArg Fin.val hm; dsimp only at hv ⊢; omega
  · simp only [Option.some.injEq] at hm
    subst hm; rfl
  · by_cases hr : h₁.val + 1 < n + 2
    · simp only [hr, ↓reduceDIte, Option.some.injEq] at hm
      have hlt : h₁.val + s + 1 < N + 2 := by omega
      simp only [hlt, ↓reduceDIte, Option.some.injEq]
      apply Fin.ext
      have hv := congrArg Fin.val hm; dsimp only at hv ⊢; omega
    · simp [hr] at hm

/-- Transfer a sub-trace `a ≤ b` by shifting positions by `s`. -/
theorem uSubtrace_shift {Q : Type} {A : Classical2FA Q Unit} {n N T s : ℕ}
    {tr : Fin (T + 1) → Q × Fin (n + 2)} (htr : UnaryTrace A n T tr) (hs : n + s ≤ N)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T)
    (hsym : ∀ t (htb : t < b), a ≤ t →
      uSym N ⟨(tr ⟨t, by omega⟩).2.val + s, by have := (tr ⟨t, by omega⟩).2.isLt; omega⟩ =
        uSym n (tr ⟨t, by omega⟩).2) :
    uReach A N
      ((tr ⟨a, by omega⟩).1, ⟨(tr ⟨a, by omega⟩).2.val + s,
        by have := (tr ⟨a, by omega⟩).2.isLt; omega⟩)
      ((tr ⟨b, by omega⟩).1, ⟨(tr ⟨b, by omega⟩).2.val + s,
        by have := (tr ⟨b, by omega⟩).2.isLt; omega⟩) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact .refl
  | succ d ih =>
      have h1 := ih (by omega) (by omega) (fun t ht hta => hsym t (by omega) hta)
      have hst := htr ⟨a + d, by omega⟩
      have hst' := uStep_shift hs (hsym (a + d) (by omega) (by omega)) hst
      exact h1.tail hst'

/-- Discrete intermediate value theorem (increasing): if `f 0 = 0`, `x < f T`, `1 ≤ x`, and
adjacent values rise by at most `1`, then `x` is attained in `(0, T)`. -/
theorem exists_hit_inc {T x : ℕ} (f : Fin (T + 1) → ℕ)
    (h0 : f ⟨0, by omega⟩ = 0) (hx1 : 1 ≤ x) (hT : x < f ⟨T, by omega⟩)
    (hstep : ∀ t : Fin T, f ⟨t.val + 1, by omega⟩ ≤ f ⟨t.val, by omega⟩ + 1) :
    ∃ t : ℕ, ∃ ht : t < T, 0 < t ∧ f ⟨t, by omega⟩ = x := by
  have hex : ∃ t : ℕ, ∃ ht : t ≤ T, x ≤ f ⟨t, by omega⟩ := ⟨T, le_rfl, by omega⟩
  classical
  let t₀ := Nat.find hex
  have ht₀_spec := Nat.find_spec hex
  have ht₀_le : t₀ ≤ T := ht₀_spec.1
  have ht₀_ge : x ≤ f ⟨t₀, by omega⟩ := ht₀_spec.2
  have ht₀_pos : 0 < t₀ := by
    by_contra hz
    have h0' : t₀ = 0 := by omega
    have hfin : (⟨t₀, by omega⟩ : Fin (T + 1)) = ⟨0, by omega⟩ := Fin.ext h0'
    rw [hfin, h0] at ht₀_ge; omega
  have hprev : f ⟨t₀ - 1, by omega⟩ < x := by
    by_contra hge
    push Not at hge
    exact Nat.find_min hex (show t₀ - 1 < t₀ by omega) ⟨by omega, hge⟩
  have hup := hstep ⟨t₀ - 1, by omega⟩
  have hsub : t₀ - 1 + 1 = t₀ := by omega
  have heq : f ⟨t₀, by omega⟩ = x := by
    have hup' : f ⟨t₀, by omega⟩ ≤ f ⟨t₀ - 1, by omega⟩ + 1 := by simpa [hsub] using hup
    omega
  have ht₀_lt : t₀ < T := by
    by_contra hge
    have heqT : t₀ = T := by omega
    have hfin : (⟨t₀, by omega⟩ : Fin (T + 1)) = ⟨T, by omega⟩ := Fin.ext heqT
    rw [hfin] at heq; omega
  exact ⟨t₀, ht₀_lt, ht₀_pos, heq⟩

/-- Discrete intermediate value theorem (decreasing): if `f 0 = n + 1`, `f T < x`, `x ≤ n`, and
adjacent values drop by at most `1`, then `x` is attained in `(0, T)`. -/
theorem exists_hit_dec {T n x : ℕ} (f : Fin (T + 1) → ℕ)
    (h0 : f ⟨0, by omega⟩ = n + 1) (hT : f ⟨T, by omega⟩ < x) (hxn : x ≤ n)
    (hstep : ∀ t : Fin T, f ⟨t.val, by omega⟩ ≤ f ⟨t.val + 1, by omega⟩ + 1) :
    ∃ t : ℕ, ∃ ht : t < T, 0 < t ∧ f ⟨t, by omega⟩ = x := by
  have hex : ∃ t : ℕ, ∃ ht : t ≤ T, f ⟨t, by omega⟩ ≤ x := ⟨T, le_rfl, by omega⟩
  classical
  let t₀ := Nat.find hex
  have ht₀_spec := Nat.find_spec hex
  have ht₀_le : t₀ ≤ T := ht₀_spec.1
  have ht₀_fle : f ⟨t₀, by omega⟩ ≤ x := ht₀_spec.2
  have ht₀_pos : 0 < t₀ := by
    by_contra hz
    have h0' : t₀ = 0 := by omega
    have hfin : (⟨t₀, by omega⟩ : Fin (T + 1)) = ⟨0, by omega⟩ := Fin.ext h0'
    rw [hfin, h0] at ht₀_fle; omega
  have hprev : x < f ⟨t₀ - 1, by omega⟩ := by
    by_contra hle
    push Not at hle
    exact Nat.find_min hex (show t₀ - 1 < t₀ by omega) ⟨by omega, hle⟩
  have hdn := hstep ⟨t₀ - 1, by omega⟩
  have hsub : t₀ - 1 + 1 = t₀ := by omega
  have heq : f ⟨t₀, by omega⟩ = x := by
    have hdn' : f ⟨t₀ - 1, by omega⟩ ≤ f ⟨t₀, by omega⟩ + 1 := by simpa [hsub] using hdn
    omega
  have ht₀_lt : t₀ < T := by
    by_contra hge
    have heqT : t₀ = T := by omega
    have hfin : (⟨t₀, by omega⟩ : Fin (T + 1)) = ⟨T, by omega⟩ := Fin.ext heqT
    rw [hfin] at heq; omega
  exact ⟨t₀, ht₀_lt, ht₀_pos, heq⟩

/-- Repeat a positive-displacement interior loop `k` times by shifting each copy by `j * d`. -/
theorem pump_loop_right {Q : Type} {A : Classical2FA Q Unit} {n N T d : ℕ}
    {tr : Fin (T + 1) → Q × Fin (n + 2)} (htr : UnaryTrace A n T tr)
    {a b : ℕ} (hab : a < b) (hb : b < T)
    (hint : ∀ (t : ℕ), 0 < t → (ht : t < T) →
      1 ≤ (tr ⟨t, by omega⟩).2.val ∧ (tr ⟨t, by omega⟩).2.val ≤ n)
    (hq : (tr ⟨a, by omega⟩).1 = (tr ⟨b, by omega⟩).1)
    (hdisp : (tr ⟨b, by omega⟩).2.val = (tr ⟨a, by omega⟩).2.val + d)
    (ha0 : 0 < a) :
    ∀ (k : ℕ) (hkN : n + k * d ≤ N),
      uReach A N
        ((tr ⟨a, by omega⟩).1, ⟨(tr ⟨a, by omega⟩).2.val,
          by have := (tr ⟨a, by omega⟩).2.isLt; omega⟩)
        ((tr ⟨a, by omega⟩).1, ⟨(tr ⟨a, by omega⟩).2.val + k * d,
          by have := (tr ⟨a, by omega⟩).2.isLt; omega⟩)
  | 0, _ => by unfold uReach; simpa using Relation.ReflTransGen.refl
  | k + 1, hkN => by
      have hkN' : n + k * d ≤ N := by nlinarith
      have ih := pump_loop_right htr hab hb hint hq hdisp ha0 k hkN'
      have hcopy := uSubtrace_shift htr (N := N) (s := k * d) hkN'
        (le_of_lt hab) (le_of_lt hb) (fun t htb hta => by
          have hi := hint t (by omega) (by omega)
          rw [uSym_interior _ (by dsimp; omega) (by dsimp; omega),
              uSym_interior _ hi.1 hi.2])
      have hcopy' : uReach A N
          ((tr ⟨a, by omega⟩).1, ⟨(tr ⟨a, by omega⟩).2.val + k * d,
            by have := (tr ⟨a, by omega⟩).2.isLt; omega⟩)
          ((tr ⟨a, by omega⟩).1, ⟨(tr ⟨a, by omega⟩).2.val + (k + 1) * d,
            by have := (tr ⟨a, by omega⟩).2.isLt; omega⟩) := by
        have hfin : (⟨(tr ⟨b, by omega⟩).2.val + k * d,
            by have := (tr ⟨b, by omega⟩).2.isLt; omega⟩ : Fin (N + 2)) =
            ⟨(tr ⟨a, by omega⟩).2.val + (k + 1) * d,
              by have := (tr ⟨a, by omega⟩).2.isLt; omega⟩ := by
          apply Fin.ext; dsimp only; rw [hdisp]; ring
        rw [← hq] at hcopy
        simpa [hfin] using hcopy
      exact ih.trans hcopy'

/-- Repeat a negative-displacement interior loop `k` times descending from `+ k * d` to `+ 0`. -/
theorem pump_loop_left {Q : Type} {A : Classical2FA Q Unit} {n N T d : ℕ}
    {tr : Fin (T + 1) → Q × Fin (n + 2)} (htr : UnaryTrace A n T tr)
    {a b : ℕ} (hab : a < b) (hb : b < T)
    (hint : ∀ (t : ℕ), 0 < t → (ht : t < T) →
      1 ≤ (tr ⟨t, by omega⟩).2.val ∧ (tr ⟨t, by omega⟩).2.val ≤ n)
    (hq : (tr ⟨a, by omega⟩).1 = (tr ⟨b, by omega⟩).1)
    (hdisp : (tr ⟨a, by omega⟩).2.val = (tr ⟨b, by omega⟩).2.val + d)
    (ha0 : 0 < a) :
    ∀ (k : ℕ) (hkN : n + k * d ≤ N),
      uReach A N
        ((tr ⟨b, by omega⟩).1, ⟨(tr ⟨b, by omega⟩).2.val + k * d,
          by have := (tr ⟨b, by omega⟩).2.isLt; omega⟩)
        ((tr ⟨b, by omega⟩).1, ⟨(tr ⟨b, by omega⟩).2.val,
          by have := (tr ⟨b, by omega⟩).2.isLt; omega⟩)
  | 0, _ => by unfold uReach; simpa using Relation.ReflTransGen.refl
  | k + 1, hkN => by
      have hkN' : n + k * d ≤ N := by nlinarith
      have ih := pump_loop_left htr hab hb hint hq hdisp ha0 k hkN'
      have hcopy := uSubtrace_shift htr (N := N) (s := k * d) hkN'
        (le_of_lt hab) (le_of_lt hb) (fun t htb hta => by
          have hi := hint t (by omega) (by omega)
          rw [uSym_interior _ (by dsimp; omega) (by dsimp; omega),
              uSym_interior _ hi.1 hi.2])
      have hcopy' : uReach A N
          ((tr ⟨b, by omega⟩).1, ⟨(tr ⟨b, by omega⟩).2.val + (k + 1) * d,
            by have := (tr ⟨b, by omega⟩).2.isLt; omega⟩)
          ((tr ⟨b, by omega⟩).1, ⟨(tr ⟨b, by omega⟩).2.val + k * d,
            by have := (tr ⟨b, by omega⟩).2.isLt; omega⟩) := by
        have hfin : (⟨(tr ⟨a, by omega⟩).2.val + k * d,
            by have := (tr ⟨a, by omega⟩).2.isLt; omega⟩ : Fin (N + 2)) =
            ⟨(tr ⟨b, by omega⟩).2.val + (k + 1) * d,
              by have := (tr ⟨b, by omega⟩).2.isLt; omega⟩ := by
          apply Fin.ext; dsimp only; rw [hdisp]; ring
        rw [hq] at hcopy
        simpa [hfin] using hcopy
      exact hcopy'.trans ih

/-- Endmarker position on `⊢ 1^n ⊣`: `false ↦ 0` (`⊢`), `true ↦ n + 1` (`⊣`). -/
def endPos (n : ℕ) : Bool → Fin (n + 2)
  | false => ⟨0, by omega⟩
  | true => ⟨n + 1, by omega⟩

/-- Pumping transfer for a single elementary endmarker-to-endmarker segment (all strictly
intermediate positions lie in `1 .. n`), stretching `1^n` to `1^{n + n!}` when `|Q| < n`. -/
theorem elementary_segment_transfer {Q : Type} [Fintype Q] {A : Classical2FA Q Unit}
    {n T : ℕ} (hcard : Fintype.card Q < n)
    {tr : Fin (T + 1) → Q × Fin (n + 2)} (htr : UnaryTrace A n T tr)
    (e₁ e₂ : Bool)
    (hstart : (tr ⟨0, by omega⟩).2 = endPos n e₁)
    (hend : (tr ⟨T, by omega⟩).2 = endPos n e₂)
    (hint : ∀ (t : ℕ), 0 < t → (ht : t < T) →
      1 ≤ (tr ⟨t, by omega⟩).2.val ∧ (tr ⟨t, by omega⟩).2.val ≤ n) :
    uReach A (n + n.factorial)
      ((tr ⟨0, by omega⟩).1, endPos (n + n.factorial) e₁)
      ((tr ⟨T, by omega⟩).1, endPos (n + n.factorial) e₂) := by
  set N := n + n.factorial
  have hstartV : (tr ⟨0, by omega⟩).2.val = (endPos n e₁).val := congrArg Fin.val hstart
  have hendV : (tr ⟨T, by omega⟩).2.val = (endPos n e₂).val := congrArg Fin.val hend
  cases e₁ <;> cases e₂
  · -- Left-to-left U-turn: embed verbatim with shift 0
    have htr0 := uSubtrace_shift htr (N := N) (s := 0) (by omega)
      (Nat.zero_le T) le_rfl (fun t ht _ => by
        by_cases hz : t = 0
        · subst hz
          rw [uSym_zero _ (by dsimp only; rw [hstartV]; rfl),
              uSym_zero _ (by rw [hstartV]; rfl)]
        · have hi := hint t (by omega) ht
          rw [uSym_interior _ (by dsimp; omega) (by dsimp; omega),
              uSym_interior _ hi.1 hi.2])
    have hfin0 : (⟨(tr ⟨0, by omega⟩).2.val + 0,
        by have := (tr ⟨0, by omega⟩).2.isLt; omega⟩ : Fin (N + 2)) = endPos N false := by
      apply Fin.ext; dsimp only; rw [hstartV]; rfl
    have hfinT : (⟨(tr ⟨T, by omega⟩).2.val + 0,
        by have := (tr ⟨T, by omega⟩).2.isLt; omega⟩ : Fin (N + 2)) = endPos N false := by
      apply Fin.ext; dsimp only; rw [hendV]; rfl
    rw [hfin0, hfinT] at htr0
    exact htr0
  · -- Left-to-right crossing (`0 → n + 1`): pump by `+ n!`
    have hTpos : 0 < T := by
      by_contra hz
      have hT0 : T = 0 := by omega
      have := hstart.symm.trans (by simpa [hT0] using hend)
      have hv := congrArg Fin.val this
      simp [endPos] at hv
    have hstep_inc : ∀ t : Fin T,
        (tr ⟨t.val + 1, by omega⟩).2.val ≤ (tr ⟨t.val, by omega⟩).2.val + 1 :=
      fun t => (uStep_pos_diff_le_one (htr t)).2
    have hhit := fun x : Fin n =>
      exists_hit_inc (x := x.val + 1) (fun i => (tr i).2.val) hstartV
        (by omega) (by rw [hendV]; dsimp only [endPos]; exact Nat.add_lt_add_right x.isLt 1)
        hstep_inc
    classical
    let firstHit : Fin n → ℕ := fun x => Nat.find (hhit x)
    have hfh_spec : ∀ x : Fin n,
        ∃ ht : firstHit x < T, 0 < firstHit x ∧ (tr ⟨firstHit x, by omega⟩).2.val = x.val + 1 :=
      fun x => Nat.find_spec (hhit x)
    have hfh_lt : ∀ x : Fin n, firstHit x < T := fun x => (hfh_spec x).1
    have hfh_pos : ∀ x : Fin n, 0 < firstHit x := fun x => (hfh_spec x).2.1
    have hfh_val : ∀ x : Fin n, (tr ⟨firstHit x, by have := hfh_lt x; omega⟩).2.val = x.val + 1 :=
      fun x => (hfh_spec x).2.2
    have hfh_mono : StrictMono firstHit := by
      intro u v huv
      by_contra hle
      push Not at hle
      have hmid := exists_hit_inc (T := firstHit v) (x := u.val + 1)
        (fun i => (tr ⟨i.val, by have := hfh_lt v; omega⟩).2.val)
        hstartV (by omega)
        (by dsimp only; rw [hfh_val v]; exact Nat.add_lt_add_right huv 1)
        (fun t => hstep_inc ⟨t.val, by have := hfh_lt v; omega⟩)
      obtain ⟨t', ht'lt, ht'pos, ht'eq⟩ := hmid
      have hmin := Nat.find_min
        (show ∃ t : ℕ, ∃ ht : t < T, 0 < t ∧ (tr ⟨t, by omega⟩).2.val = u.val + 1 from hhit u)
        (show t' < firstHit u by omega)
      exact hmin ⟨by have := hfh_lt v; omega, ht'pos, ht'eq⟩
    have hlt_card : Fintype.card Q < Fintype.card (Fin n) := by simpa using hcard
    obtain ⟨u, v, huv_ne, hquv⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt
        (fun x : Fin n => (tr ⟨firstHit x, by have := hfh_lt x; omega⟩).1) hlt_card
    wlog huv : u < v generalizing u v
    · exact this v u huv_ne.symm hquv.symm (lt_of_le_of_ne (le_of_not_gt huv) huv_ne.symm)
    set ta := firstHit u
    set tb := firstHit v
    have htab : ta < tb := hfh_mono huv
    have htbT : tb < T := hfh_lt v
    have hta0 : 0 < ta := hfh_pos u
    set d := v.val - u.val
    have hd1 : 1 ≤ d := by omega
    have hdn : d ≤ n := by have := v.isLt; omega
    have hdvd : d ∣ n.factorial := Nat.dvd_factorial hd1 hdn
    set r := n.factorial / d
    have hrd : r * d = n.factorial := Nat.div_mul_cancel hdvd
    have hpref := uSubtrace_shift htr (N := N) (s := 0) (by omega)
      (Nat.zero_le ta) (le_of_lt (lt_trans htab htbT)) (fun t ht _ => by
        by_cases hz : t = 0
        · subst hz
          rw [uSym_zero _ (by dsimp only; rw [hstartV]; rfl),
              uSym_zero _ (by rw [hstartV]; rfl)]
        · have hi := hint t (by omega) (by omega)
          rw [uSym_interior _ (by dsimp; omega) (by dsimp; omega),
              uSym_interior _ hi.1 hi.2])
    have hdisp : (tr ⟨tb, by omega⟩).2.val = (tr ⟨ta, by omega⟩).2.val + d := by
      rw [hfh_val u, hfh_val v]; omega
    have hpumpR := pump_loop_right (N := N) htr htab htbT hint hquv hdisp hta0 r (by rw [hrd])
    have htail := uSubtrace_shift htr (N := N) (s := n.factorial) (by omega)
      (le_of_lt (lt_trans htab htbT)) le_rfl (fun t ht2 ht1 => by
        have hi := hint t (by omega) ht2
        rw [uSym_interior _ (by dsimp; omega) (by dsimp; omega),
            uSym_interior _ hi.1 hi.2])
    have hpref' : uReach A N
        ((tr ⟨0, by omega⟩).1, endPos N false)
        ((tr ⟨ta, by omega⟩).1, ⟨(tr ⟨ta, by omega⟩).2.val,
          by have := (tr ⟨ta, by omega⟩).2.isLt; omega⟩) := by
      have hfin0 : (⟨(tr ⟨0, by omega⟩).2.val + 0,
          by have := (tr ⟨0, by omega⟩).2.isLt; omega⟩ : Fin (N + 2)) = endPos N false := by
        apply Fin.ext; dsimp only; rw [hstartV]; rfl
      rw [hfin0] at hpref
      exact hpref
    have htail' : uReach A N
        ((tr ⟨ta, by omega⟩).1, ⟨(tr ⟨ta, by omega⟩).2.val + r * d,
          by have := (tr ⟨ta, by omega⟩).2.isLt; omega⟩)
        ((tr ⟨T, by omega⟩).1, endPos N true) := by
      have hfin_end : (⟨(tr ⟨T, by omega⟩).2.val + n.factorial,
          by have := (tr ⟨T, by omega⟩).2.isLt; omega⟩ : Fin (N + 2)) = endPos N true := by
        apply Fin.ext; dsimp only [endPos]; rw [hendV]; dsimp only [endPos, N]; omega
      simpa [hrd, hfin_end] using htail
    exact (hpref'.trans hpumpR).trans htail'
  · -- Right-to-left crossing (`n + 1 → 0`): symmetric pumping
    have hTpos : 0 < T := by
      by_contra hz
      have hT0 : T = 0 := by omega
      have := hstart.symm.trans (by simpa [hT0] using hend)
      have hv := congrArg Fin.val this
      simp [endPos] at hv
    have hstep_dec : ∀ t : Fin T,
        (tr ⟨t.val, by omega⟩).2.val ≤ (tr ⟨t.val + 1, by omega⟩).2.val + 1 :=
      fun t => (uStep_pos_diff_le_one (htr t)).1
    have hhit := fun x : Fin n =>
      exists_hit_dec (x := n - x.val) (fun i => (tr i).2.val) hstartV
        (by rw [hendV]; dsimp only [endPos]; have := x.isLt; omega) (by omega) hstep_dec
    classical
    let firstHit : Fin n → ℕ := fun x => Nat.find (hhit x)
    have hfh_spec : ∀ x : Fin n,
        ∃ ht : firstHit x < T, 0 < firstHit x ∧ (tr ⟨firstHit x, by omega⟩).2.val = n - x.val :=
      fun x => Nat.find_spec (hhit x)
    have hfh_lt : ∀ x : Fin n, firstHit x < T := fun x => (hfh_spec x).1
    have hfh_pos : ∀ x : Fin n, 0 < firstHit x := fun x => (hfh_spec x).2.1
    have hfh_val : ∀ x : Fin n, (tr ⟨firstHit x, by have := hfh_lt x; omega⟩).2.val = n - x.val :=
      fun x => (hfh_spec x).2.2
    have hfh_mono : StrictMono firstHit := by
      intro u v huv
      by_contra hle
      push Not at hle
      have hmid := exists_hit_dec (T := firstHit v) (n := n) (x := n - u.val)
        (fun i => (tr ⟨i.val, by have := hfh_lt v; omega⟩).2.val)
        hstartV
        (by
          have hv := hfh_val v
          have hv_lt := v.isLt
          dsimp only; rw [hv]; omega)
        (by omega)
        (fun t => hstep_dec ⟨t.val, by have := hfh_lt v; omega⟩)
      obtain ⟨t', ht'lt, ht'pos, ht'eq⟩ := hmid
      have hmin := Nat.find_min
        (show ∃ t : ℕ, ∃ ht : t < T, 0 < t ∧ (tr ⟨t, by omega⟩).2.val = n - u.val from hhit u)
        (show t' < firstHit u by omega)
      exact hmin ⟨by have := hfh_lt v; omega, ht'pos, ht'eq⟩
    have hlt_card : Fintype.card Q < Fintype.card (Fin n) := by simpa using hcard
    obtain ⟨u, v, huv_ne, hquv⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt
        (fun x : Fin n => (tr ⟨firstHit x, by have := hfh_lt x; omega⟩).1) hlt_card
    wlog huv : u < v generalizing u v
    · exact this v u huv_ne.symm hquv.symm (lt_of_le_of_ne (le_of_not_gt huv) huv_ne.symm)
    set ta := firstHit u
    set tb := firstHit v
    have htab : ta < tb := hfh_mono huv
    have htbT : tb < T := hfh_lt v
    have hta0 : 0 < ta := hfh_pos u
    set d := v.val - u.val
    have hd1 : 1 ≤ d := by omega
    have hdn : d ≤ n := by have := v.isLt; omega
    have hdvd : d ∣ n.factorial := Nat.dvd_factorial hd1 hdn
    set r := n.factorial / d
    have hrd : r * d = n.factorial := Nat.div_mul_cancel hdvd
    have hpref := uSubtrace_shift htr (N := N) (s := n.factorial) (by omega)
      (Nat.zero_le tb) (le_of_lt htbT) (fun t ht _ => by
        by_cases hz : t = 0
        · subst hz
          rw [uSym_last _ (by dsimp only; rw [hstartV]; dsimp only [endPos, N]; omega),
              uSym_last _ (by rw [hstartV]; rfl)]
        · have hi := hint t (by omega) (by omega)
          rw [uSym_interior _ (by dsimp; omega) (by dsimp; omega),
              uSym_interior _ hi.1 hi.2])
    have hdisp : (tr ⟨ta, by omega⟩).2.val = (tr ⟨tb, by omega⟩).2.val + d := by
      rw [hfh_val u, hfh_val v]; have := v.isLt; omega
    have hpumpL := pump_loop_left (N := N) htr htab htbT hint hquv hdisp hta0 r (by rw [hrd])
    have htail := uSubtrace_shift htr (N := N) (s := 0) (by omega)
      (le_of_lt htbT) le_rfl (fun t ht2 ht1 => by
        have hi := hint t (by omega) ht2
        rw [uSym_interior _ (by dsimp; omega) (by dsimp; omega),
            uSym_interior _ hi.1 hi.2])
    have hpref' : uReach A N
        ((tr ⟨0, by omega⟩).1, endPos N true)
        ((tr ⟨tb, by omega⟩).1, ⟨(tr ⟨tb, by omega⟩).2.val + r * d,
          by have := (tr ⟨tb, by omega⟩).2.isLt; omega⟩) := by
      have hfin0 : (⟨(tr ⟨0, by omega⟩).2.val + n.factorial,
          by have := (tr ⟨0, by omega⟩).2.isLt; omega⟩ : Fin (N + 2)) = endPos N true := by
        apply Fin.ext; dsimp only [endPos]; rw [hstartV]; dsimp only [endPos, N]; omega
      rw [hfin0] at hpref
      simpa [hrd] using hpref
    have htail' : uReach A N
        ((tr ⟨tb, by omega⟩).1, ⟨(tr ⟨tb, by omega⟩).2.val,
          by have := (tr ⟨tb, by omega⟩).2.isLt; omega⟩)
        ((tr ⟨T, by omega⟩).1, endPos N false) := by
      have hfinT : (⟨(tr ⟨T, by omega⟩).2.val + 0,
          by have := (tr ⟨T, by omega⟩).2.isLt; omega⟩ : Fin (N + 2)) = endPos N false := by
        apply Fin.ext; dsimp only; rw [hendV]; rfl
      rw [hfinT] at htail
      exact htail
    exact (hpref'.trans hpumpL).trans htail'
  · -- Right-to-right U-turn (`n + 1 → n + 1`): embed verbatim with shift `n!`
    have htrN := uSubtrace_shift htr (N := N) (s := n.factorial) (by omega)
      (Nat.zero_le T) le_rfl (fun t ht _ => by
        by_cases hz : t = 0
        · subst hz
          rw [uSym_last _ (by dsimp only; rw [hstartV]; dsimp only [endPos, N]; omega),
              uSym_last _ (by rw [hstartV]; rfl)]
        · have hi := hint t (by omega) ht
          rw [uSym_interior _ (by dsimp; omega) (by dsimp; omega),
              uSym_interior _ hi.1 hi.2])
    have hfin0 : (⟨(tr ⟨0, by omega⟩).2.val + n.factorial,
        by have := (tr ⟨0, by omega⟩).2.isLt; omega⟩ : Fin (N + 2)) = endPos N true := by
      apply Fin.ext; dsimp only [endPos]; rw [hstartV]; dsimp only [endPos, N]; omega
    have hfinT : (⟨(tr ⟨T, by omega⟩).2.val + n.factorial,
        by have := (tr ⟨T, by omega⟩).2.isLt; omega⟩ : Fin (N + 2)) = endPos N true := by
      apply Fin.ext; dsimp only [endPos]; rw [hendV]; dsimp only [endPos, N]; omega
    rw [hfin0, hfinT] at htrN
    exact htrN

/-- Full endmarker-to-endmarker trace transfer by strong induction on trace length `T`. -/
theorem endmarker_trace_transfer {Q : Type} [Fintype Q] {A : Classical2FA Q Unit} {n : ℕ}
    (hcard : Fintype.card Q < n) :
    ∀ (T : ℕ) (tr : Fin (T + 1) → Q × Fin (n + 2)) (e₁ e₂ : Bool),
      UnaryTrace A n T tr →
      (tr ⟨0, by omega⟩).2 = endPos n e₁ →
      (tr ⟨T, by omega⟩).2 = endPos n e₂ →
      uReach A (n + n.factorial)
        ((tr ⟨0, by omega⟩).1, endPos (n + n.factorial) e₁)
        ((tr ⟨T, by omega⟩).1, endPos (n + n.factorial) e₂) := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
      intro tr e₁ e₂ htr h0 hT
      by_cases hex : ∃ t : ℕ, 0 < t ∧ ∃ ht : t < T,
          ((tr ⟨t, by omega⟩).2.val = 0 ∨ (tr ⟨t, by omega⟩).2.val = n + 1)
      · obtain ⟨t, ht0, htT, hend⟩ := hex
        let em : Bool := decide ((tr ⟨t, by omega⟩).2.val = n + 1)
        have htm : (tr ⟨t, by omega⟩).2 = endPos n em := by
          apply Fin.ext
          rcases hend with hz | hlast
          · simp [em, endPos, hz]
          · simp [em, hlast, endPos]
        have h1 := ih t htT (fun i => tr ⟨i.val, by omega⟩) e₁ em
          (fun j => htr ⟨j.val, by omega⟩) h0 htm
        have h2 := ih (T - t) (by omega) (fun i => tr ⟨t + i.val, by omega⟩) em e₂
          (fun j => by
            have hj := htr ⟨t + j.val, by omega⟩
            have hadd : t + (j.val + 1) = t + j.val + 1 := by omega
            simpa [hadd] using hj)
          (by simpa using htm)
          (by
            have hadd : t + (T - t) = T := by omega
            simpa [hadd] using hT)
        have hfinT : (⟨t + (T - t), by omega⟩ : Fin (T + 1)) = ⟨T, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2' : uReach A (n + n.factorial)
            ((tr ⟨t, by omega⟩).1, endPos (n + n.factorial) em)
            ((tr ⟨T, by omega⟩).1, endPos (n + n.factorial) e₂) := by
          simpa [hfinT] using h2
        exact h1.trans h2'
      · push Not at hex
        refine elementary_segment_transfer hcard htr e₁ e₂ h0 hT ?_
        intro t ht0 htT
        have hne := hex t ht0 htT
        have hlt := (tr ⟨t, by omega⟩).2.isLt
        omega

/-- Core `n → n + n!` unary pumping theorem for classical `2NFA`s: if `|Q| < n` and `A` accepts
`1^n`, then `A` also accepts `1^{n + n!}`. -/
theorem unary_2nfa_pumping {Q : Type} [Fintype Q] (A : Classical2FA Q Unit)
    {w₁ w₂ : List Unit} (hcard : Fintype.card Q < w₁.length)
    (hlen : w₂.length = w₁.length + w₁.length.factorial)
    (hacc : A.Accepts w₁) :
    A.Accepts w₂ := by
  set n := w₁.length
  set N := n + n.factorial
  rcases hacc with ⟨qEnd, hEnd, hReach, hqAcc⟩
  rw [reach_iff_uReach, uReach_iff_exists_unaryTrace] at hReach
  obtain ⟨T, tr, htr, h0, hT⟩ := hReach
  have h0_pos : (tr ⟨0, by omega⟩).2 = endPos n false := by
    rw [h0]; rfl
  have h0_posV : (tr ⟨0, by omega⟩).2.val = 0 := congrArg Fin.val h0_pos
  have hex_end : ∃ k : ℕ, ∃ hk : k ≤ T,
      (tr ⟨T - k, by omega⟩).2.val = 0 ∨ (tr ⟨T - k, by omega⟩).2.val = n + 1 :=
    ⟨T, le_rfl, Or.inl (by
      have hfin : (⟨T - T, by omega⟩ : Fin (T + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, h0_posV])⟩
  classical
  let kLast := Nat.find hex_end
  have hkLast_spec := Nat.find_spec hex_end
  have hkLast_le : kLast ≤ T := hkLast_spec.1
  set tLast := T - kLast
  have htLast_le : tLast ≤ T := Nat.sub_le T kLast
  have htLast_end : (tr ⟨tLast, by omega⟩).2.val = 0 ∨ (tr ⟨tLast, by omega⟩).2.val = n + 1 :=
    hkLast_spec.2
  have hsuffix_int : ∀ (t : ℕ), tLast < t → (ht : t ≤ T) →
      1 ≤ (tr ⟨t, by omega⟩).2.val ∧ (tr ⟨t, by omega⟩).2.val ≤ n := by
    intro t ht1 ht2
    have hlt_k : T - t < kLast := by omega
    have hnot := Nat.find_min hex_end hlt_k
    have hsub : T - (T - t) = t := by omega
    have hne : ¬ ((tr ⟨t, by omega⟩).2.val = 0 ∨ (tr ⟨t, by omega⟩).2.val = n + 1) := by
      intro hdisj
      apply hnot
      exact ⟨by omega, by simpa [hsub] using hdisj⟩
    have hlt := (tr ⟨t, by omega⟩).2.isLt
    omega
  let eLast : Bool := decide ((tr ⟨tLast, by omega⟩).2.val = n + 1)
  have heLast_eq : (tr ⟨tLast, by omega⟩).2 = endPos n eLast := by
    apply Fin.ext
    rcases htLast_end with hz | hlast
    · simp [eLast, endPos, hz]
    · simp [eLast, hlast, endPos]
  have hpref := endmarker_trace_transfer hcard tLast (fun i => tr ⟨i.val, by omega⟩)
    false eLast (fun j => htr ⟨j.val, by omega⟩) h0_pos heLast_eq
  have hq0 : (tr ⟨0, by omega⟩).1 = A.start := by rw [h0]; rfl
  have hpref' : uReach A N (A.start, ⟨0, by omega⟩) ((tr ⟨tLast, by omega⟩).1, endPos N eLast) := by
    change uReach A N ((tr ⟨0, by omega⟩).1, ⟨0, by omega⟩)
      ((tr ⟨tLast, by omega⟩).1, endPos N eLast) at hpref
    rw [hq0] at hpref
    exact hpref
  have hFinal : ∃ h₂ : Fin (N + 2), uReach A N (A.start, ⟨0, by omega⟩) (qEnd, h₂) := by
    cases he : eLast with
    | false =>
        rw [he] at heLast_eq hpref'
        have heLastV : (tr ⟨tLast, by omega⟩).2.val = 0 := congrArg Fin.val heLast_eq
        have hsuf := uSubtrace_shift htr (N := N) (s := 0) (by omega) htLast_le le_rfl
          (fun t ht2 ht1 => by
            by_cases heq : t = tLast
            · subst heq
              rw [uSym_zero _ (by dsimp only; rw [heLastV]), uSym_zero _ heLastV]
            · have hi := hsuffix_int t (by omega) (by omega)
              rw [uSym_interior _ (by dsimp; omega) (by dsimp; omega),
                  uSym_interior _ hi.1 hi.2])
        have hfinS : (⟨(tr ⟨tLast, by omega⟩).2.val + 0,
            by have := (tr ⟨tLast, by omega⟩).2.isLt; omega⟩ : Fin (N + 2)) = endPos N false := by
          apply Fin.ext; dsimp only; rw [heLastV]; rfl
        have hT1 : (tr ⟨T, by omega⟩).1 = qEnd := congrArg Prod.fst hT
        rw [hfinS, hT1] at hsuf
        exact ⟨_, hpref'.trans hsuf⟩
    | true =>
        rw [he] at heLast_eq hpref'
        have heLastV : (tr ⟨tLast, by omega⟩).2.val = n + 1 := congrArg Fin.val heLast_eq
        have hsuf := uSubtrace_shift htr (N := N) (s := n.factorial) (by omega) htLast_le le_rfl
          (fun t ht2 ht1 => by
            by_cases heq : t = tLast
            · subst heq
              rw [uSym_last _ (by dsimp only; rw [heLastV]; dsimp only [N]; omega),
                  uSym_last _ heLastV]
            · have hi := hsuffix_int t (by omega) (by omega)
              rw [uSym_interior _ (by dsimp; omega) (by dsimp; omega),
                  uSym_interior _ hi.1 hi.2])
        have hfinStart : (⟨(tr ⟨tLast, by omega⟩).2.val + n.factorial,
            by have := (tr ⟨tLast, by omega⟩).2.isLt; omega⟩ : Fin (N + 2)) = endPos N true := by
          apply Fin.ext; dsimp only [endPos]; rw [heLastV]; dsimp only [N]; omega
        have hT1 : (tr ⟨T, by omega⟩).1 = qEnd := congrArg Prod.fst hT
        rw [hfinStart, hT1] at hsuf
        exact ⟨_, hpref'.trans hsuf⟩
  rcases hFinal with ⟨h₂, hR2⟩
  refine ⟨qEnd, ⟨h₂.val, by omega⟩, ?_, hqAcc⟩
  rw [reach_iff_uReach]
  have hlenEq : w₂.length = N := hlen
  have hcast : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂) (hA : Fin (m₁ + 2)),
      uReach A m₁ (A.start, ⟨0, by omega⟩) (qEnd, hA) →
      uReach A m₂ (A.start, ⟨0, by omega⟩) (qEnd, ⟨hA.val, by omega⟩) := by
    intro m₁ m₂ he hA hr; subst he; exact hr
  exact hcast N w₂.length hlenEq.symm h₂ hR2

/-- Every classical `2NFA` recognizing `L_m = {1^ℓ : ℓ < M}` has at least `M - 1` states. -/
theorem theorem1_lower_bound {Q : Type} [Fintype Q] (m : ℕ) (hm : 1 ≤ m)
    (A : Classical2FA Q Unit) (hL : ∀ w, A.Accepts w ↔ unaryLang m w) :
    primorial m - 1 ≤ Fintype.card Q := by
  by_contra hlt
  push Not at hlt
  set n := primorial m - 1
  have hM2 : 2 ≤ primorial m := two_le_primorial hm
  have hn1 : 1 ≤ n := by omega
  have hacc_n : A.Accepts (List.replicate n ()) := by
    rw [hL, unaryLang, List.length_replicate]
    omega
  have hacc_big := unary_2nfa_pumping A
    (w₁ := List.replicate n ()) (w₂ := List.replicate (n + n.factorial) ())
    (by simpa using hlt) (by simp) hacc_n
  rw [hL, unaryLang, List.length_replicate] at hacc_big
  have hf1 : 1 ≤ n.factorial := Nat.factorial_pos n
  omega

/-- **Geffert–Ištoňová (2009) Theorem 1 (Exponential Unary Separation):**
For every `m ≥ 1`, `L_m = {1^ℓ : ℓ < M}` (`M = ∏_{i < m} p_i`) is accepted by an explicit
deterministic `pebble-2DFA` with `2 + ∑_{i < m} p_i ≤ 2 + 2 * m^2 * (Nat.log 2 (m + 2) + 4)`
states, whereas every classical `2NFA` accepting `L_m` requires at least `M - 1 ≥ m!` states
(and `≥ 2 ^ ((m / 2) * Nat.log 2 (m / 2))` for `m ≥ 2`). -/
theorem theorem1_exponential_unary_separation (m : ℕ) (hm : 1 ≤ m) :
    (unaryPebbleAut m hm).IsDet ∧
    (∀ w, (unaryPebbleAut m hm).Accepts w ↔ unaryLang m w) ∧
    Fintype.card (UnaryState m) = 2 + primeSum m ∧
    Fintype.card (UnaryState m) ≤ 2 + 2 * m * m * (Nat.log 2 (m + 2) + 4) ∧
    (∀ (Q : Type) [Fintype Q] (A : Classical2FA Q Unit),
      (∀ w, A.Accepts w ↔ unaryLang m w) →
        primorial m - 1 ≤ Fintype.card Q ∧ m.factorial ≤ Fintype.card Q) ∧
    (2 ≤ m → 2 ^ ((m / 2) * Nat.log 2 (m / 2)) ≤ primorial m - 1) := by
  refine ⟨unaryPebbleAut_isDet m hm, unaryPebbleAut_accepts_iff m hm, card_unaryState m, ?_, ?_, ?_⟩
  · rw [card_unaryState]; exact two_add_primeSum_le m
  · intro Q _ A hA
    have hlb := theorem1_lower_bound m hm A hA
    exact ⟨hlb, (factorial_le_primorial_sub_one hm).trans hlb⟩
  · intro hm2
    exact two_pow_log_le_primorial_sub_one hm2

end PNP.GI09PebbleUnaryLowerBound
