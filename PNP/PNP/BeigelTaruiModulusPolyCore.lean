/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.WilliamsACC0Bridge

/-!
# Beigel–Tarui (1994) Modulus-Amplifying Polynomials, Multilinear Algebra, and Probabilistic Gates

This module lays the algebraic and probabilistic foundations for the Beigel–Tarui simulation
of `ACC⁰[m]` by `SYM⁺` circuits (Richard Beigel and Jun Tarui, *"On `ACC`"*, *Computational
Complexity* 4(4):350–366, 1994, `doi:10.1007/bf01263423`):

1. **Exact Degree-`2k - 1` Modulus-Amplifying Polynomials (`beigelTaruiPoly`):**
   - Defines `beigelTaruiPoly k ∈ ℤ[X]` via the explicit Hermite / negative-binomial formula
     `P_k(X) = X^k ∑_{j=0}^{k-1} C(k + j - 1, j) (1 - X)^j`.
   - Proves exact equality in `ℤ[X]` with both the binomial tail form
     `∑_{r=k}^{2k-1} C(2k - 1, r) X^r (1 - X)^{2k - 1 - r}` and the dual form
     `1 - (1 - X)^k ∑_{j=0}^{k-1} C(k + j - 1, j) X^j`.
   - Deduces direct polynomial divisibilities `X^k ∣ P_k(X)` and `(1 - X)^k ∣ (1 - P_k(X))` in
     `ℤ[X]`, yielding unconditional modulus amplification from `m` to `m^k` for every integer
     `m ≥ 2` and every `k ≥ 1`.
   - Proves the exact degree `natDegree (beigelTaruiPoly k) = 2 * k - 1` (improving Toda's
     iterated cubic degree to strictly linear degree in `k`) and the explicit `L₁` integer
     coefficient norm bound `polyL1Norm (beigelTaruiPoly k) ≤ 2 ^ (3 * k - 3)`.

2. **Canonical Multilinear Integer Polynomials (`MLPoly n`) on `{0, 1}^n`:**
   - Represents multilinear polynomials as maps `Finset (Fin n) → ℤ`, automatically combining
     like terms and enforcing `x_i² = x_i` via set union `S₁ ∪ S₂`.
   - Proves evaluation homomorphisms, degree bounds, support cardinality bounds
     `≤ ∑_{j=0}^d C(n, j) ≤ (n + 1)^d`, univariate composition, modular coefficient reduction,
     multilinear substitution, and elementary symmetric polynomials `elemSymPoly`.

3. **Probabilistic Low-Degree `ℤ`-Polynomials for `OR` and `AND` Gates:**
   - Formalizes `probOrPoly` and `probAndPoly` over any prime modulus `p` (in particular `p = 2`
     for general composite moduli, and `p` matching `m = p^e` for prime powers) via `ℓ`
     independent random linear combinations over `ZMod p`.
   - Proves exact degree `≤ ℓ * (p - 1) * d`, zero one-sided error on all-`false` (`OR`) or
     all-`true` (`AND`), and exact error rate `1 / p^ℓ` via finite counting over
     `Fin ℓ → Fin w → ZMod p`.
-/

namespace PNP.BeigelTarui

open Finset Polynomial

/-! ## Section 1: Beigel–Tarui Degree-`2k - 1` Modulus-Amplifying Polynomials -/

/-- Two-parameter negative-binomial polynomial `x^a ∑_{j=0}^{b-1} C(a + j - 1, j) y^j` in a
commutative ring. Used to establish all three equivalent forms of the Beigel–Tarui polynomial. -/
def negBinomPoly {R : Type*} [CommRing R] (x y : R) (a b : ℕ) : R :=
  x ^ a * ∑ j ∈ range b, (Nat.choose (a + j - 1) j : R) * y ^ j

/-- Two-parameter binomial tail sum `∑_{r=a}^{a+b-1} C(a + b - 1, r) x^r y^{a+b-1-r}` in a
commutative ring. -/
def binomTailPoly {R : Type*} [CommRing R] (x y : R) (a b : ℕ) : R :=
  ∑ r ∈ Ico a (a + b), (Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - 1 - r)

/-- Pascal-identity step showing that advancing `b` by `1` in `binomTailPoly x y a b` (when
`x + y = 1` and `1 ≤ a`) adds exactly `C(a + b - 1, b) x^a y^b`. -/
private theorem binomTailPoly_succ {R : Type*} [CommRing R] {x y : R} (hxy : x + y = 1)
    {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (hb : 1 ≤ b) :
    binomTailPoly x y a (b + 1) =
      binomTailPoly x y a b + (Nat.choose (a + b - 1) b : R) * x ^ a * y ^ b := by
  unfold binomTailPoly
  have h1 : a + b - 1 + 1 = a + b := by omega
  have h2 : a + (b + 1) - 1 = a + b := by omega
  rw [h2]
  -- Multiply `binomTailPoly x y a b` by `1 = x + y` and split into `x`-shifted and `y`-shifted sums.
  have hmul :
      ∑ r ∈ Ico a (a + b), (Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - 1 - r) =
      ∑ r ∈ Ico a (a + b), (Nat.choose (a + b - 1) r : R) * x ^ (r + 1) * y ^ (a + b - 1 - r) +
      ∑ r ∈ Ico a (a + b), (Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - r) := by
    calc
      ∑ r ∈ Ico a (a + b), (Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - 1 - r)
          = (x + y) * ∑ r ∈ Ico a (a + b),
              (Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - 1 - r) := by
            rw [hxy, one_mul]
      _ = ∑ r ∈ Ico a (a + b),
            (x + y) * ((Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - 1 - r)) := by
            rw [mul_sum]
      _ = ∑ r ∈ Ico a (a + b),
            ((Nat.choose (a + b - 1) r : R) * x ^ (r + 1) * y ^ (a + b - 1 - r) +
             (Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - r)) := by
            refine sum_congr rfl fun r hr => ?_
            have hrlt : r < a + b := (mem_Ico.mp hr).2
            have hexp : a + b - r = (a + b - 1 - r) + 1 := by omega
            rw [hexp, pow_succ, pow_succ]
            ring
      _ = _ := sum_add_distrib
  -- Reindex the first sum from `r ∈ Ico a (a + b)` to `s = r + 1 ∈ Ico (a + 1) (a + b + 1)`.
  have hshift :
      ∑ r ∈ Ico a (a + b), (Nat.choose (a + b - 1) r : R) * x ^ (r + 1) * y ^ (a + b - 1 - r) =
      ∑ s ∈ Ico (a + 1) (a + b + 1),
        (Nat.choose (a + b - 1) (s - 1) : R) * x ^ s * y ^ (a + b - s) := by
    refine sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_Ico] at hr ⊢
      omega
    · intro r₁ _ r₂ _ h
      dsimp only at h
      omega
    · intro s hs
      simp only [mem_coe, mem_Ico] at hs
      refine ⟨s - 1, ?_, ?_⟩
      · simp only [mem_coe, mem_Ico]; omega
      · dsimp only; omega
    · intro r hr
      simp only [mem_Ico] at hr
      have hsub : a + b - (r + 1) = a + b - 1 - r := by omega
      rw [Nat.add_sub_cancel, hsub]
  -- Pull out the top term `s = a + b` from `hshift` and the bottom term `r = a` from the second sum.
  have htop :
      ∑ s ∈ Ico (a + 1) (a + b + 1),
        (Nat.choose (a + b - 1) (s - 1) : R) * x ^ s * y ^ (a + b - s) =
      (∑ s ∈ Ico (a + 1) (a + b),
        (Nat.choose (a + b - 1) (s - 1) : R) * x ^ s * y ^ (a + b - s)) +
        x ^ (a + b) := by
    rw [sum_Ico_succ_top (by omega)]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul]
  have hbot :
      ∑ r ∈ Ico a (a + b), (Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - r) =
      (Nat.choose (a + b - 1) a : R) * x ^ a * y ^ b +
      ∑ r ∈ Ico (a + 1) (a + b), (Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - r) := by
    rw [sum_eq_sum_Ico_succ_bot (by omega)]
    have hsub : a + b - a = b := by omega
    rw [hsub]
  -- Split the LHS `Ico a (a + (b + 1))` into `r = a`, middle `Ico (a + 1) (a + b)`, and `r = a + b`.
  have hlhs :
      ∑ r ∈ Ico a (a + (b + 1)), (Nat.choose (a + b) r : R) * x ^ r * y ^ (a + b - r) =
      (Nat.choose (a + b) a : R) * x ^ a * y ^ b +
      (∑ r ∈ Ico (a + 1) (a + b), (Nat.choose (a + b) r : R) * x ^ r * y ^ (a + b - r)) +
      x ^ (a + b) := by
    have hstep1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [hstep1, sum_Ico_succ_top (by omega), sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul,
      show a + b - a = b by omega]
  -- Combine middle sums via Pascal's identity `C(a + b - 1, r - 1) + C(a + b - 1, r) = C(a + b, r)`.
  have hmid :
      (∑ r ∈ Ico (a + 1) (a + b),
        (Nat.choose (a + b - 1) (r - 1) : R) * x ^ r * y ^ (a + b - r)) +
      (∑ r ∈ Ico (a + 1) (a + b),
        (Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - r)) =
      ∑ r ∈ Ico (a + 1) (a + b), (Nat.choose (a + b) r : R) * x ^ r * y ^ (a + b - r) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := by simp only [mem_Ico] at hr; omega
    have hpas : Nat.choose (a + b) r = Nat.choose (a + b - 1) (r - 1) + Nat.choose (a + b - 1) r := by
      conv_lhs => rw [← h1, show r = (r - 1) + 1 by omega]
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, show r - 1 + 1 = r by omega]
    rw [hpas, Nat.cast_add]
    ring
  -- Boundary Pascal identity: `C(a + b, a) = C(a + b - 1, a) + C(a + b - 1, b)`.
  have hboundary :
      Nat.choose (a + b) a = Nat.choose (a + b - 1) a + Nat.choose (a + b - 1) b := by
    have hpas : Nat.choose (a + b) a =
        Nat.choose (a + b - 1) (a - 1) + Nat.choose (a + b - 1) a := by
      conv_lhs => rw [← h1, show a = (a - 1) + 1 by omega]
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, show a - 1 + 1 = a by omega]
    have hsym : Nat.choose (a + b - 1) (a - 1) = Nat.choose (a + b - 1) b := by
      rw [← Nat.choose_symm (show b ≤ a + b - 1 by omega)]
      congr 1; omega
    rw [hpas, hsym, Nat.add_comm]
  rw [hlhs, hmul, hshift, htop, hbot, hboundary, Nat.cast_add]
  have hrearr :
      ((∑ s ∈ Ico (a + 1) (a + b),
          (Nat.choose (a + b - 1) (s - 1) : R) * x ^ s * y ^ (a + b - s)) + x ^ (a + b)) +
        ((Nat.choose (a + b - 1) a : R) * x ^ a * y ^ b +
          ∑ r ∈ Ico (a + 1) (a + b),
            (Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - r)) +
        (Nat.choose (a + b - 1) b : R) * x ^ a * y ^ b =
      ((Nat.choose (a + b - 1) a : R) + (Nat.choose (a + b - 1) b : R)) * x ^ a * y ^ b +
      ((∑ s ∈ Ico (a + 1) (a + b),
          (Nat.choose (a + b - 1) (s - 1) : R) * x ^ s * y ^ (a + b - s)) +
        ∑ r ∈ Ico (a + 1) (a + b),
          (Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - r)) +
      x ^ (a + b) := by ring
  rw [hrearr, hmid]

/-- Exact algebraic identity `negBinomPoly x y a b = binomTailPoly x y a b` whenever `x + y = 1`,
`1 ≤ a`, and `1 ≤ b`. -/
theorem negBinomPoly_eq_binomTailPoly {R : Type*} [CommRing R] {x y : R} (hxy : x + y = 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    negBinomPoly x y a b = binomTailPoly x y a b := by
  induction b with
  | zero => omega
  | succ b ih =>
      cases b with
      | zero =>
          unfold negBinomPoly binomTailPoly
          have hico : Ico a (a + 1) = {a} := Nat.Ico_succ_singleton a
          rw [hico, sum_singleton, range_one, sum_singleton]
          simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.choose_zero_right, pow_zero, mul_one,
            Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul]
      | succ b' =>
          have hb' : 1 ≤ b' + 1 := Nat.succ_pos b'
          rw [binomTailPoly_succ hxy ha (b' + 1) hb', ← ih hb']
          unfold negBinomPoly
          rw [sum_range_succ, mul_add]
          ring

/-- Complementary binomial tail identity: for `x + y = 1` and `1 ≤ a, 1 ≤ b`,
`binomTailPoly x y a b + binomTailPoly y x b a = 1`. -/
theorem binomTailPoly_add_symm {R : Type*} [CommRing R] {x y : R} (hxy : x + y = 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    binomTailPoly x y a b + binomTailPoly y x b a = 1 := by
  unfold binomTailPoly
  have hrev :
      ∑ r ∈ Ico b (b + a), (Nat.choose (b + a - 1) r : R) * y ^ r * x ^ (b + a - 1 - r) =
      ∑ s ∈ range a, (Nat.choose (a + b - 1) s : R) * x ^ s * y ^ (a + b - 1 - s) := by
    refine sum_nbij (fun r => a + b - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_Ico, mem_range] at hr ⊢
      omega
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [mem_coe, mem_Ico] at hr₁ hr₂
      dsimp only at h
      omega
    · intro s hs
      simp only [mem_coe, mem_range] at hs
      refine ⟨a + b - 1 - s, ?_, ?_⟩
      · simp only [mem_coe, mem_Ico]; omega
      · dsimp only; omega
    · intro r hr
      simp only [mem_Ico] at hr
      have hcomm : b + a - 1 = a + b - 1 := by omega
      have hrle : r ≤ a + b - 1 := by omega
      have hback : a + b - 1 - (a + b - 1 - r) = r := by omega
      rw [hcomm, ← Nat.choose_symm hrle, hback]
      ring
  rw [hrev, add_comm]
  have hpart :
      ∑ s ∈ range a, (Nat.choose (a + b - 1) s : R) * x ^ s * y ^ (a + b - 1 - s) +
      ∑ r ∈ Ico a (a + b), (Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - 1 - r) =
      ∑ r ∈ range (a + b), (Nat.choose (a + b - 1) r : R) * x ^ r * y ^ (a + b - 1 - r) :=
    sum_range_add_sum_Ico _ (by omega)
  rw [hpart]
  have hpow : (x + y) ^ (a + b - 1) =
      ∑ r ∈ range (a + b), x ^ r * y ^ (a + b - 1 - r) * (Nat.choose (a + b - 1) r : R) := by
    rw [add_pow]
    have hsucc : a + b - 1 + 1 = a + b := by omega
    rw [hsucc]
  rw [hxy, one_pow] at hpow
  rw [hpow]
  refine sum_congr rfl fun r _ => ?_
  ring

/-- **Beigel–Tarui (1994) Modulus-Amplifying Polynomial `P_k(X) ∈ ℤ[X]`** of exact degree `2k - 1`:
`P_k(X) = X^k ∑_{j=0}^{k-1} C(k + j - 1, j) (1 - X)^j`. -/
noncomputable def beigelTaruiPoly (k : ℕ) : Polynomial ℤ :=
  negBinomPoly Polynomial.X (1 - Polynomial.X) k k

/-- Equivalence of `beigelTaruiPoly k` with the binomial tail form
`∑_{r=k}^{2k-1} C(2k - 1, r) X^r (1 - X)^{2k - 1 - r}` for `k ≥ 1`. -/
theorem beigelTaruiPoly_eq_binomial_tail {k : ℕ} (hk : 1 ≤ k) :
    beigelTaruiPoly k =
      ∑ r ∈ Ico k (2 * k),
        (Nat.choose (2 * k - 1) r : Polynomial ℤ) *
          Polynomial.X ^ r * (1 - Polynomial.X) ^ (2 * k - 1 - r) := by
  unfold beigelTaruiPoly
  rw [negBinomPoly_eq_binomTailPoly (by ring) hk hk]
  unfold binomTailPoly
  have h2k : k + k = 2 * k := by omega
  rw [h2k]

/-- Dual Hermite identity in `ℤ[X]`:
`P_k(X) = 1 - (1 - X)^k ∑_{j=0}^{k-1} C(k + j - 1, j) X^j` for `k ≥ 1`. -/
theorem beigelTaruiPoly_eq_one_sub {k : ℕ} (hk : 1 ≤ k) :
    beigelTaruiPoly k =
      1 - (1 - Polynomial.X) ^ k *
        ∑ j ∈ range k, (Nat.choose (k + j - 1) j : Polynomial ℤ) * Polynomial.X ^ j := by
  have hsum :
      beigelTaruiPoly k + negBinomPoly (1 - Polynomial.X) Polynomial.X k k = 1 := by
    unfold beigelTaruiPoly
    rw [negBinomPoly_eq_binomTailPoly (by ring) hk hk,
      negBinomPoly_eq_binomTailPoly (by ring) hk hk]
    exact binomTailPoly_add_symm (by ring) hk hk
  unfold negBinomPoly at hsum
  exact eq_sub_of_add_eq hsum

/-- Direct polynomial divisibility in `ℤ[X]`: `X^k ∣ P_k(X)`. -/
theorem X_pow_dvd_beigelTaruiPoly (k : ℕ) :
    Polynomial.X ^ k ∣ beigelTaruiPoly k :=
  ⟨∑ j ∈ range k, (Nat.choose (k + j - 1) j : Polynomial ℤ) * (1 - Polynomial.X) ^ j, rfl⟩

/-- Direct polynomial divisibility in `ℤ[X]`: `(1 - X)^k ∣ (1 - P_k(X))` for `k ≥ 1`. -/
theorem one_sub_X_pow_dvd_one_sub_beigelTaruiPoly {k : ℕ} (hk : 1 ≤ k) :
    (1 - Polynomial.X) ^ k ∣ (1 - beigelTaruiPoly k) := by
  refine ⟨∑ j ∈ range k, (Nat.choose (k + j - 1) j : Polynomial ℤ) * Polynomial.X ^ j, ?_⟩
  rw [beigelTaruiPoly_eq_one_sub hk]
  ring

/-- Unconditional zero-modulus amplification for `beigelTaruiPoly`:
for every `k : ℕ` and integers `m, x`, `m ∣ x → m^k ∣ P_k(x)`. -/
theorem beigelTaruiPoly_eval_mod_zero (k : ℕ) (m x : ℤ) (h : m ∣ x) :
    m ^ k ∣ (beigelTaruiPoly k).eval x := by
  obtain ⟨q, hq⟩ := X_pow_dvd_beigelTaruiPoly k
  have hev : (beigelTaruiPoly k).eval x = x ^ k * q.eval x := by
    rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hev]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h k) _

/-- Unconditional one-modulus amplification for `beigelTaruiPoly`:
for every `k ≥ 1` and integers `m, x`, `m ∣ (x - 1) → m^k ∣ (P_k(x) - 1)`. -/
theorem beigelTaruiPoly_eval_mod_one {k : ℕ} (hk : 1 ≤ k) (m x : ℤ) (h : m ∣ (x - 1)) :
    m ^ k ∣ ((beigelTaruiPoly k).eval x - 1) := by
  obtain ⟨q, hq⟩ := one_sub_X_pow_dvd_one_sub_beigelTaruiPoly hk
  have hev : 1 - (beigelTaruiPoly k).eval x = (1 - x) ^ k * q.eval x := by
    have h1 := congrArg (Polynomial.eval x) hq
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X] at h1
    exact h1
  have hneg : m ∣ (1 - x) := by
    have := dvd_neg.mpr h
    rwa [show -(x - 1) = 1 - x by ring] at this
  have hdvd : m ^ k ∣ (1 - (beigelTaruiPoly k).eval x) := by
    rw [hev]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hneg k) _
  have := dvd_neg.mpr hdvd
  rwa [show -(1 - (beigelTaruiPoly k).eval x) = (beigelTaruiPoly k).eval x - 1 by ring] at this

/-- Congruence form of zero-amplification: `x ≡ 0 [ZMOD m] → P_k(x) ≡ 0 [ZMOD m^k]`. -/
theorem beigelTaruiPoly_modEq_zero (k : ℕ) (m : ℕ) (x : ℤ)
    (h : x ≡ 0 [ZMOD (m : ℤ)]) :
    (beigelTaruiPoly k).eval x ≡ 0 [ZMOD ((m ^ k : ℕ) : ℤ)] := by
  rw [Int.modEq_zero_iff_dvd] at h ⊢
  rw [Nat.cast_pow]
  exact beigelTaruiPoly_eval_mod_zero k (m : ℤ) x h

/-- Congruence form of one-amplification: `x ≡ 1 [ZMOD m] → P_k(x) ≡ 1 [ZMOD m^k]` for `k ≥ 1`. -/
theorem beigelTaruiPoly_modEq_one {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (x : ℤ)
    (h : x ≡ 1 [ZMOD (m : ℤ)]) :
    (beigelTaruiPoly k).eval x ≡ 1 [ZMOD ((m ^ k : ℕ) : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  rw [Nat.cast_pow]
  have h' : (m : ℤ) ∣ (x - 1) := by
    have := dvd_neg.mpr h
    rwa [show -(1 - x) = x - 1 by ring] at this
  have hres := beigelTaruiPoly_eval_mod_one hk (m : ℤ) x h'
  have := dvd_neg.mpr hres
  rwa [show -((beigelTaruiPoly k).eval x - 1) = 1 - (beigelTaruiPoly k).eval x by ring] at this

/-- Evaluating `beigelTaruiPoly k` at `0` yields `0` for `k ≥ 1`. -/
theorem beigelTaruiPoly_eval_zero {k : ℕ} (hk : 1 ≤ k) :
    (beigelTaruiPoly k).eval 0 = 0 := by
  unfold beigelTaruiPoly negBinomPoly
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), zero_mul]

/-- Evaluating `beigelTaruiPoly k` at `1` yields `1` for `k ≥ 1`. -/
theorem beigelTaruiPoly_eval_one {k : ℕ} (hk : 1 ≤ k) :
    (beigelTaruiPoly k).eval 1 = 1 := by
  rw [beigelTaruiPoly_eq_one_sub hk, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self,
    zero_pow (by omega), zero_mul, sub_zero]

/-- Concrete check: `beigelTaruiPoly 1 = X` (degree `1`). -/
theorem beigelTaruiPoly_one : beigelTaruiPoly 1 = Polynomial.X := by
  unfold beigelTaruiPoly negBinomPoly
  simp

/-- Concrete check: `beigelTaruiPoly 2 = 3 * X^2 - 2 * X^3` (Toda's cubic polynomial). -/
theorem beigelTaruiPoly_two :
    beigelTaruiPoly 2 = 3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 := by
  unfold beigelTaruiPoly negBinomPoly
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  ring

/-- Upper degree bound: `natDegree (beigelTaruiPoly k) ≤ 2 * k - 1` for `k ≥ 1`. -/
theorem beigelTaruiPoly_natDegree_le {k : ℕ} (hk : 1 ≤ k) :
    (beigelTaruiPoly k).natDegree ≤ 2 * k - 1 := by
  unfold beigelTaruiPoly negBinomPoly
  have hsum :
      (∑ j ∈ range k, (Nat.choose (k + j - 1) j : Polynomial ℤ) * (1 - Polynomial.X) ^ j).natDegree
        ≤ k - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj => ?_⟩
    have hjlt : j < k := mem_range.mp hj
    have h1x : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
      have hsub : (1 - Polynomial.X : Polynomial ℤ) = (-1 : Polynomial ℤ) * Polynomial.X + 1 := by
        ring
      rw [hsub]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
    calc
      ((Nat.choose (k + j - 1) j : Polynomial ℤ) * (1 - Polynomial.X) ^ j).natDegree
          ≤ (Nat.choose (k + j - 1) j : Polynomial ℤ).natDegree +
              ((1 - Polynomial.X : Polynomial ℤ) ^ j).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + j * (1 - Polynomial.X : Polynomial ℤ).natDegree := by
            gcongr
            · simp
            · exact Polynomial.natDegree_pow_le
      _ ≤ j := by
            have := Nat.mul_le_mul_left j h1x
            omega
      _ ≤ k - 1 := by omega
  calc
    (Polynomial.X ^ k *
        ∑ j ∈ range k, (Nat.choose (k + j - 1) j : Polynomial ℤ) * (1 - Polynomial.X) ^ j).natDegree
        ≤ (Polynomial.X ^ k : Polynomial ℤ).natDegree +
          (∑ j ∈ range k,
            (Nat.choose (k + j - 1) j : Polynomial ℤ) * (1 - Polynomial.X) ^ j).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ k + (k - 1) := by
          rw [Polynomial.natDegree_X_pow]
          exact Nat.add_le_add_left hsum k
    _ = 2 * k - 1 := by omega

/-- Top coefficient of `(1 - X) ^ j` at degree `j` is `(-1) ^ j`. -/
private theorem coeff_one_sub_X_pow_self (j : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ j).coeff j = (-1 : ℤ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hdeg : ((1 - Polynomial.X : Polynomial ℤ) ^ j).natDegree ≤ j := by
        have h1x : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
          have hsub : (1 - Polynomial.X : Polynomial ℤ) = (-1 : Polynomial ℤ) * Polynomial.X + 1 :=
            by ring
          rw [hsub]
          exact (Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
        exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j h1x)
      rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : ((1 - Polynomial.X : Polynomial ℤ) ^ j).natDegree < j + 1),
        Polynomial.coeff_mul_X, ih, pow_succ]
      ring

/-- Exact leading coefficient of `beigelTaruiPoly k` at degree `2 * k - 1`:
`coeff (2 * k - 1) (P_k) = (-1)^(k - 1) * C(2k - 2, k - 1) ≠ 0`. -/
theorem beigelTaruiPoly_coeff_top {k : ℕ} (hk : 1 ≤ k) :
    (beigelTaruiPoly k).coeff (2 * k - 1) =
      (-1 : ℤ) ^ (k - 1) * (Nat.choose (2 * k - 2) (k - 1) : ℤ) := by
  unfold beigelTaruiPoly negBinomPoly
  have hidx : 2 * k - 1 = k + (k - 1) := by omega
  rw [hidx, Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right k (k - 1)),
    Nat.add_sub_cancel_left, Polynomial.finsetSum_coeff]
  have hsplit :
      ∑ j ∈ range k,
        (((Nat.choose (k + j - 1) j : Polynomial ℤ) * (1 - Polynomial.X) ^ j).coeff (k - 1)) =
      (∑ j ∈ range (k - 1),
        (((Nat.choose (k + j - 1) j : Polynomial ℤ) * (1 - Polynomial.X) ^ j).coeff (k - 1))) +
        (((Nat.choose (k + (k - 1) - 1) (k - 1) : Polynomial ℤ) *
          (1 - Polynomial.X) ^ (k - 1)).coeff (k - 1)) := by
    have hrange : range k = range ((k - 1) + 1) := by congr 1; omega
    rw [hrange, Finset.sum_range_succ]
  rw [hsplit]
  have hprev :
      ∑ j ∈ range (k - 1),
        (((Nat.choose (k + j - 1) j : Polynomial ℤ) * (1 - Polynomial.X) ^ j).coeff (k - 1)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j < k - 1 := mem_range.mp hj
    have hdeg : ((Nat.choose (k + j - 1) j : Polynomial ℤ) * (1 - Polynomial.X) ^ j).natDegree ≤ j := by
      have h1x : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
        have hsub : (1 - Polynomial.X : Polynomial ℤ) = (-1 : Polynomial ℤ) * Polynomial.X + 1 :=
          by ring
        rw [hsub]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
      calc
        ((Nat.choose (k + j - 1) j : Polynomial ℤ) * (1 - Polynomial.X) ^ j).natDegree
            ≤ 0 + j * (1 - Polynomial.X : Polynomial ℤ).natDegree :=
              Polynomial.natDegree_mul_le.trans (Nat.add_le_add (by simp) Polynomial.natDegree_pow_le)
        _ ≤ j := by have := Nat.mul_le_mul_left j h1x; omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hjlt)
  rw [hprev, zero_add, Polynomial.coeff_natCast_mul, coeff_one_sub_X_pow_self (k - 1)]
  have h2k2 : k + (k - 1) - 1 = 2 * k - 2 := by omega
  rw [h2k2]
  ring

/-- Exact degree of `beigelTaruiPoly k`: `natDegree (beigelTaruiPoly k) = 2 * k - 1` for every
`k ≥ 1`, improving Toda's iterated cubic degree to strictly linear degree. -/
theorem beigelTaruiPoly_natDegree_eq {k : ℕ} (hk : 1 ≤ k) :
    (beigelTaruiPoly k).natDegree = 2 * k - 1 := by
  apply le_antisymm (beigelTaruiPoly_natDegree_le hk)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [beigelTaruiPoly_coeff_top hk]
  have hpos : 0 < Nat.choose (2 * k - 2) (k - 1) := Nat.choose_pos (by omega)
  have hne1 : (-1 : ℤ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hne2 : (Nat.choose (2 * k - 2) (k - 1) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  exact mul_ne_zero hne1 hne2

/-- Comparison against Toda's iterated cubic bound: `2 * k - 1 ≤ 3 ^ k` for all `k ≥ 1`
(and strictly smaller for every `k ≥ 2`). -/
theorem beigelTaruiPoly_deg_le_toda {k : ℕ} (hk : 1 ≤ k) :
    (beigelTaruiPoly k).natDegree ≤ 3 ^ k ∧ (2 ≤ k → (beigelTaruiPoly k).natDegree < 3 ^ k) := by
  rw [beigelTaruiPoly_natDegree_eq hk]
  have haux : ∀ m : ℕ, 2 * m + 1 ≤ 3 ^ (m + 1) ∧ (1 ≤ m → 2 * m + 1 < 3 ^ (m + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ]
        constructor <;> omega
  obtain ⟨h1, h2⟩ := haux (k - 1)
  have hk1 : k - 1 + 1 = k := by omega
  have h2k : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  rw [hk1, h2k] at h1 h2
  exact ⟨h1, fun hk2 => h2 (by omega)⟩

/-- Integer `L₁` coefficient norm `‖p‖₁ = ∑_i |coeff_i(p)|` of a univariate integer polynomial. -/
def polyL1Norm (p : Polynomial ℤ) : ℕ :=
  ∑ i ∈ p.support, (p.coeff i).natAbs

/-- `polyL1Norm` over any finite index superset `s ⊇ p.support`. -/
theorem polyL1Norm_eq_sum_of_subset {p : Polynomial ℤ} {s : Finset ℕ} (hs : p.support ⊆ s) :
    polyL1Norm p = ∑ i ∈ s, (p.coeff i).natAbs := by
  unfold polyL1Norm
  refine Finset.sum_subset hs fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, Int.natAbs_zero]

/-- `polyL1Norm 0 = 0`. -/
@[simp] theorem polyL1Norm_zero : polyL1Norm 0 = 0 := by
  simp [polyL1Norm]

/-- `polyL1Norm 1 = 1`. -/
@[simp] theorem polyL1Norm_one : polyL1Norm 1 = 1 := by
  rw [polyL1Norm_eq_sum_of_subset (s := {0})]
  · simp
  · intro i hi
    simp only [Polynomial.mem_support_iff] at hi
    simp only [mem_singleton]
    by_contra h
    exact hi (by simp [Polynomial.coeff_one, h])

/-- `polyL1Norm` of a natural-number constant polynomial `n` is `n`. -/
theorem polyL1Norm_natCast (n : ℕ) : polyL1Norm (n : Polynomial ℤ) = n := by
  rw [polyL1Norm_eq_sum_of_subset (s := {0})]
  · simp
  · intro i hi
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_natCast_ite] at hi
    simp only [mem_singleton]
    by_contra hne
    simp [hne] at hi

/-- `polyL1Norm X = 1`. -/
@[simp] theorem polyL1Norm_X : polyL1Norm (Polynomial.X : Polynomial ℤ) = 1 := by
  rw [polyL1Norm_eq_sum_of_subset (s := {1})]
  · simp
  · intro i hi
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_X] at hi
    simp only [mem_singleton]
    by_contra hne
    have : (1 : ℕ) ≠ i := fun h => hne h.symm
    simp [this] at hi

/-- `polyL1Norm (1 - X) = 2`. -/
theorem polyL1Norm_one_sub_X : polyL1Norm (1 - Polynomial.X : Polynomial ℤ) = 2 := by
  rw [polyL1Norm_eq_sum_of_subset (s := {0, 1})]
  · rw [sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp [Polynomial.coeff_one]
  · intro i hi
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X] at hi
    simp only [mem_insert, mem_singleton]
    by_contra hne
    push Not at hne
    have h0 : i ≠ 0 := hne.1
    have h1 : (1 : ℕ) ≠ i := fun h => hne.2 h.symm
    simp [h0, h1] at hi

/-- Triangle inequality for `polyL1Norm`: `‖p + q‖₁ ≤ ‖p‖₁ + ‖q‖₁`. -/
theorem polyL1Norm_add_le (p q : Polynomial ℤ) :
    polyL1Norm (p + q) ≤ polyL1Norm p + polyL1Norm q := by
  let s := p.support ∪ q.support
  have hsub : (p + q).support ⊆ s := Polynomial.support_add
  rw [polyL1Norm_eq_sum_of_subset hsub,
    polyL1Norm_eq_sum_of_subset Finset.subset_union_left,
    polyL1Norm_eq_sum_of_subset Finset.subset_union_right, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact Int.natAbs_add_le _ _

/-- Finite-sum triangle inequality for `polyL1Norm`. -/
theorem polyL1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    polyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (polyL1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Submultiplicativity of `polyL1Norm`: `‖p * q‖₁ ≤ ‖p‖₁ * ‖q‖₁`. -/
theorem polyL1Norm_mul_le (p q : Polynomial ℤ) :
    polyL1Norm (p * q) ≤ polyL1Norm p * polyL1Norm q := by
  let N := p.natDegree + q.natDegree + 1
  have hsupp : (p * q).support ⊆ range N := by
    intro k hk
    rw [mem_range]
    have hle : k ≤ (p * q).natDegree := Polynomial.le_natDegree_of_mem_supp k hk
    have hdeg := Polynomial.natDegree_mul_le (p := p) (q := q)
    omega
  rw [polyL1Norm_eq_sum_of_subset hsupp]
  have hterm : ∀ k ∈ range N,
      ((p * q).coeff k).natAbs ≤
        ∑ x ∈ Finset.antidiagonal k, (p.coeff x.1).natAbs * (q.coeff x.2).natAbs := by
    intro k _
    rw [Polynomial.coeff_mul]
    calc
      (∑ x ∈ Finset.antidiagonal k, p.coeff x.1 * q.coeff x.2).natAbs
          ≤ ∑ x ∈ Finset.antidiagonal k, (p.coeff x.1 * q.coeff x.2).natAbs := by
            classical
            induction Finset.antidiagonal k using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
                rw [sum_insert ha, sum_insert ha]
                exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      _ = ∑ x ∈ Finset.antidiagonal k, (p.coeff x.1).natAbs * (q.coeff x.2).natAbs := by
            refine sum_congr rfl fun x _ => Int.natAbs_mul _ _
  calc
    ∑ k ∈ range N, ((p * q).coeff k).natAbs
        ≤ ∑ k ∈ range N,
            ∑ x ∈ Finset.antidiagonal k, (p.coeff x.1).natAbs * (q.coeff x.2).natAbs :=
          sum_le_sum hterm
    _ = ∑ x ∈ (range N).biUnion Finset.antidiagonal,
            (p.coeff x.1).natAbs * (q.coeff x.2).natAbs := by
          rw [Finset.sum_biUnion]
          intro a _ b _ hab
          show Disjoint (Finset.antidiagonal a) (Finset.antidiagonal b)
          rw [Finset.disjoint_left]
          intro x hxa hxb
          rw [Finset.mem_antidiagonal] at hxa hxb
          exact hab (hxa.symm.trans hxb)
    _ ≤ ∑ x ∈ range N ×ˢ range N, (p.coeff x.1).natAbs * (q.coeff x.2).natAbs := by
          refine Finset.sum_le_sum_of_subset ?_
          intro x hx
          simp only [mem_biUnion, mem_range, mem_antidiagonal, mem_product] at hx ⊢
          obtain ⟨k, hk, hxk⟩ := hx
          omega
    _ = (∑ i ∈ range N, (p.coeff i).natAbs) * (∑ j ∈ range N, (q.coeff j).natAbs) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
    _ = polyL1Norm p * polyL1Norm q := by
          rw [← polyL1Norm_eq_sum_of_subset (p := p) (s := range N),
              ← polyL1Norm_eq_sum_of_subset (p := q) (s := range N)]
          · intro j hj
            rw [mem_range]
            have := Polynomial.le_natDegree_of_mem_supp j hj
            omega
          · intro i hi
            rw [mem_range]
            have := Polynomial.le_natDegree_of_mem_supp i hi
            omega

/-- Power bound for `polyL1Norm`: `‖p^k‖₁ ≤ ‖p‖₁^k`. -/
theorem polyL1Norm_pow_le (p : Polynomial ℤ) (k : ℕ) :
    polyL1Norm (p ^ k) ≤ (polyL1Norm p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (polyL1Norm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

/-- Half-sum of odd-index binomial coefficients: `∑_{r=k}^{2k-1} C(2k - 1, r) = 2^(2k - 2)` for
`k ≥ 1`. -/
private theorem sum_Ico_choose_half {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ Ico k (2 * k), Nat.choose (2 * k - 1) r = 2 ^ (2 * k - 2) := by
  have hsym :
      ∑ r ∈ range k, Nat.choose (2 * k - 1) r =
      ∑ r ∈ Ico k (2 * k), Nat.choose (2 * k - 1) r := by
    refine sum_nbij (fun r => 2 * k - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_range, mem_Ico] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [mem_coe, mem_range] at hr₁ hr₂
      dsimp only at h
      omega
    · intro s hs
      simp only [mem_coe, mem_Ico] at hs
      refine ⟨2 * k - 1 - s, ?_, ?_⟩
      · simp only [mem_coe, mem_range]; omega
      · dsimp only; omega
    · intro r hr
      simp only [mem_range] at hr
      exact (Nat.choose_symm (by omega : r ≤ 2 * k - 1)).symm
  have htot :
      ∑ r ∈ range k, Nat.choose (2 * k - 1) r +
      ∑ r ∈ Ico k (2 * k), Nat.choose (2 * k - 1) r = 2 ^ (2 * k - 1) := by
    rw [sum_range_add_sum_Ico _ (by omega : k ≤ 2 * k)]
    have hrange : range (2 * k) = range ((2 * k - 1) + 1) := by congr 1; omega
    rw [hrange, Nat.sum_range_choose]
  rw [hsym] at htot
  have hpow : 2 ^ (2 * k - 1) = 2 * 2 ^ (2 * k - 2) := by
    have : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  omega

/-- **Exact Integer `L₁` Norm Bound for Beigel–Tarui's Polynomial (`beigelTaruiPoly_l1Norm_le`):**
For every `k ≥ 1`, `‖P_k‖₁ ≤ 2 ^ (3 * k - 3)` (so `‖P_k‖₁ ≤ 2 ^ (3 * k)` for all `k`). -/
theorem beigelTaruiPoly_l1Norm_le {k : ℕ} (hk : 1 ≤ k) :
    polyL1Norm (beigelTaruiPoly k) ≤ 2 ^ (3 * k - 3) := by
  rw [beigelTaruiPoly_eq_binomial_tail hk]
  calc
    polyL1Norm (∑ r ∈ Ico k (2 * k),
        (Nat.choose (2 * k - 1) r : Polynomial ℤ) *
          Polynomial.X ^ r * (1 - Polynomial.X) ^ (2 * k - 1 - r))
        ≤ ∑ r ∈ Ico k (2 * k),
            polyL1Norm ((Nat.choose (2 * k - 1) r : Polynomial ℤ) *
              Polynomial.X ^ r * (1 - Polynomial.X) ^ (2 * k - 1 - r)) :=
          polyL1Norm_sum_le _ _
    _ ≤ ∑ r ∈ Ico k (2 * k), Nat.choose (2 * k - 1) r * 2 ^ (k - 1) := by
          refine sum_le_sum fun r hr => ?_
          have hrge : k ≤ r := (mem_Ico.mp hr).1
          calc
            polyL1Norm ((Nat.choose (2 * k - 1) r : Polynomial ℤ) *
                Polynomial.X ^ r * (1 - Polynomial.X) ^ (2 * k - 1 - r))
                ≤ polyL1Norm ((Nat.choose (2 * k - 1) r : Polynomial ℤ) * Polynomial.X ^ r) *
                    polyL1Norm ((1 - Polynomial.X : Polynomial ℤ) ^ (2 * k - 1 - r)) :=
                  polyL1Norm_mul_le _ _
            _ ≤ (polyL1Norm (Nat.choose (2 * k - 1) r : Polynomial ℤ) *
                    polyL1Norm ((Polynomial.X : Polynomial ℤ) ^ r)) *
                  (polyL1Norm (1 - Polynomial.X : Polynomial ℤ)) ^ (2 * k - 1 - r) := by
                  gcongr
                  · exact polyL1Norm_mul_le _ _
                  · exact polyL1Norm_pow_le _ _
            _ ≤ (Nat.choose (2 * k - 1) r * 1 ^ r) * 2 ^ (2 * k - 1 - r) := by
                  rw [polyL1Norm_natCast, polyL1Norm_one_sub_X]
                  gcongr
                  exact (polyL1Norm_pow_le Polynomial.X r).trans (by rw [polyL1Norm_X])
            _ = Nat.choose (2 * k - 1) r * 2 ^ (2 * k - 1 - r) := by simp
            _ ≤ Nat.choose (2 * k - 1) r * 2 ^ (k - 1) := by
                  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ = (∑ r ∈ Ico k (2 * k), Nat.choose (2 * k - 1) r) * 2 ^ (k - 1) := (sum_mul ..).symm
    _ = 2 ^ (2 * k - 2) * 2 ^ (k - 1) := by rw [sum_Ico_choose_half hk]
    _ = 2 ^ (3 * k - 3) := by rw [← pow_add]; congr 1; omega

/-! ## Section 2: Canonical Multilinear Integer Polynomials (`MLPoly n`) on `{0, 1}^n` -/

/-- Canonical multilinear integer polynomial on `n` Boolean variables, mapping each variable-subset
monomial `S : Finset (Fin n)` to its integer coefficient. -/
abbrev MLPoly (n : ℕ) := Finset (Fin n) → ℤ

/-- Evaluates an `MLPoly n` at a general integer vector `v : Fin n → ℤ`. -/
def MLPoly.evalInt {n : ℕ} (P : MLPoly n) (v : Fin n → ℤ) : ℤ :=
  ∑ S : Finset (Fin n), P S * ∏ i ∈ S, v i

/-- Converts a Boolean assignment `x : Fin n → Bool` to its `{0, 1}` integer indicator vector. -/
def boolVecToInt {n : ℕ} (x : Fin n → Bool) : Fin n → ℤ :=
  fun i => if x i then 1 else 0

/-- Evaluates an `MLPoly n` on a Boolean assignment `x : Fin n → Bool`. -/
def MLPoly.eval {n : ℕ} (P : MLPoly n) (x : Fin n → Bool) : ℤ :=
  P.evalInt (boolVecToInt x)

/-- Product of `{0, 1}` indicators over `S` equals `1` if every `i ∈ S` is `true`, else `0`. -/
theorem prod_boolVecToInt {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    (∏ i ∈ S, boolVecToInt x i) = if ∀ i ∈ S, x i = true then 1 else 0 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
      rw [prod_insert ha, ih]
      cases hxa : x a
      · simp [boolVecToInt, hxa]
      · simp [boolVecToInt, hxa]

/-- Constant multilinear polynomial `c`. -/
def MLPoly.const {n : ℕ} (c : ℤ) : MLPoly n :=
  fun S => if S = ∅ then c else 0

/-- Single-variable multilinear polynomial `x_i`. -/
def MLPoly.var {n : ℕ} (i : Fin n) : MLPoly n :=
  fun S => if S = {i} then 1 else 0

/-- Pointwise addition of multilinear polynomials. -/
def MLPoly.add {n : ℕ} (P Q : MLPoly n) : MLPoly n :=
  fun S => P S + Q S

/-- Pointwise subtraction of multilinear polynomials. -/
def MLPoly.sub {n : ℕ} (P Q : MLPoly n) : MLPoly n :=
  fun S => P S - Q S

/-- Scalar multiplication of a multilinear polynomial by `c : ℤ`. -/
def MLPoly.scale {n : ℕ} (c : ℤ) (P : MLPoly n) : MLPoly n :=
  fun S => c * P S

/-- Multilinear multiplication enforcing `x_i² = x_i` via monomial-subset union `S₁ ∪ S₂`. -/
def MLPoly.mul {n : ℕ} (P Q : MLPoly n) : MLPoly n :=
  fun S => ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n), if S₁ ∪ S₂ = S then P S₁ * Q S₂ else 0

/-- Repeated multilinear power `P ^ e`. -/
def MLPoly.pow {n : ℕ} (P : MLPoly n) : ℕ → MLPoly n
  | 0 => MLPoly.const 1
  | e + 1 => MLPoly.mul P (MLPoly.pow P e)

/-- Finite sum of a family of multilinear polynomials. -/
def MLPoly.sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → MLPoly n) : MLPoly n :=
  fun S => ∑ a ∈ s, f a S

/-- Finite product of a list of multilinear polynomials. -/
def MLPoly.listProd {n : ℕ} : List (MLPoly n) → MLPoly n
  | [] => MLPoly.const 1
  | P :: Ps => MLPoly.mul P (MLPoly.listProd Ps)

/-- Finite product of a family of multilinear polynomials over a `Finset`, via `Fin`-indexed
recursion so the order is canonical. -/
def MLPoly.finProd {k n : ℕ} (f : Fin k → MLPoly n) : MLPoly n :=
  (List.ofFn f).foldr MLPoly.mul (MLPoly.const 1)

/-- Product of `f i` for `i ∈ I` where `I : Finset (Fin k)`. -/
def MLPoly.subsetProd {k n : ℕ} (I : Finset (Fin k)) (f : Fin k → MLPoly n) : MLPoly n :=
  MLPoly.finProd (fun i : Fin k => if i ∈ I then f i else MLPoly.const 1)

/-- Composition of a univariate integer polynomial `p ∈ ℤ[X]` with a multilinear polynomial `P`. -/
def MLPoly.compUnivar {n : ℕ} (p : Polynomial ℤ) (P : MLPoly n) : MLPoly n :=
  MLPoly.sum p.support (fun i => MLPoly.scale (p.coeff i) (MLPoly.pow P i))

/-- Coefficientwise modular reduction `P S % M` into `[0, M - 1]` (for `M ≥ 1`). -/
def MLPoly.modReduce {n : ℕ} (M : ℕ) (P : MLPoly n) : MLPoly n :=
  fun S => P S % (M : ℤ)

/-- Multilinear substitution `F(G_0, …, G_{k-1})` of `k` multilinear polynomials into `F : MLPoly k`. -/
def MLPoly.subst {k n : ℕ} (F : MLPoly k) (Gs : Fin k → MLPoly n) : MLPoly n :=
  MLPoly.sum Finset.univ (fun S : Finset (Fin k) => MLPoly.scale (F S) (MLPoly.subsetProd S Gs))

/-- Degree bound predicate: every nonzero monomial of `P` has cardinality `≤ d`. -/
def MLPoly.HasDegAtMost {n : ℕ} (P : MLPoly n) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), P S ≠ 0 → S.card ≤ d

/-- Sum of nonnegative coefficients of `P` as a natural number (`∑_S (P S).toNat`). -/
def MLPoly.coeffSumNat {n : ℕ} (P : MLPoly n) : ℕ :=
  ∑ S : Finset (Fin n), (P S).toNat

/-- Evaluating `MLPoly.const c` at any Boolean input returns `c`. -/
@[simp] theorem MLPoly.eval_const {n : ℕ} (c : ℤ) (x : Fin n → Bool) :
    (MLPoly.const c).eval x = c := by
  unfold MLPoly.eval MLPoly.evalInt MLPoly.const
  simp

/-- Evaluating `MLPoly.var i` at `x` returns `1` if `x i = true`, else `0`. -/
@[simp] theorem MLPoly.eval_var {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (MLPoly.var i).eval x = boolVecToInt x i := by
  unfold MLPoly.eval MLPoly.evalInt MLPoly.var
  simp

/-- Evaluation homomorphism for `MLPoly.add`. -/
@[simp] theorem MLPoly.eval_add {n : ℕ} (P Q : MLPoly n) (x : Fin n → Bool) :
    (MLPoly.add P Q).eval x = P.eval x + Q.eval x := by
  unfold MLPoly.eval MLPoly.evalInt MLPoly.add
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => by ring

/-- Evaluation homomorphism for `MLPoly.sub`. -/
@[simp] theorem MLPoly.eval_sub {n : ℕ} (P Q : MLPoly n) (x : Fin n → Bool) :
    (MLPoly.sub P Q).eval x = P.eval x - Q.eval x := by
  unfold MLPoly.eval MLPoly.evalInt MLPoly.sub
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun S _ => by ring

/-- Evaluation homomorphism for `MLPoly.scale`. -/
@[simp] theorem MLPoly.eval_scale {n : ℕ} (c : ℤ) (P : MLPoly n) (x : Fin n → Bool) :
    (MLPoly.scale c P).eval x = c * P.eval x := by
  unfold MLPoly.eval MLPoly.evalInt MLPoly.scale
  rw [mul_sum]
  refine sum_congr rfl fun S _ => by ring

/-- Evaluation homomorphism for `MLPoly.sum`. -/
theorem MLPoly.eval_sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → MLPoly n) (x : Fin n → Bool) :
    (MLPoly.sum s f).eval x = ∑ a ∈ s, (f a).eval x := by
  unfold MLPoly.eval MLPoly.evalInt MLPoly.sum
  simp_rw [sum_mul]
  exact Finset.sum_comm

/-- Product of Boolean indicators on `S₁ ∪ S₂` equals the product of indicators on `S₁` and `S₂`. -/
private theorem prod_boolVecToInt_union {n : ℕ} (S₁ S₂ : Finset (Fin n)) (x : Fin n → Bool) :
    (∏ i ∈ S₁ ∪ S₂, boolVecToInt x i) =
      (∏ i ∈ S₁, boolVecToInt x i) * (∏ i ∈ S₂, boolVecToInt x i) := by
  rw [prod_boolVecToInt, prod_boolVecToInt, prod_boolVecToInt]
  have hu : (∀ i ∈ S₁ ∪ S₂, x i = true) ↔ (∀ i ∈ S₁, x i = true) ∧ (∀ i ∈ S₂, x i = true) := by
    simp [Finset.mem_union, or_imp, forall_and]
  simp only [hu]
  by_cases h1 : ∀ i ∈ S₁, x i = true
  · by_cases h2 : ∀ i ∈ S₂, x i = true
    · simp only [eq_true h1, eq_true h2, and_true, ↓reduceIte, mul_one]
    · simp only [h2, and_false, ↓reduceIte, mul_zero]
  · simp only [h1, false_and, ↓reduceIte, zero_mul]

/-- Evaluation homomorphism for multilinear multiplication `MLPoly.mul` on `{0, 1}^n`. -/
@[simp] theorem MLPoly.eval_mul {n : ℕ} (P Q : MLPoly n) (x : Fin n → Bool) :
    (MLPoly.mul P Q).eval x = P.eval x * Q.eval x := by
  unfold MLPoly.eval MLPoly.evalInt MLPoly.mul
  rw [Finset.sum_mul_sum]
  calc
    ∑ S : Finset (Fin n),
        (∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
          if S₁ ∪ S₂ = S then P S₁ * Q S₂ else 0) * ∏ i ∈ S, boolVecToInt x i
        = ∑ S : Finset (Fin n), ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
            if S₁ ∪ S₂ = S then P S₁ * Q S₂ * ∏ i ∈ S, boolVecToInt x i else 0 := by
          refine sum_congr rfl fun S _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun S₁ _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun S₂ _ => ?_
          split_ifs <;> ring
    _ = ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n), ∑ S : Finset (Fin n),
            if S₁ ∪ S₂ = S then P S₁ * Q S₂ * ∏ i ∈ S, boolVecToInt x i else 0 := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun S₁ _ => Finset.sum_comm
    _ = ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
            P S₁ * Q S₂ * ∏ i ∈ S₁ ∪ S₂, boolVecToInt x i := by
          refine sum_congr rfl fun S₁ _ => sum_congr rfl fun S₂ _ => ?_
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
            (P S₁ * ∏ i ∈ S₁, boolVecToInt x i) * (Q S₂ * ∏ i ∈ S₂, boolVecToInt x i) := by
          refine sum_congr rfl fun S₁ _ => sum_congr rfl fun S₂ _ => ?_
          rw [prod_boolVecToInt_union]
          ring

/-- Evaluation homomorphism for `MLPoly.pow`. -/
@[simp] theorem MLPoly.eval_pow {n : ℕ} (P : MLPoly n) (e : ℕ) (x : Fin n → Bool) :
    (MLPoly.pow P e).eval x = (P.eval x) ^ e := by
  induction e with
  | zero => simp [MLPoly.pow]
  | succ e ih => simp [MLPoly.pow, ih, pow_succ, mul_comm]

/-- Evaluation homomorphism for `MLPoly.finProd`. -/
theorem MLPoly.eval_finProd {k n : ℕ} (f : Fin k → MLPoly n) (x : Fin n → Bool) :
    (MLPoly.finProd f).eval x = ∏ i : Fin k, (f i).eval x := by
  unfold MLPoly.finProd
  have hfold : ∀ l : List (MLPoly n),
      (l.foldr MLPoly.mul (MLPoly.const 1)).eval x = (l.map (fun P => P.eval x)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons P l ih => simp [ih]
  rw [hfold, List.map_ofFn, ← Fin.prod_ofFn]
  rfl

/-- Evaluation homomorphism for `MLPoly.subsetProd`. -/
theorem MLPoly.eval_subsetProd {k n : ℕ} (I : Finset (Fin k)) (f : Fin k → MLPoly n)
    (x : Fin n → Bool) :
    (MLPoly.subsetProd I f).eval x = ∏ i ∈ I, (f i).eval x := by
  unfold MLPoly.subsetProd
  rw [MLPoly.eval_finProd]
  have h : ∀ i : Fin k,
      (if i ∈ I then f i else MLPoly.const 1).eval x = if i ∈ I then (f i).eval x else 1 := by
    intro i; split_ifs <;> simp
  simp_rw [h]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- Finite-sum congruence preservation for `Int.ModEq`. -/
theorem intModEq_sum {ι : Type*} (s : Finset ι) (M : ℤ) (f g : ι → ℤ)
    (h : ∀ a ∈ s, f a ≡ g a [ZMOD M]) :
    ∑ a ∈ s, f a ≡ ∑ a ∈ s, g a [ZMOD M] := by
  classical
  induction s using Finset.induction with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

/-- Finite-product congruence preservation for `Int.ModEq`. -/
theorem intModEq_prod {ι : Type*} (s : Finset ι) (M : ℤ) (f g : ι → ℤ)
    (h : ∀ a ∈ s, f a ≡ g a [ZMOD M]) :
    ∏ a ∈ s, f a ≡ ∏ a ∈ s, g a [ZMOD M] := by
  classical
  induction s using Finset.induction with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha]
      exact (h a (mem_insert_self a s)).mul (ih fun b hb => h b (mem_insert_of_mem hb))

/-- Evaluation homomorphism for univariate polynomial composition `MLPoly.compUnivar`. -/
theorem MLPoly.eval_compUnivar {n : ℕ} (p : Polynomial ℤ) (P : MLPoly n) (x : Fin n → Bool) :
    (MLPoly.compUnivar p P).eval x = p.eval (P.eval x) := by
  unfold MLPoly.compUnivar
  rw [MLPoly.eval_sum, Polynomial.eval_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [MLPoly.eval_scale, MLPoly.eval_pow]

/-- Modular coefficient reduction preserves evaluation modulo `M`. -/
theorem MLPoly.eval_modReduce_modEq {n : ℕ} (M : ℕ) (P : MLPoly n) (x : Fin n → Bool) :
    (MLPoly.modReduce M P).eval x ≡ P.eval x [ZMOD (M : ℤ)] := by
  unfold MLPoly.eval MLPoly.evalInt MLPoly.modReduce
  refine intModEq_sum Finset.univ (M : ℤ) _ _ fun S _ => ?_
  exact (Int.mod_modEq (P S) (M : ℤ)).mul_right _

/-- Evaluation homomorphism for multilinear substitution `MLPoly.subst`. -/
theorem MLPoly.eval_subst {k n : ℕ} (F : MLPoly k) (Gs : Fin k → MLPoly n) (x : Fin n → Bool) :
    (MLPoly.subst F Gs).eval x = F.evalInt (fun i => (Gs i).eval x) := by
  unfold MLPoly.subst MLPoly.evalInt
  rw [MLPoly.eval_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [MLPoly.eval_scale, MLPoly.eval_subsetProd]

/-- Congruence preservation of `MLPoly.evalInt`: if `v i ≡ w i [ZMOD M]` for all `i`, then
`F.evalInt v ≡ F.evalInt w [ZMOD M]`. -/
theorem MLPoly.evalInt_modEq {k : ℕ} (F : MLPoly k) (M : ℕ) {v w : Fin k → ℤ}
    (h : ∀ i, v i ≡ w i [ZMOD (M : ℤ)]) :
    F.evalInt v ≡ F.evalInt w [ZMOD (M : ℤ)] := by
  unfold MLPoly.evalInt
  refine intModEq_sum Finset.univ (M : ℤ) _ _ fun S _ => ?_
  refine Int.ModEq.mul_left (F S) ?_
  exact intModEq_prod S (M : ℤ) v w fun i _ => h i

/-- Degree bound monotonicity: `HasDegAtMost d₁ → d₁ ≤ d₂ → HasDegAtMost d₂`. -/
theorem MLPoly.HasDegAtMost.mono {n d₁ d₂ : ℕ} {P : MLPoly n}
    (h : P.HasDegAtMost d₁) (hle : d₁ ≤ d₂) : P.HasDegAtMost d₂ :=
  fun S hS => (h S hS).trans hle

/-- Constant polynomials have degree `≤ 0`. -/
theorem MLPoly.hasDegAtMost_const {n : ℕ} (c : ℤ) : (MLPoly.const (n := n) c).HasDegAtMost 0 := by
  intro S hS
  unfold MLPoly.const at hS
  split_ifs at hS with h
  · simp [h]
  · exact absurd rfl hS

/-- Single variables have degree `≤ 1`. -/
theorem MLPoly.hasDegAtMost_var {n : ℕ} (i : Fin n) : (MLPoly.var i).HasDegAtMost 1 := by
  intro S hS
  unfold MLPoly.var at hS
  split_ifs at hS with h
  · simp [h]
  · exact absurd rfl hS

/-- Addition preserves degree bound `d`. -/
theorem MLPoly.hasDegAtMost_add {n d : ℕ} {P Q : MLPoly n}
    (hP : P.HasDegAtMost d) (hQ : Q.HasDegAtMost d) : (MLPoly.add P Q).HasDegAtMost d := by
  intro S hS
  by_cases h1 : P S ≠ 0
  · exact hP S h1
  · push Not at h1
    apply hQ S
    intro h2
    exact hS (by simp [MLPoly.add, h1, h2])

/-- Subtraction preserves degree bound `d`. -/
theorem MLPoly.hasDegAtMost_sub {n d : ℕ} {P Q : MLPoly n}
    (hP : P.HasDegAtMost d) (hQ : Q.HasDegAtMost d) : (MLPoly.sub P Q).HasDegAtMost d := by
  intro S hS
  by_cases h1 : P S ≠ 0
  · exact hP S h1
  · push Not at h1
    apply hQ S
    intro h2
    exact hS (by simp [MLPoly.sub, h1, h2])

/-- Scaling preserves degree bound `d`. -/
theorem MLPoly.hasDegAtMost_scale {n d : ℕ} (c : ℤ) {P : MLPoly n}
    (hP : P.HasDegAtMost d) : (MLPoly.scale c P).HasDegAtMost d := by
  intro S hS
  apply hP S
  intro h0
  exact hS (by simp [MLPoly.scale, h0])

/-- Finite sum preserves degree bound `d`. -/
theorem MLPoly.hasDegAtMost_sum {ι : Type*} {n d : ℕ} (s : Finset ι) (f : ι → MLPoly n)
    (hf : ∀ a ∈ s, (f a).HasDegAtMost d) : (MLPoly.sum s f).HasDegAtMost d := by
  intro S hS
  by_contra hgt
  apply hS
  unfold MLPoly.sum
  refine Finset.sum_eq_zero fun a ha => ?_
  by_contra hne
  exact hgt (hf a ha S hne)

/-- Modular reduction preserves degree bound `d`. -/
theorem MLPoly.hasDegAtMost_modReduce {n d : ℕ} (M : ℕ) {P : MLPoly n}
    (hP : P.HasDegAtMost d) : (MLPoly.modReduce M P).HasDegAtMost d := by
  intro S hS
  apply hP S
  intro h0
  exact hS (by simp [MLPoly.modReduce, h0])

/-- Multilinear multiplication adds degree bounds: `deg(P * Q) ≤ d₁ + d₂`. -/
theorem MLPoly.hasDegAtMost_mul {n d₁ d₂ : ℕ} {P Q : MLPoly n}
    (hP : P.HasDegAtMost d₁) (hQ : Q.HasDegAtMost d₂) :
    (MLPoly.mul P Q).HasDegAtMost (d₁ + d₂) := by
  intro S hS
  by_contra hgt
  apply hS
  unfold MLPoly.mul
  refine Finset.sum_eq_zero fun S₁ _ => Finset.sum_eq_zero fun S₂ _ => ?_
  split_ifs with hu
  · by_cases h1 : P S₁ = 0
    · simp [h1]
    · by_cases h2 : Q S₂ = 0
      · simp [h2]
      · exfalso
        have hle : S.card ≤ d₁ + d₂ := by
          rw [← hu]
          exact (Finset.card_union_le S₁ S₂).trans (Nat.add_le_add (hP S₁ h1) (hQ S₂ h2))
        exact hgt hle
  · rfl

/-- Repeated power satisfies `deg(P^e) ≤ e * d`. -/
theorem MLPoly.hasDegAtMost_pow {n d : ℕ} {P : MLPoly n} (hP : P.HasDegAtMost d) (e : ℕ) :
    (MLPoly.pow P e).HasDegAtMost (e * d) := by
  induction e with
  | zero => simpa [MLPoly.pow] using MLPoly.hasDegAtMost_const 1
  | succ e ih =>
      have hmul := MLPoly.hasDegAtMost_mul hP ih
      refine hmul.mono ?_
      rw [Nat.succ_mul, Nat.add_comm]

/-- `MLPoly.finProd` degree bound: if each factor `f i` has degree `≤ d i`, then `finProd f` has
degree `≤ ∑ i, d i`. -/
theorem MLPoly.hasDegAtMost_finProd {k n : ℕ} (f : Fin k → MLPoly n) (d : Fin k → ℕ)
    (hf : ∀ i, (f i).HasDegAtMost (d i)) :
    (MLPoly.finProd f).HasDegAtMost (∑ i : Fin k, d i) := by
  unfold MLPoly.finProd
  have hfold : ∀ (l : List (MLPoly n × ℕ)),
      (∀ p ∈ l, p.1.HasDegAtMost p.2) →
      ((l.map Prod.fst).foldr MLPoly.mul (MLPoly.const 1)).HasDegAtMost (l.map Prod.snd).sum := by
    intro l hl
    induction l with
    | nil => simpa using MLPoly.hasDegAtMost_const 1
    | cons p l ih =>
        simp only [List.map_cons, List.foldr_cons, List.sum_cons]
        exact MLPoly.hasDegAtMost_mul (hl p (List.mem_cons_self ..))
          (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  have h1 := hfold (List.ofFn fun i : Fin k => (f i, d i)) (by
    intro p hp
    rw [List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    exact hf i)
  have hmap1 : (List.ofFn fun i : Fin k => (f i, d i)).map Prod.fst = List.ofFn f := by
    rw [List.map_ofFn]; rfl
  have hmap2 : ((List.ofFn fun i : Fin k => (f i, d i)).map Prod.snd).sum = ∑ i : Fin k, d i := by
    rw [List.map_ofFn]
    exact Fin.sum_ofFn d
  rwa [hmap1, hmap2] at h1

/-- `MLPoly.subsetProd I f` has degree `≤ I.card * d` when each `f i` has degree `≤ d`. -/
theorem MLPoly.hasDegAtMost_subsetProd {k n d : ℕ} (I : Finset (Fin k)) (f : Fin k → MLPoly n)
    (hf : ∀ i ∈ I, (f i).HasDegAtMost d) :
    (MLPoly.subsetProd I f).HasDegAtMost (I.card * d) := by
  unfold MLPoly.subsetProd
  have h := MLPoly.hasDegAtMost_finProd
    (fun i : Fin k => if i ∈ I then f i else MLPoly.const 1)
    (fun i : Fin k => if i ∈ I then d else 0)
    (fun i => by
      split_ifs with hi
      · exact hf i hi
      · exact MLPoly.hasDegAtMost_const 1)
  refine h.mono ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]

/-- Univariate polynomial composition degree bound: `deg(p(P)) ≤ p.natDegree * d`. -/
theorem MLPoly.hasDegAtMost_compUnivar {n d : ℕ} (p : Polynomial ℤ) {P : MLPoly n}
    (hP : P.HasDegAtMost d) : (MLPoly.compUnivar p P).HasDegAtMost (p.natDegree * d) := by
  refine MLPoly.hasDegAtMost_sum p.support _ fun i hi => ?_
  have hle : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  exact (MLPoly.hasDegAtMost_scale _ (MLPoly.hasDegAtMost_pow hP i)).mono
    (Nat.mul_le_mul_right d hle)

/-- Multilinear substitution degree bound: `deg(F(G)) ≤ dF * dG`. -/
theorem MLPoly.hasDegAtMost_subst {k n dF dG : ℕ} {F : MLPoly k} {Gs : Fin k → MLPoly n}
    (hF : F.HasDegAtMost dF) (hG : ∀ i, (Gs i).HasDegAtMost dG) :
    (MLPoly.subst F Gs).HasDegAtMost (dF * dG) := by
  refine MLPoly.hasDegAtMost_sum Finset.univ _ fun S _ => ?_
  by_cases hFS : F S = 0
  · intro T hT
    exfalso
    exact hT (by simp [MLPoly.scale, hFS])
  · exact (MLPoly.hasDegAtMost_scale (F S)
      (MLPoly.hasDegAtMost_subsetProd S Gs fun i _ => hG i)).mono
      (Nat.mul_le_mul_right dG (hF S hFS))

/-- Nonnegativity and strict modulus upper bound for `MLPoly.modReduce M P` when `1 ≤ M`. -/
theorem MLPoly.modReduce_bounds {n M : ℕ} (hM : 1 ≤ M) (P : MLPoly n) (S : Finset (Fin n)) :
    0 ≤ MLPoly.modReduce M P S ∧ MLPoly.modReduce M P S < (M : ℤ) := by
  unfold MLPoly.modReduce
  have hpos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr (by omega)
  exact ⟨Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩

/-- Every coefficient of `MLPoly.modReduce M P` has `.toNat < M` when `1 ≤ M`. -/
theorem MLPoly.modReduce_toNat_lt {n M : ℕ} (hM : 1 ≤ M) (P : MLPoly n) (S : Finset (Fin n)) :
    (MLPoly.modReduce M P S).toNat < M := by
  obtain ⟨h0, hlt⟩ := MLPoly.modReduce_bounds hM P S
  omega

/-- Elementary binomial-sum bound: `∑_{j=0}^d C(n, j) ≤ (n + 1)^d` for all `n, d : ℕ`. -/
theorem sum_range_choose_le_pow (n d : ℕ) :
    ∑ j ∈ range (d + 1), Nat.choose n j ≤ (n + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [sum_range_succ]
      have hch : Nat.choose n (d + 1) ≤ n * (n + 1) ^ d := by
        have hstep : ∀ a b : ℕ, Nat.choose a b ≤ a ^ b := by
          intro a b
          induction b generalizing a with
          | zero => simp
          | succ b ihb =>
              cases a with
              | zero => simp
              | succ a =>
                  have h1 : (b + 1) * Nat.choose (a + 1) (b + 1) = (a + 1) * Nat.choose a b := by
                    rw [mul_comm, ← Nat.add_one_mul_choose_eq a b]
                  have h2 : Nat.choose a b ≤ (a + 1) ^ b :=
                    (ihb a).trans (Nat.pow_le_pow_left (Nat.le_succ a) b)
                  have h3 : (b + 1) * Nat.choose (a + 1) (b + 1) ≤ (a + 1) ^ (b + 1) := by
                    rw [h1, pow_succ, mul_comm ((a + 1) ^ b)]
                    exact Nat.mul_le_mul_left (a + 1) h2
                  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos b)).trans h3
        calc
          Nat.choose n (d + 1) ≤ n ^ (d + 1) := hstep n (d + 1)
          _ = n * n ^ d := by rw [pow_succ, mul_comm]
          _ ≤ n * (n + 1) ^ d := Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) d)
      calc
        ∑ j ∈ range (d + 1), Nat.choose n j + Nat.choose n (d + 1)
            ≤ (n + 1) ^ d + n * (n + 1) ^ d := Nat.add_le_add ih hch
        _ = (n + 1) ^ (d + 1) := by rw [pow_succ]; ring

/-- Number of subsets of `Fin n` of cardinality `≤ d` is at most `(n + 1)^d` (and at most `2^n`). -/
theorem card_subsets_le_deg (n d : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)).card ≤ (n + 1) ^ d ∧
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)).card ≤ 2 ^ n := by
  have h2 : (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)).card ≤ 2 ^ n := by
    calc
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)).card
          ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_filter_le _ _
      _ = 2 ^ n := by simp
  have hpart :
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)) =
      (range (d + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ]
    exact ⟨fun h => ⟨S.card, by omega, rfl⟩, fun ⟨j, hj, hcard⟩ => by omega⟩
  have hcard :
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)).card =
      ∑ j ∈ range (d + 1), Nat.choose n j := by
    rw [hpart, Finset.card_biUnion]
    · refine sum_congr rfl fun j _ => ?_
      simp [Finset.card_powersetCard]
    · intro i _ j _ hij
      show Disjoint (Finset.powersetCard i (Finset.univ : Finset (Fin n)))
        (Finset.powersetCard j (Finset.univ : Finset (Fin n)))
      rw [Finset.disjoint_left]
      intro S hSi hSj
      rw [mem_powersetCard] at hSi hSj
      exact hij (hSi.2.symm.trans hSj.2)
  exact ⟨hcard ▸ sum_range_choose_le_pow n d, h2⟩

/-- Total coefficient sum bound for any degree-`≤ d` polynomial with coefficients `< M`:
`coeffSumNat P ≤ (n + 1)^d * M` (and `≤ 2^n * M`). -/
theorem MLPoly.coeffSumNat_le_of_deg_bound {n d M : ℕ} {P : MLPoly n}
    (hdeg : P.HasDegAtMost d) (hbound : ∀ S, (P S).toNat ≤ M) :
    P.coeffSumNat ≤ (n + 1) ^ d * M ∧ P.coeffSumNat ≤ 2 ^ n * M := by
  unfold MLPoly.coeffSumNat
  let T := Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)
  have hsum_eq : ∑ S : Finset (Fin n), (P S).toNat = ∑ S ∈ T, (P S).toNat := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
    have hgt : ¬ S.card ≤ d := by
      simpa [T] using hS
    have h0 : P S = 0 := by
      by_contra hne
      exact hgt (hdeg S hne)
    simp [h0]
  rw [hsum_eq]
  have hle : ∑ S ∈ T, (P S).toNat ≤ T.card * M := by
    calc
      ∑ S ∈ T, (P S).toNat ≤ ∑ _S ∈ T, M := sum_le_sum fun S _ => hbound S
      _ = T.card * M := by simp
  obtain ⟨hc1, hc2⟩ := card_subsets_le_deg n d
  exact ⟨hle.trans (Nat.mul_le_mul_right M hc1), hle.trans (Nat.mul_le_mul_right M hc2)⟩

/-- On Boolean inputs, evaluating a nonnegative `MLPoly n` returns a nonnegative integer bounded by
`P.coeffSumNat`. -/
theorem MLPoly.eval_nonneg_and_le_coeffSumNat {n : ℕ} {P : MLPoly n}
    (hnn : ∀ S, 0 ≤ P S) (x : Fin n → Bool) :
    0 ≤ P.eval x ∧ (P.eval x).toNat ≤ P.coeffSumNat := by
  unfold MLPoly.eval MLPoly.evalInt MLPoly.coeffSumNat
  have hterm : ∀ S : Finset (Fin n),
      0 ≤ P S * ∏ i ∈ S, boolVecToInt x i ∧ P S * ∏ i ∈ S, boolVecToInt x i ≤ P S := by
    intro S
    rw [prod_boolVecToInt]
    split_ifs
    · exact ⟨by simpa using hnn S, by simp⟩
    · exact ⟨by simp, by simpa using hnn S⟩
  have h0 : 0 ≤ ∑ S : Finset (Fin n), P S * ∏ i ∈ S, boolVecToInt x i :=
    Finset.sum_nonneg fun S _ => (hterm S).1
  have hle : ∑ S : Finset (Fin n), P S * ∏ i ∈ S, boolVecToInt x i ≤ ∑ S : Finset (Fin n), P S :=
    Finset.sum_le_sum fun S _ => (hterm S).2
  have hcast : ((∑ S : Finset (Fin n), (P S).toNat : ℕ) : ℤ) = ∑ S : Finset (Fin n), P S := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun S _ => Int.toNat_of_nonneg (hnn S)
  exact ⟨h0, by omega⟩

/-! ## Section 3: Elementary Symmetric Polynomials on `MLPoly n` -/

/-- The `k`-th elementary symmetric polynomial `e_k(P_0, …, P_{w-1}) = ∑_{|I| = k} ∏_{i ∈ I} P_i`. -/
def elemSymPoly {w n : ℕ} (k : ℕ) (Ps : Fin w → MLPoly n) : MLPoly n :=
  MLPoly.sum (Finset.powersetCard k (Finset.univ : Finset (Fin w)))
    (fun I => MLPoly.subsetProd I Ps)

/-- Degree bound for `elemSymPoly k Ps`: if every `Ps i` has degree `≤ d`, then
`elemSymPoly k Ps` has degree `≤ k * d`. -/
theorem elemSymPoly_hasDegAtMost {w n k d : ℕ} (Ps : Fin w → MLPoly n)
    (hPs : ∀ i, (Ps i).HasDegAtMost d) :
    (elemSymPoly k Ps).HasDegAtMost (k * d) := by
  refine MLPoly.hasDegAtMost_sum _ _ fun I hI => ?_
  have hcard : I.card = k := (Finset.mem_powersetCard.mp hI).2
  rw [← hcard]
  exact MLPoly.hasDegAtMost_subsetProd I Ps fun i _ => hPs i

/-- Combinatorial identity: for any Boolean vector `b : Fin w → Bool`, the sum over all `k`-element
subsets `I ⊆ Fin w` of `∏_{i ∈ I} bit(b i)` equals `C(countTrue b, k)`. -/
theorem sum_powersetCard_prod_bool {w k : ℕ} (b : Fin w → Bool) :
    ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin w)),
      (∏ i ∈ I, (if b i then (1 : ℤ) else 0)) =
      (Nat.choose (Finset.univ.filter (fun i : Fin w => b i = true)).card k : ℤ) := by
  let T := Finset.univ.filter (fun i : Fin w => b i = true)
  have hprod : ∀ I : Finset (Fin w),
      (∏ i ∈ I, (if b i then (1 : ℤ) else 0)) = if I ⊆ T then 1 else 0 := by
    intro I
    rw [show (∏ i ∈ I, (if b i then (1 : ℤ) else 0)) = ∏ i ∈ I, boolVecToInt b i from rfl,
      prod_boolVecToInt]
    have hiff : (∀ i ∈ I, b i = true) ↔ I ⊆ T := by
      simp [T, Finset.subset_iff]
    simp only [hiff]
  simp_rw [hprod, Finset.sum_boole]
  have hfilt :
      (Finset.powersetCard k (Finset.univ : Finset (Fin w))).filter (fun I => I ⊆ T) =
      Finset.powersetCard k T := by
    ext I
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  rw [hfilt, Finset.card_powersetCard]

/-- Exact modular evaluation of `elemSymPoly k Ps`: if every `Ps i` evaluates to `bit(b i)` modulo
`M` at `x`, then `(elemSymPoly k Ps).eval x ≡ C(countTrue b, k) [ZMOD M]`. -/
theorem elemSymPoly_eval_modEq {w n k M : ℕ} (Ps : Fin w → MLPoly n) (b : Fin w → Bool)
    (x : Fin n → Bool) (h : ∀ i, (Ps i).eval x ≡ (if b i then 1 else 0) [ZMOD (M : ℤ)]) :
    (elemSymPoly k Ps).eval x ≡
      (Nat.choose (Finset.univ.filter (fun i : Fin w => b i = true)).card k : ℤ) [ZMOD (M : ℤ)] := by
  unfold elemSymPoly
  rw [MLPoly.eval_sum, ← sum_powersetCard_prod_bool b]
  refine intModEq_sum _ (M : ℤ) _ _ fun I _ => ?_
  rw [MLPoly.eval_subsetProd]
  exact intModEq_prod I (M : ℤ) _ _ fun i _ => h i

/-! ## Section 4: Razborov–Smolensky / Valiant–Vazirani Probabilistic `OR` & `AND` Polynomials -/

/-- Random coin space for a single `OR` or `AND` gate of fan-in `w` with `ℓ` independent linear
combinations modulo a prime `p`. -/
abbrev GateCoin (p ℓ w : ℕ) := Fin ℓ → Fin w → ZMod p

/-- Probabilistic `OR` polynomial over prime `p` with `ℓ` repetitions:
`1 - ∏_{t=0}^{ℓ-1} (1 - (∑_{i=0}^{w-1} r_{t,i} · P_i)^{p - 1})`. -/
def probOrPoly {w n : ℕ} (p ℓ : ℕ) (r : GateCoin p ℓ w) (Ps : Fin w → MLPoly n) : MLPoly n :=
  MLPoly.sub (MLPoly.const 1)
    (MLPoly.finProd fun t : Fin ℓ =>
      MLPoly.sub (MLPoly.const 1)
        (MLPoly.pow
          (MLPoly.sum Finset.univ fun i : Fin w => MLPoly.scale ((r t i).val : ℤ) (Ps i))
          (p - 1)))

/-- Probabilistic `AND` polynomial obtained via De Morgan duality:
`1 - probOrPoly p ℓ r (fun i => 1 - P_i)`. -/
def probAndPoly {w n : ℕ} (p ℓ : ℕ) (r : GateCoin p ℓ w) (Ps : Fin w → MLPoly n) : MLPoly n :=
  MLPoly.sub (MLPoly.const 1) (probOrPoly p ℓ r (fun i => MLPoly.sub (MLPoly.const 1) (Ps i)))

/-- Degree bound for `probOrPoly`: `deg ≤ ℓ * (p - 1) * d`. -/
theorem probOrPoly_hasDegAtMost {w n p ℓ d : ℕ} (r : GateCoin p ℓ w) (Ps : Fin w → MLPoly n)
    (hPs : ∀ i, (Ps i).HasDegAtMost d) :
    (probOrPoly p ℓ r Ps).HasDegAtMost (ℓ * ((p - 1) * d)) := by
  unfold probOrPoly
  refine MLPoly.hasDegAtMost_sub ((MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le _)) ?_
  have hfp := MLPoly.hasDegAtMost_finProd
    (fun t : Fin ℓ =>
      MLPoly.sub (MLPoly.const 1)
        (MLPoly.pow
          (MLPoly.sum Finset.univ fun i : Fin w => MLPoly.scale ((r t i).val : ℤ) (Ps i))
          (p - 1)))
    (fun _ : Fin ℓ => (p - 1) * d)
    (fun t => MLPoly.hasDegAtMost_sub ((MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le _))
      (MLPoly.hasDegAtMost_pow
        (MLPoly.hasDegAtMost_sum Finset.univ _ fun i _ => MLPoly.hasDegAtMost_scale _ (hPs i))
        (p - 1)))
  simpa [Finset.sum_const, smul_eq_mul] using hfp

/-- Degree bound for `probAndPoly`: `deg ≤ ℓ * (p - 1) * d`. -/
theorem probAndPoly_hasDegAtMost {w n p ℓ d : ℕ} (r : GateCoin p ℓ w) (Ps : Fin w → MLPoly n)
    (hPs : ∀ i, (Ps i).HasDegAtMost d) :
    (probAndPoly p ℓ r Ps).HasDegAtMost (ℓ * ((p - 1) * d)) := by
  unfold probAndPoly
  refine MLPoly.hasDegAtMost_sub ((MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le _)) ?_
  exact probOrPoly_hasDegAtMost r _ fun i =>
    MLPoly.hasDegAtMost_sub ((MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le _)) (hPs i)

/-- Every evaluation of `probOrPoly p ℓ r Ps` is congruent to `0` or `1` modulo prime `p`. -/
theorem probOrPoly_eval_mod_bit {w n p ℓ : ℕ} [Fact p.Prime] (r : GateCoin p ℓ w)
    (Ps : Fin w → MLPoly n) (x : Fin n → Bool) :
    ((probOrPoly p ℓ r Ps).eval x ≡ 0 [ZMOD (p : ℤ)]) ∨
    ((probOrPoly p ℓ r Ps).eval x ≡ 1 [ZMOD (p : ℤ)]) := by
  have hcast : ∀ a : ℤ, ((a : ZMod p) = 0 ∨ (a : ZMod p) = 1) →
      (a ≡ 0 [ZMOD (p : ℤ)] ∨ a ≡ 1 [ZMOD (p : ℤ)]) := by
    intro a h
    rcases h with h0 | h1
    · left; exact (ZMod.intCast_eq_intCast_iff a 0 p).mp (by simpa using h0)
    · right; exact (ZMod.intCast_eq_intCast_iff a 1 p).mp (by simpa using h1)
  apply hcast
  unfold probOrPoly
  simp only [MLPoly.eval_sub, MLPoly.eval_const, MLPoly.eval_finProd, MLPoly.eval_pow,
    MLPoly.eval_sum, MLPoly.eval_scale, Int.cast_sub, Int.cast_one, Int.cast_prod, Int.cast_pow,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hfac : ∀ t : Fin ℓ,
      ((1 : ZMod p) - (∑ i : Fin w, r t i * ((Ps i).eval x : ZMod p)) ^ (p - 1)) = 0 ∨
      ((1 : ZMod p) - (∑ i : Fin w, r t i * ((Ps i).eval x : ZMod p)) ^ (p - 1)) = 1 := by
    intro t
    set u : ZMod p := ∑ i : Fin w, r t i * ((Ps i).eval x : ZMod p)
    by_cases hu : u = 0
    · right
      have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
      simp [hu, zero_pow hp1]
    · left
      rw [ZMod.pow_card_sub_one_eq_one hu, sub_self]
  by_cases hall : ∀ t : Fin ℓ,
      (1 : ZMod p) - (∑ i : Fin w, r t i * ((Ps i).eval x : ZMod p)) ^ (p - 1) = 1
  · left
    have hprod : ∏ t : Fin ℓ,
        ((1 : ZMod p) - (∑ i : Fin w, r t i * ((Ps i).eval x : ZMod p)) ^ (p - 1)) = 1 :=
      Finset.prod_eq_one fun t _ => hall t
    rw [hprod, sub_self]
  · right
    push Not at hall
    obtain ⟨t₀, ht₀⟩ := hall
    have hzero : (1 : ZMod p) -
        (∑ i : Fin w, r t₀ i * ((Ps i).eval x : ZMod p)) ^ (p - 1) = 0 :=
      (hfac t₀).resolve_right ht₀
    have hprod : ∏ t : Fin ℓ,
        ((1 : ZMod p) - (∑ i : Fin w, r t i * ((Ps i).eval x : ZMod p)) ^ (p - 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t₀) hzero
    rw [hprod, sub_zero]

/-- Exact characterization of `probOrPoly` modulo prime `p` in `ZMod p` when inputs match `b`. -/
private theorem probOrPoly_eval_zmod {w n p ℓ : ℕ} [Fact p.Prime] (r : GateCoin p ℓ w)
    (Ps : Fin w → MLPoly n) (b : Fin w → Bool) (x : Fin n → Bool)
    (h : ∀ i, (Ps i).eval x ≡ (if b i then 1 else 0) [ZMOD (p : ℤ)]) :
    (((probOrPoly p ℓ r Ps).eval x : ℤ) : ZMod p) =
      1 - ∏ t : Fin ℓ,
        (1 - (∑ i : Fin w, r t i * (if b i then (1 : ZMod p) else 0)) ^ (p - 1)) := by
  unfold probOrPoly
  simp only [MLPoly.eval_sub, MLPoly.eval_const, MLPoly.eval_finProd, MLPoly.eval_pow,
    MLPoly.eval_sum, MLPoly.eval_scale, Int.cast_sub, Int.cast_one, Int.cast_prod, Int.cast_pow,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (((Ps i).eval x : ℤ) : ZMod p) = if b i then (1 : ZMod p) else 0 := by
    have h1 := (ZMod.intCast_eq_intCast_iff ((Ps i).eval x) (if b i then 1 else 0) p).mpr (h i)
    cases hbi : b i <;> simp [hbi] at h1 ⊢ <;> exact h1
  rw [hi]

/-- Counting lemma for a single random linear form over `ZMod p`: if `b i₀ = true`, then exactly
`p^(w - 1)` vectors `v : Fin w → ZMod p` satisfy `∑_i v_i · bit(b i) = 0`, so
`p * |{v | dot v b = 0}| = |Fin w → ZMod p|`. -/
private theorem card_single_linform_zero {w p : ℕ} [Fact p.Prime] (b : Fin w → Bool)
    {i₀ : Fin w} (hi₀ : b i₀ = true) :
    p * (Finset.univ.filter (fun v : Fin w → ZMod p =>
      ∑ i : Fin w, v i * (if b i then (1 : ZMod p) else 0) = 0)).card =
      Fintype.card (Fin w → ZMod p) := by
  classical
  let S0 := Finset.univ.filter (fun v : Fin w → ZMod p =>
    ∑ i : Fin w, v i * (if b i then (1 : ZMod p) else 0) = 0)
  -- Biject `ZMod p × S0` with `Fin w → ZMod p` via `(c, v) ↦ Function.update v i₀ (v i₀ + c)`.
  let φ : ZMod p × {v // v ∈ S0} → (Fin w → ZMod p) :=
    fun cv => Function.update cv.2.1 i₀ (cv.2.1 i₀ + cv.1)
  have hbij : Function.Bijective φ := by
    constructor
    · intro ⟨c₁, ⟨v₁, hv₁⟩⟩ ⟨c₂, ⟨v₂, hv₂⟩⟩ hEq
      have hdot : ∀ v : Fin w → ZMod p, ∀ c : ZMod p,
          (∑ i : Fin w, Function.update v i₀ (v i₀ + c) i * (if b i then (1 : ZMod p) else 0)) =
            (∑ i : Fin w, v i * (if b i then (1 : ZMod p) else 0)) + c := by
        intro v c
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest :
            ∑ i ∈ Finset.univ.erase i₀,
              Function.update v i₀ (v i₀ + c) i * (if b i then (1 : ZMod p) else 0) =
            ∑ i ∈ Finset.univ.erase i₀, v i * (if b i then (1 : ZMod p) else 0) := by
          refine sum_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest, Function.update_self, hi₀]
        simp [add_assoc, add_comm]
      have hsumEq := congrArg (fun u : Fin w → ZMod p =>
        ∑ i : Fin w, u i * (if b i then (1 : ZMod p) else 0)) hEq
      dsimp only [φ] at hsumEq
      rw [hdot v₁ c₁, hdot v₂ c₂] at hsumEq
      have hv1z : ∑ i : Fin w, v₁ i * (if b i then (1 : ZMod p) else 0) = 0 :=
        (Finset.mem_filter.mp hv₁).2
      have hv2z : ∑ i : Fin w, v₂ i * (if b i then (1 : ZMod p) else 0) = 0 :=
        (Finset.mem_filter.mp hv₂).2
      rw [hv1z, hv2z, zero_add, zero_add] at hsumEq
      subst hsumEq
      have hvEq : v₁ = v₂ := by
        funext i
        have hi := congrFun hEq i
        dsimp only [φ] at hi
        by_cases hie : i = i₀
        · subst hie
          simp only [Function.update_self] at hi
          exact add_right_cancel hi
        · simpa [Function.update_of_ne hie] using hi
      subst hvEq
      rfl
    · intro u
      let c : ZMod p := ∑ i : Fin w, u i * (if b i then (1 : ZMod p) else 0)
      let v : Fin w → ZMod p := Function.update u i₀ (u i₀ - c)
      have hv : v ∈ S0 := by
        simp only [S0, mem_filter, mem_univ, true_and]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest :
            ∑ i ∈ Finset.univ.erase i₀, v i * (if b i then (1 : ZMod p) else 0) =
            ∑ i ∈ Finset.univ.erase i₀, u i * (if b i then (1 : ZMod p) else 0) := by
          refine sum_congr rfl fun i hi => ?_
          simp [v, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest]
        simp only [v, Function.update_self, hi₀, ↓reduceIte, mul_one]
        have hc : c = u i₀ + ∑ i ∈ Finset.univ.erase i₀, u i * (if b i then (1 : ZMod p) else 0) := by
          dsimp only [c]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀]
          simp
        rw [hc]
        ring
      refine ⟨⟨c, ⟨v, hv⟩⟩, ?_⟩
      funext i
      dsimp only [φ, v]
      by_cases hie : i = i₀
      · subst hie; simp
      · simp [Function.update_of_ne hie]
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, ZMod.card, Fintype.card_coe] at hcard
  exact hcard

/-- Exact error bound for `probOrPoly`:
- If `∀ i, b i = false`, error count is `0` (exact on every coin `r`).
- If `∃ i, b i = true`, error count satisfies `p^ℓ * badCount = |GateCoin p ℓ w|`. -/
theorem probOrPoly_error_count {w n p ℓ : ℕ} [Fact p.Prime] (Ps : Fin w → MLPoly n)
    (b : Fin w → Bool) (x : Fin n → Bool)
    (h : ∀ i, (Ps i).eval x ≡ (if b i then 1 else 0) [ZMOD (p : ℤ)]) :
    let target : ℤ := if ∃ i : Fin w, b i = true then 1 else 0
    p ^ ℓ * (Finset.univ.filter (fun r : GateCoin p ℓ w =>
      ¬ ((probOrPoly p ℓ r Ps).eval x ≡ target [ZMOD (p : ℤ)]))).card ≤
      Fintype.card (GateCoin p ℓ w) := by
  classical
  dsimp only
  by_cases hex : ∃ i : Fin w, b i = true
  · simp only [hex, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := hex
    let badVec : Finset (Fin w → ZMod p) :=
      Finset.univ.filter (fun v : Fin w → ZMod p =>
        ∑ i : Fin w, v i * (if b i then (1 : ZMod p) else 0) = 0)
    have hfilt :
        Finset.univ.filter (fun r : GateCoin p ℓ w =>
          ¬ ((probOrPoly p ℓ r Ps).eval x ≡ 1 [ZMOD (p : ℤ)])) =
        Finset.univ.filter (fun r : GateCoin p ℓ w => ∀ t : Fin ℓ, r t ∈ badVec) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, badVec]
      rw [← ZMod.intCast_eq_intCast_iff, probOrPoly_eval_zmod r Ps b x h]
      simp only [Int.cast_one]
      constructor
      · intro hne t
        by_contra hnz
        apply hne
        have hpow : (∑ i : Fin w, r t i * (if b i then (1 : ZMod p) else 0)) ^ (p - 1) = 1 :=
          ZMod.pow_card_sub_one_eq_one hnz
        have hzero : ∏ s : Fin ℓ,
            (1 - (∑ i : Fin w, r s i * (if b i then (1 : ZMod p) else 0)) ^ (p - 1)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t) (by rw [hpow, sub_self])
        rw [hzero, sub_zero]
      · intro hall heq
        have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
        have hone : ∏ s : Fin ℓ,
            (1 - (∑ i : Fin w, r s i * (if b i then (1 : ZMod p) else 0)) ^ (p - 1)) = 1 :=
          Finset.prod_eq_one fun s _ => by rw [hall s, zero_pow hp1, sub_zero]
        rw [hone, sub_self] at heq
        exact zero_ne_one heq
    rw [hfilt]
    have hpi :
        (Finset.univ.filter (fun r : GateCoin p ℓ w => ∀ t : Fin ℓ, r t ∈ badVec)).card =
        badVec.card ^ ℓ := by
      have heq :
          Finset.univ.filter (fun r : GateCoin p ℓ w => ∀ t : Fin ℓ, r t ∈ badVec) =
          Fintype.piFinset (fun _ : Fin ℓ => badVec) := by
        ext r; simp [Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpi, ← mul_pow, card_single_linform_zero b hi₀]
    simp [GateCoin]
  · simp only [hex, ↓reduceIte]
    have hall_false : ∀ i : Fin w, b i = false := by
      intro i
      cases hbi : b i
      · rfl
      · exact absurd ⟨i, hbi⟩ hex
    have hempty :
        Finset.univ.filter (fun r : GateCoin p ℓ w =>
          ¬ ((probOrPoly p ℓ r Ps).eval x ≡ 0 [ZMOD (p : ℤ)])) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _
      push Not
      rw [← ZMod.intCast_eq_intCast_iff, probOrPoly_eval_zmod r Ps b x h]
      simp only [Int.cast_zero]
      have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
      have hzero_sum : ∀ t : Fin ℓ,
          ∑ i : Fin w, r t i * (if b i then (1 : ZMod p) else 0) = 0 := fun t => by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hall_false i]
      have hone : ∏ t : Fin ℓ,
          (1 - (∑ i : Fin w, r t i * (if b i then (1 : ZMod p) else 0)) ^ (p - 1)) = 1 :=
        Finset.prod_eq_one fun t _ => by rw [hzero_sum t, zero_pow hp1, sub_zero]
      rw [hone, sub_self]
    rw [hempty, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _

/-- Exact error bound for `probAndPoly`: `p^ℓ * badCount ≤ |GateCoin p ℓ w|`. -/
theorem probAndPoly_error_count {w n p ℓ : ℕ} [Fact p.Prime] (Ps : Fin w → MLPoly n)
    (b : Fin w → Bool) (x : Fin n → Bool)
    (h : ∀ i, (Ps i).eval x ≡ (if b i then 1 else 0) [ZMOD (p : ℤ)]) :
    let target : ℤ := if ∀ i : Fin w, b i = true then 1 else 0
    p ^ ℓ * (Finset.univ.filter (fun r : GateCoin p ℓ w =>
      ¬ ((probAndPoly p ℓ r Ps).eval x ≡ target [ZMOD (p : ℤ)]))).card ≤
      Fintype.card (GateCoin p ℓ w) := by
  classical
  dsimp only
  let Ps' : Fin w → MLPoly n := fun i => MLPoly.sub (MLPoly.const 1) (Ps i)
  let b' : Fin w → Bool := fun i => !(b i)
  have h' : ∀ i, (Ps' i).eval x ≡ (if b' i then 1 else 0) [ZMOD (p : ℤ)] := by
    intro i
    dsimp only [Ps', b']
    rw [MLPoly.eval_sub, MLPoly.eval_const]
    have hi := (Int.ModEq.refl 1).sub (h i)
    have hbit : (1 : ℤ) - (if b i = true then 1 else 0) = if (!(b i)) = true then 1 else 0 := by
      cases b i <;> rfl
    rwa [hbit] at hi
  have hor := probOrPoly_error_count (p := p) (ℓ := ℓ) Ps' b' x h'
  dsimp only at hor
  have hiff : ∀ r : GateCoin p ℓ w,
      ((probAndPoly p ℓ r Ps).eval x ≡ (if ∀ i : Fin w, b i = true then 1 else 0) [ZMOD (p : ℤ)]) ↔
      ((probOrPoly p ℓ r Ps').eval x ≡ (if ∃ i : Fin w, b' i = true then 1 else 0) [ZMOD (p : ℤ)]) := by
    intro r
    unfold probAndPoly
    rw [MLPoly.eval_sub, MLPoly.eval_const]
    by_cases hall : ∀ i : Fin w, b i = true
    · have hnex : ¬ ∃ i : Fin w, b' i = true := by
        rintro ⟨i, hi⟩
        simp [b', hall i] at hi
      simp only [hall, hnex, ↓reduceIte]
      constructor
      · intro h1
        have hsub := (Int.ModEq.refl 1).sub h1
        simpa [sub_sub_cancel] using hsub
      · intro h0
        have hsub := (Int.ModEq.refl 1).sub h0
        simpa using hsub
    · have hex : ∃ i : Fin w, b' i = true := by
        push Not at hall
        obtain ⟨i, hi⟩ := hall
        exact ⟨i, by cases hbi : b i <;> simp_all [b']⟩
      simp only [hall, hex, ↓reduceIte]
      constructor
      · intro h0
        have hsub := (Int.ModEq.refl 1).sub h0
        simpa [sub_sub_cancel] using hsub
      · intro h1
        have hsub := (Int.ModEq.refl 1).sub h1
        simpa using hsub
  have hfilt :
      Finset.univ.filter (fun r : GateCoin p ℓ w =>
        ¬ ((probAndPoly p ℓ r Ps).eval x ≡ (if ∀ i : Fin w, b i = true then 1 else 0) [ZMOD (p : ℤ)])) =
      Finset.univ.filter (fun r : GateCoin p ℓ w =>
        ¬ ((probOrPoly p ℓ r Ps').eval x ≡ (if ∃ i : Fin w, b' i = true then 1 else 0) [ZMOD (p : ℤ)])) := by
    ext r
    simp only [mem_filter, mem_univ, true_and, hiff r]
  rw [hfilt]
  exact hor

end PNP.BeigelTarui
