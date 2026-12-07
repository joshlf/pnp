/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buhrman–Homer (1992): Concrete Clocked Exponential Oracle Machines, Advice, and `EXP^{Σ_k^P}`

This module establishes the concrete computational foundation for Harry Buhrman and Steven Homer,
*"Superpolynomial circuits, almost sparse oracles and the exponential hierarchy"*
(12th Conference on Foundations of Software Technology and Theoretical Computer Science,
FSTTCS '92, LNCS Vol. 652, pp. 116–127, December 1992, `doi:10.1007/3-540-56287-7_99`).

Rather than wrapping opaque host functions in vacuous predicates, we define a concrete syntactic
clocked deterministic oracle register machine `ExpOracleProg` with explicit step costs, query-length
accounting, register-shifting framing, and structural inline oracle replacement (`replaceOracle`).

## Main Contents
1. **Polynomial and exponential bounds (`PolyBound`, `expBound`):** Explicit `c * (n + 1)^d + c`
   polynomials closed under constants, addition, multiplication, composition, and exponential lift
   (`p.eval (2 ^ q.eval n) ≤ 2 ^ ((p.expOfPoly q).eval n)`).
2. **Binary words, LSB binary arithmetic, and self-delimiting pairing:** Exact bijections
   `bitsToNat` / `natToBitsFixed` on `{0, 1}^k`, injective self-delimiting `pairWord` / `unpairWord`,
   exhaustive word enumeration `wordsOfLength` / `wordsUpTo`, and list encoding `encodeWordList`.
3. **Concrete syntactic clocked oracle machines (`ExpOracleProg`, `execProgStep`, `runExpProg`):**
   Purely syntactic instructions with step costs dominating all produced word and query lengths,
   oracle-freedom invariance, register-disjoint framing (`shiftRegs`), and the uniform structural
   oracle-replacement simulation theorem (`execProgStep_replaceOracle_sim`).
4. **Complexity classes and closure properties:** Concrete `InP`, `InPOracle`, `InEXP`,
   `InEXPOracle`, `InPPoly`, `InEXPPoly`, `InEXPExpAdvice`, sparse oracles `IsSparse`,
   polynomial-query oracle classes `InEXPPolyQueryOracle`, alternating polynomial hierarchy
   `InSigmaP k` (`InNP := InSigmaP 1`), and the exponential-time oracle tower
   `InEXPSigmaP k` (`InEXPNP := InEXPSigmaP 1`), together with:
   - `inPPoly_subset_inEXPPoly`,
   - `inPSparse_subset_inPPoly`, `inPSparse_subset_inEXPPoly`, and
     `inEXPPolyQuerySparse_subset_inEXPPoly`,
   - `inSigmaP_prefixOracle` (closure of `Σ_k^P` under prefix-extension witness queries),
   - `inEXPSigmaP_zero_iff_inEXP` (`EXP^{Σ_0^P} = EXP^P = EXP`),
   - `inEXP_subset_inEXPNP`, `inEXPNP_subset_inEXPSigmaP`, `inEXPSigmaP_mono`, and
     `inEXP_subset_inEXPPoly`.
-/

set_option autoImplicit false

namespace PNP.BH92

/-! ## Section 1: Polynomial and Exponential Bounds -/

/-- A concrete monotone polynomial bound `n ↦ coeff * (n + 1) ^ deg + coeff`. -/
structure PolyBound where
  -- Leading and additive constant coefficient.
  coeff : Nat
  -- Polynomial degree in `n + 1`.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg + p.coeff

/-- Evaluates the exponential time bound `2 ^ (p.eval n)`. -/
def expBound (p : PolyBound) (n : Nat) : Nat :=
  2 ^ (p.eval n)

/-- Constant polynomial bound returning `2 * k` (at least `k`). -/
def PolyBound.const (k : Nat) : PolyBound :=
  ⟨k, 0⟩

/-- Linear polynomial bound `n ↦ (n + 1) + 1 = n + 2`. -/
def PolyBound.id : PolyBound :=
  ⟨1, 1⟩

/-- Pointwise dominating sum of two polynomial bounds. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Pointwise dominating scalar multiple of a polynomial bound. -/
def PolyBound.scale (k : Nat) (p : PolyBound) : PolyBound :=
  ⟨k * p.coeff, p.deg⟩

/-- Pointwise dominating product of two polynomial bounds. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨4 * p.coeff * q.coeff, p.deg + q.deg⟩

/-- Pointwise dominating composition `p ∘ q` of two polynomial bounds. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (2 * q.coeff + 1) ^ p.deg + p.coeff, p.deg * q.deg⟩

/-- Polynomial exponent `r` such that `p.eval (2 ^ q.eval n) ≤ 2 ^ r.eval n`. -/
def PolyBound.expOfPoly (p q : PolyBound) : PolyBound :=
  ⟨(p.deg + 1) * (q.coeff + 1) + p.coeff + 1, q.deg⟩

/-- Every `PolyBound` is monotone in its argument. -/
theorem PolyBound.eval_mono (p : PolyBound) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  unfold PolyBound.eval
  have hpow : (a + 1) ^ p.deg ≤ (b + 1) ^ p.deg := Nat.pow_le_pow_left (by omega) p.deg
  have hmul : p.coeff * (a + 1) ^ p.deg ≤ p.coeff * (b + 1) ^ p.deg :=
    Nat.mul_le_mul_left p.coeff hpow
  omega

/-- `p.eval n` is always at least `p.coeff`. -/
theorem PolyBound.coeff_le_eval (p : PolyBound) (n : Nat) :
    p.coeff ≤ p.eval n := by
  unfold PolyBound.eval
  omega

/-- `PolyBound.const k` dominates `k`. -/
theorem PolyBound.le_const_eval (k n : Nat) :
    k ≤ (PolyBound.const k).eval n := by
  simp [PolyBound.const, PolyBound.eval]

/-- `PolyBound.id` dominates `n`. -/
theorem PolyBound.le_id_eval (n : Nat) :
    n ≤ PolyBound.id.eval n := by
  simp [PolyBound.id, PolyBound.eval]
  omega

/-- `PolyBound.add p q` dominates `p.eval n + q.eval n`. -/
theorem PolyBound.add_le_eval (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  simp only [PolyBound.add, PolyBound.eval]
  have hp : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hq : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have h1 : p.coeff * (n + 1) ^ p.deg ≤ p.coeff * (n + 1) ^ max p.deg q.deg :=
    Nat.mul_le_mul_left _ hp
  have h2 : q.coeff * (n + 1) ^ q.deg ≤ q.coeff * (n + 1) ^ max p.deg q.deg :=
    Nat.mul_le_mul_left _ hq
  rw [Nat.add_mul]
  omega

/-- `PolyBound.scale k p` equals `k * p.eval n`. -/
theorem PolyBound.scale_eval (k : Nat) (p : PolyBound) (n : Nat) :
    (p.scale k).eval n = k * p.eval n := by
  simp only [PolyBound.scale, PolyBound.eval]
  ring

/-- `PolyBound.mul p q` dominates `p.eval n * q.eval n`. -/
theorem PolyBound.mul_le_eval (p q : PolyBound) (n : Nat) :
    p.eval n * q.eval n ≤ (p.mul q).eval n := by
  simp only [PolyBound.mul, PolyBound.eval]
  have h1 : 1 ≤ (n + 1) ^ p.deg := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (by omega)
  have hpow : (n + 1) ^ (p.deg + q.deg) = (n + 1) ^ p.deg * (n + 1) ^ q.deg :=
    Nat.pow_add _ _ _
  have ha : (n + 1) ^ p.deg ≤ (n + 1) ^ p.deg * (n + 1) ^ q.deg :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hb : (n + 1) ^ q.deg ≤ (n + 1) ^ p.deg * (n + 1) ^ q.deg :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hc : 1 ≤ (n + 1) ^ p.deg * (n + 1) ^ q.deg := Nat.mul_pos (by omega) (by omega)
  have hsum :
      (n + 1) ^ p.deg * (n + 1) ^ q.deg + (n + 1) ^ p.deg + (n + 1) ^ q.deg + 1 ≤
        4 * ((n + 1) ^ p.deg * (n + 1) ^ q.deg) := by omega
  have hmul :
      p.coeff * q.coeff *
        ((n + 1) ^ p.deg * (n + 1) ^ q.deg + (n + 1) ^ p.deg + (n + 1) ^ q.deg + 1) ≤
      p.coeff * q.coeff * (4 * ((n + 1) ^ p.deg * (n + 1) ^ q.deg)) :=
    Nat.mul_le_mul_left _ hsum
  have hlin :
      (p.coeff * (n + 1) ^ p.deg + p.coeff) * (q.coeff * (n + 1) ^ q.deg + q.coeff) =
        p.coeff * q.coeff *
          ((n + 1) ^ p.deg * (n + 1) ^ q.deg + (n + 1) ^ p.deg + (n + 1) ^ q.deg + 1) := by
    ring
  rw [hlin, hpow]
  have hrhs :
      p.coeff * q.coeff * (4 * ((n + 1) ^ p.deg * (n + 1) ^ q.deg)) =
        4 * p.coeff * q.coeff * ((n + 1) ^ p.deg * (n + 1) ^ q.deg) := by ring
  omega

/-- `PolyBound.comp p q` dominates `p.eval (q.eval n)`. -/
theorem PolyBound.comp_le_eval (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  simp only [PolyBound.comp, PolyBound.eval]
  have h1 : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (by omega)
  have hbase : q.coeff * (n + 1) ^ q.deg + q.coeff + 1 ≤ (2 * q.coeff + 1) * (n + 1) ^ q.deg := by
    have hq1 : q.coeff ≤ q.coeff * (n + 1) ^ q.deg := Nat.le_mul_of_pos_right _ (by omega)
    have hmul : (2 * q.coeff + 1) * (n + 1) ^ q.deg =
        q.coeff * (n + 1) ^ q.deg + q.coeff * (n + 1) ^ q.deg + (n + 1) ^ q.deg := by ring
    omega
  have hpow :
      (q.coeff * (n + 1) ^ q.deg + q.coeff + 1) ^ p.deg ≤
        ((2 * q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left hbase p.deg
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm q.deg p.deg] at hpow
  have hmul :
      p.coeff * (q.coeff * (n + 1) ^ q.deg + q.coeff + 1) ^ p.deg ≤
        p.coeff * ((2 * q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg)) :=
    Nat.mul_le_mul_left p.coeff hpow
  have hreg :
      p.coeff * ((2 * q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg)) =
        p.coeff * (2 * q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg) := by ring
  have hadd :
      (p.coeff * (2 * q.coeff + 1) ^ p.deg + p.coeff) * (n + 1) ^ (p.deg * q.deg) =
        p.coeff * (2 * q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg) +
        p.coeff * (n + 1) ^ (p.deg * q.deg) := by ring
  omega

/-- Every natural number is bounded by `2 ^ n`. -/
theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n :=
  Nat.le_of_lt Nat.lt_two_pow_self

/-- Every polynomial bound is bounded by its exponential lift. -/
theorem poly_le_exp (p : PolyBound) (n : Nat) : p.eval n ≤ expBound p n :=
  nat_le_two_pow (p.eval n)

/-- Product of two exponential bounds is bounded by the exponential of their sum. -/
theorem exp_mul_exp_le (p q : PolyBound) (n : Nat) :
    expBound p n * expBound q n ≤ expBound (p.add q) n := by
  unfold expBound
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by omega) (PolyBound.add_le_eval p q n)

/-- Sum of two exponential bounds is bounded by an exponential bound. -/
theorem exp_add_exp_le (p q : PolyBound) (n : Nat) :
    expBound p n + expBound q n ≤ expBound ((p.add q).add (PolyBound.const 1)) n := by
  unfold expBound
  have hp : 2 ^ p.eval n ≤ 2 ^ (p.add q).eval n :=
    Nat.pow_le_pow_right (by omega) (le_trans (Nat.le_add_right _ _) (PolyBound.add_le_eval p q n))
  have hq : 2 ^ q.eval n ≤ 2 ^ (p.add q).eval n :=
    Nat.pow_le_pow_right (by omega) (le_trans (Nat.le_add_left _ _) (PolyBound.add_le_eval p q n))
  have hsum : 2 ^ p.eval n + 2 ^ q.eval n ≤ 2 ^ ((p.add q).eval n + 1) := by
    rw [Nat.pow_succ]
    omega
  have h1 : (p.add q).eval n + 1 ≤ ((p.add q).add (PolyBound.const 1)).eval n :=
    le_trans (Nat.add_le_add_left (PolyBound.le_const_eval 1 n) _)
      (PolyBound.add_le_eval (p.add q) (PolyBound.const 1) n)
  exact le_trans hsum (Nat.pow_le_pow_right (by omega) h1)

/-- Polynomial of an exponential is bounded by a single exponential `2 ^ (r.eval n)`. -/
theorem PolyBound.expOfPoly_bound (p q : PolyBound) (n : Nat) :
    p.eval (expBound q n) ≤ expBound (p.expOfPoly q) n := by
  simp only [PolyBound.eval, expBound, PolyBound.expOfPoly]
  have hm : 2 ^ q.eval n + 1 ≤ 2 ^ (q.eval n + 1) := by
    have hpos : 1 ≤ 2 ^ q.eval n := Nat.one_le_pow _ _ (by omega)
    rw [Nat.pow_succ]
    omega
  have hpow : (2 ^ q.eval n + 1) ^ p.deg ≤ 2 ^ ((q.eval n + 1) * p.deg) := by
    calc
      (2 ^ q.eval n + 1) ^ p.deg ≤ (2 ^ (q.eval n + 1)) ^ p.deg :=
        Nat.pow_le_pow_left hm p.deg
      _ = 2 ^ ((q.eval n + 1) * p.deg) := by rw [← Nat.pow_mul]
  have h1 : 1 ≤ 2 ^ ((q.eval n + 1) * p.deg) := Nat.one_le_pow _ _ (by omega)
  have h2 : p.coeff * (2 ^ q.eval n + 1) ^ p.deg + p.coeff ≤
      (p.coeff + p.coeff) * 2 ^ ((q.eval n + 1) * p.deg) := by
    have hmul : p.coeff * (2 ^ q.eval n + 1) ^ p.deg ≤
        p.coeff * 2 ^ ((q.eval n + 1) * p.deg) := Nat.mul_le_mul_left _ hpow
    have hpc : p.coeff ≤ p.coeff * 2 ^ ((q.eval n + 1) * p.deg) :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_mul]
    omega
  have hpc2 : p.coeff + p.coeff ≤ 2 ^ (p.coeff + 1) := by
    have := nat_le_two_pow p.coeff
    rw [Nat.pow_succ]
    omega
  have h3 : (p.coeff + p.coeff) * 2 ^ ((q.eval n + 1) * p.deg) ≤
      2 ^ (p.coeff + 1 + (q.eval n + 1) * p.deg) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ hpc2
  have hexp :
      p.coeff + 1 + (q.eval n + 1) * p.deg ≤
        ((p.deg + 1) * (q.coeff + 1) + p.coeff + 1) * (n + 1) ^ q.deg +
          ((p.deg + 1) * (q.coeff + 1) + p.coeff + 1) := by
    simp only [PolyBound.eval]
    have hpow1 : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (by omega)
    have hq_le : q.coeff * (n + 1) ^ q.deg + q.coeff + 1 ≤
        (q.coeff + 1) * (n + 1) ^ q.deg + (q.coeff + 1) := by
      have : (q.coeff + 1) * (n + 1) ^ q.deg = q.coeff * (n + 1) ^ q.deg + (n + 1) ^ q.deg := by
        ring
      omega
    have hmul_le :
        (q.coeff * (n + 1) ^ q.deg + q.coeff + 1) * p.deg ≤
          ((q.coeff + 1) * (n + 1) ^ q.deg + (q.coeff + 1)) * (p.deg + 1) := by
      exact Nat.mul_le_mul hq_le (Nat.le_succ p.deg)
    have hring :
        ((q.coeff + 1) * (n + 1) ^ q.deg + (q.coeff + 1)) * (p.deg + 1) =
          (p.deg + 1) * (q.coeff + 1) * (n + 1) ^ q.deg + (p.deg + 1) * (q.coeff + 1) := by
      ring
    have hring2 :
        ((p.deg + 1) * (q.coeff + 1) + p.coeff + 1) * (n + 1) ^ q.deg =
          (p.deg + 1) * (q.coeff + 1) * (n + 1) ^ q.deg + (p.coeff + 1) * (n + 1) ^ q.deg := by
      ring
    omega
  exact le_trans (le_trans h2 h3) (Nat.pow_le_pow_right (by omega) hexp)

/-! ## Section 2: Binary Words, LSB Binary Arithmetic, and Self-Delimiting Pairing -/

/-- Binary strings `{0, 1}^*` represented as `List Bool`. -/
abbrev Word := List Bool

/-- Interprets the head bit of a word as a Boolean (defaulting to `false` on `[]`). -/
def wordToBool (w : Word) : Bool :=
  w.headD false

/-- LSB-first natural number value of a binary word. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Minimal LSB-first binary encoding of a natural number (`0 ↦ []`). -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)

/-- Fixed-width `k`-bit LSB-first binary encoding of `n mod 2^k`. -/
def natToBitsFixed : Nat → Nat → Word
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: natToBitsFixed k (n / 2)

/-- Pads or truncates a word on the right with `false` to exact length `k`. -/
def padWord (w : Word) (k : Nat) : Word :=
  w.take k ++ List.replicate (k - w.length) false

/-- `bitsToNat` is a left inverse to `natToBits`. -/
theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natToBits, bitsToNat]
    | succ m =>
      rw [natToBits]
      simp only [bitsToNat]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
      rw [ih ((m + 1) / 2) hlt]
      cases hmod : (m + 1) % 2 == 1 <;> simp_all <;> omega

/-- Length of `natToBits n` is at most `k` whenever `n < 2 ^ k`. -/
theorem natToBits_length_le_of_lt {n k : Nat} (h : n < 2 ^ k) :
    (natToBits n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simp at h; omega
    subst hn; simp [natToBits]
  | succ k ih =>
    cases n with
    | zero => simp [natToBits]
    | succ m =>
      simp only [natToBits, List.length_cons]
      have hdiv : (m + 1) / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at h
        omega
      have := ih hdiv
      omega

/-- Length of `natToBits n` is at most `n`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ n :=
  natToBits_length_le_of_lt Nat.lt_two_pow_self

/-- Length of `natToBitsFixed k n` is always `k`. -/
theorem natToBitsFixed_length (k n : Nat) : (natToBitsFixed k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToBitsFixed, ih]

/-- `bitsToNat` of `natToBitsFixed k n` equals `n % 2 ^ k`. -/
theorem bitsToNat_natToBitsFixed (k n : Nat) :
    bitsToNat (natToBitsFixed k n) = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [natToBitsFixed, bitsToNat, Nat.mod_one]
  | succ k ih =>
    simp only [natToBitsFixed, bitsToNat, ih]
    rw [Nat.pow_succ']
    have hdiv : n % (2 * 2 ^ k) = n % 2 + 2 * ((n / 2) % 2 ^ k) := by
      have h1 := Nat.mod_add_div n 2
      have h2 := Nat.mod_add_div (n / 2) (2 ^ k)
      have hlt : n % 2 + 2 * ((n / 2) % 2 ^ k) < 2 * 2 ^ k := by
        have ha : n % 2 < 2 := Nat.mod_lt _ (by omega)
        have hb : (n / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        omega
      have hdecomp : n = (n % 2 + 2 * ((n / 2) % 2 ^ k)) + 2 * 2 ^ k * ((n / 2) / 2 ^ k) := by
        linarith
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    cases hmod : (n % 2 == 1) <;> simp_all

/-- Exact round-trip `bitsToNat (natToBitsFixed k n) = n` whenever `n < 2 ^ k`. -/
theorem bitsToNat_natToBitsFixed_of_lt {k n : Nat} (h : n < 2 ^ k) :
    bitsToNat (natToBitsFixed k n) = n := by
  rw [bitsToNat_natToBitsFixed, Nat.mod_eq_of_lt h]

/-- `bitsToNat w` is strictly below `2 ^ w.length`. -/
theorem bitsToNat_lt_two_pow (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, Nat.pow_succ']
    cases b <;> simp <;> omega

/-- Exact inverse `natToBitsFixed w.length (bitsToNat w) = w` for every word `w`. -/
theorem natToBitsFixed_bitsToNat (w : Word) :
    natToBitsFixed w.length (bitsToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, bitsToNat, natToBitsFixed]
    cases b with
    | false =>
      simp [ih]
    | true =>
      have hmod : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
      have hdiv : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
      simp [hmod, hdiv, ih]

/-- Length of `padWord w k` is always `k`. -/
theorem padWord_length (w : Word) (k : Nat) : (padWord w k).length = k := by
  unfold padWord
  simp only [List.length_append, List.length_take, List.length_replicate]
  omega

/-- Appending trailing `false` bits does not change `bitsToNat`. -/
theorem bitsToNat_append_replicate_false (w : Word) (m : Nat) :
    bitsToNat (w ++ List.replicate m false) = bitsToNat w := by
  induction w with
  | nil =>
    simp only [List.nil_append]
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate, bitsToNat, ih]
  | cons b bs ih =>
    simp [bitsToNat, ih]

/-- Padding `natToBits n` to width `k` equals `natToBitsFixed k n` whenever `n < 2 ^ k`. -/
theorem padWord_natToBits_eq_fixed {k n : Nat} (h : n < 2 ^ k) :
    padWord (natToBits n) k = natToBitsFixed k n := by
  have hlen : (natToBits n).length ≤ k := natToBits_length_le_of_lt h
  have hval : bitsToNat (padWord (natToBits n) k) = n := by
    unfold padWord
    rw [List.take_of_length_le hlen, bitsToNat_append_replicate_false, bitsToNat_natToBits]
  have hplen : (padWord (natToBits n) k).length = k := padWord_length _ _
  have := natToBitsFixed_bitsToNat (padWord (natToBits n) k)
  rw [hplen, hval] at this
  exact this.symm

/-- Binary representation of `2 ^ k` as `k` zeros followed by `true`. -/
theorem bitsToNat_pow2Bin (k : Nat) :
    bitsToNat (List.replicate k false ++ [true]) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate, bitsToNat, ih, Nat.pow_succ']

/-- Prefix-doubling encoding used to make `pairWord` self-delimiting. -/
def doubleBits : Word → Word
  | [] => [false, true]
  | b :: bs => true :: b :: doubleBits bs

/-- Self-delimiting pairing of two binary words. -/
def pairWord (u v : Word) : Word :=
  doubleBits u ++ v

/-- Inverse of `pairWord`, returning `([], [])` on malformed encodings. -/
def unpairWord : Word → Word × Word
  | true :: b :: rest =>
    let (u, v) := unpairWord rest
    (b :: u, v)
  | false :: true :: rest => ([], rest)
  | _ => ([], [])

/-- Exact length of `doubleBits u`. -/
theorem doubleBits_length (u : Word) : (doubleBits u).length = 2 * u.length + 2 := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [doubleBits, ih]; omega

/-- Exact length of `pairWord u v`. -/
theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + 2 + v.length := by
  simp [pairWord, doubleBits_length]

/-- Exact round-trip `unpairWord (pairWord u v) = (u, v)`. -/
theorem unpairWord_pairWord (u v : Word) : unpairWord (pairWord u v) = (u, v) := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    simp only [pairWord, doubleBits, List.cons_append, unpairWord]
    change (b :: (unpairWord (pairWord bs v)).1, (unpairWord (pairWord bs v)).2) = (b :: bs, v)
    rw [ih]

/-- Injectivity of `pairWord`. -/
theorem pairWord_injective {u₁ v₁ u₂ v₂ : Word} (h : pairWord u₁ v₁ = pairWord u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have h' := congrArg unpairWord h
  rw [unpairWord_pairWord, unpairWord_pairWord] at h'
  exact Prod.mk.inj h'

/-- Length of both components returned by `unpairWord w` is bounded by `w.length`. -/
theorem unpairWord_length_le (w : Word) :
    (unpairWord w).1.length ≤ w.length ∧ (unpairWord w).2.length ≤ w.length := by
  match w with
  | [] => simp [unpairWord]
  | [b] => cases b <;> simp [unpairWord]
  | true :: b :: rest =>
    have ih := unpairWord_length_le rest
    simp only [unpairWord, List.length_cons]
    omega
  | false :: true :: rest =>
    simp only [unpairWord, List.length_nil, List.length_cons]
    omega
  | false :: false :: rest =>
    simp [unpairWord]

/-- Exhaustive list of all binary words of exact length `n`. -/
def wordsOfLength : Nat → List Word
  | 0 => [[]]
  | n + 1 =>
    let prev := wordsOfLength n
    prev.map (false :: ·) ++ prev.map (true :: ·)

/-- Exhaustive list of all binary words of length at most `n`. -/
def wordsUpTo : Nat → List Word
  | 0 => [[]]
  | n + 1 => wordsUpTo n ++ wordsOfLength (n + 1)

/-- Membership in `wordsOfLength n` characterizes words of exact length `n`. -/
theorem mem_wordsOfLength_iff (n : Nat) (w : Word) :
    w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [wordsOfLength, List.mem_singleton]
    constructor
    · intro h; subst h; rfl
    · intro h; exact List.eq_nil_of_length_eq_zero h
  | succ n ih =>
    simp only [wordsOfLength, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
    · intro h
      cases w with
      | nil => simp at h
      | cons b bs =>
        have hbs : bs.length = n := by simp at h; omega
        cases b
        · exact Or.inl ⟨bs, (ih bs).mpr hbs, rfl⟩
        · exact Or.inr ⟨bs, (ih bs).mpr hbs, rfl⟩

/-- Cardinality of `wordsOfLength n` is `2 ^ n`. -/
theorem wordsOfLength_length (n : Nat) : (wordsOfLength n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wordsOfLength, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Membership in `wordsUpTo n` characterizes words of length `≤ n`. -/
theorem mem_wordsUpTo_iff (n : Nat) (w : Word) :
    w ∈ wordsUpTo n ↔ w.length ≤ n := by
  induction n with
  | zero =>
    simp only [wordsUpTo, List.mem_singleton]
    constructor
    · intro h; subst h; simp
    · intro h; exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
  | succ n ih =>
    simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLength_iff]
    omega

/-- Cardinality of `wordsUpTo n` is `2 ^ (n + 1) - 1`. -/
theorem wordsUpTo_length (n : Nat) : (wordsUpTo n).length = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wordsUpTo, List.length_append, ih, wordsOfLength_length]
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.pow_succ 2 (n + 1)]
    omega

/-- Right-associated self-delimiting list encoding of words into a single `Word`. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- Length bound on `encodeWordList ws` when all elements have length `≤ m`. -/
theorem encodeWordList_length_le (ws : List Word) (m : Nat)
    (h : ∀ w ∈ ws, w.length ≤ m) :
    (encodeWordList ws).length ≤ ws.length * (2 * m + 2) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
    simp only [encodeWordList, pairWord_length, List.length_cons]
    have hw : w.length ≤ m := h w (List.mem_cons_self ..)
    have hws : (encodeWordList ws).length ≤ ws.length * (2 * m + 2) :=
      ih (fun u hu => h u (List.mem_cons_of_mem w hu))
    rw [Nat.add_mul]
    omega

/-! ## Section 3: Concrete Syntactic Clocked Oracle Machine (`ExpOracleProg`) -/

/-- Purely syntactic elementary operations on word registers (zero opaque host functions). -/
inductive WordOp where
  -- Constant binary word literal.
  | const (w : Word)
  -- Copy register `r`.
  | copy (r : Nat)
  -- Prepend literal bit `b` to register `r`.
  | pushBit (b : Bool) (r : Nat)
  -- Prepend head bit of register `rBit` to register `rWord`.
  | pushHead (rBit rWord : Nat)
  -- Drop the first bit of register `r`.
  | tail (r : Nat)
  -- Extract the 1-bit head word `[wordToBool (regs r)]`.
  | headBit (r : Nat)
  -- `[true]` if register `r` is empty, else `[false]`.
  | isEmpty (r : Nat)
  -- Boolean negation of head bit of register `r`.
  | notBit (r : Nat)
  -- Boolean conjunction of head bits of `r1` and `r2`.
  | andBit (r1 r2 : Nat)
  -- Boolean disjunction of head bits of `r1` and `r2`.
  | orBit (r1 r2 : Nat)
  -- Exact word equality `[regs r1 == regs r2]`.
  | eqWord (r1 r2 : Nat)
  -- Concatenation `regs r1 ++ regs r2`.
  | append (r1 r2 : Nat)
  -- Reverse of `regs r`.
  | rev (r : Nat)
  -- Bit lookup `[(regs rWord).getD (bitsToNat (regs rIdx)) false]`.
  | getBit (rWord rIdx : Nat)
  -- Minimal LSB binary representation of `(regs r).length`.
  | lenBits (r : Nat)
  -- Binary increment `natToBits (bitsToNat (regs r) + 1)`.
  | succBin (r : Nat)
  -- Binary addition `natToBits (bitsToNat (regs r1) + bitsToNat (regs r2))`.
  | addBin (r1 r2 : Nat)
  -- Binary truncated subtraction `natToBits (bitsToNat (regs r1) - bitsToNat (regs r2))`.
  | subBin (r1 r2 : Nat)
  -- Binary strict comparison `[bitsToNat (regs r1) < bitsToNat (regs r2)]`.
  | ltBin (r1 r2 : Nat)
  -- Binary power of two `List.replicate (bitsToNat (regs r)) false ++ [true]`.
  | pow2Bin (r : Nat)
  -- Polynomial evaluated on `(regs r).length`, returned in minimal LSB binary.
  | polyEval (p : PolyBound) (r : Nat)
  -- Polynomial evaluated on `bitsToNat (regs r)`, returned in minimal LSB binary.
  | polyEvalVal (p : PolyBound) (r : Nat)
  -- Right-pad/truncate `regs rWord` with `false` to exact length `bitsToNat (regs rLen)`.
  | padTo (rWord rLen : Nat)
  -- Prefix `(regs rWord).take (bitsToNat (regs rLen))`.
  | takeBits (rWord rLen : Nat)
  -- Suffix `(regs rWord).drop (bitsToNat (regs rLen))`.
  | dropBits (rWord rLen : Nat)
  -- Self-delimiting pairing `pairWord (regs r1) (regs r2)`.
  | pair (r1 r2 : Nat)
  -- First component of `unpairWord (regs r)`.
  | unpairFst (r : Nat)
  -- Second component of `unpairWord (regs r)`.
  | unpairSnd (r : Nat)
  deriving DecidableEq, Repr

/-- Concrete syntactic clocked deterministic oracle register program. -/
inductive ExpOracleProg where
  -- No-op instruction.
  | skip
  -- Compute `op` and write the resulting word into register `dst`.
  | assign (dst : Nat) (op : WordOp)
  -- Query the oracle on `regs src` and write the 1-bit reply into register `dst`.
  | query (dst : Nat) (src : Nat)
  -- Sequential composition `p1 ; p2`.
  | seq (p1 p2 : ExpOracleProg)
  -- Conditional branch on `wordToBool (regs condReg)`.
  | ite (condReg : Nat) (tBranch fBranch : ExpOracleProg)
  -- Bounded deterministic loop repeating `body` exactly `bitsToNat (regs boundReg)` times.
  | loop (boundReg : Nat) (body : ExpOracleProg)
  deriving DecidableEq, Repr

/-- Register file mapping register indices to binary words. -/
abbrev Regs := Nat → Word

/-- Pointwise update of a register file at index `dst`. -/
def regUpdate (regs : Regs) (dst : Nat) (w : Word) : Regs :=
  fun r => if r = dst then w else regs r

/-- Initial register state for a standard (advice-free) input word `x`. -/
def initRegs (x : Word) : Regs :=
  fun r => if r = 0 then x else []

/-- Initial register state for an advice-augmented input `(x, a)`. -/
def initRegsAdv (x a : Word) : Regs :=
  fun r => if r = 0 then x else if r = 1 then a else []

/-- Empty oracle returning `false` on every query. -/
def emptyOracle : Word → Bool :=
  fun _ => false

/-- Evaluates a syntactic `WordOp` on register state `regs`. -/
def evalWordOp (op : WordOp) (regs : Regs) : Word :=
  match op with
  | .const w => w
  | .copy r => regs r
  | .pushBit b r => b :: regs r
  | .pushHead rBit rWord => wordToBool (regs rBit) :: regs rWord
  | .tail r => (regs r).tail
  | .headBit r => [wordToBool (regs r)]
  | .isEmpty r => [regs r == []]
  | .notBit r => [!wordToBool (regs r)]
  | .andBit r1 r2 => [wordToBool (regs r1) && wordToBool (regs r2)]
  | .orBit r1 r2 => [wordToBool (regs r1) || wordToBool (regs r2)]
  | .eqWord r1 r2 => [regs r1 == regs r2]
  | .append r1 r2 => regs r1 ++ regs r2
  | .rev r => (regs r).reverse
  | .getBit rWord rIdx => [(regs rWord).getD (bitsToNat (regs rIdx)) false]
  | .lenBits r => natToBits (regs r).length
  | .succBin r => natToBits (bitsToNat (regs r) + 1)
  | .addBin r1 r2 => natToBits (bitsToNat (regs r1) + bitsToNat (regs r2))
  | .subBin r1 r2 => natToBits (bitsToNat (regs r1) - bitsToNat (regs r2))
  | .ltBin r1 r2 => [decide (bitsToNat (regs r1) < bitsToNat (regs r2))]
  | .pow2Bin r => List.replicate (bitsToNat (regs r)) false ++ [true]
  | .polyEval p r => natToBits (p.eval (regs r).length)
  | .polyEvalVal p r => natToBits (p.eval (bitsToNat (regs r)))
  | .padTo rWord rLen => padWord (regs rWord) (bitsToNat (regs rLen))
  | .takeBits rWord rLen => (regs rWord).take (bitsToNat (regs rLen))
  | .dropBits rWord rLen => (regs rWord).drop (bitsToNat (regs rLen))
  | .pair r1 r2 => pairWord (regs r1) (regs r2)
  | .unpairFst r => (unpairWord (regs r)).1
  | .unpairSnd r => (unpairWord (regs r)).2

/-- Input-length accounting for a `WordOp`. -/
def wordOpInputLen (op : WordOp) (regs : Regs) : Nat :=
  match op with
  | .const _ => 0
  | .copy r | .pushBit _ r | .tail r | .headBit r | .isEmpty r | .notBit r
  | .rev r | .lenBits r | .succBin r | .pow2Bin r | .polyEval _ r | .polyEvalVal _ r
  | .unpairFst r | .unpairSnd r => (regs r).length
  | .pushHead r1 r2 | .andBit r1 r2 | .orBit r1 r2 | .eqWord r1 r2
  | .append r1 r2 | .getBit r1 r2 | .addBin r1 r2 | .subBin r1 r2
  | .ltBin r1 r2 | .padTo r1 r2 | .takeBits r1 r2 | .dropBits r1 r2
  | .pair r1 r2 => (regs r1).length + (regs r2).length

/-- Explicit step cost of a `WordOp`: always at least `|output| + |inputs| + 1 ≥ 1`. -/
def wordOpCost (op : WordOp) (regs : Regs) : Nat :=
  (evalWordOp op regs).length + wordOpInputLen op regs + 1

/-- Iterates an execution function `k` times, accumulating total step cost and query index. -/
def execLoop (stepFn : Regs → Nat → Regs × Nat × Nat) :
    Nat → Regs → Nat → Regs × Nat × Nat
  | 0, regs, qIdx => (regs, 0, qIdx)
  | k + 1, regs, qIdx =>
    let r1 := stepFn regs qIdx
    let r2 := execLoop stepFn k r1.1 r1.2.2
    (r2.1, r1.2.1 + r2.2.1, r2.2.2)

/-- Step-indexed deterministic execution of `p` against an oracle reply stream `R : Nat → Word → Bool`,
returning `(finalRegs, stepsUsed, nextQueryIdx)`. -/
def execProgStep (R : Nat → Word → Bool) (p : ExpOracleProg) (regs : Regs) (qIdx : Nat) :
    Regs × Nat × Nat :=
  match p with
  | .skip => (regs, 1, qIdx)
  | .assign dst op =>
    (regUpdate regs dst (evalWordOp op regs), wordOpCost op regs, qIdx)
  | .query dst src =>
    let q := regs src
    (regUpdate regs dst [R qIdx q], q.length + 1, qIdx + 1)
  | .seq p1 p2 =>
    let r1 := execProgStep R p1 regs qIdx
    let r2 := execProgStep R p2 r1.1 r1.2.2
    (r2.1, r1.2.1 + r2.2.1, r2.2.2)
  | .ite condReg tBranch fBranch =>
    if wordToBool (regs condReg) then
      let r1 := execProgStep R tBranch regs qIdx
      (r1.1, r1.2.1 + 1, r1.2.2)
    else
      let r1 := execProgStep R fBranch regs qIdx
      (r1.1, r1.2.1 + 1, r1.2.2)
  | .loop boundReg body =>
    let k := bitsToNat (regs boundReg)
    let r1 := execLoop (execProgStep R body) k regs qIdx
    (r1.1, r1.2.1 + (regs boundReg).length + 1, r1.2.2)

/-- Final register file of `execProgStep`. -/
def execRegsStep (R : Nat → Word → Bool) (p : ExpOracleProg) (regs : Regs) (qIdx : Nat) : Regs :=
  (execProgStep R p regs qIdx).1

/-- Total step cost of `execProgStep`. -/
def execCostStep (R : Nat → Word → Bool) (p : ExpOracleProg) (regs : Regs) (qIdx : Nat) : Nat :=
  (execProgStep R p regs qIdx).2.1

/-- Final query counter of `execProgStep`. -/
def execNextQStep (R : Nat → Word → Bool) (p : ExpOracleProg) (regs : Regs) (qIdx : Nat) : Nat :=
  (execProgStep R p regs qIdx).2.2

/-- Static-oracle execution of `p` against `O : Word → Bool`. -/
def execProg (O : Word → Bool) (p : ExpOracleProg) (regs : Regs) : Regs × Nat :=
  let res := execProgStep (fun _ q => O q) p regs 0
  (res.1, res.2.1)

/-- Clocked execution returning `some (output bit)` iff `execCost ≤ clock`, else `none`. -/
def runExpProg (O : Word → Bool) (p : ExpOracleProg) (x : Word) (clock : Nat) : Option Bool :=
  let (regs, cost) := execProg O p (initRegs x)
  if cost ≤ clock then some (wordToBool (regs 0)) else none

/-- Syntactic predicate checking that `p` contains no `.query` instructions. -/
def ExpOracleProg.oracleFree : ExpOracleProg → Bool
  | .skip => true
  | .assign _ _ => true
  | .query _ _ => false
  | .seq p1 p2 => p1.oracleFree && p2.oracleFree
  | .ite _ t f => t.oracleFree && f.oracleFree
  | .loop _ body => body.oracleFree

/-- Strict upper bound on all register indices read by a `WordOp`. -/
def WordOp.maxReg : WordOp → Nat
  | .const _ => 0
  | .copy r | .pushBit _ r | .tail r | .headBit r | .isEmpty r | .notBit r
  | .rev r | .lenBits r | .succBin r | .pow2Bin r | .polyEval _ r | .polyEvalVal _ r
  | .unpairFst r | .unpairSnd r => r + 1
  | .pushHead r1 r2 | .andBit r1 r2 | .orBit r1 r2 | .eqWord r1 r2
  | .append r1 r2 | .getBit r1 r2 | .addBin r1 r2 | .subBin r1 r2
  | .ltBin r1 r2 | .padTo r1 r2 | .takeBits r1 r2 | .dropBits r1 r2
  | .pair r1 r2 => max r1 r2 + 1

/-- Strict upper bound on all register indices read or written by an `ExpOracleProg`. -/
def ExpOracleProg.maxReg : ExpOracleProg → Nat
  | .skip => 0
  | .assign dst op => max (dst + 1) op.maxReg
  | .query dst src => max dst src + 1
  | .seq p1 p2 => max p1.maxReg p2.maxReg
  | .ite c t f => max (c + 1) (max t.maxReg f.maxReg)
  | .loop b body => max (b + 1) body.maxReg

/-- Shifts every register reference inside a `WordOp` upward by `off`. -/
def WordOp.shiftRegs (off : Nat) : WordOp → WordOp
  | .const w => .const w
  | .copy r => .copy (r + off)
  | .pushBit b r => .pushBit b (r + off)
  | .pushHead r1 r2 => .pushHead (r1 + off) (r2 + off)
  | .tail r => .tail (r + off)
  | .headBit r => .headBit (r + off)
  | .isEmpty r => .isEmpty (r + off)
  | .notBit r => .notBit (r + off)
  | .andBit r1 r2 => .andBit (r1 + off) (r2 + off)
  | .orBit r1 r2 => .orBit (r1 + off) (r2 + off)
  | .eqWord r1 r2 => .eqWord (r1 + off) (r2 + off)
  | .append r1 r2 => .append (r1 + off) (r2 + off)
  | .rev r => .rev (r + off)
  | .getBit r1 r2 => .getBit (r1 + off) (r2 + off)
  | .lenBits r => .lenBits (r + off)
  | .succBin r => .succBin (r + off)
  | .addBin r1 r2 => .addBin (r1 + off) (r2 + off)
  | .subBin r1 r2 => .subBin (r1 + off) (r2 + off)
  | .ltBin r1 r2 => .ltBin (r1 + off) (r2 + off)
  | .pow2Bin r => .pow2Bin (r + off)
  | .polyEval p r => .polyEval p (r + off)
  | .polyEvalVal p r => .polyEvalVal p (r + off)
  | .padTo r1 r2 => .padTo (r1 + off) (r2 + off)
  | .takeBits r1 r2 => .takeBits (r1 + off) (r2 + off)
  | .dropBits r1 r2 => .dropBits (r1 + off) (r2 + off)
  | .pair r1 r2 => .pair (r1 + off) (r2 + off)
  | .unpairFst r => .unpairFst (r + off)
  | .unpairSnd r => .unpairSnd (r + off)

/-- Shifts every register reference inside an `ExpOracleProg` upward by `off`. -/
def ExpOracleProg.shiftRegs (off : Nat) : ExpOracleProg → ExpOracleProg
  | .skip => .skip
  | .assign dst op => .assign (dst + off) (op.shiftRegs off)
  | .query dst src => .query (dst + off) (src + off)
  | .seq p1 p2 => .seq (p1.shiftRegs off) (p2.shiftRegs off)
  | .ite c t f => .ite (c + off) (t.shiftRegs off) (f.shiftRegs off)
  | .loop b body => .loop (b + off) (body.shiftRegs off)

/-- Replaces every `.query dst src` node inside `p` with the inline handler `H dst src`. -/
def ExpOracleProg.replaceOracle (H : Nat → Nat → ExpOracleProg) :
    ExpOracleProg → ExpOracleProg
  | .skip => .skip
  | .assign dst op => .assign dst op
  | .query dst src => H dst src
  | .seq p1 p2 => .seq (p1.replaceOracle H) (p2.replaceOracle H)
  | .ite c t f => .ite c (t.replaceOracle H) (f.replaceOracle H)
  | .loop b body => .loop b (body.replaceOracle H)

/-- Sequential composition of a list of programs. -/
def seqList : List ExpOracleProg → ExpOracleProg
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (seqList ps)

/-- Every `ExpOracleProg` execution costs at least `1` step. -/
theorem execCostStep_pos (R : Nat → Word → Bool) (p : ExpOracleProg) (regs : Regs) (qIdx : Nat) :
    1 ≤ execCostStep R p regs qIdx := by
  induction p generalizing regs qIdx with
  | skip => simp [execCostStep, execProgStep]
  | assign dst op => simp [execCostStep, execProgStep, wordOpCost]
  | query dst src => simp [execCostStep, execProgStep]
  | seq p1 p2 ih1 ih2 =>
    simp only [execCostStep, execProgStep]
    have h1 := ih1 regs qIdx
    have h2 := ih2 (execProgStep R p1 regs qIdx).1 (execProgStep R p1 regs qIdx).2.2
    simp only [execCostStep] at h1 h2
    omega
  | ite c t f _ _ =>
    simp only [execCostStep, execProgStep]
    split <;> dsimp <;> omega
  | loop b body _ =>
    simp only [execCostStep, execProgStep]
    omega

/-- Query index never decreases during `execLoop`. -/
theorem execLoop_nextQ_ge (f : Regs → Nat → Regs × Nat × Nat)
    (hf : ∀ regs q, q ≤ (f regs q).2.2) (k : Nat) (regs : Regs) (q : Nat) :
    q ≤ (execLoop f k regs q).2.2 := by
  induction k generalizing regs q with
  | zero => simp [execLoop]
  | succ k ih =>
    simp only [execLoop]
    exact le_trans (hf regs q) (ih _ _)

/-- Query index never decreases during `execProgStep`. -/
theorem execNextQStep_ge (R : Nat → Word → Bool) (p : ExpOracleProg) (regs : Regs) (q : Nat) :
    q ≤ execNextQStep R p regs q := by
  induction p generalizing regs q with
  | skip => simp [execNextQStep, execProgStep]
  | assign _ _ => simp [execNextQStep, execProgStep]
  | query _ _ => simp [execNextQStep, execProgStep]
  | seq p1 p2 ih1 ih2 =>
    simp only [execNextQStep, execProgStep]
    exact le_trans (ih1 regs q) (ih2 _ _)
  | ite c t f iht ihf =>
    simp only [execNextQStep, execProgStep]
    split
    · exact iht regs q
    · exact ihf regs q
  | loop b body ih =>
    simp only [execNextQStep, execProgStep]
    exact execLoop_nextQ_ge (execProgStep R body) ih _ regs q

/-- `shiftRegs` preserves oracle-freedom. -/
theorem shiftRegs_oracleFree (off : Nat) (p : ExpOracleProg) :
    (p.shiftRegs off).oracleFree = p.oracleFree := by
  induction p with
  | skip => rfl
  | assign _ _ => rfl
  | query _ _ => rfl
  | seq p1 p2 ih1 ih2 => simp [ExpOracleProg.shiftRegs, ExpOracleProg.oracleFree, ih1, ih2]
  | ite c t f iht ihf => simp [ExpOracleProg.shiftRegs, ExpOracleProg.oracleFree, iht, ihf]
  | loop b body ih => simp [ExpOracleProg.shiftRegs, ExpOracleProg.oracleFree, ih]

/-- `replaceOracle` with oracle-free handlers yields an oracle-free program. -/
theorem replaceOracle_oracleFree (H : Nat → Nat → ExpOracleProg)
    (hH : ∀ dst src, (H dst src).oracleFree = true) (p : ExpOracleProg) :
    (p.replaceOracle H).oracleFree = true := by
  induction p with
  | skip => rfl
  | assign _ _ => rfl
  | query dst src => exact hH dst src
  | seq p1 p2 ih1 ih2 => simp [ExpOracleProg.replaceOracle, ExpOracleProg.oracleFree, ih1, ih2]
  | ite c t f iht ihf => simp [ExpOracleProg.replaceOracle, ExpOracleProg.oracleFree, iht, ihf]
  | loop b body ih => simp [ExpOracleProg.replaceOracle, ExpOracleProg.oracleFree, ih]

/-- Oracle-free programs produce identical execution under any two oracle streams. -/
theorem execProgStep_oracleFree (R₁ R₂ : Nat → Word → Bool) (p : ExpOracleProg)
    (hfree : p.oracleFree = true) (regs : Regs) (qIdx : Nat) :
    execProgStep R₁ p regs qIdx = execProgStep R₂ p regs qIdx := by
  induction p generalizing regs qIdx with
  | skip => rfl
  | assign _ _ => rfl
  | query _ _ => simp [ExpOracleProg.oracleFree] at hfree
  | seq p1 p2 ih1 ih2 =>
    simp only [ExpOracleProg.oracleFree, Bool.and_eq_true] at hfree
    simp only [execProgStep, ih1 hfree.1 regs qIdx]
    rw [ih2 hfree.2]
  | ite c t f iht ihf =>
    simp only [ExpOracleProg.oracleFree, Bool.and_eq_true] at hfree
    simp only [execProgStep]
    split
    · rw [iht hfree.1]
    · rw [ihf hfree.2]
  | loop b body ih =>
    simp only [ExpOracleProg.oracleFree] at hfree
    simp only [execProgStep]
    have hloop : ∀ k r q, execLoop (execProgStep R₁ body) k r q =
        execLoop (execProgStep R₂ body) k r q := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ihk =>
        intro r q
        simp only [execLoop, ih hfree r q]
        rw [ihk]
    rw [hloop]

/-- `evalWordOp` depends only on registers strictly below `op.maxReg`. -/
theorem evalWordOp_congr (op : WordOp) {regs₁ regs₂ : Regs}
    (h : ∀ r < op.maxReg, regs₁ r = regs₂ r) :
    evalWordOp op regs₁ = evalWordOp op regs₂ := by
  cases op <;> simp only [evalWordOp, WordOp.maxReg] at * <;>
    repeat (rw [h _ (by omega)])

/-- `wordOpCost` depends only on registers strictly below `op.maxReg`. -/
theorem wordOpCost_congr (op : WordOp) {regs₁ regs₂ : Regs}
    (h : ∀ r < op.maxReg, regs₁ r = regs₂ r) :
    wordOpCost op regs₁ = wordOpCost op regs₂ := by
  unfold wordOpCost
  rw [evalWordOp_congr op h]
  cases op <;> simp only [wordOpInputLen, WordOp.maxReg] at * <;>
    repeat (rw [h _ (by omega)])

/-- Shifted `evalWordOp` equals unshifted `evalWordOp` on shifted register view. -/
theorem evalWordOp_shiftRegs (off : Nat) (op : WordOp) (regs : Regs) :
    evalWordOp (op.shiftRegs off) regs = evalWordOp op (fun r => regs (r + off)) := by
  cases op <;> rfl

/-- Shifted `wordOpCost` equals unshifted `wordOpCost` on shifted register view. -/
theorem wordOpCost_shiftRegs (off : Nat) (op : WordOp) (regs : Regs) :
    wordOpCost (op.shiftRegs off) regs = wordOpCost op (fun r => regs (r + off)) := by
  unfold wordOpCost
  rw [evalWordOp_shiftRegs]
  cases op <;> rfl

/-- Register-disjoint framing for `shiftRegs`: shifting `p` by `off` leaves all registers `< off`
untouched, computes exact shifted outputs for registers `≥ off`, and preserves step cost and query
counter. -/
theorem execProgStep_shiftRegs (R : Nat → Word → Bool) (off : Nat) (p : ExpOracleProg)
    (regs : Regs) (qIdx : Nat) :
    let res := execProgStep R p (fun r => regs (r + off)) qIdx
    let resS := execProgStep R (p.shiftRegs off) regs qIdx
    (∀ r < off, resS.1 r = regs r) ∧
    (∀ r, resS.1 (r + off) = res.1 r) ∧
    resS.2.1 = res.2.1 ∧
    resS.2.2 = res.2.2 := by
  induction p generalizing regs qIdx with
  | skip =>
    refine ⟨fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩
  | assign dst op =>
    simp only [ExpOracleProg.shiftRegs, execProgStep, regUpdate, evalWordOp_shiftRegs,
      wordOpCost_shiftRegs]
    refine ⟨?_, ?_, trivial, trivial⟩
    · intro r hr
      have hne : r ≠ dst + off := by omega
      simp [hne]
    · intro r
      by_cases h : r = dst
      · subst h; simp
      · simp [h]
  | query dst src =>
    simp only [ExpOracleProg.shiftRegs, execProgStep, regUpdate]
    refine ⟨?_, ?_, trivial, trivial⟩
    · intro r hr
      have hne : r ≠ dst + off := by omega
      simp [hne]
    · intro r
      by_cases h : r = dst
      · subst h; simp
      · simp [h]
  | seq p1 p2 ih1 ih2 =>
    simp only [ExpOracleProg.shiftRegs, execProgStep]
    have h1 := ih1 regs qIdx
    rcases h1 with ⟨h1lo, h1hi, h1c, h1q⟩
    have hview : (fun r => (execProgStep R (p1.shiftRegs off) regs qIdx).1 (r + off)) =
        (execProgStep R p1 (fun r => regs (r + off)) qIdx).1 := funext h1hi
    have h2 := ih2 (execProgStep R (p1.shiftRegs off) regs qIdx).1
      (execProgStep R (p1.shiftRegs off) regs qIdx).2.2
    rw [hview] at h2
    rw [h1q] at h2 ⊢
    rcases h2 with ⟨h2lo, h2hi, h2c, h2q⟩
    refine ⟨fun r hr => by rw [h2lo r hr, h1lo r hr], h2hi, by omega, h2q⟩
  | ite c t f iht ihf =>
    simp only [ExpOracleProg.shiftRegs, execProgStep]
    by_cases hc : wordToBool (regs (c + off)) = true
    · simp only [hc, ite_true]
      have ht := iht regs qIdx
      rcases ht with ⟨hlo, hhi, hcost, hq⟩
      exact ⟨hlo, hhi, by omega, hq⟩
    · simp only [hc, Bool.false_eq_true, ite_false]
      have hf := ihf regs qIdx
      rcases hf with ⟨hlo, hhi, hcost, hq⟩
      exact ⟨hlo, hhi, by omega, hq⟩
  | loop b body ih =>
    simp only [ExpOracleProg.shiftRegs, execProgStep]
    suffices hloop : ∀ k r q,
        let resL := execLoop (execProgStep R body) k (fun i => r (i + off)) q
        let resLS := execLoop (execProgStep R (body.shiftRegs off)) k r q
        (∀ i < off, resLS.1 i = r i) ∧
        (∀ i, resLS.1 (i + off) = resL.1 i) ∧
        resLS.2.1 = resL.2.1 ∧
        resLS.2.2 = resL.2.2 by
      have hl := hloop (bitsToNat (regs (b + off))) regs qIdx
      rcases hl with ⟨hlo, hhi, hc, hq⟩
      exact ⟨hlo, hhi, by omega, hq⟩
    intro k
    induction k with
    | zero =>
      intro r q
      exact ⟨fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩
    | succ k ihk =>
      intro r q
      simp only [execLoop]
      have h1 := ih r q
      rcases h1 with ⟨h1lo, h1hi, h1c, h1q⟩
      have hview : (fun i => (execProgStep R (body.shiftRegs off) r q).1 (i + off)) =
          (execProgStep R body (fun i => r (i + off)) q).1 := funext h1hi
      have h2 := ihk (execProgStep R (body.shiftRegs off) r q).1
        (execProgStep R (body.shiftRegs off) r q).2.2
      rw [hview] at h2
      rw [h1q] at h2 ⊢
      rcases h2 with ⟨h2lo, h2hi, h2c, h2q⟩
      exact ⟨fun i hi => by rw [h2lo i hi, h1lo i hi], h2hi, by omega, h2q⟩

/-- **Uniform Inline Oracle Replacement Simulation Theorem:**
If `p` only touches registers `< off`, and handler `H dst src` preserves an invariant `Inv` on
registers + query index while simulating reply `simReply q (regs src)` into `dst` (without
modifying other registers `< off`) within step cost `C` whenever `(regs src).length < B`, then
`p.replaceOracle H` reproduces `p` bit-for-bit on all registers `< off` under `simReply` with
total cost at most `execCostStep simReply p regs q₀ * (C + 1)`. -/
theorem execProgStep_replaceOracle_sim
    (R simReply : Nat → Word → Bool)
    (H : Nat → Nat → ExpOracleProg)
    (off B C : Nat)
    (Inv : Regs → Nat → Prop)
    (hInvFrame : ∀ regs₁ regs₂ q, (∀ r ≥ off, regs₁ r = regs₂ r) → Inv regs₁ q → Inv regs₂ q)
    (hH : ∀ dst src regs q rIdx,
      dst < off → src < off → Inv regs q → (regs src).length < B →
      let res := execProgStep R (H dst src) regs rIdx
      Inv res.1 (q + 1) ∧
      (∀ r < off, res.1 r = regUpdate regs dst [simReply q (regs src)] r) ∧
      res.2.1 ≤ C)
    (p : ExpOracleProg)
    (hp : p.maxReg ≤ off)
    (regs regs' : Regs) (q₀ rIdx₀ : Nat)
    (hInv : Inv regs' q₀)
    (hAgree : ∀ r < off, regs' r = regs r)
    (hCost : execCostStep simReply p regs q₀ ≤ B) :
    let resSim := execProgStep simReply p regs q₀
    let resRep := execProgStep R (p.replaceOracle H) regs' rIdx₀
    Inv resRep.1 resSim.2.2 ∧
    (∀ r < off, resRep.1 r = resSim.1 r) ∧
    resRep.2.1 ≤ resSim.2.1 * (C + 1) := by
  induction p generalizing regs regs' q₀ rIdx₀ with
  | skip =>
    simp only [ExpOracleProg.replaceOracle, execProgStep]
    exact ⟨hInv, hAgree, by omega⟩
  | assign dst op =>
    simp only [ExpOracleProg.maxReg] at hp
    have hdst : dst < off := by omega
    have hop : op.maxReg ≤ off := by omega
    have heval : evalWordOp op regs' = evalWordOp op regs :=
      evalWordOp_congr op (fun r hr => hAgree r (lt_of_lt_of_le hr hop))
    have hwc : wordOpCost op regs' = wordOpCost op regs :=
      wordOpCost_congr op (fun r hr => hAgree r (lt_of_lt_of_le hr hop))
    simp only [ExpOracleProg.replaceOracle, execProgStep, heval, hwc]
    refine ⟨?_, ?_, ?_⟩
    · apply hInvFrame regs' _ q₀ _ hInv
      intro r hr
      simp [regUpdate, show r ≠ dst by omega]
    · intro r hr
      by_cases heq : r = dst
      · subst heq; simp [regUpdate]
      · simp [regUpdate, heq, hAgree r hr]
    · exact Nat.le_mul_of_pos_right _ (by omega)
  | query dst src =>
    simp only [ExpOracleProg.maxReg] at hp
    have hdst : dst < off := by omega
    have hsrc : src < off := by omega
    have hqeq : regs' src = regs src := hAgree src hsrc
    simp only [execCostStep, execProgStep] at hCost
    have hqlen : (regs' src).length < B := by rw [hqeq]; omega
    have hh := hH dst src regs' q₀ rIdx₀ hdst hsrc hInv hqlen
    rcases hh with ⟨hInv', hAg', hC'⟩
    simp only [ExpOracleProg.replaceOracle, execProgStep]
    refine ⟨hInv', ?_, ?_⟩
    · intro r hr
      rw [hAg' r hr, hqeq]
      by_cases heq : r = dst
      · subst heq; simp [regUpdate]
      · simp [regUpdate, heq, hAgree r hr]
    · have h1 : 1 * (C + 1) ≤ ((regs src).length + 1) * (C + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  | seq p1 p2 ih1 ih2 =>
    simp only [ExpOracleProg.maxReg] at hp
    simp only [execCostStep, execProgStep] at hCost
    have h1 := ih1 (by omega) regs regs' q₀ rIdx₀ hInv hAgree (by simp [execCostStep]; omega)
    rcases h1 with ⟨hInv1, hAg1, hC1⟩
    have h2 := ih2 (by omega)
      (execProgStep simReply p1 regs q₀).1
      (execProgStep R (p1.replaceOracle H) regs' rIdx₀).1
      (execProgStep simReply p1 regs q₀).2.2
      (execProgStep R (p1.replaceOracle H) regs' rIdx₀).2.2
      hInv1 hAg1 (by simp [execCostStep]; omega)
    rcases h2 with ⟨hInv2, hAg2, hC2⟩
    simp only [ExpOracleProg.replaceOracle, execProgStep]
    refine ⟨hInv2, hAg2, ?_⟩
    rw [Nat.add_mul]
    omega
  | ite c t f iht ihf =>
    simp only [ExpOracleProg.maxReg] at hp
    have hc : regs' c = regs c := hAgree c (by omega)
    simp only [execCostStep, execProgStep] at hCost
    simp only [ExpOracleProg.replaceOracle, execProgStep, hc]
    by_cases hcond : wordToBool (regs c) = true
    · simp only [hcond, ite_true] at hCost ⊢
      have ht := iht (by omega) regs regs' q₀ rIdx₀ hInv hAgree (by simp [execCostStep]; omega)
      rcases ht with ⟨hInv1, hAg1, hC1⟩
      refine ⟨hInv1, hAg1, ?_⟩
      rw [Nat.add_mul]
      omega
    · simp only [hcond, Bool.false_eq_true, ite_false] at hCost ⊢
      have hf := ihf (by omega) regs regs' q₀ rIdx₀ hInv hAgree (by simp [execCostStep]; omega)
      rcases hf with ⟨hInv1, hAg1, hC1⟩
      refine ⟨hInv1, hAg1, ?_⟩
      rw [Nat.add_mul]
      omega
  | loop b body ih =>
    simp only [ExpOracleProg.maxReg] at hp
    have hb : regs' b = regs b := hAgree b (by omega)
    simp only [execCostStep, execProgStep] at hCost
    simp only [ExpOracleProg.replaceOracle, execProgStep, hb]
    suffices hloop : ∀ k r r' q ri,
        Inv r' q →
        (∀ i < off, r' i = r i) →
        (execLoop (execProgStep simReply body) k r q).2.1 ≤ B →
        let resL := execLoop (execProgStep simReply body) k r q
        let resR := execLoop (execProgStep R (body.replaceOracle H)) k r' ri
        Inv resR.1 resL.2.2 ∧
        (∀ i < off, resR.1 i = resL.1 i) ∧
        resR.2.1 ≤ resL.2.1 * (C + 1) by
      have hl := hloop (bitsToNat (regs b)) regs regs' q₀ rIdx₀ hInv hAgree (by omega)
      rcases hl with ⟨hInvL, hAgL, hCL⟩
      refine ⟨hInvL, hAgL, ?_⟩
      have hblen : (regs b).length + 1 ≤ ((regs b).length + 1) * (C + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hmul :
          ((execLoop (execProgStep simReply body) (bitsToNat (regs b)) regs q₀).2.1 +
              (regs b).length + 1) * (C + 1) =
            (execLoop (execProgStep simReply body) (bitsToNat (regs b)) regs q₀).2.1 * (C + 1) +
              ((regs b).length + 1) * (C + 1) := by ring
      omega
    intro k
    induction k with
    | zero =>
      intro r r' q ri hI hA _
      exact ⟨hI, hA, by simp [execLoop]⟩
    | succ k ihk =>
      intro r r' q ri hI hA hB
      simp only [execLoop] at hB ⊢
      have h1 := ih (by omega) r r' q ri hI hA (by simp [execCostStep]; omega)
      rcases h1 with ⟨hI1, hA1, hC1⟩
      have h2 := ihk
        (execProgStep simReply body r q).1
        (execProgStep R (body.replaceOracle H) r' ri).1
        (execProgStep simReply body r q).2.2
        (execProgStep R (body.replaceOracle H) r' ri).2.2
        hI1 hA1 (by omega)
      rcases h2 with ⟨hI2, hA2, hC2⟩
      refine ⟨hI2, hA2, ?_⟩
      rw [Nat.add_mul]
      omega

/-- Register congruence: if two register files agree on all registers `< p.maxReg`, then
`execProgStep` produces the exact same values on `< p.maxReg`, the same step cost, and the
same next query counter. -/
theorem execProgStep_congr_regs (R : Nat → Word → Bool) (p : ExpOracleProg) {off : Nat}
    (hp : p.maxReg ≤ off) {regs₁ regs₂ : Regs} (h : ∀ r < off, regs₁ r = regs₂ r) (q : Nat) :
    let r1 := execProgStep R p regs₁ q
    let r2 := execProgStep R p regs₂ q
    (∀ i < off, r1.1 i = r2.1 i) ∧ r1.2.1 = r2.2.1 ∧ r1.2.2 = r2.2.2 := by
  induction p generalizing regs₁ regs₂ q with
  | skip => exact ⟨h, rfl, rfl⟩
  | assign dst op =>
    simp only [ExpOracleProg.maxReg] at hp
    have hev : evalWordOp op regs₁ = evalWordOp op regs₂ :=
      evalWordOp_congr op (fun r hr => h r (lt_of_lt_of_le hr (by omega)))
    have hwc : wordOpCost op regs₁ = wordOpCost op regs₂ :=
      wordOpCost_congr op (fun r hr => h r (lt_of_lt_of_le hr (by omega)))
    simp only [execProgStep, hev, hwc]
    refine ⟨?_, trivial, trivial⟩
    intro i hi
    by_cases heq : i = dst
    · subst heq; simp [regUpdate]
    · simp [regUpdate, heq, h i hi]
  | query dst src =>
    simp only [ExpOracleProg.maxReg] at hp
    have hsrc : regs₁ src = regs₂ src := h src (by omega)
    simp only [execProgStep, hsrc]
    refine ⟨?_, trivial, trivial⟩
    intro i hi
    by_cases heq : i = dst
    · subst heq; simp [regUpdate]
    · simp [regUpdate, heq, h i hi]
  | seq p1 p2 ih1 ih2 =>
    simp only [ExpOracleProg.maxReg] at hp
    have h1 := ih1 (by omega) h q
    rcases h1 with ⟨h1r, h1c, h1q⟩
    have h2 := ih2 (by omega) h1r (execProgStep R p1 regs₁ q).2.2
    rw [h1q] at h2
    rcases h2 with ⟨h2r, h2c, h2q⟩
    simp only [execProgStep, h1q]
    exact ⟨h2r, by omega, h2q⟩
  | ite c t f iht ihf =>
    simp only [ExpOracleProg.maxReg] at hp
    have hc : regs₁ c = regs₂ c := h c (by omega)
    simp only [execProgStep, hc]
    by_cases hb : wordToBool (regs₂ c) = true
    · simp only [hb, ite_true]
      have ht := iht (by omega) h q
      rcases ht with ⟨htr, htc, htq⟩
      exact ⟨htr, by omega, htq⟩
    · simp only [hb, Bool.false_eq_true, ite_false]
      have hf := ihf (by omega) h q
      rcases hf with ⟨hfr, hfc, hfq⟩
      exact ⟨hfr, by omega, hfq⟩
  | loop b body ih =>
    simp only [ExpOracleProg.maxReg] at hp
    have hb : regs₁ b = regs₂ b := h b (by omega)
    simp only [execProgStep, hb]
    suffices hloop : ∀ k r₁ r₂ q₀, (∀ i < off, r₁ i = r₂ i) →
        let l1 := execLoop (execProgStep R body) k r₁ q₀
        let l2 := execLoop (execProgStep R body) k r₂ q₀
        (∀ i < off, l1.1 i = l2.1 i) ∧ l1.2.1 = l2.2.1 ∧ l1.2.2 = l2.2.2 by
      have hl := hloop (bitsToNat (regs₂ b)) regs₁ regs₂ q h
      rcases hl with ⟨hlr, hlc, hlq⟩
      exact ⟨hlr, by omega, hlq⟩
    intro k
    induction k with
    | zero => intro r₁ r₂ q₀ hr; exact ⟨hr, rfl, rfl⟩
    | succ k ihk =>
      intro r₁ r₂ q₀ hr
      simp only [execLoop]
      have h1 := ih (by omega) hr q₀
      rcases h1 with ⟨h1r, h1c, h1q⟩
      have h2 := ihk _ _ (execProgStep R body r₁ q₀).2.2 h1r
      rw [h1q] at h2 ⊢
      rcases h2 with ⟨h2r, h2c, h2q⟩
      exact ⟨h2r, by omega, h2q⟩

/-- Every register length after `execProgStep` is bounded by `max (initial length) (step cost)`. -/
theorem execRegsStep_length_le (R : Nat → Word → Bool) (p : ExpOracleProg) (regs : Regs)
    (q : Nat) (r : Nat) :
    ((execProgStep R p regs q).1 r).length ≤
      max (regs r).length (execProgStep R p regs q).2.1 := by
  induction p generalizing regs q with
  | skip => simp [execProgStep]
  | assign dst op =>
    simp only [execProgStep, wordOpCost, regUpdate]
    by_cases h : r = dst
    · subst h; simp only [ite_true]; omega
    · simp only [h, ite_false]; omega
  | query dst src =>
    simp only [execProgStep, regUpdate]
    by_cases h : r = dst
    · subst h; simp only [ite_true, List.length_singleton]; omega
    · simp only [h, ite_false]; omega
  | seq p1 p2 ih1 ih2 =>
    simp only [execProgStep]
    have h1 := ih1 regs q
    have h2 := ih2 (execProgStep R p1 regs q).1 (execProgStep R p1 regs q).2.2
    omega
  | ite c t f iht ihf =>
    simp only [execProgStep]
    by_cases hb : wordToBool (regs c) = true
    · simp only [hb, ite_true]
      have ht := iht regs q
      omega
    · simp only [hb, Bool.false_eq_true, ite_false]
      have hf := ihf regs q
      omega
  | loop b body ih =>
    simp only [execProgStep]
    suffices hloop : ∀ k reg q₀,
        ((execLoop (execProgStep R body) k reg q₀).1 r).length ≤
          max (reg r).length (execLoop (execProgStep R body) k reg q₀).2.1 by
      have hl := hloop (bitsToNat (regs b)) regs q
      omega
    intro k
    induction k with
    | zero => intro reg q₀; simp [execLoop]
    | succ k ihk =>
      intro reg q₀
      simp only [execLoop]
      have h1 := ih reg q₀
      have h2 := ihk (execProgStep R body reg q₀).1 (execProgStep R body reg q₀).2.2
      omega

/-- Clears registers `off, off + 1, ..., off + k - 1` to `[]`. -/
def clearRegs (off : Nat) : Nat → ExpOracleProg
  | 0 => .skip
  | k + 1 => .seq (.assign (off + k) (.const [])) (clearRegs off k)

/-- `clearRegs` is oracle-free. -/
theorem clearRegs_oracleFree (off k : Nat) : (clearRegs off k).oracleFree = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [clearRegs, ExpOracleProg.oracleFree, ih]

/-- Semantics and exact step cost of `clearRegs off k`. -/
theorem execProgStep_clearRegs (R : Nat → Word → Bool) (off k : Nat) (regs : Regs) (q : Nat) :
    let res := execProgStep R (clearRegs off k) regs q
    (∀ r < off, res.1 r = regs r) ∧
    (∀ i < k, res.1 (off + i) = []) ∧
    (∀ r ≥ off + k, res.1 r = regs r) ∧
    res.2.1 = k + 1 ∧
    res.2.2 = q := by
  induction k generalizing regs with
  | zero =>
    refine ⟨fun _ _ => rfl, fun i hi => by omega, fun _ _ => rfl, rfl, rfl⟩
  | succ k ih =>
    simp only [clearRegs, execProgStep, evalWordOp, wordOpCost, wordOpInputLen, List.length_nil]
    have h := ih (regUpdate regs (off + k) [])
    rcases h with ⟨hlo, hmid, hhi, hcost, hq⟩
    refine ⟨?_, ?_, ?_, by omega, hq⟩
    · intro r hr
      rw [hlo r hr]
      simp [regUpdate, show r ≠ off + k by omega]
    · intro i hi
      by_cases heq : i = k
      · subst heq
        rw [hhi (off + i) (by omega)]
        simp [regUpdate]
      · exact hmid i (by omega)
    · intro r hr
      rw [hhi r (by omega)]
      simp [regUpdate, show r ≠ off + k by omega]

/-- Calls a 1-argument program `P` on `regs argReg` inside disjoint workspace
`[off, off + P.maxReg + 1)`, copying `P`'s register-`0` output to `dstReg`. -/
def callSub1 (off : Nat) (P : ExpOracleProg) (argReg dstReg : Nat) : ExpOracleProg :=
  seqList [
    clearRegs off (P.maxReg + 1),
    .assign off (.copy argReg),
    P.shiftRegs off,
    .assign dstReg (.copy off)
  ]

/-- Calls a 2-argument (advice) program `P` on `(regs argReg, regs advReg)` inside disjoint
workspace `[off, off + P.maxReg + 2)`, copying `P`'s register-`0` output to `dstReg`. -/
def callSub2 (off : Nat) (P : ExpOracleProg) (argReg advReg dstReg : Nat) : ExpOracleProg :=
  seqList [
    clearRegs off (P.maxReg + 2),
    .assign off (.copy argReg),
    .assign (off + 1) (.copy advReg),
    P.shiftRegs off,
    .assign dstReg (.copy off)
  ]

/-- `callSub1` is oracle-free whenever `P` is oracle-free. -/
theorem callSub1_oracleFree (off : Nat) (P : ExpOracleProg) (argReg dstReg : Nat)
    (h : P.oracleFree = true) : (callSub1 off P argReg dstReg).oracleFree = true := by
  simp [callSub1, seqList, ExpOracleProg.oracleFree, clearRegs_oracleFree, shiftRegs_oracleFree, h]

/-- `callSub2` is oracle-free whenever `P` is oracle-free. -/
theorem callSub2_oracleFree (off : Nat) (P : ExpOracleProg) (argReg advReg dstReg : Nat)
    (h : P.oracleFree = true) : (callSub2 off P argReg advReg dstReg).oracleFree = true := by
  simp [callSub2, seqList, ExpOracleProg.oracleFree, clearRegs_oracleFree, shiftRegs_oracleFree, h]

/-- Exact semantics and step-cost bound for `callSub1`. -/
theorem execProgStep_callSub1 (R : Nat → Word → Bool) (off : Nat) (P : ExpOracleProg)
    (argReg dstReg : Nat) (harg : argReg < off) (hdst : dstReg < off) (regs : Regs) (q : Nat) :
    let sub := execProgStep R P (initRegs (regs argReg)) q
    let res := execProgStep R (callSub1 off P argReg dstReg) regs q
    (∀ r < off, res.1 r = regUpdate regs dstReg (sub.1 0) r) ∧
    res.2.1 ≤ P.maxReg + 4 * (regs argReg).length + 3 * sub.2.1 + 10 ∧
    res.2.2 = sub.2.2 := by
  simp only [callSub1, seqList, execProgStep]
  have hclr := execProgStep_clearRegs R off (P.maxReg + 1) regs q
  rcases hclr with ⟨hclo, hcmid, _, hccost, hcq⟩
  set regs1 := (execProgStep R (clearRegs off (P.maxReg + 1)) regs q).1
  have harg1 : regs1 argReg = regs argReg := hclo argReg harg
  set regs2 := regUpdate regs1 off (evalWordOp (.copy argReg) regs1)
  have hsh := execProgStep_shiftRegs R off P regs2 q
  rcases hsh with ⟨hslo, hshi, hscost, hsq⟩
  have hagree : ∀ r < P.maxReg, regs2 (r + off) = initRegs (regs argReg) r := by
    intro r hr
    cases r with
    | zero =>
      simp only [Nat.zero_add, regs2, regUpdate, ite_true, evalWordOp, harg1, initRegs]
    | succ k =>
      have hne : k + 1 + off ≠ off := by omega
      simp only [regs2, regUpdate, hne, ite_false, initRegs, show k + 1 ≠ 0 by omega]
      have := hcmid (k + 1) (by omega)
      rw [Nat.add_comm] at this
      exact this
  have hcong := execProgStep_congr_regs R P (le_refl P.maxReg) hagree q
  rcases hcong with ⟨hcr, hcc, hcq2⟩
  have h0eq : (execProgStep R (P.shiftRegs off) regs2 q).1 off =
      (execProgStep R P (initRegs (regs argReg)) q).1 0 := by
    have h0 := hshi 0
    simp only [Nat.zero_add] at h0
    rw [h0]
    by_cases hp0 : 0 < P.maxReg
    · exact hcr 0 hp0
    · have hpz : P.maxReg = 0 := by omega
      have hagree0 : ∀ r < 1, regs2 (r + off) = initRegs (regs argReg) r := by
        intro r hr
        have hr0 : r = 0 := by omega
        subst hr0
        simp only [Nat.zero_add, regs2, regUpdate, ite_true, evalWordOp, harg1, initRegs]
      exact (execProgStep_congr_regs R P (by omega) hagree0 q).1 0 (by omega)
  have houtlen : ((execProgStep R P (initRegs (regs argReg)) q).1 0).length ≤
      max (regs argReg).length (execProgStep R P (initRegs (regs argReg)) q).2.1 := by
    have := execRegsStep_length_le R P (initRegs (regs argReg)) q 0
    simpa [initRegs] using this
  have hregs2_lo : ∀ r < off, regs2 r = regs r := by
    intro r hr
    simp only [regs2, regUpdate, show r ≠ off by omega, ite_false]
    exact hclo r hr
  rw [hcq]
  refine ⟨?_, ?_, by rw [hsq, hcq2]⟩
  · intro r hr
    simp only [regUpdate, evalWordOp, h0eq]
    by_cases heq : r = dstReg
    · subst heq; simp
    · simp only [heq, ite_false]
      rw [hslo r hr, hregs2_lo r hr]
  · simp only [wordOpCost, evalWordOp, wordOpInputLen, harg1, h0eq]
    omega

/-- Exact semantics and step-cost bound for `callSub2`. -/
theorem execProgStep_callSub2 (R : Nat → Word → Bool) (off : Nat) (P : ExpOracleProg)
    (argReg advReg dstReg : Nat) (harg : argReg < off) (hadv : advReg < off)
    (hdst : dstReg < off) (regs : Regs) (q : Nat) :
    let sub := execProgStep R P (initRegsAdv (regs argReg) (regs advReg)) q
    let res := execProgStep R (callSub2 off P argReg advReg dstReg) regs q
    (∀ r < off, res.1 r = regUpdate regs dstReg (sub.1 0) r) ∧
    res.2.1 ≤ P.maxReg + 4 * (regs argReg).length + 4 * (regs advReg).length +
      3 * sub.2.1 + 15 ∧
    res.2.2 = sub.2.2 := by
  simp only [callSub2, seqList, execProgStep]
  have hclr := execProgStep_clearRegs R off (P.maxReg + 2) regs q
  rcases hclr with ⟨hclo, hcmid, _, hccost, hcq⟩
  set regs1 := (execProgStep R (clearRegs off (P.maxReg + 2)) regs q).1
  have harg1 : regs1 argReg = regs argReg := hclo argReg harg
  have hadv1 : regs1 advReg = regs advReg := hclo advReg hadv
  set regs2 := regUpdate regs1 off (evalWordOp (.copy argReg) regs1)
  have hadv2 : regs2 advReg = regs advReg := by
    simp only [regs2, regUpdate, show advReg ≠ off by omega, ite_false, hadv1]
  set regs3 := regUpdate regs2 (off + 1) (evalWordOp (.copy advReg) regs2)
  have hsh := execProgStep_shiftRegs R off P regs3 q
  rcases hsh with ⟨hslo, hshi, hscost, hsq⟩
  have hagree : ∀ r < P.maxReg, regs3 (r + off) = initRegsAdv (regs argReg) (regs advReg) r := by
    intro r hr
    match r with
    | 0 =>
      simp only [Nat.zero_add, regs3, regUpdate, show off ≠ off + 1 by omega, ite_false,
        regs2, ite_true, evalWordOp, harg1, initRegsAdv]
    | 1 =>
      simp only [Nat.add_comm 1 off, regs3, regUpdate, ite_true, evalWordOp, hadv2, initRegsAdv]
      rfl
    | k + 2 =>
      have hne1 : k + 2 + off ≠ off + 1 := by omega
      have hne0 : k + 2 + off ≠ off := by omega
      simp only [regs3, regUpdate, hne1, ite_false, regs2, hne0, initRegsAdv,
        show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega]
      have := hcmid (k + 2) (by omega)
      rw [Nat.add_comm] at this
      exact this
  have hcong := execProgStep_congr_regs R P (le_refl P.maxReg) hagree q
  rcases hcong with ⟨hcr, hcc, hcq2⟩
  have h0eq : (execProgStep R (P.shiftRegs off) regs3 q).1 off =
      (execProgStep R P (initRegsAdv (regs argReg) (regs advReg)) q).1 0 := by
    have h0 := hshi 0
    simp only [Nat.zero_add] at h0
    rw [h0]
    by_cases hp0 : 0 < P.maxReg
    · exact hcr 0 hp0
    · have hagree0 : ∀ r < 1, regs3 (r + off) = initRegsAdv (regs argReg) (regs advReg) r := by
        intro r hr
        have hr0 : r = 0 := by omega
        subst hr0
        simp only [Nat.zero_add, regs3, regUpdate, show off ≠ off + 1 by omega, ite_false,
          regs2, ite_true, evalWordOp, harg1, initRegsAdv]
      exact (execProgStep_congr_regs R P (by omega) hagree0 q).1 0 (by omega)
  have houtlen : ((execProgStep R P (initRegsAdv (regs argReg) (regs advReg)) q).1 0).length ≤
      max (regs argReg).length
        (execProgStep R P (initRegsAdv (regs argReg) (regs advReg)) q).2.1 := by
    have := execRegsStep_length_le R P (initRegsAdv (regs argReg) (regs advReg)) q 0
    simpa [initRegsAdv] using this
  have hregs3_lo : ∀ r < off, regs3 r = regs r := by
    intro r hr
    simp only [regs3, regUpdate, show r ≠ off + 1 by omega, ite_false,
      regs2, show r ≠ off by omega]
    exact hclo r hr
  rw [hcq]
  refine ⟨?_, ?_, by rw [hsq, hcq2]⟩
  · intro r hr
    simp only [regUpdate, evalWordOp, h0eq]
    by_cases heq : r = dstReg
    · subst heq; simp
    · simp only [heq, ite_false]
      rw [hslo r hr, hregs3_lo r hr]
  · simp only [wordOpCost, evalWordOp, wordOpInputLen, harg1, hadv2, h0eq]
    omega

/-! ## Section 4: Concrete Complexity Classes and Structural Closures -/

/-- Deterministic polynomial time (`P`) via concrete oracle-free clocked `ExpOracleProg`. -/
def InP (L : Word → Bool) : Prop :=
  ∃ (P : ExpOracleProg) (t : PolyBound),
    P.oracleFree = true ∧
    ∀ x : Word,
      execCostStep (fun _ _ => false) P (initRegs x) 0 ≤ t.eval x.length ∧
      wordToBool (execRegsStep (fun _ _ => false) P (initRegs x) 0 0) = L x

/-- Polynomial-time computable word transducer `f : Word → Word`. -/
def PolyComp (f : Word → Word) : Prop :=
  ∃ (P : ExpOracleProg) (t : PolyBound),
    P.oracleFree = true ∧
    ∀ x : Word,
      execCostStep (fun _ _ => false) P (initRegs x) 0 ≤ t.eval x.length ∧
      execRegsStep (fun _ _ => false) P (initRegs x) 0 0 = f x

/-- Deterministic polynomial time with oracle `A` (`P^A`), clocked uniformly over all reply
streams. -/
def InPOracle (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (P : ExpOracleProg) (t : PolyBound),
    (∀ (R : Nat → Word → Bool) (x : Word), execCostStep R P (initRegs x) 0 ≤ t.eval x.length) ∧
    (∀ x : Word, wordToBool (execRegsStep (fun _ q => A q) P (initRegs x) 0 0) = L x)

/-- Deterministic exponential time (`EXP = DTIME(2^{poly(n)})`) via concrete oracle-free
clocked `ExpOracleProg`. -/
def InEXP (L : Word → Bool) : Prop :=
  ∃ (P : ExpOracleProg) (t : PolyBound),
    P.oracleFree = true ∧
    ∀ x : Word,
      execCostStep (fun _ _ => false) P (initRegs x) 0 ≤ expBound t x.length ∧
      wordToBool (execRegsStep (fun _ _ => false) P (initRegs x) 0 0) = L x

/-- Deterministic exponential time with oracle `A` (`EXP^A`), clocked uniformly over all
oracle reply streams. -/
def InEXPOracle (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (P : ExpOracleProg) (t : PolyBound),
    (∀ (R : Nat → Word → Bool) (x : Word), execCostStep R P (initRegs x) 0 ≤ expBound t x.length) ∧
    (∀ x : Word, wordToBool (execRegsStep (fun _ q => A q) P (initRegs x) 0 0) = L x)

/-- Deterministic polynomial-time computation with polynomial advice (`P/poly`), clocked uniformly
over all advice strings of length `≤ pAdv.eval |x|`. -/
def InPPoly (L : Word → Bool) : Prop :=
  ∃ (P : ExpOracleProg) (pAdv pTime : PolyBound) (adv : Nat → Word),
    P.oracleFree = true ∧
    (∀ n : Nat, (adv n).length ≤ pAdv.eval n) ∧
    (∀ (x a : Word), a.length ≤ pAdv.eval x.length →
      execCostStep (fun _ _ => false) P (initRegsAdv x a) 0 ≤ pTime.eval x.length) ∧
    (∀ x : Word,
      wordToBool (execRegsStep (fun _ _ => false) P (initRegsAdv x (adv x.length)) 0 0) = L x)

/-- Deterministic exponential-time computation with polynomial advice (`EXP/poly`), clocked
uniformly over all advice strings of length `≤ pAdv.eval |x|`. -/
def InEXPPoly (L : Word → Bool) : Prop :=
  ∃ (P : ExpOracleProg) (pAdv pTime : PolyBound) (adv : Nat → Word),
    P.oracleFree = true ∧
    (∀ n : Nat, (adv n).length ≤ pAdv.eval n) ∧
    (∀ (x a : Word), a.length ≤ pAdv.eval x.length →
      execCostStep (fun _ _ => false) P (initRegsAdv x a) 0 ≤ expBound pTime x.length) ∧
    (∀ x : Word,
      wordToBool (execRegsStep (fun _ _ => false) P (initRegsAdv x (adv x.length)) 0 0) = L x)

/-- Deterministic exponential-time computation with `2^n`-bit (exponential) advice (`EXP/exp`). -/
def InEXPExpAdvice (L : Word → Bool) : Prop :=
  ∃ (P : ExpOracleProg) (pTime : PolyBound) (adv : Nat → Word),
    P.oracleFree = true ∧
    (∀ n : Nat, (adv n).length ≤ 2 ^ n) ∧
    (∀ (x a : Word), a.length ≤ 2 ^ x.length →
      execCostStep (fun _ _ => false) P (initRegsAdv x a) 0 ≤ expBound pTime x.length) ∧
    (∀ x : Word,
      wordToBool (execRegsStep (fun _ _ => false) P (initRegsAdv x (adv x.length)) 0 0) = L x)

/-- Census of oracle `S` at exact input length `m`: number of `w ∈ {0, 1}^m` with `S w = true`. -/
def sparseCensus (S : Word → Bool) (m : Nat) : Nat :=
  ((wordsOfLength m).filter (fun w => S w)).length

/-- An oracle `S` is sparse iff its census at every length `m` is bounded by a polynomial. -/
def IsSparse (S : Word → Bool) : Prop :=
  ∃ p : PolyBound, ∀ m : Nat, sparseCensus S m ≤ p.eval m

/-- All YES-strings of oracle `S` of length at most `m`. -/
def oracleYesUpTo (S : Word → Bool) (m : Nat) : List Word :=
  (wordsUpTo m).filter (fun w => S w)

/-- Helper predicate iterating `QueriesBoundedBy` over a bounded loop. -/
def QueriesBoundedByLoop (stepP : Regs → Nat → Prop) (stepF : Regs → Nat → Regs × Nat × Nat) :
    Nat → Regs → Nat → Prop
  | 0, _, _ => True
  | k + 1, reg, qi =>
    stepP reg qi ∧
    let r1 := stepF reg qi
    QueriesBoundedByLoop stepP stepF k r1.1 r1.2.2

/-- Queries asked during `execProgStep R p regs q` along with their lengths bounded by `qMax`. -/
def QueriesBoundedBy (R : Nat → Word → Bool) (p : ExpOracleProg) (regs : Regs)
    (q : Nat) (qMax : Nat) : Prop :=
  match p with
  | .skip => True
  | .assign _ _ => True
  | .query _ src => (regs src).length ≤ qMax
  | .seq p1 p2 =>
    QueriesBoundedBy R p1 regs q qMax ∧
    let r1 := execProgStep R p1 regs q
    QueriesBoundedBy R p2 r1.1 r1.2.2 qMax
  | .ite c t f =>
    if wordToBool (regs c) then QueriesBoundedBy R t regs q qMax
    else QueriesBoundedBy R f regs q qMax
  | .loop b body =>
    QueriesBoundedByLoop (fun reg qi => QueriesBoundedBy R body reg qi qMax)
      (execProgStep R body) (bitsToNat (regs b)) regs q

/-- Exponential time with oracle `S` whose query lengths are bounded by a polynomial `qBound`
(`EXP^{S[poly]}`). -/
def InEXPPolyQueryOracle (S : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (P : ExpOracleProg) (t qBound : PolyBound),
    (∀ (R : Nat → Word → Bool) (x : Word), execCostStep R P (initRegs x) 0 ≤ expBound t x.length) ∧
    (∀ x : Word, QueriesBoundedBy (fun _ q => S q) P (initRegs x) 0 (qBound.eval x.length)) ∧
    (∀ x : Word, wordToBool (execRegsStep (fun _ q => S q) P (initRegs x) 0 0) = L x)

/-- Concrete `k`-alternating polynomial hierarchy `Σ_k^P` (`Σ_0^P = P`,
`Σ_{k+1}^P = ∃^{poly} Π_k^P`). -/
def InSigmaP : Nat → (Word → Bool) → Prop
  | 0, L => InP L
  | k + 1, L =>
    ∃ (wBound : PolyBound) (B : Word → Bool),
      InSigmaP k (fun u => !B u) ∧
      ∀ x : Word,
        L x = true ↔ ∃ w : Word, w.length = wBound.eval x.length ∧ B (pairWord x w) = true

/-- Concrete nondeterministic polynomial time `NP = Σ_1^P`. -/
abbrev InNP (L : Word → Bool) : Prop := InSigmaP 1 L

/-- Concrete exponential-time polynomial-hierarchy oracle tower `EXP^{Σ_k^P}`. -/
def InEXPSigmaP (k : Nat) (L : Word → Bool) : Prop :=
  ∃ A : Word → Bool, InSigmaP k A ∧ InEXPOracle A L

/-- Concrete `EXP^{NP} = EXP^{Σ_1^P}`. -/
abbrev InEXPNP (L : Word → Bool) : Prop := InEXPSigmaP 1 L

/-! ## Section 5: Core Class Inclusions, `Σ_k^P` Closures, and Sparse-Oracle Advice -/

/-- Helper: every `PolyComp` function has output length bounded by a `PolyBound`. -/
theorem PolyComp.output_length_le {f : Word → Word} (hf : PolyComp f) :
    ∃ q : PolyBound, ∀ x : Word, (f x).length ≤ q.eval x.length := by
  rcases hf with ⟨P, t, _, hP⟩
  refine ⟨t.add PolyBound.id, fun x => ?_⟩
  have h1 := (hP x).1
  have h2 := (hP x).2
  simp only [execCostStep, execRegsStep] at h1 h2
  have hlen := execRegsStep_length_le (fun _ _ => false) P (initRegs x) 0 0
  rw [h2] at hlen
  simp only [initRegs, ite_true] at hlen
  have hsum := PolyBound.add_le_eval t PolyBound.id x.length
  have hid := PolyBound.le_id_eval x.length
  omega

/-- `P ⊆ EXP`. -/
theorem inP_subset_inEXP {L : Word → Bool} (h : InP L) : InEXP L := by
  rcases h with ⟨P, t, hfree, hP⟩
  exact ⟨P, t, hfree, fun x => ⟨le_trans (hP x).1 (poly_le_exp t x.length), (hP x).2⟩⟩

/-- `EXP ⊆ EXP^A` for every oracle `A`. -/
theorem inEXP_subset_inEXPOracle (A : Word → Bool) {L : Word → Bool} (h : InEXP L) :
    InEXPOracle A L := by
  rcases h with ⟨P, t, hfree, hP⟩
  refine ⟨P, t, ?_, ?_⟩
  · intro R x
    have heq := execProgStep_oracleFree R (fun _ _ => false) P hfree (initRegs x) 0
    simp only [execCostStep, heq]
    exact (hP x).1
  · intro x
    have heq := execProgStep_oracleFree (fun _ q => A q) (fun _ _ => false) P hfree (initRegs x) 0
    simp only [execRegsStep, heq]
    exact (hP x).2

/-- `P/poly ⊆ EXP/poly`. -/
theorem inPPoly_subset_inEXPPoly {L : Word → Bool} (h : InPPoly L) : InEXPPoly L := by
  rcases h with ⟨P, pAdv, pTime, adv, hfree, hadv, hcost, hdec⟩
  exact ⟨P, pAdv, pTime, adv, hfree, hadv,
    fun x a ha => le_trans (hcost x a ha) (poly_le_exp pTime x.length), hdec⟩

/-- `EXP ⊆ EXP/poly` (ignoring the advice register by resetting register `1` to `[]`). -/
theorem inEXP_subset_inEXPPoly {L : Word → Bool} (h : InEXP L) : InEXPPoly L := by
  rcases h with ⟨P, t, hfree, hP⟩
  refine ⟨.seq (.assign 1 (.const [])) P, PolyBound.const 0, t.add (PolyBound.const 1),
    fun _ => [], ?_, ?_, ?_, ?_⟩
  · simp [ExpOracleProg.oracleFree, hfree]
  · intro _; simp [PolyBound.const, PolyBound.eval]
  · intro x a _
    have hreg : regUpdate (initRegsAdv x a) 1 [] = initRegs x := by
      funext r
      by_cases h0 : r = 0
      · subst h0; simp [regUpdate, initRegsAdv, initRegs]
      · by_cases h1 : r = 1
        · subst h1; simp [regUpdate, initRegs]
        · simp [regUpdate, initRegsAdv, initRegs, h0, h1]
    simp only [execCostStep, execProgStep, evalWordOp, wordOpCost, wordOpInputLen,
      List.length_nil, hreg]
    have h1 := (hP x).1
    simp only [execCostStep] at h1
    have hpow : expBound t x.length + 1 ≤ expBound (t.add (PolyBound.const 1)) x.length := by
      unfold expBound
      have hpos2 : 1 ≤ 2 ^ t.eval x.length := Nat.one_le_pow _ _ (by omega)
      have hle : t.eval x.length + 1 ≤ (t.add (PolyBound.const 1)).eval x.length :=
        le_trans (Nat.add_le_add_left (PolyBound.le_const_eval 1 x.length) _)
          (PolyBound.add_le_eval t (PolyBound.const 1) x.length)
      calc
        2 ^ t.eval x.length + 1 ≤ 2 ^ t.eval x.length + 2 ^ t.eval x.length := by omega
        _ = 2 ^ (t.eval x.length + 1) := by rw [Nat.pow_succ]; omega
        _ ≤ 2 ^ (t.add (PolyBound.const 1)).eval x.length := Nat.pow_le_pow_right (by omega) hle
    omega
  · intro x
    have hreg : regUpdate (initRegsAdv x []) 1 [] = initRegs x := by
      funext r
      by_cases h0 : r = 0
      · subst h0; simp [regUpdate, initRegsAdv, initRegs]
      · by_cases h1 : r = 1
        · subst h1; simp [regUpdate, initRegs]
        · simp [regUpdate, initRegsAdv, initRegs, h0, h1]
    simp only [execRegsStep, execProgStep, evalWordOp, hreg]
    exact (hP x).2

/-- The constant-`false` language lies in `P`. -/
theorem inP_const_false : InP (fun _ => false) := by
  refine ⟨.assign 0 (.const [false]), PolyBound.const 2, rfl, fun x => ?_⟩
  simp [execCostStep, execRegsStep, execProgStep, evalWordOp, wordOpCost, wordOpInputLen,
    regUpdate, wordToBool, PolyBound.const, PolyBound.eval]

/-- `P` is closed under complement. -/
theorem inP_compl {L : Word → Bool} (h : InP L) : InP (fun x => !L x) := by
  rcases h with ⟨P, t, hfree, hP⟩
  refine ⟨.seq P (.assign 0 (.notBit 0)),
    ((t.scale 2).add PolyBound.id).add (PolyBound.const 3), ?_, ?_⟩
  · simp [ExpOracleProg.oracleFree, hfree]
  · intro x
    have hc := (hP x).1
    have hd := (hP x).2
    have hlen := execRegsStep_length_le (fun _ _ => false) P (initRegs x) 0 0
    simp only [initRegs, ite_true] at hlen
    simp only [execCostStep, execRegsStep, execProgStep, evalWordOp, wordOpCost, wordOpInputLen,
      regUpdate, ite_true, List.length_singleton] at hc hd ⊢
    constructor
    · have hsc := PolyBound.scale_eval 2 t x.length
      have h1 := PolyBound.add_le_eval (t.scale 2) PolyBound.id x.length
      have h2 := PolyBound.add_le_eval ((t.scale 2).add PolyBound.id) (PolyBound.const 3) x.length
      have h3 := PolyBound.le_id_eval x.length
      have h4 := PolyBound.le_const_eval 3 x.length
      omega
    · simp only [wordToBool, List.headD_cons]
      change (!wordToBool ((execProgStep (fun _ _ => false) P (initRegs x) 0).1 0)) = !L x
      rw [hd]

/-- Oracle-free programs preserve the query index `q` and their final registers and step cost are
independent of `q`. -/
theorem execProgStep_oracleFree_q (R : Nat → Word → Bool) (p : ExpOracleProg)
    (hfree : p.oracleFree = true) (regs : Regs) (q₁ q₂ : Nat) :
    (execProgStep R p regs q₁).1 = (execProgStep R p regs q₂).1 ∧
    (execProgStep R p regs q₁).2.1 = (execProgStep R p regs q₂).2.1 ∧
    (execProgStep R p regs q₁).2.2 = q₁ := by
  induction p generalizing regs q₁ q₂ with
  | skip => exact ⟨rfl, rfl, rfl⟩
  | assign _ _ => exact ⟨rfl, rfl, rfl⟩
  | query _ _ => simp [ExpOracleProg.oracleFree] at hfree
  | seq p1 p2 ih1 ih2 =>
    simp only [ExpOracleProg.oracleFree, Bool.and_eq_true] at hfree
    have h1 := ih1 hfree.1 regs q₁ q₂
    have h1' := ih1 hfree.1 regs q₂ q₁
    have h2 := ih2 hfree.2 (execProgStep R p1 regs q₁).1 q₁ q₂
    simp only [execProgStep, h1.2.2, h1'.2.2, h1.1, h1.2.1]
    exact ⟨by rw [← h1.1]; exact h2.1, by rw [← h1.1]; omega, by rw [← h1.1]; exact h2.2.2⟩
  | ite c t f iht ihf =>
    simp only [ExpOracleProg.oracleFree, Bool.and_eq_true] at hfree
    simp only [execProgStep]
    by_cases hc : wordToBool (regs c) = true
    · simp only [hc, ite_true]
      have ht := iht hfree.1 regs q₁ q₂
      exact ⟨ht.1, by omega, ht.2.2⟩
    · simp only [hc, Bool.false_eq_true, ite_false]
      have hf := ihf hfree.2 regs q₁ q₂
      exact ⟨hf.1, by omega, hf.2.2⟩
  | loop b body ih =>
    simp only [ExpOracleProg.oracleFree] at hfree
    simp only [execProgStep]
    suffices hloop : ∀ k r qa qb,
        (execLoop (execProgStep R body) k r qa).1 =
          (execLoop (execProgStep R body) k r qb).1 ∧
        (execLoop (execProgStep R body) k r qa).2.1 =
          (execLoop (execProgStep R body) k r qb).2.1 ∧
        (execLoop (execProgStep R body) k r qa).2.2 = qa by
      have hl := hloop (bitsToNat (regs b)) regs q₁ q₂
      exact ⟨hl.1, by omega, hl.2.2⟩
    intro k
    induction k with
    | zero => intro r qa qb; exact ⟨rfl, rfl, rfl⟩
    | succ k ihk =>
      intro r qa qb
      simp only [execLoop]
      have h1 := ih hfree r qa qb
      have h1' := ih hfree r qb qa
      have h2 := ihk (execProgStep R body r qa).1 qa qb
      rw [h1.2.2, h1'.2.2, h1.1, h1.2.1]
      exact ⟨by rw [← h1.1]; exact h2.1, by rw [← h1.1]; omega, by rw [← h1.1]; exact h2.2.2⟩

/-- `P` is closed under conjunction `&&`. -/
theorem inP_and {L₁ L₂ : Word → Bool} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨P₁, t₁, hf₁, hP₁⟩
  rcases h₂ with ⟨P₂, t₂, hf₂, hP₂⟩
  let off : Nat := 3
  let prog : ExpOracleProg := seqList [
    callSub1 off P₁ 0 1,
    callSub1 off P₂ 0 2,
    .assign 0 (.andBit 1 2)
  ]
  let c₀ := P₁.maxReg + P₂.maxReg + 40
  let t : PolyBound :=
    ((t₁.add t₂).scale 5).add ((PolyBound.id.scale 12).add (PolyBound.const c₀))
  refine ⟨prog, t, ?_, ?_⟩
  · simp [prog, seqList, ExpOracleProg.oracleFree, callSub1_oracleFree, hf₁, hf₂]
  · intro x
    set R : Nat → Word → Bool := fun _ _ => false
    have h1 := execProgStep_callSub1 R off P₁ 0 1 (by omega) (by omega) (initRegs x) 0
    simp only [initRegs, ite_true] at h1
    rcases h1 with ⟨h1r, h1c, h1q⟩
    have hq1 : (execProgStep R P₁ (initRegs x) 0).2.2 = 0 :=
      (execProgStep_oracleFree_q R P₁ hf₁ (initRegs x) 0 0).2.2
    rw [hq1] at h1q
    set regs1 := (execProgStep R (callSub1 off P₁ 0 1) (initRegs x) 0).1
    have hregs1_0 : regs1 0 = x := by
      rw [h1r 0 (by omega)]; simp [regUpdate, initRegs]
    have hregs1_1 : regs1 1 = (execProgStep R P₁ (initRegs x) 0).1 0 := by
      rw [h1r 1 (by omega)]; simp [regUpdate]
    have h2 := execProgStep_callSub1 R off P₂ 0 2 (by omega) (by omega) regs1 0
    rw [hregs1_0] at h2
    rcases h2 with ⟨h2r, h2c, _⟩
    set regs2 := (execProgStep R (callSub1 off P₂ 0 2) regs1 0).1
    have hregs2_1 : regs2 1 = (execProgStep R P₁ (initRegs x) 0).1 0 := by
      rw [h2r 1 (by omega)]; simp [regUpdate, hregs1_1]
    have hregs2_2 : regs2 2 = (execProgStep R P₂ (initRegs x) 0).1 0 := by
      rw [h2r 2 (by omega)]; simp [regUpdate]
    have hlen1 : ((execProgStep R P₁ (initRegs x) 0).1 0).length ≤
        max x.length (execProgStep R P₁ (initRegs x) 0).2.1 := by
      simpa [initRegs] using execRegsStep_length_le R P₁ (initRegs x) 0 0
    have hlen2 : ((execProgStep R P₂ (initRegs x) 0).1 0).length ≤
        max x.length (execProgStep R P₂ (initRegs x) 0).2.1 := by
      simpa [initRegs] using execRegsStep_length_le R P₂ (initRegs x) 0 0
    have hP1c := (hP₁ x).1
    have hP1d := (hP₁ x).2
    have hP2c := (hP₂ x).1
    have hP2d := (hP₂ x).2
    simp only [execCostStep, execRegsStep] at hP1c hP1d hP2c hP2d
    simp only [prog, seqList, execCostStep, execRegsStep, execProgStep, h1q]
    dsimp only [regs1, regs2] at hregs2_1 hregs2_2 h2c
    constructor
    · simp only [wordOpCost, evalWordOp, wordOpInputLen, List.length_singleton, hregs2_1, hregs2_2]
      dsimp only [t]
      have hadd1 := PolyBound.add_le_eval t₁ t₂ x.length
      have hsc1 := PolyBound.scale_eval 5 (t₁.add t₂) x.length
      have hsc2 := PolyBound.scale_eval 12 PolyBound.id x.length
      have hid := PolyBound.le_id_eval x.length
      have hc0 := PolyBound.le_const_eval c₀ x.length
      have hadd2 := PolyBound.add_le_eval (PolyBound.id.scale 12) (PolyBound.const c₀) x.length
      have hadd3 := PolyBound.add_le_eval ((t₁.add t₂).scale 5)
        ((PolyBound.id.scale 12).add (PolyBound.const c₀)) x.length
      omega
    · simp only [regUpdate, ite_true, evalWordOp, hregs2_1, hregs2_2, wordToBool, List.headD_cons]
      change (wordToBool ((execProgStep R P₁ (initRegs x) 0).1 0) &&
          wordToBool ((execProgStep R P₂ (initRegs x) 0).1 0)) = (L₁ x && L₂ x)
      rw [hP1d, hP2d]

/-- `P` is closed under disjunction `||`. -/
theorem inP_or {L₁ L₂ : Word → Bool} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x || L₂ x) := by
  have h := inP_compl (inP_and (inP_compl h₁) (inP_compl h₂))
  have heq : (fun x => !(!L₁ x && !L₂ x)) = (fun x => L₁ x || L₂ x) := by
    funext x; cases L₁ x <;> cases L₂ x <;> rfl
  rwa [heq] at h

/-- `P` is closed under composition with `PolyComp` word transducers. -/
theorem inP_comp_poly {L : Word → Bool} {f : Word → Word} (hL : InP L) (hf : PolyComp f) :
    InP (fun x => L (f x)) := by
  rcases hL with ⟨P_L, t_L, hfL, hPL⟩
  rcases hf with ⟨P_f, t_f, hff, hPf⟩
  have ⟨q_f, hqf⟩ := PolyComp.output_length_le ⟨P_f, t_f, hff, hPf⟩
  let off : Nat := 2
  let prog : ExpOracleProg := seqList [
    callSub1 off P_f 0 1,
    callSub1 off P_L 1 0
  ]
  let c₀ := P_f.maxReg + P_L.maxReg + 30
  let t : PolyBound :=
    ((t_f.add (t_L.comp q_f)).scale 4).add
      (((PolyBound.id.add q_f).scale 5).add (PolyBound.const c₀))
  refine ⟨prog, t, ?_, ?_⟩
  · simp [prog, seqList, ExpOracleProg.oracleFree, callSub1_oracleFree, hfL, hff]
  · intro x
    set R : Nat → Word → Bool := fun _ _ => false
    have h1 := execProgStep_callSub1 R off P_f 0 1 (by omega) (by omega) (initRegs x) 0
    simp only [initRegs, ite_true] at h1
    rcases h1 with ⟨h1r, h1c, h1q⟩
    have hq1 : (execProgStep R P_f (initRegs x) 0).2.2 = 0 :=
      (execProgStep_oracleFree_q R P_f hff (initRegs x) 0 0).2.2
    rw [hq1] at h1q
    set regs1 := (execProgStep R (callSub1 off P_f 0 1) (initRegs x) 0).1
    have hregs1_1 : regs1 1 = f x := by
      rw [h1r 1 (by omega)]
      simp only [regUpdate, ite_true]
      exact (hPf x).2
    have h2 := execProgStep_callSub1 R off P_L 1 0 (by omega) (by omega) regs1 0
    rw [hregs1_1] at h2
    rcases h2 with ⟨h2r, h2c, _⟩
    have hfc := (hPf x).1
    have hLc := (hPL (f x)).1
    have hLd := (hPL (f x)).2
    simp only [execCostStep, execRegsStep] at hfc hLc hLd
    simp only [prog, seqList, execCostStep, execRegsStep, execProgStep, h1q]
    dsimp only [regs1] at h2r h2c
    constructor
    · dsimp only [t]
      have hlenf := hqf x
      have hLt : t_L.eval (f x).length ≤ (t_L.comp q_f).eval x.length :=
        le_trans (t_L.eval_mono hlenf) (PolyBound.comp_le_eval t_L q_f x.length)
      have hadd1 := PolyBound.add_le_eval t_f (t_L.comp q_f) x.length
      have hsc1 := PolyBound.scale_eval 4 (t_f.add (t_L.comp q_f)) x.length
      have hadd2 := PolyBound.add_le_eval PolyBound.id q_f x.length
      have hsc2 := PolyBound.scale_eval 5 (PolyBound.id.add q_f) x.length
      have hid := PolyBound.le_id_eval x.length
      have hc0 := PolyBound.le_const_eval c₀ x.length
      have hadd3 := PolyBound.add_le_eval ((PolyBound.id.add q_f).scale 5) (PolyBound.const c₀) x.length
      have hadd4 := PolyBound.add_le_eval ((t_f.add (t_L.comp q_f)).scale 4)
        (((PolyBound.id.add q_f).scale 5).add (PolyBound.const c₀)) x.length
      omega
    · rw [h2r 0 (by omega)]
      simp only [regUpdate, ite_true]
      exact hLd

/-- `PolyComp` is closed under composition. -/
theorem polyComp_comp {f g : Word → Word} (hf : PolyComp f) (hg : PolyComp g) :
    PolyComp (fun x => f (g x)) := by
  rcases hf with ⟨P_f, t_f, hff, hPf⟩
  rcases hg with ⟨P_g, t_g, hfg, hPg⟩
  have ⟨q_g, hqg⟩ := PolyComp.output_length_le ⟨P_g, t_g, hfg, hPg⟩
  let off : Nat := 2
  let prog : ExpOracleProg := seqList [
    callSub1 off P_g 0 1,
    callSub1 off P_f 1 0
  ]
  let c₀ := P_g.maxReg + P_f.maxReg + 30
  let t : PolyBound :=
    ((t_g.add (t_f.comp q_g)).scale 4).add
      (((PolyBound.id.add q_g).scale 5).add (PolyBound.const c₀))
  refine ⟨prog, t, ?_, ?_⟩
  · simp [prog, seqList, ExpOracleProg.oracleFree, callSub1_oracleFree, hff, hfg]
  · intro x
    set R : Nat → Word → Bool := fun _ _ => false
    have h1 := execProgStep_callSub1 R off P_g 0 1 (by omega) (by omega) (initRegs x) 0
    simp only [initRegs, ite_true] at h1
    rcases h1 with ⟨h1r, h1c, h1q⟩
    have hq1 : (execProgStep R P_g (initRegs x) 0).2.2 = 0 :=
      (execProgStep_oracleFree_q R P_g hfg (initRegs x) 0 0).2.2
    rw [hq1] at h1q
    set regs1 := (execProgStep R (callSub1 off P_g 0 1) (initRegs x) 0).1
    have hregs1_1 : regs1 1 = g x := by
      rw [h1r 1 (by omega)]; simp only [regUpdate, ite_true]; exact (hPg x).2
    have h2 := execProgStep_callSub1 R off P_f 1 0 (by omega) (by omega) regs1 0
    rw [hregs1_1] at h2
    rcases h2 with ⟨h2r, h2c, _⟩
    have hgc := (hPg x).1
    have hfc := (hPf (g x)).1
    have hfd := (hPf (g x)).2
    simp only [execCostStep, execRegsStep] at hgc hfc hfd
    simp only [prog, seqList, execCostStep, execRegsStep, execProgStep, h1q]
    dsimp only [regs1] at h2r h2c
    constructor
    · dsimp only [t]
      have hleng := hqg x
      have hft : t_f.eval (g x).length ≤ (t_f.comp q_g).eval x.length :=
        le_trans (t_f.eval_mono hleng) (PolyBound.comp_le_eval t_f q_g x.length)
      have hadd1 := PolyBound.add_le_eval t_g (t_f.comp q_g) x.length
      have hsc1 := PolyBound.scale_eval 4 (t_g.add (t_f.comp q_g)) x.length
      have hadd2 := PolyBound.add_le_eval PolyBound.id q_g x.length
      have hsc2 := PolyBound.scale_eval 5 (PolyBound.id.add q_g) x.length
      have hid := PolyBound.le_id_eval x.length
      have hc0 := PolyBound.le_const_eval c₀ x.length
      have hadd3 := PolyBound.add_le_eval ((PolyBound.id.add q_g).scale 5) (PolyBound.const c₀) x.length
      have hadd4 := PolyBound.add_le_eval ((t_g.add (t_f.comp q_g)).scale 4)
        (((PolyBound.id.add q_g).scale 5).add (PolyBound.const c₀)) x.length
      omega
    · rw [h2r 0 (by omega)]
      simp only [regUpdate, ite_true]
      exact hfd

/-- Extracting the first component of `unpairWord` is `PolyComp`. -/
theorem polyComp_unpairFst : PolyComp (fun u => (unpairWord u).1) := by
  refine ⟨.assign 0 (.unpairFst 0), (PolyBound.id.scale 2).add (PolyBound.const 2), rfl, fun x => ?_⟩
  simp only [execCostStep, execRegsStep, execProgStep, evalWordOp, wordOpCost, wordOpInputLen,
    regUpdate, ite_true, initRegs]
  have h1 := (unpairWord_length_le x).1
  have hsc := PolyBound.scale_eval 2 PolyBound.id x.length
  have hid := PolyBound.le_id_eval x.length
  have hc := PolyBound.le_const_eval 2 x.length
  have ha := PolyBound.add_le_eval (PolyBound.id.scale 2) (PolyBound.const 2) x.length
  exact ⟨by omega, trivial⟩

/-- `Σ_0^P = P`. -/
theorem inSigmaP_zero_iff_inP (L : Word → Bool) : InSigmaP 0 L ↔ InP L := Iff.rfl

/-- `Σ_1^P = NP`. -/
theorem inSigmaP_one_iff_inNP (L : Word → Bool) : InSigmaP 1 L ↔ InNP L := Iff.rfl

/-- Monotonicity of the polynomial hierarchy: `Σ_k^P ⊆ Σ_{k+1}^P`. -/
theorem inSigmaP_mono {k : Nat} {L : Word → Bool} (h : InSigmaP k L) : InSigmaP (k + 1) L := by
  induction k generalizing L with
  | zero =>
    refine ⟨PolyBound.const 0, fun u => L (unpairWord u).1, ?_, ?_⟩
    · exact inP_compl (inP_comp_poly h polyComp_unpairFst)
    · intro x
      simp only [PolyBound.const, PolyBound.eval, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
      constructor
      · intro hx
        exact ⟨[], rfl, by simpa [unpairWord_pairWord] using hx⟩
      · rintro ⟨w, _, hw⟩
        simpa [unpairWord_pairWord] using hw
  | succ k ih =>
    rcases h with ⟨wBound, B, hB, hspec⟩
    exact ⟨wBound, B, ih hB, hspec⟩

/-- Transitive monotonicity: `j ≤ k → Σ_j^P ⊆ Σ_k^P`. -/
theorem inSigmaP_mono_le {j k : Nat} (hjk : j ≤ k) {L : Word → Bool} (h : InSigmaP j L) :
    InSigmaP k L := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact inSigmaP_mono ih

/-- Helper transducer: given `pairWord x w'`, computes `pairWord (f x) (w'.take (W.eval (f x).length))`
in polynomial time whenever `f` is `PolyComp`. -/
private theorem polyComp_witnessLift (W : PolyBound) {f : Word → Word} (hf : PolyComp f) :
    PolyComp (fun y =>
      let p := unpairWord y
      pairWord (f p.1) (p.2.take (W.eval (f p.1).length))) := by
  rcases hf with ⟨P_f, t_f, hff, hPf⟩
  have ⟨q_f, hqf⟩ := PolyComp.output_length_le ⟨P_f, t_f, hff, hPf⟩
  let off : Nat := 7
  let prog : ExpOracleProg := seqList [
    .assign 1 (.unpairFst 0),
    .assign 2 (.unpairSnd 0),
    callSub1 off P_f 1 3,
    .assign 4 (.polyEval W 3),
    .assign 5 (.takeBits 2 4),
    .assign 0 (.pair 3 5)
  ]
  let c₀ := P_f.maxReg + 60
  let pLen := (q_f.add (W.comp q_f)).add PolyBound.id
  let t : PolyBound :=
    ((t_f.add pLen).scale 20).add (PolyBound.const c₀)
  refine ⟨prog, t, ?_, ?_⟩
  · simp [prog, seqList, ExpOracleProg.oracleFree, callSub1_oracleFree, hff]
  · intro y
    set R : Nat → Word → Bool := fun _ _ => false
    let x := (unpairWord y).1
    let w' := (unpairWord y).2
    have hxy := unpairWord_length_le y
    set r2 : Regs := regUpdate (regUpdate (initRegs y) 1 x) 2 w'
    have hr2_1 : r2 1 = x := by simp [r2, regUpdate]
    have hr2_2 : r2 2 = w' := by simp [r2, regUpdate]
    have hcall := execProgStep_callSub1 R off P_f 1 3 (by omega) (by omega) r2 0
    rw [hr2_1] at hcall
    rcases hcall with ⟨hcr, hcc, _⟩
    set r3 := (execProgStep R (callSub1 off P_f 1 3) r2 0).1
    have hr3_2 : r3 2 = w' := by rw [hcr 2 (by omega)]; simp [regUpdate, hr2_2]
    have hr3_3 : r3 3 = f x := by
      rw [hcr 3 (by omega)]; simp only [regUpdate, ite_true]; exact (hPf x).2
    have hfc := (hPf x).1
    simp only [execCostStep] at hfc
    have hxle : x.length ≤ y.length := hxy.1
    have hwle : w'.length ≤ y.length := hxy.2
    have hfxle : (f x).length ≤ q_f.eval y.length :=
      le_trans (hqf x) (q_f.eval_mono hxle)
    have hWle : W.eval (f x).length ≤ (W.comp q_f).eval y.length :=
      le_trans (W.eval_mono hfxle) (PolyBound.comp_le_eval W q_f y.length)
    have htf : t_f.eval x.length ≤ t_f.eval y.length := t_f.eval_mono hxle
    have hnb : (natToBits (W.eval (f x).length)).length ≤ W.eval (f x).length :=
      natToBits_length_le _
    have htake_len : (w'.take (W.eval (f x).length)).length ≤ w'.length := by
      rw [List.length_take]; exact Nat.min_le_right _ _
    have hpair_len : (pairWord (f x) (w'.take (W.eval (f x).length))).length =
        2 * (f x).length + 2 + (w'.take (W.eval (f x).length)).length :=
      pairWord_length _ _
    simp only [prog, seqList, execCostStep, execRegsStep, execProgStep]
    have hstep12 : regUpdate (regUpdate (initRegs y) 1 (evalWordOp (.unpairFst 0) (initRegs y))) 2
        (evalWordOp (.unpairSnd 0) (regUpdate (initRegs y) 1
          (evalWordOp (.unpairFst 0) (initRegs y)))) = r2 := by
      simp [r2, evalWordOp, regUpdate, initRegs, x, w']
    rw [hstep12]
    dsimp only [r3] at hr3_2 hr3_3
    simp only [evalWordOp, wordOpCost, wordOpInputLen, regUpdate, initRegs]
    have hne43 : (3 : Nat) ≠ 4 := by decide
    have hne42 : (2 : Nat) ≠ 4 := by decide
    have hne53 : (3 : Nat) ≠ 5 := by decide
    simp only [hne43, hne42, hne53, ite_true, ite_false, hr3_2, hr3_3, bitsToNat_natToBits]
    constructor
    · dsimp only [t, pLen]
      have ha1 := PolyBound.add_le_eval q_f (W.comp q_f) y.length
      have ha2 := PolyBound.add_le_eval (q_f.add (W.comp q_f)) PolyBound.id y.length
      have ha3 := PolyBound.add_le_eval t_f ((q_f.add (W.comp q_f)).add PolyBound.id) y.length
      have hsc := PolyBound.scale_eval 20 (t_f.add ((q_f.add (W.comp q_f)).add PolyBound.id)) y.length
      have hid := PolyBound.le_id_eval y.length
      have hc0 := PolyBound.le_const_eval c₀ y.length
      have ha4 := PolyBound.add_le_eval
        ((t_f.add ((q_f.add (W.comp q_f)).add PolyBound.id)).scale 20) (PolyBound.const c₀) y.length
      have h01 : (0 : Nat) ≠ 1 := by decide
      simp only [h01, ite_false]
      dsimp only [x, w'] at hxle hwle hfxle hWle htf hnb htake_len hpair_len hcc hfc ⊢
      omega
    · rfl

/-- Every level `Σ_k^P` is closed under polynomial-time many-one reductions (`PolyComp`). -/
theorem inSigmaP_comp_poly {k : Nat} {L : Word → Bool} {f : Word → Word}
    (hL : InSigmaP k L) (hf : PolyComp f) : InSigmaP k (fun x => L (f x)) := by
  induction k generalizing L f with
  | zero => exact inP_comp_poly hL hf
  | succ k ih =>
    rcases hL with ⟨W, B, hB, hspec⟩
    have ⟨q_f, hqf⟩ := PolyComp.output_length_le hf
    refine ⟨W.comp q_f,
      fun y => B (pairWord (f (unpairWord y).1) ((unpairWord y).2.take (W.eval (f (unpairWord y).1).length))),
      ?_, ?_⟩
    · exact ih hB (polyComp_witnessLift W hf)
    · intro x
      rw [hspec (f x)]
      have hWle : W.eval (f x).length ≤ (W.comp q_f).eval x.length :=
        le_trans (W.eval_mono (hqf x)) (PolyBound.comp_le_eval W q_f x.length)
      constructor
      · rintro ⟨w, hwlen, hBw⟩
        let w' := w ++ List.replicate ((W.comp q_f).eval x.length - W.eval (f x).length) false
        refine ⟨w', ?_, ?_⟩
        · simp [w', hwlen]; omega
        · simp only [unpairWord_pairWord]
          have htake : w'.take (W.eval (f x).length) = w := by
            simp [w', hwlen]
          rwa [htake]
      · rintro ⟨w', hw'len, hBw'⟩
        simp only [unpairWord_pairWord] at hBw'
        refine ⟨w'.take (W.eval (f x).length), ?_, hBw'⟩
        simp [List.length_take]
        omega

/-- Simultaneous closure of `Σ_k^P` under conjunction and disjunction with any `P`-decidable
guard predicate. -/
theorem inSigmaP_and_or_inP (k : Nat) :
    (∀ {G L : Word → Bool}, InP G → InSigmaP k L → InSigmaP k (fun x => G x && L x)) ∧
    (∀ {G L : Word → Bool}, InP G → InSigmaP k L → InSigmaP k (fun x => G x || L x)) := by
  induction k with
  | zero =>
    exact ⟨fun hG hL => inP_and hG hL, fun hG hL => inP_or hG hL⟩
  | succ k ih =>
    constructor
    · intro G L hG hL
      rcases hL with ⟨W, B, hB, hspec⟩
      refine ⟨W, fun u => G (unpairWord u).1 && B u, ?_, ?_⟩
      · have hnot : (fun u => !(G (unpairWord u).1 && B u)) =
            (fun u => !(G (unpairWord u).1) || !B u) := by
          funext u; cases G (unpairWord u).1 <;> cases B u <;> rfl
        rw [hnot]
        exact ih.2 (inP_compl (inP_comp_poly hG polyComp_unpairFst)) hB
      · intro x
        simp only [Bool.and_eq_true, hspec x, unpairWord_pairWord]
        constructor
        · rintro ⟨hGx, w, hw, hBw⟩
          exact ⟨w, hw, hGx, hBw⟩
        · rintro ⟨w, hw, hGx, hBw⟩
          exact ⟨hGx, w, hw, hBw⟩
    · intro G L hG hL
      rcases hL with ⟨W, B, hB, hspec⟩
      refine ⟨W, fun u => G (unpairWord u).1 || B u, ?_, ?_⟩
      · have hnot : (fun u => !(G (unpairWord u).1 || B u)) =
            (fun u => !(G (unpairWord u).1) && !B u) := by
          funext u; cases G (unpairWord u).1 <;> cases B u <;> rfl
        rw [hnot]
        exact ih.1 (inP_compl (inP_comp_poly hG polyComp_unpairFst)) hB
      · intro x
        simp only [Bool.or_eq_true, hspec x, unpairWord_pairWord]
        constructor
        · rintro (hGx | ⟨w, hw, hBw⟩)
          · exact ⟨List.replicate (W.eval x.length) false, List.length_replicate, Or.inl hGx⟩
          · exact ⟨w, hw, Or.inr hBw⟩
        · rintro ⟨w, hw, hGx | hBw⟩
          · exact Or.inl hGx
          · exact Or.inr ⟨w, hw, hBw⟩

/-- Closure of `Σ_k^P` under conjunction with a `P`-decidable guard. -/
theorem inSigmaP_and_inP {k : Nat} {G L : Word → Bool} (hG : InP G) (hL : InSigmaP k L) :
    InSigmaP k (fun x => G x && L x) :=
  (inSigmaP_and_or_inP k).1 hG hL

/-- Closure of `Σ_k^P` under disjunction with a `P`-decidable guard. -/
theorem inSigmaP_or_inP {k : Nat} {G L : Word → Bool} (hG : InP G) (hL : InSigmaP k L) :
    InSigmaP k (fun x => G x || L x) :=
  (inSigmaP_and_or_inP k).2 hG hL

/-- Computable prefix-extension oracle associated with witness bound `wBound` and verifier `B`:
accepts `z = pairWord φ u` iff `|u| ≤ wBound(|φ|)` and `u` extends to a full witness `w = u ++ v`
of length `wBound(|φ|)` satisfying `B (pairWord φ w) = true`. -/
def prefixOracle (wBound : PolyBound) (B : Word → Bool) (z : Word) : Bool :=
  let p := unpairWord z
  let φ := p.1
  let u := p.2
  (z == pairWord φ u) && decide (u.length ≤ wBound.eval φ.length) &&
    (wordsOfLength (wBound.eval φ.length - u.length)).any (fun v => B (pairWord φ (u ++ v)))

/-- Exact specification of `prefixOracle` on paired inputs `pairWord φ u`. -/
theorem prefixOracle_pairWord_iff (wBound : PolyBound) (B : Word → Bool) (φ u : Word) :
    prefixOracle wBound B (pairWord φ u) = true ↔
      u.length ≤ wBound.eval φ.length ∧
      ∃ v : Word, v.length = wBound.eval φ.length - u.length ∧ B (pairWord φ (u ++ v)) = true := by
  simp only [prefixOracle, unpairWord_pairWord, beq_self_eq_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, mem_wordsOfLength_iff]

/-- On empty prefix `u = []`, `prefixOracle` coincides with the existential language `A(φ)`. -/
theorem prefixOracle_nil_iff (wBound : PolyBound) (B : Word → Bool) (φ : Word) :
    prefixOracle wBound B (pairWord φ []) = true ↔
      ∃ w : Word, w.length = wBound.eval φ.length ∧ B (pairWord φ w) = true := by
  rw [prefixOracle_pairWord_iff]
  simp

/-- Guard predicate checking `z = pairWord φ u ∧ |u| ≤ wBound(|φ|)`. -/
private def prefixGuard (wBound : PolyBound) (z : Word) : Bool :=
  let p := unpairWord z
  (z == pairWord p.1 p.2) && decide (p.2.length ≤ wBound.eval p.1.length)

/-- `prefixGuard` is decidable in `P`. -/
private theorem prefixGuard_inP (wBound : PolyBound) : InP (prefixGuard wBound) := by
  let prog : ExpOracleProg := seqList [
    .assign 1 (.unpairFst 0),
    .assign 2 (.unpairSnd 0),
    .assign 3 (.pair 1 2),
    .assign 4 (.eqWord 0 3),
    .assign 5 (.lenBits 2),
    .assign 6 (.polyEval wBound 1),
    .assign 7 (.succBin 6),
    .assign 8 (.ltBin 5 7),
    .assign 0 (.andBit 4 8)
  ]
  let t : PolyBound := ((PolyBound.id.add wBound).scale 20).add (PolyBound.const 40)
  refine ⟨prog, t, rfl, fun z => ?_⟩
  have hz := unpairWord_length_le z
  have hW : wBound.eval (unpairWord z).1.length ≤ wBound.eval z.length :=
    wBound.eval_mono hz.1
  have hnb1 : (natToBits (unpairWord z).2.length).length ≤ z.length :=
    le_trans (natToBits_length_le _) hz.2
  have hnb2 : (natToBits (wBound.eval (unpairWord z).1.length)).length ≤ wBound.eval z.length :=
    le_trans (natToBits_length_le _) hW
  have hnb3 : (natToBits (wBound.eval (unpairWord z).1.length + 1)).length ≤
      wBound.eval z.length + 1 :=
    le_trans (natToBits_length_le _) (by omega)
  have hp : (pairWord (unpairWord z).1 (unpairWord z).2).length =
      2 * (unpairWord z).1.length + 2 + (unpairWord z).2.length := pairWord_length _ _
  simp [prog, seqList, execCostStep, execRegsStep, execProgStep, evalWordOp, wordOpCost,
    wordOpInputLen, regUpdate, initRegs, bitsToNat_natToBits]
  constructor
  · dsimp only [t]
    have ha1 := PolyBound.add_le_eval PolyBound.id wBound z.length
    have hsc := PolyBound.scale_eval 20 (PolyBound.id.add wBound) z.length
    have hid := PolyBound.le_id_eval z.length
    have hc := PolyBound.le_const_eval 40 z.length
    have ha2 := PolyBound.add_le_eval ((PolyBound.id.add wBound).scale 20) (PolyBound.const 40) z.length
    omega
  · simp only [wordToBool, List.headD_cons, prefixGuard]
    have hlt : decide ((unpairWord z).2.length < wBound.eval (unpairWord z).1.length + 1) =
        decide ((unpairWord z).2.length ≤ wBound.eval (unpairWord z).1.length) := by
      by_cases h : (unpairWord z).2.length ≤ wBound.eval (unpairWord z).1.length <;> simp [h] <;> omega
    rw [hlt]

/-- Word map `(z, v') ↦ pairWord φ (u ++ v'.take (wBound(|φ|) - |u|))` is `PolyComp`. -/
private theorem polyComp_prefixExtract (wBound : PolyBound) :
    PolyComp (fun y =>
      let z := (unpairWord y).1
      let v' := (unpairWord y).2
      let φ := (unpairWord z).1
      let u := (unpairWord z).2
      pairWord φ (u ++ v'.take (wBound.eval φ.length - u.length))) := by
  let prog : ExpOracleProg := seqList [
    .assign 1 (.unpairFst 0),
    .assign 2 (.unpairSnd 0),
    .assign 3 (.unpairFst 1),
    .assign 4 (.unpairSnd 1),
    .assign 5 (.polyEval wBound 3),
    .assign 6 (.lenBits 4),
    .assign 7 (.subBin 5 6),
    .assign 8 (.takeBits 2 7),
    .assign 9 (.append 4 8),
    .assign 0 (.pair 3 9)
  ]
  let t : PolyBound := ((PolyBound.id.add wBound).scale 30).add (PolyBound.const 50)
  refine ⟨prog, t, rfl, fun y => ?_⟩
  let z := (unpairWord y).1
  let v' := (unpairWord y).2
  let φ := (unpairWord z).1
  let u := (unpairWord z).2
  have hy := unpairWord_length_le y
  have hz := unpairWord_length_le z
  have hW : wBound.eval φ.length ≤ wBound.eval y.length :=
    wBound.eval_mono (le_trans hz.1 hy.1)
  have hnb1 : (natToBits (wBound.eval φ.length)).length ≤ wBound.eval y.length :=
    le_trans (natToBits_length_le _) hW
  have hnb2 : (natToBits u.length).length ≤ y.length :=
    le_trans (natToBits_length_le _) (le_trans hz.2 hy.1)
  have hnb3 : (natToBits (wBound.eval φ.length - u.length)).length ≤ wBound.eval y.length :=
    le_trans (natToBits_length_le _) (by omega)
  have htk : (v'.take (wBound.eval φ.length - u.length)).length ≤ y.length :=
    le_trans (by rw [List.length_take]; exact Nat.min_le_right _ _) hy.2
  simp [prog, seqList, execCostStep, execRegsStep, execProgStep, evalWordOp, wordOpCost,
    wordOpInputLen, regUpdate, initRegs, bitsToNat_natToBits]
  have hpl : (pairWord φ (u ++ v'.take (wBound.eval φ.length - u.length))).length =
      2 * φ.length + 2 + (u.length + (v'.take (wBound.eval φ.length - u.length)).length) := by
    rw [pairWord_length, List.length_append]
  dsimp only [t]
  have ha1 := PolyBound.add_le_eval PolyBound.id wBound y.length
  have hsc := PolyBound.scale_eval 30 (PolyBound.id.add wBound) y.length
  have hid := PolyBound.le_id_eval y.length
  have hc := PolyBound.le_const_eval 50 y.length
  have ha2 := PolyBound.add_le_eval ((PolyBound.id.add wBound).scale 30) (PolyBound.const 50) y.length
  have hφ : φ.length ≤ y.length := le_trans hz.1 hy.1
  have hu : u.length ≤ y.length := le_trans hz.2 hy.1
  dsimp only [z, v', φ, u] at hpl hnb1 hnb2 hnb3 htk hφ hu
  omega

/-- **Prefix-Extension Closure of `Σ_{k+1}^P`:**
If `!B ∈ Σ_k^P`, then the prefix-extension oracle `prefixOracle wBound B` belongs to `Σ_{k+1}^P`. -/
theorem inSigmaP_prefixOracle {k : Nat} (wBound : PolyBound) {B : Word → Bool}
    (hB : InSigmaP k (fun u => !B u)) :
    InSigmaP (k + 1) (prefixOracle wBound B) := by
  let extFn : Word → Word := fun y =>
    let z := (unpairWord y).1
    let v' := (unpairWord y).2
    let φ := (unpairWord z).1
    let u := (unpairWord z).2
    pairWord φ (u ++ v'.take (wBound.eval φ.length - u.length))
  refine ⟨wBound, fun y => prefixGuard wBound (unpairWord y).1 && B (extFn y), ?_, ?_⟩
  · have hnot : (fun y => !(prefixGuard wBound (unpairWord y).1 && B (extFn y))) =
        (fun y => !(prefixGuard wBound (unpairWord y).1) || !(B (extFn y))) := by
      funext y; cases prefixGuard wBound (unpairWord y).1 <;> cases B (extFn y) <;> rfl
    rw [hnot]
    exact inSigmaP_or_inP
      (inP_compl (inP_comp_poly (prefixGuard_inP wBound) polyComp_unpairFst))
      (inSigmaP_comp_poly hB (polyComp_prefixExtract wBound))
  · intro z
    let φ := (unpairWord z).1
    let u := (unpairWord z).2
    have hφle : φ.length ≤ z.length := (unpairWord_length_le z).1
    have hWle : wBound.eval φ.length ≤ wBound.eval z.length := wBound.eval_mono hφle
    simp only [prefixOracle, prefixGuard, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, mem_wordsOfLength_iff, unpairWord_pairWord, extFn]
    constructor
    · rintro ⟨⟨hpair, hulen⟩, v, hvlen, hBv⟩
      let v' := v ++ List.replicate (wBound.eval z.length - (wBound.eval φ.length - u.length)) false
      refine ⟨v', ?_, ⟨hpair, hulen⟩, ?_⟩
      · simp only [v', List.length_append, List.length_replicate, hvlen]
        dsimp only [φ, u] at hWle ⊢
        omega
      · have htake : v'.take (wBound.eval (unpairWord z).1.length - (unpairWord z).2.length) = v := by
          dsimp only [v', φ, u]
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        rwa [htake]
    · rintro ⟨v', hv'len, ⟨hpair, hulen⟩, hBv'⟩
      refine ⟨⟨hpair, hulen⟩,
        v'.take (wBound.eval (unpairWord z).1.length - (unpairWord z).2.length), ?_, hBv'⟩
      simp only [List.length_take]
      dsimp only [φ, u] at hWle
      omega

/-- **`EXP^{Σ_0^P} = EXP^P = EXP`:** any oracle in `P` can be inlined into an `EXP` machine
via `replaceOracle` + `callSub1` while keeping runtime in `2^{poly(n)}`. -/
theorem inEXPSigmaP_zero_iff_inEXP (L : Word → Bool) : InEXPSigmaP 0 L ↔ InEXP L := by
  constructor
  · rintro ⟨A, hA, P_M, t_M, hMcost, hMdec⟩
    rcases hA with ⟨P_A, t_A, hfA, hPA⟩
    let off := max P_M.maxReg 1
    let H : Nat → Nat → ExpOracleProg := fun dst src =>
      .seq (callSub1 off P_A src dst) (.assign dst (.headBit dst))
    let prog : ExpOracleProg := P_M.replaceOracle H
    let pC : PolyBound :=
      ((t_A.expOfPoly t_M).add t_M).add (PolyBound.const (P_A.maxReg + 20))
    let t_total : PolyBound := t_M.add pC
    refine ⟨prog, t_total,
      replaceOracle_oracleFree H
        (fun d s => by simp [H, ExpOracleProg.oracleFree, callSub1_oracleFree, hfA]) P_M, ?_⟩
    intro x
    let R0 : Nat → Word → Bool := fun _ _ => false
    let simR : Nat → Word → Bool := fun _ q => A q
    let B := expBound t_M x.length
    let C := P_A.maxReg + 5 * B + 4 * t_A.eval B + 20
    have hsim := execProgStep_replaceOracle_sim R0 simR H off B C (fun _ _ => True)
      (fun _ _ _ _ _ => trivial)
      (fun dst src regs q rIdx hdst hsrc _ hqlen => by
        have hc := execProgStep_callSub1 R0 off P_A src dst hsrc hdst regs rIdx
        rcases hc with ⟨hcr, hcc, _⟩
        have hq0 := execProgStep_oracleFree_q R0 P_A hfA (initRegs (regs src)) rIdx 0
        have hPA_c := (hPA (regs src)).1
        have hPA_d := (hPA (regs src)).2
        simp only [execCostStep, execRegsStep] at hPA_c hPA_d
        have hPA_c' : (execProgStep R0 P_A (initRegs (regs src)) rIdx).2.1 ≤ t_A.eval B := by
          rw [hq0.2.1]
          exact le_trans hPA_c (t_A.eval_mono (Nat.le_of_lt hqlen))
        have hPA_d' : wordToBool ((execProgStep R0 P_A (initRegs (regs src)) rIdx).1 0) =
            A (regs src) := by
          rw [hq0.1]; exact hPA_d
        have houtlen : ((execProgStep R0 P_A (initRegs (regs src)) rIdx).1 0).length ≤
            max (regs src).length (execProgStep R0 P_A (initRegs (regs src)) rIdx).2.1 := by
          simpa [initRegs] using execRegsStep_length_le R0 P_A (initRegs (regs src)) rIdx 0
        simp only [H, execProgStep, evalWordOp, wordOpCost, wordOpInputLen, List.length_singleton]
        set r1 := (execProgStep R0 (callSub1 off P_A src dst) regs rIdx).1
        have hr1_dst : r1 dst = (execProgStep R0 P_A (initRegs (regs src)) rIdx).1 0 := by
          rw [hcr dst hdst]; simp [regUpdate]
        refine ⟨trivial, ?_, ?_⟩
        · intro r hr
          by_cases heq : r = dst
          · subst heq; simp only [regUpdate, ite_true, hr1_dst, hPA_d', simR]
          · simp only [regUpdate, heq, ite_false]
            rw [hcr r hr]; simp [regUpdate, heq]
        · rw [hr1_dst]; omega)
      P_M (Nat.le_max_left _ _) (initRegs x) (initRegs x) 0 0 trivial (fun _ _ => rfl)
      (hMcost simR x)
    rcases hsim with ⟨_, hAg, hCost⟩
    have hM_c := hMcost simR x
    have hM_d := hMdec x
    simp only [execCostStep, execRegsStep] at hM_c hM_d ⊢
    constructor
    · have hC_le : C + 1 ≤ expBound pC x.length := by
        have hTA : t_A.eval B ≤ expBound (t_A.expOfPoly t_M) x.length :=
          PolyBound.expOfPoly_bound t_A t_M x.length
        have hE1 : expBound (t_A.expOfPoly t_M) x.length ≤
            expBound ((t_A.expOfPoly t_M).add t_M) x.length := by
          unfold expBound
          exact Nat.pow_le_pow_right (by omega)
            (le_trans (Nat.le_add_right _ _) (PolyBound.add_le_eval _ _ x.length))
        have hE2 : B ≤ expBound ((t_A.expOfPoly t_M).add t_M) x.length := by
          unfold B expBound
          exact Nat.pow_le_pow_right (by omega)
            (le_trans (Nat.le_add_left _ _) (PolyBound.add_le_eval _ _ x.length))
        have hconst : P_A.maxReg + 21 ≤ 2 ^ (P_A.maxReg + 20) := by
          have := nat_le_two_pow (P_A.maxReg + 20)
          have h1 : 1 ≤ 2 ^ 19 := Nat.one_le_pow _ _ (by omega)
          have h2 : P_A.maxReg + 20 ≤ 2 ^ (P_A.maxReg + 20) := this
          -- `2^(k+20) ≥ k + 21` for all `k`
          have h20 : 21 ≤ 2 ^ 20 := by decide
          induction P_A.maxReg with
          | zero => exact h20
          | succ k ih =>
            have hpow : 2 ^ (k + 1 + 20) = 2 ^ (k + 20) * 2 := by
              rw [show k + 1 + 20 = (k + 20) + 1 by omega, Nat.pow_succ]
            omega
        have hM1 : 1 ≤ expBound ((t_A.expOfPoly t_M).add t_M) x.length :=
          Nat.one_le_pow _ _ (by omega)
        have hE3 : 10 * expBound ((t_A.expOfPoly t_M).add t_M) x.length + (P_A.maxReg + 21) ≤
            2 ^ ((P_A.maxReg + 20) + ((t_A.expOfPoly t_M).add t_M).eval x.length) := by
          rw [Nat.pow_add]
          have hpow16 : 11 ≤ 2 ^ (P_A.maxReg + 20) := by
            have h20 : 21 ≤ 2 ^ 20 := by decide
            have hle : 2 ^ 20 ≤ 2 ^ (P_A.maxReg + 20) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hmul : 11 * expBound ((t_A.expOfPoly t_M).add t_M) x.length ≤
              2 ^ (P_A.maxReg + 20) * expBound ((t_A.expOfPoly t_M).add t_M) x.length :=
            Nat.mul_le_mul_right _ hpow16
          have hmul2 : P_A.maxReg + 21 ≤
              2 ^ (P_A.maxReg + 20) * expBound ((t_A.expOfPoly t_M).add t_M) x.length :=
            le_trans hconst (Nat.le_mul_of_pos_right _ (by omega))
          have hmul10 : 10 * expBound ((t_A.expOfPoly t_M).add t_M) x.length +
              (P_A.maxReg + 21) ≤
              (10 + 2 ^ (P_A.maxReg + 20)) * expBound ((t_A.expOfPoly t_M).add t_M) x.length := by
            rw [Nat.add_mul]
            omega
          -- Even cleaner: `2^(k+20) ≥ 16 + k + 21`? Not for k=0 (16+21=37 ≤ 2^20)!
          have h10k : 10 + (P_A.maxReg + 21) ≤ 2 ^ (P_A.maxReg + 20) := by
            induction P_A.maxReg with
            | zero => decide
            | succ k ih =>
              have hpow : 2 ^ (k + 1 + 20) = 2 ^ (k + 20) * 2 := by
                rw [show k + 1 + 20 = (k + 20) + 1 by omega, Nat.pow_succ]
              omega
          have hfin : 10 * expBound ((t_A.expOfPoly t_M).add t_M) x.length + (P_A.maxReg + 21) ≤
              (10 + (P_A.maxReg + 21)) * expBound ((t_A.expOfPoly t_M).add t_M) x.length := by
            rw [Nat.add_mul]
            have : P_A.maxReg + 21 ≤ (P_A.maxReg + 21) * expBound ((t_A.expOfPoly t_M).add t_M) x.length :=
              Nat.le_mul_of_pos_right _ (by omega)
            omega
          exact le_trans hfin (Nat.mul_le_mul_right _ h10k)
        have hexp_le : (P_A.maxReg + 20) + ((t_A.expOfPoly t_M).add t_M).eval x.length ≤
            pC.eval x.length := by
          dsimp only [pC]
          have hc := PolyBound.le_const_eval (P_A.maxReg + 20) x.length
          have ha := PolyBound.add_le_eval ((t_A.expOfPoly t_M).add t_M)
            (PolyBound.const (P_A.maxReg + 20)) x.length
          omega
        exact le_trans (by omega : C + 1 ≤ 10 * expBound ((t_A.expOfPoly t_M).add t_M) x.length +
            (P_A.maxReg + 21))
          (le_trans hE3 (Nat.pow_le_pow_right (by omega) hexp_le))
      calc
        (execProgStep R0 prog (initRegs x) 0).2.1
            ≤ (execProgStep simR P_M (initRegs x) 0).2.1 * (C + 1) := hCost
        _ ≤ B * expBound pC x.length := Nat.mul_le_mul hM_c hC_le
        _ ≤ expBound (t_M.add pC) x.length := exp_mul_exp_le t_M pC x.length
    · rw [hAg 0 (by omega)]
      exact hM_d
  · intro hL
    exact ⟨fun _ => false, inP_const_false, inEXP_subset_inEXPOracle _ hL⟩

/-- Monotonicity of the exponential oracle tower: `EXP^{Σ_k^P} ⊆ EXP^{Σ_{k+1}^P}`. -/
theorem inEXPSigmaP_mono {k : Nat} {L : Word → Bool} (h : InEXPSigmaP k L) :
    InEXPSigmaP (k + 1) L := by
  rcases h with ⟨A, hA, hM⟩
  exact ⟨A, inSigmaP_mono hA, hM⟩

/-- Transitive monotonicity: `j ≤ k → EXP^{Σ_j^P} ⊆ EXP^{Σ_k^P}`. -/
theorem inEXPSigmaP_mono_le {j k : Nat} (hjk : j ≤ k) {L : Word → Bool} (h : InEXPSigmaP j L) :
    InEXPSigmaP k L := by
  rcases h with ⟨A, hA, hM⟩
  exact ⟨A, inSigmaP_mono_le hjk hA, hM⟩

/-- `EXP ⊆ EXP^{NP}`. -/
theorem inEXP_subset_inEXPNP {L : Word → Bool} (h : InEXP L) : InEXPNP L :=
  inEXPSigmaP_mono ((inEXPSigmaP_zero_iff_inEXP L).mpr h)

/-- `EXP^{NP} ⊆ EXP^{Σ_k^P}` for every `k ≥ 1`. -/
theorem inEXPNP_subset_inEXPSigmaP {k : Nat} (hk : 1 ≤ k) {L : Word → Bool} (h : InEXPNP L) :
    InEXPSigmaP k L :=
  inEXPSigmaP_mono_le hk h

/-! ## Section 6: Sparse-Oracle Advice Compilation (`P^S ⊆ P/poly` and `EXP^{S[poly]} ⊆ EXP/poly`) -/

/-- Membership in `oracleYesUpTo S m` characterizes YES-words of `S` of length `≤ m`. -/
theorem mem_oracleYesUpTo_iff (S : Word → Bool) (m : Nat) (w : Word) :
    w ∈ oracleYesUpTo S m ↔ w.length ≤ m ∧ S w = true := by
  simp [oracleYesUpTo, List.mem_filter, mem_wordsUpTo_iff]

/-- Total census up to length `m` of a sparse oracle is bounded by `(m + 1) * p.eval m`. -/
theorem oracleYesUpTo_length_le (S : Word → Bool) (p : PolyBound)
    (hS : ∀ m, sparseCensus S m ≤ p.eval m) (m : Nat) :
    (oracleYesUpTo S m).length ≤ (m + 1) * p.eval m := by
  induction m with
  | zero =>
    have h0 := hS 0
    simpa [oracleYesUpTo, wordsUpTo, sparseCensus, wordsOfLength] using h0
  | succ m ih =>
    simp only [oracleYesUpTo, wordsUpTo, List.filter_append, List.length_append] at ih ⊢
    have h1 := hS (m + 1)
    unfold sparseCensus at h1
    have hmono : p.eval m ≤ p.eval (m + 1) := p.eval_mono (Nat.le_succ m)
    have hmul : (m + 1) * p.eval m ≤ (m + 1) * p.eval (m + 1) := Nat.mul_le_mul_left _ hmono
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Length of `encodeWordList ws` is at least `ws.length`. -/
theorem length_le_encodeWordList (ws : List Word) :
    ws.length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
    simp only [encodeWordList, pairWord_length, List.length_cons]
    omega

/-- Body of the list-membership loop scanning a right-associated `encodeWordList` word. -/
private def memWordListBody : ExpOracleProg :=
  seqList [
    .assign 5 (.isEmpty 2),
    .assign 6 (.notBit 5),
    .ite 6 (seqList [
      .assign 3 (.unpairFst 2),
      .assign 2 (.unpairSnd 2),
      .assign 7 (.eqWord 0 3),
      .assign 4 (.orBit 4 7)
    ]) .skip
  ]

/-- Concrete oracle-free program checking whether `regs 0` appears in the `encodeWordList`
stored in `regs 1`, writing `[true]` or `[false]` into `regs 0`. -/
def memWordListProg : ExpOracleProg :=
  seqList [
    .assign 2 (.copy 1),
    .assign 4 (.const [false]),
    .assign 8 (.lenBits 1),
    .loop 8 memWordListBody,
    .assign 0 (.copy 4)
  ]

/-- `memWordListProg` is oracle-free. -/
theorem memWordListProg_oracleFree : memWordListProg.oracleFree = true := rfl

/-- Single-step behavior and cost bound of `memWordListBody`. -/
private theorem execProgStep_memWordListBody (R : Nat → Word → Bool) (regs : Regs) (qi : Nat)
    (b : Bool) (h4 : regs 4 = [b]) :
    let res := execProgStep R memWordListBody regs qi
    res.1 0 = regs 0 ∧
    (regs 2 = [] → res.1 2 = [] ∧ res.1 4 = [b]) ∧
    (regs 2 ≠ [] →
      res.1 2 = (unpairWord (regs 2)).2 ∧
      res.1 4 = [b || (regs 0 == (unpairWord (regs 2)).1)]) ∧
    res.2.1 ≤ 10 * (regs 2).length + 2 * (regs 0).length + 30 := by
  have hunp := unpairWord_length_le (regs 2)
  cases h2 : regs 2 with
  | nil =>
    simp [memWordListBody, seqList, execProgStep, evalWordOp, wordOpCost, wordOpInputLen,
      regUpdate, h2, h4, wordToBool]
  | cons hd tl =>
    have hne : (hd :: tl == []) = false := rfl
    simp [memWordListBody, seqList, execProgStep, evalWordOp, wordOpCost, wordOpInputLen,
      regUpdate, h2, h4, wordToBool]
    rw [h2] at hunp
    simp only [List.length_cons] at hunp ⊢
    omega

/-- Multi-step cost and 1-bit output invariant for `memWordListBody`. -/
private theorem execLoop_memWordList_cost (R : Nat → Word → Bool) (q : Word) (bound : Nat) :
    ∀ (k : Nat) (regs : Regs) (qi : Nat) (b : Bool),
      regs 0 = q → (regs 2).length ≤ bound → regs 4 = [b] →
      let res := execLoop (execProgStep R memWordListBody) k regs qi
      res.1 0 = q ∧
      (∃ b', res.1 4 = [b']) ∧
      res.2.1 ≤ k * (10 * bound + 2 * q.length + 30) := by
  intro k
  induction k with
  | zero =>
    intro regs qi b h0 _ h4
    exact ⟨h0, ⟨b, h4⟩, by simp [execLoop]⟩
  | succ k ih =>
    intro regs qi b h0 h2 h4
    have hstep := execProgStep_memWordListBody R regs qi b h4
    rcases hstep with ⟨hs0, hsnil, hscons, hscost⟩
    set r1 := execProgStep R memWordListBody regs qi
    have hr1_0 : r1.1 0 = q := by rw [hs0, h0]
    have hr1_24 : (r1.1 2).length ≤ bound ∧ ∃ b1, r1.1 4 = [b1] := by
      by_cases he : regs 2 = []
      · rcases hsnil he with ⟨h2', h4'⟩
        exact ⟨by rw [h2']; simp, ⟨b, h4'⟩⟩
      · rcases hscons he with ⟨h2', h4'⟩
        exact ⟨by rw [h2']; exact le_trans (unpairWord_length_le _).2 h2,
          ⟨b || (regs 0 == (unpairWord (regs 2)).1), h4'⟩⟩
    rcases hr1_24 with ⟨hr1_2, b1, hr1_4⟩
    have hrest := ih r1.1 r1.2.2 b1 hr1_0 hr1_2 hr1_4
    rcases hrest with ⟨hr2_0, hr2_4, hr2_c⟩
    simp only [execLoop]
    dsimp only [r1] at hscost hr2_0 hr2_4 hr2_c
    refine ⟨hr2_0, hr2_4, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    rw [h0] at hscost
    omega

/-- Exact correctness of `memWordListBody` loop on `encodeWordList ws` whenever `ws.length ≤ k`. -/
private theorem execLoop_memWordList_spec (R : Nat → Word → Bool) (q : Word) :
    ∀ (k : Nat) (ws : List Word) (regs : Regs) (qi : Nat) (b : Bool),
      ws.length ≤ k → regs 0 = q → regs 2 = encodeWordList ws → regs 4 = [b] →
      (execLoop (execProgStep R memWordListBody) k regs qi).1 4 =
        [b || ws.any (fun w => q == w)] := by
  intro k
  induction k with
  | zero =>
    intro ws regs qi b hlen _ _ h4
    have hnil : ws = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    simp [execLoop, h4]
  | succ k ih =>
    intro ws regs qi b hlen h0 h2 h4
    have hstep := execProgStep_memWordListBody R regs qi b h4
    rcases hstep with ⟨hs0, hsnil, hscons, _⟩
    simp only [execLoop]
    cases ws with
    | nil =>
      simp only [encodeWordList] at h2
      rcases hsnil h2 with ⟨h2', h4'⟩
      have hrec := ih [] (execProgStep R memWordListBody regs qi).1
        (execProgStep R memWordListBody regs qi).2.2 b (by simp) (by rw [hs0, h0]) h2' h4'
      simpa using hrec
    | cons w ws =>
      simp only [encodeWordList] at h2
      have hne : regs 2 ≠ [] := by
        rw [h2]; intro hcontra
        have := congrArg List.length hcontra
        rw [pairWord_length] at this
        simp at this
      rcases hscons hne with ⟨h2', h4'⟩
      rw [h2, unpairWord_pairWord] at h2' h4'
      rw [h0] at h4'
      have hrec := ih ws (execProgStep R memWordListBody regs qi).1
        (execProgStep R memWordListBody regs qi).2.2 (b || (q == w))
        (by simp at hlen; omega) (by rw [hs0, h0]) h2' h4'
      simpa [Bool.or_assoc] using hrec

/-- Uniform cost and 1-bit output characterization of `memWordListProg` on arbitrary `(q, a)`. -/
theorem execProgStep_memWordListProg_cost (R : Nat → Word → Bool) (q a : Word) (qi : Nat) :
    let res := execProgStep R memWordListProg (initRegsAdv q a) qi
    (∃ b, res.1 0 = [b]) ∧
    res.2.1 ≤ (a.length + 1) * (10 * a.length + 2 * q.length + 35) := by
  set r3 : Regs :=
    regUpdate (regUpdate (regUpdate (initRegsAdv q a) 2 a) 4 [false]) 8 (natToBits a.length)
  have hr3_0 : r3 0 = q := by simp [r3, regUpdate, initRegsAdv]
  have hr3_2 : r3 2 = a := by simp [r3, regUpdate]
  have hr3_4 : r3 4 = [false] := by simp [r3, regUpdate]
  have hr3_8 : r3 8 = natToBits a.length := by simp [r3, regUpdate]
  have hloop := execLoop_memWordList_cost R q a.length a.length r3 qi false hr3_0 (by rw [hr3_2]) hr3_4
  rcases hloop with ⟨_, ⟨b', hb'⟩, hlc⟩
  have hnb : (natToBits a.length).length ≤ a.length := natToBits_length_le a.length
  have hstep123 :
      regUpdate
        (regUpdate
          (regUpdate (initRegsAdv q a) 2 (evalWordOp (.copy 1) (initRegsAdv q a))) 4
          (evalWordOp (.const [false])
            (regUpdate (initRegsAdv q a) 2 (evalWordOp (.copy 1) (initRegsAdv q a))))) 8
        (evalWordOp (.lenBits 1)
          (regUpdate
            (regUpdate (initRegsAdv q a) 2 (evalWordOp (.copy 1) (initRegsAdv q a))) 4
            (evalWordOp (.const [false])
              (regUpdate (initRegsAdv q a) 2 (evalWordOp (.copy 1) (initRegsAdv q a)))))) = r3 := by
    simp [r3, evalWordOp, regUpdate, initRegsAdv]
  simp only [memWordListProg, seqList, execProgStep]
  rw [hstep123, hr3_8, bitsToNat_natToBits]
  simp only [evalWordOp, wordOpCost, wordOpInputLen, regUpdate, ite_true, initRegsAdv,
    List.length_singleton, hb']
  refine ⟨⟨b', rfl⟩, ?_⟩
  have h01 : (1 : Nat) ≠ 0 := by decide
  have h21 : (1 : Nat) ≠ 2 := by decide
  have h41 : (1 : Nat) ≠ 4 := by decide
  simp only [h01, h21, h41, ite_false]
  have hexp :
      (a.length + 1) * (10 * a.length + 2 * q.length + 35) =
        a.length * (10 * a.length + 2 * q.length + 30) +
          5 * a.length + (10 * a.length + 2 * q.length + 35) := by ring
  omega

/-- Exact specification of `memWordListProg` when `a = encodeWordList ws`. -/
theorem execProgStep_memWordListProg_spec (R : Nat → Word → Bool) (q : Word) (ws : List Word)
    (qi : Nat) :
    (execProgStep R memWordListProg (initRegsAdv q (encodeWordList ws)) qi).1 0 =
      [decide (q ∈ ws)] := by
  set a := encodeWordList ws
  set r3 : Regs :=
    regUpdate (regUpdate (regUpdate (initRegsAdv q a) 2 a) 4 [false]) 8 (natToBits a.length)
  have hstep123 :
      regUpdate
        (regUpdate
          (regUpdate (initRegsAdv q a) 2 (evalWordOp (.copy 1) (initRegsAdv q a))) 4
          (evalWordOp (.const [false])
            (regUpdate (initRegsAdv q a) 2 (evalWordOp (.copy 1) (initRegsAdv q a))))) 8
        (evalWordOp (.lenBits 1)
          (regUpdate
            (regUpdate (initRegsAdv q a) 2 (evalWordOp (.copy 1) (initRegsAdv q a))) 4
            (evalWordOp (.const [false])
              (regUpdate (initRegsAdv q a) 2 (evalWordOp (.copy 1) (initRegsAdv q a)))))) = r3 := by
    simp [r3, evalWordOp, regUpdate, initRegsAdv]
  have hspec := execLoop_memWordList_spec R q a.length ws r3 qi false
    (length_le_encodeWordList ws) (by simp [r3, regUpdate, initRegsAdv])
    (by simp [r3, regUpdate, a]) (by simp [r3, regUpdate])
  simp only [memWordListProg, seqList, execProgStep]
  rw [hstep123]
  have hr3_8 : r3 8 = natToBits a.length := by simp [r3, regUpdate]
  rw [hr3_8, bitsToNat_natToBits]
  simp only [evalWordOp, regUpdate, ite_true, hspec, Bool.false_or]
  have hmem : ws.any (fun w => q == w) = decide (q ∈ ws) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hq; exact ⟨q, hq, rfl⟩
  rw [hmem]

/-- If two reply streams agree on every query made by `p` within length `qMax`, they produce
identical executions on `p`. -/
theorem execProgStep_eq_of_queriesBounded (R₁ R₂ : Nat → Word → Bool) (qMax : Nat)
    (hagree : ∀ qIdx w, w.length ≤ qMax → R₁ qIdx w = R₂ qIdx w)
    (p : ExpOracleProg) (regs : Regs) (q : Nat)
    (hq : QueriesBoundedBy R₁ p regs q qMax) :
    execProgStep R₁ p regs q = execProgStep R₂ p regs q := by
  induction p generalizing regs q with
  | skip => rfl
  | assign _ _ => rfl
  | query dst src =>
    simp only [QueriesBoundedBy] at hq
    simp only [execProgStep, hagree q (regs src) hq]
  | seq p1 p2 ih1 ih2 =>
    simp only [QueriesBoundedBy] at hq
    simp only [execProgStep, ih1 regs q hq.1]
    rw [← ih1 regs q hq.1]
    exact congrArg (fun r2 => (r2.1, (execProgStep R₁ p1 regs q).2.1 + r2.2.1, r2.2.2))
      (ih2 _ _ hq.2)
  | ite c t f iht ihf =>
    simp only [QueriesBoundedBy] at hq
    simp only [execProgStep]
    by_cases hc : wordToBool (regs c) = true
    · simp only [hc, ite_true] at hq ⊢
      rw [iht regs q hq]
    · simp only [hc, Bool.false_eq_true, ite_false] at hq ⊢
      rw [ihf regs q hq]
  | loop b body ih =>
    simp only [QueriesBoundedBy] at hq
    simp only [execProgStep]
    suffices hloop : ∀ k reg qi,
        QueriesBoundedByLoop (fun r q' => QueriesBoundedBy R₁ body r q' qMax)
          (execProgStep R₁ body) k reg qi →
        execLoop (execProgStep R₁ body) k reg qi = execLoop (execProgStep R₂ body) k reg qi by
      rw [hloop (bitsToNat (regs b)) regs q hq]
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ihk =>
      intro reg qi hlk
      simp only [QueriesBoundedByLoop] at hlk
      simp only [execLoop]
      have h1 := ih reg qi hlk.1
      have h2 := ihk (execProgStep R₁ body reg qi).1 (execProgStep R₁ body reg qi).2.2 hlk.2
      rw [h2, h1]

/-- Every execution with total cost `≤ B` automatically asks only queries of length `≤ B`. -/
theorem queriesBoundedBy_of_execCostStep_le (R : Nat → Word → Bool) (p : ExpOracleProg)
    (regs : Regs) (q B : Nat) (hB : execCostStep R p regs q ≤ B) :
    QueriesBoundedBy R p regs q B := by
  induction p generalizing regs q with
  | skip => trivial
  | assign _ _ => trivial
  | query dst src =>
    simp only [execCostStep, execProgStep] at hB
    simp only [QueriesBoundedBy]
    omega
  | seq p1 p2 ih1 ih2 =>
    simp only [execCostStep, execProgStep] at hB
    exact ⟨ih1 regs q (by simp [execCostStep]; omega),
      ih2 _ _ (by simp [execCostStep]; omega)⟩
  | ite c t f iht ihf =>
    simp only [execCostStep, execProgStep] at hB
    simp only [QueriesBoundedBy]
    by_cases hc : wordToBool (regs c) = true
    · simp only [hc, ite_true] at hB ⊢
      exact iht regs q (by simp [execCostStep]; omega)
    · simp only [hc, Bool.false_eq_true, ite_false] at hB ⊢
      exact ihf regs q (by simp [execCostStep]; omega)
  | loop b body ih =>
    simp only [execCostStep, execProgStep] at hB
    simp only [QueriesBoundedBy]
    suffices hloop : ∀ k reg qi,
        (execLoop (execProgStep R body) k reg qi).2.1 ≤ B →
        QueriesBoundedByLoop (fun r q' => QueriesBoundedBy R body r q' B)
          (execProgStep R body) k reg qi by
      exact hloop (bitsToNat (regs b)) regs q (by omega)
    intro k
    induction k with
    | zero => intros; trivial
    | succ k ihk =>
      intro reg qi hlk
      simp only [execLoop] at hlk
      exact ⟨ih reg qi (by simp [execCostStep]; omega), ihk _ _ (by omega)⟩

/-- **Sparse-Oracle Compilation Master Lemma:**
Any clocked oracle program `P_M` making queries of length `≤ qBound(|x|)` to a sparse oracle `S`
can be compiled into an oracle-free polynomial-advice program whose runtime on any advice `a` of
length `≤ pAdv(|x|)` is bounded by `B * poly(|x|, B)` where `B` is `P_M`'s clock. -/
private theorem sparse_oracle_compile_advice
    {S L : Word → Bool} (hS : IsSparse S)
    (P_M : ExpOracleProg) (qBound : PolyBound)
    (clock : Nat → Nat)
    (hMcost : ∀ (R : Nat → Word → Bool) (x : Word), execCostStep R P_M (initRegs x) 0 ≤ clock x.length)
    (hMq : ∀ x : Word, QueriesBoundedBy (fun _ q => S q) P_M (initRegs x) 0 (qBound.eval x.length))
    (hMdec : ∀ x : Word, wordToBool (execRegsStep (fun _ q => S q) P_M (initRegs x) 0 0) = L x) :
    ∃ (P : ExpOracleProg) (pAdv pStep : PolyBound) (adv : Nat → Word),
      P.oracleFree = true ∧
      (∀ n : Nat, (adv n).length ≤ pAdv.eval n) ∧
      (∀ (x a : Word), a.length ≤ pAdv.eval x.length →
        execCostStep (fun _ _ => false) P (initRegsAdv x a) 0 ≤
          (clock x.length + 1) * (pStep.eval x.length + 12 * (pAdv.eval x.length + 1) * clock x.length + 1) +
            2 * pAdv.eval x.length + 5) ∧
      (∀ x : Word,
        wordToBool (execRegsStep (fun _ _ => false) P (initRegsAdv x (adv x.length)) 0 0) = L x) := by
  rcases hS with ⟨pS, hpS⟩
  let advReg : Nat := max P_M.maxReg 2
  let off : Nat := advReg + 1
  let H : Nat → Nat → ExpOracleProg := fun dst src =>
    callSub2 off memWordListProg src advReg dst
  let prog : ExpOracleProg := seqList [
    .assign advReg (.copy 1),
    .assign 1 (.const []),
    P_M.replaceOracle H
  ]
  let pAdv : PolyBound :=
    ((qBound.add (PolyBound.const 1)).mul (pS.comp qBound)).mul
      ((qBound.scale 2).add (PolyBound.const 2))
  let pStep : PolyBound :=
    ((pAdv.add (PolyBound.const 1)).mul ((pAdv.scale 40).add (PolyBound.const 200))).add
      (PolyBound.const (memWordListProg.maxReg + 50))
  let adv : Nat → Word := fun n => encodeWordList (oracleYesUpTo S (qBound.eval n))
  refine ⟨prog, pAdv, pStep, adv, ?_, ?_, ?_, ?_⟩
  · simp only [prog, seqList, ExpOracleProg.oracleFree, Bool.true_and]
    exact replaceOracle_oracleFree H
      (fun d s => callSub2_oracleFree off memWordListProg s advReg d memWordListProg_oracleFree) P_M
  · intro n
    have hcnt := oracleYesUpTo_length_le S pS hpS (qBound.eval n)
    have hel : ∀ w ∈ oracleYesUpTo S (qBound.eval n), w.length ≤ qBound.eval n := fun w hw =>
      ((mem_oracleYesUpTo_iff S (qBound.eval n) w).mp hw).1
    have hlen := encodeWordList_length_le (oracleYesUpTo S (qBound.eval n)) (qBound.eval n) hel
    have h1 : qBound.eval n + 1 ≤ (qBound.add (PolyBound.const 1)).eval n :=
      le_trans (Nat.add_le_add_left (PolyBound.le_const_eval 1 n) _)
        (PolyBound.add_le_eval qBound (PolyBound.const 1) n)
    have h2 : pS.eval (qBound.eval n) ≤ (pS.comp qBound).eval n := PolyBound.comp_le_eval pS qBound n
    have h12 : (oracleYesUpTo S (qBound.eval n)).length ≤
        ((qBound.add (PolyBound.const 1)).mul (pS.comp qBound)).eval n :=
      le_trans hcnt (le_trans (Nat.mul_le_mul h1 h2) (PolyBound.mul_le_eval _ _ n))
    have h3 : 2 * qBound.eval n + 2 ≤ ((qBound.scale 2).add (PolyBound.const 2)).eval n := by
      have hs := PolyBound.scale_eval 2 qBound n
      have hc := PolyBound.le_const_eval 2 n
      have ha := PolyBound.add_le_eval (qBound.scale 2) (PolyBound.const 2) n
      omega
    exact le_trans hlen (le_trans (Nat.mul_le_mul h12 h3) (PolyBound.mul_le_eval _ _ n))
  · intro x a ha
    set R0 : Nat → Word → Bool := fun _ _ => false
    let simR : Nat → Word → Bool := fun _ q =>
      wordToBool ((execProgStep R0 memWordListProg (initRegsAdv q a) 0).1 0)
    let B := clock x.length
    let C := memWordListProg.maxReg + 4 * B + 4 * a.length +
      3 * ((a.length + 1) * (10 * a.length + 2 * B + 35)) + 15
    set initA : Regs := regUpdate (regUpdate (initRegsAdv x a) advReg a) 1 []
    have hinitA_lo : ∀ r < advReg, initA r = initRegs x r := by
      intro r hr
      by_cases h0 : r = 0
      · subst h0; simp [initA, regUpdate, initRegsAdv, initRegs, show (0 : Nat) ≠ advReg by omega]
      · by_cases h1 : r = 1
        · subst h1; simp [initA, regUpdate, initRegs]
        · simp [initA, regUpdate, initRegsAdv, initRegs, h0, h1, show r ≠ advReg by omega]
    have hinitA_adv : initA advReg = a := by
      simp [initA, regUpdate, show advReg ≠ 1 by omega]
    have hsim := execProgStep_replaceOracle_sim R0 simR H advReg B C
      (fun regs _ => regs advReg = a)
      (fun r1 r2 _ hge h => by rw [← hge advReg (le_refl _)]; exact h)
      (fun dst src regs q rIdx hdst hsrc hadv hqlen => by
        have hc := execProgStep_callSub2 R0 off memWordListProg src advReg dst
          (by omega) (by omega) (by omega) regs rIdx
        rcases hc with ⟨hcr, hcc, _⟩
        rw [hadv] at hcr hcc
        have hq0 := execProgStep_oracleFree_q R0 memWordListProg memWordListProg_oracleFree
          (initRegsAdv (regs src) a) rIdx 0
        have hmc := execProgStep_memWordListProg_cost R0 (regs src) a 0
        rcases hmc with ⟨⟨b, hb⟩, hmcost⟩
        have hres0 : (execProgStep R0 memWordListProg (initRegsAdv (regs src) a) rIdx).1 0 = [b] := by
          rw [hq0.1, hb]
        have hsim_eq : simR q (regs src) = b := by simp [simR, hb, wordToBool]
        refine ⟨?_, ?_, ?_⟩
        · rw [hcr advReg (by omega)]; simp [regUpdate, show advReg ≠ dst by omega, hadv]
        · intro r hr
          rw [hcr r (by omega), hres0, hsim_eq]
        · rw [hq0.2.1] at hcc
          have hmul : (a.length + 1) * (10 * a.length + 2 * (regs src).length + 35) ≤
              (a.length + 1) * (10 * a.length + 2 * B + 35) :=
            Nat.mul_le_mul_left _ (by omega)
          dsimp only [H, C]
          omega)
      P_M (le_trans (Nat.le_max_left _ _) (le_refl _))
      (initRegs x) initA 0 0 hinitA_adv hinitA_lo (hMcost simR x)
    rcases hsim with ⟨_, _, hCost⟩
    have hpre : regUpdate (regUpdate (initRegsAdv x a) advReg
        (evalWordOp (.copy 1) (initRegsAdv x a))) 1 [] = initA := by
      simp [initA, evalWordOp, initRegsAdv]
    simp only [prog, seqList, execCostStep, execProgStep]
    rw [show evalWordOp (.const []) (regUpdate (initRegsAdv x a) advReg
        (evalWordOp (.copy 1) (initRegsAdv x a))) = [] from rfl, hpre]
    simp only [wordOpCost, evalWordOp, wordOpInputLen, initRegsAdv, List.length_nil]
    have hC_le : C + 1 ≤ pStep.eval x.length + 12 * (pAdv.eval x.length + 1) * B + 1 := by
      dsimp only [C, pStep]
      have h1 : a.length + 1 ≤ (pAdv.add (PolyBound.const 1)).eval x.length :=
        le_trans (Nat.add_le_add_right ha 1)
          (le_trans (Nat.add_le_add_left (PolyBound.le_const_eval 1 x.length) _)
            (PolyBound.add_le_eval pAdv (PolyBound.const 1) x.length))
      have h2 : 30 * a.length + 150 ≤ ((pAdv.scale 40).add (PolyBound.const 200)).eval x.length := by
        have hs := PolyBound.scale_eval 40 pAdv x.length
        have hc := PolyBound.le_const_eval 200 x.length
        have hadd := PolyBound.add_le_eval (pAdv.scale 40) (PolyBound.const 200) x.length
        omega
      have h12 : (a.length + 1) * (30 * a.length + 150) ≤
          ((pAdv.add (PolyBound.const 1)).mul ((pAdv.scale 40).add (PolyBound.const 200))).eval x.length :=
        le_trans (Nat.mul_le_mul h1 h2) (PolyBound.mul_le_eval _ _ x.length)
      have hc0 := PolyBound.le_const_eval (memWordListProg.maxReg + 50) x.length
      have hadd := PolyBound.add_le_eval
        ((pAdv.add (PolyBound.const 1)).mul ((pAdv.scale 40).add (PolyBound.const 200)))
        (PolyBound.const (memWordListProg.maxReg + 50)) x.length
      have hBmul : (a.length + 1) * B ≤ (pAdv.eval x.length + 1) * B :=
        Nat.mul_le_mul_right B (by omega)
      have hB1 : B ≤ (pAdv.eval x.length + 1) * B := Nat.le_mul_of_pos_left B (by omega)
      have hexp :
          3 * ((a.length + 1) * (10 * a.length + 2 * B + 35)) =
            (a.length + 1) * (30 * a.length + 105) + 6 * ((a.length + 1) * B) := by ring
      have hmul_a : (a.length + 1) * (30 * a.length + 105) + 4 * a.length ≤
          (a.length + 1) * (30 * a.length + 150) := by nlinarith
      have h12B : 12 * (pAdv.eval x.length + 1) * B = 12 * ((pAdv.eval x.length + 1) * B) := by ring
      omega
    have hM := hMcost simR x
    simp only [execCostStep] at hM
    have hprod : (execProgStep simR P_M (initRegs x) 0).2.1 * (C + 1) ≤
        (B + 1) * (pStep.eval x.length + 12 * (pAdv.eval x.length + 1) * B + 1) :=
      Nat.mul_le_mul (by omega) hC_le
    have h10 : (1 : Nat) ≠ 0 := by decide
    simp only [h10, ite_false, ite_true]
    dsimp only [B] at hprod
    omega
  · intro x
    set R0 : Nat → Word → Bool := fun _ _ => false
    set a := adv x.length
    let simR : Nat → Word → Bool := fun _ q =>
      wordToBool ((execProgStep R0 memWordListProg (initRegsAdv q a) 0).1 0)
    let B := clock x.length
    let C := memWordListProg.maxReg + 4 * B + 4 * a.length +
      3 * ((a.length + 1) * (10 * a.length + 2 * B + 35)) + 15
    set initA : Regs := regUpdate (regUpdate (initRegsAdv x a) advReg a) 1 []
    have hinitA_lo : ∀ r < advReg, initA r = initRegs x r := by
      intro r hr
      by_cases h0 : r = 0
      · subst h0; simp [initA, regUpdate, initRegsAdv, initRegs, show (0 : Nat) ≠ advReg by omega]
      · by_cases h1 : r = 1
        · subst h1; simp [initA, regUpdate, initRegs]
        · simp [initA, regUpdate, initRegsAdv, initRegs, h0, h1, show r ≠ advReg by omega]
    have hinitA_adv : initA advReg = a := by
      simp [initA, regUpdate, show advReg ≠ 1 by omega]
    have hsim := execProgStep_replaceOracle_sim R0 simR H advReg B C
      (fun regs _ => regs advReg = a)
      (fun r1 r2 _ hge h => by rw [← hge advReg (le_refl _)]; exact h)
      (fun dst src regs q rIdx hdst hsrc hadv hqlen => by
        have hc := execProgStep_callSub2 R0 off memWordListProg src advReg dst
          (by omega) (by omega) (by omega) regs rIdx
        rcases hc with ⟨hcr, hcc, _⟩
        rw [hadv] at hcr hcc
        have hq0 := execProgStep_oracleFree_q R0 memWordListProg memWordListProg_oracleFree
          (initRegsAdv (regs src) a) rIdx 0
        have hmc := execProgStep_memWordListProg_cost R0 (regs src) a 0
        rcases hmc with ⟨⟨b, hb⟩, hmcost⟩
        have hres0 : (execProgStep R0 memWordListProg (initRegsAdv (regs src) a) rIdx).1 0 = [b] := by
          rw [hq0.1, hb]
        have hsim_eq : simR q (regs src) = b := by simp [simR, hb, wordToBool]
        refine ⟨?_, ?_, ?_⟩
        · rw [hcr advReg (by omega)]; simp [regUpdate, show advReg ≠ dst by omega, hadv]
        · intro r hr; rw [hcr r (by omega), hres0, hsim_eq]
        · rw [hq0.2.1] at hcc
          have hmul : (a.length + 1) * (10 * a.length + 2 * (regs src).length + 35) ≤
              (a.length + 1) * (10 * a.length + 2 * B + 35) :=
            Nat.mul_le_mul_left _ (by omega)
          dsimp only [H, C]
          omega)
      P_M (le_trans (Nat.le_max_left _ _) (le_refl _))
      (initRegs x) initA 0 0 hinitA_adv hinitA_lo (hMcost simR x)
    have hpre : regUpdate (regUpdate (initRegsAdv x a) advReg
        (evalWordOp (.copy 1) (initRegsAdv x a))) 1 [] = initA := by
      simp [initA, evalWordOp, initRegsAdv]
    simp only [prog, seqList, execRegsStep, execProgStep]
    rw [show evalWordOp (.const []) (regUpdate (initRegsAdv x a) advReg
        (evalWordOp (.copy 1) (initRegsAdv x a))) = [] from rfl, hpre]
    rw [hsim.2.1 0 (by omega)]
    have hagree : ∀ qIdx w, w.length ≤ qBound.eval x.length → S w = simR qIdx w := by
      intro qIdx w hw
      simp only [simR, a, adv, execProgStep_memWordListProg_spec, wordToBool, List.headD_cons]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, mem_oracleYesUpTo_iff]
      exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩
    have heq := execProgStep_eq_of_queriesBounded (fun _ q => S q) simR (qBound.eval x.length)
      hagree P_M (initRegs x) 0 (hMq x)
    rw [← heq]
    exact hMdec x

/-- **`P^S ⊆ P/poly` for every sparse oracle `S`.** -/
theorem inPSparse_subset_inPPoly {S L : Word → Bool} (hS : IsSparse S) (hL : InPOracle S L) :
    InPPoly L := by
  rcases hL with ⟨P_M, t_M, hMcost, hMdec⟩
  have hMq : ∀ x, QueriesBoundedBy (fun _ q => S q) P_M (initRegs x) 0 (t_M.eval x.length) :=
    fun x => queriesBoundedBy_of_execCostStep_le _ P_M (initRegs x) 0 (t_M.eval x.length) (hMcost _ x)
  rcases sparse_oracle_compile_advice hS P_M t_M t_M.eval hMcost hMq hMdec with
    ⟨P, pAdv, pStep, adv, hfree, hadv, hcost, hdec⟩
  let pTime : PolyBound :=
    ((t_M.add (PolyBound.const 1)).mul
      ((pStep.add (((pAdv.add (PolyBound.const 1)).scale 12).mul t_M)).add (PolyBound.const 1))).add
      ((pAdv.scale 2).add (PolyBound.const 5))
  refine ⟨P, pAdv, pTime, adv, hfree, hadv, ?_, hdec⟩
  intro x a ha
  have hc := hcost x a ha
  have h1 : t_M.eval x.length + 1 ≤ (t_M.add (PolyBound.const 1)).eval x.length :=
    le_trans (Nat.add_le_add_left (PolyBound.le_const_eval 1 x.length) _)
      (PolyBound.add_le_eval t_M (PolyBound.const 1) x.length)
  have h2a : 12 * (pAdv.eval x.length + 1) * t_M.eval x.length ≤
      (((pAdv.add (PolyBound.const 1)).scale 12).mul t_M).eval x.length := by
    have ha1 : pAdv.eval x.length + 1 ≤ (pAdv.add (PolyBound.const 1)).eval x.length :=
      le_trans (Nat.add_le_add_left (PolyBound.le_const_eval 1 x.length) _)
        (PolyBound.add_le_eval pAdv (PolyBound.const 1) x.length)
    have hs := PolyBound.scale_eval 12 (pAdv.add (PolyBound.const 1)) x.length
    have hm := PolyBound.mul_le_eval ((pAdv.add (PolyBound.const 1)).scale 12) t_M x.length
    have hmul : 12 * (pAdv.eval x.length + 1) * t_M.eval x.length ≤
        ((pAdv.add (PolyBound.const 1)).scale 12).eval x.length * t_M.eval x.length := by
      rw [hs]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 ha1)
    exact le_trans hmul hm
  have h2 : pStep.eval x.length + 12 * (pAdv.eval x.length + 1) * t_M.eval x.length + 1 ≤
      ((pStep.add (((pAdv.add (PolyBound.const 1)).scale 12).mul t_M)).add
        (PolyBound.const 1)).eval x.length := by
    have ha1 := PolyBound.add_le_eval pStep (((pAdv.add (PolyBound.const 1)).scale 12).mul t_M) x.length
    have hc1 := PolyBound.le_const_eval 1 x.length
    have ha2 := PolyBound.add_le_eval (pStep.add (((pAdv.add (PolyBound.const 1)).scale 12).mul t_M))
      (PolyBound.const 1) x.length
    omega
  have h12 := le_trans (Nat.mul_le_mul h1 h2) (PolyBound.mul_le_eval _ _ x.length)
  have h3 : 2 * pAdv.eval x.length + 5 ≤ ((pAdv.scale 2).add (PolyBound.const 5)).eval x.length := by
    have hs := PolyBound.scale_eval 2 pAdv x.length
    have hc5 := PolyBound.le_const_eval 5 x.length
    have ha3 := PolyBound.add_le_eval (pAdv.scale 2) (PolyBound.const 5) x.length
    omega
  have hfin := PolyBound.add_le_eval
    ((t_M.add (PolyBound.const 1)).mul
      ((pStep.add (((pAdv.add (PolyBound.const 1)).scale 12).mul t_M)).add (PolyBound.const 1)))
    ((pAdv.scale 2).add (PolyBound.const 5)) x.length
  dsimp only [pTime]
  omega

/-- **`P^S ⊆ EXP/poly` for every sparse oracle `S`.** -/
theorem inPSparse_subset_inEXPPoly {S L : Word → Bool} (hS : IsSparse S) (hL : InPOracle S L) :
    InEXPPoly L :=
  inPPoly_subset_inEXPPoly (inPSparse_subset_inPPoly hS hL)

/-- **`EXP^{S[poly]} ⊆ EXP/poly` for every sparse oracle `S`:** any `EXP` machine making
polynomially bounded queries to a sparse oracle `S` lies in `EXP/poly`. -/
theorem inEXPSparse_subset_inEXPPoly {S L : Word → Bool} (hS : IsSparse S)
    (hL : InEXPPolyQueryOracle S L) : InEXPPoly L := by
  rcases hL with ⟨P_M, t_M, qBound, hMcost, hMq, hMdec⟩
  rcases sparse_oracle_compile_advice hS P_M qBound (expBound t_M) hMcost hMq hMdec with
    ⟨P, pAdv, pStep, adv, hfree, hadv, hcost, hdec⟩
  let pMid : PolyBound :=
    ((t_M.scale 2).add (pStep.add (pAdv.scale 2))).add (PolyBound.const 10)
  refine ⟨P, pAdv, pMid, adv, hfree, hadv, ?_, hdec⟩
  intro x a ha
  have hc := hcost x a ha
  let B := expBound t_M x.length
  have hBpos : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hB1 : B + 1 ≤ 2 * B := by omega
  have hstep_le : pStep.eval x.length ≤ 2 ^ pStep.eval x.length := nat_le_two_pow _
  have hadv_le : pAdv.eval x.length + 1 ≤ 2 ^ (pAdv.eval x.length + 1) := nat_le_two_pow _
  have h1 : pStep.eval x.length + 12 * (pAdv.eval x.length + 1) * B + 1 ≤
      16 * 2 ^ (pStep.eval x.length + (pAdv.eval x.length + 1) + t_M.eval x.length) := by
    have hpow1 : 2 ^ pStep.eval x.length ≤
        2 ^ (pStep.eval x.length + (pAdv.eval x.length + 1) + t_M.eval x.length) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : 2 ^ (pAdv.eval x.length + 1) * B ≤
        2 ^ (pStep.eval x.length + (pAdv.eval x.length + 1) + t_M.eval x.length) := by
      unfold B expBound
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hpow3 : 1 ≤ 2 ^ (pStep.eval x.length + (pAdv.eval x.length + 1) + t_M.eval x.length) :=
      Nat.one_le_pow _ _ (by omega)
    have hmul : (pAdv.eval x.length + 1) * B ≤ 2 ^ (pAdv.eval x.length + 1) * B :=
      Nat.mul_le_mul_right B hadv_le
    have hassoc : 12 * (pAdv.eval x.length + 1) * B = 12 * ((pAdv.eval x.length + 1) * B) := by ring
    omega
  have h2 : (B + 1) * (pStep.eval x.length + 12 * (pAdv.eval x.length + 1) * B + 1) +
      2 * pAdv.eval x.length + 5 ≤
      2 ^ (2 * t_M.eval x.length + pStep.eval x.length + 2 * pAdv.eval x.length + 10) := by
    have hprod : (B + 1) * (pStep.eval x.length + 12 * (pAdv.eval x.length + 1) * B + 1) ≤
        (2 * B) * (16 * 2 ^ (pStep.eval x.length + (pAdv.eval x.length + 1) + t_M.eval x.length)) :=
      Nat.mul_le_mul hB1 h1
    have h32 : (2 * B) * (16 * 2 ^ (pStep.eval x.length + (pAdv.eval x.length + 1) + t_M.eval x.length)) =
        32 * 2 ^ (2 * t_M.eval x.length + pStep.eval x.length + pAdv.eval x.length + 1) := by
      unfold B expBound
      have hpa : 2 ^ t_M.eval x.length *
          2 ^ (pStep.eval x.length + (pAdv.eval x.length + 1) + t_M.eval x.length) =
          2 ^ (2 * t_M.eval x.length + pStep.eval x.length + pAdv.eval x.length + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      linarith
    have h64 : 2 ^ (2 * t_M.eval x.length + pStep.eval x.length + 2 * pAdv.eval x.length + 10) ≥
        512 * 2 ^ (2 * t_M.eval x.length + pStep.eval x.length + pAdv.eval x.length + 1) := by
      have hle : (2 * t_M.eval x.length + pStep.eval x.length + pAdv.eval x.length + 1) + 9 ≤
          2 * t_M.eval x.length + pStep.eval x.length + 2 * pAdv.eval x.length + 10 := by omega
      have hp := Nat.pow_le_pow_right (n := 2) (by omega) hle
      rw [Nat.pow_add] at hp
      have h29 : 2 ^ 9 = 512 := by decide
      rw [h29] at hp
      omega
    have hadv2 : 2 * pAdv.eval x.length + 5 ≤
        7 * 2 ^ (2 * t_M.eval x.length + pStep.eval x.length + pAdv.eval x.length + 1) := by
      have hp : pAdv.eval x.length ≤ 2 ^ pAdv.eval x.length := nat_le_two_pow _
      have hp2 : 2 ^ pAdv.eval x.length ≤
          2 ^ (2 * t_M.eval x.length + pStep.eval x.length + pAdv.eval x.length + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp3 : 1 ≤ 2 ^ (2 * t_M.eval x.length + pStep.eval x.length + pAdv.eval x.length + 1) :=
        Nat.one_le_pow _ _ (by omega)
      omega
    omega
  have hexp : 2 * t_M.eval x.length + pStep.eval x.length + 2 * pAdv.eval x.length + 10 ≤
      pMid.eval x.length := by
    dsimp only [pMid]
    have hs1 := PolyBound.scale_eval 2 t_M x.length
    have hs2 := PolyBound.scale_eval 2 pAdv x.length
    have ha1 := PolyBound.add_le_eval pStep (pAdv.scale 2) x.length
    have ha2 := PolyBound.add_le_eval (t_M.scale 2) (pStep.add (pAdv.scale 2)) x.length
    have hc10 := PolyBound.le_const_eval 10 x.length
    have ha3 := PolyBound.add_le_eval ((t_M.scale 2).add (pStep.add (pAdv.scale 2)))
      (PolyBound.const 10) x.length
    omega
  exact le_trans hc (le_trans h2 (Nat.pow_le_pow_right (by omega) hexp))

end PNP.BH92
