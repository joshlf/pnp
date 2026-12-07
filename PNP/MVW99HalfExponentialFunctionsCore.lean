/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Half-Exponential Functions, Growth Classes, Circuits, and Exponential-Hierarchy Machines (MVW 1999)

This module lays the analytic and computational foundation for the formalization of
Peter Bro Miltersen, N. V. Vinodchandran, and Osamu Watanabe,
*"Super-Polynomial Versus Half-Exponential Circuit Size in the Exponential Hierarchy"*,
in *5th Annual International Conference on Computing and Combinatorics (COCOON '99)*,
LNCS 1627, pp. 210–220, Springer, 1999 (`doi:10.1007/3-540-48686-0_21`; technical report
BRICS RS-99-46, `doi:10.7146/brics.v6i46.20116`).

## Main Components

1. **Asymptotic Growth Classes (`Section 1`):**
   Formalizes `IsSuperPoly`, `IsSuperQuasiPoly`, `IsSubExp`, `IsHalfExponential`, and the
   MVW99 trade-off feasibility predicates `TradeoffFeasibleDeg` (`E`-scale `2^{O(n)}`),
   `LinearTradeoffFeasible`, and `ExpTradeoffFeasible` (`EXP`-scale `2^{n^{O(1)}}`), along
   with elementary polynomial-versus-exponential bounds.
2. **Explicit Computable Exact Half-Exponential Witness (`halfExp`, `Section 2`):**
   Constructs `halfExp : ℕ → ℕ` directly over `ℕ` via structural-fuel dyadic piecewise-affine
   recursion (`halfExpPairAux`, `halfExpPair`) so every small input reduces directly by `decide`:
   - **Exact functional square root of `2 ^ n`:** `halfExp (halfExp n) = 2 ^ n` for all `n ≥ 2`
     (`halfExp_comp_eq`), together with exact exponential equivariance
     `halfExp (2 ^ n) = 2 ^ (halfExp n)` (`halfExp_two_pow`);
   - Strictly increasing (`halfExp_strictMono`), inflationary (`le_halfExp_succ`), and computable;
   - Unconditional growth-class memberships: `halfExp_isSuperPoly`, `halfExp_isSuperQuasiPoly`,
     `halfExp_isSubExp`, `halfExp_subExp_poly_arg` (`halfExp (n ^ k) < 2 ^ n` eventually), and
     `halfExp_isHalfExponential`;
   - Exact resilience bounds: linear-scaling `E`-scale resilience
     `halfExp (c * halfExp n + b) ≤ 2 ^ (C * n)` (`halfExp_linear_comp_upper`),
     full polynomial-scaling `EXP`-scale resilience
     `halfExp (c * (halfExp n + 1) ^ d) ≤ 2 ^ (n ^ K)` (`halfExp_poly_comp_upper`),
     the `E`-scale log-adjusted witness `halfExpE`, and fixed-degree roots `halfExpRoot d`.
3. **Binary Words, Lexicographic Order, and Concrete Fan-In-2 Boolean Circuits (`Section 3`):**
   Defines binary words (`Word`), self-delimiting pairs/triples, big-endian word indexing,
   lexicographic order (`wordLexLt`), concrete fan-in-2 DAG Boolean circuits (`BoolCircuit`),
   circuit size classes (`HasCircuitSize`, `InSize`, `InIOSize`, `HasPolyCircuits`), prefix projection,
   the Shannon-tree circuit upper bound (`shannonTreeCircuit`), and a fixed-width binary codec
   (`encodeCircuit`, `decodeCircuit`) with explicit `O((s + 1) * log₂(m + s + 2))` bit length.
4. **Concrete Clocked Oracle Programs and Exponential-Hierarchy Classes (`Section 4`):**
   Defines a concrete countable syntactic language `OracleProg` (and pure specialization
   `WordProg`) of clocked word transducers with explicit polynomial clocks (`runProg_steps_le_clock`),
   time-constructibility (`IsETimeConstructible`, `IsEXPTimeConstructible`), and grounds
   `InP`, `InNP`, `InCoNP`, `InSigma2P`, `InPi2P`, `InE`, `InDelta2E` (`E^{NP}`), `InSigma2E`,
   `InPi2E`, `InDelta3E` (`E^{Σ_2^P}`), `InS2E`, `InMAE`, and their `EXP`-scale counterparts
   (`InEXP`, `InDelta2EXP`, `InSigma2EXP`, `InPi2EXP`, `InDelta3EXP`, `InS2EXP`), with
   unconditional structural inclusions.
-/

set_option autoImplicit false

namespace PNP.MVW99

/-! ## Section 1: Asymptotic Growth Classes and Elementary Exponential Bounds -/

/-- A function `f : ℕ → ℕ` is super-polynomial if it eventually dominates every monomial `n ^ c`. -/
def IsSuperPoly (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, n ^ c < f n

/-- A function `f : ℕ → ℕ` is super-quasipolynomial if it eventually dominates
`2 ^ ((Nat.log2 n) ^ c)` for every constant `c`. -/
def IsSuperQuasiPoly (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, 2 ^ ((Nat.log2 n) ^ c) < f n

/-- A function `f : ℕ → ℕ` is strictly sub-exponential if `f n < 2 ^ (n / k)` eventually for
every positive divisor `k ≥ 1`. -/
def IsSubExp (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N, f n < 2 ^ (n / k)

/-- A function `f : ℕ → ℕ` is half-exponential in the sense of Miltersen–Vinodchandran–Watanabe
(1999): weakly monotone, inflationary (`n + 1 ≤ f n`), super-polynomial, and satisfying
`2 ^ (n / a) ≤ f (f n) ≤ 2 ^ (a * n + b)` for all sufficiently large `n`. -/
structure IsHalfExponential (f : ℕ → ℕ) : Prop where
  -- Weak monotonicity of `f`.
  mono : Monotone f
  -- Strict inflation: `n + 1 ≤ f n` for every `n`.
  infl : ∀ n : ℕ, n + 1 ≤ f n
  -- Super-polynomial growth: `∀ c, n ^ c < f n` eventually.
  superPoly : IsSuperPoly f
  -- Exponential upper bound on self-composition: `f (f n) ≤ 2 ^ (a * n + b)` eventually.
  compUpper : ∃ a b N : ℕ, 1 ≤ a ∧ ∀ n ≥ N, f (f n) ≤ 2 ^ (a * n + b)
  -- Exponential lower bound on self-composition: `2 ^ (n / a) ≤ f (f n)` eventually.
  compLower : ∃ a N : ℕ, 1 ≤ a ∧ ∀ n ≥ N, 2 ^ (n / a) ≤ f (f n)

/-- `E`-scale MVW99 trade-off feasibility for a fixed polynomial blowup degree `d`:
`f (c * (g n + 1) ^ d) ≤ 2 ^ (a * n + b)` eventually. -/
def TradeoffFeasibleDeg (d : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∃ a b N : ℕ, ∀ n ≥ N, f (c * (g n + 1) ^ d) ≤ 2 ^ (a * n + b)

/-- `E`-scale linear-composition trade-off predicate: `f (c * g n + b) ≤ 2 ^ (a * n + b')`. -/
def LinearTradeoffFeasible (f g : ℕ → ℕ) : Prop :=
  ∀ c b : ℕ, ∃ a b' N : ℕ, ∀ n ≥ N, f (c * g n + b) ≤ 2 ^ (a * n + b')

/-- `EXP`-scale full polynomial-composition trade-off predicate:
`f (c * (g n + 1) ^ d) ≤ 2 ^ (n ^ a + b)` eventually for every `(c, d)`. -/
def ExpTradeoffFeasible (f g : ℕ → ℕ) : Prop :=
  ∀ c d : ℕ, ∃ a b N : ℕ, ∀ n ≥ N, f (c * (g n + 1) ^ d) ≤ 2 ^ (n ^ a + b)

/-- For all `r ≥ 1`, `2 ^ Nat.log2 r ≤ r`. -/
theorem two_pow_log2_le {r : ℕ} (hr : 1 ≤ r) : 2 ^ Nat.log2 r ≤ r :=
  (Nat.le_log2 (by omega)).mp (le_refl _)

/-- For all `r ≥ 1`, `r < 2 ^ (Nat.log2 r + 1)`. -/
theorem lt_two_pow_log2_succ {r : ℕ} (hr : 1 ≤ r) : r < 2 ^ (Nat.log2 r + 1) := by
  have hnot : ¬ (Nat.log2 r + 1 ≤ Nat.log2 r) := by omega
  exact Nat.lt_of_not_ge fun hle => hnot ((Nat.le_log2 (by omega)).mpr hle)

/-- Monotonicity of `Nat.log2`. -/
theorem log2_mono {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · exact (Nat.le_log2 (by omega)).mpr (le_trans (two_pow_log2_le (by omega)) hab)

/-- Exact identity `Nat.log2 (2 ^ a) = a`. -/
theorem log2_two_pow (a : ℕ) : Nat.log2 (2 ^ a) = a := by
  have hpos : 0 < 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have hge : a ≤ Nat.log2 (2 ^ a) := (Nat.le_log2 (by omega)).mpr (le_refl _)
  have hlt : Nat.log2 (2 ^ a) < a + 1 := by
    by_contra h
    have hle : a + 1 ≤ Nat.log2 (2 ^ a) := by omega
    have hpow := (Nat.le_log2 (by omega)).mp hle
    have hgt : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self a)
    omega
  omega

/-- Exact identity: if `2 ^ e ≤ n < 2 ^ (e + 1)`, then `Nat.log2 n = e`. -/
theorem log2_eq_of_bounds {n e : ℕ} (hlo : 2 ^ e ≤ n) (hhi : n < 2 ^ (e + 1)) :
    Nat.log2 n = e := by
  have hpos : 0 < n := lt_of_lt_of_le (Nat.one_le_pow e 2 (by decide)) hlo
  have hge : e ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr hlo
  have hlt : Nat.log2 n < e + 1 := by
    by_contra h
    have hle : e + 1 ≤ Nat.log2 n := by omega
    have hpow := (Nat.le_log2 (by omega)).mp hle
    omega
  omega

/-- Every super-quasipolynomial function is super-polynomial. -/
theorem IsSuperQuasiPoly.isSuperPoly {f : ℕ → ℕ} (hf : IsSuperQuasiPoly f) : IsSuperPoly f := by
  intro c
  obtain ⟨N, hN⟩ := hf 2
  refine ⟨max N (max 16 (2 ^ (c + 2))), fun n hn => ?_⟩
  have h1 : N ≤ n := le_trans (le_max_left _ _) hn
  have h2 : 16 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have h3 : 2 ^ (c + 2) ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hlog_ge : c + 2 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr h3
  have hlt_pow : n < 2 ^ (Nat.log2 n + 1) := lt_two_pow_log2_succ (by omega)
  have hnc_le : n ^ c ≤ (2 ^ (Nat.log2 n + 1)) ^ c := Nat.pow_le_pow_left (Nat.le_of_lt hlt_pow) c
  have hmul_le : (Nat.log2 n + 1) * c ≤ (Nat.log2 n) ^ 2 := by
    set L := Nat.log2 n
    have hL : c + 2 ≤ L := hlog_ge
    calc (L + 1) * c = L * c + c := by ring
      _ ≤ L * c + L := by omega
      _ = L * (c + 1) := by ring
      _ ≤ L * L := Nat.mul_le_mul_left L (by omega)
      _ = L ^ 2 := by ring
  have hpow_le : n ^ c ≤ 2 ^ ((Nat.log2 n) ^ 2) := by
    calc n ^ c ≤ (2 ^ (Nat.log2 n + 1)) ^ c := hnc_le
      _ = 2 ^ ((Nat.log2 n + 1) * c) := by rw [← Nat.pow_mul]
      _ ≤ 2 ^ ((Nat.log2 n) ^ 2) := Nat.pow_le_pow_right (by decide) hmul_le
  exact lt_of_le_of_lt hpow_le (hN n h1)

/-- Elementary bound: for all `t ≥ 4`, `t ^ 2 ≤ 2 ^ t`. -/
theorem sq_le_two_pow {t : ℕ} (ht : 4 ≤ t) : t ^ 2 ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ k ih =>
      by_cases hk : 4 ≤ k
      · have hih := ih hk
        have hlin : 2 * k + 1 ≤ k ^ 2 := by
          have hk4 : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk
          have hsq : k ^ 2 = k * k := by ring
          omega
        have hsucc_sq : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        rw [hsucc_sq, hpow2]
        omega
      · have hk3 : k = 3 := by omega
        subst hk3
        decide

/-- Elementary doubling bound: for `m ≥ 2 * r` (`r ≥ 1`), `(m + 1) ^ r ≤ 2 * m ^ r`. -/
theorem succ_pow_le_two_mul_pow {r m : ℕ} (hr : 1 ≤ r) (hm : 2 * r ≤ m) :
    (m + 1) ^ r ≤ 2 * m ^ r := by
  have hinv : ∀ j : ℕ, j ≤ r → (m + 1) ^ j * (2 * r - j) ≤ 2 * r * m ^ j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ihj =>
        have hprev := ihj (by omega)
        set d := 2 * r - (j + 1)
        have hd_succ : 2 * r - j = d + 1 := by omega
        have hd_le_m : d ≤ m := by omega
        have hcmp : (m + 1) * d ≤ m * (d + 1) := by
          have h1 : (m + 1) * d = m * d + d := by ring
          have h2 : m * (d + 1) = m * d + m := by ring
          omega
        calc (m + 1) ^ (j + 1) * d
            = (m + 1) ^ j * ((m + 1) * d) := by ring
          _ ≤ (m + 1) ^ j * (m * (d + 1)) := Nat.mul_le_mul_left _ hcmp
          _ = ((m + 1) ^ j * (2 * r - j)) * m := by rw [hd_succ]; ring
          _ ≤ (2 * r * m ^ j) * m := Nat.mul_le_mul_right m hprev
          _ = 2 * r * m ^ (j + 1) := by ring
  have hfin := hinv r (le_refl _)
  have hsub : 2 * r - r = r := by omega
  rw [hsub] at hfin
  have hmul : (m + 1) ^ r * r ≤ (2 * m ^ r) * r := by
    calc (m + 1) ^ r * r ≤ 2 * r * m ^ r := hfin
      _ = (2 * m ^ r) * r := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- For every exponent `d`, `t ^ d < 2 ^ t` for all sufficiently large `t`. -/
theorem poly_lt_two_pow (d : ℕ) : ∃ T : ℕ, ∀ t ≥ T, t ^ d < 2 ^ t := by
  cases d with
  | zero =>
      refine ⟨1, fun t ht => ?_⟩
      simp only [Nat.pow_zero]
      have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
      omega
  | succ k =>
      let b := 2 * (k + 1) + 4
      have hb4 : 4 ≤ b := by omega
      have hsq : b ^ 2 ≤ 2 ^ b := sq_le_two_pow hb4
      have hbk : b * (k + 1) < 2 ^ b := by
        have hlt : b * (k + 1) < b * b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have hsq_eq : b ^ 2 = b * b := by ring
        omega
      let m₀ := 2 ^ b
      have hm₀_ge : 2 * (k + 1) ≤ m₀ := by
        have hb_le : b ≤ b * b := Nat.le_mul_self b
        have hsq_eq : b ^ 2 = b * b := by ring
        dsimp only [m₀]; omega
      have hbase : m₀ ^ (k + 1) < 2 ^ m₀ := by
        calc m₀ ^ (k + 1) = (2 ^ b) ^ (k + 1) := rfl
          _ = 2 ^ (b * (k + 1)) := by rw [← Nat.pow_mul]
          _ < 2 ^ (2 ^ b) := Nat.pow_lt_pow_right (by decide) hbk
          _ = 2 ^ m₀ := rfl
      refine ⟨m₀, fun m hm => ?_⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction r with
      | zero => simpa using hbase
      | succ r ihr =>
          have hcur := ihr (by omega)
          have hst := succ_pow_le_two_mul_pow (r := k + 1) (m := m₀ + r) (by omega) (by omega)
          have hpow : 2 ^ ((m₀ + r) + 1) = 2 * 2 ^ (m₀ + r) := by rw [Nat.pow_succ]; ring
          rw [show m₀ + (r + 1) = (m₀ + r) + 1 by omega, hpow]
          omega

/-- For every polynomial `c * (t + 1) ^ d`, `c * (t + 1) ^ d < 2 ^ t` eventually. -/
theorem scaled_poly_lt_two_pow (c d : ℕ) : ∃ T : ℕ, ∀ t ≥ T, c * (t + 1) ^ d < 2 ^ t := by
  obtain ⟨T, hT⟩ := poly_lt_two_pow (d + 1)
  refine ⟨max T (2 * c + 2), fun t ht => ?_⟩
  have h1 : T ≤ t + 1 := by
    have : T ≤ t := le_trans (le_max_left _ _) ht
    omega
  have h2 : 2 * c + 2 ≤ t := le_trans (le_max_right _ _) ht
  have h3 : (t + 1) ^ (d + 1) < 2 ^ (t + 1) := hT (t + 1) h1
  have h4 : 2 * (c * (t + 1) ^ d) ≤ (t + 1) ^ (d + 1) := by
    rw [Nat.pow_succ]
    have h2c : 2 * c ≤ t + 1 := by omega
    calc 2 * (c * (t + 1) ^ d) = (2 * c) * (t + 1) ^ d := by ring
      _ ≤ (t + 1) * (t + 1) ^ d := Nat.mul_le_mul_right _ h2c
      _ = (t + 1) ^ d * (t + 1) := Nat.mul_comm _ _
  have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
  omega

/-! ## Section 2: Explicit Computable Exact Half-Exponential Witness `halfExp` -/

/-- Auxiliary strong-recursion step lemma: for `n ≥ 4`, `Nat.log2 n < n`. -/
theorem log2_lt_self_of_ge_four {n : ℕ} (hn : 4 ≤ n) : Nat.log2 n < n := by
  have hle : 2 ^ Nat.log2 n ≤ n := two_pow_log2_le (by omega)
  have hlt : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
  omega

/-- Auxiliary lower bound: for `n ≥ 4`, `2 ≤ Nat.log2 n`. -/
theorem two_le_log2_of_ge_four {n : ℕ} (hn : 4 ≤ n) : 2 ≤ Nat.log2 n :=
  (Nat.le_log2 (by omega)).mpr hn

/-- Structural-fuel kernel for the dyadic half-exponential pair `(halfExp n, halfSlopeExp n)`.
Using explicit structural fuel makes `halfExp` directly kernel-reducible under `decide` and `rfl`. -/
def halfExpPairAux : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | fuel + 1, n =>
      if n = 0 then (1, 0)
      else if n = 1 then (2, 0)
      else if n = 2 then (3, 0)
      else if n = 3 then (4, 2)
      else
        let m := Nat.log2 n
        let r := n - 2 ^ m
        let p := halfExpPairAux fuel m
        let a := p.1
        let s := p.2
        let d := m - s
        let q := r / 2 ^ d
        let rem := r % 2 ^ d
        let e := a + q
        let s' := e - d
        (2 ^ e + rem * 2 ^ s', s')

/-- Fuel invariance: once `n < fuel`, `halfExpPairAux fuel n` is independent of `fuel`. -/
theorem halfExpPairAux_eq_of_lt : ∀ (n f₁ f₂ : ℕ), n < f₁ → n < f₂ →
    halfExpPairAux f₁ n = halfExpPairAux f₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro f₁ f₂ hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ k₁ =>
          cases f₂ with
          | zero => omega
          | succ k₂ =>
              simp only [halfExpPairAux]
              split_ifs with h0 h1 h2 h3
              · rfl
              · rfl
              · rfl
              · rfl
              · have hlt : Nat.log2 n < n := log2_lt_self_of_ge_four (by omega)
                have hrec := ih (Nat.log2 n) hlt k₁ k₂ (by omega) (by omega)
                rw [hrec]

/-- Exact computable dyadic half-exponential pair `(halfExp n, halfSlopeExp n)` on `ℕ`.
For `n ≥ 2`, `halfExp n` is the exact discrete functional square root of `n ↦ 2 ^ n`
(`halfExp (halfExp n) = 2 ^ n`), and on each unit step `[n, n + 1]` its increment is the exact
power of two `2 ^ (halfSlopeExp n)`. -/
def halfExpPair (n : ℕ) : ℕ × ℕ :=
  halfExpPairAux (n + 1) n

/-- The explicit computable exact half-exponential function `halfExp : ℕ → ℕ`. -/
def halfExp (n : ℕ) : ℕ :=
  (halfExpPair n).1

/-- The exact dyadic slope exponent `halfSlopeExp n`
(`halfExp (n + 1) = halfExp n + 2 ^ halfSlopeExp n` for all `n ≥ 2`). -/
def halfSlopeExp (n : ℕ) : ℕ :=
  (halfExpPair n).2

/-- Unfolding equation for `halfExpPair n` when `4 ≤ n`. -/
theorem halfExpPair_of_ge_four {n : ℕ} (hn : 4 ≤ n) :
    halfExpPair n =
      (2 ^ ((halfExpPair (Nat.log2 n)).1 +
          (n - 2 ^ Nat.log2 n) / 2 ^ (Nat.log2 n - (halfExpPair (Nat.log2 n)).2)) +
        ((n - 2 ^ Nat.log2 n) % 2 ^ (Nat.log2 n - (halfExpPair (Nat.log2 n)).2)) *
          2 ^ ((halfExpPair (Nat.log2 n)).1 +
            (n - 2 ^ Nat.log2 n) / 2 ^ (Nat.log2 n - (halfExpPair (Nat.log2 n)).2) -
            (Nat.log2 n - (halfExpPair (Nat.log2 n)).2)),
        (halfExpPair (Nat.log2 n)).1 +
          (n - 2 ^ Nat.log2 n) / 2 ^ (Nat.log2 n - (halfExpPair (Nat.log2 n)).2) -
          (Nat.log2 n - (halfExpPair (Nat.log2 n)).2)) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have hlt : Nat.log2 n < n := log2_lt_self_of_ge_four hn
  have hfuel : halfExpPairAux n (Nat.log2 n) = halfExpPairAux (Nat.log2 n + 1) (Nat.log2 n) :=
    halfExpPairAux_eq_of_lt (Nat.log2 n) n (Nat.log2 n + 1) hlt (Nat.lt_succ_self _)
  unfold halfExpPair
  rw [halfExpPairAux]
  simp only [h0, h1, h2, h3, ↓reduceIte, hfuel]

/-- Exact values of `halfExpPair` on `0..7` (verified directly by kernel reduction). -/
theorem halfExpPair_small_values :
    halfExpPair 0 = (1, 0) ∧ halfExpPair 1 = (2, 0) ∧
    halfExpPair 2 = (3, 0) ∧ halfExpPair 3 = (4, 2) ∧
    halfExpPair 4 = (8, 1) ∧ halfExpPair 5 = (10, 1) ∧
    halfExpPair 6 = (12, 1) ∧ halfExpPair 7 = (14, 1) := by
  decide

/-- Core four-part structural invariant of `halfExpPair n` for all `n ≥ 2`:
1. `n + 1 ≤ halfExp n`,
2. `halfExp n + 2 ^ halfSlopeExp n ≤ 2 ^ n`,
3. `halfSlopeExp n ≤ n`, and
4. For every `j < 2 ^ halfSlopeExp n`,
   `halfExpPair (halfExp n + j) = (2 ^ n + j * 2 ^ (n - halfSlopeExp n), n - halfSlopeExp n)`. -/
theorem halfExpPair_spec : ∀ n : ℕ, 2 ≤ n →
    let a := (halfExpPair n).1
    let s := (halfExpPair n).2
    n + 1 ≤ a ∧
    a + 2 ^ s ≤ 2 ^ n ∧
    s ≤ n ∧
    (∀ j : ℕ, j < 2 ^ s →
      halfExpPair (a + j) = (2 ^ n + j * 2 ^ (n - s), n - s)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hn2
      by_cases hn4 : n < 4
      · have hcases : n = 2 ∨ n = 3 := by omega
        rcases hcases with rfl | rfl
        · refine ⟨by decide, by decide, by decide, fun j hj => ?_⟩
          have hj0 : j = 0 := by
            have : (halfExpPair 2).2 = 0 := by decide
            rw [this] at hj; omega
          subst hj0; decide
        · refine ⟨by decide, by decide, by decide, fun j hj => ?_⟩
          have hs : (halfExpPair 3).2 = 2 := by decide
          rw [hs] at hj
          have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hj4 with rfl | rfl | rfl | rfl <;> decide
      · have hn_ge4 : 4 ≤ n := by omega
        set m := Nat.log2 n
        have hm2 : 2 ≤ m := two_le_log2_of_ge_four hn_ge4
        have hm_lt : m < n := log2_lt_self_of_ge_four hn_ge4
        have hpow_le : 2 ^ m ≤ n := two_pow_log2_le (by omega)
        have hlt_pow : n < 2 ^ (m + 1) := lt_two_pow_log2_succ (by omega)
        set r := n - 2 ^ m
        have hr_lt : r < 2 ^ m := by
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
          omega
        have hn_eq : 2 ^ m + r = n := by omega
        obtain ⟨ha_ge, ha_up, hs_le, hcomp_m⟩ := ih m hm_lt hm2
        set a := (halfExpPair m).1
        set s := (halfExpPair m).2
        change m + 1 ≤ a at ha_ge
        change a + 2 ^ s ≤ 2 ^ m at ha_up
        change s ≤ m at hs_le
        set d := m - s
        have hsd : s + d = m := by omega
        have hpow_sd : 2 ^ s * 2 ^ d = 2 ^ m := by rw [← Nat.pow_add, hsd]
        set q := r / 2 ^ d
        set rem := r % 2 ^ d
        have h2d_pos : 0 < 2 ^ d := Nat.one_le_pow d 2 (by decide)
        have hrem_lt : rem < 2 ^ d := Nat.mod_lt r h2d_pos
        have hr_decomp : q * 2 ^ d + rem = r := by
          have hdm := Nat.div_add_mod r (2 ^ d)
          rw [Nat.mul_comm] at hdm
          exact hdm
        have hq_lt : q < 2 ^ s := by
          have : r < 2 ^ s * 2 ^ d := by rw [hpow_sd]; exact hr_lt
          exact (Nat.div_lt_iff_lt_mul h2d_pos).mpr this
        set e := a + q
        have hm1_le_e : m + 1 ≤ e := le_trans ha_ge (Nat.le_add_right a q)
        have hd_le_m : d ≤ m := Nat.sub_le m s
        have hd_lt_e : d + 1 ≤ e := le_trans (Nat.succ_le_succ hd_le_m) hm1_le_e
        set s' := e - d
        have hs'_pos : 1 ≤ s' := by omega
        have hds' : d + s' = e := by omega
        have hpow_ds' : 2 ^ d * 2 ^ s' = 2 ^ e := by rw [← Nat.pow_add, hds']
        set a' := 2 ^ e + rem * 2 ^ s'
        have hpair : halfExpPair n = (a', s') := halfExpPair_of_ge_four hn_ge4
        rw [hpair]
        dsimp only
        have he1_le_2m : e + 1 ≤ 2 ^ m := by
          have : q + 1 ≤ 2 ^ s := hq_lt
          omega
        have he1_le_n : e + 1 ≤ n := le_trans he1_le_2m hpow_le
        have h1 : n + 1 ≤ a' := by
          have h2m1_le_2e : 2 ^ (m + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hm1_le_e
          omega
        have h2 : a' + 2 ^ s' ≤ 2 ^ n := by
          have hrem1 : rem + 1 ≤ 2 ^ d := hrem_lt
          have ha'_le : a' + 2 ^ s' ≤ 2 ^ (e + 1) := by
            calc a' + 2 ^ s'
                = 2 ^ e + (rem + 1) * 2 ^ s' := by dsimp only [a']; ring
              _ ≤ 2 ^ e + 2 ^ d * 2 ^ s' := Nat.add_le_add_left (Nat.mul_le_mul_right _ hrem1) _
              _ = 2 ^ e + 2 ^ e := by rw [hpow_ds']
              _ = 2 ^ (e + 1) := by rw [Nat.pow_succ]; ring
          exact le_trans ha'_le (Nat.pow_le_pow_right (by decide) he1_le_n)
        have h3 : s' ≤ n := by omega
        refine ⟨h1, h2, h3, fun j hj => ?_⟩
        set N := a' + j
        have hremj_lt : rem * 2 ^ s' + j < 2 ^ e := by
          have hrem1 : rem + 1 ≤ 2 ^ d := hrem_lt
          have hstep : rem * 2 ^ s' + 2 ^ s' = (rem + 1) * 2 ^ s' := by ring
          have hmul : (rem + 1) * 2 ^ s' ≤ 2 ^ d * 2 ^ s' := Nat.mul_le_mul_right _ hrem1
          rw [hpow_ds'] at hmul
          omega
        have hN_lo : 2 ^ e ≤ N := by dsimp only [N, a']; omega
        have hN_hi : N < 2 ^ (e + 1) := by
          have : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [Nat.pow_succ]; ring
          dsimp only [N, a']; omega
        have hN_ge4 : 4 ≤ N := by
          have he3 : 3 ≤ e := le_trans (Nat.succ_le_succ hm2) hm1_le_e
          have : 8 ≤ 2 ^ e := by
            calc 8 = 2 ^ 3 := by decide
              _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he3
          omega
        have hlogN : Nat.log2 N = e := log2_eq_of_bounds hN_lo hN_hi
        have hN_sub : N - 2 ^ e = rem * 2 ^ s' + j := by dsimp only [N, a']; omega
        have hpe := hcomp_m q hq_lt
        have hpairN := halfExpPair_of_ge_four hN_ge4
        rw [hlogN, hN_sub, hpe] at hpairN
        dsimp only at hpairN
        have h2s'_pos : 0 < 2 ^ s' := Nat.one_le_pow s' 2 (by decide)
        have hd2 : e - d = s' := rfl
        have hdiv : (rem * 2 ^ s' + j) / 2 ^ s' = rem := by
          rw [Nat.mul_comm, Nat.mul_add_div h2s'_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
        have hmod : (rem * 2 ^ s' + j) % 2 ^ s' = j := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have he2 : 2 ^ m + q * 2 ^ d + rem = n := by omega
        simpa only [hd2, hdiv, hmod, he2] using hpairN

/-- **Exact functional square root of `2 ^ n`:** for every `n ≥ 2`,
`halfExp (halfExp n) = 2 ^ n`. -/
theorem halfExp_comp_eq {n : ℕ} (hn : 2 ≤ n) : halfExp (halfExp n) = 2 ^ n := by
  have hspec := (halfExpPair_spec n hn).2.2.2 0 (Nat.one_le_pow _ 2 (by decide))
  simp only [Nat.add_zero, Nat.zero_mul] at hspec
  exact congrArg Prod.fst hspec

/-- **Exact exponential equivariance:** for every `n ≥ 2`,
`halfExp (2 ^ n) = 2 ^ (halfExp n)`. -/
theorem halfExp_two_pow {n : ℕ} (hn : 2 ≤ n) : halfExp (2 ^ n) = 2 ^ (halfExp n) := by
  have hge4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hpair := halfExpPair_of_ge_four hge4
  rw [log2_two_pow n, Nat.sub_self, Nat.zero_div, Nat.zero_mod, Nat.add_zero,
    Nat.zero_mul, Nat.add_zero] at hpair
  exact congrArg Prod.fst hpair

/-- Exact successor increment: for every `n ≥ 2`,
`halfExp (n + 1) = halfExp n + 2 ^ halfSlopeExp n`. -/
theorem halfExp_succ_eq : ∀ n : ℕ, 2 ≤ n →
    halfExp (n + 1) = halfExp n + 2 ^ halfSlopeExp n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hn2
      by_cases hn4 : n < 4
      · have hcases : n = 2 ∨ n = 3 := by omega
        rcases hcases with rfl | rfl <;> decide
      · have hn_ge4 : 4 ≤ n := by omega
        set m := Nat.log2 n
        have hm2 : 2 ≤ m := two_le_log2_of_ge_four hn_ge4
        have hm_lt : m < n := log2_lt_self_of_ge_four hn_ge4
        have hpow_le : 2 ^ m ≤ n := two_pow_log2_le (by omega)
        have hlt_pow : n < 2 ^ (m + 1) := lt_two_pow_log2_succ (by omega)
        set r := n - 2 ^ m
        have hr_lt : r < 2 ^ m := by
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
          omega
        obtain ⟨ha_ge, _, hs_le, _⟩ := halfExpPair_spec m hm2
        set a := (halfExpPair m).1
        set s := (halfExpPair m).2
        change m + 1 ≤ a at ha_ge
        change s ≤ m at hs_le
        set d := m - s
        have hsd : s + d = m := by omega
        have hpow_sd : 2 ^ s * 2 ^ d = 2 ^ m := by rw [← Nat.pow_add, hsd]
        have h2d_pos : 0 < 2 ^ d := Nat.one_le_pow d 2 (by decide)
        set q := r / 2 ^ d
        set rem := r % 2 ^ d
        have hrem_lt : rem < 2 ^ d := Nat.mod_lt r h2d_pos
        have hr_decomp : q * 2 ^ d + rem = r := by
          have hdm := Nat.div_add_mod r (2 ^ d)
          rw [Nat.mul_comm] at hdm; exact hdm
        set e := a + q
        set s' := e - d
        have hd_le_e : d ≤ e :=
          le_trans (Nat.sub_le m s) (le_trans (Nat.le_of_succ_le ha_ge) (Nat.le_add_right a q))
        have hds' : d + s' = e := Nat.add_sub_of_le hd_le_e
        have hpow_ds' : 2 ^ d * 2 ^ s' = 2 ^ e := by rw [← Nat.pow_add, hds']
        have hpair_n : halfExpPair n = (2 ^ e + rem * 2 ^ s', s') :=
          halfExpPair_of_ge_four hn_ge4
        have hfn : halfExp n = 2 ^ e + rem * 2 ^ s' := congrArg Prod.fst hpair_n
        have hsn : halfSlopeExp n = s' := congrArg Prod.snd hpair_n
        rw [hfn, hsn]
        by_cases hwrap : r + 1 < 2 ^ m
        · have hn1_lo : 2 ^ m ≤ n + 1 := by omega
          have hn1_hi : n + 1 < 2 ^ (m + 1) := by
            have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; ring
            omega
          have hlog1 : Nat.log2 (n + 1) = m := log2_eq_of_bounds hn1_lo hn1_hi
          have hsub1 : n + 1 - 2 ^ m = r + 1 := by omega
          have hpair1 := halfExpPair_of_ge_four (n := n + 1) (by omega)
          rw [hlog1, hsub1] at hpair1
          have hfn1 : halfExp (n + 1) =
              2 ^ (a + (r + 1) / 2 ^ d) + ((r + 1) % 2 ^ d) * 2 ^ (a + (r + 1) / 2 ^ d - d) :=
            congrArg Prod.fst hpair1
          rw [hfn1]
          by_cases hrem_wrap : rem + 1 < 2 ^ d
          · have hdiv1 : (r + 1) / 2 ^ d = q := by
              rw [show r + 1 = q * 2 ^ d + (rem + 1) by omega, Nat.mul_comm,
                Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt hrem_wrap, Nat.add_zero]
            have hmod1 : (r + 1) % 2 ^ d = rem + 1 := by
              rw [show r + 1 = q * 2 ^ d + (rem + 1) by omega, Nat.mul_comm,
                Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_wrap]
            rw [hdiv1, hmod1]
            dsimp only [e, s']; ring
          · have hrem_eq : rem + 1 = 2 ^ d := by omega
            have hr1_eq : r + 1 = (q + 1) * 2 ^ d := by
              calc r + 1 = q * 2 ^ d + (rem + 1) := by omega
                _ = q * 2 ^ d + 2 ^ d := by rw [hrem_eq]
                _ = (q + 1) * 2 ^ d := by ring
            have hdiv1 : (r + 1) / 2 ^ d = q + 1 := by
              rw [hr1_eq, Nat.mul_div_cancel _ h2d_pos]
            have hmod1 : (r + 1) % 2 ^ d = 0 := by
              rw [hr1_eq, Nat.mul_mod_left]
            rw [hdiv1, hmod1, Nat.zero_mul, Nat.add_zero]
            have he1 : a + (q + 1) = e + 1 := by dsimp only [e]; omega
            rw [he1, Nat.pow_succ]
            calc 2 ^ e * 2 = 2 ^ e + 2 ^ d * 2 ^ s' := by rw [hpow_ds']; omega
              _ = 2 ^ e + (rem + 1) * 2 ^ s' := by rw [hrem_eq]
              _ = 2 ^ e + rem * 2 ^ s' + 2 ^ s' := by ring
        · have hr_max : r + 1 = 2 ^ m := by omega
          have hn1_eq : n + 1 = 2 ^ (m + 1) := by
            have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; ring
            omega
          rw [hn1_eq, halfExp_two_pow (by omega), ih m hm_lt hm2]
          have hq_max : q + 1 = 2 ^ s ∧ rem + 1 = 2 ^ d := by
            have h2s_pos : 0 < 2 ^ s := Nat.one_le_pow s 2 (by decide)
            have hr_eq : r = (2 ^ s - 1) * 2 ^ d + (2 ^ d - 1) := by
              have h1 : (2 ^ s - 1) * 2 ^ d + 2 ^ d = 2 ^ s * 2 ^ d := by
                have : 2 ^ s = (2 ^ s - 1) + 1 := by omega
                conv_rhs => rw [this]
                ring
              omega
            have hq_val : q = 2 ^ s - 1 := by
              dsimp only [q]
              rw [hr_eq, Nat.mul_comm (2 ^ s - 1), Nat.mul_add_div h2d_pos,
                Nat.div_eq_of_lt (by omega : 2 ^ d - 1 < 2 ^ d), Nat.add_zero]
            have hrem_val : rem = 2 ^ d - 1 := by
              dsimp only [rem]
              rw [hr_eq, Nat.mul_comm (2 ^ s - 1), Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega : 2 ^ d - 1 < 2 ^ d)]
            omega
          have he_eq : halfExp m + 2 ^ halfSlopeExp m = e + 1 := by
            change a + 2 ^ s = a + q + 1
            omega
          rw [he_eq, Nat.pow_succ]
          calc 2 ^ e * 2 = 2 ^ e + 2 ^ d * 2 ^ s' := by rw [hpow_ds']; omega
            _ = 2 ^ e + (rem + 1) * 2 ^ s' := by rw [hq_max.2]
            _ = 2 ^ e + rem * 2 ^ s' + 2 ^ s' := by ring

/-- `halfExp` is strictly increasing on all of `ℕ`. -/
theorem halfExp_strictMono : StrictMono halfExp := by
  have hstep : ∀ n : ℕ, halfExp n < halfExp (n + 1) := by
    intro n
    by_cases hn2 : n < 2
    · have hc : n = 0 ∨ n = 1 := by omega
      rcases hc with rfl | rfl <;> decide
    · rw [halfExp_succ_eq n (by omega)]
      have hpos : 0 < 2 ^ halfSlopeExp n := Nat.one_le_pow _ 2 (by decide)
      omega
  intro a b hab
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction r with
  | zero => exact hstep a
  | succ r ih => exact lt_trans (ih (by omega)) (hstep (a + 1 + r))

/-- Weak monotonicity of `halfExp`. -/
theorem halfExp_mono : Monotone halfExp := halfExp_strictMono.monotone

/-- Strict inflation: `n + 1 ≤ halfExp n` for every `n`. -/
theorem le_halfExp_succ (n : ℕ) : n + 1 ≤ halfExp n := by
  induction n with
  | zero => decide
  | succ k ih =>
      have hlt : halfExp k < halfExp (k + 1) := halfExp_strictMono (Nat.lt_succ_self k)
      omega

/-- Exact upper bound on the unit step: `2 ^ halfSlopeExp n ≤ halfExp n` for all `n ≥ 2`. -/
theorem two_pow_halfSlopeExp_le {n : ℕ} (hn : 2 ≤ n) : 2 ^ halfSlopeExp n ≤ halfExp n := by
  by_cases hn4 : n < 4
  · have hc : n = 2 ∨ n = 3 := by omega
    rcases hc with rfl | rfl <;> decide
  · have hpair := halfExpPair_of_ge_four (n := n) (by omega)
    have hf : halfExp n = _ := congrArg Prod.fst hpair
    have hs : halfSlopeExp n = _ := congrArg Prod.snd hpair
    dsimp only at hf hs
    rw [hf, hs]
    set e := (halfExpPair (Nat.log2 n)).1 +
      (n - 2 ^ Nat.log2 n) / 2 ^ (Nat.log2 n - (halfExpPair (Nat.log2 n)).2)
    set d := Nat.log2 n - (halfExpPair (Nat.log2 n)).2
    have hpow : 2 ^ (e - d) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (Nat.sub_le e d)
    exact le_trans hpow (Nat.le_add_right _ _)

/-- Doubling bound on unit steps: `halfExp (n + 1) ≤ 2 * halfExp n` for all `n ≥ 2`. -/
theorem halfExp_succ_le_two_mul {n : ℕ} (hn : 2 ≤ n) : halfExp (n + 1) ≤ 2 * halfExp n := by
  rw [halfExp_succ_eq n hn]
  have hle := two_pow_halfSlopeExp_le hn
  omega

/-- Additive shift bound: `halfExp (n + k) ≤ 2 ^ k * halfExp n` for all `n ≥ 2`. -/
theorem halfExp_add_le_pow_mul {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    halfExp (n + k) ≤ 2 ^ k * halfExp n := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc halfExp (n + (k + 1)) = halfExp ((n + k) + 1) := by rw [Nat.add_assoc]
        _ ≤ 2 * halfExp (n + k) := halfExp_succ_le_two_mul (by omega)
        _ ≤ 2 * (2 ^ k * halfExp n) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) * halfExp n := by rw [Nat.pow_succ]; ring

/-- Exact slope positivity for `n ≥ 4`: `1 ≤ halfSlopeExp n`. -/
theorem one_le_halfSlopeExp_of_ge_four {n : ℕ} (hn : 4 ≤ n) : 1 ≤ halfSlopeExp n := by
  have hm2 : 2 ≤ Nat.log2 n := two_le_log2_of_ge_four hn
  have ha_ge : Nat.log2 n + 1 ≤ (halfExpPair (Nat.log2 n)).1 :=
    (halfExpPair_spec (Nat.log2 n) hm2).1
  have hpair := halfExpPair_of_ge_four hn
  have hs : halfSlopeExp n = _ := congrArg Prod.snd hpair
  dsimp only at hs
  rw [hs]
  have hd_le : Nat.log2 n - (halfExpPair (Nat.log2 n)).2 ≤ Nat.log2 n := Nat.sub_le _ _
  have hq0 : 0 ≤ (n - 2 ^ Nat.log2 n) / 2 ^ (Nat.log2 n - (halfExpPair (Nat.log2 n)).2) :=
    Nat.zero_le _
  omega

/-- Linear lower bound: for all `n ≥ 4`, `2 * n ≤ halfExp n`. -/
theorem two_mul_le_halfExp {n : ℕ} (hn : 4 ≤ n) : 2 * n ≤ halfExp n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction r with
  | zero => decide
  | succ r ih =>
      have hcur := ih (by omega)
      rw [show 4 + (r + 1) = (4 + r) + 1 by omega, halfExp_succ_eq (4 + r) (by omega)]
      have hs1 : 1 ≤ halfSlopeExp (4 + r) := one_le_halfSlopeExp_of_ge_four (by omega)
      have h2s : 2 ≤ 2 ^ halfSlopeExp (4 + r) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ halfSlopeExp (4 + r) := Nat.pow_le_pow_right (by decide) hs1
      omega

/-- Quadratic lower bound via one log step: for all `n ≥ 16`, `n * n ≤ 4 * halfExp n`. -/
theorem sq_le_four_mul_halfExp {n : ℕ} (hn : 16 ≤ n) : n * n ≤ 4 * halfExp n := by
  set m := Nat.log2 n
  have hm4 : 4 ≤ m := (Nat.le_log2 (by omega)).mpr hn
  have h2m_le : 2 ^ m ≤ n := two_pow_log2_le (by omega)
  have hn_lt : n < 2 ^ (m + 1) := lt_two_pow_log2_succ (by omega)
  have hhm : 2 * m ≤ halfExp m := two_mul_le_halfExp hm4
  have hhn : 2 ^ (2 * m) ≤ halfExp n := by
    calc 2 ^ (2 * m) ≤ 2 ^ (halfExp m) := Nat.pow_le_pow_right (by decide) hhm
      _ = halfExp (2 ^ m) := (halfExp_two_pow (by omega)).symm
      _ ≤ halfExp n := halfExp_mono h2m_le
  have hsq : n * n ≤ 4 * 2 ^ (2 * m) := by
    have h1 : n ≤ 2 * 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
      omega
    calc n * n ≤ (2 * 2 ^ m) * (2 * 2 ^ m) := Nat.mul_le_mul h1 h1
      _ = 4 * (2 ^ m * 2 ^ m) := by ring
      _ = 4 * 2 ^ (2 * m) := by rw [← Nat.pow_add, show m + m = 2 * m by omega]
  omega

/-- **Unconditional Super-Polynomiality of `halfExp`:**
for every `c : ℕ`, `n ^ c < halfExp n` for all sufficiently large `n`. -/
theorem halfExp_isSuperPoly : IsSuperPoly halfExp := by
  intro c
  let M := max 16 (4 * c + 12)
  refine ⟨2 ^ M, fun n hn => ?_⟩
  have hpos : 1 ≤ n := le_trans (Nat.one_le_pow M 2 (by decide)) hn
  set m := Nat.log2 n
  have hm_ge : M ≤ m := (Nat.le_log2 (by omega)).mpr hn
  have hm16 : 16 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hmc : 4 * c + 12 ≤ m := le_trans (le_max_right _ _) hm_ge
  have h2m_le : 2 ^ m ≤ n := two_pow_log2_le hpos
  have hn_lt : n < 2 ^ (m + 1) := lt_two_pow_log2_succ hpos
  have hsq := sq_le_four_mul_halfExp hm16
  have hexp_lt : c * (m + 1) < halfExp m := by
    have h1 : 4 * (c * (m + 1)) < m * m := by
      have hle : 4 * c + 4 ≤ m - 4 := by omega
      have hprod : (4 * c + 4) * m < m * m := by
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have h4c : 4 * (c * (m + 1)) ≤ (4 * c + 4) * m := by
        have : 4 * (c * (m + 1)) = 4 * c * m + 4 * c := by ring
        have : (4 * c + 4) * m = 4 * c * m + 4 * m := by ring
        omega
      omega
    omega
  calc n ^ c ≤ (2 ^ (m + 1)) ^ c := Nat.pow_le_pow_left (Nat.le_of_lt hn_lt) c
    _ = 2 ^ ((m + 1) * c) := by rw [← Nat.pow_mul]
    _ = 2 ^ (c * (m + 1)) := by rw [Nat.mul_comm]
    _ < 2 ^ (halfExp m) := Nat.pow_lt_pow_right (by decide) hexp_lt
    _ = halfExp (2 ^ m) := (halfExp_two_pow (by omega)).symm
    _ ≤ halfExp n := halfExp_mono h2m_le

/-- **Unconditional Super-Quasipolynomiality of `halfExp`:**
for every `c : ℕ`, `2 ^ ((Nat.log2 n) ^ c) < halfExp n` for all sufficiently large `n`. -/
theorem halfExp_isSuperQuasiPoly : IsSuperQuasiPoly halfExp := by
  intro c
  obtain ⟨M, hM⟩ := halfExp_isSuperPoly c
  refine ⟨2 ^ (max M 2), fun n hn => ?_⟩
  have hpos : 1 ≤ n := le_trans (Nat.one_le_pow _ 2 (by decide)) hn
  set m := Nat.log2 n
  have hm_ge : max M 2 ≤ m := (Nat.le_log2 (by omega)).mpr hn
  have h2m_le : 2 ^ m ≤ n := two_pow_log2_le hpos
  calc 2 ^ (m ^ c) < 2 ^ (halfExp m) :=
        Nat.pow_lt_pow_right (by decide) (hM m (le_trans (le_max_left _ _) hm_ge))
    _ = halfExp (2 ^ m) := (halfExp_two_pow (le_trans (le_max_right _ _) hm_ge)).symm
    _ ≤ halfExp n := halfExp_mono h2m_le

/-- **Unconditional Strict Sub-Exponentiality of `halfExp`:**
for every `k ≥ 1`, `halfExp n < 2 ^ (n / k)` for all sufficiently large `n`. -/
theorem halfExp_isSubExp : IsSubExp halfExp := by
  intro k hk
  obtain ⟨M, hM⟩ := halfExp_isSuperPoly 2
  refine ⟨k * (max M (2 * k + 4)), fun n hn => ?_⟩
  set q := n / k
  have hq_ge : max M (2 * k + 4) ≤ q :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hn)
  have hqM : M ≤ q := le_trans (le_max_left _ _) hq_ge
  have hq2k : 2 * k + 4 ≤ q := le_trans (le_max_right _ _) hq_ge
  have hq2 : 2 ≤ q := by omega
  have hn_lt_hq : n < halfExp q := by
    have hq_sq : q ^ 2 < halfExp q := hM q hqM
    have hnk : n < k * (q + 1) := by
      have hdm : k * q + n % k = n := Nat.div_add_mod n k
      have hmod := Nat.mod_lt n (by omega : 0 < k)
      have hmul : k * (q + 1) = k * q + k := by ring
      omega
    have hkq : k * (q + 1) ≤ q ^ 2 := by
      have h1 : k * (q + 1) ≤ (q / 2) * (q + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 * ((q / 2) * (q + 1)) ≤ q * (q + 1) := by
        have hq2' : 2 * (q / 2) ≤ q := Nat.mul_div_le q 2
        calc 2 * ((q / 2) * (q + 1)) = (2 * (q / 2)) * (q + 1) := by ring
          _ ≤ q * (q + 1) := Nat.mul_le_mul_right _ hq2'
      have h3 : q * (q + 1) ≤ 2 * (q ^ 2) := by
        have : q * (q + 1) = q ^ 2 + q := by ring
        have : q ≤ q ^ 2 := by
          calc q = q * 1 := (Nat.mul_one q).symm
            _ ≤ q * q := Nat.mul_le_mul_left q (by omega)
            _ = q ^ 2 := by ring
        omega
      omega
    omega
  calc halfExp n < halfExp (halfExp q) := halfExp_strictMono hn_lt_hq
    _ = 2 ^ q := halfExp_comp_eq hq2

/-- Stronger sub-exponentiality: for every polynomial degree `k`,
`halfExp (n ^ k) < 2 ^ n` for all sufficiently large `n`. -/
theorem halfExp_subExp_poly_arg (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, halfExp (n ^ k) < 2 ^ n := by
  obtain ⟨N, hN⟩ := halfExp_isSuperPoly k
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  calc halfExp (n ^ k) < halfExp (halfExp n) := halfExp_strictMono (hN n hnN)
    _ = 2 ^ n := halfExp_comp_eq hn2

/-- **`halfExp` satisfies `IsHalfExponential`** with optimal constants `a = 1, b = 0, N = 2`. -/
theorem halfExp_isHalfExponential : IsHalfExponential halfExp where
  mono := halfExp_mono
  infl := le_halfExp_succ
  superPoly := halfExp_isSuperPoly
  compUpper := ⟨1, 0, 2, le_refl 1, fun n hn => by
    simp only [Nat.one_mul, Nat.add_zero]
    exact le_of_eq (halfExp_comp_eq hn)⟩
  compLower := ⟨1, 2, le_refl 1, fun n hn => by
    simp only [Nat.div_one]
    exact le_of_eq (halfExp_comp_eq hn).symm⟩

/-- **Linear-scaling `E`-scale resilience (`2^{O(n)}`):**
for all constants `c, b`, `halfExp (c * halfExp n + b) ≤ 2 ^ (C * n)` for all `n ≥ 2`. -/
theorem halfExp_linear_comp_upper (c b : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n ≥ 2, halfExp (c * halfExp n + b) ≤ 2 ^ (C * n) := by
  let r := Nat.log2 (c + b + 1) + 2
  refine ⟨2 ^ (r + 1), Nat.one_le_pow _ 2 (by decide), fun n hn => ?_⟩
  set y := halfExp n
  have hy3 : 3 ≤ y := by have := le_halfExp_succ n; omega
  set m := Nat.log2 y
  have hm1 : 1 ≤ m := (Nat.le_log2 (by omega)).mpr (by omega : 2 ^ 1 ≤ y)
  have h2m_le : 2 ^ m ≤ y := two_pow_log2_le (by omega)
  have hy_lt : y < 2 ^ (m + 1) := lt_two_pow_log2_succ (by omega)
  have hcb_lt : c + b + 1 < 2 ^ r := by
    have h1 := lt_two_pow_log2_succ (r := c + b + 1) (by omega)
    have h2 : Nat.log2 (c + b + 1) + 1 ≤ r := by omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
  have harg_le : c * y + b ≤ 2 ^ (m + r + 1) := by
    have h1 : c * y + b ≤ (c + b + 1) * y := by
      have : (c + b + 1) * y = c * y + b * y + y := by ring
      have : b ≤ b * y := Nat.le_mul_of_pos_right b (by omega)
      omega
    have h2 : (c + b + 1) * y ≤ 2 ^ r * 2 ^ (m + 1) :=
      Nat.mul_le_mul (Nat.le_of_lt hcb_lt) (Nat.le_of_lt hy_lt)
    rw [← Nat.pow_add] at h2
    have h3 : r + (m + 1) = m + r + 1 := by omega
    rw [h3] at h2
    exact le_trans h1 h2
  have hm_ge2 : 2 ≤ m ∨ m = 1 := by omega
  have hhm_le_n : halfExp m ≤ n := by
    rcases hm_ge2 with hm2 | hm_eq1
    · have hpow : 2 ^ halfExp m ≤ 2 ^ n := by
        calc 2 ^ halfExp m = halfExp (2 ^ m) := (halfExp_two_pow hm2).symm
          _ ≤ halfExp y := halfExp_mono h2m_le
          _ = 2 ^ n := halfExp_comp_eq hn
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    · rw [hm_eq1]
      have : halfExp 1 = 2 := by decide
      omega
  have hshift : halfExp (m + r + 1) ≤ 2 ^ (r + 1) * n := by
    rcases hm_ge2 with hm2 | hm_eq1
    · calc halfExp (m + r + 1) = halfExp (m + (r + 1)) := by rw [Nat.add_assoc]
        _ ≤ 2 ^ (r + 1) * halfExp m := halfExp_add_le_pow_mul hm2 (r + 1)
        _ ≤ 2 ^ (r + 1) * n := Nat.mul_le_mul_left _ hhm_le_n
    · rw [hm_eq1]
      have h3 : 1 + r + 1 = 2 + r := by omega
      rw [h3]
      calc halfExp (2 + r) ≤ 2 ^ r * halfExp 2 := halfExp_add_le_pow_mul (le_refl 2) r
        _ = 2 ^ r * 3 := by rw [show halfExp 2 = 3 by decide]
        _ ≤ 2 ^ (r + 1) * 2 := by
            have : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; ring
            omega
        _ ≤ 2 ^ (r + 1) * n := Nat.mul_le_mul_left _ hn
  calc halfExp (c * y + b) ≤ halfExp (2 ^ (m + r + 1)) := halfExp_mono harg_le
    _ = 2 ^ halfExp (m + r + 1) := halfExp_two_pow (by omega)
    _ ≤ 2 ^ (2 ^ (r + 1) * n) := Nat.pow_le_pow_right (by decide) hshift

/-- `halfExp` satisfies `LinearTradeoffFeasible halfExp halfExp`. -/
theorem halfExp_linearTradeoffFeasible : LinearTradeoffFeasible halfExp halfExp := by
  intro c b
  obtain ⟨C, _, hC⟩ := halfExp_linear_comp_upper c b
  exact ⟨C, 0, 2, fun n hn => by simpa using hC n hn⟩

/-- Doubling the argument of `halfExp`: for all `z ≥ 2`, `halfExp (2 * z) ≤ (halfExp z) ^ 4`. -/
theorem halfExp_two_mul_le_pow_four {z : ℕ} (hz : 2 ≤ z) :
    halfExp (2 * z) ≤ (halfExp z) ^ 4 := by
  by_cases hz4 : z < 4
  · have hc : z = 2 ∨ z = 3 := by omega
    rcases hc with rfl | rfl <;> decide
  · set t := Nat.log2 z
    have ht2 : 2 ≤ t := two_le_log2_of_ge_four (by omega)
    have h2t_le : 2 ^ t ≤ z := two_pow_log2_le (by omega)
    have hz_lt : z < 2 ^ (t + 1) := lt_two_pow_log2_succ (by omega)
    have h2z_le : 2 * z ≤ 2 ^ (t + 2) := by
      have : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [Nat.pow_succ]; ring
      omega
    have hlow : 2 ^ halfExp t ≤ halfExp z := by
      rw [← halfExp_two_pow ht2]
      exact halfExp_mono h2t_le
    calc halfExp (2 * z) ≤ halfExp (2 ^ (t + 2)) := halfExp_mono h2z_le
      _ = 2 ^ halfExp (t + 2) := halfExp_two_pow (by omega)
      _ ≤ 2 ^ (2 ^ 2 * halfExp t) := Nat.pow_le_pow_right (by decide) (halfExp_add_le_pow_mul ht2 2)
      _ = (2 ^ halfExp t) ^ 4 := by rw [← Nat.pow_mul, Nat.mul_comm]; rfl
      _ ≤ (halfExp z) ^ 4 := Nat.pow_le_pow_left hlow 4

/-- Iterated doubling: for all `k : ℕ` and `z ≥ 2`,
`halfExp (2 ^ k * z) ≤ (halfExp z) ^ (4 ^ k)`. -/
theorem halfExp_pow_two_mul_le {z : ℕ} (hz : 2 ≤ z) (k : ℕ) :
    halfExp (2 ^ k * z) ≤ (halfExp z) ^ (4 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h2kz : 2 ≤ 2 ^ k * z := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        calc 2 = 1 * 2 := by omega
          _ ≤ 2 ^ k * z := Nat.mul_le_mul this hz
      calc halfExp (2 ^ (k + 1) * z)
          = halfExp (2 * (2 ^ k * z)) := by rw [Nat.pow_succ]; ring_nf
        _ ≤ (halfExp (2 ^ k * z)) ^ 4 := halfExp_two_mul_le_pow_four h2kz
        _ ≤ ((halfExp z) ^ (4 ^ k)) ^ 4 := Nat.pow_le_pow_left ih 4
        _ = (halfExp z) ^ (4 ^ (k + 1)) := by rw [← Nat.pow_mul, Nat.pow_succ]

/-- **Full polynomial-scaling `EXP`-scale resilience (`2 ^ (n ^ K)`):**
for every polynomial `c * (halfExp n + 1) ^ d`,
`halfExp (c * (halfExp n + 1) ^ d) ≤ 2 ^ (n ^ K)` for all sufficiently large `n`. -/
theorem halfExp_poly_comp_upper (c d : ℕ) :
    ∃ K N : ℕ, 1 ≤ K ∧ ∀ n ≥ N, halfExp (c * (halfExp n + 1) ^ d) ≤ 2 ^ (n ^ K) := by
  let r := Nat.log2 (c + 1) + 1
  let k := Nat.log2 (r + 3 * d + 2) + 1
  refine ⟨4 ^ k, 8, Nat.one_le_pow k 4 (by decide), fun n hn => ?_⟩
  set y := halfExp n
  have hy16 : 16 ≤ y := by
    have h8 : halfExp 8 = 16 := by decide
    have hle := halfExp_mono hn
    omega
  set t := Nat.log2 y
  have ht4 : 4 ≤ t := (Nat.le_log2 (by omega)).mpr hy16
  have h2t_le : 2 ^ t ≤ y := two_pow_log2_le (by omega)
  have hy_lt : y < 2 ^ (t + 1) := lt_two_pow_log2_succ (by omega)
  have hht_le_n : halfExp t ≤ n := by
    have hpow : 2 ^ halfExp t ≤ 2 ^ n := by
      calc 2 ^ halfExp t = halfExp (2 ^ t) := (halfExp_two_pow (by omega)).symm
        _ ≤ halfExp y := halfExp_mono h2t_le
        _ = 2 ^ n := halfExp_comp_eq (by omega)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hc_lt : c < 2 ^ r :=
    lt_of_lt_of_le (Nat.lt_succ_self c) (Nat.le_of_lt (lt_two_pow_log2_succ (by omega)))
  have hy1_le : y + 1 ≤ 2 ^ (t + 1) := hy_lt
  have harg_le : c * (y + 1) ^ d ≤ 2 ^ (r + d * (t + 1)) := by
    calc c * (y + 1) ^ d ≤ 2 ^ r * (2 ^ (t + 1)) ^ d :=
          Nat.mul_le_mul (Nat.le_of_lt hc_lt) (Nat.pow_le_pow_left hy1_le d)
      _ = 2 ^ r * 2 ^ ((t + 1) * d) := by rw [← Nat.pow_mul]
      _ = 2 ^ (r + (t + 1) * d) := by rw [← Nat.pow_add]
      _ = 2 ^ (r + d * (t + 1)) := by rw [Nat.mul_comm]
  have hmult_le : r + d * (t + 1) ≤ 2 ^ k * t := by
    have h2k : r + 3 * d + 2 ≤ 2 ^ k := Nat.le_of_lt (lt_two_pow_log2_succ (by omega))
    have h1 : r + d * (t + 1) ≤ (r + 3 * d + 2) * t := by
      have hrt : r ≤ r * t := Nat.le_mul_of_pos_right r (by omega)
      have hdt : d ≤ d * t := Nat.le_mul_of_pos_right d (by omega)
      calc r + d * (t + 1) = r + d * t + d := by ring
        _ ≤ r * t + d * t + d * t := by
            exact Nat.add_le_add (Nat.add_le_add_right hrt _) hdt
        _ ≤ r * t + d * t + d * t + (d * t + 2 * t) := Nat.le_add_right _ _
        _ = (r + 3 * d + 2) * t := by ring
    exact le_trans h1 (Nat.mul_le_mul_right t h2k)
  calc halfExp (c * (y + 1) ^ d)
      ≤ halfExp (2 ^ (r + d * (t + 1))) := halfExp_mono harg_le
    _ ≤ halfExp (2 ^ (2 ^ k * t)) :=
        halfExp_mono (Nat.pow_le_pow_right (by decide) hmult_le)
    _ = 2 ^ halfExp (2 ^ k * t) := halfExp_two_pow (by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        calc 2 ≤ 1 * 4 := by omega
          _ ≤ 2 ^ k * t := Nat.mul_le_mul h1 ht4)
    _ ≤ 2 ^ ((halfExp t) ^ (4 ^ k)) :=
        Nat.pow_le_pow_right (by decide) (halfExp_pow_two_mul_le (by omega) k)
    _ ≤ 2 ^ (n ^ (4 ^ k)) :=
        Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hht_le_n (4 ^ k))

/-- `halfExp` satisfies `ExpTradeoffFeasible halfExp halfExp`. -/
theorem halfExp_expTradeoffFeasible : ExpTradeoffFeasible halfExp halfExp := by
  intro c d
  obtain ⟨K, N, _, hK⟩ := halfExp_poly_comp_upper c d
  exact ⟨K, 0, N, fun n hn => by simpa using hK n hn⟩

/-- `E`-scale log-adjusted half-exponential function:
`halfExpE n := halfExp n / (Nat.log2 (halfExp n) + 2)`, designed so that
`(halfExpE n + 1) * (Nat.log2 (halfExpE n + 2) + 2) = O(halfExp n)` while remaining
super-polynomial, super-quasipolynomial, and sub-exponential. -/
def halfExpE (n : ℕ) : ℕ :=
  halfExp n / (Nat.log2 (halfExp n) + 2)

/-- Pointwise domination `halfExpE n ≤ halfExp n`. -/
theorem halfExpE_le_halfExp (n : ℕ) : halfExpE n ≤ halfExp n :=
  Nat.div_le_self _ _

/-- `halfExpE` is super-quasipolynomial. -/
theorem halfExpE_isSuperQuasiPoly : IsSuperQuasiPoly halfExpE := by
  intro c
  obtain ⟨N, hN⟩ := halfExp_isSuperQuasiPoly (c + 2)
  refine ⟨max N 16, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  set L := Nat.log2 n
  have hL4 : 4 ≤ L := (Nat.le_log2 (by omega)).mpr hn16
  have hlog_y_le : Nat.log2 (halfExp n) + 2 ≤ n + 2 := by
    have hle : halfExp n ≤ 2 ^ n :=
      Nat.le_of_add_right_le (halfExpPair_spec n (by omega)).2.1
    have hlog := log2_mono hle
    rw [log2_two_pow] at hlog
    omega
  have hbig : 2 ^ (L ^ (c + 2)) < halfExp n := hN n hnN
  have hpow_n : n + 2 ≤ 2 ^ (L + 2) := by
    have h1 : n < 2 ^ (L + 1) := lt_two_pow_log2_succ (r := n) (by omega)
    have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ]; ring
    have h3 : 2 ≤ 2 ^ (L + 1) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpow_2 : 2 ^ (L ^ c) + 1 ≤ 2 ^ (L ^ c + 1) := by
    have h1 : 2 ^ (L ^ c + 1) = 2 * 2 ^ (L ^ c) := by rw [Nat.pow_succ]; ring
    have h2 : 1 ≤ 2 ^ (L ^ c) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hexp : (L + 2) + (L ^ c + 1) ≤ L ^ (c + 2) := by
    have hlc1 : 1 ≤ L ^ c := Nat.one_le_pow c L (by omega)
    have hpow2 : L ^ (c + 2) = L ^ c * (L * L) := by
      rw [Nat.pow_succ, Nat.pow_succ]; ring
    have hLL : 4 * L ≤ L * L := Nat.mul_le_mul_right L hL4
    have hstep1 : L + 3 ≤ 2 * L := by omega
    have hstep2 : 2 * L + L ^ c ≤ 4 * L * L ^ c := by
      have h1 : 2 * L ≤ 2 * L * L ^ c := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : L ^ c ≤ 2 * L * L ^ c := by
        calc L ^ c = 1 * L ^ c := (Nat.one_mul _).symm
          _ ≤ (2 * L) * L ^ c := Nat.mul_le_mul_right _ (by omega)
      have h4 : 4 * L * L ^ c = 2 * L * L ^ c + 2 * L * L ^ c := by ring
      omega
    have hstep3 : 4 * L * L ^ c ≤ L ^ c * (L * L) := by
      rw [Nat.mul_comm (L ^ c)]
      exact Nat.mul_le_mul_right _ hLL
    rw [hpow2]; omega
  have hdiv_ge : (n + 2) * (2 ^ (L ^ c) + 1) ≤ 2 ^ (L ^ (c + 2)) := by
    calc (n + 2) * (2 ^ (L ^ c) + 1)
        ≤ 2 ^ (L + 2) * 2 ^ (L ^ c + 1) := Nat.mul_le_mul hpow_n hpow_2
      _ = 2 ^ ((L + 2) + (L ^ c + 1)) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ (L ^ (c + 2)) := Nat.pow_le_pow_right (by decide) hexp
  have hprod : (Nat.log2 (halfExp n) + 2) * (2 ^ (L ^ c) + 1) ≤ halfExp n :=
    le_trans (Nat.mul_le_mul_right _ hlog_y_le) (le_trans hdiv_ge (Nat.le_of_lt hbig))
  have hq : 2 ^ (L ^ c) + 1 ≤ halfExp n / (Nat.log2 (halfExp n) + 2) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < Nat.log2 (halfExp n) + 2)).mpr
      (by rw [Nat.mul_comm]; exact hprod)
  dsimp only [halfExpE]
  omega

/-- `halfExpE` is super-polynomial (immediate corollary of `halfExpE_isSuperQuasiPoly`). -/
theorem halfExpE_isSuperPoly : IsSuperPoly halfExpE :=
  halfExpE_isSuperQuasiPoly.isSuperPoly

/-- `halfExpE` is strictly sub-exponential. -/
theorem halfExpE_isSubExp : IsSubExp halfExpE := by
  intro k hk
  obtain ⟨N, hN⟩ := halfExp_isSubExp k hk
  exact ⟨N, fun n hn => lt_of_le_of_lt (halfExpE_le_halfExp n) (hN n hn)⟩

/-- Key `E`-scale MVW99 budget inequality: composing `halfExp` with any linear multiple of
`(halfExpE n + 1) * (Nat.log2 (halfExpE n + 2) + 2)` stays inside `2 ^ (C * n)`. -/
theorem halfExp_comp_halfExpE_log_upper (c b : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n ≥ 2,
      halfExp (c * (halfExpE n + 1) * (Nat.log2 (halfExpE n + 2) + 2) + b) ≤ 2 ^ (C * n) := by
  obtain ⟨C, hC1, hC⟩ := halfExp_linear_comp_upper (4 * c) (4 * c + b)
  refine ⟨C, hC1, fun n hn => ?_⟩
  set y := halfExp n
  have hy3 : 3 ≤ y := by have := le_halfExp_succ n; omega
  have hlog_le : Nat.log2 (halfExpE n + 2) + 2 ≤ 2 * (Nat.log2 y + 2) := by
    have he_le : halfExpE n + 2 ≤ 2 * y := by
      have := halfExpE_le_halfExp n; omega
    have hlog := log2_mono he_le
    have h2y : Nat.log2 (2 * y) ≤ Nat.log2 y + 1 := by
      have hlt := lt_two_pow_log2_succ (r := y) (by omega)
      have hlt2 : 2 * y < 2 ^ (Nat.log2 y + 2) := by
        have : 2 ^ (Nat.log2 y + 2) = 2 * 2 ^ (Nat.log2 y + 1) := by rw [Nat.pow_succ]; ring
        omega
      by_contra h
      have hge : Nat.log2 y + 2 ≤ Nat.log2 (2 * y) := by omega
      have hpow := (Nat.le_log2 (by omega)).mp hge
      omega
    omega
  have hmul_div : halfExpE n * (Nat.log2 y + 2) ≤ y := by
    dsimp only [halfExpE, y]
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have hlog_le_y : Nat.log2 y + 2 ≤ y := by
    by_cases hy3_eq : y = 3
    · rw [hy3_eq]; decide
    · have h1 : 2 ^ Nat.log2 y ≤ y := two_pow_log2_le (by omega)
      by_cases hlm : Nat.log2 y ≤ 2
      · omega
      · have h3 : 3 ≤ Nat.log2 y := by omega
        have hpow : Nat.log2 y + 2 ≤ 2 ^ Nat.log2 y := by
          have hgen : ∀ k : ℕ, 3 ≤ k → k + 2 ≤ 2 ^ k := by
            intro k hk
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
            induction r with
            | zero => decide
            | succ r ihr =>
                have : 2 ^ ((3 + r) + 1) = 2 * 2 ^ (3 + r) := by rw [Nat.pow_succ]; ring
                rw [show 3 + (r + 1) = (3 + r) + 1 by omega, this]; omega
          exact hgen (Nat.log2 y) h3
        omega
  have hstep1 : (halfExpE n + 1) * (Nat.log2 (halfExpE n + 2) + 2) ≤
      (halfExpE n + 1) * (2 * (Nat.log2 y + 2)) :=
    Nat.mul_le_mul_left _ hlog_le
  have hstep3 : (halfExpE n + 1) * (2 * (Nat.log2 y + 2)) ≤ 4 * y := by
    have heq : (halfExpE n + 1) * (2 * (Nat.log2 y + 2)) =
        2 * (halfExpE n * (Nat.log2 y + 2)) + 2 * (Nat.log2 y + 2) := by ring
    omega
  have harg : c * (halfExpE n + 1) * (Nat.log2 (halfExpE n + 2) + 2) + b ≤
      4 * c * y + (4 * c + b) := by
    have hmulc : c * ((halfExpE n + 1) * (Nat.log2 (halfExpE n + 2) + 2)) ≤ c * (4 * y) :=
      Nat.mul_le_mul_left c (le_trans hstep1 hstep3)
    have h1 : c * (halfExpE n + 1) * (Nat.log2 (halfExpE n + 2) + 2) =
        c * ((halfExpE n + 1) * (Nat.log2 (halfExpE n + 2) + 2)) := by ring
    have h2 : c * (4 * y) = 4 * c * y := by ring
    omega
  exact le_trans (halfExp_mono harg) (hC n hn)

/-- Fixed-degree root `halfExpRoot d n := 2 ^ (Nat.log2 (halfExp n) / d)` (`d ≥ 1`),
achieving `TradeoffFeasibleDeg d halfExp (halfExpRoot d)` in `E`-scale `2 ^ (O(n))`. -/
def halfExpRoot (d n : ℕ) : ℕ :=
  2 ^ (Nat.log2 (halfExp n) / d)

/-- `(halfExpRoot d n) ^ d ≤ halfExp n` for all `d` and all `n`. -/
theorem halfExpRoot_pow_le (d n : ℕ) :
    (halfExpRoot d n) ^ d ≤ halfExp n := by
  dsimp only [halfExpRoot]
  rw [← Nat.pow_mul, Nat.mul_comm]
  have hmul : d * (Nat.log2 (halfExp n) / d) ≤ Nat.log2 (halfExp n) := Nat.mul_div_le _ _
  have hy_pos : 1 ≤ halfExp n := le_trans (by omega) (le_halfExp_succ n)
  exact le_trans (Nat.pow_le_pow_right (by decide) hmul) (two_pow_log2_le hy_pos)

/-- `halfExpRoot d` satisfies `TradeoffFeasibleDeg d halfExp (halfExpRoot d)`. -/
theorem halfExpRoot_tradeoffFeasibleDeg (d : ℕ) :
    TradeoffFeasibleDeg d halfExp (halfExpRoot d) := by
  intro c
  obtain ⟨C, _, hC⟩ := halfExp_linear_comp_upper (c * 2 ^ d) 0
  refine ⟨C, 0, 2, fun n hn => ?_⟩
  have h1 : 1 ≤ halfExpRoot d n := Nat.one_le_pow _ 2 (by decide)
  have h2 : (halfExpRoot d n + 1) ^ d ≤ (2 * halfExpRoot d n) ^ d :=
    Nat.pow_le_pow_left (by omega) d
  rw [Nat.mul_pow] at h2
  have h3 : c * (halfExpRoot d n + 1) ^ d ≤ (c * 2 ^ d) * halfExp n + 0 := by
    calc c * (halfExpRoot d n + 1) ^ d
        ≤ c * (2 ^ d * (halfExpRoot d n) ^ d) := Nat.mul_le_mul_left c h2
      _ = (c * 2 ^ d) * (halfExpRoot d n) ^ d := by ring
      _ ≤ (c * 2 ^ d) * halfExp n + 0 := by
          rw [Nat.add_zero]
          exact Nat.mul_le_mul_left _ (halfExpRoot_pow_le d n)
  simpa only [Nat.add_zero] using le_trans (halfExp_mono h3) (hC n hn)

/-- `halfExpRoot d` is super-polynomial for every `d ≥ 1`. -/
theorem halfExpRoot_isSuperPoly {d : ℕ} (hd : 1 ≤ d) : IsSuperPoly (halfExpRoot d) := by
  intro c
  obtain ⟨N, hN⟩ := halfExp_isSuperPoly (d * c + d)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hbig : n ^ (d * c + d) < halfExp n := hN n hnN
  have hlt : halfExp n < 2 ^ (Nat.log2 (halfExp n) + 1) :=
    lt_two_pow_log2_succ (by have := le_halfExp_succ n; omega)
  have hdiv : Nat.log2 (halfExp n) + 1 ≤ d * (Nat.log2 (halfExp n) / d + 1) := by
    have hdm := Nat.div_add_mod (Nat.log2 (halfExp n)) d
    have hmod := Nat.mod_lt (Nat.log2 (halfExp n)) (by omega : 0 < d)
    have hmul : d * (Nat.log2 (halfExp n) / d + 1) = d * (Nat.log2 (halfExp n) / d) + d := by ring
    omega
  have hpow_hi : halfExp n < (2 * halfExpRoot d n) ^ d := by
    calc halfExp n < 2 ^ (Nat.log2 (halfExp n) + 1) := hlt
      _ ≤ 2 ^ (d * (Nat.log2 (halfExp n) / d + 1)) := Nat.pow_le_pow_right (by decide) hdiv
      _ = (2 ^ (Nat.log2 (halfExp n) / d + 1)) ^ d := by rw [Nat.mul_comm, Nat.pow_mul]
      _ = (2 * halfExpRoot d n) ^ d := by
          dsimp only [halfExpRoot]; rw [Nat.pow_succ, Nat.mul_comm]
  have hpow_lo : (2 * n ^ c) ^ d ≤ n ^ (d * c + d) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm c d, Nat.pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn2 d)
  have hstrict : (2 * n ^ c) ^ d < (2 * halfExpRoot d n) ^ d := lt_of_le_of_lt hpow_lo (lt_trans hbig hpow_hi)
  have hbase : 2 * n ^ c < 2 * halfExpRoot d n := by
    by_contra hle
    have hge : 2 * halfExpRoot d n ≤ 2 * n ^ c := by omega
    have hpow := Nat.pow_le_pow_left hge d
    omega
  omega

/-! ## Section 3: Binary Words, Pairing, Lexicographic Order, and Concrete Boolean Circuits -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision languages on binary words. -/
abbrev Lang := Word → Bool

/-- Total Boolean oracles on binary words. -/
abbrev Oracle := Word → Bool

/-- Constant-`false` empty oracle. -/
def emptyOracle : Oracle := fun _ => false

/-- Leading-bit truth value of a word (`false` on `[]`). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- Pointwise complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !L x

/-- Unary encoding of `n` as `n` copies of `true`. -/
def unary (n : ℕ) : Word := List.replicate n true

/-- Length of `unary n` is `n`. -/
@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := by simp [unary]

/-- Count leading `true` bits of a word. -/
def leadOnes : Word → ℕ
  | true :: xs => leadOnes xs + 1
  | _ => 0

/-- `leadOnes (unary n ++ false :: xs) = n`. -/
@[simp] theorem leadOnes_header (n : ℕ) (xs : Word) :
    leadOnes (unary n ++ false :: xs) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [unary, List.replicate_succ, List.cons_append, leadOnes]
      exact congrArg (· + 1) ih

/-- Self-delimiting pairing `(a, b) ↦ unary |a| ++ false :: (a ++ b)`. -/
def pairWord (a b : Word) : Word :=
  unary a.length ++ false :: (a ++ b)

/-- First projection inverting `pairWord`. -/
def fstWord (z : Word) : Word :=
  let k := leadOnes z
  (z.drop (k + 1)).take k

/-- Second projection inverting `pairWord`. -/
def sndWord (z : Word) : Word :=
  let k := leadOnes z
  z.drop (2 * k + 1)

/-- Length of `pairWord a b` is `2 * a.length + b.length + 1`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + b.length + 1 := by
  simp [pairWord]; omega

/-- `fstWord (pairWord a b) = a`. -/
@[simp] theorem fstWord_pairWord (a b : Word) : fstWord (pairWord a b) = a := by
  simp only [fstWord, pairWord, leadOnes_header]
  have h1 : unary a.length ++ false :: (a ++ b) = (unary a.length ++ [false]) ++ (a ++ b) := by
    simp [List.append_assoc]
  rw [h1, List.drop_left' (by simp), List.take_left]

/-- `sndWord (pairWord a b) = b`. -/
@[simp] theorem sndWord_pairWord (a b : Word) : sndWord (pairWord a b) = b := by
  simp only [sndWord, pairWord, leadOnes_header]
  have h1 : unary a.length ++ false :: (a ++ b) = (unary a.length ++ [false] ++ a) ++ b := by
    simp [List.append_assoc]
  rw [h1, List.drop_left' (by simp; omega)]

/-- `fstWord z` never exceeds `z.length`. -/
theorem fstWord_length_le (z : Word) : (fstWord z).length ≤ z.length := by
  simp only [fstWord]
  have h1 : ((z.drop (leadOnes z + 1)).take (leadOnes z)).length ≤
      (z.drop (leadOnes z + 1)).length := by simp [List.length_take]
  have h2 : (z.drop (leadOnes z + 1)).length ≤ z.length := by simp
  omega

/-- `sndWord z` never exceeds `z.length`. -/
theorem sndWord_length_le (z : Word) : (sndWord z).length ≤ z.length := by
  simp [sndWord]

/-- Self-delimiting triple encoding. -/
def tripleWord (a b c : Word) : Word := pairWord a (pairWord b c)

/-- Length of `tripleWord a b c`. -/
@[simp] theorem tripleWord_length (a b c : Word) :
    (tripleWord a b c).length = 2 * a.length + 2 * b.length + c.length + 2 := by
  simp [tripleWord]; omega

/-- All binary words of length `n`, in lexicographic order (`false < true`). -/
def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- `(wordsOfLen n).length = 2 ^ n`. -/
@[simp] theorem wordsOfLen_length (n : ℕ) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

/-- Membership characterization for `wordsOfLen`. -/
theorem mem_wordsOfLen_iff (n : ℕ) (w : Word) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLen]
  | succ k ih =>
      cases w with
      | nil => simp [wordsOfLen]
      | cons b bs => cases b <;> simp [wordsOfLen, ih]

/-- `wordsOfLen n` has no duplicate elements. -/
theorem wordsOfLen_nodup (n : ℕ) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ k ih =>
      simp only [wordsOfLen]
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · exact List.Pairwise.map (false :: ·) (fun _ _ hne h => hne (List.cons.inj h).2) ih
      · exact List.Pairwise.map (true :: ·) (fun _ _ hne h => hne (List.cons.inj h).2) ih
      · intro x hx y hy hxy
        simp only [List.mem_map] at hx hy
        rcases hx with ⟨_, _, rfl⟩
        rcases hy with ⟨_, _, rfl⟩
        cases hxy

/-- Big-endian binary index of a word `w` inside `wordsOfLen w.length`. -/
def wordIndex : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + wordIndex bs

/-- `wordIndex w < 2 ^ w.length`. -/
theorem wordIndex_lt (w : Word) : wordIndex w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordIndex]
  | cons b bs ih =>
      simp only [wordIndex, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- `(wordsOfLen n)[wordIndex w] = w` for any `n`-bit word `w`. -/
theorem wordsOfLen_getElem_wordIndex :
    ∀ (n : ℕ) (w : Word) (hw : w.length = n),
      (wordsOfLen n)[wordIndex w]'(by rw [wordsOfLen_length, ← hw]; exact wordIndex_lt w) = w
  | 0, [], _ => rfl
  | 0, _ :: _, hw => by cases hw
  | k + 1, [], hw => by cases hw
  | k + 1, false :: bs, hw => by
      have hbs : bs.length = k := Nat.succ.inj hw
      have hlt : wordIndex bs < ((wordsOfLen k).map (false :: ·)).length := by
        simp only [List.length_map, wordsOfLen_length, ← hbs]; exact wordIndex_lt bs
      simp only [wordIndex, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, wordsOfLen]
      rw [List.getElem_append_left hlt, List.getElem_map, wordsOfLen_getElem_wordIndex k bs hbs]
  | k + 1, true :: bs, hw => by
      have hbs : bs.length = k := Nat.succ.inj hw
      have hlenL : ((wordsOfLen k).map (false :: ·)).length = 2 ^ k := by simp
      have hge : ((wordsOfLen k).map (false :: ·)).length ≤ 2 ^ bs.length + wordIndex bs := by
        rw [hlenL, hbs]; omega
      simp only [wordIndex, ↓reduceIte, wordsOfLen]
      rw [List.getElem_append_right hge, List.getElem_map]
      have hsub : 2 ^ bs.length + wordIndex bs - ((wordsOfLen k).map (false :: ·)).length =
          wordIndex bs := by rw [hlenL, hbs]; omega
      simp only [hsub, wordsOfLen_getElem_wordIndex k bs hbs]

/-- `wordIndex ((wordsOfLen n)[i]) = i` for all `i < 2 ^ n`. -/
theorem wordIndex_wordsOfLen_getElem :
    ∀ (n i : ℕ) (hi : i < (wordsOfLen n).length),
      wordIndex ((wordsOfLen n)[i]'hi) = i
  | 0, 0, _ => rfl
  | 0, i + 1, hi => by simp [wordsOfLen] at hi
  | k + 1, i, hi => by
      simp only [wordsOfLen] at hi ⊢
      have hlenL : ((wordsOfLen k).map (false :: ·)).length = 2 ^ k := by simp
      by_cases hlt : i < 2 ^ k
      · have hlt' : i < ((wordsOfLen k).map (false :: ·)).length := by rw [hlenL]; exact hlt
        rw [List.getElem_append_left hlt', List.getElem_map]
        simp only [wordIndex, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact wordIndex_wordsOfLen_getElem k i (by rw [wordsOfLen_length]; exact hlt)
      · have hge' : ((wordsOfLen k).map (false :: ·)).length ≤ i := by rw [hlenL]; omega
        rw [List.getElem_append_right hge', List.getElem_map]
        have hsub_lt : i - 2 ^ k < (wordsOfLen k).length := by
          rw [wordsOfLen_length]
          rw [List.length_append, List.length_map, List.length_map, wordsOfLen_length] at hi
          omega
        have hlen_el : ((wordsOfLen k)[i - ((wordsOfLen k).map (false :: ·)).length]'(by
            rw [hlenL]; exact hsub_lt)).length = k :=
          (mem_wordsOfLen_iff k _).mp (List.getElem_mem _)
        simp only [wordIndex, ↓reduceIte, hlen_el]
        have hrec := wordIndex_wordsOfLen_getElem k (i - 2 ^ k) hsub_lt
        simp only [hlenL] at hrec ⊢
        omega

/-- Strict lexicographic order on equal-length words (`false < true`). -/
def wordLexLt : Word → Word → Bool
  | false :: _, true :: _ => true
  | true :: _, false :: _ => false
  | false :: us, false :: vs => wordLexLt us vs
  | true :: us, true :: vs => wordLexLt us vs
  | _, _ => false

/-- On equal-length words, `wordLexLt u v = true ↔ wordIndex u < wordIndex v`. -/
theorem wordLexLt_iff_wordIndex_lt :
    ∀ {u v : Word}, u.length = v.length → (wordLexLt u v = true ↔ wordIndex u < wordIndex v)
  | [], [], _ => by simp [wordLexLt, wordIndex]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | false :: us, true :: vs, h => by
      have hlen : us.length = vs.length := Nat.succ.inj h
      have hlt : wordIndex us < 2 ^ vs.length := hlen ▸ wordIndex_lt us
      dsimp only [wordLexLt, wordIndex]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, true_iff]
      omega
  | true :: us, false :: vs, h => by
      have hlen : us.length = vs.length := Nat.succ.inj h
      have hlt : wordIndex vs < 2 ^ us.length := hlen.symm ▸ wordIndex_lt vs
      dsimp only [wordLexLt, wordIndex]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, false_iff]
      omega
  | false :: us, false :: vs, h => by
      have hlen : us.length = vs.length := Nat.succ.inj h
      simp only [wordLexLt, wordIndex, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact wordLexLt_iff_wordIndex_lt hlen
  | true :: us, true :: vs, h => by
      have hlen : us.length = vs.length := Nat.succ.inj h
      simp only [wordLexLt, wordIndex, ↓reduceIte, hlen]
      rw [wordLexLt_iff_wordIndex_lt hlen]
      omega

/-- Trichotomy of `wordLexLt` on distinct equal-length words. -/
theorem wordLexLt_trichotomy {u v : Word} (hlen : u.length = v.length) (hne : u ≠ v) :
    wordLexLt u v = true ∨ wordLexLt v u = true := by
  have hidx_ne : wordIndex u ≠ wordIndex v := by
    intro heq
    have hu := wordsOfLen_getElem_wordIndex u.length u rfl
    have hv := wordsOfLen_getElem_wordIndex u.length v hlen.symm
    have : u = v := by
      rw [← hu, ← hv]
      congr 1
    exact hne this
  rcases Nat.lt_or_gt_of_ne hidx_ne with hlt | hgt
  · exact Or.inl ((wordLexLt_iff_wordIndex_lt hlen).mpr hlt)
  · exact Or.inr ((wordLexLt_iff_wordIndex_lt hlen.symm).mpr hgt)

/-- Evaluate a `2 ^ m`-bit truth table `T` on the `m`-bit prefix of `x`. -/
def evalTable (m : ℕ) (T : Word) (x : Word) : Bool :=
  T.getD (wordIndex (x.take m)) false

/-- Primitive gate operations for fan-in-2 Boolean DAG circuits over `{const, not, and, or}`. -/
inductive GateOp where
  -- Constant Boolean wire.
  | const (b : Bool)
  -- Unary negation gate referencing wire `a`.
  | not (a : ℕ)
  -- Binary conjunction gate referencing wires `a` and `b`.
  | and (a b : ℕ)
  -- Binary disjunction gate referencing wires `a` and `b`.
  | or (a b : ℕ)
  deriving DecidableEq, Repr

/-- Well-formedness of a gate at wire budget `limit`. -/
def GateOp.WellFormed (limit : ℕ) : GateOp → Prop
  | .const _ => True
  | .not a => a < limit
  | .and a b => a < limit ∧ b < limit
  | .or a b => a < limit ∧ b < limit

/-- Decidable check for `GateOp.WellFormed`. -/
def GateOp.wellFormedBool (limit : ℕ) : GateOp → Bool
  | .const _ => true
  | .not a => decide (a < limit)
  | .and a b => decide (a < limit) && decide (b < limit)
  | .or a b => decide (a < limit) && decide (b < limit)

/-- `GateOp.wellFormedBool` reflects `GateOp.WellFormed`. -/
theorem GateOp.wellFormedBool_iff (limit : ℕ) (g : GateOp) :
    g.wellFormedBool limit = true ↔ g.WellFormed limit := by
  cases g <;> simp [GateOp.wellFormedBool, GateOp.WellFormed]

/-- Concrete fan-in-2 Boolean DAG circuit with `numInputs` input wires, gate list `gates`,
and designated output wire `output`. -/
structure BoolCircuit where
  -- Number of Boolean input wires.
  numInputs : ℕ
  -- Topologically ordered fan-in-2 gates.
  gates : List GateOp
  -- Designated output wire index (`< numInputs + gates.length`).
  output : ℕ
  deriving DecidableEq, Repr

/-- Gate count (size) of a `BoolCircuit`. -/
def BoolCircuit.size (C : BoolCircuit) : ℕ := C.gates.length

/-- Acyclic well-formedness of a `BoolCircuit`. -/
def BoolCircuit.WellFormed (C : BoolCircuit) : Prop :=
  C.output < C.numInputs + C.gates.length ∧
    ∀ (i : ℕ) (hi : i < C.gates.length), C.gates[i].WellFormed (C.numInputs + i)

/-- Executable check for `BoolCircuit.WellFormed`. -/
def BoolCircuit.wellFormedBool (C : BoolCircuit) : Bool :=
  decide (C.output < C.numInputs + C.gates.length) &&
    (List.range C.gates.length).all fun i =>
      match C.gates[i]? with
      | some g => g.wellFormedBool (C.numInputs + i)
      | none => false

/-- `BoolCircuit.wellFormedBool` reflects `BoolCircuit.WellFormed`. -/
theorem BoolCircuit.wellFormedBool_iff (C : BoolCircuit) :
    C.wellFormedBool = true ↔ C.WellFormed := by
  unfold BoolCircuit.wellFormedBool BoolCircuit.WellFormed
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hall i hi
    have h := hall i hi
    rw [List.getElem?_eq_getElem hi] at h
    exact (GateOp.wellFormedBool_iff _ _).mp h
  · intro hall i hi
    rw [List.getElem?_eq_getElem hi]
    exact (GateOp.wellFormedBool_iff _ _).mpr (hall i hi)

/-- Evaluate one `GateOp` against computed wire values `vals`. -/
def evalOp (vals : List Bool) : GateOp → Bool
  | .const b => b
  | .not a => !(vals.getD a false)
  | .and a b => vals.getD a false && vals.getD b false
  | .or a b => vals.getD a false || vals.getD b false

/-- Evaluate a gate list sequentially, appending each gate's output wire to `vals`. -/
def evalTrace (vals : List Bool) : List GateOp → List Bool
  | [] => vals
  | g :: gs => evalTrace (vals ++ [evalOp vals g]) gs

/-- Length of `evalTrace vals gs` is `vals.length + gs.length`. -/
@[simp] theorem evalTrace_length (vals : List Bool) (gs : List GateOp) :
    (evalTrace vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalTrace]
  | cons g rest ih =>
      simp only [evalTrace, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Sequential composition of `evalTrace`. -/
theorem evalTrace_append (vals : List Bool) (gs₁ gs₂ : List GateOp) :
    evalTrace vals (gs₁ ++ gs₂) = evalTrace (evalTrace vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g rest ih => simp only [List.cons_append, evalTrace, ih]

/-- Wires already computed in `vals` are unchanged by `evalTrace`. -/
theorem evalTrace_getD_lt (vals : List Bool) (gs : List GateOp) {i : ℕ} (hi : i < vals.length) :
    (evalTrace vals gs).getD i false = vals.getD i false := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g rest ih =>
      have hi' : i < (vals ++ [evalOp vals g]).length := by simp; omega
      simp only [evalTrace, ih (vals ++ [evalOp vals g]) hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Evaluate a `BoolCircuit` on an input word `x`. -/
def BoolCircuit.eval (C : BoolCircuit) (x : Word) : Bool :=
  (evalTrace x C.gates).getD C.output false

/-- Truth table of length `2 ^ C.numInputs` computed by `C`. -/
def BoolCircuit.truthTable (C : BoolCircuit) : Word :=
  (wordsOfLen C.numInputs).map C.eval

/-- Length of `C.truthTable` is `2 ^ C.numInputs`. -/
@[simp] theorem BoolCircuit.truthTable_length (C : BoolCircuit) :
    C.truthTable.length = 2 ^ C.numInputs := by
  simp [BoolCircuit.truthTable]

/-- `C` computes language `L` on slice `n` if it is well-formed with `n` inputs and agrees with `L`
on every `n`-bit word. -/
def ComputesSlice (C : BoolCircuit) (L : Lang) (n : ℕ) : Prop :=
  C.WellFormed ∧ C.numInputs = n ∧ ∀ x : Word, x.length = n → C.eval x = L x

/-- `L` has a fan-in-2 Boolean circuit of gate count `≤ s` on input length `n`. -/
def HasCircuitSize (L : Lang) (n s : ℕ) : Prop :=
  ∃ C : BoolCircuit, C.size ≤ s ∧ ComputesSlice C L n

/-- Non-uniform circuit class `SIZE(s(n))`: for every `n`, `L` has a circuit of size `≤ s n`. -/
def InSize (L : Lang) (s : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, HasCircuitSize L n (s n)

/-- Infinitely-often circuit class `i.o.-SIZE(s(n))`. -/
def InIOSize (L : Lang) (s : ℕ → ℕ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, HasCircuitSize L n (s n)

/-- Non-uniform polynomial-size circuit class `P/poly`. -/
def HasPolyCircuits (L : Lang) : Prop :=
  ∃ c k : ℕ, InSize L (fun n => c * (n + 1) ^ k)

/-- Monotonicity of `HasCircuitSize` in the gate budget. -/
theorem HasCircuitSize.mono {L : Lang} {n s₁ s₂ : ℕ} (h : HasCircuitSize L n s₁) (hle : s₁ ≤ s₂) :
    HasCircuitSize L n s₂ :=
  let ⟨C, hsz, hcomp⟩ := h; ⟨C, le_trans hsz hle, hcomp⟩

/-- Monotonicity of `InSize` under pointwise domination. -/
theorem InSize.mono {L : Lang} {s₁ s₂ : ℕ → ℕ} (h : InSize L s₁) (hle : ∀ n, s₁ n ≤ s₂ n) :
    InSize L s₂ :=
  fun n => (h n).mono (hle n)

/-- Remap a wire index when restricting an `n`-input circuit to its first `m ≤ n` inputs. -/
def remapPrefixWire (m n : ℕ) (w : ℕ) : ℕ :=
  if w < m then w
  else if w < n then m
  else w - (n - m) + 1

/-- Remap a `GateOp` under `remapPrefixWire m n`. -/
def remapPrefixOp (m n : ℕ) : GateOp → GateOp
  | .const b => .const b
  | .not a => .not (remapPrefixWire m n a)
  | .and a b => .and (remapPrefixWire m n a) (remapPrefixWire m n b)
  | .or a b => .or (remapPrefixWire m n a) (remapPrefixWire m n b)

/-- Project an `n`-input circuit (`m ≤ n`) to an `m`-input circuit hardwiring the trailing
`n - m` inputs to `false`, adding exactly `1` gate. -/
def projectPrefixCircuit (m : ℕ) (C : BoolCircuit) : BoolCircuit :=
  { numInputs := m
    gates := .const false :: C.gates.map (remapPrefixOp m C.numInputs)
    output := remapPrefixWire m C.numInputs C.output }

/-- `projectPrefixCircuit` adds exactly `1` gate. -/
@[simp] theorem projectPrefixCircuit_size (m : ℕ) (C : BoolCircuit) :
    (projectPrefixCircuit m C).size = C.size + 1 := by
  simp [projectPrefixCircuit, BoolCircuit.size]

/-- `projectPrefixCircuit` preserves well-formedness when `m ≤ C.numInputs`. -/
theorem projectPrefixCircuit_wellFormed {m : ℕ} {C : BoolCircuit}
    (hm : m ≤ C.numInputs) (hwf : C.WellFormed) :
    (projectPrefixCircuit m C).WellFormed := by
  have hremap_lt : ∀ {w lim : ℕ}, C.numInputs ≤ lim → w < lim →
      remapPrefixWire m C.numInputs w < m + 1 + (lim - C.numInputs) := by
    intro w lim hlim hw
    unfold remapPrefixWire
    split_ifs <;> omega
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [projectPrefixCircuit, List.length_cons, List.length_map]
    have h := hremap_lt (lim := C.numInputs + C.gates.length) (by omega) hwf.1
    omega
  · cases i with
    | zero => simp [projectPrefixCircuit, GateOp.WellFormed]
    | succ j =>
        simp only [projectPrefixCircuit, List.length_cons, List.length_map] at hi
        have hj : j < C.gates.length := by omega
        have hgj := hwf.2 j hj
        simp only [projectPrefixCircuit, List.getElem_cons_succ, List.getElem_map]
        cases hg : C.gates[j] with
        | const b => trivial
        | not a =>
            rw [hg] at hgj
            have h := hremap_lt (lim := C.numInputs + j) (by omega) hgj
            dsimp only [remapPrefixOp, GateOp.WellFormed]; omega
        | and a b =>
            rw [hg] at hgj
            have ha := hremap_lt (lim := C.numInputs + j) (by omega) hgj.1
            have hb := hremap_lt (lim := C.numInputs + j) (by omega) hgj.2
            dsimp only [remapPrefixOp, GateOp.WellFormed]; omega
        | or a b =>
            rw [hg] at hgj
            have ha := hremap_lt (lim := C.numInputs + j) (by omega) hgj.1
            have hb := hremap_lt (lim := C.numInputs + j) (by omega) hgj.2
            dsimp only [remapPrefixOp, GateOp.WellFormed]; omega

/-- Evaluation agreement of `projectPrefixCircuit`: on any `m`-bit word `z`,
`(projectPrefixCircuit m C).eval z = C.eval (z ++ List.replicate (C.numInputs - m) false)`. -/
theorem projectPrefixCircuit_eval {m : ℕ} {C : BoolCircuit} (hm : m ≤ C.numInputs)
    (hwf : C.WellFormed) (z : Word) (hz : z.length = m) :
    (projectPrefixCircuit m C).eval z = C.eval (z ++ List.replicate (C.numInputs - m) false) := by
  let x := z ++ List.replicate (C.numInputs - m) false
  have hx_len : x.length = C.numInputs := by simp [x, hz]; omega
  have htrace : ∀ (k : ℕ) (hk : k ≤ C.gates.length),
      ∀ (w : ℕ), w < C.numInputs + k →
        (evalTrace (z ++ [false]) ((C.gates.take k).map (remapPrefixOp m C.numInputs))).getD
            (remapPrefixWire m C.numInputs w) false =
          (evalTrace x (C.gates.take k)).getD w false := by
    intro k
    induction k with
    | zero =>
        intro _ w hw
        simp only [List.take_zero, List.map_nil, evalTrace]
        unfold remapPrefixWire
        split_ifs with h1 h2
        · simp only [List.getD_eq_getElem?_getD, x]
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        · have hsub : w - m < C.numInputs - m := by omega
          simp only [List.getD_eq_getElem?_getD, x]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            hz, Nat.sub_self]
          simp [hsub]
        · omega
    | succ k ih =>
        intro hk w hw
        have hk_lt : k < C.gates.length := by omega
        have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]] :=
          List.take_succ_eq_append_getElem hk_lt
        rw [htake, List.map_append, List.map_singleton, evalTrace_append, evalTrace_append]
        set v₁ := evalTrace (z ++ [false]) ((C.gates.take k).map (remapPrefixOp m C.numInputs))
        set v₂ := evalTrace x (C.gates.take k)
        have hv1_len : v₁.length = m + 1 + k := by
          simp [v₁, hz, List.length_take, Nat.min_eq_left (by omega : k ≤ C.gates.length)]
        have hv2_len : v₂.length = C.numInputs + k := by
          simp [v₂, hx_len, List.length_take, Nat.min_eq_left (by omega : k ≤ C.gates.length)]
        have hop_eq : evalOp v₁ (remapPrefixOp m C.numInputs C.gates[k]) =
            evalOp v₂ C.gates[k] := by
          have hgk := hwf.2 k hk_lt
          cases hg : C.gates[k] with
          | const b => rfl
          | not a =>
              rw [hg] at hgk
              simp only [remapPrefixOp, evalOp, ih (by omega) a hgk]
          | and a b =>
              rw [hg] at hgk
              simp only [remapPrefixOp, evalOp, ih (by omega) a hgk.1, ih (by omega) b hgk.2]
          | or a b =>
              rw [hg] at hgk
              simp only [remapPrefixOp, evalOp, ih (by omega) a hgk.1, ih (by omega) b hgk.2]
        simp only [evalTrace]
        by_cases hlt : w < C.numInputs + k
        · have hrm_lt : remapPrefixWire m C.numInputs w < v₁.length := by
            rw [hv1_len]
            unfold remapPrefixWire; split_ifs <;> omega
          have hlt2 : w < v₂.length := by rw [hv2_len]; exact hlt
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_append_left hrm_lt, List.getElem?_append_left hlt2]
          exact ih (by omega) w hlt
        · have hw_eq : w = C.numInputs + k := by omega
          subst hw_eq
          have hrm_eq : remapPrefixWire m C.numInputs (C.numInputs + k) = v₁.length := by
            rw [hv1_len]
            unfold remapPrefixWire
            have h1 : ¬ C.numInputs + k < m := by omega
            have h2 : ¬ C.numInputs + k < C.numInputs := by omega
            simp [h1, h2]; omega
          rw [hrm_eq, ← hv2_len]
          simp [List.getD_eq_getElem?_getD, hop_eq]
  have hfin := htrace C.gates.length (le_refl _) C.output hwf.1
  rw [List.take_length] at hfin
  simpa only [projectPrefixCircuit, BoolCircuit.eval, evalTrace, evalOp] using hfin

/-- Fixed-width LSB-first binary encoding of `v` into `w` bits. -/
def fixedBits : ℕ → ℕ → Word
  | 0, _ => []
  | w + 1, v => decide (v % 2 = 1) :: fixedBits w (v / 2)

/-- Decode a fixed-width LSB-first bitstring back to `ℕ`. -/
def ofFixedBits : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofFixedBits bs

/-- Length of `fixedBits w v` is `w`. -/
@[simp] theorem fixedBits_length (w v : ℕ) : (fixedBits w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ k ih => simp [fixedBits, ih]

/-- `ofFixedBits (fixedBits w v) = v` whenever `v < 2 ^ w`. -/
theorem ofFixedBits_fixedBits {w v : ℕ} (hv : v < 2 ^ w) :
    ofFixedBits (fixedBits w v) = v := by
  induction w generalizing v with
  | zero => simp [fixedBits, ofFixedBits]; omega
  | succ k ih =>
      simp only [fixedBits, ofFixedBits]
      have hdiv : v / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        omega
      rw [ih hdiv]
      rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Bit width `wireBits m s := Nat.log2 (m + s + 1) + 1` sufficient to encode every wire `< m + s`. -/
def wireBits (m s : ℕ) : ℕ := Nat.log2 (m + s + 1) + 1

/-- Every wire index `w < m + s` satisfies `w < 2 ^ wireBits m s`. -/
theorem lt_two_pow_wireBits {m s w : ℕ} (hw : w < m + s) : w < 2 ^ wireBits m s := by
  have h := lt_two_pow_log2_succ (r := m + s + 1) (by omega)
  dsimp only [wireBits]; omega

/-- Three-bit tagged encoding of a `GateOp` in `2 * wb + 3` bits (injective on all 5 variants). -/
def encodeGate3 (wb : ℕ) : GateOp → Word
  | .const false => [false, false, false] ++ fixedBits wb 0 ++ fixedBits wb 0
  | .const true  => [false, false, true]  ++ fixedBits wb 0 ++ fixedBits wb 0
  | .not a       => [false, true,  false] ++ fixedBits wb a ++ fixedBits wb 0
  | .and a b     => [true,  false, false] ++ fixedBits wb a ++ fixedBits wb b
  | .or a b      => [true,  true,  false] ++ fixedBits wb a ++ fixedBits wb b

/-- Exact length `2 * wb + 3` of `encodeGate3 wb g`. -/
@[simp] theorem encodeGate3_length (wb : ℕ) (g : GateOp) :
    (encodeGate3 wb g).length = 2 * wb + 3 := by
  cases g with
  | const b => cases b <;> simp [encodeGate3] <;> omega
  | not _ => simp [encodeGate3]; omega
  | and _ _ => simp [encodeGate3]; omega
  | or _ _ => simp [encodeGate3]; omega

/-- Decode one `GateOp` from a `2 * wb + 3`-bit chunk. -/
def decodeGate3 (wb : ℕ) (w : Word) : Option GateOp :=
  match w with
  | false :: false :: false :: rest =>
      if rest.length = 2 * wb then some (.const false) else none
  | false :: false :: true :: rest =>
      if rest.length = 2 * wb then some (.const true) else none
  | false :: true :: false :: rest =>
      if rest.length = 2 * wb then some (.not (ofFixedBits (rest.take wb))) else none
  | true :: false :: false :: rest =>
      if rest.length = 2 * wb then
        some (.and (ofFixedBits (rest.take wb)) (ofFixedBits (rest.drop wb)))
      else none
  | true :: true :: false :: rest =>
      if rest.length = 2 * wb then
        some (.or (ofFixedBits (rest.take wb)) (ofFixedBits (rest.drop wb)))
      else none
  | _ => none

/-- `decodeGate3` exactly inverts `encodeGate3` on gates well-formed at wire limit `< 2 ^ wb`. -/
theorem decodeGate3_encodeGate3 {wb lim : ℕ} (hlim : lim ≤ 2 ^ wb) {g : GateOp}
    (hwf : g.WellFormed lim) : decodeGate3 wb (encodeGate3 wb g) = some g := by
  cases g with
  | const b => cases b <;> simp [encodeGate3, decodeGate3] <;> omega
  | not a =>
      have ha : a < 2 ^ wb := lt_of_lt_of_le hwf hlim
      simp only [encodeGate3, decodeGate3, List.cons_append, List.nil_append,
        List.length_append, fixedBits_length]
      have hlen : wb + wb = 2 * wb := by omega
      simp only [hlen, ↓reduceIte]
      rw [List.take_left' (fixedBits_length wb a), ofFixedBits_fixedBits ha]
  | and a b =>
      have ha : a < 2 ^ wb := lt_of_lt_of_le hwf.1 hlim
      have hb : b < 2 ^ wb := lt_of_lt_of_le hwf.2 hlim
      simp only [encodeGate3, decodeGate3, List.cons_append, List.nil_append,
        List.length_append, fixedBits_length]
      have hlen : wb + wb = 2 * wb := by omega
      simp only [hlen, ↓reduceIte]
      rw [List.take_left' (fixedBits_length wb a), List.drop_left' (fixedBits_length wb a),
        ofFixedBits_fixedBits ha, ofFixedBits_fixedBits hb]
  | or a b =>
      have ha : a < 2 ^ wb := lt_of_lt_of_le hwf.1 hlim
      have hb : b < 2 ^ wb := lt_of_lt_of_le hwf.2 hlim
      simp only [encodeGate3, decodeGate3, List.cons_append, List.nil_append,
        List.length_append, fixedBits_length]
      have hlen : wb + wb = 2 * wb := by omega
      simp only [hlen, ↓reduceIte]
      rw [List.take_left' (fixedBits_length wb a), List.drop_left' (fixedBits_length wb a),
        ofFixedBits_fixedBits ha, ofFixedBits_fixedBits hb]

/-- Fixed-size bit budget for encoding any well-formed `m`-input circuit of size `≤ s`. -/
def circuitEncLen (m s : ℕ) : ℕ :=
  let wb := wireBits m s
  wb + s * (2 * wb + 4)

/-- Encode a list of `≤ s` gates into exactly `s * (2 * wb + 4)` bits. -/
def encodeGateSlots (wb : ℕ) : ℕ → List GateOp → Word
  | 0, _ => []
  | s + 1, [] => false :: List.replicate (2 * wb + 3) false ++ encodeGateSlots wb s []
  | s + 1, g :: gs => true :: encodeGate3 wb g ++ encodeGateSlots wb s gs

/-- Exact length `s * (2 * wb + 4)` of `encodeGateSlots wb s gs`. -/
@[simp] theorem encodeGateSlots_length (wb s : ℕ) (gs : List GateOp) :
    (encodeGateSlots wb s gs).length = s * (2 * wb + 4) := by
  induction s generalizing gs with
  | zero => simp [encodeGateSlots]
  | succ s ih =>
      cases gs with
      | nil =>
          simp only [encodeGateSlots, List.cons_append, List.length_cons, List.length_append,
            List.length_replicate, ih]
          ring
      | cons g rest =>
          simp only [encodeGateSlots, List.cons_append, List.length_cons, List.length_append,
            encodeGate3_length, ih]
          ring

/-- Decode `s` gate slots back into a gate list. -/
def decodeGateSlots (wb : ℕ) : ℕ → Word → Option (List GateOp)
  | 0, [] => some []
  | 0, _ => none
  | s + 1, b :: rest =>
      if rest.length < 2 * wb + 3 then none
      else
        let chunk := rest.take (2 * wb + 3)
        let tail := rest.drop (2 * wb + 3)
        if b then
          match decodeGate3 wb chunk, decodeGateSlots wb s tail with
          | some g, some gs => some (g :: gs)
          | _, _ => none
        else
          if chunk = List.replicate (2 * wb + 3) false then
            match decodeGateSlots wb s tail with
            | some [] => some []
            | _ => none
          else none
  | _ + 1, [] => none

/-- `decodeGateSlots` inverts `encodeGateSlots` on any list of `≤ s` gates well-formed at `< 2 ^ wb`. -/
theorem decodeGateSlots_encodeGateSlots {wb lim : ℕ} (hlim : lim ≤ 2 ^ wb) :
    ∀ (s : ℕ) (gs : List GateOp),
      gs.length ≤ s →
      (∀ g ∈ gs, g.WellFormed lim) →
      decodeGateSlots wb s (encodeGateSlots wb s gs) = some gs
  | 0, [], _, _ => rfl
  | 0, _ :: _, hlen, _ => by simp at hlen
  | s + 1, [], _, _ => by
      simp only [encodeGateSlots, List.cons_append, decodeGateSlots, List.length_append,
        List.length_replicate, encodeGateSlots_length]
      have hnot : ¬ (2 * wb + 3 + s * (2 * wb + 4) < 2 * wb + 3) := by omega
      simp only [hnot, ↓reduceIte, Bool.false_eq_true]
      rw [List.take_left' (List.length_replicate (n := 2 * wb + 3) (a := false)),
        List.drop_left' (List.length_replicate (n := 2 * wb + 3) (a := false))]
      simp only [↓reduceIte]
      rw [decodeGateSlots_encodeGateSlots hlim s [] (Nat.zero_le _) (fun _ h => by cases h)]
  | s + 1, g :: rest, hlen, hwf => by
      simp only [encodeGateSlots, List.cons_append, decodeGateSlots, List.length_append,
        encodeGate3_length, encodeGateSlots_length]
      have hnot : ¬ (2 * wb + 3 + s * (2 * wb + 4) < 2 * wb + 3) := by omega
      simp only [hnot, ↓reduceIte]
      rw [List.take_left' (encodeGate3_length wb g), List.drop_left' (encodeGate3_length wb g)]
      rw [decodeGate3_encodeGate3 hlim (hwf g (List.mem_cons_self ..))]
      rw [decodeGateSlots_encodeGateSlots hlim s rest (by simp at hlen; omega)
        (fun g' hg' => hwf g' (List.mem_cons_of_mem _ hg'))]

/-- Fixed-length `circuitEncLen m s`-bit encoding of an `m`-input circuit of size `≤ s`. -/
def encodeCircuit (m s : ℕ) (C : BoolCircuit) : Word :=
  let wb := wireBits m s
  fixedBits wb C.output ++ encodeGateSlots wb s C.gates

/-- Exact length `circuitEncLen m s` of `encodeCircuit m s C`. -/
@[simp] theorem encodeCircuit_length (m s : ℕ) (C : BoolCircuit) :
    (encodeCircuit m s C).length = circuitEncLen m s := by
  simp [encodeCircuit, circuitEncLen]

/-- Exact decoder inverting `encodeCircuit m s` (validating `WellFormed`, `numInputs = m`, `size ≤ s`). -/
def decodeCircuit (m s : ℕ) (w : Word) : Option BoolCircuit :=
  let wb := wireBits m s
  if w.length = circuitEncLen m s then
    let out := ofFixedBits (w.take wb)
    match decodeGateSlots wb s (w.drop wb) with
    | some gs =>
        let C : BoolCircuit := ⟨m, gs, out⟩
        if C.wellFormedBool && decide (C.size ≤ s) then some C else none
    | none => none
  else none

/-- `decodeCircuit m s` recovers every well-formed `m`-input circuit of size `≤ s`. -/
theorem decodeCircuit_encodeCircuit {m s : ℕ} {C : BoolCircuit}
    (hwf : C.WellFormed) (hnum : C.numInputs = m) (hsz : C.size ≤ s) :
    decodeCircuit m s (encodeCircuit m s C) = some C := by
  have hlim : m + s ≤ 2 ^ wireBits m s := by
    have := lt_two_pow_log2_succ (r := m + s + 1) (by omega)
    dsimp only [wireBits]; omega
  have hout : C.output < 2 ^ wireBits m s := by
    have := hwf.1; dsimp only [BoolCircuit.size] at hsz; omega
  have hgates : ∀ g ∈ C.gates, g.WellFormed (m + s) := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hgi := hwf.2 i hi
    dsimp only [BoolCircuit.size] at hsz
    cases hg' : C.gates[i] <;> rw [hg'] at hgi <;> simp [GateOp.WellFormed] at hgi ⊢ <;> omega
  unfold decodeCircuit
  simp only [encodeCircuit_length, ↓reduceIte]
  unfold encodeCircuit
  rw [List.take_left' (fixedBits_length (wireBits m s) C.output),
    List.drop_left' (fixedBits_length (wireBits m s) C.output),
    ofFixedBits_fixedBits hout,
    decodeGateSlots_encodeGateSlots hlim s C.gates hsz hgates]
  dsimp only
  have hCeq : (⟨m, C.gates, C.output⟩ : BoolCircuit) = C := by
    cases C; simp only [BoolCircuit.mk.injEq, and_true]; exact hnum.symm
  rw [hCeq]
  have hwfB : C.wellFormedBool = true := (BoolCircuit.wellFormedBool_iff C).mpr hwf
  simp [hwfB, hsz]

/-- Every circuit produced by `decodeCircuit m s w` is well-formed with `m` inputs and size `≤ s`. -/
theorem decodeCircuit_spec {m s : ℕ} {w : Word} {C : BoolCircuit}
    (h : decodeCircuit m s w = some C) :
    C.WellFormed ∧ C.numInputs = m ∧ C.size ≤ s := by
  unfold decodeCircuit at h
  dsimp only at h
  split_ifs at h with hlen
  cases hdec : decodeGateSlots (wireBits m s) s (w.drop (wireBits m s)) with
  | none => rw [hdec] at h; cases h
  | some gs =>
      rw [hdec] at h
      dsimp only at h
      split_ifs at h with hchk
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact ⟨(BoolCircuit.wellFormedBool_iff _).mp hchk.1, rfl, hchk.2⟩

/-- Simple explicit upper bound `circuitEncLen m s ≤ 4 * (s + 1) * (Nat.log2 (m + s + 1) + 3)`. -/
theorem circuitEncLen_le (m s : ℕ) :
    circuitEncLen m s ≤ 4 * (s + 1) * (Nat.log2 (m + s + 1) + 3) := by
  unfold circuitEncLen wireBits
  dsimp only
  set L := Nat.log2 (m + s + 1)
  have h1 : (L + 1) + s * (2 * (L + 1) + 4) = 2 * s * L + 6 * s + L + 1 := by ring
  have h2 : 4 * (s + 1) * (L + 3) = 4 * s * L + 12 * s + 4 * L + 12 := by ring
  have h3 : 2 * s * L ≤ 4 * s * L := by
    have : 4 * s * L = 2 * s * L + 2 * s * L := by ring
    omega
  omega

/-- Shannon-tree selector subcircuit for a `2 ^ k`-bit truth table on inputs `0 .. k - 1`. -/
def shannonTreeAux (base : ℕ) : ℕ → ℕ → Word → List GateOp × ℕ
  | 0, _, T => ([.const (T.getD 0 false)], base)
  | k + 1, idx, T =>
      let half := 2 ^ k
      let (gL, wL) := shannonTreeAux base k (idx + 1) (T.take half)
      let baseR := base + gL.length
      let (gR, wR) := shannonTreeAux baseR k (idx + 1) (T.drop half)
      let baseM := baseR + gR.length
      let mux : List GateOp :=
        [ .not idx,
          .and baseM wL,
          .and idx wR,
          .or (baseM + 1) (baseM + 2) ]
      (gL ++ gR ++ mux, baseM + 3)

/-- Concrete Shannon-tree circuit computing `evalTable m T` on any `n ≥ m` inputs. -/
def shannonTreeCircuit (n m : ℕ) (T : Word) : BoolCircuit :=
  let (gs, out) := shannonTreeAux n m 0 T
  ⟨n, gs, out⟩

/-- Gate count of `shannonTreeAux` is exactly `5 * 2 ^ k - 4`. -/
theorem shannonTreeAux_length (base k idx : ℕ) (T : Word) :
    (shannonTreeAux base k idx T).1.length = 5 * 2 ^ k - 4 := by
  induction k generalizing base idx T with
  | zero => simp [shannonTreeAux]
  | succ k ih =>
      simp only [shannonTreeAux, List.length_append, List.length_cons, List.length_nil, ih]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega

/-- Size bound of `shannonTreeCircuit`: at most `5 * 2 ^ m` gates. -/
theorem shannonTreeCircuit_size_le (n m : ℕ) (T : Word) :
    (shannonTreeCircuit n m T).size ≤ 5 * 2 ^ m := by
  unfold shannonTreeCircuit BoolCircuit.size
  rw [shannonTreeAux_length]
  exact Nat.sub_le _ _

/-! ## Section 4: Concrete Clocked Oracle Programs (`OracleProg`) and Exponential-Hierarchy Classes -/

/-- Explicit monotone polynomial bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading coefficient.
  coeff : ℕ
  -- Polynomial degree.
  deg : ℕ
  deriving DecidableEq, Repr

/-- Evaluate `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : ℕ) : ℕ :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : ℕ) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `n + 1`. -/
def PolyBound.lin : PolyBound := ⟨1, 1⟩

/-- Pointwise upper-bounding sum of two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound := ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Pointwise product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound := ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Upper-bounding composition of two `PolyBound`s. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, q.deg * p.deg⟩

/-- Monotonicity of `PolyBound.eval`. -/
theorem PolyBound.mono (p : PolyBound) {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) p.deg)

/-- Evaluation of `PolyBound.const`. -/
@[simp] theorem PolyBound.eval_const (c n : ℕ) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Evaluation of `PolyBound.lin`. -/
@[simp] theorem PolyBound.eval_lin (n : ℕ) : PolyBound.lin.eval n = n + 1 := by
  simp [PolyBound.lin, PolyBound.eval]

/-- `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.eval_add_le (p q : PolyBound) (n : ℕ) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.add PolyBound.eval
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

/-- `p.eval n * q.eval n = (p.mul q).eval n`. -/
theorem PolyBound.eval_mul_eq (p q : PolyBound) (n : ℕ) :
    p.eval n * q.eval n = (p.mul q).eval n := by
  unfold PolyBound.mul PolyBound.eval
  rw [Nat.pow_add]; ring

/-- `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : ℕ) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.comp PolyBound.eval
  have hbase : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    have hpos : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have : (q.coeff + 1) * (n + 1) ^ q.deg = q.coeff * (n + 1) ^ q.deg + (n + 1) ^ q.deg := by ring
    omega
  calc p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
      ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase p.deg)
    _ = p.coeff * ((q.coeff + 1) ^ p.deg * ((n + 1) ^ q.deg) ^ p.deg) := by rw [Nat.mul_pow]
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg) := by
        rw [← Nat.pow_mul]; ring

/-- Executable verifier checking whether a bitstring `code` decodes to a well-formed `m`-input
circuit of size `≤ s` whose truth table equals `T`. -/
def checkCircuitMatchesTable (m s : ℕ) (T code : Word) : Bool :=
  match decodeCircuit m s code with
  | some C => decide (C.truthTable = T)
  | none => false

/-- `checkCircuitMatchesTable m s T code = true` iff `code` decodes to a well-formed `m`-input
circuit of size `≤ s` computing truth table `T`. -/
theorem checkCircuitMatchesTable_iff (m s : ℕ) (T code : Word) :
    checkCircuitMatchesTable m s T code = true ↔
      ∃ C : BoolCircuit, decodeCircuit m s code = some C ∧ C.truthTable = T := by
  unfold checkCircuitMatchesTable
  cases h : decodeCircuit m s code with
  | none => simp
  | some C => simp

/-- Number of prefix input bits `m` chosen for diagonalizing against circuits of size `≤ s`:
guarantees `circuitEncLen m (s + 1) < 2 ^ m` while keeping `2 ^ m = O((s + 1) * log₂(s + 2))`. -/
def diagPrefixBits (s : ℕ) : ℕ :=
  Nat.log2 (32 * (s + 2) * (Nat.log2 (s + 2) + 4)) + 2

/-- Fixed padded query width `dIn` for `CircuitMatchPrefix(m, s, T, pref)` with `|T| = 2 ^ m`
and `|pref| ≤ circuitEncLen m s`. -/
def diagQueryWidth (m s : ℕ) : ℕ :=
  4 * m + 4 * s + 6 * circuitEncLen m s + 4 * 2 ^ m + 16

/-- Inner unpadded query payload for `CircuitMatchPrefix(m, s, T, pref)`. -/
def circuitMatchInner (m s : ℕ) (T pref : Word) : Word :=
  pairWord (unary m) (pairWord (unary s) (pairWord (unary (circuitEncLen m s)) (pairWord T pref)))

/-- Exact padded query word for `CircuitMatchPrefix(m, s, T, pref)` at fixed input width `dIn`:
`fstWord` recovers `circuitMatchInner m s T pref` verbatim regardless of trailing padding. -/
def circuitMatchQueryWord (m s : ℕ) (T pref : Word) (dIn : ℕ) : Word :=
  let inner := circuitMatchInner m s T pref
  pairWord inner (List.replicate (dIn - (2 * inner.length + 1)) false)

/-- `fstWord` recovers `circuitMatchInner m s T pref` from `circuitMatchQueryWord`. -/
@[simp] theorem fstWord_circuitMatchQueryWord (m s : ℕ) (T pref : Word) (dIn : ℕ) :
    fstWord (circuitMatchQueryWord m s T pref dIn) = circuitMatchInner m s T pref := by
  simp [circuitMatchQueryWord]

/-- Length of `circuitMatchQueryWord` equals `dIn` whenever `2 * inner.length + 1 ≤ dIn`. -/
theorem circuitMatchQueryWord_length {m s dIn : ℕ} {T pref : Word}
    (hfit : 2 * (circuitMatchInner m s T pref).length + 1 ≤ dIn) :
    (circuitMatchQueryWord m s T pref dIn).length = dIn := by
  simp only [circuitMatchQueryWord, pairWord_length, List.length_replicate]
  omega

/-- For any `T` of length `2 ^ m` and `pref` of length `≤ circuitEncLen m s`, the padded query
fits strictly inside `diagQueryWidth m s`. -/
theorem circuitMatchInner_fits_diagQueryWidth {m s : ℕ} {T pref : Word}
    (hT : T.length = 2 ^ m) (hpref : pref.length ≤ circuitEncLen m s) :
    2 * (circuitMatchInner m s T pref).length + 1 ≤ diagQueryWidth m s := by
  simp only [circuitMatchInner, pairWord_length, unary_length, hT, diagQueryWidth]
  omega

/-- Downward self-reduction loop for `CircuitMatchPrefix`: queries circuit `D` bit-by-bit to
recover a candidate `circuitEncLen m s`-bit circuit encoding computing truth table `T`. -/
def circuitSelfReduceLoop (D : BoolCircuit) (m s : ℕ) (T : Word) : ℕ → Word → Word
  | 0, pref => pref
  | rem + 1, pref =>
      let qPad := circuitMatchQueryWord m s T (pref ++ [false]) D.numInputs
      let bit := if D.eval qPad then false else true
      circuitSelfReduceLoop D m s T rem (pref ++ [bit])

/-- Extract a candidate `circuitEncLen m s`-bit encoding from a `CircuitMatchPrefix` circuit `D`. -/
def circuitSelfReduce (D : BoolCircuit) (m s : ℕ) (T : Word) : Word :=
  circuitSelfReduceLoop D m s T (circuitEncLen m s) []

/-- Exact length of `circuitSelfReduceLoop D m s T rem pref` is `pref.length + rem`. -/
theorem circuitSelfReduceLoop_length (D : BoolCircuit) (m s : ℕ) (T : Word) :
    ∀ (rem : ℕ) (pref : Word),
      (circuitSelfReduceLoop D m s T rem pref).length = pref.length + rem
  | 0, pref => by simp [circuitSelfReduceLoop]
  | rem + 1, pref => by
      simp only [circuitSelfReduceLoop, circuitSelfReduceLoop_length]
      simp; omega

/-- Length of `circuitSelfReduce D m s T` is `circuitEncLen m s`. -/
@[simp] theorem circuitSelfReduce_length (D : BoolCircuit) (m s : ℕ) (T : Word) :
    (circuitSelfReduce D m s T).length = circuitEncLen m s := by
  simpa [circuitSelfReduce] using circuitSelfReduceLoop_length D m s T (circuitEncLen m s) []

/-- Executable symmetric `S_2` tournament referee on two claimed `(T, unary dSz, dCode)` witnesses
for the lex-first `SIZE(s)`-hard truth table on `m` inputs at query input `x`. -/
def s2RefereeEval (m s dIn : ℕ) (x u w : Word) : Bool :=
  let t1 := fstWord u
  let r1 := sndWord u
  let dSz1 := (fstWord r1).length
  let d1 := sndWord r1
  let t2 := fstWord w
  let r2 := sndWord w
  let dSz2 := (fstWord r2).length
  let d2 := sndWord r2
  if t1.length ≠ 2 ^ m then false
  else if t2.length ≠ 2 ^ m then true
  else if evalTable m t1 x = false then false
  else if evalTable m t2 x = true then true
  else if wordLexLt t1 t2 then
    match decodeCircuit dIn dSz2 d2 with
    | some D2 => !checkCircuitMatchesTable m s t1 (circuitSelfReduce D2 m s t1)
    | none => true
  else
    match decodeCircuit dIn dSz1 d1 with
    | some D1 => checkCircuitMatchesTable m s t2 (circuitSelfReduce D1 m s t2)
    | none => false

/-- Primitive polynomial-time word operations for our concrete clocked `OracleProg` machine model.
Every primitive is a fixed computable word function with output length bounded by `PrimOp.bound`
and step charge `|input| + |output| + 1`. -/
inductive PrimOp : Type
  -- Identity word map.
  | ident
  -- Emit constant word `w`.
  | const (w : Word)
  -- First projection of `pairWord`.
  | fst
  -- Second projection of `pairWord`.
  | snd
  -- Concatenate the two components of `pairWord`.
  | app
  -- Conditional select on `pairWord c (pairWord a b)`.
  | sel
  -- Boolean negation of `wordToBool`.
  | not
  -- Boolean conjunction on `pairWord`.
  | and
  -- Length comparison `|fst| ≤ |snd|`.
  | lenLe
  -- Strict length comparison `|fst| < |snd|`.
  | lenLt
  -- Exact word equality `fst = snd`.
  | wordEq
  -- Strict lexicographic comparison `wordLexLt fst snd`.
  | lexLt
  -- Prepend bit `b`.
  | cons (b : Bool)
  -- Append bit `b` at the right end.
  | snoc (b : Bool)
  -- Take `|fst|` bits from `snd`.
  | takeLen
  -- Drop `|fst|` bits from `snd`.
  | dropLen
  -- Read bit at index `wordIndex fst` inside `snd`.
  | tableBit
  -- Emit `unary (T.eval |input|)`.
  | pad (T : PolyBound)
  -- Emit `unary (min (2 ^ |fst|) |snd|)` (capped exponential unary length, strictly `≤ |input|`).
  | twoPowCap
  -- Emit `unary (min (halfExp |fst|) |snd|)` (capped `halfExp` unary length, strictly `≤ |input|`).
  | halfExpCap
  -- Emit `unary (min (halfExpE |fst|) |snd|)` (capped `halfExpE` unary length, strictly `≤ |input|`).
  | halfExpECap
  -- Emit `unary (|fst| / (denom * (|snd| + 1)))`.
  | divBudget (denom : ℕ)
  -- Emit `unary (Nat.log2 (|input| + 1))`.
  | logUnary
  -- Emit `unary (circuitEncLen |fst| |snd|)`.
  | encLenUnary
  -- Emit `pairWord (unary (min (diagPrefixBits |fst|) |snd|)) (unary (min (diagQueryWidth m |fst|) |snd|))`.
  | diagParams
  -- Check `checkCircuitMatchesTable m s T code` on `(unary m, (unary s, (T, code)))`.
  | checkCircTable
  -- Check `CircuitMatchPrefix` witness `suf` on `pairWord q suf` (with `fstWord q = circuitMatchInner`).
  | checkCircPref
  -- Evaluate `s2RefereeEval m s dIn x u w` on `(unary m, (unary s, (unary dIn, (x, (u, w)))))`.
  | s2LexReferee
  -- Unpack `pairWord q (unary B)` and decide `CircuitMatchPrefix` on `q` by exhaustive search capped at `B`.
  | circuitMatchSearch

/-- Bounded deterministic search over completions `q` of length `rem` checking
`checkCircuitMatchesTable m s T (pref ++ q)` (capped by `budget` candidates). -/
def searchCircuitCompAux (m s : ℕ) (T pref : Word) : ℕ → ℕ → Word → Bool
  | 0, _, _ => false
  | budget + 1, idx, _ =>
      let rem := circuitEncLen m s - pref.length
      if idx ≥ 2 ^ rem then false
      else if checkCircuitMatchesTable m s T (pref ++ fixedBits rem idx) then true
      else searchCircuitCompAux m s T pref budget (idx + 1) []

/-- Word function computed by each primitive operation. -/
def PrimOp.eval : PrimOp → Word → Word
  | .ident, x => x
  | .const w, _ => w
  | .fst, x => fstWord x
  | .snd, x => sndWord x
  | .app, x => fstWord x ++ sndWord x
  | .sel, x => if wordToBool (fstWord x) then fstWord (sndWord x) else sndWord (sndWord x)
  | .not, x => [!wordToBool x]
  | .and, x => [wordToBool (fstWord x) && wordToBool (sndWord x)]
  | .lenLe, x => [decide ((fstWord x).length ≤ (sndWord x).length)]
  | .lenLt, x => [decide ((fstWord x).length < (sndWord x).length)]
  | .wordEq, x => [decide (fstWord x = sndWord x)]
  | .lexLt, x => [wordLexLt (fstWord x) (sndWord x)]
  | .cons b, x => b :: x
  | .snoc b, x => x ++ [b]
  | .takeLen, x => (sndWord x).take (fstWord x).length
  | .dropLen, x => (sndWord x).drop (fstWord x).length
  | .tableBit, x => [(sndWord x).getD (wordIndex (fstWord x)) false]
  | .pad T, x => unary (T.eval x.length)
  | .twoPowCap, x => unary (min (2 ^ (fstWord x).length) (sndWord x).length)
  | .halfExpCap, x => unary (min (halfExp (fstWord x).length) (sndWord x).length)
  | .halfExpECap, x => unary (min (halfExpE (fstWord x).length) (sndWord x).length)
  | .divBudget denom, x => unary ((fstWord x).length / (denom * ((sndWord x).length + 1)))
  | .logUnary, x => unary (Nat.log2 (x.length + 1))
  | .encLenUnary, x => unary (circuitEncLen (fstWord x).length (sndWord x).length)
  | .diagParams, x =>
      let s := (fstWord x).length
      let B := (sndWord x).length
      let m := diagPrefixBits s
      pairWord (unary (min m B)) (unary (min (diagQueryWidth m s) B))
  | .checkCircTable, x =>
      let m := (fstWord x).length
      let r1 := sndWord x
      let s := (fstWord r1).length
      let r2 := sndWord r1
      [checkCircuitMatchesTable m s (fstWord r2) (sndWord r2)]
  | .checkCircPref, x =>
      let q := fstWord x
      let suf := sndWord x
      let inner := fstWord q
      let m := (fstWord inner).length
      let r1 := sndWord inner
      let s := (fstWord r1).length
      let r2 := sndWord r1
      let cLen := (fstWord r2).length
      let r3 := sndWord r2
      let T := fstWord r3
      let pref := sndWord r3
      [decide (cLen = circuitEncLen m s) &&
        decide (pref.length ≤ circuitEncLen m s) &&
        decide (suf.length = circuitEncLen m s - pref.length) &&
        checkCircuitMatchesTable m s T (pref ++ suf)]
  | .s2LexReferee, x =>
      let m := (fstWord x).length
      let r1 := sndWord x
      let s := (fstWord r1).length
      let r2 := sndWord r1
      let dIn := (fstWord r2).length
      let r3 := sndWord r2
      let inp := fstWord r3
      let r4 := sndWord r3
      [s2RefereeEval m s dIn inp (fstWord r4) (sndWord r4)]
  | .circuitMatchSearch, x =>
      let q := fstWord x
      let pad := sndWord x
      let inner := fstWord q
      let m := (fstWord inner).length
      let r1 := sndWord inner
      let s := (fstWord r1).length
      let r2 := sndWord r1
      let cLen := (fstWord r2).length
      let r3 := sndWord r2
      let T := fstWord r3
      let pref := sndWord r3
      if cLen = circuitEncLen m s ∧ pref.length ≤ circuitEncLen m s then
        [searchCircuitCompAux m s T pref pad.length 0 []]
      else [false]

/-- Polynomial output-length bound for each primitive operation. -/
def PrimOp.bound : PrimOp → PolyBound
  | .const w => PolyBound.const w.length
  | .pad T => T
  | .encLenUnary => ⟨16, 2⟩
  | .diagParams => ⟨3, 1⟩
  | _ => PolyBound.lin

/-- Every primitive operation obeys its polynomial output-length bound. -/
theorem PrimOp.eval_length_le (f : PrimOp) (x : Word) :
    (f.eval x).length ≤ f.bound.eval x.length := by
  have h1 := fstWord_length_le x
  have h2 := sndWord_length_le x
  have h3 := fstWord_length_le (sndWord x)
  have h4 := sndWord_length_le (sndWord x)
  cases f with
  | ident => simp [PrimOp.eval, PrimOp.bound]
  | const w => simp [PrimOp.eval, PrimOp.bound]
  | fst => simp [PrimOp.eval, PrimOp.bound]; omega
  | snd => simp [PrimOp.eval, PrimOp.bound]; omega
  | app =>
      simp only [PrimOp.eval, PrimOp.bound, PolyBound.eval_lin, List.length_append, fstWord, sndWord]
      have ha : ((x.drop (leadOnes x + 1)).take (leadOnes x)).length ≤
          (x.drop (leadOnes x + 1)).length := by simp [List.length_take]
      have hb : ((x.drop (leadOnes x + 1)).take (leadOnes x)).length ≤ leadOnes x := by
        simp [List.length_take]
      have hc : (x.drop (2 * leadOnes x + 1)).length = x.length - (2 * leadOnes x + 1) := by simp
      have hd : (x.drop (leadOnes x + 1)).length = x.length - (leadOnes x + 1) := by simp
      omega
  | sel =>
      simp only [PrimOp.eval, PrimOp.bound, PolyBound.eval_lin]
      split_ifs <;> omega
  | not => simp [PrimOp.eval, PrimOp.bound]
  | and => simp [PrimOp.eval, PrimOp.bound]
  | lenLe => simp [PrimOp.eval, PrimOp.bound]
  | lenLt => simp [PrimOp.eval, PrimOp.bound]
  | wordEq => simp [PrimOp.eval, PrimOp.bound]
  | lexLt => simp [PrimOp.eval, PrimOp.bound]
  | cons b => simp [PrimOp.eval, PrimOp.bound]
  | snoc b => simp [PrimOp.eval, PrimOp.bound]
  | takeLen =>
      simp only [PrimOp.eval, PrimOp.bound, PolyBound.eval_lin, List.length_take]
      omega
  | dropLen =>
      simp only [PrimOp.eval, PrimOp.bound, PolyBound.eval_lin, List.length_drop]
      omega
  | tableBit => simp [PrimOp.eval, PrimOp.bound]
  | pad T => simp [PrimOp.eval, PrimOp.bound]
  | twoPowCap =>
      simp only [PrimOp.eval, PrimOp.bound, unary_length, PolyBound.eval_lin]
      have := Nat.min_le_right (2 ^ (fstWord x).length) (sndWord x).length
      omega
  | halfExpCap =>
      simp only [PrimOp.eval, PrimOp.bound, unary_length, PolyBound.eval_lin]
      have := Nat.min_le_right (halfExp (fstWord x).length) (sndWord x).length
      omega
  | halfExpECap =>
      simp only [PrimOp.eval, PrimOp.bound, unary_length, PolyBound.eval_lin]
      have := Nat.min_le_right (halfExpE (fstWord x).length) (sndWord x).length
      omega
  | divBudget d =>
      simp only [PrimOp.eval, PrimOp.bound, unary_length, PolyBound.eval_lin]
      have hdiv : (fstWord x).length / (d * ((sndWord x).length + 1)) ≤ (fstWord x).length :=
        Nat.div_le_self _ _
      omega
  | logUnary =>
      simp only [PrimOp.eval, PrimOp.bound, unary_length, PolyBound.eval_lin]
      have h0 : 2 ^ Nat.log2 (x.length + 1) ≤ x.length + 1 := two_pow_log2_le (by omega)
      have hlt2 : Nat.log2 (x.length + 1) < 2 ^ Nat.log2 (x.length + 1) := Nat.lt_two_pow_self
      omega
  | encLenUnary =>
      simp only [PrimOp.eval, PrimOp.bound, unary_length, PolyBound.eval]
      have hce := circuitEncLen_le (fstWord x).length (sndWord x).length
      have hle2 : (fstWord x).length + (sndWord x).length + 1 ≤ 2 * x.length + 1 := by omega
      have hlm := log2_mono hle2
      have h2x : Nat.log2 (2 * x.length + 1) ≤ x.length + 1 := by
        have hlt3 : 2 * x.length + 1 < 2 ^ (x.length + 2) := by
          have hgen : ∀ k : ℕ, 2 * k + 1 < 2 ^ (k + 2) := by
            intro k; induction k with
            | zero => decide
            | succ k ihk =>
                have : 2 ^ ((k + 1) + 2) = 2 * 2 ^ (k + 2) := by rw [Nat.pow_succ]; ring
                omega
          exact hgen x.length
        by_contra h
        have hge : x.length + 2 ≤ Nat.log2 (2 * x.length + 1) := by omega
        have hpow := (Nat.le_log2 (by omega)).mp hge
        omega
      have hfs : (fstWord x).length + 1 ≤ x.length + 1 := by omega
      have hss : (sndWord x).length + 1 ≤ x.length + 1 := by omega
      have hlog3 : Nat.log2 ((fstWord x).length + (sndWord x).length + 1) + 3 ≤ 4 * (x.length + 1) := by
        omega
      calc circuitEncLen (fstWord x).length (sndWord x).length
          ≤ 4 * ((sndWord x).length + 1) * (Nat.log2 ((fstWord x).length + (sndWord x).length + 1) + 3) := hce
        _ ≤ 4 * (x.length + 1) * (4 * (x.length + 1)) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hss) hlog3
        _ = 16 * (x.length + 1) ^ 2 := by ring
  | diagParams =>
      simp only [PrimOp.eval, PrimOp.bound, pairWord_length, unary_length, PolyBound.eval]
      have hm := Nat.min_le_right (diagPrefixBits (fstWord x).length) (sndWord x).length
      have hd := Nat.min_le_right
        (diagQueryWidth (diagPrefixBits (fstWord x).length) (fstWord x).length) (sndWord x).length
      have hpow : (x.length + 1) ^ 1 = x.length + 1 := Nat.pow_one _
      rw [hpow]; omega
  | checkCircTable => simp [PrimOp.eval, PrimOp.bound]
  | checkCircPref => simp [PrimOp.eval, PrimOp.bound]
  | s2LexReferee => simp [PrimOp.eval, PrimOp.bound]
  | circuitMatchSearch =>
      simp only [PrimOp.eval, PrimOp.bound, PolyBound.eval_lin]
      split_ifs <;> simp

/-- Concrete syntactic language of clocked oracle word programs (`OracleProg`).
Every program is total and obeys its syntactic polynomial clock `clock p` on every oracle. -/
inductive OracleProg : Type
  -- Execute a primitive word operation.
  | prim (f : PrimOp)
  -- Query the oracle on the current word and return `[O w]`.
  | query
  -- Sequential composition `p ∘ q`.
  | comp (p q : OracleProg)
  -- Parallel pairing `x ↦ pairWord (p x) (q x)`.
  | pair (p q : OracleProg)
  -- Bounded loop: run `b` on `pairWord input acc` for `|input|` rounds, starting from `acc = []`
  -- and clamping `acc` to `|input| + 1` bits after each round.
  | fold (b : OracleProg)

/-- Predicate asserting an `OracleProg` makes zero oracle queries (a pure `WordProg`). -/
def OracleProg.IsPure : OracleProg → Prop
  | .prim _ => True
  | .query => False
  | .comp p q => p.IsPure ∧ q.IsPure
  | .pair p q => p.IsPure ∧ q.IsPure
  | .fold b => b.IsPure

/-- Pure (oracle-free) clocked word programs. -/
abbrev WordProg := { p : OracleProg // p.IsPure }

/-- Syntactic polynomial clock of an `OracleProg`. -/
def OracleProg.clock : OracleProg → PolyBound
  | .prim f => (PolyBound.lin.add f.bound).add (PolyBound.const 1)
  | .query => PolyBound.lin
  | .comp p q => ((q.clock).add ((p.clock).comp q.clock)).add (PolyBound.const 1)
  | .pair p q =>
      (((PolyBound.const 3).mul p.clock).add ((PolyBound.const 2).mul q.clock)).add
        (PolyBound.const 3)
  | .fold b =>
      PolyBound.lin.add (PolyBound.lin.mul (b.clock.comp ((PolyBound.const 3).mul PolyBound.lin)))

/-- Result of running an `OracleProg`: output word, step count, and list of oracle queries. -/
structure ProgResult where
  -- Output word.
  val : Word
  -- Total step count charged to the run.
  steps : ℕ
  -- Ordered list of oracle queries made during the run.
  queries : List Word

/-- Bounded-loop helper for `OracleProg.fold`. -/
def runFold (runBody : Word → ProgResult) (input : Word) : ℕ → Word → ProgResult
  | 0, acc => ⟨acc, 1, []⟩
  | k + 1, acc =>
      let r1 := runBody (pairWord input acc)
      let acc' := r1.val.take (input.length + 1)
      let r2 := runFold runBody input k acc'
      ⟨r2.val, r1.steps + r2.steps, r1.queries ++ r2.queries⟩

/-- Step-counting operational semantics of `OracleProg` relative to oracle `O`. -/
def runProg (O : Oracle) : OracleProg → Word → ProgResult
  | .prim f, x =>
      let y := f.eval x
      ⟨y, x.length + y.length + 1, []⟩
  | .query, x => ⟨[O x], x.length + 1, [x]⟩
  | .comp p q, x =>
      let r1 := runProg O q x
      let r2 := runProg O p r1.val
      ⟨r2.val, r1.steps + r2.steps + 1, r1.queries ++ r2.queries⟩
  | .pair p q, x =>
      let r1 := runProg O p x
      let r2 := runProg O q x
      let y := pairWord r1.val r2.val
      ⟨y, r1.steps + r2.steps + y.length + 1, r1.queries ++ r2.queries⟩
  | .fold b, x => runFold (runProg O b) x x.length []

/-- Evaluate a pure `WordProg` (independent of oracle). -/
def runWord (p : WordProg) (x : Word) : Word :=
  (runProg emptyOracle p.1 x).val

/-- Output length never exceeds the step count of a run. -/
theorem runProg_val_le_steps (O : Oracle) (p : OracleProg) :
    ∀ x : Word, (runProg O p x).val.length ≤ (runProg O p x).steps := by
  induction p with
  | prim f => intro x; simp [runProg]; omega
  | query => intro x; simp [runProg]
  | comp p q ihp ihq =>
      intro x
      simp only [runProg]
      have h := ihp (runProg O q x).val
      omega
  | pair p q ihp ihq =>
      intro x
      simp only [runProg]
      omega
  | fold b ihb =>
      intro x
      have hfold : ∀ (k : ℕ) (acc : Word), acc.length ≤ 1 ∨ k > 0 →
          (runFold (runProg O b) x k acc).val.length ≤
            (runFold (runProg O b) x k acc).steps := by
        intro k
        induction k with
        | zero =>
            intro acc h
            have h0 : acc.length ≤ 1 := by rcases h with h | h; exact h; omega
            simp [runFold]; omega
        | succ k ihk =>
            intro acc _
            simp only [runFold]
            by_cases hk : k = 0
            · subst hk
              simp only [runFold]
              have h1 := ihb (pairWord x acc)
              have h2 : ((runProg O b (pairWord x acc)).val.take (x.length + 1)).length ≤
                  (runProg O b (pairWord x acc)).val.length := by simp [List.length_take]
              omega
            · have h2 := ihk ((runProg O b (pairWord x acc)).val.take (x.length + 1)) (Or.inr (by omega))
              omega
      exact hfold x.length [] (Or.inl (by simp))

/-- **Clock Soundness Theorem:** on every oracle `O` and every input `x`, the step count of
`runProg O p x` is bounded by `p.clock.eval x.length`. -/
theorem runProg_steps_le_clock (O : Oracle) (p : OracleProg) :
    ∀ x : Word, (runProg O p x).steps ≤ p.clock.eval x.length := by
  induction p with
  | prim f =>
      intro x
      simp only [runProg, OracleProg.clock]
      have hf := f.eval_length_le x
      have h1 := PolyBound.eval_add_le PolyBound.lin f.bound x.length
      have h2 := PolyBound.eval_add_le (PolyBound.lin.add f.bound) (PolyBound.const 1) x.length
      simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2
      omega
  | query =>
      intro x
      simp [runProg, OracleProg.clock]
  | comp p q ihp ihq =>
      intro x
      simp only [runProg, OracleProg.clock]
      have hq := ihq x
      have hqv := le_trans (runProg_val_le_steps O q x) hq
      have hp := le_trans (ihp (runProg O q x).val) (p.clock.mono hqv)
      have hcomp := p.clock.eval_comp_le q.clock x.length
      have ha1 := PolyBound.eval_add_le q.clock (p.clock.comp q.clock) x.length
      have ha2 := PolyBound.eval_add_le
        (q.clock.add (p.clock.comp q.clock)) (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at ha2
      omega
  | pair p q ihp ihq =>
      intro x
      simp only [runProg, OracleProg.clock, pairWord_length]
      have hp := ihp x
      have hq := ihq x
      have hpv := le_trans (runProg_val_le_steps O p x) hp
      have hqv := le_trans (runProg_val_le_steps O q x) hq
      have hm1 := PolyBound.eval_mul_eq (PolyBound.const 3) p.clock x.length
      have hm2 := PolyBound.eval_mul_eq (PolyBound.const 2) q.clock x.length
      have ha1 := PolyBound.eval_add_le
        ((PolyBound.const 3).mul p.clock) ((PolyBound.const 2).mul q.clock) x.length
      have ha2 := PolyBound.eval_add_le
        (((PolyBound.const 3).mul p.clock).add ((PolyBound.const 2).mul q.clock))
        (PolyBound.const 3) x.length
      simp only [PolyBound.eval_const] at hm1 hm2 ha2
      omega
  | fold b ihb =>
      intro x
      set B := b.clock.eval (3 * x.length + 2)
      have hfold : ∀ (k : ℕ) (acc : Word), acc.length ≤ x.length + 1 →
          (runFold (runProg O b) x k acc).steps ≤ k * B + 1 := by
        intro k
        induction k with
        | zero => intro acc _; simp [runFold]
        | succ k ihk =>
            intro acc hacc
            simp only [runFold]
            have hlen : (pairWord x acc).length ≤ 3 * x.length + 2 := by
              simp only [pairWord_length]; omega
            have h1 : (runProg O b (pairWord x acc)).steps ≤ B :=
              le_trans (ihb (pairWord x acc)) (b.clock.mono hlen)
            have hnext : ((runProg O b (pairWord x acc)).val.take (x.length + 1)).length ≤
                x.length + 1 := by simp [List.length_take]
            have h2 := ihk _ hnext
            rw [Nat.succ_mul]; omega
      have hmain := hfold x.length [] (by simp)
      have h3lin : 3 * x.length + 2 ≤ ((PolyBound.const 3).mul PolyBound.lin).eval x.length := by
        rw [← PolyBound.eval_mul_eq]; simp; omega
      have hB : B ≤ (b.clock.comp ((PolyBound.const 3).mul PolyBound.lin)).eval x.length :=
        le_trans (b.clock.mono h3lin) (b.clock.eval_comp_le _ x.length)
      have hmul : x.length * B ≤
          (PolyBound.lin.mul (b.clock.comp ((PolyBound.const 3).mul PolyBound.lin))).eval x.length := by
        rw [← PolyBound.eval_mul_eq, PolyBound.eval_lin]
        exact Nat.mul_le_mul (by omega) hB
      have hadd := PolyBound.eval_add_le PolyBound.lin
        (PolyBound.lin.mul (b.clock.comp ((PolyBound.const 3).mul PolyBound.lin))) x.length
      simp only [PolyBound.eval_lin] at hadd
      dsimp only [runProg, OracleProg.clock]
      omega

/-- Pure `OracleProg`s ignore the oracle completely. -/
theorem runProg_pure_congr {p : OracleProg} (hp : p.IsPure) (O₁ O₂ : Oracle) :
    ∀ x : Word, runProg O₁ p x = runProg O₂ p x := by
  induction p with
  | prim f => intro x; rfl
  | query => cases hp
  | comp p q ihp ihq =>
      intro x
      simp only [runProg, ihq hp.2 x, ihp hp.1]
  | pair p q ihp ihq =>
      intro x
      simp only [runProg, ihp hp.1 x, ihq hp.2 x]
  | fold b ihb =>
      intro x
      have hf : ∀ (k : ℕ) (acc : Word),
          runFold (runProg O₁ b) x k acc = runFold (runProg O₂ b) x k acc := by
        intro k
        induction k with
        | zero => intro acc; rfl
        | succ k ihk =>
            intro acc
            simp only [runFold, ihb hp (pairWord x acc), ihk]
      exact hf x.length []

/-! ### Time-Constructibility and Clocked Complexity Classes -/

/-- A function `g : ℕ → ℕ` is `E`-time constructible if a pure `WordProg` computes `unary (g |x|)`
from `pairWord x (unary B)` whenever `B ≥ 2 ^ (c * |x| + c)`. -/
def IsETimeConstructible (g : ℕ → ℕ) : Prop :=
  ∃ (p : WordProg) (c : ℕ),
    ∀ (x : Word) (B : ℕ), 2 ^ (c * x.length + c) ≤ B →
      runWord p (pairWord x (unary B)) = unary (g x.length)

/-- A function `g : ℕ → ℕ` is `EXP`-time constructible if a pure `WordProg` computes `unary (g |x|)`
from `pairWord x (unary B)` whenever `B ≥ 2 ^ (c * (|x| + 1) ^ d)`. -/
def IsEXPTimeConstructible (g : ℕ → ℕ) : Prop :=
  ∃ (p : WordProg) (c d : ℕ),
    ∀ (x : Word) (B : ℕ), 2 ^ (c * (x.length + 1) ^ d) ≤ B →
      runWord p (pairWord x (unary B)) = unary (g x.length)

/-- `halfExp` is `E`-time constructible (since `halfExp n ≤ 2 ^ (n + 1)` for all `n`). -/
theorem halfExp_isETimeConstructible : IsETimeConstructible halfExp := by
  refine ⟨⟨.prim .halfExpCap, trivial⟩, 1, fun x B hB => ?_⟩
  simp only [runWord, runProg, PrimOp.eval, fstWord_pairWord, sndWord_pairWord, unary_length]
  have hle : halfExp x.length ≤ 2 ^ (1 * x.length + 1) := by
    by_cases h2 : x.length < 2
    · have hc : x.length = 0 ∨ x.length = 1 := by omega
      rcases hc with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    · have hsp : (halfExpPair x.length).1 + 2 ^ (halfExpPair x.length).2 ≤ 2 ^ x.length :=
        (halfExpPair_spec x.length (by omega)).2.1
      have hpow : 2 ^ x.length ≤ 2 ^ (1 * x.length + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : halfExp x.length ≤ 2 ^ x.length := Nat.le_of_add_right_le hsp
      exact le_trans h1 hpow
  rw [Nat.min_eq_left (le_trans hle hB)]

/-- `halfExpE` is `E`-time constructible. -/
theorem halfExpE_isETimeConstructible : IsETimeConstructible halfExpE := by
  refine ⟨⟨.prim .halfExpECap, trivial⟩, 1, fun x B hB => ?_⟩
  simp only [runWord, runProg, PrimOp.eval, fstWord_pairWord, sndWord_pairWord, unary_length]
  have hle : halfExpE x.length ≤ 2 ^ (1 * x.length + 1) := by
    have h1 := halfExpE_le_halfExp x.length
    by_cases h2 : x.length < 2
    · have hc : x.length = 0 ∨ x.length = 1 := by omega
      rcases hc with h0 | h1'
      · rw [h0]; decide
      · rw [h1']; decide
    · have hsp : (halfExpPair x.length).1 + 2 ^ (halfExpPair x.length).2 ≤ 2 ^ x.length :=
        (halfExpPair_spec x.length (by omega)).2.1
      have hpow : 2 ^ x.length ≤ 2 ^ (1 * x.length + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hle2 : halfExp x.length ≤ 2 ^ x.length := Nat.le_of_add_right_le hsp
      exact le_trans (le_trans h1 hle2) hpow
  rw [Nat.min_eq_left (le_trans hle hB)]

/-- Every `E`-time constructible function is `EXP`-time constructible. -/
theorem IsETimeConstructible.toEXP {g : ℕ → ℕ} (h : IsETimeConstructible g) :
    IsEXPTimeConstructible g := by
  rcases h with ⟨p, c, hp⟩
  refine ⟨p, c, 1, fun x B hB => hp x B ?_⟩
  have heq : c * (x.length + 1) ^ 1 = c * x.length + c := by ring
  rw [← heq]; exact hB

/-- `P`: decided by a pure clocked `WordProg`. -/
def InP (L : Lang) : Prop :=
  ∃ p : WordProg, ∀ x : Word, wordToBool (runWord p x) = L x

/-- `NP`: existential polynomial-length witness verified by a pure clocked `WordProg`. -/
def InNP (L : Lang) : Prop :=
  ∃ (v : WordProg) (wB : PolyBound),
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ wB.eval x.length ∧ wordToBool (runWord v (pairWord x w)) = true

/-- `coNP`: complement lies in `NP`. -/
def InCoNP (L : Lang) : Prop := InNP (compLang L)

/-- `Σ_2^P`: `∃ u ∀ w` with polynomial-length witnesses verified by a pure clocked `WordProg`. -/
def InSigma2P (L : Lang) : Prop :=
  ∃ (v : WordProg) (w₁ w₂ : PolyBound),
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ w₁.eval x.length ∧
        ∀ w : Word, w.length ≤ w₂.eval x.length →
          wordToBool (runWord v (tripleWord x u w)) = true

/-- `Π_2^P`: complement lies in `Σ_2^P`. -/
def InPi2P (L : Lang) : Prop := InSigma2P (compLang L)

/-- `E = DTIME(2^{O(n)})`: decided by a pure clocked `WordProg` for every unary pad `B ≥ 2^{c n + c}`. -/
def InE (L : Lang) : Prop :=
  ∃ (p : WordProg) (c : ℕ),
    ∀ (x : Word) (B : ℕ), 2 ^ (c * x.length + c) ≤ B →
      wordToBool (runWord p (pairWord x (unary B))) = L x

/-- `Δ_2^E = E^{NP}`: decided by a clocked `OracleProg` with an `InNP` oracle for all `B ≥ 2^{c n + c}`. -/
def InDelta2E (L : Lang) : Prop :=
  ∃ (O : Oracle), InNP O ∧
    ∃ (p : OracleProg) (c : ℕ),
      ∀ (x : Word) (B : ℕ), 2 ^ (c * x.length + c) ≤ B →
        wordToBool (runProg O p (pairWord x (unary B))).val = L x

/-- `Δ_3^E = E^{Σ_2^P}`: decided by a clocked `OracleProg` with an `InSigma2P` oracle for all `B ≥ 2^{c n + c}`. -/
def InDelta3E (L : Lang) : Prop :=
  ∃ (O : Oracle), InSigma2P O ∧
    ∃ (p : OracleProg) (c : ℕ),
      ∀ (x : Word) (B : ℕ), 2 ^ (c * x.length + c) ≤ B →
        wordToBool (runProg O p (pairWord x (unary B))).val = L x

/-- `Σ_2^E`: `∃ u ∀ w` with `B`-length witnesses (`B ≥ 2^{c n + c}`) verified by a pure `WordProg`. -/
def InSigma2E (L : Lang) : Prop :=
  ∃ (v : WordProg) (c : ℕ),
    ∀ (x : Word) (B : ℕ), 2 ^ (c * x.length + c) ≤ B →
      (L x = true ↔
        ∃ u : Word, u.length ≤ B ∧
          ∀ w : Word, w.length ≤ B →
            wordToBool (runWord v (pairWord (tripleWord x u w) (unary B))) = true)

/-- `Π_2^E`: complement lies in `Σ_2^E`. -/
def InPi2E (L : Lang) : Prop := InSigma2E (compLang L)

/-- `S_2^E`: symmetric exponential-time alternation (`B ≥ 2^{c n + c}`) verified by a pure `WordProg`. -/
def InS2E (L : Lang) : Prop :=
  ∃ (v : WordProg) (c : ℕ),
    ∀ (x : Word) (B : ℕ), 2 ^ (c * x.length + c) ≤ B →
      (L x = true →
        ∃ u : Word, u.length ≤ B ∧
          ∀ w : Word, w.length ≤ B →
            wordToBool (runWord v (pairWord (tripleWord x u w) (unary B))) = true) ∧
      (L x = false →
        ∃ w : Word, w.length ≤ B ∧
          ∀ u : Word, u.length ≤ B →
            wordToBool (runWord v (pairWord (tripleWord x u w) (unary B))) = false)

/-- `MA_E`: Merlin–Arthur exponential time with `B`-bit Merlin proof (`B ≥ 2^{c n + c}`) and
`r`-bit Arthur coins verified by a pure clocked `WordProg` with `2/3` vs `1/3` thresholds. -/
def InMAE (L : Lang) : Prop :=
  ∃ (v : WordProg) (c : ℕ),
    ∀ (x : Word) (B : ℕ), 2 ^ (c * x.length + c) ≤ B →
      let r := c * x.length + c
      (L x = true →
        ∃ u : Word, u.length ≤ B ∧
          3 * ((wordsOfLen r).filter fun coins =>
            wordToBool (runWord v (pairWord (tripleWord x u coins) (unary B)))).length ≥
            2 * 2 ^ r) ∧
      (L x = false →
        ∀ u : Word, u.length ≤ B →
          3 * ((wordsOfLen r).filter fun coins =>
            wordToBool (runWord v (pairWord (tripleWord x u coins) (unary B)))).length ≤
            2 ^ r)

/-- `EXP = DTIME(2^{n^{O(1)}})`: pure clocked `WordProg` for every `B ≥ 2^{c * (|x| + 1) ^ d}`. -/
def InEXP (L : Lang) : Prop :=
  ∃ (p : WordProg) (c d : ℕ),
    ∀ (x : Word) (B : ℕ), 2 ^ (c * (x.length + 1) ^ d) ≤ B →
      wordToBool (runWord p (pairWord x (unary B))) = L x

/-- `Δ_2^{EXP} = EXP^{NP}`. -/
def InDelta2EXP (L : Lang) : Prop :=
  ∃ (O : Oracle), InNP O ∧
    ∃ (p : OracleProg) (c d : ℕ),
      ∀ (x : Word) (B : ℕ), 2 ^ (c * (x.length + 1) ^ d) ≤ B →
        wordToBool (runProg O p (pairWord x (unary B))).val = L x

/-- `Δ_3^{EXP} = EXP^{Σ_2^P}`. -/
def InDelta3EXP (L : Lang) : Prop :=
  ∃ (O : Oracle), InSigma2P O ∧
    ∃ (p : OracleProg) (c d : ℕ),
      ∀ (x : Word) (B : ℕ), 2 ^ (c * (x.length + 1) ^ d) ≤ B →
        wordToBool (runProg O p (pairWord x (unary B))).val = L x

/-- `Σ_2^{EXP}`: `∃ u ∀ w` with `B`-length witnesses (`B ≥ 2^{c * (|x| + 1) ^ d}`). -/
def InSigma2EXP (L : Lang) : Prop :=
  ∃ (v : WordProg) (c d : ℕ),
    ∀ (x : Word) (B : ℕ), 2 ^ (c * (x.length + 1) ^ d) ≤ B →
      (L x = true ↔
        ∃ u : Word, u.length ≤ B ∧
          ∀ w : Word, w.length ≤ B →
            wordToBool (runWord v (pairWord (tripleWord x u w) (unary B))) = true)

/-- `Π_2^{EXP}`: complement lies in `Σ_2^{EXP}`. -/
def InPi2EXP (L : Lang) : Prop := InSigma2EXP (compLang L)

/-- `S_2^{EXP}`: symmetric `EXP`-time alternation. -/
def InS2EXP (L : Lang) : Prop :=
  ∃ (v : WordProg) (c d : ℕ),
    ∀ (x : Word) (B : ℕ), 2 ^ (c * (x.length + 1) ^ d) ≤ B →
      (L x = true →
        ∃ u : Word, u.length ≤ B ∧
          ∀ w : Word, w.length ≤ B →
            wordToBool (runWord v (pairWord (tripleWord x u w) (unary B))) = true) ∧
      (L x = false →
        ∃ w : Word, w.length ≤ B ∧
          ∀ u : Word, u.length ≤ B →
            wordToBool (runWord v (pairWord (tripleWord x u w) (unary B))) = false)

/-! ### Unconditional Structural Inclusions Among Clocked Classes -/

/-- `wordToBool [!b] = !b` for every Boolean `b`. -/
@[simp] theorem wordToBool_not_singleton (b : Bool) : wordToBool [!b] = !b := by
  cases b <;> rfl

/-- `P ⊆ NP`. -/
theorem inP_subset_inNP {L : Lang} (h : InP L) : InNP L := by
  rcases h with ⟨p, hp⟩
  refine ⟨⟨.comp p.1 (.prim .fst), ⟨p.2, trivial⟩⟩, PolyBound.const 0, fun x => ?_⟩
  have hev : runWord ⟨.comp p.1 (.prim .fst), ⟨p.2, trivial⟩⟩ (pairWord x []) = runWord p x := by
    simp [runWord, runProg, PrimOp.eval]
  constructor
  · intro hL
    exact ⟨[], by simp, by rw [hev, hp x, hL]⟩
  · rintro ⟨w, hw, hrun⟩
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
    subst hw0
    rw [hev, hp x] at hrun
    exact hrun

/-- `NP ⊆ Σ_2^P`. -/
theorem inNP_subset_inSigma2P {L : Lang} (h : InNP L) : InSigma2P L := by
  rcases h with ⟨v, wB, hv⟩
  let q : OracleProg := .comp v.1 (.pair (.prim .fst) (.comp (.prim .fst) (.prim .snd)))
  have hq : q.IsPure := ⟨v.2, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
  refine ⟨⟨q, hq⟩, wB, PolyBound.const 0, fun x => ?_⟩
  rw [hv x]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  have hev : ∀ w, runWord ⟨q, hq⟩ (tripleWord x u w) = runWord v (pairWord x u) := by
    intro w
    simp [q, runWord, runProg, PrimOp.eval, tripleWord]
  constructor
  · intro htrue w _
    rw [hev w]; exact htrue
  · intro hall
    simpa only [hev []] using hall [] (by simp)

/-- `P ⊆ E`. -/
theorem inP_subset_inE {L : Lang} (h : InP L) : InE L := by
  rcases h with ⟨p, hp⟩
  refine ⟨⟨.comp p.1 (.prim .fst), ⟨p.2, trivial⟩⟩, 0, fun x _ _ => ?_⟩
  simpa [runWord, runProg, PrimOp.eval] using hp x

/-- `E ⊆ Δ_2^E` (`E ⊆ E^{NP}`). -/
theorem inE_subset_inDelta2E {L : Lang} (h : InE L) : InDelta2E L := by
  rcases h with ⟨p, c, hp⟩
  have hEmptyNP : InNP emptyOracle := by
    refine ⟨⟨.prim (.const [false]), trivial⟩, PolyBound.const 0, fun x => ?_⟩
    simp [emptyOracle, runWord, runProg, PrimOp.eval, wordToBool]
  exact ⟨emptyOracle, hEmptyNP, p.1, c, hp⟩

/-- `NP ⊆ Δ_2^E` (`NP ⊆ E^{NP}`, via a single oracle query to `L` itself). -/
theorem inNP_subset_inDelta2E {L : Lang} (h : InNP L) : InDelta2E L := by
  refine ⟨L, h, .comp .query (.prim .fst), 0, fun x _ _ => ?_⟩
  simp [runProg, PrimOp.eval, wordToBool]
  cases L x <;> rfl

/-- `Δ_2^E ⊆ Δ_3^E` (`E^{NP} ⊆ E^{Σ_2^P}`). -/
theorem inDelta2E_subset_inDelta3E {L : Lang} (h : InDelta2E L) : InDelta3E L := by
  rcases h with ⟨O, hO, p, c, hp⟩
  exact ⟨O, inNP_subset_inSigma2P hO, p, c, hp⟩

/-- `E ⊆ S_2^E`. -/
theorem inE_subset_inS2E {L : Lang} (h : InE L) : InS2E L := by
  rcases h with ⟨p, c, hp⟩
  let q : OracleProg :=
    .comp p.1 (.pair (.comp (.prim .fst) (.prim .fst)) (.prim .snd))
  have hq : q.IsPure := ⟨p.2, ⟨⟨trivial, trivial⟩, trivial⟩⟩
  refine ⟨⟨q, hq⟩, c, fun x B hB => ?_⟩
  have hev : ∀ u w,
      wordToBool (runWord ⟨q, hq⟩ (pairWord (tripleWord x u w) (unary B))) = L x := by
    intro u w
    simpa [q, runWord, runProg, PrimOp.eval, tripleWord] using hp x B hB
  refine ⟨fun hT => ⟨[], Nat.zero_le _, fun w _ => by rw [hev, hT]⟩,
    fun hF => ⟨[], Nat.zero_le _, fun u _ => by rw [hev, hF]⟩⟩

/-- `S_2^E ⊆ Σ_2^E ∩ Π_2^E`. -/
theorem inS2E_subset_inSigma2E_cap_Pi2E {L : Lang} (h : InS2E L) :
    InSigma2E L ∧ InPi2E L := by
  rcases h with ⟨v, c, hv⟩
  constructor
  · refine ⟨v, c, fun x B hB => ?_⟩
    obtain ⟨hT, hF⟩ := hv x B hB
    constructor
    · exact hT
    · rintro ⟨u, hu, hall⟩
      cases hLx : L x with
      | true => rfl
      | false =>
          obtain ⟨w, hw, hno⟩ := hF hLx
          have h1 := hall w hw
          have h2 := hno u hu
          rw [h1] at h2; cases h2
  · let vn : OracleProg :=
      .comp (.prim .not)
        (.comp v.1 (.pair
          (.pair (.comp (.prim .fst) (.prim .fst))
            (.pair (.comp (.prim .snd) (.comp (.prim .snd) (.prim .fst)))
              (.comp (.prim .fst) (.comp (.prim .snd) (.prim .fst)))))
          (.prim .snd)))
    have hvn : vn.IsPure :=
      ⟨trivial, ⟨v.2, ⟨⟨⟨trivial, trivial⟩,
        ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩⟩⟩
    refine ⟨⟨vn, hvn⟩, c, fun x B hB => ?_⟩
    obtain ⟨hT, hF⟩ := hv x B hB
    have hev : ∀ u w,
        wordToBool (runWord ⟨vn, hvn⟩ (pairWord (tripleWord x u w) (unary B))) =
          !wordToBool (runWord v (pairWord (tripleWord x w u) (unary B))) := by
      intro u w
      simp [vn, runWord, runProg, PrimOp.eval, tripleWord]
    simp only [compLang, Bool.not_eq_true']
    constructor
    · intro hLx
      obtain ⟨w, hw, hall⟩ := hF hLx
      exact ⟨w, hw, fun u hu => by rw [hev, hall u hu]; rfl⟩
    · rintro ⟨w, hw, hall⟩
      cases hLx : L x with
      | false => rfl
      | true =>
          obtain ⟨u, hu, hyes⟩ := hT hLx
          have h1 := hall u hu
          have h2 := hyes w hw
          rw [hev, h2] at h1
          cases h1

/-- `E ⊆ EXP`. -/
theorem inE_subset_inEXP {L : Lang} (h : InE L) : InEXP L := by
  rcases h with ⟨p, c, hp⟩
  refine ⟨p, c, 1, fun x B hB => hp x B ?_⟩
  have heq : c * (x.length + 1) ^ 1 = c * x.length + c := by ring
  rw [← heq]; exact hB

/-- `S_2^E ⊆ S_2^{EXP}`. -/
theorem inS2E_subset_inS2EXP {L : Lang} (h : InS2E L) : InS2EXP L := by
  rcases h with ⟨v, c, hv⟩
  refine ⟨v, c, 1, fun x B hB => hv x B ?_⟩
  have heq : c * (x.length + 1) ^ 1 = c * x.length + c := by ring
  rw [← heq]; exact hB

/-- `S_2^{EXP} ⊆ Σ_2^{EXP} ∩ Π_2^{EXP}`. -/
theorem inS2EXP_subset_inSigma2EXP_cap_Pi2EXP {L : Lang} (h : InS2EXP L) :
    InSigma2EXP L ∧ InPi2EXP L := by
  rcases h with ⟨v, c, d, hv⟩
  constructor
  · refine ⟨v, c, d, fun x B hB => ?_⟩
    obtain ⟨hT, hF⟩ := hv x B hB
    constructor
    · exact hT
    · rintro ⟨u, hu, hall⟩
      cases hLx : L x with
      | true => rfl
      | false =>
          obtain ⟨w, hw, hno⟩ := hF hLx
          have h1 := hall w hw
          have h2 := hno u hu
          rw [h1] at h2; cases h2
  · let vn : OracleProg :=
      .comp (.prim .not)
        (.comp v.1 (.pair
          (.pair (.comp (.prim .fst) (.prim .fst))
            (.pair (.comp (.prim .snd) (.comp (.prim .snd) (.prim .fst)))
              (.comp (.prim .fst) (.comp (.prim .snd) (.prim .fst)))))
          (.prim .snd)))
    have hvn : vn.IsPure :=
      ⟨trivial, ⟨v.2, ⟨⟨⟨trivial, trivial⟩,
        ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩⟩⟩
    refine ⟨⟨vn, hvn⟩, c, d, fun x B hB => ?_⟩
    obtain ⟨hT, hF⟩ := hv x B hB
    have hev : ∀ u w,
        wordToBool (runWord ⟨vn, hvn⟩ (pairWord (tripleWord x u w) (unary B))) =
          !wordToBool (runWord v (pairWord (tripleWord x w u) (unary B))) := by
      intro u w
      simp [vn, runWord, runProg, PrimOp.eval, tripleWord]
    simp only [compLang, Bool.not_eq_true']
    constructor
    · intro hLx
      obtain ⟨w, hw, hall⟩ := hF hLx
      exact ⟨w, hw, fun u hu => by rw [hev, hall u hu]; rfl⟩
    · rintro ⟨w, hw, hall⟩
      cases hLx : L x with
      | false => rfl
      | true =>
          obtain ⟨u, hu, hyes⟩ := hT hLx
          have h1 := hall u hu
          have h2 := hyes w hw
          rw [hev, h2] at h1
          cases h1

/-- `E ⊆ MA_E` (deterministic exponential-time machines accept on all `2 ^ r` coin strings). -/
theorem inE_subset_inMAE {L : Lang} (h : InE L) : InMAE L := by
  rcases h with ⟨p, c, hp⟩
  let q : OracleProg :=
    .comp p.1 (.pair (.comp (.prim .fst) (.prim .fst)) (.prim .snd))
  have hq : q.IsPure := ⟨p.2, ⟨⟨trivial, trivial⟩, trivial⟩⟩
  refine ⟨⟨q, hq⟩, c, fun x B hB => ?_⟩
  have hev : ∀ u coins,
      wordToBool (runWord ⟨q, hq⟩ (pairWord (tripleWord x u coins) (unary B))) = L x := by
    intro u coins
    simpa [q, runWord, runProg, PrimOp.eval, tripleWord] using hp x B hB
  refine ⟨fun hT => ⟨[], Nat.zero_le _, ?_⟩, fun hF u _ => ?_⟩
  · have hfilt : ((wordsOfLen (c * x.length + c)).filter fun coins =>
        wordToBool (runWord ⟨q, hq⟩ (pairWord (tripleWord x [] coins) (unary B)))) =
        wordsOfLen (c * x.length + c) := by
      apply List.filter_eq_self.mpr
      intro coins _
      rw [hev, hT]
    rw [hfilt, wordsOfLen_length]
    omega
  · have hfilt : ((wordsOfLen (c * x.length + c)).filter fun coins =>
        wordToBool (runWord ⟨q, hq⟩ (pairWord (tripleWord x u coins) (unary B)))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro coins _
      rw [hev, hF]; decide
    rw [hfilt]; simp

end PNP.MVW99
