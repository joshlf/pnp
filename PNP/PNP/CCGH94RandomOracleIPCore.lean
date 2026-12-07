/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Chang–Chor–Goldreich–Hartmanis–Håstad–Ranjan–Rohatgi (`1994`) Random-Oracle `IP` Core

This module establishes the concrete computational and measure-theoretic foundations for
formalizing Richard Chang, Benny Chor, Oded Goldreich, Juris Hartmanis, Johan Håstad, Desh
Ranjan, and Pankaj Rohatgi, *"The random oracle hypothesis is false"*, *Journal of Computer and
System Sciences* 49(1):24–39 (August 1994), `doi:10.1016/s0022-0000(05)80084-4`.

## Main Components

1. **Binary Words, Unary Inputs, and Polynomial Bounds:**
   - Binary words `Word := List Bool`, unary predicate `isUnary`, canonical unary string
     `unary n = List.replicate n true`, and little-endian integer encoding `wordBits` satisfying
     `wordBits w + 1 = 2 ^ w.length ↔ isUnary w = true`.
   - Explicit polynomial bounds `PolyBound` together with an elementary natural-number proof
     (`exists_exp_dominates_poly`) that `2 ^ m` eventually dominates `K * p.eval m`.
2. **Concrete Interactive Oracle Register Machine (`OracleStmt`):**
   - A structured imperative register language with arithmetic, Cantor pairing, oracle queries,
     prover interaction (`sendRecv`), conditionals, and `whileNZ` loops, executed by a
     deterministic continuation-stack step function `stepOnce` / `runSteps` with explicit register
     bit-width `regCap = 2 ^ W`.
   - Exact query-count bound (`runSteps_queries_length_le`), query-address bound
     (`runSteps_queries_lt`), and the **Query-Hiding Agreement Lemma**
     (`runSteps_agree_of_oracle_eq`): if two oracles agree on every address queried during a run,
     the entire execution trace (final state, acceptance bit, and query list) is identical.
   - Explicit bijective Gödel coding (`encodeStmt` / `decodeStmt`, `decodeStmt_encodeStmt`),
     giving constructive `Countable` instances for `OracleStmt`, `PolyBound`, and
     `OracleIPVerifier`.
3. **Concrete Relativized Classes (`InCoNPA`, `InPSPACEA`, `InIPA`):**
   - `InCoNPA A L`: polynomial-time cleanly-halting deterministic oracle verifier universally
     quantified over `wLen(n)`-bit witnesses.
   - `InPSPACEA A L`: deterministic polynomial-space (`W(n)`-bit register width) oracle machine.
   - `InIPA A L`: polynomial-time randomized multi-round private-coin interactive proof verifier
     with `(2/3, 1/3)` completeness/soundness against arbitrary unbounded provers
     `Prover := List Nat → Nat`.
   - General compilation theorem `inCoNPA_subset_inPSPACEA` (`∀ A L, InCoNPA A L → InPSPACEA A L`)
     via register-shifted witness enumeration (`shiftRegs`, `clearRange`).
4. **Disjoint Oracle Slices and the Test Language `L_ROH`:**
   - Disjoint coordinate embedding `sliceBit n y i := Nat.pair n (Nat.pair y i)` with
     `sliceBit n y i < 2 ^ (4 * n)` for `n ≥ 1`, `y < 2 ^ n`, `i < n`.
   - The canonical CCGH94 test language `L_ROH A w` testing `w = 1^n` (`n ≥ 1`) and
     `∀ y < 2^n, ∃ i < n, A (sliceBit n y i) = true`, together with unconditional membership
     proofs `lROH_in_coNPA`, `lROH_in_PSPACEA`, and `lROH_emptyOracle_in_IPA`.
5. **Constructive Dyadic-Cylinder Outer Measure and Cantor Product Measure:**
   - Finite coordinate cylinders `Cylinder`, constructive dyadic null sets `IsDyadicNull` (closed
     under subsets and countable unions via `Nat.unpair`), `ProbZero`, and `ProbOne`.
   - Full Mathlib Cantor-space product probability measure
     `cantorMeasure := Measure.infinitePi (fun _ => coin)` with exact cylinder evaluation
     (`cantorMeasure_cylinder`) and soundness bridges `isDyadicNull_imp_cantorMeasure_zero`,
     `probOne_imp_cantorMeasure_one`, `probOne_imp_ae`, and `probOne_imp_exists`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.CCGH94

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

/-! ## Section 1: Binary Words, Unary Encoding, and Polynomial Bounds -/

/-- A binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- An infinite binary oracle assigning a Boolean answer to each natural-number query address. -/
abbrev Oracle := Nat → Bool

/-- A language is a Boolean decision predicate on binary words. -/
abbrev Lang := Word → Bool

/-- The all-false empty oracle `∅`. -/
def emptyOracle : Oracle := fun _ => false

/-- Predicate checking that every bit of a word `w` is `true` (i.e., `w = 1^{|w|}`). -/
def isUnary (w : Word) : Bool := w.all id

/-- The canonical unary word `1^n` of length `n`. -/
def unary (n : Nat) : Word := List.replicate n true

/-- The length of `unary n` is `n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n :=
  List.length_replicate

/-- Every unary word `unary n` satisfies `isUnary (unary n) = true`. -/
@[simp] theorem isUnary_unary (n : Nat) : isUnary (unary n) = true := by
  simp [isUnary, unary]

/-- Little-endian binary integer encoding of a word `w`. -/
def wordBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * wordBits bs

/-- The integer encoding `wordBits w` is strictly below `2 ^ w.length`. -/
theorem wordBits_lt_pow (w : Word) : wordBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordBits]
  | cons b bs ih =>
    cases b <;> simp [wordBits, pow_succ] <;> omega

/-- A word `w` is all-ones iff `wordBits w + 1 = 2 ^ w.length`. -/
theorem wordBits_succ_eq_pow_iff (w : Word) :
    wordBits w + 1 = 2 ^ w.length ↔ isUnary w = true := by
  induction w with
  | nil => simp [wordBits, isUnary]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [wordBits, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, isUnary, List.all_cons,
        id_eq, Bool.false_and, List.length_cons, pow_succ]
      constructor
      · intro h; omega
      · intro h; exact absurd h (by decide)
    | true =>
      simp only [wordBits, ↓reduceIte, isUnary, List.all_cons, id_eq, Bool.true_and,
        List.length_cons, pow_succ]
      constructor
      · intro h; exact ih.mp (by omega)
      · intro h; have := ih.mpr h; omega

/-- The integer encoding of `unary n` is `2 ^ n - 1`. -/
theorem wordBits_unary (n : Nat) : wordBits (unary n) + 1 = 2 ^ n := by
  have h := (wordBits_succ_eq_pow_iff (unary n)).mpr (isUnary_unary n)
  simpa using h

/-- Distinct words of the same length have distinct `wordBits` values. -/
theorem wordBits_injective_same_length {u v : Word}
    (hlen : u.length = v.length) (hbits : wordBits u = wordBits v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [wordBits] at hbits
      have hab : a = b := by
        cases a <;> cases b <;> simp_all <;> omega
      subst hab
      have hbs : wordBits as = wordBits bs := by
        cases a <;> simp_all
      exact congrArg (List.cons _) (ih hlen hbs)

/-- A concrete polynomial bound `n ↦ (coeff + 1) * (n + 2) ^ deg + deg + n + 2`. -/
structure PolyBound where
  -- Leading multiplicative coefficient minus one.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`; strictly dominates `n + 1`, `deg`, `coeff`,
and `(n + 2) ^ deg`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  (p.coeff + 1) * (n + 2) ^ p.deg + p.deg + n + 2

/-- Every `PolyBound.eval` is at least `2`. -/
theorem PolyBound.two_le_eval (p : PolyBound) (n : Nat) : 2 ≤ p.eval n := by
  simp [PolyBound.eval]

/-- `n + 1 < p.eval n` for every `p` and `n`. -/
theorem PolyBound.add_one_lt_eval (p : PolyBound) (n : Nat) : n + 1 < p.eval n := by
  unfold PolyBound.eval; omega

/-- `p.deg < p.eval n` for every `p` and `n`. -/
theorem PolyBound.deg_lt_eval (p : PolyBound) (n : Nat) : p.deg < p.eval n := by
  unfold PolyBound.eval; omega

/-- `p.coeff + 1 < p.eval n` for every `p` and `n`. -/
theorem PolyBound.coeff_succ_lt_eval (p : PolyBound) (n : Nat) : p.coeff + 1 < p.eval n := by
  unfold PolyBound.eval
  have h1 : 1 ≤ (n + 2) ^ p.deg := Nat.one_le_pow p.deg (n + 2) (by omega)
  have h2 : p.coeff + 1 ≤ (p.coeff + 1) * (n + 2) ^ p.deg := Nat.le_mul_of_pos_right _ h1
  omega

/-- `(n + 2) ^ p.deg < p.eval n` for every `p` and `n`. -/
theorem PolyBound.pow_lt_eval (p : PolyBound) (n : Nat) : (n + 2) ^ p.deg < p.eval n := by
  unfold PolyBound.eval
  have h1 : (n + 2) ^ p.deg ≤ (p.coeff + 1) * (n + 2) ^ p.deg :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos p.coeff)
  omega

/-- `PolyBound.eval` is monotone in `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {n m : Nat} (h : n ≤ m) :
    p.eval n ≤ p.eval m := by
  unfold PolyBound.eval
  have hpow : (n + 2) ^ p.deg ≤ (m + 2) ^ p.deg := Nat.pow_le_pow_left (by omega) p.deg
  have hmul : (p.coeff + 1) * (n + 2) ^ p.deg ≤ (p.coeff + 1) * (m + 2) ^ p.deg :=
    Nat.mul_le_mul_left (p.coeff + 1) hpow
  omega

/-- Elementary binomial-difference inequality `(a + 1) ^ d ≤ a ^ d + d * (a + 1) ^ (d - 1)`. -/
theorem succ_pow_le_pow_add_mul (a d : Nat) :
    (a + 1) ^ d ≤ a ^ d + d * (a + 1) ^ (d - 1) := by
  induction d with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have hstep : (a + 1) ^ (j + 1 + 1) = (a + 1) * (a + 1) ^ (j + 1) := by rw [pow_succ']
      rw [hstep]
      have h1 : (a + 1) * (a + 1) ^ (j + 1) ≤
          (a + 1) * (a ^ (j + 1) + (j + 1) * (a + 1) ^ j) :=
        Nat.mul_le_mul_left (a + 1) ih
      have h2 : a ^ (j + 1) ≤ (a + 1) ^ (j + 1) := Nat.pow_le_pow_left (Nat.le_succ a) (j + 1)
      have h3 : (a + 1) * ((j + 1) * (a + 1) ^ j) = (j + 1) * (a + 1) ^ (j + 1) := by
        rw [pow_succ']; ring
      have h4 : (a + 1) * a ^ (j + 1) = a ^ (j + 1 + 1) + a ^ (j + 1) := by
        rw [pow_succ']; ring
      calc (a + 1) * (a + 1) ^ (j + 1)
          ≤ (a + 1) * (a ^ (j + 1) + (j + 1) * (a + 1) ^ j) := h1
        _ = (a + 1) * a ^ (j + 1) + (a + 1) * ((j + 1) * (a + 1) ^ j) := Nat.mul_add _ _ _
        _ = a ^ (j + 1 + 1) + a ^ (j + 1) + (j + 1) * (a + 1) ^ (j + 1) := by rw [h4, h3]
        _ ≤ a ^ (j + 1 + 1) + (a + 1) ^ (j + 1) + (j + 1) * (a + 1) ^ (j + 1) := by omega
        _ = a ^ (j + 1 + 1) + (j + 1 + 1) * (a + 1) ^ (j + 1) := by ring

/-- When `3 * d ≤ a + 1`, incrementing `a` multiplies `a ^ d` by at most `3 / 2`. -/
theorem two_mul_succ_pow_le_three_mul_pow {a d : Nat} (h : 3 * d ≤ a + 1) :
    2 * (a + 1) ^ d ≤ 3 * a ^ d := by
  cases d with
  | zero => simp
  | succ k =>
    have hdiff := succ_pow_le_pow_add_mul a (k + 1)
    simp only [Nat.add_sub_cancel] at hdiff
    have hmul : 3 * (k + 1) * (a + 1) ^ k ≤ (a + 1) * (a + 1) ^ k :=
      Nat.mul_le_mul_right ((a + 1) ^ k) h
    have hpow : (a + 1) * (a + 1) ^ k = (a + 1) ^ (k + 1) := (pow_succ' (a + 1) k).symm
    rw [hpow] at hmul
    have h3 : 3 * (a + 1) ^ (k + 1) ≤ 3 * a ^ (k + 1) + 3 * ((k + 1) * (a + 1) ^ k) := by
      omega
    have h4 : 3 * ((k + 1) * (a + 1) ^ k) = 3 * (k + 1) * (a + 1) ^ k := by ring
    omega

/-- Iterated `3 / 2` growth bound for `(a₀ + s) ^ d` when `3 * d ≤ a₀ + 1`. -/
theorem pow_shift_two_three_bound {a₀ d : Nat} (h : 3 * d ≤ a₀ + 1) (s : Nat) :
    2 ^ s * (a₀ + s) ^ d ≤ 3 ^ s * a₀ ^ d := by
  induction s with
  | zero => simp
  | succ k ih =>
    have hstep : 2 * (a₀ + k + 1) ^ d ≤ 3 * (a₀ + k) ^ d :=
      two_mul_succ_pow_le_three_mul_pow (by omega)
    calc 2 ^ (k + 1) * (a₀ + (k + 1)) ^ d
        = 2 ^ k * (2 * (a₀ + k + 1) ^ d) := by rw [pow_succ]; ring
      _ ≤ 2 ^ k * (3 * (a₀ + k) ^ d) := Nat.mul_le_mul_left (2 ^ k) hstep
      _ = 3 * (2 ^ k * (a₀ + k) ^ d) := by ring
      _ ≤ 3 * (3 ^ k * a₀ ^ d) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (k + 1) * a₀ ^ d := by rw [pow_succ]; ring

/-- Elementary exponential separation `r * 3 ^ (3 * r) ≤ 4 ^ (3 * r)`. -/
theorem mul_three_pow_le_four_pow (r : Nat) : r * 3 ^ (3 * r) ≤ 4 ^ (3 * r) := by
  have h1 : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : 2 ^ r * 27 ^ r ≤ 64 ^ r := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) r
  have h3 : (27 : Nat) ^ r = 3 ^ (3 * r) := by rw [pow_mul]; norm_num
  have h4 : (64 : Nat) ^ r = 4 ^ (3 * r) := by rw [pow_mul]; norm_num
  rw [h3, h4] at h2
  calc r * 3 ^ (3 * r) ≤ 2 ^ r * 3 ^ (3 * r) := Nat.mul_le_mul_right _ h1
    _ ≤ 4 ^ (3 * r) := h2

/-- Pure natural-number exponential domination: for any `K, d : Nat`, `2 ^ m` dominates
`K * (m + 2) ^ d` for all sufficiently large `m`. -/
theorem exists_exp_dominates_monomial (K d : Nat) :
    ∃ N : Nat, 2 ≤ N ∧ ∀ m : Nat, N ≤ m → K * (m + 2) ^ d ≤ 2 ^ m := by
  let a₀ : Nat := max (3 * d) 4
  let r : Nat := K * a₀ ^ d
  let s : Nat := 3 * r
  refine ⟨a₀ + s, by omega, ?_⟩
  have hbase : K * (a₀ + s + 2) ^ d ≤ 2 ^ (a₀ + s) := by
    have ha : 3 * d ≤ a₀ + 1 := by omega
    have hshift := pow_shift_two_three_bound ha (s + 2)
    have h4 : 2 ^ (s + 2) * (K * (a₀ + s + 2) ^ d) ≤ 2 ^ (s + 2) * 2 ^ (a₀ + s) := by
      have hleft : 2 ^ (s + 2) * (K * (a₀ + s + 2) ^ d) =
          K * (2 ^ (s + 2) * (a₀ + (s + 2)) ^ d) := by
        have heq : a₀ + s + 2 = a₀ + (s + 2) := by omega
        rw [heq]; ring
      rw [hleft]
      have hmul : K * (2 ^ (s + 2) * (a₀ + (s + 2)) ^ d) ≤ K * (3 ^ (s + 2) * a₀ ^ d) :=
        Nat.mul_le_mul_left K hshift
      have hrw : K * (3 ^ (s + 2) * a₀ ^ d) = 9 * (r * 3 ^ (3 * r)) := by
        dsimp [r, s]; rw [pow_succ, pow_succ]; ring
      have hfour : r * 3 ^ (3 * r) ≤ 4 ^ (3 * r) := mul_three_pow_le_four_pow r
      have hrhs : 2 ^ (s + 2) * 2 ^ (a₀ + s) = 2 ^ (a₀ + 2) * 4 ^ (3 * r) := by
        dsimp [s]
        have h4eq : (4 : Nat) ^ (3 * r) = 2 ^ (3 * r) * 2 ^ (3 * r) := by rw [← Nat.mul_pow]
        rw [h4eq, pow_succ, pow_succ, pow_add, pow_succ, pow_succ]
        ring
      have h2a : 9 ≤ 2 ^ (a₀ + 2) := by
        have ha4 : 4 ≤ a₀ := le_max_right _ _
        have : 16 ≤ 2 ^ a₀ := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ a₀ := Nat.pow_le_pow_right (by norm_num) ha4
        rw [pow_succ, pow_succ]; omega
      calc K * (2 ^ (s + 2) * (a₀ + (s + 2)) ^ d)
          ≤ K * (3 ^ (s + 2) * a₀ ^ d) := hmul
        _ = 9 * (r * 3 ^ (3 * r)) := hrw
        _ ≤ 9 * 4 ^ (3 * r) := Nat.mul_le_mul_left 9 hfour
        _ ≤ 2 ^ (a₀ + 2) * 4 ^ (3 * r) := Nat.mul_le_mul_right _ h2a
        _ = 2 ^ (s + 2) * 2 ^ (a₀ + s) := hrhs.symm
    exact Nat.le_of_mul_le_mul_left h4 (Nat.two_pow_pos (s + 2))
  intro m hm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction t with
  | zero => simpa using hbase
  | succ k ih =>
    have hratio : 2 * (a₀ + s + k + 2 + 1) ^ d ≤ 3 * (a₀ + s + k + 2) ^ d :=
      two_mul_succ_pow_le_three_mul_pow (by omega)
    have hstep : (a₀ + s + k + 2 + 1) ^ d ≤ 2 * (a₀ + s + k + 2) ^ d := by omega
    calc K * (a₀ + s + (k + 1) + 2) ^ d
        = K * (a₀ + s + k + 2 + 1) ^ d := by
          have : a₀ + s + (k + 1) + 2 = a₀ + s + k + 2 + 1 := by omega
          rw [this]
      _ ≤ K * (2 * (a₀ + s + k + 2) ^ d) := Nat.mul_le_mul_left K hstep
      _ = 2 * (K * (a₀ + s + k + 2) ^ d) := by ring
      _ ≤ 2 * 2 ^ (a₀ + s + k) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (a₀ + s + (k + 1)) := by
        have : a₀ + s + (k + 1) = a₀ + s + k + 1 := by omega
        rw [this, pow_succ']

/-- For every polynomial `p` and multiplier `K`, `2 ^ m` eventually dominates `K * p.eval m`. -/
theorem exists_exp_dominates_poly (K : Nat) (p : PolyBound) :
    ∃ N : Nat, 2 ≤ N ∧ ∀ m : Nat, N ≤ m → K * p.eval m ≤ 2 ^ m := by
  let D := max p.deg 1
  obtain ⟨N, hN2, hN⟩ := exists_exp_dominates_monomial (K * (p.coeff + p.deg + 4)) D
  refine ⟨N, hN2, fun m hm => ?_⟩
  have hpow1 : (m + 2) ^ p.deg ≤ (m + 2) ^ D :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hpow2 : m + 2 ≤ (m + 2) ^ D := by
    calc m + 2 = (m + 2) ^ 1 := (pow_one _).symm
      _ ≤ (m + 2) ^ D := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h1 : 1 ≤ (m + 2) ^ D := Nat.one_le_pow D (m + 2) (by omega)
  have hpe : p.eval m ≤ (p.coeff + p.deg + 4) * (m + 2) ^ D := by
    unfold PolyBound.eval
    have hc : (p.coeff + 1) * (m + 2) ^ p.deg ≤ (p.coeff + 1) * (m + 2) ^ D :=
      Nat.mul_le_mul_left _ hpow1
    have hd : p.deg ≤ p.deg * (m + 2) ^ D := Nat.le_mul_of_pos_right _ h1
    have h2 : (p.coeff + 1) * (m + 2) ^ D + p.deg * (m + 2) ^ D + 3 * (m + 2) ^ D =
        (p.coeff + p.deg + 4) * (m + 2) ^ D := by ring
    omega
  calc K * p.eval m
      ≤ K * ((p.coeff + p.deg + 4) * (m + 2) ^ D) := Nat.mul_le_mul_left K hpe
    _ = K * (p.coeff + p.deg + 4) * (m + 2) ^ D := by ring
    _ ≤ 2 ^ m := hN m hm

/-! ## Section 2: Concrete Interactive Oracle Register Machine (`OracleStmt`) -/

/-- An unbounded interactive prover maps the verifier's message history to a natural-number reply.
When quantified inside a fixed oracle `A` and input `x`, `Prover` may depend arbitrarily on both
`A` and `x`, while remaining oblivious to the verifier's private random coins except through the
messages sent to it. -/
abbrev Prover := List Nat → Nat

/-- The trivial all-zero prover used when running deterministic (`0`-round) programs. -/
def dummyProver : Prover := fun _ => 0

/-- Structured imperative register-machine syntax with arithmetic, Cantor pairing, adaptive
oracle queries, interactive prover communication, conditionals, and `whileNZ` loops. -/
inductive OracleStmt where
  -- No-operation.
  | skip
  -- Store constant `val` into register `dst`.
  | setConst (dst val : Nat)
  -- Copy register `src` into register `dst`.
  | copy (dst src : Nat)
  -- Store `regs a + regs b` into register `dst`.
  | add (dst a b : Nat)
  -- Store truncated subtraction `regs a - regs b` into register `dst`.
  | sub (dst a b : Nat)
  -- Store `regs a * regs b` into register `dst`.
  | mul (dst a b : Nat)
  -- Store `regs a / 2` into register `dst`.
  | div2 (dst a : Nat)
  -- Store `regs a % 2` into register `dst`.
  | mod2 (dst a : Nat)
  -- Store Cantor pair `Nat.pair (regs a) (regs b)` into register `dst`.
  | pair (dst a b : Nat)
  -- Store left Cantor projection `(Nat.unpair (regs a)).1` into register `dst`.
  | unpairL (dst a : Nat)
  -- Store right Cantor projection `(Nat.unpair (regs a)).2` into register `dst`.
  | unpairR (dst a : Nat)
  -- Query oracle `A` at address `regs addrReg` and store `1` (`true`) or `0` (`false`).
  | query (dst addrReg : Nat)
  -- Send `regs msgReg` to prover `P` and store `(P hist') % regCap` into register `dst`.
  | sendRecv (dst msgReg : Nat)
  -- Sequential composition `s₁; s₂`.
  | seq (s₁ s₂ : OracleStmt)
  -- Branch on `regs condReg = 0`.
  | ifZero (condReg : Nat) (sThen sElse : OracleStmt)
  -- Repeat `body` while `regs condReg ≠ 0`.
  | whileNZ (condReg : Nat) (body : OracleStmt)
  deriving DecidableEq, Repr

/-- Execution state of the continuation-stack oracle register machine. -/
structure MachineState where
  -- Remaining statements to execute (empty iff halted).
  stack : List OracleStmt
  -- Register file mapping register index to bounded natural number.
  regs : Nat → Nat
  -- Transcript of messages sent from the verifier to the prover.
  hist : List Nat
  -- Exact list of oracle addresses queried during execution.
  queries : List Nat

/-- Updates register `dst` to `val % regCap` in a `MachineState`. -/
def MachineState.writeReg (st : MachineState) (regCap dst val : Nat)
    (rest : List OracleStmt) : MachineState :=
  { st with
    stack := rest
    regs := Function.update st.regs dst (val % regCap) }

/-- Executes a single deterministic step of the continuation-stack machine under oracle `A`,
prover `P`, and register modulus `regCap` (`≥ 1`). -/
def stepOnce (A : Oracle) (P : Prover) (regCap : Nat) (st : MachineState) : MachineState :=
  match st.stack with
  | [] => st
  | s :: rest =>
    match s with
    | .skip => { st with stack := rest }
    | .setConst d v => st.writeReg regCap d v rest
    | .copy d a => st.writeReg regCap d (st.regs a) rest
    | .add d a b => st.writeReg regCap d (st.regs a + st.regs b) rest
    | .sub d a b => st.writeReg regCap d (st.regs a - st.regs b) rest
    | .mul d a b => st.writeReg regCap d (st.regs a * st.regs b) rest
    | .div2 d a => st.writeReg regCap d (st.regs a / 2) rest
    | .mod2 d a => st.writeReg regCap d (st.regs a % 2) rest
    | .pair d a b => st.writeReg regCap d (Nat.pair (st.regs a) (st.regs b)) rest
    | .unpairL d a => st.writeReg regCap d (Nat.unpair (st.regs a)).1 rest
    | .unpairR d a => st.writeReg regCap d (Nat.unpair (st.regs a)).2 rest
    | .query d a =>
      let addr := st.regs a % regCap
      let ans := if A addr then 1 else 0
      { st with
        stack := rest
        regs := Function.update st.regs d (ans % regCap)
        queries := addr :: st.queries }
    | .sendRecv d m =>
      let msg := st.regs m % regCap
      let hist' := st.hist ++ [msg]
      let reply := P hist'
      { st with
        stack := rest
        regs := Function.update st.regs d (reply % regCap)
        hist := hist' }
    | .seq s₁ s₂ => { st with stack := s₁ :: s₂ :: rest }
    | .ifZero c sT sE =>
      { st with stack := (if st.regs c % regCap = 0 then sT else sE) :: rest }
    | .whileNZ c body =>
      if st.regs c % regCap = 0 then
        { st with stack := rest }
      else
        { st with stack := body :: .whileNZ c body :: rest }

/-- Iterates `stepOnce` for `fuel` steps. -/
def runSteps (A : Oracle) (P : Prover) (regCap fuel : Nat) (st : MachineState) : MachineState :=
  (stepOnce A P regCap)^[fuel] st

/-- Running `0` steps leaves the state unchanged. -/
@[simp] theorem runSteps_zero (A : Oracle) (P : Prover) (regCap : Nat) (st : MachineState) :
    runSteps A P regCap 0 st = st := rfl

/-- Running `fuel + 1` steps takes one step and then runs `fuel` steps. -/
theorem runSteps_succ (A : Oracle) (P : Prover) (regCap fuel : Nat) (st : MachineState) :
    runSteps A P regCap (fuel + 1) st =
      runSteps A P regCap fuel (stepOnce A P regCap st) :=
  Function.iterate_succ_apply (stepOnce A P regCap) fuel st

/-- Running `t₁ + t₂` steps composes `runSteps` sequentially. -/
theorem runSteps_add (A : Oracle) (P : Prover) (regCap t₁ t₂ : Nat) (st : MachineState) :
    runSteps A P regCap (t₁ + t₂) st =
      runSteps A P regCap t₂ (runSteps A P regCap t₁ st) := by
  unfold runSteps
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- A halted state (`stack = []`) is fixed by `runSteps` for any fuel. -/
theorem runSteps_halted (A : Oracle) (P : Prover) (regCap fuel : Nat) (st : MachineState)
    (h : st.stack = []) : runSteps A P regCap fuel st = st := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    rw [runSteps_succ]
    have hs : stepOnce A P regCap st = st := by simp [stepOnce, h]
    rw [hs, ih]

/-- If `st` halts in `t ≤ fuel` steps, running `fuel` steps yields the exact same halted state. -/
theorem runSteps_eq_of_halted_le (A : Oracle) (P : Prover) (regCap t fuel : Nat)
    (st : MachineState) (hle : t ≤ fuel) (hhalt : (runSteps A P regCap t st).stack = []) :
    runSteps A P regCap fuel st = runSteps A P regCap t st := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [runSteps_add, runSteps_halted A P regCap k _ hhalt]

/-- A single step increases the query list by at most one element. -/
theorem stepOnce_queries_length_le (A : Oracle) (P : Prover) (regCap : Nat) (st : MachineState) :
    (stepOnce A P regCap st).queries.length ≤ st.queries.length + 1 := by
  unfold stepOnce
  cases st.stack with
  | nil => simp
  | cons s rest =>
    cases s <;> simp [MachineState.writeReg]
    split_ifs <;> simp

/-- Executing `fuel` steps adds at most `fuel` oracle queries. -/
theorem runSteps_queries_length_le (A : Oracle) (P : Prover) (regCap fuel : Nat)
    (st : MachineState) :
    (runSteps A P regCap fuel st).queries.length ≤ st.queries.length + fuel := by
  induction fuel generalizing st with
  | zero => simp
  | succ k ih =>
    rw [runSteps_succ]
    have h1 := ih (stepOnce A P regCap st)
    have h2 := stepOnce_queries_length_le A P regCap st
    omega

/-- Every query recorded before a step remains in the query list after the step. -/
theorem stepOnce_queries_subset (A : Oracle) (P : Prover) (regCap : Nat) (st : MachineState)
    {q : Nat} (hq : q ∈ st.queries) : q ∈ (stepOnce A P regCap st).queries := by
  unfold stepOnce
  cases st.stack with
  | nil => exact hq
  | cons s rest =>
    cases s <;> simp [MachineState.writeReg, hq]
    split_ifs <;> simp [hq]

/-- Every query recorded before `runSteps` remains in the final query list. -/
theorem runSteps_queries_subset (A : Oracle) (P : Prover) (regCap fuel : Nat)
    (st : MachineState) {q : Nat} (hq : q ∈ st.queries) :
    q ∈ (runSteps A P regCap fuel st).queries := by
  induction fuel generalizing st with
  | zero => exact hq
  | succ k ih =>
    rw [runSteps_succ]
    exact ih (stepOnce A P regCap st) (stepOnce_queries_subset A P regCap st hq)

/-- If `0 < regCap`, every newly logged query in `stepOnce` is strictly less than `regCap`. -/
theorem stepOnce_queries_lt (A : Oracle) (P : Prover) {regCap : Nat} (hcap : 0 < regCap)
    (st : MachineState) (hst : ∀ q ∈ st.queries, q < regCap) :
    ∀ q ∈ (stepOnce A P regCap st).queries, q < regCap := by
  unfold stepOnce
  cases st.stack with
  | nil => exact hst
  | cons s rest =>
    cases s with
    | query d a =>
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Nat.mod_lt _ hcap
      · exact hst q hq
    | whileNZ c body =>
      dsimp only
      split_ifs <;> exact hst
    | _ => exact hst

/-- If `0 < regCap` and all initial queries are `< regCap`, then every query made during
`runSteps` is strictly less than `regCap`. -/
theorem runSteps_queries_lt (A : Oracle) (P : Prover) {regCap : Nat} (hcap : 0 < regCap)
    (fuel : Nat) (st : MachineState) (hst : ∀ q ∈ st.queries, q < regCap) :
    ∀ q ∈ (runSteps A P regCap fuel st).queries, q < regCap := by
  induction fuel generalizing st with
  | zero => exact hst
  | succ k ih =>
    rw [runSteps_succ]
    exact ih (stepOnce A P regCap st) (stepOnce_queries_lt A P hcap st hst)

/-- **Query-Hiding Agreement Lemma (single step):** If `A` and `A'` agree on every address in
`(stepOnce A P regCap st).queries`, then `stepOnce A' P regCap st = stepOnce A P regCap st`. -/
theorem stepOnce_agree_of_oracle_eq (A A' : Oracle) (P : Prover) (regCap : Nat)
    (st : MachineState) (h : ∀ q ∈ (stepOnce A P regCap st).queries, A q = A' q) :
    stepOnce A' P regCap st = stepOnce A P regCap st := by
  unfold stepOnce at h ⊢
  cases hst : st.stack with
  | nil => rfl
  | cons s rest =>
    rw [hst] at h
    cases s with
    | query d a =>
      have hmem : st.regs a % regCap ∈ (st.regs a % regCap) :: st.queries := List.mem_cons_self
      have heq := h (st.regs a % regCap) hmem
      simp [heq]
    | _ => rfl

/-- **Query-Hiding Agreement Lemma:** For any adaptive interactive oracle run of arbitrary fuel,
if two oracles `A` and `A'` agree on every address queried during the run under `A`, then the
entire resulting machine state (registers, prover transcript, and query log) is identical under
`A'` and under `A`. -/
theorem runSteps_agree_of_oracle_eq (A A' : Oracle) (P : Prover) (regCap fuel : Nat)
    (st : MachineState)
    (h : ∀ q ∈ (runSteps A P regCap fuel st).queries, A q = A' q) :
    runSteps A' P regCap fuel st = runSteps A P regCap fuel st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ k ih =>
    rw [runSteps_succ, runSteps_succ]
    have h1 : ∀ q ∈ (stepOnce A P regCap st).queries, A q = A' q := fun q hq =>
      h q (by rw [runSteps_succ]; exact runSteps_queries_subset A P regCap k _ hq)
    have hstep := stepOnce_agree_of_oracle_eq A A' P regCap st h1
    rw [hstep]
    exact ih (stepOnce A P regCap st) (by simpa [runSteps_succ] using h)

/-- Standard initial register state for input word `x`, auxiliary witness `w`, random tape `r`,
register modulus `regCap`, and statement `stmt`. -/
def initState (x : Word) (w r regCap : Nat) (stmt : OracleStmt) : MachineState :=
  { stack := [stmt]
    regs := fun k =>
      match k with
      | 0 => wordBits x % regCap
      | 1 => x.length % regCap
      | 2 => w % regCap
      | 3 => r % regCap
      | _ => 0
    hist := []
    queries := [] }

/-- Acceptance predicate extracted from a terminal machine state (`regs 0 % regCap ≠ 0`). -/
def stateAccepts (regCap : Nat) (st : MachineState) : Bool :=
  decide (st.regs 0 % regCap ≠ 0)

/-! ## Section 3: Explicit Bijective Gödel Encoding and Countability -/

/-- Explicit injective Gödel encoding of `OracleStmt` into `Nat` using `Nat.pair`. -/
def encodeStmt : OracleStmt → Nat
  | .skip => Nat.pair 0 0
  | .setConst d v => Nat.pair 1 (Nat.pair d v)
  | .copy d a => Nat.pair 2 (Nat.pair d a)
  | .add d a b => Nat.pair 3 (Nat.pair d (Nat.pair a b))
  | .sub d a b => Nat.pair 4 (Nat.pair d (Nat.pair a b))
  | .mul d a b => Nat.pair 5 (Nat.pair d (Nat.pair a b))
  | .div2 d a => Nat.pair 6 (Nat.pair d a)
  | .mod2 d a => Nat.pair 7 (Nat.pair d a)
  | .pair d a b => Nat.pair 8 (Nat.pair d (Nat.pair a b))
  | .unpairL d a => Nat.pair 9 (Nat.pair d a)
  | .unpairR d a => Nat.pair 10 (Nat.pair d a)
  | .query d a => Nat.pair 11 (Nat.pair d a)
  | .sendRecv d m => Nat.pair 12 (Nat.pair d m)
  | .seq s₁ s₂ => Nat.pair 13 (Nat.pair (encodeStmt s₁) (encodeStmt s₂))
  | .ifZero c sT sE => Nat.pair 14 (Nat.pair c (Nat.pair (encodeStmt sT) (encodeStmt sE)))
  | .whileNZ c body => Nat.pair 15 (Nat.pair c (encodeStmt body))

/-- Left inverse decoding a natural number back into `OracleStmt` (well-founded on `n`). -/
def decodeStmt (n : Nat) : OracleStmt :=
  let (tag, body) := Nat.unpair n
  match tag with
  | 0 => .skip
  | 1 => let (d, v) := Nat.unpair body; .setConst d v
  | 2 => let (d, a) := Nat.unpair body; .copy d a
  | 3 => let (d, ab) := Nat.unpair body; let (a, b) := Nat.unpair ab; .add d a b
  | 4 => let (d, ab) := Nat.unpair body; let (a, b) := Nat.unpair ab; .sub d a b
  | 5 => let (d, ab) := Nat.unpair body; let (a, b) := Nat.unpair ab; .mul d a b
  | 6 => let (d, a) := Nat.unpair body; .div2 d a
  | 7 => let (d, a) := Nat.unpair body; .mod2 d a
  | 8 => let (d, ab) := Nat.unpair body; let (a, b) := Nat.unpair ab; .pair d a b
  | 9 => let (d, a) := Nat.unpair body; .unpairL d a
  | 10 => let (d, a) := Nat.unpair body; .unpairR d a
  | 11 => let (d, a) := Nat.unpair body; .query d a
  | 12 => let (d, m) := Nat.unpair body; .sendRecv d m
  | 13 =>
    if h : body < n then
      let p := Nat.unpair body
      have _ : p.1 < n := lt_of_le_of_lt (Nat.unpair_left_le body) h
      have _ : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le body) h
      .seq (decodeStmt p.1) (decodeStmt p.2)
    else .skip
  | 14 =>
    if h : body < n then
      let p := Nat.unpair body
      have hp2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le body) h
      let q := Nat.unpair p.2
      have _ : q.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
      have _ : q.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
      .ifZero p.1 (decodeStmt q.1) (decodeStmt q.2)
    else .skip
  | 15 =>
    if h : body < n then
      let p := Nat.unpair body
      have _ : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le body) h
      .whileNZ p.1 (decodeStmt p.2)
    else .skip
  | _ => .skip
termination_by n

/-- Helper: `b < Nat.pair (t + 1) b` for every `t, b : Nat`. -/
theorem lt_pair_succ_left (t b : Nat) : b < Nat.pair (t + 1) b := by
  unfold Nat.pair
  split_ifs with h
  · have hb : 1 ≤ b := by omega
    have hbb : b ≤ b * b := Nat.le_mul_self b
    omega
  · have ht : t + 1 ≤ (t + 1) * (t + 1) := Nat.le_mul_self (t + 1)
    omega

/-- Round-trip correctness of the Gödel coding: `decodeStmt (encodeStmt s) = s`. -/
theorem decodeStmt_encodeStmt (s : OracleStmt) : decodeStmt (encodeStmt s) = s := by
  induction s with
  | skip => simp [encodeStmt, decodeStmt]
  | setConst d v => simp [encodeStmt, decodeStmt]
  | copy d a => simp [encodeStmt, decodeStmt]
  | add d a b => simp [encodeStmt, decodeStmt]
  | sub d a b => simp [encodeStmt, decodeStmt]
  | mul d a b => simp [encodeStmt, decodeStmt]
  | div2 d a => simp [encodeStmt, decodeStmt]
  | mod2 d a => simp [encodeStmt, decodeStmt]
  | pair d a b => simp [encodeStmt, decodeStmt]
  | unpairL d a => simp [encodeStmt, decodeStmt]
  | unpairR d a => simp [encodeStmt, decodeStmt]
  | query d a => simp [encodeStmt, decodeStmt]
  | sendRecv d m => simp [encodeStmt, decodeStmt]
  | seq s₁ s₂ ih₁ ih₂ =>
    rw [encodeStmt, decodeStmt]
    have hlt : Nat.pair (encodeStmt s₁) (encodeStmt s₂) <
        Nat.pair 13 (Nat.pair (encodeStmt s₁) (encodeStmt s₂)) :=
      lt_pair_succ_left 12 _
    simp [hlt, ih₁, ih₂]
  | ifZero c sT sE ihT ihE =>
    rw [encodeStmt, decodeStmt]
    have hlt : Nat.pair c (Nat.pair (encodeStmt sT) (encodeStmt sE)) <
        Nat.pair 14 (Nat.pair c (Nat.pair (encodeStmt sT) (encodeStmt sE))) :=
      lt_pair_succ_left 13 _
    simp [hlt, ihT, ihE]
  | whileNZ c body ih =>
    rw [encodeStmt, decodeStmt]
    have hlt : Nat.pair c (encodeStmt body) <
        Nat.pair 15 (Nat.pair c (encodeStmt body)) :=
      lt_pair_succ_left 14 _
    simp [hlt, ih]

/-- `encodeStmt` is injective. -/
theorem encodeStmt_injective : Function.Injective encodeStmt :=
  Function.LeftInverse.injective decodeStmt_encodeStmt

/-- `OracleStmt` is countable via its explicit Gödel encoding `encodeStmt`. -/
instance : Countable OracleStmt :=
  ⟨⟨encodeStmt, encodeStmt_injective⟩⟩

/-- Explicit encoding of `PolyBound` into `Nat`. -/
def encodePolyBound (p : PolyBound) : Nat := Nat.pair p.coeff p.deg

/-- Explicit left inverse of `encodePolyBound`. -/
def decodePolyBound (n : Nat) : PolyBound :=
  ⟨(Nat.unpair n).1, (Nat.unpair n).2⟩

/-- Round-trip correctness of `encodePolyBound`. -/
@[simp] theorem decodePolyBound_encodePolyBound (p : PolyBound) :
    decodePolyBound (encodePolyBound p) = p := by
  simp [encodePolyBound, decodePolyBound]

/-- `PolyBound` is countable. -/
instance : Countable PolyBound :=
  ⟨⟨encodePolyBound, Function.LeftInverse.injective decodePolyBound_encodePolyBound⟩⟩

/-! ## Section 4: Concrete Relativized Classes `co-NP^A`, `PSPACE^A`, and `IP^A` -/

/-- A concrete polynomial-time deterministic `co-NP^A` verifier checking universal witnesses
`y < 2 ^ witPoly.eval n` within `timePoly.eval n` steps and `spacePoly.eval n`-bit registers. -/
structure OracleCoNPVerifier where
  -- Verifier program body.
  stmt : OracleStmt
  -- Polynomial step budget.
  timePoly : PolyBound
  -- Polynomial witness bit-length bound.
  witPoly : PolyBound
  -- Polynomial register bit-width bound (strictly exceeding `witPoly` so witnesses fit).
  spacePoly : PolyBound

/-- Runs an `OracleCoNPVerifier` deterministically on `(A, x, y)`. -/
def OracleCoNPVerifier.run (V : OracleCoNPVerifier) (A : Oracle) (x : Word) (y : Nat) :
    MachineState :=
  let n := x.length
  let cap := 2 ^ V.spacePoly.eval n
  runSteps A dummyProver cap (V.timePoly.eval n) (initState x y 0 cap V.stmt)

/-- Boolean output of `V` on `(A, x, y)`. -/
def OracleCoNPVerifier.accepts (V : OracleCoNPVerifier) (A : Oracle) (x : Word) (y : Nat) :
    Bool :=
  stateAccepts (2 ^ V.spacePoly.eval x.length) (V.run A x y)

/-- A language `L` belongs to `co-NP^A` if some cleanly-halting polynomial-time deterministic
oracle verifier `V` with witness-fitting space satisfies
`L x = true ↔ ∀ y < 2 ^ wLen(|x|), V^A(x, y) = true`. -/
def InCoNPA (A : Oracle) (L : Lang) : Prop :=
  ∃ V : OracleCoNPVerifier,
    (∀ n : Nat, V.witPoly.eval n < V.spacePoly.eval n) ∧
    (∀ (x : Word) (y : Nat), y < 2 ^ V.witPoly.eval x.length →
      (V.run A x y).stack = []) ∧
    (∀ x : Word, L x = true ↔
      ∀ y : Nat, y < 2 ^ V.witPoly.eval x.length → V.accepts A x y = true)

/-- A concrete deterministic polynomial-space oracle machine (`PSPACE^A`) whose registers stay
strictly below `2 ^ spacePoly.eval n` and which halts within `2 ^ timeExpPoly.eval n` steps. -/
structure OraclePSPACEMachine where
  -- Deterministic oracle program body.
  stmt : OracleStmt
  -- Polynomial space bound (register bit-width).
  spacePoly : PolyBound
  -- Polynomial exponent for step budget `2 ^ timeExpPoly.eval n`.
  timeExpPoly : PolyBound

/-- Runs a `PSPACE^A` machine deterministically on `(A, x)`. -/
def OraclePSPACEMachine.run (M : OraclePSPACEMachine) (A : Oracle) (x : Word) : MachineState :=
  let n := x.length
  let cap := 2 ^ M.spacePoly.eval n
  runSteps A dummyProver cap (2 ^ M.timeExpPoly.eval n) (initState x 0 0 cap M.stmt)

/-- Boolean decision output of a `PSPACE^A` machine on `(A, x)`. -/
def OraclePSPACEMachine.accepts (M : OraclePSPACEMachine) (A : Oracle) (x : Word) : Bool :=
  stateAccepts (2 ^ M.spacePoly.eval x.length) (M.run A x)

/-- A language `L` belongs to `PSPACE^A` if some concrete polynomial-space oracle machine decides
`L` on all inputs `x`. -/
def InPSPACEA (A : Oracle) (L : Lang) : Prop :=
  ∃ M : OraclePSPACEMachine, ∀ x : Word, M.accepts A x = L x

/-- A concrete polynomial-time private-coin multi-round interactive proof verifier (`IP^A`) with
explicit polynomial step/query budget, randomness bit-length, and register bit-width. -/
structure OracleIPVerifier where
  -- Verifier program body (may interleave adaptive oracle queries and prover messages).
  stmt : OracleStmt
  -- Polynomial step and oracle-query budget `q(n) = timePoly.eval n`.
  timePoly : PolyBound
  -- Polynomial number of random coin flips `randPoly.eval n`.
  randPoly : PolyBound
  -- Polynomial register bit-width `spacePoly.eval n` (bounding all query addresses `< 2^W`).
  spacePoly : PolyBound

/-- Explicit encoding of `OracleIPVerifier` into `Nat`. -/
def encodeIPVerifier (V : OracleIPVerifier) : Nat :=
  Nat.pair (encodeStmt V.stmt)
    (Nat.pair (encodePolyBound V.timePoly)
      (Nat.pair (encodePolyBound V.randPoly) (encodePolyBound V.spacePoly)))

/-- Explicit left inverse of `encodeIPVerifier`. -/
def decodeIPVerifier (n : Nat) : OracleIPVerifier :=
  let p := Nat.unpair n
  let q := Nat.unpair p.2
  let r := Nat.unpair q.2
  ⟨decodeStmt p.1, decodePolyBound q.1, decodePolyBound r.1, decodePolyBound r.2⟩

/-- Round-trip correctness of `encodeIPVerifier`. -/
@[simp] theorem decodeIPVerifier_encodeIPVerifier (V : OracleIPVerifier) :
    decodeIPVerifier (encodeIPVerifier V) = V := by
  cases V
  simp [encodeIPVerifier, decodeIPVerifier, decodeStmt_encodeStmt]

/-- `OracleIPVerifier` is constructively countable. -/
instance : Countable OracleIPVerifier :=
  ⟨⟨encodeIPVerifier, Function.LeftInverse.injective decodeIPVerifier_encodeIPVerifier⟩⟩

/-- Runs `V` on oracle `A`, input `x`, random coin tape `r`, and prover `P`. -/
def OracleIPVerifier.run (V : OracleIPVerifier) (A : Oracle) (x : Word)
    (r : Nat) (P : Prover) : MachineState :=
  let n := x.length
  let cap := 2 ^ V.spacePoly.eval n
  runSteps A P cap (V.timePoly.eval n) (initState x 0 r cap V.stmt)

/-- Boolean acceptance decision of `V` on `(A, x, r, P)`. -/
def OracleIPVerifier.accepts (V : OracleIPVerifier) (A : Oracle) (x : Word)
    (r : Nat) (P : Prover) : Bool :=
  stateAccepts (2 ^ V.spacePoly.eval x.length) (V.run A x r P)

/-- Exact number of random coin tapes `r < 2 ^ randPoly.eval x.length` on which `V` accepts
`(A, x)` when interacting with prover `P`. -/
def OracleIPVerifier.accCount (V : OracleIPVerifier) (A : Oracle) (x : Word)
    (P : Prover) : Nat :=
  ((Finset.range (2 ^ V.randPoly.eval x.length)).filter
    (fun r => V.accepts A x r P = true)).card

/-- `V` succeeds on `(A, x)` for target Boolean `b` with `(2/3, 1/3)` completeness/soundness:
if `b = true`, some unbounded prover achieves acceptance rate `≥ 2/3`; if `b = false`, every
prover achieves acceptance rate `≤ 1/3`. -/
def OracleIPVerifier.succeedsAt (V : OracleIPVerifier) (A : Oracle) (x : Word)
    (b : Bool) : Prop :=
  let R := 2 ^ V.randPoly.eval x.length
  if b = true then
    ∃ P : Prover, 2 * R ≤ 3 * V.accCount A x P
  else
    ∀ P : Prover, 3 * V.accCount A x P ≤ R

/-- `V` decides language `L` relative to oracle `A` iff it succeeds on every input word `x`. -/
def OracleIPVerifier.decides (V : OracleIPVerifier) (A : Oracle) (L : Lang) : Prop :=
  ∀ x : Word, V.succeedsAt A x (L x)

/-- A language `L` belongs to `IP^A` if some concrete `OracleIPVerifier` decides `L` relative
to `A`. -/
def InIPA (A : Oracle) (L : Lang) : Prop :=
  ∃ V : OracleIPVerifier, V.decides A L

/-! ### General Compilation `co-NP^A ⊆ PSPACE^A` -/

/-- Shifts every register index referenced by `s` upward by `offset`. -/
def shiftRegs (offset : Nat) : OracleStmt → OracleStmt
  | .skip => .skip
  | .setConst d v => .setConst (offset + d) v
  | .copy d a => .copy (offset + d) (offset + a)
  | .add d a b => .add (offset + d) (offset + a) (offset + b)
  | .sub d a b => .sub (offset + d) (offset + a) (offset + b)
  | .mul d a b => .mul (offset + d) (offset + a) (offset + b)
  | .div2 d a => .div2 (offset + d) (offset + a)
  | .mod2 d a => .mod2 (offset + d) (offset + a)
  | .pair d a b => .pair (offset + d) (offset + a) (offset + b)
  | .unpairL d a => .unpairL (offset + d) (offset + a)
  | .unpairR d a => .unpairR (offset + d) (offset + a)
  | .query d a => .query (offset + d) (offset + a)
  | .sendRecv d m => .sendRecv (offset + d) (offset + m)
  | .seq s₁ s₂ => .seq (shiftRegs offset s₁) (shiftRegs offset s₂)
  | .ifZero c sT sE => .ifZero (offset + c) (shiftRegs offset sT) (shiftRegs offset sE)
  | .whileNZ c body => .whileNZ (offset + c) (shiftRegs offset body)

/-- Maximum register index referenced anywhere in `s` (at least `3`). -/
def maxReg : OracleStmt → Nat
  | .skip => 3
  | .setConst d _ => max d 3
  | .copy d a => max (max d a) 3
  | .add d a b => max (max d (max a b)) 3
  | .sub d a b => max (max d (max a b)) 3
  | .mul d a b => max (max d (max a b)) 3
  | .div2 d a => max (max d a) 3
  | .mod2 d a => max (max d a) 3
  | .pair d a b => max (max d (max a b)) 3
  | .unpairL d a => max (max d a) 3
  | .unpairR d a => max (max d a) 3
  | .query d a => max (max d a) 3
  | .sendRecv d m => max (max d m) 3
  | .seq s₁ s₂ => max (maxReg s₁) (maxReg s₂)
  | .ifZero c sT sE => max c (max (maxReg sT) (maxReg sE))
  | .whileNZ c body => max c (maxReg body)

/-- Every `OracleStmt` has `3 ≤ maxReg s`. -/
theorem three_le_maxReg (s : OracleStmt) : 3 ≤ maxReg s := by
  induction s with
  | seq _ _ ih1 _ => simp [maxReg]; omega
  | ifZero _ _ _ ih1 _ => simp [maxReg]; omega
  | whileNZ _ _ ih => simp [maxReg]; omega
  | _ => simp [maxReg]

/-- Program zeroing out registers `base, base + 1, ..., base + k - 1`. -/
def clearRange (base : Nat) : Nat → OracleStmt
  | 0 => .skip
  | k + 1 => .seq (.setConst (base + k) 0) (clearRange base k)

/-- Framing helper for deterministic (`dummyProver`) runs: `stepOnce` on a shifted stack
`stk.map (shiftRegs off) ++ tail` preserves all registers `< off` and simulates `stepOnce` on
`stk` in registers `off + k` (independent of `hist`). -/
theorem stepOnce_shiftRegs_bounded (A : Oracle) (cap off bound : Nat)
    (st st' : MachineState) (tail : List OracleStmt)
    (hstk : st'.stack = st.stack.map (shiftRegs off) ++ tail)
    (hbound : ∀ s ∈ st.stack, maxReg s ≤ bound)
    (hreg : ∀ k ≤ bound, st'.regs (off + k) = st.regs k)
    (hne : st.stack ≠ []) :
    let u := stepOnce A dummyProver cap st
    let u' := stepOnce A dummyProver cap st'
    u'.stack = u.stack.map (shiftRegs off) ++ tail ∧
    (∀ s ∈ u.stack, maxReg s ≤ bound) ∧
    (∀ k ≤ bound, u'.regs (off + k) = u.regs k) ∧
    (∀ j < off, u'.regs j = st'.regs j) := by
  cases h : st.stack with
  | nil => exact absurd h hne
  | cons s rest =>
    have hstk' : st'.stack = shiftRegs off s :: (rest.map (shiftRegs off) ++ tail) := by
      simpa [h] using hstk
    have hsB : maxReg s ≤ bound := hbound s (by simp [h])
    have hrestB : ∀ t ∈ rest, maxReg t ≤ bound := fun t ht => hbound t (by simp [h, ht])
    have hwr : ∀ (d val : Nat),
        (st'.writeReg cap (off + d) val (rest.map (shiftRegs off) ++ tail)).stack =
          (st.writeReg cap d val rest).stack.map (shiftRegs off) ++ tail ∧
        (∀ t ∈ (st.writeReg cap d val rest).stack, maxReg t ≤ bound) ∧
        (∀ k ≤ bound,
          (st'.writeReg cap (off + d) val (rest.map (shiftRegs off) ++ tail)).regs (off + k) =
            (st.writeReg cap d val rest).regs k) ∧
        (∀ j < off,
          (st'.writeReg cap (off + d) val (rest.map (shiftRegs off) ++ tail)).regs j =
            st'.regs j) := by
      intro d val
      refine ⟨rfl, hrestB, ?_, ?_⟩
      · intro k hk
        simp only [MachineState.writeReg, Function.update_apply]
        by_cases hkd : k = d
        · subst hkd; simp
        · have _ : off + k ≠ off + d := by omega
          simp [hkd, hreg k hk]
      · intro j hj
        have hne' : j ≠ off + d := by omega
        simp [MachineState.writeReg, hne']
    cases s with
    | skip =>
      refine ⟨by simp [stepOnce, h, hstk', shiftRegs], by simpa [stepOnce, h] using hrestB,
        fun k hk => by simpa [stepOnce, h, hstk', shiftRegs] using hreg k hk,
        fun _ _ => by simp [stepOnce, hstk', shiftRegs]⟩
    | setConst d v =>
      simpa [stepOnce, h, hstk', shiftRegs] using hwr d v
    | copy d a =>
      have ha : a ≤ bound := by simp [maxReg] at hsB; omega
      simpa [stepOnce, h, hstk', shiftRegs, hreg a ha] using hwr d (st.regs a)
    | add d a b =>
      have ha : a ≤ bound := by simp [maxReg] at hsB; omega
      have hb : b ≤ bound := by simp [maxReg] at hsB; omega
      simpa [stepOnce, h, hstk', shiftRegs, hreg a ha, hreg b hb] using
        hwr d (st.regs a + st.regs b)
    | sub d a b =>
      have ha : a ≤ bound := by simp [maxReg] at hsB; omega
      have hb : b ≤ bound := by simp [maxReg] at hsB; omega
      simpa [stepOnce, h, hstk', shiftRegs, hreg a ha, hreg b hb] using
        hwr d (st.regs a - st.regs b)
    | mul d a b =>
      have ha : a ≤ bound := by simp [maxReg] at hsB; omega
      have hb : b ≤ bound := by simp [maxReg] at hsB; omega
      simpa [stepOnce, h, hstk', shiftRegs, hreg a ha, hreg b hb] using
        hwr d (st.regs a * st.regs b)
    | div2 d a =>
      have ha : a ≤ bound := by simp [maxReg] at hsB; omega
      simpa [stepOnce, h, hstk', shiftRegs, hreg a ha] using hwr d (st.regs a / 2)
    | mod2 d a =>
      have ha : a ≤ bound := by simp [maxReg] at hsB; omega
      simpa [stepOnce, h, hstk', shiftRegs, hreg a ha] using hwr d (st.regs a % 2)
    | pair d a b =>
      have ha : a ≤ bound := by simp [maxReg] at hsB; omega
      have hb : b ≤ bound := by simp [maxReg] at hsB; omega
      simpa [stepOnce, h, hstk', shiftRegs, hreg a ha, hreg b hb] using
        hwr d (Nat.pair (st.regs a) (st.regs b))
    | unpairL d a =>
      have ha : a ≤ bound := by simp [maxReg] at hsB; omega
      simpa [stepOnce, h, hstk', shiftRegs, hreg a ha] using hwr d (Nat.unpair (st.regs a)).1
    | unpairR d a =>
      have ha : a ≤ bound := by simp [maxReg] at hsB; omega
      simpa [stepOnce, h, hstk', shiftRegs, hreg a ha] using hwr d (Nat.unpair (st.regs a)).2
    | query d a =>
      have ha : a ≤ bound := by simp [maxReg] at hsB; omega
      refine ⟨by simp [stepOnce, h, hstk', shiftRegs],
        by simpa [stepOnce, h] using hrestB, ?_, ?_⟩
      · intro k hk
        simp only [stepOnce, h, hstk', shiftRegs, Function.update_apply, hreg a ha]
        by_cases hkd : k = d
        · subst hkd; simp
        · have _ : off + k ≠ off + d := by omega
          simp [hkd, hreg k hk]
      · intro j hj
        have hne' : j ≠ off + d := by omega
        simp [stepOnce, hstk', shiftRegs, hne']
    | sendRecv d m =>
      refine ⟨by simp [stepOnce, h, hstk', shiftRegs],
        by simpa [stepOnce, h] using hrestB, ?_, ?_⟩
      · intro k hk
        simp only [stepOnce, h, hstk', shiftRegs, Function.update_apply, dummyProver]
        by_cases hkd : k = d
        · subst hkd; simp
        · have _ : off + k ≠ off + d := by omega
          simp [hkd, hreg k hk]
      · intro j hj
        have hne' : j ≠ off + d := by omega
        simp [stepOnce, hstk', shiftRegs, hne']
    | seq s₁ s₂ =>
      simp only [maxReg] at hsB
      refine ⟨by simp [stepOnce, h, hstk', shiftRegs], ?_,
        fun k hk => by simpa [stepOnce, h, hstk', shiftRegs] using hreg k hk,
        fun _ _ => by simp [stepOnce, hstk', shiftRegs]⟩
      intro t ht
      simp only [stepOnce, h, List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · omega
      · omega
      · exact hrestB t ht
    | ifZero c sT sE =>
      simp only [maxReg] at hsB
      have hc : c ≤ bound := by omega
      simp only [stepOnce, h, hstk', shiftRegs, hreg c hc]
      split_ifs
      · refine ⟨rfl, ?_, hreg, fun _ _ => trivial⟩
        intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · omega
        · exact hrestB t ht
      · refine ⟨rfl, ?_, hreg, fun _ _ => trivial⟩
        intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · omega
        · exact hrestB t ht
    | whileNZ c body =>
      simp only [maxReg] at hsB
      have hc : c ≤ bound := by omega
      simp only [stepOnce, h, hstk', shiftRegs, hreg c hc]
      split_ifs
      · exact ⟨rfl, hrestB, hreg, fun _ _ => rfl⟩
      · refine ⟨rfl, ?_, hreg, fun _ _ => rfl⟩
        intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | rfl | ht
        · omega
        · simp [maxReg]; omega
        · exact hrestB t ht

/-- Multi-step framing theorem for `shiftRegs` under `dummyProver`: if `st` halts within `fuel`
steps, then there exists `t ≤ fuel` such that `runSteps` executes the shifted program cleanly
down to `tail`, preserving all registers `< off` and matching `u.regs k` for every `k ≤ bound`. -/
theorem runSteps_shiftRegs_halts (A : Oracle) (cap off bound fuel : Nat)
    (st st' : MachineState) (tail : List OracleStmt)
    (hstk : st'.stack = st.stack.map (shiftRegs off) ++ tail)
    (hbound : ∀ s ∈ st.stack, maxReg s ≤ bound)
    (hreg : ∀ k ≤ bound, st'.regs (off + k) = st.regs k)
    (hhalt : (runSteps A dummyProver cap fuel st).stack = []) :
    ∃ t ≤ fuel,
      let u := runSteps A dummyProver cap fuel st
      let u' := runSteps A dummyProver cap t st'
      u'.stack = tail ∧
      (∀ k ≤ bound, u'.regs (off + k) = u.regs k) ∧
      (∀ j < off, u'.regs j = st'.regs j) := by
  induction fuel generalizing st st' with
  | zero =>
    refine ⟨0, le_rfl, ?_, hreg, fun _ _ => rfl⟩
    simp [runSteps_zero] at hhalt
    simpa [hhalt] using hstk
  | succ f ih =>
    by_cases hne : st.stack = []
    · refine ⟨0, Nat.zero_le _, ?_, ?_, fun _ _ => rfl⟩
      · simpa [hne] using hstk
      · intro k hk
        rw [runSteps_halted A dummyProver cap (f + 1) st hne]
        exact hreg k hk
    · have h1 := stepOnce_shiftRegs_bounded A cap off bound st st' tail hstk hbound hreg hne
      obtain ⟨t, ht, hst_eq, hreg_eq, hlow_eq⟩ :=
        ih (stepOnce A dummyProver cap st) (stepOnce A dummyProver cap st')
          h1.1 h1.2.1 h1.2.2.1 (by simpa [runSteps_succ] using hhalt)
      refine ⟨t + 1, Nat.succ_le_succ ht, ?_, ?_, ?_⟩
      · simpa [runSteps_succ] using hst_eq
      · intro k hk
        simpa [runSteps_succ] using hreg_eq k hk
      · intro j hj
        rw [runSteps_succ, hlow_eq j hj, h1.2.2.2 j hj]

/-- Executing `clearRange base k` takes `2 * k + 1` steps, zeros registers `base .. base + k - 1`,
and preserves all other registers. -/
theorem runSteps_clearRange (A : Oracle) (P : Prover) (cap base k : Nat)
    (st : MachineState) (tail : List OracleStmt)
    (hstk : st.stack = clearRange base k :: tail) :
    let u := runSteps A P cap (2 * k + 1) st
    u.stack = tail ∧
    (∀ j, base ≤ j → j < base + k → u.regs j = 0) ∧
    (∀ j, (j < base ∨ base + k ≤ j) → u.regs j = st.regs j) ∧
    u.hist = st.hist := by
  induction k generalizing st with
  | zero =>
    refine ⟨by simp [clearRange, stepOnce, hstk, runSteps_succ],
      fun _ hj1 hj2 => by omega,
      fun _ _ => by simp [clearRange, stepOnce, hstk, runSteps_succ],
      by simp [clearRange, stepOnce, hstk, runSteps_succ]⟩
  | succ m ih =>
    have hstep1 : stepOnce A P cap st =
        { st with stack := .setConst (base + m) 0 :: clearRange base m :: tail } := by
      simp [clearRange, stepOnce, hstk]
    let st2 := stepOnce A P cap (stepOnce A P cap st)
    have hstep2 : st2 =
        { st with
          stack := clearRange base m :: tail
          regs := Function.update st.regs (base + m) (0 % cap) } := by
      dsimp only [st2]
      rw [hstep1]
      simp [stepOnce, MachineState.writeReg]
    have hrun : runSteps A P cap (2 * (m + 1) + 1) st =
        runSteps A P cap (2 * m + 1) st2 := by
      have heq : 2 * (m + 1) + 1 = 1 + (1 + (2 * m + 1)) := by omega
      rw [heq, runSteps_add, runSteps_add]
      rfl
    have hih := ih st2 (by simp [hstep2])
    rw [hrun]
    refine ⟨hih.1, ?_, ?_, by simpa [hstep2] using hih.2.2.2⟩
    · intro j hj1 hj2
      by_cases hjm : j < base + m
      · exact hih.2.1 j hj1 hjm
      · have hjeq : j = base + m := by omega
        subst hjeq
        rw [hih.2.2.1 (base + m) (Or.inr le_rfl)]
        simp [hstep2]
    · intro j hj
      have hne : j ≠ base + m := by omega
      rw [hih.2.2.1 j (by omega)]
      simp [hstep2, hne]

/-- Program computing `regs dst := 2 ^ (regs expReg)` using scratch counter `cntReg` and constant
register `oneReg`. -/
def pow2Prog (dst expReg cntReg oneReg : Nat) : OracleStmt :=
  .seq (.setConst dst 1)
    (.seq (.setConst oneReg 1)
      (.seq (.copy cntReg expReg)
        (.whileNZ cntReg
          (.seq (.add dst dst dst) (.sub cntReg cntReg oneReg)))))

/-- Exact execution lemma for `pow2Prog`: assuming distinct registers and `2 ^ e < cap`,
`pow2Prog` completes in `4 * e + 7` steps and stores `2 ^ e` in `dst`. -/
theorem runSteps_pow2Prog (A : Oracle) (P : Prover) (cap dst expReg cntReg oneReg : Nat)
    (hde : dst ≠ expReg) (hdc : dst ≠ cntReg) (hdo : dst ≠ oneReg)
    (_hec : expReg ≠ cntReg) (heo : expReg ≠ oneReg) (hco : cntReg ≠ oneReg)
    (st : MachineState) (tail : List OracleStmt)
    (hstk : st.stack = pow2Prog dst expReg cntReg oneReg :: tail)
    (e : Nat) (he : st.regs expReg = e) (hcap : 2 ^ e < cap) :
    let u := runSteps A P cap (4 * e + 7) st
    u.stack = tail ∧
    u.regs dst = 2 ^ e ∧
    (∀ j, j ≠ dst → j ≠ cntReg → j ≠ oneReg → u.regs j = st.regs j) ∧
    u.regs oneReg = 1 := by
  have hcap1 : 1 < cap := lt_of_le_of_lt Nat.one_le_two_pow hcap
  have he_lt : e < cap := lt_of_lt_of_le Nat.lt_two_pow_self (le_of_lt hcap)
  let body := OracleStmt.seq (.add dst dst dst) (.sub cntReg cntReg oneReg)
  let st1 := runSteps A P cap 6 st
  have hst1 : st1 =
      { st with
        stack := .whileNZ cntReg body :: tail
        regs := Function.update (Function.update (Function.update st.regs dst 1) oneReg 1)
          cntReg e } := by
    have hmod1 : 1 % cap = 1 := Nat.mod_eq_of_lt hcap1
    have hmode : e % cap = e := Nat.mod_eq_of_lt he_lt
    simp only [st1, pow2Prog, body, runSteps_succ, runSteps_zero, stepOnce, hstk,
      MachineState.writeReg, Function.update_apply, hde, hdc, hdo, heo, hco,
      hde.symm, hdc.symm, hdo.symm, heo.symm, hco.symm, ↓reduceIte, he, hmod1, hmode]
  have hloop : ∀ (k : Nat) (s : MachineState) (v : Nat),
      s.stack = .whileNZ cntReg body :: tail →
      s.regs cntReg = k → s.regs dst = v → s.regs oneReg = 1 →
      v * 2 ^ k < cap → k < cap →
      let w := runSteps A P cap (4 * k + 1) s
      w.stack = tail ∧ w.regs dst = v * 2 ^ k ∧
      (∀ j, j ≠ dst → j ≠ cntReg → w.regs j = s.regs j) ∧ w.hist = s.hist := by
    intro k
    induction k with
    | zero =>
      intro s v hs hc hd _ _ _
      simp [runSteps_succ, runSteps_zero, stepOnce, hs, hc, hd]
    | succ m ih =>
      intro s v hs hc hd ho hvcap hmcap
      have hne0 : (m + 1) % cap ≠ 0 := by rw [Nat.mod_eq_of_lt hmcap]; omega
      have hv2 : v + v < cap := by
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have h2 : v + v = v * 2 := by ring
        have h3 : v * 2 ≤ v * (2 * 2 ^ m) := Nat.mul_le_mul_left v (by omega)
        have h4 : v * (2 * 2 ^ m) = v * 2 ^ (m + 1) := by rw [pow_succ']
        omega
      have hm_lt : m < cap := by omega
      let s1 := runSteps A P cap 4 s
      have hs1 : s1 =
          { s with
            stack := .whileNZ cntReg body :: tail
            regs := Function.update (Function.update s.regs dst (v + v)) cntReg m } := by
        have hmodv : (v + v) % cap = v + v := Nat.mod_eq_of_lt hv2
        have hmodm : m % cap = m := Nat.mod_eq_of_lt hm_lt
        simp only [s1, body, runSteps_succ, runSteps_zero, stepOnce, hs, hc, hne0, ↓reduceIte,
          MachineState.writeReg, Function.update_apply, hd, ho, hdc, hdo, hco,
          hdc.symm, hdo.symm, hco.symm, hmodv, Nat.add_sub_cancel, hmodm]
      have hrun : runSteps A P cap (4 * (m + 1) + 1) s =
          runSteps A P cap (4 * m + 1) s1 := by
        have heq : 4 * (m + 1) + 1 = 4 + (4 * m + 1) := by omega
        rw [heq, runSteps_add]
      have hv2pow : (v + v) * 2 ^ m = v * 2 ^ (m + 1) := by rw [pow_succ']; ring
      have hih := ih s1 (v + v) (by rw [hs1]) (by rw [hs1]; simp)
        (by rw [hs1]; simp [hdc]) (by rw [hs1]; simp [hdo.symm, hco.symm, ho])
        (by rwa [hv2pow]) hm_lt
      rw [hrun]
      refine ⟨hih.1, by rw [hih.2.1, hv2pow], ?_, by rw [hih.2.2.2, hs1]⟩
      intro j hj1 hj2
      rw [hih.2.2.1 j hj1 hj2, hs1]
      simp [hj1, hj2]
  have htot : runSteps A P cap (4 * e + 7) st = runSteps A P cap (4 * e + 1) st1 := by
    have heq : 4 * e + 7 = 6 + (4 * e + 1) := by omega
    rw [heq, runSteps_add]
  have hres := hloop e st1 1 (by rw [hst1]) (by rw [hst1]; simp)
    (by rw [hst1]; simp [hdc, hdo]) (by rw [hst1]; simp [hco.symm])
    (by simpa using hcap) he_lt
  rw [htot]
  refine ⟨hres.1, by simpa using hres.2.1, ?_, ?_⟩
  · intro j hj1 hj2 hj3
    rw [hres.2.2.1 j hj1 hj2, hst1]
    simp [hj1, hj2, hj3]
  · rw [hres.2.2.1 oneReg hdo.symm hco.symm, hst1]
    simp [hco.symm]

/-- Program computing `regs dst := p.eval (regs nReg)` (i.e.,
`(p.coeff + 1) * (n + 2) ^ p.deg + p.deg + n + 2`) using scratch registers `baseReg`, `cntReg`,
`oneReg`, `tmpReg`. -/
def polyEvalProg (p : PolyBound) (dst nReg baseReg cntReg oneReg tmpReg : Nat) : OracleStmt :=
  .seq (.setConst oneReg 1)
    (.seq (.setConst tmpReg 2)
      (.seq (.add baseReg nReg tmpReg)
        (.seq (.setConst dst 1)
          (.seq (.setConst cntReg p.deg)
            (.seq (.whileNZ cntReg
                (.seq (.mul dst dst baseReg) (.sub cntReg cntReg oneReg)))
              (.seq (.setConst tmpReg (p.coeff + 1))
                (.seq (.mul dst dst tmpReg)
                  (.seq (.setConst tmpReg p.deg)
                    (.seq (.add dst dst tmpReg)
                      (.seq (.add dst dst nReg)
                        (.seq (.setConst tmpReg 2)
                          (.add dst dst tmpReg))))))))))))

/-- Exact execution lemma for `polyEvalProg`: assuming distinct registers and `p.eval n < cap`,
`polyEvalProg` completes in `4 * p.deg + 25` steps and stores `p.eval n` in `dst`. -/
theorem runSteps_polyEvalProg (A : Oracle) (P : Prover) (cap : Nat) (p : PolyBound)
    (dst nReg baseReg cntReg oneReg tmpReg : Nat)
    (h1 : dst ≠ nReg) (h2 : dst ≠ baseReg) (h3 : dst ≠ cntReg) (h4 : dst ≠ oneReg)
    (h5 : dst ≠ tmpReg) (h6 : nReg ≠ baseReg) (h7 : nReg ≠ cntReg) (h8 : nReg ≠ oneReg)
    (h9 : nReg ≠ tmpReg) (h10 : baseReg ≠ cntReg) (h11 : baseReg ≠ oneReg)
    (_h12 : baseReg ≠ tmpReg) (h13 : cntReg ≠ oneReg) (_h14 : cntReg ≠ tmpReg)
    (h15 : oneReg ≠ tmpReg)
    (st : MachineState) (tail : List OracleStmt)
    (hstk : st.stack = polyEvalProg p dst nReg baseReg cntReg oneReg tmpReg :: tail)
    (n : Nat) (hn : st.regs nReg = n) (hcap_eval : p.eval n < cap) :
    let u := runSteps A P cap (4 * p.deg + 25) st
    u.stack = tail ∧
    u.regs dst = p.eval n ∧
    (∀ j, j ≠ dst → j ≠ baseReg → j ≠ cntReg → j ≠ oneReg → j ≠ tmpReg →
      u.regs j = st.regs j) ∧
    u.hist = st.hist := by
  have hcap2 : 2 < cap := lt_of_le_of_lt (p.two_le_eval n) hcap_eval
  have hcap1 : 1 < cap := by omega
  have hcap_n2 : n + 2 < cap := by unfold PolyBound.eval at hcap_eval; omega
  have hcap_d : p.deg < cap := lt_trans (p.deg_lt_eval n) hcap_eval
  have hcap_c : p.coeff + 1 < cap := lt_trans (p.coeff_succ_lt_eval n) hcap_eval
  have hcap_pow : (n + 2) ^ p.deg < cap := lt_trans (p.pow_lt_eval n) hcap_eval
  let body := OracleStmt.seq (.mul dst dst baseReg) (.sub cntReg cntReg oneReg)
  let post : OracleStmt :=
    .seq (.setConst tmpReg (p.coeff + 1))
      (.seq (.mul dst dst tmpReg)
        (.seq (.setConst tmpReg p.deg)
          (.seq (.add dst dst tmpReg)
            (.seq (.add dst dst nReg)
              (.seq (.setConst tmpReg 2)
                (.add dst dst tmpReg))))))
  -- 11 prefix steps before whileNZ
  let st0 := runSteps A P cap 11 st
  have hst0 : st0 =
      { st with
        stack := .whileNZ cntReg body :: post :: tail
        regs := Function.update (Function.update (Function.update
          (Function.update (Function.update st.regs oneReg 1) tmpReg 2)
            baseReg (n + 2)) dst 1) cntReg p.deg } := by
    have hm1 : 1 % cap = 1 := Nat.mod_eq_of_lt hcap1
    have hm2 : 2 % cap = 2 := Nat.mod_eq_of_lt hcap2
    have hmn2 : (n + 2) % cap = n + 2 := Nat.mod_eq_of_lt hcap_n2
    have hmd : p.deg % cap = p.deg := Nat.mod_eq_of_lt hcap_d
    simp only [st0, polyEvalProg, body, post, runSteps_succ, runSteps_zero, stepOnce, hstk,
      MachineState.writeReg, Function.update_apply, hn,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13, h15,
      h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm,
      h10.symm, h11.symm, h13.symm, h15.symm, ↓reduceIte,
      hm1, hm2, hmn2, hmd]
  have hloop : ∀ (k : Nat) (s : MachineState) (v : Nat),
      s.stack = .whileNZ cntReg body :: post :: tail →
      s.regs cntReg = k → s.regs dst = v → s.regs baseReg = n + 2 → s.regs oneReg = 1 →
      v * (n + 2) ^ k < cap → k < cap →
      let w := runSteps A P cap (4 * k + 1) s
      w.stack = post :: tail ∧ w.regs dst = v * (n + 2) ^ k ∧
      (∀ j, j ≠ dst → j ≠ cntReg → w.regs j = s.regs j) ∧ w.hist = s.hist := by
    intro k
    induction k with
    | zero =>
      intro s v hs hc hd _ _ _ _
      simp [runSteps_succ, runSteps_zero, stepOnce, hs, hc, hd]
    | succ m ih =>
      intro s v hs hc hd hb ho hvcap hmcap
      have hne0 : (m + 1) % cap ≠ 0 := by rw [Nat.mod_eq_of_lt hmcap]; omega
      have hvb : v * (n + 2) < cap := by
        have h1pow : 1 ≤ (n + 2) ^ m := Nat.one_le_pow m (n + 2) (by omega)
        have hle : v * (n + 2) ≤ v * (n + 2) * (n + 2) ^ m := Nat.le_mul_of_pos_right _ h1pow
        have heq : v * (n + 2) * (n + 2) ^ m = v * (n + 2) ^ (m + 1) := by rw [pow_succ']; ring
        omega
      have hm_lt : m < cap := by omega
      let s1 := runSteps A P cap 4 s
      have hs1 : s1 =
          { s with
            stack := .whileNZ cntReg body :: post :: tail
            regs := Function.update (Function.update s.regs dst (v * (n + 2))) cntReg m } := by
        have hmodv : (v * (n + 2)) % cap = v * (n + 2) := Nat.mod_eq_of_lt hvb
        have hmodm : m % cap = m := Nat.mod_eq_of_lt hm_lt
        simp only [s1, body, runSteps_succ, runSteps_zero, stepOnce, hs, hc, hne0, ↓reduceIte,
          MachineState.writeReg, Function.update_apply, hd, hb, ho,
          h2, h3, h4, h10, h13, h2.symm, h3.symm, h4.symm, h10.symm, h13.symm,
          hmodv, Nat.add_sub_cancel, hmodm]
      have hrun : runSteps A P cap (4 * (m + 1) + 1) s =
          runSteps A P cap (4 * m + 1) s1 := by
        have heq : 4 * (m + 1) + 1 = 4 + (4 * m + 1) := by omega
        rw [heq, runSteps_add]
      have hpow_eq : v * (n + 2) * (n + 2) ^ m = v * (n + 2) ^ (m + 1) := by
        rw [pow_succ']; ring
      have hih := ih s1 (v * (n + 2)) (by rw [hs1]) (by rw [hs1]; simp)
        (by rw [hs1]; simp [h3]) (by rw [hs1]; simp [h2.symm, h10, hb])
        (by rw [hs1]; simp [h4.symm, h13.symm, ho]) (by rwa [hpow_eq]) hm_lt
      rw [hrun]
      refine ⟨hih.1, by rw [hih.2.1, hpow_eq], ?_, by rw [hih.2.2.2, hs1]⟩
      intro j hj1 hj2
      rw [hih.2.2.1 j hj1 hj2, hs1]
      simp [hj1, hj2]
  let st1 := runSteps A P cap (4 * p.deg + 1) st0
  have hst1 := hloop p.deg st0 1 (by rw [hst0]) (by rw [hst0]; simp)
    (by rw [hst0]; simp [h3]) (by rw [hst0]; simp [h2.symm, h10])
    (by rw [hst0]; simp [h4.symm, h11.symm, h13.symm, h15])
    (by simpa using hcap_pow) hcap_d
  have hst1_stk : st1.stack = post :: tail := hst1.1
  have hst1_n : st1.regs nReg = n := by
    rw [hst1.2.2.1 nReg h1.symm h7, hst0]
    simp [h1.symm, h6, h7, h8, h9, hn]
  have hst1_dst : st1.regs dst = (n + 2) ^ p.deg := by simpa using hst1.2.1
  -- Final 13 steps for post
  let st2 := runSteps A P cap 13 st1
  have hmul_lt : (n + 2) ^ p.deg * (p.coeff + 1) < cap := by
    unfold PolyBound.eval at hcap_eval
    have : (n + 2) ^ p.deg * (p.coeff + 1) = (p.coeff + 1) * (n + 2) ^ p.deg := Nat.mul_comm _ _
    omega
  have hadd1_lt : (n + 2) ^ p.deg * (p.coeff + 1) + p.deg < cap := by
    unfold PolyBound.eval at hcap_eval
    have : (n + 2) ^ p.deg * (p.coeff + 1) = (p.coeff + 1) * (n + 2) ^ p.deg := Nat.mul_comm _ _
    omega
  have hadd2_lt : (n + 2) ^ p.deg * (p.coeff + 1) + p.deg + n < cap := by
    unfold PolyBound.eval at hcap_eval
    have : (n + 2) ^ p.deg * (p.coeff + 1) = (p.coeff + 1) * (n + 2) ^ p.deg := Nat.mul_comm _ _
    omega
  have hadd3_eq : (n + 2) ^ p.deg * (p.coeff + 1) + p.deg + n + 2 = p.eval n := by
    unfold PolyBound.eval; ring
  have hst2 : st2 =
      { st1 with
        stack := tail
        regs := Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update st1.regs
            tmpReg (p.coeff + 1))
            dst ((n + 2) ^ p.deg * (p.coeff + 1)))
            tmpReg p.deg)
            dst ((n + 2) ^ p.deg * (p.coeff + 1) + p.deg))
            dst ((n + 2) ^ p.deg * (p.coeff + 1) + p.deg + n))
            tmpReg 2)
            dst (p.eval n) } := by
    have hmc : (p.coeff + 1) % cap = p.coeff + 1 := Nat.mod_eq_of_lt hcap_c
    have hmm : ((n + 2) ^ p.deg * (p.coeff + 1)) % cap = (n + 2) ^ p.deg * (p.coeff + 1) :=
      Nat.mod_eq_of_lt hmul_lt
    have hmd : p.deg % cap = p.deg := Nat.mod_eq_of_lt hcap_d
    have hma1 : ((n + 2) ^ p.deg * (p.coeff + 1) + p.deg) % cap =
        (n + 2) ^ p.deg * (p.coeff + 1) + p.deg := Nat.mod_eq_of_lt hadd1_lt
    have hma2 : ((n + 2) ^ p.deg * (p.coeff + 1) + p.deg + n) % cap =
        (n + 2) ^ p.deg * (p.coeff + 1) + p.deg + n := Nat.mod_eq_of_lt hadd2_lt
    have hm2 : 2 % cap = 2 := Nat.mod_eq_of_lt hcap2
    have hma3 : ((n + 2) ^ p.deg * (p.coeff + 1) + p.deg + n + 2) % cap = p.eval n := by
      rw [hadd3_eq, Nat.mod_eq_of_lt hcap_eval]
    simp only [st2, post, runSteps_succ, runSteps_zero, stepOnce, hst1_stk,
      MachineState.writeReg, Function.update_apply, hst1_dst, hst1_n,
      h1, h5, h9, h1.symm, h5.symm, h9.symm, ↓reduceIte,
      hmc, hmm, hmd, hma1, hma2, hm2, hma3]
  have htot : runSteps A P cap (4 * p.deg + 25) st = st2 := by
    have heq : 4 * p.deg + 25 = (11 + (4 * p.deg + 1)) + 13 := by omega
    rw [heq, runSteps_add, runSteps_add]
  rw [htot, hst2]
  refine ⟨rfl, by simp, ?_, by rw [hst1.2.2.2, hst0]⟩
  intro j hj1 hj2 hj3 hj4 hj5
  simp only [Function.update_apply, hj1, hj5, ↓reduceIte]
  rw [hst1.2.2.1 j hj1 hj3, hst0]
  simp [hj1, hj2, hj3, hj4, hj5]

/-- Compiles any cleanly-halting `OracleCoNPVerifier` `V` into a deterministic `OracleStmt`
that enumerates all `2 ^ V.witPoly.eval n` witnesses using registers `0..9` for loop control
and `10..10 + maxReg V.stmt` for the shifted verifier execution. -/
def compileCoNPToPSPACEStmt (V : OracleCoNPVerifier) : OracleStmt :=
  -- Registers:
  -- 0: wordBits x (input), 1: n (input), 4: allAccept (1), 5: y (0),
  -- 6: rem (= 2^wLen), 7: wLen, 8: one (= 1), 9: scratch, 10..: shifted V.stmt
  let body : OracleStmt :=
    .seq (clearRange 10 (maxReg V.stmt + 1))
      (.seq (.copy 10 0)
        (.seq (.copy 11 1)
          (.seq (.copy 12 5)
            (.seq (shiftRegs 10 V.stmt)
              (.seq (.ifZero 10 (.setConst 4 0) .skip)
                (.seq (.add 5 5 8)
                  (.sub 6 6 8)))))))
  .seq (polyEvalProg V.witPoly 7 1 4 5 8 9)
    (.seq (pow2Prog 6 7 5 8)
      (.seq (.setConst 4 1)
        (.seq (.setConst 5 0)
          (.seq (.setConst 8 1)
            (.seq (.whileNZ 6 body)
              (.copy 0 4))))))

/-- **General Inclusion `co-NP^A ⊆ PSPACE^A`:** Every language in `InCoNPA A` is decided by an
explicit compiled `OraclePSPACEMachine` in `InPSPACEA A`. -/
theorem inCoNPA_subset_inPSPACEA (A : Oracle) (L : Lang) (h : InCoNPA A L) :
    InPSPACEA A L := by
  obtain ⟨V, hfit, hhalt, hspec⟩ := h
  let expPoly : PolyBound :=
    ⟨10 * V.witPoly.coeff + V.timePoly.coeff + 2 * maxReg V.stmt + 100,
      max V.witPoly.deg V.timePoly.deg + 1⟩
  refine ⟨⟨compileCoNPToPSPACEStmt V, V.spacePoly, expPoly⟩, ?_⟩
  intro x
  let n := x.length
  let cap := 2 ^ V.spacePoly.eval n
  let wLen := V.witPoly.eval n
  have hcap_gt : 2 ^ wLen < cap := Nat.pow_lt_pow_right (by norm_num) (hfit n)
  have hcap_wLen : wLen < cap := lt_of_lt_of_le Nat.lt_two_pow_self (le_of_lt hcap_gt)
  have hcap1 : 1 < cap := lt_of_le_of_lt Nat.one_le_two_pow hcap_gt
  have hn_lt_cap : n < cap := by
    have := V.witPoly.add_one_lt_eval n; omega
  let body : OracleStmt :=
    .seq (clearRange 10 (maxReg V.stmt + 1))
      (.seq (.copy 10 0)
        (.seq (.copy 11 1)
          (.seq (.copy 12 5)
            (.seq (shiftRegs 10 V.stmt)
              (.seq (.ifZero 10 (.setConst 4 0) .skip)
                (.seq (.add 5 5 8)
                  (.sub 6 6 8)))))))
  let stInit := initState x 0 0 cap (compileCoNPToPSPACEStmt V)
  -- Step 1: run polyEvalProg + pow2Prog + 3 setConsts
  have hstep_seq1 : stepOnce A dummyProver cap stInit =
      { stInit with
        stack := polyEvalProg V.witPoly 7 1 4 5 8 9 ::
          .seq (pow2Prog 6 7 5 8)
            (.seq (.setConst 4 1)
              (.seq (.setConst 5 0)
                (.seq (.setConst 8 1)
                  (.seq (.whileNZ 6 body) (.copy 0 4))))) :: [] } := by
    simp [stInit, initState, compileCoNPToPSPACEStmt, body, stepOnce]
  let stA := runSteps A dummyProver cap (1 + (4 * V.witPoly.deg + 25)) stInit
  have hstA_eval := runSteps_polyEvalProg A dummyProver cap V.witPoly 7 1 4 5 8 9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (stepOnce A dummyProver cap stInit)
    [.seq (pow2Prog 6 7 5 8)
      (.seq (.setConst 4 1)
        (.seq (.setConst 5 0)
          (.seq (.setConst 8 1)
            (.seq (.whileNZ 6 body) (.copy 0 4)))))]
    (by rw [hstep_seq1]) n
    (by rw [hstep_seq1]; simp [stInit, initState, n, Nat.mod_eq_of_lt hn_lt_cap])
    hcap_wLen
  have hstA_eq : stA = runSteps A dummyProver cap (4 * V.witPoly.deg + 25)
      (stepOnce A dummyProver cap stInit) := by
    dsimp [stA]; rw [Nat.add_comm, runSteps_succ]
  -- Step 2: run pow2Prog
  let stB := runSteps A dummyProver cap (1 + (4 * wLen + 7)) stA
  have hstA_step : stepOnce A dummyProver cap stA =
      { stA with
        stack := pow2Prog 6 7 5 8 ::
          .seq (.setConst 4 1)
            (.seq (.setConst 5 0)
              (.seq (.setConst 8 1)
                (.seq (.whileNZ 6 body) (.copy 0 4)))) :: [] } := by
    have hstkA : stA.stack =
        [.seq (pow2Prog 6 7 5 8)
          (.seq (.setConst 4 1)
            (.seq (.setConst 5 0)
              (.seq (.setConst 8 1)
                (.seq (.whileNZ 6 body) (.copy 0 4)))))] := by
      rw [hstA_eq]; exact hstA_eval.1
    simp [stepOnce, hstkA]
  have hstB_pow := runSteps_pow2Prog A dummyProver cap 6 7 5 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (stepOnce A dummyProver cap stA)
    [.seq (.setConst 4 1)
      (.seq (.setConst 5 0)
        (.seq (.setConst 8 1)
          (.seq (.whileNZ 6 body) (.copy 0 4))))]
    (by rw [hstA_step]) wLen (by rw [hstA_step, hstA_eq]; exact hstA_eval.2.1) hcap_gt
  have hstB_eq : stB = runSteps A dummyProver cap (4 * wLen + 7)
      (stepOnce A dummyProver cap stA) := by
    dsimp [stB]; rw [Nat.add_comm, runSteps_succ]
  -- Step 3: 7 steps for the three setConsts and seqs leading to whileNZ
  let stC := runSteps A dummyProver cap 7 stB
  have hstC : stC =
      { stB with
        stack := .whileNZ 6 body :: .copy 0 4 :: []
        regs := Function.update (Function.update (Function.update stB.regs 4 1) 5 0) 8 1 } := by
    have hm1 : 1 % cap = 1 := Nat.mod_eq_of_lt hcap1
    have hstkB : stB.stack =
        [.seq (.setConst 4 1)
          (.seq (.setConst 5 0)
            (.seq (.setConst 8 1)
              (.seq (.whileNZ 6 body) (.copy 0 4))))] := by
      rw [hstB_eq]; exact hstB_pow.1
    simp only [stC, runSteps_succ, runSteps_zero, stepOnce, hstkB, MachineState.writeReg,
      Nat.zero_mod, hm1]
  have hstB_0 : stB.regs 0 = wordBits x % cap := by
    rw [hstB_eq, hstB_pow.2.2.1 0 (by decide) (by decide) (by decide), hstA_step, hstA_eq,
      hstA_eval.2.2.1 0 (by decide) (by decide) (by decide) (by decide) (by decide), hstep_seq1]
    simp [stInit, initState]
  have hstB_1 : stB.regs 1 = n := by
    rw [hstB_eq, hstB_pow.2.2.1 1 (by decide) (by decide) (by decide), hstA_step, hstA_eq,
      hstA_eval.2.2.1 1 (by decide) (by decide) (by decide) (by decide) (by decide), hstep_seq1]
    simp [stInit, initState, n, Nat.mod_eq_of_lt hn_lt_cap]
  have hstB_6 : stB.regs 6 = 2 ^ wLen := by
    rw [hstB_eq]; exact hstB_pow.2.1
  -- Step 4: Loop invariant over remaining witnesses `rem` from `y` to `2 ^ wLen - 1`
  let stepPerIter : Nat := V.timePoly.eval n + 2 * maxReg V.stmt + 24
  have hloop : ∀ (rem : Nat) (y : Nat) (acc : Nat) (s : MachineState),
      y + rem = 2 ^ wLen →
      (acc = 0 ∨ acc = 1) →
      s.stack = .whileNZ 6 body :: .copy 0 4 :: [] →
      s.regs 0 = wordBits x % cap →
      s.regs 1 = n →
      s.regs 4 = acc →
      s.regs 5 = y →
      s.regs 6 = rem →
      s.regs 8 = 1 →
      ∃ t ≤ rem * stepPerIter + 1,
        let w := runSteps A dummyProver cap t s
        w.stack = [.copy 0 4] ∧
        (w.regs 4 = 0 ∨ w.regs 4 = 1) ∧
        (w.regs 4 = 1 ↔ acc = 1 ∧ ∀ z, y ≤ z → z < 2 ^ wLen → V.accepts A x z = true) := by
    intro rem
    induction rem with
    | zero =>
      intro y acc s hyrem hacc hstk h0 h1 h4 h5 h6 h8
      refine ⟨1, by omega, ?_, ?_, ?_⟩
      · simp [runSteps_succ, stepOnce, hstk, h6]
      · simpa [runSteps_succ, stepOnce, hstk, h6, h4] using hacc
      · simp only [runSteps_succ, runSteps_zero, stepOnce, hstk, h6, Nat.zero_mod, ↓reduceIte, h4]
        constructor
        · intro ha; exact ⟨ha, fun z hz1 hz2 => by omega⟩
        · intro ⟨ha, _⟩; exact ha
    | succ r ih =>
      intro y acc s hyrem hacc hstk h0 h1 h4 h5 h6 h8
      have hy_lt : y < 2 ^ wLen := by omega
      have hr1_lt : r + 1 < cap := by omega
      have hne0 : (r + 1) % cap ≠ 0 := by rw [Nat.mod_eq_of_lt hr1_lt]; omega
      let s1 := runSteps A dummyProver cap 2 s
      have hs1 : s1 =
          { s with
            stack := clearRange 10 (maxReg V.stmt + 1) ::
              .seq (.copy 10 0) (.seq (.copy 11 1) (.seq (.copy 12 5)
                (.seq (shiftRegs 10 V.stmt)
                  (.seq (.ifZero 10 (.setConst 4 0) .skip)
                    (.seq (.add 5 5 8) (.sub 6 6 8)))))) ::
              .whileNZ 6 body :: .copy 0 4 :: [] } := by
        simp [s1, body, runSteps_succ, stepOnce, hstk, h6, hne0]
      let tClr := 2 * (maxReg V.stmt + 1) + 1
      let s2 := runSteps A dummyProver cap tClr s1
      have hs2 := runSteps_clearRange A dummyProver cap 10 (maxReg V.stmt + 1) s1
        [.seq (.copy 10 0) (.seq (.copy 11 1) (.seq (.copy 12 5)
          (.seq (shiftRegs 10 V.stmt)
            (.seq (.ifZero 10 (.setConst 4 0) .skip)
              (.seq (.add 5 5 8) (.sub 6 6 8)))))),
          .whileNZ 6 body, .copy 0 4] (by rw [hs1])
      let s3 := runSteps A dummyProver cap 7 s2
      have hs2_0 : s2.regs 0 = wordBits x % cap := by
        rw [hs2.2.2.1 0 (Or.inl (by decide)), hs1]; exact h0
      have hs2_1 : s2.regs 1 = n := by
        rw [hs2.2.2.1 1 (Or.inl (by decide)), hs1]; exact h1
      have hs2_5 : s2.regs 5 = y := by
        rw [hs2.2.2.1 5 (Or.inl (by decide)), hs1]; exact h5
      have hs2_stk : s2.stack =
          [.seq (.copy 10 0) (.seq (.copy 11 1) (.seq (.copy 12 5)
            (.seq (shiftRegs 10 V.stmt)
              (.seq (.ifZero 10 (.setConst 4 0) .skip)
                (.seq (.add 5 5 8) (.sub 6 6 8)))))),
            .whileNZ 6 body, .copy 0 4] := hs2.1
      have hs3 : s3 =
          { s2 with
            stack := shiftRegs 10 V.stmt ::
              .seq (.ifZero 10 (.setConst 4 0) .skip)
                (.seq (.add 5 5 8) (.sub 6 6 8)) ::
              .whileNZ 6 body :: .copy 0 4 :: []
            regs := Function.update (Function.update (Function.update s2.regs
              10 (wordBits x % cap)) 11 (n % cap)) 12 (y % cap) } := by
        simp only [s3, runSteps_succ, runSteps_zero, stepOnce, hs2_stk, MachineState.writeReg,
          Function.update_apply, hs2_0, hs2_1, hs2_5, Nat.mod_mod]
        simp
      let stV := initState x y 0 cap V.stmt
      have hV_reg : ∀ k ≤ maxReg V.stmt, s3.regs (10 + k) = stV.regs k := by
        intro k hk
        rw [hs3]
        match k with
        | 0 => simp [stV, initState, Function.update_apply]
        | 1 => simp [stV, initState, Function.update_apply, n]
        | 2 => simp [stV, initState, Function.update_apply]
        | 3 =>
          have h3z : s2.regs 13 = 0 := hs2.2.1 13 (by omega) (by
            have := three_le_maxReg V.stmt; omega)
          simp [stV, initState, Function.update_apply, h3z]
        | k' + 4 =>
          have hkz : s2.regs (10 + (k' + 4)) = 0 := hs2.2.1 _ (by omega) (by omega)
          have hne0' : 10 + (k' + 4) ≠ 10 := by omega
          have hne1' : 10 + (k' + 4) ≠ 11 := by omega
          have hne2' : 10 + (k' + 4) ≠ 12 := by omega
          simp [stV, initState, Function.update_apply, hne0', hne1', hne2', hkz]
      obtain ⟨tV, htV, hs4_stk, hs4_reg, hs4_low⟩ :=
        runSteps_shiftRegs_halts A cap 10 (maxReg V.stmt) (V.timePoly.eval n)
          stV s3
          [.seq (.ifZero 10 (.setConst 4 0) .skip) (.seq (.add 5 5 8) (.sub 6 6 8)),
            .whileNZ 6 body, .copy 0 4]
          (by rw [hs3]; simp [stV, initState])
          (by intro t ht; simp [stV, initState] at ht; subst ht; exact le_rfl)
          hV_reg
          (hhalt x y hy_lt)
      let s4 := runSteps A dummyProver cap tV s3
      have hs4_10 : s4.regs 10 = (V.run A x y).regs 0 := hs4_reg 0 (Nat.zero_le _)
      have hs4_low_s : ∀ j < 10, s4.regs j = s.regs j := by
        intro j hj
        rw [hs4_low j hj, hs3]
        have h10 : j ≠ 10 := by omega
        have h11 : j ≠ 11 := by omega
        have h12 : j ≠ 12 := by omega
        simp only [Function.update_apply, h10, h11, h12, ↓reduceIte]
        rw [hs2.2.2.1 j (Or.inl hj), hs1]
      let s5 := runSteps A dummyProver cap 6 s4
      let acc' : Nat := if (V.run A x y).regs 0 % cap = 0 then 0 else acc
      have hacc'_01 : acc' = 0 ∨ acc' = 1 := by
        dsimp [acc']; split_ifs <;> [exact Or.inl rfl; exact hacc]
      have hy1_lt : y + 1 < cap := by omega
      have hr_lt : r < cap := by omega
      have h4_eq : s4.regs 4 = acc := by rw [hs4_low_s 4 (by decide), h4]
      have h5_eq : s4.regs 5 = y := by rw [hs4_low_s 5 (by decide), h5]
      have h6_eq : s4.regs 6 = r + 1 := by rw [hs4_low_s 6 (by decide), h6]
      have h8_eq : s4.regs 8 = 1 := by rw [hs4_low_s 8 (by decide), h8]
      have h0_eq : s4.regs 0 = wordBits x % cap := by rw [hs4_low_s 0 (by decide), h0]
      have h1_eq : s4.regs 1 = n := by rw [hs4_low_s 1 (by decide), h1]
      have hmy1 : (y + 1) % cap = y + 1 := Nat.mod_eq_of_lt hy1_lt
      have hmr : r % cap = r := Nat.mod_eq_of_lt hr_lt
      have hs4_stk' : s4.stack =
          [.seq (.ifZero 10 (.setConst 4 0) .skip) (.seq (.add 5 5 8) (.sub 6 6 8)),
            .whileNZ 6 body, .copy 0 4] := hs4_stk
      have hs5 : s5.stack = .whileNZ 6 body :: .copy 0 4 :: [] ∧
          s5.regs 0 = wordBits x % cap ∧ s5.regs 1 = n ∧
          s5.regs 4 = acc' ∧ s5.regs 5 = y + 1 ∧ s5.regs 6 = r ∧ s5.regs 8 = 1 := by
        dsimp only [s5, acc']
        by_cases hzero : (V.run A x y).regs 0 % cap = 0
        · simp only [runSteps_succ, runSteps_zero, stepOnce, hs4_stk', hs4_10, hzero, ↓reduceIte,
            MachineState.writeReg, Function.update_apply, h0_eq, h1_eq, h5_eq, h6_eq, h8_eq,
            Nat.zero_mod, hmy1, Nat.add_sub_cancel, hmr]
          simp [hmy1, hmr]
        · simp only [runSteps_succ, runSteps_zero, stepOnce, hs4_stk', hs4_10, hzero, ↓reduceIte,
            MachineState.writeReg, Function.update_apply, h0_eq, h1_eq, h4_eq, h5_eq, h6_eq, h8_eq,
            hmy1, Nat.add_sub_cancel, hmr]
          simp [hmy1, hmr]
      obtain ⟨tRem, htRem, hw_stk, hw_01, hw_iff⟩ :=
        ih (y + 1) acc' s5 (by omega) hacc'_01 hs5.1 hs5.2.1 hs5.2.2.1
          hs5.2.2.2.1 hs5.2.2.2.2.1 hs5.2.2.2.2.2.1 hs5.2.2.2.2.2.2
      let tTot : Nat := 2 + tClr + 7 + tV + 6 + tRem
      have htTot_le : tTot ≤ (r + 1) * stepPerIter + 1 := by
        dsimp [tTot, tClr, stepPerIter] at htRem ⊢
        have hmul : (r + 1) * (V.timePoly.eval n + 2 * maxReg V.stmt + 24) =
            r * (V.timePoly.eval n + 2 * maxReg V.stmt + 24) +
              (V.timePoly.eval n + 2 * maxReg V.stmt + 24) := by ring
        omega
      have hrunTot : runSteps A dummyProver cap tTot s = runSteps A dummyProver cap tRem s5 := by
        dsimp [tTot, s5, s4, s3, s2, s1]
        rw [runSteps_add, runSteps_add, runSteps_add, runSteps_add, runSteps_add]
      refine ⟨tTot, htTot_le, ?_, ?_, ?_⟩
      · rw [hrunTot]; exact hw_stk
      · rw [hrunTot]; exact hw_01
      · rw [hrunTot, hw_iff]
        have hVy : V.accepts A x y = true ↔ (V.run A x y).regs 0 % cap ≠ 0 := by
          simp [OracleCoNPVerifier.accepts, stateAccepts, cap, n]
        constructor
        · intro ⟨ha', hall⟩
          have hnz : (V.run A x y).regs 0 % cap ≠ 0 := by
            intro hz; simp [acc', hz] at ha'
          have ha1 : acc = 1 := by simpa [acc', hnz] using ha'
          refine ⟨ha1, fun z hz1 hz2 => ?_⟩
          by_cases hzy : z = y
          · subst hzy; exact hVy.mpr hnz
          · exact hall z (by omega) hz2
        · intro ⟨ha1, hall⟩
          have hVy' : (V.run A x y).regs 0 % cap ≠ 0 := hVy.mp (hall y le_rfl hy_lt)
          refine ⟨by simp [acc', hVy', ha1], fun z hz1 hz2 => hall z (by omega) hz2⟩
  -- Combine setup + loop + final copy 0 4
  obtain ⟨tLoop, htLoop, hD_stk, hD_01, hD_iff⟩ :=
    hloop (2 ^ wLen) 0 1 stC (by omega) (Or.inr rfl)
      (by rw [hstC]) (by rw [hstC]; simp [hstB_0]) (by rw [hstC]; simp [hstB_1])
      (by rw [hstC]; simp) (by rw [hstC]; simp) (by rw [hstC]; simp [hstB_6])
      (by rw [hstC]; simp)
  let stD := runSteps A dummyProver cap tLoop stC
  have hD_stk' : stD.stack = [.copy 0 4] := hD_stk
  let stE := runSteps A dummyProver cap 1 stD
  have hstE_stk : stE.stack = [] := by
    simp [stE, runSteps_succ, stepOnce, hD_stk', MachineState.writeReg]
  have hstE_0 : stE.regs 0 = stD.regs 4 % cap := by
    simp [stE, runSteps_succ, stepOnce, hD_stk', MachineState.writeReg]
  let tAll : Nat :=
    (1 + (4 * V.witPoly.deg + 25)) + (1 + (4 * wLen + 7)) + 7 + tLoop + 1
  have hrunAll : runSteps A dummyProver cap tAll stInit = stE := by
    dsimp [tAll, stE, stD, stC, stB, stA]
    rw [runSteps_add, runSteps_add, runSteps_add, runSteps_add]
  -- Bound tAll ≤ 2 ^ expPoly.eval n
  have htAll_le : tAll ≤ 2 ^ expPoly.eval n := by
    have hdeg_le : V.witPoly.deg ≤ wLen := le_of_lt (V.witPoly.deg_lt_eval n)
    let a : Nat := stepPerIter + 4 * V.witPoly.deg + 4 * wLen + 43
    have h1 : 1 ≤ 2 ^ wLen := Nat.one_le_two_pow
    have hprod : tAll ≤ 2 ^ wLen * a := by
      dsimp [tAll, a]
      have hmul : 2 ^ wLen * (stepPerIter + 4 * V.witPoly.deg + 4 * wLen + 43) =
          2 ^ wLen * stepPerIter + 2 ^ wLen * (4 * V.witPoly.deg + 4 * wLen + 43) := by ring
      have hle2 : 4 * V.witPoly.deg + 4 * wLen + 43 ≤
          2 ^ wLen * (4 * V.witPoly.deg + 4 * wLen + 43) := Nat.le_mul_of_pos_left _ h1
      omega
    have ha_pow : a ≤ 2 ^ a := Nat.le_of_lt Nat.lt_two_pow_self
    have hpow_mul : 2 ^ wLen * a ≤ 2 ^ (wLen + a) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ ha_pow
    have hexp_le : wLen + a ≤ expPoly.eval n := by
      let D := max V.witPoly.deg V.timePoly.deg + 1
      have hdw : (n + 2) ^ V.witPoly.deg ≤ (n + 2) ^ D :=
        Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
      have hdt : (n + 2) ^ V.timePoly.deg ≤ (n + 2) ^ D :=
        Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
      have hD1 : 1 ≤ (n + 2) ^ D := Nat.one_le_pow D (n + 2) (by omega)
      have hnD : n + 2 ≤ (n + 2) ^ D := by
        calc n + 2 = (n + 2) ^ 1 := (pow_one _).symm
          _ ≤ (n + 2) ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
      have hwd : V.witPoly.deg ≤ D := by dsimp [D]; omega
      have htd : V.timePoly.deg ≤ D := by dsimp [D]; omega
      have hwLen_le : wLen ≤ (V.witPoly.coeff + 1) * (n + 2) ^ D + D + (n + 2) ^ D := by
        dsimp [wLen, PolyBound.eval]
        have := Nat.mul_le_mul_left (V.witPoly.coeff + 1) hdw
        omega
      have htLen_le : V.timePoly.eval n ≤ (V.timePoly.coeff + 1) * (n + 2) ^ D + D + (n + 2) ^ D := by
        dsimp [PolyBound.eval]
        have := Nat.mul_le_mul_left (V.timePoly.coeff + 1) hdt
        omega
      have hmaxR : 2 * maxReg V.stmt ≤ 2 * maxReg V.stmt * (n + 2) ^ D :=
        Nat.le_mul_of_pos_right _ hD1
      have h67 : 67 ≤ 67 * (n + 2) ^ D := Nat.le_mul_of_pos_right _ hD1
      have hDmul : 10 * D ≤ 10 * (n + 2) ^ D + 10 * D := by omega
      have hwa : wLen + a ≤ 9 * wLen + V.timePoly.eval n + 2 * maxReg V.stmt + 67 := by
        dsimp [a, stepPerIter]; omega
      have hcomb : 9 * wLen + V.timePoly.eval n + 2 * maxReg V.stmt + 67 ≤
          (9 * (V.witPoly.coeff + 1) + (V.timePoly.coeff + 1) + 2 * maxReg V.stmt + 77) *
            (n + 2) ^ D + 10 * D := by
        have h9 : 9 * wLen ≤ 9 * (V.witPoly.coeff + 1) * (n + 2) ^ D + 9 * D + 9 * (n + 2) ^ D := by
          have := Nat.mul_le_mul_left 9 hwLen_le
          linarith
        have hmul_eq :
            (9 * (V.witPoly.coeff + 1) + (V.timePoly.coeff + 1) + 2 * maxReg V.stmt + 77) *
              (n + 2) ^ D =
            9 * (V.witPoly.coeff + 1) * (n + 2) ^ D + 9 * (n + 2) ^ D +
              (V.timePoly.coeff + 1) * (n + 2) ^ D + (n + 2) ^ D +
              2 * maxReg V.stmt * (n + 2) ^ D + 67 * (n + 2) ^ D := by ring
        omega
      have hfinal_poly :
          (9 * (V.witPoly.coeff + 1) + (V.timePoly.coeff + 1) + 2 * maxReg V.stmt + 77) *
            (n + 2) ^ D + 10 * D ≤ expPoly.eval n := by
        have hDpow : D ≤ (n + 2) ^ D := by
          have : D < 2 ^ D := Nat.lt_two_pow_self
          have : 2 ^ D ≤ (n + 2) ^ D := Nat.pow_le_pow_left (by omega) D
          omega
        dsimp [expPoly, PolyBound.eval]
        have hD_eq : max V.witPoly.deg V.timePoly.deg + 1 = D := rfl
        rw [hD_eq]
        have h10 : 10 * D ≤ 10 * (n + 2) ^ D := Nat.mul_le_mul_left 10 hDpow
        have hcoeff :
            (9 * (V.witPoly.coeff + 1) + (V.timePoly.coeff + 1) + 2 * maxReg V.stmt + 77 + 10) *
              (n + 2) ^ D ≤
            (10 * V.witPoly.coeff + V.timePoly.coeff + 2 * maxReg V.stmt + 100 + 1) *
              (n + 2) ^ D := by
          apply Nat.mul_le_mul_right
          omega
        have hrw :
            (9 * (V.witPoly.coeff + 1) + (V.timePoly.coeff + 1) + 2 * maxReg V.stmt + 77 + 10) *
              (n + 2) ^ D =
            (9 * (V.witPoly.coeff + 1) + (V.timePoly.coeff + 1) + 2 * maxReg V.stmt + 77) *
              (n + 2) ^ D + 10 * (n + 2) ^ D := by ring
        omega
      omega
    exact le_trans hprod (le_trans hpow_mul (Nat.pow_le_pow_right (by norm_num) hexp_le))
  have hfinal := runSteps_eq_of_halted_le A dummyProver cap tAll (2 ^ expPoly.eval n) stInit
    htAll_le (by rw [hrunAll]; exact hstE_stk)
  simp only [OraclePSPACEMachine.accepts, OraclePSPACEMachine.run, stateAccepts]
  change decide ((runSteps A dummyProver cap (2 ^ expPoly.eval n) stInit).regs 0 % cap ≠ 0) = L x
  rw [hfinal, hrunAll, hstE_0, Nat.mod_mod]
  apply Bool.eq_iff_iff.mpr
  rw [hspec x, decide_eq_true_iff]
  have hlt : stD.regs 4 < cap := by
    have h01 : stD.regs 4 = 0 ∨ stD.regs 4 = 1 := hD_01
    rcases h01 with h | h <;> omega
  rw [Nat.mod_eq_of_lt hlt]
  have hiff2 : stD.regs 4 ≠ 0 ↔ stD.regs 4 = 1 := by
    have h01 : stD.regs 4 = 0 ∨ stD.regs 4 = 1 := hD_01
    rcases h01 with h | h <;> simp [h]
  rw [hiff2, hD_iff]
  simp [wLen, n]

/-! ## Section 5: Disjoint Oracle Slices and the Test Language `L_ROH` -/

/-- Disjoint oracle bit address for slice `n`, block index `y`, and bit offset `i`. -/
def sliceBit (n y i : Nat) : Nat := Nat.pair n (Nat.pair y i)

/-- `sliceBit` is injective in all three arguments `(n, y, i)`. -/
theorem sliceBit_injective {n₁ n₂ y₁ y₂ i₁ i₂ : Nat}
    (h : sliceBit n₁ y₁ i₁ = sliceBit n₂ y₂ i₂) : n₁ = n₂ ∧ y₁ = y₂ ∧ i₁ = i₂ := by
  unfold sliceBit at h
  have h1 := congrArg Nat.unpair h
  simp only [Nat.unpair_pair] at h1
  have hn : n₁ = n₂ := congrArg Prod.fst h1
  have h2 := congrArg Nat.unpair (congrArg Prod.snd h1)
  simp only [Nat.unpair_pair] at h2
  exact ⟨hn, congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- Every address `sliceBit n y i` is at least `n`. -/
theorem le_sliceBit (n y i : Nat) : n ≤ sliceBit n y i := by
  have h := Nat.unpair_left_le (sliceBit n y i)
  simpa [sliceBit] using h

/-- Elementary quadratic upper bound on `Nat.pair`: if `a < B` and `b < B`, then
`Nat.pair a b < B * B`. -/
theorem pair_lt_mul_self {a b B : Nat} (ha : a < B) (hb : b < B) : Nat.pair a b < B * B := by
  unfold Nat.pair
  split_ifs with h
  · have h1 : b + 1 ≤ B := hb
    have h2 : b * b + a < (b + 1) * (b + 1) := by nlinarith
    have h3 : (b + 1) * (b + 1) ≤ B * B := Nat.mul_le_mul h1 h1
    omega
  · have h1 : a + 1 ≤ B := ha
    have h2 : a * a + a + b < (a + 1) * (a + 1) := by nlinarith
    have h3 : (a + 1) * (a + 1) ≤ B * B := Nat.mul_le_mul h1 h1
    omega

/-- For `n ≥ 1`, `y < 2 ^ n`, and `i < n`, we have `sliceBit n y i < 2 ^ (4 * n)`. -/
theorem sliceBit_lt_pow {n y i : Nat} (hn : 1 ≤ n) (hy : y < 2 ^ n) (hi : i < n) :
    sliceBit n y i < 2 ^ (4 * n) := by
  have hn_lt : n < 2 ^ n := Nat.lt_two_pow_self
  have hi_lt : i < 2 ^ n := lt_trans hi hn_lt
  have hp1 : Nat.pair y i < 2 ^ n * 2 ^ n := pair_lt_mul_self hy hi_lt
  have h2n : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
  rw [h2n] at hp1
  have hn2 : n < 2 ^ (2 * n) := lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hp2 : Nat.pair n (Nat.pair y i) < 2 ^ (2 * n) * 2 ^ (2 * n) :=
    pair_lt_mul_self hn2 hp1
  have h4n : 2 ^ (2 * n) * 2 ^ (2 * n) = 2 ^ (4 * n) := by
    rw [← pow_add]; congr 1; omega
  simpa [sliceBit, h4n] using hp2

/-- The finite set of all oracle bit addresses belonging to slice `n` with block length `b`. -/
def sliceCoords (n b : Nat) : Finset Nat :=
  ((Finset.range (2 ^ n)) ×ˢ (Finset.range b)).image (fun p => sliceBit n p.1 p.2)

/-- Exact cardinality of `sliceCoords n b`: `2 ^ n * b`. -/
theorem card_sliceCoords (n b : Nat) : (sliceCoords n b).card = 2 ^ n * b := by
  unfold sliceCoords
  rw [Finset.card_image_of_injective]
  · simp
  · intro p₁ p₂ hp
    obtain ⟨_, hy, hi⟩ := sliceBit_injective hp
    exact Prod.ext hy hi

/-- Every coordinate in `sliceCoords n b` is at least `n`. -/
theorem le_of_mem_sliceCoords {n b q : Nat} (hq : q ∈ sliceCoords n b) : n ≤ q := by
  simp only [sliceCoords, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hq
  obtain ⟨⟨y, i⟩, _, rfl⟩ := hq
  exact le_sliceBit n y i

/-- For `n ≥ 1`, every coordinate in `sliceCoords n n` lies below `2 ^ (4 * n)`. -/
theorem lt_pow_of_mem_sliceCoords {n q : Nat} (hn : 1 ≤ n) (hq : q ∈ sliceCoords n n) :
    q < 2 ^ (4 * n) := by
  simp only [sliceCoords, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hq
  obtain ⟨⟨y, i⟩, ⟨hy, hi⟩, rfl⟩ := hq
  exact sliceBit_lt_pow hn hy hi

/-- Distinct slices `n₁ ≠ n₂` occupy disjoint oracle coordinates. -/
theorem disjoint_sliceCoords {n₁ n₂ b₁ b₂ : Nat} (hne : n₁ ≠ n₂) :
    Disjoint (sliceCoords n₁ b₁) (sliceCoords n₂ b₂) := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  simp only [sliceCoords, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hq1 hq2
  obtain ⟨⟨y₁, i₁⟩, _, rfl⟩ := hq1
  obtain ⟨⟨y₂, i₂⟩, _, heq⟩ := hq2
  exact hne (sliceBit_injective heq).1.symm

/-- Predicate testing whether block `y` of length `b` at slice `n` is all-zero in oracle `A`. -/
def isZeroBlock (A : Oracle) (n b y : Nat) : Bool :=
  (List.range b).all (fun i => !A (sliceBit n y i))

/-- Characterization of `isZeroBlock A n b y = true`. -/
theorem isZeroBlock_eq_true_iff (A : Oracle) (n b y : Nat) :
    isZeroBlock A n b y = true ↔ ∀ i < b, A (sliceBit n y i) = false := by
  simp [isZeroBlock]

/-- Characterization of `isZeroBlock A n b y = false`. -/
theorem isZeroBlock_eq_false_iff (A : Oracle) (n b y : Nat) :
    isZeroBlock A n b y = false ↔ ∃ i < b, A (sliceBit n y i) = true := by
  rw [← Bool.not_eq_true, isZeroBlock_eq_true_iff]
  push Not
  constructor
  · intro ⟨i, hi, hne⟩; exact ⟨i, hi, Bool.eq_true_of_not_eq_false hne⟩
  · intro ⟨i, hi, ht⟩; exact ⟨i, hi, by simp [ht]⟩

/-- Predicate testing whether slice `n` (with `2 ^ n` blocks of length `b`) contains NO all-zero
block. -/
def hasNoZeroBlock (A : Oracle) (n b : Nat) : Bool :=
  (List.range (2 ^ n)).all (fun y => !isZeroBlock A n b y)

/-- Characterization of `hasNoZeroBlock A n b = true`. -/
theorem hasNoZeroBlock_eq_true_iff (A : Oracle) (n b : Nat) :
    hasNoZeroBlock A n b = true ↔ ∀ y < 2 ^ n, ∃ i < b, A (sliceBit n y i) = true := by
  simp [hasNoZeroBlock, isZeroBlock_eq_false_iff]

/-- Parameterized block-avoidance test language `L_ROH_param bFn A`. -/
def L_ROH_param (bFn : Nat → Nat) (A : Oracle) (w : Word) : Bool :=
  isUnary w && decide (1 ≤ w.length) && hasNoZeroBlock A w.length (bFn w.length)

/-- The canonical Chang–Chor–Goldreich–Hartmanis–Håstad–Ranjan–Rohatgi (`1994`) random-oracle
test language `L_ROH(A)`: `1^n ∈ L_ROH(A)` (`n ≥ 1`) iff every `n`-bit block `y < 2^n` at slice
`n` contains at least one `true` bit. -/
def L_ROH (A : Oracle) : Lang := L_ROH_param id A

/-- Characterization of `L_ROH A w = true`. -/
theorem lROH_eq_true_iff (A : Oracle) (w : Word) :
    L_ROH A w = true ↔
      isUnary w = true ∧ 1 ≤ w.length ∧
        ∀ y < 2 ^ w.length, ∃ i < w.length, A (sliceBit w.length y i) = true := by
  simp [L_ROH, L_ROH_param, hasNoZeroBlock_eq_true_iff, and_assoc]

/-- On the canonical unary word `unary n` with `1 ≤ n`, `L_ROH A (unary n) = hasNoZeroBlock A n n`. -/
theorem lROH_unary (A : Oracle) {n : Nat} (hn : 1 ≤ n) :
    L_ROH A (unary n) = hasNoZeroBlock A n n := by
  simp [L_ROH, L_ROH_param, hn]

/-- On the empty oracle `emptyOracle`, `L_ROH emptyOracle` is identically `false`. -/
theorem lROH_emptyOracle (w : Word) : L_ROH emptyOracle w = false := by
  rw [← Bool.not_eq_true, lROH_eq_true_iff]
  rintro ⟨_, hlen, hall⟩
  obtain ⟨i, _, ht⟩ := hall 0 (Nat.two_pow_pos w.length)
  simp [emptyOracle] at ht

/-- Concrete `OracleStmt` verifying that `x` is unary of length `n ≥ 1` and either `y ≥ 2 ^ n`
(vacuous witness) or block `y` has some `i < n` with `A (sliceBit n y i) = true`. -/
def lROHCoNPStmt : OracleStmt :=
  let searchBlock : OracleStmt :=
    .seq (.setConst 7 0)
      (.seq (.setConst 8 0)
        (.seq (.copy 9 1)
          (.seq (.whileNZ 9
              (.seq (.pair 10 2 8)
                (.seq (.pair 10 1 10)
                  (.seq (.query 5 10)
                    (.seq (.ifZero 5 .skip (.setConst 7 1))
                      (.seq (.add 8 8 6)
                        (.sub 9 9 6)))))))
            (.copy 0 7))))
  let checkWitness : OracleStmt :=
    .seq (.add 5 2 6)
      (.seq (.sub 5 5 4)
        (.ifZero 5 searchBlock (.setConst 0 1)))
  let checkUnary : OracleStmt :=
    .seq (pow2Prog 4 1 5 6)
      (.seq (.add 5 0 6)
        (.seq (.sub 5 4 5)
          (.ifZero 5 checkWitness (.setConst 0 0))))
  .ifZero 1 (.setConst 0 0) checkUnary

/-- Concrete `OracleCoNPVerifier` for `L_ROH`. -/
def lROHCoNPVerifier : OracleCoNPVerifier :=
  { stmt := lROHCoNPStmt
    timePoly := ⟨20, 1⟩
    witPoly := ⟨0, 1⟩
    spacePoly := ⟨4, 1⟩ }

/-- Exact halting and acceptance specification for `lROHCoNPVerifier`. -/
theorem lROHCoNPVerifier_spec (A : Oracle) (x : Word) (y : Nat)
    (hy : y < 2 ^ lROHCoNPVerifier.witPoly.eval x.length) :
    (lROHCoNPVerifier.run A x y).stack = [] ∧
    (lROHCoNPVerifier.accepts A x y = true ↔
      isUnary x = true ∧ 1 ≤ x.length ∧
        (y < 2 ^ x.length → ∃ i < x.length, A (sliceBit x.length y i) = true)) := by
  let n := x.length
  let cap := 2 ^ lROHCoNPVerifier.spacePoly.eval n
  have hS : lROHCoNPVerifier.spacePoly.eval n = 6 * n + 13 := by
    simp [lROHCoNPVerifier, PolyBound.eval]; omega
  have hW : lROHCoNPVerifier.witPoly.eval n = 2 * n + 5 := by
    simp [lROHCoNPVerifier, PolyBound.eval]; omega
  have hT : lROHCoNPVerifier.timePoly.eval n = 22 * n + 45 := by
    simp [lROHCoNPVerifier, PolyBound.eval]; omega
  have hcap_4n : 2 ^ (4 * n) < cap := by
    dsimp [cap]; rw [hS]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hcap_n : 2 ^ n < cap := by
    dsimp [cap]; rw [hS]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hcap_w : 2 ^ lROHCoNPVerifier.witPoly.eval n < cap := by
    dsimp [cap]; rw [hS, hW]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hcap1 : 1 < cap := lt_of_le_of_lt Nat.one_le_two_pow hcap_n
  have hn_lt : n < cap := lt_of_lt_of_le Nat.lt_two_pow_self (le_of_lt hcap_n)
  have hy_lt_cap : y < cap := lt_trans hy hcap_w
  have hy1_lt_cap : y + 1 < cap := by
    have : 2 ^ (2 * n + 5) + 1 < cap := by
      dsimp [cap]; rw [hS]
      have h1 : 2 ^ (2 * n + 5) * 2 ≤ 2 ^ (6 * n + 13) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ≤ 2 ^ (2 * n + 5) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * n + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hW] at hy; omega
  have hw_lt : wordBits x < cap := lt_trans (wordBits_lt_pow x) hcap_n
  have hw1_lt : wordBits x + 1 < cap := by
    have hwb : wordBits x < 2 ^ n := wordBits_lt_pow x
    omega
  let st0 := initState x y 0 cap lROHCoNPStmt
  by_cases hn0 : n = 0
  · have h2 : runSteps A dummyProver cap 2 st0 =
        { st0 with
          stack := []
          regs := Function.update st0.regs 0 (0 % cap) } := by
      simp [st0, initState, lROHCoNPStmt, n, hn0, runSteps_succ, stepOnce, MachineState.writeReg]
    have hstk : (runSteps A dummyProver cap 2 st0).stack = [] := by rw [h2]
    have heq := runSteps_eq_of_halted_le A dummyProver cap 2 (lROHCoNPVerifier.timePoly.eval n)
      st0 (by rw [hT]; omega) hstk
    refine ⟨by
      change (runSteps A dummyProver cap (lROHCoNPVerifier.timePoly.eval n) st0).stack = []
      rw [heq]; exact hstk, ?_⟩
    simp only [OracleCoNPVerifier.accepts, OracleCoNPVerifier.run, stateAccepts]
    change decide ((runSteps A dummyProver cap (lROHCoNPVerifier.timePoly.eval n) st0).regs 0 %
      cap ≠ 0) = true ↔ _
    rw [heq, h2]
    simp [hn0, n]
  · have hn1 : 1 ≤ n := by omega
    have hne0 : n % cap ≠ 0 := by rw [Nat.mod_eq_of_lt hn_lt]; omega
    let searchBody : OracleStmt :=
      .seq (.pair 10 2 8)
        (.seq (.pair 10 1 10)
          (.seq (.query 5 10)
            (.seq (.ifZero 5 .skip (.setConst 7 1))
              (.seq (.add 8 8 6)
                (.sub 9 9 6)))))
    let searchBlock : OracleStmt :=
      .seq (.setConst 7 0)
        (.seq (.setConst 8 0)
          (.seq (.copy 9 1)
            (.seq (.whileNZ 9 searchBody)
              (.copy 0 7))))
    let checkWitness : OracleStmt :=
      .seq (.add 5 2 6)
        (.seq (.sub 5 5 4)
          (.ifZero 5 searchBlock (.setConst 0 1)))
    let afterPow : OracleStmt :=
      .seq (.add 5 0 6)
        (.seq (.sub 5 4 5)
          (.ifZero 5 checkWitness (.setConst 0 0)))
    let st1 := runSteps A dummyProver cap 2 st0
    have hst1 : st1 = { st0 with stack := pow2Prog 4 1 5 6 :: afterPow :: [] } := by
      simp [st1, st0, initState, lROHCoNPStmt, afterPow, checkWitness, searchBlock, searchBody,
        runSteps_succ, stepOnce, n, hne0]
    let st2 := runSteps A dummyProver cap (4 * n + 7) st1
    have hst2 := runSteps_pow2Prog A dummyProver cap 4 1 5 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      st1 [afterPow] (by rw [hst1]) n
      (by rw [hst1]; simp [st0, initState, n, Nat.mod_eq_of_lt hn_lt]) hcap_n
    have hst2_stk : st2.stack = [afterPow] := hst2.1
    have hst2_0 : st2.regs 0 = wordBits x := by
      rw [hst2.2.2.1 0 (by decide) (by decide) (by decide), hst1]
      simp [st0, initState, Nat.mod_eq_of_lt hw_lt]
    have hst2_1 : st2.regs 1 = n := by
      rw [hst2.2.2.1 1 (by decide) (by decide) (by decide), hst1]
      simp [st0, initState, n, Nat.mod_eq_of_lt hn_lt]
    have hst2_2 : st2.regs 2 = y := by
      rw [hst2.2.2.1 2 (by decide) (by decide) (by decide), hst1]
      simp [st0, initState, Nat.mod_eq_of_lt hy_lt_cap]
    have hst2_4 : st2.regs 4 = 2 ^ n := hst2.2.1
    have hst2_6 : st2.regs 6 = 1 := hst2.2.2.2
    -- 5 steps through `afterPow` up to branching on `2^n - (wordBits x + 1) = 0`
    let st3 := runSteps A dummyProver cap 5 st2
    have hsub_u_lt : 2 ^ n - (wordBits x + 1) < cap := by omega
    have hst3 : st3 =
        { st2 with
          stack := (if (2 ^ n - (wordBits x + 1)) % cap = 0 then checkWitness else .setConst 0 0)
            :: []
          regs := Function.update (Function.update st2.regs 5 (wordBits x + 1))
            5 (2 ^ n - (wordBits x + 1)) } := by
      have hm1 : (wordBits x + 1) % cap = wordBits x + 1 := Nat.mod_eq_of_lt hw1_lt
      have hm2 : (2 ^ n - (wordBits x + 1)) % cap = 2 ^ n - (wordBits x + 1) :=
        Nat.mod_eq_of_lt hsub_u_lt
      simp only [st3, afterPow, runSteps_succ, runSteps_zero, stepOnce, hst2_stk,
        MachineState.writeReg, Function.update_apply, hst2_0, hst2_4, hst2_6, hm1, hm2,
        ↓reduceIte]
      simp [hm2]
    have hsub_u_zero : (2 ^ n - (wordBits x + 1)) % cap = 0 ↔ isUnary x = true := by
      have hiff : wordBits x + 1 = 2 ^ n ↔ isUnary x = true := wordBits_succ_eq_pow_iff x
      have hle : wordBits x + 1 ≤ 2 ^ n := wordBits_lt_pow x
      rw [Nat.mod_eq_of_lt hsub_u_lt, ← hiff]
      omega
    by_cases hun : isUnary x = true
    · have hu0 : (2 ^ n - (wordBits x + 1)) % cap = 0 := hsub_u_zero.mpr hun
      -- 5 steps through `checkWitness`
      let st4 := runSteps A dummyProver cap 5 st3
      have hst3_stk : st3.stack = [checkWitness] := by rw [hst3]; simp [hu0]
      have hst3_2 : st3.regs 2 = y := by rw [hst3]; simp [hst2_2]
      have hst3_4 : st3.regs 4 = 2 ^ n := by rw [hst3]; simp [hst2_4]
      have hst3_6 : st3.regs 6 = 1 := by rw [hst3]; simp [hst2_6]
      have hst3_1 : st3.regs 1 = n := by rw [hst3]; simp [hst2_1]
      have hsub_y_lt : y + 1 - 2 ^ n < cap := by omega
      have hst4 : st4 =
          { st3 with
            stack := (if (y + 1 - 2 ^ n) % cap = 0 then searchBlock else .setConst 0 1) :: []
            regs := Function.update (Function.update st3.regs 5 (y + 1)) 5 (y + 1 - 2 ^ n) } := by
        have hm1 : (y + 1) % cap = y + 1 := Nat.mod_eq_of_lt hy1_lt_cap
        have hm2 : (y + 1 - 2 ^ n) % cap = y + 1 - 2 ^ n := Nat.mod_eq_of_lt hsub_y_lt
        simp only [st4, checkWitness, runSteps_succ, runSteps_zero, stepOnce, hst3_stk,
          ↓reduceIte, MachineState.writeReg, Function.update_apply, hst3_2, hst3_4, hst3_6,
          hm1, hm2]
        simp [hm2]
      by_cases hy2n : y < 2 ^ n
      · have hy0 : (y + 1 - 2 ^ n) % cap = 0 := by
          rw [Nat.mod_eq_of_lt hsub_y_lt]; omega
        -- 7 steps setup of `searchBlock` before `whileNZ 9`
        let st5 := runSteps A dummyProver cap 7 st4
        have hst4_stk : st4.stack = [searchBlock] := by rw [hst4]; simp [hy0]
        have hst4_1 : st4.regs 1 = n := by rw [hst4]; simp [hst3_1]
        have hst4_2 : st4.regs 2 = y := by rw [hst4]; simp [hst3_2]
        have hst4_6 : st4.regs 6 = 1 := by rw [hst4]; simp [hst3_6]
        have hst5 : st5.stack = .whileNZ 9 searchBody :: .copy 0 7 :: [] ∧
            st5.regs 1 = n ∧ st5.regs 2 = y ∧ st5.regs 6 = 1 ∧
            st5.regs 7 = 0 ∧ st5.regs 8 = 0 ∧ st5.regs 9 = n := by
          have hmn : n % cap = n := Nat.mod_eq_of_lt hn_lt
          simp only [st5, searchBlock, runSteps_succ, runSteps_zero, stepOnce, hst4_stk,
            ↓reduceIte, MachineState.writeReg, Function.update_apply, hst4_1, hst4_2, hst4_6,
            Nat.zero_mod, hmn]
          simp [hst4_1, hst4_2, hst4_6, hmn]
        -- Loop invariant for `whileNZ 9 searchBody`: 13 steps per iteration + 1 exit step
        have hloop : ∀ (rem i fnd : Nat) (s : MachineState),
            i + rem = n → (fnd = 0 ∨ fnd = 1) →
            s.stack = .whileNZ 9 searchBody :: .copy 0 7 :: [] →
            s.regs 1 = n → s.regs 2 = y → s.regs 6 = 1 →
            s.regs 7 = fnd → s.regs 8 = i → s.regs 9 = rem →
            let w := runSteps A dummyProver cap (13 * rem + 1) s
            w.stack = [.copy 0 7] ∧ (w.regs 7 = 0 ∨ w.regs 7 = 1) ∧
            (w.regs 7 = 1 ↔ fnd = 1 ∨ ∃ j, i ≤ j ∧ j < n ∧ A (sliceBit n y j) = true) := by
          intro rem
          induction rem with
          | zero =>
            intro i fnd s hirem hfnd hstk h1 h2 h6 h7 h8 h9
            refine ⟨by simp [runSteps_succ, stepOnce, hstk, h9],
              by simpa [runSteps_succ, stepOnce, hstk, h9, h7] using hfnd, ?_⟩
            simp only [Nat.mul_zero, Nat.zero_add, runSteps_succ, runSteps_zero, stepOnce, hstk,
              h9, Nat.zero_mod, ↓reduceIte, h7]
            constructor
            · intro h; exact Or.inl h
            · rintro (h | ⟨j, hj1, hj2, _⟩)
              · exact h
              · omega
          | succ r ih =>
            intro i fnd s hirem hfnd hstk h1 h2 h6 h7 h8 h9
            have hi_lt_n : i < n := by omega
            have hr1_lt : r + 1 < cap := by omega
            have hne_r : (r + 1) % cap ≠ 0 := by rw [Nat.mod_eq_of_lt hr1_lt]; omega
            have hp1_lt : Nat.pair y i < cap := by
              have h1' : Nat.pair y i < 2 ^ n * 2 ^ n :=
                pair_lt_mul_self hy2n (lt_trans hi_lt_n Nat.lt_two_pow_self)
              have h2' : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
              have h3' : 2 ^ (2 * n) ≤ 2 ^ (4 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            have hp2_lt : sliceBit n y i < cap := lt_trans (sliceBit_lt_pow hn1 hy2n hi_lt_n) hcap_4n
            have hi1_lt : i + 1 < cap := by omega
            have hr_lt : r < cap := by omega
            let s1 := runSteps A dummyProver cap 13 s
            let fnd' : Nat := if A (sliceBit n y i) then 1 else fnd
            have hfnd' : fnd' = 0 ∨ fnd' = 1 := by
              dsimp [fnd']; split_ifs <;> [exact Or.inr rfl; exact hfnd]
            have hs1 : s1.stack = .whileNZ 9 searchBody :: .copy 0 7 :: [] ∧
                s1.regs 1 = n ∧ s1.regs 2 = y ∧ s1.regs 6 = 1 ∧
                s1.regs 7 = fnd' ∧ s1.regs 8 = i + 1 ∧ s1.regs 9 = r := by
              have hmp1 : Nat.pair y i % cap = Nat.pair y i := Nat.mod_eq_of_lt hp1_lt
              have hmp2 : Nat.pair n (Nat.pair y i) % cap = Nat.pair n (Nat.pair y i) :=
                Nat.mod_eq_of_lt hp2_lt
              have hm1 : 1 % cap = 1 := Nat.mod_eq_of_lt hcap1
              have hmi1 : (i + 1) % cap = i + 1 := Nat.mod_eq_of_lt hi1_lt
              have hmr : r % cap = r := Nat.mod_eq_of_lt hr_lt
              let smid := runSteps A dummyProver cap 7 s
              have hsmid : smid.stack =
                  [.seq (.ifZero 5 .skip (.setConst 7 1))
                    (.seq (.add 8 8 6) (.sub 9 9 6)),
                    .whileNZ 9 searchBody, .copy 0 7] ∧
                  smid.regs 1 = n ∧ smid.regs 2 = y ∧ smid.regs 6 = 1 ∧
                  smid.regs 7 = fnd ∧ smid.regs 8 = i ∧ smid.regs 9 = r + 1 ∧
                  smid.regs 5 = (if A (sliceBit n y i) then 1 else 0) % cap := by
                have hq_step : smid =
                    { s with
                      stack := [.seq (.ifZero 5 .skip (.setConst 7 1))
                        (.seq (.add 8 8 6) (.sub 9 9 6)),
                        .whileNZ 9 searchBody, .copy 0 7]
                      regs := Function.update (Function.update (Function.update s.regs
                        10 (Nat.pair y i)) 10 (Nat.pair n (Nat.pair y i)))
                        5 ((if A (Nat.pair n (Nat.pair y i)) then 1 else 0) % cap)
                      queries := Nat.pair n (Nat.pair y i) :: s.queries } := by
                  simp only [smid, searchBody, runSteps_succ, runSteps_zero, stepOnce, hstk, h9,
                    hne_r, ↓reduceIte, MachineState.writeReg, Function.update_apply, h1, h2, h8,
                    hmp1, hmp2]
                  simp [hmp2]
                rw [hq_step]
                simp [h1, h2, h6, h7, h8, h9, sliceBit]
                rfl
              have hs1_eq : s1 = runSteps A dummyProver cap 6 smid := by
                change runSteps A dummyProver cap (7 + 6) s = runSteps A dummyProver cap 6 smid
                rw [runSteps_add]
              rw [hs1_eq]
              dsimp only [fnd']
              cases hA : A (sliceBit n y i) with
              | false =>
                have hm5 : smid.regs 5 = 0 := by
                  rw [hsmid.2.2.2.2.2.2.2, hA]; simp
                simp only [runSteps_succ, runSteps_zero, stepOnce, hsmid.1, hm5,
                  Nat.zero_mod, ↓reduceIte, MachineState.writeReg, Function.update_apply,
                  hsmid.2.1, hsmid.2.2.1, hsmid.2.2.2.1, hsmid.2.2.2.2.1, hsmid.2.2.2.2.2.1,
                  hsmid.2.2.2.2.2.2.1, hmi1, Nat.add_sub_cancel, hmr]
                simp [hsmid.2.1, hsmid.2.2.1, hsmid.2.2.2.1, hsmid.2.2.2.2.1, hmi1, hmr]
              | true =>
                have hm5 : smid.regs 5 = 1 := by
                  rw [hsmid.2.2.2.2.2.2.2, hA]; simpa using hm1
                have h1ne0 : (1 : Nat) ≠ 0 := by decide
                simp only [runSteps_succ, runSteps_zero, stepOnce, hsmid.1, hm5,
                  hm1, h1ne0, ↓reduceIte, MachineState.writeReg, Function.update_apply,
                  hsmid.2.1, hsmid.2.2.1, hsmid.2.2.2.1, hsmid.2.2.2.2.1, hsmid.2.2.2.2.2.1,
                  hsmid.2.2.2.2.2.2.1, hmi1, Nat.add_sub_cancel, hmr]
                simp [hsmid.2.1, hsmid.2.2.1, hsmid.2.2.2.1, hm1, hmi1, hmr]
            have hrun : runSteps A dummyProver cap (13 * (r + 1) + 1) s =
                runSteps A dummyProver cap (13 * r + 1) s1 := by
              have heq : 13 * (r + 1) + 1 = 13 + (13 * r + 1) := by omega
              rw [heq, runSteps_add]
            have hih := ih (i + 1) fnd' s1 (by omega) hfnd' hs1.1 hs1.2.1 hs1.2.2.1
              hs1.2.2.2.1 hs1.2.2.2.2.1 hs1.2.2.2.2.2.1 hs1.2.2.2.2.2.2
            rw [hrun]
            refine ⟨hih.1, hih.2.1, ?_⟩
            rw [hih.2.2]
            constructor
            · rintro (h | ⟨j, hj1, hj2, hAj⟩)
              · dsimp [fnd'] at h
                cases hA : A (sliceBit n y i) with
                | true => exact Or.inr ⟨i, le_rfl, hi_lt_n, hA⟩
                | false => simp [hA] at h; exact Or.inl h
              · exact Or.inr ⟨j, by omega, hj2, hAj⟩
            · rintro (h | ⟨j, hj1, hj2, hAj⟩)
              · left; dsimp [fnd']; split_ifs <;> [rfl; exact h]
              · by_cases hji : j = i
                · subst hji; left; simp [fnd', hAj]
                · right; exact ⟨j, by omega, hj2, hAj⟩
        let tLoop := 13 * n + 1
        let st6 := runSteps A dummyProver cap tLoop st5
        have hst6 := hloop n 0 0 st5 (by omega) (Or.inl rfl)
          hst5.1 hst5.2.1 hst5.2.2.1 hst5.2.2.2.1 hst5.2.2.2.2.1 hst5.2.2.2.2.2.1 hst5.2.2.2.2.2.2
        have hst6_stk : st6.stack = [.copy 0 7] := hst6.1
        let st7 := runSteps A dummyProver cap 1 st6
        have hst7_stk : st7.stack = [] := by
          simp [st7, runSteps_succ, stepOnce, hst6_stk, MachineState.writeReg]
        have hst7_0 : st7.regs 0 = st6.regs 7 % cap := by
          simp [st7, runSteps_succ, stepOnce, hst6_stk, MachineState.writeReg]
        let tTot := 2 + (4 * n + 7) + 5 + 5 + 7 + tLoop + 1
        have hrunTot : runSteps A dummyProver cap tTot st0 = st7 := by
          simp only [st7, st6, st5, st4, st3, st2, st1, tTot, ← runSteps_add]
          congr 1
        have heq := runSteps_eq_of_halted_le A dummyProver cap tTot (lROHCoNPVerifier.timePoly.eval n)
          st0 (by dsimp [tTot, tLoop]; rw [hT]; omega) (by rw [hrunTot]; exact hst7_stk)
        refine ⟨by
          change (runSteps A dummyProver cap (lROHCoNPVerifier.timePoly.eval n) st0).stack = []
          rw [heq, hrunTot]; exact hst7_stk, ?_⟩
        simp only [OracleCoNPVerifier.accepts, OracleCoNPVerifier.run, stateAccepts]
        change decide ((runSteps A dummyProver cap (lROHCoNPVerifier.timePoly.eval n) st0).regs 0 %
          cap ≠ 0) = true ↔ _
        rw [heq, hrunTot, hst7_0, Nat.mod_mod, decide_eq_true_iff]
        have hst6_01 : st6.regs 7 = 0 ∨ st6.regs 7 = 1 := hst6.2.1
        have hlt7 : st6.regs 7 < cap := by rcases hst6_01 with h | h <;> omega
        rw [Nat.mod_eq_of_lt hlt7]
        have hiff7 : st6.regs 7 ≠ 0 ↔ st6.regs 7 = 1 := by
          rcases hst6_01 with h | h <;> simp [h]
        rw [hiff7, hst6.2.2]
        simp [hun, hn1, hy2n, n]
      · have hyne : (y + 1 - 2 ^ n) % cap ≠ 0 := by
          rw [Nat.mod_eq_of_lt hsub_y_lt]; omega
        let st5 := runSteps A dummyProver cap 1 st4
        have hst5_stk : st5.stack = [] := by
          simp [st5, runSteps_succ, stepOnce, hst4, hyne, MachineState.writeReg]
        have hst5_0 : st5.regs 0 = 1 % cap := by
          simp [st5, runSteps_succ, stepOnce, hst4, hyne, MachineState.writeReg]
        let tTot := 2 + (4 * n + 7) + 5 + 5 + 1
        have hrunTot : runSteps A dummyProver cap tTot st0 = st5 := by
          dsimp [tTot, st5, st4, st3, st2, st1]
          rw [runSteps_add, runSteps_add, runSteps_add, runSteps_add]
        have heq := runSteps_eq_of_halted_le A dummyProver cap tTot (lROHCoNPVerifier.timePoly.eval n)
          st0 (by dsimp [tTot]; rw [hT]; omega) (by rw [hrunTot]; exact hst5_stk)
        refine ⟨by
          change (runSteps A dummyProver cap (lROHCoNPVerifier.timePoly.eval n) st0).stack = []
          rw [heq, hrunTot]; exact hst5_stk, ?_⟩
        simp only [OracleCoNPVerifier.accepts, OracleCoNPVerifier.run, stateAccepts]
        change decide ((runSteps A dummyProver cap (lROHCoNPVerifier.timePoly.eval n) st0).regs 0 %
          cap ≠ 0) = true ↔ _
        rw [heq, hrunTot, hst5_0, Nat.mod_mod, Nat.mod_eq_of_lt hcap1]
        simp [hun, hn1, hy2n, n]
    · have hune : (2 ^ n - (wordBits x + 1)) % cap ≠ 0 := fun h => hun (hsub_u_zero.mp h)
      let st4 := runSteps A dummyProver cap 1 st3
      have hst4_stk : st4.stack = [] := by
        simp [st4, runSteps_succ, stepOnce, hst3, hune, MachineState.writeReg]
      have hst4_0 : st4.regs 0 = 0 % cap := by
        simp [st4, runSteps_succ, stepOnce, hst3, hune, MachineState.writeReg]
      let tTot := 2 + (4 * n + 7) + 5 + 1
      have hrunTot : runSteps A dummyProver cap tTot st0 = st4 := by
        dsimp [tTot, st4, st3, st2, st1]
        rw [runSteps_add, runSteps_add, runSteps_add]
      have heq := runSteps_eq_of_halted_le A dummyProver cap tTot (lROHCoNPVerifier.timePoly.eval n)
        st0 (by dsimp [tTot]; rw [hT]; omega) (by rw [hrunTot]; exact hst4_stk)
      refine ⟨by
        change (runSteps A dummyProver cap (lROHCoNPVerifier.timePoly.eval n) st0).stack = []
        rw [heq, hrunTot]; exact hst4_stk, ?_⟩
      simp only [OracleCoNPVerifier.accepts, OracleCoNPVerifier.run, stateAccepts]
      change decide ((runSteps A dummyProver cap (lROHCoNPVerifier.timePoly.eval n) st0).regs 0 %
        cap ≠ 0) = true ↔ _
      rw [heq, hrunTot, hst4_0, Nat.mod_mod, Nat.zero_mod]
      simp [hun]

/-- **Unconditional `L_ROH(A) ∈ co-NP^A`:** For every oracle `A`, the concrete verifier
`lROHCoNPVerifier` decides `L_ROH A` in `co-NP^A`. -/
theorem lROH_in_coNPA (A : Oracle) : InCoNPA A (L_ROH A) := by
  refine ⟨lROHCoNPVerifier, fun n => by simp [lROHCoNPVerifier, PolyBound.eval],
    fun x y hy => (lROHCoNPVerifier_spec A x y hy).1, ?_⟩
  intro x
  rw [lROH_eq_true_iff]
  have hle : x.length ≤ lROHCoNPVerifier.witPoly.eval x.length := by
    simp [lROHCoNPVerifier, PolyBound.eval]; omega
  have hpow : 2 ^ x.length ≤ 2 ^ lROHCoNPVerifier.witPoly.eval x.length :=
    Nat.pow_le_pow_right (by norm_num) hle
  constructor
  · rintro ⟨hun, hlen, hall⟩ y hy
    exact (lROHCoNPVerifier_spec A x y hy).2.mpr ⟨hun, hlen, hall y⟩
  · intro hall
    have h0 := (lROHCoNPVerifier_spec A x 0 (Nat.two_pow_pos _)).2.mp
      (hall 0 (Nat.two_pow_pos _))
    refine ⟨h0.1, h0.2.1, fun y hy => ?_⟩
    exact ((lROHCoNPVerifier_spec A x y (lt_of_lt_of_le hy hpow)).2.mp
      (hall y (lt_of_lt_of_le hy hpow))).2.2 hy

/-- **Unconditional `L_ROH(A) ∈ PSPACE^A`:** For every oracle `A`, `L_ROH A` is decided in
polynomial space by compiling `lROHCoNPVerifier`. -/
theorem lROH_in_PSPACEA (A : Oracle) : InPSPACEA A (L_ROH A) :=
  inCoNPA_subset_inPSPACEA A (L_ROH A) (lROH_in_coNPA A)

/-- Constant-reject `OracleIPVerifier` deciding the empty language (and hence `L_ROH emptyOracle`)
in `0` rounds and `0` queries. -/
def emptyLangIPVerifier : OracleIPVerifier :=
  { stmt := .setConst 0 0
    timePoly := ⟨0, 0⟩
    randPoly := ⟨0, 0⟩
    spacePoly := ⟨0, 0⟩ }

/-- Under the empty oracle `emptyOracle`, `L_ROH emptyOracle` belongs to `IP^{emptyOracle}`. -/
theorem lROH_emptyOracle_in_IPA : InIPA emptyOracle (L_ROH emptyOracle) := by
  refine ⟨emptyLangIPVerifier, fun x => ?_⟩
  rw [lROH_emptyOracle]
  simp only [OracleIPVerifier.succeedsAt, Bool.false_eq_true, ↓reduceIte]
  intro P
  have hacc : ∀ r, emptyLangIPVerifier.accepts emptyOracle x r P = false := by
    intro r
    have hT : emptyLangIPVerifier.timePoly.eval x.length = x.length + 3 := by
      simp [emptyLangIPVerifier, PolyBound.eval]; omega
    let cap := 2 ^ emptyLangIPVerifier.spacePoly.eval x.length
    have h1 : runSteps emptyOracle P cap 1 (initState x 0 r cap (.setConst 0 0)) =
        { initState x 0 r cap (.setConst 0 0) with
          stack := []
          regs := Function.update (initState x 0 r cap (.setConst 0 0)).regs 0 (0 % cap) } := by
      simp [runSteps_succ, stepOnce, initState, MachineState.writeReg]
    have heq := runSteps_eq_of_halted_le emptyOracle P cap 1
      (emptyLangIPVerifier.timePoly.eval x.length) (initState x 0 r cap (.setConst 0 0))
      (by rw [hT]; omega) (by rw [h1])
    simp only [OracleIPVerifier.accepts, OracleIPVerifier.run, stateAccepts]
    change decide ((runSteps emptyOracle P cap (emptyLangIPVerifier.timePoly.eval x.length)
      (initState x 0 r cap (.setConst 0 0))).regs 0 % cap ≠ 0) = false
    rw [heq, h1]
    simp
  have hzero : emptyLangIPVerifier.accCount emptyOracle x P = 0 := by
    unfold OracleIPVerifier.accCount
    simp [hacc]
  rw [hzero]
  simp

/-! ## Section 6: Exact Dyadic-Cylinder Outer Measure and Cantor Product Measure -/

/-- A finite cylinder set in Cantor space `{0,1}^ℕ`, prescribing Boolean values on a finite
`support : Finset Nat`. -/
structure Cylinder where
  -- Finite set of constrained coordinates.
  support : Finset Nat
  -- Prescribed Boolean values on `support`.
  val : Nat → Bool

/-- Membership of an oracle `A` in a finite cylinder `c`. -/
def Cylinder.mem (c : Cylinder) (A : Oracle) : Prop :=
  ∀ i ∈ c.support, A i = c.val i

/-- The subset of Cantor space determined by a cylinder `c`. -/
def Cylinder.toSet (c : Cylinder) : Set Oracle :=
  {A | c.mem A}

/-- Exact rational dyadic measure `(1 / 2) ^ |support|` of a cylinder `c`. -/
def Cylinder.weight (c : Cylinder) : Rat :=
  (1 / 2 : Rat) ^ c.support.card

/-- Every cylinder has non-negative dyadic weight. -/
theorem Cylinder.weight_nonneg (c : Cylinder) : 0 ≤ c.weight := by
  unfold Cylinder.weight
  positivity

/-- A subset `E ⊆ {0,1}^ℕ` has **constructive dyadic outer measure zero** (`IsDyadicNull E`)
iff for every rational `ε > 0`, `E` is covered by a countable family of finite cylinders whose
finite partial weight sums all stay strictly below `ε`. -/
def IsDyadicNull (E : Set Oracle) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ C : Nat → Cylinder,
      (∀ A ∈ E, ∃ k : Nat, (C k).mem A) ∧
      (∀ N : Nat, ∑ k ∈ Finset.range N, (C k).weight < ε)

/-- A predicate on random oracles holds with probability `0` iff its satisfying set is dyadic
null. -/
def ProbZero (P : Oracle → Prop) : Prop :=
  IsDyadicNull {A | P A}

/-- A predicate on random oracles holds with probability `1` iff its complement is dyadic null. -/
def ProbOne (P : Oracle → Prop) : Prop :=
  IsDyadicNull {A | ¬ P A}

/-- Subsets of dyadic-null sets are dyadic null. -/
theorem isDyadicNull_mono {E F : Set Oracle} (hsub : E ⊆ F) (hF : IsDyadicNull F) :
    IsDyadicNull E := by
  intro ε hε
  obtain ⟨C, hcov, hsum⟩ := hF ε hε
  exact ⟨C, fun A hA => hcov A (hsub hA), hsum⟩

/-- Finite geometric series identity for `(1 / 2 : Rat) ^ (i + 1)`. -/
theorem sum_half_pow_succ_lt_one (N : Nat) :
    ∑ i ∈ Finset.range N, ((1 / 2 : Rat) ^ (i + 1)) < 1 := by
  have h : ∀ k : Nat, ∑ i ∈ Finset.range k, ((1 / 2 : Rat) ^ (i + 1)) = 1 - (1 / 2 : Rat) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h N]
  have hpos : (0 : Rat) < (1 / 2 : Rat) ^ N := by positivity
  linarith

/-- For every positive rational `ε > 0`, some power `(1 / 2 : Rat) ^ k` is strictly less than `ε`. -/
theorem exists_half_pow_lt {ε : Rat} (hε : 0 < ε) :
    ∃ k : Nat, (1 / 2 : Rat) ^ k < ε := by
  refine ⟨ε.den, ?_⟩
  have hnum : (1 : Int) ≤ ε.num := by
    have hpos : (0 : Int) < ε.num := Rat.num_pos.mpr hε
    omega
  have hnum_rat : (1 : Rat) ≤ (ε.num : Rat) := by exact_mod_cast hnum
  have hden_pos : (0 : Rat) < (ε.den : Rat) := by exact_mod_cast ε.den_pos
  have hden_lt : (ε.den : Rat) < ((2 ^ ε.den : Nat) : Rat) := by
    exact_mod_cast Nat.lt_two_pow_self
  have hpow_pos : (0 : Rat) < ((2 ^ ε.den : Nat) : Rat) := by positivity
  have hinv : (1 / 2 : Rat) ^ ε.den = 1 / ((2 ^ ε.den : Nat) : Rat) := by
    rw [one_div, inv_pow, one_div]; push_cast; rfl
  rw [hinv]
  have h1 : 1 / ((2 ^ ε.den : Nat) : Rat) < 1 / (ε.den : Rat) := by
    rw [div_lt_div_iff₀ hpow_pos hden_pos]
    linarith
  have h2 : 1 / (ε.den : Rat) ≤ ε := by
    calc (1 : Rat) / (ε.den : Rat)
        ≤ (ε.num : Rat) / (ε.den : Rat) := div_le_div_of_nonneg_right hnum_rat (le_of_lt hden_pos)
      _ = ε := Rat.num_div_den ε
  linarith

/-- The empty set of oracles is dyadic null. -/
theorem isDyadicNull_empty : IsDyadicNull (∅ : Set Oracle) := by
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_half_pow_lt hε
  refine ⟨fun m => ⟨Finset.range (k₀ + m + 1), fun _ => false⟩,
    fun _ hA => False.elim hA, ?_⟩
  intro N
  have hsum : ∑ m ∈ Finset.range N,
      ({ support := Finset.range (k₀ + m + 1), val := fun _ => false } : Cylinder).weight =
      (1 / 2 : Rat) ^ k₀ * ∑ m ∈ Finset.range N, (1 / 2 : Rat) ^ (m + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Cylinder.weight, Finset.card_range]
    have heq : k₀ + m + 1 = k₀ + (m + 1) := by omega
    rw [heq, pow_add]
  rw [hsum]
  have hpos : (0 : Rat) < (1 / 2 : Rat) ^ k₀ := by positivity
  have hlt1 : ∑ m ∈ Finset.range N, (1 / 2 : Rat) ^ (m + 1) < 1 := sum_half_pow_succ_lt_one N
  nlinarith

/-- **Countable Union Closure of `IsDyadicNull`:** Any countable union of dyadic-null sets is
dyadic null (allocating `ε / 2 ^ (i + 1)` to the `i`-th set and interleaving via `Nat.unpair`). -/
theorem isDyadicNull_iUnion {ι : Type*} [Countable ι] (E : ι → Set Oracle)
    (hE : ∀ i, IsDyadicNull (E i)) : IsDyadicNull (⋃ i, E i) := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let E' : Nat → Set Oracle := fun n =>
    if h : ∃ i : ι, f i = n then E (Classical.choose h) else ∅
  have hsub : (⋃ i, E i) ⊆ ⋃ n : Nat, E' n := by
    intro A hA
    simp only [Set.mem_iUnion] at hA ⊢
    obtain ⟨i, hi⟩ := hA
    refine ⟨f i, ?_⟩
    have hex : ∃ j : ι, f j = f i := ⟨i, rfl⟩
    simp only [E', hex, ↓reduceDIte]
    have hch : Classical.choose hex = i := hf (Classical.choose_spec hex)
    rwa [hch]
  apply isDyadicNull_mono hsub
  have hE' : ∀ n : Nat, IsDyadicNull (E' n) := by
    intro n
    by_cases h : ∃ i : ι, f i = n
    · simpa [E', h] using hE (Classical.choose h)
    · simpa [E', h] using isDyadicNull_empty
  intro ε hε
  have hchoice : ∀ n : Nat,
      ∃ C : Nat → Cylinder,
        (∀ A ∈ E' n, ∃ k : Nat, (C k).mem A) ∧
        (∀ N : Nat, ∑ k ∈ Finset.range N, (C k).weight < ε * (1 / 2 : Rat) ^ (n + 1)) := by
    intro n
    have hεn : 0 < ε * (1 / 2 : Rat) ^ (n + 1) := by positivity
    exact hE' n _ hεn
  choose C hCcov hCsum using hchoice
  refine ⟨fun m => C (Nat.unpair m).1 (Nat.unpair m).2, ?_, ?_⟩
  · intro A hA
    simp only [Set.mem_iUnion] at hA
    obtain ⟨n, hAn⟩ := hA
    obtain ⟨k, hk⟩ := hCcov n A hAn
    refine ⟨Nat.pair n k, ?_⟩
    simpa [Nat.unpair_pair] using hk
  · intro N
    have hinj : Set.InjOn Nat.unpair (Finset.range N : Set Nat) :=
      fun a _ b _ hab => by simpa [Nat.pair_unpair] using congrArg (fun p => Nat.pair p.1 p.2) hab
    have hmap : (Finset.range N).image Nat.unpair ⊆ Finset.range N ×ˢ Finset.range N := by
      intro p hp
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_product] at hp ⊢
      obtain ⟨m, hm, rfl⟩ := hp
      exact ⟨lt_of_le_of_lt (Nat.unpair_left_le m) hm,
        lt_of_le_of_lt (Nat.unpair_right_le m) hm⟩
    have h1 : ∑ m ∈ Finset.range N, (C (Nat.unpair m).1 (Nat.unpair m).2).weight =
        ∑ p ∈ (Finset.range N).image Nat.unpair, (C p.1 p.2).weight := by
      rw [Finset.sum_image hinj]
    have h2 : ∑ p ∈ (Finset.range N).image Nat.unpair, (C p.1 p.2).weight ≤
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, (C p.1 p.2).weight :=
      Finset.sum_le_sum_of_subset_of_nonneg hmap (fun p _ _ => (C p.1 p.2).weight_nonneg)
    have h3 : ∑ p ∈ Finset.range N ×ˢ Finset.range N, (C p.1 p.2).weight =
        ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, (C i k).weight :=
      Finset.sum_product (Finset.range N) (Finset.range N) (fun p => (C p.1 p.2).weight)
    have h4 : ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, (C i k).weight ≤
        ∑ i ∈ Finset.range N, ε * (1 / 2 : Rat) ^ (i + 1) :=
      Finset.sum_le_sum (fun i _ => le_of_lt (hCsum i N))
    have h5 : ∑ i ∈ Finset.range N, ε * (1 / 2 : Rat) ^ (i + 1) =
        ε * ∑ i ∈ Finset.range N, (1 / 2 : Rat) ^ (i + 1) := by
      rw [Finset.mul_sum]
    have h6 : ε * ∑ i ∈ Finset.range N, (1 / 2 : Rat) ^ (i + 1) < ε * 1 :=
      mul_lt_mul_of_pos_left (sum_half_pow_succ_lt_one N) hε
    linarith

/-! ### Bridge to Mathlib's Cantor-Space Product Probability Measure (`Measure.infinitePi`) -/

/-- The fair coin probability measure on `Bool`. -/
noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- The fair coin is a probability measure. -/
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

/-- Each outcome of the fair coin has probability `1 / 2`. -/
theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  rw [coin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformOfFintype_apply]
  simp

/-- The uniform random oracle probability measure on Cantor space `ℕ → Bool`, defined as the
infinite product of independent fair coins (`Measure.infinitePi`). -/
noncomputable def cantorMeasure : Measure Oracle := Measure.infinitePi (fun _ => coin)

/-- `cantorMeasure` is a probability measure (`cantorMeasure Set.univ = 1`). -/
instance : IsProbabilityMeasure cantorMeasure := by unfold cantorMeasure; infer_instance

/-- Every finite cylinder `c` is a coordinate box `Set.pi c.support (fun i => {c.val i})`. -/
theorem cylinder_toSet_eq_pi (c : Cylinder) :
    c.toSet = Set.pi (c.support : Set Nat) (fun i => {c.val i}) := by
  ext A
  simp [Cylinder.toSet, Cylinder.mem, Set.mem_pi]

/-- Exact `cantorMeasure` of any finite cylinder `c`: `(2⁻¹ : ENNReal) ^ c.support.card`. -/
theorem cantorMeasure_cylinder (c : Cylinder) :
    cantorMeasure c.toSet = (2⁻¹ : ENNReal) ^ c.support.card := by
  rw [cylinder_toSet_eq_pi, cantorMeasure, Measure.infinitePi_pi]
  · simp [coin_singleton]
  · intro i _; exact measurableSet_singleton (c.val i)

/-- Exact equality between `cantorMeasure c.toSet` and `ENNReal.ofReal (c.weight : ℝ)`. -/
theorem cantorMeasure_cylinder_eq_ofReal (c : Cylinder) :
    cantorMeasure c.toSet = ENNReal.ofReal (c.weight : Real) := by
  rw [cantorMeasure_cylinder]
  unfold Cylinder.weight
  push_cast
  rw [ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

/-- **Soundness Bridge (Outer Measure Zero → Cantor Measure Zero):** Every constructive dyadic
null set has `cantorMeasure E = 0`. -/
theorem isDyadicNull_imp_cantorMeasure_zero {E : Set Oracle} (h : IsDyadicNull E) :
    cantorMeasure E = 0 := by
  have hle : ∀ n : Nat, cantorMeasure E ≤ (2⁻¹ : ENNReal) ^ n := by
    intro n
    have hε : (0 : Rat) < (1 / 2 : Rat) ^ n := by positivity
    obtain ⟨C, hcov, hsum⟩ := h _ hε
    have hsub : E ⊆ ⋃ k : Nat, (C k).toSet := by
      intro A hA
      simp only [Set.mem_iUnion]
      exact hcov A hA
    calc cantorMeasure E
        ≤ cantorMeasure (⋃ k : Nat, (C k).toSet) := measure_mono hsub
      _ ≤ ∑' k : Nat, cantorMeasure (C k).toSet := measure_iUnion_le _
      _ ≤ (2⁻¹ : ENNReal) ^ n := by
          apply ENNReal.tsum_le_of_sum_range_le
          intro N
          have hfin : ∑ k ∈ Finset.range N, cantorMeasure (C k).toSet =
              ENNReal.ofReal ((∑ k ∈ Finset.range N, (C k).weight : Rat) : Real) := by
            simp only [cantorMeasure_cylinder_eq_ofReal, Rat.cast_sum]
            rw [← ENNReal.ofReal_sum_of_nonneg]
            intro k _
            exact_mod_cast (C k).weight_nonneg
          rw [hfin]
          have hle_rat : (∑ k ∈ Finset.range N, (C k).weight : Rat) ≤ (1 / 2 : Rat) ^ n :=
            le_of_lt (hsum N)
          have hle_real : ((∑ k ∈ Finset.range N, (C k).weight : Rat) : Real) ≤
              (((1 / 2 : Rat) ^ n : Rat) : Real) := by exact_mod_cast hle_rat
          calc ENNReal.ofReal ((∑ k ∈ Finset.range N, (C k).weight : Rat) : Real)
              ≤ ENNReal.ofReal ((((1 / 2 : Rat) ^ n : Rat) : Real)) := ENNReal.ofReal_le_ofReal hle_real
            _ = (2⁻¹ : ENNReal) ^ n := by
                push_cast
                rw [ENNReal.ofReal_pow (by positivity), one_div,
                  ENNReal.ofReal_inv_of_pos (by norm_num)]
                simp
  have htend : Tendsto (fun n : Nat => (2⁻¹ : ENNReal) ^ n) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hle0 : cantorMeasure E ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall hle)
  exact le_antisymm hle0 bot_le

/-- Every `ProbOne` event holds `cantorMeasure`-almost everywhere (`∀ᵐ A ∂cantorMeasure, P A`). -/
theorem probOne_imp_ae {P : Oracle → Prop} (h : ProbOne P) :
    ∀ᵐ A ∂cantorMeasure, P A := by
  rw [ae_iff]
  exact isDyadicNull_imp_cantorMeasure_zero h

/-- Every `ProbOne` event has `cantorMeasure {A | P A} = 1`. -/
theorem probOne_imp_cantorMeasure_one {P : Oracle → Prop} (h : ProbOne P) :
    cantorMeasure {A | P A} = 1 := by
  have hzero : cantorMeasure {A | P A}ᶜ = 0 := isDyadicNull_imp_cantorMeasure_zero h
  have huniv : (Set.univ : Set Oracle) = {A | P A} ∪ {A | P A}ᶜ := (Set.union_compl_self _).symm
  have hle : cantorMeasure Set.univ ≤ cantorMeasure {A | P A} + cantorMeasure {A | P A}ᶜ := by
    rw [huniv]; exact measure_union_le _ _
  rw [measure_univ, hzero, add_zero] at hle
  exact le_antisymm prob_le_one hle

/-- No `ProbOne` event can be empty (and in particular, no `ProbOne` event is also `ProbZero`). -/
theorem probOne_imp_exists {P : Oracle → Prop} (h : ProbOne P) : ∃ A : Oracle, P A := by
  by_contra hnone
  push Not at hnone
  have hemp : {A : Oracle | P A} = ∅ := by ext A; simp [hnone A]
  have h1 := probOne_imp_cantorMeasure_one h
  rw [hemp, measure_empty] at h1
  exact zero_ne_one h1

/-- A `ProbZero` predicate cannot simultaneously be `ProbOne`. -/
theorem not_probOne_of_probZero {P : Oracle → Prop} (h : ProbZero P) : ¬ ProbOne P := by
  intro h1
  have hz : cantorMeasure {A | P A} = 0 := isDyadicNull_imp_cantorMeasure_zero h
  have ho : cantorMeasure {A | P A} = 1 := probOne_imp_cantorMeasure_one h1
  rw [hz] at ho
  exact zero_ne_one ho

end PNP.CCGH94
