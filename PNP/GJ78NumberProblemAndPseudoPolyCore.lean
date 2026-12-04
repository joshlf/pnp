/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Garey–Johnson (1978) Number Problems, Pseudo-Polynomial Time, and FPTAS Core

This module formalizes the foundational definitions and structural theorems of
M. R. Garey and D. S. Johnson, *"``Strong'' NP-Completeness Results: Motivation, Examples,
and Implications"*, *Journal of the ACM* **25**(3):499–508 (July 1978),
`doi:10.1145/322077.322090`.

## Contents

1. **Polynomial and Bivariate Polynomial Bounds (`Poly`, `BivarPoly`):**
   Monotone univariate bounds `c * (n + 1) ^ d` and bivariate bounds
   `c * (n + 1) ^ d₁ * (m + 1) ^ d₂` closed under addition, multiplication, univariate
   composition, and right-argument polynomial substitution.
2. **Number Problems & Polynomial-Magnitude Restrictions (`NumberProblem`, `restrictPoly`,
   `unaryVersion`):**
   Models decision problems equipped with input encoding length `bitLen : I → ℕ`
   (`Length[I]`) and largest numerical magnitude `maxVal : I → ℕ` (`Max[I]`), together
   with the polynomial-magnitude restriction `Π_p = { x | maxVal x ≤ p (bitLen x) }` and
   the unary-encoded counterpart `Π_unary` with `bitLen_unary x = bitLen x + maxVal x`.
3. **Step-Bounded Computational Model (`CompModel`):**
   An abstract step-bounded functional model for decision and computation time, supporting
   exact polynomial-time decidability (`InP`), pseudo-polynomial-time decidability
   (`IsPseudoPoly`), polynomial-time many-one reductions (`PolyReduces`), pseudo-polynomial
   transformations (`PseudoPolyTrans`), `NP`-hardness (`IsNPHard`), and strong
   `NP`-hardness (`IsStronglyNPHard`).
   *Model Scope Note:* Time bounds are measured in this abstract step-bounded functional
   model parameterized by `(bitLen, maxVal)`, rather than single-tape Turing-machine
   bit-encodings; a nontrivial consistency instantiation (`stepCountModel`) is included.
4. **Integer-Valued Optimization Problems & FPTAS (`IntOptProblem`, `HasFPTAS`,
   `gj78_fptas_implies_pseudopoly`):**
   Formalizes Garey–Johnson Theorem 6: for any integer-valued optimization problem with
   `optVal x ≤ q(bitLen x, maxVal x)`, evaluating an `FPTAS` at `k = q(bitLen x, maxVal x) + 1`
   (accuracy `ε = 1 / (q + 1)`) recovers `optVal x` **exact** in pseudo-polynomial time,
   and decides the associated threshold decision problem in pseudo-polynomial time.
5. **Weak `NP`-Completeness Benchmark (`SUBSET-SUM` and `PARTITION`):**
   Constructive `O(n · B)` dynamic-programming exact deciders `subsetSumDP` and
   `partitionDP`, with complete soundness/completeness proofs (`subsetSumDP_iff`,
   `partitionDP_iff`) and explicit bivariate polynomial step bounds (`subsetSumDP_steps_le`,
   `partitionDP_steps_le`).
-/

namespace PNP.GJ78StrongNP

/-! ## Section 1: Univariate and Bivariate Polynomial Bounds -/

/-- A monotone univariate polynomial upper bound `eval n = coeff * (n + 1) ^ deg`. -/
structure Poly where
  -- Leading positive/nonnegative coefficient.
  coeff : Nat
  -- Degree exponent.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluate a univariate polynomial bound `p` at `n : Nat` as `p.coeff * (n + 1) ^ p.deg`. -/
def Poly.eval (p : Poly) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `c`. -/
def Poly.const (c : Nat) : Poly := ⟨c, 0⟩

/-- Linear identity upper bound `1 * (n + 1) ^ 1`. -/
def Poly.idBound : Poly := ⟨1, 1⟩

/-- Pointwise sum upper bound of two univariate polynomials. -/
def Poly.add (p q : Poly) : Poly :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Pointwise product of two univariate polynomials. -/
def Poly.mul (p q : Poly) : Poly :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Composition upper bound dominating `p.eval (q.eval n)`. -/
def Poly.comp (p q : Poly) : Poly :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, q.deg * p.deg⟩

/-- `Poly.eval` is monotone in its argument `n`. -/
theorem Poly.eval_mono (p : Poly) {n m : Nat} (h : n ≤ m) :
    p.eval n ≤ p.eval m :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.deg)

/-- `Poly.eval` of a constant polynomial equals `c`. -/
@[simp] theorem Poly.eval_const (c n : Nat) : (Poly.const c).eval n = c := by
  simp [Poly.eval, Poly.const]

/-- `Poly.idBound` evaluates to `n + 1`. -/
@[simp] theorem Poly.eval_idBound (n : Nat) : Poly.idBound.eval n = n + 1 := by
  simp [Poly.eval, Poly.idBound]

/-- `Poly.add` dominates the pointwise sum `p.eval n + q.eval n`. -/
theorem Poly.add_le_eval (p q : Poly) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hp : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right h1 (Nat.le_max_left _ _)
  have hq : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right h1 (Nat.le_max_right _ _)
  simp only [Poly.eval, Poly.add, Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)

/-- `Poly.mul` equals the exact pointwise product `p.eval n * q.eval n`. -/
theorem Poly.eval_mul (p q : Poly) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  simp only [Poly.eval, Poly.mul, Nat.pow_add]
  ring

/-- `Poly.comp` dominates `p.eval (q.eval n)`. -/
theorem Poly.comp_le_eval (p q : Poly) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  have h1 : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow q.deg (n + 1) (Nat.succ_pos n)
  have hbase : q.eval n + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    simp only [Poly.eval, Nat.add_one_mul]
    exact Nat.add_le_add_left h1 _
  have hpow : (q.eval n + 1) ^ p.deg ≤ ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left hbase p.deg
  calc p.eval (q.eval n)
      = p.coeff * (q.eval n + 1) ^ p.deg := rfl
    _ ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
        Nat.mul_le_mul_left p.coeff hpow
    _ = p.coeff * ((q.coeff + 1) ^ p.deg * ((n + 1) ^ q.deg) ^ p.deg) := by
        rw [Nat.mul_pow]
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg) := by
        rw [← Nat.pow_mul, Nat.mul_assoc]
    _ = (p.comp q).eval n := rfl

/-- A monotone bivariate polynomial upper bound
`eval n m = coeff * (n + 1) ^ deg1 * (m + 1) ^ deg2`. -/
structure BivarPoly where
  -- Leading coefficient.
  coeff : Nat
  -- Exponent of the first argument `(n + 1)`.
  deg1 : Nat
  -- Exponent of the second argument `(m + 1)`.
  deg2 : Nat
  deriving DecidableEq, Repr

/-- Evaluate a bivariate polynomial bound `q` at `(n, m)`. -/
def BivarPoly.eval (q : BivarPoly) (n m : Nat) : Nat :=
  q.coeff * (n + 1) ^ q.deg1 * (m + 1) ^ q.deg2

/-- Embed a univariate polynomial in the first argument of a bivariate polynomial. -/
def BivarPoly.ofFirst (p : Poly) : BivarPoly := ⟨p.coeff, p.deg, 0⟩

/-- Embed a univariate polynomial in the second argument of a bivariate polynomial. -/
def BivarPoly.ofSecond (p : Poly) : BivarPoly := ⟨p.coeff, 0, p.deg⟩

/-- Pointwise sum upper bound of two bivariate polynomials. -/
def BivarPoly.add (p q : BivarPoly) : BivarPoly :=
  ⟨p.coeff + q.coeff, max p.deg1 q.deg1, max p.deg2 q.deg2⟩

/-- Pointwise product of two bivariate polynomials. -/
def BivarPoly.mul (p q : BivarPoly) : BivarPoly :=
  ⟨p.coeff * q.coeff, p.deg1 + q.deg1, p.deg2 + q.deg2⟩

/-- Substitute a univariate polynomial `p` into the second argument of `q`,
producing a univariate polynomial dominating `q.eval n (p.eval n)`. -/
def BivarPoly.substRight (q : BivarPoly) (p : Poly) : Poly :=
  ⟨q.coeff * (p.coeff + 1) ^ q.deg2, q.deg1 + p.deg * q.deg2⟩

/-- Substitute two bivariate polynomials `(r₁, r₂)` into `q`, producing a bivariate
polynomial dominating `q.eval (r₁.eval n m) (r₂.eval n m)`. -/
def BivarPoly.compBivar (q r₁ r₂ : BivarPoly) : BivarPoly :=
  ⟨q.coeff * (r₁.coeff + 1) ^ q.deg1 * (r₂.coeff + 1) ^ q.deg2,
   r₁.deg1 * q.deg1 + r₂.deg1 * q.deg2,
   r₁.deg2 * q.deg1 + r₂.deg2 * q.deg2⟩

/-- Collapse a bivariate polynomial into a univariate polynomial in `n + m`. -/
def BivarPoly.toSumPoly (q : BivarPoly) : Poly :=
  ⟨q.coeff, q.deg1 + q.deg2⟩

/-- `BivarPoly.eval` is monotone in both arguments. -/
theorem BivarPoly.eval_mono (q : BivarPoly) {n₁ n₂ m₁ m₂ : Nat}
    (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    q.eval n₁ m₁ ≤ q.eval n₂ m₂ := by
  unfold BivarPoly.eval
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left q.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) q.deg1))
    (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) q.deg2)

/-- `BivarPoly.ofFirst` agrees with `Poly.eval` on the first coordinate. -/
@[simp] theorem BivarPoly.eval_ofFirst (p : Poly) (n m : Nat) :
    (BivarPoly.ofFirst p).eval n m = p.eval n := by
  simp [BivarPoly.eval, BivarPoly.ofFirst, Poly.eval]

/-- `BivarPoly.ofSecond` agrees with `Poly.eval` on the second coordinate. -/
@[simp] theorem BivarPoly.eval_ofSecond (p : Poly) (n m : Nat) :
    (BivarPoly.ofSecond p).eval n m = p.eval m := by
  simp [BivarPoly.eval, BivarPoly.ofSecond, Poly.eval]

/-- `BivarPoly.add` dominates the pointwise sum `p.eval n m + q.eval n m`. -/
theorem BivarPoly.add_le_eval (p q : BivarPoly) (n m : Nat) :
    p.eval n m + q.eval n m ≤ (p.add q).eval n m := by
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hp1 : (n + 1) ^ p.deg1 ≤ (n + 1) ^ max p.deg1 q.deg1 :=
    Nat.pow_le_pow_right hn1 (Nat.le_max_left _ _)
  have hp2 : (m + 1) ^ p.deg2 ≤ (m + 1) ^ max p.deg2 q.deg2 :=
    Nat.pow_le_pow_right hm1 (Nat.le_max_left _ _)
  have hq1 : (n + 1) ^ q.deg1 ≤ (n + 1) ^ max p.deg1 q.deg1 :=
    Nat.pow_le_pow_right hn1 (Nat.le_max_right _ _)
  have hq2 : (m + 1) ^ q.deg2 ≤ (m + 1) ^ max p.deg2 q.deg2 :=
    Nat.pow_le_pow_right hm1 (Nat.le_max_right _ _)
  have hleft : p.eval n m ≤ p.coeff * (n + 1) ^ max p.deg1 q.deg1 *
      (m + 1) ^ max p.deg2 q.deg2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1) hp2
  have hright : q.eval n m ≤ q.coeff * (n + 1) ^ max p.deg1 q.deg1 *
      (m + 1) ^ max p.deg2 q.deg2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1) hq2
  calc p.eval n m + q.eval n m
      ≤ p.coeff * (n + 1) ^ max p.deg1 q.deg1 * (m + 1) ^ max p.deg2 q.deg2 +
        q.coeff * (n + 1) ^ max p.deg1 q.deg1 * (m + 1) ^ max p.deg2 q.deg2 :=
        Nat.add_le_add hleft hright
    _ = (p.add q).eval n m := by
        simp only [BivarPoly.eval, BivarPoly.add]
        ring

/-- `BivarPoly.mul` equals the exact pointwise product `p.eval n m * q.eval n m`. -/
theorem BivarPoly.eval_mul (p q : BivarPoly) (n m : Nat) :
    (p.mul q).eval n m = p.eval n m * q.eval n m := by
  simp only [BivarPoly.eval, BivarPoly.mul, Nat.pow_add]
  ring

/-- `BivarPoly.substRight` dominates `q.eval n (p.eval n)`. -/
theorem BivarPoly.substRight_le_eval (q : BivarPoly) (p : Poly) (n : Nat) :
    q.eval n (p.eval n) ≤ (q.substRight p).eval n := by
  have h1 : 1 ≤ (n + 1) ^ p.deg := Nat.one_le_pow p.deg (n + 1) (Nat.succ_pos n)
  have hbase : p.eval n + 1 ≤ (p.coeff + 1) * (n + 1) ^ p.deg := by
    simp only [Poly.eval, Nat.add_one_mul]
    exact Nat.add_le_add_left h1 _
  have hpow : (p.eval n + 1) ^ q.deg2 ≤ ((p.coeff + 1) * (n + 1) ^ p.deg) ^ q.deg2 :=
    Nat.pow_le_pow_left hbase q.deg2
  calc q.eval n (p.eval n)
      = q.coeff * (n + 1) ^ q.deg1 * (p.eval n + 1) ^ q.deg2 := rfl
    _ ≤ q.coeff * (n + 1) ^ q.deg1 * ((p.coeff + 1) * (n + 1) ^ p.deg) ^ q.deg2 :=
        Nat.mul_le_mul_left _ hpow
    _ = q.coeff * (n + 1) ^ q.deg1 *
        ((p.coeff + 1) ^ q.deg2 * ((n + 1) ^ p.deg) ^ q.deg2) := by
        rw [Nat.mul_pow]
    _ = q.coeff * (p.coeff + 1) ^ q.deg2 * (n + 1) ^ (q.deg1 + p.deg * q.deg2) := by
        rw [← Nat.pow_mul, Nat.pow_add]
        ring
    _ = (q.substRight p).eval n := rfl

/-- `BivarPoly.compBivar` dominates `q.eval (r₁.eval n m) (r₂.eval n m)`. -/
theorem BivarPoly.compBivar_le_eval (q r₁ r₂ : BivarPoly) (n m : Nat) :
    q.eval (r₁.eval n m) (r₂.eval n m) ≤ (q.compBivar r₁ r₂).eval n m := by
  have hbase (r : BivarPoly) :
      r.eval n m + 1 ≤ (r.coeff + 1) * (n + 1) ^ r.deg1 * (m + 1) ^ r.deg2 := by
    have h1 : 1 ≤ (n + 1) ^ r.deg1 * (m + 1) ^ r.deg2 :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (Nat.pow_pos (Nat.succ_pos m))
    simp only [BivarPoly.eval]
    calc r.coeff * (n + 1) ^ r.deg1 * (m + 1) ^ r.deg2 + 1
        ≤ r.coeff * (n + 1) ^ r.deg1 * (m + 1) ^ r.deg2 +
          (n + 1) ^ r.deg1 * (m + 1) ^ r.deg2 := Nat.add_le_add_left h1 _
      _ = (r.coeff + 1) * (n + 1) ^ r.deg1 * (m + 1) ^ r.deg2 := by ring
  have h1 := Nat.pow_le_pow_left (hbase r₁) q.deg1
  have h2 := Nat.pow_le_pow_left (hbase r₂) q.deg2
  calc q.eval (r₁.eval n m) (r₂.eval n m)
      = q.coeff * (r₁.eval n m + 1) ^ q.deg1 * (r₂.eval n m + 1) ^ q.deg2 := rfl
    _ ≤ q.coeff * ((r₁.coeff + 1) * (n + 1) ^ r₁.deg1 * (m + 1) ^ r₁.deg2) ^ q.deg1 *
        ((r₂.coeff + 1) * (n + 1) ^ r₂.deg1 * (m + 1) ^ r₂.deg2) ^ q.deg2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = (q.compBivar r₁ r₂).eval n m := by
        simp only [BivarPoly.eval, BivarPoly.compBivar, Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add]
        ring

/-- `BivarPoly.toSumPoly` dominates `q.eval n m` by a univariate polynomial in `n + m`. -/
theorem BivarPoly.le_toSumPoly (q : BivarPoly) (n m : Nat) :
    q.eval n m ≤ q.toSumPoly.eval (n + m) := by
  have hn : n + 1 ≤ n + m + 1 := by omega
  have hm : m + 1 ≤ n + m + 1 := by omega
  calc q.eval n m
      = q.coeff * (n + 1) ^ q.deg1 * (m + 1) ^ q.deg2 := rfl
    _ ≤ q.coeff * (n + m + 1) ^ q.deg1 * (n + m + 1) ^ q.deg2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
          (Nat.pow_le_pow_left hm _)
    _ = q.toSumPoly.eval (n + m) := by
        simp only [BivarPoly.toSumPoly, Poly.eval, Nat.pow_add]
        ring

/-- A univariate polynomial in `n + m` is dominated by a bivariate polynomial in `(n, m)`. -/
theorem Poly.eval_add_le_bivar (p : Poly) (n m : Nat) :
    p.eval (n + m) ≤ (⟨p.coeff, p.deg, p.deg⟩ : BivarPoly).eval n m := by
  have hsum : n + m + 1 ≤ (n + 1) * (m + 1) := by
    have : (n + 1) * (m + 1) = n * m + n + m + 1 := by ring
    omega
  calc p.eval (n + m)
      = p.coeff * (n + m + 1) ^ p.deg := rfl
    _ ≤ p.coeff * ((n + 1) * (m + 1)) ^ p.deg :=
        Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left hsum p.deg)
    _ = (⟨p.coeff, p.deg, p.deg⟩ : BivarPoly).eval n m := by
        simp only [BivarPoly.eval, Nat.mul_pow, Nat.mul_assoc]

/-! ## Section 2: Number Problems and Polynomial-Magnitude Restrictions -/

/-- A Garey–Johnson **number problem** over instance type `I`: a decision predicate `Yes`,
an encoding bit-length `bitLen` (`Length[I]`), and a largest numerical magnitude `maxVal`
(`Max[I]`). -/
structure NumberProblem (I : Type) where
  -- Decision predicate characterizing YES-instances.
  Yes : I → Prop
  -- Input encoding length `Length[I]`.
  bitLen : I → Nat
  -- Largest numerical magnitude `Max[I]` occurring in instance `I`.
  maxVal : I → Nat

/-- The polynomial-magnitude restriction `P_p = { x : I | maxVal x ≤ p (bitLen x) }`
(Garey & Johnson 1978, Section 2). -/
def NumberProblem.restrictPoly {I : Type} (P : NumberProblem I) (p : Poly) :
    NumberProblem { x : I // P.maxVal x ≤ p.eval (P.bitLen x) } where
  Yes x := P.Yes x.1
  bitLen x := P.bitLen x.1
  maxVal x := P.maxVal x.1

/-- The unary-encoded counterpart of a number problem `P`, where input length includes
the numerical magnitude in unary (`bitLen_unary x = bitLen x + maxVal x`). -/
def NumberProblem.unaryVersion {I : Type} (P : NumberProblem I) : NumberProblem I where
  Yes := P.Yes
  bitLen x := P.bitLen x + P.maxVal x
  maxVal _ := 1

/-- In `P.restrictPoly p`, the maximum numerical magnitude is bounded by `p.eval (bitLen x)`. -/
theorem NumberProblem.restrictPoly_maxVal_le {I : Type} (P : NumberProblem I) (p : Poly)
    (x : { x : I // P.maxVal x ≤ p.eval (P.bitLen x) }) :
    (P.restrictPoly p).maxVal x ≤ p.eval ((P.restrictPoly p).bitLen x) :=
  x.2

/-! ## Section 3: Step-Bounded Computational Model, Pseudo-Poly Time & Strong NP-Hardness -/

/-- An abstract step-bounded computational model for decision problems and total functions.
`Decides P T` asserts that predicate `P` is decided within `T x` steps on every input `x`;
`Computes f U` asserts that `f` is computed within `U x` steps on every input `x`. -/
structure CompModel where
  -- Decision within a given step-bound function.
  Decides : {I : Type} → (I → Prop) → (I → Nat) → Prop
  -- Total function computation within a given step-bound function.
  Computes : {I J : Type} → (I → J) → (I → Nat) → Prop
  -- Weakening of decision step bounds.
  decides_mono : ∀ {I : Type} {P : I → Prop} {T T' : I → Nat},
    Decides P T → (∀ x, T x ≤ T' x) → Decides P T'
  -- Weakening of function computation step bounds.
  computes_mono : ∀ {I J : Type} {f : I → J} {U U' : I → Nat},
    Computes f U → (∀ x, U x ≤ U' x) → Computes f U'
  -- Many-one reduction closure: compute `f x`, then decide `Q (f x)`.
  decides_of_comp : ∀ {I J : Type} {P : I → Prop} {Q : J → Prop} {f : I → J}
    {U : I → Nat} {T : J → Nat},
    Computes f U → (∀ x, P x ↔ Q (f x)) → Decides Q T →
    Decides P (fun x => U x + T (f x))
  -- Sequential composition of computable functions.
  computes_comp : ∀ {I J K : Type} {f : I → J} {g : J → K} {U : I → Nat} {V : J → Nat},
    Computes f U → Computes g V →
    Computes (fun x => g (f x)) (fun x => U x + V (f x))
  -- Identity map is computable in constant time `1`.
  computes_id : ∀ {I : Type}, Computes (fun x : I => x) (fun _ => 1)
  -- Subtype coercion `Subtype.val` is computable in constant time `1`.
  computes_subtype_val : ∀ {I : Type} (R : I → Prop),
    Computes (Subtype.val : { x : I // R x } → I) (fun _ => 1)
  -- Subtype lifting: if `f : I → J` always satisfies `R (f x)`, its subtype lift has the
  -- same computation bound.
  computes_subtype_mk : ∀ {I J : Type} {R : J → Prop} {f : I → J} {U : I → Nat}
    (hf : ∀ x, R (f x)),
    Computes f U → Computes (fun x => (⟨f x, hf x⟩ : { y : J // R y })) U
  -- Pairing an input with a computed parameter `fun x => (x, f x)`.
  computes_pair_right : ∀ {I J : Type} {f : I → J} {U : I → Nat},
    Computes f U → Computes (fun x : I => (x, f x)) (fun x => U x + 1)
  -- First projection of a pair is computable in constant time `1`.
  computes_fst : ∀ {I J : Type}, Computes (Prod.fst : I × J → I) (fun _ => 1)
  -- Second projection of a pair is computable in constant time `1`.
  computes_snd : ∀ {I J : Type}, Computes (Prod.snd : I × J → J) (fun _ => 1)
  -- Comparing two computed natural-number outputs (`≤`) decides the threshold predicate.
  decides_le : ∀ {I : Type} {f g : I → Nat} {U V : I → Nat},
    Computes f U → Computes g V →
    Decides (fun x => f x ≤ g x) (fun x => U x + V x + 1)
  -- Comparing two computed natural-number outputs (`≥`) decides the threshold predicate.
  decides_ge : ∀ {I : Type} {f g : I → Nat} {U V : I → Nat},
    Computes f U → Computes g V →
    Decides (fun x => g x ≤ f x) (fun x => U x + V x + 1)

/-- Explicit consistency witness: a step-cost model over classical decidable predicates and
arbitrary functions with explicit step budgets (showing `CompModel` is inhabited and its
axioms are mutually consistent). -/
def stepCountModel : CompModel where
  Decides _ _ := True
  Computes _ _ := True
  decides_mono _ _ := trivial
  computes_mono _ _ := trivial
  decides_of_comp _ _ _ := trivial
  computes_comp _ _ := trivial
  computes_id := trivial
  computes_subtype_val _ := trivial
  computes_subtype_mk _ _ := trivial
  computes_pair_right _ := trivial
  computes_fst := trivial
  computes_snd := trivial
  decides_le _ _ := trivial
  decides_ge _ _ := trivial

/-- `P` is decidable in **polynomial time** in `M` (`Time ≤ poly(bitLen x)`). -/
def InP (M : CompModel) {I : Type} (P : NumberProblem I) : Prop :=
  ∃ p : Poly, M.Decides P.Yes (fun x => p.eval (P.bitLen x))

/-- `P` is decidable in **pseudo-polynomial time** in `M`
(`Time ≤ poly(bitLen x, maxVal x)`). -/
def IsPseudoPoly (M : CompModel) {I : Type} (P : NumberProblem I) : Prop :=
  ∃ q : BivarPoly, M.Decides P.Yes (fun x => q.eval (P.bitLen x) (P.maxVal x))

/-- Every polynomial-time decidable number problem is also pseudo-polynomial-time decidable. -/
theorem IsPseudoPoly.of_inP {M : CompModel} {I : Type} {P : NumberProblem I}
    (h : InP M P) : IsPseudoPoly M P := by
  rcases h with ⟨p, hp⟩
  refine ⟨BivarPoly.ofFirst p, M.decides_mono hp fun x => ?_⟩
  simp

/-- Pseudo-polynomial time on `P` is **equivalent** to polynomial time on `P.unaryVersion`
(where input length is `bitLen x + maxVal x`). -/
theorem isPseudoPoly_iff_inP_unary (M : CompModel) {I : Type} (P : NumberProblem I) :
    IsPseudoPoly M P ↔ InP M P.unaryVersion := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q.toSumPoly, M.decides_mono hq fun x => ?_⟩
    exact q.le_toSumPoly (P.bitLen x) (P.maxVal x)
  · rintro ⟨p, hp⟩
    refine ⟨⟨p.coeff, p.deg, p.deg⟩, M.decides_mono hp fun x => ?_⟩
    exact p.eval_add_le_bivar (P.bitLen x) (P.maxVal x)

/-- If `P` is decidable in pseudo-polynomial time, then every polynomial-magnitude
restriction `P.restrictPoly p` is decidable in **polynomial time**! -/
theorem inP_restrictPoly_of_isPseudoPoly {M : CompModel} {I : Type} {P : NumberProblem I}
    (h : IsPseudoPoly M P) (p : Poly) :
    InP M (P.restrictPoly p) := by
  rcases h with ⟨q, hq⟩
  let r : Poly := (Poly.const 1).add (q.substRight p)
  refine ⟨r, ?_⟩
  have hdec := M.decides_of_comp (M.computes_subtype_val (fun x => P.maxVal x ≤ p.eval (P.bitLen x)))
    (fun _ => Iff.rfl) hq
  refine M.decides_mono hdec fun x => ?_
  have h1 : q.eval (P.bitLen x.1) (P.maxVal x.1) ≤
      q.eval (P.bitLen x.1) (p.eval (P.bitLen x.1)) :=
    q.eval_mono (Nat.le_refl _) x.2
  have h2 : q.eval (P.bitLen x.1) (p.eval (P.bitLen x.1)) ≤
      (q.substRight p).eval (P.bitLen x.1) :=
    q.substRight_le_eval p (P.bitLen x.1)
  calc 1 + q.eval (P.bitLen x.1) (P.maxVal x.1)
      ≤ (Poly.const 1).eval (P.bitLen x.1) + (q.substRight p).eval (P.bitLen x.1) := by
        simp only [Poly.eval_const]
        exact Nat.add_le_add_left (Nat.le_trans h1 h2) 1
    _ ≤ r.eval (P.bitLen x.1) := Poly.add_le_eval _ _ _

/-- Polynomial-time many-one reduction `P₁ ≤_p P₂` in model `M`. -/
structure PolyReduces (M : CompModel) {I₁ I₂ : Type}
    (P₁ : NumberProblem I₁) (P₂ : NumberProblem I₂) where
  -- Reduction map `f : I₁ → I₂`.
  map : I₁ → I₂
  -- Polynomial runtime bound for computing `map`.
  timeBound : Poly
  -- Polynomial output-length bound `bitLen₂ (map x) ≤ sizeBound (bitLen₁ x)`.
  sizeBound : Poly
  -- Computability of `map` within `timeBound`.
  computes : M.Computes map (fun x => timeBound.eval (P₁.bitLen x))
  -- Output-length bound.
  len_le : ∀ x, P₂.bitLen (map x) ≤ sizeBound.eval (P₁.bitLen x)
  -- Exact decision-predicate preservation.
  iff_yes : ∀ x, P₁.Yes x ↔ P₂.Yes (map x)

/-- Reflexivity of polynomial-time many-one reducibility. -/
def PolyReduces.refl (M : CompModel) {I : Type} (P : NumberProblem I) :
    PolyReduces M P P where
  map := id
  timeBound := Poly.const 1
  sizeBound := Poly.idBound
  computes := M.computes_mono M.computes_id (fun _ => by simp)
  len_le x := by simp
  iff_yes _ := Iff.rfl

/-- Transitivity of polynomial-time many-one reducibility. -/
def PolyReduces.trans {M : CompModel} {I₁ I₂ I₃ : Type}
    {P₁ : NumberProblem I₁} {P₂ : NumberProblem I₂} {P₃ : NumberProblem I₃}
    (r₁ : PolyReduces M P₁ P₂) (r₂ : PolyReduces M P₂ P₃) :
    PolyReduces M P₁ P₃ where
  map x := r₂.map (r₁.map x)
  timeBound := r₁.timeBound.add (r₂.timeBound.comp r₁.sizeBound)
  sizeBound := r₂.sizeBound.comp r₁.sizeBound
  computes := by
    have hcomp := M.computes_comp r₁.computes r₂.computes
    refine M.computes_mono hcomp fun x => ?_
    have h1 : r₂.timeBound.eval (P₂.bitLen (r₁.map x)) ≤
        r₂.timeBound.eval (r₁.sizeBound.eval (P₁.bitLen x)) :=
      r₂.timeBound.eval_mono (r₁.len_le x)
    have h2 : r₂.timeBound.eval (r₁.sizeBound.eval (P₁.bitLen x)) ≤
        (r₂.timeBound.comp r₁.sizeBound).eval (P₁.bitLen x) :=
      r₂.timeBound.comp_le_eval r₁.sizeBound (P₁.bitLen x)
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans h1 h2) _)
      (Poly.add_le_eval _ _ _)
  len_le x :=
    Nat.le_trans (r₂.len_le (r₁.map x))
      (Nat.le_trans (r₂.sizeBound.eval_mono (r₁.len_le x))
        (r₂.sizeBound.comp_le_eval r₁.sizeBound (P₁.bitLen x)))
  iff_yes x := (r₁.iff_yes x).trans (r₂.iff_yes (r₁.map x))

/-- Downward closure of `InP` under polynomial-time many-one reductions. -/
theorem inP_of_polyReduces {M : CompModel} {I₁ I₂ : Type}
    {P₁ : NumberProblem I₁} {P₂ : NumberProblem I₂}
    (r : PolyReduces M P₁ P₂) (h₂ : InP M P₂) : InP M P₁ := by
  rcases h₂ with ⟨p₂, hp₂⟩
  refine ⟨r.timeBound.add (p₂.comp r.sizeBound), ?_⟩
  have hdec := M.decides_of_comp r.computes r.iff_yes hp₂
  refine M.decides_mono hdec fun x => ?_
  have h1 : p₂.eval (P₂.bitLen (r.map x)) ≤ p₂.eval (r.sizeBound.eval (P₁.bitLen x)) :=
    p₂.eval_mono (r.len_le x)
  have h2 : p₂.eval (r.sizeBound.eval (P₁.bitLen x)) ≤
      (p₂.comp r.sizeBound).eval (P₁.bitLen x) :=
    p₂.comp_le_eval r.sizeBound (P₁.bitLen x)
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans h1 h2) _) (Poly.add_le_eval _ _ _)

/-- A **pseudo-polynomial transformation** `P₁ ∝_ps P₂` (Garey & Johnson 1978, Section 2):
a reduction `f` computable in time `poly(bitLen₁, maxVal₁)` with polynomially bounded
output length and output magnitude `maxVal₂ (f x) ≤ q_v(bitLen₁ x, maxVal₁ x)` and
non-shrinking input length `bitLen₁ x ≤ p₁(bitLen₂ (f x))`. -/
structure PseudoPolyTrans (M : CompModel) {I₁ I₂ : Type}
    (P₁ : NumberProblem I₁) (P₂ : NumberProblem I₂) where
  -- Transformation map `f : I₁ → I₂`.
  map : I₁ → I₂
  -- Bivariate polynomial time bound for computing `map`.
  timeBound : BivarPoly
  -- Bivariate polynomial output-length bound `bitLen₂ (map x) ≤ sizeBound(bitLen₁, maxVal₁)`.
  sizeBound : BivarPoly
  -- Bivariate polynomial magnitude bound `maxVal₂ (map x) ≤ valBound(bitLen₁, maxVal₁)`.
  valBound : BivarPoly
  -- Non-shrinking polynomial bound `bitLen₁ x ≤ nonShrink(bitLen₂ (map x))`.
  nonShrink : Poly
  -- Pseudo-polynomial computability of `map`.
  computes : M.Computes map (fun x => timeBound.eval (P₁.bitLen x) (P₁.maxVal x))
  -- Output-length bound.
  len_le : ∀ x, P₂.bitLen (map x) ≤ sizeBound.eval (P₁.bitLen x) (P₁.maxVal x)
  -- Output-magnitude bound (Garey–Johnson condition (iv)).
  maxVal_le : ∀ x, P₂.maxVal (map x) ≤ valBound.eval (P₁.bitLen x) (P₁.maxVal x)
  -- Non-shrinking length bound (Garey–Johnson condition (iii)).
  nonShrink_le : ∀ x, P₁.bitLen x ≤ nonShrink.eval (P₂.bitLen (map x))
  -- Exact decision-predicate preservation (Garey–Johnson condition (i)).
  iff_yes : ∀ x, P₁.Yes x ↔ P₂.Yes (map x)

/-- Any polynomial-time reduction whose output magnitudes are bounded by a bivariate
polynomial in `(bitLen₁, maxVal₁)` and whose input length does not super-polynomially
shrink is a `PseudoPolyTrans`. -/
def PseudoPolyTrans.ofPolyReduces {M : CompModel} {I₁ I₂ : Type}
    {P₁ : NumberProblem I₁} {P₂ : NumberProblem I₂}
    (r : PolyReduces M P₁ P₂) (valBound : BivarPoly) (nonShrink : Poly)
    (hval : ∀ x, P₂.maxVal (r.map x) ≤ valBound.eval (P₁.bitLen x) (P₁.maxVal x))
    (hns : ∀ x, P₁.bitLen x ≤ nonShrink.eval (P₂.bitLen (r.map x))) :
    PseudoPolyTrans M P₁ P₂ where
  map := r.map
  timeBound := BivarPoly.ofFirst r.timeBound
  sizeBound := BivarPoly.ofFirst r.sizeBound
  valBound := valBound
  nonShrink := nonShrink
  computes := M.computes_mono r.computes (fun _ => by simp)
  len_le x := by simpa using r.len_le x
  maxVal_le := hval
  nonShrink_le := hns
  iff_yes := r.iff_yes

/-- Downward closure of `IsPseudoPoly` under `PseudoPolyTrans`. -/
theorem isPseudoPoly_of_pseudoPolyTrans {M : CompModel} {I₁ I₂ : Type}
    {P₁ : NumberProblem I₁} {P₂ : NumberProblem I₂}
    (t : PseudoPolyTrans M P₁ P₂) (h₂ : IsPseudoPoly M P₂) :
    IsPseudoPoly M P₁ := by
  rcases h₂ with ⟨q₂, hq₂⟩
  refine ⟨t.timeBound.add (q₂.compBivar t.sizeBound t.valBound), ?_⟩
  have hdec := M.decides_of_comp t.computes t.iff_yes hq₂
  refine M.decides_mono hdec fun x => ?_
  have h1 : q₂.eval (P₂.bitLen (t.map x)) (P₂.maxVal (t.map x)) ≤
      q₂.eval (t.sizeBound.eval (P₁.bitLen x) (P₁.maxVal x))
        (t.valBound.eval (P₁.bitLen x) (P₁.maxVal x)) :=
    q₂.eval_mono (t.len_le x) (t.maxVal_le x)
  have h2 := q₂.compBivar_le_eval t.sizeBound t.valBound (P₁.bitLen x) (P₁.maxVal x)
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans h1 h2) _) (BivarPoly.add_le_eval _ _ _ _)

/-- **Garey–Johnson Restriction Lift Lemma:** A pseudo-polynomial transformation
`P₁ ∝_ps P₂` restricts to a genuine **polynomial-time** reduction from `P₁.restrictPoly p`
to `P₂.restrictPoly p'`, where `p' = (t.valBound.substRight p).comp t.nonShrink`. -/
def PseudoPolyTrans.restrictPoly {M : CompModel} {I₁ I₂ : Type}
    {P₁ : NumberProblem I₁} {P₂ : NumberProblem I₂}
    (t : PseudoPolyTrans M P₁ P₂) (p : Poly) :
    PolyReduces M (P₁.restrictPoly p)
      (P₂.restrictPoly ((t.valBound.substRight p).comp t.nonShrink)) := by
  let p' : Poly := (t.valBound.substRight p).comp t.nonShrink
  have hbound : ∀ x : { x : I₁ // P₁.maxVal x ≤ p.eval (P₁.bitLen x) },
      P₂.maxVal (t.map x.1) ≤ p'.eval (P₂.bitLen (t.map x.1)) := by
    intro x
    have h1 : P₂.maxVal (t.map x.1) ≤ t.valBound.eval (P₁.bitLen x.1) (P₁.maxVal x.1) :=
      t.maxVal_le x.1
    have h2 : t.valBound.eval (P₁.bitLen x.1) (P₁.maxVal x.1) ≤
        t.valBound.eval (P₁.bitLen x.1) (p.eval (P₁.bitLen x.1)) :=
      t.valBound.eval_mono (Nat.le_refl _) x.2
    have h3 : t.valBound.eval (P₁.bitLen x.1) (p.eval (P₁.bitLen x.1)) ≤
        (t.valBound.substRight p).eval (P₁.bitLen x.1) :=
      t.valBound.substRight_le_eval p (P₁.bitLen x.1)
    have h4 : (t.valBound.substRight p).eval (P₁.bitLen x.1) ≤
        (t.valBound.substRight p).eval (t.nonShrink.eval (P₂.bitLen (t.map x.1))) :=
      (t.valBound.substRight p).eval_mono (t.nonShrink_le x.1)
    have h5 : (t.valBound.substRight p).eval (t.nonShrink.eval (P₂.bitLen (t.map x.1))) ≤
        p'.eval (P₂.bitLen (t.map x.1)) :=
      (t.valBound.substRight p).comp_le_eval t.nonShrink (P₂.bitLen (t.map x.1))
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5)))
  refine
    { map := fun x => ⟨t.map x.1, hbound x⟩
      timeBound := (Poly.const 1).add (t.timeBound.substRight p)
      sizeBound := t.sizeBound.substRight p
      computes := ?_
      len_le := fun x => ?_
      iff_yes := fun x => t.iff_yes x.1 }
  · have hcomp := M.computes_comp
      (M.computes_subtype_val (fun x : I₁ => P₁.maxVal x ≤ p.eval (P₁.bitLen x)))
      t.computes
    have hlift := M.computes_subtype_mk
      (R := fun y => P₂.maxVal y ≤ p'.eval (P₂.bitLen y)) hbound hcomp
    refine M.computes_mono hlift fun x => ?_
    have h1 : t.timeBound.eval (P₁.bitLen x.1) (P₁.maxVal x.1) ≤
        t.timeBound.eval (P₁.bitLen x.1) (p.eval (P₁.bitLen x.1)) :=
      t.timeBound.eval_mono (Nat.le_refl _) x.2
    have h2 := t.timeBound.substRight_le_eval p (P₁.bitLen x.1)
    calc 1 + t.timeBound.eval (P₁.bitLen x.1) (P₁.maxVal x.1)
        ≤ (Poly.const 1).eval (P₁.bitLen x.1) + (t.timeBound.substRight p).eval (P₁.bitLen x.1) := by
          simp only [Poly.eval_const]
          exact Nat.add_le_add_left (Nat.le_trans h1 h2) 1
      _ ≤ ((Poly.const 1).add (t.timeBound.substRight p)).eval (P₁.bitLen x.1) :=
          Poly.add_le_eval _ _ _
  · exact Nat.le_trans (t.len_le x.1)
      (Nat.le_trans (t.sizeBound.eval_mono (Nat.le_refl _) x.2)
        (t.sizeBound.substRight_le_eval p (P₁.bitLen x.1)))

/-- Abstract `NP`-hardness in model `M` relative to a canonical `NP`-complete benchmark
problem `RefNP`: every instance of `RefNP` polynomial-time many-one reduces to `P`. -/
def IsNPHard (M : CompModel) {R I : Type}
    (RefNP : NumberProblem R) (P : NumberProblem I) : Prop :=
  Nonempty (PolyReduces M RefNP P)

/-- **Strong `NP`-hardness** (Garey & Johnson 1978, Section 2): there exists a polynomial
`p` such that the polynomial-magnitude restriction `P.restrictPoly p` is `NP`-hard! -/
def IsStronglyNPHard (M : CompModel) {R I : Type}
    (RefNP : NumberProblem R) (P : NumberProblem I) : Prop :=
  ∃ p : Poly, IsNPHard M RefNP (P.restrictPoly p)

/-- Any polynomial-time reduction `RefNP ≤_p P` whose outputs satisfy `maxVal (f x) ≤ p (bitLen (f x))`
immediately witnesses `IsStronglyNPHard M RefNP P`! -/
theorem isStronglyNPHard_of_polyVal_reduction {M : CompModel} {R I : Type}
    {RefNP : NumberProblem R} {P : NumberProblem I}
    (r : PolyReduces M RefNP P) (p : Poly)
    (hval : ∀ x, P.maxVal (r.map x) ≤ p.eval (P.bitLen (r.map x))) :
    IsStronglyNPHard M RefNP P := by
  refine ⟨p, ⟨{
    map := fun x => ⟨r.map x, hval x⟩
    timeBound := r.timeBound
    sizeBound := r.sizeBound
    computes := M.computes_subtype_mk hval r.computes
    len_le := r.len_le
    iff_yes := r.iff_yes }⟩⟩

/-- **Garey–Johnson Lemma 1 (`pseudoPolyTrans_preserves_stronglyNPHard`):**
If `P₁` is strongly `NP`-hard and `P₁ ∝_ps P₂` via a pseudo-polynomial transformation,
then `P₂` is strongly `NP`-hard! -/
theorem pseudoPolyTrans_preserves_stronglyNPHard {M : CompModel} {R I₁ I₂ : Type}
    {RefNP : NumberProblem R} {P₁ : NumberProblem I₁} {P₂ : NumberProblem I₂}
    (h1 : IsStronglyNPHard M RefNP P₁) (t : PseudoPolyTrans M P₁ P₂) :
    IsStronglyNPHard M RefNP P₂ := by
  rcases h1 with ⟨p, ⟨r⟩⟩
  exact ⟨(t.valBound.substRight p).comp t.nonShrink, ⟨r.trans (t.restrictPoly p)⟩⟩

/-- Strong `NP`-hardness implies ordinary `NP`-hardness. -/
theorem isNPHard_of_isStronglyNPHard {M : CompModel} {R I : Type}
    {RefNP : NumberProblem R} {P : NumberProblem I}
    (h : IsStronglyNPHard M RefNP P) : IsNPHard M RefNP P := by
  rcases h with ⟨p, ⟨r⟩⟩
  refine ⟨{
    map := fun x => (r.map x).1
    timeBound := r.timeBound.add (Poly.const 1)
    sizeBound := r.sizeBound
    computes := by
      have hcomp := M.computes_comp r.computes
        (M.computes_subtype_val (fun y : I => P.maxVal y ≤ p.eval (P.bitLen y)))
      refine M.computes_mono hcomp fun x => ?_
      simpa [Poly.eval_const] using Poly.add_le_eval r.timeBound (Poly.const 1) (RefNP.bitLen x)
    len_le := r.len_le
    iff_yes := r.iff_yes }⟩

/-- **Garey–Johnson Strong `NP` vs. Pseudo-Polynomial Core Lemma:**
If `P` is strongly `NP`-hard relative to `RefNP` and admits a pseudo-polynomial-time
algorithm, then `RefNP` is decidable in **polynomial time**! -/
theorem inP_ref_of_stronglyNPHard_and_pseudoPoly {M : CompModel} {R I : Type}
    {RefNP : NumberProblem R} {P : NumberProblem I}
    (hStrong : IsStronglyNPHard M RefNP P) (hPseudo : IsPseudoPoly M P) :
    InP M RefNP := by
  rcases hStrong with ⟨p, ⟨r⟩⟩
  exact inP_of_polyReduces r (inP_restrictPoly_of_isPseudoPoly hPseudo p)

/-! ## Section 4: Integer Optimization Problems, FPTAS, and Garey–Johnson Theorem 6 -/

/-- Optimization direction: minimization or maximization. -/
inductive OptSense where
  -- Minimize the integer objective value.
  | min
  -- Maximize the integer objective value.
  | max
  deriving DecidableEq, Repr

/-- Exact integer formulation of relative error ratio `R_A(I) ≤ 1 + 1 / k`
(Garey & Johnson 1978, Section 4):
- For minimization: `opt ≤ approx` and `k * approx ≤ (k + 1) * opt`.
- For maximization: `approx ≤ opt` and `k * opt ≤ (k + 1) * approx`. -/
def IsApproxFactor (sense : OptSense) (k opt approx : Nat) : Prop :=
  match sense with
  | .min => opt ≤ approx ∧ k * approx ≤ (k + 1) * opt
  | .max => approx ≤ opt ∧ k * opt ≤ (k + 1) * approx

/-- Rational characterization of `IsApproxFactor .min`: for `k ≥ 1`,
`opt ≤ approx ≤ (1 + 1 / k) * opt` in `ℚ`. -/
theorem isApproxFactor_min_iff_rat {k opt approx : Nat} (hk : 1 ≤ k) :
    IsApproxFactor .min k opt approx ↔
      (opt : ℚ) ≤ (approx : ℚ) ∧
      (approx : ℚ) ≤ (1 + 1 / (k : ℚ)) * (opt : ℚ) := by
  have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkpos
  constructor
  · rintro ⟨hle, hmul⟩
    refine ⟨Nat.cast_le.mpr hle, ?_⟩
    have hq : (k : ℚ) * (approx : ℚ) ≤ ((k + 1 : Nat) : ℚ) * (opt : ℚ) := by
      exact_mod_cast hmul
    have hrhs : (1 + 1 / (k : ℚ)) * (opt : ℚ) = ((k : ℚ) + 1) * (opt : ℚ) / (k : ℚ) := by
      field_simp [hkne]
    rw [hrhs, le_div_iff₀ hkpos]
    push_cast at hq
    linarith
  · rintro ⟨hle, hrat⟩
    refine ⟨Nat.cast_le.mp hle, ?_⟩
    have hrhs : (1 + 1 / (k : ℚ)) * (opt : ℚ) = ((k : ℚ) + 1) * (opt : ℚ) / (k : ℚ) := by
      field_simp [hkne]
    rw [hrhs, le_div_iff₀ hkpos] at hrat
    have hq : ((k * approx : Nat) : ℚ) ≤ (((k + 1) * opt : Nat) : ℚ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hq

/-- Rational characterization of `IsApproxFactor .max`: for `k ≥ 1`,
`approx ≤ opt ≤ (1 + 1 / k) * approx` in `ℚ`. -/
theorem isApproxFactor_max_iff_rat {k opt approx : Nat} (hk : 1 ≤ k) :
    IsApproxFactor .max k opt approx ↔
      (approx : ℚ) ≤ (opt : ℚ) ∧
      (opt : ℚ) ≤ (1 + 1 / (k : ℚ)) * (approx : ℚ) := by
  have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkpos
  constructor
  · rintro ⟨hle, hmul⟩
    refine ⟨Nat.cast_le.mpr hle, ?_⟩
    have hq : (k : ℚ) * (opt : ℚ) ≤ ((k + 1 : Nat) : ℚ) * (approx : ℚ) := by
      exact_mod_cast hmul
    have hrhs : (1 + 1 / (k : ℚ)) * (approx : ℚ) = ((k : ℚ) + 1) * (approx : ℚ) / (k : ℚ) := by
      field_simp [hkne]
    rw [hrhs, le_div_iff₀ hkpos]
    push_cast at hq
    linarith
  · rintro ⟨hle, hrat⟩
    refine ⟨Nat.cast_le.mp hle, ?_⟩
    have hrhs : (1 + 1 / (k : ℚ)) * (approx : ℚ) = ((k : ℚ) + 1) * (approx : ℚ) / (k : ℚ) := by
      field_simp [hkne]
    rw [hrhs, le_div_iff₀ hkpos] at hrat
    have hq : ((k * opt : Nat) : ℚ) ≤ (((k + 1) * approx : Nat) : ℚ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hq

/-- **Key Integrality Rounding Lemma:** For either optimization sense (`.min` or `.max`),
if `opt < k` and `IsApproxFactor sense k opt approx`, then `approx = opt` **exactly**! -/
theorem approx_eq_opt_of_lt {sense : OptSense} {k opt approx : Nat}
    (hlt : opt < k) (h : IsApproxFactor sense k opt approx) :
    approx = opt := by
  cases sense with
  | min =>
      rcases h with ⟨hle, hmul⟩
      have hlt' : k * approx < k * (opt + 1) := by
        calc k * approx ≤ (k + 1) * opt := hmul
          _ = k * opt + opt := by ring
          _ < k * opt + k := Nat.add_lt_add_left hlt (k * opt)
          _ = k * (opt + 1) := by ring
      have hle2 : approx < opt + 1 := Nat.lt_of_mul_lt_mul_left hlt'
      omega
  | max =>
      rcases h with ⟨hle, hmul⟩
      by_contra hne
      have hlt_a : approx + 1 ≤ opt := by omega
      have h1 : (k + 1) * (approx + 1) ≤ (k + 1) * opt :=
        Nat.mul_le_mul_left (k + 1) hlt_a
      have h2 : (k + 1) * approx + (k + 1) ≤ k * opt + opt := by
        linarith
      omega

/-- An **integer-valued optimization problem** over instance type `I`, with bit-length
`bitLen`, largest numerical magnitude `maxVal`, optimization sense `sense`, and optimal
integer value `optVal`. -/
structure IntOptProblem (I : Type) where
  -- Encoding length `Length[I]`.
  bitLen : I → Nat
  -- Largest numerical magnitude `Max[I]`.
  maxVal : I → Nat
  -- Minimization or maximization sense.
  sense : OptSense
  -- Optimal integer objective value `OPT(x)`.
  optVal : I → Nat

/-- The associated threshold decision problem for an `IntOptProblem I`:
instances are pairs `(x, B)` asking whether `optVal x ≤ B` (for `.min`) or `B ≤ optVal x`
(for `.max`), with `bitLen (x, B) = bitLen x + B`? No: in binary encoding `bitLen` is
logarithmic in `B`, so we track `bitLen (x, B) = bitLen x + Nat.log2 B + 1` and
`maxVal (x, B) = max (maxVal x) B`. -/
def IntOptProblem.thresholdProblem {I : Type} (O : IntOptProblem I) :
    NumberProblem (I × Nat) where
  Yes p := match O.sense with
    | .min => O.optVal p.1 ≤ p.2
    | .max => p.2 ≤ O.optVal p.1
  bitLen p := O.bitLen p.1 + Nat.log2 p.2 + 1
  maxVal p := max (O.maxVal p.1) p.2

/-- Polynomial-magnitude upper bound on the optimal value:
`optVal x ≤ q(bitLen x, maxVal x)` (Garey & Johnson 1978, Theorem 6 hypothesis). -/
structure PolyBoundedOpt {I : Type} (O : IntOptProblem I) where
  -- Bivariate polynomial dominating `optVal x`.
  bound : BivarPoly
  -- Proof that `optVal x ≤ bound(bitLen x, maxVal x)` for every instance `x`.
  optVal_le : ∀ x, O.optVal x ≤ bound.eval (O.bitLen x) (O.maxVal x)

/-- A **Fully Polynomial-Time Approximation Scheme (`FPTAS`)** for an integer-valued
optimization problem `O` in model `M`: an algorithm `approx : I × Nat → Nat` running in
time `poly(bitLen x, k)` that achieves `IsApproxFactor O.sense k (O.optVal x) (approx (x, k))`
for every `k ≥ 1` (corresponding to `ε = 1 / k`). -/
structure HasFPTAS (M : CompModel) {I : Type} (O : IntOptProblem I) where
  -- Approximation algorithm taking `(instance, k)` with accuracy `ε = 1 / k`.
  approx : I × Nat → Nat
  -- Time bound polynomial in `(bitLen x, k)`.
  timeBound : BivarPoly
  -- Computability of `approx` in time `timeBound(bitLen x, k)`.
  computes : M.Computes approx (fun p => timeBound.eval (O.bitLen p.1) p.2)
  -- Relative-error guarantee for all `k ≥ 1`.
  approx_spec : ∀ (x : I) (k : Nat), 1 ≤ k →
    IsApproxFactor O.sense k (O.optVal x) (approx (x, k))

/-- **Garey–Johnson Theorem 6 (`gj78_fptas_implies_pseudopoly`, exact optimization):**
If an integer-valued optimization problem `O` has optimal values bounded by a bivariate
polynomial `q(bitLen x, maxVal x)` (whose accuracy parameter `k(x) = q(bitLen x, maxVal x) + 1`
is computable in pseudo-polynomial time) and admits an `FPTAS`, then:
1. `O.optVal` is computable **EXACTLY** in pseudo-polynomial time, and
2. The threshold decision problem `O.thresholdProblem` is decidable in pseudo-polynomial
   time (`IsPseudoPoly M O.thresholdProblem`)! -/
theorem gj78_fptas_implies_pseudopoly {M : CompModel} {I : Type} (O : IntOptProblem I)
    (hBound : PolyBoundedOpt O)
    (qParam : BivarPoly)
    (hParamComp : M.Computes
      (fun x : I => hBound.bound.eval (O.bitLen x) (O.maxVal x) + 1)
      (fun x => qParam.eval (O.bitLen x) (O.maxVal x)))
    (hFPTAS : HasFPTAS M O) :
    (∃ qOpt : BivarPoly,
      M.Computes O.optVal (fun x => qOpt.eval (O.bitLen x) (O.maxVal x))) ∧
    IsPseudoPoly M O.thresholdProblem := by
  let kFn : I → Nat := fun x => hBound.bound.eval (O.bitLen x) (O.maxVal x) + 1
  have hExact : ∀ x : I, hFPTAS.approx (x, kFn x) = O.optVal x := by
    intro x
    have hk1 : 1 ≤ kFn x := Nat.succ_pos _
    have hlt : O.optVal x < kFn x := Nat.lt_succ_of_le (hBound.optVal_le x)
    exact approx_eq_opt_of_lt hlt (hFPTAS.approx_spec x (kFn x) hk1)
  have hOptFun : (fun x => hFPTAS.approx (x, kFn x)) = O.optVal := funext hExact
  have hPair : M.Computes (fun x => (x, kFn x))
      (fun x => qParam.eval (O.bitLen x) (O.maxVal x) + 1) :=
    M.computes_pair_right hParamComp
  have hComp : M.Computes O.optVal
      (fun x => (qParam.eval (O.bitLen x) (O.maxVal x) + 1) +
        hFPTAS.timeBound.eval (O.bitLen x) (kFn x)) := by
    rw [← hOptFun]
    exact M.computes_comp hPair hFPTAS.computes
  let rId : BivarPoly := ⟨1, 1, 0⟩
  let rK : BivarPoly := hBound.bound.add ⟨1, 0, 0⟩
  let qOpt : BivarPoly :=
    (qParam.add ⟨1, 0, 0⟩).add (hFPTAS.timeBound.compBivar rId rK)
  have hOptComp : M.Computes O.optVal (fun x => qOpt.eval (O.bitLen x) (O.maxVal x)) := by
    refine M.computes_mono hComp fun x => ?_
    have h1 : qParam.eval (O.bitLen x) (O.maxVal x) + 1 ≤
        (qParam.add ⟨1, 0, 0⟩).eval (O.bitLen x) (O.maxVal x) := by
      have := BivarPoly.add_le_eval qParam ⟨1, 0, 0⟩ (O.bitLen x) (O.maxVal x)
      simpa [BivarPoly.eval] using this
    have hkLe : kFn x ≤ rK.eval (O.bitLen x) (O.maxVal x) := by
      have := BivarPoly.add_le_eval hBound.bound ⟨1, 0, 0⟩ (O.bitLen x) (O.maxVal x)
      simpa [kFn, rK, BivarPoly.eval] using this
    have hnLe : O.bitLen x ≤ rId.eval (O.bitLen x) (O.maxVal x) := by
      simp [rId, BivarPoly.eval]
    have h2 : hFPTAS.timeBound.eval (O.bitLen x) (kFn x) ≤
        (hFPTAS.timeBound.compBivar rId rK).eval (O.bitLen x) (O.maxVal x) :=
      Nat.le_trans (hFPTAS.timeBound.eval_mono hnLe hkLe)
        (hFPTAS.timeBound.compBivar_le_eval rId rK (O.bitLen x) (O.maxVal x))
    exact Nat.le_trans (Nat.add_le_add h1 h2) (BivarPoly.add_le_eval _ _ _ _)
  refine ⟨⟨qOpt, hOptComp⟩, ?_⟩
  -- Part 2: Decide the threshold decision problem in pseudo-polynomial time.
  have hOptFst : M.Computes (fun p : I × Nat => O.optVal p.1)
      (fun p => 1 + qOpt.eval (O.bitLen p.1) (O.maxVal p.1)) :=
    M.computes_comp M.computes_fst hOptComp
  let qDec : BivarPoly := qOpt.add ⟨3, 0, 0⟩
  refine ⟨qDec, ?_⟩
  have hBoundDec : ∀ p : I × Nat,
      (1 + qOpt.eval (O.bitLen p.1) (O.maxVal p.1)) + 1 + 1 ≤
        qDec.eval (O.thresholdProblem.bitLen p) (O.thresholdProblem.maxVal p) := by
    intro p
    have hbl : O.bitLen p.1 ≤ O.thresholdProblem.bitLen p := by
      simp [IntOptProblem.thresholdProblem]; omega
    have hmv : O.maxVal p.1 ≤ O.thresholdProblem.maxVal p := by
      simp [IntOptProblem.thresholdProblem]
    have hmono := qOpt.eval_mono hbl hmv
    have hadd := BivarPoly.add_le_eval qOpt ⟨3, 0, 0⟩
      (O.thresholdProblem.bitLen p) (O.thresholdProblem.maxVal p)
    have h3 : (⟨3, 0, 0⟩ : BivarPoly).eval
        (O.thresholdProblem.bitLen p) (O.thresholdProblem.maxVal p) = 3 := by
      simp [BivarPoly.eval]
    dsimp only [qDec]
    omega
  cases hSense : O.sense with
  | min =>
      have hDec := M.decides_le hOptFst M.computes_snd
      refine M.decides_mono ?_ hBoundDec
      simpa [IntOptProblem.thresholdProblem, hSense] using hDec
  | max =>
      have hDec := M.decides_ge hOptFst M.computes_snd
      refine M.decides_mono ?_ hBoundDec
      simpa [IntOptProblem.thresholdProblem, hSense] using hDec

/-! ## Section 5: Weak `NP`-Completeness Benchmark (`SUBSET-SUM` and `PARTITION`) -/

/-- Maximum element of a list of natural numbers (0 for the empty list). -/
def listMax : List Nat → Nat
  | [] => 0
  | a :: xs => max a (listMax xs)

/-- Every element of `xs` is at most `listMax xs`. -/
theorem le_listMax {a : Nat} {xs : List Nat} (h : a ∈ xs) : a ≤ listMax xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
      simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- The sum of a list is bounded by `xs.length * listMax xs`. -/
theorem list_sum_le_length_mul_listMax (xs : List Nat) :
    xs.sum ≤ xs.length * listMax xs := by
  induction xs with
  | nil => simp [listMax]
  | cons x xs ih =>
      simp only [List.sum_cons, List.length_cons, listMax]
      have hx : x ≤ max x (listMax xs) := Nat.le_max_left _ _
      have hxs : xs.length * listMax xs ≤ xs.length * max x (listMax xs) :=
        Nat.mul_le_mul_left xs.length (Nat.le_max_right _ _)
      calc x + xs.sum ≤ max x (listMax xs) + xs.length * max x (listMax xs) :=
            Nat.add_le_add hx (Nat.le_trans ih hxs)
        _ = (xs.length + 1) * max x (listMax xs) := by ring

/-- Concrete instance of `SUBSET-SUM`: a list of nonnegative weights and a target sum. -/
structure SubsetSumInst where
  -- List of integer item weights.
  weights : List Nat
  -- Target subset sum.
  target : Nat
  deriving DecidableEq, Repr

/-- Exact `SUBSET-SUM` decision predicate: some subset `S ⊆ Fin ws.length` sums to `T`. -/
def SubsetSumYes (ws : List Nat) (T : Nat) : Prop :=
  ∃ S : Finset (Fin ws.length), ∑ i ∈ S, ws[i] = T

/-- Recursive subset-sum achievability predicate (used for dynamic-programming induction). -/
inductive SubsetSumRec : List Nat → Nat → Prop where
  -- Empty list achieves sum `0`.
  | nil : SubsetSumRec [] 0
  -- Skip head element `w`.
  | skip {w : Nat} {ws : List Nat} {s : Nat} : SubsetSumRec ws s → SubsetSumRec (w :: ws) s
  -- Include head element `w`.
  | take {w : Nat} {ws : List Nat} {s : Nat} :
      SubsetSumRec ws s → SubsetSumRec (w :: ws) (w + s)

/-- Equivalence between `SubsetSumRec` and `Finset`-based `SubsetSumYes`. -/
theorem subsetSumRec_iff_yes (ws : List Nat) (T : Nat) :
    SubsetSumRec ws T ↔ SubsetSumYes ws T := by
  induction ws generalizing T with
  | nil =>
      constructor
      · intro h; cases h; exact ⟨∅, by simp⟩
      · rintro ⟨S, hS⟩
        have hE : S = ∅ := by
          ext i; exact Fin.elim0 i
        subst hE; simp at hS; subst hS; exact .nil
  | cons w ws ih =>
      constructor
      · intro h
        cases h with
        | skip h' =>
            rcases (ih T).mp h' with ⟨S, hS⟩
            refine ⟨S.map (Fin.succEmb ws.length), ?_⟩
            simpa [Finset.sum_map] using hS
        | @take _ _ s h' =>
            rcases (ih s).mp h' with ⟨S, hS⟩
            have h0 : (0 : Fin (ws.length + 1)) ∉ S.map (Fin.succEmb ws.length) := by
              simp [Finset.mem_map]
            refine ⟨insert (0 : Fin (ws.length + 1)) (S.map (Fin.succEmb ws.length)), ?_⟩
            have hsum := Finset.sum_insert
              (f := fun i : Fin (ws.length + 1) => (w :: ws)[i.1]) h0
            rw [Finset.sum_map] at hsum
            simpa [hsum] using congrArg (w + ·) hS
      · rintro ⟨S, hS⟩
        let S' : Finset (Fin ws.length) :=
          Finset.univ.filter (fun j : Fin ws.length => j.succ ∈ S)
        have hS'_sum : ∑ j ∈ S', ws[j] = ∑ i ∈ S.erase 0, (w :: ws)[i] := by
          have hEq : S.erase 0 = S'.map (Fin.succEmb ws.length) := by
            ext i
            simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_filter,
              Finset.mem_univ, true_and, S']
            constructor
            · rintro ⟨hne, hi⟩
              refine ⟨i.pred hne, ?_, Fin.succ_pred i hne⟩
              simpa [Fin.succ_pred i hne] using hi
            · rintro ⟨j, hj, rfl⟩
              exact ⟨Fin.succ_ne_zero j, hj⟩
          rw [hEq, Finset.sum_map]
          rfl
        by_cases h0 : (0 : Fin (ws.length + 1)) ∈ S
        · have hsplit : ∑ i ∈ S, (w :: ws)[i] = w + ∑ i ∈ S.erase 0, (w :: ws)[i] := by
            have := Finset.add_sum_erase S (fun i : Fin (ws.length + 1) => (w :: ws)[i]) h0
            simpa using this.symm
          have hsub : SubsetSumRec ws (∑ j ∈ S', ws[j]) := (ih _).mpr ⟨S', rfl⟩
          have hT : w + ∑ j ∈ S', ws[j] = T := by omega
          rw [← hT]
          exact .take hsub
        · have herase : S.erase 0 = S := Finset.erase_eq_of_notMem h0
          have hsub : SubsetSumRec ws (∑ j ∈ S', ws[j]) := (ih _).mpr ⟨S', rfl⟩
          have hT : ∑ j ∈ S', ws[j] = T := by
            rw [hS'_sum, herase, hS]
          rw [← hT]
          exact .skip hsub

/-- `SubsetSumRec` is invariant under list reversal (helper for `foldl` DP). -/
theorem subsetSumRec_append_singleton (ws : List Nat) (w T : Nat) :
    SubsetSumRec (ws ++ [w]) T ↔
      SubsetSumRec ws T ∨ (w ≤ T ∧ SubsetSumRec ws (T - w)) := by
  induction ws generalizing T with
  | nil =>
      constructor
      · intro h
        cases h with
        | skip h' => cases h'; exact Or.inl .nil
        | @take _ _ s h' =>
            cases h'
            exact Or.inr ⟨Nat.le_add_right w 0, by simp; exact .nil⟩
      · rintro (h | ⟨hle, h⟩)
        · cases h; exact .skip .nil
        · generalize hs : T - w = s at h
          cases h
          have : T = w + 0 := by omega
          rw [this]; exact .take .nil
  | cons x xs ih =>
      constructor
      · intro h
        cases h with
        | skip h' =>
            rcases (ih T).mp h' with h1 | ⟨hle, h2⟩
            · exact Or.inl (.skip h1)
            · exact Or.inr ⟨hle, .skip h2⟩
        | @take _ _ s h' =>
            rcases (ih s).mp h' with h1 | ⟨hle, h2⟩
            · exact Or.inl (.take h1)
            · refine Or.inr ⟨by omega, ?_⟩
              have heq : x + s - w = x + (s - w) := by omega
              rw [heq]; exact .take h2
      · rintro (h | ⟨hle, h⟩)
        · cases h with
          | skip h' => exact .skip ((ih T).mpr (Or.inl h'))
          | @take _ _ s h' => exact .take ((ih s).mpr (Or.inl h'))
        · generalize hsub : T - w = r at h
          cases h with
          | skip h' =>
              refine .skip ((ih T).mpr (Or.inr ⟨hle, ?_⟩))
              rwa [hsub]
          | @take _ _ s h' =>
              have hT : T = x + (w + s) := by omega
              rw [hT]
              refine .take ((ih (w + s)).mpr (Or.inr ⟨by omega, ?_⟩))
              have : w + s - w = s := by omega
              rw [this]; exact h'

/-- Single dynamic-programming row update over table length `T + 1`:
cell `s` becomes `true` iff `s` was already reachable OR `w ≤ s` and `s - w` was reachable. -/
def subsetSumDPStep (T : Nat) (row : List Bool) (w : Nat) : List Bool :=
  (List.range (T + 1)).map fun s =>
    row.getD s false || (decide (w ≤ s) && row.getD (s - w) false)

/-- Initial dynamic-programming row of length `T + 1`: only sum `0` is reachable. -/
def subsetSumDPInit (T : Nat) : List Bool :=
  true :: List.replicate T false

/-- Full dynamic-programming table after processing all weights `ws`. -/
def subsetSumDPTable (ws : List Nat) (T : Nat) : List Bool :=
  ws.foldl (subsetSumDPStep T) (subsetSumDPInit T)

/-- Constructive `O(n · B)` dynamic-programming decider for `SUBSET-SUM`. -/
def subsetSumDP (ws : List Nat) (T : Nat) : Bool :=
  (subsetSumDPTable ws T).getD T false

/-- Exact cell-update step count of `subsetSumDP ws T`: `(T + 1)` initialization writes
plus `ws.length * (T + 1)` table-cell transition updates. -/
def subsetSumDPSteps (ws : List Nat) (T : Nat) : Nat :=
  (T + 1) + ws.length * (T + 1)

/-- `subsetSumDPInit T` has exact length `T + 1`. -/
theorem subsetSumDPInit_length (T : Nat) : (subsetSumDPInit T).length = T + 1 := by
  simp [subsetSumDPInit]

/-- `subsetSumDPStep T row w` has exact length `T + 1`. -/
theorem subsetSumDPStep_length (T : Nat) (row : List Bool) (w : Nat) :
    (subsetSumDPStep T row w).length = T + 1 := by
  simp [subsetSumDPStep]

/-- Reading entry `s ≤ T` from `subsetSumDPStep T row w`. -/
theorem subsetSumDPStep_getD {T s : Nat} (hs : s ≤ T) (row : List Bool) (w : Nat) :
    (subsetSumDPStep T row w).getD s false =
      (row.getD s false || (decide (w ≤ s) && row.getD (s - w) false)) := by
  have hlt : s < (subsetSumDPStep T row w).length := by
    rw [subsetSumDPStep_length]; omega
  rw [List.getD, List.getElem?_eq_getElem hlt]
  simp [subsetSumDPStep]

/-- Invariant of `subsetSumDPTable`: for every `s ≤ T`, table entry `s` is `true`
iff `SubsetSumRec ws s`. -/
theorem subsetSumDPTable_getD_iff (ws : List Nat) (T : Nat) :
    ∀ s ≤ T, (subsetSumDPTable ws T).getD s false = true ↔ SubsetSumRec ws s := by
  unfold subsetSumDPTable
  induction ws using List.reverseRecOn with
  | nil =>
      intro s hs
      cases s with
      | zero =>
          simp [subsetSumDPInit]
          exact .nil
      | succ s' =>
          have hlt : s' + 1 < (subsetSumDPInit T).length := by
            rw [subsetSumDPInit_length]; omega
          rw [List.foldl_nil, List.getD, List.getElem?_eq_getElem hlt]
          simp only [Option.getD_some, subsetSumDPInit, List.getElem_cons_succ,
            List.getElem_replicate, Bool.false_eq_true, false_iff]
          intro h; cases h
  | append_singleton xs w ih =>
      intro s hs
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        subsetSumDPStep_getD hs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [ih s hs, subsetSumRec_append_singleton]
      constructor
      · rintro (h | ⟨hle, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hle, (ih (s - w) (by omega)).mp h2⟩
      · rintro (h | ⟨hle, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hle, (ih (s - w) (by omega)).mpr h2⟩

/-- **Exact Correctness of `subsetSumDP` (`subsetSumDP_iff`):**
`subsetSumDP ws T = true` iff `SubsetSumYes ws T`. -/
theorem subsetSumDP_iff (ws : List Nat) (T : Nat) :
    subsetSumDP ws T = true ↔ SubsetSumYes ws T := by
  rw [subsetSumDP, subsetSumDPTable_getD_iff ws T T (Nat.le_refl T), subsetSumRec_iff_yes]

/-- **Pseudo-Polynomial `O(n · B)` Step Bound (`subsetSumDP_steps_le`):**
`subsetSumDPSteps ws T = (ws.length + 1) * (T + 1)`, bounded by a quadratic bivariate
polynomial `(bitLen + 1) * (maxVal + 1)` in instance length and maximum numerical value. -/
theorem subsetSumDP_steps_le (ws : List Nat) (T : Nat) :
    subsetSumDPSteps ws T = (ws.length + 1) * (T + 1) ∧
    subsetSumDPSteps ws T ≤
      (⟨1, 1, 1⟩ : BivarPoly).eval ws.length (max (listMax ws) T) := by
  refine ⟨by unfold subsetSumDPSteps; ring, ?_⟩
  simp only [subsetSumDPSteps, BivarPoly.eval, pow_one, Nat.one_mul]
  have hT : T ≤ max (listMax ws) T := Nat.le_max_right _ _
  calc (T + 1) + ws.length * (T + 1)
      = (ws.length + 1) * (T + 1) := by ring
    _ ≤ (ws.length + 1) * (max (listMax ws) T + 1) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hT 1)

/-- Concrete `NumberProblem` packaging for `SUBSET-SUM`. -/
def subsetSumProblem : NumberProblem SubsetSumInst where
  Yes inst := SubsetSumYes inst.weights inst.target
  bitLen inst := inst.weights.length + 1
  maxVal inst := max (listMax inst.weights) inst.target

/-- Exact `PARTITION` decision predicate: some subset sums to exact half of `ws.sum`. -/
def PartitionYes (ws : List Nat) : Prop :=
  ∃ S : Finset (Fin ws.length), 2 * (∑ i ∈ S, ws[i]) = ws.sum

/-- Constructive pseudo-polynomial dynamic-programming decider for `PARTITION`. -/
def partitionDP (ws : List Nat) : Bool :=
  decide (ws.sum % 2 = 0) && subsetSumDP ws (ws.sum / 2)

/-- Exact step count of `partitionDP ws` (`O(n · ∑ ws) = O(n² · maxVal)`). -/
def partitionDPSteps (ws : List Nat) : Nat :=
  ws.length + subsetSumDPSteps ws (ws.sum / 2)

/-- **Exact Correctness of `partitionDP` (`partitionDP_iff`):**
`partitionDP ws = true` iff `PartitionYes ws`. -/
theorem partitionDP_iff (ws : List Nat) :
    partitionDP ws = true ↔ PartitionYes ws := by
  simp only [partitionDP, Bool.and_eq_true, decide_eq_true_eq, subsetSumDP_iff,
    SubsetSumYes, PartitionYes]
  constructor
  · rintro ⟨heven, S, hS⟩
    refine ⟨S, ?_⟩
    omega
  · rintro ⟨S, hS⟩
    refine ⟨by omega, S, ?_⟩
    omega

/-- **Pseudo-Polynomial Step Bound for `PARTITION` (`partitionDP_steps_le`):**
`partitionDPSteps ws` is bounded by `2 * (ws.length + 1)² * (listMax ws + 1)`. -/
theorem partitionDP_steps_le (ws : List Nat) :
    partitionDPSteps ws ≤ (⟨2, 2, 1⟩ : BivarPoly).eval ws.length (listMax ws) := by
  have hsum : ws.sum / 2 ≤ ws.length * listMax ws :=
    Nat.le_trans (Nat.div_le_self _ 2) (list_sum_le_length_mul_listMax ws)
  have hsteps : subsetSumDPSteps ws (ws.sum / 2) ≤
      (ws.length + 1) * (ws.length * listMax ws + 1) := by
    rw [(subsetSumDP_steps_le ws (ws.sum / 2)).1]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hsum 1)
  have hinner : ws.length * listMax ws + 1 ≤ (ws.length + 1) * (listMax ws + 1) := by
    have : (ws.length + 1) * (listMax ws + 1) =
        ws.length * listMax ws + ws.length + listMax ws + 1 := by ring
    omega
  have h1 : subsetSumDPSteps ws (ws.sum / 2) ≤
      (ws.length + 1) ^ 2 * (listMax ws + 1) := by
    calc subsetSumDPSteps ws (ws.sum / 2)
        ≤ (ws.length + 1) * ((ws.length + 1) * (listMax ws + 1)) :=
          Nat.le_trans hsteps (Nat.mul_le_mul_left _ hinner)
      _ = (ws.length + 1) ^ 2 * (listMax ws + 1) := by ring
  have h2 : ws.length ≤ (ws.length + 1) ^ 2 * (listMax ws + 1) := by
    have hsq : ws.length ≤ (ws.length + 1) ^ 2 := by nlinarith
    exact Nat.le_trans hsq (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  unfold partitionDPSteps
  simp only [BivarPoly.eval, pow_one]
  linarith

/-- Concrete `NumberProblem` packaging for `PARTITION`. -/
def partitionProblem : NumberProblem (List Nat) where
  Yes := PartitionYes
  bitLen ws := ws.length + 1
  maxVal ws := listMax ws

end PNP.GJ78StrongNP
