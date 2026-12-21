/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Garg21UniformMorphicWordsCore

/-!
# Exact Quadratic Field Q(sqrt(5)), Beatty Sequences, and Fibonacci Word Core (Garg 2021, Section 3)

This module provides the self-contained, zero-Mathlib, zero-`Real` algebraic and combinatorial
foundations for Section 3 of:
- Swapnil Garg, *"Antipowers in Uniform Morphic Words and the Fibonacci Word"*,
  *Discrete Mathematics & Theoretical Computer Science* (DMTCS), Vol. 23:3 (2021), Paper 14,
  `doi:10.46298/dmtcs.7134`.

## Main Components

1. **Pure-Integer Irrationality of `sqrt(5)` and Ordered Field `QPhi`:**
   - `five_mul_sq_ne_sq`: pure-integer infinite descent proving `5 * v^2 = u^2 -> u = 0 /\ v = 0`.
   - Decidable positivity predicate `sqrt5Pos`, ordered quadratic field `QPhi` representing
     `(u + v * sqrt(5)) / d` (`d > 0`), exact inverse via norm rationalization, golden ratio `phi`,
     and computable floor/fractional-part functions `qphiFloor` and `qphiFrac` via `Nat.sqrt`.
2. **Fibonacci Numbers, Lucas Numbers, and Exact `Z[phi]` Binet Identities (Lemma 15):**
   - `fib`, `lucas`, two-line inductive proofs of **Lemma 15** (`fib_mul_phi_eq`:
     `F_n * phi = F_{n+1} - (-phi)^(-n)`), `fib_mul_sqrt5_eq`, `lucas_eq`, and
     `fib_mul_sqrt5_div2_eq_lucas`, plus exact fractional parts of `F_n * phi`.
3. **Non-Uniform Fibonacci Morphism, Beatty Complementarity, and Inline Fact 14:**
   - `fibMorph` (`0 -> 01`, `1 -> 0`), iterated Fibonacci words `fibIter`, infinite Fibonacci word
     `fibWord`, pure-integer Beatty complementarity for `(phi, phi^2)`, inline zero-black-box
     **Fact 14** (`fact14_fibonacci_beatty`), and fractional-part characterizations.
4. **Inline Sturmian Complexity (`p_f(d) = d + 1`) and Antipower Lower Bound (`gamma_i(k) >= k - 1`):**
   - Aperiodicity `fibWord_isAperiodic` via telescoping Beatty counts and `QPhi` Archimedean bound.
   - Cut-point interval rank `fibIntervalRank` showing `fibWord` has at most `d + 1` length-`d`
     factors, combined with Lemma 7 from `PNP.Garg21UniformMorphicWordsCore` to establish the
     exact Sturmian factor count (`fibWord_sturmian`) and the lower bound
     `fibWord_antipower_lower_bound` (`k - 1 <= d`).
-/

set_option autoImplicit false

namespace PNP.Garg21ZPhiAndFibonacciBeattyCore

open PNP.Garg21UniformMorphicWordsCore

/-! ## Section 1: Pure-Integer Irrationality of sqrt(5) and Ordered Field QPhi -/

-- Helper: a square divisible by 5 has root divisible by 5.
private theorem mod_five_eq_zero_of_sq_mod_five {u : Nat} (h : (u * u) % 5 = 0) : u % 5 = 0 := by
  have hmul : ((u % 5) * (u % 5)) % 5 = 0 := by
    rw [<- Nat.mul_mod]
    exact h
  have hlt : u % 5 < 5 := Nat.mod_lt u (by omega)
  match hr : u % 5 with
  | 0 => rfl
  | 1 => rw [hr] at hmul; simp at hmul
  | 2 => rw [hr] at hmul; simp at hmul
  | 3 => rw [hr] at hmul; simp at hmul
  | 4 => rw [hr] at hmul; simp at hmul
  | _ + 5 => omega

/-- Natural-number irrationality of `sqrt(5)`: `5 * v^2 = u^2` forces `u = 0` and `v = 0`. -/
theorem five_mul_sq_ne_sq_nat (u v : Nat) (h : 5 * v * v = u * u) : u = 0 /\ v = 0 := by
  induction v using Nat.strongRecOn generalizing u with
  | ind v ih =>
    cases v with
    | zero =>
      have hu : u * u = 0 := by omega
      cases Nat.mul_eq_zero.mp hu with
      | inl h0 => exact And.intro h0 rfl
      | inr h0 => exact And.intro h0 rfl
    | succ v0 =>
      have hu5 : u % 5 = 0 := by
        apply mod_five_eq_zero_of_sq_mod_five
        rw [<- h, Nat.mul_assoc]
        exact Nat.mul_mod_right 5 _
      let u1 := u / 5
      have hu_eq : u = 5 * u1 := by omega
      have hvsq : (v0 + 1) * (v0 + 1) = 5 * u1 * u1 := by
        rw [hu_eq] at h
        have h2 : 5 * ((v0 + 1) * (v0 + 1)) = 5 * (5 * u1 * u1) := by grind
        exact Nat.eq_of_mul_eq_mul_left (by omega) h2
      have hv5 : (v0 + 1) % 5 = 0 := by
        apply mod_five_eq_zero_of_sq_mod_five
        rw [hvsq, Nat.mul_assoc]
        exact Nat.mul_mod_right 5 _
      let v1 := (v0 + 1) / 5
      have hv_eq : v0 + 1 = 5 * v1 := by omega
      have hrec : 5 * v1 * v1 = u1 * u1 := by
        rw [hv_eq] at hvsq
        have h2 : 5 * (5 * v1 * v1) = 5 * (u1 * u1) := by grind
        exact Nat.eq_of_mul_eq_mul_left (by omega) h2
      have hv1_lt : v1 < v0 + 1 := by omega
      have hzero := ih v1 hv1_lt u1 hrec
      omega

-- Helper: `x * x = ((x.natAbs * x.natAbs : Nat) : Int)`.
private theorem int_mul_self_eq_natAbs (x : Int) : x * x = ((x.natAbs * x.natAbs : Nat) : Int) := by
  cases x with
  | ofNat n => rfl
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := by grind
    exact h

/-- Pure-integer irrationality of `sqrt(5)`: `5 * v^2 = u^2` forces `u = 0` and `v = 0`. -/
theorem five_mul_sq_ne_sq (u v : Int) (h : 5 * v * v = u * u) : u = 0 /\ v = 0 := by
  have hv := int_mul_self_eq_natAbs v
  have hu := int_mul_self_eq_natAbs u
  have h1 : ((5 * v.natAbs * v.natAbs : Nat) : Int) = ((u.natAbs * u.natAbs : Nat) : Int) := by grind
  have h0 := five_mul_sq_ne_sq_nat u.natAbs v.natAbs (Int.ofNat.inj h1)
  exact And.intro (Int.natAbs_eq_zero.mp h0.1) (Int.natAbs_eq_zero.mp h0.2)

/-- Nonzero integer elements of `Z[sqrt(5)]` have nonzero norm `u^2 - 5 * v^2`. -/
theorem norm_ne_zero_of_ne_zero (u v : Int) (h : Ne u 0 \/ Ne v 0) :
    Ne (u * u - 5 * v * v) 0 := by
  intro h0
  have hz := five_mul_sq_ne_sq u v (by omega)
  cases h with
  | inl hu => exact hu hz.1
  | inr hv => exact hv hz.2

/-- Exact pure-integer positivity predicate for `u + v * sqrt(5) > 0`. -/
def sqrt5Pos (u v : Int) : Prop :=
  (0 < u /\ (0 <= v \/ 5 * v * v < u * u)) \/
  (0 < v /\ (0 <= u \/ u * u < 5 * v * v))

/-- Decidability of `sqrt5Pos`. -/
instance instDecidableSqrt5Pos (u v : Int) : Decidable (sqrt5Pos u v) :=
  inferInstanceAs (Decidable
    ((0 < u /\ (0 <= v \/ 5 * v * v < u * u)) \/
     (0 < v /\ (0 <= u \/ u * u < 5 * v * v))))

-- Helper: square monotonicity for nonnegative integers.
private theorem sq_lt_sq_of_nonneg {a b : Int} (ha : 0 <= a) (hab : a < b) : a * a < b * b := by
  have h1 : a * a <= a * b := Int.mul_le_mul_of_nonneg_left (by omega) ha
  have h2 : a * b < b * b := Int.mul_lt_mul_of_pos_right hab (by omega)
  omega

-- Helper: square non-strict monotonicity for nonnegative integers.
private theorem sq_le_sq_of_nonneg {a b : Int} (ha : 0 <= a) (hab : a <= b) : a * a <= b * b := by
  have h1 : a * a <= a * b := Int.mul_le_mul_of_nonneg_left hab ha
  have h2 : a * b <= b * b := Int.mul_le_mul_of_nonneg_right hab (by omega)
  omega

-- Helper: square monotonicity reversed for nonnegative integers.
private theorem lt_of_sq_lt_sq {a b : Int} (hb : 0 <= b) (h : a * a < b * b) : a < b := by
  apply Classical.byContradiction
  intro hge
  have := sq_le_sq_of_nonneg hb (by omega : b <= a)
  omega

/-- Zero is not positive under `sqrt5Pos`. -/
theorem sqrt5Pos_zero : Not (sqrt5Pos 0 0) := by
  intro h
  cases h with
  | inl h1 => omega
  | inr h2 => omega

/-- Asymmetry of `sqrt5Pos`: `u + v*sqrt(5)` and `-(u + v*sqrt(5))` cannot both be positive. -/
theorem sqrt5Pos_asymm (u v : Int) (h1 : sqrt5Pos u v) (h2 : sqrt5Pos (-u) (-v)) : False := by
  have hnu : (-u) * (-u) = u * u := by grind
  have hnv : 5 * (-v) * (-v) = 5 * v * v := by grind
  rw [sqrt5Pos] at h1 h2
  rw [hnu, hnv] at h2
  cases h1 with
  | inl h1 => cases h1.2 <;> cases h2 with
    | inl h2 => cases h2.2 <;> omega
    | inr h2 => cases h2.2 <;> omega
  | inr h1 => cases h1.2 <;> cases h2 with
    | inl h2 => cases h2.2 <;> omega
    | inr h2 => cases h2.2 <;> omega

/-- Trichotomy of `sqrt5Pos` using irrationality of `sqrt(5)`. -/
theorem sqrt5Pos_trichotomy (u v : Int) :
    sqrt5Pos u v \/ (u = 0 /\ v = 0) \/ sqrt5Pos (-u) (-v) := by
  by_cases h0 : u = 0 /\ v = 0
  . exact Or.inr (Or.inl h0)
  . have hne : Ne (u * u - 5 * v * v) 0 := by
      apply norm_ne_zero_of_ne_zero
      by_cases hu : u = 0
      . exact Or.inr (fun hv => h0 (And.intro hu hv))
      . exact Or.inl hu
    have hnu : (-u) * (-u) = u * u := by grind
    have hnv : 5 * (-v) * (-v) = 5 * v * v := by grind
    by_cases hsq : 5 * v * v < u * u
    . by_cases hu : 0 < u
      . exact Or.inl (Or.inl (And.intro hu (Or.inr hsq)))
      . have hmu : 0 < -u := by
          have : Ne u 0 := by
            intro hu0; subst hu0
            have : 0 <= 5 * v * v := by rw [Int.mul_assoc, int_mul_self_eq_natAbs]; omega
            omega
          omega
        exact Or.inr (Or.inr (Or.inl (And.intro hmu (Or.inr (by rw [hnu, hnv]; exact hsq)))))
    . have hsq2 : u * u < 5 * v * v := by omega
      by_cases hv : 0 < v
      . exact Or.inl (Or.inr (And.intro hv (Or.inr hsq2)))
      . have hmv : 0 < -v := by
          have : Ne v 0 := by
            intro hv0; subst hv0
            have : 0 <= u * u := by rw [int_mul_self_eq_natAbs]; omega
            omega
          omega
        exact Or.inr (Or.inr (Or.inr (And.intro hmv (Or.inr (by rw [hnu, hnv]; exact hsq2)))))

/-- Scaling by a positive integer preserves `sqrt5Pos` in both directions. -/
theorem sqrt5Pos_scale_pos_iff {u v c : Int} (hc : 0 < c) :
    sqrt5Pos (c * u) (c * v) <-> sqrt5Pos u v := by
  have hcc : 0 < c * c := Int.mul_pos hc hc
  have hcu : 0 < c * u <-> 0 < u :=
    Iff.intro (fun h => Int.pos_of_mul_pos_right h (by omega)) (fun h => Int.mul_pos hc h)
  have hcv : 0 < c * v <-> 0 < v :=
    Iff.intro (fun h => Int.pos_of_mul_pos_right h (by omega)) (fun h => Int.mul_pos hc h)
  have hcu0 : 0 <= c * u <-> 0 <= u := by
    constructor
    . intro h; apply Classical.byContradiction; intro hlt
      have := Int.mul_neg_of_pos_of_neg hc (by omega : u < 0); omega
    . intro h; exact Int.mul_nonneg (by omega) h
  have hcv0 : 0 <= c * v <-> 0 <= v := by
    constructor
    . intro h; apply Classical.byContradiction; intro hlt
      have := Int.mul_neg_of_pos_of_neg hc (by omega : v < 0); omega
    . intro h; exact Int.mul_nonneg (by omega) h
  have hsq1 : 5 * (c * v) * (c * v) < (c * u) * (c * u) <-> 5 * v * v < u * u := by
    have hl : 5 * (c * v) * (c * v) = (c * c) * (5 * v * v) := by grind
    have hr : (c * u) * (c * u) = (c * c) * (u * u) := by grind
    rw [hl, hr]
    exact Iff.intro (fun h => Int.lt_of_mul_lt_mul_left h (by omega))
      (fun h => Int.mul_lt_mul_of_pos_left h hcc)
  have hsq2 : (c * u) * (c * u) < 5 * (c * v) * (c * v) <-> u * u < 5 * v * v := by
    have hl : 5 * (c * v) * (c * v) = (c * c) * (5 * v * v) := by grind
    have hr : (c * u) * (c * u) = (c * c) * (u * u) := by grind
    rw [hl, hr]
    exact Iff.intro (fun h => Int.lt_of_mul_lt_mul_left h (by omega))
      (fun h => Int.mul_lt_mul_of_pos_left h hcc)
  simp only [sqrt5Pos, hcu, hcv, hcu0, hcv0, hsq1, hsq2]

/-- Multiplication by `sqrt(5)` (`(u, v) |-> (5 * v, u)`) preserves `sqrt5Pos`. -/
theorem sqrt5Pos_mul_sqrt5_iff (u v : Int) : sqrt5Pos (5 * v) u <-> sqrt5Pos u v := by
  have h1 : 5 * u * u < (5 * v) * (5 * v) <-> u * u < 5 * v * v := by
    have hl : 5 * u * u = 5 * (u * u) := by grind
    have hr : (5 * v) * (5 * v) = 5 * (5 * v * v) := by grind
    omega
  have h2 : (5 * v) * (5 * v) < 5 * u * u <-> 5 * v * v < u * u := by
    have hl : 5 * u * u = 5 * (u * u) := by grind
    have hr : (5 * v) * (5 * v) = 5 * (5 * v * v) := by grind
    omega
  simp only [sqrt5Pos, h1, h2]
  constructor
  . intro h
    cases h with
    | inl h => exact Or.inr (And.intro (by omega) h.2)
    | inr h =>
      refine Or.inl (And.intro h.1 ?_)
      cases h.2 with
      | inl a => exact Or.inl (by omega)
      | inr b => exact Or.inr b
  . intro h
    cases h with
    | inl h =>
      refine Or.inr (And.intro h.1 ?_)
      cases h.2 with
      | inl a => exact Or.inl (by omega)
      | inr b => exact Or.inr b
    | inr h => exact Or.inl (And.intro (by omega) h.2)


-- Core case for `sqrt5Pos_add`: `u1 + u2 > 0` and `v1 + v2 < 0` with `v1 < 0`.
private theorem sqrt5Pos_add_u_pos_v_neg {u1 v1 u2 v2 : Int}
    (h1 : sqrt5Pos u1 v1) (h2 : sqrt5Pos u2 v2)
    (hu : 0 < u1 + u2) (hv : v1 + v2 < 0) (hv1 : v1 < 0) :
    5 * (v1 + v2) * (v1 + v2) < (u1 + u2) * (u1 + u2) := by
  have hu1_sq : 0 < u1 /\ 5 * v1 * v1 < u1 * u1 := by
    cases h1 with | inl h => cases h.2 <;> omega | inr h => omega
  by_cases hv2_neg : v2 < 0
  . have hu2_sq : 0 < u2 /\ 5 * v2 * v2 < u2 * u2 := by
      cases h2 with | inl h => cases h.2 <;> omega | inr h => omega
    have hprod_sq : (5 * v1 * v2) * (5 * v1 * v2) < (u1 * u2) * (u1 * u2) := by
      have hl : (5 * v1 * v2) * (5 * v1 * v2) = (5 * v1 * v1) * (5 * v2 * v2) := by grind
      have hr : (u1 * u2) * (u1 * u2) = (u1 * u1) * (u2 * u2) := by grind
      rw [hl, hr]
      have hp1 : 0 <= 5 * v1 * v1 := by rw [Int.mul_assoc, int_mul_self_eq_natAbs]; omega
      have hp2 : 0 < u2 * u2 := Int.mul_pos hu2_sq.1 hu2_sq.1
      have ha := Int.mul_le_mul_of_nonneg_left (by omega : 5 * v2 * v2 <= u2 * u2) hp1
      have hb := Int.mul_lt_mul_of_pos_right hu1_sq.2 hp2
      omega
    have hprod : 5 * v1 * v2 < u1 * u2 :=
      lt_of_sq_lt_sq (Int.mul_nonneg (by omega) (by omega)) hprod_sq
    grind
  . by_cases hu2_nonneg : 0 <= u2
    . have hle1 : u1 * u1 <= (u1 + u2) * (u1 + u2) := sq_le_sq_of_nonneg (by omega) (by omega)
      have hle2 : 5 * (v1 + v2) * (v1 + v2) <= 5 * v1 * v1 := by
        have hsq := sq_le_sq_of_nonneg (by omega : 0 <= -(v1 + v2)) (by omega : -(v1 + v2) <= -v1)
        have hA : (-(v1 + v2)) * (-(v1 + v2)) = (v1 + v2) * (v1 + v2) := by grind
        have hB : (-v1) * (-v1) = v1 * v1 := by grind
        grind
      omega
    . have hv2_sq : 0 < v2 /\ u2 * u2 < 5 * v2 * v2 := by
        cases h2 with | inl h => omega | inr h => cases h.2 <;> omega
      let A := u1
      let B := -u2
      let C := -v1
      let D := v2
      have hAC : 5 * C * C < A * A := by
        have : 5 * C * C = 5 * v1 * v1 := by grind
        have : A * A = u1 * u1 := rfl
        omega
      have hBD : B * B < 5 * D * D := by
        have : B * B = u2 * u2 := by grind
        have : 5 * D * D = 5 * v2 * v2 := rfl
        omega
      have hBCAD_sq : (B * C) * (B * C) < (A * D) * (A * D) := by
        have h5C : 0 < 5 * C * C := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
        have h5D : 0 < 5 * D * D := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
        have ha := Int.mul_lt_mul_of_pos_right hBD h5C
        have hb := Int.mul_lt_mul_of_pos_left hAC h5D
        have hl : 5 * ((B * C) * (B * C)) = (B * B) * (5 * C * C) := by grind
        have hr : 5 * ((A * D) * (A * D)) = (5 * D * D) * (A * A) := by grind
        omega
      have hBCAD : B * C < A * D :=
        lt_of_sq_lt_sq (Int.mul_nonneg (by omega) (by omega)) hBCAD_sq
      have hdiff : A * (C - D) < C * (A - B) := by grind
      have hdiff_sq : (A * (C - D)) * (A * (C - D)) < (C * (A - B)) * (C * (A - B)) :=
        sq_lt_sq_of_nonneg (Int.mul_nonneg (by omega) (by omega)) hdiff
      have h5diff : (A * A) * (5 * (C - D) * (C - D)) < (A * A) * ((A - B) * (A - B)) := by
        have hlt1 := Int.mul_lt_mul_of_pos_left hdiff_sq (by omega : (0 : Int) < 5)
        have hlt2 := Int.mul_lt_mul_of_pos_right hAC
          (Int.mul_pos (by omega : 0 < A - B) (by omega : 0 < A - B))
        have hl : (A * A) * (5 * (C - D) * (C - D)) = 5 * ((A * (C - D)) * (A * (C - D))) := by grind
        have hm : 5 * ((C * (A - B)) * (C * (A - B))) = (5 * C * C) * ((A - B) * (A - B)) := by grind
        omega
      have hApos : 0 < A := hu1_sq.1
      have hAA : 0 <= A * A := Int.le_of_lt (Int.mul_pos hApos hApos)
      have hres := Int.lt_of_mul_lt_mul_left h5diff hAA
      have hfin1 : 5 * (C - D) * (C - D) = 5 * (v1 + v2) * (v1 + v2) := by grind
      have hfin2 : (A - B) * (A - B) = (u1 + u2) * (u1 + u2) := by grind
      omega

/-- Closure of `sqrt5Pos` under addition. -/
theorem sqrt5Pos_add {u1 v1 u2 v2 : Int} (h1 : sqrt5Pos u1 v1) (h2 : sqrt5Pos u2 v2) :
    sqrt5Pos (u1 + u2) (v1 + v2) := by
  by_cases hu : 0 < u1 + u2
  . by_cases hv : 0 <= v1 + v2
    . exact Or.inl (And.intro hu (Or.inl hv))
    . have hvlt : v1 + v2 < 0 := by omega
      by_cases hv1 : v1 < 0
      . exact Or.inl (And.intro hu (Or.inr (sqrt5Pos_add_u_pos_v_neg h1 h2 hu hvlt hv1)))
      . have hv2 : v2 < 0 := by omega
        have hres := sqrt5Pos_add_u_pos_v_neg h2 h1 (by omega) (by omega) hv2
        rw [Int.add_comm v2 v1, Int.add_comm u2 u1] at hres
        exact Or.inl (And.intro hu (Or.inr hres))
  . by_cases hv : 0 < v1 + v2
    . by_cases hu0 : 0 <= u1 + u2
      . exact Or.inr (And.intro hv (Or.inl hu0))
      . have hult : u1 + u2 < 0 := by omega
        have h1' := (sqrt5Pos_mul_sqrt5_iff u1 v1).mpr h1
        have h2' := (sqrt5Pos_mul_sqrt5_iff u2 v2).mpr h2
        have h5v : 0 < 5 * v1 + 5 * v2 := by omega
        have hsq : 5 * (u1 + u2) * (u1 + u2) < (5 * v1 + 5 * v2) * (5 * v1 + 5 * v2) := by
          by_cases hu1 : u1 < 0
          . exact sqrt5Pos_add_u_pos_v_neg h1' h2' h5v hult hu1
          . have hu2 : u2 < 0 := by omega
            have hres := sqrt5Pos_add_u_pos_v_neg h2' h1' (by omega) (by omega) hu2
            rw [Int.add_comm u2 u1, Int.add_comm (5 * v2) (5 * v1)] at hres
            exact hres
        have h5eq : 5 * v1 + 5 * v2 = 5 * (v1 + v2) := by grind
        rw [h5eq] at hsq
        exact (sqrt5Pos_mul_sqrt5_iff (u1 + u2) (v1 + v2)).mp (Or.inl (And.intro (by omega) (Or.inr hsq)))
    . exfalso
      by_cases hu1 : u1 <= 0
      . have hv1_sq : 0 < v1 /\ u1 * u1 < 5 * v1 * v1 := by
          cases h1 with
          | inl h => omega
          | inr h =>
            have h5v : 0 < 5 * v1 * v1 := Int.mul_pos (Int.mul_pos (by omega) h.1) h.1
            cases h.2 with
            | inl hu0 =>
              have hu0' : u1 = 0 := by omega
              subst hu0'; omega
            | inr hsq => exact And.intro h.1 hsq
        have hv2 : v2 < 0 := by omega
        have hu2_sq : 0 < u2 /\ 5 * v2 * v2 < u2 * u2 := by
          cases h2 with | inl h => cases h.2 <;> omega | inr h => omega
        have hvv := sq_le_sq_of_nonneg (by omega : 0 <= v1) (by omega : v1 <= -v2)
        have huu := sq_le_sq_of_nonneg (by omega : 0 <= u2) (by omega : u2 <= -u1)
        have hA : (-v2) * (-v2) = v2 * v2 := by grind
        have hB : (-u1) * (-u1) = u1 * u1 := by grind
        grind
      . have hu2 : u2 <= 0 := by omega
        have hv2_sq : 0 < v2 /\ u2 * u2 < 5 * v2 * v2 := by
          cases h2 with
          | inl h => omega
          | inr h =>
            have h5v : 0 < 5 * v2 * v2 := Int.mul_pos (Int.mul_pos (by omega) h.1) h.1
            cases h.2 with
            | inl hu0 =>
              have hu0' : u2 = 0 := by omega
              subst hu0'; omega
            | inr hsq => exact And.intro h.1 hsq
        have hv1 : v1 < 0 := by omega
        have hu1_sq : 0 < u1 /\ 5 * v1 * v1 < u1 * u1 := by
          cases h1 with | inl h => cases h.2 <;> omega | inr h => omega
        have hvv := sq_le_sq_of_nonneg (by omega : 0 <= v2) (by omega : v2 <= -v1)
        have huu := sq_le_sq_of_nonneg (by omega : 0 <= u1) (by omega : u1 <= -u2)
        have hA : (-v1) * (-v1) = v1 * v1 := by grind
        have hB : (-u2) * (-u2) = u2 * u2 := by grind
        grind

/-- Closure of `sqrt5Pos` under multiplication in `Z[sqrt(5)]`. -/
theorem sqrt5Pos_mul {u1 v1 u2 v2 : Int} (h1 : sqrt5Pos u1 v1) (h2 : sqrt5Pos u2 v2) :
    sqrt5Pos (u1 * u2 + 5 * v1 * v2) (u1 * v2 + v1 * u2) := by
  by_cases hnn1 : 0 <= u1 /\ 0 <= v1
  . by_cases hu1 : 0 < u1
    . have ha : sqrt5Pos (u1 * u2) (u1 * v2) := (sqrt5Pos_scale_pos_iff hu1).mpr h2
      by_cases hv1 : 0 < v1
      . have hb : sqrt5Pos (v1 * (5 * v2)) (v1 * u2) :=
          (sqrt5Pos_scale_pos_iff hv1).mpr ((sqrt5Pos_mul_sqrt5_iff u2 v2).mpr h2)
        have hadd := sqrt5Pos_add ha hb
        have heq : v1 * (5 * v2) = 5 * v1 * v2 := by grind
        rw [heq] at hadd; exact hadd
      . have hv1z : v1 = 0 := by omega
        subst hv1z; simpa using ha
    . have hu1z : u1 = 0 := by omega
      have hv1 : 0 < v1 := by subst hu1z; cases h1 with | inl h => omega | inr h => omega
      subst hu1z
      have hb : sqrt5Pos (v1 * (5 * v2)) (v1 * u2) :=
        (sqrt5Pos_scale_pos_iff hv1).mpr ((sqrt5Pos_mul_sqrt5_iff u2 v2).mpr h2)
      have heq : v1 * (5 * v2) = 5 * v1 * v2 := by grind
      rw [heq] at hb; simpa using hb
  . by_cases hnn2 : 0 <= u2 /\ 0 <= v2
    . have hc1 : u1 * u2 + 5 * v1 * v2 = u2 * u1 + 5 * v2 * v1 := by grind
      have hc2 : u1 * v2 + v1 * u2 = u2 * v1 + v2 * u1 := by grind
      rw [hc1, hc2]
      by_cases hu2 : 0 < u2
      . have ha : sqrt5Pos (u2 * u1) (u2 * v1) := (sqrt5Pos_scale_pos_iff hu2).mpr h1
        by_cases hv2 : 0 < v2
        . have hb : sqrt5Pos (v2 * (5 * v1)) (v2 * u1) :=
            (sqrt5Pos_scale_pos_iff hv2).mpr ((sqrt5Pos_mul_sqrt5_iff u1 v1).mpr h1)
          have hadd := sqrt5Pos_add ha hb
          have heq : v2 * (5 * v1) = 5 * v2 * v1 := by grind
          rw [heq] at hadd; exact hadd
        . have hv2z : v2 = 0 := by omega
          subst hv2z; simpa using ha
      . have hu2z : u2 = 0 := by omega
        have hv2 : 0 < v2 := by subst hu2z; cases h2 with | inl h => omega | inr h => omega
        subst hu2z
        have hb : sqrt5Pos (v2 * (5 * v1)) (v2 * u1) :=
          (sqrt5Pos_scale_pos_iff hv2).mpr ((sqrt5Pos_mul_sqrt5_iff u1 v1).mpr h1)
        have heq : v2 * (5 * v1) = 5 * v2 * v1 := by grind
        rw [heq] at hb; simpa using hb
    . have hnm : (u1 * u2 + 5 * v1 * v2) * (u1 * u2 + 5 * v1 * v2) -
          5 * (u1 * v2 + v1 * u2) * (u1 * v2 + v1 * u2) =
          (u1 * u1 - 5 * v1 * v1) * (u2 * u2 - 5 * v2 * v2) := by grind
      cases h1 with
      | inl h1 =>
        cases h1.2 with
        | inl hv1 => exact absurd (And.intro (by omega) hv1) hnn1
        | inr hsq1 =>
          have hv1_neg : v1 < 0 := by omega
          cases h2 with
          | inl h2 =>
            cases h2.2 with
            | inl hv2 => exact absurd (And.intro (by omega) hv2) hnn2
            | inr hsq2 =>
              have hv2_neg : v2 < 0 := by omega
              have ha := Int.mul_pos h1.1 h2.1
              have hb := Int.mul_pos_of_neg_of_neg hv1_neg hv2_neg
              have hpos := Int.mul_pos
                (by omega : 0 < u1 * u1 - 5 * v1 * v1) (by omega : 0 < u2 * u2 - 5 * v2 * v2)
              exact Or.inl (And.intro (by grind) (Or.inr (by omega)))
          | inr h2 =>
            cases h2.2 with
            | inl hu2 => exact absurd (And.intro hu2 (by omega)) hnn2
            | inr hsq2 =>
              have hu2_neg : u2 < 0 := by omega
              have ha := Int.mul_pos h1.1 h2.1
              have hb := Int.mul_pos_of_neg_of_neg hv1_neg hu2_neg
              have hneg := Int.mul_neg_of_pos_of_neg
                (by omega : 0 < u1 * u1 - 5 * v1 * v1) (by omega : u2 * u2 - 5 * v2 * v2 < 0)
              exact Or.inr (And.intro (by omega) (Or.inr (by omega)))
      | inr h1 =>
        cases h1.2 with
        | inl hu1 => exact absurd (And.intro hu1 (by omega)) hnn1
        | inr hsq1 =>
          have hu1_neg : u1 < 0 := by omega
          cases h2 with
          | inl h2 =>
            cases h2.2 with
            | inl hv2 => exact absurd (And.intro (by omega) hv2) hnn2
            | inr hsq2 =>
              have hv2_neg : v2 < 0 := by omega
              have ha := Int.mul_pos_of_neg_of_neg hu1_neg hv2_neg
              have hb := Int.mul_pos h1.1 h2.1
              have hneg := Int.mul_neg_of_neg_of_pos
                (by omega : u1 * u1 - 5 * v1 * v1 < 0) (by omega : 0 < u2 * u2 - 5 * v2 * v2)
              exact Or.inr (And.intro (by omega) (Or.inr (by omega)))
          | inr h2 =>
            cases h2.2 with
            | inl hu2 => exact absurd (And.intro hu2 (by omega)) hnn2
            | inr hsq2 =>
              have hu2_neg : u2 < 0 := by omega
              have ha := Int.mul_pos_of_neg_of_neg hu1_neg hu2_neg
              have hb := Int.mul_pos h1.1 h2.1
              have hpos := Int.mul_pos_of_neg_of_neg
                (by omega : u1 * u1 - 5 * v1 * v1 < 0) (by omega : u2 * u2 - 5 * v2 * v2 < 0)
              exact Or.inl (And.intro (by grind) (Or.inr (by omega)))

/-- Exact element `(u + v * sqrt(5)) / d` of the quadratic field `Q(sqrt(5))` with `d > 0`. -/
structure QPhi where
  -- Rational numerator coefficient.
  u : Int
  -- `sqrt(5)` numerator coefficient.
  v : Int
  -- Positive natural denominator.
  d : Nat
  -- Proof that the denominator is strictly positive.
  hd : 0 < d

namespace QPhi

/-- Exact field equality `(u1 + v1*sqrt5)/d1 = (u2 + v2*sqrt5)/d2` (valid by irrationality of `sqrt(5)`). -/
def eqv (x y : QPhi) : Prop :=
  x.u * (y.d : Int) = y.u * (x.d : Int) /\ x.v * (y.d : Int) = y.v * (x.d : Int)

/-- Exact strict order `(u1 + v1*sqrt5)/d1 < (u2 + v2*sqrt5)/d2`. -/
def lt (x y : QPhi) : Prop :=
  sqrt5Pos (y.u * (x.d : Int) - x.u * (y.d : Int)) (y.v * (x.d : Int) - x.v * (y.d : Int))

/-- Exact non-strict order `x <= y` in `QPhi`. -/
def le (x y : QPhi) : Prop := lt x y \/ eqv x y

/-- Decidability of `QPhi.eqv`. -/
instance instDecidableEqv (x y : QPhi) : Decidable (eqv x y) :=
  inferInstanceAs (Decidable (_ /\ _))

/-- Decidability of `QPhi.lt`. -/
instance instDecidableLt (x y : QPhi) : Decidable (lt x y) :=
  inferInstanceAs (Decidable (sqrt5Pos _ _))

/-- Decidability of `QPhi.le`. -/
instance instDecidableLe (x y : QPhi) : Decidable (le x y) :=
  inferInstanceAs (Decidable (_ \/ _))

/-- Embed an integer `n` into `QPhi`. -/
def ofInt (n : Int) : QPhi := QPhi.mk n 0 1 Nat.zero_lt_one

/-- Embed a natural number `n` into `QPhi`. -/
def ofNat (n : Nat) : QPhi := ofInt ((n : Int))

/-- Embed a fraction `num / den` (`den > 0`) into `QPhi`. -/
def ofRat (num : Int) (den : Nat) (hden : 0 < den) : QPhi := QPhi.mk num 0 den hden

/-- Exact `sqrt(5)` in `QPhi`. -/
def sqrt5 : QPhi := QPhi.mk 0 1 1 Nat.zero_lt_one

/-- The golden ratio `phi = (1 + sqrt(5)) / 2`. -/
def phi : QPhi := QPhi.mk 1 1 2 (by omega)

/-- The reciprocal golden ratio `phi^(-1) = (-1 + sqrt(5)) / 2`. -/
def phiInv : QPhi := QPhi.mk (-1) 1 2 (by omega)

/-- The Galois conjugate `-phi^(-1) = (1 - sqrt(5)) / 2`. -/
def negPhiInv : QPhi := QPhi.mk 1 (-1) 2 (by omega)

/-- Addition in `QPhi`. -/
def add (x y : QPhi) : QPhi :=
  QPhi.mk (x.u * (y.d : Int) + y.u * (x.d : Int))
    (x.v * (y.d : Int) + y.v * (x.d : Int))
    (x.d * y.d) (Nat.mul_pos x.hd y.hd)

/-- Negation in `QPhi`. -/
def neg (x : QPhi) : QPhi := QPhi.mk (-x.u) (-x.v) x.d x.hd

/-- Subtraction in `QPhi`. -/
def sub (x y : QPhi) : QPhi := add x (neg y)

/-- Multiplication in `QPhi`. -/
def mul (x y : QPhi) : QPhi :=
  QPhi.mk (x.u * y.u + 5 * x.v * y.v)
    (x.u * y.v + x.v * y.u)
    (x.d * y.d) (Nat.mul_pos x.hd y.hd)

/-- Denominator-preserving integer scalar multiplication in `QPhi`. -/
def scaleInt (c : Int) (x : QPhi) : QPhi := QPhi.mk (c * x.u) (c * x.v) x.d x.hd

/-- Denominator-preserving natural scalar multiplication in `QPhi`. -/
def scaleNat (n : Nat) (x : QPhi) : QPhi := scaleInt ((n : Int)) x

/-- Exact division by `2` in `QPhi`. -/
def div2 (x : QPhi) : QPhi := QPhi.mk x.u x.v (2 * x.d) (Nat.mul_pos (by omega) x.hd)

/-- Exact minimum of two `QPhi` elements. -/
def min (x y : QPhi) : QPhi := if le x y then x else y

/-- Natural-number exponentiation in `QPhi`. -/
def pow (x : QPhi) : Nat -> QPhi
  | 0 => ofInt 1
  | n + 1 => mul (pow x n) x

/-- Exact power `phi^n` in `QPhi`. -/
def phiPow (n : Nat) : QPhi := pow phi n

/-- Exact power `phi^(-n)` in `QPhi`. -/
def phiInvPow (n : Nat) : QPhi := pow phiInv n

/-- Exact power `(-phi)^(-n)` in `QPhi`. -/
def negPhiInvPow (n : Nat) : QPhi := pow negPhiInv n

/-- Exact multiplicative inverse in `QPhi` for any nonzero element, via norm rationalization. -/
def inv (x : QPhi) (hx : Not (eqv x (ofInt 0))) : QPhi :=
  let nm : Int := x.u * x.u - 5 * x.v * x.v
  have hnm : Ne nm 0 := by
    apply norm_ne_zero_of_ne_zero
    by_cases hu : x.u = 0
    . exact Or.inr (fun hv => hx (And.intro (by simp [ofInt, hu]) (by simp [ofInt, hv])))
    . exact Or.inl hu
  have hd : 0 < nm.natAbs := Int.natAbs_pos.mpr hnm
  if 0 < nm then
    QPhi.mk (x.u * (x.d : Int)) (-x.v * (x.d : Int)) nm.natAbs hd
  else
    QPhi.mk (-x.u * (x.d : Int)) (x.v * (x.d : Int)) nm.natAbs hd

/-- Reflexivity of `QPhi.eqv`. -/
theorem eqv_refl (x : QPhi) : eqv x x := And.intro rfl rfl

/-- Symmetry of `QPhi.eqv`. -/
theorem eqv_symm {x y : QPhi} (h : eqv x y) : eqv y x := And.intro h.1.symm h.2.symm

/-- Transitivity of `QPhi.eqv`. -/
theorem eqv_trans {x y z : QPhi} (hxy : eqv x y) (hyz : eqv y z) : eqv x z := by
  have hy : Ne ((y.d : Int)) 0 := by have := y.hd; omega
  constructor
  . exact Int.eq_of_mul_eq_mul_right hy (by grind [hxy.1, hyz.1])
  . exact Int.eq_of_mul_eq_mul_right hy (by grind [hxy.2, hyz.2])

/-- `QPhi.add` respects `eqv`. -/
theorem add_congr {x1 x2 y1 y2 : QPhi} (hx : eqv x1 x2) (hy : eqv y1 y2) :
    eqv (add x1 y1) (add x2 y2) := by
  simp only [eqv, add, Int.natCast_mul]
  exact And.intro (by grind [hx.1, hy.1]) (by grind [hx.2, hy.2])

/-- `QPhi.neg` respects `eqv`. -/
theorem neg_congr {x y : QPhi} (h : eqv x y) : eqv (neg x) (neg y) := by
  simp only [eqv, neg]
  exact And.intro (by grind [h.1]) (by grind [h.2])

/-- `QPhi.sub` respects `eqv`. -/
theorem sub_congr {x1 x2 y1 y2 : QPhi} (hx : eqv x1 x2) (hy : eqv y1 y2) :
    eqv (sub x1 y1) (sub x2 y2) := add_congr hx (neg_congr hy)

/-- `QPhi.mul` respects `eqv`. -/
theorem mul_congr {x1 x2 y1 y2 : QPhi} (hx : eqv x1 x2) (hy : eqv y1 y2) :
    eqv (mul x1 y1) (mul x2 y2) := by
  simp only [eqv, mul, Int.natCast_mul]
  exact And.intro (by grind [hx.1, hx.2, hy.1, hy.2]) (by grind [hx.1, hx.2, hy.1, hy.2])

/-- `QPhi.div2` respects `eqv`. -/
theorem div2_congr {x y : QPhi} (h : eqv x y) : eqv (div2 x) (div2 y) := by
  simp only [eqv, div2, Int.natCast_mul]
  exact And.intro (by grind [h.1]) (by grind [h.2])

/-- `QPhi.scaleInt` coincides with multiplication by `ofInt c`. -/
theorem scaleInt_eqv_mul (c : Int) (x : QPhi) : eqv (scaleInt c x) (mul (ofInt c) x) := by
  simp only [eqv, scaleInt, mul, ofInt, Int.natCast_mul]
  exact And.intro (by grind) (by grind)

/-- `QPhi.scaleNat` coincides with multiplication by `ofNat n`. -/
theorem scaleNat_eqv_mul (n : Nat) (x : QPhi) : eqv (scaleNat n x) (mul (ofNat n) x) :=
  scaleInt_eqv_mul ((n : Int)) x

/-- `QPhi.div2` coincides with multiplication by `1 / 2`. -/
theorem div2_eqv_mul_half (x : QPhi) : eqv (div2 x) (mul x (ofRat 1 2 (by omega))) := by
  simp only [eqv, div2, mul, ofRat, Int.natCast_mul]
  exact And.intro (by grind) (by grind)

/-- `div2` distributes over addition. -/
theorem div2_add (x y : QPhi) : eqv (div2 (add x y)) (add (div2 x) (div2 y)) := by
  simp only [eqv, div2, add, Int.natCast_mul]
  exact And.intro (by grind) (by grind)

/-- `div2` distributes over subtraction. -/
theorem div2_sub (x y : QPhi) : eqv (div2 (sub x y)) (sub (div2 x) (div2 y)) := by
  simp only [eqv, div2, sub, add, neg, Int.natCast_mul]
  exact And.intro (by grind) (by grind)

/-- `QPhi.add` is commutative modulo `eqv`. -/
theorem add_comm (x y : QPhi) : eqv (add x y) (add y x) := by
  simp only [eqv, add, Int.natCast_mul]
  exact And.intro (by grind) (by grind)

/-- `QPhi.add` is associative modulo `eqv`. -/
theorem add_assoc (x y z : QPhi) : eqv (add (add x y) z) (add x (add y z)) := by
  simp only [eqv, add, Int.natCast_mul]
  exact And.intro (by grind) (by grind)

/-- Adding zero on the right preserves `eqv`. -/
theorem add_zero (x : QPhi) : eqv (add x (ofInt 0)) x := by
  simp only [eqv, add, ofInt, Int.natCast_mul]; exact And.intro (by grind) (by grind)

/-- Adding zero on the left preserves `eqv`. -/
theorem zero_add (x : QPhi) : eqv (add (ofInt 0) x) x := eqv_trans (add_comm _ _) (add_zero x)

/-- Additive inverse law `x + (-x) = 0`. -/
theorem add_neg_self (x : QPhi) : eqv (add x (neg x)) (ofInt 0) := by
  simp only [eqv, add, neg, ofInt, Int.natCast_mul]; exact And.intro (by grind) (by grind)

/-- Subtraction from self equals zero. -/
theorem sub_self (x : QPhi) : eqv (sub x x) (ofInt 0) := add_neg_self x

/-- Double negation law `-(-x) = x`. -/
theorem neg_neg (x : QPhi) : eqv (neg (neg x)) x := by
  simp only [eqv, neg]; exact And.intro (by grind) (by grind)

/-- Negation distributes over addition. -/
theorem neg_add (x y : QPhi) : eqv (neg (add x y)) (add (neg x) (neg y)) := by
  simp only [eqv, neg, add]; exact And.intro (by grind) (by grind)

/-- `QPhi.mul` is commutative modulo `eqv`. -/
theorem mul_comm (x y : QPhi) : eqv (mul x y) (mul y x) := by
  simp only [eqv, mul, Int.natCast_mul]; exact And.intro (by grind) (by grind)

/-- `QPhi.mul` is associative modulo `eqv`. -/
theorem mul_assoc (x y z : QPhi) : eqv (mul (mul x y) z) (mul x (mul y z)) := by
  simp only [eqv, mul, Int.natCast_mul]; exact And.intro (by grind) (by grind)

/-- Multiplicative right identity `x * 1 = x`. -/
theorem mul_one (x : QPhi) : eqv (mul x (ofInt 1)) x := by
  simp only [eqv, mul, ofInt, Int.natCast_mul]; exact And.intro (by grind) (by grind)

/-- Multiplicative left identity `1 * x = x`. -/
theorem one_mul (x : QPhi) : eqv (mul (ofInt 1) x) x := eqv_trans (mul_comm _ _) (mul_one x)

/-- Multiplicative zero law `x * 0 = 0`. -/
theorem mul_zero (x : QPhi) : eqv (mul x (ofInt 0)) (ofInt 0) := by
  simp only [eqv, mul, ofInt, Int.natCast_mul]; exact And.intro (by grind) (by grind)

/-- Left distributivity `x * (y + z) = x * y + x * z`. -/
theorem left_distrib (x y z : QPhi) : eqv (mul x (add y z)) (add (mul x y) (mul x z)) := by
  simp only [eqv, mul, add, Int.natCast_mul]; exact And.intro (by grind) (by grind)

/-- Right distributivity `(x + y) * z = x * z + y * z`. -/
theorem right_distrib (x y z : QPhi) : eqv (mul (add x y) z) (add (mul x z) (mul y z)) :=
  eqv_trans (mul_comm _ _)
    (eqv_trans (left_distrib z x y) (add_congr (mul_comm z x) (mul_comm z y)))

/-- Multiplication pulls negation out of the right factor. -/
theorem mul_neg (x y : QPhi) : eqv (mul x (neg y)) (neg (mul x y)) := by
  simp only [eqv, mul, neg]; exact And.intro (by grind) (by grind)

/-- Multiplication pulls negation out of the left factor. -/
theorem neg_mul (x y : QPhi) : eqv (mul (neg x) y) (neg (mul x y)) :=
  eqv_trans (mul_comm _ _) (eqv_trans (mul_neg y x) (neg_congr (mul_comm y x)))

/-- Left distributivity over subtraction. -/
theorem mul_sub (x y z : QPhi) : eqv (mul x (sub y z)) (sub (mul x y) (mul x z)) :=
  eqv_trans (left_distrib x y (neg z)) (add_congr (eqv_refl _) (mul_neg x z))

/-- Right distributivity over subtraction. -/
theorem sub_mul (x y z : QPhi) : eqv (mul (sub x y) z) (sub (mul x z) (mul y z)) :=
  eqv_trans (right_distrib x (neg y) z) (add_congr (eqv_refl _) (neg_mul y z))

/-- Exact multiplicative inverse identity `x * inv x = 1`. -/
theorem mul_inv_eqv_one (x : QPhi) (hx : Not (eqv x (ofInt 0))) :
    eqv (mul x (inv x hx)) (ofInt 1) := by
  unfold inv
  dsimp only
  have hnm_ne : Ne (x.u * x.u - 5 * x.v * x.v) 0 := by
    apply norm_ne_zero_of_ne_zero
    by_cases hu : x.u = 0
    . exact Or.inr (fun hv => hx (And.intro (by simp [ofInt, hu]) (by simp [ofInt, hv])))
    . exact Or.inl hu
  by_cases hpos : 0 < x.u * x.u - 5 * x.v * x.v
  . simp only [hpos, ite_true, eqv, mul, ofInt, Int.natCast_mul]
    have hnat : ((x.u * x.u - 5 * x.v * x.v).natAbs : Int) = x.u * x.u - 5 * x.v * x.v := by omega
    rw [hnat]
    exact And.intro (by grind) (by grind)
  . simp only [hpos, ite_false, eqv, mul, ofInt, Int.natCast_mul]
    have hnat : ((x.u * x.u - 5 * x.v * x.v).natAbs : Int) = -(x.u * x.u - 5 * x.v * x.v) := by omega
    rw [hnat]
    exact And.intro (by grind) (by grind)

/-- `ofInt` preserves addition. -/
theorem ofInt_add (a b : Int) : eqv (ofInt (a + b)) (add (ofInt a) (ofInt b)) := by
  simp [eqv, ofInt, add]

/-- `ofInt` preserves subtraction. -/
theorem ofInt_sub (a b : Int) : eqv (ofInt (a - b)) (sub (ofInt a) (ofInt b)) := by
  simp [eqv, ofInt, sub, add, neg]; omega

/-- `ofInt` preserves negation. -/
theorem ofInt_neg (a : Int) : eqv (ofInt (-a)) (neg (ofInt a)) := by
  simp [eqv, ofInt, neg]

/-- `ofInt` preserves multiplication. -/
theorem ofInt_mul (a b : Int) : eqv (ofInt (a * b)) (mul (ofInt a) (ofInt b)) := by
  simp [eqv, ofInt, mul]

/-- `ofInt` equivalence is integer equality. -/
theorem ofInt_eqv_iff (a b : Int) : eqv (ofInt a) (ofInt b) <-> a = b := by
  simp [eqv, ofInt]

/-- `ofInt` strict order is integer `<`. -/
theorem ofInt_lt_iff (a b : Int) : lt (ofInt a) (ofInt b) <-> a < b := by
  simp only [lt, ofInt, sqrt5Pos]
  constructor
  . intro h; cases h with | inl h => omega | inr h => omega
  . intro h; exact Or.inl (And.intro (by omega) (Or.inl (by omega)))

/-- `ofInt` non-strict order is integer `<=`. -/
theorem ofInt_le_iff (a b : Int) : le (ofInt a) (ofInt b) <-> a <= b := by
  simp only [le, ofInt_lt_iff, ofInt_eqv_iff]; omega

/-- `pow` respects `eqv`. -/
theorem pow_congr {x y : QPhi} (h : eqv x y) (n : Nat) : eqv (pow x n) (pow y n) := by
  induction n with
  | zero => exact eqv_refl _
  | succ n ih => exact mul_congr ih h

/-- `pow` satisfies the additive exponent law `x^(a + b) = x^a * x^b`. -/
theorem pow_add (x : QPhi) (a b : Nat) : eqv (pow x (a + b)) (mul (pow x a) (pow x b)) := by
  induction b with
  | zero => exact eqv_symm (mul_one _)
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1, pow, pow]
    exact eqv_trans (mul_congr ih (eqv_refl x)) (mul_assoc _ _ _)

/-- `QPhi.lt` is irreflexive. -/
theorem lt_irrefl (x : QPhi) : Not (lt x x) := by
  simp only [lt, Int.sub_self]; exact sqrt5Pos_zero

/-- `QPhi.lt` is asymmetric. -/
theorem lt_asymm {x y : QPhi} (h1 : lt x y) (h2 : lt y x) : False := by
  apply sqrt5Pos_asymm (y.u * (x.d : Int) - x.u * (y.d : Int))
    (y.v * (x.d : Int) - x.v * (y.d : Int)) h1
  have hu : -(y.u * (x.d : Int) - x.u * (y.d : Int)) = x.u * (y.d : Int) - y.u * (x.d : Int) := by
    omega
  have hv : -(y.v * (x.d : Int) - x.v * (y.d : Int)) = x.v * (y.d : Int) - y.v * (x.d : Int) := by
    omega
  rw [hu, hv]; exact h2

/-- `QPhi.lt` is transitive. -/
theorem lt_trans {x y z : QPhi} (hxy : lt x y) (hyz : lt y z) : lt x z := by
  have hx : 0 < (x.d : Int) := by have := x.hd; omega
  have hy : 0 < (y.d : Int) := by have := y.hd; omega
  have hz : 0 < (z.d : Int) := by have := z.hd; omega
  have hsum := sqrt5Pos_add ((sqrt5Pos_scale_pos_iff hz).mpr hxy) ((sqrt5Pos_scale_pos_iff hx).mpr hyz)
  have hu : (z.d : Int) * (y.u * (x.d : Int) - x.u * (y.d : Int)) +
      (x.d : Int) * (z.u * (y.d : Int) - y.u * (z.d : Int)) =
      (y.d : Int) * (z.u * (x.d : Int) - x.u * (z.d : Int)) := by grind
  have hv : (z.d : Int) * (y.v * (x.d : Int) - x.v * (y.d : Int)) +
      (x.d : Int) * (z.v * (y.d : Int) - y.v * (z.d : Int)) =
      (y.d : Int) * (z.v * (x.d : Int) - x.v * (z.d : Int)) := by grind
  rw [hu, hv] at hsum
  exact (sqrt5Pos_scale_pos_iff hy).mp hsum

/-- Trichotomy of the strict order on `QPhi`. -/
theorem lt_trichotomy (x y : QPhi) : lt x y \/ eqv x y \/ lt y x := by
  rcases sqrt5Pos_trichotomy
      (y.u * (x.d : Int) - x.u * (y.d : Int))
      (y.v * (x.d : Int) - x.v * (y.d : Int)) with h | h | h
  . exact Or.inl h
  . exact Or.inr (Or.inl (And.intro (by omega) (by omega)))
  . refine Or.inr (Or.inr ?_)
    have hu : -(y.u * (x.d : Int) - x.u * (y.d : Int)) =
        x.u * (y.d : Int) - y.u * (x.d : Int) := by omega
    have hv : -(y.v * (x.d : Int) - x.v * (y.d : Int)) =
        x.v * (y.d : Int) - y.v * (x.d : Int) := by omega
    rw [hu, hv] at h; exact h

/-- `QPhi.lt` respects `eqv` in both arguments. -/
theorem lt_congr {x1 x2 y1 y2 : QPhi} (hx : eqv x1 x2) (hy : eqv y1 y2) :
    lt x1 y1 <-> lt x2 y2 := by
  have hd1 : 0 < (x1.d : Int) * (y1.d : Int) :=
    Int.mul_pos (by have := x1.hd; omega) (by have := y1.hd; omega)
  have hd2 : 0 < (x2.d : Int) * (y2.d : Int) :=
    Int.mul_pos (by have := x2.hd; omega) (by have := y2.hd; omega)
  have hu : ((x2.d : Int) * (y2.d : Int)) * (y1.u * (x1.d : Int) - x1.u * (y1.d : Int)) =
      ((x1.d : Int) * (y1.d : Int)) * (y2.u * (x2.d : Int) - x2.u * (y2.d : Int)) := by
    grind [hx.1, hy.1]
  have hv : ((x2.d : Int) * (y2.d : Int)) * (y1.v * (x1.d : Int) - x1.v * (y1.d : Int)) =
      ((x1.d : Int) * (y1.d : Int)) * (y2.v * (x2.d : Int) - x2.v * (y2.d : Int)) := by
    grind [hx.2, hy.2]
  constructor
  . intro h
    have h' := (sqrt5Pos_scale_pos_iff hd2).mpr h
    rw [hu, hv] at h'
    exact (sqrt5Pos_scale_pos_iff hd1).mp h'
  . intro h
    have h' := (sqrt5Pos_scale_pos_iff hd1).mpr h
    rw [<- hu, <- hv] at h'
    exact (sqrt5Pos_scale_pos_iff hd2).mp h'

/-- `QPhi.le` respects `eqv` in both arguments. -/
theorem le_congr {x1 x2 y1 y2 : QPhi} (hx : eqv x1 x2) (hy : eqv y1 y2) :
    le x1 y1 <-> le x2 y2 := by
  simp only [le, lt_congr hx hy]
  constructor
  . intro h; cases h with
    | inl hlt => exact Or.inl hlt
    | inr heq => exact Or.inr (eqv_trans (eqv_symm hx) (eqv_trans heq hy))
  . intro h; cases h with
    | inl hlt => exact Or.inl hlt
    | inr heq => exact Or.inr (eqv_trans hx (eqv_trans heq (eqv_symm hy)))

/-- Reflexivity of `QPhi.le`. -/
theorem le_refl (x : QPhi) : le x x := Or.inr (eqv_refl x)

/-- Strict inequality implies non-strict inequality. -/
theorem le_of_lt {x y : QPhi} (h : lt x y) : le x y := Or.inl h

/-- Equivalence implies non-strict inequality. -/
theorem le_of_eqv {x y : QPhi} (h : eqv x y) : le x y := Or.inr h

/-- Strict inequality implies non-equivalence. -/
theorem not_eqv_of_lt {x y : QPhi} (h : lt x y) : Not (eqv x y) := by
  intro heq; exact lt_irrefl y ((lt_congr heq (eqv_refl y)).mp h)

/-- Transitivity of `lt` followed by `le`. -/
theorem lt_of_lt_of_le {x y z : QPhi} (hxy : lt x y) (hyz : le y z) : lt x z := by
  cases hyz with
  | inl hlt => exact lt_trans hxy hlt
  | inr heq => exact (lt_congr (eqv_refl x) heq).mp hxy

/-- Transitivity of `le` followed by `lt`. -/
theorem lt_of_le_of_lt {x y z : QPhi} (hxy : le x y) (hyz : lt y z) : lt x z := by
  cases hxy with
  | inl hlt => exact lt_trans hlt hyz
  | inr heq => exact (lt_congr (eqv_symm heq) (eqv_refl z)).mp hyz

/-- Transitivity of `QPhi.le`. -/
theorem le_trans {x y z : QPhi} (hxy : le x y) (hyz : le y z) : le x z := by
  cases hxy with
  | inl hlt => exact Or.inl (lt_of_lt_of_le hlt hyz)
  | inr heq => exact (le_congr (eqv_symm heq) (eqv_refl z)).mp hyz

/-- Antisymmetry of `QPhi.le` up to `eqv`. -/
theorem le_antisymm_eqv {x y : QPhi} (hxy : le x y) (hyx : le y x) : eqv x y := by
  cases hxy with
  | inl h1 =>
    cases hyx with
    | inl h2 => exact absurd h2 (fun h => lt_asymm h1 h)
    | inr h2 => exact eqv_symm h2
  | inr h1 => exact h1

/-- Totality of `QPhi.le`. -/
theorem le_total (x y : QPhi) : le x y \/ le y x := by
  rcases lt_trichotomy x y with h | h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
  . exact Or.inr (Or.inl h)

/-- Negation of `lt` is `le`. -/
theorem not_lt_iff_le (x y : QPhi) : Not (lt x y) <-> le y x := by
  constructor
  . intro h
    rcases lt_trichotomy x y with hlt | heq | hgt
    . exact absurd hlt h
    . exact Or.inr (eqv_symm heq)
    . exact Or.inl hgt
  . intro h hlt; exact lt_irrefl x (lt_of_lt_of_le hlt h)

/-- Negation of `le` is `lt`. -/
theorem not_le_iff_lt (x y : QPhi) : Not (le x y) <-> lt y x := by
  constructor
  . intro h
    rcases lt_trichotomy x y with hlt | heq | hgt
    . exact absurd (Or.inl hlt) h
    . exact absurd (Or.inr heq) h
    . exact hgt
  . intro h hle; exact lt_irrefl y (lt_of_lt_of_le h hle)

/-- `0 < x` iff `sqrt5Pos x.u x.v`. -/
theorem zero_lt_iff (x : QPhi) : lt (ofInt 0) x <-> sqrt5Pos x.u x.v := by
  simp only [lt, ofInt, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.sub_zero]

/-- `x < y` iff `0 < y - x`. -/
theorem lt_iff_sub_pos (x y : QPhi) : lt x y <-> lt (ofInt 0) (sub y x) := by
  simp only [lt, ofInt, sub, add, neg, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.sub_zero]
  have hu : y.u * (x.d : Int) + -x.u * (y.d : Int) = y.u * (x.d : Int) - x.u * (y.d : Int) := by
    grind
  have hv : y.v * (x.d : Int) + -x.v * (y.d : Int) = y.v * (x.d : Int) - x.v * (y.d : Int) := by
    grind
  rw [hu, hv]

/-- Translation invariance of `QPhi.lt` on the right. -/
theorem add_lt_add_right {x y : QPhi} (h : lt x y) (z : QPhi) : lt (add x z) (add y z) := by
  rw [lt_iff_sub_pos] at h |-
  have heq : eqv (sub (add y z) (add x z)) (sub y x) := by
    simp only [eqv, sub, add, neg, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  exact (lt_congr (eqv_refl _) (eqv_symm heq)).mp h

/-- Translation invariance of `QPhi.lt` on the left. -/
theorem add_lt_add_left {x y : QPhi} (h : lt x y) (z : QPhi) : lt (add z x) (add z y) :=
  (lt_congr (add_comm x z) (add_comm y z)).mp (add_lt_add_right h z)

/-- Translation invariance of `QPhi.le` on the right. -/
theorem add_le_add_right {x y : QPhi} (h : le x y) (z : QPhi) : le (add x z) (add y z) := by
  cases h with
  | inl hlt => exact Or.inl (add_lt_add_right hlt z)
  | inr heq => exact Or.inr (add_congr heq (eqv_refl z))

/-- Translation invariance of `QPhi.le` on the left. -/
theorem add_le_add_left {x y : QPhi} (h : le x y) (z : QPhi) : le (add z x) (add z y) :=
  (le_congr (add_comm x z) (add_comm y z)).mp (add_le_add_right h z)

/-- Adding two strict inequalities preserves `<`. -/
theorem add_lt_add {x1 y1 x2 y2 : QPhi} (h1 : lt x1 y1) (h2 : lt x2 y2) :
    lt (add x1 x2) (add y1 y2) :=
  lt_trans (add_lt_add_right h1 x2) (add_lt_add_left h2 y1)

/-- Adding two non-strict inequalities preserves `<=`. -/
theorem add_le_add {x1 y1 x2 y2 : QPhi} (h1 : le x1 y1) (h2 : le x2 y2) :
    le (add x1 x2) (add y1 y2) :=
  le_trans (add_le_add_right h1 x2) (add_le_add_left h2 y1)

/-- Negation reverses strict order. -/
theorem neg_lt_neg_iff {x y : QPhi} : lt (neg y) (neg x) <-> lt x y := by
  simp only [lt, neg]
  have hu : -x.u * (y.d : Int) - -y.u * (x.d : Int) = y.u * (x.d : Int) - x.u * (y.d : Int) := by
    grind
  have hv : -x.v * (y.d : Int) - -y.v * (x.d : Int) = y.v * (x.d : Int) - x.v * (y.d : Int) := by
    grind
  rw [hu, hv]

/-- Negation reverses non-strict order. -/
theorem neg_le_neg_iff {x y : QPhi} : le (neg y) (neg x) <-> le x y := by
  simp only [le, neg_lt_neg_iff]
  constructor
  . intro h; cases h with
    | inl hlt => exact Or.inl hlt
    | inr heq => exact Or.inr (eqv_symm (eqv_trans (eqv_symm (neg_neg y)) (eqv_trans (neg_congr heq) (neg_neg x))))
  . intro h; cases h with
    | inl hlt => exact Or.inl hlt
    | inr heq => exact Or.inr (neg_congr (eqv_symm heq))

/-- Product of two strictly positive `QPhi` elements is strictly positive. -/
theorem mul_pos {x y : QPhi} (hx : lt (ofInt 0) x) (hy : lt (ofInt 0) y) :
    lt (ofInt 0) (mul x y) := by
  rw [zero_lt_iff] at hx hy |-
  exact sqrt5Pos_mul hx hy

/-- Multiplying a strict inequality on the left by a positive element preserves `<`. -/
theorem mul_lt_mul_of_pos_left {c x y : QPhi} (hc : lt (ofInt 0) c) (hxy : lt x y) :
    lt (mul c x) (mul c y) := by
  rw [lt_iff_sub_pos] at hxy |-
  exact (lt_congr (eqv_refl _) (mul_sub c y x)).mp (mul_pos hc hxy)

/-- Multiplying a strict inequality on the right by a positive element preserves `<`. -/
theorem mul_lt_mul_of_pos_right {c x y : QPhi} (hc : lt (ofInt 0) c) (hxy : lt x y) :
    lt (mul x c) (mul y c) :=
  (lt_congr (mul_comm c x) (mul_comm c y)).mp (mul_lt_mul_of_pos_left hc hxy)

/-- Multiplying a non-strict inequality on the left by a nonnegative element preserves `<=`. -/
theorem mul_le_mul_of_nonneg_left {c x y : QPhi} (hc : le (ofInt 0) c) (hxy : le x y) :
    le (mul c x) (mul c y) := by
  cases hc with
  | inl hcpos =>
    cases hxy with
    | inl hlt => exact Or.inl (mul_lt_mul_of_pos_left hcpos hlt)
    | inr heq => exact Or.inr (mul_congr (eqv_refl c) heq)
  | inr hc0 =>
    refine Or.inr (eqv_trans (mul_congr (eqv_symm hc0) (eqv_refl x)) ?_)
    exact eqv_trans (mul_comm _ _) (eqv_trans (mul_zero x)
      (eqv_symm (eqv_trans (mul_congr (eqv_symm hc0) (eqv_refl y)) (eqv_trans (mul_comm _ _) (mul_zero y)))))

/-- Multiplying a non-strict inequality on the right by a nonnegative element preserves `<=`. -/
theorem mul_le_mul_of_nonneg_right {c x y : QPhi} (hc : le (ofInt 0) c) (hxy : le x y) :
    le (mul x c) (mul y c) :=
  (le_congr (mul_comm c x) (mul_comm c y)).mp (mul_le_mul_of_nonneg_left hc hxy)

/-- `min x y <= x`. -/
theorem min_le_left (x y : QPhi) : le (min x y) x := by
  simp only [min]
  by_cases h : le x y
  . simp only [h, ite_true]; exact le_refl x
  . simp only [h, ite_false]; exact le_of_lt ((not_le_iff_lt x y).mp h)

/-- `min x y <= y`. -/
theorem min_le_right (x y : QPhi) : le (min x y) y := by
  simp only [min]
  by_cases h : le x y
  . simp only [h, ite_true]
  . simp only [h, ite_false]; exact le_refl y

/-- Universal lower-bound property of `min`. -/
theorem le_min_iff (z x y : QPhi) : le z (min x y) <-> le z x /\ le z y := by
  simp only [min]
  by_cases h : le x y
  . simp only [h, ite_true]
    exact Iff.intro (fun hzx => And.intro hzx (le_trans hzx h)) (fun hboth => hboth.1)
  . simp only [h, ite_false]
    have hyx : le y x := le_of_lt ((not_le_iff_lt x y).mp h)
    exact Iff.intro (fun hzy => And.intro (le_trans hzy hyx) hzy) (fun hboth => hboth.2)

/-- `min` respects `eqv`. -/
theorem min_congr {x1 x2 y1 y2 : QPhi} (hx : eqv x1 x2) (hy : eqv y1 y2) :
    eqv (min x1 y1) (min x2 y2) := by
  apply le_antisymm_eqv
  . exact (le_min_iff _ _ _).mpr (And.intro (le_trans (min_le_left x1 y1) (le_of_eqv hx))
      (le_trans (min_le_right x1 y1) (le_of_eqv hy)))
  . exact (le_min_iff _ _ _).mpr (And.intro (le_trans (min_le_left x2 y2) (le_of_eqv (eqv_symm hx)))
      (le_trans (min_le_right x2 y2) (le_of_eqv (eqv_symm hy))))

/-- Any element with nonzero `sqrt(5)` coefficient is not equivalent to an integer. -/
theorem irrational_ne_ofInt (x : QPhi) (hv : Ne x.v 0) (n : Int) : Not (eqv x (ofInt n)) := by
  intro h
  have h2 := h.2
  simp [ofInt] at h2
  exact hv h2

/-- Basic exact constants and quadratic identities for `phi`, `phiInv`, `negPhiInv`, and `sqrt5`. -/
theorem phi_pos : lt (ofInt 0) phi := by decide
/-- `phiInv > 0`. -/
theorem phiInv_pos : lt (ofInt 0) phiInv := by decide
/-- `sqrt5 > 0`. -/
theorem sqrt5_pos : lt (ofInt 0) sqrt5 := by decide
/-- `1 < phi`. -/
theorem phi_gt_one : lt (ofInt 1) phi := by decide
/-- `phi < 2`. -/
theorem phi_lt_two : lt phi (ofInt 2) := by decide
/-- `phiInv < 1`. -/
theorem phiInv_lt_one : lt phiInv (ofInt 1) := by decide
/-- `1 / 2 < phiInv`. -/
theorem phiInv_gt_half : lt (ofRat 1 2 (by omega)) phiInv := by decide
/-- `phi^2 = phi + 1`. -/
theorem phi_sq_eqv : eqv (mul phi phi) (add phi (ofInt 1)) := by decide
/-- `phi * phiInv = 1`. -/
theorem phi_mul_phiInv : eqv (mul phi phiInv) (ofInt 1) := by decide
/-- `phi * negPhiInv = -1`. -/
theorem phi_mul_negPhiInv : eqv (mul phi negPhiInv) (ofInt (-1)) := by decide
/-- `negPhiInv^2 = negPhiInv + 1`. -/
theorem negPhiInv_sq_eqv : eqv (mul negPhiInv negPhiInv) (add negPhiInv (ofInt 1)) := by decide
/-- `phiInv + phiInv^2 = 1`. -/
theorem phiInv_add_phiInv_sq : eqv (add phiInv (mul phiInv phiInv)) (ofInt 1) := by decide
/-- `phi = 1 + phiInv`. -/
theorem phi_eqv_one_add_phiInv : eqv phi (add (ofInt 1) phiInv) := by decide
/-- `sqrt(5) / 2 = phi - 1 / 2`. -/
theorem sqrt5_div2_eqv_phi_sub_half : eqv (div2 sqrt5) (sub phi (ofRat 1 2 (by omega))) := by decide
/-- `negPhiInv = -phiInv`. -/
theorem negPhiInv_eqv_neg_phiInv : eqv negPhiInv (neg phiInv) := by decide

/-- `phi^n > 0` for all `n`. -/
theorem phiPow_pos (n : Nat) : lt (ofInt 0) (phiPow n) := by
  induction n with
  | zero => decide
  | succ n ih => exact mul_pos ih phi_pos

/-- `phi^(-n) > 0` for all `n`. -/
theorem phiInvPow_pos (n : Nat) : lt (ofInt 0) (phiInvPow n) := by
  induction n with
  | zero => decide
  | succ n ih => exact mul_pos ih phiInv_pos

/-- `phi^n * phi^(-n) = 1` for all `n`. -/
theorem phiPow_mul_phiInvPow (n : Nat) : eqv (mul (phiPow n) (phiInvPow n)) (ofInt 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [phiPow, phiInvPow, pow]
    have h1 : eqv (mul (mul (pow phi n) phi) (mul (pow phiInv n) phiInv))
        (mul (mul (pow phi n) (pow phiInv n)) (mul phi phiInv)) := by
      have ha := mul_assoc (pow phi n) phi (mul (pow phiInv n) phiInv)
      have hb := mul_congr (eqv_refl (pow phi n))
        (eqv_trans (eqv_symm (mul_assoc phi (pow phiInv n) phiInv))
          (eqv_trans (mul_congr (mul_comm phi (pow phiInv n)) (eqv_refl phiInv))
            (mul_assoc (pow phiInv n) phi phiInv)))
      exact eqv_trans ha (eqv_trans hb (eqv_symm (mul_assoc (pow phi n) (pow phiInv n) (mul phi phiInv))))
    exact eqv_trans h1 (eqv_trans (mul_congr ih phi_mul_phiInv) (mul_one _))

/-- `phi^(n + 2) = phi^(n + 1) + phi^n`. -/
theorem phiPow_add_two (n : Nat) : eqv (phiPow (n + 2)) (add (phiPow (n + 1)) (phiPow n)) := by
  simp only [phiPow, pow]
  exact eqv_trans (mul_assoc (pow phi n) phi phi)
    (eqv_trans (mul_congr (eqv_refl _) phi_sq_eqv)
      (eqv_trans (left_distrib (pow phi n) phi (ofInt 1))
        (add_congr (eqv_refl _) (mul_one _))))

/-- `(-phi)^(-(n + 2)) = (-phi)^(-(n + 1)) + (-phi)^(-n)`. -/
theorem negPhiInvPow_add_two (n : Nat) :
    eqv (negPhiInvPow (n + 2)) (add (negPhiInvPow (n + 1)) (negPhiInvPow n)) := by
  simp only [negPhiInvPow, pow]
  exact eqv_trans (mul_assoc (pow negPhiInv n) negPhiInv negPhiInv)
    (eqv_trans (mul_congr (eqv_refl _) negPhiInv_sq_eqv)
      (eqv_trans (left_distrib (pow negPhiInv n) negPhiInv (ofInt 1))
        (add_congr (eqv_refl _) (mul_one _))))

/-- Even powers of `-phi^(-1)` equal `phi^(-2k)`. -/
theorem negPhiInvPow_even (k : Nat) : eqv (negPhiInvPow (2 * k)) (phiInvPow (2 * k)) := by
  induction k with
  | zero => exact eqv_refl _
  | succ k ih =>
    have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hstep]
    simp only [negPhiInvPow, phiInvPow, pow]
    have hsq : eqv (mul negPhiInv negPhiInv) (mul phiInv phiInv) := by decide
    exact eqv_trans (mul_assoc _ _ _)
      (eqv_trans (mul_congr ih hsq) (eqv_symm (mul_assoc _ _ _)))

/-- Odd powers of `-phi^(-1)` equal `-phi^(-(2k + 1))`. -/
theorem negPhiInvPow_odd (k : Nat) :
    eqv (negPhiInvPow (2 * k + 1)) (neg (phiInvPow (2 * k + 1))) := by
  simp only [negPhiInvPow, phiInvPow, pow]
  exact eqv_trans (mul_congr (negPhiInvPow_even k) negPhiInv_eqv_neg_phiInv) (mul_neg _ _)

/-- `phi^(-(n + 1)) < phi^(-n)` for all `n`. -/
theorem phiInvPow_succ_lt (n : Nat) : lt (phiInvPow (n + 1)) (phiInvPow n) := by
  simp only [phiInvPow, pow]
  exact (lt_congr (eqv_refl _) (mul_one _)).mp (mul_lt_mul_of_pos_left (phiInvPow_pos n) phiInv_lt_one)

/-- Strict antitonicity of `phi^(-n)`. -/
theorem phiInvPow_strictAnti {m n : Nat} (h : m < n) : lt (phiInvPow n) (phiInvPow m) := by
  induction h with
  | refl => exact phiInvPow_succ_lt m
  | step _ ih => exact lt_trans (phiInvPow_succ_lt _) ih

/-- `phi^(-n) < 1` for all `n >= 1`. -/
theorem phiInvPow_lt_one {n : Nat} (hn : 1 <= n) : lt (phiInvPow n) (ofInt 1) :=
  phiInvPow_strictAnti (by omega : 0 < n)

/-- `phi^(-(n + 1)) * phi = phi^(-n)`. -/
theorem phiInvPow_succ_mul_phi (n : Nat) : eqv (mul (phiInvPow (n + 1)) phi) (phiInvPow n) := by
  simp only [phiInvPow, pow]
  exact eqv_trans (mul_assoc _ _ _)
    (eqv_trans (mul_congr (eqv_refl _) (eqv_trans (mul_comm _ _) phi_mul_phiInv)) (mul_one _))

/-- Exact computable floor function on `QPhi` using `Nat.sqrt` (zero Classical choice). -/
def qphiFloor (x : QPhi) : Int :=
  let m : Int := ((Nat.sqrt (5 * x.v.natAbs * x.v.natAbs) : Nat) : Int)
  if 0 <= x.v then
    Int.ediv (x.u + m) ((x.d : Int))
  else
    Int.ediv (x.u - m - 1) ((x.d : Int))

/-- Exact floor specification: `qphiFloor x <= x < qphiFloor x + 1`. -/
theorem qphiFloor_spec (x : QPhi) :
    le (ofInt (qphiFloor x)) x /\ lt x (ofInt (qphiFloor x + 1)) := by
  have hd_pos : (0 : Int) < (x.d : Int) := by have := x.hd; omega
  have hd_ne : Ne ((x.d : Int)) 0 := by omega
  let mNat : Nat := Nat.sqrt (5 * x.v.natAbs * x.v.natAbs)
  let m : Int := (mNat : Int)
  have hm_le : mNat * mNat <= 5 * x.v.natAbs * x.v.natAbs := Nat.sqrt_le _
  have hm_lt : 5 * x.v.natAbs * x.v.natAbs < (mNat + 1) * (mNat + 1) := Nat.lt_succ_sqrt _
  have hv_sq : 5 * x.v * x.v = ((5 * x.v.natAbs * x.v.natAbs : Nat) : Int) := by
    have := int_mul_self_eq_natAbs x.v; grind
  have hm_sq : m * m <= 5 * x.v * x.v := by
    have h1 : m * m = ((mNat * mNat : Nat) : Int) := by grind
    have h2 : ((mNat * mNat : Nat) : Int) <= ((5 * x.v.natAbs * x.v.natAbs : Nat) : Int) :=
      Int.ofNat_le.mpr hm_le
    omega
  have hm1_sq : 5 * x.v * x.v < (m + 1) * (m + 1) := by
    have h1 : (m + 1) * (m + 1) = (((mNat + 1) * (mNat + 1) : Nat) : Int) := by grind
    have h2 : ((5 * x.v.natAbs * x.v.natAbs : Nat) : Int) < (((mNat + 1) * (mNat + 1) : Nat) : Int) :=
      Int.ofNat_lt.mpr hm_lt
    omega
  have hediv : forall a : Int,
      (x.d : Int) * Int.ediv a (x.d : Int) <= a /\
      a < (x.d : Int) * (Int.ediv a (x.d : Int) + 1) := by
    intro a
    have hdiv : (x.d : Int) * Int.ediv a (x.d : Int) + Int.emod a (x.d : Int) = a :=
      Int.mul_ediv_add_emod a (x.d : Int)
    have hr0 : 0 <= Int.emod a (x.d : Int) := Int.emod_nonneg a hd_ne
    have hr1 : Int.emod a (x.d : Int) < (x.d : Int) := Int.emod_lt_of_pos a hd_pos
    have hmul : (x.d : Int) * (Int.ediv a (x.d : Int) + 1) =
        (x.d : Int) * Int.ediv a (x.d : Int) + (x.d : Int) := by grind
    omega
  simp only [qphiFloor]
  by_cases hv0 : 0 <= x.v
  . simp only [hv0, ite_true]
    let q := Int.ediv (x.u + m) (x.d : Int)
    change le (ofInt q) x /\ lt x (ofInt (q + 1))
    have hq : (x.d : Int) * q <= x.u + m /\ x.u + m < (x.d : Int) * (q + 1) := hediv (x.u + m)
    by_cases hvz : x.v = 0
    . have hm0 : m = 0 := by
        have hvn : x.v.natAbs = 0 := by omega
        change ((Nat.sqrt (5 * x.v.natAbs * x.v.natAbs) : Nat) : Int) = 0
        rw [hvn]; rfl
      have hq' : (x.d : Int) * q <= x.u /\ x.u < (x.d : Int) * (q + 1) := by omega
      constructor
      . by_cases heq : (x.d : Int) * q = x.u
        . exact Or.inr (And.intro (by simp [ofInt]; grind) (by simp [ofInt, hvz]))
        . refine Or.inl ?_
          simp only [lt, ofInt, hvz, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.sub_zero, sqrt5Pos]
          exact Or.inl (And.intro (by grind) (Or.inl (by omega)))
      . simp only [lt, ofInt, hvz, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.sub_zero, sqrt5Pos]
        exact Or.inl (And.intro (by grind) (Or.inl (by omega)))
    . have hvpos : 0 < x.v := by omega
      have hm_strict : m * m < 5 * x.v * x.v := by
        apply Classical.byContradiction
        intro hge
        have hz := five_mul_sq_ne_sq m x.v (by omega)
        omega
      constructor
      . refine Or.inl ?_
        simp only [lt, ofInt, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.sub_zero, sqrt5Pos]
        refine Or.inr (And.intro hvpos ?_)
        by_cases hu : 0 <= x.u - q * (x.d : Int)
        . exact Or.inl hu
        . refine Or.inr ?_
          have hle : -(x.u - q * (x.d : Int)) <= m := by grind
          have hsq := sq_le_sq_of_nonneg (by omega : 0 <= -(x.u - q * (x.d : Int))) hle
          have hneg : (-(x.u - q * (x.d : Int))) * (-(x.u - q * (x.d : Int))) =
              (x.u - q * (x.d : Int)) * (x.u - q * (x.d : Int)) := by grind
          omega
      . simp only [lt, ofInt, Int.natCast_one, Int.mul_one, Int.zero_mul, sqrt5Pos]
        have hposu : m + 1 <= (q + 1) * (x.d : Int) - x.u := by grind
        have hsq := sq_le_sq_of_nonneg (by omega : 0 <= m + 1) hposu
        have h5 : 5 * (0 - x.v) * (0 - x.v) = 5 * x.v * x.v := by grind
        exact Or.inl (And.intro (by omega) (Or.inr (by omega)))
  . simp only [hv0, ite_false]
    have hvneg : x.v < 0 := by omega
    have hm_strict : m * m < 5 * x.v * x.v := by
      apply Classical.byContradiction
      intro hge
      have hz := five_mul_sq_ne_sq m x.v (by omega)
      omega
    let q := Int.ediv (x.u - m - 1) (x.d : Int)
    change le (ofInt q) x /\ lt x (ofInt (q + 1))
    have hq : (x.d : Int) * q <= x.u - m - 1 /\ x.u - m - 1 < (x.d : Int) * (q + 1) :=
      hediv (x.u - m - 1)
    constructor
    . refine Or.inl ?_
      simp only [lt, ofInt, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.sub_zero, sqrt5Pos]
      have hposu : m + 1 <= x.u - q * (x.d : Int) := by grind
      have hsq := sq_le_sq_of_nonneg (by omega : 0 <= m + 1) hposu
      exact Or.inl (And.intro (by omega) (Or.inr (by omega)))
    . simp only [lt, ofInt, Int.natCast_one, Int.mul_one, Int.zero_mul, sqrt5Pos]
      refine Or.inr (And.intro (by omega) ?_)
      by_cases hu : 0 <= (q + 1) * (x.d : Int) - x.u
      . exact Or.inl hu
      . refine Or.inr ?_
        have hle : -((q + 1) * (x.d : Int) - x.u) <= m := by grind
        have hsq := sq_le_sq_of_nonneg (by omega : 0 <= -((q + 1) * (x.d : Int) - x.u)) hle
        have hneg : (-((q + 1) * (x.d : Int) - x.u)) * (-((q + 1) * (x.d : Int) - x.u)) =
            ((q + 1) * (x.d : Int) - x.u) * ((q + 1) * (x.d : Int) - x.u) := by grind
        have h5 : 5 * (0 - x.v) * (0 - x.v) = 5 * x.v * x.v := by grind
        omega

/-- Uniqueness of the floor characterization in `QPhi`. -/
theorem qphiFloor_unique {x : QPhi} {q : Int}
    (hle : le (ofInt q) x) (hlt : lt x (ofInt (q + 1))) : q = qphiFloor x := by
  have hspec := qphiFloor_spec x
  have h1 : q < qphiFloor x + 1 := (ofInt_lt_iff _ _).mp (lt_of_le_of_lt hle hspec.2)
  have h2 : qphiFloor x < q + 1 := (ofInt_lt_iff _ _).mp (lt_of_le_of_lt hspec.1 hlt)
  omega

/-- Concrete floor evaluation helper via `QPhi.le` and `QPhi.lt`. -/
theorem qphiFloor_eq_of_bounds {x : QPhi} {q : Int}
    (hle : le (ofInt q) x) (hlt : lt x (ofInt (q + 1))) : qphiFloor x = q :=
  (qphiFloor_unique hle hlt).symm

/-- Exact floor of `phi` is `1`. -/
theorem qphiFloor_phi : qphiFloor phi = 1 :=
  qphiFloor_eq_of_bounds (by decide) (by decide)

/-- `qphiFloor` respects `QPhi.eqv`. -/
theorem qphiFloor_congr {x y : QPhi} (h : eqv x y) : qphiFloor x = qphiFloor y := by
  have hx := qphiFloor_spec x
  exact qphiFloor_unique ((le_congr (eqv_refl _) h).mp hx.1) ((lt_congr h (eqv_refl _)).mp hx.2)

/-- `qphiFloor (ofInt n) = n`. -/
theorem qphiFloor_ofInt (n : Int) : qphiFloor (ofInt n) = n :=
  (qphiFloor_unique (le_refl (ofInt n)) ((ofInt_lt_iff n (n + 1)).mpr (by omega))).symm

/-- `qphiFloor (x + n) = qphiFloor x + n`. -/
theorem qphiFloor_add_ofInt (x : QPhi) (n : Int) : qphiFloor (add x (ofInt n)) = qphiFloor x + n := by
  have hx := qphiFloor_spec x
  symm
  apply qphiFloor_unique
  . exact (le_congr (eqv_symm (ofInt_add (qphiFloor x) n)) (eqv_refl _)).mp
      (add_le_add_right hx.1 (ofInt n))
  . have h1 : eqv (add (ofInt (qphiFloor x + 1)) (ofInt n)) (ofInt (qphiFloor x + n + 1)) := by
      have := ofInt_add (qphiFloor x + 1) n
      have h2 : qphiFloor x + 1 + n = qphiFloor x + n + 1 := by omega
      rw [h2] at this
      exact eqv_symm this
    exact (lt_congr (eqv_refl _) h1).mp (add_lt_add_right hx.2 (ofInt n))

/-- Monotonicity of `qphiFloor`. -/
theorem qphiFloor_mono {x y : QPhi} (h : le x y) : qphiFloor x <= qphiFloor y := by
  have hx := qphiFloor_spec x
  have hy := qphiFloor_spec y
  have hlt : qphiFloor x < qphiFloor y + 1 :=
    (ofInt_lt_iff _ _).mp (lt_of_le_of_lt (le_trans hx.1 h) hy.2)
  omega

/-- `n <= x` iff `n <= qphiFloor x`. -/
theorem ofInt_le_iff_le_qphiFloor (n : Int) (x : QPhi) :
    le (ofInt n) x <-> n <= qphiFloor x := by
  constructor
  . intro h
    have := qphiFloor_mono h
    rw [qphiFloor_ofInt] at this
    exact this
  . intro h
    exact le_trans ((ofInt_le_iff n (qphiFloor x)).mpr h) (qphiFloor_spec x).1

/-- `x < n` iff `qphiFloor x < n`. -/
theorem lt_ofInt_iff_qphiFloor_lt (x : QPhi) (n : Int) :
    lt x (ofInt n) <-> qphiFloor x < n := by
  constructor
  . intro h
    exact (ofInt_lt_iff _ _).mp (lt_of_le_of_lt (qphiFloor_spec x).1 h)
  . intro h
    exact lt_of_lt_of_le (qphiFloor_spec x).2 ((ofInt_le_iff _ _).mpr (by omega))

/-- Exact computable fractional part `qphiFrac x = x - floor(x)` in `[0, 1)`. -/
def qphiFrac (x : QPhi) : QPhi := sub x (ofInt (qphiFloor x))

/-- `0 <= qphiFrac x`. -/
theorem qphiFrac_nonneg (x : QPhi) : le (ofInt 0) (qphiFrac x) := by
  have h := (qphiFloor_spec x).1
  have h1 := add_le_add_right h (neg (ofInt (qphiFloor x)))
  exact (le_congr (add_neg_self (ofInt (qphiFloor x))) (eqv_refl _)).mp h1

/-- `qphiFrac x < 1`. -/
theorem qphiFrac_lt_one (x : QPhi) : lt (qphiFrac x) (ofInt 1) := by
  have h := (qphiFloor_spec x).2
  have h1 := add_lt_add_right h (neg (ofInt (qphiFloor x)))
  have h2 : eqv (add (ofInt (qphiFloor x + 1)) (neg (ofInt (qphiFloor x)))) (ofInt 1) := by
    simp [eqv, add, neg, ofInt]; omega
  exact (lt_congr (eqv_refl _) h2).mp h1

/-- `qphiFrac` respects `QPhi.eqv`. -/
theorem qphiFrac_congr {x y : QPhi} (h : eqv x y) : eqv (qphiFrac x) (qphiFrac y) := by
  simp only [qphiFrac, qphiFloor_congr h]
  exact sub_congr h (eqv_refl _)

/-- Adding an integer preserves `qphiFrac`. -/
theorem qphiFrac_add_ofInt (x : QPhi) (n : Int) : eqv (qphiFrac (add x (ofInt n))) (qphiFrac x) := by
  simp only [qphiFrac, qphiFloor_add_ofInt]
  simp only [eqv, sub, add, neg, ofInt, Int.natCast_mul]
  exact And.intro (by grind) (by grind)

/-- Adding integer multiples preserves `qphiFrac`: `qphiFrac (x + y) = qphiFrac (qphiFrac x + qphiFrac y)`. -/
theorem qphiFrac_add_eqv (x y : QPhi) :
    eqv (qphiFrac (add x y)) (qphiFrac (add (qphiFrac x) (qphiFrac y))) := by
  have hdecomp : eqv (add x y) (add (add (qphiFrac x) (qphiFrac y)) (ofInt (qphiFloor x + qphiFloor y))) := by
    simp only [qphiFrac, eqv, sub, add, neg, ofInt, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  exact eqv_trans (qphiFrac_congr hdecomp) (qphiFrac_add_ofInt _ _)

/-- Irrational elements (`x.v != 0`) have strictly positive fractional part. -/
theorem qphiFrac_pos_of_irrational (x : QPhi) (hv : Ne x.v 0) : lt (ofInt 0) (qphiFrac x) := by
  cases qphiFrac_nonneg x with
  | inl hpos => exact hpos
  | inr heq =>
    exfalso
    have hx : eqv x (ofInt (qphiFloor x)) := by
      have h1 : eqv x (add (qphiFrac x) (ofInt (qphiFloor x))) := by
        simp only [qphiFrac, eqv, sub, add, neg, ofInt, Int.natCast_mul]
        exact And.intro (by grind) (by grind)
      exact eqv_trans h1 (eqv_trans (add_congr (eqv_symm heq) (eqv_refl _)) (zero_add _))
    exact irrational_ne_ofInt x hv (qphiFloor x) hx

/-- Elements already in `[0, 1)` equal their own fractional part. -/
theorem qphiFrac_eq_self {x : QPhi} (h0 : le (ofInt 0) x) (h1 : lt x (ofInt 1)) :
    eqv (qphiFrac x) x := by
  have hf : qphiFloor x = 0 := (qphiFloor_unique h0 h1).symm
  simp only [qphiFrac, hf]
  have hz : eqv (neg (ofInt 0)) (ofInt 0) := by decide
  exact eqv_trans (add_congr (eqv_refl x) hz) (add_zero x)

/-- No-wrap addition law for `qphiFloor` and `qphiFrac`. -/
theorem qphiFrac_add_no_wrap {x y : QPhi} (h : lt (add (qphiFrac x) (qphiFrac y)) (ofInt 1)) :
    qphiFloor (add x y) = qphiFloor x + qphiFloor y /\
    eqv (qphiFrac (add x y)) (add (qphiFrac x) (qphiFrac y)) := by
  have hdecomp : eqv (add x y) (add (add (qphiFrac x) (qphiFrac y)) (ofInt (qphiFloor x + qphiFloor y))) := by
    simp only [qphiFrac, eqv, sub, add, neg, ofInt, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  have hnn : le (ofInt 0) (add (qphiFrac x) (qphiFrac y)) :=
    (le_congr (add_zero _) (eqv_refl _)).mp (add_le_add (qphiFrac_nonneg x) (qphiFrac_nonneg y))
  have hfl0 : qphiFloor (add (qphiFrac x) (qphiFrac y)) = 0 :=
    (qphiFloor_unique hnn h).symm
  have hfl : qphiFloor (add x y) = qphiFloor x + qphiFloor y := by
    rw [qphiFloor_congr hdecomp, qphiFloor_add_ofInt, hfl0]; omega
  exact And.intro hfl (eqv_trans (qphiFrac_add_eqv x y) (qphiFrac_eq_self hnn h))

/-- Wrap-around addition law for `qphiFloor` and `qphiFrac`. -/
theorem qphiFrac_add_wrap {x y : QPhi} (h : le (ofInt 1) (add (qphiFrac x) (qphiFrac y))) :
    qphiFloor (add x y) = qphiFloor x + qphiFloor y + 1 /\
    eqv (qphiFrac (add x y)) (sub (add (qphiFrac x) (qphiFrac y)) (ofInt 1)) := by
  have hdecomp : eqv (add x y) (add (add (qphiFrac x) (qphiFrac y)) (ofInt (qphiFloor x + qphiFloor y))) := by
    simp only [qphiFrac, eqv, sub, add, neg, ofInt, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  have hlt2 : lt (add (qphiFrac x) (qphiFrac y)) (ofInt 2) :=
    (lt_congr (eqv_refl _) (eqv_symm (ofInt_add 1 1))).mp (add_lt_add (qphiFrac_lt_one x) (qphiFrac_lt_one y))
  have hfl1 : qphiFloor (add (qphiFrac x) (qphiFrac y)) = 1 :=
    (qphiFloor_unique h hlt2).symm
  have hfl : qphiFloor (add x y) = qphiFloor x + qphiFloor y + 1 := by
    rw [qphiFloor_congr hdecomp, qphiFloor_add_ofInt, hfl1]; omega
  have hfr : eqv (qphiFrac (add (qphiFrac x) (qphiFrac y))) (sub (add (qphiFrac x) (qphiFrac y)) (ofInt 1)) := by
    change eqv (sub (add (qphiFrac x) (qphiFrac y)) (ofInt (qphiFloor (add (qphiFrac x) (qphiFrac y))))) _
    rw [hfl1]; exact eqv_refl _
  exact And.intro hfl (eqv_trans (qphiFrac_add_eqv x y) hfr)

/-- Fractional part of `-x` when `qphiFrac x > 0` is `1 - qphiFrac x`. -/
theorem qphiFrac_neg_of_pos {x : QPhi} (hpos : lt (ofInt 0) (qphiFrac x)) :
    qphiFloor (neg x) = -qphiFloor x - 1 /\ eqv (qphiFrac (neg x)) (sub (ofInt 1) (qphiFrac x)) := by
  have hx := qphiFloor_spec x
  have hlt : lt (ofInt (qphiFloor x)) x := by
    rw [lt_iff_sub_pos]; exact hpos
  have h1 : le (ofInt (-qphiFloor x - 1)) (neg x) := by
    have ha := neg_lt_neg_iff.mpr hx.2
    have hb : eqv (neg (ofInt (qphiFloor x + 1))) (ofInt (-qphiFloor x - 1)) := by
      simp [eqv, neg, ofInt]; omega
    exact le_of_lt ((lt_congr hb (eqv_refl _)).mp ha)
  have h2 : lt (neg x) (ofInt (-qphiFloor x - 1 + 1)) := by
    have ha := neg_lt_neg_iff.mpr hlt
    have hb : eqv (neg (ofInt (qphiFloor x))) (ofInt (-qphiFloor x - 1 + 1)) := by
      simp [eqv, neg, ofInt]
    exact (lt_congr (eqv_refl _) hb).mp ha
  have hfl : qphiFloor (neg x) = -qphiFloor x - 1 := (qphiFloor_unique h1 h2).symm
  refine And.intro hfl ?_
  unfold qphiFrac
  rw [hfl]
  simp only [eqv, sub, add, neg, ofInt, Int.natCast_mul]
  exact And.intro (by grind) (by grind)

/-- Complementary floor identity: if `x + y = M` (`M : Int`) and `qphiFrac x > 0`,
then `qphiFloor x + qphiFloor y = M - 1`. -/
theorem qphiFloor_add_compl_of_pos {x y : QPhi} {M : Int}
    (hsum : eqv (add x y) (ofInt M)) (hx : lt (ofInt 0) (qphiFrac x)) :
    qphiFloor x + qphiFloor y = M - 1 := by
  have hy_eq : eqv y (add (ofInt M) (neg x)) := by
    have h1 := add_congr hsum (eqv_refl (neg x))
    have h2 : eqv (add (add x y) (neg x)) y := by
      simp only [eqv, add, neg, Int.natCast_mul]; exact And.intro (by grind) (by grind)
    exact eqv_trans (eqv_symm h2) h1
  have hfl_y : qphiFloor y = M + qphiFloor (neg x) := by
    rw [qphiFloor_congr hy_eq, qphiFloor_congr (add_comm (ofInt M) (neg x)), qphiFloor_add_ofInt]
    omega
  rw [hfl_y, (qphiFrac_neg_of_pos hx).1]
  omega

/-- Archimedean property in `QPhi`: for any `eps > 0` and integer `M`, some `q : Nat` satisfies `M < q * eps`. -/
theorem archimedean (eps : QPhi) (heps : lt (ofInt 0) eps) (M : Int) :
    Exists fun q : Nat => lt (ofInt M) (scaleNat q eps) := by
  have hne : Not (eqv eps (ofInt 0)) := fun h => lt_irrefl _ ((lt_congr (eqv_refl _) h).mp heps)
  let invEps := inv eps hne
  have hinv_pos : lt (ofInt 0) invEps := by
    rcases lt_trichotomy (ofInt 0) invEps with hpos | heq | hneg
    . exact hpos
    . exfalso
      have h1 : eqv (ofInt 1) (ofInt 0) :=
        eqv_trans (eqv_symm (mul_inv_eqv_one eps hne))
          (eqv_trans (mul_congr (eqv_refl eps) (eqv_symm heq)) (mul_zero eps))
      have : (1 : Int) = 0 := (ofInt_eqv_iff 1 0).mp h1
      omega
    . exfalso
      have hneg_pos : lt (ofInt 0) (neg invEps) := by
        have := neg_lt_neg_iff.mpr hneg
        exact (lt_congr (by decide : eqv (neg (ofInt 0)) (ofInt 0)) (eqv_refl _)).mp this
      have hprod_pos : lt (ofInt 0) (mul eps (neg invEps)) := mul_pos heps hneg_pos
      have hprod_eq : eqv (mul eps (neg invEps)) (ofInt (-1)) :=
        eqv_trans (mul_neg eps invEps) (eqv_trans (neg_congr (mul_inv_eqv_one eps hne)) (eqv_symm (ofInt_neg 1)))
      have : (0 : Int) < -1 := (ofInt_lt_iff 0 (-1)).mp ((lt_congr (eqv_refl _) hprod_eq).mp hprod_pos)
      omega
  let B : Int := if M < 0 then 0 else M
  have hB_ge : M <= B := by simp only [B]; by_cases h : M < 0 <;> simp [h] <;> omega
  have hB_nn : 0 <= B := by simp only [B]; by_cases h : M < 0 <;> simp [h] <;> omega
  let prod := mul (ofInt B) invEps
  have hprod_nn : le (ofInt 0) prod := by
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hinv_pos) ((ofInt_le_iff 0 B).mpr hB_nn)
    exact (le_congr (eqv_trans (mul_comm _ _) (mul_zero invEps)) (eqv_refl _)).mp h1
  have hfl_nn : 0 <= qphiFloor prod := (ofInt_le_iff_le_qphiFloor 0 prod).mp hprod_nn
  let q : Nat := (qphiFloor prod).toNat + 1
  have hq_gt : qphiFloor prod + 1 <= (q : Int) := by omega
  have hlt_q : lt prod (ofNat q) :=
    lt_of_lt_of_le (qphiFloor_spec prod).2 ((ofInt_le_iff _ _).mpr hq_gt)
  have hmul := mul_lt_mul_of_pos_right heps hlt_q
  have hlhs : eqv (mul prod eps) (ofInt B) :=
    eqv_trans (mul_assoc (ofInt B) invEps eps)
      (eqv_trans (mul_congr (eqv_refl _) (eqv_trans (mul_comm invEps eps) (mul_inv_eqv_one eps hne)))
        (mul_one _))
  have hB_lt : lt (ofInt B) (scaleNat q eps) :=
    (lt_congr hlhs (eqv_symm (scaleNat_eqv_mul q eps))).mp hmul
  exact Exists.intro q (lt_of_le_of_lt ((ofInt_le_iff M B).mpr hB_ge) hB_lt)

end QPhi

/-! ## Section 2: Fibonacci Numbers, Lucas Numbers, and Exact Z[phi] Binet Identities (Lemma 15) -/

/-- The Fibonacci sequence `F_0 = 0, F_1 = 1, F_2 = 1, F_{n+2} = F_{n+1} + F_n`. -/
def fib : Nat -> Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- The Lucas sequence `L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n`. -/
def lucas : Nat -> Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- `F_n > 0` for all `n >= 1`. -/
theorem fib_pos : forall n, 1 <= n -> 0 < fib n
  | 0, h => by omega
  | 1, _ => by simp [fib]
  | n + 2, _ => by
    simp only [fib]
    have h1 := fib_pos (n + 1) (by omega)
    omega

/-- Monotonicity of `fib`. -/
theorem fib_mono {m n : Nat} (h : m <= n) : fib m <= fib n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    cases k with
    | zero => simp [fib] at ih |-; omega
    | succ k' => simp only [fib] at |-; omega

/-- Strict growth bound `n < F_{n + 2}` for all `n`. -/
theorem lt_fib_add_two : forall n, n < fib (n + 2)
  | 0 => by simp [fib]
  | 1 => by simp [fib]
  | n + 2 => by
    have h1 := lt_fib_add_two (n + 1)
    have h2 := fib_pos (n + 2) (by omega)
    simp only [fib] at h1 |-
    omega

/-- Fibonacci parity characterization: `F_n` is even iff `3 | n`. -/
theorem fib_even_iff_mod_three (n : Nat) : fib n % 2 = 0 <-> n % 3 = 0 := by
  suffices h : forall k, (fib k % 2 = 0 <-> k % 3 = 0) /\ (fib (k + 1) % 2 = 0 <-> (k + 1) % 3 = 0) by
    exact (h n).1
  intro k
  induction k with
  | zero => simp [fib]
  | succ k ih =>
    refine And.intro ih.2 ?_
    show (fib (k + 1) + fib k) % 2 = 0 <-> (k + 2) % 3 = 0
    have h1 := ih.1
    have h2 := ih.2
    omega

/-- **Lemma 15 (Garg 2021, exact `Z[phi]` form):**
For all `n : Nat`, `F_n * phi = F_{n+1} - (-phi)^(-n)` in `QPhi`. -/
theorem fib_mul_phi_eq : forall n,
    QPhi.eqv (QPhi.mul (QPhi.ofNat (fib n)) QPhi.phi)
      (QPhi.sub (QPhi.ofNat (fib (n + 1))) (QPhi.negPhiInvPow n))
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih1 := fib_mul_phi_eq (n + 1)
    have ih0 := fib_mul_phi_eq n
    have hfib : QPhi.eqv (QPhi.ofNat (fib (n + 2)))
        (QPhi.add (QPhi.ofNat (fib (n + 1))) (QPhi.ofNat (fib n))) := by
      simp only [fib, QPhi.ofNat, Int.natCast_add]; exact QPhi.ofInt_add _ _
    have hfib3 : QPhi.eqv (QPhi.ofNat (fib (n + 3)))
        (QPhi.add (QPhi.ofNat (fib (n + 2))) (QPhi.ofNat (fib (n + 1)))) := by
      simp only [fib, QPhi.ofNat, Int.natCast_add]; exact QPhi.ofInt_add _ _
    have hstep1 := QPhi.eqv_trans (QPhi.mul_congr hfib (QPhi.eqv_refl QPhi.phi))
      (QPhi.eqv_trans (QPhi.right_distrib _ _ QPhi.phi) (QPhi.add_congr ih1 ih0))
    have hrearr : QPhi.eqv
        (QPhi.add (QPhi.sub (QPhi.ofNat (fib (n + 2))) (QPhi.negPhiInvPow (n + 1)))
          (QPhi.sub (QPhi.ofNat (fib (n + 1))) (QPhi.negPhiInvPow n)))
        (QPhi.sub (QPhi.add (QPhi.ofNat (fib (n + 2))) (QPhi.ofNat (fib (n + 1))))
          (QPhi.add (QPhi.negPhiInvPow (n + 1)) (QPhi.negPhiInvPow n))) := by
      simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact QPhi.eqv_trans hstep1
      (QPhi.eqv_trans hrearr
        (QPhi.sub_congr (QPhi.eqv_symm hfib3) (QPhi.eqv_symm (QPhi.negPhiInvPow_add_two n))))

/-- Exact Binet identity for Fibonacci numbers in `QPhi`: `F_n * sqrt(5) = phi^n - (-phi)^(-n)`. -/
theorem fib_mul_sqrt5_eq : forall n,
    QPhi.eqv (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5)
      (QPhi.sub (QPhi.phiPow n) (QPhi.negPhiInvPow n))
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih1 := fib_mul_sqrt5_eq (n + 1)
    have ih0 := fib_mul_sqrt5_eq n
    have hfib : QPhi.eqv (QPhi.ofNat (fib (n + 2)))
        (QPhi.add (QPhi.ofNat (fib (n + 1))) (QPhi.ofNat (fib n))) := by
      simp only [fib, QPhi.ofNat, Int.natCast_add]; exact QPhi.ofInt_add _ _
    have hstep1 := QPhi.eqv_trans (QPhi.mul_congr hfib (QPhi.eqv_refl QPhi.sqrt5))
      (QPhi.eqv_trans (QPhi.right_distrib _ _ QPhi.sqrt5) (QPhi.add_congr ih1 ih0))
    have hrearr : QPhi.eqv
        (QPhi.add (QPhi.sub (QPhi.phiPow (n + 1)) (QPhi.negPhiInvPow (n + 1)))
          (QPhi.sub (QPhi.phiPow n) (QPhi.negPhiInvPow n)))
        (QPhi.sub (QPhi.add (QPhi.phiPow (n + 1)) (QPhi.phiPow n))
          (QPhi.add (QPhi.negPhiInvPow (n + 1)) (QPhi.negPhiInvPow n))) := by
      simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact QPhi.eqv_trans hstep1
      (QPhi.eqv_trans hrearr
        (QPhi.sub_congr (QPhi.eqv_symm (QPhi.phiPow_add_two n))
          (QPhi.eqv_symm (QPhi.negPhiInvPow_add_two n))))

/-- Exact Binet identity for Lucas numbers in `QPhi`: `L_n = phi^n + (-phi)^(-n)`. -/
theorem lucas_eq : forall n,
    QPhi.eqv (QPhi.ofNat (lucas n)) (QPhi.add (QPhi.phiPow n) (QPhi.negPhiInvPow n))
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih1 := lucas_eq (n + 1)
    have ih0 := lucas_eq n
    have hluc : QPhi.eqv (QPhi.ofNat (lucas (n + 2)))
        (QPhi.add (QPhi.ofNat (lucas (n + 1))) (QPhi.ofNat (lucas n))) := by
      simp only [lucas, QPhi.ofNat, Int.natCast_add]; exact QPhi.ofInt_add _ _
    have hrearr : QPhi.eqv
        (QPhi.add (QPhi.add (QPhi.phiPow (n + 1)) (QPhi.negPhiInvPow (n + 1)))
          (QPhi.add (QPhi.phiPow n) (QPhi.negPhiInvPow n)))
        (QPhi.add (QPhi.add (QPhi.phiPow (n + 1)) (QPhi.phiPow n))
          (QPhi.add (QPhi.negPhiInvPow (n + 1)) (QPhi.negPhiInvPow n))) := by
      simp only [QPhi.eqv, QPhi.add, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact QPhi.eqv_trans hluc
      (QPhi.eqv_trans (QPhi.add_congr ih1 ih0)
        (QPhi.eqv_trans hrearr
          (QPhi.add_congr (QPhi.eqv_symm (QPhi.phiPow_add_two n))
            (QPhi.eqv_symm (QPhi.negPhiInvPow_add_two n)))))

/-- Exact half-Lucas identity: `(F_n * sqrt(5)) / 2 = L_n / 2 - (-phi)^(-n)`. -/
theorem fib_mul_sqrt5_div2_eq_lucas (n : Nat) :
    QPhi.eqv (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5))
      (QPhi.sub (QPhi.div2 (QPhi.ofNat (lucas n))) (QPhi.negPhiInvPow n)) := by
  have h1 := QPhi.div2_congr (fib_mul_sqrt5_eq n)
  have h2 := QPhi.sub_congr (QPhi.div2_congr (lucas_eq n)) (QPhi.eqv_refl (QPhi.negPhiInvPow n))
  have halg : QPhi.eqv (QPhi.div2 (QPhi.sub (QPhi.phiPow n) (QPhi.negPhiInvPow n)))
      (QPhi.sub (QPhi.div2 (QPhi.add (QPhi.phiPow n) (QPhi.negPhiInvPow n))) (QPhi.negPhiInvPow n)) := by
    simp only [QPhi.eqv, QPhi.div2, QPhi.sub, QPhi.add, QPhi.neg, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  exact QPhi.eqv_trans h1 (QPhi.eqv_trans halg (QPhi.eqv_symm h2))

/-- Exact identity relating `phi^n / 2` to `F_n * sqrt(5) / 2`:
`phi^n / 2 = (F_n * sqrt(5)) / 2 + (-phi)^(-n) / 2`. -/
theorem phiPow_div2_eq_fib_mul_sqrt5_div2 (n : Nat) :
    QPhi.eqv (QPhi.div2 (QPhi.phiPow n))
      (QPhi.add (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5))
        (QPhi.div2 (QPhi.negPhiInvPow n))) := by
  have h1 := QPhi.add_congr (QPhi.div2_congr (fib_mul_sqrt5_eq n))
    (QPhi.eqv_refl (QPhi.div2 (QPhi.negPhiInvPow n)))
  have halg : QPhi.eqv (QPhi.div2 (QPhi.phiPow n))
      (QPhi.add (QPhi.div2 (QPhi.sub (QPhi.phiPow n) (QPhi.negPhiInvPow n)))
        (QPhi.div2 (QPhi.negPhiInvPow n))) := by
    simp only [QPhi.eqv, QPhi.div2, QPhi.sub, QPhi.add, QPhi.neg, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  exact QPhi.eqv_trans halg (QPhi.eqv_symm h1)

/-- Exact identity `(F_n * sqrt(5)) / 2 = F_n * phi - F_n / 2`. -/
theorem fib_mul_sqrt5_div2_eq_phi_sub_half (n : Nat) :
    QPhi.eqv (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5))
      (QPhi.sub (QPhi.mul (QPhi.ofNat (fib n)) QPhi.phi) (QPhi.div2 (QPhi.ofNat (fib n)))) := by
  have h1 : QPhi.eqv (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5))
      (QPhi.mul (QPhi.ofNat (fib n)) (QPhi.div2 QPhi.sqrt5)) := by
    simp only [QPhi.eqv, QPhi.div2, QPhi.mul, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  have h2 := QPhi.mul_congr (QPhi.eqv_refl (QPhi.ofNat (fib n))) QPhi.sqrt5_div2_eqv_phi_sub_half
  have h3 := QPhi.mul_sub (QPhi.ofNat (fib n)) QPhi.phi (QPhi.ofRat 1 2 (by omega))
  have h4 := QPhi.sub_congr (QPhi.eqv_refl (QPhi.mul (QPhi.ofNat (fib n)) QPhi.phi))
    (QPhi.eqv_symm (QPhi.div2_eqv_mul_half (QPhi.ofNat (fib n))))
  exact QPhi.eqv_trans h1 (QPhi.eqv_trans h2 (QPhi.eqv_trans h3 h4))

/-- Exact fractional part of `F_{2k} * phi` (`k >= 1`): `{F_{2k} * phi} = 1 - phi^(-2k)`. -/
theorem fib_mul_phi_frac_even {k : Nat} (hk : 1 <= k) :
    QPhi.eqv (QPhi.qphiFrac (QPhi.scaleNat (fib (2 * k)) QPhi.phi))
      (QPhi.sub (QPhi.ofInt 1) (QPhi.phiInvPow (2 * k))) := by
  have h1 := QPhi.eqv_trans (QPhi.scaleNat_eqv_mul (fib (2 * k)) QPhi.phi)
    (QPhi.eqv_trans (fib_mul_phi_eq (2 * k))
      (QPhi.sub_congr (QPhi.eqv_refl _) (QPhi.negPhiInvPow_even k)))
  have hrew : QPhi.eqv (QPhi.sub (QPhi.ofNat (fib (2 * k + 1))) (QPhi.phiInvPow (2 * k)))
      (QPhi.add (QPhi.sub (QPhi.ofInt 1) (QPhi.phiInvPow (2 * k)))
        (QPhi.ofInt (((fib (2 * k + 1) : Nat) : Int) - 1))) := by
    simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  have hlt1 : QPhi.lt (QPhi.phiInvPow (2 * k)) (QPhi.ofInt 1) := QPhi.phiInvPow_lt_one (by omega)
  have hpos : QPhi.lt (QPhi.ofInt 0) (QPhi.phiInvPow (2 * k)) := QPhi.phiInvPow_pos (2 * k)
  have hu0 : QPhi.le (QPhi.ofInt 0) (QPhi.sub (QPhi.ofInt 1) (QPhi.phiInvPow (2 * k))) :=
    QPhi.le_of_lt ((QPhi.lt_iff_sub_pos _ _).mp hlt1)
  have hu1 : QPhi.lt (QPhi.sub (QPhi.ofInt 1) (QPhi.phiInvPow (2 * k))) (QPhi.ofInt 1) := by
    have hsub := QPhi.add_lt_add_left (QPhi.neg_lt_neg_iff.mpr hpos) (QPhi.ofInt 1)
    have hrhs : QPhi.eqv (QPhi.add (QPhi.ofInt 1) (QPhi.neg (QPhi.ofInt 0))) (QPhi.ofInt 1) := by decide
    exact (QPhi.lt_congr (QPhi.eqv_refl _) hrhs).mp hsub
  exact QPhi.eqv_trans (QPhi.qphiFrac_congr (QPhi.eqv_trans h1 hrew))
    (QPhi.eqv_trans (QPhi.qphiFrac_add_ofInt _ _) (QPhi.qphiFrac_eq_self hu0 hu1))

/-- Exact fractional part of `F_{2k+1} * phi`: `{F_{2k+1} * phi} = phi^(-(2k+1))`. -/
theorem fib_mul_phi_frac_odd (k : Nat) :
    QPhi.eqv (QPhi.qphiFrac (QPhi.scaleNat (fib (2 * k + 1)) QPhi.phi))
      (QPhi.phiInvPow (2 * k + 1)) := by
  have h1 := QPhi.eqv_trans (QPhi.scaleNat_eqv_mul (fib (2 * k + 1)) QPhi.phi)
    (QPhi.eqv_trans (fib_mul_phi_eq (2 * k + 1))
      (QPhi.sub_congr (QPhi.eqv_refl _) (QPhi.negPhiInvPow_odd k)))
  have hrew : QPhi.eqv
      (QPhi.sub (QPhi.ofNat (fib (2 * k + 2))) (QPhi.neg (QPhi.phiInvPow (2 * k + 1))))
      (QPhi.add (QPhi.phiInvPow (2 * k + 1)) (QPhi.ofInt (((fib (2 * k + 2) : Nat) : Int)))) := by
    simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  have hu0 := QPhi.le_of_lt (QPhi.phiInvPow_pos (2 * k + 1))
  have hu1 := QPhi.phiInvPow_lt_one (n := 2 * k + 1) (by omega)
  exact QPhi.eqv_trans (QPhi.qphiFrac_congr (QPhi.eqv_trans h1 hrew))
    (QPhi.eqv_trans (QPhi.qphiFrac_add_ofInt _ _) (QPhi.qphiFrac_eq_self hu0 hu1))

/-! ## Section 3: Non-Uniform Fibonacci Morphism, Beatty Complementarity, and Inline Fact 14 -/

/-- The non-uniform Fibonacci morphism `phi(0) = 01, phi(1) = 0`, where `false = 0, true = 1`. -/
def fibMorph : Bool -> List Bool
  | false => [false, true]
  | true => [false]

/-- Extend `fibMorph` homomorphically to finite binary words. -/
def fibApplyWord (u : List Bool) : List Bool := u.flatMap fibMorph

/-- `fibApplyWord` preserves concatenation. -/
theorem fibApplyWord_append (u v : List Bool) :
    fibApplyWord (u ++ v) = fibApplyWord u ++ fibApplyWord v := List.flatMap_append

/-- Iterated finite Fibonacci words `phi^n(0)`: `fibIter 0 = [0]`, `fibIter 1 = [0, 1]`, etc. -/
def fibIter : Nat -> List Bool
  | 0 => [false]
  | n + 1 => fibApplyWord (fibIter n)

/-- Concatenation recurrence `fibIter (n + 2) = fibIter (n + 1) ++ fibIter n`. -/
theorem fibIter_add_two : forall n, fibIter (n + 2) = fibIter (n + 1) ++ fibIter n
  | 0 => rfl
  | n + 1 => by
    show fibApplyWord (fibIter (n + 2)) = fibApplyWord (fibIter (n + 1)) ++ fibApplyWord (fibIter n)
    rw [fibIter_add_two n, fibApplyWord_append]

/-- Length of `fibIter n` equals `F_{n + 2}`. -/
theorem fibIter_length : forall n, (fibIter n).length = fib (n + 2)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [fibIter_add_two n, List.length_append, fibIter_length (n + 1), fibIter_length n]
    rfl

/-- `fibIter n` is a prefix of `fibIter (n + 1)`. -/
theorem fibIter_prefix_succ : forall n i (hi : i < (fibIter n).length),
    (fibIter (n + 1))[i]'(by
      rw [fibIter_length] at hi |-
      have := fib_mono (m := n + 2) (n := n + 1 + 2) (by omega)
      omega) = (fibIter n)[i]'hi
  | 0, i, hi => by
    have hi0 : i = 0 := by simp [fibIter] at hi; omega
    subst hi0; rfl
  | n + 1, i, hi => by
    have hsplit : fibIter (n + 2) = fibIter (n + 1) ++ fibIter n := fibIter_add_two n
    simp only [hsplit, List.getElem_append_left hi]

/-- Prefix stability of `fibIter` for all `m <= n`. -/
theorem fibIter_prefix_le {m n : Nat} (hmn : m <= n) (i : Nat) (hi : i < (fibIter m).length) :
    (fibIter n)[i]'(by
      rw [fibIter_length] at hi |-
      have := fib_mono (m := m + 2) (n := n + 2) (by omega)
      omega) = (fibIter m)[i]'hi := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    have hik : i < (fibIter k).length := by
      rw [fibIter_length] at hi |-
      have := fib_mono (m := m + 2) (n := k + 2) (Nat.add_le_add_right hmk 2)
      omega
    have hstep := fibIter_prefix_succ k i hik
    rw [ih] at hstep
    exact hstep

/-- The infinite Fibonacci word `f = phi^omega(0)` (`false` = digit `0`, `true` = digit `1`). -/
def fibWord (i : Nat) : Bool :=
  (fibIter i)[i]'(by rw [fibIter_length]; exact lt_fib_add_two i)

/-- Numeric digit `0` or `1` of the Fibonacci word at index `i`. -/
def fibWordDigit (i : Nat) : Nat := if fibWord i then 1 else 0

/-- Reading `fibWord` at any index `i < (fibIter n).length` matches `(fibIter n)[i]`. -/
theorem fibWord_eq_fibIter (n i : Nat) (hi : i < (fibIter n).length) :
    fibWord i = (fibIter n)[i]'hi := by
  unfold fibWord
  by_cases hle : i <= n
  . exact (fibIter_prefix_le hle i (by rw [fibIter_length]; exact lt_fib_add_two i)).symm
  . exact fibIter_prefix_le (by omega : n <= i) i hi

/-- Lower Beatty sequence `A_k = floor(k * phi)` for `k : Nat`. -/
def beattyA (k : Nat) : Nat := (QPhi.qphiFloor (QPhi.scaleNat k QPhi.phi)).toNat

/-- Upper Beatty sequence `B_k = floor(k * phi^2)` for `k : Nat`. -/
def beattyB (k : Nat) : Nat := (QPhi.qphiFloor (QPhi.scaleNat k (QPhi.mul QPhi.phi QPhi.phi))).toNat

-- Helper: `qphiFloor (k * phi) >= 0`.
private theorem qphiFloor_scaleNat_phi_nonneg (k : Nat) :
    0 <= QPhi.qphiFloor (QPhi.scaleNat k QPhi.phi) := by
  rw [<- QPhi.ofInt_le_iff_le_qphiFloor]
  have h1 := QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt QPhi.phi_pos)
    ((QPhi.ofInt_le_iff 0 ((k : Int))).mpr (by omega))
  have h0 : QPhi.eqv (QPhi.mul (QPhi.ofInt 0) QPhi.phi) (QPhi.ofInt 0) :=
    QPhi.eqv_trans (QPhi.mul_comm _ _) (QPhi.mul_zero QPhi.phi)
  exact (QPhi.le_congr h0 (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul k QPhi.phi))).mp h1

-- Helper: `((beattyA k : Nat) : Int) = qphiFloor (k * phi)`.
private theorem ofNat_beattyA (k : Nat) :
    ((beattyA k : Nat) : Int) = QPhi.qphiFloor (QPhi.scaleNat k QPhi.phi) := by
  have h := qphiFloor_scaleNat_phi_nonneg k
  simp only [beattyA]
  omega

/-- Exact Beatty relation `B_k = A_k + k` (from `phi^2 = phi + 1`). -/
theorem beattyB_eq_add (k : Nat) : beattyB k = beattyA k + k := by
  have heq : QPhi.eqv (QPhi.scaleNat k (QPhi.mul QPhi.phi QPhi.phi))
      (QPhi.add (QPhi.scaleNat k QPhi.phi) (QPhi.ofInt ((k : Int)))) := by
    have h1 := QPhi.scaleNat_eqv_mul k (QPhi.mul QPhi.phi QPhi.phi)
    have h2 := QPhi.mul_congr (QPhi.eqv_refl (QPhi.ofNat k)) QPhi.phi_sq_eqv
    have h3 := QPhi.left_distrib (QPhi.ofNat k) QPhi.phi (QPhi.ofInt 1)
    have h4 := QPhi.add_congr (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul k QPhi.phi)) (QPhi.mul_one (QPhi.ofNat k))
    exact QPhi.eqv_trans h1 (QPhi.eqv_trans h2 (QPhi.eqv_trans h3 h4))
  have hfl : QPhi.qphiFloor (QPhi.scaleNat k (QPhi.mul QPhi.phi QPhi.phi)) =
      QPhi.qphiFloor (QPhi.scaleNat k QPhi.phi) + (k : Int) := by
    rw [QPhi.qphiFloor_congr heq, QPhi.qphiFloor_add_ofInt]
  have hnn := qphiFloor_scaleNat_phi_nonneg k
  simp only [beattyB, beattyA, hfl]
  omega

/-- Consecutive differences of `beattyA` satisfy `A_k + 1 <= A_{k+1} <= A_k + 2`. -/
theorem beattyA_step_bounds (k : Nat) :
    beattyA k + 1 <= beattyA (k + 1) /\ beattyA (k + 1) <= beattyA k + 2 := by
  have hadd : QPhi.eqv (QPhi.scaleNat (k + 1) QPhi.phi)
      (QPhi.add (QPhi.scaleNat k QPhi.phi) QPhi.phi) := by
    simp only [QPhi.eqv, QPhi.scaleNat, QPhi.scaleInt, QPhi.add, QPhi.phi, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  have hlo : QPhi.le (QPhi.add (QPhi.scaleNat k QPhi.phi) (QPhi.ofInt 1))
      (QPhi.scaleNat (k + 1) QPhi.phi) :=
    (QPhi.le_congr (QPhi.eqv_refl _) (QPhi.eqv_symm hadd)).mp
      (QPhi.add_le_add_left (QPhi.le_of_lt QPhi.phi_gt_one) _)
  have hhi : QPhi.le (QPhi.scaleNat (k + 1) QPhi.phi)
      (QPhi.add (QPhi.scaleNat k QPhi.phi) (QPhi.ofInt 2)) :=
    (QPhi.le_congr (QPhi.eqv_symm hadd) (QPhi.eqv_refl _)).mp
      (QPhi.add_le_add_left (QPhi.le_of_lt QPhi.phi_lt_two) _)
  have hf1 := QPhi.qphiFloor_mono hlo
  have hf2 := QPhi.qphiFloor_mono hhi
  rw [QPhi.qphiFloor_add_ofInt] at hf1 hf2
  have hA0 := ofNat_beattyA k
  have hA1 := ofNat_beattyA (k + 1)
  omega

/-- `beattyA` is strictly increasing. -/
theorem beattyA_strictMono {a b : Nat} (h : a < b) : beattyA a < beattyA b := by
  induction h with
  | refl =>
    show beattyA a < beattyA (a + 1)
    have := (beattyA_step_bounds a).1; omega
  | @step m _ ih =>
    show beattyA a < beattyA (m + 1)
    have := (beattyA_step_bounds m).1; omega

/-- `beattyB` is strictly increasing. -/
theorem beattyB_strictMono {a b : Nat} (h : a < b) : beattyB a < beattyB b := by
  rw [beattyB_eq_add a, beattyB_eq_add b]
  have := beattyA_strictMono h; omega

-- Beatty counting function for `A`: `cA(N) = floor((N + 1) * phiInv)`.
private def beattyCountA (N : Nat) : Nat :=
  (QPhi.qphiFloor (QPhi.scaleNat (N + 1) QPhi.phiInv)).toNat

-- Beatty counting function for `B`: `cB(N) = floor((N + 1) * phiInv^2)`.
private def beattyCountB (N : Nat) : Nat :=
  (QPhi.qphiFloor (QPhi.scaleNat (N + 1) (QPhi.mul QPhi.phiInv QPhi.phiInv))).toNat

-- Helper: `beattyCountA N + beattyCountB N = N`.
private theorem beattyCount_sum (N : Nat) : beattyCountA N + beattyCountB N = N := by
  have hsum : QPhi.eqv
      (QPhi.add (QPhi.scaleNat (N + 1) QPhi.phiInv)
        (QPhi.scaleNat (N + 1) (QPhi.mul QPhi.phiInv QPhi.phiInv)))
      (QPhi.ofInt (((N + 1 : Nat) : Int))) := by
    have h1 := QPhi.add_congr (QPhi.scaleNat_eqv_mul (N + 1) QPhi.phiInv)
      (QPhi.scaleNat_eqv_mul (N + 1) (QPhi.mul QPhi.phiInv QPhi.phiInv))
    have h2 := QPhi.eqv_symm (QPhi.left_distrib (QPhi.ofNat (N + 1)) QPhi.phiInv
      (QPhi.mul QPhi.phiInv QPhi.phiInv))
    have h3 := QPhi.mul_congr (QPhi.eqv_refl (QPhi.ofNat (N + 1))) QPhi.phiInv_add_phiInv_sq
    exact QPhi.eqv_trans h1 (QPhi.eqv_trans h2 (QPhi.eqv_trans h3 (QPhi.mul_one _)))
  have hirr : Ne (QPhi.scaleNat (N + 1) QPhi.phiInv).v 0 := by
    simp [QPhi.scaleNat, QPhi.scaleInt, QPhi.phiInv]; omega
  have hfl := QPhi.qphiFloor_add_compl_of_pos hsum (QPhi.qphiFrac_pos_of_irrational _ hirr)
  have hnnA : 0 <= QPhi.qphiFloor (QPhi.scaleNat (N + 1) QPhi.phiInv) := by
    rw [<- QPhi.ofInt_le_iff_le_qphiFloor]
    have h := QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt QPhi.phiInv_pos)
      ((QPhi.ofInt_le_iff 0 (((N + 1 : Nat) : Int))).mpr (by omega))
    have h0 : QPhi.eqv (QPhi.mul (QPhi.ofInt 0) QPhi.phiInv) (QPhi.ofInt 0) :=
      QPhi.eqv_trans (QPhi.mul_comm _ _) (QPhi.mul_zero _)
    exact (QPhi.le_congr h0 (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul (N + 1) QPhi.phiInv))).mp h
  have hnnB : 0 <= QPhi.qphiFloor (QPhi.scaleNat (N + 1) (QPhi.mul QPhi.phiInv QPhi.phiInv)) := by
    rw [<- QPhi.ofInt_le_iff_le_qphiFloor]
    have hpos : QPhi.lt (QPhi.ofInt 0) (QPhi.mul QPhi.phiInv QPhi.phiInv) :=
      QPhi.mul_pos QPhi.phiInv_pos QPhi.phiInv_pos
    have h := QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt hpos)
      ((QPhi.ofInt_le_iff 0 (((N + 1 : Nat) : Int))).mpr (by omega))
    have h0 : QPhi.eqv (QPhi.mul (QPhi.ofInt 0) (QPhi.mul QPhi.phiInv QPhi.phiInv)) (QPhi.ofInt 0) :=
      QPhi.eqv_trans (QPhi.mul_comm _ _) (QPhi.mul_zero _)
    exact (QPhi.le_congr h0 (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul (N + 1) _))).mp h
  simp only [beattyCountA, beattyCountB]
  omega

-- Helper: `beattyA k <= N <-> k <= beattyCountA N`.
private theorem beattyA_le_iff (k N : Nat) : beattyA k <= N <-> k <= beattyCountA N := by
  have hA := ofNat_beattyA k
  have hnnC : 0 <= QPhi.qphiFloor (QPhi.scaleNat (N + 1) QPhi.phiInv) := by
    rw [<- QPhi.ofInt_le_iff_le_qphiFloor]
    have h := QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt QPhi.phiInv_pos)
      ((QPhi.ofInt_le_iff 0 (((N + 1 : Nat) : Int))).mpr (by omega))
    have h0 : QPhi.eqv (QPhi.mul (QPhi.ofInt 0) QPhi.phiInv) (QPhi.ofInt 0) :=
      QPhi.eqv_trans (QPhi.mul_comm _ _) (QPhi.mul_zero _)
    exact (QPhi.le_congr h0 (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul (N + 1) QPhi.phiInv))).mp h
  have hC : ((beattyCountA N : Nat) : Int) = QPhi.qphiFloor (QPhi.scaleNat (N + 1) QPhi.phiInv) := by
    simp only [beattyCountA]; omega
  have hirr : Ne (QPhi.scaleNat (N + 1) QPhi.phiInv).v 0 := by
    simp [QPhi.scaleNat, QPhi.scaleInt, QPhi.phiInv]; omega
  have hstep1 : beattyA k <= N <-> QPhi.lt (QPhi.scaleNat k QPhi.phi) (QPhi.ofInt (((N + 1 : Nat) : Int))) := by
    rw [QPhi.lt_ofInt_iff_qphiFloor_lt, <- hA]; omega
  have hstep2 : QPhi.lt (QPhi.scaleNat k QPhi.phi) (QPhi.ofInt (((N + 1 : Nat) : Int))) <->
      QPhi.lt (QPhi.ofInt ((k : Int))) (QPhi.scaleNat (N + 1) QPhi.phiInv) := by
    constructor
    . intro hlt
      have hm := QPhi.mul_lt_mul_of_pos_right QPhi.phiInv_pos hlt
      have hl : QPhi.eqv (QPhi.mul (QPhi.scaleNat k QPhi.phi) QPhi.phiInv) (QPhi.ofInt ((k : Int))) :=
        QPhi.eqv_trans (QPhi.mul_congr (QPhi.scaleNat_eqv_mul k QPhi.phi) (QPhi.eqv_refl _))
          (QPhi.eqv_trans (QPhi.mul_assoc _ _ _)
            (QPhi.eqv_trans (QPhi.mul_congr (QPhi.eqv_refl _) QPhi.phi_mul_phiInv) (QPhi.mul_one _)))
      exact (QPhi.lt_congr hl (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul (N + 1) QPhi.phiInv))).mp hm
    . intro hlt
      have hm := QPhi.mul_lt_mul_of_pos_right QPhi.phi_pos hlt
      have hr : QPhi.eqv (QPhi.mul (QPhi.scaleNat (N + 1) QPhi.phiInv) QPhi.phi)
          (QPhi.ofInt (((N + 1 : Nat) : Int))) :=
        QPhi.eqv_trans (QPhi.mul_congr (QPhi.scaleNat_eqv_mul (N + 1) QPhi.phiInv) (QPhi.eqv_refl _))
          (QPhi.eqv_trans (QPhi.mul_assoc _ _ _)
            (QPhi.eqv_trans (QPhi.mul_congr (QPhi.eqv_refl _) (QPhi.eqv_trans (QPhi.mul_comm _ _) QPhi.phi_mul_phiInv))
              (QPhi.mul_one _)))
      exact (QPhi.lt_congr (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul k QPhi.phi)) hr).mp hm
  have hstep3 : QPhi.lt (QPhi.ofInt ((k : Int))) (QPhi.scaleNat (N + 1) QPhi.phiInv) <->
      k <= beattyCountA N := by
    constructor
    . intro hlt
      have hle := (QPhi.ofInt_le_iff_le_qphiFloor ((k : Int)) _).mp (QPhi.le_of_lt hlt)
      omega
    . intro hle
      have hle' := (QPhi.ofInt_le_iff_le_qphiFloor ((k : Int)) _).mpr (by rw [<- hC]; omega)
      cases hle' with
      | inl hlt => exact hlt
      | inr heq => exact absurd (QPhi.eqv_symm heq) (QPhi.irrational_ne_ofInt _ hirr _)
  exact Iff.trans hstep1 (Iff.trans hstep2 hstep3)

-- Helper: `beattyB k <= N <-> k <= beattyCountB N`.
private theorem beattyB_le_iff (k N : Nat) : beattyB k <= N <-> k <= beattyCountB N := by
  have hB : ((beattyB k : Nat) : Int) = QPhi.qphiFloor (QPhi.scaleNat k (QPhi.mul QPhi.phi QPhi.phi)) := by
    rw [beattyB_eq_add k]
    have heq : QPhi.eqv (QPhi.scaleNat k (QPhi.mul QPhi.phi QPhi.phi))
        (QPhi.add (QPhi.scaleNat k QPhi.phi) (QPhi.ofInt ((k : Int)))) := by
      have h1 := QPhi.scaleNat_eqv_mul k (QPhi.mul QPhi.phi QPhi.phi)
      have h2 := QPhi.mul_congr (QPhi.eqv_refl (QPhi.ofNat k)) QPhi.phi_sq_eqv
      have h3 := QPhi.left_distrib (QPhi.ofNat k) QPhi.phi (QPhi.ofInt 1)
      have h4 := QPhi.add_congr (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul k QPhi.phi)) (QPhi.mul_one (QPhi.ofNat k))
      exact QPhi.eqv_trans h1 (QPhi.eqv_trans h2 (QPhi.eqv_trans h3 h4))
    rw [QPhi.qphiFloor_congr heq, QPhi.qphiFloor_add_ofInt, <- ofNat_beattyA k]
    omega
  have hpos2 : QPhi.lt (QPhi.ofInt 0) (QPhi.mul QPhi.phiInv QPhi.phiInv) :=
    QPhi.mul_pos QPhi.phiInv_pos QPhi.phiInv_pos
  have hposPhi2 : QPhi.lt (QPhi.ofInt 0) (QPhi.mul QPhi.phi QPhi.phi) :=
    QPhi.mul_pos QPhi.phi_pos QPhi.phi_pos
  have hprod1 : QPhi.eqv (QPhi.mul (QPhi.mul QPhi.phi QPhi.phi) (QPhi.mul QPhi.phiInv QPhi.phiInv))
      (QPhi.ofInt 1) := by decide
  have hnnC : 0 <= QPhi.qphiFloor (QPhi.scaleNat (N + 1) (QPhi.mul QPhi.phiInv QPhi.phiInv)) := by
    rw [<- QPhi.ofInt_le_iff_le_qphiFloor]
    have h := QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt hpos2)
      ((QPhi.ofInt_le_iff 0 (((N + 1 : Nat) : Int))).mpr (by omega))
    have h0 : QPhi.eqv (QPhi.mul (QPhi.ofInt 0) (QPhi.mul QPhi.phiInv QPhi.phiInv)) (QPhi.ofInt 0) :=
      QPhi.eqv_trans (QPhi.mul_comm _ _) (QPhi.mul_zero _)
    exact (QPhi.le_congr h0 (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul (N + 1) _))).mp h
  have hC : ((beattyCountB N : Nat) : Int) =
      QPhi.qphiFloor (QPhi.scaleNat (N + 1) (QPhi.mul QPhi.phiInv QPhi.phiInv)) := by
    simp only [beattyCountB]; omega
  have hirr : Ne (QPhi.scaleNat (N + 1) (QPhi.mul QPhi.phiInv QPhi.phiInv)).v 0 := by
    simp [QPhi.scaleNat, QPhi.scaleInt, QPhi.mul, QPhi.phiInv]; omega
  have hstep1 : beattyB k <= N <->
      QPhi.lt (QPhi.scaleNat k (QPhi.mul QPhi.phi QPhi.phi)) (QPhi.ofInt (((N + 1 : Nat) : Int))) := by
    rw [QPhi.lt_ofInt_iff_qphiFloor_lt, <- hB]; omega
  have hstep2 : QPhi.lt (QPhi.scaleNat k (QPhi.mul QPhi.phi QPhi.phi)) (QPhi.ofInt (((N + 1 : Nat) : Int))) <->
      QPhi.lt (QPhi.ofInt ((k : Int))) (QPhi.scaleNat (N + 1) (QPhi.mul QPhi.phiInv QPhi.phiInv)) := by
    constructor
    . intro hlt
      have hm := QPhi.mul_lt_mul_of_pos_right hpos2 hlt
      have hl : QPhi.eqv (QPhi.mul (QPhi.scaleNat k (QPhi.mul QPhi.phi QPhi.phi)) (QPhi.mul QPhi.phiInv QPhi.phiInv))
          (QPhi.ofInt ((k : Int))) :=
        QPhi.eqv_trans (QPhi.mul_congr (QPhi.scaleNat_eqv_mul k _) (QPhi.eqv_refl _))
          (QPhi.eqv_trans (QPhi.mul_assoc _ _ _)
            (QPhi.eqv_trans (QPhi.mul_congr (QPhi.eqv_refl _) hprod1) (QPhi.mul_one _)))
      exact (QPhi.lt_congr hl (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul (N + 1) _))).mp hm
    . intro hlt
      have hm := QPhi.mul_lt_mul_of_pos_right hposPhi2 hlt
      have hr : QPhi.eqv (QPhi.mul (QPhi.scaleNat (N + 1) (QPhi.mul QPhi.phiInv QPhi.phiInv))
          (QPhi.mul QPhi.phi QPhi.phi)) (QPhi.ofInt (((N + 1 : Nat) : Int))) :=
        QPhi.eqv_trans (QPhi.mul_congr (QPhi.scaleNat_eqv_mul (N + 1) _) (QPhi.eqv_refl _))
          (QPhi.eqv_trans (QPhi.mul_assoc _ _ _)
            (QPhi.eqv_trans (QPhi.mul_congr (QPhi.eqv_refl _) (QPhi.eqv_trans (QPhi.mul_comm _ _) hprod1))
              (QPhi.mul_one _)))
      exact (QPhi.lt_congr (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul k _)) hr).mp hm
  have hstep3 : QPhi.lt (QPhi.ofInt ((k : Int)))
      (QPhi.scaleNat (N + 1) (QPhi.mul QPhi.phiInv QPhi.phiInv)) <-> k <= beattyCountB N := by
    constructor
    . intro hlt
      have hle := (QPhi.ofInt_le_iff_le_qphiFloor ((k : Int)) _).mp (QPhi.le_of_lt hlt)
      omega
    . intro hle
      have hle' := (QPhi.ofInt_le_iff_le_qphiFloor ((k : Int)) _).mpr (by rw [<- hC]; omega)
      cases hle' with
      | inl hlt => exact hlt
      | inr heq => exact absurd (QPhi.eqv_symm heq) (QPhi.irrational_ne_ofInt _ hirr _)
  exact Iff.trans hstep1 (Iff.trans hstep2 hstep3)

-- Helper: `beattyCountA` and `beattyCountB` are monotone.
private theorem beattyCountA_mono {m n : Nat} (h : m <= n) : beattyCountA m <= beattyCountA n := by
  have h1 : QPhi.le (QPhi.scaleNat (m + 1) QPhi.phiInv) (QPhi.scaleNat (n + 1) QPhi.phiInv) :=
    (QPhi.le_congr (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul _ _))
      (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul _ _))).mp
      (QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt QPhi.phiInv_pos)
        ((QPhi.ofInt_le_iff _ _).mpr (by omega)))
  have := QPhi.qphiFloor_mono h1
  simp only [beattyCountA]
  omega

private theorem beattyCountB_mono {m n : Nat} (h : m <= n) : beattyCountB m <= beattyCountB n := by
  have hpos : QPhi.lt (QPhi.ofInt 0) (QPhi.mul QPhi.phiInv QPhi.phiInv) :=
    QPhi.mul_pos QPhi.phiInv_pos QPhi.phiInv_pos
  have h1 : QPhi.le (QPhi.scaleNat (m + 1) (QPhi.mul QPhi.phiInv QPhi.phiInv))
      (QPhi.scaleNat (n + 1) (QPhi.mul QPhi.phiInv QPhi.phiInv)) :=
    (QPhi.le_congr (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul _ _))
      (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul _ _))).mp
      (QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt hpos)
        ((QPhi.ofInt_le_iff _ _).mpr (by omega)))
  have := QPhi.qphiFloor_mono h1
  simp only [beattyCountB]
  omega

/-- Pure-integer Beatty complementarity: `{A_k | k >= 1}` and `{B_k | k >= 1}` are disjoint
and partition the positive natural numbers. -/
theorem beatty_complementarity (N : Nat) (hN : 1 <= N) :
    ((Exists fun a => 1 <= a /\ beattyA a = N) \/ (Exists fun b => 1 <= b /\ beattyB b = N)) /\
    Not ((Exists fun a => 1 <= a /\ beattyA a = N) /\ (Exists fun b => 1 <= b /\ beattyB b = N)) := by
  have hsumN := beattyCount_sum N
  have hsumP := beattyCount_sum (N - 1)
  have hmonoA := beattyCountA_mono (m := N - 1) (n := N) (by omega)
  have hmonoB := beattyCountB_mono (m := N - 1) (n := N) (by omega)
  have hAiff : (Exists fun a => 1 <= a /\ beattyA a = N) <-> beattyCountA N = beattyCountA (N - 1) + 1 := by
    constructor
    . intro hex
      apply Exists.elim hex
      intro a ha
      have ha1 := ha.1; have haeq := ha.2
      have h1 : a <= beattyCountA N := (beattyA_le_iff a N).mp (by omega)
      have h2 : Not (a <= beattyCountA (N - 1)) := fun h => by
        have := (beattyA_le_iff a (N - 1)).mpr h; omega
      omega
    . intro hinc
      refine Exists.intro (beattyCountA N) (And.intro (by omega) ?_)
      have hle : beattyA (beattyCountA N) <= N := (beattyA_le_iff _ N).mpr (Nat.le_refl _)
      have hgt : Not (beattyA (beattyCountA N) <= N - 1) := fun h => by
        have := (beattyA_le_iff _ (N - 1)).mp h; omega
      omega
  have hBiff : (Exists fun b => 1 <= b /\ beattyB b = N) <-> beattyCountB N = beattyCountB (N - 1) + 1 := by
    constructor
    . intro hex
      apply Exists.elim hex
      intro b hb
      have hb1 := hb.1; have hbeq := hb.2
      have h1 : b <= beattyCountB N := (beattyB_le_iff b N).mp (by omega)
      have h2 : Not (b <= beattyCountB (N - 1)) := fun h => by
        have := (beattyB_le_iff b (N - 1)).mpr h; omega
      omega
    . intro hinc
      refine Exists.intro (beattyCountB N) (And.intro (by omega) ?_)
      have hle : beattyB (beattyCountB N) <= N := (beattyB_le_iff _ N).mpr (Nat.le_refl _)
      have hgt : Not (beattyB (beattyCountB N) <= N - 1) := fun h => by
        have := (beattyB_le_iff _ (N - 1)).mp h; omega
      omega
  rw [hAiff, hBiff]
  clear hAiff hBiff
  constructor
  . by_cases hA : beattyCountA N = beattyCountA (N - 1) + 1
    . exact Or.inl hA
    . exact Or.inr (by omega)
  . intro hboth; omega

/-- Membership of `n + 1` in `Range(beattyA)` is equivalent to `A_{n+2} - A_{n+1} = 2`. -/
theorem inBeattyA_iff_diff_two (n : Nat) :
    (Exists fun k => 1 <= k /\ beattyA k = n + 1) <-> beattyA (n + 2) - beattyA (n + 1) = 2 := by
  have hArel : forall m, beattyA (m + 1) = m + 1 + beattyCountA m := by
    intro m
    have heq : QPhi.eqv (QPhi.scaleNat (m + 1) QPhi.phi)
        (QPhi.add (QPhi.scaleNat (m + 1) QPhi.phiInv) (QPhi.ofInt (((m + 1 : Nat) : Int)))) := by
      have h1 := QPhi.scaleNat_eqv_mul (m + 1) QPhi.phi
      have h2 := QPhi.mul_congr (QPhi.eqv_refl (QPhi.ofNat (m + 1))) QPhi.phi_eqv_one_add_phiInv
      have h3 := QPhi.left_distrib (QPhi.ofNat (m + 1)) (QPhi.ofInt 1) QPhi.phiInv
      have h4 := QPhi.add_congr (QPhi.mul_one (QPhi.ofNat (m + 1)))
        (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul (m + 1) QPhi.phiInv))
      exact QPhi.eqv_trans h1 (QPhi.eqv_trans h2 (QPhi.eqv_trans h3 (QPhi.eqv_trans h4 (QPhi.add_comm _ _))))
    have hfl : QPhi.qphiFloor (QPhi.scaleNat (m + 1) QPhi.phi) =
        QPhi.qphiFloor (QPhi.scaleNat (m + 1) QPhi.phiInv) + ((m + 1 : Nat) : Int) := by
      rw [QPhi.qphiFloor_congr heq, QPhi.qphiFloor_add_ofInt]
    have hnnA := qphiFloor_scaleNat_phi_nonneg (m + 1)
    have hnnC : 0 <= QPhi.qphiFloor (QPhi.scaleNat (m + 1) QPhi.phiInv) := by
      rw [<- QPhi.ofInt_le_iff_le_qphiFloor]
      have h := QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt QPhi.phiInv_pos)
        ((QPhi.ofInt_le_iff 0 (((m + 1 : Nat) : Int))).mpr (by omega))
      have h0 : QPhi.eqv (QPhi.mul (QPhi.ofInt 0) QPhi.phiInv) (QPhi.ofInt 0) :=
        QPhi.eqv_trans (QPhi.mul_comm _ _) (QPhi.mul_zero _)
      exact (QPhi.le_congr h0 (QPhi.eqv_symm (QPhi.scaleNat_eqv_mul (m + 1) QPhi.phiInv))).mp h
    simp only [beattyA, beattyCountA]
    omega
  have h1 := hArel (n + 1)
  have h0 := hArel n
  have hsum1 := beattyCount_sum (n + 1)
  have hsum0 := beattyCount_sum n
  have hmonoA := beattyCountA_mono (m := n) (n := n + 1) (by omega)
  have hmonoB := beattyCountB_mono (m := n) (n := n + 1) (by omega)
  have hAiff : (Exists fun a => 1 <= a /\ beattyA a = n + 1) <-> beattyCountA (n + 1) = beattyCountA n + 1 := by
    constructor
    . intro hex
      apply Exists.elim hex
      intro a ha
      have ha1 := ha.1; have haeq := ha.2
      have ha_le : a <= beattyCountA (n + 1) := (beattyA_le_iff a (n + 1)).mp (by omega)
      have ha_gt : Not (a <= beattyCountA n) := fun h => by
        have := (beattyA_le_iff a n).mpr h; omega
      omega
    . intro hinc
      refine Exists.intro (beattyCountA (n + 1)) (And.intro (by omega) ?_)
      have hle : beattyA (beattyCountA (n + 1)) <= n + 1 := (beattyA_le_iff _ (n + 1)).mpr (Nat.le_refl _)
      have hgt : Not (beattyA (beattyCountA (n + 1)) <= n) := fun h => by
        have := (beattyA_le_iff _ n).mp h; omega
      omega
  rw [hAiff, h1, h0]
  omega

-- Concrete small values of `beattyA`.
private theorem beattyA_zero : beattyA 0 = 0 := by
  have h : QPhi.qphiFloor (QPhi.scaleNat 0 QPhi.phi) = 0 :=
    QPhi.qphiFloor_eq_of_bounds (by decide) (by decide)
  simp [beattyA, h]

private theorem beattyA_one : beattyA 1 = 1 := by
  have h : QPhi.qphiFloor (QPhi.scaleNat 1 QPhi.phi) = 1 :=
    QPhi.qphiFloor_eq_of_bounds (by decide) (by decide)
  simp [beattyA, h]

private theorem beattyA_two : beattyA 2 = 3 := by
  have h : QPhi.qphiFloor (QPhi.scaleNat 2 QPhi.phi) = 3 :=
    QPhi.qphiFloor_eq_of_bounds (by decide) (by decide)
  simp [beattyA, h]

-- Beatty-defined binary word `beattyWord n = false` iff `A_{n+2} - A_{n+1} = 2`.
private def beattyWord (n : Nat) : Bool :=
  decide (beattyA (n + 2) - beattyA (n + 1) = 1)

private theorem beattyWord_eq_false_iff (n : Nat) :
    beattyWord n = false <-> beattyA (n + 2) - beattyA (n + 1) = 2 := by
  have hb : beattyA (n + 1) + 1 <= beattyA (n + 2) /\ beattyA (n + 2) <= beattyA (n + 1) + 2 :=
    beattyA_step_bounds (n + 1)
  simp only [beattyWord]
  by_cases h : beattyA (n + 2) - beattyA (n + 1) = 1
  . simp [h]
  . simp [h]; omega

-- Key prefix fixed-point lemma: `phi(beattyWord[0..m)) = beattyWord[0..A_{m+1}-1)`.
private theorem fibApplyWord_factor_beattyWord (m : Nat) :
    fibApplyWord (factor beattyWord 0 m) = factor beattyWord 0 (beattyA (m + 1) - 1) := by
  induction m with
  | zero =>
    simp [factor, fibApplyWord, beattyA_one]
  | succ m ih =>
    have hA1 : 1 <= beattyA (m + 1) := by
      have h0 := beattyA_zero
      have := beattyA_strictMono (a := 0) (b := m + 1) (by omega)
      omega
    have hfac : factor beattyWord 0 (m + 1) = factor beattyWord 0 m ++ [beattyWord m] := by
      have := factor_append beattyWord 0 m 1
      simpa [factor] using this
    rw [hfac, fibApplyWord_append, ih]
    have hpos0 : beattyWord (beattyA (m + 1) - 1) = false := by
      rw [beattyWord_eq_false_iff, <- inBeattyA_iff_diff_two]
      refine Exists.intro (m + 1) (And.intro (by omega) (by omega))
    have hb : beattyA (m + 1) + 1 <= beattyA (m + 2) /\ beattyA (m + 2) <= beattyA (m + 1) + 2 :=
      beattyA_step_bounds (m + 1)
    cases hbm : beattyWord m with
    | false =>
      have hdiff2 : beattyA (m + 2) - beattyA (m + 1) = 2 :=
        (beattyWord_eq_false_iff m).mp hbm
      have hpos1 : beattyWord (beattyA (m + 1)) = true := by
        apply Classical.byContradiction
        intro hnt
        have hf : beattyWord (beattyA (m + 1)) = false := by
          cases h : beattyWord (beattyA (m + 1)) <;> simp_all
        have hex := (inBeattyA_iff_diff_two (beattyA (m + 1))).mpr ((beattyWord_eq_false_iff _).mp hf)
        apply Exists.elim hex
        intro k hk
        have hk1 := hk.1; have hkeq := hk.2
        by_cases hkm : k <= m + 1
        . have : beattyA k <= beattyA (m + 1) := by
            cases Nat.eq_or_lt_of_le hkm with
            | inl heq => rw [heq]; exact Nat.le_refl _
            | inr hlt => exact Nat.le_of_lt (beattyA_strictMono hlt)
          omega
        . have hge : beattyA (m + 2) <= beattyA k := by
            cases Nat.eq_or_lt_of_le (show m + 2 <= k by omega) with
            | inl heq => rw [heq]; exact Nat.le_refl _
            | inr hlt => exact Nat.le_of_lt (beattyA_strictMono hlt)
          omega
      have hstep : fibApplyWord [false] = factor beattyWord (beattyA (m + 1) - 1) 2 := by
        have hidx : beattyA (m + 1) - 1 + 1 = beattyA (m + 1) := by omega
        simp [fibApplyWord, fibMorph, factor, hpos0, hidx, hpos1]
      have happ := factor_append beattyWord 0 (beattyA (m + 1) - 1) 2
      simp only [Nat.zero_add] at happ
      rw [hstep, <- happ]
      congr 1
      change beattyA (m + 1) - 1 + 2 = beattyA (m + 2) - 1
      omega
    | true =>
      have hdiff1 : beattyA (m + 2) - beattyA (m + 1) = 1 := by
        have hne : Ne (beattyA (m + 2) - beattyA (m + 1)) 2 := fun h2 => by
          have := (beattyWord_eq_false_iff m).mpr h2; simp [hbm] at this
        omega
      have hstep : fibApplyWord [true] = factor beattyWord (beattyA (m + 1) - 1) 1 := by
        simp [fibApplyWord, fibMorph, factor, hpos0]
      have happ := factor_append beattyWord 0 (beattyA (m + 1) - 1) 1
      simp only [Nat.zero_add] at happ
      rw [hstep, <- happ]
      congr 1
      change beattyA (m + 1) - 1 + 1 = beattyA (m + 2) - 1
      omega

-- Every finite iterate `fibIter n` coincides with the prefix of `beattyWord` of length `F_{n+2}`.
private theorem fibIter_eq_factor_beattyWord : forall n,
    fibIter n = factor beattyWord 0 (fib (n + 2))
  | 0 => by
    have h0 : beattyWord 0 = false := by
      rw [beattyWord_eq_false_iff, beattyA_two, beattyA_one]
    simp [fibIter, fib, factor, h0]
  | n + 1 => by
    have ih := fibIter_eq_factor_beattyWord n
    have h1 : fibIter (n + 1) = factor beattyWord 0 (beattyA (fib (n + 2) + 1) - 1) := by
      show fibApplyWord (fibIter n) = _
      rw [ih, fibApplyWord_factor_beattyWord]
    have hlen : beattyA (fib (n + 2) + 1) - 1 = fib (n + 3) := by
      have ha := congrArg List.length h1
      rw [fibIter_length, factor_length] at ha
      exact ha.symm
    rw [h1, hlen]

/-- **Fact 14 (Boolean form, inline zero-black-box proof):**
The `n`-th letter of the Fibonacci word is `0` (`false`) iff `floor((n+2)*phi) - floor((n+1)*phi) = 2`. -/
theorem fact14_fibonacci_beatty_bool (n : Nat) :
    fibWord n = false <-> beattyA (n + 2) - beattyA (n + 1) = 2 := by
  have hlt : n < (fibIter n).length := by rw [fibIter_length]; exact lt_fib_add_two n
  have hget : fibWord n = beattyWord n := by
    rw [fibWord_eq_fibIter n n hlt]
    have heq := fibIter_eq_factor_beattyWord n
    have hlt' : n < (factor beattyWord 0 (fib (n + 2))).length := by rw [<- heq]; exact hlt
    have h1 : (fibIter n)[n]'hlt = (factor beattyWord 0 (fib (n + 2)))[n]'hlt' := by
      simp [heq]
    rw [h1, factor_getElem, Nat.zero_add]
  rw [hget, beattyWord_eq_false_iff]

/-- **Fact 14 (Garg 2021, exact integer digit form):**
`fibWordDigit n = 2 - (floor((n + 2) * phi) - floor((n + 1) * phi))` for all `n : Nat`. -/
theorem fact14_fibonacci_beatty (n : Nat) :
    ((fibWordDigit n : Nat) : Int) =
      2 - (QPhi.qphiFloor (QPhi.scaleNat (n + 2) QPhi.phi) -
        QPhi.qphiFloor (QPhi.scaleNat (n + 1) QPhi.phi)) := by
  have h1 := ofNat_beattyA (n + 1)
  have h2 := ofNat_beattyA (n + 2)
  have hb : beattyA (n + 1) + 1 <= beattyA (n + 2) /\ beattyA (n + 2) <= beattyA (n + 1) + 2 :=
    beattyA_step_bounds (n + 1)
  have hbool := fact14_fibonacci_beatty_bool n
  cases hfn : fibWord n with
  | false =>
    have hd := hbool.mp hfn
    simp [fibWordDigit, hfn]
    omega
  | true =>
    have hne : Ne (beattyA (n + 2) - beattyA (n + 1)) 2 := fun h => by
      have := hbool.mpr h; simp [hfn] at this
    simp [fibWordDigit, hfn]
    omega

/-- Threshold characterization of `fibWord`: `fibWord n = false` iff `2 - phi <= {(n + 1) * phi}`. -/
theorem fibWord_eq_false_iff_ge_threshold (n : Nat) :
    fibWord n = false <->
      QPhi.le (QPhi.sub (QPhi.ofInt 2) QPhi.phi) (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) := by
  rw [fact14_fibonacci_beatty_bool]
  have hA1 := ofNat_beattyA (n + 1)
  have hA2 := ofNat_beattyA (n + 2)
  have hadd : QPhi.eqv (QPhi.scaleNat (n + 2) QPhi.phi)
      (QPhi.add (QPhi.scaleNat (n + 1) QPhi.phi) QPhi.phi) := by
    simp only [QPhi.eqv, QPhi.scaleNat, QPhi.scaleInt, QPhi.add, QPhi.phi, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  have hfl_phi : QPhi.qphiFloor QPhi.phi = 1 := QPhi.qphiFloor_phi
  have hfr_phi : QPhi.eqv (QPhi.qphiFrac QPhi.phi) (QPhi.sub QPhi.phi (QPhi.ofInt 1)) := by
    unfold QPhi.qphiFrac; rw [hfl_phi]; exact QPhi.eqv_refl _
  have hthr_iff : QPhi.le (QPhi.sub (QPhi.ofInt 2) QPhi.phi) (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) <->
      QPhi.le (QPhi.ofInt 1) (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) (QPhi.qphiFrac QPhi.phi)) := by
    have h1 : QPhi.eqv (QPhi.add (QPhi.sub (QPhi.ofInt 2) QPhi.phi) (QPhi.qphiFrac QPhi.phi)) (QPhi.ofInt 1) := by
      exact QPhi.eqv_trans (QPhi.add_congr (QPhi.eqv_refl _) hfr_phi) (by decide)
    constructor
    . intro h
      exact (QPhi.le_congr h1 (QPhi.eqv_refl _)).mp (QPhi.add_le_add_right h (QPhi.qphiFrac QPhi.phi))
    . intro h
      have h2 := QPhi.add_le_add_right h (QPhi.neg (QPhi.qphiFrac QPhi.phi))
      have hl : QPhi.eqv (QPhi.add (QPhi.ofInt 1) (QPhi.neg (QPhi.qphiFrac QPhi.phi)))
          (QPhi.sub (QPhi.ofInt 2) QPhi.phi) :=
        QPhi.eqv_trans (QPhi.add_congr (QPhi.eqv_refl _) (QPhi.neg_congr hfr_phi)) (by decide)
      have hr : QPhi.eqv (QPhi.add (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) (QPhi.qphiFrac QPhi.phi))
          (QPhi.neg (QPhi.qphiFrac QPhi.phi))) (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) := by
        simp only [QPhi.eqv, QPhi.add, QPhi.neg, Int.natCast_mul]; exact And.intro (by grind) (by grind)
      exact (QPhi.le_congr hl hr).mp h2
  rw [hthr_iff]
  by_cases hwrap : QPhi.le (QPhi.ofInt 1)
      (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) (QPhi.qphiFrac QPhi.phi))
  . have hfl := (QPhi.qphiFrac_add_wrap hwrap).1
    rw [<- QPhi.qphiFloor_congr hadd, hfl_phi] at hfl
    exact Iff.intro (fun _ => hwrap) (fun _ => by omega)
  . have hnw : QPhi.lt (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) (QPhi.qphiFrac QPhi.phi))
        (QPhi.ofInt 1) := (QPhi.not_le_iff_lt _ _).mp hwrap
    have hfl := (QPhi.qphiFrac_add_no_wrap hnw).1
    rw [<- QPhi.qphiFloor_congr hadd, hfl_phi] at hfl
    exact Iff.intro (fun h2 => by omega) (fun hw => absurd hw hwrap)

/-- Fractional-part comparison equivalence (used in Proposition 16):
`fibWord n = false` iff `{(n + 2) * phi} < {(n + 1) * phi}`. -/
theorem fibWord_eq_false_iff_frac_lt (n : Nat) :
    fibWord n = false <->
      QPhi.lt (QPhi.qphiFrac (QPhi.scaleNat (n + 2) QPhi.phi))
        (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) := by
  rw [fibWord_eq_false_iff_ge_threshold]
  have hadd : QPhi.eqv (QPhi.scaleNat (n + 2) QPhi.phi)
      (QPhi.add (QPhi.scaleNat (n + 1) QPhi.phi) QPhi.phi) := by
    simp only [QPhi.eqv, QPhi.scaleNat, QPhi.scaleInt, QPhi.add, QPhi.phi, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  have hfr_phi : QPhi.eqv (QPhi.qphiFrac QPhi.phi) (QPhi.sub QPhi.phi (QPhi.ofInt 1)) := by
    unfold QPhi.qphiFrac; rw [QPhi.qphiFloor_phi]; exact QPhi.eqv_refl _
  have hfr_phi_pos : QPhi.lt (QPhi.ofInt 0) (QPhi.qphiFrac QPhi.phi) :=
    (QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.eqv_symm hfr_phi)).mp (by decide)
  have hfr_phi_lt1 : QPhi.lt (QPhi.qphiFrac QPhi.phi) (QPhi.ofInt 1) :=
    (QPhi.lt_congr (QPhi.eqv_symm hfr_phi) (QPhi.eqv_refl _)).mp (by decide)
  have hthr_iff : QPhi.le (QPhi.sub (QPhi.ofInt 2) QPhi.phi) (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) <->
      QPhi.le (QPhi.ofInt 1) (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) (QPhi.qphiFrac QPhi.phi)) := by
    have h1 : QPhi.eqv (QPhi.add (QPhi.sub (QPhi.ofInt 2) QPhi.phi) (QPhi.qphiFrac QPhi.phi)) (QPhi.ofInt 1) :=
      QPhi.eqv_trans (QPhi.add_congr (QPhi.eqv_refl _) hfr_phi) (by decide)
    constructor
    . intro h
      exact (QPhi.le_congr h1 (QPhi.eqv_refl _)).mp (QPhi.add_le_add_right h (QPhi.qphiFrac QPhi.phi))
    . intro h
      have h2 := QPhi.add_le_add_right h (QPhi.neg (QPhi.qphiFrac QPhi.phi))
      have hl : QPhi.eqv (QPhi.add (QPhi.ofInt 1) (QPhi.neg (QPhi.qphiFrac QPhi.phi)))
          (QPhi.sub (QPhi.ofInt 2) QPhi.phi) :=
        QPhi.eqv_trans (QPhi.add_congr (QPhi.eqv_refl _) (QPhi.neg_congr hfr_phi)) (by decide)
      have hr : QPhi.eqv (QPhi.add (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) (QPhi.qphiFrac QPhi.phi))
          (QPhi.neg (QPhi.qphiFrac QPhi.phi))) (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) := by
        simp only [QPhi.eqv, QPhi.add, QPhi.neg, Int.natCast_mul]; exact And.intro (by grind) (by grind)
      exact (QPhi.le_congr hl hr).mp h2
  rw [hthr_iff]
  by_cases hwrap : QPhi.le (QPhi.ofInt 1)
      (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) (QPhi.qphiFrac QPhi.phi))
  . have hfr := QPhi.eqv_trans (QPhi.qphiFrac_congr hadd) (QPhi.qphiFrac_add_wrap hwrap).2
    have hlt : QPhi.lt (QPhi.sub (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) (QPhi.qphiFrac QPhi.phi))
        (QPhi.ofInt 1)) (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) := by
      have hsub := QPhi.add_lt_add_left hfr_phi_lt1 (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi))
      have hsub2 := QPhi.add_lt_add_right hsub (QPhi.neg (QPhi.ofInt 1))
      have hr : QPhi.eqv (QPhi.add (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) (QPhi.ofInt 1))
          (QPhi.neg (QPhi.ofInt 1))) (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) := by
        simp only [QPhi.eqv, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]; exact And.intro (by grind) (by grind)
      exact (QPhi.lt_congr (QPhi.eqv_refl _) hr).mp hsub2
    exact Iff.intro (fun _ => (QPhi.lt_congr (QPhi.eqv_symm hfr) (QPhi.eqv_refl _)).mp hlt) (fun _ => hwrap)
  . have hnw : QPhi.lt (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) (QPhi.qphiFrac QPhi.phi))
        (QPhi.ofInt 1) := (QPhi.not_le_iff_lt _ _).mp hwrap
    have hfr := QPhi.eqv_trans (QPhi.qphiFrac_congr hadd) (QPhi.qphiFrac_add_no_wrap hnw).2
    have hgt : QPhi.lt (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi))
        (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) (QPhi.qphiFrac QPhi.phi)) := by
      have h1 := QPhi.add_lt_add_left hfr_phi_pos (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi))
      exact (QPhi.lt_congr (QPhi.add_zero _) (QPhi.eqv_refl _)).mp h1
    have hgt' := (QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.eqv_symm hfr)).mp hgt
    exact Iff.intro (fun hw => absurd hw hwrap) (fun hlt => absurd hlt (fun h => QPhi.lt_asymm hgt' h))

/-- Complementary fractional-part equivalence:
`fibWord n = true` iff `{(n + 1) * phi} < {(n + 2) * phi}`. -/
theorem fibWord_eq_true_iff_frac_lt (n : Nat) :
    fibWord n = true <->
      QPhi.lt (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi))
        (QPhi.qphiFrac (QPhi.scaleNat (n + 2) QPhi.phi)) := by
  have hne : Not (QPhi.eqv (QPhi.qphiFrac (QPhi.scaleNat (n + 2) QPhi.phi))
      (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi))) := by
    intro heq
    have hdiff : QPhi.eqv QPhi.phi (QPhi.ofInt (QPhi.qphiFloor (QPhi.scaleNat (n + 2) QPhi.phi) -
        QPhi.qphiFloor (QPhi.scaleNat (n + 1) QPhi.phi))) := by
      have hsub := QPhi.sub_congr heq (QPhi.eqv_refl (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)))
      have hsub0 := QPhi.eqv_trans hsub (QPhi.sub_self _)
      simp only [QPhi.qphiFrac, QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.scaleNat,
        QPhi.scaleInt, QPhi.phi, QPhi.ofInt, Int.natCast_mul] at hsub0 |-
      exact And.intro (by grind) (by grind)
    exact QPhi.irrational_ne_ofInt QPhi.phi (by decide) _ hdiff
  have hf := fibWord_eq_false_iff_frac_lt n
  rcases QPhi.lt_trichotomy (QPhi.qphiFrac (QPhi.scaleNat (n + 2) QPhi.phi))
      (QPhi.qphiFrac (QPhi.scaleNat (n + 1) QPhi.phi)) with hlt | heq | hgt
  . have hfn := hf.mpr hlt
    exact Iff.intro (fun ht => by simp [hfn] at ht) (fun h => absurd h (fun h' => QPhi.lt_asymm hlt h'))
  . exact absurd heq hne
  . have hfn : fibWord n = true := by
      cases h : fibWord n with
      | false => exact absurd (hf.mp h) (fun h' => QPhi.lt_asymm hgt h')
      | true => rfl
    exact Iff.intro (fun _ => hgt) (fun _ => hfn)

/-! ## Section 4: Inline Sturmian Complexity (p_f(d) = d + 1) and Antipower Lower Bound -/

/-- Count occurrences of `false` (digit `0`) in a binary list. -/
def countFalse : List Bool -> Nat
  | [] => 0
  | false :: xs => countFalse xs + 1
  | true :: xs => countFalse xs

-- `countFalse` is additive over list concatenation.
private theorem countFalse_append (u v : List Bool) :
    countFalse (u ++ v) = countFalse u + countFalse v := by
  induction u with
  | nil => simp [countFalse]
  | cons b bs ih => cases b <;> simp [countFalse, ih] <;> omega

/-- Telescoping Beatty count identity:
`beattyA (s + len + 1) - beattyA (s + 1) = len + countFalse (factor fibWord s len)`. -/
theorem beattyA_diff_eq_len_add_countFalse (s len : Nat) :
    beattyA (s + len + 1) = beattyA (s + 1) + len + countFalse (factor fibWord s len) := by
  induction len with
  | zero => simp [factor, countFalse]
  | succ len ih =>
    have hfac : factor fibWord s (len + 1) = factor fibWord s len ++ [fibWord (s + len)] := by
      have := factor_append fibWord s len 1
      simpa [factor] using this
    rw [hfac, countFalse_append]
    have hb : beattyA (s + len + 1) + 1 <= beattyA (s + len + 2) /\
        beattyA (s + len + 2) <= beattyA (s + len + 1) + 2 := beattyA_step_bounds (s + len + 1)
    have hidx : s + (len + 1) + 1 = s + len + 2 := by omega
    rw [hidx]
    cases hf : fibWord (s + len) with
    | false =>
      have hd2 := (fact14_fibonacci_beatty_bool (s + len)).mp hf
      simp only [countFalse]
      omega
    | true =>
      have hne : Ne (beattyA (s + len + 2) - beattyA (s + len + 1)) 2 := fun h2 => by
        have := (fact14_fibonacci_beatty_bool (s + len)).mpr h2; simp [hf] at this
      simp only [countFalse]
      omega

/-- The infinite Fibonacci word `fibWord` is aperiodic. -/
theorem fibWord_isAperiodic : IsAperiodic fibWord := by
  intro hep
  apply Exists.elim hep
  intro p hps
  apply Exists.elim hps
  intro start hpp
  have hp_pos := hpp.1
  have hper := hpp.2
  let c := countFalse (factor fibWord start p)
  have hcf_mul : forall q, countFalse (factor fibWord start (q * p)) = q * c := by
    intro q
    induction q with
    | zero => simp [factor, countFalse]
    | succ q ih =>
      have h1 : (q + 1) * p = q * p + p := Nat.succ_mul q p
      rw [h1, factor_append, countFalse_append, ih]
      have heq_blk : factor fibWord (start + q * p) p = factor fibWord start p := by
        rw [factor_eq_iff]
        intro t ht
        have hshift : forall r, fibWord (start + t + r * p) = fibWord (start + t) := by
          intro r
          induction r with
          | zero => simp
          | succ r ihr =>
            have h2 : start + t + (r + 1) * p = (start + t + r * p) + p := by
              rw [Nat.succ_mul]; omega
            rw [h2, hper _ (by omega), ihr]
        have h3 : start + q * p + t = start + t + q * p := by omega
        rw [h3]
        exact hshift q
      rw [heq_blk, Nat.succ_mul]
  let delta : QPhi := QPhi.sub (QPhi.scaleNat p QPhi.phi) (QPhi.ofNat (p + c))
  have hdelta_ne : Not (QPhi.eqv delta (QPhi.ofInt 0)) := by
    have hv : Ne delta.v 0 := by
      simp only [delta, QPhi.sub, QPhi.add, QPhi.neg, QPhi.scaleNat, QPhi.scaleInt,
        QPhi.phi, QPhi.ofNat, QPhi.ofInt, Int.natCast_one]
      omega
    exact QPhi.irrational_ne_ofInt delta hv 0
  have hbound : forall q : Nat,
      QPhi.lt (QPhi.scaleNat q delta) (QPhi.ofInt 1) /\
      QPhi.lt (QPhi.ofInt (-1)) (QPhi.scaleNat q delta) := by
    intro q
    have htele := beattyA_diff_eq_len_add_countFalse start (q * p)
    rw [hcf_mul q] at htele
    have hA_end := ofNat_beattyA (start + q * p + 1)
    have hA_beg := ofNat_beattyA (start + 1)
    have hfl_diff : QPhi.qphiFloor (QPhi.scaleNat (start + q * p + 1) QPhi.phi) -
        QPhi.qphiFloor (QPhi.scaleNat (start + 1) QPhi.phi) = ((q * (p + c) : Nat) : Int) := by
      have : q * p + q * c = q * (p + c) := (Nat.mul_add q p c).symm
      omega
    have hdiff_eqv : QPhi.eqv (QPhi.scaleNat q delta)
        (QPhi.sub (QPhi.qphiFrac (QPhi.scaleNat (start + q * p + 1) QPhi.phi))
          (QPhi.qphiFrac (QPhi.scaleNat (start + 1) QPhi.phi))) := by
      have h1 : QPhi.eqv (QPhi.sub (QPhi.scaleNat (start + q * p + 1) QPhi.phi)
          (QPhi.scaleNat (start + 1) QPhi.phi)) (QPhi.scaleNat q (QPhi.scaleNat p QPhi.phi)) := by
        simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.scaleNat, QPhi.scaleInt, QPhi.phi, Int.natCast_mul]
        exact And.intro (by grind) (by grind)
      simp only [QPhi.qphiFrac, delta, QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.scaleNat,
        QPhi.scaleInt, QPhi.phi, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul] at hfl_diff |-
      exact And.intro (by grind) (by grind)
    have hf1_nn := QPhi.qphiFrac_nonneg (QPhi.scaleNat (start + q * p + 1) QPhi.phi)
    have hf1_lt := QPhi.qphiFrac_lt_one (QPhi.scaleNat (start + q * p + 1) QPhi.phi)
    have hf2_nn := QPhi.qphiFrac_nonneg (QPhi.scaleNat (start + 1) QPhi.phi)
    have hf2_lt := QPhi.qphiFrac_lt_one (QPhi.scaleNat (start + 1) QPhi.phi)
    constructor
    . have hlt1 : QPhi.lt (QPhi.sub (QPhi.qphiFrac (QPhi.scaleNat (start + q * p + 1) QPhi.phi))
          (QPhi.qphiFrac (QPhi.scaleNat (start + 1) QPhi.phi))) (QPhi.ofInt 1) := by
        have ha := QPhi.add_lt_add_right hf1_lt (QPhi.neg (QPhi.qphiFrac (QPhi.scaleNat (start + 1) QPhi.phi)))
        have hb := QPhi.add_le_add_left (QPhi.neg_le_neg_iff.mpr hf2_nn) (QPhi.ofInt 1)
        have hc : QPhi.eqv (QPhi.add (QPhi.ofInt 1) (QPhi.neg (QPhi.ofInt 0))) (QPhi.ofInt 1) := by decide
        exact QPhi.lt_of_lt_of_le ha ((QPhi.le_congr (QPhi.eqv_refl _) hc).mp hb)
      exact (QPhi.lt_congr (QPhi.eqv_symm hdiff_eqv) (QPhi.eqv_refl _)).mp hlt1
    . have hgt1 : QPhi.lt (QPhi.ofInt (-1))
          (QPhi.sub (QPhi.qphiFrac (QPhi.scaleNat (start + q * p + 1) QPhi.phi))
            (QPhi.qphiFrac (QPhi.scaleNat (start + 1) QPhi.phi))) := by
        have ha := QPhi.add_lt_add_left (QPhi.neg_lt_neg_iff.mpr hf2_lt) (QPhi.ofInt 0)
        have hb := QPhi.add_le_add_right hf1_nn (QPhi.neg (QPhi.qphiFrac (QPhi.scaleNat (start + 1) QPhi.phi)))
        have hc : QPhi.eqv (QPhi.add (QPhi.ofInt 0) (QPhi.neg (QPhi.ofInt 1))) (QPhi.ofInt (-1)) := by decide
        exact QPhi.lt_of_lt_of_le ((QPhi.lt_congr hc (QPhi.eqv_refl _)).mp ha) hb
      exact (QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.eqv_symm hdiff_eqv)).mp hgt1
  rcases QPhi.lt_trichotomy (QPhi.ofInt 0) delta with hpos | heq | hneg
  . cases QPhi.archimedean delta hpos 1 with
    | intro q hq => exact QPhi.lt_asymm hq (hbound q).1
  . exact hdelta_ne (QPhi.eqv_symm heq)
  . have hpos : QPhi.lt (QPhi.ofInt 0) (QPhi.neg delta) :=
      (QPhi.lt_congr (by decide : QPhi.eqv (QPhi.neg (QPhi.ofInt 0)) (QPhi.ofInt 0)) (QPhi.eqv_refl _)).mp
        (QPhi.neg_lt_neg_iff.mpr hneg)
    cases QPhi.archimedean (QPhi.neg delta) hpos 1 with
    | intro q hq =>
      have hq' : QPhi.lt (QPhi.scaleNat q delta) (QPhi.ofInt (-1)) := by
        have hneg_lt := QPhi.neg_lt_neg_iff.mpr hq
        have h1 : QPhi.eqv (QPhi.neg (QPhi.scaleNat q (QPhi.neg delta))) (QPhi.scaleNat q delta) := by
          simp only [QPhi.eqv, QPhi.neg, QPhi.scaleNat, QPhi.scaleInt]; exact And.intro (by grind) (by grind)
        exact (QPhi.lt_congr h1 (QPhi.eqv_symm (QPhi.ofInt_neg 1))).mp hneg_lt
      exact QPhi.lt_asymm hq' (hbound q).2

/-- Cut-point `z_r = {-r * phi}` in `(0, 1)` governing the Sturmian interval partition of `[0, 1)`. -/
def fibCutPoint (r : Nat) : QPhi :=
  QPhi.qphiFrac (QPhi.neg (QPhi.scaleNat r QPhi.phi))

/-- Number of cut-points among `{z_1, ..., z_d}` lying at or below `{(x + 1) * phi}`. -/
def fibIntervalRank (d x : Nat) : Nat :=
  ((List.range d).filter (fun i =>
    decide (QPhi.le (fibCutPoint (i + 1)) (QPhi.qphiFrac (QPhi.scaleNat (x + 1) QPhi.phi))))).length

/-- `fibIntervalRank d x <= d` for all `d, x`. -/
theorem fibIntervalRank_le (d x : Nat) : fibIntervalRank d x <= d := by
  have h := List.length_filter_le
    (fun i => decide (QPhi.le (fibCutPoint (i + 1)) (QPhi.qphiFrac (QPhi.scaleNat (x + 1) QPhi.phi))))
    (List.range d)
  rw [List.length_range] at h
  exact h

-- Helper: monotone boolean filters of equal length must agree pointwise on the list.
private theorem filter_eq_of_imp_of_length_eq {alpha : Type} (L : List alpha) (P Q : alpha -> Bool)
    (himp : forall a, Membership.mem L a -> P a = true -> Q a = true)
    (hlen : (L.filter P).length = (L.filter Q).length) :
    forall a, Membership.mem L a -> P a = Q a := by
  have hle : forall M : List alpha,
      (forall a, Membership.mem M a -> P a = true -> Q a = true) ->
      (M.filter P).length <= (M.filter Q).length := by
    intro M hM
    induction M with
    | nil => simp
    | cons x xs ih =>
      have hxs := ih (fun a ha => hM a (List.mem_cons.mpr (Or.inr ha)))
      have hx := hM x (List.mem_cons.mpr (Or.inl rfl))
      cases hPx : P x <;> cases hQx : Q x <;> simp [hPx, hQx] at hx |- <;> omega
  induction L with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    have hxs_imp : forall a, Membership.mem xs a -> P a = true -> Q a = true :=
      fun a ha => himp a (List.mem_cons.mpr (Or.inr ha))
    have hxs_le := hle xs hxs_imp
    have hx_imp := himp x (List.mem_cons.mpr (Or.inl rfl))
    have hx_eq : P x = Q x := by
      cases hPx : P x <;> cases hQx : Q x <;> simp [hPx, hQx] at hx_imp hlen |- <;> omega
    have hxs_len : (xs.filter P).length = (xs.filter Q).length := by
      cases hPx : P x <;> cases hQx : Q x <;> simp [hPx, hQx] at hx_eq hlen |- <;> omega
    intro a ha
    cases List.mem_cons.mp ha with
    | inl hax => subst hax; exact hx_eq
    | inr haxs => exact ih hxs_imp hxs_len a haxs

-- Helper: `{(x + 1) * phi}` never equals any cut-point `z_r = {-r * phi}` (`r >= 1`).
private theorem frac_ne_fibCutPoint (x r : Nat) (hr : 1 <= r) :
    Not (QPhi.eqv (QPhi.qphiFrac (QPhi.scaleNat (x + 1) QPhi.phi)) (fibCutPoint r)) := by
  intro heq
  have hsum : QPhi.eqv (QPhi.scaleNat (x + 1 + r) QPhi.phi)
      (QPhi.ofInt (QPhi.qphiFloor (QPhi.scaleNat (x + 1) QPhi.phi) -
        QPhi.qphiFloor (QPhi.neg (QPhi.scaleNat r QPhi.phi)))) := by
    simp only [fibCutPoint, QPhi.qphiFrac, QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg,
      QPhi.scaleNat, QPhi.scaleInt, QPhi.phi, QPhi.ofInt, Int.natCast_mul] at heq |-
    exact And.intro (by grind) (by grind)
  have hv : Ne (QPhi.scaleNat (x + 1 + r) QPhi.phi).v 0 := by
    simp [QPhi.scaleNat, QPhi.scaleInt, QPhi.phi]; omega
  exact QPhi.irrational_ne_ofInt _ hv _ hsum

-- Helper: `fibWord (x + t)` for `1 <= t` is determined purely by `z_t <= alpha` and `z_{t+1} <= alpha`.
private theorem fibWord_shift_iff_cutPoints (x t : Nat) (ht : 1 <= t) :
    let alpha := QPhi.qphiFrac (QPhi.scaleNat (x + 1) QPhi.phi)
    let bt := QPhi.qphiFrac (QPhi.scaleNat t QPhi.phi)
    let theta := QPhi.sub (QPhi.ofInt 2) QPhi.phi
    (QPhi.lt bt theta ->
      (fibWord (x + t) = false <-> (QPhi.le (fibCutPoint (t + 1)) alpha /\ Not (QPhi.le (fibCutPoint t) alpha)))) /\
    (QPhi.lt theta bt ->
      (fibWord (x + t) = false <-> (Not (QPhi.le (fibCutPoint t) alpha) \/ QPhi.le (fibCutPoint (t + 1)) alpha))) := by
  intro alpha bt theta
  have halpha_pos : QPhi.lt (QPhi.ofInt 0) alpha :=
    QPhi.qphiFrac_pos_of_irrational _ (by simp [QPhi.scaleNat, QPhi.scaleInt, QPhi.phi]; omega)
  have halpha_lt1 : QPhi.lt alpha (QPhi.ofInt 1) := QPhi.qphiFrac_lt_one _
  have hbt_pos : QPhi.lt (QPhi.ofInt 0) bt :=
    QPhi.qphiFrac_pos_of_irrational _ (by simp [QPhi.scaleNat, QPhi.scaleInt, QPhi.phi]; omega)
  have hbt_lt1 : QPhi.lt bt (QPhi.ofInt 1) := QPhi.qphiFrac_lt_one _
  have hzt : QPhi.eqv (fibCutPoint t) (QPhi.sub (QPhi.ofInt 1) bt) :=
    (QPhi.qphiFrac_neg_of_pos hbt_pos).2
  have hzt1_eqv : QPhi.eqv (fibCutPoint (t + 1)) (QPhi.qphiFrac (QPhi.add (fibCutPoint t) theta)) := by
    have h1 : QPhi.eqv (QPhi.neg (QPhi.scaleNat (t + 1) QPhi.phi))
        (QPhi.add (QPhi.add (QPhi.neg (QPhi.scaleNat t QPhi.phi)) theta) (QPhi.ofInt (-2))) := by
      simp only [theta, QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.scaleNat, QPhi.scaleInt,
        QPhi.phi, QPhi.ofInt, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    have h2 := QPhi.eqv_trans (QPhi.qphiFrac_congr h1) (QPhi.qphiFrac_add_ofInt _ (-2))
    have h3 : QPhi.eqv (QPhi.add (QPhi.neg (QPhi.scaleNat t QPhi.phi)) theta)
        (QPhi.add (QPhi.add (fibCutPoint t) theta)
          (QPhi.ofInt (QPhi.qphiFloor (QPhi.neg (QPhi.scaleNat t QPhi.phi))))) := by
      simp only [fibCutPoint, QPhi.qphiFrac, QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact QPhi.eqv_trans h2 (QPhi.eqv_trans (QPhi.qphiFrac_congr h3) (QPhi.qphiFrac_add_ofInt _ _))
  have hsum_eqv : QPhi.eqv (QPhi.qphiFrac (QPhi.scaleNat (x + t + 1) QPhi.phi))
      (QPhi.qphiFrac (QPhi.add alpha bt)) := by
    have h1 : QPhi.eqv (QPhi.scaleNat (x + t + 1) QPhi.phi)
        (QPhi.add (QPhi.scaleNat (x + 1) QPhi.phi) (QPhi.scaleNat t QPhi.phi)) := by
      simp only [QPhi.eqv, QPhi.add, QPhi.scaleNat, QPhi.scaleInt, QPhi.phi, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact QPhi.eqv_trans (QPhi.qphiFrac_congr h1) (QPhi.qphiFrac_add_eqv _ _)
  have halpha_sum_iff : QPhi.le (fibCutPoint t) alpha <-> QPhi.le (QPhi.ofInt 1) (QPhi.add alpha bt) := by
    rw [QPhi.le_congr hzt (QPhi.eqv_refl alpha)]
    constructor
    . intro h
      have h1 := QPhi.add_le_add_right h bt
      have hl : QPhi.eqv (QPhi.add (QPhi.sub (QPhi.ofInt 1) bt) bt) (QPhi.ofInt 1) := by
        simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
        exact And.intro (by grind) (by grind)
      exact (QPhi.le_congr hl (QPhi.eqv_refl _)).mp h1
    . intro h
      have h1 := QPhi.add_le_add_right h (QPhi.neg bt)
      have hr : QPhi.eqv (QPhi.add (QPhi.add alpha bt) (QPhi.neg bt)) alpha := by
        simp only [QPhi.eqv, QPhi.add, QPhi.neg, Int.natCast_mul]; exact And.intro (by grind) (by grind)
      exact (QPhi.le_congr (QPhi.eqv_refl _) hr).mp h1
  have hfr_alpha : QPhi.eqv (QPhi.qphiFrac alpha) alpha :=
    QPhi.qphiFrac_eq_self (QPhi.le_of_lt halpha_pos) halpha_lt1
  have hfr_bt : QPhi.eqv (QPhi.qphiFrac bt) bt :=
    QPhi.qphiFrac_eq_self (QPhi.le_of_lt hbt_pos) hbt_lt1
  have htheta_pos : QPhi.lt (QPhi.ofInt 0) theta := by decide
  have htheta_lt1 : QPhi.lt theta (QPhi.ofInt 1) := by decide
  have hfr_zt : QPhi.eqv (QPhi.qphiFrac (fibCutPoint t)) (fibCutPoint t) :=
    QPhi.qphiFrac_eq_self (QPhi.qphiFrac_nonneg _) (QPhi.qphiFrac_lt_one _)
  have hfr_th : QPhi.eqv (QPhi.qphiFrac theta) theta :=
    QPhi.qphiFrac_eq_self (QPhi.le_of_lt htheta_pos) htheta_lt1
  constructor
  . intro hlt_bt
    have hzt1_eq : QPhi.eqv (fibCutPoint (t + 1)) (QPhi.sub theta bt) := by
      have hge1 : QPhi.le (QPhi.ofInt 1) (QPhi.add (QPhi.qphiFrac (fibCutPoint t)) (QPhi.qphiFrac theta)) := by
        have hsum1 : QPhi.lt (QPhi.ofInt 1) (QPhi.add (QPhi.sub (QPhi.ofInt 1) bt) theta) := by
          have ha := QPhi.add_lt_add_left hlt_bt (QPhi.sub (QPhi.ofInt 1) bt)
          have hl : QPhi.eqv (QPhi.add (QPhi.sub (QPhi.ofInt 1) bt) bt) (QPhi.ofInt 1) := by
            simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
            exact And.intro (by grind) (by grind)
          exact (QPhi.lt_congr hl (QPhi.eqv_refl _)).mp ha
        exact QPhi.le_of_lt ((QPhi.lt_congr (QPhi.eqv_refl _)
          (QPhi.eqv_symm (QPhi.add_congr (QPhi.eqv_trans hfr_zt hzt) hfr_th))).mp hsum1)
      have hw := (QPhi.qphiFrac_add_wrap hge1).2
      have hsimp : QPhi.eqv (QPhi.sub (QPhi.add (QPhi.sub (QPhi.ofInt 1) bt) theta) (QPhi.ofInt 1))
          (QPhi.sub theta bt) := by
        simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
        exact And.intro (by grind) (by grind)
      exact QPhi.eqv_trans hzt1_eqv (QPhi.eqv_trans hw
        (QPhi.eqv_trans (QPhi.sub_congr (QPhi.add_congr (QPhi.eqv_trans hfr_zt hzt) hfr_th) (QPhi.eqv_refl _)) hsimp))
    rw [fibWord_eq_false_iff_ge_threshold, QPhi.le_congr (QPhi.eqv_refl theta) hsum_eqv]
    by_cases hzt_le : QPhi.le (fibCutPoint t) alpha
    . have hge1 : QPhi.le (QPhi.ofInt 1) (QPhi.add (QPhi.qphiFrac alpha) (QPhi.qphiFrac bt)) :=
        (QPhi.le_congr (QPhi.eqv_refl _) (QPhi.eqv_symm (QPhi.add_congr hfr_alpha hfr_bt))).mp
          (halpha_sum_iff.mp hzt_le)
      have hfr := QPhi.eqv_trans (QPhi.qphiFrac_add_wrap hge1).2
        (QPhi.sub_congr (QPhi.add_congr hfr_alpha hfr_bt) (QPhi.eqv_refl _))
      have hlt_th : QPhi.lt (QPhi.sub (QPhi.add alpha bt) (QPhi.ofInt 1)) theta := by
        have h1 := QPhi.add_lt_add_right halpha_lt1 bt
        have h2 := QPhi.add_lt_add_right h1 (QPhi.neg (QPhi.ofInt 1))
        have hr : QPhi.eqv (QPhi.add (QPhi.add (QPhi.ofInt 1) bt) (QPhi.neg (QPhi.ofInt 1))) bt := by
          simp only [QPhi.eqv, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        exact QPhi.lt_trans ((QPhi.lt_congr (QPhi.eqv_refl _) hr).mp h2) hlt_bt
      have hlt_th' := (QPhi.lt_congr (QPhi.eqv_symm hfr) (QPhi.eqv_refl theta)).mp hlt_th
      exact Iff.intro (fun h => absurd h ((QPhi.not_le_iff_lt _ _).mpr hlt_th')) (fun h => absurd hzt_le h.2)
    . have hlt1 : QPhi.lt (QPhi.add (QPhi.qphiFrac alpha) (QPhi.qphiFrac bt)) (QPhi.ofInt 1) :=
        (QPhi.lt_congr (QPhi.eqv_symm (QPhi.add_congr hfr_alpha hfr_bt)) (QPhi.eqv_refl _)).mp
          ((QPhi.not_le_iff_lt _ _).mp (fun h => hzt_le (halpha_sum_iff.mpr h)))
      have hfr := QPhi.eqv_trans (QPhi.qphiFrac_add_no_wrap hlt1).2 (QPhi.add_congr hfr_alpha hfr_bt)
      rw [QPhi.le_congr (QPhi.eqv_refl theta) hfr, QPhi.le_congr hzt1_eq (QPhi.eqv_refl alpha)]
      constructor
      . intro h
        refine And.intro ?_ hzt_le
        have h1 := QPhi.add_le_add_right h (QPhi.neg bt)
        have hr : QPhi.eqv (QPhi.add (QPhi.add alpha bt) (QPhi.neg bt)) alpha := by
          simp only [QPhi.eqv, QPhi.add, QPhi.neg, Int.natCast_mul]; exact And.intro (by grind) (by grind)
        exact (QPhi.le_congr (QPhi.eqv_refl _) hr).mp h1
      . intro h
        have h1 := QPhi.add_le_add_right h.1 bt
        have hl : QPhi.eqv (QPhi.add (QPhi.sub theta bt) bt) theta := by
          simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, Int.natCast_mul]; exact And.intro (by grind) (by grind)
        exact (QPhi.le_congr hl (QPhi.eqv_refl _)).mp h1
  . intro hgt_bt
    have hzt1_eq : QPhi.eqv (fibCutPoint (t + 1)) (QPhi.add (QPhi.sub (QPhi.ofInt 1) bt) theta) := by
      have hlt1 : QPhi.lt (QPhi.add (QPhi.qphiFrac (fibCutPoint t)) (QPhi.qphiFrac theta)) (QPhi.ofInt 1) := by
        have hsum1 : QPhi.lt (QPhi.add (QPhi.sub (QPhi.ofInt 1) bt) theta) (QPhi.ofInt 1) := by
          have ha := QPhi.add_lt_add_left hgt_bt (QPhi.sub (QPhi.ofInt 1) bt)
          have hr : QPhi.eqv (QPhi.add (QPhi.sub (QPhi.ofInt 1) bt) bt) (QPhi.ofInt 1) := by
            simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
            exact And.intro (by grind) (by grind)
          exact (QPhi.lt_congr (QPhi.eqv_refl _) hr).mp ha
        exact (QPhi.lt_congr (QPhi.eqv_symm (QPhi.add_congr (QPhi.eqv_trans hfr_zt hzt) hfr_th))
          (QPhi.eqv_refl _)).mp hsum1
      exact QPhi.eqv_trans hzt1_eqv
        (QPhi.eqv_trans (QPhi.qphiFrac_add_no_wrap hlt1).2 (QPhi.add_congr (QPhi.eqv_trans hfr_zt hzt) hfr_th))
    rw [fibWord_eq_false_iff_ge_threshold, QPhi.le_congr (QPhi.eqv_refl theta) hsum_eqv]
    by_cases hzt_le : QPhi.le (fibCutPoint t) alpha
    . have hge1 : QPhi.le (QPhi.ofInt 1) (QPhi.add (QPhi.qphiFrac alpha) (QPhi.qphiFrac bt)) :=
        (QPhi.le_congr (QPhi.eqv_refl _) (QPhi.eqv_symm (QPhi.add_congr hfr_alpha hfr_bt))).mp
          (halpha_sum_iff.mp hzt_le)
      have hfr := QPhi.eqv_trans (QPhi.qphiFrac_add_wrap hge1).2
        (QPhi.sub_congr (QPhi.add_congr hfr_alpha hfr_bt) (QPhi.eqv_refl _))
      rw [QPhi.le_congr (QPhi.eqv_refl theta) hfr, QPhi.le_congr hzt1_eq (QPhi.eqv_refl alpha)]
      constructor
      . intro h
        refine Or.inr ?_
        have h1 := QPhi.add_le_add_right h (QPhi.sub (QPhi.ofInt 1) bt)
        have hl : QPhi.eqv (QPhi.add theta (QPhi.sub (QPhi.ofInt 1) bt))
            (QPhi.add (QPhi.sub (QPhi.ofInt 1) bt) theta) := QPhi.add_comm _ _
        have hr : QPhi.eqv (QPhi.add (QPhi.sub (QPhi.add alpha bt) (QPhi.ofInt 1)) (QPhi.sub (QPhi.ofInt 1) bt))
            alpha := by
          simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        exact (QPhi.le_congr hl hr).mp h1
      . intro h
        cases h with
        | inl hnot => exact absurd hzt_le hnot
        | inr hle =>
          have h1 := QPhi.add_le_add_right hle (QPhi.sub bt (QPhi.ofInt 1))
          have hl : QPhi.eqv (QPhi.add (QPhi.add (QPhi.sub (QPhi.ofInt 1) bt) theta) (QPhi.sub bt (QPhi.ofInt 1)))
              theta := by
            simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
            exact And.intro (by grind) (by grind)
          have hr : QPhi.eqv (QPhi.add alpha (QPhi.sub bt (QPhi.ofInt 1)))
              (QPhi.sub (QPhi.add alpha bt) (QPhi.ofInt 1)) := by
            simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
            exact And.intro (by grind) (by grind)
          exact (QPhi.le_congr hl hr).mp h1
    . have hlt1 : QPhi.lt (QPhi.add (QPhi.qphiFrac alpha) (QPhi.qphiFrac bt)) (QPhi.ofInt 1) :=
        (QPhi.lt_congr (QPhi.eqv_symm (QPhi.add_congr hfr_alpha hfr_bt)) (QPhi.eqv_refl _)).mp
          ((QPhi.not_le_iff_lt _ _).mp (fun h => hzt_le (halpha_sum_iff.mpr h)))
      have hfr := QPhi.eqv_trans (QPhi.qphiFrac_add_no_wrap hlt1).2 (QPhi.add_congr hfr_alpha hfr_bt)
      have hgt : QPhi.lt theta (QPhi.add alpha bt) := by
        have h1 := QPhi.add_lt_add_right halpha_pos bt
        exact QPhi.lt_trans hgt_bt ((QPhi.lt_congr (QPhi.zero_add bt) (QPhi.eqv_refl _)).mp h1)
      have hge := QPhi.le_of_lt ((QPhi.lt_congr (QPhi.eqv_refl theta) (QPhi.eqv_symm hfr)).mp hgt)
      exact Iff.intro (fun _ => Or.inl hzt_le) (fun _ => hge)

/-- Equal interval ranks force identical length-`d` factors of `fibWord`. -/
theorem factor_fibWord_eq_of_rank_eq (d x1 x2 : Nat)
    (hrank : fibIntervalRank d x1 = fibIntervalRank d x2) :
    factor fibWord x1 d = factor fibWord x2 d := by
  let a1 := QPhi.qphiFrac (QPhi.scaleNat (x1 + 1) QPhi.phi)
  let a2 := QPhi.qphiFrac (QPhi.scaleNat (x2 + 1) QPhi.phi)
  have hcut : forall r, 1 <= r -> r <= d ->
      (QPhi.le (fibCutPoint r) a1 <-> QPhi.le (fibCutPoint r) a2) := by
    let P1 : Nat -> Bool := fun i => decide (QPhi.le (fibCutPoint (i + 1)) a1)
    let P2 : Nat -> Bool := fun i => decide (QPhi.le (fibCutPoint (i + 1)) a2)
    have hagree : forall i, i < d -> P1 i = P2 i := by
      cases QPhi.le_total a1 a2 with
      | inl h12 =>
        have hfn := filter_eq_of_imp_of_length_eq (List.range d) P1 P2
          (fun i _ hi => decide_eq_true (QPhi.le_trans (of_decide_eq_true hi) h12)) hrank
        intro i hi; exact hfn i (List.mem_range.mpr hi)
      | inr h21 =>
        have hfn := filter_eq_of_imp_of_length_eq (List.range d) P2 P1
          (fun i _ hi => decide_eq_true (QPhi.le_trans (of_decide_eq_true hi) h21)) hrank.symm
        intro i hi; exact (hfn i (List.mem_range.mpr hi)).symm
    intro r hr1 hrd
    have hEq := hagree (r - 1) (by omega)
    have hridx : r - 1 + 1 = r := by omega
    simp only [P1, P2, hridx] at hEq
    constructor
    . intro h; exact of_decide_eq_true (by rw [<- hEq]; exact decide_eq_true h)
    . intro h; exact of_decide_eq_true (by rw [hEq]; exact decide_eq_true h)
  rw [factor_eq_iff]
  intro t ht
  have hiff : fibWord (x1 + t) = false <-> fibWord (x2 + t) = false := by
    cases t with
    | zero =>
      have hth : QPhi.eqv (fibCutPoint 1) (QPhi.sub (QPhi.ofInt 2) QPhi.phi) := by
        have hfl : QPhi.qphiFloor (QPhi.neg (QPhi.scaleNat 1 QPhi.phi)) = -2 :=
          QPhi.qphiFloor_eq_of_bounds (by decide) (by decide)
        unfold fibCutPoint QPhi.qphiFrac
        rw [hfl]
        decide
      rw [Nat.add_zero, Nat.add_zero, fibWord_eq_false_iff_ge_threshold, fibWord_eq_false_iff_ge_threshold]
      rw [<- QPhi.le_congr hth (QPhi.eqv_refl a1), <- QPhi.le_congr hth (QPhi.eqv_refl a2)]
      exact hcut 1 (by omega) (by omega)
    | succ t0 =>
      let bt := QPhi.qphiFrac (QPhi.scaleNat (t0 + 1) QPhi.phi)
      let theta := QPhi.sub (QPhi.ofInt 2) QPhi.phi
      have hne_th : Not (QPhi.eqv bt theta) := by
        intro heq
        have hint : QPhi.eqv (QPhi.scaleNat (t0 + 2) QPhi.phi)
            (QPhi.ofInt (QPhi.qphiFloor (QPhi.scaleNat (t0 + 1) QPhi.phi) + 2)) := by
          simp only [bt, theta, QPhi.qphiFrac, QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg,
            QPhi.scaleNat, QPhi.scaleInt, QPhi.phi, QPhi.ofInt, Int.natCast_mul] at heq |-
          exact And.intro (by grind) (by grind)
        exact QPhi.irrational_ne_ofInt _ (by simp [QPhi.scaleNat, QPhi.scaleInt, QPhi.phi]; omega) _ hint
      have h1 := fibWord_shift_iff_cutPoints x1 (t0 + 1) (by omega)
      have h2 := fibWord_shift_iff_cutPoints x2 (t0 + 1) (by omega)
      have hc1 := hcut (t0 + 1) (by omega) (by omega)
      have hc2 := hcut (t0 + 2) (by omega) (by omega)
      rcases QPhi.lt_trichotomy bt theta with hlt | heq | hgt
      . rw [h1.1 hlt, h2.1 hlt, hc1, hc2]
      . exact absurd heq hne_th
      . rw [h1.2 hgt, h2.2 hgt, hc1, hc2]
  cases h1 : fibWord (x1 + t) <;> cases h2 : fibWord (x2 + t) <;> simp_all

/-- Upper bound on the factor complexity of the Fibonacci word:
for every length `d`, all length-`d` factors of `fibWord` are covered by a list of length `d + 1`. -/
theorem fibWord_factor_count_le (d : Nat) :
    Exists fun L : List (List Bool) => L.length = d + 1 /\ forall x, Membership.mem L (factor fibWord x d) := by
  let decEx : forall k, Decidable (Exists fun x => fibIntervalRank d x = k) :=
    fun k => Classical.propDecidable _
  let chooseRep : Nat -> List Bool := fun k =>
    if h : Exists fun x => fibIntervalRank d x = k then
      factor fibWord (Classical.choose h) d
    else
      []
  let L : List (List Bool) := (List.range (d + 1)).map chooseRep
  refine Exists.intro L (And.intro ?_ ?_)
  . simp [L]
  . intro x
    let k := fibIntervalRank d x
    have hk_lt : k < d + 1 := by have := fibIntervalRank_le d x; omega
    have hex : Exists fun y => fibIntervalRank d y = k := Exists.intro x rfl
    have heq : chooseRep k = factor fibWord x d := by
      dsimp only [chooseRep]
      split
      . rename_i hex'
        exact factor_fibWord_eq_of_rank_eq d (Classical.choose hex') x (Classical.choose_spec hex')
      . rename_i hno
        exact absurd hex hno
    rw [<- heq]
    exact List.mem_map.mpr (Exists.intro k (And.intro (List.mem_range.mpr hk_lt) rfl))

/-- **Sturmian complexity of the Fibonacci word (`p_f(d) = d + 1`):**
For every `d : Nat`, `fibWord` has exactly `d + 1` distinct factors of length `d`. -/
theorem fibWord_sturmian (d : Nat) :
    Exists fun L : List (List Bool) =>
      L.Nodup /\ L.length = d + 1 /\
      forall u, Membership.mem L u <-> u.length = d /\ IsFactorOf u fibWord := by
  cases fibWord_factor_count_le d with
  | intro L0 hL0 =>
    have hL0_len := hL0.1
    have hL0_cov := hL0.2
    let decFac : DecidablePred (fun u : List Bool => IsFactorOf u fibWord) :=
      fun u => Classical.propDecidable _
    let L : List (List Bool) :=
      dedup (L0.filter (fun u => decide (u.length = d) && @decide (IsFactorOf u fibWord) (decFac u)))
    have hL_nd : L.Nodup := dedup_nodup _
    have hL_cov : forall x, Membership.mem L (factor fibWord x d) := by
      intro x
      rw [mem_dedup, List.mem_filter]
      refine And.intro (hL0_cov x) ?_
      rw [Bool.and_eq_true_iff]
      exact And.intro (decide_eq_true (factor_length fibWord x d))
        (@decide_eq_true _ (decFac _) (Exists.intro x (by rw [factor_length])))
    have hL_le : L.length <= d + 1 := by
      have h1 : L.length <=
          (L0.filter (fun u => decide (u.length = d) && @decide (IsFactorOf u fibWord) (decFac u))).length :=
        dedup_length_le _
      have h2 := List.length_filter_le
        (fun u => decide (u.length = d) && @decide (IsFactorOf u fibWord) (decFac u)) L0
      omega
    have hL_ge : d + 1 <= L.length := lemma7_morse_hedlund_cover fibWord fibWord_isAperiodic d L hL_cov
    refine Exists.intro L (And.intro hL_nd (And.intro (by omega) ?_))
    intro u
    rw [mem_dedup, List.mem_filter, Bool.and_eq_true_iff]
    constructor
    . intro h
      exact And.intro (of_decide_eq_true h.2.1) (@of_decide_eq_true _ (decFac u) h.2.2)
    . intro hu
      cases hu.2 with
      | intro x hx =>
        have hmem : Membership.mem L0 u := by
          have := hL0_cov x
          rw [<- hu.1, hx] at this
          exact this
        exact And.intro hmem (And.intro (decide_eq_true hu.1) (@decide_eq_true _ (decFac u) (Exists.intro x hx)))

-- Helper: `List.ofFn f` is duplicate-free when `f` is injective.
private theorem nodup_ofFn_of_inj_local {beta : Type} :
    forall {n : Nat} (f : Fin n -> beta),
      (forall i j : Fin n, f i = f j -> i = j) -> (List.ofFn f).Nodup
  | 0, _, _ => List.nodup_nil
  | n + 1, f, hinj => by
    rw [List.ofFn_succ, List.nodup_cons]
    refine And.intro ?_ (nodup_ofFn_of_inj_local (fun i : Fin n => f i.succ)
      (fun i j hij => Fin.succ_inj.mp (hinj i.succ j.succ hij)))
    intro hmem
    rw [List.mem_ofFn] at hmem
    cases hmem with
    | intro i hi =>
      have hval := congrArg Fin.val (hinj i.succ (Fin.mk 0 (Nat.zero_lt_succ n)) hi)
      simp at hval

/-- **Sturmian antipower lower bound (`gamma_i(k) >= k - 1`):**
Any `k`-antipower of block length `d` starting at any index `i` of `fibWord` satisfies `k - 1 <= d`. -/
theorem fibWord_antipower_lower_bound {i k d : Nat} (h : IsKAntipowerAt fibWord i k d) :
    k - 1 <= d := by
  cases fibWord_factor_count_le d with
  | intro L hL =>
    have hL_len := hL.1
    have hL_cov := hL.2
    let f : Fin k -> List Bool := fun a => factor fibWord (i + a.val * d) d
    have hinj : forall a b : Fin k, f a = f b -> a = b := by
      intro a b hab
      apply Classical.byContradiction
      intro hne
      have hval : Ne a.val b.val := fun hv => hne (Fin.ext hv)
      exact h.2 a.val b.val a.isLt b.isLt hval hab
    have hnd : (List.ofFn f).Nodup := nodup_ofFn_of_inj_local f hinj
    have hsub : forall u, Membership.mem (List.ofFn f) u -> Membership.mem L u := by
      intro u hu
      rw [List.mem_ofFn] at hu
      cases hu with
      | intro a ha =>
        rw [<- ha]
        exact hL_cov (i + a.val * d)
    have hle := nodup_length_le_of_subset hnd hsub
    rw [List.length_ofFn, hL_len] at hle
    omega

end PNP.Garg21ZPhiAndFibonacciBeattyCore
