/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Find
import PNP.FiniteSearch

/-!
# Quantum Query Algorithms and the Polynomial Method (Beals–Buhrman–Cleve–Mosca–de Wolf)

This module formalizes the black-box quantum query model and the fundamental lemma of the
polynomial method of Beals, Buhrman, Cleve, Mosca, and de Wolf (*J. ACM* 48(4):778–797, 2001,
`doi:10.1145/502090.502097`; preliminary version *FOCS 1998*).

## Multilinear polynomials on the Boolean cube

A function `p : Assignment n → R` has *degree at most `d`* (`DegLe R p d`) when it can be written
as `p x = ∑_S c_S · ∏_{i ∈ S} x_i` with `c_S = 0` whenever `|S| > d`.  We prove that this notion
is closed under sums, scalar multiples, products (`deg (p · q) ≤ deg p + deg q`, using `x_i² = x_i`
on Boolean inputs), finite products, ring homomorphisms (complex conjugation), real parts, and
substitution of degree-`1` coordinate maps.  Every function on `{0, 1}^n` has degree at most `n`.

## The quantum query model

A `QueryAlgorithm n ι` acts on the finite-dimensional Hilbert space `ι → ℂ` (for the textbook
layout take `ι = Fin (n + 1) × Fin W`, a query register together with a workspace).  It starts in
a basis state, applies the `x`-independent unitaries `U_0, …, U_T` interleaved with `T`
applications of an input-dependent oracle unitary `O_x`, and measures in the computational basis.
The oracle may be any unitary whose matrix entries are degree-`≤ 1` functions of `x`; this
covers both the phase oracle `O_x |i, w⟩ = (-1)^{x_i} |i, w⟩` (`phaseOracle`, proved unitary
here) and the bit-flip oracle `|i, b, w⟩ ↦ |i, b ⊕ x_i, w⟩` (`xorOracle`).

## Main results

* `QueryAlgorithm.state_degLe` (**BBCMW Lemma 4.2**): after `t` queries, every amplitude is a
  complex multilinear polynomial of degree at most `t` in the input bits.
* `QueryAlgorithm.prob_degLe`: every measurement probability after `T` queries is a real
  multilinear polynomial of degree at most `2T`.
* `exactDeg_le_two_mul_of_exact`, `approxDeg_le_two_mul_of_boundedError`,
  `oneSidedDeg_le_two_mul_of_oneSided`, and `zeroError_degrees`: the polynomial lower bounds
  `deg(f) ≤ 2 Q_E(f)`, `deg_{1/3}(f) ≤ 2 Q_2(f)`, and their one-sided and zero-error analogues.

## Scope

The model is the standard black-box model: only the number of oracle calls is counted, while the
`x`-independent unitaries are arbitrary (no gate or time bounds).  Exact degree `deg f` and
approximate degree `approxDeg f` are defined as least witnesses of `DegLe`.
-/

set_option linter.unusedSectionVars false

namespace PNP.BBCMWQuantumQueryPolyCore

open Finset
open PNP.FiniteSearch (Assignment)

/-! ## Section 1: Multilinear polynomials on the Boolean cube -/

section Poly

variable {n : ℕ}

/-- The `0/1` value of a Boolean bit inside a semiring `R`. -/
def bitVal (R : Type*) [Semiring R] (b : Bool) : R := if b then 1 else 0

/-- `bitVal` of `true` is one. -/
@[simp] theorem bitVal_true (R : Type*) [Semiring R] : bitVal R true = 1 := rfl

/-- `bitVal` of `false` is zero. -/
@[simp] theorem bitVal_false (R : Type*) [Semiring R] : bitVal R false = 0 := rfl

/-- `bitVal` commutes with ring homomorphisms. -/
theorem map_bitVal {R R' : Type*} [Semiring R] [Semiring R'] (φ : R →+* R') (b : Bool) :
    φ (bitVal R b) = bitVal R' b := by
  cases b <;> simp

/-- The multilinear monomial `χ_S(x) = ∏_{i ∈ S} x_i` with values in `R`. -/
def mono (R : Type*) [CommSemiring R] (S : Finset (Fin n)) (x : Assignment n) : R :=
  ∏ i ∈ S, bitVal R (x i)

/-- A monomial is the indicator that every bit indexed by `S` is set. -/
theorem mono_eq_ite (R : Type*) [CommSemiring R] (S : Finset (Fin n)) (x : Assignment n) :
    mono R S x = if ∀ i ∈ S, x i = true then 1 else 0 := by
  simp only [mono, bitVal, Finset.prod_boole]
  congr

/-- The empty monomial is the constant one. -/
@[simp] theorem mono_empty (R : Type*) [CommSemiring R] (x : Assignment n) :
    mono R ∅ x = 1 := by
  simp [mono]

/-- Products of monomials are monomials of the union (`x_i² = x_i` on Boolean inputs). -/
theorem mono_mul (R : Type*) [CommSemiring R] (S T : Finset (Fin n)) (x : Assignment n) :
    mono R S x * mono R T x = mono R (S ∪ T) x := by
  rw [mono_eq_ite, mono_eq_ite, mono_eq_ite]
  have hiff : (∀ i ∈ S ∪ T, x i = true) ↔ (∀ i ∈ S, x i = true) ∧ (∀ i ∈ T, x i = true) := by
    constructor
    · intro h
      exact ⟨fun i hi => h i (Finset.mem_union_left _ hi), fun i hi => h i (Finset.mem_union_right _ hi)⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases Finset.mem_union.mp hi with hi | hi
      exacts [h1 i hi, h2 i hi]
  by_cases hS : ∀ i ∈ S, x i = true <;> by_cases hT : ∀ i ∈ T, x i = true
  · rw [ite_eq_left hS, ite_eq_left hT, ite_eq_left (hiff.mpr ⟨hS, hT⟩), mul_one]
  · rw [ite_eq_left hS, ite_eq_right hT, ite_eq_right (fun h => hT (hiff.mp h).2), mul_zero]
  · rw [ite_eq_right hS, ite_eq_left hT, ite_eq_right (fun h => hS (hiff.mp h).1), zero_mul]
  · rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right (fun h => hS (hiff.mp h).1), zero_mul]

/-- Monomials commute with ring homomorphisms. -/
theorem map_mono {R R' : Type*} [CommSemiring R] [CommSemiring R'] (φ : R →+* R')
    (S : Finset (Fin n)) (x : Assignment n) : φ (mono R S x) = mono R' S x := by
  simp [mono, map_prod, map_bitVal]

/-- Real monomials cast to complex monomials. -/
theorem ofReal_mono (S : Finset (Fin n)) (x : Assignment n) :
    ((mono ℝ S x : ℝ) : ℂ) = mono ℂ S x :=
  map_mono Complex.ofRealHom S x

/-- `DegLe R p d`: the function `p` on `{0, 1}^n` is a multilinear polynomial over `R` of degree at
most `d`, i.e. `p x = ∑_S c_S χ_S(x)` with `c_S = 0` whenever `d < |S|`. -/
def DegLe (R : Type*) [CommRing R] (p : Assignment n → R) (d : ℕ) : Prop :=
  ∃ c : Finset (Fin n) → R, (∀ S, d < S.card → c S = 0) ∧ ∀ x, p x = ∑ S, c S * mono R S x

variable {R : Type*} [CommRing R]

/-- `DegLe` respects pointwise equality of functions. -/
theorem DegLe.congr {p q : Assignment n → R} {d : ℕ} (hq : DegLe R q d) (h : ∀ x, p x = q x) :
    DegLe R p d := by
  obtain ⟨c, hc, hrep⟩ := hq
  exact ⟨c, hc, fun x => (h x).trans (hrep x)⟩

/-- `DegLe` is monotone in the degree bound. -/
theorem DegLe.mono_deg {p : Assignment n → R} {d e : ℕ} (hp : DegLe R p d) (hde : d ≤ e) :
    DegLe R p e := by
  obtain ⟨c, hc, hrep⟩ := hp
  exact ⟨c, fun S hS => hc S (lt_of_le_of_lt hde hS), hrep⟩

/-- A scalar multiple of a monomial `a · χ_S` has degree at most `|S|`. -/
theorem degLe_smul_mono (a : R) (S : Finset (Fin n)) :
    DegLe R (fun x => a * mono R S x) S.card := by
  refine ⟨fun T => if T = S then a else 0, fun T hT => ?_, fun x => ?_⟩
  · have : T ≠ S := by
      rintro rfl
      exact lt_irrefl _ hT
    simp [this]
  · simp

/-- Constant functions have degree `0`. -/
theorem degLe_const (a : R) : DegLe R (fun _ : Assignment n => a) 0 :=
  (degLe_smul_mono a ∅).congr (fun x => by simp)

/-- A single bit `x_i` has degree at most `1`. -/
theorem degLe_bit (i : Fin n) : DegLe R (fun x => bitVal R (x i)) 1 :=
  (degLe_smul_mono (1 : R) {i}).congr (fun x => by simp [mono])

/-- Sums of degree-`≤ d` functions have degree at most `d`. -/
theorem DegLe.add {p q : Assignment n → R} {d : ℕ} (hp : DegLe R p d) (hq : DegLe R q d) :
    DegLe R (fun x => p x + q x) d := by
  obtain ⟨a, ha, hpa⟩ := hp
  obtain ⟨b, hb, hqb⟩ := hq
  refine ⟨fun S => a S + b S, fun S hS => by simp [ha S hS, hb S hS], fun x => ?_⟩
  dsimp only
  rw [hpa x, hqb x, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- Scalar multiples preserve the degree bound. -/
theorem DegLe.const_mul {p : Assignment n → R} {d : ℕ} (hp : DegLe R p d) (a : R) :
    DegLe R (fun x => a * p x) d := by
  obtain ⟨c, hc, hrep⟩ := hp
  refine ⟨fun S => a * c S, fun S hS => by simp [hc S hS], fun x => ?_⟩
  dsimp only
  rw [hrep x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- Negation preserves the degree bound. -/
theorem DegLe.neg {p : Assignment n → R} {d : ℕ} (hp : DegLe R p d) :
    DegLe R (fun x => -p x) d :=
  (hp.const_mul (-1)).congr (fun x => by ring)

/-- Differences of degree-`≤ d` functions have degree at most `d`. -/
theorem DegLe.sub {p q : Assignment n → R} {d : ℕ} (hp : DegLe R p d) (hq : DegLe R q d) :
    DegLe R (fun x => p x - q x) d :=
  (hp.add hq.neg).congr (fun x => by ring)

/-- The zero function has every degree bound. -/
theorem degLe_zero_fun (d : ℕ) : DegLe R (fun _ : Assignment n => (0 : R)) d :=
  ((degLe_const (0 : R)).mono_deg (Nat.zero_le d))

/-- Finite sums of degree-`≤ d` functions have degree at most `d`. -/
theorem DegLe.sum {ι : Type*} (s : Finset ι) {p : ι → Assignment n → R} {d : ℕ}
    (hp : ∀ i ∈ s, DegLe R (p i) d) : DegLe R (fun x => ∑ i ∈ s, p i x) d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (degLe_zero_fun d).congr (fun x => by simp)
  | insert j s hj ih =>
      have hj' := hp j (Finset.mem_insert_self j s)
      have hs := ih fun i hi => hp i (Finset.mem_insert_of_mem hi)
      exact (hj'.add hs).congr (fun x => Finset.sum_insert hj)

/-- **Product rule for degrees:** `deg (p · q) ≤ deg p + deg q` on the Boolean cube. -/
theorem DegLe.mul {p q : Assignment n → R} {d e : ℕ} (hp : DegLe R p d) (hq : DegLe R q e) :
    DegLe R (fun x => p x * q x) (d + e) := by
  classical
  obtain ⟨a, ha, hpa⟩ := hp
  obtain ⟨b, hb, hqb⟩ := hq
  have hterm : ∀ S T : Finset (Fin n),
      DegLe R (fun x => (a S * b T) * mono R (S ∪ T) x) (d + e) := by
    intro S T
    by_cases hS : d < S.card
    · exact (degLe_zero_fun (d + e)).congr (fun x => by simp [ha S hS])
    by_cases hT : e < T.card
    · exact (degLe_zero_fun (d + e)).congr (fun x => by simp [hb T hT])
    refine (degLe_smul_mono (a S * b T) (S ∪ T)).mono_deg ?_
    exact (Finset.card_union_le S T).trans (by omega)
  have hsum := DegLe.sum (Finset.univ : Finset (Finset (Fin n)))
    (fun S _ => DegLe.sum (Finset.univ : Finset (Finset (Fin n)))
      (fun T _ => hterm S T))
  refine hsum.congr (fun x => ?_)
  rw [hpa x, hqb x, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  rw [← mono_mul]
  ring

/-- **Finite product rule:** a product of functions of degrees `≤ d_i` has degree `≤ ∑ d_i`. -/
theorem DegLe.prod {ι : Type*} (s : Finset ι) {p : ι → Assignment n → R} {d : ι → ℕ}
    (hp : ∀ i ∈ s, DegLe R (p i) (d i)) :
    DegLe R (fun x => ∏ i ∈ s, p i x) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (degLe_const (1 : R)).congr (fun x => by simp)
  | insert j s hj ih =>
      have hj' := hp j (Finset.mem_insert_self j s)
      have hs := ih fun i hi => hp i (Finset.mem_insert_of_mem hi)
      refine ((hj'.mul hs).congr (fun x => Finset.prod_insert hj)).mono_deg ?_
      rw [Finset.sum_insert hj]

/-- Ring homomorphisms (e.g. complex conjugation) preserve the degree bound. -/
theorem DegLe.map {R' : Type*} [CommRing R'] (φ : R →+* R') {p : Assignment n → R} {d : ℕ}
    (hp : DegLe R p d) : DegLe R' (fun x => φ (p x)) d := by
  obtain ⟨c, hc, hrep⟩ := hp
  refine ⟨fun S => φ (c S), fun S hS => by simp [hc S hS], fun x => ?_⟩
  dsimp only
  rw [hrep x, map_sum]
  exact Finset.sum_congr rfl fun S _ => by rw [map_mul, map_mono]

/-- The negated bit `1 - x_i` has degree at most `1`. -/
theorem degLe_not_bit (i : Fin n) : DegLe R (fun x => bitVal R (!x i)) 1 :=
  (((degLe_const (1 : R)).mono_deg (Nat.zero_le 1)).sub (degLe_bit i)).congr
    (fun x => by cases x i <;> simp)

/-- Every function on `{0, 1}^n` is a multilinear polynomial of degree at most `n`. -/
theorem degLe_univ (p : Assignment n → R) : DegLe R p n := by
  classical
  have hind : ∀ z : Assignment n, DegLe R
      (fun x => ∏ i : Fin n, (if z i then bitVal R (x i) else bitVal R (!x i)))
      (∑ _i : Fin n, 1) := by
    intro z
    refine DegLe.prod Finset.univ fun i _ => ?_
    by_cases hz : z i
    · exact (degLe_bit i).congr (fun x => by simp [hz])
    · exact (degLe_not_bit i).congr (fun x => by simp [hz])
  have hsum := DegLe.sum (Finset.univ : Finset (Assignment n))
    (fun z _ => (hind z).const_mul (p z))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  refine hsum.congr (fun x => ?_)
  have hprod : ∀ z : Assignment n,
      (∏ i : Fin n, (if z i then bitVal R (x i) else bitVal R (!x i))) =
        if z = x then 1 else 0 := by
    intro z
    by_cases hzx : z = x
    · subst hzx
      refine (Finset.prod_eq_one fun i _ => ?_).trans (by simp)
      cases z i <;> simp
    · obtain ⟨i, hi⟩ : ∃ i, z i ≠ x i := by
        by_contra h
        push Not at h
        exact hzx (funext h)
      rw [ite_eq_right hzx]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hz : z i <;> cases hx : x i <;> simp_all
  simp only [hprod, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Substitution of degree-`≤ 1` Boolean coordinate maps does not increase degree: if
`φ : Assignment k → Assignment n` has every coordinate `y ↦ φ(y)_j` of degree `≤ 1`, then
`p ∘ φ` has degree at most the degree of `p`. -/
theorem DegLe.comp {k : ℕ} {p : Assignment n → R} {d : ℕ} (hp : DegLe R p d)
    (φ : Assignment k → Assignment n)
    (hφ : ∀ j, DegLe R (fun y => bitVal R (φ y j)) 1) :
    DegLe R (fun y => p (φ y)) d := by
  classical
  obtain ⟨c, hc, hrep⟩ := hp
  have hterm : ∀ S : Finset (Fin n), DegLe R (fun y => c S * mono R S (φ y)) d := by
    intro S
    by_cases hS : d < S.card
    · exact (degLe_zero_fun d).congr (fun y => by simp [hc S hS])
    have hm : DegLe R (fun y => mono R S (φ y)) (∑ _j ∈ S, 1) :=
      DegLe.prod S fun j _ => hφ j
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hm
    exact (hm.const_mul (c S)).mono_deg (by omega)
  exact (DegLe.sum Finset.univ fun S _ => hterm S).congr (fun y => hrep (φ y))

/-- Real parts of complex polynomials of degree `≤ d` are real polynomials of degree `≤ d`. -/
theorem DegLe.re {p : Assignment n → ℂ} {d : ℕ} (hp : DegLe ℂ p d) :
    DegLe ℝ (fun x => (p x).re) d := by
  obtain ⟨c, hc, hrep⟩ := hp
  refine ⟨fun S => (c S).re, fun S hS => by simp [hc S hS], fun x => ?_⟩
  dsimp only
  rw [hrep x, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← ofReal_mono, Complex.re_mul_ofReal]

/-- Real polynomials of degree `≤ d` are complex polynomials of degree `≤ d`. -/
theorem DegLe.ofReal {p : Assignment n → ℝ} {d : ℕ} (hp : DegLe ℝ p d) :
    DegLe ℂ (fun x => (p x : ℂ)) d :=
  hp.map Complex.ofRealHom

end Poly

/-! ## Section 2: Exact, approximate, and one-sided polynomial degree -/

section Degrees

variable {n : ℕ}

/-- `f` is exactly represented by a real multilinear polynomial of degree at most `d`. -/
def ExactDegLe (f : Assignment n → Bool) (d : ℕ) : Prop :=
  DegLe ℝ (fun x => bitVal ℝ (f x)) d

/-- `f` is `ε`-approximated pointwise by a real multilinear polynomial of degree at most `d`. -/
def ApproxDegLe (f : Assignment n → Bool) (ε : ℝ) (d : ℕ) : Prop :=
  ∃ p : Assignment n → ℝ, DegLe ℝ p d ∧ ∀ x, |p x - bitVal ℝ (f x)| ≤ ε

/-- `f` has a one-sided (nondeterministic-style) representing polynomial of degree at most `d`:
it vanishes exactly on the zeros of `f` and is at least `1/2` on the ones of `f`. -/
def OneSidedDegLe (f : Assignment n → Bool) (d : ℕ) : Prop :=
  ∃ p : Assignment n → ℝ, DegLe ℝ p d ∧
    ∀ x, (f x = false → p x = 0) ∧ (f x = true → 1 / 2 ≤ p x)

/-- Exact representations exist at degree `n`. -/
theorem exactDegLe_univ (f : Assignment n → Bool) : ExactDegLe f n :=
  degLe_univ _

/-- An exact representation is an `ε`-approximation for every `ε ≥ 0`. -/
theorem ExactDegLe.approx {f : Assignment n → Bool} {d : ℕ} (h : ExactDegLe f d) {ε : ℝ}
    (hε : 0 ≤ ε) : ApproxDegLe f ε d :=
  ⟨_, h, fun x => by simpa using hε⟩

/-- The exact polynomial degree `deg(f)`: the least `d` with `ExactDegLe f d`. -/
noncomputable def exactDeg (f : Assignment n → Bool) : ℕ := by
  classical
  exact Nat.find ⟨n, exactDegLe_univ f⟩

/-- The bounded-error approximate degree `deg_{1/3}(f)`: the least `d` with a `1/3`-approximating
polynomial of degree `d`. -/
noncomputable def approxDeg (f : Assignment n → Bool) : ℕ := by
  classical
  exact Nat.find ⟨n, (exactDegLe_univ f).approx (by norm_num : (0 : ℝ) ≤ 1 / 3)⟩

/-- `exactDeg f` is attained. -/
theorem exactDegLe_exactDeg (f : Assignment n → Bool) : ExactDegLe f (exactDeg f) := by
  classical
  unfold exactDeg
  exact Nat.find_spec ⟨n, exactDegLe_univ f⟩

/-- `exactDeg f` is a lower bound on every exact representation degree. -/
theorem exactDeg_le {f : Assignment n → Bool} {d : ℕ} (h : ExactDegLe f d) : exactDeg f ≤ d := by
  classical
  unfold exactDeg
  exact Nat.find_min' _ h

/-- `approxDeg f` is attained. -/
theorem approxDegLe_approxDeg (f : Assignment n → Bool) :
    ApproxDegLe f (1 / 3) (approxDeg f) := by
  classical
  unfold approxDeg
  exact Nat.find_spec ⟨n, (exactDegLe_univ f).approx (by norm_num : (0 : ℝ) ≤ 1 / 3)⟩

/-- `approxDeg f` is a lower bound on every `1/3`-approximation degree. -/
theorem approxDeg_le {f : Assignment n → Bool} {d : ℕ} (h : ApproxDegLe f (1 / 3) d) :
    approxDeg f ≤ d := by
  classical
  unfold approxDeg
  exact Nat.find_min' _ h

/-- Approximate degree never exceeds exact degree. -/
theorem approxDeg_le_exactDeg (f : Assignment n → Bool) : approxDeg f ≤ exactDeg f :=
  approxDeg_le ((exactDegLe_exactDeg f).approx (by norm_num))

/-- Exact degree never exceeds the number of variables. -/
theorem exactDeg_le_n (f : Assignment n → Bool) : exactDeg f ≤ n :=
  exactDeg_le (exactDegLe_univ f)

end Degrees

/-! ## Section 3: The black-box quantum query model -/

section Quantum

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A quantum query algorithm on the state space `ι → ℂ` making `T` queries to `x ∈ {0, 1}^n`.
It applies `U_0`, then `O_x`, `U_1`, `O_x`, `U_2`, …, `O_x`, `U_T` to the initial basis state.
The oracle `O_x` is any unitary whose entries are degree-`≤ 1` functions of `x`. -/
structure QueryAlgorithm (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  -- The number of oracle queries.
  T : ℕ
  -- The input-independent unitaries `U_0, U_1, …` (only `U_0, …, U_T` are used).
  U : ℕ → Matrix ι ι ℂ
  -- Each `U_t` is unitary.
  U_unitary : ∀ t, U t ∈ Matrix.unitaryGroup ι ℂ
  -- The input-dependent oracle unitary `O_x`.
  oracle : Assignment n → Matrix ι ι ℂ
  -- Each `O_x` is unitary.
  oracle_unitary : ∀ x, oracle x ∈ Matrix.unitaryGroup ι ℂ
  -- Every entry of `O_x` is a multilinear polynomial of degree at most `1` in `x`.
  oracle_degLe : ∀ s r, DegLe ℂ (fun x => oracle x s r) 1
  -- The initial computational-basis state.
  init : ι

namespace QueryAlgorithm

variable (A : QueryAlgorithm n ι)

/-- The state after `t` queries: `ψ_0 = U_0 |init⟩` and `ψ_{t+1} = U_{t+1} O_x ψ_t`. -/
def state (x : Assignment n) : ℕ → ι → ℂ
  | 0 => (A.U 0).mulVec (Pi.single A.init 1)
  | t + 1 => (A.U (t + 1)).mulVec ((A.oracle x).mulVec (state x t))

/-- The probability that a final computational-basis measurement lands in `S`:
`∑_{s ∈ S} |α_s(x)|²`, where `α_s(x)` are the amplitudes after all `T` queries. -/
def prob (x : Assignment n) (S : Finset ι) : ℝ :=
  ∑ s ∈ S, Complex.normSq (A.state x A.T s)

/-- **BBCMW Lemma 4.2 (amplitudes are low-degree polynomials).** After `t` queries every amplitude
`α_s(x)` is a complex multilinear polynomial in `x` of degree at most `t`. -/
theorem state_degLe : ∀ (t : ℕ) (s : ι), DegLe ℂ (fun x => A.state x t s) t
  | 0, s => (degLe_const ((A.U 0).mulVec (Pi.single A.init 1) s)).congr (fun _ => rfl)
  | t + 1, s => by
      have hv : ∀ r, DegLe ℂ (fun x => (A.oracle x).mulVec (A.state x t) r) (1 + t) := by
        intro r
        refine (DegLe.sum Finset.univ
          (fun r' _ => (A.oracle_degLe r r').mul (state_degLe t r'))).congr (fun x => ?_)
        simp [Matrix.mulVec, dotProduct]
      have hsum := DegLe.sum Finset.univ (fun r _ => (hv r).const_mul (A.U (t + 1) s r))
      refine (hsum.mono_deg (by omega)).congr (fun x => ?_)
      simp [state, Matrix.mulVec, dotProduct]

/-- `|z|² = Re (z · conj z)`. -/
theorem normSq_eq_re_mul_conj (z : ℂ) : Complex.normSq z = (z * (starRingEnd ℂ) z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re]

/-- **BBCMW Lemma 4.2, probability form.** Every measurement probability after `T` queries is a
real multilinear polynomial in `x` of degree at most `2T`. -/
theorem prob_degLe (S : Finset ι) : DegLe ℝ (fun x => A.prob x S) (2 * A.T) := by
  have hs : ∀ s ∈ S, DegLe ℝ (fun x => Complex.normSq (A.state x A.T s)) (2 * A.T) := by
    intro s _
    have hm := (A.state_degLe A.T s).mul ((A.state_degLe A.T s).map (starRingEnd ℂ))
    refine (hm.re.mono_deg (by omega)).congr (fun x => ?_)
    exact normSq_eq_re_mul_conj _
  exact (DegLe.sum S hs).congr (fun x => rfl)

/-- The squared Euclidean norm `∑_s |v_s|²` written as the complex number `star v ⬝ᵥ v`. -/
theorem sum_normSq_eq (v : ι → ℂ) :
    ((∑ s, Complex.normSq (v s) : ℝ) : ℂ) = star v ⬝ᵥ v := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

/-- Unitary matrices preserve the squared Euclidean norm. -/
theorem sum_normSq_unitary_mulVec {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    (v : ι → ℂ) : ∑ s, Complex.normSq (W.mulVec v s) = ∑ s, Complex.normSq (v s) := by
  have h1 : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  apply Complex.ofReal_injective
  rw [sum_normSq_eq, sum_normSq_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose, h1, Matrix.one_mulVec]

/-- The state after `t` queries is a unit vector. -/
theorem state_norm (x : Assignment n) : ∀ t, ∑ s, Complex.normSq (A.state x t s) = 1
  | 0 => by
      rw [state, sum_normSq_unitary_mulVec (A.U_unitary 0)]
      rw [Finset.sum_eq_single A.init (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
  | t + 1 => by
      rw [state, sum_normSq_unitary_mulVec (A.U_unitary (t + 1)),
        sum_normSq_unitary_mulVec (A.oracle_unitary x), state_norm x t]

/-- Measurement probabilities are nonnegative. -/
theorem prob_nonneg (x : Assignment n) (S : Finset ι) : 0 ≤ A.prob x S :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Measurement probabilities are at most `1`. -/
theorem prob_le_one (x : Assignment n) (S : Finset ι) : A.prob x S ≤ 1 := by
  calc A.prob x S ≤ ∑ s, Complex.normSq (A.state x A.T s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun s _ _ => Complex.normSq_nonneg _)
    _ = 1 := A.state_norm x A.T

/-- Measuring every outcome has probability one. -/
theorem prob_univ (x : Assignment n) : A.prob x Finset.univ = 1 :=
  A.state_norm x A.T

end QueryAlgorithm

/-! ### Standard oracles -/

/-- The phase of the phase oracle on basis state `s`, where `q s` is the contents of the query
register (`none` for the "no query" value `i = n`): `(-1)^{x_i}` if `q s = some i`, else `1`. -/
def phaseSign (q : ι → Option (Fin n)) (x : Assignment n) (s : ι) : ℂ :=
  match q s with
  | none => 1
  | some i => if x i then -1 else 1

/-- The phase oracle `O_x |s⟩ = (-1)^{x_{q(s)}} |s⟩` (identity when `q s = none`). -/
def phaseOracle (q : ι → Option (Fin n)) (x : Assignment n) : Matrix ι ι ℂ :=
  Matrix.diagonal (phaseSign q x)

/-- Each phase has unit modulus: `conj σ · σ = 1`. -/
theorem star_phaseSign_mul (q : ι → Option (Fin n)) (x : Assignment n) (s : ι) :
    star (phaseSign q x s) * phaseSign q x s = 1 := by
  unfold phaseSign
  rcases q s with _ | i
  · simp
  · cases h : x i <;> simp [h]

/-- The phase oracle is unitary. -/
theorem phaseOracle_unitary (q : ι → Option (Fin n)) (x : Assignment n) :
    phaseOracle q x ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  unfold phaseOracle
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext s
  exact star_phaseSign_mul q x s

/-- Each phase is a degree-`≤ 1` function of `x`. -/
theorem phaseSign_degLe (q : ι → Option (Fin n)) (s : ι) :
    DegLe ℂ (fun x => phaseSign q x s) 1 := by
  unfold phaseSign
  rcases q s with _ | i
  · exact (degLe_const (1 : ℂ)).mono_deg (Nat.zero_le 1)
  · refine (((degLe_const (1 : ℂ)).mono_deg (Nat.zero_le 1)).sub
      ((degLe_bit (R := ℂ) i).const_mul 2)).congr (fun x => ?_)
    cases h : x i <;> norm_num [h]

/-- Every entry of the phase oracle is a degree-`≤ 1` function of `x`. -/
theorem phaseOracle_degLe (q : ι → Option (Fin n)) (s r : ι) :
    DegLe ℂ (fun x => phaseOracle q x s r) 1 := by
  by_cases h : s = r
  · subst h
    exact (phaseSign_degLe q s).congr (fun x => by simp [phaseOracle])
  · exact (degLe_zero_fun 1).congr (fun x => by simp [phaseOracle, h])

/-- The query bit `x_{q(s)}` read by the bit-flip oracle (`false` when `q s = none`). -/
def queryBit (q : ι → Option (Fin n)) (x : Assignment n) (s : ι) : Bool :=
  match q s with
  | none => false
  | some i => x i

/-- The bit-flip oracle `|i, b, w⟩ ↦ |i, b ⊕ x_i, w⟩`, presented as the permutation matrix of
`s ↦ flip s` on the basis states whose query bit is set (`flip` toggles the answer bit). -/
def xorOracle (q : ι → Option (Fin n)) (flip : ι → ι) (x : Assignment n) : Matrix ι ι ℂ :=
  fun s r => if queryBit q x r then (if s = flip r then 1 else 0) else (if s = r then 1 else 0)

/-- Every entry of the bit-flip oracle is a degree-`≤ 1` function of `x`. -/
theorem xorOracle_degLe (q : ι → Option (Fin n)) (flip : ι → ι) (s r : ι) :
    DegLe ℂ (fun x => xorOracle q flip x s r) 1 := by
  unfold xorOracle queryBit
  rcases q r with _ | i
  · exact (degLe_const _).mono_deg (Nat.zero_le 1)
  · refine (((degLe_const (if s = r then (1 : ℂ) else 0)).mono_deg (Nat.zero_le 1)).add
      ((degLe_bit (R := ℂ) i).const_mul
        ((if s = flip r then (1 : ℂ) else 0) - (if s = r then 1 else 0)))).congr (fun x => ?_)
    cases h : x i <;> simp [h]

/-- The bit-flip oracle is unitary when `flip` is an involution preserving the query register. -/
theorem xorOracle_unitary (q : ι → Option (Fin n)) (flip : ι → ι)
    (hflip : Function.Involutive flip) (hq : ∀ s, q (flip s) = q s) (x : Assignment n) :
    xorOracle q flip x ∈ Matrix.unitaryGroup ι ℂ := by
  classical
  let σ : ι → ι := fun r => if queryBit q x r then flip r else r
  have hb : ∀ r, queryBit q x (flip r) = queryBit q x r := fun r => by
    simp only [queryBit, hq]
  have hσ : Function.Involutive σ := by
    intro r
    by_cases h : queryBit q x r
    · simp [σ, h, hb, hflip r]
    · simp [σ, h]
  have hO : ∀ s r, xorOracle q flip x s r = if s = σ r then 1 else 0 := by
    intro s r
    by_cases h : queryBit q x r <;> simp [xorOracle, σ, h]
  rw [Matrix.mem_unitaryGroup_iff']
  ext r r'
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, hO]
  have : ∀ s, star (if s = σ r then (1 : ℂ) else 0) * (if s = σ r' then 1 else 0) =
      if s = σ r then (if σ r = σ r' then 1 else 0) else 0 := by
    intro s
    by_cases h1 : s = σ r
    · subst h1
      simp
    · simp [h1]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hrr : r = r'
  · subst hrr
    simp
  · have : σ r ≠ σ r' := fun h => hrr (hσ.injective h)
    simp [this, hrr]

/-! ### Success criteria and query complexity -/

namespace QueryAlgorithm

variable (A : QueryAlgorithm n ι)

/-- `A` computes `f` exactly: the acceptance probability is `f(x) ∈ {0, 1}`. -/
def ComputesExactly (acc : Finset ι) (f : Assignment n → Bool) : Prop :=
  ∀ x, A.prob x acc = bitVal ℝ (f x)

/-- `A` computes `f` with bounded error `1/3`. -/
def ComputesBoundedError (acc : Finset ι) (f : Assignment n → Bool) : Prop :=
  ∀ x, |A.prob x acc - bitVal ℝ (f x)| ≤ 1 / 3

/-- `A` computes `f` with one-sided error: never accepts zeros, accepts ones w.p. `≥ 1/2`. -/
def ComputesOneSided (acc : Finset ι) (f : Assignment n → Bool) : Prop :=
  ∀ x, (f x = false → A.prob x acc = 0) ∧ (f x = true → 1 / 2 ≤ A.prob x acc)

/-- `A` computes `f` with zero error: outcome set `acc₁` ("answer 1") and `acc₀` ("answer 0"); the
wrong answer is never output and the right answer appears with probability at least `1/2`. -/
def ComputesZeroError (acc₁ acc₀ : Finset ι) (f : Assignment n → Bool) : Prop :=
  ∀ x, (f x = true → A.prob x acc₀ = 0 ∧ 1 / 2 ≤ A.prob x acc₁) ∧
    (f x = false → A.prob x acc₁ = 0 ∧ 1 / 2 ≤ A.prob x acc₀)

end QueryAlgorithm

/-- `Q_E(f) ≤ T`: some `T`-query quantum algorithm computes `f` exactly. -/
def QELe (f : Assignment n → Bool) (T : ℕ) : Prop :=
  ∃ (m : ℕ) (A : QueryAlgorithm n (Fin m)) (acc : Finset (Fin m)),
    A.T ≤ T ∧ A.ComputesExactly acc f

/-- `Q_2(f) ≤ T`: some `T`-query quantum algorithm computes `f` with error at most `1/3`. -/
def Q2Le (f : Assignment n → Bool) (T : ℕ) : Prop :=
  ∃ (m : ℕ) (A : QueryAlgorithm n (Fin m)) (acc : Finset (Fin m)),
    A.T ≤ T ∧ A.ComputesBoundedError acc f

/-- `Q_1(f) ≤ T`: some `T`-query quantum algorithm computes `f` with one-sided error. -/
def Q1Le (f : Assignment n → Bool) (T : ℕ) : Prop :=
  ∃ (m : ℕ) (A : QueryAlgorithm n (Fin m)) (acc : Finset (Fin m)),
    A.T ≤ T ∧ A.ComputesOneSided acc f

/-- `Q_0(f) ≤ T`: some `T`-query quantum algorithm computes `f` with zero error. -/
def Q0Le (f : Assignment n → Bool) (T : ℕ) : Prop :=
  ∃ (m : ℕ) (A : QueryAlgorithm n (Fin m)) (acc₁ acc₀ : Finset (Fin m)),
    A.T ≤ T ∧ A.ComputesZeroError acc₁ acc₀ f

/-- An exact `T`-query algorithm yields an exact representing polynomial of degree `≤ 2T`. -/
theorem exactDegLe_of_computesExactly {A : QueryAlgorithm n ι} {acc : Finset ι}
    {f : Assignment n → Bool} (h : A.ComputesExactly acc f) : ExactDegLe f (2 * A.T) :=
  (A.prob_degLe acc).congr (fun x => (h x).symm)

/-- A bounded-error `T`-query algorithm yields a `1/3`-approximating polynomial of degree
`≤ 2T`. -/
theorem approxDegLe_of_computesBoundedError {A : QueryAlgorithm n ι} {acc : Finset ι}
    {f : Assignment n → Bool} (h : A.ComputesBoundedError acc f) :
    ApproxDegLe f (1 / 3) (2 * A.T) :=
  ⟨_, A.prob_degLe acc, h⟩

/-- A one-sided `T`-query algorithm yields a one-sided polynomial of degree `≤ 2T`. -/
theorem oneSidedDegLe_of_computesOneSided {A : QueryAlgorithm n ι} {acc : Finset ι}
    {f : Assignment n → Bool} (h : A.ComputesOneSided acc f) : OneSidedDegLe f (2 * A.T) :=
  ⟨_, A.prob_degLe acc, h⟩

/-- **Exact quantum lower bound** `deg(f) ≤ 2 Q_E(f)`. -/
theorem exactDeg_le_two_mul_of_exact {f : Assignment n → Bool} {T : ℕ} (h : QELe f T) :
    exactDeg f ≤ 2 * T := by
  obtain ⟨m, A, acc, hT, hA⟩ := h
  exact (exactDeg_le (exactDegLe_of_computesExactly hA)).trans (by omega)

/-- **Bounded-error quantum lower bound** `deg_{1/3}(f) ≤ 2 Q_2(f)`. -/
theorem approxDeg_le_two_mul_of_boundedError {f : Assignment n → Bool} {T : ℕ}
    (h : Q2Le f T) : approxDeg f ≤ 2 * T := by
  obtain ⟨m, A, acc, hT, hA⟩ := h
  exact (approxDeg_le (approxDegLe_of_computesBoundedError hA)).trans (by omega)

/-- **One-sided quantum lower bound:** `Q_1(f) ≤ T` gives a one-sided polynomial of degree
`≤ 2T`. -/
theorem oneSidedDeg_le_two_mul_of_oneSided {f : Assignment n → Bool} {T : ℕ} (h : Q1Le f T) :
    OneSidedDegLe f (2 * T) := by
  obtain ⟨m, A, acc, hT, hA⟩ := h
  obtain ⟨p, hp, hpf⟩ := oneSidedDegLe_of_computesOneSided hA
  exact ⟨p, hp.mono_deg (by omega), hpf⟩

/-- **Zero-error quantum lower bound:** `Q_0(f) ≤ T` gives one-sided polynomials of degree
`≤ 2T` for both `f` and its negation. -/
theorem zeroError_degrees {f : Assignment n → Bool} {T : ℕ} (h : Q0Le f T) :
    OneSidedDegLe f (2 * T) ∧ OneSidedDegLe (fun x => !f x) (2 * T) := by
  obtain ⟨m, A, acc₁, acc₀, hT, hA⟩ := h
  refine ⟨⟨_, (A.prob_degLe acc₁).mono_deg (by omega), fun x => ⟨fun hf => ?_, fun hf => ?_⟩⟩,
    ⟨_, (A.prob_degLe acc₀).mono_deg (by omega), fun x => ⟨fun hf => ?_, fun hf => ?_⟩⟩⟩
  · exact ((hA x).2 hf).1
  · exact ((hA x).1 hf).2
  · have hf' : f x = true := by simpa using hf
    exact ((hA x).1 hf').1
  · have hf' : f x = false := by simpa using hf
    exact ((hA x).2 hf').2

/-- Exact algorithms are bounded-error algorithms, so `Q_2(f) ≤ Q_E(f)`. -/
theorem q2Le_of_qELe {f : Assignment n → Bool} {T : ℕ} (h : QELe f T) : Q2Le f T := by
  obtain ⟨m, A, acc, hT, hA⟩ := h
  exact ⟨m, A, acc, hT, fun x => by rw [hA x]; norm_num⟩

end Quantum

end PNP.BBCMWQuantumQueryPolyCore
