/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CompositeModulusPolynomialCore
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complex Modular Polynomial Representations & Prime-Power Degree Walls (Barrington–Straubing 1994)

This module establishes the foundational polynomial representation framework of David A. Mix
Barrington and Howard Straubing (*Comput. Complex.* 4(4):325–338, 1994, *"Complex Polynomials
and Circuit Lower Bounds for Modular Counting"*):

1. **Modular Polynomial Representations & Multilinear Reduction (`Section 1`):**
   - Defines weak (`WeakModPolyRep`), strong (`StrongModPolyRep`), and zero-set-accepting
     (`ZeroSetWeakModPolyRep`) polynomial representations of Boolean functions modulo `m`,
     alongside integer (`IntMLPoly`) and complex (`ComplexMLPoly`) multilinear polynomials.
   - Proves that multilinear reduction `mvPolyToMultilinear` (reducing any `MvPolynomial` modulo
     `x_i^2 = x_i`) preserves evaluation on `{0, 1}^n` and never increases total degree.
   - Constructs the Boolean input-complement involution `complementInputsPoly` (`x_i ↦ 1 - x_i`),
     proving exact degree preservation and exact duality between `OR_n` and `NAND_n` (and
     zero-set `AND_n`), contrasted with the exact degree-`n` wall for zero-at-false weak
     representations of `AND_n` modulo every `m ≥ 2`.
2. **Complex Roots of Unity & Exponential-Sum Representations (`Section 2`):**
   - Defines `modRoot m := Complex.exp (2 * Real.pi * Complex.I / m)` (`ω_m = exp(2πi / m)`),
     proving unit norm, `m`-th power unity, exact divisibility characterization
     `modRoot m ^ (a : ℤ) = 1 ↔ (m : ℤ) ∣ a`, and geometric-sum orthogonality.
   - Proves exact equivalence `weakModPolyRep_iff_complexExpModRep` between weak `ZMod m`
     polynomial representations and Barrington–Straubing complex exponential representations
     `f(x) = false ↔ ω_m^{P(x)} = 1`, together with integer-to-`ZMod m` projection invariance
     and exact Möbius interpolation into `ComplexMLPoly n`.
3. **Prime-Field & Prime-Power Linear Degree Lower Bounds (`Section 3`):**
   - Proves direct Fermat lifting `fermat_lift_weakRep_to_strongRep` (`P^{p-1}` over `ZMod p`).
   - Proves `bs94_prime_mod_or_and_degree_lb` (`⌈n / (p - 1)⌉` for prime `p`) and
     `bs94_prime_power_and_degree_lb` (`⌈n / (p ^ k - 1)⌉` for every prime power `p ^ k`),
     covering `OR_n`, `NAND_n`, zero-set `AND_n`, zero-at-false `AND_n`, and strong reps.
-/

namespace PNP.BS94ComplexModPolyCore

open PNP.ModularBoundedArith
open PNP.CompositeModulusPolynomialCore
open scoped BigOperators

/-! ## Section 1: Modular Polynomial Representations, Multilinear Reduction, & Polarity Duality -/

/-- Multilinear polynomial over `ℤ` in `n` Boolean variables. -/
abbrev IntMLPoly (n : Nat) := MultilinearPoly Int n

/-- Multilinear polynomial over `ℂ` in `n` Boolean variables. -/
abbrev ComplexMLPoly (n : Nat) := MultilinearPoly ℂ n

/-- Evaluate a multilinear polynomial over an arbitrary commutative ring `R` on a Boolean vector
`x : Fin n → Bool` via `boolVecToRing`. -/
def evalBoolPoly {R : Type*} [CommRing R] {n : Nat} (P : MultilinearPoly R n)
    (x : Fin n → Bool) : R :=
  MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x)

/-- Reduce an integer multilinear polynomial modulo `m` to a `ZModMLPoly m n`. -/
def intToZModMLPoly (m : Nat) {n : Nat} (P : IntMLPoly n) : ZModMLPoly m n :=
  MultilinearPoly.mapRingHom (Int.castRingHom (ZMod m)) P

/-- Degree bound is preserved when reducing an `IntMLPoly` modulo `m`. -/
theorem degLe_intToZModMLPoly {m n D : Nat} {P : IntMLPoly n} (hP : P.degLe D) :
    (intToZModMLPoly m P).degLe D := by
  intro S hS
  simp only [intToZModMLPoly, MultilinearPoly.mapRingHom, hP S hS, map_zero]

/-- Evaluation of `intToZModMLPoly m P` equals the `ZMod m` cast of `evalBoolPoly P x`. -/
theorem evalBool_intToZModMLPoly (m : Nat) {n : Nat} (P : IntMLPoly n) (x : Fin n → Bool) :
    (intToZModMLPoly m P).evalBool x = ((evalBoolPoly P x : Int) : ZMod m) := by
  dsimp only [ZModMLPoly.evalBool, intToZModMLPoly, evalBoolPoly, MultilinearPoly.eval,
    MultilinearPoly.mapRingHom]
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Int.cast_mul, Int.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing]

/-- Weak `MOD_m` polynomial representation of a Boolean function `f : (Fin n → Bool) → Bool`:
`P(x) = 0 (mod m)` if and only if `f(x) = false`. -/
abbrev WeakModPolyRep (m n : Nat) (f : (Fin n → Bool) → Bool) (P : ZModMLPoly m n) : Prop :=
  WeakRepMod m n f P

/-- Strong `MOD_m` polynomial representation of `f`:
`P(x) = 1 (mod m)` when `f(x) = true` and `P(x) = 0 (mod m)` when `f(x) = false`. -/
abbrev StrongModPolyRep (m n : Nat) (f : (Fin n → Bool) → Bool) (P : ZModMLPoly m n) : Prop :=
  StrongRepMod m n f P

/-- Zero-set-accepting weak `MOD_m` polynomial representation of `f`:
`P(x) = 0 (mod m)` if and only if `f(x) = true` (the dual gate polarity `MOD_m(y) = 1 ↔ m ∣ ∑ y`). -/
def ZeroSetWeakModPolyRep (m n : Nat) (f : (Fin n → Bool) → Bool) (P : ZModMLPoly m n) : Prop :=
  ∀ x : Fin n → Bool, P.evalBool x = 0 ↔ f x = true

/-- `n`-variable Boolean `NAND_n` function (`false` iff all inputs are `true`). -/
def nandFin (n : Nat) (x : Fin n → Bool) : Bool :=
  !(andFin n x)

/-- `andFin n x = true` if and only if every coordinate is `true`. -/
theorem andFin_eq_true_iff {n : Nat} (x : Fin n → Bool) :
    andFin n x = true ↔ ∀ i : Fin n, x i = true := by
  simp [andFin]

/-- `nandFin n x = false` if and only if every coordinate is `true`. -/
theorem nandFin_eq_false_iff {n : Nat} (x : Fin n → Bool) :
    nandFin n x = false ↔ ∀ i : Fin n, x i = true := by
  simp [nandFin, andFin]

/-- `nandFin n x` equals `orFin n` evaluated on the bitwise complement `fun i => !x i`. -/
theorem nandFin_eq_orFin_not {n : Nat} (x : Fin n → Bool) :
    nandFin n x = orFin n (fun i => !x i) := by
  cases h : nandFin n x with
  | false =>
      have hall : ∀ i : Fin n, x i = true := (nandFin_eq_false_iff x).mp h
      symm
      rw [orFin_eq_false_iff]
      intro i
      simp [hall i]
  | true =>
      symm
      by_contra hor
      have hfalse : orFin n (fun i => !x i) = false := Bool.eq_false_iff.mpr hor
      rw [orFin_eq_false_iff] at hfalse
      have hall : ∀ i : Fin n, x i = true := fun i => by
        have hi := hfalse i
        cases hx : x i <;> simp [hx] at hi ⊢
      have hf : nandFin n x = false := (nandFin_eq_false_iff x).mpr hall
      rw [h] at hf
      cases hf

/-- Zero-set weak representation of `andFin n` is identically weak representation of `nandFin n`. -/
theorem zeroSetWeakModPolyRep_and_iff_weak_nand {m n : Nat} (P : ZModMLPoly m n) :
    ZeroSetWeakModPolyRep m n (andFin n) P ↔ WeakModPolyRep m n (nandFin n) P := by
  constructor <;> intro h x <;> simpa [ZeroSetWeakModPolyRep, WeakModPolyRep, WeakRepMod, nandFin]
    using h x

/-- Reduce an arbitrary multivariate polynomial `F : MvPolynomial (Fin n) R` modulo the Boolean
idempotence relations `x_i ^ 2 = x_i` into a `MultilinearPoly R n` by collapsing each monomial
exponent `e : Fin n →₀ ℕ` onto its support `e.support : Finset (Fin n)`. -/
noncomputable def mvPolyToMultilinear {R : Type*} [CommRing R] {n : Nat}
    (F : MvPolynomial (Fin n) R) : MultilinearPoly R n :=
  fun S => ∑ e ∈ F.support.filter (fun e => e.support = S), F.coeff e

/-- Multilinear reduction `mvPolyToMultilinear` preserves exact evaluation on every Boolean vector
`x : Fin n → Bool`. -/
theorem mvPolyToMultilinear_evalBool {R : Type*} [CommRing R] {n : Nat}
    (F : MvPolynomial (Fin n) R) (x : Fin n → Bool) :
    evalBoolPoly (mvPolyToMultilinear F) x =
      MvPolynomial.eval (MultilinearPoly.boolVecToRing x) F := by
  dsimp only [evalBoolPoly, mvPolyToMultilinear, MultilinearPoly.eval]
  rw [MvPolynomial.eval_eq]
  have hterm : ∀ e ∈ F.support,
      F.coeff e * (∏ i ∈ e.support, MultilinearPoly.boolVecToRing (R := R) x i) =
      F.coeff e * (∏ i ∈ e.support, MultilinearPoly.boolVecToRing (R := R) x i ^ e i) := by
    intro e _
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hpos : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    cases hx : x i with
    | false =>
        simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hx,
          zero_pow (Nat.ne_of_gt hpos)]
    | true =>
        simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hx]
  have hsum :
      ∑ S : Finset (Fin n),
        (∑ e ∈ F.support.filter (fun e => e.support = S), F.coeff e) *
          ∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) x i =
      ∑ e ∈ F.support,
        F.coeff e * ∏ i ∈ e.support, MultilinearPoly.boolVecToRing (R := R) x i := by
    calc
      ∑ S : Finset (Fin n),
          (∑ e ∈ F.support.filter (fun e => e.support = S), F.coeff e) *
            ∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) x i
        = ∑ S : Finset (Fin n),
            ∑ e ∈ F.support.filter (fun e => e.support = S),
              F.coeff e * ∏ i ∈ e.support, MultilinearPoly.boolVecToRing (R := R) x i := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e he => ?_
          rw [(Finset.mem_filter.mp he).2]
      _ = ∑ e ∈ F.support,
            F.coeff e * ∏ i ∈ e.support, MultilinearPoly.boolVecToRing (R := R) x i := by
          exact Finset.sum_fiberwise_of_maps_to (g := fun e : Fin n →₀ ℕ => e.support)
            (fun _ _ => Finset.mem_univ _) _
  rw [hsum]
  exact Finset.sum_congr rfl hterm

/-- Multilinear reduction `mvPolyToMultilinear` never increases total degree:
`F.totalDegree ≤ D → (mvPolyToMultilinear F).degLe D`. -/
theorem mvPolyToMultilinear_degLe {R : Type*} [CommRing R] {n D : Nat}
    (F : MvPolynomial (Fin n) R) (hF : F.totalDegree ≤ D) :
    (mvPolyToMultilinear F).degLe D := by
  intro S hS
  dsimp only [mvPolyToMultilinear]
  refine Finset.sum_eq_zero fun e he => ?_
  have ⟨heSupp, heEq⟩ := Finset.mem_filter.mp he
  have hcard : S.card ≤ e.sum (fun _ k => k) := by
    rw [← heEq, Finsupp.sum]
    calc
      e.support.card = ∑ _i ∈ e.support, (1 : Nat) := by simp
      _ ≤ ∑ i ∈ e.support, e i := Finset.sum_le_sum fun i hi =>
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  have hdeg : e.sum (fun _ k => k) ≤ F.totalDegree := MvPolynomial.le_totalDegree heSupp
  omega

/-- Substitute `x_i ↦ 1 - x_i` into a multilinear polynomial `P : MultilinearPoly R n`:
the coefficient of `S` is `∑_{T ⊇ S} (-1)^{|S|} · P(T)`. -/
def complementInputsPoly {R : Type*} [CommRing R] {n : Nat}
    (P : MultilinearPoly R n) : MultilinearPoly R n :=
  fun S => ((-1 : R) ^ S.card) * ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => S ⊆ T), P T

/-- Substituting `x_i ↦ 1 - x_i` preserves every degree bound `degLe D`. -/
theorem degLe_complementInputsPoly {R : Type*} [CommRing R] {n D : Nat}
    {P : MultilinearPoly R n} (hP : P.degLe D) :
    (complementInputsPoly P).degLe D := by
  intro S hS
  dsimp only [complementInputsPoly]
  have hzero : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => S ⊆ T), P T = 0 := by
    refine Finset.sum_eq_zero fun T hT => ?_
    have hST : S ⊆ T := (Finset.mem_filter.mp hT).2
    exact hP T (Nat.lt_of_lt_of_le hS (Finset.card_le_card hST))
  rw [hzero, mul_zero]

/-- Evaluating `complementInputsPoly P` at `x : Fin n → R` equals evaluating `P` at
`fun i => 1 - x i`. -/
theorem eval_complementInputsPoly {R : Type*} [CommRing R] {n : Nat}
    (P : MultilinearPoly R n) (x : Fin n → R) :
    MultilinearPoly.eval (complementInputsPoly P) x =
      MultilinearPoly.eval P (fun i => 1 - x i) := by
  have hexpand : ∀ T : Finset (Fin n),
      (∏ i ∈ T, (1 - x i)) = ∑ S ∈ T.powerset, ((-1 : R) ^ S.card) * ∏ i ∈ S, x i := by
    intro T
    have hsub : ∀ i ∈ T, (1 - x i : R) = (-x i) + 1 := fun i _ => by ring
    rw [Finset.prod_congr rfl hsub, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
  dsimp only [MultilinearPoly.eval, complementInputsPoly]
  calc
    ∑ S : Finset (Fin n),
        (((-1 : R) ^ S.card) * ∑ T ∈ Finset.univ.filter (fun T => S ⊆ T), P T) * ∏ i ∈ S, x i
      = ∑ S : Finset (Fin n),
          ∑ T ∈ Finset.univ.filter (fun T => S ⊆ T),
            P T * (((-1 : R) ^ S.card) * ∏ i ∈ S, x i) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => by ring
    _ = ∑ T : Finset (Fin n),
          ∑ S ∈ T.powerset, P T * (((-1 : R) ^ S.card) * ∏ i ∈ S, x i) := by
        have h1 : ∀ S : Finset (Fin n),
            ∑ T ∈ Finset.univ.filter (fun T => S ⊆ T),
              P T * (((-1 : R) ^ S.card) * ∏ i ∈ S, x i) =
            ∑ T : Finset (Fin n),
              if S ⊆ T then P T * (((-1 : R) ^ S.card) * ∏ i ∈ S, x i) else 0 := by
          intro S; rw [Finset.sum_filter]
        have h2 : ∀ T : Finset (Fin n),
            ∑ S ∈ T.powerset, P T * (((-1 : R) ^ S.card) * ∏ i ∈ S, x i) =
            ∑ S : Finset (Fin n),
              if S ⊆ T then P T * (((-1 : R) ^ S.card) * ∏ i ∈ S, x i) else 0 := by
          intro T
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext S; simp
        simp_rw [h1, h2]
        exact Finset.sum_comm
    _ = ∑ T : Finset (Fin n), P T * ∏ i ∈ T, (1 - x i) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.mul_sum, hexpand T]

/-- Boolean evaluation of `complementInputsPoly P` flips every input bit. -/
theorem evalBool_complementInputsPoly {m n : Nat} (P : ZModMLPoly m n) (x : Fin n → Bool) :
    ZModMLPoly.evalBool (complementInputsPoly P) x = P.evalBool (fun i => !x i) := by
  dsimp only [ZModMLPoly.evalBool]
  rw [eval_complementInputsPoly]
  congr 1
  funext i
  cases hx : x i <;> simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hx]

/-- Applying `complementInputsPoly` twice is the identity on multilinear polynomials. -/
theorem complementInputsPoly_involutive {R : Type*} [CommRing R] {n : Nat}
    (P : MultilinearPoly R n) :
    complementInputsPoly (complementInputsPoly P) = P := by
  apply multilinear_unique_of_evalBool_eq
  intro x
  rw [eval_complementInputsPoly, eval_complementInputsPoly]
  congr 1
  funext i
  ring

/-- `complementInputsPoly` preserves the exact degree of a `ZModMLPoly m n`. -/
theorem degree_complementInputsPoly {m n : Nat} (P : ZModMLPoly m n) :
    ZModMLPoly.degree (complementInputsPoly P) = P.degree := by
  apply le_antisymm
  · exact ZModMLPoly.degree_le_of_degLe (P := (complementInputsPoly P : ZModMLPoly m n))
      (degLe_complementInputsPoly P.degLe_degree)
  · have h := ZModMLPoly.degree_le_of_degLe
      (P := (complementInputsPoly (complementInputsPoly P) : ZModMLPoly m n))
      (degLe_complementInputsPoly
        (ZModMLPoly.degLe_degree (complementInputsPoly P : ZModMLPoly m n)))
    rwa [complementInputsPoly_involutive] at h

/-- `complementInputsPoly` maps weak `MOD_m` representations of `OR_n` bijectively to weak
`MOD_m` representations of `NAND_n` (equivalently zero-set weak representations of `AND_n`). -/
theorem weakModPolyRep_nand_of_or {m n : Nat} {P : ZModMLPoly m n}
    (h : WeakModPolyRep m n (orFin n) P) :
    WeakModPolyRep m n (nandFin n) (complementInputsPoly P) := by
  intro x
  rw [evalBool_complementInputsPoly, nandFin_eq_orFin_not]
  exact h (fun i => !x i)

/-- Converse: `complementInputsPoly` maps weak `MOD_m` representations of `NAND_n` to weak
`MOD_m` representations of `OR_n`. -/
theorem weakModPolyRep_or_of_nand {m n : Nat} {P : ZModMLPoly m n}
    (h : WeakModPolyRep m n (nandFin n) P) :
    WeakModPolyRep m n (orFin n) (complementInputsPoly P) := by
  intro x
  rw [evalBool_complementInputsPoly]
  have h1 := h (fun i => !x i)
  rw [nandFin_eq_orFin_not] at h1
  simpa [Bool.not_not] using h1

/-- Exact degree-`n` wall for zero-at-false weak representations of `AND_n`:
for EVERY modulus `m ≥ 2` (prime or composite!), if `P(x) = 0 ↔ AND_n(x) = false`, then
`P = c · ∏_{i} x_i` with `c ≠ 0` and hence `P.degree = n`. -/
theorem weakModPolyRep_and_deg_eq_n {m n : Nat} (hm : 2 ≤ m) {P : ZModMLPoly m n}
    (h : WeakModPolyRep m n (andFin n) P) :
    P.degree = n := by
  let c : ZMod m := P.evalBool (fun _ => true)
  have hc : c ≠ 0 := by
    intro h0
    have hf : andFin n (fun _ => true) = false := (h (fun _ => true)).mp h0
    have ht : andFin n (fun _ => true) = true := (andFin_eq_true_iff _).mpr (fun _ => rfl)
    rw [ht] at hf; cases hf
  let Q : ZModMLPoly m n := MultilinearPoly.smul c (monoPoly (R := ZMod m) Finset.univ)
  have hPQ : P = Q := by
    apply multilinear_unique_of_evalBool_eq
    intro x
    change P.evalBool x = MultilinearPoly.eval Q (MultilinearPoly.boolVecToRing x)
    dsimp only [Q]
    rw [MultilinearPoly.eval_smul, eval_monoPoly_bool]
    by_cases hx : ∀ i : Fin n, x i = true
    · have hxeq : x = (fun _ => true) := funext hx
      subst hxeq
      simp [c, MultilinearPoly.boolToRing]
    · have hf : andFin n x = false := by
        cases hand : andFin n x with
        | false => rfl
        | true => exact absurd ((andFin_eq_true_iff x).mp hand) hx
      have hPx : P.evalBool x = 0 := (h x).mpr hf
      have hdec : decide (∀ i ∈ (Finset.univ : Finset (Fin n)), x i = true) = false :=
        decide_eq_false (fun hall => hx fun i => hall i (Finset.mem_univ i))
      rw [hPx, hdec]
      simp [MultilinearPoly.boolToRing]
  have htop : P Finset.univ ≠ 0 := by
    rw [hPQ]
    simp [Q, MultilinearPoly.smul, monoPoly, hc]
  have hge : n ≤ P.degree := by
    simpa [Finset.card_univ, Fintype.card_fin] using P.card_le_degree_of_ne_zero htop
  have _ := hm
  exact le_antisymm P.degree_le_n hge

/-- Every strong `MOD_m` representation of `AND_n` (`m ≥ 2`) has exact degree `n`. -/
theorem strongModPolyRep_and_deg_eq_n {m n : Nat} (hm : 2 ≤ m) {P : ZModMLPoly m n}
    (h : StrongModPolyRep m n (andFin n) P) :
    P.degree = n :=
  weakModPolyRep_and_deg_eq_n hm (strongRepMod_imp_weakRepMod hm h)

/-! ## Section 2: Complex Roots of Unity & Exponential-Sum Representations (BS94 §2) -/

/-- Primitive `m`-th complex root of unity `ω_m = exp(2πi / m)`. -/
noncomputable def modRoot (m : Nat) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

/-- `modRoot m` lies on the unit circle (`‖ω_m‖ = 1`). -/
theorem modRoot_norm (m : Nat) : ‖modRoot m‖ = 1 := by
  dsimp only [modRoot]
  have harg : (2 * Real.pi * Complex.I / (m : ℂ)) = ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Integer powers of `modRoot m` equal `exp(2πi · a / m)`. -/
theorem modRoot_zpow (m : Nat) (a : ℤ) :
    (modRoot m) ^ a = Complex.exp ((a : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ))) := by
  dsimp only [modRoot]
  rw [← Complex.exp_int_mul]

/-- Natural-number powers of `modRoot m` equal `exp(2πi · a / m)`. -/
theorem modRoot_pow (m a : Nat) :
    (modRoot m) ^ a = Complex.exp ((a : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ))) := by
  dsimp only [modRoot]
  rw [← Complex.exp_nat_mul]

/-- `(modRoot m) ^ m = 1` for every `m ≥ 1`. -/
theorem modRoot_pow_self {m : Nat} (hm : 1 ≤ m) : (modRoot m) ^ m = 1 := by
  rw [modRoot_pow]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hm0]
  rw [harg, Complex.exp_two_pi_mul_I]

/-- Exact divisibility characterization of complex roots of unity:
for `m ≥ 1` and any integer `a`, `(modRoot m) ^ a = 1 ↔ (m : ℤ) ∣ a`. -/
theorem modRoot_zpow_eq_one_iff {m : Nat} (hm : 1 ≤ m) (a : ℤ) :
    (modRoot m) ^ a = 1 ↔ (m : ℤ) ∣ a := by
  rw [modRoot_zpow, Complex.exp_eq_one_iff]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    have hmul : (a : ℂ) * (2 * Real.pi * Complex.I) = (k : ℂ) * (m : ℂ) * (2 * Real.pi * Complex.I) := by
      have h1 : (a : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) * (m : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) * (m : ℂ) := congrArg (· * (m : ℂ)) hk
      have h2 : (a : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) * (m : ℂ) =
          (a : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hm0]
      rw [h2] at h1
      calc
        (a : ℂ) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) * (m : ℂ) := h1
        _ = (k : ℂ) * (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
    have ha : (a : ℂ) = (k : ℂ) * (m : ℂ) := mul_right_cancel₀ hpiI hmul
    have hint : a = (m : ℤ) * k := by
      have ha' : (a : ℂ) = (((m : ℤ) * k : ℤ) : ℂ) := by push_cast; rw [ha]; ring
      exact Int.cast_injective ha'
    exact ⟨k, hint⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp [hm0]

/-- Natural-number version: for `m ≥ 1` and `a : Nat`, `(modRoot m) ^ a = 1 ↔ m ∣ a`. -/
theorem modRoot_pow_eq_one_iff {m : Nat} (hm : 1 ≤ m) (a : Nat) :
    (modRoot m) ^ a = 1 ↔ m ∣ a := by
  have h := modRoot_zpow_eq_one_iff hm (a : ℤ)
  rw [zpow_natCast] at h
  exact h.trans Int.ofNat_dvd

/-- `modRoot m` satisfies `(modRoot m) ^ a = (modRoot m) ^ b` whenever `a ≡ b [MOD m]`. -/
theorem modRoot_pow_eq_of_modEq {m a b : Nat} (hm : 1 ≤ m) (hab : a % m = b % m) :
    (modRoot m) ^ a = (modRoot m) ^ b := by
  have hmod : ∀ k : Nat, (modRoot m) ^ k = (modRoot m) ^ (k % m) := by
    intro k
    have hk : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    conv_lhs => rw [hk, pow_add, pow_mul, modRoot_pow_self hm, one_pow, one_mul]
  rw [hmod a, hmod b, hab]

/-- Complex conjugate of `(modRoot m) ^ a` equals `(modRoot m) ^ (-a : ℤ)`. -/
theorem starRingEnd_modRoot_zpow (m : Nat) (a : ℤ) :
    starRingEnd ℂ ((modRoot m) ^ a) = (modRoot m) ^ (-a) := by
  rw [modRoot_zpow, modRoot_zpow, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_intCast, map_natCast, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Int.cast_neg]
  ring

/-- Orthogonality of `m`-th roots of unity:
`∑_{j : Fin m} ω_m^{j · a} = if m ∣ a then m else 0`. -/
theorem modRoot_geom_sum {m : Nat} (hm : 1 ≤ m) (a : Nat) :
    (∑ j : Fin m, (modRoot m) ^ (j.val * a)) = if m ∣ a then (m : ℂ) else 0 := by
  let w : ℂ := (modRoot m) ^ a
  have hrew : (∑ j : Fin m, (modRoot m) ^ (j.val * a)) = ∑ j ∈ Finset.range m, w ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (modRoot m) ^ (j * a))]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [w]
    rw [← pow_mul, mul_comm]
  rw [hrew]
  by_cases hdvd : m ∣ a
  · have hw1 : w = 1 := (modRoot_pow_eq_one_iff hm a).mpr hdvd
    simp [hdvd, hw1]
  · have hwne : w ≠ 1 := fun hw1 => hdvd ((modRoot_pow_eq_one_iff hm a).mp hw1)
    have hwm : w ^ m = 1 := by
      dsimp only [w]
      rw [← pow_mul, mul_comm, pow_mul, modRoot_pow_self hm, one_pow]
    have hgeom : (∑ j ∈ Finset.range m, w ^ j) * (w - 1) = w ^ m - 1 := geom_sum_mul w m
    rw [hwm, sub_self] at hgeom
    have hsum0 : (∑ j ∈ Finset.range m, w ^ j) = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hwne)
    simp [hdvd, hsum0]

/-- Barrington–Straubing complex exponential evaluation of a `ZModMLPoly m n`:
`ω_m^{P(x)} ∈ ℂ`. -/
noncomputable def complexExpEval {m n : Nat} (P : ZModMLPoly m n) (x : Fin n → Bool) : ℂ :=
  (modRoot m) ^ (P.evalBool x).val

/-- Complex exponential evaluation of an integer multilinear polynomial modulo `m`:
`ω_m^{P(x)} ∈ ℂ`. -/
noncomputable def intComplexExpEval (m : Nat) {n : Nat} (P : IntMLPoly n) (x : Fin n → Bool) : ℂ :=
  (modRoot m) ^ (evalBoolPoly P x)

/-- Integer complex exponential evaluation equals the `ZMod m` projection evaluation. -/
theorem intComplexExpEval_eq_zmod {m n : Nat} (hm : 1 ≤ m) (P : IntMLPoly n) (x : Fin n → Bool) :
    intComplexExpEval m P x = complexExpEval (intToZModMLPoly m P) x := by
  have : NeZero m := ⟨by omega⟩
  dsimp only [intComplexExpEval, complexExpEval]
  rw [evalBool_intToZModMLPoly]
  set v : ℤ := evalBoolPoly P x
  have hdvd : (m : ℤ) ∣ (v - (((v : ZMod m).val : Nat) : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  have hdiff : (modRoot m) ^ (v - (((v : ZMod m).val : Nat) : ℤ)) = 1 :=
    (modRoot_zpow_eq_one_iff hm _).mpr hdvd
  rw [zpow_sub₀ (by dsimp [modRoot]; exact Complex.exp_ne_zero _)] at hdiff
  have heq := eq_of_div_eq_one hdiff
  rw [zpow_natCast] at heq
  exact heq

/-- Barrington–Straubing complex exponential representation predicate:
`f(x) = false ↔ ω_m^{P(x)} = 1`. -/
def ComplexExpModRep (m n : Nat) (f : (Fin n → Bool) → Bool) (P : ZModMLPoly m n) : Prop :=
  ∀ x : Fin n → Bool, f x = false ↔ complexExpEval P x = 1

/-- **Exact Equivalence of Weak `MOD_m` Polynomial and Complex Exponential Representations
(Barrington–Straubing §2):** for every `m ≥ 1`, `P : ZModMLPoly m n` weakly represents `f`
modulo `m` if and only if `f(x) = false ↔ ω_m^{P(x)} = 1` for all `x ∈ {0, 1}^n`. -/
theorem weakModPolyRep_iff_complexExpModRep {m n : Nat} (hm : 1 ≤ m)
    (f : (Fin n → Bool) → Bool) (P : ZModMLPoly m n) :
    WeakModPolyRep m n f P ↔ ComplexExpModRep m n f P := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · intro h x
    dsimp only [complexExpEval]
    rw [modRoot_pow_eq_one_iff hm]
    have hlt : (P.evalBool x).val < m := ZMod.val_lt (P.evalBool x)
    have hzero : m ∣ (P.evalBool x).val ↔ P.evalBool x = 0 := by
      constructor
      · intro hd
        have hv0 : (P.evalBool x).val = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
        exact (ZMod.val_eq_zero (P.evalBool x)).mp hv0
      · intro h0
        simp [h0]
    rw [hzero]
    exact (h x).symm
  · intro h x
    have hx := (h x).symm
    dsimp only [complexExpEval] at hx
    rw [modRoot_pow_eq_one_iff hm] at hx
    have hlt : (P.evalBool x).val < m := ZMod.val_lt (P.evalBool x)
    have hzero : m ∣ (P.evalBool x).val ↔ P.evalBool x = 0 := by
      constructor
      · intro hd
        exact (ZMod.val_eq_zero (P.evalBool x)).mp (Nat.eq_zero_of_dvd_of_lt hd hlt)
      · intro h0; simp [h0]
    rw [← hzero]
    exact hx

/-- Exact Möbius interpolation of an arbitrary complex-valued Boolean function `g : (Fin n → Bool) → ℂ`
as a `ComplexMLPoly n`: `Q(S) = ∑_{T ⊆ S} (-1)^{|S \ T|} g(1_T)`. -/
noncomputable def mobiusInterpolateComplex {n : Nat} (g : (Fin n → Bool) → ℂ) : ComplexMLPoly n :=
  fun S => ∑ T ∈ S.powerset, ((-1 : ℂ) ^ (S.card - T.card)) * g (indicatorVec T)

/-- `mobiusInterpolateComplex g` agrees with `g` on every Boolean vector `x : Fin n → Bool`. -/
theorem evalBool_mobiusInterpolateComplex {n : Nat} (g : (Fin n → Bool) → ℂ) (x : Fin n → Bool) :
    evalBoolPoly (mobiusInterpolateComplex g) x = g x := by
  let U : Finset (Fin n) := Finset.univ.filter (fun i => x i = true)
  have hxU : x = indicatorVec U := by
    funext i
    simp [indicatorVec, U]
  rw [hxU]
  dsimp only [evalBoolPoly, mobiusInterpolateComplex]
  rw [eval_indicatorVec_eq_powerset_sum]
  calc
    ∑ S ∈ U.powerset, ∑ T ∈ S.powerset, ((-1 : ℂ) ^ (S.card - T.card)) * g (indicatorVec T)
      = ∑ T ∈ U.powerset,
          (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), (-1 : ℂ) ^ (S.card - T.card)) *
            g (indicatorVec T) := by
        have h1 : ∀ S ∈ U.powerset,
            ∑ T ∈ S.powerset, ((-1 : ℂ) ^ (S.card - T.card)) * g (indicatorVec T) =
            ∑ T ∈ U.powerset,
              if T ⊆ S then ((-1 : ℂ) ^ (S.card - T.card)) * g (indicatorVec T) else 0 := by
          intro S hS
          have hSU : S ⊆ U := Finset.mem_powerset.mp hS
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext T
          simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun hTS => ⟨hTS.trans hSU, hTS⟩, fun h => h.2⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
    _ = ∑ T ∈ U.powerset, if T = U then g (indicatorVec T) else 0 := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTU : T ⊆ U := Finset.mem_powerset.mp hT
        by_cases heq : T = U
        · subst heq
          have hfilt : U.powerset.filter (fun S => U ⊆ S) = {U} := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2,
              fun h => h ▸ ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩⟩
          rw [hfilt]
          simp
        · have hne : (U \ T).Nonempty := Finset.sdiff_nonempty.mpr (fun hUT => heq (Finset.Subset.antisymm hTU hUT))
          have hbij :
              ∑ S ∈ U.powerset.filter (fun S => T ⊆ S), (-1 : ℂ) ^ (S.card - T.card) =
              ∑ A ∈ (U \ T).powerset, (-1 : ℂ) ^ A.card := by
            refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
            · intro S hS
              have ⟨hSU, hTS⟩ := Finset.mem_filter.mp hS
              exact Finset.mem_powerset.mpr
                (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSU) (Finset.Subset.refl _))
            · intro S₁ hS₁ S₂ hS₂ heqS
              have h1 := (Finset.mem_filter.mp hS₁).2
              have h2 := (Finset.mem_filter.mp hS₂).2
              rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heqS]
            · intro A hA
              have hAUT : A ⊆ U \ T := Finset.mem_powerset.mp hA
              refine ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
                (Finset.union_subset (hAUT.trans Finset.sdiff_subset) hTU), Finset.subset_union_right⟩, ?_⟩
              have hdisj : Disjoint A T := Finset.disjoint_of_subset_left hAUT Finset.sdiff_disjoint
              exact Finset.union_sdiff_cancel_right hdisj
            · intro S hS
              have hTS := (Finset.mem_filter.mp hS).2
              rw [Finset.card_sdiff_of_subset hTS]
          have hpow0 : (∑ A ∈ (U \ T).powerset, (-1 : ℂ) ^ A.card) = 0 := by
            have h := Finset.prod_add (f := fun _ : Fin n => (-1 : ℂ)) (g := fun _ => (1 : ℂ)) (U \ T)
            have hlhs : (∏ _i ∈ U \ T, ((-1 : ℂ) + 1)) = 0 := by
              obtain ⟨a, ha⟩ := hne
              exact Finset.prod_eq_zero ha (by ring)
            rw [hlhs] at h
            symm
            simpa [Finset.prod_const_one, Finset.prod_const] using h
          rw [hbij, hpow0, zero_mul, ite_eq_right_iff.mpr (fun h => absurd h heq)]
    _ = g (indicatorVec U) := by simp

/-! ## Section 3: Prime-Field & Prime-Power Linear Degree Lower Bounds (BS94 Lemma 2.1) -/

/-- Direct Fermat's Little Theorem lift over `ZMod p` (`p` prime):
any weak `MOD_p` representation `P` of `f` lifts to a strong `MOD_p` representation `P^{p - 1}`
of degree at most `(p - 1) * P.degree`. -/
theorem fermat_lift_weakRep_to_strongRep {p n : Nat} [Fact p.Prime]
    {f : (Fin n → Bool) → Bool} {P : ZModMLPoly p n}
    (h : WeakModPolyRep p n f P) :
    StrongModPolyRep p n f (P.pow01 (p - 1)) ∧
      (P.pow01 (p - 1)).degLe ((p - 1) * P.degree) := by
  have hp : p.Prime := Fact.out
  refine ⟨fun x => ?_, ?_⟩
  · dsimp only [ZModMLPoly.evalBool]
    rw [MultilinearPoly.eval_pow01 P (MultilinearPoly.boolVecToRing x)
      (fun i => by cases hx : x i <;> simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hx])
      (p - 1)]
    cases hf : f x with
    | false =>
        have h0 : P.evalBool x = 0 := (h x).mpr hf
        change (P.evalBool x) ^ (p - 1) = 0
        rw [h0, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)]
    | true =>
        have hne : P.evalBool x ≠ 0 := fun h0 => by
          have hf' := (h x).mp h0
          rw [hf] at hf'; cases hf'
        change (P.evalBool x) ^ (p - 1) = 1
        exact ZMod.pow_card_sub_one_eq_one hne
  · exact MultilinearPoly.degLe_pow01 P.degLe_degree (p - 1)

/-- **Barrington–Straubing Prime-Field Linear Degree Lower Bound (`bs94_prime_mod_or_and_degree_lb`):**
For every prime `p` and `n : Nat`:
1. Every weak `MOD_p` representation of `OR_n` satisfies `n ≤ (p - 1) * P.degree`
   (i.e. `⌈n / (p - 1)⌉ ≤ P.degree`), matched by a constructive witness of that exact degree.
2. Every weak `MOD_p` representation of `NAND_n` (equivalently zero-set `AND_n`) satisfies
   `n ≤ (p - 1) * P.degree` and `⌈n / (p - 1)⌉ ≤ P.degree`.
3. Every zero-at-false weak `MOD_p` representation of `AND_n` has exact degree `n`. -/
theorem bs94_prime_mod_or_and_degree_lb {p : Nat} [Fact p.Prime] (n : Nat) :
    (∀ P : ZModMLPoly p n, WeakModPolyRep p n (orFin n) P →
      n ≤ (p - 1) * P.degree ∧ (n + (p - 2)) / (p - 1) ≤ P.degree) ∧
    (∃ P : ZModMLPoly p n, WeakModPolyRep p n (orFin n) P ∧
      P.degree ≤ (n + (p - 2)) / (p - 1)) ∧
    (∀ P : ZModMLPoly p n, ZeroSetWeakModPolyRep p n (andFin n) P →
      n ≤ (p - 1) * P.degree ∧ (n + (p - 2)) / (p - 1) ≤ P.degree) ∧
    (∀ P : ZModMLPoly p n, WeakModPolyRep p n (andFin n) P → P.degree = n) := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, or_weakRep_prime_deg_tight_upper_bound n, ?_, ?_⟩
  · intro P hP
    exact ⟨or_weakRep_prime_deg_lower_bound hP, or_weakRep_prime_deg_ceil_lower_bound hP⟩
  · intro P hP
    have hnand : WeakModPolyRep p n (nandFin n) P :=
      (zeroSetWeakModPolyRep_and_iff_weak_nand P).mp hP
    have hor : WeakModPolyRep p n (orFin n) (complementInputsPoly P) :=
      weakModPolyRep_or_of_nand hnand
    have hdeg : ZModMLPoly.degree (complementInputsPoly P) = P.degree :=
      degree_complementInputsPoly P
    exact ⟨hdeg ▸ or_weakRep_prime_deg_lower_bound hor,
      hdeg ▸ or_weakRep_prime_deg_ceil_lower_bound hor⟩
  · intro P hP
    exact weakModPolyRep_and_deg_eq_n hp.two_le hP

/-- **Barrington–Straubing Prime-Power Linear Degree Lower Bound (`bs94_prime_power_and_degree_lb`):**
For every prime `p`, exponent `k ≥ 1`, and `n : Nat`:
1. Every weak `MOD_{p^k}` representation of `OR_n` satisfies `n ≤ (p ^ k - 1) * P.degree`
   and `(n + (p ^ k - 2)) / (p ^ k - 1) ≤ P.degree`.
2. Every weak `MOD_{p^k}` representation of `NAND_n` (equivalently zero-set `AND_n`) satisfies
   `n ≤ (p ^ k - 1) * P.degree` and `(n + (p ^ k - 2)) / (p ^ k - 1) ≤ P.degree`.
3. Every zero-at-false weak `MOD_{p^k}` representation of `AND_n` has exact degree `n`.
4. Every strong `MOD_m` representation of `OR_n` or `AND_n` for ANY modulus `m ≥ 2` has exact
   degree `n`. -/
theorem bs94_prime_power_and_degree_lb {p k : Nat} [Fact p.Prime] (hk : 1 ≤ k) (n : Nat) :
    (∀ P : ZModMLPoly (p ^ k) n, WeakModPolyRep (p ^ k) n (orFin n) P →
      n ≤ (p ^ k - 1) * P.degree ∧ (n + (p ^ k - 2)) / (p ^ k - 1) ≤ P.degree) ∧
    (∀ P : ZModMLPoly (p ^ k) n, ZeroSetWeakModPolyRep (p ^ k) n (andFin n) P →
      n ≤ (p ^ k - 1) * P.degree ∧ (n + (p ^ k - 2)) / (p ^ k - 1) ≤ P.degree) ∧
    (∀ P : ZModMLPoly (p ^ k) n, WeakModPolyRep (p ^ k) n (andFin n) P → P.degree = n) ∧
    (∀ m : Nat, 2 ≤ m →
      (∀ P : ZModMLPoly m n, StrongModPolyRep m n (orFin n) P → P.degree = n) ∧
      (∀ P : ZModMLPoly m n, StrongModPolyRep m n (andFin n) P → P.degree = n)) := by
  have hp : p.Prime := Fact.out
  have hpk2 : 2 ≤ p ^ k := by
    calc 2 ≤ p ^ 1 := by rw [pow_one]; exact hp.two_le
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hP
    exact ⟨or_weakRep_primePow_deg_linear hk hP, or_weakRep_primePow_deg_ceil_lower_bound hk hP⟩
  · intro P hP
    have hnand : WeakModPolyRep (p ^ k) n (nandFin n) P :=
      (zeroSetWeakModPolyRep_and_iff_weak_nand P).mp hP
    have hor : WeakModPolyRep (p ^ k) n (orFin n) (complementInputsPoly P) :=
      weakModPolyRep_or_of_nand hnand
    have hdeg : ZModMLPoly.degree (complementInputsPoly P) = P.degree :=
      degree_complementInputsPoly P
    exact ⟨hdeg ▸ or_weakRep_primePow_deg_linear hk hor,
      hdeg ▸ or_weakRep_primePow_deg_ceil_lower_bound hk hor⟩
  · intro P hP
    exact weakModPolyRep_and_deg_eq_n hpk2 hP
  · intro m hm
    exact ⟨fun _ h => strongRep_or_deg_eq_n hm h, fun _ h => strongModPolyRep_and_deg_eq_n hm h⟩

end PNP.BS94ComplexModPolyCore
