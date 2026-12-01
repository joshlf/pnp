/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IdealProofSystemCore
import PNP.IdealProofSystemAndValiant
import PNP.AlgebraicNisanWigdersonHSG
import PNP.KabanetsImpagliazzoPITLowerBound
import PNP.BaurStrassenReverseGradientCore
import PNP.AlgebraicGradientAndSuperlinearAtlas
import PNP.MonicShiftAndMultiplicityElimCore
import PNP.MultivariateHenselFactorLifting
import PNP.KaltofenVPFactorClosureTheorem

/-!
# Algebraic Factor Closure Atlas: Characteristic-`p` Barriers, HSGs, Gradients, and `VP`

This module synthesizes Kaltofen's multivariate factoring theorem and `VP` closure
(`PNP.KaltofenVPFactorClosureTheorem`) with positive-characteristic Frobenius obstructions,
unconditional algebraic Nisan–Wigderson hitting-set generators (`PNP.AlgebraicNisanWigdersonHSG`),
Baur–Strassen reverse-mode partial derivatives (`PNP.AlgebraicGradientAndSuperlinearAtlas`), and
Kabanets–Impagliazzo `PIT` lower bounds (`PNP.KabanetsImpagliazzoPITLowerBound`).

## Main Sections

1. **Positive-Characteristic Inseparability (`PositiveCharacteristicObstruction`)**:
   Shows that over `[CharP F p]`, `MvPolynomial.pderiv i (Q ^ p) = 0`, `Polynomial.derivative
   (q ^ p) = 0`, and every iterated `X_0`-derivative of the inseparable binomial `X_0 ^ p - X_1`
   vanishes identically, explaining why characteristic zero is required for naive iterated
   multiplicity elimination, while `[CharZero F]` guarantees nonvanishing derivatives.
2. **Well-Formed Circuit Sanitization & Baur–Strassen Gradients (`SanitizationAndBaurStrassen`)**:
   Constructs `sanitizeAlgCircuit` turning any `AlgCircuit` into a `WellFormed = true` circuit
   with identical semantics and `formalDegree` and `size ≤ C.size + 1`, yielding simultaneous
   Baur–Strassen gradients for every factor `g ∣ f`.
3. **Unconditional Algebraic Nisan–Wigderson HSGs (`UnconditionalAlgNWHittingSets`)**:
   Discharges `AlgebraicNisanWigdersonHSG.AlgebraicFactoringBound F` constructively over any
   `[Field F] [CharZero F] [DecidableEq F]`, making the algebraic Nisan–Wigderson hardness-to-HSG
   bridge completely unconditional.
4. **Kabanets–Impagliazzo & Grand Atlas (`KabanetsImpagliazzoAndGrandAtlas`)**:
   Unifies the monic-shift, Hensel lifting, arbitrary-degree factoring, power-root equivalence for
   `permanentFamily`, Baur–Strassen gradient, algebraic NW HSG, and `PIT` dichotomy theorems in
   `kaltofen_vp_factor_closure_atlas`.
-/

namespace PNP.AlgebraicFactorClosureAtlas

open PNP.IdealProofSystem
open PNP.AlgebraicNisanWigdersonHSG
open PNP.KabanetsImpagliazzoPITLowerBound
open PNP.BaurStrassenReverseGradientCore
open PNP.AlgebraicGradientAndSuperlinearAtlas
open PNP.MonicShiftAndMultiplicityElimCore
open PNP.MultivariateHenselFactorLifting
open PNP.KaltofenVPFactorClosureTheorem
open scoped Polynomial

section PositiveCharacteristicObstruction

private theorem pderiv_pow_eq {F : Type} [CommRing F] {σ : Type} (i : σ)
    (Q : MvPolynomial σ F) :
    ∀ k : Nat, 1 ≤ k →
      (MvPolynomial.pderiv i) (Q ^ k) =
        MvPolynomial.C (k : F) * Q ^ (k - 1) * (MvPolynomial.pderiv i) Q
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    simp only [pow_one, Nat.cast_one, MvPolynomial.C_1, Nat.sub_self, pow_zero, one_mul]
  | k + 2, _ => by
    have ih := pderiv_pow_eq i Q (k + 1) (by omega)
    rw [pow_succ Q (k + 1), MvPolynomial.pderiv_mul, ih,
      show k + 1 - 1 = k from rfl, show k + 2 - 1 = k + 1 from rfl,
      pow_succ Q k, show ((k + 2 : Nat) : F) = ((k + 1 : Nat) : F) + 1 by push_cast; ring,
      map_add, MvPolynomial.C_1]
    ring

/-- Over any commutative ring of characteristic `p`, every partial derivative of a `p`-th power
`Q ^ p` vanishes identically (`MvPolynomial.pderiv i (Q ^ p) = 0`). -/
theorem pderiv_pow_char_eq_zero {F : Type} [CommRing F] {p : Nat} [CharP F p] {σ : Type}
    (i : σ) (Q : MvPolynomial σ F) :
    (MvPolynomial.pderiv i) (Q ^ p) = 0 := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  · rw [pderiv_pow_eq i Q p (Nat.pos_of_ne_zero hp0), CharP.cast_eq_zero F p, MvPolynomial.C_0,
      zero_mul, zero_mul]

/-- Over any commutative ring of characteristic `p`, the univariate formal derivative of any
`p`-th power vanishes identically (`Polynomial.derivative (q ^ p) = 0`). -/
theorem univar_derivative_pow_char_eq_zero {F : Type} [CommRing F] {p : Nat} [CharP F p]
    (q : Polynomial F) :
    Polynomial.derivative (q ^ p) = 0 := by
  rw [Polynomial.derivative_pow, CharP.cast_eq_zero F p, Polynomial.C_0, zero_mul, zero_mul]

/-- The canonical bivariate Frobenius inseparable binomial `X_0 ^ p - X_1`. -/
noncomputable def frobeniusBinomialPoly (F : Type) [CommRing F] (p : Nat) :
    MvPolynomial (Fin 2) F :=
  MvPolynomial.X 0 ^ p - MvPolynomial.X 1

/-- Over `[CharP F p]`, every `k ≥ 1`-th partial derivative `(MvPolynomial.pderiv 0)^[k]` of
`frobeniusBinomialPoly F p = X_0 ^ p - X_1` is identically zero. -/
theorem frobeniusBinomial_charP_pderiv_zero {F : Type} [CommRing F] {p : Nat} [CharP F p] :
    (MvPolynomial.pderiv (0 : Fin 2)) (frobeniusBinomialPoly F p) = 0 ∧
      ∀ k : Nat, 1 ≤ k →
        (MvPolynomial.pderiv (0 : Fin 2))^[k] (frobeniusBinomialPoly F p) = 0 := by
  have h1 : (MvPolynomial.pderiv (0 : Fin 2)) (frobeniusBinomialPoly F p) = 0 := by
    unfold frobeniusBinomialPoly
    rw [map_sub, pderiv_pow_char_eq_zero, MvPolynomial.pderiv_X_of_ne (by decide), sub_zero]
  refine ⟨h1, ?_⟩
  intro k hk
  cases k with
  | zero => exact absurd hk (by omega)
  | succ m =>
    clear hk
    induction m with
    | zero => simpa using h1
    | succ m ihm =>
      rw [Function.iterate_succ_apply', ihm, map_zero]

/-- In the univariate `Y = X_0` presentation via `finSuccEquiv F 1`, every positive-order
`Y`-derivative of `frobeniusBinomialPoly F p` vanishes in characteristic `p`, blocking naive
derivative-based multiplicity elimination. -/
theorem frobeniusBinomial_charP_univar_deriv_zero {F : Type} [CommRing F] {p : Nat} [CharP F p] :
    Polynomial.derivative (MvPolynomial.finSuccEquiv F 1 (frobeniusBinomialPoly F p)) = 0 ∧
      ∀ k : Nat, 1 ≤ k →
        Polynomial.derivative^[k] (MvPolynomial.finSuccEquiv F 1 (frobeniusBinomialPoly F p)) = 0 := by
  have hmap : MvPolynomial.finSuccEquiv F 1 (frobeniusBinomialPoly F p) =
      Polynomial.X ^ p - Polynomial.C (MvPolynomial.X 0) := by
    unfold frobeniusBinomialPoly
    rw [map_sub, map_pow, MvPolynomial.finSuccEquiv_X_zero,
      show (1 : Fin 2) = Fin.succ 0 by decide, MvPolynomial.finSuccEquiv_X_succ]
  have h1 : Polynomial.derivative (MvPolynomial.finSuccEquiv F 1 (frobeniusBinomialPoly F p)) = 0 := by
    rw [hmap, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
    have hcast : (↑p : MvPolynomial (Fin 1) F) = 0 := by
      rw [← map_natCast (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F),
        CharP.cast_eq_zero F p, MvPolynomial.C_0]
    rw [hcast, Polynomial.C_0, zero_mul]
  refine ⟨h1, ?_⟩
  intro k hk
  cases k with
  | zero => exact absurd hk (by omega)
  | succ m =>
    clear hk
    induction m with
    | zero => simpa using h1
    | succ m ihm =>
      rw [Function.iterate_succ_apply', ihm, map_zero]

/-- Contrast over `[CharZero F]`: for every `p ≥ 1`, the `X_0`-derivative of
`frobeniusBinomialPoly F p` is `C (p : F) * X_0 ^ (p - 1) ≠ 0`, and its univariate
`Y`-derivative is nonzero. -/
theorem frobeniusBinomial_charZero_deriv_nonzero
    {F : Type} [Field F] [CharZero F] {p : Nat} (hp : 1 ≤ p) :
    (MvPolynomial.pderiv (0 : Fin 2)) (frobeniusBinomialPoly F p) ≠ 0 ∧
      Polynomial.derivative (MvPolynomial.finSuccEquiv F 1 (frobeniusBinomialPoly F p)) ≠ 0 := by
  have hp_ne : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (MvPolynomial.pderiv (0 : Fin 2)) (frobeniusBinomialPoly F p) ≠ 0 := by
    unfold frobeniusBinomialPoly
    rw [map_sub, pderiv_pow_eq 0 (MvPolynomial.X 0) p hp, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide), sub_zero, mul_one]
    intro h0
    have hcoeff := congrArg (fun q : MvPolynomial (Fin 2) F => q.coeff (Finsupp.single 0 (p - 1))) h0
    simp only [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow,
      ↓reduceIte, mul_one] at hcoeff
    exact hp_ne hcoeff
  have hmap : MvPolynomial.finSuccEquiv F 1 (frobeniusBinomialPoly F p) =
      Polynomial.X ^ p - Polynomial.C (MvPolynomial.X 0) := by
    unfold frobeniusBinomialPoly
    rw [map_sub, map_pow, MvPolynomial.finSuccEquiv_X_zero,
      show (1 : Fin 2) = Fin.succ 0 by decide, MvPolynomial.finSuccEquiv_X_succ]
  have h2 : Polynomial.derivative (MvPolynomial.finSuccEquiv F 1 (frobeniusBinomialPoly F p)) ≠ 0 := by
    rw [hmap, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
    intro h0
    have hcoeff := congrArg (fun q => (q.coeff (p - 1)).coeff 0) h0
    simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Polynomial.coeff_zero,
      AddMonoidAlgebra.coeff_zero] at hcoeff
    have hcast : ((p : MvPolynomial (Fin 1) F)).coeff 0 = (p : F) := by
      rw [← map_natCast (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F), MvPolynomial.coeff_C]
      simp only [↓reduceIte]
    rw [hcast] at hcoeff
    exact hp_ne hcoeff
  exact ⟨h1, h2⟩

/-- In characteristic prime `p`, `(X_0 - C r) ^ p = X_0 ^ p - C (r ^ p)` factors as a pure `p`-th
power whose derivative vanishes identically. -/
theorem frobenius_linear_power_collapse {F : Type} [Field F] {p : Nat} [Fact (Nat.Prime p)]
    [CharP F p] (r : F) :
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C r) ^ p =
        MvPolynomial.X (0 : Fin 2) ^ p - MvPolynomial.C (r ^ p) ∧
      (MvPolynomial.pderiv (0 : Fin 2))
          (MvPolynomial.X (0 : Fin 2) ^ p - MvPolynomial.C (r ^ p)) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [sub_pow_char, ← map_pow]
  · rw [map_sub, pderiv_pow_char_eq_zero, MvPolynomial.pderiv_C, sub_zero]

end PositiveCharacteristicObstruction

section SanitizationAndBaurStrassen

/-- Remap a gate wire index `i` at list position `idx` to index `i + 1` if in-bounds (`i < idx`),
or to the prepended zero constant gate `0` if out-of-bounds. -/
def sanitizeIdx (idx i : Nat) : Nat :=
  if i < idx then i + 1 else 0

/-- Remap wire references in a single `AlgGate R n` at position `idx`. -/
def sanitizeGate {R : Type} {n : Nat} (idx : Nat) : AlgGate R n → AlgGate R n
  | .const c => .const c
  | .var v => .var v
  | .add i j => .add (sanitizeIdx idx i) (sanitizeIdx idx j)
  | .mul i j => .mul (sanitizeIdx idx i) (sanitizeIdx idx j)

/-- Recursively sanitize a list of gates starting from original wire index `idx`. -/
def sanitizeGates {R : Type} {n : Nat} : Nat → List (AlgGate R n) → List (AlgGate R n)
  | _, [] => []
  | idx, g :: gs => sanitizeGate idx g :: sanitizeGates (idx + 1) gs

/-- Convert any `AlgCircuit R n` into a `WellFormed = true` circuit by prepending `.const 0` at
wire `0`, shifting valid wire references by `+ 1`, and redirecting out-of-range references to `0`. -/
def sanitizeAlgCircuit {R : Type} [Zero R] {n : Nat} (C : AlgCircuit R n) : AlgCircuit R n where
  gates := .const 0 :: sanitizeGates 0 C.gates
  out := sanitizeIdx C.gates.length C.out

private theorem sanitizeGates_length {R : Type} {n : Nat} :
    ∀ (idx : Nat) (gs : List (AlgGate R n)), (sanitizeGates idx gs).length = gs.length
  | _, [] => rfl
  | idx, _ :: gs => by simp only [sanitizeGates, List.length_cons, sanitizeGates_length (idx + 1) gs]

private theorem sanitizeIdx_lt_succ (idx i : Nat) : sanitizeIdx idx i < idx + 1 := by
  unfold sanitizeIdx
  split_ifs with h
  · omega
  · omega

private theorem sanitizeGate_valid {R : Type} {n : Nat} (idx : Nat) (g : AlgGate R n) :
    (sanitizeGate idx g).valid (idx + 1) = true := by
  cases g with
  | const _ => rfl
  | var _ => rfl
  | add i j =>
    simp only [sanitizeGate, AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨sanitizeIdx_lt_succ idx i, sanitizeIdx_lt_succ idx j⟩
  | mul i j =>
    simp only [sanitizeGate, AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨sanitizeIdx_lt_succ idx i, sanitizeIdx_lt_succ idx j⟩

private theorem sanitizeGates_valid {R : Type} {n : Nat} :
    ∀ (gs : List (AlgGate R n)) (idx : Nat),
      algGatesValid (idx + 1) (sanitizeGates idx gs) = true
  | [], _ => rfl
  | g :: gs, idx => by
    simp only [sanitizeGates, algGatesValid, Bool.and_eq_true]
    exact ⟨sanitizeGate_valid idx g, sanitizeGates_valid gs (idx + 1)⟩

private theorem sanitizeAlgCircuit_wellFormed {R : Type} [Zero R] {n : Nat}
    (C : AlgCircuit R n) : (sanitizeAlgCircuit C).WellFormed = true := by
  unfold sanitizeAlgCircuit AlgCircuit.WellFormed
  dsimp only
  simp only [algGatesValid, AlgGate.valid, Bool.and_eq_true, Bool.true_and, decide_eq_true_eq,
    List.length_cons, sanitizeGates_length]
  exact ⟨sanitizeGates_valid C.gates 0, sanitizeIdx_lt_succ C.gates.length C.out⟩

private theorem getD_sanitizeIdx_eq {α : Type} (v0 : α) (svals vals : List α) (idx : Nat)
    (hlen : vals.length = idx) (hz : svals.getD 0 v0 = v0)
    (hshift : ∀ k < idx, svals.getD (k + 1) v0 = vals.getD k v0) (i : Nat) :
    svals.getD (sanitizeIdx idx i) v0 = vals.getD i v0 := by
  unfold sanitizeIdx
  split_ifs with h
  · exact hshift i h
  · have hge : vals.length ≤ i := by omega
    rw [hz, List.getD_eq_default vals v0 hge]

private theorem evalAlgGates_sanitize {R S : Type} [Zero R] [CommRing S] {n : Nat}
    (constMap : R → S) (h0 : constMap 0 = 0) (varMap : Fin n → S) :
    ∀ (gs : List (AlgGate R n)) (idx : Nat) (vals svals : List S),
      vals.length = idx →
      svals.length = idx + 1 →
      svals.getD 0 0 = 0 →
      (∀ k < idx, svals.getD (k + 1) 0 = vals.getD k 0) →
      (evalAlgGates constMap varMap svals (sanitizeGates idx gs)).length =
          idx + gs.length + 1 ∧
        (evalAlgGates constMap varMap vals gs).length = idx + gs.length ∧
        (evalAlgGates constMap varMap svals (sanitizeGates idx gs)).getD 0 0 = 0 ∧
        ∀ k < idx + gs.length,
          (evalAlgGates constMap varMap svals (sanitizeGates idx gs)).getD (k + 1) 0 =
            (evalAlgGates constMap varMap vals gs).getD k 0
  | [], idx, vals, svals, hlen, hslen, hz, hshift => by
    simp only [sanitizeGates, evalAlgGates, List.length_nil, Nat.add_zero]
    exact ⟨hslen, hlen, hz, hshift⟩
  | g :: gs, idx, vals, svals, hlen, hslen, hz, hshift => by
    have hgate : evalAlgGate constMap varMap svals (sanitizeGate idx g) =
        evalAlgGate constMap varMap vals g := by
      cases g with
      | const c => rfl
      | var v => rfl
      | add i j =>
        simp only [sanitizeGate, evalAlgGate]
        rw [getD_sanitizeIdx_eq 0 svals vals idx hlen hz hshift i,
          getD_sanitizeIdx_eq 0 svals vals idx hlen hz hshift j]
      | mul i j =>
        simp only [sanitizeGate, evalAlgGate]
        rw [getD_sanitizeIdx_eq 0 svals vals idx hlen hz hshift i,
          getD_sanitizeIdx_eq 0 svals vals idx hlen hz hshift j]
    have hlen' : (vals ++ [evalAlgGate constMap varMap vals g]).length = idx + 1 := by
      simp only [List.length_append, List.length_singleton, hlen]
    have hslen' :
        (svals ++ [evalAlgGate constMap varMap svals (sanitizeGate idx g)]).length = idx + 1 + 1 := by
      simp only [List.length_append, List.length_singleton, hslen]
    have hz' : (svals ++ [evalAlgGate constMap varMap svals (sanitizeGate idx g)]).getD 0 0 = 0 := by
      have hspos : 0 < svals.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hspos]
      simpa [List.getD_eq_getElem?_getD] using hz
    have hshift' : ∀ k < idx + 1,
        (svals ++ [evalAlgGate constMap varMap svals (sanitizeGate idx g)]).getD (k + 1) 0 =
          (vals ++ [evalAlgGate constMap varMap vals g]).getD k 0 := by
      intro k hk
      by_cases hki : k = idx
      · rw [hki]
        have hs1 : (svals ++ [evalAlgGate constMap varMap svals (sanitizeGate idx g)]).getD
            (idx + 1) 0 =
            evalAlgGate constMap varMap svals (sanitizeGate idx g) := by
          rw [← hslen]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have hs2 : (vals ++ [evalAlgGate constMap varMap vals g]).getD idx 0 =
            evalAlgGate constMap varMap vals g := by
          rw [← hlen]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hs1, hs2, hgate]
      · have hk_lt : k < idx := by omega
        have hk1_lt : k + 1 < svals.length := by omega
        have hk2_lt : k < vals.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk1_lt,
          List.getElem?_append_left hk2_lt]
        simpa [List.getD_eq_getElem?_getD] using hshift k hk_lt
    have ih := evalAlgGates_sanitize constMap h0 varMap gs (idx + 1)
      (vals ++ [evalAlgGate constMap varMap vals g])
      (svals ++ [evalAlgGate constMap varMap svals (sanitizeGate idx g)]) hlen' hslen' hz' hshift'
    have h1 := ih.1
    have h2 := ih.2.1
    simp only [sanitizeGates, evalAlgGates, List.length_cons]
    refine ⟨by omega, by omega, ih.2.2.1, ?_⟩
    intro k hk
    exact ih.2.2.2 k (by omega)

private theorem evalGateDegs_sanitize {R : Type} {n : Nat} :
    ∀ (gs : List (AlgGate R n)) (idx : Nat) (degs sdegs : List Nat),
      degs.length = idx →
      sdegs.length = idx + 1 →
      sdegs.getD 0 0 = 0 →
      (∀ k < idx, sdegs.getD (k + 1) 0 = degs.getD k 0) →
      (evalGateDegs sdegs (sanitizeGates idx gs)).length = idx + gs.length + 1 ∧
        (evalGateDegs degs gs).length = idx + gs.length ∧
        (evalGateDegs sdegs (sanitizeGates idx gs)).getD 0 0 = 0 ∧
        ∀ k < idx + gs.length,
          (evalGateDegs sdegs (sanitizeGates idx gs)).getD (k + 1) 0 =
            (evalGateDegs degs gs).getD k 0
  | [], idx, degs, sdegs, hlen, hslen, hz, hshift => by
    simp only [sanitizeGates, evalGateDegs, List.length_nil, Nat.add_zero]
    exact ⟨hslen, hlen, hz, hshift⟩
  | g :: gs, idx, degs, sdegs, hlen, hslen, hz, hshift => by
    have hgate : evalGateDeg sdegs (sanitizeGate idx g) = evalGateDeg degs g := by
      cases g with
      | const _ => rfl
      | var _ => rfl
      | add i j =>
        simp only [sanitizeGate, evalGateDeg]
        rw [getD_sanitizeIdx_eq 0 sdegs degs idx hlen hz hshift i,
          getD_sanitizeIdx_eq 0 sdegs degs idx hlen hz hshift j]
      | mul i j =>
        simp only [sanitizeGate, evalGateDeg]
        rw [getD_sanitizeIdx_eq 0 sdegs degs idx hlen hz hshift i,
          getD_sanitizeIdx_eq 0 sdegs degs idx hlen hz hshift j]
    have hlen' : (degs ++ [evalGateDeg degs g]).length = idx + 1 := by
      simp only [List.length_append, List.length_singleton, hlen]
    have hslen' : (sdegs ++ [evalGateDeg sdegs (sanitizeGate idx g)]).length = idx + 1 + 1 := by
      simp only [List.length_append, List.length_singleton, hslen]
    have hz' : (sdegs ++ [evalGateDeg sdegs (sanitizeGate idx g)]).getD 0 0 = 0 := by
      have hspos : 0 < sdegs.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hspos]
      simpa [List.getD_eq_getElem?_getD] using hz
    have hshift' : ∀ k < idx + 1,
        (sdegs ++ [evalGateDeg sdegs (sanitizeGate idx g)]).getD (k + 1) 0 =
          (degs ++ [evalGateDeg degs g]).getD k 0 := by
      intro k hk
      by_cases hki : k = idx
      · rw [hki]
        have hs1 : (sdegs ++ [evalGateDeg sdegs (sanitizeGate idx g)]).getD (idx + 1) 0 =
            evalGateDeg sdegs (sanitizeGate idx g) := by
          rw [← hslen]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have hs2 : (degs ++ [evalGateDeg degs g]).getD idx 0 = evalGateDeg degs g := by
          rw [← hlen]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hs1, hs2, hgate]
      · have hk_lt : k < idx := by omega
        have hk1_lt : k + 1 < sdegs.length := by omega
        have hk2_lt : k < degs.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk1_lt,
          List.getElem?_append_left hk2_lt]
        simpa [List.getD_eq_getElem?_getD] using hshift k hk_lt
    have ih := evalGateDegs_sanitize gs (idx + 1)
      (degs ++ [evalGateDeg degs g]) (sdegs ++ [evalGateDeg sdegs (sanitizeGate idx g)])
      hlen' hslen' hz' hshift'
    have h1 := ih.1
    have h2 := ih.2.1
    simp only [sanitizeGates, evalGateDegs, List.length_cons]
    refine ⟨by omega, by omega, ih.2.2.1, ?_⟩
    intro k hk
    exact ih.2.2.2 k (by omega)

/-- Specification of `sanitizeAlgCircuit`: guarantees `WellFormed = true`, preserves `toMvPoly`
and `formalDegree` exactly, and increases `size` by `1`. -/
theorem sanitizeAlgCircuit_spec {R : Type} [CommRing R] {n : Nat} (C : AlgCircuit R n) :
    (sanitizeAlgCircuit C).WellFormed = true ∧
      (sanitizeAlgCircuit C).toMvPoly = C.toMvPoly ∧
      (sanitizeAlgCircuit C).formalDegree = C.formalDegree ∧
      (sanitizeAlgCircuit C).size = C.size + 1 := by
  have hwf := sanitizeAlgCircuit_wellFormed C
  have hmv : (sanitizeAlgCircuit C).toMvPoly = C.toMvPoly := by
    unfold sanitizeAlgCircuit AlgCircuit.toMvPoly AlgCircuit.evalHom
    dsimp only [evalAlgGates, evalAlgGate]
    rw [List.nil_append]
    have h0 : (MvPolynomial.C (0 : R) : MvPolynomial (Fin n) R) = 0 := MvPolynomial.C_0
    have hev := evalAlgGates_sanitize (R := R) (S := MvPolynomial (Fin n) R)
      MvPolynomial.C h0 MvPolynomial.X C.gates 0 [] [MvPolynomial.C 0] rfl rfl
      (by simp [h0]) (fun k hk => absurd hk (Nat.not_lt_zero k))
    have hlen_vals : (evalAlgGates MvPolynomial.C MvPolynomial.X [] C.gates).length =
        C.gates.length := by simpa using hev.2.1
    exact getD_sanitizeIdx_eq (0 : MvPolynomial (Fin n) R)
      (evalAlgGates MvPolynomial.C MvPolynomial.X [MvPolynomial.C 0] (sanitizeGates 0 C.gates))
      (evalAlgGates MvPolynomial.C MvPolynomial.X [] C.gates) C.gates.length hlen_vals hev.2.2.1
      (fun k hk => hev.2.2.2 k (by simpa using hk)) C.out
  have hdeg : (sanitizeAlgCircuit C).formalDegree = C.formalDegree := by
    unfold sanitizeAlgCircuit AlgCircuit.formalDegree
    dsimp only [evalGateDegs, evalGateDeg]
    rw [List.nil_append]
    have hev := evalGateDegs_sanitize C.gates 0 [] [0] rfl rfl rfl
      (fun k hk => absurd hk (Nat.not_lt_zero k))
    have hlen_degs : (evalGateDegs ([] : List Nat) C.gates).length = C.gates.length := by
      simpa using hev.2.1
    exact getD_sanitizeIdx_eq 0
      (evalGateDegs [0] (sanitizeGates 0 C.gates))
      (evalGateDegs ([] : List Nat) C.gates) C.gates.length hlen_degs hev.2.2.1
      (fun k hk => hev.2.2.2 k (by simpa using hk)) C.out
  have hsize : (sanitizeAlgCircuit C).size = C.size + 1 := by
    simp only [sanitizeAlgCircuit, AlgCircuit.size, List.length_cons, sanitizeGates_length]
  exact ⟨hwf, hmv, hdeg, hsize⟩

/-- **Kaltofen Factor Circuit with Simultaneous Baur–Strassen Gradient
(`kaltofen_factor_with_gradient`):**
For any circuit `C_f` computing a nonzero polynomial `f` over `[Field F] [CharZero F]` and any
divisor `g ∣ f`, constructs a `WellFormed = true` circuit `C_g` computing `g` AND a well-formed
multi-output arithmetic DAG `G` simultaneously computing `g` and all `n` partial derivatives
`∂g/∂X_i` in size `≤ 5 * C_g.size` and multiplicative cost `≤ 3 * (LinArithDAG.ofAlgCircuit C_g).multCost`. -/
theorem kaltofen_factor_with_gradient
    {F : Type} [Field F] [CharZero F] [DecidableEq F] {n : Nat}
    (C_f : AlgCircuit F n) {f g : MvPolynomial (Fin n) F}
    (hCf : C_f.toMvPoly = f) (hf : f ≠ 0) (hdvd : g ∣ f) :
    ∃ (C_g : AlgCircuit F n) (G : MultiOutLinArithDAG F n (n + 1)),
      C_g.WellFormed = true ∧
      C_g.toMvPoly = g ∧
      C_g.formalDegree ≤ g.totalDegree ∧
      C_g.size ≤ kaltofenFactorSizeBound n C_f.formalDegree C_f.size g.totalDegree + 1 ∧
      G.WellFormed = true ∧
      G.size ≤ 5 * C_g.size ∧
      G.multCost ≤ 3 * (LinArithDAG.ofAlgCircuit C_g).multCost ∧
      G.toMvPolyVec 0 = g ∧
      (∀ i : Fin n, G.toMvPolyVec i.succ = (MvPolynomial.pderiv i) g) := by
  obtain ⟨C_raw, hraw_mv, hraw_deg, hraw_size⟩ := kaltofen_factor_circuit C_f hCf hf hdvd
  let C_g := sanitizeAlgCircuit C_raw
  obtain ⟨hwf, hmv, hdeg, hsize⟩ := sanitizeAlgCircuit_spec C_raw
  have hCg_mv : C_g.toMvPoly = g := hmv.trans hraw_mv
  have hgrad := algCircuit_reverse_gradient C_g hwf
  have hsz : C_g.size = C_raw.size + 1 := hsize
  refine ⟨C_g, gradAlgCircuit C_g, hwf, hCg_mv, ?_, ?_, hgrad.1, hgrad.2.2.1,
    hgrad.2.2.2.1, ?_, ?_⟩
  · exact le_trans (le_of_eq hdeg) hraw_deg
  · exact le_trans (le_of_eq hsz) (Nat.add_le_add_right hraw_size 1)
  · rw [hgrad.2.2.2.2.1, hCg_mv]
  · intro i; rw [hgrad.2.2.2.2.2.1 i, hCg_mv]

end SanitizationAndBaurStrassen

section UnconditionalAlgNWHittingSets

private theorem finSuccEquiv_rename_succ {R : Type} [CommRing R] (ℓ : Nat)
    (p : MvPolynomial (Fin ℓ) R) :
    (MvPolynomial.finSuccEquiv R ℓ) (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C]
    exact (MvPolynomial.finSuccEquiv R ℓ).commutes a
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.rename_X, map_mul, hp, MvPolynomial.finSuccEquiv_X_succ, ← map_mul]

/-- Given a circuit `C_g` computing `X_0 - p(X_1, ..., X_ℓ)`, extract an `ℓ`-variate circuit
evaluating `p(x_0, ..., x_{ℓ-1}) = -C_g(0, x_0, ..., x_{ℓ-1})`. -/
def extractRootCircuit {R : Type} [CommRing R] {ℓ : Nat} (C_g : AlgCircuit R (ℓ + 1)) :
    AlgCircuit R ℓ :=
  let b0 := AlgBuilder.init R ℓ
  let sVars := emitPrefixVars b0 ℓ (le_refl ℓ)
  let varWires : Fin (ℓ + 1) → Nat := Fin.cases 0 (fun i => sVars.2 i.val)
  let s1 := sVars.1.embedCircuit C_g varWires
  let sNeg := s1.1.emitNeg s1.2
  sNeg.1.toCircuit sNeg.2

/-- Specification of `extractRootCircuit`: evaluates `-C_g(0, X)`, preserves `formalDegree ≤
C_g.formalDegree`, and satisfies `size = C_g.size + ℓ + 4`. -/
theorem extractRootCircuit_spec {R : Type} [CommRing R] {ℓ : Nat} (C_g : AlgCircuit R (ℓ + 1)) :
    (extractRootCircuit C_g).toMvPoly =
        -(MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases (0 : MvPolynomial (Fin ℓ) R) MvPolynomial.X))
          C_g.toMvPoly ∧
      (extractRootCircuit C_g).formalDegree ≤ C_g.formalDegree ∧
      (extractRootCircuit C_g).size = C_g.size + ℓ + 4 := by
  let ι : R →+* MvPolynomial (Fin ℓ) R := MvPolynomial.C
  let x : Fin ℓ → MvPolynomial (Fin ℓ) R := MvPolynomial.X
  let b0 := AlgBuilder.init R ℓ
  let sVars := emitPrefixVars b0 ℓ (le_refl ℓ)
  let varWires : Fin (ℓ + 1) → Nat := Fin.cases 0 (fun i => sVars.2 i.val)
  let s1 := sVars.1.embedCircuit C_g varWires
  let sNeg := s1.1.emitNeg s1.2
  have hdef : extractRootCircuit C_g = sNeg.1.toCircuit sNeg.2 := rfl
  rw [hdef]
  obtain ⟨hb0_seed, hb0_len⟩ := AlgBuilder.init_seeded R ℓ
  obtain ⟨hpref_v, hlen_v, hwires_v⟩ := emitPrefixVars_spec b0 ℓ (le_refl ℓ) hb0_seed ι x
  have hb1_seed : sVars.1.Seeded := hb0_seed.mono hpref_v
  have hbase1 := hb1_seed.base_wires ι x
  have hvars : ∀ v : Fin (ℓ + 1), varWires v < sVars.1.gates.length := by
    intro v
    cases v using Fin.cases with
    | zero => dsimp only [varWires, Fin.cases_zero]; exact lt_of_lt_of_le (by omega) hbase1.1
    | succ i => dsimp only [varWires, Fin.cases_succ]; exact (hwires_v i.val i.isLt).1
  obtain ⟨hpref_1, hlen_1, _hlt_1, heval_1, hdeg_1⟩ :=
    sVars.1.embedCircuit_spec hb1_seed C_g varWires hvars ι x
  have hb2_seed : s1.1.Seeded := hb1_seed.mono hpref_1
  obtain ⟨_hpref_n, hlen_n, _hlt_n, heval_n, hdeg_n⟩ := s1.1.emitNeg_spec hb2_seed s1.2 ι x
  have hvar_eval :
      (fun v : Fin (ℓ + 1) => sVars.1.evalWire ι x (varWires v)) =
        Fin.cases (0 : MvPolynomial (Fin ℓ) R) x := by
    funext v
    cases v using Fin.cases with
    | zero => dsimp only [varWires, Fin.cases_zero]; exact hbase1.2.1
    | succ i => dsimp only [varWires, Fin.cases_succ]; exact (hwires_v i.val i.isLt).2.1
  have hvar_deg : ∀ v : Fin (ℓ + 1), sVars.1.wireDeg (varWires v) ≤ 1 := by
    intro v
    cases v using Fin.cases with
    | zero =>
      dsimp only [varWires, Fin.cases_zero]
      rw [hbase1.2.2.2.2.1]; omega
    | succ i =>
      dsimp only [varWires, Fin.cases_succ]
      exact le_of_eq (hwires_v i.val i.isLt).2.2
  have hpoly :
      (sNeg.1.toCircuit sNeg.2).toMvPoly =
        -(MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases (0 : MvPolynomial (Fin ℓ) R) MvPolynomial.X))
          C_g.toMvPoly := by
    change (sNeg.1.toCircuit sNeg.2).evalHom ι x = _
    rw [AlgBuilder.evalHom_toCircuit, heval_n, heval_1, hvar_eval, ← AlgCircuit.eval₂Hom_toMvPoly]
  have hdeg : (sNeg.1.toCircuit sNeg.2).formalDegree ≤ C_g.formalDegree := by
    calc (sNeg.1.toCircuit sNeg.2).formalDegree
        = sNeg.1.wireDeg sNeg.2 := AlgBuilder.formalDegree_toCircuit _ _
      _ = s1.1.wireDeg s1.2 := hdeg_n
      _ ≤ C_g.formalDegree * 1 := hdeg_1 1 hvar_deg
      _ = C_g.formalDegree := Nat.mul_one _
  have hsize : (sNeg.1.toCircuit sNeg.2).size = C_g.size + ℓ + 4 := by
    change sNeg.1.gates.length + 1 = C_g.numGates + 1 + ℓ + 4
    have hb0' : b0.gates.length = 3 := hb0_len
    have hv' : sVars.1.gates.length = b0.gates.length + ℓ := hlen_v
    have h1' : s1.1.gates.length = sVars.1.gates.length + C_g.numGates := hlen_1
    have hn' : sNeg.1.gates.length = s1.1.gates.length + 1 := hlen_n
    omega
  exact ⟨hpoly, hdeg, hsize⟩

/-- Polynomial size bound on univariate root extraction `X_0 - p(X_1, ..., X_ℓ) ∣ Q` via
Kaltofen's factoring theorem. -/
def kaltofenRootSizeBound (ℓ dp s_Q D_Q : Nat) : Nat :=
  kaltofenFactorSizeBound (ℓ + 1) D_Q s_Q dp + ℓ + 4

/-- Monotonicity of `kaltofenRootSizeBound` in `(s_Q, D_Q)`, matching the hypothesis of
`algNW_abstract_factoring_hsg`. -/
theorem kaltofenRootSizeBound_mono (ℓ dp : Nat) {s₁ s₂ d₁ d₂ : Nat}
    (hs : s₁ ≤ s₂) (hd : d₁ ≤ d₂) :
    kaltofenRootSizeBound ℓ dp s₁ d₁ ≤ kaltofenRootSizeBound ℓ dp s₂ d₂ := by
  unfold kaltofenRootSizeBound
  have hfac := kaltofenFactorSizeBound_mono (le_refl (ℓ + 1)) hd hs (le_refl dp)
  omega

private theorem totalDegree_X_sub_rename_succ_le {F : Type} [CommRing F] {ℓ : Nat}
    (p : MvPolynomial (Fin ℓ) F) (hp : 1 ≤ p.totalDegree) :
    (MvPolynomial.X (0 : Fin (ℓ + 1)) - MvPolynomial.rename Fin.succ p).totalDegree ≤ p.totalDegree := by
  have h1 : (MvPolynomial.X (0 : Fin (ℓ + 1)) : MvPolynomial (Fin (ℓ + 1)) F).totalDegree ≤ 1 := by
    by_cases h10 : (1 : F) = 0
    · have hz : (MvPolynomial.X (0 : Fin (ℓ + 1)) : MvPolynomial (Fin (ℓ + 1)) F) = 0 := by
        rw [← one_mul (MvPolynomial.X 0), ← MvPolynomial.C_1, h10, MvPolynomial.C_0, zero_mul]
      rw [hz, MvPolynomial.totalDegree_zero]; exact Nat.zero_le 1
    · have : Nontrivial F := ⟨⟨1, 0, h10⟩⟩
      rw [MvPolynomial.totalDegree_X]
  have h2 : (MvPolynomial.rename (Fin.succ : Fin ℓ → Fin (ℓ + 1)) p).totalDegree ≤ p.totalDegree :=
    MvPolynomial.totalDegree_rename_le Fin.succ p
  exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (le_trans h1 hp) h2)

/-- **Constructive `AlgebraicFactoringBound` Witness Over Characteristic Zero
(`kaltofenFactoringBound`):**
Discharges `AlgebraicNisanWigdersonHSG.AlgebraicFactoringBound F` using `kaltofen_factor_circuit`
for any field `F` of characteristic zero. -/
noncomputable def kaltofenFactoringBound (F : Type) [Field F] [CharZero F] [DecidableEq F] :
    AlgebraicFactoringBound F where
  factorSizeBound := kaltofenRootSizeBound
  factor_root_circuit := by
    intro ℓ p C_Q hQ hroot
    by_cases hp0 : p.totalDegree = 0
    · have hpC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0
      obtain ⟨hmv, hdeg, hsize, _, _⟩ := constCircuit_spec ℓ (p.coeff 0)
      refine ⟨constCircuit ℓ (p.coeff 0), hmv.trans hpC.symm, by omega, ?_⟩
      unfold kaltofenRootSizeBound kaltofenFactorSizeBound
      omega
    · have hp_pos : 1 ≤ p.totalDegree := by omega
      let g : MvPolynomial (Fin (ℓ + 1)) F := MvPolynomial.X 0 - MvPolynomial.rename Fin.succ p
      have hfin_g : (MvPolynomial.finSuccEquiv F ℓ) g = Polynomial.X - Polynomial.C p := by
        dsimp only [g]
        rw [map_sub, MvPolynomial.finSuccEquiv_X_zero, finSuccEquiv_rename_succ]
      have hdvd_univar : Polynomial.X - Polynomial.C p ∣ (MvPolynomial.finSuccEquiv F ℓ) C_Q.toMvPoly :=
        Polynomial.dvd_iff_isRoot.mpr hroot
      have hdvd_g : g ∣ C_Q.toMvPoly := by
        have hback := (MvPolynomial.finSuccEquiv F ℓ).symm.toRingHom.map_dvd hdvd_univar
        simpa [← hfin_g] using hback
      obtain ⟨C_g, hCg_mv, hCg_deg, hCg_size⟩ :=
        kaltofen_factor_circuit C_Q rfl hQ hdvd_g
      let C_p := extractRootCircuit C_g
      obtain ⟨hCp_mv, hCp_deg, hCp_size⟩ := extractRootCircuit_spec C_g
      have hg_deg : g.totalDegree ≤ p.totalDegree := totalDegree_X_sub_rename_succ_le p hp_pos
      have hCp_toMv : C_p.toMvPoly = p := by
        rw [hCp_mv, hCg_mv]
        dsimp only [g]
        rw [map_sub, MvPolynomial.eval₂Hom_X', Fin.cases_zero]
        have hren :
            (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases (0 : MvPolynomial (Fin ℓ) F) MvPolynomial.X))
              (MvPolynomial.rename Fin.succ p) = p := by
          have hcomp :
              (MvPolynomial.eval₂Hom MvPolynomial.C
                  (Fin.cases (0 : MvPolynomial (Fin ℓ) F) MvPolynomial.X)).comp
                (MvPolynomial.rename (Fin.succ : Fin ℓ → Fin (ℓ + 1))).toRingHom =
              RingHom.id (MvPolynomial (Fin ℓ) F) := by
            apply MvPolynomial.ringHom_ext
            · intro r
              simp only [RingHom.coe_comp, Function.comp_def, AlgHom.toRingHom_eq_coe,
                RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.coe_eval₂Hom,
                MvPolynomial.eval₂_C, RingHom.id_apply]
            · intro i
              simp only [RingHom.coe_comp, Function.comp_def, AlgHom.toRingHom_eq_coe,
                RingHom.coe_coe, MvPolynomial.rename_X, MvPolynomial.coe_eval₂Hom,
                MvPolynomial.eval₂_X, Fin.cases_succ, RingHom.id_apply]
          exact DFunLike.congr_fun hcomp p
        change -(0 -
          (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases (0 : MvPolynomial (Fin ℓ) F) MvPolynomial.X))
            (MvPolynomial.rename Fin.succ p)) = p
        rw [hren]
        ring
      have hbound_mono :
          kaltofenFactorSizeBound (ℓ + 1) C_Q.formalDegree C_Q.size g.totalDegree ≤
            kaltofenFactorSizeBound (ℓ + 1) C_Q.formalDegree C_Q.size p.totalDegree :=
        kaltofenFactorSizeBound_mono (le_refl (ℓ + 1)) (le_refl C_Q.formalDegree)
          (le_refl C_Q.size) hg_deg
      refine ⟨C_p, hCp_toMv, le_trans hCp_deg (le_trans hCg_deg hg_deg), ?_⟩
      dsimp only [C_p]
      unfold kaltofenRootSizeBound
      omega

/-- **Unconditional Algebraic Nisan–Wigderson Hardness-to-HittingSet Theorem Over Characteristic Zero
(`kaltofen_algNW_hardness_to_hittingSet`):**
Eliminates the external `AlgebraicFactoringBound` assumption from `algNW_abstract_factoring_hsg`
via `kaltofenFactoringBound F`. -/
theorem kaltofen_algNW_hardness_to_hittingSet
    {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {m d ℓ a s_C D_C : Nat} {S : Fin m → Finset (Fin d)}
    (hS : PNP.HardnessVsRandomnessNW.IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) F)
    (hhard : ∀ C_p : AlgCircuit F ℓ, C_p.toMvPoly = p → C_p.formalDegree ≤ p.totalDegree →
      kaltofenRootSizeBound ℓ p.totalDegree
        (s_C + m * ((p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) + 1) + 5)
        (D_C * max 1 p.totalDegree) < C_p.size)
    {T : Finset F} (hT : D_C * p.totalDegree < T.card) :
    (algNWHittingSet hS p T).card ≤ T.card ^ d ∧
      PNP.SchwartzZippelPIT.IsHittingSetFor F (algNWHittingSet hS p T)
        fun C => C.size ≤ s_C ∧ C.formalDegree ≤ D_C :=
  algNW_abstract_factoring_hsg (kaltofenFactoringBound F) hS p
    (fun ℓ' dp _ _ _ _ hs hd => kaltofenRootSizeBound_mono ℓ' dp hs hd)
    hhard hT

end UnconditionalAlgNWHittingSets

section KabanetsImpagliazzoAndGrandAtlas

/-- **Permanent Power-Root & Kabanets–Impagliazzo `PIT` Connection
(`permanent_pow_and_kabanets_impagliazzo_atlas`):**
Combines Kabanets–Impagliazzo's `PIT ∈ P` dichotomy on `permanentFamily ℤ` with Kaltofen's
arbitrary-power closure `InVP F (permanentFamily F ^ e) ↔ InVP F (permanentFamily F)` over
characteristic-zero fields (`F`). -/
theorem permanent_pow_and_kabanets_impagliazzo_atlas
    (F : Type) [Field F] [CharZero F] [DecidableEq F] :
    ((PNP.ClockedAlternationCore.InBM_P PNP.SchwartzZippelPIT.circuitPITLang →
        ((∃ L, PNP.WilliamsBinaryInstantiation.InBM_NEXP L ∧ ¬PNP.ConstructiveKarpLipton.InPPoly L) ∨
          ¬PNP.SchwartzZippelPIT.InBitBoundedVP (permanentFamily ℤ)) ∧
        ((∃ L, PNP.WilliamsBinaryInstantiation.InBM_NEXP L ∧ ¬PNP.ConstructiveKarpLipton.InPPoly L) ∨
          ¬PNP.SchwartzZippelPIT.InUnitConstVP (permanentFamily ℤ))) ∧
      (PNP.ClockedAlternationCore.InBM_P PNP.SchwartzZippelPIT.circuitPITLang →
        NEXPSubsetPPoly →
        InVNP ℤ (permanentFamily ℤ) ∧
          ¬PNP.SchwartzZippelPIT.InBitBoundedVP (permanentFamily ℤ) ∧
          ¬PNP.SchwartzZippelPIT.InUnitConstVP (permanentFamily ℤ)) ∧
      (∀ e : Nat, 1 ≤ e →
        (InVP F (powFamily (permanentFamily F) (fun _ => e)) ↔ InVP F (permanentFamily F)))) :=
  ⟨fun hpit => kabanets_impagliazzo_pit_in_p_dichotomy hpit,
   fun hpit hnexp => pit_and_nexp_in_ppoly_separates_permanent_from_vp hpit hnexp,
   fun _ he => permanent_pow_inVP_iff_permanent_inVP he⟩

/-- **Grand Atlas Theorem for Kaltofen's Theorem and Closure of `VP` Under Multivariate Factoring
(`kaltofen_vp_factor_closure_atlas`):**
Unifies all pillars across the 4-module formalization over any `[Field F] [CharZero F] [DecidableEq F]`:
1. Monic shifting, coprime specialization, and characteristic-zero multiplicity elimination;
2. Constructive multivariate Hensel lifting to factor circuits;
3. Arbitrary-degree multivariate factor circuits and power-divisor circuits `g ^ e ∣ f`;
4. Asymptotic closure of `InVP F` under clean divisors and arbitrary power roots (`e ≥ 1`),
   including `permanentFamily`;
5. Simultaneous Baur–Strassen reverse-mode partial derivatives of any constructed factor;
6. Unconditional instantiation of `AlgebraicFactoringBound F` and algebraic NW HSGs;
7. Characteristic-`p` Frobenius inseparability separation (`X_0 ^ p - X_1` has zero derivatives). -/
theorem kaltofen_vp_factor_closure_atlas
    (F : Type) [Field F] [CharZero F] [DecidableEq F] :
    (∀ {n : Nat} (C_f : AlgCircuit F n) {f g : MvPolynomial (Fin n) F},
      C_f.toMvPoly = f → f ≠ 0 → g ∣ f →
      ∃ C_g : AlgCircuit F n,
        C_g.toMvPoly = g ∧
        C_g.formalDegree ≤ g.totalDegree ∧
        C_g.size ≤ kaltofenFactorSizeBound n C_f.formalDegree C_f.size g.totalDegree) ∧
    (∀ {n e : Nat}, 1 ≤ e → ∀ (C_f : AlgCircuit F n) {f g : MvPolynomial (Fin n) F},
      C_f.toMvPoly = f → f ≠ 0 → g ^ e ∣ f →
      ∃ C_g : AlgCircuit F n,
        C_g.toMvPoly = g ∧
        C_g.formalDegree ≤ g.totalDegree ∧
        e * g.totalDegree ≤ C_f.formalDegree ∧
        C_g.formalDegree ≤ C_f.formalDegree / e ∧
        C_g.size ≤ kaltofenFactorSizeBound n C_f.formalDegree C_f.size (C_f.formalDegree / e)) ∧
    (∀ {P Q : PolyFamily F},
      InVP F P →
      (hvars : ∀ n : Nat, Q.numVars n = P.numVars n) →
      (∀ n : Nat, familyPoly P n ≠ 0 →
        MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly Q n) ∣ familyPoly P n) →
      (∀ n : Nat, familyPoly P n = 0 → familyPoly Q n = 0) →
      InVP F Q) ∧
    (∀ (P : PolyFamily F) {e : Nat}, 1 ≤ e →
      (InVP F (powFamily P (fun _ => e)) ↔ InVP F P)) ∧
    (∀ {n : Nat} (C_f : AlgCircuit F n) {f g : MvPolynomial (Fin n) F},
      C_f.toMvPoly = f → f ≠ 0 → g ∣ f →
      ∃ (C_g : AlgCircuit F n) (G : MultiOutLinArithDAG F n (n + 1)),
        C_g.WellFormed = true ∧ C_g.toMvPoly = g ∧ G.WellFormed = true ∧
        G.size ≤ 5 * C_g.size ∧ G.toMvPolyVec 0 = g ∧
        (∀ i : Fin n, G.toMvPolyVec i.succ = (MvPolynomial.pderiv i) g)) ∧
    (∀ {m d ℓ a s_C D_C : Nat} {S : Fin m → Finset (Fin d)}
      (hS : PNP.HardnessVsRandomnessNW.IsNWDesign m d ℓ a S)
      (p : MvPolynomial (Fin ℓ) F),
      (∀ C_p : AlgCircuit F ℓ, C_p.toMvPoly = p → C_p.formalDegree ≤ p.totalDegree →
        kaltofenRootSizeBound ℓ p.totalDegree
          (s_C + m * ((p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) + 1) + 5)
          (D_C * max 1 p.totalDegree) < C_p.size) →
      ∀ {T : Finset F}, D_C * p.totalDegree < T.card →
        (algNWHittingSet hS p T).card ≤ T.card ^ d ∧
        PNP.SchwartzZippelPIT.IsHittingSetFor F (algNWHittingSet hS p T)
          fun C => C.size ≤ s_C ∧ C.formalDegree ≤ D_C) ∧
    ((∀ {K : Type} [CommRing K] {p : Nat} [CharP K p],
      (MvPolynomial.pderiv (0 : Fin 2)) (frobeniusBinomialPoly K p) = 0 ∧
      Polynomial.derivative (MvPolynomial.finSuccEquiv K 1 (frobeniusBinomialPoly K p)) = 0) ∧
     (∀ {p : Nat}, 1 ≤ p →
      (MvPolynomial.pderiv (0 : Fin 2)) (frobeniusBinomialPoly F p) ≠ 0 ∧
      Polynomial.derivative (MvPolynomial.finSuccEquiv F 1 (frobeniusBinomialPoly F p)) ≠ 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n C_f f g hCf hf hdvd
    exact kaltofen_factor_circuit C_f hCf hf hdvd
  · intro n e he C_f f g hCf hf hdvd
    exact kaltofen_factor_circuit_of_pow_dvd he C_f hCf hf hdvd
  · intro P Q hP hvars hdvd hzero
    exact kaltofen_inVP_of_dvd_zeroPreserving hP hvars hdvd hzero
  · intro P e he
    exact kaltofen_inVP_pow_const_iff P he
  · intro n C_f f g hCf hf hdvd
    obtain ⟨C_g, G, hwf, hmv, _hdeg, _hsize, hGwf, hGsize, _hmc, hG0, hGi⟩ :=
      kaltofen_factor_with_gradient C_f hCf hf hdvd
    exact ⟨C_g, G, hwf, hmv, hGwf, hGsize, hG0, hGi⟩
  · intro m d ℓ a s_C D_C S hS p hhard T hT
    exact kaltofen_algNW_hardness_to_hittingSet hS p hhard hT
  · refine ⟨fun {K} _ {p} _ => ⟨frobeniusBinomial_charP_pderiv_zero.1,
        frobeniusBinomial_charP_univar_deriv_zero.1⟩,
      fun {_} hp => frobeniusBinomial_charZero_deriv_nonzero hp⟩

end KabanetsImpagliazzoAndGrandAtlas

end PNP.AlgebraicFactorClosureAtlas