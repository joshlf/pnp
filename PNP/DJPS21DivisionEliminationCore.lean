/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StrassenHomogenizationCore
import PNP.StrassenDivisionEliminationTheorem
import PNP.DGIJL24LocalBorderWaringCore
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic

/-!
# DJPS '21 Division Elimination for Low-Degree Divisors (`PNP.DJPS21DivisionEliminationCore`)

Zero-black-box Lean 4 formalization of Section 3.1, Section 3.2, Appendix A (`Lemma 61`),
Appendix C (`Lemma 68`), and Appendix E (`Lemma 70`) of Pranjal Dutta, Gorav Jindal, Anurag Pandey,
and Amit Sinhababu, *"Arithmetic Circuit Complexity of Division and Truncation"* (*CCC 2021*,
LIPIcs Vol. 200, Art. 25, pp. 25:1–25:36, https://doi.org/10.4230/LIPIcs.CCC.2021.25 ;
*ECCC TR21-072*, https://eccc.weizmann.ac.il/report/2021/072/).

## Contents and Repairs

1. **Univariate Division Elimination (`Theorem 13`, `Corollary 14`, `Remark 15`):**
   - Bottom-up two-wire `(r, q)` compilation over any field `F` computing both `g / h` and `g % h`
     in `≤ (6 * d + 8) * s + 3 * d + 2` gates (`O(s * (d + 1))`), plus a constant-free
     binary-splitting circuit for `geomSumPoly d = ∑_{i=0}^d X^i` in `O(log (d + 1))` gates over
     every commutative ring `R`.
2. **Ring-Universal `Lemma 61` (No Vandermonde Interpolation, Zero New Constants):**
   - Replaces Vandermonde interpolation (which requires `|F| > d` and introduces rational
     Vandermonde-inverse constants) with direct evaluation in `(R[x_1, ..., x_m])[x_{m+1}] /
     (x_{m+1}^{d+1})`. Because truncation modulo `x_{m+1}^{d+1}` is a ring homomorphism, this
     extracts exact coefficients `h_0, ..., h_d` in `≤ (d + 1)^2 * s` gates over **every**
     commutative ring `R` (including `ℤ` and `𝔽_2`), even under arbitrary intermediate-gate
     cancellation, while strictly preserving constant-freeness (`Remark 19`).
3. **Schoolbook Monic Division (`Lemma 16` / `Lemma 70`) & Main Lemma (`Lemma 17`):**
   - Constant-free schoolbook division circuit `C_{d_1, d_2}` of size `2 * d_2 * (d_1 + 1 - d_2)`
     over every `CommRing R`, feeding into the `(d + 1)`-wire multivariate monic division compiler
     (`Lemma 17`, handling `d = 0`, `d = 1`, and `d ≥ 2` uniformly over arbitrary `CommRing R`)
     of size `O((s_1 + s_2) * (d + 1)^2)`.
4. **Monic Linear Transformation (`Lemma 68`), `Theorem 18`, `Remark 19`, & `𝔽_2` Sharpness:**
   - Invertible shear `τ_α : x_i ↦ x_i + α_i x_n` via `exists_generic_shift_point_grid`
     (`|S| > d`), yielding `O((s_1 + s_2 + m) * (d + 1)^2)` division elimination for arbitrary
     low-degree divisors (`Theorem 18`), constant-free integer shear bounds (`Remark 19`), and
     the explicit `𝔽_2` sharpness obstruction `h = x_0^2 + x_0 x_1` where no shear over `𝔽_2`
     achieves degree-`2` leading coefficient in `x_1`.
-/

set_option autoImplicit false

namespace PNP.DJPS21DivisionEliminationCore

open scoped BigOperators
open MvPolynomial
open PNP.StrassenHomogenizationCore
open PNP.StrassenDivisionEliminationTheorem

/-! ## Section 1: Polynomial Equivalences, Gate Lifting, and Constant-Free Predicates -/

/-- Local helper for `List.getD` on `xs ++ ys` at indices `≥ xs.length`. -/
theorem getD_append_right {α : Type*} (xs ys : List α) (i : Nat) (d : α) (h : xs.length ≤ i) :
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- Local helper for `List.getD` on `xs ++ ys` at indices `< xs.length`. -/
theorem getD_append_left {α : Type*} (xs ys : List α) (i : Nat) (d : α) (h : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- `R`-algebra equivalence between `1`-variable `MvPolynomial (Fin 1) R` and `Polynomial R`. -/
noncomputable def mvPoly1Equiv (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial R)))
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)))
    (by apply Polynomial.algHom_ext; simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i; simp)

/-- `mvPoly1Equiv` sends `MvPolynomial.X i` to `Polynomial.X`. -/
@[simp] theorem mvPoly1Equiv_X {R : Type*} [CommSemiring R] (i : Fin 1) :
    mvPoly1Equiv R (MvPolynomial.X i) = Polynomial.X := by simp [mvPoly1Equiv]

/-- `mvPoly1Equiv` sends `MvPolynomial.C c` to `Polynomial.C c`. -/
@[simp] theorem mvPoly1Equiv_C {R : Type*} [CommSemiring R] (c : R) :
    mvPoly1Equiv R (MvPolynomial.C c) = Polynomial.C c := by simp [mvPoly1Equiv]

/-- `(mvPoly1Equiv R).symm` sends `Polynomial.X` to `MvPolynomial.X 0`. -/
@[simp] theorem mvPoly1Equiv_symm_X {R : Type*} [CommSemiring R] :
    (mvPoly1Equiv R).symm Polynomial.X = MvPolynomial.X (0 : Fin 1) := by simp [mvPoly1Equiv]

/-- `(mvPoly1Equiv R).symm` sends `Polynomial.C c` to `MvPolynomial.C c`. -/
@[simp] theorem mvPoly1Equiv_symm_C {R : Type*} [CommSemiring R] (c : R) :
    (mvPoly1Equiv R).symm (Polynomial.C c) = MvPolynomial.C c := by simp [mvPoly1Equiv]

/-- Univariate polynomial in `Polynomial R` computed by a `1`-variable `ArithCircuit R 1`. -/
noncomputable def circuitToPoly {R : Type*} [CommRing R] (C : ArithCircuit R 1) : Polynomial R :=
  mvPoly1Equiv R C.toMvPoly

/-- `circuitToPoly` agrees with direct gate evaluation in `Polynomial R`. -/
theorem circuitToPoly_eq_evalRing {R : Type*} [CommRing R] (C : ArithCircuit R 1) :
    circuitToPoly C = C.evalRing Polynomial.C (fun _ => Polynomial.X) := by
  unfold circuitToPoly ArithCircuit.toMvPoly ArithCircuit.evalRing
  have hmap := map_evalArithGates (mvPoly1Equiv R).toRingHom MvPolynomial.C MvPolynomial.X [] C.gates
  have hget : (mvPoly1Equiv R).toRingHom
      ((evalArithGates MvPolynomial.C MvPolynomial.X [] C.gates).getD C.out 0) =
      ((evalArithGates MvPolynomial.C MvPolynomial.X [] C.gates).map
        (mvPoly1Equiv R).toRingHom).getD C.out 0 := by
    by_cases hlt : C.out < (evalArithGates MvPolynomial.C MvPolynomial.X [] C.gates).length
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (Nat.le_of_not_lt hlt)]; simp
  change (mvPoly1Equiv R).toRingHom
      ((evalArithGates MvPolynomial.C MvPolynomial.X [] C.gates).getD C.out 0) = _
  rw [hget, hmap]; simp

/-- Permutation of `Fin (m + 1)` moving `Fin.last m` to `0` and `castSucc i` to `i.succ`. -/
def finLastPerm (m : Nat) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last m) Fin.castSucc
  left_inv := fun i => Fin.lastCases (by simp) (fun _ => by simp) i
  right_inv := fun i => Fin.cases (by simp) (fun _ => by simp) i

/-- `finLastPerm m` maps `Fin.last m` to `0`. -/
@[simp] theorem finLastPerm_last (m : Nat) : finLastPerm m (Fin.last m) = 0 := by simp [finLastPerm]

/-- `finLastPerm m` maps `i.castSucc` to `i.succ`. -/
@[simp] theorem finLastPerm_castSucc {m : Nat} (i : Fin m) :
    finLastPerm m i.castSucc = i.succ := by simp [finLastPerm]

/-- `R`-algebra equivalence viewing `MvPolynomial (Fin (m + 1)) R` as univariate in `x_m`
(`Fin.last m`) with coefficients in `MvPolynomial (Fin m) R`. -/
noncomputable def finLastEquiv (R : Type*) [CommSemiring R] (m : Nat) :
    MvPolynomial (Fin (m + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin m) R) :=
  (MvPolynomial.renameEquiv R (finLastPerm m)).trans (MvPolynomial.finSuccEquiv R m)

/-- `finLastEquiv` maps the last variable `X (Fin.last m)` to `Polynomial.X`. -/
@[simp] theorem finLastEquiv_X_last {R : Type*} [CommSemiring R] (m : Nat) :
    finLastEquiv R m (MvPolynomial.X (Fin.last m)) = Polynomial.X := by
  simp [finLastEquiv, MvPolynomial.finSuccEquiv_X_zero]

/-- `finLastEquiv` maps `X i.castSucc` to `Polynomial.C (MvPolynomial.X i)`. -/
@[simp] theorem finLastEquiv_X_castSucc {R : Type*} [CommSemiring R] {m : Nat} (i : Fin m) :
    finLastEquiv R m (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  simp [finLastEquiv, MvPolynomial.finSuccEquiv_X_succ]

/-- `finLastEquiv` maps `MvPolynomial.C c` to `Polynomial.C (MvPolynomial.C c)`. -/
@[simp] theorem finLastEquiv_C {R : Type*} [CommSemiring R] (m : Nat) (c : R) :
    finLastEquiv R m (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using (finLastEquiv R m).commutes c

/-- `(finLastEquiv R m).symm` maps `Polynomial.X` to `MvPolynomial.X (Fin.last m)`. -/
@[simp] theorem finLastEquiv_symm_X {R : Type*} [CommSemiring R] (m : Nat) :
    (finLastEquiv R m).symm Polynomial.X = MvPolynomial.X (Fin.last m) :=
  (finLastEquiv R m).injective (by simp)

/-- `(finLastEquiv R m).symm` maps `Polynomial.C p` to `MvPolynomial.rename Fin.castSucc p`. -/
@[simp] theorem finLastEquiv_symm_C {R : Type*} [CommSemiring R] {m : Nat}
    (p : MvPolynomial (Fin m) R) :
    (finLastEquiv R m).symm (Polynomial.C p) = MvPolynomial.rename Fin.castSucc p := by
  apply (finLastEquiv R m).injective; rw [AlgEquiv.apply_symm_apply]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf => simp [map_mul, hf]

/-- `finLastEquiv` commutes with coefficient-ring homomorphisms `φ : R →+* S`. -/
theorem finLastEquiv_map {R S : Type*} [CommSemiring R] [CommSemiring S] {m : Nat}
    (φ : R →+* S) (p : MvPolynomial (Fin (m + 1)) R) :
    finLastEquiv S m (MvPolynomial.map φ p) =
      Polynomial.map (MvPolynomial.map φ) (finLastEquiv R m p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, MvPolynomial.map_X, Polynomial.map_mul]
    congr 1; exact Fin.lastCases (by simp) (fun _ => by simp) i

/-- Predicate asserting a single `ArithGate` uses only constants in `{-1, 0, 1}`. -/
def gateIsConstFree {R : Type*} [Ring R] {n : Nat} : ArithGate R n → Prop
  | .const c => c = -1 ∨ c = 0 ∨ c = 1
  | _ => True

/-- Predicate asserting every gate of a list uses only constants in `{-1, 0, 1}`. -/
def arithGatesConstFree {R : Type*} [Ring R] {n : Nat} (gs : List (ArithGate R n)) : Prop :=
  ∀ g ∈ gs, gateIsConstFree g

/-- Predicate asserting an `ArithCircuit` is constant-free (`const` leaves strictly in `{-1,0,1}`). -/
def circuitIsConstFree {R : Type*} [Ring R] {n : Nat} (C : ArithCircuit R n) : Prop :=
  arithGatesConstFree C.gates

/-- Shift all wire indices inside an `ArithGate` upward by `off`. -/
def shiftGate {R : Type*} {n : Nat} (off : Nat) : ArithGate R n → ArithGate R n
  | .const c => .const c
  | .var i => .var i
  | .add u v => .add (u + off) (v + off)
  | .sub u v => .sub (u + off) (v + off)
  | .mul u v => .mul (u + off) (v + off)

/-- Lift an `ArithGate` from `Fin m` variables into `Fin (m + 1)` via `Fin.castSucc`. -/
def liftCastSuccGate {R : Type*} {m : Nat} : ArithGate R m → ArithGate R (m + 1)
  | .const c => .const c
  | .var i => .var i.castSucc
  | .add u v => .add u v
  | .sub u v => .sub u v
  | .mul u v => .mul u v

/-- `shiftGate` preserves `gateIsConstFree`. -/
theorem shiftGate_constFree {R : Type*} [Ring R] {n : Nat} (off : Nat) (g : ArithGate R n)
    (h : gateIsConstFree g) : gateIsConstFree (shiftGate off g) := by
  cases g <;> exact h

/-- `liftCastSuccGate` preserves `gateIsConstFree`. -/
theorem liftCastSuccGate_constFree {R : Type*} [Ring R] {m : Nat} (g : ArithGate R m)
    (h : gateIsConstFree g) : gateIsConstFree (liftCastSuccGate g) := by
  cases g <;> exact h

/-- `arithGatesValid` is preserved by shifting gate wire references by `off`. -/
theorem arithGatesValid_shift {R : Type*} {n : Nat} (off idx : Nat) (gs : List (ArithGate R n)) :
    arithGatesValid (idx + off) (gs.map (shiftGate off)) = arithGatesValid idx gs := by
  induction gs generalizing idx with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, arithGatesValid]
    have hg : (shiftGate off g).valid (idx + off) = g.valid idx := by
      cases g <;> simp [shiftGate, ArithGate.valid]
    rw [hg, show idx + off + 1 = (idx + 1) + off by omega, ih]

/-- Evaluating shifted gates appended after `acc` reproduces `evalArithGates` verbatim at offset
`acc.length`. -/
theorem evalArithGates_append_shift {R S : Type*} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (acc : List S) (gs : List (ArithGate R n)) :
    evalArithGates φ x acc (gs.map (shiftGate acc.length)) =
      acc ++ evalArithGates φ x [] gs := by
  suffices ∀ (pref : List S) (gs : List (ArithGate R n)),
      evalArithGates φ x (acc ++ pref) (gs.map (shiftGate acc.length)) =
        acc ++ evalArithGates φ x pref gs by
    simpa using this [] gs
  intro pref gs
  induction gs generalizing pref with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, evalArithGates]
    have hev : evalArithGate φ x (acc ++ pref) (shiftGate acc.length g) =
        evalArithGate φ x pref g := by
      cases g with
      | const _ | var _ => rfl
      | add u v | sub u v | mul u v =>
        simp only [shiftGate, evalArithGate,
          getD_append_right acc pref (u + acc.length) 0 (by omega),
          getD_append_right acc pref (v + acc.length) 0 (by omega), Nat.add_sub_cancel]
    rw [hev, List.append_assoc]; exact ih _

/-- `arithGatesValid` is preserved by `liftCastSuccGate`. -/
theorem arithGatesValid_liftCastSucc {R : Type*} {m : Nat} (idx : Nat) (gs : List (ArithGate R m)) :
    arithGatesValid idx (gs.map liftCastSuccGate) = arithGatesValid idx gs := by
  induction gs generalizing idx with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, arithGatesValid]
    have hg : (liftCastSuccGate g).valid idx = g.valid idx := by
      cases g <;> rfl
    rw [hg, ih]

/-- Evaluating `liftCastSuccGate`-mapped gates in `MvPolynomial (Fin (m + 1)) R` matches
`MvPolynomial.rename Fin.castSucc` applied to the original `m`-variable evaluation. -/
theorem evalArithGates_liftCastSucc {R : Type*} [CommRing R] {m : Nat}
    (gs : List (ArithGate R m)) :
    evalArithGates MvPolynomial.C MvPolynomial.X [] (gs.map liftCastSuccGate) =
      (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).map
        (MvPolynomial.rename Fin.castSucc) := by
  have hmap := map_evalArithGates (MvPolynomial.rename (R := R) Fin.castSucc).toRingHom
    MvPolynomial.C MvPolynomial.X [] gs
  change _ = (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).map
    (MvPolynomial.rename (R := R) Fin.castSucc).toRingHom
  rw [hmap]
  suffices ∀ (acc : List (MvPolynomial (Fin (m + 1)) R)) (gs : List (ArithGate R m)),
      evalArithGates MvPolynomial.C MvPolynomial.X acc (gs.map liftCastSuccGate) =
        evalArithGates (fun c => (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.C c))
          (fun i => (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.X i)) acc gs by
    simpa using this [] gs
  intro acc gs
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, evalArithGates]
    have hg : evalArithGate MvPolynomial.C MvPolynomial.X acc (liftCastSuccGate g) =
        evalArithGate (fun c => (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.C c))
          (fun i => (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.X i)) acc g := by
      cases g <;> simp [liftCastSuccGate, evalArithGate]
    rw [hg]
    exact ih _

/-- Prefix evaluation helper: appending gates preserves all earlier wire values. -/
private theorem evalArithGates_append_getD_of_lt {R S : Type*} [CommRing S] {m : Nat}
    (φ : R → S) (x : Fin m → S) (gs ext : List (ArithGate R m)) (w : Nat) (hw : w < gs.length) :
    (evalArithGates φ x [] (gs ++ ext)).getD w 0 = (evalArithGates φ x [] gs).getD w 0 := by
  rw [evalArithGates_append, evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hw)]

/-- List sum of `(List.range n).map f` equals `Finset.sum (Finset.range n) f`. -/
private theorem list_sum_range_map {A : Type*} [AddCommMonoid A] (f : Nat → A) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

/-- Deprecation-free `if` reduction on a true condition. -/
private theorem ite_of_true {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

/-- Deprecation-free `if` reduction on a false condition. -/
private theorem ite_of_false {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

/-- Degree equals `natDegree` for a monic polynomial over a nontrivial semiring. -/
private theorem monic_degree_eq_natDegree {A : Type*} [Semiring A] [Nontrivial A]
    {h : Polynomial A} (hmon : h.Monic) : h.degree = (h.natDegree : WithBot ℕ) :=
  Polynomial.degree_eq_natDegree hmon.ne_zero

/-- Indexing into `l.map f` at an in-bounds index `i < l.length` equals `f (l.getD i d₀)`. -/
theorem list_map_getD_lt {α β : Type*} (f : α → β) (l : List α) (i : Nat)
    (d₀ : α) (d₁ : β) (hi : i < l.length) :
    (l.map f).getD i d₁ = f (l.getD i d₀) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi]; rfl

/-- Arithmetic gate budget for a single `mul` gate in `compileMultivarMonicDivGates`. -/
private theorem mul_step_gate_budget (d : Nat) (hd : 0 < d) :
    (2 * d - 1) ^ 2 + 2 * d * (d - 1) + (2 * d + 1) + (2 * d + 1) + (2 * (d - 1) + 1) + 7 ≤
      6 * d ^ 2 + 6 * d + 10 := by
  cases d with
  | zero => omega
  | succ k =>
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub, Nat.add_sub_cancel]; nlinarith

/-- Arithmetic gate budget for `djps21_lemma17_multivar_monic_div`. -/
private theorem lemma17_size_budget (s1 s2 d : Nat) :
    ((d + 1) ^ 2 * s2 + s2 + d + 3) + (6 * d ^ 2 + 6 * d + 10) * s1 + (2 * d + 1) ≤
      10 * (s1 + s2 + 1) * (d + 1) ^ 2 := by
  have h1 : 6 * d ^ 2 + 6 * d + 10 ≤ 10 * (d + 1) ^ 2 := by nlinarith
  have h2 : (d + 1) ^ 2 * s2 + s2 ≤ 10 * s2 * (d + 1) ^ 2 := by nlinarith
  have h3 : d + 3 + (2 * d + 1) ≤ 10 * (d + 1) ^ 2 := by nlinarith
  have h4 : (6 * d ^ 2 + 6 * d + 10) * s1 ≤ 10 * s1 * (d + 1) ^ 2 := by
    calc (6 * d ^ 2 + 6 * d + 10) * s1 ≤ 10 * (d + 1) ^ 2 * s1 := Nat.mul_le_mul_right s1 h1
      _ = 10 * s1 * (d + 1) ^ 2 := by ring
  have hexp : 10 * (s1 + s2 + 1) * (d + 1) ^ 2 =
      10 * s1 * (d + 1) ^ 2 + 10 * s2 * (d + 1) ^ 2 + 10 * (d + 1) ^ 2 := by ring
  omega

/-! ## Section 2: Univariate Division Elimination (`Theorem 13`, `Corollary 14`, `Remark 15`) -/

/-- Horner-form emitter for `∑_{i=0}^k c i * X^i` in `ArithCircuit R 1` given a wire `xW`
holding `X`. Appends `3 * k + 1` gates. -/
def emitHornerAux {R : Type*} (xW : Nat) (c : Nat → R) :
    Nat → List (ArithGate R 1) → List (ArithGate R 1) × Nat
  | 0, gs => (gs ++ [.const (c 0)], gs.length)
  | k + 1, gs =>
    let (gs₁, acc) := emitHornerAux xW (fun i => c (i + 1)) k gs
    let mulW := gs₁.length
    let cW := gs₁.length + 1
    let addW := gs₁.length + 2
    (gs₁ ++ [.mul acc xW, .const (c 0), .add mulW cW], addW)

/-- Exact specification of `emitHornerAux`: appends `3 * k + 1` valid gates computing
`∑_{i=0}^k C (c i) * X^i`. -/
theorem emitHornerAux_spec {R : Type*} [CommRing R] (xW : Nat) (c : Nat → R) (k : Nat)
    (gs : List (ArithGate R 1)) (hval : arithGatesValid 0 gs = true) (hxW : xW < gs.length)
    (hxEv : (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gs).getD xW 0 = Polynomial.X) :
    ∃ ext : List (ArithGate R 1),
      (emitHornerAux xW c k gs).1 = gs ++ ext ∧
      ext.length = 3 * k + 1 ∧
      arithGatesValid 0 (emitHornerAux xW c k gs).1 = true ∧
      (emitHornerAux xW c k gs).2 < (emitHornerAux xW c k gs).1.length ∧
      (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] (emitHornerAux xW c k gs).1).getD
          (emitHornerAux xW c k gs).2 0 =
        ∑ i ∈ Finset.range (k + 1), Polynomial.C (c i) * Polynomial.X ^ i := by
  induction k generalizing c gs with
  | zero =>
    refine ⟨[.const (c 0)], rfl, rfl, ?_, by simp [emitHornerAux], ?_⟩
    · rw [emitHornerAux, arithGatesValid_append, hval]
      simp [arithGatesValid, ArithGate.valid]
    · simp only [emitHornerAux, evalArithGates_append, evalArithGates, evalArithGate]
      have hlen : (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gs).length =
          gs.length := by simp [evalArithGates_length]
      rw [getD_append_right _ _ _ 0 (by omega), hlen, Nat.sub_self]
      simp
  | succ k ih =>
    obtain ⟨ext₁, heq₁, hlen₁, hval₁, hout₁, hev₁⟩ :=
      ih (fun i => c (i + 1)) gs hval hxW hxEv
    set res₁ := emitHornerAux xW (fun i => c (i + 1)) k gs
    have hxW₁ : xW < res₁.1.length := by rw [heq₁, List.length_append]; omega
    have hxEv₁ : (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res₁.1).getD xW 0 =
        Polynomial.X := by
      rw [heq₁, evalArithGates_append,
        evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hxW), hxEv]
    have hvalsLen : (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res₁.1).length =
        res₁.1.length := by simp [evalArithGates_length]
    refine ⟨ext₁ ++ [.mul res₁.2 xW, .const (c 0), .add res₁.1.length (res₁.1.length + 1)],
      by simp [emitHornerAux, res₁, heq₁, List.append_assoc], by simp [hlen₁]; omega, ?_,
      by simp [emitHornerAux], ?_⟩
    · change arithGatesValid 0
        (res₁.1 ++ [.mul res₁.2 xW, .const (c 0), .add res₁.1.length (res₁.1.length + 1)]) = true
      rw [arithGatesValid_append, hval₁, Bool.true_and]
      simp [arithGatesValid, ArithGate.valid, hout₁, hxW₁]
    · change (evalArithGates Polynomial.C (fun _ => Polynomial.X) []
        (res₁.1 ++ [.mul res₁.2 xW, .const (c 0), .add res₁.1.length (res₁.1.length + 1)])).getD
        (res₁.1.length + 2) 0 = _
      rw [evalArithGates_append]
      set vals₁ := evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res₁.1
      have hL : vals₁.length = res₁.1.length := hvalsLen
      simp only [evalArithGates, evalArithGate]
      have h1 : vals₁.getD res₁.2 0 =
          ∑ i ∈ Finset.range (k + 1), Polynomial.C (c (i + 1)) * Polynomial.X ^ i := hev₁
      have h2 : vals₁.getD xW 0 = Polynomial.X := hxEv₁
      set vMul := vals₁.getD res₁.2 0 * vals₁.getD xW 0
      have hgetMul : ((vals₁ ++ [vMul]) ++ [Polynomial.C (c 0)]).getD res₁.1.length 0 = vMul := by
        rw [List.append_assoc, getD_append_right vals₁ _ _ 0 (by omega), hL, Nat.sub_self]; rfl
      have hgetC : ((vals₁ ++ [vMul]) ++ [Polynomial.C (c 0)]).getD (res₁.1.length + 1) 0 =
          Polynomial.C (c 0) := by
        rw [List.append_assoc, getD_append_right vals₁ _ _ 0 (by omega), hL,
          show res₁.1.length + 1 - res₁.1.length = 1 by omega]; rfl
      rw [hgetMul, hgetC, List.append_assoc, List.append_assoc,
        getD_append_right vals₁ _ _ 0 (by omega), hL,
        show res₁.1.length + 2 - res₁.1.length = 2 by omega]
      change vMul + Polynomial.C (c 0) = _
      rw [show vMul = (∑ i ∈ Finset.range (k + 1), Polynomial.C (c (i + 1)) * Polynomial.X ^ i) *
        Polynomial.X by rw [← h1, ← h2]]
      rw [Finset.sum_mul]
      have hsum : (∑ i ∈ Finset.range (k + 1),
          Polynomial.C (c (i + 1)) * Polynomial.X ^ i * Polynomial.X) =
          ∑ i ∈ Finset.range (k + 1), Polynomial.C (c (i + 1)) * Polynomial.X ^ (i + 1) :=
        Finset.sum_congr rfl fun i _ => by ring
      symm
      rw [Finset.sum_range_succ', pow_zero, mul_one, ← hsum]

/-- Any polynomial `p : Polynomial R` with `p.natDegree ≤ k` equals its range-`k + 1` sum. -/
theorem poly_eq_sum_range_of_natDegree_le {R : Type*} [Semiring R] (p : Polynomial R) {k : Nat}
    (hk : p.natDegree ≤ k) :
    p = ∑ i ∈ Finset.range (k + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
  ext n
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n < k + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem
  · have hgt : p.natDegree < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    symm
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : n ≠ b := by have := Finset.mem_range.mp hb; omega
    simp [hbn]

/-- Gate-by-gate compiler for DJPS '21 Theorem 13: for a fixed nonzero univariate divisor
`h : Polynomial F` of degree `d`, compiles a list of `ArithGate F 1`s into paired wires
`(remW, quotW)` computing `p % h` and `p / h` at every wire. -/
noncomputable def compileUnivarDivGates {F : Type*} [Field F] (h : Polynomial F) (d xW hW : Nat) :
    List (Polynomial F) → List (ArithGate F 1) → List Nat → List Nat →
      List (ArithGate F 1) → List (ArithGate F 1) × List Nat × List Nat
  | _, gsOut, remW, quotW, [] => (gsOut, remW, quotW)
  | origVals, gsOut, remW, quotW, g :: gs =>
    let p := evalArithGate Polynomial.C (fun _ => Polynomial.X) origVals g
    let (gsNext, rW, qW) :=
      match g with
      | .const c =>
        if d = 0 then
          let rW := gsOut.length
          let qW := gsOut.length + 1
          (gsOut ++ [.const 0, .const (c * (h.coeff 0)⁻¹)], rW, qW)
        else
          let rW := gsOut.length
          let qW := gsOut.length + 1
          (gsOut ++ [.const c, .const 0], rW, qW)
      | .var _ =>
        let (gs₁, rW) := emitHornerAux xW (Polynomial.X % h).coeff d gsOut
        let (gs₂, qW) := emitHornerAux xW (Polynomial.X / h).coeff 1 gs₁
        (gs₂, rW, qW)
      | .add u v =>
        let rW := gsOut.length
        let qW := gsOut.length + 1
        (gsOut ++ [.add (remW.getD u 0) (remW.getD v 0),
          .add (quotW.getD u 0) (quotW.getD v 0)], rW, qW)
      | .sub u v =>
        let rW := gsOut.length
        let qW := gsOut.length + 1
        (gsOut ++ [.sub (remW.getD u 0) (remW.getD v 0),
          .sub (quotW.getD u 0) (quotW.getD v 0)], rW, qW)
      | .mul u v =>
        let r1 := origVals.getD u 0 % h
        let r2 := origVals.getD v 0 % h
        let (gs₁, rW) := emitHornerAux xW ((r1 * r2) % h).coeff d gsOut
        let (gs₂, qRemW) := emitHornerAux xW ((r1 * r2) / h).coeff d gs₁
        let qu := quotW.getD u 0
        let qv := quotW.getD v 0
        let ru := remW.getD u 0
        let rv := remW.getD v 0
        let w0 := gs₂.length
        let w1 := gs₂.length + 1
        let w2 := gs₂.length + 2
        let w3 := gs₂.length + 3
        let w4 := gs₂.length + 4
        let w5 := gs₂.length + 5
        let w6 := gs₂.length + 6
        (gs₂ ++ [.mul qu qv, .mul w0 hW, .mul qu rv, .mul ru qv,
          .add w1 w2, .add w4 w3, .add w5 qRemW], rW, w6)
    compileUnivarDivGates h d xW hW (origVals ++ [p]) gsNext
      (remW ++ [rW]) (quotW ++ [qW]) gs

/-- Uniqueness of Euclidean quotient and remainder in `Polynomial F`. -/
private theorem poly_div_mod_unique {F : Type*} [Field F] {p h q r : Polynomial F}
    (hh : h ≠ 0) (heq : h * q + r = p) (hr : r.degree < h.degree) :
    p / h = q ∧ p % h = r := by
  have h1 : h * (p / h) + p % h = p := EuclideanDomain.div_add_mod p h
  have hq : p / h = q := by
    by_contra hne
    have hnz : p / h - q ≠ 0 := sub_ne_zero.mpr hne
    have hdiff : h * (p / h - q) = r - p % h := by linear_combination h1 - heq
    have hdegL : h.degree ≤ (h * (p / h - q)).degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hh, Polynomial.degree_eq_natDegree hnz]
      exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
    have hdegR : (r - p % h).degree < h.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hr (Polynomial.degree_mod_lt p hh))
    rw [hdiff] at hdegL
    exact not_lt_of_ge hdegL hdegR
  have hrem : p % h = r := by rw [hq] at h1; linear_combination h1 - heq
  exact ⟨hq, hrem⟩

/-- Quotient degree bound `(p / h).natDegree ≤ p.natDegree` in `Polynomial F`. -/
private theorem natDegree_poly_div_le {F : Type*} [Field F] (p h : Polynomial F) :
    (p / h).natDegree ≤ p.natDegree := by
  by_cases h0 : h = 0
  · simp [h0]
  · by_cases hq : p / h = 0
    · simp [hq]
    · have hp0 : p ≠ 0 := by intro hp; rw [hp, EuclideanDomain.zero_div] at hq; exact hq rfl
      have hdecomp : h * (p / h) + p % h = p := EuclideanDomain.div_add_mod p h
      have hlt : (p % h).degree < (h * (p / h)).degree := by
        calc (p % h).degree < h.degree := Polynomial.degree_mod_lt p h0
          _ ≤ (h * (p / h)).degree := by
            rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree h0,
              Polynomial.degree_eq_natDegree hq]
            exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
      have hdegEq : p.degree = (h * (p / h)).degree := by
        conv_lhs => rw [← hdecomp]
        exact Polynomial.degree_add_eq_left_of_degree_lt hlt
      have hnatEq : p.natDegree = h.natDegree + (p / h).natDegree := by
        have h1 : (p.natDegree : WithBot ℕ) = ((h.natDegree + (p / h).natDegree : ℕ) : WithBot ℕ) := by
          rw [← Polynomial.degree_eq_natDegree hp0, hdegEq,
            Polynomial.degree_mul, Polynomial.degree_eq_natDegree h0,
            Polynomial.degree_eq_natDegree hq]
          rfl
        exact WithBot.coe_injective h1
      omega

/-- Remainder polynomial `p % h` has `natDegree ≤ h.natDegree` for nonzero `h`. -/
private theorem natDegree_mod_le {F : Type*} [Field F] (p h : Polynomial F) (h0 : h ≠ 0) :
    (p % h).natDegree ≤ h.natDegree := by
  by_cases hd : h.natDegree = 0
  · have hunit : IsUnit h := Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree h0, hd]; rfl)
    have hmod0 : p % h = 0 := by
      rw [EuclideanDomain.mod_eq_zero]
      exact hunit.dvd
    simp [hmod0]
  · by_cases hm : p % h = 0
    · simp [hm]
    · have hlt : (p % h).degree < h.degree := Polynomial.degree_mod_lt p h0
      rw [Polynomial.degree_eq_natDegree hm, Polynomial.degree_eq_natDegree h0] at hlt
      exact Nat.le_of_lt (WithBot.coe_lt_coe.mp hlt)

/-- Quotient `(r1 * r2) / h` of two remainders modulo `h` has `natDegree ≤ h.natDegree`. -/
private theorem natDegree_mul_mod_div_le {F : Type*} [Field F] (p1 p2 h : Polynomial F)
    (h0 : h ≠ 0) :
    (((p1 % h) * (p2 % h)) / h).natDegree ≤ h.natDegree := by
  by_cases hd : h.natDegree = 0
  · have hunit : IsUnit h := Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree h0, hd]; rfl)
    have h1 : p1 % h = 0 := EuclideanDomain.mod_eq_zero.mpr hunit.dvd
    simp [h1]
  · by_cases hq : ((p1 % h) * (p2 % h)) / h = 0
    · simp [hq]
    · have hlt1 : (p1 % h).natDegree < h.natDegree := by
        by_cases hm : p1 % h = 0
        · simp [hm]; omega
        · have hlt := Polynomial.degree_mod_lt p1 h0
          rw [Polynomial.degree_eq_natDegree hm, Polynomial.degree_eq_natDegree h0] at hlt
          exact WithBot.coe_lt_coe.mp hlt
      have hlt2 : (p2 % h).natDegree < h.natDegree := by
        by_cases hm : p2 % h = 0
        · simp [hm]; omega
        · have hlt := Polynomial.degree_mod_lt p2 h0
          rw [Polynomial.degree_eq_natDegree hm, Polynomial.degree_eq_natDegree h0] at hlt
          exact WithBot.coe_lt_coe.mp hlt
      have hprod : ((p1 % h) * (p2 % h)).natDegree ≤ (p1 % h).natDegree + (p2 % h).natDegree :=
        Polynomial.natDegree_mul_le
      have hdecomp : h * (((p1 % h) * (p2 % h)) / h) + ((p1 % h) * (p2 % h)) % h =
          (p1 % h) * (p2 % h) := EuclideanDomain.div_add_mod _ h
      have hp0 : (p1 % h) * (p2 % h) ≠ 0 := by
        intro hz; rw [hz, EuclideanDomain.zero_div] at hq; exact hq rfl
      have hltm : (((p1 % h) * (p2 % h)) % h).degree <
          (h * (((p1 % h) * (p2 % h)) / h)).degree := by
        calc (((p1 % h) * (p2 % h)) % h).degree < h.degree := Polynomial.degree_mod_lt _ h0
          _ ≤ (h * (((p1 % h) * (p2 % h)) / h)).degree := by
            rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree h0,
              Polynomial.degree_eq_natDegree hq]
            exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
      have hnatEq : ((p1 % h) * (p2 % h)).natDegree =
          h.natDegree + (((p1 % h) * (p2 % h)) / h).natDegree := by
        have h1 : (((p1 % h) * (p2 % h)).natDegree : WithBot ℕ) =
            ((h.natDegree + (((p1 % h) * (p2 % h)) / h).natDegree : ℕ) : WithBot ℕ) := by
          rw [← Polynomial.degree_eq_natDegree hp0]
          conv_lhs => rw [← hdecomp]
          rw [Polynomial.degree_add_eq_left_of_degree_lt hltm, Polynomial.degree_mul,
            Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hq]
          rfl
        exact WithBot.coe_injective h1
      omega

/-- Exact quotient-remainder identity for a product `(q1 * h + r1) * (q2 * h + r2)`. -/
private theorem mul_div_mod_decomp {F : Type*} [Field F] (p1 p2 h : Polynomial F) (hh : h ≠ 0) :
    (p1 * p2) % h = ((p1 % h) * (p2 % h)) % h ∧
    (p1 * p2) / h = (p1 / h) * (p2 / h) * h + (p1 / h) * (p2 % h) +
      (p1 % h) * (p2 / h) + ((p1 % h) * (p2 % h)) / h := by
  have hp1 : h * (p1 / h) + p1 % h = p1 := EuclideanDomain.div_add_mod p1 h
  have hp2 : h * (p2 / h) + p2 % h = p2 := EuclideanDomain.div_add_mod p2 h
  have hr12 : h * (((p1 % h) * (p2 % h)) / h) + ((p1 % h) * (p2 % h)) % h = (p1 % h) * (p2 % h) :=
    EuclideanDomain.div_add_mod _ h
  have heq : h * ((p1 / h) * (p2 / h) * h + (p1 / h) * (p2 % h) +
      (p1 % h) * (p2 / h) + ((p1 % h) * (p2 % h)) / h) + ((p1 % h) * (p2 % h)) % h = p1 * p2 := by
    calc _ = (h * (p1 / h) + p1 % h) * (h * (p2 / h) + p2 % h) - (p1 % h) * (p2 % h) +
            (h * (((p1 % h) * (p2 % h)) / h) + ((p1 % h) * (p2 % h)) % h) := by ring
      _ = p1 * p2 := by rw [hp1, hp2, hr12]; ring
  have h := poly_div_mod_unique hh heq (Polynomial.degree_mod_lt _ hh)
  exact ⟨h.2, h.1⟩

/-- Invariant proof for `compileUnivarDivGates`. -/
private theorem compileUnivarDivGates_spec {F : Type*} [Field F] (h : Polynomial F)
    (hh : h ≠ 0) (xW hW : Nat)
    (origVals : List (Polynomial F)) (gsOut : List (ArithGate F 1))
    (remW quotW : List Nat) (gs : List (ArithGate F 1))
    (hremLen : remW.length = origVals.length)
    (hquotLen : quotW.length = origVals.length)
    (hvalOut : arithGatesValid 0 gsOut = true)
    (hxW : xW < gsOut.length) (hhW : hW < gsOut.length)
    (hxEv : (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gsOut).getD xW 0 =
      Polynomial.X)
    (hhEv : (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gsOut).getD hW 0 = h)
    (hinv : ∀ i < origVals.length,
      remW.getD i 0 < gsOut.length ∧ quotW.getD i 0 < gsOut.length ∧
      (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gsOut).getD (remW.getD i 0) 0 =
        origVals.getD i 0 % h ∧
      (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gsOut).getD (quotW.getD i 0) 0 =
        origVals.getD i 0 / h)
    (hgsVal : arithGatesValid origVals.length gs = true) :
    let res := compileUnivarDivGates h h.natDegree xW hW origVals gsOut remW quotW gs
    let finalVals := evalArithGates Polynomial.C (fun _ => Polynomial.X) origVals gs
    ∃ ext : List (ArithGate F 1),
      res.1 = gsOut ++ ext ∧
      ext.length ≤ (6 * h.natDegree + 9) * gs.length ∧
      arithGatesValid 0 res.1 = true ∧
      res.2.1.length = finalVals.length ∧
      res.2.2.length = finalVals.length ∧
      (∀ i < finalVals.length,
        res.2.1.getD i 0 < res.1.length ∧
        res.2.2.getD i 0 < res.1.length ∧
        (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res.1).getD
            (res.2.1.getD i 0) 0 = finalVals.getD i 0 % h ∧
        (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res.1).getD
            (res.2.2.getD i 0) 0 = finalVals.getD i 0 / h) := by
  induction gs generalizing origVals gsOut remW quotW with
  | nil =>
    refine ⟨[], by simp [compileUnivarDivGates], by simp, hvalOut, hremLen, hquotLen, hinv⟩
  | cons g gs ih =>
    simp only [arithGatesValid, Bool.and_eq_true] at hgsVal
    set d := h.natDegree
    set p := evalArithGate Polynomial.C (fun _ => Polynomial.X) origVals g
    have hstep : ∃ (gsNext : List (ArithGate F 1)) (rW qW : Nat) (ext0 : List (ArithGate F 1)),
        compileUnivarDivGates h d xW hW origVals gsOut remW quotW (g :: gs) =
          compileUnivarDivGates h d xW hW (origVals ++ [p]) gsNext
            (remW ++ [rW]) (quotW ++ [qW]) gs ∧
        gsNext = gsOut ++ ext0 ∧
        ext0.length ≤ 6 * d + 9 ∧
        arithGatesValid 0 gsNext = true ∧
        rW < gsNext.length ∧ qW < gsNext.length ∧
        (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gsNext).getD rW 0 = p % h ∧
        (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gsNext).getD qW 0 = p / h := by
      set valsOut := evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gsOut
      have hvalsLen : valsOut.length = gsOut.length := by simp [valsOut, evalArithGates_length]
      cases g with
      | const c =>
        by_cases hd0 : d = 0
        · have hhc : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
          have hc0 : h.coeff 0 ≠ 0 := by intro hz; rw [hz, map_zero] at hhc; exact hh hhc
          have hq : h * Polynomial.C (c * (h.coeff 0)⁻¹) + 0 = Polynomial.C c := by
            rw [add_zero]
            calc h * Polynomial.C (c * (h.coeff 0)⁻¹)
                = Polynomial.C (h.coeff 0) * Polynomial.C (c * (h.coeff 0)⁻¹) :=
                  congrArg (· * _) hhc
              _ = Polynomial.C (h.coeff 0 * (c * (h.coeff 0)⁻¹)) := (map_mul _ _ _).symm
              _ = Polynomial.C c := by congr 1; field_simp [hc0]
          have hdm := poly_div_mod_unique hh hq
            (by rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hh]; exact WithBot.bot_lt_coe _)
          refine ⟨gsOut ++ [.const 0, .const (c * (h.coeff 0)⁻¹)], gsOut.length,
            gsOut.length + 1, [.const 0, .const (c * (h.coeff 0)⁻¹)],
            by simp [compileUnivarDivGates, p, hd0], rfl, by simp, ?_, by simp, by simp,
            ?_, ?_⟩
          · rw [arithGatesValid_append, hvalOut]; simp [arithGatesValid, ArithGate.valid]
          · rw [evalArithGates_append]
            simp only [evalArithGates, evalArithGate, List.append_assoc]
            rw [getD_append_right valsOut _ _ 0 (by omega), hvalsLen, Nat.sub_self]
            simp [p, evalArithGate, hdm.2]
          · rw [evalArithGates_append]
            simp only [evalArithGates, evalArithGate, List.append_assoc]
            rw [getD_append_right valsOut _ _ 0 (by omega), hvalsLen,
              show gsOut.length + 1 - gsOut.length = 1 by omega]
            simp [p, evalArithGate, hdm.1]
        · have hdPos : 0 < h.natDegree := Nat.pos_of_ne_zero hd0
          have hlt : (Polynomial.C c).degree < h.degree := by
            rw [Polynomial.degree_eq_natDegree hh]
            exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hdPos)
          have hdm := poly_div_mod_unique hh (by simp : h * 0 + Polynomial.C c = Polynomial.C c) hlt
          refine ⟨gsOut ++ [.const c, .const 0], gsOut.length, gsOut.length + 1,
            [.const c, .const 0], by simp [compileUnivarDivGates, p, hd0], rfl, by simp,
            ?_, by simp, by simp, ?_, ?_⟩
          · rw [arithGatesValid_append, hvalOut]; simp [arithGatesValid, ArithGate.valid]
          · rw [evalArithGates_append]; simp only [evalArithGates, evalArithGate, List.append_assoc]
            rw [getD_append_right valsOut _ _ 0 (by omega), hvalsLen, Nat.sub_self]
            simp [p, evalArithGate, hdm.2]
          · rw [evalArithGates_append]; simp only [evalArithGates, evalArithGate, List.append_assoc]
            rw [getD_append_right valsOut _ _ 0 (by omega), hvalsLen,
              show gsOut.length + 1 - gsOut.length = 1 by omega]
            simp [p, evalArithGate, hdm.1]
      | var i =>
        obtain ⟨ext₁, heq₁, hlen₁, hval₁, hrW₁, hev₁⟩ :=
          emitHornerAux_spec xW (Polynomial.X % h).coeff d gsOut hvalOut hxW hxEv
        set res₁ := emitHornerAux xW (Polynomial.X % h).coeff d gsOut
        have hxW₁ : xW < res₁.1.length := by rw [heq₁, List.length_append]; omega
        have hxEv₁ : (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res₁.1).getD xW 0 =
            Polynomial.X := by
          rw [heq₁, evalArithGates_append_getD_of_lt _ _ _ _ _ hxW, hxEv]
        obtain ⟨ext₂, heq₂, hlen₂, hval₂, hqW₂, hev₂⟩ :=
          emitHornerAux_spec xW (Polynomial.X / h).coeff 1 res₁.1 hval₁ hxW₁ hxEv₁
        set res₂ := emitHornerAux xW (Polynomial.X / h).coeff 1 res₁.1
        refine ⟨res₂.1, res₁.2, res₂.2, ext₁ ++ ext₂,
          by simp [compileUnivarDivGates, p, res₁, res₂],
          by rw [heq₂, heq₁, List.append_assoc], by simp [hlen₁, hlen₂]; omega, hval₂,
          by rw [heq₂, List.length_append]; omega, hqW₂, ?_, ?_⟩
        · rw [heq₂, evalArithGates_append_getD_of_lt _ _ _ _ _ hrW₁, hev₁]
          exact (poly_eq_sum_range_of_natDegree_le (Polynomial.X % h) (natDegree_mod_le _ _ hh)).symm
        · rw [hev₂]
          exact (poly_eq_sum_range_of_natDegree_le (Polynomial.X / h)
            (by simpa using natDegree_poly_div_le (Polynomial.X : Polynomial F) h)).symm
      | add u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgsVal
        obtain ⟨hru, hqu, hevru, hevqu⟩ := hinv u hgsVal.1.1
        obtain ⟨hrv, hqv, hevrv, hevqv⟩ := hinv v hgsVal.1.2
        have hdm := poly_div_mod_unique hh
          (by have h1 := EuclideanDomain.div_add_mod (origVals.getD u 0) h
              have h2 := EuclideanDomain.div_add_mod (origVals.getD v 0) h
              linear_combination h1 + h2 :
            h * (origVals.getD u 0 / h + origVals.getD v 0 / h) +
              (origVals.getD u 0 % h + origVals.getD v 0 % h) =
              origVals.getD u 0 + origVals.getD v 0)
          (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
            (max_lt (Polynomial.degree_mod_lt _ hh) (Polynomial.degree_mod_lt _ hh)))
        refine ⟨gsOut ++ [.add (remW.getD u 0) (remW.getD v 0),
          .add (quotW.getD u 0) (quotW.getD v 0)], gsOut.length, gsOut.length + 1,
          [.add (remW.getD u 0) (remW.getD v 0), .add (quotW.getD u 0) (quotW.getD v 0)],
          by simp [compileUnivarDivGates, p], rfl, by simp, ?_, by simp, by simp, ?_, ?_⟩
        · rw [arithGatesValid_append, hvalOut, Bool.true_and]
          simp only [arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
        · rw [evalArithGates_append]; simp only [evalArithGates, evalArithGate, List.append_assoc]
          rw [getD_append_right valsOut _ _ 0 (by omega), hvalsLen, Nat.sub_self]
          change valsOut.getD (remW.getD u 0) 0 + valsOut.getD (remW.getD v 0) 0 = _
          rw [hevru, hevrv, ← hdm.2]; rfl
        · rw [evalArithGates_append]; simp only [evalArithGates, evalArithGate, List.append_assoc]
          rw [getD_append_left valsOut _ (quotW.getD u 0) 0 (by omega),
            getD_append_left valsOut _ (quotW.getD v 0) 0 (by omega),
            hevqu, hevqv, getD_append_right valsOut _ _ 0 (by omega), hvalsLen,
            show gsOut.length + 1 - gsOut.length = 1 by omega]
          change origVals.getD u 0 / h + origVals.getD v 0 / h = _; rw [← hdm.1]; rfl
      | sub u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgsVal
        obtain ⟨hru, hqu, hevru, hevqu⟩ := hinv u hgsVal.1.1
        obtain ⟨hrv, hqv, hevrv, hevqv⟩ := hinv v hgsVal.1.2
        have hdm := poly_div_mod_unique hh
          (by have h1 := EuclideanDomain.div_add_mod (origVals.getD u 0) h
              have h2 := EuclideanDomain.div_add_mod (origVals.getD v 0) h
              linear_combination h1 - h2 :
            h * (origVals.getD u 0 / h - origVals.getD v 0 / h) +
              (origVals.getD u 0 % h - origVals.getD v 0 % h) =
              origVals.getD u 0 - origVals.getD v 0)
          (lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
            (max_lt (Polynomial.degree_mod_lt _ hh) (Polynomial.degree_mod_lt _ hh)))
        refine ⟨gsOut ++ [.sub (remW.getD u 0) (remW.getD v 0),
          .sub (quotW.getD u 0) (quotW.getD v 0)], gsOut.length, gsOut.length + 1,
          [.sub (remW.getD u 0) (remW.getD v 0), .sub (quotW.getD u 0) (quotW.getD v 0)],
          by simp [compileUnivarDivGates, p], rfl, by simp, ?_, by simp, by simp, ?_, ?_⟩
        · rw [arithGatesValid_append, hvalOut, Bool.true_and]
          simp only [arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
        · rw [evalArithGates_append]; simp only [evalArithGates, evalArithGate, List.append_assoc]
          rw [getD_append_right valsOut _ _ 0 (by omega), hvalsLen, Nat.sub_self]
          change valsOut.getD (remW.getD u 0) 0 - valsOut.getD (remW.getD v 0) 0 = _
          rw [hevru, hevrv, ← hdm.2]; rfl
        · rw [evalArithGates_append]; simp only [evalArithGates, evalArithGate, List.append_assoc]
          rw [getD_append_left valsOut _ (quotW.getD u 0) 0 (by omega),
            getD_append_left valsOut _ (quotW.getD v 0) 0 (by omega),
            hevqu, hevqv, getD_append_right valsOut _ _ 0 (by omega), hvalsLen,
            show gsOut.length + 1 - gsOut.length = 1 by omega]
          change origVals.getD u 0 / h - origVals.getD v 0 / h = _; rw [← hdm.1]; rfl
      | mul u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgsVal
        obtain ⟨hru, hqu, hevru, hevqu⟩ := hinv u hgsVal.1.1
        obtain ⟨hrv, hqv, hevrv, hevqv⟩ := hinv v hgsVal.1.2
        set r1 := origVals.getD u 0 % h
        set r2 := origVals.getD v 0 % h
        obtain ⟨ext₁, heq₁, hlen₁, hval₁, hrW₁, hev₁⟩ :=
          emitHornerAux_spec xW ((r1 * r2) % h).coeff d gsOut hvalOut hxW hxEv
        set res₁ := emitHornerAux xW ((r1 * r2) % h).coeff d gsOut
        have hxW₁ : xW < res₁.1.length := by rw [heq₁, List.length_append]; omega
        have hxEv₁ : (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res₁.1).getD xW 0 =
            Polynomial.X := by
          rw [heq₁, evalArithGates_append,
            evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hxW), hxEv]
        obtain ⟨ext₂, heq₂, hlen₂, hval₂, hqRemW, hev₂⟩ :=
          emitHornerAux_spec xW ((r1 * r2) / h).coeff d res₁.1 hval₁ hxW₁ hxEv₁
        set res₂ := emitHornerAux xW ((r1 * r2) / h).coeff d res₁.1
        set qu := quotW.getD u 0
        set qv := quotW.getD v 0
        set ru := remW.getD u 0
        set rv := remW.getD v 0
        set L := res₂.1.length
        set tail : List (ArithGate F 1) :=
          [.mul qu qv, .mul L hW, .mul qu rv, .mul ru qv,
           .add (L + 1) (L + 2), .add (L + 4) (L + 3), .add (L + 5) res₂.2]
        have hgsLe : gsOut.length ≤ L := by
          rw [show L = res₂.1.length from rfl, heq₂, heq₁, List.length_append, List.length_append]
          omega
        have hpref2 : ∀ w < gsOut.length,
            (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res₂.1).getD w 0 =
              valsOut.getD w 0 := fun w hw => by
          rw [heq₂, heq₁, List.append_assoc, evalArithGates_append,
            evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hw)]
        obtain ⟨hmodEq, hdivEq⟩ := mul_div_mod_decomp (origVals.getD u 0) (origVals.getD v 0) h hh
        refine ⟨res₂.1 ++ tail, res₁.2, L + 6, ext₁ ++ ext₂ ++ tail,
          by simp [compileUnivarDivGates, p, r1, r2, res₁, res₂, qu, qv, ru, rv, L, tail],
          by rw [heq₂, heq₁, ← List.append_assoc, ← List.append_assoc],
          by simp [tail, hlen₁, hlen₂]; omega, ?_,
          by rw [List.length_append, heq₂, List.length_append]; omega,
          by simp [tail, L], ?_, ?_⟩
        · rw [arithGatesValid_append, hval₂, Bool.true_and]
          simp only [tail, arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
            ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
            ⟨by omega, by omega⟩, trivial⟩
        · rw [evalArithGates_append,
            evalArithGates_prefix_getD _ _ _ _ (by
              simp only [evalArithGates_length]
              rw [heq₂, List.length_append]; omega),
            heq₂, evalArithGates_append,
            evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hrW₁), hev₁]
          rw [← poly_eq_sum_range_of_natDegree_le _ (natDegree_mod_le _ _ hh)]
          simpa [p, evalArithGate, r1, r2] using hmodEq.symm
        · set vals₂ := evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res₂.1
          have hL2 : vals₂.length = L := by simp [vals₂, L, evalArithGates_length]
          have hqu2 : vals₂.getD qu 0 = origVals.getD u 0 / h := by rw [hpref2 _ hqu, hevqu]
          have hqv2 : vals₂.getD qv 0 = origVals.getD v 0 / h := by rw [hpref2 _ hqv, hevqv]
          have hru2 : vals₂.getD ru 0 = r1 := by rw [hpref2 _ hru, hevru]
          have hrv2 : vals₂.getD rv 0 = r2 := by rw [hpref2 _ hrv, hevrv]
          have hh2 : vals₂.getD hW 0 = h := by rw [hpref2 _ hhW, hhEv]
          have hqRem2 : vals₂.getD res₂.2 0 = (r1 * r2) / h := by
            rw [hev₂]
            exact (poly_eq_sum_range_of_natDegree_le _
              (natDegree_mul_mod_div_le (origVals.getD u 0) (origVals.getD v 0) h hh)).symm
          rw [evalArithGates_append]
          simp only [tail, evalArithGates, evalArithGate, List.append_assoc]
          have hget : ∀ (xs : List (Polynomial F)) (w : Nat), w < L →
              (vals₂ ++ xs).getD w 0 = vals₂.getD w 0 := fun xs w hw =>
            getD_append_left vals₂ xs w 0 (by omega)
          have hgetR : ∀ (xs : List (Polynomial F)) (k : Nat),
              (vals₂ ++ xs).getD (L + k) 0 = xs.getD k 0 := fun xs k => by
            rw [getD_append_right vals₂ xs (L + k) 0 (by omega), hL2, Nat.add_sub_cancel_left]
          have hgetL : ∀ (xs : List (Polynomial F)),
              (vals₂ ++ xs).getD L 0 = xs.getD 0 0 := fun xs => by
            simpa using hgetR xs 0
          rw [hget _ qu (by omega), hget _ qv (by omega), hget _ ru (by omega),
            hget _ rv (by omega), hget _ hW (by omega), hget _ res₂.2 hqRemW,
            hgetL, hgetR _ 1, hgetR _ 2, hgetR _ 3, hgetR _ 4, hgetR _ 5, hgetR _ 6]
          change (vals₂.getD qu 0 * vals₂.getD qv 0 * vals₂.getD hW 0 +
            vals₂.getD qu 0 * vals₂.getD rv 0) +
            vals₂.getD ru 0 * vals₂.getD qv 0 + vals₂.getD res₂.2 0 = _
          rw [hqu2, hqv2, hru2, hrv2, hh2, hqRem2]
          simpa [p, evalArithGate, r1, r2] using hdivEq.symm
    obtain ⟨gsNext, rW, qW, ext0, hrec, hgsNextEq, hext0Len, hvalNext, hrWlt, hqWlt,
      hevR, hevQ⟩ := hstep
    have hxWNext : xW < gsNext.length := by rw [hgsNextEq, List.length_append]; omega
    have hhWNext : hW < gsNext.length := by rw [hgsNextEq, List.length_append]; omega
    have hprefNext : ∀ w < gsOut.length,
        (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gsNext).getD w 0 =
          (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gsOut).getD w 0 := fun w hw => by
      rw [hgsNextEq, evalArithGates_append,
        evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hw)]
    have hinvNext : ∀ i < (origVals ++ [p]).length,
        (remW ++ [rW]).getD i 0 < gsNext.length ∧ (quotW ++ [qW]).getD i 0 < gsNext.length ∧
        (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gsNext).getD
            ((remW ++ [rW]).getD i 0) 0 = (origVals ++ [p]).getD i 0 % h ∧
        (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gsNext).getD
            ((quotW ++ [qW]).getD i 0) 0 = (origVals ++ [p]).getD i 0 / h := by
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < origVals.length
      · obtain ⟨hri, hqi, hevri, hevqi⟩ := hinv i hlt
        rw [getD_append_left remW [rW] i 0 (by omega),
          getD_append_left quotW [qW] i 0 (by omega),
          getD_append_left origVals [p] i 0 hlt]
        exact ⟨by rw [hgsNextEq, List.length_append]; omega,
          by rw [hgsNextEq, List.length_append]; omega,
          by rw [hprefNext _ hri, hevri], by rw [hprefNext _ hqi, hevqi]⟩
      · have hieq : i = origVals.length := by omega
        subst hieq
        rw [getD_append_right remW [rW] _ 0 (by omega), hremLen, Nat.sub_self,
          getD_append_right quotW [qW] _ 0 (by omega), hquotLen, Nat.sub_self,
          getD_append_right origVals [p] _ 0 le_rfl, Nat.sub_self]
        exact ⟨hrWlt, hqWlt, hevR, hevQ⟩
    obtain ⟨extRest, heqRest, hlenRest, hvalRest, hrLenRest, hqLenRest, hinvRest⟩ :=
      ih (origVals ++ [p]) gsNext (remW ++ [rW]) (quotW ++ [qW])
        (by simp [hremLen]) (by simp [hquotLen]) hvalNext hxWNext hhWNext
        (by rw [hprefNext _ hxW, hxEv]) (by rw [hprefNext _ hhW, hhEv]) hinvNext
        (by simpa [List.length_append] using hgsVal.2)
    refine ⟨ext0 ++ extRest, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrec, heqRest, hgsNextEq, List.append_assoc]
    · simp only [List.length_append, List.length_cons]
      have hmul : (6 * h.natDegree + 9) * (gs.length + 1) =
          (6 * h.natDegree + 9) + (6 * h.natDegree + 9) * gs.length := by ring
      rw [hmul]
      exact Nat.add_le_add hext0Len hlenRest
    · simpa [hrec] using hvalRest
    · simpa [hrec, evalArithGates, p] using hrLenRest
    · simpa [hrec, evalArithGates, p] using hqLenRest
    · simpa [hrec, evalArithGates, p] using hinvRest

/-- **DJPS '21 Theorem 13 (Univariate Division Elimination):**
Over every field `F`, given a well-formed univariate circuit `Cg : ArithCircuit F 1` of size `s`
computing `g : Polynomial F` and any nonzero divisor `h : Polynomial F` of degree `d`, there exist
well-formed circuits `Cq, Cr : ArithCircuit F 1` computing `g / h` and `g % h` identically, each
of size at most `(6 * d + 9) * s + 3 * d + 2` (`O(s * (d + 1))`). -/
theorem djps21_theorem13_univariate_div_mod {F : Type*} [Field F]
    (Cg : ArithCircuit F 1) (h : Polynomial F)
    (hWF : Cg.WellFormed = true) (hh : h ≠ 0) :
    ∃ (Cq Cr : ArithCircuit F 1),
      Cq.WellFormed = true ∧ Cr.WellFormed = true ∧
      Cq.size ≤ (6 * h.natDegree + 9) * Cg.size + 3 * h.natDegree + 2 ∧
      Cr.size ≤ (6 * h.natDegree + 9) * Cg.size + 3 * h.natDegree + 2 ∧
      circuitToPoly Cq = circuitToPoly Cg / h ∧
      circuitToPoly Cr = circuitToPoly Cg % h := by
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  have hval0 : arithGatesValid 0 ([ArithGate.var (0 : Fin 1)] : List (ArithGate F 1)) = true := by
    simp [arithGatesValid, ArithGate.valid]
  have hxEv0 : (evalArithGates Polynomial.C (fun _ => Polynomial.X) []
      ([ArithGate.var (0 : Fin 1)] : List (ArithGate F 1))).getD 0 0 = Polynomial.X := rfl
  obtain ⟨extH, heqH, hlenH, hvalH, hhWlt, hevH⟩ :=
    emitHornerAux_spec 0 h.coeff h.natDegree [.var 0] hval0 (by simp) hxEv0
  set resH := emitHornerAux 0 h.coeff h.natDegree ([.var 0] : List (ArithGate F 1))
  have hxWH : 0 < resH.1.length := by rw [heqH, List.length_append]; simp
  have hxEvH : (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] resH.1).getD 0 0 =
      Polynomial.X := by
    rw [heqH, evalArithGates_append,
      evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]), hxEv0]
  have hevH' : (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] resH.1).getD resH.2 0 =
      h := by
    rw [hevH]
    exact (poly_eq_sum_range_of_natDegree_le h le_rfl).symm
  obtain ⟨extC, heqC, hlenC, hvalC, _, _, hinvC⟩ :=
    compileUnivarDivGates_spec h hh 0 resH.2 [] resH.1 [] [] Cg.gates rfl rfl hvalH hxWH hhWlt
      hxEvH hevH' (fun _ hi => nomatch hi) hWF.1
  set resC := compileUnivarDivGates h h.natDegree 0 resH.2 [] resH.1 [] [] Cg.gates
  have hCgOut : Cg.out < (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] Cg.gates).length := by
    simpa [evalArithGates_length] using hWF.2
  obtain ⟨hro, hqo, hevro, hevqo⟩ := hinvC Cg.out hCgOut
  refine ⟨⟨resC.1, resC.2.2.getD Cg.out 0⟩, ⟨resC.1, resC.2.1.getD Cg.out 0⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨hvalC, decide_eq_true hqo⟩
  · exact Bool.and_eq_true_iff.mpr ⟨hvalC, decide_eq_true hro⟩
  · simp only [ArithCircuit.size, heqC, heqH, List.length_append, List.length_singleton, hlenH]
    omega
  · simp only [ArithCircuit.size, heqC, heqH, List.length_append, List.length_singleton, hlenH]
    omega
  · rw [circuitToPoly_eq_evalRing, circuitToPoly_eq_evalRing]
    exact hevqo
  · rw [circuitToPoly_eq_evalRing, circuitToPoly_eq_evalRing]
    exact hevro

/-- **DJPS '21 Corollary 14 (Univariate Exact Division):**
If `g = f * h` in `Polynomial F` with `h ≠ 0` and `L(g) ≤ s`, `deg(h) = d`, then `f` has a
well-formed `ArithCircuit F 1` of size `≤ (6 * d + 9) * s + 3 * d + 2`. -/
theorem djps21_corollary14_univariate_exact_div {F : Type*} [Field F]
    (Cg : ArithCircuit F 1) (f h : Polynomial F)
    (hWF : Cg.WellFormed = true) (hh : h ≠ 0) (heq : circuitToPoly Cg = f * h) :
    ∃ Cf : ArithCircuit F 1,
      Cf.WellFormed = true ∧
      Cf.size ≤ (6 * h.natDegree + 9) * Cg.size + 3 * h.natDegree + 2 ∧
      circuitToPoly Cf = f := by
  obtain ⟨Cq, _, hqWF, _, hqSz, _, hqPoly, _⟩ := djps21_theorem13_univariate_div_mod Cg h hWF hh
  refine ⟨Cq, hqWF, hqSz, ?_⟩
  rw [hqPoly, heq, mul_div_cancel_right₀ f hh]

/-- Geometric-sum polynomial `∑_{i=0}^d X^i` in `Polynomial R`. -/
noncomputable def geomSumPoly {R : Type*} [Semiring R] (d : Nat) : Polynomial R :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.X ^ i

/-- Constant-free binary-splitting emitter computing `(X^n, ∑_{i < n} X^i)` given wires
`oneW` (holding `1`) and `xW` (holding `X`). -/
def emitGeomSumAux {R : Type*} [Ring R] (oneW xW : Nat) :
    Nat → List (ArithGate R 1) → List (ArithGate R 1) × Nat × Nat
  | 0, gs => (gs ++ [.const 0], oneW, gs.length)
  | n + 1, gs =>
    let m := (n + 1) / 2
    have hm : m < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
    let (gs₁, pW, sW) := emitGeomSumAux oneW xW m gs
    let p2W := gs₁.length
    let onePlusP := gs₁.length + 1
    let s2W := gs₁.length + 2
    if (n + 1) % 2 = 0 then
      (gs₁ ++ [.mul pW pW, .add oneW pW, .mul sW onePlusP], p2W, s2W)
    else
      let pOdd := gs₁.length + 3
      let sOdd := gs₁.length + 4
      (gs₁ ++ [.mul pW pW, .add oneW pW, .mul sW onePlusP,
        .mul p2W xW, .add s2W p2W], pOdd, sOdd)
termination_by n _ => n

/-- Algebraic doubling identity for geometric sums:
`(∑_{i < m} X^i) * (1 + X^m) = ∑_{i < 2 * m} X^i`. -/
theorem geomSum_double {R : Type*} [CommRing R] (m : Nat) :
    (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial R) ^ i) * (1 + Polynomial.X ^ m) =
      ∑ i ∈ Finset.range (2 * m), (Polynomial.X : Polynomial R) ^ i := by
  rw [mul_add, mul_one, Finset.sum_mul, show 2 * m = m + m by omega, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_add, add_comm]

/-- Specification of `emitGeomSumAux`: constant-free, `≤ 5 * (Nat.log 2 n + 1) + 1` gates,
exact computation of `(X^n, ∑_{i < n} X^i)` over every `CommRing R`. -/
theorem emitGeomSumAux_spec {R : Type*} [CommRing R] (oneW xW n : Nat)
    (gs : List (ArithGate R 1))
    (hval : arithGatesValid 0 gs = true) (hcf : arithGatesConstFree gs)
    (h1 : oneW < gs.length) (hx : xW < gs.length)
    (h1Ev : (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gs).getD oneW 0 = 1)
    (hxEv : (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gs).getD xW 0 = Polynomial.X) :
    let res := emitGeomSumAux oneW xW n gs
    ∃ ext : List (ArithGate R 1),
      res.1 = gs ++ ext ∧
      ext.length ≤ 5 * (Nat.log 2 n + 1) + 1 ∧
      arithGatesValid 0 res.1 = true ∧
      arithGatesConstFree res.1 ∧
      res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
      (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res.1).getD res.2.1 0 =
        Polynomial.X ^ n ∧
      (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res.1).getD res.2.2 0 =
        ∑ i ∈ Finset.range n, Polynomial.X ^ i := by
  induction n using Nat.strongRecOn generalizing gs with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨[.const 0], by simp [emitGeomSumAux], by simp, ?_, ?_,
        by simp [emitGeomSumAux]; omega, by simp [emitGeomSumAux], ?_, ?_⟩
      · rw [emitGeomSumAux, arithGatesValid_append, hval]
        simp [arithGatesValid, ArithGate.valid]
      · intro g hg
        simp only [emitGeomSumAux, List.mem_append, List.mem_singleton] at hg
        rcases hg with hmem | rfl
        · exact hcf g hmem
        · exact Or.inr (Or.inl rfl)
      · simp only [emitGeomSumAux, evalArithGates_append]
        rw [evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact h1), h1Ev]
        simp
      · simp only [emitGeomSumAux, evalArithGates_append, evalArithGates, evalArithGate]
        have hlen : (evalArithGates Polynomial.C (fun _ => Polynomial.X) [] gs).length =
            gs.length := by simp [evalArithGates_length]
        rw [getD_append_right _ _ _ 0 (by omega), hlen, Nat.sub_self]
        simp
    | succ k =>
      set m := (k + 1) / 2
      have hm : m < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      obtain ⟨ext₁, heq₁, hlen₁, hval₁, hcf₁, hpW, hsW, hpEv, hsEv⟩ :=
        ih m hm gs hval hcf h1 hx h1Ev hxEv
      set res₁ := emitGeomSumAux oneW xW m gs
      set L := res₁.1.length
      set vals₁ := evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res₁.1
      have hL1 : vals₁.length = L := by simp [vals₁, L, evalArithGates_length]
      have h1lt₁ : oneW < L := by rw [show L = res₁.1.length from rfl, heq₁, List.length_append]; omega
      have hxlt₁ : xW < L := by rw [show L = res₁.1.length from rfl, heq₁, List.length_append]; omega
      have h1Ev₁ : vals₁.getD oneW 0 = 1 := by
        rw [show vals₁ = evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res₁.1 from rfl,
          heq₁, evalArithGates_append,
          evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact h1), h1Ev]
      have hxEv₁ : vals₁.getD xW 0 = Polynomial.X := by
        rw [show vals₁ = evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res₁.1 from rfl,
          heq₁, evalArithGates_append,
          evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hx), hxEv]
      have hlog : Nat.log 2 m + 1 ≤ Nat.log 2 (k + 1) + 1 ∧
          (m ≠ 0 → Nat.log 2 m + 1 ≤ Nat.log 2 (k + 1)) := by
        constructor
        · exact Nat.add_le_add_right (Nat.log_mono_right (Nat.le_of_lt hm)) 1
        · intro hm0
          have hge2 : 2 ≤ k + 1 := by omega
          rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hge2]
      have hlenBound : ext₁.length + 5 ≤ 5 * (Nat.log 2 (k + 1) + 1) + 1 := by
        by_cases hm0 : m = 0
        · have hle : ext₁.length ≤ 1 := by
            have heq0 : gs ++ ext₁ = gs ++ [.const 0] := by
              rw [← heq₁]; simp [res₁, hm0, emitGeomSumAux]
            have hcancel := List.append_cancel_left heq0
            simp [hcancel]
          omega
        · have := hlog.2 hm0
          omega
      have hget : ∀ (xs : List (Polynomial R)) (w : Nat), w < L →
          (vals₁ ++ xs).getD w 0 = vals₁.getD w 0 := fun xs w hw =>
        getD_append_left vals₁ xs w 0 (by omega)
      have hgetR : ∀ (xs : List (Polynomial R)) (j : Nat),
          (vals₁ ++ xs).getD (L + j) 0 = xs.getD j 0 := fun xs j => by
        rw [getD_append_right vals₁ xs (L + j) 0 (by omega), hL1, Nat.add_sub_cancel_left]
      have hgetL : ∀ (xs : List (Polynomial R)),
          (vals₁ ++ xs).getD L 0 = xs.getD 0 0 := fun xs => by simpa using hgetR xs 0
      by_cases heven : (k + 1) % 2 = 0
      · set tail : List (ArithGate R 1) :=
          [.mul res₁.2.1 res₁.2.1, .add oneW res₁.2.1, .mul res₁.2.2 (L + 1)]
        have hresEq : emitGeomSumAux oneW xW (k + 1) gs = (res₁.1 ++ tail, L, L + 2) := by
          rw [emitGeomSumAux.eq_2]; simp only [heven, ↓reduceIte]; rfl
        have h2m : k + 1 = 2 * m := by omega
        refine ⟨ext₁ ++ tail, by rw [hresEq, heq₁, List.append_assoc], by simp [tail]; omega,
          ?_, ?_, by rw [hresEq]; simp [tail, L], by rw [hresEq]; simp [tail, L], ?_, ?_⟩
        · rw [hresEq, arithGatesValid_append, hval₁, Bool.true_and]
          simp only [tail, arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
        · intro g hg; rw [hresEq] at hg
          simp only [tail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with hmem | rfl | rfl | rfl
          · exact hcf₁ g hmem
          all_goals trivial
        · rw [hresEq, evalArithGates_append]
          simp only [tail, evalArithGates, evalArithGate, List.append_assoc]
          rw [getD_append_right vals₁ _ _ 0 (by omega), hL1, Nat.sub_self]
          change vals₁.getD res₁.2.1 0 * vals₁.getD res₁.2.1 0 = _
          rw [hpEv, ← pow_add, show m + m = k + 1 by omega]
        · rw [hresEq, evalArithGates_append]
          simp only [tail, evalArithGates, evalArithGate, List.append_assoc]
          rw [hget _ oneW h1lt₁, hget _ res₁.2.1 hpW, hget _ res₁.2.2 hsW, hgetR _ 1, hgetR _ 2]
          change vals₁.getD res₁.2.2 0 * (vals₁.getD oneW 0 + vals₁.getD res₁.2.1 0) = _
          rw [hsEv, h1Ev₁, hpEv, geomSum_double, ← h2m]
      · set tail : List (ArithGate R 1) :=
          [.mul res₁.2.1 res₁.2.1, .add oneW res₁.2.1, .mul res₁.2.2 (L + 1),
           .mul L xW, .add (L + 2) L]
        have hresEq : emitGeomSumAux oneW xW (k + 1) gs = (res₁.1 ++ tail, L + 3, L + 4) := by
          rw [emitGeomSumAux.eq_2]; simp only [heven, ↓reduceIte]; rfl
        have h2m1 : k + 1 = 2 * m + 1 := by omega
        refine ⟨ext₁ ++ tail, by rw [hresEq, heq₁, List.append_assoc], by simp [tail]; omega,
          ?_, ?_, by rw [hresEq]; simp [tail, L], by rw [hresEq]; simp [tail, L], ?_, ?_⟩
        · rw [hresEq, arithGatesValid_append, hval₁, Bool.true_and]
          simp only [tail, arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
            ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
        · intro g hg; rw [hresEq] at hg
          simp only [tail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with hmem | rfl | rfl | rfl | rfl | rfl
          · exact hcf₁ g hmem
          all_goals trivial
        · rw [hresEq, evalArithGates_append]
          simp only [tail, evalArithGates, evalArithGate, List.append_assoc]
          rw [hget _ oneW h1lt₁, hget _ xW hxlt₁, hget _ res₁.2.1 hpW, hget _ res₁.2.2 hsW,
            hgetL, hgetR _ 1, hgetR _ 2, hgetR _ 3]
          change (vals₁.getD res₁.2.1 0 * vals₁.getD res₁.2.1 0) * vals₁.getD xW 0 = _
          rw [hpEv, hxEv₁, ← pow_add, ← pow_succ, show m + m + 1 = k + 1 by omega]
        · rw [hresEq, evalArithGates_append]
          simp only [tail, evalArithGates, evalArithGate, List.append_assoc]
          rw [hget _ oneW h1lt₁, hget _ xW hxlt₁, hget _ res₁.2.1 hpW, hget _ res₁.2.2 hsW,
            hgetL, hgetR _ 1, hgetR _ 2, hgetR _ 4]
          simp only [List.singleton_append, List.getD_cons_zero, List.getD_cons_succ]
          rw [show evalArithGates Polynomial.C (fun _ => Polynomial.X) [] res₁.1 = vals₁ from rfl,
            hgetL, List.getD_cons_zero, hsEv, h1Ev₁, hpEv, geomSum_double, ← pow_add,
            show m + m = 2 * m by omega, h2m1, Finset.sum_range_succ]

/-- **DJPS '21 Remark 15 (Logarithmic-Size Constant-Free Geometric Sum Circuit):**
Over every commutative ring `R`, `geomSumPoly d = ∑_{i=0}^d X^i` has a constant-free well-formed
`ArithCircuit R 1` of size at most `5 * (Nat.log 2 (d + 1) + 1) + 3`. -/
theorem djps21_remark15_geom_sum_log_circuit {R : Type*} [CommRing R] (d : Nat) :
    ∃ C : ArithCircuit R 1,
      C.WellFormed = true ∧
      circuitIsConstFree C ∧
      C.size ≤ 5 * (Nat.log 2 (d + 1) + 1) + 3 ∧
      circuitToPoly C = geomSumPoly d := by
  let base : List (ArithGate R 1) := [.const 1, .var 0]
  have hval0 : arithGatesValid 0 base = true := by simp [base, arithGatesValid, ArithGate.valid]
  have hcf0 : arithGatesConstFree base := by
    intro g hg
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · trivial
  obtain ⟨ext, heq, hlen, hval, hcf, _, hsW, _, hsEv⟩ :=
    emitGeomSumAux_spec (R := R) 0 1 (d + 1) base hval0 hcf0 (by simp [base]) (by simp [base])
      rfl rfl
  set res := emitGeomSumAux (R := R) 0 1 (d + 1) base
  refine ⟨⟨res.1, res.2.2⟩, by simp [ArithCircuit.WellFormed, hval, hsW], hcf,
    by simp [ArithCircuit.size, heq, base]; omega, ?_⟩
  rw [circuitToPoly_eq_evalRing]
  exact hsEv

/-- **Constant-Free Binary Exponentiation Circuit:**
Over every commutative ring `R`, `X^n` has a constant-free well-formed `ArithCircuit R 1` of size
at most `5 * (Nat.log 2 n + 1) + 3`. -/
theorem djps21_monomial_pow_log_circuit {R : Type*} [CommRing R] (n : Nat) :
    ∃ C : ArithCircuit R 1,
      C.WellFormed = true ∧
      circuitIsConstFree C ∧
      C.size ≤ 5 * (Nat.log 2 n + 1) + 3 ∧
      circuitToPoly C = Polynomial.X ^ n := by
  let base : List (ArithGate R 1) := [.const 1, .var 0]
  have hval0 : arithGatesValid 0 base = true := by simp [base, arithGatesValid, ArithGate.valid]
  have hcf0 : arithGatesConstFree base := by
    intro g hg
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · trivial
  obtain ⟨ext, heq, hlen, hval, hcf, hpW, _, hpEv, _⟩ :=
    emitGeomSumAux_spec (R := R) 0 1 n base hval0 hcf0 (by simp [base]) (by simp [base])
      rfl rfl
  set res := emitGeomSumAux (R := R) 0 1 n base
  refine ⟨⟨res.1, res.2.1⟩, by simp [ArithCircuit.WellFormed, hval, hpW], hcf,
    by simp [ArithCircuit.size, heq, base]; omega, ?_⟩
  rw [circuitToPoly_eq_evalRing]
  exact hpEv

/-! ## Section 3: Ring-Universal `Lemma 61` (Extraction Modulo `x_n^{d+1}`) -/

/-- Emit the `k`-th Cauchy convolution `∑_{i=0}^k uW[i] * vW[k - i]` using `2 * k + 1` gates. -/
def emitConvEntry {R : Type*} [Zero R] {m : Nat} (uW vW : List Nat) (k : Nat)
    (gs : List (ArithGate R m)) : List (ArithGate R m) × Nat :=
  let rec go (i : Nat) (gsCur : List (ArithGate R m)) (prods : List Nat) :
      List (ArithGate R m) × List Nat :=
    match i with
    | 0 => (gsCur, prods)
    | j + 1 =>
      let idx := k - j
      let pW := gsCur.length
      go j (gsCur ++ [.mul (uW.getD idx 0) (vW.getD (k - idx) 0)]) (prods ++ [pW])
  let (gs₁, prods) := go (k + 1) gs []
  emitArithSum gs₁ prods

/-- Specification of the product-accumulation loop inside `emitConvEntry`. -/
private theorem emitConvEntry_go_spec {R : Type*} [CommRing R] {m : Nat}
    (uW vW : List Nat) (k i : Nat) (hi : i ≤ k + 1)
    (gs : List (ArithGate R m)) (prods : List Nat)
    (hval : arithGatesValid 0 gs = true)
    (huW : ∀ j ≤ k, uW.getD j 0 < gs.length)
    (hvW : ∀ j ≤ k, vW.getD j 0 < gs.length)
    (hprods : ∀ w ∈ prods, w < gs.length) :
    let res := emitConvEntry.go uW vW k i gs prods
    ∃ ext : List (ArithGate R m),
      res.1 = gs ++ ext ∧
      ext.length = i ∧
      arithGatesValid 0 res.1 = true ∧
      (arithGatesConstFree gs → arithGatesConstFree res.1) ∧
      res.2.length = prods.length + i ∧
      (∀ w ∈ res.2, w < res.1.length) ∧
      (res.2.map fun w => (evalArithGates MvPolynomial.C MvPolynomial.X [] res.1).getD w 0) =
        (prods.map fun w => (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0) ++
        ((List.range i).map fun t =>
          let idx := k + 1 - i + t
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (uW.getD idx 0) 0 *
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (vW.getD (k - idx) 0) 0) := by
  induction i generalizing gs prods with
  | zero =>
    refine ⟨[], by simp [emitConvEntry.go], rfl, hval, id, by simp [emitConvEntry.go],
      hprods, by simp [emitConvEntry.go]⟩
  | succ j ih =>
    set idx := k - j
    have hidx : idx ≤ k := Nat.sub_le k j
    have hkidx : k - idx ≤ k := Nat.sub_le k idx
    have hu : uW.getD idx 0 < gs.length := huW idx hidx
    have hv : vW.getD (k - idx) 0 < gs.length := hvW (k - idx) hkidx
    set gs₁ := gs ++ [.mul (uW.getD idx 0) (vW.getD (k - idx) 0)]
    have hval₁ : arithGatesValid 0 gs₁ = true := by
      rw [arithGatesValid_append, hval, Bool.true_and]
      simp only [arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, trivial⟩
    have hcf₁ : arithGatesConstFree gs → arithGatesConstFree gs₁ := by
      intro hcf g hg
      simp only [gs₁, List.mem_append, List.mem_singleton] at hg
      rcases hg with hm | rfl
      · exact hcf g hm
      · trivial
    have hpref₁ : ∀ w < gs.length,
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gs₁).getD w 0 =
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0 := fun w hw => by
      rw [evalArithGates_append,
        evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hw)]
    have hnewEv : (evalArithGates MvPolynomial.C MvPolynomial.X [] gs₁).getD gs.length 0 =
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (uW.getD idx 0) 0 *
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (vW.getD (k - idx) 0) 0 := by
      rw [evalArithGates_append]
      simp only [evalArithGates, evalArithGate]
      have hlen : (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).length = gs.length := by
        simp [evalArithGates_length]
      rw [getD_append_right _ _ _ 0 (by omega), hlen, Nat.sub_self]; rfl
    obtain ⟨ext₂, heq₂, hlen₂, hval₂, hcf₂, hpLen₂, hpLt₂, hmap₂⟩ :=
      ih (by omega) gs₁ (prods ++ [gs.length]) hval₁
        (fun t ht => by simp only [gs₁, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt (huW t ht))
        (fun t ht => by simp only [gs₁, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt (hvW t ht))
        (fun w hw => by
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hm | rfl
          · simp only [gs₁, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt (hprods w hm)
          · simp only [gs₁, List.length_append, List.length_singleton]; exact Nat.lt_succ_self _)
    refine ⟨.mul (uW.getD idx 0) (vW.getD (k - idx) 0) :: ext₂,
      by simpa [emitConvEntry.go, gs₁, List.append_assoc] using heq₂,
      by simp [hlen₂], hval₂, fun hcf => hcf₂ (hcf₁ hcf),
      by
        change (emitConvEntry.go uW vW k j gs₁ (prods ++ [gs.length])).2.length = _
        rw [hpLen₂, List.length_append, List.length_singleton]; omega,
      hpLt₂, ?_⟩
    change ((emitConvEntry.go uW vW k j gs₁ (prods ++ [gs.length])).2.map
      fun w => (evalArithGates MvPolynomial.C MvPolynomial.X []
        (emitConvEntry.go uW vW k j gs₁ (prods ++ [gs.length])).1).getD w 0) = _
    rw [hmap₂]
    have hprodsEq : (prods.map fun w =>
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gs₁).getD w 0) =
        prods.map fun w => (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0 :=
      List.map_congr_left fun w hw => hpref₁ w (hprods w hw)
    rw [List.map_append, List.map_singleton, hprodsEq, hnewEv, List.append_assoc]
    congr 1
    have hrange : List.range (j + 1) = 0 :: (List.range j).map Nat.succ := List.range_succ_eq_map
    rw [hrange, List.map_cons, List.map_map]
    simp only [List.singleton_append]
    congr 1
    · simp [idx]
    · refine List.map_congr_left fun t ht => ?_
      have htlt : t < j := List.mem_range.mp ht
      have hidxEq : k + 1 - j + t = k + 1 - (j + 1) + t.succ := by omega
      simp only [Function.comp_def, hidxEq]
      rw [hpref₁ _ (huW _ (by omega)), hpref₁ _ (hvW _ (by omega))]

/-- `emitArithSum` preserves `arithGatesConstFree`. -/
theorem emitArithSum_constFree {R : Type*} [Ring R] {m : Nat}
    (gs : List (ArithGate R m)) (ws : List Nat) (hcf : arithGatesConstFree gs) :
    arithGatesConstFree (emitArithSum gs ws).1 := by
  induction ws generalizing gs with
  | nil =>
    intro g hg
    simp only [emitArithSum, List.mem_append, List.mem_singleton] at hg
    rcases hg with hm | rfl
    · exact hcf g hm
    · exact Or.inr (Or.inl rfl)
  | cons w ws ih =>
    cases ws with
    | nil => exact hcf
    | cons w₂ ws₂ =>
      intro g hg
      simp only [emitArithSum, List.mem_append, List.mem_singleton] at hg
      rcases hg with hm | rfl
      · exact ih gs hcf g hm
      · trivial

/-- Exact specification of `emitConvEntry`: appends `2 * k + 1` valid constant-free gates
computing `∑_{i=0}^k val(uW[i]) * val(vW[k - i])`. -/
theorem emitConvEntry_spec {R : Type*} [CommRing R] {m : Nat}
    (uW vW : List Nat) (k : Nat) (gs : List (ArithGate R m))
    (hval : arithGatesValid 0 gs = true)
    (huW : ∀ j ≤ k, uW.getD j 0 < gs.length)
    (hvW : ∀ j ≤ k, vW.getD j 0 < gs.length) :
    ∃ ext : List (ArithGate R m),
      (emitConvEntry uW vW k gs).1 = gs ++ ext ∧
      ext.length = 2 * k + 1 ∧
      arithGatesValid 0 (emitConvEntry uW vW k gs).1 = true ∧
      (arithGatesConstFree gs → arithGatesConstFree (emitConvEntry uW vW k gs).1) ∧
      (emitConvEntry uW vW k gs).2 < (emitConvEntry uW vW k gs).1.length ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] (emitConvEntry uW vW k gs).1).getD
          (emitConvEntry uW vW k gs).2 0 =
        ∑ i ∈ Finset.range (k + 1),
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (uW.getD i 0) 0 *
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (vW.getD (k - i) 0) 0 := by
  obtain ⟨ext₁, heq₁, hlen₁, hval₁, hcf₁, hpLen₁, hpLt₁, hmap₁⟩ :=
    emitConvEntry_go_spec uW vW k (k + 1) le_rfl gs [] hval huW hvW (fun _ h => nomatch h)
  set res₁ := emitConvEntry.go uW vW k (k + 1) gs []
  have hne : res₁.2 ≠ [] := by intro h; simp [h] at hpLen₁
  obtain ⟨ext₂, heq₂, hlen₂, hval₂, hout₂, hev₂⟩ := emitArithSum_spec res₁.1 res₁.2 hval₁ hpLt₁
  refine ⟨ext₁ ++ ext₂, ?_, by simp [hlen₁, hlen₂ hne, hpLen₁]; omega, hval₂,
    fun hcf => emitArithSum_constFree res₁.1 res₁.2 (hcf₁ hcf), hout₂, ?_⟩
  · change (emitArithSum res₁.1 res₁.2).1 = gs ++ (ext₁ ++ ext₂)
    rw [heq₂, heq₁, List.append_assoc]
  · change (evalArithGates MvPolynomial.C MvPolynomial.X [] (emitArithSum res₁.1 res₁.2).1).getD
        (emitArithSum res₁.1 res₁.2).2 0 = _
    rw [hev₂, hmap₁]
    simp only [List.map_nil, List.nil_append, Nat.sub_self, Nat.zero_add]
    exact list_sum_range_map _ (k + 1)

/-- Emit all `d + 1` truncated-product coefficients `0..d` of `uW` and `vW` using `(d + 1)^2`
valid constant-free gates. -/
def emitTruncMulRow {R : Type*} [Zero R] {m : Nat} (uW vW : List Nat) :
    Nat → List (ArithGate R m) → List (ArithGate R m) × List Nat
  | 0, gs => (gs, [])
  | n + 1, gs =>
    let (gs₁, ws) := emitTruncMulRow uW vW n gs
    let (gs₂, w) := emitConvEntry uW vW n gs₁
    (gs₂, ws ++ [w])

/-- Exact specification of `emitTruncMulRow`: appends `n^2` constant-free valid gates computing
the first `n` Cauchy-convolution entries `0..n-1`. -/
theorem emitTruncMulRow_spec {R : Type*} [CommRing R] {m : Nat}
    (uW vW : List Nat) (n : Nat) (gs : List (ArithGate R m))
    (hval : arithGatesValid 0 gs = true)
    (huW : ∀ j < n, uW.getD j 0 < gs.length)
    (hvW : ∀ j < n, vW.getD j 0 < gs.length) :
    let res := emitTruncMulRow uW vW n gs
    ∃ ext : List (ArithGate R m),
      res.1 = gs ++ ext ∧
      ext.length = n ^ 2 ∧
      arithGatesValid 0 res.1 = true ∧
      (arithGatesConstFree gs → arithGatesConstFree res.1) ∧
      res.2.length = n ∧
      (∀ k < n, res.2.getD k 0 < res.1.length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res.1).getD (res.2.getD k 0) 0 =
          ∑ i ∈ Finset.range (k + 1),
            (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (uW.getD i 0) 0 *
            (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (vW.getD (k - i) 0) 0) := by
  induction n with
  | zero =>
    refine ⟨[], by simp [emitTruncMulRow], by simp, hval, id, rfl, fun _ h => nomatch h⟩
  | succ n ih =>
    obtain ⟨ext₁, heq₁, hlen₁, hval₁, hcf₁, hwLen₁, hinv₁⟩ :=
      ih (fun j hj => huW j (Nat.lt_succ_of_lt hj)) (fun j hj => hvW j (Nat.lt_succ_of_lt hj))
    set res₁ := emitTruncMulRow uW vW n gs
    have huW₁ : ∀ j ≤ n, uW.getD j 0 < res₁.1.length := fun j hj => by
      rw [heq₁, List.length_append]; have := huW j (Nat.lt_succ_of_le hj); omega
    have hvW₁ : ∀ j ≤ n, vW.getD j 0 < res₁.1.length := fun j hj => by
      rw [heq₁, List.length_append]; have := hvW j (Nat.lt_succ_of_le hj); omega
    obtain ⟨ext₂, heq₂, hlen₂, hval₂, hcf₂, hwlt₂, hev₂⟩ :=
      emitConvEntry_spec uW vW n res₁.1 hval₁ huW₁ hvW₁
    set res₂ := emitConvEntry uW vW n res₁.1
    have hpref₁ : ∀ w < gs.length,
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD w 0 =
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0 := fun w hw => by
      rw [heq₁, evalArithGates_append,
        evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hw)]
    refine ⟨ext₁ ++ ext₂, ?_,
      by simp [hlen₁, hlen₂]; ring, hval₂, fun hcf => hcf₂ (hcf₁ hcf),
      by simp [emitTruncMulRow, res₁, hwLen₁], ?_⟩
    · change res₂.1 = gs ++ (ext₁ ++ ext₂)
      rw [heq₂, heq₁, List.append_assoc]
    intro k hk
    by_cases hkn : k < n
    · obtain ⟨hlt, hev⟩ := hinv₁ k hkn
      rw [show (emitTruncMulRow uW vW (n + 1) gs).2 = res₁.2 ++ [res₂.2] from rfl,
        getD_append_left res₁.2 [res₂.2] k 0 (by omega)]
      refine ⟨by rw [show (emitTruncMulRow uW vW (n + 1) gs).1 = res₂.1 from rfl, heq₂,
        List.length_append]; omega, ?_⟩
      change (evalArithGates MvPolynomial.C MvPolynomial.X [] res₂.1).getD (res₁.2.getD k 0) 0 = _
      rw [heq₂, evalArithGates_append,
        evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hlt), hev]
    · have hkeq : k = n := by omega
      subst hkeq
      rw [show (emitTruncMulRow uW vW (k + 1) gs).2 = res₁.2 ++ [res₂.2] from rfl,
        getD_append_right res₁.2 [res₂.2] k 0 (by omega), hwLen₁, Nat.sub_self]
      refine ⟨hwlt₂, ?_⟩
      change (evalArithGates MvPolynomial.C MvPolynomial.X [] res₂.1).getD res₂.2 0 = _
      rw [hev₂]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k + 1 := Finset.mem_range.mp hi
      rw [hpref₁ _ (huW i hik), hpref₁ _ (hvW (k - i) (by omega))]

/-- Emit `d + 1` componentwise addition or subtraction gates between wire lists `uW` and `vW`. -/
def emitBinOpRow {R : Type*} {m : Nat} (mkGate : Nat → Nat → ArithGate R m) (uW vW : List Nat) :
    Nat → List (ArithGate R m) → List (ArithGate R m) × List Nat
  | 0, gs => (gs, [])
  | n + 1, gs =>
    let (gs₁, ws) := emitBinOpRow mkGate uW vW n gs
    (gs₁ ++ [mkGate (uW.getD n 0) (vW.getD n 0)], ws ++ [gs₁.length])

/-- Specification of `emitBinOpRow` for `add` and `sub`. -/
private theorem emitBinOpRow_spec {R : Type*} [CommRing R] {m : Nat}
    (isAdd : Bool) (uW vW : List Nat) (n : Nat) (gs : List (ArithGate R m))
    (hval : arithGatesValid 0 gs = true)
    (huW : ∀ j < n, uW.getD j 0 < gs.length)
    (hvW : ∀ j < n, vW.getD j 0 < gs.length) :
    let mkGate : Nat → Nat → ArithGate R m := if isAdd then ArithGate.add else ArithGate.sub
    let res := emitBinOpRow mkGate uW vW n gs
    ∃ ext : List (ArithGate R m),
      res.1 = gs ++ ext ∧
      ext.length = n ∧
      arithGatesValid 0 res.1 = true ∧
      (arithGatesConstFree gs → arithGatesConstFree res.1) ∧
      res.2.length = n ∧
      (∀ k < n, res.2.getD k 0 < res.1.length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res.1).getD (res.2.getD k 0) 0 =
          if isAdd then
            (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (uW.getD k 0) 0 +
            (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (vW.getD k 0) 0
          else
            (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (uW.getD k 0) 0 -
            (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (vW.getD k 0) 0) := by
  induction n with
  | zero =>
    refine ⟨[], by simp [emitBinOpRow], rfl, hval, id, rfl, fun _ h => nomatch h⟩
  | succ n ih =>
    set mkGate : Nat → Nat → ArithGate R m := if isAdd then ArithGate.add else ArithGate.sub
    obtain ⟨ext₁, heq₁, hlen₁, hval₁, hcf₁, hwLen₁, hinv₁⟩ :=
      ih (fun j hj => huW j (Nat.lt_succ_of_lt hj)) (fun j hj => hvW j (Nat.lt_succ_of_lt hj))
    set res₁ := emitBinOpRow mkGate uW vW n gs
    have hu : uW.getD n 0 < res₁.1.length := by
      rw [heq₁, List.length_append]; have := huW n (Nat.lt_succ_self n); omega
    have hv : vW.getD n 0 < res₁.1.length := by
      rw [heq₁, List.length_append]; have := hvW n (Nat.lt_succ_self n); omega
    have hgVal : (mkGate (uW.getD n 0) (vW.getD n 0)).valid res₁.1.length = true := by
      cases isAdd <;> simp only [mkGate, ArithGate.valid, hu, hv, decide_true, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
    have hgCf : gateIsConstFree (mkGate (uW.getD n 0) (vW.getD n 0)) := by
      cases isAdd <;> trivial
    refine ⟨ext₁ ++ [mkGate (uW.getD n 0) (vW.getD n 0)],
      by simp [emitBinOpRow, res₁, heq₁, List.append_assoc], by simp [hlen₁], ?_, ?_,
      by simp [emitBinOpRow, res₁, hwLen₁], ?_⟩
    · change arithGatesValid 0 (res₁.1 ++ [mkGate (uW.getD n 0) (vW.getD n 0)]) = true
      rw [arithGatesValid_append, hval₁, Bool.true_and]
      simp only [Nat.zero_add, arithGatesValid, hgVal, Bool.and_self]
    · intro hcf g hg
      simp only [emitBinOpRow, List.mem_append, List.mem_singleton] at hg
      rcases hg with hm | rfl
      · exact hcf₁ hcf g hm
      · exact hgCf
    · intro k hk
      by_cases hkn : k < n
      · obtain ⟨hlt, hev⟩ := hinv₁ k hkn
        rw [show (emitBinOpRow mkGate uW vW (n + 1) gs).2 = res₁.2 ++ [res₁.1.length] from rfl,
          getD_append_left res₁.2 [res₁.1.length] k 0 (by omega)]
        refine ⟨by simp only [emitBinOpRow, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hlt, ?_⟩
        change (evalArithGates MvPolynomial.C MvPolynomial.X []
          (res₁.1 ++ [mkGate (uW.getD n 0) (vW.getD n 0)])).getD (res₁.2.getD k 0) 0 = _
        rw [evalArithGates_append_getD_of_lt _ _ _ _ _ hlt, hev]
      · have hkeq : k = n := by omega
        subst hkeq
        rw [show (emitBinOpRow mkGate uW vW (k + 1) gs).2 = res₁.2 ++ [res₁.1.length] from rfl,
          getD_append_right res₁.2 [res₁.1.length] k 0 (by omega), hwLen₁, Nat.sub_self]
        refine ⟨by simp only [emitBinOpRow, List.length_append, List.length_singleton]; exact Nat.lt_succ_self _, ?_⟩
        change (evalArithGates MvPolynomial.C MvPolynomial.X []
          (res₁.1 ++ [mkGate (uW.getD k 0) (vW.getD k 0)])).getD res₁.1.length 0 = _
        rw [evalArithGates_append]
        have hL : (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).length =
            res₁.1.length := by simp [evalArithGates_length]
        simp only [evalArithGates]
        rw [getD_append_right _ _ _ 0 (by omega), hL, Nat.sub_self, List.getD_cons_zero]
        have hpref : ∀ w < gs.length,
            (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD w 0 =
              (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0 := fun w hw => by
          rw [heq₁]; exact evalArithGates_append_getD_of_lt _ _ _ _ _ hw
        cases isAdd
        · simp only [mkGate, Bool.false_eq_true, ↓reduceIte, evalArithGate]
          rw [hpref _ (huW k (Nat.lt_succ_self k)), hpref _ (hvW k (Nat.lt_succ_self k))]
        · simp only [mkGate, ↓reduceIte, evalArithGate]
          rw [hpref _ (huW k (Nat.lt_succ_self k)), hpref _ (hvW k (Nat.lt_succ_self k))]

/-- Emit `d + 1` leaf gates `g0, const 0, ..., const 0` (or at position `1` for `X_last`). -/
def emitLeafRow {R : Type*} [Zero R] {m : Nat} (pos : Nat) (gPos : ArithGate R m) (d : Nat)
    (gs : List (ArithGate R m)) : List (ArithGate R m) × List Nat :=
  let row := (List.range (d + 1)).map fun k => if k = pos then gPos else ArithGate.const 0
  let ws := (List.range (d + 1)).map fun k => gs.length + k
  (gs ++ row, ws)

/-- Specification of `emitLeafRow`: appends `d + 1` valid leaf gates (preserving constant-freeness
when `gPos` is constant-free). -/
private theorem emitLeafRow_spec {R : Type*} [CommRing R] {m : Nat}
    (pos : Nat) (gPos : ArithGate R m) (hgLeaf : ∀ idx, gPos.valid idx = true)
    (hgEv : ∀ acc, evalArithGate MvPolynomial.C MvPolynomial.X acc gPos =
      evalArithGate MvPolynomial.C MvPolynomial.X [] gPos)
    (d : Nat) (gs : List (ArithGate R m))
    (hval : arithGatesValid 0 gs = true) :
    let res := emitLeafRow pos gPos d gs
    ∃ ext : List (ArithGate R m),
      res.1 = gs ++ ext ∧
      ext.length = d + 1 ∧
      arithGatesValid 0 res.1 = true ∧
      (arithGatesConstFree gs → gateIsConstFree gPos → arithGatesConstFree res.1) ∧
      res.2.length = d + 1 ∧
      (∀ k < d + 1, res.2.getD k 0 < res.1.length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res.1).getD (res.2.getD k 0) 0 =
          if k = pos then evalArithGate MvPolynomial.C MvPolynomial.X [] gPos else 0) := by
  let row := (List.range (d + 1)).map fun k => if k = pos then gPos else ArithGate.const 0
  have hrowVal : ∀ (idx : Nat) (l : List (ArithGate R m)),
      (∀ g ∈ l, ∀ j, g.valid j = true) → arithGatesValid idx l = true := by
    intro idx l hl
    induction l generalizing idx with
    | nil => rfl
    | cons a as ih =>
      simp only [arithGatesValid, hl a List.mem_cons_self idx, Bool.true_and]
      exact ih (idx + 1) (fun g hg => hl g (List.mem_cons_of_mem _ hg))
  have hrowEv : ∀ (acc : List (MvPolynomial (Fin m) R)) (l : List (ArithGate R m)),
      (∀ g ∈ l, ∀ a, evalArithGate MvPolynomial.C MvPolynomial.X a g =
        evalArithGate MvPolynomial.C MvPolynomial.X [] g) →
      evalArithGates MvPolynomial.C MvPolynomial.X acc l =
        acc ++ l.map (evalArithGate MvPolynomial.C MvPolynomial.X []) := by
    intro acc l hl
    induction l generalizing acc with
    | nil => simp [evalArithGates]
    | cons a as ih =>
      simp only [evalArithGates, hl a List.mem_cons_self acc, List.map_cons]
      rw [ih (acc ++ [evalArithGate MvPolynomial.C MvPolynomial.X [] a])
        (fun g hg => hl g (List.mem_cons_of_mem _ hg)), List.append_assoc]
      rfl
  refine ⟨row, rfl, by simp [row], ?_, ?_, by simp [emitLeafRow], ?_⟩
  · dsimp only [emitLeafRow]
    rw [arithGatesValid_append, hval, Bool.true_and]
    refine hrowVal _ _ fun g hg j => ?_
    simp only [List.mem_map] at hg
    obtain ⟨k, _, rfl⟩ := hg
    by_cases hk : k = pos
    · simp [hk, hgLeaf]
    · simp [hk, ArithGate.valid]
  · intro hcf hgCf g hg
    simp only [emitLeafRow, List.mem_append, List.mem_map] at hg
    rcases hg with hm | ⟨k, _, rfl⟩
    · exact hcf g hm
    · by_cases hk : k = pos
      · simp [hk, hgCf]
      · simp [hk, gateIsConstFree]
  · intro k hk
    have hgetW : ((List.range (d + 1)).map fun j => gs.length + j).getD k 0 = gs.length + k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
    refine ⟨by simp only [emitLeafRow, List.length_append, List.length_map, List.length_range, hgetW]; omega, ?_⟩
    dsimp only [emitLeafRow]
    rw [hgetW, evalArithGates_append, hrowEv]
    · have hL : (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).length = gs.length := by
        simp [evalArithGates_length]
      rw [getD_append_right _ _ _ 0 (by omega), hL, Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hk]
      by_cases hkp : k = pos <;> simp [hkp, evalArithGate]
    · intro g hg a
      simp only [List.mem_map] at hg
      obtain ⟨j, _, rfl⟩ := hg
      by_cases hj : j = pos
      · simp [hj, hgEv]
      · simp [hj, evalArithGate]

/-- Ring-universal `Lemma 61` compiler: evaluates an `(m + 1)`-variable `ArithCircuit` inside
`(R[x_1, ..., x_m])[x_{m+1}] / (x_{m+1}^{d+1})`, outputting `d + 1` coefficient wires per gate. -/
def compileExtractLastCoeff {R : Type*} [Zero R] [One R] {m : Nat} (d : Nat) :
    List (ArithGate R m) → List (List Nat) → List (ArithGate R (m + 1)) →
      List (ArithGate R m) × List (List Nat)
  | gsOut, table, [] => (gsOut, table)
  | gsOut, table, g :: gs =>
    let (gsNext, rowW) :=
      match g with
      | .const c => emitLeafRow 0 (.const c) d gsOut
      | .var i =>
        Fin.lastCases
          (emitLeafRow 1 (.const 1) d gsOut)
          (fun j => emitLeafRow 0 (.var j) d gsOut) i
      | .add u v => emitBinOpRow ArithGate.add (table.getD u []) (table.getD v []) (d + 1) gsOut
      | .sub u v => emitBinOpRow ArithGate.sub (table.getD u []) (table.getD v []) (d + 1) gsOut
      | .mul u v => emitTruncMulRow (table.getD u []) (table.getD v []) (d + 1) gsOut
    compileExtractLastCoeff d gsNext (table ++ [rowW]) gs

/-- Specification of `compileExtractLastCoeff`: ring-universal exact `x_n`-coefficient extraction
modulo `x_n^{d+1}` in `≤ (d + 1)^2 * gs.length` gates with zero new constants. -/
private theorem compileExtractLastCoeff_spec {R : Type*} [CommRing R] {m : Nat} (d : Nat)
    (origVals : List (MvPolynomial (Fin (m + 1)) R))
    (gsOut : List (ArithGate R m)) (table : List (List Nat))
    (gs : List (ArithGate R (m + 1)))
    (htabLen : table.length = origVals.length)
    (hvalOut : arithGatesValid 0 gsOut = true)
    (hinv : ∀ u < origVals.length, ∀ k < d + 1,
      (table.getD u []).getD k 0 < gsOut.length ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD
          ((table.getD u []).getD k 0) 0 =
        (finLastEquiv R m (origVals.getD u 0)).coeff k)
    (hgsVal : arithGatesValid origVals.length gs = true) :
    let res := compileExtractLastCoeff d gsOut table gs
    let finalVals := evalArithGates MvPolynomial.C MvPolynomial.X origVals gs
    ∃ ext : List (ArithGate R m),
      res.1 = gsOut ++ ext ∧
      ext.length ≤ (d + 1) ^ 2 * gs.length ∧
      arithGatesValid 0 res.1 = true ∧
      (arithGatesConstFree gsOut → arithGatesConstFree gs → arithGatesConstFree res.1) ∧
      res.2.length = finalVals.length ∧
      (∀ u < finalVals.length, ∀ k < d + 1,
        (res.2.getD u []).getD k 0 < res.1.length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res.1).getD
            ((res.2.getD u []).getD k 0) 0 =
          (finLastEquiv R m (finalVals.getD u 0)).coeff k) := by
  induction gs generalizing origVals gsOut table with
  | nil =>
    refine ⟨[], by simp [compileExtractLastCoeff], by simp, hvalOut, fun h _ => h, htabLen, hinv⟩
  | cons g gs ih =>
    simp only [arithGatesValid, Bool.and_eq_true] at hgsVal
    set p := evalArithGate MvPolynomial.C MvPolynomial.X origVals g
    have hstep : ∃ (gsNext : List (ArithGate R m)) (rowW : List Nat) (ext0 : List (ArithGate R m)),
        compileExtractLastCoeff d gsOut table (g :: gs) =
          compileExtractLastCoeff d gsNext (table ++ [rowW]) gs ∧
        gsNext = gsOut ++ ext0 ∧
        ext0.length ≤ (d + 1) ^ 2 ∧
        arithGatesValid 0 gsNext = true ∧
        (arithGatesConstFree gsOut → gateIsConstFree g → arithGatesConstFree gsNext) ∧
        (∀ k < d + 1, rowW.getD k 0 < gsNext.length ∧
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gsNext).getD (rowW.getD k 0) 0 =
            (finLastEquiv R m p).coeff k) := by
      have hd1sq : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
      cases g with
      | const c =>
        obtain ⟨ext0, heq0, hlen0, hval0, hcf0, _, hinv0⟩ :=
          emitLeafRow_spec 0 (.const c) (fun _ => rfl) (fun _ => rfl) d gsOut hvalOut
        refine ⟨(emitLeafRow 0 (.const c) d gsOut).1, (emitLeafRow 0 (.const c) d gsOut).2, ext0,
          rfl, heq0, by omega, hval0, fun h1 h2 => hcf0 h1 h2, fun k hk => ?_⟩
        obtain ⟨hlt, hev⟩ := hinv0 k hk
        refine ⟨hlt, ?_⟩
        rw [hev]
        simp only [p, evalArithGate, finLastEquiv_C, Polynomial.coeff_C]
      | var i =>
        dsimp only [p]
        refine Fin.lastCases ?_ ?_ i
        · obtain ⟨ext0, heq0, hlen0, hval0, hcf0, _, hinv0⟩ :=
            emitLeafRow_spec 1 (.const (1 : R)) (fun _ => rfl) (fun _ => rfl) d gsOut hvalOut
          refine ⟨(emitLeafRow 1 (.const 1) d gsOut).1, (emitLeafRow 1 (.const 1) d gsOut).2, ext0,
            by simp [compileExtractLastCoeff], heq0, by omega, hval0,
            fun h1 _ => hcf0 h1 (Or.inr (Or.inr rfl)), fun k hk => ?_⟩
          obtain ⟨hlt, hev⟩ := hinv0 k hk
          refine ⟨hlt, ?_⟩
          rw [hev]
          simp only [evalArithGate, map_one, finLastEquiv_X_last, Polynomial.coeff_X]
          rcases eq_or_ne k 1 with rfl | h1
          · simp
          · simp [h1, Ne.symm h1]
        · intro j
          obtain ⟨ext0, heq0, hlen0, hval0, hcf0, _, hinv0⟩ :=
            emitLeafRow_spec 0 (.var j) (fun _ => rfl) (fun _ => rfl) d gsOut hvalOut
          refine ⟨(emitLeafRow 0 (.var j) d gsOut).1, (emitLeafRow 0 (.var j) d gsOut).2, ext0,
            by simp [compileExtractLastCoeff], heq0, by omega, hval0,
            fun h1 _ => hcf0 h1 trivial, fun k hk => ?_⟩
          obtain ⟨hlt, hev⟩ := hinv0 k hk
          refine ⟨hlt, ?_⟩
          rw [hev]
          simp only [evalArithGate, finLastEquiv_X_castSucc, Polynomial.coeff_C]
      | add u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgsVal
        obtain ⟨ext0, heq0, hlen0, hval0, hcf0, _, hinv0⟩ :=
          emitBinOpRow_spec true (table.getD u []) (table.getD v []) (d + 1) gsOut hvalOut
            (fun k hk => (hinv u hgsVal.1.1 k hk).1) (fun k hk => (hinv v hgsVal.1.2 k hk).1)
        refine ⟨(emitBinOpRow ArithGate.add (table.getD u []) (table.getD v []) (d + 1) gsOut).1,
          (emitBinOpRow ArithGate.add (table.getD u []) (table.getD v []) (d + 1) gsOut).2, ext0,
          rfl, heq0, by omega, hval0, fun h1 _ => hcf0 h1, fun k hk => ?_⟩
        obtain ⟨hlt, hev⟩ := hinv0 k hk
        simp only [↓reduceIte] at hlt hev
        refine ⟨hlt, ?_⟩
        rw [hev]
        simp only [(hinv u hgsVal.1.1 k hk).2, (hinv v hgsVal.1.2 k hk).2,
          p, evalArithGate, map_add, Polynomial.coeff_add]
      | sub u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgsVal
        obtain ⟨ext0, heq0, hlen0, hval0, hcf0, _, hinv0⟩ :=
          emitBinOpRow_spec false (table.getD u []) (table.getD v []) (d + 1) gsOut hvalOut
            (fun k hk => (hinv u hgsVal.1.1 k hk).1) (fun k hk => (hinv v hgsVal.1.2 k hk).1)
        refine ⟨(emitBinOpRow ArithGate.sub (table.getD u []) (table.getD v []) (d + 1) gsOut).1,
          (emitBinOpRow ArithGate.sub (table.getD u []) (table.getD v []) (d + 1) gsOut).2, ext0,
          rfl, heq0, by omega, hval0, fun h1 _ => hcf0 h1, fun k hk => ?_⟩
        obtain ⟨hlt, hev⟩ := hinv0 k hk
        simp only [Bool.false_eq_true, ↓reduceIte] at hlt hev
        refine ⟨hlt, ?_⟩
        rw [hev]
        simp only [(hinv u hgsVal.1.1 k hk).2,
          (hinv v hgsVal.1.2 k hk).2, p, evalArithGate, map_sub, Polynomial.coeff_sub]
      | mul u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgsVal
        obtain ⟨ext0, heq0, hlen0, hval0, hcf0, _, hinv0⟩ :=
          emitTruncMulRow_spec (table.getD u []) (table.getD v []) (d + 1) gsOut hvalOut
            (fun k hk => (hinv u hgsVal.1.1 k hk).1) (fun k hk => (hinv v hgsVal.1.2 k hk).1)
        refine ⟨(emitTruncMulRow (table.getD u []) (table.getD v []) (d + 1) gsOut).1,
          (emitTruncMulRow (table.getD u []) (table.getD v []) (d + 1) gsOut).2, ext0,
          rfl, heq0, by omega, hval0, fun h1 _ => hcf0 h1, fun k hk => ?_⟩
        obtain ⟨hlt, hev⟩ := hinv0 k hk
        refine ⟨hlt, ?_⟩
        rw [hev]
        simp only [p, evalArithGate, map_mul, Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i < d + 1 := by have := Finset.mem_range.mp hi; omega
        rw [(hinv u hgsVal.1.1 i hik).2, (hinv v hgsVal.1.2 (k - i) (by omega)).2]
    obtain ⟨gsNext, rowW, ext0, hrec, hgsNextEq, hext0Len, hvalNext, hcfNext, hrowInv⟩ := hstep
    have hprefNext : ∀ w < gsOut.length,
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gsNext).getD w 0 =
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD w 0 := fun w hw => by
      rw [hgsNextEq, evalArithGates_append,
        evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hw)]
    have hinvNext : ∀ u < (origVals ++ [p]).length, ∀ k < d + 1,
        ((table ++ [rowW]).getD u []).getD k 0 < gsNext.length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gsNext).getD
            (((table ++ [rowW]).getD u []).getD k 0) 0 =
          (finLastEquiv R m ((origVals ++ [p]).getD u 0)).coeff k := by
      intro u hu k hk
      simp only [List.length_append, List.length_singleton] at hu
      by_cases hlt : u < origVals.length
      · obtain ⟨hwlt, hev⟩ := hinv u hlt k hk
        rw [getD_append_left table [rowW] u [] (by omega),
          getD_append_left origVals [p] u 0 hlt]
        exact ⟨by rw [hgsNextEq, List.length_append]; omega, by rw [hprefNext _ hwlt, hev]⟩
      · have hueq : u = origVals.length := by omega
        subst hueq
        rw [getD_append_right table [rowW] _ [] (by omega), htabLen, Nat.sub_self,
          getD_append_right origVals [p] _ 0 le_rfl, Nat.sub_self]
        exact hrowInv k hk
    obtain ⟨extRest, heqRest, hlenRest, hvalRest, hcfRest, htabRest, hinvRest⟩ :=
      ih (origVals ++ [p]) gsNext (table ++ [rowW]) (by simp [htabLen]) hvalNext
        hinvNext (by simpa [List.length_append] using hgsVal.2)
    refine ⟨ext0 ++ extRest, by rw [hrec, heqRest, hgsNextEq, List.append_assoc],
      ?_, by simpa [hrec] using hvalRest, ?_,
      by simpa [hrec, evalArithGates, p] using htabRest,
      by simpa [hrec, evalArithGates, p] using hinvRest⟩
    · simp only [List.length_append, List.length_cons]
      have : (d + 1) ^ 2 * (gs.length + 1) = (d + 1) ^ 2 + (d + 1) ^ 2 * gs.length := by ring
      omega
    · intro hcfO hcfAll
      rw [hrec]
      exact hcfRest (hcfNext hcfO (hcfAll g List.mem_cons_self))
        (fun x hx => hcfAll x (List.mem_cons_of_mem _ hx))

/-- **Ring-Universal `Lemma 61` (`djps21_lemma61_ring_universal_coeff_extraction`):**
Over **every** commutative ring `R` (including `ℤ`, `𝔽_2`, and `RatFunc F`), given any well-formed
`C : ArithCircuit R (m + 1)` of size `s` and degree bound `d`, there is a multi-output gate list
`gs : List (ArithGate R m)` of length `≤ (d + 1)^2 * s` with output wires `outs : List Nat`
computing `(finLastEquiv R m C.toMvPoly).coeff k` for every `k ≤ d`, with **zero new constants**
(if `circuitIsConstFree C`, then `arithGatesConstFree gs`) and valid even when intermediate gates
of `C` have arbitrarily high `x_n`-degree. -/
theorem djps21_lemma61_ring_universal_coeff_extraction {R : Type*} [CommRing R] {m : Nat}
    (C : ArithCircuit R (m + 1)) (d : Nat) (hWF : C.WellFormed = true) :
    let res := compileExtractLastCoeff d [] [] C.gates
    let outs := res.2.getD C.out []
    res.1.length ≤ (d + 1) ^ 2 * C.size ∧
    arithGatesValid 0 res.1 = true ∧
    (circuitIsConstFree C → arithGatesConstFree res.1) ∧
    (∀ k < d + 1, outs.getD k 0 < res.1.length ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] res.1).getD (outs.getD k 0) 0 =
        (finLastEquiv R m C.toMvPoly).coeff k) := by
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  obtain ⟨ext, heq, hlen, hval, hcf, _, hinv⟩ :=
    compileExtractLastCoeff_spec (R := R) d [] [] [] C.gates rfl rfl (fun _ h => nomatch h) hWF.1
  refine ⟨by simpa [ArithCircuit.size, heq] using hlen, hval,
    fun hC => hcf (fun _ h => nomatch h) hC, fun k hk => ?_⟩
  have hOut : C.out < (evalArithGates MvPolynomial.C MvPolynomial.X [] C.gates).length := by
    simpa [evalArithGates_length] using hWF.2
  exact hinv C.out hOut k hk

/-! ## Section 4: Schoolbook Monic Division Circuit (`Lemma 16` / `Lemma 70`) -/

/-- Univariate polynomial assembled from a coefficient list `cs : List A`. -/
noncomputable def polyOfList {A : Type*} [Semiring A] (cs : List A) : Polynomial A :=
  ∑ i ∈ Finset.range cs.length, Polynomial.C (cs.getD i 0) * Polynomial.X ^ i

/-- Coefficient extraction formula for `polyOfList`. -/
theorem polyOfList_coeff {A : Type*} [Semiring A] (cs : List A) (k : Nat) :
    (polyOfList cs).coeff k = if k < cs.length then cs.getD k 0 else 0 := by
  unfold polyOfList
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < cs.length
  · rw [ite_of_true hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm; exact absurd (Finset.mem_range.mpr hk) hm
  · rw [ite_of_false hk]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : k ≠ b := by have := Finset.mem_range.mp hb; omega
    simp [hne]

/-- `polyOfList cs` has degree strictly below `cs.length` whenever `0 < cs.length`. -/
theorem polyOfList_degree_lt {A : Type*} [Semiring A] (cs : List A) (_hpos : 0 < cs.length) :
    (polyOfList cs).degree < (cs.length : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [polyOfList_coeff, ite_of_false (by omega)]

/-- Appending one top coefficient `a` to `cs` adds `C a * X ^ cs.length`. -/
theorem polyOfList_append_singleton {A : Type*} [Semiring A] (cs : List A) (a : A) :
    polyOfList (cs ++ [a]) = polyOfList cs + Polynomial.C a * Polynomial.X ^ cs.length := by
  ext k
  rw [Polynomial.coeff_add, polyOfList_coeff, polyOfList_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  simp only [List.length_append, List.length_singleton]
  by_cases hlt : k < cs.length
  · have hne : k ≠ cs.length := by omega
    rw [ite_of_true (by omega), ite_of_true hlt, ite_of_false hne, mul_zero, add_zero,
      getD_append_left cs [a] k 0 hlt]
  · by_cases heq : k = cs.length
    · subst heq
      rw [ite_of_true (by omega), ite_of_false (by omega), ite_of_true rfl, mul_one, zero_add,
        getD_append_right cs [a] cs.length 0 le_rfl, Nat.sub_self]; rfl
    · rw [ite_of_false (by omega), ite_of_false hlt, ite_of_false heq, mul_zero, add_zero]

/-- Single schoolbook division subtraction loop updating `j ∈ 0..len-1` by `g[steps+j] - h[j]*top`. -/
def emitSchoolbookStepLoop {R : Type*} {n : Nat} (hW gW : List Nat) (steps topW : Nat) :
    Nat → List (ArithGate R n) → List (ArithGate R n) × List Nat
  | 0, gs => (gs, [])
  | j + 1, gs =>
    let (gs₁, ws) := emitSchoolbookStepLoop hW gW steps topW j gs
    let prodW := gs₁.length
    let subW := gs₁.length + 1
    (gs₁ ++ [.mul (hW.getD j 0) topW, .sub (gW.getD (steps + j) 0) prodW], ws ++ [subW])

/-- Specification of `emitSchoolbookStepLoop`: appends `2 * len` constant-free gates. -/
private theorem emitSchoolbookStepLoop_spec {R : Type*} [CommRing R] {n : Nat}
    (hW gW : List Nat) (steps topW len : Nat) (gs : List (ArithGate R n))
    (hval : arithGatesValid 0 gs = true)
    (htop : topW < gs.length)
    (hhW : ∀ j < len, hW.getD j 0 < gs.length)
    (hgW : ∀ j < len, gW.getD (steps + j) 0 < gs.length) :
    let res := emitSchoolbookStepLoop hW gW steps topW len gs
    ∃ ext : List (ArithGate R n),
      res.1 = gs ++ ext ∧
      ext.length = 2 * len ∧
      arithGatesValid 0 res.1 = true ∧
      (arithGatesConstFree gs → arithGatesConstFree res.1) ∧
      res.2.length = len ∧
      (∀ j < len, res.2.getD j 0 < res.1.length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res.1).getD (res.2.getD j 0) 0 =
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (gW.getD (steps + j) 0) 0 -
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (hW.getD j 0) 0 *
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD topW 0) := by
  induction len with
  | zero =>
    refine ⟨[], by simp [emitSchoolbookStepLoop], by simp, hval, id, rfl, fun _ h => nomatch h⟩
  | succ j ih =>
    obtain ⟨ext₁, heq₁, hlen₁, hval₁, hcf₁, hwLen₁, hinv₁⟩ :=
      ih (fun t ht => hhW t (Nat.lt_succ_of_lt ht)) (fun t ht => hgW t (Nat.lt_succ_of_lt ht))
    set res₁ := emitSchoolbookStepLoop hW gW steps topW j gs
    set L := res₁.1.length
    have hgsLe : gs.length ≤ L := by rw [show L = res₁.1.length from rfl, heq₁, List.length_append]; omega
    have hhlt : hW.getD j 0 < L := lt_of_lt_of_le (hhW j (Nat.lt_succ_self j)) hgsLe
    have hglt : gW.getD (steps + j) 0 < L := lt_of_lt_of_le (hgW j (Nat.lt_succ_self j)) hgsLe
    have htoplt : topW < L := lt_of_lt_of_le htop hgsLe
    have hpref : ∀ w < gs.length,
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD w 0 =
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0 := fun w hw => by
      rw [heq₁, evalArithGates_append,
        evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hw)]
    set tail : List (ArithGate R n) := [.mul (hW.getD j 0) topW, .sub (gW.getD (steps + j) 0) L]
    refine ⟨ext₁ ++ tail, by change res₁.1 ++ tail = _; rw [heq₁, List.append_assoc],
      by simp [tail, hlen₁]; omega, ?_, ?_, by simp [emitSchoolbookStepLoop, res₁, hwLen₁], ?_⟩
    · change arithGatesValid 0 (res₁.1 ++ tail) = true
      rw [arithGatesValid_append, hval₁, Bool.true_and]
      simp only [tail, arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
    · intro hcf g hg
      simp only [emitSchoolbookStepLoop, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      rcases hg with hm | rfl | rfl
      · exact hcf₁ hcf g hm
      all_goals trivial
    · intro t ht
      by_cases htj : t < j
      · obtain ⟨hlt, hev⟩ := hinv₁ t htj
        rw [show (emitSchoolbookStepLoop hW gW steps topW (j + 1) gs).2 = res₁.2 ++ [L + 1] from rfl,
          getD_append_left res₁.2 [L + 1] t 0 (by omega)]
        refine ⟨by change res₁.2.getD t 0 < (res₁.1 ++ tail).length
                   simp only [tail, List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
        change (evalArithGates MvPolynomial.C MvPolynomial.X [] (res₁.1 ++ tail)).getD
          (res₁.2.getD t 0) 0 = _
        rw [evalArithGates_append,
          evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hlt), hev]
      · have hteq : t = j := by omega
        subst hteq
        rw [show (emitSchoolbookStepLoop hW gW steps topW (t + 1) gs).2 = res₁.2 ++ [L + 1] from rfl,
          getD_append_right res₁.2 [L + 1] t 0 (by omega), hwLen₁, Nat.sub_self]
        refine ⟨by change L + 1 < (res₁.1 ++ tail).length; simp [tail, L], ?_⟩
        change (evalArithGates MvPolynomial.C MvPolynomial.X [] (res₁.1 ++ tail)).getD (L + 1) 0 = _
        rw [evalArithGates_append]
        set vals₁ := evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1
        have hL1 : vals₁.length = L := by simp [vals₁, L, evalArithGates_length]
        simp only [tail, evalArithGates, evalArithGate, List.append_assoc]
        have hget1 : (vals₁ ++ [vals₁.getD (hW.getD t 0) 0 * vals₁.getD topW 0]).getD
            (gW.getD (steps + t) 0) 0 = vals₁.getD (gW.getD (steps + t) 0) 0 :=
          getD_append_left vals₁ _ _ 0 (by omega)
        have hget2 : (vals₁ ++ [vals₁.getD (hW.getD t 0) 0 * vals₁.getD topW 0]).getD L 0 =
            vals₁.getD (hW.getD t 0) 0 * vals₁.getD topW 0 := by
          rw [getD_append_right vals₁ _ _ 0 (by omega), hL1, Nat.sub_self]; rfl
        rw [hget1, hget2, getD_append_right vals₁ _ (L + 1) 0 (by omega), hL1,
          show L + 1 - L = 1 by omega]
        change vals₁.getD (gW.getD (steps + t) 0) 0 -
          vals₁.getD (hW.getD t 0) 0 * vals₁.getD topW 0 = _
        rw [hpref _ (hgW t (Nat.lt_succ_self t)), hpref _ (hhW t (Nat.lt_succ_self t)),
          hpref _ htop]

/-- Schoolbook monic division circuit `C_{d1, d2}` (`DJPS '21 Lemma 16 / Lemma 70`): given wires
`hW` (length `d2`) for the lower coefficients of monic `h = T^{d2} + ∑_{j < d2} h_j T^j` and wires
`gW` (length `d2 + steps`) for `g`, emits `2 * d2 * steps` constant-free gates returning
`(gsFinal, remW, quotW)` of lengths `d2` and `steps`. -/
def emitSchoolbookDiv {R : Type*} {n : Nat} (hW : List Nat) (d2 : Nat) :
    Nat → List Nat → List (ArithGate R n) → List (ArithGate R n) × List Nat × List Nat
  | 0, gW, gs => (gs, gW, [])
  | steps + 1, gW, gs =>
    let topW := gW.getD (d2 + steps) 0
    let (gs₁, updW) := emitSchoolbookStepLoop hW gW steps topW d2 gs
    let gW' := gW.take steps ++ updW
    let (gs₂, remW, quotLow) := emitSchoolbookDiv hW d2 steps gW' gs₁
    (gs₂, remW, quotLow ++ [topW])

/-- **DJPS '21 Lemma 16 / Lemma 70 (Ring-Universal Constant-Free Schoolbook Division Circuit):**
Over every commutative ring `R`, given valid wires `hW` (length `d2 ≥ 1`) for the lower
coefficients of monic `h = X^{d2} + poly(hW)` and `gW` (length `d2 + steps`) for `g`,
`emitSchoolbookDiv` appends `2 * d2 * steps` constant-free valid gates computing the exact
monic quotient `g /ₘ h` and remainder `g %ₘ h`. -/
theorem djps21_lemma16_lemma70_schoolbook_div {R : Type*} [CommRing R] [Nontrivial R] {n : Nat}
    (hW : List Nat) (d2 steps : Nat) (hd2 : 0 < d2)
    (gW : List Nat) (gs : List (ArithGate R n))
    (hval : arithGatesValid 0 gs = true)
    (hhLen : hW.length = d2) (hgLen : gW.length = d2 + steps)
    (hhW : ∀ j < d2, hW.getD j 0 < gs.length)
    (hgW : ∀ j < d2 + steps, gW.getD j 0 < gs.length) :
    let res := emitSchoolbookDiv hW d2 steps gW gs
    let evalGs (l : List (ArithGate R n)) (ws : List Nat) :
        Polynomial (MvPolynomial (Fin n) R) :=
      polyOfList (ws.map fun w => (evalArithGates MvPolynomial.C MvPolynomial.X [] l).getD w 0)
    let hPoly : Polynomial (MvPolynomial (Fin n) R) := Polynomial.X ^ d2 + evalGs gs hW
    ∃ ext : List (ArithGate R n),
      res.1 = gs ++ ext ∧
      ext.length = 2 * d2 * steps ∧
      arithGatesValid 0 res.1 = true ∧
      (arithGatesConstFree gs → arithGatesConstFree res.1) ∧
      res.2.1.length = d2 ∧
      res.2.2.length = steps ∧
      (∀ j < d2, res.2.1.getD j 0 < res.1.length) ∧
      (∀ j < steps, res.2.2.getD j 0 < res.1.length) ∧
      hPoly.Monic ∧
      hPoly.natDegree = d2 ∧
      evalGs res.1 res.2.2 = evalGs gs gW /ₘ hPoly ∧
      evalGs res.1 res.2.1 = evalGs gs gW %ₘ hPoly := by
  have hMonicDeg : ∀ (l : List (ArithGate R n)),
      let p : Polynomial (MvPolynomial (Fin n) R) :=
        Polynomial.X ^ d2 +
          polyOfList (hW.map fun w => (evalArithGates MvPolynomial.C MvPolynomial.X [] l).getD w 0)
      p.Monic ∧ p.natDegree = d2 := by
    intro l
    set cs := hW.map fun w => (evalArithGates MvPolynomial.C MvPolynomial.X [] l).getD w 0
    have hcsLen : cs.length = d2 := by simp [cs, hhLen]
    have hlowDeg : (polyOfList cs).degree <
        (Polynomial.X ^ d2 : Polynomial (MvPolynomial (Fin n) R)).degree := by
      rw [Polynomial.degree_X_pow]
      have hlt := polyOfList_degree_lt cs (by rw [hcsLen]; exact hd2)
      rwa [hcsLen] at hlt
    have hmon : (Polynomial.X ^ d2 + polyOfList cs).Monic := by
      rw [add_comm]; exact (Polynomial.monic_X_pow d2).add_of_right hlowDeg
    have hnd : (Polynomial.X ^ d2 + polyOfList cs).natDegree = d2 := by
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlowDeg, Polynomial.natDegree_X_pow]
    exact ⟨hmon, hnd⟩
  induction steps generalizing gW gs with
  | zero =>
    obtain ⟨hmon, hnd⟩ := hMonicDeg gs
    set gcs := gW.map fun w => (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0
    set gPoly := polyOfList gcs
    set hPoly := Polynomial.X ^ d2 +
      polyOfList (hW.map fun w => (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0)
    have hgDeg : gPoly.degree < hPoly.degree := by
      have hglen : gcs.length = d2 := by simp [gcs, hgLen]
      rw [monic_degree_eq_natDegree hmon, hnd]
      have hlt := polyOfList_degree_lt gcs (by rw [hglen]; exact hd2)
      rwa [hglen] at hlt
    have hdm := @Polynomial.div_modByMonic_unique _ _ gPoly hPoly 0 gPoly hmon ⟨by simp, hgDeg⟩
    refine ⟨[], by simp [emitSchoolbookDiv], by simp, hval, id,
      by simp [emitSchoolbookDiv, hgLen], rfl,
      fun j hj => hgW j (by omega), (fun _ h => nomatch h), hmon, hnd, ?_, ?_⟩
    · simp only [emitSchoolbookDiv, List.map_nil, polyOfList, List.length_nil, Finset.range_zero,
        Finset.sum_empty]
      exact hdm.1.symm
    · exact hdm.2.symm
  | succ steps ih =>
    set topW := gW.getD (d2 + steps) 0
    have htop : topW < gs.length := hgW (d2 + steps) (by omega)
    obtain ⟨ext₁, heq₁, hlen₁, hval₁, hcf₁, hupdLen, hupdInv⟩ :=
      emitSchoolbookStepLoop_spec hW gW steps topW d2 gs hval htop hhW
        (fun j hj => hgW (steps + j) (by omega))
    set res₁ := emitSchoolbookStepLoop hW gW steps topW d2 gs
    set gW' := gW.take steps ++ res₁.2
    have hgW'Len : gW'.length = d2 + steps := by
      simp only [gW', List.length_append, List.length_take, hgLen, hupdLen]; omega
    have hgW'Lt : ∀ j < d2 + steps, gW'.getD j 0 < res₁.1.length := by
      intro j hj
      by_cases hjs : j < steps
      · rw [show gW' = gW.take steps ++ res₁.2 from rfl,
          getD_append_left (gW.take steps) res₁.2 j 0 (by simp [hgLen]; omega),
          List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hjs, ← List.getD_eq_getElem?_getD,
          heq₁, List.length_append]
        have := hgW j (by omega); omega
      · rw [show gW' = gW.take steps ++ res₁.2 from rfl,
          getD_append_right (gW.take steps) res₁.2 j 0 (by simp [hgLen]; omega),
          show (gW.take steps).length = steps by simp [hgLen]; omega]
        exact (hupdInv (j - steps) (by omega)).1
    have hhW₁ : ∀ j < d2, hW.getD j 0 < res₁.1.length := fun j hj => by
      rw [heq₁, List.length_append]; have := hhW j hj; omega
    obtain ⟨ext₂, heq₂, hlen₂, hval₂, hcf₂, hrLen₂, hqLen₂, hrLt₂, hqLt₂, hmon₁, hnd₁,
      hqEq₂, hrEq₂⟩ := ih gW' res₁.1 hval₁ hgW'Len hhW₁ hgW'Lt
    set res₂ := emitSchoolbookDiv hW d2 steps gW' res₁.1
    have hpref₁ : ∀ w < gs.length,
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD w 0 =
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0 := fun w hw => by
      rw [heq₁]; exact evalArithGates_append_getD_of_lt _ _ _ _ _ hw
    have hpref₂ : ∀ w < res₁.1.length,
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res₂.1).getD w 0 =
          (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD w 0 := fun w hw => by
      rw [heq₂]; exact evalArithGates_append_getD_of_lt _ _ _ _ _ hw
    have hhPolyEq : polyOfList (hW.map fun w =>
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD w 0) =
        polyOfList (hW.map fun w =>
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0) := by
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj _
      simp only [List.getElem_map]
      have hj' : j < d2 := by simpa [hhLen] using hj
      have hw : hW[j]'(by omega) = hW.getD j 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hw, hpref₁ _ (hhW j hj')]
    set evalGs := fun (l : List (ArithGate R n)) (ws : List Nat) =>
      polyOfList (ws.map fun w => (evalArithGates MvPolynomial.C MvPolynomial.X [] l).getD w 0)
    set hPoly := Polynomial.X ^ d2 + evalGs gs hW
    have hstepPoly : evalGs gs gW = evalGs res₁.1 gW' +
        hPoly * (Polynomial.C ((evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD topW 0) *
          Polynomial.X ^ steps) := by
      ext k
      rw [Polynomial.coeff_add, polyOfList_coeff, polyOfList_coeff]
      simp only [List.length_map, hgLen, hgW'Len]
      have hmulCoeff : (hPoly *
          (Polynomial.C ((evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD topW 0) *
            Polynomial.X ^ steps)).coeff k =
          if k < steps then 0
          else if k < d2 + steps then
            (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (hW.getD (k - steps) 0) 0 *
              (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD topW 0
          else if k = d2 + steps then
            (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD topW 0
          else 0 := by
        rw [show hPoly * (Polynomial.C ((evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD topW 0) *
            Polynomial.X ^ steps) =
            (hPoly * Polynomial.C ((evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD topW 0)) *
              Polynomial.X ^ steps by ring,
          Polynomial.coeff_mul_X_pow']
        by_cases hks : k < steps
        · rw [ite_of_false (by omega), ite_of_true hks]
        · rw [ite_of_true (by omega), ite_of_false hks, Polynomial.coeff_mul_C]
          simp only [hPoly, evalGs, Polynomial.coeff_add, Polynomial.coeff_X_pow, polyOfList_coeff,
            List.length_map, hhLen]
          by_cases hkds : k < d2 + steps
          · rw [ite_of_true hkds, ite_of_false (by omega), ite_of_true (by omega), zero_add,
              list_map_getD_lt _ hW (k - steps) 0 0 (by omega)]
          · rw [ite_of_false hkds]
            by_cases hkeq : k = d2 + steps
            · subst hkeq
              rw [ite_of_true rfl, Nat.add_sub_cancel, ite_of_true rfl, ite_of_false (by omega),
                add_zero, one_mul]
            · rw [ite_of_false hkeq, ite_of_false (by omega), ite_of_false (by omega),
                add_zero, zero_mul]
      rw [hmulCoeff]
      have hgetMap : ∀ (l : List (ArithGate R n)) (ws : List Nat) (idx : Nat), idx < ws.length →
          (ws.map fun w => (evalArithGates MvPolynomial.C MvPolynomial.X [] l).getD w 0).getD idx 0 =
            (evalArithGates MvPolynomial.C MvPolynomial.X [] l).getD (ws.getD idx 0) 0 :=
        fun l ws idx hidx => list_map_getD_lt _ ws idx 0 0 hidx
      by_cases hks : k < steps
      · rw [ite_of_true (by omega), ite_of_true (by omega), ite_of_true hks, add_zero,
          hgetMap gs gW k (by omega), hgetMap res₁.1 gW' k (by omega)]
        have hg'k : gW'.getD k 0 = gW.getD k 0 := by
          rw [show gW' = gW.take steps ++ res₁.2 from rfl,
            getD_append_left (gW.take steps) res₁.2 k 0 (by simp [hgLen]; omega),
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hks]
        rw [hg'k, hpref₁ _ (hgW k (by omega))]
      · by_cases hkds : k < d2 + steps
        · rw [ite_of_true (by omega), ite_of_true hkds, ite_of_false hks, ite_of_true hkds,
            hgetMap gs gW k (by omega), hgetMap res₁.1 gW' k (by omega)]
          have hg'k : gW'.getD k 0 = res₁.2.getD (k - steps) 0 := by
            rw [show gW' = gW.take steps ++ res₁.2 from rfl,
              getD_append_right (gW.take steps) res₁.2 k 0 (by simp [hgLen]; omega),
              show (gW.take steps).length = steps by simp [hgLen]; omega]
          rw [hg'k, (hupdInv (k - steps) (by omega)).2, show steps + (k - steps) = k by omega]; ring
        · by_cases hkeq : k = d2 + steps
          · subst hkeq
            rw [ite_of_true (by omega), ite_of_false (by omega), ite_of_false (by omega),
              ite_of_false (by omega), ite_of_true rfl, zero_add, hgetMap gs gW (d2 + steps) (by omega)]
          · rw [ite_of_false (by omega), ite_of_false (by omega), ite_of_false (by omega),
              ite_of_false (by omega), ite_of_false hkeq, add_zero]
    have hhPolyEq' : hPoly = Polynomial.X ^ d2 + evalGs res₁.1 hW := by
      change Polynomial.X ^ d2 + polyOfList _ = Polynomial.X ^ d2 + polyOfList _
      rw [← hhPolyEq]
    have hmon0 : hPoly.Monic := by rw [hhPolyEq']; exact hmon₁
    have hnd0 : hPoly.natDegree = d2 := by rw [hhPolyEq']; exact hnd₁
    have hq2Eq : evalGs res₂.1 (res₂.2.2 ++ [topW]) =
        evalGs res₂.1 res₂.2.2 +
          Polynomial.C ((evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD topW 0) *
            Polynomial.X ^ steps := by
      simp only [evalGs, List.map_append, List.map_singleton]
      rw [polyOfList_append_singleton, List.length_map, hqLen₂,
        hpref₂ _ (by rw [heq₁, List.length_append]; omega), hpref₁ _ htop]
    have hdecomp : evalGs res₂.1 res₂.2.1 + hPoly * evalGs res₂.1 (res₂.2.2 ++ [topW]) =
        evalGs gs gW := by
      rw [hq2Eq, mul_add, ← add_assoc, hrEq₂, hqEq₂, hhPolyEq']
      have hdivAdd := Polynomial.modByMonic_add_div (evalGs res₁.1 gW')
        (Polynomial.X ^ d2 + evalGs res₁.1 hW)
      rw [hdivAdd, ← hhPolyEq', ← hstepPoly]
    have hremDeg : (evalGs res₂.1 res₂.2.1).degree < hPoly.degree := by
      rw [monic_degree_eq_natDegree hmon0, hnd0]
      have hrlen : (res₂.2.1.map fun w =>
          (evalArithGates MvPolynomial.C MvPolynomial.X [] res₂.1).getD w 0).length = d2 := by
        simp [hrLen₂]
      have hlt := polyOfList_degree_lt _ (by rw [hrlen]; exact hd2)
      rwa [hrlen] at hlt
    have hdm := @Polynomial.div_modByMonic_unique _ _ (evalGs gs gW) hPoly
      (evalGs res₂.1 (res₂.2.2 ++ [topW])) (evalGs res₂.1 res₂.2.1) hmon0 ⟨hdecomp, hremDeg⟩
    refine ⟨ext₁ ++ ext₂, by change res₂.1 = _; rw [heq₂, heq₁, List.append_assoc],
      by simp [hlen₁, hlen₂]; ring, hval₂, fun hcf => hcf₂ (hcf₁ hcf), hrLen₂,
      by change (res₂.2.2 ++ [topW]).length = _; simp [hqLen₂], hrLt₂, ?_, hmon0, hnd0,
      hdm.1.symm, hdm.2.symm⟩
    intro j hj
    change (res₂.2.2 ++ [topW]).getD j 0 < res₂.1.length
    by_cases hjs : j < steps
    · rw [getD_append_left res₂.2.2 [topW] j 0 (by omega)]; exact hqLt₂ j hjs
    · have hjeq : j = steps := by omega
      rw [hjeq, getD_append_right res₂.2.2 [topW] steps 0 (by omega), hqLen₂, Nat.sub_self]
      change topW < res₂.1.length
      rw [heq₂, heq₁, List.length_append, List.length_append]; omega

/-! ## Section 5: Main Multivariate Monic Division Lemma (`Lemma 17`) -/

/-- Emit powers `1, X_last, X_last^2, ..., X_last^{k-1}` into `gs` (using `k` constant-free gates
given wires `oneW` and `xnW`). -/
def emitLastPowers {R : Type*} {m : Nat} (oneW xnW : Nat) :
    Nat → List (ArithGate R (m + 1)) → List (ArithGate R (m + 1)) × List Nat
  | 0, gs => (gs, [])
  | 1, gs => (gs, [oneW])
  | k + 2, gs =>
    let (gs₁, ws) := emitLastPowers oneW xnW (k + 1) gs
    let prevW := ws.getD k 0
    (gs₁ ++ [.mul prevW xnW], ws ++ [gs₁.length])

/-- Specification of `emitLastPowers`: appends at most `k` constant-free gates computing
`X (Fin.last m) ^ j` for `j < k`. -/
private theorem emitLastPowers_spec {R : Type*} [CommRing R] {m : Nat} (oneW xnW k : Nat)
    (gs : List (ArithGate R (m + 1)))
    (hval : arithGatesValid 0 gs = true)
    (h1 : oneW < gs.length) (hxn : xnW < gs.length)
    (h1Ev : (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD oneW 0 = 1)
    (hxnEv : (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD xnW 0 =
      MvPolynomial.X (Fin.last m)) :
    let res := emitLastPowers oneW xnW k gs
    ∃ ext : List (ArithGate R (m + 1)),
      res.1 = gs ++ ext ∧
      ext.length ≤ k ∧
      arithGatesValid 0 res.1 = true ∧
      (arithGatesConstFree gs → arithGatesConstFree res.1) ∧
      res.2.length = k ∧
      (∀ j < k, res.2.getD j 0 < res.1.length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res.1).getD (res.2.getD j 0) 0 =
          MvPolynomial.X (Fin.last m) ^ j) := by
  induction k with
  | zero =>
    refine ⟨[], by simp [emitLastPowers], by simp, hval, id, rfl, fun _ h => nomatch h⟩
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨[], by simp [emitLastPowers], by simp, hval, id, rfl, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨h1, by simpa [emitLastPowers] using h1Ev⟩
    | succ k' =>
      obtain ⟨ext₁, heq₁, hlen₁, hval₁, hcf₁, hwLen₁, hinv₁⟩ := ih
      set res₁ := emitLastPowers oneW xnW (k' + 1) gs
      obtain ⟨hprevLt, hprevEv⟩ := hinv₁ k' (Nat.lt_succ_self k')
      have hxn₁ : xnW < res₁.1.length := by rw [heq₁, List.length_append]; omega
      have hxnEv₁ : (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD xnW 0 =
          MvPolynomial.X (Fin.last m) := by
        rw [heq₁, evalArithGates_append,
          evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hxn), hxnEv]
      refine ⟨ext₁ ++ [.mul (res₁.2.getD k' 0) xnW],
        by change res₁.1 ++ _ = _; rw [heq₁, List.append_assoc],
        by simp [hlen₁], ?_, ?_, by simp [emitLastPowers, res₁, hwLen₁], ?_⟩
      · change arithGatesValid 0 (res₁.1 ++ [.mul (res₁.2.getD k' 0) xnW]) = true
        rw [arithGatesValid_append, hval₁, Bool.true_and]
        simp only [arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by omega, by omega⟩, trivial⟩
      · intro hcf g hg
        simp only [emitLastPowers, List.mem_append, List.mem_singleton] at hg
        rcases hg with hm | rfl
        · exact hcf₁ hcf g hm
        · trivial
      · intro j hj
        by_cases hjk : j < k' + 1
        · obtain ⟨hlt, hev⟩ := hinv₁ j hjk
          rw [show (emitLastPowers oneW xnW (k' + 2) gs).2 = res₁.2 ++ [res₁.1.length] from rfl,
            getD_append_left res₁.2 [res₁.1.length] j 0 (by omega)]
          refine ⟨by change res₁.2.getD j 0 < (res₁.1 ++ _).length
                     simp only [List.length_append, List.length_singleton]; omega, ?_⟩
          change (evalArithGates MvPolynomial.C MvPolynomial.X [] (res₁.1 ++ _)).getD
            (res₁.2.getD j 0) 0 = _
          rw [evalArithGates_append,
            evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hlt), hev]
        · have hjeq : j = k' + 1 := by omega
          subst hjeq
          rw [show (emitLastPowers oneW xnW (k' + 2) gs).2 = res₁.2 ++ [res₁.1.length] from rfl,
            getD_append_right res₁.2 [res₁.1.length] (k' + 1) 0 (by omega), hwLen₁, Nat.sub_self]
          refine ⟨by change res₁.1.length < (res₁.1 ++ _).length; simp, ?_⟩
          change (evalArithGates MvPolynomial.C MvPolynomial.X [] (res₁.1 ++ _)).getD
            res₁.1.length 0 = _
          rw [evalArithGates_append]
          have hL : (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).length =
              res₁.1.length := by simp [evalArithGates_length]
          simp only [evalArithGates, evalArithGate]
          rw [getD_append_right _ _ _ 0 (by omega), hL, Nat.sub_self]
          change (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD
            (res₁.2.getD k' 0) 0 *
            (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD xnW 0 = _
          rw [hprevEv, hxnEv₁, pow_succ]

/-- Reconstruct `∑_{j < csW.length} csW[j] * xPowW[j]` in `≤ 2 * csW.length + 1` constant-free
gates. -/
def emitPolyReconstruct {R : Type*} [Zero R] {m : Nat} (xPowW csW : List Nat)
    (gs : List (ArithGate R (m + 1))) : List (ArithGate R (m + 1)) × Nat :=
  let rec go : Nat → List (ArithGate R (m + 1)) → List Nat → List (ArithGate R (m + 1)) × List Nat
    | 0, gsCur, acc => (gsCur, acc)
    | j + 1, gsCur, acc =>
      let (gs₁, acc₁) := go j gsCur acc
      (gs₁ ++ [.mul (csW.getD j 0) (xPowW.getD j 0)], acc₁ ++ [gs₁.length])
  let (gs₁, prods) := go csW.length gs []
  emitArithSum gs₁ prods

/-- Specification of `emitPolyReconstruct.go`. -/
private theorem emitPolyReconstruct_go_spec {R : Type*} [CommRing R] {m : Nat}
    (xPowW csW : List Nat) (k : Nat) (gs : List (ArithGate R (m + 1)))
    (hval : arithGatesValid 0 gs = true)
    (hcs : ∀ j < k, csW.getD j 0 < gs.length)
    (hxp : ∀ j < k, xPowW.getD j 0 < gs.length) :
    let res := emitPolyReconstruct.go xPowW csW k gs []
    ∃ ext : List (ArithGate R (m + 1)),
      res.1 = gs ++ ext ∧
      ext.length = k ∧
      arithGatesValid 0 res.1 = true ∧
      (arithGatesConstFree gs → arithGatesConstFree res.1) ∧
      res.2.length = k ∧
      (∀ w ∈ res.2, w < res.1.length) ∧
      (res.2.map fun w => (evalArithGates MvPolynomial.C MvPolynomial.X [] res.1).getD w 0).sum =
        ∑ j ∈ Finset.range k,
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (csW.getD j 0) 0 *
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (xPowW.getD j 0) 0 := by
  induction k with
  | zero =>
    refine ⟨[], by simp [emitPolyReconstruct.go], rfl, hval, id,
      by simp [emitPolyReconstruct.go], by simp [emitPolyReconstruct.go],
      by simp [emitPolyReconstruct.go]⟩
  | succ k ih =>
    obtain ⟨ext₁, heq₁, hlen₁, hval₁, hcf₁, hwLen₁, hwLt₁, hsum₁⟩ :=
      ih (fun j hj => hcs j (Nat.lt_succ_of_lt hj)) (fun j hj => hxp j (Nat.lt_succ_of_lt hj))
    set res₁ := emitPolyReconstruct.go xPowW csW k gs []
    have hc : csW.getD k 0 < res₁.1.length := by
      rw [heq₁, List.length_append]; have := hcs k (Nat.lt_succ_self k); omega
    have hx : xPowW.getD k 0 < res₁.1.length := by
      rw [heq₁, List.length_append]; have := hxp k (Nat.lt_succ_self k); omega
    have hpref₁ : ∀ w < gs.length,
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD w 0 =
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0 := fun w hw => by
      rw [heq₁]; exact evalArithGates_append_getD_of_lt _ _ _ _ _ hw
    set gs₂ := res₁.1 ++ [.mul (csW.getD k 0) (xPowW.getD k 0)]
    have hpref₂ : ∀ w < res₁.1.length,
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gs₂).getD w 0 =
          (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD w 0 := fun w hw =>
      evalArithGates_append_getD_of_lt _ _ _ _ _ hw
    refine ⟨ext₁ ++ [.mul (csW.getD k 0) (xPowW.getD k 0)],
      by change gs₂ = _; rw [show gs₂ = res₁.1 ++ _ from rfl, heq₁, List.append_assoc],
      by simp [hlen₁], ?_, ?_, by simp [emitPolyReconstruct.go, res₁, hwLen₁], ?_, ?_⟩
    · change arithGatesValid 0 gs₂ = true
      rw [arithGatesValid_append, hval₁, Bool.true_and]
      simp only [arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, trivial⟩
    · intro hcf g hg
      simp only [emitPolyReconstruct.go, List.mem_append, List.mem_singleton] at hg
      rcases hg with hm | rfl
      · exact hcf₁ hcf g hm
      · trivial
    · intro w hw
      simp only [emitPolyReconstruct.go, List.mem_append, List.mem_singleton] at hw
      rcases hw with hm | rfl
      · simp only [emitPolyReconstruct.go, List.length_append, List.length_singleton]
        exact Nat.lt_succ_of_lt (hwLt₁ w hm)
      · simp only [emitPolyReconstruct.go, List.length_append, List.length_singleton]
        exact Nat.lt_succ_self _
    · change ((res₁.2 ++ [res₁.1.length]).map
        fun w => (evalArithGates MvPolynomial.C MvPolynomial.X [] gs₂).getD w 0).sum = _
      rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hmapEq : (res₁.2.map fun w =>
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs₂).getD w 0) =
          res₁.2.map fun w => (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD w 0 :=
        List.map_congr_left fun w hw => hpref₂ w (hwLt₁ w hw)
      rw [hmapEq, hsum₁, Finset.sum_range_succ]
      congr 1
      rw [evalArithGates_append]
      have hL : (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).length = res₁.1.length := by
        simp [evalArithGates_length]
      simp only [evalArithGates, evalArithGate]
      rw [getD_append_right _ _ _ 0 (by omega), hL, Nat.sub_self]
      change (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD (csW.getD k 0) 0 *
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD (xPowW.getD k 0) 0 = _
      rw [hpref₁ _ (hcs k (Nat.lt_succ_self k)), hpref₁ _ (hxp k (Nat.lt_succ_self k))]

/-- Specification of `emitPolyReconstruct`: appends `≤ 2 * csW.length + 1` constant-free gates. -/
theorem emitPolyReconstruct_spec {R : Type*} [CommRing R] {m : Nat}
    (xPowW csW : List Nat) (gs : List (ArithGate R (m + 1)))
    (hval : arithGatesValid 0 gs = true)
    (hcs : ∀ j < csW.length, csW.getD j 0 < gs.length)
    (hxp : ∀ j < csW.length, xPowW.getD j 0 < gs.length) :
    let res := emitPolyReconstruct xPowW csW gs
    ∃ ext : List (ArithGate R (m + 1)),
      res.1 = gs ++ ext ∧
      ext.length ≤ 2 * csW.length + 1 ∧
      arithGatesValid 0 res.1 = true ∧
      (arithGatesConstFree gs → arithGatesConstFree res.1) ∧
      res.2 < res.1.length ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] res.1).getD res.2 0 =
        ∑ j ∈ Finset.range csW.length,
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (csW.getD j 0) 0 *
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (xPowW.getD j 0) 0 := by
  obtain ⟨ext₁, heq₁, hlen₁, hval₁, hcf₁, hwLen₁, hwLt₁, hsum₁⟩ :=
    emitPolyReconstruct_go_spec xPowW csW csW.length gs hval hcs hxp
  set res₁ := emitPolyReconstruct.go xPowW csW csW.length gs []
  obtain ⟨ext₂, heq₂, hne₂, hval₂, hout₂, hev₂⟩ := emitArithSum_spec res₁.1 res₁.2 hval₁ hwLt₁
  have hlen₂ : ext₂.length ≤ csW.length + 1 := by
    by_cases hne : res₁.2 = []
    · have hnil : (emitArithSum res₁.1 []).1 = res₁.1 ++ [.const 0] := rfl
      rw [hne] at heq₂
      have := List.append_cancel_left (heq₂.symm.trans hnil)
      simp [this]
    · have := hne₂ hne; omega
  refine ⟨ext₁ ++ ext₂, by change (emitArithSum res₁.1 res₁.2).1 = _; rw [heq₂, heq₁, List.append_assoc],
    by simp [hlen₁]; omega, hval₂,
    fun hcf => emitArithSum_constFree res₁.1 res₁.2 (hcf₁ hcf), hout₂, ?_⟩
  change (evalArithGates MvPolynomial.C MvPolynomial.X [] (emitArithSum res₁.1 res₁.2).1).getD
      (emitArithSum res₁.1 res₁.2).2 0 = _
  rw [hev₂, hsum₁]

/-- Gate-by-gate compiler for `DJPS '21 Lemma 17` (`d ≥ 1`): maintains `d` remainder-coefficient
wires `remTable[u]` and `1` quotient wire `quotW[u]` for every gate `u` of `Cg`. -/
def compileMultivarMonicDivGates {R : Type*} [Zero R] {m : Nat}
    (d zeroW oneW hFullW : Nat) (hCoeffW xPowW : List Nat) :
    List (ArithGate R (m + 1)) → List (List Nat) → List Nat → List (ArithGate R (m + 1)) →
      List (ArithGate R (m + 1)) × List (List Nat) × List Nat
  | gsOut, remTab, quotW, [] => (gsOut, remTab, quotW)
  | gsOut, remTab, quotW, g :: gs =>
    let (gsNext, rRow, qW) :=
      match g with
      | .const c =>
        let cW := gsOut.length
        (gsOut ++ [.const c], cW :: List.replicate (d - 1) zeroW, zeroW)
      | .var i =>
        Fin.lastCases
          (if d = 1 then
            let negH0 := gsOut.length
            (gsOut ++ [.sub zeroW (hCoeffW.getD 0 0)], [negH0], oneW)
          else
            (gsOut, zeroW :: oneW :: List.replicate (d - 2) zeroW, zeroW))
          (fun j =>
            let vW := gsOut.length
            (gsOut ++ [.var j.castSucc], vW :: List.replicate (d - 1) zeroW, zeroW)) i
      | .add u v =>
        let (gs₁, rRow) := emitBinOpRow ArithGate.add (remTab.getD u []) (remTab.getD v []) d gsOut
        let qW := gs₁.length
        (gs₁ ++ [.add (quotW.getD u 0) (quotW.getD v 0)], rRow, qW)
      | .sub u v =>
        let (gs₁, rRow) := emitBinOpRow ArithGate.sub (remTab.getD u []) (remTab.getD v []) d gsOut
        let qW := gs₁.length
        (gs₁ ++ [.sub (quotW.getD u 0) (quotW.getD v 0)], rRow, qW)
      | .mul u v =>
        let uPad := remTab.getD u [] ++ List.replicate (d - 1) zeroW
        let vPad := remTab.getD v [] ++ List.replicate (d - 1) zeroW
        let (gs₁, prodW) := emitTruncMulRow uPad vPad (2 * d - 1) gsOut
        let (gs₂, newRemW, subQuotW) := emitSchoolbookDiv hCoeffW d (d - 1) prodW gs₁
        let (gs₃, aRemW) := emitPolyReconstruct xPowW (remTab.getD u []) gs₂
        let (gs₄, bRemW) := emitPolyReconstruct xPowW (remTab.getD v []) gs₃
        let (gs₅, subQW) := emitPolyReconstruct xPowW subQuotW gs₄
        let qu := quotW.getD u 0
        let qv := quotW.getD v 0
        let L := gs₅.length
        (gs₅ ++ [.mul qu qv, .mul L hFullW, .mul qu bRemW, .mul aRemW qv,
          .add (L + 1) (L + 2), .add (L + 4) (L + 3), .add (L + 5) subQW], newRemW, L + 6)
    compileMultivarMonicDivGates d zeroW oneW hFullW hCoeffW xPowW
      gsNext (remTab ++ [rRow]) (quotW ++ [qW]) gs

/-- Quotient-remainder product decomposition for monic division in `Polynomial A`. -/
private theorem mul_div_modByMonic_decomp {A : Type*} [CommRing A]
    (p1 p2 h : Polynomial A) (hmon : h.Monic) (hd : 0 < h.natDegree) :
    (p1 * p2) %ₘ h = ((p1 %ₘ h) * (p2 %ₘ h)) %ₘ h ∧
    (p1 * p2) /ₘ h = (p1 /ₘ h) * (p2 /ₘ h) * h + (p1 /ₘ h) * (p2 %ₘ h) +
      (p1 %ₘ h) * (p2 /ₘ h) + ((p1 %ₘ h) * (p2 %ₘ h)) /ₘ h := by
  have : Nontrivial A := by
    by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton A := hnt
    have h0 : h = 0 := by ext i; exact Subsingleton.elim _ _
    rw [h0, Polynomial.natDegree_zero] at hd; exact absurd hd (by omega)
  have hp1 := Polynomial.modByMonic_add_div p1 h
  have hp2 := Polynomial.modByMonic_add_div p2 h
  have hr12 := Polynomial.modByMonic_add_div ((p1 %ₘ h) * (p2 %ₘ h)) h
  have h1 : ((p1 %ₘ h) * (p2 %ₘ h)) %ₘ h +
      h * ((p1 /ₘ h) * (p2 /ₘ h) * h + (p1 /ₘ h) * (p2 %ₘ h) +
        (p1 %ₘ h) * (p2 /ₘ h) + ((p1 %ₘ h) * (p2 %ₘ h)) /ₘ h) = p1 * p2 := by
    calc _ = (p1 %ₘ h + h * (p1 /ₘ h)) * (p2 %ₘ h + h * (p2 /ₘ h)) - (p1 %ₘ h) * (p2 %ₘ h) +
            (((p1 %ₘ h) * (p2 %ₘ h)) %ₘ h + h * (((p1 %ₘ h) * (p2 %ₘ h)) /ₘ h)) := by ring
      _ = p1 * p2 := by rw [hp1, hp2, hr12]; ring
  have hdm := @Polynomial.div_modByMonic_unique _ _ (p1 * p2) h
    ((p1 /ₘ h) * (p2 /ₘ h) * h + (p1 /ₘ h) * (p2 %ₘ h) +
      (p1 %ₘ h) * (p2 /ₘ h) + ((p1 %ₘ h) * (p2 %ₘ h)) /ₘ h)
    (((p1 %ₘ h) * (p2 %ₘ h)) %ₘ h) hmon ⟨h1, Polynomial.degree_modByMonic_lt _ hmon⟩
  exact ⟨hdm.2, hdm.1⟩

/-- Monic division preserves `add` and `sub` in `Polynomial A`. -/
private theorem add_sub_div_modByMonic {A : Type*} [CommRing A]
    (p1 p2 h : Polynomial A) (hmon : h.Monic) (hd : 0 < h.natDegree) :
    (p1 + p2) /ₘ h = p1 /ₘ h + p2 /ₘ h ∧ (p1 + p2) %ₘ h = p1 %ₘ h + p2 %ₘ h ∧
    (p1 - p2) /ₘ h = p1 /ₘ h - p2 /ₘ h ∧ (p1 - p2) %ₘ h = p1 %ₘ h - p2 %ₘ h := by
  have : Nontrivial A := by
    by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton A := hnt
    have h0 : h = 0 := by ext i; exact Subsingleton.elim _ _
    rw [h0, Polynomial.natDegree_zero] at hd; exact absurd hd (by omega)
  have hp1 := Polynomial.modByMonic_add_div p1 h
  have hp2 := Polynomial.modByMonic_add_div p2 h
  have hadd := @Polynomial.div_modByMonic_unique _ _ (p1 + p2) h
    (p1 /ₘ h + p2 /ₘ h) (p1 %ₘ h + p2 %ₘ h) hmon
    ⟨by linear_combination hp1 + hp2,
      lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (Polynomial.degree_modByMonic_lt p1 hmon) (Polynomial.degree_modByMonic_lt p2 hmon))⟩
  have hsub := @Polynomial.div_modByMonic_unique _ _ (p1 - p2) h
    (p1 /ₘ h - p2 /ₘ h) (p1 %ₘ h - p2 %ₘ h) hmon
    ⟨by linear_combination hp1 - hp2,
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt (Polynomial.degree_modByMonic_lt p1 hmon) (Polynomial.degree_modByMonic_lt p2 hmon))⟩
  exact ⟨hadd.1, hadd.2, hsub.1, hsub.2⟩

/-- Standalone proof of the `.mul u v` step in `compileMultivarMonicDivGates`. -/
private theorem compileMultivarMonicDiv_mul_step {R : Type*} [CommRing R] [Nontrivial R] {m : Nat}
    (h : Polynomial (MvPolynomial (Fin m) R)) (hmon : h.Monic) (hd : 0 < h.natDegree)
    (zeroW hFullW : Nat) (hCoeffW xPowW : List Nat)
    (origVals : List (MvPolynomial (Fin (m + 1)) R)) (gsOut : List (ArithGate R (m + 1)))
    (remTab : List (List Nat)) (quotW : List Nat) (u v : Nat)
    (hvalOut : arithGatesValid 0 gsOut = true)
    (h0W : zeroW < gsOut.length) (hhFW : hFullW < gsOut.length)
    (h0Ev : (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD zeroW 0 = 0)
    (hhFEv : (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD hFullW 0 =
      (finLastEquiv R m).symm h)
    (hhCLen : hCoeffW.length = h.natDegree)
    (hhC : ∀ j < h.natDegree, hCoeffW.getD j 0 < gsOut.length ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD (hCoeffW.getD j 0) 0 =
        MvPolynomial.rename Fin.castSucc (h.coeff j))
    (hxp : ∀ j < h.natDegree, xPowW.getD j 0 < gsOut.length ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD (xPowW.getD j 0) 0 =
        MvPolynomial.X (Fin.last m) ^ j)
    (huLt : u < origVals.length) (hvLt : v < origVals.length)
    (hinv : ∀ w < origVals.length,
      (remTab.getD w []).length = h.natDegree ∧
      quotW.getD w 0 < gsOut.length ∧
      (∀ j < h.natDegree, (remTab.getD w []).getD j 0 < gsOut.length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD
            ((remTab.getD w []).getD j 0) 0 =
          MvPolynomial.rename Fin.castSucc ((finLastEquiv R m (origVals.getD w 0) %ₘ h).coeff j)) ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD (quotW.getD w 0) 0 =
        (finLastEquiv R m).symm (finLastEquiv R m (origVals.getD w 0) /ₘ h)) :
    let d := h.natDegree
    let uPad := remTab.getD u [] ++ List.replicate (d - 1) zeroW
    let vPad := remTab.getD v [] ++ List.replicate (d - 1) zeroW
    let res₁ := emitTruncMulRow uPad vPad (2 * d - 1) gsOut
    let res₂ := emitSchoolbookDiv hCoeffW d (d - 1) res₁.2 res₁.1
    let res₃ := emitPolyReconstruct xPowW (remTab.getD u []) res₂.1
    let res₄ := emitPolyReconstruct xPowW (remTab.getD v []) res₃.1
    let res₅ := emitPolyReconstruct xPowW res₂.2.2 res₄.1
    let L := res₅.1.length
    let qu := quotW.getD u 0
    let qv := quotW.getD v 0
    let gsNext := res₅.1 ++ [.mul qu qv, .mul L hFullW, .mul qu res₄.2, .mul res₃.2 qv,
      .add (L + 1) (L + 2), .add (L + 4) (L + 3), .add (L + 5) res₅.2]
    let p := origVals.getD u 0 * origVals.getD v 0
    ∃ ext0 : List (ArithGate R (m + 1)),
      gsNext = gsOut ++ ext0 ∧
      ext0.length ≤ 6 * d ^ 2 + 6 * d + 10 ∧
      arithGatesValid 0 gsNext = true ∧
      (arithGatesConstFree gsOut → arithGatesConstFree gsNext) ∧
      res₂.2.1.length = d ∧
      L + 6 < gsNext.length ∧
      (∀ j < d, res₂.2.1.getD j 0 < gsNext.length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gsNext).getD (res₂.2.1.getD j 0) 0 =
          MvPolynomial.rename Fin.castSucc ((finLastEquiv R m p %ₘ h).coeff j)) ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] gsNext).getD (L + 6) 0 =
        (finLastEquiv R m).symm (finLastEquiv R m p /ₘ h) := by
  set d := h.natDegree
  set valsOut := evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut
  obtain ⟨hruLen, hqu, hru, hevqu⟩ := hinv u huLt
  obtain ⟨hrvLen, hqv, hrv, hevqv⟩ := hinv v hvLt
  have hreconstruct : ∀ (q : Polynomial (MvPolynomial (Fin m) R)), q.natDegree < d →
      (∑ j ∈ Finset.range d,
        MvPolynomial.rename Fin.castSucc (q.coeff j) * MvPolynomial.X (Fin.last m) ^ j) =
        (finLastEquiv R m).symm q := by
    intro q hq
    apply (finLastEquiv R m).injective
    rw [AlgEquiv.apply_symm_apply, map_sum]
    have hsum : (∑ j ∈ Finset.range d,
        (finLastEquiv R m) (MvPolynomial.rename Fin.castSucc (q.coeff j) *
          MvPolynomial.X (Fin.last m) ^ j)) =
        ∑ j ∈ Finset.range d, Polynomial.C (q.coeff j) * Polynomial.X ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, finLastEquiv_X_last, ← finLastEquiv_symm_C, AlgEquiv.apply_symm_apply]
    rw [hsum, show d = (d - 1) + 1 by omega]
    exact (poly_eq_sum_range_of_natDegree_le q (by omega)).symm
  have hpadSpec : ∀ (idx : Nat) (hidx : idx < origVals.length), ∀ j < 2 * d - 1,
      (remTab.getD idx [] ++ List.replicate (d - 1) zeroW).getD j 0 < gsOut.length ∧
      valsOut.getD ((remTab.getD idx [] ++ List.replicate (d - 1) zeroW).getD j 0) 0 =
        MvPolynomial.rename Fin.castSucc ((finLastEquiv R m (origVals.getD idx 0) %ₘ h).coeff j) := by
    intro idx hidx j hj
    obtain ⟨hrLen, _, hrInv, _⟩ := hinv idx hidx
    by_cases hjd : j < d
    · rw [getD_append_left _ _ j 0 (by omega)]; exact hrInv j hjd
    · rw [getD_append_right _ _ j 0 (by omega), hrLen, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, ite_of_true (by omega)]
      refine ⟨h0W, ?_⟩
      change valsOut.getD zeroW 0 = _
      rw [h0Ev]
      have hlt : (finLastEquiv R m (origVals.getD idx 0) %ₘ h).degree < (d : WithBot ℕ) := by
        rw [← monic_degree_eq_natDegree hmon]; exact Polynomial.degree_modByMonic_lt _ hmon
      rw [(Polynomial.degree_lt_iff_coeff_zero _ _).mp hlt j (by omega), map_zero]
  set uPad := remTab.getD u [] ++ List.replicate (d - 1) zeroW
  set vPad := remTab.getD v [] ++ List.replicate (d - 1) zeroW
  have huPad := hpadSpec u huLt
  have hvPad := hpadSpec v hvLt
  obtain ⟨ext₁, heq₁, hlen₁, hval₁, hcf₁, hprodLen, hprodInv⟩ :=
    emitTruncMulRow_spec uPad vPad (2 * d - 1) gsOut hvalOut
      (fun j hj => (huPad j hj).1) (fun j hj => (hvPad j hj).1)
  set res₁ := emitTruncMulRow uPad vPad (2 * d - 1) gsOut
  have hgsLe₁ : gsOut.length ≤ res₁.1.length := by rw [heq₁, List.length_append]; omega
  obtain ⟨ext₂, heq₂, hlen₂, hval₂, hcf₂, hnrLen, hsqLen, hnrLt, hsqLt, _, _, hsqEq, hnrEq⟩ :=
    djps21_lemma16_lemma70_schoolbook_div hCoeffW d (d - 1) hd res₁.2 res₁.1 hval₁ hhCLen
      (by omega) (fun j hj => lt_of_lt_of_le (hhC j hj).1 hgsLe₁)
      (fun j hj => (hprodInv j (by omega)).1)
  set res₂ := emitSchoolbookDiv hCoeffW d (d - 1) res₁.2 res₁.1
  have hgsLe₂ : gsOut.length ≤ res₂.1.length := by
    rw [heq₂, heq₁, List.length_append, List.length_append]; omega
  obtain ⟨ext₃, heq₃, hlen₃, hval₃, hcf₃, haRLt, haREv⟩ :=
    emitPolyReconstruct_spec xPowW (remTab.getD u []) res₂.1 hval₂
      (fun j hj => lt_of_lt_of_le (hru j (by omega)).1 hgsLe₂)
      (fun j hj => lt_of_lt_of_le (hxp j (by omega)).1 hgsLe₂)
  set res₃ := emitPolyReconstruct xPowW (remTab.getD u []) res₂.1
  have hgsLe₃ : gsOut.length ≤ res₃.1.length := by rw [heq₃, List.length_append]; omega
  obtain ⟨ext₄, heq₄, hlen₄, hval₄, hcf₄, hbRLt, hbREv⟩ :=
    emitPolyReconstruct_spec xPowW (remTab.getD v []) res₃.1 hval₃
      (fun j hj => lt_of_lt_of_le (hrv j (by omega)).1 hgsLe₃)
      (fun j hj => lt_of_lt_of_le (hxp j (by omega)).1 hgsLe₃)
  set res₄ := emitPolyReconstruct xPowW (remTab.getD v []) res₃.1
  have hgsLe₄ : gsOut.length ≤ res₄.1.length := by rw [heq₄, List.length_append]; omega
  have hres2Le4 : res₂.1.length ≤ res₄.1.length := by
    rw [heq₄, heq₃, List.length_append, List.length_append]; omega
  obtain ⟨ext₅, heq₅, hlen₅, hval₅, hcf₅, hsqWLt, hsqWEv⟩ :=
    emitPolyReconstruct_spec xPowW res₂.2.2 res₄.1 hval₄
      (fun j hj => lt_of_lt_of_le (hsqLt j (by omega)) hres2Le4)
      (fun j hj => lt_of_lt_of_le (hxp j (by omega)).1 hgsLe₄)
  set res₅ := emitPolyReconstruct xPowW res₂.2.2 res₄.1
  set L := res₅.1.length
  set qu := quotW.getD u 0
  set qv := quotW.getD v 0
  set tail : List (ArithGate R (m + 1)) :=
    [.mul qu qv, .mul L hFullW, .mul qu res₄.2, .mul res₃.2 qv,
     .add (L + 1) (L + 2), .add (L + 4) (L + 3), .add (L + 5) res₅.2]
  have hgsLe₅ : gsOut.length ≤ L := by
    rw [show L = res₅.1.length from rfl, heq₅, List.length_append]; omega
  have hprefOut : ∀ (l e : List (ArithGate R (m + 1))), l = gsOut ++ e → ∀ w < gsOut.length,
      (evalArithGates MvPolynomial.C MvPolynomial.X [] l).getD w 0 = valsOut.getD w 0 :=
    fun _ _ hl _ hw => by rw [hl]; exact evalArithGates_append_getD_of_lt _ _ _ _ _ hw
  have hpref2 : ∀ (l e : List (ArithGate R (m + 1))), l = res₂.1 ++ e → ∀ w < res₂.1.length,
      (evalArithGates MvPolynomial.C MvPolynomial.X [] l).getD w 0 =
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res₂.1).getD w 0 :=
    fun _ _ hl _ hw => by rw [hl]; exact evalArithGates_append_getD_of_lt _ _ _ _ _ hw
  set ι : MvPolynomial (Fin m) R →+* MvPolynomial (Fin (m + 1)) R :=
    (MvPolynomial.rename Fin.castSucc).toRingHom
  set r1 := finLastEquiv R m (origVals.getD u 0) %ₘ h
  set r2 := finLastEquiv R m (origVals.getD v 0) %ₘ h
  have hprodPoly : polyOfList (res₁.2.map fun w =>
      (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD w 0) =
      Polynomial.map ι (r1 * r2) := by
    apply Polynomial.ext
    intro k
    rw [polyOfList_coeff, Polynomial.coeff_map, List.length_map, hprodLen]
    by_cases hk : k < 2 * d - 1
    · rw [ite_of_true hk, list_map_getD_lt _ res₁.2 k 0 0 (by omega), (hprodInv k hk).2,
        Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => r1.coeff a * r2.coeff b) k,
        map_sum ι]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < 2 * d - 1 := by have := Finset.mem_range.mp hi; omega
      rw [map_mul, (huPad i hik).2, (hvPad (k - i) (by omega)).2]; rfl
    · rw [ite_of_false hk]
      have hr1Deg : r1.degree < (d : WithBot ℕ) := by
        rw [← monic_degree_eq_natDegree hmon]; exact Polynomial.degree_modByMonic_lt _ hmon
      have hr2Deg : r2.degree < (d : WithBot ℕ) := by
        rw [← monic_degree_eq_natDegree hmon]; exact Polynomial.degree_modByMonic_lt _ hmon
      have hprodDeg : (r1 * r2).degree < ((2 * d - 1 : ℕ) : WithBot ℕ) := by
        by_cases h10 : r1 = 0
        · simp [h10]
        · by_cases h20 : r2 = 0
          · simp [h20]
          · rw [Polynomial.degree_eq_natDegree h10] at hr1Deg
            rw [Polynomial.degree_eq_natDegree h20] at hr2Deg
            have h1' : r1.natDegree < d := WithBot.coe_lt_coe.mp hr1Deg
            have h2' : r2.natDegree < d := WithBot.coe_lt_coe.mp hr2Deg
            have hsumLt : r1.natDegree + r2.natDegree < 2 * d - 1 := by omega
            calc (r1 * r2).degree ≤ r1.degree + r2.degree := Polynomial.degree_mul_le _ _
              _ = ((r1.natDegree + r2.natDegree : ℕ) : WithBot ℕ) := by
                  rw [Polynomial.degree_eq_natDegree h10, Polynomial.degree_eq_natDegree h20]; rfl
              _ < ((2 * d - 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hsumLt
      rw [(Polynomial.degree_lt_iff_coeff_zero _ _).mp hprodDeg k (by omega), map_zero]
  have hhLiftPoly : Polynomial.X ^ d + polyOfList (hCoeffW.map fun w =>
      (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD w 0) =
      Polynomial.map ι h := by
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, polyOfList_coeff,
      Polynomial.coeff_map, List.length_map, hhCLen]
    by_cases hkd : k < d
    · rw [ite_of_false (by omega), zero_add, ite_of_true hkd,
        list_map_getD_lt _ hCoeffW k 0 0 (by omega),
        hprefOut res₁.1 ext₁ heq₁ _ (hhC k hkd).1, (hhC k hkd).2]; rfl
    · by_cases hkeq : k = d
      · subst hkeq
        rw [ite_of_true rfl, ite_of_false (by omega), add_zero, hmon.coeff_natDegree, map_one]
      · rw [ite_of_false hkeq, ite_of_false hkd, add_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hremMap : polyOfList (res₂.2.1.map fun w =>
      (evalArithGates MvPolynomial.C MvPolynomial.X [] res₂.1).getD w 0) =
      Polynomial.map ι ((r1 * r2) %ₘ h) := by
    dsimp only at hnrEq
    rw [hnrEq, hprodPoly, hhLiftPoly, Polynomial.map_modByMonic ι hmon]
  have hquotMap : polyOfList (res₂.2.2.map fun w =>
      (evalArithGates MvPolynomial.C MvPolynomial.X [] res₂.1).getD w 0) =
      Polynomial.map ι ((r1 * r2) /ₘ h) := by
    dsimp only at hsqEq
    rw [hsqEq, hprodPoly, hhLiftPoly, Polynomial.map_divByMonic ι hmon]
  have hdm := mul_div_modByMonic_decomp
    (finLastEquiv R m (origVals.getD u 0)) (finLastEquiv R m (origVals.getD v 0)) h hmon hd
  refine ⟨ext₁ ++ ext₂ ++ ext₃ ++ ext₄ ++ ext₅ ++ tail,
    by change res₅.1 ++ tail = _; rw [heq₅, heq₄, heq₃, heq₂, heq₁]; simp [List.append_assoc],
    ?_, ?_, ?_, hnrLen, by simp, ?_, ?_⟩
  · simp only [List.length_append, tail, List.length_cons, List.length_nil, hlen₁, hlen₂]
    have h3 : ext₃.length ≤ 2 * d + 1 := by rw [← hruLen]; exact hlen₃
    have h4 : ext₄.length ≤ 2 * d + 1 := by rw [← hrvLen]; exact hlen₄
    have h5 : ext₅.length ≤ 2 * (d - 1) + 1 := by rw [← hsqLen]; exact hlen₅
    have hbd := mul_step_gate_budget d hd
    omega
  · change arithGatesValid 0 (res₅.1 ++ tail) = true
    rw [arithGatesValid_append, hval₅, Bool.true_and]
    simp only [tail, arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
    have h3L : res₃.2 < L := by
      rw [show L = res₅.1.length from rfl, heq₅, heq₄, List.length_append, List.length_append]; omega
    have h4L : res₄.2 < L := by
      rw [show L = res₅.1.length from rfl, heq₅, List.length_append]; omega
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, trivial⟩
  · intro hcf x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hm | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcf₅ (hcf₄ (hcf₃ (hcf₂ (hcf₁ hcf)))) x hm
    all_goals trivial
  · intro j hj
    have hjLt : res₂.2.1.getD j 0 < res₂.1.length := hnrLt j hj
    have h25 : res₂.1.length ≤ res₅.1.length := by
      rw [heq₅, heq₄, heq₃, List.length_append, List.length_append, List.length_append]; omega
    refine ⟨by change res₂.2.1.getD j 0 < (res₅.1 ++ tail).length; rw [List.length_append]; omega, ?_⟩
    have hres5Eq : res₅.1 ++ tail = res₂.1 ++ (ext₃ ++ ext₄ ++ ext₅ ++ tail) := by
      rw [heq₅, heq₄, heq₃]; simp [List.append_assoc]
    change (evalArithGates MvPolynomial.C MvPolynomial.X [] (res₅.1 ++ tail)).getD
      (res₂.2.1.getD j 0) 0 = _
    rw [hpref2 _ _ hres5Eq _ hjLt]
    have hcEq := congrArg (fun q => q.coeff j) hremMap
    rw [polyOfList_coeff, List.length_map, hnrLen, ite_of_true hj,
      list_map_getD_lt _ res₂.2.1 j 0 0 (by omega), Polynomial.coeff_map] at hcEq
    rw [hcEq, map_mul, hdm.1]; rfl
  · set vals₅ := evalArithGates MvPolynomial.C MvPolynomial.X [] res₅.1
    have hL5 : vals₅.length = L := by simp [vals₅, L, evalArithGates_length]
    have hres5FromOut : res₅.1 = gsOut ++ (ext₁ ++ ext₂ ++ ext₃ ++ ext₄ ++ ext₅) := by
      rw [heq₅, heq₄, heq₃, heq₂, heq₁]; simp [List.append_assoc]
    have hqu5 : vals₅.getD qu 0 =
        (finLastEquiv R m).symm (finLastEquiv R m (origVals.getD u 0) /ₘ h) := by
      rw [hprefOut _ _ hres5FromOut _ hqu, hevqu]
    have hqv5 : vals₅.getD qv 0 =
        (finLastEquiv R m).symm (finLastEquiv R m (origVals.getD v 0) /ₘ h) := by
      rw [hprefOut _ _ hres5FromOut _ hqv, hevqv]
    have hhF5 : vals₅.getD hFullW 0 = (finLastEquiv R m).symm h := by
      rw [hprefOut _ _ hres5FromOut _ hhFW, hhFEv]
    have hremDeg : ∀ (q : Polynomial (MvPolynomial (Fin m) R)), (q %ₘ h).natDegree < d := by
      intro q
      by_cases h0 : q %ₘ h = 0
      · simp [h0, hd]
      · have := Polynomial.degree_modByMonic_lt q hmon
        rw [Polynomial.degree_eq_natDegree h0, monic_degree_eq_natDegree hmon] at this
        exact WithBot.coe_lt_coe.mp this
    have haR5 : vals₅.getD res₃.2 0 = (finLastEquiv R m).symm r1 := by
      have h3to5 : res₅.1 = res₃.1 ++ (ext₄ ++ ext₅) := by rw [heq₅, heq₄, List.append_assoc]
      rw [show vals₅ = evalArithGates MvPolynomial.C MvPolynomial.X [] res₅.1 from rfl,
        h3to5, evalArithGates_append_getD_of_lt _ _ _ _ _ haRLt, haREv, hruLen]
      have hsumEq : (∑ j ∈ Finset.range d,
          (evalArithGates MvPolynomial.C MvPolynomial.X [] res₂.1).getD
            ((remTab.getD u []).getD j 0) 0 *
          (evalArithGates MvPolynomial.C MvPolynomial.X [] res₂.1).getD (xPowW.getD j 0) 0) =
          ∑ j ∈ Finset.range d,
            MvPolynomial.rename Fin.castSucc (r1.coeff j) * MvPolynomial.X (Fin.last m) ^ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjd : j < d := Finset.mem_range.mp hj
        have h2FromOut : res₂.1 = gsOut ++ (ext₁ ++ ext₂) := by rw [heq₂, heq₁, List.append_assoc]
        rw [hprefOut _ _ h2FromOut _ (hru j hjd).1, (hru j hjd).2,
          hprefOut _ _ h2FromOut _ (hxp j hjd).1, (hxp j hjd).2]
      rw [hsumEq]; exact hreconstruct r1 (hremDeg _)
    have hbR5 : vals₅.getD res₄.2 0 = (finLastEquiv R m).symm r2 := by
      rw [show vals₅ = evalArithGates MvPolynomial.C MvPolynomial.X [] res₅.1 from rfl,
        heq₅, evalArithGates_append_getD_of_lt _ _ _ _ _ hbRLt, hbREv, hrvLen]
      have hsumEq : (∑ j ∈ Finset.range d,
          (evalArithGates MvPolynomial.C MvPolynomial.X [] res₃.1).getD
            ((remTab.getD v []).getD j 0) 0 *
          (evalArithGates MvPolynomial.C MvPolynomial.X [] res₃.1).getD (xPowW.getD j 0) 0) =
          ∑ j ∈ Finset.range d,
            MvPolynomial.rename Fin.castSucc (r2.coeff j) * MvPolynomial.X (Fin.last m) ^ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjd : j < d := Finset.mem_range.mp hj
        have h3FromOut : res₃.1 = gsOut ++ (ext₁ ++ ext₂ ++ ext₃) := by
          rw [heq₃, heq₂, heq₁]; simp [List.append_assoc]
        rw [hprefOut _ _ h3FromOut _ (hrv j hjd).1, (hrv j hjd).2,
          hprefOut _ _ h3FromOut _ (hxp j hjd).1, (hxp j hjd).2]
      rw [hsumEq]; exact hreconstruct r2 (hremDeg _)
    have hsq5 : vals₅.getD res₅.2 0 = (finLastEquiv R m).symm ((r1 * r2) /ₘ h) := by
      rw [show vals₅ = evalArithGates MvPolynomial.C MvPolynomial.X [] res₅.1 from rfl,
        hsqWEv, hsqLen]
      have h4FromOut : res₄.1 = gsOut ++ (ext₁ ++ ext₂ ++ ext₃ ++ ext₄) := by
        rw [heq₄, heq₃, heq₂, heq₁]; simp [List.append_assoc]
      have h4From2 : res₄.1 = res₂.1 ++ (ext₃ ++ ext₄) := by rw [heq₄, heq₃, List.append_assoc]
      have hsumEq : (∑ j ∈ Finset.range (d - 1),
          (evalArithGates MvPolynomial.C MvPolynomial.X [] res₄.1).getD (res₂.2.2.getD j 0) 0 *
          (evalArithGates MvPolynomial.C MvPolynomial.X [] res₄.1).getD (xPowW.getD j 0) 0) =
          ∑ j ∈ Finset.range d,
            MvPolynomial.rename Fin.castSucc (((r1 * r2) /ₘ h).coeff j) *
              MvPolynomial.X (Fin.last m) ^ j := by
        have hlast0 : ((r1 * r2) /ₘ h).coeff (d - 1) = 0 := by
          have hcEq := congrArg (fun q => q.coeff (d - 1)) hquotMap
          rw [polyOfList_coeff, List.length_map, hsqLen, ite_of_false (by omega),
            Polynomial.coeff_map] at hcEq
          exact MvPolynomial.rename_injective _ (Fin.castSucc_injective m)
            (by rw [map_zero]; exact hcEq.symm)
        rw [show d = (d - 1) + 1 by omega, Finset.sum_range_succ, hlast0, map_zero, zero_mul,
          add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < d - 1 := Finset.mem_range.mp hj
        rw [hpref2 _ _ h4From2 _ (hsqLt j hj'), hprefOut _ _ h4FromOut _ (hxp j (by omega)).1,
          (hxp j (by omega)).2]
        congr 1
        have hcEq := congrArg (fun q => q.coeff j) hquotMap
        rw [polyOfList_coeff, List.length_map, hsqLen, ite_of_true hj',
          list_map_getD_lt _ res₂.2.2 j 0 0 (by omega), Polynomial.coeff_map] at hcEq
        exact hcEq
      rw [hsumEq]
      have hqDeg : ((r1 * r2) /ₘ h).natDegree < d := by
        by_cases h0 : (r1 * r2) /ₘ h = 0
        · simp [h0, hd]
        · have hcEq := congrArg (fun q => q.natDegree) hquotMap
          have hmapDeg : (Polynomial.map ι ((r1 * r2) /ₘ h)).natDegree =
              ((r1 * r2) /ₘ h).natDegree :=
            Polynomial.natDegree_map_eq_of_injective
              (MvPolynomial.rename_injective _ (Fin.castSucc_injective m)) _
          have hpl : (polyOfList (res₂.2.2.map fun w =>
              (evalArithGates MvPolynomial.C MvPolynomial.X [] res₂.1).getD w 0)).natDegree < d := by
            have hlt : (polyOfList (res₂.2.2.map fun w =>
                (evalArithGates MvPolynomial.C MvPolynomial.X [] res₂.1).getD w 0)).degree <
                (d : WithBot ℕ) := by
              rw [Polynomial.degree_lt_iff_coeff_zero]; intro k hk
              rw [polyOfList_coeff, List.length_map, hsqLen, ite_of_false (by omega)]
            by_cases hpz : polyOfList (res₂.2.2.map fun w =>
                (evalArithGates MvPolynomial.C MvPolynomial.X [] res₂.1).getD w 0) = 0
            · rw [hpz, Polynomial.natDegree_zero]; exact hd
            · rw [Polynomial.degree_eq_natDegree hpz] at hlt; exact WithBot.coe_lt_coe.mp hlt
          omega
      exact hreconstruct ((r1 * r2) /ₘ h) hqDeg
    change (evalArithGates MvPolynomial.C MvPolynomial.X [] (res₅.1 ++ tail)).getD (L + 6) 0 = _
    rw [evalArithGates_append]
    simp only [tail, evalArithGates, evalArithGate, List.append_assoc]
    have hget : ∀ (xs : List (MvPolynomial (Fin (m + 1)) R)) (w : Nat), w < L →
        (vals₅ ++ xs).getD w 0 = vals₅.getD w 0 := fun xs w hw =>
      getD_append_left vals₅ xs w 0 (by omega)
    have hgetR : ∀ (xs : List (MvPolynomial (Fin (m + 1)) R)) (k : Nat),
        (vals₅ ++ xs).getD (L + k) 0 = xs.getD k 0 := fun xs k => by
      rw [getD_append_right vals₅ xs (L + k) 0 (by omega), hL5, Nat.add_sub_cancel_left]
    have hgetL : ∀ (xs : List (MvPolynomial (Fin (m + 1)) R)),
        (vals₅ ++ xs).getD L 0 = xs.getD 0 0 := fun xs => by simpa using hgetR xs 0
    have h3L : res₃.2 < L := by
      rw [show L = res₅.1.length from rfl, heq₅, heq₄, List.length_append, List.length_append]; omega
    have h4L : res₄.2 < L := by
      rw [show L = res₅.1.length from rfl, heq₅, List.length_append]; omega
    rw [hget _ qu (by omega), hget _ qv (by omega), hget _ hFullW (by omega),
      hget _ res₃.2 h3L, hget _ res₄.2 h4L, hget _ res₅.2 hsqWLt,
      hgetL, hgetR _ 1, hgetR _ 2, hgetR _ 3, hgetR _ 4, hgetR _ 5, hgetR _ 6]
    simp only [List.singleton_append, List.getD_cons_zero, List.getD_cons_succ]
    rw [hqu5, hqv5, hhF5, haR5, hbR5, hsq5]
    simp only [map_mul, hdm.2, map_add, r1, r2]

/-- Invariant proof for `compileMultivarMonicDivGates` over arbitrary `CommRing R`. -/
private theorem compileMultivarMonicDivGates_spec {R : Type*} [CommRing R] {m : Nat}
    (h : Polynomial (MvPolynomial (Fin m) R)) (hmon : h.Monic) (hd : 0 < h.natDegree)
    (zeroW oneW hFullW : Nat) (hCoeffW xPowW : List Nat)
    (origVals : List (MvPolynomial (Fin (m + 1)) R))
    (gsOut : List (ArithGate R (m + 1)))
    (remTab : List (List Nat)) (quotW : List Nat) (gs : List (ArithGate R (m + 1)))
    (hremLen : remTab.length = origVals.length)
    (hquotLen : quotW.length = origVals.length)
    (hvalOut : arithGatesValid 0 gsOut = true)
    (h0W : zeroW < gsOut.length) (h1W : oneW < gsOut.length) (hhFW : hFullW < gsOut.length)
    (h0Ev : (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD zeroW 0 = 0)
    (h1Ev : (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD oneW 0 = 1)
    (hhFEv : (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD hFullW 0 =
      (finLastEquiv R m).symm h)
    (hhCLen : hCoeffW.length = h.natDegree)
    (hhC : ∀ j < h.natDegree, hCoeffW.getD j 0 < gsOut.length ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD (hCoeffW.getD j 0) 0 =
        MvPolynomial.rename Fin.castSucc (h.coeff j))
    (hxpLen : xPowW.length = h.natDegree)
    (hxp : ∀ j < h.natDegree, xPowW.getD j 0 < gsOut.length ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD (xPowW.getD j 0) 0 =
        MvPolynomial.X (Fin.last m) ^ j)
    (hinv : ∀ u < origVals.length,
      (remTab.getD u []).length = h.natDegree ∧
      quotW.getD u 0 < gsOut.length ∧
      (∀ j < h.natDegree, (remTab.getD u []).getD j 0 < gsOut.length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD
            ((remTab.getD u []).getD j 0) 0 =
          MvPolynomial.rename Fin.castSucc ((finLastEquiv R m (origVals.getD u 0) %ₘ h).coeff j)) ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD (quotW.getD u 0) 0 =
        (finLastEquiv R m).symm (finLastEquiv R m (origVals.getD u 0) /ₘ h))
    (hgsVal : arithGatesValid origVals.length gs = true) :
    let d := h.natDegree
    let res := compileMultivarMonicDivGates d zeroW oneW hFullW hCoeffW xPowW gsOut remTab quotW gs
    let finalVals := evalArithGates MvPolynomial.C MvPolynomial.X origVals gs
    ∃ ext : List (ArithGate R (m + 1)),
      res.1 = gsOut ++ ext ∧
      ext.length ≤ (6 * d ^ 2 + 6 * d + 10) * gs.length ∧
      arithGatesValid 0 res.1 = true ∧
      (arithGatesConstFree gsOut → arithGatesConstFree gs → arithGatesConstFree res.1) ∧
      res.2.1.length = finalVals.length ∧
      res.2.2.length = finalVals.length ∧
      (∀ u < finalVals.length,
        (res.2.1.getD u []).length = d ∧
        res.2.2.getD u 0 < res.1.length ∧
        (∀ j < d, (res.2.1.getD u []).getD j 0 < res.1.length ∧
          (evalArithGates MvPolynomial.C MvPolynomial.X [] res.1).getD
              ((res.2.1.getD u []).getD j 0) 0 =
            MvPolynomial.rename Fin.castSucc ((finLastEquiv R m (finalVals.getD u 0) %ₘ h).coeff j)) ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] res.1).getD (res.2.2.getD u 0) 0 =
          (finLastEquiv R m).symm (finLastEquiv R m (finalVals.getD u 0) /ₘ h)) := by
  have : Nontrivial R := by
    by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton R := hnt
    have h0 : h = 0 := by ext k s; exact Subsingleton.elim _ _
    rw [h0, Polynomial.natDegree_zero] at hd; exact absurd hd (by omega)
  induction gs generalizing origVals gsOut remTab quotW with
  | nil =>
    refine ⟨[], by simp [compileMultivarMonicDivGates], by simp, hvalOut, fun h1 _ => h1,
      hremLen, hquotLen, hinv⟩
  | cons g gs ih =>
    simp only [arithGatesValid, Bool.and_eq_true] at hgsVal
    set d := h.natDegree
    set p := evalArithGate MvPolynomial.C MvPolynomial.X origVals g
    have hstep : ∃ (gsNext : List (ArithGate R (m + 1))) (rRow : List Nat) (qW : Nat)
        (ext0 : List (ArithGate R (m + 1))),
        compileMultivarMonicDivGates d zeroW oneW hFullW hCoeffW xPowW gsOut remTab quotW (g :: gs) =
          compileMultivarMonicDivGates d zeroW oneW hFullW hCoeffW xPowW
            gsNext (remTab ++ [rRow]) (quotW ++ [qW]) gs ∧
        gsNext = gsOut ++ ext0 ∧
        ext0.length ≤ 6 * d ^ 2 + 6 * d + 10 ∧
        arithGatesValid 0 gsNext = true ∧
        (arithGatesConstFree gsOut → gateIsConstFree g → arithGatesConstFree gsNext) ∧
        rRow.length = d ∧
        qW < gsNext.length ∧
        (∀ j < d, rRow.getD j 0 < gsNext.length ∧
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gsNext).getD (rRow.getD j 0) 0 =
            MvPolynomial.rename Fin.castSucc ((finLastEquiv R m p %ₘ h).coeff j)) ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gsNext).getD qW 0 =
          (finLastEquiv R m).symm (finLastEquiv R m p /ₘ h) := by
      set valsOut := evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut
      have hvalsLen : valsOut.length = gsOut.length := by simp [valsOut, evalArithGates_length]
      have hdmC : ∀ (c : MvPolynomial (Fin m) R),
          Polynomial.C c /ₘ h = 0 ∧ Polynomial.C c %ₘ h = Polynomial.C c := by
        intro c
        have hlt : (Polynomial.C c).degree < h.degree := by
          rw [monic_degree_eq_natDegree hmon]
          exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hd)
        exact @Polynomial.div_modByMonic_unique _ _ (Polynomial.C c) h 0 (Polynomial.C c) hmon
          ⟨by simp, hlt⟩
      have hreplGet : ∀ (a : Nat) (k len : Nat), k < len →
          (a :: List.replicate len zeroW).getD (k + 1) 0 = zeroW := by
        intro a k len hk
        rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp [hk]
      cases g with
      | const c =>
        set gs₁ := gsOut ++ [.const c]
        set rRow := gsOut.length :: List.replicate (d - 1) zeroW
        have hpref₁ : ∀ w < gsOut.length,
            (evalArithGates MvPolynomial.C MvPolynomial.X [] gs₁).getD w 0 = valsOut.getD w 0 :=
          fun w hw => evalArithGates_append_getD_of_lt _ _ _ _ _ hw
        have hnewEv : (evalArithGates MvPolynomial.C MvPolynomial.X [] gs₁).getD gsOut.length 0 =
            MvPolynomial.C c := by
          rw [evalArithGates_append]; simp only [evalArithGates, evalArithGate]
          rw [getD_append_right valsOut _ _ 0 (by omega), hvalsLen, Nat.sub_self]; rfl
        have hdm := hdmC (MvPolynomial.C c)
        refine ⟨gs₁, rRow, zeroW, [.const c], rfl, rfl, by simp, ?_, ?_,
          by simp [rRow]; omega, by simp [gs₁]; omega, ?_, ?_⟩
        · rw [arithGatesValid_append, hvalOut]; simp [arithGatesValid, ArithGate.valid]
        · intro hcf hgCf x hx
          simp only [gs₁, List.mem_append, List.mem_singleton] at hx
          rcases hx with hm | rfl
          · exact hcf x hm
          · exact hgCf
        · intro j hj
          cases j with
          | zero =>
            refine ⟨by simp [rRow, gs₁], ?_⟩
            simp only [rRow, List.getD_cons_zero, hnewEv, p, evalArithGate, finLastEquiv_C, hdm.2,
              Polynomial.coeff_C_zero, MvPolynomial.rename_C]
          | succ j' =>
            rw [show rRow.getD (j' + 1) 0 = zeroW from hreplGet _ j' (d - 1) (by omega)]
            refine ⟨by simp [gs₁]; omega, ?_⟩
            rw [hpref₁ _ h0W, h0Ev]; simp [p, evalArithGate, finLastEquiv_C, hdm.2]
        · rw [hpref₁ _ h0W, h0Ev]; simp [p, evalArithGate, finLastEquiv_C, hdm.1]
      | var i =>
        dsimp only [p]
        refine Fin.lastCases ?_ ?_ i
        · by_cases hd1 : d = 1
          · set gs₁ := gsOut ++ [.sub zeroW (hCoeffW.getD 0 0)]
            have hh0 := hhC 0 (by omega)
            have hheq : h = Polynomial.X + Polynomial.C (h.coeff 0) := by
              ext k
              cases k with
              | zero => simp
              | succ k' =>
                cases k' with
                | zero =>
                  have hlc : h.coeff 1 = 1 := by
                    have := hmon.coeff_natDegree; simpa [d, hd1] using this
                  simp [hlc]
                | succ k'' =>
                  have hgt : h.natDegree < k'' + 2 := by omega
                  simp [Polynomial.coeff_X, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
            have hdm : Polynomial.X /ₘ h = 1 ∧ Polynomial.X %ₘ h = -Polynomial.C (h.coeff 0) := by
              refine @Polynomial.div_modByMonic_unique _ _ Polynomial.X h
                1 (-Polynomial.C (h.coeff 0)) hmon ⟨?_, ?_⟩
              · rw [mul_one, show h = Polynomial.X + Polynomial.C (h.coeff 0) from hheq]
                simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
                  zero_add]; ring
              · rw [monic_degree_eq_natDegree hmon, ← Polynomial.C_neg]
                exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hd)
            have hpref₁ : ∀ w < gsOut.length,
                (evalArithGates MvPolynomial.C MvPolynomial.X [] gs₁).getD w 0 = valsOut.getD w 0 :=
              fun w hw => evalArithGates_append_getD_of_lt _ _ _ _ _ hw
            refine ⟨gs₁, [gsOut.length], oneW, [.sub zeroW (hCoeffW.getD 0 0)],
              by simp only [compileMultivarMonicDivGates, hd1, ↓reduceIte, gs₁, Fin.lastCases_last],
              rfl, by simp, ?_, ?_, by simp [hd1], by simp [gs₁]; omega, ?_, ?_⟩
            · rw [arithGatesValid_append, hvalOut, Bool.true_and]
              simp only [arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by omega, by omega⟩, trivial⟩
            · intro hcf _ x hx
              simp only [gs₁, List.mem_append, List.mem_singleton] at hx
              rcases hx with hm | rfl
              · exact hcf x hm
              · trivial
            · intro j hj
              have hj0 : j = 0 := by omega
              subst hj0
              refine ⟨by simp [gs₁], ?_⟩
              simp only [List.getD_cons_zero]
              rw [evalArithGates_append]; simp only [evalArithGates, evalArithGate]
              rw [getD_append_right valsOut _ _ 0 (by omega), hvalsLen, Nat.sub_self]
              change valsOut.getD zeroW 0 - valsOut.getD (hCoeffW.getD 0 0) 0 = _
              rw [h0Ev, hh0.2]; simp [finLastEquiv_X_last, hdm.2]
            · rw [hpref₁ _ h1W, h1Ev]; simp [evalArithGate, finLastEquiv_X_last, hdm.1]
          · set rRow := zeroW :: oneW :: List.replicate (d - 2) zeroW
            have hd2 : 2 ≤ h.natDegree := by omega
            have hdm : Polynomial.X /ₘ h = 0 ∧ Polynomial.X %ₘ h = Polynomial.X := by
              refine @Polynomial.div_modByMonic_unique _ _ Polynomial.X h 0 Polynomial.X hmon
                ⟨by simp, ?_⟩
              rw [monic_degree_eq_natDegree hmon, Polynomial.degree_X]
              exact WithBot.coe_lt_coe.mpr hd2
            refine ⟨gsOut, rRow, zeroW, [],
              by simp only [compileMultivarMonicDivGates, hd1, ↓reduceIte, rRow, Fin.lastCases_last],
              by simp, by simp, hvalOut, fun hcf _ => hcf, by simp [rRow]; omega, h0W, ?_, ?_⟩
            · intro j hj
              cases j with
              | zero =>
                refine ⟨h0W, ?_⟩
                change valsOut.getD zeroW 0 = _
                rw [h0Ev]; simp [evalArithGate, finLastEquiv_X_last, hdm.2]
              | succ j' =>
                cases j' with
                | zero =>
                  refine ⟨h1W, ?_⟩
                  change valsOut.getD oneW 0 = _
                  rw [h1Ev]; simp [evalArithGate, finLastEquiv_X_last, hdm.2]
                | succ j'' =>
                  have hget : rRow.getD (j'' + 2) 0 = zeroW := by
                    rw [show rRow = zeroW :: oneW :: List.replicate (d - 2) zeroW from rfl,
                      List.getD_cons_succ]
                    exact hreplGet oneW j'' (d - 2) (by omega)
                  rw [hget]
                  refine ⟨h0W, ?_⟩
                  change valsOut.getD zeroW 0 = _
                  rw [h0Ev]; simp [evalArithGate, finLastEquiv_X_last, hdm.2, Polynomial.coeff_X]
            · change valsOut.getD zeroW 0 = _
              rw [h0Ev]; simp [evalArithGate, finLastEquiv_X_last, hdm.1]
        · intro j
          set gs₁ := gsOut ++ [.var j.castSucc]
          set rRow := gsOut.length :: List.replicate (d - 1) zeroW
          have hnewEv : (evalArithGates MvPolynomial.C MvPolynomial.X [] gs₁).getD gsOut.length 0 =
              MvPolynomial.X j.castSucc := by
            rw [evalArithGates_append]; simp only [evalArithGates, evalArithGate]
            rw [getD_append_right valsOut _ _ 0 (by omega), hvalsLen, Nat.sub_self]; rfl
          have hdm := hdmC (MvPolynomial.X j)
          refine ⟨gs₁, rRow, zeroW, [.var j.castSucc],
            by simp [compileMultivarMonicDivGates, gs₁, rRow], rfl, by simp, ?_, ?_,
            by simp [rRow]; omega, by simp [gs₁]; omega, ?_, ?_⟩
          · rw [arithGatesValid_append, hvalOut]; simp [arithGatesValid, ArithGate.valid]
          · intro hcf _ x hx
            simp only [gs₁, List.mem_append, List.mem_singleton] at hx
            rcases hx with hm | rfl
            · exact hcf x hm
            · trivial
          · intro t ht
            cases t with
            | zero =>
              refine ⟨by simp [rRow, gs₁], ?_⟩
              simp only [rRow, List.getD_cons_zero, hnewEv, evalArithGate,
                finLastEquiv_X_castSucc, hdm.2, Polynomial.coeff_C_zero, MvPolynomial.rename_X]
            | succ t' =>
              rw [show rRow.getD (t' + 1) 0 = zeroW from hreplGet _ t' (d - 1) (by omega)]
              refine ⟨by simp [gs₁]; omega, ?_⟩
              rw [evalArithGates_append_getD_of_lt _ _ _ _ _ h0W, h0Ev]
              simp [evalArithGate, finLastEquiv_X_castSucc, hdm.2]
          · rw [evalArithGates_append_getD_of_lt _ _ _ _ _ h0W, h0Ev]
            simp [evalArithGate, finLastEquiv_X_castSucc, hdm.1]
      | add u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgsVal
        obtain ⟨_, hqu, hru, hevqu⟩ := hinv u hgsVal.1.1
        obtain ⟨_, hqv, hrv, hevqv⟩ := hinv v hgsVal.1.2
        obtain ⟨ext₁, heq₁, hlen₁, hval₁, hcf₁, hrLen₁, hrInv₁⟩ :=
          emitBinOpRow_spec true (remTab.getD u []) (remTab.getD v []) d gsOut hvalOut
            (fun j hj => (hru j hj).1) (fun j hj => (hrv j hj).1)
        simp only [↓reduceIte] at heq₁ hlen₁ hval₁ hcf₁ hrLen₁ hrInv₁
        set res₁ := emitBinOpRow ArithGate.add (remTab.getD u []) (remTab.getD v []) d gsOut
        have hdm := add_sub_div_modByMonic
          (finLastEquiv R m (origVals.getD u 0)) (finLastEquiv R m (origVals.getD v 0)) h hmon hd
        set gs₂ := res₁.1 ++ [.add (quotW.getD u 0) (quotW.getD v 0)]
        refine ⟨gs₂, res₁.2, res₁.1.length, ext₁ ++ [.add (quotW.getD u 0) (quotW.getD v 0)],
          rfl, by rw [show gs₂ = res₁.1 ++ _ from rfl, heq₁, List.append_assoc],
          by simp [hlen₁]; nlinarith, ?_, ?_, hrLen₁, by simp [gs₂], ?_, ?_⟩
        · rw [arithGatesValid_append, hval₁, Bool.true_and]
          simp only [arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
          have hle : gsOut.length ≤ res₁.1.length := by rw [heq₁, List.length_append]; omega
          exact ⟨⟨by omega, by omega⟩, trivial⟩
        · intro hcf _ x hx
          simp only [gs₂, List.mem_append, List.mem_singleton] at hx
          rcases hx with hm | rfl
          · exact hcf₁ hcf x hm
          · trivial
        · intro j hj
          obtain ⟨hlt, hev⟩ := hrInv₁ j hj
          refine ⟨by simp only [gs₂, List.length_append, List.length_singleton]; omega, ?_⟩
          rw [evalArithGates_append_getD_of_lt _ _ _ _ _ hlt, hev, (hru j hj).2, (hrv j hj).2]
          simp only [p, evalArithGate, map_add, hdm.2.1, Polynomial.coeff_add]
        · rw [evalArithGates_append]
          have hL : (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).length =
              res₁.1.length := by simp [evalArithGates_length]
          simp only [evalArithGates, evalArithGate]
          rw [getD_append_right _ _ _ 0 (by omega), hL, Nat.sub_self, List.getD_cons_zero,
            heq₁, evalArithGates_append_getD_of_lt _ _ _ _ _ hqu,
            evalArithGates_append_getD_of_lt _ _ _ _ _ hqv, hevqu, hevqv]
          simp only [p, evalArithGate, map_add, hdm.1]
      | sub u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgsVal
        obtain ⟨_, hqu, hru, hevqu⟩ := hinv u hgsVal.1.1
        obtain ⟨_, hqv, hrv, hevqv⟩ := hinv v hgsVal.1.2
        obtain ⟨ext₁, heq₁, hlen₁, hval₁, hcf₁, hrLen₁, hrInv₁⟩ :=
          emitBinOpRow_spec false (remTab.getD u []) (remTab.getD v []) d gsOut hvalOut
            (fun j hj => (hru j hj).1) (fun j hj => (hrv j hj).1)
        simp only [Bool.false_eq_true, ↓reduceIte] at heq₁ hlen₁ hval₁ hcf₁ hrLen₁ hrInv₁
        set res₁ := emitBinOpRow ArithGate.sub (remTab.getD u []) (remTab.getD v []) d gsOut
        have hdm := add_sub_div_modByMonic
          (finLastEquiv R m (origVals.getD u 0)) (finLastEquiv R m (origVals.getD v 0)) h hmon hd
        set gs₂ := res₁.1 ++ [.sub (quotW.getD u 0) (quotW.getD v 0)]
        refine ⟨gs₂, res₁.2, res₁.1.length, ext₁ ++ [.sub (quotW.getD u 0) (quotW.getD v 0)],
          rfl, by rw [show gs₂ = res₁.1 ++ _ from rfl, heq₁, List.append_assoc],
          by simp [hlen₁]; nlinarith, ?_, ?_, hrLen₁, by simp [gs₂], ?_, ?_⟩
        · rw [arithGatesValid_append, hval₁, Bool.true_and]
          simp only [arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
          have hle : gsOut.length ≤ res₁.1.length := by rw [heq₁, List.length_append]; omega
          exact ⟨⟨by omega, by omega⟩, trivial⟩
        · intro hcf _ x hx
          simp only [gs₂, List.mem_append, List.mem_singleton] at hx
          rcases hx with hm | rfl
          · exact hcf₁ hcf x hm
          · trivial
        · intro j hj
          obtain ⟨hlt, hev⟩ := hrInv₁ j hj
          refine ⟨by simp only [gs₂, List.length_append, List.length_singleton]; omega, ?_⟩
          rw [evalArithGates_append_getD_of_lt _ _ _ _ _ hlt, hev, (hru j hj).2, (hrv j hj).2]
          simp only [p, evalArithGate, map_sub, hdm.2.2.2, Polynomial.coeff_sub]
        · rw [evalArithGates_append]
          have hL : (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).length =
              res₁.1.length := by simp [evalArithGates_length]
          simp only [evalArithGates, evalArithGate]
          rw [getD_append_right _ _ _ 0 (by omega), hL, Nat.sub_self, List.getD_cons_zero,
            heq₁, evalArithGates_append_getD_of_lt _ _ _ _ _ hqu,
            evalArithGates_append_getD_of_lt _ _ _ _ _ hqv, hevqu, hevqv]
          simp only [p, evalArithGate, map_sub, hdm.2.2.1]
      | mul u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgsVal
        obtain ⟨ext0, hgsEq, hlen0, hval0, hcf0, hrLen0, hqLt0, hrInv0, hqEv0⟩ :=
          compileMultivarMonicDiv_mul_step h hmon hd zeroW hFullW hCoeffW xPowW origVals gsOut
            remTab quotW u v hvalOut h0W hhFW h0Ev hhFEv hhCLen hhC hxp hgsVal.1.1 hgsVal.1.2 hinv
        exact ⟨_, _, _, ext0, rfl, hgsEq, hlen0, hval0, fun h1 _ => hcf0 h1, hrLen0, hqLt0, hrInv0,
          hqEv0⟩
    obtain ⟨gsNext, rRow, qW, ext0, hrec, hgsNextEq, hext0Len, hvalNext, hcfNext, hrRowLen,
      hqWlt, hrRowInv, hqWEv⟩ := hstep
    have hprefNext : ∀ w < gsOut.length,
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gsNext).getD w 0 =
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gsOut).getD w 0 := fun w hw => by
      rw [hgsNextEq, evalArithGates_append,
        evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hw)]
    have hgsLeN : gsOut.length ≤ gsNext.length := by rw [hgsNextEq, List.length_append]; omega
    have hinvNext : ∀ u < (origVals ++ [p]).length,
        ((remTab ++ [rRow]).getD u []).length = d ∧
        (quotW ++ [qW]).getD u 0 < gsNext.length ∧
        (∀ j < d, ((remTab ++ [rRow]).getD u []).getD j 0 < gsNext.length ∧
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gsNext).getD
              (((remTab ++ [rRow]).getD u []).getD j 0) 0 =
            MvPolynomial.rename Fin.castSucc
              ((finLastEquiv R m ((origVals ++ [p]).getD u 0) %ₘ h).coeff j)) ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gsNext).getD
            ((quotW ++ [qW]).getD u 0) 0 =
          (finLastEquiv R m).symm (finLastEquiv R m ((origVals ++ [p]).getD u 0) /ₘ h) := by
      intro u hu
      simp only [List.length_append, List.length_singleton] at hu
      by_cases hlt : u < origVals.length
      · obtain ⟨hruL, hquL, hruI, hevqu⟩ := hinv u hlt
        rw [getD_append_left remTab [rRow] u [] (by omega),
          getD_append_left quotW [qW] u 0 (by omega),
          getD_append_left origVals [p] u 0 hlt]
        exact ⟨hruL, lt_of_lt_of_le hquL hgsLeN,
          fun j hj => ⟨lt_of_lt_of_le (hruI j hj).1 hgsLeN,
            by rw [hprefNext _ (hruI j hj).1, (hruI j hj).2]⟩,
          by rw [hprefNext _ hquL, hevqu]⟩
      · have hueq : u = origVals.length := by omega
        subst hueq
        rw [getD_append_right remTab [rRow] _ [] (by omega), hremLen, Nat.sub_self,
          getD_append_right quotW [qW] _ 0 (by omega), hquotLen, Nat.sub_self,
          getD_append_right origVals [p] _ 0 le_rfl, Nat.sub_self]
        exact ⟨hrRowLen, hqWlt, hrRowInv, hqWEv⟩
    obtain ⟨extRest, heqRest, hlenRest, hvalRest, hcfRest, hrLenRest, hqLenRest, hinvRest⟩ :=
      ih (origVals ++ [p]) gsNext (remTab ++ [rRow]) (quotW ++ [qW])
        (by simp [hremLen]) (by simp [hquotLen]) hvalNext
        (lt_of_lt_of_le h0W hgsLeN) (lt_of_lt_of_le h1W hgsLeN) (lt_of_lt_of_le hhFW hgsLeN)
        (by rw [hprefNext _ h0W, h0Ev]) (by rw [hprefNext _ h1W, h1Ev])
        (by rw [hprefNext _ hhFW, hhFEv])
        (fun j hj => ⟨lt_of_lt_of_le (hhC j hj).1 hgsLeN,
          by rw [hprefNext _ (hhC j hj).1, (hhC j hj).2]⟩)
        (fun j hj => ⟨lt_of_lt_of_le (hxp j hj).1 hgsLeN,
          by rw [hprefNext _ (hxp j hj).1, (hxp j hj).2]⟩)
        hinvNext (by simpa [List.length_append] using hgsVal.2)
    refine ⟨ext0 ++ extRest, by rw [hrec, heqRest, hgsNextEq, List.append_assoc], ?_,
      by simpa [hrec] using hvalRest, ?_,
      by simpa [hrec, evalArithGates, p] using hrLenRest,
      by simpa [hrec, evalArithGates, p] using hqLenRest,
      by simpa [hrec, evalArithGates, p] using hinvRest⟩
    · simp only [List.length_append, List.length_cons]
      have hmul : (6 * h.natDegree ^ 2 + 6 * h.natDegree + 10) * (gs.length + 1) =
          (6 * h.natDegree ^ 2 + 6 * h.natDegree + 10) +
            (6 * h.natDegree ^ 2 + 6 * h.natDegree + 10) * gs.length := by ring
      rw [hmul]; exact Nat.add_le_add hext0Len hlenRest
    · intro hcfO hcfAll
      rw [hrec]
      exact hcfRest (hcfNext hcfO (hcfAll g List.mem_cons_self))
        (fun x hx => hcfAll x (List.mem_cons_of_mem _ hx))

/-- **DJPS '21 Lemma 17 (Main Lemma — Ring-Universal Multivariate Monic Division):**
Over **every** commutative ring `R` (including `ℤ`, `𝔽_2`, and `RatFunc F`), given well-formed
circuits `Cg, Ch : ArithCircuit R (m + 1)` of sizes `s1, s2` where `h := finLastEquiv R m Ch.toMvPoly`
is monic of degree `d` in the last variable `x_m`, there exist well-formed circuits
`Cq, Cr : ArithCircuit R (m + 1)` computing `g /ₘ h` and `g %ₘ h` identically, each of size
`≤ 10 * (s1 + s2 + 1) * (d + 1)^2` (`O((s1 + s2) * (d + 1)^2)`), with **zero new constants**
(if `Cg` and `Ch` are constant-free, both `Cq` and `Cr` are constant-free). Handles `d = 0`,
`d = 1`, and `d ≥ 2` uniformly. -/
theorem djps21_lemma17_multivar_monic_div {R : Type*} [CommRing R] {m : Nat}
    (Cg Ch : ArithCircuit R (m + 1))
    (hWFg : Cg.WellFormed = true) (hWFh : Ch.WellFormed = true)
    (hmon : (finLastEquiv R m Ch.toMvPoly).Monic) :
    let d := (finLastEquiv R m Ch.toMvPoly).natDegree
    ∃ (Cq Cr : ArithCircuit R (m + 1)),
      Cq.WellFormed = true ∧ Cr.WellFormed = true ∧
      Cq.size ≤ 10 * (Cg.size + Ch.size + 1) * (d + 1) ^ 2 ∧
      Cr.size ≤ 10 * (Cg.size + Ch.size + 1) * (d + 1) ^ 2 ∧
      (circuitIsConstFree Cg → circuitIsConstFree Ch →
        circuitIsConstFree Cq ∧ circuitIsConstFree Cr) ∧
      Cq.toMvPoly = (finLastEquiv R m).symm
        (finLastEquiv R m Cg.toMvPoly /ₘ finLastEquiv R m Ch.toMvPoly) ∧
      Cr.toMvPoly = (finLastEquiv R m).symm
        (finLastEquiv R m Cg.toMvPoly %ₘ finLastEquiv R m Ch.toMvPoly) := by
  set h := finLastEquiv R m Ch.toMvPoly
  set d := h.natDegree
  by_cases hd0 : d = 0
  · have hh1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hd0
    refine ⟨Cg, ⟨[.const 0], 0⟩, hWFg, by simp [ArithCircuit.WellFormed, arithGatesValid, ArithGate.valid],
      by rw [hd0]; omega, by simp [ArithCircuit.size, hd0]; omega,
      fun hcg _ => ⟨hcg, fun g hg => by simp at hg; subst hg; exact Or.inr (Or.inl rfl)⟩, ?_, ?_⟩
    · rw [hh1, Polynomial.divByMonic_one, AlgEquiv.symm_apply_apply]
    · rw [hh1, Polynomial.modByMonic_one, map_zero]
      simp [ArithCircuit.toMvPoly, ArithCircuit.evalRing, evalArithGates, evalArithGate]
  · have hdPos : 0 < d := Nat.pos_of_ne_zero hd0
    simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWFg
    -- Step 1: Extract coefficients h_0, ..., h_{d-1} using ring-universal Lemma 61
    obtain ⟨hExLen, hExVal, hExCf, hExInv⟩ :=
      djps21_lemma61_ring_universal_coeff_extraction Ch d hWFh
    set resEx := compileExtractLastCoeff d [] [] Ch.gates
    set gs0 := resEx.1.map liftCastSuccGate
    have hgs0Val : arithGatesValid 0 gs0 = true := by rw [arithGatesValid_liftCastSucc]; exact hExVal
    set gs1 := gs0 ++ Ch.gates.map (shiftGate gs0.length)
    set hFullW := Ch.out + gs0.length
    have hWFh' := hWFh
    simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWFh'
    have hgs1Val : arithGatesValid 0 gs1 = true := by
      rw [arithGatesValid_append, hgs0Val, Bool.true_and, Nat.zero_add]
      simpa using (arithGatesValid_shift gs0.length 0 Ch.gates).trans hWFh'.1
    set zeroW := gs1.length
    set oneW := gs1.length + 1
    set xnW := gs1.length + 2
    set gs2 := gs1 ++ [.const 0, .const 1, .var (Fin.last m)]
    have hgs2Val : arithGatesValid 0 gs2 = true := by
      rw [arithGatesValid_append, hgs1Val, Bool.true_and]; simp [arithGatesValid, ArithGate.valid]
    have hgs2Cf : circuitIsConstFree Ch → arithGatesConstFree gs2 := by
      intro hCh g hg
      simp only [gs2, gs1, gs0, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hg
      rcases hg with (⟨g0, hg0, rfl⟩ | ⟨g0, hg0, rfl⟩) | rfl | rfl | rfl
      · exact liftCastSuccGate_constFree g0 (hExCf hCh g0 hg0)
      · exact shiftGate_constFree _ g0 (hCh g0 hg0)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · trivial
    have hvals1Len : (evalArithGates MvPolynomial.C MvPolynomial.X [] gs1).length = gs1.length := by
      simp [evalArithGates_length]
    have h0Ev2 : (evalArithGates MvPolynomial.C MvPolynomial.X [] gs2).getD zeroW 0 = 0 := by
      rw [evalArithGates_append]; simp only [evalArithGates, evalArithGate, List.append_assoc]
      rw [getD_append_right _ _ _ 0 (by omega), hvals1Len, Nat.sub_self]; simp
    have h1Ev2 : (evalArithGates MvPolynomial.C MvPolynomial.X [] gs2).getD oneW 0 = 1 := by
      rw [evalArithGates_append]; simp only [evalArithGates, evalArithGate, List.append_assoc]
      rw [getD_append_right _ _ _ 0 (by omega), hvals1Len,
        show gs1.length + 1 - gs1.length = 1 by omega]; simp
    have hxnEv2 : (evalArithGates MvPolynomial.C MvPolynomial.X [] gs2).getD xnW 0 =
        MvPolynomial.X (Fin.last m) := by
      rw [evalArithGates_append]; simp only [evalArithGates, evalArithGate, List.append_assoc]
      rw [getD_append_right _ _ _ 0 (by omega), hvals1Len,
        show gs1.length + 2 - gs1.length = 2 by omega]; rfl
    obtain ⟨extP, heqP, hlenP, hvalP, hcfP, hxpLen, hxpInv⟩ :=
      emitLastPowers_spec (R := R) oneW xnW d gs2 hgs2Val (by simp [gs2, oneW])
        (by simp [gs2, xnW]) h1Ev2 hxnEv2
    set resP := emitLastPowers oneW xnW d gs2
    have hgs0LeP : gs0.length ≤ resP.1.length := by
      rw [heqP, List.length_append]; simp [gs2, gs1]; omega
    have hpref2P : ∀ w < gs2.length,
        (evalArithGates MvPolynomial.C MvPolynomial.X [] resP.1).getD w 0 =
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs2).getD w 0 := fun w hw => by
      rw [heqP]; exact evalArithGates_append_getD_of_lt _ _ _ _ _ hw
    have hhFLt1 : hFullW < gs1.length := by
      simp only [gs1, hFullW, List.length_append, List.length_map]; have := hWFh'.2; omega
    have hhFEvP : (evalArithGates MvPolynomial.C MvPolynomial.X [] resP.1).getD hFullW 0 =
        (finLastEquiv R m).symm h := by
      rw [hpref2P _ (by simp only [gs2, List.length_append]; omega)]
      rw [show gs2 = gs1 ++ [.const 0, .const 1, .var (Fin.last m)] from rfl,
        evalArithGates_append_getD_of_lt _ _ _ _ _ hhFLt1,
        show gs1 = gs0 ++ Ch.gates.map (shiftGate gs0.length) from rfl, evalArithGates_append]
      have hlen0 : (evalArithGates MvPolynomial.C MvPolynomial.X [] gs0).length = gs0.length := by
        simp [evalArithGates_length]
      rw [← hlen0, evalArithGates_append_shift, getD_append_right _ _ _ 0 (by omega),
        show hFullW - (evalArithGates MvPolynomial.C MvPolynomial.X [] gs0).length = Ch.out by
          rw [hlen0]; omega]
      exact (AlgEquiv.symm_apply_apply (finLastEquiv R m) Ch.toMvPoly).symm
    set hCoeffW := (List.range d).map fun j => (resEx.2.getD Ch.out []).getD j 0
    have hhCLen : hCoeffW.length = d := by simp [hCoeffW]
    have hhCInv : ∀ j < d, hCoeffW.getD j 0 < resP.1.length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] resP.1).getD (hCoeffW.getD j 0) 0 =
          MvPolynomial.rename Fin.castSucc (h.coeff j) := by
      intro j hj
      have hget : hCoeffW.getD j 0 = (resEx.2.getD Ch.out []).getD j 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl
      rw [hget]
      obtain ⟨hlt, hev⟩ := hExInv j (by omega)
      have hlt0 : (resEx.2.getD Ch.out []).getD j 0 < gs0.length := by simpa [gs0] using hlt
      refine ⟨lt_of_lt_of_le hlt0 hgs0LeP, ?_⟩
      have hPfrom0 : resP.1 = gs0 ++ (Ch.gates.map (shiftGate gs0.length) ++
          [.const 0, .const 1, .var (Fin.last m)] ++ extP) := by
        rw [heqP]; simp [gs2, gs1, List.append_assoc]
      rw [hPfrom0, evalArithGates_append_getD_of_lt _ _ _ _ _ hlt0,
        show gs0 = resEx.1.map liftCastSuccGate from rfl, evalArithGates_liftCastSucc,
        list_map_getD_lt _ _ _ 0 0 (by simp [evalArithGates_length]; exact hlt), hev]
    -- Step 4: Compile Cg.gates into quotient and remainder-coefficient wires
    obtain ⟨extM, heqM, hlenM, hvalM, hcfM, _, _, hinvM⟩ :=
      compileMultivarMonicDivGates_spec h hmon hdPos zeroW oneW hFullW hCoeffW resP.2 [] resP.1 [] []
        Cg.gates rfl rfl hvalP (by rw [heqP, List.length_append]; simp [gs2, zeroW]; omega)
        (by rw [heqP, List.length_append]; simp [gs2, oneW]; omega)
        (by rw [heqP, List.length_append]; simp only [gs2, List.length_append]; omega)
        (by rw [hpref2P _ (by simp [gs2, zeroW]), h0Ev2])
        (by rw [hpref2P _ (by simp [gs2, oneW]), h1Ev2])
        hhFEvP hhCLen hhCInv hxpLen hxpInv (fun _ hi => nomatch hi) hWFg.1
    set resM := compileMultivarMonicDivGates d zeroW oneW hFullW hCoeffW resP.2 resP.1 [] [] Cg.gates
    have hCgOut : Cg.out < (evalArithGates MvPolynomial.C MvPolynomial.X [] Cg.gates).length := by
      simpa [evalArithGates_length] using hWFg.2
    obtain ⟨hremOutLen, hqOutLt, hremOutInv, hqOutEv⟩ := hinvM Cg.out hCgOut
    -- Step 5: Reconstruct single-output remainder wire from resM.2.1[Cg.out]
    obtain ⟨extR, heqR, hlenR, hvalR, hcfR, hrOutLt, hrOutEv⟩ :=
      emitPolyReconstruct_spec resP.2 (resM.2.1.getD Cg.out []) resM.1 hvalM
        (fun j hj => (hremOutInv j (by omega)).1)
        (fun j hj => by
          rw [heqM, List.length_append]
          exact Nat.lt_of_lt_of_le (hxpInv j (by omega)).1 (Nat.le_add_right _ _))
    set resR := emitPolyReconstruct resP.2 (resM.2.1.getD Cg.out []) resM.1
    have hresPLen : resP.1.length ≤ (d + 1) ^ 2 * Ch.size + Ch.size + d + 3 := by
      rw [heqP, List.length_append]; simp only [gs2, gs1, gs0, List.length_append, List.length_map,
        List.length_cons, List.length_nil]
      change resEx.1.length + Ch.size + 3 + extP.length ≤ _
      omega
    have hresMLen : resM.1.length + (2 * d + 1) ≤ 10 * (Cg.size + Ch.size + 1) * (d + 1) ^ 2 := by
      rw [heqM, List.length_append]
      have hM : extM.length ≤ (6 * d ^ 2 + 6 * d + 10) * Cg.size := hlenM
      have hbd := lemma17_size_budget Cg.size Ch.size d
      omega
    refine ⟨⟨resM.1, resM.2.2.getD Cg.out 0⟩, ⟨resR.1, resR.2⟩,
      Bool.and_eq_true_iff.mpr ⟨hvalM, decide_eq_true hqOutLt⟩,
      Bool.and_eq_true_iff.mpr ⟨hvalR, decide_eq_true hrOutLt⟩,
      by change resM.1.length ≤ _; omega,
      by change resR.1.length ≤ _; rw [heqR, List.length_append]
         have : extR.length ≤ 2 * d + 1 := by rw [show d = h.natDegree from rfl, ← hremOutLen]; exact hlenR
         omega,
      fun hcg hch => ⟨hcfM (hcfP (hgs2Cf hch)) hcg, hcfR (hcfM (hcfP (hgs2Cf hch)) hcg)⟩,
      hqOutEv, ?_⟩
    change (evalArithGates MvPolynomial.C MvPolynomial.X [] resR.1).getD resR.2 0 = _
    rw [hrOutEv, hremOutLen]
    have hsumEq : (∑ j ∈ Finset.range d,
        (evalArithGates MvPolynomial.C MvPolynomial.X [] resM.1).getD
          ((resM.2.1.getD Cg.out []).getD j 0) 0 *
        (evalArithGates MvPolynomial.C MvPolynomial.X [] resM.1).getD (resP.2.getD j 0) 0) =
        ∑ j ∈ Finset.range d,
          MvPolynomial.rename Fin.castSucc ((finLastEquiv R m Cg.toMvPoly %ₘ h).coeff j) *
            MvPolynomial.X (Fin.last m) ^ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd : j < d := Finset.mem_range.mp hj
      rw [(hremOutInv j hjd).2, heqM, evalArithGates_append_getD_of_lt _ _ _ _ _ (hxpInv j hjd).1,
        (hxpInv j hjd).2]; rfl
    rw [hsumEq]
    apply (finLastEquiv R m).injective
    rw [AlgEquiv.apply_symm_apply, map_sum]
    have hmap : (∑ j ∈ Finset.range d,
        (finLastEquiv R m) (MvPolynomial.rename Fin.castSucc
          ((finLastEquiv R m Cg.toMvPoly %ₘ h).coeff j) * MvPolynomial.X (Fin.last m) ^ j)) =
        ∑ j ∈ Finset.range d,
          Polynomial.C ((finLastEquiv R m Cg.toMvPoly %ₘ h).coeff j) * Polynomial.X ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, finLastEquiv_X_last, ← finLastEquiv_symm_C, AlgEquiv.apply_symm_apply]
    rw [hmap, show d = (d - 1) + 1 by omega]
    have hremDeg : (finLastEquiv R m Cg.toMvPoly %ₘ h).natDegree ≤ d - 1 := by
      by_cases h0 : finLastEquiv R m Cg.toMvPoly %ₘ h = 0
      · simp [h0]
      · have : Nontrivial (MvPolynomial (Fin m) R) := by
          by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
          have : Subsingleton (MvPolynomial (Fin m) R) := hnt
          have hh0 : h = 0 := Polynomial.ext fun _ => Subsingleton.elim _ _
          have hd0' : h.natDegree = 0 := by rw [hh0, Polynomial.natDegree_zero]
          exact absurd hd0' hd0
        have hlt := Polynomial.degree_modByMonic_lt (finLastEquiv R m Cg.toMvPoly) hmon
        rw [Polynomial.degree_eq_natDegree h0, monic_degree_eq_natDegree hmon] at hlt
        have hltNat : (finLastEquiv R m Cg.toMvPoly %ₘ h).natDegree < d :=
          WithBot.coe_lt_coe.mp hlt
        exact Nat.le_sub_one_of_lt hltNat
    exact (poly_eq_sum_range_of_natDegree_le _ hremDeg).symm

end PNP.DJPS21DivisionEliminationCore
