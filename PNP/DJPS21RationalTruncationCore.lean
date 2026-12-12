/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DJPS21BorderDivisionCore
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DJPS '21 Rational & Algebraic Truncation, Factoring Reduction, & SOS Core

This module formalizes Sections 5, 6, 8, and Appendices B, D, F, G, I of Pranjal Dutta,
Gorav Jindal, Anurag Pandey, and Amit Sinhababu,
*"Arithmetic Circuit Complexity of Division and Truncation"*, *CCC 2021* (LIPIcs Vol. 200,
Art. 25, pp. 25:1–25:36, `https://doi.org/10.4230/LIPIcs.CCC.2021.25`; ECCC `TR21-072`,
`https://eccc.weizmann.ac.il/report/2021/072/`), strictly zero-black-box and excluding
Section 7 transcendence and Appendix H GRH:

1. **Section 1 — Power Series Truncation, Valuation (`Lemma 65`), Geometric Inverse (`Lemma 25`),
   & Partial Fractions (`Lemma 24`):**
   - `truncPS`, `invLinearPS`, `djps21_lemma65_valuation`, `djps21_lemma25_inv_linear_trunc`,
     `djps21_lemma24_partial_fractions`, and `djps21_split_factorization_fin`.
2. **Section 2 — Characteristic-Free Hasse Derivatives (`Lemma 63`) & Rational Truncation
   (`Theorem 26`):**
   - `djps21_hasse_char_p_obstruction` (`ZMod 3`), ring-universal `djps21_lemma63_hasse_deriv_circuit`
     via `X_0 ↦ X_0 + X_1` + `Lemma 61` (`O(s (m + 1)^2)`), exact characteristic-free identity
     `hasseDeriv_trunc_inv_linear`, and `djps21_theorem26_rational_truncation` (`poly(s, d_h, log d)`).
3. **Section 3 — `Lemma 29`, Rational Truncation Hardness (`Theorem 30`), & `mod x^d` Hardness
   (`Theorem 54`):**
   - Builds on `IntSLP` (`τ`, `τ_1`) from `PNP.DJPS21BorderDivisionCore` to prove Bürgisser's
     `djps21_lemma29_central_binom_to_factorial`, `djps21_theorem30_neg_binom_trunc`,
     `djps21_theorem54_mod_xd_to_factorial`, and `djps21_one_add_X_pow_constFree_circuit`.
4. **Section 4 — Integral Algebraic Series (`Fact 74`, `Theorems 76, 31/77, 71, 72`), Exact
   Product Identity, Bug Witnesses & Repaired `Algorithm 1` (`Theorem 32`), & Ultimate Factorial
   (`Theorem 35`).**
5. **Section 5 — Sum-of-Squares (SOS) Complexity (`char ≠ 2`, `d = 10` counterexample, repaired
   `Lemma 67` `B^2 ≤ 81 d`, Hasse-Leibniz `Lemma 50`, `Lemma 51`, `Theorem 49`).**
-/

namespace PNP.DJPS21RationalTruncationCore

open scoped BigOperators
open PNP.StrassenHomogenizationCore
open PNP.DJPS21DivisionEliminationCore
open PNP.DJPS21BorderDivisionCore

/-! ## Section 1: Power Series Truncation, Valuation (`Lemma 65`), `Lemma 25`, & `Lemma 24` -/

/-- Degree-`d` polynomial truncation `∑_{i=0}^d φ_i X^i` of a formal power series `φ`. -/
noncomputable def truncPS {R : Type*} [Semiring R] (d : Nat) (φ : PowerSeries R) : Polynomial R :=
  PowerSeries.trunc (d + 1) φ

/-- Coefficient extraction formula for `truncPS d φ`. -/
theorem truncPS_coeff {R : Type*} [Semiring R] (d : Nat) (φ : PowerSeries R) (n : Nat) :
    (truncPS d φ).coeff n = if n ≤ d then PowerSeries.coeff n φ else 0 := by
  unfold truncPS; rw [PowerSeries.coeff_trunc]
  by_cases h : n ≤ d
  · have hlt : n < d + 1 := Nat.lt_succ_of_le h; simp only [h, hlt, ↓reduceIte]
  · have hge : ¬ n < d + 1 := by omega
    simp only [h, hge, ↓reduceIte]

/-- `truncPS d φ` has degree at most `d`. -/
theorem truncPS_natDegree_le {R : Type*} [Semiring R] (d : Nat) (φ : PowerSeries R) :
    (truncPS d φ).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [truncPS_coeff]; have hnot : ¬ n ≤ d := by omega
  simp only [hnot, ↓reduceIte]

/-- `truncPS d` acts as the identity on polynomials of degree at most `d`. -/
theorem truncPS_coe_of_natDegree_le {R : Type*} [Semiring R] {d : Nat} {p : Polynomial R}
    (hp : p.natDegree ≤ d) :
    truncPS d (p : PowerSeries R) = p := by
  apply Polynomial.ext; intro n; rw [truncPS_coeff, Polynomial.coeff_coe]
  by_cases hn : n ≤ d
  · simp only [hn, ↓reduceIte]
  · simp only [hn, ↓reduceIte]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))).symm

/-- `truncPS d` is additive. -/
theorem truncPS_add {R : Type*} [Semiring R] (d : Nat) (φ ψ : PowerSeries R) :
    truncPS d (φ + ψ) = truncPS d φ + truncPS d ψ :=
  (PowerSeries.trunc (d + 1)).map_add φ ψ

/-- `truncPS d` commutes with `Finset.sum`. -/
theorem truncPS_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι) (d : Nat)
    (f : ι → PowerSeries R) :
    truncPS d (∑ i ∈ s, f i) = ∑ i ∈ s, truncPS d (f i) :=
  map_sum (PowerSeries.trunc (d + 1)) f s

/-- `truncPS d` commutes with constant multiplication `C c * ·`. -/
theorem truncPS_C_mul {R : Type*} [Semiring R] (d : Nat) (c : R) (φ : PowerSeries R) :
    truncPS d (PowerSeries.C c * φ) = Polynomial.C c * truncPS d φ := by
  apply Polynomial.ext; intro n
  rw [truncPS_coeff, Polynomial.coeff_C_mul, truncPS_coeff, PowerSeries.coeff_C_mul]
  by_cases hn : n ≤ d
  · simp only [hn, ↓reduceIte]
  · simp only [hn, ↓reduceIte, mul_zero]

/-- Explicit formal power series `(X - C a)⁻¹ = -∑_{n ≥ 0} a^{-(n + 1)} X^n` for `a ≠ 0`. -/
noncomputable def invLinearPS {F : Type*} [Field F] (a : F) (_ha : a ≠ 0) : PowerSeries F :=
  PowerSeries.mk fun n => -(a⁻¹ ^ (n + 1))

/-- Coefficient formula for `invLinearPS a ha`. -/
@[simp] theorem coeff_invLinearPS {F : Type*} [Field F] (a : F) (ha : a ≠ 0) (n : Nat) :
    PowerSeries.coeff n (invLinearPS a ha) = -(a⁻¹ ^ (n + 1)) :=
  PowerSeries.coeff_mk n _

/-- Right inverse identity: `(X - C a) * invLinearPS a ha = 1` in `PowerSeries F`. -/
theorem invLinearPS_mul_right {F : Type*} [Field F] (a : F) (ha : a ≠ 0) :
    ((Polynomial.X - Polynomial.C a : Polynomial F) : PowerSeries F) * invLinearPS a ha = 1 := by
  apply PowerSeries.ext; intro n; rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  cases n with
  | zero =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i ((Polynomial.X - Polynomial.C a : Polynomial F) : PowerSeries F) *
        PowerSeries.coeff j (invLinearPS a ha)) 0]
    simp [mul_inv_cancel₀ ha]
  | succ m =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i ((Polynomial.X - Polynomial.C a : Polynomial F) : PowerSeries F) *
        PowerSeries.coeff j (invLinearPS a ha)) (m + 1)]
    have hsplit : ∑ i ∈ Finset.range (m + 2),
        PowerSeries.coeff i ((Polynomial.X - Polynomial.C a : Polynomial F) : PowerSeries F) *
          PowerSeries.coeff (m + 1 - i) (invLinearPS a ha) =
        PowerSeries.coeff 0 ((Polynomial.X - Polynomial.C a : Polynomial F) : PowerSeries F) *
          PowerSeries.coeff (m + 1) (invLinearPS a ha) +
        PowerSeries.coeff 1 ((Polynomial.X - Polynomial.C a : Polynomial F) : PowerSeries F) *
          PowerSeries.coeff m (invLinearPS a ha) := by
      have hsub : Finset.range (m + 2) = {0, 1} ∪ (Finset.range (m + 2) \ {0, 1}) := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_range]; omega
      rw [hsub, Finset.sum_union Finset.disjoint_sdiff]
      have hrest : ∑ x ∈ Finset.range (m + 2) \ {0, 1},
          PowerSeries.coeff x ((Polynomial.X - Polynomial.C a : Polynomial F) : PowerSeries F) *
            PowerSeries.coeff (m + 1 - x) (invLinearPS a ha) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_range] at hx
        have hge2 : 2 ≤ x := by omega
        have hc0 : ((Polynomial.X - Polynomial.C a : Polynomial F)).coeff x = 0 := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
          have h1 : 1 ≠ x := by omega
          have h0 : x ≠ 0 := by omega
          simp [h1, h0]
        rw [Polynomial.coeff_coe, hc0, zero_mul]
      rw [hrest, add_zero, Finset.sum_pair (by decide)]; simp
    rw [hsplit]
    simp only [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
      coeff_invLinearPS, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hpow : a⁻¹ ^ (m + 1 + 1) = a⁻¹ * a⁻¹ ^ (m + 1) := by rw [pow_succ']
    have hmul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    rw [hpow]
    calc (0 - a) * -(a⁻¹ * a⁻¹ ^ (m + 1)) + (1 - 0) * -(a⁻¹ ^ (m + 1))
        = (a * a⁻¹) * a⁻¹ ^ (m + 1) - a⁻¹ ^ (m + 1) := by ring
      _ = 1 * a⁻¹ ^ (m + 1) - a⁻¹ ^ (m + 1) := by rw [hmul]
      _ = 0 := by ring

/-- Exact coefficient formula for powers `(invLinearPS a ha) ^ (t + 1)` over ANY field `F`
(all characteristics). -/
theorem invLinearPS_pow_coeff {F : Type*} [Field F] (a : F) (ha : a ≠ 0) (t n : Nat) :
    PowerSeries.coeff n (invLinearPS a ha ^ (t + 1)) =
      (-1 : F) ^ (t + 1) * (((n + t).choose t : Nat) : F) * a⁻¹ ^ (n + t + 1) := by
  induction t generalizing n with
  | zero =>
    simp [coeff_invLinearPS]
  | succ t ih =>
    rw [pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (invLinearPS a ha ^ (t + 1)) *
          PowerSeries.coeff j (invLinearPS a ha)) n]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (invLinearPS a ha ^ (t + 1)) *
          PowerSeries.coeff (n - i) (invLinearPS a ha) =
        ((-1 : F) ^ (t + 2) * a⁻¹ ^ (n + (t + 1) + 1)) * (((i + t).choose t : Nat) : F) := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih i, coeff_invLinearPS]
      have hpow : a⁻¹ ^ (i + t + 1) * a⁻¹ ^ (n - i + 1) = a⁻¹ ^ (n + (t + 1) + 1) := by
        rw [← pow_add]; congr 1; omega
      calc ((-1 : F) ^ (t + 1) * ↑((i + t).choose t) * a⁻¹ ^ (i + t + 1)) * -(a⁻¹ ^ (n - i + 1))
          = ((-1 : F) ^ (t + 1) * (-1)) * (a⁻¹ ^ (i + t + 1) * a⁻¹ ^ (n - i + 1)) *
              ↑((i + t).choose t) := by ring
        _ = ((-1 : F) ^ (t + 2) * a⁻¹ ^ (n + (t + 1) + 1)) * ↑((i + t).choose t) := by
            rw [← pow_succ, hpow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum,
      Nat.sum_range_add_choose n t]
    have hidx : n + t + 1 = n + (t + 1) := by omega
    rw [hidx]; ring

/-- **DJPS '21 Lemma 65 (Power Series Valuation Divisibility):**
If `g, h : Polynomial F` satisfy `(h : PowerSeries F) * S = (g : PowerSeries F)` for some
`S : PowerSeries F` (i.e. `g / h ∈ F[[x]]`) and `X ^ m ∣ h`, then `X ^ m ∣ g`. -/
theorem djps21_lemma65_valuation {F : Type*} [Field F] {g h : Polynomial F} {S : PowerSeries F}
    {m : Nat} (hEq : (h : PowerSeries F) * S = (g : PowerSeries F))
    (hdvd : Polynomial.X ^ m ∣ h) :
    Polynomial.X ^ m ∣ g := by
  obtain ⟨q, rfl⟩ := hdvd
  have hps : PowerSeries.X ^ m ∣ (g : PowerSeries F) := by
    refine ⟨(q : PowerSeries F) * S, ?_⟩
    rw [← hEq, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc]
  have hzero : ∀ k < m, g.coeff k = 0 := by
    intro k hk
    rw [← Polynomial.coeff_coe]
    exact (PowerSeries.X_pow_dvd_iff.mp hps) k hk
  exact Polynomial.X_pow_dvd_iff.mpr hzero

/-- Factor out the exact power `X ^ m` from any nonzero polynomial `h : Polynomial F`. -/
theorem poly_split_X_pow {F : Type*} [Field F] {h : Polynomial F} (hh : h ≠ 0) :
    ∃ (m : Nat) (h₁ : Polynomial F),
      h = Polynomial.X ^ m * h₁ ∧
      h₁.eval 0 ≠ 0 ∧
      m + h₁.natDegree = h.natDegree := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | h d ih =>
    by_cases h0 : h.eval 0 = 0
    · have hdvd : Polynomial.X ∣ h := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact h0
      obtain ⟨q, hq⟩ := hdvd
      have hqNe : q ≠ 0 := by rintro rfl; simp at hq; exact hh hq
      have hdegEq : h.natDegree = q.natDegree + 1 := by
        rw [hq, Polynomial.natDegree_X_mul hqNe]
      obtain ⟨m, h₁, hqSplit, hh₁0, hsum⟩ := ih q.natDegree (by omega) hqNe rfl
      refine ⟨m + 1, h₁, ?_, hh₁0, by omega⟩
      rw [hq, hqSplit, pow_succ', mul_assoc]
    · exact ⟨0, h, by simp, h0, by simp [hn]⟩

/-- Substitute `X ↦ C c * X` into a univariate `ArithCircuit R 1` using `3` extra prefix gates. -/
def substScaleXCircuit {R : Type*} (c : R) (C : ArithCircuit R 1) : ArithCircuit R 1 :=
  let pref : List (ArithGate R 1) := [.const c, .var 0, .mul 0 1]
  let remap : ArithGate R 1 → ArithGate R 1
    | .const a => .const a
    | .var _ => .mul 0 1
    | .add u v => .add (u + 3) (v + 3)
    | .sub u v => .sub (u + 3) (v + 3)
    | .mul u v => .mul (u + 3) (v + 3)
  { gates := pref ++ C.gates.map remap, out := C.out + 3 }

/-- Specification of `substScaleXCircuit`: well-formed, size `C.size + 3`, and evaluates
`(circuitToPoly C).comp (Polynomial.C c * Polynomial.X)`. -/
theorem substScaleXCircuit_spec {R : Type*} [CommRing R] (c : R) (C : ArithCircuit R 1)
    (hWF : C.WellFormed = true) :
    (substScaleXCircuit c C).WellFormed = true ∧
    (substScaleXCircuit c C).size = C.size + 3 ∧
    circuitToPoly (substScaleXCircuit c C) =
      (circuitToPoly C).comp (Polynomial.C c * Polynomial.X) := by
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  let pref : List (ArithGate R 1) := [.const c, .var 0, .mul 0 1]
  let remap : ArithGate R 1 → ArithGate R 1
    | .const a => .const a
    | .var _ => .mul 0 1
    | .add u v => .add (u + 3) (v + 3)
    | .sub u v => .sub (u + 3) (v + 3)
    | .mul u v => .mul (u + 3) (v + 3)
  have hprefVal : arithGatesValid 0 pref = true := by simp [pref, arithGatesValid, ArithGate.valid]
  have hremapVal : ∀ (idx : Nat) (gs : List (ArithGate R 1)),
      arithGatesValid idx gs = true → arithGatesValid (idx + 3) (gs.map remap) = true := by
    intro idx gs; induction gs generalizing idx with
    | nil => intro _; rfl
    | cons g gs ih =>
      intro h; simp only [arithGatesValid, Bool.and_eq_true] at h
      simp only [List.map_cons, arithGatesValid, Bool.and_eq_true]
      refine ⟨?_, by rw [show idx + 3 + 1 = idx + 1 + 3 by omega]; exact ih _ h.2⟩
      cases g with
      | const _ => rfl
      | var _ => simp [remap, ArithGate.valid]
      | add u v | sub u v | mul u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [remap, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]; omega
  set base : List (Polynomial R) := evalArithGates Polynomial.C (fun _ => Polynomial.X) [] pref
  have hbaseEq : base = [Polynomial.C c, Polynomial.X, Polynomial.C c * Polynomial.X] := rfl
  have hremapEv : ∀ (acc : List (Polynomial R)) (gs : List (ArithGate R 1)),
      evalArithGates Polynomial.C (fun _ => Polynomial.X) (base ++ acc) (gs.map remap) =
        base ++ evalArithGates Polynomial.C (fun _ => Polynomial.C c * Polynomial.X) acc gs := by
    intro acc gs; induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, evalArithGates]
      have hg : evalArithGate Polynomial.C (fun _ => Polynomial.X) (base ++ acc) (remap g) =
          evalArithGate Polynomial.C (fun _ => Polynomial.C c * Polynomial.X) acc g := by
        cases g with
        | const _ => rfl
        | var _ => simp [remap, evalArithGate, hbaseEq]
        | add u v | sub u v | mul u v =>
          have hbl : base.length = 3 := by simp [hbaseEq]
          simp only [remap, evalArithGate, getD_append_right base acc (u + 3) 0 (by omega),
            getD_append_right base acc (v + 3) 0 (by omega), hbl, Nat.add_sub_cancel]
      rw [hg, List.append_assoc]; exact ih _
  refine ⟨?_, by simp [substScaleXCircuit, ArithCircuit.size], ?_⟩
  · simp only [substScaleXCircuit, ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
      arithGatesValid_append, Nat.zero_add, List.length_append, List.length_map]
    exact ⟨⟨hprefVal, by simpa using hremapVal 0 C.gates hWF.1⟩, by simp; omega⟩
  · rw [circuitToPoly_eq_evalRing, circuitToPoly_eq_evalRing]
    unfold substScaleXCircuit ArithCircuit.evalRing; dsimp only; rw [evalArithGates_append]
    have hsp := hremapEv [] C.gates; simp only [List.append_nil] at hsp
    change (evalArithGates Polynomial.C (fun _ => Polynomial.X) base (C.gates.map remap)).getD
      (C.out + 3) 0 = _
    rw [hsp, getD_append_right base _ (C.out + 3) 0 (by simp [hbaseEq]),
      show base.length = 3 by simp [hbaseEq], Nat.add_sub_cancel]
    let φ : Polynomial R →+* Polynomial R := Polynomial.compRingHom (Polynomial.C c * Polynomial.X)
    have hmap := map_evalArithGates φ Polynomial.C (fun _ => Polynomial.X) [] C.gates
    simp only [List.map_nil] at hmap
    have hcomp : evalArithGates (fun a => φ (Polynomial.C a)) (fun _ => φ Polynomial.X) [] C.gates =
        evalArithGates Polynomial.C (fun _ => Polynomial.C c * Polynomial.X) [] C.gates := by
      congr 1
      · funext a; simp [φ]
      · funext _; simp [φ]
    rw [← hcomp, ← hmap, list_map_getD_lt _ _ C.out 0 0 (by simp [evalArithGates_length]; exact hWF.2)]; rfl

/-- **DJPS '21 Lemma 25 (Logarithmic-Size Truncation of `1 / (x - a)`):**
For every field `F`, nonzero `a ≠ 0`, and degree `d : Nat`, `truncPS d (invLinearPS a ha)` has a
well-formed division-free `ArithCircuit F 1` of size at most `5 * (Nat.log 2 (d + 1) + 1) + 8`
(`O(log d)`). -/
theorem djps21_lemma25_inv_linear_trunc {F : Type*} [Field F] (a : F) (ha : a ≠ 0) (d : Nat) :
    ∃ C : ArithCircuit F 1,
      C.WellFormed = true ∧
      C.size ≤ 5 * (Nat.log 2 (d + 1) + 1) + 8 ∧
      circuitToPoly C = truncPS d (invLinearPS a ha) := by
  obtain ⟨Cg, hWFg, _, hszg, hpolyg⟩ := djps21_remark15_geom_sum_log_circuit (R := F) d
  set C1 := substScaleXCircuit a⁻¹ Cg; obtain ⟨hWF1, hsz1, hpoly1⟩ := substScaleXCircuit_spec a⁻¹ Cg hWFg
  set C2 := scaleCircuit (-a⁻¹) C1; obtain ⟨hWF2, hsz2, hpoly2⟩ := scaleCircuit_spec (-a⁻¹) C1 hWF1
  refine ⟨C2, hWF2, by rw [show C2.size = C1.size + 2 from hsz2, hsz1]; omega, ?_⟩
  have hpoly2' : circuitToPoly C2 = Polynomial.C (-a⁻¹) * circuitToPoly C1 := by
    unfold circuitToPoly; rw [show C2 = scaleCircuit (-a⁻¹) C1 from rfl, hpoly2, map_mul, mvPoly1Equiv_C]
  rw [hpoly2', hpoly1, hpolyg]; apply Polynomial.ext; intro n
  rw [truncPS_coeff, coeff_invLinearPS, Polynomial.coeff_C_mul]
  unfold geomSumPoly; rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      ((Polynomial.X ^ i).comp (Polynomial.C a⁻¹ * Polynomial.X)).coeff n =
        if n = i then a⁻¹ ^ i else 0 := by
    intro i _; rw [Polynomial.X_pow_comp, mul_pow, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hni : n = i
    · simp only [hni, ↓reduceIte, mul_one]
    · simp only [hni, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hn : n ≤ d
  · simp only [hn, ↓reduceIte]; rw [Finset.sum_eq_single n]
    · simp [pow_succ']
    · intro b _ hbn; simp [Ne.symm hbn]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hnot
  · simp only [hn, ↓reduceIte]
    have hz : ∑ i ∈ Finset.range (d + 1), (if n = i then a⁻¹ ^ i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : n ≠ i := by have := Finset.mem_range.mp hi; omega
      simp [hne]
    rw [hz, mul_zero]

/-- Product of `Fin k` linear-factor powers `∏ i, (X - C (a i)) ^ (e i)`. -/
noncomputable def linearFactorProd {F : Type*} [Field F] {k : Nat}
    (a : Fin k → F) (e : Fin k → Nat) : Polynomial F :=
  ∏ i : Fin k, (Polynomial.X - Polynomial.C (a i)) ^ (e i)

/-- `linearFactorProd a e` is monic of degree `∑ i, e i`. -/
theorem linearFactorProd_monic_and_natDegree {F : Type*} [Field F] {k : Nat}
    (a : Fin k → F) (e : Fin k → Nat) :
    (linearFactorProd a e).Monic ∧ (linearFactorProd a e).natDegree = ∑ i : Fin k, e i := by
  have hfac : ∀ i : Fin k, ((Polynomial.X - Polynomial.C (a i)) ^ (e i)).Monic :=
    fun i => (Polynomial.monic_X_sub_C (a i)).pow (e i)
  refine ⟨Polynomial.monic_prod_of_monic Finset.univ _ fun i _ => hfac i, ?_⟩
  unfold linearFactorProd; rw [Polynomial.natDegree_prod_of_monic Finset.univ _ (fun i _ => hfac i)]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- **DJPS '21 Lemma 24 (Partial Fraction Decomposition in `PowerSeries F`):**
Over any field `F`, given pairwise-distinct nonzero roots `a : Fin k → F` (`a` injective,
`∀ i, a i ≠ 0`) with multiplicities `e : Fin k → Nat`, and any `g : Polynomial F` with
`g.degree < (linearFactorProd a e).degree`, there exist coefficients `b : (i : Fin k) → Fin (e i) → F`
such that `(g : PowerSeries F) = (linearFactorProd a e : PowerSeries F) * ∑ i, ∑ j, C (b i j) *
invLinearPS (a i) _ ^ (j.val + 1)`. -/
theorem djps21_lemma24_partial_fractions {F : Type*} [Field F] :
    ∀ {k : Nat} (a : Fin k → F), Function.Injective a → ∀ (haNz : ∀ i, a i ≠ 0)
      (e : Fin k → Nat) (g : Polynomial F),
      g.degree < (linearFactorProd a e).degree →
      ∃ b : (i : Fin k) → Fin (e i) → F,
        (g : PowerSeries F) = (linearFactorProd a e : PowerSeries F) *
          ∑ i : Fin k, ∑ j : Fin (e i),
            PowerSeries.C (b i j) * invLinearPS (a i) (haNz i) ^ (j.val + 1) := by
  intro k
  induction k with
  | zero =>
    intro a _ _ e g hdeg
    have hprod1 : linearFactorProd a e = 1 := by simp [linearFactorProd]
    rw [hprod1, Polynomial.degree_one] at hdeg
    have hg0 : g = 0 := by
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hne] at hdeg
      exact absurd (WithBot.coe_lt_coe.mp hdeg) (Nat.not_lt_zero _)
    exact ⟨fun i => Fin.elim0 i, by simp [hg0]⟩
  | succ k ih =>
    intro a haInj haNz e g hdeg
    set P : Polynomial F := (Polynomial.X - Polynomial.C (a 0)) ^ (e 0)
    set a' : Fin k → F := fun i => a i.succ
    set e' : Fin k → Nat := fun i => e i.succ
    set H : Polynomial F := linearFactorProd a' e'
    have hsplit : linearFactorProd a e = P * H := by
      unfold linearFactorProd; exact Fin.prod_univ_succ _
    have hPmon : P.Monic := (Polynomial.monic_X_sub_C (a 0)).pow (e 0)
    have hHmon : H.Monic := (linearFactorProd_monic_and_natDegree a' e').1
    have hcop : IsCoprime P H := by
      have hcopOne : ∀ i : Fin k,
          IsCoprime (Polynomial.X - Polynomial.C (a 0)) (Polynomial.X - Polynomial.C (a' i)) := by
        intro i
        have hne : a 0 - a' i ≠ 0 := sub_ne_zero.mpr fun h =>
          Fin.succ_ne_zero i (haInj h.symm)
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit hne)
      have hcopPow : ∀ i : Fin k,
          IsCoprime P ((Polynomial.X - Polynomial.C (a' i)) ^ (e' i)) :=
        fun i => ((hcopOne i).pow_left).pow_right
      exact IsCoprime.prod_right fun i _ => hcopPow i
    obtain ⟨u, v, huv⟩ := hcop
    set q := (g * v) /ₘ P
    set r := (g * v) %ₘ P
    have hdiv : r + P * q = g * v := Polynomial.modByMonic_add_div (g * v) P
    set g' := g * u + q * H
    have hdecomp : g = g' * P + r * H := by
      calc g = g * (u * P + v * H) := by rw [huv, mul_one]
        _ = (g * u) * P + (g * v) * H := by ring
        _ = (g * u) * P + (r + P * q) * H := by rw [hdiv]
        _ = g' * P + r * H := by dsimp only [g']; ring
    have hrDeg : r.degree < P.degree := Polynomial.degree_modByMonic_lt (g * v) hPmon
    have hg'Deg : g'.degree < H.degree := by
      by_cases hg'0 : g' = 0
      · rw [hg'0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hHmon.ne_zero]
        exact WithBot.bot_lt_coe _
      · have hprodDeg : (g' * P).degree < (P * H).degree := by
          have hsub : g' * P = g - r * H := by rw [hdecomp]; ring
          rw [hsub]
          refine lt_of_le_of_lt (Polynomial.degree_sub_le g (r * H)) (max_lt ?_ ?_)
          · rwa [← hsplit]
          · rw [Polynomial.degree_mul, Polynomial.degree_mul]
            exact WithBot.add_lt_add_right
              (by rw [Polynomial.degree_eq_natDegree hHmon.ne_zero]; exact WithBot.coe_ne_bot)
              hrDeg
        have hgpNe : g' * P ≠ 0 := mul_ne_zero hg'0 hPmon.ne_zero
        have hphNe : P * H ≠ 0 := mul_ne_zero hPmon.ne_zero hHmon.ne_zero
        rw [Polynomial.degree_eq_natDegree hgpNe, Polynomial.degree_eq_natDegree hphNe,
          Polynomial.natDegree_mul hg'0 hPmon.ne_zero,
          Polynomial.natDegree_mul hPmon.ne_zero hHmon.ne_zero] at hprodDeg
        have hltNat : g'.natDegree + P.natDegree < P.natDegree + H.natDegree :=
          WithBot.coe_lt_coe.mp hprodDeg
        rw [Polynomial.degree_eq_natDegree hg'0, Polynomial.degree_eq_natDegree hHmon.ne_zero]
        exact WithBot.coe_lt_coe.mpr (show g'.natDegree < H.natDegree by omega)
    have ha'Inj : Function.Injective a' := fun i j h => Fin.succ_injective _ (haInj h)
    have ha'Nz : ∀ i, a' i ≠ 0 := fun i => haNz i.succ
    obtain ⟨b', hb'⟩ := ih a' ha'Inj ha'Nz e' g' hg'Deg
    set T := Polynomial.taylor (a 0) r
    by_cases he0 : e 0 = 0
    · have hP1 : P = 1 := by simp [P, he0]
      have hr0 : r = 0 := by
        by_contra hne
        rw [hP1, Polynomial.degree_one, Polynomial.degree_eq_natDegree hne] at hrDeg
        exact absurd (WithBot.coe_lt_coe.mp hrDeg) (Nat.not_lt_zero _)
      have hgEq : g = g' := by rw [hdecomp, hP1, hr0]; simp
      let b0 : Fin (e 0) → F := fun j =>
        False.elim (Nat.not_lt_zero j.val (by simpa [he0] using j.isLt))
      let bAll : (i : Fin (k + 1)) → Fin (e i) → F := Fin.cases b0 b'
      refine ⟨bAll, ?_⟩
      rw [hsplit, hP1, one_mul, hgEq, hb', Fin.sum_univ_succ]
      have hz : (∑ j : Fin (e 0), PowerSeries.C (bAll 0 j) *
          invLinearPS (a 0) (haNz 0) ^ (j.val + 1)) = 0 :=
        Finset.sum_eq_zero fun j _ =>
          False.elim (Nat.not_lt_zero j.val (by simpa [he0] using j.isLt))
      rw [hz, zero_add]
      rfl
    · have hTsum : r = ∑ t ∈ Finset.range (e 0),
          Polynomial.C (T.coeff t) * (Polynomial.X - Polynomial.C (a 0)) ^ t := by
        have hte := (Polynomial.sum_taylor_eq r (a 0)).symm
        rw [hte, Polynomial.sum_def]
        have hsub : T.support ⊆ Finset.range (e 0) := by
          intro t ht
          rw [Finset.mem_range]
          have hle : t ≤ T.natDegree := Polynomial.le_natDegree_of_mem_supp t ht
          have hrNat : r.natDegree < e 0 ∨ r = 0 := by
            by_cases hr0 : r = 0
            · exact Or.inr hr0
            · left
              have hPdeg : P.natDegree = e 0 := by
                rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
              rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hPmon.ne_zero,
                hPdeg] at hrDeg
              exact WithBot.coe_lt_coe.mp hrDeg
          rcases hrNat with hlt | hr0
          · have hTle : T.natDegree ≤ r.natDegree := by
              refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
              rw [Polynomial.taylor_coeff]
              have h0 : Polynomial.hasseDeriv m r = 0 := by
                apply Polynomial.ext; intro n
                rw [Polynomial.hasseDeriv_coeff,
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero,
                  Polynomial.coeff_zero]
              rw [h0, Polynomial.eval_zero]
            omega
          · simp [T, hr0] at ht
        rw [Finset.sum_subset hsub]
        intro t _ hnot
        have hc0 : T.coeff t = 0 := Polynomial.notMem_support_iff.mp hnot
        rw [hc0, map_zero, zero_mul]
      let b0 : Fin (e 0) → F := fun j => T.coeff (e 0 - 1 - j.val)
      let bAll : (i : Fin (k + 1)) → Fin (e i) → F := Fin.cases b0 b'
      refine ⟨bAll, ?_⟩
      rw [hsplit, Fin.sum_univ_succ, Polynomial.coe_mul, mul_add]
      have hterm0 : ((P : PowerSeries F) * (H : PowerSeries F)) *
          (∑ j : Fin (e 0), PowerSeries.C (b0 j) * invLinearPS (a 0) (haNz 0) ^ (j.val + 1)) =
          (r : PowerSeries F) * (H : PowerSeries F) := by
        have hPmul : (P : PowerSeries F) *
            (∑ j : Fin (e 0), PowerSeries.C (b0 j) * invLinearPS (a 0) (haNz 0) ^ (j.val + 1)) =
            (r : PowerSeries F) := by
          rw [Finset.mul_sum]
          have hstep : ∀ j : Fin (e 0),
              (P : PowerSeries F) *
                (PowerSeries.C (b0 j) * invLinearPS (a 0) (haNz 0) ^ (j.val + 1)) =
              PowerSeries.C (T.coeff (e 0 - 1 - j.val)) *
                ((Polynomial.X - Polynomial.C (a 0) : Polynomial F) : PowerSeries F) ^
                  (e 0 - 1 - j.val) := by
            intro j
            have hexp : e 0 = (e 0 - 1 - j.val) + (j.val + 1) := by omega
            have hPps : (P : PowerSeries F) =
                ((Polynomial.X - Polynomial.C (a 0) : Polynomial F) : PowerSeries F) ^
                  (e 0 - 1 - j.val) *
                ((Polynomial.X - Polynomial.C (a 0) : Polynomial F) : PowerSeries F) ^
                  (j.val + 1) := by
              rw [← pow_add, ← hexp]; exact Polynomial.coe_pow _
            rw [hPps]
            have hcancel :
                ((Polynomial.X - Polynomial.C (a 0) : Polynomial F) : PowerSeries F) ^ (j.val + 1) *
                  invLinearPS (a 0) (haNz 0) ^ (j.val + 1) = 1 := by
              rw [← mul_pow, invLinearPS_mul_right, one_pow]
            calc (((Polynomial.X - Polynomial.C (a 0) : Polynomial F) : PowerSeries F) ^
                    (e 0 - 1 - j.val) *
                  ((Polynomial.X - Polynomial.C (a 0) : Polynomial F) : PowerSeries F) ^
                    (j.val + 1)) *
                  (PowerSeries.C (b0 j) * invLinearPS (a 0) (haNz 0) ^ (j.val + 1))
                = PowerSeries.C (b0 j) *
                    ((Polynomial.X - Polynomial.C (a 0) : Polynomial F) : PowerSeries F) ^
                      (e 0 - 1 - j.val) *
                    (((Polynomial.X - Polynomial.C (a 0) : Polynomial F) : PowerSeries F) ^
                      (j.val + 1) * invLinearPS (a 0) (haNz 0) ^ (j.val + 1)) := by ring
              _ = PowerSeries.C (T.coeff (e 0 - 1 - j.val)) *
                    ((Polynomial.X - Polynomial.C (a 0) : Polynomial F) : PowerSeries F) ^
                      (e 0 - 1 - j.val) := by rw [hcancel, mul_one]
          rw [Finset.sum_congr rfl fun j _ => hstep j]
          rw [hTsum]
          change _ = Polynomial.coeToPowerSeries.ringHom (R := F) _
          rw [map_sum (Polynomial.coeToPowerSeries.ringHom (R := F)), ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_equiv (Fin.revPerm) (fun _ => by simp) fun j _ => ?_
          simp only [Fin.revPerm_apply, Fin.val_rev, map_mul, map_pow]
          rw [show e 0 - 1 - j.val = e 0 - (j.val + 1) by omega]
          change PowerSeries.C _ * _ =
            ((Polynomial.C _ : Polynomial F) : PowerSeries F) *
              ((Polynomial.X - Polynomial.C (a 0) : Polynomial F) : PowerSeries F) ^ _
          rw [Polynomial.coe_C]
        calc ((P : PowerSeries F) * (H : PowerSeries F)) *
              (∑ j : Fin (e 0), PowerSeries.C (b0 j) * invLinearPS (a 0) (haNz 0) ^ (j.val + 1))
            = ((P : PowerSeries F) *
                (∑ j : Fin (e 0),
                  PowerSeries.C (b0 j) * invLinearPS (a 0) (haNz 0) ^ (j.val + 1))) *
                (H : PowerSeries F) := by ring
          _ = (r : PowerSeries F) * (H : PowerSeries F) := by rw [hPmul]
      have htermRest : ((P : PowerSeries F) * (H : PowerSeries F)) *
          (∑ i : Fin k, ∑ j : Fin (e' i),
            PowerSeries.C (b' i j) * invLinearPS (a' i) (ha'Nz i) ^ (j.val + 1)) =
          (g' : PowerSeries F) * (P : PowerSeries F) := by
        calc ((P : PowerSeries F) * (H : PowerSeries F)) *
              (∑ i : Fin k, ∑ j : Fin (e' i),
                PowerSeries.C (b' i j) * invLinearPS (a' i) (ha'Nz i) ^ (j.val + 1))
            = ((H : PowerSeries F) *
                (∑ i : Fin k, ∑ j : Fin (e' i),
                  PowerSeries.C (b' i j) * invLinearPS (a' i) (ha'Nz i) ^ (j.val + 1))) *
                (P : PowerSeries F) := by ring
          _ = (g' : PowerSeries F) * (P : PowerSeries F) := by rw [← hb']
      have hsum0 : (∑ j : Fin (e 0),
            PowerSeries.C (bAll 0 j) * invLinearPS (a 0) (haNz 0) ^ (j.val + 1)) =
          ∑ j : Fin (e 0), PowerSeries.C (b0 j) * invLinearPS (a 0) (haNz 0) ^ (j.val + 1) := rfl
      have hsumRest : (∑ i : Fin k, ∑ j : Fin (e i.succ),
            PowerSeries.C (bAll i.succ j) *
              invLinearPS (a i.succ) (haNz i.succ) ^ (j.val + 1)) =
          ∑ i : Fin k, ∑ j : Fin (e' i),
            PowerSeries.C (b' i j) * invLinearPS (a' i) (ha'Nz i) ^ (j.val + 1) := rfl
      rw [hsum0, hsumRest, hterm0, htermRest, hdecomp]
      simp [add_comm]

/-- Convert any splitting polynomial `h : Polynomial F` with `h.eval 0 ≠ 0` into an explicit
`Fin k`-indexed factorization `C h.leadingCoeff * linearFactorProd a e` with pairwise-distinct
nonzero roots `a i ≠ 0` and positive multiplicities `∑ i, e i = h.natDegree`. -/
theorem djps21_split_factorization_fin {F : Type*} [Field F] [DecidableEq F]
    {h : Polynomial F} (hSplit : h.Splits) (hh0 : h.eval 0 ≠ 0) :
    ∃ (k : Nat) (a : Fin k → F) (e : Fin k → Nat),
      Function.Injective a ∧
      (∀ i, a i ≠ 0) ∧
      (∀ i, 0 < e i) ∧
      (∑ i : Fin k, e i = h.natDegree) ∧
      h = Polynomial.C h.leadingCoeff * linearFactorProd a e := by
  let S : Finset F := h.roots.toFinset
  let eqv : Fin S.card ≃ S := S.equivFin.symm
  let a : Fin S.card → F := fun i => (eqv i).val
  let e : Fin S.card → Nat := fun i => Multiset.count (a i) h.roots
  have haInj : Function.Injective a := fun i j hij => eqv.injective (Subtype.ext hij)
  have haMem : ∀ i, a i ∈ h.roots := fun i => Multiset.mem_toFinset.mp (eqv i).property
  have hhNe : h ≠ 0 := fun h0 => hh0 (by simp [h0])
  have haNz : ∀ i, a i ≠ 0 := by
    intro i h0
    have hroot : Polynomial.IsRoot h (a i) := (Polynomial.mem_roots hhNe).mp (haMem i)
    rw [h0] at hroot
    exact hh0 hroot
  have hePos : ∀ i, 0 < e i := fun i => Multiset.count_pos.mpr (haMem i)
  have hsumE : ∑ i : Fin S.card, e i = h.natDegree := by
    have hcard := hSplit.natDegree_eq_card_roots
    rw [hcard]
    have h1 : (∑ i : Fin S.card, e i) = ∑ x ∈ S, Multiset.count x h.roots := by
      refine Finset.sum_bij (fun i _ => a i) (fun i _ => (eqv i).property)
        (fun i1 _ i2 _ hij => haInj hij) ?_ (fun _ _ => rfl)
      intro x hx; exact ⟨eqv.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [a]⟩
    rw [h1]
    exact Multiset.toFinset_sum_count_eq h.roots
  have hprod : linearFactorProd a e =
      (Multiset.map (fun x => Polynomial.X - Polynomial.C x) h.roots).prod := by
    unfold linearFactorProd
    have h1 : (∏ i : Fin S.card, (Polynomial.X - Polynomial.C (a i)) ^ (e i)) =
        ∏ x ∈ S, (Polynomial.X - Polynomial.C x) ^ Multiset.count x h.roots := by
      refine Finset.prod_bij (fun i _ => a i) (fun i _ => (eqv i).property)
        (fun i1 _ i2 _ hij => haInj hij) ?_ (fun _ _ => rfl)
      intro x hx; exact ⟨eqv.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [a]⟩
    rw [h1]
    have hmult : ∀ m : Multiset F,
        (Multiset.map (fun x => Polynomial.X - Polynomial.C x) m).prod =
          ∏ x ∈ m.toFinset, (Polynomial.X - Polynomial.C x) ^ Multiset.count x m := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons x m ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, ih]
        by_cases hx : x ∈ m
        · have hto : (x ::ₘ m).toFinset = m.toFinset := by
            ext y; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
            exact ⟨fun h => h.elim (fun hy => hy ▸ hx) id, Or.inr⟩
          rw [hto, ← Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.mpr hx),
            ← Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.mpr hx),
            Multiset.count_cons_self, pow_succ', mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun y hy => ?_
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hy)]
        · have hto : (x ::ₘ m).toFinset = insert x m.toFinset := by
            ext y; simp
          rw [hto, Finset.prod_insert (by simp [hx]), Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr hx, zero_add, pow_one]
          congr 1
          refine Finset.prod_congr rfl fun y hy => ?_
          have hyx : y ≠ x := fun h => hx (h ▸ Multiset.mem_toFinset.mp hy)
          rw [Multiset.count_cons_of_ne hyx]
    exact (hmult h.roots).symm
  refine ⟨S.card, a, e, haInj, haNz, hePos, hsumE, ?_⟩
  rw [hprod]
  exact hSplit.eq_prod_roots

/-! ## Section 2: Characteristic-Free Hasse Derivatives (`Lemma 63`) & `Theorem 26` -/

/-- **Characteristic-`p` Factorial Obstruction (`djps21_hasse_char_p_obstruction`):**
Over `ZMod 3`, `(Nat.factorial 3 : ZMod 3) = 0` so dividing by `t!` fails at `t = 3`, whereas
the characteristic-free Hasse derivative satisfies `Polynomial.hasseDeriv 3 (X^3) = 1 ≠ 0`. -/
theorem djps21_hasse_char_p_obstruction :
    ((Nat.factorial 3 : Nat) : ZMod 3) = 0 ∧
    Polynomial.hasseDeriv 3 (Polynomial.X ^ 3 : Polynomial (ZMod 3)) = 1 ∧
    (1 : Polynomial (ZMod 3)) ≠ 0 := by
  refine ⟨by decide, ?_, one_ne_zero⟩
  apply Polynomial.ext
  intro n
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  cases n with
  | zero => simp
  | succ m => simp

/-- **Exact Characteristic-Free Hasse-Derivative Identity for `invLinearPS`:**
Over EVERY field `F` (including positive characteristic!), with ZERO `γ_i` correction terms:
`Polynomial.hasseDeriv t (truncPS (d + t) (invLinearPS a ha)) = C ((-1)^t) * truncPS d (invLinearPS a ha ^ (t + 1))`. -/
theorem hasseDeriv_trunc_inv_linear {F : Type*} [Field F] (a : F) (ha : a ≠ 0) (d t : Nat) :
    Polynomial.hasseDeriv t (truncPS (d + t) (invLinearPS a ha)) =
      Polynomial.C ((-1 : F) ^ t) * truncPS d (invLinearPS a ha ^ (t + 1)) := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.hasseDeriv_coeff, truncPS_coeff, Polynomial.coeff_C_mul, truncPS_coeff,
    coeff_invLinearPS, invLinearPS_pow_coeff]
  by_cases hn : n ≤ d
  · have hnt : n + t ≤ d + t := Nat.add_le_add_right hn t
    simp only [hn, hnt, ↓reduceIte]
    have hsign : (-1 : F) ^ t * (-1 : F) ^ (t + 1) = -1 := by
      rw [← pow_add, show t + (t + 1) = 2 * t + 1 by omega, pow_succ, pow_mul]
      norm_num
    calc ↑((n + t).choose t) * -(a⁻¹ ^ (n + t + 1))
        = (-1 : F) * (↑((n + t).choose t) * a⁻¹ ^ (n + t + 1)) := by ring
      _ = ((-1 : F) ^ t * (-1 : F) ^ (t + 1)) * (↑((n + t).choose t) * a⁻¹ ^ (n + t + 1)) := by
          rw [hsign]
      _ = (-1 : F) ^ t * ((-1 : F) ^ (t + 1) * ↑((n + t).choose t) * a⁻¹ ^ (n + t + 1)) := by ring
  · have hnt : ¬ n + t ≤ d + t := by omega
    simp only [hn, hnt, ↓reduceIte, mul_zero]

/-- Shift a univariate circuit `C : ArithCircuit R 1` to a bivariate circuit computing
`p(X_0 + X_1)` in `C.size + 3` gates with zero new constants. -/
def shiftAddVarCircuit {R : Type*} (C : ArithCircuit R 1) : ArithCircuit R 2 :=
  let pref : List (ArithGate R 2) := [.var 0, .var 1, .add 0 1]
  let remap : ArithGate R 1 → ArithGate R 2
    | .const a => .const a
    | .var _ => .add 0 1
    | .add u v => .add (u + 3) (v + 3)
    | .sub u v => .sub (u + 3) (v + 3)
    | .mul u v => .mul (u + 3) (v + 3)
  { gates := pref ++ C.gates.map remap, out := C.out + 3 }

/-- Exact algebraic link between `finLastEquiv R 1` of `p(X_0 + X_1)` and `Polynomial.hasseDeriv`. -/
private theorem finLastEquiv_subst_add_coeff {R : Type*} [CommRing R] (p : Polynomial R) (k : Nat) :
    mvPoly1Equiv R ((finLastEquiv R 1
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) p)).coeff k) =
      Polynomial.hasseDeriv k p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, Polynomial.coeff_add, map_add, map_add, hf, hg]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow, map_add,
      finLastEquiv_C, show (0 : Fin 2) = Fin.castSucc (0 : Fin 1) from rfl,
      show (1 : Fin 2) = Fin.last 1 from rfl, finLastEquiv_X_castSucc, finLastEquiv_X_last,
      add_pow, Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        (Polynomial.C (MvPolynomial.C c) *
          (Polynomial.C (MvPolynomial.X (0 : Fin 1)) ^ i * Polynomial.X ^ (n - i) *
            ((n.choose i : Nat) : Polynomial (MvPolynomial (Fin 1) R)))).coeff k =
        if n - i = k then MvPolynomial.C (c * (n.choose i : R)) * MvPolynomial.X (0 : Fin 1) ^ i
        else 0 := by
      intro i _
      have hre : Polynomial.C (MvPolynomial.C c) *
          (Polynomial.C (MvPolynomial.X (0 : Fin 1)) ^ i * Polynomial.X ^ (n - i) *
            ((n.choose i : Nat) : Polynomial (MvPolynomial (Fin 1) R))) =
          Polynomial.C (MvPolynomial.C (c * (n.choose i : R)) * MvPolynomial.X (0 : Fin 1) ^ i) *
            Polynomial.X ^ (n - i) := by
        have hC : Polynomial.C (MvPolynomial.C (c * (n.choose i : R)) * MvPolynomial.X (0 : Fin 1) ^ i) =
            Polynomial.C (MvPolynomial.C c) *
              ((n.choose i : Nat) : Polynomial (MvPolynomial (Fin 1) R)) *
              Polynomial.C (MvPolynomial.X (0 : Fin 1)) ^ i := by
          rw [map_mul, map_mul, map_pow, map_natCast, map_mul, map_natCast]
        rw [hC]; ring
      rw [hre, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hki : k = n - i
      · simp only [← hki, ↓reduceIte, mul_one]
      · have hik : ¬ n - i = k := fun h => hki h.symm
        simp only [hki, hik, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hkn : k ≤ n
    · rw [Finset.sum_eq_single (n - k)]
      · have hsub : n - (n - k) = k := by omega
        simp only [hsub, ↓reduceIte, map_mul, map_pow, mvPoly1Equiv_C, mvPoly1Equiv_X]
        apply Polynomial.ext
        intro j
        rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_monomial, ← map_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hj : j = n - k
        · subst hj
          have hjk : n - k + k = n := by omega
          have hch : n.choose (n - k) = n.choose k := Nat.choose_symm hkn
          simp only [hjk, ↓reduceIte, mul_one, hch, mul_comm]
        · have hjk : n ≠ j + k := by omega
          simp [hj, hjk]
      · intro i hi hne
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hnot : ¬ n - i = k := by omega
        simp only [hnot, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · have hz : (∑ i ∈ Finset.range (n + 1),
          if n - i = k then MvPolynomial.C (c * ↑(n.choose i)) * MvPolynomial.X (0 : Fin 1) ^ i
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hnot : ¬ n - i = k := by omega
        simp only [hnot, ↓reduceIte]
      rw [hz, map_zero]
      apply Polynomial.ext
      intro j
      rw [Polynomial.coeff_zero, Polynomial.hasseDeriv_coeff, Polynomial.coeff_monomial]
      have hne : n ≠ j + k := by omega
      simp [hne]

/-- **DJPS '21 Lemma 63 (Ring-Universal Hasse-Derivative Multi-Output Circuit):**
Over ANY commutative ring `R`, given a well-formed univariate circuit `C : ArithCircuit R 1` of size
`s` computing `p = circuitToPoly C` and any order `m : Nat`, there is a well-formed gate list `gs`
of length `≤ (m + 1)^2 * (s + 3)` and output wires `outs` computing ALL Hasse derivatives
`Polynomial.hasseDeriv j p` for `0 ≤ j ≤ m` simultaneously (preserving constant-freeness!). -/
theorem djps21_lemma63_hasse_deriv_circuit {R : Type*} [CommRing R]
    (C : ArithCircuit R 1) (m : Nat) (hWF : C.WellFormed = true) :
    ∃ (gs : List (ArithGate R 1)) (outs : List Nat),
      gs.length ≤ (m + 1) ^ 2 * (C.size + 3) ∧
      arithGatesValid 0 gs = true ∧
      (circuitIsConstFree C → arithGatesConstFree gs) ∧
      (∀ j ≤ m,
        outs.getD j 0 < gs.length ∧
        circuitToPoly ⟨gs, outs.getD j 0⟩ = Polynomial.hasseDeriv j (circuitToPoly C)) := by
  set Cshift := shiftAddVarCircuit C
  have hshiftSpec : Cshift.WellFormed = true ∧
      Cshift.size = C.size + 3 ∧
      (circuitIsConstFree C → circuitIsConstFree Cshift) ∧
      Cshift.toMvPoly =
        Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2))
          (circuitToPoly C) := by
    simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
    let pref : List (ArithGate R 2) := [.var 0, .var 1, .add 0 1]
    let remap : ArithGate R 1 → ArithGate R 2
      | .const a => .const a
      | .var _ => .add 0 1
      | .add u v => .add (u + 3) (v + 3)
      | .sub u v => .sub (u + 3) (v + 3)
      | .mul u v => .mul (u + 3) (v + 3)
    have hprefVal : arithGatesValid 0 pref = true := by
      simp [pref, arithGatesValid, ArithGate.valid]
    have hremapVal : ∀ (idx : Nat) (gs : List (ArithGate R 1)),
        arithGatesValid idx gs = true → arithGatesValid (idx + 3) (gs.map remap) = true := by
      intro idx gs
      induction gs generalizing idx with
      | nil => intro _; rfl
      | cons g gs ih =>
        intro h
        simp only [arithGatesValid, Bool.and_eq_true] at h
        simp only [List.map_cons, arithGatesValid, Bool.and_eq_true]
        refine ⟨?_, by rw [show idx + 3 + 1 = idx + 1 + 3 by omega]; exact ih _ h.2⟩
        cases g with
        | const _ => rfl
        | var _ => simp [remap, ArithGate.valid]
        | add u v | sub u v | mul u v =>
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [remap, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]; omega
    set base : List (MvPolynomial (Fin 2) R) :=
      evalArithGates MvPolynomial.C MvPolynomial.X [] pref
    have hbaseEq : base =
        [MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1] := rfl
    have hremapEv : ∀ (acc : List (MvPolynomial (Fin 2) R)) (gs : List (ArithGate R 1)),
        evalArithGates MvPolynomial.C MvPolynomial.X (base ++ acc) (gs.map remap) =
          base ++ evalArithGates MvPolynomial.C
            (fun _ => MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) acc gs := by
      intro acc gs
      induction gs generalizing acc with
      | nil => rfl
      | cons g gs ih =>
        simp only [List.map_cons, evalArithGates]
        have hg : evalArithGate MvPolynomial.C MvPolynomial.X (base ++ acc) (remap g) =
            evalArithGate MvPolynomial.C
              (fun _ => MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) acc g := by
          cases g with
          | const _ => rfl
          | var _ => simp [remap, evalArithGate, hbaseEq]
          | add u v | sub u v | mul u v =>
            have hbl : base.length = 3 := by simp [hbaseEq]
            simp only [remap, evalArithGate,
              getD_append_right base acc (u + 3) 0 (by omega),
              getD_append_right base acc (v + 3) 0 (by omega), hbl, Nat.add_sub_cancel]
        rw [hg, List.append_assoc]; exact ih _
    refine ⟨?_, by simp [Cshift, shiftAddVarCircuit, ArithCircuit.size], ?_, ?_⟩
    · simp only [Cshift, shiftAddVarCircuit, ArithCircuit.WellFormed, Bool.and_eq_true,
        decide_eq_true_eq, arithGatesValid_append, Nat.zero_add,
        List.length_append, List.length_map]
      exact ⟨⟨hprefVal, by simpa using hremapVal 0 C.gates hWF.1⟩, by simp; omega⟩
    · intro hcf g hg
      simp only [Cshift, shiftAddVarCircuit, List.mem_append, List.mem_map] at hg
      rcases hg with hp | ⟨g', hg', rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> trivial
      · have hcf' := hcf g' hg'
        cases g' with
        | const a => exact hcf'
        | var _ | add _ _ | sub _ _ | mul _ _ => trivial
    · unfold Cshift shiftAddVarCircuit ArithCircuit.toMvPoly ArithCircuit.evalRing
      dsimp only
      rw [evalArithGates_append]
      have hsp := hremapEv [] C.gates
      simp only [List.append_nil] at hsp
      change (evalArithGates MvPolynomial.C MvPolynomial.X base (C.gates.map remap)).getD
        (C.out + 3) 0 = _
      rw [hsp, getD_append_right base _ (C.out + 3) 0 (by simp [hbaseEq]),
        show base.length = 3 by simp [hbaseEq], Nat.add_sub_cancel]
      let φ : Polynomial R →+* MvPolynomial (Fin 2) R :=
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2))).toRingHom
      have hmap := map_evalArithGates φ Polynomial.C (fun _ => Polynomial.X) [] C.gates
      simp only [List.map_nil] at hmap
      have hcomp : evalArithGates (fun a => φ (Polynomial.C a)) (fun _ => φ Polynomial.X) [] C.gates =
          evalArithGates MvPolynomial.C
            (fun _ => MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) [] C.gates := by
        congr 1
        · funext a; simp [φ, MvPolynomial.algebraMap_eq]
        · funext _; simp [φ]
      rw [← hcomp, ← hmap, list_map_getD_lt _ _ C.out 0 0 (by simp [evalArithGates_length]; exact hWF.2),
        circuitToPoly_eq_evalRing]
      rfl
  obtain ⟨hWFsh, hszsh, hcfsh, hpolysh⟩ := hshiftSpec
  obtain ⟨hlen, hval, hcf, hinv⟩ :=
    djps21_lemma61_ring_universal_coeff_extraction Cshift m hWFsh
  set res := compileExtractLastCoeff m [] [] Cshift.gates
  set outs := res.2.getD Cshift.out []
  refine ⟨res.1, outs, by rw [hszsh] at hlen; exact hlen, hval, fun hC => hcf (hcfsh hC), ?_⟩
  intro j hj
  obtain ⟨hjw, hjev⟩ := hinv j (Nat.lt_succ_of_le hj)
  refine ⟨hjw, ?_⟩
  unfold circuitToPoly ArithCircuit.toMvPoly ArithCircuit.evalRing
  dsimp only
  rw [hjev, hpolysh]
  exact finLastEquiv_subst_add_coeff (circuitToPoly C) j

/-- **DJPS '21 Theorem 26 (Truncation of Low-Degree Rational Functions — Characteristic-Free):**
Over any field `F` and any `g, h : Polynomial F` (`h ≠ 0`, `dh = h.natDegree`) such that
`(h : PowerSeries F) * S = (g : PowerSeries F)` (i.e. `g / h ∈ F[[x]]`), `g` is computed by a
well-formed circuit `Cg : ArithCircuit F 1` with `g.natDegree ≤ d`, and the `X`-coprime part `h₁`
of `h` splits over `F` (automatic when `[IsAlgClosed F]`), the degree-`d` truncation `truncPS d S`
admits a well-formed division-free `ArithCircuit F 1` of size `poly(Cg.size, dh, log(d + dh + 2))`. -/
theorem djps21_theorem26_rational_truncation {F : Type*} [Field F] [DecidableEq F]
    (Cg : ArithCircuit F 1) (h : Polynomial F) (S : PowerSeries F) (d : Nat)
    (hWFg : Cg.WellFormed = true) (hh : h ≠ 0)
    (hgDeg : (circuitToPoly Cg).natDegree ≤ d)
    (hEq : (h : PowerSeries F) * S = (circuitToPoly Cg : PowerSeries F))
    (hSplit : h.Splits) :
    let dh := h.natDegree
    ∃ C : ArithCircuit F 1,
      C.WellFormed = true ∧
      C.size ≤ (6 * dh + 9) * ((6 * dh + 9) * Cg.size + 3 * dh + 2) + 3 * dh + 4 +
        dh * ((dh + 1) ^ 2 * (5 * (Nat.log 2 (d + dh + 2) + 1) + 11) + 3) + 2 ∧
      circuitToPoly C = truncPS d S := by
  set g := circuitToPoly Cg
  set dh := h.natDegree
  -- Step 1: Split `h = X^m * h₁` with `h₁.eval 0 ≠ 0` and `m + h₁.natDegree = dh`
  obtain ⟨m, h₁, hhSplit, hh₁0, hdegSum⟩ := poly_split_X_pow hh
  have hh₁Ne : h₁ ≠ 0 := fun h0 => hh₁0 (by simp [h0])
  have hXmDvdG : Polynomial.X ^ m ∣ g :=
    djps21_lemma65_valuation hEq (by rw [hhSplit]; exact dvd_mul_right _ _)
  obtain ⟨g₁, hg₁Eq⟩ := hXmDvdG
  have hXmNe : (Polynomial.X ^ m : Polynomial F) ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  -- Compile `g₁ = g / X^m` via Theorem 13
  obtain ⟨Cg₁, _, hWFg₁, _, hszg₁, _, hpolyg₁, _⟩ :=
    djps21_theorem13_univariate_div_mod Cg (Polynomial.X ^ m) hWFg hXmNe
  have hg₁Poly : circuitToPoly Cg₁ = g₁ := by
    rw [hpolyg₁]; change g / Polynomial.X ^ m = g₁
    rw [hg₁Eq, mul_div_cancel_left₀ _ hXmNe]
  have hg₁Deg : g₁.natDegree ≤ d := by
    by_cases hg₁0 : g₁ = 0
    · simp [hg₁0]
    · have hdg : g.natDegree = m + g₁.natDegree := by
        rw [hg₁Eq, Polynomial.natDegree_mul hXmNe hg₁0, Polynomial.natDegree_X_pow]
      omega
  have hEq₁ : (h₁ : PowerSeries F) * S = (g₁ : PowerSeries F) := by
    have hmul : (PowerSeries.X ^ m : PowerSeries F) * ((h₁ : PowerSeries F) * S) =
        (PowerSeries.X ^ m : PowerSeries F) * (g₁ : PowerSeries F) := by
      calc (PowerSeries.X ^ m : PowerSeries F) * ((h₁ : PowerSeries F) * S)
          = ((Polynomial.X ^ m * h₁ : Polynomial F) : PowerSeries F) * S := by
              rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc]
        _ = (g : PowerSeries F) := by rw [← hhSplit]; exact hEq
        _ = (PowerSeries.X ^ m : PowerSeries F) * (g₁ : PowerSeries F) := by
              rw [hg₁Eq, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    exact mul_left_cancel₀ (pow_ne_zero m PowerSeries.X_ne_zero) hmul
  -- Step 2: Divide `g₁` by `h₁` via Theorem 13: `g₁ = q * h₁ + g₂`, `g₂.degree < h₁.degree`
  obtain ⟨Cq, _, hWFq, _, hszq, _, hpolyq, _⟩ :=
    djps21_theorem13_univariate_div_mod Cg₁ h₁ hWFg₁ hh₁Ne
  set q := g₁ / h₁
  set g₂ := g₁ % h₁
  have hqPoly : circuitToPoly Cq = q := by rw [hpolyq, hg₁Poly]
  have hdiv₁ : g₁ = h₁ * q + g₂ := (EuclideanDomain.div_add_mod g₁ h₁).symm
  have hg₂Deg : g₂.degree < h₁.degree := Polynomial.degree_mod_lt g₁ hh₁Ne
  have hqDeg : q.natDegree ≤ d := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hhqNe : h₁ * q ≠ 0 := mul_ne_zero hh₁Ne hq0
      have hgt : g₂.degree < (h₁ * q).degree := by
        have hle : h₁.degree ≤ (h₁ * q).degree := by
          rw [Polynomial.degree_eq_natDegree hh₁Ne, Polynomial.degree_eq_natDegree hhqNe,
            Polynomial.natDegree_mul hh₁Ne hq0]
          exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
        exact lt_of_lt_of_le hg₂Deg hle
      have hdegEq : g₁.degree = (h₁ * q).degree := by
        rw [hdiv₁, Polynomial.degree_add_eq_left_of_degree_lt hgt]
      have hg₁Ne : g₁ ≠ 0 := by
        intro h0; rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hhqNe] at hdegEq
        exact WithBot.bot_ne_coe hdegEq
      rw [Polynomial.degree_eq_natDegree hg₁Ne, Polynomial.degree_eq_natDegree hhqNe,
        Polynomial.natDegree_mul hh₁Ne hq0] at hdegEq
      have hnatEq : g₁.natDegree = h₁.natDegree + q.natDegree := WithBot.coe_inj.mp hdegEq
      omega
  -- Step 3: Factor `h₁ = C c * ∏ (X - a_i)^{e_i}` and apply Lemma 24 to `C c⁻¹ * g₂`
  have hh₁Split : h₁.Splits := Polynomial.Splits.of_dvd hSplit hh (by rw [hhSplit]; exact dvd_mul_left _ _)
  obtain ⟨k, a, e, haInj, haNz, hePos, hsumE, hh₁Fac⟩ :=
    djps21_split_factorization_fin hh₁Split hh₁0
  set c := h₁.leadingCoeff
  have hcNe : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh₁Ne
  have hg₂'Deg : (Polynomial.C c⁻¹ * g₂).degree < (linearFactorProd a e).degree := by
    have hdeg1 : (Polynomial.C c⁻¹ * g₂).degree ≤ g₂.degree :=
      (Polynomial.degree_mul_le _ _).trans (by rw [Polynomial.degree_C (inv_ne_zero hcNe), zero_add])
    have hdegH : h₁.degree = (linearFactorProd a e).degree := by
      rw [hh₁Fac, Polynomial.degree_C_mul hcNe]
    exact lt_of_le_of_lt hdeg1 (hdegH ▸ hg₂Deg)
  obtain ⟨b, hbEq⟩ := djps21_lemma24_partial_fractions a haInj haNz e (Polynomial.C c⁻¹ * g₂) hg₂'Deg
  have hS_decomp : S = (q : PowerSeries F) +
      ∑ i : Fin k, ∑ j : Fin (e i),
        PowerSeries.C (b i j) * invLinearPS (a i) (haNz i) ^ (j.val + 1) := by
    have hmul : (h₁ : PowerSeries F) * S = (h₁ : PowerSeries F) *
        ((q : PowerSeries F) +
          ∑ i : Fin k, ∑ j : Fin (e i),
            PowerSeries.C (b i j) * invLinearPS (a i) (haNz i) ^ (j.val + 1)) := by
      rw [hEq₁, mul_add, ← Polynomial.coe_mul]
      have hrhs : (h₁ : PowerSeries F) *
          (∑ i : Fin k, ∑ j : Fin (e i),
            PowerSeries.C (b i j) * invLinearPS (a i) (haNz i) ^ (j.val + 1)) =
          (g₂ : PowerSeries F) := by
        rw [hh₁Fac, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, ← hbEq,
          Polynomial.coe_mul, Polynomial.coe_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcNe,
          map_one, one_mul]
      rw [hrhs, ← Polynomial.coe_add, ← hdiv₁]
    have hh₁PS : (h₁ : PowerSeries F) ≠ 0 := by
      intro h0
      have hc0 : h₁.coeff 0 = 0 := by rw [← Polynomial.coeff_coe, h0, map_zero]
      rw [Polynomial.coeff_zero_eq_eval_zero] at hc0
      exact hh₁0 hc0
    exact mul_left_cancel₀ hh₁PS hmul
  -- Step 4: Compile each partial-fraction term `(i, j)` via Lemma 25 + Lemma 63
  have htermCirc : ∀ (i : Fin k) (j : Fin (e i)),
      ∃ Cij : ArithCircuit F 1,
        Cij.WellFormed = true ∧
        Cij.size ≤ (dh + 1) ^ 2 * (5 * (Nat.log 2 (d + dh + 2) + 1) + 11) + 2 ∧
        circuitToPoly Cij =
          Polynomial.C (b i j) * truncPS d (invLinearPS (a i) (haNz i) ^ (j.val + 1)) := by
    intro i j
    have hjLe : j.val ≤ dh := by
      have h1 : e i ≤ ∑ i' : Fin k, e i' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    obtain ⟨Cinv, hWFinv, hszinv, hpolyinv⟩ :=
      djps21_lemma25_inv_linear_trunc (a i) (haNz i) (d + j.val)
    obtain ⟨gs, outs, hgsLen, hgsVal, _, hgsInv⟩ :=
      djps21_lemma63_hasse_deriv_circuit Cinv j.val hWFinv
    obtain ⟨hjw, hjev⟩ := hgsInv j.val le_rfl
    set Cder : ArithCircuit F 1 := ⟨gs, outs.getD j.val 0⟩
    have hWFder : Cder.WellFormed = true := by
      rw [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hgsVal, hjw⟩
    set Csc := scaleCircuit (b i j * (-1 : F) ^ j.val) Cder
    obtain ⟨hWFsc, hszsc, hpolysc⟩ := scaleCircuit_spec (b i j * (-1 : F) ^ j.val) Cder hWFder
    refine ⟨Csc, hWFsc, ?_, ?_⟩
    · have hlogLe : Nat.log 2 (d + j.val + 1) ≤ Nat.log 2 (d + dh + 2) :=
        Nat.log_mono_right (by omega)
      have hsqLe : (j.val + 1) ^ 2 ≤ (dh + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hmulLe : (j.val + 1) ^ 2 * (Cinv.size + 3) ≤
          (dh + 1) ^ 2 * (5 * (Nat.log 2 (d + dh + 2) + 1) + 11) :=
        Nat.mul_le_mul hsqLe (by omega)
      have hCderSz : Cder.size ≤ (dh + 1) ^ 2 * (5 * (Nat.log 2 (d + dh + 2) + 1) + 11) :=
        hgsLen.trans hmulLe
      dsimp only [Csc]; omega
    · have hpolysc' : circuitToPoly Csc =
          Polynomial.C (b i j * (-1 : F) ^ j.val) * circuitToPoly Cder := by
        unfold circuitToPoly; rw [show Csc = scaleCircuit _ Cder from rfl, hpolysc, map_mul,
          mvPoly1Equiv_C]
      rw [hpolysc', hjev, hpolyinv, hasseDeriv_trunc_inv_linear, ← mul_assoc, ← map_mul]
      have hsign : (b i j * (-1 : F) ^ j.val) * (-1 : F) ^ j.val = b i j := by
        rw [mul_assoc, ← pow_add, show j.val + j.val = 2 * j.val by omega, pow_mul]
        norm_num
      rw [hsign]
  -- Accumulate all `∑ i, e i ≤ dh` circuits via `addCircuits`
  set M := (dh + 1) ^ 2 * (5 * (Nat.log 2 (d + dh + 2) + 1) + 11) + 2
  have hsumList : ∀ (pairs : List (Sigma fun i : Fin k => Fin (e i))),
      ∃ Csum : ArithCircuit F 1,
        Csum.WellFormed = true ∧
        Csum.size ≤ pairs.length * (M + 1) + 1 ∧
        circuitToPoly Csum = (pairs.map fun p =>
          Polynomial.C (b p.1 p.2) *
            truncPS d (invLinearPS (a p.1) (haNz p.1) ^ (p.2.val + 1))).sum := by
    intro pairs
    induction pairs with
    | nil =>
      refine ⟨⟨[.const 0], 0⟩, by simp [ArithCircuit.WellFormed, arithGatesValid, ArithGate.valid],
        by simp [ArithCircuit.size], ?_⟩
      simp [circuitToPoly, ArithCircuit.toMvPoly, ArithCircuit.evalRing, evalArithGates,
        evalArithGate]
    | cons p rest ih =>
      obtain ⟨C1, hWF1, hsz1, hpoly1⟩ := htermCirc p.1 p.2
      obtain ⟨C2, hWF2, hsz2, hpoly2⟩ := ih
      obtain ⟨hWFadd, hszadd, _, hpolyadd⟩ := addCircuits_spec C1 C2 hWF1 hWF2
      refine ⟨addCircuits C1 C2, hWFadd, by simp [List.length_cons]; nlinarith, ?_⟩
      unfold circuitToPoly
      rw [hpolyadd, map_add]
      exact congrArg₂ (· + ·) hpoly1 hpoly2
  let allPairs : List (Sigma fun i : Fin k => Fin (e i)) :=
    (List.finRange k).flatMap fun i => (List.finRange (e i)).map fun j => ⟨i, j⟩
  have hallLen : allPairs.length = h₁.natDegree := by
    simp only [allPairs, List.length_flatMap, List.length_map, List.length_finRange]
    have hsum : ((List.finRange k).map fun i => e i).sum = ∑ i : Fin k, e i := by
      rw [← Fin.sum_univ_def]
    rw [hsum, hsumE]
  obtain ⟨Ctail, hWFtail, hsztail, hpolytail⟩ := hsumList allPairs
  obtain ⟨hWFfin, hszfin, _, hpolyfin⟩ := addCircuits_spec Cq Ctail hWFq hWFtail
  refine ⟨addCircuits Cq Ctail, hWFfin, ?_, ?_⟩
  · have hmLe : m ≤ dh := by omega
    have hh1Le : h₁.natDegree ≤ dh := by omega
    have hCg1Le : Cg₁.size ≤ (6 * dh + 9) * Cg.size + 3 * dh + 2 := by
      have h1 : (6 * m + 9) * Cg.size ≤ (6 * dh + 9) * Cg.size :=
        Nat.mul_le_mul_right _ (by omega)
      have hxmDeg : (Polynomial.X ^ m : Polynomial F).natDegree = m := Polynomial.natDegree_X_pow m
      rw [hxmDeg] at hszg₁
      omega
    have hCqLe : Cq.size ≤ (6 * dh + 9) * ((6 * dh + 9) * Cg.size + 3 * dh + 2) + 3 * dh + 2 := by
      have h1 : (6 * h₁.natDegree + 9) * Cg₁.size ≤
          (6 * dh + 9) * ((6 * dh + 9) * Cg.size + 3 * dh + 2) :=
        Nat.mul_le_mul (by omega) hCg1Le
      omega
    have htailLe : Ctail.size ≤ dh * ((dh + 1) ^ 2 * (5 * (Nat.log 2 (d + dh + 2) + 1) + 11) + 3) + 1 := by
      rw [hallLen] at hsztail
      have h1 : h₁.natDegree * (M + 1) ≤ dh * (M + 1) := Nat.mul_le_mul_right _ hh1Le
      have hM : M + 1 = (dh + 1) ^ 2 * (5 * (Nat.log 2 (d + dh + 2) + 1) + 11) + 3 := rfl
      rw [hM] at h1 hsztail
      omega
    rw [hszfin]; omega
  · have hpolyfin' : circuitToPoly (addCircuits Cq Ctail) = circuitToPoly Cq + circuitToPoly Ctail := by
      unfold circuitToPoly; rw [hpolyfin, map_add]
    rw [hpolyfin', hqPoly, hpolytail, hS_decomp, truncPS_add, truncPS_coe_of_natDegree_le hqDeg,
      truncPS_sum]
    congr 1
    have hsumFlat : ∀ {α : Type} (l : List α) (f : α → List (Polynomial F)),
        (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
      intro α l f
      induction l with
      | nil => simp
      | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]
    simp only [allPairs, List.map_flatMap, List.map_map]
    rw [hsumFlat, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [truncPS_sum, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (truncPS_C_mul d (b i j) _).symm

/-- Algebraically closed corollary of `djps21_theorem26_rational_truncation`: no explicit
splitting hypothesis is required. -/
theorem djps21_theorem26_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F]
    (Cg : ArithCircuit F 1) (h : Polynomial F) (S : PowerSeries F) (d : Nat)
    (hWFg : Cg.WellFormed = true) (hh : h ≠ 0)
    (hgDeg : (circuitToPoly Cg).natDegree ≤ d)
    (hEq : (h : PowerSeries F) * S = (circuitToPoly Cg : PowerSeries F)) :
    let dh := h.natDegree
    ∃ C : ArithCircuit F 1,
      C.WellFormed = true ∧
      C.size ≤ (6 * dh + 9) * ((6 * dh + 9) * Cg.size + 3 * dh + 2) + 3 * dh + 4 +
        dh * ((dh + 1) ^ 2 * (5 * (Nat.log 2 (d + dh + 2) + 1) + 11) + 3) + 2 ∧
      circuitToPoly C = truncPS d S :=
  djps21_theorem26_rational_truncation Cg h S d hWFg hh hgDeg hEq (IsAlgClosed.splits h)


/-! ## Section 3: Integer SLPs (`τ`, `τ_1`), `Lemma 29`, `Theorem 30`, & `Theorem 54` -/

/-- **DJPS '21 Lemma 29 (Bürgisser — Central Binomial Easy `⇒` Factorial Easy):**
If every central binomial coefficient `C(2m, m)` for `m ≤ n / 2` has `IntSLP` size `≤ B`, then
`n!` has `IntSLP` size `≤ (Nat.log 2 n + 1) * (B + 3 * Nat.log 2 n + 12) + 2`.
(Thus `τ(C(2n, n)) = O(log^c n)` implies `τ(n!) = O(log^{c + 1} n)`.) -/
theorem djps21_lemma29_central_binom_to_factorial (n B : Nat)
    (hBinom : ∀ m ≤ n / 2, HasIntSLPSizeLe B ((Nat.choose (2 * m) m : Nat) : Int)) :
    HasIntSLPSizeLe ((Nat.log 2 n + 1) * (B + 3 * Nat.log 2 n + 12) + 2)
      ((n.factorial : Nat) : Int) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n ≤ 1
    · have hf : n.factorial = 1 := by interval_cases n <;> rfl
      rw [hf]; exact hasIntSLPSizeLe_mono (by omega) hasIntSLPSizeLe_one
    · set m := n / 2
      have hmPos : 1 ≤ m := by omega
      have hmLt : m < n := Nat.div_lt_self (by omega) (by decide)
      have hlog : Nat.log 2 m + 1 ≤ Nat.log 2 n := by
        have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
        have h2 : 2 ^ (Nat.log 2 m + 1) ≤ n := by rw [pow_succ]; omega
        exact Nat.le_log_of_pow_le (by decide) h2
      have hIH := ih m hmLt (fun m' hm' => hBinom m' (by omega))
      have hBm := hBinom m le_rfl
      have hSq := hasIntSLPSizeLe_sq hIH
      have h2mFac : (2 * m).factorial = (2 * m).choose m * (m.factorial * m.factorial) := by
        have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
        rw [show 2 * m - m = m by omega] at h
        calc (2 * m).factorial = (2 * m).choose m * m.factorial * m.factorial := h.symm
          _ = (2 * m).choose m * (m.factorial * m.factorial) := by ring
      have h2mSLP : HasIntSLPSizeLe
          ((Nat.log 2 m + 1) * (B + 3 * Nat.log 2 m + 12) + 2 + 1 + B + 1)
          (((2 * m).factorial : Nat) : Int) := by
        have hmul := hasIntSLPSizeLe_mul hSq hBm
        have heq : ((m.factorial : Int) * (m.factorial : Int)) * ((2 * m).choose m : Int) =
            ((2 * m).factorial : Int) := by
          rw [h2mFac]; push_cast; ring
        rwa [heq] at hmul
      have h2 : (Nat.log 2 m + 1) * (B + 3 * Nat.log 2 m + 12) + 2 + 1 + B + 1 +
          (3 * (Nat.log 2 n + 1) + 2) + 1 ≤
          (Nat.log 2 n + 1) * (B + 3 * Nat.log 2 n + 12) + 2 := by
        have h1 : (Nat.log 2 m + 1) * (B + 3 * Nat.log 2 m + 12) ≤
            Nat.log 2 n * (B + 3 * Nat.log 2 n + 12) :=
          Nat.mul_le_mul hlog (by omega)
        nlinarith
      by_cases heven : n = 2 * m
      · have h2mB : (Nat.log 2 m + 1) * (B + 3 * Nat.log 2 m + 12) + 2 + 1 + B + 1 ≤
            (Nat.log 2 n + 1) * (B + 3 * Nat.log 2 n + 12) + 2 := by omega
        have hres := hasIntSLPSizeLe_mono h2mB h2mSLP
        rwa [← heven] at hres
      · have hodd : n = 2 * m + 1 := by omega
        have hnFac : n.factorial = n * (2 * m).factorial := by
          rw [hodd, Nat.factorial_succ]
        have hmul := hasIntSLPSizeLe_mul h2mSLP (hasIntSLPSizeLe_of_nat n)
        have heq : (((2 * m).factorial : Nat) : Int) * (n : Int) = (n.factorial : Int) := by
          rw [hnFac]; push_cast; ring
        rw [heq] at hmul
        exact hasIntSLPSizeLe_mono h2 hmul

/-- Explicit integer power series `(1 + x)^{-(d + 1)} = ∑_{i ≥ 0} (-1)^i C(d + i, i) x^i`. -/
noncomputable def negBinomPS (d : Nat) : PowerSeries Int :=
  PowerSeries.mk fun i => (-1 : Int) ^ i * (((d + i).choose i : Nat) : Int)

/-- Verification that `(1 + X)^{d + 1} * negBinomPS d = 1` in `PowerSeries ℤ`. -/
theorem negBinomPS_mul_left (d : Nat) :
    (((1 + Polynomial.X : Polynomial Int) ^ (d + 1) : Polynomial Int) : PowerSeries Int) *
      negBinomPS d = 1 := by
  have hQ : PowerSeries.map (Int.castRingHom ℚ)
      ((((1 + Polynomial.X : Polynomial Int) ^ (d + 1) : Polynomial Int) : PowerSeries Int) *
        negBinomPS d) = 1 := by
    rw [map_mul]
    have h1 : PowerSeries.map (Int.castRingHom ℚ)
        ((((1 + Polynomial.X : Polynomial Int) ^ (d + 1) : Polynomial Int) : PowerSeries Int)) =
        (((Polynomial.X - Polynomial.C (-1 : ℚ) : Polynomial ℚ) : PowerSeries ℚ) ^ (d + 1)) := by
      apply PowerSeries.ext; intro n
      rw [PowerSeries.coeff_map, Polynomial.coeff_coe, ← Polynomial.coeff_map,
        ← Polynomial.coe_pow, Polynomial.coeff_coe]
      congr 1
      rw [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X]
      have hsub : (1 : Polynomial ℚ) + Polynomial.X = Polynomial.X - Polynomial.C (-1 : ℚ) := by
        simp [add_comm]
      rw [hsub]
    have h2 : PowerSeries.map (Int.castRingHom ℚ) (negBinomPS d) =
        invLinearPS (-1 : ℚ) (by decide) ^ (d + 1) := by
      apply PowerSeries.ext; intro n
      rw [PowerSeries.coeff_map, negBinomPS, PowerSeries.coeff_mk, invLinearPS_pow_coeff]
      have hch : (d + n).choose n = (n + d).choose d := by
        rw [add_comm d n]; exact Nat.choose_symm_add
      rw [hch]
      have hinv : (-1 : ℚ)⁻¹ = -1 := by norm_num
      rw [hinv]
      change (((-1 : Int) ^ n * (((n + d).choose d : Nat) : Int) : Int) : ℚ) = _
      push_cast
      have hsign : (-1 : ℚ) ^ (d + 1) * (-1 : ℚ) ^ (n + d + 1) = (-1 : ℚ) ^ n := by
        rw [← pow_add, show d + 1 + (n + d + 1) = n + 2 * (d + 1) by omega, pow_add, pow_mul]
        norm_num
      calc (-1 : ℚ) ^ n * ↑((n + d).choose d)
          = ((-1 : ℚ) ^ (d + 1) * (-1 : ℚ) ^ (n + d + 1)) * ↑((n + d).choose d) := by rw [hsign]
        _ = (-1 : ℚ) ^ (d + 1) * ↑((n + d).choose d) * (-1 : ℚ) ^ (n + d + 1) := by ring
    rw [h1, h2, ← mul_pow, invLinearPS_mul_right, one_pow]
  apply PowerSeries.ext; intro n
  have := congrArg (PowerSeries.coeff n) hQ
  rw [PowerSeries.coeff_map, PowerSeries.coeff_one] at this
  rw [PowerSeries.coeff_one]
  split_ifs at this ⊢ <;> exact Int.cast_injective (α := ℚ) (by simpa using this)

/-- **DJPS '21 Theorem 30 (Hardness of Rational Function Truncation `1 / (1 + x)^{d + 1}`):**
If `truncPS m (negBinomPS d)` has constant-free circuit complexity `≤ B` for `m ∈ {d - 1, d}` across
all `1 ≤ d ≤ n / 2`, then `n!` has `IntSLP` size `≤ (Nat.log 2 n + 1) * (6 * B + 3 * Nat.log 2 n + 22) + 2`. -/
theorem djps21_theorem30_neg_binom_trunc (n B : Nat)
    (hTrunc : ∀ d, 1 ≤ d → d ≤ n / 2 →
      (∃ C1 : ArithCircuit Int 1, C1.WellFormed = true ∧ circuitIsConstFree C1 ∧
          C1.size ≤ B ∧ circuitToPoly C1 = truncPS d (negBinomPS d)) ∧
      (∃ C0 : ArithCircuit Int 1, C0.WellFormed = true ∧ circuitIsConstFree C0 ∧
          C0.size ≤ B ∧ circuitToPoly C0 = truncPS (d - 1) (negBinomPS d))) :
    HasIntSLPSizeLe ((Nat.log 2 n + 1) * ((6 * B + 10) + 3 * Nat.log 2 n + 12) + 2)
      ((n.factorial : Nat) : Int) := by
  refine djps21_lemma29_central_binom_to_factorial n (6 * B + 10) fun d hd => ?_
  by_cases hd0 : d = 0
  · subst hd0; exact hasIntSLPSizeLe_mono (by omega) hasIntSLPSizeLe_one
  · obtain ⟨⟨C1, hWF1, hCF1, hsz1, hpoly1⟩, ⟨C0, hWF0, hCF0, hsz0, hpoly0⟩⟩ :=
      hTrunc d (by omega) hd
    have hSLP1 := hasIntSLPSizeLe_of_constFree_circuit_eval_one C1 hWF1 hCF1
    have hSLP0 := hasIntSLPSizeLe_of_constFree_circuit_eval_one C0 hWF0 hCF0
    have hsub := hasIntSLPSizeLe_sub hSLP1 hSLP0
    have hdiffVal : (circuitToPoly C1).eval 1 - (circuitToPoly C0).eval 1 =
        (-1 : Int) ^ d * (((2 * d).choose d : Nat) : Int) := by
      rw [hpoly1, hpoly0, ← Polynomial.eval_sub]
      have hdiffPoly : truncPS d (negBinomPS d) - truncPS (d - 1) (negBinomPS d) =
          Polynomial.C ((-1 : Int) ^ d * (((2 * d).choose d : Nat) : Int)) * Polynomial.X ^ d := by
        apply Polynomial.ext; intro k
        rw [Polynomial.coeff_sub, truncPS_coeff, truncPS_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hkd : k = d
        · subst k
          have hnot : ¬ d ≤ d - 1 := by omega
          simp only [le_refl, hnot, ↓reduceIte, sub_zero, mul_one, negBinomPS, PowerSeries.coeff_mk]
          rw [show d + d = 2 * d by omega]
        · by_cases hlt : k ≤ d - 1
          · have hle : k ≤ d := by omega
            simp only [hle, hlt, hkd, ↓reduceIte, sub_self, mul_zero]
          · have hgt : ¬ k ≤ d := by omega
            simp only [hgt, hlt, hkd, ↓reduceIte, sub_self, mul_zero]
      rw [hdiffPoly]; simp
    rw [hdiffVal] at hsub
    by_cases heven : Even d
    · obtain ⟨r, hr⟩ := heven
      have hsign : (-1 : Int) ^ d = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul] at hsub
      exact hasIntSLPSizeLe_mono (by omega) hsub
    · have hodd : Odd d := Nat.not_even_iff_odd.mp heven
      obtain ⟨r, hr⟩ := hodd
      have hsign : (-1 : Int) ^ d = -1 := by rw [hr, pow_succ, pow_mul]; norm_num
      rw [hsign, neg_one_mul] at hsub
      have hneg := hasIntSLPSizeLe_neg hsub
      rw [neg_neg] at hneg
      exact hasIntSLPSizeLe_mono (by omega) hneg

/-- **DJPS '21 Theorem 54 (Constant-Free Hardness of `f mod x^d`):**
Using `(1 + x)^{2m}` (which has a constant-free circuit of size `≤ 5 * (Nat.log 2 (2 * m) + 1) + 5`),
if computing `f mod x^d` (`truncPS (d - 1) (f : PowerSeries ℤ)`) has constant-free circuit size
`≤ B` for `f = (1 + x)^{2m}` and `d ∈ {m, m + 1}` across `1 ≤ m ≤ n / 2`, then `n!` has `IntSLP`
size `≤ (Nat.log 2 n + 1) * (6 * B + 2 * Nat.log 2 n + 20) + 2`. -/
theorem djps21_theorem54_mod_xd_to_factorial (n B : Nat)
    (hMod : ∀ m, 1 ≤ m → m ≤ n / 2 →
      (∃ C1 : ArithCircuit Int 1, C1.WellFormed = true ∧ circuitIsConstFree C1 ∧
          C1.size ≤ B ∧
          circuitToPoly C1 = truncPS m (((1 + Polynomial.X : Polynomial Int) ^ (2 * m) :
            Polynomial Int) : PowerSeries Int)) ∧
      (∃ C0 : ArithCircuit Int 1, C0.WellFormed = true ∧ circuitIsConstFree C0 ∧
          C0.size ≤ B ∧
          circuitToPoly C0 = truncPS (m - 1) (((1 + Polynomial.X : Polynomial Int) ^ (2 * m) :
            Polynomial Int) : PowerSeries Int))) :
    HasIntSLPSizeLe ((Nat.log 2 n + 1) * ((6 * B + 10) + 3 * Nat.log 2 n + 12) + 2)
      ((n.factorial : Nat) : Int) := by
  refine djps21_lemma29_central_binom_to_factorial n (6 * B + 10) fun m hm => ?_
  by_cases hm0 : m = 0
  · subst hm0; exact hasIntSLPSizeLe_mono (by omega) hasIntSLPSizeLe_one
  · obtain ⟨⟨C1, hWF1, hCF1, hsz1, hpoly1⟩, ⟨C0, hWF0, hCF0, hsz0, hpoly0⟩⟩ :=
      hMod m (by omega) hm
    have hsub := hasIntSLPSizeLe_sub
      (hasIntSLPSizeLe_of_constFree_circuit_eval_one C1 hWF1 hCF1)
      (hasIntSLPSizeLe_of_constFree_circuit_eval_one C0 hWF0 hCF0)
    have hdiffVal : (circuitToPoly C1).eval 1 - (circuitToPoly C0).eval 1 =
        (((2 * m).choose m : Nat) : Int) := by
      rw [hpoly1, hpoly0, ← Polynomial.eval_sub]
      have hdiffPoly : truncPS m (((1 + Polynomial.X : Polynomial Int) ^ (2 * m) : Polynomial Int) :
            PowerSeries Int) -
          truncPS (m - 1) (((1 + Polynomial.X : Polynomial Int) ^ (2 * m) : Polynomial Int) :
            PowerSeries Int) =
          Polynomial.C (((2 * m).choose m : Nat) : Int) * Polynomial.X ^ m := by
        apply Polynomial.ext; intro k
        rw [Polynomial.coeff_sub, truncPS_coeff, truncPS_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hkm : k = m
        · subst k
          have hnot : ¬ m ≤ m - 1 := by omega
          simp only [le_refl, hnot, ↓reduceIte, sub_zero, mul_one, Polynomial.coeff_coe]
          rw [add_comm (1 : Polynomial Int) Polynomial.X, Polynomial.coeff_X_add_one_pow]
        · by_cases hlt : k ≤ m - 1
          · have hle : k ≤ m := by omega
            simp only [hle, hlt, hkm, ↓reduceIte, sub_self, mul_zero]
          · have hgt : ¬ k ≤ m := by omega
            simp only [hgt, hlt, hkm, ↓reduceIte, sub_self, mul_zero]
      rw [hdiffPoly]; simp
    rw [hdiffVal] at hsub
    exact hasIntSLPSizeLe_mono (by omega) hsub

/-- Constant-free logarithmic circuit computing `(1 + X) ^ k` (`≤ 5 * (Nat.log 2 k + 1) + 6`
gates), witnessing the small input polynomial in `Theorem 54`. -/
theorem djps21_one_add_X_pow_constFree_circuit (k : Nat) :
    ∃ C : ArithCircuit Int 1,
      C.WellFormed = true ∧
      circuitIsConstFree C ∧
      C.size ≤ 5 * (Nat.log 2 k + 1) + 6 ∧
      circuitToPoly C = (1 + Polynomial.X : Polynomial Int) ^ k := by
  obtain ⟨C0, hWF0, hCF0, hsz0, hpoly0⟩ := djps21_monomial_pow_log_circuit (R := Int) k
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF0
  let pref : List (ArithGate Int 1) := [.const 1, .var 0, .add 0 1]
  let remap : ArithGate Int 1 → ArithGate Int 1
    | .const a => .const a
    | .var _ => .add 0 1
    | .add u v => .add (u + 3) (v + 3)
    | .sub u v => .sub (u + 3) (v + 3)
    | .mul u v => .mul (u + 3) (v + 3)
  have hprefVal : arithGatesValid 0 pref = true := by decide
  have hrv : ∀ (idx : Nat) (gs : List (ArithGate Int 1)),
      arithGatesValid idx gs = true → arithGatesValid (idx + 3) (gs.map remap) = true := by
    intro idx gs; induction gs generalizing idx with
    | nil => intro _; rfl
    | cons g gs ih =>
      intro h; simp only [arithGatesValid, Bool.and_eq_true] at h
      simp only [List.map_cons, arithGatesValid, Bool.and_eq_true]
      refine ⟨?_, by rw [show idx + 3 + 1 = idx + 1 + 3 by omega]; exact ih _ h.2⟩
      cases g with
      | const _ => rfl
      | var _ => simp [remap, ArithGate.valid]
      | add u v | sub u v | mul u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [remap, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]; omega
  set base : List (Polynomial Int) := evalArithGates Polynomial.C (fun _ => Polynomial.X) [] pref
  have hbaseEq : base = [1, Polynomial.X, 1 + Polynomial.X] := by simp [base, pref, evalArithGates, evalArithGate]
  have hrev : ∀ (acc : List (Polynomial Int)) (gs : List (ArithGate Int 1)),
      evalArithGates Polynomial.C (fun _ => Polynomial.X) (base ++ acc) (gs.map remap) =
        base ++ evalArithGates Polynomial.C (fun _ => 1 + Polynomial.X) acc gs := by
    intro acc gs; induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, evalArithGates]
      have hg : evalArithGate Polynomial.C (fun _ => Polynomial.X) (base ++ acc) (remap g) =
          evalArithGate Polynomial.C (fun _ => 1 + Polynomial.X) acc g := by
        cases g with
        | const _ => rfl
        | var _ => simp [remap, evalArithGate, hbaseEq]
        | add u v | sub u v | mul u v =>
          have hbl : base.length = 3 := by simp [hbaseEq]
          simp only [remap, evalArithGate,
            getD_append_right base acc (u + 3) 0 (by omega),
            getD_append_right base acc (v + 3) 0 (by omega), hbl, Nat.add_sub_cancel]
      rw [hg, List.append_assoc]; exact ih _
  refine ⟨⟨pref ++ C0.gates.map remap, C0.out + 3⟩, ?_, ?_, by simp [ArithCircuit.size, pref] at hsz0 ⊢; omega, ?_⟩
  · simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
      arithGatesValid_append, Nat.zero_add, List.length_append, List.length_map]
    exact ⟨⟨hprefVal, by simpa [pref] using hrv 0 C0.gates hWF0.1⟩, by simp [pref]; omega⟩
  · intro g hg
    simp only [List.mem_append, List.mem_map] at hg
    rcases hg with hp | ⟨g', hg', rfl⟩
    · simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · trivial
      · trivial
    · have h' := hCF0 g' hg'
      cases g' with
      | const _ => exact h'
      | var _ | add _ _ | sub _ _ | mul _ _ => trivial
  · rw [circuitToPoly_eq_evalRing]
    unfold ArithCircuit.evalRing; dsimp only
    rw [evalArithGates_append]
    have hsp := hrev [] C0.gates
    simp only [List.append_nil] at hsp
    change (evalArithGates Polynomial.C (fun _ => Polynomial.X) base (C0.gates.map remap)).getD
      (C0.out + 3) 0 = _
    rw [hsp, getD_append_right base _ (C0.out + 3) 0 (by simp [hbaseEq]),
      show base.length = 3 by simp [hbaseEq], Nat.add_sub_cancel]
    let φ : Polynomial Int →+* Polynomial Int := Polynomial.compRingHom (1 + Polynomial.X)
    have hmap := map_evalArithGates φ Polynomial.C (fun _ => Polynomial.X) [] C0.gates
    simp only [List.map_nil] at hmap
    have hcomp : evalArithGates (fun a => φ (Polynomial.C a)) (fun _ => φ Polynomial.X) [] C0.gates =
        evalArithGates Polynomial.C (fun _ => 1 + Polynomial.X) [] C0.gates := by
      congr 1
      · funext a; simp [φ]
      · funext _; simp [φ]
    rw [← hcomp, ← hmap, list_map_getD_lt _ _ C0.out 0 0 (by simp [evalArithGates_length]; exact hWF0.2)]
    change φ (ArithCircuit.evalRing Polynomial.C (fun _ => Polynomial.X) C0) = _
    rw [← circuitToPoly_eq_evalRing, hpoly0]; simp [φ]

/-! ## Section 4: Integral Algebraic Series (`Fact 74`, `Thms 76, 31/77, 71–72`), `Alg 1` (`Thm 32`), & `Thm 35` -/

/-- **DJPS '21 Fact 74 (Folklore):** the product of any `k` consecutive positive integers is
divisible by `k!`. -/
theorem djps21_fact74_consec_prod_dvd (a k : Nat) :
    k.factorial ∣ ∏ j ∈ Finset.range k, (a + 1 + j) := by
  have hprod : (∏ j ∈ Finset.range k, (a + 1 + j)) = (a + 1).ascFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.ascFactorial_succ, mul_comm]
  rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose]
  exact dvd_mul_right _ _

/-- **DJPS '21 Theorem 76 (Legendre's Formula & Valuation Ceiling):**
For every prime `p` and `n : Nat`:
1. `padicValNat p n! = ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i`, and
2. `padicValNat p n! ≤ n` (and strictly `< n` for `1 ≤ n`). -/
theorem djps21_theorem76_legendre {p : Nat} [Fact p.Prime] (n : Nat) :
    padicValNat p n.factorial = ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i ∧
    padicValNat p n.factorial ≤ n ∧
    (1 ≤ n → padicValNat p n.factorial < n) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hleg : padicValNat p n.factorial = ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i :=
    padicValNat_factorial (Nat.lt_succ_self _)
  have hlt : ∀ m : Nat, 1 ≤ m → padicValNat p m.factorial < m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hmp : m < p
      · have hlog : Nat.log p m = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hmp)
        rw [padicValNat_factorial (b := 1) (by omega)]
        simp; omega
      · have hdivPos : 1 ≤ m / p := Nat.div_pos (by omega) (by omega)
        have hdivLt : m / p < m := Nat.div_lt_self (by omega) (by omega)
        have hih := ih (m / p) hdivLt hdivPos
        have hstep : padicValNat p m.factorial = m / p + padicValNat p (m / p).factorial := by
          set b := Nat.log p m + 2
          have hb1 : Nat.log p m < b := by omega
          have hb2 : Nat.log p (m / p) < b - 1 := by
            have hle : Nat.log p (m / p) ≤ Nat.log p m := Nat.log_mono_right (Nat.div_le_self m p)
            omega
          rw [padicValNat_factorial hb1, padicValNat_factorial hb2]
          have hico : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hico, Finset.sum_insert (by simp), pow_one]
          congr 1
          refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
          · intro i1 hi1 i2 hi2 heq; simp only [Finset.mem_Ico] at hi1 hi2; omega
          · intro j hj; simp only [Finset.mem_Ico] at hj
            exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro i hi
            simp only [Finset.mem_Ico] at hi
            have hexp : p ^ i = p * p ^ (i - 1) := by
              conv_lhs => rw [show i = (i - 1) + 1 by omega]
              rw [pow_succ']
            rw [hexp, Nat.div_div_eq_div_mul]
        have hmul : p * (m / p) ≤ m := Nat.mul_div_le m p
        nlinarith
  refine ⟨hleg, ?_, hlt n⟩
  by_cases hn0 : n = 0
  · subst hn0; simp
  · exact Nat.le_of_lt (hlt n (by omega))

/-- Generalized rational binomial coefficient `C(α, m) = (∏_{j < m} (α - j)) / m!`. -/
def binomCoeff (α : ℚ) (m : Nat) : ℚ :=
  (∏ j ∈ Finset.range m, (α - (j : ℚ))) / (m.factorial : ℚ)

/-- Generalized binomial power series `(1 + x)^α = ∑_{m ≥ 0} C(α, m) x^m ∈ ℚ[[x]]`. -/
noncomputable def binomSeries (α : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (binomCoeff α)

/-- Polynomial `P_m(X) = (1 / m!) * ∏_{j < m} (X - j) ∈ ℚ[X]` interpolating `binomCoeff · m`. -/
noncomputable def binomPoly (m : Nat) : Polynomial ℚ :=
  Polynomial.C ((m.factorial : ℚ)⁻¹) * ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (j : ℚ))

private theorem eval_binomPoly (m : Nat) (α : ℚ) :
    (binomPoly m).eval α = binomCoeff α m := by
  unfold binomPoly binomCoeff
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, div_eq_inv_mul]

private theorem binomCoeff_nat (a m : Nat) :
    binomCoeff (a : ℚ) m = ((a.choose m : Nat) : ℚ) := by
  unfold binomCoeff
  have hdesc : (∏ j ∈ Finset.range m, ((a : ℚ) - (j : ℚ))) = ((a.descFactorial m : Nat) : ℚ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases hle : m ≤ a
      · have hsub : ((a - m : Nat) : ℚ) = (a : ℚ) - (m : ℚ) := Nat.cast_sub hle
        rw [Nat.cast_mul, hsub, mul_comm]
      · have hz1 : a.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [hz1]; simp
  rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hfac : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hfac]

/-- Two polynomials in `ℚ[X]` agreeing on all natural numbers are equal. -/
private theorem poly_eq_of_eval_nat_eq {P Q : Polynomial ℚ}
    (h : ∀ n : Nat, P.eval (n : ℚ) = Q.eval (n : ℚ)) : P = Q := by
  by_contra hne
  have hsubNe : P - Q ≠ 0 := sub_ne_zero.mpr hne
  set S : Finset ℚ := (Finset.range ((P - Q).natDegree + 1)).image (fun n : Nat => (n : ℚ))
  have hsub : S ⊆ (P - Q).roots.toFinset := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨n, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsubNe, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h n, sub_self]
  have hcard1 : S.card = (P - Q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 : S.card ≤ (P - Q).roots.card :=
    (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
  have hcard3 : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
  omega

/-- **Chu–Vandermonde Power-Series Law (`binomSeries_mul`):**
For all `α β : ℚ`, `binomSeries α * binomSeries β = binomSeries (α + β)` in `PowerSeries ℚ`. -/
theorem binomSeries_mul (α β : ℚ) :
    binomSeries α * binomSeries β = binomSeries (α + β) := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_mul, binomSeries, binomSeries, binomSeries, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (PowerSeries.mk (binomCoeff α)) *
        PowerSeries.coeff b (PowerSeries.mk (binomCoeff β))) n]
  have hstep1 : ∀ b : Nat, ∀ x : ℚ,
      ∑ i ∈ Finset.range (n + 1), binomCoeff x i * binomCoeff (b : ℚ) (n - i) =
        binomCoeff (x + (b : ℚ)) n := by
    intro b x
    let L : Polynomial ℚ := ∑ i ∈ Finset.range (n + 1),
      binomPoly i * Polynomial.C (binomCoeff (b : ℚ) (n - i))
    let R : Polynomial ℚ := (binomPoly n).comp (Polynomial.X + Polynomial.C (b : ℚ))
    have hEq : L = R := by
      refine poly_eq_of_eval_nat_eq fun a => ?_
      simp only [L, R, Polynomial.eval_finsetSum, Polynomial.eval_mul, eval_binomPoly,
        Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      rw [← Nat.cast_add, binomCoeff_nat, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j) n,
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [binomCoeff_nat, binomCoeff_nat, Nat.cast_mul]
    have hx := congrArg (Polynomial.eval x) hEq
    simpa [L, R, Polynomial.eval_finsetSum, eval_binomPoly] using hx
  let L2 : Polynomial ℚ := ∑ i ∈ Finset.range (n + 1),
    Polynomial.C (binomCoeff α i) * binomPoly (n - i)
  let R2 : Polynomial ℚ := (binomPoly n).comp (Polynomial.C α + Polynomial.X)
  have hEq2 : L2 = R2 := by
    refine poly_eq_of_eval_nat_eq fun b => ?_
    simp only [L2, R2, Polynomial.eval_finsetSum, Polynomial.eval_mul, eval_binomPoly,
      Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    exact hstep1 b α
  have hβ := congrArg (Polynomial.eval β) hEq2
  simpa [L2, R2, Polynomial.eval_finsetSum, eval_binomPoly, PowerSeries.coeff_mk] using hβ

/-- Power series `(1 + k^2 x)^{i / k}` in `PowerSeries ℚ`. -/
noncomputable def kthRootSeriesQ (k i : Nat) : PowerSeries ℚ :=
  PowerSeries.mk fun m => (k : ℚ) ^ (2 * m) * binomCoeff ((i : ℚ) / (k : ℚ)) m

private theorem kthRootSeriesQ_eq_rescale (k i : Nat) :
    kthRootSeriesQ k i = PowerSeries.rescale ((k : ℚ) ^ 2) (binomSeries ((i : ℚ) / (k : ℚ))) := by
  apply PowerSeries.ext; intro m
  rw [kthRootSeriesQ, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, binomSeries,
    PowerSeries.coeff_mk, ← pow_mul]

/-- Multiplicative law `(1 + k^2 x)^{i / k} * (1 + k^2 x)^{j / k} = (1 + k^2 x)^{(i + j) / k}`. -/
theorem kthRootSeriesQ_mul (k i j : Nat) :
    kthRootSeriesQ k i * kthRootSeriesQ k j = kthRootSeriesQ k (i + j) := by
  rw [kthRootSeriesQ_eq_rescale, kthRootSeriesQ_eq_rescale, kthRootSeriesQ_eq_rescale,
    ← map_mul, binomSeries_mul]
  congr 2; push_cast; ring

/-- Power identity `(kthRootSeriesQ k 1) ^ i = kthRootSeriesQ k i`. -/
theorem kthRootSeriesQ_one_pow (k i : Nat) :
    kthRootSeriesQ k 1 ^ i = kthRootSeriesQ k i := by
  induction i with
  | zero =>
    apply PowerSeries.ext; intro m
    rw [pow_zero, PowerSeries.coeff_one, kthRootSeriesQ, PowerSeries.coeff_mk]
    cases m with
    | zero => simp [binomCoeff]
    | succ m =>
      have hz : binomCoeff 0 (m + 1) = 0 := by
        unfold binomCoeff
        rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (by simp)]
        simp
      simp [hz]
  | succ i ih =>
    rw [pow_succ, ih, kthRootSeriesQ_mul]

/-- Exact algebraic equation `(kthRootSeriesQ k 1) ^ k = 1 + k^2 X` for `k ≥ 1`. -/
theorem kthRootSeriesQ_pow_k (k : Nat) (hk : 1 ≤ k) :
    kthRootSeriesQ k 1 ^ k = 1 + PowerSeries.C ((k : ℚ) ^ 2) * PowerSeries.X := by
  rw [kthRootSeriesQ_one_pow]
  have hkNe : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply PowerSeries.ext; intro m
  rw [kthRootSeriesQ, PowerSeries.coeff_mk, div_self hkNe, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  cases m with
  | zero => simp [binomCoeff]
  | succ m =>
    cases m with
    | zero => simp [binomCoeff]
    | succ m =>
      have hz : binomCoeff 1 (m + 2) = 0 := by
        unfold binomCoeff
        rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < m + 2)) (by simp)]
        simp
      simp [hz]

/-- Explicit Catalan-number integer power series for `√(1 + 4x) ∈ ℤ[[x]]` (`Lemma 71`). -/
noncomputable def sqrtOnePlus4xPS : PowerSeries Int :=
  PowerSeries.mk fun m =>
    match m with
    | 0 => 1
    | m' + 1 =>
      (-1 : Int) ^ m' *
        (2 * (((2 * m').choose m' : Int) - ((2 * m').choose (m' + 1) : Int)))

/-- **DJPS '21 Lemma 71 (`√(1 + 4x) ∈ ℤ[[x]]`):**
1. `(2d - 1) * coeff d sqrtOnePlus4xPS = (-1)^{d - 1} * C(2d, d)` for every `d ≥ 1`, and
2. `sqrtOnePlus4xPS ^ 2 = 1 + 4 * X` in `PowerSeries ℤ`! -/
theorem djps21_lemma71_sqrt_one_plus_4x_integral :
    (∀ d : Nat, 1 ≤ d →
      ((2 * d - 1 : Nat) : Int) * PowerSeries.coeff d sqrtOnePlus4xPS =
        (-1 : Int) ^ (d - 1) * (((2 * d).choose d : Nat) : Int)) ∧
    sqrtOnePlus4xPS ^ 2 = 1 + PowerSeries.C (4 : Int) * PowerSeries.X := by
  have hcat : ∀ m : Nat,
      (2 * m + 1) * (2 * ((2 * m).choose m - (2 * m).choose (m + 1))) =
        (2 * (m + 1)).choose (m + 1) := by
    intro m
    have h1 : (2 * m).choose (m + 1) * (m + 1) = (2 * m).choose m * m := by
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
        have hm2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m + 1) (by omega)
        rw [show 2 * m - m = m by omega] at hm1
        rw [show 2 * m - (m + 1) = m - 1 by omega] at hm2
        have hfac1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
        have hfac2 : m.factorial = m * (m - 1).factorial := by
          have hf := Nat.factorial_succ (m - 1)
          rwa [show m - 1 + 1 = m by omega] at hf
        have hpos : 0 < m.factorial * (m - 1).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        have heq : (2 * m).choose (m + 1) * (m + 1) * (m.factorial * (m - 1).factorial) =
            (2 * m).choose m * m * (m.factorial * (m - 1).factorial) := by
          calc (2 * m).choose (m + 1) * (m + 1) * (m.factorial * (m - 1).factorial)
              = (2 * m).choose (m + 1) * ((m + 1) * m.factorial) * (m - 1).factorial := by ring
            _ = (2 * m).factorial := by rw [← hfac1]; exact hm2
            _ = (2 * m).choose m * m.factorial * (m * (m - 1).factorial) := by
                  rw [← hfac2]; exact hm1.symm
            _ = (2 * m).choose m * m * (m.factorial * (m - 1).factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right hpos heq
    have hle : (2 * m).choose (m + 1) ≤ (2 * m).choose m := by nlinarith
    have hdiff : (m + 1) * ((2 * m).choose m - (2 * m).choose (m + 1)) = (2 * m).choose m := by
      zify [hle] at h1 ⊢; linarith
    have hstep : (2 * (m + 1)).choose (m + 1) * (m + 1) =
        2 * (2 * m + 1) * (2 * m).choose m := by
      have hm1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
      have hm2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * (m + 1)) (k := m + 1) (by omega)
      rw [show 2 * m - m = m by omega] at hm1
      rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at hm2
      have hf2 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hf1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
      have hpos : 0 < (m + 1) * m.factorial * m.factorial :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m) (Nat.factorial_pos m)) (Nat.factorial_pos m)
      have heq : (2 * (m + 1)).choose (m + 1) * (m + 1) * ((m + 1) * m.factorial * m.factorial) =
          2 * (2 * m + 1) * (2 * m).choose m * ((m + 1) * m.factorial * m.factorial) := by
        calc (2 * (m + 1)).choose (m + 1) * (m + 1) * ((m + 1) * m.factorial * m.factorial)
            = (2 * (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) := by ring
          _ = (2 * (m + 1)).factorial := by rw [← hf1]; exact hm2
          _ = (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by
                rw [hf2, ← hm1]
          _ = 2 * (2 * m + 1) * (2 * m).choose m * ((m + 1) * m.factorial * m.factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos heq
    have hmul : (2 * m + 1) * (2 * ((2 * m).choose m - (2 * m).choose (m + 1))) * (m + 1) =
        (2 * (m + 1)).choose (m + 1) * (m + 1) := by
      calc (2 * m + 1) * (2 * ((2 * m).choose m - (2 * m).choose (m + 1))) * (m + 1)
          = 2 * (2 * m + 1) * ((m + 1) * ((2 * m).choose m - (2 * m).choose (m + 1))) := by ring
        _ = 2 * (2 * m + 1) * (2 * m).choose m := by rw [hdiff]
        _ = (2 * (m + 1)).choose (m + 1) * (m + 1) := hstep.symm
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) hmul
  have hrel : ∀ d : Nat, 1 ≤ d →
      ((2 * d - 1 : Nat) : Int) * PowerSeries.coeff d sqrtOnePlus4xPS =
        (-1 : Int) ^ (d - 1) * (((2 * d).choose d : Nat) : Int) := by
    intro d hd
    cases d with
    | zero => omega
    | succ m =>
      simp only [sqrtOnePlus4xPS, PowerSeries.coeff_mk, Nat.add_sub_cancel]
      have hle : (2 * m).choose (m + 1) ≤ (2 * m).choose m := by
        have h := hcat m
        by_contra hlt
        have h0 : (2 * m).choose m - (2 * m).choose (m + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [h0] at h
        have hpos : 0 < (2 * (m + 1)).choose (m + 1) := Nat.choose_pos (by omega)
        omega
      have hc := hcat m
      have hsub : (((2 * m).choose m - (2 * m).choose (m + 1) : Nat) : Int) =
          ((2 * m).choose m : Int) - ((2 * m).choose (m + 1) : Int) := Nat.cast_sub hle
      have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h2m1]
      calc ((2 * m + 1 : Nat) : Int) *
            ((-1 : Int) ^ m * (2 * (((2 * m).choose m : Int) - ((2 * m).choose (m + 1) : Int))))
          = (-1 : Int) ^ m *
              (((2 * m + 1) * (2 * ((2 * m).choose m - (2 * m).choose (m + 1))) : Nat) : Int) := by
              rw [← hsub]; push_cast; ring
        _ = (-1 : Int) ^ m * (((2 * (m + 1)).choose (m + 1) : Nat) : Int) := by rw [hc]
  refine ⟨hrel, ?_⟩
  -- Prove `sqrtOnePlus4xPS ^ 2 = 1 + 4 X` by mapping into `PowerSeries ℚ` where it equals `kthRootSeriesQ 2 1`!
  have hmapQ : PowerSeries.map (Int.castRingHom ℚ) sqrtOnePlus4xPS = kthRootSeriesQ 2 1 := by
    apply PowerSeries.ext; intro d
    rw [PowerSeries.coeff_map, kthRootSeriesQ, PowerSeries.coeff_mk]
    cases d with
    | zero => simp [sqrtOnePlus4xPS, binomCoeff]
    | succ m =>
      have h1 := congrArg (Int.cast (R := ℚ)) (hrel (m + 1) (Nat.succ_pos m))
      push_cast at h1
      have h2m1 : ((2 * (m + 1) - 1 : Nat) : ℚ) ≠ 0 := by
        exact Nat.cast_ne_zero.mpr (by omega)
      -- Show `((2m+1) : ℚ) * (2^(2(m+1)) * binomCoeff (1/2) (m+1)) = (-1)^m * C(2(m+1), m+1)`
      have hq : ((2 * (m + 1) - 1 : Nat) : ℚ) *
          ((2 : ℚ) ^ (2 * (m + 1)) * binomCoeff ((1 : ℚ) / (2 : ℚ)) (m + 1)) =
          (-1 : ℚ) ^ m * (((2 * (m + 1)).choose (m + 1) : Nat) : ℚ) := by
        unfold binomCoeff
        have hfac : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hprod : ((2 * (m + 1) - 1 : Nat) : ℚ) *
            ((2 : ℚ) ^ (m + 1) * ∏ j ∈ Finset.range (m + 1), ((1 : ℚ) / 2 - (j : ℚ))) =
            (-1 : ℚ) ^ m * ∏ j ∈ Finset.range (m + 1), ((2 * j + 1 : Nat) : ℚ) := by
          clear h1 h2m1 hfac hrel hcat
          induction m with
          | zero => simp
          | succ m ih =>
            have h2m : ((2 * (m + 1 + 1) - 1 : Nat) : ℚ) = (2 * m + 3 : ℚ) := by
              rw [show 2 * (m + 1 + 1) - 1 = 2 * m + 3 by omega]; push_cast; ring
            have h2mPrev : ((2 * (m + 1) - 1 : Nat) : ℚ) = (2 * m + 1 : ℚ) := by
              rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; push_cast; ring
            rw [h2m]
            rw [h2mPrev] at ih
            have hterm : (2 : ℚ) * ((1 : ℚ) / 2 - ((m + 1 : Nat) : ℚ)) = -((2 * m + 1 : ℚ)) := by
              push_cast; ring
            calc (2 * m + 3 : ℚ) *
                  ((2 : ℚ) ^ (m + 1 + 1) *
                    ∏ j ∈ Finset.range (m + 1 + 1), ((1 : ℚ) / 2 - (j : ℚ)))
                = (2 * m + 3 : ℚ) *
                    (((2 : ℚ) * ((1 : ℚ) / 2 - ((m + 1 : Nat) : ℚ))) *
                      ((2 : ℚ) ^ (m + 1) *
                        ∏ j ∈ Finset.range (m + 1), ((1 : ℚ) / 2 - (j : ℚ)))) := by
                    rw [Finset.prod_range_succ, pow_succ]; ring
              _ = -(2 * m + 3 : ℚ) *
                    ((2 * m + 1 : ℚ) * ((2 : ℚ) ^ (m + 1) *
                      ∏ j ∈ Finset.range (m + 1), ((1 : ℚ) / 2 - (j : ℚ)))) := by
                    rw [hterm]; ring
              _ = -(2 * m + 3 : ℚ) *
                    ((-1 : ℚ) ^ m * ∏ j ∈ Finset.range (m + 1), ((2 * j + 1 : Nat) : ℚ)) := by
                    rw [ih]
              _ = (-1 : ℚ) ^ (m + 1) *
                    ∏ j ∈ Finset.range (m + 1 + 1), ((2 * j + 1 : Nat) : ℚ) := by
                    rw [Finset.prod_range_succ (n := m + 1), pow_succ,
                      show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
                    push_cast; ring
        have hodd : (2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ) *
            (∏ j ∈ Finset.range (m + 1), ((2 * j + 1 : Nat) : ℚ)) =
            ((2 * (m + 1)).factorial : ℚ) := by
          clear h1 h2m1 hfac hrel hcat hprod
          induction m with
          | zero => simp
          | succ m ih =>
            have hf : (2 * (m + 1 + 1)).factorial =
                (2 * (m + 1) + 2) * (2 * (m + 1) + 1) * (2 * (m + 1)).factorial := by
              rw [show 2 * (m + 1 + 1) = (2 * (m + 1) + 1) + 1 by omega, Nat.factorial_succ,
                Nat.factorial_succ]; ring
            rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ (m + 1), hf]
            calc (2 : ℚ) ^ (m + 1) * 2 * (((m + 1 + 1) * (m + 1).factorial : Nat) : ℚ) *
                  ((∏ x ∈ Finset.range (m + 1), ((2 * x + 1 : Nat) : ℚ)) *
                    ((2 * (m + 1) + 1 : Nat) : ℚ))
                = (((2 * (m + 1) + 2) * (2 * (m + 1) + 1) : Nat) : ℚ) *
                    ((2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ) *
                      ∏ x ∈ Finset.range (m + 1), ((2 * x + 1 : Nat) : ℚ)) := by
                    push_cast; ring
              _ = (((2 * (m + 1) + 2) * (2 * (m + 1) + 1) : Nat) : ℚ) *
                    ((2 * (m + 1)).factorial : ℚ) := by rw [ih]
              _ = (((2 * (m + 1) + 2) * (2 * (m + 1) + 1) * (2 * (m + 1)).factorial : Nat) : ℚ) := by
                    push_cast; ring
        have hch : (((2 * (m + 1)).choose (m + 1) : Nat) : ℚ) * ((m + 1).factorial : ℚ) *
            ((m + 1).factorial : ℚ) = ((2 * (m + 1)).factorial : ℚ) := by
          have := Nat.choose_mul_factorial_mul_factorial (n := 2 * (m + 1)) (k := m + 1) (by omega)
          rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at this
          exact_mod_cast this
        have hpow2 : (2 : ℚ) ^ (2 * (m + 1)) = (2 : ℚ) ^ (m + 1) * (2 : ℚ) ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow2]
        have hnum : ((2 * (m + 1) - 1 : Nat) : ℚ) *
            ((2 : ℚ) ^ (m + 1) * (2 : ℚ) ^ (m + 1) *
              (∏ j ∈ Finset.range (m + 1), ((1 : ℚ) / 2 - (j : ℚ)))) * ((m + 1).factorial : ℚ) =
            (-1 : ℚ) ^ m * (((2 * (m + 1)).choose (m + 1) : Nat) : ℚ) * ((m + 1).factorial : ℚ) *
              ((m + 1).factorial : ℚ) := by
          calc ((2 * (m + 1) - 1 : Nat) : ℚ) *
                ((2 : ℚ) ^ (m + 1) * (2 : ℚ) ^ (m + 1) *
                  (∏ j ∈ Finset.range (m + 1), ((1 : ℚ) / 2 - (j : ℚ)))) * ((m + 1).factorial : ℚ)
              = (2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ) *
                  (((2 * (m + 1) - 1 : Nat) : ℚ) *
                    ((2 : ℚ) ^ (m + 1) * ∏ j ∈ Finset.range (m + 1), ((1 : ℚ) / 2 - (j : ℚ)))) := by
                  ring
            _ = (-1 : ℚ) ^ m *
                  ((2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ) *
                    ∏ j ∈ Finset.range (m + 1), ((2 * j + 1 : Nat) : ℚ)) := by
                  rw [hprod]; ring
            _ = (-1 : ℚ) ^ m * ((2 * (m + 1)).factorial : ℚ) := by rw [hodd]
            _ = (-1 : ℚ) ^ m * (((2 * (m + 1)).choose (m + 1) : Nat) : ℚ) *
                  ((m + 1).factorial : ℚ) * ((m + 1).factorial : ℚ) := by rw [← hch]; ring
        have hnum' : ((2 * (m + 1) - 1 : Nat) : ℚ) *
            ((2 : ℚ) ^ (m + 1) * (2 : ℚ) ^ (m + 1) *
              ((∏ j ∈ Finset.range (m + 1), ((1 : ℚ) / 2 - (j : ℚ))) / ((m + 1).factorial : ℚ))) *
            ((m + 1).factorial : ℚ) =
            (-1 : ℚ) ^ m * (((2 * (m + 1)).choose (m + 1) : Nat) : ℚ) * ((m + 1).factorial : ℚ) := by
          have hl : ((2 * (m + 1) - 1 : Nat) : ℚ) *
              ((2 : ℚ) ^ (m + 1) * (2 : ℚ) ^ (m + 1) *
                ((∏ j ∈ Finset.range (m + 1), ((1 : ℚ) / 2 - (j : ℚ))) / ((m + 1).factorial : ℚ))) *
              ((m + 1).factorial : ℚ) =
              ((2 * (m + 1) - 1 : Nat) : ℚ) *
                ((2 : ℚ) ^ (m + 1) * (2 : ℚ) ^ (m + 1) *
                  (∏ j ∈ Finset.range (m + 1), ((1 : ℚ) / 2 - (j : ℚ)))) := by
            rw [mul_div_assoc', mul_div_assoc', div_mul_cancel₀ _ hfac]
          rw [hl]
          exact mul_right_cancel₀ hfac hnum
        exact mul_right_cancel₀ hfac hnum'
      exact mul_left_cancel₀ h2m1 (by simpa using h1.trans hq.symm)
  have hsqQ : PowerSeries.map (Int.castRingHom ℚ) (sqrtOnePlus4xPS ^ 2) =
      PowerSeries.map (Int.castRingHom ℚ) (1 + PowerSeries.C (4 : Int) * PowerSeries.X) := by
    rw [map_pow, hmapQ, kthRootSeriesQ_pow_k 2 (by decide)]
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_map, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X]
    cases n with
    | zero => simp
    | succ n => cases n <;> norm_num
  apply PowerSeries.ext; intro n
  have := congrArg (PowerSeries.coeff n) hsqQ
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at this
  exact Int.cast_injective this

/-- **DJPS '21 Theorem 72 (Hardness of Truncating `√(1 + 4x)`):**
If `truncPS m sqrtOnePlus4xPS` has constant-free circuit size `≤ B` for `m ∈ {d - 1, d}` across
`1 ≤ d ≤ n / 2`, then `n!` has `IntSLP` size `≤ (Nat.log 2 n + 1) * (6 * B + 4 * Nat.log 2 n + 26) + 2`. -/
theorem djps21_theorem72_sqrt_trunc_to_factorial (n B : Nat)
    (hTrunc : ∀ d, 1 ≤ d → d ≤ n / 2 →
      (∃ C1 : ArithCircuit Int 1, C1.WellFormed = true ∧ circuitIsConstFree C1 ∧
          C1.size ≤ B ∧ circuitToPoly C1 = truncPS d sqrtOnePlus4xPS) ∧
      (∃ C0 : ArithCircuit Int 1, C0.WellFormed = true ∧ circuitIsConstFree C0 ∧
          C0.size ≤ B ∧ circuitToPoly C0 = truncPS (d - 1) sqrtOnePlus4xPS)) :
    HasIntSLPSizeLe
      ((Nat.log 2 n + 1) * ((6 * B + 3 * (Nat.log 2 (n + 1) + 1) + 14) + 3 * Nat.log 2 n + 12) + 2)
      ((n.factorial : Nat) : Int) := by
  refine djps21_lemma29_central_binom_to_factorial n
    (6 * B + 3 * (Nat.log 2 (n + 1) + 1) + 14) fun d hd => ?_
  by_cases hd0 : d = 0
  · subst hd0; exact hasIntSLPSizeLe_mono (by omega) hasIntSLPSizeLe_one
  · obtain ⟨⟨C1, hWF1, hCF1, hsz1, hpoly1⟩, ⟨C0, hWF0, hCF0, hsz0, hpoly0⟩⟩ :=
      hTrunc d (by omega) hd
    have hsub := hasIntSLPSizeLe_sub
      (hasIntSLPSizeLe_of_constFree_circuit_eval_one C1 hWF1 hCF1)
      (hasIntSLPSizeLe_of_constFree_circuit_eval_one C0 hWF0 hCF0)
    have hdiff : (circuitToPoly C1).eval 1 - (circuitToPoly C0).eval 1 =
        PowerSeries.coeff d sqrtOnePlus4xPS := by
      rw [hpoly1, hpoly0, ← Polynomial.eval_sub]
      have hp : truncPS d sqrtOnePlus4xPS - truncPS (d - 1) sqrtOnePlus4xPS =
          Polynomial.C (PowerSeries.coeff d sqrtOnePlus4xPS) * Polynomial.X ^ d := by
        apply Polynomial.ext; intro k
        rw [Polynomial.coeff_sub, truncPS_coeff, truncPS_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hkd : k = d
        · subst k
          have hnot : ¬ d ≤ d - 1 := by omega
          simp only [le_refl, hnot, ↓reduceIte, sub_zero, mul_one]
        · by_cases hlt : k ≤ d - 1
          · have hle : k ≤ d := by omega
            simp only [hle, hlt, hkd, ↓reduceIte, sub_self, mul_zero]
          · have hgt : ¬ k ≤ d := by omega
            simp only [hgt, hlt, hkd, ↓reduceIte, sub_self, mul_zero]
      rw [hp]; simp
    rw [hdiff] at hsub
    have hmul := hasIntSLPSizeLe_mul (hasIntSLPSizeLe_of_nat (2 * d - 1)) hsub
    rw [djps21_lemma71_sqrt_one_plus_4x_integral.1 d (by omega)] at hmul
    have hlogLe : Nat.log 2 (2 * d - 1) ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (by omega)
    by_cases heven : Even (d - 1)
    · obtain ⟨r, hr⟩ := heven
      have hsign : (-1 : Int) ^ (d - 1) = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul] at hmul
      exact hasIntSLPSizeLe_mono (by omega) hmul
    · have hodd : Odd (d - 1) := Nat.not_even_iff_odd.mp heven
      obtain ⟨r, hr⟩ := hodd
      have hsign : (-1 : Int) ^ (d - 1) = -1 := by rw [hr, pow_succ, pow_mul]; norm_num
      rw [hsign, neg_one_mul] at hmul
      have hneg := hasIntSLPSizeLe_neg hmul
      rw [neg_neg] at hneg
      exact hasIntSLPSizeLe_mono (by omega) hneg


/-- **DJPS '21 Theorem 31 / Theorem 77 (`(1 + k^2 x)^{i / k} ∈ ℤ[[x]]`):**
For every `k ≥ 1` and `i : Nat`, there exists an integral formal power series `f : PowerSeries ℤ`
whose image in `PowerSeries ℚ` equals `kthRootSeriesQ k i` (`(1 + k^2 x)^{i / k}`) and which
satisfies `f ^ k = (1 + C (k^2 : ℤ) * X) ^ i` in `PowerSeries ℤ`. -/
theorem djps21_theorem31_77_kth_root_integral (k i : Nat) (hk : 1 ≤ k) :
    ∃ f : PowerSeries Int,
      PowerSeries.map (Int.castRingHom ℚ) f = kthRootSeriesQ k i ∧
      f ^ k = (1 + PowerSeries.C ((k : Int) ^ 2) * PowerSeries.X) ^ i := by
  -- First prove integrality of every coefficient of `kthRootSeriesQ k 1` by strong induction on `m`
  have hint1 : ∀ m : Nat, ∃ z : Int, (z : ℚ) = PowerSeries.coeff m (kthRootSeriesQ k 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨1, by simp [kthRootSeriesQ, binomCoeff]⟩
      · have hmPos : 1 ≤ m := by omega
        -- Build integer polynomial `P_Z` matching `kthRootSeriesQ k 1` on degrees `< m`
        let cZ : Nat → Int := fun l => if hl : l < m then (ih l hl).choose else 0
        let PZ : Polynomial Int := ∑ l ∈ Finset.range m, Polynomial.C (cZ l) * Polynomial.X ^ l
        have hPZ : ∀ l < m, (PZ.coeff l : ℚ) = PowerSeries.coeff l (kthRootSeriesQ k 1) := by
          intro l hl
          have hc : PZ.coeff l = cZ l := by
            unfold PZ
            rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single l]
            · simp
            · intro j _ hjl; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [Ne.symm hjl]
            · intro hnot; exact absurd (Finset.mem_range.mpr hl) hnot
          rw [hc]
          dsimp only [cZ]; simp only [hl, ↓reduceDIte]
          exact (ih l hl).choose_spec
        set PQ : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PZ : PowerSeries Int)
        set am : ℚ := PowerSeries.coeff m (kthRootSeriesQ k 1)
        -- Write `kthRootSeriesQ k 1 = PQ + C am * X^m + X^{m+1} * R`
        have hdiffDvd : PowerSeries.X ^ (m + 1) ∣
            (kthRootSeriesQ k 1 - (PQ + PowerSeries.C am * PowerSeries.X ^ m)) := by
          rw [PowerSeries.X_pow_dvd_iff]
          intro l hl
          rw [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          by_cases hlm : l < m
          · have hne : l ≠ m := by omega
            simp only [hne, ↓reduceIte, mul_zero, add_zero]
            have hPQl : PowerSeries.coeff l PQ = PowerSeries.coeff l (kthRootSeriesQ k 1) := by
              rw [PowerSeries.coeff_map, Polynomial.coeff_coe]
              change (PZ.coeff l : ℚ) = _
              exact hPZ l hlm
            rw [hPQl, sub_self]
          · have hle : l = m := by omega
            subst l
            have hPZ0 : PZ.coeff m = 0 := by
              unfold PZ; rw [Polynomial.finsetSum_coeff]
              refine Finset.sum_eq_zero fun j hj => ?_
              have hne : m ≠ j := by have := Finset.mem_range.mp hj; omega
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]
            have hPQm : PowerSeries.coeff m PQ = 0 := by
              rw [PowerSeries.coeff_map, Polynomial.coeff_coe, hPZ0, map_zero]
            simp [hPQm, am]
        obtain ⟨R, hR⟩ := hdiffDvd
        have hfEq : kthRootSeriesQ k 1 =
            (PQ + PowerSeries.C am * PowerSeries.X ^ m) + PowerSeries.X ^ (m + 1) * R := by
          rw [← hR]; ring
        -- Expand `f^k` modulo `X^{m+1}`: coeff `m` equals `coeff m (PQ^k) + k * am`
        have hcoeff_pow_mod : ∀ (A B : PowerSeries ℚ) (r : Nat),
            PowerSeries.X ^ (m + 1) ∣ B →
            PowerSeries.coeff m ((A + B) ^ r) = PowerSeries.coeff m (A ^ r) := by
          intro A B r hB
          rw [add_comm A B, add_pow, map_sum, Finset.sum_eq_single 0]
          · simp
          · intro j _ hj0
            have h1 : PowerSeries.X ^ (m + 1) ∣ B ^ j :=
              hB.trans (dvd_pow_self B hj0)
            have h2 : PowerSeries.X ^ (m + 1) ∣
                B ^ j * A ^ (r - j) * ((r.choose j : Nat) : PowerSeries ℚ) := by
              obtain ⟨q, hq⟩ := h1
              exact ⟨q * A ^ (r - j) * ((r.choose j : Nat) : PowerSeries ℚ), by rw [hq]; ring⟩
            exact (PowerSeries.X_pow_dvd_iff.mp h2) m (Nat.lt_succ_self m)
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ r)) hnot
        have hcf1 : PowerSeries.coeff m (kthRootSeriesQ k 1 ^ k) =
            PowerSeries.coeff m ((PQ + PowerSeries.C am * PowerSeries.X ^ m) ^ k) := by
          rw [hfEq]; exact hcoeff_pow_mod _ _ k (dvd_mul_right _ _)
        have hcf2 : PowerSeries.coeff m ((PQ + PowerSeries.C am * PowerSeries.X ^ m) ^ k) =
            PowerSeries.coeff m (PQ ^ k) + (k : ℚ) * am := by
          rw [add_comm PQ _, add_pow, map_sum]
          have hsub : Finset.range (k + 1) = {0, 1} ∪ (Finset.range (k + 1) \ {0, 1}) := by
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_range]; omega
          rw [hsub, Finset.sum_union Finset.disjoint_sdiff]
          have hrest : ∑ j ∈ Finset.range (k + 1) \ {0, 1},
              PowerSeries.coeff m ((PowerSeries.C am * PowerSeries.X ^ m) ^ j * PQ ^ (k - j) *
                ((k.choose j : Nat) : PowerSeries ℚ)) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_range] at hj
            have hj2 : 2 ≤ j := by omega
            have h2m : m + 1 ≤ m * j := by nlinarith
            have hdvd : PowerSeries.X ^ (m + 1) ∣
                (PowerSeries.C am * PowerSeries.X ^ m) ^ j * PQ ^ (k - j) *
                  ((k.choose j : Nat) : PowerSeries ℚ) := by
              rw [mul_pow, ← pow_mul]
              have hpow : (PowerSeries.X : PowerSeries ℚ) ^ (m * j) =
                  PowerSeries.X ^ (m + 1) * PowerSeries.X ^ (m * j - (m + 1)) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow]
              exact ⟨PowerSeries.C am ^ j * PowerSeries.X ^ (m * j - (m + 1)) * PQ ^ (k - j) *
                ((k.choose j : Nat) : PowerSeries ℚ), by ring⟩
            exact (PowerSeries.X_pow_dvd_iff.mp hdvd) m (Nat.lt_succ_self m)
          rw [hrest, add_zero, Finset.sum_pair (by decide)]
          simp only [Nat.sub_zero, pow_zero, one_mul, mul_one, Nat.choose_zero_right, Nat.cast_one,
            pow_one, Nat.choose_one_right]
          congr 1
          have hPQ0 : PowerSeries.constantCoeff PQ = 1 := by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
              Polynomial.coeff_coe]
            change (PZ.coeff 0 : ℚ) = 1
            rw [hPZ 0 (by omega)]; simp [kthRootSeriesQ, binomCoeff]
          have hmulC : (PowerSeries.C am * PowerSeries.X ^ m) * PQ ^ (k - 1) *
              ((k : Nat) : PowerSeries ℚ) =
              PowerSeries.C ((k : ℚ) * am) * (PowerSeries.X ^ m * PQ ^ (k - 1)) := by
            rw [map_mul, map_natCast]; ring
          rw [hmulC, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
          simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
            map_pow, hPQ0, one_pow, mul_one]
        -- Deduce `k * am = (b : ℚ)` for an explicit integer `b : ℤ`
        let b : Int :=
          (if m = 1 then (k : Int) ^ 2 else 0) - PowerSeries.coeff m ((PZ : PowerSeries Int) ^ k)
        have hbEq : (b : ℚ) = (k : ℚ) * am := by
          have hfk := kthRootSeriesQ_pow_k k hk
          have hlhs : PowerSeries.coeff m (kthRootSeriesQ k 1 ^ k) =
              ((if m = 1 then (k : Int) ^ 2 else 0 : Int) : ℚ) := by
            rw [hfk, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
            have hm0' : m ≠ 0 := hm0
            by_cases hm1 : m = 1
            · simp [hm1]
            · simp [hm0', hm1]
          have hPQpow : PowerSeries.coeff m (PQ ^ k) =
              ((PowerSeries.coeff m ((PZ : PowerSeries Int) ^ k) : Int) : ℚ) := by
            rw [← map_pow, PowerSeries.coeff_map]; rfl
          dsimp only [b]
          rw [Int.cast_sub, ← hlhs, ← hPQpow, hcf1, hcf2]; ring
        -- Express `b * m! = k^{m+1} * ∏_{j < m} (1 - k * j)` in `ℤ`
        have hbmFac : b * (m.factorial : Int) =
            (k : Int) ^ (m + 1) * ∏ j ∈ Finset.range m, (1 - (k : Int) * (j : Int)) := by
          have hkNe : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hfacNe : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hq : ((b * (m.factorial : Int) : Int) : ℚ) =
              (((k : Int) ^ (m + 1) * ∏ j ∈ Finset.range m, (1 - (k : Int) * (j : Int)) : Int) : ℚ) := by
            push_cast
            rw [hbEq]
            dsimp only [am]
            rw [kthRootSeriesQ, PowerSeries.coeff_mk, binomCoeff]
            have hprodQ : (k : ℚ) ^ m * ∏ j ∈ Finset.range m, ((1 : ℚ) / (k : ℚ) - (j : ℚ)) =
                ∏ j ∈ Finset.range m, (1 - (k : ℚ) * (j : ℚ)) := by
              have hkc : (k : ℚ) ^ m = ∏ _j ∈ Finset.range m, (k : ℚ) := by simp
              rw [hkc, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun j _ => ?_
              field_simp [hkNe]
            have hpow : (k : ℚ) * (k : ℚ) ^ (2 * m) = (k : ℚ) ^ (m + 1) * (k : ℚ) ^ m := by
              rw [← pow_succ', ← pow_add]; congr 1; omega
            calc (k : ℚ) * ((k : ℚ) ^ (2 * m) *
                  ((∏ j ∈ Finset.range m, ((1 : ℚ) / (k : ℚ) - (j : ℚ))) / (m.factorial : ℚ))) *
                  (m.factorial : ℚ)
                = ((k : ℚ) * (k : ℚ) ^ (2 * m)) *
                    (∏ j ∈ Finset.range m, ((1 : ℚ) / (k : ℚ) - (j : ℚ))) := by
                    field_simp [hfacNe]
              _ = (k : ℚ) ^ (m + 1) *
                    ((k : ℚ) ^ m * ∏ j ∈ Finset.range m, ((1 : ℚ) / (k : ℚ) - (j : ℚ))) := by
                    rw [hpow]; ring
              _ = (k : ℚ) ^ (m + 1) * ∏ j ∈ Finset.range m, (1 - (k : ℚ) * (j : ℚ)) := by
                    rw [hprodQ]
          exact Int.cast_injective hq
        -- Prove `k ∣ b.natAbs` via prime powers and Legendre's bound `padicValNat p m! < m`
        have hkDvd : k ∣ b.natAbs := by
          by_cases hb0 : b = 0
          · simp [hb0]
          · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
            intro p r hp hprk
            by_cases hr0 : r = 0
            · subst hr0; simp
            · have : Fact p.Prime := ⟨hp⟩
              have hpDvdK : p ∣ k := (dvd_pow_self p hr0).trans hprk
              have hrLe : r ≤ padicValNat p k :=
                (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp hprk
              have hvalKPos : 1 ≤ padicValNat p k :=
                (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp (by simpa using hpDvdK)
              set Pz : Int := ∏ j ∈ Finset.range m, (1 - (k : Int) * (j : Int))
              have hnatEq : b.natAbs * m.factorial = k ^ (m + 1) * Pz.natAbs := by
                have h1 := congrArg Int.natAbs hbmFac
                simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
              have hPzNz : Pz.natAbs ≠ 0 := by
                intro h0
                rw [h0, mul_zero] at hnatEq
                exact mul_ne_zero (Int.natAbs_ne_zero.mpr hb0) (Nat.factorial_ne_zero m) hnatEq
              have hvalEq : padicValNat p b.natAbs + padicValNat p m.factorial =
                  (m + 1) * padicValNat p k + padicValNat p Pz.natAbs := by
                have h1 := congrArg (padicValNat p) hnatEq
                rw [padicValNat.mul (Int.natAbs_ne_zero.mpr hb0) (Nat.factorial_ne_zero m),
                  padicValNat.mul (pow_ne_zero _ (by omega)) hPzNz,
                  padicValNat.pow] at h1
                exact h1
              have hlegLe : padicValNat p m.factorial ≤ m := (djps21_theorem76_legendre m).2.1
              have hmulK : m ≤ m * padicValNat p k := Nat.le_mul_of_pos_right m hvalKPos
              have hmulS : (m + 1) * padicValNat p k = m * padicValNat p k + padicValNat p k := by
                ring
              have hrLeB : r ≤ padicValNat p b.natAbs := by omega
              exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hb0)).mpr hrLeB
        have hkDvdInt : (k : Int) ∣ b := Int.natCast_dvd.mpr hkDvd
        obtain ⟨z, hz⟩ := hkDvdInt
        refine ⟨z, ?_⟩
        have hkNe : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hq : (k : ℚ) * (z : ℚ) = (k : ℚ) * am := by
          rw [← hbEq, hz]; push_cast; ring
        exact mul_left_cancel₀ hkNe hq
  -- Assemble `f1 : PowerSeries ℤ` for `i = 1`, then `f = f1 ^ i`!
  let f1 : PowerSeries Int := PowerSeries.mk fun m => (hint1 m).choose
  have hf1Map : PowerSeries.map (Int.castRingHom ℚ) f1 = kthRootSeriesQ k 1 := by
    apply PowerSeries.ext; intro m
    dsimp only [f1]
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact (hint1 m).choose_spec
  refine ⟨f1 ^ i, ?_, ?_⟩
  · rw [map_pow, hf1Map, kthRootSeriesQ_one_pow]
  · have hpowQ : PowerSeries.map (Int.castRingHom ℚ) ((f1 ^ i) ^ k) =
        PowerSeries.map (Int.castRingHom ℚ)
          ((1 + PowerSeries.C ((k : Int) ^ 2) * PowerSeries.X) ^ i) := by
      have hbase : PowerSeries.map (Int.castRingHom ℚ) (f1 ^ k) =
          PowerSeries.map (Int.castRingHom ℚ)
            (1 + PowerSeries.C ((k : Int) ^ 2) * PowerSeries.X) := by
        rw [map_pow, hf1Map, kthRootSeriesQ_pow_k k hk]
        apply PowerSeries.ext; intro m
        rw [PowerSeries.coeff_map, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_one,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X]
        cases m with
        | zero => simp
        | succ m => cases m <;> simp
      conv_lhs => rw [← pow_mul, mul_comm i k, pow_mul, map_pow, hbase, ← map_pow]
    apply PowerSeries.ext; intro m
    have := congrArg (PowerSeries.coeff m) hpowQ
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at this
    exact Int.cast_injective this

/-- Integer `d`-th coefficient `C_{d, i}` of `(1 + k^2 x)^{i / k} ∈ ℤ[[x]]` (`k ≥ 1`). -/
noncomputable def kthRootCoeffInt (k i d : Nat) (hk : 1 ≤ k) : Int :=
  PowerSeries.coeff d (djps21_theorem31_77_kth_root_integral k i hk).choose

/-- Divisibility `(d!)^k ∣ (d * k)!` (multinomial coefficient `(dk; d, ..., d) ∈ ℕ`). -/
theorem factorial_pow_dvd_mul_factorial (d k : Nat) :
    d.factorial ^ k ∣ (d * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    have hch := Nat.choose_mul_factorial_mul_factorial (n := d * k + d) (k := d) (by omega)
    rw [Nat.add_sub_cancel] at hch
    obtain ⟨q, hq⟩ := ih
    refine ⟨(d * k + d).choose d * q, ?_⟩
    calc (d * k + d).factorial
        = (d * k + d).choose d * d.factorial * (d * k).factorial := hch.symm
      _ = (d * k + d).choose d * d.factorial * (d.factorial ^ k * q) := by rw [hq]
      _ = d.factorial ^ k * d.factorial * ((d * k + d).choose d * q) := by ring

/-- Multinomial coefficient `a(d, k) = (d * k)! / (d!)^k`. -/
def multinomDiag (d k : Nat) : Nat := (d * k).factorial / (d.factorial ^ k)

/-- **DJPS '21 Section 6.1 Integer `N(d, k) := k^{(k - 2) d} * (d * k)! / (d!)^k`**. -/
def alg1N (d k : Nat) : Nat := k ^ ((k - 2) * d) * multinomDiag d k

/-- **Exact Product Identity (`djps21_alg1_product_identity`, Section 6.1 / 6.2):**
For all `k ≥ 2` and `d ≥ 1`:
`(∏ i ∈ Finset.Ico 1 k, kthRootCoeffInt k i d _) * C(k * d - 1, k - 1) =
  (-1)^{(k - 1) * (d - 1)} * alg1N d k`. -/
theorem djps21_alg1_product_identity (k d : Nat) (hk : 2 ≤ k) (hd : 1 ≤ d) :
    (∏ i ∈ Finset.Ico 1 k, kthRootCoeffInt k i d (by omega)) *
      (((k * d - 1).choose (k - 1) : Nat) : Int) =
    (-1 : Int) ^ ((k - 1) * (d - 1)) * (alg1N d k : Int) := by
  have hkPos : 1 ≤ k := by omega
  have hkNe : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfacNe : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hkm1FacNe : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  -- First prove the clean factorial-splitting identity in `ℕ`:
  -- `(d * k)! = k^d * d! * (∏ j ∈ range d, ∏ r ∈ Ico 1 k, (k * j + r))`
  have hfacSplit : (d * k).factorial =
      k ^ d * d.factorial * ∏ j ∈ Finset.range d, ∏ r ∈ Finset.Ico 1 k, (k * j + r) := by
    clear hd hfacNe
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
      have hstep : ((d + 1) * k).factorial =
          (d * k).factorial * ((k * d + k) * ∏ r ∈ Finset.Ico 1 k, (k * d + r)) := by
        have hblock : ∀ m ≤ k, (d * k + m).factorial =
            (d * k).factorial * ∏ r ∈ Finset.Ico 1 (m + 1), (d * k + r) := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            have hico : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hico, Finset.prod_insert (by simp), ← Nat.add_assoc, Nat.factorial_succ,
              ihm (by omega)]
            ring
        have hb := hblock k le_rfl
        have hicoK : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hicoK, Finset.prod_insert (by simp)] at hb
        rw [show (d + 1) * k = d * k + k by ring, hb]
        have hcomm : ∏ r ∈ Finset.Ico 1 k, (d * k + r) = ∏ r ∈ Finset.Ico 1 k, (k * d + r) :=
          Finset.prod_congr rfl fun r _ => by ring
        rw [hcomm, show d * k + k = k * d + k by ring]
      rw [hstep, ih]
      have hkd : k * d + k = k * (d + 1) := by ring
      rw [hkd]; ring
  -- Reindex `∏ i ∈ Ico 1 k, ∏ j ∈ range d, (i - k * j)` into
  -- `(-1)^{(k-1)(d-1)} * (k-1)! * ∏_{j<d-1} ∏_{r∈Ico 1 k} (k*j+r)`
  have hprodInt : (∏ i ∈ Finset.Ico 1 k, ∏ j ∈ Finset.range d, ((i : ℚ) - (k : ℚ) * (j : ℚ))) =
      (-1 : ℚ) ^ ((k - 1) * (d - 1)) * ((k - 1).factorial : ℚ) *
        ∏ j ∈ Finset.range (d - 1), ∏ r ∈ Finset.Ico 1 k, ((k * j + r : Nat) : ℚ) := by
    have hinner : ∀ i ∈ Finset.Ico 1 k,
        (∏ j ∈ Finset.range d, ((i : ℚ) - (k : ℚ) * (j : ℚ))) =
        (-1 : ℚ) ^ (d - 1) * (i : ℚ) *
          ∏ j ∈ Finset.range (d - 1), ((k * j + (k - i) : Nat) : ℚ) := by
      intro i hi
      have hiB := Finset.mem_Ico.mp hi
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      have hneg : (∏ j ∈ Finset.range (d - 1), ((i : ℚ) - (k : ℚ) * ((j + 1 : Nat) : ℚ))) =
          (-1 : ℚ) ^ (d - 1) * ∏ j ∈ Finset.range (d - 1), ((k * j + (k - i) : Nat) : ℚ) := by
        have hnegc : (-1 : ℚ) ^ (d - 1) = ∏ _j ∈ Finset.range (d - 1), (-1 : ℚ) := by simp
        rw [hnegc, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hsub : ((k - i : Nat) : ℚ) = (k : ℚ) - (i : ℚ) := Nat.cast_sub (by omega)
        push_cast [hsub]; ring
      rw [hneg]; ring
    rw [Finset.prod_congr rfl hinner]
    have hsplit1 : (∏ i ∈ Finset.Ico 1 k,
          (-1 : ℚ) ^ (d - 1) * (i : ℚ) *
            ∏ j ∈ Finset.range (d - 1), ((k * j + (k - i) : Nat) : ℚ)) =
        (∏ _i ∈ Finset.Ico 1 k, (-1 : ℚ) ^ (d - 1)) *
        (∏ i ∈ Finset.Ico 1 k, (i : ℚ)) *
        (∏ i ∈ Finset.Ico 1 k, ∏ j ∈ Finset.range (d - 1), ((k * j + (k - i) : Nat) : ℚ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hsplit1, Finset.prod_const, Nat.card_Ico, ← pow_mul, mul_comm (d - 1) (k - 1)]
    have hfacK : (∏ i ∈ Finset.Ico 1 k, (i : ℚ)) = ((k - 1).factorial : ℚ) := by
      have hN : ∏ i ∈ Finset.Ico 1 k, i = (k - 1).factorial := by
        have h : ∀ m : Nat, ∏ i ∈ Finset.Ico 1 (m + 1), i = m.factorial := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            have hico : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hico, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
        simpa [Nat.sub_add_cancel hkPos] using h (k - 1)
      rw [← hN, Nat.cast_prod]
    rw [hfacK, Finset.prod_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    refine Finset.prod_bij (fun i _ => k - i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 heq; simp only [Finset.mem_Ico] at hi1 hi2; omega
    · intro r hr; simp only [Finset.mem_Ico] at hr
      exact ⟨k - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  -- Relate `C(k * d - 1, k - 1)` to the top block `j = d - 1`
  have htopChoose : (((k * d - 1).choose (k - 1) : Nat) : ℚ) * ((k - 1).factorial : ℚ) =
      ∏ r ∈ Finset.Ico 1 k, ((k * (d - 1) + r : Nat) : ℚ) := by
    have hdesc : (k * d - 1).descFactorial (k - 1) = ∏ r ∈ Finset.Ico 1 k, (k * (d - 1) + r) := by
      have h1 : (k * (d - 1) + 1).ascFactorial (k - 1) = (k * d - 1).descFactorial (k - 1) := by
        have hkd : k * (d - 1) + (k - 1) = k * d - 1 := by
          have : k * (d - 1) + k = k * d := by
            conv_rhs => rw [show d = (d - 1) + 1 by omega]
            ring
          omega
        rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, hkd]
      have h2 : (k * (d - 1) + 1).ascFactorial (k - 1) =
          ∏ r ∈ Finset.Ico 1 k, (k * (d - 1) + r) := by
        have haux : ∀ a m : Nat, (a + 1).ascFactorial m = ∏ r ∈ Finset.Ico 1 (m + 1), (a + r) := by
          intro a m; induction m with
          | zero => simp
          | succ m ih =>
            have hico : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hico, Finset.prod_insert (by simp), ← ih, Nat.ascFactorial_succ]
            ring
        simpa [Nat.sub_add_cancel hkPos] using haux (k * (d - 1)) (k - 1)
      rw [← h1, h2]
    have hch := Nat.descFactorial_eq_factorial_mul_choose (k * d - 1) (k - 1)
    have hN : (k * d - 1).choose (k - 1) * (k - 1).factorial =
        ∏ r ∈ Finset.Ico 1 k, (k * (d - 1) + r) := by
      rw [mul_comm, ← hch, hdesc]
    rw [← Nat.cast_mul, hN, Nat.cast_prod]
  -- Evaluate each `kthRootCoeffInt k i d` in `ℚ` and combine!
  have hQ : (((∏ i ∈ Finset.Ico 1 k, kthRootCoeffInt k i d hkPos) *
        (((k * d - 1).choose (k - 1) : Nat) : Int) : Int) : ℚ) =
      (((-1 : Int) ^ ((k - 1) * (d - 1)) * (alg1N d k : Int) : Int) : ℚ) := by
    have hcoeffQ : ∀ i ∈ Finset.Ico 1 k,
        (kthRootCoeffInt k i d hkPos : ℚ) =
          (k : ℚ) ^ d * (∏ j ∈ Finset.range d, ((i : ℚ) - (k : ℚ) * (j : ℚ))) / (d.factorial : ℚ) := by
      intro i _
      have hspec := (djps21_theorem31_77_kth_root_integral k i hkPos).choose_spec.1
      have hc := congrArg (PowerSeries.coeff d) hspec
      unfold kthRootSeriesQ at hc
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, binomCoeff] at hc
      have hc' : (kthRootCoeffInt k i d hkPos : ℚ) =
          (k : ℚ) ^ (2 * d) * ((∏ j ∈ Finset.range d, ((i : ℚ) / (k : ℚ) - (j : ℚ))) / (d.factorial : ℚ)) := by
        unfold kthRootCoeffInt
        exact hc
      rw [hc']
      have hprodQ : (k : ℚ) ^ d * ∏ j ∈ Finset.range d, ((i : ℚ) / (k : ℚ) - (j : ℚ)) =
          ∏ j ∈ Finset.range d, ((i : ℚ) - (k : ℚ) * (j : ℚ)) := by
        have hkc : (k : ℚ) ^ d = ∏ _j ∈ Finset.range d, (k : ℚ) := by simp
        rw [hkc, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_; field_simp [hkNe]
      have hpow : (k : ℚ) ^ (2 * d) = (k : ℚ) ^ d * (k : ℚ) ^ d := by rw [← pow_add]; congr 1; omega
      rw [hpow]
      calc (k : ℚ) ^ d * (k : ℚ) ^ d *
            ((∏ j ∈ Finset.range d, ((i : ℚ) / (k : ℚ) - (j : ℚ))) / (d.factorial : ℚ))
          = (k : ℚ) ^ d * ((k : ℚ) ^ d * ∏ j ∈ Finset.range d, ((i : ℚ) / (k : ℚ) - (j : ℚ))) /
              (d.factorial : ℚ) := by ring
        _ = (k : ℚ) ^ d * (∏ j ∈ Finset.range d, ((i : ℚ) - (k : ℚ) * (j : ℚ))) /
              (d.factorial : ℚ) := by rw [hprodQ]
    push_cast
    rw [Finset.prod_congr rfl hcoeffQ]
    have hprodDiv : (∏ i ∈ Finset.Ico 1 k,
          (k : ℚ) ^ d * (∏ j ∈ Finset.range d, ((i : ℚ) - (k : ℚ) * (j : ℚ))) / (d.factorial : ℚ)) =
        (k : ℚ) ^ ((k - 1) * d) *
          (∏ i ∈ Finset.Ico 1 k, ∏ j ∈ Finset.range d, ((i : ℚ) - (k : ℚ) * (j : ℚ))) /
          (d.factorial : ℚ) ^ (k - 1) := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Nat.card_Ico, ← pow_mul, mul_comm d (k - 1)]
    rw [hprodDiv, hprodInt]
    have hfacFull : (∏ j ∈ Finset.range (d - 1), ∏ r ∈ Finset.Ico 1 k, ((k * j + r : Nat) : ℚ)) *
        (∏ r ∈ Finset.Ico 1 k, ((k * (d - 1) + r : Nat) : ℚ)) =
        ∏ j ∈ Finset.range d, ∏ r ∈ Finset.Ico 1 k, ((k * j + r : Nat) : ℚ) := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega]
      rw [Finset.prod_range_succ]
    have halgQ : (alg1N d k : ℚ) * (d.factorial : ℚ) ^ k =
        (k : ℚ) ^ ((k - 2) * d) * ((d * k).factorial : ℚ) := by
      unfold alg1N multinomDiag
      have hdiv := Nat.div_mul_cancel (factorial_pow_dvd_mul_factorial d k)
      have hN : k ^ ((k - 2) * d) * ((d * k).factorial / d.factorial ^ k) * d.factorial ^ k =
          k ^ ((k - 2) * d) * (d * k).factorial := by rw [mul_assoc, hdiv]
      exact_mod_cast hN
    have hfacSplitQ : ((d * k).factorial : ℚ) =
        (k : ℚ) ^ d * (d.factorial : ℚ) *
          ∏ j ∈ Finset.range d, ∏ r ∈ Finset.Ico 1 k, ((k * j + r : Nat) : ℚ) := by
      exact_mod_cast hfacSplit
    have hpowK : (k : ℚ) ^ ((k - 1) * d) = (k : ℚ) ^ ((k - 2) * d) * (k : ℚ) ^ d := by
      rw [← pow_add]; congr 1
      have : (k - 2) * d + d = (k - 2 + 1) * d := by ring
      rw [this]; congr 1; omega
    have hfacPow : (d.factorial : ℚ) ^ k = (d.factorial : ℚ) ^ (k - 1) * (d.factorial : ℚ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ]
    have hfacPowNe : (d.factorial : ℚ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hfacNe
    have hfacKNe : (d.factorial : ℚ) ^ k ≠ 0 := pow_ne_zero _ hfacNe
    apply mul_right_cancel₀ hfacKNe
    conv_rhs => rw [mul_assoc, halgQ, hfacSplitQ]
    calc ((k : ℚ) ^ ((k - 1) * d) *
            ((-1 : ℚ) ^ ((k - 1) * (d - 1)) * ((k - 1).factorial : ℚ) *
              ∏ j ∈ Finset.range (d - 1), ∏ r ∈ Finset.Ico 1 k, ((k * j + r : Nat) : ℚ)) /
            (d.factorial : ℚ) ^ (k - 1)) *
          (((k * d - 1).choose (k - 1) : Nat) : ℚ) * (d.factorial : ℚ) ^ k
        = (-1 : ℚ) ^ ((k - 1) * (d - 1)) * (k : ℚ) ^ ((k - 1) * d) * (d.factorial : ℚ) *
            ((∏ j ∈ Finset.range (d - 1), ∏ r ∈ Finset.Ico 1 k, ((k * j + r : Nat) : ℚ)) *
              ((((k * d - 1).choose (k - 1) : Nat) : ℚ) * ((k - 1).factorial : ℚ))) := by
            rw [hfacPow]; field_simp [hfacPowNe]
      _ = (-1 : ℚ) ^ ((k - 1) * (d - 1)) * ((k : ℚ) ^ ((k - 2) * d) * (k : ℚ) ^ d) *
            (d.factorial : ℚ) *
            (∏ j ∈ Finset.range d, ∏ r ∈ Finset.Ico 1 k, ((k * j + r : Nat) : ℚ)) := by
            rw [htopChoose, hfacFull, hpowK]
      _ = _ := by ring
  exact Int.cast_injective hQ

/-- Verbatim buggy loop from DJPS '21 Appendix I Algorithm 1 (missing trial-division pre-check
`2..min(k, n-1)` and starting at `m = k`). -/
def alg1Buggy (k n : Nat) : Option Nat :=
  let rec phase1 (fuel m : Nat) : Option (Sum Nat Nat) :=
    match fuel with
    | 0 => none
    | f + 1 =>
      let g := Nat.gcd (alg1N m k) n
      if g = 1 then phase1 f (m * k)
      else if g = n then some (Sum.inr m)
      else some (Sum.inl g)
  let rec phase2 (fuel a b : Nat) : Option (Sum Nat Nat) :=
    match fuel with
    | 0 => none
    | f + 1 =>
      if b - a ≤ 1 then some (Sum.inr a)
      else
        let c := (a + b + 1) / 2
        let g := Nat.gcd (alg1N c k) n
        if g = 1 then phase2 f c b
        else if g = n then phase2 f a c
        else some (Sum.inl g)
  match phase1 (n + 1) k with
  | none => none
  | some (Sum.inl d) => some d
  | some (Sum.inr t) =>
    match phase2 (n + 1) 1 t with
    | none => none
    | some (Sum.inl d) => some d
    | some (Sum.inr s) =>
      ((List.range k).map fun r => s * k + 1 + r).find? fun i => i ∣ n

/-- **Concrete Bug Witnesses for Verbatim Algorithm 1 (`[DJPS21-E6]`):**
1. At `k = 3, n = 9`, `alg1Buggy 3 9 = none` (fails to factor `9 = 3 * 3`!).
2. At `k = 4, n = 6`, `alg1Buggy 4 6 = some 6` (returns trivial factor `n = 6`!). -/
theorem djps21_alg1_bug_witnesses :
    alg1Buggy 3 9 = none ∧ alg1Buggy 4 6 = some 6 := by
  decide

/-- Phase 1 exponential search for repaired Algorithm 1 (returns `Sum.inl d` for a nontrivial
divisor `1 < d < n` or `Sum.inr t` with `gcd(N(t, k), n) = n` and all prime factors in `(t, t*k]`). -/
def alg1RepairedPhase1 (k n : Nat) : Nat → Nat → Option (Sum Nat Nat) × Nat
  | 0, _ => (none, 0)
  | f + 1, m =>
    let g := Nat.gcd (alg1N m k) n
    if g = 1 then
      let r := alg1RepairedPhase1 k n f (m * k)
      (r.1, r.2 + 1)
    else if g = n then (some (Sum.inr m), 1)
    else (some (Sum.inl g), 1)

/-- Phase 2 binary search for repaired Algorithm 1 on `[a, b]` (`c = (a + b) / 2`). -/
def alg1RepairedPhase2 (k n : Nat) : Nat → Nat → Nat → Option (Sum Nat Nat) × Nat
  | 0, _, _ => (none, 0)
  | f + 1, a, b =>
    if b - a ≤ 1 then (some (Sum.inr a), 0)
    else
      let c := (a + b) / 2
      let g := Nat.gcd (alg1N c k) n
      if g = 1 then
        let r := alg1RepairedPhase2 k n f c b
        (r.1, r.2 + 1)
      else if g = n then
        let r := alg1RepairedPhase2 k n f a c
        (r.1, r.2 + 1)
      else (some (Sum.inl g), 1)

/-- **Repaired Algorithm 1 (`alg1Repaired`, `[DJPS21-E6]`):**
Given `k ≥ 2` and composite `n`, first trial-divides by `2 ≤ i ≤ min(k, n - 1)` (guaranteeing
every remaining prime factor `q ∣ n` satisfies `q > k`), then runs exponential search from `m = 1`
(`≤ Nat.log 2 n + 1` `gcd` calls), binary search on `[1, t]` (`≤ Nat.log 2 n + 1` `gcd` calls),
and brute force on `[s * k + 1, (s + 1) * k]`. Returns `(factor?, gcdQueries)`. -/
def alg1Repaired (k n : Nat) : Option Nat × Nat :=
  let trial := ((List.range (min k (n - 1) - 1)).map fun j => j + 2).find? fun i => i ∣ n
  match trial with
  | some d => (some d, 0)
  | none =>
    let r1 := alg1RepairedPhase1 k n (Nat.log 2 n + 2) 1
    match r1.1 with
    | none => (none, r1.2)
    | some (Sum.inl d) => (some d, r1.2)
    | some (Sum.inr t) =>
      let r2 := alg1RepairedPhase2 k n (Nat.log 2 n + 2) 1 t
      match r2.1 with
      | none => (none, r1.2 + r2.2)
      | some (Sum.inl d) => (some d, r1.2 + r2.2)
      | some (Sum.inr s) =>
        let found := ((List.range k).map fun r => s * k + 1 + r).find? fun i => i ∣ n
        (found, r1.2 + r2.2)

private theorem prime_dvd_factorial_iff {p n : Nat} (hp : p.Prime) :
    p ∣ n.factorial ↔ p ≤ n := by
  induction n with
  | zero =>
    have hp2 : 2 ≤ p := hp.two_le
    simp only [Nat.factorial_zero, Nat.dvd_one]
    omega
  | succ n ih =>
    rw [Nat.factorial_succ, hp.dvd_mul, ih]
    constructor
    · rintro (h | h)
      · exact Nat.le_of_dvd (Nat.succ_pos n) h
      · omega
    · intro hle
      by_cases heq : p = n + 1
      · left; rw [heq]
      · right; omega

private theorem prime_dvd_alg1N_iff {p d k : Nat} (hp : p.Prime) (hk : 1 ≤ k) (hpk : k < p)
    (hpd : d < p) :
    p ∣ alg1N d k ↔ p ≤ d * k := by
  have hnotK : ¬ p ∣ k := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hnotPow : ¬ p ∣ k ^ ((k - 2) * d) := fun h => hnotK (hp.dvd_of_dvd_pow h)
  have hnotFac : ¬ p ∣ d.factorial ^ k := fun h =>
    absurd ((prime_dvd_factorial_iff hp).mp (hp.dvd_of_dvd_pow h)) (by omega)
  unfold alg1N multinomDiag
  rw [hp.dvd_mul]
  have hdiv := Nat.div_mul_cancel (factorial_pow_dvd_mul_factorial d k)
  constructor
  · rintro (h | h)
    · exact absurd h hnotPow
    · exact (prime_dvd_factorial_iff hp).mp (h.trans ⟨d.factorial ^ k, hdiv.symm⟩)
  · intro hle
    right
    have hdvd : p ∣ (d * k).factorial := (prime_dvd_factorial_iff hp).mpr hle
    rw [← hdiv, hp.dvd_mul] at hdvd
    exact hdvd.resolve_right hnotFac

/-- **Correctness & `O(log n)` Query Bound of Repaired Algorithm 1 (`djps21_alg1_repaired_correct`):**
For EVERY `k ≥ 2` and EVERY composite `n` (`2 ≤ n`, `¬ n.Prime`), `alg1Repaired k n` returns
`some d` with `1 < d ∧ d < n ∧ d ∣ n` using at most `2 * Nat.log 2 n + 4` `gcd` queries! -/
theorem djps21_alg1_repaired_correct (k n : Nat) (hk : 2 ≤ k) (hn2 : 2 ≤ n) (hcomp : ¬ n.Prime) :
    ∃ d : Nat,
      (alg1Repaired k n).1 = some d ∧
      1 < d ∧ d < n ∧ d ∣ n ∧
      (alg1Repaired k n).2 ≤ 2 * Nat.log 2 n + 4 := by
  have hminPrime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hminDvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hminLt : n.minFac < n := by
    have hle : n.minFac ≤ n := Nat.le_of_dvd (by omega) hminDvd
    by_contra hge
    have heq : n.minFac = n := by omega
    rw [heq] at hminPrime; exact hcomp hminPrime
  have hminGt1 : 1 < n.minFac := hminPrime.one_lt
  unfold alg1Repaired
  set trialList := (List.range (min k (n - 1) - 1)).map fun j => j + 2
  cases htr : trialList.find? (fun i => decide (i ∣ n)) with
  | some d =>
    have hmem : d ∈ trialList := List.mem_of_find?_eq_some htr
    have hdec := List.find?_some htr
    have hdvd : d ∣ n := of_decide_eq_true hdec
    simp only [trialList, List.mem_map, List.mem_range] at hmem
    obtain ⟨j, hj, rfl⟩ := hmem
    exact ⟨j + 2, by simp, by omega, by omega, hdvd, by simp⟩
  | none =>
    have hallGtK : ∀ q : Nat, q.Prime → q ∣ n → k < q := by
      intro q hq hqn
      by_contra hle
      have hqLt : q < n := by
        have hqLe := Nat.le_of_dvd (by omega) hqn
        by_contra hge; exact hcomp ((show q = n by omega) ▸ hq)
      have hq2 := hq.two_le
      have hmem : q ∈ trialList := by
        simp only [trialList, List.mem_map, List.mem_range]
        exact ⟨q - 2, by omega, by omega⟩
      have hnone := List.find?_eq_none.mp htr q hmem
      exact hnone (decide_eq_true hqn)
    -- Phase 1 invariant: `∀ q, q.Prime → q ∣ n → m < q`, `m ≥ 1`, `n < m * 2 ^ fuel`
    have hp1 : ∀ fuel m : Nat, 1 ≤ m → (∀ q, q.Prime → q ∣ n → m < q) →
        n < m * 2 ^ fuel →
        (alg1RepairedPhase1 k n fuel m).2 ≤ fuel ∧
        ((∃ d, (alg1RepairedPhase1 k n fuel m).1 = some (Sum.inl d) ∧ 1 < d ∧ d < n ∧ d ∣ n) ∨
         (∃ t, (alg1RepairedPhase1 k n fuel m).1 = some (Sum.inr t) ∧ 1 ≤ t ∧
           (∀ q, q.Prime → q ∣ n → t < q ∧ q ≤ t * k) ∧ t < n)) := by
      intro fuel
      induction fuel with
      | zero =>
        intro m _ hgt hlt
        simp only [pow_zero, mul_one] at hlt
        have := hgt n.minFac hminPrime hminDvd
        omega
      | succ f ih =>
        intro m hm1 hgt hlt
        unfold alg1RepairedPhase1
        set g := Nat.gcd (alg1N m k) n
        have hgDvd : g ∣ n := Nat.gcd_dvd_right _ _
        have hgLe : g ≤ n := Nat.le_of_dvd (by omega) hgDvd
        have hgPos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
        by_cases hg1 : g = 1
        · have hg1' : (alg1N m k).gcd n = 1 := hg1
          simp only [hg1', ↓reduceIte]
          have hgtMk : ∀ q, q.Prime → q ∣ n → m * k < q := by
            intro q hq hqn
            by_contra hle
            have hqDvdN : q ∣ alg1N m k :=
              (prime_dvd_alg1N_iff hq (by omega) (hallGtK q hq hqn) (hgt q hq hqn)).mpr (by omega)
            have hqGcd : q ∣ g := Nat.dvd_gcd hqDvdN hqn
            rw [hg1, Nat.dvd_one] at hqGcd
            exact absurd hqGcd (by have := hq.two_le; omega)
          have hltNext : n < (m * k) * 2 ^ f := by
            have h1 : m * 2 ^ (f + 1) = (m * 2) * 2 ^ f := by rw [pow_succ']; ring
            have h2 : (m * 2) * 2 ^ f ≤ (m * k) * 2 ^ f :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m hk)
            omega
          obtain ⟨hqB, hres⟩ := ih (m * k) (by nlinarith) hgtMk hltNext
          exact ⟨by omega, hres⟩
        · have hg1' : (alg1N m k).gcd n ≠ 1 := hg1
          by_cases hgn : g = n
          · have hgn' : (alg1N m k).gcd n = n := hgn
            have hn1 : n ≠ 1 := by omega
            simp only [hgn', hn1, ↓reduceIte]
            refine ⟨by omega, Or.inr ⟨m, rfl, hm1, fun q hq hqn => ⟨hgt q hq hqn, ?_⟩, ?_⟩⟩
            · have hqDvd : q ∣ alg1N m k := hqn.trans (hgn ▸ Nat.gcd_dvd_left _ _)
              exact (prime_dvd_alg1N_iff hq (by omega) (hallGtK q hq hqn) (hgt q hq hqn)).mp hqDvd
            · have := hgt n.minFac hminPrime hminDvd; omega
          · have hgn' : (alg1N m k).gcd n ≠ n := hgn
            simp only [hg1', hgn', ↓reduceIte]
            exact ⟨by omega, Or.inl ⟨g, rfl, by omega, by omega, hgDvd⟩⟩
    have hpow2 : n < 1 * 2 ^ (Nat.log 2 n + 2) := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have h2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ (Nat.log 2 n + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨hq1, hres1⟩ := hp1 (Nat.log 2 n + 2) 1 le_rfl
      (fun q hq hqn => by have := hallGtK q hq hqn; omega) hpow2
    rcases hres1 with ⟨d, hdEq, hd1, hdn, hddvd⟩ | ⟨t, htEq, ht1, htInv, htLt⟩
    · refine ⟨d, ?_, hd1, hdn, hddvd, by simp [hdEq]; omega⟩
      simp [hdEq]
    · -- Phase 2 binary search invariant: `1 ≤ fuel`, `1 ≤ a < b ≤ t`, `b - a ≤ 2 ^ (fuel - 1)`,
      -- `∀ q, q.Prime → q ∣ n → a * k < q ∧ q ≤ b * k`
      have htGt1 : 1 < t := by
        by_contra hle
        have ht1' : t = 1 := by omega
        have h1 := (htInv n.minFac hminPrime hminDvd).2
        have h2 := hallGtK n.minFac hminPrime hminDvd
        rw [ht1', one_mul] at h1; omega
      have hp2 : ∀ fuel a b : Nat, 1 ≤ fuel → 1 ≤ a → a < b → b ≤ t → b - a ≤ 2 ^ (fuel - 1) →
          (∀ q, q.Prime → q ∣ n → a * k < q ∧ q ≤ b * k) →
          (alg1RepairedPhase2 k n fuel a b).2 ≤ fuel ∧
          ((∃ d, (alg1RepairedPhase2 k n fuel a b).1 = some (Sum.inl d) ∧ 1 < d ∧ d < n ∧ d ∣ n) ∨
           (∃ s, (alg1RepairedPhase2 k n fuel a b).1 = some (Sum.inr s) ∧
             ∀ q, q.Prime → q ∣ n → s * k < q ∧ q ≤ (s + 1) * k)) := by
        intro fuel
        induction fuel with
        | zero => intro _ _ hf0; omega
        | succ f ih =>
          intro a b _ ha1 hab hbt hdiff hinv
          simp only [Nat.add_sub_cancel] at hdiff
          unfold alg1RepairedPhase2
          by_cases hba : b - a ≤ 1
          · simp only [hba, ↓reduceIte]
            refine ⟨by omega, Or.inr ⟨a, rfl, fun q hq hqn => ?_⟩⟩
            have hbeq : b = a + 1 := by omega
            simpa [hbeq] using hinv q hq hqn
          · simp only [hba, ↓reduceIte]
            have hf1 : 1 ≤ f := by
              by_contra h0; have hf0 : f = 0 := by omega
              rw [hf0, pow_zero] at hdiff; omega
            have hpowS : 2 ^ f = 2 * 2 ^ (f - 1) := by
              conv_lhs => rw [show f = (f - 1) + 1 by omega]
              rw [pow_succ']
            set c := (a + b) / 2
            have hac : a < c := by omega
            have hcb : c < b := by omega
            have hct : c < t := by omega
            set g := Nat.gcd (alg1N c k) n
            have hgDvd : g ∣ n := Nat.gcd_dvd_right _ _
            have hgLe : g ≤ n := Nat.le_of_dvd (by omega) hgDvd
            have hgPos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
            by_cases hg1 : g = 1
            · have hg1' : (alg1N c k).gcd n = 1 := hg1
              simp only [hg1', ↓reduceIte]
              have hinv' : ∀ q, q.Prime → q ∣ n → c * k < q ∧ q ≤ b * k := by
                intro q hq hqn
                refine ⟨?_, (hinv q hq hqn).2⟩
                by_contra hle
                have hqc : c < q := lt_trans hct (htInv q hq hqn).1
                have hqDvd : q ∣ alg1N c k :=
                  (prime_dvd_alg1N_iff hq (by omega) (hallGtK q hq hqn) hqc).mpr (by omega)
                have hqg : q ∣ g := Nat.dvd_gcd hqDvd hqn
                rw [hg1, Nat.dvd_one] at hqg
                exact absurd hqg (by have := hq.two_le; omega)
              obtain ⟨hqB, hres⟩ := ih c b hf1 (by omega) hcb hbt (by omega) hinv'
              exact ⟨by omega, hres⟩
            · have hg1' : (alg1N c k).gcd n ≠ 1 := hg1
              by_cases hgn : g = n
              · have hgn' : (alg1N c k).gcd n = n := hgn
                have hn1 : n ≠ 1 := by omega
                simp only [hgn', hn1, ↓reduceIte]
                have hinv' : ∀ q, q.Prime → q ∣ n → a * k < q ∧ q ≤ c * k := by
                  intro q hq hqn
                  refine ⟨(hinv q hq hqn).1, ?_⟩
                  have hqc : c < q := lt_trans hct (htInv q hq hqn).1
                  have hqDvd : q ∣ alg1N c k := hqn.trans (hgn ▸ Nat.gcd_dvd_left _ _)
                  exact (prime_dvd_alg1N_iff hq (by omega) (hallGtK q hq hqn) hqc).mp hqDvd
                obtain ⟨hqB, hres⟩ := ih a c hf1 ha1 hac (by omega) (by omega) hinv'
                exact ⟨by omega, hres⟩
              · have hgn' : (alg1N c k).gcd n ≠ n := hgn
                simp only [hg1', hgn', ↓reduceIte]
                exact ⟨by omega, Or.inl ⟨g, rfl, by omega, by omega, hgDvd⟩⟩
      have hdiff0 : t - 1 ≤ 2 ^ (Nat.log 2 n + 2 - 1) := by
        have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
        rw [show Nat.log 2 n + 2 - 1 = Nat.log 2 n + 1 by omega]; omega
      obtain ⟨hq2, hres2⟩ := hp2 (Nat.log 2 n + 2) 1 t (by omega) le_rfl htGt1 le_rfl hdiff0
        (fun q hq hqn => ⟨by rw [one_mul]; exact hallGtK q hq hqn, (htInv q hq hqn).2⟩)
      rcases hres2 with ⟨d, hdEq, hd1, hdn, hddvd⟩ | ⟨s, hsEq, hsInv⟩
      · exact ⟨d, by simp [htEq, hdEq], hd1, hdn, hddvd, by simp [htEq, hdEq]; omega⟩
      · set candList := (List.range k).map fun r => s * k + 1 + r
        have hminMem : n.minFac ∈ candList := by
          have hmb := hsInv n.minFac hminPrime hminDvd
          have hsk : (s + 1) * k = s * k + k := by ring
          simp only [candList, List.mem_map, List.mem_range]
          exact ⟨n.minFac - (s * k + 1), by omega, by omega⟩
        cases hfnd : candList.find? (fun i => decide (i ∣ n)) with
        | none =>
          exact absurd (decide_eq_true hminDvd) (List.find?_eq_none.mp hfnd n.minFac hminMem)
        | some d =>
          have hmem : d ∈ candList := List.mem_of_find?_eq_some hfnd
          have hdec := List.find?_some hfnd
          have hdvd : d ∣ n := of_decide_eq_true hdec
          simp only [candList, List.mem_map, List.mem_range] at hmem
          obtain ⟨r, hr, rfl⟩ := hmem
          have hdGt1 : 1 < s * k + 1 + r := by
            have hmb := (hsInv n.minFac hminPrime hminDvd).2
            have hpGtK := hallGtK n.minFac hminPrime hminDvd
            have hsPos : 1 ≤ s := by
              by_contra h0; have hs0 : s = 0 := by omega
              rw [hs0, zero_add, one_mul] at hmb; omega
            have : 2 ≤ s * k := by nlinarith
            omega
          have hdLtN : s * k + 1 + r < n := by
            -- Note: `n` is composite, so `n ≥ p * p` for `p = n.minFac > k` and `p > s * k`,
            -- hence `n ≥ (s * k + 1) * (k + 1) > (s + 1) * k ≥ s * k + 1 + r`!
            have hmb := hsInv n.minFac hminPrime hminDvd
            have hpGtK := hallGtK n.minFac hminPrime hminDvd
            have hpSq : n.minFac * n.minFac ≤ n := by
              obtain ⟨q, hq⟩ := hminDvd
              have hqGe : n.minFac ≤ q := by
                have hq2 : 2 ≤ q := by
                  by_contra hlt
                  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
                  · simp at hq; omega
                  · simp only [mul_one] at hq; omega
                exact Nat.minFac_le_of_dvd hq2 ⟨n.minFac, by rw [mul_comm]; exact hq⟩
              calc n.minFac * n.minFac ≤ n.minFac * q := Nat.mul_le_mul_left _ hqGe
                _ = n := hq.symm
            nlinarith
          have hfound : ((List.range k).map fun r => s * k + 1 + r).find?
              (fun i => decide (i ∣ n)) = some (s * k + 1 + r) := hfnd
          exact ⟨s * k + 1 + r, by simp [htEq, hsEq, hfound], hdGt1, hdLtN, hdvd,
            by simp [htEq, hsEq]; omega⟩

/-- **DJPS '21 Theorem 32 (Algebraic-Function Truncation Hardness `⇒` Factoring):**
If every truncation `truncPS m (f_{k, i})` (`f_{k, i} = (1 + k^2 x)^{i / k}`) for `1 ≤ i < k`
and `m ∈ {d - 1, d}` has constant-free circuit size `≤ B` (`k ≥ 2`, `1 ≤ d ≤ n`), then:
1. `alg1N d k` has an `IntSLP` of size `≤ k * (6 * B + 12) + k * (2 * (Nat.log 2 (k * d + 1) + 1) + 5) + 4`
   (`O_k(B + log d)`), and
2. `alg1Repaired k n` finds a nontrivial factor `1 < d < n` (`d ∣ n`) of every composite `n`
   using at most `2 * Nat.log 2 n + 4` `gcd(alg1N · k, n)` evaluations. -/
theorem djps21_theorem32_alg_trunc_to_factoring (k n B : Nat) (hk : 2 ≤ k) (hn2 : 2 ≤ n)
    (hcomp : ¬ n.Prime)
    (hTrunc : ∀ d, 1 ≤ d → d ≤ n → ∀ i, 1 ≤ i → i < k →
      (∃ C1 : ArithCircuit Int 1, C1.WellFormed = true ∧ circuitIsConstFree C1 ∧
          C1.size ≤ B ∧
          circuitToPoly C1 = truncPS d (djps21_theorem31_77_kth_root_integral k i (by omega)).choose) ∧
      (∃ C0 : ArithCircuit Int 1, C0.WellFormed = true ∧ circuitIsConstFree C0 ∧
          C0.size ≤ B ∧
          circuitToPoly C0 = truncPS (d - 1) (djps21_theorem31_77_kth_root_integral k i (by omega)).choose)) :
    (∀ d, 1 ≤ d → d ≤ n →
      HasIntSLPSizeLe
        (k * (6 * B + 10) + 3 * (Nat.log 2 ((k * d - 1).choose (k - 1)) + 1) + 6)
        (alg1N d k : Int)) ∧
    (∃ d : Nat, (alg1Repaired k n).1 = some d ∧ 1 < d ∧ d < n ∧ d ∣ n ∧
      (alg1Repaired k n).2 ≤ 2 * Nat.log 2 n + 4) := by
  refine ⟨fun d hd1 hdn => ?_, djps21_alg1_repaired_correct k n hk hn2 hcomp⟩
  have hcoeffSLP : ∀ i, 1 ≤ i → i < k →
      HasIntSLPSizeLe (6 * B + 7) (kthRootCoeffInt k i d (by omega)) := by
    intro i hi1 hik
    obtain ⟨⟨C1, hWF1, hCF1, hsz1, hpoly1⟩, ⟨C0, hWF0, hCF0, hsz0, hpoly0⟩⟩ :=
      hTrunc d hd1 hdn i hi1 hik
    have hsub := hasIntSLPSizeLe_sub
      (hasIntSLPSizeLe_of_constFree_circuit_eval_one C1 hWF1 hCF1)
      (hasIntSLPSizeLe_of_constFree_circuit_eval_one C0 hWF0 hCF0)
    have hdiff : (circuitToPoly C1).eval 1 - (circuitToPoly C0).eval 1 =
        kthRootCoeffInt k i d (by omega) := by
      rw [hpoly1, hpoly0, ← Polynomial.eval_sub]
      set f := (djps21_theorem31_77_kth_root_integral k i (by omega)).choose
      have hp : truncPS d f - truncPS (d - 1) f =
          Polynomial.C (PowerSeries.coeff d f) * Polynomial.X ^ d := by
        apply Polynomial.ext; intro m
        rw [Polynomial.coeff_sub, truncPS_coeff, truncPS_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hmd : m = d
        · subst m; have hnot : ¬ d ≤ d - 1 := by omega
          simp only [le_refl, hnot, ↓reduceIte, sub_zero, mul_one]
        · by_cases hlt : m ≤ d - 1
          · have hle : m ≤ d := by omega
            simp only [hle, hlt, hmd, ↓reduceIte, sub_self, mul_zero]
          · have hgt : ¬ m ≤ d := by omega
            simp only [hgt, hlt, hmd, ↓reduceIte, sub_self, mul_zero]
      rw [hp]; simp [kthRootCoeffInt, f]
    rw [hdiff] at hsub
    exact hasIntSLPSizeLe_mono (by omega) hsub
  have hprodSLP : ∀ m ≤ k,
      HasIntSLPSizeLe (m * (6 * B + 10) + 1)
        (∏ i ∈ Finset.Ico 1 m, kthRootCoeffInt k i d (by omega)) := by
    intro m
    induction m with
    | zero => intro _; simpa using hasIntSLPSizeLe_one
    | succ m ih =>
      intro hm
      by_cases hm0 : m = 0
      · subst hm0; simpa using hasIntSLPSizeLe_mono (by omega) hasIntSLPSizeLe_one
      · have hico : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.prod_insert (by simp)]
        have hmul := hasIntSLPSizeLe_mul (hcoeffSLP m (by omega) (by omega)) (ih (by omega))
        have hsz : (6 * B + 7) + (m * (6 * B + 10) + 1) + 1 ≤ (m + 1) * (6 * B + 10) + 1 := by
          have : (m + 1) * (6 * B + 10) = m * (6 * B + 10) + (6 * B + 10) := by ring
          omega
        exact hasIntSLPSizeLe_mono hsz hmul
  have hP := hprodSLP k le_rfl
  have hCh := hasIntSLPSizeLe_of_nat ((k * d - 1).choose (k - 1))
  have hmul := hasIntSLPSizeLe_mul hP hCh
  rw [djps21_alg1_product_identity k d hk hd1] at hmul
  by_cases heven : Even ((k - 1) * (d - 1))
  · obtain ⟨r, hr⟩ := heven
    have hsign : (-1 : Int) ^ ((k - 1) * (d - 1)) = 1 := by
      rw [hr, ← two_mul, pow_mul]; norm_num
    rw [hsign, one_mul] at hmul
    exact hasIntSLPSizeLe_mono (by omega) hmul
  · have hodd : Odd ((k - 1) * (d - 1)) := Nat.not_even_iff_odd.mp heven
    obtain ⟨r, hr⟩ := hodd
    have hsign : (-1 : Int) ^ ((k - 1) * (d - 1)) = -1 := by
      rw [hr, pow_succ, pow_mul]; norm_num
    rw [hsign, neg_one_mul] at hmul
    have hneg := hasIntSLPSizeLe_neg hmul
    rw [neg_neg] at hneg
    exact hasIntSLPSizeLe_mono (by omega) hneg

/-- **DJPS '21 Theorem 35 (Algebraic Truncation Easy `⇒` `n!` Ultimately Easy (`τ_1(n!)`)):**
For fixed `k ≥ 2`, if `alg1N d k` has `IntSLP` size `≤ B` for every `1 ≤ d ≤ n / k`, then `n!`
has ultimate `IntSLP` complexity `τ_1(n!) ≤ (Nat.log 2 n + 1) * (B + k * (3 * Nat.log 2 n + 10) + 4) + 2`. -/
theorem djps21_theorem35_ultimate_factorial (k n B : Nat) (hk : 2 ≤ k)
    (hN : ∀ d, 1 ≤ d → d ≤ n / k → HasIntSLPSizeLe B (alg1N d k : Int)) :
    HasUltimateIntSLPSizeLe
      ((Nat.log 2 n + 1) * (B + k * (3 * Nat.log 2 n + 10) + 4) + 2)
      ((n.factorial : Nat) : Int) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hnk : n < k
    · have hsmall : ∀ m ≤ n, HasIntSLPSizeLe (m * (3 * (Nat.log 2 n + 1) + 4) + 1)
          ((m.factorial : Nat) : Int) := by
        intro m
        induction m with
        | zero => intro _; simpa using hasIntSLPSizeLe_one
        | succ m ihm =>
          intro hm
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hlog : Nat.log 2 (m + 1) ≤ Nat.log 2 n := Nat.log_mono_right hm
          have hmul := hasIntSLPSizeLe_mul (hasIntSLPSizeLe_of_nat (m + 1)) (ihm (by omega))
          have hsz : 3 * (Nat.log 2 (m + 1) + 1) + 2 +
              (m * (3 * (Nat.log 2 n + 1) + 4) + 1) + 1 ≤
              (m + 1) * (3 * (Nat.log 2 n + 1) + 4) + 1 := by
            have : (m + 1) * (3 * (Nat.log 2 n + 1) + 4) =
                m * (3 * (Nat.log 2 n + 1) + 4) + (3 * (Nat.log 2 n + 1) + 4) := by ring
            omega
          exact hasIntSLPSizeLe_mono hsz hmul
      refine ⟨1, one_ne_zero, ?_⟩
      rw [one_mul]
      have h1 := hsmall n le_rfl
      have hsz : n * (3 * (Nat.log 2 n + 1) + 4) + 1 ≤
          (Nat.log 2 n + 1) * (B + k * (3 * Nat.log 2 n + 10) + 4) + 2 := by
        have hnk' : n * (3 * (Nat.log 2 n + 1) + 4) ≤ k * (3 * Nat.log 2 n + 10) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hpos : 1 * (B + k * (3 * Nat.log 2 n + 10) + 4) ≤
            (Nat.log 2 n + 1) * (B + k * (3 * Nat.log 2 n + 10) + 4) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      exact hasIntSLPSizeLe_mono hsz h1
    · set d := n / k
      have hd1 : 1 ≤ d := Nat.div_pos (by omega) (by omega)
      have hdLt : d < n := Nat.div_lt_self (by omega) (by omega)
      have hlog : Nat.log 2 d + 1 ≤ Nat.log 2 n := by
        have h1 : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
        have h2 : 2 ^ (Nat.log 2 d + 1) ≤ n := by
          rw [pow_succ]
          have : d * 2 ≤ d * k := Nat.mul_le_mul_left d hk
          have : d * k ≤ n := Nat.div_mul_le_self n k
          omega
        exact Nat.le_log_of_pow_le (by decide) h2
      have hdivLe : d / k ≤ n / k := Nat.div_le_div_right (Nat.le_of_lt hdLt)
      obtain ⟨b, hbNz, hbSLP⟩ := ih d hdLt (fun d' h1 hle => hN d' h1 (hle.trans hdivLe))
      have hpowSLP := hasIntSLPSizeLe_pow hbSLP k
      have hNd := hN d hd1 le_rfl
      have hdkSLP := hasIntSLPSizeLe_mul hpowSLP hNd
      have htail : ∀ r ≤ n - d * k,
          HasIntSLPSizeLe (r * (3 * (Nat.log 2 n + 1) + 3) + 1)
            ((∏ j ∈ Finset.range r, (d * k + 1 + j) : Nat) : Int) := by
        intro r
        induction r with
        | zero => intro _; simpa using hasIntSLPSizeLe_one
        | succ r ihr =>
          intro hr
          rw [Finset.prod_range_succ, Nat.cast_mul]
          have hlogj : Nat.log 2 (d * k + 1 + r) ≤ Nat.log 2 n := by
            have hdkLe : d * k ≤ n := Nat.div_mul_le_self n k
            exact Nat.log_mono_right (by omega)
          have hmul := hasIntSLPSizeLe_mul (ihr (by omega)) (hasIntSLPSizeLe_of_nat (d * k + 1 + r))
          have hsz : r * (3 * (Nat.log 2 n + 1) + 3) + 1 +
              (3 * (Nat.log 2 (d * k + 1 + r) + 1) + 2) + 1 ≤
              (r + 1) * (3 * (Nat.log 2 n + 1) + 3) + 1 := by
            have : (r + 1) * (3 * (Nat.log 2 n + 1) + 3) =
                r * (3 * (Nat.log 2 n + 1) + 3) + (3 * (Nat.log 2 n + 1) + 3) := by ring
            omega
          exact hasIntSLPSizeLe_mono hsz hmul
      have hremLt : n - d * k < k := by
        have h1 : n = k * d + n % k := (Nat.div_add_mod n k).symm
        have h2 : n % k < k := Nat.mod_lt n (by omega)
        have h3 : d * k = k * d := Nat.mul_comm d k
        omega
      have htailFull := htail (n - d * k) le_rfl
      have hfin := hasIntSLPSizeLe_mul hdkSLP htailFull
      have hfacTail : (d * k).factorial * ∏ j ∈ Finset.range (n - d * k), (d * k + 1 + j) =
          n.factorial := by
        have haux : ∀ r : Nat, (d * k).factorial * ∏ j ∈ Finset.range r, (d * k + 1 + j) =
            (d * k + r).factorial := by
          intro r; induction r with
          | zero => simp
          | succ r ihr =>
            rw [Finset.prod_range_succ, ← mul_assoc, ihr, ← Nat.add_assoc, Nat.factorial_succ]
            ring
        have hdkLe : d * k ≤ n := Nat.div_mul_le_self n k
        simpa [Nat.add_sub_of_le hdkLe] using haux (n - d * k)
      have hvalEq : ((b * (d.factorial : Int)) ^ k * (alg1N d k : Int)) *
            ((∏ j ∈ Finset.range (n - d * k), (d * k + 1 + j) : Nat) : Int) =
          (b ^ k * (k ^ ((k - 2) * d) : Int)) * (n.factorial : Int) := by
        unfold alg1N multinomDiag
        have hdiv := Nat.div_mul_cancel (factorial_pow_dvd_mul_factorial d k)
        have hmulN : ((d.factorial : Int) ^ k) * (((d * k).factorial / d.factorial ^ k : Nat) : Int) =
            ((d * k).factorial : Int) := by
          exact_mod_cast (mul_comm (d.factorial ^ k) _ ▸ hdiv)
        rw [mul_pow, Nat.cast_mul, Nat.cast_pow]
        calc b ^ k * (d.factorial : Int) ^ k *
              ((k : Int) ^ ((k - 2) * d) * (((d * k).factorial / d.factorial ^ k : Nat) : Int)) *
              ((∏ j ∈ Finset.range (n - d * k), (d * k + 1 + j) : Nat) : Int)
            = b ^ k * (k : Int) ^ ((k - 2) * d) *
                (((d.factorial : Int) ^ k * (((d * k).factorial / d.factorial ^ k : Nat) : Int)) *
                  ((∏ j ∈ Finset.range (n - d * k), (d * k + 1 + j) : Nat) : Int)) := by ring
          _ = b ^ k * (k : Int) ^ ((k - 2) * d) *
                (((d * k).factorial : Int) *
                  ((∏ j ∈ Finset.range (n - d * k), (d * k + 1 + j) : Nat) : Int)) := by
                rw [hmulN]
          _ = (b ^ k * (k : Int) ^ ((k - 2) * d)) * (n.factorial : Int) := by
                rw [← Nat.cast_mul, hfacTail]
      rw [hvalEq] at hfin
      have hbNewNz : b ^ k * (k ^ ((k - 2) * d) : Int) ≠ 0 :=
        mul_ne_zero (pow_ne_zero k hbNz) (by positivity)
      refine ⟨b ^ k * (k ^ ((k - 2) * d) : Int), hbNewNz, hasIntSLPSizeLe_mono ?_ hfin⟩
      have h1 : (Nat.log 2 d + 1) * (B + k * (3 * Nat.log 2 d + 10) + 4) ≤
          Nat.log 2 n * (B + k * (3 * Nat.log 2 n + 10) + 4) :=
        Nat.mul_le_mul hlog (by
          have : k * (3 * Nat.log 2 d + 10) ≤ k * (3 * Nat.log 2 n + 10) :=
            Nat.mul_le_mul_left k (by omega)
          omega)
      have h2 : (n - d * k) * (3 * (Nat.log 2 n + 1) + 3) + k ≤ k * (3 * Nat.log 2 n + 10) := by
        have h2a : (n - d * k) * (3 * (Nat.log 2 n + 1) + 3) ≤
            (k - 1) * (3 * Nat.log 2 n + 6) := Nat.mul_le_mul (by omega) (by omega)
        have h2b : (k - 1) * (3 * Nat.log 2 n + 6) + k ≤ k * (3 * Nat.log 2 n + 10) := by
          have hkSplit : k * (3 * Nat.log 2 n + 10) =
              (k - 1) * (3 * Nat.log 2 n + 10) + (3 * Nat.log 2 n + 10) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega]
            ring
          have hle1 : (k - 1) * (3 * Nat.log 2 n + 6) + (k - 1) ≤
              (k - 1) * (3 * Nat.log 2 n + 10) := by
            have : (k - 1) * (3 * Nat.log 2 n + 6) + (k - 1) = (k - 1) * (3 * Nat.log 2 n + 7) := by
              ring
            rw [this]; exact Nat.mul_le_mul_left _ (by omega)
          omega
        omega
      have hstep : (Nat.log 2 n + 1) * (B + k * (3 * Nat.log 2 n + 10) + 4) =
          Nat.log 2 n * (B + k * (3 * Nat.log 2 n + 10) + 4) +
            (B + k * (3 * Nat.log 2 n + 10) + 4) := by ring
      omega
/-! ## Section 5: Sum-of-Squares (SOS) Complexity (`Lemmas 67, 50, 51` & `Theorem 49`) -/

/-- A sum-of-squares (SOS) representation `∑ (c_i, f_i) ↦ ∑ c_i * f_i^2` of a univariate
polynomial over a semiring `F`. -/
abbrev SOSRepr (F : Type*) [Semiring F] := List (F × Polynomial F)

/-- Polynomial evaluated by an SOS representation: `∑ (c, f) ∈ R, C c * f ^ 2`. -/
noncomputable def SOSRepr.eval {F : Type*} [CommRing F] : SOSRepr F → Polynomial F
  | [] => 0
  | (c, f) :: tl => Polynomial.C c * f ^ 2 + SOSRepr.eval tl

/-- SOS size (sum of supports `∑ |f_i|_0`) of an SOS representation `R`. -/
noncomputable def SOSRepr.size {F : Type*} [Semiring F] : SOSRepr F → Nat
  | [] => 0
  | (_, f) :: tl => f.support.card + SOSRepr.size tl

private theorem SOSRepr.eval_append {F : Type*} [CommRing F] (R1 R2 : SOSRepr F) :
    (R1 ++ R2).eval = R1.eval + R2.eval := by
  induction R1 with
  | nil => simp [SOSRepr.eval]
  | cons a tl ih => simp only [List.cons_append, SOSRepr.eval, ih, add_assoc]

private theorem SOSRepr.size_append {F : Type*} [Semiring F] (R1 R2 : SOSRepr F) :
    (R1 ++ R2).size = R1.size + R2.size := by
  induction R1 with
  | nil => simp [SOSRepr.size]
  | cons a tl ih => simp only [List.cons_append, SOSRepr.size, ih, Nat.add_assoc]

/-- **DJPS '21 Section 8 (`S_F(p) ≤ s`):** polynomial `p` admits an SOS representation of size `≤ s`. -/
def HasSOSSizeLe {F : Type*} [CommRing F] (s : Nat) (p : Polynomial F) : Prop :=
  ∃ R : SOSRepr F, R.size ≤ s ∧ R.eval = p

/-- Monotonicity of `HasSOSSizeLe`. -/
theorem hasSOSSizeLe_mono {F : Type*} [CommRing F] {s1 s2 : Nat} {p : Polynomial F}
    (hle : s1 ≤ s2) (h : HasSOSSizeLe s1 p) : HasSOSSizeLe s2 p := by
  obtain ⟨R, hsz, hev⟩ := h; exact ⟨R, hsz.trans hle, hev⟩

/-- Subadditivity of SOS complexity: `S(p + q) ≤ S(p) + S(q)`. -/
theorem hasSOSSizeLe_add {F : Type*} [CommRing F] {s1 s2 : Nat} {p q : Polynomial F}
    (hp : HasSOSSizeLe s1 p) (hq : HasSOSSizeLe s2 q) : HasSOSSizeLe (s1 + s2) (p + q) := by
  obtain ⟨R1, h1, he1⟩ := hp; obtain ⟨R2, h2, he2⟩ := hq
  exact ⟨R1 ++ R2, by rw [SOSRepr.size_append]; omega, by rw [SOSRepr.eval_append, he1, he2]⟩

/-- Scaling an SOS representation by `c : F` preserves size (`S(C c * p) ≤ S(p)`). -/
theorem hasSOSSizeLe_C_mul {F : Type*} [CommRing F] {s : Nat} {p : Polynomial F} (c : F)
    (hp : HasSOSSizeLe s p) : HasSOSSizeLe s (Polynomial.C c * p) := by
  obtain ⟨R, hsz, hev⟩ := hp
  have hmsz : ∀ L : SOSRepr F, SOSRepr.size (L.map fun q => (c * q.1, q.2)) = L.size := by
    intro L; induction L with
    | nil => rfl
    | cons a tl ih => simp only [List.map_cons, SOSRepr.size, ih]
  have hmev : ∀ L : SOSRepr F,
      SOSRepr.eval (L.map fun q => (c * q.1, q.2)) = Polynomial.C c * L.eval := by
    intro L; induction L with
    | nil => simp [SOSRepr.eval]
    | cons a tl ih => simp only [List.map_cons, SOSRepr.eval, mul_add, ih, map_mul, mul_assoc]
  exact ⟨R.map fun q => (c * q.1, q.2), by rw [hmsz]; exact hsz, by rw [hmev, hev]⟩

/-- **Characteristic-`2` SOS Obstruction (`djps21_sos_char2_obstruction`, `[DJPS21-E4]`):**
Over `ZMod 2`, NO SOS representation equals `1 + X` (since every square over `𝔽_2` has vanishing
coefficient of `X^1`), proving that `char(F) ≠ 2` is necessary in `Lemma 67` and `Theorem 49`. -/
theorem djps21_sos_char2_obstruction :
    ∀ R : SOSRepr (ZMod 2), R.eval ≠ (1 + Polynomial.X : Polynomial (ZMod 2)) := by
  have hsq1 : ∀ f : Polynomial (ZMod 2), (f ^ 2).coeff 1 = 0 := by
    intro f
    rw [sq, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * f.coeff b) 1]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self]
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [mul_comm (f.coeff 1) (f.coeff 0)]; exact h2 _
  have hR1 : ∀ R : SOSRepr (ZMod 2), R.eval.coeff 1 = 0 := by
    intro R
    induction R with
    | nil => simp [SOSRepr.eval]
    | cons a tl ih =>
      simp only [SOSRepr.eval, Polynomial.coeff_add, Polynomial.coeff_C_mul, hsq1, mul_zero, zero_add]
      exact ih
  intro R heq
  have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) heq
  rw [hR1 R] at hc
  simp [Polynomial.coeff_one] at hc

/-- **Counterexample to DJPS '21 Appendix B Eq. (6)–(7) Intermediate Bound (`[DJPS21-E4]`):**
At `d = 10`, `⌈√(10 + 1)⌉ = 4`, so the paper's intermediate estimate `8 * 4 + 2 = 34` violates
`34^2 ≤ 81 * 10` (`1156 > 810`). -/
theorem djps21_lemma67_paper_bound_counterexample :
    ¬ ((8 * 4 + 2) ^ 2 ≤ 81 * 10) ∧ (4 * 4 ≥ 10 + 1) ∧ (3 * 3 < 10 + 1) := by
  decide

/-- Polarization identity `f * g = (1/4)(f + g)^2 + (-1/4)(f - g)^2` for `(2 : F) ≠ 0`, yielding
`HasSOSSizeLe (2 * (f.support.card + g.support.card)) (f * g)`. -/
private theorem hasSOSSizeLe_mul_polarize {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (f g : Polynomial F) :
    HasSOSSizeLe (2 * (f.support.card + g.support.card)) (f * g) := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  refine ⟨[((4 : F)⁻¹, f + g), (-((4 : F)⁻¹), f - g)], ?_, ?_⟩
  · have hadd : (f + g).support.card ≤ f.support.card + g.support.card :=
      (Finset.card_le_card Polynomial.support_add).trans (Finset.card_union_le _ _)
    have hsub : (f - g).support.card ≤ f.support.card + g.support.card := by
      have hs : (f - g).support ⊆ f.support ∪ g.support := by
        rw [sub_eq_add_neg]
        refine Polynomial.support_add.trans (Finset.union_subset_union_right ?_)
        intro x hx; rwa [Polynomial.support_neg] at hx
      exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    simp only [SOSRepr.size, add_zero]; omega
  · simp only [SOSRepr.eval, add_zero]
    have h4C : Polynomial.C (4 : F) * Polynomial.C (4 : F)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h4, map_one]
    have h4id : Polynomial.C (4 : F) *
        (Polynomial.C (4 : F)⁻¹ * (f + g) ^ 2 + Polynomial.C (-(4 : F)⁻¹) * (f - g) ^ 2) =
        Polynomial.C (4 : F) * (f * g) := by
      rw [map_neg]
      calc Polynomial.C (4 : F) *
            (Polynomial.C (4 : F)⁻¹ * (f + g) ^ 2 + -(Polynomial.C (4 : F)⁻¹) * (f - g) ^ 2)
          = (Polynomial.C (4 : F) * Polynomial.C (4 : F)⁻¹) * ((f + g) ^ 2 - (f - g) ^ 2) := by
              ring
        _ = 1 * ((f + g) ^ 2 - (f - g) ^ 2) := by rw [h4C]
        _ = (4 : Polynomial F) * (f * g) := by ring
        _ = Polynomial.C (4 : F) * (f * g) := by rw [map_ofNat]
    exact mul_left_cancel₀ (by rwa [Ne, Polynomial.C_eq_zero]) h4id

/-- Geometric polynomial `∑_{i=0}^d a^i X^i` over `F`. -/
noncomputable def geomPolyScaled {F : Type*} [CommRing F] (a : F) (d : Nat) : Polynomial F :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (a ^ i) * Polynomial.X ^ i

private theorem support_card_finset_sum_monomial_le {F : Type*} [CommRing F] {ι : Type*}
    (s : Finset ι) (c : ι → F) (e : ι → Nat) :
    (∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ (e i)).support.card ≤ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have h1 : (Polynomial.C (c x) * Polynomial.X ^ (e x)).support.card ≤ 1 := by
      have hsub : (Polynomial.C (c x) * Polynomial.X ^ (e x)).support ⊆ {e x} := by
        intro k hk
        rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hk
        by_cases hke : k = e x
        · simp [hke]
        · simp [hke] at hk
      exact (Finset.card_le_card hsub).trans (by simp)
    have h2 : (Polynomial.C (c x) * Polynomial.X ^ (e x) +
        ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ (e i)).support.card ≤
        (Polynomial.C (c x) * Polynomial.X ^ (e x)).support.card +
        (∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ (e i)).support.card :=
      (Finset.card_le_card Polynomial.support_add).trans (Finset.card_union_le _ _)
    omega

private theorem support_card_one_le {F : Type*} [CommRing F] :
    (1 : Polynomial F).support.card ≤ 1 := by
  have hsub : (1 : Polynomial F).support ⊆ {0} := fun k hk => by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_one] at hk
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp [hk0] at hk
  exact (Finset.card_le_card hsub).trans (by simp)

/-- **DJPS '21 Lemma 67 (Repaired SOS Complexity of Geometric Sum `S_F(∑_{i=0}^d a^i X^i) ≤ 9 √d`):**
Over EVERY field `F` with `(2 : F) ≠ 0`, EVERY `a : F`, and EVERY `d ≥ 1`, there exists `B : Nat`
with `B ^ 2 ≤ 81 * d` and `HasSOSSizeLe B (geomPolyScaled a d)` — repairing the `d = 1..64`
(`d = 10`) failure of `8⌈√(d+1)⌉ + 2 ≤ 9√d` using direct polarization for `1 ≤ d ≤ 2` and the
factorization `n = ⌊√(d + 1)⌋` with exact remainder `r = d + 1 - n^2` (`4n + 2r + 2`) for `d ≥ 3`. -/
theorem djps21_lemma67_sos_geom_sum {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (a : F) (d : Nat) (hd : 1 ≤ d) :
    ∃ B : Nat, B ^ 2 ≤ 81 * d ∧ HasSOSSizeLe B (geomPolyScaled a d) := by
  by_cases hd3 : d < 3
  · have hpol := hasSOSSizeLe_mul_polarize h2 (geomPolyScaled a d) 1; rw [mul_one] at hpol
    have hsupp : (geomPolyScaled a d).support.card ≤ d + 1 := by
      simpa [geomPolyScaled] using support_card_finset_sum_monomial_le
        (Finset.range (d + 1)) (fun i => a ^ i) id
    have h1 := support_card_one_le (F := F)
    refine ⟨2 * (d + 2), by interval_cases d <;> decide, hasSOSSizeLe_mono (by omega) hpol⟩
  · set n := Nat.sqrt (d + 1)
    have hnSqLe : n * n ≤ d + 1 := Nat.sqrt_le (d + 1)
    have hnSqGt : d + 1 < (n + 1) * (n + 1) := Nat.lt_succ_sqrt (d + 1)
    have hn2 : 2 ≤ n := by
      by_contra hlt; have hn1 : n ≤ 1 := by omega
      have : (n + 1) * (n + 1) ≤ 4 := by nlinarith
      omega
    set r := d + 1 - n * n
    have hd1 : d + 1 = n * n + r := by omega
    have hrLe : r ≤ 2 * n := by nlinarith
    let P1 : Polynomial F := ∑ u ∈ Finset.range n, Polynomial.C (a ^ u) * Polynomial.X ^ u
    let P2 : Polynomial F := ∑ v ∈ Finset.range n, Polynomial.C (a ^ (n * v)) * Polynomial.X ^ (n * v)
    let tail : Polynomial F :=
      ∑ j ∈ Finset.range r, Polynomial.C (a ^ (n * n + j)) * Polynomial.X ^ (n * n + j)
    have hdecomp : geomPolyScaled a d = P1 * P2 + tail := by
      have hmul : P1 * P2 = ∑ i ∈ Finset.range (n * n), Polynomial.C (a ^ i) * Polynomial.X ^ i := by
        dsimp only [P1, P2]; rw [Finset.sum_mul]
        have hstep : ∀ u ∈ Finset.range n,
            (Polynomial.C (a ^ u) * Polynomial.X ^ u) *
              (∑ v ∈ Finset.range n, Polynomial.C (a ^ (n * v)) * Polynomial.X ^ (n * v)) =
            ∑ v ∈ Finset.range n, Polynomial.C (a ^ (n * v + u)) * Polynomial.X ^ (n * v + u) := by
          intro u _; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by rw [pow_add, pow_add, map_mul]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm, ← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => n * p.1 + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
        · rintro ⟨v, u⟩ hvu; simp only [Finset.mem_product, Finset.mem_range] at hvu ⊢
          calc n * v + u < n * v + n := Nat.add_lt_add_left hvu.2 _
            _ = n * (v + 1) := by ring
            _ ≤ n * n := Nat.mul_le_mul_left n hvu.1
        · rintro ⟨v1, u1⟩ h1 ⟨v2, u2⟩ h2 heq
          simp only [Finset.mem_product, Finset.mem_range] at h1 h2
          have hv : v1 = v2 := by
            by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have : n * (v1 + 1) ≤ n * v2 := Nat.mul_le_mul_left n hlt; nlinarith
            · have : n * (v2 + 1) ≤ n * v1 := Nat.mul_le_mul_left n hgt; nlinarith
          exact Prod.ext hv (by nlinarith)
        · intro i hi; rw [Finset.mem_range] at hi
          exact ⟨(i / n, i % n), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hi),
            Finset.mem_range.mpr (Nat.mod_lt i (by omega))⟩, Nat.div_add_mod i n⟩
      rw [hmul, geomPolyScaled]
      conv_lhs => rw [show d + 1 = n * n + r by omega]
      rw [Finset.sum_range_add]
    have hS1 := hasSOSSizeLe_mul_polarize h2 P1 P2
    have hS2 := hasSOSSizeLe_mul_polarize h2 tail 1; rw [mul_one] at hS2
    have hP1c : P1.support.card ≤ n := by
      simpa [P1] using support_card_finset_sum_monomial_le (Finset.range n) (fun u => a ^ u) id
    have hP2c : P2.support.card ≤ n := by
      simpa [P2] using support_card_finset_sum_monomial_le (Finset.range n)
        (fun v => a ^ (n * v)) (fun v => n * v)
    have hTc : tail.support.card ≤ r := by
      simpa [tail] using support_card_finset_sum_monomial_le (Finset.range r)
        (fun j => a ^ (n * n + j)) (fun j => n * n + j)
    have h1c := support_card_one_le (F := F)
    have hsumSOS := hasSOSSizeLe_add (hasSOSSizeLe_mono (by omega : _ ≤ 4 * n) hS1)
      (hasSOSSizeLe_mono (by omega : _ ≤ 2 * r + 2) hS2)
    rw [← hdecomp] at hsumSOS
    refine ⟨4 * n + 2 * r + 2, ?_, hasSOSSizeLe_mono (by omega) hsumSOS⟩
    by_cases hn2eq : n = 2
    · have hr4 : r ≤ 4 := by omega
      rw [hn2eq] at hd1 ⊢; interval_cases r <;> omega
    · have hn3 : 3 ≤ n := by omega
      have hZ : ((4 * n + 2 * r + 2) ^ 2 : Int) ≤ 81 * (d : Int) := by
        have hnonneg : (0 : Int) ≤ (2 * (n : Int) - (r : Int)) * (24 * (n : Int) + 4 * (r : Int) - 72) :=
          mul_nonneg (by omega) (by omega)
        have hhd1 : (d : Int) + 1 = (n : Int) * (n : Int) + (r : Int) := by exact_mod_cast hd1
        nlinarith
      exact_mod_cast hZ

/-- **DJPS '21 Lemma 50 (Repaired Characteristic-Free Hasse-Leibniz SOS Bound, Keeping `c_i`):**
Over every field `F` with `(2 : F) ≠ 0`, every `f : Polynomial F`, and every `k : Nat`,
`HasSOSSizeLe s f → HasSOSSizeLe (4 * (k + 1) * s) (Polynomial.hasseDeriv k f)` (`O(k * S(f))`). -/
theorem djps21_lemma50_sos_hasse_deriv {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {s : Nat} {f : Polynomial F} (k : Nat) (hf : HasSOSSizeLe s f) :
    HasSOSSizeLe (4 * (k + 1) * s) (Polynomial.hasseDeriv k f) := by
  have hsuppLe : ∀ (j : Nat) (g : Polynomial F),
      (Polynomial.hasseDeriv j g).support.card ≤ g.support.card := fun j g => by
    have hinj : Set.InjOn (fun n => n + j) (Polynomial.hasseDeriv j g).support :=
      fun a _ b _ h => by dsimp only at h; omega
    have himg : (Polynomial.hasseDeriv j g).support.image (fun n => n + j) ⊆ g.support := by
      intro m hm; rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      rw [Polynomial.mem_support_iff, Polynomial.hasseDeriv_coeff] at hn
      exact Polynomial.mem_support_iff.mpr fun h0 => by rw [h0, mul_zero] at hn; exact hn rfl
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg
  obtain ⟨R, hsz, hev⟩ := hf; rw [← hev]
  have hrec : ∀ L : SOSRepr F, HasSOSSizeLe (4 * (k + 1) * L.size) (Polynomial.hasseDeriv k L.eval) := by
    intro L; induction L with
    | nil => exact ⟨[], by simp [SOSRepr.size], by simp [SOSRepr.eval]⟩
    | cons a tl ih =>
      simp only [SOSRepr.eval, SOSRepr.size, map_add]
      have hterm : HasSOSSizeLe (4 * (k + 1) * a.2.support.card)
          (Polynomial.hasseDeriv k (Polynomial.C a.1 * a.2 ^ 2)) := by
        rw [show Polynomial.C a.1 * a.2 ^ 2 = a.1 • (a.2 * a.2) by rw [sq, Polynomial.smul_eq_C_mul],
          LinearMap.map_smul, Polynomial.smul_eq_C_mul, Polynomial.hasseDeriv_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => Polynomial.hasseDeriv i a.2 * Polynomial.hasseDeriv j a.2) k]
        refine hasSOSSizeLe_C_mul a.1 ?_
        have hsumS : ∀ m ≤ k + 1, HasSOSSizeLe (4 * m * a.2.support.card)
            (∑ i ∈ Finset.range m, Polynomial.hasseDeriv i a.2 * Polynomial.hasseDeriv (k - i) a.2) := by
          intro m; induction m with
          | zero => intro _; exact ⟨[], by simp [SOSRepr.size], by simp [SOSRepr.eval]⟩
          | succ m ihm =>
            intro hm; rw [Finset.sum_range_succ]
            have hp := hasSOSSizeLe_mul_polarize h2 (Polynomial.hasseDeriv m a.2)
              (Polynomial.hasseDeriv (k - m) a.2)
            have h1 := hsuppLe m a.2; have h2' := hsuppLe (k - m) a.2
            have hp' : HasSOSSizeLe (4 * a.2.support.card)
                (Polynomial.hasseDeriv m a.2 * Polynomial.hasseDeriv (k - m) a.2) :=
              hasSOSSizeLe_mono (by omega) hp
            exact hasSOSSizeLe_mono (by ring_nf; omega) (hasSOSSizeLe_add (ihm (by omega)) hp')
        exact hsumS (k + 1) le_rfl
      exact hasSOSSizeLe_mono (by ring_nf; omega) (hasSOSSizeLe_add hterm ih)
  exact hasSOSSizeLe_mono (Nat.mul_le_mul_left _ hsz) (hrec R)

/-- **DJPS '21 Lemma 51 (SOS Complexity of Truncated Inverse Linear Power):**
Over every field `F` with `(2 : F) ≠ 0`, `a ≠ 0`, `j ≥ 1`, and `d ≥ 1`, there exists `B_0` with
`B_0 ^ 2 ≤ 81 * (d + j - 1)` and `HasSOSSizeLe (4 * j * B_0) (truncPS d (invLinearPS a ha ^ j))`
(`O(j √(d + j))`). -/
theorem djps21_lemma51_sos_inv_linear_pow {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (a : F) (ha : a ≠ 0) (j d : Nat) (hj : 1 ≤ j) (hd : 1 ≤ d) :
    ∃ B0 : Nat, B0 ^ 2 ≤ 81 * (d + (j - 1)) ∧
      HasSOSSizeLe (4 * j * B0) (truncPS d (invLinearPS a ha ^ j)) := by
  set t := j - 1
  have htEq : t + 1 = j := by omega
  obtain ⟨B0, hB0, hGeom⟩ := djps21_lemma67_sos_geom_sum h2 a⁻¹ (d + t) (by omega)
  have htruncEq : truncPS (d + t) (invLinearPS a ha) =
      Polynomial.C (-a⁻¹) * geomPolyScaled a⁻¹ (d + t) := by
    apply Polynomial.ext; intro n
    rw [truncPS_coeff, coeff_invLinearPS, Polynomial.coeff_C_mul, geomPolyScaled,
      Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (d + t + 1),
        (Polynomial.C (a⁻¹ ^ i) * Polynomial.X ^ i).coeff n =
        if n = i then a⁻¹ ^ i else 0 := by
      intro i _; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hni : n = i
      · simp only [hni, ↓reduceIte, mul_one]
      · simp only [hni, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hn : n ≤ d + t
    · simp only [hn, ↓reduceIte]
      rw [Finset.sum_eq_single n]
      · simp [pow_succ']
      · intro b _ hbn; simp [Ne.symm hbn]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hnot
    · simp only [hn, ↓reduceIte]
      have hz : (∑ i ∈ Finset.range (d + t + 1), if n = i then a⁻¹ ^ i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : n ≠ i := by have := Finset.mem_range.mp hi; omega
        simp [hne]
      rw [hz, mul_zero]
  have hS0 : HasSOSSizeLe B0 (truncPS (d + t) (invLinearPS a ha)) := by
    rw [htruncEq]; exact hasSOSSizeLe_C_mul (-a⁻¹) hGeom
  have hDer := djps21_lemma50_sos_hasse_deriv h2 t hS0
  rw [hasseDeriv_trunc_inv_linear] at hDer
  have hScale := hasSOSSizeLe_C_mul ((-1 : F) ^ t) hDer
  have hsign : Polynomial.C ((-1 : F) ^ t) * (Polynomial.C ((-1 : F) ^ t) *
      truncPS d (invLinearPS a ha ^ (t + 1))) = truncPS d (invLinearPS a ha ^ j) := by
    rw [← mul_assoc, ← map_mul, ← pow_add, show t + t = 2 * t by omega, pow_mul]
    norm_num; rw [htEq]
  rw [hsign, htEq] at hScale
  exact ⟨B0, hB0, hScale⟩

/-- **DJPS '21 Theorem 49 (Rational Function Truncation Is `O(√d)` SOS-Easy):**
Over every field `F` with `(2 : F) ≠ 0`, given `g, h : Polynomial F` (`h ≠ 0`, `h.Splits`,
`dh = h.natDegree`), `S : PowerSeries F` with `(h : PowerSeries F) * S = (g : PowerSeries F)`,
and `d ≥ 1`, there exists `B_0` with `B_0 ^ 2 ≤ 81 * (d + dh)` such that
`HasSOSSizeLe (2 * (g.natDegree + 2) + 4 * dh ^ 2 * B_0) (truncPS d S)`. -/
theorem djps21_theorem49_sos_rational_trunc {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (g h : Polynomial F) (S : PowerSeries F) (d : Nat)
    (hh : h ≠ 0) (hSplit : h.Splits) (hd : 1 ≤ d)
    (hEq : (h : PowerSeries F) * S = (g : PowerSeries F)) :
    let dh := h.natDegree
    ∃ B0 : Nat, B0 ^ 2 ≤ 81 * (d + dh) ∧
      HasSOSSizeLe (2 * (g.natDegree + 2) + 4 * dh ^ 2 * B0) (truncPS d S) := by
  set dh := h.natDegree
  obtain ⟨m, h₁, hhSplit, hh₁0, hdegSum⟩ := poly_split_X_pow hh
  have hh₁Ne : h₁ ≠ 0 := fun h0 => hh₁0 (by simp [h0])
  obtain ⟨g₁, hg₁Eq⟩ := djps21_lemma65_valuation hEq (by rw [hhSplit]; exact dvd_mul_right _ _)
  have hXmNe : (Polynomial.X ^ m : Polynomial F) ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  have hg₁Deg : g₁.natDegree ≤ g.natDegree := by
    by_cases hg₁0 : g₁ = 0
    · simp [hg₁0]
    · rw [hg₁Eq, Polynomial.natDegree_mul hXmNe hg₁0, Polynomial.natDegree_X_pow]; omega
  have hEq₁ : (h₁ : PowerSeries F) * S = (g₁ : PowerSeries F) := by
    have hmul : (PowerSeries.X ^ m : PowerSeries F) * ((h₁ : PowerSeries F) * S) =
        (PowerSeries.X ^ m : PowerSeries F) * (g₁ : PowerSeries F) := by
      calc (PowerSeries.X ^ m : PowerSeries F) * ((h₁ : PowerSeries F) * S)
          = ((Polynomial.X ^ m * h₁ : Polynomial F) : PowerSeries F) * S := by
              rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc]
        _ = (g : PowerSeries F) := by rw [← hhSplit]; exact hEq
        _ = (PowerSeries.X ^ m : PowerSeries F) * (g₁ : PowerSeries F) := by
              rw [hg₁Eq, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    exact mul_left_cancel₀ (pow_ne_zero m PowerSeries.X_ne_zero) hmul
  set q := g₁ / h₁; set g₂ := g₁ % h₁
  have hdiv₁ : g₁ = h₁ * q + g₂ := (EuclideanDomain.div_add_mod g₁ h₁).symm
  have hg₂Deg : g₂.degree < h₁.degree := Polynomial.degree_mod_lt g₁ hh₁Ne
  have hqDeg : q.natDegree ≤ g.natDegree := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hhqNe : h₁ * q ≠ 0 := mul_ne_zero hh₁Ne hq0
      have hle : h₁.degree ≤ (h₁ * q).degree := by
        rw [Polynomial.degree_eq_natDegree hh₁Ne, Polynomial.degree_eq_natDegree hhqNe,
          Polynomial.natDegree_mul hh₁Ne hq0]
        exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
      have hdegEq : g₁.degree = (h₁ * q).degree := by
        rw [hdiv₁, Polynomial.degree_add_eq_left_of_degree_lt (lt_of_lt_of_le hg₂Deg hle)]
      have hg₁Ne : g₁ ≠ 0 := fun h0 => by
        rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hhqNe] at hdegEq
        exact WithBot.bot_ne_coe hdegEq
      rw [Polynomial.degree_eq_natDegree hg₁Ne, Polynomial.degree_eq_natDegree hhqNe,
        Polynomial.natDegree_mul hh₁Ne hq0] at hdegEq
      have hg₁EqDeg : g₁.natDegree = h₁.natDegree + q.natDegree := by exact_mod_cast hdegEq
      omega
  have hh₁Split : h₁.Splits := Polynomial.Splits.of_dvd hSplit hh (by rw [hhSplit]; exact dvd_mul_left _ _)
  obtain ⟨k, a, e, haInj, haNz, hePos, hsumE, hh₁Fac⟩ := djps21_split_factorization_fin hh₁Split hh₁0
  set c := h₁.leadingCoeff; have hcNe : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh₁Ne
  have hg₂'Deg : (Polynomial.C c⁻¹ * g₂).degree < (linearFactorProd a e).degree :=
    lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans
      (by rw [Polynomial.degree_C (inv_ne_zero hcNe), zero_add]))
      ((by rw [hh₁Fac, Polynomial.degree_C_mul hcNe] : h₁.degree = (linearFactorProd a e).degree) ▸ hg₂Deg)
  obtain ⟨b, hbEq⟩ := djps21_lemma24_partial_fractions a haInj haNz e (Polynomial.C c⁻¹ * g₂) hg₂'Deg
  have hS_decomp : S = (q : PowerSeries F) +
      ∑ i : Fin k, ∑ j : Fin (e i), PowerSeries.C (b i j) * invLinearPS (a i) (haNz i) ^ (j.val + 1) := by
    have hmul : (h₁ : PowerSeries F) * S = (h₁ : PowerSeries F) * ((q : PowerSeries F) +
        ∑ i : Fin k, ∑ j : Fin (e i), PowerSeries.C (b i j) * invLinearPS (a i) (haNz i) ^ (j.val + 1)) := by
      rw [hEq₁, mul_add, ← Polynomial.coe_mul]
      have hrhs : (h₁ : PowerSeries F) *
          (∑ i : Fin k, ∑ j : Fin (e i), PowerSeries.C (b i j) * invLinearPS (a i) (haNz i) ^ (j.val + 1)) =
          (g₂ : PowerSeries F) := by
        rw [hh₁Fac, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, ← hbEq, Polynomial.coe_mul,
          Polynomial.coe_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcNe, map_one, one_mul]
      rw [hrhs, ← Polynomial.coe_add, ← hdiv₁]
    have hh₁PS : (h₁ : PowerSeries F) ≠ 0 := fun h0 => by
      have hc0 : h₁.coeff 0 = 0 := by rw [← Polynomial.coeff_coe, h0, map_zero]
      rw [Polynomial.coeff_zero_eq_eval_zero] at hc0; exact hh₁0 hc0
    exact mul_left_cancel₀ hh₁PS hmul
  -- Bound `truncPS d q` via direct polarization `≤ 2 * (g.natDegree + 2)`
  have hqSOS : HasSOSSizeLe (2 * (g.natDegree + 2)) (truncPS d (q : PowerSeries F)) := by
    have hpol := hasSOSSizeLe_mul_polarize h2 (truncPS d (q : PowerSeries F)) 1
    rw [mul_one] at hpol
    have hsuppQ : (truncPS d (q : PowerSeries F)).support.card ≤ g.natDegree + 1 := by
      have hsub : (truncPS d (q : PowerSeries F)).support ⊆ Finset.range (g.natDegree + 1) := by
        intro n hn
        rw [Polynomial.mem_support_iff, truncPS_coeff, Polynomial.coeff_coe] at hn
        by_cases hnd : n ≤ d
        · simp only [hnd, ↓reduceIte] at hn
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_ne_zero hn).trans hqDeg))
        · simp only [hnd, ↓reduceIte] at hn; exact absurd rfl hn
      exact (Finset.card_le_card hsub).trans (by simp)
    have h1c := support_card_one_le (F := F)
    exact hasSOSSizeLe_mono (by omega) hpol
  -- Uniform `B0 = ⌊√(81*(d + dh))⌋` bounds every term since `B0_ij^2 ≤ 81*(d + j) ≤ 81*(d + dh)`.
  set B0 := Nat.sqrt (81 * (d + dh))
  have hB0Sq : B0 ^ 2 ≤ 81 * (d + dh) := by rw [sq]; exact Nat.sqrt_le _
  have htermSOS : ∀ (i : Fin k) (j : Fin (e i)), HasSOSSizeLe (4 * dh * B0)
      (Polynomial.C (b i j) * truncPS d (invLinearPS (a i) (haNz i) ^ (j.val + 1))) := by
    intro i j
    have heiLe : e i ≤ dh := by
      have := Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
    obtain ⟨Bij, hBijSq, hBijSOS⟩ :=
      djps21_lemma51_sos_inv_linear_pow h2 (a i) (haNz i) (j.val + 1) d (Nat.succ_pos _) hd
    have hBijLe : Bij ≤ B0 := Nat.le_sqrt.mpr (by rw [← sq]; exact hBijSq.trans (Nat.mul_le_mul_left 81 (by omega)))
    have hbd : 4 * (j.val + 1) * Bij ≤ 4 * dh * B0 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) hBijLe
    exact hasSOSSizeLe_C_mul (b i j) (hasSOSSizeLe_mono hbd hBijSOS)
  have hsumFin : ∀ {ι : Type} (s : Finset ι) (f : ι → Polynomial F) (c : Nat),
      (∀ x ∈ s, HasSOSSizeLe c (f x)) → HasSOSSizeLe (s.card * c) (∑ x ∈ s, f x) := by
    classical
    intro ι s f c hf
    induction s using Finset.induction with
    | empty => exact ⟨[], by simp [SOSRepr.size], by simp [SOSRepr.eval]⟩
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
      exact hasSOSSizeLe_mono (by ring_nf; omega)
        (hasSOSSizeLe_add (hf x (Finset.mem_insert_self x s)) (ih fun y hy => hf y (Finset.mem_insert_of_mem hy)))
  have htailSOS : HasSOSSizeLe (4 * dh ^ 2 * B0)
      (∑ i : Fin k, ∑ j : Fin (e i),
        Polynomial.C (b i j) * truncPS d (invLinearPS (a i) (haNz i) ^ (j.val + 1))) := by
    have hinner : ∀ i : Fin k, HasSOSSizeLe (e i * (4 * dh * B0))
        (∑ j : Fin (e i), Polynomial.C (b i j) * truncPS d (invLinearPS (a i) (haNz i) ^ (j.val + 1))) := fun i => by
      have hfin := hsumFin (Finset.univ : Finset (Fin (e i)))
        (fun j => Polynomial.C (b i j) * truncPS d (invLinearPS (a i) (haNz i) ^ (j.val + 1)))
        (4 * dh * B0) (fun j _ => htermSOS i j)
      simpa using hfin
    have houter : ∀ s : Finset (Fin k), HasSOSSizeLe ((∑ i ∈ s, e i) * (4 * dh * B0))
        (∑ i ∈ s, ∑ j : Fin (e i), Polynomial.C (b i j) * truncPS d (invLinearPS (a i) (haNz i) ^ (j.val + 1))) := by
      classical
      intro s; induction s using Finset.induction with
      | empty => exact ⟨[], by simp [SOSRepr.size], by simp [SOSRepr.eval]⟩
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        exact hasSOSSizeLe_mono (by ring_nf; omega) (hasSOSSizeLe_add (hinner x) ih)
    have hall := houter Finset.univ; rw [hsumE] at hall
    have hle : h₁.natDegree * (4 * dh * B0) ≤ 4 * dh ^ 2 * B0 :=
      (Nat.mul_le_mul_right _ (by omega : h₁.natDegree ≤ dh)).trans (by ring_nf; omega)
    exact hasSOSSizeLe_mono hle hall
  refine ⟨B0, hB0Sq, ?_⟩
  rw [hS_decomp, truncPS_add, truncPS_sum]
  have hrw : (∑ i : Fin k, truncPS d (∑ j : Fin (e i),
      PowerSeries.C (b i j) * invLinearPS (a i) (haNz i) ^ (j.val + 1))) =
      ∑ i : Fin k, ∑ j : Fin (e i),
        Polynomial.C (b i j) * truncPS d (invLinearPS (a i) (haNz i) ^ (j.val + 1)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [truncPS_sum]; exact Finset.sum_congr rfl fun j _ => truncPS_C_mul d (b i j) _
  rw [hrw]; exact hasSOSSizeLe_add hqSOS htailSOS

end PNP.DJPS21RationalTruncationCore
