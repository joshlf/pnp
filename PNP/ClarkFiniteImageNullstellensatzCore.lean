/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FiniteFieldEffectiveNullstellensatzCore
import PNP.GrigorievTseitinAlgebraicAtlas
import PNP.PolynomialCalculusDistinctPrimesAtlas
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Finite-Image Nullstellensatz, `[MY21-E1]` Repair, Waring–Lagrange Gap, & All-Field `Ω(m)` LB

This module formalizes Sections 3 and 4.5 (Proof Complexity / Algebraic Nullstellensatz) of
Moshkovitz & Yu (*Amer. Math. Monthly* **130**(8):719–727, 2023, `doi:10.1080/00029890.2023.2230810`;
full version `arXiv:2111.09305v3`, `doi:10.48550/arXiv.2111.09305`), including Pete L. Clark's
Sharp "Finite" Nullstellensatz, a constructive counterexample to the paper's `F ≤ 1` remark in
Case 1 along with its exact repaired degree bound, Waring–Lagrange `m = 1` optimality, and an
all-finite-field `Ω(m)` lower bound with zero black boxes:

1. **Subset Congruence, Finite-Image Predicates, & `[MY21-E1]` Erratum (`Section 1`):**
   - `ZeroSetOn`, `SingleZeroSetOn`, `FuncEqOn`, and `HasBoundedImageOn F X P B` (`|P(X)| ≤ B`).
   - Constructive counterexample `my21_e1_erratum_counterexample`: over `X = ℚ^1`, `m = 2, B = 1`,
     `P₁ = P₂ = 1`, `Q = x₀` (`d = 1`) satisfy `Z(P₁, P₂) = ∅ ⊆ Z(Q)`, yet every representation
     `Q ≡ R₁ P₁ + R₂ P₂` requires `max (deg R₁, deg R₂) ≥ 1 > 0 = m * d * (B - 1)`.
   - Clark's univariate building blocks: Lagrange inverse `invInterpPoly`, zero-nonvanishing
     indicator `clarkCharPoly Y`, and exact quotient `clarkDivX Y := (clarkCharPoly Y).divX`.
2. **Clark's Sharp Finite-Image Nullstellensatz & Qualitative Infinite-`X` Finitesatz (`Section 2`):**
   - Proves `my21_theorem2_clark_finite_image_nullstellensatz` with the repaired exact sharp bound
     `if m = 1 then d * B else max d (m * d * (B - 1))`, matching `m * d * (B - 1)` whenever
     `m ≥ 2` and `B ≥ 2` (`my21_theorem2_clark_m_ge_two_B_ge_two`).
   - Proves heterogeneous degree bounds and the qualitative infinite-domain Finitesatz
     (`clark_infinite_domain_finitesatz`, plus a concrete infinite-domain witness over `ℚ`).
3. **Waring–Lagrange `m = 1` Gap Tightness (`Section 3`):**
   - Proves the exact Lagrange coefficient identity `(waringR K B).coeff (2 * B - 1) =
     (-1)^(B + 1) / (B!)^2 ≠ 0` over any characteristic-zero field `K`, proving `2 * B - 1 ≤ deg R`
     (`my21_waring_lagrange_m1_gap`, `my21_waring_lagrange_m1_gap_rat`) for `P = x²`, `Q = x` on
     `X = {±1, ..., ±B}`, strictly exceeding `1 * 2 * (B - 1) = 2 * B - 2` and matching Theorem 2.
4. **All-Finite-Field `Ω(m)` Nullstellensatz Degree Lower Bound (`Section 4`):**
   - Constructive degree-preserving Boolean multilinearization `reduceBoolPoly` (`X_i^e ↦ X_i`) and
     variable-truncation compiler (`funcEq_withBool_to_algNS`) converting any `1 ≡_F ∑ R'_j P'_j`
     over `N ≥ n` variables into a genuine `AlgNSRefutation F axioms` with ZERO `|F|` penalty.
   - Branches cleanly on `(2 : F) ≠ 0` (`GrigorievTseitinAlgebraicAtlas.tseitin_explicit_expander_pillar`)
     and `(2 : F) = 0` (`(3 : F) ≠ 0` via `PolynomialCalculusDistinctPrimesAtlas` at `m = 3`) to
     prove `my21_all_finite_fields_omega_m_lb` across EVERY finite field `F` and EVERY `N ≥ n`.

## References

- Guy Moshkovitz and Jeffery Yu (2023), *Sharp Effective Finite-Field Nullstellensatz*,
  *Amer. Math. Monthly* **130**(8):719–727 (`doi:10.1080/00029890.2023.2230810`; full text
  `arXiv:2111.09305v3`, `doi:10.48550/arXiv.2111.09305`).
- Dima Grigoriev (1998), *Tseitin's tautologies and lower bounds for Nullstellensatz proofs*,
  *FOCS 1998*, 648–652.
- Samuel R. Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *Linear gaps
  between degrees for the polynomial calculus modulo distinct primes*, *J. Comput. Syst. Sci.*
  **62**(2):267–289 (`doi:10.1006/jcss.2000.1726`).
-/

set_option autoImplicit false

namespace PNP.ClarkFiniteImageNullstellensatzCore

open scoped BigOperators
open PNP.AlgebraicProofCore (polyDeg clausePoly AlgNSRefutation polyDeg_X_le polyDeg_sum_le
  polyDeg_clausePoly_le boolAssign eval_clausePoly)
open PNP.FiniteFieldEffectiveNullstellensatzCore (ZeroSet ZeroSetList FuncEq
  polyDeg_one_eq_zero polyDeg_C_eq_zero polyDeg_add_le polyDeg_sub_le polyDeg_mul_le
  polyDeg_pow_le polyDeg_prod_le reduceExp reduceExp_lt reduceExp_le
  mvPoly_eq_zero_of_degreeOf_lt_card)

open Classical in
attribute [local instance] Classical.propDecidable

/-! ## Section 1: Subset Congruence, Finite Images, `[MY21-E1]`, & Clark's Interpolants -/

section SubsetAndInterpolants

/-- Zero set of `P : Fin m → MvPolynomial (Fin n) F` restricted to `X : Set (Fin n → F)`. -/
def ZeroSetOn (F : Type) [CommRing F] {n m : Nat}
    (X : Set (Fin n → F)) (P : Fin m → MvPolynomial (Fin n) F) : Set (Fin n → F) :=
  {x ∈ X | ∀ i : Fin m, MvPolynomial.eval x (P i) = 0}

/-- Zero set of `Q : MvPolynomial (Fin n) F` restricted to `X : Set (Fin n → F)`. -/
def SingleZeroSetOn (F : Type) [CommRing F] {n : Nat}
    (X : Set (Fin n → F)) (Q : MvPolynomial (Fin n) F) : Set (Fin n → F) :=
  {x ∈ X | MvPolynomial.eval x Q = 0}

/-- Functional congruence `P ≡_X Q` on `X : Set (Fin n → F)`. -/
def FuncEqOn (F : Type) [CommRing F] {n : Nat}
    (X : Set (Fin n → F)) (P Q : MvPolynomial (Fin n) F) : Prop :=
  ∀ x ∈ X, MvPolynomial.eval x P = MvPolynomial.eval x Q

/-- Bounded-image predicate `|P(X)| ≤ B` witnessed by a containing `Finset F` of cardinality `≤ B`. -/
def HasBoundedImageOn (F : Type) [CommRing F] {n : Nat}
    (X : Set (Fin n → F)) (P : MvPolynomial (Fin n) F) (B : Nat) : Prop :=
  ∃ S : Finset F, S.card ≤ B ∧ ∀ x ∈ X, MvPolynomial.eval x P ∈ S

/-- Any `Set.Finite` image `P '' X` yields `HasBoundedImageOn` with bound `|S|`. -/
theorem hasBoundedImageOn_of_finite {F : Type} [CommRing F] {n : Nat}
    {X : Set (Fin n → F)} {P : MvPolynomial (Fin n) F}
    (hfin : ((fun x => MvPolynomial.eval x P) '' X).Finite) :
    ∃ B : Nat, HasBoundedImageOn F X P B := by
  refine ⟨hfin.toFinset.card, hfin.toFinset, le_rfl, fun x hx => ?_⟩
  exact hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩

/-- Extract the exact finite image `Y ⊆ S` (`y ∈ Y ↔ ∃ x ∈ X, eval x P = y`) from
`HasBoundedImageOn F X P B`. -/
theorem exact_image_finset_of_bounded {F : Type} [Field F] {n B : Nat}
    {X : Set (Fin n → F)} {P : MvPolynomial (Fin n) F} (hB : HasBoundedImageOn F X P B) :
    ∃ Y : Finset F, Y.card ≤ B ∧ ∀ y : F, y ∈ Y ↔ ∃ x ∈ X, MvPolynomial.eval x P = y := by
  obtain ⟨S, hScard, hSmem⟩ := hB
  let Y := S.filter fun y => ∃ x ∈ X, MvPolynomial.eval x P = y
  refine ⟨Y, le_trans (Finset.card_filter_le _ _) hScard, fun y => ?_⟩
  simp only [Y, Finset.mem_filter]
  constructor
  · exact fun ⟨_, hex⟩ => hex
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hSmem x hx, x, hx, rfl⟩

/-- **`[MY21-E1]` Formal Erratum Counterexample:**
Over `X = ℚ^1`, `m = 2`, `B = 1`, `d = 1`: `P₁ = P₂ = 1`, `Q = x₀` satisfy `|P_i(X)| = 1 ≤ B` and
`Z(P₁, P₂) ∩ X = ∅ ⊆ Z(Q) ∩ X`, yet every `R₁, R₂ ∈ ℚ[x₀]` with `Q ≡_X R₁ P₁ + R₂ P₂` requires
`max (deg R₁, deg R₂) ≥ 1 > 0 = m * d * (B - 1)`. This refutes the uncalibrated `F ≤ 1` remark in
the `m ≥ 2` Case 1 proof of MY '21 Theorem 2 (`deg(R_i) = 0` does not suffice when `deg Q = 1`),
necessitating the repaired sharp bound `if m = 1 then d * B else max d (m * d * (B - 1))`. -/
theorem my21_e1_erratum_counterexample :
    let P : Fin 2 → MvPolynomial (Fin 1) ℚ := fun _ => 1
    let Q : MvPolynomial (Fin 1) ℚ := MvPolynomial.X (0 : Fin 1)
    let X : Set (Fin 1 → ℚ) := Set.univ
    (∀ i : Fin 2, polyDeg (P i) ≤ 1) ∧
    polyDeg Q ≤ 1 ∧
    (∀ i : Fin 2, HasBoundedImageOn ℚ X (P i) 1) ∧
    ZeroSetOn ℚ X P ⊆ SingleZeroSetOn ℚ X Q ∧
    ∀ R : Fin 2 → MvPolynomial (Fin 1) ℚ,
      FuncEqOn ℚ X Q (∑ i : Fin 2, R i * P i) →
      ∃ i : Fin 2, 2 * 1 * (1 - 1) < polyDeg (R i) := by
  intro P Q X
  refine ⟨fun _ => by rw [polyDeg_one_eq_zero]; omega,
    polyDeg_X_le 0,
    fun _ => ⟨{1}, by decide, fun _ _ => by simp [P]⟩,
    fun x hx => False.elim (by simpa [P, ZeroSetOn] using hx.2 0),
    fun R hfunc => ?_⟩
  by_contra hle
  push Not at hle
  have hdeg0 : ∀ i : Fin 2, polyDeg (R i) = 0 := fun i => Nat.eq_zero_of_le_zero (hle i)
  have hc₀ : R 0 = MvPolynomial.C ((R 0).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hdeg0 0)
  have hc₁ : R 1 = MvPolynomial.C ((R 1).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hdeg0 1)
  have h0 := hfunc (fun _ => (0 : ℚ)) (Set.mem_univ _)
  have h1 := hfunc (fun _ => (1 : ℚ)) (Set.mem_univ _)
  conv_lhs at h0 => simp only [Q, MvPolynomial.eval_X]
  conv_rhs at h0 => rw [Fin.sum_univ_two, hc₀, hc₁]
  conv_lhs at h1 => simp only [Q, MvPolynomial.eval_X]
  conv_rhs at h1 => rw [Fin.sum_univ_two, hc₀, hc₁]
  simp only [P, mul_one, map_add, MvPolynomial.eval_C] at h0 h1
  linarith

/-- Total degree of `Polynomial.aeval P f` is at most `f.natDegree * polyDeg P`. -/
theorem polyDeg_poly_aeval_le {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (f : Polynomial R) :
    polyDeg (Polynomial.aeval P f) ≤ f.natDegree * polyDeg P := by
  nth_rw 1 [Polynomial.as_sum_range_C_mul_X_pow f]
  rw [map_sum]
  refine le_trans (polyDeg_sum_le _ _) (Finset.sup_le fun k hk => ?_)
  rw [Finset.mem_range] at hk
  simp only [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X]
  refine le_trans (polyDeg_mul_le _ _) ?_
  rw [polyDeg_C_eq_zero, zero_add]
  refine le_trans (polyDeg_pow_le P k) ?_
  exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp hk)

/-- Case 1 univariate Lagrange inverse polynomial `I_Y` interpolating `y ↦ y⁻¹` on `Y : Finset F`. -/
noncomputable def invInterpPoly {F : Type} [Field F] [DecidableEq F] (Y : Finset F) : Polynomial F :=
  Lagrange.interpolate Y id (fun y => y⁻¹)

/-- When `0 ∉ Y`, `(invInterpPoly Y).eval y * y = 1` for all `y ∈ Y` and
`(invInterpPoly Y).natDegree ≤ Y.card - 1`. -/
theorem invInterpPoly_props {F : Type} [Field F] [DecidableEq F] (Y : Finset F) (h0 : (0 : F) ∉ Y) :
    (∀ y ∈ Y, (invInterpPoly Y).eval y * y = 1) ∧
    (invInterpPoly Y).natDegree ≤ Y.card - 1 := by
  refine ⟨fun y hy => ?_, ?_⟩
  · dsimp only [invInterpPoly]
    have hev := Lagrange.eval_interpolate_at_node (r := fun z : F => z⁻¹)
      (Function.injective_id.injOn) hy
    change (Lagrange.interpolate Y id (fun z : F => z⁻¹)).eval y = y⁻¹ at hev
    rw [hev]
    have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy)
    exact inv_mul_cancel₀ hy0
  · dsimp only [invInterpPoly]
    have hdeg := Lagrange.degree_interpolate_le (fun z : F => z⁻¹)
      (Function.injective_id.injOn : Set.InjOn id (Y : Set F))
    rcases eq_or_ne (Lagrange.interpolate Y id (fun z : F => z⁻¹)) 0 with hzero | hne
    · rw [hzero, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · rw [Polynomial.degree_eq_natDegree hne, Nat.cast_le] at hdeg
      exact hdeg

/-- Clark's univariate zero-nonvanishing indicator polynomial:
`C_Y(x) := 1 - ∏ y ∈ Y.erase 0, C (y⁻¹) * (C y - X)`. -/
noncomputable def clarkCharPoly {F : Type} [Field F] [DecidableEq F] (Y : Finset F) : Polynomial F :=
  1 - ∏ y ∈ Y.erase 0, Polynomial.C y⁻¹ * (Polynomial.C y - Polynomial.X)

/-- Clark's univariate quotient polynomial `clarkDivX Y := (clarkCharPoly Y).divX`. -/
noncomputable def clarkDivX {F : Type} [Field F] [DecidableEq F] (Y : Finset F) : Polynomial F :=
  (clarkCharPoly Y).divX

/-- Properties of `clarkCharPoly Y` and `clarkDivX Y`: `C_Y(0) = 0`, `C_Y(y) = [y ≠ 0]` for
`y ∈ Y`, `X * clarkDivX Y = C_Y`, `(clarkCharPoly Y).natDegree ≤ (Y.erase 0).card`, and
`(clarkDivX Y).natDegree ≤ (Y.erase 0).card - 1`. -/
theorem clarkCharPoly_and_divX_props {F : Type} [Field F] [DecidableEq F] (Y : Finset F) :
    (clarkCharPoly Y).eval 0 = 0 ∧
    (∀ y ∈ Y, (clarkCharPoly Y).eval y = if y = 0 then 0 else 1) ∧
    Polynomial.X * clarkDivX Y = clarkCharPoly Y ∧
    (clarkCharPoly Y).natDegree ≤ (Y.erase 0).card ∧
    (clarkDivX Y).natDegree ≤ (Y.erase 0).card - 1 := by
  have hev0 : (clarkCharPoly Y).eval 0 = 0 := by
    dsimp only [clarkCharPoly]
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_prod]
    have hprod1 : (∏ y ∈ Y.erase 0, (Polynomial.C y⁻¹ * (Polynomial.C y - Polynomial.X)).eval 0) =
        1 := by
      refine Finset.prod_eq_one fun y hy => ?_
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      simp [inv_mul_cancel₀ hy0]
    rw [hprod1, sub_self]
  have hevy : ∀ y ∈ Y, (clarkCharPoly Y).eval y = if y = 0 then 0 else 1 := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0; simp [hev0]
    · simp only [hy0, ↓reduceIte, clarkCharPoly, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_prod]
      have hy_mem : y ∈ Y.erase 0 := Finset.mem_erase.mpr ⟨hy0, hy⟩
      have hprod0 : (∏ z ∈ Y.erase 0,
          (Polynomial.C z⁻¹ * (Polynomial.C z - Polynomial.X)).eval y) = 0 := by
        refine Finset.prod_eq_zero hy_mem ?_
        simp
      rw [hprod0, sub_zero]
  have hdiv : Polynomial.X * clarkDivX Y = clarkCharPoly Y := by
    have hcoeff0 : (clarkCharPoly Y).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hev0]
    dsimp only [clarkDivX]
    simpa [hcoeff0] using Polynomial.X_mul_divX_add (clarkCharPoly Y)
  have hdegC : (clarkCharPoly Y).natDegree ≤ (Y.erase 0).card := by
    dsimp only [clarkCharPoly]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc (∑ y ∈ Y.erase 0, (Polynomial.C y⁻¹ * (Polynomial.C y - Polynomial.X)).natDegree)
        ≤ ∑ _y ∈ Y.erase 0, 1 := by
          refine Finset.sum_le_sum fun y _ => ?_
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, zero_add]
          exact le_trans (Polynomial.natDegree_sub_le _ _)
            (max_le (by simp) Polynomial.natDegree_X_le)
      _ = (Y.erase 0).card := by simp
  have hdegD : (clarkDivX Y).natDegree ≤ (Y.erase 0).card - 1 := by
    dsimp only [clarkDivX]
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
    exact Nat.sub_le_sub_right hdegC 1
  exact ⟨hev0, hevy, hdiv, hdegC, hdegD⟩

end SubsetAndInterpolants

/-! ## Section 2: MY '21 Theorem 2 (Clark Finite-Image Nullstellensatz) & Finitesatz -/

section TheoremTwoClark

/-- Clark Case 2 multiplier `I_i := clarkDivX(Y_i)(P_i) * ∏_{j > i} (1 - C_{Y_j}(P_j))`. -/
noncomputable def clarkIndicatorTerm {F : Type} [Field F] [DecidableEq F] {n m : Nat}
    (P : Fin m → MvPolynomial (Fin n) F) (Y : Fin m → Finset F) (i : Fin m) :
    MvPolynomial (Fin n) F :=
  Polynomial.aeval (P i) (clarkDivX (Y i)) *
    ∏ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
      (1 - Polynomial.aeval (P j) (clarkCharPoly (Y j)))

/-- Clark non-membership indicator polynomial `∑_{i < m} I_i * P_i`. -/
noncomputable def clarkIndicatorPoly {F : Type} [Field F] [DecidableEq F] {n m : Nat}
    (P : Fin m → MvPolynomial (Fin n) F) (Y : Fin m → Finset F) : MvPolynomial (Fin n) F :=
  ∑ i : Fin m, clarkIndicatorTerm P Y i * P i

/-- Formal telescoping identity (MY '21 Eq. (5)) in `MvPolynomial (Fin n) F`:
`∑_{i < m} I_i P_i = 1 - ∏_{j < m} (1 - C_{Y_j}(P_j))`. -/
theorem clarkIndicatorPoly_eq_one_sub_prod {F : Type} [Field F] [DecidableEq F] {n m : Nat}
    (P : Fin m → MvPolynomial (Fin n) F) (Y : Fin m → Finset F) :
    clarkIndicatorPoly P Y =
      1 - ∏ j : Fin m, (1 - Polynomial.aeval (P j) (clarkCharPoly (Y j))) := by
  have hmul : ∀ i : Fin m,
      Polynomial.aeval (P i) (clarkDivX (Y i)) * P i =
        Polynomial.aeval (P i) (clarkCharPoly (Y i)) := by
    intro i
    have hd := (clarkCharPoly_and_divX_props (Y i)).2.2.1
    calc Polynomial.aeval (P i) (clarkDivX (Y i)) * P i
        = Polynomial.aeval (P i) Polynomial.X * Polynomial.aeval (P i) (clarkDivX (Y i)) := by
          simp only [Polynomial.aeval_X]; rw [mul_comm]
      _ = Polynomial.aeval (P i) (Polynomial.X * clarkDivX (Y i)) := by rw [← map_mul]
      _ = Polynomial.aeval (P i) (clarkCharPoly (Y i)) := by rw [hd]
  have hgen : ∀ (k : Nat) (A : Fin k → MvPolynomial (Fin n) F),
      (∑ i : Fin k, A i *
        ∏ j ∈ Finset.univ.filter (fun j : Fin k => i.val < j.val), (1 - A j)) =
      1 - ∏ j : Fin k, (1 - A j) := by
    intro k
    induction k with
    | zero => intro A; simp
    | @succ k ih =>
        intro A
        rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
        have hfilt0 : (Finset.univ.filter (fun j : Fin (k + 1) => (0 : Fin (k + 1)).val < j.val)) =
            Finset.univ.image Fin.succ := by
          ext j
          simp only [Finset.mem_univ, true_and, Fin.val_zero, Finset.mem_image]
          cases j using Fin.cases with
          | zero => simp
          | succ r => simp [Fin.succ_pos]
        rw [hfilt0, Finset.prod_image (fun _ _ _ _ h => Fin.succ_inj.mp h)]
        have htail : (∑ i : Fin k, A i.succ *
            ∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i.succ.val < j.val), (1 - A j)) =
            ∑ i : Fin k, A i.succ *
              ∏ j ∈ Finset.univ.filter (fun j : Fin k => i.val < j.val), (1 - A j.succ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          have hfi : (Finset.univ.filter (fun j : Fin (k + 1) => i.succ.val < j.val)) =
              (Finset.univ.filter (fun j : Fin k => i.val < j.val)).image Fin.succ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            cases j using Fin.cases with
            | zero => simp [Fin.val_succ]
            | succ r =>
                constructor
                · intro hr; exact ⟨r, by simpa [Fin.val_succ] using hr, rfl⟩
                · rintro ⟨r', hr', heq⟩
                  have : r = r' := Fin.succ_inj.mp heq.symm
                  subst this; simpa [Fin.val_succ] using hr'
          rw [hfi, Finset.prod_image (fun _ _ _ _ h => Fin.succ_inj.mp h)]
        rw [htail, ih (fun i => A i.succ)]
        ring
  calc
    clarkIndicatorPoly P Y =
        ∑ i : Fin m, (Polynomial.aeval (P i) (clarkDivX (Y i)) * P i) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
            (1 - Polynomial.aeval (P j) (clarkCharPoly (Y j))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [clarkIndicatorTerm]
      ring
    _ = ∑ i : Fin m, Polynomial.aeval (P i) (clarkCharPoly (Y i)) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
            (1 - Polynomial.aeval (P j) (clarkCharPoly (Y j))) := by
      refine Finset.sum_congr rfl fun i _ => by rw [hmul i]
    _ = 1 - ∏ j : Fin m, (1 - Polynomial.aeval (P j) (clarkCharPoly (Y j))) :=
      hgen m (fun j => Polynomial.aeval (P j) (clarkCharPoly (Y j)))

private theorem eval_poly_aeval {F : Type} [CommRing F] {n : Nat}
    (P : MvPolynomial (Fin n) F) (f : Polynomial F) (x : Fin n → F) :
    MvPolynomial.eval x (Polynomial.aeval P f) = f.eval (MvPolynomial.eval x P) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp

/-- Heterogeneous Case-2 degree bound for `clarkIndicatorTerm P Y i`:
`polyDeg (I_i) ≤ (|Y_i \ {0}| - 1) * polyDeg (P i) + ∑_{j > i} |Y_j \ {0}| * polyDeg (P j)`. -/
theorem polyDeg_clarkIndicatorTerm_le {F : Type} [Field F] [DecidableEq F] {n m : Nat}
    (P : Fin m → MvPolynomial (Fin n) F) (Y : Fin m → Finset F) (i : Fin m) :
    polyDeg (clarkIndicatorTerm P Y i) ≤
      ((Y i).erase 0).card.pred * polyDeg (P i) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
          ((Y j).erase 0).card * polyDeg (P j) := by
  dsimp only [clarkIndicatorTerm]
  refine le_trans (polyDeg_mul_le _ _) (Nat.add_le_add ?_ ?_)
  · refine le_trans (polyDeg_poly_aeval_le (P i) (clarkDivX (Y i))) ?_
    exact Nat.mul_le_mul_right _ (clarkCharPoly_and_divX_props (Y i)).2.2.2.2
  · refine le_trans (polyDeg_prod_le _ _) (Finset.sum_le_sum fun j _ => ?_)
    refine le_trans (polyDeg_sub_le _ _) (max_le (by simp [polyDeg_one_eq_zero]) ?_)
    refine le_trans (polyDeg_poly_aeval_le (P j) (clarkCharPoly (Y j))) ?_
    exact Nat.mul_le_mul_right _ (clarkCharPoly_and_divX_props (Y j)).2.2.2.1

/-- **MY '21 Theorem 2 (Pete L. Clark Sharp Finite-Image Nullstellensatz, `[MY21-E1]` Repaired):**
For any field `F`, ANY subset `X ⊆ F^n`, and `P₁, ..., P_m, Q ∈ F_{≤ d}[x₁, ..., x_n]` with
`|P_i(X)| ≤ B` (`HasBoundedImageOn F X (P i) B`) and `Z(P) ∩ X ⊆ Z(Q) ∩ X`, there exist
`R₁, ..., R_m ∈ F[x]` with `Q ≡_X ∑ i, R_i P_i` and
`deg(R_i) ≤ if m = 1 then d * B else max d (m * d * (B - 1))`. -/
theorem my21_theorem2_clark_finite_image_nullstellensatz (F : Type) [Field F]
    {n m d B : Nat} (X : Set (Fin n → F))
    (P : Fin m → MvPolynomial (Fin n) F) (Q : MvPolynomial (Fin n) F)
    (hP : ∀ i : Fin m, polyDeg (P i) ≤ d) (hQ : polyDeg Q ≤ d)
    (hB : ∀ i : Fin m, HasBoundedImageOn F X (P i) B)
    (hzero : ZeroSetOn F X P ⊆ SingleZeroSetOn F X Q) :
    ∃ R : Fin m → MvPolynomial (Fin n) F,
      FuncEqOn F X Q (∑ i : Fin m, R i * P i) ∧
      ∀ i : Fin m, polyDeg (R i) ≤ if m = 1 then d * B else max d (m * d * (B - 1)) := by
  by_cases hXempty : X = ∅
  · subst hXempty
    exact ⟨fun _ => 0, fun x hx => False.elim hx, fun _ => by simp [polyDeg]⟩
  have hXne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr hXempty
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨Fin.elim0, fun x hx => ?_, fun i => Fin.elim0 i⟩
    have hxz : x ∈ ZeroSetOn F X P := ⟨hx, fun i => Fin.elim0 i⟩
    have hxQ : MvPolynomial.eval x Q = 0 := (hzero hxz).2
    simp [hxQ]
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  choose Y hYcard hYiff using fun i : Fin m => exact_image_finset_of_bounded (hB i)
  have hB1 : 1 ≤ B := by
    obtain ⟨x₀, hx₀⟩ := hXne
    have hm_mem : MvPolynomial.eval x₀ (P ⟨0, hm1⟩) ∈ Y ⟨0, hm1⟩ :=
      (hYiff ⟨0, hm1⟩ _).mpr ⟨x₀, hx₀, rfl⟩
    have hpos : 0 < (Y ⟨0, hm1⟩).card := Finset.card_pos.mpr ⟨_, hm_mem⟩
    exact le_trans hpos (hYcard ⟨0, hm1⟩)
  by_cases hcase1 : ∃ i₀ : Fin m, (0 : F) ∉ Y i₀
  · obtain ⟨i₀, hi₀⟩ := hcase1
    let R : Fin m → MvPolynomial (Fin n) F := fun i =>
      if i = i₀ then Q * Polynomial.aeval (P i₀) (invInterpPoly (Y i₀)) else 0
    refine ⟨R, fun x hx => ?_, fun i => ?_⟩
    · have hsum : MvPolynomial.eval x (∑ i : Fin m, R i * P i) =
          MvPolynomial.eval x (R i₀ * P i₀) := by
        rw [map_sum, Finset.sum_eq_single i₀]
        · intro j _ hji₀
          simp [R, hji₀]
        · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
      rw [hsum]
      simp only [R, ↓reduceIte, mul_assoc, map_mul]
      rw [eval_poly_aeval]
      have hy_mem : MvPolynomial.eval x (P i₀) ∈ Y i₀ := (hYiff i₀ _).mpr ⟨x, hx, rfl⟩
      rw [(invInterpPoly_props (Y i₀) hi₀).1 _ hy_mem, mul_one]
    · by_cases hi : i = i₀
      · subst hi
        simp only [R, ↓reduceIte]
        have hdeg_inv := (invInterpPoly_props (Y i) hi₀).2
        have hle_prod : polyDeg (Q * Polynomial.aeval (P i) (invInterpPoly (Y i))) ≤ d * B := by
          refine le_trans (polyDeg_mul_le _ _) ?_
          have h1 : polyDeg (Polynomial.aeval (P i) (invInterpPoly (Y i))) ≤ (B - 1) * d :=
            le_trans (polyDeg_poly_aeval_le _ _)
              (Nat.mul_le_mul (le_trans hdeg_inv (Nat.sub_le_sub_right (hYcard i) 1)) (hP i))
          calc polyDeg Q + polyDeg (Polynomial.aeval (P i) (invInterpPoly (Y i)))
              ≤ d + (B - 1) * d := Nat.add_le_add hQ h1
            _ = 1 * d + (B - 1) * d := by ring
            _ = (1 + (B - 1)) * d := by ring
            _ = B * d := by congr 1; omega
            _ = d * B := Nat.mul_comm _ _
        split_ifs with hm_eq1
        · exact hle_prod
        · have hm2 : 2 ≤ m := by omega
          by_cases hB_eq1 : B = 1
          · subst hB_eq1
            rw [mul_one] at hle_prod
            exact le_trans hle_prod (le_max_left _ _)
          · have hB2 : 2 ≤ B := by omega
            have hcmp : d * B ≤ m * d * (B - 1) := by
              have h2B : B ≤ 2 * (B - 1) := by omega
              calc d * B ≤ d * (2 * (B - 1)) := Nat.mul_le_mul_left d h2B
                _ = 2 * d * (B - 1) := by ring
                _ ≤ m * d * (B - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right d hm2)
            exact le_trans hle_prod (le_trans hcmp (le_max_right _ _))
      · simp [R, hi, polyDeg]
  · push Not at hcase1
    let R : Fin m → MvPolynomial (Fin n) F := fun i => Q * clarkIndicatorTerm P Y i
    refine ⟨R, fun x hx => ?_, fun i => ?_⟩
    · have hsum : MvPolynomial.eval x (∑ i : Fin m, R i * P i) =
          MvPolynomial.eval x Q * MvPolynomial.eval x (clarkIndicatorPoly P Y) := by
        dsimp only [R, clarkIndicatorPoly]
        rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp only [map_mul, mul_assoc]
      rw [hsum, clarkIndicatorPoly_eq_one_sub_prod, map_sub, map_one, map_prod]
      have hprod_eval : (∏ j : Fin m, MvPolynomial.eval x
            (1 - Polynomial.aeval (P j) (clarkCharPoly (Y j)))) =
          if ∀ j : Fin m, MvPolynomial.eval x (P j) = 0 then 1 else 0 := by
        by_cases hxz : ∀ j : Fin m, MvPolynomial.eval x (P j) = 0
        · split_ifs
          refine Finset.prod_eq_one fun j _ => ?_
          rw [map_sub, map_one, eval_poly_aeval, hxz j, (clarkCharPoly_and_divX_props (Y j)).1,
            sub_zero]
        · split_ifs
          push Not at hxz
          obtain ⟨j0, hj0⟩ := hxz
          refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
          rw [map_sub, map_one, eval_poly_aeval]
          have hy0 : MvPolynomial.eval x (P j0) ∈ Y j0 := (hYiff j0 _).mpr ⟨x, hx, rfl⟩
          rw [(clarkCharPoly_and_divX_props (Y j0)).2.1 _ hy0]
          simp only [hj0, ↓reduceIte, sub_self]
      rw [hprod_eval]
      by_cases hxz : ∀ j : Fin m, MvPolynomial.eval x (P j) = 0
      · have hxQ : MvPolynomial.eval x Q = 0 := (hzero ⟨hx, hxz⟩).2
        simp [hxz, hxQ]
      · simp [hxz]
    · have hdeg_erase : ∀ j : Fin m, ((Y j).erase 0).card ≤ B - 1 := fun j => by
        have hmem0 : (0 : F) ∈ Y j := hcase1 j
        rw [Finset.card_erase_of_mem hmem0]
        exact Nat.sub_le_sub_right (hYcard j) 1
      have hcard_lt : (Finset.univ.filter (fun j : Fin m => i.val < j.val)).card ≤ m - 1 := by
        have hsub : Finset.univ.filter (fun j : Fin m => i.val < j.val) ⊆ Finset.univ.erase i := by
          intro j hj
          rw [Finset.mem_filter] at hj
          exact Finset.mem_erase.mpr
            ⟨fun heq => by subst heq; exact Nat.lt_irrefl _ hj.2, Finset.mem_univ _⟩
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hc
      have hterm_le : polyDeg (clarkIndicatorTerm P Y i) ≤ m * d * (B - 1) - d := by
        have h1 := polyDeg_clarkIndicatorTerm_le P Y i
        have h2 : ((Y i).erase 0).card.pred * polyDeg (P i) ≤ (B - 2) * d :=
          Nat.mul_le_mul (by have := hdeg_erase i; simp only [Nat.pred_eq_sub_one]; omega) (hP i)
        have h3 : (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
              ((Y j).erase 0).card * polyDeg (P j)) ≤ (m - 1) * ((B - 1) * d) := by
          calc (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
                ((Y j).erase 0).card * polyDeg (P j))
              ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val), (B - 1) * d :=
                Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hdeg_erase j) (hP j)
            _ = (Finset.univ.filter (fun j : Fin m => i.val < j.val)).card * ((B - 1) * d) := by
                simp
            _ ≤ (m - 1) * ((B - 1) * d) := Nat.mul_le_mul_right _ hcard_lt
        by_cases hB2 : 2 ≤ B
        · have hmd : m * d * (B - 1) = ((m - 1) + 1) * (d * (B - 1)) := by
            have hms : m = (m - 1) + 1 := by omega
            nth_rw 1 [hms]; ring
          have hq1 : d * (B - 1) = (B - 2) * d + d := by
            have hbs : B - 1 = (B - 2) + 1 := by omega
            rw [hbs]; ring
          have hcomb : (B - 2) * d + (m - 1) * ((B - 1) * d) = m * d * (B - 1) - d := by
            rw [hmd, add_mul, one_mul, Nat.add_sub_assoc (by rw [hq1]; exact Nat.le_add_left d _),
              hq1, Nat.add_sub_cancel]
            have hc : (B - 1) * d = d * (B - 1) := mul_comm _ _
            rw [hc, hq1, add_comm]
          exact le_trans h1 (le_trans (Nat.add_le_add h2 h3) hcomb.le)
        · have hB_eq1 : B = 1 := by omega
          subst hB_eq1
          have hcard0 : ∀ j : Fin m, ((Y j).erase 0).card = 0 := fun j => by
            have := hdeg_erase j; omega
          have hpred0 : ((Y i).erase 0).card.pred = 0 := by rw [hcard0 i]; rfl
          have hsum0 : (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
              ((Y j).erase 0).card * polyDeg (P j)) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [hcard0 j]
          rw [hpred0, zero_mul, hsum0, add_zero] at h1
          simpa using h1
      have hR_le : polyDeg (R i) ≤ max d (m * d * (B - 1)) := by
        refine le_trans (polyDeg_mul_le Q _) ?_
        by_cases hle_d : d ≤ m * d * (B - 1)
        · exact le_trans (by omega) (le_max_right _ _)
        · have hB_eq1 : B = 1 := by
            by_contra hne
            have hB2 : 2 ≤ B := by omega
            have : d ≤ m * d * (B - 1) := by
              calc d = 1 * d * 1 := by ring
                _ ≤ m * d * (B - 1) := Nat.mul_le_mul (Nat.mul_le_mul_right d hm1) (by omega)
            exact hle_d this
          subst hB_eq1
          simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_sub] at hterm_le
          omega
      split_ifs with hm_eq1
      · subst hm_eq1
        have hle1 : max d (1 * d * (B - 1)) ≤ d * B := by
          refine max_le (Nat.le_mul_of_pos_right d hB1) ?_
          rw [one_mul]
          exact Nat.mul_le_mul_left d (Nat.sub_le B 1)
        exact le_trans hR_le hle1
      · exact hR_le

/-- Whenever `m ≥ 2` and `B ≥ 2`, the repaired Clark bound coincides with `m * d * (B - 1)`. -/
theorem my21_theorem2_clark_m_ge_two_B_ge_two (F : Type) [Field F]
    {n m d B : Nat} (hm : 2 ≤ m) (hB_ge : 2 ≤ B) (X : Set (Fin n → F))
    (P : Fin m → MvPolynomial (Fin n) F) (Q : MvPolynomial (Fin n) F)
    (hP : ∀ i : Fin m, polyDeg (P i) ≤ d) (hQ : polyDeg Q ≤ d)
    (hB : ∀ i : Fin m, HasBoundedImageOn F X (P i) B)
    (hzero : ZeroSetOn F X P ⊆ SingleZeroSetOn F X Q) :
    ∃ R : Fin m → MvPolynomial (Fin n) F,
      FuncEqOn F X Q (∑ i : Fin m, R i * P i) ∧
      ∀ i : Fin m, polyDeg (R i) ≤ m * d * (B - 1) := by
  obtain ⟨R, hfunc, hdeg⟩ :=
    my21_theorem2_clark_finite_image_nullstellensatz F X P Q hP hQ hB hzero
  refine ⟨R, hfunc, fun i => ?_⟩
  have hm_ne : m ≠ 1 := by omega
  have hi := hdeg i
  simp only [hm_ne, ↓reduceIte] at hi
  have hle : d ≤ m * d * (B - 1) := by
    calc d = 1 * d * 1 := by ring
      _ ≤ m * d * (B - 1) := Nat.mul_le_mul (Nat.mul_le_mul_right d (by omega)) (by omega)
  rwa [max_eq_right hle] at hi

/-- **Clark Qualitative Infinite-Domain Finitesatz (Radical-Free Ideal Membership on Infinite `X`):**
For ANY field `F` and ANY subset `X ⊆ F^n` (possibly infinite!) such that every `P_i(X)` is finite,
`Z(P₁, ..., P_m) ∩ X ⊆ Z(Q) ∩ X` holds if and only if `Q ≡_X ∑ i, R_i P_i` (no radical). -/
theorem clark_infinite_domain_finitesatz (F : Type) [Field F]
    {n m : Nat} (X : Set (Fin n → F))
    (P : Fin m → MvPolynomial (Fin n) F) (Q : MvPolynomial (Fin n) F)
    (hfin : ∀ i : Fin m, ((fun x => MvPolynomial.eval x (P i)) '' X).Finite) :
    ZeroSetOn F X P ⊆ SingleZeroSetOn F X Q ↔
      ∃ R : Fin m → MvPolynomial (Fin n) F, FuncEqOn F X Q (∑ i : Fin m, R i * P i) := by
  constructor
  · intro hzero
    choose B hB using fun i : Fin m => hasBoundedImageOn_of_finite (hfin i)
    let Bmax := max ((Finset.univ : Finset (Fin m)).sup B) 1
    have hBmax : ∀ i : Fin m, HasBoundedImageOn F X (P i) Bmax := fun i => by
      obtain ⟨S, hSc, hSm⟩ := hB i
      exact ⟨S, le_trans hSc (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _)), hSm⟩
    let dmax := max (polyDeg Q) ((Finset.univ : Finset (Fin m)).sup fun i => polyDeg (P i))
    have hPd : ∀ i : Fin m, polyDeg (P i) ≤ dmax := fun i =>
      le_trans (Finset.le_sup (f := fun i => polyDeg (P i)) (Finset.mem_univ i)) (le_max_right _ _)
    obtain ⟨R, hfunc, _⟩ := my21_theorem2_clark_finite_image_nullstellensatz F X P Q hPd
      (le_max_left _ _) hBmax hzero
    exact ⟨R, hfunc⟩
  · rintro ⟨R, hfunc⟩ x ⟨hx, hxP⟩
    refine ⟨hx, ?_⟩
    rw [hfunc x hx, map_sum]
    exact Finset.sum_eq_zero fun i _ => by simp [hxP i]

/-- Concrete infinite-domain witness over `ℚ`: `X = Set.univ : Set (Fin 1 → ℚ)` is infinite,
yet `P = ![1]` has finite image `|P(X)| = 1` and satisfies Clark's Finitesatz directly. -/
theorem clark_infinite_domain_finite_image_witness :
    Set.Infinite (Set.univ : Set (Fin 1 → ℚ)) ∧
    HasBoundedImageOn ℚ (Set.univ : Set (Fin 1 → ℚ)) (1 : MvPolynomial (Fin 1) ℚ) 1 ∧
    ∀ Q : MvPolynomial (Fin 1) ℚ,
      ZeroSetOn ℚ Set.univ ![1] ⊆ SingleZeroSetOn ℚ Set.univ Q →
      ∃ R : Fin 1 → MvPolynomial (Fin 1) ℚ,
        FuncEqOn ℚ Set.univ Q (∑ i : Fin 1, R i * ![1] i) ∧ polyDeg (R 0) ≤ polyDeg Q * 1 := by
  refine ⟨?_, ⟨{1}, by decide, fun _ _ => by simp⟩, fun Q hz => ?_⟩
  · have hinj : Function.Injective (fun n : Nat => (fun _ : Fin 1 => (n : ℚ))) := fun a b h => by
      have h0 := congrFun h 0
      exact Nat.cast_injective h0
    exact Set.infinite_univ_iff.mpr (Infinite.of_injective _ hinj)
  · have hres := my21_theorem2_clark_finite_image_nullstellensatz (B := 1) ℚ Set.univ
      (![1] : Fin 1 → MvPolynomial (Fin 1) ℚ) Q
      (fun i => by fin_cases i; simp [polyDeg_one_eq_zero]) le_rfl
      (fun i => by fin_cases i; exact ⟨{1}, by decide, fun _ _ => by simp⟩) hz
    obtain ⟨R, hfunc, hdeg⟩ := hres
    exact ⟨R, hfunc, by simpa using hdeg 0⟩

end TheoremTwoClark

/-! ## Section 3: Exact Waring–Lagrange `(-1)^{B+1} / (B!)^2` Identity & `m = 1` Gap Tightness -/

section WaringLagrangeM1Gap

/-- Waring–Lagrange index set `(Finset.range (2 * B + 1)).erase B` encoding nodes
`v(k) = (k : ℤ) - B ∈ {±1, ..., ±B}`. -/
def waringIdx (B : Nat) : Finset Nat :=
  (Finset.range (2 * B + 1)).erase B

/-- Nodal map `k ↦ ((k : ℤ) - B : K)` into any ring `K`. -/
def waringNode {K : Type} [Ring K] (B k : Nat) : K :=
  ((k : Int) - (B : Int) : K)

/-- Injectivity of `waringNode B` over any field `K` of characteristic `0`. -/
theorem waringNode_inj {K : Type} [Field K] [CharZero K] (B : Nat) :
    Function.Injective (waringNode (K := K) B) := by
  intro a b hab
  dsimp only [waringNode] at hab
  have hab' : (((a : Int) - (B : Int) : Int) : K) = (((b : Int) - (B : Int) : Int) : K) := by
    simpa only [Int.cast_sub, Int.cast_natCast] using hab
  have hint : (a : Int) - B = (b : Int) - B := Int.cast_injective hab'
  omega

/-- Waring–Lagrange interpolating polynomial `waringR K B` satisfying `eval (v k) = (v k)⁻¹` for
every node `k ∈ waringIdx B`. -/
noncomputable def waringR (K : Type) [Field K] (B : Nat) : Polynomial K :=
  Lagrange.interpolate (waringIdx B) (waringNode B) (fun k => (waringNode B k)⁻¹)

/-- Alternating binomial sum over `Finset.range (2 * B + 1)` vanishes in `K` for `1 ≤ B`. -/
theorem alternating_choose_sum_zero {K : Type} [Field K] {B : Nat} (hB : 1 ≤ B) :
    ∑ k ∈ Finset.range (2 * B + 1), ((-1 : K) ^ k) * (Nat.choose (2 * B) k : K) = 0 := by
  have hzero : ((-1 : K) + 1) ^ (2 * B) = 0 := by
    rw [neg_add_cancel, zero_pow (by omega)]
  rw [add_pow] at hzero
  simpa only [one_pow, mul_one] using hzero

/-- Exact nodal product identity:
`∏ j ∈ (Finset.range (N + 1)).erase k, ((k : K) - j) = (-1)^(N - k) * (k! * (N - k)!)`. -/
private theorem prod_range_erase_sub {K : Type} [Field K] (N k : Nat) (hk : k ≤ N) :
    ∏ j ∈ (Finset.range (N + 1)).erase k, ((k : K) - (j : K)) =
      (-1 : K) ^ (N - k) * ((k.factorial : K) * ((N - k).factorial : K)) := by
  have hsplit : (Finset.range (N + 1)).erase k =
      Finset.range k ∪ Finset.Ico (k + 1) (N + 1) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico (k + 1) (N + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : ∏ j ∈ Finset.range k, ((k : K) - (j : K)) = (k.factorial : K) := by
    clear hsplit hdisj
    have hgen : ∀ t : Nat, t ≤ k →
        ∏ j ∈ Finset.range t, ((k : K) - (j : K)) = (Nat.descFactorial k t : K) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
          rw [Finset.prod_range_succ, ih (Nat.le_of_lt ht), Nat.descFactorial_succ,
            mul_comm (k - t), Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt ht)]
    rw [hgen k le_rfl, Nat.descFactorial_self]
  have hright : ∏ j ∈ Finset.Ico (k + 1) (N + 1), ((k : K) - (j : K)) =
      (-1 : K) ^ (N - k) * ((N - k).factorial : K) := by
    have hbij : ∏ j ∈ Finset.Ico (k + 1) (N + 1), ((k : K) - (j : K)) =
        ∏ r ∈ Finset.range (N - k), (-1 : K) * ((r + 1 : Nat) : K) := by
      refine Finset.prod_bij (fun j _ => j - (k + 1)) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨r + k + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hnat : j = k + (j - (k + 1) + 1) := by omega
        have hj_eq : (j : K) = (k : K) + (((j - (k + 1) + 1 : Nat) : K)) := by
          calc (j : K) = ((k + (j - (k + 1) + 1) : Nat) : K) := congrArg Nat.cast hnat
            _ = _ := by push_cast; rfl
        rw [hj_eq]; ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have hfac : ∀ m : Nat, ∏ r ∈ Finset.range m, ((r + 1 : Nat) : K) = (m.factorial : K) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]; push_cast; ring
    exact hfac (N - k)
  rw [hleft, hright]
  ring

/-- **Exact Waring–Lagrange Top Coefficient Formula:**
For every `1 ≤ B` and `[Field K] [CharZero K]`,
`(waringR K B).coeff (2 * B - 1) = (-1) ^ (B + 1) / ((B.factorial : K) ^ 2) ≠ 0`. -/
theorem waringR_top_coeff {K : Type} [Field K] [CharZero K] {B : Nat} (hB : 1 ≤ B) :
    (waringR K B).coeff (2 * B - 1) = (-1 : K) ^ (B + 1) / ((B.factorial : K) ^ 2) ∧
    (waringR K B).coeff (2 * B - 1) ≠ 0 := by
  have hcard : (waringIdx B).card = 2 * B := by
    dsimp only [waringIdx]
    have hmem : B ∈ Finset.range (2 * B + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.card_erase_of_mem hmem, Finset.card_range, Nat.add_sub_cancel]
  have hinj : Set.InjOn (waringNode (K := K) B) (waringIdx B) :=
    (waringNode_inj (K := K) B).injOn
  have hcoeff_sum : (waringR K B).coeff (2 * B - 1) =
      ∑ k ∈ waringIdx B, (waringNode (K := K) B k)⁻¹ *
        (∏ j ∈ (waringIdx B).erase k, (waringNode (K := K) B k - waringNode (K := K) B j))⁻¹ := by
    dsimp only [waringR]
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Polynomial.coeff_C_mul]
    congr 1
    rw [← hcard, ← Lagrange.natDegree_basis hinj hk, Polynomial.coeff_natDegree,
      Lagrange.leadingCoeff_basis hinj hk]
  have hterm : ∀ k ∈ waringIdx B,
      (waringNode (K := K) B k)⁻¹ *
        (∏ j ∈ (waringIdx B).erase k, (waringNode (K := K) B k - waringNode (K := K) B j))⁻¹ =
      ((-1 : K) ^ k) * (Nat.choose (2 * B) k : K) / ((2 * B).factorial : K) := by
    intro k hk
    have hk_ne : k ≠ B := (Finset.mem_erase.mp hk).1
    have hk_le : k ≤ 2 * B := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
    have hdiff_eq : ∀ j : Nat, waringNode (K := K) B k - waringNode (K := K) B j =
        (k : K) - (j : K) := fun j => by
      dsimp only [waringNode]; push_cast; ring
    have heq_erase : (waringIdx B).erase k = ((Finset.range (2 * B + 1)).erase k).erase B := by
      dsimp only [waringIdx]
      exact Finset.erase_right_comm
    have hB_mem : B ∈ (Finset.range (2 * B + 1)).erase k :=
      Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_range.mpr (by omega)⟩
    have hprod_mul : waringNode (K := K) B k *
        ∏ j ∈ (waringIdx B).erase k, (waringNode (K := K) B k - waringNode (K := K) B j) =
        ∏ j ∈ (Finset.range (2 * B + 1)).erase k, ((k : K) - (j : K)) := by
      have hsub_prod : (∏ j ∈ (waringIdx B).erase k,
            (waringNode (K := K) B k - waringNode (K := K) B j)) =
          ∏ j ∈ ((Finset.range (2 * B + 1)).erase k).erase B, ((k : K) - (j : K)) := by
        rw [heq_erase]
        refine Finset.prod_congr rfl fun j _ => hdiff_eq j
      rw [hsub_prod]
      have hB_node : waringNode (K := K) B k = (k : K) - (B : K) := by
        dsimp only [waringNode]; push_cast; ring
      rw [hB_node, Finset.mul_prod_erase ((Finset.range (2 * B + 1)).erase k)
        (fun j => (k : K) - (j : K)) hB_mem]
    rw [← mul_inv, hprod_mul, prod_range_erase_sub (2 * B) k hk_le]
    have hneg_pow : (-1 : K) ^ (2 * B - k) = (-1 : K) ^ k := by
      have hpar : (2 * B - k) + k = 2 * B := Nat.sub_add_cancel hk_le
      have hmul : (-1 : K) ^ (2 * B - k) * (-1 : K) ^ k = 1 := by
        rw [← pow_add, hpar, pow_mul]; norm_num
      have : (-1 : K) ^ (2 * B - k) = ((-1 : K) ^ k)⁻¹ := eq_inv_of_mul_eq_one_left hmul
      rw [this, inv_eq_of_mul_eq_one_left]
      rw [← pow_two, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [hneg_pow]
    have hfac_rel : ((k.factorial : K) * ((2 * B - k).factorial : K))⁻¹ =
        (Nat.choose (2 * B) k : K) / ((2 * B).factorial : K) := by
      have hnat : Nat.choose (2 * B) k * (k.factorial * (2 * B - k).factorial) = (2 * B).factorial := by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial hk_le
      have hcast : (Nat.choose (2 * B) k : K) *
          ((k.factorial : K) * ((2 * B - k).factorial : K)) = ((2 * B).factorial : K) := by
        exact_mod_cast hnat
      have h2B_ne : ((2 * B).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hden_ne : ((k.factorial : K) * ((2 * B - k).factorial : K)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [eq_div_iff h2B_ne]
      calc ((k.factorial : K) * ((2 * B - k).factorial : K))⁻¹ * ((2 * B).factorial : K)
          = ((k.factorial : K) * ((2 * B - k).factorial : K))⁻¹ *
              (((k.factorial : K) * ((2 * B - k).factorial : K)) * (Nat.choose (2 * B) k : K)) := by
            rw [mul_comm ((k.factorial : K) * _) _, hcast]
        _ = (Nat.choose (2 * B) k : K) := inv_mul_cancel_left₀ hden_ne _
    rw [mul_inv, inv_eq_of_mul_eq_one_left (by rw [← pow_add, ← two_mul, pow_mul]; norm_num),
      hfac_rel]
    ring
  have hsum_val : (waringR K B).coeff (2 * B - 1) =
      ((-1 : K) ^ (B + 1) * (Nat.choose (2 * B) B : K)) / ((2 * B).factorial : K) := by
    rw [hcoeff_sum, Finset.sum_congr rfl hterm]
    have hB_mem : B ∈ Finset.range (2 * B + 1) := Finset.mem_range.mpr (by omega)
    have hsplit_sum :
        (∑ k ∈ Finset.range (2 * B + 1), ((-1 : K) ^ k) * (Nat.choose (2 * B) k : K)) =
        ((-1 : K) ^ B) * (Nat.choose (2 * B) B : K) +
          ∑ k ∈ waringIdx B, ((-1 : K) ^ k) * (Nat.choose (2 * B) k : K) := by
      dsimp only [waringIdx]
      exact (Finset.add_sum_erase (Finset.range (2 * B + 1)) _ hB_mem).symm
    rw [alternating_choose_sum_zero hB] at hsplit_sum
    have hsub_sum : ∑ k ∈ waringIdx B, ((-1 : K) ^ k) * (Nat.choose (2 * B) k : K) =
        (-1 : K) ^ (B + 1) * (Nat.choose (2 * B) B : K) := by
      have : ∑ k ∈ waringIdx B, ((-1 : K) ^ k) * (Nat.choose (2 * B) k : K) =
          - (((-1 : K) ^ B) * (Nat.choose (2 * B) B : K)) :=
        eq_neg_of_add_eq_zero_right hsplit_sum.symm
      rw [this, pow_succ']; ring
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsub_sum]
  have hsimp_final : ((-1 : K) ^ (B + 1) * (Nat.choose (2 * B) B : K)) / ((2 * B).factorial : K) =
      (-1 : K) ^ (B + 1) / ((B.factorial : K) ^ 2) := by
    have hnat : Nat.choose (2 * B) B * (B.factorial * B.factorial) = (2 * B).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : B ≤ 2 * B)
      have hsub : 2 * B - B = B := by omega
      rw [hsub, mul_assoc] at h1
      exact h1
    have hcast : (Nat.choose (2 * B) B : K) * ((B.factorial : K) ^ 2) =
        ((2 * B).factorial : K) := by
      rw [pow_two]
      exact_mod_cast hnat
    have h2B_ne : ((2 * B).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hB_ne : ((B.factorial : K) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hc_ne : (Nat.choose (2 * B) B : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    rw [← hcast]
    calc ((-1 : K) ^ (B + 1) * (Nat.choose (2 * B) B : K)) /
          ((Nat.choose (2 * B) B : K) * (B.factorial : K) ^ 2)
        = ((Nat.choose (2 * B) B : K) * (-1 : K) ^ (B + 1)) /
            ((Nat.choose (2 * B) B : K) * (B.factorial : K) ^ 2) := by ring
      _ = (-1 : K) ^ (B + 1) / (B.factorial : K) ^ 2 := mul_div_mul_left _ _ hc_ne
  have hval : (waringR K B).coeff (2 * B - 1) = (-1 : K) ^ (B + 1) / ((B.factorial : K) ^ 2) :=
    hsum_val.trans hsimp_final
  refine ⟨hval, ?_⟩
  rw [hval]
  exact div_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

/-- **MY '21 Waring–Lagrange `m = 1` Gap Tightness:**
Over any field `K` of characteristic `0` and any `1 ≤ B`, let
`X = {±1, ..., ±B} ⊆ K^1`, `P = x₀²`, `Q = x₀`. Then `|P(X)| ≤ B`, `Z(P) ∩ X = ∅`, and every `R`
with `Q ≡_X R * P` satisfies `2 * B - 1 ≤ polyDeg R`, strictly exceeding `1 * 2 * (B - 1) = 2B - 2`
and matching Clark's repaired `m = 1` bound `1 * 2 * B` (and exact `deg(Q) + deg(P)(B - 1)`). -/
theorem my21_waring_lagrange_m1_gap (K : Type) [Field K] [CharZero K] {B : Nat} (hB : 1 ≤ B) :
    let X : Set (Fin 1 → K) :=
      {x : Fin 1 → K | ∃ k ∈ waringIdx B, x 0 = waringNode B k}
    let P : MvPolynomial (Fin 1) K := MvPolynomial.X (0 : Fin 1) ^ 2
    let Q : MvPolynomial (Fin 1) K := MvPolynomial.X (0 : Fin 1)
    polyDeg P = 2 ∧
    polyDeg Q = 1 ∧
    HasBoundedImageOn K X P B ∧
    ZeroSetOn K X ![P] = ∅ ∧
    ∀ R : MvPolynomial (Fin 1) K, FuncEqOn K X Q (R * P) → 2 * B - 1 ≤ polyDeg R := by
  intro X P Q
  have hdegP : polyDeg P = 2 := by
    dsimp only [P, polyDeg]
    exact MvPolynomial.totalDegree_X_pow (0 : Fin 1) 2
  have hdegQ : polyDeg Q = 1 := by
    dsimp only [Q, polyDeg]
    exact MvPolynomial.totalDegree_X (0 : Fin 1)
  let S : Finset K := (Finset.Icc 1 B).image fun k : Nat => (k : K) ^ 2
  have hBimg : HasBoundedImageOn K X P B := by
    refine ⟨S, le_trans Finset.card_image_le (by simp), fun x hx => ?_⟩
    obtain ⟨k, hk, hkx⟩ := hx
    have hk_ne : k ≠ B := (Finset.mem_erase.mp hk).1
    have hk_le : k ≤ 2 * B := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
    have hsq_mem : ∃ t ∈ Finset.Icc 1 B, (waringNode (K := K) B k) ^ 2 = (t : K) ^ 2 := by
      by_cases hlt : k < B
      · refine ⟨B - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        dsimp only [waringNode]
        have h : (k : Int) - B = - ((B - k : Nat) : Int) := by omega
        have hcast : ((k : Int) : K) - ((B : Int) : K) = - (((B - k : Nat) : K)) := by
          calc ((k : Int) : K) - ((B : Int) : K)
              = (((k : Int) - B : Int) : K) := by push_cast; rfl
            _ = _ := by rw [h]; push_cast; rfl
        rw [hcast, neg_sq]
      · refine ⟨k - B, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        dsimp only [waringNode]
        have h : (k : Int) - B = ((k - B : Nat) : Int) := by omega
        have hcast : ((k : Int) : K) - ((B : Int) : K) = ((k - B : Nat) : K) := by
          calc ((k : Int) : K) - ((B : Int) : K)
              = (((k : Int) - B : Int) : K) := by push_cast; rfl
            _ = _ := by rw [h]; push_cast; rfl
        rw [hcast]
    obtain ⟨t, ht, hsq⟩ := hsq_mem
    simp only [P, map_pow, MvPolynomial.eval_X, hkx, hsq]
    exact Finset.mem_image_of_mem _ ht
  have hzero : ZeroSetOn K X ![P] = ∅ := by
    ext x
    simp only [ZeroSetOn, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨k, hk, hkx⟩, hP0⟩
    have h0 := hP0 0
    simp only [P, Matrix.cons_val_zero, map_pow, MvPolynomial.eval_X, hkx, sq_eq_zero_iff] at h0
    have hk_ne : k ≠ B := (Finset.mem_erase.mp hk).1
    have hnode0 : waringNode (K := K) B k ≠ waringNode (K := K) B B :=
      fun heq => hk_ne (waringNode_inj B heq)
    apply hnode0
    rw [h0]
    simp [waringNode]
  refine ⟨hdegP, hdegQ, hBimg, hzero, fun R hfunc => ?_⟩
  let rPoly := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial K)) R
  have hev_uni : ∀ x : K, rPoly.eval x = MvPolynomial.eval (fun _ : Fin 1 => x) R := by
    have hev_all : ∀ (S : MvPolynomial (Fin 1) K) (x : K),
        (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial K)) S).eval x =
          MvPolynomial.eval (fun _ : Fin 1 => x) S := fun S x => by
      induction S using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    exact fun x => hev_all R x
  have hdeg_uni : rPoly.natDegree ≤ polyDeg R := by
    let φ : MvPolynomial (Fin 1) K →ₐ[K] Polynomial K :=
      MvPolynomial.aeval (fun _ => Polynomial.X)
    change (φ R).natDegree ≤ R.totalDegree
    nth_rw 1 [MvPolynomial.as_sum R]
    rw [map_sum]
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun μ hμ => ?_)
    dsimp only [Function.comp_def]
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_one, map_pow, MvPolynomial.aeval_X]
    refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_
    have hsup := Finset.le_sup (f := fun σ : Fin 1 →₀ Nat => σ.sum fun _ e => e) hμ
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one] at hsup
  by_contra hlt
  have hr_lt : rPoly.natDegree < 2 * B - 1 := Nat.lt_of_not_le (fun h => hlt (le_trans h hdeg_uni))
  have hcard_idx : (waringIdx B).card = 2 * B := by
    dsimp only [waringIdx]
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range,
      Nat.add_sub_cancel]
  have hdeg_r_lt : rPoly.degree < (waringIdx B).card := by
    rw [hcard_idx]
    rcases eq_or_ne rPoly 0 with h0 | hne
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt]; omega
  have hr_eq : rPoly = waringR K B := by
    refine Lagrange.eq_interpolate_of_eval_eq (fun k => (waringNode B k)⁻¹)
      (waringNode_inj (K := K) B).injOn hdeg_r_lt fun k hk => ?_
    rw [hev_uni]
    have hxmem : (fun _ : Fin 1 => waringNode (K := K) B k) ∈ X := ⟨k, hk, rfl⟩
    have hfx := (hfunc _ hxmem).symm
    simp only [P, Q, map_mul, map_pow, MvPolynomial.eval_X] at hfx
    have hne : waringNode (K := K) B k ≠ 0 := fun h0 =>
      (Finset.mem_erase.mp hk).1 (waringNode_inj B (by simpa [waringNode] using h0))
    have hmul : MvPolynomial.eval (fun _ : Fin 1 => waringNode (K := K) B k) R *
        waringNode (K := K) B k = 1 := by
      have hsub : (MvPolynomial.eval (fun _ : Fin 1 => waringNode (K := K) B k) R *
            waringNode (K := K) B k - 1) * waringNode (K := K) B k = 0 := by
        calc (MvPolynomial.eval (fun _ : Fin 1 => waringNode (K := K) B k) R *
              waringNode (K := K) B k - 1) * waringNode (K := K) B k
            = MvPolynomial.eval (fun _ : Fin 1 => waringNode (K := K) B k) R *
                waringNode (K := K) B k ^ 2 - waringNode (K := K) B k := by ring
          _ = 0 := sub_eq_zero.mpr hfx
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)
    exact eq_inv_of_mul_eq_one_left hmul
  have hc := congrArg (fun f : Polynomial K => f.coeff (2 * B - 1)) hr_eq
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hr_lt] at hc
  exact (waringR_top_coeff (K := K) hB).2 hc.symm

/-- Specialized `ℚ` instance of Waring–Lagrange `m = 1` gap tightness. -/
theorem my21_waring_lagrange_m1_gap_rat {B : Nat} (hB : 1 ≤ B) :
    let X : Set (Fin 1 → ℚ) :=
      {x : Fin 1 → ℚ | ∃ k ∈ waringIdx B, x 0 = waringNode B k}
    let P : MvPolynomial (Fin 1) ℚ := MvPolynomial.X (0 : Fin 1) ^ 2
    let Q : MvPolynomial (Fin 1) ℚ := MvPolynomial.X (0 : Fin 1)
    polyDeg P = 2 ∧
    polyDeg Q = 1 ∧
    HasBoundedImageOn ℚ X P B ∧
    ZeroSetOn ℚ X ![P] = ∅ ∧
    ∀ R : MvPolynomial (Fin 1) ℚ, FuncEqOn ℚ X Q (R * P) → 2 * B - 1 ≤ polyDeg R :=
  my21_waring_lagrange_m1_gap ℚ hB

end WaringLagrangeM1Gap

/-! ## Section 4: `0`-Black-Box `Ω(m)` Lower Bound Across ALL Finite Fields & Arbitrary `N ≥ n` -/

section AllFiniteFieldOmegaM

/-- Monomial exponent clamping `clampBoolMono k μ` sending `0 ↦ 0` and `e ≥ 1 ↦ 1`. -/
def clampBoolMono (k : Nat) (μ : Fin k →₀ Nat) : Fin k →₀ Nat where
  toFun i := reduceExp 2 (μ i)
  support := μ.support
  mem_support_toFun i := by
    simp only [Finsupp.mem_support_iff, reduceExp]
    split_ifs with h
    · simp [h]
    · exact ⟨fun _ => by omega, fun _ => h⟩

/-- Prefix-clamping helper `clampBoolPrefix k s μ` reducing variables `< s` to `{0, 1}`. -/
def clampBoolPrefix (k s : Nat) (μ : Fin k →₀ Nat) : Fin k →₀ Nat where
  toFun i := if i.val < s then reduceExp 2 (μ i) else μ i
  support := μ.support
  mem_support_toFun i := by
    simp only [Finsupp.mem_support_iff]
    split_ifs with h
    · dsimp only [reduceExp]
      split_ifs with h0
      · simp [h0]
      · exact ⟨fun _ => by omega, fun _ => h0⟩
    · rfl

/-- Boolean multilinearization operator `reduceBoolPoly F p` reducing modulo `⟨X_i^2 - X_i⟩`
without increasing total degree or losing Boolean evaluation. -/
noncomputable def reduceBoolPoly (F : Type) [CommRing F] {k : Nat}
    (p : MvPolynomial (Fin k) F) : MvPolynomial (Fin k) F :=
  ∑ μ ∈ p.support, MvPolynomial.monomial (clampBoolMono k μ) (p.coeff μ)

/-- Every variable in `reduceBoolPoly F p` has individual degree strictly less than `2`. -/
theorem reduceBoolPoly_degreeOf_lt_two (F : Type) [CommRing F] {k : Nat}
    (p : MvPolynomial (Fin k) F) (i : Fin k) :
    (reduceBoolPoly F p).degreeOf i < 2 := by
  rw [MvPolynomial.degreeOf_lt_iff (by decide : 0 < 2)]
  intro m hm
  rw [reduceBoolPoly] at hm
  have hmem := Finset.mem_of_subset MvPolynomial.support_sum hm
  rcases Finset.mem_biUnion.mp hmem with ⟨μ, _, hm'⟩
  have hmeq : m = clampBoolMono k μ :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
  subst hmeq
  exact reduceExp_lt (by decide : 2 ≤ 2) (μ i)

private theorem reduceExp_two (e : Nat) : reduceExp 2 e = if e = 0 then 0 else 1 := by
  cases e with
  | zero => simp [reduceExp]
  | succ e => simp [reduceExp, Nat.mod_one]

/-- On any Boolean point `x` (`∀ i, x i ^ 2 - x i = 0`), `reduceBoolPoly F p` evaluates identically
to `p`. -/
theorem eval_reduceBoolPoly_eq_of_bool {F : Type} [CommRing F] {k : Nat}
    (p : MvPolynomial (Fin k) F) (x : Fin k → F) (hx : ∀ i : Fin k, x i ^ 2 - x i = 0) :
    MvPolynomial.eval x (reduceBoolPoly F p) = MvPolynomial.eval x p := by
  have hpow_red : ∀ (i : Fin k) (e : Nat), x i ^ reduceExp 2 e = x i ^ e := by
    intro i e
    have hsq : x i ^ 2 = x i := sub_eq_zero.mp (hx i)
    induction e with
    | zero => simp [reduceExp_two]
    | succ e ih =>
        by_cases he0 : e = 0
        · subst he0; simp [reduceExp_two]
        · have he_red : reduceExp 2 (e + 1) = 1 := by simp [reduceExp_two]
          have ih1 : reduceExp 2 e = 1 := by simp [reduceExp_two, he0]
          rw [he_red, pow_one]
          rw [ih1, pow_one] at ih
          rw [pow_succ, ← ih, ← pow_two, hsq]
  rw [reduceBoolPoly, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum p, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => by simp)]
  exact Finset.prod_congr rfl fun i _ => hpow_red i (μ i)

private theorem polyDeg_sum_add2_le {F : Type} [CommRing F] {k D : Nat} {ι : Type}
    (s : Finset ι) (f : ι → MvPolynomial (Fin k) F)
    (hf : ∀ a ∈ s, f a = 0 ∨ polyDeg (f a) + 2 ≤ D) :
    (∑ a ∈ s, f a) = 0 ∨ polyDeg (∑ a ∈ s, f a) + 2 ≤ D := by
  induction s using Finset.induction with
  | empty => left; simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have h1 := hf a (Finset.mem_insert_self a t)
      have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
      rcases h1 with h10 | h1d <;> rcases h2 with h20 | h2d
      · left; simp [h10, h20]
      · right; rwa [h10, zero_add]
      · right; rwa [h20, add_zero]
      · by_cases hsum0 : f a + ∑ b ∈ t, f b = 0
        · left; exact hsum0
        · right
          have hadd := polyDeg_add_le (f a) (∑ b ∈ t, f b)
          omega

/-- Explicit degree-preserving Boolean ideal representation:
`p - reduceBoolPoly F p = ∑ i, C i * (X_i^2 - X_i)` with every nonzero `C i` satisfying
`polyDeg (C i) + 2 ≤ polyDeg p`. -/
theorem sub_reduceBoolPoly_mem_boolIdeal_deg {F : Type} [CommRing F] {k : Nat}
    (p : MvPolynomial (Fin k) F) :
    ∃ C : Fin k → MvPolynomial (Fin k) F,
      p - reduceBoolPoly F p =
        ∑ i : Fin k, C i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) ∧
      ∀ i : Fin k, C i = 0 ∨ polyDeg (C i) + 2 ≤ polyDeg p := by
  have hpow2 : ∀ (v : Fin k) (e : Nat), ∃ q : MvPolynomial (Fin k) F,
      MvPolynomial.X v ^ e - MvPolynomial.X v ^ reduceExp 2 e =
        q * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) ∧
      (q = 0 ∨ polyDeg q + 2 ≤ e) := by
    intro v e
    cases e with
    | zero => exact ⟨0, by simp [reduceExp], Or.inl rfl⟩
    | succ e =>
        cases e with
        | zero => exact ⟨0, by simp [reduceExp], Or.inl rfl⟩
        | succ e =>
            have hq : (MvPolynomial.X v : MvPolynomial (Fin k) F) ^ (e + 2) -
                  MvPolynomial.X v ^ reduceExp 2 (e + 2) =
                (∑ t ∈ Finset.range (e + 1), MvPolynomial.X v ^ t) *
                  (MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
              have hred : reduceExp 2 (e + 2) = 1 := by simp [reduceExp_two]
              rw [hred, pow_one]
              clear hred
              induction e with
              | zero => simp
              | succ e ih =>
                  rw [Finset.sum_range_succ, add_mul, ← ih]
                  ring
            refine ⟨∑ t ∈ Finset.range (e + 1), MvPolynomial.X v ^ t, hq, Or.inr ?_⟩
            have hdeg : polyDeg (∑ t ∈ Finset.range (e + 1),
                (MvPolynomial.X v : MvPolynomial (Fin k) F) ^ t) ≤ e := by
              refine le_trans (polyDeg_sum_le _ _) (Finset.sup_le fun t ht => ?_)
              rw [Finset.mem_range] at ht
              refine le_trans (polyDeg_pow_le _ t) ?_
              have hX := polyDeg_X_le (R := F) v
              calc t * polyDeg (MvPolynomial.X v : MvPolynomial (Fin k) F) ≤ t * 1 :=
                  Nat.mul_le_mul_left t hX
                _ = t := Nat.mul_one t
                _ ≤ e := Nat.lt_succ_iff.mp ht
            omega
  have hmono : ∀ μ ∈ p.support, ∃ c : Fin k → MvPolynomial (Fin k) F,
      MvPolynomial.monomial μ (1 : F) - MvPolynomial.monomial (clampBoolMono k μ) 1 =
        ∑ i : Fin k, c i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) ∧
      ∀ i : Fin k, c i = 0 ∨ polyDeg (c i) + 2 ≤ μ.sum (fun _ e => e) := by
    intro μ _
    have hstep : ∀ (s : Nat) (hs : s ≤ k), ∃ c : Fin k → MvPolynomial (Fin k) F,
        MvPolynomial.monomial μ (1 : F) - MvPolynomial.monomial (clampBoolPrefix k s μ) 1 =
          ∑ i : Fin k, c i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) ∧
        ∀ i : Fin k, c i = 0 ∨ polyDeg (c i) + 2 ≤ μ.sum (fun _ e => e) := by
      intro s
      induction s with
      | zero =>
          intro _
          have h0 : clampBoolPrefix k 0 μ = μ := by ext i; simp [clampBoolPrefix]
          refine ⟨fun _ => 0, ?_, fun _ => Or.inl rfl⟩
          rw [h0, sub_self, Finset.sum_eq_zero (fun _ _ => zero_mul _)]
      | succ s ih =>
          intro hs
          obtain ⟨c, hc, hcdeg⟩ := ih (Nat.le_of_lt hs)
          let vk : Fin k := ⟨s, hs⟩
          let rest : Fin k →₀ Nat := clampBoolPrefix k s μ - Finsupp.single vk (μ vk)
          have hpre_s : clampBoolPrefix k s μ = rest + Finsupp.single vk (μ vk) := by
            ext j
            simp only [rest, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
              clampBoolPrefix]
            by_cases hjk : j = vk
            · subst hjk; simp [vk]
            · simp [Ne.symm hjk]
          have hpre_succ : clampBoolPrefix k (s + 1) μ =
              rest + Finsupp.single vk (reduceExp 2 (μ vk)) := by
            ext j
            simp only [rest, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
              clampBoolPrefix]
            by_cases hjk : j = vk
            · subst hjk; simp [vk]
            · have hne : j.val ≠ s := fun h => hjk (Fin.ext h)
              have hlt_j : j.val < s + 1 ↔ j.val < s := by omega
              simp only [Finsupp.coe_mk, Ne.symm hjk, ↓reduceIte, tsub_zero, add_zero, hlt_j]
          obtain ⟨qs, hqs, hqs_deg⟩ := hpow2 vk (μ vk)
          let term : MvPolynomial (Fin k) F := MvPolynomial.monomial rest 1 * qs
          have hdiff_s : MvPolynomial.monomial (clampBoolPrefix k s μ) (1 : F) -
              MvPolynomial.monomial (clampBoolPrefix k (s + 1) μ) 1 =
              term * (MvPolynomial.X vk ^ 2 - MvPolynomial.X vk) := by
            rw [hpre_s, hpre_succ]
            have hm1 : MvPolynomial.monomial (rest + Finsupp.single vk (μ vk)) (1 : F) =
                MvPolynomial.monomial rest 1 * MvPolynomial.X vk ^ μ vk := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
            have hm2 : MvPolynomial.monomial (rest + Finsupp.single vk (reduceExp 2 (μ vk)))
                (1 : F) =
                MvPolynomial.monomial rest 1 * MvPolynomial.X vk ^ reduceExp 2 (μ vk) := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
            rw [hm1, hm2, ← mul_sub, hqs]
            dsimp only [term]; ring
          have hrest_sum : rest.sum (fun _ e => e) + μ vk ≤ μ.sum (fun _ e => e) := by
            have hs_sum : (clampBoolPrefix k s μ).sum (fun _ e => e) ≤ μ.sum (fun _ e => e) := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
              refine Finset.sum_le_sum fun j _ => ?_
              simp only [clampBoolPrefix, Finsupp.coe_mk]
              split_ifs
              · exact reduceExp_le (by decide : 2 ≤ 2) (μ j)
              · exact le_rfl
            have hadd_sum : (clampBoolPrefix k s μ).sum (fun _ e => e) =
                rest.sum (fun _ e => e) + μ vk := by
              rw [hpre_s, Finsupp.sum_fintype _ _ (fun _ => rfl),
                Finsupp.sum_fintype _ _ (fun _ => rfl)]
              simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single vk]
              · simp
              · intro j _ hj; simp [Ne.symm hj]
              · intro h; exact absurd (Finset.mem_univ vk) h
            omega
          have hterm_deg : term = 0 ∨ polyDeg term + 2 ≤ μ.sum (fun _ e => e) := by
            rcases hqs_deg with hq0 | hqd
            · left; simp [term, hq0]
            · right
              have hdm : polyDeg (MvPolynomial.monomial rest (1 : F)) ≤
                  rest.sum (fun _ e => e) := MvPolynomial.totalDegree_monomial_le rest (1 : F)
              have hmul_le := polyDeg_mul_le (MvPolynomial.monomial rest (1 : F)) qs
              dsimp only [term]
              omega
          refine ⟨fun i => c i + if i = vk then term else 0, ?_, fun i => ?_⟩
          · have hteles : MvPolynomial.monomial μ (1 : F) -
                MvPolynomial.monomial (clampBoolPrefix k (s + 1) μ) 1 =
                (MvPolynomial.monomial μ (1 : F) -
                  MvPolynomial.monomial (clampBoolPrefix k s μ) 1) +
                (MvPolynomial.monomial (clampBoolPrefix k s μ) 1 -
                  MvPolynomial.monomial (clampBoolPrefix k (s + 1) μ) 1) := by ring
            rw [hteles, hc, hdiff_s]
            simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
          · by_cases hik : i = vk
            · subst hik
              simp only [↓reduceIte]
              rcases hcdeg vk with hc0 | hcd <;> rcases hterm_deg with ht0 | htd
              · left; simp [hc0, ht0]
              · right; rwa [hc0, zero_add]
              · right; rwa [ht0, add_zero]
              · by_cases hsum0 : c vk + term = 0
                · left; exact hsum0
                · right; have := polyDeg_add_le (c vk) term; omega
            · simp only [hik, ↓reduceIte, add_zero]
              exact hcdeg i
    obtain ⟨c, hc, hcd⟩ := hstep k le_rfl
    have hfull : clampBoolPrefix k k μ = clampBoolMono k μ := by
      ext i; simp [clampBoolPrefix, clampBoolMono]
    rw [hfull] at hc
    exact ⟨c, hc, hcd⟩
  let cOf : (Fin k →₀ Nat) → Fin k → MvPolynomial (Fin k) F := fun μ =>
    if hμ : μ ∈ p.support then Classical.choose (hmono μ hμ) else fun _ => 0
  refine ⟨fun i => ∑ μ ∈ p.support, MvPolynomial.C (p.coeff μ) * cOf μ i, ?_, fun i => ?_⟩
  · have hlhs : p - reduceBoolPoly F p = ∑ μ ∈ p.support,
        MvPolynomial.C (p.coeff μ) *
          (MvPolynomial.monomial μ (1 : F) - MvPolynomial.monomial (clampBoolMono k μ) 1) := by
      nth_rw 1 [MvPolynomial.as_sum p]
      rw [reduceBoolPoly, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [mul_sub, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one]
    rw [hlhs]
    have hspec : ∀ μ ∈ p.support, MvPolynomial.monomial μ (1 : F) -
          MvPolynomial.monomial (clampBoolMono k μ) 1 =
        ∑ i : Fin k, cOf μ i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
      intro μ hμ
      simp only [cOf, hμ, ↓reduceDIte]
      exact (Classical.choose_spec (hmono μ hμ)).1
    have hcongr : (∑ μ ∈ p.support, MvPolynomial.C (p.coeff μ) *
          (MvPolynomial.monomial μ (1 : F) - MvPolynomial.monomial (clampBoolMono k μ) 1)) =
        ∑ μ ∈ p.support, ∑ i : Fin k,
          (MvPolynomial.C (p.coeff μ) * cOf μ i) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [hspec μ hμ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hcongr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  · refine polyDeg_sum_add2_le p.support _ fun μ hμ => ?_
    have hc_spec : cOf μ i = 0 ∨ polyDeg (cOf μ i) + 2 ≤ μ.sum (fun _ e => e) := by
      simp only [cOf, hμ, ↓reduceDIte]
      exact (Classical.choose_spec (hmono μ hμ)).2 i
    rcases hc_spec with h0 | hd
    · left; simp [h0]
    · right
      have hmul := polyDeg_mul_le (MvPolynomial.C (p.coeff μ) : MvPolynomial (Fin k) F) (cOf μ i)
      rw [polyDeg_C_eq_zero, zero_add] at hmul
      have hμ_le : μ.sum (fun _ e => e) ≤ polyDeg p :=
        Finset.le_sup (f := fun σ : Fin k →₀ Nat => σ.sum fun _ e => e) hμ
      omega

/-- Variable-truncation homomorphism `x_i ↦ x_i` (`i < k`) and `x_i ↦ 0` (`k ≤ i < N`). -/
noncomputable def truncVarHom (F : Type) [CommRing F] {k N : Nat} (_hle : k ≤ N) :
    MvPolynomial (Fin N) F →ₐ[F] MvPolynomial (Fin k) F :=
  MvPolynomial.aeval fun i : Fin N =>
    if hi : i.val < k then MvPolynomial.X ⟨i.val, hi⟩ else 0

/-- `truncVarHom` does not increase `totalDegree`. -/
theorem polyDeg_truncVarHom_le (F : Type) [Field F] {k N : Nat} (hle : k ≤ N)
    (p : MvPolynomial (Fin N) F) :
    polyDeg (truncVarHom F hle p) ≤ polyDeg p := by
  refine PNP.GrigorievTseitinFourierCosetCore.totalDegree_aeval_le_of_deg_le_one _ (fun i => ?_) p
  split_ifs
  · exact polyDeg_X_le _
  · rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le _

/-- `truncVarHom F hle` is a left inverse to `MvPolynomial.rename (Fin.castLE hle)`. -/
theorem truncVarHom_rename_castLE (F : Type) [CommRing F] {k N : Nat} (hle : k ≤ N)
    (f : MvPolynomial (Fin k) F) :
    truncVarHom F hle (MvPolynomial.rename (Fin.castLE hle) f) = f := by
  have heq : (truncVarHom F hle).comp (MvPolynomial.rename (Fin.castLE hle)) =
      AlgHom.id F (MvPolynomial (Fin k) F) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [truncVarHom]
  exact AlgHom.congr_fun heq f

/-- Standard Boolean axioms `{X_i^2 - X_i}_{i < k}` over `Fin k`. -/
noncomputable def boolAxiomsList (F : Type) [CommRing F] (k : Nat) :
    List (MvPolynomial (Fin k) F) :=
  (List.finRange k).map fun i => MvPolynomial.X i ^ 2 - MvPolynomial.X i

/-- Embed `axioms ++ boolAxiomsList F k ++ replicate pad 0` into `Fin N` (`k ≤ N`) of exact total
length `axioms.length + k + pad`. -/
noncomputable def liftWithBoolAndPad (F : Type) [CommRing F] {k N : Nat} (hle : k ≤ N)
    (axioms : List (MvPolynomial (Fin k) F)) (pad : Nat) :
    List (MvPolynomial (Fin N) F) :=
  ((axioms ++ boolAxiomsList F k).map (MvPolynomial.rename (Fin.castLE hle))) ++
    List.replicate pad 0

/-- If `axioms` has no Boolean zero in `F^k`, then `liftWithBoolAndPad F hle axioms pad` has
`ZeroSetList F = ∅` over ALL of `F^N`, and its degrees stay bounded by `max d 2`. -/
theorem liftWithBoolAndPad_props (F : Type) [CommRing F] {k N d pad : Nat} (hle : k ≤ N)
    (axioms : List (MvPolynomial (Fin k) F)) (hax : ∀ f ∈ axioms, polyDeg f ≤ d)
    (hnobool : ∀ x : Fin k → F, (∀ i : Fin k, x i ^ 2 - x i = 0) →
      ¬ ∀ f ∈ axioms, MvPolynomial.eval x f = 0) :
    (liftWithBoolAndPad F hle axioms pad).length = axioms.length + k + pad ∧
    (∀ f ∈ liftWithBoolAndPad F hle axioms pad, polyDeg f ≤ max d 2) ∧
    ZeroSetList F (liftWithBoolAndPad F hle axioms pad) = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [liftWithBoolAndPad, boolAxiomsList, add_assoc]
  · intro f hf
    rw [liftWithBoolAndPad, List.mem_append] at hf
    rcases hf with hf | hf
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      refine le_trans (MvPolynomial.totalDegree_rename_le _ g) ?_
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact le_trans (hax g hg) (le_max_left _ _)
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
        refine le_trans (polyDeg_sub_le _ _)
          (max_le ?_ (le_trans (polyDeg_X_le i) (le_trans (by decide : 1 ≤ 2) (le_max_right d 2))))
        exact le_trans (polyDeg_pow_le _ 2) (by have := polyDeg_X_le (R := F) i; omega)
    · obtain rfl := List.eq_of_mem_replicate hf
      simp [polyDeg]
  · ext y
    simp only [ZeroSetList, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hy
    let x : Fin k → F := fun i => y (Fin.castLE hle i)
    have hbool : ∀ i : Fin k, x i ^ 2 - x i = 0 := fun i => by
      have hmem : MvPolynomial.rename (Fin.castLE hle)
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin k) F) ∈
          liftWithBoolAndPad F hle axioms pad := by
        rw [liftWithBoolAndPad]
        refine List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_append_right _
          (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩), rfl⟩)
      have hev := hy _ hmem
      simpa [x, MvPolynomial.eval_rename, Function.comp_def] using hev
    refine hnobool x hbool fun f hf => ?_
    have hmem : MvPolynomial.rename (Fin.castLE hle) f ∈ liftWithBoolAndPad F hle axioms pad := by
      rw [liftWithBoolAndPad]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨f, List.mem_append_left _ hf, rfl⟩)
    have hev := hy _ hmem
    simpa [x, MvPolynomial.eval_rename, Function.comp_def] using hev

private def listAt {α : Type} (L : List α) (j : Fin L.length) : α :=
  L[j.val]

/-- **Zero-`|F|`-Loss Truncation & Boolean Compiler:**
Any functional certificate `1 ≡_{F^N} ∑ j, R'_j * P'_j` for `P' = liftWithBoolAndPad F hle axioms pad`
compiles (via variable truncation `x_{k+1} = ... = x_N = 0`, Boolean multilinearization, and
finite-grid vanishing over `{0, 1}^k`) into an exact `AlgNSRefutation F axioms` of degree at most
`D + d`, where `D = max_j polyDeg R'_j` and `d = max_{f ∈ axioms} polyDeg f`. -/
theorem funcEq_liftWithBool_to_algNS (F : Type) [Field F] {k N d D pad : Nat} (hle : k ≤ N)
    (axioms : List (MvPolynomial (Fin k) F)) (hax : ∀ f ∈ axioms, polyDeg f ≤ d)
    (R' : Fin (liftWithBoolAndPad F hle axioms pad).length → MvPolynomial (Fin N) F)
    (hR' : ∀ j, polyDeg (R' j) ≤ D)
    (hfunc : FuncEq F 1 (∑ j, R' j * listAt (liftWithBoolAndPad F hle axioms pad) j)) :
    ∃ π : AlgNSRefutation F axioms, π.deg ≤ D + d := by
  let P' := liftWithBoolAndPad F hle axioms pad
  have hjlen : ∀ j : Fin axioms.length, j.val < P'.length := fun j => by
    simp only [P', liftWithBoolAndPad, boolAxiomsList, List.length_append, List.length_map,
      List.length_finRange, List.length_replicate]
    omega
  let A : Fin axioms.length → MvPolynomial (Fin k) F := fun j =>
    truncVarHom F hle (R' ⟨j.val, hjlen j⟩)
  let E : MvPolynomial (Fin k) F :=
    1 - ∑ j : Fin axioms.length, A j * axioms[j.val]'j.isLt
  have hE_bool : ∀ x : Fin k → F, (∀ i : Fin k, x i ^ 2 - x i = 0) → MvPolynomial.eval x E = 0 := by
    intro x hxb
    let y : Fin N → F := fun i => if hi : i.val < k then x ⟨i.val, hi⟩ else 0
    have hfe := (hfunc y).symm
    have htrunc_eval : ∀ r : MvPolynomial (Fin N) F,
        MvPolynomial.eval x (truncVarHom F hle r) = MvPolynomial.eval y r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp [truncVarHom]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
          simp only [map_mul, MvPolynomial.eval_X, hp]
          congr 1
          simp only [truncVarHom, MvPolynomial.aeval_X]
          dsimp only [y]
          split_ifs with hi
          · simp
          · simp
    have hsum_eq : MvPolynomial.eval y (∑ j : Fin P'.length, R' j * listAt P' j) =
        MvPolynomial.eval x (∑ j : Fin axioms.length, A j * axioms[j.val]'j.isLt) := by
      rw [map_sum, map_sum]
      let fsum : Fin P'.length → F := fun j =>
        MvPolynomial.eval y (R' j) * MvPolynomial.eval y (listAt P' j)
      have hcongr1 : (∑ j : Fin P'.length, MvPolynomial.eval y (R' j * listAt P' j)) =
          ∑ j : Fin P'.length, fsum j :=
        Finset.sum_congr rfl fun j _ => by simp [fsum]
      rw [hcongr1]
      have hlen_split : P'.length = axioms.length + (k + pad) := by
        simp [P', liftWithBoolAndPad, boolAxiomsList]
      have hzero_tail : ∀ j : Fin P'.length, axioms.length ≤ j.val → fsum j = 0 := by
        intro j hj
        dsimp only [fsum]
        have hP_eval0 : MvPolynomial.eval y (listAt P' j) = 0 := by
          have hj_tail : j.val < axioms.length + k ∨ axioms.length + k ≤ j.val := lt_or_ge _ _
          rcases hj_tail with hmid | hpad
          · have hlt_bool : j.val - axioms.length < k := by omega
            have hP_val : listAt P' j = MvPolynomial.rename (Fin.castLE hle)
                (MvPolynomial.X ⟨j.val - axioms.length, hlt_bool⟩ ^ 2 -
                  MvPolynomial.X ⟨j.val - axioms.length, hlt_bool⟩) := by
              simp only [listAt, P', liftWithBoolAndPad]
              rw [List.getElem_append_left (by simp [boolAxiomsList]; omega)]
              rw [List.getElem_map, List.getElem_append_right (by omega)]
              simp [boolAxiomsList]
            rw [hP_val, MvPolynomial.eval_rename]
            have hcomp : y ∘ Fin.castLE hle = x := by
              funext idx; simp [y, idx.isLt]
            rw [hcomp]
            simp [hxb ⟨j.val - axioms.length, hlt_bool⟩]
          · have hP_val : listAt P' j = 0 := by
              simp only [listAt, P', liftWithBoolAndPad]
              rw [List.getElem_append_right (by simp [boolAxiomsList]; omega), List.getElem_replicate]
            rw [hP_val, map_zero]
        rw [hP_eval0, mul_zero]
      have hsplit : (∑ j : Fin P'.length, fsum j) =
          ∑ j : Fin axioms.length, fsum ⟨j.val, hjlen j⟩ := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE (by omega : axioms.length ≤ P'.length)))
          (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective _ h)]
          rfl
        · intro j _ hjnot
          refine hzero_tail j ?_
          by_contra hlt
          apply hjnot
          rw [Finset.mem_image]
          exact ⟨⟨j.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [hsplit]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [fsum, A]
      rw [map_mul, htrunc_eval]
      congr 1
      have hP_val : listAt P' ⟨j.val, hjlen j⟩ =
          MvPolynomial.rename (Fin.castLE hle) (axioms[j.val]'j.isLt) := by
        simp only [listAt, P', liftWithBoolAndPad]
        rw [List.getElem_append_left (by simp [boolAxiomsList]; omega)]
        rw [List.getElem_map, List.getElem_append_left j.isLt]
      rw [hP_val, MvPolynomial.eval_rename]
      have hcomp : y ∘ Fin.castLE hle = x := by funext idx; simp [y, idx.isLt]
      rw [hcomp]
    rw [map_one] at hfe
    change MvPolynomial.eval y (∑ j : Fin P'.length, R' j * listAt P' j) = 1 at hfe
    rw [hsum_eq] at hfe
    dsimp only [E]
    rw [map_sub, map_one, hfe, sub_self]
  have hEred_zero : reduceBoolPoly F E = 0 := by
    refine mvPoly_eq_zero_of_degreeOf_lt_card (reduceBoolPoly F E) (fun _ => {0, 1})
      (fun i => by
        rw [Finset.card_pair (zero_ne_one (α := F))]
        exact reduceBoolPoly_degreeOf_lt_two F E i)
      (fun x hx => ?_)
    have hx_bool : ∀ i : Fin k, x i ^ 2 - x i = 0 := fun i => by
      have hi := hx i
      rcases Finset.mem_insert.mp hi with h0 | h1
      · simp [h0]
      · rw [Finset.mem_singleton] at h1; simp [h1]
    rw [eval_reduceBoolPoly_eq_of_bool E x hx_bool, hE_bool x hx_bool]
  obtain ⟨C, hC_id, hC_deg⟩ := sub_reduceBoolPoly_mem_boolIdeal_deg E
  rw [hEred_zero, sub_zero] at hC_id
  let axList : List (MvPolynomial (Fin k) F) := (List.finRange axioms.length).map A
  have haxLen : axList.length = axioms.length := by simp [axList]
  have hsum1 : (∑ j : Fin axioms.length,
        (axList[j.val]'(by rw [haxLen]; exact j.isLt)) * axioms[j.val]'j.isLt) +
      ∑ i : Fin k, C i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) = 1 := by
    have hA_eq : (∑ j : Fin axioms.length,
        (axList[j.val]'(by rw [haxLen]; exact j.isLt)) * axioms[j.val]'j.isLt) =
        ∑ j : Fin axioms.length, A j * axioms[j.val]'j.isLt := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [axList]
    rw [hA_eq, ← hC_id]
    dsimp only [E]; ring
  let π : AlgNSRefutation F axioms :=
    { axPolys := axList
      axLen := haxLen
      boolPolys := C
      sum_eq_one := hsum1 }
  have hE_deg : polyDeg E ≤ D + d := by
    dsimp only [E]
    refine le_trans (polyDeg_sub_le _ _) (max_le (by rw [polyDeg_one_eq_zero]; exact Nat.zero_le _) ?_)
    refine le_trans (polyDeg_sum_le _ _) (Finset.sup_le fun j _ => ?_)
    refine le_trans (polyDeg_mul_le _ _) ?_
    have hAj : polyDeg (A j) ≤ D :=
      le_trans (polyDeg_truncVarHom_le F hle _) (hR' _)
    have haxj : polyDeg (axioms[j.val]'j.isLt) ≤ d := hax _ (List.getElem_mem j.isLt)
    exact Nat.add_le_add hAj haxj
  have hπ_deg : π.deg ≤ D + d := by
    dsimp only [AlgNSRefutation.deg, π]
    refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
    · split_ifs
      · exact Nat.zero_le _
      · have hAj : polyDeg (axList[j.val]'(by rw [haxLen]; exact j.isLt)) ≤ D := by
          simp only [axList, List.getElem_map, List.getElem_finRange]
          exact le_trans (polyDeg_truncVarHom_le F hle _) (hR' _)
        have haxj : polyDeg (axioms[j.val]'j.isLt) ≤ d := hax _ (List.getElem_mem j.isLt)
        exact Nat.add_le_add hAj haxj
    · split_ifs with h0
      · exact Nat.zero_le _
      · rcases hC_deg i with hCi0 | hCid
        · exact absurd hCi0 h0
        · exact le_trans hCid hE_deg
  exact ⟨π, hπ_deg⟩

private theorem explicit_χ₂_odd (n : Nat) (hn : 1 ≤ n) :
    PNP.DAGResolutionWidthSize.totalCharge
      (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n)
      (fun v => decide (v.val = 0)) = true := by
  let χ₂ : Fin (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n).numV → Bool :=
    fun v => decide (v.val = 0)
  have h1 : ∀ (L : List (Fin (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n).numV))
      (f : Fin (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n).numV → Bool),
      (∀ x ∈ L, x.val ≠ 0 → f x = false) → L.Nodup →
      PNP.DAGResolutionWidthSize.xorList f L =
        if ⟨0, by change 0 < n; omega⟩ ∈ L then f ⟨0, by change 0 < n; omega⟩ else false := by
    intro L f hf hnd
    induction L with
    | nil => rfl
    | cons a rest ih =>
        rw [List.nodup_cons] at hnd
        change xor (f a) (PNP.DAGResolutionWidthSize.xorList f rest) = _
        rw [ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hnd.2]
        by_cases ha0 : a = ⟨0, by change 0 < n; omega⟩
        · subst ha0; simp [hnd.1]
        · have hfa : f a = false := hf a List.mem_cons_self (fun h => ha0 (Fin.ext h))
          simp [hfa, Ne.symm ha0]
  dsimp only [PNP.DAGResolutionWidthSize.totalCharge]
  rw [h1 _ χ₂ (fun x _ hx => by simp [χ₂, hx]) (List.nodup_finRange _)]
  simp [χ₂, List.mem_finRange]

private theorem polyDeg_boolVertexPoly_le (F : Type) [Field F]
    (G : PNP.DAGResolutionWidthSize.TseitinGraph) (χ : Fin G.numV → Bool) (v : Fin G.numV) :
    polyDeg (PNP.GrigorievTseitinFourierCosetCore.boolVertexPoly F G χ v) ≤
      (PNP.DAGResolutionWidthSize.incEdges G v).length := by
  dsimp only [PNP.GrigorievTseitinFourierCosetCore.boolVertexPoly]
  refine le_trans (polyDeg_sub_le _ _) (max_le ?_ (by rw [polyDeg_C_eq_zero]; exact Nat.zero_le _))
  induction PNP.DAGResolutionWidthSize.incEdges G v with
  | nil => simp [polyDeg_one_eq_zero]
  | cons e es ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons]
      refine le_trans (polyDeg_mul_le _ _) ?_
      have hlin : polyDeg (1 - 2 * MvPolynomial.X e : MvPolynomial (Fin G.numE) F) ≤ 1 := by
        refine le_trans (polyDeg_sub_le _ _) (max_le (by rw [polyDeg_one_eq_zero]; exact Nat.zero_le _) ?_)
        refine le_trans (polyDeg_mul_le _ _) ?_
        have h2 : polyDeg (2 : MvPolynomial (Fin G.numE) F) = 0 := by
          rw [show (2 : MvPolynomial (Fin G.numE) F) = MvPolynomial.C 2 from (map_ofNat _ 2).symm]
          exact polyDeg_C_eq_zero 2
        rw [h2, zero_add]
        exact polyDeg_X_le e
      omega

private theorem mod3_tseitin_length_le (G : PNP.DAGResolutionWidthSize.TseitinGraph)
    (χ : Fin G.numV → ZMod 3)
    (hΔ : ∀ v : Fin G.numV, (PNP.DAGResolutionWidthSize.incEdges G v).length ≤ 22) :
    (PNP.BGIPBinomialIdealAndModPTseitinCore.modMTseitinCNF 3 G χ).length ≤
      G.numE * 4 + G.numV * 3 ^ 22 := by
  dsimp only [PNP.BGIPBinomialIdealAndModPTseitinCore.modMTseitinCNF]
  rw [List.length_append]
  refine Nat.add_le_add ?_ ?_
  · rw [List.length_flatMap]
    calc ((List.finRange G.numE).map fun e =>
          (PNP.BGIPBinomialIdealAndModPTseitinCore.modMEdgeExclClauses 3 G e).length).sum
        ≤ ((List.finRange G.numE).map fun _ => 4).sum := by
          refine List.sum_le_sum fun e _ => ?_
          dsimp only [PNP.BGIPBinomialIdealAndModPTseitinCore.modMEdgeExclClauses]
          rw [List.length_flatMap]
          have hitem : ∀ k₁ : Fin (3 - 1),
              ((List.finRange (3 - 1)).filterMap fun k₂ =>
                if k₁.val < k₂.val then
                  some ([⟨PNP.BGIPBinomialIdealAndModPTseitinCore.modMEdgeVar 3 G e k₁, false⟩,
                         ⟨PNP.BGIPBinomialIdealAndModPTseitinCore.modMEdgeVar 3 G e k₂, false⟩] :
                        PNP.PigeonholeTreeResolution.Clause ((3 - 1) * G.numE))
                else none).length ≤ 2 := fun k₁ =>
            le_trans (List.length_filterMap_le _ _) (by simp)
          refine le_trans (List.sum_le_sum fun k₁ _ => hitem k₁) (by decide)
      _ = G.numE * 4 := by simp [List.map_const', List.sum_replicate, smul_eq_mul]
  · rw [List.length_flatMap]
    calc ((List.finRange G.numV).map fun v =>
          (PNP.BGIPBinomialIdealAndModPTseitinCore.modMVertexClauses 3 G v (χ v)).length).sum
        ≤ ((List.finRange G.numV).map fun _ => 3 ^ 22).sum := by
          refine List.sum_le_sum fun v _ => ?_
          dsimp only [PNP.BGIPBinomialIdealAndModPTseitinCore.modMVertexClauses]
          rw [List.length_map]
          refine le_trans (List.length_filter_le _ _) ?_
          rw [PNP.BGIPBinomialIdealAndModPTseitinCore.allZModMTuples_length]
          exact Nat.pow_le_pow_right (by decide) (hΔ v)
      _ = G.numV * 3 ^ 22 := by simp [List.map_const', List.sum_replicate, smul_eq_mul]

/-- Concrete universal linear-degree constant for MY '21 `§4.5` over ALL finite fields:
`m` slope denominator `200 * (3^22 + 132)`. -/
def my21AllFieldSlope : Nat := 200 * (3 ^ 22 + 132)

/-- Concrete threshold `m₀` for `my21_all_finite_fields_omega_m_lb` (`10000 * (3^22 + 132)`,
ensuring `m / my21AllFieldSlope ≥ 50 > 44` alongside `n ≥ 10000 ≥ 4200`). -/
def my21AllFieldThreshold : Nat := 10000 * (3 ^ 22 + 132)

private theorem sum_fin_cast {α : Type} [AddCommMonoid α] {a b : Nat} (h : a = b)
    (f : Fin a → α) : (∑ i : Fin a, f i) = ∑ j : Fin b, f (Fin.cast h.symm j) := by
  subst h; rfl

private theorem omega_m_charNe2_aux (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    {m scale : Nat} (hscale : 132 ≤ scale) (hm : 10000 * scale ≤ m) :
    ∃ n₀ : Nat, n₀ ≤ m ∧ ∀ N : Nat, n₀ ≤ N →
      ∃ P : Fin m → MvPolynomial (Fin N) F,
        (∀ i : Fin m, polyDeg (P i) ≤ 44) ∧
        ZeroSet F P = ∅ ∧
        ∀ R : Fin m → MvPolynomial (Fin N) F,
          FuncEq F 1 (∑ i : Fin m, R i * P i) →
          ∃ i : Fin m, m / (200 * scale) - 44 < polyDeg (R i) := by
  have hscale_pos : 0 < scale := by omega
  let n := m / scale
  have hn10k : 10000 ≤ n := (Nat.le_div_iff_mul_le hscale_pos).mpr hm
  have hn : 4200 ≤ n := by omega
  let G := PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n
  let k := G.numE
  obtain ⟨hΔ, hE⟩ := PNP.BGIPDistinctPrimesLinearGapAndSizeLB.explicitTseitinGraph_deg_and_edges n
    (by omega)
  have hn_mul : n * scale ≤ m := Nat.div_mul_le_self m scale
  have hk_le_m : k ≤ m := by
    have h1 : k ≤ 22 * n := hE
    have h2' : 22 * n ≤ n * scale := by
      rw [Nat.mul_comm n scale]; exact Nat.mul_le_mul_right n (by omega)
    omega
  refine ⟨k, hk_le_m, fun N hkN => ?_⟩
  let χ := fun v : Fin G.numV => decide (v.val = 0)
  have hodd := explicit_χ₂_odd n (by omega)
  let baseAx := PNP.GrigorievTseitinFourierCosetCore.tseitinPolySys F G χ
  have hGv : G.numV = n := rfl
  have hbase_len : baseAx.length = n := by
    dsimp only [baseAx, PNP.GrigorievTseitinFourierCosetCore.tseitinPolySys]
    rw [List.length_map, List.length_finRange, hGv]
  have hcore_le : baseAx.length + k ≤ m := by
    have h23 : n + 22 * n ≤ n * scale := by
      rw [Nat.mul_comm n scale]
      calc n + 22 * n = 23 * n := by ring
        _ ≤ scale * n := Nat.mul_le_mul_right n (by omega)
    have hE' : k ≤ 22 * n := hE
    omega
  let pad := m - (baseAx.length + k)
  let Plist := liftWithBoolAndPad F hkN baseAx pad
  have hPlist_props : Plist.length = m ∧ (∀ f ∈ Plist, polyDeg f ≤ 44) ∧
      ZeroSetList F Plist = ∅ := by
    have hbase_deg : ∀ f ∈ baseAx, polyDeg f ≤ 44 := fun f hf => by
      dsimp only [baseAx, PNP.GrigorievTseitinFourierCosetCore.tseitinPolySys] at hf
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
      exact le_trans (polyDeg_boolVertexPoly_le F G χ v) (le_trans (hΔ v) (by decide))
    have hnobool : ∀ x : Fin k → F, (∀ i : Fin k, x i ^ 2 - x i = 0) →
        ¬ ∀ f ∈ baseAx, MvPolynomial.eval x f = 0 :=
      ((PNP.GrigorievTseitinAlgebraicAtlas.tseitin_encodings_pillar F h2 G χ).2.2.2 hodd).2
    obtain ⟨hl, hd, hz⟩ := liftWithBoolAndPad_props F hkN baseAx hbase_deg hnobool
    refine ⟨?_, fun f hf => le_trans (hd f hf) (by decide), hz⟩
    dsimp only [Plist] at hl ⊢
    rw [hl, Nat.add_sub_of_le hcore_le]
  have hlen_eq : Plist.length = m := hPlist_props.1
  let P : Fin m → MvPolynomial (Fin N) F := fun i => Plist[i.val]'(by omega)
  refine ⟨P, fun i => hPlist_props.2.1 _ (List.getElem_mem _), ?_, fun R hfunc => ?_⟩
  · ext y
    simp only [ZeroSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hy
    have hyL : y ∈ ZeroSetList F Plist := fun f hf => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
      exact hy ⟨j, by omega⟩
    rw [hPlist_props.2.2] at hyL
    exact hyL
  · by_contra hno
    push Not at hno
    let D := m / (200 * scale) - 44
    have hR_le : ∀ j : Fin Plist.length,
        polyDeg (R (Fin.cast hlen_eq j)) ≤ D := fun j => hno (Fin.cast hlen_eq j)
    have hfuncL : FuncEq F 1 (∑ j : Fin Plist.length,
        R (Fin.cast hlen_eq j) * listAt Plist j) := by
      intro x
      rw [hfunc x, map_sum, map_sum, sum_fin_cast hlen_eq.symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [P, listAt]
      rfl
    have hbase_deg22 : ∀ f ∈ baseAx, polyDeg f ≤ 22 := fun f hf => by
      dsimp only [baseAx, PNP.GrigorievTseitinFourierCosetCore.tseitinPolySys] at hf
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
      exact le_trans (polyDeg_boolVertexPoly_le F G χ v) (hΔ v)
    obtain ⟨π, hπ_deg⟩ := funcEq_liftWithBool_to_algNS F hkN baseAx hbase_deg22
      (fun j => R (Fin.cast hlen_eq j)) hR_le hfuncL
    have hlb :=
      ((PNP.GrigorievTseitinAlgebraicAtlas.tseitin_explicit_expander_pillar n hn χ hodd).1 F h2).2.1 π
    have hm_ge44 : 44 ≤ m / (200 * scale) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc 44 * (200 * scale) = 8800 * scale := by ring
        _ ≤ 10000 * scale := Nat.mul_le_mul_right scale (by decide)
        _ ≤ m := hm
    have hm_div : m / (200 * scale) ≤ n / 200 := by
      dsimp only [n]
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hD_add : D + 22 ≤ n / 200 := by dsimp only [D]; omega
    omega

private theorem mod3_base_algNS_lb (F : Type) [Field F] (h3 : (3 : F) ≠ 0)
    (n : Nat) (hn : 4200 ≤ n)
    (χ : Fin (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n).numV → ZMod 3)
    (π : AlgNSRefutation F
      ((PNP.BGIPBinomialIdealAndModPTseitinCore.modMTseitinCNF 3
        (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n) χ).map (clausePoly F))) :
    n / 200 < π.deg :=
  (PNP.PolynomialCalculusDistinctPrimesAtlas.bgip_uniform_linear_degree_lb_pillar.2.2.1
    (F := F) (m := 3) (by decide) h3 n hn χ).1 π

private theorem omega_m_char2_aux (F : Type) [Field F] [Fintype F] (h20 : (2 : F) = 0)
    {m cap scale : Nat}
    (hcnf_cap : ∀ (G : PNP.DAGResolutionWidthSize.TseitinGraph) (χ : Fin G.numV → ZMod 3),
      (∀ v : Fin G.numV, (PNP.DAGResolutionWidthSize.incEdges G v).length ≤ 22) →
      (PNP.BGIPBinomialIdealAndModPTseitinCore.modMTseitinCNF 3 G χ).length ≤
        G.numE * 4 + G.numV * cap)
    (hscale : cap + 132 ≤ scale) (hm : 10000 * scale ≤ m) :
    ∃ n₀ : Nat, n₀ ≤ m ∧ ∀ N : Nat, n₀ ≤ N →
      ∃ P : Fin m → MvPolynomial (Fin N) F,
        (∀ i : Fin m, polyDeg (P i) ≤ 44) ∧
        ZeroSet F P = ∅ ∧
        ∀ R : Fin m → MvPolynomial (Fin N) F,
          FuncEq F 1 (∑ i : Fin m, R i * P i) →
          ∃ i : Fin m, m / (200 * scale) - 44 < polyDeg (R i) := by
  have h3 : (3 : F) ≠ 0 := by
    have h3eq : (3 : F) = (2 : F) + 1 := by ring
    rw [h3eq, h20, zero_add]
    exact one_ne_zero
  have hscale_pos : 0 < scale := by omega
  let n := m / scale
  have hn10k : 10000 ≤ n := (Nat.le_div_iff_mul_le hscale_pos).mpr hm
  have hn : 4200 ≤ n := by omega
  let G := PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n
  let k := (3 - 1) * G.numE
  obtain ⟨hΔ, hE⟩ := PNP.BGIPDistinctPrimesLinearGapAndSizeLB.explicitTseitinGraph_deg_and_edges n
    (by omega)
  have hn_mul : n * scale ≤ m := Nat.div_mul_le_self m scale
  have hE' : G.numE ≤ 22 * n := hE
  have hk2 : k = 2 * G.numE := rfl
  have hk_le_m : k ≤ m := by
    have hk44 : k ≤ 44 * n := by
      calc k = 2 * G.numE := hk2
        _ ≤ 2 * (22 * n) := Nat.mul_le_mul_left 2 hE'
        _ = 44 * n := by ring
    have h44 : 44 * n ≤ scale * n := Nat.mul_le_mul_right n (by omega)
    calc k ≤ 44 * n := hk44
      _ ≤ scale * n := h44
      _ = n * scale := mul_comm _ _
      _ ≤ m := hn_mul
  refine ⟨k, hk_le_m, fun N hkN => ?_⟩
  let χ := PNP.BGIPBinomialIdealAndModPTseitinCore.unitChargeModM 3 G (by change 0 < n; omega)
  let cnf := PNP.BGIPBinomialIdealAndModPTseitinCore.modMTseitinCNF 3 G χ
  let baseAx : List (MvPolynomial (Fin k) F) := cnf.map (clausePoly F)
  have hGv : G.numV = n := rfl
  have hcnf_len : baseAx.length ≤ G.numE * 4 + G.numV * cap := by
    dsimp only [baseAx, cnf]
    rw [List.length_map]
    exact hcnf_cap G χ hΔ
  have hcore_le : baseAx.length + k ≤ m := by
    have hsum : baseAx.length + k ≤ (cap + 132) * n := by
      have hV_cap : G.numV * cap = n * cap := by rw [hGv]
      have hE4 : G.numE * 4 ≤ (22 * n) * 4 := Nat.mul_le_mul_right 4 hE'
      have hE2 : 2 * G.numE ≤ 2 * (22 * n) := Nat.mul_le_mul_left 2 hE'
      calc baseAx.length + k
          ≤ (G.numE * 4 + G.numV * cap) + 2 * G.numE := by
            rw [← hk2]; exact Nat.add_le_add_right hcnf_len k
        _ ≤ ((22 * n) * 4 + n * cap) + 2 * (22 * n) := by
            rw [hV_cap]
            exact Nat.add_le_add (Nat.add_le_add hE4 le_rfl) hE2
        _ = (cap + 132) * n := by ring
    calc baseAx.length + k ≤ (cap + 132) * n := hsum
      _ ≤ scale * n := Nat.mul_le_mul_right n hscale
      _ = n * scale := mul_comm _ _
      _ ≤ m := hn_mul
  let pad := m - (baseAx.length + k)
  let Plist := liftWithBoolAndPad F hkN baseAx pad
  have hcnf_unsat : cnf.Unsatisfiable := by
    have hconn := (PNP.GrigorievLinearNSAndPCLowerBound.explicit_grigorievHyp n (by omega) 0
      (by omega)).conn
    have hne : PNP.BGIPBinomialIdealAndModPTseitinCore.totalChargeModM G χ ≠ 0 := by
      dsimp only [χ]
      rw [PNP.BGIPBinomialIdealAndModPTseitinCore.totalChargeModM_unitCharge]
      decide
    exact (PNP.PolynomialCalculusDistinctPrimesAtlas.bgip_modM_tseitin_encodings_and_collapse_pillar.2.2.1
      (by decide : 2 ≤ 3) G hconn (by change 0 < n; omega) χ).mpr hne
  have hbase_deg44 : ∀ f ∈ baseAx, polyDeg f ≤ 44 := fun f hf => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    have hpr := (PNP.BGIPBinomialIdealAndModPTseitinCore.modMTseitinCNF_props
      (by decide : 2 ≤ 3) G χ 22 hΔ).1 c hc
    have hmax : max 2 (22 * (3 - 1)) = 44 := by decide
    rw [hmax] at hpr
    exact le_trans (polyDeg_clausePoly_le F c) hpr
  have hPlist_props : Plist.length = m ∧ (∀ f ∈ Plist, polyDeg f ≤ 44) ∧
      ZeroSetList F Plist = ∅ := by
    have hnobool : ∀ x : Fin k → F, (∀ i : Fin k, x i ^ 2 - x i = 0) →
        ¬ ∀ f ∈ baseAx, MvPolynomial.eval x f = 0 := by
      intro x hxb hxax
      let α : Fin k → Bool := fun i => decide (x i = 1)
      have hxeq : x = boolAssign F α := by
        funext i
        have h01 : x i = 0 ∨ x i = 1 := by
          have hfac : x i * (x i - 1) = 0 := by
            calc x i * (x i - 1) = x i ^ 2 - x i := by ring
              _ = 0 := hxb i
          rcases mul_eq_zero.mp hfac with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1)
        rcases h01 with h0 | h1
        · simp [α, boolAssign, h0, zero_ne_one]
        · simp [α, boolAssign, h1]
      have hsat : cnf.eval α = true := by
        rw [PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff]
        intro c hc
        have hev0 := hxax (clausePoly F c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
        rw [hxeq, eval_clausePoly] at hev0
        by_contra hfalse
        have hcf : c.eval α = false := Bool.eq_false_iff.mpr hfalse
        rw [hcf] at hev0
        simp at hev0
      have hf := hcnf_unsat α
      rw [hf] at hsat
      exact Bool.false_ne_true hsat
    obtain ⟨hl, hd, hz⟩ := liftWithBoolAndPad_props F hkN baseAx hbase_deg44 hnobool
    refine ⟨?_, fun f hf => le_trans (hd f hf) (by decide), hz⟩
    dsimp only [Plist] at hl ⊢
    rw [hl, Nat.add_sub_of_le hcore_le]
  have hlen_eq : Plist.length = m := hPlist_props.1
  let P : Fin m → MvPolynomial (Fin N) F := fun i => Plist[i.val]'(by omega)
  refine ⟨P, fun i => hPlist_props.2.1 _ (List.getElem_mem _), ?_, fun R hfunc => ?_⟩
  · ext y
    simp only [ZeroSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hy
    have hyL : y ∈ ZeroSetList F Plist := fun f hf => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
      exact hy ⟨j, by omega⟩
    rw [hPlist_props.2.2] at hyL
    exact hyL
  · by_contra hno
    push Not at hno
    let D := m / (200 * scale) - 44
    have hR_le : ∀ j : Fin Plist.length,
        polyDeg (R (Fin.cast hlen_eq j)) ≤ D := fun j => hno (Fin.cast hlen_eq j)
    have hfuncL : FuncEq F 1 (∑ j : Fin Plist.length,
        R (Fin.cast hlen_eq j) * listAt Plist j) := by
      intro x
      rw [hfunc x, map_sum, map_sum, sum_fin_cast hlen_eq.symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [P, listAt]
      rfl
    obtain ⟨π, hπ_deg⟩ := funcEq_liftWithBool_to_algNS F hkN baseAx hbase_deg44
      (fun j => R (Fin.cast hlen_eq j)) hR_le hfuncL
    have hlb := mod3_base_algNS_lb F h3 n hn χ π
    have hm_ge44 : 44 ≤ m / (200 * scale) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc 44 * (200 * scale) = 8800 * scale := by ring
        _ ≤ 10000 * scale := Nat.mul_le_mul_right scale (by decide)
        _ ≤ m := hm
    have hm_div : m / (200 * scale) ≤ n / 200 := by
      dsimp only [n]
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hD_add : D + 44 ≤ n / 200 := by dsimp only [D]; omega
    omega

/-- **MY '21 `§4.5` Unconditional `0`-Black-Box `Ω(m)` Lower Bound Across ALL Finite Fields &
Arbitrary Variable Count `N ≥ n`:**
For EVERY finite field `F` (both `char F ≠ 2` via `GrigorievTseitinAlgebraicAtlas` and `char F = 2`
via `PolynomialCalculusDistinctPrimesAtlas` at `m = 3`), EVERY `m ≥ my21AllFieldThreshold`, and
EVERY `N ≥ n` (`n ≤ m` explicit variable count with `P₁, ..., P_m ∈ F_{≤ 44}[x₁, ..., x_N]` and
`Z_F(P) = ∅`): EVERY functional representation `1 ≡_{F^N} ∑_{i=1}^m R'_i P_i` satisfies
`m / my21AllFieldSlope - 44 < max_i deg(R'_i)` (linear `Ω(m)`, independent of both `|F|` and `N`). -/
theorem my21_all_finite_fields_omega_m_lb (F : Type) [Field F] [Fintype F]
    {m : Nat} (hm : my21AllFieldThreshold ≤ m) :
    ∃ n₀ : Nat, n₀ ≤ m ∧ ∀ N : Nat, n₀ ≤ N →
      ∃ P : Fin m → MvPolynomial (Fin N) F,
        (∀ i : Fin m, polyDeg (P i) ≤ 44) ∧
        ZeroSet F P = ∅ ∧
        ∀ R : Fin m → MvPolynomial (Fin N) F,
          FuncEq F 1 (∑ i : Fin m, R i * P i) →
          ∃ i : Fin m, m / my21AllFieldSlope - 44 < polyDeg (R i) := by
  by_cases h2 : (2 : F) ≠ 0
  · exact omega_m_charNe2_aux F h2 (Nat.le_add_left 132 _) hm
  · exact omega_m_char2_aux F (not_not.mp h2) mod3_tseitin_length_le le_rfl hm

end AllFiniteFieldOmegaM

end PNP.ClarkFiniteImageNullstellensatzCore
