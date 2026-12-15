/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DY22ExactHyperplaneCoverCore
import PNP.Venkitesh22BooleanCubeClosureCore
import PNP.Venkitesh22HyperplaneClosureAndAlgCore
import PNP.Venkitesh22ExactSymmetricCoverTheorem

/-!
# Symmetric Hyperplane Covers & Boolean Cube Closure Atlas (Venkitesh, 2022)

This top-level atlas integrates the three Boolean-cube `{0, 1}^n` mechanization modules—with
**zero** direct Mathlib imports—for S. Venkitesh (*"Covering Symmetric Sets of the Boolean
Cube by Affine Hyperplanes"*, *Electronic Journal of Combinatorics* **29**(4), P4.11, 2022,
`doi:10.37236/10600`, `arXiv:2107.10385v2`) and connects them directly to
`PNP.DY22ExactHyperplaneCoverCore` (Benjamin E. Diamond and Amir Yehudayoff, *Discrete
Mathematics* **345**(11):113114, 2022, `doi:10.1016/j.disc.2022.113114`):

1. **`DY22` Symmetric-Cover Optimality Bridge (`Section 1`):**
   - Connects `DY22ExactHyperplaneCoverCore.exactCover_fullCube_le_two` (`ec({0, 1}^n) ≤ 2`) and
     `DY22ExactHyperplaneCoverCore.exactCover_symmetric_le_succ` (`ec_R(S) ≤ n + 1` via weight-slice
     hyperplanes) to `dy22_exactCover_symmetric_tightened`, yielding an exact optimal cover over
     arbitrary `[CommRing R] [CharZero R]` of length `|E| - maxTruncContained n E ≤ n` for every
     proper symmetric subset `S ⊂ {0, 1}^n` and matching the optimal `[Field F] [CharZero F]` lower
     bound.
2. **Complete Symmetric Hyperplane Cover & Closure Package (`Section 2`):**
   - `Venkitesh22SymmetricHyperplaneCoversPackage` and `venkitesh22_symmetric_hyperplane_covers_atlas`
     assemble the inline Combinatorial Nullstellensatz (`Thm 2.1`), Alon–Füredi (`Thm 1.3`),
     Boolean-cube closure algebra (`Prop 2.2`, `Prop 3.2`, `Lem 3.3`, `Lem 4.1(a)`), cover-number
     hierarchy and characterizations (`Lem 1.6`, `Prop 6.1`, `Obs 1.9`), the `O(n)` `Algorithm 1`
     equivalence (`Obs 3.4/3.6`, `Prop 3.7`, `Lem 3.8`, `Prop 1.8`), constructive `Lemma 4.1(b)` and
     full closure/cover theorems (`Thms 1.7, 1.10, 1.4, 1.5`), general modular/`[ABCO88]` bounds
     (`Prop 5.2`, `Prop 1.15`, `Lem 1.14`), certifying degree (`Thm 1.16`), exact symmetric covers
     (`Cor 6.2`, `Prop 6.3`, repaired `Lem 7.1`, `Cor 7.2`), `Conjecture 6.4` refutation (`n = 6`,
     `T_{6, 3}`), and all seven finite/algebraic errata negative controls (`NC-V1..NC-V6`,
     `NC-Alg1`).
-/

set_option autoImplicit false

namespace PNP.Venkitesh22SymmetricHyperplaneCoversAtlas

open PNP.DY22ExactHyperplaneCoverCore
open PNP.Venkitesh22BooleanCubeClosureCore
open PNP.Venkitesh22HyperplaneClosureAndAlgCore
open PNP.Venkitesh22ExactSymmetricCoverTheorem
open MvPolynomial

/-! ## Section 1: `DY22` Anchor & Symmetric-Cover Optimality Bridge -/

/-- **`DY22` + Venkitesh (2022) Symmetric Hyperplane Cover Optimality Bridge:**
combines `DY22ExactHyperplaneCoverCore`'s full-cube (`≤ 2`) and weight-slice (`≤ n + 1`) upper
bounds with `dy22_exactCover_symmetric_tightened` to establish the sharp optimal exact hyperplane
cover cardinality `|E| - maxTruncContained n E ≤ n` over arbitrary `[CommRing R] [CharZero R]` and
matching lower bound over arbitrary `[Field F] [CharZero F]` for every proper symmetric
`S ⊂ {0, 1}^n`. -/
theorem dy22_fullCube_and_symmetric_anchor :
    (∀ (R : Type*) [CommRing R] {n : ℕ}, 1 ≤ n →
      ∃ C : List (AffineHyperplane R n), C.length = 2 ∧ IsExactHyperplaneCover C Finset.univ) ∧
    (∀ (R : Type*) [CommRing R] [CharZero R] {n : ℕ} (S : Finset (Fin n → Bool)),
      (∀ x y : Fin n → Bool, hammingWeight x = hammingWeight y → (x ∈ S ↔ y ∈ S)) →
      ∃ C : List (AffineHyperplane R n), C.length ≤ n + 1 ∧ IsExactHyperplaneCover C S) ∧
    (∀ {n : ℕ} (S : Finset (Fin n → Bool)),
      S ⊂ Finset.univ →
      (∀ x y : Fin n → Bool, hammingWeight x = hammingWeight y → (x ∈ S ↔ y ∈ S)) →
      ∃ E : Finset ℕ, E ⊂ Finset.range (n + 1) ∧ S = cubeWeightSet n E ∧
        (∀ (R : Type*) [CommRing R] [CharZero R],
          ∃ C : List (AffineHyperplane R n),
            C.length = E.card - maxTruncContained n E ∧
            C.length ≤ n ∧
            IsExactHyperplaneCover C S) ∧
        (∀ (F : Type*) [Field F] [CharZero F] (C' : List (AffineHyperplane F n)),
          IsExactHyperplaneCover C' S →
            E.card - maxTruncContained n E ≤ C'.length)) :=
  ⟨fun R _ {_} hn => exactCover_fullCube_le_two R hn,
   fun _ _ _ {_} S hsym => exactCover_symmetric_le_succ S hsym,
   fun S hS_proper hsym => dy22_exactCover_symmetric_tightened S hS_proper hsym⟩

/-- Over `ℤ`, every proper symmetric subset `S ⊂ {0, 1}^n` has an exact hyperplane cover of
length `|E| - maxTruncContained n E ≤ n` that is simultaneously optimal over every field `F` of
characteristic zero. -/
theorem symmetric_exactCover_optimal_over_int {n : ℕ} (S : Finset (Fin n → Bool))
    (hS_proper : S ⊂ Finset.univ)
    (hsym : ∀ x y : Fin n → Bool, hammingWeight x = hammingWeight y → (x ∈ S ↔ y ∈ S)) :
    ∃ (E : Finset ℕ) (C : List (AffineHyperplane ℤ n)),
      E ⊂ Finset.range (n + 1) ∧ S = cubeWeightSet n E ∧
      C.length = E.card - maxTruncContained n E ∧
      C.length ≤ n ∧
      IsExactHyperplaneCover C S ∧
      (∀ (F : Type*) [Field F] [CharZero F] (C' : List (AffineHyperplane F n)),
        IsExactHyperplaneCover C' S → C.length ≤ C'.length) := by
  obtain ⟨E, hE_ssub, hSE, hR, hF⟩ := dy22_exactCover_symmetric_tightened S hS_proper hsym
  obtain ⟨C, hlen, hlen_n, hcov⟩ := hR ℤ
  refine ⟨E, C, hE_ssub, hSE, hlen, hlen_n, hcov, fun F _ _ C' hC' => ?_⟩
  rw [hlen]
  exact hF F C' hC'

/-! ## Section 2: Complete Symmetric Hyperplane Cover & Closure Package -/

section
open Classical

/-- Unified statement package collecting every mechanized theorem, repaired proof, `DY22` anchor
bridge, and negative control from S. Venkitesh (2022) on the Boolean cube `{0, 1}^n`. -/
structure Venkitesh22SymmetricHyperplaneCoversPackage : Prop where
  -- Theorem 2.1: inline Boolean-cube Combinatorial Nullstellensatz over any `[CommRing R]`.
  combinatorial_nullstellensatz :
    ∀ {R : Type*} [CommRing R] {n : ℕ} {P : MvPolynomial (Fin n) R},
      IsMultilinear P → (∀ x : Fin n → Bool, evalBoolPoly P x = 0) → P = 0
  -- Theorem 1.3: Alon–Füredi degree lower bound on `{0, 1}^n`.
  alon_furedi_poly :
    ∀ {R : Type*} [CommRing R] {n : ℕ} {P : MvPolynomial (Fin n) R} {a : Fin n → Bool},
      (∀ x : Fin n → Bool, x ≠ a → evalBoolPoly P x = 0) →
      evalBoolPoly P a ≠ 0 → n ≤ P.totalDegree
  -- Proposition 2.2: closure operator laws for `Z*-cl` and `h*-cl`.
  closure_algebra :
    ∀ (n : ℕ) (F : Type*) [Field F],
      (∀ d E, zStarClosure n F d E ⊆ Finset.range (n + 1)) ∧
      (∀ d {E}, E ⊆ Finset.range (n + 1) → E ⊆ zStarClosure n F d E) ∧
      (∀ d {A B}, A ⊆ B → zStarClosure n F d A ⊆ zStarClosure n F d B) ∧
      (∀ d E, zStarClosure n F d (zStarClosure n F d E) = zStarClosure n F d E) ∧
      (∀ d E, zStarClosure n F (d + 1) E ⊆ zStarClosure n F d E) ∧
      (∀ d E, hStarClosure n F d E ⊆ Finset.range (n + 1)) ∧
      (∀ d {E}, E ⊆ Finset.range (n + 1) → E ⊆ hStarClosure n F d E) ∧
      (∀ d {A B}, A ⊆ B → hStarClosure n F d A ⊆ hStarClosure n F d B) ∧
      (∀ d E, hStarClosure n F d (hStarClosure n F d E) = hStarClosure n F d E) ∧
      (∀ d E, hStarClosure n F (d + 1) E ⊆ hStarClosure n F d E)
  -- Proposition 3.2, Lemma 3.3, and Lemma 4.1(a): small-cardinality identity & boundary closure.
  small_card_and_builders :
    (∀ {F : Type*} [Field F] [CharZero F] {n d : ℕ} {E : Finset ℕ},
      E ⊆ Finset.range (n + 1) → E.card ≤ d →
      hStarClosure n F d E = E ∧ zStarClosure n F d E = E ∧
      hClosurePts n F d (cubeWeightSet n E) = cubeWeightSet n E ∧
      zClosurePts n F d (cubeWeightSet n E) = cubeWeightSet n E) ∧
    (∀ {F : Type*} [Field F] [CharZero F] {n d : ℕ} {E : Finset ℕ},
      E ⊆ Finset.range (n + 1) → (hcard : d + 1 ≤ E.card) →
      let hne : E.Nonempty := Finset.card_pos.mp (by omega)
      ∀ j ≤ n, (j ≤ E.min' hne ∨ E.max' hne ≤ j) → j ∈ zStarClosure n F d E) ∧
    (∀ {F : Type*} [Field F] [CharZero F] {n d : ℕ} {E : Finset ℕ},
      E ⊆ Finset.range (n + 1) → (hcard : d + 1 ≤ E.card) →
      let hne : E.Nonempty := Finset.card_pos.mp (by omega)
      ∀ j ≤ n, (j ≤ E.min' hne ∨ E.max' hne ≤ j) → j ∈ hStarClosure n F d E)
  -- Cover inequalities (`ppc ≤ phc` repaired), Lemma 1.6, Proposition 6.1, and Observation 1.9.
  cover_hierarchy_and_closure_chars :
    (∀ {F : Type*} [Field F] [CharZero F] {n : ℕ} {E : Finset ℕ},
      E ⊂ Finset.range (n + 1) →
      pcNum n F E ≤ hcNum n F E ∧ pcNum n F E ≤ ppcNum n F E ∧
      hcNum n F E ≤ phcNum n F E ∧ ppcNum n F E ≤ phcNum n F E ∧
      ppcNum n F E ≤ epcNum n F E ∧ phcNum n F E ≤ ehcNum n F E ∧
      epcNum n F E ≤ ehcNum n F E) ∧
    (∀ {F : Type*} [Field F] [CharZero F] {n : ℕ} {E : Finset ℕ},
      E ⊂ Finset.range (n + 1) →
      pcNum n F E = sInf {d : ℕ | zStarClosure n F d E ≠ Finset.range (n + 1)} ∧
      ppcNum n F E = sInf {d : ℕ | zStarClosure n F d E = E}) ∧
    (∀ {F : Type*} [Field F] [CharZero F] {n : ℕ} (E : Finset ℕ),
      epcNum n F E = sInf {d : ℕ | zClosurePts n F d (cubeWeightSet n E) = cubeWeightSet n E}) ∧
    (∀ {F : Type*} [Field F] [CharZero F] {n : ℕ} {E : Finset ℕ},
      E ⊂ Finset.range (n + 1) →
      hcNum n F E = sInf {d : ℕ | hStarClosure n F d E ≠ Finset.range (n + 1)} ∧
      sInf {d : ℕ | hStarClosure n F d E = E} ≤ phcNum n F E)
  -- Observations 3.4/3.6, Proposition 3.7, Algorithm 1 equivalence, Lemma 3.8, Proposition 1.8.
  alg1_and_lBar_equiv :
    (∀ {a b d : ℕ} {E : Finset ℕ}, E ⊆ Finset.Icc a b → d + 1 ≤ E.card →
      lStepInterval a b d E =
        E ∪ (E.powersetCard (d + 1)).biUnion fun A =>
          if hA : A.Nonempty then Finset.Icc a (A.min' hA) ∪ A ∪ Finset.Icc (A.max' hA) b
          else ∅) ∧
    (∀ {a b d : ℕ} {E : Finset ℕ}, E ⊆ Finset.Icc a b →
      (d = 0 → (E = ∅ → lBarInterval a b 0 E = ∅) ∧
        (E.Nonempty → lBarInterval a b 0 E = Finset.Icc a b)) ∧
      (b - a ≤ d → lBarInterval a b d E = E) ∧
      (a + 2 ≤ b → 1 ≤ d → d ≤ b - a →
        (E.card ≤ d → lBarInterval a b d E = E) ∧
        (d + 1 ≤ E.card → lBarInterval a b d E =
          {a, b} ∪ lBarInterval (a + 1) (b - 1) (d - 1) (E \ {a, b})))) ∧
    (∀ (k a b d : ℕ) (E : Finset ℕ),
      b - a = k → a ≤ b → d ≤ b - a → E ⊆ Finset.Icc a b →
      alg1LBar a b d E = lBarInterval a b d E) ∧
    (∀ {n d i : ℕ} {E : Finset ℕ}, E ⊆ Finset.range (n + 1) → d ≤ n → i ≤ d →
      (IsAdmittingPair n d i E ↔ IsAdmittingPair n d i (lBar n d E))) ∧
    (∀ {n d : ℕ} {E : Finset ℕ}, E ⊆ Finset.range (n + 1) → d ≤ n →
      (lBar n d E ≠ Finset.range (n + 1) ↔ IsDAdmitting n d E) ∧
      (lBar n d E = E ↔ symTrunc n (E.card - d) ⊆ E))
  -- Constructive Lemma 4.1(b) (`[Venkitesh22-E4]`), Theorems 1.7 + 1.10, and Theorems 1.4 + 1.5.
  closures_eq_and_cover_bounds :
    (∀ {F : Type*} [Field F] [CharZero F] {n d i : ℕ}, d ≤ n →
      (i ≤ d →
        hClosurePts n F d (cubeWeightSet n (symTrunc n i)) = cubeWeightSet n (symTrunc n i) ∧
        hStarClosure n F d (symTrunc n i) = symTrunc n i) ∧
      (d < i →
        hClosurePts n F d (cubeWeightSet n (symTrunc n i)) = Finset.univ ∧
        hStarClosure n F d (symTrunc n i) = Finset.range (n + 1))) ∧
    (∀ {F : Type*} [Field F] [CharZero F] {n d : ℕ} {E : Finset ℕ},
      E ⊆ Finset.range (n + 1) → d ≤ n →
      hClosurePts n F d (cubeWeightSet n E) = cubeWeightSet n (lBar n d E) ∧
      zClosurePts n F d (cubeWeightSet n E) = cubeWeightSet n (lBar n d E) ∧
      hStarClosure n F d E = lBar n d E ∧
      zStarClosure n F d E = lBar n d E) ∧
    (∀ {F : Type*} [Field F] [CharZero F] {n : ℕ} {E : Finset ℕ},
      E ⊂ Finset.range (n + 1) →
      (hcNum n F E = pcNum n F E ∧ pcNum n F E = minAdmitting n E) ∧
      (phcNum n F E = ppcNum n F E ∧ ppcNum n F E = E.card - maxTruncContained n E))
  -- General modular Proposition 5.2 (`[Venkitesh22-E5]`), Proposition 1.15, and Lemma 1.14.
  modular_and_abco88 :
    (∀ {n m i : ℕ}, 1 ≤ m → m ≤ n → i < m →
      lBar n (n / m - 1) (modWeightSet n m i) = Finset.range (n + 1)) ∧
    (∀ {F : Type*} [Field F] [CharZero F] {n m i : ℕ}, 2 ≤ m → m ≤ n → i < m →
      n / m ≤ pcNum n F (modWeightSet n m i) ∧
      pcNum n F (modWeightSet n m i) = hcNum n F (modWeightSet n m i)) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      lBar (2 * k) (k - 1) (modWeightSet (2 * k) 2 0) = Finset.range (2 * k + 1) ∧
      lBar (2 * k) (k - 1) (modWeightSet (2 * k) 2 1) = Finset.range (2 * k + 1)) ∧
    (∀ {F : Type*} [Field F] [CharZero F] {k : ℕ}, 1 ≤ k → ∀ {i : ℕ}, i < 2 →
      ∀ (P : MvPolynomial (Fin (2 * k)) F),
        (∀ x : Fin (2 * k) → Bool, hammingWeight x % 2 = i →
          MvPolynomial.eval (pmVec F x) P = 0) →
        (∃ x0 : Fin (2 * k) → Bool, MvPolynomial.eval (pmVec F x0) P ≠ 0) →
        k ≤ P.totalDegree)
  -- Theorem 1.16 (certifying degree) and explicit empty-set boundary refutation.
  certDeg_and_boundary :
    (∀ {F : Type*} [Field F] [CharZero F] {n : ℕ} {E : Finset ℕ},
      E ⊂ Finset.range (n + 1) → E.Nonempty →
      certDeg n F (cubeWeightSet n E) = pcNum n F E ∧
      pcNum n F E = hcNum n F E ∧
      pcNum n F E = minAdmitting n E) ∧
    (∀ (F : Type*) [Field F] [CharZero F],
      pcNum 2 F ∅ = 0 ∧ certDeg 2 F (cubeWeightSet 2 ∅) = 1)
  -- Repaired Lemma 7.1, Corollaries 6.2 & 7.2, exact witness, and repaired Proposition 6.3.
  exact_covers_and_lem7_1 :
    (∀ {n i j : ℕ}, 2 * i ≤ n → j < i → ∀ x : Fin n → Bool,
      ((repairedExactHyperplane ℤ n i j).evalBool x - (j : ℤ)) +
        ((repairedExactHyperplane ℤ n i j).evalBool (fun r => !(x r)) - (j : ℤ)) = 0) ∧
    (∀ (R : Type*) [CommRing R] [CharZero R] {n i : ℕ}, 2 * i ≤ n →
      let C := (List.range i).map (repairedExactHyperplane R n i)
      C.length = i ∧ (∀ H ∈ C, H.normal ≠ 0) ∧
        IsExactHyperplaneCover C (cubeWeightSet n (symTrunc n i))) ∧
    (∀ (R : Type*) [CommRing R] [CharZero R] {n : ℕ} {E : Finset ℕ},
      E ⊂ Finset.range (n + 1) →
      (exactSymCoverWitness R n E).length = E.card - maxTruncContained n E ∧
      (∀ H ∈ exactSymCoverWitness R n E, H.normal ≠ 0) ∧
      IsExactHyperplaneCover (exactSymCoverWitness R n E) (cubeWeightSet n E)) ∧
    (∀ {F : Type*} [Field F] [CharZero F] {n : ℕ} {E : Finset ℕ},
      E ⊂ Finset.range (n + 1) →
      ehcNum n F E = epcNum n F E ∧ epcNum n F E = phcNum n F E ∧
      phcNum n F E = ppcNum n F E ∧ ppcNum n F E = E.card - maxTruncContained n E) ∧
    (∀ {F : Type*} [Field F] [CharZero F] {n : ℕ} {E : Finset ℕ},
      E ⊂ Finset.range (n + 1) →
      ((¬ symTrunc n 1 ⊆ E) → ehcNum n F E = E.card) ∧
      (2 ≤ n → symTrunc n 1 ⊆ E → ¬ symTrunc n 2 ⊆ E → ehcNum n F E = E.card - 1) ∧
      (4 ≤ n → ehcNum n F (symTrunc n 2) = 2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n - 1 → j + 1 + (n - j - 1) = n))
  -- DY22 anchor tightening: sharp exact cover over arbitrary `[CommRing R] [CharZero R]`.
  dy22_symmetric_tightening :
    (∀ (R : Type*) [CommRing R] {n : ℕ}, 1 ≤ n →
      ∃ C : List (AffineHyperplane R n), C.length = 2 ∧ IsExactHyperplaneCover C Finset.univ) ∧
    (∀ (R : Type*) [CommRing R] [CharZero R] {n : ℕ} (S : Finset (Fin n → Bool)),
      (∀ x y : Fin n → Bool, hammingWeight x = hammingWeight y → (x ∈ S ↔ y ∈ S)) →
      ∃ C : List (AffineHyperplane R n), C.length ≤ n + 1 ∧ IsExactHyperplaneCover C S) ∧
    (∀ {n : ℕ} (S : Finset (Fin n → Bool)),
      S ⊂ Finset.univ →
      (∀ x y : Fin n → Bool, hammingWeight x = hammingWeight y → (x ∈ S ↔ y ∈ S)) →
      ∃ E : Finset ℕ, E ⊂ Finset.range (n + 1) ∧ S = cubeWeightSet n E ∧
        (∀ (R : Type*) [CommRing R] [CharZero R],
          ∃ C : List (AffineHyperplane R n),
            C.length = E.card - maxTruncContained n E ∧
            C.length ≤ n ∧
            IsExactHyperplaneCover C S) ∧
        (∀ (F : Type*) [Field F] [CharZero F] (C' : List (AffineHyperplane F n)),
          IsExactHyperplaneCover C' S →
            E.card - maxTruncContained n E ≤ C'.length))
  -- Conjecture 6.4 refutation and all seven negative controls (`NC-V1..NC-V6`, `NC-Alg1`).
  conj6_4_and_negative_controls :
    (∀ (F : Type*) [Field F] [CharZero F],
      let E := symTrunc 6 3
      symTrunc 6 2 ⊆ E ∧ E ⊂ Finset.range 7 ∧ E.card = 6 ∧
        ehcNum 6 F E = 3 ∧ ehcNum 6 F E < E.card - 2) ∧
    (∀ {F : Type*} [Field F] [CharZero F],
      let grid012 : Finset (ℕ × ℕ) := Finset.range 3 ×ˢ Finset.range 3
      let isWt : ℕ × ℕ → Prop := fun p => p.1 + p.2 ∈ ({0, 1, 3, 4} : Finset ℕ)
      let P : MvPolynomial (Fin 2) F :=
        X 0 * (X 0 - 1) - X 0 * X 1 + X 1 * (X 1 - 1)
      let evalNat : MvPolynomial (Fin 2) F → ℕ × ℕ → F := fun Q p =>
        MvPolynomial.eval (fun r => if r = 0 then (p.1 : F) else (p.2 : F)) Q
      P.totalDegree ≤ 2 ∧
      (∀ p ∈ grid012, isWt p ↔ evalNat P p = 0) ∧
      (∀ a b c : F, ¬ (a = 0 ∧ b = 0) →
        (∀ p ∈ grid012, ¬ isWt p → a * (p.1 : F) + b * (p.2 : F) ≠ c) →
        (grid012.filter fun p => isWt p ∧ a * (p.1 : F) + b * (p.2 : F) = c).card ≤ 2)) ∧
    (hammingWeight (fun _ : Fin 4 => true) ∈ symTrunc 4 2 ∧
      ¬ (brokenLem71Hyperplane ℤ 4 2 0).containsBool (fun _ : Fin 4 => true) ∧
      ¬ (brokenLem71Hyperplane ℤ 4 2 1).containsBool (fun _ : Fin 4 => true) ∧
      (2 - 1 - 1 = 0) ∧
      symTrunc 3 ((3 + 1) / 2) = Finset.range 4) ∧
    (∀ (F : Type*) [Field F] [CharZero F],
      let E : Finset ℕ := {0, 1, 3}
      E ⊂ Finset.range 5 ∧ pcNum 4 F E = 2 ∧ ppcNum 4 F E = 3 ∧ pcNum 4 F E < ppcNum 4 F E) ∧
    ((∀ n i : ℕ, i ≠ 1 → 1 ≤ n + i → n + i - 1 ≠ n) ∧
      (2 + 0 - 1 ≠ 2) ∧ (4 + 2 - 1 ≠ 4) ∧
      (∀ n i j : ℕ, i ≤ j → j + i ≤ n → hammingWeight (canonWitnessVec n i j) = j)) ∧
    ((modWeightSet 6 2 0 ∩ Finset.Icc (3 - 1) (3 + 1)).card = 2 ∧
      (modWeightSet 6 2 0 ∩ Finset.Icc (3 - 1) (3 + 1)).card ≠ 1) ∧
    ((¬ (4 + 1 ≤ 4)) ∧
      (∀ n j : ℕ, 1 ≤ j → j ≤ n - 1 → j + 1 ≤ n ∧ j + 1 + (n - j - 1) = n)) ∧
    (alg1LBarUnguarded 0 3 0 {0} = ({0, 3} : Finset ℕ) ∧
      alg1LBarUnguarded 0 3 0 {0} ≠ Finset.Icc 0 3 ∧
      alg1LBar 0 3 0 {0} = Finset.Icc 0 3 ∧
      lBarInterval 0 3 0 {0} = Finset.Icc 0 3)

end

/-- **Master Theorem (`venkitesh22_symmetric_hyperplane_covers_atlas`):**
assembles the complete `{0, 1}^n` Venkitesh (2022) hyperplane cover and Boolean cube closure suite,
the repaired exact-cover proof, the `DY22` symmetric tightening bridge, and all errata negative
controls into one verified package with zero direct Mathlib imports. -/
theorem venkitesh22_symmetric_hyperplane_covers_atlas :
    Venkitesh22SymmetricHyperplaneCoversPackage :=
  { combinatorial_nullstellensatz := fun hml hvan =>
      theorem2_1_combinatorialNullstellensatz hml hvan
    alon_furedi_poly := fun hvan ha =>
      theorem1_3_alonFuredi_poly hvan ha
    closure_algebra := prop2_2_closure_properties
    small_card_and_builders :=
      ⟨fun hE hcard => prop3_2_small_card_closure hE hcard,
       fun hE hcard => lemma3_3_closureBuilder hE hcard,
       fun hE hcard => lemma4_1a_hClosureBuilder hE hcard⟩
    cover_hierarchy_and_closure_chars :=
      ⟨fun hE => cover_inequalities hE,
       fun hE => lemma1_6_polyCover_char hE,
       fun E => prop6_1_epc_char E,
       fun hE => obs1_9_hyperplane_closure_bounds hE⟩
    alg1_and_lBar_equiv :=
      ⟨fun hE hcard => obs3_4_and_3_6_powersetCard_eq hE hcard,
       fun hE => prop3_7_bar_recursion hE,
       alg1LBar_eq_lBarInterval,
       fun {_ _ _ _} hE hd hi => lemma3_8_admitting_lBar_iff hE hd hi,
       fun hE hd => prop1_8_lBar_char hE hd⟩
    closures_eq_and_cover_bounds :=
      ⟨fun hd => lemma4_1b_hClosure_symTrunc hd,
       fun hE hd => theorem1_7_and_1_10_closures_eq hE hd,
       fun hE => theorem1_4_and_1_5_cube_covers hE⟩
    modular_and_abco88 :=
      ⟨fun hm1 hmn hi => prop5_2_lBar_modWeightSet hm1 hmn hi,
       fun hm2 hmn hi => prop5_2_pcNum_ge hm2 hmn hi,
       fun hk => prop1_15_lBar_even_odd hk,
       fun {_} _ _ {_} hk {_} hi P hvan hnz => lemma1_14_abco88 hk hi P hvan hnz⟩
    certDeg_and_boundary :=
      ⟨fun hE hEne => theorem1_16_certDeg_eq_pc hE hEne,
       fun F _ _ => @theorem1_16_empty_boundary_refutation F _ _⟩
    exact_covers_and_lem7_1 :=
      ⟨fun hi hj x => repairedExactHyperplane_antisymm hi hj x,
       fun R _ _ {_ _} hi => lemma7_1_repairedExactCover R hi,
       fun R _ _ {_ _} hE => exactSymCoverWitness_spec R hE,
       fun hE => corollary6_2_and_7_2_exact_covers hE,
       fun hE => prop6_3_exact_hyperplane_cases hE⟩
    dy22_symmetric_tightening := dy22_fullCube_and_symmetric_anchor
    conj6_4_and_negative_controls :=
      ⟨conj6_4_refutation,
       @nc_v1_reversed_ppc_phc,
       nc_v2_broken_lem7_1_and_ceil,
       nc_v3_pc_lt_ppc,
       nc_v4_witness_length_mismatch,
       nc_v5_prop5_2_parity_bug,
       nc_v6_prop6_3c_index_oob,
       nc_alg1_d0_underflow⟩ }

/-- **Synthesis Capstone (`venkitesh22_conjecture6_4_and_dy22_synthesis`):**
highlights the simultaneous sharp tightening of `DY22`'s symmetric cover bound and refutation of
Conjecture 6.4 (`E = T_{6, 3} ⊂ [0, 6]` gives `EHC_6(E) = 3 < 4 = |E| - 2`). -/
theorem venkitesh22_conjecture6_4_and_dy22_synthesis :
    (∀ (F : Type*) [Field F] [CharZero F], ehcNum 6 F (symTrunc 6 3) = 3) ∧
    (∀ {n : ℕ} (S : Finset (Fin n → Bool)),
      S ⊂ Finset.univ →
      (∀ x y : Fin n → Bool, hammingWeight x = hammingWeight y → (x ∈ S ↔ y ∈ S)) →
      ∃ E : Finset ℕ, E ⊂ Finset.range (n + 1) ∧ S = cubeWeightSet n E ∧
        (∀ (R : Type*) [CommRing R] [CharZero R],
          ∃ C : List (AffineHyperplane R n),
            C.length = E.card - maxTruncContained n E ∧
            C.length ≤ n ∧
            IsExactHyperplaneCover C S)) :=
  ⟨fun F _ _ => (conj6_4_refutation F).2.2.2.1,
   fun S hS_proper hsym =>
     let ⟨E, hE, hSE, hR, _⟩ := dy22_exactCover_symmetric_tightened.{_, 0} S hS_proper hsym
     ⟨E, hE, hSE, hR⟩⟩

end PNP.Venkitesh22SymmetricHyperplaneCoversAtlas
