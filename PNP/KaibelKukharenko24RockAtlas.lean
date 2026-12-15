/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KaibelKukharenko24MonotoneSimplexTheorem

/-!
# Rock Extensions with Linear Diameters (Kaibel & Kukharenko 2024): Complete Rational Atlas

This file serves as the single top-level entry point and Schrijver bit-size bridge for
Volker Kaibel & Kirill Kukharenko (*Rock Extensions with Linear Diameters*, *SIAM J.
Discrete Math.* 38(4), 2024, arXiv:2307.05246v3), formalized purely over `ℚ` / `ℤ` / `ℕ`
without `Real`, without black-box external axioms, and with zero `Mathlib` imports in this
atlas module:

- `KaibelKukharenko24RockPackage` and `kaibelKukharenko24_rock_atlas`: bundle all main
  theorems from the four-layer core stack (`theorem2_7`, `corollary2_8`, `theorem3_1`,
  `corollary3_2`, `theorem4_1`, `theorem4_1_witness`, `lemma5_4`, `theorem5_1`,
  `theorem5_3`, `theorem5_8`, `theorem6_1`, `theorem6_2`) together with all four
  formal paper errata / witness refutations (`eq6_4d_counterexample`,
  `alg50_interior_sign_witness`, `alg50_simplex_ineq_counterexample`, and
  `crookedPrism_literal_y_minus_refutation`).
- `kk24_sysBitSize_mem_facetSizeSet`, `kk24_rock_facetSize_le`,
  `kk24_crookedPrism_facetSize_le`, `kk24_rock_schrijver_vrep_bridge`,
  `kk24_rock_vertexSize_of_nonInteger`, `kk24_vrep_to_hrep_facetSize_bridge`,
  `kk24_thm5_1_schrijver_bridge`, and `kk24_thm6_2_schrijver_bridge`: connect rock
  extensions, crooked prisms, and strongly polynomial LP witnesses directly to the Schrijver
  `facetSizeSet` / `vertexSizeSet` definitions in `PNP.RationalPolyhedronBitSizeCore`.
-/

namespace PNP.KaibelKukharenko24RockAtlas

open Matrix PNP.RationalPolyhedronBitSizeCore PNP.KaibelKukharenko24RockBaseCore
  PNP.KaibelKukharenko24RockGeometryCore PNP.KaibelKukharenko24Alg50Core
  PNP.KaibelKukharenko24MonotoneSimplexTheorem
open scoped Pointwise

/-- Complete theorem bundle for Kaibel & Kukharenko (2024), *Rock Extensions with Linear
Diameters*, packaging all linear-diameter, logarithmic-2D, Algorithm 5.0, perturbation,
strongly polynomial LP reduction, and monotone-simplex crooked-prism results alongside every
verified paper erratum and counterexample over `ℚ`. -/
structure KaibelKukharenko24RockPackage : Prop where
  -- Theorem 2.7: Every nondegenerate simplex-containing rational system Ax ≤ b with
  -- sqBall ϵ o ⊆ P (1 ≤ d, 0 < ϵ) admits a simple ϵ-concentrated rock extension
  -- of graph diameter at most 2 * (m - d).
  thm2_7 :
    ∀ {m d : ℕ} (_hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
      IsSimplexContaining A b → ∀ (o : Fin d → ℚ) (ϵ : ℚ), 0 < ϵ →
      sqBall ϵ o ⊆ polyhedron A b →
      ∃ a : Fin m → ℚ,
        IsSimplePolytope (rockPolyhedron A a b) ∧ IsEpsConcentratedSq A b a ϵ o 1 ∧
        PolyDiamLe (rockPolyhedron A a b) (2 * (m - d))
  -- Corollary 2.8: Every bounded, totally nondegenerate rational system Ax ≤ b with
  -- sqBall ϵ o ⊆ P admits a simple ϵ-concentrated rock extension of diameter at most
  -- 2 * (m - d).
  cor2_8 :
    ∀ {m d : ℕ} (_hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
      IsTotallyNonDegenerateSystem A b → IsBoundedPoly (polyhedron A b) →
      ∀ (o : Fin d → ℚ) (ϵ : ℚ), 0 < ϵ → sqBall ϵ o ⊆ polyhedron A b →
      ∃ a : Fin m → ℚ,
        IsSimplePolytope (rockPolyhedron A a b) ∧ IsEpsConcentratedSq A b a ϵ o 1 ∧
        PolyDiamLe (rockPolyhedron A a b) (2 * (m - d))
  -- Theorem 3.1 (2D Binary Chord Subdivision): Every 2D nondegenerate simplex-containing
  -- rational system with sqBall ϵ o ⊆ P admits a simple ϵ-concentrated rock extension of
  -- diameter at most 2 * Nat.log 2 (m - 2) + 4.
  thm3_1 :
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℚ) (b : Fin m → ℚ),
      IsSimplexContaining A b → ∀ (o : Fin 2 → ℚ) (ϵ : ℚ), 0 < ϵ →
      sqBall ϵ o ⊆ polyhedron A b →
      ∃ a : Fin m → ℚ,
        IsSimplePolytope (rockPolyhedron A a b) ∧ IsEpsConcentratedSq A b a ϵ o 1 ∧
        PolyDiamLe (rockPolyhedron A a b) (2 * Nat.log 2 (m - 2) + 4)
  -- Corollary 3.2 (2D Totally Nondegenerate Corollary): Every 2D bounded, totally
  -- nondegenerate rational system with sqBall ϵ o ⊆ P admits a simple ϵ-concentrated rock
  -- extension of diameter at most 2 * Nat.log 2 (m - 2) + 4.
  cor3_2 :
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℚ) (b : Fin m → ℚ),
      IsTotallyNonDegenerateSystem A b → IsBoundedPoly (polyhedron A b) →
      ∀ (o : Fin 2 → ℚ) (ϵ : ℚ), 0 < ϵ → sqBall ϵ o ⊆ polyhedron A b →
      ∃ a : Fin m → ℚ,
        IsSimplePolytope (rockPolyhedron A a b) ∧ IsEpsConcentratedSq A b a ϵ o 1 ∧
        PolyDiamLe (rockPolyhedron A a b) (2 * Nat.log 2 (m - 2) + 4)
  -- Theorem 4.1 (Strongly Polynomial Algorithm 5.0): Explicit computable alg50 produces
  -- an ϵ-concentrated simple linear-diameter rock extension with quadratic bit-size and
  -- op-count bounds over ℚ.
  thm4_1 :
    ∀ {m d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
      IsNonDegenerateSystem A b → ∀ (I : Finset (Fin m)), I.card = d + 1 →
      IsBoundedPoly {x : Fin d → ℚ | ∀ i ∈ I, A i ⬝ᵥ x ≤ b i} →
      ∀ (o : Fin d → ℚ) (ϵ : ℚ), 0 < ϵ → sqBall ϵ o ⊆ polyhedron A b →
      let a := alg50 hd A b I o ϵ
      IsSimplePolytope (rockPolyhedron A a b) ∧ IsEpsConcentratedSq A b a ϵ o 1 ∧
      PolyDiamLe (rockPolyhedron A a b) (2 * (m - d)) ∧
      (∀ i : Fin m, ratBitSize (a i) ≤ 900 * (sysBitSize A b + vecBitSize o + ratBitSize ϵ + 1) ^ 2) ∧
      alg50OpCount m d ≤ 20 * (sysBitSize A b + 1) ^ 2
  -- Theorem 4.1 Structural Witness: Boundedness, simple H-system, positive slopes, and
  -- z-increasing walks of length at most m - (d + 1) to Fin.snoc o 1.
  thm4_1_witness :
    ∀ {m d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
      IsNonDegenerateSystem A b → ∀ (I : Finset (Fin m)), I.card = d + 1 →
      IsBoundedPoly {x : Fin d → ℚ | ∀ i ∈ I, A i ⬝ᵥ x ≤ b i} →
      ∀ (o : Fin d → ℚ) (ϵ : ℚ), 0 < ϵ → sqBall ϵ o ⊆ polyhedron A b →
      let a := alg50 hd A b I o ϵ
      IsBoundedPoly (rockPolyhedron A a b) ∧ IsSimpleHSystem (rockMatrix A a) (rockRhs b) ∧
      (∀ i : Fin m, 0 < a i) ∧
      (∀ v ∈ (rockPolyhedron A a b).extremePoints ℚ, v (Fin.last d) ≠ 0 →
        ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk (rockPolyhedron A a b) v (Fin.snoc o 1) p ∧
          p.length - 1 ≤ m - (d + 1))
  -- Eq. (6) Counterexample: The literal paper condition μ ≤ 4 * d * s / (l1Norm r + s)
  -- allows negative aHatRow at d = 1, r = ![11], s = 1, μ = 1/3, whereas tightened 2 * d
  -- rules it out.
  eq6_counterexample :
    let d : ℕ := 1
    let row : Fin d → ℚ := ![11]
    let slack : ℚ := 1
    let μ : ℚ := 1 / 3
    0 < μ ∧ μ ≤ 1 / 2 ∧
    μ ≤ 4 * (d : ℚ) * slack / (l1Norm row + slack) ∧
    aHatRow row slack μ = -9 / 8 ∧ ¬ (0 < aHatRow row slack μ) ∧
    ¬ (μ < 2 * (d : ℚ) * slack / (l1Norm row + slack))
  -- Lemma 5.4 (Perturbation): All five conclusions for integral (A_int, b_int, c_int) under
  -- 0 < ϵ ≤ (3 * d * ‖c‖₁ * 2 ^ (5 * ⟨A, b⟩))⁻¹.
  lem5_4 :
    ∀ {m d : ℕ} (_hd : 0 < d) (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ)
      (c_int : Fin d → ℤ), c_int ≠ 0 → (∃ U0 : Finset (Fin m), IsBasis (intMatrixToRat A_int) U0) →
      ∀ {ϵ : ℚ}, 0 < ϵ →
      ϵ ≤ ((3 : ℚ) * (d : ℚ) * l1Norm (intVecToRat c_int) *
        (2 : ℚ) ^ (5 * sysBitSize (intMatrixToRat A_int) (intVecToRat b_int)))⁻¹ →
      let A := intMatrixToRat A_int
      let b := intVecToRat b_int
      let c := intVecToRat c_int
      let P := polyhedron A b
      let Peps := polyhedron A (bEps b ϵ)
      ((P.Nonempty ↔ Peps.Nonempty) ∧
        (P.Nonempty → ∃ o ∈ Peps, ∃ r > 0, sqBall r o ⊆ Peps)) ∧
      (∀ (U : Finset (Fin m)) (hU : IsBasis A U),
        basicSol A (bEps b ϵ) U hU ∈ Peps → basicSol A b U hU ∈ P.extremePoints ℚ) ∧
      (∀ v ∈ P.extremePoints ℚ,
        ∃ (U : Finset (Fin m)) (hU : IsBasis A U),
          v = basicSol A b U hU ∧ basicSol A (bEps b ϵ) U hU ∈ Peps.extremePoints ℚ) ∧
      (∀ (W : Finset (Fin m)) (hW : IsBasis A W),
        basicSol A (bEps b ϵ) W hW ∈ Peps →
        (∀ y ∈ Peps, c ⬝ᵥ basicSol A (bEps b ϵ) W hW ≤ c ⬝ᵥ y) →
        basicSol A b W hW ∈ P ∧ ∀ x ∈ P, c ⬝ᵥ basicSol A b W hW ≤ c ⬝ᵥ x) ∧
      ((∀ (U : Finset (Fin m)) (hU : IsBasis A U) (i : Fin m), i ∉ U →
          A i ⬝ᵥ basicSol A (bEps b ϵ) U hU ≠ bEps b ϵ i) ∧
        (P.Nonempty → (∀ i : Fin m, A i ≠ 0) → IsNonDegenerateSystem A (bEps b ϵ)))
  -- Algorithm 5.0 Interior Sign Fix: Moving along -(A_U⁻¹ *ᵥ 1) enters the strict
  -- interior with polynomial-bit-size ball radius, whereas +(A_U⁻¹ *ᵥ 1) exits immediately.
  interior_sign_witness :
    ∀ {m d : ℕ} (_hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
      IsNonDegenerateSystem A b → ∀ (U : Finset (Fin m)) (hU : IsBasis A U),
      basicSol A b U hU ∈ polyhedron A b →
      let v := basicSol A b U hU
      let w : Fin d → ℚ := -((basisMatrix A U hU.1)⁻¹ *ᵥ fun _ => (1 : ℚ))
      let wBad : Fin d → ℚ := (basisMatrix A U hU.1)⁻¹ *ᵥ fun _ => (1 : ℚ)
      let φ := sysBitSize A b
      let t : ℚ := (2 : ℚ) ^ (-(7 * (φ : ℤ) + 4))
      let o : Fin d → ℚ := v + t • w
      let ϵ : ℚ := (2 : ℚ) ^ (-(10 * (φ : ℤ) + 6))
      0 < ϵ ∧ sqBall ϵ o ⊆ polyhedron A b ∧ (∀ i : Fin m, A i ⬝ᵥ o < b i) ∧
      vecBitSize o ≤ 22 * φ ^ 2 + 14 * φ ∧ ratBitSize ϵ ≤ 20 * φ + 15 ∧
      ∀ s : ℚ, 0 < s → v + s • wBad ∉ polyhedron A b
  -- Simplex Closing Inequality Counterexample: Refutes both naive sign +(A_Uᵀ *ᵥ 1)
  -- (always unbounded) and naive offset β = 4 breaking nondegeneracy on a 4 × 2 system.
  simplex_ineq_counterexample :
    (∀ {m d : ℕ}, 1 ≤ d → ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
      (U : Finset (Fin m)) (hU : IsBasis A U) (β : ℚ),
      let αBad : Fin d → ℚ := (basisMatrix A U hU.1)ᵀ *ᵥ fun _ => (1 : ℚ)
      ¬ IsBoundedPoly {x : Fin d → ℚ | (∀ i ∈ U, A i ⬝ᵥ x ≤ b i) ∧ αBad ⬝ᵥ x ≤ β}) ∧
    (∃ (A_ex : Matrix (Fin 4) (Fin 2) ℚ) (b_ex : Fin 4 → ℚ) (U_ex : Finset (Fin 4))
      (hU_ex : IsBasis A_ex U_ex) (β_ex : ℚ),
      let α_ex : Fin 2 → ℚ := -((basisMatrix A_ex U_ex hU_ex.1)ᵀ *ᵥ fun _ => (1 : ℚ))
      IsBoundedPoly (polyhedron A_ex b_ex) ∧ IsNonDegenerateSystem A_ex b_ex ∧
      (∀ x ∈ polyhedron A_ex b_ex, α_ex ⬝ᵥ x < β_ex) ∧
      ¬ IsNonDegenerateSystem (Matrix.of (Fin.snoc (α := fun _ => Fin 2 → ℚ) A_ex α_ex))
        (Fin.snoc b_ex β_ex))
  -- Theorem 5.1 (Nondegenerate Polytope Rock Extension): Every bounded nonempty
  -- nondegenerate rational polytope admits a single redundant closing inequality restoring
  -- simplex containment and a polynomial-bit-size simple rock extension of diameter
  -- ≤ 2 * (m + 1 - d).
  thm5_1 :
    ∀ {m d : ℕ} (_hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
      IsNonDegenerateSystem A b → (polyhedron A b).Nonempty → IsBoundedPoly (polyhedron A b) →
      ∃ (a : Fin (m + 1) → ℚ) (A_aug : Matrix (Fin (m + 1)) (Fin d) ℚ) (b_aug : Fin (m + 1) → ℚ)
        (o : Fin d → ℚ),
        let Q := rockPolyhedron A_aug a b_aug
        polyhedron A_aug b_aug = polyhedron A b ∧
        IsNonDegenerateSystem A_aug b_aug ∧
        IsSimplePolytope Q ∧ IsBoundedPoly Q ∧
        IsSimpleHSystem (rockMatrix A_aug a) (rockRhs b_aug) ∧
        PolyDiamLe Q (2 * (m + 1 - d)) ∧
        (∀ i : Fin (m + 1), 0 < a i) ∧
        (∀ v ∈ Q, v (Fin.last d) ≤ 1) ∧
        (∃ r_q : ℚ, 0 < r_q ∧ sqBall r_q (Fin.snoc o (1 / 2)) ⊆ Q) ∧
        Fin.snoc o 1 ∈ Q.extremePoints ℚ ∧
        (∀ v ∈ Q.extremePoints ℚ, v (Fin.last d) ≠ 0 →
          ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q v (Fin.snoc o 1) p ∧
            p.length - 1 ≤ m + 1 - (d + 1)) ∧
        rockBitSize A_aug a b_aug ≤ 10 ^ 8 * (sysBitSize A b + 1) ^ 5
  -- Theorem 5.3 (Strongly Polynomial LP Reduction to Strong Form): Arbitrary rational LPs
  -- reduce in polynomial bit-size to IsStrongInput systems classifying infeasibility,
  -- unboundedness below, and finite optimality.
  thm5_3 :
    ∀ {m d : ℕ} (_hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ),
      ∃ (A_aug : Matrix (Fin (m + (2 * d + 2))) (Fin (d + 1)) ℚ)
        (b_aug : Fin (m + (2 * d + 2)) → ℚ) (c_aug : Fin (d + 1) → ℚ) (thresh : ℚ),
        let φ := sysBitSize A b
        let ψc := vecBitSize c
        IsStrongInput A_aug b_aug c_aug ∧
        sysBitSize A_aug b_aug ≤ 200 * d ^ 3 * (φ + ψc + 1) ^ 2 ∧
        vecBitSize c_aug ≤ 500 * d ^ 3 * (φ + ψc + 1) ^ 2 ∧
        0 < thresh ∧
        ∀ v ∈ (polyhedron A_aug b_aug).extremePoints ℚ,
          (∀ y ∈ polyhedron A_aug b_aug, c_aug ⬝ᵥ v ≤ c_aug ⬝ᵥ y) →
          ((0 < v (Fin.last d) → polyhedron A b = ∅) ∧
            (v (Fin.last d) = 0 ∧ c ⬝ᵥ Fin.init v < -thresh →
              ∀ L : ℚ, ∃ x ∈ polyhedron A b, c ⬝ᵥ x ≤ L) ∧
            (v (Fin.last d) = 0 ∧ -thresh ≤ c ⬝ᵥ Fin.init v →
              Fin.init v ∈ polyhedron A b ∧ ∀ x ∈ polyhedron A b, c ⬝ᵥ Fin.init v ≤ c ⬝ᵥ x))
  -- Theorem 5.8 (Linear-Diameter Perturbed Rock LP Solver): Every strong-form rational LP
  -- admits a polynomial-bit-size simple rock extension of diameter ≤ 2 * (m + 1 - d) whose
  -- optimal extreme points recover an exact optimal basis and solution of (A, b, c).
  thm5_8 :
    ∀ {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ),
      IsStrongInput A b c →
      ∃ (A_fin : Matrix (Fin (m + 1)) (Fin d) ℚ) (a_fin b_fin : Fin (m + 1) → ℚ)
        (o : Fin d → ℚ) (c_fin : Fin (d + 1) → ℚ) (ϵ : ℚ) (A_int : Matrix (Fin m) (Fin d) ℤ)
        (b_int : Fin m → ℤ),
        let Q := rockPolyhedron A_fin a_fin b_fin
        let Peps := polyhedron (intMatrixToRat A_int) (bEps (intVecToRat b_int) ϵ)
        let φ := sysBitSize A b
        let ψc := vecBitSize c
        polyhedron (intMatrixToRat A_int) (intVecToRat b_int) = polyhedron A b ∧
        polyhedron A_fin b_fin = Peps ∧
        IsSimplePolytope Q ∧ IsBoundedPoly Q ∧
        IsSimpleHSystem (rockMatrix A_fin a_fin) (rockRhs b_fin) ∧
        PolyDiamLe Q (2 * (m + 1 - d)) ∧
        (∀ i : Fin (m + 1), 0 < a_fin i) ∧
        (∀ v ∈ Q, v (Fin.last d) ≤ 1) ∧
        (∃ r_q : ℚ, 0 < r_q ∧ sqBall r_q (Fin.snoc o (1 / 2)) ⊆ Q) ∧
        Fin.snoc o 1 ∈ Q.extremePoints ℚ ∧
        (∀ v ∈ Q.extremePoints ℚ, v (Fin.last d) ≠ 0 →
          ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q v (Fin.snoc o 1) p ∧
            p.length - 1 ≤ m + 1 - (d + 1)) ∧
        (∀ v ∈ Q.extremePoints ℚ, Fin.init v ∈ Peps) ∧
        (∀ y ∈ Peps, Fin.snoc y 0 ∈ Q) ∧
        c_fin ≠ 0 ∧ (Fin.init c_fin ≠ 0) ∧ (0 < c_fin (Fin.last d)) ∧
        (∀ v ∈ Q.extremePoints ℚ, (∀ q ∈ Q, c_fin ⬝ᵥ v ≤ c_fin ⬝ᵥ q) →
          v (Fin.last d) = 0 ∧ Fin.init v ∈ Peps.extremePoints ℚ ∧
          ∃ (W : Finset (Fin m)) (hW : IsBasis A W),
            basicSol A b W hW ∈ polyhedron A b ∧
            ∀ x ∈ polyhedron A b, c ⬝ᵥ basicSol A b W hW ≤ c ⬝ᵥ x) ∧
        rockBitSize A_fin a_fin b_fin + vecBitSize c_fin ≤ 10 ^ 25 * (φ + ψc + 1) ^ 20
  -- Literal Crooked Prism Refutation: Witness over a bounded simple 1D rock refuting the
  -- literal paper inequality y - z/3 ≤ 1 against repaired y + z/3 ≤ 1.
  crooked_prism_literal_refutation :
    ∃ (A_ex : Matrix (Fin 2) (Fin 1) ℚ) (a_ex b_ex : Fin 2 → ℚ) (c_ex : Fin 1 → ℚ),
      let Q_ex := rockPolyhedron A_ex a_ex b_ex
      let Q_lit : Set (Fin 3 → ℚ) :=
        {u | Fin.init u ∈ Q_ex ∧ (Fin.init u) (Fin.last 1) / 3 ≤ u (Fin.last 2) ∧
          u (Fin.last 2) - (Fin.init u) (Fin.last 1) / 3 ≤ 1}
      let t_lit : Fin 3 → ℚ := Fin.snoc (Fin.snoc ![1 / 2] 1) (4 / 3)
      let w_target : Fin 3 → ℚ := Fin.snoc (Fin.snoc ![1] 0) 1
      let c_y := 6 * l1Norm c_ex * (2 : ℚ) ^ (8 * rockBitSize A_ex a_ex b_ex) + 1
      let c_hat := Fin.snoc (Fin.snoc c_ex 0) c_y
      t_lit ∈ Q_lit ∧ w_target ∈ Q_lit ∧
      c_hat ⬝ᵥ w_target < c_hat ⬝ᵥ t_lit ∧
      (∀ p : List (Fin 3 → ℚ), IsPolyWalk Q_lit t_lit w_target p →
        ¬ p.IsChain (fun a b => PolyEdge Q_lit a b ∧ c_hat ⬝ᵥ a < c_hat ⬝ᵥ b))
  -- Theorem 6.1 (Generic Crooked Prism Monotone Lifting): Every bounded simple rock
  -- extension lifts via repaired crookedPrism A a b to a simple polytope of diameter ≤ Δ + 1
  -- with monotone edge paths of length ≤ 2 * L + 3 from every base-layer vertex to (w*, 0, 1).
  thm6_1 :
    ∀ {m d : ℕ} (_hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (a b : Fin m → ℚ),
      IsBoundedPoly (rockPolyhedron A a b) →
      IsSimpleHSystem (rockMatrix A a) (rockRhs b) →
      (∃ (oq : Fin (d + 1) → ℚ) (rq : ℚ), 0 < rq ∧ sqBall rq oq ⊆ rockPolyhedron A a b) →
      (∀ v ∈ rockPolyhedron A a b, v (Fin.last d) ≤ 1) →
      (∀ v ∈ rockPolyhedron A a b, Fin.init v ∈ polyhedron A b) →
      ∀ {Δ L : ℕ}, PolyDiamLe (rockPolyhedron A a b) Δ →
      ∀ {top : Fin (d + 1) → ℚ}, top ∈ (rockPolyhedron A a b).extremePoints ℚ →
      (∀ v ∈ (rockPolyhedron A a b).extremePoints ℚ, v (Fin.last d) ≠ 0 →
        ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk (rockPolyhedron A a b) v top p ∧
          p.length - 1 ≤ L) →
      let Q := rockPolyhedron A a b
      let Q_hat := crookedPrism A a b
      IsSimplePolytope Q_hat ∧ IsBoundedPoly Q_hat ∧ PolyDiamLe Q_hat (Δ + 1) ∧
      sysBitSize (crookedPrismMat A a) (crookedPrismRhs b) ≤ 4 * rockBitSize A a b + 30 ∧
      (∀ u ∈ Q_hat, Fin.init (Fin.init u) ∈ polyhedron A b) ∧
      (∀ x ∈ polyhedron A b, Fin.snoc (Fin.snoc x 0) 0 ∈ Q_hat) ∧
      ∀ (c : Fin d → ℚ) {w_opt : Fin d → ℚ},
        w_opt ∈ (polyhedron A b).extremePoints ℚ → (∀ x ∈ polyhedron A b, c ⬝ᵥ x ≤ c ⬝ᵥ w_opt) →
        let φ_Q := rockBitSize A a b
        let c_y := 6 * l1Norm c * (2 : ℚ) ^ (8 * φ_Q) + 1
        let c_hat : Fin (d + 2) → ℚ := Fin.snoc (Fin.snoc c 0) c_y
        let w1 : Fin (d + 2) → ℚ := Fin.snoc (Fin.snoc w_opt 0) 1
        w1 ∈ Q_hat.extremePoints ℚ ∧
        (∀ u ∈ Q_hat, c_hat ⬝ᵥ u ≤ c_hat ⬝ᵥ w1) ∧
        ∀ v ∈ Q.extremePoints ℚ,
          ∃ p : List (Fin (d + 2) → ℚ),
            IsPolyWalk Q_hat (Fin.snoc v (v (Fin.last d) / 3)) w1 p ∧
            p.IsChain (fun p1 p2 => PolyEdge Q_hat p1 p2 ∧ c_hat ⬝ᵥ p1 < c_hat ⬝ᵥ p2) ∧
            p.length - 1 ≤ 2 * L + 3
  -- Theorem 6.2 (Monotone Simplex LP Solver): Every strong-form rational LP admits a
  -- strongly polynomial simple (d + 2)-dimensional crooked-prism extension whose global optimum
  -- recovers an optimal basis of (A, b, c) and is reached from every base-layer vertex in at
  -- most 2 * (m + 1 - (d + 1)) + 3 strictly increasing edge steps.
  thm6_2 :
    ∀ {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ),
      IsStrongInput A b c →
      ∃ (A_fin : Matrix (Fin (m + 1)) (Fin d) ℚ) (a_fin b_fin : Fin (m + 1) → ℚ)
        (c_hat : Fin (d + 2) → ℚ) (w_opt : Fin d → ℚ) (ϵ : ℚ)
        (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ),
        let Q := rockPolyhedron A_fin a_fin b_fin
        let Q_hat := crookedPrism A_fin a_fin b_fin
        let Peps := polyhedron (intMatrixToRat A_int) (bEps (intVecToRat b_int) ϵ)
        let φ := sysBitSize A b
        let ψc := vecBitSize c
        polyhedron (intMatrixToRat A_int) (intVecToRat b_int) = polyhedron A b ∧
        polyhedron A_fin b_fin = Peps ∧
        IsSimplePolytope Q_hat ∧ IsBoundedPoly Q_hat ∧
        PolyDiamLe Q_hat (2 * (m + 1 - d) + 1) ∧
        (∀ u ∈ Q_hat, Fin.init (Fin.init u) ∈ Peps) ∧
        (∀ x ∈ Peps, Fin.snoc (Fin.snoc x 0) 0 ∈ Q_hat) ∧
        Fin.snoc (Fin.snoc w_opt 0) 1 ∈ Q_hat.extremePoints ℚ ∧
        (∀ u ∈ Q_hat, c_hat ⬝ᵥ u ≤ c_hat ⬝ᵥ Fin.snoc (Fin.snoc w_opt 0) 1) ∧
        (∃ (W : Finset (Fin m)) (hW : IsBasis A W),
          basicSol A b W hW ∈ polyhedron A b ∧
          ∀ x ∈ polyhedron A b, c ⬝ᵥ basicSol A b W hW ≤ c ⬝ᵥ x) ∧
        (∀ v ∈ Q.extremePoints ℚ,
          ∃ p : List (Fin (d + 2) → ℚ),
            IsPolyWalk Q_hat (Fin.snoc v (v (Fin.last d) / 3)) (Fin.snoc (Fin.snoc w_opt 0) 1) p ∧
            p.IsChain (fun p1 p2 => PolyEdge Q_hat p1 p2 ∧ c_hat ⬝ᵥ p1 < c_hat ⬝ᵥ p2) ∧
            p.length - 1 ≤ 2 * (m + 1 - (d + 1)) + 3) ∧
        sysBitSize (crookedPrismMat A_fin a_fin) (crookedPrismRhs b_fin) + vecBitSize c_hat ≤
          10 ^ 27 * (φ + ψc + 1) ^ 20

/-- Canonical verified instance of `KaibelKukharenko24RockPackage` uniting every formalized
theorem, constructive reduction, and counterexample of Kaibel & Kukharenko (2024). -/
theorem kaibelKukharenko24_rock_atlas : KaibelKukharenko24RockPackage where
  thm2_7 := fun hd A b hs o ϵ hϵ hball => theorem2_7 hd A b hs o ϵ hϵ hball
  cor2_8 := fun hd A b ht hbnd o ϵ hϵ hball => corollary2_8 hd A b ht hbnd o ϵ hϵ hball
  thm3_1 := fun A b hs o ϵ hϵ hball => theorem3_1 A b hs o ϵ hϵ hball
  cor3_2 := fun A b ht hbnd o ϵ hϵ hball => corollary3_2 A b ht hbnd o ϵ hϵ hball
  thm4_1 := fun hd A b hnd I hI hbnd o ϵ hϵ hball => theorem4_1 hd A b hnd I hI hbnd o ϵ hϵ hball
  thm4_1_witness := fun hd A b hnd I hI hbnd o ϵ hϵ hball =>
    theorem4_1_witness hd A b hnd I hI hbnd o ϵ hϵ hball
  eq6_counterexample := eq6_4d_counterexample
  lem5_4 := fun hd A_int b_int c_int hc hp _ hϵ hle => lemma5_4 hd A_int b_int c_int hc hp hϵ hle
  interior_sign_witness := fun hd A b hnd U hU hv => alg50_interior_sign_witness hd A b hnd U hU hv
  simplex_ineq_counterexample := alg50_simplex_ineq_counterexample
  thm5_1 := fun hd A b hnd hne hbnd => theorem5_1 hd A b hnd hne hbnd
  thm5_3 := fun hd A b c => theorem5_3 hd A b c
  thm5_8 := fun A b c hs => theorem5_8 A b c hs
  crooked_prism_literal_refutation := crookedPrism_literal_y_minus_refutation
  thm6_1 := fun hd A a b hbnd hs hball hz hp => theorem6_1 hd A a b hbnd hs hball hz hp
  thm6_2 := fun A b c hs => theorem6_2 A b c hs

-- ================================================================================================
-- Schrijver Facet-Size and Vertex-Size Bridges (RationalPolyhedronBitSizeCore)
-- ================================================================================================

/-- Every rational system `(A, b)` witnesses `sysBitSize A b ∈ facetSizeSet (polyhedron A b)`
and therefore `facetSize (polyhedron A b) ≤ sysBitSize A b`. -/
theorem kk24_sysBitSize_mem_facetSizeSet {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    sysBitSize A b ∈ facetSizeSet (polyhedron A b) ∧
      facetSize (polyhedron A b) ≤ sysBitSize A b :=
  have hmem : sysBitSize A b ∈ facetSizeSet (polyhedron A b) :=
    ⟨(dim_le_sysBitSize A b).2, m, A, b, rfl, fun i => ineqBitSize_le_sysBitSize A b i⟩
  ⟨hmem, Nat.sInf_le hmem⟩

/-- Every rock extension `rockPolyhedron A a b` is a rational polyhedron whose Schrijver
`facetSize` is bounded above by `rockBitSize A a b`. -/
theorem kk24_rock_facetSize_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (a b : Fin m → ℚ) :
    IsRationalPolyhedron (rockPolyhedron A a b) ∧
      rockBitSize A a b ∈ facetSizeSet (rockPolyhedron A a b) ∧
      facetSize (rockPolyhedron A a b) ≤ rockBitSize A a b :=
  let h := kk24_sysBitSize_mem_facetSizeSet (rockMatrix A a) (rockRhs b)
  ⟨⟨m + 1, rockMatrix A a, rockRhs b, rfl⟩, h.1, h.2⟩

/-- Every repaired crooked prism `crookedPrism A a b` is a rational polyhedron whose Schrijver
`facetSize` is bounded above by `sysBitSize (crookedPrismMat A a) (crookedPrismRhs b)`. -/
theorem kk24_crookedPrism_facetSize_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (a b : Fin m → ℚ) :
    IsRationalPolyhedron (crookedPrism A a b) ∧
      sysBitSize (crookedPrismMat A a) (crookedPrismRhs b) ∈ facetSizeSet (crookedPrism A a b) ∧
      facetSize (crookedPrism A a b) ≤ sysBitSize (crookedPrismMat A a) (crookedPrismRhs b) :=
  let h := kk24_sysBitSize_mem_facetSizeSet (crookedPrismMat A a) (crookedPrismRhs b)
  ⟨⟨m + 3, crookedPrismMat A a, crookedPrismRhs b, rfl⟩, h.1, h.2⟩

/-- **Schrijver V-representation bridge for rock extensions:** Any rock extension
`rockPolyhedron A a b` admits a Minkowski–Weyl representation with rational vertices and
integral extreme rays of bit-size bounded by `4 * (d + 1) ^ 2 * facetSize (rockPolyhedron A a b)`
(and hence at most `4 * (d + 1) ^ 2 * rockBitSize A a b`). -/
theorem kk24_rock_schrijver_vrep_bridge {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (a b : Fin m → ℚ) :
    IsRationalPolyhedron (rockPolyhedron A a b) ∧
      ∃ (k l : ℕ) (x : Fin k → Fin (d + 1) → ℚ) (y : Fin l → Fin (d + 1) → ℤ),
        rockPolyhedron A a b = convexHull ℚ (Set.range x) +
            (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin (d + 1) → ℚ)) ∧
          (∀ i : Fin k, vecBitSize (x i) ≤ 4 * (d + 1) ^ 2 * facetSize (rockPolyhedron A a b)) ∧
          (∀ j : Fin l,
            vecBitSize (intVecToRat (y j)) ≤ 4 * (d + 1) ^ 2 * facetSize (rockPolyhedron A a b)) ∧
          (∀ j : Fin l, ∀ z ∈ rockPolyhedron A a b, z + intVecToRat (y j) ∈ rockPolyhedron A a b) :=
  let hrat : IsRationalPolyhedron (rockPolyhedron A a b) := ⟨m + 1, rockMatrix A a, rockRhs b, rfl⟩
  ⟨hrat, schrijver_rational_vrep_bitSize_bound (isLeast_facetSize hrat).1⟩

/-- **Schrijver `vertexSizeSet` bridge for non-integral rock extensions:** Whenever
`rockPolyhedron A a b` is not an integer polyhedron, the Schrijver bound
`4 * (d + 1) ^ 2 * facetSize (rockPolyhedron A a b)` lies in `vertexSizeSet`, giving
`vertexSize (rockPolyhedron A a b) ≤ 4 * (d + 1) ^ 2 * facetSize (rockPolyhedron A a b)`. -/
theorem kk24_rock_vertexSize_of_nonInteger {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (a b : Fin m → ℚ) (hnot : ¬ IsIntegerPolyhedron (rockPolyhedron A a b)) :
    let Q := rockPolyhedron A a b
    (4 * (d + 1) ^ 2 * facetSize Q ∈ vertexSizeSet Q) ∧
      vertexSize Q ≤ 4 * (d + 1) ^ 2 * facetSize Q := by
  intro Q
  have hrat : IsRationalPolyhedron Q := ⟨m + 1, rockMatrix A a, rockRhs b, rfl⟩
  have hleast := isLeast_facetSize hrat
  have hd_le_φ : d + 1 ≤ facetSize Q := hleast.1.1
  have hd_le_bound : d + 1 ≤ 4 * (d + 1) ^ 2 * facetSize Q :=
    le_trans hd_le_φ (Nat.le_mul_of_pos_left (facetSize Q) (by positivity))
  obtain ⟨k, l, x, y, hMW, hx_bit, hy_bit, _⟩ := schrijver_rational_vrep_bitSize_bound hleast.1
  have hv_mem : 4 * (d + 1) ^ 2 * facetSize Q ∈ vertexSizeSet Q :=
    ⟨hd_le_bound, k, l, x, fun j => intVecToRat (y j), hMW, hx_bit, hy_bit,
      fun hint => absurd hint hnot⟩
  exact ⟨hv_mem, Nat.sInf_le hv_mem⟩

/-- **Schrijver H-representation bridge from V-representations:** Re-export of
`schrijver_vrep_to_hrep_bitSize_bound` connecting explicit V-representations to
`IsRationalPolyhedron` and `facetSize`. -/
theorem kk24_vrep_to_hrep_facetSize_bridge {n k l : ℕ}
    (x : Fin k → Fin n → ℚ) (y : Fin l → Fin n → ℚ) (ψ : ℕ) (hψ : n ≤ ψ)
    (hx : ∀ i : Fin k, vecBitSize (x i) ≤ ψ) (hy : ∀ j : Fin l, vecBitSize (y j) ≤ ψ) :
    let P := convexHull ℚ (Set.range x) +
      (PointedCone.hull ℚ (Set.range y) : Set (Fin n → ℚ))
    IsRationalPolyhedron P ∧ (0 < k → facetSize P ≤ 4 * n ^ 2 * ψ) ∧
      (k = 0 → facetSize P ≤ 2 * n + 3) :=
  schrijver_vrep_to_hrep_bitSize_bound x y ψ hψ hx hy

/-- **Theorem 5.1 Schrijver Bridge:** Any bounded nonempty nondegenerate rational polytope
`polyhedron A b` (`1 ≤ d`) admits a simple linear-diameter rock extension `Q` with
`IsRationalPolyhedron Q`, `facetSize Q ≤ 10 ^ 8 * (sysBitSize A b + 1) ^ 5`, and a Schrijver
Minkowski–Weyl representation bounded by `4 * (d + 1) ^ 2 * facetSize Q`. -/
theorem kk24_thm5_1_schrijver_bridge {m d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (hnd : IsNonDegenerateSystem A b) (hne : (polyhedron A b).Nonempty)
    (hbnd : IsBoundedPoly (polyhedron A b)) :
    ∃ (a : Fin (m + 1) → ℚ) (A_aug : Matrix (Fin (m + 1)) (Fin d) ℚ) (b_aug : Fin (m + 1) → ℚ),
      let Q := rockPolyhedron A_aug a b_aug
      polyhedron A_aug b_aug = polyhedron A b ∧
      IsSimplePolytope Q ∧ PolyDiamLe Q (2 * (m + 1 - d)) ∧
      IsRationalPolyhedron Q ∧
      facetSize Q ≤ 10 ^ 8 * (sysBitSize A b + 1) ^ 5 ∧
      (∃ (k l : ℕ) (x : Fin k → Fin (d + 1) → ℚ) (y : Fin l → Fin (d + 1) → ℤ),
        Q = convexHull ℚ (Set.range x) +
            (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin (d + 1) → ℚ)) ∧
          (∀ i : Fin k, vecBitSize (x i) ≤ 4 * (d + 1) ^ 2 * facetSize Q) ∧
          (∀ j : Fin l, vecBitSize (intVecToRat (y j)) ≤ 4 * (d + 1) ^ 2 * facetSize Q)) := by
  obtain ⟨a, A_aug, b_aug, _, hpoly, _, hsimp, _, _, hdiam, _, _, _, _, _, hbit⟩ :=
    theorem5_1 hd A b hnd hne hbnd
  obtain ⟨hrat, _, hfacet_le⟩ := kk24_rock_facetSize_le A_aug a b_aug
  obtain ⟨_, k, l, x, y, hMW, hx, hy, _⟩ := kk24_rock_schrijver_vrep_bridge A_aug a b_aug
  exact ⟨a, A_aug, b_aug, hpoly, hsimp, hdiam, hrat, le_trans hfacet_le hbit,
    ⟨k, l, x, y, hMW, hx, hy⟩⟩

/-- **Theorem 6.2 Schrijver Bridge:** Any strong-form rational LP `(A, b, c)` admits a simple
crooked-prism extension `Q_hat` in dimension `d + 2` with `IsRationalPolyhedron Q_hat`,
`facetSize Q_hat ≤ 10 ^ 27 * (sysBitSize A b + vecBitSize c + 1) ^ 20`, monotone-path length
`≤ 2 * (m + 1 - (d + 1)) + 3`, and a Schrijver V-representation bounded by
`4 * (d + 2) ^ 2 * facetSize Q_hat`. -/
theorem kk24_thm6_2_schrijver_bridge {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (c : Fin d → ℚ) (hstrong : IsStrongInput A b c) :
    ∃ (A_fin : Matrix (Fin (m + 1)) (Fin d) ℚ) (a_fin b_fin : Fin (m + 1) → ℚ),
      let Q_hat := crookedPrism A_fin a_fin b_fin
      IsSimplePolytope Q_hat ∧ IsBoundedPoly Q_hat ∧
      PolyDiamLe Q_hat (2 * (m + 1 - d) + 1) ∧
      IsRationalPolyhedron Q_hat ∧
      facetSize Q_hat ≤ 10 ^ 27 * (sysBitSize A b + vecBitSize c + 1) ^ 20 ∧
      (∃ (k l : ℕ) (x : Fin k → Fin (d + 2) → ℚ) (y : Fin l → Fin (d + 2) → ℤ),
        Q_hat = convexHull ℚ (Set.range x) +
            (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin (d + 2) → ℚ)) ∧
          (∀ i : Fin k, vecBitSize (x i) ≤ 4 * (d + 2) ^ 2 * facetSize Q_hat) ∧
          (∀ j : Fin l, vecBitSize (intVecToRat (y j)) ≤ 4 * (d + 2) ^ 2 * facetSize Q_hat)) := by
  obtain ⟨A_fin, a_fin, b_fin, _, _, _, _, _, _, _, hsimp, hbnd, hdiam, _, _, _, _, _, _, hbit⟩ :=
    theorem6_2 A b c hstrong
  obtain ⟨hrat, _, hfacet_le⟩ := kk24_crookedPrism_facetSize_le A_fin a_fin b_fin
  obtain ⟨k, l, x, y, hMW, hx, hy, _⟩ :=
    schrijver_rational_vrep_bitSize_bound (isLeast_facetSize hrat).1
  have hbit_cp : sysBitSize (crookedPrismMat A_fin a_fin) (crookedPrismRhs b_fin) ≤
      10 ^ 27 * (sysBitSize A b + vecBitSize c + 1) ^ 20 := Nat.le_trans (Nat.le_add_right _ _) hbit
  exact ⟨A_fin, a_fin, b_fin, hsimp, hbnd, hdiam, hrat, le_trans hfacet_le hbit_cp,
    ⟨k, l, x, y, hMW, hx, hy⟩⟩

end PNP.KaibelKukharenko24RockAtlas
