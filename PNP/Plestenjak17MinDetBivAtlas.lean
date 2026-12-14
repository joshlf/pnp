/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Plestenjak17MinimalDetRepTheorem
import PNP.Plestenjak17TriangularPencilAlg

/-!
# Plestenjak (2017) Minimal Determinantal Representations of Bivariate Polynomials — Master Atlas

This atlas module unifies the complete algebraic core of Bor Plestenjak, *"Minimal determinantal
representations of bivariate polynomials"*, *Linear Algebra and its Applications* **533** (2017),
pp. 338–357 (`doi:10.1016/j.laa.2017.07.013`, `arXiv:1607.03969`), across all four modules:

- `PNP.Plestenjak17BivDetTransformCore`: homogenization/dehomogenization, `GL₃(K)` projective
  action preserving `HasDetRep`, inline elementary proof of **Theorem 1** (generic separable line
  characterization of square-free bivariate polynomials, replacing Bertini/Bézout), preliminary
  shear achieving `p_{0,n} = p_{0,n-1} = 0` with `n - 1` simple nonzero roots, and clean bridges to
  `PNP.CaiChenLiCharNe2HessianCore` (`AffineDetRep`, `HasDetRep`) and
  `PNP.AlgebraicNaturalProofsCore` (`expSum`, `monomialDim`).
- `PNP.Plestenjak17TriangularPencilAlg`: unit-lower-triangular pencil determinant identity
  (Eqs. `(11)–(13)`), repaired banded lower-triangular Haar basis **Lemma 2** (extended to
  `1 ≤ k ≤ n - 1`, covering `k = 2, ..., n - 1` and the omitted `k = n - 1` boundary `[Plest17-E2]`),
  repaired constructive **Algorithm 3** over any field containing the `n - 1` simple roots
  (fixing Line 14's `k = n - 1` overwrite defect `[Plest17-E3]`), and **Remark 4** (zero-root
  placement `ξ_{n-1} = 0` plus `ξ₁ = 0` obstruction `[Plest17-E4]`).
- `PNP.Plestenjak17MinimalDetRepTheorem`: block-diagonal multiplicativity, sharp degree lower bound
  `f.totalDegree ≤ m`, Section 5 square-free & irreducible factorization, universal `n × n` minimal
  determinantal representation for **every** bivariate polynomial of degree `n ≥ 1` over any
  algebraically closed field of characteristic `0`, exact minimal determinantal complexity
  **`dc_K(p) = deg(p)`**, repaired rational **Example 5** (`5 × 5`, fixing the printed `γ₂ = +3`
  sign error `[Plest17-E1]`), and repaired symbolic **Section 5 uniform `7 × 7` pencil** over any
  commutative ring (fixing `c₂₂ → p₂₂` `[Plest17-E5]`).

This file contains zero direct `import Mathlib.*` lines.
-/

set_option autoImplicit false

namespace PNP.Plestenjak17MinDetBivAtlas

open PNP.CaiChenLiCharNe2HessianCore (AffineDetRep HasDetRep)
open PNP.AlgebraicNaturalProofsCore (expSum monomialDim)
open PNP.Plestenjak17BivDetTransformCore
open PNP.Plestenjak17TriangularPencilAlg
open PNP.Plestenjak17MinimalDetRepTheorem

/-- Master theorem bundle for Plestenjak (2017), *Minimal determinantal representations of bivariate
polynomials* (*Linear Algebra Appl.* **533**, 2017, pp. 338–357), capturing the full algebraic core
(Sections 1–5), inline Theorem 1, repaired Lemma 2 and Algorithm 3, Remark 4, exact minimal
determinantal complexity `dc_K(p) = deg(p)`, Example 5, Section 5's uniform `7 × 7` pencil, and all
five verified errata repairs (`[Plest17-E1..E5]`). -/
structure Plestenjak17MinDetBivPackage : Prop where
  -- Anchor bridge to `AlgebraicNaturalProofsCore`: `2 * monomialDim 2 d = (d + 1) * (d + 2)`.
  biv_monomialDim_bridge :
    ∀ d : ℕ, 2 * monomialDim 2 d = (d + 1) * (d + 2)
  -- Anchor bridge to `AlgebraicNaturalProofsCore`: `expSum (bivExp i j) = i + j`.
  biv_expSum_bridge :
    ∀ i j : ℕ, expSum (bivExp i j) = i + j
  -- Homogenization equivalence between affine and homogeneous determinantal representations.
  hom_detRep_equiv :
    ∀ {R : Type} [CommRing R] {n : ℕ} {p : MvPolynomial (Fin 2) R},
      p.totalDegree ≤ n → (HasDetRep R p n ↔ HasHomDetRep R (homogenize n p) n)
  -- `GL₃(R)` invariance transporting determinantal representations under projective changes.
  gl3_detRep_transport :
    ∀ {R : Type} [CommRing R] {n : ℕ} {p : MvPolynomial (Fin 2) R},
      p.totalDegree ≤ n → ∀ T : Matrix (Fin 3) (Fin 3) R, IsUnit T.det →
        HasDetRep R (dehomogenize (homLinSubst T (homogenize n p))) n → HasDetRep R p n
  -- Theorem 1 (inline elementary proof over any char-0 field): `p` is square-free iff a
  -- Zariski-open family of projective lines meets `p_h = 0` in `n` distinct simple points.
  theorem1_generic_line :
    ∀ {K : Type} [Field K] [CharZero K] {n : ℕ} {p : MvPolynomial (Fin 2) K},
      1 ≤ n → p.totalDegree = n →
      (Squarefree p ↔
        ∃ Ψ : MvPolynomial (Fin 3) K, Ψ ≠ 0 ∧
          ∀ α β γ : K, MvPolynomial.eval ![α, β, γ] Ψ ≠ 0 →
            (restrictToProjLine α β γ (homogenize n p)).natDegree = n ∧
            (restrictToProjLine α β γ (homogenize n p)).Separable)
  -- Section 3 Preprocessing: every square-free degree-`n` bivariate polynomial over an
  -- algebraically closed char-0 field transforms via `GL₃(K)` to satisfy `p_{0,n} = p_{0,n-1} = 0`
  -- with `n - 1` simple nonzero roots.
  sec3_preprocess :
    ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ} {p : MvPolynomial (Fin 2) K},
      1 ≤ n → p.totalDegree = n → Squarefree p →
      ∃ (T : Matrix (Fin 3) (Fin 3) K) (ξ' : Fin (n - 1) → K),
        IsUnit T.det ∧
        let pT := dehomogenize (homLinSubst T (homogenize n p))
        pT.totalDegree = n ∧ bivCoeff pT n 0 ≠ 0 ∧
        bivCoeff pT 0 n = 0 ∧ bivCoeff pT 0 (n - 1) = 0 ∧
        Function.Injective ξ' ∧ (∀ i : Fin (n - 1), ξ' i ≠ 0) ∧
        MvPolynomial.homogeneousComponent n pT =
          MvPolynomial.C (bivCoeff pT n 0) * bivX *
            ∏ i : Fin (n - 1), (bivX - MvPolynomial.C (ξ' i) * bivY) ∧
        (HasDetRep K pT n → HasDetRep K p n)
  -- Unit-Lower-Triangular Pencil Identity (Eqs. (11)-(13)): over any commutative ring `R`,
  -- `det (pencilMatrix P) = pencilDetPoly P`.
  pencil_det_identity :
    ∀ {R : Type} [CommRing R] {n : ℕ}, 2 ≤ n → ∀ P : PencilData R n,
      (pencilMatrix P).det = pencilDetPoly P
  -- Repaired Lemma 2 (`[Plest17-E2]`): for all `1 ≤ k ≤ n - 1` (including `k = n - 1`), the
  -- banded lower-triangular Haar evaluation matrix is nonsingular and `wPoly ξ k` forms a basis of
  -- polynomials of degree `< n - k` solved by `forwardSolve`.
  repaired_lemma2_haar :
    ∀ {K : Type} [Field K] {n : ℕ} {ξ : Fin (n - 1) → K}, Function.Injective ξ →
      ∀ {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1),
        (haarEvalMatrix ξ hk1 hkn).det ≠ 0 ∧
        (∀ g : Polynomial K, g.natDegree < n - k →
          let β := forwardSolve (haarEvalMatrix ξ hk1 hkn) (fun r => g.eval (ξ ⟨r.val, by omega⟩))
          g = ∑ l : Fin (n - k), Polynomial.C (β l) * wPoly ξ k l) ∧
        (∀ c : Fin (n - k) → K,
          (∑ l : Fin (n - k), Polynomial.C (c l) * wPoly ξ k l) = 0 → c = 0)
  -- Lemma 2 Boundary Verification (`k = n - 1`, `[Plest17-E2]`): `wPoly ξ (n - 1) 0 = 1` and
  -- the `1 × 1` Haar matrix is `[1]`.
  lemma2_boundary :
    ∀ {K : Type} [CommRing K] {n : ℕ} (hn : 2 ≤ n) (ξ : Fin (n - 1) → K),
      wPoly ξ (n - 1) ⟨0, by omega⟩ = 1 ∧
        haarEvalMatrix ξ (by omega : 1 ≤ n - 1) le_rfl ⟨0, by omega⟩ ⟨0, by omega⟩ = 1
  -- Repaired Algorithm 3 (`[Plest17-E3]`): constructive `n × n` pencil correctness over ANY
  -- field `K` containing the `n - 1` simple roots (with Remark 4 allowing `ξ_{n-1} = 0`).
  repaired_algorithm3 :
    ∀ {K : Type} [Field K] {n : ℕ} (inp : Alg3Input K n),
      (pencilMatrix (alg3PencilData inp)).det = inp.p ∧ HasDetRep K inp.p n
  -- Algorithm 3 Line 14 Discrepancy Witness (`[Plest17-E3]`): overwriting `α_{n-1,n-1}` with
  -- `1` perturbs the pencil determinant by `p_{n,0} (1 - α_{n-1,n-1}) x²`.
  erratum_e3_line14 :
    ∀ {R : Type} [CommRing R] {n : ℕ}, 2 ≤ n → ∀ P : PencilData R n,
      let P_bug : PencilData R n :=
        { P with α := fun j ℓ => if j = n - 1 ∧ ℓ = n - 1 then 1 else P.α j ℓ }
      (pencilMatrix P_bug).det - (pencilMatrix P).det =
        MvPolynomial.C (P.pTop * (1 - P.α (n - 1) (n - 1))) * bivX ^ 2
  -- Remark 4 Ordering Guard (`[Plest17-E4]`): placing a zero root at `ξ₁ = 0` (`n ≥ 3`)
  -- forces `bivCoeff (q^{(k)}_{n-k}) 0 (n - k) = 0` at every stage `2 ≤ k ≤ n - 1`.
  remark4_zero_root_guard :
    ∀ {K : Type} [Field K] {n : ℕ} (hn : 3 ≤ n)
      {ξ : Fin (n - 1) → K}, ξ ⟨0, by omega⟩ = 0 →
      ∀ {α β : ℕ → ℕ → K} {k : ℕ}, 2 ≤ k → k ≤ n - 1 →
      (∀ j (hj1 : 1 ≤ j) (hjn : j ≤ n - 1), α j 1 = 1 ∧ β j 1 = -ξ ⟨j - 1, by omega⟩) →
      bivCoeff (qPolyStage α β k (n - k)) 0 (n - k) = 0
  -- Block-Diagonal Multiplicativity & Sharp Degree Lower Bound (Dixon LB): `HasDetRep` is
  -- multiplicative with additive size, and `HasDetRep R f m → f.totalDegree ≤ m`.
  block_diag_and_degree_lb :
    (∀ {R : Type} [CommRing R] {σ : Type} [Fintype σ]
      {f g : MvPolynomial σ R} {m n : ℕ},
      HasDetRep R f m → HasDetRep R g n → HasDetRep R (f * g) (m + n)) ∧
    (∀ {R : Type} [CommRing R] {σ : Type} [Fintype σ] {f : MvPolynomial σ R} {m : ℕ},
      HasDetRep R f m → f.totalDegree ≤ m)
  -- Section 5 Square-Free & Irreducible Factorization: every bivariate polynomial of degree
  -- `≥ 1` over any field `K` factors into irreducibles (hence square-free) with matching degree sum.
  sec5_ufd_factorization :
    ∀ {K : Type} [Field K] (p : MvPolynomial (Fin 2) K), 1 ≤ p.totalDegree →
      ∃ fs : List (MvPolynomial (Fin 2) K),
        (∀ f ∈ fs, Irreducible f ∧ Squarefree f ∧ 1 ≤ f.totalDegree) ∧
        fs.prod = p ∧
        (fs.map MvPolynomial.totalDegree).sum = p.totalDegree
  -- Universal Exact Minimal Determinantal Complexity (`dc_K(p) = deg(p)`): over any
  -- algebraically closed field `K` of characteristic `0`, EVERY bivariate polynomial `p` of degree
  -- `n ≥ 1` has exact minimal determinantal complexity `detComplexity K p = p.totalDegree`.
  exact_bivariate_detComplexity :
    ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {p : MvPolynomial (Fin 2) K},
      1 ≤ p.totalDegree →
      IsLeast {m : ℕ | HasDetRep K p m} p.totalDegree ∧ detComplexity K p = p.totalDegree
  -- Constant-Polynomial Boundary: `detComplexity R 1 = 0` and `detComplexity R (C c) = 1`
  -- for `c ≠ 1`.
  constant_detComplexity :
    ∀ {R : Type} [CommRing R] {σ : Type} [Fintype σ],
      detComplexity R (1 : MvPolynomial σ R) = 0 ∧
      ∀ c : R, c ≠ 1 → detComplexity R (MvPolynomial.C c : MvPolynomial σ R) = 1
  -- Repaired Example 5 (`5 × 5` over `ℚ`) & Erratum Witness (`[Plest17-E1]`): repaired
  -- `γ₂ = -3` reproduces `ex5Poly` identically (as does `alg3PencilData ex5Input`), while printed
  -- `γ₂ = +3` differs by `6 (x² + 3 x y + 2 y² + x + y) ≠ 0`.
  example5_verified_and_e1 :
    (pencilMatrix ex5RepairedPencil).det = ex5Poly ∧
    (pencilMatrix (alg3PencilData ex5Input)).det = ex5Poly ∧
    HasDetRep ℚ ex5Poly 5 ∧
    (pencilMatrix ex5PrintedPencil).det - ex5Poly =
      6 * (bivX ^ 2 + 3 * bivX * bivY + 2 * bivY ^ 2 + bivX + bivY) ∧
    (pencilMatrix ex5PrintedPencil).det ≠ ex5Poly
  -- Repaired Section 5 Uniform `7 × 7` Pencil & Erratum Witness (`[Plest17-E5]`): every
  -- degree-`≤ 4` bivariate polynomial over ANY commutative ring `R` has a uniform `7 × 7`
  -- representation, and replacing `p₂₂` by `c₂₂` perturbs `det` by `(c₂₂ - p₂₂) x² y²`.
  sec5_uniform7x7_and_e5 :
    (∀ {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R}, p.totalDegree ≤ 4 → HasDetRep R p 7) ∧
    (∀ {R : Type} [CommRing R] (c : ℕ → ℕ → R) (c22 : R),
      (sec5Uniform7x7Printed c c22).det - (sec5Uniform7x7 c).det =
        MvPolynomial.C (c22 - c 2 2) * bivX ^ 2 * bivY ^ 2)

/-- Master certificate instantiating `Plestenjak17MinDetBivPackage` with zero unproven assumptions. -/
theorem plestenjak17_min_det_biv_atlas : Plestenjak17MinDetBivPackage :=
  { biv_monomialDim_bridge := two_mul_monomialDim_biv
    biv_expSum_bridge := expSum_bivExp
    hom_detRep_equiv := fun hdeg => hasDetRep_iff_hasHomDetRep hdeg
    gl3_detRep_transport := fun hdeg T hT hrep => hasDetRep_of_homLinSubst hdeg T hT hrep
    theorem1_generic_line := fun hn hdeg => plestenjak_theorem1_generic_line hn hdeg
    sec3_preprocess := fun hn hdeg hsq => plestenjak_sec3_preprocess hn hdeg hsq
    pencil_det_identity := fun hn P => det_pencilMatrix hn P
    repaired_lemma2_haar := by
      intro K _ n ξ hinj k hk1 hkn
      exact ⟨haarEvalMatrix_det_ne_zero hinj hk1 hkn,
        (plestenjak_lemma2_haar_basis hinj hk1 hkn).1,
        (plestenjak_lemma2_haar_basis hinj hk1 hkn).2⟩
    lemma2_boundary := fun hn ξ => lemma2_boundary_k_eq_n_sub_one hn ξ
    repaired_algorithm3 := fun inp =>
      ⟨plestenjak_algorithm3_det_eq inp, plestenjak_algorithm3_correct inp⟩
    erratum_e3_line14 := fun hn P => plestenjak_e3_line14_discrepancy hn P
    remark4_zero_root_guard := by
      intro K _ n hn ξ hξ0 α β k hk2 hkn hsub1
      exact plestenjak_remark4_first_root_zero_obstruction hn hξ0 hk2 hkn hsub1
    block_diag_and_degree_lb :=
      ⟨fun hf hg => HasDetRep.mul hf hg, fun h => totalDegree_le_of_hasDetRep h⟩
    sec5_ufd_factorization := fun p hp => exists_irreducible_factorization p hp
    exact_bivariate_detComplexity := fun hp => plestenjak_exact_detComplexity hp
    constant_detComplexity := detComplexity_const
    example5_verified_and_e1 :=
      ⟨ex5_repaired_det_eq, ex5_alg3_det_eq, ex5_hasDetRep,
        ex5_erratum_e1_discrepancy.1, ex5_erratum_e1_discrepancy.2⟩
    sec5_uniform7x7_and_e5 :=
      ⟨fun hdeg => sec5Uniform7x7_hasDetRep hdeg,
        fun c c22 => sec5Uniform7x7_e5_perturbation c c22⟩ }

end PNP.Plestenjak17MinDetBivAtlas
