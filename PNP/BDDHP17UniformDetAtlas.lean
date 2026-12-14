/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BDDHP17CartanAndBlokhuisBounds
import PNP.BDDHP17SmallCasesAndMatrixPoly

/-!
# Boralevi–van Doornmalen–Draisma–Hochstenbach–Plestenjak (2017): Uniform Determinantal Atlas

This master atlas unifies the complete algebraic formalization of Sections 2, 4, 5, 6, and 7 of
Ada Boralevi, Jasper van Doornmalen, Jan Draisma, Michiel E. Hochstenbach, and Bor Plestenjak,
*"Uniform determinantal representations"*, *SIAM Journal on Applied Algebra and Geometry* **1**
(2017), pp. 415–441 (`doi:10.1137/16M1085656`, `arXiv:1607.04873`), across all three core modules:

- `PNP.BDDHP17UniformDetCore`: Definitions 2.1–2.2 (`UniformDetRep`, `HasUniformDetRep`,
  `minUniformDetSize`), `SL_N × SL_N` / transpose / `AGL_n` symmetries (Lemma 2.3, Example 2.4),
  constant rank `N - 1` at every point over every field including `𝔽₂` (Lemma 2.5), Jacobi
  cofactor span `F₁ · V ⊇ F_d` (Lemma 2.6), repaired Remark 2.7 (`PolyUniformDetRep`, lower bound
  for polynomial-in-`c` entries `[BDDHP17-E4]`), Cramer-kernel dimension count (`C(n + d, n) ≤
  N² n + N` and Eq. (4.1) `C(n + d, n) ≤ N n + 1`), clean anchor bridges to
  `PNP.AlgebraicNaturalProofsCore`, `PNP.CaiChenLiCharNe2HessianCore`, and
  `PNP.Plestenjak17MinimalDetRepTheorem`, and the unimodular connected-chain engine for Lemma 4.2,
  Propositions 4.3 and 5.2, and explicit triangularization `Q M Z` (for Theorem 7.1 / Example 7.2).
- `PNP.BDDHP17CartanAndBlokhuisBounds`: subspace and monomial forms of Propositions 4.3 and 5.2,
  inline `A_{n-1}` Cartan lattice (`det = n`, exact row-span characterization, correcting the
  type-`A_n` slip `[BDDHP17-E5]`) and sharpness Theorem 4.5 / Example 4.4, bivariate `2d + 1`
  (Example 5.1) and repaired `2d - 1` (Example 5.3 `[BDDHP17-E1]`, with formal refutation of the
  printed `7 × 7` Eq. (5.2) sign error and bridge to `Plestenjak17MinimalDetRepTheorem`), even-`n`
  variable split, Blokhuis's 2-adic bit-splitting fractal `(N*(n, d))² ≤ 36 · 4ⁿ · dⁿ`, and
  unified Theorem 1.3 (`Θ_n(d^{n/2})` law for all `n ≥ 2, d ≥ 1`).
- `PNP.BDDHP17SmallCasesAndMatrixPoly`: inline `2 × 2` and `3 × 3` singular pencil classifications
  valid over every field including `𝔽₂` (`[BDDHP17-E6]`) and exact values `N*(2, 2) = 3`
  (Proposition 6.1) and `N*(3, 2) = 4` (Proposition 6.2); small-degree bounds `N*(n, 2) ≤ n + 1`
  and repaired `N*(n, 3) ≤ 2n + 1` (`[BDDHP17-E2]`); inline Turán `(n, 4, 2)` optimality and
  Example 6.3 (`N*(n, 4) ≤ 3n + 1 + T(n, 4, 2)`); kernel-verified repaired Table 6.2 entries
  (`[BDDHP17-E3]` `(3, 8)` with `y² z²`, plus repaired `(4, 6)` and `(4, 7)`); and Section 7
  matrix-polynomial lifting (Theorem 7.1, Example 7.2 for `2d + 1` and repaired `2d - 1`,
  non-commuting `4 × 4` block counterexample, and repaired Definition 7.3 `[BDDHP17-E6]`).

This file contains zero direct Mathlib imports (it imports only `PNP.*` modules).
-/

set_option autoImplicit false

namespace PNP.BDDHP17UniformDetAtlas

open scoped BigOperators Matrix
open MvPolynomial
open PNP.AlgebraicNaturalProofsCore (expSum monomialDim)
open PNP.CaiChenLiCharNe2HessianCore (HasDetRep)
open PNP.Plestenjak17MinimalDetRepTheorem (detComplexity)
open PNP.BDDHP17UniformDetCore
open PNP.BDDHP17CartanAndBlokhuisBounds
open PNP.BDDHP17SmallCasesAndMatrixPoly

/-- Master theorem bundle for Boralevi–van Doornmalen–Draisma–Hochstenbach–Plestenjak (2017),
*Uniform determinantal representations* (*SIAGA* **1**, 2017, pp. 415–441), covering Sections 2,
4, 5, 6, and 7 together with all six audited errata repairs (`[BDDHP17-E1..E6]`) and anchor
bridges. -/
structure BDDHP17UniformDetPackage : Prop where
  -- Anchor bridges (`AlgebraicNaturalProofsCore`, `CaiChenLiCharNe2HessianCore`,
  -- `Plestenjak17MinimalDetRepTheorem`).
  anchor_monomial_bridges :
    (∀ {n : ℕ} (a : Fin n → ℕ), expSum a = ∑ i, a i) ∧
    (∀ n d : ℕ, monomialDim n d = (n + d).choose n) ∧
    (∀ {K : Type} [CommRing K] {n d N : ℕ}, HasUniformDetRep K n d N →
      ∀ {p : MvPolynomial (Fin n) K}, p.totalDegree ≤ d →
        HasDetRep K p N ∧ detComplexity K p ≤ N)
  -- Lemma 2.5 (constant rank `N - 1` over every field including `𝔽₂`) and Lemma 2.6
  -- (Jacobi cofactor identity `tr(adj(M₀) · M_α) = x^α` and `F₁ · V ⊇ F_d`).
  lemmas_2_5_and_2_6 :
    ∀ {K : Type} [Field K] {n d N : ℕ} (rep : UniformDetRep K n d (Fin N)),
      rep.M0.det = 0 ∧
      (∀ x : Fin n → K, (evalPencil rep.A0 rep.A x).rank = N - 1) ∧
      (∀ {a : Fin n → ℕ}, a ∈ simplex n d → (rep.M0.adjugate * rep.Mc a).trace = xpow K a) ∧
      restrictTotalDegree (Fin n) K d ≤ restrictTotalDegree (Fin n) K 1 * rep.cofactorSpace
  -- Repaired Remark 2.7 (`[BDDHP17-E4]`): polynomial-in-`c` representations obey the same
  -- lower bound `C(n + d, n) ≤ N² n + N` (correcting "upper bound" to "lower bound").
  repaired_remark_2_7 :
    ∀ {K : Type} [Field K] {n d N : ℕ} (rep : PolyUniformDetRep K n d (Fin N)),
      rep.M0.det = 0 ∧
      (∀ {a : Fin n → ℕ}, a ∈ simplex n d → (rep.M0.adjugate * rep.Mc a).trace = xpow K a) ∧
      (n + d).choose n ≤ N ^ 2 * n + N
  -- Example 2.4 (`AGL₂` substitution identity) and Cramer-kernel bounds (`Thm 1.3` LB, Eq. (4.1)).
  cramer_bounds_and_ex24 :
    (∀ {K : Type} [Field K] {n d N : ℕ}, UniformDetRep K n d (Fin N) →
      (n + d).choose n ≤ N ^ 2 * n + N) ∧
    (∀ {K : Type} [Field K] {n d N : ℕ} (rep : UniformDetRep K n d (Fin N)) (i0 : Fin N),
      (∀ j, rep.A0 i0 j = 0) → (∀ m j, rep.A m i0 j = 0) → (n + d).choose n ≤ N * n + 1) ∧
    (∀ {R : Type} [CommRing R] (x y c00 c10 c01 c20 c11 c02 : R),
      Matrix.det !![1 - y, 1, 0; -x, 0, 1;
        c00 + c01 + c02, c01 + c02 + c02 * y + c11 * x, c10 + c11 + c20 * x] =
        c00 + c10 * x + c01 * y + c20 * x ^ 2 + c11 * x * y + c02 * y ^ 2)
  -- Subspace forms of Propositions 4.3 and 5.2 over any field `K`.
  propositions_4_3_and_5_2 :
    (∀ {K : Type} [Field K] {n d : ℕ} (V : Submodule K (MvPolynomial (Fin n) K))
      [Module.Finite K V], ConnectedToOne V →
      restrictTotalDegree (Fin n) K d ≤ restrictTotalDegree (Fin n) K 1 * V →
      ∃ (rep : UniformDetRep K n d (Fin (Module.finrank K V))) (i0 : Fin (Module.finrank K V)),
        (∀ j, rep.A0 i0 j = 0) ∧ (∀ i j, rep.A i i0 j = 0)) ∧
    (∀ {K : Type} [Field K] {n d : ℕ} (V W : Submodule K (MvPolynomial (Fin n) K))
      [Module.Finite K V] [Module.Finite K W], ConnectedToOne V → ConnectedToOne W →
      restrictTotalDegree (Fin n) K d ≤ restrictTotalDegree (Fin n) K 1 * (V * W) →
      HasUniformDetRep K n d (Module.finrank K V + Module.finrank K W - 1))
  -- Inline `A_{n-1}` Cartan lattice (`[BDDHP17-E5]`), Theorem 4.5 sharpness, and Example 4.4.
  cartan_a_n_sub_1_and_theorem_4_5 :
    (∀ m : ℕ, (cartanMatrixA m).det = (m + 1 : ℤ)) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ v : Fin (n - 1) → ℤ,
      v ∈ cartanLattice n ↔ ∃ c : Fin (n - 1) → ℤ, Matrix.vecMul c (cartanMatrixA (n - 1)) = v) ∧
    (∀ (K : Type) [Field K] {n : ℕ}, 2 ≤ n → ∀ d : ℕ,
      (∃ (N : ℕ) (rep : UniformDetRep K n d (Fin N)) (i0 : Fin N),
        (∀ j, rep.A0 i0 j = 0) ∧ (∀ i j, rep.A i i0 j = 0) ∧
        n * N ≤ (n + d).choose n + n * (n + 1) * (n - 1 + d).choose (n - 1)) ∧
      (∀ (N' : ℕ) (rep : UniformDetRep K n d (Fin N')) (i0 : Fin N'),
        (∀ j, rep.A0 i0 j = 0) → (∀ i j, rep.A i i0 j = 0) → (n + d).choose n ≤ N' * n + 1)) ∧
    (∀ (K : Type) [Field K] (d : ℕ),
      ∃ N : ℕ, HasUniformDetRep K 2 d N ∧ 2 * N ≤ (2 + d).choose 2 + 6 * (d + 1))
  -- Bivariate Examples 5.1 & repaired 5.3 (`[BDDHP17-E1]`), printed Eq. (5.2) refutation, and
  -- bridge to `Plestenjak17MinimalDetRepTheorem.sec5Uniform7x7`.
  examples_5_1_and_5_3_and_e1 :
    (∀ (K : Type) [CommRing K] (d : ℕ), HasUniformDetRep K 2 d (2 * d + 1)) ∧
    (∀ (K : Type) [CommRing K] {d : ℕ}, 1 ≤ d →
      HasUniformDetRep K 2 d (2 * d - 1) ∧ minUniformDetSize K 2 d ≤ 2 * d - 1) ∧
    (∀ {R : Type} [CommRing R] (c : ℕ → ℕ → R),
      (ex53Repaired7x7 c).det =
        ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range (5 - i),
          C (c i j) * PNP.Plestenjak17BivDetTransformCore.bivX ^ i *
            PNP.Plestenjak17BivDetTransformCore.bivY ^ j ∧
      (ex53Printed7x7 c).det =
        (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range (5 - i),
          C (c i j) * PNP.Plestenjak17BivDetTransformCore.bivX ^ i *
            PNP.Plestenjak17BivDetTransformCore.bivY ^ j) -
        2 * (C (c 3 0) * PNP.Plestenjak17BivDetTransformCore.bivX ^ 3 +
          C (c 4 0) * PNP.Plestenjak17BivDetTransformCore.bivX ^ 4)) ∧
    (MvPolynomial.eval (![2, 5] : Fin 2 → ℤ) (ex53Printed7x7 (fun _ _ => (1 : ℤ))).det = 1233 ∧
      MvPolynomial.eval (![2, 5] : Fin 2 → ℤ) (ex53Repaired7x7 (fun _ _ => (1 : ℤ))).det = 1281)
  -- Even-`n` split, Blokhuis 2-adic fractal, degree-`0` exact value, and unified Theorem 1.3.
  theorem_1_3_and_blokhuis :
    (∀ (K : Type) [CommRing K] (m d : ℕ), HasUniformDetRep K (2 * m) d (2 * (m + d).choose m - 1)) ∧
    (∀ (K : Type) [CommRing K] [Nontrivial K] (n : ℕ), minUniformDetSize K n 0 = 1) ∧
    (∀ (K : Type) [Field K] {n d : ℕ}, 2 ≤ n → 1 ≤ d →
      (n + d).choose n ≤ (minUniformDetSize K n d) ^ 2 * n + minUniformDetSize K n d ∧
      (minUniformDetSize K n d) ^ 2 ≤ 36 * 4 ^ n * d ^ n)
  -- Propositions 6.1 and 6.2 over every field `K` (including `𝔽₂`, inline `[BDDHP17-E6]`).
  propositions_6_1_and_6_2 :
    ∀ (K : Type) [Field K], minUniformDetSize K 2 2 = 3 ∧ minUniformDetSize K 3 2 = 4
  -- Small-degree bounds (`d = 2, 3, 4`), repaired `[BDDHP17-E2]`, and inline Turán `(n, 4, 2)`.
  small_degrees_and_turan_example_6_3 :
    (∀ (K : Type) [CommRing K] (n : ℕ),
      minUniformDetSize K n 2 ≤ n + 1 ∧
      minUniformDetSize K n 3 ≤ 2 * n + 1 ∧
      minUniformDetSize K n 4 ≤ 3 * n + 1 + turan42Num n) ∧
    (∀ n : ℕ, (n + 1) + (n + 1) - 1 = 2 * n + 1 ∧ 2 * n + 1 ≠ 2 * n - 1) ∧
    (∀ n : ℕ, IsTuran42System (turan42Construct n) ∧ (turan42Construct n).card = turan42Num n ∧
      ∀ S : Finset (Finset (Fin n)), IsTuran42System S → turan42Num n ≤ S.card)
  -- Kernel-verified Table 6.2 bounds including repaired `(3, 8)` (`[BDDHP17-E3]`), `(4, 6)`, `(4, 7)`.
  repaired_table_6_2 :
    (∀ (K : Type) [CommRing K],
      minUniformDetSize K 3 5 ≤ 14 ∧ minUniformDetSize K 3 6 ≤ 18 ∧
      minUniformDetSize K 3 7 ≤ 22 ∧ minUniformDetSize K 3 8 ≤ 27 ∧
      minUniformDetSize K 3 9 ≤ 34 ∧ minUniformDetSize K 4 5 ≤ 19 ∧
      minUniformDetSize K 4 6 ≤ 26 ∧ minUniformDetSize K 4 7 ≤ 34) ∧
    (let V := table62Base 3 4
      let Wdrop := table62Base 3 3 ++ [[2, 1, 0], [0, 2, 1], [1, 0, 2], [2, 2, 0]]
      table62Check 3 8 V Wdrop = false ∧
      (V.any fun b => Wdrop.any fun c => listNearRec [3, 3, 2] b c 0) = false)
  -- Section 7: Theorem 7.1 matrix-polynomial lifting, Example 7.2 (`2d + 1` & repaired `2d - 1`),
  -- and the non-commuting `4 × 4` block counterexample.
  section_7_matrix_polynomials :
    (∀ {K : Type} [CommRing K] {n d N k : ℕ} (rep : UniformDetRep K n d (Fin N))
      (Q Z : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) K)),
      Q.det = 1 → Z.det = 1 → ∀ (i0 : Fin N),
        (∀ i j : Fin N, i < j →
          (Q.map (C : MvPolynomial (Fin n) K →+*
              MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) *
            genericMatrix d rep.A0 rep.A rep.C0 rep.C1 *
            Z.map (C : MvPolynomial (Fin n) K →+*
              MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K))) i j = 0) →
        (∀ i : Fin N, i ≠ i0 →
          (Q.map (C : MvPolynomial (Fin n) K →+*
              MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) *
            genericMatrix d rep.A0 rep.A rep.C0 rep.C1 *
            Z.map (C : MvPolynomial (Fin n) K →+*
              MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K))) i i = 1) →
        (Q.map (C : MvPolynomial (Fin n) K →+*
            MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) *
          genericMatrix d rep.A0 rep.A rep.C0 rep.C1 *
          Z.map (C : MvPolynomial (Fin n) K →+*
            MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K))) i0 i0 =
          genericPoly K n d →
        ∀ Cmat : (Fin n → ℕ) → Matrix (Fin k) (Fin k) K,
          (liftedMatrix rep Cmat).det = (matrixPoly (d := d) Cmat).det) ∧
    (∀ {K : Type} [CommRing K] (d k : ℕ) (Cmat : (Fin 2 → ℕ) → Matrix (Fin k) (Fin k) K),
      (liftedMatrix (example_5_1_chainRep K d) Cmat).det = (matrixPoly (d := d) Cmat).det) ∧
    (∀ {K : Type} [CommRing K] {d : ℕ} (hd : 1 ≤ d) (k : ℕ)
      (Cmat : (Fin 2 → ℕ) → Matrix (Fin k) (Fin k) K),
      (liftedMatrix (example_5_3_chainRep K hd) Cmat).det = (matrixPoly (d := d) Cmat).det) ∧
    (∀ {R : Type} [CommRing R] (cα cβ : R), (counterexN cα cβ).det = 1) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      (counterexLifted (!![(0 : R), 1; 0, 0]) (!![(0 : R), 0; 1, 0])).det = 0 ∧
      (counterexLifted (!![(0 : R), 1; 0, 0]) (!![(0 : R), 0; 1, 0])).det ≠ 1)

/-- Master certificate instantiating `BDDHP17UniformDetPackage` with zero unproven assumptions. -/
theorem bddhp17_uniform_det_atlas : BDDHP17UniformDetPackage :=
  { anchor_monomial_bridges :=
      ⟨fun a => expSum_eq_sum a, monomialDim_eq_choose,
        fun {_ _ _ _ _} h {_} hp => ⟨h.hasDetRep hp, h.detComplexity_le hp⟩⟩
    lemmas_2_5_and_2_6 := fun rep =>
      ⟨rep.det_M0, fun x => by simpa [Fintype.card_fin] using rep.rank_evalPencil x,
        fun ha => rep.trace_adjugate_mul ha, rep.restrictTotalDegree_le_mul_cofactorSpace⟩
    repaired_remark_2_7 := fun rep =>
      ⟨rep.det_M0, fun ha => rep.trace_adjugate_mul ha, rep.choose_le⟩
    cramer_bounds_and_ex24 :=
      ⟨fun rep => rep.choose_le,
        fun rep i0 h0 h1 => rep.choose_le_of_zero_row i0 h0 h1,
        fun x y c00 c10 c01 c20 c11 c02 => example_2_4_det x y c00 c10 c01 c20 c11 c02⟩
    propositions_4_3_and_5_2 :=
      ⟨fun V _ hV hcov => prop43_subspace V hV hcov,
        fun V W _ _ hV hW hcov => prop52_subspace V W hV hW hcov⟩
    cartan_a_n_sub_1_and_theorem_4_5 :=
      ⟨det_cartanMatrixA, fun hn v => cartanLattice_iff_rowSpan hn v,
        fun K _ _ hn d => theorem_4_5 K hn d,
        fun K _ d => example_4_4_bivariate K d⟩
    examples_5_1_and_5_3_and_e1 :=
      ⟨fun K _ d => example_5_1_hasUniformDetRep K d,
        fun K _ _ hd => ⟨example_5_3_hasUniformDetRep K hd, minUniformDetSize_two_le K hd⟩,
        fun c => ⟨ex53Repaired7x7_det c, ex53Printed7x7_erratum c⟩,
        ex53Printed7x7_concrete_counterexample⟩
    theorem_1_3_and_blokhuis :=
      ⟨fun K _ m d => evenVarSplit_hasUniformDetRep K m d,
        fun K _ _ n => minUniformDetSize_deg0 K n,
        fun K _ _ _ hn hd => theorem_1_3 K hn hd⟩
    propositions_6_1_and_6_2 := fun K _ => ⟨proposition_6_1 K, proposition_6_2 K⟩
    small_degrees_and_turan_example_6_3 :=
      ⟨fun K _ n => ⟨minUniformDetSize_deg2_le K n, minUniformDetSize_deg3_le K n,
          example_6_3_deg4_bound K n⟩,
        deg3_twoFactor_size_erratum,
        fun n => ⟨turan42Construct_isSystem n, turan42Construct_card n, fun _ hS => turan42_card_ge hS⟩⟩
    repaired_table_6_2 :=
      ⟨fun K _ => ⟨table62_3_5 K, table62_3_6 K, table62_3_7 K, table62_3_8_repaired K,
          table62_3_9 K, table62_4_5 K, table62_4_6_repaired K, table62_4_7_repaired K⟩,
        table62_3_8_erratum_missing⟩
    section_7_matrix_polynomials :=
      ⟨fun rep Q Z hQ hZ i0 hlt hdiag hmid Cmat =>
          theorem_7_1 rep Q Z hQ hZ i0 hlt hdiag hmid Cmat,
        fun d k Cmat => example_7_2_size_2d_add_1 d k Cmat,
        fun hd k Cmat => example_7_2_size_2d_sub_1 hd k Cmat,
        fun cα cβ => counterexN_det cα cβ,
        fun R _ _ => ⟨counterexLifted_det_eq_zero R, counterexLifted_det_ne_one R⟩⟩ }

end PNP.BDDHP17UniformDetAtlas
