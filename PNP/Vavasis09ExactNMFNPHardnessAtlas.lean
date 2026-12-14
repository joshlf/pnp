/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KS86Chan96OutputSensitiveHullCore
import PNP.RationalPolyhedronBitSizeCore
import PNP.SATCertificate
import PNP.Vavasis09BoundedIntermediateSimplexCore
import PNP.Vavasis09ExactNMFAndP1Core
import PNP.Vavasis09ThreeSATToExactNMFTheorem

/-!
# Vavasis (2009) Complexity of Nonnegative Matrix Factorization — Master Atlas

This atlas module unifies the complete formalization of Stephen A. Vavasis, *On the complexity of
nonnegative matrix factorization* (*SIAM J. Optim.* **20**(3):1364–1377, 2009/2010,
https://doi.org/10.1137/070709967 , https://arxiv.org/abs/0708.4149 ), across all four additive
modules:

- `PNP.Vavasis09ExactNMFAndP1Core`: `HasExactNMF`, `ExactNMFInstance`, `P1Instance`,
  `RestrictedP1Instance`, **Theorem 1** (`EXACT NMF ↔ P1`), **Theorem 2** (`P1 ↔ RestrictedP1`
  via constructive permutation-and-shear `qHat` with closed-form inverse `qHatInv`), exact
  solvability for `rank(A) ∈ {1, 2}` (using the bounded interval `conv{min S, max S}` in rank `2`),
  the explicit unbounded-ray rank-`2` counterexample (`nc3_*`), and the self-delimiting binary
  decision languages `exactNMFWord` (over `ℝ`) and `exactNMFWordRat` (over `ℚ`).
- `PNP.Vavasis09BoundedIntermediateSimplexCore`: `BoundedIntermediateSimplexInstance` bridged to
  `PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron`, formal refutations of literal unbounded
  Theorem 3 (`nc1_*` `4 × 3` counterexample and `nc2_*` negative last-column and row-rescaling
  witnesses), **Repaired Theorem 3** (`BoundedIntermediateSimplex ↔ RestrictedP1 ↔ EXACT NMF` via
  recession-cone boundedness and row-rescaling `q_{i,k} > 0`), **Lemma 1** (`T₀`/`T₁` uniqueness
  over any linearly ordered field bridged to `PNP.KS86Chan96OutputSensitiveHullCore`), and
  **Theorem 5** (projected extended-formulation LP over `ℚ` and `IsRationalPolyhedron` projection).
- `PNP.Vavasis09ThreeSATToExactNMFTheorem`: bounded **Theorem 4** polytope (`v_j ≤ 5 * max(q, 1)`,
  explicit `λ_j = 5 * max(q, 1)`, `p ≥ 1`, three distinct variables per clause), full
  `3-SAT ↔ BoundedIntermediateSimplex ↔ EXACT NMF` equivalence over both `ℚ` and `ℝ`, exact cleared
  integer matrix builder `16p · W₀ H₀` with strong polynomial entry bound, inline `Primrec`
  Polish/RPN Tseitin `satWord → 3-SAT` compiler, and Cook–Levin strong NP-hardness
  (`PolyPrimrecReduces L exactNMFWord` and `PolyPrimrecReduces L exactNMFWordRat` for every
  `L` in `PNP.SATCertificate.InNP`).

This file contains zero direct `import Mathlib.*` lines.
-/

set_option autoImplicit false

open scoped Matrix BigOperators

namespace PNP.Vavasis09ExactNMFNPHardnessAtlas

open PNP.Vavasis09ExactNMFAndP1Core
open PNP.Vavasis09BoundedIntermediateSimplexCore
open PNP.Vavasis09ThreeSATToExactNMFTheorem

/-- Master theorem bundle for Vavasis (2009), *On the complexity of nonnegative matrix
factorization* (*SIAM J. Optim.* **20**(3):1364–1377), unifying Theorems 1–5, Lemma 1,
`rank(A) ∈ {1, 2}` solvability, formal refutations of the literal unbounded formulations together
with their repaired bounded theorems, anchor bridges to `RationalPolyhedronBitSizeCore` and
`KS86Chan96OutputSensitiveHullCore`, and end-to-end Cook–Levin strong NP-hardness of `EXACT NMF`
over both `ℝ` and `ℚ`. -/
structure Vavasis09ExactNMFNPHardnessPackage : Prop where
  -- Theorem 1 (`EXACT NMF ↔ P1`): over any linearly ordered field `K`, a `P1` instance
  -- `(W₀, H₀)` induces a valid `ExactNMFInstance (W₀ * H₀) k` whose `P1` solvability is equivalent
  -- to `HasExactNMF (W₀ * H₀) k`.
  theorem1_p1_iff_exactNMF :
    ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m k n : ℕ}
      (W₀ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K),
      P1Instance W₀ H₀ →
        ExactNMFInstance (W₀ * H₀) k ∧ (HasP1Solution W₀ H₀ ↔ HasExactNMF (W₀ * H₀) k)
  -- Theorem 2 Forward (`P1 → RestrictedP1`): every `P1` instance reduces via zero-row deletion,
  -- constructive permutation-and-shear `qHat`, and positive row rescaling to an equivalent
  -- `RestrictedP1` instance whose left factor has an all-ones last column.
  theorem2_p1_to_restrictedP1 :
    ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m k n : ℕ}
      (W₀ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K),
      P1Instance W₀ H₀ →
        ∃ (m' : ℕ) (W₂ : Matrix (Fin m') (Fin k) K) (H₂ : Matrix (Fin k) (Fin n) K),
          RestrictedP1Instance W₂ H₂ ∧ (HasP1Solution W₂ H₂ ↔ HasP1Solution W₀ H₀)
  -- Theorem 2 Converse (`RestrictedP1 → P1`): every `RestrictedP1` instance is a `P1` instance.
  theorem2_restrictedP1_to_p1 :
    ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m k n : ℕ}
      (W₀ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K),
      RestrictedP1Instance W₀ H₀ → P1Instance W₀ H₀
  -- Ranks 1 and 2 Exact NMF Solvability: every nonnegative matrix of rank `1` or rank `2` over
  -- any linearly ordered field admits an exact nonnegative factorization.
  rank1_and_rank2_exactNMF :
    ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
      (A : Matrix (Fin m) (Fin n) K),
      (ExactNMFInstance A 1 → HasExactNMF A 1) ∧ (ExactNMFInstance A 2 → HasExactNMF A 2)
  -- Rank-2 Unbounded-Ray Refutation and Bounded Interval Repair: explicit `3 × 2` `RestrictedP1`
  -- instance whose induced 1D polyhedron is the unbounded ray `[0, ∞)` (hence not a bounded
  -- 1-simplex), while the repaired bounded interval `conv{0, 2}` certifies exact rank-`2` NMF.
  rank2_unbounded_ray_refutation :
    ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      RestrictedP1Instance (nc3W0 K) (nc3H0 K) ∧
      (∀ M : K, ∃ x ∈ nc3Polyhedron K, M < x 0) ∧
      (¬ ∃ a b : Fin 1 → K, nc3Polyhedron K = convexHull K ({a, b} : Set (Fin 1 → K))) ∧
      HasExactNMF (nc3W0 K * nc3H0 K) 2
  -- Rational Polyhedron Anchor Bridge: every rational polyhedron `polyhedron A b` satisfies
  -- `PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron`.
  rational_polyhedron_bridge :
    ∀ {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℚ) (b : Fin n → ℚ),
      PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron (polyhedron A b)
  -- Refutation of Literal Unbounded Theorem 3: explicit `4 × 3` counterexample whose unbounded
  -- polyhedron `P = [0, 1] × [0, ∞)` satisfies every literal hypothesis of unbounded
  -- `INTERMEDIATE SIMPLEX` and admits `RestrictedP1` and `EXACT NMF` solutions, yet admits no
  -- bounded intermediate triangle `T ⊂ P` covering `S = {0, 1}²`.
  unbounded_theorem3_counterexample :
    ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ¬ IsBoundedPolyhedron (nc1A K) ∧
      IntermediateSimplexInstance (nc1A K) (nc1b K) (nc1Pts K) ∧
      HasP1Solution (simplexW0 (nc1Pts K)) (simplexH0 (nc1A K) (nc1b K)) ∧
      HasExactNMF (simplexW0 (nc1Pts K) * simplexH0 (nc1A K) (nc1b K)) 3 ∧
      ¬ HasIntermediateSimplex (nc1A K) (nc1b K) (nc1Pts K)
  -- Negative Last-Column Witness for Unbounded Theorem 3: explicit `k = 2` witness admitting a
  -- `RestrictedP1` solution `Q` with strictly negative last-column entry `Q 0 1 < 0`.
  negative_last_col_witness :
    ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      RestrictedP1Instance (simplexW0 (nc2Pts K)) (simplexH0 (nc2A K) (nc2b K)) ∧
      IsUnit (nc2Q K).det ∧
      EntrywiseNonneg (simplexW0 (nc2Pts K) * (nc2Q K)⁻¹) ∧
      EntrywiseNonneg (nc2Q K * simplexH0 (nc2A K) (nc2b K)) ∧
      nc2Q K 0 1 < 0
  -- Repaired Theorem 3 (`BoundedIntermediateSimplex ↔ RestrictedP1 ↔ EXACT NMF`): under
  -- recession-cone boundedness (`IsBoundedPolyhedron A`), every `P1` solution has strictly
  -- positive last column `q_{i,k} > 0`, and `HasIntermediateSimplex`, `HasP1Solution`, and
  -- `HasExactNMF` are exact equivalences over any linearly ordered field `K`.
  repaired_theorem3_iff :
    ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n m d : ℕ}
      (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K),
      BoundedIntermediateSimplexInstance A b pts →
        RestrictedP1Instance (simplexW0 pts) (simplexH0 A b) ∧
        (HasIntermediateSimplex A b pts ↔ HasP1Solution (simplexW0 pts) (simplexH0 A b)) ∧
        (HasIntermediateSimplex A b pts ↔ HasExactNMF (simplexW0 pts * simplexH0 A b) (d + 1))
  -- Repaired Theorem 3 Strict Positivity of Last Column: boundedness of `P` forces every
  -- nonsingular `Q` with `Q H₀ ≥ 0` to satisfy `Q i (Fin.last d) > 0` for all `i`.
  repaired_theorem3_last_col_pos :
    ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n m d : ℕ}
      (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K),
      BoundedIntermediateSimplexInstance A b pts →
        ∀ Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K,
          IsUnit Q.det → EntrywiseNonneg (Q * simplexH0 A b) →
          ∀ i : Fin (d + 1), 0 < Q i (Fin.last d)
  -- Lemma 1 (`T₀`/`T₁` Uniqueness): over any linearly ordered field `K`, the unit-square
  -- four-point gadget admits exactly two intermediate triangles (`gadgetT0` and `gadgetT1`) up to
  -- vertex permutation.
  lemma1_gadget_uniqueness :
    ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      BoundedIntermediateSimplexInstance (gadgetA K) (gadgetb K) (gadgetS K) ∧
      (AffineIndependent K (gadgetT0 K) ∧
        (∀ i : Fin 3, gadgetT0 K i ∈ polyhedron (gadgetA K) (gadgetb K)) ∧
        (∀ r : Fin 4, gadgetS K r ∈ convexHull K (Set.range (gadgetT0 K)))) ∧
      (AffineIndependent K (gadgetT1 K) ∧
        (∀ i : Fin 3, gadgetT1 K i ∈ polyhedron (gadgetA K) (gadgetb K)) ∧
        (∀ r : Fin 4, gadgetS K r ∈ convexHull K (Set.range (gadgetT1 K)))) ∧
      (∀ v : Fin 3 → Fin 2 → K,
        (∀ i : Fin 3, v i ∈ polyhedron (gadgetA K) (gadgetb K)) →
        (∀ r : Fin 4, gadgetS K r ∈ convexHull K (Set.range v)) →
        Set.range v = Set.range (gadgetT0 K) ∨ Set.range v = Set.range (gadgetT1 K))
  -- Lemma 1 Planar Hull Orientation Bridge: both Lemma 1 triangles `gadgetT0Arr` and `gadgetT1Arr`
  -- satisfy nonnegative clockwise `KS86Chan96OutputSensitiveHullCore.direction` and contain all
  -- four gadget points in `KS86Chan96OutputSensitiveHullCore.carrier`.
  lemma1_ks86_bridge :
    ((∀ i j : Fin gadgetT0Arr.size,
      0 ≤ PNP.KS86Chan96OutputSensitiveHullCore.direction
        gadgetT0Arr[i] gadgetT0Arr[PNP.KS86Chan96OutputSensitiveHullCore.cyclicNext i]
        gadgetT0Arr[j]) ∧
     (∀ r : Fin 4, ∀ i : Fin gadgetT0Arr.size,
      0 ≤ PNP.KS86Chan96OutputSensitiveHullCore.direction
        gadgetT0Arr[i] gadgetT0Arr[PNP.KS86Chan96OutputSensitiveHullCore.cyclicNext i]
        (gadgetS ℝ r 0, gadgetS ℝ r 1)) ∧
     (∀ r : Fin 4,
      (gadgetS ℝ r 0, gadgetS ℝ r 1) ∈
        PNP.KS86Chan96OutputSensitiveHullCore.carrier gadgetT0Arr)) ∧
    ((∀ i j : Fin gadgetT1Arr.size,
      0 ≤ PNP.KS86Chan96OutputSensitiveHullCore.direction
        gadgetT1Arr[i] gadgetT1Arr[PNP.KS86Chan96OutputSensitiveHullCore.cyclicNext i]
        gadgetT1Arr[j]) ∧
     (∀ r : Fin 4, ∀ i : Fin gadgetT1Arr.size,
      0 ≤ PNP.KS86Chan96OutputSensitiveHullCore.direction
        gadgetT1Arr[i] gadgetT1Arr[PNP.KS86Chan96OutputSensitiveHullCore.cyclicNext i]
        (gadgetS ℝ r 0, gadgetS ℝ r 1)) ∧
     (∀ r : Fin 4,
      (gadgetS ℝ r 0, gadgetS ℝ r 1) ∈
        PNP.KS86Chan96OutputSensitiveHullCore.carrier gadgetT1Arr))
  -- Theorem 5 Projected Extended-Formulation LP (Ordered Fields): given `d` fixed vertices `v`,
  -- feasibility of the last vertex `vLast` is equivalent to membership in `polyhedron A b`
  -- together with linear cone multipliers `(α, αstar)` for every point outside `conv(v)`.
  theorem5_projected_lp :
    ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n m d : ℕ}
      (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K)
      (v : Fin d → Fin d → K) (vLast : Fin d → K),
      LastVertexFeasible A b pts v vLast ↔
        vLast ∈ polyhedron A b ∧
          ∀ r : Fin m, pts r ∉ convexHull K (Set.range v) →
            ∃ (α : Fin d → K) (αstar : K),
              (∀ j : Fin d, 0 ≤ α j) ∧ 1 ≤ αstar ∧
              (∑ j : Fin d, α j + 1 = αstar) ∧
              (∑ j : Fin d, α j • v j + vLast = αstar • pts r)
  -- Theorem 5 Rational Polyhedron Projection (`ℚ`): over `ℚ`, the extended LP feasible set
  -- `theorem5ExtPolyhedron A b pts v` is a `RationalPolyhedronBitSizeCore.IsRationalPolyhedron`
  -- with at most `m * (d + 1)` equalities and `n + m * (d + 1)` inequalities whose coordinate
  -- projection equals `{vLast | LastVertexFeasible A b pts v vLast}`.
  theorem5_rational_projection :
    ∀ {n m d : ℕ} (A : Matrix (Fin n) (Fin d) ℚ) (b : Fin n → ℚ)
      (pts : Fin m → Fin d → ℚ) (v : Fin d → Fin d → ℚ),
      let mAct := (theorem5ActiveFinset pts v).card
      mAct * (d + 1) ≤ m * (d + 1) ∧
      n + mAct * (d + 1) ≤ n + m * (d + 1) ∧
      PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron (theorem5ExtPolyhedron A b pts v) ∧
      {vLast : Fin d → ℚ | LastVertexFeasible A b pts v vLast} =
        (fun (z : Fin (d + mAct * (d + 1)) → ℚ) (a : Fin d) => z ⟨a.val, by omega⟩) ''
          theorem5ExtPolyhedron A b pts v
  -- Theorem 4 (`3-SAT ↔ BoundedIntermediateSimplex ↔ EXACT NMF`): for every `ThreeSATInstance Φ`
  -- and linearly ordered field `K`, the bounded polytope construction satisfies
  -- `BoundedIntermediateSimplexInstance`, yields a valid rank-`(3p+q+1)` integer
  -- `ExactNMFInstance`, and equates `Φ.Satisfiable` with both `HasIntermediateSimplex` and
  -- `HasExactNMF`.
  theorem4_threeSAT_iff_exactNMF :
    ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (Φ : ThreeSATInstance),
      BoundedIntermediateSimplexInstance (thm4A Φ K) (thm4b Φ K) (thm4S Φ K) ∧
      ExactNMFInstance (thm4IntMatrix Φ K) (Φ.dim + 1) ∧
      (Φ.Satisfiable ↔ HasIntermediateSimplex (thm4A Φ K) (thm4b Φ K) (thm4S Φ K)) ∧
      (Φ.Satisfiable ↔ HasExactNMF (thm4IntMatrix Φ K) (Φ.dim + 1))
  -- Rational-iff-Real Equivalence on Vavasis Matrices: exact nonnegative factorization of
  -- `thm4IntMatrix Φ` over `ℚ` is equivalent to exact factorization over `ℝ` and to
  -- `Φ.Satisfiable`.
  theorem4_rat_iff_real :
    ∀ Φ : ThreeSATInstance,
      (HasExactNMF (thm4IntMatrix Φ ℚ) (Φ.dim + 1) ↔ Φ.Satisfiable) ∧
      (HasExactNMF (thm4IntMatrix Φ ℝ) (Φ.dim + 1) ↔ Φ.Satisfiable) ∧
      (HasExactNMF (thm4IntMatrix Φ ℚ) (Φ.dim + 1) ↔
        HasExactNMF (thm4IntMatrix Φ ℝ) (Φ.dim + 1))
  -- Strong Polynomial Entry Bound: every nonnegative integer entry of `rawNMFEntry` is bounded by
  -- `16 * p * (5 * max q 1 + 4)`.
  strong_poly_entry_bound :
    ∀ (p q : Nat), 1 ≤ p → ∀ (clauses : List RawClause3) (r c : Nat),
      rawNMFEntry p q clauses r c ≤ 16 * p * (5 * max q 1 + 4)
  -- Many-One Reduction (`satWord ≤ exactNMFWord` over `ℝ`): `SATCertificate.satWord` reduces via
  -- a polynomial-size primitive-recursive function to real `EXACT NMF`.
  satWord_reduces_exactNMF_real :
    PNP.SATCertificate.PolyPrimrecReduces PNP.SATCertificate.satWord exactNMFWord
  -- Many-One Reduction (`satWord ≤ exactNMFWordRat` over `ℚ`): `SATCertificate.satWord` reduces
  -- via a polynomial-size primitive-recursive function to rational `EXACT NMF`.
  satWord_reduces_exactNMF_rat :
    PNP.SATCertificate.PolyPrimrecReduces PNP.SATCertificate.satWord exactNMFWordRat
  -- Cook–Levin Strong NP-Hardness of Real `EXACT NMF`: every `L` in `SATCertificate.InNP` reduces
  -- via a polynomial-size primitive-recursive reduction to `exactNMFWord`.
  cook_levin_exactNMF_real_np_hard :
    ∀ {L : PNP.SATCertificate.Word → Bool},
      PNP.SATCertificate.InNP L → PNP.SATCertificate.PolyPrimrecReduces L exactNMFWord
  -- Cook–Levin Strong NP-Hardness of Rational `EXACT NMF`: every `L` in `SATCertificate.InNP`
  -- reduces via a polynomial-size primitive-recursive reduction to `exactNMFWordRat`.
  cook_levin_exactNMF_rat_np_hard :
    ∀ {L : PNP.SATCertificate.Word → Bool},
      PNP.SATCertificate.InNP L → PNP.SATCertificate.PolyPrimrecReduces L exactNMFWordRat

/-- Master verified certificate for Vavasis (2009), *On the complexity of nonnegative matrix
factorization* (*SIAM J. Optim.* **20**(3):1364–1377): populates every component of
`Vavasis09ExactNMFNPHardnessPackage` from the three additive core modules. -/
theorem vavasis09_exact_nmf_np_hardness_atlas : Vavasis09ExactNMFNPHardnessPackage where
  theorem1_p1_iff_exactNMF := fun W₀ H₀ h =>
    let r := vavasis_theorem1_p1_iff_exactNMF W₀ H₀ h; ⟨r.1, r.2.symm⟩
  theorem2_p1_to_restrictedP1 := fun W₀ H₀ h => vavasis_theorem2_p1_to_restrictedP1 W₀ H₀ h
  theorem2_restrictedP1_to_p1 := fun W₀ H₀ h => vavasis_theorem2_restrictedP1_to_p1 W₀ H₀ h
  rank1_and_rank2_exactNMF := fun A => ⟨vavasis_rank1_hasExactNMF A, vavasis_rank2_hasExactNMF A⟩
  rank2_unbounded_ray_refutation :=
    ⟨nc3_restrictedP1, nc3_polyhedron_unbounded, nc3_polyhedron_not_simplex,
      nc3_repaired_simplex_solves.2.2.2⟩
  rational_polyhedron_bridge := fun A b => polyhedron_isRationalPolyhedron A b
  unbounded_theorem3_counterexample :=
    ⟨nc1_not_bounded, nc1_intermediateSimplexInstance, nc1_hasP1Solution.2.1,
      nc1_hasP1Solution.2.2, nc1_not_hasIntermediateSimplex⟩
  negative_last_col_witness := nc2_witness
  repaired_theorem3_iff := fun A b pts h => vavasis_theorem3_repaired_iff A b pts h
  repaired_theorem3_last_col_pos := fun A b pts h Q hQ hQH =>
    vavasis_theorem3_last_col_pos A b pts h Q hQ hQH
  lemma1_gadget_uniqueness :=
    ⟨gadget_boundedIntermediateSimplexInstance, vavasis_lemma1_T0_solves,
      vavasis_lemma1_T1_solves, vavasis_lemma1_unique⟩
  lemma1_ks86_bridge := ⟨gadgetT0Arr_ks86_bridge, gadgetT1Arr_ks86_bridge⟩
  theorem5_projected_lp := fun A b pts v vLast => vavasis_theorem5_projected_lp A b pts v vLast
  theorem5_rational_projection := fun A b pts v =>
    vavasis_theorem5_rational_polyhedron_projection A b pts v
  theorem4_threeSAT_iff_exactNMF := fun Φ =>
    ⟨thm4_boundedIntermediateSimplexInstance Φ, vavasis_threeSAT_iff_exactNMF Φ⟩
  theorem4_rat_iff_real := vavasis_threeSAT_exactNMF_rat_iff_real
  strong_poly_entry_bound := rawNMFEntry_le
  satWord_reduces_exactNMF_real := vavasis_satWord_polyPrimrecReduces_exactNMFWord
  satWord_reduces_exactNMF_rat := vavasis_satWord_polyPrimrecReduces_exactNMFWordRat
  cook_levin_exactNMF_real_np_hard := vavasis_exactNMF_np_hard
  cook_levin_exactNMF_rat_np_hard := vavasis_exactNMF_rat_np_hard

end PNP.Vavasis09ExactNMFNPHardnessAtlas
