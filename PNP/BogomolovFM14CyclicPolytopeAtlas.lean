/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BogomolovFM14GaleEvennessAndCyclicCore
import PNP.BogomolovFM14YannakakisAndCyclicPolygonCore
import PNP.BogomolovFM14CyclicPolytopeTheorem

/-!
# Small Extended Formulations for Cyclic Polytopes Atlas (`BogomolovFM14`, `ℚ`-Only)

Self-contained zero-direct-external-import umbrella atlas bundling all verified theorems and
repaired errata/guard witnesses for Yuri Bogomolov, Samuel Fiorini, Aleksandr Maksimenko, and
Kanstantsin Pashkovich, *"Small Extended Formulations for Cyclic Polytopes"*, *Discrete &
Computational Geometry* **53**(4):809–816 (2015, `doi:10.1007/s00454-015-9682-1`,
`arXiv:1401.8138v2`) across four strictly additive pure-`ℚ`/`ℤ`/`ℕ` modules with zero black boxes:

1. **`PNP.BogomolovFM14GaleEvennessAndCyclicCore` (`Eq. (2)` & Gale's Evenness):**
   - Moment curve `momentPt`, interval cyclic polytopes `cyclicPolyIcc a b d`, and `cyclicPoly n d`.
   - Unit-lower-triangular binomial translation isomorphism `shiftMomentEquiv` (`eq2_cyclicPolyIcc_affEquiv`),
     Vandermonde full-dimensionality (`cyclicPolyIcc_fullDim`, `cyclicPoly_fullDim`), and boundedness.
   - Constructive proof of Gale's evenness (`cyclicPolyIcc_eq_galePolyhedron`) via Farkas duality and
     polynomial root-tilting over `ℚ[X]`, eliminating external Grünbaum/Ziegler black boxes.
2. **`PNP.BogomolovFM14YannakakisAndCyclicPolygonCore` (Yannakakis, `Lemma 1`, `Lemma 2`, `[BFM14-E1..E3]`):**
   - Inline rational Yannakakis factorization theorem (`hasNonnegFactRank_of_ext`,
     `xcLe_of_hasNonnegFactRank` with `[BFM14-E1]` zero-row pruning and counterexample witness
     `bfm14_e1_zero_col_unbounded_witness`).
   - `Lemma 2` (`lemma2_hadamard_nnRank`): `rk_+(A ∘ B) ≤ rk_+(A) · rk_+(B)`.
   - Constructive `d = 2` reflection relations (`dimTwo_odd_reflection_step` with `[BFM14-E2]` `z₁ = 0`
     guard, `dimTwo_even_reflection_step` with `4 z₁ - 2 ≥ 2 > 0`, and `[BFM14-E3]` `n = 3..6` base
     cases via `cyclicPoly_dimTwo_xcLe_n`), proving `lemma1_cyclicPoly_dimTwo_xcLe`:
     `xc(P_n^2) ≤ 2 ⌊log₂(n - 1)⌋ + 2` for all `n ≥ 3`.
3. **`PNP.BogomolovFM14CyclicPolytopeTheorem` (`Lemma 3`, `Lemma 4`, `Theorem 5`, `[BFM14-E4]`):**
   - Constructive `2q`-pair decomposition (`galeEven_evenDim_pair_decomp`) and `Lemma 3`
     (`lemma3_evenDim_xcLe`): `xc(P_n^{2q}) ≤ xc(P_n^2)^q`.
   - `[BFM14-E4]` disjoint endpoint partition `(1 ∈ S)` vs `(1 ∉ S ∧ n ∈ S)` and `Lemma 4`
     (`lemma4_oddDim_xcLe`): `xc(P_n^{2q+1}) ≤ 2 · xc(P_{n-1}^{2q})`.
   - `Theorem 5` (`thm5_cyclicPoly_xcLe`, `thm5_cyclicPoly_evenDim_xcLe`, `thm5_cyclicPoly_lp_ext`)
     plus concrete witnesses `cyclicPoly_six_dimTwo_xcLe` and `thm5_cyclicPoly_1024_6_xcLe`.
4. **`PNP.BogomolovFM14CyclicPolytopeAtlas` (`this module`):**
   - Bundled package `BogomolovFM14CyclicPolytopePackage`, kernel-checked `[BFM14-E1..E4]` sanity
     witnesses, and end-to-end cyclic-polytope synthesis theorem.
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.BogomolovFM14CyclicPolytopeAtlas

open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore
open PNP.Pashkovich14SymExtensionStructCore
open PNP.BogomolovFM14GaleEvennessAndCyclicCore
open PNP.BogomolovFM14YannakakisAndCyclicPolygonCore
open PNP.BogomolovFM14CyclicPolytopeTheorem

/-- Complete bundled package of all verified `BogomolovFM14` extended-formulation, Gale-evenness,
rational Yannakakis, 2D reflection, Hadamard rank, higher-dimensional cyclic-polytope, and
`[BFM14-E1..E4]` theorems over `ℚ` / `ℤ` / `ℕ`. -/
structure BogomolovFM14CyclicPolytopePackage : Prop where
  -- Equation (2) binomial shift affine isomorphism between equal-span interval cyclic polytopes
  eq2AffineIso : ∀ {t₁ t₂ k₁ k₂ : ℤ} (d : ℕ), t₂ - t₁ = k₂ - k₁ →
    AffEquivSet (cyclicPolyIcc t₁ t₂ d) (cyclicPolyIcc k₁ k₂ d)
  -- Constructive Gale's evenness (`H_Gale = conv V`, zero external polytope black boxes)
  galeEvenness : ∀ {a b : ℤ} {d : ℕ}, a ≤ b → d < (b - a + 1).toNat →
    cyclicPolyIcc a b d = galePolyhedron a b d
  -- Rational polyhedrality, full-dimensionality (via Vandermonde), nonemptiness, and boundedness
  cyclicPolyInvariants : ∀ {n d : ℕ}, 1 ≤ n → d < n →
    IsRationalPolyhedron (cyclicPoly n d) ∧ FullDim (cyclicPoly n d) ∧
    (cyclicPoly n d).Nonempty ∧ IsBoundedRationalSet (cyclicPoly n d)
  -- Inline rational Yannakakis forward bound `rk_+(M) ≤ f`
  yannakakisForward : ∀ {n m d f : ℕ} {P : Set (Fin d → ℚ)}
    (v : Fin n → Fin d → ℚ) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    P = {x | A *ᵥ x ≤ b} → P.Nonempty → (∀ i : Fin n, v i ∈ P) →
    (∀ j : Fin m, ∃ x ∈ P, A j ⬝ᵥ x = b j) → RationalPolytopeExt P f →
    HasNonnegFactRank (slackMat v A b) f
  -- Inline rational Yannakakis reverse bound with `[BFM14-E1]` zero-row pruning
  yannakakisReverse : ∀ {n m d r : ℕ} {P : Set (Fin d → ℚ)}
    (v : Fin n → Fin d → ℚ) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    P = {x | A *ᵥ x ≤ b} → P = convexHull ℚ (Set.range v) → IsBoundedRationalSet P →
    HasNonnegFactRank (slackMat v A b) r → xcLe P r
  -- `[BFM14-E1]` witness demonstrating unboundedness when zero rows of `W` are not pruned
  bfm14E1UnboundedWitness :
    let F : Matrix (Fin 1) (Fin 2) ℚ := !![1, 1]
    let W : Matrix (Fin 2) (Fin 1) ℚ := !![1; 0]
    let M : Matrix (Fin 1) (Fin 1) ℚ := !![1]
    let Q_unpruned : Set (Fin 3 → ℚ) :=
      {z | z 0 + z 1 + 0 * z 2 = 1 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2}
    (∀ i k, 0 ≤ F i k) ∧ (∀ k j, 0 ≤ W k j) ∧ F * W = M ∧
    (∀ t : ℚ, 0 ≤ t → ![0, 1, t] ∈ Q_unpruned) ∧ ¬ IsBoundedRationalSet Q_unpruned
  -- Bidirectional slack-matrix equivalence between `xcLe (cyclicPolyIcc a b d) r` and `rk_+(cyclicSlackMat)`
  cyclicSlackBridge :
    (∀ {a b : ℤ} {d r : ℕ}, a ≤ b → 1 ≤ d → d < (b - a + 1).toNat →
      xcLe (cyclicPolyIcc a b d) r → HasNonnegFactRank (cyclicSlackMat a b d) r) ∧
    (∀ {a b : ℤ} {d r : ℕ}, a ≤ b → d < (b - a + 1).toNat →
      HasNonnegFactRank (cyclicSlackMat a b d) r → xcLe (cyclicPolyIcc a b d) r)
  -- `[BFM14-E2]` odd reflection relation `P_{[0, k]}^2 → P_{[-k, k]}^2` guarding `z₁ = 0`
  lemma1OddReflection : ∀ {k f : ℕ}, 1 ≤ k →
    xcLe (cyclicPolyIcc 0 k 2) f → xcLe (cyclicPolyIcc (-k) k 2) (f + 2)
  -- `[BFM14-E2]` even sheared-reflection relation `P_{[1, k]}^2 → P_{[-k+1, k]}^2` (`4 z₁ - 2 ≥ 2`)
  lemma1EvenReflection : ∀ {k f : ℕ}, 1 ≤ k →
    xcLe (cyclicPolyIcc 1 k 2) f → xcLe (cyclicPolyIcc (-k + 1) k 2) (f + 2)
  -- `[BFM14-E3]` direct Gale H-rep upper bound `xc(P_n^2) ≤ n` covering `n = 3..6`
  lemma1DimTwoBaseN : ∀ {n : ℕ}, 3 ≤ n → xcLe (cyclicPoly n 2) n
  -- `Lemma 1`: 2D cyclic polygon extension complexity `xc(P_n^2) ≤ 2 ⌊log₂(n - 1)⌋ + 2` (`n ≥ 3`)
  lemma1DimTwo : ∀ n : ℕ, 3 ≤ n → xcLe (cyclicPoly n 2) (2 * Nat.log 2 (n - 1) + 2)
  -- `Lemma 2`: Hadamard product rank bound `rk_+(A ∘ B) ≤ rk_+(A) · rk_+(B)`
  lemma2Hadamard : ∀ {n m r s : ℕ} {A B : Matrix (Fin n) (Fin m) ℚ},
    HasNonnegFactRank A r → HasNonnegFactRank B s → HasNonnegFactRank (hadamard A B) (r * s)
  -- `Lemma 3` combinatorial pair decomposition and even-dimension bound `xc(P_n^{2q}) ≤ xc(P_n^2)^q`
  lemma3EvenDim :
    (∀ {a b : ℤ} {q : ℕ} {S : Finset ℤ}, IsGaleEven a b (2 * q) S → 2 * q ≤ b - a →
      ∃ P : List (Finset ℤ), P.length = q ∧ (∀ T ∈ P, T ∈ galeSets a b 2) ∧
        (∀ f : ℤ → ℚ, (∏ j ∈ S, f j) = (P.map fun T => ∏ j ∈ T, f j).prod)) ∧
    (∀ {n q r : ℕ}, 1 ≤ q → 2 * q < n → xcLe (cyclicPoly n 2) r → xcLe (cyclicPoly n (2 * q)) (r ^ q))
  -- `[BFM14-E4]` endpoint membership and `Lemma 4` odd-dimension bound `xc(P_n^{2q+1}) ≤ 2 · xc(P_{n-1}^{2q})`
  lemma4OddDim :
    (∀ {n q : ℕ}, 1 ≤ q → 2 * q + 1 < n → ∀ {S : Finset ℤ}, IsGaleEven 1 n (2 * q + 1) S →
      (1 : ℤ) ∈ S ∨ (n : ℤ) ∈ S) ∧
    (∀ {n q r : ℕ}, 1 ≤ q → 2 * q + 1 < n → xcLe (cyclicPoly (n - 1) (2 * q)) r →
      xcLe (cyclicPoly n (2 * q + 1)) (2 * r))
  -- `Theorem 5` (even-dimension sharper bound and general `2 ≤ d < n` bound)
  thm5CyclicPoly :
    (∀ {n q : ℕ}, 1 ≤ q → 2 * q < n →
      xcLe (cyclicPoly n (2 * q)) ((2 * Nat.log 2 (n - 1) + 2) ^ q)) ∧
    (∀ {n d : ℕ}, 2 ≤ d → d < n →
      xcLe (cyclicPoly n d) (2 * (2 * Nat.log 2 (n - 1) + 2) ^ (d / 2)))
  -- Constructive LP optimization equivalence corollary for `Theorem 5`
  thm5LPCorollary : ∀ {n d : ℕ}, 2 ≤ d → d < n →
    ∃ (f : ℕ) (_ : f ≤ 2 * (2 * Nat.log 2 (n - 1) + 2) ^ (d / 2))
      (E : RationalPolytopeExt (cyclicPoly n d) f),
      ∀ (c : Fin d → ℚ) (γ : ℚ),
        (∀ x ∈ cyclicPoly n d, γ ≤ c ⬝ᵥ x) ↔
          (∀ y ∈ E.poly,
            γ ≤ (fun j : Fin E.dimQ =>
              c ⬝ᵥ E.proj (fun i => if i.val = j.val then 1 else 0)) ⬝ᵥ y + c ⬝ᵥ E.shift)
  -- Concrete verified bounds `xc(P_6^2) ≤ 6` and `xc(P_{1024}^6) ≤ 16000`
  concreteWitnesses : xcLe (cyclicPoly 6 2) 6 ∧ xcLe (cyclicPoly 1024 6) 16000

/-- Canonical realization of `BogomolovFM14CyclicPolytopePackage` aggregating all verified
theorems from `GaleEvennessAndCyclicCore`, `YannakakisAndCyclicPolygonCore`, and
`CyclicPolytopeTheorem` with zero external black boxes. -/
theorem bogomolovFM14_cyclic_polytope_atlas : BogomolovFM14CyclicPolytopePackage where
  eq2AffineIso := fun d hspan => eq2_cyclicPolyIcc_affEquiv hspan d
  galeEvenness := @cyclicPolyIcc_eq_galePolyhedron
  cyclicPolyInvariants := fun hn hd =>
    ⟨cyclicPoly_isRationalPolyhedron hd, cyclicPoly_fullDim hd,
     cyclicPoly_nonempty hn, cyclicPoly_bounded _ _⟩
  yannakakisForward := @hasNonnegFactRank_of_ext
  yannakakisReverse := @xcLe_of_hasNonnegFactRank
  bfm14E1UnboundedWitness := bfm14_e1_zero_col_unbounded_witness
  cyclicSlackBridge :=
    ⟨@hasNonnegFactRank_cyclicSlackMat_of_xcLe, @cyclicPolyIcc_xcLe_of_hasNonnegFactRank⟩
  lemma1OddReflection := @dimTwo_odd_reflection_step
  lemma1EvenReflection := @dimTwo_even_reflection_step
  lemma1DimTwoBaseN := @cyclicPoly_dimTwo_xcLe_n
  lemma1DimTwo := lemma1_cyclicPoly_dimTwo_xcLe
  lemma2Hadamard := @lemma2_hadamard_nnRank
  lemma3EvenDim := ⟨@galeEven_evenDim_pair_decomp, @lemma3_evenDim_xcLe⟩
  lemma4OddDim := ⟨@lemma4_gale_endpoint_mem, @lemma4_oddDim_xcLe⟩
  thm5CyclicPoly := ⟨@thm5_cyclicPoly_evenDim_xcLe, @thm5_cyclicPoly_xcLe⟩
  thm5LPCorollary := @thm5_cyclicPoly_lp_ext
  concreteWitnesses := ⟨cyclicPoly_six_dimTwo_xcLe, thm5_cyclicPoly_1024_6_xcLe⟩

/-- Ground executable and `[BFM14-E1..E4]` sanity witnesses verified via `decide`, `rfl`, and
direct instantiation: zero-column unboundedness (`[BFM14-E1]`), `z₁ = 0` and `4 z₁ - 2 ≥ 2` guards
(`[BFM14-E2]`), `n = 3..6` 2D base cases (`[BFM14-E3]`), overlapping `{1, n} ⊆ S` Gale-even set
`{1, 2, 5} ∈ galeSets 1 5 3` requiring disjoint `(1 ∈ S)` vs `(1 ∉ S ∧ n ∈ S)` splitting
(`[BFM14-E4]`), and `Theorem 5` concrete evaluations (`P_6^2`, `P_{1024}^4`, `P_{1024}^6`). -/
theorem bogomolovFM14_ground_sanity_checks :
    (∀ t : ℚ, 0 ≤ t → ![0, 1, t] ∈ {z : Fin 3 → ℚ | z 0 + z 1 + 0 * z 2 = 1 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2}) ∧
    ¬ IsBoundedRationalSet {z : Fin 3 → ℚ | z 0 + z 1 + 0 * z 2 = 1 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2} ∧
    (∀ z ∈ cyclicPolyIcc 0 3 2, 0 ≤ z 0 ∧ (z 0 = 0 → z = 0)) ∧
    (∀ z ∈ cyclicPolyIcc 1 3 2, (2 : ℚ) ≤ 4 * z 0 - 2) ∧
    (∀ n ∈ ({3, 4, 5, 6} : Finset ℕ), n ≤ 2 * Nat.log 2 (n - 1) + 2) ∧
    xcLe (cyclicPoly 6 2) 6 ∧
    (({1, 2, 5} : Finset ℤ) ∈ galeSets 1 5 3 ∧
      (1 : ℤ) ∈ ({1, 2, 5} : Finset ℤ) ∧ (5 : ℤ) ∈ ({1, 2, 5} : Finset ℤ)) ∧
    ({1, 2, 5} : Finset ℤ).erase 1 ∈ galeSets 2 5 2 ∧
    ({1, 2, 5} : Finset ℤ).erase 5 ∈ galeSets 1 4 2 ∧
    ((2 * Nat.log 2 (1024 - 1) + 2) ^ 2 = 400 ∧
      2 * (2 * Nat.log 2 (1024 - 1) + 2) ^ (6 / 2) = 16000) ∧
    xcLe (cyclicPoly 1024 6) 16000 := by
  have h125 : IsGaleEven 1 5 (2 * 1 + 1) ({1, 2, 5} : Finset ℤ) :=
    mem_galeSets_iff.mp (by decide)
  refine ⟨bfm14_e1_zero_col_unbounded_witness.2.2.2.1,
    bfm14_e1_zero_col_unbounded_witness.2.2.2.2,
    fun z hz => cyclicPolyIcc_zero_first_coord hz,
    fun z hz => by linarith [cyclicPolyIcc_one_first_coord_ge_one hz],
    by decide,
    cyclicPoly_six_dimTwo_xcLe,
    ⟨mem_galeSets_iff.mpr h125, by decide, by decide⟩,
    lemma4_erase_one_mem_galeSets h125 (by decide),
    lemma4_erase_n_mem_galeSets (n := 5) (q := 1) h125 (by decide),
    ⟨by decide, by decide⟩,
    thm5_cyclicPoly_1024_6_xcLe⟩

/-- Unified cross-module cyclic polytope synthesis: for all `2 ≤ d < n`, `cyclicPoly n d` is a
nonempty, bounded, full-dimensional rational polyhedron equal to `galePolyhedron 1 n d` whose
Gale slack matrix `cyclicSlackMat 1 n d` has nonnegative factorization rank at most
`2 · (2 ⌊log₂(n - 1)⌋ + 2)^{⌊d/2⌋}`, and `cyclicPoly n d` admits an explicit bounded rational
extended formulation `E` within that bound preserving all linear optimization objectives. -/
theorem bogomolovFM14_unified_synthesis {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d < n) :
    IsRationalPolyhedron (cyclicPoly n d) ∧
    FullDim (cyclicPoly n d) ∧
    (cyclicPoly n d).Nonempty ∧
    IsBoundedRationalSet (cyclicPoly n d) ∧
    cyclicPoly n d = galePolyhedron 1 n d ∧
    HasNonnegFactRank (cyclicSlackMat 1 n d) (2 * (2 * Nat.log 2 (n - 1) + 2) ^ (d / 2)) ∧
    ∃ (f : ℕ) (_ : f ≤ 2 * (2 * Nat.log 2 (n - 1) + 2) ^ (d / 2))
      (E : RationalPolytopeExt (cyclicPoly n d) f),
      ∀ (c : Fin d → ℚ) (γ : ℚ),
        (∀ x ∈ cyclicPoly n d, γ ≤ c ⬝ᵥ x) ↔
          (∀ y ∈ E.poly,
            γ ≤ (fun j : Fin E.dimQ =>
              c ⬝ᵥ E.proj (fun i => if i.val = j.val then 1 else 0)) ⬝ᵥ y + c ⬝ᵥ E.shift) := by
  have hn1 : 1 ≤ n := by omega
  have hxc := thm5_cyclicPoly_xcLe hd2 hdn
  have hrank : HasNonnegFactRank (cyclicSlackMat 1 n d)
      (2 * (2 * Nat.log 2 (n - 1) + 2) ^ (d / 2)) :=
    hasNonnegFactRank_cyclicSlackMat_of_xcLe (by omega) (by omega) (by omega) hxc
  exact ⟨cyclicPoly_isRationalPolyhedron hdn, cyclicPoly_fullDim hdn,
    cyclicPoly_nonempty hn1, cyclicPoly_bounded n d,
    cyclicPoly_eq_galePolyhedron hn1 hdn, hrank, thm5_cyclicPoly_lp_ext hd2 hdn⟩

end PNP.BogomolovFM14CyclicPolytopeAtlas
