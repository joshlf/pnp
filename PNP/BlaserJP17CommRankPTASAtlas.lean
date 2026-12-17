/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BlaserJP17WongIndexAndRankBoundCore
import PNP.BlaserJP17GreedyCommRankPTASCore
import PNP.BlaserJP17TightExamplesAndFact14Theorem

/-!
# Master Atlas: Deterministic PTAS for Commutative Rank of Matrix Spaces

This atlas unifies the complete formalization of Markus Bläser, Gorav Jindal, and Anurag Pandey,
*"Greedy Strikes Again: A Deterministic PTAS for Commutative Rank of Matrix Spaces"* (*CCC 2017*,
LIPIcs Vol. 79, Art. 33, pp. 33:1–33:16, `doi:10.4230/LIPIcs.CCC.2017.33`):

1. **`WongIndexStructuralSuite`** (`Sections 2–5`, `Appendix A`):
   `commRank ≤ ncRank` (`Lemma 6 / Lemma 22`), exact interleaving bridge to `wongSeq`, left-right
   `GL_n` invariance (`Lemma 16 / Lemma 25`), pseudo-inverse characterization (`Lemma 11 / Lemma 24`),
   `Lemma 12` maximal-rank criterion, and division-free `Lemma 19`.
2. **`Fact14AndSymbolicSuite`** (`Sections 4–6`):
   Self-contained `F[t]` matrix-pencil proof of `Fact 14` (with automatic `w ≤ rank(A)`), exact
   equality `commRank B = (symbolicMatrixFrac B).rank` over any `(n + 1)`-subset `S ⊆ F`, and
   `Lemma 20` sparse witness extraction.
3. **`DeterministicPTASSuite`** (`Sections 3 & 6`):
   Computable Gaussian rank and basis extraction (`m' ≤ n²`), executable `Algorithm 1`
   (`Lemma 8 / Lemma 23`), executable `Algorithm 2` (`Theorem 21`) with full boundary guards
   (`ε ≥ 1`, `m' = 0`, `m' < ℓ`, and arbitrary `(n + 1)`-subset grids `S`), and the exact
   `O((m' n)^{1/ε} n M(n))` and `O(n^{4 + 3/ε})` arithmetic operation bounds.
4. **`TightExamplesAndSharpnessSuite`** (`Section 7` and Sharpness):
   General `∀ ℓ, ∀ b ≥ 1` tight greedy lower-bound family (`1/2`, `2/3`, `3/4` instantiations),
   sharp small-field counterexamples at `|F| = 2` (`n = 2, 3`) and `|F| = 3` (`n = 3, 4`), and
   kernel-checked witnesses for `w = 0`, `m < ℓ`, `m > n²`, `A ∉ B` in `Lemma 11`, and the
   `m = 3` skew-symmetric `Fact 14` converse counterexample.
-/

set_option autoImplicit false

namespace PNP.BlaserJP17CommRankPTASAtlas

open scoped BigOperators Matrix
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.BlaserJP17WongIndexAndRankBoundCore
open PNP.BlaserJP17GreedyCommRankPTASCore
open PNP.BlaserJP17TightExamplesAndFact14Theorem

/-- Master structural Wong-index package (`Sections 2–5` and `Appendix A`). -/
structure WongIndexStructuralSuite (F : Type*) [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) : Prop where
  -- `Lemma 6 / Lemma 22`: commutative rank is bounded above by non-commutative rank.
  comm_le_nc : commRank B ≤ ncRank B
  -- The Bläser–Jindal–Pandey Wong index is bounded by the matrix order `n`.
  wong_le_n : wongIndex B A ≤ n
  -- Exact interleaving bridge linking `blaserWongSeq` to `IQS.wongSeq`.
  interleaving : ∀ k : Nat, blaserWongSeq B A (k + 1) = imageSubspace B (wongSeq B A (k + 1))
  -- `Lemma 16 / Lemma 25`: left-right `GL_n` invariance of `wongIndex`.
  gl_invariance : ∀ (P Q : Matrix (Fin n) (Fin n) F), IsGLMat P → IsGLMat Q →
    wongIndex (leftRightAction P Q B) (P * A * Q) = wongIndex B A
  -- `Lemma 11 / Lemma 24`: pseudo-inverse iteration when `A ∈ InMatrixSpan B` and `W_{i-1} ⊆ im(A)`.
  pseudoInverse_eq : InMatrixSpan B A → ∀ A' : Matrix (Fin n) (Fin n) F,
    IsPseudoInverse A A' → ∀ i : Nat, 1 ≤ i →
      blaserWongSeq B A (i - 1) ≤ LinearMap.range A.mulVecLin →
      blaserWongSeq B A i = iterImageSubspace B A' (LinearMap.ker (A * A').mulVecLin) i
  -- `Lemma 12`: maximal Wong index `n` certifies maximum rank in `InMatrixSpan B`.
  lemma12_max : wongIndex B A = n → ∀ M : Matrix (Fin n) (Fin n) F,
    InMatrixSpan B M → M.rank ≤ A.rank
  -- Division-free `Lemma 19`: symbolic and commutative rank bounds from the symbolic Wong index.
  lemma19_divfree : InMatrixSpan B A →
    let w := wongIndex (pairSpace (embedMatrixFrac (m := m) A) (symbolicMatrixFrac B))
      (embedMatrixFrac (m := m) A)
    w * (symbolicMatrixFrac B).rank ≤ (w + 1) * A.rank ∧ w * commRank B ≤ (w + 1) * A.rank

/-- Construction of `WongIndexStructuralSuite` for any matrix space `B` and matrix `A`. -/
theorem blaserJP17_wongIndex_structural_suite {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) :
    WongIndexStructuralSuite F B A where
  comm_le_nc := lemma6_commRank_le_ncRank B
  wong_le_n := wongIndex_le_n B A
  interleaving := blaserWongSeq_succ_eq_imageSubspace_iqsWongSeq B A
  gl_invariance _ _ hP hQ := lemma16_wongIndex_leftRightAction hP hQ B A
  pseudoInverse_eq hA _ hA' i hi hle := lemma11_wongSeq_pseudoInverse hA hA' i hi hle
  lemma12_max hw := lemma12_maxRank_of_wongIndex_eq_n B A hw
  lemma19_divfree hA := lemma19_symbolic_commRank_bound hA

/-- Master `Fact 14`, symbolic-rank equality, and `Lemma 20` sparse-witness package over any
`(n + 1)`-element subset `S ⊆ F`. -/
structure Fact14AndSymbolicSuite (F : Type*) [Field F] {m n : Nat}
    (S : Finset F) (B : MatrixSpace F m n) : Prop where
  -- Commutative rank equals the rank of the symbolic matrix over `F(x_1, ..., x_m)`.
  comm_eq_symbolic : commRank B = (symbolicMatrixFrac B).rank
  -- Constructive `Fact 14` with automatic `w ≤ A.rank` and grid shift `c ∈ S`.
  fact14_increment : ∀ A M : Matrix (Fin n) (Fin n) F,
    wongIndex (pairSpace A M) A < n →
    wongIndex (pairSpace A M) A ≤ A.rank ∧ ∃ c ∈ S, A.rank + 1 ≤ (A + c • M).rank
  -- `Fact 14`: maximum rank on `{A + c • M | c ∈ S}` implies `wongIndex = n`.
  fact14_max : ∀ A M : Matrix (Fin n) (Fin n) F,
    (∀ c ∈ S, (A + c • M).rank ≤ A.rank) → wongIndex (pairSpace A M) A = n
  -- `Lemma 20`: sparse `≤ min m k`-generator witness for symbolic Wong index `< k`.
  lemma20_sparse : ∀ {k : Nat} (A : Matrix (Fin n) (Fin n) F), k ≤ n →
    wongIndex (pairSpace (embedMatrixFrac (m := m) A) (symbolicMatrixFrac B))
      (embedMatrixFrac (m := m) A) < k →
    ∃ (I : Finset (Fin m)) (c : Fin m → F),
      I.card ≤ min m k ∧ (∀ i ∉ I, c i = 0) ∧
      wongIndex (pairSpace A (∑ i ∈ I, c i • B i)) A < k

/-- Construction of `Fact14AndSymbolicSuite` for any duplicate-free `(n + 1)`-subset `S ⊆ F`. -/
theorem blaserJP17_fact14_and_symbolic_suite {F : Type*} [Field F] {m n : Nat}
    (S : Finset F) (hS : n + 1 ≤ S.card) (B : MatrixSpace F m n) :
    Fact14AndSymbolicSuite F S B where
  comm_eq_symbolic := commRank_eq_symbolicMatrixFrac_rank S hS B
  fact14_increment A M hw := fact14_rank_increment_of_wongIndex_lt S hS A M hw
  fact14_max A M hmax := fact14_wongIndex_eq_n_of_maxRank S hS A M hmax
  lemma20_sparse _ hk hw := lemma20_sparse_wong_witness S hS hk hw

/-- Master executable algorithmic suite: computable Gaussian rank and basis extraction,
`Algorithm 1` (`Lemma 8 / Lemma 23`), and `Algorithm 2` (`Theorem 21`) with complexity bounds. -/
structure DeterministicPTASSuite (F : Type*) [Field F] [DecidableEq F] {m n : Nat}
    (B : MatrixSpace F m n) (S : List F) : Prop where
  -- Exact correctness of computable Gaussian rank.
  gauss_rank_exact : ∀ M : Matrix (Fin n) (Fin n) F, gaussRank M = M.rank
  -- Computable basis extraction reduces generators to `m' ≤ n²` preserving span and rank.
  basis_extraction : (extractBasis B).1 ≤ n * n ∧
    commRank (extractBasis B).2 = commRank B ∧
    LinearIndependent F (extractBasis B).2
  -- `Algorithm 1` (`Lemma 8 / Lemma 23`): deterministic `1/2`-approximation.
  alg1_half_approx : InMatrixSpan B (greedyHalfApprox B S) ∧
    commRank B ≤ 2 * (greedyHalfApprox B S).rank
  -- `Algorithm 2` (`Theorem 21`): deterministic `(1 - p/q)`-PTAS with all boundary guards.
  alg2_ptas : ∀ p q : Nat, 1 ≤ p →
    InMatrixSpan B (greedyPTAS B S p q) ∧
    q * commRank B ≤ q * (greedyPTAS B S p q).rank + p * commRank B
  -- Arithmetic operation bounds for `Algorithm 2` after basis extraction.
  alg2_complexity : ∀ (ℓ : Nat) (rankCost : Nat → Nat),
    alg2SearchOps (extractBasis B).1 n ℓ rankCost ≤
      (n + 1) * ((extractBasis B).1 * (n + 1)) ^ ℓ * rankCost n ∧
    alg2SearchOps (extractBasis B).1 n ℓ (fun k => k ^ 3) ≤ (n + 1) ^ (3 * ℓ + 4)

/-- Construction of `DeterministicPTASSuite` over any field with an `(n + 1)`-point grid `S`. -/
theorem blaserJP17_deterministic_ptas_suite {F : Type*} [Field F] [DecidableEq F] {m n : Nat}
    (B : MatrixSpace F m n) (S : List F) (hS_nd : S.Nodup) (hS_len : n + 1 ≤ S.length) :
    DeterministicPTASSuite F B S where
  gauss_rank_exact := gaussRank_eq_rank
  basis_extraction :=
    let h := extractBasis_spec B
    ⟨h.1, h.2.2.1, h.2.2.2⟩
  alg1_half_approx := lemma8_alg1_correct B S hS_nd hS_len
  alg2_ptas _ _ hp := theorem21_ptas_correct hp B S hS_nd hS_len
  alg2_complexity ℓ rankCost :=
    let h := theorem21_complexity_bounds (extractBasis B).1 n ℓ rankCost
    ⟨h.1, h.2 (extractBasis_spec B).1⟩

/-- Master tightness, small-field sharpness, and boundary-witness suite (`Section 7` and edge
cases). -/
structure TightExamplesAndSharpnessSuite : Prop where
  -- General `Section 7` tight lower-bound family for every field `F`, `ℓ`, and block size `b ≥ 1`.
  general_tight_family : ∀ (F : Type) [Field F] (ℓ b : Nat), 1 ≤ b →
    InMatrixSpan (tightGen F ℓ b) (tightStuck F ℓ b) ∧
    commRank (tightGen F ℓ b) = (ℓ + 1) * b ∧
    (tightStuck F ℓ b).rank = ℓ * b ∧
    wongIndex (tightGen F ℓ b) (tightStuck F ℓ b) = ℓ ∧
    ∀ (I : Finset (Fin ((ℓ + 1) * b + ℓ * b))), I.card ≤ ℓ →
      ∀ (c : Fin ((ℓ + 1) * b + ℓ * b) → F),
        (tightStuck F ℓ b + ∑ i ∈ I, c i • tightGen F ℓ b i).rank ≤ ℓ * b
  -- Explicit `ℓ = 1, 2, 3` (`1/2`, `2/3`, `3/4`) tightness ratios over `GF5`.
  explicit_ratios :
    2 * (tightStuck GF5 1 1).rank = commRank (tightGen GF5 1 1) ∧
    3 * (tightStuck GF5 2 1).rank = 2 * commRank (tightGen GF5 2 1) ∧
    4 * (tightStuck GF5 3 1).rank = 3 * commRank (tightGen GF5 3 1)
  -- Sharp `|F| = 2` counterexamples (`n = 2` affine pencil and `n = 3` full `Fact 14` failure).
  gf2_sharp :
    (let A : Matrix (Fin 2) (Fin 2) GF2 := ![![1, 0], ![0, 0]]
     let B : Matrix (Fin 2) (Fin 2) GF2 := ![![0, 1], ![1, 1]]
     A.rank = 1 ∧ B.rank = 2 ∧ wongIndex (pairSpace A B) A = 0 ∧ ∀ c : GF2, (A + c • B).rank = 1) ∧
    (let B₀ : Matrix (Fin 3) (Fin 3) GF2 := Matrix.diagonal ![1, 0, 1]
     let B₁ : Matrix (Fin 3) (Fin 3) GF2 := Matrix.diagonal ![0, 1, 1]
     commRank (pairSpace B₀ B₁) = 2 ∧ (symbolicMatrixFrac (pairSpace B₀ B₁)).rank = 3 ∧
       wongIndex (pairSpace B₀ B₁) B₀ = 0)
  -- Sharp `|F| = 3` counterexamples (`n = 3` affine pencil and `n = 4` full `Fact 14` failure).
  gf3_sharp :
    (let A : Matrix (Fin 3) (Fin 3) GF3 := Matrix.diagonal ![1, 1, 0]
     let B : Matrix (Fin 3) (Fin 3) GF3 := Matrix.diagonal ![1, -1, -1]
     A.rank = 2 ∧ B.rank = 3 ∧ wongIndex (pairSpace A B) A = 0 ∧ ∀ c : GF3, (A + c • B).rank = 2) ∧
    (let B₀ : Matrix (Fin 4) (Fin 4) GF3 := Matrix.diagonal ![1, 0, 1, 1]
     let B₁ : Matrix (Fin 4) (Fin 4) GF3 := Matrix.diagonal ![0, 1, 1, -1]
     commRank (pairSpace B₀ B₁) = 3 ∧ (symbolicMatrixFrac (pairSpace B₀ B₁)).rank = 4 ∧
       wongIndex (pairSpace B₀ B₁) B₀ = 0)
  -- Boundary witnesses: `w = 0`, `m < ℓ` PTAS repair, and `m > n²` basis extraction.
  boundary_witnesses :
    (let sp := pairSpace (0 : Matrix (Fin 2) (Fin 2) GF5) 1
     wongIndex sp 0 = 0 ∧ commRank sp = 2) ∧
    (let B : MatrixSpace GF5 1 2 := fun _ => 1
     chooseSubsets 2 (List.finRange 1) = [] ∧ (greedyPTAS B [⟨1⟩, ⟨2⟩, ⟨3⟩] 1 3).rank = 2) ∧
    (∀ ℓ : Nat,
      let B : MatrixSpace GF5 5 2 := fun i =>
        match i.val with
        | 0 => 1 | 1 => 1 | 2 => Matrix.diagonal ![1, 0] | 3 => Matrix.diagonal ![0, 1] | _ => 0
      (extractBasis B).1 ≤ 4 ∧ commRank (extractBasis B).2 = 2 ∧
      alg2SearchOps (extractBasis B).1 2 ℓ (fun k => k ^ 3) ≤ 3 ^ (3 * ℓ + 4))
  -- Converse counterexamples over `GF5`: `Lemma 11` (`A ∉ B`) and `Fact 14` (`m = 3`).
  converse_witnesses :
    Fintype.card GF5 = 5 ∧
    (let A : Matrix (Fin 2) (Fin 2) GF5 := ![![1, 0], ![0, 0]]
     let B : MatrixSpace GF5 1 2 := fun _ => ![![0, 1], ![1, 0]]
     blaserWongSeq B A 2 ≠ iterImageSubspace B 1 (LinearMap.ker A.mulVecLin) 2) ∧
    (let B := skewSpace3 GF5
     commRank B = 2 ∧ (B 0).rank = 2 ∧ wongIndex B (B 0) = 1)

/-- Construction of `TightExamplesAndSharpnessSuite`. -/
theorem blaserJP17_tight_examples_and_sharpness_suite : TightExamplesAndSharpnessSuite where
  general_tight_family F _ ℓ b hb :=
    ⟨tightStuck_inMatrixSpan F ℓ b, tightSpace_commRank F ℓ b, tightStuck_rank F ℓ b,
      tightStuck_wongIndex F hb, fun I hI c => tightStuck_no_ell_subset_improves_rank F I hI c⟩
  explicit_ratios :=
    ⟨(tightExample_ell1_ratio_half GF5 le_rfl).1,
      (tightExample_ell2_ratio_two_thirds GF5 le_rfl).1,
      (tightExample_ell3_ratio_three_fourths GF5 le_rfl).1⟩
  gf2_sharp := gf2_sharpness_instantiation
  gf3_sharp := gf3_sharpness_instantiation
  boundary_witnesses :=
    ⟨let h := witness_wongIndex_zero_lemma19 GF5; ⟨h.1, h.2.1⟩,
      let h := witness_small_m_lt_ell_repaired_ptas; ⟨h.2.1, h.2.2.2⟩,
      fun ℓ => let h := witness_large_m_gt_nsq_extractBasis ℓ; ⟨h.1, h.2.1, h.2.2.2⟩⟩
  converse_witnesses := gf5_converse_witnesses

/-- **Master Theorem (`blaserJP17_commRank_ptas_atlas`):**
Combines the structural Wong-index suite, `Fact 14` and symbolic-rank suite, computable
deterministic PTAS suite (`Algorithm 1` and `Algorithm 2`), and Section 7 tightness and
small-field sharpness suite into one unified certification. -/
theorem blaserJP17_commRank_ptas_atlas {F : Type*} [Field F] [DecidableEq F] {m n : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F)
    (S : List F) (hS_nd : S.Nodup) (hS_len : n + 1 ≤ S.length) :
    WongIndexStructuralSuite F B A ∧
    Fact14AndSymbolicSuite F S.toFinset B ∧
    DeterministicPTASSuite F B S ∧
    TightExamplesAndSharpnessSuite := by
  have hScard : n + 1 ≤ S.toFinset.card := by rwa [List.toFinset_card_of_nodup hS_nd]
  exact ⟨blaserJP17_wongIndex_structural_suite B A,
    blaserJP17_fact14_and_symbolic_suite S.toFinset hScard B,
    blaserJP17_deterministic_ptas_suite B S hS_nd hS_len,
    blaserJP17_tight_examples_and_sharpness_suite⟩

end PNP.BlaserJP17CommRankPTASAtlas
