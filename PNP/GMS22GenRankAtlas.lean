/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Meshulam17PfaffianNullstellensatzCore
import PNP.GMS22GenRankMatrixSpaceCore
import PNP.GMS22GraphicalRankTheorems
import PNP.IQSArbitraryCharNonCommRankCore

/-!
# Maximal Generalized Rank in Graphical Matrix Spaces (Guterman–Meshulam–Spiridonov 2023 & Meshulam 2017 Atlas)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of:

- **Alexander Guterman, Roy Meshulam, and Igor Spiridonov**, *"Maximal Generalized Rank in
  Graphical Matrix Spaces"*, *Israel J. Math.* 256:297–309 (2023),
  `doi:10.1007/s11856-023-2508-6` (`arXiv:2212.11193v1`), and
- **Roy Meshulam**, *"Maximal Rank in Matrix Spaces via Graph Matchings"*,
  *Linear Algebra Appl.* 529:1–11 (2017), `doi:10.1016/j.laa.2017.04.016` (`arXiv:1703.05551v1`),

together with structural bridges to `PNP.IQSArbitraryCharNonCommRankCore` (Ivanyos–Qiao–Subrahmanyam
non-commutative rank, shrunk subspaces, and the Derksen–Makam `3 × 3` alternating positive-characteristic
Edmonds separation).

## Synthesized Modules

1. **Pfaffians & Combinatorial Nullstellensatz (`PNP.Meshulam17PfaffianNullstellensatzCore`):**
   - `alon_combinatorial_nullstellensatz` over arbitrary integral domains.
   - Generic-ring Pfaffian identity `det_eq_pfaffian_sq` (`det A = (pf A)^2` for alternating `A`).
   - Meshulam (2017) Theorems 1.1–1.2 (`meshulam17_thm1_1_weakly_symm`, `meshulam17_thm1_2_alternating`),
     GF(2) symmetric Corollary 1.3 (`meshulam17_cor1_3_gf2_symmetric`), and Remark 2 counterexamples
     (`meshulam17_rem2_gf2_counterexamples`).
2. **Matrix Spaces & Graphical Basis (`PNP.GMS22GenRankMatrixSpaceCore`):**
   - Generalized matrix functions `schurFunc`, generalized rank `genRank`, subspace maximum `maxGenRank`,
     `sgnWeight`, `trivWeight`, `NonvanishingWeight`, and rank equivalence `genRank_sgn_eq_rank`.
   - Lexicographic support spaces `bipartiteMatSpace`, `altGraphMatSpace`, `leadingLexSet`,
     `leadingLexGraph`, dimension identity `leadingLexSet_card_eq_finrank`, and alternating edge basis
     `altEdgeBasis` (`finrank_altGraphMatSpace`, `finrank_altGraphMatSpace_simple`).
3. **Graphical Maximal Generalized Rank & Extremal Bounds (`PNP.GMS22GraphicalRankTheorems`):**
   - Bipartite matching duality `koenig_bipartite_duality`, Claim 2.1 (`gms22_claim_2_1`), Proposition 2.2
     (`gms22_prop_2_2`), Theorem 1.5 (`gms22_thm_1_5`), and Corollary 1.6 (`gms22_cor_1_6`).
   - Flanders permanent equality characterization (`gms22_prop_3_1`, `gms22_thm_1_7`) plus `k = 1, n = 2`
     and `ZMod 2` `3 × 3` negative controls (`gms22_negative_control_prop_3_1_k_eq_1`,
     `gms22_negative_control_zmod2_dim3_perRank1`).
   - Alternating graphical spaces Claim 4.1 (`gms22_claim_4_1`), Theorem 4.2 (`gms22_thm_4_2`,
     `gms22_thm_4_2_not_atLeast3`), Erdős–Gallai bound (`erdos_gallai_matching_bound`), Theorem 1.8
     (`gms22_thm_1_8`), sharpness (`gms22_rem_1_9_sharpness`), and `ZMod 2` looped symmetric contrast
     (`gms22_rem_1_9_gf2_loops`).
4. **Live Bridge (`PNP.IQSArbitraryCharNonCommRankCore`):**
   - `matrixTupleSpan`, shrunk-subspace upper bounds on `maxGenRank`, `leadingLexSet` bipartite matching
     number, subspace dimension, and `leadingLexGraph` matching number (`iqs_cShrunk_implies_gms22_bounds`,
     `fullMaxGenRank_implies_isFullNCRankFR`).
   - Exact identification `matrixTupleSpan (skew3Tuple F) = altGraphMatSpace F complete3Edges`
     (`graphMatchingNum = 1`, `maxGenRank = 2 < 3`, `finrank = 3`) uniting GMS22 Claim 4.1 with the
     Edmonds / Derksen–Makam `d = 1` commutative bottleneck vs. `d = 2` full non-commutative rank over
     `ZMod 2` and `ZMod 3` (`skew3_maxGenRank_and_finrank`, `gms22_iqs_grand_synthesis`).

## Standalone Atlas Hygiene

This file contains zero direct `Mathlib` imports and operates strictly over arbitrary fields and rings,
relying only on the four listed `PNP.*` modules and kernel-standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace PNP.GMS22GenRankAtlas

open scoped BigOperators Matrix
open PNP.Meshulam17PfaffianNullstellensatzCore
open PNP.GMS22GenRankMatrixSpaceCore
open PNP.GMS22GraphicalRankTheorems
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.DerksenMakamMatrixSemiInvariantsCore

/-! ## Section 1: Packaged Core Theorems -/

/-- Bundled interface to the Meshulam (2017) Pfaffian / Combinatorial Nullstellensatz core. -/
structure Meshulam17Package : Prop where
  -- Combinatorial Nullstellensatz over integral domains.
  nullstellensatz :
    ∀ {R : Type} [CommRing R] [IsDomain R] {n : ℕ}
      (f : MvPolynomial (Fin n) R) (d : Fin n → ℕ),
      f.totalDegree ≤ ∑ i, d i →
      f.coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 →
      ∀ S : Fin n → Finset R, (∀ i, d i < (S i).card) →
      ∃ x : Fin n → R, (∀ i, x i ∈ S i) ∧ MvPolynomial.eval x f ≠ 0
  -- Pfaffian determinant square identity for alternating matrices over any commutative ring.
  pfaffian_sq :
    ∀ {R : Type} [CommRing R] {t : ℕ}
      (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R),
      IsAlternating A → A.det = (pfaffian A) ^ 2
  -- Meshulam (2017) Theorem 1.1 for weakly symmetric spaces over fields with `|F| ≥ 3`.
  thm_1_1_weakly_symm :
    ∀ {n : ℕ} {F : Type} [Field F],
      HasAtLeastCard F 3 →
      ∀ S : Submodule F (Matrix (Fin n) (Fin n) F),
      (∀ A ∈ S, IsWeaklySymmetric A) →
      ∃ A ∈ S, loopMatchingWeight (matchingEdges S) ≤ A.rank
  -- Meshulam (2017) Theorem 1.2 for alternating spaces over arbitrary fields.
  thm_1_2_alternating :
    ∀ {n : ℕ} {F : Type} [Field F]
      (S : Submodule F (Matrix (Fin n) (Fin n) F)),
      (∀ A ∈ S, IsAlternating A) →
      ∃ A ∈ S, 2 * matchingCount (matchingEdges S) ≤ A.rank
  -- Meshulam (2017) Corollary 1.3 for symmetric spaces over `ZMod 2`.
  cor_1_3_gf2_symmetric :
    ∀ {n : ℕ} (S : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))),
      (∀ A ∈ S, Aᵀ = A) → ∃ A ∈ S, matchingCount (matchingEdges S) ≤ A.rank
  -- Meshulam (2017) Remark 2 counterexamples in characteristic `2` and weak-symmetry boundary.
  rem_2_gf2_counterexamples :
    (∃ S : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)),
      (∀ A ∈ S, IsWeaklySymmetric A) ∧ 3 ≤ loopMatchingWeight (matchingEdges S) ∧
      ∀ A ∈ S, A.rank < 3) ∧
    (∀ (F : Type) [Field F], ∃ S : Submodule F (Matrix (Fin 2) (Fin 2) F),
      2 ≤ loopMatchingWeight (matchingEdges S) ∧ ∀ A ∈ S, A.rank < 2)

/-- Canonical witness of `Meshulam17Package`. -/
theorem meshulam17Package : Meshulam17Package where
  nullstellensatz := fun f d hdeg hcoeff S hS =>
    alon_combinatorial_nullstellensatz f d hdeg hcoeff S hS
  pfaffian_sq := fun A hA => det_eq_pfaffian_sq A hA
  thm_1_1_weakly_symm := fun hF3 S hws => meshulam17_thm1_1_weakly_symm hF3 S hws
  thm_1_2_alternating := fun S halt => meshulam17_thm1_2_alternating S halt
  cor_1_3_gf2_symmetric := fun S hsym => meshulam17_cor1_3_gf2_symmetric S hsym
  rem_2_gf2_counterexamples := meshulam17_rem2_gf2_counterexamples.{0}

/-- Bundled interface to the Guterman–Meshulam–Spiridonov (2023) generalized rank theorems. -/
structure GMS22GenRankPackage : Prop where
  -- Claim 2.1: maximal generalized rank of a bipartite graphical space equals `ν(B)`.
  claim_2_1 :
    ∀ {m n : ℕ} {F : Type} [Field F] (ω : WeightSeq F),
      NonvanishingWeight ω → ∀ B : Fin m → Fin n → Prop,
      maxGenRank ω (bipartiteMatSpace F B) = bipartiteMatchingNum B
  -- Proposition 2.2: every bipartite matching in `leadingLexSet S` bounds `maxGenRank ω S`.
  prop_2_2 :
    ∀ {m n : ℕ} {F : Type} [Field F] (ω : WeightSeq F),
      NonvanishingWeight ω →
      ∀ (S : Submodule F (Matrix (Fin m) (Fin n) F)) (M : Finset (Fin m × Fin n)),
      IsBipartiteMatching (fun i j => (i, j) ∈ leadingLexSet S) M →
      M.card ≤ maxGenRank ω S
  -- Theorem 1.5: Flanders graphical generalization for arbitrary nonvanishing weight `ω`.
  thm_1_5 :
    ∀ {m n k : ℕ} {F : Type} [Field F] (ω : WeightSeq F),
      NonvanishingWeight ω → ∀ (B : Fin m → Fin n → Prop) [DecidableRel B],
      (∀ W : Submodule F (Matrix (Fin m) (Fin n) F),
        W ≤ bipartiteMatSpace F B → maxGenRank ω W ≤ k →
        ∃ B' ⊆ Finset.univ.filter (fun p : Fin m × Fin n => B p.1 p.2),
          bipartiteMatchingNum (fun i j => (i, j) ∈ B') ≤ k ∧ Module.finrank F W = B'.card) ∧
      (∀ B' ⊆ Finset.univ.filter (fun p : Fin m × Fin n => B p.1 p.2),
        bipartiteMatchingNum (fun i j => (i, j) ∈ B') ≤ k →
        ∃ W : Submodule F (Matrix (Fin m) (Fin n) F),
          W ≤ bipartiteMatSpace F B ∧ maxGenRank ω W ≤ k ∧ Module.finrank F W = B'.card)
  -- Corollary 1.6: Flanders–Meshulam–GMS22 dimension bound `dim S ≤ k * n`.
  cor_1_6 :
    ∀ {m n k : ℕ} {F : Type} [Field F] (ω : WeightSeq F),
      NonvanishingWeight ω → m ≤ n →
      ∀ S : Submodule F (Matrix (Fin m) (Fin n) F), maxGenRank ω S ≤ k →
      Module.finrank F S ≤ k * n
  -- Theorem 1.7: permanent-rank Flanders equality characterization away from `(1, 2)` and `char = 2`.
  thm_1_7 :
    ∀ {n k : ℕ} {F : Type} [Field F], (2 : F) ≠ 0 → k ≤ n → (k ≠ 1 ∨ n ≠ 2) →
      ∀ S : Submodule F (Matrix (Fin n) (Fin n) F),
      maxGenRank (trivWeight F) S ≤ k → Module.finrank F S = k * n →
      ∃ I : Finset (Fin n), I.card = k ∧ (S = rowStripSpace F I ∨ S = colStripSpace F I)
  -- Claim 4.1: maximal rank of an alternating graphical space `M_E^-` equals `2 * ν(E)`.
  claim_4_1 :
    ∀ {n : ℕ} (F : Type) [Field F] (E : Finset (Sym2 (Fin n))),
      maxGenRank (sgnWeight F) (altGraphMatSpace F E) = 2 * graphMatchingNum E
  -- Theorem 4.2: leading lexicographic graph matching bound for alternating spaces.
  thm_4_2 :
    ∀ {n : ℕ} {F : Type} [Field F] (U : Submodule F (Matrix (Fin n) (Fin n) F)),
      (∀ A ∈ U, IsAlternating A) →
      2 * graphMatchingNum (leadingLexGraph U) ≤ maxGenRank (sgnWeight F) U
  -- Theorem 4.2 extension over `GF(2)` for arbitrary nonvanishing generalized rank weights.
  thm_4_2_not_atLeast3 :
    ∀ {n : ℕ} {F : Type} [Field F], ¬ HasAtLeastCard F 3 →
      ∀ (ω : WeightSeq F), NonvanishingWeight ω →
      ∀ U : Submodule F (Matrix (Fin n) (Fin n) F),
      (∀ A ∈ U, IsAlternating A) →
      2 * graphMatchingNum (leadingLexGraph U) ≤ maxGenRank ω U
  -- Theorem 1.8: alternating graphical subspace dimension extremal theorem (Erdős–Gallai bound).
  thm_1_8 :
    ∀ {n k : ℕ} {F : Type} [Field F] {E : Finset (Sym2 (Fin n))},
      (∀ e ∈ E, ¬ e.IsDiag) →
      (∀ U : Submodule F (Matrix (Fin n) (Fin n) F),
        U ≤ altGraphMatSpace F E → maxGenRank (sgnWeight F) U ≤ 2 * k →
        leadingLexGraph U ⊆ E ∧
        graphMatchingNum (leadingLexGraph U) ≤ k ∧
        Module.finrank F U = (leadingLexGraph U).card ∧
        Module.finrank F U ≤ max (k * (2 * k + 1)) (k * n - k * (k + 1) / 2)) ∧
      (∀ G' : Finset (Sym2 (Fin n)), G' ⊆ E → graphMatchingNum G' ≤ k →
        altGraphMatSpace F G' ≤ altGraphMatSpace F E ∧
        maxGenRank (sgnWeight F) (altGraphMatSpace F G') ≤ 2 * k ∧
        Module.finrank F (altGraphMatSpace F G') = G'.card)
  -- Remark 1.9 sharpness realizations (`K_{2k+1}` and clique-star `S_{n,k}`).
  rem_1_9_sharpness :
    ∀ (F : Type) [Field F] (k n : ℕ),
      (2 * k + 1 ≤ n →
        ∃ E₁ : Finset (Sym2 (Fin n)), (∀ e ∈ E₁, ¬ e.IsDiag) ∧
          graphMatchingNum E₁ ≤ k ∧
          maxGenRank (sgnWeight F) (altGraphMatSpace F E₁) ≤ 2 * k ∧
          Module.finrank F (altGraphMatSpace F E₁) = k * (2 * k + 1)) ∧
      (k ≤ n →
        ∃ E₂ : Finset (Sym2 (Fin n)), (∀ e ∈ E₂, ¬ e.IsDiag) ∧
          graphMatchingNum E₂ ≤ k ∧
          maxGenRank (sgnWeight F) (altGraphMatSpace F E₂) ≤ 2 * k ∧
          Module.finrank F (altGraphMatSpace F E₂) = k * n - k * (k + 1) / 2)
  -- Remark 1.9 characteristic-2 looped symmetric contrast.
  rem_1_9_gf2_loops :
    (∀ (n : ℕ) (S : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))),
      (∀ A ∈ S, Aᵀ = A) → ∃ A ∈ S, matchingCount (matchingEdges S) ≤ A.rank) ∧
    (∃ S : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)),
      (∀ A ∈ S, IsWeaklySymmetric A) ∧ 3 ≤ loopMatchingWeight (matchingEdges S) ∧
      ∀ A ∈ S, A.rank < 3) ∧
    (∃ S : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      (∀ A ∈ S, Aᵀ = A) ∧ maxGenRank (sgnWeight (ZMod 2)) S ≤ 2 ∧
      Module.finrank (ZMod 2) S = 3 ∧
      Module.finrank (ZMod 2) (altGraphMatSpace (ZMod 2) {s((0 : Fin 2), 1)}) = 1)
  -- Negative control: `k = 1, n = 2` permanent-rank `1` non-strip counterexample.
  neg_ctrl_k_eq_1_n_2 :
    ∀ {F : Type} [Field F], (2 : F) ≠ 0 →
      ∃ S : Submodule F (Matrix (Fin 2) (Fin 2) F),
        maxGenRank (trivWeight F) S ≤ 1 ∧ Module.finrank F S = 1 * (1 + 1) ∧
        ¬ (∃ I : Finset (Fin 2), I.card = 1 ∧ (S = rowStripSpace F I ∨ S = colStripSpace F I))
  -- Negative control: `ZMod 2` `3 × 3` permanent-rank `1` non-strip counterexample.
  neg_ctrl_zmod2_dim3 :
    ∃ S : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)),
      maxGenRank (trivWeight (ZMod 2)) S ≤ 1 ∧ Module.finrank (ZMod 2) S = 1 * 3 ∧
      ¬ (∃ I : Finset (Fin 3), I.card = 1 ∧
        (S = rowStripSpace (ZMod 2) I ∨ S = colStripSpace (ZMod 2) I))

/-- Canonical witness of `GMS22GenRankPackage`. -/
theorem gms22GenRankPackage : GMS22GenRankPackage where
  claim_2_1 := fun ω hω B => gms22_claim_2_1 ω hω B
  prop_2_2 := fun ω hω S M hM => gms22_prop_2_2 ω hω S M hM
  thm_1_5 := fun {_ _ k _ _} ω hω B _ => gms22_thm_1_5 (k := k) ω hω B
  cor_1_6 := fun ω hω hmn S hrk => gms22_cor_1_6 ω hω hmn S hrk
  thm_1_7 := fun h2 hk hguard S hrk hdim => gms22_thm_1_7 h2 hk hguard S hrk hdim
  claim_4_1 := fun F _ E => gms22_claim_4_1 F E
  thm_4_2 := fun U halt => gms22_thm_4_2 U halt
  thm_4_2_not_atLeast3 := fun hF ω hω U halt => gms22_thm_4_2_not_atLeast3 hF ω hω U halt
  thm_1_8 := fun hsimple => gms22_thm_1_8 hsimple
  rem_1_9_sharpness := fun F _ k n => gms22_rem_1_9_sharpness F k n
  rem_1_9_gf2_loops := gms22_rem_1_9_gf2_loops
  neg_ctrl_k_eq_1_n_2 := fun h2 => gms22_negative_control_prop_3_1_k_eq_1 h2
  neg_ctrl_zmod2_dim3 := gms22_negative_control_zmod2_dim3_perRank1

/-! ## Section 2: Bridge to Non-Commutative Rank & Shrunk Subspaces -/

/-- The linear matrix subspace `span_F {A_0, ..., A_{m-1}}` generated by a tuple `A : MatrixSpace F m n`. -/
def matrixTupleSpan {F : Type*} [Field F] {m n : ℕ} (A : MatrixSpace F m n) :
    Submodule F (Matrix (Fin n) (Fin n) F) :=
  Submodule.span F (Set.range A)

/-- Membership in `matrixTupleSpan A` coincides exactly with `InMatrixSpan A`. -/
theorem mem_matrixTupleSpan_iff_inMatrixSpan {F : Type*} [Field F] {m n : ℕ}
    (A : MatrixSpace F m n) (M : Matrix (Fin n) (Fin n) F) :
    M ∈ matrixTupleSpan A ↔ InMatrixSpan A M := by
  unfold matrixTupleSpan InMatrixSpan
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, hc.symm⟩

/-- A `c`-shrunk subspace `V` of `A : MatrixSpace F m n` immediately bounds the maximal ordinary rank
`maxGenRank (sgnWeight F) (matrixTupleSpan A) ≤ n - c`, the `leadingLexSet` bipartite matching number,
and the subspace dimension `(n - c) * n`; when every generator `A i` is alternating, it also halves
the matching bound on `leadingLexGraph (matrixTupleSpan A)`. -/
theorem iqs_cShrunk_implies_gms22_bounds {F : Type*} [Field F] {m n c : ℕ}
    {A : MatrixSpace F m n} {V : Submodule F (Fin n → F)} (hc : IsCShrunk A V c) :
    maxGenRank (sgnWeight F) (matrixTupleSpan A) ≤ n - c ∧
    bipartiteMatchingNum (fun i j => (i, j) ∈ leadingLexSet (matrixTupleSpan A)) ≤ n - c ∧
    Module.finrank F (matrixTupleSpan A) ≤ (n - c) * n ∧
    ((∀ i : Fin m, IsAlternating (A i)) →
      2 * graphMatchingNum (leadingLexGraph (matrixTupleSpan A)) ≤ n - c) := by
  have hmax : maxGenRank (sgnWeight F) (matrixTupleSpan A) ≤ n - c := by
    rw [maxGenRank_le_iff]
    intro M hM
    rw [genRank_sgn_eq_rank]
    have hspan : InMatrixSpan A M := (mem_matrixTupleSpan_iff_inMatrixSpan A M).mp hM
    have hrk := rank_le_of_inMatrixSpan_subspace hspan V
    unfold IsCShrunk at hc
    omega
  have hbip : bipartiteMatchingNum (fun i j => (i, j) ∈ leadingLexSet (matrixTupleSpan A)) ≤ n - c :=
    le_trans (bipartiteMatchingNum_leadingLexSet_le_maxGenRank (sgnWeight F)
      (sgnWeight_nonvanishing F) (matrixTupleSpan A)) hmax
  have hdim : Module.finrank F (matrixTupleSpan A) ≤ (n - c) * n :=
    gms22_cor_1_6 (sgnWeight F) (sgnWeight_nonvanishing F) (le_refl n) (matrixTupleSpan A) hmax
  refine ⟨hmax, hbip, hdim, fun halt => ?_⟩
  have hsp_alt : ∀ M ∈ matrixTupleSpan A, IsAlternating M := by
    intro M hM
    obtain ⟨f, hf⟩ := (mem_matrixTupleSpan_iff_inMatrixSpan A M).mp hM
    rw [hf]
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun k _ => by rw [(halt k).1 i, mul_zero]
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(halt k).2 i j, mul_neg]
  exact le_trans (gms22_thm_4_2 (matrixTupleSpan A) hsp_alt) hmax

/-- Full commutative rank `maxGenRank (sgnWeight F) (matrixTupleSpan A) = n` certifies full
non-commutative rank (`IsFullNCRankFR A`): no nontrivial shrunk subspace can exist. -/
theorem fullMaxGenRank_implies_isFullNCRankFR {F : Type*} [Field F] {m n : ℕ}
    {A : MatrixSpace F m n} (hfull : n ≤ maxGenRank (sgnWeight F) (matrixTupleSpan A)) :
    IsFullNCRankFR A := by
  intro V
  by_contra hlt
  have hc : IsCShrunk A V 1 := by
    unfold IsCShrunk
    omega
  have hV_le : Module.finrank F V ≤ n :=
    (Submodule.finrank_le V).trans (by rw [Module.finrank_pi, Fintype.card_fin])
  have hle := (iqs_cShrunk_implies_gms22_bounds hc).1
  omega

/-! ## Section 3: The `K_3` Alternating Space & Characteristic-2/3 Edmonds Separation -/

/-- The `3`-edge simple complete graph `K_3` on `Fin 3`. -/
def complete3Edges : Finset (Sym2 (Fin 3)) :=
  {s((0 : Fin 3), 1), s((0 : Fin 3), 2), s((1 : Fin 3), 2)}

/-- Every edge of `complete3Edges` is non-diagonal. -/
theorem complete3Edges_simple : ∀ e ∈ complete3Edges, ¬ e.IsDiag := by
  intro e he
  simp only [complete3Edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [Sym2.mk_isDiag_iff]

/-- The simple matching number of `K_3` equals `1`. -/
theorem graphMatchingNum_complete3Edges : graphMatchingNum complete3Edges = 1 := by
  classical
  unfold graphMatchingNum matchingCount
  rw [Finset.filter_true_of_mem complete3Edges_simple]
  apply le_antisymm
  · refine Finset.sup_le fun M hM => ?_
    have hM' := (Finset.mem_filter.mp hM).2
    refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
    by_contra hne
    have hs₁ := hM'.1 h1
    have hs₂ := hM'.1 h2
    simp only [complete3Edges, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl
    · exact hne rfl
    · exact hM'.2 _ h1 _ h2 hne 0 (by simp [Sym2.mem_iff]) (by simp [Sym2.mem_iff])
    · exact hM'.2 _ h1 _ h2 hne 1 (by simp [Sym2.mem_iff]) (by simp [Sym2.mem_iff])
    · exact hM'.2 _ h1 _ h2 hne 0 (by simp [Sym2.mem_iff]) (by simp [Sym2.mem_iff])
    · exact hne rfl
    · exact hM'.2 _ h1 _ h2 hne 2 (by simp [Sym2.mem_iff]) (by simp [Sym2.mem_iff])
    · exact hM'.2 _ h1 _ h2 hne 1 (by simp [Sym2.mem_iff]) (by simp [Sym2.mem_iff])
    · exact hM'.2 _ h1 _ h2 hne 2 (by simp [Sym2.mem_iff]) (by simp [Sym2.mem_iff])
    · exact hne rfl
  · have hsingle : IsLoopMatching complete3Edges {s((0 : Fin 3), 1)} := by
      refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), fun e₁ h1 e₂ h2 hne => ?_⟩
      rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne
      exact absurd rfl hne
    have hle : ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))).card ≤
        (Finset.univ.filter (IsLoopMatching complete3Edges)).sup Finset.card :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsingle⟩)
    simpa using hle

/-- Over every field `F`, the span of the `3 × 3` alternating Edmonds witness tuple `skew3Tuple F`
coincides with the alternating graphical space `altGraphMatSpace F complete3Edges`. -/
theorem matrixTupleSpan_skew3_eq_altGraphMatSpace (F : Type*) [Field F] :
    matrixTupleSpan (skew3Tuple F) = altGraphMatSpace F complete3Edges := by
  apply le_antisymm
  · unfold matrixTupleSpan
    rw [Submodule.span_le]
    rintro M ⟨k, rfl⟩
    refine ⟨⟨fun i => ?_, fun i j => ?_⟩, fun i j hij => ?_⟩
    · fin_cases k <;> fin_cases i <;> simp [skew3Tuple]
    · fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [skew3Tuple]
    · fin_cases k <;> fin_cases i <;> fin_cases j <;>
        simp [skew3Tuple, complete3Edges] at hij ⊢
  · intro M hM
    rw [mem_matrixTupleSpan_iff_inMatrixSpan]
    refine ⟨![M 0 1, M 0 2, M 1 2], ?_⟩
    ext i j
    have h00 : M 0 0 = 0 := hM.1.1 0
    have h11 : M 1 1 = 0 := hM.1.1 1
    have h22 : M 2 2 = 0 := hM.1.1 2
    have h10 : M 1 0 = -M 0 1 := hM.1.2 1 0
    have h20 : M 2 0 = -M 0 2 := hM.1.2 2 0
    have h21 : M 2 1 = -M 1 2 := hM.1.2 2 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.sum_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, skew3Tuple,
        h00, h11, h22, h10, h20, h21]

/-- Over every field `F`, `matrixTupleSpan (skew3Tuple F)` has `maxGenRank = 2` (by GMS22 Claim 4.1
and `ν(K_3) = 1`) and dimension `3` (by `finrank_altGraphMatSpace_simple`). -/
theorem skew3_maxGenRank_and_finrank (F : Type*) [Field F] :
    maxGenRank (sgnWeight F) (matrixTupleSpan (skew3Tuple F)) = 2 ∧
    Module.finrank F (matrixTupleSpan (skew3Tuple F)) = 3 := by
  rw [matrixTupleSpan_skew3_eq_altGraphMatSpace F]
  constructor
  · rw [gms22_claim_4_1 F complete3Edges, graphMatchingNum_complete3Edges]
  · rw [finrank_altGraphMatSpace_simple F complete3Edges_simple]
    decide

/-- **Grand Synthesis (`gms22_iqs_grand_synthesis`):**
Unites the Meshulam (2017) and Guterman–Meshulam–Spiridonov (2023) packages with the live
`PNP.IQSArbitraryCharNonCommRankCore` Edmonds / Derksen–Makam separation:
1. Packaged Meshulam (2017) and GMS22 theorems (`Meshulam17Package`, `GMS22GenRankPackage`).
2. `skew3Tuple F` spans `altGraphMatSpace F complete3Edges` of dimension `3` and commutative rank
   `2 = 2 * ν(K_3) < 3` over every field `F`, preventing `1 × 1` blow-up regularity while achieving
   `BlowupRegularAt _ 2`.
3. Over `ZMod 2` and `ZMod 3`, `skew3Tuple` strictly separates commutative generalized rank
   (`maxGenRank = 2`, `¬ BlowupRegularAt _ 1`) from full non-commutative rank (`IsFullNCRankFR`,
   `BlowupRegularAt _ 2`).
4. Characteristic-2 contrast: unlike alternating spaces (`maxGenRank = 2` on `K_3`, `dim = 1` on `K_2`),
   symmetric matrices over `ZMod 2` gain loops (`dim = 3` on `2 × 2`) and violate the `2 * ν` bound
   for weakly symmetric spaces (`3 ≤ loopMatchingWeight`, `rank < 3`). -/
theorem gms22_iqs_grand_synthesis :
    Meshulam17Package ∧
    GMS22GenRankPackage ∧
    (∀ (F : Type*) [Field F],
      matrixTupleSpan (skew3Tuple F) = altGraphMatSpace F complete3Edges ∧
      maxGenRank (sgnWeight F) (matrixTupleSpan (skew3Tuple F)) = 2 ∧
      Module.finrank F (matrixTupleSpan (skew3Tuple F)) = 3 ∧
      ¬ BlowupRegularAt (skew3Tuple F) 1 ∧
      BlowupRegularAt (skew3Tuple F) 2) ∧
    ((¬ BlowupRegularAt (skew3Tuple (ZMod 2)) 1 ∧
        BlowupRegularAt (skew3Tuple (ZMod 2)) 2 ∧
        IsFullNCRankFR (skew3Tuple (ZMod 2)) ∧
        maxGenRank (sgnWeight (ZMod 2)) (matrixTupleSpan (skew3Tuple (ZMod 2))) = 2) ∧
     (¬ BlowupRegularAt (skew3Tuple (ZMod 3)) 1 ∧
        BlowupRegularAt (skew3Tuple (ZMod 3)) 2 ∧
        IsFullNCRankFR (skew3Tuple (ZMod 3)) ∧
        maxGenRank (sgnWeight (ZMod 3)) (matrixTupleSpan (skew3Tuple (ZMod 3))) = 2)) := by
  refine ⟨meshulam17Package, gms22GenRankPackage, ?_, ?_⟩
  · intro F _
    exact ⟨matrixTupleSpan_skew3_eq_altGraphMatSpace F,
      (skew3_maxGenRank_and_finrank F).1,
      (skew3_maxGenRank_and_finrank F).2,
      skew3_not_blowupRegular_one,
      (skew3_blowup2_invertible F).2.1⟩
  · have hw := witness_poschar_commRank_lt_ncRank_f2_f3
    exact ⟨⟨hw.1.1, hw.1.2.1, hw.1.2.2, (skew3_maxGenRank_and_finrank (ZMod 2)).1⟩,
      ⟨hw.2.1, hw.2.2.1, hw.2.2.2, (skew3_maxGenRank_and_finrank (ZMod 3)).1⟩⟩

end PNP.GMS22GenRankAtlas
