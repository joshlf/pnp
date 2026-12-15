/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IQSArbitraryCharNonCommRankCore
import PNP.DerksenMakamMatrixSemiInvariantsCore
import PNP.DM20BlowupRegularityCore
import PNP.DM20HigmanAndPartitionRepairTheorem
import PNP.DM20RefutationAndF2CommutatorCore

/-!
# The Regularity Lemma Is False Over Small Fields — Unified Atlas (Derksen–Makam 2020)

Unified zero-black-box, zero-`Real`, zero-`ℚ`, zero-`MeasureTheory`, zero-direct-Mathlib-import
atlas packaging every definition, lemma, proposition, corollary, theorem, erratum repair, sharp
partition repair, universal nuclear refutation, concrete witness, and cross-anchor bridge for
Harm Derksen & Visu Makam, *"The regularity lemma is false over small fields"*, *Communications in
Algebra* 48(3):1335–1340 (2020) (`https://doi.org/10.1080/00927872.2019.1684507`,
`https://doi.org/10.48550/arXiv.1812.02223`):

1. **Cross-Anchor Bridges (`Section 1`):** bridges `DM20` blow-up ranks directly to
   `PNP.DerksenMakamMatrixSemiInvariantsCore` (`kronPencilEval`, `BlowupRegularAt`,
   `InSemiInvNullCone`, `skew3Tuple`) and `PNP.IQSArbitraryCharNonCommRankCore` (`MatrixSpace`,
   `InMatrixSpan`, `IsCShrunk`, `wongSeq`), including the `r = 0` blow-up regularity theorem vs.
   `r ≥ 1` non-divisibility contrast and the repaired vs. printed `Example 2.2` erratum.
2. **Kernel-Verified Concrete Witnesses (`Section 2`):** certifies the exact `M(d)` table for
   `d = 2..10` and its `{2, 3, 4, 6}` fixed-point classification, the explicit `d = 5, 𝔽_2`
   companion direct-sum counterexample `A_5 = C(x^2 + x + 1) ⊕ C(x^3 + x + 1)` (`det = 1`,
   `rk(D_{32,1}(I_5, A_5)) = 165 = 5 · 33`) alongside its repaired `M(5) = 10` (`s = 1024`)
   contrast, the `r = 0` boundary counterexample, and the complete inline `0`-black-box
   `Remark 4.3` over `ZMod 2` (`144` nonzero pairs, `finrank = 3`, `rk(X^{2,2}) = 13`).
3. **Master Package and Atlas Theorem (`Section 3`):** collects 100% of the paper together with
   all five formalized errata repairs, the sharp `M(d) = lcm(d, lcm(1..⌊d/2⌋))` repair of
   `Lemma 4.1` and `Theorem 1.4` for every finite field and every `d ≥ 2`, the universal `{2,3,4,6}`
   `iff` characterization refuting the published `s = |K|^d` bound everywhere outside `{2,3,4,6}`,
   and inline `Remark 4.3` in `DM20SmallFieldRegPackage` and `dm20_small_field_reg_atlas`.
-/

set_option autoImplicit false

namespace PNP.DM20SmallFieldRegAtlas

open PNP.IQSArbitraryCharNonCommRankCore
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.DM20BlowupRegularityCore
open PNP.DM20HigmanAndPartitionRepairTheorem
open PNP.DM20RefutationAndF2CommutatorCore

/-! ## Section 1: Cross-Anchor Bridges (`DerksenMakam` and `IQS`) -/

section AnchorBridges

/-- **Invariant-Theoretic Bridge to `DerksenMakamMatrixSemiInvariantsCore`:**
connects `linMatEval` with `kronPencilEval`, identifies `BlowupRegularAt L d` with maximal
`(d, d)` blow-up rank `n * d`, and characterizes `InSemiInvNullCone L` via strict blow-up rank
deficiency across all `d ≥ 1`. -/
theorem dm20_derksenMakam_regularity_bridge {K : Type*} [Field K] {m n : ℕ}
    (L : MatrixSpace K m n) :
    (∀ (d : ℕ) (B : Fin m → Matrix (Fin d) (Fin d) K),
      linMatEval L B = kronPencilEval L B) ∧
    (∀ d : ℕ, BlowupRegularAt L d ↔ linMatBlowupRank L d d = n * d) ∧
    (InSemiInvNullCone L ↔ ∀ d : ℕ, 1 ≤ d → linMatBlowupRank L d d < n * d) :=
  ⟨fun _ B => linMatEval_eq_kronPencilEval L B,
   fun _ => blowupRegularAt_iff_linMatBlowupRank_eq L,
   inSemiInvNullCone_iff_linMatBlowupRank_lt L⟩

/-- **Unpadded vs. Padded Blow-Up Regularity Contrast on `higmanBinomMat`:**
For every finite field `K`, every `d ≥ 2`, and every `r ≥ 1`, setting `s := |K|^{M(d)}`:
1. Without padding (`r = 0`), `higmanBinomMat K s` IS blow-up regular at dimension `d`
   (`BlowupRegularAt (higmanBinomMat K s) d` and `SatisfiesRegularityAt`), witnessed by the
   involution `L(0, I_d)` with `M^2 = I_{sd}`.
2. With padding (`r ≥ 1`), `padLinMat (higmanBinomMat K s) r` is NOT blow-up regular at
   dimension `d` and violates `SatisfiesRegularityAt`. -/
theorem dm20_higmanBinom_r_zero_vs_pos_bridge {K : Type*} [Field K] [Fintype K] {d r : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) :
    let s := (Fintype.card K) ^ partitionLcm d
    (BlowupRegularAt (higmanBinomMat K s) d ∧
      SatisfiesRegularityAt (subspaceOfLinMat (higmanBinomMat K s)) d) ∧
    (¬ BlowupRegularAt (padLinMat (higmanBinomMat K s) r) d ∧
      ¬ SatisfiesRegularityAt (subspaceOfLinMat (padLinMat (higmanBinomMat K s) r)) d) := by
  intro s
  have hs : 2 ≤ s := two_le_card_pow (partitionLcm_pos (by omega))
  have hr0 := higmanBinomMat_r_zero_regular (K := K) (d := d) hs
  have hreg0 : BlowupRegularAt (higmanBinomMat K s) d :=
    (blowupRegularAt_iff_linMatBlowupRank_eq (higmanBinomMat K s)).mpr hr0.1
  have hlem := repaired_lemma_4_1 (K := K) hd
  have hcor := corollary_3_3_freeAlgebra (K := K) (d := d) (r := r) (by omega) hr
    (higmanBinomMat K s) (binomPoly K s)
    (higmanBinomMat_isHigmanLinearization hs) hlem.2.1 hlem.2.2
  have hlt : linMatBlowupRank (padLinMat (higmanBinomMat K s) r) d d < d * (s + r) := by
    rw [linMatBlowupRank_eq_subspaceBlowupRank]
    exact hcor.2.1
  have hnotreg : ¬ BlowupRegularAt (padLinMat (higmanBinomMat K s) r) d := by
    rw [blowupRegularAt_iff_linMatBlowupRank_eq]
    have hcomm : (s + r) * d = d * (s + r) := Nat.mul_comm (s + r) d
    omega
  exact ⟨⟨hreg0, hr0.2⟩, ⟨hnotreg, hcor.2.2⟩⟩

/-- **Non-Commutative Rank Bridge to `IQSArbitraryCharNonCommRankCore`:**
identifies `subspaceOfLinMat L` with `InMatrixSpan L`, bounds `subspaceBlowupRank` under any
`IsCShrunk` certificate, and bounds `subspaceBlowupRank` via the stabilized second Wong
subspace `wongSeq`. -/
theorem dm20_iqs_noncomm_rank_bridge {K : Type*} [Field K] {m n : ℕ}
    (L : MatrixSpace K m n) :
    (∀ M : Matrix (Fin n) (Fin n) K, M ∈ subspaceOfLinMat L ↔ InMatrixSpan L M) ∧
    (∀ (d c : ℕ) (V : Submodule K (Fin n → K)),
      IsCShrunk L V c → subspaceBlowupRank (subspaceOfLinMat L) d d + d * c ≤ n * d) ∧
    (1 ≤ n → ∀ (d : ℕ) (A₀ : Matrix (Fin n) (Fin n) K),
      imageSubspace L (wongSeq L A₀ n) ≤ LinearMap.range A₀.mulVecLin →
      subspaceBlowupRank (subspaceOfLinMat L) d d ≤ d * A₀.rank) :=
  ⟨fun M => mem_subspaceOfLinMat_iff_inMatrixSpan L M,
   fun _ _ _ hsh => cShrunk_implies_subspaceBlowupRank_le L hsh,
   fun hn _ A₀ hcont => wongSeq_limit_caps_subspaceBlowupRank hn L A₀ hcont⟩

/-- **Bridge for Repaired `Example 2.2` (`skew3Tuple`) and Published Bottom-Row Erratum:**
`example22LinMat R` is definitionally `DerksenMakamMatrixSemiInvariantsCore.skew3Tuple R`,
parametrizes zero-diagonal skew-symmetric `3 × 3` matrices, substitutes `[-A_2, -A_3, 0]` in its
bottom block row, and disagrees with the published `[-A_3, -A_2, 0]` typo over every nontrivial
ring `R`. -/
theorem dm20_skew3_example22_bridge {R : Type*} [Ring R] [Nontrivial R] :
    example22LinMat R = skew3Tuple R ∧
    (∀ M : Matrix (Fin 3) (Fin 3) R,
      (∃ a : Fin 3 → R, linMatScalarEval (example22LinMat R) a = M) ↔
        (M.transpose = -M ∧ ∀ i : Fin 3, M i i = 0)) ∧
    (∀ {r s : ℕ} (A : Fin 3 → Matrix (Fin r) (Fin s) R),
      example22PrintedEval A = linMatEval (example22LinMat R) A ↔ A 1 = A 2) ∧
    (∃ A : Fin 3 → Matrix (Fin 1) (Fin 1) R,
      example22PrintedEval A ≠ linMatEval (example22LinMat R) A) :=
  ⟨rfl, example22_scalarEval_skew_iff, example22_printed_erratum.1, example22_printed_erratum.2⟩

end AnchorBridges

/-! ## Section 2: Consolidated Kernel-Verified Concrete Witnesses -/

section ConcreteWitnesses

/-- **Exact `M(d) = lcm(d, lcm(1..⌊d/2⌋))` Table (`d = 2..10`) and Fixed-Point Classification:**
certifies all values `M(2..10)` and the exact equivalence `M(d) = d ↔ d ∈ {2, 3, 4, 6}`. -/
theorem dm20_concrete_partition_lcm_table :
    (partitionLcm 2 = 2 ∧ partitionLcm 3 = 3 ∧ partitionLcm 4 = 4 ∧
      partitionLcm 5 = 10 ∧ partitionLcm 6 = 6 ∧ partitionLcm 7 = 42 ∧
      partitionLcm 8 = 24 ∧ partitionLcm 9 = 36 ∧ partitionLcm 10 = 60) ∧
    (∀ d : ℕ, 2 ≤ d → (partitionLcm d = d ↔ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6)) :=
  ⟨partitionLcm_small, fun _ hd => partitionLcm_eq_self_iff hd⟩

/-- **Concrete `d = 5, 𝔽_2` Refutation (`s = 32, n = 33`) and Repaired Contrast (`s = 1024`):**
for `A_5 = C(x^2 + x + 1) ⊕ C(x^3 + x + 1) ∈ Mat_{5,5}(ZMod 2)`:
- Published `Lemma 4.1` fails: `det(A_5^{32} - A_5) = 1` and `rank(A_5^{32} - A_5) = 5`.
- Published `Theorem 1.4` fails: `rk(D_{32,1}(I_5, A_5)) = 165 = 5 · 33` and
  `rk(X_{32,1}^{5,5}) = 165` (`SatisfiesRegularityAt X_{32,1} 5`).
- Repaired `M(5) = 10` (`s = 1024`) succeeds: `det(A_5^{1024} - A_5) = 0` and
  `¬ SatisfiesRegularityAt X_{1024,1} 5`. -/
theorem dm20_concrete_d5_f2_refutation_and_repair :
    ((counterexA5 ^ 32 - counterexA5).det = 1 ∧
      (counterexA5 ^ 32 - counterexA5).rank = 5) ∧
    ((linMatEval (padLinMat (higmanBinomMat (ZMod 2) 32) 1)
        (Fin.cons 1 (fun _ => counterexA5))).rank = 165 ∧
      subspaceBlowupRank
        (subspaceOfLinMat (padLinMat (higmanBinomMat (ZMod 2) 32) 1)) 5 5 = 165 ∧
      SatisfiesRegularityAt
        (subspaceOfLinMat (padLinMat (higmanBinomMat (ZMod 2) 32) 1)) 5) ∧
    ((counterexA5 ^ 1024 - counterexA5).det = 0 ∧
      ¬ SatisfiesRegularityAt
        (subspaceOfLinMat (padLinMat (higmanBinomMat (ZMod 2) 1024) 1)) 5) :=
  ⟨⟨refutation_lemma_4_1_d5_f2.1, refutation_lemma_4_1_d5_f2.2.1⟩,
   refutation_theorem_1_4_d5_f2,
   repaired_d5_f2_contrast⟩

/-- **Concrete `Remark 4.3` Inline `0`-Black-Box Certificate over `ZMod 2`:**
1. `det([A, B]^2 + [A, B]) = 0` for all `A, B ∈ Mat_{2,2}(ZMod 2)`,
2. Exactly `144` of the `256` pairs `(A, B)` satisfy `[A, B]^2 + [A, B] ≠ 0`,
3. `remark43LinMat (ZMod 2)` matches the `7 × 7` matrix `remark43Matrix d a b` (dropping the
   unused phantom variable `c`), has exact dimension `3`, and achieves exact blow-up rank
   `rk(X^{2,2}) = 13` violating `SatisfiesRegularityAt X 2`. -/
theorem dm20_concrete_remark43_f2_certificate :
    (∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), (commutatorSqAdd A B).det = 0) ∧
    ((Finset.univ.filter fun p :
        Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2) =>
        commutatorSqAdd p.1 p.2 ≠ 0).card = 144) ∧
    (∀ d a b : ZMod 2,
      linMatScalarEval (remark43LinMat (ZMod 2)) ![d, a, b] = remark43Matrix d a b) ∧
    (Module.finrank (ZMod 2) (subspaceOfLinMat (remark43LinMat (ZMod 2))) = 3 ∧
      subspaceBlowupRank (subspaceOfLinMat (remark43LinMat (ZMod 2))) 2 2 = 13 ∧
      ¬ SatisfiesRegularityAt (subspaceOfLinMat (remark43LinMat (ZMod 2))) 2) :=
  ⟨commutatorSqAdd_det_eq_zero_f2,
   commutatorSqAdd_nonzero_count_f2,
   remark43LinMat_scalarEval_eq,
   remark43_complete_f2⟩

end ConcreteWitnesses

/-! ## Section 3: Master Package Structure and Flagship Atlas Theorem -/

/-- **Unified Derksen–Makam (2020) Theorem Package:**
bundles 100% of the paper together with all five errata repairs, the sharp `M(d)` partition
repair of `Lemma 4.1` and `Theorem 1.4`, the universal `{2, 3, 4, 6}` refutation and `iff`
characterization across all finite fields, inline `0`-black-box `Remark 4.3`, and cross-anchor
bridges to `DerksenMakamMatrixSemiInvariantsCore` and `IQSArbitraryCharNonCommRankCore`. -/
structure DM20SmallFieldRegPackage : Prop where
  -- Remark 2.5: Linear-matrix blow-up rank equals subspace blow-up rank for all shapes.
  remark_2_5_rank_eq :
    ∀ {K : Type} [Field K] {m p q r s : ℕ} (L : LinMat K m p q),
      linMatRank L = subspaceRank (subspaceOfLinMat L) ∧
      linMatBlowupRank L r s = subspaceBlowupRank (subspaceOfLinMat L) r s
  -- Repaired Example 2.2 and refutation of the published bottom-row typo.
  repaired_example_2_2 :
    ∀ {R : Type} [Ring R] [Nontrivial R],
      (∀ {r s : ℕ} (A : Fin 3 → Matrix (Fin r) (Fin s) R),
        example22PrintedEval A = linMatEval (example22LinMat R) A ↔ A 1 = A 2) ∧
      (∃ A : Fin 3 → Matrix (Fin 1) (Fin 1) R,
        example22PrintedEval A ≠ linMatEval (example22LinMat R) A)
  -- Proposition 3.2, Corollary 3.3, and sharp `r ≥ 1` boundary necessity (`r = 0` counterexample).
  prop_3_2_cor_3_3_and_r_pos :
    (∀ {K : Type} [Field K] {m s r d : ℕ}, 1 ≤ s → 1 ≤ r →
      ∀ (L : LinMat K (m + 1) s s) (p : FreeAlgebra K (Fin m)),
        IsHigmanLinearization L p →
        (∀ A : Fin m → Matrix (Fin d) (Fin d) K, (ncEval m d p A).det = 0) →
        ncEval m d p ≠ 0 →
        d * (s + r - 1) < subspaceBlowupRank (subspaceOfLinMat (padLinMat L r)) d d ∧
        subspaceBlowupRank (subspaceOfLinMat (padLinMat L r)) d d < d * (s + r) ∧
        ¬ SatisfiesRegularityAt (subspaceOfLinMat (padLinMat L r)) d) ∧
    (∀ {K : Type} [Field K] {s d : ℕ}, 2 ≤ s →
      linMatBlowupRank (higmanBinomMat K s) d d = s * d ∧
      SatisfiesRegularityAt (subspaceOfLinMat (higmanBinomMat K s)) d)
  -- Lemma 4.2: Explicit `s × s` Higman linearization of `T_1^s - T_1` and exact rank formula.
  lemma_4_2_higman_binom :
    (∀ {K : Type} [CommRing K] {s : ℕ}, 2 ≤ s →
      IsHigmanLinearization (higmanBinomMat K s) (binomPoly K s)) ∧
    (∀ {K : Type} [Field K] {s d : ℕ}, 2 ≤ s →
      ∀ A : Matrix (Fin d) (Fin d) K,
        (linMatEval (higmanBinomMat K s) (Fin.cons 1 (fun _ => A))).rank =
          d * (s - 1) + (A ^ s - A).rank)
  -- Sharp partition repair `M(d) = lcm(d, lcm(1..⌊d/2⌋))`: repaired Lemma 4.1 & Theorem 1.4
  -- for ALL finite fields `K`, ALL `d ≥ 2`, and ALL `n ≥ |K|^{M(d)} + 1`.
  repaired_lemma_4_1_and_theorem_1_4 :
    (∀ {K : Type} [Field K] [Fintype K] {d : ℕ}, 2 ≤ d →
      let s := (Fintype.card K) ^ partitionLcm d
      2 ≤ s ∧
      (∀ A : Fin 1 → Matrix (Fin d) (Fin d) K, (ncEval 1 d (binomPoly K s) A).det = 0) ∧
      ncEval 1 d (binomPoly K s) ≠ 0) ∧
    (∀ {K : Type} [Field K] [Fintype K] {d n : ℕ},
      2 ≤ d → (Fintype.card K) ^ partitionLcm d + 1 ≤ n →
      ∃ X : LinearMatrixSubspace K n n,
        Module.finrank K X = 2 ∧
        d * (n - 1) < subspaceBlowupRank X d d ∧
        subspaceBlowupRank X d d < d * n ∧
        ¬ SatisfiesRegularityAt X d)
  -- Universal `{2, 3, 4, 6}` equivalence and nuclear refutation of published Lemma 4.1 & Thm 1.4
  -- across ALL finite fields `K` and ALL `d ∈ {5} ∪ {d ≥ 7}`.
  universal_refutation_and_iff :
    (∀ {K : Type} [Field K] [Fintype K] {d : ℕ}, 2 ≤ d →
      ((∀ A : Matrix (Fin d) (Fin d) K, (A ^ ((Fintype.card K) ^ d) - A).det = 0) ↔
        (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6))) ∧
    (∀ {K : Type} [Field K] [Fintype K] {d n : ℕ},
      2 ≤ d → (Fintype.card K) ^ d + 1 ≤ n →
      (¬ SatisfiesRegularityAt
          (subspaceOfLinMat (padLinMat (higmanBinomMat K ((Fintype.card K) ^ d))
            (n - (Fintype.card K) ^ d))) d ↔
        (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6)))
  -- Concrete `d = 5, ZMod 2` refutation (`A_5`, `rk = 165 = 5 * 33`) and `M(5) = 10` contrast.
  concrete_d5_f2_witness :
    (counterexA5 ^ 32 - counterexA5).det = 1 ∧
    (counterexA5 ^ 32 - counterexA5).rank = 5 ∧
    subspaceBlowupRank
      (subspaceOfLinMat (padLinMat (higmanBinomMat (ZMod 2) 32) 1)) 5 5 = 165 ∧
    SatisfiesRegularityAt
      (subspaceOfLinMat (padLinMat (higmanBinomMat (ZMod 2) 32) 1)) 5 ∧
    (counterexA5 ^ 1024 - counterexA5).det = 0 ∧
    ¬ SatisfiesRegularityAt
      (subspaceOfLinMat (padLinMat (higmanBinomMat (ZMod 2) 1024) 1)) 5
  -- Inline zero-black-box `Remark 4.3` (`[A, B]^2 + [A, B]` over `Mat_{2,2}(ZMod 2)`).
  inline_remark_4_3 :
    IsHigmanLinearization (remark43Higman (ZMod 2)) (commutatorSqAddPoly (ZMod 2)) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), (commutatorSqAdd A B).det = 0) ∧
    ((Finset.univ.filter fun p :
        Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2) =>
        commutatorSqAdd p.1 p.2 ≠ 0).card = 144) ∧
    Module.finrank (ZMod 2) (subspaceOfLinMat (remark43LinMat (ZMod 2))) = 3 ∧
    subspaceBlowupRank (subspaceOfLinMat (remark43LinMat (ZMod 2))) 2 2 = 13 ∧
    ¬ SatisfiesRegularityAt (subspaceOfLinMat (remark43LinMat (ZMod 2))) 2
  -- Cross-anchor bridges to `DerksenMakamMatrixSemiInvariantsCore` and `IQSArbitraryCharNonCommRankCore`.
  anchor_bridges :
    (∀ {K : Type} [Field K] {m n d : ℕ} (L : MatrixSpace K m n),
      BlowupRegularAt L d ↔ linMatBlowupRank L d d = n * d) ∧
    (∀ {K : Type} [Field K] {m n : ℕ} (L : MatrixSpace K m n),
      InSemiInvNullCone L ↔ ∀ d : ℕ, 1 ≤ d → linMatBlowupRank L d d < n * d) ∧
    (∀ {K : Type} [Field K] {m n d c : ℕ} (L : MatrixSpace K m n)
      (V : Submodule K (Fin n → K)),
      IsCShrunk L V c → subspaceBlowupRank (subspaceOfLinMat L) d d + d * c ≤ n * d)

/-- **Master Atlas Theorem (`dm20_small_field_reg_atlas`):**
certifies the complete `DM20SmallFieldRegPackage` with zero custom axioms and zero direct
`Mathlib` imports. -/
theorem dm20_small_field_reg_atlas : DM20SmallFieldRegPackage where
  remark_2_5_rank_eq := fun L =>
    ⟨linMatRank_eq_subspaceRank L, linMatBlowupRank_eq_subspaceBlowupRank L⟩
  repaired_example_2_2 := example22_printed_erratum
  prop_3_2_cor_3_3_and_r_pos :=
    ⟨fun hs hr L p hL hsing hnz => corollary_3_3_freeAlgebra hs hr L p hL hsing hnz,
     fun hs => higmanBinomMat_r_zero_regular hs⟩
  lemma_4_2_higman_binom :=
    ⟨fun hs => higmanBinomMat_isHigmanLinearization hs,
     fun hs A => lemma_4_2_rank hs A⟩
  repaired_lemma_4_1_and_theorem_1_4 :=
    ⟨fun hd => repaired_lemma_4_1 hd,
     fun hd hn => repaired_theorem_1_4_subspace hd hn⟩
  universal_refutation_and_iff :=
    ⟨fun hd => published_lemma_4_1_iff hd,
     fun hd hn => published_theorem_1_4_iff hd hn⟩
  concrete_d5_f2_witness :=
    ⟨refutation_lemma_4_1_d5_f2.1,
     refutation_lemma_4_1_d5_f2.2.1,
     refutation_theorem_1_4_d5_f2.2.1,
     refutation_theorem_1_4_d5_f2.2.2,
     repaired_d5_f2_contrast.1,
     repaired_d5_f2_contrast.2⟩
  inline_remark_4_3 :=
    ⟨remark43Higman_isHigmanLinearization_f2,
     commutatorSqAdd_det_eq_zero_f2,
     commutatorSqAdd_nonzero_count_f2,
     remark43_complete_f2.1,
     remark43_complete_f2.2.1,
     remark43_complete_f2.2.2⟩
  anchor_bridges :=
    ⟨fun L => blowupRegularAt_iff_linMatBlowupRank_eq L,
     fun L => inSemiInvNullCone_iff_linMatBlowupRank_lt L,
     fun L _ hsh => cShrunk_implies_subspaceBlowupRank_le L hsh⟩

end PNP.DM20SmallFieldRegAtlas
