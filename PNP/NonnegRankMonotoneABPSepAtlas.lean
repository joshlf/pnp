/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NonnegRankWeakRankMeasuresCore
import PNP.RankTwoMonotoneABPTightnessCore
import PNP.NonnegRankVsMonotoneABPSepCore
import PNP.Nisan91ExactRankCharCore
import PNP.MonotoneAlgebraicCore
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.CommunicationComplexityClassesCore
import PNP.ACDM18UniformBMWordArithCore
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Unified Nonnegative Rank Measures & Monotone Algebraic Branching Program Separation Atlas

This capstone Atlas synthesizes our formalization of Sections 1–4.2 (up to Proposition 9) of
Fournier, Malod, Szusterman, and Tavenas (*Nonnegative rank measures and monotone algebraic
branching programs*, ECCC `TR19-100`, `https://eccc.weizmann.ac.il/report/2019/100/`) across three
core modules and nine repository bridge modules with zero Mathlib blanket imports:

1. **Section 1 — Nonnegative Rank Measures, Rank-`≤ 2` Tightness, Separation, & Galvin Bridge:**
   Unifies `Proposition 1`, `Proposition 2`, `Proposition 3`, `Proposition 4` (rational and ordered
   field perturbation without `Real.sqrt`), `Proposition 6`, `Proposition 8`, the `4 × 4`
   Cohen–Rothblum separation, `Claim 1`, `Lemma 1`, `Theorem 5`, `Lemma 3`, `Theorem 6`,
   `Corollary 1`, `Proposition 7`, `Theorem 7`, `Corollary 2`, `Proposition 9`, and the four
   constructive falsification witnesses `[TR19-100-E1..E4]`.
2. **Section 2 — Cross-Model Bridges & Clocked `BinaryMachine` Arithmetic:**
   Connects `TR19-100` `Theorem 5` directly to `PNP.Nisan91ExactRankCharCore`,
   `PNP.MonotoneAlgebraicCore` (`mVP`), `PNP.ConicalJuntaAndNonnegRankCore`,
   `PNP.CommunicationComplexityClassesCore`, and physical `Type 0` clocked `BinaryMachine` computation
   (`PNP.ACDM18UniformBMWordArithCore` and `PNP.HeytingFPBinaryBridge`).
3. **Section 3 — Peano-Free Barriers & Isolated `Peano`-Consistent Capstone:**
   Combines the Peano-free Relativization / Natural-Proofs / Algebrization / `V⁰`–`VTC⁰`–`VNC¹` /
   seven-way `¬InP satWord` barrier syntheses (`PNP.AlgebrizationBarrier`,
   `PNP.PichVTC0AndVNC1Unprovability`, `PNP.GrandBarrierSynthesis`), and isolates the
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` non-extensional counterexample
   and four-barrier synthesis into a dedicated capstone.
-/

namespace PNP.NonnegRankMonotoneABPSepAtlas

open scoped BigOperators

/-! ## Section 1: Unified `TR19-100` Nonnegative Rank Measures & ABP Separation -/

section TR19100RankAndABPSeparation

open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.NonnegRankWeakRankMeasuresCore
open PNP.RankTwoMonotoneABPTightnessCore
open PNP.NonnegRankVsMonotoneABPSepCore

/-- **Section 1a Atlas (`Prop 1..4`, `Prop 6`, `Prop 8`, Cohen–Rothblum `R`):**
Packages exact monotone and weakly monotone `NCABP` width characterizations (`Prop 1`, `Prop 3`),
cover and rank hierarchies (`Prop 2`, `Prop 8`), the Cohen–Rothblum `4 × 4` gap `3 < 4`, the
coordinate-hyperplane lemma (`Prop 6`), and the square-root-free ordered-field and `ℚ` perturbation
bounds (`Prop 4`, `[TR19-100-E2]`). -/
theorem tr19100_rank_measure_and_perturbation_atlas :
    (∀ {X Y F : Type} [Fintype X] [DecidableEq X] [CommSemiring F] [NoZeroDivisors F]
        (M : Matrix X Y F), covRank M ≤ weakNonnegRank M) ∧
    (∀ {X Y F : Type} [Fintype X] [DecidableEq X] [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
        (M : Matrix X Y F), (∀ x y, 0 ≤ M x y) → weakNonnegRank M ≤ nonnegRank M) ∧
    (∀ {X Y F : Type} [Fintype X] [DecidableEq X] [CommSemiring F] [NoZeroDivisors F]
        (M S : Matrix X Y F), (∀ x y, M x y ≠ 0 → S x y ≠ 0) →
        covPairRank M S ≤ weakNonnegRankPair M S) ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
        (cohenRothblumR F).rank = 3 ∧ covRank (cohenRothblumR F) = 4 ∧
        weakNonnegRank (cohenRothblumR F) = 4 ∧ nonnegRank (cohenRothblumR F) = 4) ∧
    (∀ {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n d : Nat}
        (B : NCABP F n d), IsMonotoneNCABP B → ∀ {f : NCPoly F n}, B.evalPoly = f →
        (∀ k : Fin (d + 1), nonnegRank (nisanMat f d k.val) ≤ B.width k) ∧
        ∑ k : Fin (d + 1), nonnegRank (nisanMat f d k.val) ≤ B.totalSize) ∧
    (∀ {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n d : Nat}
        {f : NCPoly F n}, IsHomogNCPoly d f → (∀ w, 0 ≤ ncCoeff w f) →
        ∀ i : Fin (d + 1), minMonNCABPWidth F d i f = nonnegRank (nisanMat f d i.val)) ∧
    (∀ {F : Type} [Field F] {n d : Nat} (B : NCABP F n d), IsWeaklyMonotoneNCABP B →
        ∀ {f : NCPoly F n}, B.evalPoly = f →
        (∀ k : Fin (d + 1), weakNonnegRank (nisanMat f d k.val) ≤ B.width k) ∧
        ∑ k : Fin (d + 1), weakNonnegRank (nisanMat f d k.val) ≤ B.totalSize) ∧
    (∀ {F : Type} [Field F] {n d : Nat} {f : NCPoly F n}, IsHomogNCPoly d f →
        ∀ i : Fin (d + 1), minWeakMonNCABPWidth F d i f = weakNonnegRank (nisanMat f d i.val)) ∧
    (∀ {α F : Type} [Semiring F] {m : Nat} {v : α → F} {c : Fin m → F} {u : Fin m → α → F},
        IsWeaklyMonotoneCombo v c u → ∀ I : α → Prop, (∀ x, I x → v x = 0) →
        (∀ j : Fin m, c j ≠ 0 → ∀ x, I x → u j x = 0) ∧
        ((∃ x, v x ≠ 0) → ∃ j₀ : Fin m, c j₀ ≠ 0 ∧ (∃ x, u j₀ x ≠ 0) ∧ ∀ x, I x → u j₀ x = 0)) ∧
    (∀ {X Y F : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Field F]
        [LinearOrder F] [IsStrictOrderedRing F] (M : Matrix X Y F), (∀ x y, 0 ≤ M x y) →
        ∀ {ε : F}, 0 < ε → ε ≤ prop4Threshold M ^ 2 →
        weakNonnegRank (M + ε • Matrix.of (fun (_ : X) (_ : Y) => (1 : F))) ≤ M.rank + 1 ∧
        covRank M ≤ nonnegRank (M + ε • Matrix.of (fun (_ : X) (_ : Y) => (1 : F)))) ∧
    (∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (M : Matrix X Y ℚ),
        (∀ x y, 0 ≤ M x y) →
        let ε := prop4Threshold M ^ 2
        0 < ε ∧ weakNonnegRank (M + ε • Matrix.of (fun (_ : X) (_ : Y) => (1 : ℚ))) ≤ M.rank + 1 ∧
        covRank M ≤ nonnegRank (M + ε • Matrix.of (fun (_ : X) (_ : Y) => (1 : ℚ)))) :=
  ⟨fun M => prop2_covRank_le_weakNonnegRank M,
   fun M hnn => prop2_weakNonnegRank_le_nonnegRank M hnn,
   fun M S hsupp => prop8_covPairRank_le_weakNonnegRankPair M S hsupp,
   fun F => cohenRothblumR_rank_vs_cov_sep F,
   fun B hB _ hf => prop1_monotone_width_ge_nonnegRank B hB hf,
   fun hf hnn i => prop1_minMonNCABPWidth_eq_nonnegRank hf hnn i,
   fun B hB _ hf => prop3_weaklyMonotone_width_ge_weakNonnegRank B hB hf,
   fun hf i => prop3_minWeakMonNCABPWidth_eq_weakNonnegRank hf i,
   fun hwm I hvI => prop6_coordHyperplane hwm I hvI,
   fun M hnn _ hε_pos hε_le => prop4_weak_vs_nonneg_perturbation M hnn hε_pos hε_le,
   fun M hnn => prop4_rat_perturbation M hnn⟩

/-- **Section 1b Atlas (`Claim 1`, `Lemmas 1/3`, `Theorems 5–7`, `Corollaries 1–2`, `Props 7/9`,
`[TR19-100-E1..E4]`):**
Synthesizes rank-`≤ 2` monotone tightness (`Theorem 5`) alongside `[TR19-100-E1]` (`pBad`), the
strict monotone-vs-rank separation (`Lemma 3`, `Theorem 6`, `Corollary 1`) alongside `[TR19-100-E3]`,
commutative projection non-cancellation (`Proposition 7`, `[TR19-100-E4]`, `Theorem 7`, `Corollary 2`),
and the Galvin exact-intersection cover bridge on elementary symmetric polynomials (`Proposition 9`). -/
theorem tr19100_tightness_sep_comm_and_galvin_atlas :
    (∀ {X Y F : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Field F]
        [LinearOrder F] [IsStrictOrderedRing F] [Nonempty Y] (M : Matrix X Y F),
        (∀ x y, 0 ≤ M x y) → M.rank ≤ 2 →
        ∃ (y₁ y₂ : Y) (α β : Y → F), (∀ y, 0 ≤ α y ∧ 0 ≤ β y) ∧
          ∀ x y, M x y = α y * M x y₁ + β y * M x y₂) ∧
    (∀ {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n d : Nat},
        1 ≤ d → ∀ {P : NCPoly F n}, IsHomogNCPoly d P → (∀ w, 0 ≤ ncCoeff w P) →
        (∀ k : Fin (d + 1), (nisanMat P d k.val).rank ≤ 2) →
        minMonNCABPSize F d P = ∑ k : Fin (d + 1), nonnegRank (nisanMat P d k.val) ∧
        (∀ k : Fin (d + 1), nonnegRank (nisanMat P d k.val) = (nisanMat P d k.val).rank) ∧
        minMonNCABPSize F d P = minNCABPSize F d P) ∧
    (∀ (F : Type) [Field F],
        (∀ k : Fin 3, (nisanMat (pBad F) 2 k.val).rank ≤ 2) ∧
        minNCABPSize F 2 (pBad F) = 4 ∧ minWeakMonNCABPSize F 2 (pBad F) = 5 ∧
        (∀ B : NCABP F 3 2, IsWeaklyMonotoneNCABP B → B.evalPoly = pBad F →
          3 ≤ B.width ⟨1, by omega⟩)) ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
        ((∑ k : Fin 4, nonnegRank (nisanMat (hPoly F) 3 k.val)) = 8 ∧
         minNCABPSize F 3 (hPoly F) = 8 ∧ minMonNCABPSize F 3 (hPoly F) = 9) ∧
        (minWeakMonNCABPSize F 3 (hPoly F) = 8 ∧
         (∑ k : Fin 4, weakNonnegRank (nisanMat (hPoly F) 3 k.val)) = 8) ∧
        ((∑ k : Fin 4, nonnegRank (nisanMat (pPoly F) 3 k.val)) = 8 ∧
         minNCABPSize F 3 (pPoly F) = 8 ∧ minMonNCABPSize F 3 (pPoly F) = 9) ∧
        minWeakMonNCABPSize F 3 (pPoly F) = 8) ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m n : Nat},
        1 ≤ m → 1 ≤ n →
        ((∑ k : Fin (3 * m + 1), (nisanMat (qPoly F m n) (3 * m) k.val).rank) = 7 * m * n - n + 2 ∧
         (∀ k : Fin (3 * m + 1), (nisanMat (qPoly F m n) (3 * m) k.val).rank =
           weakNonnegRank (nisanMat (qPoly F m n) (3 * m) k.val) ∧
           weakNonnegRank (nisanMat (qPoly F m n) (3 * m) k.val) =
             nonnegRank (nisanMat (qPoly F m n) (3 * m) k.val)) ∧
         minNCABPSize F (3 * m) (qPoly F m n) = 7 * m * n - n + 2 ∧
         minMonNCABPSize F (3 * m) (qPoly F m n) = 8 * m * n - n + 2) ∧
        minWeakMonNCABPSize F (3 * m) (qPoly F m n) = 7 * m * n - n + 2) ∧
    (∀ {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n d ℓ : Nat},
        ℓ ≤ d → ∀ {Q : NCPoly F n}, IsHomogNCPoly d Q → (∀ w, 0 ≤ ncCoeff w Q) →
        ∀ {P : MvPolynomial (Fin n) F}, ncToMvPoly Q = P →
        abelianizedNisanMat Q d ℓ ∈ ValidDecompMatrixSet P ℓ ∧
        (∀ u v, 0 ≤ abelianizedNisanMat Q d ℓ u v) ∧
        (∀ u v, abelianizedNisanMat Q d ℓ u v ≠ 0 → supportMatrix P ℓ (d - ℓ) u v ≠ 0)) ∧
    (∀ (F : Type) [Field F],
        IsHomogNCPoly 4 (e4Poly F) ∧ e4Poly F ≠ 0 ∧ nisanMat (e4Poly F) 4 2 ≠ 0 ∧
        ncToMvPoly (e4Poly F) = 0 ∧ abelianizedNisanMat (e4Poly F) 4 2 = 0) ∧
    (∀ {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n d : Nat}
        (B : NCABP F n d), IsMonotoneNCABP B → ∀ {P : MvPolynomial (Fin n) F},
        ncToMvPoly B.evalPoly = P →
        (∀ k : Fin (d + 1), abelianizedNisanMat B.evalPoly d k.val ∈ ValidDecompMatrixSet P k.val ∧
          (∀ u v, 0 ≤ abelianizedNisanMat B.evalPoly d k.val u v) ∧
          (∀ u v, abelianizedNisanMat B.evalPoly d k.val u v ≠ 0 →
            supportMatrix P k.val (d - k.val) u v ≠ 0) ∧
          nonnegRank (abelianizedNisanMat B.evalPoly d k.val) ≤ B.width k) ∧
        ∑ k : Fin (d + 1), nonnegRank (abelianizedNisanMat B.evalPoly d k.val) ≤ B.totalSize) ∧
    (∀ {F : Type} [Field F] {n d : Nat} (B : NCABP F n d) {P : MvPolynomial (Fin n) F},
        IsWeaklyMonotoneCommABP B P →
        (∀ k : Fin (d + 1), abelianizedNisanMat B.evalPoly d k.val ∈ ValidDecompMatrixSet P k.val ∧
          (∀ u v, abelianizedNisanMat B.evalPoly d k.val u v ≠ 0 →
            supportMatrix P k.val (d - k.val) u v ≠ 0) ∧
          weakNonnegRankPair (abelianizedNisanMat B.evalPoly d k.val)
            (supportMatrix P k.val (d - k.val)) ≤ B.width k) ∧
        ∑ k : Fin (d + 1), weakNonnegRankPair (abelianizedNisanMat B.evalPoly d k.val)
          (supportMatrix P k.val (d - k.val)) ≤ B.totalSize ∧
        (∀ k : Fin (d + 1), covPairRank (abelianizedNisanMat B.evalPoly d k.val)
          (supportMatrix P k.val (d - k.val)) ≤ B.width k) ∧
        ∑ k : Fin (d + 1), covPairRank (abelianizedNisanMat B.evalPoly d k.val)
          (supportMatrix P k.val (d - k.val)) ≤ B.totalSize) ∧
    (∀ {F : Type} [Field F] {n k j : Nat} (hj : j ≤ k) (_hk : k ≤ n) (B : NCABP F n k),
        IsWeaklyMonotoneCommABP B (elemSymmPoly F n k) →
        ∃ A : Fin (B.width ⟨j, Nat.lt_succ_of_le hj⟩) → Finset (Fin n),
          ∀ S : SubsetIndex n k, ∃ t, (A t ∩ S.1).card = j) ∧
    (minNCABPSize ℚ 3 (hPoly ℚ) = 8 ∧ minWeakMonNCABPSize ℚ 3 (hPoly ℚ) = 8 ∧
      minMonNCABPSize ℚ 3 (hPoly ℚ) = 9) :=
  ⟨fun M hnn hrk => claim1_nonneg_columns_generate M hnn hrk,
   fun hd _ hf hnn hrk => thm5_monotone_rank_le_two_tight hd hf hnn hrk,
   fun F => tr19100_e1_refutes_weaklyMonotone_lemma2_and_thm5 F,
   fun F => ⟨lemma3_monotone_vs_nonneg_rank_sep F, tr19100_e3_hPoly_weaklyMonotone_size_8 F,
     thm6_four_var_monotone_vs_nonneg_rank_sep F, tr19100_e3_pPoly_weaklyMonotone_size_8 F⟩,
   fun F => fun hm hn => ⟨cor1_monotone_vs_rank_gap F hm hn, tr19100_e3_qPoly_weaklyMonotone F hm hn⟩,
   fun hℓ _ hQ hnn _ hQP => prop7_comm_noncancel hℓ hQ hnn hQP,
   fun F => tr19100_e4_comm_cancel_counterexample F,
   fun B hB _ hBP => thm7_monotone_commutative_abp_lower_bound B hB hBP,
   fun B _ hB => let ht := thm7_weaklyMonotone_commutative_abp_lower_bound B hB
     let hc := cor2_weaklyMonotone_commutative_cov_lower_bound B hB
     ⟨ht.1, ht.2, hc.1, hc.2⟩,
   fun hj hk B hB => prop9_cor2_elemSymm_abp_galvin_bridge hj hk B hB,
   tr19100_core_results_bundle.1⟩

end TR19100RankAndABPSeparation

/-! ## Section 2: Cross-Model Complexity Bridges & Clocked `BinaryMachine` Arithmetic -/

section CrossModelComplexityAndClockedBM

open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.MonotoneAlgebraicCore
open PNP.DeterministicQueryLiftingCore
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.CommunicationComplexityClassesCore
open PNP.NonnegRankWeakRankMeasuresCore
open PNP.RankTwoMonotoneABPTightnessCore

/-- **Section 2a Atlas (Non-Commutative Algebraic, `mVP`, & Communication Complexity):**
Bridges `TR19-100` to `Nisan '91` formula size bounds (yielding the combined monotone-to-formula
collapse `minMonNCABPSize F d P ≤ (d + 1) * φ.size` whenever all Nisan layers have rank `≤ 2`),
`mVP` exponential circuit separation (`not_inMVP_of_exp_lower_bound`), deterministic communication
nonnegative-rank and rectangle-cover lower bounds (`covRank ≤ weakNonnegRank`,
`log₂(nonnegRank M_f) ≤ D^{cc}(f)`), and the Babai–Frankl–Simon communication inclusion hierarchy. -/
theorem tr19100_cross_model_complexity_atlas :
    (∀ (F : Type) [Field F] {n d : Nat} {f : NCPoly F n}, IsHomogNCPoly d f →
        (∀ B : NCABP F n d, B.evalPoly = f →
          (∀ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ B.width k) ∧
          ∑ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ B.totalSize) ∧
        (∃ B : NCABP F n d, B.evalPoly = f ∧
          (∀ k : Fin (d + 1), B.width k = (nisanMat f d k.val).rank) ∧
          B.totalSize = ∑ k : Fin (d + 1), (nisanMat f d k.val).rank) ∧
        minNCABPSize F d f = ∑ k : Fin (d + 1), (nisanMat f d k.val).rank ∧
        (∀ φ : NCFormula F n, φ.eval = f →
          ∑ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ (d + 1) * φ.size)) ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n d : Nat},
        1 ≤ d → ∀ {P : NCPoly F n}, IsHomogNCPoly d P → (∀ w, 0 ≤ ncCoeff w P) →
        (∀ k : Fin (d + 1), (nisanMat P d k.val).rank ≤ 2) →
        minMonNCABPSize F d P = minNCABPSize F d P ∧
        ∀ φ : NCFormula F n, φ.eval = P → minMonNCABPSize F d P ≤ (d + 1) * φ.size) ∧
    (∀ {F : PolyFamily} {n₀ step a b : Nat}, 1 ≤ step →
        (∀ n : Nat, n₀ ≤ n → ∀ C : MonotoneAlgCirc (F.numVars n), C.WellFormed →
          (∀ x : Fin (F.numVars n) → Int, evalMonotone C x = F.eval n x) →
          2 ^ (n / step) ≤ a * (n + 1) ^ b * C.size) → ¬ InMVP F) ∧
    (∀ {X Y F : Type} [Fintype X] [DecidableEq X] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
        {f : X → Y → Bool} (π : DetCommProtocol X Y Bool), π.ComputesFn f →
        covRank (commMatrix F f) ≤ weakNonnegRank (commMatrix F f) ∧
        Nat.log 2 (nonnegRank (commMatrix F f)) ≤ π.ccCost) ∧
    (∀ F : CommFamily,
        (InPcc F → InZPPcc F) ∧ (InZPPcc F → InRPcc F) ∧ (InZPPcc F → InCoRPcc F) ∧
        (InRPcc F → InBPPcc F) ∧ (InCoRPcc F → InBPPcc F) ∧ (InBPPcc F → InMAcc F) ∧
        (InMAcc F → InAMcc F) ∧ (InAMcc F → InPi2cc F) ∧ (InMAcc F → InSigma2cc F) ∧
        (InPcc F → InUPcc F) ∧ (InUPcc F → InNPcc F) ∧ (InNPcc F → InMAcc F) ∧
        (InNPcc F → InSigma2cc F) ∧ (InCoNPcc F → InPi2cc F) ∧ (InCoNPcc F → InSigma2cc F) ∧
        (InPcc F ↔ InNPcc F ∧ InCoNPcc F)) :=
  ⟨fun F => fun hf => nisan91_exact_rank_characterization F hf,
   fun F => fun hd => fun hf hnn hrk =>
     let ht := thm5_monotone_rank_le_two_tight hd hf hnn hrk
     let hn := nisan91_exact_rank_characterization F hf
     ⟨ht.2.2, fun φ hφ => ht.2.2 ▸ hn.2.2.1 ▸ hn.2.2.2 φ hφ⟩,
   fun hstep hlb => not_inMVP_of_exp_lower_bound hstep hlb,
   fun π hF => ⟨prop2_covRank_le_weakNonnegRank _, log2_nonnegRank_le_ccCost π hF⟩,
   fun F => bfs_inclusion_chain F⟩

open PNP.HeytingRefutationLattice
open PNP.ClockedSearch
open PNP.ACDM18UniformBMWordArithCore
open PNP.HeytingFPBinaryBridge

/-- **Section 2b Atlas (`Type 0` Clocked `BinaryMachine` Word Arithmetic & Heyting Lattice):**
Bridges algebraic Ryser evaluation over bit-length-bounded `WordRingCore` models into `CorePolyTimeFn`
(`PNP.ACDM18UniformBMWordArithCore`) and through the full bidirectional `WordExpr ↔ BinaryMachine`
equivalence and physical Heyting refutation lattice (`PNP.HeytingFPBinaryBridge`, `0` `OracleRAM`). -/
theorem tr19100_clocked_bm_word_arith_and_heyting_atlas :
    (∀ {R : Type} [CommRing R] {M : WordRingModel R}, WordRingCore M →
        ∀ {fd fp fg1 fg2 : PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word},
        CorePolyTimeFn fd → CorePolyTimeFn fp → CorePolyTimeFn fg1 → CorePolyTimeFn fg2 →
        CorePolyTimeFn (fun u => ryserCircuitEvalW M (fd u) (fp u) (fg1 u) (fg2 u))) ∧
    ((∀ f, CorePolyTimeFn f ↔ BMPolyTimeFn f) ∧
     (∀ I J K : BMSearchIdeal, I ⊓ J ≤ K ↔ I ≤ J ⇨ K) ∧
     (∀ (R : SearchProblem) (S : BMVerifiableSearchProblem) (T : SearchProblem),
       BMPolyReduces (searchMeet R S.toSearchProblem) T ↔
         ∃ d : Nat, BMPolyReduces R (bmSearchImplDeg d S.toSearchProblem T)) ∧
     (∀ (R : SearchProblem) (S : BMVerifiableSearchProblem) (d : Nat),
       BMPolyReduces R S.toSearchProblem → BMPolyReduces R (bmSearchNegDeg d S.toSearchProblem) →
         InBMFP R) ∧
     (∀ (S : BMVerifiableSearchProblem) (d m : Nat),
       (∃ a, a.length ≤ 3 * (m + 1) ^ 2 ∧
           ∀ x, x.length = m → S.rel x (bmUnivCombiner S d a x)) ∨
         ∃ a', a'.length ≤ 3 * (m + 1) ^ 2 ∧
           ∀ M, M.length = m → (bmSearchNegDeg d S.toSearchProblem).rel M (bmUnivRefuter S d a' M)) ∧
     (∀ (S : BMVerifiableSearchProblem) (d : Nat),
       InBMFPPolyIO S.toSearchProblem ∨ InBMFPPolyAE (bmSearchNegDeg d S.toSearchProblem)) ∧
     (∀ φ : FFL.Propositional.Formula Nat,
       (FFL.Propositional.Hilbert.Int : FFL.Propositional.Hilbert Nat) ⊢ φ →
       ∀ ρ : Nat → SearchProblem, bmEvalIPCOnSearch φ ρ = ⊤) ∧
     (bmEvalIPCOnSearch (.atom 0 ⋎ ∼(.atom 0)) (fun _ => diagSearch.toSearchProblem) ≠ ⊤) ∧
     (bmEvalIPCOnSearch (((((.atom 0 ⋎ ∼(.atom 0)) 🡒 ⊥) 🡒 (.atom 0 ⋎ ∼(.atom 0))) 🡒
         (.atom 0 ⋎ ∼(.atom 0)))) (fun _ => diagSearch.toSearchProblem) ≠ ⊤) ∧
     (¬ InBMFP diagSearch.toSearchProblem ∧
       ∀ d : Nat, ¬ InBMFP (bmSearchNegDeg d diagSearch.toSearchProblem))) :=
  ⟨fun CM => fun hd hp hg1 hg2 => core_ryserCircuitEvalW_of CM hd hp hg1 hg2,
   bm_heyting_search_lattice_synthesis⟩

end CrossModelComplexityAndClockedBM

/-! ## Section 3: Peano-Free Complexity Barriers & Isolated `Peano`-Consistent Capstone -/

section PeanoFreeAndConsistentBarriers

/-- **Section 3a Atlas (Peano-Free Complexity Barriers & `¬InP satWord` Characterization):**
Synthesizes, with zero reliance on first-order `Peano` consistency:
1. Baker–Gill–Solovay relativization (`bstar`, `sepOracle`), Razborov–Rudich natural proofs with
   anti-large and non-extensional escape mechanisms, and Aaronson–Wigderson algebrization (`Sumcheck`,
   Shamir's QBF arithmetization, collapse, and bi-directional separation).
2. Pich/Krajíček bounded-arithmetic witnessing separation (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`),
   unconditional `V⁰` lower-bound unprovability, and `VTC⁰`/`VNC¹` witnessed-LB collapse.
3. The seven-way equivalence characterizing `¬SATCertificate.InP SATCertificate.satWord` while
   keeping `P vs NP` itself unresolved. -/
theorem tr19100_peano_free_barrier_atlas :
    (((∀ L : List Bool → Bool, PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
         PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
       (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
           (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
         ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
           (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
       (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
         (∀ L : List Bool → Bool,
           PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
         ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
           PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
           (b = true ↔ PNP.OracleCircuit.Sat A x))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : List Bool) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {p : Nat}, PNP.AlgebrizationBarrier.IsPrimeModulus p →
          ∀ {n : Nat} (A : (Fin n → Bool) → Bool),
          (∀ r, PNP.AlgebrizationBarrier.sumcheckVerify p 1 (PNP.AlgebrizationBarrier.mleExt p A)
              ((PNP.AlgebrizationBarrier.boolSupportCount n A : Nat) : ZMod p)
              (PNP.AlgebrizationBarrier.honestSumcheckProver p
                (PNP.AlgebrizationBarrier.mleExt p A)) r = true) ∧
          (∀ claim P, claim ≠ ((PNP.AlgebrizationBarrier.boolSupportCount n A : Nat) : ZMod p) →
            ((PNP.AlgebrizationBarrier.allFieldPoints p n).filter fun r =>
              PNP.AlgebrizationBarrier.sumcheckVerify p 1
                (PNP.AlgebrizationBarrier.mleExt p A) claim P r).length ≤ n * p ^ (n - 1))) ∧
        (∀ (p : Nat) (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
          PNP.AlgebrizationBarrier.arithQBFRound p qs
            (PNP.AlgebrizationBarrier.arithFormula p f).eval =
            PNP.AlgebrizationBarrier.boolToZMod p (PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
        (∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
          PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)))) ∧
    (((∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
          Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
        (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
          Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
        (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ) →
          Nonempty (PNP.SecondOrderBoundedArith.V1Proof L Γ Δ)) ∧
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.s0 (.neg PNP.SecondOrderBoundedArith.phpSigmaB0Form)]) ∧
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
      (∀ lenTerm fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
            (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) ∧
      (∀ lenTerm fBit,
        PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)] →
        ∀ (L : List Bool → Bool) (P_A P_k : Nat), 1 ≤ P_A →
          ∀ (B : Nat → PNP.SecondOrderBoundedArith.BoolCircuitDAG),
          (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
          (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
          (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
          (∀ n, n + (B n).gates.length ≤
            lenTerm.evalLen (fun _ => 0) (PNP.ParisWilkieAC0FregeIndependence.singleLen
              (n + (B n).gates.length + 2 +
                PNP.SecondOrderBoundedArith.circuitEncLen n (B n).gates.length))) →
          PNP.ThresholdAndNaturalProofsFrontier.InTC0 L) ∧
      (∀ lenTerm fBit,
        PNP.SecondOrderBoundedArith.VNC1Proof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)] →
        ∀ (L : List Bool → Bool) (P_A P_k : Nat), 1 ≤ P_A →
          ∀ (B : Nat → PNP.SecondOrderBoundedArith.BoolCircuitDAG),
          (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
          (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
          (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
          (∀ n, n + (B n).gates.length ≤
            lenTerm.evalLen (fun _ => 0) (PNP.ParisWilkieAC0FregeIndependence.singleLen
              (n + (B n).gates.length + 2 +
                PNP.SecondOrderBoundedArith.circuitEncLen n (B n).gates.length))) →
          PNP.SecondOrderBoundedArith.InNC1 L)) ∧
    (((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
        PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck) ∧
      (PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck ↔
        ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) ∧
      (ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck) ↔
        ∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (PNP.SATCertificate.satWord y)) ∧
      ((∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (PNP.SATCertificate.satWord y)) ↔
        (∀ w N₀ : Nat, ∃ xs : List Bool, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (PNP.SATCertificate.satWord xs))) ∧
      ((∀ w N₀ : Nat, ∃ xs : List Bool, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (PNP.SATCertificate.satWord xs)) ↔
        (∀ w N₀ : Nat, ∃ xs : List Bool, N₀ ≤ xs.length ∧
          PNP.UniformSATRefuter.hasLocalDefect w xs = true))) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence⟩

/-- **Isolated `[FFL.Entailment.Consistent Peano]` Capstone (`tr19100_peano_consistent_barrier_capstone`):**
Unites the complete `TR19-100` core bundle, the Peano-free cross-model and barrier syntheses, and—under
the explicit isolated hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`—the
non-extensional `OracleCounterexample` / `switchedHardTable` synthesis from `PNP.AlgebrizationBarrier`
and `PNP.GrandBarrierSynthesis`. -/
theorem tr19100_peano_consistent_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (PNP.Nisan91ExactRankCharCore.minNCABPSize ℚ 3 (PNP.NonnegRankVsMonotoneABPSepCore.hPoly ℚ) = 8 ∧
      PNP.NonnegRankWeakRankMeasuresCore.minWeakMonNCABPSize ℚ 3
        (PNP.NonnegRankVsMonotoneABPSepCore.hPoly ℚ) = 8 ∧
      PNP.NonnegRankWeakRankMeasuresCore.minMonNCABPSize ℚ 3
        (PNP.NonnegRankVsMonotoneABPSepCore.hPoly ℚ) = 9) ∧
    (PNP.Nisan91ExactRankCharCore.minNCABPSize ℚ 3 (PNP.NonnegRankVsMonotoneABPSepCore.pPoly ℚ) = 8 ∧
      PNP.NonnegRankWeakRankMeasuresCore.minWeakMonNCABPSize ℚ 3
        (PNP.NonnegRankVsMonotoneABPSepCore.pPoly ℚ) = 8 ∧
      PNP.NonnegRankWeakRankMeasuresCore.minMonNCABPSize ℚ 3
        (PNP.NonnegRankVsMonotoneABPSepCore.pPoly ℚ) = 9) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ q : List Bool,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (PNP.NaturalProofsBarrier.switchedHardTable n S))
          n S)) ∧
    ((∀ (p : PNP.BinaryMachine.Program) (x : List Bool) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) :=
  ⟨PNP.NonnegRankVsMonotoneABPSepCore.tr19100_core_results_bundle.1,
   PNP.NonnegRankVsMonotoneABPSepCore.tr19100_core_results_bundle.2.1,
   ⟨PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.2⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.2.1⟩⟩

end PeanoFreeAndConsistentBarriers

end PNP.NonnegRankMonotoneABPSepAtlas
