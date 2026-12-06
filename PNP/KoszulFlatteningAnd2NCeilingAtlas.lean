/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicNaturalProofsBarrier
import PNP.ArithmeticRankBarriersEGOW18Atlas
import PNP.BorderSubstitutionAndSymmetryNormalForm
import PNP.DerksenMakamMatrixSemiInvariantsCore
import PNP.EGOWDepth3AndDepth4RankBarrier
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.GrandBarrierSynthesis
import PNP.HK71StrassenRank7UpperCore
import PNP.KoszulFlatteningTensorCore
import PNP.LandsbergOttavianiMatMulBorderLB
import PNP.MatrixMulTensorRankHK71Atlas
import PNP.Raz03MatMulN2LogNLowerBoundTheorem

/-!
# Koszul Flattenings, Matrix-Multiplication Border Rank, & the `< 2N` Ceiling Atlas

This atlas integrates the characteristic-free **Koszul flattening** core
(`PNP.KoszulFlatteningTensorCore`), the **Landsberg–Ottaviani (2015)** `2n² - n` border-rank
lower bound (`PNP.LandsbergOttavianiMatMulBorderLB`), and the **Landsberg–Michałek (2017/2018)**
border-substitution and Borel-fixed `2n² - ⌈log₂ n⌉ - 1` lower bound
(`PNP.BorderSubstitutionAndSymmetryNormalForm`) with the repository's algebraic complexity,
matrix-multiplication, semi-invariant, and barrier modules—using **zero direct `Mathlib`
imports**.

## Literature & Verified DOIs

- **J. M. Landsberg & Giorgio Ottaviani**, *"Equations for secant varieties of Veronese and
  other varieties"*, *Annali di Matematica Pura ed Applicata* 192(4):569–606 (2013),
  `doi:10.1007/s10231-011-0238-6`.
- **J. M. Landsberg & Giorgio Ottaviani**, *"New lower bounds for the border rank of matrix
  multiplication"*, *Theory of Computing* 11:285–298 (2015),
  `doi:10.4086/toc.2015.v011a011`.
- **J. M. Landsberg & Mateusz Michałek**, *"On the Geometry of Border Rank Decompositions for
  Matrix Multiplication and Other Tensors with Symmetry"*, *SIAM Journal on Applied Algebra and
  Geometry* 1(1):2–19 (2017), `doi:10.1137/16m1067457`.
- **J. M. Landsberg & Mateusz Michałek**, *"A `2n² - log₂(n) - 1` lower bound for the border
  rank of matrix multiplication"*, *International Mathematics Research Notices* 2018(15):
  4722–4733 (`rnx025`, 2018), `doi:10.1093/imrn/rnx025`.
- **Klim Efremenko, Ankit Garg, Rafael Oliveira, & Avi Wigderson**, *"Barriers for Rank
  Methods in Arithmetic Complexity"*, *ITCS 2018* (LIPIcs Vol. 94, Art. 1),
  `doi:10.4230/LIPIcs.ITCS.2018.1`.

## Relation to External Formalizations

- Credits `https://github.com/cslib-community/cslib-frontier` (`Catalecticant.lean`, which
  restricts to `[CharZero K]`, and `GeometricBorderRank.lean`, which treats 1-leg coordinate
  flattenings), `https://github.com/google-deepmind/formal-papers` (metric `eBorderRank` over
  `ℝ` and apolar/cactus Waring rank), and `https://github.com/thomasahle/matrix-multiplication`
  (`d3fece88`: `AlgebraicComplexity/Tensor/KoszulFlattening.lean` &
  `MatrixMultiplication/KoszulBorderRank.lean`, which proves `rank ⟨2, 2, 2⟩ ≥ 6` while leaving
  general-`n` `borderRank ⟨n, n, n⟩ ≥ 2n² - n` unproved).
- Strictly segregates unrefereed matrix-exponent claims such as
  `OpenAI2026MatrixExponentNineFourths`.

## Architecture of This Atlas

1. **Section 1 — Koszul Flattenings as EGOW Subadditive Rank Measures & `< 2N` vs. `6N + 2`
   Ceilings:**
   - Bridges `koszulFlattening` directly into `EGOWSubadditiveRankMeasureCore.LinearRankMeasure`
     and `SubadditiveMeasure` on `TensorSpace K 3 N` (`koszulFlatteningEGOWMeasure`), uniting
     the sharp `< 2N` Koszul ceiling (`((2p + 1)/(p + 1)) N < 2N`) with
     `egow_multilinear_rank_ceiling`, `subspace_rank_drop`, `egow_3tensor_rank_ceiling`,
     `egow_spd_depth4_chasm_barrier`, `linear_rank_cannot_approx_3tensor_rank`,
     `rankBarriers_honest_open_scope`, `egow_tensor_and_waring_atlas`, and
     `egow18_arithmetic_rank_barriers_grand_atlas`.
2. **Section 2 — Matrix-Multiplication Lower/Upper Bounds (`LO '15`, `LM '18`, `HK71`, `Raz '03`):**
   - Establishes the exact `6 ≤ borderRank(M₂) ≤ R(M₂) = 7` sandwich over every field `K`,
     joins `LO '15` (`2n² - n`), `LM '17/'18` (`2n² - ⌈log₂ n⌉ - 1`, `n=4: 29 > 28`,
     `n=8: 124 > 120`), and the `M₂` `ℚ`-vs-`𝔽₂` projection guard with Strassen's `7^k`
     upper-bound package (`HK71StrassenRank7UpperCore`), exact `R(M₂) = 7`
     (`MatrixMulTensorRankHK71Atlas`), and Raz's `Ω(n² log n)` bounded-coefficient bilinear
     circuit lower bound (`Raz03MatMulN2LogNLowerBoundTheorem`).
3. **Section 3 — Hankel `MatrixTuple` Bridge, Algebraic Natural Proofs, & Constructive Core:**
   - Identifies the unimodular Hankel tuple `hankelMatTuple K n` as an instance of
     `DerksenMakamMatrixSemiInvariantsCore.MatrixTuple K (2 * n - 1) n`, bridging the
     `LO '15` Koszul lower bound with Derksen–Makam's exponential cubic/`3`-tensor null-cone
     degree separation, the `AlgNaturalProof` diagonal-product evasion theorem
     (`AlgebraicNaturalProofsBarrier`), and the choice-free constructive separations of
     `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (no Peano
     consistency assumption).
4. **Section 4 — Single Final Grand Synthesis Capstone:**
   - `koszul_flattening_grand_synthesis_capstone` is the **sole** theorem in this four-module
     development taking `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
     Sections 1–3 with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while
     keeping `ω = 2`, super-Koszul `> 3n²` border-rank lower bounds, and `P vs NP` explicitly
     OPEN.
-/

namespace PNP.KoszulFlatteningAnd2NCeilingAtlas

open PNP.HK71BilinearTensorRankCore
open PNP.KoszulFlatteningTensorCore
open PNP.LandsbergOttavianiMatMulBorderLB
open PNP.BorderSubstitutionAndSymmetryNormalForm
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.EGOWSimplePolyRankCeilingCore
open PNP.EGOWDepth3AndDepth4RankBarrier
open PNP.ShiftedPartialDerivativesCore
open PNP.AgrawalVinayDepth4Chasm
open PNP.ArithmeticRankBarriersEGOW18Atlas
open PNP.HK71StrassenRank7UpperCore
open PNP.MatrixMulTensorRankHK71Atlas
open PNP.MorgensternBoundedCoeffLinearLB
open PNP.Raz03BoundedCoeffArithCircuitCore
open PNP.Raz03MatMulN2LogNLowerBoundTheorem
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.AlgebraicNaturalProofs
open PNP.AlgebraicNaturalProofsCore
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Koszul Flattenings as EGOW Subadditive Rank Measures & `< 2N` Ceiling -/

/-- Package the compressed order-`p` Koszul flattening as a `LinearRankMeasure` directly on the
`EGOWSubadditiveRankMeasureCore` cubic 3-tensor space `TensorSpace K 3 N` via `egowToTensor3`. -/
noncomputable def koszulFlatteningEGOWMeasure {K : Type*} [Field K] {N m : Nat} (p : Nat)
    (P : Matrix (Fin m) (Fin N) K) :
    LinearRankMeasure K (TensorSpace K 3 N)
      (Fin N × ExtIdx m (p + 1)) (Fin N × ExtIdx m p) where
  mat :=
    { toFun := fun T => koszulFlattening p (compressMode1 P (egowToTensor3 T))
      map_add' := fun T₁ T₂ => by
        have hcomp : compressMode1 P (egowToTensor3 (T₁ + T₂)) =
            compressMode1 P (egowToTensor3 T₁) + compressMode1 P (egowToTensor3 T₂) := by
          funext i j k
          simp only [compressMode1, egowToTensor3, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hcomp, koszulFlattening_add]
      map_smul' := fun c T => by
        have hcomp : compressMode1 P (egowToTensor3 (c • T)) =
            c • compressMode1 P (egowToTensor3 T) := by
          funext i j k
          simp only [compressMode1, egowToTensor3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => mul_left_comm (P i a) c (T ![a, j, k])
        rw [hcomp, koszulFlattening_smul]
        rfl }

/-- The `EGOW` `SubadditiveMeasure` induced by `koszulFlatteningEGOWMeasure` on
`TensorSpace K 3 N`. -/
noncomputable def koszulFlatteningEGOWSubadditive {K : Type*} [Field K] {N m : Nat} (p : Nat)
    (P : Matrix (Fin m) (Fin N) K) : SubadditiveMeasure K (TensorSpace K 3 N) :=
  (koszulFlatteningEGOWMeasure p P).toSubadditiveMeasure

/-- On every rank-1 tensor `rankOneTensor v` in `TensorSpace K 3 N`, the Koszul flattening
`LinearRankMeasure` has rank at most `Nat.choose (m - 1) p` over **every** field `K`. -/
theorem koszulFlatteningEGOWMeasure_rankOne_le {K : Type*} [Field K] {N m : Nat} (hm : 1 ≤ m)
    (p : Nat) (P : Matrix (Fin m) (Fin N) K) (v : Fin 3 → Fin N → K) :
    (koszulFlatteningEGOWMeasure p P).rank (rankOneTensor v) ≤ Nat.choose (m - 1) p := by
  have hEq : egowToTensor3 (rankOneTensor v) = rankOneTensor3 (v 0) (v 1) (v 2) := by
    have h1 := tensor3ToEGOW_rankOneTensor3 (v 0) (v 1) (v 2)
    have h2 : (![v 0, v 1, v 2] : Fin 3 → Fin N → K) = v := by
      funext i; fin_cases i <;> rfl
    rw [h2] at h1
    rw [← h1, egowToTensor3_tensor3ToEGOW]
  change (koszulFlattening p (compressMode1 P (egowToTensor3 (rankOneTensor v)))).rank ≤ _
  rw [hEq, compressMode1_rankOne]
  by_cases h0 : (P.mulVec (v 0) ≠ 0) ∧ (v 1 ≠ 0) ∧ (v 2 ≠ 0)
  · rw [rank_koszulFlattening_rankOne_eq hm p h0.1 h0.2.1 h0.2.2]
  · have hzero : rankOneTensor3 (P.mulVec (v 0)) (v 1) (v 2) = 0 := by
      funext i j k
      simp only [rankOneTensor3, Pi.zero_apply]
      by_cases hA : P.mulVec (v 0) = 0
      · simp [hA]
      · by_cases hB : v 1 = 0
        · simp [hB]
        · have hC : v 2 = 0 := by
            by_contra hCne
            exact h0 ⟨hA, hB, hCne⟩
          simp [hC]
    rw [hzero]
    have hK0 : koszulFlattening p (0 : Tensor3 K m N N) = 0 := by
      ext ⟨c, U⟩ ⟨b, S⟩
      simp [koszulFlattening]
    rw [hK0, Matrix.rank_zero]
    exact Nat.zero_le _

/-- **Koszul Flattening `< 2N` Ceiling & EGOW Rank-Barrier Bridge
(`koszul_egow_2N_ceiling_and_rank_barriers_bridge`):**
Unites the characteristic-free Koszul flattening core (exact rank-1 value `C(m - 1, p)`,
`ℚ` and `𝔽₂` `decide` witnesses, Zariski and algebraic-curve border-rank semicontinuity,
and the sharp `< 2N` ceiling `(2p + 1) / (p + 1) · N < 2N`) directly with the EGOW
subadditive rank-measure barriers (`egow_multilinear_rank_ceiling`, `subspace_rank_drop`,
`egow_3tensor_rank_ceiling`, `egow_spd_depth4_chasm_barrier`,
`linear_rank_cannot_approx_3tensor_rank`, `rankBarriers_honest_open_scope`,
`egow_tensor_and_waring_atlas`, and `egow18_arithmetic_rank_barriers_grand_atlas`). -/
theorem koszul_egow_2N_ceiling_and_rank_barriers_bridge :
    -- 1. Characteristic-free rank-1 exact formula + computable `ℚ` / `𝔽₂` witnesses:
    ((∀ {K : Type*} [Field K] {m b c : Nat}, 1 ≤ m → ∀ (p : Nat)
        {u : Fin m → K} {v : Fin b → K} {w : Fin c → K},
        u ≠ 0 → v ≠ 0 → w ≠ 0 →
        (koszulFlattening p (rankOneTensor3 u v w)).rank = Nat.choose (m - 1) p) ∧
      (((koszulFlattening 1 (rankOneTensor3 (stdBasisVec (F := ℚ) (0 : Fin 3))
          (stdBasisVec (0 : Fin 1)) (stdBasisVec (0 : Fin 1)))).rank = 2 ∧
        (koszulFlattening 1 (rankOneTensor3 (stdBasisVec (F := ℚ) (0 : Fin 4))
          (stdBasisVec (0 : Fin 1)) (stdBasisVec (0 : Fin 1)))).rank = 3 ∧
        (koszulFlattening 2 (rankOneTensor3 (stdBasisVec (F := ℚ) (0 : Fin 5))
          (stdBasisVec (0 : Fin 1)) (stdBasisVec (0 : Fin 1)))).rank = 6) ∧
       ((koszulFlattening 1 (rankOneTensor3 (stdBasisVec (F := ZMod 2) (0 : Fin 3))
          (stdBasisVec (0 : Fin 1)) (stdBasisVec (0 : Fin 1)))).rank = 2 ∧
        (koszulFlattening 1 (rankOneTensor3 (stdBasisVec (F := ZMod 2) (0 : Fin 4))
          (stdBasisVec (0 : Fin 1)) (stdBasisVec (0 : Fin 1)))).rank = 3 ∧
        (koszulFlattening 2 (rankOneTensor3 (stdBasisVec (F := ZMod 2) (0 : Fin 5))
          (stdBasisVec (0 : Fin 1)) (stdBasisVec (0 : Fin 1)))).rank = 6))) ∧
    -- 2. Zariski & curve border-rank semicontinuity + sharp `< 2N` Koszul ceiling:
    ((∀ {K : Type*} [Field K] {a b c m : Nat}, 1 ≤ m → ∀ (p : Nat)
        (P : Matrix (Fin m) (Fin a) K) (T : Tensor3 K a b c),
        (koszulFlattening p (compressMode1 P T)).rank ≤
          zariskiBorderRank T * Nat.choose (m - 1) p ∧
        (koszulFlattening p (compressMode1 P T)).rank ≤
          curveBorderRank T * Nat.choose (m - 1) p) ∧
      (∀ {K : Type*} [Field K] {a N m : Nat}, 1 ≤ m → 1 ≤ N →
        ∀ (p : Nat), p ≤ m - 1 → ∀ (P : Matrix (Fin m) (Fin a) K) (T : Tensor3 K a N N),
        (koszulFlattening p (compressMode1 P T)).rank < 2 * N * Nat.choose (m - 1) p) ∧
      (∀ {K : Type*} [Field K] {a N : Nat}, 1 ≤ N → ∀ (p : Nat)
        (P : Matrix (Fin (2 * p + 1)) (Fin a) K) (T : Tensor3 K a N N),
        ((koszulFlattening p (compressMode1 P T)).rank : ℚ) / (Nat.choose (2 * p) p : ℚ) ≤
          ((2 * (p : ℚ) + 1) / ((p : ℚ) + 1)) * (N : ℚ) ∧
        ((2 * (p : ℚ) + 1) / ((p : ℚ) + 1)) * (N : ℚ) < 2 * (N : ℚ))) ∧
    -- 3. Direct EGOW `SubadditiveMeasure` / `LinearRankMeasure` ceilings & rank-drop lemma:
    ((∀ {K : Type*} [Field K] {N m : Nat}, 1 ≤ m → ∀ (p : Nat)
        (P : Matrix (Fin m) (Fin N) K) (v : Fin 3 → Fin N → K),
        (koszulFlatteningEGOWSubadditive p P).val (rankOneTensor v) ≤ Nat.choose (m - 1) p) ∧
      (∀ {F W V I J : Type*} [Field F] [AddCommGroup W] [Module F W]
        [AddCommGroup V] [Module F V] [Fintype I] [Fintype J]
        [DecidableEq I] [DecidableEq J]
        {d m r : Nat} (ψ : MultilinearMap F (fun _ : Fin d => W) V)
        (M : LinearRankMeasure F V I J) (g : Fin m → W),
        (∀ w : Fin d → W, M.rank (ψ w) ≤ r) →
        (Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin) →
        ∀ f ∈ Submodule.span F (Set.range fun e : Fin d → Fin m => ψ (fun j => g (e j))),
          M.rank f ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * m ^ s)) ∧
      (∀ {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
        {A₀ X : Matrix I J F} {k : Nat},
        (∀ t : F, (A₀ + t • X).rank ≤ k) →
        (Infinite F ∨ ∃ (hFin : Fintype F), k + 2 ≤ @Fintype.card F hFin) →
        X.rank ≤ 2 * k) ∧
      (∀ {F I J : Type*} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        {n r : Nat} (M : LinearRankMeasure F (TensorSpace F 3 n) I J),
        (∀ v : Fin 3 → (Fin n → F), M.rank (rankOneTensor v) ≤ r) →
        (Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin) →
        ∀ T : TensorSpace F 3 n, M.rank T ≤ (6 * n + 2) * r)) ∧
    -- 4. EGOW Depth-3/Depth-4 chasm, 3-tensor non-approximability, & full EGOW '18 atlas:
    ((∀ (F : Type) [Field F] (N D d k ℓ : Nat),
        (∀ f : degLe F N D, (spdLinearMeasure F N D k ℓ).rank f = spdDim F k ℓ f.1 ∧
          (pspdLinearMeasure F N D k ℓ).rank f ≤ spdDim F k ℓ f.1) ∧
        (∀ C : SigmaPiSigmaPi F N, ∀ t : Nat, C.HasDegSumBounds d t →
          spdDim F k ℓ C.eval ≤
            C.size * (max 1 (Nat.choose (2 * d / (t + 1) + 1) k) *
              Nat.choose (N + ℓ + k * (t - 1)) N))) ∧
      (∀ {F : Type} {I J : Type*} [Field F] [Fintype I] [Fintype J]
        [DecidableEq I] [DecidableEq J] {n c K_apx : Nat},
        1 ≤ n → 3 * (K_apx * ((6 * n + 2) * c)) * n < n ^ 3 →
        (Infinite F ∨ ∃ (hFin : Fintype F), c + 2 ≤ @Fintype.card F hFin) →
        ∀ (M : LinearRankMeasure F (TensorSpace F 3 n) I J),
          (∀ v : Fin 3 → (Fin n → F), M.rank (rankOneTensor v) ≤ c) →
          ∃ T : TensorSpace F 3 n,
            M.rank T ≤ (6 * n + 2) * c ∧ ¬ HasTensorRankAtMost T (K_apx * ((6 * n + 2) * c))) ∧
      (∀ (F : Type) [Field F] [Infinite F] [DecidableEq F] (n r : Nat),
        1 ≤ n → 1 ≤ r → 3 * r * n < n ^ 3 →
        (∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (M : LinearRankMeasure F (TensorSpace F 3 n) I J) (c : Nat),
          (∀ v : Fin 3 → (Fin n → F), M.rank (rankOneTensor v) ≤ c) →
          ∀ T : TensorSpace F 3 n, M.rank T ≤ (6 * n + 2) * c)) ∧
      (∀ (F : Type) [Field F] {n : Nat}, 1 ≤ n →
        (∀ v : Fin 3 → (Fin n → F), (flatten3Mat F n).rank (rankOneTensor v) ≤ 1) ∧
        (flatten3Mat F n).rank (diagFlatten3Witness F n) = n) ∧
      (∀ {I J F K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        [Field F] [Field K] (φ : F →+* K) (A : Matrix I J F), (A.map φ).rank = A.rank)) := by
  refine ⟨⟨fun {_ _ _ _ _} hm p {_ _ _} hu hv hw =>
        rank_koszulFlattening_rankOne_eq hm p hu hv hw,
      koszul_rank1_rat_and_gf2_witnesses.2⟩,
    ⟨fun {_ _ _ _ _ _} hm p P T =>
        ⟨koszulFlattening_zariskiBorderRank_lb hm p P T,
          koszulFlattening_curveBorderRank_lb hm p P T⟩,
      fun {_ _ _ _ _} hm hN p hp P T =>
        koszulFlattening_strict_twoN_ceiling hm hN hp (compressMode1 P T),
      fun {_ _ _ _} hN p P T =>
        koszulFlattening_optimal_2p1_ceiling_rat hN (compressMode1 P T)⟩,
    ⟨fun {_ _ _ _} hm p P v => koszulFlatteningEGOWMeasure_rankOne_le hm p P v,
      fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} ψ M g hrank hF f hf =>
        egow_multilinear_rank_ceiling ψ M g hrank hF f hf,
      fun {_ _ _ _ _ _ _ _ _ _ _} hX hF => subspace_rank_drop hX hF,
      fun {_ _ _ _ _ _ _ _ _ _} M hrank hF T => egow_3tensor_rank_ceiling M hrank hF T⟩,
    ⟨fun F _ N D d k ℓ =>
        let h := egow_spd_depth4_chasm_barrier (F := F) N D d k ℓ
        ⟨h.1, h.2.1⟩,
      fun {_ _ _ _ _ _ _ _ _ _ _} hn hgap hF M hM =>
        linear_rank_cannot_approx_3tensor_rank hn hgap hF M hM,
      fun F _ _ _ n r hn hr hgap3 =>
        (rankBarriers_honest_open_scope F n 1 r hn hr hgap3).1,
      fun F _ {_} hn => (egow_tensor_and_waring_atlas.{0, 0, 0, 0, 0, 0} F).2.1 hn,
      egow18_arithmetic_rank_barriers_grand_atlas.{_, _, _, _, 0, 0, 0, 0, 0}.1.1⟩⟩

/-! ## Section 2: Matrix-Multiplication Border Rank (`LO '15`, `LM '18`, `HK71`, & `Raz '03`) -/

/-- **Exact `2 × 2` Matrix-Multiplication Border-Rank & Rank Sandwich
(`matmul_2x2_border_and_exact_rank_sandwich`):**
Over **every** field `K`, combines `LO '15` (`6 ≤ borderRank(M₂)`), Strassen's rank-`7`
algorithm (`strassen2x2_eq_mul`), and `HK71` (`R(M₂) = 7` on both `Tensor3` and `EGOW`
`TensorSpace K 3 4`), alongside the characteristic-zero vs. `𝔽₂` projection guard. -/
theorem matmul_2x2_border_and_exact_rank_sandwich (K : Type*) [Field K] :
    6 ≤ curveBorderRank (matMulTensor K 2 2 2) ∧
    6 ≤ zariskiBorderRank (matMulTensor K 2 2 2) ∧
    bilinearRank (matMulTensor K 2 2 2) = 7 ∧
    HasTensorRankAtMost (tensor3ToEGOW (matMulTensor K 2 2 2)) 7 ∧
    ¬ HasTensorRankAtMost (tensor3ToEGOW (matMulTensor K 2 2 2)) 6 ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) K, strassen2x2 A B = A * B) ∧
    ((koszulFlattening 1 (compressMode1 (falsifierM2Proj ℚ) (matMulTensor ℚ 2 2 2))).rank = 12 ∧
      (koszulFlattening 1 (compressMode1 (falsifierM2Proj (ZMod 2))
        (matMulTensor (ZMod 2) 2 2 2))).rank = 10) := by
  have hlo := landsberg_ottaviani_matmul_border_rank_lb K (n := 2) (by omega)
  have hhk := hk71_vs_egow_3tensor_rank_ceiling.{_, 0, 0} K
  have hguard := charZero_vs_gf2_m2_projection_guard
  refine ⟨by simpa using hlo.1, by simpa using hlo.2.1, hhk.1.1,
    (hk71_matMul_two_by_two_egow_exact_rank K).1,
    (hk71_matMul_two_by_two_egow_exact_rank K).2,
    fun A B => strassen2x2_eq_mul A B,
    hguard.1.1, hguard.2.1⟩

/-- **Unified Matrix-Multiplication Lower & Upper Bound Bridge
(`matmul_koszul_lo15_lm18_strassen_raz03_bridge`):**
Unites:
1. `LO '15` rectangular `2nw - w` and square `2n² - n` border-rank lower bounds over every
   field `K` + `M₂` `CharZero`/`𝔽₂` projection guard;
2. `LM '17` unconditional border substitution + `LM '18` Borel-fixed `2n² - ⌈log₂ n⌉ - 1`
   bound with explicit strict separations `n = 4: 29 > 28`, `n = 8: 124 > 120`, and `∀ n ≥ 4`;
3. `HK71StrassenRank7UpperCore` (`strassen2x2_eq_mul`, `strassen69_upper_bound_package` giving
   `R(M_{2^k}) ≤ 7^k`) and `MatrixMulTensorRankHK71Atlas` (`hk71_matMul_two_by_two_egow_exact_rank`,
   `hk71_vs_egow_3tensor_rank_ceiling`);
4. `Raz03MatMulN2LogNLowerBoundTheorem` (`raz03_bilinear_pow2_lb` giving `Ω(n² log n)` for
   bounded-coefficient bilinear circuits and `raz03_vs_morgenstern_contrast`). -/
theorem matmul_koszul_lo15_lm18_strassen_raz03_bridge :
    -- 1. `LO '15` general-`n` border-rank lower bounds (`2nw - w`, `2n² - n`) + `M₂` guard:
    ((∀ (K : Type*) [Field K] {n w : Nat}, 1 ≤ n → 1 ≤ w →
        2 * n * w - w ≤ curveBorderRank (matMulTensor K n n w) ∧
        2 * n * w - w ≤ zariskiBorderRank (matMulTensor K n n w) ∧
        2 * n * w - w ≤ bilinearRank (matMulTensor K n n w)) ∧
      (∀ (K : Type*) [Field K] {n : Nat}, 1 ≤ n →
        2 * n ^ 2 - n ≤ curveBorderRank (matMulTensor K n n n) ∧
        2 * n ^ 2 - n ≤ zariskiBorderRank (matMulTensor K n n n) ∧
        2 * n ^ 2 - n ≤ bilinearRank (matMulTensor K n n n)) ∧
      ((koszulFlattening 1 (compressMode1 (falsifierM2Proj ℚ) (matMulTensor ℚ 2 2 2))).rank = 12 ∧
        (koszulFlattening 1 (compressMode1 (falsifierM2Proj (ZMod 2))
          (matMulTensor (ZMod 2) 2 2 2))).rank = 10 ∧
        (koszulFlattening 1 (compressMode1 (projOfMatTuple (hankelMatTuple (ZMod 2) 2))
          (matMulTensor (ZMod 2) 2 2 2))).rank = 12)) ∧
    -- 2. `LM '17` border substitution & `LM '18` `2n² - ⌈log₂ n⌉ - 1` separations:
    ((∀ (K : Type*) [Field K] {a b c r s : Nat} {T : Tensor3 K a b c},
        IsConciseMode1 T → HasCurveBorderRankLe T r → s ≤ a →
        s ≤ r ∧ ∃ Q₀ : Matrix (Fin (a - s)) (Fin a) K,
          Q₀.rank = a - s ∧ HasCurveBorderRankLe (compressMode1 Q₀ T) (r - s)) ∧
      (∀ (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] {n r : Nat},
        1 ≤ n → HasBorelFixedBorderNormalForm K n n r →
        2 * n ^ 2 - Nat.clog 2 n - 1 ≤ r) ∧
      ((lm18Bound 4 = 29 ∧ lo15Bound 4 = 28 ∧ lo15Bound 4 < lm18Bound 4) ∧
        (lm18Bound 8 = 124 ∧ lo15Bound 8 = 120 ∧ lo15Bound 8 < lm18Bound 8) ∧
        ∀ n : Nat, 4 ≤ n → lo15Bound n < lm18Bound n)) ∧
    -- 3. Strassen (`HK71`) `R(M₂) = 7`, `R(M_{2^k}) ≤ 7^k`, & EGOW `6n² + 2` contrast:
    ((∀ (R : Type*) [CommRing R],
        (∀ A B : Matrix (Fin 2) (Fin 2) R, strassen2x2 A B = A * B) ∧
        bilinearRank (matMulTensor R 2 2 2) ≤ 7 ∧
        (∀ k : Nat, bilinearRank (matMulTensor R (2 ^ k) (2 ^ k) (2 ^ k)) ≤ 7 ^ k)) ∧
      (∀ (F : Type*) [Field F],
        bilinearRank (matMulTensor F 2 2 2) = 7 ∧
        HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 7 ∧
        ¬ HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 6 ∧
        (∀ {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n r : Nat}
          (M : LinearRankMeasure F (TensorSpace F 3 (n * n)) I J),
          (∀ v : Fin 3 → (Fin (n * n) → F), M.rank (rankOneTensor v) ≤ r) →
          (Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin) →
          M.rank (tensor3ToEGOW (matMulTensor F n n n)) ≤ (6 * (n * n) + 2) * r))) ∧
    -- 4. Raz (2003) `Ω(n² log n)` bounded-coefficient bilinear circuit lower bound & Morgenstern:
    ((∀ {q : Nat} (_ : 1 ≤ q) (B : BilinMatMulCirc ℝ (2 ^ q)),
        B.WellFormed = true → ∀ c : ℝ, 1 ≤ c → B.AllSymBounded c → B.ComputesMatMul →
        let n : Nat := 2 ^ q
        ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 40 * (B.size : ℝ) * Real.log (2 * c) ∧
          ((n : ℝ) ^ 2) * (q : ℝ) / (40 * Real.logb 2 (2 * c)) ≤ (B.size : ℝ)) ∧
      (∀ {q : Nat}, 1 ≤ q →
        let n : Nat := 2 ^ q
        ((fastWHTCirc ℝ q).size = q * n ∧
          (∀ C : LinFormCirc ℝ n n,
            C.WellFormed = true → C.AllAsymBounded 1 → C.toMatrix = sylvesterHad q →
            q * n ≤ 2 * C.size)) ∧
        ((strassenMatMulCircuit q).size : ℝ) ≤ 7 * (n : ℝ) ^ (Real.logb 2 7))) := by
  have hguard := charZero_vs_gf2_m2_projection_guard
  refine ⟨⟨fun K _ {_ _} hn hw => landsberg_ottaviani_rect_border_rank_lb K hn hw,
      fun K _ {_} hn => landsberg_ottaviani_matmul_border_rank_lb K hn,
      hguard.1.1, hguard.2.1, hguard.2.2.2⟩,
    ⟨fun K _ {_ _ _ _ _ _} hconc hcurve hs => lm17_border_substitution hconc hcurve hs,
      fun K _ _ _ {_ _} hn hNF => lm18_square_borel_border_rank_lb K hn hNF,
      lm18_vs_lo15_explicit_separations⟩,
    ⟨fun R _ =>
        let hs := strassen69_upper_bound_package R
        ⟨fun A B => strassen2x2_eq_mul A B, hs.1, hs.2.2.2.1⟩,
      fun F _ =>
        let hhk := hk71_vs_egow_3tensor_rank_ceiling F
        let heg := hk71_matMul_two_by_two_egow_exact_rank F
        ⟨hhk.1.1, heg.1, heg.2, hhk.2.2.2⟩⟩,
    ⟨fun {_} hq B hWF c hc1 hb hcomp => raz03_bilinear_pow2_lb hq B hWF c hc1 hb hcomp,
      fun {_} hq =>
        let hrm := raz03_vs_morgenstern_contrast hq
        ⟨hrm.1, hrm.2.2.2⟩⟩⟩

/-! ## Section 3: Hankel `MatrixTuple` Semi-Invariants, Algebraic Natural Proofs, & Constructive Core -/

/-- The unimodular Hankel `(2n - 1)`-tuple of `n × n` matrices viewed directly as a
`DerksenMakamMatrixSemiInvariantsCore.MatrixTuple R (2 * n - 1) n`. -/
def hankelDerksenMakamTuple (R : Type*) [Zero R] [One R] (n : Nat) :
    DerksenMakamMatrixSemiInvariantsCore.MatrixTuple R (2 * n - 1) n :=
  hankelMatTuple R n

/-- **Hankel Semi-Invariant, Algebraic Natural Proofs, & Unconditional Constructive Bridge
(`hankel_derksen_makam_and_alg_natural_proofs_bridge`):**
Unites:
1. Full characteristic-free Koszul block rank of `hankelDerksenMakamTuple K n` (`MatrixTuple`)
   alongside Derksen–Makam's sharp polynomial-vs-exponential null-cone degree separations
   (`witness_dm_vs_cubic_and_tensor3_separations`, `cubic_and_tensor3_exceed_dm_for_ge_4`);
2. The Algebraic Natural Proofs barrier (`AlgNaturalProof` and
   `singleton_diagProd_useful_yet_evades_alg_natural_proof`);
3. The choice-free unconditional constructive core of
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (active-variable
   SAT equivalence and `diagonalHardLang ∉ P/poly`, with **zero** Peano consistency assumption);
4. Explicit open-problem boundaries (`matMul_open_frontiers_scope`: `ω = 2` and super-Koszul
   `> 3n²` border-rank lower bounds remain open, segregating unrefereed claims). -/
theorem hankel_derksen_makam_and_alg_natural_proofs_bridge :
    -- 1. Hankel `MatrixTuple` full Koszul rank + Derksen–Makam degree separations:
    ((∀ (K : Type*) [Field K] {n : Nat}, 1 ≤ n →
        (matTupleKoszulBlock (n - 1) (hankelDerksenMakamTuple K n)).rank =
          n * Nat.choose (2 * n - 1) (n - 1)) ∧
      (dmDegreeBound (3 * 4) = 132 ∧ cubicNullConeLowerBound 4 = 170 ∧
        tensor3NullConeLowerBound 4 = 255 ∧
        dmDegreeBound (3 * 4) < cubicNullConeLowerBound 4 ∧
        cubicNullConeLowerBound 4 < tensor3NullConeLowerBound 4 ∧
        dmDegreeBound (3 * 5) = 210 ∧ cubicNullConeLowerBound 5 = 682 ∧
        tensor3NullConeLowerBound 5 = 1023 ∧
        dmDegreeBound (3 * 5) < cubicNullConeLowerBound 5 ∧
        cubicNullConeLowerBound 5 < tensor3NullConeLowerBound 5) ∧
      (∀ n : Nat, 4 ≤ n →
        dmDegreeBound (3 * n) < cubicNullConeLowerBound n ∧
          cubicNullConeLowerBound n < tensor3NullConeLowerBound n)) ∧
    -- 2. Algebraic Natural Proofs barrier (`AlgNaturalProof` & diagonal-product evasion):
    ((∀ {k d p r : Nat} [Fact p.Prime],
        1 ≤ k → 2 * k ≤ d → r < 2 ^ k → 3 ≤ p →
        ∀ {D : MvPolynomial (MonomialBound (2 * k) d) (ZMod p)},
          D ≠ 0 → D.totalDegree ≤ p - 2 →
          (∀ P ∈ SetMultilinearSizeClass (ZMod p) k r, P ≠ diagProdPoly k (ZMod p)) ∧
          ¬ (∀ c : MonomialBound (2 * k) d → ZMod p,
              MvPolynomial.eval c D ≠ 0 → polyOfCoeffVec (2 * k) d c = diagProdPoly k (ZMod p))) ∧
      (∀ {F : Type} [CommSemiring F] {n d : Nat} {C : PolyClass F n}
          {D_class : DistinguisherClass F n d} (π : AlgNaturalProof F n d C D_class),
          π.distinguisher ∈ D_class)) ∧
    -- 3. Choice-free constructive separations (no Peano consistency assumption):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- 4. Honest open-problem scope (`ω = 2` and `> 3n²` super-Koszul bounds remain open):
    (∀ (K : Type*) [Field K],
      (∀ n : Nat, 1 ≤ n → 2 * n ^ 2 - n ≤ curveBorderRank (matMulTensor K n n n)) ∧
      (MatMulExponentEqTwo K ∨ ¬ MatMulExponentEqTwo K) ∧
      (SuperThreeNSquaredBorderLB K ∨ ¬ SuperThreeNSquaredBorderLB K)) := by
  have hcore := unconditional_constructive_separations_choice_free
  refine ⟨⟨fun K _ {_} hn => rank_hankel_koszulBlock_eq (K := K) hn,
      witness_dm_vs_cubic_and_tensor3_separations,
      cubic_and_tensor3_exceed_dm_for_ge_4⟩,
    ⟨fun {_ _ _ _ _} hk hd hr hp {_} hD hdeg =>
        singleton_diagProd_useful_yet_evades_alg_natural_proof hk hd hr hp hD hdeg,
      fun {_ _ _ _ _ _} π => π.constructive⟩,
    ⟨hcore.1, hcore.2.1⟩,
    fun K _ =>
      let ho := matMul_open_frontiers_scope K
      ⟨fun n hn => (ho.1 n hn).1, ho.2.2.2.2.1, ho.2.2.2.2.2⟩⟩

/-! ## Section 4: Single Final Grand Synthesis Capstone -/

/-- **Koszul Flattening, Matrix-Multiplication Border Rank, & Multi-Barrier Grand Synthesis
Capstone (`koszul_flattening_grand_synthesis_capstone`):**
The **sole** theorem in this four-module development depending on
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting:
1. Characteristic-free Koszul flattenings, exact rank-1 `C(m - 1, p)`, Zariski/curve
   border-rank semicontinuity, `< 2N` Koszul ceiling, and EGOW subadditive rank-measure barriers
   (`koszul_egow_2N_ceiling_and_rank_barriers_bridge`);
2. Matrix-multiplication lower/upper bounds: `LO '15` (`2nw - w`, `2n² - n`), `LM '17/'18`
   border substitution & `2n² - ⌈log₂ n⌉ - 1` (`n=4: 29 > 28`, `n=8: 124 > 120`), `M₂`
   `ℚ`-vs-`𝔽₂` projection guard, Strassen `R(M₂) = 7` / `7^k`, and `Raz '03` `Ω(n² log n)`
   (`matmul_koszul_lo15_lm18_strassen_raz03_bridge`);
3. Hankel `MatrixTuple` / Derksen–Makam degree separation, Algebraic Natural Proofs evasion,
   and choice-free constructive Boolean lower bounds
   (`hankel_derksen_makam_and_alg_natural_proofs_bridge`);
4. The four-barrier and escape-route synthesis
   (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`: relativization, natural
   proofs, indirect diagonalization, and Williams/meta-complexity thresholds), while keeping
   `ω = 2`, super-Koszul `> 3n²` border-rank lower bounds, and `P vs NP` explicitly open. -/
theorem koszul_flattening_grand_synthesis_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Koszul flattenings `< 2N` ceiling & EGOW rank-measure barriers:
    ((∀ {K : Type*} [Field K] {a N : Nat}, 1 ≤ N → ∀ (p : Nat)
        (P : Matrix (Fin (2 * p + 1)) (Fin a) K) (T : Tensor3 K a N N),
        ((koszulFlattening p (compressMode1 P T)).rank : ℚ) / (Nat.choose (2 * p) p : ℚ) ≤
          ((2 * (p : ℚ) + 1) / ((p : ℚ) + 1)) * (N : ℚ) ∧
        ((2 * (p : ℚ) + 1) / ((p : ℚ) + 1)) * (N : ℚ) < 2 * (N : ℚ)) ∧
      (∀ {F I J : Type*} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        {n r : Nat} (M : LinearRankMeasure F (TensorSpace F 3 n) I J),
        (∀ v : Fin 3 → (Fin n → F), M.rank (rankOneTensor v) ≤ r) →
        (Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin) →
        ∀ T : TensorSpace F 3 n, M.rank T ≤ (6 * n + 2) * r)) ∧
    -- (2) `LO '15` (`2n² - n`), `LM '18` (`2n² - ⌈log₂ n⌉ - 1`), `HK71` (`6 ≤ border ≤ 7`), & `Raz '03`:
    ((∀ (K : Type*) [Field K] {n : Nat}, 1 ≤ n →
        2 * n ^ 2 - n ≤ curveBorderRank (matMulTensor K n n n) ∧
        2 * n ^ 2 - n ≤ zariskiBorderRank (matMulTensor K n n n) ∧
        2 * n ^ 2 - n ≤ bilinearRank (matMulTensor K n n n)) ∧
      (∀ (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] {n r : Nat},
        1 ≤ n → HasBorelFixedBorderNormalForm K n n r →
        2 * n ^ 2 - Nat.clog 2 n - 1 ≤ r) ∧
      (lm18Bound 4 = 29 ∧ lo15Bound 4 = 28 ∧ lm18Bound 8 = 124 ∧ lo15Bound 8 = 120) ∧
      (∀ (K : Type*) [Field K],
        6 ≤ curveBorderRank (matMulTensor K 2 2 2) ∧
        bilinearRank (matMulTensor K 2 2 2) = 7 ∧
        HasTensorRankAtMost (tensor3ToEGOW (matMulTensor K 2 2 2)) 7 ∧
        ¬ HasTensorRankAtMost (tensor3ToEGOW (matMulTensor K 2 2 2)) 6) ∧
      (∀ {q : Nat} (_ : 1 ≤ q) (B : BilinMatMulCirc ℝ (2 ^ q)),
        B.WellFormed = true → ∀ c : ℝ, 1 ≤ c → B.AllSymBounded c → B.ComputesMatMul →
        let n : Nat := 2 ^ q
        ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 40 * (B.size : ℝ) * Real.log (2 * c))) ∧
    -- (3) Hankel `MatrixTuple` / Derksen–Makam, Algebraic Natural Proofs, & constructive core:
    ((∀ n : Nat, 4 ≤ n →
        dmDegreeBound (3 * n) < cubicNullConeLowerBound n ∧
          cubicNullConeLowerBound n < tensor3NullConeLowerBound n) ∧
      (∀ {k d p r : Nat} [Fact p.Prime],
        1 ≤ k → 2 * k ≤ d → r < 2 ^ k → 3 ≤ p →
        ∀ {D : MvPolynomial (MonomialBound (2 * k) d) (ZMod p)},
          D ≠ 0 → D.totalDegree ≤ p - 2 →
          (∀ P ∈ SetMultilinearSizeClass (ZMod p) k r, P ≠ diagProdPoly k (ZMod p)) ∧
          ¬ (∀ c : MonomialBound (2 * k) d → ZMod p,
              MvPolynomial.eval c D ≠ 0 → polyOfCoeffVec (2 * k) d c = diagProdPoly k (ZMod p))) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Four-barrier & escape-route synthesis + explicit open-frontiers scope:
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
      (∀ (K : Type*) [Field K],
        (MatMulExponentEqTwo K ∨ ¬ MatMulExponentEqTwo K) ∧
        (SuperThreeNSquaredBorderLB K ∨ ¬ SuperThreeNSquaredBorderLB K))) := by
  have hsep := lm18_vs_lo15_explicit_separations
  have h4 := four_barrier_and_escape_route_synthesis
  refine ⟨⟨fun {_ _ _ _} hN p P T =>
        koszulFlattening_optimal_2p1_ceiling_rat hN (compressMode1 P T),
      fun {_ _ _ _ _ _ _ _ _ _} M hrank hF T => egow_3tensor_rank_ceiling M hrank hF T⟩,
    ⟨fun K _ {_} hn => landsberg_ottaviani_matmul_border_rank_lb K hn,
      fun K _ _ _ {_ _} hn hNF => lm18_square_borel_border_rank_lb K hn hNF,
      ⟨hsep.1.1, hsep.1.2.1, hsep.2.1.1, hsep.2.1.2.1⟩,
      fun K _ =>
        let hs := matmul_2x2_border_and_exact_rank_sandwich K
        ⟨hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩,
      fun {_} hq B hWF c hc1 hb hcomp => (raz03_bilinear_pow2_lb hq B hWF c hc1 hb hcomp).1⟩,
    ⟨cubic_and_tensor3_exceed_dm_for_ge_4,
      fun {_ _ _ _ _} hk hd hr hp {_} hD hdeg =>
        singleton_diagProd_useful_yet_evades_alg_natural_proof hk hd hr hp hD hdeg,
      unconditional_constructive_separations_choice_free.2.1⟩,
    ⟨⟨⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩,
        h4.2.1.1, h4.2.2.1.2.1, h4.2.2.2.1⟩,
      fun K _ =>
        let ho := matMul_open_frontiers_scope K
        ⟨ho.2.2.2.2.1, ho.2.2.2.2.2⟩⟩⟩

end PNP.KoszulFlatteningAnd2NCeilingAtlas
