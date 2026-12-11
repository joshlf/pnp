/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebrizationBarrier
import PNP.AnalyticRankAndBiasCore
import PNP.AnalyticRankBiasAndNOFCorrelationAtlas
import PNP.BHHKK18SubspaceTensorProbCore
import PNP.BHHKK18TensorRankBiasTheorem
import PNP.BPSNOFDiscrepancyAndGIPBounds
import PNP.CohenMoshkovitzJanzerRankEquivalence
import PNP.DegreeKThresholdAndCCProofCore
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.GrandBarrierSynthesis
import PNP.HeytingFPBinaryBridge
import PNP.HK71BilinearTensorRankCore
import PNP.HK71TwoByTwoRankSevenTheorem
import PNP.LovettAnalyticSubadditivityAndPRBound
import PNP.MultipartyNOFAndLSProtocolCore
import PNP.NaturalProofsBarrier
import PNP.OracleComplexityClasses
import PNP.PichVTC0AndVNC1Unprovability

/-!
# BHHKK18 Bias, Correlation, Tensor Rank, Clocked BinaryMachine, and Barrier Atlas

This zero-Mathlib-import atlas integrates `PNP.BHHKK18SubspaceTensorProbCore` and
`PNP.BHHKK18TensorRankBiasTheorem` (*Bhrushundi–Harsha–Hatami–Kopparty–Kumar*,
*On Multilinear Forms: Bias, Correlation, and Tensor Rank*, `arXiv:1804.09124v2`; conference
version *APPROX/RANDOM 2020*, `doi:10.4230/LIPIcs.APPROX/RANDOM.2020.29`) with the live tensor,
correlation, clocked `BinaryMachine`, and barrier infrastructure across the repository:

1. **Multilinear Rank, Analytic Rank, `GF(2^k)` Trace, and `HK71` Bridges (`Section 1`):**
   - Connects `bhhkk18_corollary_4_5_bilinearRank` (`bias ≥ (3 / 4)^t`) to
     `AnalyticRankBiasAndNOFCorrelationAtlas.analyticRank_tensor3_le_bilinearRank`
     (`analyticRank ≤ partitionRank ≤ sliceRank ≤ bilinearRank`, giving `bias ≥ 2^{-t}`) and
     shows strict sharpening `(1/2)^t < (3/4)^t` for all positive bilinear ranks `t ≥ 1`.
   - Packages the concrete `GF(2^k)` trace tensor witnesses (`k = 1, 2, 3` Karatsuba upper
     bounds, universal `k ≥ 5649` `2.409 k` threshold, `k = 4732` and `k = 5648` threshold
     falsifiers, and partition-respecting correlation `bhhkk18_lemma_3_12`).
   - Bridges `matMulTensor (ZMod 2) n n n` into `HK71TwoByTwoRankSevenTheorem.hk71_zmod2_exact_rank_seven`
     (`n = 2` rank `7 < 7.2`, `f2MatMul222ZeroFibersFast = 58`, `2 × 2` rank counts `{0: 1, 1: 9, 2: 6}`)
     together with `bhhkk18_theorem_4_11` (`1.8 n^2 ≤ bilinearRank` for `n ≥ 50`).
   - Combines repaired `Thms 3.1, 3.2, 3.4` and `Lem 4.3` with `AnalyticRankBiasAndNOFCorrelationAtlas`
     NOF correlation/discrepancy theorems.
2. **`Type 0` Clocked `BinaryMachine` Realization (`Section 2`):**
   - Implements the `𝔽₂` inner-product evaluator `f2InnerProdW : Word → Word` directly in
     `CorePolyTimeFn` (`HeytingFPBinaryBridge`) and compiles it via `coreWordExpr_to_bm_polyTimeFn`
     and `corePolyTimeFn_iff_bmPolyTimeFn` to a clocked polynomial-time `BinaryMachine` transducer
     `BMPolyTimeFn f2InnerProdW`, proving exact agreement with `ZMod 2` dot products.
3. **Four-Barrier Synthesis & Isolated `Peano` Capstone (`Section 3`):**
   - Synthesizes all BHHKK18 results with the four classical/bounded-arithmetic barriers
     (`Razborov–Rudich` Natural Proofs, `Aaronson–Wigderson` Algebrization, `Krajíček–Pich`
     `V⁰/VTC⁰/VNC¹` KPT unprovability, and `AnalyticRankBiasAndNOFCorrelationAtlas`) without any
     proof-theoretic consistency hypothesis (`bhhkk18_four_barriers_atlas_unconditional`).
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to the
     final capstone theorem `bhhkk18_peano_consistent_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.BHHKK18BiasCorrelationTensorAtlas

open scoped BigOperators
open PNP.AlgebrizationBarrier
open PNP.AnalyticRankAndBiasCore
open PNP.AnalyticRankBiasAndNOFCorrelationAtlas
open PNP.BHHKK18SubspaceTensorProbCore
open PNP.BHHKK18TensorRankBiasTheorem
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.CohenMoshkovitzJanzerRankEquivalence
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.GrandBarrierSynthesis
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge
open PNP.HK71BilinearTensorRankCore
open PNP.HK71TwoByTwoRankSevenTheorem
open PNP.LovettAnalyticSubadditivityAndPRBound
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability

/-! ## Section 1: Tensor Rank, `GF(2^k)` Trace, `HK71`, and NOF Correlation Bridges -/

/-- **BHHKK18 Sharpens `AnalyticRank` (`d = 3`):**
For every 3-tensor `T : Tensor3 (ZMod 2) a b c`, combines the analytic/partition/slice/bilinear
chain (`analyticRank ≤ partitionRank ≤ sliceRank ≤ bilinearRank`) with `bhhkk18_corollary_4_5`
(`(3 / 4)^t ≤ biasQ (tensor3ToMTensor T)`), and witnesses the strict improvement `(1 / 2)^t < (3 / 4)^t`
whenever `1 ≤ bilinearRank T`. -/
theorem bhhkk18_cor45_sharpens_analytic_rank {a b c : Nat} (T : Tensor3 (ZMod 2) a b c) :
    analyticRank (tensor3ToMTensor T) ≤ (partitionRank (tensor3ToMTensor T) : ℝ) ∧
    partitionRank (tensor3ToMTensor T) ≤ sliceRank (tensor3ToMTensor T) ∧
    sliceRank (tensor3ToMTensor T) ≤ bilinearRank T ∧
    (3 / 4 : ℚ) ^ (bilinearRank T) ≤ biasQ (tensor3ToMTensor T) ∧
    (1 ≤ bilinearRank T → (1 / 2 : ℚ) ^ (bilinearRank T) < (3 / 4 : ℚ) ^ (bilinearRank T)) := by
  have hchain := analyticRank_tensor3_le_bilinearRank T
  have h45 := bhhkk18_corollary_4_5_bilinearRank T
  refine ⟨hchain.1, hchain.2.1, hchain.2.2.1, h45, fun ht => ?_⟩
  exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)

/-- **Concrete `GF(2^k)` Trace & Partition Correlation Bridge:**
Combines exact bias (`bhhkk18_lemma_4_6`), universal `k ≥ 1` and `k ≥ 5649` trace-tensor rank
lower bounds with `k = 1, 2, 3` Karatsuba upper bounds and `k = 4732, 5648` falsifiers
(`bhhkk18_corollary_4_7`), and partition-respecting `(d-1)`-linear correlation
(`bhhkk18_lemma_3_12`). -/
theorem bhhkk18_concrete_gf2_trace_witness :
    (∀ (k : Nat) (hk : 1 ≤ k),
      biasQ (tensor3ToMTensor (traceTensor k hk)) =
        ((2 : ℚ) ^ (k + 1) - 1) / ((2 : ℚ) ^ (2 * k)) ∧
      ((k : ℝ) - 1) * Real.logb (4 / 3) 2 < (bilinearRank (traceTensor k hk) : ℝ) ∧
      bilinearRank (traceTensor k hk) ≤ k * (k + 1) / 2) ∧
    (∀ (k : Nat) (hk : 5649 ≤ k),
      2409 * k ≤ 1000 * bilinearRank (traceTensor k (by omega))) ∧
    ((bilinearRank (traceTensor 1 (by decide)) ≤ 1 ∧
        bilinearRank (traceTensor 2 (by decide)) ≤ 3 ∧
        bilinearRank (traceTensor 3 (by decide)) ≤ 6) ∧
      ((3 / 4 : ℚ) ^ 11399 ≤ biasQ (tensor3ToMTensor (traceTensor 4732 (by decide))) ∧
        (3 / 4 : ℚ) ^ 13606 ≤ biasQ (tensor3ToMTensor (traceTensor 5648 (by decide))))) ∧
    (∀ (d k : Nat) (hk : 1 ≤ k)
        (v : Fin d → (Fin d → Fin k → ZMod 2) → GF2 k),
        (∀ (i : Fin d) (x : Fin d → Fin k → ZMod 2) (w : Fin k → ZMod 2),
          v i (Function.update x i w) = v i x) →
        (∀ (i j : Fin d) (x : Fin d → Fin k → ZMod 2) (w₁ w₂ : Fin k → ZMod 2),
          i ≠ j → v i (Function.update x j (w₁ + w₂)) =
            v i (Function.update x j w₁) + v i (Function.update x j w₂)) →
        ∀ (gLast : (Fin d → Fin k → ZMod 2) → ZMod 2),
      |fnCorrQ (traceMultilinearForm d k hk)
          (fun x => (∑ i : Fin d,
              gf2Trace k (v i (fun j => x j.castSucc) * gf2Equiv k hk (x (Fin.last d)))) +
            gLast (fun j => x j.castSucc))| ≤ (d : ℚ) / ((2 : ℚ) ^ k)) := by
  refine ⟨fun k hk => ⟨bhhkk18_lemma_4_6 k hk, (bhhkk18_corollary_4_7.1 k hk).2,
      bilinearRank_traceTensor_le_choose_two k hk⟩,
    fun k hk => (bhhkk18_corollary_4_7.2.1 k hk).1,
    ⟨⟨by simpa using bilinearRank_traceTensor_le_choose_two 1 (by decide),
      by simpa using bilinearRank_traceTensor_le_choose_two 2 (by decide),
      by simpa using bilinearRank_traceTensor_le_choose_two 3 (by decide)⟩,
     bhhkk18_corollary_4_7.2.2.2.1.1, bhhkk18_corollary_4_7.2.2.2.2.1⟩,
    bhhkk18_lemma_3_12⟩

/-- **Matrix Multiplication `BHHKK18` ↔ `HK71` Witness:**
Unifies `bhhkk18_claim_4_12` (`Pr[rank = r] ≤ 4 · 2^{-(n-r)^2}` + `n = 2` counts `{0: 1, 1: 9, 2: 6}`),
`bhhkk18_lemma_4_10` (`bias(M_n) ≤ (4n + 1) · 2^{-3n^2/4}` + `n = 1` falsifier `3 / 4`),
`bhhkk18_theorem_4_11` (`n ≥ 50` `1.8 n^2` bound + `n = 1, 2` falsifiers), and live `HK71` /
`AnalyticRankBiasAndNOFCorrelationAtlas` `⟨2, 2, 2⟩` witnesses (`hk71_zmod2_exact_rank_seven`,
`f2MatMul222ZeroFibersFast = 58`). -/
theorem bhhkk18_concrete_matmul_hk71_witness :
    (∀ (n r : Nat), r ≤ n →
      ((Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) => y.rank = r)).card : ℚ) /
          ((2 : ℚ) ^ (n * n)) ≤ (4 : ℚ) / ((2 : ℚ) ^ ((n - r) ^ 2))) ∧
    ((Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.rank = 1)).card = 9 ∧
      biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) 1 1 1)) = 3 / 4) ∧
    (∀ n : Nat, 1 ≤ n →
      (biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n)) : ℝ) ≤
        ((4 * n + 1 : ℝ)) * (2 : ℝ) ^ (-(3 * ((n : ℝ) ^ 2) / 4)) ∧
      ((3 * ((n : ℝ) ^ 2) * Real.log 2 / 4 - Real.log (4 * n + 1 : ℝ)) / Real.log (4 / 3) ≤
        (bilinearRank (matMulTensor (ZMod 2) n n n) : ℝ))) ∧
    (∀ n : Nat, 50 ≤ n →
      9 * n * n ≤ 5 * bilinearRank (matMulTensor (ZMod 2) n n n) ∧
      (1.8 : ℝ) * ((n : ℝ) ^ 2) ≤ (bilinearRank (matMulTensor (ZMod 2) n n n) : ℝ)) ∧
    (bilinearRank (matMulTensor (ZMod 2) 1 1 1) = 1 ∧
      bilinearRank (matMulTensor (ZMod 2) 2 2 2) = 7 ∧
      HasBilinearDecomp (matMulTensor (ZMod 2) 2 2 2) 7 ∧
      ¬ HasBilinearDecomp (matMulTensor (ZMod 2) 2 2 2) 6 ∧
      f2MatMul222ZeroFibersFast = 58) :=
  ⟨bhhkk18_claim_4_12.1,
   ⟨bhhkk18_claim_4_12.2.2.1, bhhkk18_lemma_4_10.2.1⟩,
   fun n hn => ⟨(bhhkk18_lemma_4_10.1 n hn).2, (bhhkk18_theorem_4_11.1 n hn).2⟩,
   bhhkk18_theorem_4_11.2.1,
   ⟨bhhkk18_theorem_4_11.2.2.1.1, hk71_zmod2_exact_rank_seven.1,
    hk71_zmod2_exact_rank_seven.2.1, hk71_zmod2_exact_rank_seven.2.2,
    matMul222_hk71_and_analytic_witness.2.2.2⟩⟩

open Classical in
/-- **Random `d`-Linear Correlation, Random Rank-`t` Bias, & NOF Discrepancy Bridge:**
Connects repaired `bhhkk18_theorem_3_1_quantitative`, `bhhkk18_theorem_3_2`, `bhhkk18_theorem_3_4`,
and `bhhkk18_lemma_4_3` directly to `AnalyticRankBiasAndNOFCorrelationAtlas` (`GIP` tensor bias
and `k`-party `DISJ` NOF communication lower bounds). -/
theorem bhhkk18_random_correlation_vs_nof_bridge :
    (∀ {d k ℓ : Nat}, 2 ≤ d → 1 ≤ k → 2 * ℓ ≤ d → ∀ {ε : ℝ},
        0 < ε → (d : ℝ) < (2 : ℝ) ^ (ε * (k : ℝ) / 5) →
        (10 : ℝ) < 3 * ε * (k : ℝ) →
      40 ≤ ε * (k : ℝ) ^ (d - 1) →
      ((Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) =>
          ∃ p : MvPolynomial (Fin (d * k)) (ZMod 2), p.totalDegree ≤ ℓ ∧
            (2 : ℝ) ^ (-(1 - ε) * (k : ℝ)) ≤
              |fnCorrR (evalMTensor T ∘ (mArgEquiv d k).symm)
                (fun x => MvPolynomial.eval x p)|)).card : ℝ) / ((2 : ℝ) ^ (k ^ d)) ≤
        (2 : ℝ) ^ ((2 * Real.exp 1 * (k : ℝ)) ^ ((d : ℝ) / 2) -
          (ε ^ 2 / 40) * (k : ℝ) ^ d)) ∧
    (∀ (d k t : Nat), 1 ≤ d → 1 ≤ k →
      (∑ M : Fin t → RankOneForm (fun _ : Fin d => k), fnBiasQ (evalSumRankOne M)) /
          (Fintype.card (Fin t → RankOneForm (fun _ : Fin d => k)) : ℚ) ≤
        (d : ℚ) / ((2 : ℚ) ^ k) + (1 - (2 : ℚ) / ((2 : ℚ) ^ d)) ^ t) ∧
    ((∀ m n : Nat,
        (cylCorr (gip (m + 1) n) (fun _ _ => true) : ℂ) =
          (2 ^ ((m + 1) * n) : ℂ) * (biasQ (gipTensor (m + 1) n) : ℂ)) ∧
      (∀ {m_p d : Nat}, 1 ≤ m_p → 4 ≤ d →
        ∀ π : PNP.DegreeKThresholdAndCCProofCore.NOFProtocol
            (m_p + 1) (fun _ => Fin (bpsDisjN m_p d) → Bool) Bool,
          (∀ x, π.eval x = disj (m_p + 1) (bpsDisjN m_p d) x) → d ≤ π.cost)) := by
  refine ⟨fun {d k ℓ} hd hk hℓ {ε} hε hd_bnd h10 h40 => ?_,
    bhhkk18_lemma_4_3,
    ⟨fun m n => (gip_cylCorr_eq_biasQ_and_nof_bounds m n).1,
     fun hm hd π hcomp => disj_nof_comm_lb hm hd π hcomp⟩⟩
  convert (bhhkk18_theorem_3_1_quantitative hd hk hℓ hε hd_bnd h10).2 h40

/-! ## Section 2: `Type 0` Clocked `BinaryMachine` Realization (`CorePolyTimeFn` ↔ `BMPolyTimeFn`) -/

private def f2InnerStep (b : Bool) (acc _ : HeytingRefutationLattice.Word) :
    HeytingRefutationLattice.Word :=
  let yRem := sndWord acc
  let par := (fstWord acc).head? == some true
  let bitY := yRem.head? == some true
  let newPar := if b then (if bitY then !par else par) else par
  pairWord [newPar] yRem.tail

/-- Polynomial-time word-level `𝔽₂` inner-product transducer `f2InnerProdW (pairWord x y)`:
computes `[∑_i x_i ∧ y_i (mod 2)]` wrapped in `pairWord [parity] remainingY` (`fstWord` extracts
the parity singleton bit `[Bool]`). -/
def f2InnerProdW (u : HeytingRefutationLattice.Word) : HeytingRefutationLattice.Word :=
  fstWord ((fstWord u).foldl (fun acc b => f2InnerStep b acc u) (pairWord [false] (sndWord u)))

private theorem f2InnerProdW_eq_foldl (x y : HeytingRefutationLattice.Word) :
    f2InnerProdW (pairWord x y) =
      fstWord (x.foldl (fun acc b => f2InnerStep b acc (pairWord x y)) (pairWord [false] y)) := by
  simp [f2InnerProdW, fstWord_pairWord, sndWord_pairWord]

private theorem word_length_tail_le (w : HeytingRefutationLattice.Word) :
    w.tail.length ≤ w.length := by
  cases w <;> simp

private theorem f2InnerStep_length (b : Bool) (acc u : HeytingRefutationLattice.Word)
    (hle : (sndWord acc).length ≤ u.length) :
    acc.length ≤ 2 * u.length + 3 → (sndWord (f2InnerStep b acc u)).length ≤ u.length := by
  intro _
  dsimp only [f2InnerStep]
  rw [sndWord_pairWord]
  exact le_trans (word_length_tail_le _) hle

private theorem foldl_f2InnerStep_ofFn (k : Nat) (u : HeytingRefutationLattice.Word) :
    ∀ (par : Bool) (x y : Fin k → ZMod 2) (rest : HeytingRefutationLattice.Word),
      (List.ofFn fun i => decide (x i = 1)).foldl (fun acc b => f2InnerStep b acc u)
          (pairWord [par] ((List.ofFn fun i => decide (y i = 1)) ++ rest)) =
        pairWord [xor par (decide ((∑ i : Fin k, x i * y i) = 1))] rest := by
  induction k with
  | zero =>
      intro par x y rest
      simp
  | succ m ih =>
      intro par x y rest
      rw [List.ofFn_succ, List.ofFn_succ, List.cons_append, List.foldl_cons]
      have hstep_eq : f2InnerStep (decide (x 0 = 1))
          (pairWord [par] (decide (y 0 = 1) ::
            (List.ofFn (fun i : Fin m => decide (y i.succ = 1)) ++ rest))) u =
          pairWord [xor par (decide (x 0 * y 0 = 1))]
            (List.ofFn (fun i : Fin m => decide (y i.succ = 1)) ++ rest) := by
        dsimp only [f2InnerStep]
        rw [fstWord_pairWord, sndWord_pairWord, List.tail_cons]
        congr 1
        refine congrArg (fun b => [b]) ?_
        simp only [List.head?_cons]
        rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
          rcases zmod2_eq_zero_or_one (y 0) with hy0 | hy0 <;>
          cases par <;> simp [hx0, hy0]
      rw [hstep_eq, ih]
      congr 1
      refine congrArg (fun b => [b]) ?_
      rw [Fin.sum_univ_succ]
      rcases zmod2_eq_zero_or_one (x 0 * y 0) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (∑ i : Fin m, x i.succ * y i.succ) with hb | hb <;>
        cases par <;> simp [ha, hb]

private theorem core_headBit_bool
    {f : HeytingRefutationLattice.Word → HeytingRefutationLattice.Word}
    (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [((f x).head? == some true)]) :=
  (core_ite (core_comp core_headBit hf) (core_const [true]) (core_const [false])).of_eq fun x => by
    cases f x with
    | nil => rfl
    | cons a _ => cases a <;> rfl

/-- Every `BHHKK18` rank-1 inner-product evaluator is computable in `CorePolyTimeFn` and compiles
to a `Type 0` clocked polynomial-time `BinaryMachine` transducer `BMPolyTimeFn`. -/
theorem f2InnerProdW_core_and_bm_polyTimeFn :
    CorePolyTimeFn f2InnerProdW ∧ BMPolyTimeFn f2InnerProdW ∧
    (∀ (k : Nat) (x y : Fin k → ZMod 2),
      f2InnerProdW (pairWord (List.ofFn fun i => decide (x i = 1))
          (List.ofFn fun i => decide (y i = 1))) =
        [decide ((∑ i : Fin k, x i * y i) = 1)]) := by
  have hstep : CorePolyTimeFn (fun p =>
      f2InnerStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_b := core_headBit_bool core_fst
    let p_acc := core_fst_of core_snd
    let p_yRem := core_snd_of p_acc
    let p_par := core_headBit_bool (core_fst_of p_acc)
    let p_bitY := core_headBit_bool p_yRem
    let p_notPar := core_ite p_par (core_const [false]) (core_const [true])
    let p_parFlip := core_ite p_bitY p_notPar p_par
    let p_newPar := core_ite p_b p_parFlip p_par
    refine (core_pair p_newPar (core_tailW_of p_yRem)).of_eq fun p => ?_
    dsimp only [f2InnerStep, p_b, p_acc, p_yRem, p_par, p_bitY, p_notPar, p_parFlip, p_newPar]
    have hhead_iff : ∀ (w : HeytingRefutationLattice.Word),
        (w.head? == some true) = w.headD false :=
      fun w => by cases w with | nil => rfl | cons a _ => cases a <;> rfl
    rw [hhead_iff (fstWord p)]
    cases (fstWord p).headD false <;>
      cases (fstWord (fstWord (sndWord p))).head? == some true <;>
      cases (sndWord (fstWord (sndWord p))).head? == some true <;> rfl
  have hfold : CorePolyTimeFn (fun u =>
      (fstWord u).foldl (fun acc b => f2InnerStep b acc u) (pairWord [false] (sndWord u))) := by
    refine core_loopBits_bounded core_fst (core_pair (core_const [false]) core_snd) hstep
      (fun u acc => ∃ par : Bool, ∃ yRem : HeytingRefutationLattice.Word,
        acc = pairWord [par] yRem ∧ yRem.length ≤ u.length) 3 1 ?_ ?_
    · intro u
      exact ⟨false, sndWord u, rfl, sndWord_length_le u⟩
    · intro u b acc ⟨par, yRem, hacc, hyRem⟩
      subst hacc
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, List.length_singleton, pow_one]
        omega
      · dsimp only [f2InnerStep]
        rw [fstWord_pairWord, sndWord_pairWord]
        exact ⟨_, yRem.tail, rfl, le_trans (word_length_tail_le yRem) hyRem⟩
  have hcore : CorePolyTimeFn f2InnerProdW := core_fst_of hfold
  refine ⟨hcore, coreWordExpr_to_bm_polyTimeFn hcore, fun k x y => ?_⟩
  rw [f2InnerProdW_eq_foldl]
  have hres := foldl_f2InnerStep_ofFn k
    (pairWord (List.ofFn fun i => decide (x i = 1)) (List.ofFn fun i => decide (y i = 1)))
    false x y []
  rw [List.append_nil] at hres
  rw [hres, fstWord_pairWord, Bool.false_xor]

/-! ## Section 3: Four-Barrier Atlas & Isolated `Peano` Capstone -/

/-- **BHHKK18 Unconditional Four-Barrier Atlas (Zero `Consistent Peano` Assumption):**
Integrates the core `BHHKK18` theorems (`Thm 3.1`, `Lem 3.12`, `Thm 4.1`, `Cor 4.7`, `Lem 4.10`,
`Thm 4.11`, `Claim 4.12`), the `Type 0` clocked `BinaryMachine` witness `f2InnerProdW`,
`AnalyticRankBiasAndNOFCorrelationAtlas`, and all four classical/bounded-arithmetic barriers:
1. **Razborov–Rudich Natural Proofs (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`);**
2. **Aaronson–Wigderson Bidirectional Algebrization
   (`AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np`);**
3. **Krajíček–Pich `V⁰` / `VTC⁰` / `VNC¹` Witnessing & Unprovability Contrast
   (`PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`);**
4. **`AnalyticRankBiasAndNOFCorrelationAtlas` unconditional synthesis (`EGOW`, `HK71`, `BPS` NOF). -/
theorem bhhkk18_four_barriers_atlas_unconditional :
    (∀ (k : Nat) (hk : 5649 ≤ k), 2409 * k ≤ 1000 * bilinearRank (traceTensor k (by omega))) ∧
    (∀ n : Nat, 50 ≤ n → 9 * n * n ≤ 5 * bilinearRank (matMulTensor (ZMod 2) n n n)) ∧
    (CorePolyTimeFn f2InnerProdW ∧ BMPolyTimeFn f2InnerProdW) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    ((∀ L : List Bool → Bool,
        OracleComplexityClasses.InNPA (algExtOracle algFixOracle) L →
          OracleComplexityClasses.InPA (algExtOracle algFixOracle) L) ∧
      (OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ OracleComplexityClasses.InPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool sepOracle))) ∧
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    (6 ≤ bilinearRank (matMulTensor (ZMod 2) 2 2 2) ∧ f2MatMul222ZeroFibersFast = 58) := by
  exact ⟨fun k hk => (bhhkk18_corollary_4_7.2.1 k hk).1,
    fun n hn => (bhhkk18_theorem_4_11.2.1 n hn).1,
    ⟨f2InnerProdW_core_and_bm_polyTimeFn.1, f2InnerProdW_core_and_bm_polyTimeFn.2.1⟩,
    razborov_rudich_natural_proofs_barrier,
    ⟨algebrization_prevents_p_eq_np_and_p_neq_np.1.1,
      algebrization_prevents_p_eq_np_and_p_neq_np.2.1.1⟩,
    ⟨v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
      v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
    ⟨matMul222_hk71_and_analytic_witness.1, matMul222_hk71_and_analytic_witness.2.2.2⟩⟩

/-- **Final `BHHKK18` Grand Capstone (Strictly Isolating `[FFL.Entailment.Consistent Peano]`):**
Combines `bhhkk18_four_barriers_atlas_unconditional` with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under the single isolated
consistency assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem bhhkk18_peano_consistent_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (k : Nat) (hk : 5649 ≤ k), 2409 * k ≤ 1000 * bilinearRank (traceTensor k (by omega))) ∧
    (∀ n : Nat, 50 ≤ n → 9 * n * n ≤ 5 * bilinearRank (matMulTensor (ZMod 2) n n n)) ∧
    (BMPolyTimeFn f2InnerProdW) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
        (PNP.ConstructiveKarpLipton.firstHardTable n S)) := by
  have hg := four_barrier_and_escape_route_synthesis
  have hu := bhhkk18_four_barriers_atlas_unconditional
  exact ⟨hu.1, hu.2.1, hu.2.2.1.2, hg.1.1.2.2.2.2.2.2, hg.2.2.2.2.2.1⟩

end PNP.BHHKK18BiasCorrelationTensorAtlas
