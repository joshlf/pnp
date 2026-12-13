/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Yin16RichnessAndClaim34Core
import PNP.Yin16FiniteMartonHarperCore
import PNP.Yin16CellProbeRichnessTheorem
import PNP.LPPPYZ24NonAdaptiveCellProbeLBCore
import PNP.GM07SuccinctCellProbeCore
import PNP.MNSW98AsymmetricCommCore
import PNP.PT06CellProbeDirectSumModelCore
import PNP.CuttingPlanesWordArith
import PNP.ClockedPratt75PrimalityRepair
import PNP.UniformRefutersUnconditionalIS12Atlas

/-!
# Grand Atlas: Yin '16 Cell-Probe Richness Levels & Static ANN Lower Bounds (`§§1–5.1`)

This zero-direct-`Mathlib` synthesis atlas integrates the clean-room, black-box-free,
`MeasureTheory`-free formalization of Yitong Yin, *"Simple average-case lower bounds for
approximate near-neighbor from isoperimetric inequalities"*, ICALP 2016 (LIPIcs Vol. 55, Art. 84,
`https://doi.org/10.4230/LIPIcs.ICALP.2016.84`; `https://arxiv.org/abs/1602.05391`), strictly
covering Sections 1–5.1 and strictly excluding Section 5.2 (`ℓ_∞`):

1. **Finite `decide` Sanity & Refutation Controls (`Section 1`):**
   - Exact finite binomial ratio checks for omitted `Claim 3.4` (`yin16_claim34_binomial_decide_control`),
     degeneracy witnesses for the repaired `Lemma 4.1` log-base guard `max(2, sw / (n log₂ Ψ))`
     and `Δ` denominator (`[YIN16-E2]`, `yin16_e2_degenerate_sw_decide_control`), and explicit
     refutations of the printed `d ≥ 32 log₂ n` threshold at `(2, 32)`, `(3, 51)`, `(4, 64)`
     alongside the repaired `d ≥ 32 ln(2n)` radius guarantee (`[YIN16-E3]`).
2. **Clocked `BinaryMachine` (`Type 0`, `InBM_P`) Parameter Verifiers (`Section 2`):**
   - Compiles canonical binary-word verifiers `yin16Claim34ParamsCheckW` (`4 M ≤ Δ ≤ s`) and
     `yin16HammingRegimeCheckW` (`1 ≤ n`, `1 ≤ γ`, `32 * (bitLen n + 1) ≤ d`, `1024 γ^2 ≤ d`)
     into `BMPolyTimeFn` and `InBM_P`, proving `yin16HammingRegimeCheckW_implies_thm54` and
     concrete positive/negative `decide` controls.
3. **Explicit `§§1–5.1` Scope Record & Cross-Repo Cell-Probe Bridges (`Section 3`):**
   - Records every Theorem, Lemma, Proposition, Claim, and Corollary across Sections 1–5.1 in
     `Yin16ScopeRecord` (marking Section 5.2 `ℓ_∞` strictly excluded) and bridges to
     `PNP.GM07SuccinctCellProbeCore`, `PNP.MNSW98AsymmetricCommCore`,
     `PNP.PT06CellProbeDirectSumModelCore`, `PNP.LPPPYZ24NonAdaptiveCellProbeLB`,
     `PNP.Dinur23HellingerAndMissingElementCore`, and `PNP.KK16FiniteMartonDiameterCore`.
4. **Master Peano-Free Atlas & Isolated Peano-Conditional Grand Capstone (`Section 4`):**
   - Pairs the full Yin '16 stack with `PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`
     with zero Peano assumptions (`yin16_peano_free_atlas`), and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `yin16_peano_consistent_grand_capstone`.
-/

set_option autoImplicit false

namespace PNP.Yin16CellProbeLevelsAtlas

open PNP.ClockedAlternationCore (bmTuple3 InBM_P)
open PNP.HeytingRefutationLattice
  (Word fstWord sndWord pairWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (BMPolyTimeFn CorePolyTimeFn core_fst core_snd core_pair core_const core_ite
   core_loopBits_bounded corePolyTimeFn_iff_bmPolyTimeFn)
open PNP.CuttingPlanesWordArith
  (core_fst_of core_snd_of core_tailW_of core_isNil_of core_notW core_out_bound
   encodeNatB decodeNatB decodeNatB_encodeNatB decodeNatB_nil decodeNatB_cons
   encodeNatB_length_le isCanonNatB isCanonNatB_encodeNatB encodeNatB_decodeNatB
   core_isCanonNatB_of addNatB addNatB_spec core_addNatB_of
   ltNatB ltNatB_iff core_ltNatB_of mulNatB mulNatB_spec core_mulNatB_of)
open PNP.ClockedDerandCRTYAndLiuPassRepair (bmTuple3_eq_pairWord)
open PNP.ClockedPratt75PrimalityRepair (inBM_P_of_corePolyTimeFn core_andW)
open PNP.Yin16RichnessAndClaim34Core
  (claim34_cell_sampling_subset claim34_good_db_resolved proposition_3_2_same_cert_same_queries
   claim33_good_databases proposition_3_5_popular_cert yin16_lemma_3_1_richness
   yin16_lemma_3_1_richness_base2 yin16_lemma_3_1_las_vegas)
open PNP.Yin16FiniteMartonHarperCore
  (yin16_e3_refutation_2_32 yin16_e3_refutation_3_51 yin16_e3_refutation_4_64
   yin16_e3_repaired_dim_radius hamming_ball_hoeffding_le hamming_weak_indep
   hamming_finite_marton_expanding)
open PNP.Yin16CellProbeRichnessTheorem
  (yin16_lemma_4_1_repaired yin16_lemma_4_1_total_conjunction yin16_proposition_5_1_ann_no_rect
   yin16_corollary_5_2_ann_lb yin16_corollary_5_2_las_vegas yin16_theorem_1_2_metric_ann_lb
   yin16_theorem_5_4_hamming_ann_lb yin16_theorem_1_1_hamming_ann_single_lb
   yin16_e3_dim_of_two_pow_bound)

/-! ## Section 1: Finite `decide` Sanity & Negative Controls -/

/-- Exact finite `decide` sanity controls for the omitted binomial sampling ratio in `Claim 3.4`:
for `(s, Δ, M) = (8, 4, 1)` and `(6, 4, 1)`, every `k ≤ 2` satisfies
`C(s, Δ) * Δ^k ≤ C(s - k, Δ - k) * (2 s)^k`. -/
theorem yin16_claim34_binomial_decide_control :
    (∀ k : Fin 3, Nat.choose 8 4 * 4 ^ k.1 ≤ Nat.choose (8 - k.1) (4 - k.1) * 16 ^ k.1) ∧
    (∀ k : Fin 3, Nat.choose 6 4 * 4 ^ k.1 ≤ Nat.choose (6 - k.1) (4 - k.1) * 12 ^ k.1) := by
  decide

/-- Exact finite `decide` degeneracy and small-word controls for repaired `Lemma 4.1` (`[YIN16-E2]`):
when `s * w = n * log₂ Ψ` (`(8, 4, 8, 32)`), the unguarded ratio `(8 * 4) / 32 = 1` collapses
`Nat.log 2 1 = 0`, whereas `max 2 ((8 * 4) / 32) = 2` keeps `Nat.log 2 2 = 1`; moreover at
`s = 64, w = 2, Δ = 1`, `w < Nat.log 2 (s / Δ)` (`2 < 6`). -/
theorem yin16_e2_degenerate_sw_decide_control :
    8 * 4 = 32 ∧ Nat.log 2 ((8 * 4) / 32) = 0 ∧
      Nat.log 2 (max 2 ((8 * 4) / 32)) = 1 ∧ 2 < Nat.log 2 (64 / 1) := by
  decide

/-- Unified bundle of `[YIN16-E3]` refutation controls (`(2, 32)`, `(3, 51)`, `(4, 64)`) and the
certified repaired dimension-to-radius theorem `yin16_e3_repaired_dim_radius`. -/
theorem yin16_e3_dimension_controls_bundle :
    (2 ^ 32 ≤ 2 ^ 32 ∧ 3 ^ 32 < 2 ^ 51 ∧ 4 ^ 32 ≤ 2 ^ 64) ∧
    (type_of% @yin16_e3_refutation_2_32) ∧
    (type_of% @yin16_e3_refutation_3_51) ∧
    (type_of% @yin16_e3_refutation_4_64) ∧
    (type_of% @yin16_e3_repaired_dim_radius) :=
  ⟨by decide, yin16_e3_refutation_2_32, yin16_e3_refutation_3_51,
   yin16_e3_refutation_4_64, @yin16_e3_repaired_dim_radius⟩

/-! ## Section 2: Clocked `BinaryMachine` (`Type 0`, `InBM_P`) Parameter Verifiers -/

private theorem decodeNatB_lt_two_pow_local : ∀ (w : Word), decodeNatB w < 2 ^ w.length
  | [] => by simp [decodeNatB_nil]
  | b :: ws => by
      have ih := decodeNatB_lt_two_pow_local ws
      simp only [decodeNatB_cons, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

private def wordBitLenStep (acc : Word) : Word :=
  let rem := fstWord acc
  let cnt := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (addNatB cnt [true])

/-- Compute `encodeNatB w.length`, the canonical binary representation of the bit-length of `w`. -/
def wordBitLenB (w : Word) : Word :=
  sndWord (w.foldl (fun acc _ => wordBitLenStep acc) (pairWord w []))

private theorem wordBitLen_fold (xs rem cnt : Word) (hrem : rem.length = xs.length)
    (hcan : isCanonNatB cnt = true) :
    xs.foldl (fun acc _ => wordBitLenStep acc) (pairWord rem cnt) =
      pairWord [] (encodeNatB (decodeNatB cnt + rem.length)) := by
  induction xs generalizing rem cnt with
  | nil =>
      cases rem with
      | nil =>
          simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
          rw [encodeNatB_decodeNatB hcan]
      | cons _ _ => simp at hrem
  | cons _ ts ih =>
      cases rem with
      | nil => simp at hrem
      | cons b rs =>
          have hstep : wordBitLenStep (pairWord (b :: rs) cnt) =
              pairWord rs (addNatB cnt [true]) := by
            simp [wordBitLenStep, fstWord_pairWord, sndWord_pairWord]
          rw [List.foldl_cons, hstep]
          obtain ⟨hc1, hd1, _⟩ := addNatB_spec cnt [true]
          have hdec1 : decodeNatB [true] = 1 := by simp [decodeNatB]
          rw [hdec1] at hd1
          have hih := ih rs (addNatB cnt [true]) (by simpa using hrem) hc1
          rw [hd1] at hih
          have hadd : decodeNatB cnt + 1 + rs.length = decodeNatB cnt + (rs.length + 1) := by omega
          rw [hadd] at hih
          simpa only [List.length_cons] using hih

/-- `wordBitLenB w` computes `encodeNatB w.length`. -/
theorem wordBitLenB_spec (w : Word) : wordBitLenB w = encodeNatB w.length := by
  dsimp only [wordBitLenB]
  rw [wordBitLen_fold w w [] rfl rfl]
  simp [sndWord_pairWord, decodeNatB_nil]

/-- Computing `wordBitLenB` after any `CorePolyTimeFn` lies in `CorePolyTimeFn`. -/
theorem core_wordBitLenB_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => wordBitLenB (f x)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ => wordBitLenStep acc
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hcnt := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_addNatB_of hcnt (core_const [true])))).of_eq fun p => by
        dsimp only [step, wordBitLenStep]
        cases List.isEmpty (fstWord (fstWord (sndWord p))) <;> rfl
  obtain ⟨Cf, Df, _, hCf⟩ := core_out_bound hf
  have hloop := core_loopBits_bounded hf (core_pair hf (core_const [])) hstep
    (fun u acc => ∃ rem cnt, acc = pairWord rem cnt ∧ isCanonNatB cnt = true ∧
      rem.length + decodeNatB cnt ≤ (f u).length)
    (2 * Cf + 2) Df
    (fun u => ⟨f u, [], rfl, rfl, by simp [decodeNatB_nil]⟩)
    (fun u _ acc ⟨rem, cnt, ha, hcan, hl⟩ => by
      subst ha
      have hfu := hCf u
      have h1 : 1 ≤ (u.length + 1) ^ Df := Nat.one_le_pow Df _ (Nat.succ_pos _)
      have hcnt_len : cnt.length ≤ decodeNatB cnt := by
        calc cnt.length = (encodeNatB (decodeNatB cnt)).length := by rw [encodeNatB_decodeNatB hcan]
          _ ≤ decodeNatB cnt := encodeNatB_length_le (decodeNatB cnt)
      have hbd : 2 * rem.length + cnt.length + 1 ≤ (2 * Cf + 2) * (u.length + 1) ^ Df := by
        rw [Nat.add_mul, Nat.mul_assoc]
        omega
      refine ⟨by rw [pairWord_length]; exact hbd, ?_⟩
      dsimp only [step, wordBitLenStep]
      rw [fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], cnt, rfl, hcan, hl⟩
      | cons b rs =>
          obtain ⟨hc1, hd1, _⟩ := addNatB_spec cnt [true]
          have hdec1 : decodeNatB [true] = 1 := by simp [decodeNatB]
          rw [hdec1] at hd1
          refine ⟨rs, addNatB cnt [true], rfl, hc1, ?_⟩
          simp only [List.length_cons] at hl ⊢
          omega)
  exact (core_snd_of hloop).of_eq fun _ => rfl

/-- Clocked `Type 0` binary-word verifier for the `Claim 3.4` / `Lemma 3.1` sampling-window
invariant `4 * M ≤ Δ ≤ s`, encoded as `bmTuple3 (encodeNatB M) (encodeNatB Δ) (encodeNatB s)`. -/
def yin16Claim34ParamsCheckW (pkt : Word) : Bool :=
  let wM := fstWord pkt
  let wΔ := fstWord (sndWord pkt)
  let ws := sndWord (sndWord pkt)
  let w4M := mulNatB (encodeNatB 4) wM
  isCanonNatB wM && isCanonNatB wΔ && isCanonNatB ws &&
    !(ltNatB wΔ w4M) && !(ltNatB ws wΔ)

/-- Exact faithfulness of `yin16Claim34ParamsCheckW` to `4 * M ≤ Δ ∧ Δ ≤ s`. -/
theorem yin16Claim34ParamsCheckW_spec (M Δ s : Nat) :
    yin16Claim34ParamsCheckW (bmTuple3 (encodeNatB M) (encodeNatB Δ) (encodeNatB s)) = true ↔
      4 * M ≤ Δ ∧ Δ ≤ s := by
  dsimp only [yin16Claim34ParamsCheckW]
  rw [bmTuple3_eq_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord]
  rw [isCanonNatB_encodeNatB, isCanonNatB_encodeNatB, isCanonNatB_encodeNatB]
  simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  rw [ltNatB_iff, ltNatB_iff, (mulNatB_spec _ _).2.1,
    decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
  omega

/-- `yin16Claim34ParamsCheckW` is a polynomial-time clocked transducer (`BMPolyTimeFn`). -/
theorem yin16Claim34ParamsCheckW_bmPolyTimeFn :
    BMPolyTimeFn (fun pkt => [yin16Claim34ParamsCheckW pkt]) := by
  refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
  have hwM := core_fst
  have hwΔ := core_fst_of core_snd
  have hws := core_snd_of core_snd
  have hw4M := core_mulNatB_of (core_const (encodeNatB 4)) hwM
  have hc1 := core_isCanonNatB_of hwM
  have hc2 := core_isCanonNatB_of hwΔ
  have hc3 := core_isCanonNatB_of hws
  have hge1 := core_notW (core_ltNatB_of hwΔ hw4M)
  have hge2 := core_notW (core_ltNatB_of hws hwΔ)
  exact core_andW (core_andW (core_andW (core_andW hc1 hc2) hc3) hge1) hge2

/-- `yin16Claim34ParamsCheckW` lies in clocked polynomial time on `BinaryMachine` (`InBM_P`). -/
theorem yin16Claim34ParamsCheckW_inBM_P : InBM_P yin16Claim34ParamsCheckW :=
  inBM_P_of_corePolyTimeFn
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr yin16Claim34ParamsCheckW_bmPolyTimeFn)

/-- Clocked `Type 0` binary-word verifier for the `Theorem 5.4` Hamming ANN regime:
`1 ≤ n`, `1 ≤ γ`, `32 * ((encodeNatB n).length + 1) ≤ d` (discharging `32 ln(2 n) ≤ d`),
and `1024 * γ^2 ≤ d`, encoded as `bmTuple3 (encodeNatB n) (encodeNatB γ) (encodeNatB d)`. -/
def yin16HammingRegimeCheckW (pkt : Word) : Bool :=
  let wn := fstWord pkt
  let wγ := fstWord (sndWord pkt)
  let wd := sndWord (sndWord pkt)
  let w1 := encodeNatB 1
  let wDimMin := mulNatB (encodeNatB 32) (addNatB (wordBitLenB wn) w1)
  let wGamSq := mulNatB (encodeNatB 1024) (mulNatB wγ wγ)
  isCanonNatB wn && isCanonNatB wγ && isCanonNatB wd &&
    !(ltNatB wn w1) && !(ltNatB wγ w1) && !(ltNatB wd wDimMin) && !(ltNatB wd wGamSq)

/-- Exact faithfulness of `yin16HammingRegimeCheckW` to the integer `Theorem 5.4` preconditions. -/
theorem yin16HammingRegimeCheckW_spec (n γ d : Nat) :
    yin16HammingRegimeCheckW (bmTuple3 (encodeNatB n) (encodeNatB γ) (encodeNatB d)) = true ↔
      1 ≤ n ∧ 1 ≤ γ ∧ 32 * ((encodeNatB n).length + 1) ≤ d ∧ 1024 * (γ * γ) ≤ d := by
  dsimp only [yin16HammingRegimeCheckW]
  rw [bmTuple3_eq_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord]
  rw [isCanonNatB_encodeNatB, isCanonNatB_encodeNatB, isCanonNatB_encodeNatB]
  simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  rw [ltNatB_iff, ltNatB_iff, ltNatB_iff, ltNatB_iff,
    (mulNatB_spec _ _).2.1, (addNatB_spec _ _).2.1, wordBitLenB_spec,
    (mulNatB_spec _ _).2.1, (mulNatB_spec _ _).2.1,
    decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB,
    decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
  omega

/-- `yin16HammingRegimeCheckW` is a polynomial-time clocked transducer (`BMPolyTimeFn`). -/
theorem yin16HammingRegimeCheckW_bmPolyTimeFn :
    BMPolyTimeFn (fun pkt => [yin16HammingRegimeCheckW pkt]) := by
  refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
  have hwn := core_fst
  have hwγ := core_fst_of core_snd
  have hwd := core_snd_of core_snd
  have hw1 := core_const (encodeNatB 1)
  have hwLen1 := core_addNatB_of (core_wordBitLenB_of hwn) hw1
  have hwDim := core_mulNatB_of (core_const (encodeNatB 32)) hwLen1
  have hwGamSq := core_mulNatB_of (core_const (encodeNatB 1024)) (core_mulNatB_of hwγ hwγ)
  have hc1 := core_isCanonNatB_of hwn
  have hc2 := core_isCanonNatB_of hwγ
  have hc3 := core_isCanonNatB_of hwd
  have hn1 := core_notW (core_ltNatB_of hwn hw1)
  have hγ1 := core_notW (core_ltNatB_of hwγ hw1)
  have hd1 := core_notW (core_ltNatB_of hwd hwDim)
  have hd2 := core_notW (core_ltNatB_of hwd hwGamSq)
  exact core_andW (core_andW (core_andW (core_andW (core_andW (core_andW hc1 hc2) hc3) hn1) hγ1) hd1) hd2

/-- `yin16HammingRegimeCheckW` lies in clocked polynomial time on `BinaryMachine` (`InBM_P`). -/
theorem yin16HammingRegimeCheckW_inBM_P : InBM_P yin16HammingRegimeCheckW :=
  inBM_P_of_corePolyTimeFn
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr yin16HammingRegimeCheckW_bmPolyTimeFn)

/-- Soundness bridge: acceptance by the clocked `InBM_P` verifier `yin16HammingRegimeCheckW`
immediately discharges all metric and dimension hypotheses of `yin16_theorem_5_4_hamming_ann_lb`. -/
theorem yin16HammingRegimeCheckW_implies_thm54 {n γ d s w : Nat} {Rand : Type} [Fintype Rand]
    (hw : 1 ≤ w)
    (hchk : yin16HammingRegimeCheckW (bmTuple3 (encodeNatB n) (encodeNatB γ) (encodeNatB d)) = true) :
    let distH : (Fin d → Bool) → (Fin d → Bool) → ℝ :=
      fun u v => (PNP.KK16GapHammingPaleyZygmundCore.hammingDist u v : ℝ)
    let lam : ℝ := ((d : ℝ) / 2 - Real.sqrt (2 * (d : ℝ) * Real.log (2 * (n : ℝ)))) / (γ : ℝ)
    (d : ℝ) / (4 * (γ : ℝ)) ≤ lam ∧
      ∀ (L : PNP.Yin16RichnessAndClaim34Core.LasVegasCellProbeScheme
          (Fin d → Bool) (Fin n → (Fin d → Bool)) Bool Rand s w) (t : ℝ),
        L.SolvesPromise
          (PNP.Yin16CellProbeRichnessTheorem.annClose distH lam n)
          (PNP.Yin16CellProbeRichnessTheorem.annFar distH (γ : ℝ) lam n) →
        L.expProbes (PNP.Yin16FiniteMartonHarperCore.unifCubeProbDist d)
          (PNP.BassilySmithShuffleSeparationCore.prodSeqProbDist (Fin d → Bool) n
            (fun _ => PNP.Yin16FiniteMartonHarperCore.unifCubeProbDist d)) ≤ t →
        (1 / 655360 : ℝ) *
            ((d : ℝ) / ((γ : ℝ) ^ 2 * Real.logb 2 (max (2 : ℝ)
              ((s : ℝ) * (w : ℝ) * (γ : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ)))))) < t ∨
          (1 / 1048576 : ℝ) *
            (((n : ℝ) * (d : ℝ)) / ((γ : ℝ) ^ 2 * ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ))))) < t := by
  obtain ⟨hn, hγ, hd_len, hd_γ_nat⟩ := (yin16HammingRegimeCheckW_spec n γ d).mp hchk
  have hpow : n < 2 ^ (encodeNatB n).length := by
    have hlt := decodeNatB_lt_two_pow_local (encodeNatB n)
    rwa [decodeNatB_encodeNatB] at hlt
  have hd_e3 : 32 * Real.log (2 * (n : ℝ)) ≤ (d : ℝ) :=
    yin16_e3_dim_of_two_pow_bound hn hpow hd_len
  have hγ_real : (1 : ℝ) ≤ (γ : ℝ) := Nat.one_le_cast.mpr hγ
  have hd_γ : 1024 * (γ : ℝ) ^ 2 ≤ (d : ℝ) := by
    rw [sq]
    exact_mod_cast hd_γ_nat
  exact yin16_theorem_5_4_hamming_ann_lb hn hw hγ_real hd_e3 hd_γ

/-- Concrete positive and negative verification controls testing both `yin16Claim34ParamsCheckW`
and `yin16HammingRegimeCheckW` via their `spec` lemmas, `encodeNatB_length_le`, and `decide`. -/
theorem yin16_clocked_verifiers_decide_controls :
    yin16Claim34ParamsCheckW (bmTuple3 (encodeNatB 2) (encodeNatB 8) (encodeNatB 16)) = true ∧
      yin16Claim34ParamsCheckW (bmTuple3 (encodeNatB 2) (encodeNatB 7) (encodeNatB 16)) = false ∧
      yin16HammingRegimeCheckW (bmTuple3 (encodeNatB 8) (encodeNatB 1) (encodeNatB 1024)) = true ∧
      yin16HammingRegimeCheckW (bmTuple3 (encodeNatB 8) (encodeNatB 1) (encodeNatB 1023)) = false ∧
      (1 ≤ 8 ∧ 32 * (4 + 1) ≤ 1024 ∧ 1024 * 1 * 1 ≤ 1024 ∧ ¬ (1024 * 1 * 1 ≤ 1023)) := by
  rw [yin16Claim34ParamsCheckW_spec, Bool.eq_false_iff, ne_eq, yin16Claim34ParamsCheckW_spec,
    yin16HammingRegimeCheckW_spec, Bool.eq_false_iff, ne_eq, yin16HammingRegimeCheckW_spec]
  have hlen8 : (encodeNatB 8).length ≤ 8 := encodeNatB_length_le 8
  refine ⟨by decide, by decide, by omega, by omega, by decide⟩

/-! ## Section 3: Explicit `§§1–5.1` Scope Record & Cross-Repo Cell-Probe Bridges -/

/-- Explicit scope record witnessing complete formalization of Yin '16 Sections 1–5.1
(`Claim 3.3`, omitted `Claim 3.4`, `Proposition 3.2`, `Proposition 3.5`, `Lemma 3.1`,
repaired `Lemma 4.1`, `Proposition 5.1`, `Corollary 5.2`, `Theorem 1.2`, `Theorem 5.4`,
`Theorem 1.1`) while explicitly recording Section 5.2 (`ℓ_∞`) exclusion. -/
structure Yin16ScopeRecord : Prop where
  -- Core cell-sampling lemma (`Lemma 3.1`, `Prop 3.2`, `Claims 3.3–3.4`, `Prop 3.5`).
  section3_richness :
    (type_of% @claim34_cell_sampling_subset) ∧
    (type_of% @claim34_good_db_resolved) ∧
    (type_of% @proposition_3_2_same_cert_same_queries) ∧
    (type_of% @claim33_good_databases) ∧
    (type_of% @proposition_3_5_popular_cert) ∧
    (type_of% @yin16_lemma_3_1_richness) ∧
    (type_of% @yin16_lemma_3_1_richness_base2) ∧
    (type_of% @yin16_lemma_3_1_las_vegas)
  -- Repaired `Lemma 4.1` (`[YIN16-E2]` + `w ≪ log₂(s / Δ)` fix).
  section4_lemma41 :
    (type_of% @yin16_lemma_4_1_repaired) ∧
    (type_of% @yin16_lemma_4_1_total_conjunction)
  -- Section 5.1 Hamming Marton/Harper finite expansion & `[YIN16-E3]` repair (`0` `MeasureTheory`).
  section5_1_marton_and_hoeffding :
    (type_of% @hamming_ball_hoeffding_le) ∧
    (type_of% @hamming_weak_indep) ∧
    (type_of% @hamming_finite_marton_expanding)
  -- Section 5.1 & Section 1.1 static ANN lower bounds (`Prop 5.1`, `Cor 5.2`, `Thms 1.1–1.2, 5.4`).
  section5_1_ann_lower_bounds :
    (type_of% @yin16_proposition_5_1_ann_no_rect) ∧
    (type_of% @yin16_corollary_5_2_ann_lb) ∧
    (type_of% @yin16_corollary_5_2_las_vegas) ∧
    (type_of% @yin16_theorem_1_2_metric_ann_lb) ∧
    (type_of% @yin16_theorem_5_4_hamming_ann_lb) ∧
    (type_of% @yin16_theorem_1_1_hamming_ann_single_lb)
  -- Explicit scope boundary marker: Section 5.2 (`ℓ_∞`) is strictly excluded.
  section5_2_strictly_excluded : True

/-- Verified witness of `Yin16ScopeRecord` covering all results of Sections 1–5.1. -/
theorem yin16_scope_record : Yin16ScopeRecord where
  section3_richness :=
    ⟨@claim34_cell_sampling_subset, @claim34_good_db_resolved,
     @proposition_3_2_same_cert_same_queries, @claim33_good_databases,
     @proposition_3_5_popular_cert, @yin16_lemma_3_1_richness,
     @yin16_lemma_3_1_richness_base2, @yin16_lemma_3_1_las_vegas⟩
  section4_lemma41 :=
    ⟨@yin16_lemma_4_1_repaired, @yin16_lemma_4_1_total_conjunction⟩
  section5_1_marton_and_hoeffding :=
    ⟨@hamming_ball_hoeffding_le, @hamming_weak_indep, @hamming_finite_marton_expanding⟩
  section5_1_ann_lower_bounds :=
    ⟨@yin16_proposition_5_1_ann_no_rect, @yin16_corollary_5_2_ann_lb,
     @yin16_corollary_5_2_las_vegas, @yin16_theorem_1_2_metric_ann_lb,
     @yin16_theorem_5_4_hamming_ann_lb, @yin16_theorem_1_1_hamming_ann_single_lb⟩
  section5_2_strictly_excluded := trivial

/-- Cross-repo cell-probe, information-theoretic, and transportation bridges connecting Yin '16
adaptive richness (`§§1–5.1`) to `GM07`, `MNSW98`, `PT06`, non-adaptive `LPPPYZ24`,
`Dinur23` Hoeffding concentration, and `KK16` finite Marton transportation. -/
theorem yin16_cross_repo_cellprobe_and_marton_bridges :
    (type_of% @PNP.GM07SuccinctCellProbeCore.CellProbeTree.eval_eq_of_agrees_on_probed) ∧
    (type_of% @PNP.GM07SuccinctCellProbeCore.CellProbeTree.probedCells_eq_of_agrees_on_probed) ∧
    (type_of% @PNP.GM07SuccinctCellProbeCore.SysCellProbeTree.eval_toCellProbeTree) ∧
    Nonempty (type_of% @PNP.GM07SuccinctCellProbeCore.FullSystematicDS.toSystematicDS) ∧
    (type_of% @PNP.MNSW98AsymmetricCommCore.cellProbe_to_asymComm_det_eval) ∧
    (type_of% @PNP.MNSW98AsymmetricCommCore.mnsw_richness_lemma_one_sided) ∧
    (type_of% @PNP.PT06CellProbeDirectSumModelCore.PubCellProbeDS.mapInputs_eval) ∧
    Nonempty (type_of% @PNP.PT06CellProbeDirectSumModelCore.PubCellProbeDS.ofCellProbeDS) ∧
    (type_of% @PNP.PT06CellProbeDirectSumModelCore.pt06_lemma4_zero_probe_lb) ∧
    (type_of% @PNP.LPPPYZ24NonAdaptiveCellProbeLB.exists_resolved_cell_sample) ∧
    (type_of% @PNP.LPPPYZ24NonAdaptiveCellProbeLB.lpppyz24_theorem2_membership_lb) ∧
    (type_of% @PNP.Dinur23HellingerAndMissingElementCore.prop1_hoeffding_bool) ∧
    (type_of% @PNP.KK16FiniteMartonDiameterCore.marton_w1_unifCube) ∧
    (type_of% @PNP.KK16FiniteMartonDiameterCore.glueCouplings_spec) :=
  ⟨@PNP.GM07SuccinctCellProbeCore.CellProbeTree.eval_eq_of_agrees_on_probed,
   @PNP.GM07SuccinctCellProbeCore.CellProbeTree.probedCells_eq_of_agrees_on_probed,
   @PNP.GM07SuccinctCellProbeCore.SysCellProbeTree.eval_toCellProbeTree,
   ⟨@PNP.GM07SuccinctCellProbeCore.FullSystematicDS.toSystematicDS⟩,
   @PNP.MNSW98AsymmetricCommCore.cellProbe_to_asymComm_det_eval,
   @PNP.MNSW98AsymmetricCommCore.mnsw_richness_lemma_one_sided,
   @PNP.PT06CellProbeDirectSumModelCore.PubCellProbeDS.mapInputs_eval,
   ⟨@PNP.PT06CellProbeDirectSumModelCore.PubCellProbeDS.ofCellProbeDS⟩,
   @PNP.PT06CellProbeDirectSumModelCore.pt06_lemma4_zero_probe_lb,
   @PNP.LPPPYZ24NonAdaptiveCellProbeLB.exists_resolved_cell_sample,
   @PNP.LPPPYZ24NonAdaptiveCellProbeLB.lpppyz24_theorem2_membership_lb,
   @PNP.Dinur23HellingerAndMissingElementCore.prop1_hoeffding_bool,
   @PNP.KK16FiniteMartonDiameterCore.marton_w1_unifCube,
   @PNP.KK16FiniteMartonDiameterCore.glueCouplings_spec⟩

/-! ## Section 4: Master Peano-Free Atlas & Isolated Peano-Conditional Grand Capstone -/

/-- Core Yin '16 synthesis bundling the `§§1–5.1` scope record, `decide` and `[YIN16-E2, E3]`
refutation controls, clocked `Type 0` `BMPolyTimeFn` / `InBM_P` parameter verifiers,
`yin16HammingRegimeCheckW_implies_thm54`, and all cross-repo cell-probe / Marton bridges. -/
theorem yin16_richness_levels_atlas_core :
    Yin16ScopeRecord ∧
    (type_of% @yin16_claim34_binomial_decide_control) ∧
    (type_of% @yin16_e2_degenerate_sw_decide_control) ∧
    (type_of% @yin16_e3_dimension_controls_bundle) ∧
    BMPolyTimeFn (fun pkt => [yin16Claim34ParamsCheckW pkt]) ∧
    InBM_P yin16Claim34ParamsCheckW ∧
    (type_of% @yin16Claim34ParamsCheckW_spec) ∧
    BMPolyTimeFn (fun pkt => [yin16HammingRegimeCheckW pkt]) ∧
    InBM_P yin16HammingRegimeCheckW ∧
    (type_of% @yin16HammingRegimeCheckW_spec) ∧
    (type_of% @yin16HammingRegimeCheckW_implies_thm54) ∧
    (type_of% @yin16_clocked_verifiers_decide_controls) ∧
    (type_of% @yin16_cross_repo_cellprobe_and_marton_bridges) :=
  ⟨yin16_scope_record,
   yin16_claim34_binomial_decide_control,
   yin16_e2_degenerate_sw_decide_control,
   yin16_e3_dimension_controls_bundle,
   yin16Claim34ParamsCheckW_bmPolyTimeFn,
   yin16Claim34ParamsCheckW_inBM_P,
   yin16Claim34ParamsCheckW_spec,
   yin16HammingRegimeCheckW_bmPolyTimeFn,
   yin16HammingRegimeCheckW_inBM_P,
   yin16HammingRegimeCheckW_spec,
   @yin16HammingRegimeCheckW_implies_thm54,
   yin16_clocked_verifiers_decide_controls,
   yin16_cross_repo_cellprobe_and_marton_bridges⟩

/-- **Master Peano-Free Yin '16 Cell-Probe Richness Atlas (`yin16_peano_free_atlas`):**
combines `yin16_richness_levels_atlas_core` with
`PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence` with zero
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumptions. -/
theorem yin16_peano_free_atlas :
    (type_of% @yin16_richness_levels_atlas_core) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) :=
  ⟨yin16_richness_levels_atlas_core,
   PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs `yin16_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`P` versus `NP` and classical `PA`/`S¹₂` circuit-lower-bound provability completely neutral. -/
theorem yin16_peano_consistent_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @yin16_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨yin16_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.Yin16CellProbeLevelsAtlas
