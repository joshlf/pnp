/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NearMaxCircuitAndLinearBounds
import PNP.HardnessVsRandomnessNW
import PNP.BFNWSubexpDerandomizationCore
import PNP.BFNWPublishableProofsCollapse
import PNP.ClockedBFNWPublishableProofsRepairCore
import PNP.IW01UniformAvgCaseDerandCore
import PNP.IW01BPPNeqExpSubexpSimTheorem
import PNP.ClockedOS17AndCLORS23PseudodetRepairBase

/-!
# Clocked Repair of Uniform Subexponential Derandomization (`BFNW '93` & `IW '01`)

This module formalizes the unclocked collapse and `BinaryMachine`-clocked repair of uniform
infinitely-often subexponential derandomization in Babai–Fortnow–Nisan–Wigderson (*Comput.
Complex. '93*, `doi:10.1007/BF01275486`) and Impagliazzo–Wigderson (*JCSS '01*,
`doi:10.1006/jcss.2001.1780`), and upgrades the Stage 2c `BFNW` dichotomy in
`PNP.ClockedBFNWPublishableProofsRepairCore` to output genuinely clocked uniform generators:

1. **Legacy Refutations (`Section 1`):**
   - `refute_bfnw_and_iw01_unconditional_poly_sz`: for EVERY root `k ≥ 1` and EVERY polynomial
     size bound `sz M ≤ c₀ * (M + 1) ^ d₀`, an elementary pure-`ℚ` Chernoff/Markov union bound
     (`E[(2/3)^good * (4/3)^bad] ≤ (8/9)^N`, `(8/9)^6 < 1/2`) over all fixed-prefix
     `B2Circuit`s in `allFixedLenB2Circuits m S` proves BOTH
     `BFNWSubexpDerandomizationCore.IoSubexpDerandomizes k sz` AND
     `IW01UniformAvgCaseDerandCore.HeurIoSubexpDerandBPP k sz` unconditionally, with zero hardness
     hypotheses.
   - `refute_iw01_uniformSamplerFamily_dead_sizeBound`: proves that legacy
     `UniformSamplerFamily.sizeBound` imposes no constraint on `dist`, so even arbitrary
     uncomputable output distributions satisfy `IsPolySamplable` at `coins = 0, sizeBound = 0`.
2. **Clocked `Type 0` Carriers, Blindness, & Anti-Collapse (`Section 2`):**
   - Defines `ClockedUniformSubexpGen`, `ClockedIoSubexpDerandomizes`,
     `ClockedHeurIoSubexpDerandBPP`, `ClockedHeurIoSubexpOverSamplers`, and
     `ClockedUniformSamplerFamily` (`B2Circuit`-implemented samplers with
     `(sampler n).totalSize ≤ sizeBound n` and polynomial `coins` / `sizeBound`).
   - Proves `T = 0` packet-guard blindness (`clocked_subexpGen_t0_blind`), uniqueness per
     `BinaryMachine.Program`, Cantor diagonalization against countable generators, and concrete
     inhabitedness.
3. **Physical BFNW Compiler & Re-Anchored Theorems + Stage 2c Upgrade (`Section 3`):**
   - Compiles `bfnwGen` onto a single physical `BinaryMachine.Program` via `bfnwExpClockR` and
     Horner evaluation `bfnwEvalAt` (`composeSProgBM`) running in time
     `timeCoeff * 2 ^ (timeC * (q ^ 2 + 1))`.
   - Proves re-anchored `clocked_bfnw_io_subexp_derandomization`,
     `clocked_ioSubexp_implies_heurIoSubexp`, `clocked_ioSubexp_implies_heurIoSubexp_samplers`,
     `clocked_iw01_bpp_neq_exp_implies_avg_subexp_derand`, AND
     **`stage2fB_upgrades_stage2c_bfnw_dichotomy`** (plus `_all_roots` and contrapositive).
-/

set_option autoImplicit false

namespace PNP.ClockedIW01BFNWUniformSubexpRepairCore

open scoped BigOperators
open PNP.OracleCircuit (Word)
open PNP.HeytingRefutationLattice
  (pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord fstWord_length_le
   sndWord_length_le)
open PNP.HeytingFPBinaryBridge
  (evalTransducer evalTransducer_spec haltWordOutput isHaltConfig BMTransducerWitness BMPolyTimeFn
   CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn core_id core_const core_comp core_pair core_fst
   core_snd core_append core_evalBMCodeBounded evalBMCodeBounded evalBMCodeBounded_eq encBMProg
   SProg SState SRuns compileSProg compileRProg compileRProg_runs RProg RState RRun initSState
   initRState rtotalLen supd totalLen_supd)
open PNP.CuttingPlanesWordArith
  (core_fst_of core_snd_of core_tailW_of core_consBit_of core_headBool_of core_revW_of)
open PNP.BFTNonrelativizingMAExpCore (setR6 rtotalLen_setR6 makePairR makePairR_run)
open PNP.ImpagliazzoFiveWorldsCore (core_boundedIndexFold)
open PNP.HiraharaBerlekampWelchCore
  (uDivMod uDivMod_eq core_uDivMod uAddMod zmod_uAddMod_eq core_uAddMod uMulMod zmod_uMulMod_eq
   core_uMulMod)
open PNP.NearMaxCircuitAndLinearBounds
  (B2Circuit allFixedLenB2Circuits allFixedLenB2Circuits_length B2Circuit.padGates
   B2Circuit.padGates_eval B2Circuit.padGates_mem_all)
open PNP.HardnessVsRandomnessNW
  (finsetElems mem_finsetElems finsetElems_nodup restrictBit nwGen allFinVecs allFinVecs_length
   allFinVecs_nodup mem_allFinVecs evalB2Fin fixPrefixB2Circuit fixPrefixB2Circuit_spec
   polyCoeffsOfNat evalZModPoly pairToFinSq polyNWDesign
   IsNWDesign IsAvgCaseHardB2 nw_hardness_derandomizes_circuit_bpp
   IsPromiseBPPCircuit derandBPP acceptCount genAcceptCount appendFinVec finVecToWord
   finsetOfNodupList mem_finsetOfNodupList card_finsetOfNodupList)
open PNP.OS17PseudodeterministicModelCore
  (vecToList vecToList_length finPowToVec vecToFinPow finPowToVec_vecToFinPow
   vecToFinPow_finPowToVec)
open PNP.OS17PSPACEWinWinAndNWGeneratorCore (finVecToWord_eq_vecToList)
open PNP.ClockedOS17AndCLORS23PseudodetRepairBase
  (evalTransducer_mono_fuel evalTransducer_unique composeSProgBM evalTransducer_composeSProgBM
   core_ite_bool repeatBlockW repeatBlockW_replicate core_repeatBlockW splitChunkW splitChunkW_eq
   core_splitChunkW evalBMCodeBounded_d0_eq ClockedExpFamily)
open PNP.BFNWSubexpDerandomizationCore
open PNP.BFNWPublishableProofsCollapse (BFNWAmplifier SizeAE)
open PNP.ClockedBFNWPublishableProofsRepairCore
  (ClockedInCircuitMA ClockedHasExpCompleteChecker clocked_complete_in_ppoly_implies_class_in_ma)
open PNP.IW01UniformAvgCaseDerandCore
open PNP.IW01BPPNeqExpSubexpSimTheorem

/-- Binary word type (`List Bool`), aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Pure-`ℚ` Chernoff Refutation of Legacy `BFNW` & `IW '01` Predicates -/

section LegacyRefutations

private theorem sq_le_two_pow : ∀ r : Nat, 5 ≤ r → r ^ 2 ≤ 2 ^ r
  | 0, h => absurd h (by omega)
  | r + 1, h => by
      by_cases h4 : r = 4
      · subst h4; decide
      · have hr : 5 ≤ r := by omega
        have ih := sq_le_two_pow r hr
        calc (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
          _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ r * 2 := Nat.mul_comm _ _
          _ = 2 ^ (r + 1) := (Nat.pow_succ 2 r).symm

private theorem exists_pow_two_bound (q₀ A D : Nat) :
    ∃ q : Nat, q₀ ≤ q ∧ 1 ≤ q ∧ A * (q + 1) ^ D ≤ 2 ^ q := by
  let r := 2 * (A + D + 2 + D) + q₀ + 5
  let q := 2 ^ r
  have hr5 : 5 ≤ r := by omega
  have hq0 : q₀ ≤ q := le_trans (by omega : q₀ ≤ r) (Nat.lt_two_pow_self (n := r)).le
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  have hA : A ≤ 2 ^ A := (Nat.lt_two_pow_self (n := A)).le
  have hqp1 : q + 1 ≤ 2 ^ (r + 1) := by
    rw [pow_succ']
    dsimp only [q]
    have := Nat.one_le_two_pow (n := r)
    omega
  have hpowD : (q + 1) ^ D ≤ 2 ^ ((r + 1) * D) := by
    calc (q + 1) ^ D ≤ (2 ^ (r + 1)) ^ D := Nat.pow_le_pow_left hqp1 D
      _ = 2 ^ ((r + 1) * D) := by rw [← Nat.pow_mul]
  have hmul : A * (q + 1) ^ D ≤ 2 ^ (A + (r + 1) * D) := by
    rw [pow_add]
    exact Nat.mul_le_mul hA hpowD
  have hexp : A + (r + 1) * D ≤ q := by
    have hmul_r : (D + 2) * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
    have hmul_D : (r + 1) * D = D * r + D := by ring
    have hlin : A + (D * r + D) ≤ (D + 2) * r := by
      have : A + D ≤ 2 * r := by omega
      nlinarith
    calc A + (r + 1) * D = A + (D * r + D) := by ring
      _ ≤ (D + 2) * r := hlin
      _ ≤ r * r := hmul_r
      _ = r ^ 2 := (sq r).symm
      _ ≤ 2 ^ r := sq_le_two_pow r hr5
  exact ⟨q, hq0, hq1, le_trans hmul (Nat.pow_le_pow_right (by decide) hexp)⟩

private def finConsEquiv (n : Nat) (α : Type) : α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv _ := Prod.ext rfl (funext fun _ => rfl)
  right_inv _ := funext fun i => Fin.cases rfl (fun _ => rfl) i

private theorem sum_fin_pi_prod {α : Type} [Fintype α] [DecidableEq α] (w : α → ℚ) :
    ∀ n : Nat, (∑ f : Fin n → α, ∏ i : Fin n, w (f i)) = (∑ a : α, w a) ^ n
  | 0 => by
      have huniq : ∀ f : Fin 0 → α, f = Fin.elim0 := fun f => funext fun i => Fin.elim0 i
      rw [pow_zero, Fintype.sum_eq_single Fin.elim0 (fun f hf => absurd (huniq f) hf)]
      simp
  | n + 1 => by
      have ih := sum_fin_pi_prod w n
      rw [pow_succ', ← ih]
      rw [← Equiv.sum_comp (finConsEquiv n α)]
      have hterm : ∀ p : α × (Fin n → α),
          (∏ i : Fin (n + 1), w (finConsEquiv n α p i)) = w p.1 * ∏ i : Fin n, w (p.2 i) := by
        intro p
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hterm, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem allFinVecs_filter_length_eq_card (d : Nat) (P : (Fin d → Bool) → Bool) :
    ((allFinVecs d).filter P).length =
      (Finset.univ.filter (fun x : Fin d → Bool => P x = true)).card := by
  have hnd := (allFinVecs_nodup d).filter P
  have heq : finsetOfNodupList ((allFinVecs d).filter P) hnd =
      Finset.univ.filter (fun x : Fin d → Bool => P x = true) := by
    ext x
    simp [mem_finsetOfNodupList, List.mem_filter, mem_allFinVecs]
  exact (card_finsetOfNodupList (h := hnd)).symm.trans (congrArg Finset.card heq)

private theorem finVec_card (m : Nat) : Fintype.card (Fin m → Bool) = 2 ^ m := by
  simp [Fintype.card_bool, Fintype.card_fin]

private theorem prod_weights_eq {α : Type} {N : Nat} (P : α → Bool) (G : Fin N → α) :
    (∏ i : Fin N, if P (G i) then (2 / 3 : ℚ) else (4 / 3 : ℚ)) =
      (2 / 3 : ℚ) ^ (Finset.univ.filter (fun i : Fin N => P (G i) = true)).card *
      (4 / 3 : ℚ) ^ (Finset.univ.filter (fun i : Fin N => !(P (G i)) = true)).card := by
  let S := Finset.univ.filter (fun i : Fin N => P (G i) = true)
  have hprod : (∏ i : Fin N, if P (G i) then (2 / 3 : ℚ) else (4 / 3 : ℚ)) =
      ∏ i : Fin N, if i ∈ S then (2 / 3 : ℚ) else (4 / 3 : ℚ) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [S]
  have hs1 : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by ext i; simp [S]
  have hs2 : Finset.univ.filter (fun i : Fin N => i ∉ S) =
      Finset.univ.filter (fun i : Fin N => !(P (G i)) = true) := by
    ext i; cases P (G i) <;> simp [S]
  rw [hprod, Finset.prod_ite, hs1, hs2, Finset.prod_const, Finset.prod_const]

private theorem chernoff_single_test_fail_le {m half : Nat}
    (P : (Fin m → Bool) → Bool) (hP : 2 * 2 ^ m ≤ 3 * acceptCount m P) :
    let N := 2 * half
    let failSet : Finset (Fin N → (Fin m → Bool)) :=
      Finset.univ.filter (fun G => 2 * (Finset.univ.filter (fun i : Fin N => P (G i) = true)).card ≤ N)
    (failSet.card : ℚ) ≤ (8 / 9 : ℚ) ^ half * (2 ^ m : ℚ) ^ N := by
  intro N failSet
  let w : (Fin m → Bool) → ℚ := fun y => if P y then (2 / 3 : ℚ) else (4 / 3 : ℚ)
  have hw_nonneg : ∀ y, 0 ≤ w y := fun y => by dsimp [w]; split_ifs <;> norm_num
  have hsingle : (∑ y : Fin m → Bool, w y) ≤ (8 / 9 : ℚ) * (2 ^ m : ℚ) := by
    let S := Finset.univ.filter (fun y : Fin m → Bool => P y = true)
    let Sc := Finset.univ.filter (fun y : Fin m → Bool => !(P y) = true)
    have hsplit : (∑ y : Fin m → Bool, w y) =
        (S.card : ℚ) * (2 / 3 : ℚ) + (Sc.card : ℚ) * (4 / 3 : ℚ) := by
      have hs : (∑ y : Fin m → Bool, w y) =
          ∑ y : Fin m → Bool, if y ∈ S then (2 / 3 : ℚ) else (4 / 3 : ℚ) := by
        refine Finset.sum_congr rfl fun y _ => ?_; simp [w, S]
      have hs1 : Finset.univ.filter (fun y : Fin m → Bool => y ∈ S) = S := by ext y; simp [S]
      have hs2 : Finset.univ.filter (fun y : Fin m → Bool => y ∉ S) = Sc := by
        ext y; cases P y <;> simp [S, Sc]
      rw [hs, Finset.sum_ite, hs1, hs2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hpart : S.card + Sc.card = 2 ^ m := by
      have hdisj : Disjoint S Sc := Finset.disjoint_left.mpr fun y hy1 hy2 => by
        simp [S, Sc] at hy1 hy2; rw [hy1] at hy2; exact absurd hy2 (by decide)
      have hunion : S ∪ Sc = Finset.univ := by
        ext y; cases P y <;> simp [S, Sc]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, finVec_card]
    have hS_acc : S.card = acceptCount m P := by
      dsimp only [acceptCount]
      rw [allFinVecs_filter_length_eq_card]
    have hP_q : (2 : ℚ) * (2 ^ m : ℚ) ≤ 3 * (S.card : ℚ) := by exact_mod_cast (hS_acc ▸ hP)
    have hpart_q : (S.card : ℚ) + (Sc.card : ℚ) = (2 ^ m : ℚ) := by exact_mod_cast hpart
    linarith
  have hsum_nonneg : 0 ≤ ∑ y : Fin m → Bool, w y := Finset.sum_nonneg fun y _ => hw_nonneg y
  have hpowN : (∑ G : Fin N → (Fin m → Bool), ∏ i : Fin N, w (G i)) ≤ (8 / 9 : ℚ) ^ N * (2 ^ m : ℚ) ^ N := by
    rw [sum_fin_pi_prod w N]
    calc (∑ y : Fin m → Bool, w y) ^ N ≤ ((8 / 9 : ℚ) * (2 ^ m : ℚ)) ^ N :=
          pow_le_pow_left₀ hsum_nonneg hsingle N
      _ = (8 / 9 : ℚ) ^ N * (2 ^ m : ℚ) ^ N := mul_pow _ _ N
  have hlower : ∀ G ∈ failSet, (8 / 9 : ℚ) ^ half ≤ ∏ i : Fin N, w (G i) := by
    intro G hG
    have hle : 2 * (Finset.univ.filter (fun i : Fin N => P (G i) = true)).card ≤ 2 * half :=
      (Finset.mem_filter.mp hG).2
    let g := (Finset.univ.filter (fun i : Fin N => P (G i) = true)).card
    let b := (Finset.univ.filter (fun i : Fin N => !(P (G i)) = true)).card
    have hg_half : g ≤ half := by omega
    have hgb : g + b = N := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin N => P (G i) = true)
          (Finset.univ.filter fun i : Fin N => !(P (G i)) = true) :=
        Finset.disjoint_left.mpr fun i h1 h2 => by simp at h1 h2; rw [h1] at h2; simp at h2
      have hu : Finset.univ.filter (fun i : Fin N => P (G i) = true) ∪
          Finset.univ.filter (fun i : Fin N => !(P (G i)) = true) = Finset.univ := by
        ext i; cases P (G i) <;> simp
      dsimp only [g, b]
      rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]
    have hg_le_b : g ≤ b := by omega
    have hprod_eq : (∏ i : Fin N, w (G i)) = (2 / 3 : ℚ) ^ g * (4 / 3 : ℚ) ^ b := prod_weights_eq P G
    have hsplit : (2 / 3 : ℚ) ^ g * (4 / 3 : ℚ) ^ b =
        (8 / 9 : ℚ) ^ g * (4 / 3 : ℚ) ^ (b - g) := by
      have hb_eq : b = g + (b - g) := (Nat.add_sub_of_le hg_le_b).symm
      conv_lhs => rw [hb_eq, pow_add]
      rw [← mul_assoc, ← mul_pow]
      norm_num
    have h1 : (8 / 9 : ℚ) ^ half ≤ (8 / 9 : ℚ) ^ g :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hg_half
    have h2 : (1 : ℚ) ≤ (4 / 3 : ℚ) ^ (b - g) := one_le_pow₀ (by norm_num)
    rw [hprod_eq, hsplit]
    calc (8 / 9 : ℚ) ^ half = (8 / 9 : ℚ) ^ half * 1 := (mul_one _).symm
      _ ≤ (8 / 9 : ℚ) ^ g * (4 / 3 : ℚ) ^ (b - g) :=
          mul_le_mul h1 h2 (by norm_num) (pow_nonneg (by norm_num) _)
  have hsum_lb : (failSet.card : ℚ) * (8 / 9 : ℚ) ^ half ≤
      ∑ G : Fin N → (Fin m → Bool), ∏ i : Fin N, w (G i) := by
    calc (failSet.card : ℚ) * (8 / 9 : ℚ) ^ half = ∑ _G ∈ failSet, (8 / 9 : ℚ) ^ half := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ G ∈ failSet, ∏ i : Fin N, w (G i) := Finset.sum_le_sum hlower
      _ ≤ ∑ G : Fin N → (Fin m → Bool), ∏ i : Fin N, w (G i) :=
          Finset.sum_le_univ_sum_of_nonneg fun G => Finset.prod_nonneg fun i _ => hw_nonneg (G i)
  have hN_split : (8 / 9 : ℚ) ^ N = (8 / 9 : ℚ) ^ half * (8 / 9 : ℚ) ^ half := by
    dsimp only [N]; rw [Nat.two_mul, pow_add]
  have hpos : (0 : ℚ) < (8 / 9 : ℚ) ^ half := by positivity
  have hfinal : (failSet.card : ℚ) * (8 / 9 : ℚ) ^ half ≤
      ((8 / 9 : ℚ) ^ half * (2 ^ m : ℚ) ^ N) * (8 / 9 : ℚ) ^ half := by
    calc (failSet.card : ℚ) * (8 / 9 : ℚ) ^ half
        ≤ ∑ G : Fin N → (Fin m → Bool), ∏ i : Fin N, w (G i) := hsum_lb
      _ ≤ (8 / 9 : ℚ) ^ N * (2 ^ m : ℚ) ^ N := hpowN
      _ = ((8 / 9 : ℚ) ^ half * (2 ^ m : ℚ) ^ N) * (8 / 9 : ℚ) ^ half := by
          rw [hN_split]; ring
  exact le_of_mul_le_mul_right hfinal hpos

private theorem union_bound_exists_good_gen {N m : Nat}
    (tests : List ((Fin m → Bool) → Bool))
    (fail : ((Fin m → Bool) → Bool) → Finset (Fin N → (Fin m → Bool)))
    (hcard : ∀ P ∈ tests, ((fail P).card : ℚ) ≤ (Fintype.card (Fin N → (Fin m → Bool)) : ℚ) *
      (8 / 9 : ℚ) ^ (N / 2))
    (hlt1 : (tests.length : ℚ) * (8 / 9 : ℚ) ^ (N / 2) < 1) :
    ∃ G : Fin N → (Fin m → Bool), ∀ P ∈ tests, G ∉ fail P := by
  let badUnion := Finset.univ.filter (fun G : Fin N → (Fin m → Bool) => ∃ P ∈ tests, G ∈ fail P)
  have hsub_le : ∀ (ts : List ((Fin m → Bool) → Bool)),
      (∀ P ∈ ts, ((fail P).card : ℚ) ≤
        (Fintype.card (Fin N → (Fin m → Bool)) : ℚ) * (8 / 9 : ℚ) ^ (N / 2)) →
      ((Finset.univ.filter (fun G => ∃ P ∈ ts, G ∈ fail P)).card : ℚ) ≤
        (ts.length : ℚ) * (Fintype.card (Fin N → (Fin m → Bool)) : ℚ) * (8 / 9 : ℚ) ^ (N / 2) := by
    intro ts
    induction ts with
    | nil => intro _; simp
    | cons P ts ih =>
        intro hts
        have hP := hts P List.mem_cons_self
        have hts' := ih fun Q hQ => hts Q (List.mem_cons_of_mem P hQ)
        have hsub : Finset.univ.filter (fun G => ∃ Q ∈ P :: ts, G ∈ fail Q) ⊆
            fail P ∪ Finset.univ.filter (fun G => ∃ Q ∈ ts, G ∈ fail Q) := by
          intro G hG
          obtain ⟨Q, hQ, hGF⟩ := (Finset.mem_filter.mp hG).2
          rcases List.mem_cons.mp hQ with rfl | hQt
          · exact Finset.mem_union_left _ hGF
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ G, Q, hQt, hGF⟩)
        have hcle : (Finset.univ.filter (fun G => ∃ Q ∈ P :: ts, G ∈ fail Q)).card ≤
            (fail P).card + (Finset.univ.filter (fun G => ∃ Q ∈ ts, G ∈ fail Q)).card :=
          le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hcle_q : ((Finset.univ.filter (fun G => ∃ Q ∈ P :: ts, G ∈ fail Q)).card : ℚ) ≤
            ((fail P).card : ℚ) + ((Finset.univ.filter (fun G => ∃ Q ∈ ts, G ∈ fail Q)).card : ℚ) := by
          exact_mod_cast hcle
        rw [List.length_cons, Nat.cast_succ]
        nlinarith
  have hub := hsub_le tests hcard
  have htot_pos : (0 : ℚ) < (Fintype.card (Fin N → (Fin m → Bool)) : ℚ) := by
    rw [Fintype.card_fun, finVec_card, Fintype.card_fin]
    positivity
  have hlt_univ : (badUnion.card : ℚ) < (Fintype.card (Fin N → (Fin m → Bool)) : ℚ) := by
    calc (badUnion.card : ℚ) ≤
          (tests.length : ℚ) * (Fintype.card (Fin N → (Fin m → Bool)) : ℚ) * (8 / 9 : ℚ) ^ (N / 2) := hub
      _ = (tests.length : ℚ) * (8 / 9 : ℚ) ^ (N / 2) * (Fintype.card (Fin N → (Fin m → Bool)) : ℚ) := by
          ring
      _ < 1 * (Fintype.card (Fin N → (Fin m → Bool)) : ℚ) := mul_lt_mul_of_pos_right hlt1 htot_pos
      _ = (Fintype.card (Fin N → (Fin m → Bool)) : ℚ) := one_mul _
  have hlt_nat : badUnion.card < Finset.univ.card (α := Fin N → (Fin m → Bool)) := by
    rw [Finset.card_univ]
    exact_mod_cast hlt_univ
  have hne : (Finset.univ \ badUnion).Nonempty := by
    rw [← Finset.card_pos]
    have hsub : badUnion ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨G, hG⟩ := hne
  refine ⟨G, fun P hP hfail => ?_⟩
  exact (Finset.mem_sdiff.mp hG).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ G, P, hP, hfail⟩)

private theorem exists_good_gen_for_circuits (k c₀ d₀ q₀ : Nat) (hk : 1 ≤ k) (sz : Nat → Nat)
    (hsz : ∀ M, sz M ≤ c₀ * (M + 1) ^ d₀) :
    ∃ q : Nat, q₀ ≤ q ∧ 1 ≤ q ∧ (q ^ 2) ^ k = q ^ (2 * k) ∧
      ∀ m : Nat, 1 ≤ m → m ≤ q ^ (2 * k) →
        ∃ G : (Fin (q ^ 2) → Bool) → (Fin m → Bool),
          ∀ (n : Nat) (C : B2Circuit) (prom : (Fin n → Bool) → Prop) (L : (Fin n → Bool) → Bool),
            C.size ≤ sz (q ^ (2 * k)) → IsPromiseBPPCircuit n m C prom L →
              ∀ x, prom x → derandBPP n (q ^ 2) m G C x = L x := by
  obtain ⟨q, hq₀, hq1, hq_exp⟩ :=
    exists_pow_two_bound q₀ (60 * (c₀ + 3) ^ 2) (4 * k * (d₀ + 1))
  refine ⟨q, hq₀, hq1, bfnw_seed_pow q k, fun m hm1 hm => ?_⟩
  let S := sz (q ^ (2 * k))
  let B := m + S + 2
  let E := B + 2 + (2 * B + 4) * B
  let circuits := allFixedLenB2Circuits m S
  let allTests : List ((Fin m → Bool) → Bool) :=
    circuits.flatMap fun T => [evalB2Fin T, fun r => !(evalB2Fin T r)]
  let goodTests : List ((Fin m → Bool) → Bool) :=
    allTests.filter fun P => decide (2 * 2 ^ m ≤ 3 * acceptCount m P)
  have hS_le : S ≤ c₀ * (q ^ (2 * k) + 1) ^ d₀ := hsz _
  have hq2_ge1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq1
  let half := 2 ^ (q ^ 2 - 1)
  have hN_eq : 2 ^ (q ^ 2) = 2 * half := by
    have hsplit : q ^ 2 = (q ^ 2 - 1) + 1 := (Nat.sub_add_cancel hq2_ge1).symm
    conv_lhs => rw [hsplit, pow_succ']
  have hhalf_eq : 2 ^ (q ^ 2) / 2 = half := by rw [hN_eq]; omega
  have hE_lt : goodTests.length < 2 ^ E := by
    have hfilt_le : goodTests.length ≤ allTests.length := List.length_filter_le _ _
    have hall_eq : allTests.length = 2 * circuits.length := by
      dsimp only [allTests]
      clear * -
      induction circuits with
      | nil => simp
      | cons T ts ih => simp [List.flatMap_cons, ih]; omega
    have hcirc_eq : circuits.length = (2 + 2 * (m + S)) * (16 * (m + S) * (m + S)) ^ S :=
      allFixedLenB2Circuits_length m S
    have hB_lt : B < 2 ^ B := Nat.lt_two_pow_self
    have h1 : 2 * (2 + 2 * (m + S)) < 2 ^ (B + 2) := by
      have : 2 * (2 + 2 * (m + S)) ≤ 4 * B := by dsimp [B]; omega
      rw [pow_add, show 2 ^ 2 = 4 by rfl, Nat.mul_comm (2 ^ B) 4]
      exact lt_of_le_of_lt this (Nat.mul_lt_mul_of_pos_left hB_lt (by decide))
    have h2 : (16 * (m + S) * (m + S)) ^ S ≤ (2 ^ (2 * B + 4)) ^ B := by
      have hbase : 16 * (m + S) * (m + S) ≤ 2 ^ (2 * B + 4) := by
        have hmS : m + S ≤ B := by dsimp [B]; omega
        have hsq : (m + S) * (m + S) ≤ 2 ^ B * 2 ^ B :=
          Nat.mul_le_mul (le_trans hmS hB_lt.le) (le_trans hmS hB_lt.le)
        rw [← pow_add, show B + B = 2 * B by omega] at hsq
        rw [pow_add, show 2 ^ 4 = 16 by rfl, Nat.mul_comm _ 16, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 16 hsq
      have hpowS := Nat.pow_le_pow_left hbase S
      exact le_trans hpowS (Nat.pow_le_pow_right (Nat.one_le_two_pow) (by dsimp [B]; omega))
    rw [← Nat.pow_mul] at h2
    have hpos : 0 < (16 * (m + S) * (m + S)) ^ S := Nat.pow_pos (by positivity)
    calc goodTests.length ≤ allTests.length := hfilt_le
      _ = 2 * circuits.length := hall_eq
      _ = 2 * (2 + 2 * (m + S)) * (16 * (m + S) * (m + S)) ^ S := by rw [hcirc_eq]; ring
      _ < 2 ^ (B + 2) * 2 ^ ((2 * B + 4) * B) :=
          Nat.mul_lt_mul_of_lt_of_le' h1 h2 hpos
      _ = 2 ^ E := by rw [← pow_add]
  have h12E : 12 * E ≤ 2 ^ (q ^ 2) := by
    have h2k_ge1 : 1 ≤ 2 * k := by omega
    have hqpow1 : q ^ (2 * k) + 1 ≤ (q + 1) ^ (2 * k) := by
      have hsub_gen : ∀ d : Nat, 1 ≤ d → 1 + q ^ d ≤ (q + 1) ^ d := by
        intro d hd
        induction d, hd using Nat.le_induction with
        | base => simp only [pow_one]; omega
        | succ d _ ih =>
            have h1 : 1 ≤ q + 1 := Nat.succ_pos q
            have hmul := Nat.mul_le_mul_right (q + 1) ih
            rw [pow_succ (q + 1) d, pow_succ q d]
            have hstep : 1 + q ^ d * q ≤ (1 + q ^ d) * (q + 1) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
              omega
            exact le_trans hstep hmul
      have hsub := hsub_gen (2 * k) h2k_ge1
      omega
    have hB_bound : B ≤ (c₀ + 3) * (q + 1) ^ (2 * k * (d₀ + 1)) := by
      have hqp_pos : 1 ≤ q + 1 := Nat.succ_pos q
      have hm_le : m ≤ (q + 1) ^ (2 * k * (d₀ + 1)) := by
        refine le_trans hm (le_trans (Nat.pow_le_pow_left (Nat.le_succ q) (2 * k)) ?_)
        exact Nat.pow_le_pow_right hqp_pos (Nat.le_mul_of_pos_right _ (Nat.succ_pos d₀))
      have hd0_le : (q ^ (2 * k) + 1) ^ d₀ ≤ (q + 1) ^ (2 * k * (d₀ + 1)) := by
        calc (q ^ (2 * k) + 1) ^ d₀ ≤ ((q + 1) ^ (2 * k)) ^ d₀ := Nat.pow_le_pow_left hqpow1 d₀
          _ = (q + 1) ^ (2 * k * d₀) := by rw [← Nat.pow_mul]
          _ ≤ (q + 1) ^ (2 * k * (d₀ + 1)) :=
              Nat.pow_le_pow_right hqp_pos (Nat.mul_le_mul_left (2 * k) (Nat.le_succ d₀))
      have hS_bd : S ≤ c₀ * (q + 1) ^ (2 * k * (d₀ + 1)) :=
        le_trans hS_le (Nat.mul_le_mul_left c₀ hd0_le)
      have h2_le : 2 ≤ 2 * (q + 1) ^ (2 * k * (d₀ + 1)) :=
        Nat.le_mul_of_pos_right 2 (Nat.one_le_pow _ _ hqp_pos)
      dsimp only [B]
      nlinarith
    have hB_ge2 : 2 ≤ B := by dsimp [B]; omega
    have hE_le : E ≤ 5 * B ^ 2 := by
      have : 5 * B + 2 ≤ 3 * B ^ 2 := by nlinarith
      dsimp only [E]; nlinarith
    have hB2_le : B ^ 2 ≤ (c₀ + 3) ^ 2 * (q + 1) ^ (4 * k * (d₀ + 1)) := by
      have hsq := Nat.pow_le_pow_left hB_bound 2
      rw [Nat.mul_pow, ← Nat.pow_mul,
        show 2 * k * (d₀ + 1) * 2 = 4 * k * (d₀ + 1) by ring] at hsq
      exact hsq
    have h12_q : 12 * E ≤ 2 ^ q := by
      calc 12 * E ≤ 60 * B ^ 2 := by omega
        _ ≤ 60 * ((c₀ + 3) ^ 2 * (q + 1) ^ (4 * k * (d₀ + 1))) := Nat.mul_le_mul_left 60 hB2_le
        _ = 60 * (c₀ + 3) ^ 2 * (q + 1) ^ (4 * k * (d₀ + 1)) := by ring
        _ ≤ 2 ^ q := hq_exp
    have hq_sq : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
    exact le_trans h12_q (Nat.pow_le_pow_right (by decide) hq_sq)
  have h6E : 6 * E ≤ half := by omega
  have h89_pow6 : 2 * (8 / 9 : ℚ) ^ 6 ≤ 1 := by norm_num
  have hlt1 : (goodTests.length : ℚ) * (8 / 9 : ℚ) ^ (2 ^ (q ^ 2) / 2) < 1 := by
    rw [hhalf_eq]
    have hlt_q : (goodTests.length : ℚ) < (2 : ℚ) ^ E := by exact_mod_cast hE_lt
    have hpow_89 : (8 / 9 : ℚ) ^ half ≤ (8 / 9 : ℚ) ^ (6 * E) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h6E
    have hprod_le : (2 : ℚ) ^ E * (8 / 9 : ℚ) ^ (6 * E) ≤ 1 := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_one₀ (by norm_num) h89_pow6
    have hpos_half : (0 : ℚ) < (8 / 9 : ℚ) ^ half := by positivity
    calc (goodTests.length : ℚ) * (8 / 9 : ℚ) ^ half
        < (2 : ℚ) ^ E * (8 / 9 : ℚ) ^ half := mul_lt_mul_of_pos_right hlt_q hpos_half
      _ ≤ (2 : ℚ) ^ E * (8 / 9 : ℚ) ^ (6 * E) :=
          mul_le_mul_of_nonneg_left hpow_89 (by positivity)
      _ ≤ 1 := hprod_le
  let failFin : ((Fin m → Bool) → Bool) → Finset (Fin (2 ^ (q ^ 2)) → (Fin m → Bool)) :=
    fun P => Finset.univ.filter fun G =>
      2 * (Finset.univ.filter fun i : Fin (2 ^ (q ^ 2)) => P (G i) = true).card ≤ 2 ^ (q ^ 2)
  have hcard_fail : ∀ P ∈ goodTests,
      ((failFin P).card : ℚ) ≤
        (Fintype.card (Fin (2 ^ (q ^ 2)) → (Fin m → Bool)) : ℚ) * (8 / 9 : ℚ) ^ (2 ^ (q ^ 2) / 2) := by
    intro P hP
    have hacc : 2 * 2 ^ m ≤ 3 * acceptCount m P := by
      simpa [goodTests] using (List.mem_filter.mp hP).2
    have hch := chernoff_single_test_fail_le (half := half) P hacc
    rw [← hN_eq] at hch
    have hcard_eq : (Fintype.card (Fin (2 ^ (q ^ 2)) → (Fin m → Bool)) : ℚ) =
        (2 ^ m : ℚ) ^ (2 ^ (q ^ 2)) := by
      rw [Fintype.card_fun, finVec_card, Fintype.card_fin]
      push_cast; rfl
    rw [hhalf_eq, hcard_eq, mul_comm]
    exact hch
  obtain ⟨G0, hG0⟩ := union_bound_exists_good_gen goodTests failFin hcard_fail hlt1
  let G : (Fin (q ^ 2) → Bool) → (Fin m → Bool) := fun s => G0 (vecToFinPow s)
  refine ⟨G, fun n C prom L hCsz hBPP x hx => ?_⟩
  obtain ⟨hCwf, hCvc, hgap⟩ := hBPP
  obtain ⟨hCx_wf, hCx_vc, hCx_sz, hCx_ev⟩ := fixPrefixB2Circuit_spec hCwf hCvc x
  let Cp := (fixPrefixB2Circuit n m C x).padGates S
  have hCp_mem : Cp ∈ circuits :=
    B2Circuit.padGates_mem_all hCx_wf hm1 hCx_vc (le_trans hCx_sz hCsz)
  have hCp_eval : ∀ r : Fin m → Bool, evalB2Fin Cp r = evalB2Fin C (appendFinVec x r) := fun r => by
    have hpad := B2Circuit.padGates_eval hCx_wf S (finVecToWord r)
    exact hpad.trans (hCx_ev r)
  have hcnt_eq : ∀ P : (Fin m → Bool) → Bool,
      genAcceptCount (q ^ 2) m G P =
        (Finset.univ.filter fun i : Fin (2 ^ (q ^ 2)) => P (G0 i) = true).card := by
    intro P
    dsimp only [genAcceptCount]
    rw [allFinVecs_filter_length_eq_card]
    refine Finset.card_bij (fun s _ => vecToFinPow s)
      (fun s hs => by simp_all [G])
      (fun s₁ _ s₂ _ heq => by
        simpa using congrArg finPowToVec heq)
      (fun i hi => ⟨finPowToVec i, by simp_all [G], vecToFinPow_finPowToVec i⟩)
  cases hLx : L x with
  | true =>
      let P : (Fin m → Bool) → Bool := evalB2Fin Cp
      have hP_acc : 2 * 2 ^ m ≤ 3 * acceptCount m P := by
        have h1 := (hgap x hx).1 hLx
        have hacc_eq : acceptCount m P = acceptCount m (fun r => evalB2Fin C (appendFinVec x r)) := by
          unfold acceptCount; congr 1; exact List.filter_congr fun r _ => by simp [P, hCp_eval r]
        rwa [hacc_eq]
      have hP_in : P ∈ goodTests := List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨Cp, hCp_mem, List.mem_cons_self⟩, decide_eq_true hP_acc⟩
      have hnotFail := hG0 P hP_in
      simp only [failFin, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotFail
      have hgen_gt : 2 ^ (q ^ 2) < 2 * genAcceptCount (q ^ 2) m G (fun r => evalB2Fin C (appendFinVec x r)) := by
        have heq_cnt : genAcceptCount (q ^ 2) m G (fun r => evalB2Fin C (appendFinVec x r)) =
            genAcceptCount (q ^ 2) m G P := by
          unfold genAcceptCount; congr 1; exact List.filter_congr fun s _ => by simp [P, hCp_eval]
        rw [heq_cnt, hcnt_eq]; exact hnotFail
      dsimp only [derandBPP]
      exact decide_eq_true (Nat.le_of_lt hgen_gt)
  | false =>
      let P : (Fin m → Bool) → Bool := fun r => !(evalB2Fin Cp r)
      have hP_acc : 2 * 2 ^ m ≤ 3 * acceptCount m P := by
        have h1 := (hgap x hx).2 hLx
        have hsum : acceptCount m (evalB2Fin Cp) + acceptCount m P = 2 ^ m := by
          have hdisj : Disjoint (Finset.univ.filter fun r : Fin m → Bool => evalB2Fin Cp r = true)
              (Finset.univ.filter fun r : Fin m → Bool => P r = true) := by
            simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and, P]
            intro r h1 h2; rw [h1] at h2; cases h2
          have hu : Finset.univ.filter (fun r : Fin m → Bool => evalB2Fin Cp r = true) ∪
              Finset.univ.filter (fun r : Fin m → Bool => P r = true) = Finset.univ := by
            ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, P]
            cases evalB2Fin Cp r <;> simp
          dsimp only [acceptCount]
          rw [allFinVecs_filter_length_eq_card, allFinVecs_filter_length_eq_card,
            ← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, finVec_card]
        have hacc_eq : acceptCount m (evalB2Fin Cp) =
            acceptCount m (fun r => evalB2Fin C (appendFinVec x r)) := by
          unfold acceptCount; congr 1; exact List.filter_congr fun r _ => by simp [hCp_eval r]
        rw [hacc_eq] at hsum; omega
      have hP_in : P ∈ goodTests := List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨Cp, hCp_mem, List.mem_cons_of_mem _ List.mem_cons_self⟩,
          decide_eq_true hP_acc⟩
      have hnotFail := hG0 P hP_in
      simp only [failFin, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotFail
      have hsum_g : (Finset.univ.filter fun i : Fin (2 ^ (q ^ 2)) => evalB2Fin Cp (G0 i) = true).card +
          (Finset.univ.filter fun i : Fin (2 ^ (q ^ 2)) => P (G0 i) = true).card = 2 ^ (q ^ 2) := by
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 ^ (q ^ 2)) => evalB2Fin Cp (G0 i) = true)
            (Finset.univ.filter fun i : Fin (2 ^ (q ^ 2)) => P (G0 i) = true) := by
          simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and, P]
          intro i h1 h2; rw [h1] at h2; cases h2
        have hu : Finset.univ.filter (fun i : Fin (2 ^ (q ^ 2)) => evalB2Fin Cp (G0 i) = true) ∪
            Finset.univ.filter (fun i : Fin (2 ^ (q ^ 2)) => P (G0 i) = true) =
            Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, P]
          cases evalB2Fin Cp (G0 i) <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]
      have hlt_hits : 2 * genAcceptCount (q ^ 2) m G (fun r => evalB2Fin C (appendFinVec x r)) <
          2 ^ (q ^ 2) := by
        have heq_cnt : genAcceptCount (q ^ 2) m G (fun r => evalB2Fin C (appendFinVec x r)) =
            genAcceptCount (q ^ 2) m G (evalB2Fin Cp) := by
          unfold genAcceptCount; congr 1; exact List.filter_congr fun s _ => by simp [hCp_eval]
        rw [heq_cnt, hcnt_eq]; omega
      dsimp only [derandBPP]
      exact decide_eq_false (by omega)

/-- **Unconditional Refutation of Unclocked `BFNW.IoSubexpDerandomizes` & `IW01.HeurIoSubexpDerandBPP`:**
For EVERY root parameter `k ≥ 1` and EVERY polynomially bounded size schedule
`sz M ≤ c₀ * (M + 1) ^ d₀`:
1. `BFNWSubexpDerandomizationCore.IoSubexpDerandomizes k sz` holds unconditionally via the
   elementary pure-`ℚ` Chernoff/Markov union bound against fixed-prefix `B2Circuit`s (`allFixedLenB2Circuits`)
   with zero circuit or uniform hardness hypotheses.
2. `IW01UniformAvgCaseDerandCore.HeurIoSubexpDerandBPP k sz` holds for the unclocked predicate
   with zero circuit or uniform hardness hypotheses as well. -/
theorem refute_bfnw_and_iw01_unconditional_poly_sz (k c₀ d₀ : Nat) (hk : 1 ≤ k) (sz : Nat → Nat)
    (hsz : ∀ M, sz M ≤ c₀ * (M + 1) ^ d₀) :
    BFNWSubexpDerandomizationCore.IoSubexpDerandomizes k sz ∧
    IW01UniformAvgCaseDerandCore.HeurIoSubexpDerandBPP k sz := by
  have hIo : BFNWSubexpDerandomizationCore.IoSubexpDerandomizes k sz := fun q₀ => by
    obtain ⟨q, hq₀, _, hpow, hG⟩ := exists_good_gen_for_circuits k c₀ d₀ q₀ hk sz hsz
    exact ⟨q, hq₀, hpow, hG⟩
  exact ⟨hIo, ioSubexpDerandomizes_implies_heurIoSubexp hIo⟩

/-- **Refutation of Legacy `IW01.UniformSamplerFamily.sizeBound`:**
Because `UniformSamplerFamily.dist` is an arbitrary mathematical map disconnected from
`sizeBound`, ANY arbitrary (even uncomputable) target family `f : (n : Nat) → (Fin n → Bool)`
yields a valid `UniformSamplerFamily` satisfying `IsPolySamplable` at `coins _ := 0` and
`sizeBound _ := 0`. -/
theorem refute_iw01_uniformSamplerFamily_dead_sizeBound
    (f : (n : Nat) → (Fin n → Bool)) :
    ∃ F : UniformSamplerFamily,
      F.coins = (fun _ => 0) ∧ F.sizeBound = (fun _ => 0) ∧
      IsPolySamplable F ∧ ∀ n w, (F.dist n).sample w = f n :=
  ⟨⟨fun _ => 0, fun n => ⟨fun _ => f n⟩, fun _ => 0⟩,
    rfl, rfl, ⟨⟨0, 0, fun _ => le_rfl⟩, ⟨0, 0, fun _ => le_rfl⟩⟩, fun _ _ => rfl⟩

end LegacyRefutations

/-! ## Section 2: Clocked `Type 0` Carriers, `T = 0` Blindness, & Anti-Collapse -/

section ClockedCarriers

/-- Canonical packet encoding for uniform subexponential generators:
`false :: false :: (1^q, (1^m, (1^j, s)))` behind two leading `false` guard bits so `T = 0`
cannot emit a tagged `true :: b :: _` answer. -/
def encodeSubexpGenQuery (q m j : Nat) (s : Word) : Word :=
  false :: false :: pairWord (List.replicate q true)
    (pairWord (List.replicate m true) (pairWord (List.replicate j true) s))

/-- Output decoder for uniform subexponential generator bit queries (`true :: b :: _ ↦ some b`). -/
def decodeGenBit : Word → Option Bool
  | true :: b :: _ => some b
  | _ => none

/-- **Clocked `Type 0` Uniform Subexponential Generator (`ClockedUniformSubexpGen k`):**
A single `BinaryMachine.Program` computing bit `j` of `gen q m hm1 hm s` on input
`encodeSubexpGenQuery q m j.val (vecToList s)` within subexponential step budget
`timeCoeff * 2 ^ (timeC * (q ^ 2 + 1))`. -/
structure ClockedUniformSubexpGen (k : Nat) where
  prog : PNP.BinaryMachine.Program
  timeC : Nat
  timeCoeff : Nat
  timeCoeff_pos : 1 ≤ timeCoeff
  gen : (q m : Nat) → 1 ≤ m → m ≤ q ^ (2 * k) → (Fin (q ^ 2) → Bool) → (Fin m → Bool)
  spec : ∀ (q m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ q ^ (2 * k))
      (j : Fin m) (s : Fin (q ^ 2) → Bool),
    let pkt := encodeSubexpGenQuery q m j.val (vecToList s)
    (evalTransducer prog pkt (timeCoeff * 2 ^ (timeC * (q ^ 2 + 1)))).bind
      decodeGenBit = some (gen q m hm1 hm s j)

/-- **Clocked Infinitely-Often Subexponential Worst-Case Derandomization
(`ClockedIoSubexpDerandomizes k sz`):**
Replaces legacy existential `G` per `(q, m)` with ONE uniform `ClockedUniformSubexpGen k` (`prog`
computing bit `j` in `timeCoeff * 2 ^ (timeC * (q ^ 2 + 1))` steps). -/
def ClockedIoSubexpDerandomizes (k : Nat) (sz : Nat → Nat) : Prop :=
  ∃ G : ClockedUniformSubexpGen k,
    ∀ q₀ : Nat, ∃ q : Nat, q₀ ≤ q ∧ (q ^ 2) ^ k = q ^ (2 * k) ∧
      ∀ (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ q ^ (2 * k)),
        ∀ (n : Nat) (C : B2Circuit) (prom : (Fin n → Bool) → Prop) (L : (Fin n → Bool) → Bool),
          C.size ≤ sz (q ^ (2 * k)) → IsPromiseBPPCircuit n m C prom L →
            ∀ x, prom x → derandBPP n (q ^ 2) m (G.gen q m hm1 hm) C x = L x

/-- **Clocked `Type 0` Uniform Sampler Family (`ClockedUniformSamplerFamily`):**
Every output length `n` carries an explicit `B2Circuit`-implemented `CircuitSampler (coins n) n`
whose gate count `(sampler n).totalSize` genuinely obeys `sizeBound n`, with polynomially bounded
`coins` and `sizeBound`. -/
structure ClockedUniformSamplerFamily where
  coins : Nat → Nat
  sampler : (n : Nat) → CircuitSampler (coins n) n
  sizeBound : Nat → Nat
  totalSize_le : ∀ n : Nat, (sampler n).totalSize ≤ sizeBound n
  coins_poly : IsPolyBounded coins
  sizeBound_poly : IsPolyBounded sizeBound

/-- Forgetful projection of `ClockedUniformSamplerFamily` to legacy `UniformSamplerFamily`. -/
def ClockedUniformSamplerFamily.toLegacy (F : ClockedUniformSamplerFamily) :
    UniformSamplerFamily where
  coins := F.coins
  dist n := (F.sampler n).toDist
  sizeBound := F.sizeBound

/-- Every `ClockedUniformSamplerFamily` induces a legacy `IsPolySamplable` family. -/
theorem ClockedUniformSamplerFamily.toLegacy_poly (F : ClockedUniformSamplerFamily) :
    IsPolySamplable F.toLegacy :=
  ⟨F.coins_poly, F.sizeBound_poly⟩

/-- **Clocked Average-Case Infinitely-Often Subexponential Derandomization
(`ClockedHeurIoSubexpDerandBPP k sz`):**
A single `ClockedUniformSubexpGen k` achieves `AvgCaseSimBPPAt` over every `SamplableDist r n`
infinitely often at block lengths `q ^ (2 * k)`. -/
def ClockedHeurIoSubexpDerandBPP (k : Nat) (sz : Nat → Nat) : Prop :=
  ∃ G : ClockedUniformSubexpGen k,
    ∀ q₀ : Nat, ∃ q : Nat, q₀ ≤ q ∧ (q ^ 2) ^ k = q ^ (2 * k) ∧
      ∀ (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ q ^ (2 * k)),
        ∀ (n r invEps : Nat) (D : SamplableDist r n) (C : B2Circuit)
          (L : (Fin n → Bool) → Bool),
          C.size ≤ sz (q ^ (2 * k)) →
          IsPromiseBPPCircuit n m C (fun _ => True) L →
          AvgCaseSimBPPAt n r (q ^ 2) m D (G.gen q m hm1 hm) C L invEps

/-- Variant of `ClockedHeurIoSubexpDerandBPP` specialized directly to
`ClockedUniformSamplerFamily` ensembles. -/
def ClockedHeurIoSubexpOverSamplers (k : Nat) (sz : Nat → Nat) : Prop :=
  ∃ G : ClockedUniformSubexpGen k,
    ∀ q₀ : Nat, ∃ q : Nat, q₀ ≤ q ∧ (q ^ 2) ^ k = q ^ (2 * k) ∧
      ∀ (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ q ^ (2 * k)),
        ∀ (n invEps : Nat) (F : ClockedUniformSamplerFamily) (C : B2Circuit)
          (L : (Fin n → Bool) → Bool),
          C.size ≤ sz (q ^ (2 * k)) →
          IsPromiseBPPCircuit n m C (fun _ => True) L →
          AvgCaseSimBPPAt n (F.coins n) (q ^ 2) m (F.sampler n).toDist (G.gen q m hm1 hm) C L invEps

/-- Forgetful soundness inclusion: `ClockedIoSubexpDerandomizes` implies legacy
`BFNW.IoSubexpDerandomizes`. -/
theorem clockedIoSubexp_implies_legacy {k : Nat} {sz : Nat → Nat}
    (h : ClockedIoSubexpDerandomizes k sz) :
    BFNWSubexpDerandomizationCore.IoSubexpDerandomizes k sz := by
  obtain ⟨G, hG⟩ := h
  intro q₀
  obtain ⟨q, hq₀, hpow, hspec⟩ := hG q₀
  exact ⟨q, hq₀, hpow, fun m hm1 hm => ⟨G.gen q m hm1 hm, hspec m hm1 hm⟩⟩

/-- Forgetful soundness inclusion: `ClockedHeurIoSubexpDerandBPP` implies legacy
`IW01.HeurIoSubexpDerandBPP`. -/
theorem clockedHeurIoSubexp_implies_legacy {k : Nat} {sz : Nat → Nat}
    (h : ClockedHeurIoSubexpDerandBPP k sz) :
    IW01UniformAvgCaseDerandCore.HeurIoSubexpDerandBPP k sz := by
  obtain ⟨G, hG⟩ := h
  intro q₀
  obtain ⟨q, hq₀, hpow, hspec⟩ := hG q₀
  exact ⟨q, hq₀, hpow, fun m hm1 hm => ⟨G.gen q m hm1 hm, hspec m hm1 hm⟩⟩

private theorem readTapePrefix_map_some_eq' :
    ∀ pkt : Word, PNP.HeytingFPBinaryBridge.readTapePrefix (pkt.map some) = pkt
  | [] => rfl
  | b :: bs => congrArg (b :: ·) (readTapePrefix_map_some_eq' bs)

private theorem evalTransducer_zero_of_false_cons' (p : PNP.BinaryMachine.Program) (pkt : Word) :
    evalTransducer p (false :: pkt) 0 = none ∨ evalTransducer p (false :: pkt) 0 = some (false :: pkt) := by
  unfold evalTransducer haltWordOutput isHaltConfig
  have hinit : (PNP.BinaryMachine.boundedRun p 0 (PNP.BinaryMachine.initial (false :: pkt))).1 =
      (0, ([], some false, pkt.map some)) := rfl
  rw [hinit]
  cases hlk : PNP.BinaryMachine.lookup p 0 (some false) with
  | none => exact Or.inl rfl
  | some ins =>
      by_cases h0 : ins.2 = 0
      · right; simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
        unfold PNP.HeytingFPBinaryBridge.tapeWord
        simp only [PNP.HeytingFPBinaryBridge.readTapePrefix, readTapePrefix_map_some_eq']
      · left; simp [h0]

/-- **`T = 0` Blindness for `ClockedUniformSubexpGen` (`clocked_subexpGen_t0_blind`):**
No `BinaryMachine.Program` evaluated with `0` steps can return any tagged bit via
`decodeGenBit` on `encodeSubexpGenQuery`. -/
theorem clocked_subexpGen_t0_blind (p : PNP.BinaryMachine.Program) (q m j : Nat) (s : Word) :
    (evalTransducer p (encodeSubexpGenQuery q m j s) 0).bind decodeGenBit = none := by
  dsimp only [encodeSubexpGenQuery]
  rcases evalTransducer_zero_of_false_cons' p
      (false :: pairWord (List.replicate q true)
        (pairWord (List.replicate m true) (pairWord (List.replicate j true) s))) with h | h
  · simp [h]
  · simp [h, decodeGenBit]

/-- Program-clock determinism: any two `ClockedUniformSubexpGen k` structures sharing `prog` must
agree identically on `gen` everywhere. -/
theorem clocked_subexpGen_unique_of_prog {k : Nat} (G₁ G₂ : ClockedUniformSubexpGen k)
    (hp : G₁.prog = G₂.prog) : G₁.gen = G₂.gen := by
  funext q m hm1 hm s j
  have h1 := G₁.spec q m hm1 hm j s
  have h2 := G₂.spec q m hm1 hm j s
  dsimp only at h1 h2
  rw [← hp] at h2
  cases h1e : evalTransducer G₁.prog (encodeSubexpGenQuery q m j.val (vecToList s))
      (G₁.timeCoeff * 2 ^ (G₁.timeC * (q ^ 2 + 1))) with
  | none => rw [h1e] at h1; cases h1
  | some w₁ =>
      cases h2e : evalTransducer G₁.prog (encodeSubexpGenQuery q m j.val (vecToList s))
          (G₂.timeCoeff * 2 ^ (G₂.timeC * (q ^ 2 + 1))) with
      | none => rw [h2e] at h2; cases h2
      | some w₂ =>
          have heq := evalTransducer_unique h1e h2e
          rw [h1e] at h1; rw [h2e, ← heq] at h2
          rw [h1] at h2
          exact Option.some.inj h2

/-- **Countable Anti-Collapse for `ClockedUniformSubexpGen` (`clocked_subexpGen_anticollapse`):**
Every `ClockedUniformSubexpGen k` has a `gen` determined by its `Nat`-indexed `prog` code; by
Cantor diagonalization there exists an explicit bit-map `F` (`(q, m) ↦ s ↦ j ↦ Bool`) that no
`ClockedUniformSubexpGen k` can ever compute. -/
theorem clocked_subexpGen_anticollapse (k : Nat) (_hk : 1 ≤ k) :
    ∃ F : (q m : Nat) → 1 ≤ m → m ≤ q ^ (2 * k) → (Fin (q ^ 2) → Bool) → (Fin m → Bool),
      ¬ ∃ G : ClockedUniformSubexpGen k, G.gen = F := by
  let diagAt : Nat → Bool := fun e =>
    match (Encodable.decode e : Option (PNP.BinaryMachine.Program × Nat × Nat)) with
    | none => true
    | some (p, tC, tK) =>
        let q := e + 1
        let hm1 : 1 ≤ 1 := le_rfl
        let hm : 1 ≤ q ^ (2 * k) := Nat.one_le_pow _ _ (Nat.succ_pos e)
        let pkt := encodeSubexpGenQuery q 1 0 (vecToList (fun _ : Fin (q ^ 2) => false))
        !(((evalTransducer p pkt (tK * 2 ^ (tC * (q ^ 2 + 1)))).bind decodeGenBit).getD false)
  let F : (q m : Nat) → 1 ≤ m → m ≤ q ^ (2 * k) → (Fin (q ^ 2) → Bool) → (Fin m → Bool) :=
    fun q _ _ _ _ _ => match q with | 0 => false | e + 1 => diagAt e
  refine ⟨F, fun ⟨G, hGF⟩ => ?_⟩
  let e := Encodable.encode (G.prog, G.timeC, G.timeCoeff)
  have hdec : (Encodable.decode e : Option (PNP.BinaryMachine.Program × Nat × Nat)) =
      some (G.prog, G.timeC, G.timeCoeff) := Encodable.encodek _
  let q := e + 1
  have hm : 1 ≤ q ^ (2 * k) := Nat.one_le_pow _ _ (Nat.succ_pos e)
  have hspec := G.spec q 1 le_rfl hm ⟨0, Nat.zero_lt_one⟩ (fun _ => false)
  have heq := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hGF q) 1) le_rfl) hm)
    (fun _ => false)) ⟨0, Nat.zero_lt_one⟩
  dsimp only [F, q] at heq
  have hdiag : diagAt e = !(G.gen q 1 le_rfl hm (fun _ => false) ⟨0, Nat.zero_lt_one⟩) := by
    dsimp only [diagAt]
    rw [hdec]
    dsimp only
    rw [hspec]
    rfl
  rw [hdiag] at heq
  exact Bool.not_ne_self _ heq.symm

private theorem encodeSubexpGenQuery_length_bound (k q m j : Nat)
    (hm : m ≤ q ^ (2 * k)) (hj : j < m) {s : Word} (hs : s.length = q ^ 2) :
    (encodeSubexpGenQuery q m j s).length + 1 ≤ 32 * 2 ^ ((2 * k + 1) * (q ^ 2 + 1)) := by
  have hq_le : q ≤ 2 ^ (q ^ 2) := by
    cases q with
    | zero => decide
    | succ q' =>
        have h1 : q' + 1 ≤ (q' + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
        exact le_trans h1 (Nat.lt_two_pow_self (n := (q' + 1) ^ 2)).le
  have hm_pow : q ^ (2 * k) ≤ 2 ^ (2 * k * q ^ 2) := by
    calc q ^ (2 * k) ≤ (2 ^ (q ^ 2)) ^ (2 * k) := Nat.pow_le_pow_left hq_le _
      _ = 2 ^ (q ^ 2 * (2 * k)) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (2 * k * q ^ 2) := by rw [Nat.mul_comm]
  have hexp_le : 2 * k * q ^ 2 ≤ (2 * k + 1) * (q ^ 2 + 1) := by nlinarith
  have hm_le : m ≤ 2 ^ ((2 * k + 1) * (q ^ 2 + 1)) :=
    le_trans (le_trans hm hm_pow) (Nat.pow_le_pow_right (by decide) hexp_le)
  have hj_le : j ≤ 2 ^ ((2 * k + 1) * (q ^ 2 + 1)) := le_trans hj.le hm_le
  have hq_pow : q ≤ 2 ^ ((2 * k + 1) * (q ^ 2 + 1)) :=
    le_trans hq_le (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hs_le : s.length ≤ 2 ^ ((2 * k + 1) * (q ^ 2 + 1)) := by
    rw [hs]
    have := Nat.lt_two_pow_self (n := q ^ 2)
    exact le_trans this.le (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hpos : 1 ≤ 2 ^ ((2 * k + 1) * (q ^ 2 + 1)) := Nat.one_le_two_pow
  dsimp only [encodeSubexpGenQuery]
  simp only [List.length_cons, pairWord_length, List.length_replicate]
  omega

/-- Trivial constant-`false` clocked uniform generator (witnessing inhabitedness of
`ClockedUniformSubexpGen k`). -/
noncomputable def constFalseClockedGen (k : Nat) : ClockedUniformSubexpGen k :=
  let w := Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn (fun _ => [true, false])).mp
    (core_const [true, false]))
  { prog := w.prog
    timeC := (2 * k + 1) * w.deg + 1
    timeCoeff := w.coeff * 32 ^ w.deg + 1
    timeCoeff_pos := by omega
    gen := fun _ _ _ _ _ _ => false
    spec := fun q m _ hm j s => by
      dsimp only
      let pkt := encodeSubexpGenQuery q m j.val (vecToList s)
      have hlen : pkt.length + 1 ≤ 32 * 2 ^ ((2 * k + 1) * (q ^ 2 + 1)) :=
        encodeSubexpGenQuery_length_bound k q m j.val hm j.isLt (vecToList_length s)
      have hpow : (pkt.length + 1) ^ w.deg ≤ 32 ^ w.deg * 2 ^ ((2 * k + 1) * w.deg * (q ^ 2 + 1)) := by
        calc (pkt.length + 1) ^ w.deg ≤ (32 * 2 ^ ((2 * k + 1) * (q ^ 2 + 1))) ^ w.deg :=
              Nat.pow_le_pow_left hlen _
          _ = 32 ^ w.deg * (2 ^ ((2 * k + 1) * (q ^ 2 + 1))) ^ w.deg := Nat.mul_pow _ _ _
          _ = 32 ^ w.deg * 2 ^ ((2 * k + 1) * w.deg * (q ^ 2 + 1)) := by
              rw [← Nat.pow_mul, show (2 * k + 1) * (q ^ 2 + 1) * w.deg =
                (2 * k + 1) * w.deg * (q ^ 2 + 1) by ring]
      have hfuel : w.coeff * (pkt.length + 1) ^ w.deg ≤
          (w.coeff * 32 ^ w.deg + 1) * 2 ^ (((2 * k + 1) * w.deg + 1) * (q ^ 2 + 1)) := by
        have hmul := Nat.mul_le_mul_left w.coeff hpow
        have hexp : (2 * k + 1) * w.deg * (q ^ 2 + 1) ≤ ((2 * k + 1) * w.deg + 1) * (q ^ 2 + 1) := by
          nlinarith
        have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
        calc w.coeff * (pkt.length + 1) ^ w.deg
            ≤ w.coeff * 32 ^ w.deg * 2 ^ ((2 * k + 1) * w.deg * (q ^ 2 + 1)) := by
              simpa [Nat.mul_assoc] using hmul
          _ ≤ (w.coeff * 32 ^ w.deg + 1) * 2 ^ (((2 * k + 1) * w.deg + 1) * (q ^ 2 + 1)) :=
              Nat.mul_le_mul (Nat.le_succ _) h2
      have hev := evalTransducer_mono_fuel hfuel (w.spec pkt)
      rw [hev]
      rfl }

/-- Concrete `ClockedUniformSamplerFamily` representing the uniform distribution on `{0,1}^n`. -/
def clockedUniformSamplerFamily : ClockedUniformSamplerFamily where
  coins n := n
  sampler n :=
    { bits := fun i => ⟨n, [], .wire i.val false⟩
      wf := fun i => PNP.NearMaxCircuitAndLinearBounds.B2Circuit.wellFormed_of_forall
        (by simp [PNP.NearMaxCircuitAndLinearBounds.B2Out.valid, i.isLt])
        (fun _ hj => absurd hj (Nat.not_lt_zero _))
      vc := fun _ => rfl }
  sizeBound _ := 0
  totalSize_le n := by
    dsimp [CircuitSampler.totalSize, PNP.NearMaxCircuitAndLinearBounds.B2Circuit.size]
    simp
  coins_poly := ⟨1, 1, fun n => by dsimp; rw [pow_one, one_mul]; exact Nat.le_succ n⟩
  sizeBound_poly := ⟨0, 0, fun _ => le_rfl⟩

/-- **Concrete Inhabitedness of Stage 2f-B Uniform Subexponential Carriers
(`clocked_iw01_and_bfnw_inhabitedness`):**
Both `ClockedUniformSubexpGen k` and `ClockedUniformSamplerFamily` are constructively inhabited
(`0`-gate uniform projection sampler and trivial constant-`false` clocked generator). -/
theorem clocked_iw01_and_bfnw_inhabitedness (k : Nat) :
    Nonempty (ClockedUniformSubexpGen k) ∧ Nonempty ClockedUniformSamplerFamily ∧
    ((clockedUniformSamplerFamily.sampler 0).totalSize = 0) :=
  ⟨⟨constFalseClockedGen k⟩, ⟨clockedUniformSamplerFamily⟩, by
    dsimp [clockedUniformSamplerFamily, CircuitSampler.totalSize]; rfl⟩

end ClockedCarriers

/-! ## Section 3: Physical `BFNW` Compiler, Re-Anchored `BFNW`/`IW '01`, & Stage 2c Upgrade -/

section ReAnchoredAndStage2cUpgrade

private abbrev r0 : Fin 6 := 0
private abbrev r1 : Fin 6 := 1
private abbrev r2 : Fin 6 := 2
private abbrev r4 : Fin 6 := 4
private abbrev r5 : Fin 6 := 5

private theorem setR6_0 (a b c d e f : Word) : setR6 a b c d e f r0 = a := rfl
private theorem setR6_1 (a b c d e f : Word) : setR6 a b c d e f r1 = b := rfl
private theorem setR6_2 (a b c d e f : Word) : setR6 a b c d e f r2 = c := rfl
private theorem setR6_4 (a b c d e f : Word) : setR6 a b c d e f r4 = e := rfl
private theorem supd_self6 (s : RState 6) (j : Fin 6) (v : Word) : supd s j v j = v := by
  simp only [supd, ↓reduceIte]
private theorem supd_ne6 (s : RState 6) {i j : Fin 6} (h : i ≠ j) (v : Word) : supd s j v i = s i := by
  simp only [supd, h, ↓reduceIte]
private theorem supd_idem6 (s : RState 6) (j : Fin 6) (u v : Word) :
    supd (supd s j u) j v = supd s j v := by
  funext i; by_cases hi : i = j <;> simp only [supd, hi, ↓reduceIte]
private theorem supd_eq_self6 (s : RState 6) {j : Fin 6} {v : Word} (h : s j = v) : supd s j v = s := by
  subst h; funext i; by_cases hi : i = j <;> simp only [supd, hi, ↓reduceIte]
private theorem supd_comm6 (s : RState 6) {i j : Fin 6} (h : i ≠ j) (u v : Word) :
    supd (supd s i u) j v = supd (supd s j v) i u := by
  funext x; unfold supd; by_cases h1 : x = i <;> by_cases h2 : x = j
  · exact False.elim (h (h1.symm.trans h2))
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]
private theorem rtotalLen_supd6 {j : Fin 6} (s : RState 6) (w : Word) :
    rtotalLen (supd s j w) + (s j).length = rtotalLen s + w.length := by
  simpa [rtotalLen] using totalLen_supd s j w
private theorem supd_setR6_0 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) r0 x = setR6 x b c d e f := by funext i; fin_cases i <;> rfl
private theorem supd_setR6_1 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) r1 x = setR6 a x c d e f := by funext i; fin_cases i <;> rfl
private theorem supd_setR6_2 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) r2 x = setR6 a b x d e f := by funext i; fin_cases i <;> rfl
private theorem supd_setR6_4 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) r4 x = setR6 a b c d x f := by funext i; fin_cases i <;> rfl

private def repeatR : Nat → RProg 6 → RProg 6
  | 0, _ => .nop
  | n + 1, p => .seq p (repeatR n p)
private def doubleR (dst tmp : Fin 6) : RProg 6 :=
  .seq (.copyTo dst tmp) (.seq (.appendTo tmp dst) (.clear tmp))
private def pow2LoopR (src dst tmp : Fin 6) : RProg 6 :=
  .whilePop src (doubleR dst tmp) (doubleR dst tmp)

private theorem doubleR_run {dst tmp : Fin 6} (hne : dst ≠ tmp) (s : RState 6) (ht : s tmp = []) :
    RRun (doubleR dst tmp) s (supd s dst (s dst ++ s dst)) 3 (rtotalLen s + 2 * (s dst).length) := by
  have h1 := RRun.copyTo hne s
  have hl1 : rtotalLen (supd s tmp (s dst)) = rtotalLen s + (s dst).length := by
    have := rtotalLen_supd6 s (s dst) (j := tmp); rw [ht, List.length_nil, Nat.add_zero] at this; exact this
  have hs1d : (supd s tmp (s dst)) dst = s dst := supd_ne6 s hne _
  have hs1t : (supd s tmp (s dst)) tmp = s dst := supd_self6 s tmp _
  have h2 := RRun.appendTo hne.symm (supd s tmp (s dst)); rw [hs1d, hs1t] at h2
  have hl2 : rtotalLen (supd (supd s tmp (s dst)) dst (s dst ++ s dst)) =
      rtotalLen s + 2 * (s dst).length := by
    have := rtotalLen_supd6 (supd s tmp (s dst)) (s dst ++ s dst) (j := dst)
    rw [hs1d, List.length_append] at this; omega
  have hl3 : rtotalLen (supd s dst (s dst ++ s dst)) = rtotalLen s + (s dst).length := by
    have := rtotalLen_supd6 s (s dst ++ s dst) (j := dst); rw [List.length_append] at this; omega
  have h3 := RRun.clear tmp (supd (supd s tmp (s dst)) dst (s dst ++ s dst))
  rw [show supd (supd (supd s tmp (s dst)) dst (s dst ++ s dst)) tmp [] = supd s dst (s dst ++ s dst) by
    rw [supd_comm6 _ hne, supd_idem6, supd_eq_self6 _ ht]] at h3
  rw [hl1] at h2; rw [hl2] at h3
  exact (h1.seq (h2.seq h3)).mono le_rfl (by repeat' apply max_le; all_goals omega)

private theorem pow2LoopR_run {src dst tmp : Fin 6} (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) :
    ∀ (cnt : Word) (a : Nat) (s : RState 6), s src = cnt → s dst = List.replicate a true → s tmp = [] →
      RRun (pow2LoopR src dst tmp) s (supd (supd s src []) dst (List.replicate (2 ^ cnt.length * a) true))
        (4 * cnt.length + 1) (rtotalLen s - a + 3 * 2 ^ cnt.length * a)
  | [], a, s, hs, hd, _ => by
      rw [List.length_nil, pow_zero, Nat.one_mul, ← hd, supd_eq_self6 _ hs, supd_eq_self6 _ rfl]
      have ha_le : a ≤ rtotalLen s := by
        have := rtotalLen_supd6 s [] (j := dst); rw [hd, List.length_replicate, List.length_nil] at this; omega
      exact (RRun.whileNil hs).mono (by omega) (by omega)
  | bit :: cs, a, s, hs, hd, ht => by
      have hs1_len : rtotalLen (supd s src cs) + 1 = rtotalLen s := by
        have := rtotalLen_supd6 s cs (j := src); rw [hs, List.length_cons] at this; omega
      have hs1d : (supd s src cs) dst = List.replicate a true := (supd_ne6 s hsd.symm cs).trans hd
      have hs1t : (supd s src cs) tmp = [] := (supd_ne6 s hst.symm cs).trans ht
      have ha_le : a ≤ rtotalLen s := by
        have := rtotalLen_supd6 s [] (j := dst); rw [hd, List.length_replicate, List.length_nil] at this; omega
      have hdbl := doubleR_run hdt (supd s src cs) hs1t
      rw [hs1d, ← List.replicate_add, show a + a = 2 * a by omega, List.length_replicate] at hdbl
      have hs2_len : rtotalLen (supd (supd s src cs) dst (List.replicate (2 * a) true)) + a =
          rtotalLen (supd s src cs) + 2 * a := by
        have := rtotalLen_supd6 (supd s src cs) (List.replicate (2 * a) true) (j := dst)
        rw [hs1d, List.length_replicate, List.length_replicate] at this; exact this
      have ih := pow2LoopR_run hsd hst hdt cs (2 * a) (supd (supd s src cs) dst (List.replicate (2 * a) true))
        (by rw [supd_ne6 _ hsd, supd_self6]) (supd_self6 _ _ _) ((supd_ne6 _ hdt.symm _).trans hs1t)
      have hfin : supd (supd (supd (supd s src cs) dst (List.replicate (2 * a) true)) src []) dst
          (List.replicate (2 ^ cs.length * (2 * a)) true) =
          supd (supd s src []) dst (List.replicate (2 ^ (bit :: cs).length * a) true) := by
        rw [supd_comm6 _ hsd.symm, supd_idem6, supd_idem6, List.length_cons, pow_succ, mul_assoc, mul_comm 2 a]
      have hpow2 : 3 * 2 ^ cs.length * (2 * a) = 3 * 2 ^ (bit :: cs).length * a := by
        rw [List.length_cons, pow_succ]; ring
      rw [hfin, show rtotalLen (supd (supd s src cs) dst (List.replicate (2 * a) true)) - 2 * a =
        rtotalLen s - a - 1 by omega, hpow2] at ih
      have hw := RRun.whileCons hs (by cases bit <;> exact hdbl : RRun (if bit then _ else _) _ _ _ _) ih
      have h3a_le : 3 * a ≤ 3 * 2 ^ (bit :: cs).length * a := by
        have hp : 2 ≤ 2 ^ (bit :: cs).length := by
          rw [List.length_cons, pow_succ]; exact Nat.le_mul_of_pos_left 2 (Nat.two_pow_pos _)
        nlinarith
      exact hw.mono (by simp only [List.length_cons]; omega)
        (by rw [← hs1_len]; repeat' apply max_le; all_goals omega)

private theorem repeatAppendR_run {src dst : Fin 6} (hne : src ≠ dst) :
    ∀ (t u v : Nat) (s : RState 6), s src = List.replicate u true → s dst = List.replicate v true →
      RRun (repeatR t (.appendTo src dst)) s (supd s dst (List.replicate (v + t * u) true)) t
        (rtotalLen s + t * u)
  | 0, _, v, s, _, hd => by
      rw [Nat.zero_mul, Nat.add_zero, ← hd, supd_eq_self6 s (j := dst) rfl]
      exact RRun.nop s
  | t + 1, u, v, s, hs, hd => by
      have h1 := RRun.appendTo hne s; rw [hs, hd, ← List.replicate_add, List.length_replicate] at h1
      have hs1_len : rtotalLen (supd s dst (List.replicate (u + v) true)) = rtotalLen s + u := by
        have := rtotalLen_supd6 s (List.replicate (u + v) true) (j := dst)
        rw [hd, List.length_replicate, List.length_replicate] at this; omega
      have ih := repeatAppendR_run hne t u (u + v) (supd s dst (List.replicate (u + v) true))
        ((supd_ne6 s hne _).trans hs) (supd_self6 _ _ _)
      rw [supd_idem6, show u + v + t * u = v + (t + 1) * u by ring] at ih
      have htu : u + t * u = (t + 1) * u := by ring
      exact (h1.seq ih).mono (by omega) (max_le (by omega) (by rw [hs1_len, ← htu]; omega))

private def bfnwExpClockR (cG : Nat) : RProg 6 :=
  .seq (.copyTo r0 r4)
    (.seq (.popBit r0 .nop .nop .nop)
      (.seq (.popBit r0 .nop .nop .nop)
        (.seq (.whilePop r0 (.clear r0) (.pushBit r2 true))
          (.seq (.pushBit r2 true)
            (.seq (repeatR cG (.appendTo r2 r5))
              (.seq (.clear r2)
                (.seq (.pushBit r1 true)
                  (.seq (pow2LoopR r5 r1 r2)
                    (.seq (.copyTo r4 r0) (.seq (.clear r4) makePairR))))))))))

private theorem collectUnaryPrefix_run :
    ∀ (q a : Nat) (tail pkt : Word),
      RRun (.whilePop r0 (.clear r0) (.pushBit r2 true))
        (setR6 (List.replicate q true ++ (false :: tail)) [] (List.replicate a true) [] pkt [])
        (setR6 [] [] (List.replicate (q + a) true) [] pkt [])
        (3 * q + 3) (q + tail.length + 1 + a + pkt.length + 2)
  | 0, a, tail, pkt => by
      simp only [List.replicate_zero, List.nil_append, Nat.zero_add, Nat.mul_zero]
      have hcl := RRun.clear r0 (setR6 tail [] (List.replicate a true) [] pkt [])
      rw [supd_setR6_0, rtotalLen_setR6] at hcl
      have hnil := RRun.whileNil (p0 := .clear r0) (p1 := .pushBit r2 true)
        (setR6_0 [] [] (List.replicate a true) [] pkt [])
      rw [rtotalLen_setR6] at hnil
      have hbody : RRun (if false = true then RProg.pushBit r2 true else RProg.clear r0)
          (supd (setR6 (false :: tail) [] (List.replicate a true) [] pkt []) r0 tail)
          (setR6 [] [] (List.replicate a true) [] pkt []) 1
          (tail.length + a + pkt.length) := by
        rw [supd_setR6_0]
        simpa only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_replicate,
          Nat.add_zero, Nat.zero_add] using hcl
      have hw := RRun.whileCons (setR6_0 (false :: tail) [] (List.replicate a true) [] pkt []) hbody hnil
      simp only [rtotalLen_setR6, List.length_cons, List.length_replicate, List.length_nil] at hw
      exact hw.mono (by omega) (by omega)
  | q + 1, a, tail, pkt => by
      rw [List.replicate_succ, List.cons_append]
      have hp := RRun.pushBit r2 true
        (setR6 (List.replicate q true ++ (false :: tail)) [] (List.replicate a true) [] pkt [])
      rw [setR6_2, ← List.replicate_succ, supd_setR6_2, rtotalLen_setR6] at hp
      simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil] at hp
      have hbody : RRun (if true = true then RProg.pushBit r2 true else RProg.clear r0)
          (supd (setR6 (true :: (List.replicate q true ++ (false :: tail))) []
            (List.replicate a true) [] pkt []) r0 (List.replicate q true ++ (false :: tail)))
          (setR6 (List.replicate q true ++ (false :: tail)) []
            (List.replicate (a + 1) true) [] pkt []) 1
          (q + 1 + tail.length + a + pkt.length + 1) := by
        rw [supd_setR6_0]; simpa only [↓reduceIte] using hp.mono le_rfl (by omega)
      have ih := collectUnaryPrefix_run q (a + 1) tail pkt
      rw [show q + (a + 1) = q + 1 + a by omega] at ih
      have hw := RRun.whileCons
        (setR6_0 (true :: (List.replicate q true ++ (false :: tail))) []
          (List.replicate a true) [] pkt [])
        hbody ih
      simp only [rtotalLen_setR6, List.length_append, List.length_cons, List.length_replicate,
        List.length_nil] at hw
      exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))

private theorem bfnwExpClockR_run (cG q : Nat) (rest : Word) :
    let pkt := false :: false :: pairWord (List.replicate q true) rest
    let D := cG * (q + 1)
    ∃ T M s', SRuns (compileRProg (bfnwExpClockR cG)) (initSState 9 pkt) T M s' ∧
      s' 0 = pairWord pkt (List.replicate (2 ^ D) true) ∧
      (∀ j : Fin 10, j.val ≠ 0 → s' j = []) ∧
      T ≤ 16 * (6 * pkt.length + cG + 4 * 2 ^ D + 21) * (4 * pkt.length + 5 * 2 ^ D + 10) ∧
      M ≤ 16 * pkt.length + 20 * 2 ^ D + 42 := by
  dsimp only
  set pkt := false :: false :: pairWord (List.replicate q true) rest
  set D := cG * (q + 1)
  let tail := List.replicate q true ++ rest
  have hpkt_len : pkt.length = q + tail.length + 3 := by
    simp only [pkt, tail, List.length_cons, pairWord_length, List.length_replicate, List.length_append]
    omega
  have hpkt_eq : pkt = false :: false :: (List.replicate q true ++ (false :: tail)) := by
    simp only [pkt, tail, pairWord, SATCertificate.unary, List.length_replicate, List.append_assoc,
      List.cons_append, List.nil_append]
  have h1 := RRun.copyTo (by decide : r0 ≠ r4) (setR6 pkt [] [] [] [] [])
  rw [setR6_0, supd_setR6_4] at h1; simp only [rtotalLen_setR6] at h1
  have h2 := RRun.popBitCons (pN := .nop) (p0 := .nop) (p1 := .nop)
    (setR6_0 (false :: (false :: (List.replicate q true ++ (false :: tail)))) [] [] [] pkt [])
    (by rw [supd_setR6_0]; exact RRun.nop _)
  rw [← hpkt_eq] at h2; simp only [rtotalLen_setR6] at h2
  have h3 := RRun.popBitCons (pN := .nop) (p0 := .nop) (p1 := .nop)
    (setR6_0 (false :: (List.replicate q true ++ (false :: tail))) [] [] [] pkt [])
    (by rw [supd_setR6_0]; exact RRun.nop _)
  simp only [rtotalLen_setR6] at h3
  have h4 := collectUnaryPrefix_run q 0 tail pkt
  simp only [Nat.add_zero] at h4
  have h5 := RRun.pushBit r2 true (setR6 [] [] (List.replicate q true) [] pkt [])
  rw [setR6_2, ← List.replicate_succ, supd_setR6_2] at h5; simp only [rtotalLen_setR6] at h5
  have h6 := repeatAppendR_run (by decide : r2 ≠ r5) cG (q + 1) 0
    (setR6 [] [] (List.replicate (q + 1) true) [] pkt []) rfl rfl
  have h6' : RRun (repeatR cG (.appendTo r2 r5)) (setR6 [] [] (List.replicate (q + 1) true) [] pkt [])
      (setR6 [] [] (List.replicate (q + 1) true) [] pkt (List.replicate D true)) cG
      (pkt.length + q + 1 + D) := by
    rw [Nat.zero_add, rtotalLen_setR6] at h6
    have hst : supd (setR6 [] [] (List.replicate (q + 1) true) [] pkt []) r5
        (List.replicate (cG * (q + 1)) true) =
        setR6 [] [] (List.replicate (q + 1) true) [] pkt (List.replicate D true) := by
      funext i; fin_cases i <;> rfl
    rw [hst] at h6
    refine h6.mono le_rfl ?_
    simp only [List.length_nil, List.length_replicate]; dsimp [D]; omega
  have h7 := RRun.clear r2 (setR6 [] [] (List.replicate (q + 1) true) [] pkt (List.replicate D true))
  rw [supd_setR6_2] at h7; simp only [rtotalLen_setR6] at h7
  have h8 := RRun.pushBit r1 true (setR6 [] [] [] [] pkt (List.replicate D true))
  rw [setR6_1, supd_setR6_1] at h8; simp only [rtotalLen_setR6] at h8
  have h9 := pow2LoopR_run (by decide : r5 ≠ r1) (by decide : r5 ≠ r2) (by decide : r1 ≠ r2)
    (List.replicate D true) 1 (setR6 [] [true] [] [] pkt (List.replicate D true)) rfl rfl rfl
  rw [List.length_replicate, Nat.mul_one] at h9; simp only [rtotalLen_setR6] at h9
  have h9st : supd (supd (setR6 [] [true] [] [] pkt (List.replicate D true)) r5 []) r1
      (List.replicate (2 ^ D) true) =
      setR6 [] (List.replicate (2 ^ D) true) [] [] pkt [] := by
    funext i; fin_cases i <;> rfl
  rw [h9st] at h9
  have h10 := RRun.copyTo (by decide : r4 ≠ r0) (setR6 [] (List.replicate (2 ^ D) true) [] [] pkt [])
  rw [setR6_4, supd_setR6_0] at h10; simp only [rtotalLen_setR6] at h10
  have h11 := RRun.clear r4 (setR6 pkt (List.replicate (2 ^ D) true) [] [] pkt [])
  rw [supd_setR6_4] at h11; simp only [rtotalLen_setR6] at h11
  have h12 := makePairR_run pkt (List.replicate (2 ^ D) true) [] []
  rw [List.length_nil, Nat.add_zero, List.length_replicate] at h12
  have hD_le : D ≤ 2 ^ D := (Nat.lt_two_pow_self (n := D)).le
  have hq_le : q ≤ pkt.length := by omega
  have hAll : RRun (bfnwExpClockR cG) (initRState 5 pkt)
      (setR6 (pairWord pkt (List.replicate (2 ^ D) true)) [] [] [] [] [])
      (6 * pkt.length + cG + 4 * 2 ^ D + 21)
      (4 * pkt.length + 5 * 2 ^ D + 9) := by
    rw [show initRState 5 pkt = setR6 pkt [] [] [] [] [] by funext i; fin_cases i <;> rfl]
    have hseq := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6'.seq (h7.seq (h8.seq (h9.seq
      (h10.seq (h11.seq h12))))))))))
    refine hseq.mono ?_ ?_
    · omega
    · simp only [List.length_nil, List.length_replicate, List.length_cons, List.length_append]
      repeat' apply max_le
      all_goals omega
  obtain ⟨t, m, ht, hm, hrr⟩ := hAll
  obtain ⟨T, M, hT, hM, hsr⟩ := compileRProg_runs hrr
  let s_fin : SState 10 := fun i => if h : i.val < 6 then
    (setR6 (pairWord pkt (List.replicate (2 ^ D) true)) [] [] [] [] []) ⟨i.val, h⟩ else []
  have hinit_eq : (fun i : Fin 10 => if h : i.val < 6 then initRState 5 pkt ⟨i.val, h⟩ else []) =
      initSState 9 pkt := by
    funext i; unfold initRState initSState
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hn : i.val < 6 <;> simp [h0, hn]
  change SRuns (compileRProg (bfnwExpClockR cG))
    (fun i : Fin 10 => if h : i.val < 6 then initRState 5 pkt ⟨i.val, h⟩ else []) T M s_fin at hsr
  rw [hinit_eq] at hsr
  refine ⟨T, M, s_fin, hsr, rfl, ?_,
    le_trans hT (Nat.mul_le_mul (Nat.mul_le_mul_left 16 ht) (by omega)), by omega⟩
  intro j hj; dsimp only [s_fin]; split_ifs with hlt
  · fin_cases j <;> simp_all [setR6]
  · rfl

private theorem list_pairwise_lt_eq_of_mem_iff' {α : Type} [LinearOrder α] {xs ys : List α}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) (hm : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons y _ => exact absurd ((hm y).mpr List.mem_cons_self) List.not_mem_nil
  | cons x _ ih => cases ys with
    | nil => exact absurd ((hm x).mp List.mem_cons_self) List.not_mem_nil
    | cons y _ =>
        have hxy : x = y := by
          rcases List.mem_cons.mp ((hm x).mp List.mem_cons_self) with rfl | hxt; · rfl
          rcases List.mem_cons.mp ((hm y).mpr List.mem_cons_self) with h | hyt; · exact h.symm
          exact absurd (lt_trans (List.rel_of_pairwise_cons hys hxt) (List.rel_of_pairwise_cons hxs hyt)) (lt_irrefl y)
        subst hxy
        exact congrArg (x :: ·) (ih (List.pairwise_cons.mp hxs).2 (List.pairwise_cons.mp hys).2 fun a => by
          by_cases hax : a = x
          · subst hax; exact ⟨fun h => absurd h (fun h' => lt_irrefl _ (List.rel_of_pairwise_cons hxs h')),
              fun h => absurd h (fun h' => lt_irrefl _ (List.rel_of_pairwise_cons hys h'))⟩
          · simpa [List.mem_cons, hax] using hm a)

private theorem finsetElems_bfnwDesign_eq {q a : Nat} (hq : Nat.Prime q) (idx : Fin (q ^ (a + 1))) :
    finsetElems (bfnwDesign q a hq idx) = List.ofFn (fun x : Fin q =>
      pairToFinSq x ⟨(evalZModPoly (polyCoeffsOfNat q (a + 1) idx.val) (x.val : ZMod q)).val,
        @ZMod.val_lt q ⟨Nat.ne_of_gt hq.pos⟩ _⟩) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq.pos⟩
  have h1 : (finsetElems (bfnwDesign q a hq idx)).Pairwise (· < ·) :=
    ((List.pairwise_iff_getElem (l := List.finRange (q ^ 2)) (R := (· < ·))).mpr fun _ _ _ _ h => by
      simpa [Fin.lt_def] using h).filter _
  have h2 : (List.ofFn fun x : Fin q =>
      pairToFinSq x ⟨(evalZModPoly (polyCoeffsOfNat q (a + 1) idx.val) (x.val : ZMod q)).val,
        ZMod.val_lt _⟩).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp only [List.getElem_ofFn, Fin.lt_def, pairToFinSq]
    have hm := ZMod.val_lt (evalZModPoly (polyCoeffsOfNat q (a + 1) idx.val) (i : ZMod q))
    have hmul : i * q + q ≤ j * q := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right q hij
    omega
  refine list_pairwise_lt_eq_of_mem_iff' h1 h2 fun p => ?_
  rw [mem_finsetElems, List.mem_ofFn, bfnwDesign, polyNWDesign, mem_finsetOfNodupList]
  simp only [List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx⟩⟩

private def bfnwEvalPolyModRec : Nat → Word → Word → Word → Word
  | 0, _, _, _ => []
  | d + 1, qW, xW, idxW =>
      let dm := uDivMod qW idxW
      uAddMod qW (sndWord dm) (uMulMod qW xW (bfnwEvalPolyModRec d qW xW (fstWord dm)))

private theorem core_bfnwEvalPolyModRec : ∀ (d : Nat) {fq fx fi : Word → Word},
    CorePolyTimeFn fq → CorePolyTimeFn fx → CorePolyTimeFn fi →
    CorePolyTimeFn (fun u => bfnwEvalPolyModRec d (fq u) (fx u) (fi u))
  | 0, _, _, _, _, _, _ => core_const []
  | d + 1, _, _, _, hq, hx, hi =>
      let hdm := core_uDivMod hq hi
      (core_uAddMod hq (core_snd_of hdm)
        (core_uMulMod hq hx (core_bfnwEvalPolyModRec d hq hx (core_fst_of hdm)))).of_eq fun _ => rfl

private theorem bfnwEvalPolyModRec_eq_evalZModPoly : ∀ (d q : Nat), 0 < q → ∀ (xVal : ZMod q) (idx : Nat),
    bfnwEvalPolyModRec d (List.replicate q true) (List.replicate xVal.val true) (List.replicate idx true) =
      List.replicate (evalZModPoly (polyCoeffsOfNat q d idx) xVal).val true
  | 0, q, hq, _, _ => by
      have : NeZero q := ⟨Nat.ne_of_gt hq⟩
      simp [bfnwEvalPolyModRec, polyCoeffsOfNat, evalZModPoly]
  | d + 1, q, hq, xVal, idx => by
      have : NeZero q := ⟨Nat.ne_of_gt hq⟩; have hdm := uDivMod_eq hq (idx := idx)
      dsimp only [bfnwEvalPolyModRec, polyCoeffsOfNat, evalZModPoly]
      rw [hdm.1, hdm.2, bfnwEvalPolyModRec_eq_evalZModPoly d q hq xVal (idx / q)]
      have hmod : idx % q = (((idx % q : Nat) : ZMod q)).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hq)]
      rw [zmod_uMulMod_eq hq xVal _]
      conv_lhs => rw [hmod, zmod_uAddMod_eq hq ((idx % q : Nat) : ZMod q) _]

private def bfnwEvalVecStep (k : Nat) (tw xW rV : Word) : Word :=
  let qW := fstWord tw; let iW := fstWord (sndWord tw); let zW := sndWord (sndWord tw)
  let pW := repeatBlockW xW qW ++ bfnwEvalPolyModRec (2 * k) qW xW iW
  (sndWord (splitChunkW pW zW)).headD false :: rV

private theorem core_bfnwEvalVecStep (k : Nat) :
    CorePolyTimeFn (fun p => bfnwEvalVecStep k (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
  let tw := core_fst; let xW := core_fst_of core_snd; let rV := core_snd_of core_snd
  let qW := core_fst_of tw; let iW := core_fst_of (core_snd_of tw); let zW := core_snd_of (core_snd_of tw)
  let pW := core_append (core_repeatBlockW xW qW) (core_bfnwEvalPolyModRec (2 * k) qW xW iW)
  (core_ite_bool (core_headBool_of (core_snd_of (core_splitChunkW pW zW)))
    (core_consBit_of rV true) (core_consBit_of rV false)).of_eq fun _ => by
    dsimp only [bfnwEvalVecStep]; cases (sndWord (splitChunkW _ _)).headD false <;> rfl

private theorem bfnwEvalVecStep_pair (k : Nat) (qW iW zW xW rV : Word) :
    bfnwEvalVecStep k (pairWord qW (pairWord iW zW)) xW rV =
      (sndWord (splitChunkW (repeatBlockW xW qW ++ bfnwEvalPolyModRec (2 * k) qW xW iW) zW)).headD false :: rV := by
  simp only [bfnwEvalVecStep, fstWord_pairWord, sndWord_pairWord]

private def bfnwEvalBody (gProg : PNP.BinaryMachine.Program) (k : Nat) (arg : Word) : Word :=
  let pkt := fstWord arg
  let ef := sndWord arg
  let p0 := pkt.tail.tail
  let qW := fstWord p0
  let jW := fstWord (sndWord (sndWord p0))
  let sW := sndWord (sndWord (sndWord p0))
  let tw := pairWord qW (pairWord jW sW)
  let vW := ((List.range qW.length).foldl (fun rV x => bfnwEvalVecStep k tw (List.replicate x true) rV) []).reverse
  [true, (evalBMCodeBounded ef.tail.length 0 (encBMProg gProg) (false :: false :: vW)).headD false]

private theorem core_bfnwEvalBody (gProg : PNP.BinaryMachine.Program) (k : Nat) :
    CorePolyTimeFn (bfnwEvalBody gProg k) := by
  let pkt := core_fst
  let ef := core_snd
  let p0 := core_tailW_of (core_tailW_of pkt)
  let qW := core_fst_of p0
  let jW := core_fst_of (core_snd_of (core_snd_of p0))
  let sW := core_snd_of (core_snd_of (core_snd_of p0))
  have hloop : CorePolyTimeFn (fun tw =>
      (List.range (fstWord tw).length).foldl
        (fun rV x => bfnwEvalVecStep k tw (List.replicate x true) rV) []) :=
    core_boundedIndexFold core_fst (core_const []) (core_bfnwEvalVecStep k)
      (fun tw x rV => rV.length = x ∧ x ≤ (fstWord tw).length) 1 1
      (fun _ => ⟨rfl, Nat.zero_le _⟩)
      (fun _ _ _ hx ⟨hr, _⟩ => ⟨by simp [bfnwEvalVecStep, hr], hx⟩)
      (fun tw _ rV ⟨hr, hle⟩ => by have := fstWord_length_le tw; rw [pow_one]; omega)
  let hv := core_revW_of (core_comp hloop (core_pair qW (core_pair jW sW)))
  have hbit := core_headBool_of (core_evalBMCodeBounded (core_const (encBMProg gProg))
    (core_consBit_of (core_consBit_of hv false) false) (core_tailW_of ef) 0)
  exact (core_consBit_of (core_ite_bool hbit (core_const [true]) (core_const [false])) true).of_eq fun _ => by
    dsimp only [bfnwEvalBody]
    rw [fstWord_pairWord]
    cases (evalBMCodeBounded _ 0 (encBMProg gProg) _).headD false <;> rfl

private theorem bfnwEvalBody_eq {g : (m : Nat) → (Fin m → Bool) → Bool} {cG : Nat}
    (wG : ClockedExpFamily g cG) {k q m j : Nat} (hk : 1 ≤ k) (hq : Nat.Prime q)
    (hm : m ≤ q ^ (2 * k)) (hj : j < m) (s : Fin (q ^ 2) → Bool) :
    let pkt := encodeSubexpGenQuery q m j (vecToList s)
    let ef := List.replicate (2 ^ (cG * (q + 1))) true
    bfnwEvalBody wG.prog k (pairWord pkt ef) =
      [true, bfnwGen q (2 * k - 1) hq (g q) (by rwa [show 2 * k - 1 + 1 = 2 * k by omega])
        s ⟨j, hj⟩] := by
  have : NeZero q := ⟨Nat.ne_of_gt hq.pos⟩
  have h2k : 2 * k - 1 + 1 = 2 * k := by omega
  have hj_pow : j < q ^ (2 * k - 1 + 1) := by rw [h2k]; exact lt_of_lt_of_le hj hm
  dsimp only [bfnwEvalBody]
  rw [fstWord_pairWord, sndWord_pairWord]
  have hp0 : (encodeSubexpGenQuery q m j (vecToList s)).tail.tail =
      pairWord (List.replicate q true)
        (pairWord (List.replicate m true) (pairWord (List.replicate j true) (vecToList s))) := rfl
  simp only [hp0, fstWord_pairWord, sndWord_pairWord]
  set qW := List.replicate q true; set jW := List.replicate j true
  set sW := vecToList s
  set tw := pairWord qW (pairWord jW sW)
  have hgen : ∀ (t : Nat) (htq : t ≤ q),
      let rV := (List.range t).foldl (fun rV x => bfnwEvalVecStep k tw (List.replicate x true) rV) []
      rV.length = t ∧ ∀ (x : Nat) (hx : x < t),
        rV.reverse.getD x false = s (pairToFinSq ⟨x, Nat.lt_of_lt_of_le hx htq⟩
          ⟨(evalZModPoly (polyCoeffsOfNat q (2 * k) j) (x : ZMod q)).val, ZMod.val_lt _⟩) := by
    intro t; induction t with
    | zero => intro _; exact ⟨rfl, fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
    | succ t ih =>
        intro hle; obtain ⟨hr, hget⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [tw]; rw [bfnwEvalVecStep_pair k qW jW sW]
        have hx_val : t = (t : ZMod q).val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hp_spec : bfnwEvalPolyModRec (2 * k) qW (List.replicate t true) jW =
            List.replicate (evalZModPoly (polyCoeffsOfNat q (2 * k) j) (t : ZMod q)).val true := by
          dsimp only [qW, jW]; conv_lhs => rw [hx_val]
          exact bfnwEvalPolyModRec_eq_evalZModPoly (2 * k) q hq.pos (t : ZMod q) j
        set pW := repeatBlockW (List.replicate t true) qW ++ bfnwEvalPolyModRec (2 * k) qW (List.replicate t true) jW
        have hrep_len : (repeatBlockW (List.replicate t true) qW).length = t * q := by
          have := congrArg List.length
            (PNP.ClockedOS17AndCLORS23PseudodetRepairBase.repeatBlockW_replicate
              (List.replicate t true) true q)
          simpa [qW] using this
        have hplen : pW.length =
            (pairToFinSq ⟨t, by omega⟩
              ⟨(evalZModPoly (polyCoeffsOfNat q (2 * k) j) (t : ZMod q)).val, ZMod.val_lt _⟩).val := by
          simp [pW, hrep_len, hp_spec, pairToFinSq]
        have hbit : (sndWord (splitChunkW pW sW)).headD false =
            s (pairToFinSq ⟨t, by omega⟩
              ⟨(evalZModPoly (polyCoeffsOfNat q (2 * k) j) (t : ZMod q)).val, ZMod.val_lt _⟩) := by
          rw [splitChunkW_eq, sndWord_pairWord, List.headD_eq_head?, List.head?_drop,
            show sW = List.ofFn s from rfl, List.getElem?_ofFn, hplen]
          simp
        have hcons_len :
            ((sndWord (splitChunkW pW sW)).headD false ::
              (List.range t).foldl (fun rV x => bfnwEvalVecStep k tw (List.replicate x true) rV) []).length =
              t + 1 := by
          rw [List.length_cons, hr]
        refine ⟨hcons_len, fun x hx => ?_⟩; rw [List.reverse_cons, List.getD_eq_getElem?_getD]
        by_cases hxl : x < t
        · rw [List.getElem?_append_left (by rw [List.length_reverse]; exact hxl.trans_le hr.symm.le)]
          simpa [tw, List.getD_eq_getElem?_getD] using hget x hxl
        · obtain rfl : x = t := by omega
          have hrev_len : ((List.range x).foldl
              (fun rV x => bfnwEvalVecStep k (pairWord qW (pairWord jW sW))
                (List.replicate x true) rV) []).reverse.length = x := by
            rw [List.length_reverse]; exact hr
          rw [List.getElem?_append_right hrev_len.le, hrev_len, Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
          exact hbit
  obtain ⟨hrlen, hrget⟩ := hgen q le_rfl
  have hrev_eq : ((List.range qW.length).foldl
      (fun rV x => bfnwEvalVecStep k tw (List.replicate x true) rV) []).reverse =
      vecToList (restrictBit (ℓ := q) (bfnwDesign q (2 * k - 1) hq ⟨j, hj_pow⟩) s) := by
    dsimp only [qW, vecToList]; rw [List.length_replicate]
    apply List.ext_getElem (by simp [hrlen]); intro x hx1 _; simp only [List.length_reverse, hrlen] at hx1
    have hg := hrget x hx1
    have hidx : x < (List.reverse (List.foldl (fun rV x => bfnwEvalVecStep k tw (List.replicate x true) rV) []
        (List.range q))).length := by rw [List.length_reverse, hrlen]; exact hx1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hg
    rw [hg, List.getElem_ofFn]; dsimp only [restrictBit]
    rw [finsetElems_bfnwDesign_eq hq ⟨j, hj_pow⟩, List.getElem?_ofFn]
    simp only [hx1, ↓reduceDIte, h2k]
  rw [hrev_eq]
  have hev : evalBMCodeBounded (List.replicate (2 ^ (cG * (q + 1))) true).tail.length 0
      (encBMProg wG.prog)
      (false :: false :: vecToList
        (restrictBit (ℓ := q) (bfnwDesign q (2 * k - 1) hq ⟨j, hj_pow⟩) s)) =
      [g q (restrictBit (bfnwDesign q (2 * k - 1) hq ⟨j, hj_pow⟩) s)] := by
    rw [List.length_tail, List.length_replicate, evalBMCodeBounded_d0_eq _ _ Nat.one_le_two_pow, wG.spec]
    rfl
  rw [hev]
  dsimp only [bfnwGen, nwGen, truncDesign]
  rfl

private theorem bfnwEvalBody_decode (gProg : PNP.BinaryMachine.Program) (k : Nat) (arg : Word) :
    decodeGenBit (bfnwEvalBody gProg k arg) = some ((bfnwEvalBody gProg k arg).getD 1 false) := rfl

/-- Physical uniform subexponential generator (`clockedBFNWGen`) compiled onto a single
`BinaryMachine.Program` for any `ClockedExpFamily g cG` and root parameter `k ≥ 1`. -/
noncomputable def clockedBFNWGen (k : Nat) (hk : 1 ≤ k) {g : (q : Nat) → (Fin q → Bool) → Bool}
    {cG : Nat} (wG : ClockedExpFamily g cG) : ClockedUniformSubexpGen k :=
  let wBody := Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_bfnwEvalBody wG.prog k))
  let A := max (2 * k + 1) (cG + 1)
  { prog := composeSProgBM (compileRProg (bfnwExpClockR cG)) wBody.prog
    timeC := (wBody.deg + 3) * (A + 7) + 1
    timeCoeff := 16 * 16 * 153 * 600 * (cG + 220) + wBody.coeff * 2 ^ (7 * wBody.deg) + 1
    timeCoeff_pos := by omega
    gen := fun q m _ hm s j =>
      if hq : Nat.Prime q then
        bfnwGen q (2 * k - 1) hq (g q) (by rwa [show 2 * k - 1 + 1 = 2 * k by omega]) s j
      else
        (bfnwEvalBody wG.prog k
          (pairWord (encodeSubexpGenQuery q m j.val (vecToList s))
            (List.replicate (2 ^ (cG * (q + 1))) true))).getD 1 false
    spec := fun q m hm1 hm j s => by
      dsimp only
      let pkt := encodeSubexpGenQuery q m j.val (vecToList s)
      let ef := List.replicate (2 ^ (cG * (q + 1))) true
      have hq1 : 1 ≤ q := by
        by_contra hlt
        have hq0 : q = 0 := by omega
        subst hq0
        have : 0 ^ (2 * k) = 0 := Nat.zero_pow (by omega)
        omega
      have hq_sq_ge : q + 1 ≤ q ^ 2 + 1 := by
        have : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
        omega
      have hA_cG : cG * (q + 1) ≤ A * (q ^ 2 + 1) := by
        have h1 : cG ≤ A := le_trans (Nat.le_succ cG) (le_max_right _ _)
        exact Nat.mul_le_mul h1 hq_sq_ge
      have hA_k : 2 * k + 1 ≤ A := le_max_left _ _
      set P := 2 ^ (A * (q ^ 2 + 1))
      have hpkt_len : pkt.length + 1 ≤ 32 * P := by
        refine le_trans (encodeSubexpGenQuery_length_bound k q m j.val hm j.isLt (vecToList_length s)) ?_
        exact Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_right _ hA_k))
      have hef_len : ef.length ≤ P := by
        rw [List.length_replicate]
        exact Nat.pow_le_pow_right (by decide) hA_cG
      have hpow_1 : 1 ≤ P := Nat.one_le_two_pow
      have hpair_len : (pairWord pkt ef).length + 1 ≤ 128 * P := by
        rw [pairWord_length]
        omega
      obtain ⟨T, M, s', hsr, hs0, hsrest, hT, hM⟩ := bfnwExpClockR_run cG q
        (pairWord (List.replicate m true) (pairWord (List.replicate j.val true) (vecToList s)))
      have hpkt_def : pkt = false :: false :: pairWord (List.replicate q true)
          (pairWord (List.replicate m true) (pairWord (List.replicate j.val true) (vecToList s))) := rfl
      rw [← hpkt_def] at hT hM
      have hbody := evalTransducer_composeSProgBM (compileRProg (bfnwExpClockR cG)) wBody.prog
        hsr hs0 hsrest (wBody.spec (pairWord pkt ef))
      have hc_le : 2 ^ (cG * (q + 1)) ≤ P := Nat.pow_le_pow_right (by decide) hA_cG
      have hcG_le : cG ≤ cG * P := Nat.le_mul_of_pos_right cG hpow_1
      have hP1 : 6 * pkt.length + cG + 4 * 2 ^ (cG * (q + 1)) + 21 ≤ (cG + 220) * P := by
        rw [Nat.add_mul]
        omega
      have hP2 : 4 * pkt.length + 5 * 2 ^ (cG * (q + 1)) + 10 ≤ 153 * P := by omega
      have hT_bd : T ≤ 16 * (cG + 220) * 153 * (P * P) := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hP1) hP2
        calc T ≤ 16 * (6 * pkt.length + cG + 4 * 2 ^ (cG * (q + 1)) + 21) *
              (4 * pkt.length + 5 * 2 ^ (cG * (q + 1)) + 10) := hT
          _ ≤ 16 * ((cG + 220) * P) * (153 * P) := hmul
          _ = 16 * (cG + 220) * 153 * (P * P) := by ring
      have hM_bd : M + (9 + 1) + 1 ≤ 600 * P := by omega
      have hP3_big : P * P * P ≤ 2 ^ (((wBody.deg + 3) * (A + 7) + 1) * (q ^ 2 + 1)) := by
        dsimp only [P]
        rw [← pow_add, ← pow_add, ← Nat.add_mul, ← Nat.add_mul]
        have hlin : A + A + A ≤ (wBody.deg + 3) * (A + 7) + 1 := by nlinarith
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hlin)
      have hTM_bd : 16 * T * (M + (9 + 1) + 1) ≤
          16 * 16 * 153 * 600 * (cG + 220) * 2 ^ (((wBody.deg + 3) * (A + 7) + 1) * (q ^ 2 + 1)) := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hT_bd) hM_bd
        calc 16 * T * (M + (9 + 1) + 1)
            ≤ 16 * (16 * (cG + 220) * 153 * (P * P)) * (600 * P) := hmul
          _ = 16 * 16 * 153 * 600 * (cG + 220) * (P * P * P) := by ring
          _ ≤ 16 * 16 * 153 * 600 * (cG + 220) *
                2 ^ (((wBody.deg + 3) * (A + 7) + 1) * (q ^ 2 + 1)) :=
              Nat.mul_le_mul_left _ hP3_big
      have hB_bd : wBody.coeff * ((pairWord pkt ef).length + 1) ^ wBody.deg ≤
          wBody.coeff * 2 ^ (7 * wBody.deg) * 2 ^ (((wBody.deg + 3) * (A + 7) + 1) * (q ^ 2 + 1)) := by
        have hpow_d := Nat.pow_le_pow_left hpair_len wBody.deg
        rw [show 128 = 2 ^ 7 by rfl, Nat.mul_pow, ← Nat.pow_mul] at hpow_d
        have hmul := Nat.mul_le_mul_left wBody.coeff hpow_d
        have hpow_big : P ^ wBody.deg ≤ 2 ^ (((wBody.deg + 3) * (A + 7) + 1) * (q ^ 2 + 1)) := by
          dsimp only [P]
          rw [← pow_mul, Nat.mul_right_comm A (q ^ 2 + 1) wBody.deg]
          have hlin : A * wBody.deg ≤ (wBody.deg + 3) * (A + 7) + 1 := by nlinarith
          exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hlin)
        calc wBody.coeff * ((pairWord pkt ef).length + 1) ^ wBody.deg
            ≤ wBody.coeff * (2 ^ (7 * wBody.deg) * P ^ wBody.deg) := hmul
          _ = wBody.coeff * 2 ^ (7 * wBody.deg) * P ^ wBody.deg := by ring
          _ ≤ wBody.coeff * 2 ^ (7 * wBody.deg) *
                2 ^ (((wBody.deg + 3) * (A + 7) + 1) * (q ^ 2 + 1)) :=
              Nat.mul_le_mul_left _ hpow_big
      have hfuel_tot : 16 * T * (M + (9 + 1) + 1) +
            wBody.coeff * ((pairWord pkt ef).length + 1) ^ wBody.deg ≤
          (16 * 16 * 153 * 600 * (cG + 220) + wBody.coeff * 2 ^ (7 * wBody.deg) + 1) *
            2 ^ (((wBody.deg + 3) * (A + 7) + 1) * (q ^ 2 + 1)) := by
        set Q := 2 ^ (((wBody.deg + 3) * (A + 7) + 1) * (q ^ 2 + 1))
        have hmul1 : (16 * 16 * 153 * 600 * (cG + 220) + wBody.coeff * 2 ^ (7 * wBody.deg)) * Q ≤
            (16 * 16 * 153 * 600 * (cG + 220) + wBody.coeff * 2 ^ (7 * wBody.deg) + 1) * Q :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        rw [Nat.add_mul] at hmul1
        omega
      have hfin := evalTransducer_mono_fuel hfuel_tot hbody
      change evalTransducer (composeSProgBM (compileRProg (bfnwExpClockR cG)) wBody.prog) pkt
          ((16 * 16 * 153 * 600 * (cG + 220) + wBody.coeff * 2 ^ (7 * wBody.deg) + 1) *
            2 ^ (((wBody.deg + 3) * (A + 7) + 1) * (q ^ 2 + 1))) =
        some (bfnwEvalBody wG.prog k (pairWord pkt ef)) at hfin
      rw [hfin]
      by_cases hq : Nat.Prime q
      · simp only [hq, ↓reduceDIte]
        have heq := bfnwEvalBody_eq wG hk hq hm j.isLt s
        dsimp only [pkt, ef] at heq ⊢
        rw [heq]
        rfl
      · simp only [hq, ↓reduceDIte, Option.bind_some]
        exact bfnwEvalBody_decode wG.prog k (pairWord pkt ef) }

/-- **Re-Anchored `BFNW '93` Infinitely-Often Subexponential Derandomization
(`clocked_bfnw_io_subexp_derandomization`):**
For `k ≥ 1`, any `ClockedExpFamily g cG` that satisfies `BFNWHardAt k sz q (g q)` at infinitely
many primes `q` yields `ClockedIoSubexpDerandomizes k sz` backed by the single physical uniform
generator `clockedBFNWGen k hk wG`. -/
theorem clocked_bfnw_io_subexp_derandomization (k : Nat) (hk : 1 ≤ k) (sz : Nat → Nat)
    (g : (q : Nat) → (Fin q → Bool) → Bool) {cG : Nat} (wG : ClockedExpFamily g cG)
    (hHard : ∀ q₀ : Nat, ∃ q : Nat, q₀ ≤ q ∧ q.Prime ∧ BFNWHardAt k sz q (g q)) :
    ClockedIoSubexpDerandomizes k sz := by
  refine ⟨clockedBFNWGen k hk wG, fun q₀ => ?_⟩
  obtain ⟨q, hq₀, hq, hHq⟩ := hHard q₀
  refine ⟨q, hq₀, bfnw_seed_pow q k, fun m hm1 hm => ?_⟩
  have ha : 2 * k - 1 + 1 = 2 * k := by omega
  have hgen_eq : (clockedBFNWGen k hk wG).gen q m hm1 hm =
      bfnwGen q (2 * k - 1) hq (g q) (by rw [ha]; exact hm) := by
    funext s j
    dsimp only [clockedBFNWGen]
    simp [hq]
  intro n C prom L hCsz hBPP x hx
  rw [hgen_eq]
  have hHq' : IsAvgCaseHardB2 q (sz (q ^ (2 * k)) + 3 * q ^ (2 * k - 1 + 1) * 2 ^ (2 * k - 1))
      (6 * q ^ (2 * k - 1 + 1)) (g q) := by
    rw [ha]; exact hHq
  exact bfnw_derandomizes_bpp_of_max hq hm1 (by rw [ha]; exact hm) hHq' hCsz hBPP x hx

/-- **All-Roots Re-Anchored `BFNW '93` Uniform Subexponential Derandomization
(`clocked_bfnw_io_subexp_all_roots`):**
Simultaneous `ClockedIoSubexpDerandomizes k (sz k)` across all roots `k ≥ 1`. -/
theorem clocked_bfnw_io_subexp_all_roots (sz : Nat → Nat → Nat)
    (g : (k : Nat) → 1 ≤ k → (q : Nat) → (Fin q → Bool) → Bool) (cG : Nat → Nat)
    (wG : ∀ k (hk : 1 ≤ k), ClockedExpFamily (g k hk) (cG k))
    (hHard : ∀ k (hk : 1 ≤ k), ∀ q₀ : Nat, ∃ q : Nat, q₀ ≤ q ∧ q.Prime ∧ BFNWHardAt k (sz k) q (g k hk q)) :
    ∀ k, 1 ≤ k → ClockedIoSubexpDerandomizes k (sz k) :=
  fun k hk => clocked_bfnw_io_subexp_derandomization k hk (sz k) (g k hk) (wG k hk) (hHard k hk)

/-- **Clocked Worst-Case implies Clocked Average-Case Subexponential Derandomization
(`clocked_ioSubexp_implies_heurIoSubexp`):**
Preserves the `BinaryMachine.Program` uniform generator witness from
`ClockedIoSubexpDerandomizes` into `ClockedHeurIoSubexpDerandBPP`. -/
theorem clocked_ioSubexp_implies_heurIoSubexp {k : Nat} {sz : Nat → Nat}
    (hWorst : ClockedIoSubexpDerandomizes k sz) :
    ClockedHeurIoSubexpDerandBPP k sz := by
  obtain ⟨G, hG⟩ := hWorst
  refine ⟨G, fun q₀ => ?_⟩
  obtain ⟨q, hq₀, hpow, hGspec⟩ := hG q₀
  refine ⟨q, hq₀, hpow, fun m hm1 hm n r invEps D C L hCsz hBPP => ?_⟩
  exact avgErrAtMost_of_worst_case D (fun x => hGspec m hm1 hm n C (fun _ => True) L hCsz hBPP x trivial) invEps

/-- Specialized sampler-family form of `clocked_ioSubexp_implies_heurIoSubexp` over
`ClockedUniformSamplerFamily`. -/
theorem clocked_ioSubexp_implies_heurIoSubexp_samplers {k : Nat} {sz : Nat → Nat}
    (hWorst : ClockedIoSubexpDerandomizes k sz) :
    ClockedHeurIoSubexpOverSamplers k sz := by
  obtain ⟨G, hG⟩ := clocked_ioSubexp_implies_heurIoSubexp hWorst
  exact ⟨G, fun q₀ => let ⟨q, hq₀, hpow, hspec⟩ := hG q₀;
    ⟨q, hq₀, hpow, fun m hm1 hm n invEps F C L hCsz hBPP =>
      hspec m hm1 hm n (F.coins n) invEps (F.sampler n).toDist C L hCsz hBPP⟩⟩

/-- **Re-Anchored `IW '01` Uniform Complexity World (`ClockedIW01ComplexityWorld k sz`):**
Replaces legacy unclocked `BPPInIoSubexp` and `BPPInHeurIoSubexp` directly with
`ClockedIoSubexpDerandomizes k sz` and `ClockedHeurIoSubexpDerandBPP k sz` backed by physical
`BinaryMachine.Program` uniform generators. -/
structure ClockedIW01ComplexityWorld (k : Nat) (sz : Nat → Nat) where
  InEXP : (Word → Bool) → Prop
  InPSPACE : (Word → Bool) → Prop
  InMA : (Word → Bool) → Prop
  InBPP : (Word → Bool) → Prop
  InNonUniformPPoly : (Word → Bool) → Prop
  bfnw_exp_in_ppoly_implies_ma :
    (∀ L, InEXP L → InNonUniformPPoly L) → (∀ L, InEXP L → InMA L)
  ma_subset_pspace : ∀ L, InMA L → InPSPACE L
  exp_not_in_ppoly_implies_clocked_io_subexp :
    (∃ L, InEXP L ∧ ¬ InNonUniformPPoly L) → ClockedIoSubexpDerandomizes k sz
  pspace_dsr_rsr_dichotomy :
    (∀ L, InPSPACE L → InBPP L) ∨ ClockedHeurIoSubexpDerandBPP k sz

/-- Forgetful conversion from `ClockedIW01ComplexityWorld k sz` to `IW01ComplexityWorld`. -/
def ClockedIW01ComplexityWorld.toLegacy {k : Nat} {sz : Nat → Nat}
    (W : ClockedIW01ComplexityWorld k sz) : IW01ComplexityWorld where
  InEXP := W.InEXP
  InPSPACE := W.InPSPACE
  InMA := W.InMA
  InBPP := W.InBPP
  InNonUniformPPoly := W.InNonUniformPPoly
  BPPInIoSubexp := ClockedIoSubexpDerandomizes k sz
  BPPInHeurIoSubexp := ClockedHeurIoSubexpDerandBPP k sz
  bfnw_exp_in_ppoly_implies_ma := W.bfnw_exp_in_ppoly_implies_ma
  ma_subset_pspace := W.ma_subset_pspace
  exp_not_in_ppoly_implies_io_subexp := W.exp_not_in_ppoly_implies_clocked_io_subexp
  io_subexp_implies_heur_io_subexp := clocked_ioSubexp_implies_heurIoSubexp
  pspace_dsr_rsr_dichotomy := W.pspace_dsr_rsr_dichotomy

/-- **Re-Anchored `IW '01` Win-Win Case Split (`clocked_iw01_win_win_case_split`):**
Separates `EXP ⊄ P/poly` (`ClockedIoSubexpDerandomizes k sz` & `ClockedHeurIoSubexpDerandBPP k sz`)
from `EXP ⊆ P/poly ⇒ EXP ⊆ PSPACE` (`(∀ L, EXP L → BPP L) ∨ ClockedHeurIoSubexpDerandBPP k sz`). -/
theorem clocked_iw01_win_win_case_split {k : Nat} {sz : Nat → Nat}
    (W : ClockedIW01ComplexityWorld k sz) :
    ((∃ L, W.InEXP L ∧ ¬ W.InNonUniformPPoly L) →
      ClockedIoSubexpDerandomizes k sz ∧ ClockedHeurIoSubexpDerandBPP k sz) ∧
    ((∀ L, W.InEXP L → W.InNonUniformPPoly L) →
      (∀ L, W.InEXP L → W.InPSPACE L) ∧
      ((∀ L, W.InEXP L → W.InBPP L) ∨ ClockedHeurIoSubexpDerandBPP k sz)) :=
  iw01_win_win_case_split W.toLegacy

/-- **Re-Anchored `IW '01` Headline Theorem 1.1 (`clocked_iw01_bpp_neq_exp_implies_avg_subexp_derand`):**
In any `ClockedIW01ComplexityWorld k sz`, `BPP ≠ EXP` implies genuinely clocked
`ClockedHeurIoSubexpDerandBPP k sz` backed by a `ClockedUniformSubexpGen k`. -/
theorem clocked_iw01_bpp_neq_exp_implies_avg_subexp_derand {k : Nat} {sz : Nat → Nat}
    (W : ClockedIW01ComplexityWorld k sz)
    (hSep : ∃ L : Word → Bool, W.InEXP L ∧ ¬ W.InBPP L) :
    ClockedHeurIoSubexpDerandBPP k sz :=
  iw01_bpp_neq_exp_implies_avg_subexp_derand W.toLegacy hSep

/-- **Contrapositive Collapse (`clocked_iw01_no_avg_subexp_implies_exp_eq_bpp`):**
Failure of `ClockedHeurIoSubexpDerandBPP k sz` forces `EXP ⊆ BPP`, `EXP ⊆ P/poly`, `EXP ⊆ MA`,
and `EXP ⊆ PSPACE`. -/
theorem clocked_iw01_no_avg_subexp_implies_exp_eq_bpp {k : Nat} {sz : Nat → Nat}
    (W : ClockedIW01ComplexityWorld k sz) (hNo : ¬ ClockedHeurIoSubexpDerandBPP k sz) :
    (∀ L, W.InEXP L → W.InBPP L) ∧
    (∀ L, W.InEXP L → W.InNonUniformPPoly L) ∧
    (∀ L, W.InEXP L → W.InMA L) ∧
    (∀ L, W.InEXP L → W.InPSPACE L) :=
  iw01_no_avg_subexp_implies_exp_eq_bpp W.toLegacy hNo

/-- **Re-Anchored Uniform vs. Non-Uniform Derandomization Contrast
(`clocked_iw01_uniform_vs_nonuniform_contrast`):**
Packages non-uniform NW worst-case derandomization, clocked `BFNW '93` (`ClockedExpFamily` +
`BFNWHardAt`), clocked `IW '01` (`ClockedIW01ComplexityWorld`), and the strict average-vs-worst
separation `avg_case_strictly_weaker_than_worst_case`. -/
theorem clocked_iw01_uniform_vs_nonuniform_contrast :
    (∀ {n m d ℓ a s : Nat} (_hm : 1 ≤ m) {S : Fin m → Finset (Fin d)}
      (_hDes : IsNWDesign m d ℓ a S) {f : (Fin ℓ → Bool) → Bool},
      IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) f →
      ∀ {C : B2Circuit}, C.size ≤ s →
        ∀ {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool},
          IsPromiseBPPCircuit n m C prom L →
          ∀ x, prom x → derandBPP n d m (nwGen S f) C x = L x) ∧
    (∀ (k cG : Nat), 1 ≤ k → ∀ (sz : Nat → Nat) (g : (q : Nat) → (Fin q → Bool) → Bool),
      ClockedExpFamily g cG →
      (∀ q₀, ∃ q, q₀ ≤ q ∧ q.Prime ∧ BFNWHardAt k sz q (g q)) →
        ClockedHeurIoSubexpDerandBPP k sz) ∧
    (∀ {k : Nat} {sz : Nat → Nat} (W : ClockedIW01ComplexityWorld k sz),
      (∃ L : Word → Bool, W.InEXP L ∧ ¬ W.InBPP L) → ClockedHeurIoSubexpDerandBPP k sz) ∧
    (∀ n : Nat, ∃ f g : (Fin n → Bool) → Bool,
      AvgErrAtMost (uniformDist n) f g (2 ^ n) ∧ ∃ x, f x ≠ g x) :=
  ⟨fun {_n _m _d _ℓ _a _s} hm {_S} hDes {_f} hHard {_C} hCsz {_prom _L} hBPP =>
     nw_hardness_derandomizes_circuit_bpp hm hDes hHard hCsz hBPP,
   fun k _ hk sz g wG hHard =>
     clocked_ioSubexp_implies_heurIoSubexp (clocked_bfnw_io_subexp_derandomization k hk sz g wG hHard),
   fun W hSep => clocked_iw01_bpp_neq_exp_implies_avg_subexp_derand W hSep,
   avg_case_strictly_weaker_than_worst_case⟩

/-- **Stage 2c BFNW Dichotomy Upgrade (`stage2fB_upgrades_stage2c_bfnw_dichotomy`):**
Upgrades Stage 2c (`ClockedBFNWPublishableProofsRepairCore.clocked_bfnw_main_dichotomy`) under an
explicit `ClockedExpFamily A.g cG` uniform exponential-time clock from legacy unclocked
`IoSubexpDerandomizes k sz` to genuinely clocked `ClockedIoSubexpDerandomizes k sz` (paired with
`ClockedUniformSubexpGen k`). -/
theorem stage2fB_upgrades_stage2c_bfnw_dichotomy
    {EXP : (Word → Bool) → Prop} (H : ClockedHasExpCompleteChecker EXP)
    {k : Nat} (hk : 1 ≤ k) {sz : Nat → Nat} {c e cG : Nat}
    (A : BFNWAmplifier H.L k sz (fun m => c * (m + 1) ^ e))
    (wG : ClockedExpFamily A.g cG) :
    (∀ K : Word → Bool, EXP K → ClockedInCircuitMA K) ∨
      ClockedIoSubexpDerandomizes k sz := by
  by_cases h : SizeAE H.L (fun m => c * (m + 1) ^ e)
  · exact Or.inl (clocked_complete_in_ppoly_implies_class_in_ma H h)
  · refine Or.inr (clocked_bfnw_io_subexp_derandomization k hk sz A.g wG fun q₀ => ?_)
    obtain ⟨m, hm₀, hm⟩ : ∃ m, q₀ ≤ m ∧ ¬ PNP.NearMaxCircuitAndLinearBounds.HasB2Size H.L m
        (c * (m + 1) ^ e) := by
      by_contra hall
      exact h ⟨q₀, fun m hm => by
        by_contra hnot
        exact hall ⟨m, hm, hnot⟩⟩
    refine ⟨A.len m, le_trans hm₀ (A.le_len m), A.len_prime m, ?_⟩
    by_contra hnot
    exact hm (A.reconstruct m hnot)

/-- **All-Roots Stage 2c BFNW Dichotomy Upgrade (`stage2fB_upgrades_stage2c_bfnw_dichotomy_all_roots`):**
Upgrades `clocked_bfnw_main_dichotomy_all_roots` cleanly to `ClockedIoSubexpDerandomizes`. -/
theorem stage2fB_upgrades_stage2c_bfnw_dichotomy_all_roots
    {EXP : (Word → Bool) → Prop} (H : ClockedHasExpCompleteChecker EXP)
    (sz : Nat → Nat → Nat) (c e cG : Nat → Nat)
    (A : ∀ k, 1 ≤ k → BFNWAmplifier H.L k (sz k) (fun m => c k * (m + 1) ^ e k))
    (wG : ∀ k (hk : 1 ≤ k), ClockedExpFamily (A k hk).g (cG k)) :
    (∀ K : Word → Bool, EXP K → ClockedInCircuitMA K) ∨
      ∀ k, 1 ≤ k → ClockedIoSubexpDerandomizes k (sz k) := by
  by_cases hMA : ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K
  · exact Or.inl hMA
  · refine Or.inr fun k hk => ?_
    rcases stage2fB_upgrades_stage2c_bfnw_dichotomy H hk (A k hk) (wG k hk) with h | h
    · exact absurd h hMA
    · exact h

/-- **Stage 2c Non-MA Contrapositive Upgrade (`stage2fB_upgrades_stage2c_not_ma_implies_clocked_io_subexp`):**
Under `EXP ⊄ ClockedInCircuitMA` (shown non-vacuous in Stage 2c via
`bfnw_clocked_not_ma_premise_inhabited`), yields BOTH `ClockedIoSubexpDerandomizes` and
`ClockedHeurIoSubexpDerandBPP` across all roots `k ≥ 1`. -/
theorem stage2fB_upgrades_stage2c_not_ma_implies_clocked_io_subexp
    {EXP : (Word → Bool) → Prop} (H : ClockedHasExpCompleteChecker EXP)
    (sz : Nat → Nat → Nat) (c e cG : Nat → Nat)
    (A : ∀ k, 1 ≤ k → BFNWAmplifier H.L k (sz k) (fun m => c k * (m + 1) ^ e k))
    (wG : ∀ k (hk : 1 ≤ k), ClockedExpFamily (A k hk).g (cG k))
    (hnot : ¬ ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K) :
    (∀ k, 1 ≤ k → ClockedIoSubexpDerandomizes k (sz k)) ∧
    (∀ k, 1 ≤ k → ClockedHeurIoSubexpDerandBPP k (sz k)) := by
  rcases stage2fB_upgrades_stage2c_bfnw_dichotomy_all_roots H sz c e cG A wG with h | h
  · exact absurd h hnot
  · exact ⟨h, fun k hk => clocked_ioSubexp_implies_heurIoSubexp (h k hk)⟩

end ReAnchoredAndStage2cUpgrade

end PNP.ClockedIW01BFNWUniformSubexpRepairCore

