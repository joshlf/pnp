/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CL23AvgCondMinEntropyAndEdgeROCore
import PNP.CL23SumsetROLBPLowerBoundTheorem
import PNP.CL23KakeyaRegROLBPHSGCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Linear Branching Programs, Rank-`r` Kakeya Hitting Sets, & Complexity-Barrier Atlas (`CL23`)

This module is the Peano-free and Peano-isolated synthesis uniting our complete formalization of
Eshan Chattopadhyay and Jyun-Jie Liao, *Hardness Against Linear Branching Programs and More*
(*CCC 2023*, LIPIcs Vol. 264, Art. 9, pp. 9:1–9:27,
`https://doi.org/10.4230/LIPIcs.CCC.2023.9`, ECCC `TR22-153`, covering `Sections 2, 3, 4.1, 5, 5.1`
and `Appendices A–C`, zero `import Mathlib.*` in this atlas module) with the repository's clocked
`BinaryMachine` transducer bridge (`HeytingFPBinaryBridge`) and all four classical and modern
proof- and circuit-complexity barriers:

1. **Executable `decide` Sanity & Concrete Counterexample Witnesses:**
   - Verifies `ce4` (`Appendix A Claim 49`): `IsCL23EdgeReadOnce ce4`, `¬ IsStronglyReadOnce ce4`,
     `¬ IsWeaklyReadOnce ce4`, and exact evaluation `ce4.eval ![b0, b1, b2] = b0 ^^ b1`.
   - Verifies explicit `klssHsgW` execution on `n = 4, r = 1` (`[false, true, false, true]`),
     `klssSepCNFFn 4 1` acceptance of `x = (true, true, false, false)` vs. vanishing on `klssHsgW`
     output, and the `9 / 16` vs. `0` non-regular width-3 CNF separation
     (`cl23_width3_nonreg_cnf_sep`).
   - Instantiates a concrete 4-atom rational `NZDist (Bool × Bool)` witness verifying sharp
     `1 · ε` pairwise independence (`cl23_appB_lemma52_exact`, `[F-CL23-3]`).
2. **Core `CL23` Information-Theoretic, Sumset, Directional-Affine, & Clocked `BinaryMachine`
   Certificates:**
   - Compiles `klssHsgW` to a physical polynomial-time 3-symbol clocked `BinaryMachine` transducer
     (`cl23_thm16_hsg_bm_cert : BMPolyTimeFn klssHsgW`), together with `Theorem 16`, `Theorem 18`,
     `Theorem 19`, `Corollary 47`, `Theorem 20` (`[F-CL23-4]`), and non-regular CNF separation.
   - Packages `Lemmas 24–25`, `Lemmas 27–28`, discrete ordered-sum `App C Lemma 53`, sign-fixed
     `Lemma 29` (`[P2-CL23-1]`), `App A Claims 48–49`, edge-cut `Lemma 30`, `Theorems 11 & 8`,
     `Lemma 31`, `Corollary 32`, repaired `Theorem 33` (`[F-CL23-1]`), unconditional cubic-trace
     `Corollary 35`, and sharp `App B Lemma 52` / `Theorem 51` (`1 · √ε`).
3. **Peano-Free Unconditional Atlas & Isolated Peano Grand Capstone:**
   - Unites all `CL23` lower bounds and hitting sets with `NaturalProofsBarrier`,
     `AlgebrizationBarrier`, and `PichVTC0AndVNC1Unprovability` completely free of
     `Entailment.Consistent Peano` (`cl23_peano_free_barriers_atlas`).
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to the
     final capstone `cl23_and_grand_barriers_peano_capstone` via
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CL23LinearBPRankKakeyaAtlas

open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore (vecZero vecXor vecZMod card_assignment)
open PNP.HHLAffineSubspaceFourierCore (LinearSubspace subspaceDim)
open PNP.NisanZuckermanExtractorCore (unifDist mapDist prodDist marginalFst marginalSnd tvDist
  l1Dist HasMaxProb HasMinEntropy twoUniversal_lhl_minEntropy)
open PNP.GPT22LinearBPAndAffineMixedCore (LinearBP LinearBP.size LinearBP.eval
  IsWeaklyReadOnce IsStronglyReadOnce)
open PNP.GPT22DirectionalAffineExtractorCore
  (IsDirectionalAffineExtractor cubicTraceDAE)
open PNP.GPT22AverageCaseAndRegularResXorCore (fnDist)
open PNP.Li23FlipFlopSumsetRamseyCore (SumsetDist IsSumsetExtractor)
open PNP.HeytingRefutationLattice (Word)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn BMPolyTimeFn coreWordExpr_to_bm_polyTimeFn)
open PNP.CL23AvgCondMinEntropyAndEdgeROCore
open PNP.CL23SumsetROLBPLowerBoundTheorem
open PNP.CL23KakeyaRegROLBPHSGCore

/-! ## Section 1: Executable `decide` Sanity & Concrete Counterexample Witnesses -/

section ConcreteWitnesses

private def ce4TestVec1 : Assignment 3 := ![true, false, true]
private def ce4TestVec2 : Assignment 3 := ![true, true, false]
private def klssTestSeed : Word := [true, true]
private def cnfPosVec : Assignment 4 := fun i => decide (i.val < 2)

/-- Concrete 4-atom distribution on `Bool × Bool` with marginals `(1/2, 1/2)` and
`XOR` bias `1/4` (`p = (3/8, 1/8, 1/8, 3/8)`), witnessing sharp `1 · ε` equivalence
(`CL23 Appendix B Lemma 52`). -/
def appBFourAtomDist : NZDist (Bool × Bool) where
  p
    | (false, false) => (3 : ℚ) / 8
    | (true, false) => (1 : ℚ) / 8
    | (false, true) => (1 : ℚ) / 8
    | (true, true) => (3 : ℚ) / 8
  nonneg x := by cases x with | mk a b => cases a <;> cases b <;> norm_num
  sum_one := by simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num

/-- **Executable `ce4` Sanity Witness (`CL23 Appendix A Claim 49`):**
Verifies concrete evaluations on 3-bit inputs alongside the full `IsCL23EdgeReadOnce ce4`,
`¬ IsStronglyReadOnce ce4`, and `¬ IsWeaklyReadOnce ce4` separation. -/
theorem cl23_ce4_sanity_witness :
    ce4.numInner = 4 ∧ ce4.numSinks = 2 ∧
    ce4.eval ce4TestVec1 = true ∧ ce4.eval ce4TestVec2 = false ∧
    IsCL23EdgeReadOnce ce4 ∧ ¬ IsStronglyReadOnce ce4 ∧ ¬ IsWeaklyReadOnce ce4 := by
  have h49 := cl23_appA_claim49_separation
  have he1 : ce4.eval ce4TestVec1 = true := by rw [h49.2.2.1]; decide
  have he2 : ce4.eval ce4TestVec2 = false := by rw [h49.2.2.1]; decide
  exact ⟨h49.1, h49.2.1, he1, he2, h49.2.2.2⟩

/-- **Executable `klssHsgW` & Width-3 Non-Regular CNF Witness (`CL23 §§5–5.1`):**
Verifies concrete word execution `klssHsgW (klssInputWord 4 1 0 [true, true]) = [false, true, false, true]`,
rejection by `klssSepCNFFn 4 1` (`false` vs. `true` on `cnfPosVec`), and the full `9 / 16` vs. `0`
width-3 non-regular `ObliviousROLBP 3 4` separation. -/
theorem cl23_klss_width3_cnf_sanity_witness :
    klssHsgW (klssInputWord 4 1 ⟨0, by decide⟩ klssTestSeed) = [false, true, false, true] ∧
    klssSepCNFFn 4 1 (wordToAssignment 4
      (klssHsgW (klssInputWord 4 1 ⟨0, by decide⟩ klssTestSeed))) = false ∧
    klssSepCNFFn 4 1 cnfPosVec = true ∧
    (∃ M : ObliviousROLBP 3 4,
      ¬ IsRegularObliviousROLBP M ∧
      (∀ x : Assignment 4, M.eval x = klssSepCNFFn 4 1 x) ∧
      ((Finset.univ.filter fun x : Assignment 4 => M.eval x = true).card : ℚ) / 16 = 9 / 16 ∧
      (∀ x ∈ klssKakeyaSet 4 1, M.eval x = false)) := by
  have hw : klssHsgW (klssInputWord 4 1 ⟨0, by decide⟩ klssTestSeed) =
      [false, true, false, true] := by decide
  have hf : klssSepCNFFn 4 1 (wordToAssignment 4
      (klssHsgW (klssInputWord 4 1 ⟨0, by decide⟩ klssTestSeed))) = false := by decide
  have ht : klssSepCNFFn 4 1 cnfPosVec = true := by decide
  exact ⟨hw, hf, ht, cl23_width3_nonreg_cnf_sep⟩

/-- **Concrete `App B Lemma 52` Four-Atom Witness (`[F-CL23-3]`):**
Certifies the exact sharp equality `tvDist D (U_1 × D_2) = max (tvDist D_1 U_1) (tvDist (W_1 ⊕ W_2) U_1)`
and quantitative bound `≤ 1 / 4` on `appBFourAtomDist`. -/
theorem cl23_appB_four_atom_witness :
    tvDist appBFourAtomDist (prodDist (unifDist Bool) (marginalSnd appBFourAtomDist)) =
      max (tvDist (marginalFst appBFourAtomDist) (unifDist Bool))
        (tvDist (mapDist (fun ww => xor ww.1 ww.2) appBFourAtomDist) (unifDist Bool)) ∧
    tvDist appBFourAtomDist (prodDist (unifDist Bool) (marginalSnd appBFourAtomDist)) =
      (1 : ℚ) / 4 := by
  refine ⟨cl23_appB_lemma52_exact appBFourAtomDist, ?_⟩
  unfold tvDist l1Dist prodDist marginalSnd unifDist mapDist
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_bool, appBFourAtomDist]
  norm_num

end ConcreteWitnesses

/-! ## Section 2: Clocked `Type 0` HSG Certificate & Unified `CL23` Theorems -/

section UnifiedCL23Theorems

/-- **Clocked Physical `BinaryMachine` Certificate for Explicit KLSS HSG (`CL23 Theorem 16`):**
Packages both `CorePolyTimeFn klssHsgW` (`WordExpr`) and its direct compilation into a clocked
3-symbol single-tape `Type 0` polynomial-time `BinaryMachine` transducer `BMPolyTimeFn klssHsgW`. -/
theorem cl23_thm16_hsg_bm_cert :
    CorePolyTimeFn klssHsgW ∧ BMPolyTimeFn klssHsgW :=
  ⟨cl23_thm16_hsg_core_poly, cl23_thm16_hsg_bm_polyTimeFn⟩

/-- **Unified `CL23 §§5–5.1` Regular Oblivious ROLBP HSG & Kakeya Synthesis:**
Bundles:
1. Clocked `Type 0` `BMPolyTimeFn klssHsgW` (`cl23_thm16_hsg_bm_cert`).
2. End-to-end hitting guarantee against every accepting width-`W` regular oblivious ROLBP
   (`cl23_thm16_reg_oblivious_rolbp_hsg`), via `Lemma 45`, `Lemma 46`, `Theorem 18`, `Theorem 19`,
   and `Corollary 47`.
3. Repaired exponential rank-`r` Kakeya size lower bound (`cl23_thm20_kakeya_size_lower_bound`,
   `[F-CL23-4]`).
4. Width-3 non-regular read-once CNF separation (`9 / 16` vs. `0`, `cl23_width3_nonreg_cnf_sep`,
   `cl23_klss_avoids_cnf`). -/
theorem cl23_thm16_and_kakeya_hsg_synthesis :
    (CorePolyTimeFn klssHsgW ∧ BMPolyTimeFn klssHsgW) ∧
    (∀ {W n : Nat} (M : ObliviousROLBP W n),
      IsRegularObliviousROLBP M → (∃ x₀ : Assignment n, M.eval x₀ = true) →
      BMPolyTimeFn klssHsgW ∧
      ∃ (t : Fin (2 ^ (W - 1))) (seed : Word),
        seed.length = n - n / 2 ^ (W - 1) ∧
        M.eval (wordToAssignment n (klssHsgW (klssInputWord n (W - 1) t seed))) = true) ∧
    (∀ (n r : Nat),
      IsRankRKakeyaSet r (klssKakeyaSet n r) ∧
      (klssKakeyaSet n r).card ≤ 2 ^ (r + (n - n / 2 ^ r))) ∧
    (∀ {n r : Nat}, r ≤ n → ∀ {K : Finset (Assignment n)}, IsRankRKakeyaSet r K →
      2 ^ ((2 ^ r - 1) * (n + 2) - r * 2 ^ r) ≤ K.card ^ (2 ^ r) ∧
      (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℝ))) * (n + 2 : ℝ) - r) ≤ (K.card : ℝ)) ∧
    ((∃ M : ObliviousROLBP 3 4,
        ¬ IsRegularObliviousROLBP M ∧
        (∀ x : Assignment 4, M.eval x = klssSepCNFFn 4 1 x) ∧
        ((Finset.univ.filter fun x : Assignment 4 => M.eval x = true).card : ℚ) / 16 = 9 / 16 ∧
        (∀ x ∈ klssKakeyaSet 4 1, M.eval x = false)) ∧
      (∀ {n r : Nat}, 2 ^ r ≤ n →
        (∀ x ∈ klssKakeyaSet n r, klssSepCNFFn n r x = false) ∧
        klssSepCNFFn n r (fun _ => true) = true)) := by
  exact ⟨cl23_thm16_hsg_bm_cert,
    fun {W n} M hreg hacc => cl23_thm16_reg_oblivious_rolbp_hsg M hreg hacc,
    fun n r => cl23_thm19_klss_kakeya n r,
    fun {n r} hrn {K} hK => cl23_thm20_kakeya_size_lower_bound hrn hK,
    ⟨cl23_width3_nonreg_cnf_sep, fun {n r} hnr => cl23_klss_avoids_cnf hnr⟩⟩

/-- **Unified `CL23 §§2, 3, 4.1 & Apps A–C` Edge-RO & Sumset/DAE Lower-Bound Synthesis:**
Bundles:
1. Edge-read-once hierarchy (`cl23_appA_claim48_strongly_ro_to_edge_ro`, `ce4` separation).
2. Unconditional `CL23 Theorem 8` (`Sumset`), `Theorem 11` (Almost-affine sumset), repaired
   `Theorem 33` (`[F-CL23-1]` `ε · 2^{n - d - 2} < P.size`), and explicit `Corollary 35`
   (`cubicTraceDAE` exponential lower bound `> 2 ^ ((k - 2) / 3)`).
3. Sharp `Appendix B Lemma 52` (`1 · ε`) and `Theorem 51` (`1 · √ε` affine-shift non-malleability).
-/
theorem cl23_sumset_and_dae_rolbp_synthesis :
    ((∀ {n : Nat} {P : LinearBP n}, IsStronglyReadOnce P → IsCL23EdgeReadOnce P) ∧
      (ce4.numInner = 4 ∧ ce4.numSinks = 2 ∧
        (∀ x : Assignment 3, ce4.eval x = xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)) ∧
        IsCL23EdgeReadOnce ce4 ∧ ¬ IsStronglyReadOnce ce4 ∧ ¬ IsWeaklyReadOnce ce4)) ∧
    ((∀ {n k₁ k₂ : Nat} {ε : ℚ}, 0 ≤ ε → k₁ + k₂ + 2 ≤ n →
        ∀ (SumExt : Assignment n → Bool), IsSumsetExtractor SumExt k₁ k₂ ε →
        ∀ {P : LinearBP n}, IsCL23EdgeReadOnce P → P.size ≤ 2 ^ (n - k₁ - k₂ - 2) →
          tvDist (mapDist (fun x => (SumExt x, P.eval x)) (unifDist (Assignment n)))
            (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) ≤ 9 * ε ∧
          |(1 / 2 : ℚ) - fnDist SumExt P.eval| ≤ 9 * ε) ∧
      (∀ {n d : Nat} {ε : ℚ}, 0 ≤ ε → d + 2 ≤ n →
        ∀ {DAExt : Assignment n → Bool}, IsDirectionalAffineExtractor n d ε DAExt →
        ∀ {P : LinearBP n}, IsCL23EdgeReadOnce P →
        18 * Real.sqrt ((ε : ℝ) / 2) < |(1 / 2 : ℝ) - (fnDist DAExt P.eval : ℝ)| →
        ε * (2 ^ (n - d - 2) : ℚ) < (P.size : ℚ)) ∧
      (∀ (k : Nat) (hk : 2 ≤ k), ∀ {P : LinearBP (3 * k)}, IsCL23EdgeReadOnce P →
        27 / Real.sqrt ((2 : ℝ) ^ ((k - 2) / 3 + 1)) <
          |(1 / 2 : ℝ) - (fnDist (cubicTraceDAE k (by omega)) P.eval : ℝ)| →
        2 ^ ((k - 2) / 3) < P.size)) ∧
    ((∀ (D : NZDist (Bool × Bool)),
        tvDist D (prodDist (unifDist Bool) (marginalSnd D)) =
          max (tvDist (marginalFst D) (unifDist Bool))
            (tvDist (mapDist (fun ww => xor ww.1 ww.2) D) (unifDist Bool))) ∧
      (∀ {n d : Nat} {ε : ℚ}, 0 ≤ ε → ε ≤ 1 → 1 ≤ ε * (2 ^ d : ℚ) →
        ∀ {DAExt : Assignment n → Bool}, IsDirectionalAffineExtractor n d ε DAExt →
        ∀ (V : LinearSubspace n), d ≤ subspaceDim V → ∀ (s₀ a : Assignment n),
          a ≠ vecZero n →
          let X : NZDist (Assignment n) :=
            mapDist (fun b => vecXor s₀ b)
              (unifFinsetDist (subspaceFinset V) (subspaceFinset_nonempty V))
          let D : NZDist (Bool × Bool) := mapDist (fun x => (DAExt x, DAExt (vecXor x a))) X
          (tvDist D (prodDist (unifDist Bool) (marginalSnd D)) : ℝ) ≤ Real.sqrt (ε : ℝ))) := by
  refine ⟨⟨fun {n P} hs => cl23_appA_claim48_strongly_ro_to_edge_ro hs,
      cl23_appA_claim49_separation⟩,
    ⟨fun {n k₁ k₂ ε} hε0 hk SumExt hSum {P} hRO hSize =>
        let h := cl23_thm8_sumset_rolbp_lb hε0 hk SumExt hSum hRO hSize
        ⟨h.1, h.2.1⟩,
      fun {n d ε} hε0 hd {DAExt} hDAE {P} hRO hAdv => cl23_thm33_size_gt hε0 hd hDAE hRO hAdv,
      fun k hk {P} hRO hAdv => cl23_cor35_cubic_trace_size_gt k hk hRO hAdv⟩,
    ⟨cl23_appB_lemma52_exact,
      fun {n d ε} hε0 hε1 hlog {DAExt} hDAE V hdimV s₀ a ha =>
        cl23_appB_thm51_dae_nonmalleable hε0 hε1 hlog hDAE V hdimV s₀ a ha⟩⟩

end UnifiedCL23Theorems

/-! ## Section 3: Peano-Free Atlas & Isolated Peano Grand Capstone -/

section PeanoFreeAtlas

open PNP.NaturalProofsBarrier
open PNP.AlgebrizationBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.OracleComplexityClasses (InPA InNPA)
open PNP.SelfReduciblePSPACE (bstarQBF qbfOracleSatBool)
open PNP.SecondOrderBoundedArith (V0CalcProof VTC0Proof VNC1Proof V1Proof phpSigmaB0Form)
open PNP.ParisWilkieAC0FregeIndependence (isParityPrefixForm)

/-- **Unconditional Peano-Free `CL23` & Classical Barriers Atlas
(`cl23_peano_free_barriers_atlas`):**
Unites the entire `CL23` development (`Edge-RO`, `Sumset/DAE LBs`, `Reg-ROBP KLSS HSG`,
clocked `Type 0` `BMPolyTimeFn`, rank-`r` Kakeya bounds, width-3 non-regular CNF separation,
`App B` non-malleability, and executable `decide` witnesses) with:
- Razborov–Rudich natural proofs (`razborov_rudich_natural_proofs_barrier`),
- Aaronson–Wigderson bidirectional algebrization (`algebrization_prevents_p_eq_np_and_p_neq_np`,
  `three_barriers_p_vs_np_synthesis`),
- Krajíček–Pich `V⁰` / `VTC⁰` / `VNC¹` KPT witnessing and unprovability barriers
  (`v0_vtc0_vnc1_unconditional_witnessing_contrast`),
with **zero** dependency on `Entailment.Consistent Peano`. -/
theorem cl23_peano_free_barriers_atlas :
    ((CorePolyTimeFn klssHsgW ∧ BMPolyTimeFn klssHsgW) ∧
      (∀ {W n : Nat} (M : ObliviousROLBP W n),
        IsRegularObliviousROLBP M → (∃ x₀ : Assignment n, M.eval x₀ = true) →
        BMPolyTimeFn klssHsgW ∧
        ∃ (t : Fin (2 ^ (W - 1))) (seed : PNP.HeytingRefutationLattice.Word),
          seed.length = n - n / 2 ^ (W - 1) ∧
          M.eval (wordToAssignment n (klssHsgW (klssInputWord n (W - 1) t seed))) = true) ∧
      (∀ {n r : Nat}, r ≤ n → ∀ {K : Finset (Assignment n)}, IsRankRKakeyaSet r K →
        2 ^ ((2 ^ r - 1) * (n + 2) - r * 2 ^ r) ≤ K.card ^ (2 ^ r) ∧
        (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℝ))) * (n + 2 : ℝ) - r) ≤ (K.card : ℝ))) ∧
    ((∀ {n d : Nat} {ε : ℚ}, 0 ≤ ε → d + 2 ≤ n →
        ∀ {DAExt : Assignment n → Bool}, IsDirectionalAffineExtractor n d ε DAExt →
        ∀ {P : LinearBP n}, IsCL23EdgeReadOnce P →
        18 * Real.sqrt ((ε : ℝ) / 2) < |(1 / 2 : ℝ) - (fnDist DAExt P.eval : ℝ)| →
        ε * (2 ^ (n - d - 2) : ℚ) < (P.size : ℚ)) ∧
      (∀ (k : Nat) (hk : 2 ≤ k), ∀ {P : LinearBP (3 * k)}, IsCL23EdgeReadOnce P →
        27 / Real.sqrt ((2 : ℝ) ^ ((k - 2) / 3 + 1)) <
          |(1 / 2 : ℝ) - (fnDist (cubicTraceDAE k (by omega)) P.eval : ℝ)| →
        2 ^ ((k - 2) / 3) < P.size)) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom → ∀ P : TruthTableProperty,
          ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      ((∀ L : List Bool → Bool,
          InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
        InPA (algExtOracle bstarQBF) (qbfOracleSatBool bstarQBF)) ∧
      ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
        (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
        (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
        Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
        Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
        IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]))) := by
  have hK := cl23_thm16_and_kakeya_hsg_synthesis
  have hS := cl23_sumset_and_dae_rolbp_synthesis
  have hAlg := algebrization_prevents_p_eq_np_and_p_neq_np
  have hPich := v0_vtc0_vnc1_unconditional_witnessing_contrast
  exact ⟨⟨hK.1, hK.2.1, hK.2.2.2.1⟩,
    ⟨hS.2.1.2.1, hS.2.1.2.2⟩,
    ⟨razborov_rudich_natural_proofs_barrier, hAlg.1, hPich.1⟩⟩

end PeanoFreeAtlas

/-! ## Section 4: Isolated `[Entailment.Consistent Peano]` Grand Capstone -/

section PeanoCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Master `CL23` & Four-Barrier Grand Capstone
(`cl23_and_grand_barriers_peano_capstone`, Peano-Isolated):**
Conjoins the full Peano-free `CL23` synthesis (`cl23_peano_free_barriers_atlas`) with the
repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`), strictly isolating
`[Entailment.Consistent Peano]` to this single final capstone theorem. -/
theorem cl23_and_grand_barriers_peano_capstone [Entailment.Consistent Peano] :
    ((CorePolyTimeFn klssHsgW ∧ BMPolyTimeFn klssHsgW) ∧
      (∀ {n d : Nat} {ε : ℚ}, 0 ≤ ε → d + 2 ≤ n →
        ∀ {DAExt : Assignment n → Bool}, IsDirectionalAffineExtractor n d ε DAExt →
        ∀ {P : LinearBP n}, IsCL23EdgeReadOnce P →
        18 * Real.sqrt ((ε : ℝ) / 2) < |(1 / 2 : ℝ) - (fnDist DAExt P.eval : ℝ)| →
        ε * (2 ^ (n - d - 2) : ℚ) < (P.size : ℚ)) ∧
      (∀ (k : Nat) (hk : 2 ≤ k), ∀ {P : LinearBP (3 * k)}, IsCL23EdgeReadOnce P →
        27 / Real.sqrt ((2 : ℝ) ^ ((k - 2) / 3 + 1)) <
          |(1 / 2 : ℝ) - (fnDist (cubicTraceDAE k (by omega)) P.eval : ℝ)| →
        2 ^ ((k - 2) / 3) < P.size)) ∧
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : Word,
          PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : Word) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
        (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  have hAtlas := cl23_peano_free_barriers_atlas
  exact ⟨⟨hAtlas.1.1, hAtlas.2.1.1, hAtlas.2.1.2⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PeanoCapstone

end PNP.CL23LinearBPRankKakeyaAtlas
