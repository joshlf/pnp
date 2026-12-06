/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GowersCubeSumF2Core
import PNP.GowersDegenerateCubeFloorAndGIPkCore
import PNP.GowersCubeSumFirstMomentCore
import PNP.GowersCorrelationRobustnessCore
import PNP.GowersUkNaturalProofsWallAtlas
import PNP.CGW89BoxNormConstructiveMachine
import PNP.QuasirandomNaturalPropertyAtlas
import PNP.NaturalProofsBarrier
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.GrandBarrierSynthesis

/-!
# AKKLR Gowers `U^k` Tester Natural-Property Atlas (`Constructive ∧ Large ∧ RobustUseful`)

This atlas synthesizes `PNP.GowersCubeSumFirstMomentCore` and
`PNP.GowersCorrelationRobustnessCore` with the live `PNP` natural-proofs, Gowers-wall, and
quasirandomness infrastructure, with **zero** direct `Mathlib.*` imports:

1. **Unconditional Natural-Property Triple (`Section 1`):**
   - Packages **`ConstructiveProperty ∧ LargeDensity ∧ RobustUsefulAgainstDegLt`** for the
     `AKKLR '05` Gowers `U^k` tester `akklrGowersProp k` (`P_k n T := n < n₀(k) ∨ 2^{2^k} ·
     cubeSum k T ≤ N^{k+1}` with exact cutoffs `n₀(k) = 2^k + k + 1`, `n₀(3) = 12`, `n₀(4) = 21`)
     across every `k ≥ 2`, rejecting all truth tables within Hamming distance `≤ N / 4` of any
     degree-`≤ k - 1` `𝔽₂`-polynomial (`akklr_gowers_unconditional_natural_property_triple`).
   - Establishes definitional equivalence with `GowersUkNaturalProofsWallAtlas.gowersPaddedProp k`
     and records the exact `GIP_3` accepted witness at all `n ≥ 18`
     (`(11/32)^6 ≤ 2^{-8} < (11/32)^5`), avoiding the false `MAJ` claim (`‖MAJ‖_{U³} > 1/2` on
     small slices) while proving `n = 15` still fails raw `Q_3`.
2. **Razborov–Rudich PRF Barrier & `N/4` Cryptographic Inapproximability (`Section 2`):**
   - Instantiates `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` and
     `Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf` on `akklrGowersProp k`.
   - Proves that NO `PRFSecure F (fun _ => 2)` ensemble can be uniformly within Hamming distance
     `N / 4` of `RM(k - 1, n)` (`prfSecure_not_quarter_close_rm`), and exhibits the depth-2
     `AC⁰[2]` DAG witness `GIP_{3, 6}` of size `≤ 7` passing `akklrGowersProp 3` at `n = 18`.
3. **Cross-Atlas Quasirandomness & Hierarchy Synthesis (`Section 3`):**
   - Unifies the `U^k` AKKLR tester (`akklrGowersProp k`) with the `U^2` four-cycle box-norm
     natural property (`CGW89BoxNormConstructiveMachine.boxProp_constructive`,
     `QuasirandomNaturalPropertyAtlas.quasirandom_unconditional_natural_property_triple`),
     `ThresholdAndNaturalProofsFrontier.highDiscrepancyProp`, and
     `GowersUkNaturalProofsWallAtlas.gowers_uk_rr97_calibration` without any Peano hypothesis.
4. **Isolated `Consistent Peano` Capstone (`Section 4`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to the
     single final capstone `akklr_gowers_tester_grand_capstone`, connecting to
     `GrandBarrierSynthesis` and `GowersUkNaturalProofsWallAtlas.gowers_uk_natural_proofs_wall_atlas`.

## References & Prior-Art Credits

- Noga Alon, Tali Kaufman, Michael Krivelevich, Simon Litsyn, and Dana Ron,
  *Testing Reed–Muller Codes*, IEEE Trans. Inform. Theory 51(11):4032–4039,
  2005, `doi:10.1109/TIT.2005.856958`.
- W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. 11(3):465–588, 2001,
  `doi:10.1007/s00039-001-0332-9`.
- Alexander A. Razborov and Steven Rudich, *Natural Proofs*, J. Comput. System Sci.
  55(1):24–35, 1997, `doi:10.1006/jcss.1997.1494`.
- Emanuele Viola and Avi Wigderson, *Norms, XOR Lemmas, and Lower Bounds for Polynomials and
  Protocols*, Theory Comput. 4(1):137–168, 2008, `doi:10.4086/toc.2008.v004a007`.
- We explicitly credit `https://github.com/cslib-community/cslib-frontier`
  (`Computability/MCSP/PolynomialBarrier.lean` exact Reed–Muller `isDeg` test `complexity_isDeg_le`,
  `card_accepting_isDeg`) and `https://github.com/facebookresearch/atlas-lean`
  (`GowersNorm.lean`). Our non-duplicated contribution is **robust** usefulness against tables
  within `N / 4` of degree-`≤ k - 1` polynomials via the integer Gowers `U^k` cube-sum statistic
  paired with unconditional `InBM_P` constructivity.
-/

namespace PNP.AKKLRGowersTesterNaturalPropertyAtlas

open scoped BigOperators
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.ConstructiveKarpLipton (wordsOfLen circuitTable circuitTable_length)
open PNP.NaturalProofsBarrier
open PNP.GowersCubeSumF2Core
open PNP.GowersRandomPolyFirstMomentCore
open PNP.GowersDegenerateCubeFloorAndGIPkCore
open PNP.GowersCubeSumFirstMomentCore
open PNP.GowersCorrelationRobustnessCore

/-! ## Section 1: Unconditional Razborov–Rudich Natural-Property Triple -/

/-- Exact identity between `akklrGowersProp k` and `GowersUkNaturalProofsWallAtlas.gowersPaddedProp k`. -/
theorem akklrGowersProp_eq_gowersPaddedProp (k : Nat) :
    akklrGowersProp k = PNP.GowersUkNaturalProofsWallAtlas.gowersPaddedProp k :=
  rfl

/-- **Unconditional Natural-Property Triple for the AKKLR Gowers `U^k` Tester (`k ≥ 2`):**
Simultaneously establishes:
1. `ConstructiveProperty (akklrGowersProp k)` via `PV₁ → BinaryMachine` compilation (`InBM_P`),
2. `LargeDensity (akklrGowersProp k) (fun _ => 2)` via the exact truth-table first moment and Markov,
3. `RobustUsefulAgainstDegLt (akklrGowersProp k) k 1 4`: every truth table within Hamming
   distance `≤ N / 4` of any degree-`≤ k - 1` `𝔽₂`-polynomial is rejected on all slices
   `n ≥ n₀(k) = 2^k + k + 1` (both function-level and word-level). -/
theorem akklr_gowers_unconditional_natural_property_triple {k : Nat} (hk : 2 ≤ k) :
    ConstructiveProperty (akklrGowersProp k) ∧
    LargeDensity (akklrGowersProp k) (fun _ => 2) ∧
    RobustUsefulAgainstDegLt (akklrGowersProp k) k 1 4 ∧
    (∀ n ≥ akklrThresholdN0 k, ∀ T : Word, T.length = 2 ^ n →
      (∃ p : RMPoly (k - 1) n, hammingDistWord T (f2FnToTable n p.evalFn) * 4 ≤ 2 ^ n) →
        akklrGowersProp k n T = false) :=
  ⟨akklrGowersProp_constructive k,
   akklrGowersProp_largeDensity (by omega),
   akklrGowersProp_robustUseful hk,
   akklrGowersProp_robustUseful_word hk⟩

/-- **Exact `k = 3, 4` Cutoffs, First-Moment Calibration, and `GIP_3` Witness Suite:**
Verifies `n₀(3) = 12`, `n₀(4) = 21`, the exact truth-table first-moment identity, and the
deterministic `GIP_3` witness accepted at all `n ≥ 18` (`(11/32)^6 ≤ 2^{-8} < (11/32)^5`,
while `n = 15` still fails raw `Q_3`). -/
theorem akklr_gowers_cutoffs_and_gip3_witness :
    akklrThresholdN0 3 = 12 ∧
    akklrThresholdN0 4 = 21 ∧
    (∀ k n : Nat,
      (∑ T ∈ (allTruthTables n).toFinset, cubeSum k (tableToF2Fn n T)) =
        (2 ^ (2 ^ n) : Int) * (2 ^ n : Int) *
          ((2 ^ n : Int) ^ k - ∏ i ∈ Finset.range k, ((2 ^ n : Int) - (2 ^ i : Int)))) ∧
    (∀ n : Nat, 18 ≤ n →
      gowersRawThresholdFn 3 n (gipOnN 3 n) = true ∧
      akklrGowersProp 3 n (f2FnToTable n (gipOnN 3 n)) = true) ∧
    (gowersRawThresholdFn 3 15 (gipOnN 3 15) = false ∧
      akklrGowersProp 3 15 (f2FnToTable 15 (gipOnN 3 15)) = false) ∧
    (gowersRawThresholdFn 3 (3 * 6) (gipBlock 3 6) = true ∧
      akklrGowersProp 3 18 (f2FnToTable 18 (gipBlock 3 6)) = true) :=
  ⟨akklrThresholdN0_three,
   akklrThresholdN0_four,
   sum_allTruthTables_cubeSum_eq,
   gip3_passes_akklrGowersProp_ge_18,
   gip3_n15_fails_akklrGowersProp,
   ⟨gip3_n18_exact_witness.1, gip3_n18_exact_witness.2.1⟩⟩

/-! ## Section 2: Razborov–Rudich PRF Barrier & `N/4` Inapproximability -/

/-- **Cryptographic `N / 4`-Inapproximability of `RM(k - 1, n)`:**
If `F : PRFEnsemble S` is secure against `poly(2^n)`-time `BinaryMachine` distinguishers at
advantage `1 / 2`, then `F` cannot uniformly lie within Hamming distance `≤ N / 4` of
degree-`≤ k - 1` polynomials from any slice `n₁` onward. -/
theorem prfSecure_not_quarter_close_rm {k : Nat} (hk : 2 ≤ k)
    {S : Nat → Nat} (F : PRFEnsemble S) (hSec : PRFSecure F (fun _ => 2)) :
    ¬ ∃ n₁ : Nat, ∀ n ≥ n₁, ∀ s : Fin (F.seedCount n),
      ∃ p : RMPoly (k - 1) n,
        hammingDistF2 (tableToF2Fn n (circuitTable n (F.fn n s))) p.evalFn * 4 ≤ 2 ^ n := by
  rintro ⟨n₁, hn₁⟩
  obtain ⟨p_dist, c_d, k_d, hCons⟩ := akklrGowersProp_constructive k
  have hLarge := akklrGowersProp_largeDensity (k := k) (by omega)
  let n₀ := max n₁ (akklrThresholdN0 k)
  apply hSec p_dist c_d k_d
  refine ⟨n₀, fun n hn => ?_⟩
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_ak : akklrThresholdN0 k ≤ n := le_trans (le_max_right _ _) hn
  have hprf0 : prfHits F (akklrGowersProp k) n = 0 := by
    unfold prfHits
    have hnil : (List.finRange (F.seedCount n)).filter
        (fun s => akklrGowersProp k n (circuitTable n (F.fn n s))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s _
      obtain ⟨p, hp⟩ := hn₁ n hn_n1 s
      have hfalse : akklrGowersProp k n (circuitTable n (F.fn n s)) = false := by
        rw [akklrGowersProp_eq_raw_of_le hn_ak]
        simp only [gowersRawProp]
        refine gowersRawThresholdFn_false_of_le_quarter hk _ p.evalFn ?_ (by omega)
        rw [polyOfF2Fn_rmPoly]
        have hle := p.degree_le
        omega
      simp [hfalse]
    rw [hnil]
    rfl
  have hagree_uni : uniformHits (evalMachineProp p_dist c_d k_d) n =
      uniformHits (akklrGowersProp k) n := by
    unfold uniformHits evalMachineProp
    congr 1
    refine List.filter_congr fun T hT => ?_
    rw [hCons n T ((mem_allTruthTables_iff n T).mp hT)]; rfl
  have hagree_prf : prfHits F (evalMachineProp p_dist c_d k_d) n =
      prfHits F (akklrGowersProp k) n := by
    unfold prfHits evalMachineProp
    congr 1
    refine List.filter_congr fun s _ => ?_
    rw [hCons n _ (circuitTable_length n (F.fn n s))]; rfl
  unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap
  dsimp only
  rw [hagree_uni, hagree_prf, hprf0]
  simp only [Nat.zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have hmul := Nat.mul_le_mul_right (F.seedCount n) (hLarge n)
  rw [Nat.mul_comm (2 ^ 2 ^ n), Nat.mul_assoc] at hmul
  exact hmul

/-- **Razborov–Rudich PRF Barrier and Depth-2 `AC⁰[2]` Witness for `akklrGowersProp k`:**
1. No `PRFSecure F (fun _ => 2)` can have `akklrGowersProp k` useful against `S`.
2. No `TC0Depth3PRF A d (fun _ => 2)` can have `akklrGowersProp k` useful against depth-3 `TC⁰`.
3. `GIP_{3, 6}` compiles to a depth-`≤ 2`, size-`≤ 7` `AC⁰[2]` DAG accepted by `akklrGowersProp 3`
   at `n = 18` (`(11/32)^6 ≤ 2^{-8}`). -/
theorem akklr_gowers_rr97_and_ac02_wall {k : Nat} (hk : 1 ≤ k) :
    (∀ {S : Nat → Nat} (F : PRFEnsemble S), PRFSecure F (fun _ => 2) →
      ¬ UsefulAgainstBitSize (akklrGowersProp k) S) ∧
    (∀ {A d : Nat}, PNP.Depth3TC0AndPRFFrontier.TC0Depth3PRF A d (fun _ => 2) →
      ¬ PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0 (akklrGowersProp k) A d) ∧
    (∃ C : PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit 18 2,
      C.depth ≤ 2 ∧ C.size ≤ 7 ∧
      (∀ x : PNP.Smol93HilbertDimensionCore.Cube 18,
        C.eval x = gipBlock 3 6 (boolVecEquivF2Vec 18 x)) ∧
      akklrGowersProp 3 18 (f2FnToTable 18 (gipBlock 3 6)) = true) := by
  have hCons := akklrGowersProp_constructive k
  have hLarge := akklrGowersProp_largeDensity hk
  refine ⟨fun {_} F hSec hUse =>
      razborov_rudich_natural_proofs_barrier F hSec (akklrGowersProp k) ⟨hCons, hLarge, hUse⟩,
    fun {_ _} F hUse =>
      (PNP.Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf
        F (akklrGowersProp k)).1 ⟨hCons, hLarge, hUse⟩,
    ?_⟩
  let P := polyOfF2Fn (gipBlock 3 6)
  refine ⟨PNP.GowersUkNaturalProofsWallAtlas.mlPolyToAC02Dag P,
    PNP.GowersUkNaturalProofsWallAtlas.mlPolyToAC02Dag_depth_le P, ?_, ?_,
    gip3_n18_exact_witness.2.1⟩
  · dsimp [PNP.GowersUkNaturalProofsWallAtlas.mlPolyToAC02Dag,
      PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.size]
    exact Nat.add_le_add_right
      (PNP.GowersUkNaturalProofsWallAtlas.polySupport_gipBlock_card_le 3 6) 1
  · intro x
    rw [PNP.GowersUkNaturalProofsWallAtlas.mlPolyToAC02Dag_eval, eval_polyOfF2Fn,
      zmod2ToBool_boolToZMod2]

/-! ## Section 3: Unconditional Peano-Free Cross-Atlas Synthesis -/

/-- **Unconditional Peano-Free Synthesis (`U^k` AKKLR Tester × `U^2` Box Norm × `U^k` Wall):**
Unifies the `AKKLR` Gowers `U^k` natural property (`Constructive ∧ Large ∧ N/4-RobustUseful`),
the integer Gowers–Cauchy–Schwarz inequality, the `U^2` Chung–Graham–Wilson four-cycle box-norm
natural property (`QuasirandomNaturalPropertyAtlas`), and `GowersUkNaturalProofsWallAtlas`. -/
theorem akklr_gowers_peano_free_synthesis :
    -- (1) Full AKKLR U^k natural-property triple (k ≥ 2):
    (∀ {k : Nat}, 2 ≤ k →
      ConstructiveProperty (akklrGowersProp k) ∧
      LargeDensity (akklrGowersProp k) (fun _ => 2) ∧
      RobustUsefulAgainstDegLt (akklrGowersProp k) k 1 4) ∧
    -- (2) Integer Gowers–Cauchy–Schwarz & exact truth-table first-moment identity:
    ((∀ (k n : Nat) (F : (Fin k → Bool) → F2Vec n → Bool),
        (cubeInner k F) ^ (2 ^ k) ≤ ∏ ω : Fin k → Bool, cubeSum k (F ω)) ∧
      (∀ k n : Nat,
        (∑ T ∈ (allTruthTables n).toFinset, cubeSum k (tableToF2Fn n T)) =
          (2 ^ (2 ^ n) : Int) * (2 ^ n : Int) *
            ((2 ^ n : Int) ^ k - ∏ i ∈ Finset.range k, ((2 ^ n : Int) - (2 ^ i : Int))))) ∧
    -- (3) Deterministic GIP_3 witness (n ≥ 18) & raw Q_k emptiness above log₂ n + 2:
    ((∀ n : Nat, 18 ≤ n →
        gowersRawThresholdFn 3 n (gipOnN 3 n) = true ∧
        akklrGowersProp 3 n (f2FnToTable n (gipOnN 3 n)) = true) ∧
      (∀ n k : Nat, Nat.log 2 n + 2 ≤ k → uniformHits (gowersRawProp k) n = 0)) ∧
    -- (4) U^2 box-norm constructive natural-property companion & high-discrepancy largeness:
    ((ConstructiveProperty PNP.CGW89FourCycleQuasirandomCore.boxProp ∧
        LargeDensity PNP.CGW89FourCycleQuasirandomCore.boxProp (fun _ => 2) ∧
        UsefulAgainstBitSize PNP.CGW89FourCycleQuasirandomCore.boxProp (fun m => m + m / 4)) ∧
      LargeDensity PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (fun _ => 2)) :=
  ⟨fun {_} hk => let h := akklr_gowers_unconditional_natural_property_triple hk
      ⟨h.1, h.2.1, h.2.2.1⟩,
   ⟨gowers_cauchy_schwarz_int, sum_allTruthTables_cubeSum_eq⟩,
   ⟨gip3_passes_akklrGowersProp_ge_18,
    fun _ _ hlog => uniformHits_gowersRawProp_eq_zero_of_log_le hlog⟩,
   ⟨⟨PNP.CGW89BoxNormConstructiveMachine.boxProp_constructive,
     PNP.QuasirandomNaturalPropertyAtlas.quasirandom_unconditional_natural_property_triple.2.1,
     PNP.QuasirandomNaturalPropertyAtlas.quasirandom_unconditional_natural_property_triple.2.2.2.1⟩,
    PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp_largeDensity⟩⟩

/-! ## Section 4: Strictly Isolated `Consistent Peano` Capstone -/

section PeanoCapstone

/-- **Master Capstone (`akklr_gowers_tester_grand_capstone`, isolating
`[Entailment.Consistent Peano]`):**
Bridges the unconditional `AKKLR` Gowers `U^k` natural-property triple (`Constructive ∧ Large ∧
N/4-RobustUseful`), `GIP_3` witness, and `U^2` box-norm companion with
`GowersUkNaturalProofsWallAtlas` and `GrandBarrierSynthesis` under `[Entailment.Consistent Peano]`. -/
theorem akklr_gowers_tester_grand_capstone [Entailment.Consistent Peano] :
    (∀ {k : Nat}, 2 ≤ k →
      ConstructiveProperty (akklrGowersProp k) ∧
      LargeDensity (akklrGowersProp k) (fun _ => 2) ∧
      RobustUsefulAgainstDegLt (akklrGowersProp k) k 1 4) ∧
    (∀ {k : Nat}, 2 ≤ k → ∀ {S : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F (fun _ => 2) →
      ¬ ∃ n₁ : Nat, ∀ n ≥ n₁, ∀ s : Fin (F.seedCount n),
        ∃ p : RMPoly (k - 1) n,
          hammingDistF2 (tableToF2Fn n (circuitTable n (F.fn n s))) p.evalFn * 4 ≤ 2 ^ n) ∧
    (∀ n : Nat, 18 ≤ n → akklrGowersProp 3 n (f2FnToTable n (gipOnN 3 n)) = true) ∧
    (ConstructiveProperty PNP.CGW89FourCycleQuasirandomCore.boxProp ∧
      LargeDensity PNP.CGW89FourCycleQuasirandomCore.boxProp (fun _ => 2) ∧
      UsefulAgainstBitSize PNP.CGW89FourCycleQuasirandomCore.boxProp (fun m => m + m / 4)) ∧
    (((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  let hcore := akklr_gowers_peano_free_synthesis
  let hwall := PNP.GowersUkNaturalProofsWallAtlas.gowers_uk_natural_proofs_wall_atlas
  let hg := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨hcore.1,
   fun {_} hk {_} F hSec => prfSecure_not_quarter_close_rm hk F hSec,
   fun n hn => (hcore.2.2.1.1 n hn).2,
   hcore.2.2.2.1,
   ⟨hwall.2.2.2.2.1, hg.1.1.2.2.2.2.2.2⟩⟩

end PeanoCapstone

end PNP.AKKLRGowersTesterNaturalPropertyAtlas
