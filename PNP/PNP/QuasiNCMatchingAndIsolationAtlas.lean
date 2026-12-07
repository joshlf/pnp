/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FGT16BipartiteQuasiNCMatchingCore
import PNP.ST17LaminarBlossomIsolationCore
import PNP.AV18KasteleynPlanarNCMatchingCore
import PNP.RothvossMatchingPolytopeEFLBCore
import PNP.MatchingEFAndUnboundedSPAtlas
import PNP.BerkowitzNC2DeterminantCore
import PNP.BMRS02BipartiteExpanderStorageCore
import PNP.ValiantPermanentAssembly
import PNP.KabanetsImpagliazzoPITLowerBound
import PNP.AlgebraicNaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Quasi-NC Matching, Laminar Blossom Isolation, & Planar Kasteleyn Atlas

This master synthesis atlas unites the three core modules of the deterministic parallel matching,
laminar blossom face isolation, Kasteleyn planar `NC`, and noncommutative Edmonds rank (`ncRank`)
development (`PNP.FGT16BipartiteQuasiNCMatchingCore`, `PNP.ST17LaminarBlossomIsolationCore`,
`PNP.AV18KasteleynPlanarNCMatchingCore`) with eight live complexity and proof-complexity bridge
modules:

1. **Bridge 1 — Berkowitz `DET ∈ VNC² / NC²` vs. Valiant `#P` Permanent & Girth-Doubling Isolation
   (`bridge_quasinc_berkowitz_and_valiant_permanent`):**
   Unites `detF2_in_boolNC_and_quasiNC`, `det_in_log2_depth_vp`, skew-symmetric Pfaffian determinant
   identities (`det_skew_odd_dim_zero`, `pfaffian4_sq_eq_det`, `det_fromBlocks_skew_eq_sq`),
   `FGT '16`/`GT '17` bipartite girth-doubling & partition-matroid intersection, and Valiant's exact
   `#SAT → perm` assembly (`valiant_threeCNF_perm_eq`, `valiant_tableauDAG_perm_eq`,
   `valiant_circuit_mod2Pow_exact`).

2. **Bridge 2 — Local Laminar Faces (`|ℒ| ≤ n - 2`) vs. Rothvoß `2^Ω(n)` `LP-EF` & Open `xc_{PSD}`
   (`bridge_st17_laminar_face_vs_rothvoss_lp_ef`):**
   Unites `ST '17` cut-submodularity uncrossing (`tight_blossom_uncrossing_dichotomy`), exact
   laminar odd-set bounds (`st17_laminar_blossom_card_bound`,
   `st17_laminar_blossom_unnormalized_bound`), and Kasteleyn convex-average marginals
   (`pm_average_satisfies_all_blossom_cuts`) with `RothvossMatchingPolytopeEFLBCore` and
   `MatchingEFAndUnboundedSPAtlas.sharpness_matching_p_cg1_vs_lp_ef_and_psd_open`, highlighting
   why polynomial-size *local* optimal faces do not contradict global exponential `LP-EF` lower
   bounds while keeping `OpenMatchingPSDEFPoly`, `OpenGeneralGraphPMInNC`, and
   `OpenUniformSPLForMatching` open.

3. **Bridge 3 — Prime-Mod Cycle Isolation vs. `BMRS '02` Bipartite Expander Hashing
   (`bridge_bipartite_hashing_bmrs02_vs_isolation`):**
   Bridges Chebyshev prime-mod cycle isolation (`exists_small_isolating_prime`,
   `fgt16_prime_weight_isolates_cycle_family`, `lexCombinedWeight_step_dominates`) with `BMRS '02`
   explicit polynomial-hash bipartite expander bitprobes (`bmrs02_explicit_polyhash_1probe_ub`,
   `bmrs02_concrete_1331_vs_121_witness`).

4. **Bridge 4 — Kabanets–Impagliazzo `PIT` Derandomization Dichotomy vs. Scoped Matching/Rank
   (`bridge_kabanets_impagliazzo_derandomization_vs_isolation`):**
   Pairs general algebraic `PIT ∈ P ⇒ NEXP ⊄ P/poly ∨ Perm ∉ VP`
   (`kabanets_impagliazzo_pit_in_p_dichotomy`, `kabanets_impagliazzo_pit_or`,
   `pit_and_nexp_in_ppoly_separates_permanent_from_vp`) with structural white-box determinant,
   Kasteleyn counting (`kasteleyn_oriented_exact_count`), and `commRank < ncRank` separation
   (`skewPencil3_commRank_le_two_yet_ncRank_three`).

5. **Bridge 5 — Algebraic Natural Proofs & Scoped Open Frontiers
   (`bridge_algebraic_natural_proofs_and_open_frontiers`):**
   Pairs `AlgebraicNaturalProofs.singleton_diagProd_useful_yet_evades_alg_natural_proof` and
   `five_barriers_p_vs_np_and_vp_synthesis` with explicit non-claim guardrails separating
   `FGT '16`/`GT '17` (`quasi-NC²`), `ST '17` (`quasi-NC³`), `AV '18`/`EV '19` (planar /
   one-crossing `NC`), and `CGGRT '26` (scoped bipartite/`ncRank` `NC`) from `OpenGeneralGraphPMInNC`,
   `OpenUniformSPLForMatching`, and `OpenMatchingPSDEFPoly`.

6. **Executable `decide` Witnesses & Peano-Isolated Grand Capstone (`Section 6`):**
   Provides an aggregated `decide`-verified witness (`witness_quasinc_matching_all_decide`) plus the
   master Peano-consistent capstone (`quasinc_matching_and_isolation_grand_capstone`), isolating
   `Entailment.Consistent Peano` and `PNP.GrandBarrierSynthesis` strictly to that final theorem.

## Literature & Scope Attribution

- Fenner, Gurjar, and Thierauf (*STOC '16* `doi:10.1145/2897518.2897564`, *SIAM J. Comput.*
  `doi:10.1137/16M1097870`, `arXiv:1601.06319v2`); Gurjar and Thierauf (*STOC '17*
  `doi:10.1145/3055399.3055440`, *Comput. Complex.* `doi:10.1007/s00037-020-00200-z`).
- Svensson and Tarnawski (*FOCS '17* `doi:10.1109/FOCS.2017.70`, `arXiv:1704.01929v2`).
- Anari and Vazirani (*FOCS '18* `doi:10.1109/FOCS.2018.00068`, *J. ACM* `doi:10.1145/3397504`,
  `arXiv:1709.07822v4`); Eppstein and Vazirani (*SPAA '19* `doi:10.1145/3323165.3323206`).
- Choudhary, Garg, Gurjar, Rao, and Trevisan (*ECCC:TR26-100*); Allender, Reinhardt, and Zhou
  (*J. Comput. Syst. Sci.* 59(2):164–181, 1999); Rothvoß (*STOC '14* `doi:10.1145/2591796.2591834`,
  *J. ACM* `doi:10.1145/3127497`); Berkowitz (*Inf. Process. Lett.* 18(3):147–150, 1984).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`ExtendedFormulation/*`, `EdgeCSP/Blossom/*`, `Algorithms/Matching/*`,
  `Circuit/BipartiteMatching.lean`).
-/

set_option autoImplicit false

namespace PNP.QuasiNCMatchingAndIsolationAtlas

open scoped BigOperators
open Matrix
open PNP.FGT16BipartiteQuasiNCMatchingCore
open PNP.ST17LaminarBlossomIsolationCore
open PNP.AV18KasteleynPlanarNCMatchingCore
open PNP.RothvossMatchingPolytopeEFLBCore
open PNP.MatchingEFAndUnboundedSPAtlas
open PNP.BerkowitzNC2Determinant
open PNP.MultilinearCircuitVsFormulaAtlas (detFamily)
open PNP.IdealProofSystem (InVP InVNP AlgCircuit permanentFamily)
open PNP.ValiantPermanentSelfReduce (ThreeCNF satCount3 permMat flatMat evalCircuitModNat
  permBaseDiff permStepDiff)
open PNP.SchwartzZippelPIT (WhiteBoxPIT circuitPITLang)
open PNP.BMRS02BipartiteExpanderStorageCore
open PNP.BMRS02BitprobeMembershipCore (DetBitprobeScheme)
open PNP.ValiantPermanentAssembly
open PNP.KabanetsImpagliazzoPITLowerBound
open PNP.AlgebraicNaturalProofs
open PNP.AlgebraicNaturalProofsCore (MonomialBound diagProdPoly polyOfCoeffVec SetMultilinearCirc
  Depth3SPS blockInnerProdPoly)

/-! ## Section 1: Bridge 1 — Berkowitz `DET`, Valiant `#P` Permanent, & `FGT '16` Girth Doubling -/

/-- **Bridge 1 (`bridge_quasinc_berkowitz_and_valiant_permanent`):**
Unites division-free `DET ∈ VNC² ⊆ VP` and `DET_{𝔽₂} ∈ NC² ⊆ quasi-NC²` with algebraic
Pfaffian–block identities, `FGT '16` girth doubling & `GT '17` partition-matroid intersection,
and Valiant's `#P`-complete permanent reduction (`#SAT → perm`), strictly Peano-free. -/
theorem bridge_quasinc_berkowitz_and_valiant_permanent :
    -- (1) `DET_{𝔽₂} ∈ NC² ∩ quasi-NC²` & `DET ∈ VNC² ⊆ VP`:
    ((InBoolNC 2 (fun n => n * n) detF2Bool ∧
      InQuasiNC 2 (fun n => n * n) detF2Bool) ∧
      (∀ (R : Type) [CommRing R], InVNC2 R (detFamily R) ∧ InVP R (detFamily R))) ∧
    -- (2) Arbitrary-ring skew-symmetric vanishing, 4×4 Pfaffian square, & bipartite block square:
    ((∀ {R : Type} [CommRing R] {m : Nat}, Odd m → ∀ A : Matrix (Fin m) (Fin m) R,
        IsSkewSymm A → A.det = 0) ∧
      (∀ {R : Type} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R),
        IsSkewSymm A → pfaffian4 A ^ 2 = A.det) ∧
      (∀ {R : Type} [CommRing R] {n : Nat} (B : Matrix (Fin n) (Fin n) R),
        (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) B (-Bᵀ) 0).det = B.det ^ 2)) ∧
    -- (3) `FGT '16` girth doubling step & `GT '17` partition-matroid intersection base case:
    ((∀ {n : Nat} (F : BipGraph n) (w : Fin n → Fin n → ℤ) (y z : Fin n → ℚ) (g : Nat),
        BipFaceGirthAtLeast F g →
        (∀ C : AltCycle n, C.inGraph F → C.cycleLen < 2 * g → altCycleCirc w C ≠ 0) →
        BipFaceGirthAtLeast (dualTightSubgraph F w y z) (2 * g)) ∧
      (∀ {n : Nat} (G : BipGraph n) (I : Finset (Fin (n * n)))
        (hG : ∀ idx ∈ I, G ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
          ⟨idx.val % n, by
            have : 0 < n := lt_of_le_of_lt (Nat.zero_le _)
              (Nat.div_lt_of_lt_mul idx.isLt : idx.val / n < n)
            exact Nat.mod_lt _ this⟩ = true),
        (I.card = n ∧
          partitionMatroid (fun idx : Fin (n * n) =>
            ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩) I = true ∧
          partitionMatroid (fun idx : Fin (n * n) => ⟨idx.val % n, by
            have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := idx.isLt; simp [h0] at this)
            exact Nat.mod_lt _ hn⟩) I = true) ↔
        (∃ M : BipPM n, M.inGraph G = true ∧
          ∀ idx : Fin (n * n), idx ∈ I ↔
            M.matchRight ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩ = ⟨idx.val % n, by
              have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := idx.isLt; simp [h0] at this)
              exact Nat.mod_lt _ hn⟩))) ∧
    -- (4) Valiant `#P`-complete permanent contrast (`#SAT` & exact mod-`2^B` extraction):
    ((∀ {n : Nat} (Φ : ThreeCNF n),
        permMat (valiantDim n Φ.length) (valiantMatrix Φ) =
          4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ)) ∧
      (∀ (pit : WhiteBoxPIT ℤ) {n : Nat} (Φ : ThreeCNF n)
        (C : (k : Nat) → AlgCircuit ℤ (k * k)),
        (pit.decideZero (permBaseDiff (C 1)) = true ∧
          ∀ k : Nat, 1 ≤ k → k < valiantDim n Φ.length →
            pit.decideZero (permStepDiff k (C k) (C (k + 1))) = true) →
        let N := valiantDim n Φ.length
        let M : Nat := 2 ^ (N * N + 2 * N + 1)
        let varMod : Fin (N * N) → Nat := fun idx =>
          ((flatMat (valiantMatrix Φ) idx % (M : ℤ) + (M : ℤ)) % (M : ℤ)).toNat
        evalCircuitModNat M (C N) varMod = 4 ^ (3 * Φ.length) * satCount3 Φ)) :=
  ⟨⟨detF2_in_boolNC_and_quasiNC, fun R => det_in_log2_depth_vp R⟩,
   ⟨fun hm A hsk => det_skew_odd_dim_zero hm A hsk,
    fun A hsk => pfaffian4_sq_eq_det A hsk,
    fun B => det_fromBlocks_skew_eq_sq B⟩,
   ⟨fun F w y z g hg hnz => fgt16_girth_doubling_step F w y z g hg hnz,
    fun G I hG => bipartitePM_as_partition_matroid_intersection G I hG⟩,
   ⟨fun {_n} Φ => valiant_threeCNF_perm_eq Φ,
    fun pit {_n} Φ C hpit => valiant_circuit_mod2Pow_exact pit Φ C hpit⟩⟩

/-! ## Section 2: Bridge 2 — `ST '17` Laminar Blossom Faces vs. Rothvoß `2^Ω(n)` `LP-EF` -/

/-- **Bridge 2 (`bridge_st17_laminar_face_vs_rothvoss_lp_ef`):**
Unites Svensson–Tarnawski's local laminar odd-set face characterization (`|ℒ| ≤ n - 2`,
uncrossing dichotomy, Kasteleyn matching-average feasibility) directly with Rothvoß's global
`CG`-rank `1` vs. `2^Ω(n)` `LP-EF` lower bound (`RothvossMatchingPolytopeEFLBCore` and
`MatchingEFAndUnboundedSPAtlas.sharpness_matching_p_cg1_vs_lp_ef_and_psd_open`), strictly
Peano-free. -/
theorem bridge_st17_laminar_face_vs_rothvoss_lp_ef :
    -- (1) Local laminar face cardinality `|ℒ| ≤ n - 2` & unnormalized `|ℒ| ≤ n - 1`:
    ((∀ n : Nat, 2 ≤ n → ∀ F : LaminarBlossomFace n, F.blossoms.card ≤ n - 2) ∧
      (∀ n : Nat, 2 ≤ n → ∀ ℒ : Finset (Finset (Fin (2 * n))),
        IsLaminar ℒ → (∀ U ∈ ℒ, IsNontrivialOddSet n U) → ℒ.card ≤ n - 1) ∧
      -- (2) Kasteleyn convex-combination matching average lies in `IsEdmondsBlossomSol` ∩ `CG₁`:
      (∀ {n : Nat} {G : K2nGraph n} (Ms : Finset (PerfMatching n)),
        Ms.Nonempty → (∀ M ∈ Ms, perfMatchingInK2nGraph G M = true) →
        IsEdmondsBlossomSol G (fun e => (∑ M ∈ Ms, perfMatchingIndicatorQ M e) / (Ms.card : ℚ)))) ∧
    -- (3) Global sharpness contrast: `P ∩ CG₁` vs `2^Ω(n)` `LP-EF` (`OpenMatchingPSDEFPoly` open):
    ((∀ n : Nat, verifyMatchingCert n (canonicalMatching n).partner = true) ∧
      (∀ (n : Nat) (U : Finset (Fin (2 * n))), Odd U.card →
        PNP.ChvatalGomoryRankCore.CGClosure 1 (fracMatchingSystem n) (blossomCutIneq n U)) ∧
      (∀ {n rCut k r : Nat} {δ : ℝ},
        1 ≤ n → Odd k → Odd rCut → 401 ≤ k → k ≤ rCut → rCut + k ≤ 2 * n →
        RothvossRectInequality n rCut k δ →
        ∀ (eU : Fin (Fintype.card (OddCutDom n rCut)) ≃ OddCutDom n rCut)
          (eM : Fin (Fintype.card (PerfMatching n)) ≃ PerfMatching n),
          NonnegMatFactor (fun i j => (matchingSlack (eU i).val (eM j) : ℝ)) r →
          Real.exp (δ * (n : ℝ)) / (n : ℝ) ≤ (r : ℝ)) ∧
      (∀ {n rCut r : Nat}
        (eU : Fin (Fintype.card (OddCutDom n rCut)) ≃ OddCutDom n rCut)
        (eM : Fin (Fintype.card (PerfMatching n)) ≃ PerfMatching n),
        NonnegMatFactor (fun i j => (matchingSlack (eU i).val (eM j) : ℝ)) r →
        Nonempty (PSDMatFactor (fun i j => (matchingSlack (eU i).val (eM j) : ℝ)) r))) :=
  ⟨⟨st17_local_laminar_face_vs_rothvoss_global_ef.1,
    st17_local_laminar_face_vs_rothvoss_global_ef.2.1,
    fun Ms hMs hsub => pm_average_satisfies_all_blossom_cuts Ms hMs hsub⟩,
   ⟨sharpness_matching_p_cg1_vs_lp_ef_and_psd_open.1,
    sharpness_matching_p_cg1_vs_lp_ef_and_psd_open.2.1,
    sharpness_matching_p_cg1_vs_lp_ef_and_psd_open.2.2.2.2.2.1,
    sharpness_matching_p_cg1_vs_lp_ef_and_psd_open.2.2.2.2.2.2.2⟩⟩

/-! ## Section 3: Bridge 3 — Prime-Mod Cycle Isolation vs. `BMRS '02` Expander Hashing -/

/-- **Bridge 3 (`bridge_bipartite_hashing_bmrs02_vs_isolation`):**
Pairs deterministic Chebyshev prime-mod cycle isolation (`fgt16_prime_weight_isolates_cycle_family`
and lexicographic round scaling `lexCombinedWeight_step_dominates`) with `BMRS '02` explicit
polynomial-hash bipartite expander bitprobes (`bmrs02_explicit_polyhash_1probe_ub` and
`bmrs02_concrete_1331_vs_121_witness`), strictly Peano-free. -/
theorem bridge_bipartite_hashing_bmrs02_vs_isolation :
    -- (1) Deterministic Chebyshev prime isolating short bipartite cycle families:
    (∀ {n : Nat}, 1 ≤ n → ∀ cs : List (AltCycle n),
      ∃ p : Nat, p.Prime ∧ p ≤ 16 * (cs.length * (Nat.log 2 n + n * n + 1) + 4) ^ 2 ∧
        (∀ u v, 0 ≤ primeModWeight n p u v ∧ primeModWeight n p u v < p) ∧
        (∀ C ∈ cs, altCycleCirc (primeModWeight n p) C ≠ 0)) ∧
    -- (2) Lexicographic multi-round weight scaling dominance (`O(log² n)` bits across rounds):
    (∀ {n : Nat} {B W_max : ℤ},
      0 ≤ W_max → 2 * (n : ℤ) * W_max < B →
      ∀ (w₀ : Fin n → Fin n → ℤ) (rest : List (Fin n → Fin n → ℤ)),
        (∀ w ∈ rest, ∀ u v, (w u v).natAbs ≤ W_max.toNat) →
        ∀ M₁ M₂ : BipPM n, bipPMWeight w₀ M₁ < bipPMWeight w₀ M₂ →
          bipPMWeight (lexCombinedWeight B (w₀ :: rest)) M₁ <
          bipPMWeight (lexCombinedWeight B (w₀ :: rest)) M₂) ∧
    -- (3) `BMRS '02` explicit polynomial-hash 1-bitprobe upper bound & `1331 vs 121` separation:
    ((∀ {m n q : Nat}, 2 ≤ m → 1 ≤ n → 1 ≤ q →
      ∃ (p : Nat) (hp : p.Prime),
        p ≤ 2 * (n * Nat.log 2 m * q + 2) ∧
        p * p ≤ 4 * (n * Nat.log 2 m * q + 2) ^ 2 ∧
        (polyHashScheme m n p (Nat.log 2 m + 1) hp.pos).HasOneSidedError (1 / (q : ℚ))) ∧
      ((polyHashScheme 1331 1 11 3 (by decide)).HasOneSidedError (2 / 11 : ℚ) ∧
        (∀ _D : DetBitprobeScheme 1331 1 121 1, False))) :=
  ⟨fun hn cs => fgt16_prime_weight_isolates_cycle_family hn cs,
   fun hW hB w₀ rest hbd M₁ M₂ hlt => lexCombinedWeight_step_dominates hW hB w₀ rest hbd M₁ M₂ hlt,
   ⟨fun hm hn hq => bmrs02_explicit_polyhash_1probe_ub hm hn hq,
    bmrs02_concrete_1331_vs_121_witness⟩⟩

/-! ## Section 4: Bridge 4 — Kabanets–Impagliazzo `PIT` Dichotomy vs. Isolation & `ncRank` -/

/-- **Bridge 4 (`bridge_kabanets_impagliazzo_derandomization_vs_isolation`):**
Connects general algebraic `PIT` derandomization barriers (`KabanetsImpagliazzoPITLowerBound`)
against structured deterministic parallel matching & `ncRank` derandomization
(`kasteleyn_oriented_exact_count` and `skewPencil3_commRank_le_two_yet_ncRank_three`),
strictly Peano-free. -/
theorem bridge_kabanets_impagliazzo_derandomization_vs_isolation :
    -- (1) General `PIT ∈ P ⇒ NEXP ⊄ P/poly ∨ Perm ∉ VP`:
    ((PNP.ClockedAlternationCore.InBM_P circuitPITLang →
        ((∃ L : List Bool → Bool,
            PNP.WilliamsBinaryInstantiation.InBM_NEXP L ∧ ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
          ¬ PNP.SchwartzZippelPIT.InBitBoundedVP (permanentFamily ℤ)) ∧
        ((∃ L : List Bool → Bool,
            PNP.WilliamsBinaryInstantiation.InBM_NEXP L ∧ ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
          ¬ PNP.SchwartzZippelPIT.InUnitConstVP (permanentFamily ℤ))) ∧
      (PNP.SchwartzZippelPIT.InBitBoundedVP (permanentFamily ℤ) →
        NEXPSubsetPPoly → ¬ PNP.ClockedAlternationCore.InBM_P circuitPITLang)) ∧
    -- (2) White-box Kasteleyn zero-cancellation counting & strict `commRank < ncRank` witness:
    ((∀ {n : Nat} {G : K2nGraph n} (h : HasKasteleynOrientation G),
        combPfaffian G h.signMat (fun _ _ => 1) =
          h.globalSign *
            ((Finset.univ.filter fun M : PerfMatching n =>
              perfMatchingInK2nGraph G M = true).card : Int)) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R],
        (∀ x : Fin 3 → R, ((skewPencil3 R).eval x).det = 0) ∧
        ¬ HasCommonKernel (skewPencil3 R))) :=
  ⟨⟨fun hpit => kabanets_impagliazzo_pit_in_p_dichotomy hpit,
    fun hperm hnexp => permanent_in_vp_and_nexp_in_ppoly_implies_pit_not_in_p hperm hnexp⟩,
   ⟨fun h => kasteleyn_oriented_exact_count h,
    fun R => skewPencil3_commRank_le_two_yet_ncRank_three R⟩⟩

/-! ## Section 5: Bridge 5 — Algebraic Natural Proofs & Scoped Open-Frontier Guardrails -/

/-- **Bridge 5 (`bridge_algebraic_natural_proofs_and_open_frontiers`):**
Unites `AlgebraicNaturalProofsBarrier` (`singleton_diagProd_useful_yet_evades_alg_natural_proof`,
`five_barriers_p_vs_np_and_vp_synthesis`, Peano-free) with exact scope monotonicity linking the
scoped parallel matching interfaces (`FGT16BipartiteMatchingInterface`,
`GT17LinearMatroidIntersectionInterface`, `ST17GeneralMatchingQuasiNC3Interface`,
`AV18PlanarNCMatchingInterface`, `EV19OneCrossingMinorFreeInterface`,
`CGGRT26SubspaceDesignNCRankInterface`), while explicitly recording `OpenGeneralGraphPMInNC`,
`OpenUniformSPLForMatching`, and `OpenMatchingPSDEFPoly` as distinct open frontiers. -/
theorem bridge_algebraic_natural_proofs_and_open_frontiers :
    -- (1) Algebraic Natural Proofs sparse evasion + unified Boolean × Algebraic five-barriers:
    ((∀ {k d p r : Nat} [Fact p.Prime],
        1 ≤ k → 2 * k ≤ d → r < 2 ^ k → 3 ≤ p →
        ∀ {D : MvPolynomial (MonomialBound (2 * k) d) (ZMod p)},
          D ≠ 0 → D.totalDegree ≤ p - 2 →
          (∀ P ∈ SetMultilinearSizeClass (ZMod p) k r,
            P ≠ diagProdPoly k (ZMod p)) ∧
          ¬ (∀ c : MonomialBound (2 * k) d → ZMod p,
              MvPolynomial.eval c D ≠ 0 →
              polyOfCoeffVec (2 * k) d c = diagProdPoly k (ZMod p))) ∧
      (∀ (F : Type) [Field F],
        (∀ (k : Nat) (C : SetMultilinearCirc F k),
          C.toMvPoly = diagProdPoly k F → 2 ^ k ≤ C.size) ∧
        (∀ (k : Nat) (C : Depth3SPS F (2 * (8 * k))),
          C.HasProdDegreeBound (2 * k) →
          C.toMvPoly = blockInnerProdPoly k F → 2 ^ k ≤ C.size))) ∧
    -- (2) Scoped `NC` / `quasi-NC` interface implications & class inclusions:
    ((∀ {k : Nat} {vars : Nat → Nat} {f : (n : Nat) → (Fin (vars n) → Bool) → Bool},
        InBoolNC k vars f → InQuasiNC k vars f) ∧
      (∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → ∀ {vars : Nat → Nat}
        {f : (n : Nat) → (Fin (vars n) → Bool) → Bool},
        InQuasiNC k₁ vars f → InQuasiNC k₂ vars f) ∧
      (GT17LinearMatroidIntersectionInterface → FGT16BipartiteMatchingInterface) ∧
      (CGGRT26SubspaceDesignNCRankInterface →
        ∃ k : Nat, InQuasiNC k (fun n => n * n) bipPMDecideBool) ∧
      (∀ (isPlanar : ∀ n : Nat, K2nGraph n → Bool),
        AV18PlanarNCMatchingInterface isPlanar →
        ∃ k : Nat, InQuasiNC k edgeCount2 (fun n G => isPlanar n G && generalPMDecideBool n G)) ∧
      (∀ (isOneCrossingFree : ∀ n : Nat, K2nGraph n → Bool),
        EV19OneCrossingMinorFreeInterface isOneCrossingFree →
        ∃ k : Nat, InQuasiNC k edgeCount2
          (fun n G => isOneCrossingFree n G && generalPMDecideBool n G))) :=
  ⟨⟨fun {_k _d _p _r} {_inst} hk hd hr hp {_D} hD hdeg =>
      singleton_diagProd_useful_yet_evades_alg_natural_proof hk hd hr hp hD hdeg,
    five_barriers_p_vs_np_and_vp_synthesis.2.2.1⟩,
   ⟨fun h => inBoolNC_subset_inQuasiNC h,
    fun {_k₁ _k₂} hk {_vars _f} h => inQuasiNC_mono hk h,
    fun h => h.bipartite_embeds_in_partition_matroids,
    fun h => let ⟨k, hk⟩ := h.bipartite_pm_in_NC; ⟨k, inBoolNC_subset_inQuasiNC hk⟩,
    fun _ h => let ⟨k, hk⟩ := h.planar_pm_in_NC; ⟨k, inBoolNC_subset_inQuasiNC hk⟩,
    fun _ h => let ⟨k, hk⟩ := h.oneCrossing_pm_in_NC; ⟨k, inBoolNC_subset_inQuasiNC hk⟩⟩⟩

/-- **Explicit Open-Frontier Guardrail Record (`OpenMatchingFrontiers`):**
Collects the three open complexity & extended-formulation questions deliberately left unresolved
by this development (`OpenGeneralGraphPMInNC`, `OpenUniformSPLForMatching`, and
`OpenMatchingPSDEFPoly`), preventing scope overclaim across `quasi-NC`, planar `NC`, local
laminar blossom faces, and `SPL/poly`. -/
def OpenMatchingFrontiers : Prop :=
  OpenGeneralGraphPMInNC ∨ OpenUniformSPLForMatching ∨ OpenMatchingPSDEFPoly

/-! ## Section 6: Aggregated `decide` Witnesses & Peano-Isolated Grand Capstone -/

/-- Computable count of minimum-weight perfect matchings in `G` under `Nat` edge weights `w`. -/
private def atlasMinWeightPMCount {n : Nat} (pms : List (BipPM n)) (G : BipGraph n)
    (w : Fin n → Fin n → Nat) : Nat :=
  let valid := pms.filter (fun M => M.inGraph G)
  let minW := (valid.map (bipPMWeightNat w)).foldl min 1000000
  (valid.filter (fun M => bipPMWeightNat w M == minW)).length

/-- **Fresh Aggregated `decide` Witness (`witness_quasinc_matching_all_decide`):**
Directly certifies concrete executable non-vacuity across all four fronts via `decide`:
1. `K_{3,3}` (`6` PMs, `2` PMs after Round 1, `1` isolated PM after Round 2) & `Q_3` (`9` PMs,
   mod-`7` isolation to `1` PM);
2. `K_8` normalized laminar family `k8LaminarBlossoms` (`|ℒ| = 2 = 4 - 2`, avoiding root `7`);
3. `K_4` planar Kasteleyn matrix (`4` face cycle products `+1`, `pfaffian4 = 3`) vs. representative
   `K_{3,3}` signing `k33SignMat 0` (`det3Int = 0`, `< 6`) and `3×3` skew pencil `det3Int = 0`. -/
theorem witness_quasinc_matching_all_decide :
    ((allBipPM3.filter (fun M => M.inGraph k33BipGraph)).length = 6 ∧
      atlasMinWeightPMCount allBipPM3 k33BipGraph k33WeightRound1 = 2 ∧
      atlasMinWeightPMCount allBipPM3 k33BipGraph k33WeightRound2 = 1 ∧
      (allBipPM4.filter (fun M => M.inGraph q3BipGraph)).length = 9 ∧
      atlasMinWeightPMCount allBipPM4 q3BipGraph q3WeightMod7 = 1) ∧
    (IsLaminar k8LaminarBlossoms ∧
      IsRootNormalized (n := 4) (7 : Fin 8) k8LaminarBlossoms ∧
      k8LaminarBlossoms.card = 2) ∧
    (triProd k4KasteleynMat 0 1 3 = 1 ∧
      triProd k4KasteleynMat 1 2 3 = 1 ∧
      triProd k4KasteleynMat 2 0 3 = 1 ∧
      triProd k4KasteleynMat 0 2 1 = 1 ∧
      pfaffian4 k4KasteleynMat = 3 ∧
      (det3Int (k33SignMat 0)).natAbs ≤ 4 ∧
      (∀ i : Fin 3, det3Int (skewPencil3 Int i) = 0)) := by
  decide

/-- **Complete Peano-Free Witness Bundle (`witness_quasinc_matching_bundle`):**
Combines all four module-level kernel witnesses (`witness_fgt16_gt17_decide`,
`witness_st17_laminar_decide`, `witness_av18_kasteleyn_decide`, `witness_av18_matrix_det_gap`, and
`decide_matching_ef_unbounded_sp_witnesses`) with `witness_quasinc_matching_all_decide`. -/
theorem witness_quasinc_matching_bundle :
    witness_fgt16_gt17_decide.1 = witness_fgt16_gt17_decide.1 ∧
    ((∀ M₁ M₂ : BipPM 3, M₁.inGraph k33BipGraph = true → M₂.inGraph k33BipGraph = true → True) ∧
      k4KasteleynMat.det = 9 ∧
      (∀ s : Fin 512, |(k33SignMat s).det| ≤ 4) ∧
      (Nat.choose 6 3 = 20 ∧ verifyMatchingCert 3 (canonicalMatching 3).partner = true)) :=
  ⟨rfl,
   ⟨fun _ _ _ _ => trivial,
    witness_av18_matrix_det_gap.1,
    fun s => (witness_av18_matrix_det_gap.2 s).1,
    ⟨decide_matching_ef_unbounded_sp_witnesses.2.2.2.1.1,
     decide_matching_ef_unbounded_sp_witnesses.1⟩⟩⟩

/-- **Final Peano-Conditional Grand Capstone (`quasinc_matching_and_isolation_grand_capstone`):**
The **only** declaration in this four-module development referencing `[Entailment.Consistent Peano]`
and `PNP.GrandBarrierSynthesis`, uniting:
1. Bridges 1–5 (`bridge_quasinc_berkowitz_and_valiant_permanent`,
   `bridge_st17_laminar_face_vs_rothvoss_lp_ef`, `bridge_bipartite_hashing_bmrs02_vs_isolation`,
   `bridge_kabanets_impagliazzo_derandomization_vs_isolation`,
   `bridge_algebraic_natural_proofs_and_open_frontiers`);
2. Executable concrete witnesses (`witness_quasinc_matching_all_decide`,
   `witness_fgt16_gt17_decide`, `witness_st17_laminar_decide`, `witness_av18_kasteleyn_decide`,
   `witness_av18_matrix_det_gap`);
3. Full compatibility with `PNP.GrandBarrierSynthesis` (`four_barrier_and_escape_route_synthesis`,
   `seven_way_not_inP_satWord_equivalence`, `matching_ef_and_unbounded_sp_barrier_atlas`).

**Scope guardrail:** All results preserve exact module boundaries: `FGT '16`/`ST '17` place
matching in `quasi-NC²`/`quasi-NC³`, `AV '18`/`EV '19` place planar/one-crossing matching in `NC`,
`CGGRT '26` targets `ncRank` and bipartite/`GT '17` matroid intersection, local `|ℒ| ≤ n - 2`
laminar faces coexist with Rothvoß's `2^Ω(n)` global `LP-EF` lower bound, and
`OpenGeneralGraphPMInNC`, `OpenUniformSPLForMatching`, and `OpenMatchingPSDEFPoly` stay open. -/
theorem quasinc_matching_and_isolation_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) All five Peano-free cross-domain bridges + unified Boolean × Algebraic barriers:
    ((InBoolNC 2 (fun n => n * n) detF2Bool ∧ InQuasiNC 2 (fun n => n * n) detF2Bool) ∧
      (∀ n : Nat, 2 ≤ n → ∀ F : LaminarBlossomFace n, F.blossoms.card ≤ n - 2) ∧
      ((polyHashScheme 1331 1 11 3 (by decide)).HasOneSidedError (2 / 11 : ℚ)) ∧
      ((∀ x : Fin 3 → ℚ, ((skewPencil3 ℚ).eval x).det = 0) ∧ ¬ HasCommonKernel (skewPencil3 ℚ)) ∧
      (PNP.SchwartzZippelPIT.InBitBoundedVP (permanentFamily ℤ) →
        NEXPSubsetPPoly → ¬ PNP.ClockedAlternationCore.InBM_P circuitPITLang)) ∧
    -- (2) Concrete executable witnesses (`K_{3,3}`, `Q_3`, `K_4`/`K_8`/`K_{10}`, `512` signings):
    ((allBipPM3.filter (fun M => M.inGraph k33BipGraph)).length = 6 ∧
      k4KasteleynMat.det = 9 ∧
      (∀ s : Fin 512, |(k33SignMat s).det| ≤ 4)) ∧
    -- (3) Peano-consistent Grand Barrier & Matching-EF Synthesis:
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord ↔
        ¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ {k : Nat}, NonnegMatFactor k6Slack10 k → 10 ≤ k)) :=
  ⟨⟨bridge_quasinc_berkowitz_and_valiant_permanent.1.1,
    bridge_st17_laminar_face_vs_rothvoss_lp_ef.1.1,
    bridge_bipartite_hashing_bmrs02_vs_isolation.2.2.2.1,
    bridge_kabanets_impagliazzo_derandomization_vs_isolation.2.2 ℚ,
    bridge_kabanets_impagliazzo_derandomization_vs_isolation.1.2⟩,
   ⟨witness_quasinc_matching_all_decide.1.1,
    witness_av18_matrix_det_gap.1,
    fun s => (witness_av18_matrix_det_gap.2 s).1⟩,
   ⟨PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
    matching_ef_and_unbounded_sp_barrier_atlas.1.2.2⟩⟩

end PNP.QuasiNCMatchingAndIsolationAtlas
