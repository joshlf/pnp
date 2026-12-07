/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Mulmuley87ArbitraryFieldRankNC2Core
import PNP.BDHM92ModpLAndABO99CeqLRankCore
import PNP.ARZ99RA00SPLIsolationAndPMCore
import PNP.BerkowitzNC2DeterminantCore
import PNP.IQSArbitraryCharNonCommRankCore
import PNP.FGT16BipartiteQuasiNCMatchingCore
import PNP.QuasiNCMatchingAndIsolationAtlas
import PNP.ValiantPermanentAssembly
import PNP.AW93CountingOperatorAndCHCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Sub-`NC²` Linear Algebra and `SPL` Atlas

This atlas connects the three core modules `PNP.Mulmuley87ArbitraryFieldRankNC2Core`,
`PNP.BDHM92ModpLAndABO99CeqLRankCore`, and `PNP.ARZ99RA00SPLIsolationAndPMCore` with existing
determinant, noncommutative-rank, matching, counting-class, and barrier modules. It has no direct
`Mathlib` imports.

1. **Bridge 1 — arbitrary-field rank vs. Berkowitz and `ncRank`
   (`bridge_mulmuley_rank_berkowitz_and_ncrank`):** Mulmuley's formula with the Berkowitz
   `VNC²` charpoly circuits over every field, `DET ∈ VNC²` and `DET_{𝔽₂} ∈ NC²`, the isotropic
   `𝔽₂`/`𝔽₅` Gram failures, and the positive-characteristic `commRank < ncRank` witness from
   `PNP.IQSArbitraryCharNonCommRankCore`.
2. **Bridge 2 — `Mod_p L` and `AC⁰(C_=L)` rank vs. counting operators and the permanent
   (`bridge_bdhm_abo_counting_and_permanent`):** `ABO '99` and `BDHM '92` rank thresholds from one
   integer coefficient table, Fermat complementation, the composite-modulus obstruction, concrete
   rank drops, `C_= P ⊆ PP` from `PNP.AW93CountingOperatorAndCHCore`, and Valiant's exact
   `perm = 4^{3m} · #SAT` from `PNP.ValiantPermanentAssembly` (`det` is `GapL`-easy while `perm`
   is `#P`-hard).
3. **Bridge 3 — nonuniform `SPL/poly` isolation vs. deterministic `quasi-NC²` isolation
   (`bridge_arz_ra_spl_vs_fgt16_quasinc`):** `PM ∈ SPL/poly` and the reachability core of
   `NL/poly ⊆ SPL/poly` via the counting Isolation Lemma, against `FGT '16` small-prime isolation
   and `DET_{𝔽₂} ∈ quasi-NC²` from `PNP.FGT16BipartiteQuasiNCMatchingCore`. **Scope guard:**
   uniform `PM ∈ SPL` (`OpenUniformSPLForMatching`) and `PM ∈ NC` (`OpenGeneralGraphPMInNC`),
   recorded in `PNP.QuasiNCMatchingAndIsolationAtlas`, are neither proved nor refuted.
4. **Synthesis:** `subnc2_linear_algebra_and_spl_core_synthesis` is unconditional and Peano-free.
   Only `bridge_peano_grand_barrier` and the unified capstone
   `subnc2_linear_algebra_and_spl_grand_capstone` assume `Consistent Peano`, importing facts from
   `PNP.GrandBarrierSynthesis`.

## References

* K. Mulmuley, Combinatorica 7 (1987), `doi:10.1007/BF02579205`; G. Buntrock, C. Damm,
  U. Hertrampf, C. Meinel, Math. Systems Theory 25 (1992), `doi:10.1007/BF01374526`;
  E. Allender, R. Beals, M. Ogihara, Comput. Complexity 8 (1999), `doi:10.1007/s000370050023`.
* E. Allender, K. Reinhardt, S. Zhou, J. Comput. Syst. Sci. 59 (1999),
  `doi:10.1006/jcss.1999.1646`; K. Reinhardt, E. Allender, SIAM J. Comput. 29 (2000),
  `doi:10.1137/S0097539798339041`.
* S. Fenner, R. Gurjar, T. Thierauf, STOC 2016, `doi:10.1145/2897518.2897564`.
-/

set_option autoImplicit false

namespace PNP.SubNC2LinearAlgebraAndSPLAtlas

open Matrix Polynomial
open PNP.Mulmuley87ArbitraryFieldRankNC2
open PNP.BDHM92ModpLAndABO99CeqLRank
open PNP.ARZ99RA00SPLIsolationAndPM
open PNP.BerkowitzNC2Determinant
open PNP.AlgebraicNaturalProofsCore (flatMat)
open PNP.MultilinearCircuitVsFormulaAtlas (detFamily)
open PNP.IdealProofSystem (InVP)
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.DerksenMakamMatrixSemiInvariantsCore (BlowupRegularAt skew3Tuple)
open PNP.FGT16BipartiteQuasiNCMatchingCore
open PNP.ValiantPermanentSelfReduce (ThreeCNF satCount3 permMat)
open PNP.ValiantPermanentAssembly
open PNP.AW93CountingOperatorAndCHCore (InCeqP InPP Lang)

/-! ## Section 1: Bridge 1 — `Rank_F ∈ NC²` over every field vs. Berkowitz and `ncRank` -/

/-- **Bridge 1 statement.** Mulmuley's exact rank formula over every field with its Berkowitz
`O(log² N)`-depth integer charpoly circuits; `DET ∈ VNC²` and `DET_{𝔽₂} ∈ NC²`; the isotropic
`𝔽₂`/`𝔽₅` Gram failures; and the positive-characteristic `commRank < ncRank` witness. -/
def MulmuleyBerkowitzNCRankBridge : Prop :=
  (∀ (K : Type) [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K),
    2 * A.rank + (mulmuleyFinMat A).charpoly.natTrailingDegree = m + n ∧
    ∀ k : Fin (m + n + 1),
      (berkowitzCharPolyCirc ℤ (m + n) k).size ≤ 17 * (m + n + 2) ^ 5 ∧
      (berkowitzCharPolyCirc ℤ (m + n) k).depth ≤ 9 * (Nat.log2 (m + n + 2) + 1) ^ 2 ∧
      (berkowitzCharPolyCirc ℤ (m + n) k).evalHom (Int.castRingHom K[X])
          (flatMat (mulmuleyFinMat A)) = (mulmuleyFinMat A).charpoly.coeff k.val) ∧
  ((∀ (R : Type) [CommRing R], InVNC2 R (detFamily R) ∧ InVP R (detFamily R)) ∧
    InBoolNC2 (fun n => n * n) detF2Bool) ∧
  (((isoColF2ᵀ * isoColF2).rank = 0 ∧ isoColF2.rank = 1) ∧
    ((isoColF5ᵀ * isoColF5).rank = 0 ∧ isoColF5.rank = 1) ∧
    (∀ A : Matrix (Fin 2) (Fin 1) ℚ, (Aᵀ * A).rank = A.rank)) ∧
  ((¬ BlowupRegularAt (skew3Tuple (ZMod 2)) 1 ∧ BlowupRegularAt (skew3Tuple (ZMod 2)) 2 ∧
      IsFullNCRankFR (skew3Tuple (ZMod 2))) ∧
    (¬ BlowupRegularAt (skew3Tuple (ZMod 3)) 1 ∧ BlowupRegularAt (skew3Tuple (ZMod 3)) 2 ∧
      IsFullNCRankFR (skew3Tuple (ZMod 3))))

/-- **Bridge 1 (`bridge_mulmuley_rank_berkowitz_and_ncrank`).** Commutative rank over *every*
field (including isotropic characteristic `2` and `5`) is read off from zero-tests of the
Berkowitz `VNC²` characteristic-polynomial circuits applied to Mulmuley's matrix, while the
noncommutative (Fortin–Reutenauer) rank of the `3 × 3` skew pencil exceeds its blow-up-`1` rank in
characteristics `2` and `3`. -/
theorem bridge_mulmuley_rank_berkowitz_and_ncrank : MulmuleyBerkowitzNCRankBridge :=
  ⟨fun _ _ _ _ A => mulmuley_rank_via_berkowitz_circuit A,
   ⟨det_in_log2_depth_vp, detF2_in_NC2⟩,
   ⟨⟨isotropic_gram_failure_healed_f2.1, isotropic_gram_failure_healed_f2.2.1⟩,
    ⟨isotropic_gram_failure_healed_f5.1, isotropic_gram_failure_healed_f5.2.1⟩,
    fun A => gram_shortcut_ordered_field A⟩,
   witness_poschar_commRank_lt_ncRank_f2_f3⟩

/-! ## Section 2: Bridge 2 — `Mod_p L` vs. `AC⁰(C_=L)` rank, counting operators, permanent -/

/-- **Bridge 2 statement.** `ABO '99` (`Rank_ℚ` thresholds in `coC_=L`), `BDHM '92` (`Rank_{𝔽_p}`
thresholds in `Mod_p L`, Fermat complement), the composite-modulus obstruction, the concrete
`ℚ`-versus-`𝔽₂`/`𝔽₃` rank drops, `C_= P ⊆ PP`, and Valiant's `perm = 4^{3m} · #SAT`. -/
def CountingClassRankBridge : Prop :=
  (∀ {m n : ℕ} (G : GapLClass (Matrix (Fin m) (Fin n) ℤ)), ContainsMulmuleyCoeffs G →
    ∀ k : ℕ, 2 * k ≤ m + n → InCoCeqL G (fun A => k ≤ (A.map (Int.castRingHom ℚ)).rank)) ∧
  (∀ {m n : ℕ} (G : GapLClass (Matrix (Fin m) (Fin n) ℤ)), ContainsMulmuleyCoeffs G →
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 * k ≤ m + n →
      InModpL G p (fun A => k ≤ (A.map (Int.castRingHom (ZMod p))).rank)) ∧
  (∀ {I : Type} (G : GapLClass I) (p : ℕ) [Fact p.Prime] (L : I → Prop),
    InModpL G p L → InModpL G p (fun x => ¬ L x)) ∧
  ((2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0) ∧
  (((dropMat2.map (Int.castRingHom ℚ)).rank = 2 ∧
      (dropMat2.map (Int.castRingHom (ZMod 2))).rank = 1) ∧
    ((dropMat3.map (Int.castRingHom ℚ)).rank = 3 ∧
      (dropMat3.map (Int.castRingHom (ZMod 3))).rank = 2) ∧
    ((∃ d ≤ 16, mulmuleyCoeff dropMat2 0 d ≠ 0) ∧
      ∀ d, ((mulmuleyCoeff dropMat2 0 d : ℤ) : ZMod 2) = 0)) ∧
  ((∀ L : Lang, InCeqP L → InPP L) ∧
    (∀ {n : ℕ} (Φ : ThreeCNF n),
      permMat (valiantDim n Φ.length) (valiantMatrix Φ) = 4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ)))

/-- **Bridge 2 (`bridge_bdhm_abo_counting_and_permanent`).** The *same* integer Mulmuley
coefficients decide rank over `ℚ` by zero-tests (`AC⁰(C_=L)`, `ABO '99`) and over `𝔽_p` by
residue tests (`Mod_p L`, `BDHM '92`); `[[1, 1], [1, 3]]` exhibits a coefficient that is nonzero
yet even. In the polynomial-time world, `C_= P ⊆ PP` (`AW93`), and while `det` is `GapL`-easy, the
permanent counts satisfying assignments exactly (Valiant). -/
theorem bridge_bdhm_abo_counting_and_permanent : CountingClassRankBridge :=
  ⟨fun G hG k hk => abo99_rank_threshold_coCeqL G hG k hk,
   fun G hG p _ k hk => bdhm92_rank_threshold_modpL G hG p k hk,
   fun G p _ _ h => modpL_compl G p h,
   zmod6_zero_divisor_witness,
   ⟨dropMat2_ranks, dropMat3_ranks, dropMat2_coeff_separation⟩,
   ⟨PNP.AW93CountingOperatorAndCHCore.aw93_inclusion_lattice.2.2.2.2.1,
    fun Φ => valiant_threeCNF_perm_eq Φ⟩⟩

/-! ## Section 3: Bridge 3 — `SPL/poly` isolation vs. deterministic `quasi-NC` isolation -/

/-- **Bridge 3 statement.** `PM ∈ SPL/poly` (`ARZ '99`) and the reachability core of
`NL/poly ⊆ SPL/poly` (`RA '00`), the counting Isolation Lemma, `SPL ⊆ C_=L ∩ coC_=L`, the
`K_{3,3}` gap values, and `FGT '16` deterministic `quasi-NC²` isolation ingredients. -/
def SPLIsolationBridge : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∃ ws : Fin (n * n + 1) → Fin n → Fin n → ℕ,
    (∀ i a b, ws i a b < 2 * (n * n)) ∧ IsolatingPMAdvice ws) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ G : GapLClass (BipAdj n),
    (∀ (w : Fin n → Fin n → ℕ) (k : ℕ), G.mem (fun H => ((edmondsMat H w).det).coeff k)) →
      InSPL G (fun H => ∃ σ, IsPM H σ)) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ (s t : Fin n) (G : GapLClass (OrdDAG n)),
    (∀ (w : Fin n → ℕ) (k : ℕ),
      G.mem (fun E => (signedGenPoly (pathFamily E s t) (setW w) (fun _ => 1)).coeff k)) →
      InSPL G (fun E => Reach E s t)) ∧
  (∀ {U : Type} [Fintype U] [DecidableEq U] (𝓕 : Finset (Finset U)), 𝓕.Nonempty →
    ∀ K : ℕ, (Finset.univ.filter
        (fun w : U → Fin K => ¬ HasUniqueMinSet 𝓕 (fun x => (w x : ℕ)))).card ≤
      Fintype.card U * K ^ (Fintype.card U - 1)) ∧
  (∀ {I : Type} (G : GapLClass I) (L : I → Prop), InSPL G L → InCeqL G L ∧ InCoCeqL G L) ∧
  (((edmondsMat k33 offDiagWeight).det.coeff 0) ^ 2 = 1 ∧
    ((edmondsMat emptyBip3 offDiagWeight).det.coeff 0) ^ 2 = 0) ∧
  (InQuasiNC 2 (fun n => n * n) detF2Bool ∧
    (∀ P : ℕ, 0 < P → ∃ p : ℕ, p.Prime ∧ p ≤ 16 * (Nat.log 2 P + 4) ^ 2 ∧ ¬ (p ∣ P)) ∧
    (allBipPM3.filter (fun M => M.inGraph k33BipGraph)).length = 6) ∧
  Primrec₂ PNP.ConstructiveKarpLipton.firstHardTable

/-- **Bridge 3 (`bridge_arz_ra_spl_vs_fgt16_quasinc`).** Nonuniform isolation advice (the counting
Isolation Lemma plus a union bound over all `2^{n²}` graphs) places perfect matching and `NL`-complete
reachability in `SPL/poly`, contrasting with `FGT '16`'s deterministic, advice-free `quasi-NC²`
isolation via small primes. **Scope guard:** this is strictly nonuniform; uniform `PM ∈ SPL`
(`OpenUniformSPLForMatching`) and `PM ∈ NC` (`OpenGeneralGraphPMInNC`) are neither proved nor
refuted here. The natural-proofs barrier's hard truth table stays primitive recursive. -/
theorem bridge_arz_ra_spl_vs_fgt16_quasinc : SPLIsolationBridge :=
  ⟨arz99_exists_isolating_pm_advice,
   fun n hn G hcoeff => by
     obtain ⟨_, _, _, h⟩ := arz99_pm_in_spl_poly n hn G hcoeff
     exact h,
   fun n hn s t G hcoeff => by
     obtain ⟨_, _, _, h⟩ := ra00_reach_in_spl_poly n hn s t G hcoeff
     exact h,
   fun 𝓕 h𝓕 K => isolation_lemma_count 𝓕 h𝓕 K,
   fun G L h => ⟨spl_subset_ceqL G h, spl_subset_coCeqL G h⟩,
   ⟨witness_k33_gap_values.1, witness_k33_gap_values.2.1⟩,
   ⟨detF2_in_quasiNC2, exists_small_isolating_prime, witness_fgt16_gt17_decide.1⟩,
   PNP.NaturalProofsBarrier.firstHardTable_primrec⟩

/-! ## Section 4: Peano-free synthesis and the Peano-isolated capstone -/

/-- **Unconditional Peano-free core synthesis (`subnc2_linear_algebra_and_spl_core_synthesis`).**
All three bridges hold without any consistency assumption. -/
theorem subnc2_linear_algebra_and_spl_core_synthesis :
    MulmuleyBerkowitzNCRankBridge ∧ CountingClassRankBridge ∧ SPLIsolationBridge :=
  ⟨bridge_mulmuley_rank_berkowitz_and_ncrank, bridge_bdhm_abo_counting_and_permanent,
   bridge_arz_ra_spl_vs_fgt16_quasinc⟩

/-- **Peano grand-barrier bridge (`bridge_peano_grand_barrier`).** Under
`Consistent Peano`, the `P ≠ NP`-statement equivalence and the `PA`-unprovability of the
relativization counterexample from `PNP.GrandBarrierSynthesis`. -/
theorem bridge_peano_grand_barrier
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord ↔
        ¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) :=
  ⟨PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩

/-- **Unified capstone (`subnc2_linear_algebra_and_spl_grand_capstone`).** The Peano-free
synthesis together with the Peano-conditional grand-barrier bridge: sub-`NC²` linear algebra
(arbitrary-field rank, `Mod_p L` / `AC⁰(C_=L)` rank, `SPL/poly` isolation) is fully compatible
with the existing barrier landscape and does not touch the open `P` vs. `NP` question. -/
theorem subnc2_linear_algebra_and_spl_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (MulmuleyBerkowitzNCRankBridge ∧ CountingClassRankBridge ∧ SPLIsolationBridge) ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord ↔
          ¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨subnc2_linear_algebra_and_spl_core_synthesis, bridge_peano_grand_barrier⟩

end PNP.SubNC2LinearAlgebraAndSPLAtlas
