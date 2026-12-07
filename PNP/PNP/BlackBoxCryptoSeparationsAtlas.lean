/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RTV04BlackBoxReductionTaxonomyCore
import PNP.IR89HeavyQueryKeyAgreementBarrierCore
import PNP.Simon98CollisionOracleCRHFBarrierCore
import PNP.ImpagliazzoFiveWorldsCore
import PNP.ImpagliazzoLevinFiveWorlds
import PNP.OracleCounterexample
import PNP.GKRSTFNPBlackBoxAndMonotoneSeps
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Black-Box Cryptographic Separations Unified Atlas (`RTV04`, `IR89`, `Simon98`, `GKMRV00`)

This atlas bridges the formalized black-box cryptographic separation stack (`PNP.RTV04`,
`PNP.IR89`, `PNP.Simon98`) with the six live repository barrier and complexity-world anchors
without any direct `Mathlib` imports:

1. **Impagliazzo's Five Worlds & Leftover Hash Bridge (`PNP.ImpagliazzoFiveWorldsCore`,
   `PNP.ImpagliazzoLevinFiveWorlds`):**
   Instantiates `PNP.RTV04.FiveWorldsUniverse` directly over clocked `BinaryMachine` complexity
   classes (`pnpConcreteFiveWorlds`), proves exact world-by-world `↔` equivalences
   (`fiveWorlds_bridge_iff`), and links `five_worlds_partition_universe`,
   `leftover_hash_l1_bound`, and `existsPKC_implies_existsOWF` with `RTV04`, `OWP ⇏_BB KA`,
   `OWP ⇏_BB CRHF`, and `PKE ⇏_BB OT`.
2. **Total Search & Monotone Landscape Bridge (`PNP.GKRSTFNPBlackBoxAndMonotoneSeps`):**
   Unites black-box cryptographic primitive separations (`RTV04`, `IR89`, `Simon98`, `GKMRV00`)
   with unconditional `TFNP^{dt}` query separations (`gkrs_blackbox_tfnp_separations`) and the
   4-row monotone lifting landscape (`gkrs_monotone_landscape_corollaries`).
3. **Razborov–Rudich Natural Proofs Bridge (`PNP.NaturalProofsBarrier`):**
   Connects cryptographic `PRF` barriers (`razborov_rudich_natural_proofs_barrier`) and
   anti-large evasion (`firstHardTable_useful_yet_anti_large`) with `OWP ⇏_BB KA`,
   `OWP ⇏_BB CRHF`, `PKE ⇏_BB OT`, and the uniform-`w` `Coll` sharpness guard.
4. **Unconditional Relativization & Seven-Way Synthesis (`PNP.OracleCounterexample`,
   `PNP.GrandBarrierSynthesis`):**
   Packages choice-free circuit lower bounds (`unconditional_constructive_separations_choice_free`),
   the 7-way `¬InP satWord` equivalence (`seven_way_not_inP_satWord_equivalence`), and
   non-consistency-dependent oracle counterexample facts alongside the black-box crypto core.
5. **Final `Peano` Consistency Capstone (`black_box_crypto_separations_peano_capstone`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final
   theorem uniting all black-box cryptographic separations with `o05_same_oracle_counterexample`,
   `o07_simultaneous_q1_q4_failure`, `o08_extensional_equality_separation`, and
   `four_barrier_and_escape_route_synthesis`.

Literature context:
* Reingold, Trevisan, & Vadhan (2004), *"Notions of Reducibility between Cryptographic
  Primitives"*, TCC 2004 (`doi:10.1007/978-3-540-24638-1_1`).
* Impagliazzo (1995), *"A personal view of average-case complexity"*, SCT 1995
  (`doi:10.1109/SCT.1995.514853`).
* Impagliazzo & Rudich (1989), *"Limits on the provable consequences of one-way
  permutations"*, STOC 1989 (`doi:10.1145/73007.73012`).
* Merkle (1978), *"Secure communications over insecure channels"*, CACM 21(4):294–299
  (`doi:10.1145/359460.359473`).
* Barak & Mahmoody-Ghidary (2009), *"Merkle Puzzles Are Optimal"*, CRYPTO 2009
  (`doi:10.1007/978-3-642-03356-8_22`); Barak & Mahmoody (2017), *J. Cryptology*
  (`doi:10.1007/s00145-016-9233-9`).
* Simon (1998), *"Finding collisions on a one-way street"*, EUROCRYPT 1998
  (`doi:10.1007/BFb0054137`).
* Gertner, Kannan, Malkin, Reingold, & Viswanathan (2000), *"The relationship between public
  key encryption and oblivious transfer"*, FOCS 2000 (`doi:10.1109/SFCS.2000.892121`).
-/

set_option autoImplicit false

namespace PNP.BlackBoxCryptoSeparationsAtlas

open PNP.RTV04
open PNP.IR89
open PNP.Simon98

/-! ## Section 1: Impagliazzo Five Worlds & Leftover Hash Bridge -/

/-- Concrete `PNP.RTV04.FiveWorldsUniverse` instantiated from the clocked `BinaryMachine`
complexity classes and cryptographic primitives of `PNP.ImpagliazzoFiveWorldsCore` and
`PNP.ImpagliazzoLevinFiveWorlds`. -/
def pnpConcreteFiveWorlds : FiveWorldsUniverse where
  pEqNP := PNP.ImpagliazzoLevinFiveWorlds.AllInNPInP
  distNPHard := ¬ PNP.ImpagliazzoLevinFiveWorlds.AllDistNPInHeurBPP
  existsOWF := PNP.ImpagliazzoFiveWorldsCore.ExistsOWF
  existsPKC := PNP.ImpagliazzoFiveWorldsCore.ExistsPKC
  alg_collapses_distNP := fun hA hNot =>
    hNot (PNP.ImpagliazzoLevinFiveWorlds.algorithmica_implies_distNP_in_heurBPP hA)
  owf_implies_distNPHard :=
    PNP.ImpagliazzoLevinFiveWorlds.existsOWF_implies_distNP_not_in_heurBPP
  pkc_implies_owf :=
    PNP.ImpagliazzoFiveWorldsCore.existsPKC_implies_existsOWF

/-- Exact world-by-world equivalence between `pnpConcreteFiveWorlds` and
`PNP.ImpagliazzoLevinFiveWorlds` across all five complexity worlds. -/
theorem fiveWorlds_bridge_iff :
    (pnpConcreteFiveWorlds.Algorithmica ↔ PNP.ImpagliazzoLevinFiveWorlds.Algorithmica) ∧
    (pnpConcreteFiveWorlds.Heuristica ↔ PNP.ImpagliazzoLevinFiveWorlds.Heuristica) ∧
    (pnpConcreteFiveWorlds.Pessiland ↔ PNP.ImpagliazzoLevinFiveWorlds.Pessiland) ∧
    (pnpConcreteFiveWorlds.Minicrypt ↔ PNP.ImpagliazzoLevinFiveWorlds.Minicrypt) ∧
    (pnpConcreteFiveWorlds.Cryptomania ↔ PNP.ImpagliazzoLevinFiveWorlds.Cryptomania) := by
  refine ⟨Iff.rfl, ?_, Iff.rfl, Iff.rfl, Iff.rfl⟩
  constructor
  · rintro ⟨hNotP, hNotNotHeur⟩
    refine ⟨hNotP, ?_⟩
    by_contra hNotHeur
    exact hNotNotHeur hNotHeur
  · rintro ⟨hNotP, hHeur⟩
    exact ⟨hNotP, fun hNot => hNot hHeur⟩

/-- **Bridge 1 (`bb_crypto_five_worlds_and_lhl_bridge`):**
Unites the RTV04 taxonomy (`rtv04_taxonomy_and_five_worlds_summary`), `IR89` / `BM09` `O(m²)`
key-agreement barrier, `Simon98` `OWP ⇏_BB CRHF` + mandatory uniform-`w` guard, `GKMRV00`
`PKE ⇏_BB OT`, Impagliazzo–Levin's concrete Five Worlds partition
(`five_worlds_partition_universe`), `existsPKC_implies_existsOWF`, and the discrete Leftover Hash
Lemma (`leftover_hash_l1_bound`). -/
theorem bb_crypto_five_worlds_and_lhl_bridge :
    -- (1) Concrete Five Worlds partition + `pnpConcreteFiveWorlds` equivalence:
    ((PNP.ImpagliazzoLevinFiveWorlds.Algorithmica ∨
      PNP.ImpagliazzoLevinFiveWorlds.Heuristica ∨
      PNP.ImpagliazzoLevinFiveWorlds.Pessiland ∨
      PNP.ImpagliazzoLevinFiveWorlds.Minicrypt ∨
      PNP.ImpagliazzoLevinFiveWorlds.Cryptomania) ∧
     (PNP.ImpagliazzoFiveWorldsCore.ExistsPKC → PNP.ImpagliazzoFiveWorldsCore.ExistsOWF) ∧
     (pnpConcreteFiveWorlds.Minicrypt ↔ PNP.ImpagliazzoLevinFiveWorlds.Minicrypt)) ∧
    -- (2) Leftover Hash Lemma L₁ bound from `ImpagliazzoFiveWorldsCore`:
    (∀ (d t : Nat) (S : List PNP.ImpagliazzoFiveWorldsCore.Word),
      S.Nodup → (∀ x ∈ S, x.length = d) →
      let K := PNP.ConstructiveKarpLipton.wordsOfLen (t * (d + 1))
      let Z := PNP.ConstructiveKarpLipton.wordsOfLen t
      let pairs := K.flatMap fun key => Z.map fun z => (key, z)
      let M : Int := (2 ^ (t * (d + 1)) * 2 ^ t : Nat)
      ((pairs.map fun p => (Int.natAbs ((2 ^ t *
          PNP.ImpagliazzoFiveWorldsCore.hashCount d t S p.1 p.2 : Int) -
          (S.length : Int)) : Int)).sum) ^ 2 ≤ M ^ 2 * (2 ^ t : Int) * (S.length : Int)) ∧
    -- (3) RTV04 taxonomy + IR89/BM09 + Simon98 + uniform-w guard + GKMRV00:
    ((∀ {Oracle ImplP AdvP ImplQ AdvQ : Type}
        (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
        (P : PrimitiveSpec Oracle ImplP AdvP)
        (Q : PrimitiveSpec Oracle ImplQ AdvQ),
        (C.IsFBB P Q → C.IsSBB P Q) ∧
        (C.IsSBB P Q → C.IsWBB P Q) ∧
        (C.IsWBB P Q → C.IsRelativizing P Q) ∧
        (C.HasOracleSeparation P Q ↔ ¬ C.IsRelativizing P Q)) ∧
     (∀ (N m qAdv : Nat), 2 * (qAdv + 1) < N →
        ∀ (W : List (ExecutionRun N (N + 1))), (∀ w ∈ W, w.queriesAB.length ≤ m) →
        ∀ tEve : HeavyEveTree N (N + 1) 1 (4 * m) [] W,
          sumEveQueries tEve ≤ 4 * (m * m) * W.length) ∧
     (∀ (N D R qF qC s : Nat), 2 * (qF + 2 * qC * s + 1) < N → 2 * R ≤ D →
        ∀ h : Fin D → Fin R, totalCollWeight h ≤ 2 * collCollisionWeight h) ∧
     (∀ {N : Nat} (f : Fin N → Fin N), Function.Injective f → ∀ xStar : Fin N,
        let yStar := f xStar
        let F := fiber (fun u => (chosenWAttackCircuit yStar u).eval f) yStar
        F.length = 2 ∧
        2 * (F.filter (fun u => decide (u.val = xStar.val + 1))).length = F.length)) := by
  refine ⟨⟨PNP.ImpagliazzoLevinFiveWorlds.five_worlds_partition_universe.1,
      PNP.ImpagliazzoFiveWorldsCore.existsPKC_implies_existsOWF, fiveWorlds_bridge_iff.2.2.2.1⟩,
    fun d t S hNd hLen => PNP.ImpagliazzoFiveWorldsCore.leftover_hash_l1_bound d t S hNd hLen,
    ⟨fun C P Q => ⟨C.fbb_implies_sbb, C.sbb_implies_wbb, C.wbb_implies_relativizing,
        C.oracle_separation_iff_not_relativizing P Q⟩,
     fun N m qAdv _ W hm tEve => heavyEve_bm09_quadratic_bound hm tEve,
     fun N D R qF qC s hN hComp h => (simon98_owp_not_bb_crhf N D R qF qC s hN hComp).2.1 h,
     fun f hinj xStar =>
        let h := collBad_breaks_owp_in_one_query f hinj xStar
        ⟨h.1, h.2.2⟩⟩⟩

/-! ## Section 2: `GKRSTFNPBlackBoxAndMonotoneSeps` Bridge -/

/-- **Bridge 2 (`bb_crypto_and_gkrs_tfnp_bridge`):**
Connects cryptographic black-box query separations (`RTV04`, `IR89`, `Simon98`, `GKMRV00`) with
unconditional black-box `TFNP^{dt}` query-tree separations (`FP^{dt} ⊊ {PLS, PPAD, PPA, PPP}^{dt}`,
`PLS^{dt} ⋈ PPA^{dt}`, `PPA_p^{dt} ⋈ PPA_q^{dt}`, `PPP^{dt} ⊈ PPA^{dt}`) and the 4-row GKRS
monotone lifting landscape (`PNP.GKRSTFNPBlackBoxAndMonotoneSeps`). -/
theorem bb_crypto_and_gkrs_tfnp_bridge :
    -- (1) GKRS unconditional black-box TFNP^{dt} separations:
    (PNP.BCEIPTFNP.QueryClassStrictSubset PNP.GKRSQueryTFNPDuality.InFP PNP.QueryTFNP.InPLS ∧
     PNP.BCEIPTFNP.QueryClassStrictSubset PNP.GKRSQueryTFNPDuality.InFP PNP.QueryTFNP.InPPP ∧
     PNP.BCEIPTFNP.QueryClassIncomparable PNP.QueryTFNP.InPLS PNP.QueryTFNP.InPPA ∧
     PNP.BCEIPTFNP.QueryClassIncomparable PNP.QueryTFNP.InPPA PNP.QueryTFNP.InPPP) ∧
    -- (2) GKRS monotone mNC¹ ⊊ mNL ⊊ mP & exponential mSP_{𝔽₂} vs mP separation:
    (PNP.MonotoneNCHierarchyCore.IsMonotoneFamily
        PNP.MonotoneNCHierarchySeparations.pyrGenPolyFamily ∧
     PNP.MonotoneNCHierarchyCore.InMonotoneP
        PNP.MonotoneNCHierarchySeparations.pyrGenPolyFamily ∧
     ¬ PNP.MonotoneNCHierarchyCore.InMonotoneNC
        PNP.MonotoneNCHierarchySeparations.pyrGenPolyFamily) ∧
    -- (3) Choice-free finite IR89 & Simon98 sharpness witnesses + OWP ⇏_BB CRHF / KA:
    ((queryHits 0 finiteSampleRuns = 4 ∧
      sumEveQueries finiteSampleEve ≤ 4 * (2 * 2) * finiteSampleRuns.length) ∧
     (let h : Fin 5 → Fin 4 := fun u => (chosenWAttackCircuit (2 : Fin 4) u).eval id
      fiber h 2 = [0, 3] ∧ (fiber h 2).length = 2) ∧
     (∃ P Q, polyScheduleContext.IsSBB P Q ∧ ¬ polyScheduleContext.IsFBB P Q) ∧
     (∃ P Q, polyScheduleContext.IsWBB P Q ∧ ¬ polyScheduleContext.IsSBB P Q)) := by
  have htfnp := PNP.GKRSTFNPBlackBoxAndMonotoneSeps.gkrs_blackbox_tfnp_separations
  have hmono := PNP.GKRSTFNPBlackBoxAndMonotoneSeps.gkrs_monotone_landscape_corollaries
  refine ⟨⟨htfnp.1.1, htfnp.1.2.2.2, htfnp.2.2.2.1, htfnp.2.2.2.2.2.2.2.1⟩,
    ⟨hmono.1.1.1, hmono.1.1.2.1, hmono.1.1.2.2.2.1⟩,
    ⟨⟨ir89_finite_decide_witness.1, ir89_finite_decide_witness.2.2.2.2⟩,
     ⟨collBad_finite_sharpness_decide_witness.1, collBad_finite_sharpness_decide_witness.2.1⟩,
     ⟨_, _, sbb_strictly_weaker_than_fbb⟩, ⟨_, _, wbb_strictly_weaker_than_sbb⟩⟩⟩

/-! ## Section 3: `NaturalProofsBarrier` Bridge -/

/-- **Bridge 3 (`bb_crypto_and_natural_proofs_bridge`):**
Links Razborov–Rudich's Natural Proofs barrier (`razborov_rudich_natural_proofs_barrier`) and
anti-largeness evasion (`firstHardTable_useful_yet_anti_large`,
`firstHardTable_anti_large_against_quasipoly`) with black-box cryptographic separations
(`OWP ⇏_BB KA`, `OWP ⇏_BB CRHF`, `PKE ⇏_BB OT`, and the `RTV04` strictness hierarchy). -/
theorem bb_crypto_and_natural_proofs_bridge :
    -- (1) Razborov–Rudich PRF metatheorem & anti-large evasion:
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
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
    -- (2) Black-box separations in `RTV04` (SBB/WBB/Rel/BaseSBB + IR89 + Simon98 + GKMRV00):
    ((∃ P Q, polyScheduleContext.IsBaseSBB false P Q ∧ ¬ polyScheduleContext.IsRelativizing P Q) ∧
     (∃ P Q, polyScheduleContext.IsRelativizing P Q ∧ ¬ polyScheduleContext.IsWBB P Q) ∧
     (∀ {D R : Nat} (h : Fin D → Fin R),
        (D - R) * fact D ≤ collCollisionWeight h ∧
        (2 * R ≤ D → totalCollWeight h ≤ 2 * collCollisionWeight h)) ∧
     (∀ (K R C m qAdv : Nat), 2 * (qAdv + 1) < K →
        ∀ (O₀ : IdealPKEOracle K R C) (W : List (ExecutionRun K C)),
          (∀ w ∈ W, w.queriesAB.length ≤ m) →
          ∀ tEve : HeavyEveTree K C 1 (4 * m) [] W,
            (∀ sk m_bit r, O₀.dec sk (O₀.enc (O₀.gen sk) m_bit r) = some m_bit) ∧
            sumEveQueries tEve ≤ 4 * (m * m) * W.length)) := by
  refine ⟨⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
      fun S hS => let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
        ⟨h.1, h.2.1⟩⟩,
    ⟨⟨_, _, base_sbb_not_relativizing.1, base_sbb_not_relativizing.2.2.1⟩,
     ⟨_, _, relativizing_strictly_weaker_than_wbb.1, relativizing_strictly_weaker_than_wbb.2.1⟩,
     fun h => simon_coll_collision_weight_ge h,
     fun K R C m qAdv hK O₀ W hm tEve =>
        let h := gkmrv_pke_not_bb_ot K R C m qAdv hK O₀ W hm tEve
        ⟨h.1, h.2.2.1⟩⟩⟩

/-! ## Section 4: Unconditional `OracleCounterexample` & `GrandBarrierSynthesis` Bridge -/

/-- **Bridge 4 (`bb_crypto_and_grand_unconditional_bridge`):**
Unites the non-`Consistent Peano` parts of `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free`, `seven_way_not_inP_satWord_equivalence`)
and `PNP.OracleCounterexample` (`inPA_satBool_counterexampleOracle`,
`counterexampleExists_nat`, `pa_counterexample_exists_cert`, `pa_counterexample_psi_forces_cutoff`)
with the full `RTV04`/`IR89`/`Simon98` black-box cryptographic separation stack. -/
theorem bb_crypto_and_grand_unconditional_bridge :
    -- (1) Choice-free unconditional circuit lower bounds & 7-way ¬InP satWord equivalence:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ((¬ SATCertificate.InP SATCertificate.satWord) ↔
       (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) ∧
    -- (2) Non-consistency-dependent relativized oracle facts (`OracleCounterexample`):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     PNP.OracleCounterexample.counterexampleExists.Evalb (M := Nat) ![] ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊢ PNP.OracleCounterexample.counterexampleExists)) ∧
    -- (3) Complete black-box cryptographic taxonomy & separations:
    ((∀ {Oracle ImplP AdvP ImplQ AdvQ : Type}
        (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
        (P : PrimitiveSpec Oracle ImplP AdvP)
        (Q : PrimitiveSpec Oracle ImplQ AdvQ),
        (C.IsFBB P Q → C.IsSBB P Q) ∧
        (C.IsSBB P Q → C.IsWBB P Q) ∧
        (C.IsWBB P Q → C.IsRelativizing P Q)) ∧
     (∀ (N m qAdv : Nat), 2 * (qAdv + 1) < N →
        ∀ (W : List (ExecutionRun N (N + 1))), (∀ w ∈ W, w.queriesAB.length ≤ m) →
        ∀ tEve : HeavyEveTree N (N + 1) 1 (4 * m) [] W,
          sumEveQueries tEve ≤ 4 * (m * m) * W.length) ∧
     (∀ (N D R qF qC s : Nat), 2 * (qF + 2 * qC * s + 1) < N → 2 * R ≤ D →
        ∀ h : Fin D → Fin R, totalCollWeight h ≤ 2 * collCollisionWeight h)) := by
  have hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  refine ⟨⟨hc.2.1, h7.1⟩,
    ⟨PNP.OracleCounterexample.inPA_satBool_counterexampleOracle,
     PNP.OracleCounterexample.counterexampleExists_nat,
     PNP.OracleCounterexample.pa_counterexample_exists_cert⟩,
    ⟨fun C P Q => ⟨C.fbb_implies_sbb, C.sbb_implies_wbb, C.wbb_implies_relativizing⟩,
     fun N m qAdv _ W hm tEve => heavyEve_bm09_quadratic_bound hm tEve,
     fun N D R qF qC s hN hComp h => (simon98_owp_not_bb_crhf N D R qF qC s hN hComp).2.1 h⟩⟩

/-! ## Section 5: Final `Peano` Consistency Capstone -/

/-- **Final `Peano` Capstone (`black_box_crypto_separations_peano_capstone`):**
Unites the entire black-box cryptographic separation framework (`RTV04` taxonomy + strictness,
`IR89`/`Merkle`/`BM09` `O(m²)` key-agreement barrier, `Simon98` `OWP ⇏_BB CRHF` + uniform-`w`
guard, `GKMRV00` `PKE ⇏_BB OT`) with Impagliazzo's Five Worlds, `GKRS` black-box `TFNP^{dt}`
separations, Razborov–Rudich Natural Proofs, `GrandBarrierSynthesis` four-barrier synthesis, and
`OracleCounterexample` (`o05`, `o07`, `o08`). `[FFL.Entailment.Consistent Peano]` is isolated
strictly to this final capstone theorem. -/
theorem black_box_crypto_separations_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) RTV04 taxonomy, strictness hierarchy, and Impagliazzo's Five Worlds:
    ((∀ U : FiveWorldsUniverse,
        U.Algorithmica ∨ U.Heuristica ∨ U.Pessiland ∨ U.Minicrypt ∨ U.Cryptomania) ∧
     (pnpConcreteFiveWorlds.Minicrypt ↔ PNP.ImpagliazzoLevinFiveWorlds.Minicrypt) ∧
     (∃ P Q, polyScheduleContext.IsSBB P Q ∧ ¬ polyScheduleContext.IsFBB P Q) ∧
     (∃ P Q, polyScheduleContext.IsWBB P Q ∧ ¬ polyScheduleContext.IsSBB P Q) ∧
     (∃ P Q, polyScheduleContext.IsRelativizing P Q ∧ ¬ polyScheduleContext.IsWBB P Q) ∧
     (∃ P Q, polyScheduleContext.IsBaseSBB false P Q ∧ ¬ polyScheduleContext.IsRelativizing P Q)) ∧
    -- (2) IR89/BM09 O(m²) KA barrier, Simon98 OWP ⇏_BB CRHF + uniform-w guard, GKMRV00 PKE ⇏_BB OT:
    ((queryHits 0 finiteSampleRuns = 4 ∧
      sumEveQueries finiteSampleEve ≤ 4 * (2 * 2) * finiteSampleRuns.length) ∧
     (let h : Fin 5 → Fin 4 := fun u => (chosenWAttackCircuit (2 : Fin 4) u).eval id
      fiber h 2 = [0, 3] ∧ (fiber h 2).length = 2) ∧
     (∀ {N : Nat} (f : Fin N → Fin N), Function.Injective f → ∀ xStar : Fin N,
        (fiber (fun u => (chosenWAttackCircuit (f xStar) u).eval f) (f xStar)).length = 2) ∧
     (∀ {D R : Nat} (h : Fin D → Fin R),
        2 * R ≤ D → totalCollWeight h ≤ 2 * collCollisionWeight h)) ∧
    -- (3) GKRS black-box TFNP^{dt} & Natural Proofs bridges:
    (PNP.BCEIPTFNP.QueryClassIncomparable PNP.QueryTFNP.InPLS PNP.QueryTFNP.InPPA ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) ∧
    -- (4) `OracleCounterexample` (`O05`, `O07`, `O08`) & `GrandBarrierSynthesis` four-barrier synthesis:
    ((¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
     (∀ e : Nat, FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexamplePsi/[(↑e : FFL.FirstOrder.ClosedTerm ℒₒᵣ)]) ∧
     (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])))) := by
  have hrtv := rtv04_taxonomy_and_five_worlds_summary
  have hb1 := bb_crypto_five_worlds_and_lhl_bridge
  have hb2 := bb_crypto_and_gkrs_tfnp_bridge
  have hb3 := bb_crypto_and_natural_proofs_bridge
  have hb4 := bb_crypto_and_grand_unconditional_bridge
  have ho5 := PNP.OracleCounterexample.o05_same_oracle_counterexample
  have ho7 := PNP.OracleCounterexample.o07_simultaneous_q1_q4_failure
  have ho8 := PNP.OracleCounterexample.o08_extensional_equality_separation
  have hgrand := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨hrtv.2.2.1, hb1.1.2.2, hrtv.2.1.1, hrtv.2.1.2.1, hrtv.2.1.2.2.1, hrtv.2.1.2.2.2⟩,
    ⟨hb2.2.2.1, hb2.2.2.2.1, fun f hinj xStar => (collBad_breaks_owp_in_one_query f hinj xStar).1,
     fun h hComp => (hb3.2.2.2.1 h).2 hComp⟩,
    ⟨hb2.1.2.2.1, hgrand.2.1.1⟩,
    ⟨⟨ho7.1, ho7.2.2.2.1, ho7.2.2.2.2.2.2.2.1, ho7.2.2.2.2.2.2.2.2.2, ho8.2.2.2.2.2.2.1⟩,
     ho5.2.2.2.2.2.1, hb4.1⟩⟩

end PNP.BlackBoxCryptoSeparationsAtlas
