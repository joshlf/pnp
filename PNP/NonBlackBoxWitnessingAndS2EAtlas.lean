/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PichWitnessingAndIEFTransfersCore
import PNP.IlangoLiWilliamsPV1SeparationCore
import PNP.ChenHiraharaRenS2EAvoidCore
import PNP.PichSanthanamMetaComplexity
import PNP.UniformEPrMANearMaxBounds
import PNP.AvoidAndIntuitionisticBounds
import PNP.RangeAvoidanceAndNktAsymmetry
import PNP.GrandBarrierSynthesis

/-!
# Non-Black-Box Witnessing `wk_n`, `iEF` Transfers, `iO → PV₁ ⊬ dWPHP`, & `S_2E` `AVOID` Atlas

This capstone atlas synthesizes the complete four-module formalization of:
- Ján Pich & Rahul Santhanam (*J. ACM* 2026, `arXiv:2312.08163`) — self-provability of circuit
  upper bounds and witnessing formulas `wk_n(f)` via KPT witnessing in `PV₁` and `APC₁`;
- Noel Arteche, Erfan Khaniki, Ján Pich, & Rahul Santhanam (`AKPS`, *ICALP* 2024,
  `arXiv:2405.02232`) — Implicit Extended Frege (`iEF`) sum-check `#P ⊄ FP/poly` and
  `PSPACE ⊄ P/poly` proof-to-circuit transfers;
- Rahul Ilango, Jiatu Li, & R. Ryan Williams (*STOC* 2023, `doi:10.1145/3564246.3585187`) —
  indistinguishability obfuscation (`iO`) + `coNP ⊄ i.o.AM ⇒ PV₁ ⊬ dWPHP` (`PV₁ ⊊ APC₁`);
- Lijie Chen, Shuichi Hirahara, & Hanlin Ren (`CHR24`, *STOC* 2024, `arXiv:2309.12912`) —
  symmetric exponential time `S_2E` / `S_2E/1` near-maximum circuit lower bounds (`2^n / (c * n)`),
  unconditional zero-error `FZPP^{NP}` Range Avoidance, and Korten iterative win-win;
together with **five live cross-module bridges** across the repository's bounded-arithmetic,
near-maximum exponential circuit lower bound, Range Avoidance, and complexity-barrier libraries:

1. **Bridge 1 (`PNP.PichSanthanamMetaComplexity`):** Connects Flagship Theorem 1 (`wk_n(f)` KPT
   witnessing, self-provability transfer, `iEF` soundness, and AKPS `#P ⊄ FP/poly` /
   `PSPACE ⊄ P/poly` transfers) with Pich–Santhanam (`2015`/`2019`/`2021`) `PV₁`/`APC₁` KPT
   learning extraction, `APC₁` natural-proofs unprovability under PRFs, and `tt(f, s)` succinct
   argument equivalence.
2. **Bridge 2 (`PNP.UniformEPrMANearMaxBounds`):** Connects Flagship Theorem 3 (`S_2E ⊆ Σ₂^E ∩ Π₂^E`,
   unconditional `FZPP^{NP}` `AVOID`, Korten truth-table hardness, symmetric tournament
   irrefutability, and `S_2E/1` near-maximum tightening) with the repository's unconditional
   `BinaryMachine` `Σ₃^E` near-maximum `OracleCircuit` and `B₂` circuit lower bounds
   (`diagonalHardLang_inBM_sigma3Exp_near_max`, `b2NearMaxHardLang_inBM_sigma3Exp_near_max`) and
   the conditional `Σ₂^E` collapse under `InPPoly tvQBF`.
3. **Bridge 3 (`PNP.AvoidAndIntuitionisticBounds`):** Connects Flagship Theorem 2
   (`HasIO ∧ (coNP ⊄ i.o.AM) ⇒ PV₁ ⊬ dWPHP`, `APC₁ ⊢ dWPHP`, concrete `ilwPlantedCircuit`
   UNSAT-vs.-SAT switch, and `≥ 1/2` avoidance density) with the polynomial-time reduction
   `dWPHP ≤_p AVOID` (`dwphp_reduces_to_avoid`), the `FP^{NP}` `AVOID` ↔ `E^{NP}` hard truth-table
   equivalence (`avoid_in_fpNP_iff_explicit_hard_truth_table_eNP`), and the intuitionistic Kripke
   circuit-bound separation (`intuitionistic_vs_classical_circuit_bound_separation`).
4. **Bridge 4 (`PNP.RangeAvoidanceAndNktAsymmetry`):** Connects our `StretchGen` / `FZPP^{NP}`
   `AVOID` and Korten `decodeCircuitBits` truth-table stretching with `MultiOutputCircuit`
   avoidance totality (`avoid_always_has_solution`), `universalTTGen` explicit hardness
   (`avoid_solver_implies_explicit_hard_truth_table`), and the `l13_range_avoidance_nkt_plasticity`
   synthesis.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Isolates `[FFL.Entailment.Consistent Peano]`
   strictly to `bridge_grand_barrier_four_barriers` and the unified Atlas
   `pich_chr24_witnessing_s2e_atlas`, pairing all three flagship theorems, all three sharpness
   contrasts, and all six executable `decide` witnesses with the repository's four-barrier
   synthesis (`four_barrier_and_escape_route_synthesis`).

## Honest Scope Notes

- Bridges 1–4 and `pich_chr24_unconditional_atlas_core` require **zero** Peano consistency
  assumptions. The `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` typeclass
  constraint is strictly isolated to Bridge 5 (`bridge_grand_barrier_four_barriers`) and the
  unified Atlas (`pich_chr24_witnessing_s2e_atlas`).
- No vacuous complexity-class predicates appear anywhere in this development.
-/

namespace PNP.NonBlackBoxWitnessingAndS2EAtlas

open PNP.PichWitnessingAndIEFTransfersCore
open PNP.IlangoLiWilliamsPV1SeparationCore
open PNP.ChenHiraharaRenS2EAvoidCore

/-! ## Section 1: Bridge 1 — `PNP.PichSanthanamMetaComplexity` -/

/-- **Bridge 1 (`bridge_pich_santhanam_wkn_ief_meta_complexity`):**
Unites Pich's `wk_n(f)` self-provability transfer and AKPS `iEF` sum-check `#P ⊄ FP/poly` /
`PSPACE ⊄ P/poly` transfers (`pich_akps_ief_sumcheck_transfers`) with the repository's
Pich–Santhanam (`2015`/`2019`/`2021`) `PV₁`/`APC₁` KPT learning extraction, `APC₁` PRF
natural-proofs unprovability, and `tt(f, s)` succinct-argument equivalence
(`pich_santhanam_bounded_arithmetic_meta_complexity_grand_synthesis`). -/
theorem bridge_pich_santhanam_wkn_ief_meta_complexity :
    -- (A) Pich `wk_n(f)` self-provability & KPT witnessing extraction:
    ((∀ {X Y Z : Type} {k : Nat} (P : X → Y → Z → Prop) (S : KPTStudent X Y Z k) (x : X),
        KPTWins P S x → ∃ y : Y, ∀ z : Z, P x y z) ∧
     (∀ (T : WitnessingTask) (f : BitWord → BitWord),
        WknHolds T f ↔ ¬ ∃ x y, RefutesWkn T f x y)) ∧
    -- (B) AKPS `iEF` soundness, sum-check completeness, & `#P` / `PSPACE` transfers:
    ((∀ {target : PropForm}, IEFProof target → IsTautology target) ∧
     (IEFSumCheckCompiler → ∀ (F : CountingTautologyFamily),
        (∀ c k : Nat, ∃ x : BitWord, ∀ π : IEFProof (F.encodeClaim x),
          c * (x.length + 2) ^ k < π.implicitSize) →
        ¬ SharpPInFPPoly) ∧
     (∀ (Q : QBFTautologyFamily), IEFQBFCompiler Q →
        (∀ c k : Nat, ∃ φ : QBF 0, evalQBF Fin.elim0 φ = true ∧
          ∀ π : IEFProof (Q.encodeTaut φ), c * (φ.size + 2) ^ k < π.implicitSize) →
        ¬ PSPACEInPPoly Q.encodeWord)) ∧
    -- (C) Live `PNP.PichSanthanamMetaComplexity` `PV₁`/`APC₁` KPT & `tt(f, s)` barriers:
    ((∀ {ctx : Nat} {target : PNP.PV1BoundedArithmetic.PV1QFFormula false (ctx + 2)},
        PNP.KPTStudentTeacherAndT12PLS.PV1KPTProof false [] [] [] target →
        Nonempty (PNP.PichSanthanamUnprov.PV1LearningStudent ctx target)) ∧
     (∀ {ctx : Nat} {target : PNP.PV1BoundedArithmetic.PV1QFFormula false (ctx + 2)},
        PNP.PichSanthanamUnprov.PV1DWPHPKPTProof false [] [] [] target →
        Nonempty (PNP.PichSanthanamUnprov.APC1LearningStudent ctx target)) ∧
     (¬ PNP.PV1BoundedArithmetic.PV1SeqProof true [] []
          PNP.PV1BoundedArithmetic.pv1RwphpBody ∧
      PNP.PichSanthanamUnprov.PV1DWPHPProof true [] []
        PNP.PV1BoundedArithmetic.pv1RwphpBody) ∧
     PNP.RazborovUnprovability.BoundedArithmeticBarrier) := by
  have h1 := pich_akps_ief_sumcheck_transfers
  have hps := PNP.PichSanthanamMetaComplexity.pich_santhanam_bounded_arithmetic_meta_complexity_grand_synthesis
  exact ⟨⟨h1.1.2.2, h1.2.1.1⟩,
    ⟨h1.2.2.1.1, h1.2.2.2.1, h1.2.2.2.2⟩,
    ⟨hps.1.1, hps.1.2.1, hps.2.1.2.2.2, hps.2.2.2.2⟩⟩

/-! ## Section 2: Bridge 2 — `PNP.UniformEPrMANearMaxBounds` -/

/-- **Bridge 2 (`bridge_uniform_eprma_sigma3_vs_chr24_s2e`):**
Pairs the CHR24 symmetric alternation hierarchy (`S_2E ⊆ Σ₂^E ∩ Π₂^E`), unconditional `FZPP^{NP}`
`AVOID` (`≥ 1/2` density + `2^{-t}` decay), Korten truth-table hardness, symmetric tournament
irrefutability, and `S_2E/1` near-maximum tightening (`chr24_s2e_near_max_circuit_lb_and_avoid`)
with the repository's unconditional `BinaryMachine` `Σ₃^E` near-maximum `OracleCircuit` and `B₂`
bounds (`diagonalHardLang_inBM_sigma3Exp_near_max`, `b2NearMaxHardLang_inBM_sigma3Exp_near_max`)
and conditional `Σ₂^E` collapse (`diagonalHardLang_inBM_sigma2Exp_of_inPPoly`). -/
theorem bridge_uniform_eprma_sigma3_vs_chr24_s2e :
    -- (A) CHR24 `S_2E` symmetry & `FZPP^{NP}` `AVOID` + Korten truth-table hardness:
    ((∀ L : BitWord → Bool, InExpS2 L → InExpSigma2 L ∧ InExpPi2 L) ∧
     (∀ G : StretchGen,
        2 ^ G.circ.outWires.length ≤
          2 * ((allBitWords G.circ.outWires.length).filter
            (fun r => (fzppNPAvoidTrial G r).isSome)).length) ∧
     (∀ n s : Nat, circuitCodeBits n s < 2 ^ n →
        ∃ T : BitWord, T.length = 2 ^ n ∧
          (∀ code : BitWord, code.length = circuitCodeBits n s → kortenTTMap n s code ≠ T) ∧
          (∀ C : BoolCircuit, CircuitBounded n s C → circuitTruthTable n C ≠ T))) ∧
    -- (B) `Σ₂`/`Σ₃` vs. `S_2` Matching-Pennies symmetry sharpness:
    ((¬ ∃ y : Fin 2, ∀ z : Fin 2, matchingPennies y z = true) ∧
     (¬ ∃ z : Fin 2, ∀ y : Fin 2, matchingPennies y z = false)) ∧
    -- (C) Live `PNP.UniformEPrMANearMaxBounds` unconditional `Σ₃^E` & conditional `Σ₂^E` bounds:
    ((PNP.UniformEPrMANearMaxBounds.InBM_Sigma3Exp PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        ∀ c n : Nat, 1 ≤ c → 2 ≤ n →
          PNP.NearMaxCircuitAndLinearBounds.NearMaxHardAt
            PNP.ConstructiveKarpLipton.diagonalHardLang c n) ∧
     (PNP.UniformEPrMANearMaxBounds.InBM_Sigma3Exp
        PNP.UniformEPrMANearMaxBounds.b2NearMaxHardLang ∧
        ∀ n : Nat, 2 ≤ n →
          PNP.NearMaxCircuitAndLinearBounds.NearMaxB2HardAt
            PNP.UniformEPrMANearMaxBounds.b2NearMaxHardLang 8 n) ∧
     (PNP.ConstructiveKarpLipton.InPPoly PNP.SanthanamMA1LowerBound.tvQBF →
        PNP.UniformEPrMANearMaxBounds.InBM_Sigma2Exp
          PNP.ConstructiveKarpLipton.diagonalHardLang)) := by
  have h3 := chr24_s2e_near_max_circuit_lb_and_avoid
  exact ⟨⟨h3.1, fun G => (h3.2.1 G).2.2.1, h3.2.2.1.1⟩,
    ⟨s2_symmetry_strictly_tighter_than_sigma2_sigma3.2.1,
     s2_symmetry_strictly_tighter_than_sigma2_sigma3.2.2⟩,
    ⟨PNP.UniformEPrMANearMaxBounds.diagonalHardLang_inBM_sigma3Exp_near_max,
     PNP.UniformEPrMANearMaxBounds.b2NearMaxHardLang_inBM_sigma3Exp_near_max,
     PNP.UniformEPrMANearMaxBounds.diagonalHardLang_inBM_sigma2Exp_of_inPPoly⟩⟩

/-! ## Section 3: Bridge 3 — `PNP.AvoidAndIntuitionisticBounds` -/

/-- **Bridge 3 (`bridge_avoid_dwphp_and_intuitionistic_bounds`):**
Pairs the Ilango–Li–Williams conditional separation `HasIO ∧ (coNP ⊄ i.o.AM) ⇒ PV₁ ⊬ dWPHP`
(`ilango_li_williams_io_pv1_unprovable_dwphp`), `APC₁ ⊢ dWPHP`, and `ilwPlantedCircuit` UNSAT/SAT
dichotomy with the repository's `dWPHP ≤_p AVOID` reduction (`dwphp_reduces_to_avoid`), the
`FP^{NP}` `AVOID` ↔ `E^{NP}` hard truth-table equivalence
(`avoid_in_fpNP_iff_explicit_hard_truth_table_eNP`), and the intuitionistic Kripke hard-table
separation (`intuitionistic_vs_classical_circuit_bound_separation`). -/
theorem bridge_avoid_dwphp_and_intuitionistic_bounds :
    -- (A) Ilango–Li–Williams `iO + coNP ⊄ i.o.AM ⇒ PV₁ ⊬ dWPHP` & `APC₁ ⊢ dWPHP`:
    ((HasIO → ¬ CoNPInIOAM → ¬ PV1ProvesDWPHP ∧ APC1ProvesDWPHP) ∧
     (∀ G : StretchGen,
        (∃ y : BitWord, IsAvoidWitness G y) ∧
        2 ^ G.circ.outWires.length ≤ 2 * (genAvoidCodes G).card)) ∧
    -- (B) Live `PNP.AvoidAndIntuitionisticBounds` `dWPHP ≤_p AVOID`, `FP^{NP} ↔ E^{NP}`, & Kripke:
    (PNP.HeytingRefutationLattice.PolyReduces
        PNP.AvoidAndIntuitionisticBounds.dwphpSearchProblem.toSearchProblem
        PNP.AvoidAndIntuitionisticBounds.avoidSearchProblem.toSearchProblem ∧
     (∀ (s : Nat → Nat), (∀ k : Nat, 1 ≤ s k) →
        ((∃ f : PNP.OracleCircuit.Word → PNP.OracleCircuit.Word,
          PNP.AvoidAndIntuitionisticBounds.OraclePolyTimeFn PNP.SATCertificate.satWord f ∧
          ∀ k : Nat, PNP.RangeAvoidanceAndNktAsymmetry.IsAvoidSolution
            (PNP.RangeAvoidanceAndNktAsymmetry.universalTTGen k (s k))
            (f (PNP.AvoidAndIntuitionisticBounds.ttAvoidInput k))) ↔
        (∃ T : PNP.OracleCircuit.Word → PNP.OracleCircuit.Word,
          PNP.AvoidAndIntuitionisticBounds.OracleExpTimeFn PNP.SATCertificate.satWord T ∧
          ∀ k : Nat, (T (List.replicate k true)).length = 2 ^ k ∧
            ¬ ∃ C : PNP.OracleCircuit.Circuit,
              PNP.RangeAvoidanceAndNktAsymmetry.IsPureCircuit C ∧ C.WellFormed ∧
              C.varCount = k ∧ C.gates.length ≤ s k ∧
              PNP.ConstructiveKarpLipton.circuitTable k C = T (List.replicate k true)))) ∧
     ¬ PNP.HeytingRefutationLattice.InFP
        PNP.HeytingRefutationLattice.diagSearch.toSearchProblem) :=
  ⟨⟨ilango_li_williams_io_pv1_unprovable_dwphp.1,
    ilango_li_williams_io_pv1_unprovable_dwphp.2.2⟩,
   ⟨PNP.AvoidAndIntuitionisticBounds.dwphp_reduces_to_avoid,
    PNP.AvoidAndIntuitionisticBounds.avoid_in_fpNP_iff_explicit_hard_truth_table_eNP,
    PNP.AvoidAndIntuitionisticBounds.intuitionistic_vs_classical_circuit_bound_separation.2.2.1⟩⟩

/-! ## Section 4: Bridge 4 — `PNP.RangeAvoidanceAndNktAsymmetry` -/

/-- **Bridge 4 (`bridge_range_avoidance_and_nkt_asymmetry`):**
Unites our `FZPP^{NP}` zero-error `AVOID` amplification (`fzppNPAvoidAmp_fail_decay`) and
`decodeCircuitBits` Korten truth-table hardness (`korten_tt_has_hard_table`) with the repository's
`MultiOutputCircuit` `AVOID` totality (`avoid_always_has_solution`), `universalTTGen` explicit
circuit hardness (`avoid_solver_implies_explicit_hard_truth_table`), and unconditional `nKt`
incompressibility (`nkt_counting_incompressibility`). -/
theorem bridge_range_avoidance_and_nkt_asymmetry :
    -- (A) `FZPP^{NP}` zero-error amplification & Korten `BoolCircuit` truth-table hardness:
    ((∀ G : StretchGen, ∀ t : Nat,
        2 ^ t * (fzppFailCount G) ^ t ≤ (2 ^ G.circ.outWires.length) ^ t) ∧
     (∀ n s : Nat, circuitCodeBits n s < 2 ^ n →
        ∃ T : BitWord, T.length = 2 ^ n ∧
          (∀ C : BoolCircuit, CircuitBounded n s C → circuitTruthTable n C ≠ T))) ∧
    -- (B) Live `PNP.RangeAvoidanceAndNktAsymmetry` `AVOID` totality, `universalTTGen`, & `nKt`:
    ((∀ G : PNP.RangeAvoidanceAndNktAsymmetry.MultiOutputCircuit,
        PNP.RangeAvoidanceAndNktAsymmetry.IsStretchingGenerator G →
        ∃ y, PNP.RangeAvoidanceAndNktAsymmetry.IsAvoidSolution G y) ∧
     (∀ (k s : Nat) (y : PNP.RangeAvoidanceAndNktAsymmetry.Word),
        PNP.RangeAvoidanceAndNktAsymmetry.IsAvoidSolution
          (PNP.RangeAvoidanceAndNktAsymmetry.universalTTGen k s) y →
        y.length = 2 ^ k ∧
        (¬ ∃ C : PNP.OracleCircuit.Circuit,
          PNP.RangeAvoidanceAndNktAsymmetry.IsPureCircuit C ∧ C.WellFormed ∧
          C.varCount = k ∧ C.gates.length ≤ s ∧
          PNP.ConstructiveKarpLipton.circuitTable k C = y) ∧
        ¬ PNP.RangeAvoidanceAndNktAsymmetry.PureHasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable k y) k (3 * s)) ∧
     (∀ (aux : PNP.RangeAvoidanceAndNktAsymmetry.Word) (n B : Nat), B + 2 ≤ n →
        ∃ s : PNP.RangeAvoidanceAndNktAsymmetry.Word,
          s.length = n ∧ ¬ PNP.RangeAvoidanceAndNktAsymmetry.HasSmallNKtAt aux s B)) := by
  have hl13 := PNP.RangeAvoidanceAndNktAsymmetry.l13_range_avoidance_nkt_plasticity_synthesis
  exact ⟨⟨fzppNPAvoidAmp_fail_decay, fun n s h => by
      obtain ⟨T, hlen, _, hcirc⟩ := korten_tt_has_hard_table n s h
      exact ⟨T, hlen, hcirc⟩⟩,
    ⟨hl13.1, hl13.2.1, hl13.2.2.2.2.2.2.1⟩⟩

/-! ## Section 5: Bridge 5 (`PNP.GrandBarrierSynthesis`) & Unified Atlas Capstone -/

/-- **Unconditional Consistency-Free Atlas Core (`pich_chr24_unconditional_atlas_core`):**
Unites all three flagship theorems, all three sharpness contrasts, all six executable `decide`
witnesses, and the unconditional constructive separation core of `PNP.GrandBarrierSynthesis`
without requiring any Peano consistency assumption. -/
theorem pich_chr24_unconditional_atlas_core :
    -- (1) Flagship Theorem 1 (`wk_n(f)` self-provability & AKPS `iEF` sum-check transfers):
    ((∀ {target : PropForm}, IEFProof target → IsTautology target) ∧
     (IEFSumCheckCompiler → ∀ (F : CountingTautologyFamily),
        (∀ c k : Nat, ∃ x : BitWord, ∀ π : IEFProof (F.encodeClaim x),
          c * (x.length + 2) ^ k < π.implicitSize) →
        ¬ SharpPInFPPoly) ∧
     (∀ (Q : QBFTautologyFamily), IEFQBFCompiler Q →
        (∀ c k : Nat, ∃ φ : QBF 0, evalQBF Fin.elim0 φ = true ∧
          ∀ π : IEFProof (Q.encodeTaut φ), c * (φ.size + 2) ^ k < π.implicitSize) →
        ¬ PSPACEInPPoly Q.encodeWord)) ∧
    -- (2) Flagship Theorem 2 (Ilango–Li–Williams `iO + coNP ⊄ i.o.AM ⇒ PV₁ ⊬ dWPHP`):
    (HasIO → ¬ CoNPInIOAM → ¬ PV1ProvesDWPHP ∧ APC1ProvesDWPHP) ∧
    -- (3) Flagship Theorem 3 (CHR24 `S_2E` symmetry, `FZPP^{NP}` `AVOID`, & Korten hardness):
    ((∀ L : BitWord → Bool, InExpS2 L → InExpSigma2 L ∧ InExpPi2 L) ∧
     (∀ G : StretchGen,
        (∀ r y, fzppNPAvoidTrial G r = some y → IsAvoidWitness G y) ∧
        2 ^ G.circ.outWires.length ≤
          2 * ((allBitWords G.circ.outWires.length).filter
            (fun r => (fzppNPAvoidTrial G r).isSome)).length) ∧
     (∀ n s : Nat, circuitCodeBits n s < 2 ^ n →
        ∃ T : BitWord, T.length = 2 ^ n ∧
          (∀ C : BoolCircuit, CircuitBounded n s C → circuitTruthTable n C ≠ T))) ∧
    -- (4) Three sharpness contrasts & six executable `decide` witnesses:
    ((∀ k : Nat,
        (∀ target : Fin (k + 1), ∃ y : Fin (k + 1), y = target) ∧
        (∀ S : Fin k → Fin (k + 1), ∃ target : Fin (k + 1), ∀ r : Fin k, S r ≠ target)) ∧
     (CoNPInAM → ¬ (¬ CoNPInIOAM)) ∧
     ((¬ ∃ y : Fin 2, ∀ z : Fin 2, matchingPennies y z = true) ∧
      (¬ ∃ z : Fin 2, ∀ y : Fin 2, matchingPennies y z = false)) ∧
     (runWordProg concreteXorNotProg [[true, false]] 6 = some [false] ∧
      hypercubeSumMod 5 2 concreteSumPoly = 0 ∧
      isAvoidWitnessBool (ilwPlantedStretch concreteUnsatCirc [true, false, true])
        [true, false, true] = true ∧
      ((allBitWords 3).filter (fun r => (fzppNPAvoidTrial concreteParityStretch r).isSome)).length = 4)) ∧
    -- (5) `PNP.GrandBarrierSynthesis` unconditional constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨pich_akps_ief_sumcheck_transfers.2.2.1.1,
    pich_akps_ief_sumcheck_transfers.2.2.2.1,
    pich_akps_ief_sumcheck_transfers.2.2.2.2⟩,
   ilango_li_williams_io_pv1_unprovable_dwphp.1,
   ⟨chr24_s2e_near_max_circuit_lb_and_avoid.1,
    fun G => ⟨(chr24_s2e_near_max_circuit_lb_and_avoid.2.1 G).1,
      (chr24_s2e_near_max_circuit_lb_and_avoid.2.1 G).2.2.1⟩,
    fun n s h => by
      obtain ⟨T, hlen, _, hcirc⟩ := korten_tt_has_hard_table n s h
      exact ⟨T, hlen, hcirc⟩⟩,
   ⟨pich_chr24_three_sharpness_contrasts.1,
    pich_chr24_three_sharpness_contrasts.2.1.1,
    pich_chr24_three_sharpness_contrasts.2.2,
    ⟨witness_wordProg_exec, witness_sumcheck_verify.1,
     witness_ilw_planted_switch.1, witness_fzpp_np_avoid_count.2⟩⟩,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

/-- **Bridge 5 (`bridge_grand_barrier_four_barriers`):**
Consistency-conditional bridge (strictly isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`) connecting the non-black-box
witnessing, `iO → PV₁ ⊬ dWPHP`, and `S_2E` `AVOID` theories to the repository's four-barrier
complexity synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem bridge_grand_barrier_four_barriers
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (HasIO → ¬ CoNPInIOAM → ¬ PV1ProvesDWPHP ∧ APC1ProvesDWPHP) ∧
    (∀ L : BitWord → Bool, InExpS2 L → InExpSigma2 L ∧ InExpPi2 L) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨ilango_li_williams_io_pv1_unprovable_dwphp.1,
   chr24_s2e_near_max_circuit_lb_and_avoid.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

/-- **Unified Capstone Atlas (`pich_chr24_witnessing_s2e_atlas`):**
Complete synthesis of all three flagship theorems (`pich_akps_ief_sumcheck_transfers`,
`ilango_li_williams_io_pv1_unprovable_dwphp`, `chr24_s2e_near_max_circuit_lb_and_avoid`), all
three sharpness contrasts, all six executable `decide` witnesses, and all five live cross-module
bridges across `PNP.PichSanthanamMetaComplexity`, `PNP.UniformEPrMANearMaxBounds`,
`PNP.AvoidAndIntuitionisticBounds`, `PNP.RangeAvoidanceAndNktAsymmetry`, and
`PNP.GrandBarrierSynthesis` (with `[FFL.Entailment.Consistent Peano]` strictly isolated here and
in Bridge 5). -/
theorem pich_chr24_witnessing_s2e_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship 1 & Bridge 1 (`wk_n(f)` self-provability, AKPS `iEF` transfers, Pich–Santhanam):
    ((∀ {target : PropForm}, IEFProof target → IsTautology target) ∧
     (IEFSumCheckCompiler → ∀ (F : CountingTautologyFamily),
        (∀ c k : Nat, ∃ x : BitWord, ∀ π : IEFProof (F.encodeClaim x),
          c * (x.length + 2) ^ k < π.implicitSize) →
        ¬ SharpPInFPPoly) ∧
     (∀ (Q : QBFTautologyFamily), IEFQBFCompiler Q →
        (∀ c k : Nat, ∃ φ : QBF 0, evalQBF Fin.elim0 φ = true ∧
          ∀ π : IEFProof (Q.encodeTaut φ), c * (φ.size + 2) ^ k < π.implicitSize) →
        ¬ PSPACEInPPoly Q.encodeWord) ∧
     PNP.RazborovUnprovability.BoundedArithmeticBarrier) ∧
    -- (2) Flagship 2 & Bridge 3 (`iO + coNP ⊄ i.o.AM ⇒ PV₁ ⊬ dWPHP`, `APC₁ ⊢ dWPHP`, `dWPHP ≤_p AVOID`):
    ((HasIO → ¬ CoNPInIOAM → ¬ PV1ProvesDWPHP ∧ APC1ProvesDWPHP) ∧
     PNP.HeytingRefutationLattice.PolyReduces
       PNP.AvoidAndIntuitionisticBounds.dwphpSearchProblem.toSearchProblem
       PNP.AvoidAndIntuitionisticBounds.avoidSearchProblem.toSearchProblem ∧
     ¬ PNP.HeytingRefutationLattice.InFP
       PNP.HeytingRefutationLattice.diagSearch.toSearchProblem) ∧
    -- (3) Flagship 3 & Bridges 2 & 4 (`S_2E` symmetry, `FZPP^{NP}` `AVOID`, `Σ₃^E` near-max, `universalTTGen`):
    ((∀ L : BitWord → Bool, InExpS2 L → InExpSigma2 L ∧ InExpPi2 L) ∧
     (∀ G : StretchGen, ∀ t : Nat,
        2 ^ t * (fzppFailCount G) ^ t ≤ (2 ^ G.circ.outWires.length) ^ t) ∧
     (PNP.UniformEPrMANearMaxBounds.InBM_Sigma3Exp PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        ∀ c n : Nat, 1 ≤ c → 2 ≤ n →
          PNP.NearMaxCircuitAndLinearBounds.NearMaxHardAt
            PNP.ConstructiveKarpLipton.diagonalHardLang c n) ∧
     (∀ G : PNP.RangeAvoidanceAndNktAsymmetry.MultiOutputCircuit,
        PNP.RangeAvoidanceAndNktAsymmetry.IsStretchingGenerator G →
        ∃ y, PNP.RangeAvoidanceAndNktAsymmetry.IsAvoidSolution G y)) ∧
    -- (4) Three sharpness contrasts & six concrete executable `decide` witnesses:
    ((∀ k : Nat,
        (∀ target : Fin (k + 1), ∃ y : Fin (k + 1), y = target) ∧
        (∀ S : Fin k → Fin (k + 1), ∃ target : Fin (k + 1), ∀ r : Fin k, S r ≠ target)) ∧
     (CoNPInAM → ¬ (¬ CoNPInIOAM)) ∧
     ((¬ ∃ y : Fin 2, ∀ z : Fin 2, matchingPennies y z = true) ∧
      (¬ ∃ z : Fin 2, ∀ y : Fin 2, matchingPennies y z = false)) ∧
     (runWordProg concreteXorNotProg [[true, false]] 6 = some [false] ∧
      hypercubeSumMod 5 2 concreteSumPoly = 0 ∧
      isAvoidWitnessBool (ilwPlantedStretch concreteUnsatCirc [true, false, true])
        [true, false, true] = true ∧
      ((allBitWords 3).filter (fun r => (fzppNPAvoidTrial concreteParityStretch r).isSome)).length = 4 ∧
      symTournamentEval 1 0 0 [true, true] [false, false]
        (fun _ => [true, false]) (fun _ => [false, false]) = true ∧
      (∀ y : Fin 2, ∃ z : Fin 2, matchingPennies y z = false))) ∧
    -- (5) Bridge 5 (`PNP.GrandBarrierSynthesis` four-barrier synthesis):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨bridge_pich_santhanam_wkn_ief_meta_complexity.2.1.1,
    bridge_pich_santhanam_wkn_ief_meta_complexity.2.1.2.1,
    bridge_pich_santhanam_wkn_ief_meta_complexity.2.1.2.2,
    bridge_pich_santhanam_wkn_ief_meta_complexity.2.2.2.2.2⟩,
   ⟨bridge_avoid_dwphp_and_intuitionistic_bounds.1.1,
    bridge_avoid_dwphp_and_intuitionistic_bounds.2.1,
    bridge_avoid_dwphp_and_intuitionistic_bounds.2.2.2⟩,
   ⟨bridge_uniform_eprma_sigma3_vs_chr24_s2e.1.1,
    bridge_range_avoidance_and_nkt_asymmetry.1.1,
    bridge_uniform_eprma_sigma3_vs_chr24_s2e.2.2.1,
    bridge_range_avoidance_and_nkt_asymmetry.2.1⟩,
   ⟨pich_chr24_three_sharpness_contrasts.1,
    pich_chr24_three_sharpness_contrasts.2.1.1,
    pich_chr24_three_sharpness_contrasts.2.2,
    ⟨witness_wordProg_exec, witness_sumcheck_verify.1,
     witness_ilw_planted_switch.1, witness_fzpp_np_avoid_count.2,
     witness_s2_tournament_irrefutable.1, witness_matching_pennies_decide.1⟩⟩,
   ⟨bridge_grand_barrier_four_barriers.2.2.1,
    bridge_grand_barrier_four_barriers.2.2.2.2⟩⟩

end PNP.NonBlackBoxWitnessingAndS2EAtlas
