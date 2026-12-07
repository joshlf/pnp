/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FT01CircuitLowerBoundEquivAndSharpnessTheorem
import PNP.Nisan91AC0DesignCore
import PNP.NaturalProofsBarrier
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Full Derandomization Atlas (Fortnow 2001) and Cross-Repository Bridges

This atlas unifies the formalization of Lance Fortnow, *"Comparing Notions of Full
Derandomization"* (*16th IEEE Conference on Computational Complexity (CCC '01)*, pp. 28–34, 2001,
`doi:10.1109/ccc.2001.933869`) with five live public modules of the `PNP` repository:

1. **Nisan (1991) Black-Box Design Generators (`ft01_bridge_nisan91_black_box_design_contrast`):**
   Contrasts Nisan–Wigderson polynomial combinatorial designs, hybrid-distribution telescoping,
   and Yao's next-bit predictor (`PNP.Nisan91AC0DesignCore`) with Fortnow's non-black-box `CAPP`
   oracle separation (`CAPPInP ft01Oracle` without black-box HSGs or PRGs).
2. **Razborov–Rudich Natural Proofs (`ft01_bridge_natural_proofs_barrier`):**
   Connects the black-box HSG/PRG circuit-lower-bound requirement (`E^A ⊄ SIZE^A(poly)`) and its
   non-black-box decoupling (`ft01Oracle` with `E^A ⊆ SIZE^A(poly)`) against the Razborov–Rudich
   natural-proofs barrier and anti-large usefulness (`PNP.NaturalProofsBarrier`).
3. **Finite Automata Regularity (`ft01_bridge_finite_automata_regularity`):**
   Contrasts exact deterministic finite-automaton compilation and regularity of diagonal languages
   (`PNP.FiniteAutomata`) against Fortnow's three-way relativized sharpness landscape and
   executable `decide` witnesses.
4. **Alternation and Space-Bounded Lattice (`ft01_bridge_cks_alternation_pspace_lattice`):**
   Places `APTIME`/`PSPACE`/`ALOGSPACE`/`APSPACE` simulations and `Σ`-depth space bounds
   (`PNP.CKSAPTimeEqPSPACETheorem`) alongside Fortnow's unconditional relativizing implication
   chain and simultaneous derandomization-failure oracle (`failDerandOracle`).
5. **Grand Barrier Synthesis (`ft01_bridge_grand_barrier_synthesis`):**
   Unites Fortnow's black-box vs. non-black-box derandomization separation with the choice-free
   active-variable SAT and Shannon non-uniform circuit lower bound results and the four-barrier
   escape-route synthesis (`PNP.GrandBarrierSynthesis`), isolating the Peano consistency assumption
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and the
   unified atlas capstone.

**Scope boundary.** All oracle separations establish relativization barriers (showing that no
relativizing proof can equate non-black-box circuit-approximation derandomization with black-box
HSGs/PRGs or `E ⊄ SIZE(poly)`, and no relativizing proof can settle `P = BPP`); unrelativized
`P vs BPP` and `P vs NP` remain open.
-/

namespace PNP.FT01

/-! ## Section 1: Four Peano-Free Cross-Repository Bridges -/

/-- **Bridge 1 (`ft01_bridge_nisan91_black_box_design_contrast`):**
Contrasts Nisan's black-box design-based pseudorandom generator framework (polynomial-graph
combinatorial designs, hybrid distributions, Yao's next-bit predictor, and seed-fixing) with
Fortnow's relativized non-black-box separation (`HasBlackBoxPRG A → CAPPInP A` unconditionally,
yet `CAPPInP ft01Oracle ∧ ¬ HasBlackBoxHSG ft01Oracle ∧ ¬ HasBlackBoxPRG ft01Oracle`). -/
theorem ft01_bridge_nisan91_black_box_design_contrast :
    -- (1) Fortnow's strict relativized separation between black-box PRGs/HSGs and `CAPPInP`:
    ((∀ A : Oracle, HasBlackBoxPRG A → CAPPInP A) ∧
      (∃ A : Oracle, CAPPInP A ∧ ¬ HasBlackBoxHSG A ∧ ¬ HasBlackBoxPRG A)) ∧
    -- (2) Nisan (1991) polynomial design intersection bound & parity-on-set generator identity:
    ((∀ (q ℓ a : Nat) (hq : Nat.Prime q) (hℓ : ℓ ≤ q) {i j : Fin (q ^ (a + 1))},
        i ≠ j →
        (PNP.Nisan91AC0DesignCore.polyGraphSet q ℓ a hℓ hq.pos i ∩
          PNP.Nisan91AC0DesignCore.polyGraphSet q ℓ a hℓ hq.pos j).card ≤ a) ∧
      (∀ {m t ℓ a : Nat} (D : PNP.Nisan91AC0DesignCore.NisanDesign m t ℓ a)
        (z : Fin t → Bool) (i : Fin m),
        PNP.Nisan91AC0DesignCore.nisanAC0PRG D z i =
          PNP.Nisan91AC0DesignCore.parityOnSet (D.sets i) z)) ∧
    -- (3) Yao hybrid telescoping, next-bit predictor, and outside-seed averaging:
    ((∀ {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool)) (k : Nat),
        (∑ y : Fin m → Bool, PNP.Nisan91AC0DesignCore.hybridDist G k y) = 1) ∧
      (∀ {t m : Nat} (_hm : 1 ≤ m) (G : (Fin t → Bool) → (Fin m → Bool))
        (E : (Fin m → Bool) → Bool),
        ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool),
          PNP.Nisan91AC0DesignCore.distAdv G E / (m : ℚ) ≤
            PNP.Nisan91AC0DesignCore.genProb G
              (fun y => PNP.Nisan91AC0DesignCore.nextBitPred E flip i r₀ y == y i) -
              (1 : ℚ) / 2) ∧
      (∀ {t ℓ : Nat} {S : Finset (Fin t)} (_hS : S.card = ℓ) (Q : (Fin t → Bool) → Bool),
        ∃ z_out : Fin t → Bool,
          PNP.Nisan91AC0DesignCore.unifProb Q ≤
            PNP.Nisan91AC0DesignCore.unifProb
              (fun x : Fin ℓ → Bool => Q (PNP.Nisan91AC0DesignCore.mergeSeed S z_out x)))) :=
  ⟨ft01_black_box_prg_strictly_stronger_than_capp,
   ⟨fun q ℓ a hq hℓ _ _ hij => PNP.Nisan91AC0DesignCore.card_inter_polyGraphSet_le q ℓ a hq hℓ hij,
    fun D z i => PNP.Nisan91AC0DesignCore.nisanAC0PRG_eq_parityOnSet D z i⟩,
   ⟨fun G k => PNP.Nisan91AC0DesignCore.hybridDist_sum_one G k,
    fun hm G E => PNP.Nisan91AC0DesignCore.yao_hybrid_next_bit_predictor hm G E,
    fun hS Q => PNP.Nisan91AC0DesignCore.exists_fixed_outside_ge_prob hS Q⟩⟩

/-- **Bridge 2 (`ft01_bridge_natural_proofs_barrier`):**
Connects Fortnow's Impagliazzo–Wigderson black-box necessity contrast (black-box HSGs/PRGs force
`E^A ⊄ SIZE^A(poly)`, whereas non-black-box `CAPPInP` coexists with `E^A ⊆ SIZE^A(poly)`) with
the Razborov–Rudich natural proofs barrier and the anti-large usefulness of `firstHardTable`. -/
theorem ft01_bridge_natural_proofs_barrier :
    -- (1) Fortnow black-box necessity vs. non-black-box `E^A ⊆ SIZE^A(poly)` sharpness:
    ((∀ A : Oracle, HasBlackBoxHSG A → ¬ (∀ L : Language, InEA A L → InSIZEPolyA A L)) ∧
      (∀ A : Oracle, HasBlackBoxPRG A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L) ∧
      (∃ A : Oracle,
        CAPPInP A ∧ PromiseBPPeqPromiseP A ∧ BPPEqP A ∧ RPEqP A ∧ MAEqNP A ∧
        (∀ L : Language, InEA A L → InSIZEPolyA A L) ∧
        ¬ HasBlackBoxHSG A ∧ ¬ HasBlackBoxPRG A)) ∧
    -- (2) Razborov–Rudich natural proofs barrier against PRF-secure ensembles:
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (3) Anti-large usefulness of `firstHardTable` against quasi-polynomial largeness:
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize
        (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1) ∧
      (∀ d : Nat,
        ¬ PNP.NaturalProofsBarrier.LargeDensity
          (PNP.NaturalProofsBarrier.isFirstHardProp S) (fun n => 2 ^ (n ^ d)))) :=
  ⟨ft01_iw_black_box_vs_non_black_box_sharpness,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS =>
     let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
     ⟨h.1, h.2.1, fun d => PNP.NaturalProofsBarrier.firstHardTable_anti_large_against_quasipoly S hS d⟩⟩

/-- **Bridge 3 (`ft01_bridge_finite_automata_regularity`):**
Contrasts exact DFA compilation and unconditional regularity of finite-table / diagonal languages
(`PNP.FiniteAutomata`) against Fortnow's three-way relativized derandomization landscape and
explicit `1`-gate oracle-circuit evasion witness. -/
theorem ft01_bridge_finite_automata_regularity :
    -- (1) Exact finite-language DFA compilation and diagonal DFA regularity:
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)) (input : List α),
        input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
      (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat) (input : List Bool),
        input ∈ (PNP.FiniteAutomata.diagonalDFA run p).accepts ↔
          PNP.FiniteDiagonal.language run p input = true) ∧
      (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        _root_.Language.IsRegular
          ({input | PNP.FiniteDiagonal.language run p input = true} : _root_.Language Bool))) ∧
    -- (2) Fortnow non-black-box separation & companion derandomization failure:
    ((∃ A : Oracle,
        CAPPInP A ∧ PromiseBPPeqPromiseP A ∧ BPPEqP A ∧ RPEqP A ∧ MAEqNP A ∧
        (∀ L : Language, InEA A L → InSIZEPolyA A L) ∧
        ¬ HasBlackBoxHSG A ∧ ¬ HasBlackBoxPRG A) ∧
      (∃ B : Oracle,
        ¬ RPEqP B ∧ ¬ BPPEqP B ∧ ¬ PromiseRPeqPromiseP B ∧ ¬ PromiseBPPeqPromiseP B ∧
        ¬ CAPPInP B ∧ ¬ HasBlackBoxHSG B ∧ ¬ HasBlackBoxPRG B)) :=
  ⟨⟨fun words input => PNP.FiniteAutomata.compile_accepts words input,
    fun run p input => PNP.FiniteAutomata.diagonalDFA_accepts run p input,
    fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩,
   ⟨ft01_non_black_box_oracle_separation, ft01_relativized_derandomization_failure⟩⟩

/-- **Bridge 4 (`ft01_bridge_cks_alternation_pspace_lattice`):**
Places the Chandra–Kozen–Stockmeyer alternation/space hierarchy (`APTIME`/`PSPACE`/`NPSPACE`,
`APTIME` complement closure, and `Σ`-depth deterministic space evaluation) alongside Fortnow's
unconditional relativizing implication chain and relativized non-triviality bounds. -/
theorem ft01_bridge_cks_alternation_pspace_lattice :
    -- (1) CKS alternation/space hierarchy pillars:
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []))) ∧
    -- (2) Fortnow unconditional implication chain & non-triviality across all seven notions:
    ((∀ A : Oracle,
        (HasBlackBoxPRG A → HasBlackBoxHSG A) ∧
        (HasBlackBoxPRG A → CAPPInP A) ∧
        (CAPPInP A → PromiseBPPeqPromiseP A) ∧
        (PromiseBPPeqPromiseP A → BPPEqP A ∧ RPEqP A ∧ MAEqNP A) ∧
        (HasBlackBoxHSG A → PromiseRPeqPromiseP A) ∧
        (PromiseRPeqPromiseP A → RPEqP A) ∧
        (HasBlackBoxHSG A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L) ∧
        (HasBlackBoxPRG A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L)) ∧
      ((¬ ∀ A : Oracle, RPEqP A) ∧
        (¬ ∀ A : Oracle, BPPEqP A) ∧
        (¬ ∀ A : Oracle, PromiseRPeqPromiseP A) ∧
        (¬ ∀ A : Oracle, PromiseBPPeqPromiseP A) ∧
        (¬ ∀ A : Oracle, CAPPInP A) ∧
        (¬ ∀ A : Oracle, HasBlackBoxHSG A) ∧
        (¬ ∀ A : Oracle, HasBlackBoxPRG A))) :=
  ⟨⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   ⟨ft01_unconditional_implication_chain, ft01_no_unconditional_relativized_derandomization⟩⟩

/-! ## Section 2: Peano-Free Fortnow (2001) Core Atlas -/

/-- **Peano-Free Core Atlas (`full_derandomization_fortnow01_core_atlas`):**
Bundles Fortnow's complete relativized full-derandomization framework with zero proof-theoretic
consistency hypotheses:
1. The three-way relativized sharpness landscape (unconditional implication chain, `ft01Oracle`,
   and `failDerandOracle`),
2. Impossibility of relativizing reverse implications from non-black-box derandomization to
   black-box HSGs/PRGs or `E^A ⊄ SIZE^A(poly)`,
3. All five executable `decide` witnesses (evasion, `CAPP` `PromiseBPP` decision, PRG diagonal,
   `MA` witness filtering, and `1 / 6` threshold sharpness), and
4. Bridges 1–4 (`Nisan91AC0DesignCore`, `NaturalProofsBarrier`, `FiniteAutomata`,
   `CKSAPTimeEqPSPACETheorem`). -/
theorem full_derandomization_fortnow01_core_atlas :
    -- (1) Three-way relativized sharpness landscape:
    ((∀ A : Oracle,
        (HasBlackBoxPRG A → HasBlackBoxHSG A) ∧
        (HasBlackBoxPRG A → CAPPInP A) ∧
        (CAPPInP A → PromiseBPPeqPromiseP A) ∧
        (PromiseBPPeqPromiseP A → BPPEqP A ∧ RPEqP A ∧ MAEqNP A) ∧
        (HasBlackBoxHSG A → PromiseRPeqPromiseP A) ∧
        (PromiseRPeqPromiseP A → RPEqP A) ∧
        (HasBlackBoxHSG A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L) ∧
        (HasBlackBoxPRG A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L)) ∧
      (∃ A : Oracle,
        CAPPInP A ∧ PromiseBPPeqPromiseP A ∧ BPPEqP A ∧ RPEqP A ∧ MAEqNP A ∧
        (∀ L : Language, InEA A L → InSIZEPolyA A L) ∧
        ¬ HasBlackBoxHSG A ∧ ¬ HasBlackBoxPRG A) ∧
      (∃ B : Oracle,
        ¬ RPEqP B ∧ ¬ BPPEqP B ∧ ¬ PromiseRPeqPromiseP B ∧ ¬ PromiseBPPeqPromiseP B ∧
        ¬ CAPPInP B ∧ ¬ HasBlackBoxHSG B ∧ ¬ HasBlackBoxPRG B)) ∧
    -- (2) Refutation of all relativizing reverse implications:
    ((¬ ∀ A : Oracle, CAPPInP A → HasBlackBoxHSG A) ∧
      (¬ ∀ A : Oracle, CAPPInP A → HasBlackBoxPRG A) ∧
      (¬ ∀ A : Oracle, CAPPInP A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L) ∧
      (¬ ∀ A : Oracle, PromiseBPPeqPromiseP A → HasBlackBoxHSG A) ∧
      (¬ ∀ A : Oracle, BPPEqP A ∧ RPEqP A ∧ MAEqNP A → HasBlackBoxHSG A) ∧
      (¬ ∀ A : Oracle, BPPEqP A ∧ MAEqNP A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L)) ∧
    -- (3) Five executable `decide` witnesses:
    (acceptCount witness1Oracle (oracleIdCircuit 3) = 6 ∧
      acceptCount zeroOracle witness2YesCircuit = 6 ∧
      acceptCount zeroOracle witness2NoCircuit = 2 ∧
      (Finset.univ.filter fun x : Fin 8 => witness3DiagFn x = true).card = 5 ∧
      witness4AcceptCount true true = 3 ∧
      Int.natAbs ((6 : Int) - 8) = 2) ∧
    -- (4) Four Peano-free public repository bridges (Nisan91, NaturalProofs, DFA, CKS):
    ((∀ {t m : Nat} (_hm : 1 ≤ m) (G : (Fin t → Bool) → (Fin m → Bool))
        (E : (Fin m → Bool) → Bool),
        ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool),
          PNP.Nisan91AC0DesignCore.distAdv G E / (m : ℚ) ≤
            PNP.Nisan91AC0DesignCore.genProb G
              (fun y => PNP.Nisan91AC0DesignCore.nextBitPred E flip i r₀ y == y i) -
              (1 : ℚ) / 2) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        _root_.Language.IsRegular
          ({input | PNP.FiniteDiagonal.language run p input = true} : _root_.Language Bool)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L)) :=
  ⟨ft01_full_derandomization_sharpness_landscape,
   ft01_no_relativizing_reverse_implications,
   ⟨witness1_one_gate_oracle_circuit_evades_generator.2.2.2.2.2.1,
    witness2_capp_sixth_approx_decides_promiseBPP.1,
    witness2_capp_sixth_approx_decides_promiseBPP.2.1,
    witness3_prg_diagonal_hard_function.2.2.1,
    witness4_ma_witness_filtering_via_promiseBPP.1,
    witness5_capp_boundary_tightness_one_sixth.1⟩,
   ⟨ft01_bridge_nisan91_black_box_design_contrast.2.2.2.1,
    ft01_bridge_natural_proofs_barrier.2.1,
    ft01_bridge_finite_automata_regularity.1.2.2,
    ft01_bridge_cks_alternation_pspace_lattice.1.1⟩⟩

/-! ## Section 3: Grand Barrier Synthesis Bridge and Unified Atlas (Peano-Isolated) -/

/-- **Bridge 5 (`ft01_bridge_grand_barrier_synthesis`):**
Unites Fortnow's non-black-box derandomization separation with the choice-free active-variable SAT
equivalence and constructive Shannon non-uniform lower bound (`diagonalHardLang ∉ P/poly`) from
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` together with
relativization, white-box non-extensionality, natural-proofs, and Williams/meta-complexity pillars
from `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
The Peano consistency assumption is isolated strictly to this bridge and the unified atlas. -/
theorem ft01_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Fortnow's black-box vs. non-black-box derandomization separation:
    ((∃ A : Oracle,
        CAPPInP A ∧ PromiseBPPeqPromiseP A ∧ BPPEqP A ∧ RPEqP A ∧ MAEqNP A ∧
        (∀ L : Language, InEA A L → InSIZEPolyA A L) ∧
        ¬ HasBlackBoxHSG A ∧ ¬ HasBlackBoxPRG A) ∧
      (¬ ∀ A : Oracle, CAPPInP A → HasBlackBoxHSG A)) ∧
    -- (2) Choice-free active-variable SAT equivalence & Shannon non-uniform circuit lower bound:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Four-barrier synthesis pillars (relativization, white-box non-extensionality,
    --     natural proofs, quartic tableau bound, and Williams/meta-complexity):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨ft01_non_black_box_oracle_separation, ft01_no_relativizing_reverse_implications.1⟩,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.2.2.2.2⟩, h4b.1.2, h4b.2.2.2.1⟩⟩

/-- **Unified Fortnow (2001) Full Derandomization Atlas (`full_derandomization_fortnow01_atlas`):**
Top-level capstone uniting the Peano-free Fortnow (2001) core atlas (implication lattice,
`ft01Oracle`, `failDerandOracle`, sharpness refutations, five executable `decide` witnesses, and
four public `PNP` bridges) with the Peano-isolated `GrandBarrierSynthesis` bridge. -/
theorem full_derandomization_fortnow01_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Three-way relativized sharpness landscape & refutation of reverse implications:
    ((∀ A : Oracle,
        (HasBlackBoxPRG A → HasBlackBoxHSG A) ∧
        (HasBlackBoxPRG A → CAPPInP A) ∧
        (CAPPInP A → PromiseBPPeqPromiseP A) ∧
        (PromiseBPPeqPromiseP A → BPPEqP A ∧ RPEqP A ∧ MAEqNP A) ∧
        (HasBlackBoxHSG A → PromiseRPeqPromiseP A) ∧
        (PromiseRPeqPromiseP A → RPEqP A) ∧
        (HasBlackBoxHSG A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L) ∧
        (HasBlackBoxPRG A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L)) ∧
      (∃ A : Oracle,
        CAPPInP A ∧ PromiseBPPeqPromiseP A ∧ BPPEqP A ∧ RPEqP A ∧ MAEqNP A ∧
        (∀ L : Language, InEA A L → InSIZEPolyA A L) ∧
        ¬ HasBlackBoxHSG A ∧ ¬ HasBlackBoxPRG A) ∧
      (∃ B : Oracle,
        ¬ RPEqP B ∧ ¬ BPPEqP B ∧ ¬ PromiseRPeqPromiseP B ∧ ¬ PromiseBPPeqPromiseP B ∧
        ¬ CAPPInP B ∧ ¬ HasBlackBoxHSG B ∧ ¬ HasBlackBoxPRG B)) ∧
    -- (2) Impossibility of relativizing reverse implications:
    ((¬ ∀ A : Oracle, CAPPInP A → HasBlackBoxHSG A) ∧
      (¬ ∀ A : Oracle, CAPPInP A → HasBlackBoxPRG A) ∧
      (¬ ∀ A : Oracle, CAPPInP A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L)) ∧
    -- (3) Executable `decide` witness summary:
    (acceptCount witness1Oracle (oracleIdCircuit 3) = 6 ∧
      acceptCount zeroOracle witness2YesCircuit = 6 ∧
      (Finset.univ.filter fun x : Fin 8 => witness3DiagFn x = true).card = 5 ∧
      witness4AcceptCount true true = 3) ∧
    -- (4) Five live public `PNP` bridges (Nisan91, NaturalProofs, DFA, CKS, GrandBarrier):
    ((∀ {t m : Nat} (_hm : 1 ≤ m) (G : (Fin t → Bool) → (Fin m → Bool))
        (E : (Fin m → Bool) → Bool),
        ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool),
          PNP.Nisan91AC0DesignCore.distAdv G E / (m : ℚ) ≤
            PNP.Nisan91AC0DesignCore.genProb G
              (fun y => PNP.Nisan91AC0DesignCore.nextBitPred E flip i r₀ y == y i) -
              (1 : ℚ) / 2) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        _root_.Language.IsRegular
          ({input | PNP.FiniteDiagonal.language run p input = true} : _root_.Language Bool)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar))) :=
  ⟨full_derandomization_fortnow01_core_atlas.1,
   ⟨full_derandomization_fortnow01_core_atlas.2.1.1,
    full_derandomization_fortnow01_core_atlas.2.1.2.1,
    full_derandomization_fortnow01_core_atlas.2.1.2.2.1⟩,
   ⟨full_derandomization_fortnow01_core_atlas.2.2.1.1,
    full_derandomization_fortnow01_core_atlas.2.2.1.2.1,
    full_derandomization_fortnow01_core_atlas.2.2.1.2.2.2.1,
    full_derandomization_fortnow01_core_atlas.2.2.1.2.2.2.2.1⟩,
   ⟨full_derandomization_fortnow01_core_atlas.2.2.2.1,
    full_derandomization_fortnow01_core_atlas.2.2.2.2.1,
    full_derandomization_fortnow01_core_atlas.2.2.2.2.2.1,
    full_derandomization_fortnow01_core_atlas.2.2.2.2.2.2,
    ⟨ft01_bridge_grand_barrier_synthesis.2.1.2,
     ft01_bridge_grand_barrier_synthesis.2.2.1.2.2⟩⟩⟩

end PNP.FT01
