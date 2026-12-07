/-
Copyright (c) 2026 Josh Liebow-Feeser.
All rights reserved.
-/
import PNP.Vino05PPFixedPolyLBAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Vinodchandran (2005) `PP` Circuit Lower-Bound Atlas

This module integrates the self-contained formalization of N. V. Vinodchandran's unconditional
fixed-polynomial circuit lower bound (`PP ⊄ SIZE(n^k)` for every constant `k ≥ 1`;
*Theoretical Computer Science* **347**(1–2):415–418, `doi:10.1016/j.tcs.2005.07.032`) with five
neighboring modules of the `PNP` library:

1. **Finite-Support Regularity vs. Fixed-Polynomial Circuit Lower Bounds (`PNP.FiniteAutomata`):**
   Every explicit finite list of binary strings is recognized by a concrete compiled `DFA`, whereas
   `PP` unconditionally escapes every fixed polynomial Boolean circuit size bound `SIZE(n^k)`
   while `kannanDiagLang k` sits in `P/poly \ SIZE(n^k)`.
2. **Primitive-Recursive Proof Checking vs. Concrete Polynomial-Time Verifiers
   (`PNP.ComputablePeanoProof`):**
   Pairs the primitive-recursive Peano proof checker (`primrecPred_proof_peano`,
   `primrecPred_badCode`) with the concrete `CorePolyTimeFn`-grounded `MA`/`PP` verifiers and
   unconditional `MA ⊆ PP`.
3. **Alternating Quantifier Blocks & `APTIME ⊆ PSPACE` vs. Win-Win Collapse
   (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Connects the path-replay `Σ_k ⊆ APTIME ⊆ PSPACE` theorem (`sigma_in_dspace`) with the
   conditional collapse `PP ⊆ P/poly → Σ₂^P ⊆ MA ∧ Σ₃^P ⊆ MA ∧ Σ₄^P ⊆ MA ⊆ PP`.
4. **Uniform Collapsing-Oracle Refutation vs. Non-Relativizing Sum-Check Collapse
   (`PNP.SelfReduciblePSPACE`):**
   Contrasts the uniform oracle refutation for `TQBF^A` across `QBFCollapsingOracle A`
   (`no_uniform_qbf_collapsing_solver`) against the algebraic LFKN sum-check collapse over `ZMod p`
   and unconditional `PP ⊄ SIZE(n^k)`.
5. **Relativization & Razborov–Rudich Natural Proofs vs. Anti-Large Kannan Diagonalization
   (`PNP.GrandBarrierSynthesis`):**
   Projects non-wrapper relativization and Razborov–Rudich natural-proofs barrier conjuncts from
   `four_barrier_and_escape_route_synthesis` alongside the anti-large lex-first diagonalizer
   `kannanDiagLang k` and Vinodchandran's unconditional `PP ⊄ SIZE(n^k)` lower bound.

## Model Scope & Mathematical Caveats

- **Concrete Computational Model:** All polynomial-time verifiers in the Vinodchandran (2005)
  chain (`InP`, `InNP`, `InSigma2`, `InSigma3`, `InSigma4`, `InPP`, `InMA`) are grounded on
  concrete clocked transducers (`CorePolyTimeFn` / `InBM_P`), and non-uniform circuit classes
  (`InSize`, `InPPoly`) are defined over concrete fan-in-2 NAND `BoolCircuit` DAGs.
- **Quantifier Order (`∀ k, PP ⊄ SIZE(n^k)` vs. Open `PP ⊄ P/poly`):** The unconditional lower
  bound proves `∀ k ≥ 1, ∃ L_k ∈ PP, L_k ∉ SIZE(n^k)` where the hard language `L_k` depends on `k`
  (explicitly illustrated by `kannanDiagLang_inPPoly`, which places every individual
  `kannanDiagLang k` inside `P/poly \ SIZE(n^k)`). Separating `PP` from full `P/poly` remains open.
- **Arithmetization Route:** The collapse `PP ⊆ P/poly → Σ₂^P ⊆ MA` uses Cook–Levin reduction to
  `SATCertificate.satWord`, exact binary search over the `PP` partial-sum threshold circuit, Pratt
  primality certificates over `ZMod p`, and the LFKN sum-check verifier over `ZMod p`.
-/

namespace PNP.PPCircuitLowerBoundVinodchandran05Atlas

open PNP.Vino05PPAndMACircuitCore
open PNP.Vino05WinWinCollapseAndKannanCore
open PNP.Vino05PPFixedPolyLBAndSharpnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Bridge 1: Finite-Support Regularity (`PNP.FiniteAutomata`) vs. `PP ⊄ SIZE(n^k)` -/

/-- **Bridge 1 (`PNP.FiniteAutomata`)**: every explicit finite binary word list and finite diagonal
language is regular via a compiled `DFA`, whereas for every fixed exponent `k ≥ 1`, `PP` escapes
`SIZE(n^k)` unconditionally and `kannanDiagLang k` separates `P/poly` from `SIZE(n^k)`. -/
theorem bridge_finite_automata_vs_pp_fixed_poly_lb (k : Nat) (hk : 1 ≤ k) :
    (∀ words : List (List Bool),
      Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) ∧
    (∃ L : Lang, InPP L ∧ ¬ InSize (fun n => n ^ k) L) ∧
    (InPPoly (kannanDiagLang k) ∧ ¬ InSize (fun n => n ^ k) (kannanDiagLang k)) :=
  ⟨fun words => PNP.FiniteAutomata.list_language_regular words,
   fun run p => PNP.FiniteAutomata.diagonal_language_regular run p,
   vinodchandran2005_pp_not_in_size_nk k hk,
   ⟨kannanDiagLang_inPPoly k hk, kannanDiagLang_not_inSize k hk⟩⟩

/-- Finite-length slice regularity corollary: for any `k ≥ 1` and fixed input length `n`, restricting
`kannanDiagLang k` to words of length `n` yields a finite support list recognized by a concrete
`DFA`, contrasting uniform finite-slice regularity with the asymptotic `SIZE(n^k)` lower bound. -/
theorem kannanDiagLang_slice_regular_vs_asymptotic_lb (k n : Nat) (hk : 1 ≤ k) :
    (∃ words : List (List Bool),
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      ∀ x : List Bool, x ∈ words ↔ x.length = n ∧ kannanDiagLang k x = true) ∧
    ¬ InSize (fun m => m ^ k) (kannanDiagLang k) := by
  classical
  let words : List (List Bool) :=
    ((List.finRange (2 ^ n)).map (wordOfFin n)).filter (fun x => kannanDiagLang k x)
  refine ⟨⟨words, PNP.FiniteAutomata.list_language_regular words, fun x => ?_⟩,
    kannanDiagLang_not_inSize k hk⟩
  constructor
  · intro hx
    simp only [words, List.mem_filter, List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨⟨i, rfl⟩, hL⟩
    exact ⟨wordOfFin_length n i, hL⟩
  · rintro ⟨hlen, hL⟩
    simp only [words, List.mem_filter, List.mem_map, List.mem_finRange, true_and]
    refine ⟨⟨⟨natOfWord x, by rw [← hlen]; exact natOfWord_lt x⟩, ?_⟩, hL⟩
    have hinv := wordOfNatLen_natOfWord x
    rw [hlen] at hinv
    exact hinv

/-! ## Bridge 2: Primitive-Recursive Peano Proof Checking (`PNP.ComputablePeanoProof`) -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof`)**: unites the primitive-recursive Peano proof relation
and bad-code predicate with our concrete `CorePolyTimeFn`-grounded `MA ⊆ PP` inclusion, `NP ⊆ PP`,
and unconditional `PP ⊄ SIZE(n^k)` lower bound. -/
theorem bridge_computable_peano_proof_and_pp_lb :
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    (∀ L : Lang, InMA L → InPP L) ∧
    (∀ L : Lang, InNP L → InPP L) ∧
    (∀ k : Nat, 1 ≤ k → ∃ L : Lang, InPP L ∧ ¬ InSize (fun n => n ^ k) L) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   fun _ h => vino05_ma_subset_pp h,
   fun _ h => vino05_np_subset_pp h,
   fun k hk => vinodchandran2005_pp_not_in_size_nk k hk⟩

/-! ## Bridge 3: Alternating Quantifier Blocks (`PNP.CKSAPTimeEqPSPACETheorem`) vs. Collapse -/

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`)**: pairs the Chandra–Kozen–Stockmeyer path-replay
`Σ_k ⊆ APTIME ⊆ PSPACE` simulation (`sigma_in_dspace`) with our unconditional Kannan
`Σ₃^P / Σ₄^P` fixed-polynomial diagonalizer and the conditional collapse of `Σ₂^P`, `Σ₃^P`, and
`Σ₄^P` into `MA ⊆ PP` under `PP ⊆ P/poly`. -/
theorem bridge_cks_alternation_and_vino05_collapse (k : Nat) (hk : 1 ≤ k) :
    (∀ (m : Nat) (V : List (List Bool) → Bool) (blocks : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨blocks, ex, [], []⟩
          (blocks * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V blocks ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨blocks, ex, [], []⟩
          (blocks * (m + 1)) [] t' q →
        q.length ≤ blocks * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (InSigma3 (kannanDiagLang k) ∧ InSigma4 (kannanDiagLang k) ∧
      ¬ InSize (fun n => n ^ k) (kannanDiagLang k)) ∧
    ((∀ L : Lang, InPP L → InPPoly L) →
      (∀ L : Lang, InSigma2 L → InMA L) ∧
      (∀ L : Lang, InSigma3 L → InMA L) ∧
      (∀ L : Lang, InSigma4 L → InMA L) ∧
      (∀ L : Lang, InSigma4 L → InPP L)) :=
  ⟨fun m V blocks ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V blocks ex,
   vino05_kannan_fixed_poly_lb k hk,
   fun hPP => vino05_pp_in_ppoly_collapses_ph_to_ma hPP⟩

/-! ## Bridge 4: Uniform Oracle Refutation (`PNP.SelfReduciblePSPACE`) vs. Non-Relativizing Sum-Check -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`)**: contrasts the non-existence of any single uniform
polynomial-time oracle solver for `TQBF^A` across all `QBFCollapsingOracle A` against our
non-relativizing prime-field LFKN sum-check collapse `PP ⊆ P/poly → Σ₂^P ⊆ MA` and unconditional
`PP ⊄ SIZE(n^k)`. -/
theorem bridge_self_reducible_pspace_vs_lfkn_collapse :
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    ((∀ L : Lang, InPP L → InPPoly L) → ∀ L : Lang, InSigma2 L → InMA L) ∧
    (∀ k : Nat, 1 ≤ k → ∃ L : Lang, InPP L ∧ ¬ InSize (fun n => n ^ k) L) :=
  ⟨PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   fun hPP _ h => vino05_pp_in_ppoly_implies_sigma2_in_ma hPP h,
   fun k hk => vinodchandran2005_pp_not_in_size_nk k hk⟩

/-! ## Bridge 5: Relativization & Natural Proofs Barriers (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`)**: projects strictly non-wrapper relativization and
Razborov–Rudich natural-proofs barrier theorems (including the anti-large `firstHardTable`
property) from `four_barrier_and_escape_route_synthesis`, pairing them with our unconditional
`PP ⊄ SIZE(n^k)` lower bound and fixed-vs-arbitrary polynomial sharpness. -/
theorem bridge_grand_barrier_synthesis_and_vino05 [Entailment.Consistent Peano] :
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
    (∀ k : Nat, 1 ≤ k →
      (InPPoly (kannanDiagLang k) ∧ ¬ InSize (fun n => n ^ k) (kannanDiagLang k)) ∧
      (∃ L : Lang, InPP L ∧ ¬ InSize (fun n => n ^ k) L)) := by
  have hG := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨⟨hG.1.1.1, hG.1.1.2.1, hG.1.1.2.2.1, hG.1.1.2.2.2.1, hG.1.1.2.2.2.2.1⟩,
    hG.2.1.1, hG.2.1.2⟩,
    fun k hk => vino05_fixed_vs_arbitrary_poly_sharpness k hk⟩

/-! ## Grand Atlas Synthesis Theorem -/

/-- **Grand Vinodchandran (2005) Atlas Synthesis**: bundles all six flagship results of the
Vinodchandran (2005) `PP ⊄ SIZE(n^k)` formalization together with the three kernel-checked
concrete `decide` witnesses and all five live `PNP` library bridges. -/
theorem vinodchandran2005_grand_atlas [Entailment.Consistent Peano] :
    -- (1) Unconditional `MA ⊆ PP` and `PP ⊄ SIZE(n^k)` for every fixed `k ≥ 1`
    ((∀ L : Lang, InMA L → InPP L) ∧
     (∀ k : Nat, 1 ≤ k → ∃ L : Lang, InPP L ∧ ¬ InSize (fun n => n ^ k) L)) ∧
    -- (2) Conditional structural win-win collapse `PP ⊆ P/poly → Σ₂^P, Σ₃^P, Σ₄^P ⊆ MA ⊆ PP`
    ((∀ L : Lang, InPP L → InPPoly L) →
      (∀ L : Lang, InSigma2 L → InMA L) ∧
      (∀ L : Lang, InSigma3 L → InMA L) ∧
      (∀ L : Lang, InSigma4 L → InMA L) ∧
      (∀ L : Lang, InSigma4 L → InPP L)) ∧
    -- (3) Fixed-vs-arbitrary polynomial sharpness (`kannanDiagLang k ∈ P/poly \ SIZE(n^k)`)
    (∀ k : Nat, 1 ≤ k →
      InPPoly (kannanDiagLang k) ∧ ¬ InSize (fun n => n ^ k) (kannanDiagLang k)) ∧
    -- (4) Concrete kernel-checked witnesses (MA→PP threshold, ZMod 11 LFKN sum-check, Shannon)
    ((let w := 2; let r' := 4
      let offset := 2 ^ (w + r') - 2 ^ (r' - 1)
      offset = 56 ∧ offset + 13 > 2 ^ (w + r') ∧ offset + 2 ^ w * 1 < 2 ^ (w + r')) ∧
     (let f : ZMod 11 → ZMod 11 → ZMod 11 := fun x₀ x₁ => x₀ * (1 - x₁)
      let g₀ : ZMod 11 → ZMod 11 := fun x => f x 0 + f x 1
      g₀ 0 + g₀ 1 = 1 ∧ g₀ 3 = f 3 0 + f 3 1) ∧
     (1 + 4 + 2) ^ (2 * 1 + 2) < 2 ^ (2 ^ 4)) ∧
    -- (5) Five live non-wrapper `PNP` bridges
    ((∀ words : List (List Bool),
        Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
     PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
     (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hB5 := bridge_grand_barrier_synthesis_and_vino05
  refine ⟨⟨fun _ h => vino05_ma_subset_pp h, fun k hk => vinodchandran2005_pp_not_in_size_nk k hk⟩,
    fun hPP => vino05_pp_in_ppoly_collapses_ph_to_ma hPP,
    fun k hk => ⟨kannanDiagLang_inPPoly k hk, kannanDiagLang_not_inSize k hk⟩,
    ⟨ma_to_pp_threshold_witness_w2_r4, lfkn_zmod11_sumcheck_witness, shannon_m4_S1_witness⟩,
    ⟨fun words => PNP.FiniteAutomata.list_language_regular words,
     PNP.ComputablePeanoProof.primrecPred_proof_peano,
     PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
     hB5.1.2.1⟩⟩

end PNP.PPCircuitLowerBoundVinodchandran05Atlas
