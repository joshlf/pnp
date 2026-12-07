/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AS87SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Ambos-Spies (1987): Minimal Pairs Atlas and Five Public `PNP` Bridges

This module assembles the complete Ambos-Spies (1987) formalization—unconditional `E \ P`
`≤_T^p`-minimal pairs, conditional `NP \ P` `≤_T^p`-minimal pairs and degree non-linearity
assuming `P ≠ NP`, sharpness contrasts, and executable `decide` witnesses—together with five
cross-module bridges into the public `PNP` library:

1. **Bridge 1 (`PNP.ConstructiveKarpLipton`):** connects `P ≠ NP ↔ ∃` `NP` `≤_T^p`-minimal pair
   with constructive non-uniform lower bounds (`diagonalHardLang ∉ P/poly`,
   `diagonalHardLang ∉ SATCertificate.InP`) and self-reducible Karp–Lipton collapse.
2. **Bridge 2 (`PNP.SelfReduciblePSPACE`):** connects the `E \ P` and `NP \ P` minimal-pair
   theorems with bottom-up primitive-recursive `QBF` evaluation and the unconditional refutation
   of uniform `QBF`-collapsing oracle solvers.
3. **Bridge 3 (`PNP.FiniteAutomata`):** proves directly that every finite word list compiled by
   `PNP.FiniteAutomata.compile` lies inside `PNP.AS87.InP` and hence strictly below every
   `≤_T^p`-minimal pair (`PolyTuringRed` to both components).
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** embeds the `P ⊆ NP` and `P ⊆ E ⊆ EXP`
   minimal-pair hierarchy alongside the Chandra–Kozen–Stockmeyer alternating complexity
   characterizations (`APTIME = PSPACE`, `ALOGSPACE = P`, `APSPACE = EXPTIME`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** unites unconditional `E \ P` minimal pairs,
   the `P ≠ NP ↔ ∃` `NP` minimal-pair equivalence, and `NP`-complete exclusion with the
   constructive core (`unconditional_constructive_separations_choice_free`) and four-barrier
   synthesis (`four_barrier_and_escape_route_synthesis`), isolating
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and the
   final unified Atlas theorem.
-/

set_option autoImplicit false

namespace PNP.AS87

/-! ## Section 1: Five Live Public `PNP` Bridges -/

/-- **Bridge 1 (`PNP.ConstructiveKarpLipton`):**
Connects the Ambos-Spies characterization `P ≠ NP ↔ ∃ A B ∈ NP, IsMinimalPairT A B` with
`ConstructiveKarpLipton`'s `SATCertificate.InP ⊆ InPPoly`, unconditional
`diagonalHardLang ∉ P/poly` (`¬SATCertificate.InP diagonalHardLang`), and constructive
self-reducible Karp–Lipton collapse (`InPPoly SATCertificate.satWord → Π₂ = Σ₂`). -/
theorem as87_bridge_constructive_karp_lipton :
    ((¬∀ L : Lang, InNP L → InP L) ↔
      ∃ A B : Lang, InNP A ∧ InNP B ∧ IsMinimalPairT A B) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (¬SATCertificate.InP PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ L : Word → Bool, SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    (PNP.ConstructiveKarpLipton.InPPoly SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List OracleCircuit.Circuit,
            Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨as87_p_ne_np_iff_exists_np_minimal_pair,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inP,
   fun _ h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly h,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-- **Bridge 2 (`PNP.SelfReduciblePSPACE`):**
Situates unconditional `E \ P` (`⊆ EXP`) minimal pairs and the conditional `NP \ P`
minimal-pair equivalence alongside `SelfReduciblePSPACE`'s primitive-recursive `QBF` language
and unconditional uniform-oracle refutation for `QBFCollapsingOracle`. -/
theorem as87_bridge_self_reducible_pspace :
    (∃ A B : Lang, InE A ∧ InE B ∧ InEXP A ∧ InEXP B ∧ IsMinimalPairT A B) ∧
    ((¬∀ L : Lang, InNP L → InP L) ↔
      ∃ A B : Lang, InNP A ∧ InNP B ∧ IsMinimalPairT A B) ∧
    (∀ xs : Word,
      PNP.SelfReduciblePSPACE.qbfWordFast xs = PNP.SelfReduciblePSPACE.qbfWord xs) ∧
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    (¬∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  obtain ⟨A, B, hAE, hBE, hAEXP, hBEXP, hMinT, _, _, _⟩ := as87_exists_turing_minimal_pair_in_e
  exact ⟨⟨A, B, hAE, hBE, hAEXP, hBEXP, hMinT⟩,
    as87_p_ne_np_iff_exists_np_minimal_pair,
    PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord,
    PNP.SelfReduciblePSPACE.qbfWord_primrec,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-- Every finite word list compiled by `PNP.FiniteAutomata.compile` has its executable DFA
decider `PNP.FiniteAutomata.decideWord words` inside `PNP.AS87.InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  obtain ⟨Ksh, hKsh⟩ := memListProg_spec words
  refine ⟨memListProg words, PolyBound.mk Ksh 1, fun x => ?_⟩
  obtain ⟨c, hc, hEv⟩ := hKsh x
  have hEq : decide (x ∈ words) = PNP.FiniteAutomata.decideWord words x := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (PNP.FiniteAutomata.decideWord_iff words x).symm
  rw [hEq] at hEv
  have hBnd : c ≤ (PolyBound.mk Ksh 1).eval x.length := by
    simp only [PolyBound.eval_mk_one]; exact hc
  unfold WordProg.runBool
  rw [evalWordProg_mono hEv hBnd]
  rfl

/-- **Bridge 3 (`PNP.FiniteAutomata`):**
Every finite-list language compiled by `PNP.FiniteAutomata` is regular, lies strictly inside
`PNP.AS87.InP`, and therefore sits `≤_T^p`-below both components of **every** `≤_T^p`-minimal
pair (never forming a minimal pair itself); moreover, `FiniteDiagonal.language` is regular. -/
theorem as87_bridge_finite_automata_below_minimal_pairs :
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      ∀ A B : Lang, IsMinimalPairT A B →
        PolyTuringRed (PNP.FiniteAutomata.decideWord words) A ∧
        PolyTuringRed (PNP.FiniteAutomata.decideWord words) B ∧
        ¬IsMinimalPairT (PNP.FiniteAutomata.decideWord words) A) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular
        ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) := by
  refine ⟨fun words => ?_, PNP.FiniteAutomata.diagonal_language_regular⟩
  have hP : InP (PNP.FiniteAutomata.decideWord words) := finiteAutomata_decideWord_inP words
  refine ⟨PNP.FiniteAutomata.list_language_regular words, hP, fun A B _ =>
    ⟨inP_polyTuringRed_any hP A, inP_polyTuringRed_any hP B, fun hMin => hMin.1 hP⟩⟩

open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore in
/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects the Ambos-Spies `P ⊆ NP` and `P ⊆ E ⊆ EXP` minimal-pair hierarchy with the
Chandra–Kozen–Stockmeyer alternating complexity characterizations (`APTIME ⊆ PSPACE`,
`PSPACE ⊆ NPSPACE`, `NPSPACE ⊆ APTIME`, `ALOGSPACE = P`, `APSPACE = EXPTIME`). -/
theorem as87_bridge_cks_aptime_pspace :
    (∀ L : Lang, InP L → InNP L) ∧
    (∀ L : Lang, InP L → InE L) ∧
    (∀ L : Lang, InE L → InEXP L) ∧
    (∃ A B : Lang, InE A ∧ InE B ∧ InEXP A ∧ InEXP B ∧ IsMinimalPairT A B) ∧
    (∀ L : List Bool → Bool, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L : List Bool → Bool, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ L : List Bool → Bool, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : Nat),
        ∀ x : List Bool,
          dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
          ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
            q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
    (∀ L : List Bool → Bool, PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : TapeATM Q Γ) (S : Nat → Nat),
        PNP.CKSAPTimeEqPSPACETheorem.PolyBounded S ∧ ∀ x : List Bool,
          (L x = true ↔
            (savitchATM
                (PNP.CKSAPTimeEqPSPACETheorem.encEdge (M.toATM x)
                  (cfgSet x.length (S x.length)))
                (PNP.CKSAPTimeEqPSPACETheorem.encGoal (M.toATM x)
                  (cfgSet x.length (S x.length)))
                (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card)).eval
              (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card *
                (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card + 2) +
                Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card + 1)
              (.target
                (PNP.CKSAPTimeEqPSPACETheorem.encode
                  (cfgSet x.length (S x.length))
                  (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) M.init)
                (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) []) = true) ∧
          Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card ≤
            Nat.size (Fintype.card Q * ((x.length + 1) *
              (S x.length * (Fintype.card Γ + 1) ^ S x.length)))) := by
  obtain ⟨A, B, hAE, hBE, hAEXP, hBEXP, hMinT, _, _, _⟩ := as87_exists_turing_minimal_pair_in_e
  exact ⟨fun _ h => inP_subset_inNP h,
    fun _ h => inP_subset_inE h,
    fun _ h => inE_subset_inEXP h,
    ⟨A, B, hAE, hBE, hAEXP, hBEXP, hMinT⟩,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1,
    fun _ h => PNP.CKSAPTimeEqPSPACETheorem.npspace_subset_aptime_savitch h⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Unites unconditional `E \ P` `≤_T^p`-minimal pairs, `P ≠ NP ↔ ∃` `NP` `≤_T^p`-minimal pair,
and `NP`-complete exclusion with the constructive core of
`unconditional_constructive_separations_choice_free` (active-variable SAT equivalence and
constructive Shannon lower bound `diagonalHardLang ∉ P/poly`) and the four formal barriers of
`four_barrier_and_escape_route_synthesis` (relativization vs. non-extensionality, natural
proofs vs. anti-largeness, indirect-diagonalization quartic ceiling, and Williams/meta-complexity
thresholds). `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly
to this bridge and the final unified Atlas theorem. -/
theorem as87_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Ambos-Spies (1987) core minimal-pair & obstruction theorems:
    ((∃ A B : Lang, InE A ∧ InE B ∧ InEXP A ∧ InEXP B ∧ IsMinimalPairT A B) ∧
      ((¬∀ L : Lang, InNP L → InP L) ↔
        ∃ A B : Lang, InNP A ∧ InNP B ∧ IsMinimalPairT A B) ∧
      (∀ A B : Lang, IsNPHardT A → InNP B → ¬InP B →
        ¬IsMinimalPairT A B ∧ ¬IsMinimalPairT B A)) ∧
    -- (2) Constructive core (`unconditional_constructive_separations_choice_free`):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Four-barrier & escape-route synthesis (`four_barrier_and_escape_route_synthesis`):
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) ∧
        (∃ p₁ p₂ : BinaryMachine.Program,
          (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
            BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : Word) (m T : Nat),
            SATCertificate.compileTableauWord p₁ x m T ≠
              SATCertificate.compileTableauWord p₂ x m T))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  obtain ⟨A, B, hAE, hBE, hAEXP, hBEXP, hMinT, _, _, _⟩ := as87_exists_turing_minimal_pair_in_e
  have hCore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hBar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨⟨A, B, hAE, hBE, hAEXP, hBEXP, hMinT⟩,
      as87_p_ne_np_iff_exists_np_minimal_pair,
      fun _ _ hHard hBNP hBNotP => as87_np_complete_never_in_np_minimal_pair hHard hBNP hBNotP⟩,
    ⟨fun f => hCore.1 f, hCore.2.1⟩,
    ⟨⟨⟨hBar.1.1.1, hBar.1.1.2.1, hBar.1.1.2.2.1, hBar.1.1.2.2.2.1, hBar.1.1.2.2.2.2.1⟩,
        hBar.1.2⟩,
      hBar.2.1.1, hBar.2.2.1.1, hBar.2.2.2.1⟩⟩

/-! ## Section 2: Unified Ambos-Spies (1987) Atlas Theorems -/

/-- **PA-Consistency-Free Core Atlas (`as87_minimal_pairs_atlas_core`):**
Bundles all core Ambos-Spies (1987) results without any Peano Arithmetic consistency assumption:
1. Unconditional `≤_T^p`-minimal pair inside `E \ P` (`⊆ EXP`);
2. Conditional `≤_T^p`-minimal pair inside `NP \ P` assuming `P ≠ NP` (and `satLang ∉ P`);
3. Non-linearity and absence of any minimum non-`P` degree in `NP \ P` under `P ≠ NP`;
4. Sharpness contrasts (`P ≠ NP ↔ ∃` `NP` minimal pair, `NP`-complete exclusion, overlap failure);
5. All five executable `decide`-checked finite witnesses;
6. Live public `PNP` Bridges 1–4 (`ConstructiveKarpLipton`, `SelfReduciblePSPACE`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`). -/
theorem as87_minimal_pairs_atlas_core :
    -- (1) Flagship Theorem 1: unconditional `≤_T^p`-minimal pair in `E \ P` (`⊆ EXP`):
    (∃ A B : Lang, InE A ∧ InE B ∧ InEXP A ∧ InEXP B ∧
      IsMinimalPairT A B ∧ IsMinimalPairM A B ∧ ¬PolyTuringRed A B ∧ ¬PolyTuringRed B A) ∧
    -- (2) Flagship Theorem 2 & SAT specialization:
    ((¬∀ L : Lang, InNP L → InP L) →
      ∃ A B : Lang, InNP A ∧ InNP B ∧
        IsMinimalPairT A B ∧ IsMinimalPairM A B ∧ ¬PolyTuringRed A B ∧ ¬PolyTuringRed B A) ∧
    (¬InP satLang →
      ∃ A B : Lang, InNP A ∧ InNP B ∧
        IsMinimalPairT A B ∧ IsMinimalPairM A B ∧ ¬PolyTuringRed A B ∧ ¬PolyTuringRed B A) ∧
    -- (3) Degree non-linearity & no minimum non-`P` degree in `NP \ P`:
    ((¬∀ L : Lang, InNP L → InP L) →
      (¬∃ M : Lang, InNP M ∧ ¬InP M ∧ ∀ B : Lang, InNP B → ¬InP B → PolyTuringRed M B) ∧
      (¬∃ M : Lang, InNP M ∧ ¬InP M ∧ ∀ B : Lang, InNP B → ¬InP B → PolyManyOneRed M B)) ∧
    -- (4) Sharpness contrasts:
    (((¬∀ L : Lang, InNP L → InP L) ↔
        ∃ A B : Lang, InNP A ∧ InNP B ∧ IsMinimalPairT A B) ∧
      (∀ A B : Lang, IsNPHardT A → InNP B → ¬InP B →
        ¬IsMinimalPairT A B ∧ ¬IsMinimalPairT B A) ∧
      (∀ L : Lang, ¬InP L → ¬IsMinimalPairM L L ∧ ¬IsMinimalPairT L L)) ∧
    -- (5) Executable finite witnesses & public `PNP` Bridges 1–4:
    ((band 0 = 2 ∧ band 1 = 16 ∧ ∀ n : Fin 64, finiteBandWindowCount n.val ≤ 1) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
      (∀ words : List Word, InP (PNP.FiniteAutomata.decideWord words)) ∧
      (∀ L : List Bool → Bool, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L)) :=
  ⟨as87_exists_turing_minimal_pair_in_e,
   as87_p_ne_np_implies_np_turing_minimal_pair,
   as87_sat_not_inP_implies_np_turing_minimal_pair,
   fun hNe => let h := as87_np_degree_not_linear_order hNe; ⟨h.2.1, h.2.2⟩,
   ⟨as87_p_ne_np_iff_exists_np_minimal_pair,
    fun _ _ hHard hBNP hBNotP => as87_np_complete_never_in_np_minimal_pair hHard hBNP hBNotP,
    as87_dense_overlap_breaks_switcher.2.1⟩,
   ⟨⟨as87_witness_parity_band_switcher.1, as87_witness_parity_band_switcher.2.1,
      as87_witness_parity_band_switcher.2.2.1⟩,
    as87_bridge_constructive_karp_lipton.2.1,
    as87_bridge_self_reducible_pspace.2.2.2.1,
    finiteAutomata_decideWord_inP,
    as87_bridge_cks_aptime_pspace.2.2.2.2.1⟩⟩

/-- **Full Unified Ambos-Spies (1987) Atlas (`as87_minimal_pairs_atlas`):**
Combines `as87_minimal_pairs_atlas_core` with Bridge 5 (`PNP.GrandBarrierSynthesis`), placing
Ambos-Spies's unconditional `E \ P` and conditional `NP \ P` Turing-minimal pairs directly
alongside the repository's four formal complexity barriers and constructive lower bounds. -/
theorem as87_minimal_pairs_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∃ A B : Lang, InE A ∧ InE B ∧ InEXP A ∧ InEXP B ∧
      IsMinimalPairT A B ∧ IsMinimalPairM A B ∧ ¬PolyTuringRed A B ∧ ¬PolyTuringRed B A) ∧
    ((¬∀ L : Lang, InNP L → InP L) ↔
      ∃ A B : Lang, InNP A ∧ InNP B ∧ IsMinimalPairT A B) ∧
    ((¬∀ L : Lang, InNP L → InP L) →
      ∃ A B : Lang, InNP A ∧ InNP B ∧
        IsMinimalPairT A B ∧ IsMinimalPairM A B ∧ ¬PolyTuringRed A B ∧ ¬PolyTuringRed B A) ∧
    (∀ A B : Lang, IsNPHardT A → InNP B → ¬InP B →
      ¬IsMinimalPairT A B ∧ ¬IsMinimalPairT B A) ∧
    (∀ words : List Word, InP (PNP.FiniteAutomata.decideWord words)) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) := by
  have hB5 := as87_bridge_grand_barrier_synthesis
  exact ⟨as87_exists_turing_minimal_pair_in_e,
    as87_p_ne_np_iff_exists_np_minimal_pair,
    as87_p_ne_np_implies_np_turing_minimal_pair,
    fun _ _ hHard hBNP hBNotP => as87_np_complete_never_in_np_minimal_pair hHard hBNP hBNotP,
    finiteAutomata_decideWord_inP,
    hB5.2.1.2,
    ⟨hB5.2.2.1.1.2.1, hB5.2.2.1.1.2.2.1, hB5.2.2.1.1.2.2.2.1, hB5.2.2.1.1.2.2.2.2⟩,
    hB5.2.2.2.1⟩

end PNP.AS87
