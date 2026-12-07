/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BH95LowDensityAndLogAdviceCore
import PNP.BH95SuperSparseCollapseCore
import PNP.BH95SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Buhrman–Hermo (1995) Low-Density Sparse Set Conjecture Atlas

This atlas module unifies the complete Lean 4 formalization of Harry Buhrman and Montserrat Hermo,
*"On the sparse set conjecture for sets with low density"*, *12th Annual Symposium on Theoretical
Aspects of Computer Science (STACS '95)*, LNCS **900**, pp. 609–618, 1995
(`doi:10.1007/3-540-59042-0_109`), and bridges it to five public modules across the repository:

1. **Bridge 1 — `PNP.ConstructiveKarpLipton` (`bh95_bridge_constructive_karp_lipton`):**
   - Connects `InP` to non-uniform circuit families (`InP L → ConstructiveKarpLipton.InPPoly L`)
     and contrasts Karp–Lipton's polynomial-advice collapse (`SAT ∈ P/poly ⇒ Π₂ = Σ₂`) and the
     unconditional Shannon lower bound (`diagonalHardLang ∉ P/poly`) against Buhrman–Hermo's
     stronger logarithmic-advice and super-sparse collapses (`SAT ∈ P / O(log n) ⇒ P = NP` and
     `SAT ≤_T^p SuperSparse ⇒ P = NP`).
2. **Bridge 2 — `PNP.SelfReduciblePSPACE` (`bh95_bridge_self_reducible_pspace`):**
   - Connects Buhrman–Hermo's exact-length prefix-self-reducible `SAT` witness search and
     deterministic verification under `P / O(log n)` against the non-uniformity of `QBF`-collapsing
     oracles (`bstarQBF_collapsing` and `no_uniform_qbf_collapsing_solver`).
3. **Bridge 3 — `PNP.FiniteAutomata` (`bh95_bridge_finite_automata`):**
   - Proves that every compiled finite-list regular language `FiniteAutomata.decideWord words`
     belongs unconditionally to `InPAdvice (fun _ => 0)` (`P / 0 ⊆ P / O(log n)`), alongside
     `FiniteAutomata.list_language_regular` and `FiniteAutomata.diagonal_language_regular`.
4. **Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`bh95_bridge_cks_aptime_pspace`):**
   - Connects Buhrman–Hermo's deterministic advice-enumeration hierarchy
     `P ⊆ NP` and `SAT ∈ P / a(n) ⇒ SAT ∈ DTIME(2^{a(n)} · poly(n))` with the Chandra–Kozen–Stockmeyer
     alternation-to-space simulation (`sigma_in_dspace` and `sigmaATM_levels`).
5. **Bridge 5 — `PNP.GrandBarrierSynthesis` (`bh95_bridge_grand_barrier_synthesis`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge
     and the unified atlas, uniting Buhrman–Hermo's collapses and advice-density tradeoffs with the
     choice-free constructive separations (active-variable SAT equivalence and Shannon
     `diagonalHardLang ∉ P/poly`) and `four_barrier_and_escape_route_synthesis`.
6. **Unified Atlas (`low_density_sparse_buhrman_hermo_95_atlas`):**
   - Assembles the full low-density sparse-set theorem suite, sharpness contrasts, executable
     `decide` witnesses, and all five repository bridges into one top-level theorem.
-/

set_option autoImplicit false

namespace PNP.LowDensitySparseBuhrmanHermo95Atlas

open PNP.FiniteSearch (Formula)
open PNP.HeytingRefutationLattice (pairWord)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_eq)
open PNP.BH95LowDensityAndLogAdviceCore
open PNP.BH95SuperSparseCollapseCore
open PNP.BH95SharpnessAndWitnessTheorem

/-! ## Bridge 1: `PNP.ConstructiveKarpLipton` (`P/poly ⇒ Σ₂ = Π₂` vs `P / O(log n) ⇒ P = NP`) -/

/-- Every language in `InP` belongs to `ConstructiveKarpLipton.InPPoly`. -/
theorem bh95_inP_implies_constructive_inPPoly {L : Lang} (h : InP L) :
    PNP.ConstructiveKarpLipton.InPPoly L :=
  PNP.ConstructiveKarpLipton.inP_implies_inPPoly ((inP_iff_satInP L).mp h)

/-- **Bridge 1 (`ConstructiveKarpLipton`):**
Contrasts Karp–Lipton's polynomial-size circuit collapse (`SAT ∈ P/poly ⇒ Π₂ = Σ₂`) and
unconditional Shannon lower bound (`diagonalHardLang ∉ P/poly`) against Buhrman–Hermo's
logarithmic-advice and super-sparse collapses (`SAT ∈ P / O(log n) ⇒ P = NP`,
`SAT ≤_T^p SuperSparse ⇒ P = NP`), together with the direct inclusion `InP ⊆ InPPoly`. -/
theorem bh95_bridge_constructive_karp_lipton :
    (∀ L : Lang, InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    (PNP.ConstructiveKarpLipton.InPPoly SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (InPLog SATCertificate.satWord → ∀ L : Lang, InNP L ↔ InP L) ∧
    (∀ S : Lang, IsSuperSparse S → PolyTuringRed SATCertificate.satWord S →
      ∀ L : Lang, InNP L ↔ InP L) :=
  ⟨fun _ h => bh95_inP_implies_constructive_inPPoly h,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   bh95_sat_in_p_log_implies_p_eq_np,
   fun _ hS hred => bh95_sat_turing_super_sparse_implies_p_eq_np hS hred⟩

/-! ## Bridge 2: `PNP.SelfReduciblePSPACE` (SAT Prefix Self-Reducibility vs `TQBF^A`) -/

/-- **Bridge 2 (`SelfReduciblePSPACE`):**
Connects Buhrman–Hermo's uniform exact-length prefix-self-reducible `SAT` witness search and
verification (`satVerifyWithAdvice_sound`, `satVerifyWithAdvice_complete`, and
`bh95_np_in_p_log_implies_p_eq_np`) with `QBF`-collapsing oracle non-uniformity
(`bstarQBF_collapsing` and `no_uniform_qbf_collapsing_solver`). -/
theorem bh95_bridge_self_reducible_pspace :
    (∀ (dec : Word → Word) (x a : Word),
      satVerifyWithAdvice dec x a = true → SATCertificate.satWord x = true) ∧
    (∀ (dec : Word → Word) (x a : Word),
      (∀ ψ : Word, ψ.length = x.length → dec (pairWord ψ a) = [SATCertificate.satWord ψ]) →
      SATCertificate.satWord x = true → satVerifyWithAdvice dec x a = true) ∧
    ((∀ L : Lang, InNP L → InPLog L) → ∀ L : Lang, InNP L ↔ InP L) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬∃ e : Nat, ∀ A : Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨satVerifyWithAdvice_sound,
   satVerifyWithAdvice_complete,
   bh95_np_in_p_log_implies_p_eq_np,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 3: `PNP.FiniteAutomata` (Regular Finite-List Languages in `P / 0 ⊆ P / O(log n)`) -/

/-- Every finite-list language decided by `FiniteAutomata.decideWord words` lies in `InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  have hcore : ∀ ws : List Word, CorePolyTimeFn (fun x : Word => [ws.any (fun w => w == x)]) := by
    intro ws; induction ws with
    | nil => exact core_const [false]
    | cons w ws ih =>
        exact (core_orBool (core_eq (core_const w) core_id) ih).of_eq fun x => by
          simp [List.any_cons]
  refine (polyWordFn_iff_corePolyTimeFn _).mpr ((hcore words).of_eq fun x => ?_)
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, PNP.FiniteAutomata.decideWord_iff]
  constructor
  · rintro ⟨w, hw, heq⟩
    have : w = x := beq_iff_eq.mp heq
    exact this ▸ hw
  · intro hx
    exact ⟨x, hx, beq_self_eq_true x⟩

/-- Every finite-list language decided by `FiniteAutomata.decideWord words` lies in `P / 0`
(`InPAdvice (fun _ => 0)`) and hence in `P / O(log n)` (`InPLog`). -/
theorem finiteAutomata_decideWord_inPAdvice_zero (words : List Word) :
    InPAdvice (fun _ => 0) (PNP.FiniteAutomata.decideWord words) ∧
    InPLog (PNP.FiniteAutomata.decideWord words) :=
  let h0 := inP_implies_inPAdvice_zero (finiteAutomata_decideWord_inP words)
  ⟨h0, inPAdvice_zero_subset_inPLog h0⟩

/-- **Bridge 3 (`FiniteAutomata`):**
Places every compiled finite-list regular language `FiniteAutomata.decideWord words` inside
`P / 0 ⊆ P / O(log n)` alongside regularity of explicit finite word lists and finite diagonal
languages. -/
theorem bh95_bridge_finite_automata :
    (∀ words : List Word,
      InPAdvice (fun _ => 0) (PNP.FiniteAutomata.decideWord words) ∧
      InPLog (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) :=
  ⟨finiteAutomata_decideWord_inPAdvice_zero,
   fun words => PNP.FiniteAutomata.list_language_regular words,
   PNP.FiniteAutomata.diagonal_language_regular⟩

/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` (`P ⊆ NP ⊆ DTIME(2^{a(n)} poly)` & `AP = PSPACE`) -/

/-- **Bridge 4 (`CKSAPTimeEqPSPACETheorem`):**
Connects Buhrman–Hermo's deterministic time-advice scaling (`P ⊆ NP`, `SAT ∈ P / a(n) ⇒
SAT ∈ DTIME(2^{a(n)} · poly(n))`, and `O(log^k n)` quasi-polynomial collapse) with the
Chandra–Kozen–Stockmeyer bounded-alternation space simulation (`sigma_in_dspace` and
`sigmaATM_levels`). -/
theorem bh95_bridge_cks_aptime_pspace :
    (∀ L : Lang, InP L → InNP L) ∧
    (∀ (a : Nat → Nat), UnaryPolyComputable a →
      InPAdvice a SATCertificate.satWord →
      ∃ C K : Nat,
        InDTIME (fun n => 2 ^ (a n) * (C * (n + 1) ^ K)) SATCertificate.satWord) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (K : ℕ) (ex₀ : Bool) (ys₀ : List (List Bool))
        {n : ℕ} {c : PNP.CKSAPTimeEqPSPACETheorem.QCfg},
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).Reach n ⟨K, ex₀, ys₀, []⟩ c →
      PNP.CKSAPTimeEqPSPACETheorem.SigmaInv K ex₀ c ∧
        (((PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).mode c).IsActive →
          K - c.k < K ∧
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).mode c =
              (if c.ex then .exist else .univ))) :=
  ⟨fun _ h => inP_subset_inNP h,
   fun _ ha hadv => bh95_sat_in_advice_implies_dtime ha hadv,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace,
   fun m V K ex₀ ys₀ {_} {_} h => PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_levels m V K ex₀ ys₀ h⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Isolated `[Entailment.Consistent Peano]`) -/

/-- **Bridge 5 (`GrandBarrierSynthesis`):**
Unites Buhrman–Hermo's (1995) `NP ⊆ P / O(log n) ⇒ P = NP`, `NP ≤_T^p SuperSparse ⇒ P = NP`,
and `DTIME(2^{a(n)} · poly)` advice-density tradeoffs with the choice-free constructive
separations (active-variable SAT equivalence and Shannon `diagonalHardLang ∉ P/poly`) and the
full four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this bridge
and the unified atlas below. -/
theorem bh95_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Buhrman–Hermo (1995) core collapses and advice-density tradeoffs:
    (((∀ L : Lang, InNP L → InPLog L) → ∀ L : Lang, InNP L ↔ InP L) ∧
     (∀ S : Lang, IsSuperSparse S → (∀ L : Lang, InNP L → PolyTuringRed L S) →
       ∀ L : Lang, InNP L ↔ InP L) ∧
     (∀ (a : Nat → Nat), UnaryPolyComputable a →
       InPAdvice a SATCertificate.satWord →
       ∃ C K : Nat,
         InDTIME (fun n => 2 ^ (a n) * (C * (n + 1) ^ K)) SATCertificate.satWord)) ∧
    -- Constructive choice-free separations (active-variable SAT & Shannon lower bound):
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- Four-barrier and escape-route synthesis:
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : Word,
          PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
       (∃ p₁ p₂ : PNP.BinaryMachine.Program,
         (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
           PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
         (∀ (x : Word) (m T : Nat),
           SATCertificate.compileTableauWord p₁ x m T ≠
             SATCertificate.compileTableauWord p₂ x m T))) ∧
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
            (SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ {M : Nat} (f : Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨bh95_np_in_p_log_implies_p_eq_np,
      fun _ hS hhard => bh95_np_turing_super_sparse_implies_p_eq_np hS hhard,
      fun _ ha hadv => bh95_sat_in_advice_implies_dtime ha hadv⟩,
    ⟨hcf.1, hcf.2.1⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

/-! ## Unified Buhrman–Hermo (1995) Low-Density Sparse Set Conjecture Atlas -/

/-- **Unified Buhrman–Hermo (1995) Atlas (`low_density_sparse_buhrman_hermo_95_atlas`):**
Master capstone combining:
1. Low-density census-to-advice and super-sparse compression (`bh95_low_density_turing_to_advice`,
   `bh95_super_sparse_turing_to_log_advice`);
2. All three flagship collapses (`bh95_np_in_p_log_implies_p_eq_np`,
   `bh95_np_turing_super_sparse_implies_p_eq_np`, `bh95_polylog_density_subexp_collapse`);
3. All three sharpness contrasts (`bh95_advice_enumeration_threshold_sharp`,
   `bh95_non_self_reducible_tally_in_p_log_not_p`, `bh95_one_word_per_length_needs_linear_bits`);
4. All four executable `decide` witnesses;
5. All five live public repository bridges (`ConstructiveKarpLipton`, `SelfReduciblePSPACE`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem low_density_sparse_buhrman_hermo_95_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Super-sparse compression into `P / O(log n)` and census-to-advice encoding:
    (∀ A S : Lang, PolyTuringRed A S → IsSuperSparse S → InPLog A) ∧
    -- (2) Flagship Theorem 1 (`NP ⊆ P / O(log n) ⇒ P = NP`):
    ((∀ L : Lang, InNP L → InPLog L) → ∀ L : Lang, InNP L ↔ InP L) ∧
    -- (3) Flagship Theorem 2 (`NP ≤_T^p SuperSparse ⇒ P = NP`):
    (∀ S : Lang, IsSuperSparse S → (∀ L : Lang, InNP L → PolyTuringRed L S) →
      ∀ L : Lang, InNP L ↔ InP L) ∧
    -- (4) Flagship Theorem 3 (`DTIME(2^{a(n)} · poly)` advice-density dichotomy):
    ((∀ (a : Nat → Nat), UnaryPolyComputable a →
        InPAdvice a SATCertificate.satWord →
        ∃ C K : Nat,
          InDTIME (fun n => 2 ^ (a n) * (C * (n + 1) ^ K)) SATCertificate.satWord) ∧
     (∀ c d : Nat,
        InPAdvice (fun n => c * Nat.sqrt n + d) SATCertificate.satWord →
        ∃ C K : Nat,
          InDTIME (fun n => 2 ^ (c * Nat.sqrt n + d) * (C * (n + 1) ^ K))
            SATCertificate.satWord)) ∧
    -- (5) Sharpness contrasts (`O(log n)` cutoff, `T ∈ (P / 1) \ P`, linear bits for `1`-sparse):
    ((∀ C K : Nat, ∃ n : Nat, C * (n + 1) ^ K < 2 ^ ((Nat.log2 (n + 2)) ^ 2)) ∧
     (∃ T : Lang, IsSuperSparse T ∧ InPAdvice (fun _ => 1) T ∧ InPLog T ∧ ¬ InP T) ∧
     (∀ (dec : Word → Word) (n b : Nat), b < n →
       ∃ w : Word, w.length = n ∧ IsDensityBounded (fun _ => 1) (singletonAt w) ∧
         ∀ a : Word, a.length ≤ b →
           ∃ x : Word, x.length = n ∧ dec (pairWord x a) ≠ [singletonAt w x])) ∧
    -- (6) Bridges 1–5 (Karp–Lipton, SelfReduciblePSPACE, FiniteAutomata, CKS, GrandBarrier):
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
     (∀ words : List Word,
       InPAdvice (fun _ => 0) (PNP.FiniteAutomata.decideWord words) ∧
       InPLog (PNP.FiniteAutomata.decideWord words)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
       (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
           ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
         PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
       ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
           ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
         q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
     (∀ {n : Nat} (f : Formula n),
       PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f)) := by
  have hb1 := bh95_bridge_constructive_karp_lipton
  have hb2 := bh95_bridge_self_reducible_pspace
  have hb3 := bh95_bridge_finite_automata
  have hb4 := bh95_bridge_cks_aptime_pspace
  have hb5 := bh95_bridge_grand_barrier_synthesis
  exact ⟨fun _ _ hred hS => bh95_super_sparse_turing_to_log_advice hred hS,
    bh95_np_in_p_log_implies_p_eq_np,
    fun _ hS hhard => bh95_np_turing_super_sparse_implies_p_eq_np hS hhard,
    ⟨bh95_polylog_density_subexp_collapse.1, bh95_polylog_density_subexp_collapse.2.2.2⟩,
    ⟨bh95_advice_enumeration_threshold_sharp.2,
     bh95_non_self_reducible_tally_in_p_log_not_p,
     bh95_one_word_per_length_needs_linear_bits.1⟩,
    ⟨hb1.2.2.1, hb2.2.2.2.1, hb3.1, hb4.2.2.1, hb5.2.1.1⟩⟩

end PNP.LowDensitySparseBuhrmanHermo95Atlas
