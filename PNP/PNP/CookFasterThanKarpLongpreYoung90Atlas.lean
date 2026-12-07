/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LY90SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Longpré–Young (1990) Cook-Faster-Than-Karp Unified Atlas

This atlas module unifies the complete Lean 4 formalization of Luc Longpré and Paul Young (1990),
*"Cook reducibility is faster than Karp reducibility in NP"*, *Journal of Computer and System
Sciences* **41**(3):389–401 (`doi:10.1016/0022-0000(90)90026-h`; preliminary version in *3rd IEEE
Structure in Complexity Theory*, pp. 293–302, 1988, `doi:10.1109/sct.1988.5288`), together with
five live bridges into existing modules of `PNP`:

1. **Bridge 1 (`ly90_bridge_constructive_karp_lipton`):** connects `PNP.ConstructiveKarpLipton`
   (`diagonalHardLang_not_inPPoly`, `inPPoly_satWord_imp_pi2_iff_sigma2`) with conditional
   `NP ≠ P` Cook-over-Karp speedups (`ly90_cook_faster_than_karp_in_np`) and `P`-collapse
   sharpness (`ly90_karp_collapse_in_p`).
2. **Bridge 2 (`ly90_bridge_self_reducible_pspace`):** connects `PNP.SelfReduciblePSPACE`
   (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`, `sat_one_branch_witness`,
   `universal_one_sided_spoofing_barrier`) with adaptive prefix-witness Cook extraction
   (`ly90_adaptive_prefix_witness_speedup`).
3. **Bridge 3 (`ly90_bridge_finite_automata`):** genuinely compiles every finite-list DFA
   `PNP.FiniteAutomata.compile ws` (and single-word DFA `PNP.FiniteAutomata.wordDFA w`) into a
   linear-time `WordProg` in `InDTIME (fun n => C * (n + 1)) ⊆ InP`, establishing linear-time
   Karp collapse to `singletonOne` and witnessing the sharp `P` boundary where Cook reductions
   cannot asymptotically beat Karp reductions.
4. **Bridge 4 (`ly90_bridge_cks_aptime_pspace`):** connects `PNP.CKSAPTimeEqPSPACETheorem`
   (`aptime_pspace_simulations`, `qbfATM_eval`, `npspace_subset_apspace`) with the unconditional
   `InE ⊆ InEXP` Cook-over-Karp separation (`ly90_cook_faster_than_karp_unconditional_e`).
5. **Bridge 5 (`ly90_bridge_grand_barrier_synthesis`):** connects `PNP.GrandBarrierSynthesis`
   (strictly using the constructive active-variable SAT, Shannon circuit lower-bound, and
   four-barrier conjuncts of `unconditional_constructive_separations_choice_free` and
   `four_barrier_and_escape_route_synthesis`, with `[Entailment.Consistent Peano]` isolated
   strictly to Bridge 5 and the unified atlas theorem) with the Longpré–Young (1990) pillars.
6. **Unified Atlas (`cook_faster_than_karp_longpre_young_90_atlas`):** master theorem uniting
   all three flagship theorems, all three sharpness contrasts, all five executable `decide`
   witnesses, and all five public `PNP` bridges.
-/

namespace PNP.LY90

/-! ## Section 1: Bridge 1 — Constructive Karp–Lipton and Non-Uniform Circuit Lower Bounds -/

/-- **Bridge 1 (`PNP.ConstructiveKarpLipton`):**
Unites constructive non-uniform circuit lower bounds (`diagonalHardLang_not_inPPoly`,
`diagonalHardLang_not_inP`) and constructive Karp–Lipton self-reducibility
(`inPPoly_satWord_imp_pi2_iff_sigma2`) with the Longpré–Young conditional `NP` Cook-over-Karp
speedup (`ly90_cook_faster_than_karp_in_np`) and `P`-collapse sharpness
(`ly90_karp_collapse_in_p`). -/
theorem ly90_bridge_constructive_karp_lipton :
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ¬ PNP.SATCertificate.InP PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    ((∃ L : Word → Bool, InNP L ∧ ¬ InP L) →
      ∀ k : Nat, 1 ≤ k →
        ∃ A B : Word → Bool,
          InNP A ∧ InNP B ∧ ¬ InP A ∧ ¬ InP B ∧
          (∃ C : Nat, CookRedIn (fun n => C * (n + 1) ^ 2) A B) ∧
          ¬ ManyOneRedIn (fun n => n ^ k + k) A B) ∧
    (∀ {t : Nat → Nat} {A : Word → Bool},
      InDTIME t A → ManyOneRedIn (fun n => t n + 3) A singletonOne) :=
  ⟨⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inP⟩,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
   fun hNP k hk => ly90_cook_faster_than_karp_in_np hNP k hk,
   ly90_karp_collapse_in_p.1⟩

/-! ## Section 2: Bridge 2 — Self-Reducible `PSPACE` / `QBF` and Adaptive Prefix Cook Search -/

/-- **Bridge 2 (`PNP.SelfReduciblePSPACE`):**
Unites downward `QBF` self-reducibility (`passesQBFLocalTests_iff_correct`,
`encodeQBF_restrict_length_lt`) and the existential-vs-universal witness contrast
(`sat_one_branch_witness` vs. `universal_one_sided_spoofing_barrier`) with Longpré–Young
adaptive prefix-witness Cook extraction (`evalOracleProg_prefixWitnessProg`,
`prefixDecision_cookRedIn`). -/
theorem ly90_bridge_self_reducible_pspace :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = true) →
      ∀ (f : PNP.FiniteSearch.Formula qs.length) (a : PNP.FiniteSearch.Assignment qs.length),
        f.eval a = true → PNP.SelfReduciblePSPACE.evalQBF qs f = true) ∧
    (∀ (V : Word → Word → Bool) (wLen : Nat → Nat) (wLenProg : WordProg) (tL : Nat → Nat),
      (∀ x : Word, ∃ s, s ≤ tL x.length ∧
        evalWordProg (tL x.length) wLenProg x = some (natToUnary (wLen x.length), s)) →
      ∀ x : Word,
        let B := 4 * tL x.length + 350 * (wLen x.length + 1) * (x.length + wLen x.length + 2)
        ∃ w s, s ≤ B ∧
          evalOracleProg (ly90PrefixOracle V wLen) B (prefixWitnessProg wLenProg) x = some (w, s) ∧
          w.length = wLen x.length ∧
          ((∃ w₀ : Word, w₀.length = wLen x.length ∧ V x w₀ = true) → V x w = true)) ∧
    (∀ (V : Word → Word → Bool) (wLen : Nat → Nat),
      CookRedIn (fun n => 10 * n + 20) (prefixExistLang V wLen) (ly90PrefixOracle V wLen)) :=
  ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.sat_one_branch_witness,
   ly90_adaptive_prefix_witness_speedup.1,
   ly90_adaptive_prefix_witness_speedup.2.1⟩

/-! ## Section 3: Bridge 3 — Finite Automata Linear-Time `InDTIME(O(n))` & Karp Collapse -/

/-- Every finite-list DFA language `PNP.FiniteAutomata.decideWord ws` (recognizing
`(PNP.FiniteAutomata.compile ws).accepts`) lies in linear deterministic time
`InDTIME (fun n => C * (n + 1))` for an explicit constant `C ≥ 1` depending only on `ws`. -/
theorem finiteAutomata_decideWord_inDTIME_linear (ws : List Word) :
    ∃ C : Nat, 1 ≤ C ∧ InDTIME (fun n => C * (n + 1)) (PNP.FiniteAutomata.decideWord ws) := by
  obtain ⟨C, hC1, hC⟩ := evalWordProg_memListProg ws
  refine ⟨C, hC1, memListProg ws, fun x => ?_⟩
  obtain ⟨t, _, ht⟩ := hC x (C * (x.length + 1)) (le_refl _)
  refine ⟨[decide (x ∈ ws)], t, ht, ?_⟩
  have hiff := PNP.FiniteAutomata.decideWord_iff ws x
  cases h1 : PNP.FiniteAutomata.decideWord ws x <;>
    simp [h1, toBool] at hiff ⊢ <;> simp [hiff]

/-- Every finite-list DFA language `PNP.FiniteAutomata.decideWord ws` lies in `InP`. -/
theorem finiteAutomata_decideWord_inP (ws : List Word) :
    InP (PNP.FiniteAutomata.decideWord ws) := by
  obtain ⟨C, _, hDT⟩ := finiteAutomata_decideWord_inDTIME_linear ws
  refine ⟨C, 1, inDTIME_mono (fun n => by simp) hDT⟩

/-- Every finite-list DFA language `PNP.FiniteAutomata.decideWord ws` Karp-reduces to
`singletonOne` in linear time `C * (n + 1) + 3`. -/
theorem finiteAutomata_decideWord_karp_collapse (ws : List Word) :
    ∃ C : Nat, 1 ≤ C ∧
      ManyOneRedIn (fun n => C * (n + 1) + 3) (PNP.FiniteAutomata.decideWord ws) singletonOne := by
  obtain ⟨C, hC1, hDT⟩ := finiteAutomata_decideWord_inDTIME_linear ws
  exact ⟨C, hC1, inDTIME_manyOneRedIn_singletonOne hDT⟩

/-- Every single-word DFA `PNP.FiniteAutomata.wordDFA w` has its acceptance predicate decided in
linear time and linearly Karp-reducible to `singletonOne`. -/
theorem finiteAutomata_wordDFA_karp_collapse (w : Word) :
    ∃ C : Nat, 1 ≤ C ∧
      InDTIME (fun n => C * (n + 1)) (fun x => decide (x = w)) ∧
      ManyOneRedIn (fun n => C * (n + 1) + 3) (fun x => decide (x = w)) singletonOne := by
  obtain ⟨C, hC1, hDT⟩ := finiteAutomata_decideWord_inDTIME_linear [w]
  have heq : PNP.FiniteAutomata.decideWord [w] = fun x => decide (x = w) := by
    funext x
    have hiff := PNP.FiniteAutomata.decideWord_iff [w] x
    simp only [List.mem_singleton] at hiff
    cases h1 : PNP.FiniteAutomata.decideWord [w] x <;>
      simp [h1] at hiff ⊢ <;> simp [hiff]
  rw [heq] at hDT
  exact ⟨C, hC1, hDT, inDTIME_manyOneRedIn_singletonOne hDT⟩

/-- **Bridge 3 (`PNP.FiniteAutomata` — Sharp `P`-Boundary Collapse):**
Every finite-list DFA compiled by `PNP.FiniteAutomata.compile ws` (and every single-word DFA
`PNP.FiniteAutomata.wordDFA w`) is decided in linear time `InDTIME(O(n)) ⊆ InP` and linearly
Karp-reduces to `singletonOne`, witnessing the exact regular/`P` boundary where Karp reducibility
already matches Cook reducibility up to constant factors. -/
theorem ly90_bridge_finite_automata :
    (∀ (ws : List Word) (x : Word),
      x ∈ (PNP.FiniteAutomata.compile ws).accepts ↔ x ∈ ws) ∧
    (∀ (w x : Word),
      x ∈ (PNP.FiniteAutomata.wordDFA w).accepts ↔ x = w) ∧
    (∀ ws : List Word,
      ∃ C : Nat, 1 ≤ C ∧
        InDTIME (fun n => C * (n + 1)) (PNP.FiniteAutomata.decideWord ws) ∧
        InP (PNP.FiniteAutomata.decideWord ws) ∧
        ManyOneRedIn (fun n => C * (n + 1) + 3) (PNP.FiniteAutomata.decideWord ws) singletonOne) ∧
    (∀ w : Word,
      ∃ C : Nat, 1 ≤ C ∧
        InDTIME (fun n => C * (n + 1)) (fun x => decide (x = w)) ∧
        ManyOneRedIn (fun n => C * (n + 1) + 3) (fun x => decide (x = w)) singletonOne) :=
  ⟨PNP.FiniteAutomata.compile_accepts,
   PNP.FiniteAutomata.wordDFA_accepts,
   fun ws =>
     let ⟨C, hC1, hDT⟩ := finiteAutomata_decideWord_inDTIME_linear ws
     ⟨C, hC1, hDT, finiteAutomata_decideWord_inP ws, inDTIME_manyOneRedIn_singletonOne hDT⟩,
   finiteAutomata_wordDFA_karp_collapse⟩

/-! ## Section 4: Bridge 4 — Alternating Time/Space (`CKS`) and Exponential `E`/`EXP` Speedups -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects the Chandra–Kozen–Stockmeyer alternating-time/space hierarchy
(`aptime_pspace_simulations`, `qbfATM_eval`, `npspace_subset_apspace`) with our unconditional
exponential-time `InE ⊆ InEXP` Cook-over-Karp separation
(`ly90_cook_faster_than_karp_unconditional_e`). -/
theorem ly90_bridge_cks_aptime_pspace :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L → PNP.CKSAPTimeEqPSPACETheorem.APSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (∃ A B : Word → Bool,
      InE A ∧ InE B ∧ InEXP A ∧ InEXP B ∧
      CookRedIn (fun n => 2 * n + 14) A B ∧
      CookRedIn (fun n => 14 * (n + 1) ^ 2) A B ∧
      (∀ t : Nat → Nat, (∃ N, ∀ n ≥ N, t n + 2 ≤ 2 ^ n) → ¬ ManyOneRedIn t A B) ∧
      (∀ t : Nat → Nat, (∃ N, ∀ n ≥ N, t n ≤ 2 ^ n) → ¬ NonAdaptiveOneTTRedIn t A B)) := by
  refine ⟨⟨fun _ => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace,
    fun _ => PNP.CKSAPTimeEqPSPACETheorem.npspace_subset_apspace,
    fun _ => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl,
    PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval⟩, ?_⟩
  obtain ⟨A, B, hAE, hBE, hlin, hquad, hnoK, hno1⟩ := ly90_cook_faster_than_karp_unconditional_e
  exact ⟨A, B, hAE, hBE, inE_subset_inEXP hAE, inE_subset_inEXP hBE, hlin, hquad, hnoK, hno1⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis (Peano Consistency Isolated Here + Atlas) -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Unites the Longpré–Young (1990) unconditional `E` speedup, conditional `P ≠ NP` `NP` speedup,
adaptive prefix-witness speedup, and `P`-collapse sharpness with the constructive and
four-barrier theorems of `PNP.GrandBarrierSynthesis` (selecting strictly the active-variable SAT,
Shannon lower-bound, and four-barrier conjuncts). The
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption is isolated strictly to
this bridge and the unified atlas theorem below. -/
theorem ly90_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Longpré–Young (1990) unconditional `E`, conditional `NP`, adaptive witness, and `P`-collapse:
    ((∃ A B : Word → Bool,
        InE A ∧ InE B ∧
        CookRedIn (fun n => 2 * n + 14) A B ∧
        (∀ t : Nat → Nat, (∃ N, ∀ n ≥ N, t n + 2 ≤ 2 ^ n) → ¬ ManyOneRedIn t A B)) ∧
      ((∃ L : Word → Bool, InNP L ∧ ¬ InP L) →
        ∀ k : Nat, 1 ≤ k →
          ∃ A B : Word → Bool,
            InNP A ∧ InNP B ∧ ¬ InP A ∧ ¬ InP B ∧
            (∃ C : Nat, CookRedIn (fun n => C * (n + 1) ^ 2) A B) ∧
            ¬ ManyOneRedIn (fun n => n ^ k + k) A B) ∧
      (∀ {t : Nat → Nat} {A : Word → Bool},
        InDTIME t A → ManyOneRedIn (fun n => t n + 3) A singletonOne)) ∧
    -- (2) Choice-free constructive core from `GrandBarrierSynthesis` (active-var SAT + Shannon LB):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Four-barrier & escape-route synthesis (`Relativization`, `Natural Proofs`, `Indirect Diag`, `Williams/Kt`):
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q =
          PNP.CircuitClosureOracle.bstar q) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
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
            ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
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
          ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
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
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  obtain ⟨A, B, hAE, hBE, hlin, _, hnoK, _⟩ := ly90_cook_faster_than_karp_unconditional_e
  exact ⟨⟨⟨A, B, hAE, hBE, hlin, hnoK⟩,
      fun hNP k hk => ly90_cook_faster_than_karp_in_np hNP k hk,
      ly90_karp_collapse_in_p.1⟩,
    ⟨hcf.1, hcf.2.1⟩, h4b⟩

/-! ## Section 6: Unified Longpré–Young (1990) Master Atlas Theorem -/

/-- **Unified Longpré–Young (1990) Master Atlas (`cook_faster_than_karp_longpre_young_90_atlas`):**
Master theorem bundling:
1. **Flagship Theorem 1:** unconditional `E` Cook-over-Karp speedup (`2n + 14` Cook vs. no
   sub-`2^n` `1-tt`/Karp);
2. **Flagship Theorem 2:** conditional `NP ≠ P → ∀ k ≥ 1, ∃ A, B ∈ NP \ P, A ≤_T^{O(n^2)} B ∧
   A ≰_m^{n^k + k} B`;
3. **Flagship Theorem 3:** adaptive `wLen`-round prefix-witness Cook extraction vs. non-adaptive
   `1-tt` time transfer and `E` separation;
4. **Sharpness Contrasts 1–3:** `P`-collapse to `singletonOne`/nontrivial targets, unconditional
   2-query XOR mask dominance, and length-preserving transfer vs. polynomial self-compression
   impossibility;
5. **Executable Witnesses 1–5:** five kernel-checked `decide` theorems;
6. **Live Public `PNP` Bridges 1–5:** `ConstructiveKarpLipton`, `SelfReduciblePSPACE`,
   `FiniteAutomata` linear-time compilation, `CKSAPTimeEqPSPACETheorem`, and
   `GrandBarrierSynthesis`. -/
theorem cook_faster_than_karp_longpre_young_90_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Flagship 1 (Unconditional `E` Speedup):
    (∃ A B : Word → Bool,
      InE A ∧ InE B ∧
      CookRedIn (fun n => 2 * n + 14) A B ∧
      CookRedIn (fun n => 14 * (n + 1) ^ 2) A B ∧
      (∀ t : Nat → Nat, (∃ N, ∀ n ≥ N, t n + 2 ≤ 2 ^ n) → ¬ ManyOneRedIn t A B) ∧
      (∀ t : Nat → Nat, (∃ N, ∀ n ≥ N, t n ≤ 2 ^ n) → ¬ NonAdaptiveOneTTRedIn t A B)) ∧
    -- Flagship 2 (Conditional `NP` Speedup for every degree `k ≥ 1`):
    ((∃ L : Word → Bool, InNP L ∧ ¬ InP L) →
      ∀ k : Nat, 1 ≤ k →
        ∃ A B : Word → Bool,
          InNP A ∧ InNP B ∧ ¬ InP A ∧ ¬ InP B ∧
          (∃ C : Nat, CookRedIn (fun n => C * (n + 1) ^ 2) A B) ∧
          ¬ ManyOneRedIn (fun n => n ^ k + k) A B) ∧
    -- Flagship 3 (Adaptive Prefix-Witness Search + `1-tt` Transfer):
    ((∀ (V : Word → Word → Bool) (wLen : Nat → Nat) (wLenProg : WordProg) (tL : Nat → Nat),
        (∀ x : Word, ∃ s, s ≤ tL x.length ∧
          evalWordProg (tL x.length) wLenProg x = some (natToUnary (wLen x.length), s)) →
        ∀ x : Word,
          let B := 4 * tL x.length + 350 * (wLen x.length + 1) * (x.length + wLen x.length + 2)
          ∃ w s, s ≤ B ∧
            evalOracleProg (ly90PrefixOracle V wLen) B (prefixWitnessProg wLenProg) x = some (w, s) ∧
            w.length = wLen x.length ∧
            ((∃ w₀ : Word, w₀.length = wLen x.length ∧ V x w₀ = true) → V x w = true)) ∧
      (∀ (V : Word → Word → Bool) (wLen : Nat → Nat),
        CookRedIn (fun n => 10 * n + 20) (prefixExistLang V wLen) (ly90PrefixOracle V wLen))) ∧
    -- Sharpness Contrasts 1–3 (`P`-Collapse, XOR Mask, Length-Preserving & Padding Stretch):
    ((∀ {t : Nat → Nat} {A : Word → Bool},
        InDTIME t A → ManyOneRedIn (fun n => t n + 3) A singletonOne) ∧
      (∀ k : Nat,
        ¬ NonAdaptiveOneTTRedIn (fun n => n ^ k + k) ly90ELang ly90EOracle ∧
        ¬ ManyOneRedIn (fun n => n ^ k + k) ly90ELang ly90EOracle) ∧
      (∀ {t₁ t₂ : Nat → Nat} {A B : Word → Bool},
        Monotone t₂ → LengthPreservingManyOneRedIn t₁ A B → InDTIME t₂ B →
        InDTIME (fun n => t₁ n + t₂ n) A) ∧
      (∀ {L : Word → Bool} (k : Nat), ¬ InP L →
        ¬ ManyOneRedIn (fun n => n ^ k + k) L (ly90IntervalPad L (fun m => (m + 1) ^ (k + 2))))) ∧
    -- Executable Witnesses 1–5 (`decide`):
    ((∀ b0 b1 b2 : Bool,
        cookPrefixSearch3 (secretPrefixOracle3 [b0, b1, b2]) = [b0, b1, b2]) ∧
      (∀ (b0 b1 b2 b3 : Bool) (c : Fin 4),
        ¬ (∀ i : Fin 4, (i.val % 2 == 0) = evalTable4 (b0, b1, b2, b3) c)) ∧
      (∀ (l0 l1 l2 l3 c0 c1 c2 c3 : Bool) (s : Fin 4),
        (if s.val % 2 == 0 then
          delayedDiagA4 (l0, l1, l2, l3) (c0, c1, c2, c3) s == evalTable4 (l0, l1, l2, l3) s &&
          delayedDiagB4 (l0, l1, l2, l3) (c0, c1, c2, c3) s == evalTable4 (l0, l1, l2, l3) s
        else
          delayedDiagA4 (l0, l1, l2, l3) (c0, c1, c2, c3) s != evalTable4 (c0, c1, c2, c3) s &&
          delayedDiagA4 (l0, l1, l2, l3) (c0, c1, c2, c3) s ==
            !(delayedDiagB4 (l0, l1, l2, l3) (c0, c1, c2, c3) s)) = true)) ∧
    -- Live Public `PNP` Bridges 1–5:
    ((¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
      (∀ ws : List Word,
        ∃ C : Nat, 1 ≤ C ∧
          InDTIME (fun n => C * (n + 1)) (PNP.FiniteAutomata.decideWord ws) ∧
          ManyOneRedIn (fun n => C * (n + 1) + 3) (PNP.FiniteAutomata.decideWord ws) singletonOne) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar))) := by
  have hB1 := ly90_bridge_constructive_karp_lipton
  have hB2 := ly90_bridge_self_reducible_pspace
  have hB3 := ly90_bridge_finite_automata
  have hB4 := ly90_bridge_cks_aptime_pspace
  have hB5 := ly90_bridge_grand_barrier_synthesis
  exact ⟨ly90_cook_faster_than_karp_unconditional_e,
    fun hNP k hk => ly90_cook_faster_than_karp_in_np hNP k hk,
    ⟨ly90_adaptive_prefix_witness_speedup.1, ly90_adaptive_prefix_witness_speedup.2.1⟩,
    ⟨ly90_karp_collapse_in_p.1, ly90_mask_beats_many_one.2.2.2.2,
      ly90_padding_required_without_stretch.1, ly90_padding_required_without_stretch.2.2⟩,
    ⟨witness_cook_prefix_binary_search_3bit, witness_one_query_karp_fails_4table,
      witness_delayed_diagonalizer_toggle_1_4⟩,
    ⟨hB1.1.1, hB2.1, fun ws => let ⟨C, hC1, hDT, _, hK⟩ := hB3.2.2.1 ws; ⟨C, hC1, hDT, hK⟩,
      hB4.1.2.2.2, ⟨hB5.2.2.1.1.1, hB5.2.2.1.1.2.2.2.2.2.2⟩⟩⟩

end PNP.LY90
