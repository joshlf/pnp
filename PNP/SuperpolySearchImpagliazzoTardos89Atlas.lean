/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IT89SharpnessAndWitnessTheorem
import PNP.TFNPUniversalQ4
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Impagliazzo–Tardos (1989) Unified Atlas and Five Public `PNP` Bridges

This module unites the complete formalization of Russell Impagliazzo and Gábor Tardos,
*"Decision versus search problems in super-polynomial time"*, *30th Annual Symposium on Foundations
of Computer Science (FOCS '89)*, pp. 222–227, 1989 (`doi:10.1109/sfcs.1989.63482`) across our
three core modules (`IT89BlockOracleAndDecisionTreeCore`,
`IT89SuperpolySearchDecisionSeparationCore`, `IT89SharpnessAndWitnessTheorem`) with five live
public `PNP` repository bridges:

1. **Bridge 1 (`PNP.TFNPUniversalQ4`):** Connects Impagliazzo–Tardos's stagewise-total `NP^{O*}`
   needle-search relation (whose domain decision lies in `P^{O*}` while super-polynomial search
   fails) with syntactic `TFNP` universal `Q4` (`switched_pa_verifier_clocked`,
   `switched_pa_search_total`, `switched_pa_tfnpExists`, `switched_pa_q4`, `switched_pa_uTFNP_psi`),
   keeping all unconditional `TFNP` provability facts free of `[Entailment.Consistent Peano]`.
2. **Bridge 2 (`PNP.SelfReduciblePSPACE`):** Contrasts prefix self-reducibility's `n`-query
   search overhead (`it89_self_reducible_search_poly_overhead`,
   `it89_prefix_decision_oracle_n_queries`) and Impagliazzo–Tardos's exponential search-vs-decision
   gap against `SelfReduciblePSPACE`'s `3`-call Bellman local self-reducibility
   (`passesQBFLocalTests_iff_correct`), strict restriction shrinkage (`encodeQBF_restrict_length_lt`),
   and unconditional uniform-oracle `TQBF^A` refutation (`no_uniform_qbf_collapsing_solver`).
3. **Bridge 3 (`PNP.FiniteAutomata`):** Proves constructively that every finite-list regular
   witness language compiled via `FiniteAutomata.compile words` / `FiniteAutomata.decideWord words`
   admits an explicit linear-time prefix-extension oracle (`finiteListPrefixOracle words n`) whose
   search recovers a valid length-`n` witness in exact `n` adaptive queries and `12 * n + 8` steps!
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects Impagliazzo–Tardos's `DTIME^{O*}` /
   `NTIME^{O*}` super-polynomial search lower bounds (`2 ^ (n / (c * log₂ n + 1))`,
   `2 ^ (c * √n)`, quasi-polynomial, and polynomial) with the Chandra–Kozen–Stockmeyer
   `APTIME = PSPACE` simulations (`aptime_pspace_simulations`) and `Σ_k ⊆ APTIME ⊆ PSPACE`
   quantifier-block stack-depth bounds (`sigma_in_dspace`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites Impagliazzo–Tardos's `T + q * w ≥ 2 ^ n`
   query-adversary lower bound and super-polynomial `2 ^ (n / (c * log₂ n + 1))` search-vs-decision
   oracle separation with the choice-free constructive separations (projecting strictly `.1` and
   `.2.1` of `unconditional_constructive_separations_choice_free`) and the four-barrier synthesis
   (`four_barrier_and_escape_route_synthesis`). The arithmetic consistency assumption
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to Bridge 5
   and the unified atlas theorem.
-/

set_option autoImplicit false

namespace PNP.SuperpolySearchImpagliazzoTardos89Atlas

open PNP.IT89
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — Syntactic `TFNP` Total Search Problems (`PNP.TFNPUniversalQ4`) -/

/-- **Bridge 1 (`PNP.TFNPUniversalQ4`):**
Connects Impagliazzo–Tardos's stagewise-total `NP^{O*}` needle-search relation (whose decision
language lies in `P^{O*}` while super-polynomial search fails) with `TFNPUniversalQ4`'s
unconditional `Peano`-provable totality and universal `TFNP_Q4` for the switched `PPP^O` search
problem (zero `[Entailment.Consistent Peano]` assumption needed here). -/
theorem it89_bridge_tfnp_universal_q4 :
    -- (1) IT89 stagewise-total `NP^{O*}` search relation with `P^{O*}` decision & super-poly search LB:
    (∃ (O : Oracle) (R : Word → Word → Prop) (L : Lang),
      (∀ e : Nat, ∃ w : Word, w.length = stageLen e ∧ R (unary (stageLen e)) w) ∧
      NPRelationRel O R ∧
      DecidesRelationDomain R L ∧
      InPRel O L ∧
      (∀ c : Nat, 1 ≤ c →
        ¬SearchProblemRel O (fun n => 2 ^ (n / (c * Nat.log 2 n + 1))) R) ∧
      (∀ T : Nat → Nat, PolyBound T → ¬SearchProblemRel O T R)) ∧
    -- (2) `TFNPUniversalQ4` unconditional `Peano` totality & universal `TFNP_Q4` for switched `PPP^O`:
    ((FFL.FirstOrder.Arithmetic.Peano ⊢
        PNP.TFNPUniversalQ4.tfnpVerifierClocked
          PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊢
        PNP.TFNPUniversalQ4.tfnpSearchTotal
          PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊢
        PNP.TFNPUniversalQ4.tfnpExists
          PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1) ∧
      PNP.TFNPUniversalQ4.TFNP_Q4
        PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊢
        (PNP.TFNPUniversalQ4.tfnpPsi
          PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1)/[
            (↑(PNP.TFNPUniversalQ4.uTFNPCode PNP.TFNPUniversalQ4.vCodePPP) :
              FFL.FirstOrder.ClosedTerm ℒₒᵣ)])) := by
  rcases it89_superpoly_oracle_decision_fast_search_hard with
    ⟨O, R, L, hTot, hNP, hDom, _, hP, hSubExp, _, _, hNoPoly⟩
  exact ⟨⟨O, R, L, hTot, hNP, hDom, hP, hSubExp, hNoPoly⟩,
    PNP.TFNPUniversalQ4.switched_pa_verifier_clocked,
    PNP.TFNPUniversalQ4.switched_pa_search_total,
    PNP.TFNPUniversalQ4.switched_pa_tfnpExists,
    PNP.TFNPUniversalQ4.switched_pa_q4,
    PNP.TFNPUniversalQ4.switched_pa_uTFNP_psi⟩

/-! ## Section 2: Bridge 2 — Self-Reducibility & `TQBF^A` Oracle Refutation (`SelfReduciblePSPACE`) -/

/-- **Bridge 2 (`PNP.SelfReduciblePSPACE`):**
Contrasts Impagliazzo–Tardos's exponential search-vs-decision gap (`2 ^ n ≤ T + q * w` against
non-prefix width-`w` `NP` queries) with prefix self-reducibility (`n`-query search overhead via
`it89_self_reducible_search_poly_overhead`), and links both to `SelfReduciblePSPACE`'s `3`-call
Bellman `QBF` self-reducibility (`passesQBFLocalTests_iff_correct`), strict bit-length restriction
shrinkage (`encodeQBF_restrict_length_lt`), and unconditional uniform-oracle `TQBF^A` refutation
(`no_uniform_qbf_collapsing_solver`). -/
theorem it89_bridge_self_reducible_pspace :
    -- (1) IT89 exponential `2 ^ n ≤ T + q * w` lower bound without prefix queries:
    (∀ (n w : Nat) (t : HybridSearchTree (2 ^ n) w (Option (Fin (2 ^ n)))),
      t.emptyConsistent →
      t.eval (emptyOracle (2 ^ n)) = none →
      (∀ wStar : Fin (2 ^ n), t.eval (needleOracle wStar) = some wStar) →
      2 ^ n ≤ t.directDepth + t.npDepth * w) ∧
    -- (2) IT89 prefix self-reducibility collapses search to exact `n` adaptive queries:
    (∀ (n T_dec : Nat) (R : Word → Prop) (D : Oracle),
      IsPrefixOracle n R D →
      (∃ w : Word, w.length = n ∧ R w) →
      let t := prefixSearchTree [] n
      t.depth = n ∧ (t.trace D).length * T_dec ≤ n * T_dec ∧ R (t.eval D)) ∧
    -- (3) `SelfReduciblePSPACE` 3-call Bellman `QBF` local self-reducibility equivalence:
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    -- (4) Strict encoding shrinkage under single-variable restriction:
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    -- (5) Unconditional uniform-oracle `TQBF^A` refutation across `QBFCollapsingOracle`:
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨it89_search_vs_np_decision_query_lb, ?_,
    PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  intro n T_dec R D hD hEx
  have h := it89_self_reducible_search_poly_overhead n T_dec R D hD hEx
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩

/-! ## Section 3: Bridge 3 — Regular Witness Languages & Linear-Time Prefix Search (`FiniteAutomata`) -/

/-- Exact prefix-extension oracle for the compiled finite-list regular language
`FiniteAutomata.decideWord words` at target witness length `n`: checks whether some word `w ∈ words`
of length `n` begins with prefix `u`. -/
def finiteListPrefixOracle (words : List Word) (n : Nat) (u : Word) : Bool :=
  words.any fun w => decide (w.length = n ∧ u <+: w)

/-- `finiteListPrefixOracle words n` is an exact `IsPrefixOracle n` for the compiled DFA decider
`fun w => FiniteAutomata.decideWord words w = true`. -/
theorem finiteListPrefixOracle_isPrefixOracle (words : List Word) (n : Nat) :
    IsPrefixOracle n (fun w => PNP.FiniteAutomata.decideWord words w = true)
      (finiteListPrefixOracle words n) := by
  intro u _
  simp only [finiteListPrefixOracle, List.any_eq_true, decide_eq_true_eq,
    PNP.FiniteAutomata.decideWord_iff]
  constructor
  · rintro ⟨w, hmem, hwlen, ⟨v, hv⟩⟩
    refine ⟨v, ?_, ?_⟩
    · have := congrArg List.length hv
      simp only [List.length_append] at this
      omega
    · simpa [hv] using hmem
  · rintro ⟨v, hvlen, hmem⟩
    refine ⟨u ++ v, hmem, ?_, ⟨v, rfl⟩⟩
    simpa [List.length_append] using hvlen

/-- **Bridge 3 (`PNP.FiniteAutomata`):**
Every finite word list `words : List Word` compiles to a regular DFA (`FiniteAutomata.compile words`,
decider `FiniteAutomata.decideWord words`) whose length-`n` witness search problem admits an
explicit prefix oracle (`finiteListPrefixOracle words n`) recovering a valid length-`n` accepted
word in exact `n` adaptive queries and `12 * n + 8` clocked `OracleProg` steps! -/
theorem it89_bridge_finite_automata (words : List Word) (n : Nat) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    (∀ x : Word, PNP.FiniteAutomata.decideWord words x = true ↔ x ∈ words) ∧
    IsPrefixOracle n (fun w => PNP.FiniteAutomata.decideWord words w = true)
      (finiteListPrefixOracle words n) ∧
    ((∃ w ∈ words, w.length = n) →
      let D := finiteListPrefixOracle words n
      let r := runProg D (12 * n + 8) prefixSearchProg (unary n)
      r.halted = true ∧
      r.queries.length = n ∧
      r.output.length = n ∧
      PNP.FiniteAutomata.decideWord words r.output = true ∧
      r.output ∈ words) := by
  refine ⟨PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.decideWord_iff words,
    finiteListPrefixOracle_isPrefixOracle words n, ?_⟩
  rintro ⟨w, hwmem, hwlen⟩
  have hEx : ∃ w' : Word, w'.length = n ∧ PNP.FiniteAutomata.decideWord words w' = true :=
    ⟨w, hwlen, (PNP.FiniteAutomata.decideWord_iff words w).mpr hwmem⟩
  have h := it89_self_reducible_search_poly_overhead n 1
    (fun w' => PNP.FiniteAutomata.decideWord words w' = true)
    (finiteListPrefixOracle words n)
    (finiteListPrefixOracle_isPrefixOracle words n) hEx
  have hmem : (runProg (finiteListPrefixOracle words n) (12 * n + 8)
      prefixSearchProg (unary n)).output ∈ words :=
    (PNP.FiniteAutomata.decideWord_iff words _).mp h.2.2.2.2.2.2.2.2
  have hlen : (runProg (finiteListPrefixOracle words n) (12 * n + 8)
      prefixSearchProg (unary n)).output.length = n := by
    rw [h.2.2.2.2.2.2.1]
    exact h.2.2.2.1
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, hlen, h.2.2.2.2.2.2.2.2, hmem⟩

/-! ## Section 4: Bridge 4 — `DTIME`/`NTIME` Ceilings & `APTIME = PSPACE` (`CKSAPTimeEqPSPACETheorem`) -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects Impagliazzo–Tardos's relativized `DTIME^{O*}`/`NTIME^{O*}` super-polynomial search
hardness (`2 ^ (n / (c * log₂ n + 1))`, `2 ^ (c * √n)`, quasi-polynomial) with the
Chandra–Kozen–Stockmeyer (1981) `APTIME = PSPACE` two-way simulations (`aptime_pspace_simulations`)
and `Σ_k ⊆ APTIME ⊆ PSPACE` quantifier-block path-replay space ceiling (`sigma_in_dspace`). -/
theorem it89_bridge_cks_aptime_pspace :
    -- (1) IT89 relativized `DTIME^{O*}` ⊆ `NTIME^{O*}` inclusion & super-polynomial search separation:
    ((∀ (O : Oracle) (L : Lang), InPRel O L → InNPRel O L) ∧
      (∃ (O : Oracle) (R : Word → Word → Prop) (L : Lang),
        NPRelationRel O R ∧ DecidesRelationDomain R L ∧
        InDTIMERel O (fun n => 6 * n + 147) L ∧ InPRel O L ∧
        (∀ c : Nat, 1 ≤ c →
          ¬SearchProblemRel O (fun n => 2 ^ (n / (c * Nat.log 2 n + 1))) R) ∧
        (∀ T : Nat → Nat, QuasiPolyBound T → ¬SearchProblemRel O T R))) ∧
    -- (2) CKS `APTIME ⊆ PSPACE`, `PSPACE ⊆ NPSPACE`, and `APTIME` complement closure:
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init
                (x.length ^ k + k) [] = L x ∧
            ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
                (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    -- (3) CKS `Σ_k ⊆ APTIME ⊆ PSPACE` quantifier-block stack-depth ceiling:
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) := by
  rcases it89_superpoly_oracle_decision_fast_search_hard with
    ⟨O, R, L, _, hNP, hDom, hDT, hP, hSubExp, _, hNoQ, _⟩
  exact ⟨⟨fun _ _ => inPRel_subset_inNPRel, ⟨O, R, L, hNP, hDom, hDT, hP, hSubExp, hNoQ⟩⟩,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
    fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis (Isolated `Peano` Consistency) -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Unites Impagliazzo–Tardos (1989)'s `T + q * w ≥ 2 ^ n` query-adversary lower bound and
super-polynomial `2 ^ (n / (c * log₂ n + 1))` search-vs-decision oracle separation with the
choice-free constructive separations (projecting strictly `.1` and `.2.1` of
`unconditional_constructive_separations_choice_free`) and the four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`). The arithmetic consistency premise
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this bridge
and the unified atlas theorem below. -/
theorem it89_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) IT89 `2 ^ n ≤ T + q * w` lower bound & super-polynomial search-vs-decision oracle separation:
    ((∀ (n w : Nat) (t : HybridSearchTree (2 ^ n) w (Option (Fin (2 ^ n)))),
        t.emptyConsistent →
        t.eval (emptyOracle (2 ^ n)) = none →
        (∀ wStar : Fin (2 ^ n), t.eval (needleOracle wStar) = some wStar) →
        2 ^ n ≤ t.directDepth + t.npDepth * w) ∧
      (∃ (O : Oracle) (R : Word → Word → Prop) (L : Lang),
        NPRelationRel O R ∧ DecidesRelationDomain R L ∧ InPRel O L ∧
        (∀ c : Nat, 1 ≤ c →
          ¬SearchProblemRel O (fun n => 2 ^ (n / (c * Nat.log 2 n + 1))) R))) ∧
    -- (2) Choice-free constructive separations (`.1` and `.2.1` of `GrandBarrierSynthesis`):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Four-barrier & escape-route synthesis (`Relativization`, `Natural Proofs`,
    --     `Indirect Diagonalization`, `Williams Frontier & Meta-Complexity`):
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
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
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  rcases it89_superpoly_oracle_decision_fast_search_hard with
    ⟨O, R, L, _, hNP, hDom, _, hP, hSubExp, _, _, _⟩
  exact ⟨⟨it89_search_vs_np_decision_query_lb, ⟨O, R, L, hNP, hDom, hP, hSubExp⟩⟩,
    ⟨hcore.1, hcore.2.1⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

/-! ## Section 6: Unified Impagliazzo–Tardos (1989) Grand Atlas Theorem -/

/-- **Unified Impagliazzo–Tardos (1989) Super-Polynomial Search-vs-Decision Atlas
(`superpoly_search_impagliazzo_tardos89_atlas`):**
Master theorem assembling all pillars of Russell Impagliazzo and Gábor Tardos, *"Decision versus
search problems in super-polynomial time"* (*30th IEEE FOCS '89*, pp. 222–227, 1989,
`doi:10.1109/sfcs.1989.63482`), together with its sharpness contrasts, kernel-checked (`decide`)
finite witnesses, and all five live public `PNP` repository bridges:
1. Decision-tree leaf/support bounds and the combinatorial single-needle hiding lemma
   (`it89_decision_tree_support_bound`, `it89_single_needle_hiding_lemma`,
   `it89_block_search_query_lower_bound`);
2. Flagship Theorem 1 (`2 ^ n ≤ T + q * w` and `q ≥ 2 ^ (n - 1) / (n + 1) ^ c` for `T < 2 ^ (n - 1)`)
   and Flagship Theorem 2 (super-polynomial limit oracle `O*` with `P^{O*}` decision and no
   `2 ^ (n / (c * log₂ n + 1))` / `2 ^ (c * √n)` / quasi-polynomial / polynomial search solver),
   contrasted with prefix self-reducibility (`n` adaptive queries);
3. Sharpness contrasts (`T = 2 ^ n` exhaustive tightness, `n`-query prefix-oracle collapse, and
   width-`w` unstructured `NP`-query information ceiling & block-cover upper bound);
4. Five executable `decide`-checked finite witnesses on `N = 8` (`{0, 1}³`);
5. All five live public `PNP` bridges (`TFNPUniversalQ4`, `SelfReduciblePSPACE`, `FiniteAutomata`,
   `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem superpoly_search_impagliazzo_tardos89_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Decision-tree support bound & single-needle combinatorial hiding lemma:
    ((∀ {α β : Type} [DecidableEq α] (O : α → Bool) (t : OracleQueryTree α β),
        t.leaves ≤ 2 ^ t.depth ∧ (t.support O).card ≤ t.depth) ∧
      (∀ {N w : Nat} {β : Type} (t : HybridSearchTree N w β),
        let res := runAdversary t ∅
        res.2.card ≤ t.directDepth + t.npDepth * w ∧
        N - (t.directDepth + t.npDepth * w) ≤ (Finset.univ \ res.2).card ∧
        (∀ wStar ∈ Finset.univ \ res.2, t.eval (needleOracle wStar) = res.1))) ∧
    -- (2) Flagship Theorems 1 & 2 + prefix self-reducibility contrast:
    ((∀ (n w : Nat) (t : HybridSearchTree (2 ^ n) w (Option (Fin (2 ^ n)))),
        t.emptyConsistent →
        t.eval (emptyOracle (2 ^ n)) = none →
        (∀ wStar : Fin (2 ^ n), t.eval (needleOracle wStar) = some wStar) →
        2 ^ n ≤ t.directDepth + t.npDepth * w) ∧
      (∃ (O : Oracle) (R : Word → Word → Prop) (L : Lang),
        (∀ e : Nat, ∃ w : Word, w.length = stageLen e ∧ R (unary (stageLen e)) w) ∧
        NPRelationRel O R ∧ DecidesRelationDomain R L ∧
        InDTIMERel O (fun n => 6 * n + 147) L ∧ InPRel O L ∧
        (∀ c : Nat, 1 ≤ c →
          ¬SearchProblemRel O (fun n => 2 ^ (n / (c * Nat.log 2 n + 1))) R) ∧
        (∀ c : Nat, ¬SearchProblemRel O (fun n => 2 ^ (c * Nat.sqrt n)) R) ∧
        (∀ T : Nat → Nat, QuasiPolyBound T → ¬SearchProblemRel O T R) ∧
        (∀ T : Nat → Nat, PolyBound T → ¬SearchProblemRel O T R)) ∧
      (∀ (n T_dec : Nat) (R : Word → Prop) (D : Oracle),
        IsPrefixOracle n R D → (∃ w : Word, w.length = n ∧ R w) →
        let t := prefixSearchTree [] n
        t.depth = n ∧ (t.trace D).length * T_dec ≤ n * T_dec ∧ R (t.eval D))) ∧
    -- (3) Sharpness contrasts (`T = 2 ^ n` tight, `n`-query prefix collapse, width-`w` ceiling):
    ((∀ n w : Nat,
        let t := exhaustiveHybridTree (2 ^ n) w
        t.directDepth = 2 ^ n ∧ t.npDepth = 0 ∧ t.emptyConsistent ∧
        t.eval (emptyOracle (2 ^ n)) = none ∧
        (∀ wStar : Fin (2 ^ n), t.eval (needleOracle wStar) = some wStar)) ∧
      (∀ (n : Nat) (O : Oracle) (wStar : Fin (2 ^ n)),
        (∀ w : Word, w.length = n → O w = decide (w = finToWord n wStar)) →
        let D := needlePrefixOracle n O
        (prefixSearchTree [] n).depth = n ∧
        ((prefixSearchTree [] n).trace D).length = n ∧
        (prefixSearchTree [] n).eval D = finToWord n wStar) ∧
      (∀ (N w : Nat), 1 ≤ w →
        let q := (N + w - 1) / w
        N ≤ q * w ∧
        (∀ wStar : Fin N, ∃ j < q, (blockRangeQuery N w (j * w)).pred (needleOracle wStar) = true))) ∧
    -- (4) Five executable `decide`-checked finite witnesses on `N = 8` (`{0, 1}³`):
    ((∀ q₁ q₂ q₃ : Fin 8,
        5 ≤ ((List.finRange 8).filter fun w : Fin 8 =>
          decide (w ≠ q₁ ∧ w ≠ q₂ ∧ w ≠ q₃)).length) ∧
      (∀ (d₁ d₂ : Fin 8) (j₁ j₂ : Fin 4),
        2 ≤ ((List.finRange 8).filter fun w : Fin 8 =>
          decide (w ≠ d₁ ∧ w ≠ d₂ ∧
            (blockRangeQuery 8 2 (2 * j₁.val)).pred (needleOracle w) = false ∧
            (blockRangeQuery 8 2 (2 * j₂.val)).pred (needleOracle w) = false)).length) ∧
      (∀ wStar : Fin 8,
        let O : Oracle := fun w => decide (w = finToWord 3 wStar)
        let D : Oracle := needlePrefixOracle 3 O
        (prefixSearchTree [] 3).depth = 3 ∧
        ((prefixSearchTree [] 3).trace D).length = 3 ∧
        (prefixSearchTree [] 3).eval D = finToWord 3 wStar) ∧
      (let t := exhaustiveHybridTree 8 0;
        t.directDepth = 8 ∧ t.npDepth = 0 ∧ t.eval (emptyOracle 8) = none ∧
        (∀ wStar : Fin 8, t.eval (needleOracle wStar) = some wStar)) ∧
      ((∀ j : Fin 4, (blockRangeQuery 8 2 (2 * j.val)).pred (emptyOracle 8) = false) ∧
        (∀ wStar : Fin 8,
          (List.finRange 4).any (fun j : Fin 4 =>
            (blockRangeQuery 8 2 (2 * j.val)).pred (needleOracle wStar)) = true))) ∧
    -- (5) Five live public `PNP` bridges (`TFNPUniversalQ4`, `SelfReduciblePSPACE`,
    --     `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, `GrandBarrierSynthesis`):
    ((PNP.TFNPUniversalQ4.TFNP_Q4
        PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊢
        PNP.TFNPUniversalQ4.tfnpSearchTotal
          PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1)) ∧
      (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
      (∀ (words : List Word) (n : Nat),
        Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
        IsPrefixOracle n (fun w => PNP.FiniteAutomata.decideWord words w = true)
          (finiteListPrefixOracle words n)) ∧
      (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
          PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
        ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) := by
  have hb1 := it89_bridge_tfnp_universal_q4
  have hb2 := it89_bridge_self_reducible_pspace
  have hb4 := it89_bridge_cks_aptime_pspace
  have hb5 := it89_bridge_grand_barrier_synthesis
  refine ⟨⟨fun O t => it89_decision_tree_support_bound O t,
      fun t => it89_single_needle_hiding_lemma t⟩,
    ⟨it89_search_vs_np_decision_query_lb,
      it89_superpoly_oracle_decision_fast_search_hard,
      hb2.2.1⟩,
    ⟨it89_exhaustive_search_tight,
      fun n O wStar hU =>
        let h := it89_prefix_decision_oracle_n_queries n O wStar hU
        ⟨h.1, h.2.1, h.2.2.1⟩,
      fun N w hw =>
        let h := it89_width_w_block_cover_upper_bound N w hw
        ⟨h.1, h.2.2⟩⟩,
    ⟨witness_n8_three_direct_queries_defeated,
      witness_n8_hybrid_t2_q2_w2_defeated.1,
      witness_n8_prefix_search_exact_3_queries,
      witness_n8_exhaustive_search_exact_8_queries,
      ⟨witness_n8_width2_four_block_queries_tight.1,
        witness_n8_width2_four_block_queries_tight.2.1⟩⟩,
    ⟨⟨hb1.2.2.2.2.1, hb1.2.2.1⟩,
      hb2.2.2.2.2,
      fun words n =>
        let hf := it89_bridge_finite_automata words n
        ⟨hf.1, hf.2.2.1⟩,
      fun m V k ex => (hb4.2.2 m V k ex).1,
      hb5.2.1⟩⟩

end PNP.SuperpolySearchImpagliazzoTardos89Atlas
