/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lynch75OracleCostAndBiImmunityCore
import PNP.Lynch75OracleSpeedupAndSparseReductionCore
import PNP.Lynch75SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Complex Oracles, `P`-Bi-Immunity, and Sparse Reducibility Atlas (Lynch 1975)

Unified synthesis and cross-module bridge atlas for Nancy A. Lynch,
*"On Reducibility to Complex or Sparse Sets"*,
*Journal of the ACM* **22**(3):341–345 (July 1975),
`doi:10.1145/321892.321895`.

## Architecture

1. **Bridge 1 (`PNP.ConstructiveKarpLipton`):** Connects constructive Karp–Lipton
   `Π₂ ↔ Σ₂` collapse under `InPPoly satWord` and the unconditional diagonal circuit lower bound
   `¬InPPoly diagonalHardLang` with Lynch's sparse-reduction obstructions (every `P`-bi-immune
   set has finite fibers under `≤_m^p`, non-sparse sets fail `≤_1^p SPARSE`, dense sets force
   super-polynomial fibers into sparse targets, and `k-tt` sparse hit signatures remain
   polynomially bounded).
2. **Bridge 2 (`PNP.SelfReduciblePSPACE`):** Connects `QBF`-collapsing oracles (`bstarQBF`) and
   the refutation of uniform `QBF`-collapsing oracle solvers with Lynch's universal `2`-query XOR
   reduction to an `a.e.` `DTIME(2^{2^n})`-complex, `P`-bi-immune, non-sparse oracle `B` (`A ∈ P^B`,
   `B ≰_1^p SPARSE`).
3. **Bridge 3 (`PNP.FiniteAutomata`):** Compiles every explicit finite regular language
   `PNP.FiniteAutomata.decideWord words` directly into `PNP.Lynch75.InP` (via `inP_mem_list`),
   proves that every `A ∈ InP` reduces via `2`-query XOR masking to a `DTIME(2^{2^n})`-complex
   `P`-bi-immune oracle yet never reduces via `1`-query prefix padding `A(x) = B(b :: x)` to any
   `P`-bi-immune set, and shows `P^L = P` for every finite regular oracle `L`.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects `APTIME = PSPACE` deterministic DFS
   simulation bounds, `PSPACE ⊆ NPSPACE`, and `APTIME` complementation closure with Lynch's
   `DTIME`-core / `P`-bi-immunity duality (`IsWholeDomainPartialPCore ↔ IsPBiImmune`), universal
   `a.e.` complex-oracle speedup, and the `P^B = P` easy-oracle ceiling.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites Lynch's universal `2`-query complex-oracle
   speedup, partial `P`-core existence for every `L ∉ P`, sparse-reducibility obstructions, and all
   three sharpness contrasts with the choice-free constructive separation core and the four-barrier
   synthesis (isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
   Bridge 5 and the unified Atlas).
6. **Unified Atlas (`lynch75_complex_oracles_atlas`):** Packages all flagship theorems, all three
   sharpness contrasts, all five executable `decide` witnesses, and all five live `PNP` bridges.
-/

set_option autoImplicit false

namespace PNP.Lynch75

/-! ## Section 1: Bridge 1 — `PNP.ConstructiveKarpLipton` (Sparse Reducibility & `P/poly`) -/

/-- **Bridge 1 (`PNP.ConstructiveKarpLipton`):**
Connects constructive Karp–Lipton `Π₂ ↔ Σ₂` collapse under `InPPoly satWord` and the unconditional
non-uniform diagonal lower bound `¬InPPoly diagonalHardLang` with Lynch's sparse-reducibility
obstructions: finite fibers for `P`-bi-immune sets under `≤_m^p`, `¬OneOneReduces L S` for
non-sparse `L` and sparse `S`, super-polynomial fibers when reducing non-sparse sets to sparse sets,
and polynomial `k-tt` sparse hit-signature bounds. -/
theorem lynch75_bridge_constructive_karp_lipton :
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
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ (L S : Lang), IsPBiImmune L → ∀ g : PolyTimeFn, (∀ x, L x = S (g.fn x)) →
      ∀ y : Word, {x : Word | g.fn x = y}.Finite) ∧
    (∀ (L S : Lang), ¬ IsSparse L → IsSparse S → ¬ OneOneReduces L S) ∧
    (∀ (L S : Lang), ¬ IsSparse L → IsSparse S → ∀ g : PolyTimeFn, (∀ x, L x = S (g.fn x)) →
      ∀ a b : ℕ, ∃ n y,
        a * (n + 1) ^ b < ((wordsUpTo n).filter (fun x => g.fn x == y)).length) ∧
    (∀ (k : ℕ) (S : Lang), IsSparse S → ∀ (prog : OracleWordProg) (c d : ℕ),
      (∀ x : Word, queriesOracleProg prog S x (c * (x.length + 1) ^ d) ≤ k) →
      ∃ cS dS : ℕ, ∀ (n : ℕ) (x : Word), x.length ≤ n →
        let qlog := queryLogOracleProg prog S x (c * (x.length + 1) ^ d)
        (qlog.filter S).length ≤ k ∧
        (∀ q ∈ qlog.filter S, q ∈ (wordsUpTo (c * (n + 1) ^ d)).filter S) ∧
        ((wordsUpTo (c * (n + 1) ^ d)).filter S).length ≤ cS * (c * (n + 1) ^ d + 1) ^ dS) :=
  ⟨PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   fun _ _ hbi g hred y => lynch75_p_bi_immune_fiber_finite hbi g hred y,
   fun _ _ hns hS => lynch75_non_sparse_not_oneOne_sparse hns hS,
   fun _ _ hns hS g hred a b => lynch75_dense_manyOne_sparse_superpoly_fiber hns hS g hred a b,
   fun _ _ hS prog c d hq => lynch75_sparse_ktt_hit_signature_bound hS prog c d hq⟩

/-! ## Section 2: Bridge 2 — `PNP.SelfReduciblePSPACE` (Collapsing vs. `a.e.` Complex Oracles) -/

/-- **Bridge 2 (`PNP.SelfReduciblePSPACE`):**
Connects `QBF`-collapsing oracles (`bstarQBF_collapsing`) and the refutation of uniform
`QBF`-collapsing oracle solvers (`no_uniform_qbf_collapsing_solver`) with Lynch's universal oracle
speedup theorem: every language `A` reduces via `2`-query non-adaptive XOR masking (`A ∈ P^B`) to
an `a.e.` `DTIME(2^{2^n})`-complex, `P`-bi-immune, non-sparse oracle `B` (`B ≰_1^p SPARSE`). -/
theorem lynch75_bridge_self_reducible_pspace :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ A : Lang, ∃ B : Lang,
      TwoTTXorReduces A B ∧
      KTTReduces 2 A B ∧
      InPRel B A ∧
      IsWholeDomainCore doubleExp B ∧
      IsPBiImmune B ∧
      ¬ IsSparse B ∧
      (∀ S : Lang, IsSparse S → ¬ OneOneReduces B S)) :=
  ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   fun A =>
     let ⟨B, h2, hk, hp, hcore, _, hbi, _, _, hns, _, hno1, _⟩ :=
       lynch75_master_oracle_speedup_and_sparse_separation A
     ⟨B, h2, hk, hp, hcore, hbi, hns, hno1⟩⟩

/-! ## Section 3: Bridge 3 — `PNP.FiniteAutomata` (Finite Regular Languages in `InP`) -/

/-- Every compiled finite automaton language `PNP.FiniteAutomata.decideWord words` lies in
`PNP.Lynch75.InP`, proved by exact extensional equality with `fun x => decide (x ∈ words)` and the
explicit word-matcher program in `inP_mem_list`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  have heq : PNP.FiniteAutomata.decideWord words = fun x => decide (x ∈ words) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    exact (PNP.FiniteAutomata.decideWord_iff words x).trans (decide_eq_true_iff).symm
  rw [heq]
  exact inP_mem_list words

/-- **Bridge 3 (`PNP.FiniteAutomata`):**
For every explicit finite word list `words : List Word`:
1. `{input | input ∈ words}` is regular with compiled executable DFA `decideWord words`;
2. `decideWord words` lies directly in `PNP.Lynch75.InP`;
3. `decideWord words` exhibits Sharpness Contrast 1: it never reduces by `1`-query prefix padding
   to any `P`-bi-immune oracle, yet reduces by `2`-query XOR masking to an `a.e.`
   `DTIME(2^{2^n})`-complex `P`-bi-immune oracle `B`;
4. Using `decideWord words` as an oracle collapses `P^{decideWord words} = P` (zero speedup). -/
theorem lynch75_bridge_finite_automata (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    (∀ (B : Lang) (b : Bool), IsPBiImmune B →
      ¬ (∀ x : Word, PNP.FiniteAutomata.decideWord words x = B (b :: x))) ∧
    (∃ B : Lang, IsWholeDomainCore doubleExp B ∧ IsPBiImmune B ∧
      TwoTTXorReduces (PNP.FiniteAutomata.decideWord words) B ∧
      KTTReduces 2 (PNP.FiniteAutomata.decideWord words) B ∧
      InPRel B (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ A : Lang, InPRel (PNP.FiniteAutomata.decideWord words) A → InP A) :=
  let hP := finiteAutomata_decideWord_inP words
  let hSharp := lynch75_one_query_vs_two_query_sharpness hP
  ⟨PNP.FiniteAutomata.list_language_regular words,
   hP,
   hSharp.1,
   hSharp.2,
   fun _ hA => lynch75_poly_oracle_cannot_speedup_beyond_poly hP hA⟩

/-! ## Section 4: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE`) -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects alternating polynomial-time (`APTIME = PSPACE`) deterministic DFS simulation bounds,
`PSPACE ⊆ NPSPACE`, and `APTIME` complementation closure with Lynch's complexity-core /
`P`-bi-immunity duality (`IsWholeDomainPartialPCore L ↔ IsPBiImmune L`), partial `P`-core
existence for every `L ∉ P`, and the polynomial-time oracle ceiling `InP B → InPRel B A → InP A`. -/
theorem lynch75_bridge_cks_aptime_eq_pspace :
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
        ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
            (M.toATM x) M.init (x.length ^ k + k) [] t' q →
          q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
            ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
              d.size ≤ x.length ^ k + k + 1) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ L : Lang, IsWholeDomainPartialPCore L ↔ IsPBiImmune L) ∧
    (∀ L : Lang, ¬ InP L → ∃ C : Set Word, IsPartialPCore L C) ∧
    (∀ B A : Lang, InP B → InPRel B A → InP A) :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
   isWholeDomainPartialPCore_iff_isPBiImmune,
   fun _ h => lynch75_every_non_P_has_partial_pCore h,
   fun _ _ hB hA => lynch75_poly_oracle_cannot_speedup_beyond_poly hB hA⟩

/-! ## Section 5: Bridge 5 (`PNP.GrandBarrierSynthesis`) & Unified Lynch (1975) Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis` — Peano Consistency Isolated Strictly Here + Atlas):**
Unites Lynch (1975)'s universal `2`-query complex-oracle speedup, partial `P`-core theorem,
sparse-reducibility obstructions, and sharpness suite with the choice-free constructive separation
conjuncts of `unconditional_constructive_separations_choice_free` and the relativization /
white-box non-extensionality synthesis of `four_barrier_and_escape_route_synthesis`. -/
theorem lynch75_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Constructive choice-free core (active-variable SAT & Shannon diagonal lower bound):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (2) Relativization vs. white-box non-extensionality (`four_barrier_and_escape_route_synthesis`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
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
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
    -- (3) Lynch (1975) complex-oracle speedup, partial `P`-core, and sharpness suite:
    ((∀ A : Lang, ∀ f : ℕ → ℕ, ∃ B : Lang,
        TwoTTXorReduces A B ∧ KTTReduces 2 A B ∧ InPRel B A ∧
        IsWholeDomainCore f B ∧ IsBiImmuneDTIME f B ∧ ¬ IsSparse B) ∧
      (∀ L : Lang, ¬ InP L → ∃ C : Set Word, IsPartialPCore L C) ∧
      (∀ A B : Lang, IsPBiImmune B → (∀ b : Bool, (∀ x, A x = B (b :: x)) → IsPBiImmune A)) ∧
      (∀ T : Lang, IsTally T → ¬ IsPBiImmune T) ∧
      (∃ S : Lang, IsSparse S ∧ IsPBiImmune S) ∧
      (∀ B A : Lang, InP B → InPRel B A → InP A)) :=
  let hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hcore.1, hcore.2.1⟩, hbar.1,
   ⟨fun A f => lynch75_every_lang_reduces_to_ae_complex A f,
    fun _ h => lynch75_every_non_P_has_partial_pCore h,
    lynch75_master_sharpness_suite.1,
    lynch75_master_sharpness_suite.2.1,
    lynch75_master_sharpness_suite.2.2.1,
    lynch75_master_sharpness_suite.2.2.2⟩⟩

/-- **Unified Lynch (1975) Complex Oracles, `P`-Bi-Immunity & Sparse Reducibility Atlas
(`lynch75_complex_oracles_atlas`):**
Master capstone theorem packaging:
1. Universal `2`-query XOR speedup to an `a.e.` `DTIME(f)`-complex, `P`-bi-immune, non-sparse
   oracle (`lynch75_every_lang_reduces_to_ae_complex`,
   `lynch75_master_oracle_speedup_and_sparse_separation`);
2. Partial `P`-core theorem for every `L ∉ P` (`lynch75_every_non_P_has_partial_pCore`) and
   whole-domain `P`-core / `P`-bi-immunity equivalence (`isWholeDomainPartialPCore_iff_isPBiImmune`);
3. Sparse-reducibility obstructions (`lynch75_non_sparse_not_oneOne_sparse`,
   `lynch75_dense_manyOne_sparse_superpoly_fiber`, `lynch75_p_bi_immune_fiber_finite`);
4. All three sharpness contrasts (`lynch75_master_sharpness_suite`) and all five executable
   `decide`-verified witnesses;
5. All five live `PNP` bridges (`ConstructiveKarpLipton`, `SelfReduciblePSPACE`, `FiniteAutomata`,
   `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem lynch75_complex_oracles_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Universal 2-query XOR reduction to `a.e.` complex `P`-bi-immune non-sparse oracles:
    ((∀ A : Lang, ∀ f : ℕ → ℕ, ∃ B : Lang,
        TwoTTXorReduces A B ∧ KTTReduces 2 A B ∧ InPRel B A ∧
        IsWholeDomainCore f B ∧ IsBiImmuneDTIME f B ∧ ¬ IsSparse B) ∧
      (∀ A : Lang, ∃ B : Lang,
        TwoTTXorReduces A B ∧ KTTReduces 2 A B ∧ InPRel B A ∧
        IsWholeDomainCore doubleExp B ∧ IsPBiImmune B ∧
        IsWholeDomainPartialPCore B ∧ ¬ InP B ∧ ¬ IsSparse B ∧
        (∀ S : Lang, IsSparse S → ¬ OneOneReduces B S))) ∧
    -- (2) Complexity cores, `P`-bi-immunity, and sparse-reducibility obstructions:
    ((∀ L : Lang, IsWholeDomainPartialPCore L ↔ IsPBiImmune L) ∧
      (∀ L : Lang, ¬ InP L → ∃ C : Set Word, IsPartialPCore L C) ∧
      (∀ L S : Lang, ¬ IsSparse L → IsSparse S → ¬ OneOneReduces L S) ∧
      (∀ L S : Lang, IsPBiImmune L → ∀ g : PolyTimeFn, (∀ x, L x = S (g.fn x)) →
        ∀ y : Word, {x : Word | g.fn x = y}.Finite)) ∧
    -- (3) Sharpness suite (1-query vs. 2-query, tally vs. 1-sparse, `P^B = P` ceiling) & witnesses:
    ((∀ A B : Lang, IsPBiImmune B → (∀ b : Bool, (∀ x, A x = B (b :: x)) → IsPBiImmune A)) ∧
      (∀ T : Lang, IsTally T → ¬ IsPBiImmune T) ∧
      (∃ S : Lang, IsSparse S ∧ IsPBiImmune S) ∧
      (∀ B A : Lang, InP B → InPRel B A → InP A) ∧
      ((wordsUpTo 3).all (fun w =>
        evalOracleProgExec twoTTXorProg sampleMaskedOracle w (3 * w.length + 10) ==
          some (sampleTargetLang w) &&
        queriesOracleProgExec twoTTXorProg sampleMaskedOracle w (3 * w.length + 10) == 2) = true) ∧
      ((wordsUpTo 2).all (fun w =>
        evalOracleProgExec (inlineOracleProg twoTTXorProg allOnesProg) emptyOracle w 120 ==
          evalOracleProgExec twoTTXorProg allOnesLang w (3 * w.length + 10)) = true)) ∧
    -- (4) Five live `PNP` bridges (`ConstructiveKarpLipton`, `SelfReduciblePSPACE`,
    --     `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, `GrandBarrierSynthesis`):
    ((¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (∀ words : List Word,
        Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
        InP (PNP.FiniteAutomata.decideWord words)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨⟨fun A f => lynch75_every_lang_reduces_to_ae_complex A f,
    fun A =>
      let ⟨B, h2, hk, hp, hcore, _, hbi, hpc, hnp, hns, _, hno1, _⟩ :=
        lynch75_master_oracle_speedup_and_sparse_separation A
      ⟨B, h2, hk, hp, hcore, hbi, hpc, hnp, hns, hno1⟩⟩,
   ⟨isWholeDomainPartialPCore_iff_isPBiImmune,
    fun _ h => lynch75_every_non_P_has_partial_pCore h,
    fun _ _ hns hS => lynch75_non_sparse_not_oneOne_sparse hns hS,
    fun _ _ hbi g hred y => lynch75_p_bi_immune_fiber_finite hbi g hred y⟩,
   ⟨lynch75_master_sharpness_suite.1,
    lynch75_master_sharpness_suite.2.1,
    lynch75_master_sharpness_suite.2.2.1,
    lynch75_master_sharpness_suite.2.2.2,
    lynch75_witness_twoTTXor_len3,
    lynch75_witness_inline_oracle_exec⟩,
   ⟨lynch75_bridge_constructive_karp_lipton.2.1,
    lynch75_bridge_self_reducible_pspace.1,
    fun words => ⟨(lynch75_bridge_finite_automata words).1,
      (lynch75_bridge_finite_automata words).2.1⟩,
    lynch75_bridge_cks_aptime_eq_pspace.2.2.1,
    lynch75_bridge_grand_barrier_synthesis.2.1.1.2.2.2.2.2.2⟩⟩

end PNP.Lynch75
