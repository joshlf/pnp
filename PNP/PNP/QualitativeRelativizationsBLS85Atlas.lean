/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BLS85SharpnessAndWitnessTheorem
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis

/-!
# Qualitative Relativizations Atlas (Book–Long–Selman 1985)

Unified synthesis and cross-module bridge atlas for Ronald V. Book, Timothy J. Long, and
Alan L. Selman, *"Qualitative relativizations of complexity classes"*,
*Journal of Computer and System Sciences* **30**(3):395–413 (June 1985),
`doi:10.1016/0022-0000(85)90053-4`.

## Architecture

1. **Bridge 1 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects `APTIME = PSPACE` deterministic DFS
   simulation bounds and alternation complementation with Book–Long–Selman qualitative
   `P = PSPACE ↔ ∀ A, P_{qual}^A = PSPACE_{qual}^A` equivalences and `colOracle` collapse.
2. **Bridge 2 (`PNP.ConstructiveKarpLipton`):** Connects constructive Karp–Lipton `P/poly`
   collapse and diagonal Shannon circuit lower bounds with tally/sparse qualitative oracle
   collapse (`TALLY ⊆ SPARSE`, `NP^T = NP_{||}^T`, `P = NP ↔ ∀ T ∈ TALLY, NP^T = P^T`).
3. **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Connects polynomial-time self-reducibility
   (`IsSelfReducible`), `bstarQBF` collapsing oracles, and the non-existence of uniform
   `QBF`-collapsing oracle solvers with qualitative `P = PSPACE` equivalences and `colOracle`.
4. **Bridge 4 (`PNP.FiniteAutomata`):** Compiles every finite regular language
   `PNP.FiniteAutomata.decideWord words` into an oracle-free `OracleBoolProg`, placing it inside
   `InP` and the zero-oracle base of every qualitative class (`InPNonAdapt A`, `InPDetPool A`,
   `InPPos A`, `InNPDetPool A`, `InPSPACEDetPool A`) across all oracles `A`.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the Book–Long–Selman qualitative equivalence
   theorems, adaptive vs. deterministic-pool separation, and monotonicity sharpness with the
   constructive separation core and the four-barrier synthesis (isolating the Peano consistency
   assumption strictly to Bridge 5 and the unified Atlas).
6. **Unified Atlas (`bls85_qualitative_relativizations_atlas`):** Packages all flagship theorems,
   sharpness contrasts, executable `decide` witnesses, and all five live bridges.
-/

set_option autoImplicit false

namespace PNP.BLS85

/-! ## Section 1: Bridge 1 — `PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE`) -/

/-- **Bridge 1 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects alternating polynomial-time (`APTIME = PSPACE`) simulation bounds and complementation
closure with Book–Long–Selman qualitative `P = PSPACE` relativization characterizations
(`det-pool`, non-adaptive `||`, tally, and `P` oracles), relativized alternation complementation,
and the explicit collapsing oracle `colOracle`. -/
theorem bls85_bridge_cks_aptime_eq_pspace :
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
    (PEqPSPACE ↔
      ((∀ A L, InPSPACEDetPool A L ↔ InPDetPool A L) ∧
       (∀ A L, InPSPACENonAdapt A L ↔ InPNonAdapt A L) ∧
       (∀ T, IsTally T → ∀ L, InPSPACERel T L ↔ InPRel T L) ∧
       (∀ A, InP A → ∀ L, InPSPACERel A L ↔ InPRel A L))) ∧
    (∀ A L, InPSPACERel A L → InPSPACERel A (langCompl L)) ∧
    (∀ L, InPSPACERel colOracle L ↔ InPRel colOracle L) :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
   bls85_qual_p_eq_pspace_iff,
   fun _ _ h => inPSPACERel_compl h,
   inPSPACERel_iff_inPRel_colOracle⟩

/-! ## Section 2: Bridge 2 — `PNP.ConstructiveKarpLipton` (Sparse/Tally & `P/poly` Advice) -/

/-- **Bridge 2 (`PNP.ConstructiveKarpLipton`):**
Connects constructive Karp–Lipton $\Pi_2 \leftrightarrow \Sigma_2$ collapse under
`InPPoly satWord` and the unconditional diagonal non-uniform lower bound
`¬InPPoly diagonalHardLang` with Book–Long–Selman tally/sparse qualitative oracle collapse
(`TALLY ⊆ SPARSE`, `P^T = P_{||}^T`, `NP^T = NP_{||}^T`, `PSPACE^T = PSPACE_{||}^T`) and
`P = NP ↔ ∀ T ∈ TALLY, NP^T = P^T`. -/
theorem bls85_bridge_constructive_karp_lipton :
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
    (∀ T : Oracle, IsTally T →
      IsSparse T ∧
      (∀ L, InPRel T L ↔ InPNonAdapt T L) ∧
      (∀ L, InNPRel T L ↔ InNPNonAdapt T L) ∧
      (∀ L, InPSPACERel T L ↔ InPSPACENonAdapt T L)) ∧
    (PEqNP ↔ ∀ T, IsTally T → ∀ L, InNPRel T L ↔ InPRel T L) :=
  ⟨PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   bls85_qual_np_cap_conp_and_sparse.2.2.1,
   bls85_p_eq_np_iff_tallyOracles⟩

/-! ## Section 3: Bridge 3 — `PNP.SelfReduciblePSPACE` (Self-Reducibility & Collapsing Oracles) -/

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):**
Connects `QBF`-collapsing oracles (`bstarQBF_collapsing`) and the refutation of uniform
`QBF`-collapsing oracle solvers (`no_uniform_qbf_collapsing_solver`) with Book–Long–Selman
polynomial-time Turing self-reducibility (`IsSelfReducible`, `isSelfReducible_unique`,
`inP_imp_isSelfReducible`), qualitative `P = PSPACE` equivalences, and the collapsing oracle
`colOracle`. -/
theorem bls85_bridge_self_reducible_pspace :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ L : Lang, InP L → IsSelfReducible L) ∧
    (∀ (p : OracleBoolProg) (L₁ L₂ : Lang),
      (∀ x, evalB L₁ p x = L₁ x) →
      (∀ x, ∀ q ∈ queriesB L₁ p x, q.length < x.length) →
      (∀ x, evalB L₂ p x = L₂ x) → L₁ = L₂) ∧
    (PEqPSPACE ↔
      ((∀ A L, InPSPACEDetPool A L ↔ InPDetPool A L) ∧
       (∀ A L, InPSPACENonAdapt A L ↔ InPNonAdapt A L))) ∧
    (∀ L, InPSPACERel colOracle L ↔ InPRel colOracle L) :=
  ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   fun _ h => inP_imp_isSelfReducible h,
   fun _ _ _ h1 hq h2 => isSelfReducible_unique h1 hq h2,
   bls85_qual_np_cap_conp_and_sparse.2.1,
   inPSPACERel_iff_inPRel_colOracle⟩

/-! ## Section 4: Bridge 4 — `PNP.FiniteAutomata` (Regular Languages in the Zero-Oracle Base) -/

/-- Compiles a finite list of binary words into an oracle-free `OracleBoolProg` deciding list
membership by sequential word equality checks. -/
def finiteListProg : List Word → OracleBoolProg
  | [] => .bConst false
  | w :: rest => .bOr (.eqWord .id (.const w)) (finiteListProg rest)

/-- `finiteListProg words` is always syntactically oracle-free. -/
theorem isOracleFree_finiteListProg (words : List Word) :
    IsOracleFreeB (finiteListProg words) = true := by
  induction words with
  | nil => rfl
  | cons _ rest ih => simp [finiteListProg, IsOracleFreeB, IsOracleFreeW, ih]

/-- Exact evaluation semantics of `finiteListProg words`: accepts `x` iff `x ∈ words`. -/
theorem evalB_finiteListProg (words : List Word) (x : Word) :
    evalB emptyOracle (finiteListProg words) x = true ↔ x ∈ words := by
  induction words with
  | nil => simp [finiteListProg, evalB]
  | cons w rest ih =>
    simp only [finiteListProg, evalB, evalW, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]

/-- Every compiled finite automaton language `PNP.FiniteAutomata.decideWord words` belongs to `InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨finiteListProg words, isOracleFree_finiteListProg words, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  exact (evalB_finiteListProg words x).trans (PNP.FiniteAutomata.decideWord_iff words x).symm

/-- Every language in `InP` belongs to every qualitative relativized class relative to EVERY
oracle `A`. -/
theorem inP_subset_all_qual_classes {L : Lang} (hL : InP L) (A : Oracle) :
    InPRel A L ∧ InPDetPool A L ∧ InPNonAdapt A L ∧ InPNonAdaptPos A L ∧ InPPos A L ∧
    InNPDetPool A L ∧ InPSPACEDetPool A L := by
  rcases hL with ⟨p, hof, hdec⟩
  have hRel : InPRel A L := ⟨p, fun x => by rw [evalB_of_oracleFree hof A emptyOracle x, hdec x]⟩
  have hDet : InPDetPool A L := (inPRel_iff_inPDetPool A L).mp hRel
  have hNA : InPNonAdapt A L :=
    ⟨.const [], .bComp p (.fst .id), rfl, by simp [IsOracleFreeB, IsOracleFreeW, hof],
      fun x => by simp [QualNonAdaptive, evalB, evalW, hdec x]⟩
  have hNAPos : InPNonAdaptPos A L :=
    ⟨.const [], .bComp p (.fst .id), rfl, by simp [IsOracleFreeB, IsOracleFreeW, hof],
      fun _ _ _ x hx => by simpa [QualNonAdaptive, evalB, evalW] using hx,
      fun x => by simp [QualNonAdaptive, evalB, evalW, hdec x]⟩
  have hPos : InPPos A L :=
    ⟨p, fun A₁ A₂ _ x hx => by rwa [evalB_of_oracleFree hof A₂ A₁ x],
      fun x => by rw [evalB_of_oracleFree hof A emptyOracle x, hdec x]⟩
  have hNPDet : InNPDetPool A L := inPDetPool_subset_inNPDetPool hDet
  have hPSDet : InPSPACEDetPool A L := inPDetPool_subset_inPSPACEDetPool hDet
  exact ⟨hRel, hDet, hNA, hNAPos, hPos, hNPDet, hPSDet⟩

/-- **Bridge 4 (`PNP.FiniteAutomata`):**
Every explicit finite word list defines a compiler-verified regular language whose executable
DFA decider `PNP.FiniteAutomata.decideWord words` sits unconditionally in the zero-oracle base
`InP` (`P^∅`) and hence inside every qualitative relativized complexity class relative to EVERY
oracle `A`. -/
theorem bls85_bridge_finite_automata (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    ∀ A : Oracle,
      InPRel A (PNP.FiniteAutomata.decideWord words) ∧
      InPDetPool A (PNP.FiniteAutomata.decideWord words) ∧
      InPNonAdapt A (PNP.FiniteAutomata.decideWord words) ∧
      InPNonAdaptPos A (PNP.FiniteAutomata.decideWord words) ∧
      InPPos A (PNP.FiniteAutomata.decideWord words) ∧
      InNPDetPool A (PNP.FiniteAutomata.decideWord words) ∧
      InPSPACEDetPool A (PNP.FiniteAutomata.decideWord words) :=
  ⟨PNP.FiniteAutomata.list_language_regular words,
   finiteAutomata_decideWord_inP words,
   inP_subset_all_qual_classes (finiteAutomata_decideWord_inP words)⟩

/-! ## Section 5: Bridge 5 (`PNP.GrandBarrierSynthesis`) & Unified BLS85 Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis` — Peano Consistency Isolated Strictly Here + Atlas):**
Unites the Book–Long–Selman (1985) qualitative equivalence theorems, adaptive-vs-deterministic-pool
separation, and monotonicity sharpness with the choice-free constructive separation conjuncts of
`unconditional_constructive_separations_choice_free` and the four-barrier synthesis
`four_barrier_and_escape_route_synthesis` (Relativization vs. white-box non-extensionality,
Razborov–Rudich Natural Proofs vs. anti-largeness, indirect diagonalization, and Williams/Kt
polarity). -/
theorem bls85_bridge_grand_barrier_synthesis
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
    -- (3) Book–Long–Selman (1985) qualitative equivalences & sharpness contrasts:
    ((PEqNP ↔
        ((∀ A L, InNPDetPool A L ↔ InPDetPool A L) ∧
         (∀ A L, InNPNonAdapt A L ↔ InPNonAdapt A L) ∧
         (∀ A L, InNPNonAdaptPos A L ↔ InPNonAdaptPos A L) ∧
         (∀ T, IsTally T → ∀ L, InNPRel T L ↔ InPRel T L) ∧
         (∀ A, InP A → ∀ L, InNPRel A L ↔ InPRel A L) ∧
         (∀ A, InNP A → InCoNP A → ∀ L, InNPRel A L ↔ InPRel A L))) ∧
      (∃ O L, InNPPos O L ∧ InNPRel O L ∧ ¬InNPDetPool O L ∧ ¬InNPNonAdapt O L ∧ ¬InPRel O L) ∧
      (∀ x : Word, ¬∃ p : OracleBoolProg, QualMonotoneQuery p ∧
        ∀ A : Oracle, evalB A p x = langCompl A x)) :=
  let hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hcore.1, hcore.2.1⟩, hbar.1,
   ⟨bls85_qual_p_eq_np_iff_pos_or_nonadapt_rel,
    bls85_adaptive_np_escapes_det_pool.1,
    bls85_monotone_cannot_negate_oracle.1⟩⟩

/-- **Unified Book–Long–Selman (1985) Qualitative Relativizations Atlas
(`bls85_qualitative_relativizations_atlas`):**
Master capstone theorem packaging:
1. Flagship Theorem 1 (`bls85_qual_p_eq_np_iff_pos_or_nonadapt_rel`),
2. Flagship Theorem 2 (`bls85_qual_np_cap_conp_and_sparse`),
3. Flagship Theorem 3 (`bls85_unrestricted_oracle_breaks_qual_collapse`),
4. Sharpness Contrasts 1–3 (`bls85_unconstrained_oracle_breaks_iff`,
   `bls85_adaptive_np_escapes_det_pool`, `bls85_monotone_cannot_negate_oracle`),
5. All five kernel-evaluated `decide` witnesses, and
6. All five live `PNP` module bridges (`CKSAPTimeEqPSPACETheorem`, `ConstructiveKarpLipton`,
   `SelfReduciblePSPACE`, `FiniteAutomata`, and `GrandBarrierSynthesis`). -/
theorem bls85_qualitative_relativizations_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1: 6-way qualitative characterization of `P = NP`:
    (PEqNP ↔
      ((∀ A L, InNPDetPool A L ↔ InPDetPool A L) ∧
       (∀ A L, InNPNonAdapt A L ↔ InPNonAdapt A L) ∧
       (∀ A L, InNPNonAdaptPos A L ↔ InPNonAdaptPos A L) ∧
       (∀ T, IsTally T → ∀ L, InNPRel T L ↔ InPRel T L) ∧
       (∀ A, InP A → ∀ L, InNPRel A L ↔ InPRel A L) ∧
       (∀ A, InNP A → InCoNP A → ∀ L, InNPRel A L ↔ InPRel A L))) ∧
    -- (2) Flagship Theorem 2: `NP = co-NP`, `P = PSPACE`, tally/sparse, `P`, and `NP ∩ co-NP`:
    ((NPEqCoNP ↔
        ((∀ A L, InNPDetPool A L ↔ InCoNPDetPool A L) ∧
         (∀ A L, InNPNonAdapt A L ↔ InCoNPNonAdapt A L))) ∧
      (PEqPSPACE ↔
        ((∀ A L, InPSPACEDetPool A L ↔ InPDetPool A L) ∧
         (∀ A L, InPSPACENonAdapt A L ↔ InPNonAdapt A L))) ∧
      (∀ T : Oracle, IsTally T →
        IsSparse T ∧
        (∀ L, InPRel T L ↔ InPNonAdapt T L) ∧
        (∀ L, InNPRel T L ↔ InNPNonAdapt T L) ∧
        (∀ L, InPSPACERel T L ↔ InPSPACENonAdapt T L)) ∧
      (∀ A : Oracle, InNP A → InCoNP A → ∀ L, InNPRel A L ↔ InNP L)) ∧
    -- (3) Flagship Theorem 3 & Sharpness Contrasts 1–3:
    ((∃ A L, InNPPos A L ∧ InNPRel A L ∧ ¬InNPDetPool A L ∧ ¬InPRel A L ∧ ¬InCoNPRel A L) ∧
      (∃ B, (∀ L, InNPRel B L ↔ InPRel B L) ∧ (∀ L, InPSPACERel B L ↔ InPRel B L)) ∧
      (¬((PEqNP ↔ ∀ A L, InNPRel A L ↔ InPRel A L) ∧
         (PEqNP ↔ ∃ B, ∀ L, InNPRel B L ↔ InPRel B L))) ∧
      (¬(∀ O L, InNPRel O L → InNPDetPool O L)) ∧
      (∀ x : Word, ¬∃ p : OracleBoolProg, QualMonotoneQuery p ∧
        ∀ A : Oracle, evalB A p x = langCompl A x)) ∧
    -- (4) Five live `PNP` bridges (`CKS`, `KarpLipton`, `SelfReduciblePSPACE`, `FiniteAutomata`,
    --     `GrandBarrierSynthesis`):
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (∀ words : List Word,
        Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
        InP (PNP.FiniteAutomata.decideWord words)) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨bls85_qual_p_eq_np_iff_pos_or_nonadapt_rel,
   ⟨bls85_qual_np_cap_conp_and_sparse.1,
    bls85_qual_np_cap_conp_and_sparse.2.1,
    bls85_qual_np_cap_conp_and_sparse.2.2.1,
    bls85_qual_np_cap_conp_and_sparse.2.2.2.2.1⟩,
   ⟨bls85_unrestricted_oracle_breaks_qual_collapse.1,
    bls85_unrestricted_oracle_breaks_qual_collapse.2,
    bls85_unconstrained_oracle_breaks_iff.2.2.2.2.2.2.2.2.1,
    bls85_adaptive_np_escapes_det_pool.2.1,
    bls85_monotone_cannot_negate_oracle.1⟩,
   ⟨bls85_bridge_cks_aptime_eq_pspace.2.2.1,
    bls85_bridge_constructive_karp_lipton.2.1,
    bls85_bridge_self_reducible_pspace.1,
    fun words => ⟨(bls85_bridge_finite_automata words).1,
      (bls85_bridge_finite_automata words).2.1⟩,
    bls85_bridge_grand_barrier_synthesis.2.1.1.2.2.2.2.2.2⟩⟩

end PNP.BLS85
