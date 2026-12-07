/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.LS93PromiseProblemAndAdviceCore
import PNP.LS93CollapseFromHardPromiseCore
import PNP.LS93NonuniformSharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Longpré–Selman (1993) Hard Promise Problems & Nonuniform Complexity Atlas

Unified atlas and repository-bridge module for Luc Longpré and Alan L. Selman (1993),
*"Hard promise problems and nonuniform complexity"*, *Theoretical Computer Science*
115(2):277–290 (`doi:10.1016/0304-3975(93)90120-i`).

## Architecture

- **Section 1 (Bridge 1 — `PNP.ConstructiveKarpLipton`):** Connects the constructive circuit
  Karp–Lipton collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`) and Shannon non-membership lower
  bound (`diagonalHardLang_not_inPPoly`) with the `PP_{SAT}` polynomial-time collapse
  (`ls93_ppSAT_solvable_in_P_implies_karp_lipton`) and `NP`-hard promise `P/poly` barrier
  (`ls93_hard_promise_in_ppoly_collapses_ph`).
- **Section 2 (Bridge 2 — `PNP.FiniteAutomata`):** Proves that every finite word-list language
  compiled to an explicit DFA (`PNP.FiniteAutomata.compile words`) is in `InP` inside our
  concrete clocked `PolyWordProg` model, so its exclusive-membership promise `PP_A` is
  solvable in `P` via a `decideWord`-backed left-projection solution.
- **Section 3 (Bridge 3 — `PNP.ComputablePeanoProof`):** Connects the primitive-recursive Peano
  proof relation (`primrecRel_proof_peano`, `primrecPred_candidate`, `primrecPred_badCode`)
  with disjoint `NP`-pair trivial solvability (`isNPPromise_trivial_solutions`) and `NP`-hard
  disjoint-pair collapse barriers (`ls93_np_hard_disjoint_np_pair_collapse`), without any
  consistency assumption.
- **Section 4 (Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem`):** Connects the alternating-time and
  polynomial-hierarchy-in-`PSPACE` ceilings (`aptime_pspace_simulations`, `qbf_in_dspace`,
  `sigma_in_dspace`) with the `PP_{SAT}` collapse ceilings (`Σ_2^P` from `P`/`P/poly` solutions
  and `Σ_3^P` from `NP ∩ co-NP` or exclusive `NP` solutions).
- **Section 5 (Bridge 5 — `PNP.GrandBarrierSynthesis` & Unified Atlas):** Unites all
  Longpré–Selman (1993) core theorems, sharpness separations, and executable `decide` witnesses
  with the non-legacy conjuncts of `unconditional_constructive_separations_choice_free` and
  `four_barrier_and_escape_route_synthesis`, isolating
  `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and the
  unified atlas theorem.
-/

namespace PNP.LS93

/-! ## Section 1: Bridge 1 — Constructive Karp–Lipton Collapse (`PNP.ConstructiveKarpLipton`) -/

/-- **Bridge 1 (`ls93_bridge_constructive_karp_lipton`):**
Pairs the Longpré–Selman `PP_{SAT}` polynomial-time collapse and `NP`-hard `P/poly` promise
barrier with the repository's constructive circuit Karp–Lipton theorem
(`PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2`) and constructive Shannon
non-`P/poly` lower bound (`PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly`). -/
theorem ls93_bridge_constructive_karp_lipton :
    (∀ {SAT : Lang}, IsNPComplete SAT → SolvableIn InP (ppPromise SAT) →
      InPPoly SAT ∧ (∀ B : Lang, InNP B → InPPoly B) ∧
      (∀ L : Lang, InPiP 2 L ↔ InSigmaP 2 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 2 L)) ∧
    (∀ {SAT : Lang} {P : PromiseProb}, IsNPComplete SAT → PromiseTuringRed SAT P →
      SolvableIn InPPoly P →
      (∀ B : Lang, InNP B → InPPoly B) ∧
      (∀ L : Lang, InPiP 2 L ↔ InSigmaP 2 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 2 L)) ∧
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
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun hSAT hSol => ls93_ppSAT_solvable_in_P_implies_karp_lipton hSAT hSol,
   fun hSAT hHard hSol => ls93_hard_promise_in_ppoly_collapses_ph hSAT hHard hSol,
   fun hPPoly => PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 hPPoly,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩

/-! ## Section 2: Bridge 2 — Regular / Finite-Automaton Languages (`PNP.FiniteAutomata`) -/

/-- Concrete `PolyWordProg` deciding membership in an explicit finite list of bitstrings
`words : List Word` by sequential equality disjunction. -/
def memWordListProg : List Word → PolyWordProg
  | [] => PolyWordProg.const [false]
  | w :: ws =>
    PolyWordProg.bin .orB (PolyWordProg.bin .eq .id (PolyWordProg.const w))
      (memWordListProg ws)

/-- `memWordListProg words` accepts `x` if and only if `x ∈ words`. -/
theorem memWordListProg_accepts (words : List Word) (x : Word) :
    (memWordListProg words).accepts x ↔ x ∈ words := by
  induction words with
  | nil =>
    simp [memWordListProg, PolyWordProg.accepts, headBit]
  | cons w ws ih =>
    simp only [memWordListProg, PolyWordProg.accepts, PolyWordProg.bin_eval,
      PolyWordProg.const_eval, PolyWordProg.id_eval, BinOp.eval, headBit_singleton,
      Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    exact or_congr Iff.rfl ih

/-- Every finite word list language belongs to `InP` in the clocked `PolyWordProg` model. -/
theorem finiteWordList_inP (words : List Word) : InP (fun x : Word => x ∈ words) :=
  ⟨memWordListProg words, fun x => (memWordListProg_accepts words x).symm⟩

/-- **Bridge 2 (`ls93_bridge_finite_automata_pp_in_P`):**
For every explicit finite list of bitstrings `words : List Word`, the language
`A(x) := x ∈ (PNP.FiniteAutomata.compile words).accepts` is regular (with explicit compiled DFA
`PNP.FiniteAutomata.compile words`), belongs to `InP`, and its exclusive-membership promise
`PP_A` is solved in `P` by the `decideWord`-backed left-projection
`fun w => PNP.FiniteAutomata.decideWord words (fstWord w) = true`. -/
theorem ls93_bridge_finite_automata_pp_in_P (words : List Word) :
    let A : Lang := fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts
    let Ldfa : Lang := fun w => PNP.FiniteAutomata.decideWord words (fstWord w) = true
    Language.IsRegular ({x | x ∈ words} : Language Bool) ∧
    InP A ∧
    IsSolution (ppPromise A) Ldfa ∧
    InP Ldfa ∧
    SolvableIn InP (ppPromise A) := by
  dsimp only
  have hAeq : ∀ x : Word, x ∈ (PNP.FiniteAutomata.compile words).accepts ↔ x ∈ words :=
    fun x => PNP.FiniteAutomata.compile_accepts words x
  have hAinP : InP (fun x : Word => x ∈ (PNP.FiniteAutomata.compile words).accepts) :=
    inP_ext (finiteWordList_inP words) (fun x => (hAeq x).symm)
  have hLdfaEq : ∀ w : Word,
      (PNP.FiniteAutomata.decideWord words (fstWord w) = true) ↔
        ppTrivialLeftSol (fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts) w := by
    intro w
    rw [PNP.FiniteAutomata.decideWord_iff words (fstWord w), ppTrivialLeftSol, hAeq]
  have hSol : IsSolution (ppPromise (fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts))
      (fun w => PNP.FiniteAutomata.decideWord words (fstWord w) = true) := by
    have hBase := (ls93_ppA_trivially_in_PA
      (fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts)).1
    exact ⟨fun w hw => (hLdfaEq w).mpr (hBase.1 w hw),
      fun w hw hAcc => hBase.2 w hw ((hLdfaEq w).mp hAcc)⟩
  have hLdfaInP : InP (fun w => PNP.FiniteAutomata.decideWord words (fstWord w) = true) :=
    inP_ext (inP_preimage hAinP (PolyWordProg.un .fst .id)) (fun w => by
      simpa [UnOp.eval, ppTrivialLeftSol] using (hLdfaEq w).symm)
  exact ⟨PNP.FiniteAutomata.list_language_regular words, hAinP, hSol, hLdfaInP,
    ⟨_, hLdfaInP, hSol⟩⟩

/-! ## Section 3: Bridge 3 — Computable Peano Proof Predicates (`PNP.ComputablePeanoProof`) -/

/-- **Bridge 3 (`ls93_bridge_computable_peano_proof_pairs`):**
Unites the repository's primitive-recursive Peano proof relation and finite-obstruction
predicates (`PNP.ComputablePeanoProof`) with Longpré–Selman's structural characterization of
disjoint `NP` pairs: every disjoint `NP` pair admits trivial `NP` and `co-NP` solutions
(`isNPPromise_trivial_solutions`), while any `NP`-hard disjoint `NP` pair triggers `P = NP`,
`NP = co-NP`, or `PH = Σ_3^P` upon `P` / `NP ∩ co-NP` / `NP/poly ∩ co-NP/poly` separability
(`ls93_np_hard_disjoint_np_pair_collapse`). Note: requires NO consistency assumption on `Peano`. -/
theorem ls93_bridge_computable_peano_proof_pairs :
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano) ∧
    PrimrecPred (fun p : Nat × Nat => PNP.EffectiveWitnessSearch.Candidate p.1 p.2) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    (∀ {P : PromiseProb}, IsNPPromise P → SolvableIn InNP P ∧ SolvableIn InCoNP P) ∧
    (∀ {SAT : Lang} {P : PromiseProb}, IsNPComplete SAT → IsNPPromise P →
      PromiseTuringRed SAT P →
      (SolvableIn InP P → ∀ B : Lang, InNP B → InP B) ∧
      (SolvableIn (fun L => InNP L ∧ InCoNP L) P →
        (∀ B : Lang, InNP B → InCoNP B) ∧ (∀ B : Lang, InCoNP B → InNPPoly B) ∧
        (∀ L : Lang, InPiP 3 L ↔ InSigmaP 3 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 3 L)) ∧
      (SolvableIn (fun L => InNPPoly L ∧ InCoNPPoly L) P →
        (∀ B : Lang, InCoNP B → InNPPoly B) ∧
        (∀ L : Lang, InPiP 3 L ↔ InSigmaP 3 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 3 L))) :=
  ⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_candidate,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   fun hP => isNPPromise_trivial_solutions hP,
   fun hSAT hNP hHard => ls93_np_hard_disjoint_np_pair_collapse hSAT hNP hHard⟩

/-! ## Section 4: Bridge 4 — Alternating Time & `PSPACE` Ceilings (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- **Bridge 4 (`ls93_bridge_cks_aptime_pspace_ceilings`):**
Connects the Chandra–Kozen–Stockmeyer `APTIME = PSPACE` simulations and `Σ_k^P ⊆ DSPACE(poly)`
ceilings (`PNP.CKSAPTimeEqPSPACETheorem`) with the Longpré–Selman `PP_{SAT}` polynomial
hierarchy collapse ceilings (`Σ_2^P` from `P`-solvable `PP_{SAT}`, and `Σ_3^P` from
`NP ∩ co-NP` or `SAT × SAT`-rejecting `NP` solutions). -/
theorem ls93_bridge_cks_aptime_pspace_ceilings :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] =
              L x ∧
            ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
              (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
        ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ {SAT : Lang}, IsNPComplete SAT → SolvableIn InP (ppPromise SAT) →
      ∀ L : Lang, InPH L ↔ InSigmaP 2 L) ∧
    (∀ {SAT : Lang}, IsNPComplete SAT →
      SolvableIn (fun L => InNP L ∧ InCoNP L) (ppPromise SAT) →
      ∀ L : Lang, InPH L ↔ InSigmaP 3 L) ∧
    (∀ {SAT : Lang}, IsNPComplete SAT → ∀ L : Lang, InNP L → IsSolution (ppPromise SAT) L →
      (∀ x y : Word, x.length = y.length → SAT x → SAT y → ¬ L (pairWord x y)) →
      ∀ L' : Lang, InPH L' ↔ InSigmaP 3 L') :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex,
   fun hSAT hSol => (ls93_ppSAT_solvable_in_P_implies_karp_lipton hSAT hSol).2.2.2,
   fun hSAT hSol => (ls93_ppSAT_solvable_in_NP_inter_coNP_implies_yap_collapse hSAT hSol).2.2.2,
   fun hSAT L hLnp hSol hExcl =>
     (ls93_ppSAT_solvable_in_NP_implies_yap_collapse hSAT L hLnp hSol hExcl).2.2.2⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis & Unified Longpré–Selman (1993) Atlas -/

/-- **Bridge 5 (`ls93_bridge_grand_barrier_synthesis`):**
Unites Longpré–Selman's nonuniform extraction (`PP_A ⇒ A ∈ P^L/poly`), `PP_{SAT}` Karp–Lipton
and Yap collapses, and `NP`-hard disjoint-pair barriers with the choice-free constructive core
conjuncts of `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
all four complexity barriers of `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
Note: `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to
this bridge and the unified atlas theorem below. -/
theorem ls93_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (A L : Lang), IsSolution (ppPromise A) L →
      InPPolyRel L A ∧ InPPolyRel L (fun x => ¬ A x)) ∧
    (∀ (A L : Lang), IsSolution (ppPromise A) L →
      ((∀ x y : Word, x.length = y.length → ¬ A x → ¬ A y → ¬ L (pairWord x y)) ∨
       (∀ x y : Word, x.length = y.length → A x → A y → L (pairWord x y))) →
      InP1QueryAdviceRel L (fun n => n + 2) A ∧
      InP1QueryAdviceRel L (fun n => n + 2) (fun x => ¬ A x)) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hChoiceFree := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hFour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun A L hSol => ls93_solution_to_ppA_places_A_in_P_L_poly A L hSol,
    fun A L hSol hClean => ls93_clean_solution_to_ppA_in_P_L_linear_advice A L hSol hClean,
    hChoiceFree.1, hChoiceFree.2.1,
    ⟨hFour.1.1.1, hFour.1.1.2.1, hFour.2.1.1, hFour.2.2.2.1⟩⟩

/-- **Unified Longpré–Selman (1993) Hard Promise Problems & Nonuniform Complexity Atlas
(`hard_promise_nonuniform_longpre_selman_93_atlas`):**
Master synthesis theorem combining:
1. Flagship Lemma 1 (unconditional tournament `A ∈ P^L/poly` extraction, exact `n + 2` 1-query
   linear-advice extraction on off-promise-clean solutions, and positive `1`-anchor `NP/(n + 2)`
   extraction for `A × A`-rejecting `NP` solutions);
2. Flagship Theorems 1, 2a, 2b (`PP_{SAT}` in `P` triggers Karp–Lipton `PH = Σ_2^P`; `PP_{SAT}`
   in `NP ∩ co-NP` or exclusive `NP` triggers Yap's `PH = Σ_3^P`);
3. Flagship Theorem 3 (Even–Yacobi / Longpré–Selman `NP`-hard disjoint `NP`-pair collapse and
   `P/poly` cryptocomplexity barrier);
4. Sharpness & counterexample theorems (`PP_A` trivially in `P^A` / unconditionally in `NP` and
   `co-NP`, equal-length stratification necessity, information-theoretic necessity of nonuniform
   advice, and all `5` kernel-checked `decide` finite witnesses);
5. All `5` live repository bridges (`ConstructiveKarpLipton`, `FiniteAutomata`,
   `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem hard_promise_nonuniform_longpre_selman_93_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Lemma 1: Nonuniform extraction from `PP_A` solutions
    ((∀ (A L : Lang), IsSolution (ppPromise A) L →
        InPPolyRel L A ∧ InPPolyRel L (fun x => ¬ A x)) ∧
      (∀ (A L : Lang), IsSolution (ppPromise A) L →
        ((∀ x y : Word, x.length = y.length → ¬ A x → ¬ A y → ¬ L (pairWord x y)) ∨
         (∀ x y : Word, x.length = y.length → A x → A y → L (pairWord x y))) →
        InP1QueryAdviceRel L (fun n => n + 2) A ∧
        InP1QueryAdviceRel L (fun n => n + 2) (fun x => ¬ A x)) ∧
      (∀ (A L : Lang), InNP L → IsSolution (ppPromise A) L →
        (∀ x y : Word, x.length = y.length → A x → A y → ¬ L (pairWord x y)) →
        InNPAdvice (fun n => n + 2) (fun x => ¬ A x))) ∧
    -- (2) Flagship Theorems 1, 2a, 2b: Karp–Lipton and Yap PH collapses from `PP_{SAT}`
    ((∀ {SAT : Lang}, IsNPComplete SAT → SolvableIn InP (ppPromise SAT) →
        InPPoly SAT ∧ (∀ B : Lang, InNP B → InPPoly B) ∧
        (∀ L : Lang, InPiP 2 L ↔ InSigmaP 2 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 2 L)) ∧
      (∀ {SAT : Lang}, IsNPComplete SAT →
        SolvableIn (fun L => InNP L ∧ InCoNP L) (ppPromise SAT) →
        InNPPoly (fun x => ¬ SAT x) ∧ (∀ B : Lang, InCoNP B → InNPPoly B) ∧
        (∀ L : Lang, InPiP 3 L ↔ InSigmaP 3 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 3 L)) ∧
      (∀ {SAT : Lang}, IsNPComplete SAT → ∀ L : Lang, InNP L → IsSolution (ppPromise SAT) L →
        (∀ x y : Word, x.length = y.length → SAT x → SAT y → ¬ L (pairWord x y)) →
        InNPAdvice (fun n => n + 2) (fun x => ¬ SAT x) ∧
        (∀ B : Lang, InCoNP B → InNPPoly B) ∧
        (∀ L' : Lang, InPiP 3 L' ↔ InSigmaP 3 L') ∧ (∀ L' : Lang, InPH L' ↔ InSigmaP 3 L'))) ∧
    -- (3) Flagship Theorem 3: `NP`-hard disjoint `NP`-pair and `P/poly` barriers
    ((∀ {SAT : Lang} {P : PromiseProb}, IsNPComplete SAT → IsNPPromise P →
        PromiseTuringRed SAT P →
        (SolvableIn InP P → ∀ B : Lang, InNP B → InP B) ∧
        (SolvableIn (fun L => InNP L ∧ InCoNP L) P →
          (∀ B : Lang, InNP B → InCoNP B) ∧ (∀ B : Lang, InCoNP B → InNPPoly B) ∧
          (∀ L : Lang, InPiP 3 L ↔ InSigmaP 3 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 3 L)) ∧
        (SolvableIn (fun L => InNPPoly L ∧ InCoNPPoly L) P →
          (∀ B : Lang, InCoNP B → InNPPoly B) ∧
          (∀ L : Lang, InPiP 3 L ↔ InSigmaP 3 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 3 L))) ∧
      (∀ {SAT : Lang} {P : PromiseProb}, IsNPComplete SAT → PromiseTuringRed SAT P →
        SolvableIn InPPoly P →
        (∀ B : Lang, InNP B → InPPoly B) ∧
        (∀ L : Lang, InPiP 2 L ↔ InSigmaP 2 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 2 L))) ∧
    -- (4) Sharpness, tightness, necessity of advice, and `decide` witnesses
    ((∀ A : Lang, IsSolution (ppPromise A) (ppTrivialLeftSol A) ∧
        InPRel A (ppTrivialLeftSol A)) ∧
      (∀ {A : Lang}, InNP A →
        SolvableIn InNP (ppPromise A) ∧ SolvableIn InCoNP (ppPromise A)) ∧
      (¬ ∃ M : PolyOracleProg, ∀ A L : Lang, IsSolution (ppPromise A) L →
        ∀ x : Word, M.accepts (charOracle L) x ↔ A x) ∧
      (fin2IsPairSol (fin2PPYes fin2SampleA) (fin2PPNo fin2SampleA) fin2SampleExclSol = true ∧
        ∀ x : Fin 4, fin2SampleExclSol ⟨0, by decide⟩ x = !fin2SampleA x)) ∧
    -- (5) Live public `PNP` bridges
    ((¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      (∀ words : List Word, SolvableIn InP
        (ppPromise (fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts))) ∧
      PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle))) := by
  have hB1 := ls93_bridge_constructive_karp_lipton
  have hB3 := ls93_bridge_computable_peano_proof_pairs
  have hB4 := ls93_bridge_cks_aptime_pspace_ceilings
  have hB5 := ls93_bridge_grand_barrier_synthesis
  have hAdv := ls93_advice_strictly_needed_on_sparse_or_unary
  have hWit3 := ls93_witness_n2_unsat_anchor_recovery
  refine ⟨⟨fun A L hSol => ls93_solution_to_ppA_places_A_in_P_L_poly A L hSol,
      fun A L hSol hClean => ls93_clean_solution_to_ppA_in_P_L_linear_advice A L hSol hClean,
      fun A L hL hSol hExcl =>
        ls93_exclusive_np_solution_to_ppA_places_compl_in_NP_linear_advice A L hL hSol hExcl⟩,
    ⟨fun hSAT hSol => ls93_ppSAT_solvable_in_P_implies_karp_lipton hSAT hSol,
      fun hSAT hSol => ls93_ppSAT_solvable_in_NP_inter_coNP_implies_yap_collapse hSAT hSol,
      fun hSAT L hL hSol hExcl =>
        ls93_ppSAT_solvable_in_NP_implies_yap_collapse hSAT L hL hSol hExcl⟩,
    ⟨fun hSAT hNP hHard => ls93_np_hard_disjoint_np_pair_collapse hSAT hNP hHard,
      fun hSAT hHard hSol => ls93_hard_promise_in_ppoly_collapses_ph hSAT hHard hSol⟩,
    ⟨fun A => ⟨(ls93_ppA_trivially_in_PA A).1, (ls93_ppA_trivially_in_PA A).2.1⟩,
      fun hA => ls93_ppA_unconditionally_in_NP_and_coNP hA,
      hAdv.1, ⟨hWit3.1, hWit3.2.2.2⟩⟩,
    ⟨hB1.2.2.2, fun words => (ls93_bridge_finite_automata_pp_in_P words).2.2.2.2,
      hB3.1, hB4.1.2.1, hB5.2.2.2.2.1⟩⟩

end PNP.LS93
