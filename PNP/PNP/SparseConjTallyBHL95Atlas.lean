/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.BHL95SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Unified Buhrman–Hemaspaandra–Longpré (1995) Atlas & Live `PNP` Bridges

Unites the complete formalization of Harry Buhrman, Edith Hemaspaandra, & Luc Longpré,
*"SPARSE Reduces Conjunctively to TALLY"*, *SIAM Journal on Computing* **24**(3):673–681, 1995
(`doi:10.1137/0224044`; preliminary version in *8th IEEE SCT '93*, pp. 208–214,
`doi:10.1109/sct.1993.336525`) with five live public `PNP` modules:

1. **`PNP.ConstructiveKarpLipton` (`bhl95_bridge_constructive_karp_lipton`):**
   Connects the five-way `P/poly = R_{tt}(TALLY) = R_{tt}(SPARSE) = R_T(TALLY) = R_T(SPARSE)`
   equivalence with `inPPoly_satWord_imp_pi2_iff_sigma2` and `diagonalHardLang_not_inPPoly`.
2. **`PNP.SelfReduciblePSPACE` (`bhl95_bridge_self_reducible_pspace`):**
   Connects `SPARSE ≤_c^p TALLY`, `R_c(SPARSE) = R_c(TALLY)`, and `SPARSE ≰_d^p TALLY` with the
   `QBF` local Bellman game test (`passesQBFLocalTests_iff_correct`) and non-uniformity of
   `QBF`-collapsing oracles (`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`).
3. **`PNP.FiniteAutomata` (`bhl95_bridge_finite_automata_tally`):**
   Compiles every finite list of unary words into a regular language (`list_language_regular`)
   whose `decideWord` recognizer lies in `InP ∩ IsTally ∩ IsSparse` via an explicit clocked
   `WordProg` (`memEncodedListProg`), and hence conjunctively reduces to itself.
4. **`PNP.CKSAPTimeEqPSPACETheorem` (`bhl95_bridge_cks_aptime_pspace`):**
   Situates `R_T(SPARSE) = R_T(TALLY)`, `R_c(SPARSE) = R_c(TALLY)`, and `NP ∩ SPARSE ⇒ NP ∩ TALLY`
   alongside the `APTIME = PSPACE` simulations and `Σ_k ⊆ APTIME ⊆ PSPACE` (`sigma_in_dspace`).
5. **`PNP.GrandBarrierSynthesis` (`bhl95_bridge_grand_barrier_synthesis`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge
   and the unified atlas, uniting `bhl95_master_theorem` with the constructive active-variable SAT
   equivalence, Shannon non-uniform lower bound, and `four_barrier_and_escape_route_synthesis`.
-/

namespace PNP.BHL95

/-! ## Bridge 1: `PNP.ConstructiveKarpLipton` -/

/-- **Bridge 1 (`bhl95_bridge_constructive_karp_lipton`):**
Connects BHL95's five-way `P/poly` characterization (`R_T(SPARSE) = R_T(TALLY) = R_{tt}(SPARSE) =
R_{tt}(TALLY) = P/poly`) and `SPARSE ≤_c^p TALLY` with `PNP.ConstructiveKarpLipton`'s constructive
Karp–Lipton collapse (`InPPoly satWord ⇒ Π₂ ↔ Σ₂`) and Shannon non-uniform circuit lower bound
(`¬ InPPoly diagonalHardLang`). -/
theorem bhl95_bridge_constructive_karp_lipton :
    (∀ L : Lang,
      (InPWithAdvice L ↔ ∃ T : Lang, IsTally T ∧ PolyTTRed L T) ∧
      ((∃ S : Lang, IsSparse S ∧ PolyTTRed L S) ↔ (∃ T : Lang, IsTally T ∧ PolyTTRed L T)) ∧
      ((∃ S : Lang, IsSparse S ∧ PolyTuringRed L S) ↔ (∃ T : Lang, IsTally T ∧ PolyTuringRed L T))) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : PNP.SATCertificate.Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun L => ⟨(bhl95_five_way_ppoly_equivalence L).1,
     bhl95_tt_closure_sparse_iff_tally L,
     bhl95_turing_closure_sparse_iff_tally L⟩,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩

/-! ## Bridge 2: `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 2 (`bhl95_bridge_self_reducible_pspace`):**
Unites BHL95's conjunctive reduction `SPARSE ≤_c^p TALLY`, closure equality
`R_c(SPARSE) = R_c(TALLY)`, and `SPARSE ≰_d^p TALLY` optimality separation with
`PNP.SelfReduciblePSPACE`'s `QBF` local Bellman self-reducibility characterization and
unconditional non-uniformity of `QBF`-collapsing oracles (`bstarQBF`). -/
theorem bhl95_bridge_self_reducible_pspace :
    (∀ S : Lang, IsSparse S → ∃ T : Lang, IsTally T ∧ PolyConjRed S T) ∧
    (∀ L : Lang,
      (∃ S : Lang, IsSparse S ∧ PolyConjRed L S) ↔ (∃ T : Lang, IsTally T ∧ PolyConjRed L T)) ∧
    (∃ S : Lang, IsSparse S ∧ ∀ T : Lang, IsTally T → ¬ PolyDisjRed S T) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : PNP.SATCertificate.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : PNP.SATCertificate.Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun _ hS => bhl95_sparse_conj_reduces_to_tally hS,
   bhl95_conj_closure_sparse_iff_tally,
   bhl95_sparse_not_disj_to_tally,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 3: `PNP.FiniteAutomata` -/

/-- Every finite word list `ws : List Word` is decided in deterministic polynomial time (`InP`) by
the concrete `WordProg` `memEncodedListProg (.const (encodeWordList ws)) (.var 0)`. -/
theorem finiteAutomata_decideWord_inP (ws : List Word) :
    InP (PNP.FiniteAutomata.decideWord ws) := by
  let enc := encodeWordList ws
  let B : PolyBound :=
    ⟨(enc.length + 1) * (200 * (enc.length + 2) ^ 2 + 10) + 100, 2⟩
  refine ⟨memEncodedListProg (.const enc) (.var 0), B, fun x => ?_⟩
  have hr := RunsIn.memEncodedList (RunsIn.const enc [x]) (RunsIn.var 0 [x])
  simp only [List.getD_cons_zero] at hr
  have hval : BHL95.memEncodedList enc x = PNP.FiniteAutomata.decideWord ws x := by
    apply Bool.eq_iff_iff.mpr
    rw [memEncodedList_encodeWordList, decide_eq_true_eq, PNP.FiniteAutomata.decideWord_iff]
  rw [hval] at hr
  refine hr.mono ?_
  have hsq : (enc.length + x.length + 2) ^ 2 ≤ (enc.length + 2) ^ 2 * (x.length + 1) ^ 2 := by
    have h1 : enc.length + x.length + 2 ≤ (enc.length + 2) * (x.length + 1) := by nlinarith only []
    exact le_trans (Nat.pow_le_pow_left h1 2) (by rw [Nat.mul_pow])
  have hmul : (enc.length + 1) * (200 * (enc.length + x.length + 2) ^ 2) ≤
      (enc.length + 1) * (200 * (enc.length + 2) ^ 2) * (x.length + 1) ^ 2 := by
    have h1 := Nat.mul_le_mul_left (enc.length + 1) (Nat.mul_le_mul_left 200 hsq)
    linarith
  have hx_sq : x.length + 1 ≤ (x.length + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self _
  have h1_sq : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have henc_sq : enc.length + 1 ≤ (enc.length + 1) * (x.length + 1) ^ 2 :=
    Nat.le_mul_of_pos_right _ h1_sq
  have hB : B.eval x.length =
      ((enc.length + 1) * (200 * (enc.length + 2) ^ 2) + 10 * (enc.length + 1) + 100) *
        (x.length + 1) ^ 2 := by
    simp only [B, PolyBound.eval]; ring
  rw [hB]
  nlinarith only [hmul, hx_sq, h1_sq, henc_sq]

/-- **Bridge 3 (`bhl95_bridge_finite_automata_tally`):**
Every finite list `ws : List Word` of unary words compiles into a regular language via
`PNP.FiniteAutomata.list_language_regular` whose recognizer `PNP.FiniteAutomata.decideWord ws`
lies in `InP ∩ IsTally ∩ IsSparse` and conjunctively reduces to itself. -/
theorem bhl95_bridge_finite_automata_tally (ws : List Word)
    (hun : ∀ w ∈ ws, isUnary w = true) :
    Language.IsRegular {w : Word | w ∈ ws} ∧
    (∀ x : Word, PNP.FiniteAutomata.decideWord ws x = true ↔ x ∈ ws) ∧
    IsTally (PNP.FiniteAutomata.decideWord ws) ∧
    IsSparse (PNP.FiniteAutomata.decideWord ws) ∧
    InP (PNP.FiniteAutomata.decideWord ws) ∧
    PolyConjRed (PNP.FiniteAutomata.decideWord ws) (PNP.FiniteAutomata.decideWord ws) := by
  have hT : IsTally (PNP.FiniteAutomata.decideWord ws) := fun x hx =>
    hun x ((PNP.FiniteAutomata.decideWord_iff ws x).mp hx)
  exact ⟨PNP.FiniteAutomata.list_language_regular ws,
    PNP.FiniteAutomata.decideWord_iff ws,
    hT,
    hT.isSparse,
    finiteAutomata_decideWord_inP ws,
    PolyConjRed.refl _⟩

/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 4 (`bhl95_bridge_cks_aptime_pspace`):**
Connects BHL95's `R_T(SPARSE) = R_T(TALLY)`, `R_c(SPARSE) = R_c(TALLY)`, and `NP ∩ SPARSE ⇒ NP ∩ TALLY`
with Chandra–Kozen–Stockmeyer's `APTIME = PSPACE` two-way simulations and `Σ_k ⊆ APTIME ⊆ PSPACE`
(`sigma_in_dspace`). -/
theorem bhl95_bridge_cks_aptime_pspace :
    (∀ L : Lang,
      ((∃ S : Lang, IsSparse S ∧ PolyConjRed L S) ↔ (∃ T : Lang, IsTally T ∧ PolyConjRed L T)) ∧
      ((∃ S : Lang, IsSparse S ∧ PolyTuringRed L S) ↔ (∃ T : Lang, IsTally T ∧ PolyTuringRed L T))) ∧
    (∀ (S : Lang) (p : PolyBound), InNP S → IsTally (bhl95Tally S p) ∧ InNP (bhl95Tally S p)) ∧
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
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨fun L => ⟨bhl95_conj_closure_sparse_iff_tally L, bhl95_turing_closure_sparse_iff_tally L⟩,
   fun _ _ hNP => bhl95_tally_in_np_of_sparse_in_np hNP,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Peano Consistency Isolated Here) -/

/-- **Bridge 5 (`bhl95_bridge_grand_barrier_synthesis`):**
Unites the BHL95 sparse-to-tally conjunctive reduction, reduction-closure equalities, and all
three optimality separations (`≰_{k-tt}^p`, `≰_m^p`, `≰_d^p`) with the constructive active-variable
SAT equivalence, Shannon non-uniform circuit lower bound, and `four_barrier_and_escape_route_synthesis`
from `PNP.GrandBarrierSynthesis`. The Peano consistency assumption is strictly isolated to this
bridge and the unified atlas below. -/
theorem bhl95_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ S : Lang, IsSparse S → ∃ T : Lang, IsTally T ∧ PolyConjRed S T) ∧
    (∀ L : Lang,
      ((∃ S : Lang, IsSparse S ∧ PolyConjRed L S) ↔ (∃ T : Lang, IsTally T ∧ PolyConjRed L T)) ∧
      ((∃ S : Lang, IsSparse S ∧ PolyTuringRed L S) ↔ (∃ T : Lang, IsTally T ∧ PolyTuringRed L T))) ∧
    (∃ S : Lang, IsSparse S ∧ ∀ (k : Nat) (T : Lang), IsTally T → ¬ PolyBoundedTTRed k S T) ∧
    (∃ S : Lang, IsSparse S ∧ ∀ T : Lang, IsTally T → ¬ PolyManyOneRed S T) ∧
    (∃ S : Lang, IsSparse S ∧ ∀ T : Lang, IsTally T → ¬ PolyDisjRed S T) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.SATCertificate.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.SATCertificate.Word) (m T : Nat) (w : PNP.SATCertificate.Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.SATCertificate.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun _ hS => bhl95_sparse_conj_reduces_to_tally hS,
    fun L => ⟨bhl95_conj_closure_sparse_iff_tally L, bhl95_turing_closure_sparse_iff_tally L⟩,
    bhl95_sparse_not_k_tt_to_tally,
    bhl95_sparse_not_many_one_to_tally,
    bhl95_sparse_not_disj_to_tally,
    hcf.1,
    hcf.2.1,
    hfb.1,
    hfb.2.1⟩

/-! ## Unified BHL95 Atlas Theorem -/

/-- **Unified Atlas (`sparse_conj_tally_bhl95_atlas`):**
Top-level theorem bundling the complete Buhrman–Hemaspaandra–Longpré (1995) master theorem
(`SPARSE ≤_c^p TALLY`, `NP ∩ SPARSE ⇒ NP ∩ TALLY`, `R_c/R_{tt}/R_T` closure equalities, five-way
`P/poly` equivalence, co-sparse duality, `≰_{k-tt}^p`/`≰_m^p`/`≰_d^p` optimality separations, and
all four `decide` witnesses) together with all five live `PNP` bridges. -/
theorem sparse_conj_tally_bhl95_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ S : Lang, IsSparse S → ∃ T : Lang, IsTally T ∧ PolyConjRed S T) ∧
    (∀ (S : Lang) (p : PolyBound), InNP S → IsTally (bhl95Tally S p) ∧ InNP (bhl95Tally S p)) ∧
    (∀ L : Lang,
      (InPWithAdvice L ↔ ∃ T : Lang, IsTally T ∧ PolyTTRed L T) ∧
      ((∃ S, IsSparse S ∧ PolyConjRed L S) ↔ (∃ T, IsTally T ∧ PolyConjRed L T)) ∧
      ((∃ S, IsSparse S ∧ PolyTTRed L S) ↔ (∃ T, IsTally T ∧ PolyTTRed L T)) ∧
      ((∃ S, IsSparse S ∧ PolyTuringRed L S) ↔ (∃ T, IsTally T ∧ PolyTuringRed L T))) ∧
    (∀ S : Lang, IsSparse S →
      ∃ T : Lang, IsTally T ∧ PolyDisjRed (complLang S) (complLang T) ∧
        PolyTTRed (complLang S) T) ∧
    (∃ S : Lang, IsSparse S ∧ ∀ (k : Nat) (T : Lang), IsTally T → ¬ PolyBoundedTTRed k S T) ∧
    (∃ S : Lang, IsSparse S ∧ ∀ T : Lang, IsTally T → ¬ PolyManyOneRed S T) ∧
    (∃ S : Lang, IsSparse S ∧ ∀ T : Lang, IsTally T → ¬ PolyDisjRed S T) ∧
    (∀ ws : List Word, (∀ w ∈ ws, isUnary w = true) →
      Language.IsRegular {w : Word | w ∈ ws} ∧
      IsTally (PNP.FiniteAutomata.decideWord ws) ∧
      InP (PNP.FiniteAutomata.decideWord ws)) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : PNP.SATCertificate.Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) := by
  have hm := bhl95_master_theorem
  have hb1 := bhl95_bridge_constructive_karp_lipton
  have hb2 := bhl95_bridge_self_reducible_pspace
  have hb4 := bhl95_bridge_cks_aptime_pspace
  have hb5 := bhl95_bridge_grand_barrier_synthesis
  refine ⟨hm.1, hm.2.1, fun L => ⟨(hm.2.2.1 L).2.2.2, (hm.2.2.1 L).1, (hm.2.2.1 L).2.1,
    (hm.2.2.1 L).2.2.1⟩, hm.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1,
    fun ws hun => ?_, hb1.2.1, hb2.2.2.2.2.1, hb4.2.2.2, hb1.2.2, hb5.2.2.2.2.2.2.2.1.1.2.2.2.2.2.2⟩
  have hf := bhl95_bridge_finite_automata_tally ws hun
  exact ⟨hf.1, hf.2.2.1, hf.2.2.2.2.1⟩

end PNP.BHL95
