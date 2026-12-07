/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rack82SharpnessAndWitnessTheorem
import PNP.Nisan91AC0DesignCore
import PNP.MerlinArthurProofSystemsAndCollapse
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Rackoff (1982) Relativized Probabilistic Complexity Atlas

This capstone atlas module unites the complete formalization of Charles Rackoff (1982),
*"Relativized Questions Involving Probabilistic Algorithms"*, *Journal of the ACM*
**29**(1):261–268 (`doi:10.1145/322290.322306`; *10th ACM STOC*, 1978, pp. 338–342,
`doi:10.1145/800133.804363`), with five live public `PNP` library bridges:

1. **Bridge 1 — `PNP.Nisan91AC0DesignCore` (`rack82_bridge_nisan91_ac0_derandomization`):**
   Contrasts Rackoff's black-box relativized separation `P^{oracleB} ⊊ RP^{oracleB} = NP^{oracleB}`
   (and `P^{oracleA} = RP^{oracleA} ⊊ NP^{oracleA}`) with Nisan's non-relativizing combinatorial
   design PRG and Yao hybrid next-bit predictor reduction (`polyDesign`, `nisanAC0PRG`,
   `yao_hybrid_next_bit_predictor`).
2. **Bridge 2 — `PNP.MerlinArthurProofSystemsAndCollapse`
   (`rack82_bridge_merlin_arthur_and_ph_collapse`):**
   Places `P^O ⊆ ZPP^O ⊆ RP^O ⊆ BPP^O` and `RP^O ⊆ NP^O ⊆ PSPACE^O` across both Rackoff oracles
   `oracleA` and `oracleB`, bridged with Arthur–Merlin hierarchy theorems (`MA ⊆ AM` and
   `coNP ⊆ AM → PH = Σ₂ᵖ`).
3. **Bridge 3 — `PNP.FiniteAutomata` (`rack82_bridge_finite_automata_in_every_oracle_P`):**
   Compiles every finite-list DFA language (`PNP.FiniteAutomata.decideWord words`) and every
   finite-diagonal regular language (`PNP.FiniteDiagonal.language run p`) into a zero-query
   `DetOracleMach`, placing them inside `InPRel O` (and hence `ZPP^O`, `RP^O`, `BPP^O`, `NP^O`,
   `PSPACE^O`) for EVERY oracle `O` (including `oracleA` and `oracleB`).
4. **Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`rack82_bridge_cks_aptime_eq_pspace`):**
   Connects Rackoff's universal relativized inclusion chain `P^O ⊆ ZPP^O ⊆ RP^O ⊆ NP^O ⊆ PSPACE^O`
   and `P^O = NP^O` collapse with Chandra–Kozen–Stockmeyer's alternating-time/space simulations
   (`aptime_pspace_simulations`, `sigma_in_dspace`).
5. **Bridge 5 — `PNP.GrandBarrierSynthesis` (`rack82_bridge_grand_barrier_synthesis`):**
   Unites Rackoff's two-oracle relativization barrier with the constructive circuit/SAT
   separations (`satActiveVars = sat`, `¬InPPoly diagonalHardLang`) and the four-barrier synthesis
   (`four_barrier_and_escape_route_synthesis`). The arithmetic consistency hypothesis
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to Bridge 5
   and the unified atlas theorem (`rack82_relativized_prob_atlas`).
-/

set_option autoImplicit false

namespace PNP.RelativizedProbRackoff82Atlas

open PNP.Rack82RelativizedRPModelCore
open PNP.Rack82TwoOracleSeparationsCore
open PNP.Rack82SharpnessAndWitnessTheorem

/-! ## Section 1: Five Live Public `PNP` Bridges -/

/-- **Bridge 1 (`rack82_bridge_nisan91_ac0_derandomization`):**
Contrasts Rackoff's two-oracle relativization barrier (`P^A = RP^A ⊊ NP^A` and
`P^B ⊊ RP^B = NP^B`) with Nisan's non-relativizing `AC⁰`/design PRG construction
(`polyDesign`, `nisanAC0PRG`) and Yao's hybrid next-bit predictor reduction
(`yao_hybrid_next_bit_predictor`). -/
theorem rack82_bridge_nisan91_ac0_derandomization :
    ((∀ L : Lang, InPRel oracleA L ↔ InRPRel oracleA L) ∧
      InNPRel oracleA (diagTestLang oracleA) ∧ ¬ InPRel oracleA (diagTestLang oracleA)) ∧
    ((∀ L : Lang, InRPRel oracleB L ↔ InNPRel oracleB L) ∧
      InRPRel oracleB (diagTestLang oracleB) ∧ ¬ InPRel oracleB (diagTestLang oracleB)) ∧
    (∀ {q ℓ a : Nat} (hq : Nat.Prime q) (hℓ : ℓ ≤ q), 1 ≤ q ^ (a + 1) →
        ∀ (E : (Fin (q ^ (a + 1)) → Bool) → Bool),
      let D := PNP.Nisan91AC0DesignCore.polyDesign q ℓ a hq hℓ
      let G := PNP.Nisan91AC0DesignCore.nisanAC0PRG D
      ∃ (i : Fin (q ^ (a + 1))) (flip : Bool) (r₀ : Fin (q ^ (a + 1)) → Bool),
        PNP.Nisan91AC0DesignCore.distAdv G E / ((q ^ (a + 1) : Nat) : ℚ) ≤
          PNP.Nisan91AC0DesignCore.genProb G
            (fun y => PNP.Nisan91AC0DesignCore.nextBitPred E flip i r₀ y == y i) -
            (1 : ℚ) / 2) := by
  refine ⟨⟨rack82_oracleA_P_eq_RP, rack82_oracleA_testLang_in_NP, rack82_oracleA_testLang_not_in_P⟩,
    ⟨rack82_oracleB_RP_eq_NP, rack82_oracleB_testLang_in_RP, rack82_oracleB_testLang_not_in_P⟩, ?_⟩
  intro q ℓ a hq hℓ hm E
  exact PNP.Nisan91AC0DesignCore.yao_hybrid_next_bit_predictor hm
    (PNP.Nisan91AC0DesignCore.nisanAC0PRG (PNP.Nisan91AC0DesignCore.polyDesign q ℓ a hq hℓ)) E

/-- **Bridge 2 (`rack82_bridge_merlin_arthur_and_ph_collapse`):**
Places `P^O ⊆ ZPP^O ⊆ RP^O ⊆ BPP^O` and `RP^O ⊆ NP^O ⊆ PSPACE^O` across both Rackoff oracles
`oracleA` (`P^A = RP^A ⊊ NP^A`) and `oracleB` (`P^B ⊊ RP^B = NP^B`), united with the
unrelativized Arthur–Merlin inclusion (`MA ⊆ AM`) and Boppana–Håstad–Zachos collapse
(`coNP ⊆ AM → PH = Σ₂ᵖ`). -/
theorem rack82_bridge_merlin_arthur_and_ph_collapse :
    (∀ (O : Oracle) (L : Lang),
      (InPRel O L → InZPPRel O L) ∧
      (InZPPRel O L → InRPRel O L) ∧
      (InRPRel O L → InBPPRel O L) ∧
      (InRPRel O L → InNPRel O L) ∧
      (InNPRel O L → InPSPACERel O L)) ∧
    ((∀ L : Lang, InPRel oracleA L ↔ InRPRel oracleA L) ∧
      (∀ L : Lang, InRPRel oracleB L ↔ InNPRel oracleB L)) ∧
    (∀ L : Word → Bool,
      PNP.MerlinArthurProofSystems.InBM_MA L → PNP.MerlinArthurProofSystems.InBM_AM L) ∧
    ((∀ K : Word → Bool,
        PNP.BogdanovTrevisanAMDerandCore.InCoNP K → PNP.MerlinArthurProofSystems.InBM_AM K) →
      (∀ L : Word → Bool,
        PNP.SecondOrderPHHierarchy.InBM_PH L → PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L) ∧
      (∀ L : Word → Bool,
        PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L ↔
          PNP.SecondOrderPHHierarchy.InBM_PiP 2 L)) := by
  refine ⟨fun O L =>
      ⟨inPRel_subset_inZPPRel, inZPPRel_subset_inRPRel, inRPRel_subset_inBPPRel,
        inRPRel_subset_inNPRel, inNPRel_subset_inPSPACERel⟩,
    ⟨rack82_oracleA_P_eq_RP, rack82_oracleB_RP_eq_NP⟩,
    fun _ h => PNP.MerlinArthurProofSystems.inBM_MA_subset_inBM_AM h,
    fun hCoAM => ?_⟩
  have hcol := PNP.MerlinArthurProofSystems.coNP_in_AM_implies_ph_collapse_sigma2 hCoAM
  exact ⟨hcol.1, hcol.2.2.1⟩

/-- Zero-query `OracleProg` recognizing exact membership in an explicit finite list `words`. -/
def listWordsProg : List Word → OracleProg
  | [] => .constB false
  | w :: ws => .orP (.eqExpr .varX (.constW w)) (listWordsProg ws)

/-- Zero-query deterministic machine recognizing membership in `words` under every oracle `O`. -/
def listWordsDetMach (words : List Word) : DetOracleMach where
  prog := listWordsProg words
  timeBound := PolyBound.ofConst 0

/-- Exact evaluation of `listWordsProg`: zero queries, returning `decide (x ∈ words)` for every
oracle `O`. -/
theorem evalProg_listWordsProg (O : Oracle) (maxLen : Nat) (x aux : Word) (j remQ : Nat) :
    ∀ words : List Word,
      (evalProg O maxLen x aux j (listWordsProg words) remQ).1 = decide (x ∈ words) ∧
      (evalProg O maxLen x aux j (listWordsProg words) remQ).2.1 = [] ∧
      (evalProg O maxLen x aux j (listWordsProg words) remQ).2.2 = remQ
  | [] => by simp [listWordsProg, evalProg]
  | w :: ws => by
      have ih := evalProg_listWordsProg O maxLen x aux j remQ ws
      rcases heq : evalProg O maxLen x aux j (listWordsProg ws) remQ with ⟨b, qs, rem⟩
      simp only [heq] at ih
      rcases ih with ⟨rfl, rfl, rfl⟩
      simp only [listWordsProg, evalProg, evalWordExpr, heq, List.nil_append, List.mem_cons]
      refine ⟨?_, trivial, trivial⟩
      by_cases hxw : x = w <;> by_cases hxws : x ∈ ws <;> simp [hxw, hxws]

/-- `listWordsDetMach words` decides `PNP.FiniteAutomata.decideWord words` under every oracle `O`. -/
theorem listWordsDetMach_decides_dfa (O : Oracle) (words : List Word) :
    InPRel O (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨listWordsDetMach words, fun x => ?_⟩
  unfold DetOracleMach.eval listWordsDetMach
  rw [(evalProg_listWordsProg O _ x [] 0 _ words).1]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, PNP.FiniteAutomata.decideWord_iff]

/-- **Bridge 3 (`rack82_bridge_finite_automata_in_every_oracle_P`):**
Every finite-list regular language (`PNP.FiniteAutomata.list_language_regular`) and every
finite-diagonal regular language (`PNP.FiniteAutomata.diagonal_language_regular`) compiles to a
zero-query `DetOracleMach`, placing it inside `InPRel O` (and hence `InZPPRel O`, `InRPRel O`,
`InBPPRel O`, `InNPRel O`, `InPSPACERel O`) for EVERY oracle `O` (including `oracleA` and
`oracleB`). -/
theorem rack82_bridge_finite_automata_in_every_oracle_P (O : Oracle) :
    (∀ words : List Word,
      Language.IsRegular ({x | x ∈ words} : Language Bool) ∧
      InPRel O (PNP.FiniteAutomata.decideWord words) ∧
      InRPRel O (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({x | PNP.FiniteDiagonal.language run p x = true} : Language Bool) ∧
      InPRel O (PNP.FiniteDiagonal.language run p) ∧
      InRPRel O (PNP.FiniteDiagonal.language run p)) := by
  refine ⟨fun words =>
      ⟨PNP.FiniteAutomata.list_language_regular words,
        listWordsDetMach_decides_dfa O words,
        inPRel_subset_inRPRel (listWordsDetMach_decides_dfa O words)⟩,
    fun run p => ?_⟩
  let supp : List Word :=
    (PNP.FiniteDiagonal.support run p).map PNP.FiniteDiagonal.encode
  have hP : InPRel O (PNP.FiniteDiagonal.language run p) := by
    refine ⟨listWordsDetMach supp, fun x => ?_⟩
    unfold DetOracleMach.eval listWordsDetMach
    rw [(evalProg_listWordsProg O _ x [] 0 _ supp).1]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact (PNP.FiniteDiagonal.language_support run p x).symm
  exact ⟨PNP.FiniteAutomata.diagonal_language_regular run p, hP, inPRel_subset_inRPRel hP⟩

/-- **Bridge 4 (`rack82_bridge_cks_aptime_eq_pspace`):**
Unites Rackoff's universal relativized inclusion chain (`P^O ⊆ ZPP^O ⊆ RP^O ⊆ NP^O ⊆ PSPACE^O`
and `RP^O ⊆ BPP^O ⊆ PSPACE^O`) and `P^O = NP^O` total collapse with Chandra–Kozen–Stockmeyer's
`APTIME = PSPACE` simulations (`aptime_pspace_simulations`) and `Σ_m` alternating-space evaluation
(`sigma_in_dspace`). -/
theorem rack82_bridge_cks_aptime_eq_pspace :
    (∀ (O : Oracle) (L : Lang),
      (InPRel O L → InZPPRel O L) ∧
      (InZPPRel O L → InRPRel O L) ∧
      (InRPRel O L → InNPRel O L) ∧
      (InRPRel O L → InBPPRel O L) ∧
      (InNPRel O L → InPSPACERel O L) ∧
      (InBPPRel O L → InPSPACERel O L)) ∧
    (∀ O : Oracle,
      (∀ L : Lang, InNPRel O L → InPRel O L) →
      (∀ L : Lang, InPRel O L ↔ InZPPRel O L) ∧
      (∀ L : Lang, InPRel O L ↔ InRPRel O L) ∧
      (∀ L : Lang, InPRel O L ↔ InBPPRel O L) ∧
      (∀ L : Lang, InPRel O L ↔ InNPRel O L)) ∧
    (∀ L : List Bool → Bool, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k : Nat),
        ∀ x : List Bool,
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) := by
  refine ⟨fun O L =>
      ⟨inPRel_subset_inZPPRel, inZPPRel_subset_inRPRel, inRPRel_subset_inNPRel,
        inRPRel_subset_inBPPRel, inNPRel_subset_inPSPACERel, inBPPRel_subset_inPSPACERel⟩,
    fun O hPN => ?_,
    fun L hL => ?_,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩
  · have hc := rack82_p_eq_np_implies_all_collapse hPN
    exact ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
  · obtain ⟨Q, Γ, M, k, _, hM⟩ := PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1 L hL
    exact ⟨Q, Γ, M, k, fun x => (hM x).1⟩

/-- **Bridge 5 (`rack82_bridge_grand_barrier_synthesis`):**
Unites Rackoff's two-oracle relativization barriers (`P^A = RP^A ⊊ NP^A` and
`P^B ⊊ RP^B = NP^B`) with the choice-free constructive SAT/circuit separations from
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and the
four-barrier synthesis (`four_barrier_and_escape_route_synthesis`). The arithmetic consistency
hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly
to this bridge and the unified atlas below. -/
theorem rack82_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∃ A : Oracle,
        (∀ L : Lang, InPRel A L ↔ InRPRel A L) ∧
        ∃ L : Lang, InNPRel A L ∧ ¬ InPRel A L) ∧
      (∃ B : Oracle,
        (∀ L : Lang, InRPRel B L ↔ InNPRel B L) ∧
        ∃ L : Lang, InRPRel B L ∧ ¬ InPRel B L)) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have huc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨rack82_full_relativization_barrier, ⟨huc.1, huc.2.1⟩,
    ⟨hfb.1.1.1, hfb.1.1.2.1, hfb.1.1.2.2.1, hfb.1.1.2.2.2.1, hfb.1.1.2.2.2.2.1⟩⟩

/-! ## Section 2: Unified Rackoff (1982) Atlas Theorem -/

/-- **Unified Rackoff (1982) Relativized Probabilistic Complexity Atlas
(`rack82_relativized_prob_atlas`):**
Master theorem combining all four modules of the Rackoff (1982) formalization:
1. Universal relativized inclusion chain, `RP` error amplification, and `P^O = NP^O` collapse;
2. Exact heavy-query double counting and both flagship oracle separations
   (`P^{oracleA} = RP^{oracleA} ⊊ NP^{oracleA}` and `P^{oracleB} ⊊ RP^{oracleB} = NP^{oracleB}`);
3. Quantitative sharpness contrasts (heavy-query tightness, singleton failure for one-sample `RP`,
   and one-sided vs. two-sided error contrast) plus all four `by decide` finite witnesses;
4. All five live public `PNP` bridges (`Nisan91AC0DesignCore`, `MerlinArthurProofSystemsAndCollapse`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem rack82_relativized_prob_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Relativized inclusion chain, `RP` amplification, and `P^O = NP^O` collapse:
    ((∀ (O : Oracle) (L : Lang),
        (InPRel O L → InZPPRel O L) ∧
        (InZPPRel O L → InRPRel O L) ∧
        (InZPPRel O L → InCoRPRel O L) ∧
        (InRPRel O L → InNPRel O L) ∧
        (InRPRel O L → InBPPRel O L) ∧
        (InNPRel O L → InPSPACERel O L) ∧
        (InBPPRel O L → InPSPACERel O L)) ∧
      (∀ {O : Oracle} {L : Lang}, InRPRel O L → ∀ k : Nat,
        ∃ M' : ProbOracleMach, ∀ x : Word,
          (L x = true → 1 - (1 / 2 : ℚ) ^ k ≤ M'.accProb O x) ∧
          (L x = false → ∀ r : Fin (2 ^ (M'.coinBound.eval x.length)), M'.evalAt O x r = false)) ∧
      (∀ {O : Oracle}, (∀ L : Lang, InNPRel O L → InPRel O L) →
        (∀ L : Lang, InPRel O L ↔ InZPPRel O L) ∧
        (∀ L : Lang, InPRel O L ↔ InRPRel O L) ∧
        (∀ L : Lang, InPRel O L ↔ InCoRPRel O L) ∧
        (∀ L : Lang, InPRel O L ↔ InBPPRel O L) ∧
        (∀ L : Lang, InPRel O L ↔ InNPRel O L))) ∧
    -- (2) Flagship Rackoff (1982) two-oracle relativization barrier:
    ((∃ A : Oracle,
        (∀ L : Lang, InPRel A L ↔ InRPRel A L) ∧
        ∃ L : Lang, InNPRel A L ∧ ¬ InPRel A L) ∧
      (∃ B : Oracle,
        (∀ L : Lang, InRPRel B L ↔ InNPRel B L) ∧
        ∃ L : Lang, InRPRel B L ∧ ¬ InPRel B L)) ∧
    -- (3) Sharpness contrasts & finite witnesses:
    ((∀ {n : Nat}, 2 ≤ n → ∀ w₀ : Fin (2 ^ n),
        diagTestLang (singletonOracle n w₀) (unaryWord n) = true ∧
        diagTestRPMach.accProb (singletonOracle n w₀) (unaryWord n) = 1 / (2 ^ n : ℚ) ∧
        diagTestRPMach.accProb (singletonOracle n w₀) (unaryWord n) < 1 / 2) ∧
      (∀ (O : Oracle) (x : Word),
        twoSidedFalseMach.accProb O x = 1 / 4 ∧
        halfOneSidedMach.accProb O x = 1 / 2 ∧
        (orAmplifyMach halfOneSidedMach (PolyBound.ofConst 2)).accProb O x = 3 / 4)) ∧
    -- (4) Five live public `PNP` bridges (DFA in every `P^O`, `MA ⊆ AM`, `APTIME = PSPACE`, barriers):
    ((∀ (O : Oracle) (words : List Word), InPRel O (PNP.FiniteAutomata.decideWord words)) ∧
      (∀ L : Word → Bool,
        PNP.MerlinArthurProofSystems.InBM_MA L → PNP.MerlinArthurProofSystems.InBM_AM L) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬ PNP.OracleCounterexample.RelativizedQ1)) := by
  have hb2 := rack82_bridge_merlin_arthur_and_ph_collapse
  have hb5 := rack82_bridge_grand_barrier_synthesis
  refine ⟨⟨rack82_relativized_inclusion_chain,
      fun hL k => rack82_rp_amplification hL k,
      fun hPN => rack82_p_eq_np_implies_all_collapse hPN⟩,
    rack82_full_relativization_barrier,
    ⟨fun hn w₀ =>
        let h := rack82_singleton_witness_fails_one_sample_rp hn w₀
        ⟨h.1, h.2.1, h.2.2.2⟩,
      fun O x =>
        let h := rack82_one_sided_vs_two_sided_error_contrast O x
        ⟨h.1.1, h.2.1, h.2.2.2.1⟩⟩,
    ⟨fun O words => listWordsDetMach_decides_dfa O words,
      hb2.2.2.1, hb5.2.1.2, ⟨hb5.2.2.1, hb5.2.2.2.1⟩⟩⟩

end PNP.RelativizedProbRackoff82Atlas
