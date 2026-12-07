/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FS11SharpnessAndWitnessTheorem
import PNP.WindowCollapseAndMetaComplexity
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis

/-!
# Fortnow–Santhanam (2011 / 2017): Robust Simulations and Significant Separations Atlas

Unified atlas and five live public repository bridges for **Lance Fortnow & Rahul Santhanam
(2011 / 2017)**, *"Robust simulations and significant separations"*, *Information and Computation*
**256**:149–159, 2017 (`doi:10.1016/j.ic.2017.07.002`; preliminary version in *38th ICALP '11*,
LNCS 6755, pp. 569–580, 2011, `doi:10.1007/978-3-642-22006-7_48`).

## Live Public Bridges

1. **Bridge 1 (`PNP.WindowCollapseAndMetaComplexity`):**
   Proves the exact bidirectional equivalence
   `InIOClass InP L ↔ ∃ w : Nat, IoSliceCorrectFor L w` (and `SignificantSep InP L ↔ ∀ w, ¬IoSliceCorrectFor L w`),
   connecting Fortnow–Santhanam's `i.o.-P` / `a.e.`-hardness / `ro-P` framework with
   `lacunary_easy_slice_obstruction`, `window_patched_self_reduction_collapse`,
   `window_unpatched_boundary_obstruction`, and `eventually_correct_implies_inP_satWord`.
2. **Bridge 2 (`PNP.ConstructiveKarpLipton`):**
   Connects Fortnow–Santhanam's Robust Karp–Lipton Collapse (`SAT ∈ ro-P/poly ⇒ PH ⊆ ro-Σ_2^P` and
   `SAT ∈ InRobustPPoly ⇒ Π_2^P ⊆ ro-Σ_2^P`) with `inPPoly_satWord_imp_pi2_iff_sigma2`,
   `inP_implies_inPPoly`, and Shannon's constructive lower bound `diagonalHardLang_not_inPPoly`.
3. **Bridge 3 (`PNP.SelfReduciblePSPACE`):**
   Connects padded downward self-reduction completeness (`circuitSelfReduce_complete_window`,
   `satSelfReduceSpecFn_padSatWord_sound_complete`) with `TQBF` local self-reducibility
   (`passesQBFLocalTests_iff_correct`) and `bstarQBF` collapsing-oracle non-uniformity
   (`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`).
4. **Bridge 4 (`PNP.FiniteAutomata`):**
   Places every compiled finite-list regular language `FiniteAutomata.decideWord words` inside
   `InP ⊆ ro-InP ⊆ i.o.-InP`, alongside `list_language_regular` and `diagonal_language_regular`.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`, isolated `[Entailment.Consistent Peano]`):**
   Unites Fortnow–Santhanam's unconditional hierarchy separations (`DTIME((n+2)^2) ⊄ ro-DTIME(O(n))`,
   `NTIME((n+2)^2) ⊄ ro-NTIME(O(n))`, `P ⊊ ro-P ⊊ i.o.-P` inside `E`) and robust collapses
   (`SAT ∈ ro-P ⇒ PH ⊆ ro-P`, `SAT ∈ ro-P/poly ⇒ PH ⊆ ro-Σ_2^P`) with the choice-free constructive
   separations (active-variable SAT equivalence and Shannon's `diagonalHardLang ∉ P/poly`) and
   `four_barrier_and_escape_route_synthesis`.
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to Bridge 5
   and the unified atlas theorem `robust_simulations_fortnow_santhanam_11_atlas`.
-/

set_option autoImplicit false

namespace PNP.RobustSimulationsFortnowSanthanam11Atlas

open PNP.FiniteSearch (Formula)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_eq core_evalBMCodeBounded
  evalBMCodeBounded evalBMCodeBounded_eq encBMProg evalTransducer)
open PNP.SecondOrderPHHierarchy (core_orBool core_headBool)
open PNP.ConstructiveKarpLipton (ComputesSlice evalPure circuitSelfReduce)
open PNP.FS11RobustAndAlmostEverywhereModelCore
open PNP.FS11RobustSimulationsAndSeparationsCore
open PNP.FS11SharpnessAndWitnessTheorem

/-! ## Bridge 1: `PNP.WindowCollapseAndMetaComplexity` (`i.o.-P ↔ ∃ w, IoSliceCorrectFor L w`) -/

private theorem headD_evalBMCodeBounded_of_eval {p : PNP.BinaryMachine.Program} {arg : Word}
    {c k : Nat} {b : Bool}
    (h : PNP.BinaryMachine.evaluate p arg (c * (arg.length + 1) ^ k) = some b) :
    (evalBMCodeBounded c k (encBMProg p) arg).headD false = b := by
  rw [evalBMCodeBounded_eq]
  have hmono : PNP.BinaryMachine.evaluate p arg ((c + 1) * (arg.length + 1) ^ k) = some b := by
    rw [PNP.BinaryMachine.evaluate_spec] at h ⊢
    rcases h with ⟨t, ht, final, hex, hout⟩
    have hle : c * (arg.length + 1) ^ k ≤ (c + 1) * (arg.length + 1) ^ k :=
      Nat.mul_le_mul_right _ (Nat.le_succ c)
    exact ⟨t, le_trans ht hle, final, hex, hout⟩
  unfold evalTransducer
  unfold PNP.BinaryMachine.evaluate PNP.BinaryMachine.haltOutput at hmono
  unfold PNP.HeytingFPBinaryBridge.haltWordOutput PNP.HeytingFPBinaryBridge.isHaltConfig
  cases hl : PNP.BinaryMachine.lookup p
      (PNP.BinaryMachine.boundedRun p ((c + 1) * (arg.length + 1) ^ k)
        (PNP.BinaryMachine.initial arg)).1.1
      (PNP.BinaryMachine.boundedRun p ((c + 1) * (arg.length + 1) ^ k)
        (PNP.BinaryMachine.initial arg)).1.2.2.1 with
  | none => simp [hl] at hmono
  | some ins =>
      simp only [hl, Option.bind_some] at hmono ⊢
      by_cases h0 : ins.2 = 0
      · simp only [h0, ↓reduceIte, beq_self_eq_true, Option.getD_some] at hmono ⊢
        rcases hcfg : (PNP.BinaryMachine.boundedRun p ((c + 1) * (arg.length + 1) ^ k)
            (PNP.BinaryMachine.initial arg)).1 with ⟨q, l, head, r⟩
        rw [hcfg] at hmono
        dsimp only at hmono
        cases head with
        | none => cases hmono
        | some b' =>
            cases Option.some.inj hmono
            rfl
      · simp only [h0, ↓reduceIte] at hmono; cases hmono

/-- Exact bidirectional characterization: a language `L` lies in Fortnow–Santhanam's `InIOClass InP`
iff some coded clocked polynomial-time candidate `w` satisfies
`WindowCollapseAndMetaComplexity.IoSliceCorrectFor L w`. -/
theorem inIOClass_inP_iff_exists_ioSliceCorrectFor (L : Lang) :
    InIOClass InP L ↔ ∃ w : Nat, PNP.WindowCollapseAndMetaComplexity.IoSliceCorrectFor L w := by
  constructor
  · rintro ⟨M, hM, hio⟩
    obtain ⟨w, hw⟩ := (inP_iff_codedClockedFamily M).mp hM
    refine ⟨w, fun m₀ => ?_⟩
    obtain ⟨m, hm, hagree⟩ := hio m₀
    exact ⟨m, hm, fun x hx => by rw [hw x, hagree x hx]⟩
  · rintro ⟨w, hio⟩
    let cand := PNP.CodedClockedFamily.enumerate w
    let p := PNP.BinaryMachine.decodeProgram cand.1
    let c := cand.2.1
    let k := cand.2.2
    let M : Lang := fun x => (evalBMCodeBounded c k (encBMProg p) x).headD false
    have hM_core : CorePolyTimeFn (fun x => [M x]) := by
      have hbm := core_evalBMCodeBounded (core_const (encBMProg p)) core_id
        (core_const (List.replicate c true)) k
      exact (core_headBool hbm).of_eq fun x => by
        simp only [M, List.length_replicate]
    have hM : InP M := (polyWordFn_iff_corePolyTimeFn _).mpr hM_core
    refine ⟨M, hM, fun N => ?_⟩
    obtain ⟨m, hm, hslice⟩ := hio N
    refine ⟨m, hm, fun x hx => ?_⟩
    have hrun := hslice x hx
    change PNP.BinaryMachine.evaluate p x (c * (x.length + 1) ^ k) = some (L x) at hrun
    exact headD_evalBMCodeBounded_of_eval hrun

/-- Exact equivalence between Fortnow–Santhanam significant (`a.e.`) separation `SignificantSep InP L`
and universal failure of `WindowCollapseAndMetaComplexity.IoSliceCorrectFor L w`. -/
theorem significantSep_inP_iff_forall_not_ioSliceCorrectFor (L : Lang) :
    SignificantSep InP L ↔
      ∀ w : Nat, ¬ PNP.WindowCollapseAndMetaComplexity.IoSliceCorrectFor L w := by
  rw [significantSep_iff_not_inIOClass, inIOClass_inP_iff_exists_ioSliceCorrectFor]
  exact not_exists

/-- Every lacunary-masked language `WindowCollapseAndMetaComplexity.lacunaryMask L` lies in
Fortnow–Santhanam's `InIOClass InP` (witnessing `¬ SignificantSep InP (lacunaryMask L)`). -/
theorem lacunaryMask_in_inIOClass_inP (L : Lang) :
    InIOClass InP (PNP.WindowCollapseAndMetaComplexity.lacunaryMask L) :=
  (inIOClass_inP_iff_exists_ioSliceCorrectFor _).mpr
    ⟨PNP.WindowCollapseAndMetaComplexity.alwaysFalseIdx,
      PNP.WindowCollapseAndMetaComplexity.alwaysFalse_ioSliceCorrect_lacunary L⟩

/-- **Bridge 1 (`WindowCollapseAndMetaComplexity`):**
Unites Fortnow–Santhanam's `i.o.-P`, `a.e.`-hardness (`SignificantSep`), and polynomial-window
`ro-P` collapse (`SAT ∈ ro-P ⇒ PH ⊆ ro-P`) with the live window-collapse and meta-complexity
obstructions in `PNP.WindowCollapseAndMetaComplexity`. -/
theorem fs11_bridge_window_collapse_meta_complexity :
    (∀ L : Lang,
      InIOClass InP L ↔ ∃ w : Nat, PNP.WindowCollapseAndMetaComplexity.IoSliceCorrectFor L w) ∧
    (∀ L : Lang,
      SignificantSep InP L ↔
        ∀ w : Nat, ¬ PNP.WindowCollapseAndMetaComplexity.IoSliceCorrectFor L w) ∧
    (∀ L : Lang,
      InIOClass InP (PNP.WindowCollapseAndMetaComplexity.lacunaryMask L) ∧
      ¬∃ g : Nat → Nat → Word,
        PNP.WindowCollapseAndMetaComplexity.EverywhereLargeLengthRefuterFor
          (PNP.WindowCollapseAndMetaComplexity.lacunaryMask L) g) ∧
    ((∃ w m₀ : Nat, ∀ xs : Word, m₀ ≤ xs.length →
        PNP.CodedClockedFamily.run w xs = some (PNP.SATCertificate.satWord xs)) →
      PNP.SATCertificate.InP PNP.SATCertificate.satWord) ∧
    (∀ m₀ : Nat,
      (∀ n (f : Formula n), m₀ < (PNP.SATCertificate.encodeFormula f).length →
        PNP.LocalCorrectness.localTest
          (PNP.WindowCollapseAndMetaComplexity.adversarialRun m₀) f = true) ∧
      (3 ≤ m₀ → ∀ M : Nat, ∃ (n : Nat) (f : Formula n),
        M < (PNP.SATCertificate.encodeFormula f).length ∧
        PNP.WindowCollapseAndMetaComplexity.adversarialRun m₀ n f ≠
          some (PNP.FiniteSearch.sat f))) :=
  ⟨inIOClass_inP_iff_exists_ioSliceCorrectFor,
   significantSep_inP_iff_forall_not_ioSliceCorrectFor,
   fun L => ⟨lacunaryMask_in_inIOClass_inP L,
     PNP.WindowCollapseAndMetaComplexity.lacunary_easy_slice_obstruction L⟩,
   PNP.WindowCollapseAndMetaComplexity.eventually_correct_implies_inP_satWord,
   PNP.WindowCollapseAndMetaComplexity.window_unpatched_boundary_obstruction⟩

/-! ## Bridge 2: `PNP.ConstructiveKarpLipton` (Worst-Case & Robust Karp–Lipton + Shannon) -/

/-- **Bridge 2 (`ConstructiveKarpLipton`):**
Connects Fortnow–Santhanam's Robust Karp–Lipton Collapse (`SAT ∈ ro-P/poly ⇒ PH ⊆ ro-Σ_2^P` and
`SAT ∈ InRobustPPoly ⇒ Π_2^P ⊆ ro-Σ_2^P`) with constructive worst-case Karp–Lipton
(`inPPoly_satWord_imp_pi2_iff_sigma2`), `inP_implies_inPPoly`, and Shannon's constructive lower
bound `diagonalHardLang ∉ P/poly`. -/
theorem fs11_bridge_constructive_karp_lipton :
    (InRobustClass InPPoly PNP.SATCertificate.satWord →
      (∀ L : Lang, InPH L → InRobustClass (InSigmaP 2) L) ∧
      (∀ L : Lang, InPH L → InIOClass (InSigmaP 2) L)) ∧
    (InRobustPPoly PNP.SATCertificate.satWord →
      ∀ L : Lang, InPiP 2 L → InRobustClass (InSigmaP 2) L) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (circuitSelfReduce Cs (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) =
                true) ∧
    (∀ L : Lang, PNP.SATCertificate.InP L → InPPoly L) ∧
    ¬ InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fs11_sat_in_ro_ppoly_implies_ph_in_ro_sigma2,
   fs11_robust_karp_lipton_transfer,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
   fun _ h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly h,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` (Window Self-Reducibility & `TQBF` Collapsing Oracle) -/

/-- **Bridge 3 (`SelfReduciblePSPACE`):**
Connects Fortnow–Santhanam's padded downward self-reduction window soundness/completeness
(`satSelfReduceSpecFn_padSatWord_sound_complete`, `circuitSelfReduce_complete_window`) with `TQBF`
local self-reducibility (`passesQBFLocalTests_iff_correct`) and non-uniformity of `QBF`-collapsing
oracles (`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`). -/
theorem fs11_bridge_self_reducible_pspace :
    (∀ anchor phi : Word,
      (∀ clist' : Word,
        PNP.UniformOMCollapse.satSelfReduceSpecFn
          (PNP.HeytingRefutationLattice.pairWord (padSatWord anchor phi) clist') = true →
          PNP.SATCertificate.satWord phi = true) ∧
      (∀ Cs : List PNP.OracleCircuit.Circuit,
        (∀ l : Nat, 4 * anchor.length + 6 ≤ l → l < (padSatWord anchor phi).length →
          ∃ C, Cs[l]? = some C ∧ ComputesSlice C PNP.SATCertificate.satWord l) →
        PNP.SATCertificate.satWord phi = true →
        PNP.UniformOMCollapse.satSelfReduceSpecFn
          (PNP.HeytingRefutationLattice.pairWord (padSatWord anchor phi)
            (PNP.UniformOMCollapse.encodePureCircuitList Cs)) = true)) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat,
      ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨satSelfReduceSpecFn_padSatWord_sound_complete,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 4: `PNP.FiniteAutomata` (Regular Languages Inside `P ⊆ ro-P ⊆ i.o.-P`) -/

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

/-- Every finite-list language decided by `FiniteAutomata.decideWord words` lies in
`InP ⊆ ro-InP ⊆ i.o.-InP`. -/
theorem finiteAutomata_decideWord_in_ro_and_io (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InRobustClass InP (PNP.FiniteAutomata.decideWord words) ∧
    InIOClass InP (PNP.FiniteAutomata.decideWord words) := by
  have hp := finiteAutomata_decideWord_inP words
  have hro := class_subset_ro hp
  exact ⟨hp, hro, ro_subset_io hro⟩

/-- **Bridge 4 (`FiniteAutomata`):**
Places every compiled finite-list regular language `FiniteAutomata.decideWord words` inside
`InP ⊆ ro-InP ⊆ i.o.-InP`, alongside `list_language_regular` and `diagonal_language_regular`. -/
theorem fs11_bridge_finite_automata :
    (∀ words : List Word,
      InP (PNP.FiniteAutomata.decideWord words) ∧
      InRobustClass InP (PNP.FiniteAutomata.decideWord words) ∧
      InIOClass InP (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular
        ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) :=
  ⟨finiteAutomata_decideWord_in_ro_and_io,
   fun words => PNP.FiniteAutomata.list_language_regular words,
   PNP.FiniteAutomata.diagonal_language_regular⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Isolated `[Entailment.Consistent Peano]`) -/

/-- **Bridge 5 (`GrandBarrierSynthesis`):**
Unites Fortnow–Santhanam's unconditional separations (`P ⊊ ro-P ⊊ i.o.-P` inside `E`,
`DTIME((n+2)^2) ⊄ ro-DTIME(O(n))`, `NTIME((n+2)^2) ⊄ ro-NTIME(O(n))`) and robust collapses
(`SAT ∈ ro-P ⇒ PH ⊆ ro-P`, `SAT ∈ ro-P/poly ⇒ PH ⊆ ro-Σ_2^P`) with the choice-free constructive
separations (active-variable SAT equivalence and Shannon's `diagonalHardLang ∉ P/poly`) and the
full four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this bridge
and the unified atlas theorem below. -/
theorem fs11_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Fortnow–Santhanam (2011 / 2017) core separations and robust collapses:
    ((∃ L_d : Lang, InDTIME (fun n => (n + 2) ^ 2) L_d ∧
        SignificantSep (InDTIMEPoly 1) L_d ∧ RobustNonSim (InDTIMEPoly 1) L_d) ∧
     (∃ L_n : Lang, InNTIME (fun n => (n + 2) ^ 2) L_n ∧ RobustNonSim (InNTIMEPoly 1) L_n) ∧
     (InE roNotPLang ∧ InRobustClass InP roNotPLang ∧ ¬ InP roNotPLang) ∧
     (InE lacunaryIONotRoLang ∧ InIOClass InP lacunaryIONotRoLang ∧
        ¬ InRobustClass InP lacunaryIONotRoLang) ∧
     (InRobustClass InP PNP.SATCertificate.satWord →
        ∀ L : Lang, InPH L → InRobustClass InP L) ∧
     (InRobustClass InPPoly PNP.SATCertificate.satWord →
        ∀ L : Lang, InPH L → InRobustClass (InSigmaP 2) L)) ∧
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
        (∀ {M : Nat} (f : Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hdt2 := fs11_robust_time_hierarchy_separation.1 2 (by decide)
  have hnt2 := fs11_robust_time_hierarchy_separation.2.1 2 (by decide)
  exact ⟨⟨⟨dtimeDiagLang 2, hdt2⟩,
      ⟨ntimeTreeLang 2, hnt2.1, hnt2.2.2⟩,
      ⟨roNotPLang_in_E, roNotPLang_in_roP, roNotPLang_not_in_P⟩,
      ⟨lacunaryIONotRoLang_in_E, lacunaryIONotRoLang_in_ioP, lacunaryIONotRoLang_not_in_roP⟩,
      fun hSat => (fs11_sat_in_ro_p_implies_ph_in_ro_p hSat).2.1,
      fun hSat => (fs11_sat_in_ro_ppoly_implies_ph_in_ro_sigma2 hSat).1⟩,
    ⟨hcf.1, hcf.2.1⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

/-! ## Unified Fortnow–Santhanam (2011 / 2017) Atlas Theorem -/

/-- **Unified Fortnow–Santhanam (2011 / 2017) Atlas (`robust_simulations_fortnow_santhanam_11_atlas`):**
Master capstone combining:
1. **Flagship Theorem 1 (`fs11_robust_time_hierarchy_separation`):**
   Unconditional `DTIME((n+2)^2) ⊄ i.o.-DTIME(O(n))` (`a.e.`-hardness + robust non-simulation) and
   `NTIME((n+2)^2) ⊄ ro-NTIME(O(n))` (witness-tree chaining over polynomial windows);
2. **Flagship Theorem 2 (`fs11_sat_in_ro_p_implies_ph_in_ro_p`, `fs11_sat_in_ro_ppoly_implies_ph_in_ro_sigma2`):**
   `SAT ∈ ro-P ⇒ NP ⊆ ro-P ∧ PH ⊆ ro-P` and Robust Karp–Lipton `SAT ∈ ro-P/poly ⇒ PH ⊆ ro-Σ_2^P`;
3. **Flagship Theorem 3 (`fs11_io_vs_robust_separation`):**
   Unconditional strict chain `P ⊊ ro-P ⊊ i.o.-P` inside `E = DTIME(2^{O(n)})`;
4. **Sharpness Contrasts 1–3 (`fs11_sharpness_and_witness_synthesis`):**
   Isolated-length `i.o.` breaks `circuitSelfReduce`, linear stretch `[m, 2m]` is strictly weaker
   than quadratic stretch `[m, m^2]`, and `RobustNonSim` holds without `SignificantSep`;
5. **All Five Live Public Bridges** (`WindowCollapseAndMetaComplexity`, `ConstructiveKarpLipton`,
   `SelfReduciblePSPACE`, `FiniteAutomata`, and `GrandBarrierSynthesis`). -/
theorem robust_simulations_fortnow_santhanam_11_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1: Robust & a.e. Time Hierarchy Separations (DTIME & NTIME):
    ((∃ L_d : Lang, InDTIME (fun n => (n + 2) ^ 2) L_d ∧
        SignificantSep (InDTIMEPoly 1) L_d ∧ RobustNonSim (InDTIMEPoly 1) L_d) ∧
     (∃ L_n : Lang, InNTIME (fun n => (n + 2) ^ 2) L_n ∧ RobustNonSim (InNTIMEPoly 1) L_n)) ∧
    -- (2) Flagship Theorem 2: Robust Uniform PH Collapse & Robust Karp–Lipton Transfer:
    ((InRobustClass InP PNP.SATCertificate.satWord →
        (∀ L : Lang, InNP L → InRobustClass InP L) ∧
        (∀ L : Lang, InPH L → InRobustClass InP L) ∧
        (∀ L : Lang, InPH L → InIOClass InP L)) ∧
     (InRobustClass InPPoly PNP.SATCertificate.satWord →
        (∀ L : Lang, InPH L → InRobustClass (InSigmaP 2) L) ∧
        (∀ L : Lang, InPH L → InIOClass (InSigmaP 2) L))) ∧
    -- (3) Flagship Theorem 3: Strict `P ⊊ ro-P ⊊ i.o.-P` Hierarchy Inside `E`:
    ((∀ L : Lang, InP L → InRobustClass InP L) ∧
     (∀ L : Lang, InRobustClass InP L → InIOClass InP L) ∧
     (∃ L₁ : Lang, InE L₁ ∧ InRobustClass InP L₁ ∧ ¬ InP L₁) ∧
     (∃ L₂ : Lang, InE L₂ ∧ InIOClass InP L₂ ∧ ¬ InRobustClass InP L₂)) ∧
    -- (4) Sharpness Contrasts (Isolated `i.o.` breaks self-red; linear vs quadratic stretch):
    ((∀ k : Nat,
        let f := isoSatFormula k
        PNP.SATCertificate.satWord (PNP.SATCertificate.encodeFormula f) = true ∧
        ∀ Cs : List PNP.OracleCircuit.Circuit,
          Cs[(PNP.SATCertificate.encodeFormula (f.restrict false)).length]? =
            some (constTrueCircuit (PNP.SATCertificate.encodeFormula (f.restrict false)).length) →
          f.eval (fun i => PNP.OracleCircuit.lookup (circuitSelfReduce Cs f) i.val) = false) ∧
     (InE linearStretchNotQuadLang ∧
      (∃ M : Lang, InP M ∧
        ∀ N : Nat, ∃ m ≥ N, SimulatesOnWindow M linearStretchNotQuadLang m (2 * m)) ∧
      ¬ InRobustClass InP linearStretchNotQuadLang)) ∧
    -- (5) Bridges 1–5 (WindowCollapse, Karp–Lipton, SelfReduciblePSPACE, FiniteAutomata, GrandBarrier):
    ((∀ L : Lang,
        InIOClass InP L ↔ ∃ w : Nat, PNP.WindowCollapseAndMetaComplexity.IoSliceCorrectFor L w) ∧
     ¬ InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
     (∀ words : List Word,
        InP (PNP.FiniteAutomata.decideWord words) ∧
        InRobustClass InP (PNP.FiniteAutomata.decideWord words) ∧
        InIOClass InP (PNP.FiniteAutomata.decideWord words)) ∧
     (∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f)) := by
  have hb1 := fs11_bridge_window_collapse_meta_complexity
  have hb2 := fs11_bridge_constructive_karp_lipton
  have hb3 := fs11_bridge_self_reducible_pspace
  have hb4 := fs11_bridge_finite_automata
  have hb5 := fs11_bridge_grand_barrier_synthesis
  have hdt2 := fs11_robust_time_hierarchy_separation.1 2 (by decide)
  have hnt2 := fs11_robust_time_hierarchy_separation.2.1 2 (by decide)
  exact ⟨⟨⟨dtimeDiagLang 2, hdt2⟩, ⟨ntimeTreeLang 2, hnt2.1, hnt2.2.2⟩⟩,
    ⟨fs11_sat_in_ro_p_implies_ph_in_ro_p, fs11_sat_in_ro_ppoly_implies_ph_in_ro_sigma2⟩,
    fs11_io_vs_robust_separation,
    ⟨fs11_sharpness_and_witness_synthesis.1, fs11_sharpness_and_witness_synthesis.2.1⟩,
    ⟨hb1.1, hb2.2.2.2.2, hb3.2.2.1, hb4.1, hb5.2.1.1⟩⟩

end PNP.RobustSimulationsFortnowSanthanam11Atlas
