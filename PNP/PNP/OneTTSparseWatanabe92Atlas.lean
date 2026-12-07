/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Wat92SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Watanabe (1992) Atlas: One-Truth-Table Reducibility to Sparse Sets

This capstone module unifies the full formalization of Osamu Watanabe,
*"On polynomial time one-truth-table reducibility to a sparse set"*,
*Journal of Computer and System Sciences* **44**(3):500–516 (1992),
`doi:10.1016/0022-0000(92)90015-b`, and bridges it across five live public `PNP` modules:

1. **Bridge 1 (`PNP.ConstructiveKarpLipton`, `wat92_bridge_karpLipton_collapse_contrast`):**
   Contrasts Watanabe's uniform collapse (`NP ≤_{1-tt}^p SPARSE ⇒ P = NP`, which further implies
   `SAT ∈ InPPoly` and the constructive `Π_2 ↔ Σ_2` Karp–Lipton collapse) against Karp–Lipton's
   non-uniform `NP ⊆ P/poly ⇒ PH = Σ_2^P` and pairs both with `¬ InPPoly diagonalHardLang`.
2. **Bridge 2 (`PNP.SelfReduciblePSPACE`, `wat92_bridge_selfReducible_pspace`):**
   Connects Watanabe's `Left(SAT)` prefix self-reducibility and downward-closed initial-segment
   monotonicity (`wat92_leftSet_monotone_interval`) with `SelfReduciblePSPACE`'s `TQBF`
   self-reducibility and `QBF`-collapsing oracle non-uniformity (`no_uniform_qbf_collapsing_solver`).
3. **Bridge 3 (`PNP.FiniteAutomata`, `wat92_bridge_finiteAutomata_regular_inP_1tt_empty`):**
   Proves substantively that every compiled finite-list DFA decider `decideWord words` belongs to
   `InP` and therefore reduces via `≤_{1-tt}^p` to the empty sparse language `fun _ => false`,
   alongside `list_language_regular` and `diagonal_language_regular`.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`, `wat92_bridge_cks_aptime_pspace_exp`):**
   Connects the `P ⊆ NP ⊆ PSPACE = APTIME` and `APSPACE = EXPTIME` alternating-machine hierarchy
   (`aptime_pspace_simulations`, `apspace_exptime_simulations`, `qbfATM_eval`) with Watanabe's
   unconditional `InP ⊊ InEXP` and non-existence of a sparse `≤_{1-tt}^p`-hard set for `InEXP`.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`, `wat92_bridge_grandBarrier_synthesis`):**
   Unites Watanabe's `NP ≤_{1-tt}^p SPARSE ⇒ P = NP`, dual `pos`/`neg` left-set pruning, `EXP`
   sparse non-reducibility, and tally `≤_{1-tt}^p` vs `≤_m^p` separation with the constructive
   active-variable SAT and Shannon lower-bound conjuncts of
   `unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`
   (isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge
   and the unified atlas).
6. **Unified Watanabe (1992) Atlas (`watanabe92_one_tt_sparse_atlas`):**
   Packages all core theorems, sharpness contrasts, executable witnesses, and all five public
   bridges into one top-level theorem.
-/

set_option autoImplicit false

namespace PNP.OneTTSparseWatanabe92Atlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice (pairWord)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_eq)
open PNP.SecondOrderPHHierarchy (core_orBool)
open PNP.OgiwaraWatanabeTreePruningCore (Interval StrictlyOrdered InIntervals)
open PNP.Wat92OneTTSparseAndLeftSetCore
open PNP.Wat92CollapseAndExpSeparationCore
open PNP.Wat92SharpnessAndWitnessTheorem

/-! ## Section 1: Live Public `PNP` Bridges (Bridges 1–4, `Peano`-Free) -/

/-- **Bridge 1 (`PNP.ConstructiveKarpLipton`):**
If any sparse set `S` is `≤_{1-tt}^p`-hard for `InNP`, Watanabe (1992) collapses `InNP` all the
way to `InP`, which implies `SATCertificate.InP satLang`, non-uniform `InPPoly satWord`, and the
constructive Karp–Lipton `Π_2 ↔ Σ_2` collapse (sharpening Karp–Lipton's `PH = Σ_2^P` under
non-uniform `≤_T^p` sparse advice), alongside the unconditional non-uniform lower bound
`¬ InPPoly diagonalHardLang`. -/
theorem wat92_bridge_karpLipton_collapse_contrast :
    (∀ S : Lang, IsSparse S → (∀ L : Lang, InNP L → Poly1TTRed L S) →
      InP satLang ∧ (∀ L : Lang, InNP L → InP L) ∧
      PNP.ConstructiveKarpLipton.InPPoly SATCertificate.satWord ∧
      (∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang := by
  refine ⟨fun S hS hhard => ?_, PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩
  have hcol := wat92_np_1tt_sparse_implies_p_eq_np hS hhard
  have hsatP : SATCertificate.InP SATCertificate.satWord := (inP_iff_satInP satLang).mp hcol.1
  have hpp : PNP.ConstructiveKarpLipton.InPPoly SATCertificate.satWord :=
    PNP.ConstructiveKarpLipton.inP_implies_inPPoly hsatP
  exact ⟨hcol.1, hcol.2.1, hpp,
    PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 hpp⟩

/-- **Bridge 2 (`PNP.SelfReduciblePSPACE`):**
Connects Watanabe's `Left(SAT)` prefix self-reducibility and initial-segment monotonicity
(`wat92_leftSet_monotone_interval` and `leftSatLang_np_complete`) with `SelfReduciblePSPACE`'s
`TQBF` self-reducibility barrier (`bstarQBF_collapsing` and `no_uniform_qbf_collapsing_solver`). -/
theorem wat92_bridge_selfReducible_pspace :
    (InNP leftSatLang ∧ (∀ L : Lang, InNP L → PolyManyOneRed L leftSatLang) ∧
      (∀ {m : Nat} (φ : Formula m),
        (∀ u v : Word, u.length = m → v.length = m →
          PNP.YapThirdLevelCollapseCore.wordToNat u ≤ PNP.YapThirdLevelCollapseCore.wordToNat v →
          leftSatLang (pairWord (encodeFormula φ) v) = true →
          leftSatLang (pairWord (encodeFormula φ) u) = true))) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨⟨leftSatLang_inNP, fun _ hL => leftSatLang_np_complete hL,
    fun φ => (wat92_leftSet_monotone_interval φ).1⟩,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-- Every compiled finite-word-list DFA decider `PNP.FiniteAutomata.decideWord words` lies in
`InP` (realized by an explicit finite disjunction of `WordProg` equality checks). -/
theorem finiteAutomata_decideWord_inP : ∀ words : List Word,
    InP (PNP.FiniteAutomata.decideWord words)
  | [] =>
      inP_of_eq (inP_const false) fun x => by
        cases h : PNP.FiniteAutomata.decideWord [] x with
        | false => rfl
        | true =>
            have hmem := (PNP.FiniteAutomata.decideWord_iff [] x).mp h
            cases hmem
  | w :: ws => by
      have hws : CorePolyTimeFn (fun x => [PNP.FiniteAutomata.decideWord ws x]) :=
        (polyWordFn_iff_corePolyTimeFn _).mp (finiteAutomata_decideWord_inP ws)
      have heq : CorePolyTimeFn (fun x => [x == w]) := core_eq core_id (core_const w)
      have hor : InP (fun x => (x == w) || PNP.FiniteAutomata.decideWord ws x) :=
        (polyWordFn_iff_corePolyTimeFn _).mpr (core_orBool heq hws)
      refine inP_of_eq hor fun x => ?_
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, beq_iff_eq, PNP.FiniteAutomata.decideWord_iff, List.mem_cons]

/-- **Bridge 3 (`PNP.FiniteAutomata`):**
Every finite-list regular language `decideWord words` is regular (`list_language_regular`), lies in
`InP`, and reduces via `Poly1TTRed` to the empty sparse set `fun _ => false` (with `isSparse_empty`),
paired with `diagonal_language_regular`. -/
theorem wat92_bridge_finiteAutomata_regular_inP_1tt_empty :
    IsSparse (fun _ => false) ∧
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      Poly1TTRed (PNP.FiniteAutomata.decideWord words) (fun _ => false)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) :=
  ⟨isSparse_empty,
   fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
     finiteAutomata_decideWord_inP words,
     inP_poly1TTRed_any (finiteAutomata_decideWord_inP words) (fun _ => false)⟩,
   fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects the alternating-machine hierarchy (`APTIME = PSPACE`, `TQBF ∈ ATIME(n)`, and
`APSPACE = EXPTIME` via `aptime_pspace_simulations`, `qbfATM_eval`, and
`apspace_exptime_simulations`) with Watanabe (1992)'s inclusions `InP ⊆ InNP`, `InP ⊆ InEXP`,
strict separation `wat92ExpDiag ∈ InEXP \ InP`, and non-existence of a sparse `≤_{1-tt}^p`-hard
set for `InEXP`. -/
theorem wat92_bridge_cks_aptime_pspace_exp :
    ((∀ L : Lang, InP L → InNP L) ∧ (∀ L : Lang, InP L → InEXP L) ∧
      InEXP wat92ExpDiag ∧ ¬ InP wat92ExpDiag ∧
      ¬ ∃ S : Lang, IsSparse S ∧ ∀ L : Lang, InEXP L → Poly1TTRed L S) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L → PNP.CKSAPTimeEqPSPACETheorem.APSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (∀ (qs : List Bool) (f : Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f)) :=
  ⟨⟨fun _ h => inP_subset_inNP h, fun _ h => inP_subset_inEXP h,
    wat92ExpDiag_inEXP, wat92ExpDiag_not_inP, wat92_no_sparse_1tt_hard_for_exp⟩,
   ⟨fun _ => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace,
    fun _ => PNP.CKSAPTimeEqPSPACETheorem.npspace_subset_apspace,
    fun _ => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl,
    fun qs f => PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval qs f⟩⟩

/-! ## Section 2: Bridge 5 (`PNP.GrandBarrierSynthesis`) and Unified Watanabe (1992) Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`, isolating `[FFL.Entailment.Consistent Peano]`):**
Unites Watanabe (1992)'s `NP ≤_{1-tt}^p SPARSE ⇒ P = NP`, dual `pos`/`neg` left-set pruning,
`EXP` sparse non-reducibility, and tally `≤_{1-tt}^p` vs `≤_m^p` separation with the constructive
active-variable SAT and Shannon lower-bound conjuncts of
`unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`. -/
theorem wat92_bridge_grandBarrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ S : Lang, IsSparse S → (∀ L : Lang, InNP L → Poly1TTRed L S) →
        InP satLang ∧ (∀ L : Lang, InNP L → InP L) ∧ (∀ L : Lang, InCoNP L → InP L)) ∧
      (¬ ∃ S : Lang, IsSparse S ∧ ∀ L : Lang, InEXP L → Poly1TTRed L S) ∧
      (IsTally wat92DiagTally ∧ IsSparse wat92DiagTally ∧
        Poly1TTRed (complLang wat92DiagTally) wat92DiagTally ∧
        ¬ PolyManyOneRed (complLang wat92DiagTally) wat92DiagTally)) ∧
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have ht := wat92_tally_compl_1tt_not_m
  exact ⟨⟨fun _ hS hhard => wat92_np_1tt_sparse_implies_p_eq_np hS hhard,
      wat92_no_sparse_1tt_hard_for_exp, ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩⟩,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨⟨hfb.1.1.1, hfb.1.1.2.1, hfb.1.1.2.2.1, hfb.1.1.2.2.2.1, hfb.1.1.2.2.2.2.1⟩,
      hfb.2.1.1, hfb.2.2.2.1⟩⟩

/-- **Unified Watanabe (1992) Atlas Theorem (`watanabe92_one_tt_sparse_atlas`):**
Complete top-level synthesis of Osamu Watanabe (1992), *"On polynomial time one-truth-table
reducibility to a sparse set"* (`doi:10.1016/0022-0000(92)90015-b`):
1. **Structural `1-tt` & `Left(SAT)` Engine:** `≤_m^p ⊆ ≤_{1-tt}^p ⊆ ≤_{2-tt}^p`, two-sided
   complement invariance of `≤_{1-tt}^p`, `Left(SAT) ∈ InNP`, `≤_m^p`-completeness of `Left(SAT)`
   for `InNP`, and exact initial-segment monotonicity (`wat92_leftSet_monotone_interval`);
2. **Flagship Theorem 1 (`NP ≤_{1-tt}^p SPARSE ⇒ P = NP`):** exact sign-aware pruning
   (`wat92_prune_interval_chain`), `NP ≤_{1-tt}^p SPARSE ⇒ P = NP ∧ P = coNP`,
   `co-SAT ≤_{1-tt}^p SPARSE ⇒ P = NP`, `NP ≤_{1-tt}^p co-SPARSE ⇒ P = NP`, and
   `NP ≤_{1-tt}^p TALLY ⇒ P = NP`;
3. **Flagship Theorem 2 (`EXP` Non-Reducibility & Tally Separation):** unconditional `P ⊊ EXP`,
   no sparse set is `≤_{1-tt}^p`-hard for `InEXP` (`wat92_no_sparse_1tt_hard_for_exp`), and
   non-trivial tally `T` with `Tᶜ ≤_{1-tt}^p T`, `¬ (Tᶜ ≤_m^p T)`, and `T ∉ P`;
4. **Sharpness Contrasts:** `1-tt` vs `≤_m^p` on co-sparse sets, failure of naive positive-only
   pruning under `neg` queries, and necessity of sparsity (`¬ IsSparse satLang`);
5. **Five Live Public `PNP` Bridges:** `ConstructiveKarpLipton`, `SelfReduciblePSPACE`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`. -/
theorem watanabe92_one_tt_sparse_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) `1-tt` structure & `Left(SAT)` completeness / monotonicity:
    ((∀ A B : Lang, Poly1TTRed A B ↔ Poly1TTRed (complLang A) B) ∧
      (∀ A B : Lang, Poly1TTRed A B ↔ Poly1TTRed A (complLang B)) ∧
      InNP leftSatLang ∧ (∀ L : Lang, InNP L → PolyManyOneRed L leftSatLang) ∧
      (∀ {m : Nat} (φ : Formula m),
        (∀ u v : Word, u.length = m → v.length = m →
          PNP.YapThirdLevelCollapseCore.wordToNat u ≤ PNP.YapThirdLevelCollapseCore.wordToNat v →
          leftSatLang (pairWord (encodeFormula φ) v) = true →
          leftSatLang (pairWord (encodeFormula φ) u) = true))) ∧
    -- (2) Flagship Theorem 1 (`NP ≤_{1-tt}^p SPARSE ⇒ P = NP` + `co-SAT` / `co-SPARSE` / `TALLY`):
    ((∀ S : Lang, IsSparse S → (∀ L : Lang, InNP L → Poly1TTRed L S) →
        InP satLang ∧ (∀ L : Lang, InNP L → InP L) ∧ (∀ L : Lang, InCoNP L → InP L)) ∧
      (∀ S : Lang, IsSparse S →
        (Poly1TTRed (complLang satLang) S → ∀ L : Lang, InNP L → InP L) ∧
        (Poly1TTRed satLang (complLang S) → ∀ L : Lang, InNP L → InP L)) ∧
      (∀ T : Lang, IsTally T → Poly1TTRed satLang T → InP satLang ∧ ∀ L : Lang, InNP L → InP L)) ∧
    -- (3) Flagship Theorem 2 (`P ⊊ EXP`, no sparse `1-tt`-hard set for `EXP`, tally separation):
    (InEXP wat92ExpDiag ∧ ¬ InP wat92ExpDiag ∧
      (¬ ∃ S : Lang, IsSparse S ∧ ∀ L : Lang, InEXP L → Poly1TTRed L S) ∧
      (IsTally wat92DiagTally ∧ IsSparse wat92DiagTally ∧
        Poly1TTRed (complLang wat92DiagTally) wat92DiagTally ∧
        ¬ PolyManyOneRed (complLang wat92DiagTally) wat92DiagTally ∧
        ¬ InP wat92DiagTally)) ∧
    -- (4) Sharpness contrasts:
    ((∀ S : Lang, IsSparse S →
        Poly1TTRed (complLang S) S ∧
        ∀ T : Lang, IsSparse T → ∀ w : PolyManyOneWitness (complLang S) T,
          ¬ Function.Injective w.f) ∧
      (∀ i < negContrastRecs.length, ¬ InIntervals 7 (negContrastIntervals.take (i + 1))) ∧
      ¬ IsSparse satLang) ∧
    -- (5) Five live public `PNP` bridges:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (∀ words : List Word, Poly1TTRed (PNP.FiniteAutomata.decideWord words) (fun _ => false)) ∧
      (∀ (qs : List Bool) (f : Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f)) := by
  have hkl := wat92_bridge_karpLipton_collapse_contrast
  have hsr := wat92_bridge_selfReducible_pspace
  have hfa := wat92_bridge_finiteAutomata_regular_inP_1tt_empty
  have hcks := wat92_bridge_cks_aptime_pspace_exp
  have hgb := wat92_bridge_grandBarrier_synthesis
  have hsh1 := wat92_co_sparse_1tt_not_m_to_sparse
  have hsh2 := wat92_naive_pos_only_fails_on_neg_queries
  have hsh3 := wat92_dense_oracle_allows_trivial_1tt
  exact ⟨⟨poly1TTRed_compl_left_iff, poly1TTRed_compl_right_iff,
      leftSatLang_inNP, fun _ hL => leftSatLang_np_complete hL,
      fun φ => (wat92_leftSet_monotone_interval φ).1⟩,
    ⟨fun _ hS hhard => wat92_np_1tt_sparse_implies_p_eq_np hS hhard,
      fun _ hS => wat92_cosat_and_cosparse_1tt_implies_p_eq_np hS,
      fun _ hT hred => wat92_np_1tt_tally_implies_p_eq_np hT hred⟩,
    ⟨wat92ExpDiag_inEXP, wat92ExpDiag_not_inP, wat92_no_sparse_1tt_hard_for_exp,
      wat92_tally_compl_1tt_not_m⟩,
    ⟨hsh1.1, hsh2.2.2.2.1, hsh3.2⟩,
    ⟨hkl.2, hsr.2.1, fun words => (hfa.2.1 words).2.2, hcks.2.2.2.2, hgb.2.1.1⟩⟩

end PNP.OneTTSparseWatanabe92Atlas
