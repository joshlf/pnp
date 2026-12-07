/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DF98SharpnessAndWitnessTheorem
import PNP.UniformSATRefuter
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Downey–Fortnow (1998/2003) Atlas: Uniformly Hard Languages

This capstone module unifies the full formalization of Rodney Downey and Lance Fortnow,
*"Uniformly hard languages"*, *Theoretical Computer Science* **298**(2):303–315 (2003),
`doi:10.1016/s0304-3975(02)00810-1` (13th Annual IEEE Conference on Computational Complexity,
CCC '98, pp. 228–234, `doi:10.1109/ccc.1998.694610`), and bridges it across five live public
`PNP` modules:

1. **Bridge 1 (`PNP.UniformSATRefuter`, `df98_bridge_uniformSATRefuter`):**
   Connects Downey–Fortnow's recursive vs. polynomial-time uniform witness finders for `CNF-SAT`
   (`df98_sat_uniformly_hard_via_self_reducibility`, `df98_p_ne_np_implies_sat_effectively_refutable`,
   `df98_p_finder_for_sat_implies_refuter_and_p_printable`) and the `P`-finder vs. recursive-finder
   separation in `E ⊆ EXP` (`df98_exists_non_p_uniformly_hard_in_exp_not_in_p`) directly with
   Gutfreund–Shaltiel–Ta-Shma uniform self-reduction refuters (`not_inP_satWord_iff_gst_refuter`,
   `not_inP_iff_uniform_self_reduction_refuter`, `alwaysTrueCand_agrees_on_own_defect_formula`).
2. **Bridge 2 (`PNP.SelfReduciblePSPACE`, `df98_bridge_selfReducible_pspace`):**
   Connects downward self-reducibility of `CNF-SAT` (`cnfLocalCheck_all_iff_correct`,
   `prefixSearch_dichotomy`, `df98_p_ne_np_implies_sat_effectively_refutable`, and the sharpness
   contrast `df98_non_self_reducible_no_local_check`) with `SelfReduciblePSPACE`'s `TQBF` collapsing
   oracle uniformity barrier (`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`).
3. **Bridge 3 (`PNP.FiniteAutomata`, `df98_bridge_finiteAutomata_regular_no_witness_finder`):**
   Proves substantively that every compiled finite-list DFA decider `decideWord words` belongs to
   `InP` and therefore admits **neither** a recursive witness finder (`¬ IsRecUniformlyHard`) nor a
   polynomial-time witness finder (`¬ IsPUniformlyHard`), alongside `list_language_regular` and
   `diagonal_language_regular`.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`, `df98_bridge_cks_aptime_pspace_exp`):**
   Connects the `InP ⊆ InNP ⊆ InEXP` inclusion chain and Downey–Fortnow's explicit `E ⊆ EXP`
   witnesses (`uHard` and `delayedDiagLang`) with the alternating-machine hierarchy
   (`P ⊆ NP ⊆ PSPACE = APTIME ⊆ APSPACE = EXPTIME` via `pspace_subset_npspace`,
   `npspace_subset_apspace`, `aptime_compl`, and `qbfATM_eval`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`, `df98_bridge_grandBarrier_synthesis`):**
   Unites Downey–Fortnow's `SAT` recursive-uniform-hardness equivalence (`¬ InP satCNFLang ↔
   IsRecUniformlyHard satCNFLang`), `NP` uniform-hardness equivalence, and `P`-finder separation in
   `E ⊆ EXP` with the constructive active-variable SAT and Shannon lower-bound conjuncts of
   `unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`
   (isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge
   and the unified atlas).
6. **Unified Downey–Fortnow (1998/2003) Atlas (`downeyFortnow03_uniformly_hard_atlas`):**
   Packages all three flagship theorems, Balcázar–Schöning complexity-core foundations, all four
   sharpness contrasts, all four kernel-checked `decide` witnesses, and all five public `PNP`
   bridges into one top-level theorem.
-/

set_option autoImplicit false

namespace PNP.UniformlyHardDowneyFortnow03Atlas

open PNP.FiniteSearch
open PNP.DF98UniformHardnessAndTallyModelCore
open PNP.DF98UniformHardnessEquivAndSeparationCore
open PNP.DF98SharpnessAndWitnessTheorem

/-! ## Section 1: Live Public `PNP` Bridges (Bridges 1–4, `Peano`-Free) -/

/-- **Bridge 1 (`PNP.UniformSATRefuter`):**
Connects Downey–Fortnow's `SAT` recursive uniform-hardness equivalence, effective local-defect
refuter (`HasRecLocalDefectFinder`), `P`-uniform refuter / `P`-printability implication, and
unconditional `P`-finder vs. recursive-finder separation in `E ⊆ EXP` directly with
Gutfreund–Shaltiel–Ta-Shma uniform self-reduction refuters (`not_inP_satWord_iff_gst_refuter`,
`not_inP_iff_uniform_self_reduction_refuter`, and `alwaysTrueCand_agrees_on_own_defect_formula`). -/
theorem df98_bridge_uniformSATRefuter :
    ((¬ InP satCNFLang ↔ IsRecUniformlyHard satCNFLang) ∧
      (¬ InP satCNFLang → HasRecLocalDefectFinder) ∧
      (IsPInfUniformlyHard satCNFLang →
        HasPRefuter satCNFLang ∧ ∀ M : Lang, InP M → HasPPrintableHardInstances M satCNFLang) ∧
      (∃ L : Lang, IsTally L ∧ InE L ∧ InEXP L ∧ ¬ InP L ∧
        IsRecUniformlyHard L ∧ IsRecInfUniformlyHard L ∧ ¬ IsPUniformlyHard L)) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord ↔
        ∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (PNP.SATCertificate.satWord y)) ∧
      (¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord ↔
        ∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          y.length ≤ (PNP.UniformSATRefuter.defectFormulaWord w m).length ∧
            PNP.CodedClockedFamily.run w y ≠
              some (PNP.SATCertificate.satWord y)) ∧
      (let Ψ := PNP.UniformSATRefuter.defectFormulaWord PNP.UniformSATRefuter.alwaysTrueCand 0
       PNP.UniformSATRefuter.hasLocalDefect PNP.UniformSATRefuter.alwaysTrueCand [] = true ∧
         PNP.SATCertificate.satWord Ψ = true ∧
         PNP.CodedClockedFamily.run PNP.UniformSATRefuter.alwaysTrueCand Ψ =
           some (PNP.SATCertificate.satWord Ψ))) :=
  ⟨⟨df98_sat_uniformly_hard_via_self_reducibility,
    df98_p_ne_np_implies_sat_effectively_refutable,
    df98_p_finder_for_sat_implies_refuter_and_p_printable,
    df98_exists_non_p_uniformly_hard_in_exp_not_in_p⟩,
   ⟨PNP.UniformSATRefuter.not_inP_satWord_iff_gst_refuter,
    PNP.UniformSATRefuter.not_inP_iff_uniform_self_reduction_refuter,
    PNP.UniformSATRefuter.alwaysTrueCand_agrees_on_own_defect_formula⟩⟩

/-- **Bridge 2 (`PNP.SelfReduciblePSPACE`):**
Connects Downey–Fortnow's downward self-reducibility characterization of `CNF-SAT`
(`cnfLocalCheck_all_iff_correct`, `prefixSearch_dichotomy`,
`df98_p_ne_np_implies_sat_effectively_refutable`, and the non-self-reducible sharpness contrast)
with `SelfReduciblePSPACE`'s `TQBF` collapsing oracle uniformity barrier (`bstarQBF_collapsing`
and `no_uniform_qbf_collapsing_solver`). -/
theorem df98_bridge_selfReducible_pspace :
    ((∀ M : Word → Bool,
        (∀ φ : CNFFormula, cnfLocalCheck M φ = true) ↔
          (∀ φ : CNFFormula, M (encodeCNF φ) = satCNF φ)) ∧
      (∀ (M : Word → Bool) (φ : CNFFormula), M (encodeCNF φ) = true →
        (∃ a : Word, prefixSearch M φ.numVars φ = some a ∧
            a.length = φ.numVars ∧ evalCNF φ a = true) ∨
          (∃ ψ : CNFFormula, ψ.numVars ≤ φ.numVars ∧ cnfLocalCheck M ψ = false)) ∧
      (¬ InP satCNFLang → HasRecLocalDefectFinder) ∧
      (∃ L : Lang, IsTally L ∧ ¬ InP L ∧ ¬ IsRecUniformlyHard L)) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨⟨cnfLocalCheck_all_iff_correct,
    fun M φ hM => prefixSearch_dichotomy M φ hM,
    df98_p_ne_np_implies_sat_effectively_refutable,
    df98_non_self_reducible_no_local_check.2⟩,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-- Every compiled finite-word-list DFA decider `PNP.FiniteAutomata.decideWord words` belongs to
`InP` (realized by `inP_mem_list words`). -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  have heq : PNP.FiniteAutomata.decideWord words = fun x => words.contains x := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [PNP.FiniteAutomata.decideWord_iff, List.contains_eq_mem, decide_eq_true_eq]
  rw [heq]
  exact inP_mem_list words

/-- **Bridge 3 (`PNP.FiniteAutomata`):**
Every finite-list regular language `decideWord words` is regular (`list_language_regular`), lies in
`InP`, and therefore admits **no** recursive witness finder (`¬ IsRecUniformlyHard`) and **no**
polynomial-time witness finder (`¬ IsPUniformlyHard`), paired with `diagonal_language_regular`. -/
theorem df98_bridge_finiteAutomata_regular_no_witness_finder :
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      ¬ IsRecUniformlyHard (PNP.FiniteAutomata.decideWord words) ∧
      ¬ IsPUniformlyHard (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} :
        Language Bool)) :=
  ⟨fun words =>
    let hP := finiteAutomata_decideWord_inP words
    ⟨PNP.FiniteAutomata.list_language_regular words, hP,
      fun hRec => isRecUniformlyHard_not_inP hRec hP,
      fun hPoly => isPUniformlyHard_not_inP hPoly hP⟩,
   fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects the inclusion chain `InP ⊆ InNP ⊆ InEXP`, `InE ⊆ InEXP`, and Downey–Fortnow's explicit
`E ⊆ EXP` witnesses (`uHard` with `IsPInfUniformlyHard uHard` and `delayedDiagLang` with
`IsRecInfUniformlyHard delayedDiagLang ∧ ¬ IsPUniformlyHard delayedDiagLang`) with the
alternating-machine hierarchy (`PSPACE ⊆ NPSPACE ⊆ APSPACE`, `APTIME` complement closure, and
`qbfATM_eval`). -/
theorem df98_bridge_cks_aptime_pspace_exp :
    ((∀ L : Lang, InP L → InNP L) ∧
      (∀ L : Lang, InNP L → InEXP L) ∧
      (∀ L : Lang, InE L → InEXP L) ∧
      InE uHard ∧ InEXP uHard ∧ IsPInfUniformlyHard uHard ∧
      InE delayedDiagLang ∧ InEXP delayedDiagLang ∧ ¬ InP delayedDiagLang ∧
      IsRecInfUniformlyHard delayedDiagLang ∧ ¬ IsPUniformlyHard delayedDiagLang) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L → PNP.CKSAPTimeEqPSPACETheorem.APSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (∀ (qs : List Bool) (f : Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f)) :=
  ⟨⟨fun _ h => inP_sub_inNP h, fun _ h => inNP_sub_inEXP h, fun _ h => inE_sub_inEXP h,
    uHard_inE, uHard_inEXP, df98_uniform_hard_infinitely_many_lengths,
    delayedDiagLang_inE, delayedDiagLang_inEXP, delayedDiagLang_not_inP,
    delayedDiagLang_rec_inf_uniformly_hard, delayedDiagLang_not_p_uniformly_hard⟩,
   ⟨fun _ => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace,
    fun _ => PNP.CKSAPTimeEqPSPACETheorem.npspace_subset_apspace,
    fun _ => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl,
    fun qs f => PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval qs f⟩⟩

/-! ## Section 2: Bridge 5 (`PNP.GrandBarrierSynthesis`) & Unified Downey–Fortnow (1998/2003) Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`, isolating `[FFL.Entailment.Consistent Peano]`):**
Unites Downey–Fortnow's `SAT` recursive-uniform-hardness equivalence, `NP` uniform-hardness
equivalence (`P ≠ NP`), unconditional `P`-uniformly hard `uHard ∈ E ⊆ EXP`, and `P`-finder vs.
recursive-finder separation in `E ⊆ EXP` with the constructive active-variable SAT and Shannon
lower-bound conjuncts of `unconditional_constructive_separations_choice_free` and the relativization,
natural-proofs, and Williams algorithmic barrier conjuncts of
`four_barrier_and_escape_route_synthesis`. -/
theorem df98_bridge_grandBarrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((¬ InP satCNFLang ↔ IsRecUniformlyHard satCNFLang) ∧
      ((∃ L : Lang, InNP L ∧ IsRecUniformlyHard L) ↔ (∃ A : Lang, InNP A ∧ ¬ InP A)) ∧
      (∃ L : Lang, InE L ∧ InEXP L ∧ IsPUniformlyHard L ∧ IsPInfUniformlyHard L ∧ ¬ IsPBiImmune L) ∧
      (∃ L : Lang, IsTally L ∧ InE L ∧ InEXP L ∧ ¬ InP L ∧
        IsRecUniformlyHard L ∧ IsRecInfUniformlyHard L ∧ ¬ IsPUniformlyHard L)) ∧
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
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨df98_sat_uniformly_hard_via_self_reducibility,
      df98_np_has_uniformly_hard_iff_p_ne_np,
      df98_exists_uniformly_hard_in_exp,
      df98_exists_non_p_uniformly_hard_in_exp_not_in_p⟩,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨⟨hfb.1.1.1, hfb.1.1.2.1, hfb.1.1.2.2.1, hfb.1.1.2.2.2.1, hfb.1.1.2.2.2.2.1⟩,
      hfb.2.1.1, hfb.2.2.2.1⟩⟩

/-- **Unified Downey–Fortnow (1998/2003) Atlas Theorem (`downeyFortnow03_uniformly_hard_atlas`):**
Complete top-level synthesis of Rodney Downey and Lance Fortnow (1998/2003), *"Uniformly hard
languages"*, *Theoretical Computer Science* **298**(2):303–315 (`doi:10.1016/s0304-3975(02)00810-1`;
CCC '98, `doi:10.1109/ccc.1998.694610`):
1. **Model & Complexity-Core Foundations:** uniform-hardness hierarchy (`IsPInfUniformlyHard →
   IsPUniformlyHard → IsRecUniformlyHard → ¬ InP`) and Balcázar–Schöning universal `P`-complexity
   core characterization (`bs85_p_bi_immune_iff_univ_complexity_core`);
2. **Flagship Theorem 1 (`U_hard ∈ E ⊆ EXP`):** explicit `uHard ∈ E ⊆ EXP` that is `P`-uniformly
   hard across infinitely many lengths yet not `P`-bi-immune (`df98_exists_uniformly_hard_in_exp`);
3. **Flagship Theorem 2 (`NP` Equivalence & Self-Reducible `SAT`):**
   `(∃ L ∈ NP, IsRecUniformlyHard L) ↔ P ≠ NP`, `¬ InP satCNFLang ↔ IsRecUniformlyHard satCNFLang`,
   effective local-defect refuter (`df98_p_ne_np_implies_sat_effectively_refutable`), and
   `IsPInfUniformlyHard satCNFLang → HasPRefuter ∧ P-printable hard instances`;
4. **Flagship Theorem 3 (`P`-Finder vs. Recursive-Finder Separation in `E ⊆ EXP`):**
   explicit tally `delayedDiagLang ∈ E ⊆ EXP` outside `P` that is `IsRecInfUniformlyHard` yet
   `¬ IsPUniformlyHard` (`df98_exists_non_p_uniformly_hard_in_exp_not_in_p`);
5. **Sharpness Contrasts & Four Executable `decide` Witnesses:** non-self-reducible/non-computable
   sharpness (`df98_non_self_reducible_no_local_check`), finite-patch invariance
   (`df98_finite_diff_preserves_rec_uniform_hard`), and all four kernel-checked `decide` witnesses;
6. **Five Live Public `PNP` Bridges:** `UniformSATRefuter`, `SelfReduciblePSPACE`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`. -/
theorem downeyFortnow03_uniformly_hard_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Uniform-hardness hierarchy & Balcázar–Schöning complexity-core characterization:
    ((∀ L : Lang, IsPInfUniformlyHard L → IsPUniformlyHard L) ∧
      (∀ L : Lang, IsPUniformlyHard L → IsRecUniformlyHard L) ∧
      (∀ L : Lang, IsRecUniformlyHard L → ¬ InP L) ∧
      (∀ L : Lang, IsInfiniteLang L → IsInfiniteLang (complLang L) →
        (IsPBiImmune L ↔ IsPComplexityCore L (fun _ => true)))) ∧
    -- (2) Flagship Theorem 1 (`uHard ∈ E ⊆ EXP` `P`-uniformly hard, not `P`-bi-immune):
    (∃ L : Lang, InE L ∧ InEXP L ∧ IsPUniformlyHard L ∧ IsPInfUniformlyHard L ∧ ¬ IsPBiImmune L) ∧
    -- (3) Flagship Theorem 2 (`NP` equivalence, `SAT` self-reducibility, local refuter, `P`-refuter):
    (((∃ L : Lang, InNP L ∧ IsRecUniformlyHard L) ↔ (∃ A : Lang, InNP A ∧ ¬ InP A)) ∧
      ((∃ L : Lang, InNP L ∧ IsRecInfUniformlyHard L) ↔ (∃ A : Lang, InNP A ∧ ¬ InP A)) ∧
      (¬ InP satCNFLang ↔ IsRecUniformlyHard satCNFLang) ∧
      (¬ InP satCNFLang → HasRecLocalDefectFinder) ∧
      (IsPInfUniformlyHard satCNFLang →
        HasPRefuter satCNFLang ∧ ∀ M : Lang, InP M → HasPPrintableHardInstances M satCNFLang)) ∧
    -- (4) Flagship Theorem 3 (`delayedDiagLang ∈ E ⊆ EXP` tally separation of `P` vs. recursive finders):
    (∃ L : Lang, IsTally L ∧ InE L ∧ InEXP L ∧ ¬ InP L ∧
      IsRecUniformlyHard L ∧ IsRecInfUniformlyHard L ∧ ¬ IsPUniformlyHard L) ∧
    -- (5) Sharpness contrasts & four executable kernel `decide` witnesses:
    ((∃ L : Lang, IsTally L ∧ ¬ InP L ∧ ¬ IsRecUniformlyHard L) ∧
      (∀ (A B : Lang) (N₀ : Nat), (∀ x : Word, N₀ ≤ x.length → A x = B x) →
        (IsRecInfUniformlyHard A → IsRecInfUniformlyHard B ∧ IsRecUniformlyHard B) ∧
        (IsPInfUniformlyHard A → IsPInfUniformlyHard B ∧ IsPUniformlyHard B)) ∧
      (satCNF witnessPhiSat = true ∧ satCNF witnessPhiUnsat = false ∧
        cnfLocalCheck (fun _ => false) (restrictCNF true witnessPhiSat) = false ∧
        cnfLocalCheck (fun _ => true) (restrictCNF false witnessPhiUnsat) = false) ∧
      (∀ i : Fin 3, ruleFin8 i (witnessFinderFin8 i) ≠ uHardFin8 (witnessFinderFin8 i)) ∧
      (tableFin8 candFinderFin8 = delayedFin8 candFinderFin8 ∧
        tableFin8 ⟨6, by omega⟩ ≠ delayedFin8 ⟨6, by omega⟩) ∧
      (∀ m : Fin 5, m.val ≤ (shiftedWitnessFin8 m).val ∧
        false ≠ baseLangFin8 (shiftedWitnessFin8 m) ∧
        false ≠ patchedLangFin8 (shiftedWitnessFin8 m))) ∧
    -- (6) Five live public `PNP` bridges:
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord ↔
        ∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (PNP.SATCertificate.satWord y)) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (∀ words : List Word,
        InP (PNP.FiniteAutomata.decideWord words) ∧
        ¬ IsRecUniformlyHard (PNP.FiniteAutomata.decideWord words)) ∧
      (∀ (qs : List Bool) (f : Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f)) := by
  have husr := df98_bridge_uniformSATRefuter
  have hsr := df98_bridge_selfReducible_pspace
  have hfa := df98_bridge_finiteAutomata_regular_no_witness_finder
  have hcks := df98_bridge_cks_aptime_pspace_exp
  have hgb := df98_bridge_grandBarrier_synthesis
  have hw1 := cnf_local_check_catches_broken_heuristics_decide
  have hw4 := finite_patch_invariance_past_threshold_decide
  exact ⟨⟨fun _ => isPInfUniformlyHard_implies_p,
      fun _ => isPUniformlyHard_implies_rec,
      fun _ => isRecUniformlyHard_not_inP,
      fun _ hI hC => bs85_p_bi_immune_iff_univ_complexity_core hI hC⟩,
    df98_exists_uniformly_hard_in_exp,
    ⟨df98_np_has_uniformly_hard_iff_p_ne_np,
      df98_np_has_inf_uniformly_hard_iff_p_ne_np,
      df98_sat_uniformly_hard_via_self_reducibility,
      df98_p_ne_np_implies_sat_effectively_refutable,
      df98_p_finder_for_sat_implies_refuter_and_p_printable⟩,
    df98_exists_non_p_uniformly_hard_in_exp_not_in_p,
    ⟨df98_non_self_reducible_no_local_check.2,
      fun _ _ N₀ hAg => df98_finite_diff_preserves_rec_uniform_hard N₀ hAg,
      ⟨hw1.1, hw1.2.1, hw1.2.2.1, hw1.2.2.2.1⟩,
      witnessFinder_defeats_three_rules_fin8_decide,
      delayed_stage_kills_one_step_finder_fin8_decide,
      hw4.2⟩,
    ⟨husr.2.1,
      hsr.2.1,
      fun words => ⟨(hfa.1 words).2.1, (hfa.1 words).2.2.1⟩,
      hcks.2.2.2.2,
      hgb.2.1.1⟩⟩

end PNP.UniformlyHardDowneyFortnow03Atlas
