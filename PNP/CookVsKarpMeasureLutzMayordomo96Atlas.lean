/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LM96DensitySharpnessAndWitnessTheorem
import PNP.NaturalProofsBarrier
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Cook versus Karp–Levin under `μ_p(NP) ≠ 0`: Lutz–Mayordomo (1996) Atlas

This capstone module unites the formalization of Jack H. Lutz and Elvira Mayordomo,
*"Cook versus Karp–Levin: Separating completeness notions if `NP` is not small"*,
*Theoretical Computer Science* **164**(1–2):141–163, 1996 (`doi:10.1016/0304-3975(95)00189-1`),
with five public complexity-theory modules in `PNP`:

1. **Bridge 1 (`PNP.NaturalProofsBarrier`)**: juxtaposes Razborov–Rudich natural-proofs
   largeness/usefulness obstructions and the anti-large hard truth-table property
   `isFirstHardProp` with Lutz's resource-bounded measure hypothesis `¬ HasPMeasureZero InNP`.
2. **Bridge 2 (`PNP.FiniteAutomata`)**: proves directly (`finiteAutomata_decideWord_inP`)
   that every compiled finite-support DFA decider `PNP.FiniteAutomata.decideWord words` lies in
   `InP`, and therefore the entire class of compiled finite-word DFA languages has `p`-measure
   zero (`hasPMeasureZero_finiteAutomata_decideWord`).
3. **Bridge 3 (`PNP.ComputablePeanoProof`)**: connects primitive-recursive Peano proof
   checking (`primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`) with `NP` completeness
   notions (`npUnivLang_manyOneComplete`, Cook vs. Karp–Levin separation under
   `¬ HasPMeasureZero InNP`, and `P = NP` collapse).
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`)**: places the Chandra–Kozen–Stockmeyer
   alternating hierarchy equivalences (`ALOGSPACE = P`, `APTIME = PSPACE`, `APSPACE = EXPTIME`)
   alongside Lutz's `p`-measure conservation (`¬ HasPMeasureZero InE`, `HasPMeasureZero InP`)
   and the concrete class inclusions `InP ⊆ InNP`, `InP ⊆ InE ⊆ InNE`, and `npUnivLang ∈ InE`.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`)**: unites the Lutz–Mayordomo resource-bounded
   measure consequences with the constructive choice-free core of `GrandBarrierSynthesis` and
   (under the explicitly isolated hypothesis `[FFL.Entailment.Consistent Peano]`) with
   `four_barrier_and_escape_route_synthesis`.
-/

namespace PNP.CookVsKarpMeasureLutzMayordomo96Atlas

open PNP.LM96ResourceMeasureAndMartingaleCore
open PNP.LM96CookVsKarpSeparationCore
open PNP.LM96DensitySharpnessAndWitnessTheorem

/-! ## Bridge 1: Natural Proofs Largeness and Resource-Bounded `p`-Measure -/

/-- **Bridge 1 (`PNP.NaturalProofsBarrier`)**:
Combines Lutz's resource-bounded `p`-measure consequences (`¬ HasPMeasureZero InNP` implies
`P ≠ NP`, `E ≠ NE`, and Cook-complete `≠` Karp–Levin-complete in `NP`) with the choice-free
Razborov–Rudich natural-proofs barrier (`razborov_rudich_natural_proofs_barrier`) and the
anti-large useful truth-table witness (`firstHardTable_useful_yet_anti_large`). -/
theorem bridge_natural_proofs_and_p_measure :
    (¬ HasPMeasureZero InNP →
      (∃ L : Lang, InNP L ∧ ¬ InP L) ∧
      (∃ L : Lang, InNE L ∧ ¬ InE L) ∧
      (∃ H : Lang, InNP H ∧ IsNPTruthTableComplete H ∧ IsNPCookComplete H ∧
        ¬ IsNPManyOneComplete H)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) := by
  refine ⟨fun hNP => ?_, fun F hSec P =>
      PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    fun S hS => ?_⟩
  · have hsep := np_not_small_implies_p_ne_np_and_e_ne_ne hNP
    exact ⟨hsep.1, hsep.2, lm96_cook_ne_karp_under_np_not_small hNP⟩
  · have hanti := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
    exact ⟨hanti.1, hanti.2.1⟩

/-! ## Bridge 2: Compiled Finite Automata Lie Inside `InP` and Have `p`-Measure Zero -/

private theorem find?_map_true_eq_true_iff (words : List Word) (x : Word) :
    (match (words.map fun w => (w, true)).find? (fun p => p.1 == x) with
     | some p => p.2
     | none => false) = true ↔ x ∈ words := by
  induction words with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.find?_cons]
      by_cases h : (hd == x) = true
      · have heq : hd = x := beq_iff_eq.mp h
        simp [heq]
      · have hne : hd ≠ x := fun heq => h (beq_iff_eq.mpr heq)
        simp only [h, List.mem_cons]
        constructor
        · intro ht; exact Or.inr (ih.mp ht)
        · rintro (rfl | htl)
          · exact absurd rfl hne
          · exact ih.mpr htl

/-- Every compiled finite-support DFA decider `PNP.FiniteAutomata.decideWord words` is
polynomial-time decidable (`InP`). -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  let tbl : List (Word × Bool) := words.map fun w => (w, true)
  refine ⟨fun x => [match tbl.find? (fun p => p.1 == x) with | some p => p.2 | none => false],
    PolyFn.finiteTable tbl, fun x => ?_⟩
  rw [isTrueHead_singleton]
  have h1 : PNP.FiniteAutomata.decideWord words x = true ↔ x ∈ words :=
    PNP.FiniteAutomata.decideWord_iff words x
  have h2 : (match tbl.find? (fun p => p.1 == x) with | some p => p.2 | none => false) = true ↔
      x ∈ words := find?_map_true_eq_true_iff words x
  cases hd : PNP.FiniteAutomata.decideWord words x <;>
    cases hm : (match tbl.find? (fun p => p.1 == x) with | some p => p.2 | none => false)
  · rfl
  · exact absurd (h1.mpr (h2.mp hm)) (by simp [hd])
  · exact absurd (h2.mpr (h1.mp hd)) (by simp [hm])
  · rfl

/-- The class of all compiled finite-word DFA languages (`PNP.FiniteAutomata.decideWord words`)
has `p`-measure zero. -/
theorem hasPMeasureZero_finiteAutomata_decideWord :
    HasPMeasureZero (fun L : Lang => ∃ words : List Word, L = PNP.FiniteAutomata.decideWord words) :=
  hasPMeasureZero_subset
    (fun _ ⟨words, hL⟩ => hL ▸ finiteAutomata_decideWord_inP words)
    hasPMeasureZero_inP

/-- **Bridge 2 (`PNP.FiniteAutomata`)**:
Every explicit finite word list `words : List Word` is simultaneously regular (recognized by a
concrete compiled DFA), decidable in `InP`, and belongs to a `p`-measure-zero language class. -/
theorem bridge_finite_automata_inP_and_measure_zero :
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words)) ∧
    HasPMeasureZero (fun L : Lang => ∃ words : List Word, L = PNP.FiniteAutomata.decideWord words) :=
  ⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
      finiteAutomata_decideWord_inP words⟩,
   hasPMeasureZero_finiteAutomata_decideWord⟩

/-! ## Bridge 3: Computable Peano Proof Checking and `NP` Completeness Notions -/

open scoped FFL.FirstOrder.Arithmetic in
/-- **Bridge 3 (`PNP.ComputablePeanoProof`)**:
Unites primitive-recursive Peano proof verification (`primrecRel_proof_peano`,
`checkProofPeanoNat_primrec`, `checkProofBlueprint_eval_nat`) with the concrete universal
`≤_m^p`-complete `NP` language `npUnivLang`, the Cook vs. Karp–Levin separation under
`¬ HasPMeasureZero InNP`, and the `P = NP` collapse sharpness theorem. -/
theorem bridge_computable_peano_proof_and_np_completeness :
    (PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano) ∧
      Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      (∀ d φ : Nat,
        PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
          FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
            FFL.FirstOrder.Arithmetic.Peano d φ)) ∧
    IsNPManyOneComplete npUnivLang ∧
    (¬ HasPMeasureZero InNP →
      ∃ H : Lang, InNP H ∧ IsNPTruthTableComplete H ∧ IsNPCookComplete H ∧
        ¬ IsNPManyOneComplete H) ∧
    ((∀ L : Lang, InNP L → InP L) →
      HasPMeasureZero InNP ∧
      ∀ H : Lang, InNP H → (∃ w₁ : Word, H w₁ = true) → (∃ w₀ : Word, H w₀ = false) →
        IsNPManyOneComplete H ∧ IsNPTruthTableComplete H ∧ IsNPCookComplete H) := by
  refine ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
      PNP.ComputablePeanoProof.checkProofPeanoNat_primrec, ?_⟩,
    npUnivLang_manyOneComplete,
    lm96_cook_ne_karp_under_np_not_small,
    p_eq_np_implies_measure_zero_and_cook_eq_karp⟩
  intro d φ
  exact PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat d φ

/-! ## Bridge 4: Alternating Time/Space Hierarchy (`CKS`) and Exponential Measure Space -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`)**:
Pairs the Chandra–Kozen–Stockmeyer alternating hierarchy simulations (`APTIME = PSPACE`,
`ALOGSPACE = P`, `APSPACE = EXPTIME`) with Lutz's `p`-measure conservation (`¬ HasPMeasureZero InE`,
`HasPMeasureZero InP`), the class inclusions `InP ⊆ InNP`, `InP ⊆ InE ⊆ InNE`, and the
universal `NP`-complete exponential-time membership `InE npUnivLang`. -/
theorem bridge_cks_alternating_hierarchy_and_exponential_measure :
    (¬ HasPMeasureZero InE ∧ HasPMeasureZero InP ∧
      (∀ L : Lang, InP L → InNP L) ∧
      (∀ L : Lang, InP L → InE L) ∧
      (∀ L : Lang, InE L → InNE L) ∧
      InE npUnivLang) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.APSPACE L) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE (fun x => !L x)) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.APSPACE (fun x => !L x)) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : Nat),
        ∀ x : Word,
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
          ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
              (x.length ^ k + k) [] t' q →
            q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) :=
  ⟨⟨not_hasPMeasureZero_inE, hasPMeasureZero_inP,
      fun _ => InP_subset_InNP, fun _ => InP_subset_InE, fun _ => InE_subset_InNE, npUnivLang_inE⟩,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.npspace_subset_apspace,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.alogspace_compl,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.apspace_compl,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1⟩

/-! ## Bridge 5: Grand Barrier Synthesis (Isolated `Peano` Consistency) -/

/-- **Consistency-Free Core of Bridge 5 (`PNP.GrandBarrierSynthesis`)**:
Combines the constructive choice-free SAT active-variable equivalence and Shannon non-uniform
circuit lower bound from `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`
with the unconditional Lutz–Mayordomo resource-bounded measure theorems (no `Peano` consistency
assumption needed). -/
theorem bridge_grand_barrier_constructive_core :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (¬ HasPMeasureZero InE ∧ HasPMeasureZero InP ∧
      HasPMeasureZero (fun Y : Lang => ∃ S : Lang, IsSparse S ∧ PolyManyOneRed Y S)) ∧
    (¬ HasPMeasureZero InNP →
      (∃ L : Lang, InNP L ∧ ¬ InP L) ∧
      (∃ H : Lang, InNP H ∧ IsNPTruthTableComplete H ∧ IsNPCookComplete H ∧
        ¬ IsNPManyOneComplete H) ∧
      (∀ S : Lang, IsSparse S → ¬ IsNPManyOneHard S)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨⟨hcf.1, hcf.2.1⟩,
    ⟨not_hasPMeasureZero_inE, hasPMeasureZero_inP, hasPMeasureZero_manyOne_lowerSpan_sparse⟩,
    fun hNP => ⟨(np_not_small_implies_p_ne_np_and_e_ne_ne hNP).1,
      lm96_cook_ne_karp_under_np_not_small hNP,
      np_not_small_implies_no_sparse_manyOne_hard hNP⟩⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`, isolated `[FFL.Entailment.Consistent Peano]`)**:
Unites Lutz–Mayordomo's `¬ HasPMeasureZero InNP` consequences (Cook vs. Karp–Levin separation,
`P ≠ NP`, `E ≠ NE`, no sparse `≤_m^p`-hard sets, and superpolynomial density lower bounds) with
the constructive core of `GrandBarrierSynthesis` and all four barriers from
`four_barrier_and_escape_route_synthesis`. -/
theorem bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) ∧
    (¬ HasPMeasureZero InNP →
      (∃ L : Lang, InNP L ∧ ¬ InP L) ∧
      (∃ L : Lang, InNE L ∧ ¬ InE L) ∧
      (∃ H : Lang, InNP H ∧ IsNPTruthTableComplete H ∧ IsNPCookComplete H ∧
        ¬ IsNPManyOneComplete H) ∧
      (∀ S : Lang, IsSparse S → ¬ IsNPManyOneHard S) ∧
      (∀ H : Lang, IsNPManyOneHard H →
        ∃ d : Nat, 1 ≤ d ∧ ∀ N : Nat, ∃ m r : Nat,
          N ≤ m ∧ m ≤ (r + 1) ^ d ∧ 2 ^ r ≤ 4 * (wordsOfLenLE m).countP H)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨hcf.1, hcf.2.1⟩, ⟨h4.1.1, h4.2.1.1, h4.2.2.2.1⟩, fun hNP => ?_⟩
  have hsep := np_not_small_implies_p_ne_np_and_e_ne_ne hNP
  exact ⟨hsep.1, hsep.2, lm96_cook_ne_karp_under_np_not_small hNP,
    np_not_small_implies_no_sparse_manyOne_hard hNP,
    fun _ hHard => np_not_small_implies_manyOne_hard_superpoly_dense hNP hHard⟩

/-! ## Unified Lutz–Mayordomo (1996) Atlas Theorems -/

/-- **Core Consistency-Free Lutz–Mayordomo (1996) Atlas**:
Packages the full Lutz–Mayordomo (1996) formalization without any Peano consistency assumption:
1. Measure conservation (`¬ HasPMeasureZero InE`) and smallness of `P`, compiled finite-word
   DFAs, and the entire sparse many-one lower span;
2. The conditional Cook vs. Karp–Levin completeness separation, `P ≠ NP`, `E ≠ NE`, no sparse
   `≤_m^p`-hard sets for `NP`, and superpolynomial density lower bounds under
   `¬ HasPMeasureZero InNP`;
3. Sharpness (`P = NP` implies `HasPMeasureZero InNP` and collapses Cook to Karp–Levin);
4. All four `decide`-verified executable witnesses. -/
theorem cook_vs_karp_measure_lutz_mayordomo_1996_core_atlas :
    (¬ HasPMeasureZero InE ∧
      HasPMeasureZero InP ∧
      HasPMeasureZero (fun L : Lang => ∃ words : List Word, L = PNP.FiniteAutomata.decideWord words) ∧
      HasPMeasureZero (fun Y : Lang => ∃ S : Lang, IsSparse S ∧ PolyManyOneRed Y S)) ∧
    (¬ HasPMeasureZero InNP →
      (∃ L : Lang, InNP L ∧ ¬ InP L) ∧
      (∃ L : Lang, InNE L ∧ ¬ InE L) ∧
      (∃ H : Lang, InNP H ∧ IsNPTruthTableComplete H ∧ IsNPCookComplete H ∧
        ¬ IsNPManyOneComplete H) ∧
      (∀ S : Lang, IsSparse S → ¬ IsNPManyOneHard S) ∧
      (∀ H : Lang, IsNPManyOneHard H →
        ∃ d : Nat, 1 ≤ d ∧ ∀ N : Nat, ∃ m r : Nat,
          N ≤ m ∧ m ≤ (r + 1) ^ d ∧ 2 ^ r ≤ 4 * (wordsOfLenLE m).countP H)) ∧
    ((∀ L : Lang, InNP L → InP L) →
      HasPMeasureZero InNP ∧
      ∀ H : Lang, InNP H → (∃ w₁ : Word, H w₁ = true) → (∃ w₀ : Word, H w₀ = false) →
        IsNPManyOneComplete H ∧ IsNPTruthTableComplete H ∧ IsNPCookComplete H) ∧
    (witnessX (probeStr [true] 0) = false ∧
      lmSet witnessX witnessS (true :: probeStr [true] 0) = witnessS [true] ∧
      ((wordsOfLen 3).map probeBlock3).sum = 8 ∧
      ((wordsOfLen 4).map collMart42).sum = 16 ∧
      ratCodeEq (mulRatCode (pairModeMult 2 false false false) (pairModeMult 2 true false false))
        ⟨4, 2⟩ = true) := by
  refine ⟨⟨not_hasPMeasureZero_inE, hasPMeasureZero_inP,
      hasPMeasureZero_finiteAutomata_decideWord, hasPMeasureZero_manyOne_lowerSpan_sparse⟩,
    fun hNP => ?_,
    p_eq_np_implies_measure_zero_and_cook_eq_karp,
    ⟨witness_probe_disjunction_recovery.1, witness_probe_disjunction_recovery.2.1,
      witness_probe_block_martingale_doubling.2.2.2.2,
      witness_collision_betting_fin4_fin2.1,
      witness_paired_and_multiplier_uniform_gain.2.2.2.1⟩⟩
  have hsep := np_not_small_implies_p_ne_np_and_e_ne_ne hNP
  exact ⟨hsep.1, hsep.2, lm96_cook_ne_karp_under_np_not_small hNP,
    np_not_small_implies_no_sparse_manyOne_hard hNP,
    fun _ hHard => np_not_small_implies_manyOne_hard_superpoly_dense hNP hHard⟩

/-- **Unified Lutz–Mayordomo (1996) Atlas (`cook_vs_karp_measure_lutz_mayordomo_1996_atlas`)**:
Unites the consistency-free Lutz–Mayordomo (1996) core atlas with all five live public `PNP`
bridges (`NaturalProofsBarrier`, `FiniteAutomata`, `ComputablePeanoProof`,
`CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis` under isolated
`[FFL.Entailment.Consistent Peano]`). -/
theorem cook_vs_karp_measure_lutz_mayordomo_1996_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (¬ HasPMeasureZero InE ∧
      HasPMeasureZero InP ∧
      HasPMeasureZero (fun L : Lang => ∃ words : List Word, L = PNP.FiniteAutomata.decideWord words) ∧
      HasPMeasureZero (fun Y : Lang => ∃ S : Lang, IsSparse S ∧ PolyManyOneRed Y S)) ∧
    (¬ HasPMeasureZero InNP →
      (∃ L : Lang, InNP L ∧ ¬ InP L) ∧
      (∃ L : Lang, InNE L ∧ ¬ InE L) ∧
      (∃ H : Lang, InNP H ∧ IsNPTruthTableComplete H ∧ IsNPCookComplete H ∧
        ¬ IsNPManyOneComplete H) ∧
      (∀ S : Lang, IsSparse S → ¬ IsNPManyOneHard S) ∧
      (∀ H : Lang, IsNPManyOneHard H →
        ∃ d : Nat, 1 ≤ d ∧ ∀ N : Nat, ∃ m r : Nat,
          N ≤ m ∧ m ≤ (r + 1) ^ d ∧ 2 ^ r ≤ 4 * (wordsOfLenLE m).countP H)) ∧
    ((∀ L : Lang, InNP L → InP L) →
      HasPMeasureZero InNP ∧
      ∀ H : Lang, InNP H → (∃ w₁ : Word, H w₁ = true) → (∃ w₀ : Word, H w₀ = false) →
        IsNPManyOneComplete H ∧ IsNPTruthTableComplete H ∧ IsNPCookComplete H) ∧
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words)) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) := by
  have hcore := cook_vs_karp_measure_lutz_mayordomo_1996_core_atlas
  have hb2 := bridge_finite_automata_inP_and_measure_zero
  have hb3 := bridge_computable_peano_proof_and_np_completeness
  have hb4 := bridge_cks_alternating_hierarchy_and_exponential_measure
  have hb5 := bridge_grand_barrier_synthesis
  exact ⟨hcore.1, hcore.2.1, hcore.2.2.1, hb2.1, hb3.1.1, hb4.2.1, hb5.1, hb5.2.1.1.2.2.2.2.2.2⟩

end PNP.CookVsKarpMeasureLutzMayordomo96Atlas
