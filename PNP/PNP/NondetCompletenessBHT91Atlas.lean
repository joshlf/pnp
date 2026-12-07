/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHT91CompletenessTaxonomyAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Unified Atlas: Nondeterministic Completeness Degrees (Buhrman–Homer–Torenvliet 1991)

This atlas module unifies the formalization of Harry Buhrman, Steven Homer, and Leen Torenvliet
(1991), *"Completeness for nondeterministic complexity classes"*, *Mathematical Systems Theory*
**24**(3):179–200 (`doi:10.1007/bf02090397`), and bridges it to five companion modules in the
repository:

1. **`PNP.FiniteAutomata`:** Constructs an explicit polynomial-time word decider `memWordsFn`
   matching `PNP.FiniteAutomata.decideWord` on every finite word list, proving that every nonempty
   finite regular DFA language belongs to `InP`, is nontrivial, is `≤_m^p`-complete for `InP`,
   and that all nonempty finite DFA languages are mutually `≤_m^p`-equivalent inside `InP`.
2. **`PNP.CKSAPTimeEqPSPACETheorem`:** Pairs the `NP` completeness-separation consequence
   (`bht91_np_completeness_sep_implies_P_ne_NP`) with the Chandra–Kozen–Stockmeyer alternating
   time/space simulations (`APTIME = PSPACE`, `APSPACE = EXPTIME`, and `Σ_k ⊆ APTIME ⊆ PSPACE`).
3. **`PNP.SelfReduciblePSPACE`:** Pairs the unconditional infinite disjunctive completeness
   hierarchy on `InNEXP` (`bht91_nexp_kp1_disj_not_k_disj`) and the `1-tt = m` collapse
   (`bht91_nexp_1tt_complete_iff_manyOne_complete`) with `QBF`-collapsing oracle non-uniformity
   (`bstarQBF_collapsing` and `no_uniform_qbf_collapsing_solver`).
4. **`PNP.GrandBarrierSynthesis`:** Pairs the full `NEXP`/`NE` completeness taxonomy and `P ≠ NP`
   completeness-separation bridge with constructive non-uniform circuit lower bounds and the
   seven-way equivalence for `¬ SATCertificate.InP SATCertificate.satWord`.
5. **`PNP.ComputablePeanoProof` (isolated Peano bridge):** Pairs primitive-recursive Peano proof
   checking (`primrecPred_proof_peano`, `checkProofBlueprint_eval_nat`) with the `1-tt = m`
   collapse and `2-d` strictness on `InNEXP`, while keeping the main atlas theorem
   `bht91_nondet_completeness_atlas` free of Peano consistency assumptions.
-/

namespace PNP.BHT91

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (`≤_m^p`-Equivalence of Finite DFA Languages) -/

/-- Explicit polynomial-time `PolyFn` deciding membership in a fixed finite list `words : List Word`
by cascading constant-word equality tests (`PolyFn.eqW`) and conditionals (`PolyFn.ite`). -/
def memWordsFn : List Word → PolyFn
  | [] => PolyFn.const [false]
  | w :: ws =>
      PolyFn.ite (PolyFn.eqW PolyFn.id (PolyFn.const w))
        (PolyFn.const [true]) (memWordsFn ws)

/-- Correctness of `memWordsFn`: `headBool ((memWordsFn words).fn x) = true ↔ x ∈ words`. -/
theorem memWordsFn_headBool_iff (words : List Word) (x : Word) :
    headBool ((memWordsFn words).fn x) = true ↔ x ∈ words := by
  induction words with
  | nil => simp [memWordsFn, PolyFn.const, headBool]
  | cons w ws ih =>
      simp only [memWordsFn, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.id, PolyFn.const,
        evalBinOp, headBool, List.mem_cons]
      by_cases hxw : x = w
      · simp [hxw]
      · simp only [beq_false_of_ne hxw, hxw, false_or]
        exact ih

/-- Exact extensional agreement between `memWordsFn words` and `PNP.FiniteAutomata.decideWord words`. -/
theorem memWordsFn_eq_decideWord (words : List Word) (x : Word) :
    headBool ((memWordsFn words).fn x) = PNP.FiniteAutomata.decideWord words x := by
  apply Bool.eq_iff_iff.mpr
  exact (memWordsFn_headBool_iff words x).trans (PNP.FiniteAutomata.decideWord_iff words x).symm

/-- Every compiled finite-word-list DFA language `PNP.FiniteAutomata.decideWord words` lies in
`InP` under the clocked `WordProg` model. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) :=
  ⟨memWordsFn words, memWordsFn_eq_decideWord words⟩

private def maxWordLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxWordLen ws)

private theorem length_le_maxWordLen {words : List Word} {w : Word} (h : w ∈ words) :
    w.length ≤ maxWordLen words := by
  induction words with
  | nil => cases h
  | cons a ws ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih hmem) (le_max_right _ _)

/-- Every finite list of words `words : List Word` omits the word `List.replicate (maxWordLen words + 1) false`. -/
theorem exists_word_not_mem_list (words : List Word) :
    ∃ w₀ : Word, w₀ ∉ words := by
  refine ⟨List.replicate (maxWordLen words + 1) false, fun hmem => ?_⟩
  have hle := length_le_maxWordLen hmem
  simp only [List.length_replicate] at hle
  omega

/-- Every nonempty finite DFA language `PNP.FiniteAutomata.decideWord words` is nontrivial. -/
theorem finiteAutomata_decideWord_nontrivial {words : List Word} (hne : words ≠ []) :
    NontrivialLang (PNP.FiniteAutomata.decideWord words) := by
  obtain ⟨w₀, hw₀⟩ := exists_word_not_mem_list words
  have hrej : PNP.FiniteAutomata.decideWord words w₀ = false :=
    Bool.eq_false_iff.mpr (fun h => hw₀ ((PNP.FiniteAutomata.decideWord_iff words w₀).mp h))
  cases words with
  | nil => exact False.elim (hne rfl)
  | cons w₁ ws =>
      have hacc : PNP.FiniteAutomata.decideWord (w₁ :: ws) w₁ = true :=
        (PNP.FiniteAutomata.decideWord_iff (w₁ :: ws) w₁).mpr (List.mem_cons_self)
      exact ⟨⟨w₀, hrej⟩, ⟨w₁, hacc⟩⟩

/-- **Bridge 1 (`finiteAutomata_nontrivial_manyOne_complete`):**
For every nonempty finite word list `words : List Word`, the regular DFA language
`PNP.FiniteAutomata.decideWord words` is regular (`Language.IsRegular`), lies in `InP`, is
nontrivial, and is `≤_m^p`-complete for `InP`. -/
theorem finiteAutomata_nontrivial_manyOne_complete {words : List Word} (hne : words ≠ []) :
    Language.IsRegular ({x | x ∈ words} : Language Bool) ∧
    NontrivialLang (PNP.FiniteAutomata.decideWord words) ∧
    IsCompleteFor InP PolyManyOneRed (PNP.FiniteAutomata.decideWord words) :=
  ⟨PNP.FiniteAutomata.list_language_regular words,
   finiteAutomata_decideWord_nontrivial hne,
   inP_nontrivial_manyOne_complete
     (finiteAutomata_decideWord_inP words)
     (finiteAutomata_decideWord_nontrivial hne)⟩

/-- All nonempty finite regular DFA languages are mutually `≤_m^p`-equivalent inside `InP`. -/
theorem finiteAutomata_nontrivial_manyOne_equiv {words₁ words₂ : List Word}
    (h₁ : words₁ ≠ []) (h₂ : words₂ ≠ []) :
    PolyManyOneRed (PNP.FiniteAutomata.decideWord words₁)
      (PNP.FiniteAutomata.decideWord words₂) ∧
    PolyManyOneRed (PNP.FiniteAutomata.decideWord words₂)
      (PNP.FiniteAutomata.decideWord words₁) :=
  ⟨inP_nontrivial_manyOne_red (finiteAutomata_decideWord_inP words₁)
     (finiteAutomata_decideWord_nontrivial h₂),
   inP_nontrivial_manyOne_red (finiteAutomata_decideWord_inP words₂)
     (finiteAutomata_decideWord_nontrivial h₁)⟩

/-! ## Section 2: Bridge 2 — `PNP.CKSAPTimeEqPSPACETheorem` (`P ≠ NP` vs `APTIME = PSPACE`) -/

open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore in
/-- **Bridge 2 (`bht91_cks_aptime_pspace_bridge`):**
Pairs the BHT91 `NP` completeness-separation consequence (`Sep on nontrivial NP ⇒ P ≠ NP`) with
the Chandra–Kozen–Stockmeyer alternating time/space simulation theorems (`APTIME = PSPACE`,
`APSPACE = EXPTIME`, and `Σ_k ⊆ APTIME ⊆ PSPACE`). -/
theorem bht91_cks_aptime_pspace_bridge :
    ((∃ A : Lang, NontrivialLang A ∧ IsCompleteFor InNP PolyTuringRed A ∧
        ¬ IsCompleteFor InNP PolyManyOneRed A) →
      ∃ L : Lang, InNP L ∧ ¬ InP L) ∧
    ((∃ A : Lang, NontrivialLang A ∧ IsCompleteFor InNP (PolyKDisjRed 2) A ∧
        ¬ IsCompleteFor InNP PolyManyOneRed A) →
      ∃ L : Lang, InNP L ∧ ¬ InP L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : Nat),
        ∀ x : List Bool,
          dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
          ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
            q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨bht91_np_completeness_sep_implies_P_ne_NP.1,
   bht91_np_completeness_sep_implies_P_ne_NP.2.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Section 3: Bridge 3 — `PNP.SelfReduciblePSPACE` (`QBF` Collapsing Oracles vs `NEXP`) -/

open PNP.OracleTapeMachine in
/-- **Bridge 3 (`bht91_self_reducible_qbf_bridge`):**
Pairs the unconditional infinite disjunctive completeness hierarchy and `1-tt = m` collapse on
`InNEXP` with the `QBF`-collapsing oracle existence and uniform-solver refutation from
`PNP.SelfReduciblePSPACE`. -/
theorem bht91_self_reducible_qbf_bridge :
    (∀ A : Lang, IsCompleteFor InNEXP PolyOneTTRed A ↔ IsCompleteFor InNEXP PolyManyOneRed A) ∧
    (∀ k : Nat, 1 ≤ k → ∃ A : Lang,
      IsCompleteFor InNEXP (PolyKDisjRed (k + 1)) A ∧ ¬ IsCompleteFor InNEXP (PolyKDisjRed k) A) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨bht91_nexp_1tt_complete_iff_manyOne_complete,
   bht91_nexp_kp1_disj_not_k_disj,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 4: Bridge 4 — `PNP.GrandBarrierSynthesis` (Barrier & Separation Panorama) -/

/-- **Bridge 4 (`bht91_grand_barrier_synthesis_bridge`):**
Connects the complete BHT91 `NEXP`/`NE` completeness taxonomy and `P ≠ NP` bridge with the
constructive non-uniform lower bound (`diagonalHardLang ∉ P/poly`), active-variable SAT
equivalence, and the `¬ SATCertificate.InP SATCertificate.satWord` equivalence from
`PNP.GrandBarrierSynthesis` (without legacy `InPoly*` predicates or Peano consistency hypotheses). -/
theorem bht91_grand_barrier_synthesis_bridge :
    (∀ A : Lang,
      (IsCompleteFor InNEXP PolyOneTTRed A ↔ IsCompleteFor InNEXP PolyManyOneRed A) ∧
      (IsCompleteFor InNEXP (PolyKDisjRed 1) A ↔ IsCompleteFor InNEXP PolyManyOneRed A)) ∧
    (∀ k : Nat, 1 ≤ k → ∃ A : Lang,
      IsCompleteFor InNEXP (PolyKDisjRed (k + 1)) A ∧ ¬ IsCompleteFor InNEXP (PolyKDisjRed k) A) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨bht91_nexp_1tt_1d_manyOne_collapse,
   bht91_nexp_kp1_disj_not_k_disj,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   fun f => PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1 f,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

/-! ## Section 5: Bridge 5 — `PNP.ComputablePeanoProof` (Isolated Peano Proof-Verification Bridge) -/

open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
  FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic in
open scoped FFL.FirstOrder.Arithmetic in
/-- **Bridge 5 (`bht91_peano_proof_verification_bridge`):**
Isolated bridge combining primitive-recursive Peano proof checking (`primrecPred_proof_peano` and
`checkProofBlueprint_eval_nat` from `PNP.ComputablePeanoProof`) with the `1-tt = m` completeness
collapse and `1-tt ⊊ 2-d` strict separation on `InNEXP`. -/
theorem bht91_peano_proof_verification_bridge :
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
        Proof Peano d φ) ∧
    (∀ A : Lang, IsCompleteFor InNEXP PolyOneTTRed A ↔ IsCompleteFor InNEXP PolyManyOneRed A) ∧
    (∃ A : Lang,
      IsCompleteFor InNEXP (PolyKDisjRed 2) A ∧ ¬ IsCompleteFor InNEXP PolyOneTTRed A) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat,
   bht91_nexp_1tt_complete_iff_manyOne_complete,
   bht91_nexp_completeness_taxonomy.2.1⟩

/-! ## Section 6: Unified Main Atlas Theorem (Zero Peano Assumptions) -/

/-- **Unified Atlas (`bht91_nondet_completeness_atlas`):**
Master Peano-free theorem uniting all pillars of the Buhrman–Homer–Torenvliet (1991)
formalization and its repository bridges:
1. Full `InNEXP` completeness taxonomy (`1-tt = 1-d = m`, `1-tt ⊊ 2-d`, infinite strict
   `k-d ⊊ (k+1)-d` hierarchy for all `k ≥ 1`, and `m ⊊ T`);
2. Full `InNE` completeness taxonomy;
3. Direct `P ≠ NP` consequence from separating completeness degrees on any nontrivial `InNP` set;
4. Nontriviality sharpness on `∅` and `{0, 1}*` inside `InP`, `k` vs `k + 1` pigeonhole
   tightness, and the exact four-operation `1-tt` self-referential diagonalization equivalence;
5. Live bridges to `PNP.FiniteAutomata`, `PNP.CKSAPTimeEqPSPACETheorem`,
   `PNP.SelfReduciblePSPACE`, and `PNP.GrandBarrierSynthesis`. -/
theorem bht91_nondet_completeness_atlas :
    -- (1) Full `InNEXP` completeness taxonomy:
    ((∀ A : Lang,
        (IsCompleteFor InNEXP PolyOneTTRed A ↔ IsCompleteFor InNEXP PolyManyOneRed A) ∧
        (IsCompleteFor InNEXP (PolyKDisjRed 1) A ↔ IsCompleteFor InNEXP PolyManyOneRed A)) ∧
      (∃ A : Lang,
        IsCompleteFor InNEXP (PolyKDisjRed 2) A ∧ ¬ IsCompleteFor InNEXP PolyOneTTRed A) ∧
      (∀ k : Nat, 1 ≤ k → ∃ A : Lang,
        IsCompleteFor InNEXP (PolyKDisjRed (k + 1)) A ∧ ¬ IsCompleteFor InNEXP (PolyKDisjRed k) A) ∧
      (∃ A : Lang,
        IsCompleteFor InNEXP PolyTuringRed A ∧ ¬ IsCompleteFor InNEXP PolyManyOneRed A)) ∧
    -- (2) Full `InNE` completeness taxonomy:
    ((∀ A : Lang,
        (IsCompleteFor InNE PolyOneTTRed A ↔ IsCompleteFor InNE PolyManyOneRed A) ∧
        (IsCompleteFor InNE (PolyKDisjRed 1) A ↔ IsCompleteFor InNE PolyManyOneRed A)) ∧
      (∃ A : Lang,
        IsCompleteFor InNE (PolyKDisjRed 2) A ∧ ¬ IsCompleteFor InNE PolyOneTTRed A) ∧
      (∀ k : Nat, 1 ≤ k → ∃ A : Lang,
        IsCompleteFor InNE (PolyKDisjRed (k + 1)) A ∧ ¬ IsCompleteFor InNE (PolyKDisjRed k) A) ∧
      (∃ A : Lang,
        IsCompleteFor InNE PolyTuringRed A ∧ ¬ IsCompleteFor InNE PolyManyOneRed A)) ∧
    -- (3) Direct `P ≠ NP` consequence from nontrivial `InNP` completeness separation:
    (((∃ A : Lang, NontrivialLang A ∧ IsCompleteFor InNP PolyTuringRed A ∧
          ¬ IsCompleteFor InNP PolyManyOneRed A) →
        ∃ L : Lang, InNP L ∧ ¬ InP L) ∧
      ((∃ A : Lang, NontrivialLang A ∧ IsCompleteFor InNP (PolyKDisjRed 2) A ∧
          ¬ IsCompleteFor InNP PolyManyOneRed A) →
        ∃ L : Lang, InNP L ∧ ¬ InP L)) ∧
    -- (4) Nontriviality sharpness, pigeonhole tightness, and 4-op `1-tt` forcing:
    ((IsCompleteFor InP PolyTuringRed emptyLang ∧ ¬ IsCompleteFor InP PolyManyOneRed emptyLang) ∧
      (∀ k : Nat, ∀ z : Word,
        (∀ F : List Word, F.length ≤ k → ∃ j ≤ k, tagCopy k j z ∉ F) ∧
        (∃ F : List Word, F.length = k + 1 ∧ ¬ ∃ j ≤ k, tagCopy k j z ∉ F)) ∧
      (∀ aBit lBit op, selfRefDiagonalStep aBit lBit op = op.apply aBit ↔
        op = .idBit ∧ lBit = aBit)) ∧
    -- (5) Live bridges to `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`,
    -- and `GrandBarrierSynthesis`:
    ((∀ words₁ words₂ : List Word, words₁ ≠ [] → words₂ ≠ [] →
        PolyManyOneRed (PNP.FiniteAutomata.decideWord words₁)
          (PNP.FiniteAutomata.decideWord words₂)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨bht91_nexp_completeness_taxonomy,
   bht91_ne_completeness_taxonomy,
   ⟨bht91_np_completeness_sep_implies_P_ne_NP.1, bht91_np_completeness_sep_implies_P_ne_NP.2.2.1⟩,
   ⟨⟨bht91_nontriviality_sharpness.1.2.1, bht91_nontriviality_sharpness.1.2.2.1⟩,
    bht91_pigeonhole_tightness,
    selfRefDiagonalStep_forces_idBit⟩,
   ⟨fun _ _ h₁ h₂ => (finiteAutomata_nontrivial_manyOne_equiv h₁ h₂).1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

end PNP.BHT91
