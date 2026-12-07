/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ZF87SharpnessAndWitnessTheorem
import PNP.MerlinArthurProofSystemsAndCollapse
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Zachos–Fürer (1987) Unified Atlas: Probabilistic Quantifiers, Perfect Completeness, & Bridges

This module provides the top-level repository atlas for Stathis Zachos and Martin Fürer,
*"Probabilistic quantifiers vs. distrustful adversaries"*, *7th Conference on Foundations of
Software Technology and Theoretical Computer Science (FSTTCS '87)*, Lecture Notes in Computer
Science **287**, pp. 443–455, 1987 (`doi:10.1007/3-540-18625-5_67`), uniting the quantifier
operator calculus, swapping laws, `k`-tape shift-covering perfect completeness (`AM = AM_1`),
`BPP ⊆ Σ_2^P ∩ Π_2^P` and `PH` absorption, structural sharpness theorems, and five executable
`decide` witnesses with five live public repository bridges.

## Contents

1. **Section 1 (Unconditional Zachos–Fürer 1987 Master Theorem — `zf87_prob_quantifiers_master`):**
   Consolidates the operator-algebra identities, quantifier swapping (`MA ⊆ AM`, `MAM ⊆ AM`,
   arbitrary finite alternation collapse), perfect completeness (`∃⁺ · ∃ · 𝒞 = ∀ᴿ · ∃ · 𝒞`,
   `AM = AM_1`), `PH` absorption (`BPP ⊆ Σ_2^P ∩ Π_2^P`, `coNP ⊆ AM ⇒ Π_2^P = Σ_2^P = PH`),
   sharpness contrasts, and executable `decide` witnesses with zero consistency hypotheses.
2. **Section 2 (Five Live Public Repository Bridges):**
   - `zf87_bridge_merlin_arthur_collapse`: connects `ZF87`'s `AM = ∀ᴿ · NP = AM_1 ⊆ Π_2^P` and
     `coNP ⊆ AM ⇒ PH = Σ_2^P = Π_2^P` with `PNP.MerlinArthurProofSystemsAndCollapse`,
   - `zf87_bridge_constructive_karp_lipton`: connects `BPP ⊆ Σ_2^P ∩ Π_2^P` and `PH` collapse
     with `PNP.ConstructiveKarpLipton`,
   - `zf87_bridge_finite_automata`: compiles every finite word-list DFA language from
     `PNP.FiniteAutomata` into a concrete `WordProg`, placing it in `ClassP` and proving it is
     invariant across `ClassNP`, `ClassCoNP`, `ClassBPP`, `ClassRP`, `ClassCoRP`, `ClassAM`,
     `ClassAM1`, `ClassMA`, and `ClassPH`,
   - `zf87_bridge_cks_aptime_pspace`: aligns the Zachos–Fürer `∃`/`∀`/`∃⁺` hierarchy with
     `PNP.CKSAPTimeEqPSPACETheorem`'s `sigma_in_dspace` (`PH ⊆ APTIME ⊆ PSPACE`),
   - `zf87_bridge_grand_barrier_synthesis`: unites Zachos–Fürer (1987) with the constructive core
     of `unconditional_constructive_separations_choice_free` and
     `four_barrier_and_escape_route_synthesis` (isolating `[FFL.Entailment.Consistent Peano]`
     strictly to this bridge and the unified atlas).
3. **Section 3 (Unified Zachos–Fürer 1987 Atlas — `prob_quantifiers_zachos_furer87_atlas`):**
   Single top-level entry point packaging the master theorem and all five live public bridges.
-/

namespace PNP.ZF87

open Classical in
attribute [local instance] Classical.propDecidable

/-! ## Section 1: Unconditional Zachos–Fürer (1987) Master Theorem -/

/-- **Unconditional Zachos–Fürer (1987) Master Theorem (`zf87_prob_quantifiers_master`):**
Bundles the complete operator algebra, quantifier-swapping laws, `k`-tape shift-covering perfect
completeness (`∃⁺ · ∃ · 𝒞 = ∀ᴿ · ∃ · 𝒞`, `AM = AM_1`), `BPP ⊆ Σ_2^P ∩ Π_2^P` & `PH` collapse,
structural sharpness contrasts, and executable `decide` witnesses (requiring zero consistency
assumptions). -/
theorem zf87_prob_quantifiers_master :
    -- (1) Operator algebra over `ClassP` and every `PolyClosed 𝒞`:
    (∀ {𝒞 : LangClass}, PolyClosed 𝒞 →
      ProbOp (ProbOp 𝒞) = ProbOp 𝒞 ∧
      OneSidedProbOp (OneSidedProbOp 𝒞) = OneSidedProbOp 𝒞 ∧
      CoRandomOp (CoRandomOp 𝒞) = CoRandomOp 𝒞 ∧
      ComplClass (ProbOp 𝒞) = ProbOp (ComplClass 𝒞)) ∧
    -- (2) Quantifier swapping (`∃ · ∃⁺ ⊆ ∃⁺ · ∃`, `∀ · ∃⁺ ⊆ ∃⁺ · ∀`, `MA ⊆ AM`, finite alternation collapse):
    ((∀ {𝒞 : LangClass}, PolyClosed 𝒞 → ∀ L : Lang, ExistsOp (ProbOp 𝒞) L → ProbOp (ExistsOp 𝒞) L) ∧
      (∀ {𝒞 : LangClass}, PolyClosed 𝒞 → ∀ L : Lang, ForallOp (ProbOp 𝒞) L → ProbOp (ForallOp 𝒞) L) ∧
      (∀ {𝒞 : LangClass}, PolyClosed 𝒞 → ∀ k : ℕ, IterAMOp 𝒞 (k + 1) = ProbOp (ExistsOp 𝒞)) ∧
      (∀ L : Lang, ClassMA L → ClassAM L)) ∧
    -- (3) Perfect completeness (`∃⁺ · ∃ · 𝒞 = ∀ᴿ · ∃ · 𝒞` and `AM = AM_1`):
    ((∀ {𝒞 : LangClass}, PolyClosed 𝒞 → ProbOp (ExistsOp 𝒞) = CoRandomOp (ExistsOp 𝒞)) ∧
      ClassAM = ClassAM1) ∧
    -- (4) `BPP ⊆ Σ_2^P ∩ Π_2^P`, `AM ⊆ Π_2^P`, `∃⁺ · Σ_k^P ⊆ Π_{k+1}^P`, `coNP ⊆ AM ⇒ PH = Σ_2^P = Π_2^P`:
    ((∀ (k : ℕ), 1 ≤ k → ∀ L : Lang, ProbOp (ClassSigmaP k) L → ClassPiP (k + 1) L) ∧
      (∀ L : Lang, ClassBPP L → ClassSigmaP 2 L ∧ ClassPiP 2 L) ∧
      (∀ L : Lang, ClassAM L → ClassPiP 2 L) ∧
      ((∀ L : Lang, ClassCoNP L → ClassAM L) →
        (∀ L : Lang, ClassPiP 2 L ↔ ClassSigmaP 2 L) ∧
        (∀ L : Lang, ClassPH L ↔ ClassSigmaP 2 L))) ∧
    -- (5) Sharpness contrasts (`RP · NP = NP` vs `coRP · NP = AM`, `k = 1` vs `k = 2`) & `decide` witnesses:
    (OneSidedProbOp ClassNP = ClassNP ∧ CoRandomOp ClassNP = ClassAM ∧
      ((List.finRange 8).countP goodSetCube3 = 6 ∧
        ∀ r₁ r₂ : Fin 8, ∃ s : Fin 8,
          goodSetCube3 (xor3 r₁ s) = true ∧ goodSetCube3 (xor3 r₂ s) = true) ∧
      ((List.finRange 8).countP badSingletonCube3 = 1 ∧
        (∀ r₁ : Fin 8, ∃ s : Fin 8, badSingletonCube3 (xor3 r₁ s) = true) ∧
        ((List.finRange 8).flatMap (fun r₁ =>
          (List.finRange 8).map (fun r₂ => (r₁, r₂)))).countP
          (fun p => (List.finRange 8).any
            (fun s => badSingletonCube3 (xor3 p.1 s) && badSingletonCube3 (xor3 p.2 s))) = 8)) :=
  ⟨fun h𝒞 => let h := zf87_operator_identities h𝒞; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩,
   ⟨fun h𝒞 _ => zf87_exists_bp_subset_bp_exists h𝒞,
    fun h𝒞 _ => zf87_forall_bp_subset_bp_forall h𝒞,
    fun h𝒞 => zf87_iter_bp_exists_collapse h𝒞,
    fun _ => zf87_ma_subset_am⟩,
   ⟨fun h𝒞 => zf87_bp_exists_eq_corp_exists h𝒞, zf87_am_eq_am1⟩,
   zf87_bp_ph_collapse_absorption,
   ⟨zf87_perfect_soundness_collapses_to_np.1,
    zf87_perfect_soundness_collapses_to_np.2,
    zf87_witness_shift_cover_completeness_cube3,
    zf87_witness_k1_vs_k2_soundness_cube3⟩⟩

/-! ## Section 2: Five Live Public Repository Bridges -/

/-- **Public Bridge 1 (`zf87_bridge_merlin_arthur_collapse`):**
Connects Zachos–Fürer (1987)'s operator-calculus theorems (`MA ⊆ AM`, `AM = ∀ᴿ · NP = AM_1 ⊆ Π_2^P`,
and `coNP ⊆ AM ⇒ Π_2^P = Σ_2^P = PH`) with `PNP.MerlinArthurProofSystemsAndCollapse`'s
binary-machine `InBM_MA`, `InBM_AM`, `InBM_PiP 2`, and `coNP_in_AM_implies_ph_collapse_sigma2`. -/
theorem zf87_bridge_merlin_arthur_collapse :
    (ClassAM = ClassAM1 ∧
      (∀ L : Lang, ClassMA L → ClassAM L) ∧
      (∀ L : Lang, ClassAM L → ClassPiP 2 L) ∧
      ((∀ L : Lang, ClassCoNP L → ClassAM L) →
        (∀ L : Lang, ClassPiP 2 L ↔ ClassSigmaP 2 L) ∧
        (∀ L : Lang, ClassPH L ↔ ClassSigmaP 2 L))) ∧
    ((∀ L : Word → Bool,
        PNP.MerlinArthurProofSystems.InBM_MA L → PNP.MerlinArthurProofSystems.InBM_AM L) ∧
      (∀ L : Word → Bool,
        PNP.MerlinArthurProofSystems.InBM_AM L → PNP.SecondOrderPHHierarchy.InBM_PiP 2 L) ∧
      ((∀ K : Word → Bool,
          PNP.BogdanovTrevisanAMDerandCore.InCoNP K → PNP.MerlinArthurProofSystems.InBM_AM K) →
        (∀ L : Word → Bool,
          PNP.SecondOrderPHHierarchy.InBM_PH L → PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L) ∧
        (∀ (m : ℕ) (L : Word → Bool),
          PNP.SecondOrderPHHierarchy.InBM_PiP m L → PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L) ∧
        (∀ L : Word → Bool,
          PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L ↔
            PNP.SecondOrderPHHierarchy.InBM_PiP 2 L) ∧
        ((∀ L : Word → Bool,
            PNP.BogdanovTrevisanAMDerandCore.InCoNP L →
              PNP.BogdanovTrevisanAMDerandCore.InNPPoly L) ∧
          PNP.BogdanovTrevisanAMDerandCore.InCoNPPoly PNP.SATCertificate.satWord))) :=
  ⟨⟨zf87_am_eq_am1, fun _ => zf87_ma_subset_am, fun _ => zf87_am_subset_piP2,
    zf87_conp_in_am_implies_ph_collapse⟩,
   ⟨fun _ => PNP.MerlinArthurProofSystems.inBM_MA_subset_inBM_AM,
    fun _ => PNP.MerlinArthurProofSystems.inBM_AM_subset_inBM_PiP2,
    PNP.MerlinArthurProofSystems.coNP_in_AM_implies_ph_collapse_sigma2⟩⟩

/-- **Public Bridge 2 (`zf87_bridge_constructive_karp_lipton`):**
Connects Zachos–Fürer (1987)'s `BPP ⊆ Σ_2^P ∩ Π_2^P` and `coNP ⊆ AM ⇒ Π_2^P = Σ_2^P = PH` with
`PNP.ConstructiveKarpLipton`'s non-uniform `InPPoly satWord ⇒ Π_2 ↔ Σ_2` collapse and
unconditional non-uniform separation `¬ InPPoly diagonalHardLang`. -/
theorem zf87_bridge_constructive_karp_lipton :
    ((∀ L : Lang, ClassBPP L → ClassSigmaP 2 L ∧ ClassPiP 2 L) ∧
      ((∀ L : Lang, ClassCoNP L → ClassAM L) →
        (∀ L : Lang, ClassPiP 2 L ↔ ClassSigmaP 2 L) ∧
        (∀ L : Lang, ClassPH L ↔ ClassSigmaP 2 L))) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
        ∃ c k : ℕ, ∀ (n₁ n₂ : ℕ) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
          PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
            ∃ Cs : List PNP.OracleCircuit.Circuit,
              Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
              (∀ (m : ℕ) (hm : m < Cs.length),
                (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
              ∀ (u : Word) (hu : u.length = n₁),
                (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                  (fun i => PNP.OracleCircuit.lookup
                    (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                      (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) :=
  ⟨⟨fun _ => zf87_bpp_subset_sigma2_inter_pi2, zf87_conp_in_am_implies_ph_collapse⟩,
   ⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩⟩

/-- Compiles an explicit finite list of binary words into a concrete `WordProg` deciding
membership (`x ∈ words`) via `.eqWord` and `.orBit`. -/
def compileWordsProg : List Word → WordProg
  | [] => .const [false]
  | w :: ws => .orBit (.eqWord .input (.const w)) (compileWordsProg ws)

/-- Exact correctness of `compileWordsProg`: it agrees on every word with
`PNP.FiniteAutomata.decideWord words`. -/
theorem compileWordsProg_accepts (words : List Word) (x : Word) :
    (compileWordsProg words).accepts x = PNP.FiniteAutomata.decideWord words x := by
  have hmem : (compileWordsProg words).accepts x = decide (x ∈ words) := by
    induction words with
    | nil => simp [compileWordsProg, WordProg.accepts, WordProg.eval]
    | cons w ws ih =>
      simp only [compileWordsProg, WordProg.accepts, WordProg.eval, List.headD_cons] at ih ⊢
      rw [ih]
      by_cases hxw : x = w <;> simp [hxw]
  rw [hmem, Bool.eq_iff_iff, decide_eq_true_eq]
  exact (PNP.FiniteAutomata.decideWord_iff words x).symm

/-- Every compiled finite-list regular language belongs to `ClassP`. -/
theorem finiteAutomata_decideWord_in_classP (words : List Word) :
    ClassP (PNP.FiniteAutomata.decideWord words) :=
  ⟨{
    prog := compileWordsProg words
    bound := (compileWordsProg words).timeBound
    hBound := fun _ => le_rfl
    hSpec := compileWordsProg_accepts words
  }⟩

/-- **Public Bridge 3 (`zf87_bridge_finite_automata`):**
Places every finite-list regular language `PNP.FiniteAutomata.decideWord words` concretely inside
`ClassP` (via `compileWordsProg`) and proves it is preserved under every Zachos–Fürer
probabilistic and deterministic quantifier (`P`, `NP`, `coNP`, `BPP`, `RP`, `coRP`, `AM`, `AM_1`,
`MA`, and `PH`). -/
theorem zf87_bridge_finite_automata (words : List Word) :
    Language.IsRegular ({x | x ∈ words} : Language Bool) ∧
    (∀ x : Word, PNP.FiniteAutomata.decideWord words x = true ↔ x ∈ words) ∧
    ClassP (PNP.FiniteAutomata.decideWord words) ∧
    ClassNP (PNP.FiniteAutomata.decideWord words) ∧
    ClassCoNP (PNP.FiniteAutomata.decideWord words) ∧
    ClassBPP (PNP.FiniteAutomata.decideWord words) ∧
    ClassRP (PNP.FiniteAutomata.decideWord words) ∧
    ClassCoRP (PNP.FiniteAutomata.decideWord words) ∧
    ClassAM (PNP.FiniteAutomata.decideWord words) ∧
    ClassAM1 (PNP.FiniteAutomata.decideWord words) ∧
    ClassMA (PNP.FiniteAutomata.decideWord words) ∧
    ClassPH (PNP.FiniteAutomata.decideWord words) := by
  have hP : ClassP (PNP.FiniteAutomata.decideWord words) :=
    finiteAutomata_decideWord_in_classP words
  have hNP : ClassNP (PNP.FiniteAutomata.decideWord words) :=
    class_subset_existsOp polyClosed_classP hP
  have hCoNP : ClassCoNP (PNP.FiniteAutomata.decideWord words) :=
    class_subset_forallOp polyClosed_classP hP
  have hBPP : ClassBPP (PNP.FiniteAutomata.decideWord words) :=
    class_subset_probOp polyClosed_classP hP
  have hRP : ClassRP (PNP.FiniteAutomata.decideWord words) :=
    class_subset_oneSidedProbOp polyClosed_classP hP
  have hCoRP : ClassCoRP (PNP.FiniteAutomata.decideWord words) :=
    class_subset_coRandomOp polyClosed_classP hP
  have hAM : ClassAM (PNP.FiniteAutomata.decideWord words) :=
    class_subset_probOp polyClosed_classNP hNP
  have hAM1 : ClassAM1 (PNP.FiniteAutomata.decideWord words) := by
    rwa [← zf87_am_eq_am1]
  have hMA : ClassMA (PNP.FiniteAutomata.decideWord words) := by
    refine ⟨fun z => PNP.FiniteAutomata.decideWord words (fstWord z), PolyBound.const 1, ?_,
      fun x => ⟨fun hx => ⟨fun _ => false, by simpa using hx⟩, fun ⟨_, hy⟩ => by simpa using hy⟩⟩
    exact class_subset_probOp polyClosed_classP
      (polyClosed_classP.precomp (.fst .input) hP)
  have hPH : ClassPH (PNP.FiniteAutomata.decideWord words) := ⟨0, hP⟩
  exact ⟨PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.decideWord_iff words,
    hP, hNP, hCoNP, hBPP, hRP, hCoRP, hAM, hAM1, hMA, hPH⟩

/-- **Public Bridge 4 (`zf87_bridge_cks_aptime_pspace`):**
Places the Zachos–Fürer `∃`/`∀`/`∃⁺` hierarchy (`BPP ⊆ Σ_2^P ∩ Π_2^P`, `AM = AM_1 ⊆ Π_2^P`,
`∃⁺ · Σ_k^P ⊆ Π_{k+1}^P`) alongside `PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace`, which
decides every `k`-block alternating quantifier predicate in `DSPACE` (`PH ⊆ APTIME ⊆ PSPACE`). -/
theorem zf87_bridge_cks_aptime_pspace :
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    ((∀ (k : ℕ), 1 ≤ k → ∀ L : Lang, ProbOp (ClassSigmaP k) L → ClassPiP (k + 1) L) ∧
      (∀ L : Lang, ClassBPP L → ClassSigmaP 2 L ∧ ClassPiP 2 L) ∧
      (∀ L : Lang, ClassAM L → ClassPiP 2 L) ∧
      ClassAM = ClassAM1) :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace,
   ⟨fun _ hk _ => zf87_bp_sigmaP_subset_piP_succ hk,
    fun _ => zf87_bpp_subset_sigma2_inter_pi2,
    fun _ => zf87_am_subset_piP2,
    zf87_am_eq_am1⟩⟩

/-- **Public Bridge 5 (`zf87_bridge_grand_barrier_synthesis`):**
Unites Zachos–Fürer (1987)'s quantifier calculus, `∃ · ∃⁺ ⊆ ∃⁺ · ∃` swapping, and
`AM = ∀ᴿ · NP = AM_1` perfect completeness with the constructive active-variable `SAT` &
Shannon non-uniform lower-bound conjuncts of `unconditional_constructive_separations_choice_free`
and the four-barrier synthesis (`four_barrier_and_escape_route_synthesis`). The Peano consistency
hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to
this bridge and the unified atlas below. -/
theorem zf87_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Zachos–Fürer (1987) core theorems:
    ((∀ {𝒞 : LangClass}, PolyClosed 𝒞 → ∀ L : Lang, ExistsOp (ProbOp 𝒞) L → ProbOp (ExistsOp 𝒞) L) ∧
      (∀ {𝒞 : LangClass}, PolyClosed 𝒞 → ProbOp (ExistsOp 𝒞) = CoRandomOp (ExistsOp 𝒞)) ∧
      ClassAM = ClassAM1 ∧
      (∀ L : Lang, ClassBPP L → ClassSigmaP 2 L ∧ ClassPiP 2 L)) ∧
    -- Constructive choice-free separations (`unconditional_constructive_separations_choice_free`):
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- Four-barrier synthesis (`four_barrier_and_escape_route_synthesis`):
    ((∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : ℕ),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
      (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := ℕ) ![])) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun h𝒞 _ => zf87_exists_bp_subset_bp_exists h𝒞,
          fun h𝒞 => zf87_bp_exists_eq_corp_exists h𝒞,
          zf87_am_eq_am1,
          fun _ => zf87_bpp_subset_sigma2_inter_pi2⟩,
         ⟨hcf.1, hcf.2.1⟩,
         ⟨hfb.2.2.1.1, hfb.2.2.2.1, hfb.2.2.2.2.2.2⟩⟩

/-! ## Section 3: Unified Zachos–Fürer (1987) Atlas -/

/-- **Unified Zachos–Fürer (1987) Probabilistic Quantifiers Atlas
(`prob_quantifiers_zachos_furer87_atlas`):**
Top-level repository entry point uniting:
1. The unconditional Zachos–Fürer (1987) master theorem (`zf87_prob_quantifiers_master`),
2. All five live public repository bridges (`MerlinArthurProofSystemsAndCollapse`,
   `ConstructiveKarpLipton`, `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and
   `GrandBarrierSynthesis`). -/
theorem prob_quantifiers_zachos_furer87_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]
    (words : List Word) :
    -- (1) Zachos–Fürer (1987) operator calculus, swapping, perfect completeness `AM = AM_1`,
    --     `BPP ⊆ Σ_2^P ∩ Π_2^P`, `PH` collapse, sharpness, & `decide` witnesses:
    ((∀ {𝒞 : LangClass}, PolyClosed 𝒞 →
        ProbOp (ProbOp 𝒞) = ProbOp 𝒞 ∧
        OneSidedProbOp (OneSidedProbOp 𝒞) = OneSidedProbOp 𝒞 ∧
        CoRandomOp (CoRandomOp 𝒞) = CoRandomOp 𝒞 ∧
        ComplClass (ProbOp 𝒞) = ProbOp (ComplClass 𝒞)) ∧
      (∀ {𝒞 : LangClass}, PolyClosed 𝒞 → ∀ L : Lang, ExistsOp (ProbOp 𝒞) L → ProbOp (ExistsOp 𝒞) L) ∧
      (∀ {𝒞 : LangClass}, PolyClosed 𝒞 → ProbOp (ExistsOp 𝒞) = CoRandomOp (ExistsOp 𝒞)) ∧
      ClassAM = ClassAM1 ∧
      OneSidedProbOp ClassNP = ClassNP ∧
      (∀ L : Lang, ClassBPP L → ClassSigmaP 2 L ∧ ClassPiP 2 L)) ∧
    -- (2) Bridge 1 (`MerlinArthurProofSystemsAndCollapse`):
    ((∀ L : Word → Bool,
        PNP.MerlinArthurProofSystems.InBM_MA L → PNP.MerlinArthurProofSystems.InBM_AM L) ∧
      (∀ L : Word → Bool,
        PNP.MerlinArthurProofSystems.InBM_AM L → PNP.SecondOrderPHHierarchy.InBM_PiP 2 L)) ∧
    -- (3) Bridge 2 (`ConstructiveKarpLipton`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    -- (4) Bridge 3 (`FiniteAutomata` regular languages invariant across `ZF87` quantifiers):
    (ClassP (PNP.FiniteAutomata.decideWord words) ∧
      ClassBPP (PNP.FiniteAutomata.decideWord words) ∧
      ClassAM1 (PNP.FiniteAutomata.decideWord words) ∧
      ClassPH (PNP.FiniteAutomata.decideWord words)) ∧
    -- (5) Bridge 4 (`CKSAPTimeEqPSPACETheorem` alternating quantifiers in `DSPACE`):
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    -- (6) Bridge 5 (`GrandBarrierSynthesis` constructive core + four-barrier synthesis):
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := ℕ) ![])) := by
  have hm := zf87_prob_quantifiers_master
  have hb1 := zf87_bridge_merlin_arthur_collapse
  have hb2 := zf87_bridge_constructive_karp_lipton
  have hb3 := zf87_bridge_finite_automata words
  have hb4 := zf87_bridge_cks_aptime_pspace
  have hb5 := zf87_bridge_grand_barrier_synthesis
  exact ⟨⟨hm.1, hm.2.1.1, hm.2.2.1.1, hm.2.2.1.2, hm.2.2.2.2.1, hm.2.2.2.1.2.1⟩,
         ⟨hb1.2.1, hb1.2.2.1⟩,
         hb2.2.1,
         ⟨hb3.2.2.1, hb3.2.2.2.2.2.1, hb3.2.2.2.2.2.2.2.2.2.1, hb3.2.2.2.2.2.2.2.2.2.2.2⟩,
         hb4.1,
         ⟨hb5.2.1.1, hb5.2.2.2.2⟩⟩

end PNP.ZF87
