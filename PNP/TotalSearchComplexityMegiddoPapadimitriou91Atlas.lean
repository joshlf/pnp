/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MP91TFNPModelAndReductionCore
import PNP.MP91NoNPHardInTFNPAndTotalProblemsCore
import PNP.MP91OracleSeparationSharpnessAndWitnessTheorem
import PNP.TFNPUniversalQ4
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Total Search Complexity Atlas: Megiddo–Papadimitriou (1991)

This atlas module unifies the complete Lean 4 formalization of **Nimrod Megiddo & Christos H.
Papadimitriou (1991)**, *"On total functions, existence theorems and computational complexity"*,
*Theoretical Computer Science* **81**(2):317–324 (`doi:10.1016/0304-3975(91)90200-l`), and
bridges it to five existing public modules in `PNP`:

1. **`PNP.TFNPUniversalQ4`** (`mp91_tfnpUniversalQ4_unconditional_bridge` and the consistency-gated
   `megiddo_papadimitriou_1991_four_barrier_and_tfnp_q4_bridge`): connects Megiddo–Papadimitriou's
   concrete `TFNP`, `PIGEON`/`PLS`/`PPA`, and `NP = co-NP` barrier with `Peano`-provable `PPP^O`
   totality and the `TFNP_Q4` meta-complexity separation.
2. **`PNP.FiniteAutomata`** (`wordListMemProg`, `decideWord_inP`,
   `finiteAutomata_decRel_inTFNP_and_FP`): proves constructively that every compiled DFA
   finite-word-list decider `decideWord ws` lies in `InP`, placing its search relation
   `decRel (decideWord ws)` inside `InUTFNP ∩ InTFNP ∩ FP`.
3. **`PNP.ComputablePeanoProof`** (`mp91_computablePeanoProof_bridge`): contrasts
   primitive-recursive Peano proof checking (`checkProofPeanoNat`, `primrecRel_proof_peano`) with
   Megiddo–Papadimitriou's polynomial-time `FNP`/`TFNP` verifiers and the `Π₂⁰` semantic totality
   barrier.
4. **`PNP.CKSAPTimeEqPSPACETheorem`** (`fnp_existence_in_cks_sigma1_dspace`,
   `mp91_fp_tfnp_fnp_and_cks_pspace_bridge`): places every `InFNP` (hence every `InTFNP`)
   witness-existence predicate directly inside the polynomial-space `sigmaATM` `Σ₁` path-replay
   evaluator of `PNP.CKSAPTimeEqPSPACETheorem`, alongside `FP ⊆ TFNP ⊆ FNP`, `APTIME = PSPACE`,
   and `TQBF ∈ ATIME(n)`.
5. **`PNP.GrandBarrierSynthesis`** (`megiddo_papadimitriou_1991_grand_atlas_synthesis` and the
   consistency-gated `megiddo_papadimitriou_1991_four_barrier_and_tfnp_q4_bridge`): integrates all
   Megiddo–Papadimitriou results with the constructive separations (`satActiveVars = sat` and
   `diagonalHardLang ∉ P/poly`) unconditionally, and isolates `[Entailment.Consistent Peano]`
   strictly to the four-barrier and `TFNP_Q1`–`TFNP_Q4` bridge.
-/

set_option autoImplicit false

namespace PNP.MP91

/-! ## Section 1: Bridge 1 — `PNP.TFNPUniversalQ4` -/

/-- **Unconditional Bridge to `PNP.TFNPUniversalQ4` (`mp91_tfnpUniversalQ4_unconditional_bridge`):**
Connects Megiddo–Papadimitriou's concrete `PIGEON` (`PPP`), `LOCAL_OPT` (`PLS`),
`ODD_DEGREE_OTHER_END` (`PPA`), and `FACTORING_SEARCH` memberships in `InTFNP` and the
unconditional `NP = co-NP` barrier with `PNP.TFNPUniversalQ4`'s unconditional `Peano`-provable
clockedness, totality, existence, and `TFNP_Q4` for the switched `PPP^O` search problem. -/
theorem mp91_tfnpUniversalQ4_unconditional_bridge :
    (InTFNP pigeonRel ∧ InTFNP localOptRel ∧ InTFNP oddDegreeOtherEndRel ∧
      InTFNP factoringSearchRel) ∧
    (∀ {L_hard : Lang} {R : SearchRel}, IsNPHard L_hard → InTFNP R →
      TuringSearchRed (decRel L_hard) R → (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊢
      PNP.TFNPUniversalQ4.tfnpVerifierClocked
        PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊢
      PNP.TFNPUniversalQ4.tfnpSearchTotal
        PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊢
      PNP.TFNPUniversalQ4.tfnpExists
        PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1) ∧
    PNP.TFNPUniversalQ4.TFNP_Q4
      PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1 :=
  ⟨⟨pigeon_inTFNP, localOpt_inTFNP, oddDegreeOtherEnd_inTFNP, factoringSearch_inTFNP⟩,
    fun hH hR hT => mp91_tfnp_np_hard_implies_np_eq_conp hH hR hT,
    PNP.TFNPUniversalQ4.switched_pa_verifier_clocked,
    PNP.TFNPUniversalQ4.switched_pa_search_total,
    PNP.TFNPUniversalQ4.switched_pa_tfnpExists,
    PNP.TFNPUniversalQ4.switched_pa_q4⟩

/-! ## Section 2: Bridge 2 — `PNP.FiniteAutomata` (`Regular ⊆ P`, `FP ⊆ TFNP`) -/

/-- Concrete `WordProg` deciding membership in an explicit finite list of words `ws : List Word`. -/
def wordListMemProg : List Word → WordProg
  | [] => .const [false]
  | w :: ws => (WordProg.id.eqW (.const w)).orB (wordListMemProg ws)

/-- Exact evaluation of `wordListMemProg ws`: accepts `x` iff `x ∈ ws`. -/
theorem wordListMemProg_accepts (ws : List Word) (x : Word) :
    (wordListMemProg ws).accepts x = decide (x ∈ ws) := by
  induction ws with
  | nil =>
    simp [wordListMemProg, WordProg.accepts, WordProg.eval, wordToBool]
  | cons w ws ih =>
    unfold wordListMemProg
    rw [WordProg.accepts_orB, ih]
    simp only [WordProg.accepts, WordProg.eval, wordToBool_singleton, List.mem_cons]
    by_cases hx : x = w <;> by_cases hmem : x ∈ ws <;> simp [hx, hmem]

/-- Every compiled finite-word-list automaton language `PNP.FiniteAutomata.decideWord ws` lies in
`InP`. -/
theorem decideWord_inP (ws : List Word) :
    InP (PNP.FiniteAutomata.decideWord ws) := by
  refine ⟨wordListMemProg ws, fun x => ?_⟩
  rw [wordListMemProg_accepts ws x]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, PNP.FiniteAutomata.decideWord_iff ws x]

/-- **Bridge 2 (`finiteAutomata_decRel_inTFNP_and_FP`):**
Every finite-word-list DFA language `PNP.FiniteAutomata.decideWord ws` is regular (via
`PNP.FiniteAutomata.list_language_regular`), lies in `InP`, and induces a decision search relation
`decRel (decideWord ws)` inside `InUTFNP ∩ InTFNP` and solvable in `FP` (`FP ⊆ TFNP`); moreover
`PNP.FiniteAutomata.diagonal_language_regular` witnesses finite-diagonal regularity. -/
theorem finiteAutomata_decRel_inTFNP_and_FP (ws : List Word) :
    Language.IsRegular ({input | input ∈ ws} : Language Bool) ∧
    InP (PNP.FiniteAutomata.decideWord ws) ∧
    InUTFNP (decRel (PNP.FiniteAutomata.decideWord ws)) ∧
    InTFNP (decRel (PNP.FiniteAutomata.decideWord ws)) ∧
    SolvableInFP (decRel (PNP.FiniteAutomata.decideWord ws)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} :
        Language Bool)) := by
  have hP := decideWord_inP ws
  have hDec := decRel_of_inP hP
  exact ⟨PNP.FiniteAutomata.list_language_regular ws,
    hP,
    decRel_inUTFNP_of_inP hP,
    hDec.2.1,
    hDec.2.2,
    fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩

/-! ## Section 3: Bridge 3 — `PNP.ComputablePeanoProof` -/

/-- **Bridge 3 (`mp91_computablePeanoProof_bridge`):**
Pairs the primitive-recursive Peano proof checker (`PNP.ComputablePeanoProof.checkProofPeanoNat`,
`checkProofPeanoNat_iff`, `primrecRel_proof_peano`) with Megiddo–Papadimitriou's concrete `TFNP`
problems (`PIGEON`, `LOCAL_OPT`, `ODD_DEGREE_OTHER_END`, `FACTORING_SEARCH`) and the semantic
totality barrier (`mp91_semantic_totality_barrier`): whereas syntactic proof checking is primitive
recursive, testing whether an arbitrary `FNP` verifier is total is undecidable and not recursively
enumerable (`Π₂⁰`). -/
theorem mp91_computablePeanoProof_bridge :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    (∀ d φ : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (InTFNP pigeonRel ∧ InTFNP localOptRel ∧ InTFNP oddDegreeOtherEndRel ∧
      InTFNP factoringSearchRel) ∧
    (∀ (P : Nat → Nat → Nat → Bool) (n : Nat),
      IsTotal (pi2SearchRel P n) ↔ ∀ m : Nat, ∃ k : Nat, P n m k = true) ∧
    (∀ (step : Nat → Nat → Nat → Bool),
      (∀ D : Nat → Bool, ∃ e : Nat, ∀ x : Nat, (∃ y : Nat, step e x y = true) ↔ D e = false) →
      ¬ ∃ D : Nat → Bool, ∀ e : Nat, D e = true ↔ ∀ x : Nat, ∃ y : Nat, step e x y = true) ∧
    (∀ (step : Nat → Nat → Nat → Bool),
      (∀ enum : Nat → Nat, ∃ e : Nat,
        (∀ x : Nat, ∃ y : Nat, step e x y = true) ↔ ∀ k : Nat, enum k ≠ e) →
      ¬ ∃ enum : Nat → Nat, ∀ e : Nat,
        (∀ x : Nat, ∃ y : Nat, step e x y = true) ↔ ∃ k : Nat, enum k = e) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
    ⟨pigeon_inTFNP, localOpt_inTFNP, oddDegreeOtherEnd_inTFNP, factoringSearch_inTFNP⟩,
    mp91_semantic_totality_barrier.1,
    mp91_semantic_totality_barrier.2.1,
    mp91_semantic_totality_barrier.2.2⟩

/-! ## Section 4: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`FP ⊆ TFNP ⊆ FNP` & `APTIME = PSPACE`) -/

/-- **Direct Embedding of `InFNP` Witness Existence Into `CKS` `Σ₁` Polynomial Space
(`fnp_existence_in_cks_sigma1_dspace`):**
For EVERY `R ∈ InFNP` (and hence every `R ∈ InTFNP`), there exists a polynomial bound `pb` such
that on every input `x : Word`, the 1-block `sigmaATM` path-replay evaluator from
`PNP.CKSAPTimeEqPSPACETheorem` decides `∃ y, R x y = true` with stack depth at most
`2 * pb.eval x.length + 2` (polynomial in `|x|`) and binary branching (`i < 2`). -/
theorem fnp_existence_in_cks_sigma1_dspace {R : SearchRel} (hR : InFNP R) :
    ∃ pb : PolyBound, ∀ x : Word,
      let m := 2 * pb.eval x.length + 1
      let V : List (List Bool) → Bool := fun ys =>
        match ys with
        | [w] => R x (fstWord w)
        | _ => false
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨1, true, [], []⟩ (m + 1) [] = true ↔
        ∃ y : Word, R x y = true) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨1, true, [], []⟩ (m + 1) [] t' q →
        q.length ≤ m + 1 ∧ ∀ i ∈ q, i < 2 := by
  obtain ⟨pb, _, hbal, _⟩ := hR
  refine ⟨pb, fun x => ?_⟩
  set B := pb.eval x.length
  set m := 2 * B + 1
  let V : List (List Bool) → Bool := fun ys =>
    match ys with
    | [w] => R x (fstWord w)
    | _ => false
  have hsig := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V 1 true
  have hm1 : 1 * (m + 1) = m + 1 := Nat.one_mul (m + 1)
  rw [hm1] at hsig
  refine ⟨hsig.1.trans ?_, hsig.2⟩
  simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, V]
  constructor
  · rintro ⟨w, _, hw⟩
    exact ⟨fstWord w, hw⟩
  · rintro ⟨y, hy⟩
    have hylen : y.length ≤ B := hbal x y hy
    let pad : Word := List.replicate (2 * B - 2 * y.length) false
    refine ⟨pairWord y pad, ?_, ?_⟩
    · rw [pairWord_length]
      simp only [pad, List.length_replicate]
      omega
    · rwa [fstWord_pairWord]

/-- **Bridge 4 (`mp91_fp_tfnp_fnp_and_cks_pspace_bridge`):**
Places Megiddo–Papadimitriou's search-complexity inclusions and collapse implications
(`FP ⊆ TFNP ⊆ FNP`, `TFNP = FP → P = NP ∩ co-NP`, `P = NP → TFNP = FP`) alongside
Chandra–Kozen–Stockmeyer's `APTIME = PSPACE` simulations (`fnp_existence_in_cks_sigma1_dspace`,
`pspace_subset_npspace`, `aptime_compl`, `qbfATM_eval` for `TQBF ∈ ATIME(n)`, and
`sigma_in_dspace` for `Σ_k ⊆ APTIME ⊆ PSPACE`). -/
theorem mp91_fp_tfnp_fnp_and_cks_pspace_bridge :
    (∀ L : Lang, InP L → InTFNP (decRel L) ∧ SolvableInFP (decRel L)) ∧
    (∀ R : SearchRel, InTFNP R → InFNP R) ∧
    ((∀ R : SearchRel, InTFNP R → SolvableInFP R) →
      (∀ L : Lang, InNP L ∧ InCoNP L → InP L)) ∧
    ((∀ L : Lang, InNP L → InP L) → (∀ R : SearchRel, InTFNP R → SolvableInFP R)) ∧
    (∀ {R : SearchRel}, InFNP R → ∃ pb : PolyBound, ∀ x : Word,
      let m := 2 * pb.eval x.length + 1
      let V : List (List Bool) → Bool := fun ys =>
        match ys with
        | [w] => R x (fstWord w)
        | _ => false
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨1, true, [], []⟩ (m + 1) [] = true ↔
        ∃ y : Word, R x y = true) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨1, true, [], []⟩ (m + 1) [] t' q →
        q.length ≤ m + 1 ∧ ∀ i ∈ q, i < 2) ∧
    (∀ L : List Bool → Bool,
      PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L : List Bool → Bool,
      PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) :=
  ⟨fun _ hL => ⟨(decRel_of_inP hL).2.1, (decRel_of_inP hL).2.2⟩,
    fun _ hR => hR.1,
    mp91_tfnp_eq_fp_implies_p_eq_np_inter_conp,
    mp91_p_eq_np_implies_tfnp_eq_fp,
    fun hR => fnp_existence_in_cks_sigma1_dspace hR,
    fun _ => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace,
    fun _ => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl,
    PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval⟩

/-! ## Section 5: Bridge 5 & Unified Atlases (`PNP.GrandBarrierSynthesis`) -/

/-- **Unconditional Megiddo–Papadimitriou (1991) Grand Atlas Synthesis
(`megiddo_papadimitriou_1991_grand_atlas_synthesis`):**
Unites every flagship theorem of Megiddo & Papadimitriou (1991) — `SearchRed` downward closure of
`TFNP` and `FP`, `NP ∩ co-NP` embedding into `TFNP` (`TFNP = FP → P = NP ∩ co-NP`,
`P = NP → FNP = FP → TFNP = FP`), the foundational `NP`-hardness barrier
(`TuringSearchRed (decRel L) R → InCoNP L` and `NP ≠ co-NP →` no `NP`-hard `TFNP` problem),
all four canonical syntactic `TFNP` problems (`PIGEON`, `LOCAL_OPT`, `ODD_DEGREE_OTHER_END`,
`FACTORING_SEARCH`), the semantic `Π₂⁰` totality barrier, both sharpness obstructions (`IsTotal`
and witness-independence) with executable `decide` witnesses — together with all five live
unconditional `PNP` bridges (including the choice-free constructive separations
`satActiveVars = sat` and `¬InPPoly diagonalHardLang` from `PNP.GrandBarrierSynthesis`).
Requires ZERO arithmetic consistency assumption. -/
theorem megiddo_papadimitriou_1991_grand_atlas_synthesis :
    -- (1) Downward closure of `TFNP` and `FP` under `SearchRed` & `NP ∩ co-NP` embedding:
    ((∀ {R₁ R₂ : SearchRel}, SearchRed R₁ R₂ → InFNP R₁ → InTFNP R₂ → InTFNP R₁) ∧
      (∀ {R₁ R₂ : SearchRel}, SearchRed R₁ R₂ → SolvableInFP R₂ → SolvableInFP R₁) ∧
      (∀ {L : Lang}, InNP L → InCoNP L →
        ∃ R : SearchRel, InTFNP R ∧ (∀ x y : Word, R x y = true → fstWord y = [L x]) ∧
          (SolvableInFP R → InP L)) ∧
      ((∀ R : SearchRel, InTFNP R → SolvableInFP R) →
        (∀ L : Lang, InNP L ∧ InCoNP L → InP L)) ∧
      ((∀ L : Lang, InNP L → InP L) → (∀ R : SearchRel, InFNP R →
        ∃ S : WordProg, ∀ x : Word, (∃ y : Word, R x y = true) → R x (S.eval x) = true)) ∧
      ((∀ L : Lang, InNP L → InP L) → (∀ R : SearchRel, InTFNP R → SolvableInFP R))) ∧
    -- (2) Megiddo–Papadimitriou Theorem 1 (No `NP`-hard `TFNP` problem unless `NP = co-NP`):
    ((∀ {L : Lang} {R : SearchRel}, InTFNP R → TuringSearchRed (decRel L) R → InCoNP L) ∧
      (∀ {L_hard : Lang} {R : SearchRel}, IsNPHard L_hard → InTFNP R →
        TuringSearchRed (decRel L_hard) R → (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
      ((∃ L : Lang, InNP L ∧ ¬ InCoNP L) →
        ∀ {L_hard : Lang} {R : SearchRel}, IsNPHard L_hard → InTFNP R →
          ¬ TuringSearchRed (decRel L_hard) R)) ∧
    -- (3) Canonical `TFNP` problems (`PPP`, `PLS`, `PPA`, `FACTORING`) & semantic totality:
    ((InTFNP pigeonRel ∧ InTFNP localOptRel ∧ InTFNP oddDegreeOtherEndRel ∧
        InTFNP factoringSearchRel) ∧
      (∀ (P : Nat → Nat → Nat → Bool) (n : Nat),
        IsTotal (pi2SearchRel P n) ↔ ∀ m : Nat, ∃ k : Nat, P n m k = true)) ∧
    -- (4) Sharpness (`IsTotal` & witness-independence) and multi-witness separations:
    ((InFNP circuitSatSearchRel ∧ ¬ IsTotal circuitSatSearchRel ∧
        PartialTuringSearchRed circuitSatLang circuitSatSearchRel) ∧
      (∀ L : Lang, ∃ O : Word → Word, Realizes O twoBitChoiceRel ∧
        ∀ x : Word, echoOracleProg.eval O x = [L x]) ∧
      (∀ L : Lang, TuringSearchRed (decRel L) twoBitChoiceRel → InP L) ∧
      (¬ IsUniqueWitness pigeonRel ∧ ¬ IsUniqueWitness localOptRel ∧
        ¬ IsUniqueWitness oddDegreeOtherEndRel)) ∧
    -- (5) Five unconditional public `PNP` bridges:
    (PNP.TFNPUniversalQ4.TFNP_Q4
        PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      (∀ ws : List Word, InTFNP (decRel (PNP.FiniteAutomata.decideWord ws)) ∧
        SolvableInFP (decRel (PNP.FiniteAutomata.decideWord ws))) ∧
      PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨fun hr h1 h2 => hr.inTFNP h1 h2,
      fun hr h2 => hr.solvableInFP h2,
      fun hNP hCo => mp91_np_inter_conp_embeds_in_tfnp hNP hCo,
      mp91_tfnp_eq_fp_implies_p_eq_np_inter_conp,
      mp91_p_eq_np_implies_fnp_eq_fp,
      mp91_p_eq_np_implies_tfnp_eq_fp⟩,
    ⟨fun hR hT => mp91_turing_red_to_tfnp_implies_inCoNP hR hT,
      fun hH hR hT => mp91_tfnp_np_hard_implies_np_eq_conp hH hR hT,
      fun hSep {_ _} hH hR => mp91_np_ne_conp_implies_no_np_hard_tfnp hSep hH hR⟩,
    ⟨⟨pigeon_inTFNP, localOpt_inTFNP, oddDegreeOtherEnd_inTFNP, factoringSearch_inTFNP⟩,
      mp91_semantic_totality_barrier.1⟩,
    ⟨⟨circuitSatSearchRel_inFNP, circuitSatSearchRel_not_total,
        circuitSat_partialTuringRed_to_circuitSatSearch⟩,
      mp91_witness_independence_is_essential.1,
      mp91_witness_independence_is_essential.2,
      ⟨pigeonRel_not_uniqueWitness, localOptRel_not_uniqueWitness,
        oddDegreeOtherEndRel_not_uniqueWitness⟩⟩,
    ⟨PNP.TFNPUniversalQ4.switched_pa_q4,
      fun ws => ⟨(finiteAutomata_decRel_inTFNP_and_FP ws).2.2.2.1,
        (finiteAutomata_decRel_inTFNP_and_FP ws).2.2.2.2.1⟩,
      PNP.ComputablePeanoProof.primrecRel_proof_peano,
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Consistency-Conditional Bridge to `PNP.TFNPUniversalQ4` and `PNP.GrandBarrierSynthesis`
(`megiddo_papadimitriou_1991_four_barrier_and_tfnp_q4_bridge`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to combine the
unconditional Megiddo–Papadimitriou (1991) atlas with:
1. `PNP.TFNPUniversalQ4.tfnp_headline_separation` (`TFNP_Q4 ∧ ¬TFNP_Q1 ∧ ¬TFNP_Q2 ∧ ¬TFNP_Q3`
   and unextractable standard polynomial clocks for the switched `PPP^O` universal solver), and
2. `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization vs.
   non-extensional tableau compilation, Razborov–Rudich natural proofs vs. anti-largeness,
   indirect-diagonalization $\Theta(T^4)$ ceiling, and Williams/meta-complexity `NP`/`co-NP`
   polarity). -/
theorem megiddo_papadimitriou_1991_four_barrier_and_tfnp_q4_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {L_hard : Lang} {R : SearchRel}, IsNPHard L_hard → InTFNP R →
      TuringSearchRed (decRel L_hard) R → (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
    (InTFNP pigeonRel ∧ InTFNP localOptRel ∧ InTFNP oddDegreeOtherEndRel ∧
      InTFNP factoringSearchRel) ∧
    (PNP.TFNPUniversalQ4.TFNP_Q4
        PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      ¬ PNP.TFNPUniversalQ4.TFNP_Q1
        PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      ¬ PNP.TFNPUniversalQ4.TFNP_Q2
        PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      ¬ PNP.TFNPUniversalQ4.TFNP_Q3
        PNP.TFNPUniversalQ4.switchedOracleDef PNP.TFNPUniversalQ4.vCodePPP 25 1) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have hQ4 := PNP.TFNPUniversalQ4.tfnp_headline_separation
  have hBar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun hH hR hT => mp91_tfnp_np_hard_implies_np_eq_conp hH hR hT,
    ⟨pigeon_inTFNP, localOpt_inTFNP, oddDegreeOtherEnd_inTFNP, factoringSearch_inTFNP⟩,
    ⟨hQ4.2.2.2.1, hQ4.2.2.2.2.2.1, hQ4.2.2.2.2.2.2.1, hQ4.2.2.2.2.2.2.2.1⟩,
    ⟨hBar.1.1.1, hBar.2.1.1, hBar.2.2.1.2.2, hBar.2.2.2.2.2.2⟩⟩

end PNP.MP91
