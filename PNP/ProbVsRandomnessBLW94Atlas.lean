/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.BLW94SharpnessAndWitnessTheorem
import PNP.NaturalProofsBarrier
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Book–Lutz–Wagner (1994) Probability vs. Randomness Unified Atlas & Public `PNP` Bridges

Unified Atlas capstone module for Ronald V. Book, Jack H. Lutz, and Klaus W. Wagner (1994),
*"An observation on probability versus randomness with applications to complexity classes"*,
*Mathematical Systems Theory* **27**(3):201–209, May 1994 (`doi:10.1007/bf01578842`).

## Contents

1. **Bridge 1 (`PNP.NaturalProofsBarrier` — `blw94_bridge_natural_proofs_barrier`):**
   Connects BLW94 algorithmic randomness and `BPP = REC ∩ P^R` characterization on
   primitive-recursive `firstHardTable` truth-table slices with Razborov–Rudich natural proofs
   (`razborov_rudich_natural_proofs_barrier`) and Trunk B anti-largeness
   (`firstHardTable_useful_yet_anti_large`, `firstHardTable_anti_large_against_quasipoly`).
2. **Bridge 2 (`PNP.ConstructiveKarpLipton` — `blw94_bridge_constructive_karp_lipton`):**
   Connects `diagonalHardLang` (`¬ InPPoly`, `¬ SATCertificate.InP`) and
   `constructive_karp_lipton_word_packet` with BLW94's compressible-oracle escape
   (`paddedOracle diagonalHardLang`) and random-oracle uselessness.
3. **Bridge 3 (`PNP.FiniteAutomata` — `blw94_bridge_finite_automata_almost_p`):**
   Places every finite-word-list regular language (`PNP.FiniteAutomata.decideWord`,
   `list_language_regular`) inside `InP ⊆ InBPP = ALMOST(P) = REC ∩ P^R` for every
   algorithmically random oracle `R`.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem` — `blw94_bridge_cks_aptime_pspace`):**
   Connects CKS alternating quantifier-tree simulation (`sigma_in_dspace`, `pspace_subset_npspace`,
   `npspace_subset_apspace`, `apspace_compl`) with BLW94's `ALMOST(Σ_k^p)`, `ALMOST(PH)`, and
   `ALMOST(PSPACE)` random-oracle lifting theorems.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis` — `blw94_bridge_grand_barrier_synthesis`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and
   the Unified Atlas, uniting BLW94 Flagship Theorems 1–3 with the choice-free constructive
   separations and four-barrier synthesis of `PNP.GrandBarrierSynthesis`.
6. **Unified Atlas (`prob_vs_randomness_blw94_atlas`):**
   Single-theorem capstone combining all flagship theorems, sharpness contrasts, executable
   `decide` witnesses, and all five public `PNP` bridges.
-/

namespace PNP.BLW94

/-! ## Bridge 1: `PNP.NaturalProofsBarrier` -/

/-- Computable language slicing the leading bit of `ConstructiveKarpLipton.firstHardTable` at each
input length. -/
def firstHardHeadLang : Lang := fun x =>
  (PNP.ConstructiveKarpLipton.firstHardTable x.length (x.length + 1)).headD false

/-- `firstHardHeadLang` is computable via `PNP.NaturalProofsBarrier.firstHardTable_primrec`. -/
theorem computable_firstHardHeadLang : IsComputableLang firstHardHeadLang := by
  have htable : Primrec (fun x : Word =>
      PNP.ConstructiveKarpLipton.firstHardTable x.length (x.length + 1)) :=
    PNP.NaturalProofsBarrier.firstHardTable_primrec.comp Primrec.list_length
      (Primrec.succ.comp Primrec.list_length)
  exact (primrec_word_headD.comp htable).to_comp

/-- **Bridge 1 (`blw94_bridge_natural_proofs_barrier`):**
Connects BLW94's `BPP = ALMOST(P) = REC ∩ P^R` equivalence on `firstHardHeadLang` with the
Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`) and Trunk B's
anti-largeness (`firstHardTable_useful_yet_anti_large`,
`firstHardTable_anti_large_against_quasipoly`). -/
theorem blw94_bridge_natural_proofs_barrier :
    ((InBPP firstHardHeadLang ↔ HasFullMeasure {O : Seq | OracleInP O firstHardHeadLang}) ∧
      (HasFullMeasure {O : Seq | OracleInP O firstHardHeadLang} ↔
        ∃ R : Seq, IsRandomOracle R ∧ OracleInP R firstHardHeadLang)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1) ∧
      (∀ d : Nat, ¬PNP.NaturalProofsBarrier.LargeDensity
        (PNP.NaturalProofsBarrier.isFirstHardProp S) (fun n => 2 ^ (n ^ d)))) := by
  have hBLW := blw94_almost_p_eq_bpp_via_random_oracle computable_firstHardHeadLang
  refine ⟨⟨hBLW.1, hBLW.2.1⟩, PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    fun S hS => ?_⟩
  have hU := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
  exact ⟨hU.1, hU.2.1, fun d => PNP.NaturalProofsBarrier.firstHardTable_anti_large_against_quasipoly S hS d⟩

/-! ## Bridge 2: `PNP.ConstructiveKarpLipton` -/

/-- **Bridge 2 (`blw94_bridge_constructive_karp_lipton`):**
Unites Constructive Karp–Lipton's explicit hard language `diagonalHardLang` (`¬ InPPoly`,
`¬ SATCertificate.InP`) and `constructive_karp_lipton_word_packet` with BLW94's sparse/compressible
oracle escape: `paddedOracle diagonalHardLang` places `diagonalHardLang ∈ P^S` precisely because
`paddedOracle diagonalHardLang` fails `IsRandomOracle`. -/
theorem blw94_bridge_constructive_karp_lipton :
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ¬PNP.SATCertificate.InP PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (OracleInP (paddedOracle PNP.ConstructiveKarpLipton.diagonalHardLang)
        PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ¬IsRandomOracle (paddedOracle PNP.ConstructiveKarpLipton.diagonalHardLang)) ∧
    (∀ {n₁ n₂ c k : Nat} (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
      (∀ m ≤ (PNP.SATCertificate.encodeFormula φ).length,
        ∃ C : PNP.OracleCircuit.Circuit,
          (PNP.OracleCircuit.encode C).length ≤ c * (m + 1) ^ k ∧
          PNP.ConstructiveKarpLipton.ComputesSlice C PNP.SATCertificate.satWord m) →
      (PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
        ∃ pkt : Word,
          pkt.length ≤ (2 * c + 3) * ((PNP.SATCertificate.encodeFormula φ).length + 1) ^ (k + 1) ∧
          ∀ (u : Word) (hu : u.length = n₁),
            (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
              (fun i => PNP.OracleCircuit.lookup
                (PNP.ConstructiveKarpLipton.circuitSelfReduce
                  (PNP.ConstructiveKarpLipton.packetCircuits pkt)
                  (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) :=
  ⟨⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inP⟩,
   ⟨oracleInP_paddedOracle PNP.ConstructiveKarpLipton.diagonalHardLang,
    not_isRandomOracle_paddedOracle PNP.ConstructiveKarpLipton.diagonalHardLang⟩,
   fun φ hSat => PNP.ConstructiveKarpLipton.constructive_karp_lipton_word_packet φ hSat⟩

/-! ## Bridge 3: `PNP.FiniteAutomata` -/

/-- Every explicit finite word-list DFA language (`PNP.FiniteAutomata.decideWord words`) lies in
`InP`. -/
theorem decideWord_inP (words : List Word) :
    InP (fun x => PNP.FiniteAutomata.decideWord words x) := by
  refine ⟨.memList words, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [WordProg.accepts, WordProg.eval, List.headD_cons, decide_eq_true_eq]
  exact (PNP.FiniteAutomata.decideWord_iff words x).symm

/-- **Bridge 3 (`blw94_bridge_finite_automata_almost_p`):**
Every finite-word-list regular language compiled by `PNP.FiniteAutomata` lies in `REG`, `P`, `BPP`,
`ALMOST(P)` (`HasFullMeasure`), and `P^R` for every algorithmically random oracle `R`. -/
theorem blw94_bridge_finite_automata_almost_p (words : List Word) :
    Language.IsRegular ({x | x ∈ words} : Language Bool) ∧
    InP (fun x => PNP.FiniteAutomata.decideWord words x) ∧
    InBPP (fun x => PNP.FiniteAutomata.decideWord words x) ∧
    HasFullMeasure {O : Seq | OracleInP O (fun x => PNP.FiniteAutomata.decideWord words x)} ∧
    (∀ R : Seq, IsRandomOracle R → OracleInP R (fun x => PNP.FiniteAutomata.decideWord words x)) := by
  have hP := decideWord_inP words
  have hBPP := inP_subset_inBPP hP
  exact ⟨PNP.FiniteAutomata.list_language_regular words, hP, hBPP, inBPP_subset_almostP hBPP,
    fun R hR => inBPP_subset_oracleInP_of_random hBPP hR⟩

/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 4 (`blw94_bridge_cks_aptime_pspace`):**
Connects Chandra–Kozen–Stockmeyer alternating quantifier-tree simulation (`sigma_in_dspace`,
`pspace_subset_npspace`, `npspace_subset_apspace`, `apspace_compl`) with BLW94's random-oracle
probability-1 lifting for `Σ_k^p`, `PH`, and `PSPACE`. -/
theorem blw94_bridge_cks_aptime_pspace :
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ (L : List Bool → Bool),
      (PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.APSPACE L) ∧
      (PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.APSPACE (fun x => !L x))) ∧
    (∀ {L : Lang}, IsComputableLang L →
      (∀ k : Nat,
        (HasFullMeasure {O : Seq | OracleInSigmaP O k L} ↔
          ∃ R : Seq, IsRandomOracle R ∧ OracleInSigmaP R k L)) ∧
      (HasFullMeasure {O : Seq | OracleInPH O L} ↔
        ∃ R : Seq, IsRandomOracle R ∧ OracleInPH R L) ∧
      (HasFullMeasure {O : Seq | OracleInPSPACE O L} ↔
        ∃ R : Seq, IsRandomOracle R ∧ OracleInPSPACE R L)) :=
  ⟨fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex,
   fun _ => ⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.npspace_subset_apspace
      (PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h),
    PNP.CKSAPTimeEqPSPACETheorem.apspace_compl⟩,
   fun hL => ⟨fun k => (blw94_almost_sigmaP_via_random_oracle k hL).1,
    (blw94_almost_ph_via_random_oracle hL).1,
    (blw94_almost_pspace_via_random_oracle hL).1⟩⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Isolated Peano Consistency) -/

/-- **Bridge 5 (`blw94_bridge_grand_barrier_synthesis`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this bridge and
the unified Atlas, uniting BLW94's probability-vs.-randomness equivalence, `ALMOST(P) = BPP`, and
random-oracle `NP`-hardness collapse with the choice-free constructive separations and four-barrier
synthesis of `PNP.GrandBarrierSynthesis`. -/
theorem blw94_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {𝒞 : Set Seq}, ClosedUnderFiniteVariations 𝒞 → ClosedUnderPrefixShifts 𝒞 →
        IsEffectiveSigma02 𝒞 →
        (HasFullMeasure 𝒞 ↔ ∃ R : Seq, IsRandomOracle R ∧ R ∈ 𝒞) ∧
        (HasFullMeasure 𝒞 ↔ ∀ R : Seq, IsRandomOracle R → R ∈ 𝒞)) ∧
      ((∀ L : Lang, InNP L → InBPP L) ↔
        ∃ R : Seq, IsRandomOracle R ∧ ∀ L : Lang, InNP L → OracleInP R L)) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S))) := by
  have hChoiceFree := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hFour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun hfv hsh hSig => blw94_prob_one_iff_all_random hfv hsh hSig,
      blw94_np_subset_bpp_iff_random_p_hard_for_np.1⟩,
    ⟨hChoiceFree.1, hChoiceFree.2.1⟩,
    ⟨⟨hFour.1.1.1, hFour.1.1.2.2.2.2.2.2⟩, hFour.2.2.2.1, hFour.2.2.2.2.2.1⟩⟩

/-! ## Unified Capstone: Book–Lutz–Wagner (1994) Probability vs. Randomness Atlas -/

/-- **Unified Book–Lutz–Wagner (1994) Probability vs. Randomness Atlas
(`prob_vs_randomness_blw94_atlas`):**
Master capstone theorem uniting:
1. **Flagship Theorem 1:** `μ(𝒞) = 1 ↔ ∃ R random, R ∈ 𝒞 ↔ ∀ R random, R ∈ 𝒞` for finite-variation
   and prefix-shift closed effective `Σ⁰_2` oracle classes;
2. **Flagship Theorem 2:** `ALMOST(P) = BPP = REC ∩ P^R`, `ALMOST(NP_oblivious) ⊆ AM`, and
   random-oracle lifting for `NP`, `Σ_k^p`, `PH`, and `PSPACE`;
3. **Flagship Theorem 3:** Random-oracle uselessness (`L ∈ REC \ BPP → ∀ R random, L ∉ P^R`),
   unconditional `NP ⊆ BPP ↔ ∃ R random, NP ⊆ P^R`, and `P = NP` random-oracle characterizations;
4. **Sharpness Counterexamples (3) & Executable `decide` Witnesses (4);**
5. **All 5 Live Public `PNP` Bridges** (`NaturalProofsBarrier`, `ConstructiveKarpLipton`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, `GrandBarrierSynthesis`). -/
theorem prob_vs_randomness_blw94_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1 (Book–Lutz–Wagner 1994 Probability vs. Randomness):
    (∀ {𝒞 : Set Seq}, ClosedUnderFiniteVariations 𝒞 → ClosedUnderPrefixShifts 𝒞 →
      IsEffectiveSigma02 𝒞 →
      (HasFullMeasure 𝒞 ↔ ∃ R : Seq, IsRandomOracle R ∧ R ∈ 𝒞) ∧
      (HasFullMeasure 𝒞 ↔ ∀ R : Seq, IsRandomOracle R → R ∈ 𝒞)) ∧
    -- (2) Flagship Theorem 2 (`ALMOST(P) = BPP`, `ALMOST(NP_oblivious) ⊆ AM`, `PH`/`PSPACE`):
    ((∀ {L : Lang}, IsComputableLang L →
        (InBPP L ↔ HasFullMeasure {O : Seq | OracleInP O L}) ∧
        (HasFullMeasure {O : Seq | OracleInP O L} ↔
          ∃ R : Seq, IsRandomOracle R ∧ OracleInP R L) ∧
        (HasFullMeasure {O : Seq | OracleInP O L} ↔
          ∀ R : Seq, IsRandomOracle R → OracleInP R L)) ∧
      (∀ {L : Lang}, HasFullMeasure {O : Seq | OracleInNPOblivious O L} → InAM L)) ∧
    -- (3) Flagship Theorem 3 (Random-Oracle `P = NP` & `NP ⊆ BPP` Collapse):
    (((∀ L : Lang, InNP L → InBPP L) ↔
        ∃ R : Seq, IsRandomOracle R ∧ ∀ L : Lang, InNP L → OracleInP R L) ∧
      (((∀ L : Lang, InNP L ↔ InP L) ∧ (∀ L : Lang, InBPP L ↔ InP L)) ↔
        ((∀ L : Lang, InBPP L → InP L) ∧
          ∃ R : Seq, IsRandomOracle R ∧ ∀ L : Lang, InNP L → OracleInP R L)) ∧
      (∀ {L : Lang}, IsComputableLang L → ¬ InBPP L →
        ∀ R : Seq, IsRandomOracle R → ¬ OracleInP R L)) ∧
    -- (4) Sharpness Counterexamples (3) & `decide` Witnesses (4):
    ((¬ ClosedUnderFiniteVariations (Cyl [true]) ∧ ¬ HasFullMeasure (Cyl [true])) ∧
      (¬ IsRandomOracle tallyOracle) ∧
      (((allWordsOfLen 4).map cylWeight4).sum = 16 ∧
        ((allWordsOfLen 4).filter (fun w => listCoversWord [[false]] w)).length = 8 ∧
        countTrueWords 6 (fun bs => decide (3 ≤ 2 * countChunkTrue
          (fun w => w.getD 0 false || w.getD 1 false) 2 3 bs)) = 54 ∧
        patchPrefix {0, 2} (patchPrefix {0, 2} [true, false, true, false]) =
          [true, false, true, false])) ∧
    -- (5) All 5 Live Public `PNP` Bridges:
    (((InBPP firstHardHeadLang ↔ HasFullMeasure {O : Seq | OracleInP O firstHardHeadLang}) ∧
        (HasFullMeasure {O : Seq | OracleInP O firstHardHeadLang} ↔
          ∃ R : Seq, IsRandomOracle R ∧ OracleInP R firstHardHeadLang)) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        OracleInP (paddedOracle PNP.ConstructiveKarpLipton.diagonalHardLang)
          PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        ¬IsRandomOracle (paddedOracle PNP.ConstructiveKarpLipton.diagonalHardLang)) ∧
      (∀ words : List Word,
        Language.IsRegular ({x | x ∈ words} : Language Bool) ∧
        HasFullMeasure {O : Seq | OracleInP O (fun x => PNP.FiniteAutomata.decideWord words x)}) ∧
      (∀ (L : List Bool → Bool),
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.APSPACE L) ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar))) := by
  have hS1 := blw94_non_invariant_class_escape
  have hS3 := blw94_compressible_oracle_nonrandom
  have hW1 := blw94_witness_cylinder_conservation_4bit
  have hW2 := blw94_witness_ml_level1_vs_level2_4bit
  have hW3 := blw94_witness_bpp_majority_4bit
  have hW4 := blw94_witness_finite_variation_patch_4bit
  have hB1 := blw94_bridge_natural_proofs_barrier
  have hB2 := blw94_bridge_constructive_karp_lipton
  have hB4 := blw94_bridge_cks_aptime_pspace
  have hB5 := blw94_bridge_grand_barrier_synthesis
  exact ⟨fun hfv hsh hSig => blw94_prob_one_iff_all_random hfv hsh hSig,
    ⟨fun hL => blw94_almost_p_eq_bpp_via_random_oracle hL,
     fun hFull => blw94_almost_np_oblivious_subset_am hFull⟩,
    ⟨blw94_np_subset_bpp_iff_random_p_hard_for_np.1,
     blw94_p_eq_np_iff_bpp_and_random_p_hard,
     fun hC hNB => blw94_fixed_lang_random_uselessness hC hNB⟩,
    ⟨⟨hS1.2.2.1, hS1.2.2.2⟩, hS3.1, ⟨hW1.1, hW2.1, hW3.2.2.1, hW4.2.1⟩⟩,
    ⟨hB1.1,
     ⟨hB2.1.1, hB2.2.1.1, hB2.2.1.2⟩,
     fun words => let h3 := blw94_bridge_finite_automata_almost_p words; ⟨h3.1, h3.2.2.2.1⟩,
     fun L h => (hB4.2.1 L).1 h,
     hB5.2.2.1⟩⟩

end PNP.BLW94
