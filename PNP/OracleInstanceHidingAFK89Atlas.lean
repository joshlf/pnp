/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AFK89SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.MerlinArthurProofSystemsAndCollapse
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Abadi–Feigenbaum–Kilian (1989) Unified Atlas and Five Public `PNP` Bridges

This module unites the complete formalization of Martín Abadi, Joan Feigenbaum, and Joe Kilian,
*"On hiding information from an oracle"*, *Journal of Computer and System Sciences* **39**(1):21–50,
1989 (`doi:10.1016/0022-0000(89)90018-4`) across our three core modules
(`AFK89InstanceHidingModelCore`, `AFK89NoNPHardHidingAndPHCollapseCore`,
`AFK89SharpnessAndWitnessTheorem`) with five live public `PNP` repository bridges:

1. **Bridge 1 (`PNP.ConstructiveKarpLipton`):** Pairs AFK89's `NP`-hard `1`-oracle instance-hiding
   impossibility and `PH = Σ₃ᵖ = Π₃ᵖ` collapse with constructive Karp–Lipton (`InPPoly satWord ⇒
   Π₂ ↔ Σ₂`), uniform-to-nonuniform compilation (`InP ⇒ InPPoly`), and the constructive Shannon
   separation `¬InPPoly diagonalHardLang`.
2. **Bridge 2 (`PNP.MerlinArthurProofSystemsAndCollapse`):** Connects AFK89's non-uniform
   `AM/poly ∩ coAM/poly` advice collapse (`Σ₃ᵖ`) with uniform `InBM_AM` embeddings into
   `InCoreAMPoly` and the uniform Boppana–Håstad–Zachos collapse (`coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ`).
3. **Bridge 3 (`PNP.FiniteAutomata`):** Proves constructively that every language in `InP`—and in
   particular every finite-list compiled DFA decider `FiniteAutomata.decideWord words`—lies in `InP`
   and `InPPoly` and admits an explicit `0`-random-bit, constant-query (`0`-oracle) `0`-error
   perfect length-hiding instance-hiding scheme.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects AFK89's `PH = Σ₃ᵖ = Π₃ᵖ` collapse ceiling
   with the Chandra–Kozen–Stockmeyer `APTIME = PSPACE` simulations and `Σ_k ⊆ APTIME ⊆ PSPACE`
   quantifier-block space bounds.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites AFK89's `1`-oracle hiding impossibility and
   `PH = Σ₃ᵖ` collapse with the choice-free constructive separations (active-variable SAT
   equivalence and `¬InPPoly diagonalHardLang`) and the four-barrier synthesis (isolating
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and the
   unified atlas theorem).
-/

set_option autoImplicit false

namespace PNP.OracleInstanceHidingAFK89Atlas

open PNP.AFK89InstanceHidingModelCore (FinDist OneOracleIH afk89_zmod_additive_hom_hiding
  afk89_zmod_units_hom_hiding afk89_qr_prime_one_bit_hiding afk89_qr_prime_perfect_hiding)
open PNP.AFK89NoNPHardHidingAndPHCollapseCore (PolyTimeOneOracleIH ExactPolyTimeOneOracleIH
  PolyTimeLengthHidingIH PolyTimeLogLeakageIH IsNPHard satWord_isNPHard
  afk89_exact_one_oracle_hiding_in_np_inter_conp_poly
  afk89_log_leakage_in_am_inter_coam_poly afk89_log_leakage_in_np_inter_conp_poly
  afk89_one_oracle_hiding_in_am_inter_coam_poly afk89_one_oracle_hiding_in_np_inter_conp_poly
  afk89_np_hard_log_leakage_implies_ph_sigma3 afk89_np_hard_one_oracle_hiding_implies_ph_sigma3
  afk89_ph_noncollapse_implies_no_np_hard_hiding)
open PNP.AFK89SharpnessAndWitnessTheorem (MultiOracleIH bitXorWord
  afk89_identity_leakage_trivial afk89_polytime_identity_leakage_trivial
  afk89_satWord_identity_leakage_trivial afk89_two_oracle_additive_hiding
  afk89_multi_oracle_universal_hiding afk89_half_error_trivial
  witness_zmod5_additive_blinding_uniform witness_zmod7_qr_orbit_invariance
  witness_fin8_two_oracle_xor_marginal_uniform witness_fin4_advice_table_reconstruction
  witness_fin_diff_deg2_zmod5)
open PNP.ImpagliazzoFiveWorldsCore (InP satInP_iff_inP inP_implies_bmPolyTimeBool
  bmPolyTimeBool_implies_inP)
open PNP.BogdanovTrevisanAMDerandCore (InCoNP InNPPoly InCoNPPoly InCoreAMPoly InCoreCoAMPoly
  core_orBit core_eqBit)
open PNP.SecondOrderPHHierarchy (InBM_SigmaP InBM_PiP InBM_PH)
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  core_id core_const core_fst core_fst_of core_comp)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.SATCertificate (satWord)

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Bridge 1 — Constructive Karp–Lipton and Non-Uniform Circuit Separations -/

/-- **Bridge 1 (`PNP.ConstructiveKarpLipton`):**
Pairs AFK89's `NP`-hard `1`-oracle instance-hiding `PH = Σ₃ᵖ = Π₃ᵖ` collapse and `PH`-noncollapse
impossibility with `ConstructiveKarpLipton`'s `InPPoly satWord ⇒ Π₂ ↔ Σ₂` collapse, uniform-to-
nonuniform compilation `SATCertificate.InP L → InPPoly L`, and constructive Shannon non-uniform
lower bound `¬InPPoly diagonalHardLang`. -/
theorem afk89_bridge_constructive_karp_lipton :
    -- (1) AFK89 `NP`-hard `O(log n)`-leakage `1`-oracle hiding ⇒ `PH = Σ₃ᵖ = Π₃ᵖ`:
    (∀ (f : Word → Bool), IsNPHard f → PolyTimeLogLeakageIH f →
      (∀ L : Word → Bool, InBM_PH L → InBM_SigmaP 3 L) ∧
      (∀ (m : Nat) (L : Word → Bool), InBM_PiP m L → InBM_SigmaP 3 L) ∧
      (∀ L : Word → Bool, InBM_SigmaP 3 L ↔ InBM_PiP 3 L) ∧
      (∀ L : Word → Bool, InCoNP L → InNPPoly L) ∧
      InCoNPPoly satWord) ∧
    -- (2) Non-collapse `PH ≠ Σ₃ᵖ` ⇒ no `NP`-hard language admits `1`-oracle `O(log n)` hiding:
    ((∃ L : Word → Bool, InBM_PH L ∧ ¬InBM_SigmaP 3 L) →
      ∀ f : Word → Bool, IsNPHard f → ¬PolyTimeLogLeakageIH f) ∧
    -- (3) Constructive Karp–Lipton (`InPPoly satWord ⇒ Π₂ ↔ Σ₂`):
    (PNP.ConstructiveKarpLipton.InPPoly satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    -- (4) Constructive uniform-to-nonuniform inclusion `InP ⊆ InPPoly`:
    (∀ L : Word → Bool, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    -- (5) Unconditional constructive Shannon separation `¬InPPoly diagonalHardLang`:
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun _ hHard hS =>
      let ⟨_, ⟨hSatCoNP, hAllCoNP⟩, _, _, hPH3, hm3, hEq3⟩ :=
        afk89_np_hard_log_leakage_implies_ph_sigma3 hHard hS
      ⟨hPH3, hm3, hEq3, hAllCoNP, hSatCoNP⟩,
   fun hNC => (afk89_ph_noncollapse_implies_no_np_hard_hiding (Or.inl hNC)).1,
   fun hPPoly => PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 hPPoly,
   fun _ hP => PNP.ConstructiveKarpLipton.inP_implies_inPPoly hP,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩

/-! ## Section 2: Bridge 2 — Merlin–Arthur Proof Systems and `AM/poly ∩ coAM/poly` Collapse -/

/-- **Bridge 2 (`PNP.MerlinArthurProofSystemsAndCollapse`):**
Connects AFK89's non-uniform `AM/poly ∩ coAM/poly` advice collapse (yielding `PH = Σ₃ᵖ` for
`NP`-hard languages) with `MerlinArthurProofSystems`: uniform `InBM_AM` embeds into `InCoreAMPoly`,
while uniform `coNP ⊆ AM` (or `coSatWord ∈ InBM_AM`) triggers the tighter Boppana–Håstad–Zachos
collapse `PH = Σ₂ᵖ = Π₂ᵖ`. -/
theorem afk89_bridge_merlin_arthur :
    -- (1) AFK89 `O(log n)`-leakage `1`-oracle hiding ⇒ `AM/poly ∩ coAM/poly` & `NP/poly ∩ coNP/poly`:
    (∀ (f : Word → Bool), PolyTimeLogLeakageIH f →
      (InCoreAMPoly f ∧ InCoreCoAMPoly f) ∧ (InNPPoly f ∧ InCoNPPoly f)) ∧
    -- (2) Uniform `InBM_AM` embeds into `InCoreAMPoly`:
    (∀ L : Word → Bool, PNP.MerlinArthurProofSystems.InBM_AM L → InCoreAMPoly L) ∧
    -- (3) Uniform BHZ collapse `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ`:
    ((∀ K : Word → Bool, InCoNP K → PNP.MerlinArthurProofSystems.InBM_AM K) →
      (∀ L : Word → Bool, InBM_PH L → InBM_SigmaP 2 L) ∧
      (∀ (m : Nat) (L : Word → Bool), InBM_PiP m L → InBM_SigmaP 2 L) ∧
      (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) ∧
      ((∀ L : Word → Bool, InCoNP L → InNPPoly L) ∧ InCoNPPoly satWord)) ∧
    -- (4) Triggering BHZ from `coSatWord ∈ InBM_AM`:
    (PNP.MerlinArthurProofSystems.InBM_AM PNP.OptimalProofSystems.coSatWord →
      (∀ L : Word → Bool, InBM_PH L → InBM_SigmaP 2 L) ∧
      (∀ (m : Nat) (L : Word → Bool), InBM_PiP m L → InBM_SigmaP 2 L) ∧
      (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) ∧
      ((∀ L : Word → Bool, InCoNP L → InNPPoly L) ∧ InCoNPPoly satWord)) :=
  ⟨fun _ hS => ⟨afk89_log_leakage_in_am_inter_coam_poly hS,
      afk89_log_leakage_in_np_inter_conp_poly hS⟩,
   fun _ hAM => PNP.MerlinArthurProofSystems.inBM_AM_to_inCoreAMPoly hAM,
   fun hCoAM => PNP.MerlinArthurProofSystems.coNP_in_AM_implies_ph_collapse_sigma2 hCoAM,
   fun hCo => PNP.MerlinArthurProofSystems.coSatWord_in_AM_implies_ph_collapse_sigma2 hCo⟩

/-! ## Section 3: Bridge 3 — Regular Languages in `InP` with Trivial `0`-Oracle Perfect Hiding -/

/-- Every language `L` in `InP` admits an explicit `0`-random-bit, constant-query (`0`-oracle,
`E = fun _ => []`, `B = fun _ => []`), `0`-error perfect length-hiding `ExactPolyTimeOneOracleIH`
scheme (the client simply computes `L x` locally without revealing anything to the oracle). -/
noncomputable def inP_implies_exact_zero_oracle_hiding {L : Word → Bool} (hP : InP L) :
    ExactPolyTimeOneOracleIH L (fun _ => []) where
  E := fun _ => []
  D := fun z => [L (fstWord (fstWord z))]
  B := fun _ => []
  cr := 0
  kr := 0
  ca := 0
  ka := 0
  hE := core_const []
  hD := by
    have hL : CorePolyTimeFn (fun x => [L x]) :=
      (corePolyTimeFn_iff_bmPolyTimeFn (fun x => [L x])).mpr (inP_implies_bmPolyTimeBool hP)
    exact core_comp hL (core_fst_of core_fst)
  hB_len := fun _ => Nat.zero_le _
  hides := fun _ _ _ _ _ => rfl
  correct := fun x => by
    simp only [Nat.zero_mul, fstWord_pairWord, decide_true, Bool.not_true, wordsOfLen,
      List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.length_nil,
      Nat.mul_zero, Nat.zero_le]
  exact := fun x r _ => by
    simp only [fstWord_pairWord]

/-- Helper: compiling membership in any fixed finite word list `words : List Word` into
`CorePolyTimeFn` by structural induction on `words` via `core_eqBit` and `core_orBit`. -/
private theorem core_mem_wordList (words : List Word) :
    CorePolyTimeFn (fun x => [decide (x ∈ words)]) := by
  induction words with
  | nil =>
      exact (core_const [false]).of_eq fun _ => rfl
  | cons w ws ih =>
      have heq : CorePolyTimeFn (fun x => [decide (x = w)]) :=
        core_eqBit core_id (core_const w)
      exact (core_orBit heq ih).of_eq fun x => by
        by_cases h1 : x = w <;> by_cases h2 : x ∈ ws <;> simp [h1, h2]

/-- Every compiled finite-list DFA decider `FiniteAutomata.decideWord words` lies in `InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  have hcore : CorePolyTimeFn (fun x => [PNP.FiniteAutomata.decideWord words x]) :=
    (core_mem_wordList words).of_eq fun x => by
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [PNP.FiniteAutomata.decideWord_iff, decide_eq_true_eq]
  exact bmPolyTimeBool_implies_inP ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore)

/-- **Bridge 3 (`PNP.FiniteAutomata`):**
Every finite word list `words : List Word` defines a regular language recognized by the compiled
DFA `FiniteAutomata.compile words`, whose executable decider `FiniteAutomata.decideWord words`
lies in `InP` and `InPPoly` and admits an explicit `0`-random-bit, constant-query (`0`-oracle)
`0`-error perfect length-hiding instance-hiding scheme (`ExactPolyTimeOneOracleIH`). -/
theorem afk89_bridge_finite_automata (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    (∀ x : Word, PNP.FiniteAutomata.decideWord words x = true ↔ x ∈ words) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    PNP.ConstructiveKarpLipton.InPPoly (PNP.FiniteAutomata.decideWord words) ∧
    ∃ S : ExactPolyTimeOneOracleIH (PNP.FiniteAutomata.decideWord words) (fun _ => []),
      (∀ z : Word, S.E z = []) ∧ (∀ q : Word, S.B q = []) ∧ S.cr = 0 ∧ S.kr = 0 := by
  have hP : InP (PNP.FiniteAutomata.decideWord words) := finiteAutomata_decideWord_inP words
  refine ⟨PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.decideWord_iff words,
    hP,
    PNP.ConstructiveKarpLipton.inP_implies_inPPoly ((satInP_iff_inP _).mpr hP),
    inP_implies_exact_zero_oracle_hiding hP,
    fun _ => rfl, fun _ => rfl, rfl, rfl⟩

/-! ## Section 4: Bridge 4 — `CKSAPTimeEqPSPACETheorem` (`PH ⊆ PSPACE = APTIME` Ceiling) -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects AFK89's `PH = Σ₃ᵖ = Π₃ᵖ` collapse ceiling with the Chandra–Kozen–Stockmeyer (1981)
alternating-time/polynomial-space characterization (`APTIME ⊆ PSPACE`, `PSPACE ⊆ NPSPACE`,
`APTIME` complement closure, and `Σ_k ⊆ APTIME ⊆ PSPACE` quantifier-block path-replay space
bounds). -/
theorem afk89_bridge_cks_aptime_pspace :
    -- (1) AFK89 `NP`-hard `1`-oracle hiding collapses `PH` to `Σ₃ᵖ = Π₃ᵖ`:
    (∀ (f : Word → Bool), IsNPHard f → PolyTimeLengthHidingIH f →
      (∀ L : Word → Bool, InBM_PH L → InBM_SigmaP 3 L) ∧
      (∀ L : Word → Bool, InBM_SigmaP 3 L ↔ InBM_PiP 3 L)) ∧
    -- (2) CKS `APTIME ⊆ PSPACE`, `PSPACE ⊆ NPSPACE`, and `APTIME` complement closure:
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init
                (x.length ^ k + k) [] = L x ∧
            ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
                (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    -- (3) CKS `Σ_k ⊆ APTIME ⊆ PSPACE` quantifier-block stack-depth ceiling:
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨fun _ hHard hS =>
      let ⟨_, _, _, _, hPH3, _, hEq3⟩ := afk89_np_hard_one_oracle_hiding_implies_ph_sigma3 hHard hS
      ⟨hPH3, hEq3⟩,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis (Isolated `Peano` Consistency) -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Unites AFK89's `1`-oracle hiding impossibility and `PH = Σ₃ᵖ` collapse with the choice-free
constructive separations (`satActiveVars = sat` and `¬InPPoly diagonalHardLang`, projecting strictly
the non-excluded conjuncts `.1` and `.2.1`) and the four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`). The arithmetic consistency premise
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this bridge
and the unified atlas theorem below. -/
theorem afk89_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) AFK89 `NP`-hard `1`-oracle hiding ⇒ `PH = Σ₃ᵖ = Π₃ᵖ`, plus `PH ≠ Σ₃ᵖ` impossibility:
    ((∀ (f : Word → Bool), IsNPHard f → PolyTimeLogLeakageIH f →
        (∀ L : Word → Bool, InBM_PH L → InBM_SigmaP 3 L) ∧
        (∀ L : Word → Bool, InBM_SigmaP 3 L ↔ InBM_PiP 3 L) ∧
        InCoNPPoly satWord) ∧
      ((∃ L : Word → Bool, InBM_PH L ∧ ¬InBM_SigmaP 3 L) →
        ∀ f : Word → Bool, IsNPHard f → ¬PolyTimeLogLeakageIH f)) ∧
    -- (2) Choice-free constructive separations (`.1` and `.2.1` of `GrandBarrierSynthesis`):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Four-barrier & escape-route synthesis (`Relativization`, `Natural Proofs`,
    --     `Indirect Diagonalization`, `Williams Frontier & Meta-Complexity`):
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q =
          PNP.CircuitClosureOracle.bstar q) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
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
        (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨⟨fun _ hHard hS =>
        let ⟨_, ⟨hSatCoNP, _⟩, _, _, hPH3, _, hEq3⟩ :=
          afk89_np_hard_log_leakage_implies_ph_sigma3 hHard hS
        ⟨hPH3, hEq3, hSatCoNP⟩,
      fun hNC => (afk89_ph_noncollapse_implies_no_np_hard_hiding (Or.inl hNC)).1⟩,
    ⟨hcore.1, hcore.2.1⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

/-! ## Section 6: Unified Abadi–Feigenbaum–Kilian (1989) Grand Atlas Theorem -/

/-- **Unified Abadi–Feigenbaum–Kilian (1989) Oracle Instance-Hiding Atlas (`oracle_instance_hiding_afk89_atlas`):**
Master theorem assembling all pillars of Abadi, Feigenbaum, and Kilian (*JCSS* **39**(1):21–50,
1989, `doi:10.1016/0022-0000(89)90018-4`) together with its sharpness contrasts, kernel-checked
(`decide`) finite witnesses, and all five live public `PNP` repository bridges:
1. Positive `0`-error perfect `1`-oracle algebraic hiding schemes (`ZMod p` additive,
   multiplicative-unit, and `QR_p` `1`-bit and `0`-bit hiding);
2. Flagship AFK89 `1`-oracle hiding collapses (`exact` ⇒ `NP/poly ∩ coNP/poly`, bounded-error
   `O(log n)`-leakage ⇒ `AM/poly ∩ coAM/poly` & `NP/poly ∩ coNP/poly`, `NP`-hard ⇒ `PH = Σ₃ᵖ = Π₃ᵖ`,
   and `PH ≠ Σ₃ᵖ` ⇒ no `NP`-hard `1`-oracle hiding);
3. Sharpness contrasts (`L = id` trivial for `satWord`, `2`-oracle XOR linear hiding,
   `(n + 1)`-oracle universal Boolean hiding via finite differences, and `ε = 1/2` coin-flip);
4. Five executable `decide`-checked finite witnesses;
5. All five live public `PNP` bridges (`ConstructiveKarpLipton`,
   `MerlinArthurProofSystemsAndCollapse`, `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and
   `GrandBarrierSynthesis`). -/
theorem oracle_instance_hiding_afk89_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Positive algebraic `0`-error `1`-oracle hiding (`ZMod m` additive, units, `QR_p` 0-bit):
    ((∀ (m : ℕ) [NeZero m] (g : ZMod m → ZMod m),
        (∀ a b : ZMod m, g (a + b) = g a + g b) →
        Nonempty (OneOracleIH g (fun _ : ZMod m => ()) 0)) ∧
      (∀ (m : ℕ) [NeZero m] {G : Type} [Group G] [DecidableEq G] (φ : (ZMod m)ˣ → G),
        (∀ a b : (ZMod m)ˣ, φ (a * b) = φ a * φ b) →
        Nonempty (OneOracleIH φ (fun _ : (ZMod m)ˣ => ()) 0)) ∧
      (∀ (p : ℕ) [Fact (Nat.Prime p)] (z : (ZMod p)ˣ),
        ¬PNP.AFK89InstanceHidingModelCore.IsQRUnit z →
        Nonempty (OneOracleIH (PNP.AFK89InstanceHidingModelCore.isQRUnitBool p)
          (fun _ : (ZMod p)ˣ => ()) 0))) ∧
    -- (2) Flagship AFK89 `1`-oracle hiding collapses & `NP`-hard impossibility:
    ((∀ (f : Word → Bool), ExactPolyTimeOneOracleIH f (fun _ => []) →
        InNPPoly f ∧ InCoNPPoly f) ∧
      (∀ (f : Word → Bool), PolyTimeLogLeakageIH f →
        (InCoreAMPoly f ∧ InCoreCoAMPoly f) ∧ (InNPPoly f ∧ InCoNPPoly f)) ∧
      (∀ (f : Word → Bool), IsNPHard f → PolyTimeLogLeakageIH f →
        (∀ L : Word → Bool, InBM_PH L → InBM_SigmaP 3 L) ∧
        (∀ (m : Nat) (L : Word → Bool), InBM_PiP m L → InBM_SigmaP 3 L) ∧
        (∀ L : Word → Bool, InBM_SigmaP 3 L ↔ InBM_PiP 3 L) ∧
        (∀ L : Word → Bool, InCoNP L → InNPPoly L) ∧
        InCoNPPoly satWord) ∧
      ((∃ L : Word → Bool, InBM_PH L ∧ ¬InBM_SigmaP 3 L) →
        ∀ f : Word → Bool, IsNPHard f → ¬PolyTimeLogLeakageIH f)) ∧
    -- (3) Sharpness contrasts (`L = id`, `2`-oracle XOR, `(n + 1)`-oracle universal, `ε = 1/2`):
    (Nonempty (ExactPolyTimeOneOracleIH satWord id) ∧
      (∀ (f : Word → Bool),
        (∀ u v : Word, u.length = v.length → f (bitXorWord u v) = xor (f u) (f v)) →
        Nonempty (MultiOracleIH 2 f List.length 0)) ∧
      (∀ (n p : ℕ) [Fact (Nat.Prime p)], n + 1 < p → ∀ f : (Fin n → Bool) → Bool,
        Nonempty (MultiOracleIH (n + 1) f (fun _ => ()) 0)) ∧
      (∀ (X : Type) (f : X → Bool),
        Nonempty (OneOracleIH f (fun _ : X => ()) (1 / 2 : ℚ)))) ∧
    -- (4) Five executable `decide`-checked finite witnesses:
    (((∀ x y q : ZMod 5,
        ((List.finRange 5).filter fun r : Fin 5 => decide (x + (r.val : ZMod 5) = q)).length =
        ((List.finRange 5).filter fun r : Fin 5 => decide (y + (r.val : ZMod 5) = q)).length) ∧
        (∀ x r : ZMod 5, 3 * (x + r) - 3 * r = 3 * x)) ∧
      (let nz7 : List (ZMod 7) := [1, 2, 3, 4, 5, 6];
        let isQR7 : ZMod 7 → Bool := fun a => nz7.any (fun s => decide (s ^ 2 = a));
        (∀ x ∈ nz7, ∀ r ∈ nz7, isQR7 (x * r ^ 2) = isQR7 x) ∧
        (∀ x ∈ nz7, ∀ y ∈ nz7, isQR7 x = isQR7 y →
          ∀ q ∈ nz7,
            (nz7.filter fun r => decide (x * r ^ 2 = q)).length =
            (nz7.filter fun r => decide (y * r ^ 2 = q)).length)) ∧
      (let parity3 : Nat → Bool := fun v =>
          xor (Nat.testBit v 0) (xor (Nat.testBit v 1) (Nat.testBit v 2));
        (∀ x y q : Fin 8,
          ((List.finRange 8).filter fun r : Fin 8 => decide (r.val = q.val)).length =
          ((List.finRange 8).filter fun r : Fin 8 => decide (r.val = q.val)).length ∧
          ((List.finRange 8).filter fun r : Fin 8 => decide (x.val ^^^ r.val = q.val)).length =
          ((List.finRange 8).filter fun r : Fin 8 => decide (y.val ^^^ r.val = q.val)).length) ∧
        (∀ x r : Fin 8, xor (parity3 r.val) (parity3 (x.val ^^^ r.val)) = parity3 x.val)) ∧
      (let f : Fin 4 → Bool := fun x => decide (x.val % 2 = 1);
        let E : Fin 4 → Fin 4 → Fin 4 := fun x r => ⟨(x.val + r.val) % 4, Nat.mod_lt _ (by decide)⟩;
        let D : Fin 4 → Fin 4 → Bool → Bool := fun _ r a => xor a (decide (r.val % 2 = 1));
        let q₀ : Fin 4 := ⟨0, by decide⟩;
        let a₀ : Bool := f q₀;
        ∀ x : Fin 4,
          (∃ r : Fin 4, E x r = q₀ ∧ D x r a₀ = f x) ∧
          (∀ r : Fin 4, E x r = q₀ → D x r a₀ = f x)) ∧
      (∀ c₀ c₁ c₂ : ZMod 5,
        let P : ZMod 5 → ZMod 5 := fun t => c₀ + c₁ * t + c₂ * t ^ 2;
        3 * P 1 - 3 * P 2 + P 3 = P 0)) ∧
    -- (5) Five live public `PNP` bridges (`ConstructiveKarpLipton`, `MerlinArthur`,
    --     `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, `GrandBarrierSynthesis`):
    ((¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        (∀ L : Word → Bool, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L)) ∧
      (∀ L : Word → Bool, PNP.MerlinArthurProofSystems.InBM_AM L → InCoreAMPoly L) ∧
      (∀ words : List Word,
        Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
        InP (PNP.FiniteAutomata.decideWord words) ∧
        ∃ S : ExactPolyTimeOneOracleIH (PNP.FiniteAutomata.decideWord words) (fun _ => []),
          (∀ z : Word, S.E z = []) ∧ (∀ q : Word, S.B q = []) ∧ S.cr = 0 ∧ S.kr = 0) ∧
      (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f)) := by
  have hb1 := afk89_bridge_constructive_karp_lipton
  have hb2 := afk89_bridge_merlin_arthur
  have hb4 := afk89_bridge_cks_aptime_pspace
  have hb5 := afk89_bridge_grand_barrier_synthesis
  refine ⟨⟨fun m _ g hadd => ⟨afk89_zmod_additive_hom_hiding m g hadd⟩,
      fun m _ _ _ _ φ hmul => ⟨afk89_zmod_units_hom_hiding m φ hmul⟩,
      fun p _ z hz => ⟨afk89_qr_prime_perfect_hiding p z hz⟩⟩,
    ⟨fun _ hS => afk89_exact_one_oracle_hiding_in_np_inter_conp_poly ⟨hS⟩,
      fun _ hS => ⟨afk89_log_leakage_in_am_inter_coam_poly hS,
        afk89_log_leakage_in_np_inter_conp_poly hS⟩,
      hb1.1,
      hb1.2.1⟩,
    ⟨afk89_satWord_identity_leakage_trivial,
      fun f hlin => ⟨afk89_two_oracle_additive_hiding f hlin⟩,
      fun n p _ hp f => ⟨afk89_multi_oracle_universal_hiding n p hp f⟩,
      fun X f => ⟨afk89_half_error_trivial f⟩⟩,
    ⟨witness_zmod5_additive_blinding_uniform,
      witness_zmod7_qr_orbit_invariance,
      witness_fin8_two_oracle_xor_marginal_uniform,
      witness_fin4_advice_table_reconstruction,
      witness_fin_diff_deg2_zmod5⟩,
    ⟨⟨hb1.2.2.2.2, hb1.2.2.2.1⟩,
      hb2.2.1,
      fun words =>
        let hf := afk89_bridge_finite_automata words
        ⟨hf.1, hf.2.2.1, hf.2.2.2.2⟩,
      fun m V k ex => (hb4.2.2 m V k ex).1,
      hb5.2.1.1⟩⟩

end PNP.OracleInstanceHidingAFK89Atlas
