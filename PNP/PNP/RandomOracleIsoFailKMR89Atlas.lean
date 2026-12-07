/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.KMR89RandomOracleAndScramblerCore
import PNP.KMR89IsomorphismFailureTheoremCore
import PNP.KMR89SharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Kurtz–Mahaney–Royer (1989/1995) Random-Oracle Isomorphism Failure Atlas

This atlas module packages the complete formalization of **Stuart A. Kurtz, Stephen R. Mahaney,
and James S. Royer (1989/1995)**, *"The isomorphism conjecture fails relative to a random oracle"*
(*Journal of the ACM* **42**(2):401–420, `doi:10.1145/201019.201030`; preliminary version in
*21st ACM STOC '89*, pp. 157–166, `doi:10.1145/73007.73022`), and bridges it into five live
repository modules:

- **Peano-Free Master Theorem (`kmr89_random_oracle_iso_and_sharpness_master`):**
  Combines Flagship Theorems 1–3 (`kmr89_scrambling_owf_measure_one`,
  `kmr89_random_oracle_iso_fails`, `kmr89_owp_implies_non_iso_rel`), all three sharpness
  contrasts (`kmr89_invertible_scrambler_iso`, `kmr89_p_eq_np_trivializes_empty_oracle`,
  `kmr89_scrambled_image_lacks_p_inverter`), and all four pure-`decide` executable witnesses.
- **Bridge 1 (`PNP.FiniteAutomata`):** Compiles every finite-word DFA (`decideWord words`) into
  a zero-query `OracleInP A` decider, contrasting regular finite-state encodings with KMR89's
  random-oracle non-invertible scramblers.
- **Bridge 2 (`PNP.ConstructiveKarpLipton`):** Connects KMR89's measure-`1` random-oracle
  non-isomorphic `NP^R`-complete sets with `diagonalHardLang_not_inPPoly`, `inP_implies_inPPoly`,
  and `constructive_karp_lipton_word_packet`.
- **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Contrasts downward self-reducible `QBF` collapsing
  oracles (`passesQBFLocalTests_iff_correct`, `bstarQBF_collapsing`,
  `no_uniform_qbf_collapsing_solver`) with KMR89's `P^A = NP^A` collapse contrast and
  non-paddable scrambled `NP^R`-complete sets.
- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects alternating-time / `PSPACE` simulations
  (`aptime_pspace_simulations`, `qbf_in_dspace`, `aptime_subset_pspace_eval`,
  `alogspace_subset_p_fixpoint`) with KMR89's random-oracle degree splitting.
- **Bridge 5 (`PNP.GrandBarrierSynthesis`, Peano-isolated):** Isolates
  `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and the
  unified atlas (`random_oracle_iso_fail_kmr89_atlas`), uniting KMR89 with the choice-free
  unconditional separations and four-barrier synthesis.
-/

namespace PNP.RandomOracleIsoFailKMR89Atlas

open PNP.KMR89RandomOracleAndScramblerCore
open PNP.KMR89IsomorphismFailureTheoremCore
open PNP.KMR89SharpnessAndWitnessTheorem

/-! ## Section 1: Peano-Free Kurtz–Mahaney–Royer Master Theorem -/

/-- **Peano-Free KMR89 Master Theorem (`kmr89_random_oracle_iso_and_sharpness_master`):**
Combines all three KMR89 flagship theorems, all three sharpness contrasts (including the
constructive Berman–Hartmanis Padding Theorem), and all four pure-`decide` executable finite
witnesses, with zero arithmetic-consistency assumptions. -/
theorem kmr89_random_oracle_iso_and_sharpness_master :
    -- (1) Flagship Theorem 1: Measure-`1` scrambling OWF non-invertibility across all tags `k`:
    RandomOracleEvent { A : Oracle |
      (∀ k : Nat, ∃ N₀ : Nat, Function.Injective (kmrScrambleAt k N₀ A)) ∧
      (∀ k N₀ : Nat, PolyFnRel A (kmrScrambleAt k N₀ A) ∧
        ∀ M : OracleWProg, ∀ N₁ : Nat,
          (∃ n ≥ max N₀ N₁,
            (Finset.univ.filter fun x : Fin n → Bool =>
              M.eval A (kmrScrambleAt k N₀ A (finVecToWord x)) = finVecToWord x).card < 2 ^ (n - 1)) ∧
          (∃ x : Word, N₁ ≤ x.length ∧ M.eval A (kmrScrambleAt k N₀ A x) ≠ x)) } ∧
    -- (2) Flagship Theorem 2: Measure-`1` & explicit `kmrRandOracle` failure of the Isomorphism Conjecture:
    (RandomOracleEvent { R : Oracle |
        ∃ L₁ L₂ : Word → Bool,
          HasRelNPCompleteness R L₁ ∧ HasRelNPCompleteness R L₂ ∧ ¬ PolyIsoRel R L₁ L₂ } ∧
     (∃ N₀ : Nat,
        HasRelNPCompleteness kmrRandOracle (univNP kmrRandOracle) ∧
        HasRelNPCompleteness kmrRandOracle (kmrScrambledNP 0 N₀ kmrRandOracle) ∧
        ¬ PolyIsoRel kmrRandOracle (univNP kmrRandOracle) (kmrScrambledNP 0 N₀ kmrRandOracle))) ∧
    -- (3) Flagship Theorem 3: General hard-scrambler bridge & measure-`1` infinite degree splitting:
    ((∀ (A : Oracle) (f : Word → Word), IsHardScramblerRel A f →
        HasRelNPCompleteness A (univNP A) ∧
        HasRelNPCompleteness A (imageLang f (univNP A)) ∧
        ¬ PolyIsoRel A (univNP A) (imageLang f (univNP A))) ∧
     RandomOracleEvent { R : Oracle |
        ∃ fam : Nat → (Word → Bool),
          (∀ k : Nat, HasRelNPCompleteness R (fam k)) ∧
          (∀ k₁ k₂ : Nat, k₁ ≠ k₂ → ¬ PolyIsoRel R (fam k₁) (fam k₂)) ∧
          (∀ k : Nat, ¬ PolyIsoRel R (univNP R) (fam k)) }) ∧
    -- (4) Sharpness Contrast 1: Invertible scramblers & `P^A`-paddable sets collapse to `P^A`-isomorphism:
    ((∀ (A : Oracle) (f : Word → Word), (∀ x : Word, x.length < (f x).length) →
        PolyFnRel A f → IsPolyInvertibleRel A f →
        PolyIsoRel A (univNP A) (imageLang f (univNP A))) ∧
     (∀ (A : Oracle) (L : Word → Bool),
        HasRelNPCompleteness A L → IsPolyPaddableRel A L → PolyIsoRel A (univNP A) L)) ∧
    -- (5) Sharpness Contrast 2: Empty-oracle degeneracy & `P^A = NP^A` collapse:
    ((∀ k N₀ : Nat, ¬ Function.Injective (kmrScrambleAt k N₀ emptyOracle)) ∧
     (∀ (A : Oracle), (∀ L : Word → Bool, OracleInNP A L → OracleInP A L) →
        ∀ (f : Word → Word), Function.Injective f → (∀ x : Word, x.length < (f x).length) →
          PolyFnRel A f →
          IsPolyInvertibleRel A f ∧ PolyIsoRel A (univNP A) (imageLang f (univNP A)))) ∧
    -- (6) Sharpness Contrast 3: Measure-`1` non-invertibility & non-paddability of `kmrScrambledNP`:
    (∀ k : Nat, ∃ N₀ : Nat,
      Function.Injective (kmrScrambleAt k N₀ kmrRandOracle) ∧
      ¬ IsPolyInvertibleRel kmrRandOracle (kmrScrambleAt k N₀ kmrRandOracle) ∧
      ¬ IsPolyPaddableRel kmrRandOracle (kmrScrambledNP k N₀ kmrRandOracle)) ∧
    -- (7) Four pure-`decide` executable finite witnesses:
    (((List.finRange 16).flatMap fun x =>
        (List.finRange 16).filter fun y => x ≠ y ∧ perm4 x = perm4 y).length = 0 ∧
     ((List.finRange 64).flatMap fun t =>
        (List.finRange 3).filter fun x => (toyInv1 t (toyScramble t x)).val == x.val).length = 88 ∧
     ((allWordsOfLenLt 4).all fun w =>
        (toyBHMapInv (toyBHMap w) == w) && (toyBHMap (toyBHMapInv w) == w)) = true ∧
     (isSatCNF3 satCNF3Example = true ∧ isSatCNF3 unsatCNF3Example = false)) := by
  have h1 := kmr89_scrambling_owf_measure_one
  have h2 := kmr89_random_oracle_iso_fails
  have h3 := kmr89_owp_implies_non_iso_rel
  have h5 := kmr89_p_eq_np_trivializes_empty_oracle
  have h6 := kmr89_scrambled_image_lacks_p_inverter
  have hw1 := kmr89_witness_four_bit_scrambler
  have hw2 := kmr89_witness_finite_cantor_noninvertibility
  have hw3 := kmr89_witness_bh_padding_vs_noninverse
  have hw4 := kmr89_witness_sat_tag_encryption
  refine ⟨h1, h2, ⟨h3.1, h3.2.1⟩,
    ⟨fun A f hli hf hinv => (kmr89_invertible_scrambler_iso A f hli hf hinv).2,
     fun A L hcomp hpad => berman_hartmanis_np_complete_paddable_iso hcomp hpad⟩,
    h5,
    fun k => by
      obtain ⟨N₀, hinj, _, _, hni, _, hnp⟩ := h6.2.2 k
      exact ⟨N₀, hinj, hni, hnp⟩,
    ⟨hw1.2.1, hw2.2.1, hw3.2.2.1, ⟨hw4.1, hw4.2.1⟩⟩⟩

/-! ## Section 2: Bridge 1 — `PNP.FiniteAutomata` -/

/-- Zero-query `OracleWExpr` deciding membership in a fixed finite list of words `words`. -/
def memWordsExpr : List Word → OracleWExpr
  | [] => .constWord []
  | w :: ws => .ite (.eqWord (.var 0) (.constWord w)) (.constWord [true]) (memWordsExpr ws)

/-- Exact `EvalSpec` for `memWordsExpr`: evaluates to `[true]` iff `x ∈ words` and `[]` otherwise,
making zero oracle queries in constant time `5 * words.length + 1`. -/
theorem evalSpec_memWordsExpr (A : Oracle) (words : List Word) (x : Word) :
    EvalSpec A (memWordsExpr words) [x] (if x ∈ words then [true] else [])
      (5 * words.length + 1) := by
  induction words with
  | nil => simpa [memWordsExpr] using evalSpec_constWord A [] [x]
  | cons w ws ih =>
      unfold memWordsExpr
      have hcond := evalSpec_eqWord (evalSpec_var0 A x []) (evalSpec_constWord A w [x])
      refine evalSpec_mono (evalSpec_ite hcond (cb := 5 * ws.length + 1) ?_) (by simp; omega)
      by_cases hxw : x = w
      · simp only [hxw, beq_self_eq_true, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
          List.mem_cons, true_or]
        exact evalSpec_mono (evalSpec_constWord A [true] [w]) (by omega)
      · have hne : (x == w) = false := beq_eq_false_iff_ne.mpr hxw
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, List.mem_cons, hxw, false_or]
        exact ih

/-- Every compiled finite-word DFA decider `PNP.FiniteAutomata.decideWord words` lies inside
`OracleInP A` for every oracle `A` (zero oracle queries, constant clock). -/
theorem decideWord_in_oracleInP (A : Oracle) (words : List Word) :
    OracleInP A (PNP.FiniteAutomata.decideWord words) := by
  let M : OracleWProg := ⟨memWordsExpr words, 5 * words.length + 2, 0⟩
  refine ⟨M, fun x => ?_⟩
  have hev := evalWExpr_of_evalSpec (fuel := M.clock x.length) (evalSpec_memWordsExpr A words x)
    (by simp [M, OracleWProg.clock]; omega)
  refine ⟨hev.1, ?_⟩
  have hdec : M.decides A x = (if x ∈ words then true else false) := by
    simp only [OracleWProg.decides, OracleWProg.eval, OracleWProg.run, M, hev.2.1]
    split_ifs <;> rfl
  rw [hdec]
  split_ifs with hmem
  · symm; exact (PNP.FiniteAutomata.decideWord_iff words x).mpr hmem
  · cases h : PNP.FiniteAutomata.decideWord words x with
    | false => rfl
    | true => exact absurd ((PNP.FiniteAutomata.decideWord_iff words x).mp h) hmem

/-- **Bridge 1 (`kmr89_bridge_finite_automata`, Peano-free):**
Places every compiled finite-word DFA (`PNP.FiniteAutomata.decideWord`, `list_language_regular`,
`diagonal_language_regular`) inside `OracleInP A` uniformly across all oracles `A`, contrasting
zero-query regular finite-state languages against KMR89's random-oracle non-isomorphic and
non-paddable `NP^R`-complete languages. -/
theorem kmr89_bridge_finite_automata :
    (∀ (A : Oracle) (words : List Word),
      Language.IsRegular ({x : Word | x ∈ words} : Language Bool) ∧
      OracleInP A (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({x : Word | PNP.FiniteDiagonal.language run p x = true} : Language Bool)) ∧
    (∃ N₀ : Nat,
      HasRelNPCompleteness kmrRandOracle (kmrScrambledNP 0 N₀ kmrRandOracle) ∧
      ¬ PolyIsoRel kmrRandOracle (univNP kmrRandOracle) (kmrScrambledNP 0 N₀ kmrRandOracle) ∧
      ¬ IsPolyPaddableRel kmrRandOracle (kmrScrambledNP 0 N₀ kmrRandOracle)) := by
  obtain ⟨N₀, hinj, _, _, _, hcomp, hnp⟩ := kmr89_scrambled_image_lacks_p_inverter.2.2 0
  exact ⟨fun A words => ⟨PNP.FiniteAutomata.list_language_regular words, decideWord_in_oracleInP A words⟩,
    fun run p => PNP.FiniteAutomata.diagonal_language_regular run p,
    ⟨N₀, hcomp, kmrRandOracle_mem_master.2.2.1 0 N₀, hnp⟩⟩

/-! ## Section 3: Bridge 2 — `PNP.ConstructiveKarpLipton` -/

/-- **Bridge 2 (`kmr89_bridge_constructive_karp_lipton`, Peano-free):**
Unites KMR89's measure-`1` random-oracle non-isomorphism and non-invertible scrambling functions
with the constructive non-uniform circuit hierarchy (`diagonalHardLang ∉ P/poly`,
`P ⊆ P/poly`, and the single-word `Π₂ → Σ₂` Karp–Lipton witness-packet collapse). -/
theorem kmr89_bridge_constructive_karp_lipton :
    (RandomOracleEvent { R : Oracle |
      ∃ L₁ L₂ : Word → Bool,
        HasRelNPCompleteness R L₁ ∧ HasRelNPCompleteness R L₂ ∧ ¬ PolyIsoRel R L₁ L₂ } ∧
     (∀ k : Nat, ∃ N₀ : Nat,
      ¬ IsPolyInvertibleRel kmrRandOracle (kmrScrambleAt k N₀ kmrRandOracle))) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (∀ L : Word → Bool, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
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
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true))) :=
  ⟨⟨kmr89_random_oracle_iso_fails.1, fun k => by
      obtain ⟨N₀, _, _, _, hni, _, _⟩ := kmr89_scrambled_image_lacks_p_inverter.2.2 k
      exact ⟨N₀, hni⟩⟩,
   ⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    fun _ h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly h,
    fun φ hSat => PNP.ConstructiveKarpLipton.constructive_karp_lipton_word_packet φ hSat⟩⟩

/-! ## Section 4: Bridge 3 — `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 3 (`kmr89_bridge_self_reducible_pspace`, Peano-free):**
Contrasts downward self-reducible `QBF` collapsing oracles (`passesQBFLocalTests_iff_correct`,
`bstarQBF_collapsing`, and `no_uniform_qbf_collapsing_solver`) against KMR89's `P^A = NP^A`
collapse sharpness contrast and measure-`1` random-oracle non-paddable `NP^R`-complete sets. -/
theorem kmr89_bridge_self_reducible_pspace :
    ((∀ (A : Oracle), (∀ L : Word → Bool, OracleInNP A L → OracleInP A L) →
        ∀ (f : Word → Word), Function.Injective f → (∀ x : Word, x.length < (f x).length) →
          PolyFnRel A f →
          IsPolyInvertibleRel A f ∧ PolyIsoRel A (univNP A) (imageLang f (univNP A))) ∧
     RandomOracleEvent { R : Oracle | ∀ k : Nat, ∃ N₀ : Nat,
        HasRelNPCompleteness R (kmrScrambledNP k N₀ R) ∧
        ¬ IsPolyPaddableRel R (kmrScrambledNP k N₀ R) }) ∧
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
     ¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨⟨kmr89_p_eq_np_trivializes_empty_oracle.2,
    randomOracleEvent_mono (fun _ hR k => by
      obtain ⟨N₀, _, _, _, _, hcomp, hnp⟩ := hR k
      exact ⟨N₀, hcomp, hnp⟩) kmr89_scrambled_image_lacks_p_inverter.2.1⟩,
   ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩⟩

/-! ## Section 5: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 4 (`kmr89_bridge_cks_aptime_eq_pspace`, Peano-free):**
Unites KMR89's measure-`1` infinite `P^R`-isomorphism degree splitting and Berman–Hartmanis
padding theorem with Chandra–Kozen–Stockmeyer alternating-time / `PSPACE` simulations
(`aptime_pspace_simulations`, `qbf_in_dspace`, `aptime_subset_pspace_eval`, and
`alogspace_subset_p_fixpoint`). -/
theorem kmr89_bridge_cks_aptime_eq_pspace :
    (RandomOracleEvent { R : Oracle |
      ∃ fam : Nat → (Word → Bool),
        (∀ k : Nat, HasRelNPCompleteness R (fam k)) ∧
        (∀ k₁ k₂ : Nat, k₁ ≠ k₂ → ¬ PolyIsoRel R (fam k₁) (fam k₂)) ∧
        (∀ k : Nat, ¬ PolyIsoRel R (univNP R) (fam k)) } ∧
     (∀ (A : Oracle) (L : Word → Bool),
        HasRelNPCompleteness A L → IsPolyPaddableRel A L → PolyIsoRel A (univNP A) L)) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM
        ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k : Nat),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init
              (x.length ^ k + k) [] = L x) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
        ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
          (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c : Nat),
          ∀ x : List Bool,
            L x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
              (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c))
              (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
                (c * Nat.log 2 x.length + c)).card)) := by
  refine ⟨⟨kmr89_owp_implies_non_iso_rel.2.1,
      fun A L hcomp hpad => berman_hartmanis_np_complete_paddable_iso hcomp hpad⟩,
    ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
     PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
    fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
    ⟨fun L hL => ?_, fun L hL => ?_⟩⟩
  · rcases PNP.CKSAPTimeEqPSPACETheorem.aptime_subset_pspace_eval hL with ⟨Q, Γ, M, k, _, hM⟩
    exact ⟨Q, Γ, M, k, fun x => (hM x).1⟩
  · rcases PNP.CKSAPTimeEqPSPACETheorem.alogspace_subset_p_fixpoint hL with
      ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, c, _, hM⟩
    exact ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, c, fun x => (hM x).1⟩

/-! ## Section 6: Bridge 5 — `PNP.GrandBarrierSynthesis` (Peano-Isolated) -/

/-- **Bridge 5 (`kmr89_bridge_grand_barrier_synthesis`, Peano-Isolated):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge
and the unified atlas, uniting KMR89's measure-`1` scrambling OWF theorem, `NP^R`-complete
non-isomorphism separation, and Berman–Hartmanis escape contrasts with:
1. Active-variable SAT equivalence and constructive Shannon lower bound `diagonalHardLang ∉ P/poly`
   (the non-hierarchy conjuncts of `unconditional_constructive_separations_choice_free`);
2. Relativization vs. non-extensional tableau compilation, Razborov–Rudich natural proofs vs.
   anti-largeness, indirect-diagonalization quartic tableau ceiling, and Williams/meta-complexity
   thresholds (`four_barrier_and_escape_route_synthesis`). -/
theorem kmr89_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- KMR89 measure-`1` OWF, non-isomorphism, and sharpness core:
    (RandomOracleEvent { R : Oracle |
        ∃ L₁ L₂ : Word → Bool,
          HasRelNPCompleteness R L₁ ∧ HasRelNPCompleteness R L₂ ∧ ¬ PolyIsoRel R L₁ L₂ } ∧
     (∀ (A : Oracle) (f : Word → Word), (∀ x : Word, x.length < (f x).length) →
        PolyFnRel A f → IsPolyInvertibleRel A f →
        PolyIsoRel A (univNP A) (imageLang f (univNP A))) ∧
     (∀ k : Nat, ∃ N₀ : Nat,
        ¬ IsPolyInvertibleRel kmrRandOracle (kmrScrambleAt k N₀ kmrRandOracle) ∧
        ¬ IsPolyPaddableRel kmrRandOracle (kmrScrambledNP k N₀ kmrRandOracle))) ∧
    -- Constructive `Classical.choice`-free separations from `GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- Four-barrier & escape-route synthesis from `GrandBarrierSynthesis`:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
     (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨kmr89_random_oracle_iso_fails.1,
          fun A f hli hf hinv => (kmr89_invertible_scrambler_iso A f hli hf hinv).2,
          fun k => by
            obtain ⟨N₀, _, _, _, hni, _, hnp⟩ := kmr89_scrambled_image_lacks_p_inverter.2.2 k
            exact ⟨N₀, hni, hnp⟩⟩,
         ⟨hcf.1, hcf.2.1⟩,
         ⟨⟨hfb.1.1.1, hfb.1.1.2.2.2.2.2.2⟩,
          hfb.2.1.1,
          hfb.2.2.1.1,
          hfb.2.2.2.1⟩⟩

/-! ## Section 7: Unified Atlas Theorem -/

/-- **Unified Kurtz–Mahaney–Royer (1989/1995) Atlas (`random_oracle_iso_fail_kmr89_atlas`):**
Top-level theorem combining the Peano-free KMR89 master theorem (Flagship Theorems 1–3, all 3
sharpness contrasts, and all 4 kernel-checked pure-`decide` witnesses) with all five live
repository bridges (`PNP.FiniteAutomata`, `PNP.ConstructiveKarpLipton`,
`PNP.SelfReduciblePSPACE`, `PNP.CKSAPTimeEqPSPACETheorem`, and the Peano-isolated
`PNP.GrandBarrierSynthesis` bridge). -/
theorem random_oracle_iso_fail_kmr89_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) KMR89 Flagship Theorems 1–3:
    (RandomOracleEvent { R : Oracle |
        ∃ L₁ L₂ : Word → Bool,
          HasRelNPCompleteness R L₁ ∧ HasRelNPCompleteness R L₂ ∧ ¬ PolyIsoRel R L₁ L₂ } ∧
     (∃ N₀ : Nat,
        HasRelNPCompleteness kmrRandOracle (univNP kmrRandOracle) ∧
        HasRelNPCompleteness kmrRandOracle (kmrScrambledNP 0 N₀ kmrRandOracle) ∧
        ¬ PolyIsoRel kmrRandOracle (univNP kmrRandOracle) (kmrScrambledNP 0 N₀ kmrRandOracle)) ∧
     RandomOracleEvent { R : Oracle |
        ∃ fam : Nat → (Word → Bool),
          (∀ k : Nat, HasRelNPCompleteness R (fam k)) ∧
          (∀ k₁ k₂ : Nat, k₁ ≠ k₂ → ¬ PolyIsoRel R (fam k₁) (fam k₂)) ∧
          (∀ k : Nat, ¬ PolyIsoRel R (univNP R) (fam k)) }) ∧
    -- (2) Sharpness Contrasts & Executable Witnesses:
    ((∀ (A : Oracle) (f : Word → Word), (∀ x : Word, x.length < (f x).length) →
        PolyFnRel A f → IsPolyInvertibleRel A f →
        PolyIsoRel A (univNP A) (imageLang f (univNP A))) ∧
     (∀ k N₀ : Nat, ¬ Function.Injective (kmrScrambleAt k N₀ emptyOracle)) ∧
     (∀ k : Nat, ∃ N₀ : Nat,
        ¬ IsPolyInvertibleRel kmrRandOracle (kmrScrambleAt k N₀ kmrRandOracle) ∧
        ¬ IsPolyPaddableRel kmrRandOracle (kmrScrambledNP k N₀ kmrRandOracle)) ∧
     (((List.finRange 16).flatMap fun x =>
          (List.finRange 16).filter fun y => x ≠ y ∧ perm4 x = perm4 y).length = 0 ∧
      ((List.finRange 64).flatMap fun t =>
          (List.finRange 3).filter fun x => (toyInv1 t (toyScramble t x)).val == x.val).length = 88 ∧
      ((allWordsOfLenLt 4).all fun w =>
          (toyBHMapInv (toyBHMap w) == w) && (toyBHMap (toyBHMapInv w) == w)) = true ∧
      (isSatCNF3 satCNF3Example = true ∧ isSatCNF3 unsatCNF3Example = false))) ∧
    -- (3) Five Live Public `PNP` Bridges:
    --   Bridge 1 (`FiniteAutomata`):
    ((∀ (A : Oracle) (words : List Word),
        Language.IsRegular ({x : Word | x ∈ words} : Language Bool) ∧
        OracleInP A (PNP.FiniteAutomata.decideWord words)) ∧
    --   Bridge 2 (`ConstructiveKarpLipton`):
     (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ L : Word → Bool, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L)) ∧
    --   Bridge 3 (`SelfReduciblePSPACE`):
     (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    --   Bridge 4 (`CKSAPTimeEqPSPACETheorem`):
     ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM
          ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    --   Bridge 5 (`GrandBarrierSynthesis`):
     (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar))) := by
  have hm := kmr89_random_oracle_iso_and_sharpness_master
  have hb1 := kmr89_bridge_finite_automata
  have hb2 := kmr89_bridge_constructive_karp_lipton
  have hb3 := kmr89_bridge_self_reducible_pspace
  have hb4 := kmr89_bridge_cks_aptime_eq_pspace
  have hb5 := kmr89_bridge_grand_barrier_synthesis
  exact ⟨⟨hm.2.1.1, hm.2.1.2, hm.2.2.1.2⟩,
         ⟨hm.2.2.2.1.1, hm.2.2.2.2.1.1,
          fun k => by obtain ⟨N₀, _, hni, hnp⟩ := hm.2.2.2.2.2.1 k; exact ⟨N₀, hni, hnp⟩,
          hm.2.2.2.2.2.2⟩,
         ⟨hb1.1,
          ⟨hb2.2.1, hb2.2.2.1⟩,
          ⟨hb3.2.2.1, hb3.2.2.2⟩,
          ⟨hb4.2.1.1, hb4.2.2.1⟩,
          ⟨hb5.2.1.2, hb5.2.2.1.2⟩⟩⟩

end PNP.RandomOracleIsoFailKMR89Atlas
