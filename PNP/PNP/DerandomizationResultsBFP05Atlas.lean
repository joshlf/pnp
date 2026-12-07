/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BFP05RandomizedAndPromiseModelCore
import PNP.BFP05UpwardPaddingAndWitnessSearchCore
import PNP.BFP05DerandomizationWebAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Buhrman–Fortnow–Pavan (2005) Derandomization Results and Five Cross-Module Bridges

This capstone atlas unites the three preceding Buhrman–Fortnow–Pavan (2005) formalization modules
(`PNP.BFP05RandomizedAndPromiseModelCore`, `PNP.BFP05UpwardPaddingAndWitnessSearchCore`,
`PNP.BFP05DerandomizationWebAndSharpnessTheorem`) and connects them through five live public
cross-module bridges across the repository:

1. **Deterministic Regular Languages Inside `P ⊆ ZPP ⊆ RP ⊆ BPP ⊆ P/poly`
   (`bfp05_finite_automata_in_p_zpp_rp_bpp_bridge`):**
   Bridges `PNP.FiniteAutomata`, constructing an explicit compiler (`dfaToWordProg`) from any
   finite-state `DFA Bool Q` into a linear-time `WordProg.dfaTable` and proving live that every
   finite-list regular language `PNP.FiniteAutomata.decideWord words` (as well as every finite
   diagonal language `PNP.FiniteDiagonal.language run p`) belongs to
   `InP ⊆ InZPP = InLasVegasZPP ⊆ InRP, InCoRP ⊆ InBPP ⊆ InPPoly`.
2. **Primitive-Recursive Peano Proof Checking vs. Zero-False-Positive `RP` Certification
   (`bfp05_peano_proof_vs_rp_zero_error_bridge`):**
   Bridges `PNP.ComputablePeanoProof`, pairing sound zero-false-positive primitive-recursive Peano
   proof verification (`checkProofPeanoNat_iff`, `primrecRel_proof_peano`,
   `checkProofPeanoNat_thirteen_iff`) with BFP05's zero-false-positive `RP` certificate filtering
   (`prefixSearch_zero_false_positives`, `bfp05_np_subset_bpp_implies_np_eq_rp`, and the
   kernel-verified `unsatCNF1` witness).
3. **Alternation (`P = ALOGSPACE`, `EXPTIME = APSPACE`) vs. Upward Exponential Derandomization
   (`bfp05_cks_alternation_vs_bpexp_bridge`):**
   Bridges `PNP.CKSAPTimeEqPSPACETheorem`, placing BFP05's upward exponential padding theorems
   (`BPP = P → BPEXP = EXP`, `RP = P → RPEXP = EXP`, `ZPP = P → ZPEXP = EXP`) and Adleman's
   `BPP ⊆ P/poly` alongside Chandra–Kozen–Stockmeyer's alternating simulations
   (`alogspace_p_simulations`, `apspace_exptime_simulations`, and `sigma_in_dspace`).
4. **`CNF-SAT` Downward Self-Reducibility vs. `PSPACE`-Complete `OracleQBF`
   (`bfp05_self_reducible_sat_vs_pspace_qbf_bridge`):**
   Bridges `PNP.SelfReduciblePSPACE`, contrasting `CNF-SAT` bit-by-bit downward self-reducibility
   (`cnfSATLang_inNP`, `prefixLang_inNP`, `bfp05_cnf_sat_bpp_implies_rp`,
   `bfp05_np_subset_bpp_implies_np_eq_rp`) against `PSPACE`-complete `OracleQBF`
   (`qbfOracleSatBool_iff_sat`, `bstarQBF_collapsing`, and `no_uniform_qbf_collapsing_solver`).
5. **Grand Barrier Synthesis Capstone (`bfp05_grand_barrier_synthesis_atlas`):**
   Bridges `PNP.GrandBarrierSynthesis`, uniting the full BFP05 derandomization web, all four
   kernel-verified (`decide`) sharpness witnesses, and `exists_language_not_inP` with the
   repository's seven-way `¬ SATCertificate.InP satWord` equivalence and four-barrier synthesis.

## Honest Scope and Modeling Notes

- The complexity classes `InP`, `InRP`, `InCoRP`, `InLasVegasZPP`, `InZPP`, `InBPP`, `InPromiseP`,
  `InPromiseBPP`, `InNP`, `InCoNP`, `InMA`, `InTotalGapMA`, `InEXP`, `InRPEXP`, `InCoRPEXP`,
  `InZPEXP`, `InBPEXP`, `InPAdvice`, `InBPPAdvice`, `InTotalGapBPPAdvice`, and `InPPoly` are
  formalized over the concrete, countable clocked AST `WordProg` with structurally defined
  intrinsic step cost `WordProg.steps` (never an unconstrained user-chosen step count).
- Non-triviality is witnessed unconditionally by `exists_language_not_inP` (Cantor diagonalization
  against `WordProg.encodeNat`) and `padExpCall_steps_ge_exp` (genuine exponential padding cost).
- All probability amplification bounds (`orRepeat_accProb`, `andRepeat_accProb`,
  `majRepeat_accProb_le`, `majRepeat_accProb_ge`, `chernoff_decay_lt_half_pow`) and finite-space
  counting inductions (`prefixSearch_bad_card_le`, Adleman's union bound) are proved purely in
  exact rational (`ℚ`) and finite-cardinality arithmetic without real analysis or external axioms.

## References

- Harry Buhrman, Lance Fortnow, and Aduri Pavan (2005), *Some Results on Derandomization*,
  Theory of Computing Systems 38(2):211–227 (`doi:10.1007/s00224-004-1194-y`); conference version
  in *20th STACS 2003*, LNCS 2607, pp. 212–222 (`doi:10.1007/3-540-36494-3_20`).
- Ker-I Ko (1982), *Some observations on the probabilistic algorithms and NP-hard problems*,
  Information Processing Letters 14(1):39–43.
- Stathis Zachos (1988), *Probabilistic quantifiers and games*, Journal of Computer and System
  Sciences 36(3):433–451.
- Leonard M. Adleman (1978), *Two theorems on random polynomial time*, FOCS 1978, pp. 75–83.
-/

namespace PNP

namespace DerandomizationResultsBFP05Atlas

open BFP05RandomizedAndPromiseModelCore
open BFP05UpwardPaddingAndWitnessSearchCore
open BFP05DerandomizationWebAndSharpnessTheorem
open CKSAlternatingTimeVsSpaceCore
open CKSAPTimeEqPSPACETheorem
open SelfReduciblePSPACE
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Bridge 1: Deterministic Regular Languages Inside `P ⊆ ZPP ⊆ RP ⊆ BPP ⊆ P/poly` -/

/-- Compile any finite-state `DFA Bool Q` equipped with a Boolean acceptance predicate `acc` and an
explicit state enumeration `e : Q ≃ Fin n` into a linear-time `WordProg.dfaTable`. -/
def dfaToWordProg {Q : Type} {n : Nat} (M : DFA Bool Q) (acc : Q → Bool) (e : Q ≃ Fin n) :
    WordProg :=
  WordProg.dfaTable
    (e M.start).val
    ((List.finRange n).map fun i => (e (M.step (e.symm i) false)).val)
    ((List.finRange n).map fun i => (e (M.step (e.symm i) true)).val)
    ((List.finRange n).map fun i => acc (e.symm i))

/-- Helper: indexing `((List.finRange n).map f).getD i.val d` returns `f i`. -/
theorem getD_map_finRange {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (d : α) :
    ((List.finRange n).map f).getD i.val d = f i := by
  have hlt : i.val < ((List.finRange n).map f).length := by
    simp [List.length_finRange, i.isLt]
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_finRange]
  congr 1

/-- State-by-state simulation invariant for `dfaToWordProg`: `runDFATable` starting at `(e s).val`
computes `acc (M.evalFrom s w)` for every input word `w`. -/
theorem runDFATable_dfaToWordProg {Q : Type} {n : Nat} (M : DFA Bool Q) (acc : Q → Bool)
    (e : Q ≃ Fin n) (s : Q) (w : Word) :
    runDFATable
      ((List.finRange n).map fun i => (e (M.step (e.symm i) false)).val)
      ((List.finRange n).map fun i => (e (M.step (e.symm i) true)).val)
      ((List.finRange n).map fun i => acc (e.symm i))
      (e s).val w = acc (M.evalFrom s w) := by
  induction w generalizing s with
  | nil =>
    simp only [runDFATable, DFA.evalFrom_nil]
    rw [getD_map_finRange, e.symm_apply_apply]
  | cons b rest ih =>
    cases b
    · simp only [runDFATable, DFA.evalFrom_cons]
      rw [getD_map_finRange, e.symm_apply_apply]
      exact ih (M.step s false)
    · simp only [runDFATable, DFA.evalFrom_cons]
      rw [getD_map_finRange, e.symm_apply_apply]
      exact ih (M.step s true)

/-- Exact correctness of `dfaToWordProg`: `(dfaToWordProg M acc e).eval x = acc (M.eval x)`. -/
theorem dfaToWordProg_eval {Q : Type} {n : Nat} (M : DFA Bool Q) (acc : Q → Bool) (e : Q ≃ Fin n)
    (x : Word) :
    (dfaToWordProg M acc e).eval x = acc (M.eval x) :=
  runDFATable_dfaToWordProg M acc e M.start x

/-- Every `DFA Bool Q` with `[Fintype Q]` and Boolean acceptor `acc` decides a language in `InP`
in exact linear time `x.length + 1`. -/
theorem dfa_inP {Q : Type} [Fintype Q] (M : DFA Bool Q) (acc : Q → Bool) :
    InP (fun x => acc (M.eval x)) := by
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  refine ⟨dfaToWordProg M acc e, PolyBound.linear 1, fun x => ?_⟩
  refine ⟨?_, dfaToWordProg_eval M acc e x⟩
  simp [dfaToWordProg, WordProg.steps, PolyBound.eval_linear]

/-- Every finite-list regular language compiled by `PNP.FiniteAutomata.decideWord words` belongs
to `InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) :=
  dfa_inP (PNP.FiniteAutomata.compile words) (PNP.FiniteAutomata.acceptState words)

/-- **Live Bridge 1 (`bfp05_finite_automata_in_p_zpp_rp_bpp_bridge`):**
Compiles every finite-list regular language from `PNP.FiniteAutomata` into a linear-time
`WordProg.dfaTable`, placing `PNP.FiniteAutomata.decideWord words` unconditionally inside the
entire deterministic and randomized polynomial hierarchy
`InP ⊆ InZPP = InLasVegasZPP ⊆ InRP, InCoRP ⊆ InBPP ⊆ InPPoly`, alongside
`PNP.FiniteAutomata.list_language_regular` and `PNP.FiniteAutomata.diagonal_language_regular`. -/
theorem bfp05_finite_automata_in_p_zpp_rp_bpp_bridge :
    (∀ words : List Word,
      _root_.Language.IsRegular ({input | input ∈ words} : _root_.Language Bool) ∧
      (∀ x : Word, PNP.FiniteAutomata.decideWord words x = true ↔ x ∈ words) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      InZPP (PNP.FiniteAutomata.decideWord words) ∧
      InLasVegasZPP (PNP.FiniteAutomata.decideWord words) ∧
      InRP (PNP.FiniteAutomata.decideWord words) ∧
      InCoRP (PNP.FiniteAutomata.decideWord words) ∧
      InBPP (PNP.FiniteAutomata.decideWord words) ∧
      InPPoly (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      _root_.Language.IsRegular
        ({input | PNP.FiniteDiagonal.language run p input = true} : _root_.Language Bool)) := by
  refine ⟨fun words => ?_, PNP.FiniteAutomata.diagonal_language_regular⟩
  have hP := finiteAutomata_decideWord_inP words
  have hZPP := inP_subset_inZPP hP
  have hBPP := inZPP_subset_inBPP hZPP
  exact ⟨PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.decideWord_iff words,
    hP, hZPP, (bfp05_las_vegas_iff_zpp _).mpr hZPP, hZPP.1, hZPP.2, hBPP,
    bfp05_bpp_subset_ppoly hBPP⟩

/-! ## Bridge 2: Primitive-Recursive Peano Proof Checking vs. Zero-False-Positive `RP` Filtering -/

/-- **Live Bridge 2 (`bfp05_peano_proof_vs_rp_zero_error_bridge`):**
Pairs sound primitive-recursive Peano proof checking (`PNP.ComputablePeanoProof`: exact
equivalence `checkProofPeanoNat_iff`, `primrecRel_proof_peano`, and `checkProofPeanoNat_thirteen_iff`
for falsum proofs) with BFP05's zero-false-positive `RP` certificate filtering
(`prefixSearch_zero_false_positives`, `bfp05_np_subset_bpp_implies_np_eq_rp`, and the
kernel-verified `unsatCNF1` witness): just as `checkProofPeanoNat` never accepts a non-proof of
`⊥`, Ko–Zachos `prefixSearch` never accepts an unsatisfiable formula even under adversarial
two-sided-error bit-oracles. -/
theorem bfp05_peano_proof_vs_rp_zero_error_bridge :
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ Proof (V := Nat) Peano d φ) ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ m : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat m 13 = true ↔
        PNP.FiniteObstruction.badCode m) ∧
    ((∀ L : BFP05RandomizedAndPromiseModelCore.Language, InNP L → InBPP L) →
      ∀ L : BFP05RandomizedAndPromiseModelCore.Language, InNP L ↔ InRP L) ∧
    (acceptCount
        (WordProg.prefixSearch (PolyBound.const 1) (PolyBound.const 1) (PolyBound.const 1)
          .cnfEval adversarialTrueOracle) (encodeCNF unsatCNF1) 1 = 0 ∧
      acceptCount
        (WordProg.prefixSearch (PolyBound.const 1) (PolyBound.const 1) (PolyBound.const 1)
          .cnfEval adversarialFlipOracle) (encodeCNF unsatCNF1) 1 = 0) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff,
   bfp05_np_subset_bpp_implies_np_eq_rp,
   ⟨bfp05_sat_cert_filter_zero_false_pos_witness.2.2.2.1,
    bfp05_sat_cert_filter_zero_false_pos_witness.2.2.2.2.1⟩⟩

/-! ## Bridge 3: CKS Alternation (`P = ALOGSPACE`, `EXPTIME = APSPACE`) vs. `BPEXP = EXP` -/

/-- **Live Bridge 3 (`bfp05_cks_alternation_vs_bpexp_bridge`):**
Juxtaposes Chandra–Kozen–Stockmeyer's alternating complexity characterizations
(`alogspace_p_simulations`, `apspace_exptime_simulations`, and `sigma_in_dspace` from
`PNP.CKSAPTimeEqPSPACETheorem`) with BFP05's upward exponential derandomization theorems
(`BPP = P → BPEXP = EXP`, `RP = P → RPEXP = EXP`, `ZPP = P → ZPEXP = EXP`) and Adleman's
unconditional `BPP ⊆ P/poly`. -/
theorem bfp05_cks_alternation_vs_bpexp_bridge :
    ((∀ L : BFP05RandomizedAndPromiseModelCore.Language, InBPP L → InP L) →
      (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InBPEXP L ↔ InEXP L) ∧
      (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InRPEXP L ↔ InEXP L) ∧
      (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InZPEXP L ↔ InEXP L)) ∧
    (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InBPP L → InPPoly L) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (dfsEval (sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔ QPred m V k ex []) ∧
      ∀ t' q, Calls (sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ L, EXPTIME1 L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : CKSAlternatingTimeVsSpaceCore.DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ)
        (T : ℕ → ℕ) (k : ℕ), ∀ x : List Bool,
        (L x = true ↔
          (CKSAlternatingTimeVsSpaceCore.tableauATM
              (M.tableau (inputCfg q₀ blank sym x))
              (Finset.univ : Finset (Γ × Option Q)).toList
              ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
            (2 * T x.length + 1) (.root (T x.length)) = true) ∧
        (CKSAlternatingTimeVsSpaceCore.tableauATM
            (M.tableau (inputCfg q₀ blank sym x))
            (Finset.univ : Finset (Γ × Option Q)).toList
            ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound
          CKSAlternatingTimeVsSpaceCore.TabCfg.size
          (2 * (x.length ^ k + k) + 7) (.root (T x.length))) :=
  ⟨fun hBPP =>
     ⟨bfp05_p_eq_bpp_implies_bpexp_eq_exp hBPP,
      bfp05_p_eq_rp_implies_rpexp_eq_exp (fun L hRP => hBPP L (inRP_subset_inBPP hRP)),
      bfp05_p_eq_zpp_implies_zpexp_eq_exp (fun L hZPP => hBPP L (inZPP_subset_inBPP hZPP))⟩,
   fun _ h => bfp05_bpp_subset_ppoly h,
   sigma_in_dspace,
   apspace_exptime_simulations.2⟩

/-! ## Bridge 4: `CNF-SAT` Downward Self-Reducibility vs. `PSPACE`-Complete `OracleQBF` -/

/-- **Live Bridge 4 (`bfp05_self_reducible_sat_vs_pspace_qbf_bridge`):**
Contrasts `CNF-SAT` downward self-reducibility (`cnfSATLang_inNP`, `bfp05_cnf_sat_bpp_implies_rp`,
and `bfp05_np_subset_bpp_implies_np_eq_rp`) against `PSPACE`-complete `OracleQBF` self-reducibility
and the refutation of uniform polynomial-time QBF-collapsing oracle solvers from
`PNP.SelfReduciblePSPACE` (`qbfOracleSatBool_iff_sat`, `bstarQBF_collapsing`,
`no_uniform_qbf_collapsing_solver`). -/
theorem bfp05_self_reducible_sat_vs_pspace_qbf_bridge :
    InNP cnfSATLang ∧
    (InBPP (prefixLang WordProg.cnfEval (PolyBound.linear 1)) → InRP cnfSATLang) ∧
    ((∀ L : BFP05RandomizedAndPromiseModelCore.Language, InNP L → InBPP L) →
      (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InNP L ↔ InRP L) ∧
      (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InCoNP L ↔ InCoRP L)) ∧
    (∀ (A : Word → Bool) (xs : Word),
      qbfOracleSatBool A xs = true ↔ OracleQBF.Sat A xs) ∧
    QBFCollapsingOracle bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleQBF.Sat A x)) :=
  ⟨cnfSATLang_inNP,
   bfp05_cnf_sat_bpp_implies_rp,
   fun hNPBPP =>
     ⟨bfp05_np_subset_bpp_implies_np_eq_rp hNPBPP,
      bfp05_np_subset_bpp_implies_conp_eq_corp hNPBPP⟩,
   qbfOracleSatBool_iff_sat,
   bstarQBF_collapsing,
   no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 5: Grand Barrier Synthesis Capstone (`bfp05_grand_barrier_synthesis_atlas`) -/

/-- **Live Bridge 5 & Master Atlas (`bfp05_grand_barrier_synthesis_atlas`):**
Integrates the entire Buhrman–Fortnow–Pavan (2005) formalization — the four-pillar master
derandomization web (`bfp05_derandomization_master_web`), non-triviality of `InP`
(`exists_language_not_inP`), and all four kernel-verified (`decide`) sharpness witnesses
(cheated-witness promise-gap obstruction, zero false-positive `CNF-SAT` filter, `n = 2` Adleman
universal seed, and malformed unary-padding rejection) — with `PNP.GrandBarrierSynthesis`
(`seven_way_not_inP_satWord_equivalence` and `four_barrier_and_escape_route_synthesis`). -/
theorem bfp05_grand_barrier_synthesis_atlas [Entailment.Consistent Peano] :
    -- (1) BFP05 Flagship Master Derandomization Web:
    (((∀ L : BFP05RandomizedAndPromiseModelCore.Language, InLasVegasZPP L ↔ InRP L ∧ InCoRP L) ∧
        (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InBPP L → InPPoly L)) ∧
      (PromiseBPPInPromiseP →
        (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InBPP L ↔ InP L) ∧
        (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InRP L ↔ InP L) ∧
        (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InZPP L ↔ InP L) ∧
        (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InMA L ↔ InNP L)) ∧
      ((∀ L : BFP05RandomizedAndPromiseModelCore.Language, InBPP L → InP L) →
        (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InBPEXP L ↔ InEXP L) ∧
        (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InRPEXP L ↔ InEXP L) ∧
        (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InTotalGapMA L ↔ InNP L)) ∧
      ((∀ L : BFP05RandomizedAndPromiseModelCore.Language, InNP L → InBPP L) →
        (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InNP L ↔ InRP L) ∧
        (∀ L : BFP05RandomizedAndPromiseModelCore.Language, InCoNP L ↔ InCoRP L) ∧
        ((∀ L : BFP05RandomizedAndPromiseModelCore.Language, InRP L → InP L) →
          ∀ L : BFP05RandomizedAndPromiseModelCore.Language, InNP L ↔ InP L))) ∧
    -- (2) Non-triviality & Sharpness Witnesses (cheated-witness gap, zero false-pos SAT,
    --     Adleman `n = 2` universal seed, malformed padding rejection):
    ((∃ L : BFP05RandomizedAndPromiseModelCore.Language, ¬ InP L) ∧
      (InMA singletonTrueLang ∧
        accProb cheatedMAVerifier (pairWord [true] [false]) 1 = (1 : ℚ) / 2) ∧
      (decideCNF unsatCNF1 = false ∧ decideCNF satCNF2 = true) ∧
      (acceptCount adlemanDemoProg [true, true] 3 = 7 ∧
        adlemanDemoProg.eval (pairWord [true, true] adlemanUniversalSeed) =
          and2Lang [true, true]) ∧
      (decodePad [true, true, true] = none ∧
        acceptCount (WordProg.unpadExp (PolyBound.const 1) (PolyBound.const 0) (.const true))
          (encodePad [true, false] 2) 4 = 16)) ∧
    -- (3) Grand Barrier Synthesis: `¬ SATCertificate.InP satWord` equivalence & barrier ceilings
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) := by
  have hweb := bfp05_derandomization_master_web
  have hcheat := bfp05_cheated_witness_breaks_total_bpp
  have hsat := bfp05_sat_cert_filter_zero_false_pos_witness
  have hadl := bfp05_adleman_universal_seed_n2_witness
  have hpad := bfp05_padding_malformed_reject_witness
  have h7 := GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have hgrand := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨hweb.1,
      fun hProm =>
        let hw := hweb.2.1 hProm
        ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩,
      fun hBPP =>
        let hw := hweb.2.2.1 hBPP
        ⟨hw.1, hw.2.1, hw.2.2.2.1⟩,
      fun hNPBPP =>
        let hw := hweb.2.2.2 hNPBPP
        ⟨hw.1, hw.2.1, hw.2.2.1⟩⟩,
    ⟨exists_language_not_inP,
      ⟨hcheat.1, hcheat.2.2.1⟩,
      ⟨hsat.1, hsat.2.2.2.2.2.1⟩,
      ⟨hadl.2.2.2.1, hadl.2.2.2.2.2.2.2⟩,
      ⟨hpad.2.1, hpad.2.2.2.2⟩⟩,
    ⟨h7.1, hgrand.2.2.1.2.1, hgrand.2.2.1.2.2⟩⟩

end DerandomizationResultsBFP05Atlas

end PNP
