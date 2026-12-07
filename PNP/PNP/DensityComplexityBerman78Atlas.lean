/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Berman78TallyDensityAndSelfRedCore
import PNP.Berman78TreePruningAndTallyCollapseCore
import PNP.Berman78ExpHardDensityAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Berman (1978) Cross-Module Density & Complexity Atlas

This module integrates our formalization of Piotr Berman, *"Relationship between density and
deterministic complexity of NP-complete languages"* (*Automata, Languages and Programming*,
5th ICALP '78, LNCS Vol. 62, pp. 63–71, 1978, `doi:10.1007/3-540-08860-1_6`), with five live
public modules of the repository:

1. **Finite Automata (`PNP.FiniteAutomata`):** Every compiled finite-list automaton language
   `PNP.FiniteAutomata.decideWord words` is simultaneously sparse (`IsSparse`), decidable in
   concrete polynomial time (`InP`), and therefore unconditionally NOT `≤_m^p`-hard for
   `InE = DTIME(2^{O(n)})` (`finiteAutomata_decideWord_berman78_bridge`). Instantiating on
   `PNP.FiniteDiagonal.support` proves every finite-diagonal language is sparse and non-`InE`-hard.
2. **Computable Peano Proof (`PNP.ComputablePeanoProof`):** Connects the primitive-recursive Peano
   proof verifier (`checkProofPeanoNat`, `primrecPred_proof_peano`,
   `checkProofPeanoNat_thirteen_iff`) with bounded-prefix sparse `InP` compilation and
   non-`InE`-hardness (`computablePeanoProof_berman78_bridge`).
3. **CKS Alternating PTime = PSPACE (`PNP.CKSAPTimeEqPSPACETheorem`):** Establishes exact
   bit-representation identities between CKS's least-significant-first `bitsOf`/`bitsVal` and
   Berman's `fixedBits`/`bitsToNat`, pairing CKS's `Σ_k ⊆ APTIME ⊆ PSPACE` simulation
   (`sigma_in_dspace`) with Berman's `InE`-hard exponential density lower bound and concrete
   dense `InE`-complete language `universalELang` (`berman78_cks_density_bridge`).
4. **Self-Reducible PSPACE (`PNP.SelfReduciblePSPACE`):** Pairs prenex `QBF` local Bellman
   self-reducibility (`passesQBFLocalTests_iff_correct`, `qbfWord_encode_eq_evalQBF`,
   `encodeQBF_restrict_length_lt`) and existential-block disjunctive self-reducibility
   (`evalQBF (true :: qs) f = (evalQBF qs (f.restrict false) || evalQBF qs (f.restrict true))`)
   with Berman's `CNF-SAT` tally collapse (`berman78_cnfSat_redM_tally_inP`) and exponential
   unfiltered frontier blowup (`non_tally_frontier_exp_blowup`).
5. **Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`):** Unifies strictly non-wrapper
   constructive separations (`satActiveVars = sat`, `¬InPPoly diagonalHardLang`) and the
   Razborov–Rudich natural proofs barrier (`four_barrier_and_escape_route_synthesis`) with all
   three Berman (1978) flagship theorems in `berman78_grand_atlas`.

## Scope and Modeling Notes

- **Concrete Clocked Word-Machine Model:** All complexity classes (`InP`, `InNP`, `InE`) and
  reductions (`PolyTimeFn`, `RedM`, `Red1TT`) are grounded directly on the explicit bit-charged
  clocked program evaluator `WProg` / `evalW` with bijective Gödel coding `encodeProg`/`decodeProg`,
  without any abstract decider wrapper predicates.
- **Historical Context & Subsequent Generalizations:** Berman (1978) proved the two foundational
  theorems formalized here: (i) if a disjunctively self-reducible `NP`-complete set (such as
  `CNF-SAT`) `≤_m^p`-reduces to a tally language `T ⊆ 1^*`, then `P = NP` (with the dual
  conjunctive case for `co-SAT` corresponding to Fortune 1979); and (ii) every `≤_m^p`-hard set
  for `E = DTIME(2^{O(n)})` has exponential (subexponential-in-output-length) density and is
  neither sparse nor co-sparse. Berman's `SAT ≤_m^p` tally theorem was subsequently generalized to
  all sparse languages under `≤_m^p` by Mahaney (1982) and to bounded truth-table reductions
  `≤_{btt}^p` by Ogiwara and Watanabe (1991); those later generalizations lie outside the scope
  of this Berman (1978) formalization.
-/

set_option autoImplicit false

namespace PNP.DensityComplexityBerman78Atlas

open PNP.Berman78TallyDensityAndSelfRedCore
open PNP.Berman78TreePruningAndTallyCollapseCore
open PNP.Berman78ExpHardDensityAndSharpnessTheorem

/-! ## Section 1: Finite Automata (`PNP.FiniteAutomata`) Sparse / `InP` / Non-`InE`-Hard Bridge -/

/-- Every compiled finite-list automaton language `PNP.FiniteAutomata.decideWord words` has
cumulative census bounded by `words.length`, hence is sparse (`IsSparse`). -/
theorem finiteAutomata_decideWord_isSparse (words : List Word) :
    IsSparse (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨words.length, 0, fun m => ?_⟩
  unfold censusLe
  have hnd : ((allWordsLe m).filter (PNP.FiniteAutomata.decideWord words)).Nodup :=
    List.Nodup.filter _ (allWordsLe_nodup m)
  have hsub : ∀ w ∈ (allWordsLe m).filter (PNP.FiniteAutomata.decideWord words), w ∈ words := by
    intro w hw
    exact (PNP.FiniteAutomata.decideWord_iff words w).mp (List.mem_filter.mp hw).2
  have hle := nodup_length_le_of_subset hnd hsub
  simpa using hle

/-- Every compiled finite-list automaton language `PNP.FiniteAutomata.decideWord words` belongs to
concrete polynomial time `InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  induction words with
  | nil =>
      have heq : (fun x => [PNP.FiniteAutomata.decideWord ([] : List Word) x]) =
          fun _ => [false] := by
        funext x
        have hf : PNP.FiniteAutomata.decideWord ([] : List Word) x = false := by
          rw [Bool.eq_false_iff]; intro h
          exact List.not_mem_nil ((PNP.FiniteAutomata.decideWord_iff [] x).mp h)
        rw [hf]
      show PolyTimeFn (fun x => [PNP.FiniteAutomata.decideWord [] x])
      rw [heq]; exact polyTimeFn_const [false]
  | cons w rest ih =>
      have heq : (fun x => [PNP.FiniteAutomata.decideWord (w :: rest) x]) =
          fun x => [(x == w) || PNP.FiniteAutomata.decideWord rest x] := by
        funext x
        congr 1
        apply Bool.eq_iff_iff.mpr
        rw [PNP.FiniteAutomata.decideWord_iff, Bool.or_eq_true, beq_iff_eq,
          PNP.FiniteAutomata.decideWord_iff, List.mem_cons]
      show PolyTimeFn (fun x => [PNP.FiniteAutomata.decideWord (w :: rest) x])
      rw [heq]
      have h1 : InP (fun x => x == w) :=
        polyTimeFn_eqWord polyTimeFn_id (polyTimeFn_const w)
      exact polyTimeFn_orBool h1 ih

/-- **Bridge 1a (`finiteAutomata_decideWord_berman78_bridge`):** Every compiled finite-list DFA
language `PNP.FiniteAutomata.decideWord words` is simultaneously in `InP`, sparse, unconditionally
NOT `≤_m^p`-hard for `InE`, and agrees with list membership `x ∈ words`. -/
theorem finiteAutomata_decideWord_berman78_bridge (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) ∧
    IsSparse (PNP.FiniteAutomata.decideWord words) ∧
    ¬ IsMHard InE (PNP.FiniteAutomata.decideWord words) ∧
    (∀ x : Word, PNP.FiniteAutomata.decideWord words x = true ↔ x ∈ words) :=
  ⟨finiteAutomata_decideWord_inP words,
   finiteAutomata_decideWord_isSparse words,
   fun hHard => berman78_E_hard_not_sparse hHard (finiteAutomata_decideWord_isSparse words),
   PNP.FiniteAutomata.decideWord_iff words⟩

/-- **Bridge 1b (`finiteDiagonal_language_not_E_hard`):** Every finite-diagonal language
`PNP.FiniteDiagonal.language run p` (which `PNP.FiniteAutomata.diagonalDFA` compiles into a DFA)
is sparse and unconditionally NOT `≤_m^p`-hard for `InE`. -/
theorem finiteDiagonal_language_not_E_hard (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    IsSparse (PNP.FiniteDiagonal.language run p) ∧
    ¬ IsMHard InE (PNP.FiniteDiagonal.language run p) := by
  let words := (PNP.FiniteDiagonal.support run p).map PNP.FiniteDiagonal.encode
  have heq : PNP.FiniteDiagonal.language run p = PNP.FiniteAutomata.decideWord words := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [PNP.FiniteAutomata.decideWord_iff]
    exact PNP.FiniteDiagonal.language_support run p x
  rw [heq]
  exact ⟨finiteAutomata_decideWord_isSparse words,
    fun hHard => berman78_E_hard_not_sparse hHard (finiteAutomata_decideWord_isSparse words)⟩

/-! ## Section 2: Computable Peano Proof (`PNP.ComputablePeanoProof`) Bridge -/

/-- Finite list of least-significant-first `W`-bit encodings of natural numbers `< N` satisfying
a computable Boolean predicate `P : Nat → Bool`. -/
def boundedBitWords (W N : Nat) (P : Nat → Bool) : List Word :=
  ((List.range N).filter P).map (PNP.CKSAPTimeEqPSPACETheorem.bitsOf W)

/-- **Bridge 2 (`computablePeanoProof_berman78_bridge`):** Connects the primitive-recursive Peano
proof verifier (`PNP.ComputablePeanoProof.checkProofPeanoNat`, `primrecPred_proof_peano`) with
Berman's density and `InP` framework: for every code bound `N` and bit-width `W`, the bounded
prefix of valid Peano falsum-proof encodings is in `InP`, is sparse, and is unconditionally NOT
`≤_m^p`-hard for `InE`. -/
theorem computablePeanoProof_berman78_bridge (W N : Nat) :
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    (∀ m : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat m 13 = true ↔
      PNP.FiniteObstruction.badCode m) ∧
    InP (PNP.FiniteAutomata.decideWord
      (boundedBitWords W N fun m => PNP.ComputablePeanoProof.checkProofPeanoNat m 13)) ∧
    IsSparse (PNP.FiniteAutomata.decideWord
      (boundedBitWords W N fun m => PNP.ComputablePeanoProof.checkProofPeanoNat m 13)) ∧
    ¬ IsMHard InE (PNP.FiniteAutomata.decideWord
      (boundedBitWords W N fun m => PNP.ComputablePeanoProof.checkProofPeanoNat m 13)) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff,
   finiteAutomata_decideWord_inP _,
   finiteAutomata_decideWord_isSparse _,
   (finiteAutomata_decideWord_berman78_bridge _).2.2.1⟩

/-! ## Section 3: CKS Alternating PTime = PSPACE (`PNP.CKSAPTimeEqPSPACETheorem`) Bridge -/

/-- Exact fixed-width bit-encoding identity between CKS's `bitsOf` and Berman's `fixedBits`. -/
theorem cks_bitsOf_eq_fixedBits :
    ∀ (W i : Nat), PNP.CKSAPTimeEqPSPACETheorem.bitsOf W i = fixedBits W i
  | 0, _ => rfl
  | W + 1, i => by
      simp [PNP.CKSAPTimeEqPSPACETheorem.bitsOf, fixedBits, cks_bitsOf_eq_fixedBits W (i / 2)]

/-- Exact bit-decoding identity between CKS's `bitsVal` and Berman's `bitsToNat`. -/
theorem cks_bitsVal_eq_bitsToNat :
    ∀ (w : Word), PNP.CKSAPTimeEqPSPACETheorem.bitsVal w = bitsToNat w
  | [] => rfl
  | b :: bs => by
      simp [PNP.CKSAPTimeEqPSPACETheorem.bitsVal, bitsToNat, cks_bitsVal_eq_bitsToNat bs]

/-- **Bridge 3 (`berman78_cks_density_bridge`):** Pairs the exact CKS/Berman LSB bit-codec
identities and CKS's `Σ_k ⊆ APTIME ⊆ PSPACE` simulation (`sigma_in_dspace`) with Berman's
exponential-density lower bound for `InE`-hard languages and the concrete dense `InE`-complete
language `universalELang`. -/
theorem berman78_cks_density_bridge :
    (∀ W i : Nat, PNP.CKSAPTimeEqPSPACETheorem.bitsOf W i = fixedBits W i) ∧
    (∀ w : Word, PNP.CKSAPTimeEqPSPACETheorem.bitsVal w = bitsToNat w) ∧
    (∀ (m : Nat) (V : List Word → Bool) (k : Nat) (ex : Bool),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
    (∀ S : Lang, IsMHard InE S → HasExpDensity S ∧ ¬ IsSparse S ∧ ¬ IsSparse (complLang S)) ∧
    (IsMComplete InE universalELang ∧ HasExpDensity universalELang) :=
  ⟨cks_bitsOf_eq_fixedBits,
   cks_bitsVal_eq_bitsToNat,
   fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1,
   fun _ hHard => ⟨berman78_E_hard_exp_density hHard,
     berman78_E_hard_not_sparse hHard, berman78_E_hard_not_cosparse hHard⟩,
   ⟨universalELang_complete_and_dense.1, universalELang_complete_and_dense.2.1⟩⟩

/-! ## Section 4: Self-Reducible PSPACE (`PNP.SelfReduciblePSPACE`) Bridge -/

/-- Existential-prefix `QBF` obeys the same disjunctive self-reducibility recurrence as `CNF-SAT`,
with strictly decreasing encoded bit-length under `encodeQBF`. -/
theorem qbf_existential_disj_step (qs : List Bool) (f : PNP.FiniteSearch.Formula (true :: qs).length) :
    PNP.SelfReduciblePSPACE.evalQBF (true :: qs) f =
      (PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict false) ||
        PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict true)) ∧
    (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict false)).length <
      (PNP.SelfReduciblePSPACE.encodeQBF (true :: qs) f).length ∧
    (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict true)).length <
      (PNP.SelfReduciblePSPACE.encodeQBF (true :: qs) f).length :=
  ⟨rfl,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt true qs f false,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt true qs f true⟩

/-- **Bridge 4 (`berman78_selfReduciblePSPACE_bridge`):** Pairs prenex `QBF` local Bellman
self-reducibility (`passesQBFLocalTests_iff_correct`, `qbfWord_encode_eq_evalQBF`, and existential
disjunctive branching) with Berman's `CNF-SAT` tally collapse (`berman78_cnfSat_redM_tally_inP`),
conjunctive `co-SAT` tally collapse (`berman78_coCnfSat_redM_tally_inP`), finite-prefix `QBF`
sparsity/non-`InE`-hardness, and the exponential unfiltered frontier blowup sharpness theorem. -/
theorem berman78_selfReduciblePSPACE_bridge (sampleQBFs : List Word) :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula (true :: qs).length),
      PNP.SelfReduciblePSPACE.evalQBF (true :: qs) f =
        (PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict false) ||
          PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict true))) ∧
    (∀ T : Lang, IsTally T → RedM cnfSatLang T → InP cnfSatLang) ∧
    (∀ T : Lang, IsTally T → RedM (complLang cnfSatLang) T → InP cnfSatLang) ∧
    (∀ n : Nat,
      (bermanPruneFrontier cnfSatLang_disjSelfReducible id (fun _ => true) n
        (encodeCNF (2 * n) (markerCNF n))).length = 2 ^ n) ∧
    (InP (PNP.FiniteAutomata.decideWord (sampleQBFs.filter PNP.SelfReduciblePSPACE.qbfWord)) ∧
      ¬ IsMHard InE (PNP.FiniteAutomata.decideWord
        (sampleQBFs.filter PNP.SelfReduciblePSPACE.qbfWord))) :=
  ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF,
   fun qs f => (qbf_existential_disj_step qs f).1,
   fun _ hT hRed => berman78_cnfSat_redM_tally_inP hT hRed,
   fun _ hT hRed => (berman78_coCnfSat_redM_tally_inP hT hRed).2,
   non_tally_frontier_exp_blowup,
   ⟨finiteAutomata_decideWord_inP _,
     (finiteAutomata_decideWord_berman78_bridge _).2.2.1⟩⟩

/-! ## Section 5: Grand Barrier Synthesis & Master Berman (1978) Atlas -/

/-- **Master Berman (1978) Grand Atlas (`berman78_grand_atlas`):**
Unites all three Berman (1978) flagship theorems with all five live public repository bridges
(`FiniteAutomata`, `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`,
and the strictly non-wrapper constructive separations and natural-proofs barrier of
`GrandBarrierSynthesis`):
1. **Flagship Theorem 1 (Tally Tree-Pruning Collapse):** Disjunctive & conjunctive self-reducible
   tally collapse (`berman78_disjSelfRed_redM_tally_inP`, `berman78_cnfSat_redM_tally_inP`,
   `berman78_coCnfSat_redM_tally_inP`, and `berman78_np_collapse_of_sat_redM_tally`);
2. **Flagship Theorem 2 (`E`-Hard Exponential Density & Non-Sparsity):** `bermanDiagLang ∈ InE`,
   `HasExpDensity`, `¬ IsSparse`, and `¬ IsSparse (complLang S)` for every `InE`-hard language `S`,
   together with sparse `InP` non-`InE`-hardness for `PNP.FiniteAutomata.decideWord`;
3. **Flagship Theorem 3 (Sharpness & Kernel-Checked Witnesses):** Exact `2^n` unfiltered frontier
   blowup (`non_tally_frontier_exp_blowup`), concrete dense `InE`-complete language
   `universalELang`, sparse-vs-co-sparse `1-tt` contrast, and the `phi3Sat`/`phi3Unsat` and
   `n = 3` diagonalization slice witnesses;
4. **Repository-Wide Constructive Separations & Barriers (strictly non-wrapper):** Active-variable
   SAT equivalence (`satActiveVars = sat`), Shannon non-uniform separation
   `¬InPPoly diagonalHardLang`, and the Razborov–Rudich natural proofs usefulness conjunct. -/
theorem berman78_grand_atlas [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Berman (1978) Flagship Theorem 1 (Self-Reducible Tally Collapse, SAT & co-SAT):
    ((∀ {L T : Lang}, DisjSelfReducible L → IsTally T → RedM L T → InP L) ∧
      (∀ {L T : Lang}, ConjSelfReducible L → IsTally T → RedM L T → InP L) ∧
      (∀ {T : Lang}, IsTally T → RedM cnfSatLang T → InP cnfSatLang) ∧
      (∀ {T : Lang}, IsTally T → RedM (complLang cnfSatLang) T → InP cnfSatLang) ∧
      (∀ {T : Lang}, IsTally T → IsMHard InNP cnfSatLang → RedM cnfSatLang T →
        ∀ L : Lang, InNP L → InP L)) ∧
    -- (2) Berman (1978) Flagship Theorem 2 (E-Hard Exponential Density & Non-Sparsity + DFA bridge):
    (InE bermanDiagLang ∧
      (∀ {S : Lang}, IsMHard InE S →
        HasExpDensity S ∧ ¬ IsSparse S ∧ ¬ IsSparse (complLang S)) ∧
      (∀ words : List Word,
        InP (PNP.FiniteAutomata.decideWord words) ∧
        IsSparse (PNP.FiniteAutomata.decideWord words) ∧
        ¬ IsMHard InE (PNP.FiniteAutomata.decideWord words))) ∧
    -- (3) Berman (1978) Flagship Theorem 3 (Sharpness, Dense E-Complete Set, & Witnesses):
    ((∀ n : Nat,
        (bermanPruneFrontier cnfSatLang_disjSelfReducible id (fun _ => true) n
          (encodeCNF (2 * n) (markerCNF n))).length = 2 ^ n) ∧
      (IsMComplete InE universalELang ∧ HasExpDensity universalELang ∧
        ¬ IsSparse universalELang ∧ ¬ IsSparse (complLang universalELang)) ∧
      (∀ {S : Lang}, IsSparse S → Red1TT S (complLang S) ∧ ¬ IsSparse (complLang S)) ∧
      (bermanPruneTree cnfSatLang_disjSelfReducible satTallyOracle
          (fun w => isTallyWord (satTallyOracle w)) phi3Sat = true ∧
        bermanPruneTree cnfSatLang_disjSelfReducible satTallyOracle
          (fun w => isTallyWord (satTallyOracle w)) phi3Unsat = false ∧
        bermanDiagSlice collMap3 3 [false, false, false] = true ∧
        bermanDiagSlice collMap3 3 [false, false, true] = false ∧
        censusEq (bermanDiagSlice id 3) 3 = 8)) ∧
    -- (4) Repository-Wide Constructive Separations & Barriers (strictly non-wrapper):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hcon := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨⟨fun d hT hR => berman78_disjSelfRed_redM_tally_inP d hT hR,
      fun c hT hR => berman78_conjSelfRed_redM_tally_inP c hT hR,
      fun hT hR => berman78_cnfSat_redM_tally_inP hT hR,
      fun hT hR => (berman78_coCnfSat_redM_tally_inP hT hR).2,
      fun hT hH hR => (berman78_np_collapse_of_sat_redM_tally hT hR).2.2 hH⟩,
    ⟨bermanDiagLang_inE,
      fun hHard => ⟨berman78_E_hard_exp_density hHard,
        berman78_E_hard_not_sparse hHard, berman78_E_hard_not_cosparse hHard⟩,
      fun words => ⟨finiteAutomata_decideWord_inP words,
        finiteAutomata_decideWord_isSparse words,
        (finiteAutomata_decideWord_berman78_bridge words).2.2.1⟩⟩,
    ⟨non_tally_frontier_exp_blowup,
      universalELang_complete_and_dense,
      fun hS => sparse_1tt_cosparse_contrast hS,
      ⟨bermanPrune_phi3_witness.2.2.1,
        bermanPrune_phi3_witness.2.2.2.1,
        bermanDiagSlice_n3_witness.2.2.1,
        bermanDiagSlice_n3_witness.2.2.2.1,
        bermanDiagSlice_n3_witness.2.2.2.2.2⟩⟩,
    ⟨hcon.1, hcon.2.1, fun S hS => (hbar.2.1.2 S hS).1⟩⟩

end PNP.DensityComplexityBerman78Atlas
