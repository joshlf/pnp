/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Card
import PNP.BFFT01RelativizedExpAndHierarchyBoundsCore
import PNP.BFFT01FirstCrunchNEXPInPNPCore
import PNP.BFFT01SecondCrunchEXPInNPAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Unified Atlas: Big Crunch Oracles (`BFFT 2001`) and Repository Complexity Bridges

This module assembles the complete formalization of Buhrman, Fenner, Fortnow, and Torenvliet
(2001), *"Two Oracles That Force a Big Crunch"*, *Computational Complexity* **10**(1):22–32
(`doi:10.1007/s00037-001-8190-2`), and connects both Big Crunch oracles (`crunchOracleA` and
`crunchOracleB`) to five verified complexity-theoretic pillars in `PNP`:

1. **Concrete DFA Compilation (`PNP.FiniteAutomata`):** Any finite automaton `M : DFA Bool Q`
   with `[Fintype Q]` compiles explicitly into `OracleProg.runDFA`, proving `REG ⊆ P^O` with zero
   oracle queries for every oracle `O`. In particular, `FiniteAutomata.wordDFA`,
   `FiniteAutomata.compile`, `FiniteAutomata.decideWord`, and `FiniteAutomata.diagonalDFA` all
   embed unconditionally inside `P^A ∩ P^B`.
2. **Computable Proof Verification (`PNP.ComputablePeanoProof`):** Pairs the primitive-recursive
   Peano proof predicate (`primrecPred_proof_peano`, `primrecRel_proof_peano`,
   `checkProofPeanoCode_eval`, `checkProofBlueprint_eval_nat`) with both Big Crunch worlds and
   finite-support proof languages inside `P^A ∩ P^B`.
3. **Alternation and Exponential Space/Time (`PNP.CKSAPTimeEqPSPACETheorem`):** Contrasts the
   unrelativized Chandra–Kozen–Stockmeyer hierarchy (`ALOGSPACE = P`, `APTIME = PSPACE`,
   `APSPACE = EXPTIME`, `TQBF ∈ ATIME(n) ∩ PSPACE`) with the two relativized Big Crunch
   collapses (`P^A ⊊ NP^A ⊊ P^{NP^A} = EXP^A = NEXP^A` and
   `P^B ⊊ UP^B = NP^B = co-NP^B = P^{NP^B} = EXP^B`).
4. **Self-Reducible `PSPACE` Collapse Contrast (`PNP.SelfReduciblePSPACE`):** Unites three
   distinct relativized collapse regimes—`bstarQBF` (`QBFCollapsingOracle` without a uniform
   polynomial-time solver), `crunchOracleA` (`NEXP^A = P^{NP^A}` with `NP^A ≠ co-NP^A`), and
   `crunchOracleB` (`EXP^B = UP^B = NP^B = co-NP^B` with `P^B ⊊ UP^B`)—and proves
   `crunchOracleA ≠ crunchOracleB`.
5. **Four Formal Barriers Synthesis (`PNP.GrandBarrierSynthesis`):** Synthesizes the two Big
   Crunch oracles and unconditional relativized hierarchy floors alongside the repository's four
   formal barriers (relativization vs. white-box non-extensionality, Razborov–Rudich natural
   proofs vs. anti-largeness, indirect-diagonalization quartic tableau and exponent ceilings, and
   the algorithmic lower-bound and meta-complexity polarity frontiers).
-/

namespace PNP.BigCrunchOraclesBFFT01Atlas

open PNP.BFFT01RelativizedExpAndHierarchyBoundsCore
open PNP.BFFT01FirstCrunchNEXPInPNPCore
open PNP.BFFT01SecondCrunchEXPInNPAndSharpnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem (PSPACE NPSPACE APTIME APSPACE)

/-! ## Section 1: Concrete `DFA` Compiler into `OracleProg.runDFA` and `PNP.FiniteAutomata` Bridge -/

/-- Compile any finite-state `DFA Bool Q` equipped with a state enumeration `e : Q ≃ Fin N` and
an accepting-state predicate `accDec : Q → Bool` into an oracle-free `OracleProg.runDFA`. -/
def compileDFAToProg {Q : Type} {N : Nat} (e : Q ≃ Fin N) (M : DFA Bool Q)
    (accDec : Q → Bool) : OracleProg :=
  .runDFA N (e M.start).val
    ((List.finRange N).map fun i => accDec (e.symm i))
    ((List.finRange N).map fun i => (e (M.step (e.symm i) false)).val)
    ((List.finRange N).map fun i => (e (M.step (e.symm i) true)).val)

/-- Indexing into `(List.finRange N).map f` at any `i : Fin N` recovers `f i`. -/
theorem getD_map_finRange {α : Type*} {N : Nat} (f : Fin N → α) (d : α) (i : Fin N) :
    ((List.finRange N).map f).getD i.val d = f i := by
  have hlen : i.val < ((List.finRange N).map f).length := by
    simp [List.length_finRange, i.isLt]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_finRange]
  rfl

/-- Exact step-by-step simulation invariant for `runDFALoop` on the compiled transition tables of
`compileDFAToProg e M accDec`. -/
theorem runDFALoop_compileDFAToProg {Q : Type} {N : Nat} (e : Q ≃ Fin N) (M : DFA Bool Q)
    (q : Q) (x : Word) :
    runDFALoop
      ((List.finRange N).map fun i => (e (M.step (e.symm i) false)).val)
      ((List.finRange N).map fun i => (e (M.step (e.symm i) true)).val)
      (e q).val x = (e (M.evalFrom q x)).val := by
  induction x generalizing q with
  | nil => rfl
  | cons b xs ih =>
    rw [DFA.evalFrom_cons]
    cases b with
    | false =>
      simp only [runDFALoop]
      rw [getD_map_finRange (fun i => (e (M.step (e.symm i) false)).val) 0 (e q),
        e.symm_apply_apply]
      exact ih (M.step q false)
    | true =>
      simp only [runDFALoop]
      rw [getD_map_finRange (fun i => (e (M.step (e.symm i) true)).val) 0 (e q),
        e.symm_apply_apply]
      exact ih (M.step q true)

/-- Exact zero-query operational semantics of `evalProg` on `compileDFAToProg e M accDec`:
for every oracle `O`, input `x`, witness `w`, and positive fuel `fuel + 1`, evaluation returns
`(some (accDec (M.eval x)), [])`. -/
theorem evalProg_compileDFAToProg {Q : Type} {N : Nat} (e : Q ≃ Fin N) (M : DFA Bool Q)
    (accDec : Q → Bool) (O : Word → Bool) (x w : Word) (fuel : Nat) :
    evalProg O (compileDFAToProg e M accDec) x w (fuel + 1) =
      (some (accDec (M.eval x)), []) := by
  rw [compileDFAToProg, evalProg]
  rw [runDFALoop_compileDFAToProg e M M.start x]
  change (some (((List.finRange N).map fun i => accDec (e.symm i)).getD (e (M.eval x)).val false), []) = _
  rw [getD_map_finRange (fun i => accDec (e.symm i)) false (e (M.eval x)), e.symm_apply_apply]

/-- Every finite-state `DFA Bool Q` with computable acceptance predicate `accDec` belongs to
`InPRel O` for *every* oracle `O` (with constant clock `polyBound 1 0 |x| = 2`). -/
theorem dfa_decider_inPRel_all_oracles {Q : Type} [Fintype Q] (M : DFA Bool Q)
    (accDec : Q → Bool) (O : Word → Bool) :
    InPRel O (fun x => accDec (M.eval x)) := by
  classical
  have e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  refine ⟨compileDFAToProg e M accDec, 1, 0, fun x => ?_⟩
  have hpoly : polyBound 1 0 x.length = 1 + 1 := by simp [polyBound]
  rw [hpoly, evalProg_compileDFAToProg]

/-- Every regular language over `Bool` (`Language.IsRegular L`) lies in `InPRel O` for every
oracle `O`. -/
theorem regular_language_inPRel_all_oracles {L : Language Bool} (hreg : L.IsRegular)
    (O : Word → Bool) :
    InPRel O (fun x => @decide (x ∈ L) (Classical.propDecidable _)) := by
  rcases hreg with ⟨Q, hFin, M, hAcc⟩
  let accDec : Q → Bool := fun q => @decide (q ∈ M.accept) (Classical.propDecidable _)
  have hP := @dfa_decider_inPRel_all_oracles Q hFin M accDec O
  have heq : (fun x => accDec (M.eval x)) =
      (fun x => @decide (x ∈ L) (Classical.propDecidable _)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [accDec, decide_eq_true_eq]
    rw [← hAcc]
    rfl
  rwa [heq] at hP

/-- Every singleton language `{word}` recognized by `PNP.FiniteAutomata.wordDFA` lies in `P^O` for
every oracle `O`. -/
theorem wordDFA_inPRel_all_oracles (word : Word) (O : Word → Bool) :
    InPRel O (fun x => decide (x = word)) := by
  let accDec : PNP.FiniteAutomata.WordState word → Bool :=
    fun s => decide (PNP.FiniteAutomata.erase s = some [])
  have hP := dfa_decider_inPRel_all_oracles (PNP.FiniteAutomata.wordDFA word) accDec O
  have heq : (fun x => accDec ((PNP.FiniteAutomata.wordDFA word).eval x)) =
      (fun x => decide (x = word)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [accDec, decide_eq_true_eq]
    exact PNP.FiniteAutomata.wordDFA_accepts word x
  rwa [heq] at hP

/-- Every finite-list language compiled by `PNP.FiniteAutomata.compile` (`decideWord words`) lies
in `P^O` for every oracle `O`, and therefore sits simultaneously inside `P^A ∩ P^B`. -/
theorem decideWord_inPRel_all_oracles (words : List Word) (O : Word → Bool) :
    InPRel O (PNP.FiniteAutomata.decideWord words) := by
  exact dfa_decider_inPRel_all_oracles (PNP.FiniteAutomata.compile words)
    (PNP.FiniteAutomata.acceptState words) O

/-- Every finite diagonal language `PNP.FiniteDiagonal.language run p` compiled via
`PNP.FiniteAutomata.diagonalDFA` belongs to `P^O` for every oracle `O`. -/
theorem finiteDiagonal_inPRel_all_oracles (run : PNP.FiniteDiagonal.Runs) (p : Nat)
    (O : Word → Bool) :
    InPRel O (PNP.FiniteDiagonal.language run p) := by
  have hreg := PNP.FiniteAutomata.diagonal_language_regular run p
  have hP := regular_language_inPRel_all_oracles hreg O
  convert hP using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

/-- **Bridge 1 (`PNP.FiniteAutomata` inside both Big Crunch worlds):** Every compiled regular
language `decideWord words` and every finite diagonal language belongs to `P^A ∩ P^B`, and hence
to every higher collapsed class of both `crunchOracleA` and `crunchOracleB`. -/
theorem bridge_finiteAutomata_in_both_big_crunches (words : List Word)
    (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    (InPRel crunchOracleA (PNP.FiniteAutomata.decideWord words) ∧
      InPRel crunchOracleB (PNP.FiniteAutomata.decideWord words) ∧
      InNEXPRel crunchOracleA (PNP.FiniteAutomata.decideWord words) ∧
      InUPRel crunchOracleB (PNP.FiniteAutomata.decideWord words)) ∧
    (InPRel crunchOracleA (PNP.FiniteDiagonal.language run p) ∧
      InPRel crunchOracleB (PNP.FiniteDiagonal.language run p)) := by
  have hA := decideWord_inPRel_all_oracles words crunchOracleA
  have hB := decideWord_inPRel_all_oracles words crunchOracleB
  refine ⟨⟨hA, hB, inEXPRel_subset_inNEXPRel (inPRel_subset_inEXPRel hA),
    inPRel_subset_inUPRel hB⟩,
    ⟨finiteDiagonal_inPRel_all_oracles run p crunchOracleA,
     finiteDiagonal_inPRel_all_oracles run p crunchOracleB⟩⟩

/-- Concrete 3-state `OracleProg.runDFA` accepting exactly the singleton word `[true, false]`. -/
def sampleTwoBitDFAProg : OracleProg :=
  .runDFA 4 0 [false, false, true, false] [3, 2, 3, 3] [1, 3, 3, 3]

/-- Concrete verification that `sampleTwoBitDFAProg` executes with zero oracle queries under
arbitrary oracle `O` (instantiated here at `const false` and `const true`) and matches
`PNP.FiniteAutomata.decideWord [[true, false]]` on concrete inputs of length `≤ 2`. -/
theorem witness_runDFA_matches_finiteAutomata_decideWord :
    (evalProg (fun _ => false) sampleTwoBitDFAProg [true, false] [] 2) = (some true, []) ∧
    (evalProg (fun _ => true) sampleTwoBitDFAProg [true, false] [] 2) = (some true, []) ∧
    (evalProg (fun _ => false) sampleTwoBitDFAProg [false, true] [] 2) = (some false, []) ∧
    (evalProg (fun _ => false) sampleTwoBitDFAProg [true] [] 2) = (some false, []) ∧
    (evalProg (fun _ => false) sampleTwoBitDFAProg [] [] 2) = (some false, []) ∧
    PNP.FiniteAutomata.decideWord [[true, false]] [true, false] = true ∧
    PNP.FiniteAutomata.decideWord [[true, false]] [false, true] = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · rw [sampleTwoBitDFAProg, evalProg]; decide
  · rw [sampleTwoBitDFAProg, evalProg]; decide
  · rw [sampleTwoBitDFAProg, evalProg]; decide
  · rw [sampleTwoBitDFAProg, evalProg]; decide
  · rw [sampleTwoBitDFAProg, evalProg]; decide

/-! ## Section 2: `PNP.ComputablePeanoProof` Bridge -/

/-- Boolean decision function recognizing proof-checking pairs from any finite encoded table of
verified `(d, φ)` pairs. -/
def finiteProofTableLang (pairs : List (Nat × Nat)) (x : Word) : Bool :=
  PNP.FiniteAutomata.decideWord (pairs.map fun pr => natToBitsBE (pr.1 + pr.2 + 1) (Nat.pair pr.1 pr.2)) x

/-- Every finite proof-table slice lies in `P^O` for every oracle `O`. -/
theorem finiteProofTableLang_inPRel (pairs : List (Nat × Nat)) (O : Word → Bool) :
    InPRel O (finiteProofTableLang pairs) :=
  decideWord_inPRel_all_oracles _ O

/-- **Bridge 2 (`PNP.ComputablePeanoProof` × Big Crunch Oracles):**
Combines the primitive-recursive Peano proof checker (`primrecPred_proof_peano`,
`primrecRel_proof_peano`, `checkProofPeanoCode_eval`, `checkProofBlueprint_eval_nat`) with the
existence of both Big Crunch oracles `A` and `B` and the unconditional relativized time-hierarchy
floors (`∀ O, P^O ⊊ EXP^O ∧ NP^O ⊊ NEXP^O`). -/
theorem bridge_computablePeanoProof_and_big_crunch :
    (PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
      PrimrecRel (Proof (V := Nat) Peano) ∧
      (∀ d φ : Nat,
        PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
          Proof Peano d φ)) ∧
    (InNEXPRel crunchOracleA = InPNPRel crunchOracleA ∧
      InNPRel crunchOracleA ≠ InCoNPRel crunchOracleA ∧
      InEXPRel crunchOracleB = InUPRel crunchOracleB ∧
      InNPRel crunchOracleB = InCoNPRel crunchOracleB ∧
      InPRel crunchOracleB ≠ InUPRel crunchOracleB) ∧
    (∀ pairs : List (Nat × Nat),
      InPRel crunchOracleA (finiteProofTableLang pairs) ∧
      InPRel crunchOracleB (finiteProofTableLang pairs)) := by
  obtain ⟨hEU, _, hNC, _⟩ := crunchOracleB_class_equalities
  obtain ⟨hAnc, _, _⟩ :=
    bfft01_NEXP_eq_PNP_implies_NP_strict_subset_PNP crunchOracleA inNEXPRel_eq_inPNPRel_crunchOracleA
  have hPB : InPRel crunchOracleB ≠ InUPRel crunchOracleB := by
    intro hEq
    exact diagLangB_not_inPRel_crunchOracleB
      ((congrFun hEq (diagLangB crunchOracleB)).mpr diagLangB_inUPRel_crunchOracleB)
  refine ⟨⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
      PNP.ComputablePeanoProof.primrecRel_proof_peano,
      PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat⟩,
    ⟨inNEXPRel_eq_inPNPRel_crunchOracleA, hAnc, hEU, hNC, hPB⟩,
    fun pairs => ⟨finiteProofTableLang_inPRel pairs crunchOracleA,
      finiteProofTableLang_inPRel pairs crunchOracleB⟩⟩

/-! ## Section 3: `PNP.CKSAPTimeEqPSPACETheorem` Alternation-Hierarchy Bridge -/

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` × Big Crunch Oracles):**
Places the unrelativized Chandra–Kozen–Stockmeyer alternation characterisations
(`ALOGSPACE = P`, `APTIME = PSPACE`, `APSPACE = EXPTIME`, and `TQBF ∈ ATIME(n) ∩ PSPACE`) side
by side with the two relativized Big Crunch collapses (`NEXP^A = EXP^A = P^{NP^A}` with
`P^A ⊊ NP^A ≠ co-NP^A`, and `EXP^B = P^{NP^B} = NP^B = co-NP^B = UP^B` with `P^B ⊊ UP^B`) and the
unconditional relativized time-hierarchy floors (`∀ O, P^O ⊊ EXP^O ∧ NP^O ⊊ NEXP^O`). -/
theorem bridge_cks_alternation_and_big_crunch :
    -- (1) Unrelativized CKS alternation-time-space equivalences (`P = ALOGSPACE`, `PSPACE = APTIME`,
    --     `EXPTIME = APSPACE`) and `TQBF` alternating linear-time evaluation:
    ((∀ L, PSPACE L → NPSPACE L) ∧
      (∀ L, APTIME L → APTIME (fun x => !L x)) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (∀ L, APSPACE L →
        ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
          (M : TapeATM Q Γ) (S : ℕ → ℕ) (b : ℕ),
          PNP.CKSAPTimeEqPSPACETheorem.PolyBounded S ∧ ∀ x : List Bool,
          (L x = true ↔ M.init ∈ labels (M.toATM x) (cfgSet x.length (S x.length))
            (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) ∧
          (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card ≤
            Fintype.card Q * ((x.length + 1) * (S x.length * (Fintype.card Γ + 1) ^ S x.length)) ∧
          fixpointTests (M.toATM x) (cfgSet x.length (S x.length)) ≤
            (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card *
              (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card * (b + 1))) ∧
    -- (2) Relativized Big Crunch collapse chains and universal floors:
    ((InNEXPRel crunchOracleA = InPNPRel crunchOracleA ∧
        InEXPRel crunchOracleA = InPNPRel crunchOracleA ∧
        InPRel crunchOracleA ≠ InNPRel crunchOracleA ∧
        InNPRel crunchOracleA ≠ InPNPRel crunchOracleA) ∧
      (InEXPRel crunchOracleB = InUPRel crunchOracleB ∧
        InEXPRel crunchOracleB = InNPRel crunchOracleB ∧
        InNPRel crunchOracleB = InCoNPRel crunchOracleB ∧
        InPRel crunchOracleB ≠ InUPRel crunchOracleB) ∧
      (∀ O : Word → Bool, InPRel O ≠ InEXPRel O ∧ InNPRel O ≠ InNEXPRel O)) := by
  have hAP := PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations
  have hEXP := PNP.CKSAPTimeEqPSPACETheorem.apspace_exptime_simulations
  obtain ⟨hEU, hEN, hNC, _⟩ := crunchOracleB_class_equalities
  obtain ⟨_, hApn, hAnp⟩ :=
    bfft01_NEXP_eq_PNP_implies_NP_strict_subset_PNP crunchOracleA inNEXPRel_eq_inPNPRel_crunchOracleA
  have hAexp : InEXPRel crunchOracleA = InPNPRel crunchOracleA := by
    funext L; apply propext
    exact ⟨fun h => inNEXPRel_subset_inPNPRel_crunchOracleA (inEXPRel_subset_inNEXPRel h),
      inPNPRel_subset_inEXPRel⟩
  have hBpu : InPRel crunchOracleB ≠ InUPRel crunchOracleB := by
    intro hEq
    exact diagLangB_not_inPRel_crunchOracleB
      ((congrFun hEq (diagLangB crunchOracleB)).mpr diagLangB_inUPRel_crunchOracleB)
  exact ⟨⟨hAP.2.1, hAP.2.2, PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval, hEXP.1⟩,
    ⟨⟨inNEXPRel_eq_inPNPRel_crunchOracleA, hAexp, hApn, hAnp⟩,
      ⟨hEU, hEN, hNC, hBpu⟩,
      fun O => ⟨(bfft01_P_strict_subset_EXP_all_oracles O).2.2,
        (bfft01_NP_strict_subset_NEXP_all_oracles O).2.2⟩⟩⟩

/-! ## Section 4: `PNP.SelfReduciblePSPACE` Three-Oracle Collapse Contrast -/

/-- **Distinctness of the Two Big Crunch Oracles:** `crunchOracleA ≠ crunchOracleB` because
`NP^A ≠ co-NP^A` whereas `NP^B = co-NP^B`. -/
theorem crunchOracleA_ne_crunchOracleB : crunchOracleA ≠ crunchOracleB := by
  intro hEq
  have hAnc : InNPRel crunchOracleA ≠ InCoNPRel crunchOracleA :=
    (bfft01_NEXP_eq_PNP_implies_NP_strict_subset_PNP crunchOracleA
      inNEXPRel_eq_inPNPRel_crunchOracleA).1
  have hBnc : InNPRel crunchOracleB = InCoNPRel crunchOracleB :=
    crunchOracleB_class_equalities.2.2.1
  rw [hEq] at hAnc
  exact hAnc hBnc

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` × Big Crunch Oracles — Three Collapse Regimes):**
Simultaneously contrasts three distinct relativized collapse worlds in `PNP`:
1. `SelfReduciblePSPACE.bstarQBF` is primitive-recursive and collapses `TQBF^O`
   (`QBFCollapsingOracle bstarQBF`), yet no uniform polynomial-time solver exists across all
   `QBFCollapsingOracle`s (`no_uniform_qbf_collapsing_solver`);
2. `crunchOracleA` collapses `NEXP^A = EXP^A = P^{NP^A}` while forcing `P^A ⊊ NP^A ≠ co-NP^A`;
3. `crunchOracleB` collapses `EXP^B = P^{NP^B} = NP^B = co-NP^B = UP^B` while forcing `P^B ⊊ UP^B`;
and `crunchOracleA ≠ crunchOracleB`. -/
theorem bridge_selfReduciblePSPACE_three_oracle_contrast :
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      Primrec PNP.SelfReduciblePSPACE.bstarQBF ∧
      (¬ ∃ e : Nat, ∀ A : Word → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x))) ∧
    (crunchOracleA ≠ crunchOracleB ∧
      InNEXPRel crunchOracleA = InPNPRel crunchOracleA ∧
      InNPRel crunchOracleA ≠ InCoNPRel crunchOracleA ∧
      InEXPRel crunchOracleB = InUPRel crunchOracleB ∧
      InNPRel crunchOracleB = InCoNPRel crunchOracleB ∧
      InPRel crunchOracleB ≠ InUPRel crunchOracleB) := by
  obtain ⟨hEU, _, hNC, _⟩ := crunchOracleB_class_equalities
  have hAnc := (bfft01_NEXP_eq_PNP_implies_NP_strict_subset_PNP crunchOracleA
    inNEXPRel_eq_inPNPRel_crunchOracleA).1
  have hBpu : InPRel crunchOracleB ≠ InUPRel crunchOracleB := by
    intro hEq
    exact diagLangB_not_inPRel_crunchOracleB
      ((congrFun hEq (diagLangB crunchOracleB)).mpr diagLangB_inUPRel_crunchOracleB)
  exact ⟨⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
      PNP.SelfReduciblePSPACE.bstarQBF_primrec,
      PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩,
    ⟨crunchOracleA_ne_crunchOracleB, inNEXPRel_eq_inPNPRel_crunchOracleA, hAnc, hEU, hNC, hBpu⟩⟩

/-! ## Section 5: `PNP.GrandBarrierSynthesis` Bridge and Unified Grand Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis` × Big Crunch Oracles):**
Assuming Peano consistency (`[Entailment.Consistent Peano]`), combines the full BFFT01 two-oracle
Big Crunch master theorem and sharpness impossibility boundaries with the repository's four formal
barriers (`four_barrier_and_escape_route_synthesis`: relativization vs. white-box
non-extensionality, Razborov–Rudich natural proofs vs. anti-largeness, indirect-diagonalization
quartic tableau & exponent ceilings, and the algorithmic lower-bound & meta-complexity polarity
frontiers). -/
theorem bridge_grandBarrierSynthesis_and_big_crunch [Entailment.Consistent Peano] :
    -- (1) Full BFFT01 two-oracle Big Crunch master theorem + sharpness impossibility boundaries:
    ((∃ A : Word → Bool,
        InNEXPRel A = InPNPRel A ∧ InEXPRel A = InPNPRel A ∧
        InNPRel A ≠ InCoNPRel A ∧ InPRel A ≠ InNPRel A ∧ InNPRel A ≠ InPNPRel A) ∧
      (∃ B : Word → Bool,
        InEXPRel B = InUPRel B ∧ InEXPRel B = InNPRel B ∧
        InNPRel B = InCoNPRel B ∧ InPNPRel B = InEXPRel B ∧
        InPRel B ≠ InUPRel B ∧ InPRel B ≠ InNPRel B) ∧
      (∀ O : Word → Bool,
        InPRel O ≠ InEXPRel O ∧ InNPRel O ≠ InNEXPRel O ∧
        ¬ (InNEXPRel O = InPNPRel O ∧ InNPRel O = InCoNPRel O) ∧
        ¬ (InEXPRel O = InNPRel O ∧ InPRel O = InNPRel O))) ∧
    -- (2) Relativization vs. white-box non-extensionality & Razborov–Rudich natural proofs barrier:
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) ∧
    -- (3) Indirect-diagonalization ceilings, algorithmic lower-bound frontier & `NP`/`co-NP` polarity:
    ((∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
      (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  obtain ⟨hA, hB, hFloor, hImp⟩ := bfft01_two_oracles_master_theorem
  have hFour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨hA, hB, fun O => ⟨(hFloor O).1, (hFloor O).2, (hImp O).1, (hImp O).2⟩⟩,
    ⟨⟨⟨hFour.1.1.1, hFour.1.1.2.1, hFour.1.1.2.2.1, hFour.1.1.2.2.2.1, hFour.1.1.2.2.2.2.1⟩,
      hFour.1.2⟩, hFour.2.1.1⟩,
    ⟨hFour.2.2.1.2.1, hFour.2.2.2.1, hFour.2.2.2.2.2.2⟩⟩

/-- **Unified Grand Atlas (`bfft01_big_crunch_grand_atlas`):**
Top-level repository capstone packaging the complete Buhrman–Fenner–Fortnow–Torenvliet (2001)
formalization together with all five cross-repository bridges (`FiniteAutomata`,
`ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and
`GrandBarrierSynthesis`) and both concrete finite combinatorial witnesses (`m = 4` `max_lex`
recovery/monotone flip and `{0,1}^4` unique-key lookup vs. bounded-query blindness). -/
theorem bfft01_big_crunch_grand_atlas [Entailment.Consistent Peano] :
    -- (1) Distinctness of the two Big Crunch oracles & complete master theorem:
    (crunchOracleA ≠ crunchOracleB ∧
      InNEXPRel crunchOracleA = InPNPRel crunchOracleA ∧
      InEXPRel crunchOracleA = InPNPRel crunchOracleA ∧
      InNPRel crunchOracleA ≠ InCoNPRel crunchOracleA ∧
      InPRel crunchOracleA ≠ InNPRel crunchOracleA ∧
      InNPRel crunchOracleA ≠ InPNPRel crunchOracleA ∧
      InEXPRel crunchOracleB = InUPRel crunchOracleB ∧
      InEXPRel crunchOracleB = InNPRel crunchOracleB ∧
      InNPRel crunchOracleB = InCoNPRel crunchOracleB ∧
      InPNPRel crunchOracleB = InEXPRel crunchOracleB ∧
      InPRel crunchOracleB ≠ InUPRel crunchOracleB ∧
      InPRel crunchOracleB ≠ InNPRel crunchOracleB ∧
      InUPRel crunchOracleB (diagLangB crunchOracleB) ∧
      ¬ InPRel crunchOracleB (diagLangB crunchOracleB)) ∧
    -- (2) Unconditional relativized floors and four sharpness impossibility boundaries:
    (∀ O : Word → Bool,
      InPRel O ≠ InEXPRel O ∧
      InNPRel O ≠ InNEXPRel O ∧
      ¬ (InNEXPRel O = InPNPRel O ∧ InNPRel O = InCoNPRel O) ∧
      ¬ (InNEXPRel O = InPNPRel O ∧ InPRel O = InNPRel O) ∧
      ¬ (InEXPRel O = InNPRel O ∧ InPRel O = InNPRel O) ∧
      ¬ (InEXPRel O = InNPRel O ∧ InNPRel O ≠ InCoNPRel O)) ∧
    -- (3) `FiniteAutomata` regular embedding into `P^A ∩ P^B`:
    (∀ words : List Word,
      InPRel crunchOracleA (PNP.FiniteAutomata.decideWord words) ∧
      InPRel crunchOracleB (PNP.FiniteAutomata.decideWord words)) ∧
    -- (4) `ComputablePeanoProof` + `CKSAPTimeEqPSPACETheorem` + `SelfReduciblePSPACE` bridges:
    (PrimrecRel (Proof (V := Nat) Peano) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (¬ ∃ e : Nat, ∀ A : Word → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x))) ∧
    -- (5) `GrandBarrierSynthesis` relativization, natural-proofs & algorithmic barrier synthesis:
    ((¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) ∧
    -- (6) Concrete finite combinatorial witnesses (`m = 4` `max_lex` flip & `{0,1}^4` unique-key lookup):
    (finDecode4 [3, 9] = true ∧
      finDecode4 [3, 9, 10] = false ∧
      finDecode4 [3, 9, 10, 15] = true ∧
      finHiddenKeyWitnessCount4 (finHiddenKeyOracle4 11 true) true = 1 ∧
      finHiddenKeyWitnessCount4 (finHiddenKeyOracle4 11 true) false = 0) := by
  obtain ⟨hEU, hEN, hNC, hPE⟩ := crunchOracleB_class_equalities
  obtain ⟨hAnc, hApn, hAnp⟩ :=
    bfft01_NEXP_eq_PNP_implies_NP_strict_subset_PNP crunchOracleA inNEXPRel_eq_inPNPRel_crunchOracleA
  have hAexp : InEXPRel crunchOracleA = InPNPRel crunchOracleA := by
    funext L; apply propext
    exact ⟨fun h => inNEXPRel_subset_inPNPRel_crunchOracleA (inEXPRel_subset_inNEXPRel h),
      inPNPRel_subset_inEXPRel⟩
  have hBpu : InPRel crunchOracleB ≠ InUPRel crunchOracleB := by
    intro hEq
    exact diagLangB_not_inPRel_crunchOracleB
      ((congrFun hEq (diagLangB crunchOracleB)).mpr diagLangB_inUPRel_crunchOracleB)
  have hBpn : InPRel crunchOracleB ≠ InNPRel crunchOracleB :=
    (bfft01_EXP_eq_NP_implies_P_strict_subset_NP crunchOracleB hEN).2
  have hBridge5 := bridge_grandBarrierSynthesis_and_big_crunch
  have hW1 := witness_maxLex4_adaptive_recovery_and_monotone_flip
  have hW2 := witness_hiddenKey4_unique_lookup_vs_blindness
  refine ⟨⟨crunchOracleA_ne_crunchOracleB, inNEXPRel_eq_inPNPRel_crunchOracleA, hAexp,
      hAnc, hApn, hAnp, hEU, hEN, hNC, hPE, hBpu, hBpn,
      diagLangB_inUPRel_crunchOracleB, diagLangB_not_inPRel_crunchOracleB⟩,
    fun O => by
      obtain ⟨h1, h2, h3, h4⟩ := bfft01_crunch_impossibility_boundaries O
      exact ⟨(bfft01_P_strict_subset_EXP_all_oracles O).2.2,
        (bfft01_NP_strict_subset_NEXP_all_oracles O).2.2, h1, h2, h3, h4⟩,
    fun words => ⟨decideWord_inPRel_all_oracles words crunchOracleA,
      decideWord_inPRel_all_oracles words crunchOracleB⟩,
    ⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
      PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
      PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩,
    ⟨⟨hBridge5.2.1.1.1.2.1, hBridge5.2.1.1.1.2.2.2.2⟩, hBridge5.2.1.2, hBridge5.2.2.2.1⟩,
    ⟨hW1.2.2.2.1, hW1.2.2.2.2.2.1, hW1.2.2.2.2.2.2.2, hW2.1, hW2.2.1⟩⟩

end PNP.BigCrunchOraclesBFFT01Atlas
