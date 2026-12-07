/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Stockmeyer76ThreeWayPHCore
import PNP.Stockmeyer76CollapseAndPSpaceCore
import PNP.Stockmeyer76NaturalProblemsAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Stockmeyer (1976) Polynomial-Time Hierarchy Grand Atlas & Live Repository Bridges

This capstone module unifies the full mechanization of Larry J. Stockmeyer,
*"The polynomial-time hierarchy"* (*Theoretical Computer Science* 3(1):1–22, October 1976,
`doi:10.1016/0304-3975(76)90061-x`) with five live modules from the repository:

1. **`PNP.FiniteAutomata` (`bridge_finiteAutomata_to_stockmeyer_ph`):** Every finite-word DFA
   decision function `PNP.FiniteAutomata.decideWord words` is compiled directly into our clocked
   polynomial-time model (`InP`), placing every finite regular language in
   `Σ_0^P = Π_0^P = Δ_0^P = Δ_1^P ⊆ PH ⊆ InPSPACE`.
2. **`PNP.ComputablePeanoProof` (`bridge_computablePeanoProof_to_stockmeyer_ph`):** Connects the
   primitive-recursive Peano proof checker (`checkProofPeanoNat_primrec`, `primrecRel_proof_peano`,
   `primrecPred_candidate`, `primrecPred_badCode`) with bounded-witness `InP` decision languages
   and Stockmeyer's `PH ⊆ InPSPACE`.
3. **`PNP.CKSAPTimeEqPSPACETheorem` (`bridge_cks_aptime_pspace_to_stockmeyer_ph`):** Proves an
   exact bidirectional semantic isomorphism (`qpred_iff_evalAlternatingB` and
   `sigmaATM_dfsEval_iff_bkLang`) between CKS alternating-machine bounded quantifier acceptance
   (`QPred`, `sigmaATM`, `dfsEval`) and Stockmeyer's alternating formula family `B_k` (`bkLang k`),
   uniting CKS `APTIME`/`PSPACE` simulations with Stockmeyer's explicit stack-depth × polynomial
   tape-width simulation (`ph_recursive_stack_space_bound`, `ph_subset_inPSPACE`).
4. **`PNP.SelfReduciblePSPACE` (`bridge_selfReduciblePSPACE_to_stockmeyer_ph`):** Translates
   `PNP.FiniteSearch.Formula` directly into `BFormula` (`formulaToBFormula`) and proves an exact
   semantic equivalence (`evalQBF_altQuantList_iff_bkLang`) between strictly alternating prenex QBF
   evaluation (`evalQBF` / `qbfATM`) and Stockmeyer's `bkLang k`, uniting QBF self-reducibility and
   non-uniform collapsing-oracle obstructions (`no_uniform_qbf_collapsing_solver`) with Stockmeyer's
   `PH = PSPACE → PH` collapse criterion (`ph_eq_pspace_of_complete_implies_collapse`).
5. **`PNP.GrandBarrierSynthesis` (`bridge_grandBarrierSynthesis_to_stockmeyer_ph`):** Unites
   Stockmeyer's Grand Atlas with choice-free constructive separations (`satActiveVars_eq_sat`,
   `¬InPPoly diagonalHardLang`), the seven-way `¬InP satWord` equivalence, and the four-barrier
   synthesis (relativization, natural proofs, time-space tradeoffs, and meta-complexity thresholds).

## Honest Scope Notes

- **Concrete machine model vs. multi-tape Turing machines:** Our hierarchy (`InP`, `InNP`,
  `InDeltaP`, `InSigmaP`, `InPiP`, `InPH`, `InPSPACE`) is grounded on clocked deterministic oracle
  word transducers (`OracleProg`, `PolyBound`) with explicit step, space, and query-length bounds
  rather than multi-tape Turing machines. Polynomial-time equivalences across standard RAM/TM models
  are standard but are not mechanized here.
- **`B_1` / `B_2` completeness scope:** `b1_sat_complete_for_polyCircuits` and
  `b2_complete_for_polyCircuits` establish full `≤_m^p` completeness of `B_1` (`SAT`) and `B_2`
  (`∃∀`-SAT) for all `PolyTimeFn`-uniform well-formed Boolean circuit families via explicit Tseitin
  and Dual-Tseitin RPN emitters; Cook-Levin tableau compilation of arbitrary `BinaryMachine`
  programs is handled separately in `SATCertificate.compileTableauWord`.
- **Peano proof-checking complexity:** `checkProofPeanoNat` is proved primitive recursive
  (`Primrec₂`), not polynomial-time in binary proof length; bounded-witness sets
  `boundedPeanoProofWords φ B` lie in `InP` for each fixed finite bound `B`.
- **Open questions:** Whether the unrelativized polynomial-time hierarchy `PH` is infinite or
  collapses to some finite level `Σ_k^P` (and whether `P = NP`, `NP = co-NP`, or `PH = PSPACE`)
  remains open; all collapse and separation theorems here are conditional or structural.
-/

namespace PNP.PolyHierarchyStockmeyer76Atlas

open PNP.Stockmeyer76ThreeWayPHCore
open PNP.Stockmeyer76CollapseAndPSpaceCore
open PNP.Stockmeyer76NaturalProblemsAndSharpnessTheorem

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` into `P = Σ_0^P = Π_0^P = Δ_0^P = Δ_1^P ⊆ PH ⊆ PSPACE` -/

/-- Helper: every singleton word language `fun x => x == w` is decided in `InP`. -/
theorem singletonWord_inP (w : Word) : InP (fun x : Word => x == w) := by
  exact inP_of_polyTimeFn_bool (polyTimeFn_eqWord polyTimeFn_id (polyTimeFn_const w))

/-- Helper: finite-list membership `fun x => decide (x ∈ words)` is decided in `InP`. -/
theorem memWordList_inP (words : List Word) : InP (fun x : Word => decide (x ∈ words)) := by
  induction words with
  | nil =>
      refine inP_of_polyTimeFn_bool ?_
      exact polyTimeFn_of_eq (polyTimeFn_const [false]) (fun _ => by simp)
  | cons w ws ih =>
      have hu : InP (unionLang (fun x : Word => x == w) (fun x : Word => decide (x ∈ ws))) :=
        inP_union (singletonWord_inP w) ih
      have heq : unionLang (fun x : Word => x == w) (fun x : Word => decide (x ∈ ws)) =
          (fun x : Word => decide (x ∈ w :: ws)) := by
        funext x
        simp only [unionLang, List.mem_cons]
        by_cases h1 : x = w <;> by_cases h2 : x ∈ ws <;> simp [h1, h2]
      exact heq ▸ hu

/-- Every finite-word DFA decision function `PNP.FiniteAutomata.decideWord words` lies in `InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  have heq : (fun x : Word => decide (x ∈ words)) = PNP.FiniteAutomata.decideWord words := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, PNP.FiniteAutomata.decideWord_iff]
  exact heq ▸ memWordList_inP words

/-- **Bridge 1 (`PNP.FiniteAutomata` → Stockmeyer `PH` & `PSPACE`):**
Every compiled finite-word DFA (`PNP.FiniteAutomata.compile words` / `decideWord words`) decides
its exact word list, is regular (`Language.IsRegular`), and lies in every base level of Stockmeyer's
hierarchy (`InP`, `InSigmaP 0`, `InPiP 0`, `InDeltaP 0`, `InDeltaP 1`, `InPH`, and `InPSPACE`),
alongside `diagonal_language_regular`. -/
theorem bridge_finiteAutomata_to_stockmeyer_ph :
    (∀ (words : List Word),
      (∀ x : Word, x ∈ (PNP.FiniteAutomata.compile words).accepts ↔ x ∈ words) ∧
      Language.IsRegular ({x | x ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      InSigmaP 0 (PNP.FiniteAutomata.decideWord words) ∧
      InPiP 0 (PNP.FiniteAutomata.decideWord words) ∧
      InDeltaP 0 (PNP.FiniteAutomata.decideWord words) ∧
      InDeltaP 1 (PNP.FiniteAutomata.decideWord words) ∧
      InPH (PNP.FiniteAutomata.decideWord words) ∧
      InPSPACE (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({x | PNP.FiniteDiagonal.language run p x = true} : Language Bool)) := by
  refine ⟨fun words => ?_, PNP.FiniteAutomata.diagonal_language_regular⟩
  have hP := finiteAutomata_decideWord_inP words
  have hS0 : InSigmaP 0 (PNP.FiniteAutomata.decideWord words) := (inSigmaP_zero_iff _).mpr hP
  have hP0 : InPiP 0 (PNP.FiniteAutomata.decideWord words) := (inPiP_zero_iff _).mpr hP
  have hD0 : InDeltaP 0 (PNP.FiniteAutomata.decideWord words) := (inDeltaP_zero_iff _).mpr hP
  have hD1 : InDeltaP 1 (PNP.FiniteAutomata.decideWord words) := (inDeltaP_one_iff _).mpr hP
  have hPH : InPH (PNP.FiniteAutomata.decideWord words) := ⟨0, hS0⟩
  exact ⟨PNP.FiniteAutomata.compile_accepts words,
    PNP.FiniteAutomata.list_language_regular words,
    hP, hS0, hP0, hD0, hD1, hPH, ph_subset_inPSPACE hPH⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` and Bounded-Witness Proof Checking -/

/-- Finite list of unary proof witnesses `1^d` (`d < B`) accepted by `checkProofPeanoNat d φ`. -/
def boundedPeanoProofWords (φ B : Nat) : List Word :=
  ((List.range B).filter (fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d φ)).map
    (fun d => List.replicate d true)

/-- Exact characterization of `PNP.FiniteAutomata.decideWord (boundedPeanoProofWords φ B)` in terms
of `FFL.FirstOrder.Arithmetic.Proof Peano`. -/
theorem boundedPeanoProofWords_iff (φ B : Nat) (x : Word) :
    PNP.FiniteAutomata.decideWord (boundedPeanoProofWords φ B) x = true ↔
      ∃ d : Nat, d < B ∧
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat) FFL.FirstOrder.Arithmetic.Peano d φ ∧
        x = List.replicate d true := by
  rw [PNP.FiniteAutomata.decideWord_iff, boundedPeanoProofWords, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    simp only [List.mem_filter, List.mem_range, PNP.ComputablePeanoProof.checkProofPeanoNat_iff] at hd
    exact ⟨d, hd.1, hd.2, rfl⟩
  · rintro ⟨d, hdB, hpf, rfl⟩
    refine ⟨d, ?_, rfl⟩
    simp only [List.mem_filter, List.mem_range, PNP.ComputablePeanoProof.checkProofPeanoNat_iff]
    exact ⟨hdB, hpf⟩

/-- For every formula code `φ` and concrete finite proof-code bound `B`, the bounded unary Peano
proof-witness language lies in `InP ⊆ InSigmaP 1 ⊆ InPH ⊆ InPSPACE`. -/
theorem boundedPeanoProofLang_inP (φ B : Nat) :
    InP (PNP.FiniteAutomata.decideWord (boundedPeanoProofWords φ B)) :=
  finiteAutomata_decideWord_inP (boundedPeanoProofWords φ B)

/-- **Bridge 2 (`PNP.ComputablePeanoProof` → Stockmeyer `PH` & `PSPACE`):**
Unites the primitive-recursive Peano proof checker (`checkProofPeanoNat_primrec`,
`primrecPred_proof_peano`, `primrecRel_proof_peano`, `primrecPred_candidate`, `primrecPred_badCode`)
with bounded-witness polynomial-time decidability inside `InP ⊆ InSigmaP 1 ⊆ InPH ⊆ InPSPACE`. -/
theorem bridge_computablePeanoProof_to_stockmeyer_ph :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat) FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat) FFL.FirstOrder.Arithmetic.Peano) ∧
    PrimrecPred (fun p : Nat × Nat => PNP.EffectiveWitnessSearch.Candidate p.1 p.2) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    (∀ (φ B : Nat),
      InP (PNP.FiniteAutomata.decideWord (boundedPeanoProofWords φ B)) ∧
      InSigmaP 1 (PNP.FiniteAutomata.decideWord (boundedPeanoProofWords φ B)) ∧
      InPH (PNP.FiniteAutomata.decideWord (boundedPeanoProofWords φ B)) ∧
      InPSPACE (PNP.FiniteAutomata.decideWord (boundedPeanoProofWords φ B)) ∧
      (∀ x : Word,
        PNP.FiniteAutomata.decideWord (boundedPeanoProofWords φ B) x = true ↔
          ∃ d : Nat, d < B ∧
            FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat) FFL.FirstOrder.Arithmetic.Peano d φ ∧
            x = List.replicate d true)) := by
  refine ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    PNP.ComputablePeanoProof.primrecPred_proof_peano,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_candidate,
    PNP.ComputablePeanoProof.primrecPred_badCode,
    fun φ B => ?_⟩
  have hP := boundedPeanoProofLang_inP φ B
  have hS1 : InSigmaP 1 (PNP.FiniteAutomata.decideWord (boundedPeanoProofWords φ B)) :=
    inSigmaP_mono (Nat.zero_le 1) ((inSigmaP_zero_iff _).mpr hP)
  have hPH : InPH (PNP.FiniteAutomata.decideWord (boundedPeanoProofWords φ B)) := ⟨1, hS1⟩
  exact ⟨hP, hS1, hPH, ph_subset_inPSPACE hPH, boundedPeanoProofWords_iff φ B⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (`QPred`/`sigmaATM` ↔ `B_k`) -/

/-- Packs `k` uniform quantifier blocks of bit-width `m` into the `pairWord`-linked list expected
by `evalAlternatingB` and `bkLang k`. -/
def packUniformBlocks : Nat → Nat → Word
  | 0, _ => []
  | k + 1, m => pairWord (List.replicate m true) (packUniformBlocks k m)

/-- **Exact Semantic Isomorphism (`QPred` ↔ `evalAlternatingB`):**
For any Boolean formula `φ`, block width `m`, alternation depth `k`, polarity `ex`, and already-bound
witness blocks `acc`, CKS alternating-machine bounded quantifier acceptance
`PNP.CKSAPTimeEqPSPACETheorem.QPred m (fun ys => φ.eval (wordGetBit · ys.flatten)) k ex acc` holds
if and only if Stockmeyer's `evalAlternatingB k ex (encodeRPN φ) (packUniformBlocks k m) acc.flatten`
holds. -/
theorem qpred_iff_evalAlternatingB (φ : BFormula) (m : Nat) :
    ∀ (k : Nat) (ex : Bool) (acc : List Word),
      PNP.CKSAPTimeEqPSPACETheorem.QPred m
          (fun ys => φ.eval (fun i => wordGetBit i ys.flatten)) k ex acc ↔
        evalAlternatingB k ex (encodeRPN φ) (packUniformBlocks k m) acc.flatten
  | 0, _, acc => by
      simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, evalAlternatingB,
        rpnOk_encodeRPN, evalRPNVal_encodeRPN, true_and]
  | k + 1, true, acc => by
      simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, packUniformBlocks, evalAlternatingB,
        fstWord_pairWord, sndWord_pairWord, List.length_replicate]
      refine exists_congr fun y => and_congr_right fun _ => ?_
      have ih := qpred_iff_evalAlternatingB φ m k false (acc ++ [y])
      simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] using ih
  | k + 1, false, acc => by
      simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, packUniformBlocks, evalAlternatingB,
        fstWord_pairWord, sndWord_pairWord, List.length_replicate]
      refine forall_congr' fun y => imp_congr_right fun _ => ?_
      have ih := qpred_iff_evalAlternatingB φ m k true (acc ++ [y])
      simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] using ih

/-- **Direct `sigmaATM` DFS Simulation ↔ Stockmeyer `B_k` Acceptance:**
CKS's depth-first alternating-machine simulator `dfsEval (sigmaATM m V)` (whose recursion stack has
length `≤ k * (m + 1)`) accepts `⟨k, true, [], []⟩` if and only if the packed formula
`pairWord (encodeRPN φ) (packUniformBlocks k m)` belongs to Stockmeyer's `bkLang k`. -/
theorem sigmaATM_dfsEval_iff_bkLang (φ : BFormula) (k m : Nat) :
    let V : List Word → Bool := fun ys => φ.eval (fun i => wordGetBit i ys.flatten)
    PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, true, [], []⟩ (k * (m + 1)) [] = true ↔
      bkLang k (pairWord (encodeRPN φ) (packUniformBlocks k m)) = true := by
  intro V
  have h1 := (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k true).1
  have h2 := qpred_iff_evalAlternatingB φ m k true []
  have hbk : bkLang k (pairWord (encodeRPN φ) (packUniformBlocks k m)) = true ↔
      evalAlternatingB k true (encodeRPN φ) (packUniformBlocks k m) [] := by
    simp [bkLang]
  exact h1.trans (h2.trans hbk.symm)

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` → Stockmeyer `PH` & `B_k`):**
Unites our exact `sigmaATM`/`QPred` ↔ `bkLang k` semantic isomorphism with CKS's alternating
polynomial-time vs. `PSPACE` simulations (`aptime_pspace_simulations`, `sigmaATM_eval`,
`sigmaATM_levels`, `sigma_in_dspace`) and Stockmeyer's recursive stack-depth simulation
(`ph_recursive_stack_space_bound`, `ph_subset_inPSPACE`). -/
theorem bridge_cks_aptime_pspace_to_stockmeyer_ph :
    (∀ (φ : BFormula) (k m : Nat),
      let V : List Word → Bool := fun ys => φ.eval (fun i => wordGetBit i ys.flatten)
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, true, [], []⟩ (k * (m + 1)) [] = true ↔
        bkLang k (pairWord (encodeRPN φ) (packUniformBlocks k m)) = true) ∧
    (∀ (m : Nat) (V : List Word → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).eval (k * (m + 1)) ⟨k, ex, [], []⟩ = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
    (∀ (m : Nat) (V : List Word → Bool) (k : Nat) (ex : Bool),
      ∀ t' q,
        PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
          q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ L : Lang, InPH L →
      InPSPACE L ∧
      ∃ (k : Nat) (q : QuantSpec k true),
        q.Valid ∧ quantStackDepth q = k ∧
        (∀ x : Word, quantPeakTapeWidth q x.length ≤ (quantPeakTapeBound q).eval x.length) ∧
        (∀ x : Word, evalQuantSpec q x = L x)) :=
  ⟨sigmaATM_dfsEval_iff_bkLang,
   fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval m V k ex [],
   fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).2,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
   fun _ hL => ⟨ph_subset_inPSPACE hL, ph_recursive_stack_space_bound hL⟩⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (`evalQBF` ↔ `B_k` & Collapse Criterion) -/

/-- Strictly alternating list of `k` Boolean quantifiers starting at polarity `ex`
(`true` = `∃`, `false` = `∀`). -/
def altQuantList : Nat → Bool → List Bool
  | 0, _ => []
  | k + 1, true => true :: altQuantList k false
  | k + 1, false => false :: altQuantList k true

/-- `altQuantList k ex` has exact length `k`. -/
@[simp] theorem altQuantList_length (k : Nat) (ex : Bool) : (altQuantList k ex).length = k := by
  induction k generalizing ex with
  | zero => rfl
  | succ k ih => cases ex <;> simp [altQuantList, ih]

/-- Translates a `PNP.FiniteSearch.Formula n` into our `BFormula`, shifting variable indices by
`base` so nested QBF restrictions align cleanly with appended assignment bits. -/
def formulaToBFormulaShift (base : Nat) : {n : Nat} → PNP.FiniteSearch.Formula n → BFormula
  | _, .var i => .var (base + i.val)
  | _, .falsum => .const false
  | _, .conj f g => .and (formulaToBFormulaShift base f) (formulaToBFormulaShift base g)
  | _, .neg f => .neg (formulaToBFormulaShift base f)

/-- Unshifted translation from `PNP.FiniteSearch.Formula n` into `BFormula`. -/
def formulaToBFormula {n : Nat} (f : PNP.FiniteSearch.Formula n) : BFormula :=
  formulaToBFormulaShift 0 f

/-- Semantic preservation of `formulaToBFormulaShift` under any assignment `a : Nat → Bool`. -/
theorem eval_formulaToBFormulaShift (base : Nat) {n : Nat} (f : PNP.FiniteSearch.Formula n)
    (a : Nat → Bool) :
    (formulaToBFormulaShift base f).eval a = f.eval (fun i => a (base + i.val)) := by
  induction f with
  | var i => simp [formulaToBFormulaShift, BFormula.eval, PNP.FiniteSearch.Formula.eval]
  | falsum => simp [formulaToBFormulaShift, BFormula.eval, PNP.FiniteSearch.Formula.eval]
  | conj f g ihf ihg => simp [formulaToBFormulaShift, BFormula.eval, PNP.FiniteSearch.Formula.eval, ihf, ihg]
  | neg f ih => simp [formulaToBFormulaShift, BFormula.eval, PNP.FiniteSearch.Formula.eval, ih]

/-- Helper: substituting `b` into variable `0` of `f : Formula (n + 1)` matches evaluating
`formulaToBFormulaShift base f` on any assignment that sets wire `base` to `b`. -/
theorem eval_formulaToBFormulaShift_restrict (base : Nat) {n : Nat}
    (f : PNP.FiniteSearch.Formula (n + 1)) (b : Bool) (a : Nat → Bool) (hb : a base = b) :
    (formulaToBFormulaShift (base + 1) (f.restrict b)).eval a =
      (formulaToBFormulaShift base f).eval a := by
  rw [eval_formulaToBFormulaShift, eval_formulaToBFormulaShift, PNP.FiniteSearch.Formula.eval_restrict]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [PNP.FiniteSearch.extend, hb]
  · simp [PNP.FiniteSearch.extend, Nat.add_assoc, Nat.add_comm 1 j.val]

/-- Helper: `wordGetBit acc.length (acc ++ b :: tail) = b`. -/
theorem wordGetBit_append_cons (acc tail : Word) (b : Bool) :
    wordGetBit acc.length (acc ++ b :: tail) = b := by
  rw [wordGetBit_append]
  simp [wordGetBit]

/-- Helper: `evalAlternatingB` on `encodeRPN φ` depends only on `φ.eval` on every extension of `acc`
of the remaining block lengths; in particular, if two formulas agree on all `k`-bit extensions of
`acc`, they have the same `evalAlternatingB k ex`. -/
theorem evalAlternatingB_unit_congr (φ₁ φ₂ : BFormula) :
    ∀ (k : Nat) (ex : Bool) (acc : Word),
      (∀ tail : Word, tail.length = k →
        φ₁.eval (fun i => wordGetBit i (acc ++ tail)) =
          φ₂.eval (fun i => wordGetBit i (acc ++ tail))) →
      (evalAlternatingB k ex (encodeRPN φ₁) (packUniformBlocks k 1) acc ↔
        evalAlternatingB k ex (encodeRPN φ₂) (packUniformBlocks k 1) acc)
  | 0, _, acc, h => by
      simp only [evalAlternatingB, rpnOk_encodeRPN, evalRPNVal_encodeRPN, true_and]
      have h0 := h [] rfl
      simp only [List.append_nil] at h0
      rw [h0]
  | k + 1, true, acc, h => by
      simp only [packUniformBlocks, evalAlternatingB, fstWord_pairWord, sndWord_pairWord,
        List.length_replicate]
      refine exists_congr fun y => and_congr_right fun hy => ?_
      apply evalAlternatingB_unit_congr φ₁ φ₂ k false (acc ++ y)
      intro tail htl
      have := h (y ++ tail) (by simp [hy, htl]; omega)
      simpa only [List.append_assoc] using this
  | k + 1, false, acc, h => by
      simp only [packUniformBlocks, evalAlternatingB, fstWord_pairWord, sndWord_pairWord,
        List.length_replicate]
      refine forall_congr' fun y => imp_congr_right fun hy => ?_
      apply evalAlternatingB_unit_congr φ₁ φ₂ k true (acc ++ y)
      intro tail htl
      have := h (y ++ tail) (by simp [hy, htl]; omega)
      simpa only [List.append_assoc] using this

/-- **Exact Semantic Equivalence (`evalQBF` on `altQuantList` ↔ `evalAlternatingB`):**
For every alternation depth `k`, starting polarity `ex`, accumulated prefix `acc`, and
`f : PNP.FiniteSearch.Formula (altQuantList k ex).length`, prenex QBF evaluation
`PNP.SelfReduciblePSPACE.evalQBF (altQuantList k ex) f = true` holds if and only if Stockmeyer's
`evalAlternatingB k ex (encodeRPN (formulaToBFormulaShift acc.length f)) (packUniformBlocks k 1) acc`
holds. -/
theorem evalQBF_altQuantList_iff_evalAlternatingB :
    ∀ (k : Nat) (ex : Bool) (acc : Word) (f : PNP.FiniteSearch.Formula (altQuantList k ex).length),
      PNP.SelfReduciblePSPACE.evalQBF (altQuantList k ex) f = true ↔
        evalAlternatingB k ex (encodeRPN (formulaToBFormulaShift acc.length f))
          (packUniformBlocks k 1) acc
  | 0, _, acc, f => by
      dsimp only [altQuantList, List.length_nil] at f ⊢
      simp only [PNP.SelfReduciblePSPACE.evalQBF, evalAlternatingB,
        rpnOk_encodeRPN, evalRPNVal_encodeRPN, true_and, eval_formulaToBFormulaShift]
      have hfin : (fun i : Fin 0 => wordGetBit (acc.length + i.val) acc) = Fin.elim0 := by
        funext i; exact Fin.elim0 i
      rw [hfin]
  | k + 1, true, acc, f => by
      dsimp only [altQuantList] at f ⊢
      simp only [PNP.SelfReduciblePSPACE.evalQBF, Bool.or_eq_true,
        packUniformBlocks, evalAlternatingB, fstWord_pairWord, sndWord_pairWord,
        List.length_replicate]
      have hstep : ∀ b : Bool,
          evalAlternatingB k false
              (encodeRPN (formulaToBFormulaShift (acc ++ [b]).length (f.restrict b)))
              (packUniformBlocks k 1) (acc ++ [b]) ↔
            evalAlternatingB k false (encodeRPN (formulaToBFormulaShift acc.length f))
              (packUniformBlocks k 1) (acc ++ [b]) := by
        intro b
        apply evalAlternatingB_unit_congr
        intro tail _
        rw [List.length_append, List.length_singleton]
        apply eval_formulaToBFormulaShift_restrict
        rw [List.append_assoc]
        exact wordGetBit_append_cons acc tail b
      rw [evalQBF_altQuantList_iff_evalAlternatingB k false (acc ++ [false]) (f.restrict false),
        evalQBF_altQuantList_iff_evalAlternatingB k false (acc ++ [true]) (f.restrict true),
        hstep false, hstep true]
      constructor
      · rintro (hf | ht)
        · exact ⟨[false], rfl, hf⟩
        · exact ⟨[true], rfl, ht⟩
      · rintro ⟨y, hy, hok⟩
        cases y with
        | nil => simp at hy
        | cons b tl =>
            cases tl with
            | cons _ _ => simp at hy
            | nil =>
                cases b
                · exact Or.inl hok
                · exact Or.inr hok
  | k + 1, false, acc, f => by
      dsimp only [altQuantList] at f ⊢
      simp only [PNP.SelfReduciblePSPACE.evalQBF, Bool.and_eq_true,
        packUniformBlocks, evalAlternatingB, fstWord_pairWord, sndWord_pairWord,
        List.length_replicate]
      have hstep : ∀ b : Bool,
          evalAlternatingB k true
              (encodeRPN (formulaToBFormulaShift (acc ++ [b]).length (f.restrict b)))
              (packUniformBlocks k 1) (acc ++ [b]) ↔
            evalAlternatingB k true (encodeRPN (formulaToBFormulaShift acc.length f))
              (packUniformBlocks k 1) (acc ++ [b]) := by
        intro b
        apply evalAlternatingB_unit_congr
        intro tail _
        rw [List.length_append, List.length_singleton]
        apply eval_formulaToBFormulaShift_restrict
        rw [List.append_assoc]
        exact wordGetBit_append_cons acc tail b
      rw [evalQBF_altQuantList_iff_evalAlternatingB k true (acc ++ [false]) (f.restrict false),
        evalQBF_altQuantList_iff_evalAlternatingB k true (acc ++ [true]) (f.restrict true),
        hstep false, hstep true]
      constructor
      · rintro ⟨hf, ht⟩ y hy
        cases y with
        | nil => simp at hy
        | cons b tl =>
            cases tl with
            | cons _ _ => simp at hy
            | nil => cases b <;> assumption
      · intro hall
        exact ⟨hall [false] rfl, hall [true] rfl⟩

/-- **Exact QBF ↔ `B_k` Theorem:**
For every `k : Nat` and `f : PNP.FiniteSearch.Formula (altQuantList k true).length`, both
`PNP.SelfReduciblePSPACE.evalQBF (altQuantList k true) f` and CKS's `qbfATM.eval` agree identically
with Stockmeyer's `bkLang k (pairWord (encodeRPN (formulaToBFormula f)) (packUniformBlocks k 1))`. -/
theorem evalQBF_altQuantList_iff_bkLang (k : Nat)
    (f : PNP.FiniteSearch.Formula (altQuantList k true).length) :
    (PNP.SelfReduciblePSPACE.evalQBF (altQuantList k true) f = true ↔
      bkLang k (pairWord (encodeRPN (formulaToBFormula f)) (packUniformBlocks k 1)) = true) ∧
    (PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval (altQuantList k true).length ⟨altQuantList k true, f⟩ = true ↔
      bkLang k (pairWord (encodeRPN (formulaToBFormula f)) (packUniformBlocks k 1)) = true) := by
  have h1 := evalQBF_altQuantList_iff_evalAlternatingB k true [] f
  have hbk : bkLang k (pairWord (encodeRPN (formulaToBFormula f)) (packUniformBlocks k 1)) = true ↔
      evalAlternatingB k true (encodeRPN (formulaToBFormula f)) (packUniformBlocks k 1) [] := by
    simp [bkLang]
  have heq : PNP.SelfReduciblePSPACE.evalQBF (altQuantList k true) f = true ↔
      bkLang k (pairWord (encodeRPN (formulaToBFormula f)) (packUniformBlocks k 1)) = true :=
    h1.trans hbk.symm
  refine ⟨heq, ?_⟩
  rw [PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval]
  exact heq

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` → Stockmeyer `B_k` & `PH = PSPACE` Collapse Criterion):**
Unites our exact `evalQBF`/`qbfATM` ↔ `bkLang k` semantic bridge with QBF local self-reducibility
(`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`), primitive-recursive `qbfWord`,
the arithmetic `InP qbfWord ↔ qbfExists` equivalence, the non-uniform QBF-collapsing oracle
obstruction (`no_uniform_qbf_collapsing_solver`), and Stockmeyer's `PH = PSPACE → PH` collapse
criterion (`ph_eq_pspace_of_complete_implies_collapse`). -/
theorem bridge_selfReduciblePSPACE_to_stockmeyer_ph :
    (∀ (k : Nat) (f : PNP.FiniteSearch.Formula (altQuantList k true).length),
      PNP.SelfReduciblePSPACE.evalQBF (altQuantList k true) f = true ↔
        bkLang k (pairWord (encodeRPN (formulaToBFormula f)) (packUniformBlocks k 1)) = true) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    (PNP.SATCertificate.InP PNP.SelfReduciblePSPACE.qbfWord ↔
      PNP.SelfReduciblePSPACE.qbfExists.Evalb (M := Nat) ![]) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ {C : Lang}, InPSPACE C → (∀ L : Lang, InPSPACE L → PolyManyOneRed L C) →
      ((∀ L : Lang, InPH L ↔ InPSPACE L) → ∃ k : Nat, ∀ L : Lang, InPH L ↔ InSigmaP k L) ∧
      ((∀ k : Nat, ∃ L : Lang, InPH L ∧ ¬ InSigmaP k L) → ∃ L : Lang, InPSPACE L ∧ ¬ InPH L)) :=
  ⟨fun k f => (evalQBF_altQuantList_iff_bkLang k f).1,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.qbfWord_primrec,
   PNP.SelfReduciblePSPACE.inP_qbfWord_iff_qbfExists,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   fun hCin hChard => ph_eq_pspace_of_complete_implies_collapse hCin hChard⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` & Stockmeyer (1976) Grand Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis` → Stockmeyer `PH`):**
Projects strictly the choice-free constructive core (active-variable SAT equivalence and
constructive non-uniform lower bound `¬InPPoly diagonalHardLang`), the seven-way `¬InP satWord`
equivalence, and the four-barrier synthesis alongside Stockmeyer's unconditional hierarchy
inclusions and collapse criteria. -/
theorem bridge_grandBarrierSynthesis_to_stockmeyer_ph
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    ((¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
      PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) := by
  have h1 := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨h1.1, h1.2.1, h7.1, h7.2.1, h4.2.1.1, h4.1.2⟩

/-- **Stockmeyer (1976) Grand Atlas Theorem:**
Unites every flagship result of our four-file Stockmeyer (1976) formalization:
1. **Theorem 3.1 Lattice:** Three-way `Δ_k^P`/`Σ_k^P`/`Π_k^P` inclusions, closures (`∪`, `∩`, `≤_m^p`,
   `≤_{tt}^p`, `≤_T^p`), and oracle-negation invariance (`stockmeyer76_theorem_3_1_lattice`).
2. **Theorem 3.2 Full Upward Collapses:** All four classical upward collapse criteria
   (`Σ_k^P = Π_k^P`, `Σ_k^P = Σ_{k+1}^P`, `Δ_{k+1}^P = Σ_{k+1}^P`, `P = NP`, `NP = co-NP`).
3. **Theorem 4.1 Alternating Bounded Quantifiers:** Bidirectional equivalence between the inductive
   oracle hierarchy and `k`-alternating polynomial-length bounded quantifiers over `P`.
4. **`PH ⊆ PSPACE` & `PH = PSPACE` Collapse Criterion:** Explicit recursive stack-depth simulation
   (`PH ⊆ InPSPACE`) and finite collapse whenever `PH` contains a `≤_m^p`-complete language.
5. **Natural Problems & Sharpness:** `FORMULA-EQUIV ∈ Π_1^P`, `MIN-FORMULA ∈ Σ_2^P`,
   `MIN-DNF ∈ Σ_2^P`, `INEQ ∈ Σ_2^P`, `B_k ∈ Σ_k^P`, `B_1`/`B_2` completeness for uniform circuits,
   oracle-complement sharpness, concrete `Δ_2^P` (`SAT ∧ UNSAT`), and kernel-checked `decide`
   witnesses.
6. **Five Live Public `PNP` Bridges:** `FiniteAutomata`, `ComputablePeanoProof`,
   `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and `GrandBarrierSynthesis`. -/
theorem stockmeyer76_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Stockmeyer Theorem 3.1 lattice:
    ((∀ k L, InSigmaP k L → InDeltaP (k + 1) L) ∧
     (∀ k L, InPiP k L → InDeltaP (k + 1) L) ∧
     (∀ k L, InDeltaP k L → InSigmaP k L ∧ InPiP k L) ∧
     (∀ k L₁ L₂, PolyTuringRed L₁ L₂ → InDeltaP k L₂ → InDeltaP k L₁) ∧
     (∀ k L, InDeltaP (k + 1) L ↔ ∃ A, InPiP k A ∧ InPOracle A L) ∧
     (∀ k L, InSigmaP (k + 1) L ↔ ∃ A, InPiP k A ∧ InNPOracle A L)) ∧
    -- (2) Stockmeyer Theorem 3.2 upward collapses:
    ((∀ k, 1 ≤ k → (∀ L, InSigmaP k L ↔ InPiP k L) → ∀ L, InPH L ↔ InSigmaP k L) ∧
     (∀ k, (∀ L, InSigmaP k L ↔ InSigmaP (k + 1) L) → ∀ L, InPH L ↔ InSigmaP k L) ∧
     (∀ k, (∀ L, InDeltaP (k + 1) L ↔ InSigmaP (k + 1) L) → ∀ L, InPH L ↔ InDeltaP (k + 1) L) ∧
     ((∀ L, InP L ↔ InNP L) → ∀ L, InPH L ↔ InP L) ∧
     ((∀ L, InNP L ↔ InCoNP L) → ∀ L, InPH L ↔ InNP L)) ∧
    -- (3) Stockmeyer Theorem 4.1 alternating bounded quantifiers:
    ((∀ k L, InSigmaP k L ↔ BoundedQuant k true L) ∧
     (∀ k L, InPiP k L ↔ BoundedQuant k false L)) ∧
    -- (4) `PH ⊆ PSPACE` & `PH = PSPACE` collapse criterion:
    ((∀ L, InPH L → InPSPACE L) ∧
     (∀ {C : Lang}, InPSPACE C → (∀ L : Lang, InPSPACE L → PolyManyOneRed L C) →
       ((∀ L : Lang, InPH L ↔ InPSPACE L) → ∃ k : Nat, ∀ L : Lang, InPH L ↔ InSigmaP k L) ∧
       ((∀ k : Nat, ∃ L : Lang, InPH L ∧ ¬ InSigmaP k L) → ∃ L : Lang, InPSPACE L ∧ ¬ InPH L))) ∧
    -- (5) Natural problems & sharpness witnesses:
    (InPiP 1 formulaEquivLang ∧ InSigmaP 2 minFormulaLang ∧ InSigmaP 2 minDNFLang ∧
     InSigmaP 2 iexprIneqLang ∧ (∀ k, InSigmaP k (bkLang k)) ∧
     InDeltaP 2 satAndUnsatLang ∧ (∃ z, satAndUnsatLang z = true) ∧
     (∃ z, minDNFLang z = true) ∧ (∃ z, bkLang 2 z = true)) ∧
    -- (6) Five live public repository bridges:
    ((∀ words : List Word, InP (PNP.FiniteAutomata.decideWord words)) ∧
     Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
     (∀ (φ : BFormula) (k m : Nat),
       let V : List Word → Bool := fun ys => φ.eval (fun i => wordGetBit i ys.flatten)
       PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
           (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, true, [], []⟩ (k * (m + 1)) [] = true ↔
         bkLang k (pairWord (encodeRPN φ) (packUniformBlocks k m)) = true) ∧
     (∀ (k : Nat) (f : PNP.FiniteSearch.Formula (altQuantList k true).length),
       PNP.SelfReduciblePSPACE.evalQBF (altQuantList k true) f = true ↔
         bkLang k (pairWord (encodeRPN (formulaToBFormula f)) (packUniformBlocks k 1)) = true) ∧
     (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) := by
  have h4 := stockmeyer76_flagship_theorem_4_natural_problems
  have h5 := stockmeyer76_flagship_theorem_5_sharpness
  have hb5 := bridge_grandBarrierSynthesis_to_stockmeyer_ph
  exact ⟨⟨fun _ _ => inSigmaP_subset_inDeltaP_succ,
     fun _ _ => inPiP_subset_inDeltaP_succ,
     fun _ _ => inDeltaP_subset_inSigmaP_inter_inPiP,
     fun _ _ _ => inDeltaP_of_polyTuring,
     inDeltaP_succ_iff_pOracle_pi,
     inSigmaP_succ_iff_npOracle_pi⟩,
    ⟨fun _ hk h => (collapse_of_sigma_eq_pi hk h).2.2,
     fun _ h => (collapse_of_sigma_eq_sigma_succ h).2,
     fun _ h => (collapse_of_delta_succ_eq_sigma_succ h).2,
     collapse_of_P_eq_NP,
     collapse_of_NP_eq_coNP⟩,
    ⟨stockmeyer76_theorem_4_1_sigma, stockmeyer76_theorem_4_1_pi⟩,
    ⟨fun _ => ph_subset_inPSPACE, fun hC hH => ph_eq_pspace_of_complete_implies_collapse hC hH⟩,
    ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1,
     h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2⟩,
    ⟨finiteAutomata_decideWord_inP,
     PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
     sigmaATM_dfsEval_iff_bkLang,
     fun k f => (evalQBF_altQuantList_iff_bkLang k f).1,
     hb5.2.1⟩⟩

end PNP.PolyHierarchyStockmeyer76Atlas
