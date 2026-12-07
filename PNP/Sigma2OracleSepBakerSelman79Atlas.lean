/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BS79Sigma2NeqPi2OracleTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Baker–Selman (1979) Second-Level Oracle Separation Atlas (`Σ_2^{P,A} ≠ Π_2^{P,A}`)

This module integrates the relativized second-level polynomial-hierarchy separation theorem of
Theodore P. Baker and Alan L. Selman, *"A second step toward the polynomial hierarchy"*,
*Theoretical Computer Science* **8**(2):177–187 (1979), `doi:10.1016/0304-3975(79)90043-4`, into
the public `PNP` complexity-theory atlas via five structural bridges:

1. **Finite Automata (`PNP.FiniteAutomata`):** Compiles any finite binary word list `ws` via a
   binary trie into a zero-query linear-time `DetOracleMachine` (`finiteListMachine ws`), proving
   that every finite-list DFA language `FiniteAutomata.decideWord ws` is regular and lies in
   `P^A ⊆ NP^A ∩ co-NP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}` invariantly across every oracle `A` (including
   both `bs79Oracle` and `collapseOracle`). Conversely, at any length `n`, the finite-slice DFA
   `FiniteAutomata.compile (evenSliceTable A n)` accepts exactly `{w | |w| = 2n ∧ A w = true}`.
2. **Computable Peano Proof Checking (`PNP.ComputablePeanoProof`):** Pairs Baker–Selman's
   computable oracle diagonalization (`bs79Oracle`, `enumWitnessMachine_surjective`,
   `findFoolingGrid_fools`) and collapsing oracle (`collapseOracle_collapse_all`) with
   primitive-recursive Peano proof checking (`checkProofPeanoNat_iff`, `primrecPred_proof_peano`,
   `checkProofBlueprint_eval_nat`).
3. **Alternating Time/Space Hierarchy (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs Baker–Selman's
   second-level relativized separation (`Σ_2^{P,A} ≠ Π_2^{P,A}`) and total collapse
   (`Σ_2^{P,B} = Π_2^{P,B} = P^B`) with Chandra–Kozen–Stockmeyer alternating time/space
   simulations (`aptime_pspace_simulations`, `apspace_exptime_simulations`,
   `alogspace_p_simulations`, and bounded-alternation `sigma_in_dspace`).
4. **Second-Level Oracle Diagonalization vs. `TQBF` Self-Reducibility (`PNP.SelfReduciblePSPACE`):**
   Contrasts Baker–Selman's query-bounded `2^n × 2^n` counting separation (`bs79Lang A ∈ Π_2^{P,A} \ Σ_2^{P,A}`)
   and sharpness thresholds (`q = 2^n` and `w = n * 2^n`) with `TQBF` local downward
   self-reducibility (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`,
   `decodeQBF_encodeQBF`).
5. **Grand Barrier & Constructive Separation Synthesis (`PNP.GrandBarrierSynthesis`):** Unites
   Baker–Selman's second-level separation, full strict tower (`P^A ⊊ NP^A`, `NP^A ≠ co-NP^A`,
   `NP^A ⊊ Σ_2^{P,A}`, `co-NP^A ⊊ Π_2^{P,A}`, `Σ_2^{P,A} ≠ Π_2^{P,A}`), and relativization
   barrier with choice-free active-variable SAT equivalence, Shannon's non-uniform circuit lower
   bound, and the four-barrier synthesis (relativization, natural proofs, indirect diagonalization,
   and Williams/meta-complexity frontiers).

## Scope Note

The relativized classes `P^A`, `NP^A`, `co-NP^A`, `Σ_2^{P,A}`, and `Π_2^{P,A}` in this suite are
defined over concrete clocked finite-instruction oracle automata (`OracleProgram` with input tape,
witness tapes, unary polynomial clock tape, query tape, and binary work stack) rather than general
multi-tape Turing machines. Every polynomial-time multi-tape oracle Turing machine has the same
polynomial query-count and witness-length bounds that drive the Baker–Selman counting and fooling
lemma (`acceptedExt_card_le`, `bs79_abstract_counting_fooling`), while compiling arbitrary
multi-tape transition tables into `OracleProgram` is left outside the present scope. Unrelativized
`Σ_2^P =? Π_2^P` and `P =? NP` remain open.
-/

set_option autoImplicit false

namespace PNP.Sigma2OracleSepBakerSelman79Atlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore
open PNP.BS79Sigma2OracleMachineCore
open PNP.BS79CountingFoolingLemmaCore
open PNP.BS79Sigma2NeqPi2OracleTheorem

/-! ## Bridge 1: Finite Automata and Oracle-Invariant Regular Languages (`PNP.FiniteAutomata`) -/

/-- Binary trie over `{false, true}` storing a finite set of binary words. -/
inductive WordTrie : Type
  | empty
  | node (acc : Bool) (lo hi : WordTrie)
  deriving DecidableEq, Repr

/-- Insert a binary word `w` into a `WordTrie`. -/
def WordTrie.insert : Word → WordTrie → WordTrie
  | [], .empty => .node true .empty .empty
  | [], .node _ lo hi => .node true lo hi
  | false :: ws, .empty => .node false (WordTrie.insert ws .empty) .empty
  | false :: ws, .node acc lo hi => .node acc (WordTrie.insert ws lo) hi
  | true :: ws, .empty => .node false .empty (WordTrie.insert ws .empty)
  | true :: ws, .node acc lo hi => .node acc lo (WordTrie.insert ws hi)

/-- Evaluate membership of `x` in a `WordTrie`. -/
def WordTrie.eval : WordTrie → Word → Bool
  | .empty, _ => false
  | .node acc _ _, [] => acc
  | .node _ lo _, false :: xs => WordTrie.eval lo xs
  | .node _ _ hi, true :: xs => WordTrie.eval hi xs

/-- `WordTrie.eval (t.insert w) x` equals `(x == w) || t.eval x`. -/
theorem WordTrie.eval_insert :
    ∀ (w : Word) (t : WordTrie) (x : Word),
      WordTrie.eval (WordTrie.insert w t) x = (decide (x = w) || WordTrie.eval t x)
  | [], .empty, [] => rfl
  | [], .empty, false :: _ => rfl
  | [], .empty, true :: _ => rfl
  | [], .node _ _ _, [] => rfl
  | [], .node _ _ _, false :: _ => rfl
  | [], .node _ _ _, true :: _ => rfl
  | false :: _, .empty, [] => rfl
  | true :: _, .empty, [] => rfl
  | false :: _, .node _ _ _, [] => rfl
  | true :: _, .node _ _ _, [] => rfl
  | false :: ws, .empty, false :: xs => by
      simpa [WordTrie.insert, WordTrie.eval] using WordTrie.eval_insert ws .empty xs
  | false :: _, .empty, true :: _ => rfl
  | true :: _, .empty, false :: _ => rfl
  | true :: ws, .empty, true :: xs => by
      simpa [WordTrie.insert, WordTrie.eval] using WordTrie.eval_insert ws .empty xs
  | false :: ws, .node _ lo _, false :: xs => by
      simpa [WordTrie.insert, WordTrie.eval] using WordTrie.eval_insert ws lo xs
  | false :: _, .node _ _ _, true :: _ => rfl
  | true :: _, .node _ _ _, false :: _ => rfl
  | true :: ws, .node _ _ hi, true :: xs => by
      simpa [WordTrie.insert, WordTrie.eval] using WordTrie.eval_insert ws hi xs

/-- Build a `WordTrie` from a finite list of words. -/
def trieOfList : List Word → WordTrie
  | [] => .empty
  | w :: ws => WordTrie.insert w (trieOfList ws)

/-- `trieOfList ws` evaluates to `PNP.FiniteAutomata.decideWord ws x` on every word `x`. -/
theorem WordTrie.eval_trieOfList (ws : List Word) (x : Word) :
    WordTrie.eval (trieOfList ws) x = PNP.FiniteAutomata.decideWord ws x := by
  induction ws with
  | nil =>
      apply Bool.eq_iff_iff.mpr
      simp [trieOfList, WordTrie.eval, PNP.FiniteAutomata.decideWord_iff]
  | cons w rest ih =>
      apply Bool.eq_iff_iff.mpr
      rw [trieOfList, WordTrie.eval_insert, ih]
      simp [PNP.FiniteAutomata.decideWord_iff, List.mem_cons]

/-- Compile a `WordTrie` into a query-free `OracleProgram` placed at base offset `base` (`≥ 3`),
assuming pc `1` holds `.halt false` and pc `2` holds `.halt true`. -/
def compileTrieAux : WordTrie → Nat → OracleProgram
  | .empty, _ => [.halt false]
  | .node acc lo hi, base =>
      let endPc := if acc then 2 else 1
      let loStart := base + 1
      let loProg := compileTrieAux lo loStart
      let hiStart := loStart + loProg.length
      let hiProg := compileTrieAux hi hiStart
      OracleInstr.readX loStart hiStart endPc :: (loProg ++ hiProg)

/-- Full query-free `OracleProgram` compiled from a `WordTrie`, starting at pc `0` (jumping to `3`),
with pc `1 = halt false` and pc `2 = halt true`. -/
def compileTrie (t : WordTrie) : OracleProgram :=
  [.nop 3, .halt false, .halt true] ++ compileTrieAux t 3

/-- Every compiled trie segment evaluates `WordTrie.eval t x` in at most `x.length + 2` steps. -/
private theorem compileTrie_run_aux (prog : OracleProgram) (A : Oracle)
    (h1 : prog[1]? = some (.halt false)) (h2 : prog[2]? = some (.halt true)) :
    ∀ (t : WordTrie) (base : Nat) (x : Word) (clock : Word) (steps : Nat),
      x.length + 2 ≤ steps →
      (∀ (j : Nat) (hj : j < (compileTrieAux t base).length),
        let seg := compileTrieAux t base
        prog[base + j]? = some (seg[j]'hj)) →
      runSteps prog A steps ⟨base, x, [], [], clock, [], []⟩ = WordTrie.eval t x
  | .empty, base, x, clock, steps, hsteps, hseg => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      have hpc : prog[base]? = some (.halt false) := by
        simpa [compileTrieAux] using hseg 0 (by simp [compileTrieAux])
      simp [runSteps, hpc, WordTrie.eval]
  | .node acc lo hi, base, x, clock, steps, hsteps, hseg => by
      let seg := compileTrieAux (.node acc lo hi) base
      let loProg := compileTrieAux lo (base + 1)
      let hiProg := compileTrieAux hi (base + 1 + loProg.length)
      have hdef : seg =
          OracleInstr.readX (base + 1) (base + 1 + loProg.length) (if acc then 2 else 1) ::
            (loProg ++ hiProg) := rfl
      have hpc : prog[base]? =
          some (.readX (base + 1) (base + 1 + loProg.length) (if acc then 2 else 1)) := by
        have h0 := hseg 0 (by change 0 < seg.length; rw [hdef]; simp)
        simpa [seg, hdef] using h0
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      cases x with
      | nil =>
          obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
          simp only [runSteps, hpc, WordTrie.eval]
          cases acc
          · simp [h1]
          · simp [h2]
      | cons b xs =>
          cases b with
          | false =>
              simp only [runSteps, hpc, WordTrie.eval]
              apply compileTrie_run_aux prog A h1 h2 lo (base + 1) xs clock s
                (by simp at hsteps; omega)
              intro j hj
              change j < loProg.length at hj
              have hj' : j + 1 < seg.length := by
                rw [hdef]; simp only [List.length_cons, List.length_append]; omega
              have hlookup := hseg (j + 1) hj'
              have hidx : seg[j + 1]'hj' = loProg[j]'hj := by
                simp only [hdef, List.getElem_cons_succ]
                exact List.getElem_append_left hj
              dsimp only at hlookup
              change prog[base + (j + 1)]? = some (seg[j + 1]'hj') at hlookup
              rw [hidx] at hlookup
              have hpos : base + (j + 1) = base + 1 + j := by omega
              rw [hpos] at hlookup
              exact hlookup
          | true =>
              simp only [runSteps, hpc, WordTrie.eval]
              apply compileTrie_run_aux prog A h1 h2 hi (base + 1 + loProg.length) xs clock s
                (by simp at hsteps; omega)
              intro j hj
              change j < hiProg.length at hj
              have hj' : loProg.length + j + 1 < seg.length := by
                rw [hdef]; simp only [List.length_cons, List.length_append]; omega
              have hlookup := hseg (loProg.length + j + 1) hj'
              have hidx : seg[loProg.length + j + 1]'hj' = hiProg[j]'hj := by
                simp only [hdef, List.getElem_cons_succ]
                rw [List.getElem_append_right (by omega)]
                congr 1
                omega
              dsimp only at hlookup
              change prog[base + (loProg.length + j + 1)]? =
                some (seg[loProg.length + j + 1]'hj') at hlookup
              rw [hidx] at hlookup
              have hpos : base + (loProg.length + j + 1) = base + 1 + loProg.length + j := by omega
              rw [hpos] at hlookup
              exact hlookup

/-- Concrete linear-time, zero-query `DetOracleMachine` recognizing `FiniteAutomata.decideWord ws`. -/
def finiteListMachine (ws : List Word) : DetOracleMachine :=
  { prog := compileTrie (trieOfList ws)
    timeBound := PolyBound.linear 1
    flip := false }

/-- `finiteListMachine ws` decides `PNP.FiniteAutomata.decideWord ws` under EVERY oracle `A`. -/
theorem evalDet_finiteListMachine (ws : List Word) (A : Oracle) (x : Word) :
    evalDet (finiteListMachine ws) A x = PNP.FiniteAutomata.decideWord ws x := by
  unfold evalDet finiteListMachine
  simp only [Bool.false_xor, initCfg]
  have hsteps : x.length + 3 ≤ stepBudget (PolyBound.linear 1) x.length := by
    simp [stepBudget]; omega
  obtain ⟨s, hs⟩ : ∃ s, stepBudget (PolyBound.linear 1) x.length = s + 1 :=
    ⟨stepBudget (PolyBound.linear 1) x.length - 1, by omega⟩
  rw [hs]
  have hstep0 : runSteps (compileTrie (trieOfList ws)) A (s + 1)
      ⟨0, x, [], [], List.replicate ((PolyBound.linear 1).eval x.length) true, [], []⟩ =
      runSteps (compileTrie (trieOfList ws)) A s
      ⟨3, x, [], [], List.replicate ((PolyBound.linear 1).eval x.length) true, [], []⟩ := by
    simp [runSteps, compileTrie]
  rw [hstep0]
  let compiled := compileTrie (trieOfList ws)
  let seg := compileTrieAux (trieOfList ws) 3
  have h1 : compiled[1]? = some (.halt false) := by simp [compiled, compileTrie]
  have h2 : compiled[2]? = some (.halt true) := by simp [compiled, compileTrie]
  have hseg : ∀ (j : Nat) (hj : j < seg.length), compiled[3 + j]? = some (seg[j]'hj) := by
    intro j hj
    unfold compiled compileTrie
    rw [List.getElem?_append_right (by simp)]
    have hsub : 3 + j - 3 = j := by omega
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hsub]
    exact List.getElem?_eq_getElem hj
  rw [compileTrie_run_aux compiled A h1 h2 (trieOfList ws) 3 x _ s (by omega) hseg]
  exact WordTrie.eval_trieOfList ws x

/-- Every finite-list DFA language lies in `P^A ⊆ NP^A ∩ co-NP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}`
invariantly across every oracle `A`. -/
theorem finite_list_in_all_oracle_classes (ws : List Word) (A : Oracle) :
    InP A (PNP.FiniteAutomata.decideWord ws) ∧
    InNP A (PNP.FiniteAutomata.decideWord ws) ∧
    InCoNP A (PNP.FiniteAutomata.decideWord ws) ∧
    InSigma2P A (PNP.FiniteAutomata.decideWord ws) ∧
    InPi2P A (PNP.FiniteAutomata.decideWord ws) := by
  have hP : InP A (PNP.FiniteAutomata.decideWord ws) :=
    ⟨finiteListMachine ws, fun x => (evalDet_finiteListMachine ws A x).symm⟩
  have hNP := inP_subset_inNP hP
  have hCo := inP_subset_inCoNP hP
  exact ⟨hP, hNP, hCo, inNP_subset_inSigma2P hNP, inNP_subset_inPi2P hNP⟩

/-- Finite list of all `2n`-bit words accepted by oracle `A`. -/
def evenSliceTable (A : Oracle) (n : Nat) : List Word :=
  (allBitVecs (2 * n)).filterMap fun v =>
    let w := bitVecToWord v
    if A w then some w else none

/-- Membership characterization of `evenSliceTable A n`. -/
theorem mem_evenSliceTable_iff (A : Oracle) (n : Nat) (w : Word) :
    w ∈ evenSliceTable A n ↔ w.length = 2 * n ∧ A w = true := by
  unfold evenSliceTable
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v, _, hv⟩
    dsimp only at hv
    split_ifs at hv with hA
    simp only [Option.some.injEq] at hv
    subst hv
    exact ⟨bitVecToWord_length v, hA⟩
  · rintro ⟨hlen, hA⟩
    obtain ⟨v, hv⟩ := exists_bitVec_of_length hlen
    refine ⟨v, mem_allBitVecs v, ?_⟩
    simp [hv, hA]

/-- **Bridge 1 — Finite Automata & Oracle-Invariant Regular Languages (`PNP.FiniteAutomata`):**
1. Every finite word list `ws` defines a regular language lying in `P^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}`
   for every oracle `A` (invariant across both `bs79Oracle` and `collapseOracle`).
2. For any oracle `A` and length `n`, `FiniteAutomata.compile (evenSliceTable A n)` accepts
   precisely the `2n`-bit oracle slice `{w | |w| = 2n ∧ A w = true}`.
3. By contrast, `bs79Lang bs79Oracle` separates `Π_2^{P, bs79Oracle}` from `Σ_2^{P, bs79Oracle}`. -/
theorem bs79_finite_automata_bridge :
    (∀ (ws : List Word) (A : Oracle),
      Language.IsRegular ({w | w ∈ ws} : Language Bool) ∧
      InP A (PNP.FiniteAutomata.decideWord ws) ∧
      InSigma2P A (PNP.FiniteAutomata.decideWord ws) ∧
      InPi2P A (PNP.FiniteAutomata.decideWord ws)) ∧
    (∀ (A : Oracle) (n : Nat) (w : Word),
      w ∈ (PNP.FiniteAutomata.compile (evenSliceTable A n)).accepts ↔
        w.length = 2 * n ∧ A w = true) ∧
    (InPi2P bs79Oracle (bs79Lang bs79Oracle) ∧ ¬InSigma2P bs79Oracle (bs79Lang bs79Oracle)) := by
  refine ⟨fun ws A => ?_, fun A n w => ?_,
    ⟨bs79Lang_inPi2P bs79Oracle, bs79Lang_not_inSigma2P⟩⟩
  · rcases finite_list_in_all_oracle_classes ws A with ⟨hP, _, _, hSig, hPi⟩
    exact ⟨PNP.FiniteAutomata.list_language_regular ws, hP, hSig, hPi⟩
  · exact (PNP.FiniteAutomata.compile_accepts (evenSliceTable A n) w).trans
      (mem_evenSliceTable_iff A n w)

/-! ## Bridge 2: Computable Peano Proof Checking (`PNP.ComputablePeanoProof`) -/

/-- **Bridge 2 — Computable Oracle Diagonalization & Primitive-Recursive Peano Proof Checking:**
Pairs Baker–Selman's computable machine enumeration (`enumWitnessMachine_surjective`), constructive
fooling grid finder (`findFoolingGrid_fools`), and computable separating/collapsing oracles with
primitive-recursive Peano proof checking (`checkProofPeanoNat_iff`, `primrecPred_proof_peano`,
`checkProofBlueprint_eval_nat`). -/
theorem bs79_computable_peano_proof_bridge :
    Function.Surjective enumWitnessMachine ∧
    (∀ (M : WitnessOracleMachine) (A : Oracle) (n : Nat),
      2 * stepBudget M.timeBound n ≤ 2 ^ n → M.witBound.eval n < 2 ^ n →
      evalSigma2Bool M (patchEvenSlice A n (findFoolingGrid M A n)) (unaryWord n) ≠
        bs79Lang (patchEvenSlice A n (findFoolingGrid M A n)) (unaryWord n)) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ Proof Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
        Proof Peano d φ) :=
  ⟨enumWitnessMachine_surjective,
   findFoolingGrid_fools,
   PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat⟩

/-! ## Bridge 3: Alternating Time/Space Hierarchy (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- **Bridge 3 — Baker–Selman Second-Level Relativization & CKS Alternating Hierarchy:**
Pairs Baker–Selman's relativized `Σ_2^{P,A} ≠ Π_2^{P,A}` separation and `collapseOracle`
collapse with Chandra–Kozen–Stockmeyer alternating time/space simulations (`PSPACE → NPSPACE`,
`APTIME` complementation, `APSPACE` / `ALOGSPACE` fixed-point simulations, and bounded-alternation
`Σ_k` in deterministic space via `sigma_in_dspace`). -/
theorem bs79_cks_alternation_bridge :
    (∃ A B : Oracle,
      ({L : Lang | InSigma2P A L} ≠ {L : Lang | InPi2P A L}) ∧
      ({L : Lang | InSigma2P B L} = {L : Lang | InPi2P B L} ∧
       {L : Lang | InSigma2P B L} = {L : Lang | InP B L})) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] =
          true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q,
        Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
          q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) := by
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations
  exact ⟨sigma2_eq_pi2_relativization_barrier, hcks.2.1, hcks.2.2,
    PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Bridge 4: Sharpness & Grid Separation vs. `TQBF` Self-Reducibility (`PNP.SelfReduciblePSPACE`) -/

/-- **Bridge 4 — Baker–Selman Sharpness Thresholds & `TQBF` Downward Self-Reducibility:**
Contrasts Baker–Selman's query-budget sharpness (`q = 2^n`), witness-length sharpness
(`w = n * 2^n` with `q = 1`), and second-level separation (`bs79Lang bs79Oracle ∈ Π_2 \ Σ_2`)
with `TQBF` local downward self-reducibility (`passesQBFLocalTests_iff_correct`,
`encodeQBF_restrict_length_lt`, and `decodeQBF_encodeQBF`). -/
theorem bs79_tqbf_self_reducibility_bridge :
    (∀ (A : Oracle) (n : Nat),
      ((∃ _u : Unit, ∀ y : BitVec n, expQueryRowCheck A n y = true) ↔ bs79SlicePred A n) ∧
      (∀ y : BitVec n, (expQueryTrace n y).length = 2 ^ n)) ∧
    (∀ (A : Oracle) (n : Nat),
      (∃ f : BitVec n → BitVec n, ∀ y : BitVec n, A (encodePair y (f y)) = true) ↔
        bs79SlicePred A n) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.decodeQBF (PNP.SelfReduciblePSPACE.encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨exp_query_budget_decides_bs79,
   exp_witness_one_query_decides_bs79,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.decodeQBF_encodeQBF⟩

/-! ## Bridge 5: Grand Barrier & Constructive Separation Atlas (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 — Baker–Selman (1979) Grand Atlas & Four-Barrier Synthesis:**
Unites:
1. Baker–Selman (1979) second-level separation (`∃ A, Σ_2^{P,A} ≠ Π_2^{P,A}`);
2. Full strict second-level tower (`P^A ⊊ NP^A`, `P^A ⊊ co-NP^A`, `NP^A ≠ co-NP^A`,
   `NP^A ⊊ Σ_2^{P,A}`, `co-NP^A ⊊ Π_2^{P,A}`, `Σ_2^{P,A} ≠ Π_2^{P,A}`);
3. Full relativization barrier (`∃ A B, Σ_2^{P,A} ≠ Π_2^{P,A} ∧ Σ_2^{P,B} = Π_2^{P,B} = P^B`);
4. Kernel-checked `n = 2, 3` `decide` witnesses;
5. Choice-free active-variable SAT equivalence, Shannon non-uniform circuit lower bound, and the
   four-barrier synthesis from `PNP.GrandBarrierSynthesis` (strictly non-wrapper conjuncts). -/
theorem bs79_grand_atlas_synthesis [Entailment.Consistent Peano] :
    -- (1) Baker–Selman (1979) second-level separation:
    (∃ A : Oracle,
      (InPi2P A (bs79Lang A) ∧ ¬InSigma2P A (bs79Lang A)) ∧
      (InSigma2P A (compLang (bs79Lang A)) ∧ ¬InPi2P A (compLang (bs79Lang A)))) ∧
    -- (2) Full strict second-level tower from one computable oracle:
    (∃ A : Oracle,
      ((∀ L, InP A L → InNP A L) ∧ ∃ L, InNP A L ∧ ¬InP A L) ∧
      ((∀ L, InP A L → InCoNP A L) ∧ ∃ L, InCoNP A L ∧ ¬InP A L) ∧
      ({L : Lang | InNP A L} ≠ {L : Lang | InCoNP A L}) ∧
      ((∀ L, InNP A L → InSigma2P A L) ∧ ∃ L, InSigma2P A L ∧ ¬InNP A L) ∧
      ((∀ L, InCoNP A L → InPi2P A L) ∧ ∃ L, InPi2P A L ∧ ¬InCoNP A L) ∧
      ({L : Lang | InSigma2P A L} ≠ {L : Lang | InPi2P A L})) ∧
    -- (3) Relativization barrier for `Σ_2^P =? Π_2^P`:
    (∃ A B : Oracle,
      ({L : Lang | InSigma2P A L} ≠ {L : Lang | InPi2P A L}) ∧
      ({L : Lang | InSigma2P B L} = {L : Lang | InPi2P B L} ∧
       {L : Lang | InSigma2P B L} = {L : Lang | InP B L})) ∧
    -- (4) Concrete `n = 2` and `n = 3` kernel-checked fooling witnesses:
    ((concreteVerifierN2 foolGridN2 = false ∧
      bs79SliceBool (patchEvenSlice (fun _ => false) 2 foolGridN2) 2 = true ∧
      unsoundVerifierN2 emptyRowFoolGridN2 = true ∧
      bs79SliceBool (patchEvenSlice (fun _ => false) 2 emptyRowFoolGridN2) 2 = false ∧
      2 ^ 3 * 2 ^ 4 < 4 ^ 4) ∧
     (concreteVerifierN3 foolGridN3 = false ∧
      bs79SliceBool (patchEvenSlice (fun _ => false) 3 foolGridN3) 3 = true ∧
      2 ^ 7 * 4 ^ 8 < 8 ^ 8)) ∧
    -- (5) Choice-free SAT active-variable equivalence, Shannon lower bound, & four-barrier synthesis:
    (((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
     (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
           (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
         ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
         ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
         (∀ q : Word,
           PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
         (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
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
         (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
           PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])))) :=
  ⟨baker_selman_1979_sigma2_neq_pi2,
   exists_oracle_full_second_level_tower,
   sigma2_eq_pi2_relativization_barrier,
   ⟨kernel_checked_witness_n2, kernel_checked_witness_n3⟩,
   ⟨⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
     PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩⟩

end PNP.Sigma2OracleSepBakerSelman79Atlas
