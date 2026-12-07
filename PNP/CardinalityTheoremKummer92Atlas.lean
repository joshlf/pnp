/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Foundation.FirstOrder.Incompleteness.Church
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.Kummer92BoundedQueryAndSharpnessTheorem
import PNP.SelfReduciblePSPACE

/-!
# Kummer (1992) Cardinality Theorem & Beigel Nonspeedup Atlas

This module integrates the complete formalization of Martin Kummer (1992),
*"A proof of Beigel's cardinality conjecture"*, *The Journal of Symbolic Logic* 57(2):677–681
(June 1992), `doi:10.2307/2275299`, across `PNP.Kummer92CardEnumAndTreeCore`,
`PNP.Kummer92GeneralCardinalityTheoremCore`, and `PNP.Kummer92BoundedQueryAndSharpnessTheorem`
with five live `PNP` modules:

1. **Bridge 1 (`PNP.FiniteAutomata`):**
   Finite-language DFA membership (`PNP.FiniteAutomata.decideWord`) coded on `ℕ` is computable,
   hence admits both `CardEnumTotal n` and `CardEnumRE n` for every `n ≥ 1`, witnessed on a
   concrete automaton by `decide`.
2. **Bridge 2 (`PNP.ComputablePeanoProof` + `Foundation.FirstOrder.Incompleteness.Church`):**
   Under `[Entailment.Consistent Peano]`, the coded Peano Arithmetic theoremhood predicate
   `peanoProvableBool : ℕ → Bool` is `REPred` (via `checkProofPeanoNat_primrec`) and not computable
   (via Church's theorem `uncomputable_theory_of_consistent`). Consequently, `peanoProvableBool`
   admits NO r.e. `n`-cardinality enumerator for ANY `n ≥ 1`, NO `k`-adaptive-query computation of
   `#_{2^k}` relative to ANY oracle `B`, and satisfies the razor-sharp `2^k - 1` vs. `2^k`
   bounded-query dichotomy for every `k ≥ 1`.
3. **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Fixed-alternation bounded-block quantified predicates `QPred m V k ex` decided by `sigmaATM m V`
   (`sigmaATM_eval`) are computable for every computable verifier `V`, hence possess `CardEnumTotal n`
   for every `n ≥ 1`, cleanly separating finite-alternation PSPACE evaluations from undecidable
   cardinality barriers.
4. **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
   Self-reducible QBF truth (`qbfWord`, proved primitive recursive by `qbfWord_primrec`) coded on
   `ℕ` admits `CardEnumTotal n` for all `n ≥ 1`, contrasted directly alongside local self-reduction
   soundness (`passesQBFLocalTests_iff_correct`), uniform collapsing-oracle non-existence
   (`no_uniform_qbf_collapsing_solver`), and Kummer's non-uniformity theorem
   (`kummer92_no_uniform_from_prefix`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
   `kummer92_grand_cardinality_atlas` unifies Kummer's general all-`n` Cardinality Theorem, Owings'
   `n = 2` and all-`n` r.e./co-r.e. theorems, Beigel's Nonspeedup Theorem and razor-sharp
   `2^k - 1` vs. `2^k` dichotomy, Halting and Peano Arithmetic barriers, positive DFA / `sigmaATM` /
   QBF cardinality enumerability, and the core unconditional separations and four-barrier synthesis
   conjuncts of `PNP.GrandBarrierSynthesis`.
-/

namespace PNP.CardinalityTheoremKummer92Atlas

open Encodable
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic
open PNP.Kummer92CardEnumAndTreeCore
open PNP.Kummer92GeneralCardinalityTheoremCore
open PNP.Kummer92BoundedQueryAndSharpnessTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` Positive Cardinality Enumerability -/

/-- Coded binary-word membership decided by the compiled finite automaton
`PNP.FiniteAutomata.decideWord words`. -/
def dfaWordCode (words : List (List Bool)) (n : ℕ) : Bool :=
  optElim (decode (α := List Bool) n) false (fun w => PNP.FiniteAutomata.decideWord words w)

/-- `dfaWordCode words` is computable for every finite word list `words : List (List Bool)`. -/
theorem computable_dfaWordCode (words : List (List Bool)) : Computable (dfaWordCode words) := by
  have hmem : Computable (fun q : ℕ × List Bool => decide (q.2 ∈ words)) :=
    (computable_list_mem
      (Computable.snd : Computable (Prod.snd : ℕ × List Bool → List Bool))
      (Computable.const words)).of_eq fun _ => by apply Bool.eq_iff_iff.mpr; simp
  have hdec : Computable (fun q : ℕ × List Bool => PNP.FiniteAutomata.decideWord words q.2) :=
    hmem.of_eq fun q => by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, PNP.FiniteAutomata.decideWord_iff]
  exact (computable_optElim (Computable.decode (α := List Bool))
    (Computable.const false) hdec).of_eq fun _ => rfl

/-- **Bridge 1 (`PNP.FiniteAutomata`):** For every finite language `words : List (List Bool)` and
every `n ≥ 1`, the coded DFA language `dfaWordCode words` admits both a computable total
`n`-cardinality enumerator (`CardEnumTotal n`) and an r.e. `n`-cardinality enumerator
(`CardEnumRE n`). -/
theorem bridge1_finiteAutomata_cardEnum (words : List (List Bool)) {n : ℕ} (hn : 1 ≤ n) :
    Computable (dfaWordCode words) ∧
    CardEnumTotal n (dfaWordCode words) ∧
    CardEnumRE n (dfaWordCode words) := by
  have hC : Computable (dfaWordCode words) := computable_dfaWordCode words
  have hT : CardEnumTotal n (dfaWordCode words) :=
    (kummer92_cardinality_iff hn (dfaWordCode words)).mpr hC
  exact ⟨hC, hT, cardEnumTotal_imp_cardEnumRE hT⟩

/-- Executable `decide` witness for Bridge 1: `PNP.FiniteAutomata.decideWord` on two concrete
binary words evaluates with exact cardinality `2` across a 3-element test list. -/
theorem bridge1_decide_witness_dfa :
    let words : List (List Bool) := [[true, false], [false, true]]
    PNP.FiniteAutomata.decideWord words [true, false] = true ∧
    PNP.FiniteAutomata.decideWord words [false, true] = true ∧
    PNP.FiniteAutomata.decideWord words [true, true] = false := by
  decide

/-! ## Bridge 2: `PNP.ComputablePeanoProof` & Church Undecidability Barriers -/

open Classical in
/-- Coded Peano Arithmetic theoremhood predicate `peanoProvableBool : ℕ → Bool`: returns `true`
iff `φ` admits a `Foundation` `Bootstrapping.Proof Peano` derivation code `d : ℕ`. -/
noncomputable def peanoProvableBool (φ : ℕ) : Bool :=
  decide (∃ d : ℕ, Proof (V := Nat) Peano d φ)

/-- On any arithmetic sentence `σ`, `peanoProvableBool (encode σ) = true` iff `Peano ⊢ σ`. -/
theorem peanoProvableBool_encode_iff (σ : ArithmeticSentence) :
    peanoProvableBool (encode σ) = true ↔ Peano ⊢ σ := by
  classical
  simp only [peanoProvableBool, decide_eq_true_eq]
  rw [← Sentence.quote_eq_encode_nat]
  exact ⟨fun h => Provable.sound h, fun h => internalize_provability h⟩

/-- Coded Peano theoremhood `peanoProvableBool` is recursively enumerable (`REPred`), witnessed
directly by `PNP.ComputablePeanoProof.checkProofPeanoNat_primrec`. -/
theorem peanoProvableBool_re : REPred (fun φ => peanoProvableBool φ = true) := by
  have hcheck : Computable (fun q : ℕ × ℕ => PNP.ComputablePeanoProof.checkProofPeanoNat q.2 q.1) :=
    (PNP.ComputablePeanoProof.checkProofPeanoNat_primrec.to_comp.comp
      (Computable.snd : Computable (Prod.snd : ℕ × ℕ → ℕ))
      (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ))).of_eq fun _ => rfl
  refine (rePred_exists_computable hcheck).of_eq fun φ => ?_
  classical
  simp only [peanoProvableBool, decide_eq_true_eq,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff]

/-- Under `[Entailment.Consistent Peano]`, `peanoProvableBool` is NOT computable (via Church's
theorem `FFL.FirstOrder.Arithmetic.uncomputable_theory_of_consistent`). -/
theorem peanoProvableBool_not_computable [Entailment.Consistent Peano] :
    ¬Computable peanoProvableBool := by
  intro hComp
  have hpred : ComputablePred Peano.theory := by
    let _ : DecidablePred Peano.theory := Classical.decPred Peano.theory
    refine ⟨inferInstance,
      (hComp.comp (Computable.encode (α := ArithmeticSentence))).of_eq fun σ => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, peanoProvableBool_encode_iff]
    rfl
  exact uncomputable_theory_of_consistent (T := Peano) hpred

/-- **Bridge 2 (`PNP.ComputablePeanoProof` + Church Undecidability):** Assuming Peano Arithmetic is
consistent:
1. For every `n ≥ 1`, `peanoProvableBool` admits NO r.e. `n`-cardinality enumerator
   (`¬CardEnumRE n peanoProvableBool`) and NO total `n`-cardinality enumerator.
2. For every `k ≥ 1`, `peanoProvableBool` satisfies the razor-sharp `2 ^ k - 1` vs. `2 ^ k`
   Beigel bounded-query dichotomy: `k` adaptive queries to an oracle compute its
   `(2 ^ k - 1)`-cardinality function, while NO oracle `B` suffices for its `(2 ^ k)`-cardinality
   function. -/
theorem bridge2_peano_provability_barriers [Entailment.Consistent Peano] :
    (∀ n : ℕ, 1 ≤ n → ¬CardEnumRE n peanoProvableBool) ∧
    (∀ n : ℕ, 1 ≤ n → ¬CardEnumTotal n peanoProvableBool) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∃ B : ℕ → Bool, ComputableKQueryCard k (2 ^ k - 1) B peanoProvableBool) ∧
      (∀ B : ℕ → Bool, ¬ComputableKQueryCard k (2 ^ k) B peanoProvableBool)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn hCard
    exact peanoProvableBool_not_computable
      (kummer92_re_set_cardinality_theorem n hn peanoProvableBool peanoProvableBool_re hCard)
  · intro n hn hCard
    exact peanoProvableBool_not_computable (kummer92_cardinality_theorem hn hCard)
  · intro k hk
    exact kummer92_beigel_sharp_dichotomy k hk peanoProvableBool_not_computable

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` Bounded-Alternation `sigmaATM` Bridge -/

/-- Direct computable Boolean evaluator for the `k`-block quantified predicate
`PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex ys` over length-`m` Boolean blocks. -/
def evalQPred (m : ℕ) (V : List (List Bool) → Bool) :
    ℕ → Bool → List (List Bool) → Bool
  | 0, _, ys => V ys
  | k + 1, true, ys =>
    (allBitstrings m).any (fun z => evalQPred m V k false (ys ++ [z]))
  | k + 1, false, ys =>
    (allBitstrings m).all (fun z => evalQPred m V k true (ys ++ [z]))

/-- `evalQPred m V k ex ys = true` agrees identically with `PNP.CKSAPTimeEqPSPACETheorem.QPred`. -/
theorem evalQPred_iff_qpred (m : ℕ) (V : List (List Bool) → Bool) :
    ∀ (k : ℕ) (ex : Bool) (ys : List (List Bool)),
      evalQPred m V k ex ys = true ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex ys
  | 0, ex, ys => by
    simp [evalQPred, PNP.CKSAPTimeEqPSPACETheorem.QPred]
  | k + 1, true, ys => by
    simp only [evalQPred, List.any_eq_true, mem_allBitstrings,
      PNP.CKSAPTimeEqPSPACETheorem.QPred]
    exact exists_congr fun z => and_congr_right fun _ => evalQPred_iff_qpred m V k false (ys ++ [z])
  | k + 1, false, ys => by
    simp only [evalQPred, List.all_eq_true, mem_allBitstrings,
      PNP.CKSAPTimeEqPSPACETheorem.QPred]
    exact forall_congr' fun z => imp_congr_right fun _ => evalQPred_iff_qpred m V k true (ys ++ [z])

/-- `evalQPred m V k ex ys` equals the alternating Turing machine evaluation
`(sigmaATM m V).eval (k * (m + 1)) ⟨k, ex, ys, []⟩`. -/
theorem evalQPred_eq_sigmaATM_eval (m : ℕ) (V : List (List Bool) → Bool)
    (k : ℕ) (ex : Bool) (ys : List (List Bool)) :
    evalQPred m V k ex ys =
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).eval (k * (m + 1)) ⟨k, ex, ys, []⟩ := by
  apply Bool.eq_iff_iff.mpr
  rw [evalQPred_iff_qpred, PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval]

/-- For every fixed `m`, `k`, `ex`, and computable verifier `V`, `evalQPred m V k ex` is
computable. -/
theorem computable_evalQPred (m : ℕ) {V : List (List Bool) → Bool} (hV : Computable V) :
    ∀ (k : ℕ) (ex : Bool), Computable (evalQPred m V k ex)
  | 0, _ => hV
  | k + 1, true => by
    have ih := computable_evalQPred m hV k false
    have hstep : Computable (fun q : List (List Bool) × List Bool =>
        evalQPred m V k false (q.1 ++ [q.2])) :=
      (ih.comp (Computable.list_concat.comp
        (Computable.fst : Computable (Prod.fst : List (List Bool) × List Bool → List (List Bool)))
        (Computable.snd : Computable (Prod.snd : List (List Bool) × List Bool → List Bool)))).of_eq
        fun q => by simp
    exact (computable_list_any (Computable.const (allBitstrings m)) hstep).of_eq fun _ => rfl
  | k + 1, false => by
    have ih := computable_evalQPred m hV k true
    have hstep : Computable (fun q : List (List Bool) × List Bool =>
        evalQPred m V k true (q.1 ++ [q.2])) :=
      (ih.comp (Computable.list_concat.comp
        (Computable.fst : Computable (Prod.fst : List (List Bool) × List Bool → List (List Bool)))
        (Computable.snd : Computable (Prod.snd : List (List Bool) × List Bool → List Bool)))).of_eq
        fun q => by simp
    exact (computable_list_all (Computable.const (allBitstrings m)) hstep).of_eq fun _ => rfl

/-- Coded `sigmaATM` evaluation language on `ℕ` decoding `n` to an initial block prefix `ys`. -/
def sigmaATMCode (m k : ℕ) (V : List (List Bool) → Bool) (ex : Bool) (n : ℕ) : Bool :=
  optElim (decode (α := List (List Bool)) n) false
    (fun ys => (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).eval (k * (m + 1)) ⟨k, ex, ys, []⟩)

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** For every computable verifier `V`, block size
`m`, alternation depth `k`, leading quantifier `ex`, and cardinality arity `n ≥ 1`, the coded
`sigmaATM` acceptance language `sigmaATMCode m k V ex` is computable and admits `CardEnumTotal n`
(and `CardEnumRE n`), cleanly matching `QPred m V k ex`. -/
theorem bridge3_cks_sigmaATM_cardEnum (m k : ℕ) {V : List (List Bool) → Bool}
    (hV : Computable V) (ex : Bool) {n : ℕ} (hn : 1 ≤ n) :
    Computable (sigmaATMCode m k V ex) ∧
    CardEnumTotal n (sigmaATMCode m k V ex) ∧
    (∀ ys : List (List Bool),
      sigmaATMCode m k V ex (encode ys) = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex ys) := by
  have heval : Computable (fun q : ℕ × List (List Bool) =>
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).eval (k * (m + 1)) ⟨k, ex, q.2, []⟩) :=
    ((computable_evalQPred m hV k ex).comp
      (Computable.snd : Computable (Prod.snd : ℕ × List (List Bool) → List (List Bool)))).of_eq
      fun q => evalQPred_eq_sigmaATM_eval m V k ex q.2
  have hC : Computable (sigmaATMCode m k V ex) :=
    (computable_optElim (Computable.decode (α := List (List Bool)))
      (Computable.const false) heval).of_eq fun _ => rfl
  have hT : CardEnumTotal n (sigmaATMCode m k V ex) :=
    (kummer92_cardinality_iff hn (sigmaATMCode m k V ex)).mpr hC
  refine ⟨hC, hT, fun ys => ?_⟩
  simp only [sigmaATMCode, encodek, optElim, PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval]

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` QBF & Non-Uniformity Bridge -/

/-- Coded QBF truth language on `ℕ` using `PNP.SelfReduciblePSPACE.qbfWord`. -/
def qbfWordCode (n : ℕ) : Bool :=
  optElim (decode (α := List Bool) n) false PNP.SelfReduciblePSPACE.qbfWord

/-- `qbfWordCode` is computable (directly from `PNP.SelfReduciblePSPACE.qbfWord_primrec`). -/
theorem computable_qbfWordCode : Computable qbfWordCode :=
  (computable_optElim (Computable.decode (α := List Bool)) (Computable.const false)
    (PNP.SelfReduciblePSPACE.qbfWord_primrec.to_comp.comp
      (Computable.snd : Computable (Prod.snd : ℕ × List Bool → List Bool)))).of_eq fun _ => rfl

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Unites:
1. Positive `n`-cardinality enumerability of coded QBF truth (`CardEnumTotal n qbfWordCode`) for
   every `n ≥ 1`,
2. Exact local self-reduction characterization (`passesQBFLocalTests_iff_correct`),
3. Uniform collapsing-oracle non-existence (`no_uniform_qbf_collapsing_solver`), and
4. Kummer's non-uniformity barrier (`kummer92_no_uniform_from_prefix`) for every `n ≥ 2`. -/
theorem bridge4_selfReduciblePSPACE_and_nonuniformity :
    (∀ n : ℕ, 1 ≤ n → CardEnumTotal n qbfWordCode) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ n : ℕ, 2 ≤ n →
      ¬ ∃ Φ : (List ℕ → ℕ) → List Bool → (ℕ → Bool),
        ∀ (A : ℕ → Bool) (excl : List ℕ → ℕ) (M : ℕ),
          Computable excl →
          (∀ xs : List ℕ, xs.length = n → xs.Nodup → excl xs ≤ n ∧ excl xs ≠ cardA A xs) →
          Φ excl (bitPrefix A M) = A) :=
  ⟨fun _ hn => (kummer92_cardinality_iff hn qbfWordCode).mpr computable_qbfWordCode,
   fun run => PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct run,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   fun n hn => kummer92_no_uniform_from_prefix n hn⟩

/-! ## Bridge 5: Grand Kummer (1992) Cardinality & Barrier Synthesis Atlas -/

/-- **Grand Kummer (1992) Cardinality, Nonspeedup & Barrier Synthesis Atlas:**
Unites all core Kummer (1992) and Beigel Nonspeedup theorems, sharpness boundaries, Halting and
Peano Arithmetic undecidability barriers, positive DFA / `sigmaATM` / QBF bridges, and the core
unconditional separations and four-barrier synthesis theorems from `PNP.GrandBarrierSynthesis`. -/
theorem kummer92_grand_cardinality_atlas [Entailment.Consistent Peano] :
    -- (1) Kummer (1992) general all-`n` total Cardinality Theorem (`CardEnumTotal n A ↔ Computable A`):
    (∀ n : ℕ, 1 ≤ n → ∀ A : ℕ → Bool, CardEnumTotal n A ↔ Computable A) ∧
    -- (2) Owings (1989) `n = 2` full r.e. theorem and all-`n` r.e./co-r.e. Cardinality Theorem:
    ((∀ A : ℕ → Bool, CardEnumRE 2 A → Computable A) ∧
     (∀ n : ℕ, 1 ≤ n → ∀ A : ℕ → Bool,
       REPred (fun x => A x = true) → CardEnumRE n A → Computable A) ∧
     (∀ n : ℕ, 1 ≤ n → ∀ A : ℕ → Bool,
       REPred (fun x => A x = false) → CardEnumRE n A → Computable A)) ∧
    -- (3) Beigel's Nonspeedup Theorem (all `k ≥ 1`, all oracles `B`) + sharp `2^k - 1` vs `2^k`:
    ((∀ k : ℕ, 1 ≤ k → ∀ B A : ℕ → Bool,
       ComputableKQueryCard k (2 ^ k) B A → Computable A) ∧
     (∀ k : ℕ, 1 ≤ k → ∀ A : ℕ → Bool, ¬Computable A →
       (∃ B : ℕ → Bool, ComputableKQueryCard k (2 ^ k - 1) B A) ∧
       (∀ B : ℕ → Bool, ¬ComputableKQueryCard k (2 ^ k) B A))) ∧
    -- (4) Halting Problem & Peano Arithmetic all-`n` r.e. & all-`k` all-oracle barriers:
    ((∀ n : ℕ, 1 ≤ n → ¬CardEnumRE n haltBool) ∧
     (∀ k : ℕ, 1 ≤ k → ∀ B : ℕ → Bool, ¬ComputableKQueryCard k (2 ^ k) B haltBool) ∧
     (∀ n : ℕ, 1 ≤ n → ¬CardEnumRE n peanoProvableBool) ∧
     (∀ k : ℕ, 1 ≤ k → ∀ B : ℕ → Bool, ¬ComputableKQueryCard k (2 ^ k) B peanoProvableBool)) ∧
    -- (5) Positive bridges (DFA, `sigmaATM` bounded alternation, self-reducible QBF):
    ((∀ words : List (List Bool), ∀ n : ℕ, 1 ≤ n → CardEnumTotal n (dfaWordCode words)) ∧
     (∀ m k : ℕ, ∀ V : List (List Bool) → Bool, Computable V → ∀ ex : Bool, ∀ n : ℕ, 1 ≤ n →
       CardEnumTotal n (sigmaATMCode m k V ex)) ∧
     (∀ n : ℕ, 1 ≤ n → CardEnumTotal n qbfWordCode)) ∧
    -- (6) `GrandBarrierSynthesis` constructive separations & four-barrier synthesis anchors:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
       PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
       PNP.NaturalProofsBarrier.PRFSecure F invDenom →
       ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
         ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ (p : BinaryMachine.Program) (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
       20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
         (SATCertificate.compileTableauFormula p x m T)).card ∧
       200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length)) := by
  have hpeano := bridge2_peano_provability_barriers
  have hconst := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbarr := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨fun n hn A => kummer92_cardinality_iff hn A,
    ⟨fun _ h => owings89_cardEnumRE_two_computable h,
     fun n hn A hre hcard => kummer92_re_set_cardinality_theorem n hn A hre hcard,
     fun _ hn _ hcore hcard => kummer92_core_set_cardinality_theorem hn hcore hcard⟩,
    ⟨fun _ hk _ _ hQ => kummer92_beigel_nonspeedup_theorem hk hQ,
     fun k hk _ hNC => kummer92_beigel_sharp_dichotomy k hk hNC⟩,
    ⟨fun n hn => halting_not_cardEnumRE n hn,
     fun k _ B => halting_not_k_query_card k (2 ^ k) (le_refl _) B,
     hpeano.1,
     fun k hk B => (hpeano.2.2 k hk).2 B⟩,
    ⟨fun words _ hn => (bridge1_finiteAutomata_cardEnum words hn).2.1,
     fun m k _ hV ex _ hn => (bridge3_cks_sigmaATM_cardEnum m k hV ex hn).2.1,
     bridge4_selfReduciblePSPACE_and_nonuniformity.1⟩,
    ⟨hconst.1, hconst.2.1, hbarr.2.1.1, hbarr.2.2.1.1⟩⟩

end PNP.CardinalityTheoremKummer92Atlas
