/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ProofSystemsWithAdviceCore
import PNP.ConstructiveKarpLipton
import PNP.KPTStudentTeacherCore
import PNP.BoundedArithmeticCollapseTheorem

/-!
# Cook–Krajíček `KPT` Student–Teacher Witnessing to Proof Systems with Advice

This module formalizes the core witnessing-to-advice collapse engine of Stephen Cook & Jan
Krajíček, *"Consequences of the Provability of `NP ⊆ P/poly`"*, *The Journal of Symbolic Logic*
**72**(4):1353–1371 (2007), `doi:10.2178/jsl/1203350791`:

1. **Section 1 — The `SAT` Witness-Circuit Problem & `KPT` / Oracle Witnessing Interfaces:**
   - Defines `evalFormulaOk`, proves `satWord_iff_exists_evalFormulaOk` (with exact linear witness
     length `|w| ≤ |φ|`), and formalizes witness-circuit refutation (`RefutesWitness`) and
     slice-level soundness (`SoundWitnessCircuit`).
   - Connects `ConstructiveKarpLipton.InPPoly satWord` directly to polynomial-size witness packets
     via `ConstructiveKarpLipton.circuitSelfReduce` (`inPPoly_satWord_implies_exists_witness_packet`).
   - Defines `KPTCircuitProtocol q` (`q(n)`-round polynomial-time Student–Teacher witnessing for
     `SAT` witness-circuits) and `OracleCircuitFinder O q` (adaptive `O`-oracle circuit-finder
     making `≤ q(n)` queries).
2. **Section 2 — Cook–Krajíček Maximality Engine:**
   - Formalizes valid refutation histories (`ValidRefutHistory`), their polynomial-time packed-word
     checker (`checkValidRefutHist`, `core_checkValidRefutHist`), and the reachability predicate
     `ReachableRound P n t`.
   - Proves downward monotonicity (`reachableRound_mono`), impossibility at the round budget
     (`not_reachableRound_at_bound`), existence of the unique maximum reachable round
     `i* < P.roundCount n` (`exists_maxReachableRound`), and the **Cook–Krajíček Maximality
     Soundness Theorem** (`maxReachableRound_sound`): every valid refutation history of length
     `i*` forces the Student's next circuit to be 100% sound on `{0,1}^n`.
3. **Section 3 — `KPT` Round Bounds to Advice Proof Systems (`PV`, `S¹_2`, `poly`-Round):**
   - Implements an LSB-first binary codec (`natToBinBits`, `binBitsToNat`) with exact bit-length
     `≤ Nat.clog 2 k` for values `< k`, and compiles bounded binary-to-unary decoding into
     `CorePolyTimeFn` (`core_binBitsToUnaryCapped`).
   - Proves the master advice collapse (`polyRound_kpt_implies_coSatWord_inNPWithAdvice`): any
     polynomial-round `KPTCircuitProtocol` with round bound `≤ q n` yields
     `InNPWithAdvice (fun n => Nat.clog 2 (q n)) coSatWord` and a polynomially bounded
     `AdviceProofSystem (fun n => Nat.clog 2 (q n))`.
   - Specializes to:
     - **`k`-round `PV` witnessing (`pv_kpt_implies_const_advice_collapse`):** `⌈log₂ k⌉` bits of
       advice, `coNP ⊆ NP / O(1)`, and a polynomially bounded `O(1)`-advice proof system (with
       `k = 1` collapsing directly to `NP = coNP` and `CookReckhowVerifier`),
     - **`O(log n)`-round witnessing (`logRound_kpt_implies_log_advice_collapse`):** `O(log log n)`
       bits (`≤ O(log n)`), `coNP ⊆ NP / O(log n)`, and a polynomially bounded `O(log n)`-advice
       proof system,
     - **`poly(n)`-round witnessing (`polyRound_kpt_implies_log_advice_collapse`):** `O(log n)`
       bits, `coNP ⊆ NP / O(log n)`, and a polynomially bounded `O(log n)`-advice proof system.
4. **Section 4 — Direct Syntactic Bridges from `PV1KPTProof`, `S12KPTProof`, and `S22Proof`:**
   - Connects `KPTStudentTeacherCore.kpt_pv1_extracts_bm_student`,
     `BoundedArithmeticCollapseKPT.s12_kpt_student_witnessing`, and
     `BoundedArithmeticCollapseWitnessing.s22_sigma2b_witnessing_fpNP` to the `SAT` witness-circuit
     problem, cleanly separating unconditional KPT/advice theorems from syntactic encoding
     hypotheses.

## Scope Notes

- Sections 1–3 establish completely unconditional theorems over clocked `BinaryMachine`
  polynomial-time protocols (`KPTCircuitProtocol` and `OracleCircuitFinder`).
- Section 4 connects literal syntactic derivations in `PV1KPTProof`, `S12KPTProof`, and `S22Proof`
  via explicit semantic representation predicates (`RepresentsSatRefutation`) linking the
  natural-number arithmetic formula to `RefutesWitness`; compiling a general `OraclePV1Func 1`
  (`FPNPFunc`) from `S22Proof` into a flat `OracleCircuitFinder` loop is kept as an explicit
  interface rather than silently assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CookKrajicekKPTAdvice

open PNP.SATCertificate hiding Word
open PNP.FiniteSearch
open PNP.OptimalProofSystems
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge
open PNP.YapThirdLevelCollapseCore
open PNP.SecondOrderBoundedArith
open PNP.SecondOrderPHHierarchy
open PNP.ProofSystemsWithAdvice
open PNP.ConstructiveKarpLipton hiding Word
open PNP.KPTStudentTeacherAndT12PLS
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BoundedArithmeticCollapseKPT

/-- Binary word type (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: The `SAT` Witness-Circuit Problem & `KPT` / Oracle Witnessing Interfaces -/

/-- Boolean formula satisfaction checker on raw binary words `(φ, w)`: returns `true` iff
`evalFormulaWord φ w = [true]`. -/
def evalFormulaOk (φ w : Word) : Bool :=
  evalFormulaWord φ w == [true]

/-- `evalFormulaOk` is computable in `CorePolyTimeFn` on any pair of `CorePolyTimeFn` inputs. -/
theorem core_evalFormulaOk {φFn wFn : Word → Word}
    (hφ : CorePolyTimeFn φFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => [evalFormulaOk (φFn u) (wFn u)]) :=
  core_eq (core_evalFormulaWord hφ hw) (core_const [true])

/-- Exact linear-witness characterization of `SATCertificate.satWord`: `satWord φ = true` iff
some assignment word `w` of length `≤ |φ|` satisfies `evalFormulaOk φ w = true`. -/
theorem satWord_iff_exists_evalFormulaOk (φ : Word) :
    satWord φ = true ↔ ∃ w : Word, w.length ≤ φ.length ∧ evalFormulaOk φ w = true := by
  constructor
  · intro hsat
    rcases hdec : decodeFormula φ with _ | ⟨n, f⟩
    · rw [satWord_malformed hdec] at hsat; cases hsat
    · have hφ := SATCertificate.decodeFormula_sound hdec
      have hsat' : satWord (encodeFormula f) = true := by rwa [← hφ]
      obtain ⟨α, hα⟩ := (SATCertificate.satWord_encodeFormula_iff f).mp hsat'
      let w : Word := (List.range n).map fun j => if hj : j < n then α ⟨j, hj⟩ else false
      have hw_len : w.length ≤ φ.length := by
        have hle : n + 1 ≤ φ.length := by
          rw [hφ, encodeFormula, List.length_append, unary_length]; omega
        simp only [w, List.length_map, List.length_range]; omega
      refine ⟨w, hw_len, ?_⟩
      simp only [evalFormulaOk, beq_iff_eq, hφ]
      have hα' : ∀ i : Fin n, w.getD i.val false = α i := fun ⟨i, hi⟩ => by
        simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          (by simp [hi] : i < ((List.range n).map _).length), Option.getD_some,
          List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
      rw [evalFormulaWord_encodeFormula f w α hα', hα]
  · rintro ⟨w, _, hok⟩
    simp only [evalFormulaOk, beq_iff_eq] at hok
    cases hs : satWord φ with
    | true => rfl
    | false =>
        rw [evalFormulaWord_of_satWord_false hs w] at hok
        cases hok

/-- Counterexample refutation predicate for a candidate `SAT` witness-circuit `W` at input length
`n` under evaluator `evalWit`: `(x, w)` refutes `W` iff `|x| = n`, `|w| ≤ n`, `evalFormulaOk x w`
holds, and `evalWit (pairWord W x)` fails to satisfy `x`. -/
def RefutesWitness (evalWit : Word → Word) (n : Nat) (W x w : Word) : Bool :=
  decide (x.length = n) && decide (w.length ≤ n) &&
    evalFormulaOk x w && !evalFormulaOk x (evalWit (pairWord W x))

/-- `RefutesWitness` is computable in `CorePolyTimeFn` when `evalWit ∈ CorePolyTimeFn`. -/
theorem core_refutesWitness {evalWit : Word → Word} (hev : CorePolyTimeFn evalWit)
    {nFn WFn xFn wFn : Word → Word}
    (hn : CorePolyTimeFn nFn) (hW : CorePolyTimeFn WFn)
    (hx : CorePolyTimeFn xFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u =>
      [RefutesWitness evalWit (nFn u).length (WFn u) (xFn u) (wFn u)]) := by
  have hxEq := core_lenEq hx hn
  have hwLe := core_lenLe hw hn
  have hokW := core_evalFormulaOk hx hw
  have hokC := core_evalFormulaOk hx (core_comp hev (core_pair hW hx))
  exact (core_andBool (core_andBool (core_andBool hxEq hwLe) hokW) (core_notBool hokC)).of_eq
    fun _ => rfl

/-- Slice-level soundness of a candidate `SAT` witness-circuit `W` at input length `n`:
no pair `(x, w)` refutes `W`. -/
def SoundWitnessCircuit (evalWit : Word → Word) (n : Nat) (W : Word) : Prop :=
  ∀ x w : Word, RefutesWitness evalWit n W x w = false

/-- A sound witness-circuit `W` at length `n` decides `satWord` on every `φ` of length `n`. -/
theorem soundWitnessCircuit_decides_sat {evalWit : Word → Word} {n : Nat} {W : Word}
    (hS : SoundWitnessCircuit evalWit n W) {φ : Word} (hφ : φ.length = n) :
    satWord φ = true ↔ evalFormulaOk φ (evalWit (pairWord W φ)) = true := by
  constructor
  · intro hsat
    obtain ⟨w, hwlen, hok⟩ := (satWord_iff_exists_evalFormulaOk φ).mp hsat
    have href := hS φ w
    simp only [RefutesWitness, hφ, decide_true, Bool.true_and,
      show w.length ≤ n by omega, hok, Bool.not_eq_false'] at href
    exact href
  · intro hok
    cases hs : satWord φ with
    | true => rfl
    | false =>
        simp only [evalFormulaOk, beq_iff_eq] at hok
        rw [evalFormulaWord_of_satWord_false hs _] at hok
        cases hok

/-- Dual consequence: a sound witness-circuit `W` at length `n` decides `coSatWord` on every `φ`
of length `n` via `evalFormulaOk φ (evalWit (pairWord W φ)) = false`. -/
theorem soundWitnessCircuit_decides_coSat {evalWit : Word → Word} {n : Nat} {W : Word}
    (hS : SoundWitnessCircuit evalWit n W) {φ : Word} (hφ : φ.length = n) :
    coSatWord φ = true ↔ evalFormulaOk φ (evalWit (pairWord W φ)) = false := by
  rw [coSatWord_eq_true_iff]
  have hiff := soundWitnessCircuit_decides_sat hS hφ
  cases h1 : satWord φ <;> cases h2 : evalFormulaOk φ (evalWit (pairWord W φ)) <;> simp_all

/-- Unconditional soundness direction: if `satWord φ = false` (`coSatWord φ = true`), then *any*
candidate circuit `W` (even adversarial!) fails to satisfy `φ`. -/
theorem evalFormulaOk_false_of_coSat {evalWit : Word → Word} {φ : Word}
    (hco : coSatWord φ = true) (W : Word) :
    evalFormulaOk φ (evalWit (pairWord W φ)) = false := by
  have hs : satWord φ = false := (coSatWord_eq_true_iff φ).mp hco
  simp only [evalFormulaOk, evalFormulaWord_of_satWord_false hs]; rfl

/-- Downward self-reduction evaluator on `ConstructiveKarpLipton.encodeCircuitPacket` words:
decodes a formula `φ` and runs `circuitSelfReduce (packetCircuits pkt)` to produce a candidate
satisfying assignment. -/
def selfReducePacketEval (p : Word) : Word :=
  let pkt := fstWord p
  let φ := sndWord p
  match decodeFormula φ with
  | none => []
  | some ⟨_, f⟩ => circuitSelfReduce (packetCircuits pkt) f

/-- **Bridge from `ConstructiveKarpLipton.InPPoly satWord`:** If `satWord ∈ P/poly`, then for
every input length `n` there exists a polynomial-size witness packet `pkt` that is a
`SoundWitnessCircuit selfReducePacketEval n pkt`. -/
theorem inPPoly_satWord_implies_exists_witness_packet (hPPoly : InPPoly satWord) :
    ∃ c k : Nat, ∀ n : Nat, ∃ pkt : Word,
      pkt.length ≤ c * (n + 1) ^ k ∧ SoundWitnessCircuit selfReducePacketEval n pkt := by
  rcases hPPoly with ⟨c, k, hSat⟩
  refine ⟨2 * c + 3, k + 1, fun n => ?_⟩
  obtain ⟨Cs, hlen, hCs⟩ := finite_choice_list (n + 1) fun m hm => hSat m
  have hwf : ∀ C ∈ Cs, C.WellFormed := fun C hC => by
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hC
    exact (hCs m hm).2.1
  let pkt := encodeCircuitPacket Cs
  have hpkt_len : pkt.length ≤ (2 * c + 3) * (n + 1) ^ (k + 1) :=
    encodeCircuitPacket_length_le hlen (fun m hm => (hCs m hm).1)
  refine ⟨pkt, hpkt_len, fun x w => ?_⟩
  apply Bool.eq_false_iff.mpr
  intro href
  simp only [RefutesWitness, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at href
  rcases href with ⟨⟨⟨hxlen, _⟩, hok⟩, hfail⟩
  have hsat : satWord x = true := (satWord_iff_exists_evalFormulaOk x).mpr ⟨w, by omega, hok⟩
  rcases hdec : decodeFormula x with _ | ⟨nv, f⟩
  · rw [satWord_malformed hdec] at hsat; cases hsat
  · have hxenc := SATCertificate.decodeFormula_sound hdec
    have hsatf : FiniteSearch.sat f = true := by
      have := hsat; rw [hxenc, SATCertificate.satWord_encodeFormula] at this; exact this
    have hself := circuitSelfReduce_complete Cs f (fun l hl => by
      have hlt : l < Cs.length := by rw [hlen]; rw [← hxenc] at hl; omega
      exact ⟨Cs[l], List.getElem?_eq_getElem hlt, (hCs l hlt).2⟩) hsatf
    have hev : selfReducePacketEval (pairWord pkt x) = circuitSelfReduce Cs f := by
      simp only [selfReducePacketEval, fstWord_pairWord, sndWord_pairWord, hdec,
        pkt, packetCircuits_encodeCircuitPacket hwf]
    rw [hev, hxenc] at hfail
    have hα : ∀ i : Fin nv, (circuitSelfReduce Cs f).getD i.val false =
        OracleCircuit.lookup (circuitSelfReduce Cs f) i := fun _ => rfl
    have hevW : evalFormulaOk (encodeFormula f) (circuitSelfReduce Cs f) = true := by
      simp only [evalFormulaOk, beq_iff_eq]
      rw [evalFormulaWord_encodeFormula f (circuitSelfReduce Cs f)
        (fun i => OracleCircuit.lookup (circuitSelfReduce Cs f) i) hα, hself]
    rw [hevW] at hfail; cases hfail

/-- Pack a list of `(x, w)` counterexample pairs into a single right-nested `pairWord` word. -/
def packRefutPairs (ps : List (Word × Word)) : Word :=
  packWordList (ps.map fun p => pairWord p.1 p.2)

/-- Bit-length upper bound on `packRefutPairs ps` when every pair satisfies `|x| = n` and
`|w| ≤ n`. -/
theorem packRefutPairs_length_le (n : Nat) (ps : List (Word × Word))
    (h : ∀ p ∈ ps, p.1.length = n ∧ p.2.length ≤ n) :
    (packRefutPairs ps).length ≤ ps.length * (6 * n + 3) := by
  have hbd : ∀ u ∈ ps.map (fun p => pairWord p.1 p.2), u.length ≤ 3 * n + 1 := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
    have hp' := h p hp
    simp only [pairWord_length]; omega
  have h1 := packWordList_length_le (3 * n + 1) (ps.map fun p => pairWord p.1 p.2) hbd
  simp only [List.length_map] at h1
  have h2 : 2 * (3 * n + 1) + 1 = 6 * n + 3 := by omega
  simpa only [packRefutPairs, h2] using h1

/-- Take the first `t` packed entries of a `packWordList` word. -/
def takePackedPrefix : Nat → Word → Word
  | 0, _ => []
  | t + 1, w => pairWord (fstWord w) (takePackedPrefix t (sndWord w))

/-- `takePackedPrefix t (packWordList ws)` equals `packWordList (ws.take t)` whenever
`t ≤ ws.length`. -/
theorem takePackedPrefix_packWordList : ∀ (ws : List Word) (t : Nat), t ≤ ws.length →
    takePackedPrefix t (packWordList ws) = packWordList (ws.take t)
  | _, 0, _ => rfl
  | [], t + 1, ht => by simp at ht
  | w :: ws, t + 1, ht => by
      simp only [takePackedPrefix, packWordList, fstWord_pairWord, sndWord_pairWord,
        List.take_succ_cons]
      congr 1
      exact takePackedPrefix_packWordList ws t (by simp at ht; omega)

/-- `takePackedPrefix t (packRefutPairs ps)` equals `packRefutPairs (ps.take t)` for `t ≤ ps.length`. -/
theorem takePackedPrefix_packRefutPairs (ps : List (Word × Word)) (t : Nat) (ht : t ≤ ps.length) :
    takePackedPrefix t (packRefutPairs ps) = packRefutPairs (ps.take t) := by
  unfold packRefutPairs
  rw [takePackedPrefix_packWordList _ t (by simp [ht]), List.map_take]

/-- A `q(n)`-round polynomial-time KPT Student–Teacher witnessing protocol for `SAT` witness-circuits
(modelling `PV` when `q(n) = k`, `S¹_2` when `q(n) = O(log n)` or `poly(n)`):
- `evalWit`: uniform `InBM_FP` evaluator taking `pairWord W φ` to a candidate assignment for `φ`,
- `rounds`: uniform `InBM_FP` unary round budget `1 ≤ |(rounds 1^n)| ≤ q n`,
- `student`: uniform `InBM_FP` Student taking `pairWord 1^n hist` to a candidate circuit `W`,
- `kpt_wins`: no sequence of `|(rounds 1^n)|` consecutive counterexample pairs `(x_j, w_j)` can
  refute every circuit `student(1^n, h_{<j})` produced along the play. -/
structure KPTCircuitProtocol (q : Nat → Nat) where
  -- Uniform polynomial-time witness-circuit evaluator `pairWord W φ ↦ assignment`.
  evalWit : Word → Word
  -- Polynomial-time computability of `evalWit`.
  evalWit_fp : InBM_FP evalWit
  -- Uniform polynomial-time unary round budget `1^n ↦ 1^{r(n)}`.
  rounds : Word → Word
  -- Polynomial-time computability of `rounds`.
  rounds_fp : InBM_FP rounds
  -- Every input length has at least one round.
  rounds_pos : ∀ n : Nat, 1 ≤ (rounds (List.replicate n true)).length
  -- Round count obeys the upper bound `q n`.
  rounds_le : ∀ n : Nat, (rounds (List.replicate n true)).length ≤ q n
  -- Uniform polynomial-time Student `pairWord 1^n hist ↦ W`.
  student : Word → Word
  -- Polynomial-time computability of `student`.
  student_fp : InBM_FP student
  -- KPT winning guarantee: no sequence of `|(rounds 1^n)|` counterexamples refutes every round.
  kpt_wins : ∀ (n : Nat) (ps : List (Word × Word)),
    ps.length = (rounds (List.replicate n true)).length →
    ∃ (j : Nat) (hj : j < ps.length),
      RefutesWitness evalWit n
        (student (pairWord (List.replicate n true) (packRefutPairs (ps.take j))))
        ps[j].1 ps[j].2 = false

/-- Round count `r(n) = |(P.rounds 1^n)|` of a `KPTCircuitProtocol`. -/
def KPTCircuitProtocol.roundCount {q : Nat → Nat} (P : KPTCircuitProtocol q) (n : Nat) : Nat :=
  (P.rounds (List.replicate n true)).length

/-- Relaxing the round bound `q₁ ≤ q₂` preserves `KPTCircuitProtocol`. -/
def KPTCircuitProtocol.weaken {q₁ q₂ : Nat → Nat} (hq : ∀ n, q₁ n ≤ q₂ n)
    (P : KPTCircuitProtocol q₁) : KPTCircuitProtocol q₂ where
  evalWit := P.evalWit
  evalWit_fp := P.evalWit_fp
  rounds := P.rounds
  rounds_fp := P.rounds_fp
  rounds_pos := P.rounds_pos
  rounds_le := fun n => Nat.le_trans (P.rounds_le n) (hq n)
  student := P.student
  student_fp := P.student_fp
  kpt_wins := P.kpt_wins

/-- An adaptive `O`-oracle polynomial-time `SAT` witness-circuit finder making `≤ q(n)` queries
(modelling `S¹_2` `FP^{NP[log n]}` witnessing and `S²_2` `FP^{NP}` witnessing). -/
structure OracleCircuitFinder (O : Word → Bool) (q : Nat → Nat) where
  -- Oracle `O` belongs to `NP` (`InBM_SigmaP 1`).
  oracle_np : InBM_SigmaP 1 O
  -- Uniform polynomial-time witness-circuit evaluator `pairWord W φ ↦ assignment`.
  evalWit : Word → Word
  -- Polynomial-time computability of `evalWit`.
  evalWit_fp : InBM_FP evalWit
  -- Uniform polynomial-time unary query-count budget `1^n ↦ 1^{t(n)}`.
  budget : Word → Word
  -- Polynomial-time computability of `budget`.
  budget_fp : InBM_FP budget
  -- Query count obeys `q n`.
  budget_le : ∀ n : Nat, (budget (List.replicate n true)).length ≤ q n
  -- Adaptive query generator `pairWord 1^n hist ↦ query`.
  nextQuery : Word → Word
  -- Polynomial-time computability of `nextQuery`.
  nextQuery_fp : InBM_FP nextQuery
  -- Circuit assembler `pairWord 1^n finalHist ↦ W`.
  buildCircuit : Word → Word
  -- Polynomial-time computability of `buildCircuit`.
  buildCircuit_fp : InBM_FP buildCircuit
  -- Witnessing soundness: the assembled circuit `W_n` is sound on every formula of length `n`.
  sound : ∀ n : Nat,
    let u := List.replicate n true
    let hist := runAdaptiveOracle nextQuery O u (budget u).length
    SoundWitnessCircuit evalWit n (buildCircuit (pairWord u hist))

/-! ## Section 2: Cook–Krajíček Maximality Engine -/

/-- A list `ps` of `(x, w)` pairs is a valid refutation history of `P` at length `n` iff every
entry `ps[j]` genuinely refutes the Student's `j`-th candidate circuit `P.student(1^n, ps_{<j})`. -/
def ValidRefutHistory {q : Nat → Nat} (P : KPTCircuitProtocol q) (n : Nat)
    (ps : List (Word × Word)) : Prop :=
  ∀ (j : Nat) (hj : j < ps.length),
    RefutesWitness P.evalWit n
      (P.student (pairWord (List.replicate n true) (packRefutPairs (ps.take j))))
      ps[j].1 ps[j].2 = true

/-- Reachability of round `t` for `P` at input length `n`: there exists a valid refutation
history of length `t`. -/
def ReachableRound {q : Nat → Nat} (P : KPTCircuitProtocol q) (n t : Nat) : Prop :=
  ∃ ps : List (Word × Word), ps.length = t ∧ ValidRefutHistory P n ps

/-- Round `0` is always reachable via the empty history `[]`. -/
theorem reachableRound_zero {q : Nat → Nat} (P : KPTCircuitProtocol q) (n : Nat) :
    ReachableRound P n 0 :=
  ⟨[], rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- Reachability is downward closed: any prefix of a valid refutation history is valid. -/
theorem reachableRound_mono {q : Nat → Nat} (P : KPTCircuitProtocol q) {n t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : ReachableRound P n t₂) : ReachableRound P n t₁ := by
  rcases h with ⟨ps, hlen, hval⟩
  refine ⟨ps.take t₁, by rw [List.length_take]; omega, fun j hj => ?_⟩
  have hlt1 : j < t₁ := by rw [List.length_take] at hj; omega
  have hlt2 : j < ps.length := by omega
  have htake : (ps.take t₁).take j = ps.take j := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt1)]
  rw [htake, List.getElem_take]
  exact hval j hlt2

/-- No valid refutation history can reach the round budget `P.roundCount n`. -/
theorem not_reachableRound_at_bound {q : Nat → Nat} (P : KPTCircuitProtocol q) (n : Nat) :
    ¬ ReachableRound P n (P.roundCount n) := by
  rintro ⟨ps, hlen, hval⟩
  obtain ⟨j, hj, hfalse⟩ := P.kpt_wins n ps hlen
  have htrue := hval j hj
  rw [hfalse] at htrue; cases htrue

/-- Existence of the unique maximum reachable round `i* < P.roundCount n`:
`ReachableRound P n i* ∧ ¬ ReachableRound P n (i* + 1)`. -/
theorem exists_maxReachableRound {q : Nat → Nat} (P : KPTCircuitProtocol q) (n : Nat) :
    ∃ iStar : Nat, iStar < P.roundCount n ∧
      ReachableRound P n iStar ∧ ¬ ReachableRound P n (iStar + 1) := by
  have haux : ∀ m : Nat, ¬ ReachableRound P n m → 1 ≤ m →
      ∃ iStar < m, ReachableRound P n iStar ∧ ¬ ReachableRound P n (iStar + 1) := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
        intro hnot _
        by_cases hm : ReachableRound P n m
        · exact ⟨m, Nat.lt_succ_self m, hm, hnot⟩
        · cases m with
          | zero => exact absurd (reachableRound_zero P n) hm
          | succ m' =>
              obtain ⟨iStar, hlt, hr, hnr⟩ := ih hm (Nat.succ_pos _)
              exact ⟨iStar, Nat.lt_succ_of_lt hlt, hr, hnr⟩
  exact haux (P.roundCount n) (not_reachableRound_at_bound P n) (P.rounds_pos n)

/-- Uniqueness of the maximum reachable round `i*`: if both `i₁` and `i₂` satisfy
`ReachableRound ∧ ¬ ReachableRound (· + 1)`, then `i₁ = i₂`. -/
theorem maxReachableRound_unique {q : Nat → Nat} (P : KPTCircuitProtocol q) {n i₁ i₂ : Nat}
    (h₁ : ReachableRound P n i₁ ∧ ¬ ReachableRound P n (i₁ + 1))
    (h₂ : ReachableRound P n i₂ ∧ ¬ ReachableRound P n (i₂ + 1)) :
    i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
  · exact absurd (reachableRound_mono P (Nat.succ_le_of_lt hlt) h₂.1) h₁.2
  · exact heq
  · exact absurd (reachableRound_mono P (Nat.succ_le_of_lt hgt) h₁.1) h₂.2

/-- **Cook–Krajíček Maximality Soundness Theorem (2007, Thm. 3.1):**
If `i*` is the maximum reachable round at input length `n` (`¬ ReachableRound P n (i* + 1)`),
then for *every* valid refutation history `ps` of length `i*`, the Student's candidate circuit
`W := P.student (pairWord 1^n (packRefutPairs ps))` is 100% sound on `{0,1}^n`. -/
theorem maxReachableRound_sound {q : Nat → Nat} (P : KPTCircuitProtocol q) {n iStar : Nat}
    (hmax : ¬ ReachableRound P n (iStar + 1))
    {ps : List (Word × Word)} (hlen : ps.length = iStar) (hval : ValidRefutHistory P n ps) :
    SoundWitnessCircuit P.evalWit n
      (P.student (pairWord (List.replicate n true) (packRefutPairs ps))) := by
  intro x w
  apply Bool.eq_false_iff.mpr
  intro href
  apply hmax
  refine ⟨ps ++ [(x, w)], by simp [hlen], fun j hj => ?_⟩
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < ps.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.getElem_append_left hlt]
    exact hval j hlt
  · have hjeq : j = ps.length := by omega
    subst hjeq
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
      List.getElem_append_right (Nat.le_refl _)]
    have hsub : ps.length - ps.length = 0 := Nat.sub_self _
    simp only [hsub, List.getElem_singleton]
    exact href

/-- Exact `coSatWord` characterization at the maximum reachable round `i*`:
for any formula `φ` of length `n`, `coSatWord φ = true` iff there exists a valid refutation
history `ps` of length `i*` whose resulting Student circuit fails to satisfy `φ`. -/
theorem maxReachableRound_decides_coSat {q : Nat → Nat} (P : KPTCircuitProtocol q) {n iStar : Nat}
    (hreach : ReachableRound P n iStar) (hmax : ¬ ReachableRound P n (iStar + 1))
    {φ : Word} (hφ : φ.length = n) :
    coSatWord φ = true ↔
      ∃ ps : List (Word × Word), ps.length = iStar ∧ ValidRefutHistory P n ps ∧
        evalFormulaOk φ
          (P.evalWit (pairWord (P.student (pairWord (List.replicate n true) (packRefutPairs ps))) φ)) =
          false := by
  constructor
  · intro hco
    rcases hreach with ⟨ps, hlen, hval⟩
    exact ⟨ps, hlen, hval, evalFormulaOk_false_of_coSat hco _⟩
  · rintro ⟨ps, hlen, hval, hfail⟩
    have hsound := maxReachableRound_sound P hmax hlen hval
    exact (soundWitnessCircuit_decides_coSat hsound hφ).mpr hfail

/-- Packed-word checker for a length-`t` valid refutation history of `P` at input length `n`:
verifies for every `j < t` that slot `j` of `histW` is a canonical pair `(x_j, w_j)` refuting
`P.student (pairWord 1^n (takePackedPrefix j histW))`. -/
def checkValidRefutHist {q : Nat → Nat} (P : KPTCircuitProtocol q) (n t : Nat)
    (histW : Word) : Bool :=
  (List.range t).all fun j =>
    let slot := getPackedSlot j histW
    let xj := fstWord slot
    let wj := sndWord slot
    let Wj := P.student (pairWord (List.replicate n true) (takePackedPrefix j histW))
    isPairWord slot && RefutesWitness P.evalWit n Wj xj wj

/-- Unpack the first `t` `(x, w)` pairs from a packed history word `histW`. -/
def unpackRefutPairs : Nat → Word → List (Word × Word)
  | 0, _ => []
  | t + 1, w => (fstWord (fstWord w), sndWord (fstWord w)) :: unpackRefutPairs t (sndWord w)

/-- `unpackRefutPairs t w` always has exact length `t`. -/
@[simp] theorem unpackRefutPairs_length : ∀ (t : Nat) (w : Word),
    (unpackRefutPairs t w).length = t
  | 0, _ => rfl
  | t + 1, w => by simp [unpackRefutPairs, unpackRefutPairs_length t (sndWord w)]

private theorem unpackRefutPairs_getElem : ∀ (t : Nat) (w : Word) (j : Nat) (hj : j < t),
    getElem (unpackRefutPairs t w) j (by rw [unpackRefutPairs_length]; exact hj) =
      (fstWord (getPackedSlot j w), sndWord (getPackedSlot j w))
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ + 1, w, 0, _ => rfl
  | t + 1, w, j + 1, hj => by
      simp only [unpackRefutPairs, List.getElem_cons_succ, getPackedSlot]
      exact unpackRefutPairs_getElem t (sndWord w) j (by omega)

private theorem isPairWord_eq_true_iff (w : Word) :
    isPairWord w = true ↔ pairWord (fstWord w) (sndWord w) = w := by
  simp [isPairWord]

private theorem packRefutPairs_take_unpack : ∀ (t j : Nat) (w : Word), j ≤ t →
    (∀ i < j, isPairWord (getPackedSlot i w) = true) →
    packRefutPairs ((unpackRefutPairs t w).take j) = takePackedPrefix j w
  | _, 0, _, _, _ => rfl
  | 0, j + 1, _, hle, _ => by omega
  | t + 1, j + 1, w, hle, hpair => by
      have h0 : pairWord (fstWord (fstWord w)) (sndWord (fstWord w)) = fstWord w :=
        (isPairWord_eq_true_iff (fstWord w)).mp (hpair 0 (Nat.succ_pos j))
      have ih := packRefutPairs_take_unpack t j (sndWord w) (by omega)
        (fun i hi => hpair (i + 1) (Nat.succ_lt_succ hi))
      simp only [unpackRefutPairs, List.take_succ_cons, packRefutPairs, List.map_cons,
        packWordList, takePackedPrefix, h0]
      exact congrArg (pairWord (fstWord w)) ih

/-- Soundness of `checkValidRefutHist`: accepting `(n, t, histW)` implies `unpackRefutPairs t histW`
is a genuine `ValidRefutHistory P n` of length `t` with `packRefutPairs = takePackedPrefix t histW`. -/
theorem checkValidRefutHist_sound {q : Nat → Nat} (P : KPTCircuitProtocol q)
    {n t : Nat} {histW : Word} (h : checkValidRefutHist P n t histW = true) :
    ValidRefutHistory P n (unpackRefutPairs t histW) ∧
      packRefutPairs (unpackRefutPairs t histW) = takePackedPrefix t histW := by
  rw [checkValidRefutHist, List.all_eq_true] at h
  have hpair : ∀ i < t, isPairWord (getPackedSlot i histW) = true := fun i hi => by
    have hi' := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true] at hi'
    exact hi'.1
  refine ⟨fun j hj => ?_, ?_⟩
  · have hjt : j < t := by simpa using hj
    have hj' := h j (List.mem_range.mpr hjt)
    simp only [Bool.and_eq_true] at hj'
    rw [packRefutPairs_take_unpack t j histW (Nat.le_of_lt hjt)
      (fun i hi => hpair i (Nat.lt_trans hi hjt))]
    have hget := unpackRefutPairs_getElem t histW j hjt
    rw [hget]
    exact hj'.2
  · have htake := packRefutPairs_take_unpack t t histW (Nat.le_refl t) hpair
    have htake2 : (unpackRefutPairs t histW).take t = unpackRefutPairs t histW :=
      List.take_of_length_le (by simp)
    rw [htake2] at htake
    exact htake

/-- Completeness of `checkValidRefutHist`: every `ValidRefutHistory P n ps` of length `t`
is accepted on `packRefutPairs ps`. -/
theorem checkValidRefutHist_complete {q : Nat → Nat} (P : KPTCircuitProtocol q)
    {n : Nat} {ps : List (Word × Word)} (hval : ValidRefutHistory P n ps) :
    checkValidRefutHist P n ps.length (packRefutPairs ps) = true := by
  rw [checkValidRefutHist, List.all_eq_true]
  intro j hj
  have hjt : j < ps.length := List.mem_range.mp hj
  have hslot : getPackedSlot j (packRefutPairs ps) = pairWord ps[j].1 ps[j].2 := by
    unfold packRefutPairs
    rw [getPackedSlot_packWordList _ j (by simp [hjt])]
    simp
  have hpre : takePackedPrefix j (packRefutPairs ps) = packRefutPairs (ps.take j) :=
    takePackedPrefix_packRefutPairs ps j (Nat.le_of_lt hjt)
  simp only [hslot, hpre, fstWord_pairWord, sndWord_pairWord, isPairWord_pairWord, Bool.true_and]
  exact hval j hjt

private def peelStep (_b : Bool) (acc _u : Word) : Word :=
  let cur := fstWord acc
  let rev := sndWord acc
  pairWord (sndWord cur) (pairWord (fstWord cur) rev)

private theorem fstWord_sndWord_len_le (w : Word) :
    2 * (fstWord w).length + (sndWord w).length ≤ w.length := by
  dsimp only [fstWord, sndWord]
  cases hup : unpairWord w with
  | none => simp
  | some p =>
      rcases p with ⟨a, b⟩
      dsimp only [unpairWord] at hup
      cases hpu : parseUnary w with
      | none => rw [hpu] at hup; cases hup
      | some q =>
          rcases q with ⟨m, rest⟩
          rw [hpu] at hup
          dsimp only at hup
          split_ifs at hup with hm
          · simp only [Option.some.injEq, Prod.mk.injEq] at hup
            rcases hup with ⟨rfl, rfl⟩
            have hw := parseUnary_sound hpu
            rw [hw, List.length_append, unary_length]
            simp only [Option.getD_some, List.length_take, List.length_drop]
            omega

private def peelList : Nat → Word → List Word
  | 0, _ => []
  | k + 1, w => fstWord w :: peelList k (sndWord w)

private theorem peelList_length : ∀ (k : Nat) (w : Word), (peelList k w).length = k
  | 0, _ => rfl
  | k + 1, w => by simp [peelList, peelList_length k (sndWord w)]

private theorem packWordList_peelList : ∀ (k : Nat) (w : Word),
    packWordList (peelList k w) = takePackedPrefix k w
  | 0, _ => rfl
  | k + 1, w => by
      simp only [peelList, packWordList, takePackedPrefix, packWordList_peelList k (sndWord w)]

private def pushList (xs : List Word) (tail : Word) : Word :=
  xs.foldr pairWord tail

private theorem pushList_nil (tail : Word) : pushList [] tail = tail := rfl

private theorem pushList_cons (x : Word) (xs : List Word) (tail : Word) :
    pushList (x :: xs) tail = pairWord x (pushList xs tail) := rfl

private theorem pushList_append (xs ys : List Word) (tail : Word) :
    pushList (xs ++ ys) tail = pushList xs (pushList ys tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pushList_cons, ih]

private theorem pushList_nil_tail (xs : List Word) : pushList xs [] = packWordList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pushList_cons, packWordList, ih]

private theorem foldl_peelStep_snd (ts cur rev u : Word) :
    sndWord (ts.foldl (fun a b => peelStep b a u) (pairWord cur rev)) =
      pushList (peelList ts.length cur).reverse rev := by
  induction ts generalizing cur rev with
  | nil => simp [peelList, pushList]
  | cons b ts ih =>
      have h1 : peelStep b (pairWord cur rev) u =
          pairWord (sndWord cur) (pairWord (fstWord cur) rev) := by
        simp [peelStep]
      rw [List.foldl_cons, h1, ih (sndWord cur) (pairWord (fstWord cur) rev)]
      simp only [List.length_cons, peelList, List.reverse_cons, pushList_append,
        pushList_cons, pushList_nil]

private theorem peelList_pushList (xs : List Word) (tail : Word) :
    peelList xs.length (pushList xs tail) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.length_cons, pushList_cons, peelList, fstWord_pairWord, sndWord_pairWord, ih]

/-- Computing `takePackedPrefix (tFn u).length (wFn u)` lies in `CorePolyTimeFn`. -/
theorem core_takePackedPrefix {tFn wFn : Word → Word}
    (ht : CorePolyTimeFn tFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => takePackedPrefix (tFn u).length (wFn u)) := by
  obtain ⟨cT, kT, hTlen⟩ := core_poly_length_bound ht
  let peelBudgetStep (_b : Bool) (acc _u : Word) : Word :=
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc
    else pairWord rem.tail (peelStep false st [])
  have hstepB : CorePolyTimeFn (fun p =>
      peelBudgetStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let accFn := core_fst_of core_snd
    let remFn := core_fst_of accFn
    let stFn := core_snd_of accFn
    let curFn := core_fst_of stFn
    let revFn := core_snd_of stFn
    exact (core_iteBool (core_isNil_of remFn) accFn
      (core_pair (core_tailW_of remFn)
        (core_pair (core_snd_of curFn) (core_pair (core_fst_of curFn) revFn)))).of_eq fun _ => rfl
  have hfoldB : ∀ (ts rem cur rev u : Word), ts.length ≤ rem.length →
      sndWord (ts.foldl (fun a b => peelBudgetStep b a u) (pairWord rem (pairWord cur rev))) =
        ts.foldl (fun a b => peelStep b a u) (pairWord cur rev) := by
    intro ts
    induction ts with
    | nil => intro rem cur rev u _; simp
    | cons b ts ih =>
        intro rem cur rev u hle
        cases rem with
        | nil => simp at hle
        | cons r rem' =>
            have hstep1 : peelBudgetStep b (pairWord (r :: rem') (pairWord cur rev)) u =
                pairWord rem' (pairWord (sndWord cur) (pairWord (fstWord cur) rev)) := by
              simp [peelBudgetStep, peelStep]
            have hstep2 : peelStep b (pairWord cur rev) u =
                pairWord (sndWord cur) (pairWord (fstWord cur) rev) := by
              simp [peelStep]
            rw [List.foldl_cons, List.foldl_cons, hstep1, hstep2]
            exact ih rem' (sndWord cur) (pairWord (fstWord cur) rev) u (by simp at hle; omega)
  let runPass (srcFn : Word → Word) (hsrc : CorePolyTimeFn srcFn) :
      CorePolyTimeFn (fun u => pushList (peelList (tFn u).length (srcFn u)).reverse []) := by
    obtain ⟨cS, kS, hSlen⟩ := core_poly_length_bound hsrc
    let cB := 6 * (cS + cT + 3)
    let kB := max kS kT
    let Inv : Word → Word → Prop := fun u acc =>
      ∃ rem cur rev : Word,
        acc = pairWord rem (pairWord cur rev) ∧
        rem.length + cur.length + rev.length ≤ (tFn u).length + (srcFn u).length
    have hloop := core_loopBits_bounded ht
      (core_pair ht (core_pair hsrc (core_const []))) hstepB Inv cB kB
      (fun u => ⟨tFn u, srcFn u, [], rfl, by simp⟩)
      (fun u _ acc hacc => by
        rcases hacc with ⟨rem, cur, rev, rfl, hsum⟩
        refine ⟨?_, ?_⟩
        · have h1 : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow kB (u.length + 1) (Nat.succ_pos _)
          have hS1 : (srcFn u).length ≤ cS * (u.length + 1) ^ kB :=
            Nat.le_trans (hSlen u) (Nat.mul_le_mul_left cS
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left kS kT)))
          have hT1 : (tFn u).length ≤ cT * (u.length + 1) ^ kB :=
            Nat.le_trans (hTlen u) (Nat.mul_le_mul_left cT
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right kS kT)))
          simp only [pairWord_length, cB]
          nlinarith
        · cases rem with
          | nil => exact ⟨[], cur, rev, by simp [peelBudgetStep], hsum⟩
          | cons r rem' =>
              refine ⟨rem', sndWord cur, pairWord (fstWord cur) rev,
                by simp [peelBudgetStep, peelStep], ?_⟩
              have hcur := fstWord_sndWord_len_le cur
              simp only [List.length_cons, pairWord_length] at hsum ⊢
              omega)
    exact (core_snd_of (core_snd_of hloop)).of_eq fun u => by
      rw [hfoldB (tFn u) (tFn u) (srcFn u) [] u (Nat.le_refl _),
        foldl_peelStep_snd (tFn u) (srcFn u) [] u]
  have hpass1 := runPass wFn hw
  have hpass2 := runPass _ hpass1
  exact hpass2.of_eq fun u => by
    have hlen : (peelList (tFn u).length (wFn u)).reverse.length = (tFn u).length := by
      simp [peelList_length]
    have hpeel := peelList_pushList (peelList (tFn u).length (wFn u)).reverse []
    rw [hlen] at hpeel
    rw [hpeel, List.reverse_reverse, pushList_nil_tail, packWordList_peelList]

/-- `checkValidRefutHist P` lies in `CorePolyTimeFn` for any `KPTCircuitProtocol P`. -/
theorem core_checkValidRefutHist {q : Nat → Nat} (P : KPTCircuitProtocol q)
    {nFn tFn histFn : Word → Word}
    (hn : CorePolyTimeFn nFn) (ht : CorePolyTimeFn tFn) (hhist : CorePolyTimeFn histFn) :
    CorePolyTimeFn (fun u =>
      [checkValidRefutHist P (nFn u).length (tFn u).length (histFn u)]) := by
  have hev := (corePolyTimeFn_iff_bmPolyTimeFn P.evalWit).mpr P.evalWit_fp
  have hst := (corePolyTimeFn_iff_bmPolyTimeFn P.student).mpr P.student_fp
  have hbody : CorePolyTimeFn (fun p =>
      let u := fstWord p
      let j := (sndWord p).length
      let slot := getPackedSlot j (histFn u)
      let Wj := P.student (pairWord (List.replicate (nFn u).length true)
        (takePackedPrefix j (histFn u)))
      [isPairWord slot && RefutesWitness P.evalWit (nFn u).length Wj (fstWord slot) (sndWord slot)]) := by
    have hu := core_fst
    have hj := core_snd
    have hn' := core_comp hn hu
    have hhist' := core_comp hhist hu
    have hslot := core_getPackedSlot hj hhist'
    have hpre := core_takePackedPrefix hj hhist'
    have hW := core_comp hst (core_pair (core_toUnary hn') hpre)
    have hisP := core_isPairWord hslot
    have href := core_refutesWitness hev hn' hW (core_fst_of hslot) (core_snd_of hslot)
    exact (core_andBool hisP href).of_eq fun _ => rfl
  exact (core_boundedAll ht hbody).of_eq fun _ => rfl

/-! ## Section 3: `KPT` Round Bounds to Advice Proof Systems (`PV`, `S¹_2`, `poly`-Round) -/

/-- MSB-first canonical binary encoding of a natural number (`natToMsbBits 0 = []`). -/
def natToMsbBits : Nat → Word
  | 0 => []
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      natToMsbBits ((n + 1) / 2) ++ [decide ((n + 1) % 2 = 1)]

/-- MSB-first binary decoder `α ↦ ∑ b_i 2^i`. -/
def msbBitsToNat (α : Word) : Nat :=
  α.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

private theorem msbBitsToNat_append_bit (xs : Word) (b : Bool) :
    msbBitsToNat (xs ++ [b]) = 2 * msbBitsToNat xs + if b then 1 else 0 := by
  simp [msbBitsToNat]

private theorem natToMsbBits_zero : natToMsbBits 0 = [] := by
  rw [natToMsbBits]

/-- Exact round-trip law `msbBitsToNat (natToMsbBits n) = n`. -/
@[simp] theorem msbBitsToNat_natToMsbBits : ∀ n : Nat, msbBitsToNat (natToMsbBits n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => rw [natToMsbBits_zero]; rfl
      | succ m =>
          rw [natToMsbBits, msbBitsToNat_append_bit,
            ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by omega))]
          have hmod := Nat.div_add_mod (m + 1) 2
          rcases Nat.mod_two_eq_zero_or_one (m + 1) with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega

/-- Upper bound `n < 2 ^ L → (natToMsbBits n).length ≤ L`. -/
theorem natToMsbBits_length_le_of_lt_pow : ∀ (L n : Nat), n < 2 ^ L →
    (natToMsbBits n).length ≤ L := by
  intro L
  induction L with
  | zero =>
      intro n hn
      have hn0 : n = 0 := by simp at hn; omega
      subst hn0; rw [natToMsbBits_zero]; exact Nat.le_refl 0
  | succ L ih =>
      intro n hn
      cases n with
      | zero => rw [natToMsbBits_zero]; exact Nat.zero_le _
      | succ m =>
          rw [natToMsbBits, List.length_append, List.length_singleton]
          have hdiv : (m + 1) / 2 < 2 ^ L := by
            rw [Nat.pow_succ] at hn; omega
          have hle := ih ((m + 1) / 2) hdiv
          omega

/-- Exact tight bit-length bound: any `n < k` encodes in `≤ Nat.clog 2 k` bits. -/
theorem natToMsbBits_length_le_clog {n k : Nat} (h : n < k) :
    (natToMsbBits n).length ≤ Nat.clog 2 k := by
  apply natToMsbBits_length_le_of_lt_pow
  exact Nat.lt_of_lt_of_le h (Nat.le_pow_clog (by omega : 1 < 2) k)

/-- Capped binary-to-unary decoding step: `acc ↦ min (2 * acc + b) cap` in unary. -/
private def msbDecodeUnaryStep (b : Bool) (acc capU : Word) : Word :=
  let dbl := acc ++ acc ++ (if b then [true] else [])
  if capU.length ≤ dbl.length then capU else dbl

private theorem foldl_msbDecodeUnaryStep (α acc capU : Word)
    (hacc : acc = List.replicate acc.length true) (hcap : capU = List.replicate capU.length true)
    (hle : acc.length ≤ capU.length) :
    α.foldl (fun a b => msbDecodeUnaryStep b a capU) acc =
      List.replicate (min (α.foldl (fun n b => 2 * n + if b then 1 else 0) acc.length) capU.length)
        true := by
  induction α generalizing acc with
  | nil => simp [Nat.min_eq_left hle, ← hacc]
  | cons b α ih =>
      simp only [List.foldl_cons]
      let dbl := acc ++ acc ++ (if b then [true] else [])
      have hdbl_rep : dbl = List.replicate dbl.length true := by
        dsimp only [dbl]
        conv_lhs => rw [hacc]
        cases b with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil,
              List.replicate_append_replicate, List.length_append]
        | true =>
            have h1 : [true] = List.replicate 1 true := rfl
            simp only [↓reduceIte, h1, List.replicate_append_replicate, List.length_append,
              List.length_replicate]
      have hdbl_len : dbl.length = 2 * acc.length + if b then 1 else 0 := by
        dsimp only [dbl]; cases b <;> simp <;> omega
      have hstep_eq : msbDecodeUnaryStep b acc capU =
          if capU.length ≤ dbl.length then capU else dbl := rfl
      rw [hstep_eq]
      by_cases hge : capU.length ≤ dbl.length
      · simp only [hge, ↓reduceIte]
        rw [ih capU hcap (Nat.le_refl _)]
        congr 1
        have hmono : ∀ (xs : Word) (m₁ m₂ : Nat), m₁ ≤ m₂ →
            xs.foldl (fun n c => 2 * n + if c then 1 else 0) m₁ ≤
            xs.foldl (fun n c => 2 * n + if c then 1 else 0) m₂ := by
          intro xs
          induction xs with
          | nil => intro _ _ h; exact h
          | cons c xs ihx =>
              intro m₁ m₂ h
              simp only [List.foldl_cons]
              cases c <;> exact ihx _ _ (by omega)
        have hself : ∀ (xs : Word) (m : Nat),
            m ≤ xs.foldl (fun n c => 2 * n + if c then 1 else 0) m := by
          intro xs
          induction xs with
          | nil => intro _; exact Nat.le_refl _
          | cons c xs ihx =>
              intro m
              simp only [List.foldl_cons]
              cases c <;> exact Nat.le_trans (by omega) (ihx _)
        have h1 : capU.length ≤ α.foldl (fun n c => 2 * n + if c then 1 else 0) capU.length :=
          hself α capU.length
        have h2 : capU.length ≤
            α.foldl (fun n c => 2 * n + if c then 1 else 0) (2 * acc.length + if b then 1 else 0) :=
          Nat.le_trans h1 (hmono α capU.length _ (by rw [← hdbl_len]; exact hge))
        rw [Nat.min_eq_right h1, Nat.min_eq_right h2]
      · simp only [hge, ↓reduceIte]
        rw [ih dbl hdbl_rep (by omega), hdbl_len]

/-- Bounded MSB-first binary-to-unary decoding `α ↦ 1^{min (msbBitsToNat α) |capFn u|}` lies in
`CorePolyTimeFn`. -/
theorem core_msbBitsToUnaryCapped {αFn capFn : Word → Word}
    (hα : CorePolyTimeFn αFn) (hcap : CorePolyTimeFn capFn) :
    CorePolyTimeFn (fun u =>
      List.replicate (min (msbBitsToNat (αFn u)) (capFn u).length) true) := by
  let capU (u : Word) : Word := List.replicate (capFn u).length true
  have hcapU : CorePolyTimeFn capU := core_toUnary hcap
  obtain ⟨cC, kC, hClen⟩ := core_poly_length_bound hcapU
  have hstep : CorePolyTimeFn (fun p =>
      msbDecodeUnaryStep ((fstWord p).headD false) (fstWord (sndWord p))
        (capU (sndWord (sndWord p)))) := by
    let bFn := core_headBool core_fst
    let accFn := core_fst_of core_snd
    let capFn' := core_comp hcapU (core_snd_of core_snd)
    let bitU := core_iteBool (core_eq bFn (core_const [true])) (core_const [true]) (core_const [])
    let dblFn := core_append (core_append accFn accFn) bitU
    exact (core_iteBool (core_lenLe capFn' dblFn) capFn' dblFn).of_eq fun p => by
      dsimp only [msbDecodeUnaryStep]
      cases (fstWord p).headD false <;> simp
  have hloop := core_loopBits_bounded (stepFn := fun b acc u => msbDecodeUnaryStep b acc (capU u))
    hα (core_const []) hstep
    (fun u acc => acc.length ≤ (capU u).length) cC kC
    (fun _ => Nat.zero_le _)
    (fun u b acc hacc => by
      refine ⟨Nat.le_trans hacc (hClen u), ?_⟩
      by_cases hge : (capU u).length ≤ (acc ++ acc ++ if b then [true] else []).length
      · simp only [msbDecodeUnaryStep, hge, ↓reduceIte]; exact Nat.le_refl _
      · simp only [msbDecodeUnaryStep, hge, ↓reduceIte]; omega)
  exact hloop.of_eq fun u => by
    have hfold := foldl_msbDecodeUnaryStep (αFn u) [] (capU u) rfl
      (by simp [capU]) (Nat.zero_le _)
    exact hfold.trans (by simp [capU, msbBitsToNat])

/-- **Master Cook–Krajíček KPT-to-Advice Theorem (2007, Thms. 3.1 & 4.1):**
Given *any* polynomial-round `KPTCircuitProtocol` `P` whose round count obeys `P.roundCount n ≤ q n`
and `P.roundCount n ≤ cR * (n + 1)^dR`, we unconditionally construct:
1. `InNPWithAdvice (fun n => Nat.clog 2 (q n)) coSatWord`, and
2. a polynomially bounded propositional proof system with `Nat.clog 2 (q n)` bits of advice
   (`∃ S : AdviceProofSystem (fun n => Nat.clog 2 (q n)), S.PolyBounded`). -/
theorem kpt_protocol_implies_advice_proof_system {q : Nat → Nat}
    (P : KPTCircuitProtocol q) {cR dR : Nat}
    (hpolyR : ∀ n : Nat, P.roundCount n ≤ cR * (n + 1) ^ dR) :
    InNPWithAdvice (fun n => Nat.clog 2 (q n)) coSatWord ∧
    ∃ S : AdviceProofSystem (fun n => Nat.clog 2 (q n)), S.PolyBounded := by
  have hev := (corePolyTimeFn_iff_bmPolyTimeFn P.evalWit).mpr P.evalWit_fp
  have hst := (corePolyTimeFn_iff_bmPolyTimeFn P.student).mpr P.student_fp
  have hrd := (corePolyTimeFn_iff_bmPolyTimeFn P.rounds).mpr P.rounds_fp
  let tVal (φ α : Word) : Nat :=
    min (msbBitsToNat α) (P.rounds (List.replicate φ.length true)).length
  let V : Word → Bool := fun z =>
    let φ := fstWord (fstWord z)
    let α := sndWord (fstWord z)
    let histW := sndWord z
    let t := tVal φ α
    checkValidRefutHist P φ.length t histW &&
      !evalFormulaOk φ
        (P.evalWit (pairWord
          (P.student (pairWord (List.replicate φ.length true) (takePackedPrefix t histW))) φ))
  have hV : InBM_P V := by
    rw [inBM_P_iff_corePolyTimeFn]
    have hφFn := core_fst_of core_fst
    have hαFn := core_snd_of core_fst
    have hhistFn := core_snd
    have hcapFn := core_comp hrd (core_toUnary hφFn)
    have htUFn := core_msbBitsToUnaryCapped hαFn hcapFn
    have hchk : CorePolyTimeFn (fun z =>
        [checkValidRefutHist P (fstWord (fstWord z)).length
          (tVal (fstWord (fstWord z)) (sndWord (fstWord z))) (sndWord z)]) :=
      (core_checkValidRefutHist P hφFn htUFn hhistFn).of_eq fun z => by
        simp [tVal, List.length_replicate]
    have hpre : CorePolyTimeFn (fun z =>
        takePackedPrefix (tVal (fstWord (fstWord z)) (sndWord (fstWord z))) (sndWord z)) :=
      (core_takePackedPrefix htUFn hhistFn).of_eq fun z => by
        simp [tVal, List.length_replicate]
    have hW := core_comp hst (core_pair (core_toUnary hφFn) hpre)
    have hok := core_evalFormulaOk hφFn (core_comp hev (core_pair hW hφFn))
    exact (core_andBool hchk (core_notBool hok)).of_eq fun _ => rfl
  let iStar (n : Nat) : Nat := Classical.choose (exists_maxReachableRound P n)
  have hiStar_spec (n : Nat) :
      iStar n < P.roundCount n ∧
      ReachableRound P n (iStar n) ∧
      ¬ ReachableRound P n (iStar n + 1) :=
    Classical.choose_spec (exists_maxReachableRound P n)
  let adv (n : Nat) : Word := natToMsbBits (iStar n)
  have hadv_len (n : Nat) : (adv n).length ≤ Nat.clog 2 (q n) :=
    natToMsbBits_length_le_clog (Nat.lt_of_lt_of_le (hiStar_spec n).1 (P.rounds_le n))
  have htVal_adv (φ : Word) : tVal φ (adv φ.length) = iStar φ.length := by
    dsimp only [tVal, adv]
    rw [msbBitsToNat_natToMsbBits]
    exact Nat.min_eq_left (Nat.le_of_lt (hiStar_spec φ.length).1)
  have hNP : InNPWithAdvice (fun n => Nat.clog 2 (q n)) coSatWord := by
    refine ⟨V, 6 * cR, dR + 1, adv, hV, hadv_len, fun φ => ?_⟩
    have hdec := maxReachableRound_decides_coSat P (hiStar_spec φ.length).2.1
      (hiStar_spec φ.length).2.2 rfl
    rw [hdec]
    constructor
    · rintro ⟨ps, hlen, hval, hfail⟩
      have hps_bd : ∀ p ∈ ps, p.1.length = φ.length ∧ p.2.length ≤ φ.length := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have href := hval j hj
        simp only [RefutesWitness, Bool.and_eq_true, decide_eq_true_eq] at href
        exact ⟨href.1.1.1, href.1.1.2⟩
      have hpack_len : (packRefutPairs ps).length ≤ 6 * cR * (φ.length + 1) ^ (dR + 1) := by
        have h1 := packRefutPairs_length_le φ.length ps hps_bd
        have h2 : ps.length ≤ cR * (φ.length + 1) ^ dR := by
          have := (hiStar_spec φ.length).1
          have := hpolyR φ.length
          omega
        calc (packRefutPairs ps).length
            ≤ ps.length * (6 * φ.length + 3) := h1
          _ ≤ (cR * (φ.length + 1) ^ dR) * (6 * (φ.length + 1)) :=
              Nat.mul_le_mul h2 (by omega)
          _ = 6 * cR * ((φ.length + 1) ^ dR * (φ.length + 1)) := by ring
          _ = 6 * cR * (φ.length + 1) ^ (dR + 1) := by rw [Nat.pow_succ]
      refine ⟨packRefutPairs ps, hpack_len, ?_⟩
      simp only [V, fstWord_pairWord, sndWord_pairWord, htVal_adv φ, Bool.and_eq_true,
        Bool.not_eq_true']
      have hchk := checkValidRefutHist_complete P hval
      rw [hlen] at hchk
      have htake : takePackedPrefix (iStar φ.length) (packRefutPairs ps) = packRefutPairs ps := by
        rw [takePackedPrefix_packRefutPairs ps _ (by omega), ← hlen, List.take_length]
      exact ⟨hchk, by rwa [htake]⟩
    · rintro ⟨histW, _, hVacc⟩
      simp only [V, fstWord_pairWord, sndWord_pairWord, htVal_adv φ, Bool.and_eq_true,
        Bool.not_eq_true'] at hVacc
      obtain ⟨hval, hpack⟩ := checkValidRefutHist_sound P hVacc.1
      refine ⟨unpackRefutPairs (iStar φ.length) histW, unpackRefutPairs_length _ _, hval, ?_⟩
      rw [hpack]
      exact hVacc.2
  exact ⟨hNP, (coSatWord_inNPWithAdvice_iff_exists_polyBounded_adviceProofSystem _).mp hNP⟩

/-- **`PV` (`k`-Round `KPT`) Advice Collapse (Cook–Krajíček 2007, Thm. 3.1):**
From any `k`-round polynomial-time KPT Student–Teacher protocol witnessing `SAT` witness-circuits:
1. `coSatWord ∈ NP / ⌈log₂ k⌉` (`NP / O(1)`),
2. `∃ S : AdviceProofSystem (fun _ => Nat.clog 2 k), S.PolyBounded`,
3. `coNP ⊆ NP / O(1)` (`∀ L ∈ InBM_PiP 1, InNPWithConstAdvice L`). -/
theorem pv_kpt_implies_const_advice_collapse {k : Nat} (P : KPTCircuitProtocol (fun _ => k)) :
    InNPWithAdvice (fun _ => Nat.clog 2 k) coSatWord ∧
    (∃ S : AdviceProofSystem (fun _ => Nat.clog 2 k), S.PolyBounded) ∧
    (∀ L : Word → Bool, InBM_PiP 1 L → InNPWithConstAdvice L) := by
  have hmain := kpt_protocol_implies_advice_proof_system P (cR := k) (dR := 0)
    (fun n => by simpa only [KPTCircuitProtocol.roundCount, Nat.pow_zero, Nat.mul_one] using P.rounds_le n)
  exact ⟨hmain.1, hmain.2,
    coSatWord_inNPWithConstAdvice_implies_coNP ⟨Nat.clog 2 k, hmain.1⟩⟩

/-- **1-Round Special Case (`k = 1`, `0` bits of advice):** A 1-round `KPTCircuitProtocol`
collapses `coNP ⊆ NP` (`NP = coNP`) and yields a polynomially bounded Cook–Reckhow verifier
(`OptimalProofSystems.CookReckhowVerifier`). -/
theorem pv_kpt_one_round_implies_coNP_eq_NP (P : KPTCircuitProtocol (fun _ => 1)) :
    (∀ L : Word → Bool, InBM_PiP 1 L → InBM_SigmaP 1 L) ∧
    (∃ V : CookReckhowVerifier, PolyBoundedProofs V) := by
  have h1 := (pv_kpt_implies_const_advice_collapse P).2.1
  have hclog : Nat.clog 2 1 = 0 := by decide
  rw [hclog] at h1
  exact advice_zero_iff_coNP_eq_NP_and_cookReckhow.mp h1

private theorem clog2_le_log2_succ (m : Nat) : Nat.clog 2 m ≤ Nat.log2 m + 1 := by
  by_cases hm : m ≤ 1
  · interval_cases m <;> decide
  · have hpos : m ≠ 0 := by omega
    have hlt : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt hpos).mp (Nat.lt_succ_self _)
    exact Nat.clog_le_of_le_pow (Nat.le_of_lt hlt)

private theorem nat_log2_le_of_le {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · by_cases hb : b = 0
    · omega
    · by_contra hlt
      have hgt : Nat.log2 b < Nat.log2 a := Nat.lt_of_not_ge hlt
      have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
      have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
      have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
        Nat.pow_le_pow_right (by omega) hgt
      omega

private theorem clog2_poly_le_log (c d n : Nat) :
    Nat.clog 2 (c * (n + 1) ^ d) ≤ (Nat.log2 (c + 1) + d + 4) * (Nat.log2 (n + 1) + 1) := by
  have h1 := clog2_le_log2_succ (c * (n + 1) ^ d)
  have h2 : c * (n + 1) ^ d ≤ (c + 1) * (n + 1) ^ d :=
    Nat.mul_le_mul_right _ (Nat.le_succ c)
  have h3 := nat_log2_le_of_le h2
  have hmul : ∀ a b : Nat, Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
    intro a b
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have ha' : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
        have hb' : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
        have hprod : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
          calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
                Nat.mul_lt_mul_of_lt_of_lt ha' hb'
            _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by rw [← Nat.pow_add]; congr 1; omega
        have hlt := (Nat.log2_lt (Nat.mul_ne_zero ha hb)).mpr hprod
        omega
  have hpow : ∀ e : Nat, Nat.log2 ((n + 1) ^ e) ≤ e * (Nat.log2 (n + 1) + 1) := by
    intro e
    induction e with
    | zero => simp only [Nat.pow_zero, Nat.zero_mul]; decide
    | succ e ih =>
        rw [Nat.pow_succ]
        have := hmul ((n + 1) ^ e) (n + 1)
        rw [Nat.succ_mul]
        omega
  have h4 := hmul (c + 1) ((n + 1) ^ d)
  have h5 := hpow d
  have hpos : 1 ≤ Nat.log2 (n + 1) + 1 := Nat.succ_pos _
  nlinarith

/-- **`O(log n)`-Round `KPT` Advice Collapse (`S¹_2` Regime):**
Any `O(log n)`-round `KPTCircuitProtocol` yields `O(log log n) ≤ O(log n)` bits of advice for
`coSatWord`, `coNP ⊆ NP / O(log n)`, and a polynomially bounded `O(log n)`-advice proof system. -/
theorem logRound_kpt_implies_log_advice_collapse {c : Nat}
    (P : KPTCircuitProtocol (fun n => c * (Nat.log2 (n + 1) + 1))) :
    InNPWithAdvice (fun n => Nat.clog 2 (c * (Nat.log2 (n + 1) + 1))) coSatWord ∧
    InNPWithLogAdvice coSatWord ∧
    (∀ L : Word → Bool, InBM_PiP 1 L → InNPWithLogAdvice L) ∧
    (∃ c' : Nat, ∃ S : AdviceProofSystem (fun n => c' * (Nat.log2 (n + 1) + 1)), S.PolyBounded) := by
  have hlog_le : ∀ n : Nat, Nat.log2 (n + 1) + 1 ≤ n + 1 := by
    intro n
    have hsub : Nat.log2 (n + 1) ≤ n := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
          match n with
          | 0 => decide
          | 1 => decide
          | m + 2 =>
              have hge : 2 ≤ m + 2 + 1 := by omega
              rw [Nat.log2_def]; simp only [hge, ↓reduceIte]
              have hq : 1 ≤ (m + 2 + 1) / 2 := by omega
              have hih := ih ((m + 2 + 1) / 2 - 1) (by omega)
              rw [Nat.sub_add_cancel hq] at hih
              omega
    omega
  have hpoly : ∀ n : Nat, P.roundCount n ≤ c * (n + 1) ^ 1 := fun n => by
    rw [Nat.pow_one]
    exact Nat.le_trans (P.rounds_le n) (Nat.mul_le_mul_left c (hlog_le n))
  have hmain := kpt_protocol_implies_advice_proof_system P hpoly
  have hlogAdv : InNPWithLogAdvice coSatWord := by
    refine ⟨Nat.log2 (c + 1) + 5, inNPWithAdvice_mono (fun n => ?_) hmain.1⟩
    have h1 : Nat.clog 2 (c * (Nat.log2 (n + 1) + 1)) ≤ Nat.clog 2 (c * (n + 1) ^ 1) := by
      apply Nat.clog_mono_right
      rw [Nat.pow_one]
      exact Nat.mul_le_mul_left c (hlog_le n)
    exact Nat.le_trans h1 (clog2_poly_le_log c 1 n)
  exact ⟨hmain.1, hlogAdv, coSatWord_inNPWithLogAdvice_implies_coNP hlogAdv,
    let ⟨c', hc'⟩ := hlogAdv
    ⟨c', (coSatWord_inNPWithAdvice_iff_exists_polyBounded_adviceProofSystem _).mp hc'⟩⟩

/-- **`poly(n)`-Round `KPT` Advice Collapse:**
Even a `poly(n)`-round `KPTCircuitProtocol` (`c * (n + 1)^d` rounds) collapses `coSatWord` and
all of `coNP` into `NP / O(log n)` with a polynomially bounded `O(log n)`-advice proof system. -/
theorem polyRound_kpt_implies_log_advice_collapse {c d : Nat}
    (P : KPTCircuitProtocol (fun n => c * (n + 1) ^ d)) :
    InNPWithLogAdvice coSatWord ∧
    (∀ L : Word → Bool, InBM_PiP 1 L → InNPWithLogAdvice L) ∧
    (∃ c' : Nat, ∃ S : AdviceProofSystem (fun n => c' * (Nat.log2 (n + 1) + 1)), S.PolyBounded) := by
  have hmain := kpt_protocol_implies_advice_proof_system P (fun n => P.rounds_le n)
  have hlogAdv : InNPWithLogAdvice coSatWord :=
    ⟨Nat.log2 (c + 1) + d + 4, inNPWithAdvice_mono (fun n => clog2_poly_le_log c d n) hmain.1⟩
  exact ⟨hlogAdv, coSatWord_inNPWithLogAdvice_implies_coNP hlogAdv,
    let ⟨c', hc'⟩ := hlogAdv
    ⟨c', (coSatWord_inNPWithAdvice_iff_exists_polyBounded_adviceProofSystem _).mp hc'⟩⟩

/-! ## Section 4: Direct Syntactic Bridges from `PV1KPTProof`, `S12KPTProof`, and `S22Proof` -/

/-- Semantic bridge witnessing that a `PV₁` quantifier-free formula `target : PV1QFFormula false 3`
(with free variables `(counterexample z, candidate circuit y, length parameter x)`) faithfully
represents `¬ RefutesWitness evalWit` under an encoding `encLen / encPair / decWit`. -/
structure PV1SatCircuitFormula (evalWit : Word → Word) where
  -- Quantifier-free `PV₁` matrix `target(z, y, x)` for `∀x ∃y ∀z, target(z, y, x)`.
  target : PV1BoundedArithmetic.PV1QFFormula false 3
  -- Encoding of input length `n` into a natural number.
  encLen : Nat → Nat
  -- Encoding of a counterexample pair `(x, w)` into a natural number.
  encPair : Word → Word → Nat
  -- Decoding of a natural-number Student output into a witness-circuit word.
  decWit : Nat → Word
  -- Faithfulness: `target` evaluates to `false` whenever `(x, w)` refutes `decWit y` at length `n`.
  faithful : ∀ (n y : Nat) (x w : Word),
    RefutesWitness evalWit n (decWit y) x w = true →
    evalQFPure (PV1BoundedArithmetic.consEnv (encPair x w)
      (PV1BoundedArithmetic.consEnv y (fun _ => encLen n))) target = false

/-- Direct syntactic `PV₁` extraction bridge: any literal `PV1KPTProof false [] [] [] F.target`
(from `PNP.KPTStudentTeacherCore`) yields a fixed constant `k` and a `k`-round `PV₁` Student
strategy compiled to `BMPolyTimeFn` that wins against every `k`-tuple of counterexamples. -/
theorem pv1_kptProof_extracts_sat_student {evalWit : Word → Word}
    (F : PV1SatCircuitFormula evalWit)
    (π : PV1KPTProof false [] [] [] F.target) :
    ∃ (k : Nat) (S : PV1StudentStrategy false 1 k),
      (∀ (n : Nat) (zs : Fin k → Nat),
        S.WinsOnTuple PV1BoundedArithmetic.defaultOracleFamily (fun _ => F.encLen n) F.target zs) ∧
      (∀ i : Fin k, BMPolyTimeFn (fun w =>
        natToBits (PV1BoundedArithmetic.evalPV1Pure (S.roundFunc i) (decodeNatVec w)))) ∧
      (∀ (n : Nat) (T : List Nat → Nat → Nat),
        ∃ (i : Fin k) (y z : Nat),
          S.runAdaptive PV1BoundedArithmetic.defaultOracleFamily (fun _ => F.encLen n) F.target T [] =
            some (i, y) ∧
          evalQFPure (PV1BoundedArithmetic.consEnv z
            (PV1BoundedArithmetic.consEnv y (fun _ => F.encLen n))) F.target = true) := by
  obtain ⟨k, S, hWin, hAdapt, hBM⟩ := kpt_pv1_extracts_bm_student π
  exact ⟨k, S, fun n zs => hWin (fun _ => F.encLen n) zs, hBM,
    fun n T => hAdapt (fun _ => F.encLen n) T⟩

/-- Direct syntactic `S¹₂(Π₁ᵇ)` KPT bridge (`BoundedArithmeticCollapseKPT.S12KPTProof`):
any literal `S12KPTProof [] [.exB bd1 (.allB bd2 φ)]` (`φ ∈ Σ₀ᵇ`) yields a fixed constant `K ≥ 1`
and a clocked `BinaryMachine` `BMPolyTimeFn` Student strategy winning in `< K` rounds. -/
theorem s12_kptProof_extracts_bm_student {bd1 : PV1BoundedArithmetic.PV1Term false 1}
    {bd2 : PV1BoundedArithmetic.PV1Term false 2} {φ : BussS12Witnessing.BussForm 3}
    (h0 : BussS12Witnessing.IsSigma0b φ = true)
    (hprf : S12KPTProof [] [.exB bd1 (.allB bd2 φ)]) :
    ∃ (K : Nat) (stepFn : PV1BoundedArithmetic.PV1Func false 2) (g : Word → Word),
      1 ≤ K ∧ BMPolyTimeFn g ∧
      (∀ hist x : Nat, HeytingRefutationLattice.bitsToNat
          (g (natToBits (BussS12Witnessing.pairNat hist x))) =
        PV1BoundedArithmetic.evalPV1Pure stepFn (PV1BoundedArithmetic.vec2 hist x)) ∧
      (∀ (x : Nat) (T : List (Nat × Nat) → Nat → Nat),
        IsHonestCoNPTeacher bd1 bd2 φ x T →
        let y := (runKPTStudentRec stepFn bd2 φ T x K []).1
        y ≤ evalTermPure (fun _ => x) bd1 ∧
        ∀ z : Nat, z ≤ evalTermPure (PV1BoundedArithmetic.consEnv y (fun _ => x)) bd2 →
          BussS12Witnessing.Sat
            (PV1BoundedArithmetic.consEnv z (PV1BoundedArithmetic.consEnv y (fun _ => x))) φ) := by
  obtain ⟨K, stepFn, g, hK, hbm, hEq, _, hHonest⟩ := s12_kpt_student_witnessing h0 hprf
  exact ⟨K, stepFn, g, hK, hbm, hEq, hHonest⟩

/-- Direct syntactic `S²₂` witnessing bridge (`BoundedArithmeticCollapseWitnessing.S22Proof`):
any literal `S22Proof [] [.exB bd1 (.allB bd2 φ)]` (`φ ∈ Σ₀ᵇ`) constructively extracts an
`FPNPFunc` (`OraclePV1Func 1`) circuit-witness finder making polynomially many `NP` oracle queries
(`oracleQueriesOPV1 f ≤ queryPolyOPV1 f`) and producing a sound witness on every input `x`. -/
theorem s22_proof_extracts_fpNP_circuit_witnesser {bd1 : PV1BoundedArithmetic.PV1Term false 1}
    {bd2 : PV1BoundedArithmetic.PV1Term false 2} {φ : BussS12Witnessing.BussForm 3}
    (h0 : BussS12Witnessing.IsSigma0b φ = true)
    (hprf : S22Proof [] [.exB bd1 (.allB bd2 φ)]) :
    ∃ f : FPNPFunc,
      (∀ x : Nat,
        evalFPNP f x ≤ evalTermPure (fun _ => x) bd1 ∧
        ∀ z : Nat, z ≤ evalTermPure (PV1BoundedArithmetic.consEnv (evalFPNP f x) (fun _ => x)) bd2 →
          BussS12Witnessing.Sat
            (PV1BoundedArithmetic.consEnv z (PV1BoundedArithmetic.consEnv (evalFPNP f x) (fun _ => x)))
            φ) ∧
      (∀ x : Nat, oracleQueriesOPV1 f (fun _ => x) ≤ (queryPolyOPV1 f).eval (PV1BoundedArithmetic.bitLen x)) ∧
      (∀ x : Nat, PV1BoundedArithmetic.bitLen (evalFPNP f x) ≤
        (lenPolyOPV1 f).eval (PV1BoundedArithmetic.bitLen x)) :=
  s22_sigma2b_witnessing_fpNP h0 hprf

end PNP.CookKrajicekKPTAdvice


