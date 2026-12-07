/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Book81BoundedQueryPSpaceCore
import PNP.Book81NPQueryAndPHInclusionCore
import PNP.Book81PositiveRelAndSharpnessTheorem
import PNP.Book81PositiveRelCore
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Book (1981) Nondeterministic Positive Relativization and Five-Bridge Atlas

This module completes our formalization of Ronald V. Book, *"Bounded query machines: On `NP` and
`PSPACE`"*, *Theoretical Computer Science* **15**(1):27–39 (July 1981),
`doi:10.1016/0304-3975(81)90061-x`, by proving the full bidirectional nondeterministic
positive-relativization theorem over `BQMachine` and connecting the five-file development to five
live public modules of the repository.

## Nondeterministic Positive Relativization

- **Transcript consistency (`transcriptMachine`, `consistentLang`):** given `u = pairWord x trCode`,
  an oracle-free nondeterministic polynomial-space machine verifies whether `M` has an accepting
  space-bounded computation on `x` whose query-answer pairs match `trCode` (`consistentLang_inPSPACE0`,
  `consistentLang_complete`, `consistentLang_sound`).
- **Forward half (`book81_npquery_subset_np_of_np_eq_pspace`):** assuming `NP = PSPACE`, an `InNP A`
  verifier `npSimVerifierProg` unpacks a guessed pair `(trCode, w2)`, checks `validTranscript A trCode`
  directly against oracle `A`, verifies `|w2| ≤ cV * (|pairWord x trCode| + 1)^kV`, and runs the
  query-stripped `NP0` verifier for `consistentLang` in polynomial time.
- **Flagship equivalence (`book81_NP_eq_PSPACE_iff_all_oracle_NP_eq_NPQUERY`):**
  `(∀ L, InNP0 L ↔ InPSPACE0 L) ↔ (∀ A L, InNP A L ↔ InNPBQ A L)`.

## Five Bridges to Public Modules

1. **Finite automata (`PNP.FiniteAutomata`):** for every finite word list, one concrete `BQMachine`
   (`compileMachine 3 (memberProg words)`) decides membership in linear time with an empty query
   transcript under every oracle (`finiteList_zeroQuery_decider`), placing `decideWord words` in
   `P(A) ⊆ PQUERY(A) ⊆ NPQUERY(A) ⊆ PSPACE(A)` (`finiteAutomata_zeroQuery_bridge`), while the
   separating language `existsLang A` is not of this form (`separating_language_not_finiteList`).
2. **Computable Peano proofs (`PNP.ComputablePeanoProof`):** bounded prefixes of `natToBits`-encoded
   Peano falsum-proof codes lie in `P(A) ⊆ NP(A) ⊆ NPQUERY(A)` next to the primitive-recursive proof
   predicate (`computablePeanoProof_npquery_bridge`).
3. **Alternating time and space (`PNP.CKSAPTimeEqPSPACETheorem`):** the least-significant-first bit
   codecs coincide (`cks_bitsOf_eq_natToBits`, `cks_bitsVal_eq_bitsToNat`), placing empty-oracle
   collapse and relativized Savitch next to `aptime_pspace_simulations` (`book81_cks_bridge`).
4. **Self-reducible `PSPACE` (`PNP.SelfReduciblePSPACE`):** prenex `QBF` codes are `pairWord` codes
   (`encodeQBF_eq_pairWord`, `unpairWord_encodeQBF`), and finite `QBF` sample languages lie in `P(A)`
   next to `passesQBFLocalTests_iff_correct` (`book81_selfReduciblePSPACE_bridge`).
5. **Grand barrier synthesis (`PNP.GrandBarrierSynthesis`):** `book81_grand_atlas` combines all
   inclusions, the empty-oracle collapse, the single-oracle separation chain, both full bidirectional
   positive relativizations, sharpness, zero-query automata, and three constructive barrier conjuncts.

## Scope

- **Machine model.** All bounded-query classes are defined over the concrete register machine
  `BQMachine` of `PNP.Book81BoundedQueryPSpaceCore`; equivalence with multi-tape oracle Turing
  machines is not proved here.
- **Bridges 3 and 4.** The `PSPACE` of `PNP.CKSAPTimeEqPSPACETheorem` is defined over a tape model
  and is not proved equal to `InPSPACE0`. No `BQMachine` evaluating all quantified Boolean formulas
  is built, so `InPSPACE0 qbfWord` appears only as a hypothesis.
-/

set_option autoImplicit false

namespace PNP.BoundedQueryPSpaceBook81Atlas

open PNP.Book81BoundedQueryPSpaceCore
open PNP.Book81NPQueryAndPHInclusionCore
open PNP.Book81PositiveRelAndSharpnessTheorem
open PNP.Book81PositiveRelCore


/-! ## Nondeterministic Transcript Verification (`NP = PSPACE ↔ ∀ A, NP(A) = NPQUERY(A)`) -/

/-- Self-delimiting encoding of a query transcript `List (Word × Bool)`. -/
def encodeTranscript : List (Word × Bool) → Word
  | [] => []
  | (q, b) :: rest => pairWord (pairWord q [b]) (encodeTranscript rest)

/-- Bit-length bound on `encodeTranscript tr` when every query has length `≤ S`. -/
theorem encodeTranscript_length_le {tr : List (Word × Bool)} {S : Nat}
    (hS : ∀ p ∈ tr, p.1.length ≤ S) :
    (encodeTranscript tr).length ≤ tr.length * (4 * S + 5) := by
  induction tr with
  | nil => simp [encodeTranscript]
  | cons p rest ih =>
      rcases p with ⟨q, b⟩
      have hq : q.length ≤ S := hS (q, b) (List.mem_cons_self ..)
      have hrest := ih (fun x hx => hS x (List.mem_cons_of_mem _ hx))
      simp only [encodeTranscript, pairWord_length, List.length_cons, List.length_nil]
      have hmul : (rest.length + 1) * (4 * S + 5) = rest.length * (4 * S + 5) + (4 * S + 5) := Nat.succ_mul _ _
      omega

/-- Fuel-bounded helper for `validTranscript`. -/
def validTranscriptGo (A : Oracle) : Nat → Word → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, hd :: tl =>
      match unpairWord (hd :: tl) with
      | none => false
      | some (entry, rest) =>
          match unpairWord entry with
          | none => false
          | some (q, bWord) => (bWord == [A q]) && validTranscriptGo A fuel rest

/-- `validTranscriptGo` is independent of excess fuel once `w.length ≤ fuel`. -/
theorem validTranscriptGo_eq (A : Oracle) :
    ∀ (f1 f2 : Nat) (w : Word), w.length ≤ f1 → w.length ≤ f2 →
      validTranscriptGo A f1 w = validTranscriptGo A f2 w := by
  intro f1
  induction f1 with
  | zero =>
      intro f2 w h1 _
      cases w with
      | nil => cases f2 <;> rfl
      | cons _ _ => simp at h1
  | succ f1 ih =>
      intro f2 w h1 h2
      cases w with
      | nil => cases f2 <;> rfl
      | cons hd tl =>
          cases f2 with
          | zero => simp at h2
          | succ f2 =>
              simp only [validTranscriptGo]
              cases hu : unpairWord (hd :: tl) with
              | none => rfl
              | some p =>
                  rcases p with ⟨entry, rest⟩; dsimp only
                  have hsum := unpairWord_length_sum hu; simp only [List.length_cons] at hsum h1 h2
                  cases unpairWord entry with
                  | none => rfl
                  | some p2 =>
                      simp only [ih f2 rest (by omega) (by omega)]

/-- Predicate checking that every `(q, [b])` entry unpacked from `trCode` satisfies `A q = b`. -/
def validTranscript (A : Oracle) (w : Word) : Bool := validTranscriptGo A w.length w

/-- Unfolding equation for `validTranscript A` on a non-empty word. -/
theorem validTranscript_cons (A : Oracle) (hd : Bool) (tl : Word) :
    validTranscript A (hd :: tl) =
      match unpairWord (hd :: tl) with
      | none => false
      | some (entry, rest) =>
          match unpairWord entry with
          | none => false
          | some (q, bWord) => (bWord == [A q]) && validTranscript A rest := by
  simp only [validTranscript, List.length_cons, validTranscriptGo]
  cases hu : unpairWord (hd :: tl) with
  | none => rfl
  | some p =>
      rcases p with ⟨entry, rest⟩; dsimp only
      have hsum := unpairWord_length_sum hu; simp only [List.length_cons] at hsum
      cases unpairWord entry with
      | none => rfl
      | some p2 =>
          simp only [validTranscriptGo_eq A tl.length rest.length rest (by omega) le_rfl]

/-- Every sound transcript satisfies `validTranscript A (encodeTranscript tr) = true`. -/
theorem validTranscript_encodeTranscript {A : Oracle} {tr : List (Word × Bool)}
    (hA : ∀ p ∈ tr, A p.1 = p.2) : validTranscript A (encodeTranscript tr) = true := by
  induction tr with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨q, b⟩
      have hq : A q = b := hA (q, b) (List.mem_cons_self ..)
      have hrest := ih (fun x hx => hA x (List.mem_cons_of_mem _ hx))
      have hne : encodeTranscript ((q, b) :: rest) ≠ [] := by
        intro h; have := congrArg List.length h; simp [encodeTranscript] at this
      cases hw : encodeTranscript ((q, b) :: rest) with
      | nil => exact absurd hw hne
      | cons hd tl =>
          rw [validTranscript_cons]
          have hunp : unpairWord (hd :: tl) = some (pairWord q [b], encodeTranscript rest) := by
            rw [← hw]; exact unpairWord_pairWord _ _
          simp only [hunp, unpairWord_pairWord, hq, beq_self_eq_true, Bool.true_and, hrest]

/-- Unpacking one step of a valid transcript preserves validity on the tail and guarantees `A q = b`. -/
theorem validTranscript_step {A : Oracle} {trCode entry rest q bWord : Word}
    (hv : validTranscript A trCode = true)
    (h1 : unpairWord trCode = some (entry, rest))
    (h2 : unpairWord entry = some (q, bWord)) :
    bWord = [A q] ∧ validTranscript A rest = true := by
  cases trCode with
  | nil => simp [unpairWord, parseUnary] at h1
  | cons hd tl =>
      rw [validTranscript_cons] at hv
      simp only [h1, h2, Bool.and_eq_true, beq_iff_eq] at hv
      exact hv

/-- Helper tail of `transStepAtPC` `.query`: checks `getReg r 13` is `[true]` or `[false]`,
clears regs `13` and `7`, and sets reg `2` to `tgt` or `pc1` (halting `false` otherwise). -/
def transQueryTailProg (tgt pc1 : Nat) : SProg :=
  .ifHead 13
    (seqList [.instr (.drop 13), .ifEmpty 13 (seqList [.instr (.clear 7),
        constUnaryProg tgt 2]) (.instr (.halt false))])
    (.ifEmpty 13 (.instr (.halt false))
      (seqList [.instr (.drop 13), .ifEmpty 13 (seqList [.instr (.clear 7),
          constUnaryProg pc1 2]) (.instr (.halt false))]))

/-- Single-instruction step of the nondeterministic transcript-verification machine at `pc`.
Non-`.nondet` instructions execute deterministically (clearing reg `5`); `.nondet tgt` writes
`[true]` into reg `5`, `1^tgt` into reg `6`, and `1^(pc + 1)` into reg `2`. -/
def transStepAtPC (M : BQMachine) (pc : Nat) : SProg :=
  match M.code[pc]? with
  | none => .instr (.halt false)
  | some (.halt b) => .instr (.halt b)
  | some (.nondet tgt) => seqList [setBoolProg 5 true, constUnaryProg tgt 6, constUnaryProg (pc + 1) 2]
  | some (.query qReg tgt) =>
      seqList [
        .instr (.unpair 3 10 11 7),
        .ifHead 7 (seqList [
          .instr (.unpair 10 12 13 7),
          .ifHead 7 (seqList [
            .instr (.eq (22 + qReg) 12 7),
            .ifHead 7 (seqList [
              .instr (.copy 11 3),
              .instr (.clear 10), .instr (.clear 11), .instr (.clear 12),
              transQueryTailProg tgt (pc + 1)
            ]) (.instr (.halt false))
          ]) (.instr (.halt false))
        ]) (.instr (.halt false))
      ]
  | some i => simCommonInstrProg M pc i

/-- Deterministic step body of `transcriptMachine`: clear `isNondet` (reg `5`) and dispatch on `pc` (reg `2`). -/
def transStepBody (M : BQMachine) : SProg :=
  .seq (.instr (.clear 5)) (dispatchPCGo 2 (transStepAtPC M) (.instr (.halt false)) 0 M.code.length)

/-- Prologue of `transcriptMachine`: unpack `u = pairWord x trCode`, compute `S = cS * (|x|+1)^kS`,
load `x` into `M`'s reg `0` (reg `22`), and check `|x| ≤ S`. -/
def transPrologue (M : BQMachine) (cS kS : Nat) : SProg :=
  seqList [.instr (.unpair 0 14 3 7), .ifHead 7 .skip (.instr (.halt false)),
    .instr (.clear 0), .instr (.clear 7), simInitTailProg M cS kS]

/-- Six-instruction tail appended after `transStepBody`: loops back to `offLoop` directly when
`isNondet = []`, or branches nondeterministically between `pc + 1` (already in reg `2`) and
`tgt` (in reg `6`) when `isNondet = [true]`. -/
def transNondetTail (offLoop offTail : Nat) : List Instr :=
  [.jtrue 5 (offTail + 2), .jmp offLoop, .nondet (offTail + 4), .jmp offLoop, .copy 6 2, .jmp offLoop]

/-- Instruction offset where the main simulation loop of `transcriptMachine` begins. -/
def transLoopOff (M : BQMachine) (cS kS : Nat) : Nat := (compile 0 (transPrologue M cS kS)).length

/-- Instruction offset where `transNondetTail` begins in `transcriptMachine`. -/
def transTailOff (M : BQMachine) (cS kS : Nat) : Nat :=
  transLoopOff M cS kS + (compile (transLoopOff M cS kS) (transStepBody M)).length

/-- Concrete nondeterministic oracle-free `BQMachine` deciding transcript consistency for `M`. -/
def transcriptMachine (M : BQMachine) (cS kS : Nat) : BQMachine :=
  let offLoop := transLoopOff M cS kS
  let offTail := transTailOff M cS kS
  ⟨22 + M.numRegs, compile 0 (transPrologue M cS kS) ++ compile offLoop (transStepBody M) ++
    transNondetTail offLoop offTail⟩

/-- `ValidDet` for `transStepAtPC`. -/
theorem validDet_transStepAtPC {M : BQMachine} (hwf : M.WellFormed) (pc : Nat) :
    ValidDet (22 + M.numRegs) (transStepAtPC M pc) := by
  unfold transStepAtPC
  cases hi : M.code[pc]? with
  | none => exact ⟨trivial, Or.inr ⟨false, rfl⟩⟩
  | some i =>
      have hrb := hwf.2.1 i (List.mem_of_getElem? hi)
      cases i with
      | halt b => exact ⟨trivial, Or.inr ⟨b, rfl⟩⟩
      | nondet tgt => exact ⟨validDet_setBoolProg (by omega) true, validDet_constUnaryProg (by omega),
          validDet_constUnaryProg (by omega)⟩
      | query qReg tgt =>
          dsimp [Instr.regsBelow] at hrb
          refine ⟨⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩, by omega,
            ⟨⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩, by omega,
              ⟨⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩, by omega,
                ⟨⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
                  ⟨by show 10 < 22 + M.numRegs; omega, Or.inl rfl⟩,
                  ⟨by show 11 < 22 + M.numRegs; omega, Or.inl rfl⟩,
                  ⟨by show 12 < 22 + M.numRegs; omega, Or.inl rfl⟩,
                  ⟨by omega,
                    ⟨⟨by show 13 < 22 + M.numRegs; omega, Or.inl rfl⟩, by omega,
                      ⟨⟨by show 7 < 22 + M.numRegs; omega, Or.inl rfl⟩, validDet_constUnaryProg (by omega)⟩,
                      ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩,
                    ⟨by omega, ⟨trivial, Or.inr ⟨false, rfl⟩⟩,
                      ⟨⟨by show 13 < 22 + M.numRegs; omega, Or.inl rfl⟩, by omega,
                        ⟨⟨by show 7 < 22 + M.numRegs; omega, Or.inl rfl⟩, validDet_constUnaryProg (by omega)⟩,
                        ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩⟩⟩⟩,
                ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩,
              ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩,
            ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩
      | _ => exact validDet_simCommonInstrProg hrb (by simp) (by simp) (by simp)

/-- `ValidDet` for `transStepBody`. -/
theorem validDet_transStepBody {M : BQMachine} (hwf : M.WellFormed) :
    ValidDet (22 + M.numRegs) (transStepBody M) :=
  ⟨⟨by show 5 < 22 + M.numRegs; omega, Or.inl rfl⟩,
    validDet_dispatchPCGo (onBad := .instr (.halt false)) (by omega) ⟨trivial, Or.inr ⟨false, rfl⟩⟩
      0 M.code.length (fun k _ _ => validDet_transStepAtPC hwf k)⟩

/-- `ValidDet` for `transPrologue`. -/
theorem validDet_transPrologue {M : BQMachine} (hwf : M.WellFormed) (cS kS : Nat) :
    ValidDet (22 + M.numRegs) (transPrologue M cS kS) :=
  ⟨⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩, ⟨by omega, trivial, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩,
   ⟨by show 0 < 22 + M.numRegs; omega, Or.inl rfl⟩, ⟨by show 7 < 22 + M.numRegs; omega, Or.inl rfl⟩,
   validDet_simInitTailProg hwf cS kS⟩

/-- `transcriptMachine M cS kS` is well-formed whenever `M` is well-formed. -/
theorem transcriptMachine_wellFormed {M : BQMachine} (hwf : M.WellFormed) (cS kS : Nat) :
    (transcriptMachine M cS kS).WellFormed := by
  have hVp := compile_wellScoped (22 + M.numRegs) 0 _ (validDet_wellScoped (validDet_transPrologue hwf cS kS))
  have hVb := compile_wellScoped (22 +
      M.numRegs) (transLoopOff M cS kS) _ (validDet_wellScoped (validDet_transStepBody hwf))
  have hlen : (transcriptMachine M cS kS).code.length = transTailOff M cS kS + 6 := by
    simp [transcriptMachine, transTailOff, transLoopOff, transNondetTail]; omega
  refine ⟨by dsimp [transcriptMachine]; omega, ?_, ?_⟩
  · intro i hi
    simp only [transcriptMachine, List.mem_append] at hi
    rcases hi with (hp | hb) | ht
    · exact hVp.1 i hp
    · exact hVb.1 i hb
    · simp only [transNondetTail, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp [transcriptMachine, Instr.regsBelow]; try omega)
  · intro i hi
    rw [hlen]
    simp only [transcriptMachine, List.mem_append] at hi
    rcases hi with (hp | hb) | ht
    · exact Instr.jumpsLe_mono (by dsimp [transTailOff, transLoopOff]; omega) (hVp.2 i hp)
    · exact Instr.jumpsLe_mono (by dsimp [transTailOff]; omega) (hVb.2 i hb)
    · simp only [transNondetTail, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp [Instr.jumpsLe, transTailOff, transLoopOff]; try omega)


/-- Loop invariant for `transcriptMachine` at configuration `c` and remaining transcript `trCode`. -/
structure TransInv (M : BQMachine) (S : Nat) (c : Cfg) (trCode : Word) (regs : List Word) : Prop where
  core : SimCoreInv M S c regs
  h0 : getReg regs 0 = []
  h3 : getReg regs 3 = trCode
  h4 : getReg regs 4 = []
  h5len : (getReg regs 5).length ≤ 1
  h6len : (getReg regs 6).length ≤ M.code.length

/-- Register-file length projection from `TransInv`. -/
theorem TransInv.hlen {M : BQMachine} {S : Nat} {c : Cfg} {trCode : Word} {regs : List Word}
    (h : TransInv M S c trCode regs) : regs.length = 22 + M.numRegs := h.core.hlen

/-- Space-bound projection from `TransInv`. -/
theorem TransInv.hspace {M : BQMachine} {S : Nat} {c : Cfg} {trCode : Word} {regs : List Word}
    (h : TransInv M S c trCode regs) : c.space ≤ S := h.core.hspace

/-- Space upper bound implied by `TransInv`. -/
theorem TransInv.space_le {M : BQMachine} {S : Nat} {c : Cfg} {trCode : Word} {regs : List Word}
    (h : TransInv M S c trCode regs) :
    regsSpace regs ≤ 2 * S + 2 * M.code.length + trCode.length + 1 := by
  have hc := h.core.space_le; rw [h.h0, h.h3, h.h4] at hc
  have := h.h5len; have := h.h6len; simp only [List.length_nil] at hc; omega

/-- Helper: updating only register `2` preserves `TransInv`. -/
theorem TransInv.step_pc_only {M : BQMachine} {S : Nat} {c : Cfg} {trCode : Word} {regs : List Word}
    (h : TransInv M S c trCode regs) {pc' : Nat} (hpc' : pc' ≤ M.code.length)
    {regs' : List Word} (hlen' : regs'.length = 22 + M.numRegs)
    (h2' : getReg regs' 2 = List.replicate pc' true)
    (hoth : ∀ r, r ≠ 2 → getReg regs' r = getReg regs r) :
    TransInv M S ⟨pc', c.regs⟩ trCode regs' :=
  ⟨⟨hlen', by rw [hoth 1 (by omega), h.core.h1], h2',
    fun r h1 h2 => by rw [hoth r (by omega), h.core.hclr r h1 h2],
    fun j hj => by rw [hoth (22 + j) (by omega), h.core.hmatch j hj], hpc', h.core.hclen, h.core.hspace⟩,
   by rw [hoth 0 (by omega), h.h0], by rw [hoth 3 (by omega), h.h3], by rw [hoth 4 (by omega), h.h4],
   by rw [hoth 5 (by omega)]; exact h.h5len, by rw [hoth 6 (by omega)]; exact h.h6len⟩

/-- Outcome of one deterministic step-body execution in `transcriptMachine`. -/
inductive TransStepOut where
  | halt (b : Bool)
  | det (c' : Cfg) (trCode' : Word)
  | nondet (pc1 pc2 : Nat)

/-- Pure single-step specification of `transStepBody M` on `(c, trCode)` within space `S`. -/
def transStepNext (M : BQMachine) (S : Nat) (c : Cfg) (trCode : Word) : TransStepOut :=
  match M.code[c.pc]? with
  | none => .halt false
  | some (.halt b) => .halt b
  | some (.jmp tgt) => .det ⟨tgt, c.regs⟩ trCode
  | some (.jz r tgt) => .det ⟨if (getReg c.regs r).isEmpty then tgt else c.pc + 1, c.regs⟩ trCode
  | some (.jtrue r tgt) =>
      .det ⟨match getReg c.regs r with | true :: _ => tgt | _ => c.pc + 1, c.regs⟩ trCode
  | some (.nondet tgt) => .nondet (c.pc + 1) tgt
  | some (.query qReg tgt) =>
      match unpairWord trCode with
      | none => .halt false
      | some (entry, rest) =>
          match unpairWord entry with
          | none => .halt false
          | some (q, bWord) =>
              if getReg c.regs qReg == q then
                match bWord with
                | [true] => .det ⟨tgt, c.regs⟩ rest
                | [false] => .det ⟨c.pc + 1, c.regs⟩ rest
                | _ => .halt false
              else .halt false
  | some i =>
      let regs' := (execStraight i c.regs).1
      if regsSpace regs' ≤ S then .det ⟨c.pc + 1, regs'⟩ trCode else .halt false

/-- Exact `EvalSProg` specification of `transQueryTailProg tgt pc1`. -/
theorem evalSProg_transQueryTail {M : BQMachine} {S : Nat} {c : Cfg} {rest bWord : Word}
    {r7 : List Word} {tgt pc1 : Nat} (hlt : pc1 ≤ M.code.length) (hjl : tgt ≤ M.code.length)
    (hlen7 : r7.length = 22 + M.numRegs) (h0 : getReg r7 0 = []) (h1 : getReg r7 1 = List.replicate S true)
    (h3 : getReg r7 3 = rest) (h4 : getReg r7 4 = []) (h5 : getReg r7 5 = []) (h6 : (getReg r7 6).length ≤
        M.code.length)
    (h13 : getReg r7 13 = bWord)
    (hclr : ∀ k, 7 ≤ k → k < 22 → k ≠ 7 → k ≠ 13 → getReg r7 k = [])
    (hmatch : ∀ j, j < M.numRegs → getReg r7 (22 + j) = c.regs.getD j [])
    (hclen : c.regs.length = M.numRegs) (hspace : c.space ≤ S) :
    match bWord with
    | [true] => ∃ r10 t s, TransInv M S ⟨tgt, c.regs⟩ rest r10 ∧ getReg r10 5 = [] ∧
        s ≤ regsSpace r7 + M.code.length + 4 ∧
        EvalSProg emptyOracle (transQueryTailProg tgt pc1) r7 (.cont r10 t s [])
    | [false] => ∃ r10 t s, TransInv M S ⟨pc1, c.regs⟩ rest r10 ∧ getReg r10 5 = [] ∧
        s ≤ regsSpace r7 + M.code.length + 4 ∧
        EvalSProg emptyOracle (transQueryTailProg tgt pc1) r7 (.cont r10 t s [])
    | _ => ∃ t s, s ≤ regsSpace r7 ∧ EvalSProg emptyOracle (transQueryTailProg tgt pc1) r7 (.halted false t s []) := by
  have mkCont : ∀ (b0 : Bool) (pc' : Nat), bWord = [b0] → pc' ≤ M.code.length →
      (if b0 then pc' = tgt else pc' = pc1) →
      ∃ r10 t s, TransInv M S ⟨pc', c.regs⟩ rest r10 ∧ getReg r10 5 = [] ∧
        s ≤ regsSpace r7 + M.code.length + 4 ∧
        EvalSProg emptyOracle (transQueryTailProg tgt pc1) r7 (.cont r10 t s []) := fun b0 pc' hbW hpc' hEq => by
    let r8 := setReg r7 13 []; let r9 := setReg r8 7 []
    have hdrop : EvalSProg emptyOracle (.instr (.drop 13)) r7 (.cont r8 1 (max (regsSpace r7) (regsSpace r8)) []) := by
      simpa [execStraight, h13, hbW, r8] using EvalSProg.straight (A := emptyOracle) (i := .drop 13) rfl r7
    have hsp8 : regsSpace r8 ≤ regsSpace r7 := regsSpace_setReg_le_of_le r7 13 [] (by simp)
    have h13_8 : getReg r8 13 = [] := getReg_setReg_self (by omega) []
    have hclr7 : EvalSProg emptyOracle (.instr (.clear 7)) r8 (.cont r9 1 (max (regsSpace r8) (regsSpace r9)) []) := by
      simpa [execStraight, r9] using EvalSProg.straight (A := emptyOracle) (i := .clear 7) rfl r8
    have hsp9 : regsSpace r9 ≤ regsSpace r8 := regsSpace_setReg_le_of_le r8 7 [] (by simp)
    obtain ⟨t10, s10, -, hs10, hev10⟩ := evalSProg_constUnaryProg emptyOracle pc' 2 r9 (by simp [r9, r8, hlen7]; omega)
    let r10 := setReg r9 2 (List.replicate pc' true)
    have hget10 : ∀ k, k ≠ 2 → k ≠ 7 → k ≠ 13 → getReg r10 k = getReg r7 k := fun k hk2 hk7 hk13 => by
      dsimp only [r10, r9, r8]
      rw [getReg_setReg_ne (Ne.symm hk2), getReg_setReg_ne (Ne.symm hk7), getReg_setReg_ne (Ne.symm hk13)]
    have h5_10 : getReg r10 5 = [] := by rw [hget10 5 (by omega) (by omega) (by omega), h5]
    have hInv' : TransInv M S ⟨pc', c.regs⟩ rest r10 :=
      ⟨⟨by simp [r10, r9, r8, hlen7], by rw [hget10 1 (by omega) (by omega) (by omega), h1],
        getReg_setReg_self (by simp [r9, r8, hlen7]; omega) _,
        fun k hk1 hk2 => by
          by_cases h7k : k = 7
          · subst h7k; rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by simp [r8, hlen7]; omega) []
          · by_cases h13k : k = 13
            · subst h13k; rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h13_8]
            · rw [hget10 k (by omega) h7k h13k, hclr k hk1 hk2 h7k h13k],
        fun j hj => by rw [hget10 (22 + j) (by omega) (by omega) (by omega), hmatch j hj], hpc', hclen, hspace⟩,
       by rw [hget10 0 (by omega) (by omega) (by omega), h0],
       by rw [hget10 3 (by omega) (by omega) (by omega), h3],
       by rw [hget10 4 (by omega) (by omega) (by omega), h4],
       by rw [h5_10]; simp, by rw [hget10 6 (by omega) (by omega) (by omega)]; exact h6⟩
    have hsp10 : regsSpace r10 ≤ regsSpace r9 + pc' := by
      simpa [r10] using regsSpace_setReg_le r9 2 (List.replicate pc' true)
    cases b0 with
    | true =>
        simp only [↓reduceIte] at hEq; subst hEq
        refine ⟨r10, _, _, hInv', h5_10, ?_, EvalSProg.ifHead_true_cont (by rw [h13, hbW])
          (hdrop.seq_cont (EvalSProg.ifEmpty_nil_cont h13_8 (hclr7.seq_cont hev10)))⟩
        repeat apply max_le; all_goals omega
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq
        refine ⟨r10, _, _, hInv', h5_10, ?_, EvalSProg.ifHead_false_cont (by intro rr; rw [h13, hbW]; simp)
          (EvalSProg.ifEmpty_cons_cont (by rw [h13, hbW]; simp)
            (hdrop.seq_cont (EvalSProg.ifEmpty_nil_cont h13_8 (hclr7.seq_cont hev10))))⟩
        repeat apply max_le; all_goals omega
  cases hbW : bWord with
  | nil =>
      refine ⟨_, _, ?_, EvalSProg.ifHead_false_halt (by intro rr; rw [h13, hbW]; simp)
        (EvalSProg.ifEmpty_nil_halt (by rw [h13, hbW]) (EvalSProg.halt emptyOracle false r7))⟩
      repeat apply max_le; all_goals omega
  | cons b0 bs0 =>
      cases bs0 with
      | nil =>
          cases b0 with
          | true => exact mkCont true tgt hbW hjl rfl
          | false => exact mkCont false pc1 hbW hlt rfl
      | cons b1 bs1 =>
          let r8 := setReg r7 13 (b1 :: bs1)
          have hdrop : EvalSProg emptyOracle (.instr (.drop 13)) r7
              (.cont r8 1 (max (regsSpace r7) (regsSpace r8)) []) :=
              by
            simpa [execStraight, h13, hbW, r8] using EvalSProg.straight (A := emptyOracle) (i := .drop 13) rfl r7
          have hsp8 : regsSpace r8 ≤ regsSpace r7 := regsSpace_setReg_le_of_le r7 13 _ (by rw [h13, hbW]; simp)
          have h13_8 : getReg r8 13 = b1 :: bs1 := getReg_setReg_self (by omega) _
          cases b0 with
          | true =>
              refine ⟨_, _, ?_, EvalSProg.ifHead_true_halt (by rw [h13, hbW])
                (hdrop.seq_halt (EvalSProg.ifEmpty_cons_halt (by rw [h13_8]; simp)
                    (EvalSProg.halt emptyOracle false r8)))⟩
              repeat apply max_le; all_goals omega
          | false =>
              refine ⟨_, _, ?_, EvalSProg.ifHead_false_halt (by intro rr; rw [h13, hbW]; simp)
                (EvalSProg.ifEmpty_cons_halt (by rw [h13, hbW]; simp)
                  (hdrop.seq_halt (EvalSProg.ifEmpty_cons_halt (by rw [h13_8]; simp)
                      (EvalSProg.halt emptyOracle false r8))))⟩
              repeat apply max_le; all_goals omega

/-- Helper for the `.query` branch of `evalSProg_transStepBody_spec`. -/
theorem evalSProg_transStepBody_query {M : BQMachine} (hwf : M.WellFormed)
    {S : Nat} {c : Cfg} {trCode : Word} {regs : List Word}
    (hInv : TransInv M S c trCode regs) {qReg tgt : Nat}
    (hlt : c.pc < M.code.length) (hi : M.code[c.pc]? = some (.query qReg tgt)) :
    let B := 2 * S + 2 * M.code.length + trCode.length + 1
    match transStepNext M S c trCode with
    | .halt b => ∃ t s, s ≤ 16 * B + 2 * M.code.length + 20 ∧
        EvalSProg emptyOracle (transStepBody M) regs (.halted b t s [])
    | .det c' trCode' => ∃ regs' t s, TransInv M S c' trCode' regs' ∧ getReg regs' 5 = [] ∧
        trCode'.length ≤ trCode.length ∧ s ≤ 16 * B + 2 * M.code.length + 20 ∧
        EvalSProg emptyOracle (transStepBody M) regs (.cont regs' t s [])
    | .nondet pc1 pc2 => ∃ regs' t s, TransInv M S ⟨pc1, c.regs⟩ trCode regs' ∧
        getReg regs' 5 = [true] ∧ getReg regs' 6 = List.replicate pc2 true ∧ pc2 ≤ M.code.length ∧
        s ≤ 16 * B + 2 * M.code.length + 20 ∧
        EvalSProg emptyOracle (transStepBody M) regs (.cont regs' t s []) := by
  intro B
  have hB : regsSpace regs ≤ B := hInv.space_le
  have hrb : qReg < M.numRegs := hwf.2.1 _ (List.mem_of_getElem? hi)
  have hjl : tgt ≤ M.code.length := hwf.2.2 _ (List.mem_of_getElem? hi)
  let rC := setReg regs 5 []
  have hevC : EvalSProg emptyOracle (.instr (.clear 5)) regs (.cont rC 1 (max (regsSpace regs) (regsSpace rC)) []) := by
    simpa [execStraight, rC] using EvalSProg.straight (A := emptyOracle) (i := .clear 5) rfl regs
  have hspC : regsSpace rC ≤ regsSpace regs := regsSpace_setReg_le_of_le regs 5 [] (by simp)
  have hInvC : TransInv M S c trCode rC :=
    ⟨⟨by simp [rC, hInv.hlen], by rw [getReg_setReg_ne (by omega), hInv.core.h1],
      by rw [getReg_setReg_ne (by omega), hInv.core.h2],
      fun k hk1 hk2 => by rw [getReg_setReg_ne (by omega), hInv.core.hclr k hk1 hk2],
      fun j hj => by rw [getReg_setReg_ne (by omega), hInv.core.hmatch j hj],
      hInv.core.hpc, hInv.core.hclen, hInv.core.hspace⟩,
     by rw [getReg_setReg_ne (by omega), hInv.h0], by rw [getReg_setReg_ne (by omega), hInv.h3],
     by rw [getReg_setReg_ne (by omega), hInv.h4],
     by rw [getReg_setReg_self (by rw [hInv.hlen]; omega)]; simp,
     by rw [getReg_setReg_ne (by omega)]; exact hInv.h6len⟩
  have h5C : getReg rC 5 = [] := getReg_setReg_self (by rw [hInv.hlen]; omega) []
  have liftHalt : ∀ {b : Bool} {tD sD : Nat}, sD ≤ 16 * B + 2 * M.code.length + 20 →
      EvalSProg emptyOracle (dispatchPCGo 2 (transStepAtPC M) (.instr (.halt false)) 0 M.code.length) rC
          (.halted b tD sD []) →
      ∃ t' s', s' ≤ 16 * B + 2 * M.code.length + 20 ∧
          EvalSProg emptyOracle (transStepBody M) regs (.halted b t' s' []) :=
    fun hsD hD => ⟨_, _, by repeat apply max_le; all_goals omega, hevC.seq_halt hD⟩
  have liftDet : ∀ {c' : Cfg} {trCode' : Word} {regs' : List Word} {tD sD : Nat},
      TransInv M S c' trCode' regs' → getReg regs' 5 = [] → trCode'.length ≤ trCode.length →
      sD ≤ 16 * B + 2 * M.code.length + 20 →
      EvalSProg emptyOracle (dispatchPCGo 2 (transStepAtPC M) (.instr (.halt false)) 0 M.code.length) rC
          (.cont regs' tD sD []) →
      ∃ regs'' t' s', TransInv M S c' trCode' regs'' ∧ getReg regs'' 5 = [] ∧ trCode'.length ≤ trCode.length ∧
        s' ≤ 16 * B + 2 * M.code.length + 20 ∧ EvalSProg emptyOracle (transStepBody M) regs (.cont regs'' t' s' []) :=
    fun hI' h5' htr' hsD hD => ⟨_, _, _, hI', h5', htr', by repeat apply max_le; all_goals omega, hevC.seq_cont hD⟩
  let r0 := setReg rC 2 []
  have hsp0 : regsSpace r0 ≤ regsSpace rC := regsSpace_setReg_le_of_le rC 2 [] (by simp)
  have hlen0 : r0.length = 22 + M.numRegs := by simp [r0, hInvC.hlen]
  have h5_0 : getReg r0 5 = [] := by rw [getReg_setReg_ne (by omega), h5C]
  dsimp only [transStepNext]; rw [hi]; dsimp only
  have h3_0 : getReg r0 3 = trCode := by rw [getReg_setReg_ne (by omega), hInvC.h3]
  have hevU1 := EvalSProg.straight (A := emptyOracle) (i := .unpair 3 10 11 7) rfl r0
  cases hu1 : unpairWord trCode with
  | none =>
      dsimp only
      let r1 := setReg r0 7 [false]
      have hsp1 : regsSpace r1 ≤ regsSpace r0 + 1 := by simpa [r1] using regsSpace_setReg_le r0 7 [false]
      have hev1 : EvalSProg emptyOracle (.instr (.unpair 3 10 11 7)) r0
          (.cont r1 (trCode.length + 2) (max (regsSpace r0) (regsSpace r1)) []) := by
        simpa [execStraight, h3_0, hu1, r1] using hevU1
      have h7_1 : getReg r1 7 = [false] := getReg_setReg_self (by omega) _
      have hevStep : ∃ tS sS, sS ≤ B + 2 ∧ EvalSProg emptyOracle (transStepAtPC M c.pc) r0 (.halted false tS sS []) :=
          by
        rw [transStepAtPC, hi]
        refine ⟨_, _, ?_,
          hev1.seq_halt (EvalSProg.ifHead_false_halt (by intro rr; rw [h7_1]; simp)
              (EvalSProg.halt emptyOracle false r1))⟩
        repeat apply max_le; all_goals omega
      obtain ⟨tS, sS, hsS, hevS⟩ := hevStep
      obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid_halt (onPC := transStepAtPC M)
        (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length)
        (by rw [hInvC.hlen]; omega) hlt hInvC.core.h2 (by rw [Nat.zero_add]; exact hevS)
      exact liftHalt (by dsimp only [B] at *; omega) hevD
  | some p1 =>
      rcases p1 with ⟨entry, rest⟩; dsimp only
      have hsum1 : 2 * entry.length + rest.length + 1 = trCode.length := unpairWord_length_sum hu1
      let r1 := setReg (setReg (setReg r0 10 entry) 11 rest) 7 [true]
      have hev1 : EvalSProg emptyOracle (.instr (.unpair 3 10 11 7)) r0
          (.cont r1 (trCode.length + 2) (max (regsSpace r0) (regsSpace r1)) []) := by
        simpa [execStraight, h3_0, hu1, r1] using hevU1
      have hsp1 : regsSpace r1 ≤ regsSpace r0 + trCode.length + 1 := by
        have ha := regsSpace_setReg_le r0 10 entry
        have hb := regsSpace_setReg_le (setReg r0 10 entry) 11 rest
        have hc : regsSpace r1 ≤ regsSpace (setReg (setReg r0 10 entry) 11 rest) + 1 := by
          simpa [r1] using regsSpace_setReg_le (setReg (setReg r0 10 entry) 11 rest) 7 [true]
        omega
      have hlen1 : r1.length = 22 + M.numRegs := by simp [r1, hlen0]
      have h7_1 : getReg r1 7 = [true] := getReg_setReg_self (by simp [hlen0]; omega) _
      have h10_1 : getReg r1 10 = entry := by
        rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by omega) _
      have h11_1 : getReg r1 11 = rest := by
        rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by simp [hlen0]; omega) _
      have hevU2 := EvalSProg.straight (A := emptyOracle) (i := .unpair 10 12 13 7) rfl r1
      cases hu2 : unpairWord entry with
      | none =>
          dsimp only
          let r2 := setReg r1 7 [false]
          have hsp2 : regsSpace r2 ≤ regsSpace r1 + 1 := by simpa [r2] using regsSpace_setReg_le r1 7 [false]
          have hev2 : EvalSProg emptyOracle (.instr (.unpair 10 12 13 7)) r1
              (.cont r2 (entry.length + 2) (max (regsSpace r1) (regsSpace r2)) []) := by
            simpa [execStraight, h10_1, hu2, r2] using hevU2
          have h7_2 : getReg r2 7 = [false] := getReg_setReg_self (by omega) _
          have hevStep : ∃ tS sS, sS ≤ 2 * B + 4 ∧
              EvalSProg emptyOracle (transStepAtPC M c.pc) r0 (.halted false tS sS []) := by
            rw [transStepAtPC, hi]
            refine ⟨_, _, ?_,
              hev1.seq_halt (EvalSProg.ifHead_true_halt h7_1
                (hev2.seq_halt (EvalSProg.ifHead_false_halt (by intro rr; rw [h7_2]; simp)
                    (EvalSProg.halt emptyOracle false r2))))⟩
            dsimp only [B] at *; repeat apply max_le; all_goals omega
          obtain ⟨tS, sS, hsS, hevS⟩ := hevStep
          obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid_halt (onPC := transStepAtPC M)
            (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length)
            (by rw [hInvC.hlen]; omega) hlt hInvC.core.h2 (by rw [Nat.zero_add]; exact hevS)
          exact liftHalt (by dsimp only [B] at *; omega) hevD
      | some p2 =>
          rcases p2 with ⟨q, bWord⟩; dsimp only
          have hsum2 : 2 * q.length + bWord.length + 1 = entry.length := unpairWord_length_sum hu2
          let r2 := setReg (setReg (setReg r1 12 q) 13 bWord) 7 [true]
          have hev2 : EvalSProg emptyOracle (.instr (.unpair 10 12 13 7)) r1
              (.cont r2 (entry.length + 2) (max (regsSpace r1) (regsSpace r2)) []) := by
            simpa [execStraight, h10_1, hu2, r2] using hevU2
          have hsp2 : regsSpace r2 ≤ regsSpace r1 + entry.length + 1 := by
            have ha := regsSpace_setReg_le r1 12 q
            have hb := regsSpace_setReg_le (setReg r1 12 q) 13 bWord
            have hc : regsSpace r2 ≤ regsSpace (setReg (setReg r1 12 q) 13 bWord) + 1 := by
              simpa [r2] using regsSpace_setReg_le (setReg (setReg r1 12 q) 13 bWord) 7 [true]
            omega
          have hlen2 : r2.length = 22 + M.numRegs := by simp [r2, hlen1]
          have h7_2 : getReg r2 7 = [true] := getReg_setReg_self (by simp [hlen1]; omega) _
          have h12_2 : getReg r2 12 = q := by
            rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by omega) _
          have h13_2 : getReg r2 13 = bWord := by
            rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by simp [hlen1]; omega) _
          have hq_2 : getReg r2 (22 + qReg) = getReg c.regs qReg := by
            rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
              getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
              getReg_setReg_ne (by omega), hInvC.core.hmatch qReg hrb]; rfl
          let r3 := setReg r2 7 [getReg c.regs qReg == q]
          have hev3 : EvalSProg emptyOracle (.instr (.eq (22 + qReg) 12 7)) r2
              (.cont r3 ((getReg c.regs qReg).length + q.length + 1) (max (regsSpace r2) (regsSpace r3)) []) := by
            simpa [execStraight, hq_2, h12_2,
                r3] using EvalSProg.straight (A := emptyOracle) (i := .eq (22 + qReg) 12 7) rfl r2
          have hsp3 : regsSpace r3 ≤ regsSpace r2 + 1 := by
            simpa [r3] using regsSpace_setReg_le r2 7 [getReg c.regs qReg == q]
          have h7_3 : getReg r3 7 = [getReg c.regs qReg == q] := getReg_setReg_self (by omega) _
          cases hqeq : (getReg c.regs qReg == q) with
          | false =>
              rw [hqeq] at h7_3
              have hevStep : ∃ tS sS, sS ≤ 4 * B + 10 ∧
                  EvalSProg emptyOracle (transStepAtPC M c.pc) r0 (.halted false tS sS []) := by
                rw [transStepAtPC, hi]
                refine ⟨_, _, ?_,
                  hev1.seq_halt (EvalSProg.ifHead_true_halt h7_1 (hev2.seq_halt (EvalSProg.ifHead_true_halt h7_2
                    (hev3.seq_halt (EvalSProg.ifHead_false_halt (by intro rr; rw [h7_3]; simp)
                      (EvalSProg.halt emptyOracle false r3))))))⟩
                dsimp only [B] at *; repeat apply max_le; all_goals omega
              obtain ⟨tS, sS, hsS, hevS⟩ := hevStep
              obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid_halt (onPC := transStepAtPC M)
                (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length)
                (by rw [hInvC.hlen]; omega) hlt hInvC.core.h2 (by rw [Nat.zero_add]; exact hevS)
              exact liftHalt (by dsimp only [B] at *; omega) hevD
          | true =>
              rw [hqeq] at h7_3
              -- copy 11 3; clear 10; clear 11; clear 12
              have h11_3 : getReg r3 11 = rest := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  getReg_setReg_ne (by omega), h11_1]
              let r4 := setReg r3 3 rest; let r5 := setReg r4 10 []; let r6 := setReg r5 11 []
              let r7 := setReg r6 12 []
              have hev4 : EvalSProg emptyOracle (.instr (.copy 11 3)) r3 (.cont r4 (rest.length +
                  1) (max (regsSpace r3) (regsSpace r4)) []) := by
                simpa [execStraight, h11_3, r4] using EvalSProg.straight (A := emptyOracle) (i := .copy 11 3) rfl r3
              have hev5 : EvalSProg emptyOracle (.instr (.clear 10)) r4 (.cont r5 1 (max (regsSpace r4) (regsSpace r5))
                  []) := by
                simpa [execStraight, r5] using EvalSProg.straight (A := emptyOracle) (i := .clear 10) rfl r4
              have hev6 : EvalSProg emptyOracle (.instr (.clear 11)) r5 (.cont r6 1 (max (regsSpace r5) (regsSpace r6))
                  []) := by
                simpa [execStraight, r6] using EvalSProg.straight (A := emptyOracle) (i := .clear 11) rfl r5
              have hev7 : EvalSProg emptyOracle (.instr (.clear 12)) r6 (.cont r7 1 (max (regsSpace r6) (regsSpace r7))
                  []) := by
                simpa [execStraight, r7] using EvalSProg.straight (A := emptyOracle) (i := .clear 12) rfl r6
              have hsp4 : regsSpace r4 ≤ regsSpace r3 + rest.length := regsSpace_setReg_le r3 3 rest
              have hsp5 : regsSpace r5 ≤ regsSpace r4 := regsSpace_setReg_le_of_le r4 10 [] (by simp)
              have hsp6 : regsSpace r6 ≤ regsSpace r5 := regsSpace_setReg_le_of_le r5 11 [] (by simp)
              have hsp7 : regsSpace r7 ≤ regsSpace r6 := regsSpace_setReg_le_of_le r6 12 [] (by simp)
              have hlen7 : r7.length = 22 + M.numRegs := by simp [r7, r6, r5, r4, r3, hlen2]
              have h13_7 : getReg r7 13 = bWord := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h13_2]
              have hget7 : ∀ k, k ≠ 2 → k ≠ 3 → k ≠ 7 → k ≠ 10 → k ≠ 11 → k ≠ 12 → k ≠ 13 →
                  getReg r7 k = getReg rC k := fun k hk2 hk3 hk7 hk10 hk11 hk12 hk13 => by
                dsimp only [r7, r6, r5, r4, r3, r2, r1, r0]
                rw [getReg_setReg_ne (Ne.symm hk12), getReg_setReg_ne (Ne.symm hk11), getReg_setReg_ne (Ne.symm hk10),
                  getReg_setReg_ne (Ne.symm hk3), getReg_setReg_ne (Ne.symm hk7), getReg_setReg_ne (Ne.symm hk7),
                  getReg_setReg_ne (Ne.symm hk13), getReg_setReg_ne (Ne.symm hk12), getReg_setReg_ne (Ne.symm hk7),
                  getReg_setReg_ne (Ne.symm hk11), getReg_setReg_ne (Ne.symm hk10), getReg_setReg_ne (Ne.symm hk2)]
              have htail := evalSProg_transQueryTail (M := M) (S := S) (c := c) (rest := rest) (bWord := bWord)
                (r7 := r7) (tgt := tgt) (pc1 := c.pc + 1) hlt hjl hlen7
                (by rw [hget7 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hInvC.h0])
                (by rw [hget7 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                    hInvC.core.h1])
                (by dsimp only [r7, r6, r5]; rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                    getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by simp [r3, hlen2]; omega) _)
                (by rw [hget7 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hInvC.h4])
                (by rw [hget7 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h5C])
                (by rw [hget7 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                    (by omega)]; exact hInvC.h6len)
                h13_7
                (fun k hk1 hk2 h7k h13k => by
                  by_cases h12k : k = 12
                  · subst h12k; exact getReg_setReg_self (by simp [r6, r5, r4, r3, hlen2]; omega) []
                  by_cases h11k : k = 11
                  · subst h11k; rw [getReg_setReg_ne (by omega)]
                    exact getReg_setReg_self (by simp [r5, r4, r3, hlen2]; omega) []
                  by_cases h10k : k = 10
                  · subst h10k; rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]
                    exact getReg_setReg_self (by simp [r4, r3, hlen2]; omega) []
                  rw [hget7 k (by omega) (by omega) h7k h10k h11k h12k h13k, hInvC.core.hclr k hk1 hk2])
                (fun j hj => by rw [hget7 (22 +
                    j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                        (by omega), hInvC.core.hmatch j hj])
                hInvC.core.hclen hInvC.hspace
              have hS4 : regsSpace r4 ≤ 6 * B + 8 := by dsimp only [B] at *; omega
              have hS7 : regsSpace r7 ≤ 6 * B + 8 := by omega
              have liftTailHalt : ∀ {tB sB : Nat}, sB ≤ regsSpace r7 →
                  EvalSProg emptyOracle (transQueryTailProg tgt (c.pc + 1)) r7 (.halted false tB sB []) →
                  ∃ t' s', s' ≤ 16 * B + 2 * M.code.length + 20 ∧
                    EvalSProg emptyOracle (transStepBody M) regs (.halted false t' s' []) := fun hsB hevB => by
                have h4B : ∃ t s, s ≤ 6 * B + 8 ∧ EvalSProg emptyOracle (seqList [.instr (.copy 11 3),
                    .instr (.clear 10),
                    .instr (.clear 11), .instr (.clear 12), transQueryTailProg tgt (c.pc +
                        1)]) r3 (.halted false t s []) := by
                  refine ⟨_, _, ?_, hev4.seq_halt (hev5.seq_halt (hev6.seq_halt (hev7.seq_halt hevB)))⟩
                  repeat apply max_le; all_goals omega
                obtain ⟨t4B, s4B, hs4B, hev4B⟩ := h4B
                have hevS : ∃ tS sS, sS ≤ 10 * B + 20 ∧
                    EvalSProg emptyOracle (transStepAtPC M c.pc) r0 (.halted false tS sS []) := by
                  rw [transStepAtPC, hi]
                  refine ⟨_, _, ?_,
                      hev1.seq_halt (EvalSProg.ifHead_true_halt h7_1 (hev2.seq_halt (EvalSProg.ifHead_true_halt h7_2
                    (hev3.seq_halt (EvalSProg.ifHead_true_halt h7_3 hev4B)))))⟩
                  dsimp only [B] at *; repeat apply max_le; all_goals omega
                obtain ⟨tS, sS, hsS, hevS⟩ := hevS
                obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid_halt (onPC := transStepAtPC M)
                  (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length)
                  (by rw [hInvC.hlen]; omega) hlt hInvC.core.h2 (by rw [Nat.zero_add]; exact hevS)
                exact liftHalt (by dsimp only [B] at *; omega) hevD
              have liftTailCont : ∀ {pc' tB sB : Nat} (r10 : List Word),
                  TransInv M S ⟨pc', c.regs⟩ rest r10 → getReg r10 5 = [] → sB ≤ regsSpace r7 + M.code.length + 4 →
                  EvalSProg emptyOracle (transQueryTailProg tgt (c.pc + 1)) r7 (.cont r10 tB sB []) →
                  ∃ regs' t' s', TransInv M S ⟨pc', c.regs⟩ rest regs' ∧ getReg regs' 5 = [] ∧
                    rest.length ≤ trCode.length ∧ s' ≤ 16 * B + 2 * M.code.length + 20 ∧
                    EvalSProg emptyOracle (transStepBody M) regs (.cont regs' t' s' []) :=
                        fun r10 hI' h5' hsB hevB => by
                have hsp10 : regsSpace r10 ≤ B := le_trans hI'.space_le (by dsimp [B]; omega)
                have h4B : ∃ t s, s ≤ 6 * B + M.code.length + 12 ∧ EvalSProg emptyOracle (seqList [.instr (.copy 11 3),
                    .instr (.clear 10),
                    .instr (.clear 11), .instr (.clear 12), transQueryTailProg tgt (c.pc + 1)]) r3 (.cont r10 t s []) :=
                        by
                  refine ⟨_, _, ?_, hev4.seq_cont (hev5.seq_cont (hev6.seq_cont (hev7.seq_cont hevB)))⟩
                  repeat apply max_le; all_goals omega
                obtain ⟨t4B, s4B, hs4B, hev4B⟩ := h4B
                have hevS : ∃ tS sS, sS ≤ 10 * B + 2 * M.code.length + 16 ∧
                    EvalSProg emptyOracle (transStepAtPC M c.pc) r0 (.cont r10 tS sS []) := by
                  rw [transStepAtPC, hi]
                  refine ⟨_, _, ?_,
                      hev1.seq_cont (EvalSProg.ifHead_true_cont h7_1 (hev2.seq_cont (EvalSProg.ifHead_true_cont h7_2
                    (hev3.seq_cont (EvalSProg.ifHead_true_cont h7_3 hev4B)))))⟩
                  dsimp only [B] at *; repeat apply max_le; all_goals omega
                obtain ⟨tS, sS, hsS, hevS⟩ := hevS
                obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid (onPC := transStepAtPC M)
                  (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length)
                  (by rw [hInvC.hlen]; omega) hlt hInvC.core.h2 (by rw [Nat.zero_add]; exact hevS)
                exact liftDet hI' h5' (by omega) (by dsimp only [B] at *; omega) hevD
              cases bWord with
              | nil => obtain ⟨tB, sB, hsB, hevB⟩ := htail; exact liftTailHalt hsB hevB
              | cons b0 bs0 =>
                  cases bs0 with
                  | nil =>
                      cases b0 with
                      | true =>
                          obtain ⟨r10, tB, sB, hI', h5', hsB, hevB⟩ := htail
                          exact liftTailCont r10 hI' h5' hsB hevB
                      | false =>
                          obtain ⟨r10, tB, sB, hI', h5', hsB, hevB⟩ := htail
                          exact liftTailCont r10 hI' h5' hsB hevB
                  | cons _ _ => cases b0 <;> (obtain ⟨tB, sB, hsB, hevB⟩ := htail; exact liftTailHalt hsB hevB)

/-- Exact `EvalSProg` specification of `transStepBody M` on any `TransInv` state. -/
theorem evalSProg_transStepBody_spec {M : BQMachine} (hwf : M.WellFormed)
    {S : Nat} {c : Cfg} {trCode : Word} {regs : List Word} (hInv : TransInv M S c trCode regs) :
    let B := 2 * S + 2 * M.code.length + trCode.length + 1
    match transStepNext M S c trCode with
    | .halt b => ∃ t s, s ≤ 16 * B + 2 * M.code.length + 20 ∧
        EvalSProg emptyOracle (transStepBody M) regs (.halted b t s [])
    | .det c' trCode' => ∃ regs' t s, TransInv M S c' trCode' regs' ∧ getReg regs' 5 = [] ∧
        trCode'.length ≤ trCode.length ∧ s ≤ 16 * B + 2 * M.code.length + 20 ∧
        EvalSProg emptyOracle (transStepBody M) regs (.cont regs' t s [])
    | .nondet pc1 pc2 => ∃ regs' t s, TransInv M S ⟨pc1, c.regs⟩ trCode regs' ∧
        getReg regs' 5 = [true] ∧ getReg regs' 6 = List.replicate pc2 true ∧ pc2 ≤ M.code.length ∧
        s ≤ 16 * B + 2 * M.code.length + 20 ∧
        EvalSProg emptyOracle (transStepBody M) regs (.cont regs' t s []) := by
  intro B
  have hB : regsSpace regs ≤ B := hInv.space_le
  let rC := setReg regs 5 []
  have hevC : EvalSProg emptyOracle (.instr (.clear 5)) regs (.cont rC 1 (max (regsSpace regs) (regsSpace rC)) []) := by
    simpa [execStraight, rC] using EvalSProg.straight (A := emptyOracle) (i := .clear 5) rfl regs
  have hspC : regsSpace rC ≤ regsSpace regs := regsSpace_setReg_le_of_le regs 5 [] (by simp)
  have hInvC : TransInv M S c trCode rC :=
    ⟨⟨by simp [rC, hInv.hlen], by rw [getReg_setReg_ne (by omega), hInv.core.h1],
      by rw [getReg_setReg_ne (by omega), hInv.core.h2],
      fun k hk1 hk2 => by rw [getReg_setReg_ne (by omega), hInv.core.hclr k hk1 hk2],
      fun j hj => by rw [getReg_setReg_ne (by omega), hInv.core.hmatch j hj],
      hInv.core.hpc, hInv.core.hclen, hInv.core.hspace⟩,
     by rw [getReg_setReg_ne (by omega), hInv.h0], by rw [getReg_setReg_ne (by omega), hInv.h3],
     by rw [getReg_setReg_ne (by omega), hInv.h4],
     by rw [getReg_setReg_self (by rw [hInv.hlen]; omega)]; simp,
     by rw [getReg_setReg_ne (by omega)]; exact hInv.h6len⟩
  have h5C : getReg rC 5 = [] := getReg_setReg_self (by rw [hInv.hlen]; omega) []
  have liftHalt : ∀ {b tD sD}, sD ≤ 16 * B + 2 * M.code.length + 20 →
      EvalSProg emptyOracle (dispatchPCGo 2 (transStepAtPC M) (.instr (.halt false)) 0 M.code.length) rC
          (.halted b tD sD []) →
      ∃ t' s', s' ≤ 16 * B + 2 * M.code.length + 20 ∧
          EvalSProg emptyOracle (transStepBody M) regs (.halted b t' s' []) :=
    fun hsD hevD => ⟨_, _, max_le (max_le (by omega) (by omega)) hsD, hevC.seq_halt hevD⟩
  have liftDet : ∀ {c' trCode' regs' tD sD}, TransInv M S c' trCode' regs' → getReg regs' 5 = [] →
      trCode'.length ≤ trCode.length → sD ≤ 16 * B + 2 * M.code.length + 20 →
      EvalSProg emptyOracle (dispatchPCGo 2 (transStepAtPC M) (.instr (.halt false)) 0 M.code.length) rC
          (.cont regs' tD sD []) →
      ∃ regs'' t' s', TransInv M S c' trCode' regs'' ∧ getReg regs'' 5 = [] ∧ trCode'.length ≤ trCode.length ∧
        s' ≤ 16 * B + 2 * M.code.length + 20 ∧ EvalSProg emptyOracle (transStepBody M) regs (.cont regs'' t' s' []) :=
    fun hI h5 htr hsD hevD => ⟨_, _, _, hI, h5, htr, max_le (max_le (by omega) (by omega)) hsD, hevC.seq_cont hevD⟩
  by_cases hlt : c.pc < M.code.length
  · let r0 := setReg rC 2 []
    have hsp0 : regsSpace r0 ≤ regsSpace rC := regsSpace_setReg_le_of_le rC 2 [] (by simp)
    have hlen0 : r0.length = 22 + M.numRegs := by simp [r0, hInvC.hlen]
    cases hi : M.code[c.pc]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hi) (by omega)
    | some i =>
        have hrb := hwf.2.1 i (List.mem_of_getElem? hi)
        have hjl := hwf.2.2 i (List.mem_of_getElem? hi)
        have handleCommon : ∀ (j : Instr), M.code[c.pc]? = some j → j.regsBelow M.numRegs → j.jumpsLe M.code.length →
            (∀ b, j ≠ .halt b) → (∀ q t, j ≠ .query q t) → (∀ t, j ≠ .nondet t) →
            match transStepNext M S c trCode with
            | .halt b => ∃ t s, s ≤ 16 * B + 2 * M.code.length + 20 ∧
                EvalSProg emptyOracle (transStepBody M) regs (.halted b t s [])
            | .det c' trCode' => ∃ regs' t s, TransInv M S c' trCode' regs' ∧ getReg regs' 5 = [] ∧
                trCode'.length ≤ trCode.length ∧ s ≤ 16 * B + 2 * M.code.length + 20 ∧
                EvalSProg emptyOracle (transStepBody M) regs (.cont regs' t s [])
            | .nondet pc1 pc2 => ∃ regs' t s, TransInv M S ⟨pc1, c.regs⟩ trCode regs' ∧
                getReg regs' 5 = [true] ∧ getReg regs' 6 = List.replicate pc2 true ∧ pc2 ≤ M.code.length ∧
                s ≤ 16 * B + 2 * M.code.length + 20 ∧
                EvalSProg emptyOracle (transStepBody M) regs (.cont regs' t s []) :=
          fun j hj hrbj hjlj hNH hNQ hNN => by
            have hcom := evalSProg_simCommonInstr hInvC.core hlt hrbj hjlj hNH hNQ hNN
            have hstepEq : transStepAtPC M c.pc = simCommonInstrProg M c.pc j := by
              cases j <;> simp [transStepAtPC, simCommonInstrProg, hj] at hNH hNQ hNN ⊢
            by_cases hSL : isStraightLine j = true
            · simp only [hSL, ↓reduceIte] at hcom
              have hnextEq : transStepNext M S c trCode =
                  if regsSpace (execStraight j c.regs).1 ≤ S then .det ⟨c.pc + 1, (execStraight j c.regs).1⟩ trCode
                  else .halt false := by cases j <;> simp [isStraightLine, transStepNext, hj] at hSL ⊢
              rw [hnextEq]
              by_cases hfit : regsSpace (execStraight j c.regs).1 ≤ S
              · simp only [hfit, ↓reduceIte] at hcom ⊢
                obtain ⟨r', tS, sS, hC', hO', hsS, hevS⟩ := hcom
                have h5' : getReg r' 5 = [] := by rw [hO' 5 (by omega) (by omega), h5C]
                have hInv' : TransInv M S ⟨c.pc + 1, (execStraight j c.regs).1⟩ trCode r' :=
                  ⟨hC', by rw [hO' 0 (by omega) (by omega), hInvC.h0], by rw [hO' 3 (by omega) (by omega), hInvC.h3],
                    by rw [hO' 4 (by omega) (by omega), hInvC.h4], by rw [h5']; simp,
                    by rw [hO' 6 (by omega) (by omega)]; exact hInvC.h6len⟩
                have hsp' : regsSpace r' ≤ B := hInv'.space_le
                obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid (onPC := transStepAtPC M)
                  (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length)
                  (by rw [hInvC.hlen]; omega) hlt hInvC.core.h2 (by rw [Nat.zero_add, hstepEq]; exact hevS)
                exact liftDet hInv' h5' le_rfl (by dsimp only [B] at *; omega) hevD
              · simp only [hfit, ↓reduceIte] at hcom ⊢
                obtain ⟨tS, sS, hsS, hevS⟩ := hcom
                obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid_halt (onPC := transStepAtPC M)
                  (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length)
                  (by rw [hInvC.hlen]; omega) hlt hInvC.core.h2 (by rw [Nat.zero_add, hstepEq]; exact hevS)
                exact liftHalt (by dsimp only [B] at *; omega) hevD
            · simp only [hSL] at hcom
              obtain ⟨r', tS, sS, hC', hO', hsS, hevS⟩ := hcom
              let pc' := match j with
                | .jmp tgt => tgt
                | .jz r tgt => if (getReg c.regs r).isEmpty then tgt else c.pc + 1
                | .jtrue r tgt => match getReg c.regs r with | true :: _ => tgt | _ => c.pc + 1
                | _ => c.pc + 1
              have hnextEq : transStepNext M S c trCode = .det ⟨pc', c.regs⟩ trCode := by
                cases j <;> simp [isStraightLine, transStepNext, pc', hj] at hSL hNH hNQ hNN ⊢
              rw [hnextEq]
              have h5' : getReg r' 5 = [] := by rw [hO' 5 (by omega) (by omega), h5C]
              have hC'' : SimCoreInv M S ⟨pc', c.regs⟩ r' := by cases j <;> exact hC'
              have hInv' : TransInv M S ⟨pc', c.regs⟩ trCode r' :=
                ⟨hC'', by rw [hO' 0 (by omega) (by omega), hInvC.h0], by rw [hO' 3 (by omega) (by omega), hInvC.h3],
                  by rw [hO' 4 (by omega) (by omega), hInvC.h4], by rw [h5']; simp,
                  by rw [hO' 6 (by omega) (by omega)]; exact hInvC.h6len⟩
              have hsp' : regsSpace r' ≤ B := hInv'.space_le
              obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid (onPC := transStepAtPC M)
                (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length)
                (by rw [hInvC.hlen]; omega) hlt hInvC.core.h2 (by rw [Nat.zero_add, hstepEq]; exact hevS)
              exact liftDet hInv' h5' le_rfl (by dsimp only [B] at *; omega) hevD
        cases i with
        | halt b =>
            dsimp only [transStepNext]; rw [hi]; dsimp only
            obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid_halt (onPC := transStepAtPC M)
              (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length)
              (by rw [hInvC.hlen]; omega) hlt hInvC.core.h2
              (by rw [Nat.zero_add, transStepAtPC, hi]; exact EvalSProg.halt emptyOracle b r0)
            exact liftHalt (by dsimp only [B] at *; omega) hevD
        | nondet tgt =>
            dsimp only [transStepNext]; rw [hi]; dsimp only
            let r1 := setReg r0 5 [true]
            have hev1 := evalSProg_setBoolProg emptyOracle 5 true r0 (by omega)
            have hsp1_0 : regsSpace (setReg r0 5 []) ≤ regsSpace r0 := regsSpace_setReg_le_of_le r0 5 [] (by simp)
            have hsp1 : regsSpace r1 ≤ regsSpace r0 + 1 := by simpa [r1] using regsSpace_setReg_le r0 5 [true]
            obtain ⟨t2, s2, -, hs2, hev2⟩ := evalSProg_constUnaryProg emptyOracle tgt 6 r1 (by simp [r1, hlen0]; omega)
            let r2 := setReg r1 6 (List.replicate tgt true)
            have hsp2 : regsSpace r2 ≤ regsSpace r1 + tgt := by
              simpa [r2] using regsSpace_setReg_le r1 6 (List.replicate tgt true)
            obtain ⟨t3, s3, -, hs3, hev3⟩ :=
              evalSProg_constUnaryProg emptyOracle (c.pc + 1) 2 r2 (by simp [r2, r1, hlen0]; omega)
            let r3 := setReg r2 2 (List.replicate (c.pc + 1) true)
            obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid (onPC := transStepAtPC M)
              (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length)
              (by rw [hInvC.hlen]; omega) hlt hInvC.core.h2
              (by rw [Nat.zero_add, transStepAtPC, hi]; exact hev1.seq_cont (hev2.seq_cont hev3))
            have h5_3 : getReg r3 5 = [true] := by
              rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by omega) _
            have h6_3 : getReg r3 6 = List.replicate tgt true := by
              rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by simp [r1, hlen0]; omega) _
            have hget3 : ∀ k, k ≠ 2 → k ≠ 5 → k ≠ 6 → getReg r3 k = getReg rC k := fun k hk2 hk5 hk6 => by
              dsimp only [r3, r2, r1, r0]
              rw [getReg_setReg_ne (Ne.symm hk2), getReg_setReg_ne (Ne.symm hk6),
                getReg_setReg_ne (Ne.symm hk5), getReg_setReg_ne (Ne.symm hk2)]
            have hInv' : TransInv M S ⟨c.pc + 1, c.regs⟩ trCode r3 :=
              ⟨⟨by simp [r3, r2, r1, hlen0], by rw [hget3 1 (by omega) (by omega) (by omega), hInvC.core.h1],
                getReg_setReg_self (by simp [r2, r1, hlen0]; omega) _,
                fun k hk1 hk2 => by rw [hget3 k (by omega) (by omega) (by omega), hInvC.core.hclr k hk1 hk2],
                fun j hj => by rw [hget3 (22 + j) (by omega) (by omega) (by omega), hInvC.core.hmatch j hj],
                hlt, hInvC.core.hclen, hInvC.core.hspace⟩,
               by rw [hget3 0 (by omega) (by omega) (by omega), hInvC.h0],
               by rw [hget3 3 (by omega) (by omega) (by omega), hInvC.h3],
               by rw [hget3 4 (by omega) (by omega) (by omega), hInvC.h4],
               by rw [h5_3]; simp, by rw [h6_3, List.length_replicate]; exact hjl⟩
            have hsp3 : regsSpace r3 ≤ B := hInv'.space_le
            refine ⟨r3, 1 + tD, max (max (regsSpace regs) (regsSpace rC)) sD, hInv', h5_3, h6_3, hjl, ?_,
                hevC.seq_cont hevD⟩
            dsimp only [r1, r2, r3, Instr.jumpsLe, B] at hsp1 hsp2 hsp3 hs2 hs3 hsD hjl ⊢
            repeat apply max_le; all_goals omega
        | query qReg tgt => exact evalSProg_transStepBody_query hwf hInv hlt hi
        | _ => exact handleCommon _ hi hrb hjl (by simp) (by simp) (by simp)
  · have hnone : M.code[c.pc]? = none := List.getElem?_eq_none (by omega)
    dsimp only [transStepNext]; rw [hnone]; dsimp only
    obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_ge_halt (onPC := transStepAtPC M) (cur := 0)
      (rem := M.code.length) (by rw [hInvC.hlen]; omega) (by omega) hInvC.core.h2
    exact liftHalt (by dsimp only [B] at *; omega) hevD

/-- Exact `EvalSProg` specification of `transPrologue M cS kS` on `initRegs (22 + M.numRegs) u`. -/
theorem evalSProg_transPrologue {M : BQMachine} (hwf : M.WellFormed) (cS kS : Nat) (u : Word) :
    let Smax := cS * (u.length + 1) ^ kS
    let S_pro := 12 * Smax + (4 * kS + 6 + cS) * (u.length + 2) ^ kS + 8 * u.length + 2 * cS + 40
    match unpairWord u with
    | none => ∃ t s, s ≤ S_pro ∧ EvalSProg emptyOracle (transPrologue M cS kS) (initRegs (22 +
        M.numRegs) u) (.halted false t s [])
    | some (x, trCode) =>
        let S := cS * (x.length + 1) ^ kS
        if x.length ≤ S then
          ∃ regs t s, TransInv M S (M.initCfg x) trCode regs ∧ x.length ≤ u.length ∧ trCode.length ≤ u.length ∧
            s ≤ S_pro ∧ EvalSProg emptyOracle (transPrologue M cS kS) (initRegs (22 + M.numRegs) u) (.cont regs t s [])
        else
          ∃ t s, s ≤ S_pro ∧ EvalSProg emptyOracle (transPrologue M cS kS) (initRegs (22 +
              M.numRegs) u) (.halted false t s []) := by
  intro Smax S_pro
  let r0 := initRegs (22 + M.numRegs) u; have hlen0 : r0.length = 22 + M.numRegs := initRegs_length _ _
  have hsp0 : regsSpace r0 ≤ u.length := regsSpace_initRegs_le _ _
  have hg0_0 : getReg r0 0 = u := getReg_initRegs_zero (by omega) u
  have hg0_pos : ∀ k, 1 ≤ k → getReg r0 k = [] := fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); exact getReg_initRegs_succ _ u m
  have hevU1 := EvalSProg.straight (A := emptyOracle) (i := .unpair 0 14 3 7) rfl r0
  cases hu : unpairWord u with
  | none =>
      let r1 := setReg r0 7 [false]
      have hsp1 : regsSpace r1 ≤ u.length + 1 := le_trans (regsSpace_setReg_le r0 7 [false]) (by simp; omega)
      have hev1 : EvalSProg emptyOracle (.instr (.unpair 0 14 3 7)) r0 (.cont r1 (u.length +
          2) (max (regsSpace r0) (regsSpace r1)) []) := by
        simpa [execStraight, hg0_0, hu, r1] using hevU1
      have h7_1 : getReg r1 7 = [false] := getReg_setReg_self (by rw [hlen0]; omega) _
      refine ⟨_, _, by dsimp only [S_pro]; repeat apply max_le; all_goals omega,
        hev1.seq_halt (evalSProg_seq_earlyHalt (EvalSProg.ifHead_false_halt (pT := .skip)
          (by intro rr; rw [h7_1]; simp) (EvalSProg.halt emptyOracle false r1)))⟩
  | some p1 =>
      rcases p1 with ⟨x, trCode⟩; have hsum : 2 * x.length + trCode.length + 1 = u.length := unpairWord_length_sum hu
      let r1 := setReg (setReg (setReg r0 14 x) 3 trCode) 7 [true]
      have hev1 : EvalSProg emptyOracle (.instr (.unpair 0 14 3 7)) r0 (.cont r1 (u.length +
          2) (max (regsSpace r0) (regsSpace r1)) []) := by
        simpa [execStraight, hg0_0, hu, r1] using hevU1
      have hsp1 : regsSpace r1 ≤ 2 * u.length + 1 := by
        have ha := regsSpace_setReg_le r0 14 x; have hb := regsSpace_setReg_le (setReg r0 14 x) 3 trCode
        have hc : regsSpace r1 ≤ regsSpace (setReg (setReg r0 14 x) 3 trCode) + 1 := by
          simpa [r1] using regsSpace_setReg_le _ 7 [true]
        omega
      have hlen1 : r1.length = 22 + M.numRegs := by simp [r1, hlen0]
      have h7_1 : getReg r1 7 = [true] := getReg_setReg_self (by simp [hlen0]; omega) _
      have hevSk := EvalSProg.ifHead_true_cont (pF := .instr (.halt false)) h7_1 (EvalSProg.skip emptyOracle r1)
      let r2 := setReg r1 0 []; let r3 := setReg r2 7 []
      have hev2 : EvalSProg emptyOracle (.instr (.clear 0)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
        simpa [execStraight, r2] using EvalSProg.straight (A := emptyOracle) (i := .clear 0) rfl r1
      have hev3 : EvalSProg emptyOracle (.instr (.clear 7)) r2 (.cont r3 1 (max (regsSpace r2) (regsSpace r3)) []) := by
        simpa [execStraight, r3] using EvalSProg.straight (A := emptyOracle) (i := .clear 7) rfl r2
      have hsp2 : regsSpace r2 ≤ regsSpace r1 := regsSpace_setReg_le_of_le r1 0 [] (by simp)
      have hlen3 : r3.length = 22 + M.numRegs := by simp [r3, r2, hlen1]
      have h14_3 : getReg r3 14 = x := by
        rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
          getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by rw [hlen0]; omega) _
      have h3_3 : getReg r3 3 = trCode := by
        rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]
        exact getReg_setReg_self (by simp [hlen0]; omega) _
      have hoth3 : ∀ r, r ≠ 3 → r ≠ 14 → getReg r3 r = [] := fun r h3 h14 => by
        by_cases h7 : r = 7; · subst h7; exact getReg_setReg_self (by simp [r2, hlen1]; omega) []
        by_cases h0 : r =
            0; · subst h0; rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by rw [hlen1]; omega) []
        rw [getReg_setReg_ne (Ne.symm h7), getReg_setReg_ne (Ne.symm h0), getReg_setReg_ne (Ne.symm h7),
          getReg_setReg_ne (Ne.symm h3), getReg_setReg_ne (Ne.symm h14), hg0_pos r (by omega)]
      have hsp3 : regsSpace r3 ≤ u.length := by
        let base0 : List Word := List.replicate (22 + M.numRegs) []; let tgt := setReg (setReg base0 14 x) 3 trCode
        have hbz : regsSpace base0 = 0 := regsSpace_replicate_nil _
        have htgt : regsSpace tgt ≤ x.length + trCode.length := by
          have ha := regsSpace_setReg_le base0 14 x; have hb := regsSpace_setReg_le (setReg base0 14 x) 3 trCode
          dsimp only [tgt]; omega
        have hle : regsSpace r3 ≤ regsSpace tgt := regsSpace_le_of_pointwise (by simp [tgt, base0, hlen3]) fun i _ => by
          by_cases h3i : i = 3; · subst h3i; rw [h3_3, getReg_setReg_self (by simp [base0]; omega)]
          by_cases h14i : i = 14
          · subst h14i; rw [h14_3, getReg_setReg_ne (by omega), getReg_setReg_self (by simp [base0]; omega)]
          rw [hoth3 i h3i h14i]; simp
        omega
      have htail := evalSProg_simInitTailProg hwf cS kS u.length (by omega) hlen3 h14_3 hsp3
        (hoth3 2 (by omega) (by omega)) (fun k hk h14 => hoth3 k (by omega) h14)
      by_cases hfit : x.length ≤ cS * (x.length + 1) ^ kS
      · simp only [hfit, ↓reduceIte] at htail ⊢
        obtain ⟨rEnd, tT, sT, hCore, hPres, hsT, hevT⟩ := htail
        have hInv : TransInv M (cS * (x.length + 1) ^ kS) (M.initCfg x) trCode rEnd :=
          ⟨hCore, by rw [hPres 0 (by omega) (by omega) (by omega), hoth3 0 (by omega) (by omega)],
           by rw [hPres 3 (by omega) (by omega) (by omega), h3_3],
           by rw [hPres 4 (by omega) (by omega) (by omega), hoth3 4 (by omega) (by omega)],
           by rw [hPres 5 (by omega) (by omega) (by omega), hoth3 5 (by omega) (by omega)]; simp,
           by rw [hPres 6 (by omega) (by omega) (by omega), hoth3 6 (by omega) (by omega)]; simp⟩
        refine ⟨rEnd, _, _, hInv, by omega, by omega, ?_,
            hev1.seq_cont (hevSk.seq_cont (hev2.seq_cont (hev3.seq_cont hevT)))⟩
        dsimp only [S_pro, Smax]; repeat apply max_le; all_goals omega
      · simp only [hfit, ↓reduceIte] at htail ⊢
        obtain ⟨tT, sT, hsT, hevT⟩ := htail
        refine ⟨_, _, ?_, hev1.seq_halt (hevSk.seq_halt (hev2.seq_halt (hev3.seq_halt hevT)))⟩
        dsimp only [S_pro, Smax]; repeat apply max_le; all_goals omega


/-- Code slice of `transPrologue` at offset `0` in `transcriptMachine`. -/
theorem transcriptMachine_slice_prologue (M : BQMachine) (cS kS : Nat) :
    SliceAt (transcriptMachine M cS kS).code (compile 0 (transPrologue M cS kS)) 0 := by
  intro j hj
  simp only [transcriptMachine, Nat.zero_add, List.append_assoc]
  rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

/-- Code slice of `transStepBody` at `transLoopOff` in `transcriptMachine`. -/
theorem transcriptMachine_slice_body (M : BQMachine) (cS kS : Nat) :
    SliceAt (transcriptMachine M cS kS).code
      (compile (transLoopOff M cS kS) (transStepBody M)) (transLoopOff M cS kS) :=
        by
  intro j hj
  simp only [transcriptMachine, List.append_assoc]
  rw [List.getElem?_append_right (by dsimp [transLoopOff]; omega)]
  have hsub : transLoopOff M cS kS + j - (compile 0 (transPrologue M cS kS)).length = j := by
    dsimp [transLoopOff]; omega
  rw [hsub, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

/-- Lookup of the six instructions of `transNondetTail` at `transTailOff + j` (`j < 6`). -/
theorem transcriptMachine_tail_getElem? (M : BQMachine) (cS kS j : Nat) (hj : j < 6) :
    (transcriptMachine M cS kS).code[transTailOff M cS kS + j]? =
      GetElem?.getElem? (transNondetTail (transLoopOff M cS kS) (transTailOff M cS kS)) j := by
  simp only [transcriptMachine]
  have hlen : (compile 0 (transPrologue M cS kS) ++ compile (transLoopOff M cS kS) (transStepBody M)).length =
      transTailOff M cS kS := by simp [transTailOff, transLoopOff]
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

/-- Exact single-step transitions of the six tail instructions of `transcriptMachine`. -/
private theorem transcriptMachine_tail_steps (M : BQMachine) (cS kS : Nat) (r : List Word) :
    let TM := transcriptMachine M cS kS
    let offLoop := transLoopOff M cS kS
    let offTail := transTailOff M cS kS
    TM.step emptyOracle ⟨offTail, r⟩ = .step1 ⟨match getReg r 5 with | true :: _ => offTail + 2 | _ => offTail + 1,
        r⟩ 1 none ∧
    TM.step emptyOracle ⟨offTail + 1, r⟩ = .step1 ⟨offLoop, r⟩ 1 none ∧
    TM.step emptyOracle ⟨offTail + 2, r⟩ = .branch ⟨offTail + 3, r⟩ ⟨offTail + 4, r⟩ 1 ∧
    TM.step emptyOracle ⟨offTail + 3, r⟩ = .step1 ⟨offLoop, r⟩ 1 none ∧
    TM.step emptyOracle ⟨offTail + 4, r⟩ = .step1 ⟨offTail + 5,
        setReg r 2 (getReg r 6)⟩ ((getReg r 6).length + 1) none ∧
    TM.step emptyOracle ⟨offTail + 5, r⟩ = .step1 ⟨offLoop, r⟩ 1 none := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := transcriptMachine_tail_getElem? M cS kS 0 (by omega); rw [Nat.add_zero] at h0
    simp only [BQMachine.step, h0, transNondetTail, List.getElem?_cons_zero, execInstr]
    cases getReg r 5 with | nil => rfl | cons b bs => cases b <;> rfl
  · simp [BQMachine.step, transcriptMachine_tail_getElem? M cS kS 1 (by omega), transNondetTail, execInstr]
  · simp [BQMachine.step, transcriptMachine_tail_getElem? M cS kS 2 (by omega), transNondetTail, execInstr]
  · simp [BQMachine.step, transcriptMachine_tail_getElem? M cS kS 3 (by omega), transNondetTail, execInstr]
  · simp [BQMachine.step, transcriptMachine_tail_getElem? M cS kS 4 (by omega), transNondetTail, execInstr]
  · simp [BQMachine.step, transcriptMachine_tail_getElem? M cS kS 5 (by omega), transNondetTail, execInstr]

/-- **Completeness of `transcriptMachine`:** any accepting space-`S` path of `M^A` from `c` with
transcript `tr` yields a space-`S_TM` accepting path of `transcriptMachine` on `emptyOracle` from
`⟨transLoopOff, regs⟩` when `regs` satisfies `TransInv M S c (encodeTranscript tr) regs`. -/
theorem transcriptMachine_loop_complete {M : BQMachine} {A : Oracle} (hwf : M.WellFormed)
    (cS kS S uLen : Nat) (hS : S ≤ cS * (uLen + 1) ^ kS)
    {n : Nat} {c cEnd : Cfg} {tr : List (Word × Bool)}
    (hpath : NondetSteps M A S n c cEnd tr) (hhalt : M.step A cEnd = .halt true) :
    ∀ {regs : List Word}, TransInv M S c (encodeTranscript tr) regs →
      (encodeTranscript tr).length ≤ uLen →
      ∃ n' cEnd', NondetSteps (transcriptMachine M cS kS) emptyOracle (simSpace M cS kS uLen)
        n' ⟨transLoopOff M cS kS, regs⟩ cEnd' [] ∧
        (transcriptMachine M cS kS).step emptyOracle cEnd' = .halt true := by
  let TM := transcriptMachine M cS kS
  let S_TM := simSpace M cS kS uLen
  let offLoop := transLoopOff M cS kS
  let offTail := transTailOff M cS kS
  have hDom := (simSpace_dominates M cS kS uLen).2
  have hSlice := transcriptMachine_slice_body M cS kS
  have hVb := validDet_transStepBody hwf
  have hStep0 := fun r => (transcriptMachine_tail_steps M cS kS r).1
  have hStep1 := fun r => (transcriptMachine_tail_steps M cS kS r).2.1
  have hStep2 := fun r => (transcriptMachine_tail_steps M cS kS r).2.2.1
  have hStep3 := fun r => (transcriptMachine_tail_steps M cS kS r).2.2.2.1
  have hStep4 := fun r => (transcriptMachine_tail_steps M cS kS r).2.2.2.2.1
  have hStep5 := fun r => (transcriptMachine_tail_steps M cS kS r).2.2.2.2.2
  induction hpath with
  | @refl c hc =>
      intro regs hInv htrU
      have hnext : transStepNext M S c [] = .halt true := by
        have hcode := (step_eq_halt_true_iff M A c).mp hhalt
        simp [transStepNext, hcode]
      have hsp := evalSProg_transStepBody_spec hwf hInv
      simp only [encodeTranscript] at hsp; rw [hnext] at hsp
      obtain ⟨t, s, hs, f, hf⟩ := hsp
      simp only [List.length_nil] at hs
      have hsTM : s ≤ S_TM := le_trans hs (by dsimp only [S_TM]; omega)
      obtain ⟨f', r, hrun, hans, -, hspR, htrR⟩ := evalSProg_sound (M := TM) hInv.hlen hVb hSlice hf
      obtain ⟨n', cEnd', hp', hh'⟩ := nondetSteps_of_runDetFuel hrun
      rw [htrR] at hp'; rw [hans] at hh'
      exact ⟨n', cEnd', hp'.mono_space (le_trans hspR hsTM), hh'⟩
  | @step1 m c c' cEnd dt qOpt tr hc hstep hrest ih =>
      intro regs hInv htrU
      have hc'sp : c'.space ≤ S := nondetSteps_start_space_le hrest
      have hsp := evalSProg_transStepBody_spec hwf hInv
      have hDetCont : ∀ (trCode' : Word), transStepNext M S c (encodeTranscript (optCons qOpt tr)) = .det c' trCode' →
          trCode' = encodeTranscript tr →
          ∃ n' cEnd', NondetSteps TM emptyOracle S_TM n' ⟨offLoop, regs⟩ cEnd' [] ∧
            TM.step emptyOracle cEnd' = .halt true := fun trCode' hnext htrEq => by
        rw [hnext] at hsp; subst htrEq
        obtain ⟨regs', t, s, hInv', h5', htrLe, hs, f, hf⟩ := hsp
        have hsTM : s ≤ S_TM := le_trans hs (by dsimp only [S_TM]; omega)
        obtain ⟨_, t', s', _, hs', hreach⟩ := evalSProg_sound (M := TM) hInv.hlen hVb hSlice hf
        obtain ⟨n1, hp1⟩ := hreach.toNondetSteps
        have hsp' : regsSpace regs' ≤ S_TM := le_trans hInv'.space_le (by dsimp only [S_TM]; omega)
        obtain ⟨n2, cEnd', hp2, hh2⟩ := ih hhalt hInv' (le_trans htrLe htrU)
        have htail : NondetSteps TM emptyOracle S_TM (n2 + 2) ⟨offTail, regs'⟩ cEnd' [] :=
          .step1 hsp' (by rw [hStep0, h5']) (.step1 hsp' (hStep1 regs') hp2)
        have htot := (hp1.mono_space (le_trans hs' hsTM)).trans htail
        exact ⟨n1 + (n2 + 2), cEnd', by simpa [offTail, transTailOff, offLoop] using htot, hh2⟩
      unfold BQMachine.step at hstep
      cases hi : M.code[c.pc]? with
      | none => rw [hi] at hstep; cases hstep
      | some i =>
          rw [hi] at hstep
          by_cases hSL : isStraightLine i = true
          · dsimp only at hstep
            have hq := execInstr_eq_execStraight hSL A c.pc c.regs
            rw [hstep] at hq; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hq
            have hsp' : regsSpace (execStraight i c.regs).1 ≤ S := hc'sp
            exact hDetCont (encodeTranscript tr)
              (by cases i <;> simp [isStraightLine, transStepNext, hi, hsp'] at hSL ⊢) rfl
          · cases i with
            | halt _ | nondet _ => simp [execInstr] at hstep
            | jmp tgt =>
                dsimp only [execInstr] at hstep; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hstep
                exact hDetCont (encodeTranscript tr) (by simp [transStepNext, hi]) rfl
            | jz r tgt =>
                dsimp only [execInstr] at hstep; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hstep
                exact hDetCont (encodeTranscript tr) (by simp [transStepNext, hi]) rfl
            | jtrue r tgt =>
                dsimp only [execInstr] at hstep; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hstep
                exact hDetCont (encodeTranscript tr) (by
                  simp only [transStepNext, hi]
                  cases getReg c.regs r with | nil => rfl | cons b bs => cases b <;> rfl) rfl
            | query qReg tgt =>
                dsimp only [execInstr] at hstep; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hstep
                apply hDetCont (encodeTranscript tr) _ rfl
                simp only [optCons_some, encodeTranscript, transStepNext, hi, unpairWord_pairWord, beq_self_eq_true,
                    ↓reduceIte]
                cases A (getReg c.regs qReg) <;> rfl
            | _ => exact absurd rfl hSL
  | @branchLeft m c c1 c2 cEnd dt tr hc hstep hrest ih =>
      intro regs hInv htrU
      unfold BQMachine.step at hstep
      cases hi : M.code[c.pc]? with
      | none => rw [hi] at hstep; cases hstep
      | some i =>
          rw [hi] at hstep
          cases i with
          | nondet tgt =>
              simp only [execInstr, StepOutcome.branch.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, -⟩
              have hsp := evalSProg_transStepBody_spec hwf hInv
              have hnext : transStepNext M S c (encodeTranscript tr) = .nondet (c.pc + 1) tgt := by
                simp [transStepNext, hi]
              rw [hnext] at hsp
              obtain ⟨regs', t, s, hInv', h5', -, -, hs, f, hf⟩ := hsp
              have hsTM : s ≤ S_TM := le_trans hs (by dsimp only [S_TM]; omega)
              obtain ⟨_, t', s', _, hs', hreach⟩ := evalSProg_sound (M := TM) hInv.hlen hVb hSlice hf
              obtain ⟨n1, hp1⟩ := hreach.toNondetSteps
              have hsp' : regsSpace regs' ≤ S_TM := le_trans hInv'.space_le (by dsimp only [S_TM]; omega)
              obtain ⟨n2, cEnd', hp2, hh2⟩ := ih hhalt hInv' htrU
              have htail : NondetSteps TM emptyOracle S_TM (n2 + 3) ⟨offTail, regs'⟩ cEnd' [] :=
                .step1 hsp' (by rw [hStep0, h5']) (.branchLeft hsp' (hStep2 regs') (.step1 hsp' (hStep3 regs') hp2))
              have htot := (hp1.mono_space (le_trans hs' hsTM)).trans htail
              exact ⟨n1 + (n2 + 3), cEnd', by simpa [offTail, transTailOff, offLoop] using htot, hh2⟩
          | pop _ _ | unpair _ _ _ _ => simp [execInstr] at hstep; split at hstep <;> cases hstep
          | _ => simp [execInstr] at hstep
  | @branchRight m c c1 c2 cEnd dt tr hc hstep hrest ih =>
      intro regs hInv htrU
      unfold BQMachine.step at hstep
      cases hi : M.code[c.pc]? with
      | none => rw [hi] at hstep; cases hstep
      | some i =>
          rw [hi] at hstep
          cases i with
          | nondet tgt =>
              simp only [execInstr, StepOutcome.branch.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, -⟩
              have hsp := evalSProg_transStepBody_spec hwf hInv
              have hnext : transStepNext M S c (encodeTranscript tr) = .nondet (c.pc + 1) tgt := by
                simp [transStepNext, hi]
              rw [hnext] at hsp
              obtain ⟨regs', t, s, hInv', h5', h6', htgtLe, hs, f, hf⟩ := hsp
              have hsTM : s ≤ S_TM := le_trans hs (by dsimp only [S_TM]; omega)
              obtain ⟨_, t', s', _, hs', hreach⟩ := evalSProg_sound (M := TM) hInv.hlen hVb hSlice hf
              obtain ⟨n1, hp1⟩ := hreach.toNondetSteps
              have hsp' : regsSpace regs' ≤ S_TM := le_trans hInv'.space_le (by dsimp only [S_TM]; omega)
              let regs'' := setReg regs' 2 (List.replicate tgt true)
              have hInv'' := hInv'.step_pc_only htgtLe (by simp [hInv'.hlen])
                (getReg_setReg_self (by rw [hInv'.hlen]; omega) _) (fun k hk => getReg_setReg_ne (Ne.symm hk) _)
              have hsp'' : regsSpace regs'' ≤ S_TM := le_trans hInv''.space_le (by dsimp only [S_TM]; omega)
              obtain ⟨n2, cEnd', hp2, hh2⟩ := ih hhalt hInv'' htrU
              have htail : NondetSteps TM emptyOracle S_TM (n2 + 4) ⟨offTail, regs'⟩ cEnd' [] :=
                .step1 hsp' (by rw [hStep0, h5']) (.branchRight hsp' (hStep2 regs')
                  (.step1 hsp' (by rw [hStep4, h6'])
                    (.step1 (c := ⟨offTail + 5, regs''⟩) hsp'' (hStep5 regs'') hp2)))
              have htot := (hp1.mono_space (le_trans hs' hsTM)).trans htail
              exact ⟨n1 + (n2 + 4), cEnd', by simpa [offTail, transTailOff, offLoop] using htot, hh2⟩
          | pop _ _ | unpair _ _ _ _ => simp [execInstr] at hstep; split at hstep <;> cases hstep
          | _ => simp [execInstr] at hstep

/-- **Soundness of `transcriptMachine`:** any accepting path of `transcriptMachine` from `⟨transLoopOff, regs⟩`
on a valid transcript `validTranscript A trCode = true` yields an accepting space-`S` `NondetSteps` path of `M^A`. -/
theorem transcriptMachine_loop_sound {M : BQMachine} {A : Oracle} (hwf : M.WellFormed)
    (cS kS S S_TM : Nat) :
    ∀ (n : Nat) {c : Cfg} {trCode : Word} {regs : List Word} {cEnd' : Cfg} {tr' : List (Word × Bool)},
      TransInv M S c trCode regs → validTranscript A trCode = true →
      NondetSteps (transcriptMachine M cS kS) emptyOracle S_TM n ⟨transLoopOff M cS kS, regs⟩ cEnd' tr' →
      (transcriptMachine M cS kS).step emptyOracle cEnd' = .halt true →
      ∃ nM cEndM trM, NondetSteps M A S nM c cEndM trM ∧ M.step A cEndM = .halt true := by
  let TM := transcriptMachine M cS kS
  let offLoop := transLoopOff M cS kS
  let offTail := transTailOff M cS kS
  have hSlice := transcriptMachine_slice_body M cS kS
  have hVb := validDet_transStepBody hwf
  have hStep0 := fun r => (transcriptMachine_tail_steps M cS kS r).1
  have hStep1 := fun r => (transcriptMachine_tail_steps M cS kS r).2.1
  have hStep2 := fun r => (transcriptMachine_tail_steps M cS kS r).2.2.1
  have hStep3 := fun r => (transcriptMachine_tail_steps M cS kS r).2.2.2.1
  have hStep4 := fun r => (transcriptMachine_tail_steps M cS kS r).2.2.2.2.1
  have hStep5 := fun r => (transcriptMachine_tail_steps M cS kS r).2.2.2.2.2
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro c trCode regs cEnd' tr' hInv hval hpath hhalt
      have hsp := evalSProg_transStepBody_spec hwf hInv
      cases hnext : transStepNext M S c trCode with
      | halt b =>
          rw [hnext] at hsp; obtain ⟨t, s, -, f, hf⟩ := hsp
          cases b with
          | false =>
              obtain ⟨f', r, hrun, hans, -, -, -⟩ := evalSProg_sound (M := TM) hInv.hlen hVb hSlice hf
              have hEq := runDetFuel_nondetSteps_unique hpath hhalt hrun
              rw [hans] at hEq; cases hEq
          | true =>
              have hcode : M.code[c.pc]? = some (.halt true) := by
                unfold transStepNext at hnext
                cases hi : M.code[c.pc]? with
                | none => rw [hi] at hnext; cases hnext
                | some i =>
                    rw [hi] at hnext
                    cases i with
                    | halt b' => simp at hnext; subst hnext; rfl
                    | query _ _ =>
                        dsimp only at hnext
                        cases h1 : unpairWord trCode with
                        | none => rw [h1] at hnext; cases hnext
                        | some p1 =>
                            rcases p1 with ⟨e, rest⟩; rw [h1] at hnext; dsimp only at hnext
                            cases h2 : unpairWord e with
                            | none => rw [h2] at hnext; cases hnext
                            | some p2 =>
                                rcases p2 with ⟨q, bW⟩; rw [h2] at hnext; dsimp only at hnext
                                split at hnext
                                · cases bW with
                                  | nil => cases hnext
                                  | cons b0 bs0 => cases bs0 with | nil => cases b0 <;> cases hnext | cons _ _ => cases
                                      b0 <;> cases hnext
                                · cases hnext
                    | _ => simp at hnext; try split at hnext <;> cases hnext
              exact ⟨0, c, [], .refl hInv.hspace, (step_eq_halt_true_iff M A c).mpr hcode⟩
      | det c' trCode' =>
          rw [hnext] at hsp; obtain ⟨regs', t, s, hInv', h5', -, -, f, hf⟩ := hsp
          obtain ⟨_, t', s', _, _, hreach⟩ := evalSProg_sound (M := TM) hInv.hlen hVb hSlice hf
          rcases detReach_nil_nondetSteps_split hreach hpath with ⟨-, hnh⟩ | ⟨n1, hn1, hp1⟩
          · exact absurd hhalt (hnh true)
          · have hp1' : NondetSteps TM emptyOracle S_TM n1 ⟨offTail, regs'⟩ cEnd' tr' := by
              simpa [offTail, transTailOff, offLoop] using hp1
            cases hp1' with
            | refl _ => rw [hStep0] at hhalt; cases hhalt
            | branchLeft _ hs _ => rw [hStep0] at hs; cases hs
            | branchRight _ hs _ => rw [hStep0] at hs; cases hs
            | step1 _ hs0 hp2 =>
                rw [hStep0, h5'] at hs0; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hs0
                cases hp2 with
                | refl _ => rw [hStep1] at hhalt; cases hhalt
                | branchLeft _ hs _ => rw [hStep1] at hs; cases hs
                | branchRight _ hs _ => rw [hStep1] at hs; cases hs
                | step1 _ hs1 hp3 =>
                    rw [hStep1] at hs1; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hs1
                    have hMstep : ∃ dt qOpt, M.step A c = .step1 c' dt qOpt ∧ validTranscript A trCode' = true := by
                      unfold transStepNext at hnext; unfold BQMachine.step
                      cases hi : M.code[c.pc]? with
                      | none => rw [hi] at hnext; cases hnext
                      | some i =>
                          rw [hi] at hnext
                          by_cases hSL : isStraightLine i = true
                          · have hEq : (if regsSpace (execStraight i c.regs).1 ≤ S then
                                TransStepOut.det ⟨c.pc + 1, (execStraight i c.regs).1⟩ trCode else .halt false) =
                                .det c' trCode' := by cases i <;> simp [isStraightLine] at hSL hnext ⊢ <;> exact hnext
                            split at hEq
                            · cases hEq; exact ⟨_, none, execInstr_eq_execStraight hSL A c.pc c.regs, hval⟩
                            · cases hEq
                          · cases i with
                            | halt _ | nondet _ => cases hnext
                            | jmp tgt => cases hnext; exact ⟨1, none, rfl, hval⟩
                            | jz r tgt => cases hnext; exact ⟨1, none, rfl, hval⟩
                            | jtrue r tgt => cases hnext; exact ⟨1, none, rfl, hval⟩
                            | query qReg tgt =>
                                dsimp only at hnext
                                cases h1 : unpairWord trCode with
                                | none => rw [h1] at hnext; cases hnext
                                | some p1 =>
                                    rcases p1 with ⟨e, rest⟩; rw [h1] at hnext; dsimp only at hnext
                                    cases h2 : unpairWord e with
                                    | none => rw [h2] at hnext; cases hnext
                                    | some p2 =>
                                        rcases p2 with ⟨q, bW⟩; rw [h2] at hnext; dsimp only at hnext
                                        cases hq : (getReg c.regs qReg == q) with
                                        | false => rw [hq] at hnext; cases hnext
                                        | true =>
                                            rw [hq] at hnext
                                            have hqEq : getReg c.regs qReg = q := beq_iff_eq.mp hq
                                            obtain ⟨hbA, hvalRest⟩ := validTranscript_step hval h1 h2
                                            rw [hbA] at hnext
                                            cases hAq : A q with
                                            | true =>
                                                rw [hAq] at hnext; cases hnext
                                                exact ⟨1, some (q, true), by simp [execInstr, hqEq, hAq], hvalRest⟩
                                            | false =>
                                                rw [hAq] at hnext; cases hnext
                                                exact ⟨1, some (q, false), by simp [execInstr, hqEq, hAq], hvalRest⟩
                            | _ => exact absurd rfl hSL
                    obtain ⟨dt, qOpt, hMs, hval'⟩ := hMstep
                    obtain ⟨nM, cEndM, trM, hpM, hhM⟩ := ih _ (by omega) hInv' hval' hp3 hhalt
                    exact ⟨nM + 1, cEndM, optCons qOpt trM, .step1 hInv.hspace hMs hpM, hhM⟩
      | nondet pc1 pc2 =>
          rw [hnext] at hsp; obtain ⟨regs', t, s, hInv', h5', h6', hpc2Le, -, f, hf⟩ := hsp
          have hcode : M.code[c.pc]? = some (.nondet pc2) ∧ pc1 = c.pc + 1 := by
            unfold transStepNext at hnext
            cases hi : M.code[c.pc]? with
            | none => rw [hi] at hnext; cases hnext
            | some i =>
                rw [hi] at hnext
                cases i with
                | nondet tgt => cases hnext; exact ⟨rfl, rfl⟩
                | query _ _ =>
                    dsimp only at hnext
                    cases h1 : unpairWord trCode with
                    | none => rw [h1] at hnext; cases hnext
                    | some p1 =>
                        rcases p1 with ⟨e, rest⟩; rw [h1] at hnext; dsimp only at hnext
                        cases h2 : unpairWord e with
                        | none => rw [h2] at hnext; cases hnext
                        | some p2 =>
                            rcases p2 with ⟨q, bW⟩; rw [h2] at hnext; dsimp only at hnext
                            split at hnext
                            · cases bW with
                              | nil => cases hnext
                              | cons b0 bs0 => cases bs0 with | nil => cases b0 <;> cases hnext | cons _ _ => cases b0
                                  <;> cases hnext
                            · cases hnext
                | _ => simp at hnext; try split at hnext <;> cases hnext
          rcases hcode with ⟨hcode, rfl⟩
          have hMbr : M.step A c = .branch ⟨c.pc + 1, c.regs⟩ ⟨pc2, c.regs⟩ 1 := by
            simp [BQMachine.step, hcode, execInstr]
          obtain ⟨_, t', s', _, _, hreach⟩ := evalSProg_sound (M := TM) hInv.hlen hVb hSlice hf
          rcases detReach_nil_nondetSteps_split hreach hpath with ⟨-, hnh⟩ | ⟨n1, hn1, hp1⟩
          · exact absurd hhalt (hnh true)
          · have hp1' : NondetSteps TM emptyOracle S_TM n1 ⟨offTail, regs'⟩ cEnd' tr' := by
              simpa [offTail, transTailOff, offLoop] using hp1
            cases hp1' with
            | refl _ => rw [hStep0] at hhalt; cases hhalt
            | branchLeft _ hs _ => rw [hStep0] at hs; cases hs
            | branchRight _ hs _ => rw [hStep0] at hs; cases hs
            | step1 _ hs0 hp2 =>
                rw [hStep0, h5'] at hs0; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hs0
                cases hp2 with
                | refl _ => rw [hStep2] at hhalt; cases hhalt
                | step1 _ hs _ => rw [hStep2] at hs; cases hs
                | branchLeft _ hs2 hp3 =>
                    rw [hStep2] at hs2; obtain ⟨rfl, rfl, -⟩ := StepOutcome.branch.inj hs2
                    cases hp3 with
                    | refl _ => rw [hStep3] at hhalt; cases hhalt
                    | branchLeft _ hs _ => rw [hStep3] at hs; cases hs
                    | branchRight _ hs _ => rw [hStep3] at hs; cases hs
                    | step1 _ hs3 hp4 =>
                        rw [hStep3] at hs3; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hs3
                        obtain ⟨nM, cEndM, trM, hpM, hhM⟩ := ih _ (by omega) hInv' hval hp4 hhalt
                        exact ⟨nM + 1, cEndM, trM, .branchLeft hInv.hspace hMbr hpM, hhM⟩
                | branchRight _ hs2 hp3 =>
                    rw [hStep2] at hs2; obtain ⟨rfl, rfl, -⟩ := StepOutcome.branch.inj hs2
                    cases hp3 with
                    | refl _ => rw [hStep4] at hhalt; cases hhalt
                    | branchLeft _ hs _ => rw [hStep4] at hs; cases hs
                    | branchRight _ hs _ => rw [hStep4] at hs; cases hs
                    | step1 _ hs4 hp4 =>
                        rw [hStep4, h6'] at hs4; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hs4
                        cases hp4 with
                        | refl _ => rw [hStep5] at hhalt; cases hhalt
                        | branchLeft _ hs _ => rw [hStep5] at hs; cases hs
                        | branchRight _ hs _ => rw [hStep5] at hs; cases hs
                        | step1 _ hs5 hp5 =>
                            rw [hStep5] at hs5; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hs5
                            have hInv'' := hInv'.step_pc_only hpc2Le (by simp [hInv'.hlen])
                              (getReg_setReg_self (by rw [hInv'.hlen]; omega) _) (fun k hk => getReg_setReg_ne
                                  (Ne.symm hk) _)
                            obtain ⟨nM, cEndM, trM, hpM, hhM⟩ := ih _ (by omega) hInv'' hval hp5 hhalt
                            exact ⟨nM + 1, cEndM, trM, .branchRight hInv.hspace hMbr hpM, hhM⟩

open Classical in
/-- Oracle-free transcript-consistency language decided by `transcriptMachine M cS kS` in `InNPSPACE emptyOracle`. -/
noncomputable def consistentLang (M : BQMachine) (cS kS : Nat) : Word → Bool := fun u =>
  decide (NondetAcceptsSpace (transcriptMachine M cS kS) emptyOracle u (simSpace M cS kS u.length))

open Classical in
/-- `consistentLang M cS kS` lies in `InPSPACE0` (via `InNPSPACE emptyOracle` and Savitch). -/
theorem consistentLang_inPSPACE0 {M : BQMachine} (hwf : M.WellFormed) (cS kS : Nat) :
    InPSPACE0 (consistentLang M cS kS) :=
  inNPSPACE_subset_inPSPACE ⟨transcriptMachine M cS kS, simSpaceConst M cS kS, max kS 1,
    transcriptMachine_wellFormed hwf cS kS, fun u => by
      dsimp only [consistentLang, simSpace]
      exact iff_of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))⟩

/-- Completeness of `consistentLang` for accepting `NondetSteps` paths of `M^A`. -/
theorem consistentLang_complete {M : BQMachine} {A : Oracle} (hwf : M.WellFormed) (cS kS : Nat)
    {x : Word} {n : Nat} {cEnd : Cfg} {tr : List (Word × Bool)}
    (hpath : NondetSteps M A (cS * (x.length + 1) ^ kS) n (M.initCfg x) cEnd tr)
    (hhalt : M.step A cEnd = .halt true) :
    consistentLang M cS kS (pairWord x (encodeTranscript tr)) = true := by
  let u := pairWord x (encodeTranscript tr)
  have hxle : x.length ≤ cS * (x.length + 1) ^ kS := by
    have := nondetSteps_start_space_le hpath
    simpa [BQMachine.initCfg, Cfg.space, regsSpace_initRegs_eq hwf.1 x] using this
  have hpro := evalSProg_transPrologue hwf cS kS u
  simp only [u, unpairWord_pairWord, hxle, ↓reduceIte] at hpro
  obtain ⟨regs, tP, sP, hInv, hxU, htrU, hsP, fP, hfP⟩ := hpro
  have hDom := (simSpace_dominates M cS kS u.length).1
  have hSle : cS * (x.length + 1) ^ kS ≤ cS * (u.length + 1) ^ kS :=
    Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by dsimp only [u] at hxU ⊢; omega) kS)
  obtain ⟨_, tP', sP', _, hsP', hreachP⟩ := evalSProg_sound (M := transcriptMachine M cS kS)
    (initRegs_length _ _) (validDet_transPrologue hwf cS kS) (transcriptMachine_slice_prologue M cS kS) hfP
  obtain ⟨n1, hp1⟩ := hreachP.toNondetSteps
  obtain ⟨n2, cEnd', hp2, hh2⟩ := transcriptMachine_loop_complete hwf cS kS (cS * (x.length + 1) ^ kS) u.length
    hSle hpath hhalt hInv htrU
  have htot := (hp1.mono_space (le_trans hsP' (le_trans hsP (le_trans (by dsimp only [u]; omega) hDom)))).trans
      (by simpa [transLoopOff] using hp2)
  simp only [consistentLang, decide_eq_true_eq]
  exact ⟨n1 + n2, cEnd', [], by simpa [BQMachine.initCfg, u] using htot, hh2⟩

/-- Soundness of `consistentLang`: accepting `pairWord x trCode` with `validTranscript A trCode = true`
implies `NondetAcceptsSpace M A x (cS * (|x| + 1)^kS)`. -/
theorem consistentLang_sound {M : BQMachine} {A : Oracle} (hwf : M.WellFormed) (cS kS : Nat)
    {x trCode : Word} (hval : validTranscript A trCode = true)
    (hacc : consistentLang M cS kS (pairWord x trCode) = true) :
    ∃ n cEnd tr, NondetSteps M A (cS * (x.length + 1) ^ kS) n (M.initCfg x) cEnd tr ∧
      M.step A cEnd = .halt true := by
  let u := pairWord x trCode
  simp only [consistentLang, decide_eq_true_eq] at hacc
  obtain ⟨n, cEnd', tr', hpath, hhalt⟩ := hacc
  have hpro := evalSProg_transPrologue hwf cS kS u
  simp only [u, unpairWord_pairWord] at hpro
  split at hpro
  · obtain ⟨regs, tP, sP, hInv, -, -, -, fP, hfP⟩ := hpro
    obtain ⟨_, tP', sP', _, _, hreachP⟩ := evalSProg_sound (M := transcriptMachine M cS kS)
      (initRegs_length _ _) (validDet_transPrologue hwf cS kS) (transcriptMachine_slice_prologue M cS kS) hfP
    rcases detReach_nil_nondetSteps_split hreachP hpath with ⟨-, hnh⟩ | ⟨n1, -, hp1⟩
    · exact absurd hhalt (hnh true)
    · exact transcriptMachine_loop_sound hwf cS kS _ _ n1 hInv hval (by simpa [transLoopOff] using hp1) hhalt
  · obtain ⟨tP, sP, -, fP, hfP⟩ := hpro
    obtain ⟨f', r, hrun, hans, -, -, -⟩ := evalSProg_sound (M := transcriptMachine M cS kS)
      (initRegs_length _ _) (validDet_transPrologue hwf cS kS) (transcriptMachine_slice_prologue M cS kS) hfP
    have hEq := runDetFuel_nondetSteps_unique hpath hhalt hrun
    rw [hans] at hEq; cases hEq

/-- Time-bounded specification of `subLenLoopProg`: runs in `≤ 8 * |get tmpA| + 1` steps. -/
theorem evalSProg_subLenLoopProg_time (A : Oracle) (tmpA tmpB okReg : Nat) (regs : List Word)
    (hta : tmpA < regs.length) (htb : tmpB < regs.length) (ho : okReg < regs.length)
    (hab : tmpA ≠ tmpB) (hao : tmpA ≠ okReg) (hbo : tmpB ≠ okReg)
    (b0 : Bool) (hok0 : getReg regs okReg = [b0]) :
    ∃ regs' t s, regs'.length = regs.length ∧
      getReg regs' okReg = [b0 && decide ((getReg regs tmpA).length ≤ (getReg regs tmpB).length)] ∧
      (∀ r, r ≠ tmpA → r ≠ tmpB → r ≠ okReg → getReg regs' r = getReg regs r) ∧
      t ≤ 8 * (getReg regs tmpA).length + 1 ∧
      EvalSProg A (subLenLoopProg tmpA tmpB okReg) regs (.cont regs' t s []) := by
  generalize hw : getReg regs tmpA = wa
  induction wa generalizing regs b0 with
  | nil =>
      exact ⟨regs, 1, regsSpace regs, rfl, by simp [hok0], fun _ _ _ _ => rfl, by omega,
        EvalSProg.whileNonEmpty_nil hw⟩
  | cons a rest ih =>
      let r1 := setReg regs tmpA rest
      have h1 : EvalSProg A (.instr (.drop tmpA)) regs (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
        simpa [execStraight, hw, r1] using EvalSProg.straight (A := A) (i := .drop tmpA) rfl regs
      cases hwb : getReg regs tmpB with
      | nil =>
          let r2 := setReg r1 okReg []; let r3 := setReg r2 okReg [false]
          have h2 : EvalSProg A (.instr (.clear okReg)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
            simpa [execStraight, r2] using EvalSProg.straight (A := A) (i := .clear okReg) rfl r1
          have h3 : EvalSProg A (.instr (.push okReg false)) r2 (.cont r3 1 (max (regsSpace r2) (regsSpace r3)) []) :=
              by
            have hg : getReg r2 okReg = [] := getReg_setReg_self (by simp [r1]; omega) []
            simpa [execStraight, hg, r3] using EvalSProg.straight (A := A) (i := .push okReg false) rfl r2
          have hif := EvalSProg.ifEmpty_nil_cont (pNE := .instr (.drop tmpB))
            (by rw [getReg_setReg_ne hab, hwb]) (h2.seq_cont h3)
          obtain ⟨r', t', s', hlen', ho', hoth', ht', hev'⟩ :=
            ih r3 (by simp [r3, r2, r1]; omega) (by simp [r3, r2, r1]; omega) (by simp [r3, r2, r1]; omega) false
              (getReg_setReg_self (by simp [r2, r1]; omega) [false])
              (by rw [getReg_setReg_ne hao.symm, getReg_setReg_ne hao.symm, getReg_setReg_self hta])
          refine ⟨r', _, _, by simpa [r3, r2, r1] using hlen', by rw [ho']; simp,
            fun r h1' h2' h3' => by
              rw [hoth' r h1' h2' h3', getReg_setReg_ne h3'.symm, getReg_setReg_ne h3'.symm, getReg_setReg_ne h1'.symm],
            ?_, EvalSProg.whileNonEmpty_step (by rw [hw]; simp) (h1.seq_cont hif) hev'⟩
          simp only [List.length_cons] at *; omega
      | cons b brest =>
          let r2 := setReg r1 tmpB brest
          have h2 : EvalSProg A (.instr (.drop tmpB)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
            have hg : getReg r1 tmpB = b :: brest := by rw [getReg_setReg_ne hab, hwb]
            simpa [execStraight, hg, r2] using EvalSProg.straight (A := A) (i := .drop tmpB) rfl r1
          have hif := EvalSProg.ifEmpty_cons_cont (pE := .seq (.instr (.clear okReg)) (.instr (.push okReg false)))
            (by rw [getReg_setReg_ne hab, hwb]; simp) h2
          obtain ⟨r', t', s', hlen', ho', hoth', ht', hev'⟩ :=
            ih r2 (by simp [r2, r1]; omega) (by simp [r2, r1]; omega) (by simp [r2, r1]; omega) b0
              (by rw [getReg_setReg_ne hbo, getReg_setReg_ne hao, hok0])
              (by rw [getReg_setReg_ne hab.symm, getReg_setReg_self hta])
          have htb2 : getReg r2 tmpB = brest := getReg_setReg_self (by simp [r1]; omega) brest
          refine ⟨r', _, _, by simpa [r2, r1] using hlen',
            by rw [ho', htb2]; simp only [List.length_cons, Nat.add_le_add_iff_right],
            fun r h1' h2' h3' => by rw [hoth' r h1' h2' h3', getReg_setReg_ne h2'.symm, getReg_setReg_ne h1'.symm],
            ?_, EvalSProg.whileNonEmpty_step (by rw [hw]; simp) (h1.seq_cont hif) hev'⟩
          simp only [List.length_cons] at *; omega

/-- Oracle-checking loop verifying `validTranscript A (getReg regs 2) = true` in `O(|trCode|)` time. -/
def checkTransLoop : SProg :=
  .whileNonEmpty 2 (seqList [
    .instr (.unpair 2 5 2 8),
    .ifHead 8 (seqList [
      .instr (.unpair 5 6 7 8),
      .ifHead 8 (
        .queryBranch 6
          (seqList [setBoolProg 9 true, .instr (.eq 7 9 8), .ifHead 8 .skip (.instr (.halt false))])
          (seqList [setBoolProg 9 false, .instr (.eq 7 9 8), .ifHead 8 .skip (.instr (.halt false))])
      ) (.instr (.halt false))
    ]) (.instr (.halt false))
  ])

/-- `ValidDet` for `checkTransLoop`. -/
theorem validDet_checkTransLoop {R : Nat} (hR : 11 ≤ R) : ValidDet R checkTransLoop :=
  ⟨by omega, ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩, by omega,
    ⟨⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩, by omega,
      ⟨by omega,
        ⟨validDet_setBoolProg (by omega) true, ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
          by omega, trivial, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩,
        ⟨validDet_setBoolProg (by omega) false, ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
          by omega, trivial, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩⟩,
      ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩,
    ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩

/-- Exact `EvalSProg` specification of `checkTransLoop`: on `getReg regs 2 = w`, if `validTranscript A w = true`
it continues preserving registers `1, 3, 4` in quadratic time `≤ 10 * w.length * w.length + 20 * w.length + 1`,
else it halts `false` in `≤ 10 * w.length * w.length + 20 * w.length + 16`. -/
theorem evalSProg_checkTransLoop (A : Oracle) :
    ∀ (k : Nat) (w : Word) (regs : List Word), w.length ≤ k → 11 ≤ regs.length → getReg regs 2 = w →
      if validTranscript A w = true then
        ∃ regs' t s tr, regs'.length = regs.length ∧
          getReg regs' 1 = getReg regs 1 ∧ getReg regs' 3 = getReg regs 3 ∧ getReg regs' 4 = getReg regs 4 ∧
          t ≤ 10 * (w.length * w.length) + 20 * w.length + 1 ∧ EvalSProg A checkTransLoop regs (.cont regs' t s tr)
      else
        ∃ t s tr, t ≤ 10 * (w.length * w.length) + 20 * w.length + 16 ∧
          EvalSProg A checkTransLoop regs (.halted false t s tr) := by
  intro k
  induction k with
  | zero =>
      intro w regs hw _ h2
      cases w with
      | nil =>
          simp only [validTranscript, validTranscriptGo, ↓reduceIte]
          exact ⟨regs, 1, regsSpace regs, [], rfl, rfl, rfl, rfl, le_rfl, EvalSProg.whileNonEmpty_nil h2⟩
      | cons _ _ => simp at hw
  | succ k ih =>
      intro w regs hw hlen h2
      cases w with
      | nil =>
          simp only [validTranscript, validTranscriptGo, ↓reduceIte]
          exact ⟨regs, 1, regsSpace regs, [], rfl, rfl, rfl, rfl, le_rfl, EvalSProg.whileNonEmpty_nil h2⟩
      | cons hd tl =>
          have hne2 : getReg regs 2 ≠ [] := by rw [h2]; simp
          have hevU1 := EvalSProg.straight (A := A) (i := .unpair 2 5 2 8) rfl regs
          cases hu1 : unpairWord (hd :: tl) with
          | none =>
              have hvalF : validTranscript A (hd :: tl) = false := by rw [validTranscript_cons]; simp [hu1]
              simp only [hvalF, Bool.false_eq_true, ↓reduceIte]
              let r1 := setReg regs 8 [false]
              have hev1 : EvalSProg A (.instr (.unpair 2 5 2 8)) regs (.cont r1 ((hd :: tl).length +
                  2) (max (regsSpace regs) (regsSpace r1)) []) := by
                simpa [execStraight, h2, hu1, r1] using hevU1
              have h8_1 : getReg r1 8 = [false] := getReg_setReg_self (by omega) _
              refine ⟨_, _, _, ?_, evalSProg_whileNonEmpty_bodyHalt hne2
                (hev1.seq_halt (EvalSProg.ifHead_false_halt (by intro rr; rw [h8_1]; simp)
                    (EvalSProg.halt A false r1)))⟩
              simp; omega
          | some p1 =>
              rcases p1 with ⟨entry, rest⟩
              have hsum1 : 2 * entry.length + rest.length + 1 = (hd :: tl).length := unpairWord_length_sum hu1
              let r1 := setReg (setReg (setReg regs 5 entry) 2 rest) 8 [true]
              have hev1 : EvalSProg A (.instr (.unpair 2 5 2 8)) regs (.cont r1 ((hd :: tl).length +
                  2) (max (regsSpace regs) (regsSpace r1)) []) := by
                simpa [execStraight, h2, hu1, r1] using hevU1
              have hlen1 : r1.length = regs.length := by simp [r1]
              have h5_1 : getReg r1 5 = entry := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by omega) _
              have h2_1 : getReg r1 2 = rest := by
                rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by simp; omega) _
              have h8_1 : getReg r1 8 = [true] := getReg_setReg_self (by simp; omega) _
              have hevU2 := EvalSProg.straight (A := A) (i := .unpair 5 6 7 8) rfl r1
              cases hu2 : unpairWord entry with
              | none =>
                  have hvalF : validTranscript A (hd :: tl) = false := by rw [validTranscript_cons]; simp [hu1, hu2]
                  simp only [hvalF, Bool.false_eq_true, ↓reduceIte]
                  let r2 := setReg r1 8 [false]
                  have hev2 : EvalSProg A (.instr (.unpair 5 6 7 8)) r1 (.cont r2 (entry.length +
                      2) (max (regsSpace r1) (regsSpace r2)) []) := by
                    simpa [execStraight, h5_1, hu2, r2] using hevU2
                  have h8_2 : getReg r2 8 = [false] := getReg_setReg_self (by omega) _
                  refine ⟨_, _, _, ?_, evalSProg_whileNonEmpty_bodyHalt hne2
                    (hev1.seq_halt (EvalSProg.ifHead_true_halt h8_1 (hev2.seq_halt
                      (EvalSProg.ifHead_false_halt (by intro rr; rw [h8_2]; simp) (EvalSProg.halt A false r2)))))⟩
                  omega
              | some p2 =>
                  rcases p2 with ⟨q, bWord⟩
                  have hsum2 : 2 * q.length + bWord.length + 1 = entry.length := unpairWord_length_sum hu2
                  let r2 := setReg (setReg (setReg r1 6 q) 7 bWord) 8 [true]
                  have hev2 : EvalSProg A (.instr (.unpair 5 6 7 8)) r1 (.cont r2 (entry.length +
                      2) (max (regsSpace r1) (regsSpace r2)) []) := by
                    simpa [execStraight, h5_1, hu2, r2] using hevU2
                  have hlen2 : r2.length = regs.length := by simp [r2, hlen1]
                  have h6_2 : getReg r2 6 = q := by
                    rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by omega) _
                  have h7_2 : getReg r2 7 = bWord := by
                    rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by simp [hlen1]; omega) _
                  have h8_2 : getReg r2 8 = [true] := getReg_setReg_self (by simp [hlen1]; omega) _
                  let r3 := setReg r2 9 [A q]
                  have hev3 := evalSProg_setBoolProg A 9 (A q) r2 (by omega)
                  have h7_3 : getReg r3 7 = bWord := by rw [getReg_setReg_ne (by omega), h7_2]
                  have h9_3 : getReg r3 9 = [A q] := getReg_setReg_self (by omega) _
                  let r4 := setReg r3 8 [bWord == [A q]]
                  have hev4 : EvalSProg A (.instr (.eq 7 9 8)) r3 (.cont r4 (bWord.length + 1 +
                      1) (max (regsSpace r3) (regsSpace r4)) []) := by
                    simpa [execStraight, h7_3, h9_3, r4] using EvalSProg.straight (A := A) (i := .eq 7 9 8) rfl r3
                  have h8_4 : getReg r4 8 = [bWord == [A q]] := getReg_setReg_self (by simp [r3, hlen2]; omega) _
                  cases hbeq : (bWord == [A q]) with
                  | false =>
                      have hvalF : validTranscript A (hd :: tl) = false := by
                        rw [validTranscript_cons]; simp [hu1, hu2, hbeq]
                      simp only [hvalF, Bool.false_eq_true, ↓reduceIte]
                      have hevBranch : ∃ tB sB trB, tB ≤ bWord.length + 8 ∧
                          EvalSProg A (.queryBranch 6
                            (seqList [setBoolProg 9 true, .instr (.eq 7 9 8), .ifHead 8 .skip (.instr (.halt false))])
                            (seqList [setBoolProg 9 false, .instr (.eq 7 9 8), .ifHead 8 .skip (.instr (.halt false))]))
                            r2 (.halted false tB sB trB) := by
                        have hih := EvalSProg.ifHead_false_halt (pT := .skip) (by intro rr; rw [h8_4, hbeq]; simp)
                          (EvalSProg.halt A false r4)
                        cases hAq : A q with
                        | true =>
                            have hev3' : EvalSProg A (setBoolProg 9 true) r2 (.cont r3 2
                                (max (max (regsSpace r2) (regsSpace (setReg r2 9 [])))
                                  (max (regsSpace (setReg r2 9 [])) (regsSpace r3))) []) := by
                              simpa [r3, hAq] using hev3
                            refine ⟨_, _, _, ?_, evalSProg_queryBranch_true_halt (by rw [h6_2, hAq])
                              (hev3'.seq_halt (hev4.seq_halt hih))⟩
                            omega
                        | false =>
                            have hev3' : EvalSProg A (setBoolProg 9 false) r2 (.cont r3 2
                                (max (max (regsSpace r2) (regsSpace (setReg r2 9 [])))
                                  (max (regsSpace (setReg r2 9 [])) (regsSpace r3))) []) := by
                              simpa [r3, hAq] using hev3
                            refine ⟨_, _, _, ?_, evalSProg_queryBranch_false_halt (by rw [h6_2, hAq])
                              (hev3'.seq_halt (hev4.seq_halt hih))⟩
                            omega
                      obtain ⟨tB, sB, trB, htB, hevB⟩ := hevBranch
                      refine ⟨_, _, _, ?_, evalSProg_whileNonEmpty_bodyHalt hne2
                        (hev1.seq_halt (EvalSProg.ifHead_true_halt h8_1 (hev2.seq_halt
                            (EvalSProg.ifHead_true_halt h8_2 hevB))))⟩
                      omega
                  | true =>
                      have hvalEq : validTranscript A (hd :: tl) = validTranscript A rest := by
                        rw [validTranscript_cons]; simp [hu1, hu2, hbeq]
                      have hevBranch : ∃ tB sB trB, tB ≤ bWord.length + 8 ∧
                          EvalSProg A (.queryBranch 6
                            (seqList [setBoolProg 9 true, .instr (.eq 7 9 8), .ifHead 8 .skip (.instr (.halt false))])
                            (seqList [setBoolProg 9 false, .instr (.eq 7 9 8), .ifHead 8 .skip (.instr (.halt false))]))
                            r2 (.cont r4 tB sB trB) := by
                        have hih := EvalSProg.ifHead_true_cont (pF := .instr (.halt false))
                          (by rw [h8_4, hbeq]) (EvalSProg.skip A r4)
                        cases hAq : A q with
                        | true =>
                            have hev3' : EvalSProg A (setBoolProg 9 true) r2 (.cont r3 2
                                (max (max (regsSpace r2) (regsSpace (setReg r2 9 [])))
                                  (max (regsSpace (setReg r2 9 [])) (regsSpace r3))) []) := by
                              simpa [r3, hAq] using hev3
                            refine ⟨_, _, _, ?_, EvalSProg.queryBranch_true_cont (by rw [h6_2, hAq])
                              (hev3'.seq_cont (hev4.seq_cont hih))⟩
                            omega
                        | false =>
                            have hev3' : EvalSProg A (setBoolProg 9 false) r2 (.cont r3 2
                                (max (max (regsSpace r2) (regsSpace (setReg r2 9 [])))
                                  (max (regsSpace (setReg r2 9 [])) (regsSpace r3))) []) := by
                              simpa [r3, hAq] using hev3
                            refine ⟨_, _, _, ?_, EvalSProg.queryBranch_false_cont (by rw [h6_2, hAq])
                              (hev3'.seq_cont (hev4.seq_cont hih))⟩
                            omega
                      obtain ⟨tB, sB, trB, htB, hevB⟩ := hevBranch
                      have hevBody := hev1.seq_cont (EvalSProg.ifHead_true_cont (pF := .instr (.halt false)) h8_1
                        (hev2.seq_cont (EvalSProg.ifHead_true_cont (pF := .instr (.halt false)) h8_2 hevB)))
                      have hlen4 : r4.length = regs.length := by simp [r4, r3, hlen2]
                      have h2_4 : getReg r4 2 = rest := by
                        dsimp only [r4, r3, r2]
                        rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                          getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h2_1]
                      have hpres4 : ∀ r, r = 1 ∨ r = 3 ∨ r = 4 → getReg r4 r = getReg regs r := fun r hr => by
                        dsimp only [r4, r3, r2, r1]; rcases hr with rfl | rfl | rfl <;>
                          (repeat rw [getReg_setReg_ne (by omega)])
                      have hrestLt : rest.length + 1 ≤ (hd :: tl).length := by omega
                      have hrec := ih rest r4 (by simp only [List.length_cons] at hw hrestLt; omega) (by omega) h2_4
                      have hsq : rest.length * rest.length + 2 * rest.length + 1 ≤
                          (hd :: tl).length * (hd :: tl).length := by
                        have := Nat.mul_le_mul hrestLt hrestLt
                        linarith
                      rw [hvalEq]
                      by_cases hvr : validTranscript A rest = true
                      · simp only [hvr, ↓reduceIte] at hrec ⊢
                        obtain ⟨r', t', s', tr', hlen', h1', h3', h4', ht', hevRest⟩ := hrec
                        refine ⟨r', _, _, _, by omega, by rw [h1', hpres4 1 (Or.inl rfl)],
                          by rw [h3', hpres4 3 (Or.inr (Or.inl rfl))], by rw [h4', hpres4 4 (Or.inr (Or.inr rfl))],
                          ?_, EvalSProg.whileNonEmpty_step hne2 hevBody hevRest⟩
                        omega
                      · simp only [hvr] at hrec ⊢
                        obtain ⟨t', s', tr', ht', hevRest⟩ := hrec
                        refine ⟨_, _, _, ?_, evalSProg_whileNonEmpty_stepHalt hne2 hevBody hevRest⟩
                        omega

/-- Polynomial-time `NP(A)` verifier program combining `checkTransLoop`, an explicit polynomial
witness-length bound check `|w2| ≤ cV * (|pairWord x trCode| + 1)^kV`, and a query-stripped
`InNP0` verifier `V0` for `consistentLang M cS kS`. -/
def npSimVerifierProg (cV kV : Nat) (V0 : BQMachine) : SProg :=
  seqList [
    .instr (.unpair 0 1 2 8),
    .ifHead 8 .skip (.instr (.halt false)),
    .instr (.unpair 2 3 4 8),
    .ifHead 8 .skip (.instr (.halt false)),
    .instr (.copy 3 2),
    checkTransLoop,
    .instr (.pair 1 3 5),
    polyUnaryProg cV kV 5 11 12 13 14 15,
    .instr (.copy 4 12),
    setBoolProg 8 true,
    subLenLoopProg 12 11 8,
    .ifHead 8 .skip (.instr (.halt false)),
    .instr (.pair 5 4 10),
    .subCall V0 16 10 8,
    .ifHead 8 (.instr (.halt true)) (.instr (.halt false))
  ]

/-- `ValidDet` for `npSimVerifierProg cV kV V0`. -/
theorem validDet_npSimVerifierProg (cV kV : Nat) {V0 : BQMachine} (hDet : V0.IsDet) (hwf : V0.WellFormed) :
    ValidDet (16 + V0.numRegs) (npSimVerifierProg cV kV V0) :=
  ⟨⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
    ⟨by omega, trivial, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩,
    ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
    ⟨by omega, trivial, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩,
    ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
    validDet_checkTransLoop (by omega),
    ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
    validDet_polyUnaryProg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
    validDet_setBoolProg (by omega) true,
    validDet_subLenLoopProg (by omega) (by omega) (by omega),
    ⟨by omega, trivial, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩,
    ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
    ⟨hDet, hwf, le_rfl, by omega, by omega⟩,
    ⟨by omega, ⟨trivial, Or.inr ⟨true, rfl⟩⟩, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩⟩

/-- **Forward half of Book (1981) Theorem 4.2 (`NP = PSPACE → ∀ A, NPQUERY(A) ⊆ NP(A)`):**
if every `InPSPACE0` language lies in `InNP0`, then every `InNPBQ A` language lies in `InNP A`. -/
theorem book81_npquery_subset_np_of_np_eq_pspace
    (hEq : ∀ L : Word → Bool, InNP0 L ↔ InPSPACE0 L) {A : Oracle} {L : Word → Bool}
    (hL : InNPBQ A L) : InNP A L := by
  obtain ⟨M, cS, kS, Qfn, hwf, ⟨cQ, kQ, hQ⟩, hqb, hacc⟩ := hL
  have hNP0 : InNP0 (consistentLang M cS kS) := (hEq _).mpr (consistentLang_inPSPACE0 hwf cS kS)
  obtain ⟨V0, T0, cV, kV, hV0Det, hV0wf, ⟨cT0, kT0, hT0⟩, hV0tot, hV0acc⟩ := hNP0
  let D0 := V0.stripQueries
  have hD0Det := V0.stripQueries_isDet hV0Det
  have hD0wf := V0.stripQueries_wellFormed hV0wf
  have hV := validDet_npSimVerifierProg cV kV hD0Det hD0wf
  let R := 16 + D0.numRegs
  let VA := compileMachine R (npSimVerifierProg cV kV D0)
  let polyCost : Nat → Nat := fun m =>
    (kV + 1) * (16 * (2 * m + 3) ^ (kV + 1) + 16) + 8 * (cV + 1) * ((2 * m + 2) ^ kV + 1) + (2 * m + 1) + cV + 14
  let T_VA : Nat → Nat := fun m =>
    cT0 * (4 * m + 4 + 1) ^ kT0 + polyCost m + 10 * (m * m) + 60 * m + 2 * D0.numRegs + 100
  have hTVA_pb : PolyBound T_VA := by
    have h1 : PolyBound (fun m => cT0 * (4 * m + 4 + 1) ^ kT0) :=
      polyBound_comp (f := fun n => cT0 * (n + 1) ^ kT0) ⟨cT0, kT0, fun _ => le_rfl⟩
        (polyBound_add (polyBound_mul (polyBound_const 4) polyBound_id) (polyBound_const 4))
    have hPC : PolyBound polyCost :=
      polyBound_mono (polyBound_comp (f := fun n => (kV + 1) * (16 * (n + 2) ^ (kV + 1) + 16) +
          8 * (cV + 1) * ((n + 1) ^ kV + 1) + n + cV + 14) (polyBound_polyUnaryTime cV kV)
        (polyBound_add (polyBound_mul (polyBound_const 2) polyBound_id) (polyBound_const 1)))
        (fun m => by dsimp only [polyCost]; rfl)
    exact polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add h1 hPC)
      (polyBound_mul (polyBound_const 10) (polyBound_mul polyBound_id polyBound_id)))
      (polyBound_mul (polyBound_const 60) polyBound_id)) (polyBound_const (2 * D0.numRegs))) (polyBound_const 100)
  let cTr := cQ * (4 * cS + 5)
  let kTr := kQ + kS
  let cU := 2 + cTr + 1
  let kU := max 1 kTr
  let cW := 2 * cTr + cV * (cU + 1) ^ kV + 1
  let kW := max kTr (kU * kV)
  have hVA_spec : ∀ u : Word, ∃ b : Bool, DetHaltsTime VA A u (T_VA u.length) b ∧
      (b = true ↔ ∃ x trCode w2, u = pairWord x (pairWord trCode w2) ∧ validTranscript A trCode = true ∧
        w2.length ≤ cV * ((pairWord x trCode).length + 1) ^ kV ∧
        DetHaltsTime V0 emptyOracle (pairWord (pairWord x trCode) w2) (T0 (pairWord
            (pairWord x trCode) w2).length) true) := by
    intro u
    let r0 := initRegs R u
    have hlen0 : r0.length = R := initRegs_length R u
    have h0_0 : getReg r0 0 = u := getReg_initRegs_zero (by dsimp [R]; omega) u
    have hevU1 := EvalSProg.straight (A := A) (i := .unpair 0 1 2 8) rfl r0
    cases hu1 : unpairWord u with
    | none =>
        let r1 := setReg r0 8 [false]
        have hev1 : EvalSProg A (.instr (.unpair 0 1 2 8)) r0 (.cont r1 (u.length +
            2) (max (regsSpace r0) (regsSpace r1)) []) := by
          simpa [execStraight, h0_0, hu1, r1] using hevU1
        have h8_1 : getReg r1 8 = [false] := getReg_setReg_self (by dsimp [R] at hlen0; omega) _
        obtain ⟨f, hf⟩ := hev1.seq_halt (evalSProg_seq_earlyHalt (p2 := _)
          (EvalSProg.ifHead_false_halt (pT := .skip) (by intro rr; rw [h8_1]; simp) (EvalSProg.halt A false r1)))
        obtain ⟨f', res, hrun, hans, htime, -, -⟩ := runDetFuel_compileMachine_of_evalSProg hV hf
        refine ⟨false, ⟨f', res, hrun, hans, le_trans htime (by dsimp [T_VA]; omega)⟩, ?_⟩
        constructor
        · intro h; cases h
        · rintro ⟨x, trCode, w2, rfl, -⟩; simp at hu1
    | some p1 =>
        rcases p1 with ⟨x, w⟩
        have hsum1 : 2 * x.length + w.length + 1 = u.length := unpairWord_length_sum hu1
        let r1 := setReg (setReg (setReg r0 1 x) 2 w) 8 [true]
        have hev1 : EvalSProg A (.instr (.unpair 0 1 2 8)) r0 (.cont r1 (u.length +
            2) (max (regsSpace r0) (regsSpace r1)) []) := by
          simpa [execStraight, h0_0, hu1, r1] using hevU1
        have hlen1 : r1.length = R := by simp [r1, hlen0]
        have h1_1 : getReg r1 1 = x := by
          rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]
          exact getReg_setReg_self (by dsimp [R] at hlen0; omega) _
        have h2_1 : getReg r1 2 = w := by
          rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by dsimp [R] at hlen0; simp [hlen0]; omega) _
        have h8_1 : getReg r1 8 = [true] := getReg_setReg_self (by dsimp [R] at hlen0; simp [hlen0]; omega) _
        have hevSk1 := EvalSProg.ifHead_true_cont (pF := .instr (.halt false)) h8_1 (EvalSProg.skip A r1)
        have hevU2 := EvalSProg.straight (A := A) (i := .unpair 2 3 4 8) rfl r1
        cases hu2 : unpairWord w with
        | none =>
            let r2 := setReg r1 8 [false]
            have hev2 : EvalSProg A (.instr (.unpair 2 3 4 8)) r1 (.cont r2 (w.length +
                2) (max (regsSpace r1) (regsSpace r2)) []) := by
              simpa [execStraight, h2_1, hu2, r2] using hevU2
            have h8_2 : getReg r2 8 = [false] := getReg_setReg_self (by dsimp [R] at hlen1; omega) _
            obtain ⟨f, hf⟩ := hev1.seq_halt (hevSk1.seq_halt (hev2.seq_halt (evalSProg_seq_earlyHalt (p2 := _)
              (EvalSProg.ifHead_false_halt (pT := .skip) (by intro rr; rw [h8_2]; simp) (EvalSProg.halt A false r2)))))
            obtain ⟨f', res, hrun, hans, htime, -, -⟩ := runDetFuel_compileMachine_of_evalSProg hV hf
            refine ⟨false, ⟨f', res, hrun, hans, le_trans htime (by dsimp [T_VA]; omega)⟩, ?_⟩
            constructor
            · intro h; cases h
            · rintro ⟨x', trCode, w2, huEq, -⟩
              have huEq' := unpairWord_sound hu1; rw [huEq'] at huEq
              obtain ⟨-, rfl⟩ := pairWord_injective huEq; simp at hu2
        | some p2 =>
            rcases p2 with ⟨trCode, w2⟩
            have hsum2 : 2 * trCode.length + w2.length + 1 = w.length := unpairWord_length_sum hu2
            have huEq : u = pairWord x (pairWord trCode w2) := by rw [unpairWord_sound hu1, unpairWord_sound hu2]
            let r2 := setReg (setReg (setReg r1 3 trCode) 4 w2) 8 [true]
            have hev2 : EvalSProg A (.instr (.unpair 2 3 4 8)) r1 (.cont r2 (w.length +
                2) (max (regsSpace r1) (regsSpace r2)) []) := by
              simpa [execStraight, h2_1, hu2, r2] using hevU2
            have hlen2 : r2.length = R := by simp [r2, hlen1]
            have h3_2 : getReg r2 3 = trCode := by
              rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]
              exact getReg_setReg_self (by dsimp [R] at hlen1; omega) _
            have h4_2 : getReg r2 4 = w2 := by
              rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by dsimp [R] at hlen1; simp [hlen1]; omega) _
            have h8_2 : getReg r2 8 = [true] := getReg_setReg_self (by dsimp [R] at hlen1; simp [hlen1]; omega) _
            have h1_2 : getReg r2 1 = x := by
              dsimp only [r2]
              rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h1_1]
            have hevSk2 := EvalSProg.ifHead_true_cont (pF := .instr (.halt false)) h8_2 (EvalSProg.skip A r2)
            let r3 := setReg r2 2 trCode
            have hev3 : EvalSProg A (.instr (.copy 3 2)) r2 (.cont r3 (trCode.length +
                1) (max (regsSpace r2) (regsSpace r3)) []) := by
              simpa [execStraight, h3_2, r3] using EvalSProg.straight (A := A) (i := .copy 3 2) rfl r2
            have hlen3 : r3.length = R := by simp [r3, hlen2]
            have h2_3 : getReg r3 2 = trCode := getReg_setReg_self (by dsimp [R] at hlen2; omega) _
            have hchk := evalSProg_checkTransLoop A trCode.length trCode r3 le_rfl (by dsimp [R] at hlen3; omega) h2_3
            split at hchk
            · rename_i hval
              obtain ⟨r4, t4, s4, tr4, hlen4, h1_4, h3_4, h4_4, ht4, hev4⟩ := hchk
              rw [getReg_setReg_ne (by omega), h1_2] at h1_4
              rw [getReg_setReg_ne (by omega), h3_2] at h3_4
              rw [getReg_setReg_ne (by omega), h4_2] at h4_4
              let pXT := pairWord x trCode
              have hpXTlen : pXT.length = 2 * x.length + trCode.length + 1 := pairWord_length _ _
              have hpXTle : pXT.length ≤ 2 * u.length + 1 := by omega
              let r5 := setReg r4 5 pXT
              have hev5 : EvalSProg A (.instr (.pair 1 3 5)) r4 (.cont r5 (2 * x.length + trCode.length +
                  2) (max (regsSpace r4) (regsSpace r5)) []) := by
                simpa [execStraight, h1_4, h3_4, r5, pXT] using EvalSProg.straight (A := A) (i := .pair 1 3 5) rfl r4
              have hlen5 : r5.length = R := by simp [r5, hlen4, hlen3]
              have h5_5 : getReg r5 5 = pXT := getReg_setReg_self (by dsimp [R] at hlen3; omega) _
              have h4_5 : getReg r5 4 = w2 := by rw [getReg_setReg_ne (by omega), h4_4]
              -- polyUnaryProg cV kV 5 11 12 13 14 15
              obtain ⟨r6, t6, s6, hlen6, h11_6, -, -, -, -, hoth6, -, ht6, -, hev6⟩ :=
                evalSProg_polyUnaryProg A cV kV 5 11 12 13 14 15 r5 (by dsimp [R] at hlen5; omega)
                  (by dsimp [R] at hlen5; omega) (by dsimp [R] at hlen5; omega) (by dsimp [R] at hlen5; omega)
                  (by dsimp [R] at hlen5; omega)
                  (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega) (by omega) (by omega)
              rw [h5_5] at h11_6 ht6
              have ht6' : t6 ≤ polyCost u.length := by
                have hA : (pXT.length + 2) ^ (kV + 1) ≤ (2 * u.length + 3) ^ (kV + 1) :=
                    Nat.pow_le_pow_left (by omega) _
                have hB : (pXT.length + 1) ^ kV ≤ (2 * u.length + 2) ^ kV := Nat.pow_le_pow_left (by omega) _
                have hM1 : (kV + 1) * (16 * (pXT.length + 2) ^ (kV + 1) + 16) ≤
                    (kV + 1) * (16 * (2 * u.length + 3) ^ (kV + 1) + 16) := Nat.mul_le_mul_left _ (by omega)
                have hM2 : 8 * (cV + 1) * ((pXT.length + 1) ^ kV + 1) ≤
                    8 * (cV + 1) * ((2 * u.length + 2) ^ kV + 1) := Nat.mul_le_mul_left _ (by omega)
                dsimp only [polyCost]; omega
              have h4_6 : getReg r6 4 = w2 := by
                rw [hoth6 4 (by omega) (by omega) (by omega) (by omega) (by omega), h4_5]
              have h5_6 : getReg r6 5 = pXT := by
                rw [hoth6 5 (by omega) (by omega) (by omega) (by omega) (by omega), h5_5]
              -- copy 4 12; setBoolProg 8 true; subLenLoopProg 12 11 8
              let r7 := setReg r6 12 w2
              have hev7 : EvalSProg A (.instr (.copy 4 12)) r6 (.cont r7 (w2.length +
                  1) (max (regsSpace r6) (regsSpace r7)) []) := by
                simpa [execStraight, h4_6, r7] using EvalSProg.straight (A := A) (i := .copy 4 12) rfl r6
              have hlen7 : r7.length = R := by simp [r7, hlen6, hlen5]
              let r8 := setReg r7 8 [true]
              have hev8 := evalSProg_setBoolProg A 8 true r7 (by dsimp [R] at hlen7; omega)
              have hlen8 : r8.length = R := by simp [r8, hlen7]
              have h12_8 : getReg r8 12 = w2 := by
                rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by dsimp [R] at hlen6 hlen5; omega) _
              have h11_8 : getReg r8 11 = List.replicate (cV * (pXT.length + 1) ^ kV) true := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h11_6]
              have h8_8 : getReg r8 8 = [true] := getReg_setReg_self (by dsimp [R] at hlen7; omega) _
              obtain ⟨r9, t9, s9, hlen9, h8_9, hoth9, ht9, hev9⟩ :=
                evalSProg_subLenLoopProg_time A 12 11 8 r8 (by dsimp [R] at hlen8; omega)
                  (by dsimp [R] at hlen8; omega) (by dsimp [R] at hlen8; omega)
                  (by omega) (by omega) (by omega) true h8_8
              rw [h12_8, h11_8, List.length_replicate, Bool.true_and] at h8_9
              rw [h12_8] at ht9
              by_cases hw2Fit : w2.length ≤ cV * (pXT.length + 1) ^ kV
              · rw [decide_eq_true hw2Fit] at h8_9
                have hevSk3 := EvalSProg.ifHead_true_cont (pF := .instr (.halt false)) h8_9 (EvalSProg.skip A r9)
                have h4_9 : getReg r9 4 = w2 := by
                  rw [hoth9 4 (by omega) (by omega) (by omega), getReg_setReg_ne (by omega),
                      getReg_setReg_ne (by omega), h4_6]
                have h5_9 : getReg r9 5 = pXT := by
                  rw [hoth9 5 (by omega) (by omega) (by omega), getReg_setReg_ne (by omega),
                      getReg_setReg_ne (by omega), h5_6]
                let arg := pairWord pXT w2
                let r10 := setReg r9 10 arg
                have hev10 : EvalSProg A (.instr (.pair 5 4 10)) r9 (.cont r10 (2 * pXT.length + w2.length +
                    2) (max (regsSpace r9) (regsSpace r10)) []) := by
                  simpa [execStraight, h5_9, h4_9, r10,
                      arg] using EvalSProg.straight (A := A) (i := .pair 5 4 10) rfl r9
                have h10_10 : getReg r10 10 = arg := getReg_setReg_self (by dsimp [R] at hlen9 hlen8; omega) _
                obtain ⟨b0, f0, res0, hrun0, hans0, ht0⟩ := hV0tot arg
                have hev11 := EvalSProg.subCall (A := A) (sub := D0) (baseReg := 16) (argReg := 10) (retReg := 8)
                  (regs := r10) (by rw [h10_10]; exact runDetFuel_stripQueries hrun0)
                let r11 := setReg (clearRangeRegs r10 16 D0.numRegs) 8 [res0.ans]
                have h8_11 : getReg r11 8 = [b0] := by
                  rw [← hans0]
                  exact getReg_setReg_self (by dsimp [R] at hlen9 hlen8; simp [r10, hlen9, hlen8]; omega) _
                have hevHalt : ∃ tH sH, tH ≤ 3 ∧
                    EvalSProg A (.ifHead 8 (.instr (.halt true)) (.instr (.halt false))) r11 (.halted b0 tH sH []) := by
                  cases b0 with
                  | true => exact ⟨2, _, by omega,
                      EvalSProg.ifHead_true_halt (by rw [h8_11]) (EvalSProg.halt A true r11)⟩
                  | false => exact ⟨2, _, by omega,
                      EvalSProg.ifHead_false_halt (by intro rr; rw [h8_11]; simp) (EvalSProg.halt A false r11)⟩
                obtain ⟨tH, sH, htH, hev12⟩ := hevHalt
                obtain ⟨fAll, hevAll⟩ := hev1.seq_halt (hevSk1.seq_halt (hev2.seq_halt (hevSk2.seq_halt
                  (hev3.seq_halt (hev4.seq_halt (hev5.seq_halt (hev6.seq_halt (hev7.seq_halt (hev8.seq_halt
                    (hev9.seq_halt (hevSk3.seq_halt (hev10.seq_halt (hev11.seq_halt hev12)))))))))))))
                obtain ⟨f', res, hrun', hans', htime', -, -⟩ := runDetFuel_compileMachine_of_evalSProg hV hevAll
                have hargLen : arg.length ≤ 4 * u.length + 4 := by simp only [arg, pairWord_length]; omega
                have ht0' : res0.time ≤ cT0 * (4 * u.length + 4 + 1) ^ kT0 :=
                  le_trans ht0 (le_trans (hT0 arg.length) (Nat.mul_le_mul_left cT0 (Nat.pow_le_pow_left
                      (by omega) kT0)))
                have ht4sq : trCode.length * trCode.length ≤ u.length * u.length := Nat.mul_le_mul (by omega) (by omega)
                refine ⟨b0, ⟨f', res, hrun', hans', le_trans htime' ?_⟩, ?_⟩
                · dsimp only; rw [h10_10]; dsimp only [T_VA]; omega
                · constructor
                  · intro hb; subst hb; exact ⟨x, trCode, w2, huEq, hval, hw2Fit, f0, res0, hrun0, hans0, ht0⟩
                  · rintro ⟨x', trCode', w2', huEq', -, -, f1, res1, hrun1, hans1, -⟩
                    rw [huEq] at huEq'; obtain ⟨rfl, hwEq⟩ := pairWord_injective huEq'
                    obtain ⟨rfl, rfl⟩ := pairWord_injective hwEq
                    have heq := runDetFuel_unique hrun0 hrun1; rw [heq] at hans0; exact hans0.symm.trans hans1
              · rw [decide_eq_false hw2Fit] at h8_9
                have ht4sq : trCode.length * trCode.length ≤ u.length * u.length := Nat.mul_le_mul (by omega) (by omega)
                obtain ⟨fAll, hevAll⟩ := hev1.seq_halt (hevSk1.seq_halt (hev2.seq_halt (hevSk2.seq_halt
                  (hev3.seq_halt (hev4.seq_halt (hev5.seq_halt (hev6.seq_halt (hev7.seq_halt (hev8.seq_halt
                    (hev9.seq_halt (evalSProg_seq_earlyHalt (p2 := _)
                      (EvalSProg.ifHead_false_halt (pT := .skip) (by intro rr; rw [h8_9]; simp)
                        (EvalSProg.halt A false r9)))))))))))))
                obtain ⟨f', res, hrun', hans', htime', -, -⟩ := runDetFuel_compileMachine_of_evalSProg hV hevAll
                refine ⟨false, ⟨f', res, hrun', hans', le_trans htime' (by dsimp [T_VA]; omega)⟩, ?_⟩
                constructor
                · intro h; cases h
                · rintro ⟨x', trCode', w2', huEq', -, hw2Fit', -⟩
                  rw [huEq] at huEq'; obtain ⟨rfl, hwEq⟩ := pairWord_injective huEq'
                  obtain ⟨rfl, rfl⟩ := pairWord_injective hwEq; exact absurd hw2Fit' hw2Fit
            · rename_i hvalF
              obtain ⟨t4, s4, tr4, ht4, hev4⟩ := hchk
              have ht4sq : trCode.length * trCode.length ≤ u.length * u.length := Nat.mul_le_mul (by omega) (by omega)
              obtain ⟨fAll, hevAll⟩ := hev1.seq_halt (hevSk1.seq_halt (hev2.seq_halt (hevSk2.seq_halt
                (hev3.seq_halt (evalSProg_seq_earlyHalt (p2 := _) hev4)))))
              obtain ⟨f', res, hrun', hans', htime', -, -⟩ := runDetFuel_compileMachine_of_evalSProg hV hevAll
              refine ⟨false, ⟨f', res, hrun', hans', le_trans htime' (by dsimp [T_VA]; omega)⟩, ?_⟩
              constructor
              · intro h; cases h
              · rintro ⟨x', trCode', w2', huEq', hval', -⟩
                rw [huEq] at huEq'; obtain ⟨rfl, hwEq⟩ := pairWord_injective huEq'
                obtain ⟨rfl, rfl⟩ := pairWord_injective hwEq; exact absurd hval' hvalF
  refine ⟨VA, T_VA, cW, kW, compileMachine_isDet _ _ (validDet_isDet hV),
    compileMachine_wellFormed (by dsimp [R]; omega) (validDet_wellScoped hV), hTVA_pb,
    fun u => let h := hVA_spec u; ⟨Classical.choose h, (Classical.choose_spec h).1⟩, fun x => ?_⟩
  rw [hacc x]; constructor
  · rintro ⟨n, cEnd, tr, hpath, hhalt, htrLen⟩
    have htrS : ∀ p ∈ tr, p.1.length ≤ cS * (x.length + 1) ^ kS ∧ A p.1 = p.2 := hpath.transcript_sound
    let trCode := encodeTranscript tr
    have htrCodeLen : trCode.length ≤ cTr * (x.length + 1) ^ kTr := by
      have h1 := encodeTranscript_length_le (fun p hp => (htrS p hp).1)
      have h2 : tr.length ≤ cQ * (x.length + 1) ^ kQ := le_trans htrLen (hQ x.length)
      have h3 : 4 * (cS * (x.length + 1) ^ kS) + 5 ≤ (4 * cS + 5) * (x.length + 1) ^ kS := by
        have hp : 1 ≤ (x.length + 1) ^ kS := Nat.one_le_pow _ _ (Nat.succ_pos _)
        calc 4 * (cS * (x.length + 1) ^ kS) + 5 ≤ 4 * (cS * (x.length + 1) ^ kS) + 5 * (x.length + 1) ^ kS := by omega
          _ = (4 * cS + 5) * (x.length + 1) ^ kS := by ring
      calc trCode.length ≤ tr.length * (4 * (cS * (x.length + 1) ^ kS) + 5) := h1
        _ ≤ (cQ * (x.length + 1) ^ kQ) * ((4 * cS + 5) * (x.length + 1) ^ kS) := Nat.mul_le_mul h2 h3
        _ = cTr * (x.length + 1) ^ kTr := by dsimp [cTr, kTr]; rw [pow_add]; ring
    have hcons : consistentLang M cS kS (pairWord x trCode) = true := consistentLang_complete hwf cS kS hpath hhalt
    obtain ⟨w2, hw2Len, hV0w2⟩ := (hV0acc (pairWord x trCode)).mp hcons
    let w := pairWord trCode w2
    have hwLen : w.length ≤ cW * (x.length + 1) ^ kW := by
      have hpos : 1 ≤ (x.length + 1) ^ kU := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hxP : x.length ≤ (x.length + 1) ^ kU := by
        calc x.length ≤ x.length + 1 := by omega
          _ = (x.length + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (x.length + 1) ^ kU := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have htrP : (x.length + 1) ^ kTr ≤ (x.length + 1) ^ kU := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      have huB : (pairWord x trCode).length + 1 ≤ (cU + 1) * (x.length + 1) ^ kU := by
        rw [pairWord_length]
        have h1 : trCode.length ≤ cTr * (x.length + 1) ^ kU := le_trans htrCodeLen (Nat.mul_le_mul_left _ htrP)
        have hexp : (cU + 1) * (x.length + 1) ^ kU = 2 * (x.length + 1) ^ kU + cTr * (x.length + 1) ^ kU +
            2 * (x.length + 1) ^ kU := by dsimp [cU]; ring
        omega
      have hw2B : w2.length ≤ cV * (cU + 1) ^ kV * (x.length + 1) ^ kW := by
        calc w2.length ≤ cV * ((pairWord x trCode).length + 1) ^ kV := hw2Len
          _ ≤ cV * ((cU + 1) * (x.length + 1) ^ kU) ^ kV := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huB kV)
          _ = cV * (cU + 1) ^ kV * (x.length + 1) ^ (kU * kV) := by rw [mul_pow, ← pow_mul]; ring
          _ ≤ cV * (cU + 1) ^ kV * (x.length + 1) ^ kW :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
      have htrB : trCode.length ≤ cTr * (x.length + 1) ^ kW :=
        le_trans htrCodeLen (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hpW : 1 ≤ (x.length + 1) ^ kW := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hexp : cW * (x.length + 1) ^ kW = 2 * (cTr * (x.length + 1) ^ kW) +
          cV * (cU + 1) ^ kV * (x.length + 1) ^ kW + (x.length + 1) ^ kW := by dsimp [cW]; ring
      rw [show w.length = 2 * trCode.length + w2.length + 1 from pairWord_length _ _, hexp]; omega
    obtain ⟨b, hdet, hiff⟩ := hVA_spec (pairWord x w)
    have hbTrue : b = true := hiff.mpr ⟨x, trCode, w2, rfl,
        validTranscript_encodeTranscript (fun p hp => (htrS p hp).2), hw2Len, hV0w2⟩
    rw [hbTrue] at hdet; exact ⟨w, hwLen, hdet⟩
  · rintro ⟨w, -, hdet⟩
    obtain ⟨b, hdet', hiff⟩ := hVA_spec (pairWord x w)
    obtain ⟨f1, r1, hr1, ha1, -⟩ := hdet; obtain ⟨f2, r2, hr2, ha2, -⟩ := hdet'
    have heq := runDetFuel_unique hr1 hr2; rw [heq] at ha1
    have hbTrue : b = true := ha2.symm.trans ha1
    obtain ⟨x', trCode, w2, huEq, hval, hw2Fit, hV0w2⟩ := hiff.mp hbTrue
    obtain ⟨rfl, -⟩ := pairWord_injective huEq
    have hcons : consistentLang M cS kS (pairWord x trCode) = true := (hV0acc _).mpr ⟨w2, hw2Fit, hV0w2⟩
    obtain ⟨n, cEnd, tr, hpath, hhalt⟩ := consistentLang_sound hwf cS kS hval hcons
    exact ⟨n, cEnd, tr, hpath, hhalt, hqb x n cEnd tr hpath⟩

/-- **Book (1981) Flagship Theorem 2 (`NP = PSPACE ↔ ∀ A, NP(A) = NPQUERY(A)`):**
unrelativized `NP = PSPACE` holds if and only if nondeterministic polynomial time coincides with
nondeterministic bounded-query polynomial space relative to every oracle `A`. -/
theorem book81_NP_eq_PSPACE_iff_all_oracle_NP_eq_NPQUERY :
    (∀ L : Word → Bool, InNP0 L ↔ InPSPACE0 L) ↔
      (∀ (A : Oracle) (L : Word → Bool), InNP A L ↔ InNPBQ A L) := by
  constructor
  · intro hEq A L
    exact ⟨inNP_subset_inNPBQ, book81_npquery_subset_np_of_np_eq_pspace hEq⟩
  · exact book81_NP_eq_PSPACE_of_all_oracle_NP_eq_NPQUERY


/-! ## Section 1: Zero-Query Finite-List Machine and the `PNP.FiniteAutomata` Bridge -/

/-- Load the constant word `w` into register `dst`: clear it, then push the bits of `w` back to front. -/
def constWordProg : Word → Nat → SProg
  | [], dst => .instr (.clear dst)
  | b :: w, dst => .seq (constWordProg w dst) (.instr (.push dst b))

/-- `constWordProg w dst` is `ValidDet R` whenever `dst < R`. -/
theorem validDet_constWordProg {R : Nat} (w : Word) {dst : Nat} (hdst : dst < R) :
    ValidDet R (constWordProg w dst) := by
  induction w with
  | nil => exact ⟨hdst, Or.inl rfl⟩
  | cons b w ih => exact ⟨ih, ⟨hdst, Or.inl rfl⟩⟩

/-- `constWordProg w dst` writes `w` into register `dst` in at most `|w| + 1` time units, query-free. -/
theorem evalSProg_constWordProg (A : Oracle) (w : Word) (dst : Nat) (regs : List Word) (hdst : dst < regs.length) :
    ∃ t s, t ≤ w.length + 1 ∧ EvalSProg A (constWordProg w dst) regs (.cont (setReg regs dst w) t s []) := by
  induction w with
  | nil =>
      refine ⟨1, max (regsSpace regs) (regsSpace (setReg regs dst [])), le_rfl, ?_⟩
      simpa [constWordProg, execStraight] using EvalSProg.straight (A := A) (i := .clear dst) rfl regs
  | cons b w ih =>
      obtain ⟨t, s, ht, hev⟩ := ih
      have hpush := EvalSProg.straight (A := A) (i := .push dst b) rfl (setReg regs dst w)
      have hget : getReg (setReg regs dst w) dst = w := getReg_setReg_self hdst _
      simp only [execStraight, hget, setReg_setReg_self] at hpush
      exact ⟨t + 1, _, by simp only [List.length_cons]; omega, hev.seq_cont hpush⟩

/-- Zero-query membership test for a finite word list: compare the input in register `0` with each
listed word in turn, halting with `true` at the first match and with `false` after the last word. -/
def memberProg : List Word → SProg
  | [] => .instr (.halt false)
  | w :: rest =>
      .seq (constWordProg w 1) (.seq (.instr (.eq 0 1 2)) (.ifHead 2 (.instr (.halt true)) (memberProg rest)))

/-- Linear time budget of `memberProg words` on inputs of length `n`. -/
def memberTime : List Word → Nat → Nat
  | [] => fun _ => 1
  | w :: rest => fun n => 2 * w.length + n + 4 + memberTime rest n

/-- `memberTime words` is polynomially bounded (in fact linear). -/
theorem polyBound_memberTime (words : List Word) : PolyBound (memberTime words) := by
  induction words with
  | nil => exact polyBound_const 1
  | cons w rest ih =>
      exact polyBound_add
        (polyBound_add (polyBound_add (polyBound_const (2 * w.length)) polyBound_id) (polyBound_const 4)) ih

/-- `memberProg words` is a valid deterministic structured program over three registers. -/
theorem validDet_memberProg (words : List Word) : ValidDet 3 (memberProg words) := by
  induction words with
  | nil => exact ⟨trivial, Or.inr ⟨false, rfl⟩⟩
  | cons w rest ih =>
      exact ⟨validDet_constWordProg w (by omega), ⟨by simp [Instr.regsBelow], Or.inl rfl⟩, by omega,
        ⟨trivial, Or.inr ⟨true, rfl⟩⟩, ih⟩

/-- Exact semantics of `memberProg`: on a three-register bank holding `x` in register `0` it halts with
`decide (x ∈ words)` within `memberTime words |x|` time units and with an empty query transcript. -/
theorem evalSProg_memberProg (A : Oracle) (words : List Word) (x : Word) (regs : List Word)
    (hlen : regs.length = 3) (h0 : getReg regs 0 = x) :
    ∃ t s, t ≤ memberTime words x.length ∧
      EvalSProg A (memberProg words) regs (.halted (decide (x ∈ words)) t s []) := by
  induction words generalizing regs with
  | nil => exact ⟨1, _, le_rfl, by simpa [memberProg] using EvalSProg.halt A false regs⟩
  | cons w rest ih =>
      obtain ⟨t1, s1, ht1, hev1⟩ := evalSProg_constWordProg A w 1 regs (by omega)
      have hg0 : getReg (setReg regs 1 w) 0 = x := by rw [getReg_setReg_ne (by omega), h0]
      have hg1 : getReg (setReg regs 1 w) 1 = w := getReg_setReg_self (by omega) _
      have hev2 := EvalSProg.straight (A := A) (i := .eq 0 1 2) rfl (setReg regs 1 w)
      simp only [execStraight, hg0, hg1] at hev2
      have hlen2 : (setReg (setReg regs 1 w) 2 [x == w]).length = 3 := by simp [hlen]
      have hg2 : getReg (setReg (setReg regs 1 w) 2 [x == w]) 2 = [x == w] :=
        getReg_setReg_self (by simp [hlen]) _
      have h02 : getReg (setReg (setReg regs 1 w) 2 [x == w]) 0 = x := by
        rw [getReg_setReg_ne (by omega), hg0]
      by_cases hxw : x = w
      · have hT := EvalSProg.ifHead_true_halt (pF := memberProg rest) (r := 2) (rest := [])
          (by rw [hg2]; simp [hxw]) (EvalSProg.halt A true _)
        refine ⟨?_, ?_, ?bound, ?ev⟩
        case ev =>
          rw [show decide (x ∈ w :: rest) = true from by simp [hxw]]
          exact hev1.seq_halt (hev2.seq_halt hT)
        case bound => show _ ≤ 2 * w.length + x.length + 4 + memberTime rest x.length; omega
      · obtain ⟨t3, s3, ht3, hev3⟩ := ih _ hlen2 h02
        have hF := EvalSProg.ifHead_false_halt (pT := .instr (.halt true)) (r := 2)
          (by intro rest'; rw [hg2]; simp [hxw]) hev3
        refine ⟨?_, ?_, ?bound', ?ev'⟩
        case ev' =>
          rw [show decide (x ∈ w :: rest) = decide (x ∈ rest) from by simp [hxw]]
          exact hev1.seq_halt (hev2.seq_halt hF)
        case bound' => show _ ≤ 2 * w.length + x.length + 4 + memberTime rest x.length; omega

/-- **Uniform zero-query decider.** For every finite word list, the single machine
`compileMachine 3 (memberProg words)` is deterministic and well formed and, under every oracle, halts
on every input `x` with answer `decide (x ∈ words)` within the linear time bound `memberTime words |x|`
and with an empty query transcript. -/
theorem finiteList_zeroQuery_decider (words : List Word) :
    (compileMachine 3 (memberProg words)).IsDet ∧ (compileMachine 3 (memberProg words)).WellFormed ∧
    PolyBound (memberTime words) ∧
    ∀ (A : Oracle) (x : Word), ∃ (fuel : Nat) (r : DetResult),
      runDetFuel (compileMachine 3 (memberProg words)) A fuel
        ((compileMachine 3 (memberProg words)).initCfg x) = some r ∧
      r.ans = decide (x ∈ words) ∧ r.time ≤ memberTime words x.length ∧ r.transcript = [] := by
  have hV := validDet_memberProg words
  refine ⟨compileMachine_isDet 3 _ (validDet_isDet hV),
    compileMachine_wellFormed (by omega) (validDet_wellScoped hV), polyBound_memberTime words, fun A x => ?_⟩
  obtain ⟨t, s, ht, fuel, hev⟩ := evalSProg_memberProg A words x (initRegs 3 x) (initRegs_length 3 x)
    (getReg_initRegs_zero (by omega) x)
  obtain ⟨fuel', r, hrun, hans, htime, -, htr⟩ := runDetFuel_compileMachine_of_evalSProg hV hev
  exact ⟨fuel', r, hrun, hans, le_trans htime ht, htr⟩

/-- Every finite-list language is in `P(A)` for every oracle `A`. -/
theorem finiteList_inP (A : Oracle) (words : List Word) : InP A (fun x => decide (x ∈ words)) := by
  obtain ⟨hD, hW, hT, hrun⟩ := finiteList_zeroQuery_decider words
  exact ⟨_, _, hD, hW, hT, fun x => by obtain ⟨f, r, h1, h2, h3, -⟩ := hrun A x; exact ⟨f, r, h1, h2, h3⟩⟩

/-- The compiled list automaton decider agrees with list membership as a Boolean function. -/
theorem decideWord_eq_decide (words : List Word) :
    PNP.FiniteAutomata.decideWord words = fun x => decide (x ∈ words) := by
  funext x; apply Bool.eq_iff_iff.mpr; simp [PNP.FiniteAutomata.decideWord_iff]

/-- Every compiled list automaton language `PNP.FiniteAutomata.decideWord words` is in `P(A)`. -/
theorem finiteAutomata_decideWord_inP (A : Oracle) (words : List Word) :
    InP A (PNP.FiniteAutomata.decideWord words) := by
  rw [decideWord_eq_decide]; exact finiteList_inP A words

/-- **Bridge 1 (`PNP.FiniteAutomata`).** Every compiled list automaton language is regular, agrees with
list membership, and lies in `P(A) ⊆ PQUERY(A) ⊆ NPQUERY(A) ⊆ PSPACE(A)` for every oracle `A`. -/
theorem finiteAutomata_zeroQuery_bridge (A : Oracle) (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    (∀ x : Word, PNP.FiniteAutomata.decideWord words x = true ↔ x ∈ words) ∧
    InP A (PNP.FiniteAutomata.decideWord words) ∧ InDPBQ A (PNP.FiniteAutomata.decideWord words) ∧
    InNPBQ A (PNP.FiniteAutomata.decideWord words) ∧ InPSPACE A (PNP.FiniteAutomata.decideWord words) := by
  have hP := finiteAutomata_decideWord_inP A words
  exact ⟨PNP.FiniteAutomata.list_language_regular words, PNP.FiniteAutomata.decideWord_iff words, hP,
    inP_subset_inDPBQ hP, inDPBQ_subset_inNPBQ (inP_subset_inDPBQ hP),
    inDPBQ_subset_inPSPACE (inP_subset_inDPBQ hP)⟩

/-- Every finite-diagonal language `PNP.FiniteDiagonal.language run p`, which
`PNP.FiniteAutomata.diagonalDFA` compiles into a DFA, is in `P(A)` for every oracle `A`. -/
theorem finiteDiagonal_language_inP (A : Oracle) (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    InP A (PNP.FiniteDiagonal.language run p) := by
  have heq : PNP.FiniteDiagonal.language run p = PNP.FiniteAutomata.decideWord
      ((PNP.FiniteDiagonal.support run p).map PNP.FiniteDiagonal.encode) := by
    funext x; apply Bool.eq_iff_iff.mpr; rw [PNP.FiniteAutomata.decideWord_iff]
    exact PNP.FiniteDiagonal.language_support run p x
  rw [heq]; exact finiteAutomata_decideWord_inP A _

/-- **Contrast with the separating language.** For the oracle of `book81_separating_oracle_chain`, the
witness language `existsLang A` differs from every compiled list automaton language: the latter are in
`P(A)`, the former is not. -/
theorem separating_language_not_finiteList :
    ∃ A : Oracle, ∀ words : List Word, existsLang A ≠ PNP.FiniteAutomata.decideWord words := by
  obtain ⟨A, -, -, -, -, hNP, -⟩ := book81_separating_oracle_chain
  exact ⟨A, fun words h => hNP.2 (h ▸ finiteAutomata_decideWord_inP A words)⟩

/-! ## Section 2: `PNP.ComputablePeanoProof` Bridge -/

/-- Finite list of the `W`-bit `natToBits` encodings of the numbers below `N` satisfying `P`. -/
def boundedBitWords (W N : Nat) (P : Nat → Bool) : List Word :=
  ((List.range N).filter P).map (natToBits W)

/-- Membership in `boundedBitWords W N P`. -/
theorem mem_boundedBitWords (W N : Nat) (P : Nat → Bool) (x : Word) :
    x ∈ boundedBitWords W N P ↔ ∃ m : Nat, m < N ∧ P m = true ∧ natToBits W m = x := by
  simp [boundedBitWords, and_assoc]

/-- **Bridge 2 (`PNP.ComputablePeanoProof`).** The Peano proof predicate is primitive recursive, the
executable checker `checkProofPeanoNat m 13` recognizes exactly the codes of Peano proofs of falsum,
and for every bound `N`, width `W`, and oracle `A`, the language of `W`-bit encodings of such codes
below `N` lies in `P(A) ⊆ NP(A) ⊆ NPQUERY(A)`. -/
theorem computablePeanoProof_npquery_bridge (A : Oracle) (W N : Nat) :
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    (∀ m : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat m 13 = true ↔
      PNP.FiniteObstruction.badCode m) ∧
    (∀ x : Word, PNP.FiniteAutomata.decideWord
        (boundedBitWords W N fun m => PNP.ComputablePeanoProof.checkProofPeanoNat m 13) x = true ↔
      ∃ m : Nat, m < N ∧ PNP.FiniteObstruction.badCode m ∧ natToBits W m = x) ∧
    InP A (PNP.FiniteAutomata.decideWord
      (boundedBitWords W N fun m => PNP.ComputablePeanoProof.checkProofPeanoNat m 13)) ∧
    InNP A (PNP.FiniteAutomata.decideWord
      (boundedBitWords W N fun m => PNP.ComputablePeanoProof.checkProofPeanoNat m 13)) ∧
    InNPBQ A (PNP.FiniteAutomata.decideWord
      (boundedBitWords W N fun m => PNP.ComputablePeanoProof.checkProofPeanoNat m 13)) := by
  have hP := finiteAutomata_decideWord_inP A
    (boundedBitWords W N fun m => PNP.ComputablePeanoProof.checkProofPeanoNat m 13)
  refine ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
    PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff, fun x => ?_, hP, inP_subset_inNP hP,
    inNP_subset_inNPBQ (inP_subset_inNP hP)⟩
  rw [PNP.FiniteAutomata.decideWord_iff, mem_boundedBitWords]
  simp only [PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff]

/-! ## Section 3: `PNP.CKSAPTimeEqPSPACETheorem` Bridge -/

/-- The fixed-width bit encoding `bitsOf` of the alternation development is Book's `natToBits`. -/
theorem cks_bitsOf_eq_natToBits : ∀ (W i : Nat), PNP.CKSAPTimeEqPSPACETheorem.bitsOf W i = natToBits W i
  | 0, _ => rfl
  | W + 1, i => by
      simp [PNP.CKSAPTimeEqPSPACETheorem.bitsOf, natToBits, cks_bitsOf_eq_natToBits W (i / 2)]

/-- The bit decoding `bitsVal` of the alternation development is Book's `bitsToNat`. -/
theorem cks_bitsVal_eq_bitsToNat : ∀ (w : Word), PNP.CKSAPTimeEqPSPACETheorem.bitsVal w = bitsToNat w
  | [] => rfl
  | b :: bs => by simp [PNP.CKSAPTimeEqPSPACETheorem.bitsVal, bitsToNat, cks_bitsVal_eq_bitsToNat bs]

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`).** The two bit codecs coincide, so each diagonal word of
the oracle construction is the pair of `1^t` with a `bitsOf` word; on the `BQMachine` side
`NPSPACE(A) = PSPACE(A)` for every oracle, `PSPACE(A)` is closed under complement, and
`PQUERY(∅) = NPQUERY(∅) = co-NPQUERY(∅) = PSPACE(∅)`; on the alternation side `PSPACE ⊆ NPSPACE` and
`APTIME` is closed under complement (two conjuncts of `aptime_pspace_simulations`). The two `PSPACE`
predicates live over different machine models and are not proved equal here. -/
theorem book81_cks_bridge :
    (∀ W i : Nat, PNP.CKSAPTimeEqPSPACETheorem.bitsOf W i = natToBits W i) ∧
    (∀ w : Word, PNP.CKSAPTimeEqPSPACETheorem.bitsVal w = bitsToNat w) ∧
    (∀ t j : Nat, diagWord t j =
      pairWord (List.replicate t true) (PNP.CKSAPTimeEqPSPACETheorem.bitsOf t j)) ∧
    (∀ (A : Oracle) (L : Word → Bool), InNPSPACE A L ↔ InPSPACE A L) ∧
    (∀ (A : Oracle) (L : Word → Bool), InPSPACE A L ↔ InPSPACE A (fun x => !L x)) ∧
    (∀ L : Word → Bool, (InDPBQ emptyOracle L ↔ InPSPACE0 L) ∧ (InNPBQ emptyOracle L ↔ InPSPACE0 L) ∧
      (InCoNPBQ emptyOracle L ↔ InPSPACE0 L)) ∧
    (∀ L : List Bool → Bool, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L : List Bool → Bool, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) :=
  ⟨cks_bitsOf_eq_natToBits, cks_bitsVal_eq_bitsToNat,
    fun t j => by rw [cks_bitsOf_eq_natToBits]; rfl,
    fun _ _ => ⟨inNPSPACE_subset_inPSPACE, inPSPACE_subset_inNPSPACE⟩, inPSPACE_compl_iff,
    emptyOracle_collapse, PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩

/-! ## Section 4: `PNP.SelfReduciblePSPACE` Bridge -/

/-- The prenex `QBF` code is Book's self-delimiting pair of the quantifier prefix and the matrix code. -/
theorem encodeQBF_eq_pairWord (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    PNP.SelfReduciblePSPACE.encodeQBF qs f = pairWord qs (PNP.SATCertificate.encodeBody f) := rfl

/-- Book's `unpairWord` splits a prenex `QBF` code into its quantifier prefix and its matrix code. -/
theorem unpairWord_encodeQBF (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    unpairWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) = some (qs, PNP.SATCertificate.encodeBody f) := by
  rw [encodeQBF_eq_pairWord]; exact unpairWord_pairWord qs _

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`).** Passing all local Bellman tests characterizes correct `QBF`
candidates; `QBF` codes are `pairWord` codes on which `qbfWord` computes `evalQBF`; every finite sample
of true `QBF` codes is a language in `P(A) ⊆ PSPACE(A)` for every oracle `A`; and if `qbfWord` has a
polynomial-space `BQMachine` decider at the empty oracle (a hypothesis, not proved here), then it lies
in `PQUERY(∅)` and `NPQUERY(∅)`. -/
theorem book81_selfReduciblePSPACE_bridge (A : Oracle) (sampleQBFs : List Word) :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      unpairWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) = some (qs, PNP.SATCertificate.encodeBody f) ∧
      PNP.SelfReduciblePSPACE.qbfWord (pairWord qs (PNP.SATCertificate.encodeBody f)) =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (InP A (PNP.FiniteAutomata.decideWord (sampleQBFs.filter PNP.SelfReduciblePSPACE.qbfWord)) ∧
      InPSPACE A (PNP.FiniteAutomata.decideWord (sampleQBFs.filter PNP.SelfReduciblePSPACE.qbfWord))) ∧
    (InPSPACE0 PNP.SelfReduciblePSPACE.qbfWord →
      InDPBQ emptyOracle PNP.SelfReduciblePSPACE.qbfWord ∧
      InNPBQ emptyOracle PNP.SelfReduciblePSPACE.qbfWord) :=
  ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    fun qs f => ⟨unpairWord_encodeQBF qs f, by
      rw [← encodeQBF_eq_pairWord]; exact PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF qs f⟩,
    ⟨finiteAutomata_decideWord_inP A _,
      inDPBQ_subset_inPSPACE (inP_subset_inDPBQ (finiteAutomata_decideWord_inP A _))⟩,
    fun h => ⟨(emptyOracle_collapse _).1.mpr h, (emptyOracle_collapse _).2.1.mpr h⟩⟩

/-! ## Section 5: `PNP.GrandBarrierSynthesis` and the Grand Atlas -/

/-- **Grand atlas of the Book (1981) development.**
1. **Inclusions for every oracle:** `P(A) ⊆ PQUERY(A) ⊆ NPQUERY(A) ⊆ PSPACE(A) = NPSPACE(A)`,
   `NP(A) ⊆ NPQUERY(A)`, `Σ_k^P(A) ⊆ PSPACE(A)`, and `PQUERY(A) = co-PQUERY(A)`.
2. **Empty-oracle collapse:** `PQUERY(∅) = NPQUERY(∅) = co-NPQUERY(∅) = PSPACE(∅)`.
3. **Separations at one oracle:** `PQUERY(A) ⊊ NPQUERY(A) ⊊ PSPACE(A)`, `co-NP(A) ⊄ NPQUERY(A)`,
   `NP(A) ≠ co-NP(A)`, `P(A) ≠ NP(A)`, and `P(A) ≠ PSPACE(A)`, all witnessed by `existsLang A`.
4. **Positive relativizations and sharpness:** `P = PSPACE ↔ ∀ A, P(A) = PQUERY(A)` and
   `NP = PSPACE ↔ ∀ A, NP(A) = NPQUERY(A)` hold in both directions, whereas the corresponding
   equalities with unrestricted `PSPACE(A)` fail outright.
5. **Zero-query automata:** every compiled list automaton language is in `P(A)` for every oracle.
6. **Repository-wide constructive conjuncts:** active-variable `SAT` equivalence, the non-uniform
   lower bound `¬InPPoly diagonalHardLang`, and usefulness of the first-hard-function property. -/
theorem book81_grand_atlas [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Inclusions for every oracle:
    ((∀ (A : Oracle) (L : Word → Bool), InP A L → InDPBQ A L) ∧
      (∀ (A : Oracle) (L : Word → Bool), InDPBQ A L → InNPBQ A L) ∧
      (∀ (A : Oracle) (L : Word → Bool), InNP A L → InNPBQ A L) ∧
      (∀ (A : Oracle) (L : Word → Bool), InNPBQ A L → InPSPACE A L) ∧
      (∀ (A : Oracle) (L : Word → Bool), InNPSPACE A L ↔ InPSPACE A L) ∧
      (∀ (A : Oracle) (k : Nat) (L : Word → Bool), InSigmaK A k L → InPSPACE A L) ∧
      (∀ (A : Oracle) (L : Word → Bool), InDPBQ A L ↔ InDPBQ A (fun x => !L x))) ∧
    -- (2) Empty-oracle collapse:
    (∀ L : Word → Bool, (InDPBQ emptyOracle L ↔ InPSPACE0 L) ∧ (InNPBQ emptyOracle L ↔ InPSPACE0 L) ∧
      (InCoNPBQ emptyOracle L ↔ InPSPACE0 L)) ∧
    -- (3) Separations at one oracle:
    (∃ A : Oracle,
      (InNPBQ A (existsLang A) ∧ ¬ InDPBQ A (existsLang A)) ∧
      (InPSPACE A (fun x => !existsLang A x) ∧ ¬ InNPBQ A (fun x => !existsLang A x)) ∧
      (InCoNP A (fun x => !existsLang A x) ∧ ¬ InNP A (fun x => !existsLang A x)) ∧
      (InNP A (existsLang A) ∧ ¬ InP A (existsLang A)) ∧
      ¬ InP A (fun x => !existsLang A x)) ∧
    -- (4) Positive relativizations (both directions) and sharpness:
    (((∀ L : Word → Bool, InP0 L ↔ InPSPACE0 L) ↔ ∀ (A : Oracle) (L : Word → Bool), InP A L ↔ InDPBQ A L) ∧
      ((∀ L : Word → Bool, InNP0 L ↔ InPSPACE0 L) ↔ ∀ (A : Oracle) (L : Word → Bool), InNP A L ↔ InNPBQ A L) ∧
      ¬ (∀ (A : Oracle) (L : Word → Bool), InP A L ↔ InPSPACE A L) ∧
      ¬ (∀ (A : Oracle) (L : Word → Bool), InNP A L ↔ InPSPACE A L) ∧
      ¬ (∀ (A : Oracle) (L : Word → Bool), InNPBQ A L ↔ InPSPACE A L) ∧
      ¬ (∀ (A : Oracle) (L : Word → Bool), InDPBQ A L ↔ InNPBQ A L)) ∧
    -- (5) Zero-query automata:
    (∀ (A : Oracle) (words : List Word),
      InP A (PNP.FiniteAutomata.decideWord words) ∧ InPSPACE A (PNP.FiniteAutomata.decideWord words)) ∧
    -- (6) Repository-wide constructive conjuncts:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hcon := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  obtain ⟨A, -, hDN, hsep, hco, hNP, hP⟩ := book81_separating_oracle_chain
  have hsharp := book81_unbounded_query_equalities_fail
  refine ⟨⟨fun _ _ => inP_subset_inDPBQ, fun _ _ => inDPBQ_subset_inNPBQ, fun _ _ => inNP_subset_inNPBQ,
      fun _ _ => inNPBQ_subset_inPSPACE, fun _ _ => ⟨inNPSPACE_subset_inPSPACE, inPSPACE_subset_inNPSPACE⟩,
      inSigmaK_subset_inPSPACE, inDPBQ_compl_iff⟩,
    emptyOracle_collapse, ⟨A, hDN, hsep, hco, hNP, hP⟩,
    ⟨book81_P_eq_PSPACE_iff_all_oracle_P_eq_PQUERY, book81_NP_eq_PSPACE_iff_all_oracle_NP_eq_NPQUERY,
      hsharp.1, hsharp.2.1, hsharp.2.2.1, hsharp.2.2.2⟩,
    fun A words => ⟨finiteAutomata_decideWord_inP A words,
      inDPBQ_subset_inPSPACE (inP_subset_inDPBQ (finiteAutomata_decideWord_inP A words))⟩,
    ⟨hcon.1, hcon.2.1, fun S hS => (hbar.2.1.2 S hS).1⟩⟩

end PNP.BoundedQueryPSpaceBook81Atlas
