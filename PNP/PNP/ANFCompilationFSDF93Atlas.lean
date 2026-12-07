/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FSDF93ANFSoundnessAndEquivTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAlternatingTMCore
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# A-Normal Form Compilation Atlas: Flanagan, Sabry, Duba, & Felleisen (1993)

This capstone atlas unites our four-module formalization of Cormac Flanagan, Amr Sabry,
Bruce F. Duba, and Matthias Felleisen, *"The essence of compiling with continuations"*,
*Proceedings of the ACM SIGPLAN 1993 Conference on Programming Language Design and Implementation
(PLDI '93)*, pp. 237–247 (June 1993), `doi:10.1145/155090.155113`, along the import chain
`FSDF93ANFSyntaxAndCEKCore` → `FSDF93CPStoANFTranslationCore` →
`FSDF93ANFSoundnessAndEquivTheorem` → `ANFCompilationFSDF93Atlas`, and connects the ANF compiler
and `CEK` machine via five genuine constructive structural bridges to live public modules in the
repository.

## Four-Module Architecture

1. **Source CBV `λ`-Calculus, Stratified `ANF`, & Deterministic `CEK` Machine
   (`PNP.FSDF93ANFSyntaxAndCEKCore`):**
   - De Bruijn CBV source calculus (`SrcExpr`) with `var`, `natLit`, `lam`, `app`, `binOp`
     (`add`/`sub`/`mul`), `if0`, and `letE`; deterministic evaluation contexts (`EvalCtx`),
     small-step `SrcStep` (`srcStep_det`), big-step `SrcEval` (`srcEval_iff_srcStepStar`), and
     closure big-step `SrcEnvEval` (`srcEvalNat_iff_srcEnvEval`).
   - Stratified A-Normal Form (`ANFVal`, `ANFComp`, `ANFExpr`) with embedding `anfToSrc` and
     deterministic `CEK` machine (`cekStep`, `cekStep_det`, `anfEval_unique`, `cekEvalFuel_sound`,
     `cekEvalFuel_complete`, `cekStep_tailApp_stack_eq`) plus value-substitution bisimulation
     (`cekStateSim_reachesIn_iff`).
2. **One-Pass Linear `toANF`, Strict ANF Invariant, Idempotence, & Confluent `A`-Reductions
   (`PNP.FSDF93CPStoANFTranslationCore`):**
   - First-order continuation targets (`ANFTarget`: `.tail`, `.bind`, `.joinCall`) implementing
     linear-time A-normalization (`norm`, `toANF`) with join-point sharing for `if0`.
   - Strict ANF syntax guarantee (`toANF_isStrictANF`), linear code-size bounds
     (`anfSize_toANF_le`, `anfSize_toANF_if0Free_le`), exponential-blowup contrast against naive
     `if0` context duplication (`naiveIf0DupSize_ge_pow`, `toANF_nestedIf0Chain_linear`), and
     exact syntactic idempotence (`toANF_anfToSrc`, `toANF_idempotent`).
   - Direct 13-rule `A`-reduction calculus (`ARedHead`, `ARed`, `ARedStar`) with polynomial weight
     termination (`aRed_strongly_normalizing`), local confluence (`aRed_locally_confluent`),
     Newman's Lemma (`newman_lemma`), full confluence (`aRed_confluent`), unique `A`-normal forms
     (`aRed_unique_nf`), and big-step soundness (`aRedHead_preserves_srcEval`).
3. **Exact Bidirectional `Src ↔ ANF` Equivalence, Direct-Style Optimizations, & Sharpness
   (`PNP.FSDF93ANFSoundnessAndEquivTheorem`):**
   - **Flagship Theorem 1 (`fsdf93_src_iff_anf_eval`):** `SrcEvalNat e n ↔ ANFEval (toANF e) n`
     for every closed `e` and observable `n`.
   - **Flagship Theorem 2 (`fsdf93_direct_style_optimizations_sound`):** direct-style soundness of
     copy propagation, pure dead `let`-binding elimination, constant folding, and tail-call
     zero-stack invariance (`tailOnly_cekMaxStack_zero`).
   - **Flagship Theorem 3 (`fsdf93_sharpness_and_traces`):** unsoundness of impure dead-code
     elimination (`let x = Ω in 42`), left-to-right CBV evaluation-order sensitivity (`Ω + stuck`
     vs. `stuck + Ω`), and kernel-checked `rfl` traces (`((1 + 2) + (3 + 4)) = 10`, `fact 4 = 24`
     at stack depth `4`, and tail-recursive `countdown 10`/`30 = 0` at universal stack depth `≤ 1`).
4. **Five Cross-Module Structural Bridges (Sections 1–5 of this module):**
   - **Section 1 (`PNP.FiniteAutomata`):** compiles single-word (`wordDFA`) and finite-union
     (`compile` / `decideWord`) automata into closed tail-only `SrcExpr` / `ANFExpr` recognizers
     with exact acceptance agreement and zero `CEK` stack growth (`cekMaxStack = 0`).
   - **Section 2 (`PNP.ComputablePeanoProof`):** compiles the multi-way tag-dispatch combinator
     `dispatchTagAST` into a `let`/`if0` CBV cascade (`dispatchTagSrc`), proving exact semantic
     agreement with `evalAST_dispatchTagAST`, zero `CEK` stack growth in tail position, and linear
     join-point `toANF` size under arbitrary enclosing continuations.
   - **Section 3 (`PNP.CKSAlternatingTMCore`):** embeds the deterministic ANF `CEK` machine for
     any target observable `n` into a CKS configuration-graph alternating machine `cekATM n`,
     proving exact depth-bounded `ATM.eval`, inductive `ATM.Accepts ↔ SrcEvalNat`, halting under
     termination (`ATM.HaltsIn`), and exact CKS complement duality (`ATM.eval_dual`,
     `ATM.accepts_dual_iff`).
   - **Section 4 (`PNP.SelfReduciblePSPACE`):** compiles prenex `QBF` formulas into short-circuit
     CBV `if0` trees (`qbfToSrc`), proving exact agreement with `evalQBF` and `qbfLocalTest`
     under `toANF` (`fsdf93_src_iff_anf_eval`) with linear ANF code size.
   - **Section 5 (`PNP.GrandBarrierSynthesis`):** compiles `BinaryMachine.Program` transition rows
     via `GrandBarrierSynthesis.progAt` into tail-only ANF dispatch tables agreeing with every
     active `BinaryMachine.step` in zero stack depth, unified with the grand capstone
     `fsdf93_grand_atlas`.

## Prior Art & Scope Accounting

A-Normal Form, linear one-pass normalization, `A`-reductions, direct-style ANF optimizations, and
`CEK` tail-call stack invariance originate in Flanagan, Sabry, Duba, and Felleisen (PLDI '93,
`doi:10.1145/155090.155113`) and Sabry and Felleisen (1993). Subsequent studies of CPS vs. ANF and
join points include Kennedy (ICFP '07, *Compiling with Continuations, Continued*) and Maurer,
Downen, Ariola, and Peyton Jones (PLDI '17, *Compiling without Continuations*), alongside prior
Coq/CertiCoq, Isabelle/HOL, and Lean mechanizations of ANF compilation. Our formalization models a
pure CBV `λ`-calculus with `let`, `if0`, natural-number literals, and total binary arithmetic
operations without mutable heap references or first-class `call/cc`.
-/

set_option autoImplicit false

namespace PNP.ANFCompilationFSDF93Atlas

open PNP.FSDF93ANFSyntaxAndCEKCore
open PNP.FSDF93CPStoANFTranslationCore
open PNP.FSDF93ANFSoundnessAndEquivTheorem

/-! ## Section 0: Shared Tail-Only Renaming Invariance Helper -/

mutual
  /-- De Bruijn renaming preserves `IsTailOnlyVal`. -/
  theorem isTailOnlyVal_rename (ρ : Nat → Nat) : ∀ {v : ANFVal},
      IsTailOnlyVal v → IsTailOnlyVal (anfValRename ρ v)
    | .var _, _ => trivial
    | .nat _, _ => trivial
    | .lam _, h => isTailOnly_rename (liftRen ρ) h

  /-- De Bruijn renaming preserves `IsTailOnly`. -/
  theorem isTailOnly_rename (ρ : Nat → Nat) : ∀ {e : ANFExpr},
      IsTailOnly e → IsTailOnly (anfRename ρ e)
    | .ret _, h => isTailOnlyVal_rename ρ h
    | .letC (.val _) _, ⟨hv, hb⟩ => ⟨isTailOnlyVal_rename ρ hv, isTailOnly_rename (liftRen ρ) hb⟩
    | .letC (.binOp _ _ _) _, ⟨h₁, h₂, hb⟩ =>
        ⟨isTailOnlyVal_rename ρ h₁, isTailOnlyVal_rename ρ h₂, isTailOnly_rename (liftRen ρ) hb⟩
    | .letC (.app _ _) _, h => False.elim h
    | .if0 _ _ _, ⟨hv, h₁, h₂⟩ =>
        ⟨isTailOnlyVal_rename ρ hv, isTailOnly_rename ρ h₁, isTailOnly_rename ρ h₂⟩
    | .tailApp _ _, ⟨h₁, h₂⟩ =>
        ⟨isTailOnlyVal_rename ρ h₁, isTailOnlyVal_rename ρ h₂⟩
end

/-- Shifting preserves `IsTailOnly`. -/
theorem isTailOnly_shift (d c : Nat) {e : ANFExpr} (h : IsTailOnly e) :
    IsTailOnly (anfShift d c e) :=
  isTailOnly_rename (shiftRen d c) h

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` (Tail-Only ANF Automaton Compilation) -/

section FiniteAutomataBridge

/-- Bitwise symmetric-difference expression `(a - b) + (b - a)` in `SrcExpr`: evaluates to `0`
when `a = b` and `1` when `a ≠ b`. -/
def bitNeqSrc (a b : Bool) : SrcExpr :=
  .add (.sub (.natLit a.toNat) (.natLit b.toNat)) (.sub (.natLit b.toNat) (.natLit a.toNat))

/-- `bitNeqSrc a b` is closed for all `a, b : Bool`. -/
theorem bitNeqSrc_closed (a b : Bool) : SrcClosedAt 0 (bitNeqSrc a b) := by
  simp [bitNeqSrc, SrcExpr.add, SrcExpr.sub, SrcClosedAt]

/-- `bitNeqSrc a b` evaluates to `0` when `a = b` and `1` when `a ≠ b`. -/
theorem bitNeqSrc_eval (a b : Bool) :
    SrcEvalNat (bitNeqSrc a b) (if a = b then 0 else 1) := by
  have hL : SrcEval (.sub (.natLit a.toNat) (.natLit b.toNat)) (.natLit (a.toNat - b.toNat)) :=
    .binOp (.val (.natLit _)) (.val (.natLit _))
  have hR : SrcEval (.sub (.natLit b.toNat) (.natLit a.toNat)) (.natLit (b.toNat - a.toNat)) :=
    .binOp (.val (.natLit _)) (.val (.natLit _))
  have hval : (a.toNat - b.toNat) + (b.toNat - a.toNat) = if a = b then 0 else 1 := by
    cases a <;> cases b <;> rfl
  rw [← hval]
  exact .binOp hL hR

/-- Compiles single-word suffix matching of `PNP.FiniteAutomata.wordDFA word` / `consume` on
`input` with explicit tail continuations `onMatch` and `onFail`. -/
def wordDFAMatchContSrc : List Bool → List Bool → SrcExpr → SrcExpr → SrcExpr
  | [], [], onMatch, _ => onMatch
  | [], _ :: _, _, onFail => onFail
  | _ :: _, [], _, onFail => onFail
  | b :: bs, a :: as, onMatch, onFail =>
      .if0 (bitNeqSrc a b) (wordDFAMatchContSrc bs as onMatch onFail) onFail

/-- Closed single-word recognizer `wordDFAMatchSrc word input` returning `1` on match and `0` on
rejection. -/
def wordDFAMatchSrc (word input : List Bool) : SrcExpr :=
  wordDFAMatchContSrc word input (.natLit 1) (.natLit 0)

/-- `wordDFAMatchContSrc` preserves closedness whenever `onMatch` and `onFail` are closed. -/
theorem wordDFAMatchContSrc_closed (word input : List Bool) {onMatch onFail : SrcExpr}
    (hm : SrcClosedAt 0 onMatch) (hf : SrcClosedAt 0 onFail) :
    SrcClosedAt 0 (wordDFAMatchContSrc word input onMatch onFail) := by
  induction word generalizing input with
  | nil =>
      cases input with
      | nil => exact hm
      | cons _ _ => exact hf
  | cons b bs ih =>
      cases input with
      | nil => exact hf
      | cons a as =>
          exact ⟨bitNeqSrc_closed a b, ih as, hf⟩

/-- `wordDFAMatchSrc word input` is always closed. -/
theorem wordDFAMatchSrc_closed (word input : List Bool) :
    SrcClosedAt 0 (wordDFAMatchSrc word input) :=
  wordDFAMatchContSrc_closed word input trivial trivial

/-- `wordDFAMatchContSrc` evaluates to the `onMatch` value iff `consume (some word) input = some []`
(equivalently `input = word`), and to the `onFail` value otherwise. -/
theorem wordDFAMatchContSrc_eval (word input : List Bool) {onMatch onFail : SrcExpr}
    {m f : Nat} (hm : SrcEvalNat onMatch m) (hf : SrcEvalNat onFail f) :
    SrcEvalNat (wordDFAMatchContSrc word input onMatch onFail)
      (if PNP.FiniteAutomata.consume (some word) input = some [] then m else f) := by
  induction word generalizing input with
  | nil =>
      cases input with
      | nil => simpa [wordDFAMatchContSrc, PNP.FiniteAutomata.consume] using hm
      | cons a as => simpa [wordDFAMatchContSrc, PNP.FiniteAutomata.consume,
          PNP.FiniteAutomata.rawStep] using hf
  | cons b bs ih =>
      cases input with
      | nil => simpa [wordDFAMatchContSrc, PNP.FiniteAutomata.consume] using hf
      | cons a as =>
          simp only [wordDFAMatchContSrc, PNP.FiniteAutomata.consume, PNP.FiniteAutomata.rawStep]
          by_cases hab : a = b
          · subst hab
            have hcond : SrcEvalNat (bitNeqSrc a a) 0 := by
              simpa using bitNeqSrc_eval a a
            simp only [↓reduceIte]
            exact .if0Zero hcond (ih as)
          · have hcond : SrcEvalNat (bitNeqSrc a b) 1 := by
              simpa [hab] using bitNeqSrc_eval a b
            simp only [hab, ↓reduceIte, PNP.FiniteAutomata.consume_none, reduceCtorEq]
            exact .if0Succ hcond hf

/-- `toANF (wordDFAMatchContSrc ...)` is strictly tail-only whenever `toANF onMatch` and
`toANF onFail` are tail-only. -/
theorem wordDFAMatchContSrc_isTailOnly (word input : List Bool) {onMatch onFail : SrcExpr}
    (hm : IsTailOnly (toANF onMatch)) (hf : IsTailOnly (toANF onFail)) :
    IsTailOnly (toANF (wordDFAMatchContSrc word input onMatch onFail)) := by
  induction word generalizing input with
  | nil =>
      cases input with
      | nil => exact hm
      | cons _ _ => exact hf
  | cons b bs ih =>
      cases input with
      | nil => exact hf
      | cons a as =>
          simp only [wordDFAMatchContSrc, toANF, norm_if0_eq, bitNeqSrc, SrcExpr.add, SrcExpr.sub,
            srcValToANF?, norm_binOp_eq, applyTargetComp, ANFTarget.shift, SrcExpr.shift,
            SrcExpr.rename]
          refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_, ?_⟩
          · apply isTailOnly_rename
            change IsTailOnly (toANF ((wordDFAMatchContSrc bs as onMatch onFail).rename (shiftRen 1 0)))
            rw [toANF_rename]; exact isTailOnly_rename _ (ih as)
          · apply isTailOnly_rename
            change IsTailOnly (toANF (onFail.rename (shiftRen 1 0)))
            rw [toANF_rename]; exact isTailOnly_rename _ hf

/-- **Single-Word DFA ANF Bridge (`wordDFAMatchANF_bridge`):**
for every `word, input : List Bool`, `toANF (wordDFAMatchSrc word input)`:
1. evaluates under `ANFEval` to `(decide (input = word)).toNat`,
2. evaluates to `1` iff `input ∈ (PNP.FiniteAutomata.wordDFA word).accepts`,
3. is strictly tail-only (`IsTailOnly`), and
4. executes with zero continuation stack (`cekMaxStack fuel = 0`) for every `fuel : Nat`. -/
theorem wordDFAMatchANF_bridge (word input : List Bool) :
    ANFEval (toANF (wordDFAMatchSrc word input)) (decide (input = word)).toNat ∧
    (ANFEval (toANF (wordDFAMatchSrc word input)) 1 ↔
      input ∈ (PNP.FiniteAutomata.wordDFA word).accepts) ∧
    IsTailOnly (toANF (wordDFAMatchSrc word input)) ∧
    (∀ fuel : Nat, cekMaxStack fuel (cekInit (toANF (wordDFAMatchSrc word input))) = 0) := by
  have hsrc := wordDFAMatchContSrc_eval word input (m := 1) (f := 0)
    (.val (.natLit 1)) (.val (.natLit 0))
  have hsrc' : SrcEvalNat (wordDFAMatchSrc word input) (decide (input = word)).toNat := by
    by_cases h : input = word
    · have hc : PNP.FiniteAutomata.consume (some word) input = some [] :=
        (PNP.FiniteAutomata.consume_accepts word input).mpr h
      rw [hc] at hsrc
      simpa [wordDFAMatchSrc, h] using hsrc
    · have hc : PNP.FiniteAutomata.consume (some word) input ≠ some [] :=
        fun x => h ((PNP.FiniteAutomata.consume_accepts word input).mp x)
      simp only [hc, ↓reduceIte] at hsrc
      simpa [wordDFAMatchSrc, h] using hsrc
  have hanf := (fsdf93_src_iff_anf_eval (wordDFAMatchSrc_closed word input) _).mp hsrc'
  have htail : IsTailOnly (toANF (wordDFAMatchSrc word input)) := by
    apply wordDFAMatchContSrc_isTailOnly word input
    · rw [toANF, norm_natLit]; trivial
    · rw [toANF, norm_natLit]; trivial
  refine ⟨hanf, ?_, htail,
    fun fuel => fsdf93_direct_style_optimizations_sound.2.2.2 _ fuel htail⟩
  rw [PNP.FiniteAutomata.wordDFA_accepts]
  constructor
  · intro h1
    by_contra hnot
    simp only [hnot, decide_false, Bool.toNat_false] at hanf
    exact absurd (anfEval_unique h1 hanf) (by decide)
  · intro heq
    simpa [heq] using hanf

/-- Compiles a finite word-list union DFA `PNP.FiniteAutomata.compile words` on `input` into a
tail-only `SrcExpr` recognizer returning `1` iff `input ∈ words`. -/
def wordListMatchSrc : List (List Bool) → List Bool → SrcExpr
  | [], _ => .natLit 0
  | w :: ws, input => wordDFAMatchContSrc w input (.natLit 1) (wordListMatchSrc ws input)

/-- `wordListMatchSrc words input` is closed for every finite word list `words` and `input`. -/
theorem wordListMatchSrc_closed (words : List (List Bool)) (input : List Bool) :
    SrcClosedAt 0 (wordListMatchSrc words input) := by
  induction words with
  | nil => trivial
  | cons w ws ih => exact wordDFAMatchContSrc_closed w input trivial ih

/-- `toANF (wordListMatchSrc words input)` is strictly tail-only. -/
theorem wordListMatchANF_isTailOnly (words : List (List Bool)) (input : List Bool) :
    IsTailOnly (toANF (wordListMatchSrc words input)) := by
  induction words with
  | nil => rw [wordListMatchSrc, toANF, norm_natLit]; trivial
  | cons w ws ih =>
      exact wordDFAMatchContSrc_isTailOnly w input (by rw [toANF, norm_natLit]; trivial) ih

/-- **Finite-Union DFA ANF Bridge (`wordListMatchANF_bridge`):**
`toANF (wordListMatchSrc words input)` computes `(PNP.FiniteAutomata.decideWord words input).toNat`,
evaluates to `1` iff `input ∈ (PNP.FiniteAutomata.compile words).accepts`, and runs with zero `CEK`
stack depth (`cekMaxStack = 0`). -/
theorem wordListMatchANF_bridge (words : List (List Bool)) (input : List Bool) :
    ANFEval (toANF (wordListMatchSrc words input))
      (PNP.FiniteAutomata.decideWord words input).toNat ∧
    (ANFEval (toANF (wordListMatchSrc words input)) 1 ↔
      input ∈ (PNP.FiniteAutomata.compile words).accepts) ∧
    (∀ fuel : Nat, cekMaxStack fuel (cekInit (toANF (wordListMatchSrc words input))) = 0) := by
  have hsrc : SrcEvalNat (wordListMatchSrc words input) (if input ∈ words then 1 else 0) := by
    induction words with
    | nil => simp [wordListMatchSrc]; exact .val (.natLit 0)
    | cons w ws ih =>
        have hstep := wordDFAMatchContSrc_eval w input (.val (.natLit 1)) ih
        by_cases hw : input = w
        · have hc : PNP.FiniteAutomata.consume (some w) input = some [] :=
            (PNP.FiniteAutomata.consume_accepts w input).mpr hw
          rw [hc] at hstep
          simpa [wordListMatchSrc, hw] using hstep
        · have hc : PNP.FiniteAutomata.consume (some w) input ≠ some [] :=
            fun x => hw ((PNP.FiniteAutomata.consume_accepts w input).mp x)
          simp only [hc, ↓reduceIte] at hstep
          simpa [wordListMatchSrc, hw] using hstep
  have hdec : (PNP.FiniteAutomata.decideWord words input).toNat =
      if input ∈ words then 1 else 0 := by
    by_cases hmem : input ∈ words
    · have htr : PNP.FiniteAutomata.decideWord words input = true :=
        (PNP.FiniteAutomata.decideWord_iff words input).mpr hmem
      simp [hmem, htr]
    · have hfl : PNP.FiniteAutomata.decideWord words input = false := by
        cases h : PNP.FiniteAutomata.decideWord words input with
        | false => rfl
        | true => exact absurd ((PNP.FiniteAutomata.decideWord_iff words input).mp h) hmem
      simp [hmem, hfl]
  rw [← hdec] at hsrc
  have hanf := (fsdf93_src_iff_anf_eval (wordListMatchSrc_closed words input) _).mp hsrc
  have htail := wordListMatchANF_isTailOnly words input
  refine ⟨hanf, ?_, fun fuel => fsdf93_direct_style_optimizations_sound.2.2.2 _ fuel htail⟩
  rw [PNP.FiniteAutomata.compile_accepts]
  constructor
  · intro h1
    by_contra hnot
    have h0 : (PNP.FiniteAutomata.decideWord words input).toNat = 0 := by simp [hdec, hnot]
    rw [h0] at hanf
    exact absurd (anfEval_unique h1 hanf) (by decide)
  · intro hmem
    have h1 : (PNP.FiniteAutomata.decideWord words input).toNat = 1 := by simp [hdec, hmem]
    rwa [h1] at hanf

end FiniteAutomataBridge

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` (`dispatchTagAST` Join-Point ANF) -/

section ComputablePeanoProofBridge

/-- Recursive `if0`/`let` cascade testing de Bruijn variable `0` against `0, 1, ..., vs.length - 1`
and returning `vs[tag]?` (or `0` out of range), mirroring `PNP.ComputablePeanoProof.dispatchTagAST`. -/
def dispatchCascadeBody : List Nat → SrcExpr
  | [] => .natLit 0
  | v :: vs =>
      .if0 (.var 0) (.natLit v) (.letE (.sub (.var 0) (.natLit 1)) (dispatchCascadeBody vs))

/-- Closed source tag-dispatch program binding `tagVal` and dispatching across `branchVals`. -/
def dispatchTagSrc (tagVal : Nat) (branchVals : List Nat) : SrcExpr :=
  .letE (.natLit tagVal) (dispatchCascadeBody branchVals)

/-- `dispatchCascadeBody branchVals` has at most free variable `0` (`SrcClosedAt 1`). -/
theorem dispatchCascadeBody_closed (branchVals : List Nat) :
    SrcClosedAt 1 (dispatchCascadeBody branchVals) := by
  induction branchVals with
  | nil => trivial
  | cons v vs ih =>
      refine ⟨by simp [SrcClosedAt], trivial, ⟨by simp [SrcClosedAt], trivial⟩,
        srcClosedAt_mono (by omega) ih⟩

/-- `dispatchTagSrc tagVal branchVals` is closed (`SrcClosedAt 0`). -/
theorem dispatchTagSrc_closed (tagVal : Nat) (branchVals : List Nat) :
    SrcClosedAt 0 (dispatchTagSrc tagVal branchVals) :=
  ⟨trivial, dispatchCascadeBody_closed branchVals⟩

/-- Exact size formula for `dispatchCascadeBody branchVals`. -/
theorem srcSize_dispatchCascadeBody (branchVals : List Nat) :
    srcSize (dispatchCascadeBody branchVals) = 7 * branchVals.length + 1 := by
  induction branchVals with
  | nil => rfl
  | cons _ vs ih =>
      simp only [dispatchCascadeBody, SrcExpr.sub, srcSize, List.length_cons, ih]
      omega

/-- Exact size formula for `dispatchTagSrc tagVal branchVals`. -/
theorem srcSize_dispatchTagSrc (tagVal : Nat) (branchVals : List Nat) :
    srcSize (dispatchTagSrc tagVal branchVals) = 7 * branchVals.length + 3 := by
  simp [dispatchTagSrc, srcSize, srcSize_dispatchCascadeBody]; omega

/-- Environment evaluation of `dispatchCascadeBody branchVals` with `tagVal` bound at index `0`. -/
theorem dispatchCascadeBody_envEval (branchVals : List Nat) :
    ∀ (tagVal : Nat) (env : List SrcClos),
      SrcEnvEval (.nat tagVal :: env) (dispatchCascadeBody branchVals)
        (.nat (branchVals[tagVal]?.getD 0)) := by
  induction branchVals with
  | nil =>
      intro tagVal env
      exact .natLit _ 0
  | cons v vs ih =>
      intro tagVal env
      cases tagVal with
      | zero =>
          exact .if0Zero (.var rfl) (.natLit _ v)
      | succ m =>
          have hsub : SrcEnvEval (.nat (m + 1) :: env) (.sub (.var 0) (.natLit 1)) (.nat m) :=
            .binOp (op := .sub) (n₁ := m + 1) (n₂ := 1) (.var rfl) (.natLit _ 1)
          exact .if0Succ (.var rfl) (.letE hsub (ih m (.nat (m + 1) :: env)))

/-- Closed `SrcEvalNat` semantics of `dispatchTagSrc tagVal branchVals`. -/
theorem dispatchTagSrc_eval (tagVal : Nat) (branchVals : List Nat) :
    SrcEvalNat (dispatchTagSrc tagVal branchVals) (branchVals[tagVal]?.getD 0) := by
  rw [srcEvalNat_iff_srcEnvEval (dispatchTagSrc_closed tagVal branchVals)]
  exact .letE (.natLit [] tagVal) (dispatchCascadeBody_envEval branchVals tagVal [])

/-- `toANF (dispatchCascadeBody branchVals)` is strictly tail-only. -/
theorem dispatchCascadeBody_isTailOnly (branchVals : List Nat) :
    IsTailOnly (toANF (dispatchCascadeBody branchVals)) := by
  induction branchVals with
  | nil => rw [dispatchCascadeBody, toANF, norm_natLit]; trivial
  | cons v vs ih =>
      simp only [dispatchCascadeBody, SrcExpr.sub, toANF, norm_if0_eq, srcValToANF?,
        norm_natLit, applyTargetVal, norm_letE, norm_binOp_eq, applyTargetComp, ANFTarget.shift]
      exact ⟨trivial, trivial, trivial, trivial, ih⟩

/-- `toANF (dispatchTagSrc tagVal branchVals)` is strictly tail-only. -/
theorem dispatchTagANF_isTailOnly (tagVal : Nat) (branchVals : List Nat) :
    IsTailOnly (toANF (dispatchTagSrc tagVal branchVals)) := by
  simp only [dispatchTagSrc, toANF, norm_letE, norm_natLit, applyTargetVal, ANFTarget.shift]
  exact ⟨trivial, dispatchCascadeBody_isTailOnly branchVals⟩

/-- **Multi-Way Tag Dispatch Bridge to `PNP.ComputablePeanoProof.dispatchTagAST`:**
for every `tag : PrimrecAST`, branch list `bs : List PrimrecAST`, input `x : Nat`, and arbitrary
enclosing continuation `cont : SrcExpr`:
1. `toANF (dispatchTagSrc (evalAST tag x) (bs.map (evalAST · x)))` evaluates under `ANFEval` to
   exactly `evalAST (PNP.ComputablePeanoProof.dispatchTagAST tag bs) x`;
2. in tail position, it runs with zero `CEK` continuation stack (`cekMaxStack = 0`); and
3. under ANY enclosing continuation `let r = dispatchTagSrc ... in cont`, one-pass `toANF`
   compiles the multi-way cascade via join-point sharing in strictly linear size
   `≤ 14 * (7 * bs.length + 4 + srcSize cont) + 3` (zero continuation duplication!). -/
theorem dispatchTagANF_bridge (tag : PNP.ReifiedPartrec.PrimrecAST)
    (bs : List PNP.ReifiedPartrec.PrimrecAST) (x : Nat) (cont : SrcExpr) :
    let tagVal := PNP.ReifiedPartrec.evalAST tag x
    let branchVals := bs.map (fun b => PNP.ReifiedPartrec.evalAST b x)
    ANFEval (toANF (dispatchTagSrc tagVal branchVals))
      (PNP.ReifiedPartrec.evalAST (PNP.ComputablePeanoProof.dispatchTagAST tag bs) x) ∧
    (∀ fuel : Nat, cekMaxStack fuel (cekInit (toANF (dispatchTagSrc tagVal branchVals))) = 0) ∧
    anfSize (toANF (.letE (dispatchTagSrc tagVal branchVals) cont)) ≤
      14 * (7 * bs.length + 4 + srcSize cont) + 3 := by
  dsimp only
  let tagVal := PNP.ReifiedPartrec.evalAST tag x
  let branchVals := bs.map (fun b => PNP.ReifiedPartrec.evalAST b x)
  have hpeano := PNP.ComputablePeanoProof.evalAST_dispatchTagAST bs tag x
  have hget : branchVals[tagVal]?.getD 0 =
      PNP.ReifiedPartrec.evalAST (PNP.ComputablePeanoProof.dispatchTagAST tag bs) x := by
    rw [hpeano]
    simp only [branchVals, tagVal, List.getElem?_map]
    cases bs[PNP.ReifiedPartrec.evalAST tag x]? <;> rfl
  have hsrc := dispatchTagSrc_eval tagVal branchVals
  rw [hget] at hsrc
  have hanf := (fsdf93_src_iff_anf_eval (dispatchTagSrc_closed tagVal branchVals) _).mp hsrc
  have htail := dispatchTagANF_isTailOnly tagVal branchVals
  have hsize : anfSize (toANF (.letE (dispatchTagSrc tagVal branchVals) cont)) ≤
      14 * (7 * bs.length + 4 + srcSize cont) + 3 := by
    have hlin := anfSize_toANF_le (.letE (dispatchTagSrc tagVal branchVals) cont)
    have hlen : branchVals.length = bs.length := List.length_map ..
    simp only [srcSize, srcSize_dispatchTagSrc, hlen] at hlin
    omega
  exact ⟨hanf, fun fuel => fsdf93_direct_style_optimizations_sound.2.2.2 _ fuel htail, hsize⟩

end ComputablePeanoProofBridge

/-! ## Section 3: Bridge to `PNP.CKSAlternatingTMCore` (`CEK` as Deterministic `ATM` + Duality) -/

section CKSAlternatingTMBridge

/-- Configuration-graph alternating Turing machine `cekATM n : ATM CEKState` recognizing whether a
`CEK` state reaches observable natural number `n`:
- states with `cekObservable s = some n` are accepting (`.acc`);
- active states with `cekStep s = some s'` are existential (`.exist`) with singleton successor `[s']`;
- stuck states and terminal states with observable `≠ n` are rejecting (`.rej`). -/
def cekATM (n : Nat) : PNP.CKSAlternatingTMCore.ATM CEKState where
  mode s :=
    if cekObservable s = some n then .acc
    else match cekStep s with
      | some _ => .exist
      | none => .rej
  next s :=
    if cekObservable s = some n then []
    else match cekStep s with
      | some s' => [s']
      | none => []

/-- Every transition of `cekATM n` is deterministic: no universal states, and every existential
state has a unique successor determined by `cekStep`. -/
theorem cekATM_deterministic (n : Nat) (s : CEKState) :
    (cekATM n).mode s ≠ .univ ∧
    ((cekATM n).mode s = .exist → ∃ s', cekStep s = some s' ∧ (cekATM n).next s = [s']) := by
  unfold cekATM
  dsimp only
  by_cases hobs : cekObservable s = some n
  · simp [hobs]
  · simp only [hobs, ↓reduceIte]
    cases hs : cekStep s with
    | none => simp
    | some s' => exact ⟨by simp, fun _ => ⟨s', rfl, rfl⟩⟩

/-- **Exact Depth-Bounded Game-Tree Equivalence (`cekATM_eval_iff`):**
`(cekATM n).eval k s = true` iff the `CEK` machine reaches observable `n` from `s` in `j ≤ k`
steps. -/
theorem cekATM_eval_iff (n : Nat) : ∀ (k : Nat) (s : CEKState),
    (cekATM n).eval k s = true ↔ ∃ j ≤ k, CEKReachesIn j s n
  | 0, s => by
      rw [PNP.CKSAlternatingTMCore.ATM.eval_zero_iff]
      constructor
      · intro hm
        unfold cekATM at hm; dsimp only at hm
        by_cases hobs : cekObservable s = some n
        · exact ⟨0, Nat.le_refl 0, s, .zero s, hobs⟩
        · simp only [hobs, ↓reduceIte] at hm
          cases hs : cekStep s <;> simp [hs] at hm
      · rintro ⟨j, hj, sf, hstep, hobs⟩
        have hj0 : j = 0 := Nat.le_zero.mp hj
        subst hj0
        cases hstep
        simp [cekATM, hobs]
  | k + 1, s => by
      by_cases hobs : cekObservable s = some n
      · have hm : (cekATM n).mode s = .acc := by simp [cekATM, hobs]
        rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_acc k hm]
        exact ⟨fun _ => ⟨0, Nat.zero_le _, s, .zero s, hobs⟩, fun _ => rfl⟩
      · cases hs : cekStep s with
        | none =>
            have hm : (cekATM n).mode s = .rej := by simp [cekATM, hobs, hs]
            rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_rej k hm]
            constructor
            · intro h; cases h
            · rintro ⟨j, _, sf, hst, hfo⟩
              cases hst with
              | zero _ => exact absurd hfo hobs
              | succ hstep _ => simp [CEKStep, hs] at hstep
        | some s' =>
            have hm : (cekATM n).mode s = .exist := by simp [cekATM, hobs, hs]
            have hnx : (cekATM n).next s = [s'] := by simp [cekATM, hobs, hs]
            rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_exist k hm, hnx]
            simp only [List.mem_singleton, exists_eq_left, cekATM_eval_iff n k s']
            constructor
            · rintro ⟨j, hjk, sf, hst, hfo⟩
              exact ⟨j + 1, Nat.succ_le_succ hjk, sf, .succ hs hst, hfo⟩
            · rintro ⟨j, hjk, sf, hst, hfo⟩
              cases hst with
              | zero _ => exact absurd hfo hobs
              | succ hstep hst' =>
                  have hEq : _ = s' := cekStep_det hstep hs
                  subst hEq
                  exact ⟨_, Nat.le_of_succ_le_succ hjk, sf, hst', hfo⟩

/-- **Exact Inductive Acceptance Equivalence (`cekATM_accepts_iff`):**
`(cekATM n).Accepts s ↔ CEKReaches s n`. -/
theorem cekATM_accepts_iff (n : Nat) (s : CEKState) :
    (cekATM n).Accepts s ↔ CEKReaches s n := by
  rw [PNP.CKSAlternatingTMCore.ATM.accepts_iff_exists_eval]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, _, hreach⟩ := (cekATM_eval_iff n k s).mp hk
    exact ⟨j, hreach⟩
  · rintro ⟨k, hreach⟩
    exact ⟨k, (cekATM_eval_iff n k s).mpr ⟨k, Nat.le_refl k, hreach⟩⟩

/-- **Source-to-CKS `ATM` Equivalence (`cekATM_accepts_src_iff`):**
for every closed source expression `e` and target `n`, `(cekATM n).Accepts (cekInit (toANF e))`
holds if and only if `SrcEvalNat e n`. -/
theorem cekATM_accepts_src_iff {e : SrcExpr} (hc : SrcClosedAt 0 e) (n : Nat) :
    (cekATM n).Accepts (cekInit (toANF e)) ↔ SrcEvalNat e n := by
  rw [cekATM_accepts_iff, fsdf93_src_iff_anf_eval hc n]
  rfl

/-- Any `CEK` computation reaching ANY observable `m` in `k` steps causes `cekATM n` to halt within
depth `k` (`ATM.HaltsIn k`), regardless of whether `m = n` or `m ≠ n`. -/
theorem cekATM_haltsIn_of_reachesIn (n : Nat) :
    ∀ {k m : Nat} {s : CEKState}, CEKReachesIn k s m → (cekATM n).HaltsIn k s := by
  intro k
  induction k with
  | zero =>
      rintro m s ⟨sf, hst, hobs⟩
      cases hst
      have hnone := cekObservable_none_step hobs
      unfold PNP.CKSAlternatingTMCore.ATM.HaltsIn cekATM
      dsimp only
      by_cases hmn : cekObservable s = some n
      · exact Or.inl (by simp [hmn])
      · exact Or.inr (by simp [hmn, hnone])
  | succ k ih =>
      rintro m s ⟨sf, hst, hobs⟩
      cases hst with
      | succ hstep hst' =>
          unfold PNP.CKSAlternatingTMCore.ATM.HaltsIn cekATM
          dsimp only
          by_cases hmn : cekObservable s = some n
          · exact Or.inl (by simp [hmn])
          · refine Or.inr (Or.inr fun d hd => ?_)
            simp only [CEKStep] at hstep
            simp only [hmn, ↓reduceIte, hstep, List.mem_singleton] at hd
            subst hd
            exact ih ⟨sf, hst', hobs⟩

/-- **CKS Duality Bridge (`cekATM_dual_bridge`):**
whenever a closed source expression `e` evaluates to some observable `m` in `k` `CEK` steps on
`toANF e`, the dual alternating machine `(cekATM n).dual` computes the exact negated depth-`k`
minimax answer and accepts iff `¬ SrcEvalNat e n`. -/
theorem cekATM_dual_bridge {e : SrcExpr} (hc : SrcClosedAt 0 e) {k m : Nat} (n : Nat)
    (hreach : CEKReachesIn k (cekInit (toANF e)) m) :
    (cekATM n).HaltsIn k (cekInit (toANF e)) ∧
    (cekATM n).dual.eval k (cekInit (toANF e)) = !((cekATM n).eval k (cekInit (toANF e))) ∧
    ((cekATM n).dual.Accepts (cekInit (toANF e)) ↔ ¬ SrcEvalNat e n) := by
  have hhalts := cekATM_haltsIn_of_reachesIn n hreach
  refine ⟨hhalts,
    PNP.CKSAlternatingTMCore.ATM.eval_dual (cekATM n) hhalts, ?_⟩
  rw [PNP.CKSAlternatingTMCore.ATM.accepts_dual_iff (cekATM n) hhalts,
    cekATM_accepts_src_iff hc n]

end CKSAlternatingTMBridge

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` (Prenex `QBF` Compiled to `ANF`) -/

section SelfReduciblePSPACEBridge

/-- Compiles any prenex `QBF` instance `(qs, f)` into a closed short-circuit CBV `if0` expression
in `SrcExpr`:
- base `[]`: `.natLit (f.eval Fin.elim0).toNat`;
- existential `true :: qs`: `if0 (qbfToSrc qs (f.restrict false)) (qbfToSrc qs (f.restrict true)) 1`;
- universal `false :: qs`: `if0 (qbfToSrc qs (f.restrict false)) 0 (qbfToSrc qs (f.restrict true))`. -/
def qbfToSrc : (qs : List Bool) → PNP.FiniteSearch.Formula qs.length → SrcExpr
  | [], f => .natLit (f.eval Fin.elim0).toNat
  | true :: qs, f =>
      .if0 (qbfToSrc qs (f.restrict false)) (qbfToSrc qs (f.restrict true)) (.natLit 1)
  | false :: qs, f =>
      .if0 (qbfToSrc qs (f.restrict false)) (.natLit 0) (qbfToSrc qs (f.restrict true))

/-- Every compiled prenex `QBF` expression `qbfToSrc qs f` is closed (`SrcClosedAt 0`). -/
theorem qbfToSrc_closed (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    SrcClosedAt 0 (qbfToSrc qs f) := by
  induction qs with
  | nil => trivial
  | cons q qs ih =>
      cases q with
      | true => exact ⟨ih _, ih _, trivial⟩
      | false => exact ⟨ih _, trivial, ih _⟩

/-- Exact source CBV evaluation of `qbfToSrc qs f` matches `PNP.SelfReduciblePSPACE.evalQBF qs f`. -/
theorem qbfToSrc_eval (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    SrcEvalNat (qbfToSrc qs f) (PNP.SelfReduciblePSPACE.evalQBF qs f).toNat := by
  induction qs with
  | nil => exact .val (.natLit _)
  | cons q qs ih =>
      cases q with
      | true =>
          have h0 := ih (f.restrict false)
          have h1 := ih (f.restrict true)
          cases hb0 : PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict false) with
          | false =>
              simp only [hb0, Bool.toNat_false] at h0
              simp only [PNP.SelfReduciblePSPACE.evalQBF, hb0, Bool.false_or]
              exact .if0Zero h0 h1
          | true =>
              simp only [hb0, Bool.toNat_true] at h0
              simp only [PNP.SelfReduciblePSPACE.evalQBF, hb0, Bool.true_or, Bool.toNat_true]
              exact .if0Succ h0 (.val (.natLit 1))
      | false =>
          have h0 := ih (f.restrict false)
          have h1 := ih (f.restrict true)
          cases hb0 : PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict false) with
          | false =>
              simp only [hb0, Bool.toNat_false] at h0
              simp only [PNP.SelfReduciblePSPACE.evalQBF, hb0, Bool.false_and, Bool.toNat_false]
              exact .if0Zero h0 (.val (.natLit 0))
          | true =>
              simp only [hb0, Bool.toNat_true] at h0
              simp only [PNP.SelfReduciblePSPACE.evalQBF, hb0, Bool.true_and]
              exact .if0Succ h0 h1

/-- **Prenex `QBF` to `ANF` Compilation & `qbfLocalTest` Bridge (`qbfToANF_bridge`):**
for every prenex `QBF` instance `(qs, f)`:
1. `toANF (qbfToSrc qs f)` evaluates under `ANFEval` to `(evalQBF qs f).toNat`;
2. `toANF (qbfToSrc qs f)` satisfies the linear code-size bound `≤ 14 * srcSize (qbfToSrc qs f) + 3`;
3. for any `BoundedQBFCandidate` `run` passing `qbfLocalTest` everywhere, `run qs f = some b` iff
   `ANFEval (toANF (qbfToSrc qs f)) b.toNat`. -/
theorem qbfToANF_bridge (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    ANFEval (toANF (qbfToSrc qs f)) (PNP.SelfReduciblePSPACE.evalQBF qs f).toNat ∧
    anfSize (toANF (qbfToSrc qs f)) ≤ 14 * srcSize (qbfToSrc qs f) + 3 ∧
    (∀ (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate),
      (∀ qs' f', PNP.SelfReduciblePSPACE.qbfLocalTest run qs' f' = true) →
      ∀ b : Bool, run qs f = some b ↔ ANFEval (toANF (qbfToSrc qs f)) b.toNat) := by
  have hanf : ANFEval (toANF (qbfToSrc qs f)) (PNP.SelfReduciblePSPACE.evalQBF qs f).toNat :=
    (fsdf93_src_iff_anf_eval (qbfToSrc_closed qs f) _).mp (qbfToSrc_eval qs f)
  refine ⟨hanf, anfSize_toANF_le (qbfToSrc qs f), ?_⟩
  intro run hlocal b
  have hrun := (PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct run).mp hlocal qs f
  rw [hrun, Option.some.injEq]
  constructor
  · intro heq; subst heq; exact hanf
  · intro hb
    have hnat : (PNP.SelfReduciblePSPACE.evalQBF qs f).toNat = b.toNat :=
      anfEval_unique hanf hb
    cases h1 : PNP.SelfReduciblePSPACE.evalQBF qs f <;> cases b <;> simp [h1] at hnat ⊢

end SelfReduciblePSPACEBridge

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` (`BinaryMachine` Row Dispatch in ANF) -/

section GrandBarrierSynthesisBridge

/-- Compiles a `BinaryMachine.Program` transition row `PNP.GrandBarrierSynthesis.progAt p q` at
encoded symbol index `sym` into a closed `dispatchTagSrc` expression returning `ins.1 + 1` when
`ins.1 < p.length` and `0` otherwise. -/
def bmRowNextStateSrc (p : PNP.BinaryMachine.Program) (q sym : Nat) : SrcExpr :=
  match PNP.GrandBarrierSynthesis.progAt p q with
  | none => .natLit 0
  | some row =>
      dispatchTagSrc sym (row.map fun ins => if ins.1 < p.length then ins.1 + 1 else 0)

/-- `bmRowNextStateSrc p q sym` is closed for every program `p`, state `q`, and symbol code `sym`. -/
theorem bmRowNextStateSrc_closed (p : PNP.BinaryMachine.Program) (q sym : Nat) :
    SrcClosedAt 0 (bmRowNextStateSrc p q sym) := by
  unfold bmRowNextStateSrc
  cases PNP.GrandBarrierSynthesis.progAt p q with
  | none => trivial
  | some row => exact dispatchTagSrc_closed sym _

/-- `toANF (bmRowNextStateSrc p q sym)` is strictly tail-only (`cekMaxStack = 0`). -/
theorem bmRowNextStateANF_isTailOnly (p : PNP.BinaryMachine.Program) (q sym : Nat) :
    IsTailOnly (toANF (bmRowNextStateSrc p q sym)) := by
  unfold bmRowNextStateSrc
  cases PNP.GrandBarrierSynthesis.progAt p q with
  | none => simp [toANF, norm_natLit, applyTargetVal, IsTailOnly, IsTailOnlyVal]
  | some row => exact dispatchTagANF_isTailOnly sym _

/-- **Transition-Row ANF Dispatch Bridge (`bmRowNextStateANF_of_step`):**
whenever `BinaryMachine.step p c = some c'`, the compiled ANF row-dispatch program
`toANF (bmRowNextStateSrc p c.1 (Encodable.encode c.2.2.1))` evaluates under both `SrcEvalNat` and
`ANFEval` to `c'.1 + 1`, and executes with zero `CEK` continuation stack (`cekMaxStack = 0`). -/
theorem bmRowNextStateANF_of_step (p : PNP.BinaryMachine.Program)
    {c c' : PNP.BinaryMachine.Config} (hstep : PNP.BinaryMachine.step p c = some c') :
    SrcEvalNat (bmRowNextStateSrc p c.1 (Encodable.encode c.2.2.1)) (c'.1 + 1) ∧
    ANFEval (toANF (bmRowNextStateSrc p c.1 (Encodable.encode c.2.2.1))) (c'.1 + 1) ∧
    (∀ fuel : Nat,
      cekMaxStack fuel (cekInit (toANF (bmRowNextStateSrc p c.1 (Encodable.encode c.2.2.1)))) = 0) := by
  unfold PNP.BinaryMachine.step PNP.BinaryMachine.lookup at hstep
  cases hrow : p[c.1]? with
  | none => simp [hrow] at hstep
  | some row =>
      simp only [hrow, Option.bind_some] at hstep
      cases hins : row[Encodable.encode c.2.2.1]? with
      | none => simp [hins] at hstep
      | some ins =>
          simp only [hins, Option.bind_some] at hstep
          by_cases hlt : ins.1 < p.length
          · simp only [hlt, ↓reduceIte] at hstep
            cases hact : PNP.BinaryMachine.action ins.2 c.2 with
            | none => simp [hact] at hstep
            | some td =>
                simp only [hact, Option.map_some, Option.some.injEq] at hstep
                subst hstep
                let mapped := row.map fun i => if i.1 < p.length then i.1 + 1 else 0
                have hsrc0 := dispatchTagSrc_eval (Encodable.encode c.2.2.1) mapped
                have hget : mapped[Encodable.encode c.2.2.1]?.getD 0 = ins.1 + 1 := by
                  simp only [mapped, List.getElem?_map, hins]
                  simp [hlt]
                rw [hget] at hsrc0
                have hprog : bmRowNextStateSrc p c.1 (Encodable.encode c.2.2.1) =
                    dispatchTagSrc (Encodable.encode c.2.2.1) mapped := by
                  simp [bmRowNextStateSrc, PNP.GrandBarrierSynthesis.progAt, hrow, mapped]
                rw [← hprog] at hsrc0
                have hanf := (fsdf93_src_iff_anf_eval (bmRowNextStateSrc_closed p c.1 _) _).mp hsrc0
                have htail := bmRowNextStateANF_isTailOnly p c.1 (Encodable.encode c.2.2.1)
                exact ⟨hsrc0, hanf,
                  fun fuel => fsdf93_direct_style_optimizations_sound.2.2.2 _ fuel htail⟩
          · simp only [hlt, ↓reduceIte] at hstep; cases hstep

end GrandBarrierSynthesisBridge

/-! ## Section 6: Grand Capstone Atlas (`fsdf93_grand_atlas`) -/

/-- **Flanagan–Sabry–Duba–Felleisen (1993) Grand Capstone Atlas (`fsdf93_grand_atlas`):**
unifies all four modules and five public cross-module structural bridges into a single
kernel-checked theorem:
1. **CBV & ANF `CEK` Foundations (`FSDF93ANFSyntaxAndCEKCore`):** deterministic source CBV
   evaluation (`srcStep_det`), deterministic `CEK` evaluation (`anfEval_unique`), and single-step
   tail-call stack preservation (`cekStep_tailApp_stack_eq`).
2. **One-Pass Linear `toANF` & Confluent `A`-Reductions (`FSDF93CPStoANFTranslationCore`):**
   strict ANF well-formedness (`toANF_isStrictANF`), linear code-size bound (`anfSize_toANF_le`),
   exact idempotence (`toANF_idempotent`), exponential-vs-linear `if0` join-point separation
   (`naiveIf0DupSize_ge_pow`, `toANF_nestedIf0Chain_linear`), strong normalization
   (`aRed_strongly_normalizing`), confluence (`aRed_confluent`), unique `A`-normal forms
   (`aRed_unique_nf`), and big-step soundness (`aRedHead_preserves_srcEval`).
3. **Three Flagship Theorems (`FSDF93ANFSoundnessAndEquivTheorem`):** exact bidirectional
   `SrcEvalNat e n ↔ ANFEval (toANF e) n`, direct-style optimization soundness (copy propagation,
   pure dead `let` elimination, constant folding, tail-only `cekMaxStack = 0`), impure-DCE
   unsoundness, left-to-right evaluation-order sensitivity, and kernel-checked `rfl` traces.
4. **Five Live Public Structural Bridges (`ANFCompilationFSDF93Atlas`):** `FiniteAutomata`
   (`wordDFA` & `compile` tail-only ANF recognizers), `ComputablePeanoProof` (`dispatchTagAST`
   linear join-point ANF), `CKSAlternatingTMCore` (`cekATM` exact acceptance & CKS dualization),
   `SelfReduciblePSPACE` (prenex `QBF` compiled to ANF & `qbfLocalTest`), and
   `GrandBarrierSynthesis` (`BinaryMachine` transition-row ANF dispatch + `sat_tautFormula`). -/
theorem fsdf93_grand_atlas :
    -- (1) Deterministic CBV + ANF CEK machine + tail-call stack preservation:
    ((∀ e e₁ e₂, SrcStep e e₁ → SrcStep e e₂ → e₁ = e₂) ∧
     (∀ a n₁ n₂, ANFEval a n₁ → ANFEval a n₂ → n₁ = n₂) ∧
     (∀ v₁ v₂ env K s', cekStep ⟨.tailApp v₁ v₂, env, K⟩ = some s' →
       s'.stack = K)) ∧
    -- (2) Linear one-pass toANF, strict ANF, idempotence, exponential separation, & A-reductions:
    ((∀ e, IsStrictANFSrc (anfToSrc (toANF e)) ∧ anfSize (toANF e) ≤ 14 * srcSize e + 3 ∧
        toANF (anfToSrc (toANF e)) = toANF e) ∧
     (∀ d, 2 ^ d ≤ naiveIf0DupSize d ∧
        anfSize (toANF (nestedIf0Chain d)) ≤ 70 * d + 17) ∧
     (∀ e, Acc (fun y x => ARed x y) e) ∧
     (∀ e e₁ e₂, ARedStar e e₁ → ARedStar e e₂ → AJoinable e₁ e₂) ∧
     (∀ e nf₁ nf₂, ARedStar e nf₁ → IsANormalForm nf₁ →
        ARedStar e nf₂ → IsANormalForm nf₂ → nf₁ = nf₂) ∧
     (∀ e e' w, ARedHead e e' → (SrcEval e w ↔ SrcEval e' w))) ∧
    -- (3) Exact bidirectional equivalence, direct-style optimizations, sharpness & traces:
    ((∀ e n, SrcClosedAt 0 e → (SrcEvalNat e n ↔ ANFEval (toANF e) n)) ∧
     (∀ v e w n, evalVal [] v = some w →
        (ANFEval (.letC (.val v) e) n ↔ ANFEval (anfSubst0 v e) n)) ∧
     (∀ c e n, IsPureANFComp [] c →
        (ANFEval (.letC c (anfShift 1 0 e)) n ↔ ANFEval e n)) ∧
     (∀ op n₁ n₂ e n,
        ANFEval (.letC (.binOp op (.nat n₁) (.nat n₂)) e) n ↔
          ANFEval (anfSubst0 (.nat (op.eval n₁ n₂)) e) n) ∧
     (∀ e fuel, IsTailOnly e → cekMaxStack fuel (cekInit e) = 0) ∧
     (¬ SrcEvalNat impureDeadLetSrc 42 ∧ ¬ ANFEval (toANF impureDeadLetSrc) 42 ∧
        SrcEvalNat (factAppSrc 4) 24 ∧ cekMaxStack 200 (cekInit (toANF (factAppSrc 4))) = 4 ∧
        SrcEvalNat (countdownAppSrc 30) 0 ∧
        (∀ n fuel, cekMaxStack fuel (cekInit (toANF (countdownAppSrc n))) ≤ 1))) ∧
    -- (4) Five live public structural bridges:
    ((∀ words input,
        (ANFEval (toANF (wordListMatchSrc words input)) 1 ↔
          input ∈ (PNP.FiniteAutomata.compile words).accepts) ∧
        (∀ fuel, cekMaxStack fuel (cekInit (toANF (wordListMatchSrc words input))) = 0)) ∧
     (∀ tag bs x,
        ANFEval (toANF (dispatchTagSrc (PNP.ReifiedPartrec.evalAST tag x)
            (bs.map (fun b => PNP.ReifiedPartrec.evalAST b x))))
          (PNP.ReifiedPartrec.evalAST (PNP.ComputablePeanoProof.dispatchTagAST tag bs) x)) ∧
     (∀ e n, SrcClosedAt 0 e →
        ((cekATM n).Accepts (cekInit (toANF e)) ↔ SrcEvalNat e n)) ∧
     (∀ qs f, ANFEval (toANF (qbfToSrc qs f)) (PNP.SelfReduciblePSPACE.evalQBF qs f).toNat) ∧
     (∀ p c c', PNP.BinaryMachine.step p c = some c' →
        ANFEval (toANF (bmRowNextStateSrc p c.1 (Encodable.encode c.2.2.1))) (c'.1 + 1)) ∧
     (∀ N₀ : Nat, PNP.FiniteSearch.sat (PNP.GrandBarrierSynthesis.tautFormula N₀) = true)) := by
  refine ⟨⟨fun _ _ _ => srcStep_det, fun _ _ _ => anfEval_unique,
      fun _ _ _ _ _ h => cekStep_tailApp_stack_eq h⟩, ?_, ?_, ?_⟩
  · refine ⟨fun e => ⟨toANF_isStrictANF e, anfSize_toANF_le e, toANF_idempotent e⟩,
      fun d => ⟨naiveIf0DupSize_ge_pow d, toANF_nestedIf0Chain_linear d⟩,
      aRed_strongly_normalizing,
      fun _ _ _ => aRed_confluent,
      fun _ _ _ => aRed_unique_nf,
      fun _ _ w h => aRedHead_preserves_srcEval h w⟩
  · have hopt := fsdf93_direct_style_optimizations_sound
    have hsh := fsdf93_sharpness_and_traces
    exact ⟨fun _ n hc => fsdf93_src_iff_anf_eval hc n,
      hopt.1, hopt.2.1, hopt.2.2.1, hopt.2.2.2,
      ⟨hsh.1.1, hsh.1.2.1, hsh.2.2.2.1.1, hsh.2.2.2.1.2.2,
        hsh.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.2.2⟩⟩
  · exact ⟨fun words input => ⟨(wordListMatchANF_bridge words input).2.1,
        (wordListMatchANF_bridge words input).2.2⟩,
      fun tag bs x => (dispatchTagANF_bridge tag bs x (.natLit 0)).1,
      fun _ n hc => cekATM_accepts_src_iff hc n,
      fun qs f => (qbfToANF_bridge qs f).1,
      fun p _ _ hs => (bmRowNextStateANF_of_step p hs).2.1,
      PNP.GrandBarrierSynthesis.sat_tautFormula⟩

end PNP.ANFCompilationFSDF93Atlas
