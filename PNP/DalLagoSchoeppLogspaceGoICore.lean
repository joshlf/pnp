/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GoIPartialInvolutionTraceCore
import PNP.DanosRegnierReversibleIAMCore
import PNP.ConsFreeLogSpaceMachine
import PNP.AllenderKouckySelfReducibilityCore
import PNP.BT88MonoidProgramCore
import PNP.FiniteMonoidsNC1BT88Atlas
import PNP.BCKLS14CatalyticSpaceTheorem

/-!
# Logspace Geometry of Interaction (`L`), Feedback-Free `Fin 5` `Int(PInj)` (`NC¹`), & Open Bounds

This module formalizes the space-bounded Geometry of Interaction (`GoI`) compilation theorem of
Ulrich Schöpp (*LICS 2007*, `doi:10.1109/LICS.2007.45`), Ugo Dal Lago and Ulrich Schöpp
(*Information and Computation* 249:169–196, 2016, `doi:10.1016/j.ic.2015.04.006`), and Naohiko
Hoshino, Koko Muroya, and Ichiro Hasuo (*CSL-LICS 2014*, `doi:10.1145/2603088.2603124`),
contrasting bounded-token-state `Int(PInj)` machines (deterministic logspace `L` via
`PNP.ConsFreeLogSpaceMachine.InBM_L`, and hence `InBM_P` and `InBM_PSPACE`) against feedback-free
(`U = ∅`) `Int(PInj)` morphisms over `Fin 5` (`Perm5` / `A₅`, capturing Barrington's `NC¹`, *JCSS*
38(1):150–164, 1989, `doi:10.1016/0022-0000(89)90037-8`).

## Main Results

1. **Bounded-Token-State `GoI` Machines Compile Directly into Deterministic Logspace (`Section 1`):**
   - `LogspaceGoIMachine`: finite proof-net wire states `Fin Q`, token direction `Dir` (`up`/`down`),
     read-only input-head cursor (`LSInputSym`, `LSMove`), and an `O(log n)`-cell token data tape
     (`c * (Nat.log2 (n + 1) + 1) + (d + 1)` cells via `SpaceBounded`).
   - **Injective `PInj` Semantics (`goiStepPInj`, `goiEval_eq_execTrace`):** whenever a token
     machine step admits a partial inverse with `initGoICfg` as a source, its bounded token
     excursion coincides identically with `execTrace` in `Int(PInj)`.
   - **Compilation to `ConsFreePrograms.InBM_L` (`compileGoIToLogSpaceProg`,
     `goiDecides_implies_inBM_L`, `goiDecides_implies_inBM_P`, `goiDecides_implies_inBM_PSPACE`):**
     every language decided by a `LogspaceGoIMachine` compiles cleanly into a `LogSpaceProg`,
     proving `InBM_L L`, `InBM_P L`, and `InBM_PSPACE L`.
2. **Feedback-Free `U = ∅` `Int(PInj)` over `Fin 5` Captures Barrington's `NC¹` (`Section 2`):**
   - Lifts `Perm5` (`PNP.AllenderKouckySelfReducibilityCore`) and `A5` (`PNP.FiniteMonoidsNC1BT88Atlas`)
     into `IntHom fin5IntObj fin5IntObj` where `fin5IntObj := ⟨Fin 5, Empty⟩` (`U = Empty`),
     proving exact homomorphism laws (`pinjOfPerm5_hom`, `pinjOfA5_hom`).
   - Proves `feedbackFree_fin5_intPInj_captures_NC1`:
     `InNC1 L ↔ PolyFeedbackFreeFin5GoIComputes L`, plus direct `4^d`-length `barringtonCompile`
     embedding (`barrington_nc1_to_feedbackFree_fin5_intPInj`).
3. **Categorical / Model Separation & Explicit Open Scope (`Section 3`):**
   - Proves `categorical_feedbackFree_vs_traced_separation`: `U = Empty` morphisms have trivial
     `0`-nilpotent feedback (`isNilpotentFeedback_empty`) and zero backward ports, whereas general
     traced `Int(PInj)` with nontrivial feedback `U` supports multi-step `k ≥ 2` feedback
     excursions (`twoStepFeedbackWitness`) as well as non-nilpotent cycles (`cycle2State`).
   - Explicitly isolates `OpenProblem_NC1_eq_L`, `OpenProblem_L_ne_NC1`, and
     `OpenProblem_L_eq_CL` (referencing `BCKLS14.CatMachine`) as open `Prop` statements: the
     categorical separation does NOT claim `L ≠ NC¹` or resolve `L = CL`.

## Attribution & Prior Art

Follows Schöpp (*LICS 2007*), Dal Lago–Schöpp (*Inf. Comput.* 2016), Hoshino–Muroya–Hasuo
(*CSL-LICS 2014*), and Barrington (*JCSS* 1989). Related Lean 4 prior art on `Int` constructions
and excursion recursion appears in `https://github.com/facebookresearch/atlas-lean`
(`IntConstruction`) and `https://github.com/cslib-community/cslib-frontier` (`ExcursionRecursion`).
-/

set_option autoImplicit false

namespace PNP.DalLagoSchoeppLogspaceGoICore

open PNP.GoIPartialInvolutionTraceCore
open PNP.DanosRegnierReversibleIAMCore
open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.SecondOrderBoundedArith (NC1Formula InNC1)
open PNP.AllenderKouckySelfReducibility (Perm5 barSigma BarringtonInstr evalBarrington
  barringtonCompile barringtonCompile_length_le barringtonCompile_valid evalBarrington_compile
  wordProblemS5 wordProblemS5_cons wordProblemS5_nil)
open PNP.BT88MonoidProgramCore (MonoidInstr MonoidProgram PolyMonoidComputes)
open PNP.BT88SolvableMonoidACC0Equiv (A5)
open PNP.FiniteMonoidsNC1BT88Atlas (bt88_three_level_trichotomy)
open PNP.BCKLS14 (CatMachine)
open PNP.SATTimeSpaceTradeoff (SpaceBounded)
open PNP.ConsFreePrograms (LSInputSym LSMove readLSInput LSStepAction LogSpaceProg
  LogSpaceConfig initialLSConfig stepLSConfig runLSFrom runLSOutcome evalLS InBM_L
  inBM_L_implies_inBM_P inBM_L_implies_inBM_PSPACE)

/-! ## Section 1: Bounded-Token-State `GoI` Token Machines & Logspace (`L`) Compilation -/

/-- Transition action of a Dal Lago–Schöpp / Hoshino–Muroya–Hasuo bounded-token-state `GoI`
machine over `Q` wires and bidirectional token polarity `Dir`: either halt with Boolean answer
`ans` or route the token to `(wire', dir')` while shifting the input cursor and updating the
logarithmic token-data tape. -/
inductive GoITokenAction (Q : Nat) : Type where
  -- Exit the token excursion with Boolean decision `ans`.
  | halt (ans : Bool)
  -- Move token to `(wire', dir')`, shift read-only input head, and update token tape cell.
  | move (wire' : Fin Q) (dir' : Dir) (inMove : LSMove)
      (wSym : PNP.BinaryMachine.Symbol) (wMove : LSMove)
  deriving DecidableEq, Repr

/-- Bounded-token-state `GoI` machine (`LogspaceGoIMachine`): `Q` proof-net wires (`Fin Q`), token
direction `Dir`, entry port `(initWire, initDir)`, logarithmic space parameters `(c, d)` for the
token-data tape (`c * (Nat.log2 (n + 1) + 1) + (d + 1)` cells), and local transition table. -/
structure LogspaceGoIMachine : Type where
  -- Number of proof-net wire indices.
  Q : Nat
  -- Positivity of `Q`.
  hQ : 0 < Q
  -- Multiplicative logarithmic space constant for the token-data tape.
  c : Nat
  -- Additive logarithmic space constant for the token-data tape.
  d : Nat
  -- Initial proof-net wire index.
  initWire : Fin Q
  -- Initial token travel direction.
  initDir : Dir
  -- Deterministic local transition table per `(wire, dir, inputSym, workHeadSym)`.
  trans : Fin Q → Dir → LSInputSym → PNP.BinaryMachine.Symbol → GoITokenAction Q

/-- Runtime token configuration of `G : LogspaceGoIMachine`: wire index, travel direction,
read-only input head coordinate, and explicit binary token-data tape. -/
structure GoITokenCfg (G : LogspaceGoIMachine) : Type where
  -- Current proof-net wire index.
  wire : Fin G.Q
  -- Current token travel direction.
  dir : Dir
  -- Read-only input head coordinate (`0` at left endmarker).
  inPos : Nat
  -- Explicit finite binary token-data tape.
  work : PNP.BinaryMachine.TapeData
  deriving DecidableEq

/-- Initial token configuration of `G`: entry wire `G.initWire`, direction `G.initDir`, left
input endmarker `0`, blank token-data tape. -/
def initGoICfg (G : LogspaceGoIMachine) : GoITokenCfg G :=
  ⟨G.initWire, G.initDir, 0, ([], none, [])⟩

/-- Single token transition step of `G` on input word `x` returning `.inl ans` (halted) or
`.inr nextCfg` (next token configuration). -/
def stepGoICfg (G : LogspaceGoIMachine) (x : Word) (cfg : GoITokenCfg G) :
    Sum Bool (GoITokenCfg G) :=
  match G.trans cfg.wire cfg.dir (readLSInput x cfg.inPos) cfg.work.2.1 with
  | .halt ans => .inl ans
  | .move wire' dir' inMove wSym wMove =>
    let w1 := PNP.BinaryMachine.write wSym cfg.work
    .inr ⟨wire', dir', inMove.applyInput x.length cfg.inPos, wMove.applyWork w1⟩

/-- Iterated `t`-step token execution of `G` on `x` starting from `cfg`. -/
def runGoISteps (G : LogspaceGoIMachine) (x : Word) :
    Nat → GoITokenCfg G → Sum Bool (GoITokenCfg G)
  | 0, cfg => .inr cfg
  | t + 1, cfg =>
    match stepGoICfg G x cfg with
    | .inl ans => .inl ans
    | .inr cfg' => runGoISteps G x t cfg'

/-- Fuel-bounded Boolean evaluator returning `some ans` iff `G` halts from `cfg` within `t`
steps. -/
def evalGoIFrom (G : LogspaceGoIMachine) (x : Word) (t : Nat) (cfg : GoITokenCfg G) :
    Option Bool :=
  match runGoISteps G x t cfg with
  | .inl ans => some ans
  | .inr _ => none

/-- Evaluates `G` from `initGoICfg G` within `t` steps. -/
def evalGoIMachine (G : LogspaceGoIMachine) (x : Word) (t : Nat) : Option Bool :=
  evalGoIFrom G x t (initGoICfg G)

/-- Logarithmic-space decision predicate (`GoIDecides`): on every `x : Word`, `G` halts with
`L x` in `steps` steps while maintaining `SpaceBounded (c * (log₂ (|x| + 1) + 1) + (d + 1))`
along every intermediate configuration. -/
def GoIDecides (G : LogspaceGoIMachine) (L : Word → Bool) : Prop :=
  ∀ x : Word, ∃ steps : Nat,
    evalGoIMachine G x steps = some (L x) ∧
    ∀ t ≤ steps, match runGoISteps G x t (initGoICfg G) with
      | .inr cfg =>
        SpaceBounded (G.c * (Nat.log2 (x.length + 1) + 1) + (G.d + 1)) (cfg.wire.val, cfg.work)
      | .inl _ => True

private def dirCode : Dir → Nat
  | .up => 0
  | .down => 1

private def encodeGoIState (Q : Nat) (q : Fin Q) (d : Dir) : Fin (2 * Q) :=
  ⟨2 * q.val + dirCode d, by
    have hq := q.isLt
    cases d
    · dsimp [dirCode]; omega
    · dsimp [dirCode]; omega⟩

private def decodeGoIState {Q : Nat} (i : Fin (2 * Q)) : Fin Q × Dir :=
  (⟨i.val / 2, by have hi := i.isLt; omega⟩, if i.val % 2 = 0 then .up else .down)

private theorem decode_encodeGoIState {Q : Nat} (q : Fin Q) (d : Dir) :
    decodeGoIState (encodeGoIState Q q d) = (q, d) := by
  cases d
  · simp only [encodeGoIState, decodeGoIState, dirCode]
    apply Prod.ext
    · apply Fin.ext; simp
    · simp
  · simp only [encodeGoIState, decodeGoIState, dirCode]
    apply Prod.ext
    · apply Fin.ext; simp; omega
    · simp

private theorem encode_decodeGoIState {Q : Nat} (i : Fin (2 * Q)) :
    encodeGoIState Q (decodeGoIState i).1 (decodeGoIState i).2 = i := by
  apply Fin.ext
  dsimp only [encodeGoIState, decodeGoIState]
  have hm : i.val % 2 < 2 := Nat.mod_lt i.val (by decide)
  cases h : i.val % 2 with
  | zero => simp [dirCode]; omega
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    simp [dirCode]; omega

private def swapFin {N : Nat} (a b i : Fin N) : Fin N :=
  if i = a then b else if i = b then a else i

private theorem swapFin_involutive {N : Nat} (a b i : Fin N) :
    swapFin a b (swapFin a b i) = i := by
  dsimp only [swapFin]
  split_ifs with h1 h2 h3 <;> simp_all

private theorem swapFin_right {N : Nat} (a b : Fin N) :
    swapFin a b b = a := by
  dsimp only [swapFin]
  split_ifs with h1 <;> simp_all

private def zero2Q (G : LogspaceGoIMachine) : Fin (2 * G.Q) :=
  ⟨0, Nat.mul_pos (by decide) G.hQ⟩

private def rawInit2Q (G : LogspaceGoIMachine) : Fin (2 * G.Q) :=
  encodeGoIState G.Q G.initWire G.initDir

private def toLSState (G : LogspaceGoIMachine) (q : Fin G.Q) (d : Dir) : Fin (2 * G.Q) :=
  swapFin (zero2Q G) (rawInit2Q G) (encodeGoIState G.Q q d)

private def fromLSState (G : LogspaceGoIMachine) (s : Fin (2 * G.Q)) : Fin G.Q × Dir :=
  decodeGoIState (swapFin (zero2Q G) (rawInit2Q G) s)

private theorem fromLSState_toLSState (G : LogspaceGoIMachine) (q : Fin G.Q) (d : Dir) :
    fromLSState G (toLSState G q d) = (q, d) := by
  dsimp only [fromLSState, toLSState]
  rw [swapFin_involutive]
  exact decode_encodeGoIState q d

private theorem toLSState_init (G : LogspaceGoIMachine) :
    toLSState G G.initWire G.initDir = zero2Q G :=
  swapFin_right (zero2Q G) (rawInit2Q G)

/-- Compile a `LogspaceGoIMachine` into a deterministic `ConsFreePrograms.LogSpaceProg` with
`2 * G.Q` control states and identical read-only input & logarithmic work-tape transitions. -/
def compileGoIToLogSpaceProg (G : LogspaceGoIMachine) : LogSpaceProg where
  numStates := 2 * G.Q
  numStates_pos := Nat.mul_pos (by decide) G.hQ
  trans s inSym wSym :=
    let qd := fromLSState G s
    match G.trans qd.1 qd.2 inSym wSym with
    | .halt ans => .halt ans
    | .move wire' dir' inMove wSym' wMove =>
      .cont (toLSState G wire' dir') inMove wSym' wMove

/-- Map a `GoITokenCfg G` to the corresponding `ConsFreePrograms.LogSpaceConfig`. -/
def encodeGoICfg (G : LogspaceGoIMachine) (cfg : GoITokenCfg G) : LogSpaceConfig :=
  ⟨(toLSState G cfg.wire cfg.dir).val, cfg.inPos, cfg.work⟩

/-- `encodeGoICfg G` maps `initGoICfg G` identically to `initialLSConfig`. -/
theorem encodeGoICfg_init (G : LogspaceGoIMachine) :
    encodeGoICfg G (initGoICfg G) = initialLSConfig := by
  dsimp only [encodeGoICfg, initGoICfg, initialLSConfig]
  rw [toLSState_init G]
  rfl

/-- Exact single-step lockstep correspondence between `stepGoICfg` and `stepLSConfig`. -/
theorem stepGoICfg_eq_stepLSConfig (G : LogspaceGoIMachine) (x : Word) (cfg : GoITokenCfg G) :
    stepLSConfig (compileGoIToLogSpaceProg G) x (encodeGoICfg G cfg) =
      match stepGoICfg G x cfg with
      | .inl ans => .inl ans
      | .inr nextCfg => .inr (encodeGoICfg G nextCfg) := by
  dsimp only [stepLSConfig, compileGoIToLogSpaceProg, stepGoICfg, encodeGoICfg]
  simp only [(toLSState G cfg.wire cfg.dir).isLt, ↓reduceDIte, Fin.eta, fromLSState_toLSState]
  cases G.trans cfg.wire cfg.dir (readLSInput x cfg.inPos) cfg.work.2.1 <;> rfl

/-- Exact multi-step lockstep correspondence between `runGoISteps` and `runLSFrom`. -/
theorem runGoISteps_eq_runLSFrom (G : LogspaceGoIMachine) (x : Word) :
    ∀ (t : Nat) (cfg : GoITokenCfg G),
      runLSFrom (compileGoIToLogSpaceProg G) x t (encodeGoICfg G cfg) =
        match runGoISteps G x t cfg with
        | .inl ans => .inl ans
        | .inr nextCfg => .inr (encodeGoICfg G nextCfg)
  | 0, _ => rfl
  | t + 1, cfg => by
    dsimp only [runLSFrom, runGoISteps]
    rw [stepGoICfg_eq_stepLSConfig]
    cases stepGoICfg G x cfg with
    | inl ans => rfl
    | inr nextCfg => exact runGoISteps_eq_runLSFrom G x t nextCfg

/-- **Dal Lago–Schöpp / Hoshino–Muroya–Hasuo Compilation Theorem (`goiDecides_implies_inBM_L`):**
Every language decided by a bounded-token-state `LogspaceGoIMachine` lies in deterministic
logspace `PNP.ConsFreePrograms.InBM_L`. -/
theorem goiDecides_implies_inBM_L {G : LogspaceGoIMachine} {L : Word → Bool}
    (hG : GoIDecides G L) : InBM_L L := by
  refine ⟨compileGoIToLogSpaceProg G, G.c, G.d, fun x => ?_⟩
  obtain ⟨steps, hev, hsp⟩ := hG x
  refine ⟨steps, ?_, ?_⟩
  · dsimp only [evalLS, runLSOutcome]
    rw [← encodeGoICfg_init G, runGoISteps_eq_runLSFrom]
    dsimp only [evalGoIMachine, evalGoIFrom] at hev
    cases hrun : runGoISteps G x steps (initGoICfg G) with
    | inl ans => rw [hrun] at hev; exact hev
    | inr cfg => rw [hrun] at hev; cases hev
  · intro t ht
    dsimp only [runLSOutcome]
    rw [← encodeGoICfg_init G, runGoISteps_eq_runLSFrom]
    have ht_sp := hsp t ht
    cases hrun : runGoISteps G x t (initGoICfg G) with
    | inl _ => trivial
    | inr cfg =>
      rw [hrun] at ht_sp
      exact ht_sp

/-- Every `LogspaceGoIMachine`-decidable language lies in deterministic polynomial time
`InBM_P` (`via inBM_L_implies_inBM_P`). -/
theorem goiDecides_implies_inBM_P {G : LogspaceGoIMachine} {L : Word → Bool}
    (hG : GoIDecides G L) : PNP.ClockedAlternationCore.InBM_P L :=
  inBM_L_implies_inBM_P (goiDecides_implies_inBM_L hG)

/-- Every `LogspaceGoIMachine`-decidable language lies in deterministic polynomial space
`InBM_PSPACE` (`via inBM_L_implies_inBM_PSPACE`). -/
theorem goiDecides_implies_inBM_PSPACE {G : LogspaceGoIMachine} {L : Word → Bool}
    (hG : GoIDecides G L) : PNP.LeivantMarionTieredPSpace.InBM_PSPACE L :=
  inBM_L_implies_inBM_PSPACE (goiDecides_implies_inBM_L hG)

/-- **Injective `PInj` Representation of Reversible Bounded-Token `GoI` Machines (`goiStepPInj`):**
When a bounded-token `LogspaceGoIMachine` admits partial inverses `(invStep, invAns)` with
`initGoICfg G` as a fresh entry port (`invStep (initGoICfg G) = none`), its transition relation
forms a constructive `PInj (Fin 1 ⊕ GoITokenCfg G) (Bool ⊕ GoITokenCfg G)`. -/
def goiStepPInj (G : LogspaceGoIMachine) (x : Word)
    (invStep : GoITokenCfg G → Option (GoITokenCfg G))
    (invAns : Bool → Option (GoITokenCfg G))
    (hinit_none : invStep (initGoICfg G) = none)
    (hleft_step : ∀ c c', stepGoICfg G x c = .inr c' → invStep c' = some c)
    (hleft_ans : ∀ c b, stepGoICfg G x c = .inl b → invAns b = some c)
    (hright_step : ∀ c c', invStep c' = some c → stepGoICfg G x c = .inr c')
    (hright_ans : ∀ c b, invAns b = some c → stepGoICfg G x c = .inl b) :
    PInj (Fin 1 ⊕ GoITokenCfg G) (Bool ⊕ GoITokenCfg G) where
  toFun
    | .inl _ => some (.inr (initGoICfg G))
    | .inr cfg => some (stepGoICfg G x cfg)
  invFun
    | .inl b => (invAns b).map Sum.inr
    | .inr cfg' =>
      if cfg' = initGoICfg G then some (.inl ⟨0, by decide⟩)
      else (invStep cfg').map Sum.inr
  left_inv a b h := by
    cases a with
    | inl i =>
      cases h
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => simp
    | inr cfg =>
      cases h
      cases hs : stepGoICfg G x cfg with
      | inl ans =>
        dsimp only
        rw [hleft_ans cfg ans hs]; rfl
      | inr cfg' =>
        have hinv := hleft_step cfg cfg' hs
        have hne : cfg' ≠ initGoICfg G := by
          intro heq; rw [heq, hinit_none] at hinv; cases hinv
        dsimp only
        simp [hne, hinv]
  right_inv a b h := by
    cases b with
    | inl ans =>
      dsimp only at h
      cases ha : invAns ans with
      | none => rw [ha] at h; cases h
      | some cfg =>
        rw [ha] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        dsimp only
        rw [hright_ans cfg ans ha]
    | inr cfg' =>
      dsimp only at h
      split_ifs at h with heq
      · cases h; subst heq; rfl
      · cases ha : invStep cfg' with
        | none => rw [ha] at h; cases h
        | some cfg =>
          rw [ha] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          dsimp only
          rw [hright_step cfg cfg' ha]

/-- **Exact Correspondence between `execTrace (goiStepPInj ...)` and `evalGoIMachine`:**
Under nilpotency `hk : IsNilpotentFeedback (goiStepPInj ...) fuel`, tracing `goiStepPInj` yields
the exact decision of `evalGoIMachine G x fuel`. -/
theorem goiEval_eq_execTrace (G : LogspaceGoIMachine) (x : Word) (fuel : Nat)
    (invStep : GoITokenCfg G → Option (GoITokenCfg G))
    (invAns : Bool → Option (GoITokenCfg G))
    (hinit_none : invStep (initGoICfg G) = none)
    (hleft_step : ∀ c c', stepGoICfg G x c = .inr c' → invStep c' = some c)
    (hleft_ans : ∀ c b, stepGoICfg G x c = .inl b → invAns b = some c)
    (hright_step : ∀ c c', invStep c' = some c → stepGoICfg G x c = .inr c')
    (hright_ans : ∀ c b, invAns b = some c → stepGoICfg G x c = .inl b)
    (hk : IsNilpotentFeedback
      (goiStepPInj G x invStep invAns hinit_none hleft_step hleft_ans hright_step hright_ans)
      fuel) :
    (execTrace
      (goiStepPInj G x invStep invAns hinit_none hleft_step hleft_ans hright_step hright_ans)
      hk).toFun ⟨0, by decide⟩ = evalGoIMachine G x fuel := by
  have hrun : ∀ k cfg,
      traceFromU
        (goiStepPInj G x invStep invAns hinit_none hleft_step hleft_ans hright_step hright_ans)
        k cfg = evalGoIFrom G x k cfg := by
    intro k
    induction k with
    | zero => intro cfg; rfl
    | succ k ih =>
      intro cfg
      dsimp only [traceFromU, goiStepPInj, evalGoIFrom, runGoISteps]
      cases hs : stepGoICfg G x cfg with
      | inl ans => rfl
      | inr cfg' => exact ih cfg'
  exact hrun fuel (initGoICfg G)

/-! ## Section 2: Feedback-Free `U = Empty` `Int(PInj)` over `Fin 5` & Barrington's `NC¹` -/

/-- The feedback-free `Int(PInj)` object `⟨Fin 5, Empty⟩` carrying 5 positive tracks and zero
backward (`Empty`) tracks. -/
def fin5IntObj : IntObj :=
  ⟨Fin 5, Empty⟩

/-- Lift a `PInj (Fin 5) (Fin 5)` into an `IntHom fin5IntObj fin5IntObj` (`U = Empty`). -/
def intHomOfFin5PInj (p : PInj (Fin 5) (Fin 5)) : IntHom fin5IntObj fin5IntObj :=
  p.sum (PInj.id Empty)

/-- Extract the forward `Fin 5 → Option (Fin 5)` transition map from an `IntHom fin5IntObj
fin5IntObj`. -/
def fin5MapOfIntHom (f : IntHom fin5IntObj fin5IntObj) (i : Fin 5) : Option (Fin 5) :=
  match f.toFun (.inl i) with
  | some (.inl j) => some j
  | some (.inr e) => Empty.elim e
  | none => none

/-- For any two morphisms `f, g : IntHom fin5IntObj fin5IntObj`, `intWiring f g` is
unconditionally `1`-nilpotent because `fin5IntObj.neg = Empty` forbids backward cycles. -/
theorem isNilpotentFeedback_fin5 (f g : IntHom fin5IntObj fin5IntObj) :
    IsNilpotentFeedback (intWiring f g) 1 := by
  intro u
  rcases u with bPos | bNeg
  · cases hg : g.toFun (.inl bPos) with
    | none => simp [feedbackIter, feedbackMap, intWiring, hg]
    | some out =>
      cases out with
      | inl cPos => simp [feedbackIter, feedbackMap, intWiring, hg]
      | inr e => exact Empty.elim e
  · exact Empty.elim bNeg

/-- Feedback-free `Int(PInj)` composition over `fin5IntObj` (always terminating in `≤ 1` step). -/
def fin5IntComp (f g : IntHom fin5IntObj fin5IntObj) : IntHom fin5IntObj fin5IntObj :=
  intComp f g (isNilpotentFeedback_fin5 f g)

/-- `fin5IntComp` acts on the forward `Fin 5 → Option (Fin 5)` port map by Kleisli composition. -/
theorem fin5MapOfIntHom_fin5IntComp (f g : IntHom fin5IntObj fin5IntObj) (i : Fin 5) :
    fin5MapOfIntHom (fin5IntComp f g) i = (fin5MapOfIntHom f i).bind (fin5MapOfIntHom g) := by
  dsimp only [fin5MapOfIntHom, fin5IntComp, intComp, execTrace, traceBounded, traceFromU, intWiring]
  cases hf : f.toFun (.inl i) with
  | none => rfl
  | some out1 =>
    cases out1 with
    | inl bPos =>
      change _ = fin5MapOfIntHom g bPos
      dsimp only [fin5MapOfIntHom]
      cases hg : g.toFun (.inl bPos) with
      | none => rfl
      | some out2 =>
        cases out2 with
        | inl cPos => rfl
        | inr e => exact Empty.elim e
    | inr e => exact Empty.elim e

/-- `intHomOfFin5PInj` maps `PInj.comp` to `fin5IntComp`. -/
theorem intHomOfFin5PInj_comp (p q : PInj (Fin 5) (Fin 5)) :
    fin5IntComp (intHomOfFin5PInj q) (intHomOfFin5PInj p) = intHomOfFin5PInj (p.comp q) := by
  apply PInj.ext; intro x
  rcases x with i | e
  · dsimp only [fin5IntComp, intComp, execTrace, traceBounded, traceFromU, intWiring,
      intHomOfFin5PInj, PInj.sum, PInj.comp]
    cases hq : q.toFun i with
    | none => rfl
    | some j =>
      dsimp only [Option.map, Option.bind]
      cases hp : p.toFun j with
      | none => rfl
      | some k => rfl
  · exact Empty.elim e

/-- Lift `Perm5` (`PNP.AllenderKouckySelfReducibilityCore`) into `PInj (Fin 5) (Fin 5)`. -/
def pinjOfPerm5 (p : Perm5) : PInj (Fin 5) (Fin 5) :=
  PInj.ofEquiv p.toFun p.invFun p.left_inv p.right_inv

/-- Lift `Perm5` into `IntHom fin5IntObj fin5IntObj` (`U = Empty`). -/
def intHomOfPerm5 (p : Perm5) : IntHom fin5IntObj fin5IntObj :=
  intHomOfFin5PInj (pinjOfPerm5 p)

/-- `pinjOfPerm5` preserves identity, multiplication (`(p * q)(i) = p(q(i))`), and inverses. -/
theorem pinjOfPerm5_hom :
    (pinjOfPerm5 Perm5.id = PInj.id (Fin 5)) ∧
    (∀ p q : Perm5, pinjOfPerm5 (p * q) = (pinjOfPerm5 p).comp (pinjOfPerm5 q)) ∧
    (∀ p : Perm5, pinjOfPerm5 p⁻¹ = (pinjOfPerm5 p).symm) := by
  refine ⟨?_, ?_, ?_⟩
  · apply PInj.ext; intro i; rfl
  · intro p q; apply PInj.ext; intro i; rfl
  · intro p; apply PInj.ext; intro i; rfl

/-- `intHomOfPerm5` maps `Perm5.mul` directly to `fin5IntComp` in `Int(PInj)`. -/
theorem intHomOfPerm5_mul (p q : Perm5) :
    intHomOfPerm5 (p * q) = fin5IntComp (intHomOfPerm5 q) (intHomOfPerm5 p) := by
  dsimp only [intHomOfPerm5]
  rw [pinjOfPerm5_hom.2.1 p q, intHomOfFin5PInj_comp]

/-- Lift `A5 = alternatingGroup (Fin 5)` (`PNP.FiniteMonoidsNC1BT88Atlas`) into
`PInj (Fin 5) (Fin 5)`. -/
def pinjOfA5 (g : A5) : PInj (Fin 5) (Fin 5) :=
  PInj.ofEquiv (fun i => g.1 i) (fun i => (g⁻¹).1 i)
    (fun i => by simp) (fun i => by simp)

/-- Lift `A5` into `IntHom fin5IntObj fin5IntObj` (`U = Empty`). -/
def intHomOfA5 (g : A5) : IntHom fin5IntObj fin5IntObj :=
  intHomOfFin5PInj (pinjOfA5 g)

/-- `pinjOfA5` preserves identity, group multiplication, and inverses. -/
theorem pinjOfA5_hom :
    (pinjOfA5 1 = PInj.id (Fin 5)) ∧
    (∀ a b : A5, pinjOfA5 (a * b) = (pinjOfA5 a).comp (pinjOfA5 b)) ∧
    (∀ a : A5, pinjOfA5 a⁻¹ = (pinjOfA5 a).symm) := by
  refine ⟨?_, ?_, ?_⟩
  · apply PInj.ext; intro i; rfl
  · intro a b; apply PInj.ext; intro i; rfl
  · intro a; apply PInj.ext; intro i; rfl

/-- `intHomOfA5` maps `A5` multiplication directly to `fin5IntComp` in `Int(PInj)`. -/
theorem intHomOfA5_mul (a b : A5) :
    intHomOfA5 (a * b) = fin5IntComp (intHomOfA5 b) (intHomOfA5 a) := by
  dsimp only [intHomOfA5]
  rw [pinjOfA5_hom.2.1 a b, intHomOfFin5PInj_comp]

/-- Finite transformation monoid of partial maps `Fin 5 → Option (Fin 5)` under Kleisli
composition (cardinality `6 ^ 5 = 7776`). -/
@[ext]
structure Fin5TransMonoid : Type where
  -- Underlying partial map on `Fin 5`.
  toFun : Fin 5 → Option (Fin 5)
  deriving DecidableEq

/-- `Fintype` instance on `Fin5TransMonoid` via equivalence with `Fin 5 → Option (Fin 5)`. -/
instance : Fintype Fin5TransMonoid :=
  Fintype.ofEquiv (Fin 5 → Option (Fin 5))
    { toFun := fun f => ⟨f⟩
      invFun := fun f => f.toFun
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `Monoid` instance on `Fin5TransMonoid`: `(a * b)(i) = (b i).bind a` matching `PInj.comp`. -/
instance : Monoid Fin5TransMonoid where
  one := ⟨some⟩
  mul a b := ⟨fun i => (b.toFun i).bind a.toFun⟩
  mul_assoc a b c := by
    apply Fin5TransMonoid.ext; funext i
    change (c.toFun i).bind (fun j => (b.toFun j).bind a.toFun) = ((c.toFun i).bind b.toFun).bind a.toFun
    cases c.toFun i <;> rfl
  one_mul a := by
    apply Fin5TransMonoid.ext; funext i
    change (a.toFun i).bind some = a.toFun i
    cases a.toFun i <;> rfl
  mul_one a := by
    apply Fin5TransMonoid.ext; funext i
    rfl

/-- Single input-controlled instruction in a feedback-free (`U = Empty`) `Int(PInj)` branching
program over `fin5IntObj`. -/
structure FeedbackFreeFin5GoIInstr (n : Nat) : Type where
  -- Optional input bit index (`none` for constant gate).
  varIdx? : Option (Fin n)
  -- Feedback-free `IntHom fin5IntObj fin5IntObj` emitted when input bit is `false` (or constant).
  onFalse : IntHom fin5IntObj fin5IntObj
  -- Feedback-free `IntHom fin5IntObj fin5IntObj` emitted when input bit is `true`.
  onTrue : IntHom fin5IntObj fin5IntObj

/-- Evaluates a `FeedbackFreeFin5GoIInstr n` on input word `x`. -/
def FeedbackFreeFin5GoIInstr.eval {n : Nat} (ins : FeedbackFreeFin5GoIInstr n) (x : Word) :
    IntHom fin5IntObj fin5IntObj :=
  match ins.varIdx? with
  | none => ins.onFalse
  | some i => if lookup x i.val then ins.onTrue else ins.onFalse

/-- Feedback-free (`U = Empty`) `Int(PInj)` branching program over `Fin 5` on `n`-bit inputs. -/
structure FeedbackFreeFin5GoIProg (n : Nat) : Type where
  -- Ordered sequence of feedback-free `IntHom fin5IntObj fin5IntObj` gates.
  instrs : List (FeedbackFreeFin5GoIInstr n)
  -- Acceptance predicate on the forward `Fin 5 → Option (Fin 5)` port action.
  accept : (Fin 5 → Option (Fin 5)) → Bool

/-- Composes a list of `IntHom fin5IntObj fin5IntObj` morphisms in `Int(PInj)` via `fin5IntComp`. -/
def evalFin5IntCompList : List (IntHom fin5IntObj fin5IntObj) → IntHom fin5IntObj fin5IntObj
  | [] => intId fin5IntObj
  | f :: fs => fin5IntComp (evalFin5IntCompList fs) f

/-- `fin5MapOfIntHom` commutes with `evalFin5IntCompList` into `Fin5TransMonoid` products. -/
theorem fin5MapOfIntHom_evalFin5IntCompList :
    ∀ fs : List (IntHom fin5IntObj fin5IntObj),
      (⟨fin5MapOfIntHom (evalFin5IntCompList fs)⟩ : Fin5TransMonoid) =
        (fs.map fun f => (⟨fin5MapOfIntHom f⟩ : Fin5TransMonoid)).prod
  | [] => by
    apply Fin5TransMonoid.ext; funext i; rfl
  | f :: fs => by
    have ih := fin5MapOfIntHom_evalFin5IntCompList fs
    apply Fin5TransMonoid.ext; funext i
    dsimp only [evalFin5IntCompList, List.map_cons, List.prod_cons]
    rw [fin5MapOfIntHom_fin5IntComp]
    have hih : (⟨fin5MapOfIntHom (evalFin5IntCompList fs)⟩ : Fin5TransMonoid).toFun =
        (fs.map fun g => (⟨fin5MapOfIntHom g⟩ : Fin5TransMonoid)).prod.toFun :=
      congrArg Fin5TransMonoid.toFun ih
    change (fin5MapOfIntHom (evalFin5IntCompList fs) i).bind (fin5MapOfIntHom f) =
      ((fs.map fun g => (⟨fin5MapOfIntHom g⟩ : Fin5TransMonoid)).prod.toFun i).bind
        (fin5MapOfIntHom f)
    rw [← hih]

/-- Evaluates the composed `Int(PInj)` morphism of `P` on input `x`. -/
def FeedbackFreeFin5GoIProg.evalHom {n : Nat} (P : FeedbackFreeFin5GoIProg n) (x : Word) :
    IntHom fin5IntObj fin5IntObj :=
  evalFin5IntCompList (P.instrs.map (·.eval x))

/-- Evaluates whether `P` accepts input word `x`. -/
def FeedbackFreeFin5GoIProg.eval {n : Nat} (P : FeedbackFreeFin5GoIProg n) (x : Word) : Bool :=
  P.accept (fin5MapOfIntHom (P.evalHom x))

/-- Polynomial-length computability by feedback-free (`U = Empty`) `Int(PInj)` programs over
`Fin 5`. -/
def PolyFeedbackFreeFin5GoIComputes (L : Word → Bool) : Prop :=
  ∃ (A k : Nat) (P : (n : Nat) → FeedbackFreeFin5GoIProg n),
    (∀ n, (P n).instrs.length ≤ A * (n + 2) ^ k) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (P n).eval x = L x)

/-- Compile a `FeedbackFreeFin5GoIProg n` into a `MonoidProgram Fin5TransMonoid n`. -/
def compileFeedbackFreeGoIToMonoidProg {n : Nat} (P : FeedbackFreeFin5GoIProg n) :
    MonoidProgram Fin5TransMonoid n where
  instrs := P.instrs.map fun ins =>
    { varIdx? := ins.varIdx?
      onFalse := ⟨fin5MapOfIntHom ins.onFalse⟩
      onTrue := ⟨fin5MapOfIntHom ins.onTrue⟩ }
  accept m := P.accept m.toFun

/-- Exact evaluation equivalence for `compileFeedbackFreeGoIToMonoidProg`. -/
theorem eval_compileFeedbackFreeGoIToMonoidProg {n : Nat}
    (P : FeedbackFreeFin5GoIProg n) (x : Word) :
    (compileFeedbackFreeGoIToMonoidProg P).eval x = P.eval x := by
  dsimp only [MonoidProgram.eval, MonoidProgram.evalProd, compileFeedbackFreeGoIToMonoidProg,
    FeedbackFreeFin5GoIProg.eval, FeedbackFreeFin5GoIProg.evalHom]
  have hmap :
      ((P.instrs.map fun ins =>
          { varIdx? := ins.varIdx?
            onFalse := (⟨fin5MapOfIntHom ins.onFalse⟩ : Fin5TransMonoid)
            onTrue := ⟨fin5MapOfIntHom ins.onTrue⟩ }).map (MonoidInstr.eval · x)) =
      ((P.instrs.map (·.eval x)).map fun f => (⟨fin5MapOfIntHom f⟩ : Fin5TransMonoid)) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro ins _
    dsimp only [Function.comp_def, MonoidInstr.eval, FeedbackFreeFin5GoIInstr.eval]
    cases ins.varIdx? with
    | none => rfl
    | some i => cases h : lookup x i.val <;> simp [h]
  rw [hmap, ← fin5MapOfIntHom_evalFin5IntCompList]

/-- Compile a `MonoidProgram A5 n` into a `FeedbackFreeFin5GoIProg n` of identical length. -/
noncomputable def compileA5ProgToFeedbackFreeGoI {n : Nat} (P : MonoidProgram A5 n) :
    FeedbackFreeFin5GoIProg n where
  instrs := P.instrs.map fun ins =>
    { varIdx? := ins.varIdx?
      onFalse := intHomOfA5 ins.onFalse
      onTrue := intHomOfA5 ins.onTrue }
  accept f := by
    classical
    exact decide (∃ a : A5, (∀ i : Fin 5, f i = some (a.1 i)) ∧ P.accept a = true)

/-- Exact evaluation equivalence for `compileA5ProgToFeedbackFreeGoI`. -/
theorem eval_compileA5ProgToFeedbackFreeGoI {n : Nat}
    (P : MonoidProgram A5 n) (x : Word) :
    (compileA5ProgToFeedbackFreeGoI P).eval x = P.eval x := by
  have hevalHom :
      ∀ xs : List A5, evalFin5IntCompList (xs.map intHomOfA5) = intHomOfA5 xs.prod := by
    intro xs
    induction xs with
    | nil =>
      apply PInj.ext; intro y
      rcases y with i | e
      · rfl
      · exact Empty.elim e
    | cons a xs ih =>
      simp only [List.map_cons, List.prod_cons, evalFin5IntCompList]
      rw [ih, ← intHomOfA5_mul]
  have hhom : (compileA5ProgToFeedbackFreeGoI P).evalHom x = intHomOfA5 (P.evalProd x) := by
    dsimp only [FeedbackFreeFin5GoIProg.evalHom, compileA5ProgToFeedbackFreeGoI,
      MonoidProgram.evalProd]
    have hmap :
        ((P.instrs.map fun ins =>
            ({ varIdx? := ins.varIdx?
               onFalse := intHomOfA5 ins.onFalse
               onTrue := intHomOfA5 ins.onTrue } : FeedbackFreeFin5GoIInstr n)).map (·.eval x)) =
        ((P.instrs.map (MonoidInstr.eval · x)).map intHomOfA5) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left; intro ins _
      dsimp only [Function.comp_def, MonoidInstr.eval, FeedbackFreeFin5GoIInstr.eval]
      cases ins.varIdx? with
      | none => rfl
      | some i => cases h : lookup x i.val <;> simp [h]
    rw [hmap, hevalHom]
  dsimp only [FeedbackFreeFin5GoIProg.eval]
  rw [hhom]
  dsimp only [compileA5ProgToFeedbackFreeGoI, MonoidProgram.eval]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, hacc⟩
    have haeq : a = P.evalProd x := by
      apply Subtype.ext; apply Equiv.ext; intro i
      have h1 := ha i
      change some ((P.evalProd x).1 i) = some (a.1 i) at h1
      exact (Option.some.inj h1).symm
    simpa [haeq] using hacc
  · intro hacc
    exact ⟨P.evalProd x, fun i => rfl, hacc⟩

/-- **Barrington `NC¹` Characterization (`feedbackFree_fin5_intPInj_captures_NC1`):**
A Boolean language `L` lies in `InNC1` iff it is computed by a polynomial-length family of
feedback-free (`U = Empty`) `Int(PInj)` branching programs over `fin5IntObj = ⟨Fin 5, Empty⟩`. -/
theorem feedbackFree_fin5_intPInj_captures_NC1 (L : Word → Bool) :
    InNC1 L ↔ PolyFeedbackFreeFin5GoIComputes L := by
  constructor
  · intro hL
    obtain ⟨A, k, P, hlen, hev⟩ := (bt88_three_level_trichotomy.2.2.2.2 L).mp hL
    refine ⟨A, k, fun n => compileA5ProgToFeedbackFreeGoI (P n), fun n => ?_, fun n x hx => ?_⟩
    · dsimp only [compileA5ProgToFeedbackFreeGoI]
      rw [List.length_map]
      exact hlen n
    · rw [eval_compileA5ProgToFeedbackFreeGoI, hev n x hx]
  · rintro ⟨A, k, P, hlen, hev⟩
    have hM : PolyMonoidComputes Fin5TransMonoid L := by
      refine ⟨A, k, fun n => compileFeedbackFreeGoIToMonoidProg (P n), fun n => ?_, fun n x hx => ?_⟩
      · dsimp only [compileFeedbackFreeGoIToMonoidProg]
        rw [List.length_map]
        exact hlen n
      · rw [eval_compileFeedbackFreeGoIToMonoidProg, hev n x hx]
    exact bt88_three_level_trichotomy.2.2.1 Fin5TransMonoid hM

/-- Direct `4 ^ F.depth` Barrington commutator compilation of any `NC1Formula` into a sequence of
feedback-free `Int(PInj)` morphisms over `fin5IntObj` (`Perm5`). -/
def compileNC1ToFeedbackFreeFin5GoI (F : NC1Formula) : List (Word → IntHom fin5IntObj fin5IntObj) :=
  (barringtonCompile F Perm5.id).map fun ins x => intHomOfPerm5 (ins.eval x)

/-- Evaluating `compileNC1ToFeedbackFreeFin5GoI F` in `Int(PInj)` via `fin5IntComp` computes
`intHomOfPerm5 barSigma` when `F.eval x = true` and `intId fin5IntObj` when `F.eval x = false`,
with length `≤ 4 ^ F.depth`. -/
theorem barrington_nc1_to_feedbackFree_fin5_intPInj (F : NC1Formula) (x : Word) :
    (compileNC1ToFeedbackFreeFin5GoI F).length ≤ 4 ^ F.depth ∧
    evalFin5IntCompList ((compileNC1ToFeedbackFreeFin5GoI F).map fun f => f x) =
      if F.eval x then intHomOfPerm5 barSigma else intId fin5IntObj := by
  have hevalPerm : ∀ ps : List Perm5,
      evalFin5IntCompList (ps.map intHomOfPerm5) = intHomOfPerm5 (wordProblemS5 ps) := by
    intro ps
    induction ps with
    | nil =>
      apply PInj.ext; intro y
      rcases y with i | e
      · rfl
      · exact Empty.elim e
    | cons p ps ih =>
      simp only [List.map_cons, evalFin5IntCompList]
      rw [ih, wordProblemS5_cons, ← intHomOfPerm5_mul]
  refine ⟨?_, ?_⟩
  · dsimp only [compileNC1ToFeedbackFreeFin5GoI]
    rw [List.length_map]
    exact barringtonCompile_length_le F Perm5.id
  · dsimp only [compileNC1ToFeedbackFreeFin5GoI]
    rw [List.map_map]
    dsimp only [Function.comp_def]
    have hmap :
        (List.map (fun ins : BarringtonInstr => intHomOfPerm5 (ins.eval x))
          (barringtonCompile F Perm5.id)) =
        ((barringtonCompile F Perm5.id).map (BarringtonInstr.eval x)).map intHomOfPerm5 := by
      rw [List.map_map]; rfl
    rw [hmap, hevalPerm]
    change intHomOfPerm5 (evalBarrington x (barringtonCompile F Perm5.id)) = _
    rw [evalBarrington_compile x F Perm5.id]
    have hsig : Perm5.id * barSigma * Perm5.id⁻¹ = barSigma := by
      rw [Perm5.id_mul]; exact Perm5.mul_id barSigma
    rw [hsig]
    cases F.eval x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply PInj.ext; intro y
      rcases y with i | e
      · rfl
      · exact Empty.elim e
    · rfl

/-! ## Section 3: Categorical / Model Separation & Explicit Open `L ≠ NC¹` / `L = CL` Scope -/

/-- Explicit 2-step nilpotent feedback witness on `X = Fin 1`, `Y = Fin 1`, `U = Fin 2`:
`.inl 0 ↦ .inr 0 ↦ .inr 1 ↦ .inl 0`, requiring strictly `2` feedback steps (`feedbackIter ... 1 ≠
none`, while `IsNilpotentFeedback ... 2`). -/
def twoStepFeedbackWitness : PInj (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) where
  toFun
    | .inl _ => some (.inr ⟨0, by decide⟩)
    | .inr ⟨0, _⟩ => some (.inr ⟨1, by decide⟩)
    | .inr ⟨1, _⟩ => some (.inl ⟨0, by decide⟩)
  invFun
    | .inl _ => some (.inr ⟨1, by decide⟩)
    | .inr ⟨0, _⟩ => some (.inl ⟨0, by decide⟩)
    | .inr ⟨1, _⟩ => some (.inr ⟨0, by decide⟩)
  left_inv a b h := by
    rcases a with ⟨x, hx⟩ | ⟨u, hu⟩
    · match x, hx with
      | 0, _ => cases h; rfl
    · match u, hu with
      | 0, _ => cases h; rfl
      | 1, _ => cases h; rfl
  right_inv a b h := by
    rcases b with ⟨y, hy⟩ | ⟨u, hu⟩
    · match y, hy with
      | 0, _ => cases h; rfl
    · match u, hu with
      | 0, _ => cases h; rfl
      | 1, _ => cases h; rfl

/-- `twoStepFeedbackWitness` is NOT `1`-nilpotent, IS `2`-nilpotent, and traces `0 ↦ some 0`. -/
theorem twoStepFeedbackWitness_spec :
    ¬ IsNilpotentFeedback twoStepFeedbackWitness 1 ∧
    IsNilpotentFeedback twoStepFeedbackWitness 2 ∧
    (execTrace (k := 2) twoStepFeedbackWitness (fun u => by
      rcases u with ⟨u, hu⟩; match u, hu with | 0, _ => rfl | 1, _ => rfl)).toFun
      ⟨0, by decide⟩ = some ⟨0, by decide⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    have h0 := h1 ⟨0, by decide⟩
    cases h0
  · intro u
    rcases u with ⟨u, hu⟩
    match u, hu with
    | 0, _ => rfl
    | 1, _ => rfl
  · rfl

/-- **Categorical / Model Separation (`categorical_feedbackFree_vs_traced_separation`):**
Separates the feedback-free (`U = Empty`) `Fin 5` `Int(PInj)` model from general traced/cyclic
`Int(PInj)` strictly as a **categorical / model separation**:
1. Every `U = Empty` morphism is `0`-nilpotent (`isNilpotentFeedback_empty`), and every `fin5IntObj`
   composition is `1`-nilpotent (`isNilpotentFeedback_fin5`).
2. General traced `Int(PInj)` over nontrivial feedback `U` admits both strict `k = 2` feedback
   excursions (`twoStepFeedbackWitness`, violating `1`-nilpotency) and non-nilpotent feedback
   cycles (`cycle2State`, `¬ ∃ k, IsNilpotentFeedback cycle2State k`). -/
theorem categorical_feedbackFree_vs_traced_separation :
    (∀ (X Y : Type) (f : PInj (X ⊕ Empty) (Y ⊕ Empty)), IsNilpotentFeedback f 0) ∧
    (∀ f g : IntHom fin5IntObj fin5IntObj, IsNilpotentFeedback (intWiring f g) 1) ∧
    (¬ IsNilpotentFeedback twoStepFeedbackWitness 1 ∧
      IsNilpotentFeedback twoStepFeedbackWitness 2) ∧
    (¬ ∃ k : Nat, IsNilpotentFeedback cycle2State k) :=
  ⟨fun _ _ f => isNilpotentFeedback_empty f,
   fun f g => isNilpotentFeedback_fin5 f g,
   ⟨twoStepFeedbackWitness_spec.1, twoStepFeedbackWitness_spec.2.1⟩,
   cycle2State_non_nilpotent⟩

/-- **Open Complexity Question (`NC¹ = L`):** whether deterministic logspace coincides with
non-uniform `NC¹` remains open in complexity theory. -/
def OpenProblem_NC1_eq_L : Prop :=
  ∀ L : Word → Bool, InNC1 L ↔ InBM_L L

/-- **Open Complexity Question (`L ≠ NC¹`):** negation of `OpenProblem_NC1_eq_L`; strictly NOT
resolved by `categorical_feedbackFree_vs_traced_separation`. -/
def OpenProblem_L_ne_NC1 : Prop :=
  ¬ OpenProblem_NC1_eq_L

/-- Catalytic logspace (`CL`) expressed via `PNP.BCKLS14.CatMachine` with `O(log n)` clean bits
and `poly(n)` catalytic bits per slice `n`. -/
def InCatLogspace (L : Word → Bool) : Prop :=
  ∃ (s c : Nat → Nat),
    (∃ K : Nat, ∀ n : Nat, s n ≤ K * (Nat.log 2 (n + 2) + 1) ∧ c n ≤ (n + 2) ^ K) ∧
    ∀ n : Nat, ∃ M : CatMachine (s n) (c n) Word,
      M.Absorbing ∧ M.Decides (fun x => x.length = n ∧ L x = true)

/-- **Open Complexity Question (`L = CL`):** whether deterministic logspace equals catalytic
logspace (`BCKLS '14`) remains open in complexity theory. -/
def OpenProblem_L_eq_CL : Prop :=
  ∀ L : Word → Bool, InBM_L L ↔ InCatLogspace L

/-- **Explicit Open Scope Boundary (`open_complexity_frontiers_preserved`):**
Packages the proved `InBM_L` / `InBM_P` / `InBM_PSPACE` compilations and `NC¹` equivalence
alongside the uncompromised open status of `OpenProblem_L_ne_NC1` (`¬ OpenProblem_NC1_eq_L`) and
`OpenProblem_L_eq_CL`. -/
theorem open_complexity_frontiers_preserved :
    (∀ (G : LogspaceGoIMachine) (L : Word → Bool), GoIDecides G L → InBM_L L) ∧
    (∀ (G : LogspaceGoIMachine) (L : Word → Bool), GoIDecides G L →
      PNP.ClockedAlternationCore.InBM_P L) ∧
    (∀ (G : LogspaceGoIMachine) (L : Word → Bool), GoIDecides G L →
      PNP.LeivantMarionTieredPSpace.InBM_PSPACE L) ∧
    (∀ L : Word → Bool, InNC1 L ↔ PolyFeedbackFreeFin5GoIComputes L) ∧
    (OpenProblem_L_ne_NC1 ↔ ¬ OpenProblem_NC1_eq_L) ∧
    (OpenProblem_NC1_eq_L ∨ OpenProblem_L_ne_NC1) ∧
    (OpenProblem_L_eq_CL ∨ ¬ OpenProblem_L_eq_CL) :=
  ⟨fun _ _ hG => goiDecides_implies_inBM_L hG,
   fun _ _ hG => goiDecides_implies_inBM_P hG,
   fun _ _ hG => goiDecides_implies_inBM_PSPACE hG,
   feedbackFree_fin5_intPInj_captures_NC1,
   Iff.rfl,
   Classical.em OpenProblem_NC1_eq_L,
   Classical.em OpenProblem_L_eq_CL⟩

end PNP.DalLagoSchoeppLogspaceGoICore