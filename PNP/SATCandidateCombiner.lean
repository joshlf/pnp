import PNP.BinaryBlock
import PNP.BinaryFramedCall
import PNP.SATCertificate
import PNP.SATQuestions
import PNP.FiniteCover
import PNP.ComputableTableCompiler
import PNP.ArithmeticEvaluator
import PNP.ArithmeticEvaluationPersistence
import PNP.ArithmeticTapeWords
import PNP.ArithmeticRunLaws
import PNP.ArithmeticPowerLaws

/-!
# Uniform Primitive-Recursive Finite SAT Candidate Combiner and `Peano` Branch Certificates

Constructs a uniform `Primrec` finite SAT candidate combiner, proves its unconditional `Peano`
soundness and per-branch implications, and composes it with `FiniteCover` and `SATQuestions`:

Given any finite list `ws : List Nat` of candidate program-and-clock codes
`w_i = CodedClockedFamily.index e_i c_i k_i` (`= ⟪e_i, ⟪c_i, k_i⟫⟫`),
`combineCandidates ws` constructs a single explicit program-and-clock code
`wComb = CodedClockedFamily.index (combineCode ws) (combineCoeff ws) (combineExp ws)`
whose compiled `BinaryMachine.Program` (`combineProgram ws`):
1. Rejects malformed binary words (`decodeFormula xs = none` / `evalFormulaHFS x 0 = 0`)
   in polynomial time;
2. For each candidate `w_i = (e_i, c_i, k_i)` in `ws`, runs `n`-round Boolean
   self-reduction using fuel-bounded simulation of `decodeProgram e_i` for
   `c_i * (|encodeFormula (f_cur.restrict false)| + 1) ^ k_i` steps per round
   (where `SATCertificate.encodeFormula_restrict_length_lt` guarantees strict
   encoded bit-length decrease at every restriction step) and checks the resulting
   `0`-variable formula `f_final` before accepting (`true`);
3. Halts returning `false` if no candidate produces a verified `0`-variable true
   formula.

Soundness & Scope Note:
- For every member `w ∈ ws`, `Peano ⊢ satCert/[↑w] 🡒 satCert/[↑(combineCandidates ws)]`
  is proved unconditionally (`pa_combineCandidates_branch`).
- Composing with `FiniteCover.pa_finite_candidate_conclusion` (and object-level
  disjunction elimination) yields a named `Peano`-verified SAT certificate
  `Peano ⊢ satCert/[↑(combineCandidates ws)]` (and hence
  `StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading satCert`) from any single
  `Peano`-proved finite cover or candidate rectangle (`pa_cert_of_disj_cover`,
  `pa_cert_of_rectangle_cover`).
- Obtaining a `Peano`-proved finite cover/disjunction from arbitrary
  `Peano ⊢ satExists` is **not** claimed here; that extraction step remains the
  separate open `OrdinaryQ1` research question (`ordinaryQ1_of_finite_cover_extraction`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

namespace PNP.SATCandidateCombiner

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ComputableTableCompiler PNP.FiniteSearch PNP.SATCertificate PNP.SATQuestions
open PNP.FiniteCover PNP.ArithmeticCoding PNP.WordNormalization PNP.ArithmeticInput
open PNP.ArithmeticMachine PNP.ArithmeticExecution PNP.ArithmeticEvaluator
open PNP.ArithmeticEvaluationPersistence PNP.ArithmeticCorrespondence
open PNP.ArithmeticTapeWords PNP.ArithmeticRunLaws PNP.ArithmeticPowerLaws
open PNP.StandardRoot PNP.LJPropositional PNP.BoundedTranslation
open PNP.ExistentialClockErasure PNP.ReadingTranslation


local elab "oring" : tactic => do
  let t1 ← `(tactic| ring1); let t2 ← `(tactic| ring)
  Lean.Meta.withConfig ({ · with zetaDelta := false }) (Lean.Elab.Tactic.evalTactic t1) <|>
    Lean.Elab.Tactic.evalTactic t2

section FastDefElab
open Lean Meta Elab Tactic
private def applyPriv (nm : String) : TacticM Unit := do
  let env ← getEnv; let full := (← getCurrNamespace) ++ Name.mkSimple nm
  let c := if env.contains full then full else mkPrivateName env full
  replaceMainGoal (← withReducible <| (← getMainGoal).applyConst c)
private partial def runFastFun (p : String) (tbl : List (String × String)) : TacticM Unit := do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  let body := match ty.appArg! with | Expr.lam _ _ b _ => b | f => f
  if !body.hasLooseBVar 0 then applyPriv (p ++ "_const"); return
  if body.isApp && body.appFn!.isBVar then applyPriv (p ++ "_proj"); return
  if let some c := body.getAppFn.constName? then
    if let some lem := tbl.lookup c.getString! then
      applyPriv lem; let gs ← getGoals; let mut rem := []
      for sub in gs do setGoals [sub]; runFastFun p tbl; rem := rem ++ (← getGoals)
      setGoals rem; return
  applyPriv (p ++ "_proj") <|> applyPriv (p ++ "_const")
private partial def runFastPred (p fp : String) (ptbl ftbl : List (String × String)) : TacticM Unit := do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  let body := match ty.appArg! with | Expr.lam _ _ b _ => b | f => f
  if !body.hasLooseBVar 0 then applyPriv (p ++ "_const"); return
  match body with
  | Expr.forallE _ _ b _ =>
    if !b.hasLooseBVar 0 then
      applyPriv (p ++ "_imp"); let gs ← getGoals; let mut rem := []
      for sub in gs do
        setGoals [sub]; try evalTactic (← `(tactic| dsimp only [SigmaPiDelta.alt])) catch _ => pure ()
        runFastPred p fp ptbl ftbl; rem := rem ++ (← getGoals)
      setGoals rem
    else applyPriv (p ++ "_all"); evalTactic (← `(tactic| dsimp only)); runFastPred p fp ptbl ftbl
  | _ =>
    if let some c := body.getAppFn.constName? then
      let s := c.getString!
      if s == "Exists" then applyPriv (p ++ "_exs"); evalTactic (← `(tactic| dsimp only)); runFastPred p fp ptbl ftbl; return
      if s == "And" || s == "Or" || s == "Not" then
        applyPriv (if s == "And" then p ++ "_and" else if s == "Or" then p ++ "_or" else p ++ "_not")
        let gs ← getGoals; let mut rem := []
        for sub in gs do
          setGoals [sub]
          if s == "Not" then try evalTactic (← `(tactic| dsimp only [SigmaPiDelta.alt])) catch _ => pure ()
          runFastPred p fp ptbl ftbl; rem := rem ++ (← getGoals)
        setGoals rem; return
      if let some lem := ptbl.lookup s then
        applyPriv lem; let gs ← getGoals; let mut rem := []
        for sub in gs do setGoals [sub]; runFastFun fp ftbl; rem := rem ++ (← getGoals)
        setGoals rem; return
    throwError "fast_def unhandled head: {body.getAppFn}"
end FastDefElab

local elab "fast_hp" : tactic => do
  let ftbl := [("hAdd","sf_add"),("hMul","sf_mul"),("adjoin","sf_adj"),("pair","sf_pair"),("pi₁","sf_pi1"),
    ("pi₂","sf_pi2"),("len","sf_len"),("label","sf_lbl"),("leftTape","sf_ltp"),("head","sf_hd"),
    ("rightTape","sf_rtp"),("state","sf_state"),("vecApp","sf_vapp"),("vecRev","sf_vrev"),("tokIter","sf_titer"),
    ("rpnIter","sf_riter"),("tokFrom","sf_tok"),("tokNextState","sf_tnext"),("repeatCons","sf_rep"),
    ("concat","sf_conc"),("rpnStepV","sf_rpns"),("rpnFrom","sf_rpnf"),("rpnEval","sf_rpne"),
    ("liftAssign","sf_la"),("tokVec","sf_tvec"),("restNext","sf_rn"),("restFrom","sf_rf")]
  let ptbl := [("Eq","hp_eq"),("lt","hp_lt"),("le","hp_le"),("Ne","hp_ne"),("BinarySymbols","hp_bs")]
  try Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only)) catch _ => pure ()
  runFastPred "hp" "sf" ptbl ftbl

local elab "fast_pred" : tactic => do
  let ftbl := [("hAdd","df_add"),("hMul","df_mul"),("hSub","df_sub"),("adjoin","df_adj"),("pair","df_pair"),
    ("pi₁","df_pi1"),("pi₂","df_pi2"),("len","df_len"),("vecApp","df_vapp"),("revApp","df_rapp"),
    ("vecRev","df_vrev"),("blanksV","df_blks"),("state","df_state"),("run","df_run"),("runP","df_runP"),
    ("cfgV","df_cfgV"),("leftViewV","df_lvV"),("repeatCons","df_rep"),("label","df_lbl"),("leftTape","df_ltp"),
    ("head","df_hd"),("rightTape","df_rtp"),("sndIdx","df_snd"),("rightEnd","df_rend"),("tokFrom","df_tok"),
    ("rpnEval","df_rpn"),("restFrom","df_rest"),("chainRight","df_cr"),("fieldsLeft","df_fl"),
    ("anchorCfg","df_acfg"),("input","df_inp"),("evalFormulaHFS","df_evf"),("arityHFS","df_ar"),
    ("length","df_wlen"),("unaryCounter","df_uc")]
  let ptbl := [("Eq","dp_eq"),("le","dp_le"),("lt","dp_lt"),("Ne","dp_ne"),("BinarySymbols","dp_bs"),
    ("RevEnc","dp_rev"),("StkEnc","dp_stk"),("LSimEnc","dp_lsim"),("RSimEnc","dp_rsim"),("coe","dp_sat")]
  try Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only)) catch _ => pure ()
  runFastPred "dp" "df" ptbl ftbl

/-! ## Section 1: Compositional `BinaryBlock` Gadgets, Compiler, and `Primrec` -/

section Compiler

/-- Build a `Fin 3 → Nat` exit map from three concrete target rows `(e0, e1, e2)`. -/
def exits3 (e0 e1 e2 : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => e0
  | ⟨1, _⟩ => e1
  | ⟨_ + 2, _⟩ => e2

/-- Projection `exits3 e0 e1 e2 0 = e0`. -/
@[simp] theorem exits3_zero (e0 e1 e2 : Nat) : exits3 e0 e1 e2 0 = e0 := rfl
/-- Projection `exits3 e0 e1 e2 1 = e1`. -/
@[simp] theorem exits3_one (e0 e1 e2 : Nat) : exits3 e0 e1 e2 1 = e1 := rfl
/-- Projection `exits3 e0 e1 e2 2 = e2`. -/
@[simp] theorem exits3_two (e0 e1 e2 : Nat) : exits3 e0 e1 e2 2 = e2 := rfl
/-- Projection `exits3 e0 e1 e2 ⟨n + 2, h⟩ = e2`. -/
@[simp] theorem exits3_succ_succ (e0 e1 e2 n : Nat) (h : n + 2 < 3) :
    exits3 e0 e1 e2 ⟨n + 2, h⟩ = e2 := rfl

/-- Three-way sequential block composition routing the three exits of `B : Block 3` to `C₀, C₁, C₂`. -/
def seq3 {k : Nat} (B : Block 3) (C₀ C₁ C₂ : Block k) : Block k :=
  ⟨B.len + C₀.len + C₁.len + C₂.len, fun base exits =>
    let b0 := base + B.len
    let b1 := b0 + C₀.len
    let b2 := b1 + C₁.len
    B.rows base (exits3 (entry C₀ b0 exits) (entry C₁ b1 exits) (entry C₂ b2 exits)) ++
      C₀.rows b0 exits ++ C₁.rows b1 exits ++ C₂.rows b2 exits,
    fun _ _ => by simp [B.rows_length, C₀.rows_length, C₁.rows_length, C₂.rows_length, Nat.add_assoc]⟩

/-- Row length of `seq3 B C₀ C₁ C₂` equals the sum of the four component lengths. -/
@[simp] theorem seq3_len {k : Nat} (B : Block 3) (C₀ C₁ C₂ : Block k) :
    (seq3 B C₀ C₁ C₂).len = B.len + C₀.len + C₁.len + C₂.len := rfl

/-- Loop with 2 terminal exits (`0` and `1`) and back-edge on exit `2`. -/
def loop2 (body : Block 3) : Block 2 :=
  ⟨body.len, fun base exits => body.rows base (exits3 (exits 0) (exits 1) base),
    fun _ _ => body.rows_length _ _⟩

/-- Row length of `loop2 body` equals `body.len`. -/
@[simp] theorem loop2_len (body : Block 3) : (loop2 body).len = body.len := rfl

/-- Sequential composition of `n` copies of a single-exit `Block 1`. -/
def repSeq : Nat → Block 1 → Block 1
  | 0, _ => Block.nop
  | n + 1, B => B.seq (repSeq n B)

/-- Row length of `repSeq n B` equals `n * B.len`. -/
@[simp] theorem repSeq_len (n : Nat) (B : Block 1) : (repSeq n B).len = n * B.len := by
  induction n with
  | zero => simp [repSeq]
  | succ n ih => simp [repSeq, ih, Nat.succ_mul]; omega

/-- Jump to exit `i : Fin k` in 1 row without modifying the tape (`3/4/5` rewrite blank/false/true). -/
def gotoExit {k : Nat} (i : Fin k) : Block k :=
  Block.branch3 (i, 3) (i, 4) (i, 5)

/-- Row length of `gotoExit i` is `1`. -/
@[simp] theorem gotoExit_len {k : Nat} (i : Fin k) : (gotoExit i).len = 1 := rfl

/-- Scan right across non-blank `{1, 2}+` cells to the next blank `0`. -/
def scanRightZero : Block 1 :=
  Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2))

/-- Scan left across non-blank `{1, 2}+` cells to the previous blank `0`. -/
def scanLeftZero : Block 1 :=
  Block.loop (Block.branch3 (0, 3) (1, 1) (1, 1))

/-- Cross `d` non-blank `{1, 2}+` fields rightward: starts at `0` before the first,
ends at `0` after the `d`-th. -/
def crossRight (d : Nat) : Block 1 :=
  repSeq d ((Block.atom 2).seq scanRightZero)

/-- Cross `d` non-blank `{1, 2}+` fields leftward: starts at `0` after the `d`-th,
ends at `0` before the first. -/
def crossLeft (d : Nat) : Block 1 :=
  repSeq d ((Block.atom 1).seq scanLeftZero)

/-- Pop the front bit of a `{1, 2}*` field stored reversed to the left of the left-anchor `0`:
Exit `0` if empty, Exit `1` if `1` (`false`), Exit `2` if `2` (`true`). -/
def popLeftBit : Block 3 :=
  (Block.atom 1).seq (scanLeftZero.seq ((Block.atom 2).seq
    (seq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
      (gotoExit 0)
      ((Block.atom 2).seq (scanRightZero.retarget (fun _ => 1)))
      ((Block.atom 2).seq (scanRightZero.retarget (fun _ => 2))))))

/-- Push bit `b` (`false ↦ 1`, `true ↦ 2`) onto the front of the left-anchor `{1, 2}*` field. -/
def pushLeftBit (b : Bool) : Block 1 :=
  (Block.atom 1).seq (scanLeftZero.seq
    ((Block.atom (if b then 5 else 4)).seq scanRightZero))

/-- Erase the entire left-anchor `{1, 2}*` field into blanks. -/
def wipeLeft : Block 1 :=
  Block.loop (seq3 popLeftBit (gotoExit 0) (gotoExit 1) (gotoExit 1))

/-- Append bit `b` (`false ↦ 1`, `true ↦ 2`) to the back of the right-anchor `{1, 2}*` field. -/
def appendRightBit (b : Bool) : Block 1 :=
  (Block.atom 2).seq (scanRightZero.seq
    ((Block.atom (if b then 5 else 4)).seq scanLeftZero))

/-- Pop the back bit of the right-anchor `{1, 2}*` field:
Exit `0` if empty, Exit `1` if `1` (`false`), Exit `2` if `2` (`true`). -/
def popRightBit : Block 3 :=
  (Block.atom 2).seq ((Block.branch3 (0, 1) (1, 2) (1, 2)).seq2
    (gotoExit 0)
    (scanRightZero.seq ((Block.atom 1).seq
      (seq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
        (gotoExit 0)
        ((Block.atom 1).seq (scanLeftZero.retarget (fun _ => 1)))
        ((Block.atom 1).seq (scanLeftZero.retarget (fun _ => 2)))))))

/-- Erase the entire right-anchor `{1, 2}*` field into blanks. -/
def wipeRight : Block 1 :=
  Block.loop (seq3 popRightBit (gotoExit 0) (gotoExit 1) (gotoExit 1))

/-- Move the right-anchor `{1, 2}*` field across `d` intermediate `{1, 2}+` fields into the
empty left-anchor slot (preserving symbol order), starting and ending at the left anchor `0`. -/
def moveRightToLeft (d : Nat) : Block 1 :=
  (crossRight d).seq
    (Block.loop (seq3 popRightBit
      ((crossLeft d).retarget (fun _ => 0))
      ((crossLeft d).seq ((pushLeftBit false).seq ((crossRight d).retarget (fun _ => 1))))
      ((crossLeft d).seq ((pushLeftBit true).seq ((crossRight d).retarget (fun _ => 1))))))

/-- Move the left-anchor `{1, 2}*` field across `d` intermediate `{1, 2}+` fields into the
empty right-anchor slot (preserving symbol order). -/
def moveLeftToRight (d : Nat) : Block 1 :=
  Block.loop (seq3 popLeftBit
    (gotoExit 0)
    ((crossRight d).seq ((appendRightBit false).seq ((crossLeft d).retarget (fun _ => 1))))
    ((crossRight d).seq ((appendRightBit true).seq ((crossLeft d).retarget (fun _ => 1)))))

/-- Nondestructively copy a `{1, 2}+` field `[W]` immediately to the right of the left-anchor `0`
into the empty left-anchor slot, ending back at the `0` between `[rev(W)]` and `[W]`. -/
def copyNextToLeft : Block 1 :=
  ((crossRight 1).seq (Block.atom 1)).seq
    (Block.loop
      (seq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
        (gotoExit 0)
        ((Block.atom 1).seq (scanLeftZero.seq ((pushLeftBit false).seq ((Block.atom 2).seq
          (scanRightZero.seq ((Block.atom 4).seq ((Block.atom 1).retarget (fun _ => 1))))))))
        ((Block.atom 1).seq (scanLeftZero.seq ((pushLeftBit true).seq ((Block.atom 2).seq
          (scanRightZero.seq ((Block.atom 5).seq ((Block.atom 1).retarget (fun _ => 1))))))))))

/-- Decrement/mark one `2 → 1` in a unary `{1, 2}+` counter `repeatCons 1 m (repeatCons 2 (r + 1) 0)`
immediately to the right of `0`:
- If `r = 0` (only the sentinel `2` remains at the end before `0`), leaves the field unchanged,
  returns to `0` on the left, and takes Exit `0`.
- If `r ≥ 1` (at least two `2`s remain), rewrites the first `2` to `1`, returns to `0` on the left,
  and takes Exit `1`. -/
def markOneTwo : Block 2 :=
  (Block.atom 2).seq
    (loop2 (seq3 (Block.branch3 (0, 1) (2, 2) (1, 2))
      (scanLeftZero.retarget (fun _ => 0))
      ((Block.branch3 (0, 1) (1, 1) (1, 1)).seq2
        (scanLeftZero.retarget (fun _ => 0))
        ((Block.atom 4).seq (scanLeftZero.retarget (fun _ => 1))))
      (gotoExit 2)))

/-- Restore all `1`s back to `2`s in the `{1, 2}+` field immediately right of `0`, returning to `0`. -/
def restoreOnes : Block 1 :=
  (Block.atom 2).seq
    ((Block.loop (Block.branch3 (0, 1) (1, 5) (1, 2))).seq scanLeftZero)

/-! ### Formula Syntax / `0`-Assignment Evaluator (`evalZeroAssign : Block 3`) -/

/-- Cleanup from the `0` before `[U(n)]` during `evalZeroAssign`: restores `U(n)`, wipes `[rev2]`,
wipes `U(n)`, and returns to the left-anchor `0` before `[W_x]`. -/
def cleanAtU : Block 1 :=
  restoreOnes.seq ((crossRight 1).seq (wipeRight.seq
    ((crossLeft 1).seq (wipeRight.seq (crossLeft 1)))))

/-- Cleanup from the left-anchor `0` before `[W_x]` when `U(n)` is already non-empty (`≥ 1` cell)
and `[rev2]` may be empty or non-empty: wipes `[W]`, crosses `[W_x]`, and runs `cleanAtU`. -/
def abortTokWithU : Block 1 :=
  wipeLeft.seq ((crossRight 1).seq cleanAtU)

/-- Phase 0 (`unary n` prefix): sits at left-anchor `0` with `[W]` on left, `[W_x]` in middle,
and empty right anchor. Appends one sentinel `2` (`U(0)`), then pops `2`s appending `2`s to `U`
until popping `1` (`false`, Exit `1`) or empty (`Exit 0`, malformed). -/
def phase0Parse : Block 2 :=
  (crossRight 1).seq ((appendRightBit true).seq ((crossLeft 1).seq
    (loop2 (seq3 popLeftBit
      (abortTokWithU.retarget (fun _ => 0))
      (gotoExit 1)
      ((crossRight 1).seq ((appendRightBit true).seq ((crossLeft 1).retarget (fun _ => 2))))))))

/-- Emit 2-bit RPN token `(b1, b0)` at the right anchor across `[W_x]` and `[U(n)]`, returning to
left anchor before `[W_x]`. -/
def emitTok2 (b1 b0 : Bool) : Block 1 :=
  (crossRight 2).seq ((appendRightBit b1).seq ((appendRightBit b0).seq (crossLeft 2)))

/-- Phase 5 (`unary k` inside `.var k`): verifies `k < n` by marking `k + 1` twos in `U(n)`!
- Exit `0`: malformed (cleaned up back to left anchor with empty left & right anchors).
- Exit `1`: valid `.var k` (`k < n`), `U(n)` restored, `[1, 1]` (`pushFalse`) appended to `[rev2]`,
  head back at left anchor before `[W_x]`. -/
def phase5Var : Block 2 :=
  loop2 (seq3 popLeftBit
    ((crossRight 1).seq (cleanAtU.retarget (fun _ => 0)))
    ((crossRight 1).seq (markOneTwo.seq2
      (cleanAtU.seq (wipeLeft.retarget (fun _ => 0)))
      (restoreOnes.seq ((crossRight 1).seq ((appendRightBit false).seq
        ((appendRightBit false).seq ((crossLeft 2).retarget (fun _ => 1))))))))
    ((crossRight 1).seq (markOneTwo.seq2
      (cleanAtU.seq (wipeLeft.retarget (fun _ => 0)))
      ((crossLeft 1).retarget (fun _ => 2)))))

/-- Body tokenizer (`ph = 1` loop): consumes all body bits from left anchor `[W]`,
emitting 2-bit RPN tokens at `[rev2]` (at the right anchor after `[W_x]` and `[U(n)]`):
- `[false, false]` (`.falsum`)  ↦ `[1, 1]` (`pushFalse`)
- `[false, true]`  (`.neg`)     ↦ `[1, 2]` (`neg`)
- `[true, false]`  (`.conj`)    ↦ `[2, 1]` (`conj`)
- `[true, true, true] ++ unary k` (`.var k`, `k < n`) ↦ `[1, 1]` (`pushFalse`)
On Exit `1` (valid body), `[W]` is empty, `[U(n)]` and `[rev2]` remain intact to the right of `[W_x]`,
and the head sits at the left anchor before `[W_x]`.
On Exit `0` (malformed), `[W]`, `[U(n)]`, and `[rev2]` are all wiped and the head sits at the
left anchor before `[W_x]`. -/
def phase1Body : Block 2 :=
  loop2 (seq3 popLeftBit
    (gotoExit 1)
    (seq3 popLeftBit
      (abortTokWithU.retarget (fun _ => 0))
      ((emitTok2 false false).retarget (fun _ => 2))
      ((emitTok2 false true).retarget (fun _ => 2)))
    (seq3 popLeftBit
      (abortTokWithU.retarget (fun _ => 0))
      ((emitTok2 true false).retarget (fun _ => 2))
      (seq3 popLeftBit
        (abortTokWithU.retarget (fun _ => 0))
        (abortTokWithU.retarget (fun _ => 0))
        (phase5Var.seq2 (gotoExit 0) (gotoExit 2)))))

/-- RPN evaluator loop: sits at the `0` between `[U(n)]` and `[rev2]` (`[stk] 0 [W_x] 0 [U(n)] ● [rev2]`).
Pops 2 bits (`b0` then `b1`, since `popRightBit` pops the back bit first!) from `[rev2]`:
- `[b1, b0] = [false, false]` (`b0 = 0, b1 = 0`): push `false` onto `[stk]` at left anchor.
- `[b1, b0] = [false, true]`  (`b0 = 1, b1 = 0`): pop `b` from `[stk]`, push `!b`.
- `[b1, b0] = [true, false]`  (`b0 = 0, b1 = 1`): pop `b₁`, pop `b₂` from `[stk]`, push `b₁ && b₂`.
When `[rev2]` is empty (`popRightBit` Exit `0`), wipes `[U(n)]`, moves to left anchor, and checks
that `[stk]` has **exactly one** bit `b`, returning Exit `0` (malformed), Exit `1` (`false`),
or Exit `2` (`true`) with both left and right anchors completely clean! -/
def abortRpnAtRev : Block 1 :=
  wipeRight.seq ((crossLeft 1).seq (wipeRight.seq ((crossLeft 1).seq wipeLeft)))

/-- Cleanup block aborting RPN evaluation from the left anchor by wiping `[stk]`, `[U(n)]`, and `[rev2]`. -/
def abortRpnAtLeft : Block 1 :=
  wipeLeft.seq ((crossRight 2).seq abortRpnAtRev)

/-- Main RPN evaluation loop starting from the `0` between `[U(n)]` and `[rev2]`, returning Exit `0`/`1`/`2`. -/
def rpnEvalFromRev : Block 3 :=
  (loop2 (seq3 popRightBit
    (gotoExit 1)
    -- `b0 = false` (`1`): pop `b1` (`false` ↦ `.falsum`/`.var` pushFalse, `true` ↦ `.conj`)
    (seq3 popRightBit
      (abortRpnAtRev.retarget (fun _ => 0))
      -- `(b1, b0) = (false, false)`: push `false` onto `[stk]`
      ((crossLeft 2).seq ((pushLeftBit false).seq ((crossRight 2).retarget (fun _ => 2))))
      -- `(b1, b0) = (true, false)`: `.conj` — pop `b₁` and `b₂` from `[stk]`, push `b₁ && b₂`
      ((crossLeft 2).seq (seq3 popLeftBit
        (abortRpnAtLeft.retarget (fun _ => 0))
        -- `b₁ = false`: pop `b₂` (must exist), push `false`
        (seq3 popLeftBit
          (abortRpnAtLeft.retarget (fun _ => 0))
          ((pushLeftBit false).seq ((crossRight 2).retarget (fun _ => 2)))
          ((pushLeftBit false).seq ((crossRight 2).retarget (fun _ => 2))))
        -- `b₁ = true`: pop `b₂`, push `b₂`
        (seq3 popLeftBit
          (abortRpnAtLeft.retarget (fun _ => 0))
          ((pushLeftBit false).seq ((crossRight 2).retarget (fun _ => 2)))
          ((pushLeftBit true).seq ((crossRight 2).retarget (fun _ => 2)))))))
    -- `b0 = true` (`2`): pop `b1` (must be `false` for `.neg`)
    (seq3 popRightBit
      (abortRpnAtRev.retarget (fun _ => 0))
      -- `(b1, b0) = (false, true)`: `.neg` — pop `b` from `[stk]`, push `!b`
      ((crossLeft 2).seq (seq3 popLeftBit
        (abortRpnAtLeft.retarget (fun _ => 0))
        ((pushLeftBit true).seq ((crossRight 2).retarget (fun _ => 2)))
        ((pushLeftBit false).seq ((crossRight 2).retarget (fun _ => 2)))))
      (abortRpnAtRev.retarget (fun _ => 0))))).seq2
    (gotoExit 0)
    -- `[rev2]` is now empty! Wipe `U(n)`, return to left anchor, and inspect singleton `[stk]`:
    ((crossLeft 1).seq (wipeRight.seq ((crossLeft 1).seq
      (seq3 popLeftBit
        (gotoExit 0)
        (seq3 popLeftBit (gotoExit 1) (wipeLeft.retarget (fun _ => 0)) (wipeLeft.retarget (fun _ => 0)))
        (seq3 popLeftBit (gotoExit 2) (wipeLeft.retarget (fun _ => 0)) (wipeLeft.retarget (fun _ => 0)))))))

/-- Complete `0`-assignment formula evaluator (`[W] ● [W_x] 0` ↦ `● [W_x] 0`):
Exit `0` if `evalFormulaHFS w 0 = 0`, Exit `1` if `1`, Exit `2` if `2`. -/
def evalZeroAssign : Block 3 :=
  phase0Parse.seq2
    (gotoExit 0)
    (phase1Body.seq2
      (gotoExit 0)
      ((crossRight 2).seq rpnEvalFromRev))

/-! ### Streaming Formula Restriction (`restrictTransducer (d : Nat) (bit : Bool) : Block 1`) -/

/-- Consume a valid formula `[W]` (`arityHFS ≥ 1`, so `W` begins with `2`) from the left anchor
and append `encodeFormula (f.restrict bit)` to the right anchor across `d` intermediate `{1, 2}+`
fields (`d = 1` for `[W_x]`, `d = 2` for `[W_x] 0 [W_cur]`).
Because `[W]` is already known to be a valid formula of arity `≥ 1`:
1. Drops the leading `2` (`unary (m + 1) → unary m`), then copies the remaining `unary m` prefix
   up to and including its terminating `1` (`false`).
2. Streams body tokens:
   - `[1, b]` (`.falsum` / `.neg`) ↦ `[1, b]`
   - `[2, 1]` (`.conj`) ↦ `[2, 1]`
   - `[2, 2, 2, 1]` (`.var 0`) ↦ `[1, 1]` if `bit = false`, else `[1, 2, 1, 1]` (`.neg .falsum`)
   - `[2, 2, 2, 2, ...]` (`.var (j + 1)`) ↦ `[2, 2, 2, ...]` (drops one `2` from `unary (j + 1)`). -/
def emitRight (d : Nat) (b : Bool) : Block 1 :=
  (crossRight d).seq ((appendRightBit b).seq (crossLeft d))

/-- Emit the bit encoding of `.var 0` substituted by `bit` (`[1, 1]` for `false`, `[1, 2, 1, 1]` for `true`). -/
def emitVar0 (d : Nat) (bit : Bool) : Block 1 :=
  if bit then
    (emitRight d false).seq ((emitRight d true).seq
      ((emitRight d false).seq (emitRight d false)))
  else
    (emitRight d false).seq (emitRight d false)

/-- Stream a unary tail (`2* 1`) from the left anchor to the right anchor across `d` fields. -/
def copyUnaryTail (d : Nat) : Block 1 :=
  Block.loop (seq3 popLeftBit
    (gotoExit 0)
    ((emitRight d false).retarget (fun _ => 0))
    ((emitRight d true).retarget (fun _ => 1)))

/-- Streaming formula restriction block (`Block 1`) rewriting valid formula `[W]` (`arity ≥ 1`) to `f.restrict bit` across `d` fields. -/
def restrictTransducer (d : Nat) (bit : Bool) : Block 1 :=
  -- Pop leading `2` of `unary (m + 1)`, copy `unary m`, then stream body tokens:
  (seq3 popLeftBit (gotoExit 0) (gotoExit 0) (gotoExit 0)).seq
    ((copyUnaryTail d).seq
      (Block.loop (seq3 popLeftBit
        (gotoExit 0)
        -- First bit `false` (`1`): copy `1` and next bit `b`
        ((emitRight d false).seq (seq3 popLeftBit
          (gotoExit 0)
          ((emitRight d false).retarget (fun _ => 1))
          ((emitRight d true).retarget (fun _ => 1))))
        -- First bit `true` (`2`): inspect second bit
        (seq3 popLeftBit
          (gotoExit 0)
          -- `[true, false]` (`.conj`): emit `[true, false]`
          ((emitRight d true).seq ((emitRight d false).retarget (fun _ => 1)))
          -- `[true, true, ...]`: pop third `true`, then inspect first bit of `unary i`
          (seq3 popLeftBit
            (gotoExit 0)
            (gotoExit 0)
            (seq3 popLeftBit
              (gotoExit 0)
              -- `.var 0` (`[true, true, true, false]`): emit `falsum` or `neg falsum`
              ((emitVar0 d bit).retarget (fun _ => 1))
              -- `.var (j + 1)` (`[true, true, true, true, ...]`): emit `[true, true, true]` + `unary j`
              ((emitRight d true).seq ((emitRight d true).seq ((emitRight d true).seq
                ((copyUnaryTail d).retarget (fun _ => 1)))))))))))

/-! ### Fuel-Bounded Candidate Simulator (`simBounded e c k : Block 2`) -/

/-- Build `[U(lq + 1)] = repeatCons 2 (lq + 2) 0` and compute `H = c * power (lq + 1) k`
starting from `0 ● [W_cur] 0 [W_x] 0 [W_q] 0` (`lq = len W_q ≥ 1`), ending at
`0 [W_q] ● [W_cur] 0 [W_x] 0 [U(H)] 0`. -/
def mulAccStep : Block 1 :=
  Block.loop (seq3 popLeftBit
    ((moveRightToLeft 4).retarget (fun _ => 0))
    (gotoExit 0)
    ((Block.loop (markOneTwo.seq2
      (restoreOnes.retarget (fun _ => 0))
      ((emitRight 4 true).retarget (fun _ => 1)))).retarget (fun _ => 1)))

/-- Prepare the base unary counter `[U(lq + 1)]` and copy `[W_q]` to the left before exponentiation. -/
def buildFuelPre : Block 1 :=
  (moveRightToLeft 2).seq ((crossLeft 1).seq (copyNextToLeft.seq
    ((Block.loop (seq3 popLeftBit
      (gotoExit 0)
      ((emitRight 3 true).retarget (fun _ => 1))
      ((emitRight 3 true).retarget (fun _ => 1)))).seq
    ((emitRight 3 true).seq ((emitRight 3 true).seq
      ((moveRightToLeft 3).seq (crossLeft 1)))))))

/-- Move the computed unary fuel counter `[U(H)]` to the right anchor and clean scratch fields. -/
def buildFuelPost : Block 1 :=
  (moveLeftToRight 4).seq ((emitRight 4 true).seq
    ((crossRight 1).seq (wipeLeft.seq (crossRight 1))))

/-- Compute the unary fuel counter `H = c * (lq + 1)^k` on the tape for candidate clock `(c, k)`. -/
def buildFuelUnary (c k : Nat) : Block 1 :=
  buildFuelPre.seq ((repSeq c (pushLeftBit true)).seq
    ((repSeq k mulAccStep).seq buildFuelPost))

/-- Nondestructively encode a `{1, 2}+` tail `[W_tail]` right of `0` from back to front into
reversed 2-bit symbol pairs at the right anchor across `d` subsequent `{1, 2}+` fields
(`1 ↦ [false, true]`, `2 ↦ [true, false]`), leaving `[W_tail]` intact right of `0`. -/
def encodeRightToRSim (d : Nat) : Block 1 :=
  ((crossRight 1).seq (Block.atom 1)).seq
    (Block.loop
      (seq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
        (gotoExit 0)
        ((Block.atom 2).seq (scanRightZero.seq ((emitRight d false).seq ((emitRight d true).seq
          ((Block.atom 1).seq (scanLeftZero.seq ((Block.atom 4).seq ((Block.atom 1).retarget (fun _ => 1)))))))))
        ((Block.atom 2).seq (scanRightZero.seq ((emitRight d true).seq ((emitRight d false).seq
          ((Block.atom 1).seq (scanLeftZero.seq ((Block.atom 5).seq ((Block.atom 1).retarget (fun _ => 1)))))))))))

/-- Push unary state-symbol index `idx` (`false` followed by `idx` copies of `true`) onto the left anchor. -/
def pushUnaryIdx (idx : Nat) : Block 1 :=
  (pushLeftBit false).seq (repSeq idx (pushLeftBit true))

/-- Initialize simulator state `(q = 0, h = W_q[0], L_sim = [], R_sim = W_q[1..])` from
`0 [W_q] ● [W_cur] 0 [W_x] 0 [U(H)] 0`, ending at
`[unary idx0] ● [W_cur] 0 [W_x] 0 [U(H)] 0 [R_sim] 0`. -/
def initSimFromTail (idx0 : Nat) : Block 1 :=
  (seq3 popLeftBit
    (gotoExit 0)
    ((pushLeftBit false).seq ((crossLeft 1).seq ((encodeRightToRSim 3).seq
      ((crossRight 1).seq (wipeLeft.seq (gotoExit 0))))))
    ((pushLeftBit true).seq ((crossLeft 1).seq ((encodeRightToRSim 3).seq
      ((crossRight 1).seq (wipeLeft.seq (gotoExit 0))))))).seq (pushUnaryIdx idx0)

/-- Initialize the simulated Turing tape from `[W_q]` at the left anchor (`q = 0`, head = `W_q[0]`). -/
def initSimTape : Block 1 :=
  seq3 popLeftBit
    (gotoExit 0)
    (initSimFromTail 1)
    (initSimFromTail 2)

/-- Decode `idx % 3` into `BinaryMachine.Symbol` (`0 ↦ none`, `1 ↦ some false`, `2 ↦ some true`). -/
def symOfMod3 : Nat → Symbol
  | 0 => none
  | 1 => some false
  | _ => some true

/-- Push the 2-bit encoding of simulated tape symbol `s` onto the left anchor stack. -/
def pushLeftSym : Symbol → Block 1
  | none => (pushLeftBit false).seq (pushLeftBit false)
  | some false => (pushLeftBit true).seq (pushLeftBit false)
  | some true => (pushLeftBit false).seq (pushLeftBit true)

/-- Push the 2-bit encoding of simulated tape symbol `s` onto the right anchor stack across 3 fields. -/
def pushRightSym : Symbol → Block 1
  | none => (emitRight 3 false).seq (emitRight 3 false)
  | some false => (emitRight 3 false).seq (emitRight 3 true)
  | some true => (emitRight 3 true).seq (emitRight 3 false)

/-- Pop a 2-bit encoded simulated tape symbol from the left anchor stack (`0` = blank, `1` = `false`, `2` = `true`). -/
def popLeftSym : Block 3 :=
  seq3 popLeftBit
    (gotoExit 0)
    (seq3 popLeftBit (gotoExit 0) (gotoExit 0) (gotoExit 1))
    (seq3 popLeftBit (gotoExit 0) (gotoExit 2) (gotoExit 2))

/-- Pop a 2-bit encoded simulated tape symbol from the right anchor stack across 3 fields. -/
def popRightSym : Block 3 :=
  (crossRight 3).seq (seq3 popRightBit
    ((crossLeft 3).retarget (fun _ => 0))
    (seq3 popRightBit
      ((crossLeft 3).retarget (fun _ => 0))
      ((crossLeft 3).retarget (fun _ => 0))
      ((crossLeft 3).retarget (fun _ => 2)))
    (seq3 popRightBit
      ((crossLeft 3).retarget (fun _ => 0))
      ((crossLeft 3).retarget (fun _ => 1))
      ((crossLeft 3).retarget (fun _ => 1))))

/-- Clean up `[L_sim] ● [W_cur] 0 [W_x] 0 [U(H)] 0 [R_sim] 0` to `0 ● [W_cur] 0 [W_x] 0`
and jump to exit `ex : Fin 3` (`0` = not true, `1` = halted `some true`). -/
def cleanSimExit (ex : Fin 3) : Block 3 :=
  (wipeLeft.seq ((crossRight 3).seq (wipeRight.seq
    ((crossLeft 1).seq (wipeRight.seq (crossLeft 2)))))).retarget (fun _ => ex)

/-- Execute one active opcode `op ∈ {1..5}` from `(h, q')` after fuel was decremented,
ending at `[unary (3 * q' + encode h') ++ L_sim'] ● [W_cur] 0 [W_x] 0 [U'] 0 [R_sim'] 0`
and jumping to Exit `2` (back-edge of `simStepLoop`). -/
def simExecActive (h : Symbol) (q' op : Nat) : Block 3 :=
  if op = 1 then
    (pushRightSym h).seq (seq3 popLeftSym
      ((pushUnaryIdx (3 * q' + 0)).retarget (fun _ => 2))
      ((pushUnaryIdx (3 * q' + 1)).retarget (fun _ => 2))
      ((pushUnaryIdx (3 * q' + 2)).retarget (fun _ => 2)))
  else if op = 2 then
    (pushLeftSym h).seq (seq3 popRightSym
      ((pushUnaryIdx (3 * q' + 0)).retarget (fun _ => 2))
      ((pushUnaryIdx (3 * q' + 1)).retarget (fun _ => 2))
      ((pushUnaryIdx (3 * q' + 2)).retarget (fun _ => 2)))
  else if op = 3 then
    (pushUnaryIdx (3 * q' + 0)).retarget (fun _ => 2)
  else if op = 4 then
    (pushUnaryIdx (3 * q' + 1)).retarget (fun _ => 2)
  else
    (pushUnaryIdx (3 * q' + 2)).retarget (fun _ => 2)

/-- Handle decoded `(q, h)` (`idx = 3 * q + encode h`) in `p = decodeProgram e`:
checks `lookup p q h` BEFORE decrementing fuel so zero-fuel halts match `evaluate`! -/
def simHandleIdx (p : BinaryMachine.Program) (idx : Nat) : Block 3 :=
  let q := idx / 3
  let h := symOfMod3 (idx % 3)
  match BinaryMachine.lookup p q h with
  | none => cleanSimExit 0
  | some (q', op) =>
      if op = 0 then
        if h == some true then cleanSimExit 1 else cleanSimExit 0
      else if decide (1 ≤ op ∧ op ≤ 5 ∧ q' < p.length) then
        ((crossRight 2).seq markOneTwo).seq2
          ((crossLeft 2).seq (cleanSimExit 0))
          ((crossLeft 2).seq (simExecActive h q' op))
      else
        cleanSimExit 0

/-- Unary-countdown dispatch table routing decoded `(q, h)` index `idx` to `simHandleIdx p idx`. -/
def simDispatchList (p : BinaryMachine.Program) : List Nat → Block 3
  | [] => cleanSimExit 0
  | idx :: rest => seq3 popLeftBit (cleanSimExit 0) (simHandleIdx p idx) (simDispatchList p rest)

/-- Run fuel-bounded simulation of `decodeProgram e` with clock `(c, k)` on `[W_q]` starting from
`0 ● [W_cur] 0 [W_x] 0 [W_q] 0`, ending at `0 ● [W_cur] 0 [W_x] 0` with:
- Exit `1` iff `evaluate (e : V) q_hfs (c * power (|W_q| + 1) k) = 2`,
- Exit `0` otherwise. -/
def simBounded (e c k : Nat) : Block 2 :=
  (buildFuelUnary c k).seq (initSimTape.seq
    (loop2 (simDispatchList (BinaryMachine.decodeProgram e)
      (List.range (3 * (BinaryMachine.decodeProgram e).length)))))

/-! ### Self-Reduction Candidate Block & Top-Level List Combiner -/

/-- Run `n`-round Boolean self-reduction on `0 ● [W_x] 0` using candidate `w = ⟪e, ⟪c, k⟫⟫`
and check the resulting `0`-variable formula:
- Exit `0`: verified satisfying assignment found (`evalFormulaHFS w_final 0 = 2`),
- Exit `1`: candidate failed to produce a satisfying assignment (advance to next candidate).
(Putting the recursive tail on Exit `1` places `tryCandidatesList` in the final slot of `seq2`!) -/
def tryCandArityZero : Block 3 :=
  (pushLeftBit false).seq (seq3 evalZeroAssign (gotoExit 1) (gotoExit 1) (gotoExit 0))

/-- Copy current formula `[W_cur]` and compute its `false`-restriction query `[W_q]` at the right anchor. -/
def tryCandPrepQuery : Block 1 :=
  (pushLeftBit true).seq ((crossLeft 1).seq (copyNextToLeft.seq (restrictTransducer 2 false)))

/-- Apply `restrictTransducer 1 bit` to `[W_cur]`, move the restricted formula back to the left, and loop. -/
def tryCandStep (bit : Bool) : Block 3 :=
  (crossRight 1).seq ((restrictTransducer 1 bit).seq ((moveRightToLeft 1).retarget (fun _ => 2)))

/-- Single-candidate `Block 2` running self-reduction with candidate `w` (`Exit 0` = verified SAT, `Exit 1` = failed). -/
def tryCandidateBlock (w : Nat) : Block 2 :=
  copyNextToLeft.seq
    (loop2 (seq3 popLeftBit
      (gotoExit 1)
      tryCandArityZero
      (tryCandPrepQuery.seq ((simBounded w.unpair.1 w.unpair.2.unpair.1 w.unpair.2.unpair.2).seq2
        (tryCandStep true)
        (tryCandStep false)))))

/-- Sequential `Block 0` trying each candidate in `ws` until one verifies SAT (`haltBool true`), else halting `false`. -/
def tryCandidatesList : List Nat → Block 0
  | [] => Block.haltBool false
  | w :: ws => (tryCandidateBlock w).seq2 (Block.haltBool true) (tryCandidatesList ws)

/-- Top-level combined `Block 0`:
1. Rejects empty input (`L = 0`) in 2 steps (`haltBool false`).
2. Checks syntax of `W_x` via `evalZeroAssign`; rejects malformed inputs (`haltBool false`).
3. Runs `tryCandidatesList ws`. -/
def combineBlock (ws : List Nat) : Block 0 :=
  (Block.branch3 (0, 3) (1, 1) (1, 1)).seq2
    (Block.haltBool false)
    ((copyNextToLeft.seq (seq3 evalZeroAssign (gotoExit 0) (gotoExit 1) (gotoExit 1))).seq2
      (Block.haltBool false)
      (tryCandidatesList ws))

/-- Compiled `BinaryMachine.Program` for `combineBlock ws`. -/
def combineProgram (ws : List Nat) : BinaryMachine.Program :=
  (combineBlock ws).toProgram

/-- Numerical program Gödel code of `combineProgram ws`. -/
def combineCode (ws : List Nat) : Nat :=
  encodeProgramNat (combineProgram ws)

/-- Polynomial clock exponent `2 * k + 3` allocated to candidate `w = (e, c, k)`. -/
def candExp (w : Nat) : Nat :=
  2 * w.unpair.2.unpair.2 + 3

/-- Combined clock exponent `max_{w ∈ ws} candExp w` (at least `3`). -/
def combineExp (ws : List Nat) : Nat :=
  ws.foldr (fun w acc => max (candExp w) acc) 3

/-- Polynomial clock coefficient allocated to candidate `w = (e, c, k)`. -/
def candCoeff (w : Nat) : Nat :=
  let e := w.unpair.1
  let c := w.unpair.2.unpair.1
  let k := w.unpair.2.unpair.2
  let P := (BinaryMachine.decodeProgram e).length
  65536 * (k + P + 1) * (P + c + 2) ^ 3

/-- Combined clock coefficient `65536 + ∑_{w ∈ ws} candCoeff w`. -/
def combineCoeff (ws : List Nat) : Nat :=
  65536 + (ws.map candCoeff).sum

/-- Total computable (`Primrec`) finite SAT candidate combiner, packed identically to
`SATCertificate.satCert` (`CodedClockedFamily.index e c k = ⟪e, ⟪c, k⟫⟫`). -/
def combineCandidates (ws : List Nat) : Nat :=
  PNP.CodedClockedFamily.index (combineCode ws) (combineCoeff ws) (combineExp ws)

/-! ### Primitive Recursiveness (`Primrec`) of `combineProgram` and `combineCandidates` -/

/-- Flat 3-tuple `(e0, (e1, e2))` representing up to 3 block exits for `Primrec` proofs. -/
abbrev ExTuple := Nat × (Nat × Nat)

/-- Decode an `ExTuple` back into a `Fin k → Nat` exit function. -/
def tupleToExits : (k : Nat) → ExTuple → (Fin k → Nat)
  | _, (e0, _), ⟨0, _⟩ => e0
  | _, (_, (e1, _)), ⟨1, _⟩ => e1
  | _, (_, (_, e2)), ⟨_ + 2, _⟩ => e2

/-- Encode a `Fin k → Nat` exit function into an `ExTuple`. -/
def exitsToTuple {k : Nat} (ex : Fin k → Nat) : ExTuple :=
  (if h0 : 0 < k then ex ⟨0, h0⟩ else 0,
   (if h1 : 1 < k then ex ⟨1, h1⟩ else 0,
    if h2 : 2 < k then ex ⟨2, h2⟩ else 0))

private theorem tupleToExits_exitsToTuple {k : Nat} (hk : k ≤ 3) (ex : Fin k → Nat) :
    tupleToExits k (exitsToTuple ex) = ex := by
  funext ⟨i, hi⟩
  match i with
  | 0 => simp [tupleToExits, exitsToTuple, hi]
  | 1 => simp [tupleToExits, exitsToTuple, hi]
  | 2 => simp [tupleToExits, exitsToTuple, hi]
  | _ + 3 => omega

private theorem getExit_primrec {k : Nat} (i : Fin k) :
    Primrec (fun ex : ExTuple => tupleToExits k ex i) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · exact Primrec.fst
  · exact Primrec.fst.comp Primrec.snd
  · exact Primrec.snd.comp Primrec.snd
  · exact Primrec.snd.comp Primrec.snd

/-- Predicate asserting a parametric `Block k` family has primitive-recursive `len` and `rows`. -/
def PrimBlock {α : Type*} [Primcodable α] {k : Nat} (B : α → Block k) : Prop :=
  Primrec (fun a => (B a).len) ∧
  Primrec (fun p : α × (Nat × ExTuple) => (B p.1).rows p.2.1 (tupleToExits k p.2.2))

private theorem entry_primrec {α : Type*} [Primcodable α] {k : Nat} {B : α → Block k}
    (hB : PrimBlock B) :
    Primrec (fun p : α × (Nat × ExTuple) => entry (B p.1) p.2.1 (tupleToExits k p.2.2)) := by
  have hlen : Primrec (fun p : α × (Nat × ExTuple) => (B p.1).len) := hB.1.comp Primrec.fst
  have hbase : Primrec (fun p : α × (Nat × ExTuple) => p.2.1) := Primrec.fst.comp Primrec.snd
  by_cases hk : 0 < k
  · have hex0 : Primrec (fun p : α × (Nat × ExTuple) => tupleToExits k p.2.2 ⟨0, hk⟩) :=
      (getExit_primrec ⟨0, hk⟩).comp (Primrec.snd.comp Primrec.snd)
    refine (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) hex0 hbase).of_eq fun p => ?_
    simp [entry, hk]
  · refine hbase.of_eq fun p => ?_
    simp [entry, hk]

private theorem pb_const_of_unit {α : Type*} [Primcodable α] {k : Nat} {B : Block k}
    (h : PrimBlock (fun _ : Unit => B)) : PrimBlock (fun _ : α => B) :=
  ⟨h.1.comp (Primrec.const ()),
   h.2.comp ((Primrec.const ()).pair Primrec.snd)⟩

private theorem pb_of_eq {α : Type*} [Primcodable α] {k : Nat} {B₁ B₂ : α → Block k}
    (h : PrimBlock B₁) (heq : ∀ a, B₁ a = B₂ a) : PrimBlock B₂ :=
  ⟨h.1.of_eq (fun a => congrArg Block.len (heq a)),
   h.2.of_eq (fun p => congrFun (congrFun (congrArg Block.rows (heq p.1)) p.2.1) _)⟩

private theorem pb_nop {α : Type*} [Primcodable α] : PrimBlock (fun _ : α => Block.nop) :=
  ⟨Primrec.const 0, Primrec.const []⟩

private theorem pb_atom {α : Type*} [Primcodable α] (op : Nat) :
    PrimBlock (fun _ : α => Block.atom op) :=
  ⟨Primrec.const 1,
   Primrec.list_cons.comp
     (constRow_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const op))
     (Primrec.const [])⟩

private theorem pb_br3 {α : Type*} [Primcodable α] {k : Nat} (b0 b1 b2 : Fin k × Nat) :
    PrimBlock (fun _ : α => Block.branch3 b0 b1 b2) := by
  have ex := Primrec.snd.comp (Primrec.snd (α := α) (β := Nat × ExTuple))
  have mkI (bi : Fin k × Nat) : Primrec (fun p : α × (Nat × ExTuple) =>
      (tupleToExits k p.2.2 bi.1, bi.2)) :=
    ((getExit_primrec bi.1).comp ex).pair (Primrec.const bi.2)
  exact ⟨Primrec.const 1,
    Primrec.list_cons.comp (branchRow_primrec.comp ((mkI b0).pair ((mkI b1).pair (mkI b2))))
      (Primrec.const [])⟩

private theorem pb_halt {α : Type*} [Primcodable α] (b : Bool) :
    PrimBlock (fun _ : α => Block.haltBool b) := by
  have hb : Primrec (fun p : α × (Nat × ExTuple) => p.2.1) := Primrec.fst.comp Primrec.snd
  exact ⟨Primrec.const 2,
    Primrec.list_cons.comp
      (constRow_primrec.comp (Primrec.succ.comp hb) (Primrec.const (if b then 5 else 4)))
      (Primrec.list_cons.comp (constRow_primrec.comp hb (Primrec.const 0)) (Primrec.const []))⟩

private theorem pb_ret {α : Type*} [Primcodable α] {m k : Nat} (hm : m ≤ 3)
    {B : α → Block m} (f : Fin m → Fin k) (hB : PrimBlock B) :
    PrimBlock (fun a => (B a).retarget f) := by
  have ex := Primrec.snd.comp (Primrec.snd (α := α) (β := Nat × ExTuple))
  have e0 : Primrec (fun p : α × (Nat × ExTuple) =>
      if h : 0 < m then tupleToExits k p.2.2 (f ⟨0, h⟩) else 0) := by
    by_cases h : 0 < m
    · simpa [h] using (getExit_primrec (f ⟨0, h⟩)).comp ex
    · simpa [h] using Primrec.const 0
  have e1 : Primrec (fun p : α × (Nat × ExTuple) =>
      if h : 1 < m then tupleToExits k p.2.2 (f ⟨1, h⟩) else 0) := by
    by_cases h : 1 < m
    · simpa [h] using (getExit_primrec (f ⟨1, h⟩)).comp ex
    · simpa [h] using Primrec.const 0
  have e2 : Primrec (fun p : α × (Nat × ExTuple) =>
      if h : 2 < m then tupleToExits k p.2.2 (f ⟨2, h⟩) else 0) := by
    by_cases h : 2 < m
    · simpa [h] using (getExit_primrec (f ⟨2, h⟩)).comp ex
    · simpa [h] using Primrec.const 0
  refine ⟨hB.1, (hB.2.comp (Primrec.fst.pair
      ((Primrec.fst.comp Primrec.snd).pair (e0.pair (e1.pair e2))))).of_eq fun p => ?_⟩
  simp only [Block.retarget]
  congr 1
  exact tupleToExits_exitsToTuple hm (fun i => tupleToExits k p.2.2 (f i))

private theorem pb_goto {α : Type*} [Primcodable α] {k : Nat} (i : Fin k) :
    PrimBlock (fun _ : α => gotoExit i) :=
  pb_br3 (i, 3) (i, 4) (i, 5)

private theorem pb_seq {α : Type*} [Primcodable α] {k : Nat} {B₁ : α → Block 1} {B₂ : α → Block k}
    (h₁ : PrimBlock B₁) (h₂ : PrimBlock B₂) :
    PrimBlock (fun a => (B₁ a).seq (B₂ a)) := by
  let Dom := α × (Nat × ExTuple)
  have fa : Primrec (fun p : Dom => p.1) := Primrec.fst
  have hb : Primrec (fun p : Dom => p.2.1) := Primrec.fst.comp Primrec.snd
  have ex : Primrec (fun p : Dom => p.2.2) := Primrec.snd.comp Primrec.snd
  have b1 := Primrec.nat_add.comp hb (h₁.1.comp fa)
  have ent2 := (entry_primrec h₂).comp (fa.pair (b1.pair ex))
  have r1 := h₁.2.comp (fa.pair (hb.pair (ent2.pair ((Primrec.const 0).pair (Primrec.const 0)))))
  have r2 := h₂.2.comp (fa.pair (b1.pair ex))
  refine ⟨Primrec.nat_add.comp h₁.1 h₂.1, (Primrec.list_append.comp r1 r2).of_eq fun p => ?_⟩
  simp only [Block.seq]
  have hex : tupleToExits 1 (entry (B₂ p.1) (p.2.1 + (B₁ p.1).len) (tupleToExits k p.2.2), (0, 0)) =
      exits1 (entry (B₂ p.1) (p.2.1 + (B₁ p.1).len) (tupleToExits k p.2.2)) := by
    funext ⟨i, hi⟩; match i with | 0 => rfl | _ + 1 => omega
  rw [hex]

private theorem pb_seq2 {α : Type*} [Primcodable α] {k : Nat}
    {B : α → Block 2} {C₀ C₁ : α → Block k}
    (hB : PrimBlock B) (h0 : PrimBlock C₀) (h1 : PrimBlock C₁) :
    PrimBlock (fun a => (B a).seq2 (C₀ a) (C₁ a)) := by
  let Dom := α × (Nat × ExTuple)
  have fa : Primrec (fun p : Dom => p.1) := Primrec.fst
  have hb : Primrec (fun p : Dom => p.2.1) := Primrec.fst.comp Primrec.snd
  have ex : Primrec (fun p : Dom => p.2.2) := Primrec.snd.comp Primrec.snd
  have b0 := Primrec.nat_add.comp hb (hB.1.comp fa)
  have b1 := Primrec.nat_add.comp b0 (h0.1.comp fa)
  have ent0 := (entry_primrec h0).comp (fa.pair (b0.pair ex))
  have ent1 := (entry_primrec h1).comp (fa.pair (b1.pair ex))
  have rB := hB.2.comp (fa.pair (hb.pair (ent0.pair (ent1.pair (Primrec.const 0)))))
  have r0 := h0.2.comp (fa.pair (b0.pair ex))
  have r1 := h1.2.comp (fa.pair (b1.pair ex))
  refine ⟨Primrec.nat_add.comp (Primrec.nat_add.comp hB.1 h0.1) h1.1,
    (Primrec.list_append.comp (Primrec.list_append.comp rB r0) r1).of_eq fun p => ?_⟩
  simp only [Block.seq2]
  have hex : tupleToExits 2 (entry (C₀ p.1) (p.2.1 + (B p.1).len) (tupleToExits k p.2.2),
      (entry (C₁ p.1) (p.2.1 + (B p.1).len + (C₀ p.1).len) (tupleToExits k p.2.2), 0)) =
      exits2 (entry (C₀ p.1) (p.2.1 + (B p.1).len) (tupleToExits k p.2.2))
        (entry (C₁ p.1) (p.2.1 + (B p.1).len + (C₀ p.1).len) (tupleToExits k p.2.2)) := by
    funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | _ + 2 => omega
  rw [hex]

private theorem pb_seq3 {α : Type*} [Primcodable α] {k : Nat}
    {B : α → Block 3} {C₀ C₁ C₂ : α → Block k}
    (hB : PrimBlock B) (h0 : PrimBlock C₀) (h1 : PrimBlock C₁) (h2 : PrimBlock C₂) :
    PrimBlock (fun a => seq3 (B a) (C₀ a) (C₁ a) (C₂ a)) := by
  let Dom := α × (Nat × ExTuple)
  have fa : Primrec (fun p : Dom => p.1) := Primrec.fst
  have hb : Primrec (fun p : Dom => p.2.1) := Primrec.fst.comp Primrec.snd
  have ex : Primrec (fun p : Dom => p.2.2) := Primrec.snd.comp Primrec.snd
  have b0 := Primrec.nat_add.comp hb (hB.1.comp fa)
  have b1 := Primrec.nat_add.comp b0 (h0.1.comp fa)
  have b2 := Primrec.nat_add.comp b1 (h1.1.comp fa)
  have ent0 := (entry_primrec h0).comp (fa.pair (b0.pair ex))
  have ent1 := (entry_primrec h1).comp (fa.pair (b1.pair ex))
  have ent2 := (entry_primrec h2).comp (fa.pair (b2.pair ex))
  have rB := hB.2.comp (fa.pair (hb.pair (ent0.pair (ent1.pair ent2))))
  have r0 := h0.2.comp (fa.pair (b0.pair ex))
  have r1 := h1.2.comp (fa.pair (b1.pair ex))
  have r2 := h2.2.comp (fa.pair (b2.pair ex))
  refine ⟨Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hB.1 h0.1) h1.1) h2.1,
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp rB r0) r1) r2).of_eq
      fun p => ?_⟩
  simp only [seq3]
  have hex : tupleToExits 3
      (entry (C₀ p.1) (p.2.1 + (B p.1).len) (tupleToExits k p.2.2),
       (entry (C₁ p.1) (p.2.1 + (B p.1).len + (C₀ p.1).len) (tupleToExits k p.2.2),
        entry (C₂ p.1) (p.2.1 + (B p.1).len + (C₀ p.1).len + (C₁ p.1).len) (tupleToExits k p.2.2))) =
      exits3
        (entry (C₀ p.1) (p.2.1 + (B p.1).len) (tupleToExits k p.2.2))
        (entry (C₁ p.1) (p.2.1 + (B p.1).len + (C₀ p.1).len) (tupleToExits k p.2.2))
        (entry (C₂ p.1) (p.2.1 + (B p.1).len + (C₀ p.1).len + (C₁ p.1).len) (tupleToExits k p.2.2)) := by
    funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  rw [hex]

private theorem pb_loop {α : Type*} [Primcodable α] {B : α → Block 2} (hB : PrimBlock B) :
    PrimBlock (fun a => Block.loop (B a)) := by
  have hb := Primrec.fst.comp (Primrec.snd (α := α) (β := Nat × ExTuple))
  have e0 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α := α) (β := Nat × ExTuple)))
  refine ⟨hB.1, (hB.2.comp (Primrec.fst.pair (hb.pair (e0.pair (hb.pair (Primrec.const 0)))))).of_eq
    fun p => ?_⟩
  simp only [Block.loop]
  have hex : tupleToExits 2 (p.2.2.1, (p.2.1, 0)) = exits2 (tupleToExits 1 p.2.2 0) p.2.1 := by
    funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | _ + 2 => omega
  rw [hex]

private theorem pb_loop2 {α : Type*} [Primcodable α] {B : α → Block 3} (hB : PrimBlock B) :
    PrimBlock (fun a => loop2 (B a)) := by
  have hb := Primrec.fst.comp (Primrec.snd (α := α) (β := Nat × ExTuple))
  have e0 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α := α) (β := Nat × ExTuple)))
  have e1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α := α) (β := Nat × ExTuple))))
  refine ⟨hB.1, (hB.2.comp (Primrec.fst.pair (hb.pair (e0.pair (e1.pair hb))))).of_eq fun p => ?_⟩
  simp only [loop2]
  have hex : tupleToExits 3 (p.2.2.1, (p.2.2.2.1, p.2.1)) =
      exits3 (tupleToExits 2 p.2.2 0) (tupleToExits 2 p.2.2 1) p.2.1 := by
    funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  rw [hex]

private theorem pb_ite {α : Type*} [Primcodable α] {k : Nat} {c : α → Prop} [DecidablePred c]
    {B₁ B₂ : α → Block k} (hc : PrimrecPred c) (h₁ : PrimBlock B₁) (h₂ : PrimBlock B₂) :
    PrimBlock (fun a => if c a then B₁ a else B₂ a) := by
  refine ⟨(Primrec.ite hc h₁.1 h₂.1).of_eq (fun a => by by_cases h : c a <;> simp [h]),
    (Primrec.ite (hc.comp Primrec.fst) h₁.2 h₂.2).of_eq (fun p => by
      by_cases h : c p.1 <;> simp [h])⟩

private theorem repSeq_rows_flatMap {B : Block 1} (hpos : 0 < B.len) :
    ∀ (n base : Nat) (ex : Fin 1 → Nat),
      (repSeq n B).rows base ex =
        ((List.range n).map fun i =>
          B.rows (base + i * B.len)
            (exits1 (if i + 1 = n then ex 0 else base + (i + 1) * B.len))).flatten := by
  intro n
  induction n with
  | zero => intro base ex; rfl
  | succ n ih =>
    intro base ex
    cases n with
    | zero =>
      have h1 : exits1 (ex 0) = ex := by funext ⟨i, hi⟩; match i with | 0 => rfl | _ + 1 => omega
      simp [repSeq, Block.seq, Block.nop, entry, h1]
    | succ m =>
      have hent : entry (repSeq (m + 1) B) (base + B.len) ex = base + B.len := by
        simp [entry, repSeq, Nat.ne_of_gt hpos]
      conv_rhs => rw [List.range_succ_eq_map]
      rw [repSeq, Block.seq]
      dsimp only
      rw [hent, ih (base + B.len) ex, List.map_cons, List.flatten_cons, List.map_map]
      simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add,
        show ¬(1 = m + 2) by omega, ↓reduceIte, Nat.one_mul]
      congr 1; congr 1
      apply List.map_congr_left; intro i _
      simp only [Function.comp_def, show base + B.len + i * B.len = base + (i + 1) * B.len by
        rw [Nat.succ_mul]; omega,
        show (i + 1 = m + 1) ↔ (i + 1 + 1 = m + 2) by omega,
        show base + B.len + (i + 1) * B.len = base + (i + 1 + 1) * B.len by
          rw [Nat.succ_mul (i + 1)]; omega]

private theorem list_flatten_primrec {α : Type*} [Primcodable α] :
    Primrec (fun xs : List (List α) => xs.flatten) := by
  refine (Primrec.list_foldr Primrec.id (Primrec.const [])
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun xs => ?_
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [id_eq] at ih ⊢; simp [List.flatten, ih]

private theorem pb_repSeq_dyn {α : Type*} [Primcodable α] {n : α → Nat} {B : Block 1}
    (hn : Primrec n) (hpos : 0 < B.len) (hB : PrimBlock (fun _ : Unit => B)) :
    PrimBlock (fun a => repSeq (n a) B) := by
  let Dom := α × (Nat × ExTuple)
  let MDom := Dom × Nat
  have fa : Primrec (fun p : MDom => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : MDom => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have e0 : Primrec (fun p : MDom => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have fi : Primrec (fun p : MDom => p.2) := Primrec.snd
  have fn : Primrec (fun p : MDom => n p.1.1) := hn.comp fa
  have bi := Primrec.nat_add.comp hb (Primrec.nat_mul.comp fi (Primrec.const B.len))
  have bn := Primrec.nat_add.comp hb
    (Primrec.nat_mul.comp (Primrec.succ.comp fi) (Primrec.const B.len))
  have nxt := Primrec.ite (Primrec.eq.comp (Primrec.succ.comp fi) fn) e0 bn
  have stepRows : Primrec (fun p : MDom =>
      B.rows (p.1.2.1 + p.2 * B.len)
        (exits1 (if p.2 + 1 = n p.1.1 then p.1.2.2.1 else p.1.2.1 + (p.2 + 1) * B.len))) := by
    refine (hB.2.comp ((Primrec.const ()).pair (bi.pair
        (nxt.pair ((Primrec.const 0).pair (Primrec.const 0)))))).of_eq fun p => ?_
    have hex : tupleToExits 1
        ((if p.2 + 1 = n p.1.1 then p.1.2.2.1 else p.1.2.1 + (p.2 + 1) * B.len), (0, 0)) =
        exits1 (if p.2 + 1 = n p.1.1 then p.1.2.2.1 else p.1.2.1 + (p.2 + 1) * B.len) := by
      funext ⟨j, hj⟩; match j with | 0 => rfl | _ + 1 => omega
    dsimp only [Nat.succ_eq_add_one]
    rw [hex]
  have mapped := Primrec.list_map (Primrec.list_range.comp (hn.comp Primrec.fst)) stepRows.to₂
  refine ⟨(Primrec.nat_mul.comp hn (Primrec.const B.len)).of_eq (fun a => (repSeq_len (n a) B).symm),
    (list_flatten_primrec.comp mapped).of_eq fun p => ?_⟩
  have hex : tupleToExits 1 p.2.2 = exits1 p.2.2.1 := by
    funext ⟨j, hj⟩; match j with | 0 => rfl | _ + 1 => omega
  rw [hex, repSeq_rows_flatMap hpos (n p.1) p.2.1 (exits1 p.2.2.1)]; rfl

private theorem pb_repSeq_const {α : Type*} [Primcodable α] (d : Nat) {B : Block 1}
    (hB : PrimBlock (fun _ : Unit => B)) : PrimBlock (fun _ : α => repSeq d B) := by
  induction d with
  | zero => exact pb_nop
  | succ d ih => exact pb_seq (pb_const_of_unit hB) ih

private theorem pb_tailChain {α β : Type*} [Primcodable α] [Primcodable β] {k : Nat}
    (xs : α → List β) (stepBlk : α → β → Block k → Block k) (Z : Block k)
    (stepLen : α → β → Nat)
    (stepPre : α → β → Nat → ExTuple → BinaryMachine.Program)
    (hxs : Primrec xs)
    (hZ : PrimBlock (fun _ : Unit => Z))
    (hZpos : 0 < Z.len)
    (hLen : Primrec (fun p : α × β => stepLen p.1 p.2))
    (hPre : Primrec (fun p : (α × ExTuple) × (β × Nat) => stepPre p.1.1 p.2.1 p.2.2 p.1.2))
    (hBlkLen : ∀ a x R, (stepBlk a x R).len = stepLen a x + R.len)
    (hBlkRows : ∀ a x R base ex, 0 < R.len →
      (stepBlk a x R).rows base (tupleToExits k ex) =
        stepPre a x base ex ++ R.rows (base + stepLen a x) (tupleToExits k ex)) :
    PrimBlock (fun a => (xs a).foldr (stepBlk a) Z) := by
  have hpos_all : ∀ a (ys : List β), 0 < (ys.foldr (stepBlk a) Z).len := by
    intro a ys; induction ys with
    | nil => exact hZpos
    | cons x ys ih => rw [List.foldr_cons, hBlkLen]; omega
  have hlen_pr : Primrec (fun a => ((xs a).foldr (stepBlk a) Z).len) := by
    refine (Primrec.list_foldr hxs (Primrec.const Z.len)
      (Primrec.nat_add.comp
        (hLen.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a => ?_
    generalize xs a = ys
    induction ys with
    | nil => rfl
    | cons x ys ih => simp only [List.foldr_cons] at ih ⊢; rw [hBlkLen, ← ih]
  let Dom := α × (Nat × ExTuple)
  have scan : Primrec (fun p : Dom =>
      (xs p.1).foldl (fun (st : List (β × Nat) × Nat) x =>
        ((x, st.2) :: st.1, st.2 + stepLen p.1 x)) ([], p.2.1)) := by
    let SDom := Dom × ((List (β × Nat) × Nat) × β)
    have fa : Primrec (fun q : SDom => q.1.1) := Primrec.fst.comp Primrec.fst
    have st1 : Primrec (fun q : SDom => q.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have st2 : Primrec (fun q : SDom => q.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have fx : Primrec (fun q : SDom => q.2.2) := Primrec.snd.comp Primrec.snd
    exact Primrec.list_foldl (hxs.comp Primrec.fst)
      ((Primrec.const ([] : List (β × Nat))).pair (Primrec.fst.comp Primrec.snd))
      ((Primrec.list_cons.comp (fx.pair st2) st1).pair
        (Primrec.nat_add.comp st2 (hLen.comp (fa.pair fx)))).to₂
  have initZ : Primrec (fun p : Dom => Z.rows (
      (xs p.1).foldl (fun (st : List (β × Nat) × Nat) x =>
        ((x, st.2) :: st.1, st.2 + stepLen p.1 x)) ([], p.2.1)).2 (tupleToExits k p.2.2)) :=
    hZ.2.comp ((Primrec.const ()).pair ((Primrec.snd.comp scan).pair (Primrec.snd.comp Primrec.snd)))
  have build : Primrec (fun p : Dom =>
      ((xs p.1).foldl (fun (st : List (β × Nat) × Nat) x =>
        ((x, st.2) :: st.1, st.2 + stepLen p.1 x)) ([], p.2.1)).1.foldl
        (fun acc xb => stepPre p.1 xb.1 xb.2 p.2.2 ++ acc)
        (Z.rows ((xs p.1).foldl (fun (st : List (β × Nat) × Nat) x =>
          ((x, st.2) :: st.1, st.2 + stepLen p.1 x)) ([], p.2.1)).2 (tupleToExits k p.2.2))) := by
    let BDom := Dom × (BinaryMachine.Program × (β × Nat))
    have aex : Primrec (fun q : BDom => (q.1.1, q.1.2.2)) :=
      (Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have acc : Primrec (fun q : BDom => q.2.1) := Primrec.fst.comp Primrec.snd
    have xb : Primrec (fun q : BDom => q.2.2) := Primrec.snd.comp Primrec.snd
    exact Primrec.list_foldl (Primrec.fst.comp scan) initZ
      (Primrec.list_append.comp (hPre.comp (aex.pair xb)) acc).to₂
  refine ⟨hlen_pr, build.of_eq fun ⟨a, base, ex⟩ => ?_⟩
  dsimp only
  suffices ∀ (ys : List β) (rev : List (β × Nat)) (cur : Nat),
      let r := ys.foldl (fun (st : List (β × Nat) × Nat) x => ((x, st.2) :: st.1, st.2 + stepLen a x)) (rev, cur)
      r.1.foldl (fun acc xb => stepPre a xb.1 xb.2 ex ++ acc) (Z.rows r.2 (tupleToExits k ex)) =
        rev.foldl (fun acc xb => stepPre a xb.1 xb.2 ex ++ acc)
          ((ys.foldr (stepBlk a) Z).rows cur (tupleToExits k ex)) by
    simpa using this (xs a) [] base
  intro ys
  induction ys with
  | nil => intros; rfl
  | cons x ys ih =>
    intro rev cur
    dsimp only [List.foldl_cons, List.foldr_cons]
    rw [ih ((x, cur) :: rev) (cur + stepLen a x)]
    dsimp only [List.foldl_cons]
    rw [hBlkRows a x (ys.foldr (stepBlk a) Z) cur ex (hpos_all a ys)]

/-! ### `PrimBlock` Proofs for Constant and Parametric Blocks -/

private theorem pb_scanRightZero : PrimBlock (fun _ : Unit => scanRightZero) :=
  pb_loop (pb_br3 _ _ _)

private theorem pb_scanLeftZero : PrimBlock (fun _ : Unit => scanLeftZero) :=
  pb_loop (pb_br3 _ _ _)

private theorem pb_crossRight (d : Nat) : PrimBlock (fun _ : Unit => crossRight d) :=
  pb_repSeq_const d (pb_seq (pb_atom 2) pb_scanRightZero)

private theorem pb_crossLeft (d : Nat) : PrimBlock (fun _ : Unit => crossLeft d) :=
  pb_repSeq_const d (pb_seq (pb_atom 1) pb_scanLeftZero)

private theorem pb_popLeftBit : PrimBlock (fun _ : Unit => popLeftBit) :=
  pb_seq (pb_atom 1) (pb_seq pb_scanLeftZero (pb_seq (pb_atom 2)
    (pb_seq3 (pb_br3 _ _ _) (pb_goto 0)
      (pb_seq (pb_atom 2) (pb_ret (by decide) _ pb_scanRightZero))
      (pb_seq (pb_atom 2) (pb_ret (by decide) _ pb_scanRightZero)))))

private theorem pb_pushLeftBit (b : Bool) : PrimBlock (fun _ : Unit => pushLeftBit b) :=
  pb_seq (pb_atom 1) (pb_seq pb_scanLeftZero (pb_seq (pb_atom _) pb_scanRightZero))

private theorem pb_wipeLeft : PrimBlock (fun _ : Unit => wipeLeft) :=
  pb_loop (pb_seq3 pb_popLeftBit (pb_goto 0) (pb_goto 1) (pb_goto 1))

private theorem pb_appendRightBit (b : Bool) : PrimBlock (fun _ : Unit => appendRightBit b) :=
  pb_seq (pb_atom 2) (pb_seq pb_scanRightZero (pb_seq (pb_atom _) pb_scanLeftZero))

private theorem pb_popRightBit : PrimBlock (fun _ : Unit => popRightBit) :=
  pb_seq (pb_atom 2) (pb_seq2 (pb_br3 _ _ _) (pb_goto 0)
    (pb_seq pb_scanRightZero (pb_seq (pb_atom 1)
      (pb_seq3 (pb_br3 _ _ _) (pb_goto 0)
        (pb_seq (pb_atom 1) (pb_ret (by decide) _ pb_scanLeftZero))
        (pb_seq (pb_atom 1) (pb_ret (by decide) _ pb_scanLeftZero))))))

private theorem pb_wipeRight : PrimBlock (fun _ : Unit => wipeRight) :=
  pb_loop (pb_seq3 pb_popRightBit (pb_goto 0) (pb_goto 1) (pb_goto 1))

private theorem pb_moveRightToLeft (d : Nat) : PrimBlock (fun _ : Unit => moveRightToLeft d) :=
  pb_seq (pb_crossRight d)
    (pb_loop (pb_seq3 pb_popRightBit (pb_ret (by decide) _ (pb_crossLeft d))
      (pb_seq (pb_crossLeft d) (pb_seq (pb_pushLeftBit false) (pb_ret (by decide) _ (pb_crossRight d))))
      (pb_seq (pb_crossLeft d) (pb_seq (pb_pushLeftBit true) (pb_ret (by decide) _ (pb_crossRight d))))))

private theorem pb_moveLeftToRight (d : Nat) : PrimBlock (fun _ : Unit => moveLeftToRight d) :=
  pb_loop (pb_seq3 pb_popLeftBit (pb_goto 0)
    (pb_seq (pb_crossRight d) (pb_seq (pb_appendRightBit false) (pb_ret (by decide) _ (pb_crossLeft d))))
    (pb_seq (pb_crossRight d) (pb_seq (pb_appendRightBit true) (pb_ret (by decide) _ (pb_crossLeft d)))))

private theorem pb_copyNextToLeft : PrimBlock (fun _ : Unit => copyNextToLeft) :=
  pb_seq (pb_seq (pb_crossRight 1) (pb_atom 1))
    (pb_loop (pb_seq3 (pb_br3 _ _ _) (pb_goto 0)
      (pb_seq (pb_atom 1) (pb_seq pb_scanLeftZero (pb_seq (pb_pushLeftBit false) (pb_seq (pb_atom 2)
        (pb_seq pb_scanRightZero (pb_seq (pb_atom 4) (pb_ret (by decide) _ (pb_atom 1))))))))
      (pb_seq (pb_atom 1) (pb_seq pb_scanLeftZero (pb_seq (pb_pushLeftBit true) (pb_seq (pb_atom 2)
        (pb_seq pb_scanRightZero (pb_seq (pb_atom 5) (pb_ret (by decide) _ (pb_atom 1))))))))))

private theorem pb_markOneTwo : PrimBlock (fun _ : Unit => markOneTwo) :=
  pb_seq (pb_atom 2) (pb_loop2 (pb_seq3 (pb_br3 _ _ _)
    (pb_ret (by decide) _ pb_scanLeftZero)
    (pb_seq2 (pb_br3 _ _ _)
      (pb_ret (by decide) _ pb_scanLeftZero)
      (pb_seq (pb_atom 4) (pb_ret (by decide) _ pb_scanLeftZero)))
    (pb_goto 2)))

private theorem pb_restoreOnes : PrimBlock (fun _ : Unit => restoreOnes) :=
  pb_seq (pb_atom 2) (pb_seq (pb_loop (pb_br3 _ _ _)) pb_scanLeftZero)

private theorem pb_cleanAtU : PrimBlock (fun _ : Unit => cleanAtU) :=
  pb_seq pb_restoreOnes (pb_seq (pb_crossRight 1) (pb_seq pb_wipeRight
    (pb_seq (pb_crossLeft 1) (pb_seq pb_wipeRight (pb_crossLeft 1)))))

private theorem pb_abortTokWithU : PrimBlock (fun _ : Unit => abortTokWithU) :=
  pb_seq pb_wipeLeft (pb_seq (pb_crossRight 1) pb_cleanAtU)

private theorem pb_phase0Parse : PrimBlock (fun _ : Unit => phase0Parse) :=
  pb_seq (pb_crossRight 1) (pb_seq (pb_appendRightBit true) (pb_seq (pb_crossLeft 1)
    (pb_loop2 (pb_seq3 pb_popLeftBit
      (pb_ret (by decide) _ pb_abortTokWithU)
      (pb_goto 1)
      (pb_seq (pb_crossRight 1) (pb_seq (pb_appendRightBit true)
        (pb_ret (by decide) _ (pb_crossLeft 1))))))))

private theorem pb_emitTok2 (b1 b0 : Bool) : PrimBlock (fun _ : Unit => emitTok2 b1 b0) :=
  pb_seq (pb_crossRight 2) (pb_seq (pb_appendRightBit b1)
    (pb_seq (pb_appendRightBit b0) (pb_crossLeft 2)))

private theorem pb_phase5Var : PrimBlock (fun _ : Unit => phase5Var) :=
  pb_loop2 (pb_seq3 pb_popLeftBit
    (pb_seq (pb_crossRight 1) (pb_ret (by decide) _ pb_cleanAtU))
    (pb_seq (pb_crossRight 1) (pb_seq2 pb_markOneTwo
      (pb_seq pb_cleanAtU (pb_ret (by decide) _ pb_wipeLeft))
      (pb_seq pb_restoreOnes (pb_seq (pb_crossRight 1) (pb_seq (pb_appendRightBit false)
        (pb_seq (pb_appendRightBit false) (pb_ret (by decide) _ (pb_crossLeft 2))))))))
    (pb_seq (pb_crossRight 1) (pb_seq2 pb_markOneTwo
      (pb_seq pb_cleanAtU (pb_ret (by decide) _ pb_wipeLeft))
      (pb_ret (by decide) _ (pb_crossLeft 1)))))

private theorem pb_phase1Body : PrimBlock (fun _ : Unit => phase1Body) :=
  pb_loop2 (pb_seq3 pb_popLeftBit
    (pb_goto 1)
    (pb_seq3 pb_popLeftBit
      (pb_ret (by decide) _ pb_abortTokWithU)
      (pb_ret (by decide) _ (pb_emitTok2 false false))
      (pb_ret (by decide) _ (pb_emitTok2 false true)))
    (pb_seq3 pb_popLeftBit
      (pb_ret (by decide) _ pb_abortTokWithU)
      (pb_ret (by decide) _ (pb_emitTok2 true false))
      (pb_seq3 pb_popLeftBit
        (pb_ret (by decide) _ pb_abortTokWithU)
        (pb_ret (by decide) _ pb_abortTokWithU)
        (pb_seq2 pb_phase5Var (pb_goto 0) (pb_goto 2)))))

private theorem pb_abortRpnAtRev : PrimBlock (fun _ : Unit => abortRpnAtRev) :=
  pb_seq pb_wipeRight (pb_seq (pb_crossLeft 1) (pb_seq pb_wipeRight
    (pb_seq (pb_crossLeft 1) pb_wipeLeft)))

private theorem pb_abortRpnAtLeft : PrimBlock (fun _ : Unit => abortRpnAtLeft) :=
  pb_seq pb_wipeLeft (pb_seq (pb_crossRight 2) pb_abortRpnAtRev)

private theorem pb_rpnEvalFromRev : PrimBlock (fun _ : Unit => rpnEvalFromRev) :=
  pb_seq2
    (pb_loop2 (pb_seq3 pb_popRightBit
      (pb_goto 1)
      (pb_seq3 pb_popRightBit
        (pb_ret (by decide) _ pb_abortRpnAtRev)
        (pb_seq (pb_crossLeft 2) (pb_seq (pb_pushLeftBit false) (pb_ret (by decide) _ (pb_crossRight 2))))
        (pb_seq (pb_crossLeft 2) (pb_seq3 pb_popLeftBit
          (pb_ret (by decide) _ pb_abortRpnAtLeft)
          (pb_seq3 pb_popLeftBit
            (pb_ret (by decide) _ pb_abortRpnAtLeft)
            (pb_seq (pb_pushLeftBit false) (pb_ret (by decide) _ (pb_crossRight 2)))
            (pb_seq (pb_pushLeftBit false) (pb_ret (by decide) _ (pb_crossRight 2))))
          (pb_seq3 pb_popLeftBit
            (pb_ret (by decide) _ pb_abortRpnAtLeft)
            (pb_seq (pb_pushLeftBit false) (pb_ret (by decide) _ (pb_crossRight 2)))
            (pb_seq (pb_pushLeftBit true) (pb_ret (by decide) _ (pb_crossRight 2)))))))
      (pb_seq3 pb_popRightBit
        (pb_ret (by decide) _ pb_abortRpnAtRev)
        (pb_seq (pb_crossLeft 2) (pb_seq3 pb_popLeftBit
          (pb_ret (by decide) _ pb_abortRpnAtLeft)
          (pb_seq (pb_pushLeftBit true) (pb_ret (by decide) _ (pb_crossRight 2)))
          (pb_seq (pb_pushLeftBit false) (pb_ret (by decide) _ (pb_crossRight 2)))))
        (pb_ret (by decide) _ pb_abortRpnAtRev))))
    (pb_goto 0)
    (pb_seq (pb_crossLeft 1) (pb_seq pb_wipeRight (pb_seq (pb_crossLeft 1)
      (pb_seq3 pb_popLeftBit
        (pb_goto 0)
        (pb_seq3 pb_popLeftBit (pb_goto 1) (pb_ret (by decide) _ pb_wipeLeft) (pb_ret (by decide) _ pb_wipeLeft))
        (pb_seq3 pb_popLeftBit (pb_goto 2) (pb_ret (by decide) _ pb_wipeLeft) (pb_ret (by decide) _ pb_wipeLeft))))))

private theorem pb_evalZeroAssign : PrimBlock (fun _ : Unit => evalZeroAssign) :=
  pb_seq2 pb_phase0Parse (pb_goto 0)
    (pb_seq2 pb_phase1Body (pb_goto 0) (pb_seq (pb_crossRight 2) pb_rpnEvalFromRev))

private theorem pb_emitRight (d : Nat) (b : Bool) : PrimBlock (fun _ : Unit => emitRight d b) :=
  pb_seq (pb_crossRight d) (pb_seq (pb_appendRightBit b) (pb_crossLeft d))

private theorem pb_emitVar0 (d : Nat) (bit : Bool) : PrimBlock (fun _ : Unit => emitVar0 d bit) := by
  cases bit
  · exact pb_seq (pb_emitRight d false) (pb_emitRight d false)
  · exact pb_seq (pb_emitRight d false) (pb_seq (pb_emitRight d true)
      (pb_seq (pb_emitRight d false) (pb_emitRight d false)))

private theorem pb_copyUnaryTail (d : Nat) : PrimBlock (fun _ : Unit => copyUnaryTail d) :=
  pb_loop (pb_seq3 pb_popLeftBit (pb_goto 0)
    (pb_ret (by decide) _ (pb_emitRight d false))
    (pb_ret (by decide) _ (pb_emitRight d true)))

private theorem pb_restrictTransducer (d : Nat) (bit : Bool) :
    PrimBlock (fun _ : Unit => restrictTransducer d bit) :=
  pb_seq (pb_seq3 pb_popLeftBit (pb_goto 0) (pb_goto 0) (pb_goto 0))
    (pb_seq (pb_copyUnaryTail d)
      (pb_loop (pb_seq3 pb_popLeftBit
        (pb_goto 0)
        (pb_seq (pb_emitRight d false) (pb_seq3 pb_popLeftBit (pb_goto 0)
          (pb_ret (by decide) _ (pb_emitRight d false))
          (pb_ret (by decide) _ (pb_emitRight d true))))
        (pb_seq3 pb_popLeftBit (pb_goto 0)
          (pb_seq (pb_emitRight d true) (pb_ret (by decide) _ (pb_emitRight d false)))
          (pb_seq3 pb_popLeftBit (pb_goto 0) (pb_goto 0)
            (pb_seq3 pb_popLeftBit (pb_goto 0)
              (pb_ret (by decide) _ (pb_emitVar0 d bit))
              (pb_seq (pb_emitRight d true) (pb_seq (pb_emitRight d true)
                (pb_seq (pb_emitRight d true) (pb_ret (by decide) _ (pb_copyUnaryTail d)))))))))))

private theorem pb_mulAccStep : PrimBlock (fun _ : Unit => mulAccStep) :=
  pb_loop (pb_seq3 pb_popLeftBit
    (pb_ret (by decide) _ (pb_moveRightToLeft 4))
    (pb_goto 0)
    (pb_ret (by decide) _ (pb_loop (pb_seq2 pb_markOneTwo
      (pb_ret (by decide) _ pb_restoreOnes)
      (pb_ret (by decide) _ (pb_emitRight 4 true))))))

private theorem pb_encodeRightToRSim (d : Nat) : PrimBlock (fun _ : Unit => encodeRightToRSim d) :=
  pb_seq (pb_seq (pb_crossRight 1) (pb_atom 1))
    (pb_loop (pb_seq3 (pb_br3 _ _ _) (pb_goto 0)
      (pb_seq (pb_atom 2) (pb_seq pb_scanRightZero (pb_seq (pb_emitRight d false)
        (pb_seq (pb_emitRight d true) (pb_seq (pb_atom 1)
          (pb_seq pb_scanLeftZero (pb_seq (pb_atom 4) (pb_ret (by decide) _ (pb_atom 1)))))))))
      (pb_seq (pb_atom 2) (pb_seq pb_scanRightZero (pb_seq (pb_emitRight d true)
        (pb_seq (pb_emitRight d false) (pb_seq (pb_atom 1)
          (pb_seq pb_scanLeftZero (pb_seq (pb_atom 5) (pb_ret (by decide) _ (pb_atom 1)))))))))))

private theorem pb_pushUnaryIdx_dyn {α : Type*} [Primcodable α] {f : α → Nat} (hf : Primrec f) :
    PrimBlock (fun a => pushUnaryIdx (f a)) :=
  pb_seq (pb_const_of_unit (pb_pushLeftBit false))
    (pb_repSeq_dyn hf (by decide) (pb_pushLeftBit true))

private theorem pb_initSimTape : PrimBlock (fun _ : Unit => initSimTape) := by
  have tail (idx0 : Nat) : PrimBlock (fun _ : Unit => initSimFromTail idx0) :=
    pb_seq
      (pb_seq3 pb_popLeftBit (pb_goto 0)
        (pb_seq (pb_pushLeftBit false) (pb_seq (pb_crossLeft 1) (pb_seq (pb_encodeRightToRSim 3)
          (pb_seq (pb_crossRight 1) (pb_seq pb_wipeLeft (pb_goto 0))))))
        (pb_seq (pb_pushLeftBit true) (pb_seq (pb_crossLeft 1) (pb_seq (pb_encodeRightToRSim 3)
          (pb_seq (pb_crossRight 1) (pb_seq pb_wipeLeft (pb_goto 0)))))))
      (pb_pushUnaryIdx_dyn (Primrec.const idx0))
  exact pb_seq3 pb_popLeftBit (pb_goto 0) (tail 1) (tail 2)

private theorem pb_popLeftSym : PrimBlock (fun _ : Unit => popLeftSym) :=
  pb_seq3 pb_popLeftBit (pb_goto 0)
    (pb_seq3 pb_popLeftBit (pb_goto 0) (pb_goto 0) (pb_goto 1))
    (pb_seq3 pb_popLeftBit (pb_goto 0) (pb_goto 2) (pb_goto 2))

private theorem pb_popRightSym : PrimBlock (fun _ : Unit => popRightSym) :=
  pb_seq (pb_crossRight 3) (pb_seq3 pb_popRightBit
    (pb_ret (by decide) _ (pb_crossLeft 3))
    (pb_seq3 pb_popRightBit
      (pb_ret (by decide) _ (pb_crossLeft 3))
      (pb_ret (by decide) _ (pb_crossLeft 3))
      (pb_ret (by decide) _ (pb_crossLeft 3)))
    (pb_seq3 pb_popRightBit
      (pb_ret (by decide) _ (pb_crossLeft 3))
      (pb_ret (by decide) _ (pb_crossLeft 3))
      (pb_ret (by decide) _ (pb_crossLeft 3))))

private theorem pb_cleanSimExit (ex : Fin 3) : PrimBlock (fun _ : Unit => cleanSimExit ex) :=
  pb_ret (by decide) _ (pb_seq pb_wipeLeft (pb_seq (pb_crossRight 3)
    (pb_seq pb_wipeRight (pb_seq (pb_crossLeft 1) (pb_seq pb_wipeRight (pb_crossLeft 2))))))

private theorem pb_simExecActive :
    PrimBlock (fun x : Symbol × (Nat × Nat) => simExecActive x.1 x.2.1 x.2.2) := by
  let Dom := Symbol × (Nat × Nat)
  have fh : Primrec (fun x : Dom => x.1) := Primrec.fst
  have fq : Primrec (fun x : Dom => x.2.1) := Primrec.fst.comp Primrec.snd
  have fop : Primrec (fun x : Dom => x.2.2) := Primrec.snd.comp Primrec.snd
  have q3 := Primrec.nat_mul.comp (Primrec.const 3) fq
  have pu0 : PrimBlock (fun x : Dom => (pushUnaryIdx (3 * x.2.1)).retarget (fun _ => (2 : Fin 3))) :=
    pb_ret (by decide) (fun _ => (2 : Fin 3)) (pb_pushUnaryIdx_dyn q3)
  have pu1 : PrimBlock (fun x : Dom => (pushUnaryIdx (3 * x.2.1 + 1)).retarget (fun _ => (2 : Fin 3))) :=
    pb_ret (by decide) (fun _ => (2 : Fin 3))
      (pb_pushUnaryIdx_dyn (Primrec.nat_add.comp q3 (Primrec.const 1)))
  have pu2 : PrimBlock (fun x : Dom => (pushUnaryIdx (3 * x.2.1 + 2)).retarget (fun _ => (2 : Fin 3))) :=
    pb_ret (by decide) (fun _ => (2 : Fin 3))
      (pb_pushUnaryIdx_dyn (Primrec.nat_add.comp q3 (Primrec.const 2)))
  have pls : PrimBlock (fun x : Dom => pushLeftSym x.1) := by
    have h := pb_ite (Primrec.eq.comp fh (Primrec.const none))
      (pb_const_of_unit (pb_seq (pb_pushLeftBit false) (pb_pushLeftBit false))) <|
      pb_ite (Primrec.eq.comp fh (Primrec.const (some false)))
        (pb_const_of_unit (pb_seq (pb_pushLeftBit true) (pb_pushLeftBit false)))
        (pb_const_of_unit (pb_seq (pb_pushLeftBit false) (pb_pushLeftBit true)))
    exact ⟨h.1.of_eq (fun ⟨s, _⟩ => by cases s with | none => rfl | some b => cases b <;> rfl),
           h.2.of_eq (fun ⟨⟨s, _⟩, _⟩ => by cases s with | none => rfl | some b => cases b <;> rfl)⟩
  have prs : PrimBlock (fun x : Dom => pushRightSym x.1) := by
    have h := pb_ite (Primrec.eq.comp fh (Primrec.const none))
      (pb_const_of_unit (pb_seq (pb_emitRight 3 false) (pb_emitRight 3 false))) <|
      pb_ite (Primrec.eq.comp fh (Primrec.const (some false)))
        (pb_const_of_unit (pb_seq (pb_emitRight 3 false) (pb_emitRight 3 true)))
        (pb_const_of_unit (pb_seq (pb_emitRight 3 true) (pb_emitRight 3 false)))
    exact ⟨h.1.of_eq (fun ⟨s, _⟩ => by cases s with | none => rfl | some b => cases b <;> rfl),
           h.2.of_eq (fun ⟨⟨s, _⟩, _⟩ => by cases s with | none => rfl | some b => cases b <;> rfl)⟩
  exact pb_ite (Primrec.eq.comp fop (Primrec.const 1))
    (pb_seq prs (pb_seq3 (pb_const_of_unit pb_popLeftSym) pu0 pu1 pu2)) <|
    pb_ite (Primrec.eq.comp fop (Primrec.const 2))
      (pb_seq pls (pb_seq3 (pb_const_of_unit pb_popRightSym) pu0 pu1 pu2)) <|
      pb_ite (Primrec.eq.comp fop (Primrec.const 3)) pu0 <|
        pb_ite (Primrec.eq.comp fop (Primrec.const 4)) pu1 pu2

private theorem symOfMod3_primrec : Primrec symOfMod3 := by
  refine (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const none) <|
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const (some false))
      (Primrec.const (some true))).of_eq fun n => ?_
  match n with | 0 | 1 | _ + 2 => rfl

private theorem pb_simHandleIdx :
    PrimBlock (fun a : BinaryMachine.Program × Nat => simHandleIdx a.1 a.2) := by
  let Dom := BinaryMachine.Program × Nat
  have fp : Primrec (fun a : Dom => a.1) := Primrec.fst
  have fidx : Primrec (fun a : Dom => a.2) := Primrec.snd
  have fq := Primrec.nat_div.comp fidx (Primrec.const 3)
  have fh := symOfMod3_primrec.comp (Primrec.nat_mod.comp fidx (Primrec.const 3))
  have flk := BinaryMachine.lookup_primrec.comp (fp.pair (fq.pair fh))
  have ins := Primrec.option_getD.comp flk (Primrec.const (0, 6))
  have q' := Primrec.fst.comp ins
  have op := Primrec.snd.comp ins
  have isSome : PrimrecPred (fun a : Dom => (BinaryMachine.lookup a.1 (a.2 / 3) (symOfMod3 (a.2 % 3))).isSome) :=
    Primrec.eq.comp (Primrec.option_isSome.comp flk) (Primrec.const true)
  have c0 := pb_const_of_unit (α := Dom) (pb_cleanSimExit 0)
  have c1 := pb_const_of_unit (α := Dom) (pb_cleanSimExit 1)
  have act : PrimBlock (fun a : Dom =>
      simExecActive (symOfMod3 (a.2 % 3))
        ((BinaryMachine.lookup a.1 (a.2 / 3) (symOfMod3 (a.2 % 3))).getD (0, 6)).1
        ((BinaryMachine.lookup a.1 (a.2 / 3) (symOfMod3 (a.2 % 3))).getD (0, 6)).2) :=
    ⟨pb_simExecActive.1.comp (fh.pair (q'.pair op)),
     pb_simExecActive.2.comp (((fh.pair (q'.pair op)).comp Primrec.fst).pair Primrec.snd)⟩
  have actFull := pb_seq2
    (pb_const_of_unit (pb_seq (pb_crossRight 2) pb_markOneTwo))
    (pb_const_of_unit (pb_seq (pb_crossLeft 2) (pb_cleanSimExit 0)))
    (pb_seq (pb_const_of_unit (pb_crossLeft 2)) act)
  have validAct : PrimrecPred (fun a : Dom =>
      1 ≤ ((BinaryMachine.lookup a.1 (a.2 / 3) (symOfMod3 (a.2 % 3))).getD (0, 6)).2 ∧
      ((BinaryMachine.lookup a.1 (a.2 / 3) (symOfMod3 (a.2 % 3))).getD (0, 6)).2 ≤ 5 ∧
      ((BinaryMachine.lookup a.1 (a.2 / 3) (symOfMod3 (a.2 % 3))).getD (0, 6)).1 < a.1.length) :=
    (Primrec.nat_le.comp (Primrec.const 1) op).and
      ((Primrec.nat_le.comp op (Primrec.const 5)).and
        (Primrec.nat_lt.comp q' (Primrec.list_length.comp fp)))
  have comb := pb_ite isSome
    (pb_ite (Primrec.eq.comp op (Primrec.const 0))
      (pb_ite (Primrec.eq.comp fh (Primrec.const (some true))) c1 c0)
      (pb_ite validAct actFull c0))
    c0
  refine ⟨comb.1.of_eq ?_, comb.2.of_eq ?_⟩
  · intro ⟨p, idx⟩
    dsimp only [simHandleIdx]
    rcases h : BinaryMachine.lookup p (idx / 3) (symOfMod3 (idx % 3)) with _ | ⟨qv, opv⟩
    · simp [h]
    · simp only [h, Option.isSome_some, ↓reduceIte, Option.getD_some, beq_iff_eq]
      by_cases h0 : opv = 0
      · simp [h0]
      · by_cases hv : 1 ≤ opv ∧ opv ≤ 5 ∧ qv < p.length <;> simp [h0, hv]
  · intro ⟨⟨p, idx⟩, base, ex⟩
    dsimp only [simHandleIdx]
    rcases h : BinaryMachine.lookup p (idx / 3) (symOfMod3 (idx % 3)) with _ | ⟨qv, opv⟩
    · simp [h]
    · simp only [h, Option.isSome_some, ↓reduceIte, Option.getD_some, beq_iff_eq]
      by_cases h0 : opv = 0
      · simp [h0]
      · by_cases hv : 1 ≤ opv ∧ opv ≤ 5 ∧ qv < p.length <;> simp [h0, hv]

private theorem pushLeftBit_len_pos (b : Bool) : 0 < (pushLeftBit b).len := by
  simp [pushLeftBit, scanLeftZero, scanRightZero]

private theorem mulAccStep_len_pos : 0 < mulAccStep.len := by
  simp [mulAccStep, popLeftBit, scanLeftZero, scanRightZero]

private theorem cleanSimExit_len_pos (ex : Fin 3) : 0 < (cleanSimExit ex).len := by
  simp [cleanSimExit, wipeLeft, popLeftBit, scanLeftZero, scanRightZero]

private theorem pb_buildFuelPre : PrimBlock (fun _ : Unit => buildFuelPre) :=
  pb_seq (pb_moveRightToLeft 2)
    (pb_seq (pb_crossLeft 1)
      (pb_seq pb_copyNextToLeft
        (pb_seq (pb_loop (pb_seq3 pb_popLeftBit (pb_goto 0)
          (pb_ret (by decide) _ (pb_emitRight 3 true))
          (pb_ret (by decide) _ (pb_emitRight 3 true))))
          (pb_seq (pb_emitRight 3 true)
            (pb_seq (pb_emitRight 3 true)
              (pb_seq (pb_moveRightToLeft 3) (pb_crossLeft 1)))))))

private theorem pb_buildFuelPost : PrimBlock (fun _ : Unit => buildFuelPost) :=
  pb_seq (pb_moveLeftToRight 4)
    (pb_seq (pb_emitRight 4 true)
      (pb_seq (pb_crossRight 1) (pb_seq pb_wipeLeft (pb_crossRight 1))))

private theorem pb_simBounded :
    PrimBlock (fun a : Nat × (Nat × Nat) => simBounded a.1 a.2.1 a.2.2) := by
  let Dom := Nat × (Nat × Nat)
  have fe : Primrec (fun a : Dom => a.1) := Primrec.fst
  have fc : Primrec (fun a : Dom => a.2.1) := Primrec.fst.comp Primrec.snd
  have fk : Primrec (fun a : Dom => a.2.2) := Primrec.snd.comp Primrec.snd
  have fp := BinaryMachine.decodeProgram_primrec.comp fe
  have buildU : PrimBlock (fun a : Dom => buildFuelUnary a.2.1 a.2.2) :=
    pb_seq (pb_const_of_unit pb_buildFuelPre)
      (pb_seq (pb_repSeq_dyn fc (pushLeftBit_len_pos true) (pb_pushLeftBit true))
        (pb_seq (pb_repSeq_dyn fk mulAccStep_len_pos pb_mulAccStep)
          (pb_const_of_unit pb_buildFuelPost)))
  let stepLen (a : Dom) (idx : Nat) : Nat :=
    popLeftBit.len + (cleanSimExit 0).len + (simHandleIdx (BinaryMachine.decodeProgram a.1) idx).len
  let stepPre (a : Dom) (idx base : Nat) (ex : ExTuple) : BinaryMachine.Program :=
    let b0 := base + popLeftBit.len
    let b1 := b0 + (cleanSimExit 0).len
    let b2 := b1 + (simHandleIdx (BinaryMachine.decodeProgram a.1) idx).len
    let c0 := cleanSimExit 0
    let c1 := simHandleIdx (BinaryMachine.decodeProgram a.1) idx
    popLeftBit.rows base (exits3 (entry c0 b0 (tupleToExits 3 ex))
      (entry c1 b1 (tupleToExits 3 ex)) b2) ++
      c0.rows b0 (tupleToExits 3 ex) ++ c1.rows b1 (tupleToExits 3 ex)
  have hLen : Primrec (fun p : Dom × Nat => stepLen p.1 p.2) :=
    Primrec.nat_add.comp
      (Primrec.const (popLeftBit.len + (cleanSimExit 0).len))
      (pb_simHandleIdx.1.comp ((fp.comp Primrec.fst).pair Primrec.snd))
  have hPre : Primrec (fun q : (Dom × ExTuple) × (Nat × Nat) =>
      stepPre q.1.1 q.2.1 q.2.2 q.1.2) := by
    let QDom := (Dom × ExTuple) × (Nat × Nat)
    have qp : Primrec (fun q : QDom => BinaryMachine.decodeProgram q.1.1.1) :=
      fp.comp (Primrec.fst.comp Primrec.fst)
    have qex : Primrec (fun q : QDom => q.1.2) := Primrec.snd.comp Primrec.fst
    have qidx : Primrec (fun q : QDom => q.2.1) := Primrec.fst.comp Primrec.snd
    have qbase : Primrec (fun q : QDom => q.2.2) := Primrec.snd.comp Primrec.snd
    have qb0 := Primrec.nat_add.comp qbase (Primrec.const popLeftBit.len)
    have qb1 := Primrec.nat_add.comp qb0 (Primrec.const (cleanSimExit 0).len)
    have shlen := pb_simHandleIdx.1.comp (qp.pair qidx)
    have qb2 := Primrec.nat_add.comp qb1 shlen
    have ent0 := (entry_primrec (pb_cleanSimExit 0)).comp ((Primrec.const ()).pair (qb0.pair qex))
    have ent1 := (entry_primrec pb_simHandleIdx).comp ((qp.pair qidx).pair (qb1.pair qex))
    have rPop : Primrec (fun q : QDom =>
        popLeftBit.rows q.2.2 (exits3
          (entry (cleanSimExit 0) (q.2.2 + popLeftBit.len) (tupleToExits 3 q.1.2))
          (entry (simHandleIdx (BinaryMachine.decodeProgram q.1.1.1) q.2.1)
            (q.2.2 + popLeftBit.len + (cleanSimExit 0).len) (tupleToExits 3 q.1.2))
          (q.2.2 + popLeftBit.len + (cleanSimExit 0).len +
            (simHandleIdx (BinaryMachine.decodeProgram q.1.1.1) q.2.1).len))) := by
      refine (pb_popLeftBit.2.comp ((Primrec.const ()).pair
          (qbase.pair (ent0.pair (ent1.pair qb2))))).of_eq fun q => ?_
      have hex : ∀ x y z, tupleToExits 3 (x, (y, z)) = exits3 x y z := fun x y z => by
        funext ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl | _ + 3 => omega
      dsimp only
      rw [hex]
    have r0 := pb_cleanSimExit 0 |>.2.comp ((Primrec.const ()).pair (qb0.pair qex))
    have r1 := pb_simHandleIdx.2.comp ((qp.pair qidx).pair (qb1.pair qex))
    exact Primrec.list_append.comp (Primrec.list_append.comp rPop r0) r1
  have disp : PrimBlock (fun a : Dom =>
      simDispatchList (BinaryMachine.decodeProgram a.1)
        (List.range (3 * (BinaryMachine.decodeProgram a.1).length))) := by
    have htc := pb_tailChain
      (fun a : Dom => List.range (3 * (BinaryMachine.decodeProgram a.1).length))
      (fun a idx rest => seq3 popLeftBit (cleanSimExit 0)
        (simHandleIdx (BinaryMachine.decodeProgram a.1) idx) rest)
      (cleanSimExit 0) stepLen stepPre
      (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.list_length.comp fp)))
      (pb_cleanSimExit 0) (cleanSimExit_len_pos 0) hLen hPre
      (fun a idx R => by simp [stepLen, Nat.add_assoc])
      (fun a idx R base ex hR => by
        simp only [seq3, stepPre, stepLen, entry_of_pos hR, List.append_assoc, Nat.add_assoc])
    have heq : ∀ p : BinaryMachine.Program, ∀ xs : List Nat,
        simDispatchList p xs =
          xs.foldr (fun idx rest => seq3 popLeftBit (cleanSimExit 0) (simHandleIdx p idx) rest)
            (cleanSimExit 0) := fun p xs => by
      induction xs with | nil => rfl | cons idx xs ih => simp [simDispatchList, ih]
    exact ⟨htc.1.of_eq (fun a => by dsimp only; rw [heq]),
           htc.2.of_eq (fun q => by dsimp only; rw [heq])⟩
  exact pb_of_eq (pb_seq buildU (pb_seq (pb_const_of_unit pb_initSimTape) (pb_loop2 disp)))
    (fun _ => rfl)

private theorem pb_tryCandArityZero : PrimBlock (fun _ : Unit => tryCandArityZero) :=
  pb_seq (pb_pushLeftBit false)
    (pb_seq3 pb_evalZeroAssign (pb_goto 1) (pb_goto 1) (pb_goto 0))

private theorem pb_tryCandPrepQuery : PrimBlock (fun _ : Unit => tryCandPrepQuery) :=
  pb_seq (pb_pushLeftBit true)
    (pb_seq (pb_crossLeft 1) (pb_seq pb_copyNextToLeft (pb_restrictTransducer 2 false)))

private theorem pb_tryCandStep (bit : Bool) : PrimBlock (fun _ : Unit => tryCandStep bit) :=
  pb_seq (pb_crossRight 1)
    (pb_seq (pb_restrictTransducer 1 bit)
      (pb_ret (by decide) (fun _ => (2 : Fin 3)) (pb_moveRightToLeft 1)))

private theorem tryCandidateBlock_eq (w : Nat) :
    tryCandidateBlock w =
      copyNextToLeft.seq
        (loop2 (seq3 popLeftBit
          (gotoExit 1)
          tryCandArityZero
          (tryCandPrepQuery.seq ((simBounded w.unpair.1 w.unpair.2.unpair.1 w.unpair.2.unpair.2).seq2
            (tryCandStep true)
            (tryCandStep false))))) := rfl

private theorem combineBlock_eq (ws : List Nat) :
    combineBlock ws =
      (Block.branch3 (0, 3) (1, 1) (1, 1)).seq2
        (Block.haltBool false)
        ((copyNextToLeft.seq (seq3 evalZeroAssign (gotoExit 0) (gotoExit 1) (gotoExit 1))).seq2
          (Block.haltBool false)
          (tryCandidatesList ws)) := rfl

section IrreduciblePrimBlock
attribute [local irreducible] copyNextToLeft popLeftBit evalZeroAssign
  simBounded tryCandArityZero tryCandPrepQuery tryCandStep

private theorem pb_tryCandidateBlock : PrimBlock tryCandidateBlock := by
  have fe : Primrec (fun w : Nat => w.unpair.1) := Primrec.fst.comp Primrec.unpair
  have fc : Primrec (fun w : Nat => w.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have fk : Primrec (fun w : Nat => w.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hsim : PrimBlock (fun w : Nat =>
      simBounded w.unpair.1 w.unpair.2.unpair.1 w.unpair.2.unpair.2) :=
    ⟨pb_simBounded.1.comp (fe.pair (fc.pair fk)),
     pb_simBounded.2.comp (((fe.pair (fc.pair fk)).comp Primrec.fst).pair Primrec.snd)⟩
  exact pb_of_eq (pb_seq (pb_const_of_unit pb_copyNextToLeft)
    (pb_loop2 (pb_seq3 (pb_const_of_unit pb_popLeftBit)
      (pb_goto (1 : Fin 3))
      (pb_const_of_unit pb_tryCandArityZero)
      (pb_seq (pb_const_of_unit pb_tryCandPrepQuery)
        (pb_seq2 hsim
          (pb_const_of_unit (pb_tryCandStep true))
          (pb_const_of_unit (pb_tryCandStep false)))))))
    (fun w => (tryCandidateBlock_eq w).symm)

attribute [local irreducible] tryCandidateBlock

private theorem pb_tryCandidatesList : PrimBlock tryCandidatesList := by
  let stepLen (_ : List Nat) (w : Nat) : Nat := (tryCandidateBlock w).len + 2
  let stepPre (_ : List Nat) (w base : Nat) (ex : ExTuple) : BinaryMachine.Program :=
    let b0 := base + (tryCandidateBlock w).len
    let b1 := b0 + 2
    (tryCandidateBlock w).rows base (exits2 b0 b1) ++
      (Block.haltBool true).rows b0 (tupleToExits 0 ex)
  have hLen : Primrec (fun p : List Nat × Nat => stepLen p.1 p.2) :=
    Primrec.nat_add.comp (pb_tryCandidateBlock.1.comp Primrec.snd) (Primrec.const 2)
  have hPre : Primrec (fun q : (List Nat × ExTuple) × (Nat × Nat) =>
      stepPre q.1.1 q.2.1 q.2.2 q.1.2) := by
    let QDom := (List Nat × ExTuple) × (Nat × Nat)
    have qex : Primrec (fun q : QDom => q.1.2) := Primrec.snd.comp Primrec.fst
    have qw : Primrec (fun q : QDom => q.2.1) := Primrec.fst.comp Primrec.snd
    have qbase : Primrec (fun q : QDom => q.2.2) := Primrec.snd.comp Primrec.snd
    have qb0 := Primrec.nat_add.comp qbase (pb_tryCandidateBlock.1.comp qw)
    have qb1 := Primrec.nat_add.comp qb0 (Primrec.const 2)
    have rCand : Primrec (fun q : QDom =>
        (tryCandidateBlock q.2.1).rows q.2.2
          (exits2 (q.2.2 + (tryCandidateBlock q.2.1).len)
            (q.2.2 + (tryCandidateBlock q.2.1).len + 2))) := by
      refine (pb_tryCandidateBlock.2.comp (qw.pair
          (qbase.pair (qb0.pair (qb1.pair (Primrec.const 0)))))).of_eq fun q => ?_
      have hex : ∀ x y, tupleToExits 2 (x, (y, 0)) = exits2 x y := fun x y => by
        funext ⟨i, hi⟩; match i with | 0 | 1 => rfl | _ + 2 => omega
      dsimp only
      rw [hex]
    have rHalt := (pb_halt (α := Unit) true).2.comp ((Primrec.const ()).pair (qb0.pair qex))
    exact Primrec.list_append.comp rCand rHalt
  have htc := pb_tailChain (fun ws : List Nat => ws)
    (fun _ w rest => (tryCandidateBlock w).seq2 (Block.haltBool true) rest)
    (Block.haltBool false) stepLen stepPre Primrec.id (pb_halt false) (by decide) hLen hPre
    (fun _ w R => by simp [stepLen, Nat.add_assoc])
    (fun _ w R base ex hR => by
      simp only [Block.seq2, stepPre, stepLen, Block.haltBool_len,
        entry_of_pos (by decide : 0 < (Block.haltBool true).len), entry_of_pos hR,
        List.append_assoc, Nat.add_assoc])
  have heq : ∀ ws : List Nat,
      tryCandidatesList ws =
        ws.foldr (fun w rest => (tryCandidateBlock w).seq2 (Block.haltBool true) rest)
          (Block.haltBool false) := fun ws => by
    induction ws with | nil => rfl | cons w ws ih => simp [tryCandidatesList, ih]
  exact ⟨htc.1.of_eq (fun ws => by dsimp only; rw [heq]),
         htc.2.of_eq (fun q => by dsimp only; rw [heq])⟩

attribute [local irreducible] tryCandidatesList

private theorem pb_combineSyntax :
    PrimBlock (fun _ : Unit =>
      copyNextToLeft.seq (seq3 evalZeroAssign (gotoExit (0 : Fin 2)) (gotoExit 1) (gotoExit 1))) :=
  pb_seq pb_copyNextToLeft (pb_seq3 pb_evalZeroAssign (pb_goto 0) (pb_goto 1) (pb_goto 1))

private theorem pb_combineBlock : PrimBlock combineBlock :=
  pb_of_eq (pb_seq2 (pb_br3 (0, 3) (1, 1) (1, 1))
    (pb_halt false)
    (pb_seq2 (pb_const_of_unit pb_combineSyntax) (pb_halt false) pb_tryCandidatesList))
    (fun ws => (combineBlock_eq ws).symm)

attribute [local irreducible] combineBlock

/-- Primitive-recursiveness of `combineProgram : List Nat → BinaryMachine.Program`. -/
theorem combineProgram_primrec : Primrec combineProgram := by
  refine (pb_combineBlock.2.comp (Primrec.id.pair (Primrec.const (0, (0, (0, 0)))))).of_eq fun ws => ?_
  have hex : tupleToExits 0 (0, (0, 0)) = Fin.elim0 := by funext i; exact i.elim0
  simp [combineProgram, Block.toProgram, hex]

end IrreduciblePrimBlock

/-- Primitive-recursiveness of `combineCode : List Nat → Nat`. -/
theorem combineCode_primrec : Primrec combineCode :=
  (Primrec.encode.comp combineProgram_primrec).of_eq fun _ => (encodeProgramNat_eq _).symm

/-- Primitive-recursiveness of `candExp`. -/
theorem candExp_primrec : Primrec candExp :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
    (Primrec.const 3)

/-- Primitive-recursiveness of `combineExp`. -/
theorem combineExp_primrec : Primrec combineExp := by
  have hmax : Primrec₂ (fun a b : Nat => max a b) :=
    (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq
      fun ⟨a, b⟩ => by simp [Nat.max_def]
  exact Primrec.list_foldr Primrec.id (Primrec.const 3)
    (hmax.comp (candExp_primrec.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- Primitive-recursiveness of `candCoeff`. -/
theorem candCoeff_primrec : Primrec candCoeff := by
  have fe : Primrec (fun w : Nat => w.unpair.1) := Primrec.fst.comp Primrec.unpair
  have fc : Primrec (fun w : Nat => w.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have fk : Primrec (fun w : Nat => w.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have fp := Primrec.list_length.comp (BinaryMachine.decodeProgram_primrec.comp fe)
  have s1 := Primrec.nat_add.comp (Primrec.nat_add.comp fk fp) (Primrec.const 1)
  have s2 := Primrec.nat_add.comp (Primrec.nat_add.comp fp fc) (Primrec.const 2)
  have sq : Primrec (fun w : Nat => ((BinaryMachine.decodeProgram w.unpair.1).length +
      w.unpair.2.unpair.1 + 2) ^ 2) :=
    (Primrec.nat_mul.comp s2 s2).of_eq fun _ => (Nat.pow_two _).symm
  have cb : Primrec (fun w : Nat => ((BinaryMachine.decodeProgram w.unpair.1).length +
      w.unpair.2.unpair.1 + 2) ^ 3) :=
    (Primrec.nat_mul.comp sq s2).of_eq fun _ => (Nat.pow_succ _ 2).symm
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 65536) s1) cb

/-- Primitive-recursiveness of `combineCoeff`. -/
theorem combineCoeff_primrec : Primrec combineCoeff := by
  have hsum : Primrec (fun ws : List Nat => (ws.map candCoeff).sum) := by
    refine (Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.nat_add.comp (candCoeff_primrec.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun ws => ?_
    induction ws with | nil => rfl | cons w ws ih => simp only [id_eq] at ih ⊢; simp [ih]
  exact Primrec.nat_add.comp (Primrec.const 65536) hsum

/-- Primitive-recursiveness of the top-level finite SAT candidate combiner `combineCandidates`. -/
theorem combineCandidates_primrec : Primrec combineCandidates :=
  (Primrec.encode.comp (combineCode_primrec.pair
    (Primrec.encode.comp (combineCoeff_primrec.pair combineExp_primrec)))).of_eq fun _ => rfl

end Compiler

/-! ## Section 2: Internal Tape-Word Algebra, Formula Restriction, and RPN Laws in `𝗜𝚺₁` -/

section InternalFormulaLaws

section ModelDefs
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Cons-Vector Concatenation, Reversal, and HFS Word Conversion (`ofTapeVec`) -/

/-- `VecRec.Blueprint 1` appending cons-coded tape vectors `u` and `v`. -/
def vecAppBlueprint : VecRec.Blueprint 1 where
  nil := .mkSigma “y z. y = z”
  adjoin := .mkSigma “y x xs ih z. !adjoinDef y x ih”

/-- `VecRec.Construction` witnessing `vecAppBlueprint` in `V`. -/
noncomputable def vecAppConstruction : VecRec.Construction V vecAppBlueprint where
  nil param := param 0
  adjoin _ x _ ih := x ∷ ih
  nil_defined := .mk fun _ => by simp [vecAppBlueprint]
  adjoin_defined := .mk fun _ => by simp [vecAppBlueprint, Fin.isValue]

/-- Internal cons-vector concatenation `vecApp u v` in `V`. -/
noncomputable def vecApp (u v : V) : V := vecAppConstruction.result ![v] u
/-- `𝚺ᴬ₁` defining formula for `vecApp`. -/
def vecAppDef : 𝚺ᴬ₁.Semisentence 3 := vecAppBlueprint.resultDef
instance vecApp_defined : 𝚺ᴬ₁-Function₂ (vecApp : V → V → V) via vecAppDef :=
  vecAppConstruction.result_defined
instance vecApp_definable : 𝚺ᴬ₁-Function₂ (vecApp : V → V → V) := vecApp_defined.to_definable

/-- Left identity `vecApp 0 v = v`. -/
@[simp] theorem vecApp_nil (v : V) : vecApp 0 v = v := by simp [vecApp, vecAppConstruction]
/-- Cons unfolding `vecApp (x ∷ u) v = x ∷ vecApp u v`. -/
@[simp] theorem vecApp_adjoin (x u v : V) : vecApp (x ∷ u) v = x ∷ vecApp u v := by
  simp [vecApp, vecAppConstruction]

/-- Right identity `vecApp u 0 = u`. -/
@[simp] theorem vecApp_nil_right (u : V) : vecApp u 0 = u := by
  induction u using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin x u ih => simp [ih]

/-- Associativity of `vecApp`. -/
theorem vecApp_assoc (u v w : V) : vecApp (vecApp u v) w = vecApp u (vecApp v w) := by
  induction u using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin x u ih => simp [ih]

/-- Length additivity `len (vecApp u v) = len u + len v`. -/
@[simp] theorem len_vecApp (u v : V) : len (vecApp u v) = len u + len v := by
  induction u using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin x u ih => simp [ih, add_assoc, add_comm 1 (len v)]

/-- Appending singleton `?[x]` equals `concat u x`. -/
theorem vecApp_singleton (u x : V) : vecApp u ?[x] = concat u x := by
  induction u using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin a u ih => simp [ih]

/-- Indexing `vecApp u v` at `i < len u` returns `u.[i]`. -/
theorem vecApp_nth_left (u v : V) {i : V} (hi : i < len u) : (vecApp u v).[i] = u.[i] := by
  induction u using adjoin_ISigma1.pi1_succ_induction generalizing i
  · definability
  case nil => simp at hi
  case adjoin a u ih =>
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp
    · simpa using ih (by simpa using hi)

/-- Indexing `vecApp u v` at `len u + i` returns `v.[i]`. -/
theorem vecApp_nth_right (u v i : V) : (vecApp u v).[len u + i] = v.[i] := by
  induction u using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin a u ih =>
    rw [vecApp_adjoin, len_adjoin, show len u + 1 + i = (len u + i) + 1 by ac_rfl,
      nth_adjoin_succ, ih]

/-- Concatenation preserves `BinarySymbols` with summed lengths `m + n`. -/
theorem binarySymbols_vecApp {u v m n : V} (hu : BinarySymbols u m) (hv : BinarySymbols v n) :
    BinarySymbols (vecApp u v) (m + n) := by
  refine ⟨by simp [hu.1, hv.1], fun i hi => ?_⟩
  by_cases hiu : i < m
  · rw [vecApp_nth_left u v (hu.1 ▸ hiu)]; exact hu.2 i hiu
  · obtain ⟨j, rfl⟩ := le_iff_exists_add.mp (le_of_not_gt hiu)
    rw [← hu.1, vecApp_nth_right]; exact hv.2 j (by simpa [hu.1] using hi)

/-- `VecRec.Blueprint 0` reversing a cons-coded tape vector. -/
def vecRevBlueprint : VecRec.Blueprint 0 where
  nil := .mkSigma “y. y = 0”
  adjoin := .mkSigma “y x xs ih. !concatDef y ih x”

/-- `VecRec.Construction` witnessing `vecRevBlueprint` in `V`. -/
noncomputable def vecRevConstruction : VecRec.Construction V vecRevBlueprint where
  nil _ := 0
  adjoin _ x _ ih := concat ih x
  nil_defined := .mk fun _ => by simp [vecRevBlueprint]
  adjoin_defined := .mk fun _ => by simp [vecRevBlueprint]

/-- Internal cons-vector reversal `vecRev u` in `V`. -/
noncomputable def vecRev (u : V) : V := vecRevConstruction.result ![] u
/-- `𝚺ᴬ₁` defining formula for `vecRev`. -/
def vecRevDef : 𝚺ᴬ₁.Semisentence 2 := vecRevBlueprint.resultDef
instance vecRev_defined : 𝚺ᴬ₁-Function₁ (vecRev : V → V) via vecRevDef :=
  vecRevConstruction.result_defined
instance vecRev_definable : 𝚺ᴬ₁-Function₁ (vecRev : V → V) := vecRev_defined.to_definable

/-- Reversal of empty vector `vecRev 0 = 0`. -/
@[simp] theorem vecRev_nil : vecRev (0 : V) = 0 := by simp [vecRev, vecRevConstruction]
/-- Cons unfolding `vecRev (x ∷ u) = concat (vecRev u) x`. -/
@[simp] theorem vecRev_adjoin (x u : V) : vecRev (x ∷ u) = concat (vecRev u) x := by
  simp [vecRev, vecRevConstruction]

/-- Reverse-append `revApp u v := vecApp (vecRev u) v`. -/
noncomputable def revApp (u v : V) : V := vecApp (vecRev u) v
instance revApp_definable : 𝚺ᴬ₁-Function₂ (revApp : V → V → V) := by unfold revApp; definability

/-- Base case `revApp 0 v = v`. -/
@[simp] theorem revApp_nil (v : V) : revApp 0 v = v := by simp [revApp]
/-- Cons unfolding `revApp (x ∷ u) v = revApp u (x ∷ v)`. -/
@[simp] theorem revApp_adjoin (x u v : V) : revApp (x ∷ u) v = revApp u (x ∷ v) := by
  simp [revApp, ← vecApp_singleton, vecApp_assoc]

/-- Composition identity `revApp (vecApp u v) acc = revApp v (revApp u acc)`. -/
theorem revApp_vecApp (u v acc : V) : revApp (vecApp u v) acc = revApp v (revApp u acc) := by
  induction u using adjoin_ISigma1.pi1_succ_induction generalizing acc
  · definability
  case nil => simp
  case adjoin x u ih => simp [ih]

/-- `vecRev` preserves vector length. -/
@[simp] theorem len_vecRev (u : V) : len (vecRev u) = len u := by
  induction u using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin x u ih => simp [ih]

/-- `vecRev` preserves `BinarySymbols` and length `m`. -/
theorem binarySymbols_vecRev {u m : V} (hu : BinarySymbols u m) : BinarySymbols (vecRev u) m := by
  have hmem : ∀ i < m, (vecRev u).[i] ∈ᵥ vecRev u := fun i hi =>
    nth_mem_memVec (by simpa [hu.1] using hi)
  have hsub : ∀ v : V, ∀ x : V, x ∈ᵥ vecRev v → x ∈ᵥ v := by
    intro v; induction v using adjoin_ISigma1.pi1_succ_induction
    · definability
    case nil => simp
    case adjoin a v ih =>
      intro x hx
      rw [vecRev_adjoin, ← vecApp_singleton] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [len_vecApp, len_adjoin, len_nil, zero_add] at hj
      rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hj) with hlt | rfl
      · rw [vecApp_nth_left _ _ hlt]
        exact memVec_adjoin_iff.mpr (Or.inr (ih _ (nth_mem_memVec hlt)))
      · have heq : (vecApp (vecRev v) ?[a]).[len (vecRev v)] = a := by
          simpa using vecApp_nth_right (vecRev v) ?[a] 0
        rw [heq]; simp
  refine ⟨by simp [hu.1], fun i hi => ?_⟩
  obtain ⟨j, hj, heq⟩ := hsub u _ (hmem i hi)
  rw [heq]; exact hu.2 j (hu.1 ▸ hj)

/-- Involution identity `vecRev (vecRev u) = u`. -/
@[simp] theorem vecRev_vecRev (u : V) : vecRev (vecRev u) = u := by
  have h : ∀ v acc : V, revApp (vecRev v) acc = vecApp v acc := by
    intro v; induction v using adjoin_ISigma1.pi1_succ_induction
    · definability
    case nil => simp
    case adjoin a v ih =>
      intro acc
      rw [vecRev_adjoin, ← vecApp_singleton, revApp_vecApp, revApp_adjoin, revApp_nil, ih]; simp
  simpa [revApp] using h u 0

/-- Convert a cons-coded `{1, 2}*` tape vector back to a normalized HFS `Word`. -/
def ofTapeBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z w. z = 0”
  succ := .mkSigma “u z i w. ∃ s b, !nthDef s w i ∧ !subDef b s 1 ∧ !seqConsDef u z b”

/-- `PR.Construction` converting cons-coded `{1, 2}*` tape vector `w` into an HFS `Word` via `ofTapeBlueprint`. -/
noncomputable def ofTapeConstruction : PR.Construction V ofTapeBlueprint where
  zero _ := 0
  succ v i z := z ⁀' ((v 0).[i] - 1)
  zero_defined := .mk fun _ => by simp [ofTapeBlueprint]
  succ_defined := .mk fun _ => by simp [ofTapeBlueprint]

/-- Prefix conversion of the first `k` symbols of tape vector `w` into an HFS sequence. -/
noncomputable def ofTapeIter (w k : V) : V := ofTapeConstruction.result ![w] k
/-- `𝚺ᴬ₁` defining formula of `ofTapeIter` (argument order `k, w`). -/
def ofTapeIterDef : 𝚺ᴬ₁.Semisentence 3 := ofTapeBlueprint.resultDef
instance ofTapeIter_defined : 𝚺ᴬ₁-Function₂[V] (fun k w => ofTapeIter w k) via ofTapeIterDef :=
  .mk fun _ => by simp [ofTapeIterDef, ofTapeConstruction.result_defined_iff]; rfl
/-- Reordered `𝚺ᴬ₁` defining formula of `ofTapeIter` (argument order `w, k`). -/
def ofTapeIterOrderedDef : 𝚺ᴬ₁.Semisentence 3 := ofTapeIterDef.rew (Rew.subst ![#0, #2, #1])
instance ofTapeIter_ordered_defined : 𝚺ᴬ₁-Function₂[V] ofTapeIter via ofTapeIterOrderedDef :=
  .mk fun _ => by simp [ofTapeIterOrderedDef]
instance ofTapeIter_definable : 𝚺ᴬ₁-Function₂[V] ofTapeIter :=
  ofTapeIter_ordered_defined.to_definable

/-- Reordered `𝚺ᴬ₁` defining formula of `tokIter` (argument order `v₀, t`). -/
def tokIterOrderedDef : 𝚺ᴬ₁.Semisentence 3 := tokIterDef.rew (Rew.subst ![#0, #2, #1])
instance tokIter_ordered_defined : 𝚺ᴬ₁-Function₂[V] tokIter via tokIterOrderedDef :=
  .mk fun _ => by simp [tokIterOrderedDef]
instance tokIter_ordered_definable : 𝚺ᴬ₁-Function₂[V] tokIter :=
  tokIter_ordered_defined.to_definable

/-- Reordered `𝚺ᴬ₁` defining formula of `rpnIter` (argument order `rev₀, a, t`). -/
def rpnIterOrderedDef : 𝚺ᴬ₁.Semisentence 4 := rpnIterDef.rew (Rew.subst ![#0, #3, #1, #2])
instance rpnIter_ordered_defined : 𝚺ᴬ₁-Function₃[V] rpnIter via rpnIterOrderedDef :=
  .mk fun _ => by simp [rpnIterOrderedDef]
instance rpnIter_ordered_definable : 𝚺ᴬ₁-Function₃[V] rpnIter :=
  rpnIter_ordered_defined.to_definable

instance label_definable : 𝚺ᴬ₀-Function₁[V] label := by unfold label; definability
instance leftTape_definable : 𝚺ᴬ₀-Function₁[V] leftTape := left_defined.to_definable
instance head_definable : 𝚺ᴬ₀-Function₁[V] head := head_defined.to_definable
instance rightTape_definable : 𝚺ᴬ₀-Function₁[V] rightTape := right_defined.to_definable

/-- Base case `ofTapeIter w 0 = 0`. -/
@[simp] theorem ofTapeIter_zero (w : V) : ofTapeIter w 0 = 0 := by simp [ofTapeIter, ofTapeConstruction]
/-- Successor step appending `w.[k] - 1` to `ofTapeIter w k`. -/
@[simp] theorem ofTapeIter_succ (w k : V) :
    ofTapeIter w (k + 1) = ofTapeIter w k ⁀' (w.[k] - 1) := by simp [ofTapeIter, ofTapeConstruction]

/-- Convert full cons-coded `{1, 2}*` tape vector `w` into a normalized HFS `Word`. -/
noncomputable def ofTapeVec (w : V) : V := ofTapeIter w (len w)
/-- `𝚺ᴬ₁` defining formula for `ofTapeVec`. -/
def ofTapeVecDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “x w. ∃ l, !lenDef l w ∧ !ofTapeIterDef x l w”
instance ofTapeVec_defined : 𝚺ᴬ₁-Function₁[V] ofTapeVec via ofTapeVecDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; simp [ofTapeVecDef, ofTapeVec]
instance ofTapeVec_definable : 𝚺ᴬ₁-Function₁[V] ofTapeVec := ofTapeVec_defined.to_definable

/-- `ofTapeIter w k` is always a valid HFS sequence. -/
theorem ofTapeIter_seq (w k : V) : Seq (ofTapeIter w k) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using (sequence_zero (V := V))
  case succ k ih => simpa using ih.seqCons (w.[k] - 1)

/-- Length of `ofTapeIter w k` equals `k`. -/
@[simp] theorem ofTapeIter_lh (w k : V) : lh (ofTapeIter w k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => simp [ofTapeIter_seq w k, ih]

/-- Element `i < k` of `ofTapeIter w k` equals `w.[i] - 1`. -/
theorem ofTapeIter_znth (w : V) : ∀ k i : V, i < k → znth (ofTapeIter w k) i = w.[i] - 1 := by
  intro k; induction k using ISigma1.pi1_succ_induction
  · definability
  case zero => intro i hi; simp at hi
  case succ k ih =>
    intro i hi
    have hs := ofTapeIter_seq w k
    have hl := ofTapeIter_lh w k
    rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hi) with hlt | rfl
    · have hlt' : i < lh (ofTapeIter w k) := by simpa [hl] using hlt
      rw [ofTapeIter_succ, znth_append_old hs hlt']; exact ih i hlt
    · rw [ofTapeIter_succ]; simpa [hl] using znth_append_last hs (w.[i] - 1)

/-- For `BinarySymbols w m`, `ofTapeVec w` is a valid HFS `Word`. -/
theorem ofTapeVec_word {w m : V} (hw : BinarySymbols w m) : Word (ofTapeVec w) := by
  have hrec : ∀ k ≤ m, Word (ofTapeIter w k) := by
    intro k; induction k using ISigma1.pi1_succ_induction
    · definability
    case zero => intro _; simp
    case succ k ih =>
      intro hk
      have hlt : k < m := lt_of_lt_of_le (lt_add_one k) hk
      have hb : w.[k] - 1 < 2 := by
        rcases hw.2 k hlt with h1 | h2
        · simp [h1]
        · rw [h2, show (2 : V) = 1 + 1 from one_add_one_eq_two.symm, add_tsub_cancel_right]; norm_num
      rw [ofTapeIter_succ]
      exact (ih (le_of_lt hlt)).append hb
  simpa [ofTapeVec, hw.1] using hrec m (le_refl m)

/-- Sequence length `lh (ofTapeVec w)` equals `len w`. -/
@[simp] theorem ofTapeVec_lh (w : V) : lh (ofTapeVec w) = len w := ofTapeIter_lh w (len w)

/-- Normalized word length of `ofTapeVec w` equals `m` under `BinarySymbols w m`. -/
theorem length_ofTapeVec {w m : V} (hw : BinarySymbols w m) :
    WordNormalization.length (ofTapeVec w) = m := by
  rw [length_of_word (ofTapeVec_word hw), ofTapeVec_lh, hw.1]

/-- Round-trip identity `input (ofTapeVec w) = w` under `BinarySymbols w m`. -/
theorem input_ofTapeVec {w m : V} (hw : BinarySymbols w m) : input (ofTapeVec w) = w := by
  have hwd := ofTapeVec_word hw
  have hlen := length_ofTapeVec hw
  apply nth_ext (by simp [hlen, hw.1])
  intro i hi
  rw [input_length, hlen] at hi
  rw [input_nth _ i (hlen ▸ hi), norm_of_word hwd, ofTapeVec,
    ofTapeIter_znth w (len w) i (hw.1 ▸ hi)]
  rcases hw.2 i hi with h1 | h2
  · simp [h1]
  · rw [h2, show (2 : V) = 1 + 1 from one_add_one_eq_two.symm, add_tsub_cancel_right]

/-! ### RPN Structural Invariance, `arityHFS = 0`, and Arity Header Characterization -/

private def BoolBitsVec (stk : V) : Prop := ∀ i < len stk, stk.[i] < 2

private theorem rpnIter_struct_indep (rev₀ a t : V) :
    let za := rpnIter rev₀ a t
    let z0 := rpnIter rev₀ 0 t
    π₁ za = π₁ z0 ∧ π₁ (π₂ za) = π₁ (π₂ z0) ∧ len (π₂ (π₂ za)) = len (π₂ (π₂ z0)) ∧
      BoolBitsVec (π₂ (π₂ za)) := by
  induction t using ISigma1.pi1_succ_induction
  · unfold BoolBitsVec; definability
  case zero => simp [BoolBitsVec]
  case succ t ih =>
    rcases ih with ⟨hts, hok, hlen, hbits⟩
    simp only [rpnIter_succ, rpnStepV]
    by_cases hstop : π₁ (rpnIter rev₀ 0 t) = 0 ∨ π₁ (π₂ (rpnIter rev₀ 0 t)) = 0
    · have hstop_a : π₁ (rpnIter rev₀ a t) = 0 ∨ π₁ (π₂ (rpnIter rev₀ a t)) = 0 := by
        rwa [hts, hok]
      simp [hstop, hstop_a, hts, hok, hlen, hbits]
    · have hstop_a : ¬(π₁ (rpnIter rev₀ a t) = 0 ∨ π₁ (π₂ (rpnIter rev₀ a t)) = 0) := by
        rwa [hts, hok]
      simp only [hstop, hstop_a, ↓reduceIte]
      rw [hts]
      dsimp only [rpnBranch]
      generalize hsa_def : π₂ (π₂ (rpnIter rev₀ a t)) = sa at hlen hbits ⊢
      generalize hs0_def : π₂ (π₂ (rpnIter rev₀ 0 t)) = s0 at hlen ⊢
      set ts := π₁ (rpnIter rev₀ 0 t)
      have hsa0 : sa = 0 ↔ s0 = 0 := by
        rw [← len_zero_iff_eq_nil (v := sa), ← len_zero_iff_eq_nil (v := s0), hlen]
      by_cases ht0 : fstIdx ts = 0
      · refine ⟨by simp [ht0], by simp [ht0], by simp [ht0, hlen], fun i hi => ?_⟩
        simp only [ht0, ↓reduceIte, pi₂_pair] at hi ⊢
        rcases zero_or_succ i with rfl | ⟨i, rfl⟩
        · simp
        · simpa using hbits i (by simpa using hi)
      · by_cases ht1 : fstIdx ts = 1
        · by_cases hs0 : s0 = 0
          · have hsa := hsa0.mpr hs0
            simp [ht0, ht1, hs0, hsa, BoolBitsVec]
          · have hsa : sa ≠ 0 := mt hsa0.mp hs0
            rcases nil_or_adjoin sa with rfl | ⟨ba, tla, rfl⟩
            · exact absurd rfl hsa
            rcases nil_or_adjoin s0 with rfl | ⟨b0, tl0, rfl⟩
            · exact absurd rfl hs0
            have htl : len tla = len tl0 := by
              simp only [len_adjoin] at hlen
              exact add_right_cancel hlen
            refine ⟨by simp [ht0, ht1], by simp [ht0, ht1],
              by simp [ht0, ht1, htl], fun i hi => ?_⟩
            simp only [ht0, ht1, adjoin_ne_zero, ↓reduceIte, pi₂_pair, fstIdx_adjoin,
              sndIdx_adjoin] at hi ⊢
            rcases zero_or_succ i with rfl | ⟨i, rfl⟩
            · simpa using lt_of_le_of_lt (tsub_le_self : (1 : V) - ba ≤ 1) (by norm_num)
            · simpa using hbits (i + 1) (by simpa using hi)
        · by_cases ht2 : fstIdx ts = 2
          · have hsnd0 : sndIdx sa = 0 ↔ sndIdx s0 = 0 := by
              rcases nil_or_adjoin sa with rfl | ⟨ba, tla, rfl⟩ <;>
                rcases nil_or_adjoin s0 with rfl | ⟨b0, tl0, rfl⟩
              · simp
              · simp at hlen
              · simp at hlen
              · rw [sndIdx_adjoin, sndIdx_adjoin,
                  ← len_zero_iff_eq_nil (v := tla), ← len_zero_iff_eq_nil (v := tl0)]
                simp only [len_adjoin] at hlen
                rw [add_right_cancel hlen]
            by_cases hbad : s0 = 0 ∨ sndIdx s0 = 0
            · have hbada : sa = 0 ∨ sndIdx sa = 0 := hbad.imp hsa0.mpr hsnd0.mpr
              simp [ht0, ht1, ht2, hbad, hbada, BoolBitsVec]
            · have hbada : ¬(sa = 0 ∨ sndIdx sa = 0) := fun h => hbad (h.imp hsa0.mp hsnd0.mp)
              push Not at hbad hbada
              rcases nil_or_adjoin sa with rfl | ⟨ba1, tla1, rfl⟩
              · exact absurd rfl hbada.1
              rcases nil_or_adjoin tla1 with rfl | ⟨ba2, tla2, rfl⟩
              · exact absurd (by simp) hbada.2
              rcases nil_or_adjoin s0 with rfl | ⟨b01, tl01, rfl⟩
              · exact absurd rfl hbad.1
              rcases nil_or_adjoin tl01 with rfl | ⟨b02, tl02, rfl⟩
              · exact absurd (by simp) hbad.2
              have htl2 : len tla2 = len tl02 := by
                simp only [len_adjoin] at hlen
                exact add_right_cancel (add_right_cancel hlen)
              have hba1 : ba1 < 2 := by simpa using hbits 0 (by simp)
              have hba2 : ba2 < 2 := by simpa using hbits 1 (by simp [← add_assoc])
              have hprod : ba1 * ba2 < 2 := by
                rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hba1) with rfl | rfl <;>
                  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hba2) with rfl | rfl <;>
                  norm_num
              refine ⟨by simp [ht0, ht1, ht2], by simp [ht0, ht1, ht2],
                by simp [ht0, ht1, ht2, htl2], fun i hi => ?_⟩
              simp only [ht0, ht1, ht2, adjoin_ne_zero, sndIdx_adjoin, or_self, ↓reduceIte,
                pi₂_pair, fstIdx_adjoin] at hi ⊢
              rcases zero_or_succ i with rfl | ⟨i, rfl⟩
              · simpa using hprod
              · have hi' : i < len tla2 := by simpa using hi
                have hi2 : i + 2 < len (ba1 ∷ ba2 ∷ tla2) := by
                  rw [len_adjoin, len_adjoin, show i + 2 = i + 1 + 1 by oring]
                  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hi' (le_refl 1)) (le_refl 1)
                have hb := hbits (i + 2) hi2
                rw [show i + 2 = i + 1 + 1 by oring, nth_adjoin_succ, nth_adjoin_succ] at hb
                simpa using hb
          · have hrbit : rpnBit a (fstIdx ts) < 2 := by
              classical
              dsimp only [rpnBit]; split_ifs <;> norm_num
            refine ⟨by simp [ht0, ht1, ht2], by simp [ht0, ht1, ht2],
              by simp [ht0, ht1, ht2, hlen], fun i hi => ?_⟩
            simp only [ht0, ht1, ht2, ↓reduceIte, pi₂_pair] at hi ⊢
            rcases zero_or_succ i with rfl | ⟨i, rfl⟩
            · simpa using hrbit
            · simpa using hbits i (by simpa using hi)

/-- Syntax-validity independence: `evalFormulaHFS x a ≠ 0` iff `evalFormulaHFS x 0 ≠ 0` (independent of assignment `a`). -/
theorem evalFormulaHFS_ne_zero_iff (x a : V) :
    evalFormulaHFS x a ≠ 0 ↔ evalFormulaHFS x 0 ≠ 0 := by
  classical
  obtain ⟨_, hok, hlen, hbits⟩ := rpnIter_struct_indep (rightTape (tokOut x)) a (len (rightTape (tokOut x)))
  obtain ⟨_, _, _, hbits0⟩ := rpnIter_struct_indep (rightTape (tokOut x)) 0 (len (rightTape (tokOut x)))
  set ra := rpnOut (tokOut x) a
  set r0 := rpnOut (tokOut x) 0
  change BoolBitsVec (π₂ ra) at hbits
  change BoolBitsVec (π₂ r0) at hbits0
  have hok' : π₁ ra = π₁ r0 := hok
  have hlen' : len (π₂ ra) = len (π₂ r0) := hlen
  have hstk1 : (π₂ ra ≠ 0 ∧ sndIdx (π₂ ra) = 0 ∧ fstIdx (π₂ ra) < 2) ↔
      (π₂ r0 ≠ 0 ∧ sndIdx (π₂ r0) = 0 ∧ fstIdx (π₂ r0) < 2) := by
    constructor
    · rintro ⟨hne, hsnd, _⟩
      rcases nil_or_adjoin (π₂ ra) with hnil | ⟨ba, tla, heqa⟩
      · exact absurd hnil hne
      have htla : tla = 0 := by rw [heqa, sndIdx_adjoin] at hsnd; exact hsnd
      have hl1 : len (π₂ r0) = 1 := by rw [← hlen', heqa, htla]; simp
      obtain ⟨b0, heq0⟩ := eq_singleton_iff_len_eq_one.mp hl1
      have hb0 : b0 < 2 := by
        have h0 := hbits0 0 (by rw [heq0]; simp)
        rwa [heq0, nth_adjoin_zero] at h0
      exact ⟨by rw [heq0]; simp, by rw [heq0]; simp, by rw [heq0]; simpa using hb0⟩
    · rintro ⟨hne, hsnd, _⟩
      rcases nil_or_adjoin (π₂ r0) with hnil | ⟨b0, tl0, heq0⟩
      · exact absurd hnil hne
      have htl0 : tl0 = 0 := by rw [heq0, sndIdx_adjoin] at hsnd; exact hsnd
      have hl1 : len (π₂ ra) = 1 := by rw [hlen', heq0, htl0]; simp
      obtain ⟨ba, heqa⟩ := eq_singleton_iff_len_eq_one.mp hl1
      have hba : ba < 2 := by
        have h0 := hbits 0 (by rw [heqa]; simp)
        rwa [heqa, nth_adjoin_zero] at h0
      exact ⟨by rw [heqa]; simp, by rw [heqa]; simp, by rw [heqa]; simpa using hba⟩
  have hite_ne : ∀ (P : Prop) [Decidable P] (u : V), (if P then u + 1 else 0) ≠ 0 ↔ P := by
    intro P _ u; by_cases hP : P <;> simp [hP]
  dsimp only [evalFormulaHFS]
  rw [hite_ne, hite_ne, hok', hstk1]

/-- If `evalFormulaHFS x 0 = 0` (malformed formula), then `¬satWordDef.Evalb ![x]`. -/
theorem not_satWordDef_of_evalZero_zero {x : V} (h0 : evalFormulaHFS x 0 = 0) :
    ¬satWordDef.Evalb ![x] := by
  rw [satWordDef_eval]
  rintro ⟨a, _, ha⟩
  have hne : evalFormulaHFS x a ≠ 0 := by rw [ha]; norm_num
  exact (evalFormulaHFS_ne_zero_iff x a).mp hne h0

private theorem tokIter_tokens_lt (v₀ t : V) :
    ∀ i < len (rightTape (π₂ (tokIter v₀ t))),
      (rightTape (π₂ (tokIter v₀ t))).[i] < leftTape (π₂ (tokIter v₀ t)) + 3 := by
  induction t using ISigma1.pi1_succ_induction
  · definability
  case zero => simp
  case succ t ih =>
    simp only [tokIter_succ, tokStepV]
    by_cases hv : π₁ (tokIter v₀ t) = 0
    · simpa [hv] using ih
    · simp only [hv, ↓reduceIte, pi₂_pair, tokNextState]
      set st := π₂ (tokIter v₀ t)
      set sym := fstIdx (π₁ (tokIter v₀ t))
      by_cases hp0 : label st = 0
      · by_cases hs : sym = 2 <;> simp [hp0, hs]
      · by_cases hp1 : label st = 1
        · by_cases hs : sym = 2 <;> simpa [hp0, hp1, hs] using ih
        · by_cases hp2 : label st = 2
          · by_cases hs : sym = 2 <;> simp only [hp0, hp1, hp2, hs, ↓reduceIte, state_right,
              state_left, len_adjoin]
            · intro i hi; rcases zero_or_succ i with rfl | ⟨i, rfl⟩
              · simp; exact lt_of_lt_of_le (by norm_num : (1 : V) < 3) le_add_self
              · simpa using ih i (by simpa using hi)
            · intro i hi; rcases zero_or_succ i with rfl | ⟨i, rfl⟩
              · simp
              · simpa using ih i (by simpa using hi)
          · by_cases hp3 : label st = 3
            · by_cases hs : sym = 2
              · simpa [hp0, hp1, hp2, hp3, hs] using ih
              · simp only [hp0, hp1, hp2, hp3, hs, ↓reduceIte, state_right, state_left, len_adjoin]
                intro i hi; rcases zero_or_succ i with rfl | ⟨i, rfl⟩
                · simp; exact lt_of_lt_of_le (by norm_num : (2 : V) < 3) le_add_self
                · simpa using ih i (by simpa using hi)
            · by_cases hp4 : label st = 4
              · by_cases hs : sym = 2 <;> simp [hp0, hp1, hp2, hp3, hp4, hs]
                exact ih
              · by_cases hp5 : label st = 5
                · by_cases hs : sym = 2
                  · simpa [hp0, hp1, hp2, hp3, hp4, hp5, hs] using ih
                  · by_cases hc : head st < leftTape st
                    · simp only [hp0, hp1, hp2, hp3, hp4, hp5, hs, hc, ↓reduceIte, state_right,
                        state_left, len_adjoin]
                      intro i hi; rcases zero_or_succ i with rfl | ⟨i, rfl⟩
                      · simpa using add_lt_add_right hc 3
                      · simpa using ih i (by simpa using hi)
                    · simp [hp0, hp1, hp2, hp3, hp4, hp5, hs, hc]
                · simp [hp0, hp1, hp2, hp3, hp4, hp5]

private theorem rpnIter_tokens_lt_three {rev₀ : V} (h : ∀ i < len rev₀, rev₀.[i] < 3) (a t : V) :
    (∀ i < len (π₁ (rpnIter rev₀ a t)), (π₁ (rpnIter rev₀ a t)).[i] < 3) ∧
      rpnIter rev₀ a t = rpnIter rev₀ 0 t := by
  induction t using ISigma1.pi1_succ_induction
  · definability
  case zero => exact ⟨by simpa using h, by simp⟩
  case succ t ih =>
    obtain ⟨hts_lt, heq⟩ := ih
    rw [rpnIter_succ, rpnIter_succ, heq]
    set z := rpnIter rev₀ 0 t
    by_cases hstop : π₁ z = 0 ∨ π₁ (π₂ z) = 0
    · refine ⟨?_, by simp [rpnStepV, hstop]⟩
      rw [heq] at hts_lt
      simpa [rpnStepV, hstop] using hts_lt
    · push Not at hstop
      rcases nil_or_adjoin (π₁ z) with hnil | ⟨tok, ts', hts⟩
      · exact absurd hnil hstop.1
      have htok : tok < 3 := by
        rw [heq] at hts_lt
        simpa [hts] using hts_lt 0 (by simp [hts])
      have htail : ∀ i < len ts', ts'.[i] < 3 := fun i hi => by
        rw [heq] at hts_lt
        simpa [hts] using hts_lt (i + 1) (by simp [hts, hi])
      have htok_cases : tok = 0 ∨ tok = 1 ∨ tok = 2 := by
        have h' : tok < ORingStructure.numeral 3 := by simpa [numeral_eq_natCast] using htok
        obtain ⟨j, hj⟩ := lt_numeral_iff.mp h'
        rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with hjv | hjv | hjv <;> simp_all
      have hbr : rpnBranch a (tok ∷ ts') (π₂ (π₂ z)) = rpnBranch 0 (tok ∷ ts') (π₂ (π₂ z)) := by
        rcases htok_cases with rfl | rfl | rfl <;> simp [rpnBranch]
      refine ⟨?_, by simp [rpnStepV, hstop.1, hstop.2, hts, hbr]⟩
      simp only [rpnStepV, hstop.1, hstop.2, or_self, ↓reduceIte, hts, hbr]
      rcases htok_cases with rfl | rfl | rfl
      · simpa [rpnBranch] using htail
      · by_cases hs : π₂ (π₂ z) = 0 <;> simp [rpnBranch, hs]
        exact htail
      · by_cases hs : π₂ (π₂ z) = 0 ∨ sndIdx (π₂ (π₂ z)) = 0 <;> simp [rpnBranch, hs]
        exact htail

/-- For `0`-variable formulas (`arityHFS x = 0`), `evalFormulaHFS x a` equals `evalFormulaHFS x 0` for every `a`. -/
theorem evalFormulaHFS_arity_zero {x : V} (ha0 : arityHFS x = 0) (a : V) :
    evalFormulaHFS x a = evalFormulaHFS x 0 := by
  have htok := tokIter_tokens_lt (input x) (WordNormalization.length x)
  have hlt3 : ∀ i < len (rightTape (tokOut x)), (rightTape (tokOut x)).[i] < 3 := by
    intro i hi
    have h := htok i (by simpa [tokOut] using hi)
    change (rightTape (tokOut x)).[i] < arityHFS x + 3 at h
    simpa [ha0] using h
  have hrpn : rpnOut (tokOut x) a = rpnOut (tokOut x) 0 := by
    dsimp only [rpnOut]
    rw [(rpnIter_tokens_lt_three hlt3 a _).2]
  dsimp only [evalFormulaHFS]
  rw [hrpn]

/-- For `0`-variable formulas (`arityHFS x = 0`), `satWordDef` holds iff `evalFormulaHFS x 0 = 2`. -/
theorem satWordDef_of_arity_zero {x : V} (ha0 : arityHFS x = 0) :
    satWordDef.Evalb ![x] ↔ evalFormulaHFS x 0 = 2 := by
  rw [satWordDef_eval, ha0, exp_zero]
  constructor
  · rintro ⟨a, _, ha⟩
    rwa [evalFormulaHFS_arity_zero ha0 a] at ha
  · intro h2
    exact ⟨0, Arithmetic.zero_lt_one, h2⟩

/-! ### Arbitrary-Start Tokenizer (`tokFrom`) and Valid-Formula Header Laws -/

/-- `PR.Blueprint 2` iterating `tokStepDef` from arbitrary initial `(v₀, st₀)`. -/
def tokFromBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z v₀ st₀. !pairDef z v₀ st₀”
  succ := .mkSigma “u z i v₀ st₀. !tokStepDef u z”

/-- `PR.Construction` witnessing `tokFromBlueprint` in `V`. -/
noncomputable def tokFromConstruction : PR.Construction V tokFromBlueprint where
  zero := fun v => ⟪v 0, v 1⟫
  succ := fun _ _ z => tokStepV z
  zero_defined := .mk fun _ => by simp [tokFromBlueprint]
  succ_defined := .mk fun _ => by simp [tokFromBlueprint]

/-- Arbitrary-start tokenizer iteration `tokFrom v₀ st₀ t` in `V`. -/
noncomputable def tokFrom (v₀ st₀ t : V) : V := tokFromConstruction.result ![v₀, st₀] t
/-- `𝚺ᴬ₁` defining formula of `tokFrom` (argument order `t, v₀, st₀`). -/
def tokFromDef : 𝚺ᴬ₁.Semisentence 4 := tokFromBlueprint.resultDef
instance tokFrom_defined : 𝚺ᴬ₁-Function₃[V] (fun t v₀ st₀ => tokFrom v₀ st₀ t) via tokFromDef :=
  .mk fun _ => by simp [tokFromDef, tokFromConstruction.result_defined_iff]; rfl
/-- Reordered `𝚺ᴬ₁` defining formula of `tokFrom` (argument order `v₀, st₀, t`). -/
def tokFromOrderedDef : 𝚺ᴬ₁.Semisentence 4 := tokFromDef.rew (Rew.subst ![#0, #3, #1, #2])
instance tokFrom_ordered_defined : 𝚺ᴬ₁-Function₃[V] tokFrom via tokFromOrderedDef :=
  .mk fun _ => by simp [tokFromOrderedDef]
instance tokFrom_definable : 𝚺ᴬ₁-Function₃[V] tokFrom := tokFrom_ordered_defined.to_definable

instance tokStepV_defined : 𝚺ᴬ₁-Function₁[V] tokStepV via tokStepDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact tokStepDef_eval _ _
instance tokStepV_definable : 𝚺ᴬ₁-Function₁[V] tokStepV := tokStepV_defined.to_definable

instance tokNextState_defined : 𝚺ᴬ₁-Function₂[V] tokNextState via tokNextStateDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact tokNextStateDef_eval _ _ _
instance tokNextState_definable : 𝚺ᴬ₁-Function₂[V] tokNextState := tokNextState_defined.to_definable

private def HPred (Γ : SigmaPiDelta) {k : Nat} (P : (Fin k → V) → Prop) : Prop :=
  (Bounding.HierarchySymbol.mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable P
private def S1Fun {k : Nat} (f : (Fin k → V) → V) : Prop := 𝚺ᴬ₁.DefinableFunction f

section FastH
open Bounding.HierarchySymbol
variable {Γ : SigmaPiDelta} {k : Nat} {a b c d : (Fin k → V) → V} {R S : (Fin k → V) → Prop}
private theorem sf_proj (i : Fin k) : S1Fun (fun w : Fin k → V => w i) := DefinableFunction.var i
private theorem sf_const (c : V) : S1Fun (fun _ : Fin k → V => c) := DefinableFunction.const c
private theorem sf_add (ha : S1Fun a) (hb : S1Fun b) : S1Fun (fun v => a v + b v) := DefinableFunction₂.comp ha hb
private theorem sf_mul (ha : S1Fun a) (hb : S1Fun b) : S1Fun (fun v => a v * b v) := DefinableFunction₂.comp ha hb
private theorem sf_adj (ha : S1Fun a) (hb : S1Fun b) : S1Fun (fun v => a v ∷ b v) := DefinableFunction₂.comp ha hb
private theorem sf_pair (ha : S1Fun a) (hb : S1Fun b) : S1Fun (fun v => ⟪a v, b v⟫) := DefinableFunction₂.comp ha hb
private theorem sf_pi1 (ha : S1Fun a) : S1Fun (fun v => π₁ (a v)) := DefinableFunction₁.comp ha
private theorem sf_pi2 (ha : S1Fun a) : S1Fun (fun v => π₂ (a v)) := DefinableFunction₁.comp ha
private theorem sf_len (ha : S1Fun a) : S1Fun (fun v => len (a v)) := DefinableFunction₁.comp ha
private theorem sf_lbl (ha : S1Fun a) : S1Fun (fun v => label (a v)) := DefinableFunction₁.comp ha
private theorem sf_ltp (ha : S1Fun a) : S1Fun (fun v => leftTape (a v)) := DefinableFunction₁.comp ha
private theorem sf_hd (ha : S1Fun a) : S1Fun (fun v => head (a v)) := DefinableFunction₁.comp ha
private theorem sf_rtp (ha : S1Fun a) : S1Fun (fun v => rightTape (a v)) := DefinableFunction₁.comp ha
private theorem sf_state (ha : S1Fun a) (hb : S1Fun b) (hc : S1Fun c) (hd : S1Fun d) : S1Fun (fun v => state (a v) (b v) (c v) (d v)) := sf_pair ha (sf_pair hb (sf_pair hc hd))
private theorem sf_vapp (ha : S1Fun a) (hb : S1Fun b) : S1Fun (fun v => vecApp (a v) (b v)) := DefinableFunction₂.comp ha hb
private theorem sf_vrev (ha : S1Fun a) : S1Fun (fun v => vecRev (a v)) := DefinableFunction₁.comp ha
private theorem sf_titer (ha : S1Fun a) (hb : S1Fun b) : S1Fun (fun v => tokIter (a v) (b v)) := DefinableFunction₂.comp ha hb
private theorem sf_riter (ha : S1Fun a) (hb : S1Fun b) (hc : S1Fun c) : S1Fun (fun v => rpnIter (a v) (b v) (c v)) := DefinableFunction₃.comp ha hb hc
private theorem sf_tok (ha : S1Fun a) (hb : S1Fun b) (hc : S1Fun c) : S1Fun (fun v => tokFrom (a v) (b v) (c v)) := DefinableFunction₃.comp ha hb hc
private theorem sf_tnext (ha : S1Fun a) (hb : S1Fun b) : S1Fun (fun v => tokNextState (a v) (b v)) := DefinableFunction₂.comp ha hb
private theorem sf_rep (ha : S1Fun a) (hb : S1Fun b) (hc : S1Fun c) : S1Fun (fun v => repeatCons (a v) (b v) (c v)) := DefinableFunction₃.comp ha hb hc
private theorem sf_conc (ha : S1Fun a) (hb : S1Fun b) : S1Fun (fun v => concat (a v) (b v)) := DefinableFunction₂.comp ha hb
private theorem hp_and (hR : HPred Γ R) (hS : HPred Γ S) : HPred Γ (fun v => R v ∧ S v) := Definable.and hR hS
private theorem hp_or (hR : HPred Γ R) (hS : HPred Γ S) : HPred Γ (fun v => R v ∨ S v) := Definable.or hR hS
private theorem hp_imp (hR : HPred Γ.alt R) (hS : HPred Γ S) : HPred Γ (fun v => R v → S v) := Definable.imp hR hS
private theorem hp_not (hR : HPred Γ.alt R) : HPred Γ (fun v => ¬R v) := Definable.not hR
private theorem hp_all {P : (Fin k → V) → V → Prop} (hP : HPred 𝚷 fun w => P (w ·.succ) (w 0)) : HPred 𝚷 (fun v => ∀ x, P v x) := Definable.all hP
private theorem hp_exs {P : (Fin k → V) → V → Prop} (hP : HPred 𝚺 fun w => P (w ·.succ) (w 0)) : HPred 𝚺 (fun v => ∃ x, P v x) := Definable.exs hP
private theorem hp_const (p : Prop) : HPred Γ (fun _ : Fin k → V => p) := Definable.const
private theorem hp_eq (ha : S1Fun a) (hb : S1Fun b) : HPred Γ (fun v => a v = b v) := DefinableRel.comp (by definability) ha hb
private theorem hp_lt (ha : S1Fun a) (hb : S1Fun b) : HPred Γ (fun v => a v < b v) := DefinableRel.comp (by definability) ha hb
private theorem hp_le (ha : S1Fun a) (hb : S1Fun b) : HPred Γ (fun v => a v ≤ b v) := DefinableRel.comp (by definability) ha hb
private theorem hp_ne (ha : S1Fun a) (hb : S1Fun b) : HPred Γ (fun v => a v ≠ b v) := hp_not (hp_eq ha hb)
private theorem hp_bs (ha : S1Fun a) (hb : S1Fun b) : HPred Γ (fun v => BinarySymbols (a v) (b v)) :=
  DefinableRel.comp (by dsimp [DefinableRel, BinarySymbols]; definability) ha hb
end FastH


/-- Zero-step identity `tokFrom v₀ st₀ 0 = ⟪v₀, st₀⟫`. -/
@[simp] theorem tokFrom_zero (v₀ st₀ : V) : tokFrom v₀ st₀ 0 = ⟪v₀, st₀⟫ := by
  simp [tokFrom, tokFromConstruction]
/-- Successor-step identity `tokFrom v₀ st₀ (t + 1) = tokStepV (tokFrom v₀ st₀ t)`. -/
@[simp] theorem tokFrom_succ (v₀ st₀ t : V) : tokFrom v₀ st₀ (t + 1) = tokStepV (tokFrom v₀ st₀ t) := by
  simp [tokFrom, tokFromConstruction]

/-- `tokIter v₀ t` agrees with `tokFrom v₀ (state 0 0 0 0) t`. -/
theorem tokIter_eq_tokFrom (v₀ t : V) : tokIter v₀ t = tokFrom v₀ (state 0 0 0 0) t := by
  induction t using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => simp
  case succ t ih => simp [ih]

/-- Front-step unfolding `tokFrom (a ∷ v) st₀ (t + 1) = tokFrom v (tokNextState a st₀) t`. -/
theorem tokFrom_succ_front (a v st₀ t : V) :
    tokFrom (a ∷ v) st₀ (t + 1) = tokFrom v (tokNextState a st₀) t := by
  induction t using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => rw [tokFrom_succ, tokFrom_zero, tokFrom_zero]; simp [tokStepV]
  case succ t ih => rw [tokFrom_succ, ih, ← tokFrom_succ]

/-- After `len u` steps, `tokFrom u st₀ (len u)` has consumed the entire input tape (`π₁ = 0`). -/
theorem tokFrom_fst_nil (u : V) : ∀ st₀ : V, π₁ (tokFrom u st₀ (len u)) = 0 := by
  induction u using adjoin_ISigma1.pi1_succ_induction
  · definability
  case nil => intro st₀; simp
  case adjoin a u ih => intro st₀; rw [len_adjoin, tokFrom_succ_front]; exact ih _

/-- Composition of `tokFrom` across `vecApp u v`. -/
theorem tokFrom_vecApp (u v : V) :
    ∀ st₀ t : V, tokFrom (vecApp u v) st₀ (len u + t) = tokFrom v (π₂ (tokFrom u st₀ (len u))) t := by
  induction u using adjoin_ISigma1.pi1_succ_induction
  · change HPred 𝚷 _; fast_hp
  case nil => intro st₀ t; simp
  case adjoin a u ih =>
    intro st₀ t
    rw [vecApp_adjoin, len_adjoin, show len u + 1 + t = (len u + t) + 1 by ac_rfl,
      tokFrom_succ_front, tokFrom_succ_front]
    exact ih (tokNextState a st₀) t

/-- Error state `state 6 0 0 0` is absorbing under `tokFrom`. -/
theorem tokFrom_error (u t : V) : π₂ (tokFrom u (state 6 0 0 0) t) = state 6 0 0 0 := by
  induction t using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => simp
  case succ t ih =>
    rw [tokFrom_succ, tokStepV]
    by_cases hv : π₁ (tokFrom u (state 6 0 0 0) t) = 0 <;> simp [hv, ih, tokNextState]

private theorem tokNextState_body_inv {n sym st : V}
    (h : (1 ≤ label st ∧ label st ≤ 5 ∧ leftTape st = n) ∨ st = state 6 0 0 0) :
    (1 ≤ label (tokNextState sym st) ∧ label (tokNextState sym st) ≤ 5 ∧
      leftTape (tokNextState sym st) = n) ∨ tokNextState sym st = state 6 0 0 0 := by
  rcases h with ⟨hlo, hhi, hleft⟩ | rfl
  · have hp0 : label st ≠ 0 := ne_of_gt (lt_of_lt_of_le Arithmetic.zero_lt_one hlo)
    dsimp only [tokNextState]
    by_cases hp1 : label st = 1
    · by_cases hs : sym = 2 <;> simp [hp0, hp1, hs, hleft] <;> norm_num
    · by_cases hp2 : label st = 2
      · by_cases hs : sym = 2 <;> simp [hp0, hp1, hp2, hs, hleft]
      · by_cases hp3 : label st = 3
        · by_cases hs : sym = 2 <;> simp [hp0, hp1, hp2, hp3, hs, hleft] <;> norm_num
        · by_cases hp4 : label st = 4
          · by_cases hs : sym = 2 <;> simp [hp0, hp1, hp2, hp3, hp4, hs, hleft]
          · by_cases hp5 : label st = 5
            · by_cases hs : sym = 2
              · simp [hp0, hp1, hp2, hp3, hp4, hp5, hs, hleft]
              · by_cases hc : head st < n
                · simp [hp0, hp1, hp2, hp3, hp4, hp5, hs, hc, hleft]
                · simp [hp0, hp1, hp2, hp3, hp4, hp5, hs, hc, hleft]
            · simp [hp0, hp1, hp2, hp3, hp4, hp5]
  · right; simp [tokNextState]

private theorem tokFrom_body_arity (u st₀ n t : V)
    (h0 : (1 ≤ label st₀ ∧ label st₀ ≤ 5 ∧ leftTape st₀ = n) ∨ st₀ = state 6 0 0 0) :
    (1 ≤ label (π₂ (tokFrom u st₀ t)) ∧ label (π₂ (tokFrom u st₀ t)) ≤ 5 ∧
      leftTape (π₂ (tokFrom u st₀ t)) = n) ∨ π₂ (tokFrom u st₀ t) = state 6 0 0 0 := by
  induction t using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => simpa using h0
  case succ t ih =>
    rw [tokFrom_succ, tokStepV]
    by_cases hv : π₁ (tokFrom u st₀ t) = 0
    · simpa [hv] using ih
    · simp only [hv, ↓reduceIte, pi₂_pair]
      exact tokNextState_body_inv ih

private theorem tokFrom_phase0_arity_ge (u k t : V) :
    (label (π₂ (tokFrom u (state 0 k 0 0) t)) = 0 ∧ k ≤ leftTape (π₂ (tokFrom u (state 0 k 0 0) t))) ∨
    (1 ≤ label (π₂ (tokFrom u (state 0 k 0 0) t)) ∧ label (π₂ (tokFrom u (state 0 k 0 0) t)) ≤ 5 ∧
      k ≤ leftTape (π₂ (tokFrom u (state 0 k 0 0) t))) ∨
    π₂ (tokFrom u (state 0 k 0 0) t) = state 6 0 0 0 := by
  induction t using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => left; simp
  case succ t ih =>
    rw [tokFrom_succ, tokStepV]
    by_cases hv : π₁ (tokFrom u (state 0 k 0 0) t) = 0
    · simpa [hv] using ih
    · simp only [hv, ↓reduceIte, pi₂_pair]
      set st := π₂ (tokFrom u (state 0 k 0 0) t)
      set sym := fstIdx (π₁ (tokFrom u (state 0 k 0 0) t))
      rcases ih with ⟨hp0, hle⟩ | ⟨hlo, hhi, hle⟩ | herr
      · by_cases hs : sym = 2
        · left; simp [tokNextState, hp0, hs, le_trans hle le_self_add]
        · right; left; simp [tokNextState, hp0, hs, hle]
      · rcases tokNextState_body_inv (n := leftTape st) (sym := sym) (Or.inl ⟨hlo, hhi, rfl⟩) with
          ⟨hlo', hhi', hleft'⟩ | herr'
        · right; left; exact ⟨hlo', hhi', hleft' ▸ hle⟩
        · right; right; exact herr'
      · right; right; rw [herr]; simp [tokNextState]

/-- Any valid formula (`evalFormulaHFS x 0 ≠ 0`) terminates `tokOut x` in accepting label `1`. -/
theorem label_tokOut_of_eval_ne_zero {x : V} (h : evalFormulaHFS x 0 ≠ 0) :
    label (tokOut x) = 1 := by
  classical
  dsimp only [evalFormulaHFS] at h
  split_ifs at h with hc
  · exact hc.1
  · exact absurd rfl h

/-- Any valid formula (`evalFormulaHFS x 0 ≠ 0`) has positive normalized word length (`≥ 1`). -/
theorem valid_length_pos {x : V} (h : evalFormulaHFS x 0 ≠ 0) :
    1 ≤ WordNormalization.length x := by
  have hlbl := label_tokOut_of_eval_ne_zero h
  by_contra hlt
  have h0 : WordNormalization.length x = 0 := by
    simpa using lt_one_iff_eq_zero.mp (lt_of_not_ge hlt)
  rw [tokOut, h0, tokIter_zero, pi₂_pair, state_label] at hlbl
  exact zero_ne_one hlbl

/-- For a valid formula, `arityHFS x = 0` iff `fstIdx (input x) = 1` and `arityHFS x ≥ 1` iff `fstIdx (input x) = 2`. -/
theorem valid_arity_iff_fstIdx {x : V} (h : evalFormulaHFS x 0 ≠ 0) :
    (arityHFS x = 0 ↔ fstIdx (input x) = 1) ∧
    (1 ≤ arityHFS x ↔ fstIdx (input x) = 2) := by
  have hlbl := label_tokOut_of_eval_ne_zero h
  have hpos := valid_length_pos h
  have hw := input_binarySymbols x
  rcases nil_or_adjoin (input x) with hnil | ⟨sym0, tl, heq⟩
  · have : WordNormalization.length x = 0 := by simpa [hnil] using hw.1.symm
    rw [this] at hpos; norm_num at hpos
  have hsym0 : sym0 = 1 ∨ sym0 = 2 := by
    simpa [heq] using hw.2 0 (lt_of_lt_of_le Arithmetic.zero_lt_one hpos)
  have htok : tokOut x = π₂ (tokFrom tl (tokNextState sym0 (state 0 0 0 0)) (len tl)) := by
    have hl : WordNormalization.length x = len tl + 1 := by simpa [heq] using hw.1.symm
    rw [tokOut, tokIter_eq_tokFrom, heq, hl, tokFrom_succ_front]
  have h6 : (6 : V) ≠ 1 := by norm_num
  rcases hsym0 with rfl | rfl
  · have hst0 : tokNextState (1 : V) (state 0 0 0 0) = state 1 0 0 0 := by
      simp [tokNextState]
    rw [hst0] at htok
    have hbody := tokFrom_body_arity tl (state 1 0 0 0) 0 (len tl)
      (Or.inl ⟨by simp, by norm_num, by simp⟩)
    rw [← htok] at hbody
    have ha0 : arityHFS x = 0 := by
      rcases hbody with ⟨_, _, hleft⟩ | herr
      · exact hleft
      · rw [herr, state_label] at hlbl; exact absurd hlbl h6
    have h12 : (1 : V) ≠ 2 := by norm_num
    have hnle : ¬(1 ≤ arityHFS x) := by rw [ha0]; norm_num
    simp [heq, ha0, h12, hnle]
  · have hst0 : tokNextState (2 : V) (state 0 0 0 0) = state 0 1 0 0 := by
      simp [tokNextState]
    rw [hst0] at htok
    have hge := tokFrom_phase0_arity_ge tl 1 (len tl)
    rw [← htok] at hge
    have ha1 : 1 ≤ arityHFS x := by
      rcases hge with ⟨hp0, _⟩ | ⟨_, _, hle⟩ | herr
      · rw [hp0] at hlbl; exact absurd hlbl zero_ne_one
      · exact hle
      · rw [herr, state_label] at hlbl; exact absurd hlbl h6
    have hne0 : arityHFS x ≠ 0 := ne_of_gt (lt_of_lt_of_le Arithmetic.zero_lt_one ha1)
    have h21 : (2 : V) ≠ 1 := by norm_num
    simp [heq, ha1, hne0, h21]

/-! ### Arbitrary-Start RPN Evaluator (`rpnFrom`, `rpnEval`) and Assignment Lifting -/

instance rpnStepV_defined : 𝚺ᴬ₁-Function₂[V] rpnStepV via rpnStepDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact rpnStepDef_eval _ _ _
instance rpnStepV_definable : 𝚺ᴬ₁-Function₂[V] rpnStepV := rpnStepV_defined.to_definable

/-- `PR.Blueprint 3` iterating `rpnStepDef` from arbitrary initial `(rev₀, a, r₀)`. -/
def rpnFromBlueprint : PR.Blueprint 3 where
  zero := .mkSigma “z rev₀ a r₀. !pairDef z rev₀ r₀”
  succ := .mkSigma “u z i rev₀ a r₀. !rpnStepDef u a z”

/-- `PR.Construction` witnessing `rpnFromBlueprint` in `V`. -/
noncomputable def rpnFromConstruction : PR.Construction V rpnFromBlueprint where
  zero := fun v => ⟪v 0, v 2⟫
  succ := fun v _ z => rpnStepV (v 1) z
  zero_defined := .mk fun _ => by simp [rpnFromBlueprint]
  succ_defined := .mk fun _ => by simp [rpnFromBlueprint]

/-- Arbitrary-start RPN evaluator iteration `rpnFrom rev₀ a r₀ t` in `V`. -/
noncomputable def rpnFrom (rev₀ a r₀ t : V) : V := rpnFromConstruction.result ![rev₀, a, r₀] t
/-- `𝚺ᴬ₁` defining formula of `rpnFrom` (argument order `t, rev₀, a, r₀`). -/
def rpnFromDef : 𝚺ᴬ₁.Semisentence 5 := rpnFromBlueprint.resultDef
instance rpnFrom_defined : 𝚺ᴬ₁-Function₄[V] (fun t rev₀ a r₀ => rpnFrom rev₀ a r₀ t) via rpnFromDef :=
  .mk fun _ => by simp [rpnFromDef, rpnFromConstruction.result_defined_iff]; rfl
/-- Reordered `𝚺ᴬ₁` defining formula of `rpnFrom` (argument order `rev₀, a, r₀, t`). -/
def rpnFromOrderedDef : 𝚺ᴬ₁.Semisentence 5 := rpnFromDef.rew (Rew.subst ![#0, #4, #1, #2, #3])
instance rpnFrom_ordered_defined : 𝚺ᴬ₁-Function₄[V] rpnFrom via rpnFromOrderedDef :=
  .mk fun _ => by simp [rpnFromOrderedDef]
instance rpnFrom_definable : 𝚺ᴬ₁-Function₄[V] rpnFrom := rpnFrom_ordered_defined.to_definable
private theorem sf_rpns {k} {a b : (Fin k → V) → V} (ha : S1Fun a) (hb : S1Fun b) : S1Fun (fun v => rpnStepV (a v) (b v)) := Bounding.HierarchySymbol.DefinableFunction₂.comp ha hb
private theorem sf_rpnf {k} {a b c d : (Fin k → V) → V} (ha : S1Fun a) (hb : S1Fun b) (hc : S1Fun c) (hd : S1Fun d) : S1Fun (fun v => rpnFrom (a v) (b v) (c v) (d v)) := Bounding.HierarchySymbol.DefinableFunction₄.comp ha hb hc hd

/-- Zero-step identity `rpnFrom rev₀ a r₀ 0 = ⟪rev₀, r₀⟫`. -/
@[simp] theorem rpnFrom_zero (rev₀ a r₀ : V) : rpnFrom rev₀ a r₀ 0 = ⟪rev₀, r₀⟫ := by
  simp [rpnFrom, rpnFromConstruction]
/-- Successor-step identity `rpnFrom rev₀ a r₀ (t + 1) = rpnStepV a (rpnFrom rev₀ a r₀ t)`. -/
@[simp] theorem rpnFrom_succ (rev₀ a r₀ t : V) :
    rpnFrom rev₀ a r₀ (t + 1) = rpnStepV a (rpnFrom rev₀ a r₀ t) := by
  simp [rpnFrom, rpnFromConstruction]

/-- `rpnIter rev₀ a t` agrees with `rpnFrom rev₀ a ⟪1, 0⟫ t`. -/
theorem rpnIter_eq_rpnFrom (rev₀ a t : V) : rpnIter rev₀ a t = rpnFrom rev₀ a ⟪1, 0⟫ t := by
  induction t using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => simp
  case succ t ih => simp [ih]

/-- Front-step unfolding of `rpnFrom rev₀ a r₀ (t + 1)`. -/
theorem rpnFrom_step_front (rev₀ a r₀ t : V) :
    rpnFrom rev₀ a r₀ (t + 1) =
      rpnFrom (π₁ (rpnStepV a ⟪rev₀, r₀⟫)) a (π₂ (rpnStepV a ⟪rev₀, r₀⟫)) t := by
  induction t using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => rw [rpnFrom_succ, rpnFrom_zero, rpnFrom_zero]; simp
  case succ t ih => rw [rpnFrom_succ, ih, ← rpnFrom_succ]

/-- Error flag `0` (`⟪0, s⟫`) is absorbing under `rpnFrom`. -/
theorem rpnFrom_zero_ok (u a s t : V) : π₂ (rpnFrom u a ⟪0, s⟫ t) = ⟪0, s⟫ := by
  induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ t ih =>
    rw [rpnFrom_succ, rpnStepV]
    have h0 : π₁ (π₂ (rpnFrom u a ⟪0, s⟫ t)) = 0 := by rw [ih]; simp
    simp [h0, ih]

/-- Full RPN evaluation of token stream `ts` under bitset assignment `a` from state `r₀`. -/
noncomputable def rpnEval (ts a r₀ : V) : V := π₂ (rpnFrom ts a r₀ (len ts))
instance rpnEval_definable : 𝚺ᴬ₁-Function₃[V] rpnEval := by unfold rpnEval; definability

/-- Empty token stream leaves RPN state `r₀` unchanged. -/
@[simp] theorem rpnEval_nil (a r₀ : V) : rpnEval 0 a r₀ = r₀ := by simp [rpnEval]
/-- Error state `⟪0, s⟫` is absorbing under `rpnEval`. -/
@[simp] theorem rpnEval_zero_ok (ts a s : V) : rpnEval ts a ⟪0, s⟫ = ⟪0, s⟫ :=
  rpnFrom_zero_ok ts a s (len ts)

/-- `rpnOut st a` equals `rpnEval (rightTape st) a ⟪1, 0⟫`. -/
theorem rpnOut_eq_rpnEval (st a : V) : rpnOut st a = rpnEval (rightTape st) a ⟪1, 0⟫ := by
  rw [rpnOut, rpnIter_eq_rpnFrom, rpnEval]

/-- Single-token unfolding of `rpnEval (tok ∷ ts) a ⟪1, stk⟫` via `rpnBranch`. -/
theorem rpnEval_adjoin_ok (tok ts a stk : V) :
    rpnEval (tok ∷ ts) a ⟪1, stk⟫ =
      π₂ (rpnFrom (π₁ (rpnBranch a (tok ∷ ts) stk)) a (π₂ (rpnBranch a (tok ∷ ts) stk)) (len ts)) := by
  rw [rpnEval, len_adjoin, rpnFrom_step_front]
  simp [rpnStepV]

/-- Token `0` (`.falsum`) pushes `0` onto the RPN stack. -/
@[simp] theorem rpnEval_tok0 (ts a stk : V) :
    rpnEval (0 ∷ ts) a ⟪1, stk⟫ = rpnEval ts a ⟪1, 0 ∷ stk⟫ := by
  rw [rpnEval_adjoin_ok]; simp [rpnBranch, rpnEval]

/-- Token `1` (`.neg`) negates the top bit of the RPN stack (or errors on empty stack). -/
theorem rpnEval_tok1 (ts a stk : V) :
    rpnEval (1 ∷ ts) a ⟪1, stk⟫ =
      if stk = 0 then ⟪0, 0⟫ else rpnEval ts a ⟪1, (1 - fstIdx stk) ∷ sndIdx stk⟫ := by
  rw [rpnEval_adjoin_ok]
  by_cases hs : stk = 0 <;> simp [rpnBranch, hs, rpnFrom_zero_ok, rpnEval]

/-- Token `2` (`.conj`) multiplies the top two stack bits (or errors if `< 2` bits). -/
theorem rpnEval_tok2 (ts a stk : V) :
    rpnEval (2 ∷ ts) a ⟪1, stk⟫ =
      if stk = 0 ∨ sndIdx stk = 0 then ⟪0, 0⟫
      else rpnEval ts a ⟪1, (fstIdx stk * fstIdx (sndIdx stk)) ∷ sndIdx (sndIdx stk)⟫ := by
  rw [rpnEval_adjoin_ok]
  by_cases hs : stk = 0 ∨ sndIdx stk = 0 <;> simp [rpnBranch, hs, rpnFrom_zero_ok, rpnEval]

/-- Variable token `k + 3` pushes `rpnBit a (k + 3)` onto the RPN stack. -/
theorem rpnEval_tokVar (k ts a stk : V) :
    rpnEval ((k + 3) ∷ ts) a ⟪1, stk⟫ = rpnEval ts a ⟪1, rpnBit a (k + 3) ∷ stk⟫ := by
  have h0 : k + 3 ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : V) < 3) le_add_self)
  have h1 : k + 3 ≠ 1 := ne_of_gt (lt_of_lt_of_le (by norm_num : (1 : V) < 3) le_add_self)
  have h2 : k + 3 ≠ 2 := ne_of_gt (lt_of_lt_of_le (by norm_num : (2 : V) < 3) le_add_self)
  rw [rpnEval_adjoin_ok]
  simp [rpnBranch, h0, h1, h2, rpnEval]

/-- Prepend Boolean `bit` as variable `0` onto bitset assignment `a'` (`2 * a' + bit`). -/
def liftAssign (bit : Bool) (a' : V) : V :=
  if bit then 2 * a' + 1 else 2 * a'

instance liftAssign_definable (bit : Bool) : 𝚺ᴬ₁-Function₁[V] (liftAssign bit) := by
  unfold liftAssign; cases bit <;> simp only [↓reduceIte, Bool.false_eq_true] <;> definability

/-- Bit `0` of `liftAssign bit a'` is set iff `bit = true`. -/
@[simp] theorem zero_mem_liftAssign (bit : Bool) (a' : V) :
    (0 : V) ∈ liftAssign bit a' ↔ bit = true := by
  cases bit <;> simp [liftAssign]

/-- Bit `j + 1` of `liftAssign bit a'` is set iff bit `j` of `a'` is set. -/
@[simp] theorem succ_mem_liftAssign (bit : Bool) (j a' : V) :
    j + 1 ∈ liftAssign bit a' ↔ j ∈ a' := by
  cases bit <;> simp [liftAssign]

/-- If `a' < 2^m`, then `liftAssign bit a' < 2^(m + 1)`. -/
theorem liftAssign_lt_exp (bit : Bool) {m a' : V} (ha' : a' < Exp.exp m) :
    liftAssign bit a' < Exp.exp (m + 1) := by
  rw [lt_exp_iff] at ha' ⊢
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · simp
  · exact add_lt_add_of_lt_of_le (ha' j ((succ_mem_liftAssign bit j a').mp hi)) (le_refl 1)

/-- If `a < 2^(m + 1)`, then `a / 2 < 2^m`. -/
theorem div_two_lt_exp {m a : V} (ha : a < Exp.exp (m + 1)) :
    a / 2 < Exp.exp m := by
  rw [lt_exp_iff] at ha ⊢
  intro j hj
  have hj1 := ha (j + 1) (succ_mem_iff_mem_div_two.mpr hj)
  simpa using hj1

/-- Decomposing any `a : V` into bit `0` and `a / 2` recovers `a` via `liftAssign`. -/
theorem liftAssign_div_two (a : V) :
    haveI := Classical.propDecidable ((0 : V) ∈ a)
    liftAssign (decide ((0 : V) ∈ a)) (a / 2) = a := by
  classical
  apply mem_ext; intro i
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · by_cases h0 : (0 : V) ∈ a <;> simp [liftAssign, h0]
  · by_cases h0 : (0 : V) ∈ a <;> simp [liftAssign, h0, ← succ_mem_iff_mem_div_two]

/-- Evaluating variable `0` (token `3`) under `liftAssign bit a'` returns `bit`. -/
theorem rpnBit_liftAssign_three (bit : Bool) (a' : V) :
    rpnBit (liftAssign bit a') 3 = if bit then 1 else 0 := by
  classical
  dsimp only [rpnBit]
  have hiff : (∃ idx ≤ (3 : V), (3 : V) = idx + 3 ∧ idx ∈ liftAssign bit a') ↔ bit = true := by
    constructor
    · rintro ⟨idx, _, h3, hmem⟩
      have h0 : idx = 0 := by simpa using h3.symm
      subst h0; exact (zero_mem_liftAssign bit a').mp hmem
    · intro hb
      exact ⟨0, by norm_num, by simp, (zero_mem_liftAssign bit a').mpr hb⟩
  cases bit <;> simp [hiff]

/-- Evaluating variable `c' + 1` under `liftAssign bit a'` equals evaluating variable `c'` under `a'`. -/
theorem rpnBit_liftAssign_shift (bit : Bool) (c' a' : V) :
    rpnBit (liftAssign bit a') (c' + 1 + 3) = rpnBit a' (c' + 3) := by
  classical
  dsimp only [rpnBit]
  have hL : (∃ idx ≤ c' + 1 + 3, c' + 1 + 3 = idx + 3 ∧ idx ∈ liftAssign bit a') ↔ c' ∈ a' := by
    constructor
    · rintro ⟨idx, _, heq, hmem⟩
      obtain rfl : idx = c' + 1 := add_right_cancel heq.symm
      exact (succ_mem_liftAssign bit c' a').mp hmem
    · intro hc
      exact ⟨c' + 1, le_self_add, rfl, (succ_mem_liftAssign bit c' a').mpr hc⟩
  have hR : (∃ idx ≤ c' + 3, c' + 3 = idx + 3 ∧ idx ∈ a') ↔ c' ∈ a' := by
    constructor
    · rintro ⟨idx, _, heq, hmem⟩
      obtain rfl : idx = c' := add_right_cancel heq.symm
      exact hmem
    · intro hc
      exact ⟨c', le_self_add, rfl, hc⟩
  by_cases hc : c' ∈ a' <;> simp [hL, hR, hc]

/-! ### Section 2B: Streaming Formula Restriction (`restrictVecV`) and Self-Reduction Law -/

/-- Tokenizer state reached after feeding reversed cons-vector `u` starting from `state 0 0 0 0`. -/
noncomputable def tokVec (u : V) : V := π₂ (tokFrom (vecRev u) (state 0 0 0 0) (len u))
instance tokVec_definable : 𝚺ᴬ₁-Function₁[V] tokVec := by unfold tokVec; definability

/-- `tokVec 0 = state 0 0 0 0`. -/
@[simp] theorem tokVec_nil : tokVec (0 : V) = state 0 0 0 0 := by simp [tokVec]

/-- Cons unfolding `tokVec (s ∷ u) = tokNextState s (tokVec u)`. -/
@[simp] theorem tokVec_adjoin (s u : V) : tokVec (s ∷ u) = tokNextState s (tokVec u) := by
  dsimp only [tokVec]
  rw [vecRev_adjoin, ← vecApp_singleton, len_adjoin]
  have h := tokFrom_vecApp (vecRev u) ?[s] (state 0 0 0 0) 1
  rw [len_vecRev] at h
  rw [h, show (1 : V) = 0 + 1 by simp, tokFrom_succ_front, tokFrom_zero, pi₂_pair]

/-- `𝚺ᴬ₁` helper prepending `[1, 2]` onto `out`. -/
def push12Def : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “u out. ∃ t1, !adjoinDef t1 2 out ∧ !adjoinDef u 1 t1”
@[simp] private theorem push12Def_eval (u out : V) :
    push12Def.val.Evalb ![u, out] ↔ u = 1 ∷ 2 ∷ out := by simp [push12Def]

/-- `𝚺ᴬ₁` helper prepending `[2, 2, 2]` onto `out`. -/
def push222Def : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “u out. ∃ t1 t2, !adjoinDef t1 2 out ∧ !adjoinDef t2 2 t1 ∧ !adjoinDef u 2 t2”
@[simp] private theorem push222Def_eval (u out : V) :
    push222Def.val.Evalb ![u, out] ↔ u = 2 ∷ 2 ∷ 2 ∷ out := by simp [push222Def]

/-- Output emitted by `restNext` for `.var 0` under `bit` (`[1, 1]` for `false`, `[1, 1, 2, 1]` reversed for `true`). -/
noncomputable def var0Out (bit : Bool) (out : V) : V :=
  if bit then 1 ∷ 1 ∷ 2 ∷ 1 ∷ out else 1 ∷ 1 ∷ out

/-- `𝚺ᴬ₁` defining formula for `var0Out bit`. -/
def var0OutDef (bit : Bool) : 𝚺ᴬ₁.Semisentence 2 :=
  if bit then
    .mkSigma “u out. ∃ t1 t2 t3, !adjoinDef t1 1 out ∧ !adjoinDef t2 2 t1 ∧
      !adjoinDef t3 1 t2 ∧ !adjoinDef u 1 t3”
  else
    .mkSigma “u out. ∃ t1, !adjoinDef t1 1 out ∧ !adjoinDef u 1 t1”

@[simp] private theorem var0OutDef_eval (bit : Bool) (u out : V) :
    (var0OutDef bit).val.Evalb ![u, out] ↔ u = var0Out bit out := by
  cases bit <;> simp [var0OutDef, var0Out]

/-- Single-symbol state transition of the internal streaming restriction transducer `restrictVecV`. -/
noncomputable def restNext (bit : Bool) (sym st : V) : V :=
  let rph := π₁ st; let out := π₂ st
  if rph = 0 then
    if sym = 2 then ⟪0, 2 ∷ out⟫ else ⟪1, 1 ∷ out⟫
  else if rph = 1 then
    if sym = 2 then ⟪3, out⟫ else ⟪2, 1 ∷ out⟫
  else if rph = 2 then
    if sym = 2 then ⟪1, 2 ∷ out⟫ else ⟪1, 1 ∷ out⟫
  else if rph = 3 then
    if sym = 2 then ⟪4, out⟫ else ⟪1, 1 ∷ 2 ∷ out⟫
  else if rph = 4 then
    if sym = 2 then ⟪5, out⟫ else ⟪7, out⟫
  else if rph = 5 then
    if sym = 2 then ⟪6, 2 ∷ 2 ∷ 2 ∷ out⟫ else ⟪1, var0Out bit out⟫
  else if rph = 6 then
    if sym = 2 then ⟪6, 2 ∷ out⟫ else ⟪1, 1 ∷ out⟫
  else ⟪7, out⟫

/-- `𝚺ᴬ₁` formula for unary-copying phases (`rph = 0` or `6`) of `restNext`. -/
def restPhUnaryDef (stay : Nat) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “st' sym out. (sym = 2 ∧ ∃ o', !adjoinDef o' 2 out ∧ !pairDef st' ↑stay o') ∨
    (sym ≠ 2 ∧ ∃ o', !adjoinDef o' 1 out ∧ !pairDef st' 1 o')”

@[simp] private theorem restPhUnaryDef_eval (stay : Nat) (st' sym out : V) :
    (restPhUnaryDef stay).val.Evalb ![st', sym, out] ↔
      st' = (if sym = 2 then ⟪(stay : V), 2 ∷ out⟫ else ⟪1, 1 ∷ out⟫) := by
  by_cases hs : sym = 2 <;> simp [restPhUnaryDef, hs, numeral_eq_natCast]

/-- `𝚺ᴬ₁` formula for body-dispatch phase `1` of `restNext`. -/
def restPh1Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “st' sym out. (sym = 2 ∧ !pairDef st' 3 out) ∨
    (sym ≠ 2 ∧ ∃ o', !adjoinDef o' 1 out ∧ !pairDef st' 2 o')”

@[simp] private theorem restPh1Def_eval (st' sym out : V) :
    restPh1Def.val.Evalb ![st', sym, out] ↔
      st' = (if sym = 2 then ⟪3, out⟫ else ⟪2, 1 ∷ out⟫) := by
  by_cases hs : sym = 2 <;> simp [restPh1Def, hs, numeral_eq_natCast]

/-- `𝚺ᴬ₁` formula for `2`-prefix phase `3` of `restNext`. -/
def restPh3Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “st' sym out. (sym = 2 ∧ !pairDef st' 4 out) ∨
    (sym ≠ 2 ∧ ∃ o', !push12Def o' out ∧ !pairDef st' 1 o')”

@[simp] private theorem restPh3Def_eval (st' sym out : V) :
    restPh3Def.val.Evalb ![st', sym, out] ↔
      st' = (if sym = 2 then ⟪4, out⟫ else ⟪1, 1 ∷ 2 ∷ out⟫) := by
  by_cases hs : sym = 2 <;> simp [restPh3Def, hs, numeral_eq_natCast]

/-- `𝚺ᴬ₁` formula for `2, 2`-prefix phase `4` of `restNext`. -/
def restPh4Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “st' sym out. (sym = 2 ∧ !pairDef st' 5 out) ∨ (sym ≠ 2 ∧ !pairDef st' 7 out)”

@[simp] private theorem restPh4Def_eval (st' sym out : V) :
    restPh4Def.val.Evalb ![st', sym, out] ↔
      st' = (if sym = 2 then ⟪5, out⟫ else ⟪7, out⟫) := by
  by_cases hs : sym = 2 <;> simp [restPh4Def, hs, numeral_eq_natCast]

/-- `𝚺ᴬ₁` formula for `.var`-header phase `5` of `restNext`. -/
def restPh5Def (bit : Bool) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “st' sym out. (sym = 2 ∧ ∃ o', !push222Def o' out ∧ !pairDef st' 6 o') ∨
    (sym ≠ 2 ∧ ∃ o', !(var0OutDef bit) o' out ∧ !pairDef st' 1 o')”

@[simp] private theorem restPh5Def_eval (bit : Bool) (st' sym out : V) :
    (restPh5Def bit).val.Evalb ![st', sym, out] ↔
      st' = (if sym = 2 then ⟪6, 2 ∷ 2 ∷ 2 ∷ out⟫ else ⟪1, var0Out bit out⟫) := by
  by_cases hs : sym = 2 <;> simp [restPh5Def, hs, numeral_eq_natCast]

/-- Complete `𝚺ᴬ₁` defining formula for `restNext bit`. -/
def restNextDef (bit : Bool) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “st' sym st. ∃ rph out, !pi₁Def rph st ∧ !pi₂Def out st ∧
    ((rph = 0 ∧ !(restPhUnaryDef 0) st' sym out) ∨
     (rph = 1 ∧ !restPh1Def st' sym out) ∨
     (rph = 2 ∧ !(restPhUnaryDef 1) st' sym out) ∨
     (rph = 3 ∧ !restPh3Def st' sym out) ∨
     (rph = 4 ∧ !restPh4Def st' sym out) ∨
     (rph = 5 ∧ !(restPh5Def bit) st' sym out) ∨
     (rph = 6 ∧ !(restPhUnaryDef 6) st' sym out) ∨
     (¬(rph = 0 ∨ rph = 1 ∨ rph = 2 ∨ rph = 3 ∨ rph = 4 ∨ rph = 5 ∨ rph = 6) ∧
       !pairDef st' 7 out))”

/-- Evaluation equivalence for `restNextDef bit` in `V`. -/
@[simp] theorem restNextDef_eval (bit : Bool) (st' sym st : V) :
    (restNextDef bit).val.Evalb ![st', sym, st] ↔ st' = restNext bit sym st := by
  simp [restNextDef, restNext, numeral_eq_natCast]
  generalize π₁ st = rph; generalize π₂ st = out
  by_cases hs : sym = 2 <;> simp only [hs, ↓reduceIte] <;> split_ifs <;> simp [*]

/-- Single step of the streaming restriction transducer consuming the head of `π₁ z`. -/
noncomputable def restStepV (bit : Bool) (z : V) : V :=
  if π₁ z = 0 then z else ⟪sndIdx (π₁ z), restNext bit (fstIdx (π₁ z)) (π₂ z)⟫

/-- `𝚺ᴬ₁` defining formula for `restStepV bit`. -/
def restStepDef (bit : Bool) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “u z. ∃ v st, !pi₁Def v z ∧ !pi₂Def st z ∧
    ((v = 0 ∧ u = z) ∨
     (v ≠ 0 ∧ ∃ sym v' st', !fstIdxDef sym v ∧ !sndIdxDef v' v ∧
       !(restNextDef bit) st' sym st ∧ !pairDef u v' st'))”

/-- Evaluation equivalence for `restStepDef bit` in `V`. -/
@[simp] theorem restStepDef_eval (bit : Bool) (u z : V) :
    (restStepDef bit).val.Evalb ![u, z] ↔ u = restStepV bit z := by
  by_cases hv : π₁ z = 0 <;> simp [restStepDef, restStepV, hv]

instance restStepV_defined (bit : Bool) : 𝚺ᴬ₁-Function₁[V] (restStepV bit) via restStepDef bit :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact restStepDef_eval bit _ _
instance restStepV_definable (bit : Bool) : 𝚺ᴬ₁-Function₁[V] (restStepV bit) :=
  (restStepV_defined bit).to_definable

instance restNext_defined (bit : Bool) : 𝚺ᴬ₁-Function₂[V] (restNext bit) via restNextDef bit :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact restNextDef_eval bit _ _ _
instance restNext_definable (bit : Bool) : 𝚺ᴬ₁-Function₂[V] (restNext bit) :=
  (restNext_defined bit).to_definable

/-- `PR.Blueprint 2` iterating `restStepDef bit` from `(v₀, st₀)`. -/
def restFromBlueprint (bit : Bool) : PR.Blueprint 2 where
  zero := .mkSigma “z v₀ st₀. !pairDef z v₀ st₀”
  succ := .mkSigma “u z i v₀ st₀. !(restStepDef bit) u z”

/-- `PR.Construction` witnessing `restFromBlueprint bit` in `V`. -/
noncomputable def restFromConstruction (bit : Bool) : PR.Construction V (restFromBlueprint bit) where
  zero := fun v => ⟪v 0, v 1⟫
  succ := fun _ _ z => restStepV bit z
  zero_defined := .mk fun _ => by simp [restFromBlueprint]
  succ_defined := .mk fun _ => by simp [restFromBlueprint]

/-- `t`-step iteration of the streaming restriction transducer `restStepV bit`. -/
noncomputable def restFrom (bit : Bool) (v₀ st₀ t : V) : V :=
  (restFromConstruction bit).result ![v₀, st₀] t
/-- `𝚺ᴬ₁` defining formula of `restFrom bit` (argument order `t, v₀, st₀`). -/
def restFromDef (bit : Bool) : 𝚺ᴬ₁.Semisentence 4 := (restFromBlueprint bit).resultDef
instance restFrom_defined (bit : Bool) :
    𝚺ᴬ₁-Function₃[V] (fun t v₀ st₀ => restFrom bit v₀ st₀ t) via restFromDef bit :=
  .mk fun _ => by simp [restFromDef, (restFromConstruction bit).result_defined_iff]; rfl
/-- Reordered `𝚺ᴬ₁` defining formula of `restFrom bit` (argument order `v₀, st₀, t`). -/
def restFromOrderedDef (bit : Bool) : 𝚺ᴬ₁.Semisentence 4 :=
  (restFromDef bit).rew (Rew.subst ![#0, #3, #1, #2])
instance restFrom_ordered_defined (bit : Bool) :
    𝚺ᴬ₁-Function₃[V] (restFrom bit) via restFromOrderedDef bit :=
  .mk fun _ => by simp [restFromOrderedDef]
instance restFrom_definable (bit : Bool) : 𝚺ᴬ₁-Function₃[V] (restFrom bit) :=
  (restFrom_ordered_defined bit).to_definable
private theorem sf_rpne {k} {a b c : (Fin k → V) → V} (ha : S1Fun a) (hb : S1Fun b) (hc : S1Fun c) : S1Fun (fun v => rpnEval (a v) (b v) (c v)) := Bounding.HierarchySymbol.DefinableFunction₃.comp ha hb hc
private theorem sf_la {k} (bit : Bool) {a : (Fin k → V) → V} (ha : S1Fun a) : S1Fun (fun v => liftAssign bit (a v)) := Bounding.HierarchySymbol.DefinableFunction₁.comp ha
private theorem sf_tvec {k} {a : (Fin k → V) → V} (ha : S1Fun a) : S1Fun (fun v => tokVec (a v)) := Bounding.HierarchySymbol.DefinableFunction₁.comp ha
private theorem sf_rn {k} (bit : Bool) {a b : (Fin k → V) → V} (ha : S1Fun a) (hb : S1Fun b) : S1Fun (fun v => restNext bit (a v) (b v)) := Bounding.HierarchySymbol.DefinableFunction₂.comp ha hb
private theorem sf_rf {k} (bit : Bool) {a b c : (Fin k → V) → V} (ha : S1Fun a) (hb : S1Fun b) (hc : S1Fun c) : S1Fun (fun v => restFrom bit (a v) (b v) (c v)) := Bounding.HierarchySymbol.DefinableFunction₃.comp ha hb hc

/-- Zero-step identity `restFrom bit v₀ st₀ 0 = ⟪v₀, st₀⟫`. -/
@[simp] theorem restFrom_zero (bit : Bool) (v₀ st₀ : V) :
    restFrom bit v₀ st₀ 0 = ⟪v₀, st₀⟫ := by simp [restFrom, restFromConstruction]
/-- Successor-step identity for `restFrom bit`. -/
@[simp] theorem restFrom_succ (bit : Bool) (v₀ st₀ t : V) :
    restFrom bit v₀ st₀ (t + 1) = restStepV bit (restFrom bit v₀ st₀ t) := by
  simp [restFrom, restFromConstruction]

/-- Front-step unfolding `restFrom bit (a ∷ v) st₀ (t + 1) = restFrom bit v (restNext bit a st₀) t`. -/
theorem restFrom_succ_front (bit : Bool) (a v st₀ t : V) :
    restFrom bit (a ∷ v) st₀ (t + 1) = restFrom bit v (restNext bit a st₀) t := by
  induction t using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => rw [restFrom_succ, restFrom_zero, restFrom_zero]; simp [restStepV]
  case succ t ih => rw [restFrom_succ, ih, ← restFrom_succ]

/-- Internal streaming formula restriction on a `{1, 2}*` tape vector `w` (`arity ≥ 1`). -/
noncomputable def restrictVecV (bit : Bool) (w : V) : V :=
  vecRev (π₂ (π₂ (restFrom bit (sndIdx w) ⟪0, 0⟫ (len (sndIdx w)))))

instance restrictVecV_definable (bit : Bool) : 𝚺ᴬ₁-Function₁[V] (restrictVecV bit) := by
  unfold restrictVecV; definability

private theorem binarySymbols_adjoin_one {u : V} (hu : BinarySymbols u (len u)) :
    BinarySymbols (1 ∷ u) (len (1 ∷ u)) := by
  rw [len_adjoin]
  exact (binarySymbols_succ (1 ∷ u) (len u)).mpr ⟨0, by norm_num, u, by simp, hu⟩

private theorem binarySymbols_adjoin_two {u : V} (hu : BinarySymbols u (len u)) :
    BinarySymbols (2 ∷ u) (len (2 ∷ u)) := by
  rw [len_adjoin]
  exact (binarySymbols_succ (2 ∷ u) (len u)).mpr
    ⟨1, by norm_num, u, by simp [one_add_one_eq_two], hu⟩

private theorem binarySymbols_var0Out (bit : Bool) {u : V} (hu : BinarySymbols u (len u)) :
    BinarySymbols (var0Out bit u) (len (var0Out bit u)) := by
  cases bit
  · exact binarySymbols_adjoin_one (binarySymbols_adjoin_one hu)
  · exact binarySymbols_adjoin_one (binarySymbols_adjoin_one
      (binarySymbols_adjoin_two (binarySymbols_adjoin_one hu)))

private def RestPhaseRel (t st rph out ost : V) : Prop :=
  label st = 6 ∨
  (rph = 0 ∧ label st = 0 ∧ leftTape st = leftTape ost + 1 ∧ label ost = 0 ∧ len out = t) ∨
  (rph = 1 ∧ label st = 1 ∧ leftTape st = leftTape ost + 1 ∧ label ost = 1 ∧ 1 ≤ len out ∧ len out ≤ t) ∨
  (rph = 2 ∧ label st = 2 ∧ leftTape st = leftTape ost + 1 ∧ label ost = 2 ∧ 1 ≤ len out ∧ len out ≤ t) ∨
  (rph = 3 ∧ label st = 3 ∧ leftTape st = leftTape ost + 1 ∧ label ost = 1 ∧ 1 ≤ len out ∧ len out + 1 ≤ t) ∨
  (rph = 4 ∧ label st = 4 ∧ leftTape st = leftTape ost + 1 ∧ label ost = 1 ∧ 1 ≤ len out ∧ len out + 2 ≤ t) ∨
  (rph = 5 ∧ label st = 5 ∧ leftTape st = leftTape ost + 1 ∧ head st = 0 ∧ label ost = 1 ∧
    1 ≤ len out ∧ len out + 3 ≤ t) ∨
  (rph = 6 ∧ label st = 5 ∧ leftTape st = leftTape ost + 1 ∧ head st = head ost + 1 ∧ label ost = 5 ∧
    1 ≤ len out ∧ len out ≤ t)

@[simp] private theorem tokNextState_st0 (sym n c r : V) :
    tokNextState sym (state 0 n c r) = if sym = 2 then state 0 (n + 1) 0 0 else state 1 n 0 0 := by
  simp [tokNextState]

@[simp] private theorem tokNextState_st1 (sym n c r : V) :
    tokNextState sym (state 1 n c r) = if sym = 2 then state 3 n 0 r else state 2 n 0 r := by
  simp [tokNextState]

@[simp] private theorem tokNextState_st2 (sym n c r : V) :
    tokNextState sym (state 2 n c r) =
      if sym = 2 then state 1 n 0 (1 ∷ r) else state 1 n 0 (0 ∷ r) := by
  simp [tokNextState]

@[simp] private theorem tokNextState_st3 (sym n c r : V) :
    tokNextState sym (state 3 n c r) = if sym = 2 then state 4 n 0 r else state 1 n 0 (2 ∷ r) := by
  simp [tokNextState]

@[simp] private theorem tokNextState_st4 (sym n c r : V) :
    tokNextState sym (state 4 n c r) = if sym = 2 then state 5 n 0 r else state 6 0 0 0 := by
  simp [tokNextState]

@[simp] private theorem tokNextState_st5 (sym n c r : V) :
    tokNextState sym (state 5 n c r) =
      if sym = 2 then state 5 n (c + 1) r
      else if c < n then state 1 n 0 ((c + 3) ∷ r) else state 6 0 0 0 := by
  simp [tokNextState]

private theorem tokNextState_label_six {sym st : V} (h : label st = 6) :
    tokNextState sym st = state 6 0 0 0 := by
  dsimp only [tokNextState]; rw [h]; norm_num

@[simp] private theorem restNext_0 (bit : Bool) (sym out : V) :
    restNext bit sym ⟪0, out⟫ = if sym = 2 then ⟪0, 2 ∷ out⟫ else ⟪1, 1 ∷ out⟫ := by
  simp [restNext]

@[simp] private theorem restNext_1 (bit : Bool) (sym out : V) :
    restNext bit sym ⟪1, out⟫ = if sym = 2 then ⟪3, out⟫ else ⟪2, 1 ∷ out⟫ := by
  simp [restNext]

@[simp] private theorem restNext_2 (bit : Bool) (sym out : V) :
    restNext bit sym ⟪2, out⟫ = if sym = 2 then ⟪1, 2 ∷ out⟫ else ⟪1, 1 ∷ out⟫ := by
  simp [restNext]

@[simp] private theorem restNext_3 (bit : Bool) (sym out : V) :
    restNext bit sym ⟪3, out⟫ = if sym = 2 then ⟪4, out⟫ else ⟪1, 1 ∷ 2 ∷ out⟫ := by
  simp [restNext]

@[simp] private theorem restNext_4 (bit : Bool) (sym out : V) :
    restNext bit sym ⟪4, out⟫ = if sym = 2 then ⟪5, out⟫ else ⟪7, out⟫ := by
  simp [restNext]

@[simp] private theorem restNext_5 (bit : Bool) (sym out : V) :
    restNext bit sym ⟪5, out⟫ = if sym = 2 then ⟪6, 2 ∷ 2 ∷ 2 ∷ out⟫ else ⟪1, var0Out bit out⟫ := by
  simp [restNext]

@[simp] private theorem restNext_6 (bit : Bool) (sym out : V) :
    restNext bit sym ⟪6, out⟫ = if sym = 2 then ⟪6, 2 ∷ out⟫ else ⟪1, 1 ∷ out⟫ := by
  simp [restNext]

private theorem restFrom_phase_inv_aux (bit : Bool) {tl : V} (htl : BinarySymbols tl (len tl)) :
    ∀ t : V, len tl < t ∨
      (π₁ (restFrom bit tl ⟪0, 0⟫ t) = π₁ (tokFrom tl (state 0 1 0 0) t) ∧
       BinarySymbols (π₁ (tokFrom tl (state 0 1 0 0) t)) (len (π₁ (tokFrom tl (state 0 1 0 0) t))) ∧
       len (π₁ (tokFrom tl (state 0 1 0 0) t)) + t = len tl ∧
       BinarySymbols (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))) (len (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t)))) ∧
       RestPhaseRel t (π₂ (tokFrom tl (state 0 1 0 0) t)) (π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t)))
         (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))) (tokVec (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))))) := by
  intro t
  induction t using ISigma1.sigma1_succ_induction
  · unfold RestPhaseRel; change HPred 𝚺 _; fast_hp
  case zero =>
    right
    refine ⟨by simp, by simpa using htl, by simp, by simp, ?_⟩
    right; left; simp
  case succ t ih =>
    rcases ih with hgt | ⟨hrem, hbrem, hlrem, hbout, hrel⟩
    · exact Or.inl (lt_trans hgt (lt_add_one t))
    by_cases ht1 : t + 1 ≤ len tl
    · right
      have hrem_ne : π₁ (tokFrom tl (state 0 1 0 0) t) ≠ 0 := by
        intro h0
        have : t = len tl := by simpa [h0] using hlrem
        rw [this] at ht1
        exact not_lt_of_ge ht1 (lt_add_one _)
      rcases nil_or_adjoin (π₁ (tokFrom tl (state 0 1 0 0) t)) with hnil | ⟨sym, rem', hrem_eq⟩
      · exact absurd hnil hrem_ne
      have hsym : sym = 1 ∨ sym = 2 := by
        have h0 := hbrem.2 0 (by rw [hrem_eq]; simp)
        rwa [hrem_eq, nth_adjoin_zero] at h0
      have hbrem' : BinarySymbols rem' (len rem') := by
        refine ⟨rfl, fun i hi => ?_⟩
        have hi1 := hbrem.2 (i + 1) (by rw [hrem_eq, len_adjoin]; exact add_lt_add_of_lt_of_le hi (le_refl 1))
        rwa [hrem_eq, nth_adjoin_succ] at hi1
      have hlrem' : len rem' + (t + 1) = len tl := by
        rw [hrem_eq, len_adjoin] at hlrem
        calc len rem' + (t + 1) = len rem' + 1 + t := by oring
          _ = len tl := hlrem
      rw [tokFrom_succ, restFrom_succ, tokStepV, restStepV, hrem, hrem_eq]
      simp only [adjoin_ne_zero, ↓reduceIte, fstIdx_adjoin, sndIdx_adjoin, pi₁_pair, pi₂_pair]
      generalize π₂ (tokFrom tl (state 0 1 0 0) t) = st at hrel ⊢
      generalize π₂ (restFrom bit tl ⟪0, 0⟫ t) = rst at hbout hrel ⊢
      have hrst_eta : rst = ⟪π₁ rst, π₂ rst⟫ := by simp
      generalize π₁ rst = rph at hrst_eta
      generalize π₂ rst = out at hrst_eta
      subst hrst_eta
      simp only [pi₁_pair, pi₂_pair] at hbout hrel ⊢
      have h12 : (1 : V) ≠ 2 := by norm_num
      refine ⟨trivial, hbrem', hlrem', ?_, ?_⟩
      · have hb1 := binarySymbols_adjoin_one hbout
        have hb2 := binarySymbols_adjoin_two hbout
        have hb12 := binarySymbols_adjoin_one hb2
        have hb222 := binarySymbols_adjoin_two (binarySymbols_adjoin_two hb2)
        have hbv := binarySymbols_var0Out bit hbout
        simp only [len_adjoin] at hb1 hb2 hb12 hb222
        dsimp only [restNext]; simp only [pi₁_pair, pi₂_pair]
        rcases hsym with rfl | rfl <;> simp only [h12, ↓reduceIte] <;> split_ifs <;>
          simp [hbout, hb1, hb2, hb12, hb222, hbv]
      · set ost := tokVec out
        have host_eta : tokVec out = state (label ost) (leftTape ost) (head ost) (rightTape ost) :=
          (state_eta ost).symm
        have hst_eta : st = state (label st) (leftTape st) (head st) (rightTape st) :=
          (state_eta st).symm
        rcases hrel with herr | ⟨rfl, hls, hlt, hlo, hlen⟩ |
          ⟨rfl, hls, hlt, hlo, hpos, hle⟩ | ⟨rfl, hls, hlt, hlo, hpos, hle⟩ |
          ⟨rfl, hls, hlt, hlo, hpos, hle⟩ | ⟨rfl, hls, hlt, hlo, hpos, hle⟩ |
          ⟨rfl, hls, hlt, hhd, hlo, hpos, hle⟩ | ⟨rfl, hls, hlt, hhd, hlo, hpos, hle⟩
        · left; rw [tokNextState_label_six herr]; simp
        · rw [hst_eta, hls, hlt]
          have ho : tokVec out = state 0 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
          rcases hsym with rfl | rfl
          · right; right; left; simp [ho, h12, hlen]
          · right; left; simp [ho, hlen]
        · rw [hst_eta, hls, hlt]
          have ho : tokVec out = state 1 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
          rcases hsym with rfl | rfl
          · right; right; right; left; simp [ho, h12, hle]
          · right; right; right; right; left; simp [ho, hpos, hle]
        · rw [hst_eta, hls, hlt]
          have ho : tokVec out = state 2 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
          rcases hsym with rfl | rfl <;> (right; right; left; simp [ho, h12, hle])
        · rw [hst_eta, hls, hlt]
          have ho : tokVec out = state 1 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
          rcases hsym with rfl | rfl
          · right; right; left
            have hlen2 : len out + 1 + 1 ≤ t + 1 := add_le_add hle (le_refl 1)
            simp [ho, h12, hlen2]
          · right; right; right; right; right; left
            have hlen2 : len out + 2 ≤ t + 1 := by
              rw [show len out + 2 = (len out + 1) + 1 by oring]; exact add_le_add hle (le_refl 1)
            simp [ho, hpos, hlen2]
        · rw [hst_eta, hls, hlt]
          have ho : tokVec out = state 1 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
          rcases hsym with rfl | rfl
          · left; simp [h12]
          · right; right; right; right; right; right; left
            have hlen3 : len out + 3 ≤ t + 1 := by
              rw [show len out + 3 = (len out + 2) + 1 by oring]; exact add_le_add hle (le_refl 1)
            simp [ho, hpos, hlen3]
        · rw [hst_eta, hls, hlt, hhd]
          have ho : tokVec out = state 1 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
          rcases hsym with rfl | rfl
          · right; right; left
            have hlt0 : (0 : V) < leftTape ost + 1 := by simp
            cases bit
            · have hlen0 : len out + 1 + 1 ≤ t + 1 := by
                calc len out + 1 + 1 ≤ len out + 3 := by
                      rw [show len out + 3 = len out + 1 + 1 + 1 by oring]; exact le_self_add
                  _ ≤ t := hle
                  _ ≤ t + 1 := le_self_add
              simp [var0Out, ho, h12, hlt0, hlen0]
            · have hlen1 : len out + 1 + 1 + 1 + 1 ≤ t + 1 := by
                rw [show len out + 1 + 1 + 1 + 1 = (len out + 3) + 1 by oring]
                exact add_le_add hle (le_refl 1)
              simp [var0Out, ho, h12, hlt0, hlen1]
          · right; right; right; right; right; right; right
            have hlen3 : len out + 1 + 1 + 1 ≤ t + 1 := by
              calc len out + 1 + 1 + 1 = len out + 3 := by oring
                _ ≤ t := hle
                _ ≤ t + 1 := le_self_add
            simp [ho, hlen3]
        · rw [hst_eta, hls, hlt, hhd]
          have ho : tokVec out = state 5 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
          rcases hsym with rfl | rfl
          · by_cases hc : head ost < leftTape ost
            · right; right; left
              have hc1 : head ost + 1 < leftTape ost + 1 := add_lt_add_of_lt_of_le hc (le_refl 1)
              simp [ho, h12, hc, hc1, hle]
            · left
              have hc1 : ¬(head ost + 1 < leftTape ost + 1) := by simpa using hc
              simp [h12, hc1]
          · right; right; right; right; right; right; right
            simp [ho, hle]
    · exact Or.inl (lt_of_not_ge ht1)

private theorem restFrom_phase_inv (bit : Bool) {tl : V} (htl : BinarySymbols tl (len tl)) :
    ∀ t : V, t ≤ len tl →
      π₁ (restFrom bit tl ⟪0, 0⟫ t) = π₁ (tokFrom tl (state 0 1 0 0) t) ∧
      BinarySymbols (π₁ (tokFrom tl (state 0 1 0 0) t)) (len (π₁ (tokFrom tl (state 0 1 0 0) t))) ∧
      len (π₁ (tokFrom tl (state 0 1 0 0) t)) + t = len tl ∧
      BinarySymbols (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))) (len (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t)))) ∧
      RestPhaseRel t (π₂ (tokFrom tl (state 0 1 0 0) t)) (π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t)))
        (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))) (tokVec (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t)))) := by
  intro t ht
  rcases restFrom_phase_inv_aux bit htl t with hgt | hok
  · exact absurd hgt (not_lt_of_ge ht)
  · exact hok

private theorem restFrom_rpn_inv (bit : Bool) {tl : V} (htl : BinarySymbols tl (len tl)) (a' : V) :
    ∀ t : V, t ≤ len tl →
      label (π₂ (tokFrom tl (state 0 1 0 0) t)) ≠ 6 →
      π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t)) ≠ 0 →
      ∀ r₀ : V, (r₀ = ⟪0, 0⟫ ∨ π₁ r₀ = 1) →
        rpnEval (rightTape (tokVec (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))))) a' r₀ =
          rpnEval (rightTape (π₂ (tokFrom tl (state 0 1 0 0) t))) (liftAssign bit a') r₀ := by
  intro t
  induction t using ISigma1.pi1_succ_induction
  · change HPred 𝚷 _; fast_hp
  case zero => intro _ _ hr0; simp at hr0
  case succ t ih =>
    intro ht1 hne6 hr0' r₀ hr₀
    have ht : t ≤ len tl := le_trans le_self_add ht1
    obtain ⟨hrem, hbrem, hlrem, _, hrel⟩ := restFrom_phase_inv bit htl t ht
    have hrem_ne : π₁ (tokFrom tl (state 0 1 0 0) t) ≠ 0 := by
      intro h0; have : t = len tl := by simpa [h0] using hlrem
      rw [this] at ht1; exact not_lt_of_ge ht1 (lt_add_one _)
    rcases nil_or_adjoin (π₁ (tokFrom tl (state 0 1 0 0) t)) with hnil | ⟨sym, rem', hrem_eq⟩
    · exact absurd hnil hrem_ne
    have hsym : sym = 1 ∨ sym = 2 := by
      have h0 := hbrem.2 0 (by rw [hrem_eq]; simp)
      rwa [hrem_eq, nth_adjoin_zero] at h0
    rw [tokFrom_succ, tokStepV, hrem_eq] at hne6 ⊢
    rw [restFrom_succ, restStepV, hrem, hrem_eq] at hr0' ⊢
    simp only [adjoin_ne_zero, ↓reduceIte, fstIdx_adjoin, sndIdx_adjoin, pi₂_pair] at hne6 hr0' ⊢
    rcases hr₀ with rfl | hr1
    · simp
    have hr₀_eq : r₀ = ⟪1, π₂ r₀⟫ := by rw [← hr1]; simp
    set stk := π₂ r₀
    rw [hr₀_eq]
    generalize hst_def : π₂ (tokFrom tl (state 0 1 0 0) t) = st at hne6 hrel ⊢
    generalize hrst_def : π₂ (restFrom bit tl ⟪0, 0⟫ t) = rst at hr0' hrel ⊢
    have hrst_eta : rst = ⟪π₁ rst, π₂ rst⟫ := by simp
    generalize hrph_def : π₁ rst = rph at hrst_eta
    generalize hout_def : π₂ rst = out at hrst_eta
    subst hrst_eta
    simp only [pi₁_pair, pi₂_pair] at hrel hr0' ⊢
    have ih_step : label st ≠ 6 → rph ≠ 0 →
        ∀ u : V, (u = ⟪0, 0⟫ ∨ π₁ u = 1) →
          rpnEval (rightTape (tokVec out)) a' u =
            rpnEval (rightTape st) (liftAssign bit a') u := by
      intro h1 h2 u hu
      simpa [hst_def, hrst_def, hout_def] using ih ht (by simpa [hst_def] using h1)
        (by simpa [hrst_def, hrph_def] using h2) u hu
    have h12 : (1 : V) ≠ 2 := by norm_num
    have n10 : (1 : V) ≠ 0 := by norm_num
    have n20 : (2 : V) ≠ 0 := by norm_num
    have n30 : (3 : V) ≠ 0 := by norm_num
    have n40 : (4 : V) ≠ 0 := by norm_num
    have n50 : (5 : V) ≠ 0 := by norm_num
    have n60 : (6 : V) ≠ 0 := by norm_num
    set ost := tokVec out
    have host_eta : tokVec out = state (label ost) (leftTape ost) (head ost) (rightTape ost) :=
      (state_eta ost).symm
    have hst_eta : st = state (label st) (leftTape st) (head st) (rightTape st) :=
      (state_eta st).symm
    rcases hrel with herr | ⟨rfl, hls, _, hlo, _⟩ |
      ⟨rfl, hls, _, hlo, _, _⟩ | ⟨rfl, hls, _, hlo, _, _⟩ |
      ⟨rfl, hls, _, hlo, _, _⟩ | ⟨rfl, hls, _, hlo, _, _⟩ |
      ⟨rfl, hls, hlt, hhd, hlo, _, _⟩ | ⟨rfl, hls, hlt, hhd, hlo, _, _⟩
    · exfalso; apply hne6; rw [tokNextState_label_six herr]; simp
    · rw [hst_eta, hls]
      have ho : tokVec out = state 0 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
      rcases hsym with rfl | rfl
      · simp [ho, h12]
      · exfalso; apply hr0'; simp
    · have ih' := ih_step (by rw [hls]; norm_num) n10 ⟪1, stk⟫ (Or.inr (by simp))
      rw [hst_eta, hls]
      have ho : tokVec out = state 1 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
      rcases hsym with rfl | rfl <;> simpa [ho, h12] using ih'
    · have hne_st : label st ≠ 6 := by rw [hls]; norm_num
      rw [hst_eta, hls]
      have ho : tokVec out = state 2 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
      rcases hsym with rfl | rfl
      · simp only [restNext_2, tokNextState_st2, ho, h12, ↓reduceIte, pi₂_pair,
          tokVec_adjoin, state_right, rpnEval_tok0]
        exact ih_step hne_st n20 _ (Or.inr (by simp))
      · simp only [restNext_2, tokNextState_st2, ho, ↓reduceIte, pi₂_pair,
          tokVec_adjoin, state_right, rpnEval_tok1]
        by_cases hs : stk = 0
        · simp [hs]
        · simp only [hs, ↓reduceIte]
          exact ih_step hne_st n20 _ (Or.inr (by simp))
    · have hne_st : label st ≠ 6 := by rw [hls]; norm_num
      rw [hst_eta, hls]
      have ho : tokVec out = state 1 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
      rcases hsym with rfl | rfl
      · simp only [restNext_3, tokNextState_st3, ho, h12, ↓reduceIte, pi₂_pair,
          tokVec_adjoin, tokNextState_st1, state_right, rpnEval_tok2]
        by_cases hs : stk = 0 ∨ sndIdx stk = 0
        · simp [hs]
        · simp only [hs, ↓reduceIte]
          exact ih_step hne_st n30 _ (Or.inr (by simp))
      · simpa [ho] using ih_step hne_st n30 ⟪1, stk⟫ (Or.inr (by simp))
    · have hne_st : label st ≠ 6 := by rw [hls]; norm_num
      rw [hst_eta, hls] at hne6 ⊢
      have ho : tokVec out = state 1 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
      rcases hsym with rfl | rfl
      · exfalso; apply hne6; simp [h12]
      · simpa [ho] using ih_step hne_st n40 ⟪1, stk⟫ (Or.inr (by simp))
    · have hne_st : label st ≠ 6 := by rw [hls]; norm_num
      rw [hst_eta, hls, hlt, hhd]
      have ho : tokVec out = state 1 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
      rcases hsym with rfl | rfl
      · have hlt0 : (0 : V) < leftTape ost + 1 := by simp
        have h3 : (3 : V) = 0 + 3 := by simp
        cases bit
        · simp only [restNext_5, var0Out, Bool.false_eq_true, tokNextState_st5, ho, h12, hlt0,
            ↓reduceIte, pi₂_pair, tokVec_adjoin, tokNextState_st1, tokNextState_st2, state_right,
            zero_add, rpnEval_tok0]
          rw [h3, rpnEval_tokVar 0, ← h3, rpnBit_liftAssign_three false a',
            show (if false = true then (1 : V) else 0) = 0 from rfl]
          exact ih_step hne_st n50 ⟪1, 0 ∷ stk⟫ (Or.inr (by simp))
        · rw [restNext_5, tokNextState_st5]
          simp only [h12, hlt0, ↓reduceIte, pi₂_pair, zero_add, state_right]
          rw [var0Out]
          simp only [h12, ↓reduceIte, tokVec_adjoin, ho, tokNextState_st1, tokNextState_st2, state_right]
          rw [rpnEval_tok0, rpnEval_tok1]
          simp only [adjoin_ne_zero, ↓reduceIte, fstIdx_adjoin, sndIdx_adjoin, tsub_zero]
          rw [h3, rpnEval_tokVar 0, ← h3, rpnBit_liftAssign_three true a',
            show (if true = true then (1 : V) else 0) = 1 from rfl]
          exact ih_step hne_st n50 ⟪1, 1 ∷ stk⟫ (Or.inr (by simp))
      · simpa [ho] using ih_step hne_st n50 ⟪1, stk⟫ (Or.inr (by simp))
    · have hne_st : label st ≠ 6 := by rw [hls]; norm_num
      rw [hst_eta, hls, hlt, hhd] at hne6 ⊢
      have ho : tokVec out = state 5 (leftTape ost) (head ost) (rightTape ost) := by rwa [hlo] at host_eta
      rcases hsym with rfl | rfl
      · by_cases hc : head ost < leftTape ost
        · have hc1 : head ost + 1 < leftTape ost + 1 := add_lt_add_of_lt_of_le hc (le_refl 1)
          simp only [restNext_6, tokNextState_st5, ho, h12, hc, hc1, ↓reduceIte,
            pi₂_pair, tokVec_adjoin, state_right, rpnEval_tokVar, rpnBit_liftAssign_shift]
          exact ih_step hne_st n60 _ (Or.inr (by simp))
        · exfalso; apply hne6
          have hc1 : ¬(head ost + 1 < leftTape ost + 1) := by simpa using hc
          simp [h12, hc1]
      · simpa [ho] using ih_step hne_st n60 ⟪1, stk⟫ (Or.inr (by simp))

/-- Full `𝗜𝚺₁` correctness, strict shrinkage, arity decrement, and evaluation law for
`restrictVecV bit (input x)` when `evalFormulaHFS x 0 ≠ 0` and `arityHFS x = m + 1`. -/
theorem restrictVecV_spec (bit : Bool) {x m : V}
    (hvalid : evalFormulaHFS x 0 ≠ 0) (har : arityHFS x = m + 1) :
    let w := input x
    let w' := restrictVecV bit w
    let x' := ofTapeVec w'
    BinarySymbols w' (len w') ∧
    1 ≤ len w' ∧
    len w' + 1 ≤ WordNormalization.length x ∧
    WordNormalization.length x' = len w' ∧
    evalFormulaHFS x' 0 ≠ 0 ∧
    arityHFS x' = m ∧
    ∀ a' : V, evalFormulaHFS x' a' = evalFormulaHFS x (liftAssign bit a') := by
  have hlbl := label_tokOut_of_eval_ne_zero hvalid
  have hpos := valid_length_pos hvalid
  have hfst2 : fstIdx (input x) = 2 := (valid_arity_iff_fstIdx hvalid).2.mp (by rw [har]; exact le_add_self)
  have hw := input_binarySymbols x
  rcases nil_or_adjoin (input x) with hnil | ⟨sym0, tl, hw_eq⟩
  · exfalso
    have hl0 : WordNormalization.length x = 0 := by simpa [hnil] using hw.1.symm
    rw [hl0] at hpos; norm_num at hpos
  obtain rfl : sym0 = 2 := by simpa [hw_eq] using hfst2
  have htl : BinarySymbols tl (len tl) := by
    refine ⟨rfl, fun i hi => ?_⟩
    have hi1 := hw.2 (i + 1) (by
      rw [← hw.1, hw_eq, len_adjoin]
      exact add_lt_add_of_lt_of_le hi (le_refl 1))
    rwa [hw_eq, nth_adjoin_succ] at hi1
  have hlx : WordNormalization.length x = len tl + 1 := by simpa [hw_eq] using hw.1.symm
  have htokx : tokOut x = π₂ (tokFrom tl (state 0 1 0 0) (len tl)) := by
    have hst0 : tokNextState (2 : V) (state 0 0 0 0) = state 0 1 0 0 := by simp [tokNextState]
    rw [tokOut, tokIter_eq_tokFrom, hw_eq, hlx, tokFrom_succ_front, hst0]
  obtain ⟨_, _, _, hbout, hrel⟩ := restFrom_phase_inv bit htl (len tl) (le_refl _)
  set rst := π₂ (restFrom bit tl ⟪0, 0⟫ (len tl))
  set out := π₂ rst
  have hw'_eq : restrictVecV bit (input x) = vecRev out := by
    simp [restrictVecV, hw_eq, out, rst]
  have hbw' : BinarySymbols (vecRev out) (len (vecRev out)) := by
    rw [len_vecRev]; exact binarySymbols_vecRev hbout
  rw [← htokx] at hrel
  have hne6 : label (tokOut x) ≠ 6 := by rw [hlbl]; norm_num
  rcases hrel with herr | ⟨_, hls, _, _, _⟩ | ⟨hrph, _, hlt, hlo, hpos, hle⟩ |
    ⟨_, hls, _, _, _, _⟩ | ⟨_, hls, _, _, _, _⟩ | ⟨_, hls, _, _, _, _⟩ |
    ⟨_, hls, _, _, _, _, _⟩ | ⟨_, hls, _, _, _, _, _⟩
  · exact absurd herr hne6
  · rw [hls] at hlbl; exact absurd hlbl zero_ne_one
  · -- Only `rph = 1` survives!
    have hm_eq : leftTape (tokVec out) = m := by
      have hl : arityHFS x = leftTape (tokVec out) + 1 := hlt
      exact add_right_cancel (hl.symm.trans har)
    have htok_w' : tokOut (ofTapeVec (vecRev out)) = tokVec out := by
      rw [tokOut, input_ofTapeVec hbw', length_ofTapeVec hbw', len_vecRev, tokIter_eq_tokFrom, tokVec]
    have hlbl' : label (tokOut (ofTapeVec (vecRev out))) = 1 := by
      rw [htok_w', hlo]
    have har' : arityHFS (ofTapeVec (vecRev out)) = m := by
      rw [arityHFS, htok_w', hm_eq]
    have heval_eq : ∀ a' : V,
        evalFormulaHFS (ofTapeVec (vecRev out)) a' = evalFormulaHFS x (liftAssign bit a') := by
      intro a'
      have hrpn := restFrom_rpn_inv bit htl a' (len tl) (le_refl _)
        (htokx ▸ hne6) (by rw [show π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ (len tl))) = π₁ rst from rfl, hrph]; norm_num)
        ⟪1, 0⟫ (Or.inr (by simp))
      rw [← htokx] at hrpn
      have hrpn' : rpnOut (tokOut (ofTapeVec (vecRev out))) a' =
          rpnOut (tokOut x) (liftAssign bit a') := by
        rw [rpnOut_eq_rpnEval, rpnOut_eq_rpnEval, htok_w', hrpn]
      classical
      dsimp only [evalFormulaHFS]
      rw [hlbl', hlbl, hrpn']
    have hvalid' : evalFormulaHFS (ofTapeVec (vecRev out)) 0 ≠ 0 := by
      rw [heval_eq 0]
      exact (evalFormulaHFS_ne_zero_iff x (liftAssign bit 0)).mpr hvalid
    dsimp only
    rw [hw'_eq]
    refine ⟨hbw', by simpa using hpos, ?_, length_ofTapeVec hbw', hvalid', har', heval_eq⟩
    rw [len_vecRev, hlx]
    exact add_le_add hle (le_refl 1)
  · rw [hls] at hlbl; norm_num at hlbl
  · rw [hls] at hlbl; norm_num at hlbl
  · rw [hls] at hlbl; norm_num at hlbl
  · rw [hls] at hlbl; norm_num at hlbl
  · rw [hls] at hlbl; norm_num at hlbl

/-- Internal `𝗜𝚺₁` Boolean self-reduction equivalence for any valid formula of arity `m + 1`. -/
theorem satWordDef_restrict_iff {x m : V}
    (hvalid : evalFormulaHFS x 0 ≠ 0) (har : arityHFS x = m + 1) :
    satWordDef.Evalb ![x] ↔
      satWordDef.Evalb ![ofTapeVec (restrictVecV false (input x))] ∨
      satWordDef.Evalb ![ofTapeVec (restrictVecV true (input x))] := by
  obtain ⟨_, _, _, _, _, harF, hevF⟩ := restrictVecV_spec false hvalid har
  obtain ⟨_, _, _, _, _, harT, hevT⟩ := restrictVecV_spec true hvalid har
  constructor
  · intro hsat
    rw [satWordDef_eval, har] at hsat
    obtain ⟨a, ha, heval2⟩ := hsat
    have ha' : a / 2 < Exp.exp m := div_two_lt_exp ha
    classical
    have hlift : liftAssign (decide ((0 : V) ∈ a)) (a / 2) = a := liftAssign_div_two a
    by_cases h0 : (0 : V) ∈ a
    · right
      rw [satWordDef_eval, harT]
      refine ⟨a / 2, ha', ?_⟩
      rw [hevT (a / 2)]
      simpa [h0] using (congrArg (evalFormulaHFS x) hlift).trans heval2
    · left
      rw [satWordDef_eval, harF]
      refine ⟨a / 2, ha', ?_⟩
      rw [hevF (a / 2)]
      simpa [h0] using (congrArg (evalFormulaHFS x) hlift).trans heval2
  · rintro (hF | hT)
    · rw [satWordDef_eval, harF] at hF
      obtain ⟨a', ha', h2⟩ := hF
      rw [satWordDef_eval, har]
      exact ⟨liftAssign false a', liftAssign_lt_exp false ha', (hevF a').symm.trans h2⟩
    · rw [satWordDef_eval, harT] at hT
      obtain ⟨a', ha', h2⟩ := hT
      rw [satWordDef_eval, har]
      exact ⟨liftAssign true a', liftAssign_lt_exp true ha', (hevT a').symm.trans h2⟩

end ModelDefs
end InternalFormulaLaws

/-! ## Section 3: Uniform `Peano` Execution & Polynomial Clock Bounds -/

section PeanoExecution

section BlockExecV
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private noncomputable abbrev runP (p : BinaryMachine.Program) : V → V → V :=
  ArithmeticExecution.run ((Encodable.encode p : Nat) : V)
private theorem hif1_V : (if (1 : V) = 2 then (2 : Fin 3) else 1) = 1 := by norm_num
private theorem hif2_V : (if (2 : V) = 2 then (2 : Fin 3) else 1) = 2 := by simp
private theorem mlL {a b c : V} (h : b ≤ c) : a * b ≤ a * c := Arithmetic.mul_le_mul_left h
private theorem z0 {x : V} : (0 : V) ≤ x := Arithmetic.zero_le x
private theorem add_le_r {a b c : V} (h : a ≤ b) : a + c ≤ b + c := add_le_add h (le_refl c)
private theorem add_le_l {a b c : V} (h : b ≤ c) : a + b ≤ a + c := add_le_add (le_refl a) h
private theorem mul_le_V {a b c d : V} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := mul_le_mul h1 h2 z0 z0
private theorem le_two_mul (x : V) : x ≤ 2 * x := le_trans le_self_add (le_of_eq (two_mul x).symm)
private theorem le_add_eq {a b c : V} (h : a + b = c) : a ≤ c := le_trans le_self_add (le_of_eq h)
private theorem le_add_r {a b c : V} (h : a ≤ b) : a ≤ b + c := le_trans h le_self_add
private theorem scc_add_mul1 (m x : V) : x + m * x = (m + 1) * x := by ring


instance sigma1_to_lang_definable {k : Nat} (P : (Fin k → V) → Prop) [h : 𝚺ᴬ₁.Definable P] :
    Language.Definable ℒₒᵣ P :=
  ⟨by obtain ⟨φ, hφ⟩ := h; exact ⟨φ.val, hφ.df.iff⟩⟩

attribute [local aesop 5 (rule_sets := [Definability]) safe]
  Language.DefinableFunction₄.comp
  Language.DefinableFunction₅.comp
attribute [local aesop 6 (rule_sets := [Definability]) safe]
  Language.DefinableRel₅.comp

private theorem lang_definable_of_hierarchy {Γ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]}
    {P : V → Prop} (h : Γ.DefinablePred P) : Language.DefinablePred ℒₒᵣ P := by
  obtain ⟨φ, hφ⟩ := h; exact ⟨φ.val, hφ.df.iff⟩

private local instance inhabited_V_zero : Inhabited V := ⟨0⟩

@[elab_as_elim] private theorem peano_induction [V↓[ℒₒᵣ] ⊧* Peano]
    {P : V → Prop} (hP : Language.DefinablePred ℒₒᵣ P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ :=
    models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  rcases hP with ⟨φ, hφ⟩
  exact InductionScheme.succ_induction (P := P) (C := Set.univ)
    ⟨φ.enumerateFVar, Rew.rewriteMap φ.idxOfFVar ▹ φ, by trivial, fun x => by
      have hx : Semiformula.Eval ![x] id φ ↔ P x := by simpa using hφ.iff ![x]
      rw [← hx, Semiformula.eval_rewriteMap]
      exact Semiformula.eval_iff_of_funEqOn φ fun z hz => by
        simp [Semiformula.enumerateFVar_idxOfFVar (Semiformula.mem_fvarList_iff_fvar?.mpr hz)]⟩
    zero succ

@[elab_as_elim] private theorem peano_strong_induction [V↓[ℒₒᵣ] ⊧* Peano]
    {P : V → Prop} (hP : Language.DefinablePred ℒₒᵣ P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x := by
  suffices ∀ n : V, ∀ y < n, P y from fun x => this (x + 1) x (lt_add_one x)
  intro n
  induction n using peano_induction
  · definability
  case zero => intro y hy; simp at hy
  case succ n ih =>
    intro y hy
    rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hy) with hlt | rfl
    · exact ih y hlt
    · exact ind y ih

instance state_definable : 𝚺ᴬ₁-Function₄[V] state := state_defined.to_definable
instance action_definable : 𝚺ᴬ₁-Function₃[V] ArithmeticExecution.action := action_defined.to_definable

/-- Cast correspondence between `ArithmeticExecution.instruction` and `BinaryMachine.lookup`. -/
theorem instruction_natCast (p : BinaryMachine.Program) (q : Nat) (sym : BinaryMachine.Symbol) :
    instruction ((Encodable.encode p : Nat) : V) (q : V) ((Encodable.encode sym : Nat) : V) =
      ((Encodable.encode (BinaryMachine.lookup p q sym) : Nat) : V) := by
  have habs := DefinedFunction.shigmaOne_absolute_func V
    (instruction_defined (V := Nat)) (instruction_defined (V := V))
    ![Encodable.encode p, q, Encodable.encode sym]
  simpa [instruction_encode] using habs.symm

/-- Internal `len` of cast `Encodable.encode p` equals `p.length`. -/
theorem len_encode_natCast (p : BinaryMachine.Program) :
    len ((Encodable.encode p : Nat) : V) = (p.length : V) := by
  have habs := DefinedFunction.shigmaOne_absolute_func V
    (len_defined (V := Nat)) (len_defined (V := V)) ![Encodable.encode p]
  simpa [len_encode_list] using habs.symm

/-- Cast of `Nat.pair a b` into `V` equals internal pairing `⟪(a : V), (b : V)⟫`. -/
theorem pair_natCast (a b : Nat) : ((Nat.pair a b : Nat) : V) = ⟪(a : V), (b : V)⟫ := by
  have habs := DefinedFunction.sigmaZero_absolute_func V
    (pair_defined (V := Nat)) (pair_defined (V := V)) ![a, b]
  simpa [nat_pair_eq] using habs

/-- Cast of `CodedClockedFamily.index e c k` into `V` equals `pack e c k`. -/
theorem index_natCast (e c k : Nat) :
    ((PNP.CodedClockedFamily.index e c k : Nat) : V) = pack (e : V) (c : V) (k : V) := by
  simp [PNP.CodedClockedFamily.index, pack, pair_natCast]

/-- Single-step `ArithmeticExecution.next` lemma from a concrete `BinaryMachine.lookup` hit. -/
theorem next_of_lookup_some (p : BinaryMachine.Program) (q q' op : Nat)
    (sym : BinaryMachine.Symbol) (hlk : BinaryMachine.lookup p q sym = some (q', op))
    (hq' : q' < p.length) (l r : V) :
    ArithmeticExecution.next ((Encodable.encode p : Nat) : V)
      (state (q : V) l ((Encodable.encode sym : Nat) : V) r) =
    ArithmeticExecution.action (q' : V) (op : V)
      (state (q : V) l ((Encodable.encode sym : Nat) : V) r) := by
  have hins : instruction ((Encodable.encode p : Nat) : V) (q : V)
      ((Encodable.encode sym : Nat) : V) = ⟪(q' : V), (op : V)⟫ + 1 := by
    rw [instruction_natCast, hlk]
    simp [Encodable.encode_some, Encodable.encode_prod_val, pair_natCast]
  have hlt : (q' : V) < len ((Encodable.encode p : Nat) : V) := by
    rw [len_encode_natCast]; exact_mod_cast hq'
  unfold ArithmeticExecution.next
  simp [hins, hlt]

private theorem sym_lt_three (a : V) (ha : a < 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have ha' : a < ORingStructure.numeral 3 := by simpa [numeral_eq_natCast] using ha
  obtain ⟨i, hi⟩ := lt_numeral_iff.mp ha'
  rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h | h | h <;> simp_all

private theorem encode_none_V : ((Encodable.encode (none : BinaryMachine.Symbol) : Nat) : V) = 0 := rfl
private theorem encode_false_V : ((Encodable.encode (some false : BinaryMachine.Symbol) : Nat) : V) = 1 :=
  Nat.cast_one
private theorem encode_true_V : ((Encodable.encode (some true : BinaryMachine.Symbol) : Nat) : V) = 2 := by
  change ((2 : Nat) : V) = 2; simp

/-- Single-step internal execution of an installed `Block.atom op` in `V`. -/
theorem atom_stepV {op : Nat} {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (Block.atom op) p base exits) (l a r : V) (ha : a < 3) :
    ArithmeticExecution.next ((Encodable.encode p : Nat) : V) (state (base : V) l a r) =
      ArithmeticExecution.action (exits 0 : V) (op : V) (state (base : V) l a r) := by
  have hrow : p[base]? = some (constRow (exits 0) op) := by
    simpa [Block.atom] using h.2.2 0 (by simp [Block.atom])
  rcases sym_lt_three a ha with rfl | rfl | rfl
  · rw [← encode_none_V]
    exact next_of_lookup_some p base (exits 0) op none
      (by simp [BinaryMachine.lookup, hrow, constRow]) (h.1 0) l r
  · rw [← encode_false_V]
    exact next_of_lookup_some p base (exits 0) op (some false)
      (by simp [BinaryMachine.lookup, hrow, constRow]) (h.1 0) l r
  · rw [← encode_true_V]
    exact next_of_lookup_some p base (exits 0) op (some true)
      (by simp [BinaryMachine.lookup, hrow, constRow]) (h.1 0) l r

/-- Single-step internal execution of an installed `Block.branch3` on blank (`0`). -/
theorem branch3_stepV_0 {k : Nat} {b0 b1 b2 : Fin k × Nat} {p : BinaryMachine.Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (Block.branch3 b0 b1 b2) p base exits)
    (l r : V) :
    ArithmeticExecution.next ((Encodable.encode p : Nat) : V) (state (base : V) l 0 r) =
      ArithmeticExecution.action (exits b0.1 : V) (b0.2 : V) (state (base : V) l 0 r) := by
  have hrow : p[base]? = some (branchRow (exits b0.1, b0.2) (exits b1.1, b1.2) (exits b2.1, b2.2)) := by
    simpa [Block.branch3] using h.2.2 0 (by simp [Block.branch3])
  rw [← encode_none_V]
  exact next_of_lookup_some p base (exits b0.1) b0.2 none
    (by simp [BinaryMachine.lookup, hrow, branchRow]) (h.1 b0.1) l r

/-- Single-step internal execution of an installed `Block.branch3` on `false` (`1`). -/
theorem branch3_stepV_1 {k : Nat} {b0 b1 b2 : Fin k × Nat} {p : BinaryMachine.Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (Block.branch3 b0 b1 b2) p base exits)
    (l r : V) :
    ArithmeticExecution.next ((Encodable.encode p : Nat) : V) (state (base : V) l 1 r) =
      ArithmeticExecution.action (exits b1.1 : V) (b1.2 : V) (state (base : V) l 1 r) := by
  have hrow : p[base]? = some (branchRow (exits b0.1, b0.2) (exits b1.1, b1.2) (exits b2.1, b2.2)) := by
    simpa [Block.branch3] using h.2.2 0 (by simp [Block.branch3])
  rw [← encode_false_V]
  exact next_of_lookup_some p base (exits b1.1) b1.2 (some false)
    (by simp [BinaryMachine.lookup, hrow, branchRow]) (h.1 b1.1) l r

/-- Single-step internal execution of an installed `Block.branch3` on `true` (`2`). -/
theorem branch3_stepV_2 {k : Nat} {b0 b1 b2 : Fin k × Nat} {p : BinaryMachine.Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (Block.branch3 b0 b1 b2) p base exits)
    (l r : V) :
    ArithmeticExecution.next ((Encodable.encode p : Nat) : V) (state (base : V) l 2 r) =
      ArithmeticExecution.action (exits b2.1 : V) (b2.2 : V) (state (base : V) l 2 r) := by
  have hrow : p[base]? = some (branchRow (exits b0.1, b0.2) (exits b1.1, b1.2) (exits b2.1, b2.2)) := by
    simpa [Block.branch3] using h.2.2 0 (by simp [Block.branch3])
  rw [← encode_true_V]
  exact next_of_lookup_some p base (exits b2.1) b2.2 (some true)
    (by simp [BinaryMachine.lookup, hrow, branchRow]) (h.1 b2.1) l r

private theorem run_one_of_next {e s s' : V} (h : ArithmeticExecution.next e s = s') :
    ArithmeticExecution.run e s 1 = s' := by
  simpa using (run_succ e s 0).trans (by simpa using h)

private theorem run_comp {e s₀ s₁ s₂ t₁ t₂ : V}
    (h₁ : ArithmeticExecution.run e s₀ t₁ = s₁) (h₂ : ArithmeticExecution.run e s₁ t₂ = s₂) :
    ArithmeticExecution.run e s₀ (t₁ + t₂) = s₂ := by
  rw [run_add, h₁, h₂]
private theorem run_comp2 {e s₀ s₁ s₂ s₃ t₁ t₂ t₃ : V}
    (h₁ : ArithmeticExecution.run e s₀ t₁ = s₁) (h₂ : ArithmeticExecution.run e s₁ t₂ = s₂)
    (h₃ : ArithmeticExecution.run e s₂ t₃ = s₃) :
    ArithmeticExecution.run e s₀ (t₁ + t₂ + t₃) = s₃ := run_comp (run_comp h₁ h₂) h₃
private theorem run_comp3 {e s₀ s₁ s₂ s₃ s₄ t₁ t₂ t₃ t₄ : V}
    (h₁ : ArithmeticExecution.run e s₀ t₁ = s₁) (h₂ : ArithmeticExecution.run e s₁ t₂ = s₂)
    (h₃ : ArithmeticExecution.run e s₂ t₃ = s₃) (h₄ : ArithmeticExecution.run e s₃ t₄ = s₄) :
    ArithmeticExecution.run e s₀ (t₁ + t₂ + t₃ + t₄) = s₄ := run_comp (run_comp2 h₁ h₂ h₃) h₄

private theorem Installed.seq3_parts {k : Nat} {B : Block 3} {C₀ C₁ C₂ : Block k}
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin k → Nat}
    (h : Installed (seq3 B C₀ C₁ C₂) p base exits)
    (h0 : 0 < k ∨ 0 < C₀.len) (h1 : 0 < k ∨ 0 < C₁.len) (h2 : 0 < k ∨ 0 < C₂.len) :
    let b0 := base + B.len
    let b1 := b0 + C₀.len
    let b2 := b1 + C₁.len
    Installed B p base (exits3 (entry C₀ b0 exits) (entry C₁ b1 exits) (entry C₂ b2 exits)) ∧
      Installed C₀ p b0 exits ∧ Installed C₁ p b1 exits ∧ Installed C₂ p b2 exits := by
  obtain ⟨he, hb, hg⟩ := h
  simp only [seq3] at hb hg
  let b0 := base + B.len
  let b1 := b0 + C₀.len
  let b2 := b1 + C₁.len
  have hc0 : Installed C₀ p b0 exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B.len + j) (by omega)
    rw [show base + (B.len + j) = b0 + j by omega] at hr
    rw [hr, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by rw [B.rows_length]; omega),
      List.getElem?_append_left (by rw [B.rows_length, C₀.rows_length]; omega)]
    simp [B.rows_length, b0]⟩
  have hc1 : Installed C₁ p b1 exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B.len + C₀.len + j) (by omega)
    rw [show base + (B.len + C₀.len + j) = b1 + j by omega] at hr
    rw [hr, List.append_assoc,
      List.getElem?_append_right (by simp [B.rows_length, C₀.rows_length]),
      List.getElem?_append_left (by simp [B.rows_length, C₀.rows_length, C₁.rows_length]; omega)]
    simp [B.rows_length, C₀.rows_length, b0, b1]⟩
  have hc2 : Installed C₂ p b2 exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B.len + C₀.len + C₁.len + j) (by omega)
    rw [show base + (B.len + C₀.len + C₁.len + j) = b2 + j by omega] at hr
    rw [hr, List.getElem?_append_right (by simp [B.rows_length, C₀.rows_length, C₁.rows_length]; omega)]
    simp only [List.length_append, B.rows_length, C₀.rows_length, C₁.rows_length]
    rw [show B.len + C₀.len + C₁.len + j - (B.len + C₀.len + C₁.len) = j by omega]⟩
  refine ⟨⟨fun | ⟨0, _⟩ => hc0.entry_lt h0 | ⟨1, _⟩ => hc1.entry_lt h1 | ⟨_ + 2, _⟩ => hc2.entry_lt h2,
    by omega, fun j hj => ?_⟩, hc0, hc1, hc2⟩
  rw [hg j (by omega), List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by rw [B.rows_length]; exact hj)]

private theorem Installed.loop2_body {body : Block 3} {p : BinaryMachine.Program}
    {base : Nat} {exits : Fin 2 → Nat} (hpos : 0 < body.len)
    (h : Installed (loop2 body) p base exits) :
    Installed body p base (exits3 (exits 0) (exits 1) base) :=
  ⟨fun
    | ⟨0, _⟩ => h.1 0
    | ⟨1, _⟩ => h.1 1
    | ⟨_ + 2, _⟩ => by simp only [exits3]; have := h.2.1; simp [loop2] at this; omega,
   h.2.1, h.2.2⟩

private theorem gotoExit_execV {k : Nat} (i : Fin k) {p : BinaryMachine.Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (gotoExit i) p base exits)
    (l a r : V) (ha : a < 3) :
    ArithmeticExecution.run ((Encodable.encode p : Nat) : V) (state (base : V) l a r) 1 =
      state (exits i : V) l a r := by
  rcases sym_lt_three a ha with rfl | rfl | rfl
  · exact run_one_of_next (by simpa [gotoExit, ArithmeticExecution.action] using branch3_stepV_0 h l r)
  · exact run_one_of_next (by simpa [gotoExit, ArithmeticExecution.action] using branch3_stepV_1 h l r)
  · exact run_one_of_next (by simpa [gotoExit, ArithmeticExecution.action] using branch3_stepV_2 h l r)

private theorem haltBool_evalV (b : Bool) {p : BinaryMachine.Program} {base : Nat}
    (h : Installed (Block.haltBool b) p base Fin.elim0)
    {x t T l a r : V} (ha : a < 3) (ht : t + 1 ≤ T)
    (hrun : ArithmeticExecution.run ((Encodable.encode p : Nat) : V) (init x) t =
      state (base : V) l a r) :
    ArithmeticEvaluator.evaluate ((Encodable.encode p : Nat) : V) x T = if b then 2 else 1 := by
  let ep : V := ((Encodable.encode p : Nat) : V)
  have hb1_lt : base + 1 < p.length := by have := h.2.1; simp [Block.haltBool] at this; omega
  have hrow0 : p[base]? = some (constRow (base + 1) (if b then 5 else 4)) := by
    simpa [Block.haltBool] using h.2.2 0 (by simp [Block.haltBool])
  have hrow1 : p[base + 1]? = some (constRow base 0) := by
    simpa [Block.haltBool] using h.2.2 1 (by simp [Block.haltBool])
  have hstep : ArithmeticExecution.next ep (state (base : V) l a r) =
      state ((base + 1 : Nat) : V) l (if b then 2 else 1) r := by
    have hatom : Installed (Block.atom (if b then 5 else 4)) p base (exits1 (base + 1)) :=
      ⟨fun _ => hb1_lt, by simp [Block.atom]; omega, fun j hj => by
        obtain rfl : j = 0 := by simp [Block.atom] at hj; omega
        simpa [Block.atom] using hrow0⟩
    have hn := atom_stepV hatom l a r ha
    cases b <;> simpa [ep, exits1_app, ArithmeticExecution.action] using hn
  have hrun1 : ArithmeticExecution.run ep (init x) (t + 1) =
      state ((base + 1 : Nat) : V) l (if b then 2 else 1) r := by
    rw [run_succ, hrun, hstep]
  have hobs : ArithmeticExecution.observe ep
      (state ((base + 1 : Nat) : V) l (if b then 2 else 1) r) = if b then 2 else 1 := by
    cases b
    · have hins : instruction ep ((base : V) + 1) 1 = ⟪(base : V), (0 : V)⟫ + 1 := by
        have h := instruction_natCast (V := V) p (base + 1) (some false)
        simpa [ep, encode_false_V, BinaryMachine.lookup, hrow1, constRow,
          Encodable.encode_some, Encodable.encode_prod_val, pair_natCast, Nat.cast_add] using h
      simp [ArithmeticExecution.observe, hins, sndIdx]
    · have hins : instruction ep ((base : V) + 1) 2 = ⟪(base : V), (0 : V)⟫ + 1 := by
        have h := instruction_natCast (V := V) p (base + 1) (some true)
        simpa [ep, encode_true_V, BinaryMachine.lookup, hrow1, constRow,
          Encodable.encode_some, Encodable.encode_prod_val, pair_natCast, Nat.cast_add] using h
      simp [ArithmeticExecution.observe, hins, sndIdx]
  have hev1 : ArithmeticEvaluator.evaluate ep x (t + 1) = if b then 2 else 1 := by
    rw [ArithmeticEvaluator.evaluate, hrun1, hobs]
  have hne : ArithmeticEvaluator.evaluate ep x (t + 1) ≠ 0 := by
    rw [hev1]; cases b <;> norm_num
  exact (evaluate_mono ht hne).trans hev1

/-! ### Positive-Length Lemmas for Block Entry Simplification -/

private theorem scanRightZero_len_pos : 0 < scanRightZero.len := by simp [scanRightZero]
private theorem scanLeftZero_len_pos : 0 < scanLeftZero.len := by simp [scanLeftZero]
private theorem popLeftBit_len_pos : 0 < popLeftBit.len := by simp [popLeftBit, scanLeftZero, scanRightZero]
private theorem wipeLeft_len_pos : 0 < wipeLeft.len := by simp [wipeLeft, popLeftBit_len_pos]
private theorem appendRightBit_len_pos (b : Bool) : 0 < (appendRightBit b).len := by
  simp [appendRightBit, scanRightZero, scanLeftZero]
private theorem popRightBit_len_pos : 0 < popRightBit.len := by
  simp [popRightBit, scanRightZero, scanLeftZero]
private theorem wipeRight_len_pos : 0 < wipeRight.len := by simp [wipeRight, popRightBit_len_pos]
private theorem moveRightToLeft_len_pos (d : Nat) : 0 < (moveRightToLeft d).len := by
  simp [moveRightToLeft, popRightBit_len_pos]
private theorem moveLeftToRight_len_pos (d : Nat) : 0 < (moveLeftToRight d).len := by
  simp [moveLeftToRight, popLeftBit_len_pos]
private theorem copyNextToLeft_len_pos : 0 < copyNextToLeft.len := by
  simp [copyNextToLeft, crossRight, repSeq]
private theorem markOneTwo_len_pos : 0 < markOneTwo.len := by simp [markOneTwo]
private theorem restoreOnes_len_pos : 0 < restoreOnes.len := by simp [restoreOnes]
private theorem evalZeroAssign_len_pos : 0 < evalZeroAssign.len := by
  simp [evalZeroAssign, phase0Parse, appendRightBit, scanRightZero]
private theorem restrictTransducer_len_pos (d : Nat) (bit : Bool) : 0 < (restrictTransducer d bit).len := by
  simp [restrictTransducer, popLeftBit_len_pos]
private theorem simBounded_len_pos (e c k : Nat) : 0 < (simBounded e c k).len := by
  simp [simBounded, buildFuelUnary, buildFuelPre, copyNextToLeft_len_pos]
private theorem tryCandidateBlock_len_pos (w : Nat) : 0 < (tryCandidateBlock w).len := by
  simp [tryCandidateBlock, copyNextToLeft_len_pos]
private theorem tryCandidatesList_len_pos : ∀ ws : List Nat, 0 < (tryCandidatesList ws).len
  | [] => by simp [tryCandidatesList]
  | w :: ws => by simp [tryCandidatesList, tryCandidateBlock_len_pos w]

/-! ### Tape Layout (`anchorCfg`) and Primitive Field Gadgets -/

/-- Internal Turing configuration `(q, l, head(s), tail(s))` focused at the front of `s`. -/
noncomputable def cfgV (q l s : V) : V := state q l (fstIdx s) (sndIdx s)
/-- Internal Turing configuration `(q, tail(xs), head(xs), R)` focused at the front of `xs`. -/
noncomputable def leftViewV (q xs R : V) : V := state q (sndIdx xs) (fstIdx xs) R
/-- Internal cons-vector of `B` blank (`0`) cells. -/
noncomputable def blanksV (B : V) : V := repeatCons 0 B 0

instance cfgV_definable : 𝚺ᴬ₁-Function₃[V] cfgV := by unfold cfgV; definability
instance leftViewV_definable : 𝚺ᴬ₁-Function₃[V] leftViewV := by unfold leftViewV; definability
instance blanksV_definable : 𝚺ᴬ₁-Function₁[V] blanksV := by unfold blanksV; definability

/-- `cfgV q l (a ∷ s) = state q l a s`. -/
@[simp] theorem cfgV_cons (q l a s : V) : cfgV q l (a ∷ s) = state q l a s := by simp [cfgV]
/-- `leftViewV q (a ∷ xs) R = state q xs a R`. -/
@[simp] theorem leftViewV_cons (q a xs R : V) : leftViewV q (a ∷ xs) R = state q xs a R := by
  simp [leftViewV]

/-- First cell of `blanksV B` is always `0`. -/
@[simp] theorem fstIdx_blanksV (B : V) : fstIdx (blanksV B) = 0 := by
  rcases zero_or_succ B with rfl | ⟨B, rfl⟩
  · simp [blanksV, fstIdx, pi₁_zero]
  · simp [blanksV]

/-- Tail of `blanksV B` is `blanksV (B - 1)`. -/
@[simp] theorem sndIdx_blanksV (B : V) : sndIdx (blanksV B) = blanksV (B - 1) := by
  rcases zero_or_succ B with rfl | ⟨B, rfl⟩
  · simp [blanksV, sndIdx, pi₂_zero]
  · simp [blanksV]

/-- Adjoining `0` to `blanksV B` yields `blanksV (B + 1)`. -/
@[simp] theorem zero_adjoin_blanksV (B : V) : (0 : V) ∷ blanksV B = blanksV (B + 1) := by
  simp [blanksV]

/-- Commutation identity `repeatCons a u (a ∷ ys) = a ∷ repeatCons a u ys`. -/
theorem repeatCons_comm_V (a u ys : V) : repeatCons a u (a ∷ ys) = a ∷ repeatCons a u ys := by
  induction u using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => simp
  case succ u ih => simp [ih]

/-- Additive splitting `repeatCons a (m + n) ys = repeatCons a m (repeatCons a n ys)`. -/
theorem repeatCons_add_V (a m n ys : V) :
    repeatCons a (m + n) ys = repeatCons a m (repeatCons a n ys) := by
  induction m using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => simp
  case succ m ih => simp [add_right_comm m 1 n, ih]

/-- Right-anchor suffix encoding empty or non-empty field `v` followed by `bR` blanks. -/
noncomputable def rightEnd (v bR : V) : V :=
  if v = 0 then blanksV bR else 0 ∷ vecApp v (blanksV bR)

/-- Concatenate intermediate `{1, 2}+` fields `mid` separated by `0`s with trailing right anchor `v` and blanks `bR`. -/
noncomputable def chainRight : List V → V → V → V
  | [], v, bR => vecApp v (blanksV bR)
  | [w], v, bR => vecApp w (rightEnd v bR)
  | w :: w₂ :: ws, v, bR => vecApp w (0 ∷ chainRight (w₂ :: ws) v bR)

/-- Accumulate intermediate fields `mid` reversed onto the left tape `baseL`. -/
noncomputable def fieldsLeft : List V → V → V
  | [], baseL => baseL
  | w :: ws, baseL => fieldsLeft ws (revApp w (0 ∷ baseL))

/-- Canonical left-anchor tape configuration `(q, rev(u) ++ 0^{bL}, 0, mid ++ 0 ++ v ++ 0^{bR})`. -/
noncomputable def anchorCfg (q : Nat) (u bL : V) (mid : List V) (v bR : V) : V :=
  state (q : V) (revApp u (blanksV bL)) 0 (chainRight mid v bR)


private local instance binarySymbols_rel_definable :
    Language.DefinableRel ℒₒᵣ (BinarySymbols : V → V → Prop) := by
  dsimp only [Language.DefinableRel, BinarySymbols]; definability

private local instance rightEnd_definable : Language.DefinableFunction₂ ℒₒᵣ (rightEnd : V → V → V) := by
  change Language.Definable ℒₒᵣ fun w : Fin 3 → V => w 0 = rightEnd (w 1) (w 2)
  refine Language.Definable.of_iff
    (Q := fun w : Fin 3 → V =>
      (w 1 = 0 ∧ w 0 = blanksV (w 2)) ∨ (w 1 ≠ 0 ∧ w 0 = 0 ∷ vecApp (w 1) (blanksV (w 2)))) ?_ ?_
  · definability
  · intro w; by_cases hv : w 1 = 0 <;> simp [rightEnd, hv]

private local instance chainRight_definable :
    ∀ (mid : List V), Language.DefinableFunction₂ ℒₒᵣ (chainRight mid)
  | [] => by change Language.DefinableFunction₂ ℒₒᵣ (fun v bR => vecApp v (blanksV bR)); definability
  | [w] => by change Language.DefinableFunction₂ ℒₒᵣ (fun v bR => vecApp w (rightEnd v bR)); definability
  | w :: w₂ :: ws => by
      have := chainRight_definable (w₂ :: ws)
      change Language.DefinableFunction₂ ℒₒᵣ (fun v bR => vecApp w (0 ∷ chainRight (w₂ :: ws) v bR)); definability

private local instance fieldsLeft_definable :
    ∀ (mid : List V), Language.DefinableFunction₁ ℒₒᵣ (fieldsLeft mid)
  | [] => by change Language.DefinableFunction₁ ℒₒᵣ (fun baseL => baseL); definability
  | w :: ws => by
      have := fieldsLeft_definable ws
      change Language.DefinableFunction₁ ℒₒᵣ (fun baseL => fieldsLeft ws (revApp w (0 ∷ baseL))); definability

private local instance anchorCfg_definable (q : Nat) (mid : List V) :
    Language.DefinableFunction₄ ℒₒᵣ (fun u bL v bR : V => anchorCfg q u bL mid v bR) := by
  unfold anchorCfg; definability

private def DPred {k : Nat} (P : (Fin k → V) → Prop) : Prop := Language.Definable ℒₒᵣ P
private def DFun {k : Nat} (f : (Fin k → V) → V) : Prop := Language.DefinableFunction ℒₒᵣ f

section FastDef
open Language
variable {k : Nat} {a b c d : (Fin k → V) → V} {R S : (Fin k → V) → Prop}
private theorem df_proj (i : Fin k) : DFun (fun w : Fin k → V => w i) := DefinableFunction.projection i
private theorem df_const (c : V) : DFun (fun _ : Fin k → V => c) := DefinableFunction.const c
private theorem df_add (ha : DFun a) (hb : DFun b) : DFun (fun v => a v + b v) := DefinableFunction₂.comp ha hb
private theorem df_mul (ha : DFun a) (hb : DFun b) : DFun (fun v => a v * b v) := DefinableFunction₂.comp ha hb
private theorem df_sub (ha : DFun a) (hb : DFun b) : DFun (fun v => a v - b v) := DefinableFunction₂.comp ha hb
private theorem df_adj (ha : DFun a) (hb : DFun b) : DFun (fun v => a v ∷ b v) := DefinableFunction₂.comp ha hb
private theorem df_pair (ha : DFun a) (hb : DFun b) : DFun (fun v => ⟪a v, b v⟫) := DefinableFunction₂.comp ha hb
private theorem df_pi1 (ha : DFun a) : DFun (fun v => π₁ (a v)) := DefinableFunction₁.comp ha
private theorem df_pi2 (ha : DFun a) : DFun (fun v => π₂ (a v)) := DefinableFunction₁.comp ha
private theorem df_len (ha : DFun a) : DFun (fun v => len (a v)) := DefinableFunction₁.comp ha
private theorem df_vapp (ha : DFun a) (hb : DFun b) : DFun (fun v => vecApp (a v) (b v)) := DefinableFunction₂.comp ha hb
private theorem df_rapp (ha : DFun a) (hb : DFun b) : DFun (fun v => revApp (a v) (b v)) := DefinableFunction₂.comp ha hb
private theorem df_vrev (ha : DFun a) : DFun (fun v => vecRev (a v)) := DefinableFunction₁.comp ha
private theorem df_blks (ha : DFun a) : DFun (fun v => blanksV (a v)) := DefinableFunction₁.comp ha
private theorem df_state (ha : DFun a) (hb : DFun b) (hc : DFun c) (hd : DFun d) : DFun (fun v => state (a v) (b v) (c v) (d v)) := DefinableFunction₄.comp ha hb hc hd
private theorem df_run (ha : DFun a) (hb : DFun b) (hc : DFun c) : DFun (fun v => ArithmeticExecution.run (a v) (b v) (c v)) := DefinableFunction₃.comp ha hb hc
private theorem df_runP (p : BinaryMachine.Program) (ha : DFun a) (hb : DFun b) : DFun (fun v => runP p (a v) (b v)) := df_run (df_const _) ha hb
private theorem df_cfgV (ha : DFun a) (hb : DFun b) (hc : DFun c) : DFun (fun v => cfgV (a v) (b v) (c v)) := DefinableFunction₃.comp ha hb hc
private theorem df_lvV (ha : DFun a) (hb : DFun b) (hc : DFun c) : DFun (fun v => leftViewV (a v) (b v) (c v)) := DefinableFunction₃.comp ha hb hc
private theorem df_rep (ha : DFun a) (hb : DFun b) (hc : DFun c) : DFun (fun v => repeatCons (a v) (b v) (c v)) := DefinableFunction₃.comp ha hb hc
private theorem df_lbl (ha : DFun a) : DFun (fun v => label (a v)) := DefinableFunction₁.comp ha
private theorem df_ltp (ha : DFun a) : DFun (fun v => leftTape (a v)) := DefinableFunction₁.comp ha
private theorem df_hd (ha : DFun a) : DFun (fun v => head (a v)) := DefinableFunction₁.comp ha
private theorem df_rtp (ha : DFun a) : DFun (fun v => rightTape (a v)) := DefinableFunction₁.comp ha
private theorem df_snd (ha : DFun a) : DFun (fun v => sndIdx (a v)) := DefinableFunction₁.comp ha
private theorem df_rend (ha : DFun a) (hb : DFun b) : DFun (fun v => rightEnd (a v) (b v)) := DefinableFunction₂.comp ha hb
private theorem df_tok (ha : DFun a) (hb : DFun b) (hc : DFun c) : DFun (fun v => tokFrom (a v) (b v) (c v)) := DefinableFunction₃.comp ha hb hc
private theorem df_rpn (ha : DFun a) (hb : DFun b) (hc : DFun c) : DFun (fun v => rpnEval (a v) (b v) (c v)) := DefinableFunction₃.comp ha hb hc
private theorem df_rest (bit : Bool) (ha : DFun a) (hb : DFun b) (hc : DFun c) : DFun (fun v => restFrom bit (a v) (b v) (c v)) := DefinableFunction₃.comp ha hb hc
private theorem df_cr (mid : List V) (ha : DFun a) (hb : DFun b) : DFun (fun v => chainRight mid (a v) (b v)) := DefinableFunction₂.comp ha hb
private theorem df_fl (mid : List V) (ha : DFun a) : DFun (fun v => fieldsLeft mid (a v)) := DefinableFunction₁.comp ha
private theorem df_acfg (q : Nat) (mid : List V) (ha : DFun a) (hb : DFun b) (hc : DFun c) (hd : DFun d) : DFun (fun v => anchorCfg q (a v) (b v) mid (c v) (d v)) :=
  DefinableFunction₄.comp (F := fun u bL v bR => anchorCfg q u bL mid v bR) ha hb hc hd
private theorem df_inp (ha : DFun a) : DFun (fun v => input (a v)) := DefinableFunction₁.comp ha
private theorem df_evf (ha : DFun a) (hb : DFun b) : DFun (fun v => evalFormulaHFS (a v) (b v)) := DefinableFunction₂.comp ha hb
private theorem df_ar (ha : DFun a) : DFun (fun v => arityHFS (a v)) := DefinableFunction₁.comp ha
private theorem df_wlen (ha : DFun a) : DFun (fun v => WordNormalization.length (a v)) := DefinableFunction₁.comp ha
private theorem dp_all {P : (Fin k → V) → V → Prop} (hP : DPred fun w => P (w ·.succ) (w 0)) : DPred (fun v => ∀ x, P v x) := Definable.all hP
private theorem dp_exs {P : (Fin k → V) → V → Prop} (hP : DPred fun w => P (w ·.succ) (w 0)) : DPred (fun v => ∃ x, P v x) := Definable.exs hP
private theorem dp_imp (hR : DPred R) (hS : DPred S) : DPred (fun v => R v → S v) := Definable.imp hR hS
private theorem dp_and (hR : DPred R) (hS : DPred S) : DPred (fun v => R v ∧ S v) := Definable.and hR hS
private theorem dp_or (hR : DPred R) (hS : DPred S) : DPred (fun v => R v ∨ S v) := Definable.or hR hS
private theorem dp_not (hR : DPred R) : DPred (fun v => ¬R v) := Definable.not hR
private theorem dp_const (p : Prop) : DPred (fun _ : Fin k → V => p) := Definable.const p
private theorem dp_eq (ha : DFun a) (hb : DFun b) : DPred (fun v => a v = b v) := DefinableRel.comp ha hb
private theorem dp_le (ha : DFun a) (hb : DFun b) : DPred (fun v => a v ≤ b v) := DefinableRel.comp ha hb
private theorem dp_lt (ha : DFun a) (hb : DFun b) : DPred (fun v => a v < b v) := DefinableRel.comp ha hb
private theorem dp_ne (ha : DFun a) (hb : DFun b) : DPred (fun v => a v ≠ b v) := Definable.not (dp_eq ha hb)
private theorem dp_bs (ha : DFun a) (hb : DFun b) : DPred (fun v => BinarySymbols (a v) (b v)) := DefinableRel.comp ha hb
end FastDef

/-- Invariant asserting every intermediate field in `mid` is a nonempty `{1, 2}+` tape vector. -/
def ValidMid (mid : List V) : Prop :=
  ∀ w ∈ mid, BinarySymbols w (len w) ∧ 1 ≤ len w

/-- Step-count measure `∑_{w ∈ mid} (len w + 2)` for crossing intermediate fields `mid`. -/
noncomputable def midSteps : List V → V
  | [] => 0
  | w :: ws => (len w + 2) + midSteps ws

private theorem binarySymbols_pos_adjoin {w m : V} (hw : BinarySymbols w m) (hm : 1 ≤ m) :
    ∃ a tl : V, (a = 1 ∨ a = 2) ∧ w = a ∷ tl ∧ BinarySymbols tl (m - 1) ∧ m = (m - 1) + 1 := by
  obtain ⟨m', rfl⟩ := le_iff_exists_add.mp hm
  have hw' : BinarySymbols w (m' + 1) := by simpa [add_comm 1 m'] using hw
  obtain ⟨b, hb, tl, rfl, htl⟩ := (binarySymbols_succ w m').mp hw'
  have hsub : 1 + m' - 1 = m' := by rw [add_comm 1 m']; exact add_tsub_cancel_right m' 1
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb) with rfl | rfl
  · exact ⟨1, tl, Or.inl rfl, by simp, hsub.symm ▸ htl, by rw [hsub, add_comm]⟩
  · exact ⟨2, tl, Or.inr rfl, by simp [one_add_one_eq_two], hsub.symm ▸ htl, by rw [hsub, add_comm]⟩

private theorem scanRightZero_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed scanRightZero p base exits) {w m : V} (hw : BinarySymbols w m)
    (L tail : V) (htail : fstIdx tail = 0) :
    ArithmeticExecution.run ((Encodable.encode p : Nat) : V)
      (cfgV (base : V) L (vecApp w tail)) (m + 1) =
      state (exits 0 : V) (revApp w L) 0 (sndIdx tail) := by
  have hb := h.loop (by decide)
  suffices ∀ m : V, ∀ w L : V, BinarySymbols w m →
      ArithmeticExecution.run ((Encodable.encode p : Nat) : V)
        (cfgV (base : V) L (vecApp w tail)) (m + 1) =
        state (exits 0 : V) (revApp w L) 0 (sndIdx tail) from this m w L hw
  intro m0
  induction m0 using peano_induction
  · change DPred _; fast_pred
  case zero =>
    intro w0 L0 hw0
    obtain rfl : w0 = 0 := (binarySymbols_zero w0).mp hw0
    simpa [cfgV, htail, ArithmeticExecution.action] using run_one_of_next (branch3_stepV_0 hb L0 (sndIdx tail))
  case succ m0 ih =>
    intro w0 L0 hw0
    obtain ⟨b, hb2, tl, rfl, htl⟩ := (binarySymbols_succ w0 m0).mp hw0
    have hstep : ArithmeticExecution.next ((Encodable.encode p : Nat) : V)
        (cfgV (base : V) L0 ((b + 1) ∷ vecApp tl tail)) =
        cfgV (base : V) ((b + 1) ∷ L0) (vecApp tl tail) := by
      rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb2) with rfl | rfl
      · simpa [cfgV, ArithmeticExecution.action] using branch3_stepV_1 hb L0 (vecApp tl tail)
      · simpa [cfgV, one_add_one_eq_two, ArithmeticExecution.action] using
          branch3_stepV_2 hb L0 (vecApp tl tail)
    rw [vecApp_adjoin, show m0 + 1 + 1 = (m0 + 1) + 1 from rfl, run_succ_front, hstep,
      ih tl ((b + 1) ∷ L0) htl, revApp_adjoin]

private theorem scanLeftZero_ind_definable (ep q0 q1 tail : V) :
    Language.DefinablePred ℒₒᵣ fun m0 : V =>
      ∀ u R : V, BinarySymbols u m0 →
        ArithmeticExecution.run ep (leftViewV q0 (vecApp u tail) R) (m0 + 1) =
          state q1 (sndIdx tail) 0 (revApp u R) :=
  lang_definable_of_hierarchy (Γ := 𝚷ᴬ₁) (by definability)

private theorem scanLeftZero_vecApp [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed scanLeftZero p base exits) {u m : V} (hu : BinarySymbols u m)
    (tail R : V) (htail : fstIdx tail = 0) :
    ArithmeticExecution.run ((Encodable.encode p : Nat) : V)
      (leftViewV (base : V) (vecApp u tail) R) (m + 1) =
      state (exits 0 : V) (sndIdx tail) 0 (revApp u R) := by
  have hb := h.loop (by decide)
  suffices ∀ m : V, ∀ u R : V, BinarySymbols u m →
      ArithmeticExecution.run ((Encodable.encode p : Nat) : V)
        (leftViewV (base : V) (vecApp u tail) R) (m + 1) =
        state (exits 0 : V) (sndIdx tail) 0 (revApp u R) from this m u R hu
  intro m0
  induction m0 using peano_induction
  · exact scanLeftZero_ind_definable _ _ _ _
  case zero =>
    intro u0 R0 hu0
    obtain rfl : u0 = 0 := (binarySymbols_zero u0).mp hu0
    simpa [leftViewV, htail, ArithmeticExecution.action] using
      run_one_of_next (branch3_stepV_0 hb (sndIdx tail) R0)
  case succ m0 ih =>
    intro u0 R0 hu0
    obtain ⟨b, hb2, tl, rfl, htl⟩ := (binarySymbols_succ u0 m0).mp hu0
    have hstep : ArithmeticExecution.next ((Encodable.encode p : Nat) : V)
        (leftViewV (base : V) ((b + 1) ∷ vecApp tl tail) R0) =
        leftViewV (base : V) (vecApp tl tail) ((b + 1) ∷ R0) := by
      rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb2) with rfl | rfl
      · simpa [leftViewV, ArithmeticExecution.action] using branch3_stepV_1 hb (vecApp tl tail) R0
      · simpa [leftViewV, one_add_one_eq_two, ArithmeticExecution.action] using
          branch3_stepV_2 hb (vecApp tl tail) R0
    rw [vecApp_adjoin, show m0 + 1 + 1 = (m0 + 1) + 1 from rfl, run_succ_front, hstep,
      ih tl ((b + 1) ∷ R0) htl, revApp_adjoin]

private theorem revApp_vecRev_eq (w R : V) : revApp (vecRev w) R = vecApp w R := by
  rw [revApp, vecRev_vecRev]

private theorem scanLeftZero_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed scanLeftZero p base exits) {w m : V} (hw : BinarySymbols w m)
    (tail R : V) (htail : fstIdx tail = 0) :
    ArithmeticExecution.run ((Encodable.encode p : Nat) : V)
      (leftViewV (base : V) (revApp w tail) R) (m + 1) =
      state (exits 0 : V) (sndIdx tail) 0 (vecApp w R) := by
  simpa [revApp, revApp_vecRev_eq] using scanLeftZero_vecApp h (binarySymbols_vecRev hw) tail R htail

private theorem crossOneRight_step [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed ((Block.atom 2).seq scanRightZero) p base exits)
    {w m : V} (hw : BinarySymbols w m) (L tail : V) (htail : fstIdx tail = 0) :
    ArithmeticExecution.run ((Encodable.encode p : Nat) : V)
      (state (base : V) L 0 (vecApp w tail)) (m + 2) =
      state (exits 0 : V) (revApp w (0 ∷ L)) 0 (sndIdx tail) := by
  have ha := h.seq_left (Or.inl (by decide))
  have hs := h.seq_right
  have hent : entry scanRightZero (base + 1) exits = base + 1 := entry_of_pos scanRightZero_len_pos _ _
  have h1 : ArithmeticExecution.run ((Encodable.encode p : Nat) : V)
      (state (base : V) L 0 (vecApp w tail)) 1 =
      cfgV ((base + 1 : Nat) : V) (0 ∷ L) (vecApp w tail) := by
    apply run_one_of_next
    simpa [exits1_app, hent, cfgV, ArithmeticExecution.action] using
      atom_stepV ha L 0 (vecApp w tail) (by norm_num)
  rw [show m + 2 = 1 + (m + 1) by oring]
  exact run_comp h1 (scanRightZero_execV hs hw (0 ∷ L) tail htail)

private theorem crossOneLeft_step [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed ((Block.atom 1).seq scanLeftZero) p base exits)
    {w m : V} (hw : BinarySymbols w m) (tail R : V) (htail : fstIdx tail = 0) :
    ArithmeticExecution.run ((Encodable.encode p : Nat) : V)
      (state (base : V) (revApp w tail) 0 R) (m + 2) =
      state (exits 0 : V) (sndIdx tail) 0 (vecApp w (0 ∷ R)) := by
  have ha := h.seq_left (Or.inl (by decide))
  have hs := h.seq_right
  have hent : entry scanLeftZero (base + 1) exits = base + 1 := entry_of_pos scanLeftZero_len_pos _ _
  have h1 : ArithmeticExecution.run ((Encodable.encode p : Nat) : V)
      (state (base : V) (revApp w tail) 0 R) 1 =
      leftViewV ((base + 1 : Nat) : V) (revApp w tail) (0 ∷ R) := by
    apply run_one_of_next
    simpa [exits1_app, hent, leftViewV, ArithmeticExecution.action] using
      atom_stepV ha (revApp w tail) 0 R (by norm_num)
  rw [show m + 2 = 1 + (m + 1) by oring]
  exact run_comp h1 (scanLeftZero_execV hs hw tail (0 ∷ R) htail)

private theorem fstIdx_rightEnd (v bR : V) : fstIdx (rightEnd v bR) = 0 := by
  by_cases hv : v = 0 <;> simp [rightEnd, hv]

private theorem sndIdx_rightEnd (v bR : V) :
    sndIdx (rightEnd v bR) = vecApp v (blanksV (if v = 0 then bR - 1 else bR)) := by
  by_cases hv : v = 0 <;> simp [rightEnd, hv]

private theorem zero_adjoin_vecApp_eq_rightEnd (v bR : V) :
    0 ∷ vecApp v (blanksV bR) = rightEnd v (if v = 0 then bR + 1 else bR) := by
  by_cases hv : v = 0 <;> simp [rightEnd, hv]

private theorem crossRight_execV [V↓[ℒₒᵣ] ⊧* Peano] {p : BinaryMachine.Program} :
    ∀ (mid : List V) {base : Nat} {exits : Fin 1 → Nat},
      Installed (crossRight mid.length) p base exits →
      ValidMid mid → ∀ (L v bR : V),
        ∃ bR' : V,
          runP p (state (entry (crossRight mid.length) base exits : V) L 0 (chainRight mid v bR))
            (midSteps mid) =
          state (exits 0 : V) (fieldsLeft mid L) 0 (vecApp v (blanksV bR'))
  | [], base, exits, _, _, L, v, bR => ⟨bR, by simp [crossRight, repSeq, chainRight, fieldsLeft, midSteps]⟩
  | [w], base, exits, h, hmid, L, v, bR => by
      have hw := (hmid w (by simp)).1
      have hent : entry (crossRight [w].length) base exits = base := by
        simp [crossRight, repSeq, entry]
      have h1 := crossOneRight_step (h.seq_left (Or.inl (by decide))) hw L (rightEnd v bR)
        (fstIdx_rightEnd v bR)
      refine ⟨if v = 0 then bR - 1 else bR, ?_⟩
      rw [hent]
      simpa [repSeq, sndIdx_rightEnd, chainRight, fieldsLeft, midSteps] using h1
  | w :: w₂ :: ws, base, exits, h, hmid, L, v, bR => by
      have hw := (hmid w (by simp)).1
      have hmid' : ValidMid (w₂ :: ws) := fun u hu => hmid u (List.mem_cons_of_mem w hu)
      have hent : entry (crossRight (w :: w₂ :: ws).length) base exits = base := by
        simp [crossRight, repSeq, entry]
      have h1 := crossOneRight_step (h.seq_left (Or.inl (by decide))) hw L
        (0 ∷ chainRight (w₂ :: ws) v bR) (by simp)
      obtain ⟨bR', h2⟩ := crossRight_execV (w₂ :: ws) h.seq_right hmid' (revApp w (0 ∷ L)) v bR
      rw [exits1_app, sndIdx_adjoin] at h1
      have h12 := run_comp h1 (by simpa [crossRight] using h2)
      refine ⟨bR', ?_⟩
      rw [hent]
      simpa [chainRight, fieldsLeft, midSteps] using h12

private theorem Installed.seq_mk {k : Nat} {B₁ : Block 1} {B₂ : Block k}
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin k → Nat}
    (h₁ : Installed B₁ p base (exits1 (entry B₂ (base + B₁.len) exits)))
    (h₂ : Installed B₂ p (base + B₁.len) exits) :
    Installed (B₁.seq B₂) p base exits := by
  refine ⟨h₂.1, by simp [Block.seq]; have := h₂.2.1; omega, fun j hj => ?_⟩
  simp only [Block.seq] at hj ⊢
  by_cases hlt : j < B₁.len
  · rw [h₁.2.2 j hlt, List.getElem?_append_left (by rw [B₁.rows_length]; exact hlt)]
  · have hr := h₂.2.2 (j - B₁.len) (by omega)
    rw [show base + B₁.len + (j - B₁.len) = base + j by omega] at hr
    rw [hr, List.getElem?_append_right (by rw [B₁.rows_length]; omega)]
    simp [B₁.rows_length]

private theorem Installed.repSeq_snoc {B : Block 1} (hpos : 0 < B.len) :
    ∀ (k : Nat) {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat},
      Installed (repSeq (k + 1) B) p base exits →
      Installed (repSeq k B) p base (exits1 (base + k * B.len)) ∧
        Installed B p (base + k * B.len) exits
  | 0, p, base, exits, h => by
      have hB := h.seq_left (Or.inl (by decide))
      have hent0 : entry (repSeq 0 B) (base + B.len) exits = exits 0 := by simp [repSeq]
      have hex : exits1 (exits 0) = exits := by funext ⟨i, hi⟩; match i with | 0 => rfl | _ + 1 => omega
      rw [hent0, hex] at hB
      have hbase_lt : base < p.length := by have := hB.2.1; omega
      exact ⟨⟨fun _ => by simpa using hbase_lt, by simp [repSeq]; omega,
        fun j hj => by simp [repSeq] at hj⟩, by simpa using hB⟩
  | k + 1, p, base, exits, h => by
      have h1 := h.seq_left (Or.inl (by decide))
      have hent1 : entry (repSeq (k + 1) B) (base + B.len) exits = base + B.len := by
        simp [repSeq, entry, Nat.ne_of_gt hpos]
      rw [hent1] at h1
      obtain ⟨hrec, hlast⟩ := Installed.repSeq_snoc hpos k h.seq_right
      have hadd : base + B.len + k * B.len = base + (k + 1) * B.len := by
        rw [Nat.succ_mul]; omega
      rw [hadd] at hrec hlast
      have h1' : Installed B p base
          (exits1 (entry (repSeq k B) (base + B.len) (exits1 (base + (k + 1) * B.len)))) := by
        cases k with
        | zero => simpa [repSeq, entry] using h1
        | succ m => simpa [repSeq, entry, Nat.ne_of_gt hpos] using h1
      exact ⟨Installed.seq_mk h1' hrec, hlast⟩

private theorem crossLeft_execV [V↓[ℒₒᵣ] ⊧* Peano] {p : BinaryMachine.Program} :
    ∀ (mid : List V) {base : Nat} {exits : Fin 1 → Nat},
      Installed (crossLeft mid.length) p base exits →
      ValidMid mid → ∀ (L v bR : V),
        ∃ bR' : V,
          runP p (state (entry (crossLeft mid.length) base exits : V)
              (fieldsLeft mid L) 0 (vecApp v (blanksV bR)))
            (midSteps mid) =
          state (exits 0 : V) L 0 (chainRight mid v bR')
  | [], base, exits, _, _, L, v, bR => ⟨bR, by simp [crossLeft, repSeq, chainRight, fieldsLeft, midSteps]⟩
  | [w], base, exits, h, hmid, L, v, bR => by
      have hw := (hmid w (by simp)).1
      have hent : entry (crossLeft [w].length) base exits = base := by simp [crossLeft, repSeq, entry]
      have h1 := crossOneLeft_step (h.seq_left (Or.inl (by decide))) hw (0 ∷ L)
        (vecApp v (blanksV bR)) (by simp)
      refine ⟨if v = 0 then bR + 1 else bR, ?_⟩
      rw [hent]
      simpa [repSeq, zero_adjoin_vecApp_eq_rightEnd, chainRight, fieldsLeft, midSteps] using h1
  | w :: w₂ :: ws, base, exits, h, hmid, L, v, bR => by
      have hw := (hmid w (by simp)).1
      have hmid' : ValidMid (w₂ :: ws) := fun u hu => hmid u (List.mem_cons_of_mem w hu)
      have hpos1 : 0 < ((Block.atom 1).seq scanLeftZero).len := by simp [scanLeftZero_len_pos]
      obtain ⟨hpre, hlast⟩ := Installed.repSeq_snoc hpos1 (w₂ :: ws).length h
      have hent_all : entry (crossLeft (w :: w₂ :: ws).length) base exits = base := by
        simp [crossLeft, repSeq, entry, Nat.ne_of_gt hpos1]
      have hent_pre : entry (crossLeft (w₂ :: ws).length) base
          (exits1 (base + (w₂ :: ws).length * ((Block.atom 1).seq scanLeftZero).len)) = base := by
        simp [crossLeft, repSeq, entry, Nat.ne_of_gt hpos1]
      obtain ⟨bR', h1⟩ := crossLeft_execV (w₂ :: ws) hpre hmid' (revApp w (0 ∷ L)) v bR
      rw [hent_pre, exits1_app] at h1
      have h2 := crossOneLeft_step hlast hw (0 ∷ L) (chainRight (w₂ :: ws) v bR') (by simp)
      have ht : midSteps (w :: w₂ :: ws) = midSteps (w₂ :: ws) + (len w + 2) := by
        simp [midSteps]; oring
      refine ⟨bR', ?_⟩
      rw [hent_all, fieldsLeft, ht]
      exact run_comp h1 (by simpa [chainRight] using h2)

private theorem crossRight_one_shift [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (crossRight 1) p base exits)
    {w : V} (hw : BinarySymbols w (len w)) (bL : V) (ws : List V) (v bR : V) :
    ∃ bR' : V,
      runP p (anchorCfg base 0 bL (w :: ws) v bR) (len w + 2) =
      anchorCfg (exits 0) w (bL + 1) ws v bR' := by
  have h1 := h.seq_left (Or.inl (by decide))
  cases ws with
  | nil =>
      have hs := crossOneRight_step h1 hw (blanksV bL) (rightEnd v bR) (fstIdx_rightEnd v bR)
      exact ⟨if v = 0 then bR - 1 else bR,
        by simpa [anchorCfg, repSeq, sndIdx_rightEnd, chainRight] using hs⟩
  | cons w₂ ws' =>
      have hs := crossOneRight_step h1 hw (blanksV bL) (0 ∷ chainRight (w₂ :: ws') v bR) (by simp)
      exact ⟨bR, by simpa [anchorCfg, repSeq, chainRight] using hs⟩

private theorem crossLeft_one_shift [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (crossLeft 1) p base exits)
    {u : V} (hu : BinarySymbols u (len u)) (bL : V) (ws : List V) (v bR : V) :
    ∃ bR' : V,
      runP p (anchorCfg base u bL ws v bR) (len u + 2) =
      anchorCfg (exits 0) 0 (bL - 1) (u :: ws) v bR' := by
  have h1 := h.seq_left (Or.inl (by decide))
  cases ws with
  | nil =>
      have hs := crossOneLeft_step h1 hu (blanksV bL) (vecApp v (blanksV bR)) (by simp)
      exact ⟨if v = 0 then bR + 1 else bR,
        by simpa [anchorCfg, repSeq, zero_adjoin_vecApp_eq_rightEnd, chainRight] using hs⟩
  | cons w₁ ws' =>
      have hs := crossOneLeft_step h1 hu (blanksV bL) (chainRight (w₁ :: ws') v bR) (by simp)
      exact ⟨bR, by simpa [anchorCfg, repSeq, chainRight] using hs⟩

@[simp] private theorem entry_atom_seq {k : Nat} (op : Nat) (B : Block k)
    (base : Nat) (exits : Fin k → Nat) :
    entry ((Block.atom op).seq B) base exits = base :=
  entry_of_pos (by simp) base exits

private theorem popLeftBit_nil_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed popLeftBit p base exits) (bL R : V) :
    runP p (state (base : V) (blanksV bL) 0 R) 5 =
      state (exits 0 : V) (blanksV (bL - 1 + 1)) 0 R := by
  have ha1 := h.seq_left (Or.inl (by decide))
  have hr1 := h.seq_right
  have hsl := hr1.seq_left (Or.inl (by decide))
  have hr2 := hr1.seq_right
  have ha2 := hr2.seq_left (Or.inl (by decide))
  obtain ⟨hbr, hg0, _, _⟩ := Installed.seq3_parts hr2.seq_right
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  have s1 : runP p (state (base : V) (blanksV bL) 0 R) 1 =
      leftViewV ((base + 1 : Nat) : V) (blanksV bL) (0 ∷ R) := by
    apply run_one_of_next
    simpa [exits1_app, entry_of_pos (B := scanLeftZero.seq _) (by simp [scanLeftZero_len_pos]),
      leftViewV, ArithmeticExecution.action] using atom_stepV ha1 (blanksV bL) 0 R (by norm_num)
  have s2 := scanLeftZero_execV hsl (by simp : BinarySymbols (0 : V) 0) (blanksV bL) (0 ∷ R) (by simp)
  simp only [revApp_nil, zero_add, exits1_app, sndIdx_blanksV, vecApp_nil, entry_atom_seq] at s2
  have s3 : runP p (state ((base + 1 + scanLeftZero.len : Nat) : V)
        (blanksV (bL - 1)) 0 (0 ∷ R)) 1 =
      state ((base + 1 + scanLeftZero.len + 1 : Nat) : V) (blanksV (bL - 1 + 1)) 0 R := by
    apply run_one_of_next
    simpa [exits1_app, entry, seq3, ArithmeticExecution.action] using
      atom_stepV ha2 (blanksV (bL - 1)) 0 (0 ∷ R) (by norm_num)
  have s4 : runP p (state ((base + 1 + scanLeftZero.len + 1 : Nat) : V) (blanksV (bL - 1 + 1)) 0 R) 1 =
      state ((base + 1 + scanLeftZero.len + 1 + 1 : Nat) : V) (blanksV (bL - 1 + 1)) 0 R := by
    apply run_one_of_next
    simpa [exits3_zero, entry_of_pos (B := gotoExit 0) (by simp),
      ArithmeticExecution.action] using branch3_stepV_0 hbr (blanksV (bL - 1 + 1)) R
  have s5 := gotoExit_execV 0 hg0 (blanksV (bL - 1 + 1)) 0 R (by norm_num)
  rw [show (5 : V) = 1 + 1 + 1 + 1 + 1 by norm_num]
  exact run_comp2 (run_comp2 s1 s2 s3) s4 s5

private theorem popLeftBit_cons_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed popLeftBit p base exits)
    {a u m : V} (ha : a = 1 ∨ a = 2) (hu : BinarySymbols u m) (bL R : V) :
    runP p (state (base : V) (revApp (a ∷ u) (blanksV bL)) 0 R) (2 * m + 7) =
      state (exits (if a = 2 then 2 else 1) : V) (revApp u (blanksV (bL - 1 + 1 + 1))) 0 R := by
  have hau : BinarySymbols (a ∷ u) (m + 1) := by
    rw [binarySymbols_succ]
    rcases ha with rfl | rfl
    · exact ⟨0, by norm_num, u, by simp, hu⟩
    · exact ⟨1, by norm_num, u, by simp [one_add_one_eq_two], hu⟩
  have ha1 := h.seq_left (Or.inl (by decide))
  have hr1 := h.seq_right
  have hsl := hr1.seq_left (Or.inl (by decide))
  have hr2 := hr1.seq_right
  have ha2 := hr2.seq_left (Or.inl (by decide))
  obtain ⟨hbr, _, hc1, hc2⟩ := Installed.seq3_parts hr2.seq_right
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  have s1 : runP p (state (base : V) (revApp (a ∷ u) (blanksV bL)) 0 R) 1 =
      leftViewV ((base + 1 : Nat) : V) (revApp (a ∷ u) (blanksV bL)) (0 ∷ R) := by
    apply run_one_of_next
    simpa [exits1_app, entry_of_pos (B := scanLeftZero.seq _) (by simp [scanLeftZero_len_pos]),
      leftViewV, ArithmeticExecution.action] using
      atom_stepV ha1 (revApp (a ∷ u) (blanksV bL)) 0 R (by norm_num)
  have s2 := scanLeftZero_execV hsl hau (blanksV bL) (0 ∷ R) (by simp)
  simp only [exits1_app, sndIdx_blanksV, vecApp_adjoin, entry_atom_seq] at s2
  have s3 : runP p (state ((base + 1 + scanLeftZero.len : Nat) : V)
        (blanksV (bL - 1)) 0 (a ∷ vecApp u (0 ∷ R))) 1 =
      state ((base + 1 + scanLeftZero.len + 1 : Nat) : V)
        (blanksV (bL - 1 + 1)) a (vecApp u (0 ∷ R)) := by
    apply run_one_of_next
    simpa [exits1_app, entry, seq3, ArithmeticExecution.action] using
      atom_stepV ha2 (blanksV (bL - 1)) 0 (a ∷ vecApp u (0 ∷ R)) (by norm_num)
  rcases ha with rfl | rfl
  · have h12 : ¬((1 : V) = 2) := by norm_num
    have s4 : runP p (state ((base + 1 + scanLeftZero.len + 1 : Nat) : V)
          (blanksV (bL - 1 + 1)) 1 (vecApp u (0 ∷ R))) 1 =
        state ((base + 1 + scanLeftZero.len + 1 + 1 + (gotoExit (0 : Fin 3)).len : Nat) : V)
          (blanksV (bL - 1 + 1)) 0 (vecApp u (0 ∷ R)) := by
      apply run_one_of_next
      simpa [exits3_one, entry_of_pos (B := (Block.atom 2).seq _) (by simp),
        ArithmeticExecution.action] using branch3_stepV_1 hbr (blanksV (bL - 1 + 1)) (vecApp u (0 ∷ R))
    have hc1a := hc1.seq_left (Or.inl (by decide))
    have hc1s := hc1.seq_right.retarget
    have s5 : runP p (state ((base + 1 + scanLeftZero.len + 1 + 1 + (gotoExit (0 : Fin 3)).len : Nat) : V)
          (blanksV (bL - 1 + 1)) 0 (vecApp u (0 ∷ R))) 1 =
        cfgV ((base + 1 + scanLeftZero.len + 1 + 1 + (gotoExit (0 : Fin 3)).len + 1 : Nat) : V)
          (blanksV (bL - 1 + 1 + 1)) (vecApp u (0 ∷ R)) := by
      apply run_one_of_next
      simpa [exits1_app, entry_of_pos (B := scanRightZero.retarget _) (by simp [scanRightZero_len_pos]),
        cfgV, ArithmeticExecution.action] using
        atom_stepV hc1a (blanksV (bL - 1 + 1)) 0 (vecApp u (0 ∷ R)) (by norm_num)
    have s6 := scanRightZero_execV hc1s hu (blanksV (bL - 1 + 1 + 1)) (0 ∷ R) (by simp)
    rw [show 2 * m + 7 = 1 + (m + 1 + 1) + 1 + 1 + 1 + (m + 1) by oring]
    simpa [h12] using run_comp2 (run_comp2 (run_comp s1 s2) s3 s4) s5 s6
  · have s4 : runP p (state ((base + 1 + scanLeftZero.len + 1 : Nat) : V)
          (blanksV (bL - 1 + 1)) 2 (vecApp u (0 ∷ R))) 1 =
        state ((base + 1 + scanLeftZero.len + 1 + 1 + (gotoExit (0 : Fin 3)).len +
          ((Block.atom 2).seq (scanRightZero.retarget (fun _ => (1 : Fin 3)))).len : Nat) : V)
          (blanksV (bL - 1 + 1)) 0 (vecApp u (0 ∷ R)) := by
      apply run_one_of_next
      simpa [exits3_two, entry_of_pos (B := (Block.atom 2).seq _) (by simp),
        ArithmeticExecution.action] using branch3_stepV_2 hbr (blanksV (bL - 1 + 1)) (vecApp u (0 ∷ R))
    have hc2a := hc2.seq_left (Or.inl (by decide))
    have hc2s := hc2.seq_right.retarget
    have s5 : runP p (state ((base + 1 + scanLeftZero.len + 1 + 1 + (gotoExit (0 : Fin 3)).len +
          ((Block.atom 2).seq (scanRightZero.retarget (fun _ => (1 : Fin 3)))).len : Nat) : V)
          (blanksV (bL - 1 + 1)) 0 (vecApp u (0 ∷ R))) 1 =
        cfgV ((base + 1 + scanLeftZero.len + 1 + 1 + (gotoExit (0 : Fin 3)).len +
          ((Block.atom 2).seq (scanRightZero.retarget (fun _ => (1 : Fin 3)))).len + 1 : Nat) : V)
          (blanksV (bL - 1 + 1 + 1)) (vecApp u (0 ∷ R)) := by
      apply run_one_of_next
      simpa [exits1_app, entry_of_pos (B := scanRightZero.retarget _) (by simp [scanRightZero_len_pos]),
        cfgV, ArithmeticExecution.action] using
        atom_stepV hc2a (blanksV (bL - 1 + 1)) 0 (vecApp u (0 ∷ R)) (by norm_num)
    have s6 := scanRightZero_execV hc2s hu (blanksV (bL - 1 + 1 + 1)) (0 ∷ R) (by simp)
    rw [show 2 * m + 7 = 1 + (m + 1 + 1) + 1 + 1 + 1 + (m + 1) by oring]
    simpa using run_comp2 (run_comp2 (run_comp s1 s2) s3 s4) s5 s6

private theorem pushLeftBit_execV [V↓[ℒₒᵣ] ⊧* Peano] (b : Bool)
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pushLeftBit b) p base exits)
    {u m : V} (hu : BinarySymbols u m) (bL R : V) :
    runP p (state (base : V) (revApp u (blanksV bL)) 0 R) (2 * m + 5) =
      state (exits 0 : V) (revApp ((if b then 2 else 1) ∷ u) (blanksV (bL - 1))) 0 R := by
  have hsym : BinarySymbols ((if b then (2 : V) else 1) ∷ u) (m + 1) := by
    rw [binarySymbols_succ]
    cases b
    · exact ⟨0, by norm_num, u, by simp, hu⟩
    · exact ⟨1, by norm_num, u, by simp [one_add_one_eq_two], hu⟩
  have ha1 := h.seq_left (Or.inl (by decide))
  have hr1 := h.seq_right
  have hsl := hr1.seq_left (Or.inl (by decide))
  have hr2 := hr1.seq_right
  have haw := hr2.seq_left (Or.inl (by decide))
  have hsr := hr2.seq_right
  have s1 : runP p (state (base : V) (revApp u (blanksV bL)) 0 R) 1 =
      leftViewV ((base + 1 : Nat) : V) (revApp u (blanksV bL)) (0 ∷ R) := by
    apply run_one_of_next
    simpa [exits1_app, entry_of_pos (B := scanLeftZero.seq _) (by simp [scanLeftZero_len_pos]),
      leftViewV, ArithmeticExecution.action] using
      atom_stepV ha1 (revApp u (blanksV bL)) 0 R (by norm_num)
  have s2 := scanLeftZero_execV hsl hu (blanksV bL) (0 ∷ R) (by simp)
  simp only [exits1_app, sndIdx_blanksV] at s2
  have s3 : runP p (state (entry ((Block.atom (if b then 5 else 4)).seq scanRightZero)
        (base + 1 + scanLeftZero.len) exits : V)
        (blanksV (bL - 1)) 0 (vecApp u (0 ∷ R))) 1 =
      cfgV ((base + 1 + scanLeftZero.len + 1 : Nat) : V)
        (blanksV (bL - 1)) (vecApp ((if b then 2 else 1) ∷ u) (0 ∷ R)) := by
    rw [entry_of_pos (by simp [scanRightZero_len_pos])]
    apply run_one_of_next
    have hn := atom_stepV haw (blanksV (bL - 1)) 0 (vecApp u (0 ∷ R)) (by norm_num)
    cases b <;> simpa [exits1_app, entry_of_pos scanRightZero_len_pos, cfgV,
      ArithmeticExecution.action] using hn
  have s4 := scanRightZero_execV hsr hsym (blanksV (bL - 1)) (0 ∷ R) (by simp)
  rw [show 2 * m + 5 = 1 + (m + 1) + 1 + (m + 1 + 1) by oring]
  simpa using run_comp2 (run_comp s1 s2) s3 s4

private theorem wipeLeft_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed wipeLeft p base exits)
    {u m : V} (hu : BinarySymbols u m) (bL R : V) :
    ∃ t bL' : V, t ≤ (m + 4) * (m + 4) ∧
      runP p (state (base : V) (revApp u (blanksV bL)) 0 R) t =
        state (exits 0 : V) (blanksV bL') 0 R := by
  obtain ⟨hpop, hg0, hg1a, hg1b⟩ := Installed.seq3_parts (h.loop (by simp [popLeftBit_len_pos]))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  suffices ∀ m : V, ∀ u bL : V, BinarySymbols u m →
      ∃ t bL' : V, t ≤ (m + 4) * (m + 4) ∧
        runP p (state (base : V) (revApp u (blanksV bL)) 0 R) t =
          state (exits 0 : V) (blanksV bL') 0 R from this m u bL hu
  intro m0
  induction m0 using peano_induction
  · change DPred _; fast_pred
  case zero =>
    intro u0 bL0 hu0
    obtain rfl : u0 = 0 := (binarySymbols_zero u0).mp hu0
    have s1 := popLeftBit_nil_execV hpop bL0 R
    have s2 := gotoExit_execV 0 hg0 (blanksV (bL0 - 1 + 1)) 0 R (by norm_num)
    refine ⟨5 + 1, bL0 - 1 + 1, by norm_num, ?_⟩
    simpa [exits3_zero, exits2_zero, entry_of_pos (B := gotoExit 0) (by simp)] using run_comp s1 s2
  case succ m0 ih =>
    intro u0 bL0 hu0
    obtain ⟨b, hb2, tl, rfl, htl⟩ := (binarySymbols_succ u0 m0).mp hu0
    have hb_cases : b + 1 = 1 ∨ b + 1 = 2 := by
      rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb2) with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr one_add_one_eq_two
    have s1 := popLeftBit_cons_execV hpop hb_cases htl bL0 R
    have s_loop : runP p (state (base : V) (revApp ((b + 1) ∷ tl) (blanksV bL0)) 0 R) ((2 * m0 + 7) + 1) =
        state (base : V) (revApp tl (blanksV (bL0 - 1 + 1 + 1))) 0 R := by
      rcases hb_cases with h1 | h2
      · rw [h1] at s1 ⊢
        have hne : ¬((1 : V) = 2) := by norm_num
        simp only [hne, ↓reduceIte, exits3_one,
          entry_of_pos (B := gotoExit (1 : Fin 2)) (by simp)] at s1
        have s2 := gotoExit_execV 1 hg1a (revApp tl (blanksV (bL0 - 1 + 1 + 1))) 0 R (by norm_num)
        exact run_comp s1 (by simpa [exits2_one] using s2)
      · rw [h2] at s1 ⊢
        simp only [↓reduceIte, exits3_two,
          entry_of_pos (B := gotoExit (1 : Fin 2)) (by simp)] at s1
        have s2 := gotoExit_execV 1 hg1b (revApp tl (blanksV (bL0 - 1 + 1 + 1))) 0 R (by norm_num)
        exact run_comp s1 (by simpa [exits2_one] using s2)
    obtain ⟨t', bL', ht', hrun'⟩ := ih tl (bL0 - 1 + 1 + 1) htl
    refine ⟨(2 * m0 + 7 + 1) + t', bL', ?_, run_comp s_loop hrun'⟩
    calc
      (2 * m0 + 7 + 1) + t' ≤ (2 * m0 + 8) + (m0 + 4) * (m0 + 4) :=
        add_le_add (by ring_nf; exact le_refl _) ht'
      _ ≤ ((m0 + 4) * (m0 + 4) + (2 * m0 + 8)) + 1 := by
        rw [add_comm (2 * m0 + 8)]; exact le_self_add
      _ = (m0 + 1 + 4) * (m0 + 1 + 4) := by oring

private theorem binarySymbols_concat {v m a : V} (hv : BinarySymbols v m) (ha : a = 1 ∨ a = 2) :
    BinarySymbols (concat v a) (m + 1) := by
  rw [← vecApp_singleton]
  refine binarySymbols_vecApp hv ⟨by simp, fun i hi => ?_⟩
  obtain rfl : i = 0 := lt_one_iff_eq_zero.mp hi
  simpa using ha

private theorem revApp_concat_eq (v a tail : V) :
    revApp (concat v a) tail = a ∷ revApp v tail := by
  rw [← vecApp_singleton, revApp_vecApp, revApp_adjoin, revApp_nil]

private theorem appendRightBit_execV [V↓[ℒₒᵣ] ⊧* Peano] (b : Bool)
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (appendRightBit b) p base exits)
    {v m : V} (hv : BinarySymbols v m) (L bR : V) :
    runP p (state (base : V) L 0 (vecApp v (blanksV bR))) (2 * m + 5) =
      state (exits 0 : V) L 0 (vecApp (concat v (if b then 2 else 1)) (blanksV (bR - 1))) := by
  have hsym : (if b then (2 : V) else 1) = 1 ∨ (if b then (2 : V) else 1) = 2 := by
    cases b <;> simp
  have hvc := binarySymbols_concat hv hsym
  have ha1 := h.seq_left (Or.inl (by decide))
  have hr1 := h.seq_right
  have hsr := hr1.seq_left (Or.inl (by decide))
  have hr2 := hr1.seq_right
  have haw := hr2.seq_left (Or.inl (by decide))
  have hsl := hr2.seq_right
  have s1 : runP p (state (base : V) L 0 (vecApp v (blanksV bR))) 1 =
      cfgV ((base + 1 : Nat) : V) (0 ∷ L) (vecApp v (blanksV bR)) := by
    apply run_one_of_next
    simpa [exits1_app, entry_of_pos (B := scanRightZero.seq _) (by simp [scanRightZero_len_pos]),
      cfgV, ArithmeticExecution.action] using
      atom_stepV ha1 L 0 (vecApp v (blanksV bR)) (by norm_num)
  have s2 := scanRightZero_execV hsr hv (0 ∷ L) (blanksV bR) (by simp)
  simp only [exits1_app, sndIdx_blanksV] at s2
  have s3 : runP p (state (entry ((Block.atom (if b then 5 else 4)).seq scanLeftZero)
        (base + 1 + scanRightZero.len) exits : V)
        (revApp v (0 ∷ L)) 0 (blanksV (bR - 1))) 1 =
      leftViewV ((base + 1 + scanRightZero.len + 1 : Nat) : V)
        (revApp (concat v (if b then 2 else 1)) (0 ∷ L)) (blanksV (bR - 1)) := by
    rw [entry_of_pos (by simp [scanLeftZero_len_pos]), revApp_concat_eq]
    apply run_one_of_next
    have hn := atom_stepV haw (revApp v (0 ∷ L)) 0 (blanksV (bR - 1)) (by norm_num)
    cases b <;> simpa [exits1_app, entry_of_pos scanLeftZero_len_pos, leftViewV,
      ArithmeticExecution.action] using hn
  have s4 := scanLeftZero_execV hsl hvc (0 ∷ L) (blanksV (bR - 1)) (by simp)
  rw [show 2 * m + 5 = 1 + (m + 1) + 1 + (m + 1 + 1) by oring]
  simpa using run_comp2 (run_comp s1 s2) s3 s4

private theorem popRightBit_nil_execV
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed popRightBit p base exits) (L bR : V) :
    runP p (state (base : V) L 0 (blanksV bR)) 3 =
      state (exits 0 : V) L 0 (blanksV (bR - 1 + 1)) := by
  have ha1 := h.seq_left (Or.inl (by decide))
  obtain ⟨hbr, hg0, _⟩ := h.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have s1 : runP p (state (base : V) L 0 (blanksV bR)) 1 =
      state ((base + 1 : Nat) : V) (0 ∷ L) 0 (blanksV (bR - 1)) := by
    apply run_one_of_next
    simpa [exits1_app, entry_of_pos (B := (Block.branch3 _ _ _).seq2 _ _) (by simp),
      ArithmeticExecution.action] using atom_stepV ha1 L 0 (blanksV bR) (by norm_num)
  have s2 : runP p (state ((base + 1 : Nat) : V) (0 ∷ L) 0 (blanksV (bR - 1))) 1 =
      state ((base + 1 + 1 : Nat) : V) L 0 (blanksV (bR - 1 + 1)) := by
    apply run_one_of_next
    simpa [exits2_zero, entry_of_pos (B := gotoExit 0) (by simp),
      ArithmeticExecution.action] using branch3_stepV_0 hbr (0 ∷ L) (blanksV (bR - 1))
  have s3 := gotoExit_execV 0 hg0 L 0 (blanksV (bR - 1 + 1)) (by norm_num)
  rw [show (3 : V) = 1 + 1 + 1 by norm_num]
  exact run_comp2 s1 s2 s3

private theorem popRightBit_snoc_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed popRightBit p base exits)
    {v m a : V} (hv : BinarySymbols v m) (ha : a = 1 ∨ a = 2) (L bR : V) :
    runP p (state (base : V) L 0 (vecApp (concat v a) (blanksV bR))) (2 * m + 7) =
      state (exits (if a = 2 then 2 else 1) : V) L 0
        (vecApp v (blanksV (bR - 1 + 1 + 1))) := by
  have hvc := binarySymbols_concat hv ha
  obtain ⟨b0, hb0, tl, hcat_eq, htl⟩ := (binarySymbols_succ (concat v a) m).mp hvc
  have ha1 := h.seq_left (Or.inl (by decide))
  obtain ⟨hbr1, _, hne⟩ := h.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hsr := hne.seq_left (Or.inl (by decide))
  have hr2 := hne.seq_right
  have ha2 := hr2.seq_left (Or.inl (by decide))
  obtain ⟨hbr2, _, hc1, hc2⟩ := Installed.seq3_parts hr2.seq_right
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  have s1 : runP p (state (base : V) L 0 (vecApp (concat v a) (blanksV bR))) 1 =
      state ((base + 1 : Nat) : V) (0 ∷ L) (b0 + 1) (vecApp tl (blanksV bR)) := by
    rw [hcat_eq, vecApp_adjoin]
    apply run_one_of_next
    simpa [exits1_app, entry_of_pos (B := (Block.branch3 _ _ _).seq2 _ _) (by simp),
      ArithmeticExecution.action] using
      atom_stepV ha1 L 0 ((b0 + 1) ∷ vecApp tl (blanksV bR)) (by norm_num)
  have s2 : runP p (state ((base + 1 : Nat) : V) (0 ∷ L) (b0 + 1) (vecApp tl (blanksV bR))) 1 =
      cfgV ((base + 1 + 1 + (gotoExit (0 : Fin 3)).len : Nat) : V)
        ((b0 + 1) ∷ 0 ∷ L) (vecApp tl (blanksV bR)) := by
    apply run_one_of_next
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb0) with rfl | rfl
    · simpa [exits2_one, entry_of_pos (B := scanRightZero.seq _) (by simp [scanRightZero_len_pos]),
        cfgV, ArithmeticExecution.action] using branch3_stepV_1 hbr1 (0 ∷ L) (vecApp tl (blanksV bR))
    · simpa [exits2_one, entry_of_pos (B := scanRightZero.seq _) (by simp [scanRightZero_len_pos]),
        one_add_one_eq_two, cfgV, ArithmeticExecution.action] using
        branch3_stepV_2 hbr1 (0 ∷ L) (vecApp tl (blanksV bR))
  have s3 := scanRightZero_execV hsr htl ((b0 + 1) ∷ 0 ∷ L) (blanksV bR) (by simp)
  have hrev_eq : revApp tl ((b0 + 1) ∷ 0 ∷ L) = a ∷ revApp v (0 ∷ L) := by
    rw [← revApp_adjoin, ← hcat_eq, revApp_concat_eq]
  simp only [exits1_app, hrev_eq, sndIdx_blanksV, entry_atom_seq] at s3
  have s4 : runP p (state ((base + 1 + 1 + (gotoExit (0 : Fin 3)).len + scanRightZero.len : Nat) : V)
        (a ∷ revApp v (0 ∷ L)) 0 (blanksV (bR - 1))) 1 =
      state ((base + 1 + 1 + (gotoExit (0 : Fin 3)).len + scanRightZero.len + 1 : Nat) : V)
        (revApp v (0 ∷ L)) a (blanksV (bR - 1 + 1)) := by
    apply run_one_of_next
    simpa [exits1_app, entry, seq3, ArithmeticExecution.action] using
      atom_stepV ha2 (a ∷ revApp v (0 ∷ L)) 0 (blanksV (bR - 1)) (by norm_num)
  rcases ha with rfl | rfl
  · have h12 : ¬((1 : V) = 2) := by norm_num
    have s5 : runP p (state ((base + 1 + 1 + (gotoExit (0 : Fin 3)).len + scanRightZero.len + 1 : Nat) : V)
          (revApp v (0 ∷ L)) 1 (blanksV (bR - 1 + 1))) 1 =
        state ((base + 1 + 1 + (gotoExit (0 : Fin 3)).len + scanRightZero.len + 1 + 1 +
          (gotoExit (0 : Fin 3)).len : Nat) : V)
          (revApp v (0 ∷ L)) 0 (blanksV (bR - 1 + 1)) := by
      apply run_one_of_next
      simpa [exits3_one, entry_of_pos (B := (Block.atom 1).seq _) (by simp),
        ArithmeticExecution.action] using branch3_stepV_1 hbr2 (revApp v (0 ∷ L)) (blanksV (bR - 1 + 1))
    have hc1a := hc1.seq_left (Or.inl (by decide))
    have hc1s := hc1.seq_right.retarget
    have s6 : runP p (state ((base + 1 + 1 + (gotoExit (0 : Fin 3)).len + scanRightZero.len + 1 + 1 +
          (gotoExit (0 : Fin 3)).len : Nat) : V)
          (revApp v (0 ∷ L)) 0 (blanksV (bR - 1 + 1))) 1 =
        leftViewV ((base + 1 + 1 + (gotoExit (0 : Fin 3)).len + scanRightZero.len + 1 + 1 +
          (gotoExit (0 : Fin 3)).len + 1 : Nat) : V)
          (revApp v (0 ∷ L)) (blanksV (bR - 1 + 1 + 1)) := by
      apply run_one_of_next
      simpa [exits1_app, entry_of_pos (B := scanLeftZero.retarget _) (by simp [scanLeftZero_len_pos]),
        leftViewV, ArithmeticExecution.action] using
        atom_stepV hc1a (revApp v (0 ∷ L)) 0 (blanksV (bR - 1 + 1)) (by norm_num)
    have s7 := scanLeftZero_execV hc1s hv (0 ∷ L) (blanksV (bR - 1 + 1 + 1)) (by simp)
    rw [show 2 * m + 7 = 1 + 1 + (m + 1) + 1 + 1 + 1 + (m + 1) by oring]
    simpa [h12] using run_comp2 (run_comp2 (run_comp2 s1 s2 s3) s4 s5) s6 s7
  · have s5 : runP p (state ((base + 1 + 1 + (gotoExit (0 : Fin 3)).len + scanRightZero.len + 1 : Nat) : V)
          (revApp v (0 ∷ L)) 2 (blanksV (bR - 1 + 1))) 1 =
        state ((base + 1 + 1 + (gotoExit (0 : Fin 3)).len + scanRightZero.len + 1 + 1 +
          (gotoExit (0 : Fin 3)).len + ((Block.atom 1).seq (scanLeftZero.retarget (fun _ => (1 : Fin 3)))).len : Nat) : V)
          (revApp v (0 ∷ L)) 0 (blanksV (bR - 1 + 1)) := by
      apply run_one_of_next
      simpa [exits3_two, entry_of_pos (B := (Block.atom 1).seq _) (by simp),
        ArithmeticExecution.action] using branch3_stepV_2 hbr2 (revApp v (0 ∷ L)) (blanksV (bR - 1 + 1))
    have hc2a := hc2.seq_left (Or.inl (by decide))
    have hc2s := hc2.seq_right.retarget
    have s6 : runP p (state ((base + 1 + 1 + (gotoExit (0 : Fin 3)).len + scanRightZero.len + 1 + 1 +
          (gotoExit (0 : Fin 3)).len + ((Block.atom 1).seq (scanLeftZero.retarget (fun _ => (1 : Fin 3)))).len : Nat) : V)
          (revApp v (0 ∷ L)) 0 (blanksV (bR - 1 + 1))) 1 =
        leftViewV ((base + 1 + 1 + (gotoExit (0 : Fin 3)).len + scanRightZero.len + 1 + 1 +
          (gotoExit (0 : Fin 3)).len + ((Block.atom 1).seq (scanLeftZero.retarget (fun _ => (1 : Fin 3)))).len + 1 : Nat) : V)
          (revApp v (0 ∷ L)) (blanksV (bR - 1 + 1 + 1)) := by
      apply run_one_of_next
      simpa [exits1_app, entry_of_pos (B := scanLeftZero.retarget _) (by simp [scanLeftZero_len_pos]),
        leftViewV, ArithmeticExecution.action] using
        atom_stepV hc2a (revApp v (0 ∷ L)) 0 (blanksV (bR - 1 + 1)) (by norm_num)
    have s7 := scanLeftZero_execV hc2s hv (0 ∷ L) (blanksV (bR - 1 + 1 + 1)) (by simp)
    rw [show 2 * m + 7 = 1 + 1 + (m + 1) + 1 + 1 + 1 + (m + 1) by oring]
    simpa using run_comp2 (run_comp2 (run_comp2 s1 s2 s3) s4 s5) s6 s7

private theorem binarySymbols_snoc_cases {v m : V} (hv : BinarySymbols v (m + 1)) :
    ∃ v' a : V, (a = 1 ∨ a = 2) ∧ v = concat v' a ∧ BinarySymbols v' m := by
  have hrev := binarySymbols_vecRev hv
  obtain ⟨b, hb2, u', hrev_eq, hu'⟩ := (binarySymbols_succ (vecRev v) m).mp hrev
  have hv_eq : v = concat (vecRev u') (b + 1) := by
    calc
      v = vecRev (vecRev v) := (vecRev_vecRev v).symm
      _ = vecRev ((b + 1) ∷ u') := by rw [hrev_eq]
      _ = concat (vecRev u') (b + 1) := vecRev_adjoin (b + 1) u'
  have ha : b + 1 = 1 ∨ b + 1 = 2 := by
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb2) with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr one_add_one_eq_two
  exact ⟨vecRev u', b + 1, ha, hv_eq, binarySymbols_vecRev hu'⟩

private theorem wipeRight_ind_definable (ep q0 q1 L : V) :
    Language.DefinablePred ℒₒᵣ fun m0 : V =>
      ∀ v bR : V, BinarySymbols v m0 →
        ∃ t bR' : V, t ≤ (m0 + 4) * (m0 + 4) ∧
          ArithmeticExecution.run ep (state q0 L 0 (vecApp v (blanksV bR))) t =
            state q1 L 0 (blanksV bR') := by
  change DPred _; fast_pred

private theorem wipeRight_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed wipeRight p base exits)
    {v m : V} (hv : BinarySymbols v m) (L bR : V) :
    ∃ t bR' : V, t ≤ (m + 4) * (m + 4) ∧
      runP p (state (base : V) L 0 (vecApp v (blanksV bR))) t =
        state (exits 0 : V) L 0 (blanksV bR') := by
  obtain ⟨hpop, hg0, hg1a, hg1b⟩ := Installed.seq3_parts (h.loop (by simp [popRightBit_len_pos]))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  suffices ∀ m : V, ∀ v bR : V, BinarySymbols v m →
      ∃ t bR' : V, t ≤ (m + 4) * (m + 4) ∧
        runP p (state (base : V) L 0 (vecApp v (blanksV bR))) t =
          state (exits 0 : V) L 0 (blanksV bR') from this m v bR hv
  intro m0
  induction m0 using peano_induction
  · exact wipeRight_ind_definable _ _ _ _
  case zero =>
    intro v0 bR0 hv0
    obtain rfl : v0 = 0 := (binarySymbols_zero v0).mp hv0
    have s1 := popRightBit_nil_execV hpop L bR0
    have s2 := gotoExit_execV 0 hg0 L 0 (blanksV (bR0 - 1 + 1)) (by norm_num)
    refine ⟨3 + 1, bR0 - 1 + 1, by norm_num, ?_⟩
    simpa [exits3_zero, exits2_zero, entry_of_pos (B := gotoExit 0) (by simp)] using run_comp s1 s2
  case succ m0 ih =>
    intro v0 bR0 hv0
    obtain ⟨v', a, ha, rfl, hv'⟩ := binarySymbols_snoc_cases hv0
    have s1 := popRightBit_snoc_execV hpop hv' ha L bR0
    have s_loop : runP p (state (base : V) L 0 (vecApp (concat v' a) (blanksV bR0))) ((2 * m0 + 7) + 1) =
        state (base : V) L 0 (vecApp v' (blanksV (bR0 - 1 + 1 + 1))) := by
      rcases ha with rfl | rfl
      · have hne : ¬((1 : V) = 2) := by norm_num
        simp only [hne, ↓reduceIte, exits3_one,
          entry_of_pos (B := gotoExit (1 : Fin 2)) (by simp)] at s1
        have s2 := gotoExit_execV 1 hg1a L 0 (vecApp v' (blanksV (bR0 - 1 + 1 + 1))) (by norm_num)
        exact run_comp s1 (by simpa [exits2_one] using s2)
      · simp only [↓reduceIte, exits3_two,
          entry_of_pos (B := gotoExit (1 : Fin 2)) (by simp)] at s1
        have s2 := gotoExit_execV 1 hg1b L 0 (vecApp v' (blanksV (bR0 - 1 + 1 + 1))) (by norm_num)
        exact run_comp s1 (by simpa [exits2_one] using s2)
    obtain ⟨t', bR', ht', hrun'⟩ := ih v' (bR0 - 1 + 1 + 1) hv'
    refine ⟨(2 * m0 + 7 + 1) + t', bR', ?_, run_comp s_loop hrun'⟩
    calc
      (2 * m0 + 7 + 1) + t' ≤ (2 * m0 + 8) + (m0 + 4) * (m0 + 4) :=
        add_le_add (by ring_nf; exact le_refl _) ht'
      _ ≤ ((m0 + 4) * (m0 + 4) + (2 * m0 + 8)) + 1 := by
        rw [add_comm (2 * m0 + 8)]; exact le_self_add
      _ = (m0 + 1 + 4) * (m0 + 1 + 4) := by oring

/-! ### Section 3B: Composite Field, Counter, Formula, and Simulator Execution in `Peano` -/


private theorem crossRight_len_pos {d : Nat} (hd : 0 < d) : 0 < (crossRight d).len := by
  cases d with
  | zero => omega
  | succ d => simp [crossRight, repSeq, scanRightZero_len_pos]

private theorem crossLeft_len_pos {d : Nat} (hd : 0 < d) : 0 < (crossLeft d).len := by
  cases d with
  | zero => omega
  | succ d => simp [crossLeft, repSeq, scanLeftZero_len_pos]

private theorem emitRight_len_pos (d : Nat) (b : Bool) : 0 < (emitRight d b).len := by
  simp [emitRight, appendRightBit_len_pos b]

@[simp] private theorem atom_len_pos (op : Nat) : 0 < (Block.atom op).len := Nat.zero_lt_succ _
@[simp] private theorem branch3_len_pos {k : Nat} (b0 b1 b2 : Fin k × Nat) :
    0 < (Block.branch3 b0 b1 b2).len := Nat.zero_lt_succ _
@[simp] private theorem gotoExit_len_pos {k : Nat} (i : Fin k) :
    0 < (gotoExit i).len := Nat.zero_lt_succ _
@[simp] private theorem haltBool_len_pos (b : Bool) :
    0 < (Block.haltBool b).len := Nat.zero_lt_succ _

attribute [local simp] scanRightZero_len_pos scanLeftZero_len_pos popLeftBit_len_pos
  wipeLeft_len_pos appendRightBit_len_pos popRightBit_len_pos wipeRight_len_pos
  pushLeftBit_len_pos emitRight_len_pos moveRightToLeft_len_pos moveLeftToRight_len_pos
  copyNextToLeft_len_pos markOneTwo_len_pos restoreOnes_len_pos evalZeroAssign_len_pos
  restrictTransducer_len_pos simBounded_len_pos tryCandidateBlock_len_pos tryCandidatesList_len_pos

@[simp] private theorem entry_atom {op : Nat} (base : Nat) (exits : Fin 1 → Nat) :
    entry (Block.atom op) base exits = base := rfl
@[simp] private theorem entry_atom_retarget {k : Nat} (op : Nat) (f : Fin 1 → Fin k)
    (base : Nat) (exits : Fin k → Nat) :
    entry ((Block.atom op).retarget f) base exits = base := rfl
@[simp] private theorem entry_branch3 {k : Nat} (b0 b1 b2 : Fin k × Nat)
    (base : Nat) (exits : Fin k → Nat) :
    entry (Block.branch3 b0 b1 b2) base exits = base := rfl
@[simp] private theorem entry_gotoExit {k : Nat} (i : Fin k)
    (base : Nat) (exits : Fin k → Nat) :
    entry (gotoExit i) base exits = base := rfl
@[simp] private theorem entry_haltBool (b : Bool) (base : Nat) (exits : Fin 0 → Nat) :
    entry (Block.haltBool b) base exits = base := rfl
@[simp] private theorem entry_seq_of_pos_left {k : Nat} {B₁ : Block 1} (B₂ : Block k)
    (base : Nat) (exits : Fin k → Nat) (h : 0 < B₁.len) :
    entry (B₁.seq B₂) base exits = base := entry_of_pos (by simp [h]) base exits
@[simp] private theorem entry_seq_of_pos_right {k : Nat} (B₁ : Block 1) {B₂ : Block k}
    (base : Nat) (exits : Fin k → Nat) (h : 0 < B₂.len) :
    entry (B₁.seq B₂) base exits = base := entry_of_pos (by simp [h]) base exits
@[simp] private theorem entry_seq2_of_pos {k : Nat} {B : Block 2} (C₀ C₁ : Block k)
    (base : Nat) (exits : Fin k → Nat) (h : 0 < B.len) :
    entry (B.seq2 C₀ C₁) base exits = base := entry_of_pos (by simp [h]) base exits
@[simp] private theorem entry_seq3_of_pos {k : Nat} {B : Block 3} (C₀ C₁ C₂ : Block k)
    (base : Nat) (exits : Fin k → Nat) (h : 0 < B.len) :
    entry (seq3 B C₀ C₁ C₂) base exits = base := entry_of_pos (by simp [h]) base exits
@[simp] private theorem entry_loop_of_pos {B : Block 2}
    (base : Nat) (exits : Fin 1 → Nat) (h : 0 < B.len) :
    entry (Block.loop B) base exits = base := entry_of_pos (by simp [h]) base exits
@[simp] private theorem entry_loop2_of_pos {B : Block 3}
    (base : Nat) (exits : Fin 2 → Nat) (h : 0 < B.len) :
    entry (loop2 B) base exits = base := entry_of_pos (by simp [h]) base exits
@[simp] private theorem entry_retarget_of_pos {m k : Nat} {B : Block m} (f : Fin m → Fin k)
    (base : Nat) (exits : Fin k → Nat) (h : 0 < B.len) :
    entry (B.retarget f) base exits = base := entry_of_pos (by simp [h]) base exits

private theorem emitRight_execV [V↓[ℒₒᵣ] ⊧* Peano] (b : Bool)
    {p : BinaryMachine.Program} (mid : List V) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (emitRight mid.length b) p base exits)
    (hmid : ValidMid mid) {v mv : V} (hv : BinarySymbols v mv) (L bR : V) :
    ∃ bR' : V,
      runP p (state (base : V) L 0 (chainRight mid v bR)) (2 * midSteps mid + 2 * mv + 5) =
      state (exits 0 : V) L 0 (chainRight mid (concat v (if b then 2 else 1)) bR') := by
  have hcr := h.seq_left (Or.inr (by simp [appendRightBit_len_pos b]))
  have hr1 := h.seq_right
  have hap := hr1.seq_left (Or.inl (by decide))
  have hcl := hr1.seq_right
  have hent0 : entry (emitRight mid.length b) base exits = base :=
    entry_of_pos (emitRight_len_pos mid.length b) _ _
  have hent1 : entry (crossRight mid.length) base
      (exits1 (entry ((appendRightBit b).seq (crossLeft mid.length))
        (base + (crossRight mid.length).len) exits)) = base := by
    rw [← entry_seq]; exact hent0
  obtain ⟨bR₁, s1⟩ := crossRight_execV mid hcr hmid L v bR
  rw [hent1, exits1_app, entry_of_pos (by simp [appendRightBit_len_pos b])] at s1
  have s2 := appendRightBit_execV b hap hv (fieldsLeft mid L) bR₁
  rw [exits1_app] at s2
  obtain ⟨bR₂, s3⟩ := crossLeft_execV mid hcl hmid L (concat v (if b then 2 else 1)) (bR₁ - 1)
  refine ⟨bR₂, ?_⟩
  rw [show 2 * midSteps mid + 2 * mv + 5 = midSteps mid + (2 * mv + 5) + midSteps mid by oring]
  exact run_comp2 s1 s2 s3

private theorem emitRight_anchor_execV [V↓[ℒₒᵣ] ⊧* Peano] (b : Bool)
    {p : BinaryMachine.Program} (mid : List V) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (emitRight mid.length b) p base exits)
    (hmid : ValidMid mid) {v mv : V} (hv : BinarySymbols v mv) (u bL bR : V) :
    ∃ bR' : V,
      runP p (anchorCfg base u bL mid v bR) (2 * midSteps mid + 2 * mv + 5) =
      anchorCfg (exits 0) u bL mid (concat v (if b then 2 else 1)) bR' :=
  emitRight_execV b mid h hmid hv (revApp u (blanksV bL)) bR

private theorem moveRightToLeft_ind_definable (ep qLoop qExit : V) (mid : List V) (S : V) :
    Language.DefinablePred ℒₒᵣ fun mv₀ : V =>
      ∀ u mu v₀ bL₀ bR₀ : V,
        BinarySymbols u mu → BinarySymbols v₀ mv₀ → mu + mv₀ ≤ S →
        ∃ t bL' bR' : V,
          t ≤ (mv₀ + 1) * (2 * midSteps mid + 2 * S + 14) ∧
          ArithmeticExecution.run ep
            (state qLoop (fieldsLeft mid (revApp u (blanksV bL₀))) 0 (vecApp v₀ (blanksV bR₀))) t =
          state qExit (revApp (vecApp v₀ u) (blanksV bL')) 0 (chainRight mid 0 bR') := by
  change DPred _; fast_pred

private theorem moveRightToLeft_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} (mid : List V) (hd : 0 < mid.length)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (moveRightToLeft mid.length) p base exits)
    (hmid : ValidMid mid) {v mv : V} (hv : BinarySymbols v mv) (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ (mv + 2) * (2 * midSteps mid + 2 * mv + 14) ∧
      runP p (anchorCfg base 0 bL mid v bR) t =
      anchorCfg (exits 0) v bL' mid 0 bR' := by
  have hcr_pos := crossRight_len_pos hd
  have hcl_pos := crossLeft_len_pos hd
  have hcr := h.seq_left (Or.inr (by simp [popRightBit_len_pos]))
  have hloop := h.seq_right
  set bLoop := base + (crossRight mid.length).len
  obtain ⟨hpop, hc0, hc1, hc2⟩ := Installed.seq3_parts
    (hloop.loop (by simp [popRightBit_len_pos]))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨bR₁, s_pre⟩ := crossRight_execV mid hcr hmid (blanksV bL) v bR
  rw [entry_of_pos hcr_pos, exits1_app, entry_of_pos (by simp [popRightBit_len_pos])] at s_pre
  have hloop_inv : ∀ mv₀ : V, ∀ u mu v₀ bL₀ bR₀ : V,
      BinarySymbols u mu → BinarySymbols v₀ mv₀ → mu + mv₀ ≤ mv →
      ∃ t bL' bR' : V,
        t ≤ (mv₀ + 1) * (2 * midSteps mid + 2 * mv + 14) ∧
        runP p (state (bLoop : V) (fieldsLeft mid (revApp u (blanksV bL₀))) 0
            (vecApp v₀ (blanksV bR₀))) t =
        state (exits 0 : V) (revApp (vecApp v₀ u) (blanksV bL')) 0 (chainRight mid 0 bR') := by
    intro mv₀
    induction mv₀ using peano_induction
    · exact moveRightToLeft_ind_definable _ _ _ mid mv
    case zero =>
      intro u mu v₀ bL₀ bR₀ _ hv₀ _
      obtain rfl : v₀ = 0 := (binarySymbols_zero v₀).mp hv₀
      have s1 := popRightBit_nil_execV hpop (fieldsLeft mid (revApp u (blanksV bL₀))) bR₀
      rw [exits3_zero, entry_of_pos (by simpa using hcl_pos)] at s1
      obtain ⟨bR', s2⟩ := crossLeft_execV mid hc0.retarget hmid
        (revApp u (blanksV bL₀)) 0 (bR₀ - 1 + 1)
      rw [entry_of_pos hcl_pos, exits2_zero, vecApp_nil] at s2
      refine ⟨3 + midSteps mid, bL₀, bR', ?_, by simpa using run_comp s1 s2⟩
      calc
        3 + midSteps mid ≤ (midSteps mid + 3) + midSteps mid := by
          rw [add_comm 3]; exact le_self_add
        _ ≤ (midSteps mid + 14) + midSteps mid :=
          add_le_r (add_le_l (by norm_num))
        _ = 2 * midSteps mid + 14 := by oring
        _ ≤ (0 + 1) * (2 * midSteps mid + 2 * mv + 14) := le_add_eq (b := 2 * mv) (by oring)
    case succ m' ih =>
      intro u mu v₀ bL₀ bR₀ hu hv₀ hsum
      obtain ⟨v', a, ha, rfl, hv'⟩ := binarySymbols_snoc_cases hv₀
      have s1 := popRightBit_snoc_execV hpop hv' ha (fieldsLeft mid (revApp u (blanksV bL₀))) bR₀
      have hstep_branch : ∀ {bBranch : Nat} (b : Bool),
          a = (if b then 2 else 1) →
          Installed ((crossLeft mid.length).seq ((pushLeftBit b).seq
            ((crossRight mid.length).retarget (fun _ => (1 : Fin 2))))) p
            bBranch (exits2 (exits 0) bLoop) →
          runP p (state (bLoop : V) (fieldsLeft mid (revApp u (blanksV bL₀))) 0
              (vecApp (concat v' a) (blanksV bR₀))) (2 * m' + 7) =
            state (bBranch : V) (fieldsLeft mid (revApp u (blanksV bL₀))) 0
              (vecApp v' (blanksV (bR₀ - 1 + 1 + 1))) →
          ∃ bR₂ : V,
            runP p (state (bLoop : V) (fieldsLeft mid (revApp u (blanksV bL₀))) 0
                (vecApp (concat v' a) (blanksV bR₀)))
              ((2 * m' + 7) + midSteps mid + (2 * mu + 5) + midSteps mid) =
            state (bLoop : V) (fieldsLeft mid (revApp (a ∷ u) (blanksV (bL₀ - 1)))) 0
              (vecApp v' (blanksV bR₂)) := by
        intro bBranch b hab hcb hs1
        have hcl_b := hcb.seq_left (Or.inr (by simp [pushLeftBit_len_pos b]))
        have hpush_b := hcb.seq_right.seq_left (Or.inr (by simpa using hcr_pos))
        have hcr_b := hcb.seq_right.seq_right.retarget
        obtain ⟨bR₁', sb1⟩ := crossLeft_execV mid hcl_b hmid
          (revApp u (blanksV bL₀)) v' (bR₀ - 1 + 1 + 1)
        rw [entry_of_pos hcl_pos, exits1_app,
          entry_of_pos (by simp [pushLeftBit_len_pos b])] at sb1
        have sb2 := pushLeftBit_execV b hpush_b hu bL₀ (chainRight mid v' bR₁')
        rw [exits1_app, entry_of_pos (by simpa using hcr_pos), ← hab] at sb2
        obtain ⟨bR₂, sb3⟩ := crossRight_execV mid hcr_b hmid
          (revApp (a ∷ u) (blanksV (bL₀ - 1))) v' bR₁'
        rw [entry_of_pos hcr_pos, exits2_one] at sb3
        exact ⟨bR₂, run_comp2 (run_comp hs1 sb1) sb2 sb3⟩
      obtain ⟨bR₂, s_iter⟩ : ∃ bR₂ : V,
          runP p (state (bLoop : V) (fieldsLeft mid (revApp u (blanksV bL₀))) 0
              (vecApp (concat v' a) (blanksV bR₀)))
            ((2 * m' + 7) + midSteps mid + (2 * mu + 5) + midSteps mid) =
          state (bLoop : V) (fieldsLeft mid (revApp (a ∷ u) (blanksV (bL₀ - 1)))) 0
            (vecApp v' (blanksV bR₂)) := by
        rcases ha with h1 | h2
        · have hif : (if a = 2 then (2 : Fin 3) else 1) = 1 := by rw [h1]; norm_num
          rw [hif, exits3_one, entry_seq_of_pos_left _ _ _ hcl_pos] at s1
          exact hstep_branch false (by simpa using h1) hc1 s1
        · have hif : (if a = 2 then (2 : Fin 3) else 1) = 2 := by rw [h2]; simp
          rw [hif, exits3_two, entry_seq_of_pos_left _ _ _ hcl_pos] at s1
          exact hstep_branch true (by simpa using h2) hc2 s1
      have hau : BinarySymbols (a ∷ u) (mu + 1) := by
        rw [binarySymbols_succ]
        rcases ha with rfl | rfl
        · exact ⟨0, by norm_num, u, by simp, hu⟩
        · exact ⟨1, by norm_num, u, by simp [one_add_one_eq_two], hu⟩
      have hsum' : (mu + 1) + m' ≤ mv := by
        calc (mu + 1) + m' = mu + (m' + 1) := by oring
          _ ≤ mv := hsum
      obtain ⟨t', bL', bR', ht', hrun'⟩ := ih (a ∷ u) (mu + 1) v' (bL₀ - 1) bR₂ hau hv' hsum'
      have hv_assoc : vecApp (concat v' a) u = vecApp v' (a ∷ u) := by
        rw [← vecApp_singleton, vecApp_assoc, vecApp_adjoin, vecApp_nil]
      refine ⟨((2 * m' + 7) + midSteps mid + (2 * mu + 5) + midSteps mid) + t',
        bL', bR', ?_, ?_⟩
      · have h1 : (2 * m' + 7) + midSteps mid + (2 * mu + 5) + midSteps mid ≤
            2 * midSteps mid + 2 * mv + 14 := by
          have hm_le : mu + m' ≤ mv := le_trans (by
            calc mu + m' ≤ mu + m' + 1 := le_self_add
              _ = (mu + 1) + m' := by oring) hsum'
          calc (2 * m' + 7) + midSteps mid + (2 * mu + 5) + midSteps mid
              = 2 * midSteps mid + 2 * (mu + m') + 12 := by oring
            _ ≤ 2 * midSteps mid + 2 * mv + 12 :=
                add_le_r (add_le_l (mlL hm_le))
            _ ≤ 2 * midSteps mid + 2 * mv + 14 :=
                add_le_l (by norm_num)
        calc ((2 * m' + 7) + midSteps mid + (2 * mu + 5) + midSteps mid) + t'
            ≤ (2 * midSteps mid + 2 * mv + 14) + (m' + 1) * (2 * midSteps mid + 2 * mv + 14) :=
              add_le_add h1 ht'
          _ = (m' + 1 + 1) * (2 * midSteps mid + 2 * mv + 14) := by oring
      · rw [hv_assoc]; exact run_comp s_iter hrun'
  obtain ⟨t_loop, bL', bR', ht_loop, s_loop⟩ :=
    hloop_inv mv 0 0 v bL bR₁ (by simp) hv (by simp)
  simp only [revApp_nil, vecApp_nil_right] at s_loop
  refine ⟨midSteps mid + t_loop, bL', bR', ?_, ?_⟩
  · have hpre_le : midSteps mid ≤ 2 * midSteps mid + 2 * mv + 14 := by
      calc midSteps mid ≤ midSteps mid + midSteps mid := le_self_add
        _ = 2 * midSteps mid := by oring
        _ ≤ 2 * midSteps mid + 2 * mv := le_self_add
        _ ≤ 2 * midSteps mid + 2 * mv + 14 := le_self_add
    calc midSteps mid + t_loop
        ≤ (2 * midSteps mid + 2 * mv + 14) + (mv + 1) * (2 * midSteps mid + 2 * mv + 14) :=
          add_le_add hpre_le ht_loop
      _ = (mv + 2) * (2 * midSteps mid + 2 * mv + 14) := by oring
  · simpa [anchorCfg] using run_comp s_pre s_loop

private theorem moveLeftToRight_ind_definable (bLoop bExit : Nat) (ep : V) (mid : List V) (S : V) :
    Language.DefinablePred ℒₒᵣ fun mu₀ : V =>
      ∀ u₀ v₀ mv₀ bL₀ bR₀ : V,
        BinarySymbols u₀ mu₀ → BinarySymbols v₀ mv₀ → mu₀ + mv₀ ≤ S →
        ∃ t bL' bR' : V,
          t ≤ (mu₀ + 1) * (2 * midSteps mid + 2 * S + 14) ∧
          ArithmeticExecution.run ep (anchorCfg bLoop u₀ bL₀ mid v₀ bR₀) t =
            anchorCfg bExit 0 bL' mid (vecApp v₀ u₀) bR' := by
  change DPred _; fast_pred

private theorem moveLeftToRight_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} (mid : List V) (hd : 0 < mid.length)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (moveLeftToRight mid.length) p base exits)
    (hmid : ValidMid mid) {u mu v mv : V}
    (hu : BinarySymbols u mu) (hv : BinarySymbols v mv) (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ (mu + 1) * (2 * midSteps mid + 2 * (mu + mv) + 14) ∧
      runP p (anchorCfg base u bL mid v bR) t =
      anchorCfg (exits 0) 0 bL' mid (vecApp v u) bR' := by
  have hcr_pos := crossRight_len_pos hd
  have hcl_pos := crossLeft_len_pos hd
  obtain ⟨hpop, hg0, hc1, hc2⟩ := Installed.seq3_parts
    (h.loop (by simp [popLeftBit_len_pos]))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  set S := mu + mv
  suffices ∀ mu₀ : V, ∀ u₀ v₀ mv₀ bL₀ bR₀ : V,
      BinarySymbols u₀ mu₀ → BinarySymbols v₀ mv₀ → mu₀ + mv₀ ≤ S →
      ∃ t bL' bR' : V,
        t ≤ (mu₀ + 1) * (2 * midSteps mid + 2 * S + 14) ∧
        runP p (anchorCfg base u₀ bL₀ mid v₀ bR₀) t =
          anchorCfg (exits 0) 0 bL' mid (vecApp v₀ u₀) bR' from
    this mu u v mv bL bR hu hv (le_refl S)
  intro mu₀
  induction mu₀ using peano_induction
  · exact moveLeftToRight_ind_definable base (exits 0) _ mid S
  case zero =>
    intro u₀ v₀ mv₀ bL₀ bR₀ hu₀ _ _
    obtain rfl : u₀ = 0 := (binarySymbols_zero u₀).mp hu₀
    have s1 := popLeftBit_nil_execV hpop bL₀ (chainRight mid v₀ bR₀)
    rw [exits3_zero, entry_of_pos (B := gotoExit (0 : Fin 2)) (by simp)] at s1
    have s2 := gotoExit_execV 0 hg0 (blanksV (bL₀ - 1 + 1)) 0 (chainRight mid v₀ bR₀) (by norm_num)
    rw [exits2_zero] at s2
    refine ⟨5 + 1, bL₀ - 1 + 1, bR₀, ?_, by simpa [anchorCfg] using run_comp s1 s2⟩
    calc (5 + 1 : V) ≤ 14 := by norm_num
      _ ≤ (2 * midSteps mid + 2 * S) + 14 := le_add_self
      _ = (0 + 1) * (2 * midSteps mid + 2 * S + 14) := by oring
  case succ m' ih =>
    intro u₀ v₀ mv₀ bL₀ bR₀ hu₀ hv₀ hsum
    obtain ⟨b0, hb0, u', rfl, hu'⟩ := (binarySymbols_succ u₀ m').mp hu₀
    have ha : b0 + 1 = 1 ∨ b0 + 1 = 2 := by
      rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb0) with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr one_add_one_eq_two
    have s1 := popLeftBit_cons_execV hpop ha hu' bL₀ (chainRight mid v₀ bR₀)
    have hstep_branch : ∀ {bBranch : Nat} (b : Bool),
        b0 + 1 = (if b then 2 else 1) →
        Installed ((crossRight mid.length).seq ((appendRightBit b).seq
          ((crossLeft mid.length).retarget (fun _ => (1 : Fin 2))))) p
          bBranch (exits2 (exits 0) base) →
        runP p (anchorCfg base ((b0 + 1) ∷ u') bL₀ mid v₀ bR₀) (2 * m' + 7) =
          anchorCfg bBranch u' (bL₀ - 1 + 1 + 1) mid v₀ bR₀ →
        ∃ bR₁ : V,
          runP p (anchorCfg base ((b0 + 1) ∷ u') bL₀ mid v₀ bR₀)
            ((2 * m' + 7) + midSteps mid + (2 * mv₀ + 5) + midSteps mid) =
          anchorCfg base u' (bL₀ - 1 + 1 + 1) mid (concat v₀ (b0 + 1)) bR₁ := by
      intro bBranch b hab hcb hs1
      have hcr_b := hcb.seq_left (Or.inr (by simp [appendRightBit_len_pos b]))
      have hap_b := hcb.seq_right.seq_left (Or.inr (by simpa using hcl_pos))
      have hcl_b := hcb.seq_right.seq_right.retarget
      obtain ⟨bR₀', sb1⟩ := crossRight_execV mid hcr_b hmid
        (revApp u' (blanksV (bL₀ - 1 + 1 + 1))) v₀ bR₀
      rw [entry_of_pos hcr_pos, exits1_app,
        entry_of_pos (by simp [appendRightBit_len_pos b])] at sb1
      have sb2 := appendRightBit_execV b hap_b hv₀
        (fieldsLeft mid (revApp u' (blanksV (bL₀ - 1 + 1 + 1)))) bR₀'
      rw [exits1_app, entry_of_pos (by simpa using hcl_pos), ← hab] at sb2
      obtain ⟨bR₁, sb3⟩ := crossLeft_execV mid hcl_b hmid
        (revApp u' (blanksV (bL₀ - 1 + 1 + 1))) (concat v₀ (b0 + 1)) (bR₀' - 1)
      rw [entry_of_pos hcl_pos, exits2_one] at sb3
      exact ⟨bR₁, run_comp2 (run_comp hs1 (by simpa [anchorCfg] using sb1)) sb2 (by simpa [anchorCfg] using sb3)⟩
    obtain ⟨bR₁, s_iter⟩ : ∃ bR₁ : V,
        runP p (anchorCfg base ((b0 + 1) ∷ u') bL₀ mid v₀ bR₀)
          ((2 * m' + 7) + midSteps mid + (2 * mv₀ + 5) + midSteps mid) =
        anchorCfg base u' (bL₀ - 1 + 1 + 1) mid (concat v₀ (b0 + 1)) bR₁ := by
      rcases ha with h1 | h2
      · have hif : (if b0 + 1 = 2 then (2 : Fin 3) else 1) = 1 := by rw [h1]; norm_num
        rw [hif, exits3_one, entry_seq_of_pos_left _ _ _ hcr_pos] at s1
        exact hstep_branch false (by simpa using h1) hc1 (by simpa [anchorCfg] using s1)
      · have hif : (if b0 + 1 = 2 then (2 : Fin 3) else 1) = 2 := by rw [h2]; simp
        rw [hif, exits3_two, entry_seq_of_pos_left _ _ _ hcr_pos] at s1
        exact hstep_branch true (by simpa using h2) hc2 (by simpa [anchorCfg] using s1)
    have hvc := binarySymbols_concat hv₀ ha
    have hsum' : m' + (mv₀ + 1) ≤ S := by
      calc m' + (mv₀ + 1) = (m' + 1) + mv₀ := by oring
        _ ≤ S := hsum
    obtain ⟨t', bL', bR', ht', hrun'⟩ := ih u' (concat v₀ (b0 + 1)) (mv₀ + 1)
      (bL₀ - 1 + 1 + 1) bR₁ hu' hvc hsum'
    have hv_assoc : vecApp (concat v₀ (b0 + 1)) u' = vecApp v₀ ((b0 + 1) ∷ u') := by
      rw [← vecApp_singleton, vecApp_assoc, vecApp_adjoin, vecApp_nil]
    refine ⟨((2 * m' + 7) + midSteps mid + (2 * mv₀ + 5) + midSteps mid) + t',
      bL', bR', ?_, ?_⟩
    · have h1 : (2 * m' + 7) + midSteps mid + (2 * mv₀ + 5) + midSteps mid ≤
          2 * midSteps mid + 2 * S + 14 := by
        have hm_le : m' + mv₀ ≤ S := le_trans (by
          calc m' + mv₀ ≤ m' + mv₀ + 1 := le_self_add
            _ = m' + (mv₀ + 1) := by oring) hsum'
        calc (2 * m' + 7) + midSteps mid + (2 * mv₀ + 5) + midSteps mid
            = 2 * midSteps mid + 2 * (m' + mv₀) + 12 := by oring
          _ ≤ 2 * midSteps mid + 2 * S + 12 :=
              add_le_r (add_le_l (mlL hm_le))
          _ ≤ 2 * midSteps mid + 2 * S + 14 := add_le_l (by norm_num)
      calc ((2 * m' + 7) + midSteps mid + (2 * mv₀ + 5) + midSteps mid) + t'
          ≤ (2 * midSteps mid + 2 * S + 14) + (m' + 1) * (2 * midSteps mid + 2 * S + 14) :=
            add_le_add h1 ht'
        _ = (m' + 1 + 1) * (2 * midSteps mid + 2 * S + 14) := by oring
    · rw [← hv_assoc]; exact run_comp s_iter hrun'

private theorem copyNextToLeft_ind_definable (ep qLoop qExit stail mw : V) :
    Language.DefinablePred ℒₒᵣ fun ku : V =>
      ∀ u done kd bL₀ : V,
        BinarySymbols u ku → BinarySymbols done kd → ku + kd ≤ mw →
        ∃ t bL' : V,
          t ≤ (ku + 1) * (2 * mw + 12) ∧
          ArithmeticExecution.run ep
            (leftViewV qLoop (revApp u (0 ∷ revApp done (blanksV bL₀)))
              (vecApp done (0 ∷ stail))) t =
          state qExit (revApp (vecApp u done) (blanksV bL')) 0
            (vecApp (vecApp u done) (0 ∷ stail)) := by
  change DPred _; fast_pred

private theorem copyNextToLeft_raw_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed copyNextToLeft p base exits)
    {w mw : V} (hw : BinarySymbols w mw) (bL tail : V) (htail : fstIdx tail = 0) :
    ∃ t bL' : V,
      t ≤ (mw + 2) * (2 * mw + 12) ∧
      runP p (state (base : V) (blanksV bL) 0 (vecApp w tail)) t =
      state (exits 0 : V) (revApp w (blanksV bL')) 0 (vecApp w (0 ∷ sndIdx tail)) := by
  have hpre := h.seq_left (Or.inr (by simp))
  have hloop := h.seq_right
  have hcr1 := hpre.seq_left (Or.inl (by decide))
  have ha1 := hpre.seq_right
  set b1 := base + (crossRight 1).len
  set bLoop := base + ((crossRight 1).seq (Block.atom 1)).len
  obtain ⟨hbr, hg0, hc1, hc2⟩ := Installed.seq3_parts
    (hloop.loop (by simp))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  have s_cr := crossOneRight_step (hcr1.seq_left (Or.inl (by decide))) hw (blanksV bL) tail htail
  have hb1_eq : (crossRight 1).len = ((Block.atom 2).seq scanRightZero).len := by
    simp [crossRight, repSeq]
  simp only [exits1_app, repSeq, entry_nop, entry_atom, ← hb1_eq] at s_cr
  have s_a1 : runP p (state (b1 : V) (revApp w (0 ∷ blanksV bL)) 0 (sndIdx tail)) 1 =
      leftViewV (bLoop : V) (revApp w (0 ∷ blanksV bL)) (0 ∷ sndIdx tail) := by
    apply run_one_of_next
    simpa [bLoop, b1, Nat.add_assoc, add_assoc, leftViewV, ArithmeticExecution.action] using
      atom_stepV ha1 (revApp w (0 ∷ blanksV bL)) 0 (sndIdx tail) (by norm_num)
  have hloop_inv : ∀ ku : V, ∀ u done kd bL₀ : V,
      BinarySymbols u ku → BinarySymbols done kd → ku + kd ≤ mw →
      ∃ t bL' : V,
        t ≤ (ku + 1) * (2 * mw + 12) ∧
        runP p (leftViewV (bLoop : V) (revApp u (0 ∷ revApp done (blanksV bL₀)))
            (vecApp done (0 ∷ sndIdx tail))) t =
        state (exits 0 : V) (revApp (vecApp u done) (blanksV bL')) 0
          (vecApp (vecApp u done) (0 ∷ sndIdx tail)) := by
    intro ku
    induction ku using peano_induction
    · exact copyNextToLeft_ind_definable _ _ _ (sndIdx tail) mw
    case zero =>
      intro u done kd bL₀ hu _ _
      obtain rfl : u = 0 := (binarySymbols_zero u).mp hu
      have s1 : runP p (leftViewV (bLoop : V) (0 ∷ revApp done (blanksV bL₀))
            (vecApp done (0 ∷ sndIdx tail))) 1 =
          state ((bLoop + 1 : Nat) : V) (revApp done (blanksV bL₀)) 0
            (vecApp done (0 ∷ sndIdx tail)) := by
        apply run_one_of_next
        simpa [leftViewV, ArithmeticExecution.action] using
          branch3_stepV_0 hbr (revApp done (blanksV bL₀)) (vecApp done (0 ∷ sndIdx tail))
      have s2 := gotoExit_execV 0 hg0 (revApp done (blanksV bL₀)) 0
        (vecApp done (0 ∷ sndIdx tail)) (by norm_num)
      refine ⟨1 + 1, bL₀, ?_, by simpa using run_comp s1 s2⟩
      calc (1 + 1 : V) ≤ 12 := by norm_num
        _ ≤ 2 * mw + 12 := le_add_self
        _ = (0 + 1) * (2 * mw + 12) := by oring
    case succ m' ih =>
      intro u done kd bL₀ hu hdone hsum
      obtain ⟨u', a, ha, rfl, hu'⟩ := binarySymbols_snoc_cases hu
      have hstep_branch : ∀ {bBranch : Nat} (b : Bool),
          a = (if b then 2 else 1) →
          Installed ((Block.atom 1).seq (scanLeftZero.seq ((pushLeftBit b).seq
            ((Block.atom 2).seq (scanRightZero.seq
              ((Block.atom (if b then 5 else 4)).seq
                ((Block.atom 1).retarget (fun _ => (1 : Fin 2))))))))) p
            bBranch (exits2 (exits 0) bLoop) →
          runP p (leftViewV (bLoop : V) (revApp (concat u' a) (0 ∷ revApp done (blanksV bL₀)))
              (vecApp done (0 ∷ sndIdx tail))) 1 =
            state (bBranch : V) (revApp u' (0 ∷ revApp done (blanksV bL₀))) 0
              (vecApp done (0 ∷ sndIdx tail)) →
          runP p (leftViewV (bLoop : V) (revApp (concat u' a) (0 ∷ revApp done (blanksV bL₀)))
              (vecApp done (0 ∷ sndIdx tail)))
            (1 + 1 + (m' + 1) + (2 * kd + 5) + 1 + (m' + 1) + 1 + 1) =
          leftViewV (bLoop : V) (revApp u' (0 ∷ revApp (a ∷ done) (blanksV (bL₀ - 1))))
            (vecApp (a ∷ done) (0 ∷ sndIdx tail)) := by
        intro bBranch b hab hcb hs1
        have ha_left := hcb.seq_left (Or.inl (by decide))
        have r1 := hcb.seq_right
        have hsl := r1.seq_left (Or.inl (by decide))
        have r2 := r1.seq_right
        have hpush := r2.seq_left (Or.inl (by decide))
        have r3 := r2.seq_right
        have ha_right := r3.seq_left (Or.inl (by decide))
        have r4 := r3.seq_right
        have hsr := r4.seq_left (Or.inl (by decide))
        have r5 := r4.seq_right
        have ha_wr := r5.seq_left (Or.inl (by decide))
        have ha_back := r5.seq_right.retarget
        have sb2 : runP p (state (bBranch : V) (revApp u' (0 ∷ revApp done (blanksV bL₀))) 0
              (vecApp done (0 ∷ sndIdx tail))) 1 =
            leftViewV ((bBranch + 1 : Nat) : V) (revApp u' (0 ∷ revApp done (blanksV bL₀)))
              (0 ∷ vecApp done (0 ∷ sndIdx tail)) := by
          apply run_one_of_next
          simpa [leftViewV, ArithmeticExecution.action] using
            atom_stepV ha_left (revApp u' (0 ∷ revApp done (blanksV bL₀))) 0
              (vecApp done (0 ∷ sndIdx tail)) (by norm_num)
        have sb3 := scanLeftZero_execV hsl hu' (0 ∷ revApp done (blanksV bL₀))
          (0 ∷ vecApp done (0 ∷ sndIdx tail)) (by simp)
        simp only [exits1_app, sndIdx_adjoin, entry_seq_of_pos_left] at sb3
        have sb4 := pushLeftBit_execV b hpush hdone bL₀
          (vecApp u' (0 ∷ vecApp done (0 ∷ sndIdx tail)))
        simp only [exits1_app, entry_atom_seq, ← hab] at sb4
        have sb5 : runP p (state ((bBranch + 1 + scanLeftZero.len + (pushLeftBit b).len : Nat) : V)
              (revApp (a ∷ done) (blanksV (bL₀ - 1))) 0
              (vecApp u' (0 ∷ vecApp done (0 ∷ sndIdx tail)))) 1 =
            cfgV ((bBranch + 1 + scanLeftZero.len + (pushLeftBit b).len + 1 : Nat) : V)
              (0 ∷ revApp (a ∷ done) (blanksV (bL₀ - 1)))
              (vecApp u' (0 ∷ vecApp done (0 ∷ sndIdx tail))) := by
          apply run_one_of_next
          simpa [cfgV, ArithmeticExecution.action] using
            atom_stepV ha_right (revApp (a ∷ done) (blanksV (bL₀ - 1))) 0
              (vecApp u' (0 ∷ vecApp done (0 ∷ sndIdx tail))) (by norm_num)
        have sb6 := scanRightZero_execV hsr hu' (0 ∷ revApp (a ∷ done) (blanksV (bL₀ - 1)))
          (0 ∷ vecApp done (0 ∷ sndIdx tail)) (by simp)
        simp only [exits1_app, sndIdx_adjoin, entry_atom_seq] at sb6
        have sb7 : runP p (state ((bBranch + 1 + scanLeftZero.len + (pushLeftBit b).len + 1 +
                scanRightZero.len : Nat) : V)
              (revApp u' (0 ∷ revApp (a ∷ done) (blanksV (bL₀ - 1)))) 0
              (vecApp done (0 ∷ sndIdx tail))) 1 =
            state ((bBranch + 1 + scanLeftZero.len + (pushLeftBit b).len + 1 +
                scanRightZero.len + 1 : Nat) : V)
              (revApp u' (0 ∷ revApp (a ∷ done) (blanksV (bL₀ - 1)))) a
              (vecApp done (0 ∷ sndIdx tail)) := by
          have ha_wr' : Installed (Block.atom (if b then 5 else 4)) p
              (bBranch + 1 + scanLeftZero.len + (pushLeftBit b).len + 1 + scanRightZero.len)
              (exits1 (bBranch + 1 + scanLeftZero.len + (pushLeftBit b).len + 1 +
                scanRightZero.len + 1)) := by
            simpa [Nat.add_assoc] using ha_wr
          apply run_one_of_next
          have hn := atom_stepV ha_wr'
            (revApp u' (0 ∷ revApp (a ∷ done) (blanksV (bL₀ - 1)))) 0
            (vecApp done (0 ∷ sndIdx tail)) (by norm_num)
          rw [hab]
          cases b <;> simpa [hab, ArithmeticExecution.action] using hn
        have sb8 : runP p (state ((bBranch + 1 + scanLeftZero.len + (pushLeftBit b).len + 1 +
                scanRightZero.len + 1 : Nat) : V)
              (revApp u' (0 ∷ revApp (a ∷ done) (blanksV (bL₀ - 1)))) a
              (vecApp done (0 ∷ sndIdx tail))) 1 =
            leftViewV (bLoop : V)
              (revApp u' (0 ∷ revApp (a ∷ done) (blanksV (bL₀ - 1))))
              (vecApp (a ∷ done) (0 ∷ sndIdx tail)) := by
          have ha3 : a < 3 := by rcases ha with rfl | rfl <;> norm_num
          apply run_one_of_next
          simpa [leftViewV, vecApp_adjoin, ArithmeticExecution.action] using
            atom_stepV ha_back (revApp u' (0 ∷ revApp (a ∷ done) (blanksV (bL₀ - 1)))) a
              (vecApp done (0 ∷ sndIdx tail)) ha3
        exact run_comp2 (run_comp2 (run_comp2 (run_comp
          hs1 sb2) sb3 sb4) sb5 sb6) sb7 sb8
      have s_iter : runP p (leftViewV (bLoop : V) (revApp (concat u' a) (0 ∷ revApp done (blanksV bL₀)))
            (vecApp done (0 ∷ sndIdx tail)))
          (1 + 1 + (m' + 1) + (2 * kd + 5) + 1 + (m' + 1) + 1 + 1) =
          leftViewV (bLoop : V) (revApp u' (0 ∷ revApp (a ∷ done) (blanksV (bL₀ - 1))))
            (vecApp (a ∷ done) (0 ∷ sndIdx tail)) := by
        rcases ha with rfl | rfl
        · exact hstep_branch false rfl hc1 (by
            rw [revApp_concat_eq, leftViewV_cons]
            apply run_one_of_next
            simpa [ArithmeticExecution.action] using
              branch3_stepV_1 hbr (revApp u' (0 ∷ revApp done (blanksV bL₀)))
                (vecApp done (0 ∷ sndIdx tail)))
        · exact hstep_branch true rfl hc2 (by
            rw [revApp_concat_eq, leftViewV_cons]
            apply run_one_of_next
            simpa [ArithmeticExecution.action] using
              branch3_stepV_2 hbr (revApp u' (0 ∷ revApp done (blanksV bL₀)))
                (vecApp done (0 ∷ sndIdx tail)))
      have hadone : BinarySymbols (a ∷ done) (kd + 1) := by
        rw [binarySymbols_succ]
        rcases ha with rfl | rfl
        · exact ⟨0, by norm_num, done, by simp, hdone⟩
        · exact ⟨1, by norm_num, done, by simp [one_add_one_eq_two], hdone⟩
      have hsum' : m' + (kd + 1) ≤ mw := by
        calc m' + (kd + 1) = (m' + 1) + kd := by oring
          _ ≤ mw := hsum
      obtain ⟨t', bL', ht', hrun'⟩ := ih u' (a ∷ done) (kd + 1) (bL₀ - 1) hu' hadone hsum'
      have hv_assoc : vecApp (concat u' a) done = vecApp u' (a ∷ done) := by
        rw [← vecApp_singleton, vecApp_assoc, vecApp_adjoin, vecApp_nil]
      refine ⟨(1 + 1 + (m' + 1) + (2 * kd + 5) + 1 + (m' + 1) + 1 + 1) + t', bL', ?_, ?_⟩
      · have h1 : 1 + 1 + (m' + 1) + (2 * kd + 5) + 1 + (m' + 1) + 1 + 1 ≤ 2 * mw + 12 := by
          have hm_le : m' + kd ≤ mw := le_trans (by
            calc m' + kd ≤ m' + kd + 1 := le_self_add
              _ = m' + (kd + 1) := by oring) hsum'
          calc 1 + 1 + (m' + 1) + (2 * kd + 5) + 1 + (m' + 1) + 1 + 1
              = 2 * (m' + kd) + 12 := by oring
            _ ≤ 2 * mw + 12 := add_le_r (mlL hm_le)
        calc (1 + 1 + (m' + 1) + (2 * kd + 5) + 1 + (m' + 1) + 1 + 1) + t'
            ≤ (2 * mw + 12) + (m' + 1) * (2 * mw + 12) := add_le_add h1 ht'
          _ = (m' + 1 + 1) * (2 * mw + 12) := by oring
      · rw [hv_assoc]; exact run_comp s_iter hrun'
  obtain ⟨t_loop, bL', ht_loop, s_loop⟩ :=
    hloop_inv mw w 0 0 bL hw (by simp) (by simp)
  simp only [revApp_nil, vecApp_nil, vecApp_nil_right] at s_loop
  refine ⟨((mw + 2) + 1) + t_loop, bL', ?_, run_comp2 s_cr s_a1 s_loop⟩
  have hpre_le : (mw + 2) + 1 ≤ 2 * mw + 12 := by
    calc (mw + 2) + 1 = mw + 3 := by oring
      _ ≤ mw + 12 := add_le_l (by norm_num)
      _ ≤ 2 * mw + 12 := le_add_eq (b := mw) (by oring)
  calc ((mw + 2) + 1) + t_loop
      ≤ (2 * mw + 12) + (mw + 1) * (2 * mw + 12) := add_le_add hpre_le ht_loop
    _ = (mw + 2) * (2 * mw + 12) := by oring

private theorem copyNextToLeft_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed copyNextToLeft p base exits)
    {w mw : V} (hw : BinarySymbols w mw) (bL : V) (ws : List V) (v bR : V) :
    ∃ t bL' bR' : V,
      t ≤ (mw + 2) * (2 * mw + 12) ∧
      runP p (anchorCfg base 0 bL (w :: ws) v bR) t =
      anchorCfg (exits 0) w bL' (w :: ws) v bR' := by
  cases ws with
  | nil =>
      obtain ⟨t, bL', ht, hrun⟩ := copyNextToLeft_raw_execV h hw bL
        (rightEnd v bR) (fstIdx_rightEnd v bR)
      rw [sndIdx_rightEnd, zero_adjoin_vecApp_eq_rightEnd] at hrun
      exact ⟨t, bL', _, ht, by simpa [anchorCfg, chainRight] using hrun⟩
  | cons w₂ ws' =>
      obtain ⟨t, bL', ht, hrun⟩ := copyNextToLeft_raw_execV h hw bL
        (0 ∷ chainRight (w₂ :: ws') v bR) (by simp)
      exact ⟨t, bL', bR, ht, by simpa [anchorCfg, chainRight] using hrun⟩

/-- Unary counter tape encoding `m` marked `1`s followed by `r + 1` unmarked `2`s. -/
noncomputable def unaryCounter (m r : V) : V :=
  repeatCons 1 m (repeatCons 2 (r + 1) 0)

private local instance unaryCounter_definable : 𝚺ᴬ₁-Function₂[V] unaryCounter := by
  unfold unaryCounter; definability
private theorem df_uc {k} {a b : (Fin k → V) → V} (ha : DFun a) (hb : DFun b) : DFun (fun v => unaryCounter (a v) (b v)) := Language.DefinableFunction₂.comp ha hb

private theorem repeatCons_eq_vecApp (a n ys : V) :
    repeatCons a n ys = vecApp (repeatCons a n 0) ys := by
  induction n using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => simp
  case succ n ih => simp [ih]

private theorem vecRev_repeatCons (a n : V) :
    vecRev (repeatCons a n 0) = repeatCons a n 0 := by
  induction n using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => simp
  case succ n ih =>
    rw [repeatCons_succ, vecRev_adjoin, ih, ← vecApp_singleton,
      ← repeatCons_eq_vecApp, repeatCons_comm_V]

private theorem revApp_repeatCons (a n ys : V) :
    revApp (repeatCons a n 0) ys = repeatCons a n ys := by
  rw [revApp, vecRev_repeatCons, ← repeatCons_eq_vecApp]

private theorem binarySymbols_repeatCons {a : V} (ha : a = 1 ∨ a = 2) (n : V) :
    BinarySymbols (repeatCons a n 0) n := by
  refine ⟨by simp [repeatCons_length], fun i hi => ?_⟩
  rw [repeatCons_nth_lt a n 0 i hi]; exact ha

private theorem unaryCounter_binarySymbols (m r : V) :
    BinarySymbols (unaryCounter m r) (m + r + 1) := by
  rw [unaryCounter, repeatCons_eq_vecApp, show m + r + 1 = m + (r + 1) by oring]
  exact binarySymbols_vecApp (binarySymbols_repeatCons (Or.inl rfl) m)
    (binarySymbols_repeatCons (Or.inr rfl) (r + 1))

private theorem unaryCounter_valid (m r : V) :
    BinarySymbols (unaryCounter m r) (len (unaryCounter m r)) ∧ 1 ≤ len (unaryCounter m r) := by
  have hb := unaryCounter_binarySymbols m r
  rw [hb.1]
  exact ⟨hb, le_add_self⟩

private theorem markOneTwo_ones_definable (ep qLoop rest L : V) :
    Language.DefinablePred ℒₒᵣ fun m₀ : V =>
      ∀ k : V,
        ArithmeticExecution.run ep
          (cfgV qLoop (repeatCons 1 k (0 ∷ L)) (vecApp (repeatCons 1 m₀ 0) rest)) (2 * m₀) =
        cfgV qLoop (repeatCons 1 (k + m₀) (0 ∷ L)) rest := by
  change DPred _; fast_pred

private theorem Installed.seq_split {k : Nat} {B₁ : Block 1} {B₂ : Block k}
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin k → Nat}
    (h : Installed (B₁.seq B₂) p base exits) (h₂ : 0 < B₂.len) :
    Installed B₁ p base (exits1 (base + B₁.len)) ∧
      Installed B₂ p (base + B₁.len) exits := by
  refine ⟨?_, h.seq_right⟩
  have hl := h.seq_left (Or.inr h₂)
  rwa [entry_of_pos h₂] at hl

private theorem Installed.seq2_split {k : Nat} {B : Block 2} {C₀ C₁ : Block k}
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin k → Nat}
    (h : Installed (B.seq2 C₀ C₁) p base exits) (h₀ : 0 < C₀.len) (h₁ : 0 < C₁.len) :
    Installed B p base (exits2 (base + B.len) (base + B.len + C₀.len)) ∧
      Installed C₀ p (base + B.len) exits ∧
      Installed C₁ p (base + B.len + C₀.len) exits := by
  obtain ⟨hb, hc0, hc1⟩ := h.seq2_parts (Or.inr h₀) (Or.inr h₁)
  rw [entry_of_pos h₀, entry_of_pos h₁] at hb
  exact ⟨hb, hc0, hc1⟩

private theorem Installed.seq3_split {k : Nat} {B : Block 3} {C₀ C₁ C₂ : Block k}
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin k → Nat}
    (h : Installed (seq3 B C₀ C₁ C₂) p base exits)
    (h₀ : 0 < C₀.len) (h₁ : 0 < C₁.len) (h₂ : 0 < C₂.len) :
    let b0 := base + B.len
    let b1 := b0 + C₀.len
    let b2 := b1 + C₁.len
    Installed B p base (exits3 b0 b1 b2) ∧
      Installed C₀ p b0 exits ∧ Installed C₁ p b1 exits ∧ Installed C₂ p b2 exits := by
  obtain ⟨hb, hc0, hc1, hc2⟩ := Installed.seq3_parts h (Or.inr h₀) (Or.inr h₁) (Or.inr h₂)
  rw [entry_of_pos h₀, entry_of_pos h₁, entry_of_pos h₂] at hb
  exact ⟨hb, hc0, hc1, hc2⟩

private theorem markOneTwo_raw_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed markOneTwo p base exits) (m r L tail : V) (htail : fstIdx tail = 0) :
    (r = 0 →
      runP p (state (base : V) L 0 (vecApp (unaryCounter m 0) tail)) (3 * m + 5) =
      state (exits 0 : V) L 0 (vecApp (unaryCounter m 0) (0 ∷ sndIdx tail))) ∧
    (∀ r' : V, r = r' + 1 →
      runP p (state (base : V) L 0 (vecApp (unaryCounter m (r' + 1)) tail)) (3 * m + 6) =
      state (exits 1 : V) L 0 (vecApp (unaryCounter (m + 1) r') tail)) := by
  obtain ⟨ha0, hloop⟩ := Installed.seq_split h (by simp)
  let bLoop := base + (Block.atom 2).len
  obtain ⟨hbr1, hc0, hc1, hg2⟩ := Installed.seq3_split
    (Installed.loop2_body (by simp) hloop) (by simp) (by simp) (by simp)
  obtain ⟨hbr2, hs0, hs1⟩ := Installed.seq2_split hc1 (by simp) (by simp)
  let bG2 := bLoop + (Block.branch3 ((0 : Fin 3), 1) (2, 2) (1, 2)).len +
    (scanLeftZero.retarget (fun _ => (0 : Fin 2))).len +
    ((Block.branch3 ((0 : Fin 2), 1) (1, 1) (1, 1)).seq2
      (scanLeftZero.retarget (fun _ => (0 : Fin 2)))
      ((Block.atom 4).seq (scanLeftZero.retarget (fun _ => (1 : Fin 2))))).len
  have hones : ∀ (rest : V), fstIdx rest < 3 → ∀ (m₀ k : V),
      runP p (cfgV (bLoop : V) (repeatCons 1 k (0 ∷ L)) (vecApp (repeatCons 1 m₀ 0) rest)) (2 * m₀) =
      cfgV (bLoop : V) (repeatCons 1 (k + m₀) (0 ∷ L)) rest := by
    intro rest hrest m₀
    induction m₀ using peano_induction
    · exact markOneTwo_ones_definable _ _ rest L
    case zero => intro k; simp
    case succ m₀ ih =>
      intro k
      have step1 : runP p (cfgV (bLoop : V) (repeatCons 1 k (0 ∷ L))
            (1 ∷ vecApp (repeatCons 1 m₀ 0) rest)) 1 =
          cfgV (bG2 : V) (repeatCons 1 (k + 1) (0 ∷ L)) (vecApp (repeatCons 1 m₀ 0) rest) := by
        apply run_one_of_next
        simpa [bG2, bLoop, cfgV, ArithmeticExecution.action] using
          branch3_stepV_1 hbr1 (repeatCons 1 k (0 ∷ L)) (vecApp (repeatCons 1 m₀ 0) rest)
      have hhd_lt : fstIdx (vecApp (repeatCons 1 m₀ 0) rest) < 3 := by
        rcases zero_or_succ m₀ with rfl | ⟨m', rfl⟩
        · simpa using hrest
        · norm_num
      have step2 : runP p (cfgV (bG2 : V) (repeatCons 1 (k + 1) (0 ∷ L)) (vecApp (repeatCons 1 m₀ 0) rest)) 1 =
          cfgV (bLoop : V) (repeatCons 1 (k + 1) (0 ∷ L)) (vecApp (repeatCons 1 m₀ 0) rest) := by
        simpa [bG2, bLoop, cfgV] using gotoExit_execV 2 hg2 (repeatCons 1 (k + 1) (0 ∷ L))
          (fstIdx (vecApp (repeatCons 1 m₀ 0) rest)) (sndIdx (vecApp (repeatCons 1 m₀ 0) rest)) hhd_lt
      have step3 := ih (k + 1)
      rw [repeatCons_succ, vecApp_adjoin,
        show 2 * (m₀ + 1) = 1 + 1 + 2 * m₀ by oring,
        show k + (m₀ + 1) = (k + 1) + m₀ by oring]
      exact run_comp2 step1 step2 step3
  let bInner := bLoop + (Block.branch3 ((0 : Fin 3), 1) (2, 2) (1, 2)).len +
    (scanLeftZero.retarget (fun _ => (0 : Fin 2))).len
  constructor
  · intro _
    have hu0 : vecApp (unaryCounter m 0) tail = vecApp (repeatCons 1 m 0) (2 ∷ tail) := by
      rw [unaryCounter, repeatCons_eq_vecApp 1 m, vecApp_assoc, zero_add,
        show (1 : V) = 0 + 1 by simp, repeatCons_succ, repeatCons_zero]
      simp
    have s0 : runP p (state (base : V) L 0 (vecApp (unaryCounter m 0) tail)) 1 =
        cfgV (bLoop : V) (repeatCons 1 0 (0 ∷ L))
          (vecApp (repeatCons 1 m 0) (2 ∷ tail)) := by
      rw [hu0]
      apply run_one_of_next
      simpa [bLoop, cfgV, ArithmeticExecution.action] using
        atom_stepV ha0 L 0 (vecApp (repeatCons 1 m 0) (2 ∷ tail)) (by norm_num)
    have s1 := hones (2 ∷ tail) (by norm_num) m 0
    simp only [zero_add, cfgV_cons] at s1
    have s2 : runP p (state (bLoop : V) (repeatCons 1 m (0 ∷ L)) 2 tail) 1 =
        state (bInner : V) (2 ∷ repeatCons 1 m (0 ∷ L)) 0 (sndIdx tail) := by
      apply run_one_of_next
      simpa [bInner, bLoop, htail, ArithmeticExecution.action] using
        branch3_stepV_2 hbr1 (repeatCons 1 m (0 ∷ L)) tail
    have s3 : runP p (state (bInner : V) (2 ∷ repeatCons 1 m (0 ∷ L)) 0 (sndIdx tail)) 1 =
        leftViewV ((bInner + (Block.branch3 ((0 : Fin 2), 1) (1, 1) (1, 1)).len : Nat) : V)
          (revApp (unaryCounter m 0) (0 ∷ L)) (0 ∷ sndIdx tail) := by
      have hrev : revApp (unaryCounter m 0) (0 ∷ L) = 2 ∷ repeatCons 1 m (0 ∷ L) := by
        rw [unaryCounter, repeatCons_eq_vecApp 1 m, revApp_vecApp,
          zero_add, show (1 : V) = 0 + 1 by simp, repeatCons_succ, repeatCons_zero]
        simp [revApp_repeatCons]
      rw [hrev]
      apply run_one_of_next
      simpa [bInner, bLoop, leftViewV, ArithmeticExecution.action] using
        branch3_stepV_0 hbr2 (2 ∷ repeatCons 1 m (0 ∷ L)) (sndIdx tail)
    have huc := unaryCounter_binarySymbols m 0
    rw [add_zero] at huc
    have s4 := scanLeftZero_execV hs0.retarget huc (0 ∷ L) (0 ∷ sndIdx tail) (by simp)
    rw [show 3 * m + 5 = 1 + 2 * m + 1 + 1 + (m + 1 + 1) by oring]
    exact run_comp2 (run_comp2 s0 s1 s2) s3 (by simpa [bInner, bLoop, exits3_zero] using s4)
  · intro r' _
    have hu1 : vecApp (unaryCounter m (r' + 1)) tail =
        vecApp (repeatCons 1 m 0) (2 ∷ 2 ∷ vecApp (repeatCons 2 r' 0) tail) := by
      rw [unaryCounter, repeatCons_eq_vecApp 1 m, vecApp_assoc,
        repeatCons_succ, repeatCons_succ, repeatCons_eq_vecApp 2 r']
      simp
    have s0 : runP p (state (base : V) L 0 (vecApp (unaryCounter m (r' + 1)) tail)) 1 =
        cfgV (bLoop : V) (repeatCons 1 0 (0 ∷ L))
          (vecApp (repeatCons 1 m 0) (2 ∷ 2 ∷ vecApp (repeatCons 2 r' 0) tail)) := by
      rw [hu1]
      apply run_one_of_next
      simpa [bLoop, cfgV, ArithmeticExecution.action] using
        atom_stepV ha0 L 0
          (vecApp (repeatCons 1 m 0) (2 ∷ 2 ∷ vecApp (repeatCons 2 r' 0) tail)) (by norm_num)
    have s1 := hones (2 ∷ 2 ∷ vecApp (repeatCons 2 r' 0) tail) (by norm_num) m 0
    simp only [zero_add, cfgV_cons] at s1
    have s2 : runP p (state (bLoop : V) (repeatCons 1 m (0 ∷ L)) 2 (2 ∷ vecApp (repeatCons 2 r' 0) tail)) 1 =
        state (bInner : V) (2 ∷ repeatCons 1 m (0 ∷ L)) 2 (vecApp (repeatCons 2 r' 0) tail) := by
      apply run_one_of_next
      simpa [bInner, bLoop, ArithmeticExecution.action] using
        branch3_stepV_2 hbr1 (repeatCons 1 m (0 ∷ L)) (2 ∷ vecApp (repeatCons 2 r' 0) tail)
    let bWr := bInner + (Block.branch3 ((0 : Fin 2), 1) (1, 1) (1, 1)).len +
      (scanLeftZero.retarget (fun _ => (0 : Fin 2))).len
    have s3 : runP p (state (bInner : V) (2 ∷ repeatCons 1 m (0 ∷ L)) 2 (vecApp (repeatCons 2 r' 0) tail)) 1 =
        state (bWr : V) (repeatCons 1 m (0 ∷ L)) 2 (2 ∷ vecApp (repeatCons 2 r' 0) tail) := by
      apply run_one_of_next
      simpa [bWr, bInner, bLoop, ArithmeticExecution.action] using
        branch3_stepV_2 hbr2 (2 ∷ repeatCons 1 m (0 ∷ L)) (vecApp (repeatCons 2 r' 0) tail)
    obtain ⟨hs1_a, hs1_s⟩ := Installed.seq_split hs1 (by simp)
    have s4 : runP p (state (bWr : V) (repeatCons 1 m (0 ∷ L)) 2 (2 ∷ vecApp (repeatCons 2 r' 0) tail)) 1 =
        leftViewV ((bWr + (Block.atom 4).len : Nat) : V) (revApp (repeatCons 1 (m + 1) 0) (0 ∷ L))
          (vecApp (repeatCons 2 (r' + 1) 0) tail) := by
      rw [revApp_repeatCons 1 (m + 1), repeatCons_succ 2 r' 0, vecApp_adjoin]
      apply run_one_of_next
      simpa [bWr, bInner, bLoop, leftViewV, ArithmeticExecution.action] using
        atom_stepV hs1_a (repeatCons 1 m (0 ∷ L)) 2 (2 ∷ vecApp (repeatCons 2 r' 0) tail) (by norm_num)
    have s5 := scanLeftZero_execV hs1_s.retarget (binarySymbols_repeatCons (Or.inl rfl) (m + 1))
      (0 ∷ L) (vecApp (repeatCons 2 (r' + 1) 0) tail) (by simp)
    have huc_end : vecApp (repeatCons 1 (m + 1) 0) (vecApp (repeatCons 2 (r' + 1) 0) tail) =
        vecApp (unaryCounter (m + 1) r') tail := by
      rw [unaryCounter, repeatCons_eq_vecApp 1 (m + 1) (repeatCons 2 (r' + 1) 0), vecApp_assoc]
    simp only [exits3_one, sndIdx_adjoin, huc_end] at s5
    rw [show 3 * m + 6 = 1 + 2 * m + 1 + 1 + 1 + (m + 1 + 1) by oring]
    exact run_comp2 (run_comp2 (run_comp s0 s1) s2 s3) s4 (by simpa [bWr, bInner, bLoop] using s5)

private theorem markOneTwo_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed markOneTwo p base exits) (m r : V) (u bL : V) (ws : List V) (v bR : V) :
    (r = 0 → ∃ bR' : V,
      runP p (anchorCfg base u bL (unaryCounter m 0 :: ws) v bR) (3 * m + 5) =
      anchorCfg (exits 0) u bL (unaryCounter m 0 :: ws) v bR') ∧
    (∀ r' : V, r = r' + 1 →
      runP p (anchorCfg base u bL (unaryCounter m (r' + 1) :: ws) v bR) (3 * m + 6) =
      anchorCfg (exits 1) u bL (unaryCounter (m + 1) r' :: ws) v bR) := by
  cases ws with
  | nil =>
      have hraw := markOneTwo_raw_execV h m r (revApp u (blanksV bL))
        (rightEnd v bR) (fstIdx_rightEnd v bR)
      refine ⟨fun hr0 => ?_, fun r' hr => by simpa [anchorCfg, chainRight] using hraw.2 r' hr⟩
      have h0 := hraw.1 hr0
      rw [sndIdx_rightEnd, zero_adjoin_vecApp_eq_rightEnd] at h0
      exact ⟨_, by simpa [anchorCfg, chainRight] using h0⟩
  | cons w₂ ws' =>
      have hraw := markOneTwo_raw_execV h m r (revApp u (blanksV bL))
        (0 ∷ chainRight (w₂ :: ws') v bR) (by simp)
      exact ⟨fun hr0 => ⟨bR, by simpa [anchorCfg, chainRight] using hraw.1 hr0⟩,
        fun r' hr => by simpa [anchorCfg, chainRight] using hraw.2 r' hr⟩

private theorem restoreOnes_loop_definable (ep qLoop qScan tail L : V) :
    Language.DefinablePred ℒₒᵣ fun mu : V =>
      ∀ u k : V, BinarySymbols u mu →
        ∃ t : V, t ≤ 2 * mu + 1 ∧
          ArithmeticExecution.run ep
            (cfgV qLoop (repeatCons 2 k (0 ∷ L)) (vecApp u tail)) t =
          leftViewV qScan (repeatCons 2 (k + mu) (0 ∷ L)) (0 ∷ sndIdx tail) := by
  change DPred _; fast_pred

private theorem restoreOnes_raw_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed restoreOnes p base exits)
    {w mw : V} (hw : BinarySymbols w mw) (L tail : V) (htail : fstIdx tail = 0) :
    ∃ t : V, t ≤ 3 * mw + 3 ∧
      runP p (state (base : V) L 0 (vecApp w tail)) t =
      state (exits 0 : V) L 0 (vecApp (repeatCons 2 mw 0) (0 ∷ sndIdx tail)) := by
  have ha0 := h.seq_left (Or.inl (by decide))
  have hr1 := h.seq_right
  have hloop := hr1.seq_left (Or.inl (by decide))
  have hsl := hr1.seq_right
  let bLoop := base + 1
  let bScan := base + 1 + 1
  have hbr := hloop.loop (by decide)
  have s0 : runP p (state (base : V) L 0 (vecApp w tail)) 1 =
      cfgV (bLoop : V) (repeatCons 2 0 (0 ∷ L)) (vecApp w tail) := by
    apply run_one_of_next
    simpa [bLoop, cfgV, ArithmeticExecution.action] using
      atom_stepV ha0 L 0 (vecApp w tail) (by norm_num)
  have hloop_inv : ∀ mu : V, ∀ u k : V, BinarySymbols u mu →
      ∃ t : V, t ≤ 2 * mu + 1 ∧
        runP p (cfgV (bLoop : V) (repeatCons 2 k (0 ∷ L)) (vecApp u tail)) t =
        leftViewV (bScan : V) (repeatCons 2 (k + mu) (0 ∷ L)) (0 ∷ sndIdx tail) := by
    intro mu
    induction mu using peano_induction
    · exact restoreOnes_loop_definable _ _ _ tail L
    case zero =>
      intro u k hu
      obtain rfl : u = 0 := (binarySymbols_zero u).mp hu
      refine ⟨1, by norm_num, ?_⟩
      apply run_one_of_next
      simpa [bScan, bLoop, cfgV, leftViewV, htail, ArithmeticExecution.action] using
        branch3_stepV_0 hbr (repeatCons 2 k (0 ∷ L)) (sndIdx tail)
    case succ m' ih =>
      intro u k hu
      obtain ⟨b0, hb0, u', rfl, hu'⟩ := (binarySymbols_succ u m').mp hu
      obtain ⟨t', ht', hrun'⟩ := ih u' (k + 1) hu'
      rw [show (k + 1) + m' = k + (m' + 1) by oring] at hrun'
      rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb0) with rfl | rfl
      · have st1 : runP p (cfgV (bLoop : V) (repeatCons 2 k (0 ∷ L)) ((0 + 1) ∷ vecApp u' tail)) 1 =
            state (bLoop : V) (repeatCons 2 k (0 ∷ L)) 2 (vecApp u' tail) := by
          apply run_one_of_next
          simpa [bLoop, cfgV, ArithmeticExecution.action] using
            branch3_stepV_1 hbr (repeatCons 2 k (0 ∷ L)) (vecApp u' tail)
        have st2 : runP p (state (bLoop : V) (repeatCons 2 k (0 ∷ L)) 2 (vecApp u' tail)) 1 =
            cfgV (bLoop : V) (repeatCons 2 (k + 1) (0 ∷ L)) (vecApp u' tail) := by
          apply run_one_of_next
          simpa [bLoop, cfgV, ArithmeticExecution.action] using
            branch3_stepV_2 hbr (repeatCons 2 k (0 ∷ L)) (vecApp u' tail)
        refine ⟨(1 + 1) + t', ?_, ?_⟩
        · calc (1 + 1) + t' ≤ 2 + (2 * m' + 1) := add_le_add (by norm_num) ht'
            _ = 2 * (m' + 1) + 1 := by oring
        · rw [vecApp_adjoin]; exact run_comp2 st1 st2 hrun'
      · have st1 : runP p (cfgV (bLoop : V) (repeatCons 2 k (0 ∷ L)) ((1 + 1) ∷ vecApp u' tail)) 1 =
            cfgV (bLoop : V) (repeatCons 2 (k + 1) (0 ∷ L)) (vecApp u' tail) := by
          apply run_one_of_next
          simpa [bLoop, cfgV, one_add_one_eq_two, ArithmeticExecution.action] using
            branch3_stepV_2 hbr (repeatCons 2 k (0 ∷ L)) (vecApp u' tail)
        refine ⟨1 + t', ?_, ?_⟩
        · calc 1 + t' ≤ 2 + (2 * m' + 1) := add_le_add (by norm_num) ht'
            _ = 2 * (m' + 1) + 1 := by oring
        · rw [vecApp_adjoin]; exact run_comp st1 hrun'
  obtain ⟨t_loop, ht_loop, s1⟩ := hloop_inv mw w 0 hw
  rw [zero_add, ← revApp_repeatCons 2 mw] at s1
  have s2 := scanLeftZero_execV hsl (binarySymbols_repeatCons (Or.inr rfl) mw)
    (0 ∷ L) (0 ∷ sndIdx tail) (by simp)
  refine ⟨1 + t_loop + (mw + 1), ?_, run_comp2 s0 s1 (by simpa [bScan] using s2)⟩
  calc 1 + t_loop + (mw + 1)
      ≤ 1 + (2 * mw + 1) + (mw + 1) := add_le_r (add_le_l ht_loop)
    _ = 3 * mw + 3 := by oring

private theorem restoreOnes_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed restoreOnes p base exits)
    {w mw : V} (hw : BinarySymbols w mw) (u bL : V) (ws : List V) (v bR : V) :
    ∃ t bR' : V, t ≤ 3 * mw + 3 ∧
      runP p (anchorCfg base u bL (w :: ws) v bR) t =
      anchorCfg (exits 0) u bL (repeatCons 2 mw 0 :: ws) v bR' := by
  cases ws with
  | nil =>
      obtain ⟨t, ht, hrun⟩ := restoreOnes_raw_execV h hw (revApp u (blanksV bL))
        (rightEnd v bR) (fstIdx_rightEnd v bR)
      rw [sndIdx_rightEnd, zero_adjoin_vecApp_eq_rightEnd] at hrun
      exact ⟨t, _, ht, by simpa [anchorCfg, chainRight] using hrun⟩
  | cons w₂ ws' =>
      obtain ⟨t, ht, hrun⟩ := restoreOnes_raw_execV h hw (revApp u (blanksV bL))
        (0 ∷ chainRight (w₂ :: ws') v bR) (by simp)
      exact ⟨t, bR, ht, by simpa [anchorCfg, chainRight] using hrun⟩

private theorem restoreOnes_unaryCounter_eq (m r : V) :
    repeatCons 2 (m + r + 1) 0 = unaryCounter 0 (m + r) := by
  simp [unaryCounter]

/-! ### Streaming Formula Restriction (`restrictTransducer`) in `Peano` -/

private theorem emitVar0_len_pos (d : Nat) (bit : Bool) : 0 < (emitVar0 d bit).len := by
  cases bit <;> simp [emitVar0]

private theorem copyUnaryTail_len_pos (d : Nat) : 0 < (copyUnaryTail d).len := by
  simp [copyUnaryTail]

attribute [local simp] emitVar0_len_pos copyUnaryTail_len_pos

private theorem emitVar0_execV [V↓[ℒₒᵣ] ⊧* Peano] (bit : Bool)
    {p : BinaryMachine.Program} (mid : List V) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (emitVar0 mid.length bit) p base exits)
    (hmid : ValidMid mid) {out mout : V} (hout : BinarySymbols out mout)
    (u bL bR : V) :
    ∃ t bR' : V, t ≤ 8 * midSteps mid + 8 * mout + 44 ∧
      runP p (anchorCfg base u bL mid (vecRev out) bR) t =
      anchorCfg (exits 0) u bL mid (vecRev (var0Out bit out)) bR' := by
  have hrev0 := binarySymbols_vecRev hout
  have hb1 : BinarySymbols (1 ∷ out) (mout + 1) :=
    (binarySymbols_succ _ _).mpr ⟨0, by norm_num, out, by simp, hout⟩
  cases bit
  · dsimp only [emitVar0, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨he1, he2⟩ := Installed.seq_split h (by simp)
    obtain ⟨bR₁, s1⟩ := emitRight_anchor_execV false mid he1 hmid hrev0 u bL bR
    simp only [exits1_app, Bool.false_eq_true, ↓reduceIte, ← vecRev_adjoin] at s1
    obtain ⟨bR₂, s2⟩ := emitRight_anchor_execV false mid he2 hmid
      (binarySymbols_vecRev hb1) u bL bR₁
    simp only [Bool.false_eq_true, ↓reduceIte, ← vecRev_adjoin] at s2
    refine ⟨(2 * midSteps mid + 2 * mout + 5) + (2 * midSteps mid + 2 * (mout + 1) + 5),
      bR₂, ?_, by simpa [var0Out] using run_comp s1 s2⟩
    calc (2 * midSteps mid + 2 * mout + 5) + (2 * midSteps mid + 2 * (mout + 1) + 5)
        = (4 * midSteps mid + 4 * mout + 12) := by oring
      _ ≤ (4 * midSteps mid + 4 * mout + 44) := add_le_l (by norm_num)
      _ ≤ 8 * midSteps mid + 8 * mout + 44 := le_add_eq (b := (4 * midSteps mid + 4 * mout)) (by oring)
  · dsimp only [emitVar0, ↓reduceIte] at h
    obtain ⟨he1, hr1⟩ := Installed.seq_split h (by simp)
    obtain ⟨he2, hr2⟩ := Installed.seq_split hr1 (by simp)
    obtain ⟨he3, he4⟩ := Installed.seq_split hr2 (by simp)
    have hb2 : BinarySymbols (2 ∷ 1 ∷ out) (mout + 1 + 1) :=
      (binarySymbols_succ _ _).mpr ⟨1, by norm_num, 1 ∷ out, by simp [one_add_one_eq_two], hb1⟩
    have hb3 : BinarySymbols (1 ∷ 2 ∷ 1 ∷ out) (mout + 1 + 1 + 1) :=
      (binarySymbols_succ _ _).mpr ⟨0, by norm_num, 2 ∷ 1 ∷ out, by simp, hb2⟩
    obtain ⟨bR₁, s1⟩ := emitRight_anchor_execV false mid he1 hmid hrev0 u bL bR
    simp only [exits1_app, Bool.false_eq_true, ↓reduceIte, ← vecRev_adjoin] at s1
    obtain ⟨bR₂, s2⟩ := emitRight_anchor_execV true mid he2 hmid
      (binarySymbols_vecRev hb1) u bL bR₁
    simp only [exits1_app, ↓reduceIte, ← vecRev_adjoin] at s2
    obtain ⟨bR₃, s3⟩ := emitRight_anchor_execV false mid he3 hmid
      (binarySymbols_vecRev hb2) u bL bR₂
    simp only [exits1_app, Bool.false_eq_true, ↓reduceIte, ← vecRev_adjoin] at s3
    obtain ⟨bR₄, s4⟩ := emitRight_anchor_execV false mid he4 hmid
      (binarySymbols_vecRev hb3) u bL bR₃
    simp only [Bool.false_eq_true, ↓reduceIte, ← vecRev_adjoin] at s4
    refine ⟨(2 * midSteps mid + 2 * mout + 5) +
      (2 * midSteps mid + 2 * (mout + 1) + 5) +
      (2 * midSteps mid + 2 * (mout + 1 + 1) + 5) +
      (2 * midSteps mid + 2 * (mout + 1 + 1 + 1) + 5),
      bR₄, ?_, by simpa [var0Out] using run_comp2 (run_comp s1 s2) s3 s4⟩
    calc (2 * midSteps mid + 2 * mout + 5) +
          (2 * midSteps mid + 2 * (mout + 1) + 5) +
          (2 * midSteps mid + 2 * (mout + 1 + 1) + 5) +
          (2 * midSteps mid + 2 * (mout + 1 + 1 + 1) + 5)
        = 8 * midSteps mid + 8 * mout + 32 := by oring
      _ ≤ 8 * midSteps mid + 8 * mout + 44 := add_le_l (by norm_num)

private theorem tokFrom_add (v₀ st₀ t k : V) :
    tokFrom v₀ st₀ (t + k) =
      tokFrom (π₁ (tokFrom v₀ st₀ t)) (π₂ (tokFrom v₀ st₀ t)) k := by
  induction k using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => simp
  case succ k ih => rw [← add_assoc, tokFrom_succ, ih, tokFrom_succ]

private theorem tokFrom_label_six {u st₀ : V} (h6 : label st₀ = 6) (k : V) :
    label (π₂ (tokFrom u st₀ k)) = 6 := by
  induction k using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => simpa using h6
  case succ k ih =>
    rw [tokFrom_succ, tokStepV]
    by_cases hv : π₁ (tokFrom u st₀ k) = 0
    · simpa [hv] using ih
    · simp [hv, tokNextState_label_six ih]

private theorem tok_not_six_of_final_one {tl t : V} (ht : t ≤ len tl)
    (htl : BinarySymbols tl (len tl))
    (hlbl : label (π₂ (tokFrom tl (state 0 1 0 0) (len tl))) = 1) :
    label (π₂ (tokFrom tl (state 0 1 0 0) t)) ≠ 6 := by
  intro h6
  obtain ⟨_, _, hlrem, _, _⟩ := restFrom_phase_inv false htl t ht
  have hadd : len tl = t + len (π₁ (tokFrom tl (state 0 1 0 0) t)) := by
    rw [add_comm]; exact hlrem.symm
  have hfinal := tokFrom_label_six (u := π₁ (tokFrom tl (state 0 1 0 0) t)) h6
    (len (π₁ (tokFrom tl (state 0 1 0 0) t)))
  rw [← tokFrom_add, ← hadd, hlbl] at hfinal
  norm_num at hfinal

private theorem rest_nonfinal_step (bit : Bool) {tl t : V}
    (htl : BinarySymbols tl (len tl))
    (hlbl : label (π₂ (tokFrom tl (state 0 1 0 0) (len tl))) = 1)
    (ht : t ≤ len tl)
    (hrph : π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t)) ≠ 1) :
    ∃ sym rem' : V,
      (sym = 1 ∨ sym = 2) ∧
      π₁ (restFrom bit tl ⟪0, 0⟫ t) = sym ∷ rem' ∧
      BinarySymbols rem' (len rem') ∧
      len rem' + 1 = len (π₁ (restFrom bit tl ⟪0, 0⟫ t)) ∧
      t + 1 ≤ len tl ∧
      BinarySymbols (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t)))
        (len (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t)))) ∧
      len (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))) ≤ t ∧
      restFrom bit tl ⟪0, 0⟫ (t + 1) =
        ⟪rem', restNext bit sym ⟪π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t)),
          π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))⟫⟫ := by
  obtain ⟨hrem, hbrem, hlrem, hbout, hrel⟩ := restFrom_phase_inv bit htl t ht
  have hne6 := tok_not_six_of_final_one ht htl hlbl
  set rem := π₁ (restFrom bit tl ⟪0, 0⟫ t)
  set rph := π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t))
  set out := π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))
  set st := π₂ (tokFrom tl (state 0 1 0 0) t)
  have hst_ne1_and_len : label st ≠ 1 ∧ len out ≤ t := by
    rcases hrel with herr | ⟨_, hls, _, _, hlo⟩ | ⟨hr1, _, _, _, _, _⟩ |
      ⟨_, hls, _, _, _, hlo⟩ | ⟨_, hls, _, _, _, hlo⟩ | ⟨_, hls, _, _, _, hlo⟩ |
      ⟨_, hls, _, _, _, _, hlo⟩ | ⟨_, hls, _, _, _, _, hlo⟩
    · exact absurd herr hne6
    · exact ⟨by rw [hls]; norm_num, le_of_eq hlo⟩
    · exact absurd hr1 hrph
    · exact ⟨by rw [hls]; norm_num, hlo⟩
    · exact ⟨by rw [hls]; norm_num, le_trans le_self_add hlo⟩
    · exact ⟨by rw [hls]; norm_num, le_trans le_self_add hlo⟩
    · exact ⟨by rw [hls]; norm_num, le_trans le_self_add hlo⟩
    · exact ⟨by rw [hls]; norm_num, hlo⟩
  have hrem_ne : rem ≠ 0 := by
    intro h0
    have ht_eq : t = len tl := by simpa [ ← hrem, h0 ] using hlrem
    exact hst_ne1_and_len.1 (by simpa [st, ht_eq] using hlbl)
  rcases nil_or_adjoin rem with hnil | ⟨sym, rem', hrem_ad⟩
  · exact absurd hnil hrem_ne
  have hsym : sym = 1 ∨ sym = 2 := by
    have h0 := hbrem.2 0 (by rw [← hrem, hrem_ad]; simp)
    rwa [← hrem, hrem_ad, nth_adjoin_zero] at h0
  have hbrem' : BinarySymbols rem' (len rem') := by
    refine ⟨rfl, fun i hi => ?_⟩
    have hi1 := hbrem.2 (i + 1) (by
      rw [← hrem, hrem_ad, len_adjoin]; exact add_lt_add_of_lt_of_le hi (le_refl 1))
    rwa [← hrem, hrem_ad, nth_adjoin_succ] at hi1
  have ht1 : t + 1 ≤ len tl := by
    rw [← hlrem, ← hrem, hrem_ad, len_adjoin]
    calc t + 1 ≤ len rem' + (t + 1) := le_add_self
      _ = len rem' + 1 + t := by oring
  have hstep : restFrom bit tl ⟪0, 0⟫ (t + 1) = ⟪rem', restNext bit sym ⟪rph, out⟫⟫ := by
    rw [restFrom_succ, restStepV]
    have hrst_eta : π₂ (restFrom bit tl ⟪0, 0⟫ t) = ⟪rph, out⟫ := by simp [rph, out]
    have hrem_ad' : π₁ (restFrom bit tl ⟪0, 0⟫ t) = sym ∷ rem' := hrem_ad
    rw [hrst_eta, hrem_ad']
    simp
  exact ⟨sym, rem', hsym, hrem_ad, hbrem', by rw [hrem_ad, len_adjoin],
    ht1, hbout, hst_ne1_and_len.2, hstep⟩

private theorem copyUnaryTail_ind_definable (bit : Bool) (bBase bExit : Nat)
    (ep tl stay RStep : V) (mid : List V) :
    Language.DefinablePred ℒₒᵣ fun mrem : V =>
      ∀ t bL bR : V,
        t ≤ len tl →
        len (π₁ (restFrom bit tl ⟪0, 0⟫ t)) = mrem →
        π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t)) = stay →
        ∃ t' steps bL' bR' : V,
          t < t' ∧ t' ≤ len tl ∧
          π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t')) = 1 ∧
          steps ≤ (t' - t) * RStep ∧
          ArithmeticExecution.run ep
            (anchorCfg bBase (π₁ (restFrom bit tl ⟪0, 0⟫ t)) bL mid
              (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t)))) bR) steps =
          anchorCfg bExit (π₁ (restFrom bit tl ⟪0, 0⟫ t')) bL' mid
            (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t')))) bR' := by
  change DPred _; fast_pred

private theorem copyUnaryTail_execV [V↓[ℒₒᵣ] ⊧* Peano] (bit : Bool)
    {p : BinaryMachine.Program} (mid : List V) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (copyUnaryTail mid.length) p base exits)
    (hmid : ValidMid mid) {tl stay : V}
    (htl : BinarySymbols tl (len tl))
    (hlbl : label (π₂ (tokFrom tl (state 0 1 0 0) (len tl))) = 1)
    (hstay : stay = 0 ∨ stay = 6)
    {t : V} (ht : t ≤ len tl)
    (hrph : π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t)) = stay) (bL bR : V) :
    ∃ t' steps bL' bR' : V,
      t < t' ∧ t' ≤ len tl ∧
      π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t')) = 1 ∧
      steps ≤ (t' - t) * (8 * midSteps mid + 10 * len tl + 60) ∧
      runP p (anchorCfg base (π₁ (restFrom bit tl ⟪0, 0⟫ t)) bL mid
          (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t)))) bR) steps =
      anchorCfg (exits 0) (π₁ (restFrom bit tl ⟪0, 0⟫ t')) bL' mid
        (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t')))) bR' := by
  let RStep := 8 * midSteps mid + 10 * len tl + 60
  obtain ⟨hpop, hg0, hc1, hc2⟩ := Installed.seq3_split
    (h.loop (by simp)) (by simp) (by simp) (by simp)
  have hstay_ne1 : stay ≠ 1 := by rcases hstay with rfl | rfl <;> norm_num
  suffices ∀ mrem : V, ∀ t bL bR : V,
      t ≤ len tl →
      len (π₁ (restFrom bit tl ⟪0, 0⟫ t)) = mrem →
      π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t)) = stay →
      ∃ t' steps bL' bR' : V,
        t < t' ∧ t' ≤ len tl ∧
        π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t')) = 1 ∧
        steps ≤ (t' - t) * RStep ∧
        runP p (anchorCfg base (π₁ (restFrom bit tl ⟪0, 0⟫ t)) bL mid
            (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t)))) bR) steps =
        anchorCfg (exits 0) (π₁ (restFrom bit tl ⟪0, 0⟫ t')) bL' mid
          (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t')))) bR' from
    this (len (π₁ (restFrom bit tl ⟪0, 0⟫ t))) t bL bR ht rfl hrph
  intro mrem
  induction mrem using peano_induction
  · exact copyUnaryTail_ind_definable bit base (exits 0) _ tl stay RStep mid
  case zero =>
    intro t₀ bL₀ bR₀ ht₀ hlen₀ hrph₀
    obtain ⟨_, rem', _, _, _, hlen1, _, _, _, _⟩ :=
      rest_nonfinal_step bit htl hlbl ht₀ (hrph₀ ▸ hstay_ne1)
    rw [hlen₀] at hlen1
    exact absurd hlen1 (by simp)
  case succ m' ih =>
    intro t₀ bL₀ bR₀ ht₀ hlen₀ hrph₀
    obtain ⟨sym, rem', hsym, hrem_ad, hbrem', hlen1, ht1, hbout, hlout, hstep⟩ :=
      rest_nonfinal_step bit htl hlbl ht₀ (hrph₀ ▸ hstay_ne1)
    have hm'_eq : len rem' = m' := add_right_cancel (hlen1.trans hlen₀)
    have hbrem'_m : BinarySymbols rem' m' := hm'_eq ▸ hbrem'
    set out := π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t₀))
    have hm'_le : m' ≤ len tl := by
      obtain ⟨_, _, hlrem, _, _⟩ := restFrom_phase_inv bit htl t₀ ht₀
      have h1 : m' + 1 + t₀ = len tl := by
        have hrr : len (π₁ (tokFrom tl (state 0 1 0 0) t₀)) = m' + 1 := by
          obtain ⟨hrem, _, _, _, _⟩ := restFrom_phase_inv bit htl t₀ ht₀
          rw [← hrem, hlen₀]
        rwa [hrr] at hlrem
      calc m' ≤ m' + 1 := le_self_add
        _ ≤ m' + 1 + t₀ := le_self_add
        _ = len tl := h1
    have hstep_bound : (2 * m' + 7) + (2 * midSteps mid + 2 * len out + 5) ≤ RStep := by
      have h_m : 2 * m' + 2 * len out ≤ 10 * len tl := by
        calc 2 * m' + 2 * len out ≤ 2 * len tl + 2 * len tl :=
              add_le_add (mlL hm'_le)
                (mlL (le_trans hlout ht₀))
          _ = 4 * len tl := by oring
          _ ≤ 4 * len tl + 6 * len tl := le_self_add
          _ = 10 * len tl := by oring
      calc (2 * m' + 7) + (2 * midSteps mid + 2 * len out + 5)
          = 2 * midSteps mid + (2 * m' + 2 * len out) + 12 := by oring
        _ ≤ (2 * midSteps mid + 6 * midSteps mid) + 10 * len tl + 60 :=
            add_le_add (add_le_add le_self_add h_m) (by norm_num)
        _ = RStep := by dsimp only [RStep]; oring
    have s_pop := popLeftBit_cons_execV hpop hsym hbrem'_m bL₀ (chainRight mid (vecRev out) bR₀)
    rcases hsym with rfl | rfl
    · have hif : (if (1 : V) = 2 then (2 : Fin 3) else 1) = 1 := by norm_num
      rw [hif, exits3_one] at s_pop
      obtain ⟨bR₁, s_em⟩ := emitRight_anchor_execV false mid hc1.retarget hmid
        (binarySymbols_vecRev hbout) rem' (bL₀ - 1 + 1 + 1) bR₀
      simp only [exits2_zero, Bool.false_eq_true, ↓reduceIte, ← vecRev_adjoin] at s_em
      have hnext : restNext bit 1 ⟪stay, out⟫ = ⟪1, 1 ∷ out⟫ := by
        rcases hstay with rfl | rfl <;> simp [show (1 : V) ≠ 2 by norm_num]
      rw [hrph₀, hnext] at hstep
      refine ⟨t₀ + 1, (2 * m' + 7) + (2 * midSteps mid + 2 * len out + 5),
        bL₀ - 1 + 1 + 1, bR₁, lt_add_one t₀, ht1, by simp [hstep], ?_, ?_⟩
      · simpa [add_tsub_cancel_left] using hstep_bound
      · rw [hrem_ad, hstep]; simp only [pi₁_pair, pi₂_pair]
        exact run_comp (by simpa [anchorCfg] using s_pop) s_em
    · have hif : (if (2 : V) = 2 then (2 : Fin 3) else 1) = 2 := by simp
      rw [hif, exits3_two] at s_pop
      obtain ⟨bR₁, s_em⟩ := emitRight_anchor_execV true mid hc2.retarget hmid
        (binarySymbols_vecRev hbout) rem' (bL₀ - 1 + 1 + 1) bR₀
      simp only [exits2_one, ↓reduceIte, ← vecRev_adjoin] at s_em
      have hnext : restNext bit 2 ⟪stay, out⟫ = ⟪stay, 2 ∷ out⟫ := by
        rcases hstay with rfl | rfl <;> simp
      rw [hrph₀, hnext] at hstep
      obtain ⟨t', steps', bL', bR', hlt', ht'_le, hrph', hsteps', hrun'⟩ :=
        ih (t₀ + 1) (bL₀ - 1 + 1 + 1) bR₁ ht1 (by simp [hstep, hm'_eq]) (by simp [hstep])
      have hs_first : runP p (anchorCfg base (π₁ (restFrom bit tl ⟪0, 0⟫ t₀)) bL₀ mid (vecRev out) bR₀)
          ((2 * m' + 7) + (2 * midSteps mid + 2 * len out + 5)) =
          anchorCfg base (π₁ (restFrom bit tl ⟪0, 0⟫ (t₀ + 1))) (bL₀ - 1 + 1 + 1) mid
            (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ (t₀ + 1))))) bR₁ := by
        rw [hrem_ad, hstep]; simp only [pi₁_pair, pi₂_pair]
        exact run_comp (by simpa [anchorCfg] using s_pop) s_em
      refine ⟨t', ((2 * m' + 7) + (2 * midSteps mid + 2 * len out + 5)) + steps',
        bL', bR', lt_trans (lt_add_one t₀) hlt', ht'_le, hrph', ?_, run_comp hs_first hrun'⟩
      obtain ⟨d_rem, hd_rem⟩ := le_iff_exists_add.mp hlt'.le
      have hsub1 : t' - (t₀ + 1) = d_rem := by rw [hd_rem, add_tsub_cancel_left]
      have hsub0 : t' - t₀ = 1 + d_rem := by
        rw [hd_rem, show t₀ + 1 + d_rem = t₀ + (1 + d_rem) by oring, add_tsub_cancel_left]
      rw [hsub1] at hsteps'
      rw [hsub0]
      calc ((2 * m' + 7) + (2 * midSteps mid + 2 * len out + 5)) + steps'
          ≤ RStep + d_rem * RStep := add_le_add hstep_bound hsteps'
        _ = (1 + d_rem) * RStep := by oring

private theorem restrictBody_ind_definable (bit : Bool) (bBody bExit : Nat)
    (ep tl RStep : V) (mid : List V) :
    Language.DefinablePred ℒₒᵣ fun mrem : V =>
      ∀ t bL bR : V,
        t ≤ len tl →
        len (π₁ (restFrom bit tl ⟪0, 0⟫ t)) = mrem →
        π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t)) = 1 →
        ∃ steps bL' bR' : V,
          steps ≤ mrem * RStep + 6 ∧
          ArithmeticExecution.run ep
            (anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ t)) bL mid
              (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t)))) bR) steps =
          anchorCfg bExit 0 bL' mid
            (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ (len tl))))) bR' := by
  change DPred _; fast_pred

private theorem rest_rph1_step (bit : Bool) {tl t : V}
    (htl : BinarySymbols tl (len tl))
    (hlbl : label (π₂ (tokFrom tl (state 0 1 0 0) (len tl))) = 1)
    (ht : t ≤ len tl)
    (hrph : π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t)) = 1)
    {m' : V} (hlen : len (π₁ (restFrom bit tl ⟪0, 0⟫ t)) = m' + 1) :
    ∃ sym rem' : V,
      (sym = 1 ∨ sym = 2) ∧
      π₁ (restFrom bit tl ⟪0, 0⟫ t) = sym ∷ rem' ∧
      BinarySymbols rem' m' ∧
      m' ≤ len tl ∧
      t + 1 ≤ len tl ∧
      BinarySymbols (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t)))
        (len (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t)))) ∧
      len (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))) ≤ t ∧
      restFrom bit tl ⟪0, 0⟫ (t + 1) =
        ⟪rem', restNext bit sym ⟪1, π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))⟫⟫ := by
  obtain ⟨hrem, hbrem, hlrem, hbout, hrel⟩ := restFrom_phase_inv bit htl t ht
  have hne6 := tok_not_six_of_final_one ht htl hlbl
  have hlout : len (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))) ≤ t := by
    rcases hrel with herr | ⟨hr0, _, _, _, _⟩ | ⟨_, _, _, _, _, hlo⟩ |
      ⟨hr2, _, _, _, _, _⟩ | ⟨hr3, _, _, _, _, _⟩ | ⟨hr4, _, _, _, _, _⟩ |
      ⟨hr5, _, _, _, _, _, _⟩ | ⟨hr6, _, _, _, _, _, _⟩
    · exact absurd herr hne6
    · rw [hrph] at hr0; norm_num at hr0
    · exact hlo
    · rw [hrph] at hr2; norm_num at hr2
    · rw [hrph] at hr3; norm_num at hr3
    · rw [hrph] at hr4; norm_num at hr4
    · rw [hrph] at hr5; norm_num at hr5
    · rw [hrph] at hr6; norm_num at hr6
  have hbrem_m : BinarySymbols (π₁ (restFrom bit tl ⟪0, 0⟫ t)) (m' + 1) := by
    rwa [← hrem, hlen] at hbrem
  obtain ⟨b0, hb0, rem', hrem_ad, hbrem'⟩ := (binarySymbols_succ _ m').mp hbrem_m
  have hsym : b0 + 1 = 1 ∨ b0 + 1 = 2 := by
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb0) with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr one_add_one_eq_two
  have hl_eq : m' + 1 + t = len tl := by rwa [← hrem, hlen] at hlrem
  have hm'_le : m' ≤ len tl := by
    calc m' ≤ m' + 1 := le_self_add
      _ ≤ m' + 1 + t := le_self_add
      _ = len tl := hl_eq
  have ht1 : t + 1 ≤ len tl := by
    calc t + 1 ≤ m' + (t + 1) := le_add_self
      _ = m' + 1 + t := by oring
      _ = len tl := hl_eq
  have hstep : restFrom bit tl ⟪0, 0⟫ (t + 1) =
      ⟪rem', restNext bit (b0 + 1) ⟪1, π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))⟫⟫ := by
    rw [restFrom_succ, restStepV]
    have hrst_eta : π₂ (restFrom bit tl ⟪0, 0⟫ t) =
        ⟪1, π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))⟫ := by
      calc π₂ (restFrom bit tl ⟪0, 0⟫ t)
          = ⟪π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t)), π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))⟫ := by simp
        _ = ⟪1, π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t))⟫ := by rw [hrph]
    rw [hrst_eta, hrem_ad]
    simp
  exact ⟨b0 + 1, rem', hsym, hrem_ad, hbrem', hm'_le, ht1, hbout, hlout, hstep⟩

private theorem scc_add_mul_step [V↓[ℒₒᵣ] ⊧* Peano] {t₁ t₂ a C P : V}
    (h1 : t₁ ≤ P) (h2 : t₂ ≤ a * P + C) : t₁ + t₂ ≤ (a + 1) * P + C := by
  calc t₁ + t₂ ≤ P + (a * P + C) := add_le_add h1 h2
    _ = (a + 1) * P + C := by oring

private theorem scc_add_one_mul [V↓[ℒₒᵣ] ⊧* Peano] {t₁ t₂ d P : V}
    (h1 : t₁ ≤ P) (h2 : t₂ ≤ d * P) : t₁ + t₂ ≤ (1 + d) * P := by
  calc t₁ + t₂ ≤ P + d * P := add_le_add h1 h2
    _ = (1 + d) * P := by rw [add_mul, one_mul]

private theorem scc_sub_add_one [V↓[ℒₒᵣ] ⊧* Peano] {m r d : V}
    (h : m = r + d) : m + 1 - r = 1 + d := by
  rw [h, add_assoc, add_comm d 1, add_tsub_cancel_left]

private theorem scc_add_two_sub [V↓[ℒₒᵣ] ⊧* Peano] (t : V) : t + 1 + 1 - t = 2 := by
  rw [add_assoc, one_add_one_eq_two, add_tsub_cancel_left]

private theorem scc_add_four_sub [V↓[ℒₒᵣ] ⊧* Peano] (t : V) : t + 1 + 1 + 1 + 1 - t = 4 := by
  rw [show t + 1 + 1 + 1 + 1 = t + 4 by oring, add_tsub_cancel_left]

private theorem restrictTransducer_execV [V↓[ℒₒᵣ] ⊧* Peano] (bit : Bool)
    {p : BinaryMachine.Program} (mid : List V) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (restrictTransducer mid.length bit) p base exits)
    (hmid : ValidMid mid) {x m : V}
    (hvalid : evalFormulaHFS x 0 ≠ 0) (har : arityHFS x = m + 1) (bL bR : V) :
    ∃ steps bL' bR' : V,
      steps ≤ (WordNormalization.length x + 2) *
        (8 * midSteps mid + 10 * WordNormalization.length x + 60) ∧
      runP p (anchorCfg base (input x) bL mid 0 bR) steps =
      anchorCfg (exits 0) 0 bL' mid (restrictVecV bit (input x)) bR' := by
  have hlbl_x := label_tokOut_of_eval_ne_zero hvalid
  have hpos := valid_length_pos hvalid
  have hfst2 : fstIdx (input x) = 2 :=
    (valid_arity_iff_fstIdx hvalid).2.mp (by rw [har]; exact le_add_self)
  have hw := input_binarySymbols x
  rcases nil_or_adjoin (input x) with hnil | ⟨sym0, tl, hw_eq⟩
  · exfalso
    have hl0 : WordNormalization.length x = 0 := by simpa [hnil] using hw.1.symm
    rw [hl0] at hpos; norm_num at hpos
  obtain rfl : sym0 = 2 := by simpa [hw_eq] using hfst2
  have htl : BinarySymbols tl (len tl) := by
    refine ⟨rfl, fun i hi => ?_⟩
    have hi1 := hw.2 (i + 1) (by
      rw [← hw.1, hw_eq, len_adjoin]; exact add_lt_add_of_lt_of_le hi (le_refl 1))
    rwa [hw_eq, nth_adjoin_succ] at hi1
  have hlx : WordNormalization.length x = len tl + 1 := by simpa [hw_eq] using hw.1.symm
  have hlbl : label (π₂ (tokFrom tl (state 0 1 0 0) (len tl))) = 1 := by
    have hst0 : tokNextState (2 : V) (state 0 0 0 0) = state 0 1 0 0 := by simp [tokNextState]
    rwa [tokOut, tokIter_eq_tokFrom, hw_eq, hlx, tokFrom_succ_front, hst0] at hlbl_x
  let RStep := 8 * midSteps mid + 10 * len tl + 60
  obtain ⟨hdrop, hr_rest⟩ := Installed.seq_split h (by simp)
  obtain ⟨hcut0, hbody⟩ := Installed.seq_split hr_rest (by simp)
  let bCut := base + (seq3 popLeftBit (gotoExit (0 : Fin 1)) (gotoExit 0) (gotoExit 0)).len
  let bBody := bCut + (copyUnaryTail mid.length).len
  obtain ⟨hpop0, _, _, hg_drop⟩ := Installed.seq3_split hdrop (by simp) (by simp) (by simp)
  have s_drop1 := popLeftBit_cons_execV hpop0 (Or.inr rfl) htl bL (chainRight mid 0 bR)
  simp only [↓reduceIte, exits3_two] at s_drop1
  have s_drop2 := gotoExit_execV 0 hg_drop (revApp tl (blanksV (bL - 1 + 1 + 1))) 0
    (chainRight mid 0 bR) (by norm_num)
  rw [exits1_app] at s_drop2
  have s_drop : runP p (anchorCfg base (2 ∷ tl) bL mid 0 bR) ((2 * len tl + 7) + 1) =
      anchorCfg bCut (π₁ (restFrom bit tl ⟪0, 0⟫ 0)) (bL - 1 + 1 + 1) mid
        (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ 0)))) bR := by
    simpa [bCut, anchorCfg] using run_comp s_drop1 s_drop2
  obtain ⟨t₁, steps₁, bL₁, bR₁, _, ht₁_le, hrph₁, hsteps₁, s_cut0⟩ :=
    copyUnaryTail_execV bit mid hcut0 hmid htl hlbl (Or.inl rfl) z0
      (by simp) (bL - 1 + 1 + 1) bR
  rw [exits1_app] at s_cut0
  -- Main body loop at `bBody` via `peano_strong_induction` on `mrem`:
  obtain ⟨hpop1, hg_done, hbr_false, hbr_true⟩ := Installed.seq3_split
    (hbody.loop (by simp)) (by simp) (by simp) (by simp)
  have hbody_inv : ∀ mrem : V, ∀ t₀ bL₀ bR₀ : V,
      t₀ ≤ len tl →
      len (π₁ (restFrom bit tl ⟪0, 0⟫ t₀)) = mrem →
      π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t₀)) = 1 →
      ∃ steps bL' bR' : V,
        steps ≤ mrem * RStep + 6 ∧
        runP p (anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ t₀)) bL₀ mid
            (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t₀)))) bR₀) steps =
        anchorCfg (exits 0) 0 bL' mid
          (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ (len tl))))) bR' := by
    intro mrem
    induction mrem using peano_strong_induction
    · exact restrictBody_ind_definable bit bBody (exits 0) _ tl RStep mid
    case ind mrem ih =>
      intro t₀ bL₀ bR₀ ht₀ hlen₀ hrph₀
      rcases zero_or_succ mrem with rfl | ⟨m₁, rfl⟩
      · obtain ⟨hrem, hbrem, hlrem, _, _⟩ := restFrom_phase_inv bit htl t₀ ht₀
        have hb0 : BinarySymbols (π₁ (restFrom bit tl ⟪0, 0⟫ t₀)) 0 := by
          rwa [← hrem, hlen₀] at hbrem
        have hrem_nil : π₁ (restFrom bit tl ⟪0, 0⟫ t₀) = 0 := (binarySymbols_zero _).mp hb0
        have ht_end : t₀ = len tl := by simpa [← hrem, hlen₀] using hlrem
        have s1 := popLeftBit_nil_execV hpop1 bL₀
          (chainRight mid (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t₀)))) bR₀)
        rw [exits3_zero] at s1
        have s2 := gotoExit_execV 0 hg_done (blanksV (bL₀ - 1 + 1)) 0
          (chainRight mid (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t₀)))) bR₀) (by norm_num)
        rw [exits2_zero] at s2
        refine ⟨5 + 1, bL₀ - 1 + 1, bR₀, by simp; norm_num, ?_⟩
        rw [hrem_nil, ← ht_end]
        simpa [bBody, bCut, anchorCfg] using run_comp s1 s2
      · -- Helper bound for single `popLeftBit` + `emitRight`:
        have hbound_pe : ∀ (k m_out : V), k ≤ len tl → m_out ≤ len tl →
            (2 * k + 7) + (2 * midSteps mid + 2 * m_out + 5) ≤ RStep := by
          intro k m_out hk hm_out
          have h1 : 2 * k + 2 * m_out ≤ 10 * len tl := by
            calc 2 * k + 2 * m_out ≤ 2 * len tl + 2 * len tl :=
                  add_le_add (mlL hk) (mlL hm_out)
              _ = 4 * len tl := by oring
              _ ≤ 4 * len tl + 6 * len tl := le_self_add
              _ = 10 * len tl := by oring
          calc (2 * k + 7) + (2 * midSteps mid + 2 * m_out + 5)
              = 2 * midSteps mid + (2 * k + 2 * m_out) + 12 := by oring
            _ ≤ (2 * midSteps mid + 6 * midSteps mid) + 10 * len tl + 60 :=
                add_le_add (add_le_add le_self_add h1) (by norm_num)
            _ = RStep := by dsimp only [RStep]; oring
        have hbound_em : ∀ (m_out : V), m_out ≤ len tl + 3 →
            2 * midSteps mid + 2 * m_out + 5 ≤ RStep := by
          intro m_out hm_out
          have h1 : 2 * m_out + 5 ≤ 10 * len tl + 60 := by
            calc 2 * m_out + 5 ≤ 2 * (len tl + 3) + 5 :=
                  add_le_r (mlL hm_out)
              _ = 2 * len tl + 11 := by oring
              _ ≤ (2 * len tl + 8 * len tl) + 60 :=
                  add_le_add le_self_add (by norm_num)
              _ = 10 * len tl + 60 := by oring
          calc 2 * midSteps mid + 2 * m_out + 5
              = 2 * midSteps mid + (2 * m_out + 5) := by oring
            _ ≤ (2 * midSteps mid + 6 * midSteps mid) + (10 * len tl + 60) :=
                add_le_add le_self_add h1
            _ = RStep := by dsimp only [RStep]; oring
        obtain ⟨sym₁, rem₁, hsym₁, hrem₁_ad, hbrem₁, hm₁_le, ht1, hbout₀, hlout₀, hstep₁⟩ :=
          rest_rph1_step bit htl hlbl ht₀ hrph₀ hlen₀
        set out₀ := π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t₀))
        have hlout₀_tl : len out₀ ≤ len tl := le_trans hlout₀ ht₀
        have s_pop1 := popLeftBit_cons_execV hpop1 hsym₁ hbrem₁ bL₀
          (chainRight mid (vecRev out₀) bR₀)
        -- Compose any round `t₀ → t'` (`t₀ < t' ≤ len tl`, `rph(t') = 1`, `s_rnd ≤ (t' - t₀) * RStep`) with `ih`:
        have finish_round : ∀ {t' s_rnd bL_r bR_r : V},
            t₀ < t' → t' ≤ len tl →
            π₁ (π₂ (restFrom bit tl ⟪0, 0⟫ t')) = 1 →
            runP p (anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ t₀)) bL₀ mid (vecRev out₀) bR₀) s_rnd =
              anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ t')) bL_r mid
                (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t')))) bR_r →
            s_rnd ≤ (t' - t₀) * RStep →
            ∃ steps bL' bR' : V,
              steps ≤ (m₁ + 1) * RStep + 6 ∧
              runP p (anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ t₀)) bL₀ mid (vecRev out₀) bR₀) steps =
              anchorCfg (exits 0) 0 bL' mid
                (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ (len tl))))) bR' := by
          intro t' s_rnd bL_r bR_r hlt' ht'_le hrph' hrun_rnd hs_rnd
          obtain ⟨hrem₀, _, hlrem₀, _, _⟩ := restFrom_phase_inv bit htl t₀ ht₀
          obtain ⟨hrem', _, hlrem', _, _⟩ := restFrom_phase_inv bit htl t' ht'_le
          set mrem' := len (π₁ (restFrom bit tl ⟪0, 0⟫ t'))
          have hsum₀ : (m₁ + 1) + t₀ = len tl := by rwa [← hrem₀, hlen₀] at hlrem₀
          have hsum' : mrem' + t' = len tl := by rwa [← hrem'] at hlrem'
          obtain ⟨d_t, hd_t⟩ := le_iff_exists_add.mp (Arithmetic.succ_le_iff_lt.mpr hlt')
          have hsub_t : t' - t₀ = 1 + d_t := by
            rw [hd_t, show t₀ + 1 + d_t = t₀ + (1 + d_t) by oring, add_tsub_cancel_left]
          have hm_eq : m₁ + 1 = mrem' + (1 + d_t) := by
            have : (m₁ + 1) + t₀ = (mrem' + (1 + d_t)) + t₀ := by
              calc (m₁ + 1) + t₀ = len tl := hsum₀
                _ = mrem' + t' := hsum'.symm
                _ = mrem' + (t₀ + 1 + d_t) := by rw [hd_t]
                _ = (mrem' + (1 + d_t)) + t₀ := by oring
            exact add_right_cancel this
          have hm_lt : mrem' < m₁ + 1 := by
            rw [hm_eq]
            calc mrem' < mrem' + 1 := lt_add_one _
              _ ≤ mrem' + 1 + d_t := le_self_add
              _ = mrem' + (1 + d_t) := by oring
          obtain ⟨s_tail, bL', bR', hs_tail, hrun_tail⟩ :=
            ih mrem' hm_lt t' bL_r bR_r ht'_le rfl hrph'
          refine ⟨s_rnd + s_tail, bL', bR', ?_, run_comp hrun_rnd hrun_tail⟩
          rw [hsub_t] at hs_rnd
          calc s_rnd + s_tail
              ≤ (1 + d_t) * RStep + (mrem' * RStep + 6) := add_le_add hs_rnd hs_tail
            _ = (mrem' + (1 + d_t)) * RStep + 6 := by oring
            _ = (m₁ + 1) * RStep + 6 := by rw [← hm_eq]
        rcases hsym₁ with rfl | rfl
        · -- `sym₁ = 1`: `[1, sym₂]`
          rw [hif1_V, exits3_one] at s_pop1
          obtain ⟨hem_f1, hseq_f2⟩ := Installed.seq_split hbr_false (by simp)
          obtain ⟨hpop_f2, _, hem_ff, hem_ft⟩ :=
            Installed.seq3_split hseq_f2 (by simp) (by simp) (by simp)
          obtain ⟨bR_a, s_em1⟩ := emitRight_anchor_execV false mid hem_f1 hmid
            (binarySymbols_vecRev hbout₀) rem₁ (bL₀ - 1 + 1 + 1) bR₀
          simp only [exits1_app, Bool.false_eq_true, ↓reduceIte, ← vecRev_adjoin] at s_em1
          simp only [restNext_1, show (1 : V) ≠ 2 by norm_num, ↓reduceIte] at hstep₁
          obtain ⟨sym₂, rem₂, hsym₂, hrem₂_ad, hbrem₂, hlen₂, ht2, hbout₁, hlout₁, hstep₂⟩ :=
            rest_nonfinal_step bit htl hlbl ht1 (by simp [hstep₁])
          simp only [hstep₁, pi₁_pair, pi₂_pair] at hrem₂_ad hlen₂ hbout₁ hlout₁ hstep₂
          have hm₂_le : len rem₂ ≤ len tl := le_trans (le_trans le_self_add (le_of_eq hlen₂))
            (by simpa [hbrem₁.1] using hm₁_le)
          have s_pop2 := popLeftBit_cons_execV hpop_f2 hsym₂ hbrem₂ (bL₀ - 1 + 1 + 1)
            (chainRight mid (vecRev (1 ∷ out₀)) bR_a)
          rcases hsym₂ with rfl | rfl
          · rw [hif1_V, exits3_one] at s_pop2
            obtain ⟨bR_b, s_em2⟩ := emitRight_anchor_execV false mid hem_ff.retarget hmid
              (binarySymbols_vecRev hbout₁) rem₂ (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) bR_a
            simp only [exits2_one, Bool.false_eq_true, ↓reduceIte, ← vecRev_adjoin] at s_em2
            simp only [restNext_2, show (1 : V) ≠ 2 by norm_num, ↓reduceIte] at hstep₂
            have hrun_ff : runP p (anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ t₀)) bL₀ mid (vecRev out₀) bR₀)
                (((2 * m₁ + 7) + (2 * midSteps mid + 2 * len out₀ + 5)) +
                  ((2 * len rem₂ + 7) + (2 * midSteps mid + 2 * len (1 ∷ out₀) + 5))) =
                anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ (t₀ + 1 + 1)))
                  (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) mid
                  (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ (t₀ + 1 + 1))))) bR_b := by
              rw [hrem₁_ad, hrem₂_ad, hstep₂]; simp only [pi₁_pair, pi₂_pair]
              exact run_comp2 (by simpa [bBody, bCut, anchorCfg, hrem₂_ad] using s_pop1) (by simpa [anchorCfg, hrem₂_ad] using s_em1) (run_comp (by simpa [anchorCfg] using s_pop2) s_em2)
            refine finish_round
              (lt_trans (lt_add_one t₀) (lt_add_one (t₀ + 1))) ht2 (by simp [hstep₂]) hrun_ff ?_
            have hsub2 : t₀ + 1 + 1 - t₀ = 2 := by
              rw [show t₀ + 1 + 1 = t₀ + 2 by oring, add_tsub_cancel_left]
            rw [hsub2]
            calc ((2 * m₁ + 7) + (2 * midSteps mid + 2 * len out₀ + 5)) +
                  ((2 * len rem₂ + 7) + (2 * midSteps mid + 2 * len (1 ∷ out₀) + 5))
                ≤ RStep + RStep := add_le_add (hbound_pe m₁ (len out₀) hm₁_le hlout₀_tl)
                    (hbound_pe (len rem₂) (len (1 ∷ out₀)) hm₂_le (le_trans hlout₁ ht1))
              _ = 2 * RStep := by oring
          · rw [hif2_V, exits3_two] at s_pop2
            obtain ⟨bR_b, s_em2⟩ := emitRight_anchor_execV true mid hem_ft.retarget hmid
              (binarySymbols_vecRev hbout₁) rem₂ (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) bR_a
            simp only [exits2_one, ↓reduceIte, ← vecRev_adjoin] at s_em2
            simp only [restNext_2, ↓reduceIte] at hstep₂
            have hrun_ft : runP p (anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ t₀)) bL₀ mid (vecRev out₀) bR₀)
                (((2 * m₁ + 7) + (2 * midSteps mid + 2 * len out₀ + 5)) +
                  ((2 * len rem₂ + 7) + (2 * midSteps mid + 2 * len (1 ∷ out₀) + 5))) =
                anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ (t₀ + 1 + 1)))
                  (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) mid
                  (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ (t₀ + 1 + 1))))) bR_b := by
              rw [hrem₁_ad, hrem₂_ad, hstep₂]; simp only [pi₁_pair, pi₂_pair]
              exact run_comp2 (by simpa [bBody, bCut, anchorCfg, hrem₂_ad] using s_pop1) (by simpa [anchorCfg, hrem₂_ad] using s_em1) (run_comp (by simpa [anchorCfg] using s_pop2) s_em2)
            refine finish_round
              (lt_trans (lt_add_one t₀) (lt_add_one (t₀ + 1))) ht2 (by simp [hstep₂]) hrun_ft ?_
            have hsub2 : t₀ + 1 + 1 - t₀ = 2 := by
              rw [show t₀ + 1 + 1 = t₀ + 2 by oring, add_tsub_cancel_left]
            rw [hsub2]
            calc ((2 * m₁ + 7) + (2 * midSteps mid + 2 * len out₀ + 5)) +
                  ((2 * len rem₂ + 7) + (2 * midSteps mid + 2 * len (1 ∷ out₀) + 5))
                ≤ RStep + RStep := add_le_add (hbound_pe m₁ (len out₀) hm₁_le hlout₀_tl)
                    (hbound_pe (len rem₂) (len (1 ∷ out₀)) hm₂_le (le_trans hlout₁ ht1))
              _ = 2 * RStep := by oring
        · -- `sym₁ = 2`: inspect `sym₂`
          rw [hif2_V, exits3_two] at s_pop1
          obtain ⟨hpop_t2, _, hconj, hvar_3⟩ :=
            Installed.seq3_split hbr_true (by simp) (by simp) (by simp)
          simp only [restNext_1, ↓reduceIte] at hstep₁
          obtain ⟨sym₂, rem₂, hsym₂, hrem₂_ad, hbrem₂, hlen₂, ht2, _, _, hstep₂⟩ :=
            rest_nonfinal_step bit htl hlbl ht1 (by simp [hstep₁])
          simp only [hstep₁, pi₁_pair, pi₂_pair] at hrem₂_ad hlen₂ hstep₂
          have hm₂_le : len rem₂ ≤ len tl := le_trans (le_trans le_self_add (le_of_eq hlen₂))
            (by simpa [hbrem₁.1] using hm₁_le)
          have s_pop2 := popLeftBit_cons_execV hpop_t2 hsym₂ hbrem₂ (bL₀ - 1 + 1 + 1)
            (chainRight mid (vecRev out₀) bR₀)
          rcases hsym₂ with rfl | rfl
          · -- `[2, 1]` (`.conj`):
            rw [hif1_V, exits3_one] at s_pop2
            obtain ⟨hem_c1, hem_c2⟩ := Installed.seq_split hconj (by simp)
            obtain ⟨bR_a, s_em1⟩ := emitRight_anchor_execV true mid hem_c1 hmid
              (binarySymbols_vecRev hbout₀) rem₂ (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) bR₀
            simp only [exits1_app, ↓reduceIte, ← vecRev_adjoin] at s_em1
            have hb_2out : BinarySymbols (2 ∷ out₀) (len out₀ + 1) :=
              (binarySymbols_succ _ _).mpr ⟨1, by norm_num, out₀, by simp [one_add_one_eq_two], hbout₀⟩
            obtain ⟨bR_b, s_em2⟩ := emitRight_anchor_execV false mid hem_c2.retarget hmid
              (binarySymbols_vecRev hb_2out) rem₂ (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) bR_a
            simp only [exits2_one, Bool.false_eq_true, ↓reduceIte, ← vecRev_adjoin] at s_em2
            simp only [restNext_3, show (1 : V) ≠ 2 by norm_num, ↓reduceIte] at hstep₂
            have hrun_conj : runP p (anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ t₀)) bL₀ mid (vecRev out₀) bR₀)
                (((2 * m₁ + 7) + (2 * len rem₂ + 7) +
                  (2 * midSteps mid + 2 * len out₀ + 5)) +
                  (2 * midSteps mid + 2 * (len out₀ + 1) + 5)) =
                anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ (t₀ + 1 + 1)))
                  (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) mid
                  (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ (t₀ + 1 + 1))))) bR_b := by
              rw [hrem₁_ad, hrem₂_ad, hstep₂]; simp only [pi₁_pair, pi₂_pair]
              exact run_comp2 (run_comp
                (by simpa [bBody, bCut, anchorCfg, hrem₂_ad] using s_pop1)
                (by simpa [anchorCfg] using s_pop2)) s_em1 s_em2
            refine finish_round
              (lt_trans (lt_add_one t₀) (lt_add_one (t₀ + 1))) ht2 (by simp [hstep₂]) hrun_conj ?_
            have hsub2 : t₀ + 1 + 1 - t₀ = 2 := by
              rw [show t₀ + 1 + 1 = t₀ + 2 by oring, add_tsub_cancel_left]
            rw [hsub2]
            have hp12 : ((2 * m₁ + 7) + (2 * len rem₂ + 7)) +
                (2 * midSteps mid + 2 * len out₀ + 5) ≤ RStep := by
              have hm_sum : 2 * m₁ + 2 * len rem₂ + 2 * len out₀ ≤ 10 * len tl := by
                calc 2 * m₁ + 2 * len rem₂ + 2 * len out₀
                    ≤ 2 * len tl + 2 * len tl + 2 * len tl :=
                      add_le_add (add_le_add (mlL hm₁_le)
                        (mlL hm₂_le))
                        (mlL hlout₀_tl)
                  _ = 6 * len tl := by oring
                  _ ≤ 6 * len tl + 4 * len tl := le_self_add
                  _ = 10 * len tl := by oring
              calc ((2 * m₁ + 7) + (2 * len rem₂ + 7)) + (2 * midSteps mid + 2 * len out₀ + 5)
                  = 2 * midSteps mid + (2 * m₁ + 2 * len rem₂ + 2 * len out₀) + 19 := by oring
                _ ≤ (2 * midSteps mid + 6 * midSteps mid) + 10 * len tl + 60 :=
                    add_le_add (add_le_add le_self_add hm_sum) (by norm_num)
                _ = RStep := by dsimp only [RStep]; oring
            have hp3 := hbound_em (len out₀ + 1) (add_le_add hlout₀_tl (by norm_num))
            calc ((2 * m₁ + 7) + (2 * len rem₂ + 7) +
                  (2 * midSteps mid + 2 * len out₀ + 5)) +
                  (2 * midSteps mid + 2 * (len out₀ + 1) + 5)
                ≤ RStep + RStep := add_le_add hp12 hp3
              _ = 2 * RStep := by oring
          · -- `[2, 2, ...]`: pop 3rd bit (must be `2`!) and 4th bit
            rw [hif2_V, exits3_two] at s_pop2
            obtain ⟨hpop_t3, _, _, hvar_4⟩ :=
              Installed.seq3_split hvar_3 (by simp) (by simp) (by simp)
            simp only [restNext_3, ↓reduceIte] at hstep₂
            obtain ⟨sym₃, rem₃, hsym₃, hrem₃_ad, hbrem₃, hlen₃, ht3, _, _, hstep₃⟩ :=
              rest_nonfinal_step bit htl hlbl ht2 (by simp [hstep₂])
            simp only [hstep₂, pi₁_pair, pi₂_pair] at hrem₃_ad hlen₃ hstep₃
            -- Prove `sym₃ = 2` (since `sym₃ = 1` at `rph = 4` sets `label = 6`):
            obtain rfl : sym₃ = 2 := by
              rcases hsym₃ with rfl | rfl
              · exfalso
                obtain ⟨hrem_t2, _, _, _, hrel_t2⟩ := restFrom_phase_inv bit htl (t₀ + 1 + 1) ht2
                have hne6_t2 := tok_not_six_of_final_one ht2 htl hlbl
                set st₂ := π₂ (tokFrom tl (state 0 1 0 0) (t₀ + 1 + 1))
                have hls4 : label st₂ = 4 := by
                  rcases hrel_t2 with herr | ⟨hr0, _, _, _, _⟩ | ⟨hr1, _, _, _, _, _⟩ |
                    ⟨hr2, _, _, _, _, _⟩ | ⟨hr3, _, _, _, _, _⟩ | ⟨_, hls, _, _, _, _⟩ |
                    ⟨hr5, _, _, _, _, _, _⟩ | ⟨hr6, _, _, _, _, _, _⟩
                  · exact absurd herr hne6_t2
                  · simp [hstep₂] at hr0
                  · simp [hstep₂] at hr1
                  · simp [hstep₂] at hr2
                  · simp [hstep₂] at hr3
                  · exact hls
                  · simp [hstep₂] at hr5
                  · simp [hstep₂] at hr6
                have hrem_tok2 : π₁ (tokFrom tl (state 0 1 0 0) (t₀ + 1 + 1)) = 1 ∷ rem₃ := by
                  rw [← hrem_t2, hstep₂]; simp [hrem₃_ad]
                have hst3_6 : label (π₂ (tokFrom tl (state 0 1 0 0) (t₀ + 1 + 1 + 1))) = 6 := by
                  rw [tokFrom_succ, tokStepV, hrem_tok2]
                  simp only [adjoin_ne_zero, ↓reduceIte, fstIdx_adjoin, pi₂_pair]
                  change label (tokNextState 1 st₂) = 6
                  have hst2_eta : st₂ = state 4 (leftTape st₂) (head st₂) (rightTape st₂) := by
                    conv_lhs => rw [← state_eta st₂, hls4]
                  rw [hst2_eta, tokNextState_st4]
                  simp [show (1 : V) ≠ 2 by norm_num]
                exact tok_not_six_of_final_one ht3 htl hlbl hst3_6
              · rfl
            have hm₃_le : len rem₃ ≤ len tl := le_trans (le_trans le_self_add (le_of_eq hlen₃)) hm₂_le
            have s_pop3 := popLeftBit_cons_execV hpop_t3 (Or.inr rfl) hbrem₃
              (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) (chainRight mid (vecRev out₀) bR₀)
            simp only [↓reduceIte, exits3_two] at s_pop3
            obtain ⟨hpop_t4, _, hvar0, hvarS⟩ :=
              Installed.seq3_split hvar_4 (by simp) (by simp) (by simp)
            simp only [restNext_4, ↓reduceIte] at hstep₃
            obtain ⟨sym₄, rem₄, hsym₄, hrem₄_ad, hbrem₄, hlen₄, ht4, _, _, hstep₄⟩ :=
              rest_nonfinal_step bit htl hlbl ht3 (by simp [hstep₃])
            simp only [hstep₃, pi₁_pair, pi₂_pair] at hrem₄_ad hlen₄ hstep₄
            have hm₄_le : len rem₄ ≤ len tl := le_trans (le_trans le_self_add (le_of_eq hlen₄)) hm₃_le
            set bL₃ := bL₀ - 1 + 1 + 1 - 1 + 1 + 1 - 1 + 1 + 1
            have s_pop4 := popLeftBit_cons_execV hpop_t4 hsym₄ hbrem₄ bL₃
              (chainRight mid (vecRev out₀) bR₀)
            have hpop4_bound : (2 * m₁ + 7) + (2 * len rem₂ + 7) +
                (2 * len rem₃ + 7) + (2 * len rem₄ + 7) ≤ RStep := by
              have hsum4 : 2 * m₁ + 2 * len rem₂ + 2 * len rem₃ + 2 * len rem₄ ≤ 10 * len tl := by
                calc 2 * m₁ + 2 * len rem₂ + 2 * len rem₃ + 2 * len rem₄
                    ≤ 2 * len tl + 2 * len tl + 2 * len tl + 2 * len tl :=
                      add_le_add (add_le_add (add_le_add (mlL hm₁_le)
                        (mlL hm₂_le))
                        (mlL hm₃_le))
                        (mlL hm₄_le)
                  _ = 8 * len tl := by oring
                  _ ≤ 8 * len tl + 2 * len tl := le_self_add
                  _ = 10 * len tl := by oring
              calc (2 * m₁ + 7) + (2 * len rem₂ + 7) + (2 * len rem₃ + 7) + (2 * len rem₄ + 7)
                  = (2 * m₁ + 2 * len rem₂ + 2 * len rem₃ + 2 * len rem₄) + 28 := by oring
                _ ≤ 10 * len tl + 60 := add_le_add hsum4 (by norm_num)
                _ ≤ 8 * midSteps mid + (10 * len tl + 60) := le_add_self
                _ = RStep := by dsimp only [RStep]; oring
            rcases hsym₄ with rfl | rfl
            · -- `.var 0` (`sym₄ = 1`):
              have hif4 : (if (1 : V) = 2 then (2 : Fin 3) else 1) = 1 := by norm_num
              rw [hif4, exits3_one] at s_pop4
              obtain ⟨t_v0, bR_v0, ht_v0, s_v0⟩ :=
                emitVar0_execV bit mid hvar0.retarget hmid hbout₀ rem₄ (bL₃ - 1 + 1 + 1) bR₀
              rw [exits2_one] at s_v0
              simp only [restNext_5, show (1 : V) ≠ 2 by norm_num, ↓reduceIte] at hstep₄
              have hv0_bound : t_v0 ≤ RStep := by
                have h8 : 8 * len out₀ ≤ 10 * len tl := by
                  calc 8 * len out₀ ≤ 8 * len tl := mlL hlout₀_tl
                    _ ≤ 8 * len tl + 2 * len tl := le_self_add
                    _ = 10 * len tl := by oring
                calc t_v0 ≤ 8 * midSteps mid + 8 * len out₀ + 44 := ht_v0
                  _ ≤ 8 * midSteps mid + 10 * len tl + 60 :=
                      add_le_add (add_le_l h8) (by norm_num)
                  _ = RStep := rfl
              have hrun_v0 : runP p (anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ t₀)) bL₀ mid (vecRev out₀) bR₀)
                  (((2 * m₁ + 7) + (2 * len rem₂ + 7) +
                    (2 * len rem₃ + 7) + (2 * len rem₄ + 7)) + t_v0) =
                  anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ (t₀ + 1 + 1 + 1 + 1)))
                    (bL₃ - 1 + 1 + 1) mid
                    (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ (t₀ + 1 + 1 + 1 + 1))))) bR_v0 := by
                rw [hrem₁_ad, hrem₂_ad, hrem₃_ad, hrem₄_ad, hstep₄]
                simp only [pi₁_pair, pi₂_pair]
                exact run_comp2 (run_comp (run_comp
                  (by simpa [bBody, bCut, anchorCfg, hrem₂_ad, hrem₃_ad, hrem₄_ad] using s_pop1)
                  (by simpa [anchorCfg, hrem₃_ad, hrem₄_ad] using s_pop2))
                  (by simpa [anchorCfg, hrem₄_ad] using s_pop3)) (by simpa [anchorCfg] using s_pop4) s_v0
              refine finish_round
                (lt_trans (lt_add_one t₀) (lt_trans (lt_add_one _)
                  (lt_trans (lt_add_one _) (lt_add_one _))))
                ht4 (by simp [hstep₄]) hrun_v0 ?_
              rw [scc_add_four_sub]
              calc ((2 * m₁ + 7) + (2 * len rem₂ + 7) +
                    (2 * len rem₃ + 7) + (2 * len rem₄ + 7)) + t_v0
                  ≤ RStep + RStep := add_le_add hpop4_bound hv0_bound
                _ ≤ RStep + RStep + (RStep + RStep) := le_self_add
                _ = 4 * RStep := by oring
            · -- `.var (j + 1)` (`sym₄ = 2`):
              have hif4 : (if (2 : V) = 2 then (2 : Fin 3) else 1) = 2 := by simp
              rw [hif4, exits3_two] at s_pop4
              obtain ⟨he_v1, hr_v1⟩ := Installed.seq_split hvarS (by simp)
              obtain ⟨he_v2, hr_v2⟩ := Installed.seq_split hr_v1 (by simp)
              obtain ⟨he_v3, hcut6⟩ := Installed.seq_split hr_v2 (by simp)
              have hb_o1 := binarySymbols_adjoin_two hbout₀
              have hb_o2 := binarySymbols_adjoin_two hb_o1
              rw [len_adjoin] at hb_o1
              rw [len_adjoin, len_adjoin] at hb_o2
              obtain ⟨bR_1, sv1⟩ := emitRight_anchor_execV true mid he_v1 hmid
                (binarySymbols_vecRev hbout₀) rem₄ (bL₃ - 1 + 1 + 1) bR₀
              simp only [exits1_app, ↓reduceIte, ← vecRev_adjoin] at sv1
              obtain ⟨bR_2, sv2⟩ := emitRight_anchor_execV true mid he_v2 hmid
                (binarySymbols_vecRev hb_o1) rem₄ (bL₃ - 1 + 1 + 1) bR_1
              simp only [exits1_app, ↓reduceIte, ← vecRev_adjoin] at sv2
              obtain ⟨bR_3, sv3⟩ := emitRight_anchor_execV true mid he_v3 hmid
                (binarySymbols_vecRev hb_o2) rem₄ (bL₃ - 1 + 1 + 1) bR_2
              simp only [exits1_app, ↓reduceIte, ← vecRev_adjoin] at sv3
              simp only [restNext_5, ↓reduceIte] at hstep₄
              obtain ⟨t', s_cut6, bL_c, bR_c, hlt_c, ht'_le, hrph', hs_cut6, hrun_cut6⟩ :=
                copyUnaryTail_execV bit mid hcut6.retarget hmid htl hlbl (Or.inr rfl)
                  ht4 (by simp [hstep₄]) (bL₃ - 1 + 1 + 1) bR_3
              rw [exits2_one] at hrun_cut6
              have hrun_vS : runP p (anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ t₀)) bL₀ mid (vecRev out₀) bR₀)
                  ((((2 * m₁ + 7) + (2 * len rem₂ + 7) +
                      (2 * len rem₃ + 7) + (2 * len rem₄ + 7)) +
                    (2 * midSteps mid + 2 * len out₀ + 5) +
                    (2 * midSteps mid + 2 * (len out₀ + 1) + 5) +
                    (2 * midSteps mid + 2 * (len out₀ + 1 + 1) + 5)) + s_cut6) =
                  anchorCfg bBody (π₁ (restFrom bit tl ⟪0, 0⟫ t')) bL_c mid
                    (vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ t')))) bR_c := by
                rw [hrem₁_ad, hrem₂_ad, hrem₃_ad, hrem₄_ad]
                rw [hstep₄] at hrun_cut6
                simp only [pi₁_pair, pi₂_pair] at hrun_cut6
                exact run_comp2 (run_comp (run_comp
                  (run_comp2 (run_comp
                    (by simpa [bBody, bCut, anchorCfg, hrem₂_ad, hrem₃_ad, hrem₄_ad] using s_pop1)
                    (by simpa [anchorCfg, hrem₃_ad, hrem₄_ad] using s_pop2)) (by simpa [anchorCfg, hrem₄_ad] using s_pop3) (by simpa [anchorCfg] using s_pop4)) sv1) sv2) sv3 hrun_cut6
              have hlt_all : t₀ < t' :=
                lt_trans (lt_add_one t₀) (lt_trans (lt_add_one _)
                  (lt_trans (lt_add_one _) (lt_trans (lt_add_one _) hlt_c)))
              refine finish_round hlt_all ht'_le hrph' hrun_vS ?_
              obtain ⟨d_c, hd_c⟩ := le_iff_exists_add.mp hlt_c.le
              have hsub_c : t' - (t₀ + 1 + 1 + 1 + 1) = d_c := by
                rw [hd_c, add_tsub_cancel_left]
              have hsub_all : t' - t₀ = 4 + d_c := by
                rw [hd_c, show t₀ + 1 + 1 + 1 + 1 + d_c = t₀ + (4 + d_c) by oring,
                  add_tsub_cancel_left]
              rw [hsub_c] at hs_cut6
              rw [hsub_all]
              have he1 := hbound_em (len out₀) (le_add_r hlout₀_tl)
              have he2 := hbound_em (len out₀ + 1) (add_le_add hlout₀_tl (by norm_num))
              have he3 := hbound_em (len out₀ + 1 + 1)
                (by rw [add_assoc]; exact add_le_add hlout₀_tl (by norm_num))
              calc ((((2 * m₁ + 7) + (2 * len rem₂ + 7) +
                      (2 * len rem₃ + 7) + (2 * len rem₄ + 7)) +
                    (2 * midSteps mid + 2 * len out₀ + 5) +
                    (2 * midSteps mid + 2 * (len out₀ + 1) + 5) +
                    (2 * midSteps mid + 2 * (len out₀ + 1 + 1) + 5))) + s_cut6
                  ≤ (RStep + RStep + RStep + RStep) + d_c * RStep :=
                    add_le_add (add_le_add (add_le_add (add_le_add hpop4_bound he1) he2) he3) hs_cut6
                _ = (4 + d_c) * RStep := by oring
  obtain ⟨steps_body, bL_f, bR_f, hs_body, s_body⟩ :=
    hbody_inv (len (π₁ (restFrom bit tl ⟪0, 0⟫ t₁))) t₁ bL₁ bR₁ ht₁_le rfl hrph₁
  have hw'_eq : vecRev (π₂ (π₂ (restFrom bit tl ⟪0, 0⟫ (len tl)))) = restrictVecV bit (2 ∷ tl) := by
    simp [restrictVecV]
  rw [hw'_eq] at s_body
  refine ⟨((2 * len tl + 7) + 1) + steps₁ + steps_body, bL_f, bR_f, ?_, ?_⟩
  · obtain ⟨_, _, hlrem₁, _, _⟩ := restFrom_phase_inv bit htl t₁ ht₁_le
    obtain ⟨hrem₁, _, _, _, _⟩ := restFrom_phase_inv bit htl t₁ ht₁_le
    have hsum₁ : len (π₁ (restFrom bit tl ⟪0, 0⟫ t₁)) + t₁ = len tl := by rwa [← hrem₁] at hlrem₁
    have hsub₁ : t₁ - 0 = t₁ := by simp
    rw [hsub₁] at hsteps₁
    let RStepX := 8 * midSteps mid + 10 * WordNormalization.length x + 60
    have hR_le : RStep ≤ RStepX := by
      dsimp only [RStep, RStepX]
      rw [hlx]
      exact add_le_r (add_le_add (le_refl _)
        (mlL le_self_add))
    have hdrop_le : (2 * len tl + 7) + 1 ≤ RStepX := by
      dsimp only [RStepX]; rw [hlx]
      have h2 : 2 * len tl + 8 ≤ 10 * (len tl + 1) + 60 := by
        calc 2 * len tl + 8 ≤ (2 * len tl + 8 * len tl) + 70 :=
              add_le_add le_self_add (by norm_num)
          _ = 10 * (len tl + 1) + 60 := by oring
      calc (2 * len tl + 7) + 1 = 2 * len tl + 8 := by oring
        _ ≤ 10 * (len tl + 1) + 60 := h2
        _ ≤ 8 * midSteps mid + (10 * (len tl + 1) + 60) := le_add_self
        _ = 8 * midSteps mid + 10 * (len tl + 1) + 60 := by oring
    have h12 : steps₁ + steps_body ≤ len tl * RStepX + 6 := by
      calc steps₁ + steps_body
          ≤ t₁ * RStep + (len (π₁ (restFrom bit tl ⟪0, 0⟫ t₁)) * RStep + 6) :=
            add_le_add hsteps₁ hs_body
        _ = (len (π₁ (restFrom bit tl ⟪0, 0⟫ t₁)) + t₁) * RStep + 6 := by oring
        _ = len tl * RStep + 6 := by rw [hsum₁]
        _ ≤ len tl * RStepX + 6 := add_le_r (mlL hR_le)
    have h6_le : (6 : V) ≤ 2 * RStepX := by
      dsimp only [RStepX]
      calc (6 : V) ≤ 120 := by norm_num
        _ ≤ (16 * midSteps mid + 20 * WordNormalization.length x) + 120 := le_add_self
        _ = 2 * (8 * midSteps mid + 10 * WordNormalization.length x + 60) := by oring
    calc ((2 * len tl + 7) + 1) + steps₁ + steps_body
        = ((2 * len tl + 7) + 1) + (steps₁ + steps_body) := by oring
      _ ≤ RStepX + (len tl * RStepX + 6) := add_le_add hdrop_le h12
      _ ≤ RStepX + (len tl * RStepX + 2 * RStepX) :=
          add_le_l (add_le_l h6_le)
      _ = (WordNormalization.length x + 2) * RStepX := by rw [hlx]; oring
  · rw [hw_eq]
    exact run_comp2 s_drop s_cut0 s_body

/-! ### `0`-Assignment Formula Evaluator (`evalZeroAssign`) in `Peano` -/

@[simp] private theorem crossRight_succ_len_pos (d : Nat) : 0 < (crossRight (d + 1)).len :=
  crossRight_len_pos (Nat.succ_pos d)
@[simp] private theorem crossLeft_succ_len_pos (d : Nat) : 0 < (crossLeft (d + 1)).len :=
  crossLeft_len_pos (Nat.succ_pos d)
private theorem cleanAtU_len_pos : 0 < cleanAtU.len := by simp [cleanAtU]
private theorem abortTokWithU_len_pos : 0 < abortTokWithU.len := by simp [abortTokWithU]
private theorem phase0Parse_len_pos : 0 < phase0Parse.len := by simp [phase0Parse]
private theorem emitTok2_len_pos (b1 b0 : Bool) : 0 < (emitTok2 b1 b0).len := by simp [emitTok2]
private theorem phase5Var_len_pos : 0 < phase5Var.len := by simp [phase5Var]
private theorem phase1Body_len_pos : 0 < phase1Body.len := by simp [phase1Body]
private theorem abortRpnAtRev_len_pos : 0 < abortRpnAtRev.len := by simp [abortRpnAtRev]
private theorem abortRpnAtLeft_len_pos : 0 < abortRpnAtLeft.len := by simp [abortRpnAtLeft]
private theorem rpnEvalFromRev_len_pos : 0 < rpnEvalFromRev.len := by simp [rpnEvalFromRev]

attribute [local simp] cleanAtU_len_pos abortTokWithU_len_pos phase0Parse_len_pos
  emitTok2_len_pos phase5Var_len_pos phase1Body_len_pos abortRpnAtRev_len_pos
  abortRpnAtLeft_len_pos rpnEvalFromRev_len_pos

private theorem concat_repeatCons (a n : V) :
    concat (repeatCons a n 0) a = repeatCons a (n + 1) 0 := by
  induction n using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero =>
    rw [repeatCons_zero, ← vecApp_singleton, vecApp_nil, show (0 : V) + 1 = 0 + 1 from rfl,
      repeatCons_succ, repeatCons_zero]
  case succ m ih =>
    rw [← vecApp_singleton, repeatCons_succ, vecApp_adjoin, vecApp_singleton, ih, ← repeatCons_succ]

private theorem vecRev_concat_eq (v a : V) : vecRev (concat v a) = a ∷ vecRev v := by
  conv_lhs => rw [← vecRev_vecRev v, ← vecRev_adjoin, vecRev_vecRev]

private theorem chainRight_two_zero {w₀ w₁ : V} (hw₁ : w₁ ≠ 0) (bR : V) :
    chainRight [w₀, w₁] 0 bR = chainRight [w₀] w₁ bR := by
  simp [chainRight, rightEnd, hw₁]

private theorem anchorCfg_two_zero (q : Nat) (u bL w₀ : V) {w₁ : V} (hw₁ : w₁ ≠ 0) (bR : V) :
    anchorCfg q u bL [w₀, w₁] 0 bR = anchorCfg q u bL [w₀] w₁ bR := by
  simp [anchorCfg, chainRight_two_zero hw₁]

private theorem validMid_singleton {w₀ lw₀ : V} (hw₀ : BinarySymbols w₀ lw₀) (h0 : 1 ≤ lw₀) :
    ValidMid [w₀] := by
  intro w hw; simp only [List.mem_singleton] at hw; subst hw
  rw [hw₀.1]; exact ⟨hw₀, h0⟩

private theorem validMid_pair {w₀ lw₀ w₁ lw₁ : V}
    (hw₀ : BinarySymbols w₀ lw₀) (h0 : 1 ≤ lw₀)
    (hw₁ : BinarySymbols w₁ lw₁) (h1 : 1 ≤ lw₁) :
    ValidMid [w₀, w₁] := by
  intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · rw [hw₀.1]; exact ⟨hw₀, h0⟩
  · rw [hw₁.1]; exact ⟨hw₁, h1⟩

private theorem unaryCounter_ne_zero (m r : V) : unaryCounter m r ≠ 0 := by
  intro h0
  have hb := unaryCounter_binarySymbols m r
  have hl : (0 : V) = m + r + 1 := by simpa [h0] using hb.1
  exact absurd hl.symm (ne_of_gt (lt_of_lt_of_le Arithmetic.zero_lt_one le_add_self))

private noncomputable def tokB0 (tok : V) : V :=
  by classical exact if tok = 1 then 2 else 1

private noncomputable def tokB1 (tok : V) : V :=
  by classical exact if tok = 2 then 2 else 1

private local instance tokB0_definable : Language.DefinableFunction₁ ℒₒᵣ (tokB0 : V → V) := by
  change Language.Definable ℒₒᵣ fun w : Fin 2 → V => w 0 = tokB0 (w 1)
  refine Language.Definable.of_iff
    (Q := fun w : Fin 2 → V => (w 1 = 1 ∧ w 0 = 2) ∨ (w 1 ≠ 1 ∧ w 0 = 1)) ?_ ?_
  · definability
  · intro w; classical dsimp only [tokB0]; by_cases h : w 1 = 1 <;> simp [h]

private local instance tokB1_definable : Language.DefinableFunction₁ ℒₒᵣ (tokB1 : V → V) := by
  change Language.Definable ℒₒᵣ fun w : Fin 2 → V => w 0 = tokB1 (w 1)
  refine Language.Definable.of_iff
    (Q := fun w : Fin 2 → V => (w 1 = 2 ∧ w 0 = 2) ∨ (w 1 ≠ 2 ∧ w 0 = 1)) ?_ ?_
  · definability
  · intro w; classical dsimp only [tokB1]; by_cases h : w 1 = 2 <;> simp [h]

private theorem tokB0_cases (tok : V) : tokB0 tok = 1 ∨ tokB0 tok = 2 := by
  classical dsimp only [tokB0]; by_cases h : tok = 1 <;> simp [h]

private theorem tokB1_cases (tok : V) : tokB1 tok = 1 ∨ tokB1 tok = 2 := by
  classical dsimp only [tokB1]; by_cases h : tok = 2 <;> simp [h]

private def RevEnc (rev rev2 : V) : Prop :=
  BinarySymbols rev2 (2 * len rev) ∧
    ∀ i < len rev,
      (vecRev rev2).[2 * i] = tokB0 (rev.[i]) ∧
      (vecRev rev2).[2 * i + 1] = tokB1 (rev.[i])

private def StkEnc (stk stk_tape : V) : Prop :=
  len stk_tape = len stk ∧ ∀ i < len stk, stk.[i] < 2 ∧ stk_tape.[i] = stk.[i] + 1

private theorem RevEnc_zero : RevEnc (0 : V) 0 := by
  simp [RevEnc, BinarySymbols]

private theorem RevEnc_cons {rev rev2 : V} (h : RevEnc rev rev2) (tok : V) :
    RevEnc (tok ∷ rev) (concat (concat rev2 (tokB1 tok)) (tokB0 tok)) := by
  have hb1 := binarySymbols_concat h.1 (tokB1_cases tok)
  have hb2 := binarySymbols_concat hb1 (tokB0_cases tok)
  dsimp only [RevEnc]
  rw [len_adjoin, show 2 * (len rev + 1) = 2 * len rev + 1 + 1 by oring]
  refine ⟨hb2, fun i hi => ?_⟩
  rw [vecRev_concat_eq, vecRev_concat_eq]
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · rw [mul_zero, zero_add, nth_adjoin_zero, nth_adjoin_zero,
      show (1 : V) = 0 + 1 from (zero_add 1).symm, nth_adjoin_succ, nth_adjoin_zero]
    exact ⟨rfl, rfl⟩
  · have hj : j < len rev := by simpa using hi
    rw [nth_adjoin_succ, show 2 * (j + 1) = 2 * j + 1 + 1 by oring,
      nth_adjoin_succ, nth_adjoin_succ, nth_adjoin_succ, nth_adjoin_succ]
    exact h.2 j hj

private theorem RevEnc_uncons {tok ts rev2 : V} (h : RevEnc (tok ∷ ts) rev2) :
    ∃ rev2' : V,
      rev2 = concat (concat rev2' (tokB1 tok)) (tokB0 tok) ∧ RevEnc ts rev2' := by
  have hb0 : BinarySymbols rev2 (2 * len ts + 1 + 1) := by
    simpa [len_adjoin, show 2 * (len ts + 1) = 2 * len ts + 1 + 1 by oring] using h.1
  obtain ⟨v₁, a₀, _, rfl, hv₁⟩ := binarySymbols_snoc_cases hb0
  obtain ⟨rev2', a₁, _, rfl, hrev2'⟩ := binarySymbols_snoc_cases hv₁
  have h0 := h.2 0 (by simp)
  rw [mul_zero, zero_add, vecRev_concat_eq, vecRev_concat_eq, nth_adjoin_zero, nth_adjoin_zero,
    show (1 : V) = 0 + 1 from (zero_add 1).symm, nth_adjoin_succ, nth_adjoin_zero] at h0
  obtain ⟨rfl, rfl⟩ := h0
  refine ⟨rev2', rfl, hrev2', fun i hi => ?_⟩
  have hi1 := h.2 (i + 1) (by rw [len_adjoin]; exact add_lt_add_of_lt_of_le hi (le_refl 1))
  simpa [vecRev_concat_eq, show 2 * (i + 1) = 2 * i + 1 + 1 by oring] using hi1

private theorem StkEnc_zero : StkEnc (0 : V) 0 := by simp [StkEnc]

private theorem StkEnc_binarySymbols {stk stk_tape : V} (h : StkEnc stk stk_tape) :
    BinarySymbols stk_tape (len stk) := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨hb, heq⟩ := h.2 i hi
  rw [heq]
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb) with h0 | h1
  · exact Or.inl (by simp [h0])
  · exact Or.inr (by rw [h1]; exact one_add_one_eq_two)

private theorem StkEnc_cons {b stk stk_tape : V} (hb : b < 2) (h : StkEnc stk stk_tape) :
    StkEnc (b ∷ stk) ((b + 1) ∷ stk_tape) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · exact ⟨by simpa using hb, by simp⟩
  · exact by simpa using h.2 j (by simpa using hi)

private theorem StkEnc_nil_inv {stk_tape : V} (h : StkEnc 0 stk_tape) : stk_tape = 0 :=
  len_zero_iff_eq_nil.mp (by simpa using h.1)

private theorem StkEnc_cons_inv {b stk stk_tape : V} (h : StkEnc (b ∷ stk) stk_tape) :
    b < 2 ∧ ∃ tl : V, stk_tape = (b + 1) ∷ tl ∧ StkEnc stk tl := by
  have hb0 := h.2 0 (by simp)
  simp only [nth_adjoin_zero] at hb0
  rcases nil_or_adjoin stk_tape with rfl | ⟨c, tl, rfl⟩
  · exfalso; have := h.1; simp at this
  simp only [nth_adjoin_zero] at hb0
  have hlen : len tl = len stk := by
    have h1 := h.1; simp only [len_adjoin] at h1; exact add_right_cancel h1
  refine ⟨hb0.1, tl, by rw [hb0.2], hlen, fun i hi => ?_⟩
  simpa using h.2 (i + 1) (by rw [len_adjoin]; exact add_lt_add_of_lt_of_le hi (le_refl 1))

private theorem mul_sq_mono {a b : V} (h : a ≤ b) : a * a ≤ b * b :=
  mul_le_V h h

private theorem scc_mul_succ_right [V↓[ℒₒᵣ] ⊧* Peano] (a P R : V) :
    a * R ≤ a * (P + 1) * R := by
  calc a * R = a * 1 * R := by oring
    _ ≤ a * (P + 1) * R := Arithmetic.mul_le_mul_right (mlL le_add_self)

private theorem scc_mul_sq_succ [V↓[ℒₒᵣ] ⊧* Peano] (a P R : V) :
    a * R * R ≤ a * (P + 1) * (R * R) := by
  calc a * R * R = a * 1 * (R * R) := by oring
    _ ≤ a * (P + 1) * (R * R) :=
        Arithmetic.mul_le_mul_right (mlL le_add_self)

private theorem scc_sim_mid7 [V↓[ℒₒᵣ] ⊧* Peano] {s m k R : V}
    (hs : s ≤ R) (hm : m ≤ R) (h8 : 8 ≤ R) (hk : k ≤ 6) :
    (s + 4) + (3 * m + k) + (s + 4) ≤ 7 * R := by
  calc (s + 4) + (3 * m + k) + (s + 4) = 2 * s + 3 * m + (k + 8) := by oring
    _ ≤ 2 * R + 3 * R + 2 * 8 :=
        add_le_add (add_le_add (mlL hs) (mlL hm))
          ((add_le_r hk).trans (by norm_num))
    _ ≤ 2 * R + 3 * R + 2 * R := add_le_l (mlL h8)
    _ = 7 * R := by oring

private theorem scc_sim_act_62 [V↓[ℒₒᵣ] ⊧* Peano] {t_act m3 lt rt q' P R : V}
    (ht : t_act ≤ 6 * m3 + 8 * lt + 8 * rt + (3 * q' + 3) * (4 * lt + 6 * q' + 16) + 32)
    (hm3 : m3 ≤ R) (hlt : lt ≤ R) (hrt : rt ≤ R) (hq_lt : q' + 1 ≤ P) (hP : P ≤ R) (h8 : 8 ≤ R) :
    t_act ≤ 62 * (P + 1) * R := by
  have hq' : q' ≤ R := le_trans le_self_add (le_trans hq_lt hP)
  have h3q : 3 * q' + 3 ≤ 3 * (P + 1) := by
    calc 3 * q' + 3 = 3 * (q' + 1) := by oring
      _ ≤ 3 * P := mlL hq_lt
      _ ≤ 3 * P + 3 := le_self_add
      _ = 3 * (P + 1) := by oring
  have h4l : 4 * lt + 6 * q' + 16 ≤ 12 * R := by
    calc 4 * lt + 6 * q' + 16 ≤ 4 * R + 6 * R + 2 * 8 :=
          add_le_add (add_le_add (mlL hlt) (mlL hq')) (by norm_num)
      _ ≤ 4 * R + 6 * R + 2 * R := add_le_l (mlL h8)
      _ = 12 * R := by oring
  have h26 : 6 * m3 + 8 * lt + 8 * rt + 32 ≤ 26 * R := by
    calc 6 * m3 + 8 * lt + 8 * rt + 32 ≤ 6 * R + 8 * R + 8 * R + 4 * 8 :=
          add_le_add (add_le_add (add_le_add (mlL hm3)
            (mlL hlt)) (mlL hrt)) (by norm_num)
      _ ≤ 6 * R + 8 * R + 8 * R + 4 * R := add_le_l (mlL h8)
      _ = 26 * R := by oring
  calc t_act ≤ (6 * m3 + 8 * lt + 8 * rt + 32) + (3 * q' + 3) * (4 * lt + 6 * q' + 16) := by
        calc t_act ≤ 6 * m3 + 8 * lt + 8 * rt + (3 * q' + 3) * (4 * lt + 6 * q' + 16) + 32 := ht
          _ = (6 * m3 + 8 * lt + 8 * rt + 32) + (3 * q' + 3) * (4 * lt + 6 * q' + 16) := by oring
    _ ≤ 26 * (P + 1) * R + (3 * (P + 1)) * (12 * R) :=
        add_le_add (le_trans h26 (scc_mul_succ_right 26 P R))
          (mul_le_V h3q h4l)
    _ = 62 * (P + 1) * R := by oring

private theorem scc_simBounded_parts [V↓[ℒₒᵣ] ⊧* Peano] (H lw_cur lw_x lq P c : V) :
    let R := H + lw_cur + lw_x + lq + P + c + 8
    8 ≤ R ∧ H ≤ R ∧ lq ≤ R ∧ lw_cur + lw_x ≤ R ∧ P ≤ R ∧ lq + H ≤ R ∧
      lw_cur + lw_x + H + 7 ≤ R ∧ H + lw_cur + lw_x + lq + c + 8 ≤ R ∧
      H + lw_cur + lw_x + lq + 8 ≤ R := by
  intro R; dsimp only [R]
  refine ⟨le_add_self,
    le_trans le_self_add (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add (le_add_r le_self_add)))),
    le_trans le_add_self (le_trans le_self_add (le_add_r le_self_add)),
    by calc lw_cur + lw_x ≤ H + lw_cur + lw_x := by rw [add_assoc]; exact le_add_self
      _ ≤ _ := le_trans le_self_add (le_trans le_self_add (le_add_r le_self_add)),
    le_trans le_add_self (le_add_r le_self_add),
    by calc lq + H ≤ (lw_cur + lw_x) + (lq + H) := le_add_self
      _ = H + lw_cur + lw_x + lq := by oring
      _ ≤ _ := le_trans le_self_add (le_add_r le_self_add),
    by calc lw_cur + lw_x + H + 7 ≤ lw_cur + lw_x + H + 8 := add_le_l (by norm_num)
      _ ≤ (lw_cur + lw_x + H + 8) + (lq + P + c) := le_self_add
      _ = _ := by oring,
    by calc H + lw_cur + lw_x + lq + c + 8 ≤ (H + lw_cur + lw_x + lq + c + 8) + P := le_self_add
      _ = _ := by oring,
    by calc H + lw_cur + lw_x + lq + 8 ≤ (H + lw_cur + lw_x + lq + 8) + (P + c) := le_self_add
      _ = _ := by oring⟩

private theorem scc_ev_9216 [V↓[ℒₒᵣ] ⊧* Peano] {t_ev lx₁ lx₂ X : V}
    (ht : t_ev ≤ 256 * (lx₁ + lx₂ + 8) * (lx₁ + lx₂ + 8))
    (h1 : lx₁ ≤ X) (h2 : lx₂ ≤ X) (h2X : 2 ≤ X) : t_ev ≤ 9216 * (X * X) := by
  have h6X : lx₁ + lx₂ + 8 ≤ 6 * X := by
    calc lx₁ + lx₂ + 8 ≤ X + X + 4 * 2 := add_le_add (add_le_add h1 h2) (by norm_num)
      _ ≤ X + X + 4 * X := add_le_l (mlL h2X)
      _ = 6 * X := by oring
  rw [mul_assoc] at ht
  calc t_ev ≤ 256 * ((6 * X) * (6 * X)) := le_trans ht (mlL (mul_sq_mono h6X))
    _ = 9216 * (X * X) := by oring

private theorem scc_cp_16X [V↓[ℒₒᵣ] ⊧* Peano] {t_cp lx X : V}
    (ht : t_cp ≤ (lx + 2) * (2 * lx + 12)) (hlx : lx ≤ X) (h2X : 2 ≤ X) :
    t_cp ≤ 16 * (X * X) := by
  have h1 : lx + 2 ≤ 2 * X := by
    calc lx + 2 ≤ X + X := add_le_add hlx h2X
      _ = 2 * X := by oring
  have h2 : 2 * lx + 12 ≤ 8 * X := by
    calc 2 * lx + 12 = 2 * lx + 6 * 2 := by oring
      _ ≤ 2 * X + 6 * X := add_le_add (mlL hlx) (mlL h2X)
      _ = 8 * X := by oring
  calc t_cp ≤ (2 * X) * (8 * X) := le_trans ht (mul_le_V h1 h2)
    _ = 16 * (X * X) := by oring

private theorem scc_combine_pre_bound [V↓[ℒₒᵣ] ⊧* Peano] {t_cp t_ev lx X E : V}
    (hcp : t_cp ≤ (lx + 2) * (2 * lx + 12))
    (hev : t_ev ≤ 256 * (lx + lx + 8) * (lx + lx + 8))
    (hlx : lx ≤ X) (h1X : 1 ≤ X) (h2X : 2 ≤ X) (hpow3 : power X 3 ≤ power X E) :
    (1 + t_cp + t_ev + 1) + 1 ≤ 65536 * power X E := by
  have hcp_X := scc_cp_16X hcp hlx h2X
  have hev_X := scc_ev_9216 hev hlx hlx h2X
  have h3_XX : (3 : V) ≤ 3 * (X * X) := by
    calc (3 : V) = 3 * (1 * 1) := by oring
      _ ≤ 3 * (X * X) := mlL (mul_le_V h1X h1X)
  have hp3 : X * X ≤ power X 3 := by
    have h3_eq : power X 3 = (X * X) * X := by
      rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num, power_succ, power_succ, power_succ, power_zero, one_mul]
    rw [h3_eq]
    calc X * X = (X * X) * 1 := (mul_one _).symm
      _ ≤ (X * X) * X := mlL h1X
  calc (1 + t_cp + t_ev + 1) + 1 = 3 + t_cp + t_ev := by oring
    _ ≤ 3 * (X * X) + 16 * (X * X) + 9216 * (X * X) := add_le_add (add_le_add h3_XX hcp_X) hev_X
    _ ≤ 65536 * (X * X) := le_add_eq (b := 56301 * (X * X)) (by oring)
    _ ≤ 65536 * power X 3 := mlL hp3
    _ ≤ 65536 * power X E := mlL hpow3

private theorem scc_fuelPre_bound [V↓[ℒₒᵣ] ⊧* Peano] {t₁ t₃ t₄ t₇ S lq : V}
    (ht₁ : t₁ ≤ (lq + 2) * (2 * (S + 4) + 2 * lq + 14))
    (ht₃ : t₃ ≤ (lq + 2) * (2 * lq + 12))
    (ht₄ : t₄ ≤ (lq + 1) * (2 * (S + lq + 6) + 4 * lq + 14))
    (ht₇ : t₇ ≤ (lq + 2 + 2) * (2 * (S + lq + 6) + 2 * (lq + 2) + 14)) :
    t₁ + (lq + 2) + t₃ + t₄ + (2 * (S + lq + 6) + 2 * lq + 5) +
      (2 * (S + lq + 6) + 2 * (lq + 1) + 5) + t₇ + (lq + 2 + 2) ≤
      24 * (S + lq + 6) * (S + lq + 6) :=
  le_trans
    (add_le_r (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      ht₁ (le_refl _)) ht₃) ht₄) (le_refl _)) (le_refl _)) ht₇))
    (le_trans (le_self_add : _ ≤ _ + (24 * S * S + 42 * S * lq + 10 * lq * lq + 270 * S + 158 * lq + 608))
      (le_of_eq (by oring)))

private theorem scc_mulAcc_bound [V↓[ℒₒᵣ] ⊧* Peano] {t_tot H S lq : V}
    (ht : t_tot ≤ (3 * H) * (2 * (S + lq + 6) + 6 * lq + 2 * H + 24) +
      ((H + 2) * (2 * (S + lq + 6 + lq + 4) + 2 * H + 14) + 5)) :
    t_tot ≤ 64 * (H + S + lq + 8) * (H + S + lq + 8) :=
  le_trans ht
    (le_trans (le_self_add : _ ≤ _ + (56 * H * H + 64 * S * S + 64 * lq * lq + 120 * H * S +
      100 * H * lq + 128 * S * lq + 878 * H + 1020 * S + 1016 * lq + 4023)) (le_of_eq (by oring)))

private theorem scc_fuelPost_bound [V↓[ℒₒᵣ] ⊧* Peano] {t₁ t₄ H S lq : V}
    (ht₁ : t₁ ≤ (H + 1) * (2 * (S + 2 * lq + 10) + 2 * H + 14))
    (ht₄ : t₄ ≤ (lq + 2 + 4) * (lq + 2 + 4)) :
    t₁ + (2 * (S + 2 * lq + 10) + 2 * H + 5) + (lq + 2 + 2) + t₄ + (lq + 2) ≤
      16 * (H + S + lq + 8) * (H + S + lq + 8) :=
  le_trans (add_le_r (add_le_add (add_le_r (add_le_r ht₁)) ht₄))
    (le_trans (le_self_add : _ ≤ _ + (14 * H * H + 16 * S * S + 15 * lq * lq + 30 * H * S +
      28 * H * lq + 32 * S * lq + 218 * H + 252 * S + 234 * lq + 923)) (le_of_eq (by oring)))

private theorem scc_initSim_bound [V↓[ℒₒᵣ] ⊧* Peano] {r H S lq : V}
    (hr : r ≤ (2 * lq + 7) + (lq + 3) * (4 * (S + H + 7) + 12 * lq + 36) + 33) :
    r ≤ 20 * (H + S + lq + 8) * (H + S + lq + 8) :=
  le_trans hr
    (le_trans (le_self_add : _ ≤ _ + (20 * H * H + 20 * S * S + 8 * lq * lq + 40 * H * S +
      36 * H * lq + 36 * S * lq + 308 * H + 308 * S + 218 * lq + 1048)) (le_of_eq (by oring)))

private theorem cleanAtU_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed cleanAtU p base exits)
    {w₀ lw₀ u_cnt lu rev2 lrev : V}
    (hw₀ : BinarySymbols w₀ lw₀) (hw₀_pos : 1 ≤ lw₀)
    (hu : BinarySymbols u_cnt lu) (hu_pos : 1 ≤ lu)
    (hrev : BinarySymbols rev2 lrev) (L bR : V) :
    ∃ t bR' : V,
      t ≤ 3 * (lu + lrev + 4) * (lu + lrev + 4) + lw₀ + 16 ∧
      runP p (state (base : V) (revApp w₀ (0 ∷ L)) 0 (chainRight [u_cnt] rev2 bR)) t =
      state (exits 0 : V) L 0 (chainRight [w₀] 0 bR') := by
  obtain ⟨hro, hr1⟩ := Installed.seq_split h (by simp)
  obtain ⟨hcr1, hr2⟩ := Installed.seq_split hr1 (by simp)
  obtain ⟨hwr1, hr3⟩ := Installed.seq_split hr2 (by simp)
  obtain ⟨hcl1, hr4⟩ := Installed.seq_split hr3 (by simp)
  obtain ⟨hwr2, hcl2⟩ := Installed.seq_split hr4 (by simp)
  obtain ⟨t₁, ht₁, s1⟩ := restoreOnes_raw_execV hro hu (revApp w₀ (0 ∷ L))
    (rightEnd rev2 bR) (fstIdx_rightEnd rev2 bR)
  rw [sndIdx_rightEnd, zero_adjoin_vecApp_eq_rightEnd, exits1_app] at s1
  set u_ones := repeatCons 2 lu 0
  have hu_ones : BinarySymbols u_ones lu := binarySymbols_repeatCons (Or.inr rfl) lu
  have hmid_u := validMid_singleton hu_ones hu_pos
  have hmid_w := validMid_singleton hw₀ hw₀_pos
  obtain ⟨bR₂, s2⟩ := crossRight_execV [u_ones] hcr1 hmid_u
    (revApp w₀ (0 ∷ L)) rev2 (if rev2 = 0 then (if rev2 = 0 then bR - 1 else bR) + 1
      else if rev2 = 0 then bR - 1 else bR)
  simp only [entry_of_pos (crossRight_len_pos (by simp : 0 < [u_ones].length)),
    exits1_app, midSteps, hu_ones.1, add_zero] at s2
  obtain ⟨t₃, bR₃, ht₃, s3⟩ := wipeRight_execV hwr1 hrev
    (fieldsLeft [u_ones] (revApp w₀ (0 ∷ L))) bR₂
  rw [exits1_app] at s3
  obtain ⟨bR₄, s4⟩ := crossLeft_execV [u_ones] hcl1 hmid_u (revApp w₀ (0 ∷ L)) 0 bR₃
  simp only [entry_of_pos (crossLeft_len_pos (by simp : 0 < [u_ones].length)),
    exits1_app, vecApp_nil, midSteps, hu_ones.1, add_zero] at s4
  have hcr_u0 : chainRight [u_ones] 0 bR₄ = vecApp u_ones (blanksV bR₄) := by
    simp [chainRight, rightEnd]
  rw [hcr_u0] at s4
  obtain ⟨t₅, bR₅, ht₅, s5⟩ := wipeRight_execV hwr2 hu_ones (revApp w₀ (0 ∷ L)) bR₄
  rw [exits1_app] at s5
  obtain ⟨bR₆, s6⟩ := crossLeft_execV [w₀] hcl2 hmid_w L 0 bR₅
  simp only [entry_of_pos (crossLeft_len_pos (by simp : 0 < [w₀].length)),
    fieldsLeft, vecApp_nil, midSteps, hw₀.1, add_zero] at s6
  refine ⟨t₁ + (lu + 2) + t₃ + (lu + 2) + t₅ + (lw₀ + 2), bR₆, ?_, ?_⟩
  · set M := lu + lrev + 4
    have h3_le : t₃ ≤ M * M :=
      le_trans ht₃ (mul_sq_mono (add_le_r le_add_self))
    have h5_le : t₅ ≤ M * M :=
      le_trans ht₅ (mul_sq_mono (add_le_r le_self_add))
    have hlin : 5 * lu + 7 ≤ M * M + 7 := by
      have h5m : 5 * lu ≤ M * M := by
        dsimp only [M]
        calc 5 * lu ≤ 5 * lu + (lu * lu + 3 * lu + lrev * lrev + 2 * lu * lrev + 8 * lrev + 16) :=
              le_self_add
          _ = (lu + lrev + 4) * (lu + lrev + 4) := by oring
      exact add_le_r h5m
    calc t₁ + (lu + 2) + t₃ + (lu + 2) + t₅ + (lw₀ + 2)
        ≤ (3 * lu + 3) + (lu + 2) + (M * M) + (lu + 2) + (M * M) + (lw₀ + 2) :=
          add_le_r (add_le_add (add_le_add (add_le_add (add_le_r ht₁) h3_le)
            (le_refl _)) h5_le)
      _ = (5 * lu + 7) + 2 * M * M + lw₀ + 2 := by oring
      _ ≤ (M * M + 7) + 2 * M * M + lw₀ + 2 :=
          add_le_r (add_le_r (add_le_r hlin))
      _ ≤ 3 * M * M + lw₀ + 16 := by
          rw [show (M * M + 7) + 2 * M * M + lw₀ + 2 = (3 * M * M + lw₀) + 9 by oring,
              show 3 * M * M + lw₀ + 16 = (3 * M * M + lw₀) + 16 by oring]
          exact add_le_l (by norm_num)
  · exact run_comp2 (run_comp2 (run_comp
      (by simpa [chainRight] using s1) s2) s3 s4) s5 s6

private theorem abortTokWithU_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed abortTokWithU p base exits)
    {u mu w₀ lw₀ u_cnt lu rev2 lrev : V}
    (hu_in : BinarySymbols u mu)
    (hw₀ : BinarySymbols w₀ lw₀) (hw₀_pos : 1 ≤ lw₀)
    (hu : BinarySymbols u_cnt lu) (hu_pos : 1 ≤ lu)
    (hrev : BinarySymbols rev2 lrev) (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ 4 * (mu + lu + lrev + 4) * (mu + lu + lrev + 4) + 2 * lw₀ + 20 ∧
      runP p (anchorCfg base u bL [w₀, u_cnt] rev2 bR) t =
      anchorCfg (exits 0) 0 bL' [w₀] 0 bR' := by
  obtain ⟨hwl, hr1⟩ := Installed.seq_split h (by simp)
  obtain ⟨hcr1, hcu⟩ := Installed.seq_split hr1 (by simp)
  obtain ⟨t₁, bL₁, ht₁, s1⟩ := wipeLeft_execV hwl hu_in bL (chainRight [w₀, u_cnt] rev2 bR)
  rw [exits1_app] at s1
  have s2 := crossOneRight_step (hcr1.seq_left (Or.inl (by decide))) hw₀ (blanksV bL₁)
    (0 ∷ chainRight [u_cnt] rev2 bR) (by simp)
  have hs2' : runP p (state ((base + wipeLeft.len : Nat) : V) (blanksV bL₁) 0 (chainRight [w₀, u_cnt] rev2 bR))
      (lw₀ + 2) =
      state ((base + wipeLeft.len + (crossRight 1).len : Nat) : V)
        (revApp w₀ (0 ∷ blanksV bL₁)) 0 (chainRight [u_cnt] rev2 bR) := by
    simpa [crossRight, repSeq, exits1_app, chainRight] using s2
  obtain ⟨t₃, bR', ht₃, s3⟩ := cleanAtU_execV hcu hw₀ hw₀_pos hu hu_pos hrev (blanksV bL₁) bR
  refine ⟨t₁ + (lw₀ + 2) + t₃, bL₁, bR', ?_, ?_⟩
  · set M := mu + lu + lrev + 4
    have h1_le : t₁ ≤ M * M :=
      le_trans ht₁ (mul_sq_mono (add_le_r (le_add_r le_self_add)))
    have h3_le : lu + lrev + 4 ≤ M := by
      rw [show M = mu + (lu + lrev + 4) by oring]; exact le_add_self
    have h3_sq : 3 * (lu + lrev + 4) * (lu + lrev + 4) ≤ 3 * M * M := by
      rw [mul_assoc, mul_assoc]
      exact mlL (mul_sq_mono h3_le)
    calc t₁ + (lw₀ + 2) + t₃
        ≤ M * M + (lw₀ + 2) + (3 * (lu + lrev + 4) * (lu + lrev + 4) + lw₀ + 16) :=
          add_le_add (add_le_r h1_le) ht₃
      _ ≤ M * M + (lw₀ + 2) + (3 * M * M + lw₀ + 16) :=
          add_le_add (le_refl _) (add_le_r (add_le_r h3_sq))
      _ ≤ 4 * M * M + 2 * lw₀ + 20 := by
          rw [show M * M + (lw₀ + 2) + (3 * M * M + lw₀ + 16) = (4 * M * M + 2 * lw₀) + 18 by oring,
              show 4 * M * M + 2 * lw₀ + 20 = (4 * M * M + 2 * lw₀) + 20 by oring]
          exact add_le_l (by norm_num)
  · simpa [anchorCfg] using run_comp2 (by simpa [anchorCfg] using s1) hs2' s3

private theorem abortRpnAtRev_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed abortRpnAtRev p base exits)
    {stk mstk w₀ lw₀ u_cnt lu rev2 lrev : V}
    (hstk : BinarySymbols stk mstk)
    (hw₀ : BinarySymbols w₀ lw₀) (hw₀_pos : 1 ≤ lw₀)
    (hu : BinarySymbols u_cnt lu) (hu_pos : 1 ≤ lu)
    (hrev : BinarySymbols rev2 lrev) (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ 4 * (mstk + lu + lrev + 4) * (mstk + lu + lrev + 4) + lw₀ + 10 ∧
      runP p (state (base : V) (fieldsLeft [w₀, u_cnt] (revApp stk (blanksV bL))) 0
          (vecApp rev2 (blanksV bR))) t =
      anchorCfg (exits 0) 0 bL' [w₀] 0 bR' := by
  obtain ⟨hwr1, hr1⟩ := Installed.seq_split h (by simp)
  obtain ⟨hcl1, hr2⟩ := Installed.seq_split hr1 (by simp)
  obtain ⟨hwr2, hr3⟩ := Installed.seq_split hr2 (by simp)
  obtain ⟨hcl2, hwl⟩ := Installed.seq_split hr3 (by simp)
  have hmid_u := validMid_singleton hu hu_pos
  have hmid_w := validMid_singleton hw₀ hw₀_pos
  obtain ⟨t₁, bR₁, ht₁, s1⟩ := wipeRight_execV hwr1 hrev
    (fieldsLeft [w₀, u_cnt] (revApp stk (blanksV bL))) bR
  rw [exits1_app] at s1
  obtain ⟨bR₂, s2⟩ := crossLeft_execV [u_cnt] hcl1 hmid_u
    (revApp w₀ (0 ∷ revApp stk (blanksV bL))) 0 bR₁
  simp only [entry_of_pos (crossLeft_len_pos (by simp : 0 < [u_cnt].length)),
    exits1_app, vecApp_nil, midSteps, hu.1, add_zero] at s2
  have hcr_u0 : chainRight [u_cnt] 0 bR₂ = vecApp u_cnt (blanksV bR₂) := by
    simp [chainRight, rightEnd]
  rw [hcr_u0] at s2
  obtain ⟨t₃, bR₃, ht₃, s3⟩ := wipeRight_execV hwr2 hu
    (revApp w₀ (0 ∷ revApp stk (blanksV bL))) bR₂
  rw [exits1_app] at s3
  obtain ⟨bR₄, s4⟩ := crossLeft_execV [w₀] hcl2 hmid_w (revApp stk (blanksV bL)) 0 bR₃
  simp only [entry_of_pos (crossLeft_len_pos (by simp : 0 < [w₀].length)),
    fieldsLeft, exits1_app, vecApp_nil, midSteps, hw₀.1, add_zero] at s4
  obtain ⟨t₅, bL', ht₅, s5⟩ := wipeLeft_execV hwl hstk bL (chainRight [w₀] 0 bR₄)
  refine ⟨t₁ + (lu + 2) + t₃ + (lw₀ + 2) + t₅, bL', bR₄, ?_, ?_⟩
  · set M := mstk + lu + lrev + 4
    have h1_le : t₁ ≤ M * M :=
      le_trans ht₁ (mul_sq_mono (add_le_r le_add_self))
    have h3_le : t₃ ≤ M * M :=
      le_trans ht₃ (mul_sq_mono (add_le_r (le_add_r le_add_self)))
    have h5_le : t₅ ≤ M * M :=
      le_trans ht₅ (mul_sq_mono (add_le_r (le_add_r le_self_add)))
    have hlu_M : lu ≤ M * M := by
      dsimp only [M]
      calc lu ≤ lu + (mstk + lrev + 4 + (mstk + lu + lrev) * (mstk + lu + lrev) +
              7 * (mstk + lu + lrev) + 12) := le_self_add
        _ = (mstk + lu + lrev + 4) * (mstk + lu + lrev + 4) := by oring
    calc t₁ + (lu + 2) + t₃ + (lw₀ + 2) + t₅
        ≤ M * M + (M * M + 2) + M * M + (lw₀ + 2) + M * M :=
          add_le_add (add_le_r (add_le_add (add_le_add h1_le
            (add_le_r hlu_M)) h3_le)) h5_le
      _ ≤ 4 * M * M + lw₀ + 10 := by
          rw [show M * M + (M * M + 2) + M * M + (lw₀ + 2) + M * M =
                (4 * M * M + lw₀) + 4 by oring,
              show 4 * M * M + lw₀ + 10 = (4 * M * M + lw₀) + 10 by oring]
          exact add_le_l (by norm_num)
  · simpa [anchorCfg, fieldsLeft] using
      run_comp2 (run_comp2 s1 s2 s3) s4 s5

private theorem abortRpnAtLeft_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed abortRpnAtLeft p base exits)
    {stk mstk w₀ lw₀ u_cnt lu rev2 lrev : V}
    (hstk : BinarySymbols stk mstk)
    (hw₀ : BinarySymbols w₀ lw₀) (hw₀_pos : 1 ≤ lw₀)
    (hu : BinarySymbols u_cnt lu) (hu_pos : 1 ≤ lu)
    (hrev : BinarySymbols rev2 lrev) (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ 6 * (mstk + lu + lrev + 4) * (mstk + lu + lrev + 4) + 2 * lw₀ + 20 ∧
      runP p (anchorCfg base stk bL [w₀, u_cnt] rev2 bR) t =
      anchorCfg (exits 0) 0 bL' [w₀] 0 bR' := by
  obtain ⟨hwl, hr1⟩ := Installed.seq_split h (by simp)
  obtain ⟨hcr2, habr⟩ := Installed.seq_split hr1 (by simp)
  have hmid2 := validMid_pair hw₀ hw₀_pos hu hu_pos
  obtain ⟨t₁, bL₁, ht₁, s1⟩ := wipeLeft_execV hwl hstk bL (chainRight [w₀, u_cnt] rev2 bR)
  rw [exits1_app] at s1
  obtain ⟨bR₂, s2⟩ := crossRight_execV [w₀, u_cnt] hcr2 hmid2 (blanksV bL₁) rev2 bR
  simp only [entry_of_pos (crossRight_len_pos (by simp : 0 < [w₀, u_cnt].length)),
    exits1_app, midSteps, hw₀.1, hu.1, add_zero] at s2
  obtain ⟨t₃, bL', bR', ht₃, s3⟩ := abortRpnAtRev_execV habr
    (by simp : BinarySymbols (0 : V) 0) hw₀ hw₀_pos hu hu_pos hrev bL₁ bR₂
  simp only [revApp_nil, zero_add] at ht₃ s3
  refine ⟨t₁ + ((lw₀ + 2) + (lu + 2)) + t₃, bL', bR', ?_, ?_⟩
  · set M := mstk + lu + lrev + 4
    have h1_le : t₁ ≤ M * M :=
      le_trans ht₁ (mul_sq_mono (add_le_r (le_add_r le_self_add)))
    have hM0 : lu + lrev + 4 ≤ M := by
      rw [show M = mstk + (lu + lrev + 4) by oring]; exact le_add_self
    have h3_sq : 4 * (lu + lrev + 4) * (lu + lrev + 4) ≤ 4 * M * M := by
      rw [mul_assoc, mul_assoc]
      exact mlL (mul_sq_mono hM0)
    have hlu_M : lu ≤ M * M := by
      dsimp only [M]
      calc lu ≤ lu + (mstk + lrev + 4 + (mstk + lu + lrev) * (mstk + lu + lrev) +
              7 * (mstk + lu + lrev) + 12) := le_self_add
        _ = (mstk + lu + lrev + 4) * (mstk + lu + lrev + 4) := by oring
    calc t₁ + ((lw₀ + 2) + (lu + 2)) + t₃
        ≤ M * M + ((lw₀ + 2) + (M * M + 2)) +
            (4 * (lu + lrev + 4) * (lu + lrev + 4) + lw₀ + 10) :=
          add_le_add (add_le_add h1_le (add_le_l (add_le_r hlu_M))) ht₃
      _ ≤ M * M + ((lw₀ + 2) + (M * M + 2)) + (4 * M * M + lw₀ + 10) :=
          add_le_add (le_refl _) (add_le_r (add_le_r h3_sq))
      _ ≤ 6 * M * M + 2 * lw₀ + 20 := by
          rw [show M * M + ((lw₀ + 2) + (M * M + 2)) + (4 * M * M + lw₀ + 10) =
                (6 * M * M + 2 * lw₀) + 14 by oring,
              show 6 * M * M + 2 * lw₀ + 20 = (6 * M * M + 2 * lw₀) + 20 by oring]
          exact add_le_l (by norm_num)
  · exact run_comp2 (by simpa [anchorCfg] using s1) s2 s3

private theorem emitTok2_execV [V↓[ℒₒᵣ] ⊧* Peano] (b1 b0 : Bool)
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (emitTok2 b1 b0) p base exits)
    {w₀ lw₀ u_cnt lu rev2 lrev : V}
    (hw₀ : BinarySymbols w₀ lw₀) (hw₀_pos : 1 ≤ lw₀)
    (hu : BinarySymbols u_cnt lu) (hu_pos : 1 ≤ lu)
    (hrev : BinarySymbols rev2 lrev) (u bL bR : V) :
    ∃ t bR' : V,
      t ≤ 2 * lw₀ + 2 * lu + 4 * lrev + 20 ∧
      runP p (anchorCfg base u bL [w₀, u_cnt] rev2 bR) t =
      anchorCfg (exits 0) u bL [w₀, u_cnt]
        (concat (concat rev2 (if b1 then 2 else 1)) (if b0 then 2 else 1)) bR' := by
  obtain ⟨hcr2, hr1⟩ := Installed.seq_split h (by simp)
  obtain ⟨hap1, hr2⟩ := Installed.seq_split hr1 (by simp)
  obtain ⟨hap0, hcl2⟩ := Installed.seq_split hr2 (by simp)
  have hmid2 := validMid_pair hw₀ hw₀_pos hu hu_pos
  obtain ⟨bR₁, s1⟩ := crossRight_execV [w₀, u_cnt] hcr2 hmid2 (revApp u (blanksV bL)) rev2 bR
  simp only [entry_of_pos (crossRight_len_pos (by simp : 0 < [w₀, u_cnt].length)),
    exits1_app, midSteps, hw₀.1, hu.1, add_zero] at s1
  have s2 := appendRightBit_execV b1 hap1 hrev (fieldsLeft [w₀, u_cnt] (revApp u (blanksV bL))) bR₁
  rw [exits1_app] at s2
  have hsym1 : (if b1 then (2 : V) else 1) = 1 ∨ (if b1 then (2 : V) else 1) = 2 := by
    cases b1 <;> simp
  have hrev1 := binarySymbols_concat hrev hsym1
  have s3 := appendRightBit_execV b0 hap0 hrev1
    (fieldsLeft [w₀, u_cnt] (revApp u (blanksV bL))) (bR₁ - 1)
  rw [exits1_app] at s3
  obtain ⟨bR₂, s4⟩ := crossLeft_execV [w₀, u_cnt] hcl2 hmid2 (revApp u (blanksV bL))
    (concat (concat rev2 (if b1 then 2 else 1)) (if b0 then 2 else 1)) (bR₁ - 1 - 1)
  simp only [entry_of_pos (crossLeft_len_pos (by simp : 0 < [w₀, u_cnt].length)),
    midSteps, hw₀.1, hu.1, add_zero] at s4
  refine ⟨((lw₀ + 2) + (lu + 2)) + (2 * lrev + 5) + (2 * (lrev + 1) + 5) +
    ((lw₀ + 2) + (lu + 2)), bR₂, ?_, ?_⟩
  · rw [show ((lw₀ + 2) + (lu + 2)) + (2 * lrev + 5) + (2 * (lrev + 1) + 5) +
          ((lw₀ + 2) + (lu + 2)) = (2 * lw₀ + 2 * lu + 4 * lrev) + 20 by oring,
        show 2 * lw₀ + 2 * lu + 4 * lrev + 20 = (2 * lw₀ + 2 * lu + 4 * lrev) + 20 by oring]
  · simpa [anchorCfg] using run_comp2 (run_comp s1 s2) s3 s4

private theorem tokFrom_state5_ge {u n cur rev t : V} (hge : n ≤ cur) :
    (label (π₂ (tokFrom u (state 5 n cur rev) t)) = 5 ∧
      leftTape (π₂ (tokFrom u (state 5 n cur rev) t)) = n ∧
      n ≤ head (π₂ (tokFrom u (state 5 n cur rev) t))) ∨
    π₂ (tokFrom u (state 5 n cur rev) t) = state 6 0 0 0 := by
  induction t using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => left; simp [hge]
  case succ t ih =>
    rw [tokFrom_succ, tokStepV]
    by_cases hv : π₁ (tokFrom u (state 5 n cur rev) t) = 0
    · simpa [hv] using ih
    · simp only [hv, ↓reduceIte, pi₂_pair]
      set st := π₂ (tokFrom u (state 5 n cur rev) t)
      set sym := fstIdx (π₁ (tokFrom u (state 5 n cur rev) t))
      rcases ih with ⟨hl5, hlt_n, hhd⟩ | herr
      · dsimp only [tokNextState]
        have hp0 : label st ≠ 0 := by rw [hl5]; norm_num
        have hp1 : label st ≠ 1 := by rw [hl5]; norm_num
        have hp2 : label st ≠ 2 := by rw [hl5]; norm_num
        have hp3 : label st ≠ 3 := by rw [hl5]; norm_num
        have hp4 : label st ≠ 4 := by rw [hl5]; norm_num
        by_cases hs : sym = 2
        · left; simp [hp0, hp1, hp2, hp3, hp4, hl5, hs, hlt_n, le_add_r hhd]
        · right
          have hnc : ¬(head st < leftTape st) := not_lt_of_ge (hlt_n ▸ hhd)
          simp [hp0, hp1, hp2, hp3, hp4, hl5, hs, hnc]
      · right; rw [herr]; simp [tokNextState]

private theorem tokFrom_state5_ge_ne_one {u n cur rev t : V} (hge : n ≤ cur) :
    label (π₂ (tokFrom u (state 5 n cur rev) t)) ≠ 1 := by
  rcases tokFrom_state5_ge (u := u) (rev := rev) (t := t) hge with ⟨hl5, _, _⟩ | herr
  · rw [hl5]; norm_num
  · rw [herr, state_label]; norm_num

private theorem phase0Parse_ind_definable
    (bLoop e0 e1 : Nat) (ep w₀ lw₀ mu₀ P0Step : V) :
    Language.DefinablePred ℒₒᵣ fun mu : V =>
      ∀ u k bL₀ bR₀ : V,
        BinarySymbols u mu → mu + k ≤ mu₀ →
        (label (π₂ (tokFrom u (state 0 k 0 0) mu)) ≠ 1 ∧
          ∃ t bL' bR' : V,
            t ≤ mu * P0Step + 4 * (mu₀ + 5) * (mu₀ + 5) + 2 * lw₀ + 25 ∧
            ArithmeticExecution.run ep (anchorCfg bLoop u bL₀ [w₀] (unaryCounter 0 k) bR₀) t =
              anchorCfg e0 0 bL' [w₀] 0 bR') ∨
        (∃ n rem mrem t bL' bR' : V,
          n + 1 + mrem = mu + k ∧
          BinarySymbols rem mrem ∧
          tokFrom u (state 0 k 0 0) mu = tokFrom rem (state 1 n 0 0) mrem ∧
          t ≤ (mu + 1) * P0Step ∧
          ArithmeticExecution.run ep (anchorCfg bLoop u bL₀ [w₀] (unaryCounter 0 k) bR₀) t =
            anchorCfg e1 rem bL' [w₀] (unaryCounter 0 n) bR') := by
  change DPred _; fast_pred

private theorem phase0Parse_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed phase0Parse p base exits)
    {u₀ mu₀ w₀ lw₀ : V}
    (hu₀ : BinarySymbols u₀ mu₀)
    (hw₀ : BinarySymbols w₀ lw₀) (hw₀_pos : 1 ≤ lw₀) (bL bR : V) :
    (label (π₂ (tokFrom u₀ (state 0 0 0 0) mu₀)) ≠ 1 ∧
      ∃ t bL' bR' : V,
        t ≤ (mu₀ + 2) * (2 * lw₀ + 2 * mu₀ + 20) + 4 * (mu₀ + 5) * (mu₀ + 5) + 2 * lw₀ + 25 ∧
        runP p (anchorCfg base u₀ bL [w₀] 0 bR) t =
        anchorCfg (exits 0) 0 bL' [w₀] 0 bR') ∨
    (∃ n rem mrem t bL' bR' : V,
      n + 1 + mrem = mu₀ ∧
      BinarySymbols rem mrem ∧
      tokFrom u₀ (state 0 0 0 0) mu₀ = tokFrom rem (state 1 n 0 0) mrem ∧
      t ≤ (mu₀ + 2) * (2 * lw₀ + 2 * mu₀ + 20) ∧
      runP p (anchorCfg base u₀ bL [w₀] 0 bR) t =
      anchorCfg (exits 1) rem bL' [w₀, unaryCounter 0 n] 0 bR') := by
  obtain ⟨hcr0, hr1⟩ := Installed.seq_split h (by simp)
  obtain ⟨hap0, hr2⟩ := Installed.seq_split hr1 (by simp)
  obtain ⟨hcl0, hloop⟩ := Installed.seq_split hr2 (by simp)
  let bLoop := base + (crossRight 1).len + (appendRightBit true).len + (crossLeft 1).len
  have hmid_w := validMid_singleton hw₀ hw₀_pos
  obtain ⟨bR₁, sp1⟩ := crossRight_execV [w₀] hcr0 hmid_w (revApp u₀ (blanksV bL)) 0 bR
  simp only [entry_of_pos (crossRight_len_pos (by simp : 0 < [w₀].length)),
    exits1_app, vecApp_nil, midSteps, hw₀.1, add_zero] at sp1
  have sp2 := appendRightBit_execV true hap0 (by simp : BinarySymbols (0 : V) 0)
    (fieldsLeft [w₀] (revApp u₀ (blanksV bL))) bR₁
  simp only [exits1_app, ↓reduceIte, mul_zero, zero_add, vecApp_nil] at sp2
  obtain ⟨bR₂, sp3⟩ := crossLeft_execV [w₀] hcl0 hmid_w (revApp u₀ (blanksV bL))
    (concat 0 2) (bR₁ - 1)
  simp only [entry_of_pos (crossLeft_len_pos (by simp : 0 < [w₀].length)),
    exits1_app, midSteps, hw₀.1, add_zero] at sp3
  have hc02 : concat (0 : V) 2 = unaryCounter 0 0 := by
    simpa [unaryCounter] using concat_repeatCons (2 : V) 0
  rw [hc02] at sp2 sp3
  have s_pre : runP p (anchorCfg base u₀ bL [w₀] 0 bR) ((lw₀ + 2) + 5 + (lw₀ + 2)) =
      anchorCfg bLoop u₀ bL [w₀] (unaryCounter 0 0) bR₂ := by
    simpa [bLoop, anchorCfg] using run_comp2 sp1 sp2 sp3
  let P0Step := 2 * lw₀ + 2 * mu₀ + 20
  have hpre_le : (lw₀ + 2) + 5 + (lw₀ + 2) ≤ P0Step := by
    dsimp only [P0Step]
    rw [show (lw₀ + 2) + 5 + (lw₀ + 2) = 2 * lw₀ + 9 by oring]
    calc 2 * lw₀ + 9 ≤ 2 * lw₀ + 20 := add_le_l (by norm_num)
      _ ≤ 2 * lw₀ + 2 * mu₀ + 20 := le_add_eq (b := 2 * mu₀) (by oring)
  obtain ⟨hpop, hab, hg1, hinc⟩ := Installed.seq3_split
    (Installed.loop2_body (by simp) hloop) (by simp) (by simp) (by simp)
  have hloop_inv : ∀ mu : V, ∀ u k bL₀ bR₀ : V,
      BinarySymbols u mu → mu + k ≤ mu₀ →
      (label (π₂ (tokFrom u (state 0 k 0 0) mu)) ≠ 1 ∧
        ∃ t bL' bR' : V,
          t ≤ mu * P0Step + 4 * (mu₀ + 5) * (mu₀ + 5) + 2 * lw₀ + 25 ∧
          runP p (anchorCfg bLoop u bL₀ [w₀] (unaryCounter 0 k) bR₀) t =
          anchorCfg (exits 0) 0 bL' [w₀] 0 bR') ∨
      (∃ n rem mrem t bL' bR' : V,
        n + 1 + mrem = mu + k ∧
        BinarySymbols rem mrem ∧
        tokFrom u (state 0 k 0 0) mu = tokFrom rem (state 1 n 0 0) mrem ∧
        t ≤ (mu + 1) * P0Step ∧
        runP p (anchorCfg bLoop u bL₀ [w₀] (unaryCounter 0 k) bR₀) t =
        anchorCfg (exits 1) rem bL' [w₀] (unaryCounter 0 n) bR') := by
    intro mu
    induction mu using peano_induction
    · exact phase0Parse_ind_definable bLoop (exits 0) (exits 1) _ w₀ lw₀ mu₀ P0Step
    case zero =>
      intro u k bL₀ bR₀ hu hk_le
      obtain rfl : u = 0 := (binarySymbols_zero u).mp hu
      left
      refine ⟨by simp, ?_⟩
      have s1 := popLeftBit_nil_execV hpop bL₀ (chainRight [w₀] (unaryCounter 0 k) bR₀)
      rw [exits3_zero] at s1
      have huc_k : BinarySymbols (unaryCounter 0 k) (k + 1) := by
        simpa using unaryCounter_binarySymbols 0 k
      obtain ⟨t_ab, bL', bR', ht_ab, s2⟩ := abortTokWithU_execV hab.retarget
        (by simp : BinarySymbols (0 : V) 0) hw₀ hw₀_pos huc_k le_add_self
        (by simp : BinarySymbols (0 : V) 0) (bL₀ - 1 + 1) bR₀
      rw [exits3_zero, anchorCfg_two_zero _ _ _ w₀ (unaryCounter_ne_zero 0 k)] at s2
      simp only [zero_add, add_zero] at ht_ab
      refine ⟨5 + t_ab, bL', bR', ?_, run_comp (by simpa [bLoop, anchorCfg] using s1) s2⟩
      have hk_mu : k + 1 + 4 ≤ mu₀ + 5 := by
        have hk0 : k ≤ mu₀ := by simpa using hk_le
        rw [show k + 1 + 4 = k + 5 by oring]
        exact add_le_r hk0
      have hsq : 4 * (k + 1 + 4) * (k + 1 + 4) ≤ 4 * (mu₀ + 5) * (mu₀ + 5) := by
        rw [mul_assoc, mul_assoc]
        exact mlL (mul_sq_mono hk_mu)
      calc 5 + t_ab ≤ 5 + (4 * (k + 1 + 4) * (k + 1 + 4) + 2 * lw₀ + 20) :=
            add_le_l ht_ab
        _ ≤ 5 + (4 * (mu₀ + 5) * (mu₀ + 5) + 2 * lw₀ + 20) :=
            add_le_add (le_refl 5) (add_le_r (add_le_r hsq))
        _ = 0 * P0Step + 4 * (mu₀ + 5) * (mu₀ + 5) + 2 * lw₀ + 25 := by oring
    case succ m' ih =>
      intro u k bL₀ bR₀ hu hk_le
      obtain ⟨b0, hb0, tl, rfl, htl⟩ := (binarySymbols_succ u m').mp hu
      have hsym : b0 + 1 = 1 ∨ b0 + 1 = 2 := by
        rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb0) with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr one_add_one_eq_two
      have s1 := popLeftBit_cons_execV hpop hsym htl bL₀ (chainRight [w₀] (unaryCounter 0 k) bR₀)
      rcases hsym with h1 | h2
      · rw [h1] at s1 ⊢
        right
        have hif : (if (1 : V) = 2 then (2 : Fin 3) else 1) = 1 := by norm_num
        rw [hif, exits3_one] at s1
        have s2 := gotoExit_execV 1 hg1 (revApp tl (blanksV (bL₀ - 1 + 1 + 1))) 0
          (chainRight [w₀] (unaryCounter 0 k) bR₀) (by norm_num)
        rw [exits3_one] at s2
        have htok : tokFrom (1 ∷ tl) (state 0 k 0 0) (m' + 1) = tokFrom tl (state 1 k 0 0) m' := by
          rw [tokFrom_succ_front]; simp [tokNextState, show (1 : V) ≠ 2 by norm_num]
        have hm'_le : m' ≤ mu₀ := le_trans (le_add_r le_self_add) hk_le
        have hstep_le : (2 * m' + 7) + 1 ≤ (m' + 1 + 1) * P0Step := by
          have h1_le : (2 * m' + 7) + 1 ≤ P0Step := by
            dsimp only [P0Step]
            calc (2 * m' + 7) + 1 = 2 * m' + 8 := by oring
              _ ≤ 2 * mu₀ + 20 := add_le_add (mlL hm'_le) (by norm_num)
              _ ≤ 2 * lw₀ + (2 * mu₀ + 20) := le_add_self
              _ = 2 * lw₀ + 2 * mu₀ + 20 := by oring
          calc (2 * m' + 7) + 1 ≤ P0Step := h1_le
            _ ≤ P0Step + (m' + 1) * P0Step := le_self_add
            _ = (m' + 1 + 1) * P0Step := by oring
        exact ⟨k, tl, m', (2 * m' + 7) + 1, bL₀ - 1 + 1 + 1, bR₀,
          by oring, htl, htok, hstep_le,
          by simpa [bLoop, anchorCfg] using run_comp s1 s2⟩
      · rw [h2] at s1 ⊢
        have hif : (if (2 : V) = 2 then (2 : Fin 3) else 1) = 2 := by simp
        rw [hif, exits3_two] at s1
        obtain ⟨hc_r, hr_inc⟩ := Installed.seq_split hinc (by simp)
        obtain ⟨hap_t, hc_l⟩ := Installed.seq_split hr_inc (by simp)
        have huc_k : BinarySymbols (unaryCounter 0 k) (k + 1) := by
          simpa using unaryCounter_binarySymbols 0 k
        obtain ⟨bR_i1, si1⟩ := crossRight_execV [w₀] hc_r hmid_w
          (revApp tl (blanksV (bL₀ - 1 + 1 + 1))) (unaryCounter 0 k) bR₀
        simp only [entry_of_pos (crossRight_len_pos (by simp : 0 < [w₀].length)),
          exits1_app, midSteps, hw₀.1, add_zero] at si1
        have si2 := appendRightBit_execV true hap_t huc_k
          (fieldsLeft [w₀] (revApp tl (blanksV (bL₀ - 1 + 1 + 1)))) bR_i1
        simp only [exits1_app, ↓reduceIte] at si2
        have hcat_uc : concat (unaryCounter 0 k) 2 = unaryCounter 0 (k + 1) := by
          simpa [unaryCounter] using concat_repeatCons (2 : V) (k + 1)
        rw [hcat_uc] at si2
        obtain ⟨bR_i2, si3⟩ := crossLeft_execV [w₀] hc_l.retarget hmid_w
          (revApp tl (blanksV (bL₀ - 1 + 1 + 1))) (unaryCounter 0 (k + 1)) (bR_i1 - 1)
        simp only [entry_of_pos (crossLeft_len_pos (by simp : 0 < [w₀].length)),
          exits3_two, midSteps, hw₀.1, add_zero] at si3
        have s_iter : runP p (anchorCfg bLoop (2 ∷ tl) bL₀ [w₀] (unaryCounter 0 k) bR₀)
            ((2 * m' + 7) + (lw₀ + 2) + (2 * (k + 1) + 5) + (lw₀ + 2)) =
            anchorCfg bLoop tl (bL₀ - 1 + 1 + 1) [w₀] (unaryCounter 0 (k + 1)) bR_i2 := by
          simpa [bLoop, anchorCfg] using run_comp2 (run_comp s1 si1) si2 si3
        have hiter_le : (2 * m' + 7) + (lw₀ + 2) + (2 * (k + 1) + 5) + (lw₀ + 2) ≤ P0Step := by
          have hmk : m' + k ≤ mu₀ := le_trans (by
            calc m' + k ≤ m' + k + 1 := le_self_add
              _ = m' + 1 + k := by oring) hk_le
          dsimp only [P0Step]
          calc (2 * m' + 7) + (lw₀ + 2) + (2 * (k + 1) + 5) + (lw₀ + 2)
              = 2 * lw₀ + 2 * (m' + k) + 18 := by oring
            _ ≤ 2 * lw₀ + 2 * mu₀ + 20 :=
                add_le_add (add_le_l (mlL hmk)) (by norm_num)
        have htok : tokFrom (2 ∷ tl) (state 0 k 0 0) (m' + 1) =
            tokFrom tl (state 0 (k + 1) 0 0) m' := by
          rw [tokFrom_succ_front]; simp [tokNextState]
        have hk_le' : m' + (k + 1) ≤ mu₀ := by
          rwa [show m' + (k + 1) = m' + 1 + k by oring]
        rcases ih tl (k + 1) (bL₀ - 1 + 1 + 1) bR_i2 htl hk_le' with
          ⟨hne1, t', bL', bR', ht', hrun'⟩ |
          ⟨n, rem, mrem, t', bL', bR', hsum, hbrem, htok', ht', hrun'⟩
        · left
          rw [htok]
          refine ⟨hne1, ((2 * m' + 7) + (lw₀ + 2) + (2 * (k + 1) + 5) + (lw₀ + 2)) + t',
            bL', bR', ?_, run_comp s_iter hrun'⟩
          calc ((2 * m' + 7) + (lw₀ + 2) + (2 * (k + 1) + 5) + (lw₀ + 2)) + t'
              ≤ P0Step + (m' * P0Step + 4 * (mu₀ + 5) * (mu₀ + 5) + 2 * lw₀ + 25) :=
                add_le_add hiter_le ht'
            _ = (m' + 1) * P0Step + 4 * (mu₀ + 5) * (mu₀ + 5) + 2 * lw₀ + 25 := by oring
        · right
          refine ⟨n, rem, mrem,
            ((2 * m' + 7) + (lw₀ + 2) + (2 * (k + 1) + 5) + (lw₀ + 2)) + t',
            bL', bR', by rw [hsum]; oring, hbrem, htok.trans htok', ?_,
            run_comp s_iter hrun'⟩
          calc ((2 * m' + 7) + (lw₀ + 2) + (2 * (k + 1) + 5) + (lw₀ + 2)) + t'
              ≤ P0Step + (m' + 1) * P0Step := add_le_add hiter_le ht'
            _ = (m' + 1 + 1) * P0Step := by oring
  rcases hloop_inv mu₀ u₀ 0 bL bR₂ hu₀ (by simp) with
    ⟨hne1, t_l, bL', bR', ht_l, s_l⟩ |
    ⟨n, rem, mrem, t_l, bL', bR', hsum, hbrem, htok, ht_l, s_l⟩
  · left
    refine ⟨hne1, ((lw₀ + 2) + 5 + (lw₀ + 2)) + t_l, bL', bR', ?_, run_comp s_pre s_l⟩
    calc ((lw₀ + 2) + 5 + (lw₀ + 2)) + t_l
        ≤ P0Step + (mu₀ * P0Step + 4 * (mu₀ + 5) * (mu₀ + 5) + 2 * lw₀ + 25) :=
          add_le_add hpre_le ht_l
      _ ≤ P0Step + ((mu₀ + 1) * P0Step + 4 * (mu₀ + 5) * (mu₀ + 5) + 2 * lw₀ + 25) := by
          have : mu₀ * P0Step ≤ (mu₀ + 1) * P0Step := by
            rw [add_mul, one_mul]; exact le_self_add
          exact add_le_add (le_refl _)
            (add_le_r (add_le_r (add_le_r this)))
      _ = (mu₀ + 2) * P0Step + 4 * (mu₀ + 5) * (mu₀ + 5) + 2 * lw₀ + 25 := by oring
  · right
    rw [add_zero] at hsum
    rw [← anchorCfg_two_zero _ _ _ w₀ (unaryCounter_ne_zero 0 n)] at s_l
    refine ⟨n, rem, mrem, ((lw₀ + 2) + 5 + (lw₀ + 2)) + t_l, bL', bR',
      hsum, hbrem, htok, ?_, run_comp s_pre s_l⟩
    calc ((lw₀ + 2) + 5 + (lw₀ + 2)) + t_l
        ≤ P0Step + (mu₀ + 1) * P0Step := add_le_add hpre_le ht_l
      _ = (mu₀ + 2) * P0Step := by oring

private theorem crossOneRight_two [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (crossRight 1) p base exits)
    {w₀ lw₀ : V} (hw₀ : BinarySymbols w₀ lw₀) (L R : V) :
    runP p (state (base : V) L 0 (vecApp w₀ (0 ∷ R))) (lw₀ + 2) =
      state (exits 0 : V) (revApp w₀ (0 ∷ L)) 0 R := by
  have hb := (Installed.repSeq_snoc (by simp) 0 h).2
  rw [Nat.zero_mul, Nat.add_zero] at hb
  simpa using crossOneRight_step hb hw₀ L (0 ∷ R) (by simp)

private theorem crossOneLeft_two [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (crossLeft 1) p base exits)
    {w₀ lw₀ : V} (hw₀ : BinarySymbols w₀ lw₀) (L R : V) :
    runP p (state (base : V) (revApp w₀ (0 ∷ L)) 0 R) (lw₀ + 2) =
      state (exits 0 : V) L 0 (vecApp w₀ (0 ∷ R)) := by
  have hb := (Installed.repSeq_snoc (by simp) 0 h).2
  rw [Nat.zero_mul, Nat.add_zero] at hb
  simpa using crossOneLeft_step hb hw₀ (0 ∷ L) R (by simp)


private local instance revEnc_rel_definable :
    Language.DefinableRel ℒₒᵣ (RevEnc : V → V → Prop) := by
  dsimp only [Language.DefinableRel, RevEnc]; definability

private local instance stkEnc_rel_definable :
    Language.DefinableRel ℒₒᵣ (StkEnc : V → V → Prop) := by
  dsimp only [Language.DefinableRel, StkEnc]; definability
private theorem dp_rev {k} {a b : (Fin k → V) → V} (ha : DFun a) (hb : DFun b) : DPred (fun v => RevEnc (a v) (b v)) := Language.DefinableRel.comp ha hb
private theorem dp_stk {k} {a b : (Fin k → V) → V} (ha : DFun a) (hb : DFun b) : DPred (fun v => StkEnc (a v) (b v)) := Language.DefinableRel.comp ha hb


private theorem phase5Var_ind_definable
    (bLoop e0 e1 : Nat) (ep w₀ lw₀ n rev rev2 mrem₀ S P5Step : V) :
    Language.DefinablePred ℒₒᵣ fun mrem : V =>
      ∀ rem cur r_cnt bL₀ bR₀ : V,
        BinarySymbols rem mrem → mrem ≤ mrem₀ → cur + r_cnt = n →
        (label (π₂ (tokFrom rem (state 5 n cur rev) mrem)) ≠ 1 ∧
          ∃ t bL' bR' : V,
            t ≤ mrem * P5Step + 4 * S * S + 2 * lw₀ + 30 ∧
            ArithmeticExecution.run ep
              (anchorCfg bLoop rem bL₀ [w₀, unaryCounter cur r_cnt] rev2 bR₀) t =
            anchorCfg e0 0 bL' [w₀] 0 bR') ∨
        (∃ k rem' mrem' rev2' t bL' bR' : V,
          k < n ∧ mrem' + 1 ≤ mrem ∧
          BinarySymbols rem' mrem' ∧
          RevEnc ((k + 3) ∷ rev) rev2' ∧
          tokFrom rem (state 5 n cur rev) mrem =
            tokFrom rem' (state 1 n 0 ((k + 3) ∷ rev)) mrem' ∧
          t ≤ (mrem - mrem') * P5Step ∧
          ArithmeticExecution.run ep
            (anchorCfg bLoop rem bL₀ [w₀, unaryCounter cur r_cnt] rev2 bR₀) t =
          anchorCfg e1 rem' bL' [w₀, unaryCounter 0 n] rev2' bR') := by
  dsimp only [anchorCfg, chainRight]; change DPred _; fast_pred

private theorem phase5Var_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed phase5Var p base exits)
    {rem₀ mrem₀ w₀ lw₀ n rev rev2 : V}
    (hrem₀ : BinarySymbols rem₀ mrem₀)
    (hw₀ : BinarySymbols w₀ lw₀) (hw₀_pos : 1 ≤ lw₀)
    (hrev : RevEnc rev rev2) (bL bR : V) :
    (label (π₂ (tokFrom rem₀ (state 5 n 0 rev) mrem₀)) ≠ 1 ∧
      ∃ t bL' bR' : V,
        t ≤ mrem₀ * (2 * lw₀ + 8 * (mrem₀ + n + 2 * len rev + 6) + 50) +
          4 * (mrem₀ + n + 2 * len rev + 6) * (mrem₀ + n + 2 * len rev + 6) + 2 * lw₀ + 30 ∧
        runP p (anchorCfg base rem₀ bL [w₀, unaryCounter 0 n] rev2 bR) t =
        anchorCfg (exits 0) 0 bL' [w₀] 0 bR') ∨
    (∃ k rem' mrem' rev2' t bL' bR' : V,
      k < n ∧ mrem' + 1 ≤ mrem₀ ∧
      BinarySymbols rem' mrem' ∧
      RevEnc ((k + 3) ∷ rev) rev2' ∧
      tokFrom rem₀ (state 5 n 0 rev) mrem₀ =
        tokFrom rem' (state 1 n 0 ((k + 3) ∷ rev)) mrem' ∧
      t ≤ (mrem₀ - mrem') * (2 * lw₀ + 8 * (mrem₀ + n + 2 * len rev + 6) + 50) ∧
      runP p (anchorCfg base rem₀ bL [w₀, unaryCounter 0 n] rev2 bR) t =
      anchorCfg (exits 1) rem' bL' [w₀, unaryCounter 0 n] rev2' bR') := by
  let S := mrem₀ + n + 2 * len rev + 6
  let P5Step := 2 * lw₀ + 8 * S + 50
  obtain ⟨hpop, hc0, hc1, hc2⟩ := Installed.seq3_split
    (Installed.loop2_body (by simp) h) (by simp) (by simp) (by simp)
  have hinv : ∀ mrem : V, ∀ rem cur r_cnt bL₀ bR₀ : V,
      BinarySymbols rem mrem → mrem ≤ mrem₀ → cur + r_cnt = n →
      (label (π₂ (tokFrom rem (state 5 n cur rev) mrem)) ≠ 1 ∧
        ∃ t bL' bR' : V,
          t ≤ mrem * P5Step + 4 * S * S + 2 * lw₀ + 30 ∧
          runP p (anchorCfg base rem bL₀ [w₀, unaryCounter cur r_cnt] rev2 bR₀) t =
          anchorCfg (exits 0) 0 bL' [w₀] 0 bR') ∨
      (∃ k rem' mrem' rev2' t bL' bR' : V,
        k < n ∧ mrem' + 1 ≤ mrem ∧
        BinarySymbols rem' mrem' ∧
        RevEnc ((k + 3) ∷ rev) rev2' ∧
        tokFrom rem (state 5 n cur rev) mrem =
          tokFrom rem' (state 1 n 0 ((k + 3) ∷ rev)) mrem' ∧
        t ≤ (mrem - mrem') * P5Step ∧
        runP p (anchorCfg base rem bL₀ [w₀, unaryCounter cur r_cnt] rev2 bR₀) t =
        anchorCfg (exits 1) rem' bL' [w₀, unaryCounter 0 n] rev2' bR') := by
    intro mrem
    induction mrem using peano_induction
    · exact phase5Var_ind_definable base (exits 0) (exits 1) _ w₀ lw₀ n rev rev2 mrem₀ S P5Step
    case zero =>
      intro rem cur r_cnt bL₀ bR₀ hrem _ hsum
      obtain rfl : rem = 0 := (binarySymbols_zero rem).mp hrem
      left
      refine ⟨by simp, ?_⟩
      obtain ⟨hcr_0, hcu_0⟩ := Installed.seq_split hc0 (by simp)
      have s1 := popLeftBit_nil_execV hpop bL₀ (chainRight [w₀, unaryCounter cur r_cnt] rev2 bR₀)
      rw [exits3_zero] at s1
      have s2 := crossOneRight_two hcr_0 hw₀ (blanksV (bL₀ - 1 + 1))
        (chainRight [unaryCounter cur r_cnt] rev2 bR₀)
      rw [exits1_app] at s2
      have huc : BinarySymbols (unaryCounter cur r_cnt) (n + 1) := by
        simpa [hsum] using unaryCounter_binarySymbols cur r_cnt
      obtain ⟨t_cu, bR', ht_cu, s3⟩ := cleanAtU_execV hcu_0.retarget
        hw₀ hw₀_pos huc le_add_self hrev.1 (blanksV (bL₀ - 1 + 1)) bR₀
      rw [exits3_zero] at s3
      refine ⟨5 + (lw₀ + 2) + t_cu, bL₀ - 1 + 1, bR', ?_,
        by simpa [anchorCfg, chainRight] using run_comp2 s1 s2 s3⟩
      have hM_le : (n + 1) + 2 * len rev + 4 ≤ S := by
        dsimp only [S]
        rw [show (n + 1) + 2 * len rev + 4 = n + 2 * len rev + 5 by oring,
            show mrem₀ + n + 2 * len rev + 6 = mrem₀ + (n + 2 * len rev + 6) by oring]
        exact le_trans (add_le_l (by norm_num)) le_add_self
      have hsq : 3 * ((n + 1) + 2 * len rev + 4) * ((n + 1) + 2 * len rev + 4) ≤ 4 * S * S := by
        have h3 : 3 * ((n + 1) + 2 * len rev + 4) * ((n + 1) + 2 * len rev + 4) ≤ 3 * S * S := by
          rw [mul_assoc, mul_assoc]
          exact mlL (mul_sq_mono hM_le)
        calc 3 * ((n + 1) + 2 * len rev + 4) * ((n + 1) + 2 * len rev + 4)
            ≤ 3 * S * S := h3
          _ ≤ 3 * S * S + S * S := le_self_add
          _ = 4 * S * S := by oring
      calc 5 + (lw₀ + 2) + t_cu
          ≤ 5 + (lw₀ + 2) + (3 * ((n + 1) + 2 * len rev + 4) * ((n + 1) + 2 * len rev + 4) +
              lw₀ + 16) := add_le_l ht_cu
        _ ≤ 5 + (lw₀ + 2) + (4 * S * S + lw₀ + 16) :=
            add_le_add (le_refl _) (add_le_r (add_le_r hsq))
        _ ≤ 0 * P5Step + 4 * S * S + 2 * lw₀ + 30 := by
            rw [show 5 + (lw₀ + 2) + (4 * S * S + lw₀ + 16) = (4 * S * S + 2 * lw₀) + 23 by oring,
                show 0 * P5Step + 4 * S * S + 2 * lw₀ + 30 = (4 * S * S + 2 * lw₀) + 30 by oring]
            exact add_le_l (by norm_num)
    case succ m' ih =>
      intro rem cur r_cnt bL₀ bR₀ hrem hm_le hsum
      obtain ⟨b0, hb0, tl, rfl, htl⟩ := (binarySymbols_succ rem m').mp hrem
      have hsym : b0 + 1 = 1 ∨ b0 + 1 = 2 := by
        rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb0) with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr one_add_one_eq_two
      have hm'_le : m' ≤ mrem₀ := le_trans le_self_add hm_le
      have hcur_le : cur ≤ n := by rw [← hsum]; exact le_self_add
      have hM_u : (n + 1) + 2 * len rev + 4 ≤ S := by
        dsimp only [S]
        rw [show (n + 1) + 2 * len rev + 4 = n + 2 * len rev + 5 by oring,
            show mrem₀ + n + 2 * len rev + 6 = mrem₀ + (n + 2 * len rev + 6) by oring]
        exact le_trans (add_le_l (by norm_num)) le_add_self
      have hM_tl : m' + 4 ≤ S := by
        dsimp only [S]
        calc m' + 4 ≤ mrem₀ + 6 := add_le_add hm'_le (by norm_num)
          _ ≤ mrem₀ + n + 2 * len rev + 6 := le_add_eq (b := (n + 2 * len rev)) (by oring)
      have s_pop := popLeftBit_cons_execV hpop hsym htl bL₀
        (chainRight [w₀, unaryCounter cur r_cnt] rev2 bR₀)
      -- Helper for `r_cnt = 0` abort branch `(cleanAtU.seq (wipeLeft.retarget (fun _ => 0)))`:
      have habort_r0 : ∀ {bAb : Nat},
          Installed (cleanAtU.seq (wipeLeft.retarget (fun _ => (0 : Fin 3)))) p bAb
            (exits3 (exits 0) (exits 1) base) →
          ∀ bR_m : V,
          ∃ t_ab bL' bR' : V,
            ((2 * m' + 7) + (lw₀ + 2) + (3 * n + 5)) + t_ab ≤
              (m' + 1) * P5Step + 4 * S * S + 2 * lw₀ + 30 ∧
            runP p (state (bAb : V) (revApp w₀ (0 ∷ revApp tl (blanksV (bL₀ - 1 + 1 + 1)))) 0
                (chainRight [unaryCounter n 0] rev2 bR_m)) t_ab =
            anchorCfg (exits 0) 0 bL' [w₀] 0 bR' := by
        intro bAb h_ab bR_m
        obtain ⟨hcu, hwl⟩ := Installed.seq_split h_ab (by simp)
        have huc0 : BinarySymbols (unaryCounter n 0) (n + 1) := by
          simpa using unaryCounter_binarySymbols n 0
        obtain ⟨t_cu, bR_cu, ht_cu, scu⟩ := cleanAtU_execV hcu hw₀ hw₀_pos huc0 le_add_self
          hrev.1 (revApp tl (blanksV (bL₀ - 1 + 1 + 1))) bR_m
        rw [exits1_app] at scu
        obtain ⟨t_wl, bL', ht_wl, swl⟩ := wipeLeft_execV hwl.retarget htl (bL₀ - 1 + 1 + 1)
          (chainRight [w₀] 0 bR_cu)
        rw [exits3_zero] at swl
        refine ⟨t_cu + t_wl, bL', bR_cu, ?_, by simpa [anchorCfg] using run_comp scu swl⟩
        have hpre_p5 : (2 * m' + 7) + (lw₀ + 2) + (3 * n + 5) ≤ P5Step := by
          have hmn_S : 2 * m' + 3 * n ≤ 8 * S := by
            dsimp only [S]
            calc 2 * m' + 3 * n ≤ 2 * mrem₀ + 3 * n :=
                  add_le_r (mlL hm'_le)
              _ ≤ 8 * (mrem₀ + n + 2 * len rev + 6) := le_add_eq (b := (6 * mrem₀ + 5 * n + 16 * len rev + 48)) (by oring)
          dsimp only [P5Step]
          calc (2 * m' + 7) + (lw₀ + 2) + (3 * n + 5)
              = lw₀ + (2 * m' + 3 * n) + 14 := by oring
            _ ≤ (lw₀ + lw₀) + 8 * S + 50 :=
                add_le_add (add_le_add le_self_add hmn_S) (by norm_num)
            _ = 2 * lw₀ + 8 * S + 50 := by oring
        have hcu_S : 3 * ((n + 1) + 2 * len rev + 4) * ((n + 1) + 2 * len rev + 4) ≤ 3 * S * S := by
          rw [mul_assoc, mul_assoc]
          exact mlL (mul_sq_mono hM_u)
        have hwl_S : t_wl ≤ S * S := le_trans ht_wl (mul_sq_mono hM_tl)
        have hab_le : t_cu + t_wl ≤ 4 * S * S + 2 * lw₀ + 30 := by
          calc t_cu + t_wl
              ≤ (3 * ((n + 1) + 2 * len rev + 4) * ((n + 1) + 2 * len rev + 4) + lw₀ + 16) + S * S :=
                add_le_add ht_cu hwl_S
            _ ≤ (3 * S * S + lw₀ + 16) + S * S :=
                add_le_r (add_le_r (add_le_r hcu_S))
            _ ≤ 4 * S * S + 2 * lw₀ + 30 := by
                rw [show (3 * S * S + lw₀ + 16) + S * S = (4 * S * S + lw₀) + 16 by oring,
                    show 4 * S * S + 2 * lw₀ + 30 = (4 * S * S + lw₀) + (lw₀ + 30) by oring]
                exact add_le_add (le_refl _) (le_trans (by norm_num : (16 : V) ≤ 30) le_add_self)
        calc ((2 * m' + 7) + (lw₀ + 2) + (3 * n + 5)) + (t_cu + t_wl)
            ≤ P5Step + (4 * S * S + 2 * lw₀ + 30) := add_le_add hpre_p5 hab_le
          _ ≤ (P5Step + m' * P5Step) + (4 * S * S + 2 * lw₀ + 30) :=
              add_le_r le_self_add
          _ = (m' + 1) * P5Step + 4 * S * S + 2 * lw₀ + 30 := by oring
      rcases hsym with h1 | h2
      · -- `sym = 1` (end of `unary cur`):
        rw [h1] at s_pop ⊢
        have hif : (if (1 : V) = 2 then (2 : Fin 3) else 1) = 1 := by norm_num
        rw [hif, exits3_one] at s_pop
        obtain ⟨hcr_1, hmk_1⟩ := Installed.seq_split hc1 (by simp)
        obtain ⟨hm_1, h_ab1, h_ok1⟩ := Installed.seq2_split hmk_1 (by simp) (by simp)
        have s_cr := crossOneRight_two hcr_1 hw₀
          (revApp tl (blanksV (bL₀ - 1 + 1 + 1)))
          (chainRight [unaryCounter cur r_cnt] rev2 bR₀)
        rw [exits1_app] at s_cr
        rcases zero_or_succ r_cnt with rfl | ⟨r', rfl⟩
        · obtain rfl : cur = n := by simpa using hsum
          left
          have htok6 : label (π₂ (tokFrom (1 ∷ tl) (state 5 cur cur rev) (m' + 1))) ≠ 1 := by
            rw [tokFrom_succ_front]
            have hns : tokNextState 1 (state 5 cur cur rev) = state 6 0 0 0 := by
              simp [tokNextState, show (1 : V) ≠ 2 by norm_num]
            rw [hns, tokFrom_error]; norm_num
          have hmk := (markOneTwo_raw_execV hm_1 cur 0
            (revApp w₀ (0 ∷ revApp tl (blanksV (bL₀ - 1 + 1 + 1))))
            (rightEnd rev2 bR₀) (fstIdx_rightEnd rev2 bR₀)).1 rfl
          rw [exits2_zero, sndIdx_rightEnd, zero_adjoin_vecApp_eq_rightEnd] at hmk
          obtain ⟨t_ab, bL', bR', htot_le, sab⟩ := habort_r0 h_ab1 _
          refine ⟨htok6, ((2 * m' + 7) + (lw₀ + 2) + (3 * cur + 5)) + t_ab, bL', bR', htot_le, ?_⟩
          exact run_comp2 (run_comp (by simpa [anchorCfg, chainRight] using s_pop) s_cr) (by simpa [chainRight] using hmk) sab
        · right
          have hcur_lt : cur < n := by
            rw [← hsum]
            calc cur < cur + 1 := lt_add_one cur
              _ ≤ cur + 1 + r' := le_self_add
              _ = cur + (r' + 1) := by oring
          have htok_ok : tokFrom (1 ∷ tl) (state 5 n cur rev) (m' + 1) =
              tokFrom tl (state 1 n 0 ((cur + 3) ∷ rev)) m' := by
            rw [tokFrom_succ_front]
            simp [tokNextState, show (1 : V) ≠ 2 by norm_num, hcur_lt]
          have hmk := (markOneTwo_raw_execV hm_1 cur (r' + 1)
            (revApp w₀ (0 ∷ revApp tl (blanksV (bL₀ - 1 + 1 + 1))))
            (rightEnd rev2 bR₀) (fstIdx_rightEnd rev2 bR₀)).2 r' rfl
          rw [exits2_one] at hmk
          obtain ⟨hro_1, hr_o1⟩ := Installed.seq_split h_ok1 (by simp)
          obtain ⟨hcr_u1, hr_o2⟩ := Installed.seq_split hr_o1 (by simp)
          obtain ⟨hap_a, hr_o3⟩ := Installed.seq_split hr_o2 (by simp)
          obtain ⟨hap_b, hcl_2⟩ := Installed.seq_split hr_o3 (by simp)
          have huc' : BinarySymbols (unaryCounter (cur + 1) r') (n + 1) := by
            have hb := unaryCounter_binarySymbols (cur + 1) r'
            rwa [show (cur + 1) + r' + 1 = n + 1 by rw [← hsum]; oring] at hb
          obtain ⟨t_ro, ht_ro, s_ro⟩ := restoreOnes_raw_execV hro_1 huc'
            (revApp w₀ (0 ∷ revApp tl (blanksV (bL₀ - 1 + 1 + 1))))
            (rightEnd rev2 bR₀) (fstIdx_rightEnd rev2 bR₀)
          have hrep_eq : repeatCons 2 (n + 1) 0 = unaryCounter 0 n := by simp [unaryCounter]
          rw [exits1_app, sndIdx_rightEnd, zero_adjoin_vecApp_eq_rightEnd, hrep_eq] at s_ro
          have huc_n : BinarySymbols (unaryCounter 0 n) (n + 1) := by
            simpa using unaryCounter_binarySymbols 0 n
          obtain ⟨bR_u1, s_cru⟩ := crossRight_execV [unaryCounter 0 n] hcr_u1
            (validMid_singleton huc_n le_add_self)
            (revApp w₀ (0 ∷ revApp tl (blanksV (bL₀ - 1 + 1 + 1)))) rev2 _
          simp only [entry_of_pos (crossRight_len_pos (by simp : 0 < [unaryCounter 0 n].length)),
            exits1_app, midSteps, huc_n.1, add_zero] at s_cru
          have s_ap1 := appendRightBit_execV false hap_a hrev.1
            (fieldsLeft [unaryCounter 0 n]
              (revApp w₀ (0 ∷ revApp tl (blanksV (bL₀ - 1 + 1 + 1))))) bR_u1
          simp only [exits1_app, Bool.false_eq_true, ↓reduceIte] at s_ap1
          have hrev1 := binarySymbols_concat hrev.1 (Or.inl rfl)
          have s_ap2 := appendRightBit_execV false hap_b hrev1
            (fieldsLeft [unaryCounter 0 n]
              (revApp w₀ (0 ∷ revApp tl (blanksV (bL₀ - 1 + 1 + 1))))) (bR_u1 - 1)
          simp only [exits1_app, Bool.false_eq_true, ↓reduceIte] at s_ap2
          obtain ⟨bR', s_cl2⟩ := crossLeft_execV [w₀, unaryCounter 0 n] hcl_2.retarget
            (validMid_pair hw₀ hw₀_pos huc_n le_add_self)
            (revApp tl (blanksV (bL₀ - 1 + 1 + 1)))
            (concat (concat rev2 1) 1) (bR_u1 - 1 - 1)
          simp only [entry_of_pos (crossLeft_len_pos (by simp : 0 < [w₀, unaryCounter 0 n].length)),
            exits3_one, midSteps, hw₀.1, huc_n.1, add_zero] at s_cl2
          have h1_ne : cur + 3 ≠ 1 := ne_of_gt (lt_of_lt_of_le (by norm_num : (1 : V) < 3) le_add_self)
          have h2_ne : cur + 3 ≠ 2 := ne_of_gt (lt_of_lt_of_le (by norm_num : (2 : V) < 3) le_add_self)
          have hrev_new : RevEnc ((cur + 3) ∷ rev) (concat (concat rev2 1) 1) := by
            have hc := RevEnc_cons hrev (cur + 3)
            have hb0_eq : tokB0 (cur + 3) = 1 := by classical simp [tokB0, h1_ne]
            have hb1_eq : tokB1 (cur + 3) = 1 := by classical simp [tokB1, h2_ne]
            rwa [hb0_eq, hb1_eq] at hc
          refine ⟨cur, tl, m', concat (concat rev2 1) 1,
            ((2 * m' + 7) + (lw₀ + 2) + (3 * cur + 6) + t_ro + (n + 1 + 2) +
              (2 * (2 * len rev) + 5) + (2 * (2 * len rev + 1) + 5) +
              ((lw₀ + 2) + (n + 1 + 2))),
            bL₀ - 1 + 1 + 1, bR', hcur_lt, le_refl (m' + 1), htl, hrev_new, htok_ok, ?_, ?_⟩
          · rw [add_tsub_cancel_left, one_mul]
            have hlin : 2 * m' + 3 * cur + 5 * n + 8 * len rev ≤ 8 * S := by
              dsimp only [S]
              have hc_le : 3 * cur ≤ 3 * n := mlL hcur_le
              calc 2 * m' + 3 * cur + 5 * n + 8 * len rev
                  ≤ 2 * mrem₀ + 3 * n + 5 * n + 8 * len rev :=
                    add_le_r (add_le_add (add_le_add (mlL hm'_le) hc_le)
                      (le_refl _))
                _ = 2 * mrem₀ + 8 * n + 8 * len rev := by oring
                _ ≤ 8 * (mrem₀ + n + 2 * len rev + 6) := le_add_eq (b := (6 * mrem₀ + 8 * len rev + 48)) (by oring)
            dsimp only [P5Step]
            calc (2 * m' + 7) + (lw₀ + 2) + (3 * cur + 6) + t_ro + (n + 1 + 2) +
                  (2 * (2 * len rev) + 5) + (2 * (2 * len rev + 1) + 5) +
                  ((lw₀ + 2) + (n + 1 + 2))
                ≤ (2 * m' + 7) + (lw₀ + 2) + (3 * cur + 6) + (3 * (n + 1) + 3) + (n + 1 + 2) +
                    (2 * (2 * len rev) + 5) + (2 * (2 * len rev + 1) + 5) +
                    ((lw₀ + 2) + (n + 1 + 2)) :=
                  add_le_r (add_le_add (add_le_add (add_le_add
                    (add_le_l ht_ro)
                    (le_refl _)) (le_refl _)) (le_refl _))
              _ = 2 * lw₀ + (2 * m' + 3 * cur + 5 * n + 8 * len rev) + 41 := by oring
              _ ≤ 2 * lw₀ + 8 * S + 50 :=
                  add_le_add (add_le_l hlin) (by norm_num)
          · exact run_comp2 (run_comp2 (run_comp2 (run_comp
              (by simpa [anchorCfg, chainRight] using s_pop) s_cr) (by simpa [chainRight] using hmk) (by simpa [chainRight] using s_ro)) s_cru s_ap1) s_ap2 (by simpa [anchorCfg, fieldsLeft] using s_cl2)
      · -- `sym = 2` (continue `unary cur`):
        rw [h2] at s_pop ⊢
        have hif : (if (2 : V) = 2 then (2 : Fin 3) else 1) = 2 := by simp
        rw [hif, exits3_two] at s_pop
        obtain ⟨hcr_2, hmk_2⟩ := Installed.seq_split hc2 (by simp)
        obtain ⟨hm_2, h_ab2, h_cl2⟩ := Installed.seq2_split hmk_2 (by simp) (by simp)
        have s_cr := crossOneRight_two hcr_2 hw₀
          (revApp tl (blanksV (bL₀ - 1 + 1 + 1)))
          (chainRight [unaryCounter cur r_cnt] rev2 bR₀)
        rw [exits1_app] at s_cr
        rcases zero_or_succ r_cnt with rfl | ⟨r', rfl⟩
        · obtain rfl : cur = n := by simpa using hsum
          left
          have htok_ne : label (π₂ (tokFrom (2 ∷ tl) (state 5 cur cur rev) (m' + 1))) ≠ 1 := by
            rw [tokFrom_succ_front]
            have hns : tokNextState 2 (state 5 cur cur rev) = state 5 cur (cur + 1) rev := by
              simp [tokNextState]
            rw [hns]
            exact tokFrom_state5_ge_ne_one le_self_add
          have hmk := (markOneTwo_raw_execV hm_2 cur 0
            (revApp w₀ (0 ∷ revApp tl (blanksV (bL₀ - 1 + 1 + 1))))
            (rightEnd rev2 bR₀) (fstIdx_rightEnd rev2 bR₀)).1 rfl
          rw [exits2_zero, sndIdx_rightEnd, zero_adjoin_vecApp_eq_rightEnd] at hmk
          obtain ⟨t_ab, bL', bR', htot_le, sab⟩ := habort_r0 h_ab2 _
          refine ⟨htok_ne, ((2 * m' + 7) + (lw₀ + 2) + (3 * cur + 5)) + t_ab, bL', bR', htot_le, ?_⟩
          exact run_comp2 (run_comp (by simpa [anchorCfg, chainRight] using s_pop) s_cr) (by simpa [chainRight] using hmk) sab
        · have htok_step : tokFrom (2 ∷ tl) (state 5 n cur rev) (m' + 1) =
              tokFrom tl (state 5 n (cur + 1) rev) m' := by
            rw [tokFrom_succ_front]; simp [tokNextState]
          have hmk := (markOneTwo_raw_execV hm_2 cur (r' + 1)
            (revApp w₀ (0 ∷ revApp tl (blanksV (bL₀ - 1 + 1 + 1))))
            (rightEnd rev2 bR₀) (fstIdx_rightEnd rev2 bR₀)).2 r' rfl
          rw [exits2_one] at hmk
          have s_cl := crossOneLeft_two h_cl2.retarget hw₀
            (revApp tl (blanksV (bL₀ - 1 + 1 + 1)))
            (chainRight [unaryCounter (cur + 1) r'] rev2 bR₀)
          rw [exits3_two] at s_cl
          have s_iter : runP p (anchorCfg base (2 ∷ tl) bL₀ [w₀, unaryCounter cur (r' + 1)] rev2 bR₀)
              ((2 * m' + 7) + (lw₀ + 2) + (3 * cur + 6) + (lw₀ + 2)) =
              anchorCfg base tl (bL₀ - 1 + 1 + 1) [w₀, unaryCounter (cur + 1) r'] rev2 bR₀ := by
            exact run_comp2 (run_comp (by simpa [anchorCfg, chainRight] using s_pop) s_cr) (by simpa [chainRight] using hmk) (by simpa [anchorCfg, chainRight] using s_cl)
          have hiter_le : (2 * m' + 7) + (lw₀ + 2) + (3 * cur + 6) + (lw₀ + 2) ≤ P5Step := by
            have hlin : 2 * m' + 3 * cur ≤ 8 * S := by
              dsimp only [S]
              calc 2 * m' + 3 * cur ≤ 2 * mrem₀ + 3 * n :=
                    add_le_add (mlL hm'_le)
                      (mlL hcur_le)
                _ ≤ 8 * (mrem₀ + n + 2 * len rev + 6) := le_add_eq (b := (6 * mrem₀ + 5 * n + 16 * len rev + 48)) (by oring)
            dsimp only [P5Step]
            calc (2 * m' + 7) + (lw₀ + 2) + (3 * cur + 6) + (lw₀ + 2)
                = 2 * lw₀ + (2 * m' + 3 * cur) + 17 := by oring
              _ ≤ 2 * lw₀ + 8 * S + 50 :=
                  add_le_add (add_le_l hlin) (by norm_num)
          have hsum' : (cur + 1) + r' = n := by rw [← hsum]; oring
          rcases ih tl (cur + 1) r' (bL₀ - 1 + 1 + 1) bR₀ htl hm'_le hsum' with
            ⟨hne1, t', bL', bR', ht', hrun'⟩ |
            ⟨k, rem', mrem', rev2', t', bL', bR', hk_lt, hm'_pos, hbrem', hrev', htok', ht', hrun'⟩
          · left
            rw [htok_step]
            refine ⟨hne1, ((2 * m' + 7) + (lw₀ + 2) + (3 * cur + 6) + (lw₀ + 2)) + t',
              bL', bR', ?_, run_comp s_iter hrun'⟩
            rw [add_assoc (m' * P5Step), add_assoc (m' * P5Step)] at ht'
            rw [add_assoc ((m' + 1) * P5Step), add_assoc ((m' + 1) * P5Step)]
            exact scc_add_mul_step hiter_le ht'
          · right
            have hmrem'_le : mrem' ≤ m' := le_trans le_self_add hm'_pos
            obtain ⟨d, hd⟩ := le_iff_exists_add.mp hmrem'_le
            refine ⟨k, rem', mrem', rev2',
              ((2 * m' + 7) + (lw₀ + 2) + (3 * cur + 6) + (lw₀ + 2)) + t',
              bL', bR', hk_lt, le_trans hm'_pos le_self_add, hbrem', hrev',
              htok_step.trans htok', ?_, run_comp s_iter hrun'⟩
            rw [hd, add_tsub_cancel_left] at ht'
            rw [scc_sub_add_one hd]
            exact scc_add_one_mul hiter_le ht'
  exact hinv mrem₀ rem₀ 0 n bL bR hrem₀ (le_refl _) (zero_add n)

private theorem phase1Body_ind_definable
    (bLoop e0 e1 : Nat) (ep w₀ lw₀ n M₀ S PBStep : V) :
    Language.DefinablePred ℒₒᵣ fun mrem : V =>
      ∀ rem rev rev2 bL₀ bR₀ : V,
        BinarySymbols rem mrem → RevEnc rev rev2 → mrem + len rev ≤ M₀ →
        (label (π₂ (tokFrom rem (state 1 n 0 rev) mrem)) ≠ 1 ∧
          ∃ t bL' bR' : V,
            t ≤ (mrem + 1) * PBStep + 4 * S * S + 2 * lw₀ + 35 ∧
            ArithmeticExecution.run ep
              (anchorCfg bLoop rem bL₀ [w₀, unaryCounter 0 n] rev2 bR₀) t =
            anchorCfg e0 0 bL' [w₀] 0 bR') ∨
        (label (π₂ (tokFrom rem (state 1 n 0 rev) mrem)) = 1 ∧
          ∃ rev2' t bL' bR' : V,
            RevEnc (rightTape (π₂ (tokFrom rem (state 1 n 0 rev) mrem))) rev2' ∧
            len (rightTape (π₂ (tokFrom rem (state 1 n 0 rev) mrem))) ≤ M₀ ∧
            t ≤ (mrem + 1) * PBStep ∧
            ArithmeticExecution.run ep
              (anchorCfg bLoop rem bL₀ [w₀, unaryCounter 0 n] rev2 bR₀) t =
            anchorCfg e1 0 bL' [w₀, unaryCounter 0 n] rev2' bR') := by
  change DPred _; fast_pred

private theorem phase1Body_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed phase1Body p base exits)
    {rem₀ mrem₀ w₀ lw₀ n : V}
    (hrem₀ : BinarySymbols rem₀ mrem₀)
    (hw₀ : BinarySymbols w₀ lw₀) (hw₀_pos : 1 ≤ lw₀) (bL bR : V) :
    (label (π₂ (tokFrom rem₀ (state 1 n 0 0) mrem₀)) ≠ 1 ∧
      ∃ t bL' bR' : V,
        t ≤ (mrem₀ + 1) * (2 * lw₀ + 8 * (3 * mrem₀ + n + 6) + 50) +
          4 * (3 * mrem₀ + n + 6) * (3 * mrem₀ + n + 6) + 2 * lw₀ + 35 ∧
        runP p (anchorCfg base rem₀ bL [w₀, unaryCounter 0 n] 0 bR) t =
        anchorCfg (exits 0) 0 bL' [w₀] 0 bR') ∨
    (label (π₂ (tokFrom rem₀ (state 1 n 0 0) mrem₀)) = 1 ∧
      ∃ rev2' t bL' bR' : V,
        RevEnc (rightTape (π₂ (tokFrom rem₀ (state 1 n 0 0) mrem₀))) rev2' ∧
        len (rightTape (π₂ (tokFrom rem₀ (state 1 n 0 0) mrem₀))) ≤ mrem₀ ∧
        t ≤ (mrem₀ + 1) * (2 * lw₀ + 8 * (3 * mrem₀ + n + 6) + 50) ∧
        runP p (anchorCfg base rem₀ bL [w₀, unaryCounter 0 n] 0 bR) t =
        anchorCfg (exits 1) 0 bL' [w₀, unaryCounter 0 n] rev2' bR') := by
  let S := 3 * mrem₀ + n + 6
  let PBStep := 2 * lw₀ + 8 * S + 50
  have huc_n : BinarySymbols (unaryCounter 0 n) (n + 1) := by
    simpa using unaryCounter_binarySymbols 0 n
  obtain ⟨hpop1, hg1, hbr_f, hbr_t⟩ := Installed.seq3_split
    (Installed.loop2_body (by simp) h) (by simp) (by simp) (by simp)
  have hinv : ∀ mrem : V, ∀ rem rev rev2 bL₀ bR₀ : V,
      BinarySymbols rem mrem → RevEnc rev rev2 → mrem + len rev ≤ mrem₀ →
      (label (π₂ (tokFrom rem (state 1 n 0 rev) mrem)) ≠ 1 ∧
        ∃ t bL' bR' : V,
          t ≤ (mrem + 1) * PBStep + 4 * S * S + 2 * lw₀ + 35 ∧
          runP p (anchorCfg base rem bL₀ [w₀, unaryCounter 0 n] rev2 bR₀) t =
          anchorCfg (exits 0) 0 bL' [w₀] 0 bR') ∨
      (label (π₂ (tokFrom rem (state 1 n 0 rev) mrem)) = 1 ∧
        ∃ rev2' t bL' bR' : V,
          RevEnc (rightTape (π₂ (tokFrom rem (state 1 n 0 rev) mrem))) rev2' ∧
          len (rightTape (π₂ (tokFrom rem (state 1 n 0 rev) mrem))) ≤ mrem₀ ∧
          t ≤ (mrem + 1) * PBStep ∧
          runP p (anchorCfg base rem bL₀ [w₀, unaryCounter 0 n] rev2 bR₀) t =
          anchorCfg (exits 1) 0 bL' [w₀, unaryCounter 0 n] rev2' bR') := by
    intro mrem
    induction mrem using peano_strong_induction
    · exact phase1Body_ind_definable base (exits 0) (exits 1) _ w₀ lw₀ n mrem₀ S PBStep
    case ind mrem ih =>
      intro rem rev rev2 bL₀ bR₀ hrem hrev hsum
      have hmrem_le : mrem ≤ mrem₀ := le_trans le_self_add hsum
      have hlrev_le : len rev ≤ mrem₀ := le_trans le_add_self hsum
      rcases zero_or_succ mrem with rfl | ⟨m₁, rfl⟩
      · obtain rfl : rem = 0 := (binarySymbols_zero rem).mp hrem
        right
        have s1 := popLeftBit_nil_execV hpop1 bL₀ (chainRight [w₀, unaryCounter 0 n] rev2 bR₀)
        rw [exits3_zero] at s1
        have s2 := gotoExit_execV 1 hg1 (blanksV (bL₀ - 1 + 1)) 0
          (chainRight [w₀, unaryCounter 0 n] rev2 bR₀) (by norm_num)
        rw [exits3_one] at s2
        refine ⟨by simp, rev2, 5 + 1, bL₀ - 1 + 1, bR₀, by simpa using hrev,
          by simpa using hlrev_le, ?_, by simpa [anchorCfg] using run_comp s1 s2⟩
        dsimp only [PBStep]
        calc (5 + 1 : V) ≤ 50 := by norm_num
          _ ≤ (2 * lw₀ + 8 * S) + 50 := le_add_self
          _ = (0 + 1) * (2 * lw₀ + 8 * S + 50) := by oring
      · obtain ⟨b1, hb1_2, rem₁, rfl, hrem₁⟩ := (binarySymbols_succ rem m₁).mp hrem
        have hsym₁ : b1 + 1 = 1 ∨ b1 + 1 = 2 := by
          rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb1_2) with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr one_add_one_eq_two
        have hm₁_le : m₁ ≤ mrem₀ := le_trans le_self_add hmrem_le
        -- Helper to finish any valid token transition `(m₁ + 1) → mrem'`:
        have finish_tok : ∀ {u₀ tok rem' mrem' rev2' s_rnd bL_r bR_r : V},
            mrem' + 2 ≤ m₁ + 1 →
            BinarySymbols rem' mrem' →
            RevEnc (tok ∷ rev) rev2' →
            tokFrom u₀ (state 1 n 0 rev) (m₁ + 1) =
              tokFrom rem' (state 1 n 0 (tok ∷ rev)) mrem' →
            runP p (anchorCfg base u₀ bL₀ [w₀, unaryCounter 0 n] rev2 bR₀) s_rnd =
              anchorCfg base rem' bL_r [w₀, unaryCounter 0 n] rev2' bR_r →
            s_rnd ≤ (m₁ + 1 - mrem') * PBStep →
            (label (π₂ (tokFrom u₀ (state 1 n 0 rev) (m₁ + 1))) ≠ 1 ∧
              ∃ t bL' bR' : V,
                t ≤ (m₁ + 1 + 1) * PBStep + 4 * S * S + 2 * lw₀ + 35 ∧
                runP p (anchorCfg base u₀ bL₀ [w₀, unaryCounter 0 n] rev2 bR₀) t =
                anchorCfg (exits 0) 0 bL' [w₀] 0 bR') ∨
            (label (π₂ (tokFrom u₀ (state 1 n 0 rev) (m₁ + 1))) = 1 ∧
              ∃ rev2_f t bL' bR' : V,
                RevEnc (rightTape (π₂ (tokFrom u₀ (state 1 n 0 rev) (m₁ + 1)))) rev2_f ∧
                len (rightTape (π₂ (tokFrom u₀ (state 1 n 0 rev) (m₁ + 1)))) ≤ mrem₀ ∧
                t ≤ (m₁ + 1 + 1) * PBStep ∧
                runP p (anchorCfg base u₀ bL₀ [w₀, unaryCounter 0 n] rev2 bR₀) t =
                anchorCfg (exits 1) 0 bL' [w₀, unaryCounter 0 n] rev2_f bR') := by
          intro u₀ tok rem' mrem' rev2' s_rnd bL_r bR_r hm2 hbrem' hrev' htok_eq hrun_rnd hs_rnd
          have hm_lt : mrem' < m₁ + 1 := by
            calc mrem' < mrem' + 1 := lt_add_one _
              _ ≤ mrem' + 1 + 1 := le_self_add
              _ = mrem' + 2 := by oring
              _ ≤ m₁ + 1 := hm2
          have hsum' : mrem' + len (tok ∷ rev) ≤ mrem₀ := by
            rw [len_adjoin]
            calc mrem' + (len rev + 1) = (mrem' + 1) + len rev := by oring
              _ ≤ (mrem' + 2) + len rev :=
                  add_le_add (by rw [show mrem' + 2 = (mrem' + 1) + 1 by oring]; exact le_self_add)
                    (le_refl _)
              _ ≤ (m₁ + 1) + len rev := add_le_r hm2
              _ ≤ mrem₀ := hsum
          obtain ⟨d, hd⟩ := le_iff_exists_add.mp hm_lt.le
          have hsub : m₁ + 1 - mrem' = d := by rw [hd, add_tsub_cancel_left]
          rw [hsub] at hs_rnd
          rcases ih mrem' hm_lt rem' (tok ∷ rev) rev2' bL_r bR_r hbrem' hrev' hsum' with
            ⟨hne1, t', bL', bR', ht', hrun'⟩ |
            ⟨heq1, rev2_f, t', bL', bR', hrev_f, hlen_f, ht', hrun'⟩
          · left
            rw [htok_eq]
            refine ⟨hne1, s_rnd + t', bL', bR', ?_, run_comp hrun_rnd hrun'⟩
            calc s_rnd + t'
                ≤ d * PBStep + ((mrem' + 1) * PBStep + 4 * S * S + 2 * lw₀ + 35) :=
                  add_le_add hs_rnd ht'
              _ = (mrem' + d + 1) * PBStep + 4 * S * S + 2 * lw₀ + 35 := by oring
              _ = (m₁ + 1 + 1) * PBStep + 4 * S * S + 2 * lw₀ + 35 := by rw [← hd]
          · right
            rw [htok_eq]
            refine ⟨heq1, rev2_f, s_rnd + t', bL', bR', hrev_f, hlen_f, ?_,
              run_comp hrun_rnd hrun'⟩
            calc s_rnd + t'
                ≤ d * PBStep + (mrem' + 1) * PBStep := add_le_add hs_rnd ht'
              _ = (mrem' + d + 1) * PBStep := by oring
              _ = (m₁ + 1 + 1) * PBStep := by rw [← hd]
        -- Helper for `abortTokWithU` after up to 3 pops:
        have abort_from : ∀ {bAb : Nat} {u₀ u_ab mu_ab s_pre bL_a : V},
            Installed (abortTokWithU.retarget (fun _ => (0 : Fin 3))) p bAb
              (exits3 (exits 0) (exits 1) base) →
            BinarySymbols u_ab mu_ab →
            mu_ab ≤ mrem₀ →
            s_pre ≤ PBStep →
            runP p (anchorCfg base u₀ bL₀ [w₀, unaryCounter 0 n] rev2 bR₀) s_pre =
              anchorCfg bAb u_ab bL_a [w₀, unaryCounter 0 n] rev2 bR₀ →
            ∃ t bL' bR' : V,
              t ≤ (m₁ + 1 + 1) * PBStep + 4 * S * S + 2 * lw₀ + 35 ∧
              runP p (anchorCfg base u₀ bL₀ [w₀, unaryCounter 0 n] rev2 bR₀) t =
              anchorCfg (exits 0) 0 bL' [w₀] 0 bR' := by
          intro bAb u₀ u_ab mu_ab s_pre bL_a hab hu_ab hmu_ab hs_pre hrun_pre
          obtain ⟨t_ab, bL', bR', ht_ab, s_ab⟩ := abortTokWithU_execV hab.retarget
            hu_ab hw₀ hw₀_pos huc_n le_add_self hrev.1 bL_a bR₀
          rw [exits3_zero] at s_ab
          refine ⟨s_pre + t_ab, bL', bR', ?_, run_comp hrun_pre s_ab⟩
          have hM_le : mu_ab + (n + 1) + 2 * len rev + 4 ≤ S := by
            dsimp only [S]
            calc mu_ab + (n + 1) + 2 * len rev + 4
                ≤ mrem₀ + (n + 1) + 2 * mrem₀ + 4 :=
                  add_le_r (add_le_add (add_le_r hmu_ab)
                    (mlL hlrev_le))
              _ = 3 * mrem₀ + n + 5 := by oring
              _ ≤ 3 * mrem₀ + n + 6 := add_le_l (by norm_num)
          have hsq : 4 * (mu_ab + (n + 1) + 2 * len rev + 4) *
              (mu_ab + (n + 1) + 2 * len rev + 4) ≤ 4 * S * S := by
            rw [mul_assoc, mul_assoc]
            exact mlL (mul_sq_mono hM_le)
          calc s_pre + t_ab
              ≤ PBStep + (4 * (mu_ab + (n + 1) + 2 * len rev + 4) *
                  (mu_ab + (n + 1) + 2 * len rev + 4) + 2 * lw₀ + 20) :=
                add_le_add hs_pre ht_ab
            _ ≤ (PBStep + (m₁ + 1) * PBStep) + (4 * S * S + 2 * lw₀ + 35) :=
                add_le_add le_self_add (add_le_add (add_le_r hsq) (by norm_num))
            _ = (m₁ + 1 + 1) * PBStep + 4 * S * S + 2 * lw₀ + 35 := by oring
        -- Helper bound for 2 pops + `emitTok2`:
        have hpop2_em_le : ∀ {k₁ k₂ t_em : V}, k₁ ≤ mrem₀ → k₂ ≤ mrem₀ →
            t_em ≤ 2 * lw₀ + 2 * (n + 1) + 4 * (2 * len rev) + 20 →
            ((2 * k₁ + 7) + (2 * k₂ + 7)) + t_em ≤ 2 * PBStep := by
          intro k₁ k₂ t_em hk₁ hk₂ htem
          have hp12 : (2 * k₁ + 7) + (2 * k₂ + 7) ≤ PBStep := by
            have hks : 2 * k₁ + 2 * k₂ ≤ 8 * S := by
              dsimp only [S]
              calc 2 * k₁ + 2 * k₂ ≤ 2 * mrem₀ + 2 * mrem₀ :=
                    add_le_add (mlL hk₁) (mlL hk₂)
                _ ≤ 8 * (3 * mrem₀ + n + 6) := le_add_eq (b := (20 * mrem₀ + 8 * n + 48)) (by oring)
            dsimp only [PBStep]
            calc (2 * k₁ + 7) + (2 * k₂ + 7) = (2 * k₁ + 2 * k₂) + 14 := by oring
              _ ≤ 8 * S + 50 := add_le_add hks (by norm_num)
              _ ≤ 2 * lw₀ + (8 * S + 50) := le_add_self
              _ = 2 * lw₀ + 8 * S + 50 := by oring
          have hem_le : t_em ≤ PBStep := by
            have hnr : 2 * n + 8 * len rev ≤ 8 * S := by
              dsimp only [S]
              calc 2 * n + 8 * len rev ≤ 2 * n + 8 * mrem₀ :=
                    add_le_l (mlL hlrev_le)
                _ ≤ 8 * (3 * mrem₀ + n + 6) := le_add_eq (b := (16 * mrem₀ + 6 * n + 48)) (by oring)
            dsimp only [PBStep]
            calc t_em ≤ 2 * lw₀ + 2 * (n + 1) + 4 * (2 * len rev) + 20 := htem
              _ = 2 * lw₀ + (2 * n + 8 * len rev) + 22 := by oring
              _ ≤ 2 * lw₀ + 8 * S + 50 :=
                  add_le_add (add_le_l hnr) (by norm_num)
          calc ((2 * k₁ + 7) + (2 * k₂ + 7)) + t_em
              ≤ PBStep + PBStep := add_le_add hp12 hem_le
            _ = 2 * PBStep := by oring
        have s_pop1 := popLeftBit_cons_execV hpop1 hsym₁ hrem₁ bL₀
          (chainRight [w₀, unaryCounter 0 n] rev2 bR₀)
        rcases hsym₁ with h1 | h2
        · -- First bit `1` (`state 2`):
          rw [h1] at s_pop1 ⊢
          rw [hif1_V, exits3_one] at s_pop1
          obtain ⟨hpop2, hab2, hem_ff, hem_ft⟩ :=
            Installed.seq3_split hbr_f (by simp) (by simp) (by simp)
          rcases zero_or_succ m₁ with rfl | ⟨m₂, rfl⟩
          · obtain rfl : rem₁ = 0 := (binarySymbols_zero rem₁).mp hrem₁
            left
            have hne : label (π₂ (tokFrom (1 ∷ 0) (state 1 n 0 rev) (0 + 1))) ≠ 1 := by
              rw [tokFrom_succ_front]
              simp [tokNextState, show (1 : V) ≠ 2 by norm_num]
            have s_pop2 := popLeftBit_nil_execV hpop2 (bL₀ - 1 + 1 + 1)
              (chainRight [w₀, unaryCounter 0 n] rev2 bR₀)
            rw [exits3_zero] at s_pop2
            have hs12 : (2 * 0 + 7 : V) + 5 ≤ PBStep :=
              le_trans (by norm_num) (le_add_self : (50 : V) ≤ PBStep)
            refine ⟨hne, abort_from hab2 (by simp : BinarySymbols (0 : V) 0)
              z0 hs12
              (run_comp (by simpa [anchorCfg] using s_pop1)
                (by simpa [anchorCfg] using s_pop2))⟩
          · obtain ⟨b2, hb2_2, rem₂, rfl, hrem₂⟩ := (binarySymbols_succ rem₁ m₂).mp hrem₁
            have hsym₂ : b2 + 1 = 1 ∨ b2 + 1 = 2 := by
              rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb2_2) with rfl | rfl
              · exact Or.inl (by simp)
              · exact Or.inr one_add_one_eq_two
            have hm₂_le : m₂ ≤ mrem₀ := le_trans le_self_add hm₁_le
            have s_pop2 := popLeftBit_cons_execV hpop2 hsym₂ hrem₂ (bL₀ - 1 + 1 + 1)
              (chainRight [w₀, unaryCounter 0 n] rev2 bR₀)

            rcases hsym₂ with h2_1 | h2_2
            · -- `[1, 1]` (`.falsum`, `tok = 0`):
              rw [h2_1] at s_pop1 s_pop2 ⊢
              rw [hif1_V, exits3_one] at s_pop2
              obtain ⟨t_em, bR_e, ht_em, s_em⟩ := emitTok2_execV false false hem_ff.retarget
                hw₀ hw₀_pos huc_n le_add_self hrev.1 rem₂ (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) bR₀
              simp only [exits3_two, Bool.false_eq_true, ↓reduceIte] at s_em
              have htok_eq : tokFrom (1 ∷ 1 ∷ rem₂) (state 1 n 0 rev) (m₂ + 1 + 1) =
                  tokFrom rem₂ (state 1 n 0 (0 ∷ rev)) m₂ := by
                rw [tokFrom_succ_front, tokFrom_succ_front]
                simp [tokNextState, show (1 : V) ≠ 2 by norm_num]
              have hrev_new : RevEnc (0 ∷ rev) (concat (concat rev2 1) 1) := by
                have hc := RevEnc_cons hrev 0
                have hb0_eq : tokB0 (0 : V) = 1 := by classical simp [tokB0]
                have hb1_eq : tokB1 (0 : V) = 1 := by classical simp [tokB1]
                rwa [hb0_eq, hb1_eq] at hc
              exact finish_tok (by rw [show m₂ + 2 = m₂ + 1 + 1 by oring]) hrem₂ hrev_new htok_eq
                (run_comp2 (by simpa [anchorCfg] using s_pop1) (by simpa [anchorCfg] using s_pop2) s_em)
                (by rw [scc_add_two_sub]; exact hpop2_em_le hm₁_le hm₂_le ht_em)
            · -- `[1, 2]` (`.neg`, `tok = 1`):
              rw [h2_2] at s_pop1 s_pop2 ⊢
              rw [hif2_V, exits3_two] at s_pop2
              obtain ⟨t_em, bR_e, ht_em, s_em⟩ := emitTok2_execV false true hem_ft.retarget
                hw₀ hw₀_pos huc_n le_add_self hrev.1 rem₂ (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) bR₀
              simp only [exits3_two, Bool.false_eq_true, ↓reduceIte] at s_em
              have htok_eq : tokFrom (1 ∷ 2 ∷ rem₂) (state 1 n 0 rev) (m₂ + 1 + 1) =
                  tokFrom rem₂ (state 1 n 0 (1 ∷ rev)) m₂ := by
                rw [tokFrom_succ_front, tokFrom_succ_front]
                simp [tokNextState, show (1 : V) ≠ 2 by norm_num]
              have hrev_new : RevEnc (1 ∷ rev) (concat (concat rev2 1) 2) := by
                have hc := RevEnc_cons hrev 1
                have hb0_eq : tokB0 (1 : V) = 2 := by classical simp [tokB0]
                have hb1_eq : tokB1 (1 : V) = 1 := by
                  classical simp [tokB1, show (1 : V) ≠ 2 by norm_num]
                rwa [hb0_eq, hb1_eq] at hc
              exact finish_tok (by rw [show m₂ + 2 = m₂ + 1 + 1 by oring]) hrem₂ hrev_new htok_eq
                (run_comp2 (by simpa [anchorCfg] using s_pop1) (by simpa [anchorCfg] using s_pop2) s_em)
                (by rw [scc_add_two_sub]; exact hpop2_em_le hm₁_le hm₂_le ht_em)
        · -- First bit `2` (`state 3`):
          rw [h2] at s_pop1 ⊢
          rw [hif2_V, exits3_two] at s_pop1
          obtain ⟨hpop2, hab2, hem_tf, hseq3⟩ :=
            Installed.seq3_split hbr_t (by simp) (by simp) (by simp)
          rcases zero_or_succ m₁ with rfl | ⟨m₂, rfl⟩
          · obtain rfl : rem₁ = 0 := (binarySymbols_zero rem₁).mp hrem₁
            left
            have hne : label (π₂ (tokFrom (2 ∷ 0) (state 1 n 0 rev) (0 + 1))) ≠ 1 := by
              rw [tokFrom_succ_front]
              simp [tokNextState]
            have s_pop2 := popLeftBit_nil_execV hpop2 (bL₀ - 1 + 1 + 1)
              (chainRight [w₀, unaryCounter 0 n] rev2 bR₀)
            rw [exits3_zero] at s_pop2
            have hs12 : (2 * 0 + 7 : V) + 5 ≤ PBStep :=
              le_trans (by norm_num) (le_add_self : (50 : V) ≤ PBStep)
            refine ⟨hne, abort_from hab2 (by simp : BinarySymbols (0 : V) 0)
              z0 hs12
              (run_comp (by simpa [anchorCfg] using s_pop1)
                (by simpa [anchorCfg] using s_pop2))⟩
          · obtain ⟨b2, hb2_2, rem₂, rfl, hrem₂⟩ := (binarySymbols_succ rem₁ m₂).mp hrem₁
            have hsym₂ : b2 + 1 = 1 ∨ b2 + 1 = 2 := by
              rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb2_2) with rfl | rfl
              · exact Or.inl (by simp)
              · exact Or.inr one_add_one_eq_two
            have hm₂_le : m₂ ≤ mrem₀ := le_trans le_self_add hm₁_le
            have s_pop2 := popLeftBit_cons_execV hpop2 hsym₂ hrem₂ (bL₀ - 1 + 1 + 1)
              (chainRight [w₀, unaryCounter 0 n] rev2 bR₀)
            rcases hsym₂ with h2_1 | h2_2
            · -- `[2, 1]` (`.conj`, `tok = 2`):
              rw [h2_1] at s_pop1 s_pop2 ⊢
              rw [hif1_V, exits3_one] at s_pop2
              obtain ⟨t_em, bR_e, ht_em, s_em⟩ := emitTok2_execV true false hem_tf.retarget
                hw₀ hw₀_pos huc_n le_add_self hrev.1 rem₂ (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) bR₀
              simp only [exits3_two, Bool.false_eq_true, ↓reduceIte] at s_em
              have htok_eq : tokFrom (2 ∷ 1 ∷ rem₂) (state 1 n 0 rev) (m₂ + 1 + 1) =
                  tokFrom rem₂ (state 1 n 0 (2 ∷ rev)) m₂ := by
                rw [tokFrom_succ_front, tokFrom_succ_front]
                simp [tokNextState, show (1 : V) ≠ 2 by norm_num]
              have hrev_new : RevEnc (2 ∷ rev) (concat (concat rev2 2) 1) := by
                have hc := RevEnc_cons hrev 2
                have hb0_eq : tokB0 (2 : V) = 1 := by
                  classical simp [tokB0, show (2 : V) ≠ 1 by norm_num]
                have hb1_eq : tokB1 (2 : V) = 2 := by classical simp [tokB1]
                rwa [hb0_eq, hb1_eq] at hc
              exact finish_tok (by rw [show m₂ + 2 = m₂ + 1 + 1 by oring]) hrem₂ hrev_new htok_eq
                (run_comp2 (by simpa [anchorCfg] using s_pop1) (by simpa [anchorCfg] using s_pop2) s_em)
                (by rw [scc_add_two_sub]; exact hpop2_em_le hm₁_le hm₂_le ht_em)
            · -- `[2, 2, ...]` (`state 4`):
              rw [h2_2] at s_pop1 s_pop2 ⊢
              rw [hif2_V, exits3_two] at s_pop2
              obtain ⟨hpop3, hab3_0, hab3_1, hp5_seq⟩ :=
                Installed.seq3_split hseq3 (by simp) (by simp) (by simp)
              rcases zero_or_succ m₂ with rfl | ⟨m₃, rfl⟩
              · obtain rfl : rem₂ = 0 := (binarySymbols_zero rem₂).mp hrem₂
                left
                have hne : label (π₂ (tokFrom (2 ∷ 2 ∷ 0) (state 1 n 0 rev) (0 + 1 + 1))) ≠ 1 := by
                  rw [tokFrom_succ_front, tokFrom_succ_front]
                  simp [tokNextState]
                have s_pop3 := popLeftBit_nil_execV hpop3 (bL₀ - 1 + 1 + 1 - 1 + 1 + 1)
                  (chainRight [w₀, unaryCounter 0 n] rev2 bR₀)
                rw [exits3_zero] at s_pop3
                have hs123 : ((2 * (0 + 1) + 7 : V) + (2 * 0 + 7)) + 5 ≤ PBStep :=
                  le_trans (by norm_num) (le_add_self : (50 : V) ≤ PBStep)
                refine ⟨hne, abort_from hab3_0 (by simp : BinarySymbols (0 : V) 0)
                  z0 hs123
                  (run_comp2 (by simpa [anchorCfg] using s_pop1) (by simpa [anchorCfg] using s_pop2) (by simpa [anchorCfg] using s_pop3))⟩
              · obtain ⟨b3, hb3_2, rem₃, rfl, hrem₃⟩ := (binarySymbols_succ rem₂ m₃).mp hrem₂
                have hsym₃ : b3 + 1 = 1 ∨ b3 + 1 = 2 := by
                  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb3_2) with rfl | rfl
                  · exact Or.inl (by simp)
                  · exact Or.inr one_add_one_eq_two
                have hm₃_le : m₃ ≤ mrem₀ := le_trans le_self_add hm₂_le
                have s_pop3 := popLeftBit_cons_execV hpop3 hsym₃ hrem₃
                  (bL₀ - 1 + 1 + 1 - 1 + 1 + 1)
                  (chainRight [w₀, unaryCounter 0 n] rev2 bR₀)
                have hs_pops3 : ((2 * (m₃ + 1 + 1) + 7) + (2 * (m₃ + 1) + 7)) +
                    (2 * m₃ + 7) + 1 ≤ PBStep := by
                  have h6 : 6 * m₃ + 6 ≤ 8 * S := by
                    dsimp only [S]
                    calc 6 * m₃ + 6 ≤ 6 * mrem₀ + 6 :=
                          add_le_r (mlL hm₃_le)
                      _ ≤ 8 * (3 * mrem₀ + n + 6) := le_add_eq (b := (18 * mrem₀ + 8 * n + 42)) (by oring)
                  dsimp only [PBStep]
                  calc ((2 * (m₃ + 1 + 1) + 7) + (2 * (m₃ + 1) + 7)) + (2 * m₃ + 7) + 1
                      = (6 * m₃ + 6) + 22 := by oring
                    _ ≤ 8 * S + 50 := add_le_add h6 (by norm_num)
                    _ ≤ 2 * lw₀ + (8 * S + 50) := le_add_self
                    _ = 2 * lw₀ + 8 * S + 50 := by oring
                rcases hsym₃ with h3_1 | h3_2
                · -- `[2, 2, 1, ...]` (malformed: `state 6 0 0 0`):
                  rw [h3_1] at s_pop1 s_pop2 s_pop3 ⊢
                  left
                  have hif3 : (if (1 : V) = 2 then (2 : Fin 3) else 1) = 1 := by norm_num
                  rw [hif3, exits3_one] at s_pop3
                  have hne : label (π₂ (tokFrom (2 ∷ 2 ∷ 1 ∷ rem₃) (state 1 n 0 rev)
                      (m₃ + 1 + 1 + 1))) ≠ 1 := by
                    rw [tokFrom_succ_front, tokFrom_succ_front, tokFrom_succ_front]
                    have hns : tokNextState 1 (tokNextState 2 (tokNextState 2 (state 1 n 0 rev))) =
                        state 6 0 0 0 := by
                      simp [tokNextState, show (1 : V) ≠ 2 by norm_num]
                    rw [hns, tokFrom_error]; norm_num
                  refine ⟨hne, abort_from hab3_1 hrem₃ hm₃_le
                    (le_trans le_self_add hs_pops3)
                    (run_comp2 (by simpa [anchorCfg] using s_pop1) (by simpa [anchorCfg] using s_pop2) (by simpa [anchorCfg] using s_pop3))⟩
                · -- `[2, 2, 2, ...]` (`phase5Var`):
                  rw [h3_2] at s_pop1 s_pop2 s_pop3 ⊢
                  have hif3 : (if (2 : V) = 2 then (2 : Fin 3) else 1) = 2 := by simp
                  rw [hif3, exits3_two] at s_pop3
                  obtain ⟨hp5, hg_p5_0, hg_p5_2⟩ :=
                    Installed.seq2_split hp5_seq (by simp) (by simp)
                  have htok3 : tokFrom (2 ∷ 2 ∷ 2 ∷ rem₃) (state 1 n 0 rev) (m₃ + 1 + 1 + 1) =
                      tokFrom rem₃ (state 5 n 0 rev) m₃ := by
                    rw [tokFrom_succ_front, tokFrom_succ_front, tokFrom_succ_front]
                    simp [tokNextState]
                  have hS₃_le : m₃ + n + 2 * len rev + 6 ≤ S := by
                    dsimp only [S]
                    calc m₃ + n + 2 * len rev + 6
                        ≤ mrem₀ + n + 2 * mrem₀ + 6 :=
                          add_le_r (add_le_add (add_le_r hm₃_le)
                            (mlL hlrev_le))
                      _ = 3 * mrem₀ + n + 6 := by oring
                  have hP5_le : 2 * lw₀ + 8 * (m₃ + n + 2 * len rev + 6) + 50 ≤ PBStep :=
                    add_le_add (add_le_l (mlL hS₃_le))
                      (le_refl 50)
                  rcases phase5Var_execV hp5 hrem₃ hw₀ hw₀_pos hrev
                      (bL₀ - 1 + 1 + 1 - 1 + 1 + 1 - 1 + 1 + 1) bR₀ with
                    ⟨hne1, t_p5, bL', bR', ht_p5, s_p5⟩ |
                    ⟨k, rem', mrem', rev2', t_p5, bL_p5, bR_p5,
                      _, hm'_pos, hbrem', hrev', htok_p5, ht_p5, s_p5⟩
                  · left
                    rw [htok3]
                    rw [exits2_zero] at s_p5
                    have sg0 := gotoExit_execV 0 hg_p5_0 (blanksV bL') 0
                      (chainRight [w₀] 0 bR') (by norm_num)
                    rw [exits3_zero] at sg0
                    refine ⟨hne1,
                      (((2 * (m₃ + 1 + 1) + 7) + (2 * (m₃ + 1) + 7)) + (2 * m₃ + 7)) + t_p5 + 1,
                      bL', bR', ?_,
                      run_comp2 (run_comp (run_comp
                        (by simpa [anchorCfg] using s_pop1)
                        (by simpa [anchorCfg] using s_pop2))
                        (by simpa [anchorCfg] using s_pop3)) s_p5 (by simpa [anchorCfg] using sg0)⟩
                    have hsq₃ : 4 * (m₃ + n + 2 * len rev + 6) * (m₃ + n + 2 * len rev + 6) ≤
                        4 * S * S := by
                      rw [mul_assoc, mul_assoc]
                      exact mlL (mul_sq_mono hS₃_le)
                    have htp5_le : t_p5 ≤ m₃ * PBStep + 4 * S * S + 2 * lw₀ + 30 :=
                      le_trans ht_p5 (add_le_r (add_le_add (add_le_add
                        (mul_le_mul (le_refl m₃) hP5_le z0 z0)
                        hsq₃) (le_refl _)))
                    calc (((2 * (m₃ + 1 + 1) + 7) + (2 * (m₃ + 1) + 7)) + (2 * m₃ + 7)) + t_p5 + 1
                        = (((2 * (m₃ + 1 + 1) + 7) + (2 * (m₃ + 1) + 7)) + (2 * m₃ + 7) + 1) + t_p5 := by oring
                      _ ≤ PBStep + (m₃ * PBStep + 4 * S * S + 2 * lw₀ + 30) :=
                          add_le_add hs_pops3 htp5_le
                      _ ≤ (PBStep + (m₃ + 3) * PBStep) + 4 * S * S + 2 * lw₀ + 35 := by
                          have hm_mul : m₃ * PBStep ≤ (m₃ + 3) * PBStep :=
                            mul_le_mul le_self_add (le_refl _) z0 z0
                          rw [show PBStep + (m₃ * PBStep + 4 * S * S + 2 * lw₀ + 30) =
                                (PBStep + m₃ * PBStep) + (4 * S * S + 2 * lw₀) + 30 by oring,
                              show (PBStep + (m₃ + 3) * PBStep) + 4 * S * S + 2 * lw₀ + 35 =
                                (PBStep + (m₃ + 3) * PBStep) + (4 * S * S + 2 * lw₀) + 35 by oring]
                          exact add_le_add (add_le_r (add_le_l hm_mul))
                            (by norm_num)
                      _ = (m₃ + 1 + 1 + 1 + 1) * PBStep + 4 * S * S + 2 * lw₀ + 35 := by oring
                  · rw [exits2_one] at s_p5
                    have sg2 := gotoExit_execV 2 hg_p5_2 (revApp rem' (blanksV bL_p5)) 0
                      (chainRight [w₀, unaryCounter 0 n] rev2' bR_p5) (by norm_num)
                    rw [exits3_two] at sg2
                    have hm2_le : mrem' + 2 ≤ m₃ + 1 + 1 + 1 := by
                      calc mrem' + 2 = (mrem' + 1) + 1 := by oring
                        _ ≤ m₃ + 1 := add_le_add hm'_pos (le_refl 1)
                        _ ≤ m₃ + 1 + 1 + 1 := le_add_eq (b := 2) (by oring)
                    have hm'_le3 : mrem' ≤ m₃ := le_trans le_self_add hm'_pos
                    obtain ⟨d₃, hd₃⟩ := le_iff_exists_add.mp hm'_le3
                    have hsub_3 : m₃ - mrem' = d₃ := by rw [hd₃, add_tsub_cancel_left]
                    have hsub_all : m₃ + 1 + 1 + 1 - mrem' = 3 + d₃ := by
                      rw [hd₃, show mrem' + d₃ + 1 + 1 + 1 = mrem' + (3 + d₃) by oring,
                        add_tsub_cancel_left]
                    have htp5_le : t_p5 ≤ d₃ * PBStep := by
                      rw [hsub_3] at ht_p5
                      exact le_trans ht_p5
                        (mul_le_mul (le_refl d₃) hP5_le z0 z0)
                    exact finish_tok hm2_le hbrem' hrev' (htok3.trans htok_p5)
                      (run_comp2 (run_comp (run_comp
                        (by simpa [anchorCfg] using s_pop1)
                        (by simpa [anchorCfg] using s_pop2))
                        (by simpa [anchorCfg] using s_pop3)) s_p5 (by simpa [anchorCfg] using sg2))
                      (by
                        rw [hsub_all]
                        calc (((2 * (m₃ + 1 + 1) + 7) + (2 * (m₃ + 1) + 7)) + (2 * m₃ + 7)) +
                              t_p5 + 1
                            = (((2 * (m₃ + 1 + 1) + 7) + (2 * (m₃ + 1) + 7)) + (2 * m₃ + 7) + 1) +
                                t_p5 := by oring
                          _ ≤ PBStep + d₃ * PBStep := add_le_add hs_pops3 htp5_le
                          _ ≤ (PBStep + 2 * PBStep) + d₃ * PBStep :=
                              add_le_r le_self_add
                          _ = (3 + d₃) * PBStep := by oring)
  exact hinv mrem₀ rem₀ 0 0 bL bR hrem₀ RevEnc_zero (by simp)

private theorem rpnBit_zero (tok : V) : rpnBit (0 : V) tok = 0 := by
  classical
  dsimp only [rpnBit]
  simp

private theorem rpnEval_tok_pushFalse {tok : V} (h1 : tok ≠ 1) (h2 : tok ≠ 2) (ts stk : V) :
    rpnEval (tok ∷ ts) 0 ⟪1, stk⟫ = rpnEval ts 0 ⟪1, 0 ∷ stk⟫ := by
  rw [rpnEval_adjoin_ok]
  by_cases h0 : tok = 0
  · subst h0; simp [rpnBranch, rpnEval]
  · simp [rpnBranch, h0, h1, h2, rpnBit_zero, rpnEval]

private theorem rpnLoop_ind_definable
    (bLoop e0 e1 : Nat) (ep w₀ lw₀ n M₀ R RPNStep : V) :
    Language.DefinablePred ℒₒᵣ fun mrev : V =>
      ∀ rev rev2 stk stk_tape bL₀ bR₀ : V,
        len rev = mrev → RevEnc rev rev2 → StkEnc stk stk_tape → mrev + len stk ≤ M₀ →
        (π₁ (rpnEval rev 0 ⟪1, stk⟫) = 0 ∧
          ∃ t bL' bR' : V,
            t ≤ (mrev + 1) * RPNStep + 6 * R * R + 2 * lw₀ + 30 ∧
            ArithmeticExecution.run ep
              (state (bLoop : V)
                (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_tape (blanksV bL₀))) 0
                (vecApp rev2 (blanksV bR₀))) t =
            anchorCfg e0 0 bL' [w₀] 0 bR') ∨
        (π₁ (rpnEval rev 0 ⟪1, stk⟫) = 1 ∧
          ∃ stk_f t bL' bR' : V,
            StkEnc (π₂ (rpnEval rev 0 ⟪1, stk⟫)) stk_f ∧
            len (π₂ (rpnEval rev 0 ⟪1, stk⟫)) ≤ M₀ ∧
            t ≤ (mrev + 1) * RPNStep ∧
            ArithmeticExecution.run ep
              (state (bLoop : V)
                (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_tape (blanksV bL₀))) 0
                (vecApp rev2 (blanksV bR₀))) t =
            state (e1 : V)
              (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_f (blanksV bL'))) 0
              (blanksV bR')) := by
  change DPred _; fast_pred

private noncomputable def rpnExitIdx (r : V) : Fin 3 := by
  classical
  exact if π₁ r = 1 ∧ π₂ r ≠ 0 ∧ sndIdx (π₂ r) = 0 ∧ fstIdx (π₂ r) < 2 then
    if fstIdx (π₂ r) = 1 then 2 else 1
  else 0

private noncomputable def evalZeroExitIdx (x : V) : Fin 3 := by
  classical
  exact if evalFormulaHFS x 0 = 2 then 2 else if evalFormulaHFS x 0 = 1 then 1 else 0

@[simp] private theorem seq_len_pos_left {k : Nat} {B₁ : Block 1} (B₂ : Block k)
    (h : 0 < B₁.len) : 0 < (B₁.seq B₂).len := by simp [Block.seq, h]

@[simp] private theorem seq3_len_pos {k : Nat} {B : Block 3} (C₀ C₁ C₂ : Block k)
    (h : 0 < B.len) : 0 < (seq3 B C₀ C₁ C₂).len := by simp [seq3, h]

@[simp] private theorem loop2_len_pos {B : Block 3} (h : 0 < B.len) :
    0 < (loop2 B).len := by simp [loop2, h]

@[simp] private theorem retarget_len_pos {m k : Nat} {B : Block m} (f : Fin m → Fin k)
    (h : 0 < B.len) : 0 < (B.retarget f).len := by simp [Block.retarget, h]

private theorem rpnExitIdx_of_not {r : V}
    (h : ¬(π₁ r = 1 ∧ π₂ r ≠ 0 ∧ sndIdx (π₂ r) = 0 ∧ fstIdx (π₂ r) < 2)) :
    rpnExitIdx r = 0 := by
  classical
  dsimp only [rpnExitIdx]
  exact ite_eq_right_iff.mpr fun hc => absurd hc h

private theorem rpnExitIdx_of_valid {r : V}
    (h : π₁ r = 1 ∧ π₂ r ≠ 0 ∧ sndIdx (π₂ r) = 0 ∧ fstIdx (π₂ r) < 2) :
    rpnExitIdx r = (by classical exact if fstIdx (π₂ r) = 1 then 2 else 1) := by
  classical
  dsimp only [rpnExitIdx]
  exact ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem rpnExitIdx_eq_evalZeroExitIdx {x : V} (hlbl : label (tokOut x) = 1) :
    rpnExitIdx (rpnOut (tokOut x) 0) = evalZeroExitIdx x := by
  classical
  set r := rpnOut (tokOut x) 0
  by_cases hc : π₁ r = 1 ∧ π₂ r ≠ 0 ∧ sndIdx (π₂ r) = 0 ∧ fstIdx (π₂ r) < 2
  · have hev : evalFormulaHFS x 0 = fstIdx (π₂ r) + 1 := by
      have hc_full : label (tokOut x) = 1 ∧ π₁ (rpnOut (tokOut x) 0) = 1 ∧
          π₂ (rpnOut (tokOut x) 0) ≠ 0 ∧ sndIdx (π₂ (rpnOut (tokOut x) 0)) = 0 ∧
          fstIdx (π₂ (rpnOut (tokOut x) 0)) < 2 := ⟨hlbl, hc⟩
      dsimp only [evalFormulaHFS]
      exact ite_eq_left_iff.mpr fun hn => absurd hc_full hn
    rw [rpnExitIdx_of_valid hc]
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hc.2.2.2) with h0 | h1
    · have hev1 : evalFormulaHFS x 0 = 1 := by rw [hev, h0, zero_add]
      have hne2 : (1 : V) ≠ 2 := by norm_num
      have hne01 : (0 : V) ≠ 1 := by norm_num
      dsimp only [evalZeroExitIdx]
      rw [h0, ite_eq_right_iff.mpr (fun h => absurd h hne01),
          hev1, ite_eq_right_iff.mpr (fun h => absurd h hne2),
          ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
    · have hev2 : evalFormulaHFS x 0 = 2 := by rw [hev, h1, one_add_one_eq_two]
      dsimp only [evalZeroExitIdx]
      rw [h1, ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
          hev2, ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
  · have hev0 : evalFormulaHFS x 0 = 0 := by
      have hc_neg : ¬(label (tokOut x) = 1 ∧ π₁ (rpnOut (tokOut x) 0) = 1 ∧
          π₂ (rpnOut (tokOut x) 0) ≠ 0 ∧ sndIdx (π₂ (rpnOut (tokOut x) 0)) = 0 ∧
          fstIdx (π₂ (rpnOut (tokOut x) 0)) < 2) := fun h => hc h.2
      dsimp only [evalFormulaHFS]
      exact ite_eq_right_iff.mpr fun h => absurd h hc_neg
    have h02 : (0 : V) ≠ 2 := by norm_num
    have h01 : (0 : V) ≠ 1 := by norm_num
    rw [rpnExitIdx_of_not hc]
    dsimp only [evalZeroExitIdx]
    rw [hev0, ite_eq_right_iff.mpr (fun h => absurd h h02),
        ite_eq_right_iff.mpr (fun h => absurd h h01)]

private theorem evalZeroExitIdx_of_label_ne_one {x : V} (hne : label (tokOut x) ≠ 1) :
    evalZeroExitIdx x = 0 := by
  classical
  have he0 : evalFormulaHFS x 0 = 0 := by
    dsimp only [evalFormulaHFS]
    split_ifs with hc
    · exact absurd hc.1 hne
    · rfl
  simp [evalZeroExitIdx, he0]

private theorem rpnLoop_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exitsL : Fin 2 → Nat}
    (hloop : Installed
      (loop2 (seq3 popRightBit
        (gotoExit 1)
        (seq3 popRightBit
          (abortRpnAtRev.retarget (fun _ => 0))
          ((crossLeft 2).seq ((pushLeftBit false).seq ((crossRight 2).retarget (fun _ => 2))))
          ((crossLeft 2).seq (seq3 popLeftBit
            (abortRpnAtLeft.retarget (fun _ => 0))
            (seq3 popLeftBit
              (abortRpnAtLeft.retarget (fun _ => 0))
              ((pushLeftBit false).seq ((crossRight 2).retarget (fun _ => 2)))
              ((pushLeftBit false).seq ((crossRight 2).retarget (fun _ => 2))))
            (seq3 popLeftBit
              (abortRpnAtLeft.retarget (fun _ => 0))
              ((pushLeftBit false).seq ((crossRight 2).retarget (fun _ => 2)))
              ((pushLeftBit true).seq ((crossRight 2).retarget (fun _ => 2)))))))
        (seq3 popRightBit
          (abortRpnAtRev.retarget (fun _ => 0))
          ((crossLeft 2).seq (seq3 popLeftBit
            (abortRpnAtLeft.retarget (fun _ => 0))
            ((pushLeftBit true).seq ((crossRight 2).retarget (fun _ => 2)))
            ((pushLeftBit false).seq ((crossRight 2).retarget (fun _ => 2)))))
          (abortRpnAtRev.retarget (fun _ => 0)))))
      p base exitsL)
    {rev₀ rev2₀ w₀ lw₀ n M₀ : V}
    (hrev₀ : RevEnc rev₀ rev2₀) (hlen₀ : len rev₀ ≤ M₀)
    (hw₀ : BinarySymbols w₀ lw₀) (hw₀_pos : 1 ≤ lw₀) (bL bR : V) :
    (π₁ (rpnEval rev₀ 0 ⟪1, 0⟫) = 0 ∧
      ∃ t bL' bR' : V,
        t ≤ (M₀ + 1) * (2 * lw₀ + 8 * (3 * M₀ + n + 6) + 50) +
          6 * (3 * M₀ + n + 6) * (3 * M₀ + n + 6) + 2 * lw₀ + 30 ∧
        runP p (state (base : V)
            (fieldsLeft [w₀, unaryCounter 0 n] (blanksV bL)) 0
            (vecApp rev2₀ (blanksV bR))) t =
        anchorCfg (exitsL 0) 0 bL' [w₀] 0 bR') ∨
    (π₁ (rpnEval rev₀ 0 ⟪1, 0⟫) = 1 ∧
      ∃ stk_f t bL' bR' : V,
        StkEnc (π₂ (rpnEval rev₀ 0 ⟪1, 0⟫)) stk_f ∧
        len (π₂ (rpnEval rev₀ 0 ⟪1, 0⟫)) ≤ M₀ ∧
        t ≤ (M₀ + 1) * (2 * lw₀ + 8 * (3 * M₀ + n + 6) + 50) ∧
        runP p (state (base : V)
            (fieldsLeft [w₀, unaryCounter 0 n] (blanksV bL)) 0
            (vecApp rev2₀ (blanksV bR))) t =
        state (exitsL 1 : V)
          (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_f (blanksV bL'))) 0
          (blanksV bR')) := by
  let R := 3 * M₀ + n + 6
  let RPNStep := 2 * lw₀ + 8 * R + 50
  have huc_n : BinarySymbols (unaryCounter 0 n) (n + 1) := by
    simpa using unaryCounter_binarySymbols 0 n
  have hmid2 := validMid_pair hw₀ hw₀_pos huc_n le_add_self
  obtain ⟨hpopR1, hg_done, hbr_b0_f, hbr_b0_t⟩ := Installed.seq3_split
    (Installed.loop2_body (by simp) hloop) (by simp) (by simp) (by simp)
  have hinv : ∀ mrev : V, ∀ rev rev2 stk stk_tape bL₀ bR₀ : V,
      len rev = mrev → RevEnc rev rev2 → StkEnc stk stk_tape → mrev + len stk ≤ M₀ →
      (π₁ (rpnEval rev 0 ⟪1, stk⟫) = 0 ∧
        ∃ t bL' bR' : V,
          t ≤ (mrev + 1) * RPNStep + 6 * R * R + 2 * lw₀ + 30 ∧
          runP p (state (base : V)
              (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_tape (blanksV bL₀))) 0
              (vecApp rev2 (blanksV bR₀))) t =
          anchorCfg (exitsL 0) 0 bL' [w₀] 0 bR') ∨
      (π₁ (rpnEval rev 0 ⟪1, stk⟫) = 1 ∧
        ∃ stk_f t bL' bR' : V,
          StkEnc (π₂ (rpnEval rev 0 ⟪1, stk⟫)) stk_f ∧
          len (π₂ (rpnEval rev 0 ⟪1, stk⟫)) ≤ M₀ ∧
          t ≤ (mrev + 1) * RPNStep ∧
          runP p (state (base : V)
              (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_tape (blanksV bL₀))) 0
              (vecApp rev2 (blanksV bR₀))) t =
          state (exitsL 1 : V)
            (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_f (blanksV bL'))) 0
            (blanksV bR')) := by
    intro mrev
    induction mrev using peano_induction
    · exact rpnLoop_ind_definable base (exitsL 0) (exitsL 1) _ w₀ lw₀ n M₀ R RPNStep
    case zero =>
      intro rev rev2 stk stk_tape bL₀ bR₀ hl0 hrev hstk hsum
      obtain rfl : rev = 0 := len_zero_iff_eq_nil.mp hl0
      have hb_rev2 : BinarySymbols rev2 0 := by simpa using hrev.1
      obtain rfl : rev2 = 0 := (binarySymbols_zero rev2).mp hb_rev2
      right
      have s1 := popRightBit_nil_execV hpopR1
        (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_tape (blanksV bL₀))) bR₀
      rw [exits3_zero] at s1
      have s2 := gotoExit_execV 1 hg_done
        (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_tape (blanksV bL₀))) 0
        (blanksV (bR₀ - 1 + 1)) (by norm_num)
      rw [exits3_one] at s2
      refine ⟨by simp, stk_tape, 3 + 1, bL₀, bR₀ - 1 + 1, by simpa using hstk,
        by simpa using hsum, ?_, by simpa using run_comp s1 s2⟩
      dsimp only [RPNStep]
      calc (3 + 1 : V) ≤ 50 := by norm_num
        _ ≤ (2 * lw₀ + 8 * R) + 50 := le_add_self
        _ = (0 + 1) * (2 * lw₀ + 8 * R + 50) := by oring
    case succ m' ih =>
      intro rev rev2 stk stk_tape bL₀ bR₀ hlen hrev hstk hsum
      rcases nil_or_adjoin rev with rfl | ⟨tok, ts, rfl⟩
      · exfalso; simp at hlen
      have hlen_ts : len ts = m' := by rw [len_adjoin] at hlen; exact add_right_cancel hlen
      obtain ⟨rev2', rfl, hrev'⟩ := RevEnc_uncons hrev
      have hm'_le : m' ≤ M₀ := le_trans (le_add_r le_self_add) hsum
      have hlstk_le : len stk ≤ M₀ := le_trans le_add_self hsum
      have hb_stk := StkEnc_binarySymbols hstk
      have hb_r1 := binarySymbols_concat hrev'.1 (tokB1_cases tok)
      -- Helper to compose a valid RPN step `(tok ∷ ts, stk) → (ts, stk')` with `ih`:
      have finish_rpn : ∀ {stk_t_in rev2_in stk' stk_t' s_rnd bL_r bR_r : V},
          StkEnc stk' stk_t' →
          m' + len stk' ≤ M₀ →
          rpnEval (tok ∷ ts) 0 ⟪1, stk⟫ = rpnEval ts 0 ⟪1, stk'⟫ →
          runP p (state (base : V)
              (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_t_in (blanksV bL₀))) 0
              (vecApp rev2_in (blanksV bR₀))) s_rnd =
            state (base : V)
              (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_t' (blanksV bL_r))) 0
              (vecApp rev2' (blanksV bR_r)) →
          s_rnd ≤ RPNStep →
          (π₁ (rpnEval (tok ∷ ts) 0 ⟪1, stk⟫) = 0 ∧
            ∃ t bL' bR' : V,
              t ≤ (m' + 1 + 1) * RPNStep + 6 * R * R + 2 * lw₀ + 30 ∧
              runP p (state (base : V)
                  (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_t_in (blanksV bL₀))) 0
                  (vecApp rev2_in (blanksV bR₀))) t =
              anchorCfg (exitsL 0) 0 bL' [w₀] 0 bR') ∨
          (π₁ (rpnEval (tok ∷ ts) 0 ⟪1, stk⟫) = 1 ∧
            ∃ stk_f t bL' bR' : V,
              StkEnc (π₂ (rpnEval (tok ∷ ts) 0 ⟪1, stk⟫)) stk_f ∧
              len (π₂ (rpnEval (tok ∷ ts) 0 ⟪1, stk⟫)) ≤ M₀ ∧
              t ≤ (m' + 1 + 1) * RPNStep ∧
              runP p (state (base : V)
                  (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_t_in (blanksV bL₀))) 0
                  (vecApp rev2_in (blanksV bR₀))) t =
              state (exitsL 1 : V)
                (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_f (blanksV bL'))) 0
                (blanksV bR')) := by
        intro stk_t_in rev2_in stk' stk_t' s_rnd bL_r bR_r hstk' hsum' hrpn_eq hrun_rnd hs_rnd
        rcases ih ts rev2' stk' stk_t' bL_r bR_r hlen_ts hrev' hstk' hsum' with
          ⟨h0, t', bL', bR', ht', hrun'⟩ |
          ⟨h1, stk_f, t', bL', bR', hstk_f, hlen_f, ht', hrun'⟩
        · left
          rw [hrpn_eq]
          refine ⟨h0, s_rnd + t', bL', bR', ?_, run_comp hrun_rnd hrun'⟩
          calc s_rnd + t'
              ≤ RPNStep + ((m' + 1) * RPNStep + 6 * R * R + 2 * lw₀ + 30) :=
                add_le_add hs_rnd ht'
            _ = (m' + 1 + 1) * RPNStep + 6 * R * R + 2 * lw₀ + 30 := by oring
        · right
          rw [hrpn_eq]
          refine ⟨h1, stk_f, s_rnd + t', bL', bR', hstk_f, hlen_f, ?_,
            run_comp hrun_rnd hrun'⟩
          calc s_rnd + t'
              ≤ RPNStep + (m' + 1) * RPNStep := add_le_add hs_rnd ht'
            _ = (m' + 1 + 1) * RPNStep := by oring
      -- Helper for `abortRpnAtLeft` after popping from `stk_tape`:
      have abort_rpn : ∀ {bAb : Nat} {stk_t_in rev2_in stk_ab mstk_ab s_pre bL_a bR_a : V},
          Installed (abortRpnAtLeft.retarget (fun _ => (0 : Fin 3))) p bAb
            (exits3 (exitsL 0) (exitsL 1) base) →
          BinarySymbols stk_ab mstk_ab →
          mstk_ab ≤ M₀ →
          s_pre ≤ RPNStep →
          runP p (state (base : V)
              (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_t_in (blanksV bL₀))) 0
              (vecApp rev2_in (blanksV bR₀))) s_pre =
            anchorCfg bAb stk_ab bL_a [w₀, unaryCounter 0 n] rev2' bR_a →
          ∃ t bL' bR' : V,
            t ≤ (m' + 1 + 1) * RPNStep + 6 * R * R + 2 * lw₀ + 30 ∧
            runP p (state (base : V)
                (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_t_in (blanksV bL₀))) 0
                (vecApp rev2_in (blanksV bR₀))) t =
            anchorCfg (exitsL 0) 0 bL' [w₀] 0 bR' := by
        intro bAb stk_t_in rev2_in stk_ab mstk_ab s_pre bL_a bR_a hab hstk_ab hmstk hs_pre hrun_pre
        obtain ⟨t_ab, bL', bR', ht_ab, s_ab⟩ := abortRpnAtLeft_execV hab.retarget
          hstk_ab hw₀ hw₀_pos huc_n le_add_self hrev'.1 bL_a bR_a
        rw [exits3_zero] at s_ab
        refine ⟨s_pre + t_ab, bL', bR', ?_, run_comp hrun_pre s_ab⟩
        have hR_le : mstk_ab + (n + 1) + 2 * m' + 4 ≤ R := by
          dsimp only [R]
          calc mstk_ab + (n + 1) + 2 * m' + 4
              ≤ M₀ + (n + 1) + 2 * M₀ + 4 :=
                add_le_r (add_le_add (add_le_r hmstk)
                  (mlL hm'_le))
            _ = 3 * M₀ + n + 5 := by oring
            _ ≤ 3 * M₀ + n + 6 := add_le_l (by norm_num)
        rw [hlen_ts] at ht_ab
        have hsq : 6 * (mstk_ab + (n + 1) + 2 * m' + 4) *
            (mstk_ab + (n + 1) + 2 * m' + 4) ≤ 6 * R * R := by
          rw [mul_assoc, mul_assoc]
          exact mlL (mul_sq_mono hR_le)
        calc s_pre + t_ab
            ≤ RPNStep + (6 * (mstk_ab + (n + 1) + 2 * m' + 4) *
                (mstk_ab + (n + 1) + 2 * m' + 4) + 2 * lw₀ + 20) :=
              add_le_add hs_pre ht_ab
          _ ≤ (RPNStep + (m' + 1) * RPNStep) + (6 * R * R + 2 * lw₀ + 30) :=
              add_le_add le_self_add (add_le_add (add_le_r hsq) (by norm_num))
          _ = (m' + 1 + 1) * RPNStep + 6 * R * R + 2 * lw₀ + 30 := by oring
      -- Helper for `(pushLeftBit b).seq ((crossRight 2).retarget (fun _ => 2))`:
      have push_and_cr2 : ∀ {bPush : Nat} (b : Bool) {stk_p mstk_p : V}
          (h_pc : Installed ((pushLeftBit b).seq ((crossRight 2).retarget (fun _ => (2 : Fin 3))))
            p bPush (exits3 (exitsL 0) (exitsL 1) base))
          (hstk_p : BinarySymbols stk_p mstk_p) (bL_p bR_p : V),
          ∃ bR_p' : V,
            runP p (anchorCfg bPush stk_p bL_p [w₀, unaryCounter 0 n] rev2' bR_p)
              ((2 * mstk_p + 5) + ((lw₀ + 2) + (n + 1 + 2))) =
            state (base : V)
              (fieldsLeft [w₀, unaryCounter 0 n]
                (revApp ((if b then 2 else 1) ∷ stk_p) (blanksV (bL_p - 1)))) 0
              (vecApp rev2' (blanksV bR_p')) := by
        intro bPush b stk_p mstk_p h_pc hstk_p bL_p bR_p
        obtain ⟨hp_b, hcr_b⟩ := Installed.seq_split h_pc (by simp)
        have sp1 := pushLeftBit_execV b hp_b hstk_p bL_p
          (chainRight [w₀, unaryCounter 0 n] rev2' bR_p)
        rw [exits1_app] at sp1
        obtain ⟨bR_p', sp2⟩ := crossRight_execV [w₀, unaryCounter 0 n] hcr_b.retarget hmid2
          (revApp ((if b then 2 else 1) ∷ stk_p) (blanksV (bL_p - 1))) rev2' bR_p
        simp only [entry_of_pos (crossRight_len_pos (by simp : 0 < [w₀, unaryCounter 0 n].length)),
          exits3_two, midSteps, hw₀.1, huc_n.1, add_zero] at sp2
        exact ⟨bR_p', run_comp sp1 sp2⟩
      -- Bound helper: `8 * m' + 6 * k_stk + 2 * n + 2 * lw₀ + 45 ≤ RPNStep` whenever `k_stk ≤ M₀`:
      have hstep_budget : ∀ {k_stk c_const : V}, k_stk ≤ M₀ → c_const ≤ 50 →
          2 * lw₀ + 2 * n + 8 * m' + 6 * k_stk + c_const ≤ RPNStep := by
        intro k_stk c_const hk hc_le
        have hlin : 2 * n + 8 * m' + 6 * k_stk ≤ 8 * R := by
          dsimp only [R]
          calc 2 * n + 8 * m' + 6 * k_stk
              ≤ 2 * n + 8 * M₀ + 6 * M₀ :=
                add_le_add (add_le_l (mlL hm'_le))
                  (mlL hk)
            _ ≤ 8 * (3 * M₀ + n + 6) := le_add_eq (b := (10 * M₀ + 6 * n + 48)) (by oring)
        dsimp only [RPNStep]
        calc 2 * lw₀ + 2 * n + 8 * m' + 6 * k_stk + c_const
            = 2 * lw₀ + (2 * n + 8 * m' + 6 * k_stk) + c_const := by oring
          _ ≤ 2 * lw₀ + 8 * R + 50 := add_le_add (add_le_l hlin) hc_le
      have hrpn_pre0 : ∀ c₀ : V, c₀ ≤ 50 →
          lw₀ + n + 8 * m' + c₀ ≤ RPNStep := by
        intro c₀ hc₀
        calc lw₀ + n + 8 * m' + c₀ ≤ (lw₀ + lw₀) + (n + n) + 8 * m' + 6 * (0 : V) + c₀ := by
              have h1 : lw₀ + n ≤ (lw₀ + lw₀) + (n + n) := add_le_add le_self_add le_self_add
              rw [mul_zero, add_zero]
              exact add_le_r (add_le_r h1)
          _ = 2 * lw₀ + 2 * n + 8 * m' + 6 * (0 : V) + c₀ := by oring
          _ ≤ RPNStep := hstep_budget (Arithmetic.zero_le M₀) hc₀
      have s_popR1 := popRightBit_snoc_execV hpopR1 hb_r1 (tokB0_cases tok)
        (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_tape (blanksV bL₀))) bR₀
      rw [hlen_ts] at hb_r1 s_popR1
      by_cases htok1 : tok = 1
      · -- Case `tok = 1` (`.neg`: `tokB1 1 = 1`, `tokB0 1 = 2`):
        subst htok1
        have hb0_1 : tokB0 (1 : V) = 2 := by classical simp [tokB0]
        have hb1_1 : tokB1 (1 : V) = 1 := by
          classical simp [tokB1, show (1 : V) ≠ 2 by norm_num]
        rw [hb0_1, hb1_1] at s_popR1 ⊢
        simp only [↓reduceIte, exits3_two] at s_popR1
        obtain ⟨hpopR2, _, hneg_seq, _⟩ :=
          Installed.seq3_split hbr_b0_t (by simp) (by simp) (by simp)
        obtain ⟨hcl2_n, hseq_n⟩ := Installed.seq_split hneg_seq (by simp)
        obtain ⟨hpop_n, hab_n, hp_t, hp_f⟩ :=
          Installed.seq3_split hseq_n (by simp) (by simp) (by simp)
        have hrev'_m : BinarySymbols rev2' (2 * m') := by simpa [hlen_ts] using hrev'.1
        have s_popR2 := popRightBit_snoc_execV hpopR2 hrev'_m (Or.inl rfl)
          (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_tape (blanksV bL₀))) (bR₀ - 1 + 1 + 1)
        have hif_r2 : (if (1 : V) = 2 then (2 : Fin 3) else 1) = 1 := by norm_num
        rw [hif_r2, exits3_one] at s_popR2
        obtain ⟨bR_cl, s_cl⟩ := crossLeft_execV [w₀, unaryCounter 0 n] hcl2_n hmid2
          (revApp stk_tape (blanksV bL₀)) rev2' (bR₀ - 1 + 1 + 1 - 1 + 1 + 1)
        simp only [entry_of_pos (crossLeft_len_pos (by simp : 0 < [w₀, unaryCounter 0 n].length)),
          exits1_app, midSteps, hw₀.1, huc_n.1, add_zero] at s_cl
        rcases nil_or_adjoin stk with rfl | ⟨b_top, stk', rfl⟩
        · -- `stk = 0`: underflow!
          obtain rfl := StkEnc_nil_inv hstk
          left
          have hrpn0 : π₁ (rpnEval (1 ∷ ts) 0 ⟪1, 0⟫) = 0 := by rw [rpnEval_tok1]; simp
          have s_popL := popLeftBit_nil_execV hpop_n bL₀
            (chainRight [w₀, unaryCounter 0 n] rev2' bR_cl)
          rw [exits3_zero] at s_popL
          have hs_pre : ((2 * (2 * m' + 1) + 7) + (2 * (2 * m') + 7) +
              ((lw₀ + 2) + (n + 1 + 2))) + 5 ≤ RPNStep := by
            rw [show ((2 * (2 * m' + 1) + 7) + (2 * (2 * m') + 7) + ((lw₀ + 2) + (n + 1 + 2))) + 5 =
              lw₀ + n + 8 * m' + 26 by oring]
            exact hrpn_pre0 26 (by norm_num)
          refine ⟨hrpn0, abort_rpn hab_n (by simp : BinarySymbols (0 : V) 0)
            z0 hs_pre
            (by rw [revApp_nil] at s_cl
                have hs := run_comp2 (run_comp s_popR1 s_popR2) (by rw [revApp_nil]; exact s_cl) s_popL
                simpa only [anchorCfg, revApp_nil] using hs)⟩
        · -- `stk = b_top ∷ stk'`: valid `.neg`!
          obtain ⟨hb_top, stk_tl, rfl, hstk_tl⟩ := StkEnc_cons_inv hstk
          have hb_tl := StkEnc_binarySymbols hstk_tl
          have hlstk'_le : len stk' ≤ M₀ := le_trans (by simp : len stk' ≤ len (b_top ∷ stk')) hlstk_le
          have hsum' : m' + len ((1 - b_top) ∷ stk') ≤ M₀ := by
            rw [len_adjoin]
            calc m' + (len stk' + 1) ≤ (m' + 1) + len (b_top ∷ stk') := by simp [len_adjoin]
              _ ≤ M₀ := by simpa [hlen_ts] using hsum
          have hrpn_eq : rpnEval (1 ∷ ts) 0 ⟪1, b_top ∷ stk'⟫ =
              rpnEval ts 0 ⟪1, (1 - b_top) ∷ stk'⟫ := by
            rw [rpnEval_tok1]; simp
          have hsym_top : b_top + 1 = 1 ∨ b_top + 1 = 2 := by
            rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb_top) with rfl | rfl
            · exact Or.inl (by simp)
            · exact Or.inr one_add_one_eq_two
          have s_popL := popLeftBit_cons_execV hpop_n hsym_top hb_tl bL₀
            (chainRight [w₀, unaryCounter 0 n] rev2' bR_cl)
          have hs_neg : (((2 * (2 * m' + 1) + 7) + (2 * (2 * m') + 7) +
              ((lw₀ + 2) + (n + 1 + 2))) + (2 * len stk' + 7)) +
              ((2 * len stk' + 5) + ((lw₀ + 2) + (n + 1 + 2))) ≤ RPNStep := by
            calc (((2 * (2 * m' + 1) + 7) + (2 * (2 * m') + 7) +
                  ((lw₀ + 2) + (n + 1 + 2))) + (2 * len stk' + 7)) +
                  ((2 * len stk' + 5) + ((lw₀ + 2) + (n + 1 + 2)))
                = 2 * lw₀ + 2 * n + 8 * m' + 4 * len stk' + 38 := by oring
              _ ≤ 2 * lw₀ + 2 * n + 8 * m' + (4 * len stk' + 2 * len stk') + 38 :=
                  add_le_r (add_le_l le_self_add)
              _ = 2 * lw₀ + 2 * n + 8 * m' + 6 * len stk' + 38 := by oring
              _ ≤ RPNStep := hstep_budget hlstk'_le (by norm_num)
          rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb_top) with rfl | rfl
          · -- `b_top = 0`: push `true` (`(1 - 0) = 1`, tape `2`):
            have h01 : ((0 : V) + 1) = 1 := zero_add 1
            rw [h01] at s_popR1 s_popR2 s_cl s_popL ⊢
            have hif_l : (if (1 : V) = 2 then (2 : Fin 3) else 1) = 1 := by norm_num
            rw [hif_l, exits3_one] at s_popL
            obtain ⟨bR_p, s_pc⟩ := push_and_cr2 true hp_t hb_tl (bL₀ - 1 + 1 + 1) bR_cl
            simp only [↓reduceIte] at s_pc
            have hstk_new : StkEnc ((1 - 0) ∷ stk') (2 ∷ stk_tl) := by
              rw [tsub_zero]
              simpa [one_add_one_eq_two] using StkEnc_cons (by norm_num : (1 : V) < 2) hstk_tl
            exact finish_rpn hstk_new hsum' hrpn_eq
              (run_comp2 (run_comp2 s_popR1 s_popR2 s_cl) s_popL s_pc) hs_neg
          · -- `b_top = 1`: push `false` (`(1 - 1) = 0`, tape `1`):
            rw [one_add_one_eq_two] at s_popR1 s_popR2 s_cl s_popL ⊢
            have hif_l : (if (2 : V) = 2 then (2 : Fin 3) else 1) = 2 := by simp
            rw [hif_l, exits3_two] at s_popL
            obtain ⟨bR_p, s_pc⟩ := push_and_cr2 false hp_f hb_tl (bL₀ - 1 + 1 + 1) bR_cl
            simp only [Bool.false_eq_true, ↓reduceIte] at s_pc
            have hstk_new : StkEnc ((1 - 1) ∷ stk') (1 ∷ stk_tl) := by
              rw [tsub_self]
              simpa using StkEnc_cons (by norm_num : (0 : V) < 2) hstk_tl
            exact finish_rpn hstk_new hsum' hrpn_eq
              (run_comp2 (run_comp2 s_popR1 s_popR2 s_cl) s_popL s_pc) hs_neg
      · -- `tok ≠ 1`, so `tokB0 tok = 1`:
        have hb0_ne1 : tokB0 tok = 1 := by classical simp [tokB0, htok1]
        rw [hb0_ne1] at s_popR1 ⊢
        have hif_r1 : (if (1 : V) = 2 then (2 : Fin 3) else 1) = 1 := by norm_num
        rw [hif_r1, exits3_one] at s_popR1
        obtain ⟨hpopR2, _, hpushF_seq, hconj_seq⟩ :=
          Installed.seq3_split hbr_b0_f (by simp) (by simp) (by simp)
        have hrev'_m : BinarySymbols rev2' (2 * m') := by simpa [hlen_ts] using hrev'.1
        by_cases htok2 : tok = 2
        · -- Case `tok = 2` (`.conj`: `tokB1 2 = 2`, `tokB0 2 = 1`):
          subst htok2
          have hb1_2 : tokB1 (2 : V) = 2 := by classical simp [tokB1]
          rw [hb1_2] at s_popR1 ⊢
          have s_popR2 := popRightBit_snoc_execV hpopR2 hrev'_m (Or.inr rfl)
            (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_tape (blanksV bL₀))) (bR₀ - 1 + 1 + 1)
          simp only [↓reduceIte, exits3_two] at s_popR2
          obtain ⟨hcl2_c, hseq_c1⟩ := Installed.seq_split hconj_seq (by simp)
          obtain ⟨hpop_c1, hab_c1, hbr_c0, hbr_c1⟩ :=
            Installed.seq3_split hseq_c1 (by simp) (by simp) (by simp)
          obtain ⟨bR_cl, s_cl⟩ := crossLeft_execV [w₀, unaryCounter 0 n] hcl2_c hmid2
            (revApp stk_tape (blanksV bL₀)) rev2' (bR₀ - 1 + 1 + 1 - 1 + 1 + 1)
          simp only [entry_of_pos (crossLeft_len_pos (by simp : 0 < [w₀, unaryCounter 0 n].length)),
            exits1_app, midSteps, hw₀.1, huc_n.1, add_zero] at s_cl
          rcases nil_or_adjoin stk with rfl | ⟨b₁, stk₁, rfl⟩
          · -- `stk = 0`: underflow!
            obtain rfl := StkEnc_nil_inv hstk
            left
            have hrpn0 : π₁ (rpnEval (2 ∷ ts) 0 ⟪1, 0⟫) = 0 := by rw [rpnEval_tok2]; simp
            have s_popL1 := popLeftBit_nil_execV hpop_c1 bL₀
              (chainRight [w₀, unaryCounter 0 n] rev2' bR_cl)
            rw [exits3_zero] at s_popL1
            have hs_pre : ((2 * (2 * m' + 1) + 7) + (2 * (2 * m') + 7) +
                ((lw₀ + 2) + (n + 1 + 2))) + 5 ≤ RPNStep := by
              rw [show ((2 * (2 * m' + 1) + 7) + (2 * (2 * m') + 7) + ((lw₀ + 2) + (n + 1 + 2))) + 5 =
                lw₀ + n + 8 * m' + 26 by oring]
              exact hrpn_pre0 26 (by norm_num)
            refine ⟨hrpn0, abort_rpn hab_c1 (by simp : BinarySymbols (0 : V) 0)
              z0 hs_pre
              (by rw [revApp_nil] at s_popR1 s_popR2 s_cl ⊢
                  rw [← revApp_nil (blanksV (bL₀ - 1 + 1))] at s_popL1
                  exact run_comp2 (run_comp s_popR1 s_popR2) s_cl s_popL1)⟩
          · obtain ⟨hb₁, stk_tl1, rfl, hstk_tl1⟩ := StkEnc_cons_inv hstk
            have hb_tl1 := StkEnc_binarySymbols hstk_tl1
            have hsym₁ : b₁ + 1 = 1 ∨ b₁ + 1 = 2 := by
              rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb₁) with rfl | rfl
              · exact Or.inl (by simp)
              · exact Or.inr one_add_one_eq_two
            have s_popL1 := popLeftBit_cons_execV hpop_c1 hsym₁ hb_tl1 bL₀
              (chainRight [w₀, unaryCounter 0 n] rev2' bR_cl)
            rcases nil_or_adjoin stk₁ with rfl | ⟨b₂, stk₂, rfl⟩
            · -- `stk₁ = 0` (singleton stack): underflow!
              obtain rfl := StkEnc_nil_inv hstk_tl1
              left
              have hrpn0 : π₁ (rpnEval (2 ∷ ts) 0 ⟪1, b₁ ∷ 0⟫) = 0 := by rw [rpnEval_tok2]; simp
              have hs_pre1 : (((2 * (2 * m' + 1) + 7) + (2 * (2 * m') + 7) +
                  ((lw₀ + 2) + (n + 1 + 2))) + (2 * (0 : V) + 7)) + 5 ≤ RPNStep := by
                rw [show (((2 * (2 * m' + 1) + 7) + (2 * (2 * m') + 7) +
                    ((lw₀ + 2) + (n + 1 + 2))) + (2 * (0 : V) + 7)) + 5 = lw₀ + n + 8 * m' + 33 by oring]
                exact hrpn_pre0 33 (by norm_num)
              rcases hsym₁ with h1_1 | h1_2
              · rw [h1_1] at s_popR1 s_popR2 s_cl s_popL1 ⊢
                rw [len_nil] at s_popL1
                rw [hif1_V, exits3_one, revApp_nil] at s_popL1
                obtain ⟨hpop_c2, hab_c2, _, _⟩ :=
                  Installed.seq3_split hbr_c0 (by simp) (by simp) (by simp)
                have s_popL2 := popLeftBit_nil_execV hpop_c2 (bL₀ - 1 + 1 + 1)
                  (chainRight [w₀, unaryCounter 0 n] rev2' bR_cl)
                rw [exits3_zero, ← revApp_nil (blanksV (bL₀ - 1 + 1 + 1 - 1 + 1))] at s_popL2
                refine ⟨hrpn0, abort_rpn hab_c2 (by simp : BinarySymbols (0 : V) 0)
                  z0 hs_pre1
                  (run_comp2 (run_comp2 s_popR1 s_popR2 s_cl) s_popL1 s_popL2)⟩
              · rw [h1_2] at s_popR1 s_popR2 s_cl s_popL1 ⊢
                rw [len_nil] at s_popL1
                rw [hif2_V, exits3_two, revApp_nil] at s_popL1
                obtain ⟨hpop_c2, hab_c2, _, _⟩ :=
                  Installed.seq3_split hbr_c1 (by simp) (by simp) (by simp)
                have s_popL2 := popLeftBit_nil_execV hpop_c2 (bL₀ - 1 + 1 + 1)
                  (chainRight [w₀, unaryCounter 0 n] rev2' bR_cl)
                rw [exits3_zero, ← revApp_nil (blanksV (bL₀ - 1 + 1 + 1 - 1 + 1))] at s_popL2
                refine ⟨hrpn0, abort_rpn hab_c2 (by simp : BinarySymbols (0 : V) 0)
                  z0 hs_pre1
                  (run_comp2 (run_comp2 s_popR1 s_popR2 s_cl) s_popL1 s_popL2)⟩
            · -- `stk = b₁ ∷ b₂ ∷ stk₂`: valid `.conj`!
              obtain ⟨hb₂, stk_tl2, rfl, hstk_tl2⟩ := StkEnc_cons_inv hstk_tl1
              have hb_tl2 := StkEnc_binarySymbols hstk_tl2
              have hlstk2_le : len stk₂ ≤ M₀ := by
                calc len stk₂ ≤ len (b₁ ∷ b₂ ∷ stk₂) := by
                      rw [len_adjoin, len_adjoin, add_assoc]
                      exact le_self_add
                  _ ≤ M₀ := hlstk_le
              have hsum' : m' + len ((b₁ * b₂) ∷ stk₂) ≤ M₀ := by
                rw [len_adjoin]
                calc m' + (len stk₂ + 1)
                    ≤ (m' + 1) + (len stk₂ + 1 + 1) := by
                      rw [show m' + (len stk₂ + 1) = m' + len stk₂ + 1 by oring,
                          show (m' + 1) + (len stk₂ + 1 + 1) = (m' + len stk₂ + 1) + 2 by oring]
                      exact le_self_add
                  _ = len (2 ∷ ts) + len (b₁ ∷ b₂ ∷ stk₂) := by
                      simp [hlen_ts, len_adjoin]
                  _ ≤ M₀ := by simpa [hlen] using hsum
              have hrpn_eq : rpnEval (2 ∷ ts) 0 ⟪1, b₁ ∷ b₂ ∷ stk₂⟫ =
                  rpnEval ts 0 ⟪1, (b₁ * b₂) ∷ stk₂⟫ := by
                rw [rpnEval_tok2]; simp
              have hsym₂ : b₂ + 1 = 1 ∨ b₂ + 1 = 2 := by
                rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb₂) with rfl | rfl
                · exact Or.inl (by simp)
                · exact Or.inr one_add_one_eq_two
              have hs_conj : ((((2 * (2 * m' + 1) + 7) + (2 * (2 * m') + 7) +
                  ((lw₀ + 2) + (n + 1 + 2))) + (2 * (len stk₂ + 1) + 7)) +
                  (2 * len stk₂ + 7)) +
                  ((2 * len stk₂ + 5) + ((lw₀ + 2) + (n + 1 + 2))) ≤ RPNStep := by
                calc ((((2 * (2 * m' + 1) + 7) + (2 * (2 * m') + 7) +
                      ((lw₀ + 2) + (n + 1 + 2))) + (2 * (len stk₂ + 1) + 7)) +
                      (2 * len stk₂ + 7)) +
                      ((2 * len stk₂ + 5) + ((lw₀ + 2) + (n + 1 + 2)))
                    = 2 * lw₀ + 2 * n + 8 * m' + 6 * len stk₂ + 47 := by oring
                  _ ≤ RPNStep := hstep_budget hlstk2_le (by norm_num)
              rw [len_adjoin] at s_popL1
              rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb₁) with rfl | rfl
              · -- `b₁ = 0`:
                have h01 : ((0 : V) + 1) = 1 := zero_add 1
                rw [h01] at s_popR1 s_popR2 s_cl s_popL1 ⊢
                rw [hif1_V, exits3_one] at s_popL1
                obtain ⟨hpop_c2, _, hpf_0, hpf_1⟩ :=
                  Installed.seq3_split hbr_c0 (by simp) (by simp) (by simp)
                have s_popL2 := popLeftBit_cons_execV hpop_c2 hsym₂ hb_tl2 (bL₀ - 1 + 1 + 1)
                  (chainRight [w₀, unaryCounter 0 n] rev2' bR_cl)
                have hstk_new : StkEnc ((0 * b₂) ∷ stk₂) (1 ∷ stk_tl2) := by
                  rw [zero_mul]
                  simpa using StkEnc_cons (by norm_num : (0 : V) < 2) hstk_tl2
                rcases hsym₂ with h2_1 | h2_2
                · rw [h2_1] at s_popR1 s_popR2 s_cl s_popL1 s_popL2 ⊢
                  rw [hif1_V, exits3_one] at s_popL2
                  obtain ⟨bR_p, s_pc⟩ := push_and_cr2 false hpf_0 hb_tl2
                    (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) bR_cl
                  simp only [Bool.false_eq_true, ↓reduceIte] at s_pc
                  exact finish_rpn hstk_new hsum' hrpn_eq
                    (run_comp2 (run_comp2 (run_comp s_popR1 s_popR2) s_cl s_popL1) s_popL2 s_pc) hs_conj
                · rw [h2_2] at s_popR1 s_popR2 s_cl s_popL1 s_popL2 ⊢
                  rw [hif2_V, exits3_two] at s_popL2
                  obtain ⟨bR_p, s_pc⟩ := push_and_cr2 false hpf_1 hb_tl2
                    (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) bR_cl
                  simp only [Bool.false_eq_true, ↓reduceIte] at s_pc
                  exact finish_rpn hstk_new hsum' hrpn_eq
                    (run_comp2 (run_comp2 (run_comp s_popR1 s_popR2) s_cl s_popL1) s_popL2 s_pc) hs_conj
              · -- `b₁ = 1`:
                rw [one_add_one_eq_two] at s_popR1 s_popR2 s_cl s_popL1 ⊢
                rw [hif2_V, exits3_two] at s_popL1
                obtain ⟨hpop_c2, _, hpf_0, hpt_1⟩ :=
                  Installed.seq3_split hbr_c1 (by simp) (by simp) (by simp)
                have s_popL2 := popLeftBit_cons_execV hpop_c2 hsym₂ hb_tl2 (bL₀ - 1 + 1 + 1)
                  (chainRight [w₀, unaryCounter 0 n] rev2' bR_cl)
                rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb₂) with rfl | rfl
                · have h01 : ((0 : V) + 1) = 1 := zero_add 1
                  rw [h01] at s_popR1 s_popR2 s_cl s_popL1 s_popL2 ⊢
                  rw [hif1_V, exits3_one] at s_popL2
                  obtain ⟨bR_p, s_pc⟩ := push_and_cr2 false hpf_0 hb_tl2
                    (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) bR_cl
                  simp only [Bool.false_eq_true, ↓reduceIte] at s_pc
                  have hstk_new : StkEnc ((1 * 0) ∷ stk₂) (1 ∷ stk_tl2) := by
                    rw [mul_zero]
                    simpa using StkEnc_cons (by norm_num : (0 : V) < 2) hstk_tl2
                  exact finish_rpn hstk_new hsum' hrpn_eq
                    (run_comp2 (run_comp2 (run_comp s_popR1 s_popR2) s_cl s_popL1) s_popL2 s_pc) hs_conj
                · rw [one_add_one_eq_two] at s_popR1 s_popR2 s_cl s_popL1 s_popL2 ⊢
                  rw [hif2_V, exits3_two] at s_popL2
                  obtain ⟨bR_p, s_pc⟩ := push_and_cr2 true hpt_1 hb_tl2
                    (bL₀ - 1 + 1 + 1 - 1 + 1 + 1) bR_cl
                  simp only [↓reduceIte] at s_pc
                  have hstk_new : StkEnc ((1 * 1) ∷ stk₂) (2 ∷ stk_tl2) := by
                    rw [mul_one]
                    simpa [one_add_one_eq_two] using StkEnc_cons (by norm_num : (1 : V) < 2) hstk_tl2
                  exact finish_rpn hstk_new hsum' hrpn_eq
                    (run_comp2 (run_comp2 (run_comp s_popR1 s_popR2) s_cl s_popL1) s_popL2 s_pc) hs_conj
        · -- Case `tok ≠ 1` and `tok ≠ 2` (`.falsum` or `.var k`: `tokB1 tok = 1`, `tokB0 tok = 1`):
          have hb1_ne2 : tokB1 tok = 1 := by classical simp [tokB1, htok2]
          rw [hb1_ne2] at s_popR1 ⊢
          have s_popR2 := popRightBit_snoc_execV hpopR2 hrev'_m (Or.inl rfl)
            (fieldsLeft [w₀, unaryCounter 0 n] (revApp stk_tape (blanksV bL₀))) (bR₀ - 1 + 1 + 1)
          have hif_r2 : (if (1 : V) = 2 then (2 : Fin 3) else 1) = 1 := by norm_num
          rw [hif_r2, exits3_one] at s_popR2
          obtain ⟨hcl2_p, hpc_f⟩ := Installed.seq_split hpushF_seq (by simp)
          obtain ⟨bR_cl, s_cl⟩ := crossLeft_execV [w₀, unaryCounter 0 n] hcl2_p hmid2
            (revApp stk_tape (blanksV bL₀)) rev2' (bR₀ - 1 + 1 + 1 - 1 + 1 + 1)
          simp only [entry_of_pos (crossLeft_len_pos (by simp : 0 < [w₀, unaryCounter 0 n].length)),
            exits1_app, midSteps, hw₀.1, huc_n.1, add_zero] at s_cl
          obtain ⟨bR_p, s_pc⟩ := push_and_cr2 false hpc_f hb_stk bL₀ bR_cl
          simp only [Bool.false_eq_true, ↓reduceIte] at s_pc
          have hstk_new : StkEnc (0 ∷ stk) (1 ∷ stk_tape) := by
            simpa using StkEnc_cons (by norm_num : (0 : V) < 2) hstk
          have hsum' : m' + len (0 ∷ stk) ≤ M₀ := by
            rw [len_adjoin, show m' + (len stk + 1) = (m' + 1) + len stk by oring]
            simpa [hlen_ts] using hsum
          have hs_pf : ((2 * (2 * m' + 1) + 7) + (2 * (2 * m') + 7) +
              ((lw₀ + 2) + (n + 1 + 2))) +
              ((2 * len stk + 5) + ((lw₀ + 2) + (n + 1 + 2))) ≤ RPNStep := by
            calc ((2 * (2 * m' + 1) + 7) + (2 * (2 * m') + 7) +
                  ((lw₀ + 2) + (n + 1 + 2))) +
                  ((2 * len stk + 5) + ((lw₀ + 2) + (n + 1 + 2)))
                = 2 * lw₀ + 2 * n + 8 * m' + 2 * len stk + 31 := by oring
              _ ≤ 2 * lw₀ + 2 * n + 8 * m' + (2 * len stk + 4 * len stk) + 31 :=
                  add_le_r (add_le_l le_self_add)
              _ = 2 * lw₀ + 2 * n + 8 * m' + 6 * len stk + 31 := by oring
              _ ≤ RPNStep := hstep_budget hlstk_le (by norm_num)
          exact finish_rpn hstk_new hsum' (rpnEval_tok_pushFalse htok1 htok2 ts stk)
            (run_comp2 (run_comp s_popR1 s_popR2) s_cl s_pc) hs_pf
  have hres := hinv (len rev₀) rev₀ rev2₀ 0 0 bL bR rfl hrev₀ StkEnc_zero (by simpa using hlen₀)
  simp only [revApp_nil] at hres
  have hm_step : (len rev₀ + 1) * RPNStep ≤ (M₀ + 1) * RPNStep :=
    mul_le_mul (add_le_r hlen₀) (le_refl _)
      z0 z0
  rcases hres with ⟨h0, t, bL', bR', ht, hrun⟩ | ⟨h1, stk_f, t, bL', bR', hstk_f, hlen_f, ht, hrun⟩
  · left
    refine ⟨h0, t, bL', bR', ?_, hrun⟩
    exact le_trans ht (add_le_r (add_le_r (add_le_r hm_step)))
  · right
    exact ⟨h1, stk_f, t, bL', bR', hstk_f, hlen_f, le_trans ht hm_step, hrun⟩

private theorem rpnEvalFromRev_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed rpnEvalFromRev p base exits)
    {rev₀ rev2₀ w₀ lw₀ n M₀ : V}
    (hrev₀ : RevEnc rev₀ rev2₀) (hlen₀ : len rev₀ ≤ M₀)
    (hw₀ : BinarySymbols w₀ lw₀) (hw₀_pos : 1 ≤ lw₀) (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ (M₀ + 2) * (2 * lw₀ + 8 * (3 * M₀ + n + 6) + 50) +
        8 * (3 * M₀ + n + 6) * (3 * M₀ + n + 6) + 3 * lw₀ + 60 ∧
      runP p (state (base : V)
          (fieldsLeft [w₀, unaryCounter 0 n] (blanksV bL)) 0
          (vecApp rev2₀ (blanksV bR))) t =
      anchorCfg (exits (rpnExitIdx (rpnEval rev₀ 0 ⟪1, 0⟫))) 0 bL' [w₀] 0 bR' := by
  let R := 3 * M₀ + n + 6
  let RPNStep := 2 * lw₀ + 8 * R + 50
  have huc_n : BinarySymbols (unaryCounter 0 n) (n + 1) := by
    simpa using unaryCounter_binarySymbols 0 n
  have hmid_u := validMid_singleton huc_n le_add_self
  have hmid_w := validMid_singleton hw₀ hw₀_pos
  obtain ⟨hloop, hg_l0, hpost⟩ := Installed.seq2_split h (by simp) (by simp)
  rcases rpnLoop_execV hloop hrev₀ hlen₀ hw₀ hw₀_pos bL bR with
    ⟨h0, t_l, bL₁, bR₁, ht_l, s_l⟩ |
    ⟨h1, stk_f, t_l, bL₁, bR₁, hstk_f, hlen_f, ht_l, s_l⟩
  · -- Loop took Exit 0 (`π₁ r = 0`, so `rpnExitIdx r = 0`):
    rw [exits2_zero] at s_l
    have sg0 := gotoExit_execV 0 hg_l0 (blanksV bL₁) 0 (chainRight [w₀] 0 bR₁) (by norm_num)
    have hex0 : rpnExitIdx (rpnEval rev₀ 0 ⟪1, 0⟫) = 0 :=
      rpnExitIdx_of_not fun hc => zero_ne_one (h0.symm.trans hc.1)
    rw [hex0]
    refine ⟨t_l + 1, bL₁, bR₁, ?_, run_comp s_l (by simpa [anchorCfg] using sg0)⟩
    calc t_l + 1
        ≤ ((M₀ + 1) * RPNStep + 6 * R * R + 2 * lw₀ + 30) + 1 := add_le_r ht_l
      _ ≤ ((M₀ + 1) * RPNStep + RPNStep) + (6 * R * R + 2 * R * R) + (2 * lw₀ + lw₀) + 60 := by
          rw [show ((M₀ + 1) * RPNStep + 6 * R * R + 2 * lw₀ + 30) + 1 =
                (M₀ + 1) * RPNStep + 6 * R * R + 2 * lw₀ + 31 by oring]
          exact add_le_add (add_le_add (add_le_add le_self_add le_self_add) le_self_add) (by norm_num)
      _ = (M₀ + 2) * RPNStep + 8 * R * R + 3 * lw₀ + 60 := by oring
  · -- Loop took Exit 1 (`π₁ r = 1`): wipe `unaryCounter 0 n` and inspect `stk_f`!
    rw [exits2_one] at s_l
    obtain ⟨hcl_u, hr_p1⟩ := Installed.seq_split hpost (by simp)
    obtain ⟨hwr_u, hr_p2⟩ := Installed.seq_split hr_p1 (by simp)
    obtain ⟨hcl_w, hinsp⟩ := Installed.seq_split hr_p2 (by simp)
    obtain ⟨hpop1, hg_i0, hbr_i1, hbr_i2⟩ :=
      Installed.seq3_split hinsp (by simp) (by simp) (by simp)
    obtain ⟨bR₂, s_clu⟩ := crossLeft_execV [unaryCounter 0 n] hcl_u hmid_u
      (revApp w₀ (0 ∷ revApp stk_f (blanksV bL₁))) 0 bR₁
    simp only [entry_of_pos (crossLeft_len_pos (by simp : 0 < [unaryCounter 0 n].length)),
      exits1_app, vecApp_nil, midSteps, huc_n.1, add_zero] at s_clu
    have hcr_u0 : chainRight [unaryCounter 0 n] 0 bR₂ = vecApp (unaryCounter 0 n) (blanksV bR₂) := by
      simp [chainRight, rightEnd]
    rw [hcr_u0] at s_clu
    obtain ⟨t_wr, bR₃, ht_wr, s_wru⟩ := wipeRight_execV hwr_u huc_n
      (revApp w₀ (0 ∷ revApp stk_f (blanksV bL₁))) bR₂
    rw [exits1_app] at s_wru
    obtain ⟨bR₄, s_clw⟩ := crossLeft_execV [w₀] hcl_w hmid_w (revApp stk_f (blanksV bL₁)) 0 bR₃
    simp only [entry_of_pos (crossLeft_len_pos (by simp : 0 < [w₀].length)),
      fieldsLeft, exits1_app, vecApp_nil, midSteps, hw₀.1, add_zero] at s_clw
    have s_pre_insp := run_comp2 (run_comp s_l (by simpa [fieldsLeft] using s_clu)) s_wru s_clw
    set r := rpnEval rev₀ 0 ⟪1, 0⟫
    set stk := π₂ r
    have hwr_R : t_wr ≤ R * R := by
      have hn_R : n + 1 + 4 ≤ R := by
        dsimp only [R]
        calc n + 1 + 4 ≤ n + 6 := by
              rw [show n + 1 + 4 = n + 5 by oring]; exact add_le_l (by norm_num)
          _ ≤ 3 * M₀ + (n + 6) := le_add_self
          _ = 3 * M₀ + n + 6 := by oring
      exact le_trans ht_wr (mul_sq_mono hn_R)
    have hpre_bound : ∀ {t_insp : V}, t_insp ≤ 2 * R * R + 25 →
        (t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + t_insp ≤
          (M₀ + 2) * RPNStep + 8 * R * R + 3 * lw₀ + 60 := by
      intro t_insp hti
      have hn_step : n + 1 + 2 ≤ RPNStep := by
        have hn8 : n ≤ 8 * R := by
          dsimp only [R]
          calc n ≤ n + (24 * M₀ + 7 * n + 48) := le_self_add
            _ = 8 * (3 * M₀ + n + 6) := by oring
        dsimp only [RPNStep]
        calc n + 1 + 2 = n + 3 := by oring
          _ ≤ 8 * R + 50 := add_le_add hn8 (by norm_num)
          _ ≤ 2 * lw₀ + (8 * R + 50) := le_add_self
          _ = 2 * lw₀ + 8 * R + 50 := by oring
      calc (t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + t_insp
          ≤ ((M₀ + 1) * RPNStep + RPNStep + R * R + (lw₀ + 2)) + (2 * R * R + 25) :=
            add_le_add (add_le_r (add_le_add (add_le_add ht_l hn_step) hwr_R)) hti
        _ = (M₀ + 2) * RPNStep + 3 * R * R + lw₀ + 27 := by oring
        _ ≤ (M₀ + 2) * RPNStep + (3 * R * R + 5 * R * R) + (lw₀ + 2 * lw₀) + 60 :=
            add_le_add (add_le_add (add_le_l le_self_add) le_self_add) (by norm_num)
        _ = (M₀ + 2) * RPNStep + 8 * R * R + 3 * lw₀ + 60 := by oring
    rcases nil_or_adjoin stk with hnil | ⟨b₁, stk₁, hstk_eq⟩
    · -- `stk = 0`:
      have hstk0 : stk_f = 0 := StkEnc_nil_inv (hnil ▸ hstk_f)
      rw [hstk0, revApp_nil] at s_pre_insp
      have hex0 : rpnExitIdx r = 0 := rpnExitIdx_of_not fun hc => hc.2.1 hnil
      rw [hex0]
      have sp1 := popLeftBit_nil_execV hpop1 bL₁ (chainRight [w₀] 0 bR₄)
      rw [exits3_zero] at sp1
      have sg0 := gotoExit_execV 0 hg_i0 (blanksV (bL₁ - 1 + 1)) 0
        (chainRight [w₀] 0 bR₄) (by norm_num)
      refine ⟨(t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + (5 + 1), bL₁ - 1 + 1, bR₄,
        hpre_bound (le_trans (by norm_num : (5 + 1 : V) ≤ 25) le_add_self),
        run_comp s_pre_insp (by simpa [anchorCfg] using run_comp sp1 sg0)⟩
    · -- `stk = b₁ ∷ stk₁`:
      obtain ⟨hb₁, stk_tl1, rfl, hstk_tl1⟩ := StkEnc_cons_inv (hstk_eq ▸ hstk_f)
      have hb_tl1 := StkEnc_binarySymbols hstk_tl1
      have hsym₁ : b₁ + 1 = 1 ∨ b₁ + 1 = 2 := by
        rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb₁) with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr one_add_one_eq_two
      have sp1 := popLeftBit_cons_execV hpop1 hsym₁ hb_tl1 bL₁ (chainRight [w₀] 0 bR₄)
      -- Helper for `stk₁ = b₂ ∷ stk₂` (non-singleton stack -> wipeLeft -> Exit 0):
      have wipe_multi : ∀ {bBr : Nat} {gi : Fin 3}
          (h_br : Installed
            (seq3 popLeftBit (gotoExit gi) (wipeLeft.retarget (fun _ => (0 : Fin 3)))
              (wipeLeft.retarget (fun _ => (0 : Fin 3))))
            p bBr exits)
          (hs_pre1 : runP p (state (base : V) (fieldsLeft [w₀, unaryCounter 0 n] (blanksV bL)) 0
              (vecApp rev2₀ (blanksV bR)))
            ((t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + (2 * len stk₁ + 7)) =
            state (bBr : V) (revApp stk_tl1 (blanksV (bL₁ - 1 + 1 + 1))) 0
              (chainRight [w₀] 0 bR₄))
          {b₂ stk₂ : V} (hstk₁ : stk₁ = b₂ ∷ stk₂),
          ∃ t bL' bR' : V,
            t ≤ (M₀ + 2) * RPNStep + 8 * R * R + 3 * lw₀ + 60 ∧
            runP p (state (base : V) (fieldsLeft [w₀, unaryCounter 0 n] (blanksV bL)) 0
                (vecApp rev2₀ (blanksV bR))) t =
            anchorCfg (exits (rpnExitIdx r)) 0 bL' [w₀] 0 bR' := by
        intro bBr gi h_br hs_pre1 b₂ stk₂ hstk₁
        obtain ⟨hb₂, stk_tl2, rfl, hstk_tl2⟩ := StkEnc_cons_inv (hstk₁ ▸ hstk_tl1)
        have hb_tl2 := StkEnc_binarySymbols hstk_tl2
        have hex0 : rpnExitIdx r = 0 := by
          have hsnd : sndIdx (π₂ r) ≠ 0 := by
            change sndIdx stk ≠ 0; rw [hstk_eq, hstk₁]; simp
          exact rpnExitIdx_of_not fun hc => hsnd hc.2.2.1
        rw [hex0]
        obtain ⟨hpop2, _, hwl_a, hwl_b⟩ :=
          Installed.seq3_split h_br (by simp) (by simp) (by simp)
        have hsym₂ : b₂ + 1 = 1 ∨ b₂ + 1 = 2 := by
          rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb₂) with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr one_add_one_eq_two
        have sp2 := popLeftBit_cons_execV hpop2 hsym₂ hb_tl2 (bL₁ - 1 + 1 + 1)
          (chainRight [w₀] 0 bR₄)
        have hlstk2_M : len stk₂ ≤ M₀ := by
          have hl_all : len (b₁ ∷ b₂ ∷ stk₂) ≤ M₀ := by rwa [← hstk₁, ← hstk_eq]
          calc len stk₂ ≤ len (b₁ ∷ b₂ ∷ stk₂) := by
                rw [len_adjoin, len_adjoin, add_assoc]; exact le_self_add
            _ ≤ M₀ := hl_all
        have h_insp_bound : ∀ {t_wl : V}, t_wl ≤ (len stk₂ + 4) * (len stk₂ + 4) →
            (2 * len (b₂ ∷ stk₂) + 7) + (2 * len stk₂ + 7) + t_wl ≤ 2 * R * R + 25 := by
          intro t_wl htwl
          have hwl_R : t_wl ≤ R * R := by
            have hle_R : len stk₂ + 4 ≤ R := by
              dsimp only [R]
              calc len stk₂ + 4 ≤ M₀ + 6 := add_le_add hlstk2_M (by norm_num)
                _ ≤ 3 * M₀ + n + 6 := le_add_eq (b := (2 * M₀ + n)) (by oring)
            exact le_trans htwl (mul_sq_mono hle_R)
          have hlin_R : 4 * len stk₂ ≤ R * R := by
            dsimp only [R]
            have h4 : 4 * len stk₂ ≤ 4 * M₀ := mlL hlstk2_M
            calc 4 * len stk₂ ≤ 4 * M₀ := h4
              _ ≤ 4 * M₀ + (9 * M₀ * M₀ + n * n + 6 * M₀ * n + 32 * M₀ + 12 * n + 36) :=
                  le_self_add
              _ = (3 * M₀ + n + 6) * (3 * M₀ + n + 6) := by oring
          rw [len_adjoin]
          calc (2 * (len stk₂ + 1) + 7) + (2 * len stk₂ + 7) + t_wl
              = 4 * len stk₂ + t_wl + 16 := by oring
            _ ≤ R * R + R * R + 25 := add_le_add (add_le_add hlin_R hwl_R) (by norm_num)
            _ = 2 * R * R + 25 := by oring
        rw [hstk₁] at hs_pre1
        rcases hsym₂ with h2_1 | h2_2
        · rw [h2_1] at hs_pre1 sp2
          rw [hif1_V, exits3_one] at sp2
          obtain ⟨t_wl, bL', ht_wl, swl⟩ := wipeLeft_execV hwl_a.retarget hb_tl2
            (bL₁ - 1 + 1 + 1 - 1 + 1 + 1) (chainRight [w₀] 0 bR₄)
          refine ⟨((t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + (2 * len (b₂ ∷ stk₂) + 7)) +
              (2 * len stk₂ + 7) + t_wl, bL', bR₄, ?_,
            run_comp2 hs_pre1 sp2 (by simpa [anchorCfg] using swl)⟩
          rw [show ((t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + (2 * len (b₂ ∷ stk₂) + 7)) +
              (2 * len stk₂ + 7) + t_wl =
            (t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) +
              ((2 * len (b₂ ∷ stk₂) + 7) + (2 * len stk₂ + 7) + t_wl) by oring]
          exact hpre_bound (h_insp_bound ht_wl)
        · rw [h2_2] at hs_pre1 sp2
          rw [hif2_V, exits3_two] at sp2
          obtain ⟨t_wl, bL', ht_wl, swl⟩ := wipeLeft_execV hwl_b.retarget hb_tl2
            (bL₁ - 1 + 1 + 1 - 1 + 1 + 1) (chainRight [w₀] 0 bR₄)
          refine ⟨((t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + (2 * len (b₂ ∷ stk₂) + 7)) +
              (2 * len stk₂ + 7) + t_wl, bL', bR₄, ?_,
            run_comp2 hs_pre1 sp2 (by simpa [anchorCfg] using swl)⟩
          rw [show ((t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + (2 * len (b₂ ∷ stk₂) + 7)) +
              (2 * len stk₂ + 7) + t_wl =
            (t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) +
              ((2 * len (b₂ ∷ stk₂) + 7) + (2 * len stk₂ + 7) + t_wl) by oring]
          exact hpre_bound (h_insp_bound ht_wl)
      rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb₁) with rfl | rfl
      · -- `b₁ = 0`:
        have h01 : ((0 : V) + 1) = 1 := zero_add 1
        rw [h01] at s_pre_insp sp1
        rw [hif1_V, exits3_one] at sp1
        rcases nil_or_adjoin stk₁ with rfl | ⟨b₂, stk₂, hstk₁⟩
        · obtain rfl := StkEnc_nil_inv hstk_tl1
          obtain ⟨hpop2, hg_1, _, _⟩ :=
            Installed.seq3_split hbr_i1 (by simp) (by simp) (by simp)
          have sp2 := popLeftBit_nil_execV hpop2 (bL₁ - 1 + 1 + 1) (chainRight [w₀] 0 bR₄)
          rw [exits3_zero] at sp2
          have sg1 := gotoExit_execV 1 hg_1 (blanksV (bL₁ - 1 + 1 + 1 - 1 + 1)) 0
            (chainRight [w₀] 0 bR₄) (by norm_num)
          have hex1 : rpnExitIdx r = 1 := by
            classical
            have hstk_r : π₂ r = (0 : V) ∷ 0 := hstk_eq
            have hc : π₁ r = 1 ∧ π₂ r ≠ 0 ∧ sndIdx (π₂ r) = 0 ∧ fstIdx (π₂ r) < 2 := by
              rw [hstk_r]; refine ⟨h1, by simp, by simp, by simp⟩
            have hf0 : fstIdx (π₂ r) = 0 := by rw [hstk_r]; simp
            rw [rpnExitIdx_of_valid hc, hf0, ite_eq_right_iff.mpr (fun h => absurd h zero_ne_one)]
          rw [hex1]
          simp only [len_nil, mul_zero, zero_add, revApp_nil] at sp1
          refine ⟨(t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + (7 + 5 + 1),
            bL₁ - 1 + 1 + 1 - 1 + 1, bR₄,
            hpre_bound (le_trans (by norm_num : (7 + 5 + 1 : V) ≤ 25) le_add_self),
            by
              rw [show (t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + (7 + 5 + 1) =
                (t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + 7 + 5 + 1 by oring]
              exact run_comp2 (run_comp s_pre_insp sp1) sp2 (by simpa [anchorCfg] using sg1)⟩
        · exact wipe_multi hbr_i1 (run_comp s_pre_insp sp1) hstk₁
      · -- `b₁ = 1`:
        rw [one_add_one_eq_two] at s_pre_insp sp1
        rw [hif2_V, exits3_two] at sp1
        rcases nil_or_adjoin stk₁ with rfl | ⟨b₂, stk₂, hstk₁⟩
        · obtain rfl := StkEnc_nil_inv hstk_tl1
          obtain ⟨hpop2, hg_2, _, _⟩ :=
            Installed.seq3_split hbr_i2 (by simp) (by simp) (by simp)
          have sp2 := popLeftBit_nil_execV hpop2 (bL₁ - 1 + 1 + 1) (chainRight [w₀] 0 bR₄)
          rw [exits3_zero] at sp2
          have sg2 := gotoExit_execV 2 hg_2 (blanksV (bL₁ - 1 + 1 + 1 - 1 + 1)) 0
            (chainRight [w₀] 0 bR₄) (by norm_num)
          have hex2 : rpnExitIdx r = 2 := by
            classical
            have hstk_r : π₂ r = (1 : V) ∷ 0 := hstk_eq
            have hc : π₁ r = 1 ∧ π₂ r ≠ 0 ∧ sndIdx (π₂ r) = 0 ∧ fstIdx (π₂ r) < 2 := by
              rw [hstk_r]; refine ⟨h1, by simp, by simp, by simp⟩
            have hf1 : fstIdx (π₂ r) = 1 := by rw [hstk_r]; simp
            rw [rpnExitIdx_of_valid hc, hf1]; simp
          rw [hex2]
          simp only [len_nil, mul_zero, zero_add, revApp_nil] at sp1
          refine ⟨(t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + (7 + 5 + 1),
            bL₁ - 1 + 1 + 1 - 1 + 1, bR₄,
            hpre_bound (le_trans (by norm_num : (7 + 5 + 1 : V) ≤ 25) le_add_self),
            by
              rw [show (t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + (7 + 5 + 1) =
                (t_l + (n + 1 + 2) + t_wr + (lw₀ + 2)) + 7 + 5 + 1 by oring]
              exact run_comp2 (run_comp s_pre_insp sp1) sp2 (by simpa [anchorCfg] using sg2)⟩
        · exact wipe_multi hbr_i2 (run_comp s_pre_insp sp1) hstk₁

private theorem evalZeroAssign_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed evalZeroAssign p base exits)
    (y : V) {w₀ lw₀ : V} (hw₀ : BinarySymbols w₀ lw₀) (hw₀_pos : 1 ≤ lw₀) (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ 256 * (WordNormalization.length y + lw₀ + 8) *
        (WordNormalization.length y + lw₀ + 8) ∧
      runP p (anchorCfg base (input y) bL [w₀] 0 bR) t =
      anchorCfg (exits (evalZeroExitIdx y)) 0 bL' [w₀] 0 bR' := by
  let lw := WordNormalization.length y
  have hy := input_binarySymbols y
  have htokOut_eq : tokOut y = π₂ (tokFrom (input y) (state 0 0 0 0) lw) := by
    rw [tokOut, tokIter_eq_tokFrom]
  obtain ⟨hp0, hg0_a, hrest⟩ := Installed.seq2_split h (by simp) (by simp)
  obtain ⟨hp1, hg0_b, hcr_rpn⟩ := Installed.seq2_split hrest (by simp) (by simp)
  obtain ⟨hcr2, hrpn⟩ := Installed.seq_split hcr_rpn (by simp)
  rcases phase0Parse_execV hp0 hy hw₀ hw₀_pos bL bR with
    ⟨hne1, t₀, bL₁, bR₁, ht₀, s₀⟩ |
    ⟨n, rem, mrem, t₀, bL₁, bR₁, hsum, hbrem, htok₀, ht₀, s₀⟩
  · -- `phase0Parse` Exit 0:
    rw [← htokOut_eq] at hne1
    rw [evalZeroExitIdx_of_label_ne_one hne1]
    rw [exits2_zero] at s₀
    have sg := gotoExit_execV 0 hg0_a (blanksV bL₁) 0 (chainRight [w₀] 0 bR₁) (by norm_num)
    refine ⟨t₀ + 1, bL₁, bR₁, ?_, run_comp s₀ (by simpa [anchorCfg] using sg)⟩
    calc t₀ + 1
        ≤ ((lw + 2) * (2 * lw₀ + 2 * lw + 20) + 4 * (lw + 5) * (lw + 5) + 2 * lw₀ + 25) + 1 :=
          add_le_r ht₀
      _ ≤ ((lw + 2) * (2 * lw₀ + 2 * lw + 20) + 4 * (lw + 5) * (lw + 5) + 2 * lw₀ + 25 + 1) +
            (250 * lw * lw + 510 * lw * lw₀ + 256 * lw₀ * lw₀ + 4032 * lw + 4090 * lw₀ + 16218) :=
          le_self_add
      _ = 256 * (lw + lw₀ + 8) * (lw + lw₀ + 8) := by oring
  · -- `phase0Parse` Exit 1:
    rw [exits2_one] at s₀
    have hn_le : n ≤ lw := le_trans le_self_add (le_trans le_self_add (le_of_eq hsum))
    have hmrem_le : mrem ≤ lw := le_trans le_add_self (le_of_eq hsum)
    have hS_le : 3 * mrem + n + 6 ≤ 4 * lw + 6 := by
      calc 3 * mrem + n + 6 ≤ 3 * lw + lw + 6 :=
            add_le_r (add_le_add (mlL hmrem_le) hn_le)
        _ = 4 * lw + 6 := by oring
    have hStep_le : 2 * lw₀ + 8 * (3 * mrem + n + 6) + 50 ≤ 2 * lw₀ + 32 * lw + 98 := by
      calc 2 * lw₀ + 8 * (3 * mrem + n + 6) + 50
          ≤ 2 * lw₀ + 8 * (4 * lw + 6) + 50 :=
            add_le_r (add_le_l (mlL hS_le))
        _ = 2 * lw₀ + 32 * lw + 98 := by oring
    rcases phase1Body_execV hp1 hbrem hw₀ hw₀_pos bL₁ bR₁ with
      ⟨hne1, t₁, bL₂, bR₂, ht₁, s₁⟩ |
      ⟨hlbl1, rev2', t₁, bL₂, bR₂, hrev2', hlen_rev, ht₁, s₁⟩
    · -- `phase1Body` Exit 0:
      have hlbl_ne : label (tokOut y) ≠ 1 := by rwa [htokOut_eq, htok₀]
      rw [evalZeroExitIdx_of_label_ne_one hlbl_ne]
      rw [exits2_zero] at s₁
      have sg := gotoExit_execV 0 hg0_b (blanksV bL₂) 0 (chainRight [w₀] 0 bR₂) (by norm_num)
      refine ⟨t₀ + t₁ + 1, bL₂, bR₂, ?_,
        run_comp2 s₀ s₁ (by simpa [anchorCfg] using sg)⟩
      have ht₁_lw : t₁ ≤ (lw + 1) * (2 * lw₀ + 32 * lw + 98) +
          4 * (4 * lw + 6) * (4 * lw + 6) + 2 * lw₀ + 35 := by
        have hm1 : (mrem + 1) * (2 * lw₀ + 8 * (3 * mrem + n + 6) + 50) ≤
            (lw + 1) * (2 * lw₀ + 32 * lw + 98) :=
          mul_le_mul (add_le_r hmrem_le) hStep_le
            z0 z0
        have hsq : 4 * (3 * mrem + n + 6) * (3 * mrem + n + 6) ≤
            4 * (4 * lw + 6) * (4 * lw + 6) := by
          rw [mul_assoc, mul_assoc]
          exact mlL (mul_sq_mono hS_le)
        exact le_trans ht₁ (add_le_r (add_le_r (add_le_add hm1 hsq)))
      calc t₀ + t₁ + 1
          ≤ (lw + 2) * (2 * lw₀ + 2 * lw + 20) +
              ((lw + 1) * (2 * lw₀ + 32 * lw + 98) +
                4 * (4 * lw + 6) * (4 * lw + 6) + 2 * lw₀ + 35) + 1 :=
            add_le_r (add_le_add ht₀ ht₁_lw)
        _ ≤ ((lw + 2) * (2 * lw₀ + 2 * lw + 20) +
              ((lw + 1) * (2 * lw₀ + 32 * lw + 98) +
                4 * (4 * lw + 6) * (4 * lw + 6) + 2 * lw₀ + 35) + 1) +
              (158 * lw * lw + 508 * lw * lw₀ + 256 * lw₀ * lw₀ + 3750 * lw + 4088 * lw₀ + 16066) :=
            le_self_add
        _ = 256 * (lw + lw₀ + 8) * (lw + lw₀ + 8) := by oring
    · -- `phase1Body` Exit 1 -> `crossRight 2` -> `rpnEvalFromRev`:
      rw [exits2_one] at s₁
      have hlbl_eq : label (tokOut y) = 1 := by rwa [htokOut_eq, htok₀]
      have hrt_eq : rightTape (π₂ (tokFrom rem (state 1 n 0 0) mrem)) = rightTape (tokOut y) := by
        rw [htokOut_eq, htok₀]
      rw [hrt_eq] at hrev2' hlen_rev
      have huc_n : BinarySymbols (unaryCounter 0 n) (n + 1) := by
        simpa using unaryCounter_binarySymbols 0 n
      obtain ⟨bR₃, s_cr2⟩ := crossRight_execV [w₀, unaryCounter 0 n] hcr2
        (validMid_pair hw₀ hw₀_pos huc_n le_add_self) (blanksV bL₂) rev2' bR₂
      simp only [entry_of_pos (crossRight_len_pos (by simp : 0 < [w₀, unaryCounter 0 n].length)),
        exits1_app, midSteps, hw₀.1, huc_n.1, add_zero] at s_cr2
      obtain ⟨t_rpn, bL', bR', ht_rpn, s_rpn⟩ := rpnEvalFromRev_execV hrpn
        hrev2' hlen_rev hw₀ hw₀_pos bL₂ bR₃
      rw [← rpnOut_eq_rpnEval (tokOut y) 0, rpnExitIdx_eq_evalZeroExitIdx hlbl_eq] at s_rpn
      refine ⟨t₀ + t₁ + ((lw₀ + 2) + (n + 1 + 2)) + t_rpn, bL', bR', ?_,
        run_comp2 (run_comp s₀ s₁) (by simpa [anchorCfg] using s_cr2) s_rpn⟩
      have ht₁_lw : t₁ ≤ (lw + 1) * (2 * lw₀ + 32 * lw + 98) :=
        le_trans ht₁ (mul_le_mul (add_le_r hmrem_le) hStep_le
          z0 z0)
      have hcr_lw : (lw₀ + 2) + (n + 1 + 2) ≤ lw₀ + lw + 5 := by
        rw [show (lw₀ + 2) + (n + 1 + 2) = lw₀ + n + 5 by oring]
        exact add_le_r (add_le_l hn_le)
      have htrpn_lw : t_rpn ≤ (lw + 2) * (2 * lw₀ + 32 * lw + 98) +
          8 * (4 * lw + 6) * (4 * lw + 6) + 3 * lw₀ + 60 := by
        have hm2 : (mrem + 2) * (2 * lw₀ + 8 * (3 * mrem + n + 6) + 50) ≤
            (lw + 2) * (2 * lw₀ + 32 * lw + 98) :=
          mul_le_mul (add_le_r hmrem_le) hStep_le
            z0 z0
        have hsq8 : 8 * (3 * mrem + n + 6) * (3 * mrem + n + 6) ≤
            8 * (4 * lw + 6) * (4 * lw + 6) := by
          rw [mul_assoc, mul_assoc]
          exact mlL (mul_sq_mono hS_le)
        exact le_trans ht_rpn (add_le_r (add_le_r (add_le_add hm2 hsq8)))
      calc t₀ + t₁ + ((lw₀ + 2) + (n + 1 + 2)) + t_rpn
          ≤ (lw + 2) * (2 * lw₀ + 2 * lw + 20) +
              (lw + 1) * (2 * lw₀ + 32 * lw + 98) +
              (lw₀ + lw + 5) +
              ((lw + 2) * (2 * lw₀ + 32 * lw + 98) +
                8 * (4 * lw + 6) * (4 * lw + 6) + 3 * lw₀ + 60) :=
            add_le_add (add_le_add (add_le_add ht₀ ht₁_lw) hcr_lw) htrpn_lw
        _ ≤ ((lw + 2) * (2 * lw₀ + 2 * lw + 20) +
              (lw + 1) * (2 * lw₀ + 32 * lw + 98) +
              (lw₀ + lw + 5) +
              ((lw + 2) * (2 * lw₀ + 32 * lw + 98) +
                8 * (4 * lw + 6) * (4 * lw + 6) + 3 * lw₀ + 60)) +
              (62 * lw * lw + 506 * lw * lw₀ + 256 * lw₀ * lw₀ + 3395 * lw + 4082 * lw₀ + 15697) :=
            le_self_add
        _ = 256 * (lw + lw₀ + 8) * (lw + lw₀ + 8) := by oring

/-! ### Fuel-Bounded Simulator (`simBounded`) in `Peano` -/

private theorem buildFuelPre_len_pos : 0 < buildFuelPre.len := by simp [buildFuelPre]
private theorem buildFuelPost_len_pos : 0 < buildFuelPost.len := by simp [buildFuelPost]
private theorem buildFuelUnary_len_pos (c k : Nat) : 0 < (buildFuelUnary c k).len := by
  simp [buildFuelUnary, buildFuelPre_len_pos]
private theorem encodeRightToRSim_len_pos (d : Nat) : 0 < (encodeRightToRSim d).len := by
  simp [encodeRightToRSim]
private theorem pushUnaryIdx_len_pos (idx : Nat) : 0 < (pushUnaryIdx idx).len := by
  simp [pushUnaryIdx]
private theorem initSimFromTail_len_pos (idx0 : Nat) : 0 < (initSimFromTail idx0).len := by
  simp [initSimFromTail, pushUnaryIdx_len_pos]
private theorem initSimTape_len_pos : 0 < initSimTape.len := by simp [initSimTape]
private theorem pushLeftSym_len_pos (h : BinaryMachine.Symbol) : 0 < (pushLeftSym h).len := by
  cases h with
  | none => simp [pushLeftSym]
  | some b => cases b <;> simp [pushLeftSym]
private theorem pushRightSym_len_pos (h : BinaryMachine.Symbol) : 0 < (pushRightSym h).len := by
  cases h with
  | none => simp [pushRightSym]
  | some b => cases b <;> simp [pushRightSym]
private theorem popLeftSym_len_pos : 0 < popLeftSym.len := by simp [popLeftSym]
private theorem popRightSym_len_pos : 0 < popRightSym.len := by simp [popRightSym]
private theorem simExecActive_len_pos (h : BinaryMachine.Symbol) (q' op : Nat) :
    0 < (simExecActive h q' op).len := by
  unfold simExecActive
  split_ifs <;> simp [pushRightSym_len_pos, pushLeftSym_len_pos, pushUnaryIdx_len_pos]
private theorem simHandleIdx_len_pos (p : BinaryMachine.Program) (idx : Nat) :
    0 < (simHandleIdx p idx).len := by
  dsimp only [simHandleIdx]
  rcases BinaryMachine.lookup p (idx / 3) (symOfMod3 (idx % 3)) with _ | ⟨q', op⟩
  · exact cleanSimExit_len_pos 0
  · dsimp only
    split_ifs <;> simp [cleanSimExit_len_pos]
private theorem simDispatchList_len_pos (p : BinaryMachine.Program) :
    ∀ xs : List Nat, 0 < (simDispatchList p xs).len
  | [] => cleanSimExit_len_pos 0
  | _ :: _ => by simp [simDispatchList]

attribute [local simp] mulAccStep_len_pos buildFuelPre_len_pos buildFuelPost_len_pos
  buildFuelUnary_len_pos encodeRightToRSim_len_pos pushUnaryIdx_len_pos
  initSimFromTail_len_pos initSimTape_len_pos pushLeftSym_len_pos pushRightSym_len_pos
  popLeftSym_len_pos popRightSym_len_pos cleanSimExit_len_pos simExecActive_len_pos
  simHandleIdx_len_pos simDispatchList_len_pos

private theorem validMid_cons {w lw : V} {ws : List V}
    (hw : BinarySymbols w lw) (hpos : 1 ≤ lw) (hws : ValidMid ws) :
    ValidMid (w :: ws) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hmem
  · rw [hw.1]; exact ⟨hw, hpos⟩
  · exact hws u hmem

private theorem anchorCfg_three_zero (q : Nat) (u bL w₀ w₁ : V) {w₂ : V} (hw₂ : w₂ ≠ 0) (bR : V) :
    anchorCfg q u bL [w₀, w₁, w₂] 0 bR = anchorCfg q u bL [w₀, w₁] w₂ bR := by
  simp [anchorCfg, chainRight, rightEnd, hw₂]

private theorem repPushTwos_execV [V↓[ℒₒᵣ] ⊧* Peano] :
    ∀ (c : Nat) {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat},
      Installed (repSeq c (pushLeftBit true)) p base exits →
      ∀ {u mu : V}, BinarySymbols u mu → ∀ (bL R : V),
        ∃ t bL' : V,
          t ≤ (c : V) * (2 * (mu + (c : V)) + 5) ∧
          runP p (state (entry (repSeq c (pushLeftBit true)) base exits : V)
              (revApp u (blanksV bL)) 0 R) t =
          state (exits 0 : V) (revApp (repeatCons 2 (c : V) u) (blanksV bL')) 0 R
  | 0, _, base, exits, _, u, _, _, bL, R =>
      ⟨0, bL, by simp, by simp [repSeq]⟩
  | c + 1, p, base, exits, h, u, mu, hu, bL, R => by
      have hent : entry (repSeq (c + 1) (pushLeftBit true)) base exits = base := by
        simp [repSeq]
      have hp1 := h.seq_left (Or.inl (by decide))
      have s1 := pushLeftBit_execV true hp1 hu bL R
      simp only [↓reduceIte, exits1_app] at s1
      have hu1 : BinarySymbols (2 ∷ u) (mu + 1) :=
        (binarySymbols_succ _ _).mpr ⟨1, by norm_num, u, by simp [one_add_one_eq_two], hu⟩
      obtain ⟨t', bL', ht', s2⟩ := repPushTwos_execV c h.seq_right hu1 (bL - 1) R
      have hrep_eq : repeatCons 2 (c : V) (2 ∷ u) = repeatCons 2 (((c + 1 : Nat) : V)) u := by
        rw [Nat.cast_add, Nat.cast_one, repeatCons_comm_V, ← repeatCons_succ]
      rw [hrep_eq] at s2
      rw [hent]
      refine ⟨(2 * mu + 5) + t', bL', ?_, run_comp s1 s2⟩
      rw [Nat.cast_add, Nat.cast_one]
      have h1 : 2 * mu + 5 ≤ 2 * (mu + ((c : V) + 1)) + 5 := by
        refine add_le_r (mlL ?_)
        exact le_self_add
      have h2 : (c : V) * (2 * ((mu + 1) + (c : V)) + 5) =
          (c : V) * (2 * (mu + ((c : V) + 1)) + 5) := by oring
      rw [h2] at ht'
      calc (2 * mu + 5) + t'
          ≤ (2 * (mu + ((c : V) + 1)) + 5) + (c : V) * (2 * (mu + ((c : V) + 1)) + 5) :=
            add_le_add h1 ht'
        _ = ((c : V) + 1) * (2 * (mu + ((c : V) + 1)) + 5) := by oring

private theorem pushUnaryIdx_execV [V↓[ℒₒᵣ] ⊧* Peano] (idx : Nat)
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pushUnaryIdx idx) p base exits)
    {u mu : V} (hu : BinarySymbols u mu) (bL R : V) :
    ∃ t bL' : V,
      t ≤ ((idx : V) + 1) * (2 * (mu + (idx : V) + 1) + 5) ∧
      runP p (state (base : V) (revApp u (blanksV bL)) 0 R) t =
      state (exits 0 : V) (revApp (repeatCons 2 (idx : V) (1 ∷ u)) (blanksV bL')) 0 R := by
  have hp0 := h.seq_left (Or.inl (by decide))
  have s0 := pushLeftBit_execV false hp0 hu bL R
  simp only [Bool.false_eq_true, ↓reduceIte, exits1_app] at s0
  have hu1 : BinarySymbols (1 ∷ u) (mu + 1) :=
    (binarySymbols_succ _ _).mpr ⟨0, by norm_num, u, by simp, hu⟩
  obtain ⟨t', bL', ht', s1⟩ := repPushTwos_execV idx h.seq_right hu1 (bL - 1) R
  refine ⟨(2 * mu + 5) + t', bL', ?_, run_comp s0 s1⟩
  have h1 : 2 * mu + 5 ≤ 2 * (mu + (idx : V) + 1) + 5 := by
    refine add_le_r (mlL ?_)
    calc mu ≤ mu + (idx : V) := le_self_add
      _ ≤ mu + (idx : V) + 1 := le_self_add
  have h2 : (idx : V) * (2 * ((mu + 1) + (idx : V)) + 5) =
      (idx : V) * (2 * (mu + (idx : V) + 1) + 5) := by oring
  rw [h2] at ht'
  calc (2 * mu + 5) + t'
      ≤ (2 * (mu + (idx : V) + 1) + 5) + (idx : V) * (2 * (mu + (idx : V) + 1) + 5) :=
        add_le_add h1 ht'
    _ = ((idx : V) + 1) * (2 * (mu + (idx : V) + 1) + 5) := by oring

private theorem buildFuelPre_loop_definable (bLoop bExit : Nat) (ep lq Step3 : V) (mid3 : List V) :
    Language.DefinablePred ℒₒᵣ fun m : V =>
      ∀ u k_acc bL₀ bR₀ : V,
        BinarySymbols u m → m + k_acc = lq →
        ∃ t bL' bR' : V,
          t ≤ (m + 1) * Step3 ∧
          ArithmeticExecution.run ep
            (anchorCfg bLoop u bL₀ mid3 (repeatCons 2 k_acc 0) bR₀) t =
          anchorCfg bExit 0 bL' mid3 (repeatCons 2 lq 0) bR' := by
  change DPred _; fast_pred

private theorem buildFuelPre_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed buildFuelPre p base exits)
    {w_cur lw_cur w_x lw_x w_q lq : V}
    (hw_cur : BinarySymbols w_cur lw_cur) (hcur_pos : 1 ≤ lw_cur)
    (hw_x : BinarySymbols w_x lw_x) (hx_pos : 1 ≤ lw_x)
    (hw_q : BinarySymbols w_q lq) (hq_pos : 1 ≤ lq) (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ 24 * (lw_cur + lw_x + lq + 6) * (lw_cur + lw_x + lq + 6) ∧
      runP p (anchorCfg base 0 bL [w_cur, w_x] w_q bR) t =
      anchorCfg (exits 0) 0 bL' [unaryCounter 0 (lq + 1), w_q, w_cur, w_x] 0 bR' := by
  let M := lw_cur + lw_x + lq + 6
  have hmid2 := validMid_pair hw_cur hcur_pos hw_x hx_pos
  have hmid3 := validMid_cons hw_q hq_pos hmid2
  have hms2 : midSteps [w_cur, w_x] = lw_cur + lw_x + 4 := by
    simp [midSteps, hw_cur.1, hw_x.1]; oring
  have hms3 : midSteps [w_q, w_cur, w_x] = M := by
    dsimp only [M]; simp [midSteps, hw_q.1, hw_cur.1, hw_x.1]; oring
  obtain ⟨hmrl2, hr1⟩ := Installed.seq_split h (by simp)
  obtain ⟨hcl1a, hr2⟩ := Installed.seq_split hr1 (by simp)
  obtain ⟨hcopy, hr3⟩ := Installed.seq_split hr2 (by simp)
  obtain ⟨hloop, hr4⟩ := Installed.seq_split hr3 (by simp)
  obtain ⟨hem1, hr5⟩ := Installed.seq_split hr4 (by simp)
  obtain ⟨hem2, hr6⟩ := Installed.seq_split hr5 (by simp)
  obtain ⟨hmrl3, hcl1b⟩ := Installed.seq_split hr6 (by simp)
  -- 1. `moveRightToLeft 2`:
  obtain ⟨t₁, bL₁, bR₁, ht₁, s₁⟩ := moveRightToLeft_execV [w_cur, w_x] (by simp) hmrl2 hmid2 hw_q bL bR
  rw [exits1_app] at s₁
  rw [hms2] at ht₁
  -- 2. `crossLeft 1`:
  have hw_q_len : BinarySymbols w_q (len w_q) := by rwa [hw_q.1]
  obtain ⟨bR₂, s₂⟩ := crossLeft_one_shift hcl1a hw_q_len bL₁ [w_cur, w_x] 0 bR₁
  rw [exits1_app, hw_q.1] at s₂
  -- 3. `copyNextToLeft`:
  obtain ⟨t₃, bL₃, bR₃, ht₃, s₃⟩ := copyNextToLeft_execV hcopy hw_q (bL₁ - 1) [w_cur, w_x] 0 bR₂
  rw [exits1_app] at s₃
  -- 4. Unary conversion loop:
  set bLoop := base + (moveRightToLeft 2).len + (crossLeft 1).len + copyNextToLeft.len
  set bAfterLoop := bLoop + (Block.loop (seq3 popLeftBit (gotoExit 0)
    ((emitRight 3 true).retarget (fun _ => 1))
    ((emitRight 3 true).retarget (fun _ => 1)))).len
  obtain ⟨hpop, hg0, hc1, hc2⟩ := Installed.seq3_split (hloop.loop (by simp))
    (by simp) (by simp) (by simp)
  let Step3 := 2 * M + 4 * lq + 14
  have hloop_inv : ∀ m : V, ∀ u k_acc bL₀ bR₀ : V,
      BinarySymbols u m → m + k_acc = lq →
      ∃ t bL' bR' : V,
        t ≤ (m + 1) * Step3 ∧
        runP p (anchorCfg bLoop u bL₀ [w_q, w_cur, w_x] (repeatCons 2 k_acc 0) bR₀) t =
        anchorCfg bAfterLoop 0 bL' [w_q, w_cur, w_x] (repeatCons 2 lq 0) bR' := by
    intro m
    induction m using peano_induction
    · exact buildFuelPre_loop_definable bLoop bAfterLoop _ lq Step3 [w_q, w_cur, w_x]
    case zero =>
      intro u k_acc bL₀ bR₀ hu hsum
      obtain rfl : u = 0 := (binarySymbols_zero u).mp hu
      have hk_eq : k_acc = lq := by simpa using hsum
      rw [hk_eq]
      have sp := popLeftBit_nil_execV hpop bL₀ (chainRight [w_q, w_cur, w_x] (repeatCons 2 lq 0) bR₀)
      rw [exits3_zero] at sp
      have sg := gotoExit_execV 0 hg0 (blanksV (bL₀ - 1 + 1)) 0
        (chainRight [w_q, w_cur, w_x] (repeatCons 2 lq 0) bR₀) (by norm_num)
      rw [exits2_zero, exits1_app] at sg
      refine ⟨5 + 1, bL₀ - 1 + 1, bR₀, ?_, by simpa [anchorCfg] using run_comp sp sg⟩
      dsimp only [Step3]
      calc (5 + 1 : V) ≤ 14 := by norm_num
        _ ≤ (2 * M + 4 * lq) + 14 := le_add_self
        _ = (0 + 1) * (2 * M + 4 * lq + 14) := by oring
    case succ m' ih =>
      intro u k_acc bL₀ bR₀ hu hsum
      obtain ⟨b0, hb0, u', rfl, hu'⟩ := (binarySymbols_succ u m').mp hu
      have hsym : b0 + 1 = 1 ∨ b0 + 1 = 2 := by
        rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb0) with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr one_add_one_eq_two
      have sp := popLeftBit_cons_execV hpop hsym hu' bL₀
        (chainRight [w_q, w_cur, w_x] (repeatCons 2 k_acc 0) bR₀)
      have hsum' : m' + (k_acc + 1) = lq := by
        calc m' + (k_acc + 1) = (m' + 1) + k_acc := by oring
          _ = lq := hsum
      have hrep_k := binarySymbols_repeatCons (Or.inr rfl) k_acc
      obtain ⟨bR₁', s_iter⟩ : ∃ bR₁' : V,
          runP p (anchorCfg bLoop ((b0 + 1) ∷ u') bL₀ [w_q, w_cur, w_x] (repeatCons 2 k_acc 0) bR₀)
            ((2 * m' + 7) + (2 * M + 2 * k_acc + 5)) =
          anchorCfg bLoop u' (bL₀ - 1 + 1 + 1) [w_q, w_cur, w_x] (repeatCons 2 (k_acc + 1) 0) bR₁' := by
        rcases hsym with h1 | h2
        · rw [h1] at sp ⊢
          have hif : (if (1 : V) = 2 then (2 : Fin 3) else 1) = 1 := by norm_num
          rw [hif, exits3_one] at sp
          obtain ⟨bR₁', sem⟩ := emitRight_anchor_execV true [w_q, w_cur, w_x] hc1.retarget hmid3
            hrep_k u' (bL₀ - 1 + 1 + 1) bR₀
          simp only [hms3, ↓reduceIte, concat_repeatCons, exits2_one] at sem
          exact ⟨bR₁', run_comp sp sem⟩
        · rw [h2] at sp ⊢
          have hif : (if (2 : V) = 2 then (2 : Fin 3) else 1) = 2 := by simp
          rw [hif, exits3_two] at sp
          obtain ⟨bR₁', sem⟩ := emitRight_anchor_execV true [w_q, w_cur, w_x] hc2.retarget hmid3
            hrep_k u' (bL₀ - 1 + 1 + 1) bR₀
          simp only [hms3, ↓reduceIte, concat_repeatCons, exits2_one] at sem
          exact ⟨bR₁', run_comp sp sem⟩
      obtain ⟨t', bL', bR', ht', hrun'⟩ := ih u' (k_acc + 1) (bL₀ - 1 + 1 + 1) bR₁' hu' hsum'
      refine ⟨((2 * m' + 7) + (2 * M + 2 * k_acc + 5)) + t', bL', bR', ?_, run_comp s_iter hrun'⟩
      have hstep_le : (2 * m' + 7) + (2 * M + 2 * k_acc + 5) ≤ Step3 := by
        dsimp only [Step3]
        have hmk : m' + k_acc ≤ lq := by
          calc m' + k_acc ≤ m' + k_acc + 1 := le_self_add
            _ = (m' + 1) + k_acc := by oring
            _ = lq := hsum
        calc (2 * m' + 7) + (2 * M + 2 * k_acc + 5)
            = 2 * M + 2 * (m' + k_acc) + 12 := by oring
          _ ≤ 2 * M + 2 * lq + 14 :=
              add_le_add (add_le_l (mlL hmk)) (by norm_num)
          _ ≤ 2 * M + 4 * lq + 14 := le_add_eq (b := 2 * lq) (by oring)
      calc ((2 * m' + 7) + (2 * M + 2 * k_acc + 5)) + t'
          ≤ Step3 + (m' + 1) * Step3 := add_le_add hstep_le ht'
        _ = (m' + 1 + 1) * Step3 := by oring
  obtain ⟨t₄, bL₄, bR₄, ht₄, s₄⟩ := hloop_inv lq w_q 0 bL₃ bR₃ hw_q (by simp)
  rw [repeatCons_zero] at s₄
  -- 5. Two `emitRight 3 true` calls:
  obtain ⟨bR₅, s₅⟩ := emitRight_anchor_execV true [w_q, w_cur, w_x] hem1 hmid3
    (binarySymbols_repeatCons (Or.inr rfl) lq) 0 bL₄ bR₄
  simp only [hms3, ↓reduceIte, concat_repeatCons, exits1_app] at s₅
  obtain ⟨bR₆, s₆⟩ := emitRight_anchor_execV true [w_q, w_cur, w_x] hem2 hmid3
    (binarySymbols_repeatCons (Or.inr rfl) (lq + 1)) 0 bL₄ bR₅
  have huc_eq : repeatCons 2 (lq + 1 + 1) 0 = unaryCounter 0 (lq + 1) := by simp [unaryCounter]
  simp only [hms3, ↓reduceIte, concat_repeatCons, huc_eq, exits1_app] at s₆
  -- 6. `moveRightToLeft 3`:
  have huc_bs : BinarySymbols (unaryCounter 0 (lq + 1)) (lq + 2) := by
    have h0 := unaryCounter_binarySymbols 0 (lq + 1)
    rwa [show (0 : V) + (lq + 1) + 1 = lq + 2 by oring] at h0
  obtain ⟨t₇, bL₇, bR₇, ht₇, s₇⟩ := moveRightToLeft_execV [w_q, w_cur, w_x] (by simp)
    hmrl3 hmid3 huc_bs bL₄ bR₆
  rw [exits1_app] at s₇
  rw [hms3] at ht₇
  -- 7. `crossLeft 1`:
  have huc_len : BinarySymbols (unaryCounter 0 (lq + 1)) (len (unaryCounter 0 (lq + 1))) := by
    rwa [huc_bs.1]
  obtain ⟨bR₈, s₈⟩ := crossLeft_one_shift hcl1b huc_len bL₇ [w_q, w_cur, w_x] 0 bR₇
  rw [huc_bs.1] at s₈
  refine ⟨t₁ + (lq + 2) + t₃ + t₄ + (2 * M + 2 * lq + 5) + (2 * M + 2 * (lq + 1) + 5) +
      t₇ + (lq + 2 + 2), bL₇ - 1, bR₈, ?_,
    run_comp2 (run_comp2 (run_comp2 (run_comp s₁ s₂) s₃ s₄) s₅ s₆) s₇ s₈⟩
  set S := lw_cur + lw_x
  rw [show lw_cur + lw_x + lq + 6 = S + lq + 6 by dsimp only [S]]
  exact scc_fuelPre_bound ht₁ ht₃ ht₄ ht₇


private theorem mulAccInner_ind_definable (bIn bOut : Nat) (ep B P_out InStep u bL w_q w_cur w_x : V) :
    Language.DefinablePred ℒₒᵣ fun r : V =>
      ∀ m acc bR₀ : V,
        m + r = B → acc + r ≤ P_out →
        ∃ t bR' : V,
          t ≤ (r + 1) * InStep ∧
          ArithmeticExecution.run ep
            (anchorCfg bIn u bL [unaryCounter m r, w_q, w_cur, w_x] (repeatCons 2 acc 0) bR₀) t =
          anchorCfg bOut u bL [unaryCounter 0 B, w_q, w_cur, w_x] (repeatCons 2 (acc + r) 0) bR' := by
  dsimp only [anchorCfg, chainRight]; change DPred _; fast_pred

private theorem mulAccOuter_ind_definable (bLoop bExit : Nat)
    (ep B P_out InStep OutTail w_q w_cur w_x : V) :
    Language.DefinablePred ℒₒᵣ fun A : V =>
      ∀ acc bL₀ bR₀ : V,
        A * B + acc = P_out →
        ∃ t bL' bR' : V,
          t ≤ A * (B + 2) * InStep + OutTail ∧
          ArithmeticExecution.run ep
            (anchorCfg bLoop (repeatCons 2 A 0) bL₀
              [unaryCounter 0 B, w_q, w_cur, w_x] (repeatCons 2 acc 0) bR₀) t =
          anchorCfg bExit (repeatCons 2 P_out 0) bL'
            [unaryCounter 0 B, w_q, w_cur, w_x] 0 bR' := by
  change DPred _; fast_pred

private theorem mulAccStep_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed mulAccStep p base exits)
    {w_cur lw_cur w_x lw_x w_q lq : V}
    (hw_cur : BinarySymbols w_cur lw_cur) (hcur_pos : 1 ≤ lw_cur)
    (hw_x : BinarySymbols w_x lw_x) (hx_pos : 1 ≤ lw_x)
    (hw_q : BinarySymbols w_q lq) (hq_pos : 1 ≤ lq)
    (A₀ H : V) (hAH : A₀ * (lq + 1) ≤ H) (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ 64 * (H + lw_cur + lw_x + lq + 8) * (H + lw_cur + lw_x + lq + 8) ∧
      runP p (anchorCfg base (repeatCons 2 A₀ 0) bL
          [unaryCounter 0 (lq + 1), w_q, w_cur, w_x] 0 bR) t =
      anchorCfg (exits 0) (repeatCons 2 (A₀ * (lq + 1)) 0) bL'
        [unaryCounter 0 (lq + 1), w_q, w_cur, w_x] 0 bR' := by
  let B := lq + 1
  let P_out := A₀ * B
  let M := lw_cur + lw_x + lq + 6
  let InStep := 2 * M + 6 * lq + 2 * P_out + 24
  let OutTail := (P_out + 2) * (2 * (M + lq + 4) + 2 * P_out + 14) + 5
  have hmid3 := validMid_cons hw_q hq_pos (validMid_pair hw_cur hcur_pos hw_x hx_pos)
  have hmid4 : ∀ m r : V, m + r = B → ValidMid [unaryCounter m r, w_q, w_cur, w_x] := by
    intro m r hmr
    have huc : BinarySymbols (unaryCounter m r) (B + 1) := by
      simpa [hmr] using unaryCounter_binarySymbols m r
    exact validMid_cons huc le_add_self hmid3
  have hms4 : ∀ m r : V, m + r = B →
      midSteps [unaryCounter m r, w_q, w_cur, w_x] = M + lq + 4 := by
    intro m r hmr
    have huc : BinarySymbols (unaryCounter m r) (B + 1) := by
      simpa [hmr] using unaryCounter_binarySymbols m r
    dsimp only [M, B]; simp [midSteps, huc.1, hw_q.1, hw_cur.1, hw_x.1]; oring
  obtain ⟨hpop, hc0, hg0, hinner_ret⟩ := Installed.seq3_split (h.loop (by simp))
    (by simp) (by simp) (by simp)
  set bIn := base + popLeftBit.len + ((moveRightToLeft 4).retarget (fun _ => (0 : Fin 2))).len +
    (gotoExit (0 : Fin 2)).len
  obtain ⟨hmark, hrest_ones, hemit4⟩ := Installed.seq2_split
    ((hinner_ret.retarget).loop (by simp)) (by simp) (by simp)
  have hinner : ∀ (u bL₀ : V) (r : V), ∀ m acc bR₀ : V,
      m + r = B → acc + r ≤ P_out →
      ∃ t bR' : V,
        t ≤ (r + 1) * InStep ∧
        runP p (anchorCfg bIn u bL₀ [unaryCounter m r, w_q, w_cur, w_x] (repeatCons 2 acc 0) bR₀) t =
        anchorCfg base u bL₀ [unaryCounter 0 B, w_q, w_cur, w_x] (repeatCons 2 (acc + r) 0) bR' := by
    intro u bL₀ r
    induction r using peano_induction
    · exact mulAccInner_ind_definable bIn base _ B P_out InStep u bL₀ w_q w_cur w_x
    case zero =>
      intro m acc bR₀ hmr _
      have hm_eq : m = B := by simpa using hmr
      subst hm_eq
      obtain ⟨bR₁, sm⟩ := (markOneTwo_execV hmark B 0 u bL₀ [w_q, w_cur, w_x]
        (repeatCons 2 acc 0) bR₀).1 rfl
      rw [exits2_zero] at sm
      have hucB : BinarySymbols (unaryCounter B 0) (B + 1) := by
        simpa using unaryCounter_binarySymbols B 0
      obtain ⟨t_ro, bR', ht_ro, sro⟩ := restoreOnes_execV hrest_ones.retarget hucB
        u bL₀ [w_q, w_cur, w_x] (repeatCons 2 acc 0) bR₁
      have huc0B : repeatCons 2 (B + 1) 0 = unaryCounter 0 B := by simp [unaryCounter]
      rw [exits2_zero, exits2_one, huc0B] at sro
      refine ⟨(3 * B + 5) + t_ro, bR', ?_, by simpa using run_comp sm sro⟩
      dsimp only [InStep, B]
      calc (3 * (lq + 1) + 5) + t_ro
          ≤ (3 * (lq + 1) + 5) + (3 * (lq + 1 + 1) + 3) := add_le_l ht_ro
        _ ≤ (0 + 1) * (2 * M + 6 * lq + 2 * P_out + 24) := le_add_eq (b := (2 * M + 2 * P_out + 7)) (by oring)
    case succ r' ih =>
      intro m acc bR₀ hmr hacc
      have sm := (markOneTwo_execV hmark m (r' + 1) u bL₀ [w_q, w_cur, w_x]
        (repeatCons 2 acc 0) bR₀).2 r' rfl
      rw [exits2_one] at sm
      have hmr' : (m + 1) + r' = B := by calc (m + 1) + r' = m + (r' + 1) := by oring
        _ = B := hmr
      obtain ⟨bR₁, sem⟩ := emitRight_anchor_execV true [unaryCounter (m + 1) r', w_q, w_cur, w_x]
        hemit4.retarget (hmid4 (m + 1) r' hmr')
        (binarySymbols_repeatCons (Or.inr rfl) acc) u bL₀ bR₀
      simp only [hms4 (m + 1) r' hmr', ↓reduceIte, concat_repeatCons, exits2_one] at sem
      have hacc' : (acc + 1) + r' ≤ P_out := by
        calc (acc + 1) + r' = acc + (r' + 1) := by oring
          _ ≤ P_out := hacc
      obtain ⟨t', bR', ht', s_rec⟩ := ih (m + 1) (acc + 1) bR₁ hmr' hacc'
      rw [show (acc + 1) + r' = acc + (r' + 1) by oring] at s_rec
      refine ⟨((3 * m + 6) + (2 * (M + lq + 4) + 2 * acc + 5)) + t', bR', ?_,
        run_comp2 sm sem s_rec⟩
      have hm_le : m ≤ lq + 1 := by
        have : m ≤ B := by rw [← hmr]; exact le_self_add
        exact this
      have hacc_le : acc ≤ P_out := le_trans le_self_add hacc
      have hstep_le : (3 * m + 6) + (2 * (M + lq + 4) + 2 * acc + 5) ≤ InStep := by
        dsimp only [InStep]
        calc (3 * m + 6) + (2 * (M + lq + 4) + 2 * acc + 5)
            ≤ (3 * (lq + 1) + 6) + (2 * (M + lq + 4) + 2 * P_out + 5) :=
              add_le_add (add_le_r (mlL hm_le))
                (add_le_r (add_le_l (mlL hacc_le)))
          _ ≤ 2 * M + 6 * lq + 2 * P_out + 24 := le_add_eq (b := (lq + 2)) (by oring)
      calc ((3 * m + 6) + (2 * (M + lq + 4) + 2 * acc + 5)) + t'
          ≤ InStep + (r' + 1) * InStep := add_le_add hstep_le ht'
        _ = (r' + 1 + 1) * InStep := by oring
  have houter : ∀ A : V, ∀ acc bL₀ bR₀ : V,
      A * B + acc = P_out →
      ∃ t bL' bR' : V,
        t ≤ A * (B + 2) * InStep + OutTail ∧
        runP p (anchorCfg base (repeatCons 2 A 0) bL₀
            [unaryCounter 0 B, w_q, w_cur, w_x] (repeatCons 2 acc 0) bR₀) t =
        anchorCfg (exits 0) (repeatCons 2 P_out 0) bL'
          [unaryCounter 0 B, w_q, w_cur, w_x] 0 bR' := by
    intro A
    induction A using peano_induction
    · exact mulAccOuter_ind_definable base (exits 0) _ B P_out InStep OutTail w_q w_cur w_x
    case zero =>
      intro acc bL₀ bR₀ hsum
      have hacc_eq : acc = P_out := by simpa using hsum
      rw [hacc_eq, repeatCons_zero]
      have sp := popLeftBit_nil_execV hpop bL₀
        (chainRight [unaryCounter 0 B, w_q, w_cur, w_x] (repeatCons 2 P_out 0) bR₀)
      rw [exits3_zero] at sp
      obtain ⟨t_mv, bL', bR', ht_mv, smv⟩ :=
        moveRightToLeft_execV [unaryCounter 0 B, w_q, w_cur, w_x] (by simp)
          hc0.retarget (hmid4 0 B (zero_add B))
          (binarySymbols_repeatCons (Or.inr rfl) P_out) (bL₀ - 1 + 1) bR₀
      rw [exits2_zero] at smv
      rw [hms4 0 B (zero_add B)] at ht_mv
      rw [← revApp_nil (blanksV bL₀), ← revApp_nil (blanksV (bL₀ - 1 + 1))] at sp
      refine ⟨5 + t_mv, bL', bR', ?_, run_comp sp smv⟩
      dsimp only [OutTail]
      calc 5 + t_mv ≤ 5 + (P_out + 2) * (2 * (M + lq + 4) + 2 * P_out + 14) :=
            add_le_l ht_mv
        _ = 0 * (B + 2) * InStep + ((P_out + 2) * (2 * (M + lq + 4) + 2 * P_out + 14) + 5) := by oring
    case succ A' ih =>
      intro acc bL₀ bR₀ hsum
      rw [repeatCons_succ]
      have sp := popLeftBit_cons_execV hpop (Or.inr rfl)
        (binarySymbols_repeatCons (Or.inr rfl) A') bL₀
        (chainRight [unaryCounter 0 B, w_q, w_cur, w_x] (repeatCons 2 acc 0) bR₀)
      have hif : (if (2 : V) = 2 then (2 : Fin 3) else 1) = 2 := by simp
      rw [hif, exits3_two] at sp
      have hacc_B : acc + B ≤ P_out := by
        calc acc + B ≤ A' * B + (acc + B) := le_add_self
          _ = (A' + 1) * B + acc := by oring
          _ = P_out := hsum
      obtain ⟨t_in, bR₁, ht_in, s_in⟩ := hinner (repeatCons 2 A' 0) (bL₀ - 1 + 1 + 1)
        B 0 acc bR₀ (zero_add B) hacc_B
      have hsum' : A' * B + (acc + B) = P_out := by
        calc A' * B + (acc + B) = (A' + 1) * B + acc := by oring
          _ = P_out := hsum
      obtain ⟨t_rec, bL', bR', ht_rec, s_rec⟩ := ih (acc + B) (bL₀ - 1 + 1 + 1) bR₁ hsum'
      refine ⟨((2 * A' + 7) + t_in) + t_rec, bL', bR', ?_,
        run_comp2 sp s_in s_rec⟩
      have hA'_le : A' ≤ P_out := by
        have hB1 : (1 : V) ≤ B := le_add_self
        calc A' ≤ A' + 1 := le_self_add
          _ = (A' + 1) * 1 := (mul_one _).symm
          _ ≤ (A' + 1) * B := mlL hB1
          _ ≤ (A' + 1) * B + acc := le_self_add
          _ = P_out := hsum
      have hp_le : 2 * A' + 7 ≤ InStep := by
        dsimp only [InStep]
        calc 2 * A' + 7 ≤ 2 * P_out + 7 :=
              add_le_r (mlL hA'_le)
          _ ≤ 2 * M + 6 * lq + 2 * P_out + 24 := le_add_eq (b := (2 * M + 6 * lq + 17)) (by oring)
      calc ((2 * A' + 7) + t_in) + t_rec
          ≤ (InStep + (B + 1) * InStep) + (A' * (B + 2) * InStep + OutTail) :=
            add_le_add (add_le_add hp_le ht_in) ht_rec
        _ = (A' + 1) * (B + 2) * InStep + OutTail := by oring
  obtain ⟨t_tot, bL', bR', ht_tot, s_tot⟩ := houter A₀ 0 bL bR (add_zero _)
  rw [repeatCons_zero] at s_tot
  refine ⟨t_tot, bL', bR', ?_, s_tot⟩
  have hA₀_le : A₀ ≤ P_out := by
    dsimp only [P_out, B]
    calc A₀ = A₀ * 1 := (mul_one A₀).symm
      _ ≤ A₀ * (lq + 1) := mlL le_add_self
  have hAB2_le : A₀ * (B + 2) ≤ 3 * H := by
    calc A₀ * (B + 2) = P_out + 2 * A₀ := by dsimp only [P_out]; oring
      _ ≤ P_out + 2 * P_out := add_le_l (mlL hA₀_le)
      _ = 3 * P_out := by oring
      _ ≤ 3 * H := mlL hAH
  have hIn_le : InStep ≤ 2 * M + 6 * lq + 2 * H + 24 := by
    dsimp only [InStep]
    exact add_le_r (add_le_l (mlL hAH))
  have hOut_le : OutTail ≤ (H + 2) * (2 * (M + lq + 4) + 2 * H + 14) + 5 := by
    dsimp only [OutTail]
    refine add_le_r (mul_le_mul (add_le_r hAH) ?_
      z0 z0)
    exact add_le_r (add_le_l (mlL hAH))
  set S := lw_cur + lw_x
  rw [show H + lw_cur + lw_x + lq + 8 = H + S + lq + 8 by dsimp only [S]; oring]
  have h1 : A₀ * (B + 2) * InStep ≤ (3 * H) * (2 * (S + lq + 6) + 6 * lq + 2 * H + 24) :=
    mul_le_mul hAB2_le (by simpa only [M, S, add_assoc] using hIn_le)
      z0 z0
  have h2 : OutTail ≤ (H + 2) * (2 * (S + lq + 6 + lq + 4) + 2 * H + 14) + 5 := by
    simpa only [M, S, add_assoc] using hOut_le
  exact scc_mulAcc_bound (le_trans ht_tot (add_le_add h1 h2))

private theorem repMulAccStep_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {w_cur lw_cur w_x lw_x w_q lq : V}
    (hw_cur : BinarySymbols w_cur lw_cur) (hcur_pos : 1 ≤ lw_cur)
    (hw_x : BinarySymbols w_x lw_x) (hx_pos : 1 ≤ lw_x)
    (hw_q : BinarySymbols w_q lq) (hq_pos : 1 ≤ lq) :
    ∀ (k : Nat) {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat},
      Installed (repSeq k mulAccStep) p base exits →
      ∀ (A H : V), A * power (lq + 1) (k : V) ≤ H → ∀ (bL bR : V),
        ∃ t bL' bR' : V,
          t ≤ 64 * (k : V) * (H + lw_cur + lw_x + lq + 8) * (H + lw_cur + lw_x + lq + 8) ∧
          runP p (anchorCfg (entry (repSeq k mulAccStep) base exits) (repeatCons 2 A 0) bL
              [unaryCounter 0 (lq + 1), w_q, w_cur, w_x] 0 bR) t =
          anchorCfg (exits 0) (repeatCons 2 (A * power (lq + 1) (k : V)) 0) bL'
            [unaryCounter 0 (lq + 1), w_q, w_cur, w_x] 0 bR'
  | 0, _, base, exits, _, A, _, _, bL, bR =>
      ⟨0, bL, bR, by simp, by simp [repSeq]⟩
  | k + 1, p, base, exits, h, A, H, hAH, bL, bR => by
      have hent : entry (repSeq (k + 1) mulAccStep) base exits = base := by simp [repSeq]
      have hm1 := h.seq_left (Or.inl (by decide))
      have hpow_ge1 : (1 : V) ≤ power (lq + 1) (k : V) :=
        ArithmeticPowerLaws.one_le_power le_add_self (k : V)
      have hrec_H : (A * (lq + 1)) * power (lq + 1) (k : V) =
          A * power (lq + 1) (((k + 1 : Nat) : V)) := by
        rw [Nat.cast_add, Nat.cast_one, power_succ, mul_comm (power (lq + 1) (k : V)), ← mul_assoc]
      have hAB_le : A * (lq + 1) ≤ H := by
        calc A * (lq + 1) = (A * (lq + 1)) * 1 := (mul_one _).symm
          _ ≤ (A * (lq + 1)) * power (lq + 1) (k : V) := mlL hpow_ge1
          _ = A * power (lq + 1) (((k + 1 : Nat) : V)) := hrec_H
          _ ≤ H := hAH
      obtain ⟨t₁, bL₁, bR₁, ht₁, s₁⟩ := mulAccStep_execV hm1 hw_cur hcur_pos hw_x hx_pos
        hw_q hq_pos A H hAB_le bL bR
      rw [exits1_app] at s₁
      obtain ⟨t₂, bL', bR', ht₂, s₂⟩ := repMulAccStep_execV hw_cur hcur_pos hw_x hx_pos
        hw_q hq_pos k h.seq_right (A * (lq + 1)) H (by rwa [hrec_H]) bL₁ bR₁
      rw [hent]
      rw [hrec_H] at s₂
      refine ⟨t₁ + t₂, bL', bR', ?_, run_comp s₁ s₂⟩
      rw [Nat.cast_add, Nat.cast_one]
      calc t₁ + t₂
          ≤ 64 * (H + lw_cur + lw_x + lq + 8) * (H + lw_cur + lw_x + lq + 8) +
              64 * (k : V) * (H + lw_cur + lw_x + lq + 8) * (H + lw_cur + lw_x + lq + 8) :=
            add_le_add ht₁ ht₂
        _ = 64 * ((k : V) + 1) * (H + lw_cur + lw_x + lq + 8) *
              (H + lw_cur + lw_x + lq + 8) := by oring

private theorem buildFuelPost_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed buildFuelPost p base exits)
    {w_cur lw_cur w_x lw_x w_q lq : V}
    (hw_cur : BinarySymbols w_cur lw_cur) (hcur_pos : 1 ≤ lw_cur)
    (hw_x : BinarySymbols w_x lw_x) (hx_pos : 1 ≤ lw_x)
    (hw_q : BinarySymbols w_q lq) (hq_pos : 1 ≤ lq) (H bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ 16 * (H + lw_cur + lw_x + lq + 8) * (H + lw_cur + lw_x + lq + 8) ∧
      runP p (anchorCfg base (repeatCons 2 H 0) bL
          [unaryCounter 0 (lq + 1), w_q, w_cur, w_x] 0 bR) t =
      anchorCfg (exits 0) w_q bL' [w_cur, w_x] (unaryCounter 0 H) bR' := by
  have hucB : BinarySymbols (unaryCounter 0 (lq + 1)) (lq + 2) := by
    have h0 := unaryCounter_binarySymbols 0 (lq + 1)
    rwa [show (0 : V) + (lq + 1) + 1 = lq + 2 by oring] at h0
  have hmid3 := validMid_cons hw_q hq_pos (validMid_pair hw_cur hcur_pos hw_x hx_pos)
  have hmid4 := validMid_cons hucB (le_trans (by norm_num : (1 : V) ≤ 2) le_add_self) hmid3
  have hms4 : midSteps [unaryCounter 0 (lq + 1), w_q, w_cur, w_x] = lw_cur + lw_x + 2 * lq + 10 := by
    simp [midSteps, hucB.1, hw_q.1, hw_cur.1, hw_x.1]; oring
  obtain ⟨hmlr4, hr1⟩ := Installed.seq_split h (by simp)
  obtain ⟨hem4, hr2⟩ := Installed.seq_split hr1 (by simp)
  obtain ⟨hcr1a, hr3⟩ := Installed.seq_split hr2 (by simp)
  obtain ⟨hwl, hcr1b⟩ := Installed.seq_split hr3 (by simp)
  -- 1. `moveLeftToRight 4`:
  obtain ⟨t₁, bL₁, bR₁, ht₁, s₁⟩ := moveLeftToRight_execV
    [unaryCounter 0 (lq + 1), w_q, w_cur, w_x] (by simp) hmlr4 hmid4
    (binarySymbols_repeatCons (Or.inr rfl) H) (by simp : BinarySymbols (0 : V) 0) bL bR
  simp only [exits1_app, vecApp_nil, add_zero, hms4] at s₁ ht₁
  -- 2. `emitRight 4 true`:
  obtain ⟨bR₂, s₂⟩ := emitRight_anchor_execV true [unaryCounter 0 (lq + 1), w_q, w_cur, w_x]
    hem4 hmid4 (binarySymbols_repeatCons (Or.inr rfl) H) 0 bL₁ bR₁
  have hucH_eq : repeatCons 2 (H + 1) 0 = unaryCounter 0 H := by simp [unaryCounter]
  simp only [hms4, ↓reduceIte, concat_repeatCons, hucH_eq, exits1_app] at s₂
  -- 3. `crossRight 1`:
  have hucB_len : BinarySymbols (unaryCounter 0 (lq + 1)) (len (unaryCounter 0 (lq + 1))) := by
    rwa [hucB.1]
  obtain ⟨bR₃, s₃⟩ := crossRight_one_shift hcr1a hucB_len bL₁ [w_q, w_cur, w_x] (unaryCounter 0 H) bR₂
  rw [exits1_app, hucB.1] at s₃
  -- 4. `wipeLeft`:
  obtain ⟨t₄, bL₄, ht₄, s₄⟩ := wipeLeft_execV hwl hucB (bL₁ + 1)
    (chainRight [w_q, w_cur, w_x] (unaryCounter 0 H) bR₃)
  rw [exits1_app] at s₄
  -- 5. `crossRight 1`:
  have hw_q_len : BinarySymbols w_q (len w_q) := by rwa [hw_q.1]
  obtain ⟨bR₅, s₅⟩ := crossRight_one_shift hcr1b hw_q_len bL₄ [w_cur, w_x] (unaryCounter 0 H) bR₃
  rw [hw_q.1] at s₅
  refine ⟨t₁ + (2 * (lw_cur + lw_x + 2 * lq + 10) + 2 * H + 5) + (lq + 2 + 2) + t₄ + (lq + 2),
    bL₄ + 1, bR₅, ?_,
    run_comp2 (run_comp2 s₁ s₂ s₃) (by simpa [anchorCfg] using s₄) s₅⟩
  set S := lw_cur + lw_x
  rw [show H + lw_cur + lw_x + lq + 8 = H + S + lq + 8 by dsimp only [S]; oring,
      show lw_cur + lw_x + 2 * lq + 10 = S + 2 * lq + 10 by dsimp only [S]]
  exact scc_fuelPost_bound (by simpa only [S, add_assoc] using ht₁) ht₄

private theorem buildFuelUnary_execV [V↓[ℒₒᵣ] ⊧* Peano] (c k : Nat)
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (buildFuelUnary c k) p base exits)
    {w_cur lw_cur w_x lw_x w_q lq : V}
    (hw_cur : BinarySymbols w_cur lw_cur) (hcur_pos : 1 ≤ lw_cur)
    (hw_x : BinarySymbols w_x lw_x) (hx_pos : 1 ≤ lw_x)
    (hw_q : BinarySymbols w_q lq) (hq_pos : 1 ≤ lq) (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ (64 * (k : V) + 44) *
        ((c : V) * power (lq + 1) (k : V) + lw_cur + lw_x + lq + (c : V) + 8) *
        ((c : V) * power (lq + 1) (k : V) + lw_cur + lw_x + lq + (c : V) + 8) ∧
      runP p (anchorCfg base 0 bL [w_cur, w_x] w_q bR) t =
      anchorCfg (exits 0) w_q bL' [w_cur, w_x]
        (unaryCounter 0 ((c : V) * power (lq + 1) (k : V))) bR' := by
  let H := (c : V) * power (lq + 1) (k : V)
  let R := H + lw_cur + lw_x + lq + (c : V) + 8
  have hr_pos : 0 < ((repSeq c (pushLeftBit true)).seq ((repSeq k mulAccStep).seq buildFuelPost)).len := by
    simp [Block.seq]
  obtain ⟨hpre, hr1⟩ := Installed.seq_split h hr_pos
  have hc_push := hr1.seq_left (Or.inr (by simp [Block.seq]))
  have hr2 := hr1.seq_right
  have hk_mul := hr2.seq_left (Or.inr (by simp))
  have hpost := hr2.seq_right
  obtain ⟨t₁, bL₁, bR₁, ht₁, s₁⟩ := buildFuelPre_execV hpre hw_cur hcur_pos hw_x hx_pos hw_q hq_pos bL bR
  rw [exits1_app] at s₁
  have hent_c : entry ((repSeq c (pushLeftBit true)).seq ((repSeq k mulAccStep).seq buildFuelPost))
      (base + buildFuelPre.len) exits =
      entry (repSeq c (pushLeftBit true)) (base + buildFuelPre.len)
        (exits1 (entry ((repSeq k mulAccStep).seq buildFuelPost)
          (base + buildFuelPre.len + (repSeq c (pushLeftBit true)).len) exits)) := by
    rw [entry_seq]
  obtain ⟨t₂, bL₂, ht₂, s₂⟩ := repPushTwos_execV c hc_push (by simp : BinarySymbols (0 : V) 0) bL₁
    (chainRight [unaryCounter 0 (lq + 1), w_q, w_cur, w_x] 0 bR₁)
  rw [exits1_app] at s₂
  rw [zero_add] at ht₂
  have hent_k : entry ((repSeq k mulAccStep).seq buildFuelPost)
      (base + buildFuelPre.len + (repSeq c (pushLeftBit true)).len) exits =
      entry (repSeq k mulAccStep) (base + buildFuelPre.len + (repSeq c (pushLeftBit true)).len)
        (exits1 (base + buildFuelPre.len + (repSeq c (pushLeftBit true)).len +
          (repSeq k mulAccStep).len)) := by
    rw [entry_seq, entry_of_pos buildFuelPost_len_pos]
  rw [entry_of_pos buildFuelPost_len_pos] at hk_mul
  obtain ⟨t₃, bL₃, bR₃, ht₃, s₃⟩ := repMulAccStep_execV hw_cur hcur_pos hw_x hx_pos hw_q hq_pos
    k hk_mul (c : V) H (le_refl H) bL₂ bR₁
  rw [exits1_app] at s₃
  obtain ⟨t₄, bL', bR', ht₄, s₄⟩ := buildFuelPost_execV hpost hw_cur hcur_pos hw_x hx_pos
    hw_q hq_pos H bL₃ bR₃
  refine ⟨t₁ + t₂ + t₃ + t₄, bL', bR', ?_, ?_⟩
  · have hM_R : lw_cur + lw_x + lq + 6 ≤ R := by
      dsimp only [R]
      calc lw_cur + lw_x + lq + 6 ≤ lw_cur + lw_x + lq + 8 := add_le_l (by norm_num)
        _ ≤ (H + (c : V)) + (lw_cur + lw_x + lq + 8) := le_add_self
        _ = H + lw_cur + lw_x + lq + (c : V) + 8 := by oring
    have hHM_R : H + lw_cur + lw_x + lq + 8 ≤ R := by
      dsimp only [R]
      calc H + lw_cur + lw_x + lq + 8
          ≤ (H + lw_cur + lw_x + lq + 8) + (c : V) := le_self_add
        _ = H + lw_cur + lw_x + lq + (c : V) + 8 := by oring
    have hc_R : (c : V) ≤ R := by
      dsimp only [R]
      calc (c : V) ≤ (H + lw_cur + lw_x + lq) + (c : V) := le_add_self
        _ ≤ (H + lw_cur + lw_x + lq + (c : V)) + 8 := le_self_add
    have hb1 : t₁ ≤ 24 * R * R := by
      rw [mul_assoc 24] at ht₁ ⊢
      exact le_trans ht₁ (mlL (mul_sq_mono hM_R))
    have hb2 : t₂ ≤ 4 * R * R := by
      have h8_R : (8 : V) ≤ R := by dsimp only [R]; exact le_add_self
      have h2c5 : 2 * (c : V) + 5 ≤ 4 * R := by
        calc 2 * (c : V) + 5 ≤ 2 * R + 8 :=
              add_le_add (mlL hc_R) (by norm_num)
          _ ≤ 2 * R + R := add_le_l h8_R
          _ ≤ 4 * R := le_add_eq (b := R) (by oring)
      calc t₂ ≤ (c : V) * (2 * (c : V) + 5) := ht₂
        _ ≤ R * (4 * R) := mul_le_V hc_R h2c5
        _ = 4 * R * R := by oring
    have hb3 : t₃ ≤ 64 * (k : V) * R * R := by
      rw [mul_assoc (64 * (k : V))] at ht₃ ⊢
      exact le_trans ht₃ (mlL (mul_sq_mono hHM_R))
    have hb4 : t₄ ≤ 16 * R * R := by
      rw [mul_assoc 16] at ht₄ ⊢
      exact le_trans ht₄ (mlL (mul_sq_mono hHM_R))
    calc t₁ + t₂ + t₃ + t₄
        ≤ 24 * R * R + 4 * R * R + 64 * (k : V) * R * R + 16 * R * R :=
          add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4
      _ = (64 * (k : V) + 44) * R * R := by oring
  · rw [← hent_c] at s₂
    change ArithmeticExecution.run _ (anchorCfg _ 0 bL₁ _ 0 bR₁) t₂ = _ at s₂
    rw [← hent_k] at s₃
    exact run_comp2 (run_comp s₁ s₂) s₃ s₄

/-! ### Simulated Tape Encodings (`LSimEnc`, `RSimEnc`) & Initialization -/

private def LSimEnc (l l_sim : V) : Prop :=
  BinarySymbols l_sim (2 * len l) ∧
    ∀ i < len l, l.[i] < 3 ∧
      l_sim.[2 * i] = tokB1 (l.[i]) ∧
      l_sim.[2 * i + 1] = tokB0 (l.[i])

private def RSimEnc (r r_sim : V) : Prop :=
  RevEnc r r_sim ∧ ∀ i < len r, r.[i] < 3

private local instance lSimEnc_rel_definable :
    Language.DefinableRel ℒₒᵣ (LSimEnc : V → V → Prop) := by
  dsimp only [Language.DefinableRel, LSimEnc]; definability

private local instance rSimEnc_rel_definable :
    Language.DefinableRel ℒₒᵣ (RSimEnc : V → V → Prop) := by
  dsimp only [Language.DefinableRel, RSimEnc]; definability
private theorem dp_lsim {k} {a b : (Fin k → V) → V} (ha : DFun a) (hb : DFun b) : DPred (fun v => LSimEnc (a v) (b v)) := Language.DefinableRel.comp ha hb
private theorem dp_rsim {k} {a b : (Fin k → V) → V} (ha : DFun a) (hb : DFun b) : DPred (fun v => RSimEnc (a v) (b v)) := Language.DefinableRel.comp ha hb

private theorem LSimEnc_zero : LSimEnc (0 : V) 0 := by simp [LSimEnc, BinarySymbols]
private theorem RSimEnc_zero : RSimEnc (0 : V) 0 := ⟨RevEnc_zero, by simp⟩

private theorem LSimEnc_cons {c l l_sim : V} (hc : c < 3) (h : LSimEnc l l_sim) :
    LSimEnc (c ∷ l) (tokB1 c ∷ tokB0 c ∷ l_sim) := by
  have hb0 : BinarySymbols (tokB0 c ∷ l_sim) (2 * len l + 1) := by
    rw [binarySymbols_succ]
    rcases tokB0_cases c with h1 | h2
    · exact ⟨0, by norm_num, l_sim, by simp [h1], h.1⟩
    · exact ⟨1, by norm_num, l_sim, by simp [h2, one_add_one_eq_two], h.1⟩
  have hb1 : BinarySymbols (tokB1 c ∷ tokB0 c ∷ l_sim) (2 * len (c ∷ l)) := by
    rw [len_adjoin, show 2 * (len l + 1) = (2 * len l + 1) + 1 by oring, binarySymbols_succ]
    rcases tokB1_cases c with h1 | h2
    · exact ⟨0, by norm_num, tokB0 c ∷ l_sim, by simp [h1], hb0⟩
    · exact ⟨1, by norm_num, tokB0 c ∷ l_sim, by simp [h2, one_add_one_eq_two], hb0⟩
  refine ⟨hb1, fun i hi => ?_⟩
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · rw [mul_zero, zero_add, nth_adjoin_zero, nth_adjoin_zero,
      show (1 : V) = 0 + 1 from (zero_add 1).symm, nth_adjoin_succ, nth_adjoin_zero]
    exact ⟨hc, rfl, rfl⟩
  · have hj : j < len l := by simpa using hi
    rw [nth_adjoin_succ, show 2 * (j + 1) = 2 * j + 1 + 1 by oring,
      nth_adjoin_succ, nth_adjoin_succ, nth_adjoin_succ, nth_adjoin_succ]
    exact h.2 j hj

private theorem LSimEnc_uncons {c l l_sim : V} (h : LSimEnc (c ∷ l) l_sim) :
    c < 3 ∧ ∃ l_sim' : V, l_sim = tokB1 c ∷ tokB0 c ∷ l_sim' ∧ LSimEnc l l_sim' := by
  have hb_all : BinarySymbols l_sim ((2 * len l + 1) + 1) := by
    simpa [len_adjoin, show 2 * (len l + 1) = (2 * len l + 1) + 1 by oring] using h.1
  obtain ⟨b₁, _, tl₁, rfl, htl₁⟩ := (binarySymbols_succ _ _).mp hb_all
  obtain ⟨b₀, _, l_sim', rfl, hl_sim'⟩ := (binarySymbols_succ _ _).mp htl₁
  have h0 := h.2 0 (by simp)
  rw [mul_zero, zero_add, nth_adjoin_zero, nth_adjoin_zero,
    show (1 : V) = 0 + 1 from (zero_add 1).symm, nth_adjoin_succ, nth_adjoin_zero] at h0
  obtain ⟨hc, hb1_eq, hb0_eq⟩ := h0
  rw [zero_add] at hb1_eq hb0_eq
  refine ⟨hc, l_sim', by rw [hb1_eq, hb0_eq], hl_sim', fun i hi => ?_⟩
  have hi1 := h.2 (i + 1) (by rw [len_adjoin]; exact add_lt_add_of_lt_of_le hi (le_refl 1))
  simpa [show 2 * (i + 1) = 2 * i + 1 + 1 by oring] using hi1

private theorem RSimEnc_cons {c r r_sim : V} (hc : c < 3) (h : RSimEnc r r_sim) :
    RSimEnc (c ∷ r) (concat (concat r_sim (tokB1 c)) (tokB0 c)) := by
  refine ⟨RevEnc_cons h.1 c, fun i hi => ?_⟩
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · simpa using hc
  · simpa using h.2 j (by simpa using hi)

private theorem RSimEnc_uncons {c r r_sim : V} (h : RSimEnc (c ∷ r) r_sim) :
    c < 3 ∧ ∃ r_sim' : V,
      r_sim = concat (concat r_sim' (tokB1 c)) (tokB0 c) ∧ RSimEnc r r_sim' := by
  obtain ⟨r_sim', rfl, hrev'⟩ := RevEnc_uncons h.1
  refine ⟨by simpa using h.2 0 (by simp), r_sim', rfl, hrev', fun i hi => ?_⟩
  simpa using h.2 (i + 1) (by rw [len_adjoin]; exact add_lt_add_of_lt_of_le hi (le_refl 1))

private theorem encodeRightToRSim_ind_definable (bLoop bExit : Nat)
    (ep m_tl EncStep : V) (mid : List V) :
    Language.DefinablePred ℒₒᵣ fun ku : V =>
      ∀ u done kd r_sim bL₀ bR₀ : V,
        BinarySymbols u ku → BinarySymbols done kd → RevEnc done r_sim → ku + kd ≤ m_tl →
        ∃ t r_sim' bR' : V,
          RevEnc (vecApp u done) r_sim' ∧
          t ≤ (ku + 1) * EncStep ∧
          ArithmeticExecution.run ep
            (leftViewV (bLoop : V) (revApp u (0 ∷ blanksV bL₀))
              (vecApp done (0 ∷ chainRight mid r_sim bR₀))) t =
          state (bExit : V) (blanksV bL₀) 0
            (vecApp (vecApp u done) (0 ∷ chainRight mid r_sim' bR')) := by
  change DPred _; fast_pred

private theorem encodeRightToRSim_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} (mid : List V) (hd : 0 < mid.length)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (encodeRightToRSim mid.length) p base exits)
    (hmid : ValidMid mid) {tl m_tl : V} (htl : BinarySymbols tl m_tl) (bL bR : V) :
    ∃ t r_sim bR' : V,
      RSimEnc tl r_sim ∧
      t ≤ (m_tl + 2) * (4 * midSteps mid + 10 * m_tl + 20) ∧
      runP p (anchorCfg base 0 bL (tl :: mid) 0 bR) t =
      anchorCfg (exits 0) 0 bL (tl :: mid) r_sim bR' := by
  have hchain_tl : ∀ v bR₀ : V,
      chainRight (tl :: mid) v bR₀ = vecApp tl (0 ∷ chainRight mid v bR₀) := by
    intro v bR₀
    cases mid with
    | nil => simp at hd
    | cons w₁ ms => rfl
  obtain ⟨hpre, hloop⟩ := Installed.seq_split h (by simp)
  obtain ⟨hcr1, ha1⟩ := Installed.seq_split hpre (by simp)
  set b1 := base + (crossRight 1).len
  set bLoop := base + ((crossRight 1).seq (Block.atom 1)).len
  obtain ⟨hbr, hg0, hc1, hc2⟩ := Installed.seq3_split (hloop.loop (by simp))
    (by simp) (by simp) (by simp)
  have htl_len : BinarySymbols tl (len tl) := by rwa [htl.1]
  obtain ⟨bR₁, s_cr⟩ := crossRight_one_shift hcr1 htl_len bL mid 0 bR
  rw [exits1_app, htl.1] at s_cr
  have s_a1 : runP p (anchorCfg b1 tl (bL + 1) mid 0 bR₁) 1 =
      leftViewV (bLoop : V) (revApp tl (0 ∷ blanksV bL))
        (vecApp 0 (0 ∷ chainRight mid 0 bR₁)) := by
    apply run_one_of_next
    simpa [anchorCfg, bLoop, b1, Nat.add_assoc, add_assoc, leftViewV,
      ArithmeticExecution.action] using
      atom_stepV ha1 (revApp tl (0 ∷ blanksV bL)) 0 (chainRight mid 0 bR₁) (by norm_num)
  let EncStep := 4 * midSteps mid + 10 * m_tl + 20
  have hloop_inv : ∀ ku : V, ∀ u done kd r_sim bL₀ bR₀ : V,
      BinarySymbols u ku → BinarySymbols done kd → RevEnc done r_sim → ku + kd ≤ m_tl →
      ∃ t r_sim' bR' : V,
        RevEnc (vecApp u done) r_sim' ∧
        t ≤ (ku + 1) * EncStep ∧
        runP p (leftViewV (bLoop : V) (revApp u (0 ∷ blanksV bL₀))
            (vecApp done (0 ∷ chainRight mid r_sim bR₀))) t =
        state (exits 0 : V) (blanksV bL₀) 0
          (vecApp (vecApp u done) (0 ∷ chainRight mid r_sim' bR')) := by
    intro ku
    induction ku using peano_induction
    · exact encodeRightToRSim_ind_definable bLoop (exits 0) _ m_tl EncStep mid
    case zero =>
      intro u done kd r_sim bL₀ bR₀ hu _ hrev _
      obtain rfl : u = 0 := (binarySymbols_zero u).mp hu
      have s1 : runP p (leftViewV (bLoop : V) (0 ∷ blanksV bL₀)
            (vecApp done (0 ∷ chainRight mid r_sim bR₀))) 1 =
          state ((bLoop + 1 : Nat) : V) (blanksV bL₀) 0
            (vecApp done (0 ∷ chainRight mid r_sim bR₀)) := by
        apply run_one_of_next
        simpa [leftViewV, ArithmeticExecution.action] using
          branch3_stepV_0 hbr (blanksV bL₀) (vecApp done (0 ∷ chainRight mid r_sim bR₀))
      have s2 := gotoExit_execV 0 hg0 (blanksV bL₀) 0
        (vecApp done (0 ∷ chainRight mid r_sim bR₀)) (by norm_num)
      rw [exits2_zero] at s2
      refine ⟨1 + 1, r_sim, bR₀, by simpa using hrev, ?_, by simpa using run_comp s1 s2⟩
      dsimp only [EncStep]
      calc (1 + 1 : V) ≤ 20 := by norm_num
        _ ≤ (4 * midSteps mid + 10 * m_tl) + 20 := le_add_self
        _ = (0 + 1) * (4 * midSteps mid + 10 * m_tl + 20) := by oring
    case succ m' ih =>
      intro u done kd r_sim bL₀ bR₀ hu hdone hrev hsum
      obtain ⟨u', a, ha, rfl, hu'⟩ := binarySymbols_snoc_cases hu
      have hr_bs : BinarySymbols r_sim (2 * kd) := by simpa [hdone.1] using hrev.1
      have hstep_branch : ∀ {bBr : Nat} (b1 b0 : Bool),
          a = (if b1 then 2 else 1) →
          tokB1 a = (if b1 then 2 else 1) →
          tokB0 a = (if b0 then 2 else 1) →
          Installed ((Block.atom 2).seq (scanRightZero.seq
            ((emitRight mid.length b1).seq ((emitRight mid.length b0).seq
              ((Block.atom 1).seq (scanLeftZero.seq
                ((Block.atom (if b1 then 5 else 4)).seq
                  ((Block.atom 1).retarget (fun _ => (1 : Fin 2)))))))))) p
            bBr (exits2 (exits 0) bLoop) →
          runP p (leftViewV (bLoop : V) (revApp (concat u' a) (0 ∷ blanksV bL₀))
              (vecApp done (0 ∷ chainRight mid r_sim bR₀))) 1 =
            state (bBr : V) (revApp u' (0 ∷ blanksV bL₀)) 0
              (vecApp done (0 ∷ chainRight mid r_sim bR₀)) →
          ∃ bR₂ : V,
            runP p (leftViewV (bLoop : V) (revApp (concat u' a) (0 ∷ blanksV bL₀))
                (vecApp done (0 ∷ chainRight mid r_sim bR₀)))
              (1 + 1 + (kd + 1) + (2 * midSteps mid + 2 * (2 * kd) + 5) +
                (2 * midSteps mid + 2 * (2 * kd + 1) + 5) + 1 + (kd + 1) + 1 + 1) =
            leftViewV (bLoop : V) (revApp u' (0 ∷ blanksV bL₀))
              (vecApp (a ∷ done) (0 ∷ chainRight mid
                (concat (concat r_sim (tokB1 a)) (tokB0 a)) bR₂)) := by
        intro bBr b1 b0 ha_eq hb1_eq hb0_eq hcb hs1
        obtain ⟨ha_r, r1⟩ := Installed.seq_split hcb (by simp)
        obtain ⟨hsr, r2⟩ := Installed.seq_split r1 (by simp)
        obtain ⟨hem1, r3⟩ := Installed.seq_split r2 (by simp)
        obtain ⟨hem2, r4⟩ := Installed.seq_split r3 (by simp)
        obtain ⟨ha_l, r5⟩ := Installed.seq_split r4 (by simp)
        obtain ⟨hsl, r6⟩ := Installed.seq_split r5 (by simp)
        obtain ⟨ha_w, ha_bk⟩ := Installed.seq_split r6 (by simp)
        have sb2 : runP p (state (bBr : V) (revApp u' (0 ∷ blanksV bL₀)) 0
              (vecApp done (0 ∷ chainRight mid r_sim bR₀))) 1 =
            cfgV ((bBr + 1 : Nat) : V) (0 ∷ revApp u' (0 ∷ blanksV bL₀))
              (vecApp done (0 ∷ chainRight mid r_sim bR₀)) := by
          apply run_one_of_next
          simpa [cfgV, ArithmeticExecution.action] using
            atom_stepV ha_r (revApp u' (0 ∷ blanksV bL₀)) 0
              (vecApp done (0 ∷ chainRight mid r_sim bR₀)) (by norm_num)
        have sb3 := scanRightZero_execV hsr hdone (0 ∷ revApp u' (0 ∷ blanksV bL₀))
          (0 ∷ chainRight mid r_sim bR₀) (by simp)
        simp only [exits1_app, sndIdx_adjoin] at sb3
        obtain ⟨bR₁', sb4⟩ := emitRight_execV b1 mid hem1 hmid hr_bs
          (revApp done (0 ∷ revApp u' (0 ∷ blanksV bL₀))) bR₀
        rw [exits1_app, ← hb1_eq] at sb4
        have hr_bs1 := binarySymbols_concat hr_bs (tokB1_cases a)
        obtain ⟨bR₂, sb5⟩ := emitRight_execV b0 mid hem2 hmid hr_bs1
          (revApp done (0 ∷ revApp u' (0 ∷ blanksV bL₀))) bR₁'
        rw [exits1_app, ← hb0_eq] at sb5
        set r_sim' := concat (concat r_sim (tokB1 a)) (tokB0 a)
        set qAfterEm := bBr + 1 + scanRightZero.len + (emitRight mid.length b1).len +
          (emitRight mid.length b0).len
        have sb6 : runP p (state (qAfterEm : V) (revApp done (0 ∷ revApp u' (0 ∷ blanksV bL₀))) 0
              (chainRight mid r_sim' bR₂)) 1 =
            leftViewV ((qAfterEm + 1 : Nat) : V)
              (revApp done (0 ∷ revApp u' (0 ∷ blanksV bL₀)))
              (0 ∷ chainRight mid r_sim' bR₂) := by
          apply run_one_of_next
          simpa [qAfterEm, Nat.add_assoc, leftViewV, ArithmeticExecution.action] using
            atom_stepV ha_l (revApp done (0 ∷ revApp u' (0 ∷ blanksV bL₀))) 0
              (chainRight mid r_sim' bR₂) (by norm_num)
        have sb7 := scanLeftZero_execV hsl hdone (0 ∷ revApp u' (0 ∷ blanksV bL₀))
          (0 ∷ chainRight mid r_sim' bR₂) (by simp)
        simp only [exits1_app, sndIdx_adjoin] at sb7
        set qWr := qAfterEm + 1 + scanLeftZero.len
        have sb8 : runP p (state (qWr : V) (revApp u' (0 ∷ blanksV bL₀)) 0
              (vecApp done (0 ∷ chainRight mid r_sim' bR₂))) 1 =
            state ((qWr + 1 : Nat) : V) (revApp u' (0 ∷ blanksV bL₀)) a
              (vecApp done (0 ∷ chainRight mid r_sim' bR₂)) := by
          apply run_one_of_next
          have hn := atom_stepV ha_w (revApp u' (0 ∷ blanksV bL₀)) 0
            (vecApp done (0 ∷ chainRight mid r_sim' bR₂)) (by norm_num)
          rw [ha_eq]
          cases b1 <;> simpa [qWr, qAfterEm, Nat.add_assoc, ha_eq,
            ArithmeticExecution.action] using hn
        have sb9 : runP p (state ((qWr + 1 : Nat) : V) (revApp u' (0 ∷ blanksV bL₀)) a
              (vecApp done (0 ∷ chainRight mid r_sim' bR₂))) 1 =
            leftViewV (bLoop : V) (revApp u' (0 ∷ blanksV bL₀))
              (vecApp (a ∷ done) (0 ∷ chainRight mid r_sim' bR₂)) := by
          have ha3 : a < 3 := by rcases ha with rfl | rfl <;> norm_num
          apply run_one_of_next
          simpa [qWr, qAfterEm, Nat.add_assoc, exits2_one, leftViewV, vecApp_adjoin,
            ArithmeticExecution.action] using
            atom_stepV ha_bk.retarget (revApp u' (0 ∷ blanksV bL₀)) a
              (vecApp done (0 ∷ chainRight mid r_sim' bR₂)) ha3
        exact ⟨bR₂, run_comp2 (run_comp2 (run_comp (run_comp
          (run_comp2 hs1 sb2 sb3) sb4) sb5) sb6 sb7) sb8 sb9⟩
      obtain ⟨bR₂, s_iter⟩ : ∃ bR₂ : V,
          runP p (leftViewV (bLoop : V) (revApp (concat u' a) (0 ∷ blanksV bL₀))
              (vecApp done (0 ∷ chainRight mid r_sim bR₀)))
            (1 + 1 + (kd + 1) + (2 * midSteps mid + 2 * (2 * kd) + 5) +
              (2 * midSteps mid + 2 * (2 * kd + 1) + 5) + 1 + (kd + 1) + 1 + 1) =
          leftViewV (bLoop : V) (revApp u' (0 ∷ blanksV bL₀))
            (vecApp (a ∷ done) (0 ∷ chainRight mid
              (concat (concat r_sim (tokB1 a)) (tokB0 a)) bR₂)) := by
        rcases ha with rfl | rfl
        · exact hstep_branch false true rfl
            (by classical simp [tokB1]) (by classical simp [tokB0]) hc1 (by
              rw [revApp_concat_eq, leftViewV_cons]
              apply run_one_of_next
              simpa [ArithmeticExecution.action] using
                branch3_stepV_1 hbr (revApp u' (0 ∷ blanksV bL₀))
                  (vecApp done (0 ∷ chainRight mid r_sim bR₀)))
        · exact hstep_branch true false rfl
            (by classical simp [tokB1]) (by classical simp [tokB0]) hc2 (by
              rw [revApp_concat_eq, leftViewV_cons]
              apply run_one_of_next
              simpa [ArithmeticExecution.action] using
                branch3_stepV_2 hbr (revApp u' (0 ∷ blanksV bL₀))
                  (vecApp done (0 ∷ chainRight mid r_sim bR₀)))
      have hadone : BinarySymbols (a ∷ done) (kd + 1) := by
        rw [binarySymbols_succ]
        rcases ha with rfl | rfl
        · exact ⟨0, by norm_num, done, by simp, hdone⟩
        · exact ⟨1, by norm_num, done, by simp [one_add_one_eq_two], hdone⟩
      have hsum' : m' + (kd + 1) ≤ m_tl := by
        calc m' + (kd + 1) = (m' + 1) + kd := by oring
          _ ≤ m_tl := hsum
      obtain ⟨t', r_sim', bR', hrev', ht', hrun'⟩ := ih u' (a ∷ done) (kd + 1)
        (concat (concat r_sim (tokB1 a)) (tokB0 a)) bL₀ bR₂ hu' hadone
        (RevEnc_cons hrev a) hsum'
      have hv_assoc : vecApp (concat u' a) done = vecApp u' (a ∷ done) := by
        rw [← vecApp_singleton, vecApp_assoc, vecApp_adjoin, vecApp_nil]
      rw [← hv_assoc] at hrev' hrun'
      refine ⟨(1 + 1 + (kd + 1) + (2 * midSteps mid + 2 * (2 * kd) + 5) +
          (2 * midSteps mid + 2 * (2 * kd + 1) + 5) + 1 + (kd + 1) + 1 + 1) + t',
        r_sim', bR', hrev', ?_, run_comp s_iter hrun'⟩
      have hkd_le : kd ≤ m_tl := le_trans (by calc kd ≤ kd + 1 := le_self_add
        _ ≤ m' + (kd + 1) := le_add_self) hsum'
      have hstep_le : 1 + 1 + (kd + 1) + (2 * midSteps mid + 2 * (2 * kd) + 5) +
          (2 * midSteps mid + 2 * (2 * kd + 1) + 5) + 1 + (kd + 1) + 1 + 1 ≤ EncStep := by
        dsimp only [EncStep]
        calc 1 + 1 + (kd + 1) + (2 * midSteps mid + 2 * (2 * kd) + 5) +
              (2 * midSteps mid + 2 * (2 * kd + 1) + 5) + 1 + (kd + 1) + 1 + 1
            = 4 * midSteps mid + 10 * kd + 19 := by oring
          _ ≤ 4 * midSteps mid + 10 * m_tl + 20 :=
              add_le_add (add_le_l (mlL hkd_le)) (by norm_num)
      calc (1 + 1 + (kd + 1) + (2 * midSteps mid + 2 * (2 * kd) + 5) +
              (2 * midSteps mid + 2 * (2 * kd + 1) + 5) + 1 + (kd + 1) + 1 + 1) + t'
          ≤ EncStep + (m' + 1) * EncStep := add_le_add hstep_le ht'
        _ = (m' + 1 + 1) * EncStep := by oring
  obtain ⟨t_loop, r_sim, bR', hrev_tl, ht_loop, s_loop⟩ :=
    hloop_inv m_tl tl 0 0 0 bL bR₁ htl (by simp) RevEnc_zero (by simp)
  rw [vecApp_nil_right] at hrev_tl s_loop
  have hrs_enc : RSimEnc tl r_sim := by
    refine ⟨hrev_tl, fun i hi => ?_⟩
    rcases htl.2 i (by rwa [htl.1] at hi) with h1 | h2
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  refine ⟨((m_tl + 2) + 1) + t_loop, r_sim, bR', hrs_enc, ?_, ?_⟩
  · have hpre_le : (m_tl + 2) + 1 ≤ EncStep := by
      dsimp only [EncStep]
      calc (m_tl + 2) + 1 ≤ m_tl + 20 := by
            rw [add_assoc]; exact add_le_l (by norm_num)
        _ ≤ 4 * midSteps mid + 10 * m_tl + 20 := le_add_eq (b := (4 * midSteps mid + 9 * m_tl)) (by oring)
    calc ((m_tl + 2) + 1) + t_loop
        ≤ EncStep + (m_tl + 1) * EncStep := add_le_add hpre_le ht_loop
      _ = (m_tl + 2) * EncStep := by oring
  · simpa [anchorCfg, hchain_tl] using run_comp2 s_cr s_a1 s_loop

private theorem initSimFromTail_execV [V↓[ℒₒᵣ] ⊧* Peano] (idx0 : Nat)
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (initSimFromTail idx0) p base exits)
    {w_cur lw_cur w_x lw_x tl m_tl : V}
    (hw_cur : BinarySymbols w_cur lw_cur) (hcur_pos : 1 ≤ lw_cur)
    (hw_x : BinarySymbols w_x lw_x) (hx_pos : 1 ≤ lw_x)
    (htl : BinarySymbols tl m_tl) (H bL bR : V) :
    ∃ t r_sim bL' bR' : V,
      RSimEnc tl r_sim ∧
      t ≤ (m_tl + 3) * (4 * (lw_cur + lw_x + H + 7) + 12 * m_tl + 36) +
        ((idx0 : V) + 1) * (2 * ((idx0 : V) + 1) + 5) ∧
      runP p (anchorCfg base tl bL [w_cur, w_x, unaryCounter 0 H] 0 bR) t =
      anchorCfg (exits 0) (repeatCons 2 (idx0 : V) (1 ∷ 0)) bL'
        [w_cur, w_x, unaryCounter 0 H] r_sim bR' := by
  let mid3 := [w_cur, w_x, unaryCounter 0 H]
  have hucH : BinarySymbols (unaryCounter 0 H) (H + 1) := by
    simpa using unaryCounter_binarySymbols 0 H
  have hmid3 : ValidMid mid3 := validMid_cons hw_cur hcur_pos
    (validMid_cons hw_x hx_pos (validMid_singleton hucH le_add_self))
  have hms3 : midSteps mid3 = lw_cur + lw_x + H + 7 := by
    dsimp only [mid3]; simp [midSteps, hw_cur.1, hw_x.1, hucH.1]; oring
  obtain ⟨hbody, hpush_idx⟩ := Installed.seq_split h (by simp)
  obtain ⟨hpop, hg0, hc1, hc2⟩ := Installed.seq3_split hbody (by simp) (by simp) (by simp)
  rcases zero_or_succ m_tl with rfl | ⟨m', rfl⟩
  · obtain rfl : tl = 0 := (binarySymbols_zero tl).mp htl
    have sp := popLeftBit_nil_execV hpop bL (chainRight mid3 0 bR)
    rw [exits3_zero] at sp
    have sg := gotoExit_execV 0 hg0 (blanksV (bL - 1 + 1)) 0 (chainRight mid3 0 bR) (by norm_num)
    rw [exits1_app] at sg
    obtain ⟨t_pu, bL', ht_pu, spu⟩ := pushUnaryIdx_execV idx0 hpush_idx
      (by simp : BinarySymbols (0 : V) 0) (bL - 1 + 1) (chainRight mid3 0 bR)
    rw [zero_add] at ht_pu
    rw [← revApp_nil (blanksV bL)] at sp
    rw [← revApp_nil (blanksV (bL - 1 + 1))] at sp sg
    refine ⟨5 + 1 + t_pu, 0, bL', bR, RSimEnc_zero, ?_, run_comp2 sp sg spu⟩
    have h6 : (5 + 1 : V) ≤ (0 + 3) * (4 * (lw_cur + lw_x + H + 7) + 12 * 0 + 36) := by
      calc (5 + 1 : V) ≤ 192 := by norm_num
        _ ≤ 192 + 12 * (lw_cur + lw_x + H) := le_self_add
        _ = (0 + 3) * (4 * (lw_cur + lw_x + H + 7) + 12 * 0 + 36) := by oring
    exact add_le_add h6 ht_pu
  · obtain ⟨b0, hb0, tl', rfl, htl'⟩ := (binarySymbols_succ tl m').mp htl
    have hsym : b0 + 1 = 1 ∨ b0 + 1 = 2 := by
      rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb0) with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr one_add_one_eq_two
    have sp := popLeftBit_cons_execV hpop hsym htl' bL (chainRight mid3 0 bR)
    let bBodyBlock : Block 1 := seq3 popLeftBit (gotoExit 0)
      ((pushLeftBit false).seq ((crossLeft 1).seq ((encodeRightToRSim 3).seq
        ((crossRight 1).seq (wipeLeft.seq (gotoExit 0))))))
      ((pushLeftBit true).seq ((crossLeft 1).seq ((encodeRightToRSim 3).seq
        ((crossRight 1).seq (wipeLeft.seq (gotoExit 0))))))
    have hbranch : ∀ {a_hd : V} {bBr : Nat} (b : Bool),
        a_hd = (if b then 2 else 1) →
        BinarySymbols (a_hd ∷ tl') (m' + 1) →
        Installed ((pushLeftBit b).seq ((crossLeft 1).seq ((encodeRightToRSim 3).seq
          ((crossRight 1).seq (wipeLeft.seq (gotoExit 0)))))) p
          bBr (exits1 (base + bBodyBlock.len)) →
        runP p (anchorCfg base (a_hd ∷ tl') bL mid3 0 bR) (2 * m' + 7) =
          anchorCfg bBr tl' (bL - 1 + 1 + 1) mid3 0 bR →
        ∃ t_b r_sim bL₁ bR₁ : V,
          RSimEnc (a_hd ∷ tl') r_sim ∧
          t_b ≤ ((m' + 1) + 3) * (4 * (lw_cur + lw_x + H + 7) + 12 * (m' + 1) + 36) ∧
          runP p (anchorCfg base (a_hd ∷ tl') bL mid3 0 bR) t_b =
          anchorCfg (base + bBodyBlock.len) 0 bL₁ mid3 r_sim bR₁ := by
      intro a_hd bBr b hab htl_a hcb hs_pop
      obtain ⟨hpb, r1⟩ := Installed.seq_split hcb (by simp)
      obtain ⟨hcl1, r2⟩ := Installed.seq_split r1 (by simp)
      obtain ⟨henc, r3⟩ := Installed.seq_split r2 (by simp)
      obtain ⟨hcr1, r4⟩ := Installed.seq_split r3 (by simp)
      obtain ⟨hwl, hg_end⟩ := Installed.seq_split r4 (by simp)
      have s_pb := pushLeftBit_execV b hpb htl' (bL - 1 + 1 + 1) (chainRight mid3 0 bR)
      rw [exits1_app, ← hab] at s_pb
      have htl_len : BinarySymbols (a_hd ∷ tl') (len (a_hd ∷ tl')) := by rwa [htl_a.1]
      obtain ⟨bR₁, s_cl⟩ := crossLeft_one_shift hcl1 htl_len (bL - 1 + 1 + 1 - 1) mid3 0 bR
      rw [exits1_app, htl_a.1] at s_cl
      obtain ⟨t_enc, r_sim, bR₂, hrs_enc, ht_enc, s_enc⟩ :=
        encodeRightToRSim_execV mid3 (Nat.zero_lt_succ 2) henc hmid3 htl_a (bL - 1 + 1 + 1 - 1 - 1) bR₁
      rw [exits1_app] at s_enc
      rw [hms3] at ht_enc
      obtain ⟨bR₃, s_cr⟩ := crossRight_one_shift hcr1 htl_len (bL - 1 + 1 + 1 - 1 - 1) mid3 r_sim bR₂
      rw [exits1_app, htl_a.1] at s_cr
      obtain ⟨t_wl, bL₁, ht_wl, s_wl⟩ := wipeLeft_execV hwl htl_a
        (bL - 1 + 1 + 1 - 1 - 1 + 1) (chainRight mid3 r_sim bR₃)
      rw [exits1_app] at s_wl
      have s_g := gotoExit_execV 0 hg_end (blanksV bL₁) 0 (chainRight mid3 r_sim bR₃) (by norm_num)
      rw [exits1_app] at s_g
      rw [← revApp_nil (blanksV bL₁)] at s_wl s_g
      refine ⟨(2 * m' + 7) + (2 * m' + 5) + ((m' + 1) + 2) + t_enc + ((m' + 1) + 2) + t_wl + 1,
        r_sim, bL₁, bR₃, hrs_enc, ?_,
        run_comp2 (run_comp2 (run_comp2 hs_pop s_pb s_cl) s_enc s_cr) s_wl s_g⟩
      set S3 := lw_cur + lw_x + H + 7
      calc (2 * m' + 7) + (2 * m' + 5) + ((m' + 1) + 2) + t_enc + ((m' + 1) + 2) + t_wl + 1
          ≤ (2 * m' + 7) + (2 * m' + 5) + ((m' + 1) + 2) +
              ((m' + 1) + 2) * (4 * S3 + 10 * (m' + 1) + 20) +
              ((m' + 1) + 2) + ((m' + 1) + 4) * ((m' + 1) + 4) + 1 :=
            add_le_r (add_le_add (add_le_add
              (add_le_l ht_enc) (le_refl _)) ht_wl)
        _ ≤ ((2 * m' + 7) + (2 * m' + 5) + ((m' + 1) + 2) +
              ((m' + 1) + 2) * (4 * S3 + 10 * (m' + 1) + 20) +
              ((m' + 1) + 2) + ((m' + 1) + 4) * ((m' + 1) + 4) + 1) +
              (4 * S3 + m' * m' + 20 * m' + 58) := le_self_add
        _ = ((m' + 1) + 3) * (4 * S3 + 12 * (m' + 1) + 36) := by oring
    obtain ⟨t_b, r_sim, bL₁, bR₁, hrs_enc, ht_b, s_b⟩ :
        ∃ t_b r_sim bL₁ bR₁ : V,
          RSimEnc ((b0 + 1) ∷ tl') r_sim ∧
          t_b ≤ ((m' + 1) + 3) * (4 * (lw_cur + lw_x + H + 7) + 12 * (m' + 1) + 36) ∧
          runP p (anchorCfg base ((b0 + 1) ∷ tl') bL mid3 0 bR) t_b =
          anchorCfg (base + bBodyBlock.len) 0 bL₁ mid3 r_sim bR₁ := by
      rcases hsym with h1 | h2
      · rw [h1] at htl sp ⊢
        have hif : (if (1 : V) = 2 then (2 : Fin 3) else 1) = 1 := by norm_num
        rw [hif, exits3_one] at sp
        exact hbranch false rfl htl hc1 sp
      · rw [h2] at htl sp ⊢
        have hif : (if (2 : V) = 2 then (2 : Fin 3) else 1) = 2 := by simp
        rw [hif, exits3_two] at sp
        exact hbranch true rfl htl hc2 sp
    obtain ⟨t_pu, bL', ht_pu, spu⟩ := pushUnaryIdx_execV idx0 hpush_idx
      (by simp : BinarySymbols (0 : V) 0) bL₁ (chainRight mid3 r_sim bR₁)
    rw [zero_add] at ht_pu
    change ArithmeticExecution.run _ (anchorCfg (base + bBodyBlock.len) 0 bL₁ mid3 r_sim bR₁) t_pu = _ at spu
    exact ⟨t_b + t_pu, r_sim, bL', bR₁, hrs_enc, add_le_add ht_b ht_pu,
      run_comp s_b spu⟩

private theorem initSimTape_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed initSimTape p base exits)
    {w_cur lw_cur w_x lw_x : V}
    (hw_cur : BinarySymbols w_cur lw_cur) (hcur_pos : 1 ≤ lw_cur)
    (hw_x : BinarySymbols w_x lw_x) (hx_pos : 1 ≤ lw_x)
    (q_x : V) (hq_pos : 1 ≤ WordNormalization.length q_x) (H bL bR : V) :
    ∃ t r_sim bL' bR' : V,
      (fstIdx (input q_x) = 1 ∨ fstIdx (input q_x) = 2) ∧
      RSimEnc (sndIdx (input q_x)) r_sim ∧
      len (sndIdx (input q_x)) ≤ WordNormalization.length q_x ∧
      t ≤ 20 * (H + lw_cur + lw_x + WordNormalization.length q_x + 8) *
        (H + lw_cur + lw_x + WordNormalization.length q_x + 8) ∧
      runP p (anchorCfg base (input q_x) bL [w_cur, w_x] (unaryCounter 0 H) bR) t =
      anchorCfg (exits 0) (repeatCons 2 (fstIdx (input q_x)) (1 ∷ 0)) bL'
        [w_cur, w_x, unaryCounter 0 H] r_sim bR' := by
  let lq := WordNormalization.length q_x
  have hq_bs := input_binarySymbols q_x
  obtain ⟨m', hm_eq⟩ := le_iff_exists_add.mp hq_pos
  rw [add_comm] at hm_eq
  have hq_bs' : BinarySymbols (input q_x) (m' + 1) := by rwa [hm_eq] at hq_bs
  obtain ⟨b0, hb0, tl, hq_ad, htl⟩ := (binarySymbols_succ (input q_x) m').mp hq_bs'
  have hsym : b0 + 1 = 1 ∨ b0 + 1 = 2 := by
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb0) with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr one_add_one_eq_two
  have hfst : fstIdx (input q_x) = b0 + 1 := by rw [hq_ad]; simp
  have hsnd : sndIdx (input q_x) = tl := by rw [hq_ad]; simp
  have hm'_le : m' ≤ lq := by dsimp only [lq]; rw [hm_eq]; exact le_self_add
  obtain ⟨hpop, _, hi1, hi2⟩ := Installed.seq3_split h (by simp) (by simp) (by simp)
  rw [← anchorCfg_three_zero base (input q_x) bL w_cur w_x (unaryCounter_ne_zero 0 H) bR]
  rw [hq_ad]
  have sp := popLeftBit_cons_execV hpop hsym htl bL
    (chainRight [w_cur, w_x, unaryCounter 0 H] 0 bR)
  have hbound : ∀ {t_i : V} (idx0 : Nat), idx0 ≤ 2 →
      t_i ≤ (m' + 3) * (4 * (lw_cur + lw_x + H + 7) + 12 * m' + 36) +
        ((idx0 : V) + 1) * (2 * ((idx0 : V) + 1) + 5) →
      (2 * m' + 7) + t_i ≤
        20 * (H + lw_cur + lw_x + lq + 8) * (H + lw_cur + lw_x + lq + 8) := by
    intro t_i idx0 hidx ht_i
    have hidx_v : (idx0 : V) ≤ 2 := by exact_mod_cast hidx
    have hpu_le : ((idx0 : V) + 1) * (2 * ((idx0 : V) + 1) + 5) ≤ 33 := by
      have h1 : (idx0 : V) + 1 ≤ 3 := by
        calc (idx0 : V) + 1 ≤ 2 + 1 := add_le_r hidx_v
          _ = 3 := by norm_num
      have h2 : 2 * ((idx0 : V) + 1) + 5 ≤ 11 := by
        calc 2 * ((idx0 : V) + 1) + 5 ≤ 2 * 3 + 5 :=
              add_le_r (mlL h1)
          _ = 11 := by norm_num
      calc ((idx0 : V) + 1) * (2 * ((idx0 : V) + 1) + 5)
          ≤ 3 * 11 := mul_le_V h1 h2
        _ = 33 := by norm_num
    have hti_lq : (2 * m' + 7) + t_i ≤
        (2 * lq + 7) + (lq + 3) * (4 * (lw_cur + lw_x + H + 7) + 12 * lq + 36) + 33 := by
      have hm1 : 2 * m' + 7 ≤ 2 * lq + 7 :=
        add_le_r (mlL hm'_le)
      have hm2 : (m' + 3) * (4 * (lw_cur + lw_x + H + 7) + 12 * m' + 36) ≤
          (lq + 3) * (4 * (lw_cur + lw_x + H + 7) + 12 * lq + 36) :=
        mul_le_mul (add_le_add hm'_le (le_refl 3))
          (add_le_r (add_le_l (mlL hm'_le)))
          z0 z0
      calc (2 * m' + 7) + t_i
          ≤ (2 * lq + 7) + ((lq + 3) * (4 * (lw_cur + lw_x + H + 7) + 12 * lq + 36) + 33) :=
            add_le_add hm1 (le_trans ht_i (add_le_add hm2 hpu_le))
        _ = (2 * lq + 7) + (lq + 3) * (4 * (lw_cur + lw_x + H + 7) + 12 * lq + 36) + 33 := by oring
    set S := lw_cur + lw_x
    rw [show H + lw_cur + lw_x + lq + 8 = H + S + lq + 8 by dsimp only [S]; oring]
    exact scc_initSim_bound (by simpa only [S, add_assoc] using hti_lq)
  simp only [fstIdx_adjoin, sndIdx_adjoin]
  rcases hsym with h1 | h2
  · rw [h1] at sp ⊢
    have hif : (if (1 : V) = 2 then (2 : Fin 3) else 1) = 1 := by norm_num
    rw [hif, exits3_one] at sp
    obtain ⟨t_i, r_sim, bL', bR', hrs_enc, ht_i, s_i⟩ :=
      initSimFromTail_execV 1 hi1 hw_cur hcur_pos hw_x hx_pos htl H (bL - 1 + 1 + 1) bR
    have hcast1 : (((1 : Nat) : V)) = 1 := Nat.cast_one
    rw [hcast1] at s_i
    exact ⟨(2 * m' + 7) + t_i, r_sim, bL', bR', Or.inl rfl, hrs_enc,
      by rw [htl.1]; exact hm'_le, hbound 1 (by omega) ht_i,
      run_comp sp s_i⟩
  · rw [h2] at sp ⊢
    have hif : (if (2 : V) = 2 then (2 : Fin 3) else 1) = 2 := by simp
    rw [hif, exits3_two] at sp
    obtain ⟨t_i, r_sim, bL', bR', hrs_enc, ht_i, s_i⟩ :=
      initSimFromTail_execV 2 hi2 hw_cur hcur_pos hw_x hx_pos htl H (bL - 1 + 1 + 1) bR
    have hcast2 : (((2 : Nat) : V)) = 2 := by simp
    rw [hcast2] at s_i
    exact ⟨(2 * m' + 7) + t_i, r_sim, bL', bR', Or.inr rfl, hrs_enc,
      by rw [htl.1]; exact hm'_le, hbound 2 (by omega) ht_i,
      run_comp sp s_i⟩

/-! ### Simulator Step Gadgets, Dispatch Table, and `simBounded_execV` -/

private noncomputable def finOfSymV (a : V) : Fin 3 :=
  by classical exact if a = 2 then 2 else if a = 1 then 1 else 0

private theorem finOfSymV_zero : finOfSymV (0 : V) = 0 := by
  classical simp [finOfSymV]
private theorem finOfSymV_one : finOfSymV (1 : V) = 1 := by
  classical
  have h12 : ¬((1 : V) = 2) := by norm_num
  simp [finOfSymV, h12]
private theorem finOfSymV_two : finOfSymV (2 : V) = 2 := by
  classical simp [finOfSymV]

private theorem finOfSymV_val_cast {a : V} (ha : a < 3) :
    (((finOfSymV a).val : Nat) : V) = a := by
  rcases sym_lt_three a ha with rfl | rfl | rfl
  · simp [finOfSymV_zero]
  · simp [finOfSymV_one]
  · rw [finOfSymV_two]; simp

private theorem len_sndIdx_le (v : V) : len (sndIdx v) ≤ len v := by
  rcases nil_or_adjoin v with rfl | ⟨a, tl, rfl⟩
  · simp [sndIdx, pi₂_zero]
  · simp [le_self_add]

private theorem symCode_lt_three (sym : BinaryMachine.Symbol) : Encodable.encode sym < 3 := by
  cases sym with
  | none => decide
  | some b => cases b <;> decide

private theorem symOfMod3_encode (sym : BinaryMachine.Symbol) :
    symOfMod3 (Encodable.encode sym) = sym := by
  cases sym with
  | none => rfl
  | some b => cases b <;> rfl

private theorem pushLeftSym_execV [V↓[ℒₒᵣ] ⊧* Peano] (sym : BinaryMachine.Symbol)
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pushLeftSym sym) p base exits)
    {l l_sim : V} (hl : LSimEnc l l_sim) (bL R : V) :
    ∃ t l_sim' bL' : V,
      LSimEnc (((Encodable.encode sym : Nat) : V) ∷ l) l_sim' ∧
      t ≤ 8 * len l + 12 ∧
      runP p (state (base : V) (revApp l_sim (blanksV bL)) 0 R) t =
      state (exits 0 : V) (revApp l_sim' (blanksV bL')) 0 R := by
  have ht_eq : (2 * (2 * len l) + 5) + (2 * (2 * len l + 1) + 5) = 8 * len l + 12 := by oring
  cases sym with
  | none =>
      dsimp only [pushLeftSym] at h
      obtain ⟨hp0, hp1⟩ := Installed.seq_split h (by simp)
      have s0 := pushLeftBit_execV false hp0 hl.1 bL R
      simp only [Bool.false_eq_true, ↓reduceIte, exits1_app] at s0
      have hb0 : BinarySymbols (1 ∷ l_sim) (2 * len l + 1) :=
        (binarySymbols_succ _ _).mpr ⟨0, by norm_num, l_sim, by simp, hl.1⟩
      have s1 := pushLeftBit_execV false hp1 hb0 (bL - 1) R
      simp only [Bool.false_eq_true, ↓reduceIte] at s1
      have henc : LSimEnc (0 ∷ l) (1 ∷ 1 ∷ l_sim) := by
        simpa [show tokB1 (0 : V) = 1 by classical simp [tokB1],
               show tokB0 (0 : V) = 1 by classical simp [tokB0]] using
          LSimEnc_cons (by norm_num : (0 : V) < 3) hl
      exact ⟨_, 1 ∷ 1 ∷ l_sim, bL - 1 - 1, by simpa [encode_none_V] using henc,
        le_of_eq ht_eq, run_comp s0 s1⟩
  | some b =>
      cases b with
      | false =>
          dsimp only [pushLeftSym] at h
          obtain ⟨hp0, hp1⟩ := Installed.seq_split h (by simp)
          have s0 := pushLeftBit_execV true hp0 hl.1 bL R
          simp only [↓reduceIte, exits1_app] at s0
          have hb0 : BinarySymbols (2 ∷ l_sim) (2 * len l + 1) :=
            (binarySymbols_succ _ _).mpr ⟨1, by norm_num, l_sim, by simp [one_add_one_eq_two], hl.1⟩
          have s1 := pushLeftBit_execV false hp1 hb0 (bL - 1) R
          simp only [Bool.false_eq_true, ↓reduceIte] at s1
          have henc : LSimEnc (1 ∷ l) (1 ∷ 2 ∷ l_sim) := by
            simpa [show tokB1 (1 : V) = 1 by classical simp [tokB1],
                   show tokB0 (1 : V) = 2 by classical simp [tokB0]] using
              LSimEnc_cons (by norm_num : (1 : V) < 3) hl
          exact ⟨_, 1 ∷ 2 ∷ l_sim, bL - 1 - 1, by simpa [encode_false_V] using henc,
            le_of_eq ht_eq, run_comp s0 s1⟩
      | true =>
          dsimp only [pushLeftSym] at h
          obtain ⟨hp0, hp1⟩ := Installed.seq_split h (by simp)
          have s0 := pushLeftBit_execV false hp0 hl.1 bL R
          simp only [Bool.false_eq_true, ↓reduceIte, exits1_app] at s0
          have hb0 : BinarySymbols (1 ∷ l_sim) (2 * len l + 1) :=
            (binarySymbols_succ _ _).mpr ⟨0, by norm_num, l_sim, by simp, hl.1⟩
          have s1 := pushLeftBit_execV true hp1 hb0 (bL - 1) R
          simp only [↓reduceIte] at s1
          have henc : LSimEnc (2 ∷ l) (2 ∷ 1 ∷ l_sim) := by
            simpa [show tokB1 (2 : V) = 2 by classical simp [tokB1],
                   show tokB0 (2 : V) = 1 by classical simp [tokB0]] using
              LSimEnc_cons (by norm_num : (2 : V) < 3) hl
          exact ⟨_, 2 ∷ 1 ∷ l_sim, bL - 1 - 1, by simpa [encode_true_V] using henc,
            le_of_eq ht_eq, run_comp s0 s1⟩

private theorem pushRightSym_execV [V↓[ℒₒᵣ] ⊧* Peano] (sym : BinaryMachine.Symbol)
    {p : BinaryMachine.Program} (mid3 : List V) (hlen3 : mid3.length = 3)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pushRightSym sym) p base exits)
    (hmid3 : ValidMid mid3)
    {r r_sim : V} (hr : RSimEnc r r_sim) (u bL bR : V) :
    ∃ t r_sim' bR' : V,
      RSimEnc (((Encodable.encode sym : Nat) : V) ∷ r) r_sim' ∧
      t ≤ 4 * midSteps mid3 + 8 * len r + 12 ∧
      runP p (anchorCfg base u bL mid3 r_sim bR) t =
      anchorCfg (exits 0) u bL mid3 r_sim' bR' := by
  have ht_eq : (2 * midSteps mid3 + 2 * (2 * len r) + 5) +
      (2 * midSteps mid3 + 2 * (2 * len r + 1) + 5) =
      4 * midSteps mid3 + 8 * len r + 12 := by oring
  cases sym with
  | none =>
      dsimp only [pushRightSym] at h
      rw [← hlen3] at h
      obtain ⟨he0, he1⟩ := Installed.seq_split h (by simp)
      obtain ⟨bR₁, s0⟩ := emitRight_anchor_execV false mid3 he0 hmid3 hr.1.1 u bL bR
      simp only [Bool.false_eq_true, ↓reduceIte, exits1_app] at s0
      obtain ⟨bR₂, s1⟩ := emitRight_anchor_execV false mid3 he1 hmid3
        (binarySymbols_concat hr.1.1 (Or.inl rfl)) u bL bR₁
      simp only [Bool.false_eq_true, ↓reduceIte] at s1
      have henc : RSimEnc (0 ∷ r) (concat (concat r_sim 1) 1) := by
        simpa [show tokB1 (0 : V) = 1 by classical simp [tokB1],
               show tokB0 (0 : V) = 1 by classical simp [tokB0]] using
          RSimEnc_cons (by norm_num : (0 : V) < 3) hr
      exact ⟨_, _, bR₂, by simpa [encode_none_V] using henc, le_of_eq ht_eq, run_comp s0 s1⟩
  | some b =>
      cases b with
      | false =>
          dsimp only [pushRightSym] at h
          rw [← hlen3] at h
          obtain ⟨he0, he1⟩ := Installed.seq_split h (by simp)
          obtain ⟨bR₁, s0⟩ := emitRight_anchor_execV false mid3 he0 hmid3 hr.1.1 u bL bR
          simp only [Bool.false_eq_true, ↓reduceIte, exits1_app] at s0
          obtain ⟨bR₂, s1⟩ := emitRight_anchor_execV true mid3 he1 hmid3
            (binarySymbols_concat hr.1.1 (Or.inl rfl)) u bL bR₁
          simp only [↓reduceIte] at s1
          have henc : RSimEnc (1 ∷ r) (concat (concat r_sim 1) 2) := by
            simpa [show tokB1 (1 : V) = 1 by classical simp [tokB1],
                   show tokB0 (1 : V) = 2 by classical simp [tokB0]] using
              RSimEnc_cons (by norm_num : (1 : V) < 3) hr
          exact ⟨_, _, bR₂, by simpa [encode_false_V] using henc, le_of_eq ht_eq, run_comp s0 s1⟩
      | true =>
          dsimp only [pushRightSym] at h
          rw [← hlen3] at h
          obtain ⟨he0, he1⟩ := Installed.seq_split h (by simp)
          obtain ⟨bR₁, s0⟩ := emitRight_anchor_execV true mid3 he0 hmid3 hr.1.1 u bL bR
          simp only [↓reduceIte, exits1_app] at s0
          obtain ⟨bR₂, s1⟩ := emitRight_anchor_execV false mid3 he1 hmid3
            (binarySymbols_concat hr.1.1 (Or.inr rfl)) u bL bR₁
          simp only [Bool.false_eq_true, ↓reduceIte] at s1
          have henc : RSimEnc (2 ∷ r) (concat (concat r_sim 2) 1) := by
            simpa [show tokB1 (2 : V) = 2 by classical simp [tokB1],
                   show tokB0 (2 : V) = 1 by classical simp [tokB0]] using
              RSimEnc_cons (by norm_num : (2 : V) < 3) hr
          exact ⟨_, _, bR₂, by simpa [encode_true_V] using henc, le_of_eq ht_eq, run_comp s0 s1⟩

private theorem popLeftSym_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed popLeftSym p base exits)
    {l l_sim : V} (hl : LSimEnc l l_sim) (bL R : V) :
    ∃ t l_sim' bL' : V,
      fstIdx l < 3 ∧
      LSimEnc (sndIdx l) l_sim' ∧
      t ≤ 8 * len l + 16 ∧
      runP p (state (base : V) (revApp l_sim (blanksV bL)) 0 R) t =
      state (exits (finOfSymV (fstIdx l)) : V) (revApp l_sim' (blanksV bL')) 0 R := by
  obtain ⟨hpop1, hg0, hbr1, hbr2⟩ := Installed.seq3_split h (by simp) (by simp) (by simp)
  rcases nil_or_adjoin l with rfl | ⟨c, l', rfl⟩
  · have hl0 : BinarySymbols l_sim 0 := by simpa using hl.1
    obtain rfl : l_sim = 0 := (binarySymbols_zero l_sim).mp hl0
    have sp := popLeftBit_nil_execV hpop1 bL R
    rw [exits3_zero] at sp
    have sg := gotoExit_execV 0 hg0 (blanksV (bL - 1 + 1)) 0 R (by norm_num)
    have hf0 : fstIdx (0 : V) = 0 := by simp [fstIdx, pi₁_zero]
    have hs0 : sndIdx (0 : V) = 0 := by simp [sndIdx, pi₂_zero]
    rw [hf0, hs0, finOfSymV_zero]
    refine ⟨5 + 1, 0, bL - 1 + 1, by norm_num, LSimEnc_zero, by norm_num, ?_⟩
    simpa only [revApp_nil] using run_comp sp sg
  · obtain ⟨hc, l_sim', rfl, hl'⟩ := LSimEnc_uncons hl
    simp only [fstIdx_adjoin, sndIdx_adjoin]
    have ht_bound : (2 * (2 * len l' + 1) + 7) + (2 * (2 * len l') + 7) + 1 ≤
        8 * len (c ∷ l') + 16 := by
      rw [len_adjoin]
      calc (2 * (2 * len l' + 1) + 7) + (2 * (2 * len l') + 7) + 1
          = 8 * len l' + 17 := by oring
        _ ≤ 8 * len l' + 24 := add_le_l (by norm_num)
        _ = 8 * (len l' + 1) + 16 := by oring
    rcases sym_lt_three c hc with rfl | rfl | rfl
    · have hb1 : tokB1 (0 : V) = 1 := by classical simp [tokB1]
      have hb0 : tokB0 (0 : V) = 1 := by classical simp [tokB0]
      rw [hb1, hb0, finOfSymV_zero]
      have hb_mid : BinarySymbols (1 ∷ l_sim') (2 * len l' + 1) :=
        (binarySymbols_succ _ _).mpr ⟨0, by norm_num, l_sim', by simp, hl'.1⟩
      have sp1 := popLeftBit_cons_execV hpop1 (Or.inl rfl) hb_mid bL R
      rw [hif1_V, exits3_one] at sp1
      obtain ⟨hpop2, _, hg0_b, _⟩ := Installed.seq3_split hbr1 (by simp) (by simp) (by simp)
      have sp2 := popLeftBit_cons_execV hpop2 (Or.inl rfl) hl'.1 (bL - 1 + 1 + 1) R
      rw [hif1_V, exits3_one] at sp2
      have sg := gotoExit_execV 0 hg0_b (revApp l_sim' (blanksV (bL - 1 + 1 + 1 - 1 + 1 + 1))) 0 R
        (by norm_num)
      exact ⟨_, l_sim', _, hc, hl', ht_bound, run_comp2 sp1 sp2 sg⟩
    · have hb1 : tokB1 (1 : V) = 1 := by classical simp [tokB1]
      have hb0 : tokB0 (1 : V) = 2 := by classical simp [tokB0]
      rw [hb1, hb0, finOfSymV_one]
      have hb_mid : BinarySymbols (2 ∷ l_sim') (2 * len l' + 1) :=
        (binarySymbols_succ _ _).mpr ⟨1, by norm_num, l_sim', by simp [one_add_one_eq_two], hl'.1⟩
      have sp1 := popLeftBit_cons_execV hpop1 (Or.inl rfl) hb_mid bL R
      rw [hif1_V, exits3_one] at sp1
      obtain ⟨hpop2, _, _, hg1_b⟩ := Installed.seq3_split hbr1 (by simp) (by simp) (by simp)
      have sp2 := popLeftBit_cons_execV hpop2 (Or.inr rfl) hl'.1 (bL - 1 + 1 + 1) R
      rw [hif2_V, exits3_two] at sp2
      have sg := gotoExit_execV 1 hg1_b (revApp l_sim' (blanksV (bL - 1 + 1 + 1 - 1 + 1 + 1))) 0 R
        (by norm_num)
      exact ⟨_, l_sim', _, hc, hl', ht_bound, run_comp2 sp1 sp2 sg⟩
    · have hb1 : tokB1 (2 : V) = 2 := by classical simp [tokB1]
      have hb0 : tokB0 (2 : V) = 1 := by classical simp [tokB0]
      rw [hb1, hb0, finOfSymV_two]
      have hb_mid : BinarySymbols (1 ∷ l_sim') (2 * len l' + 1) :=
        (binarySymbols_succ _ _).mpr ⟨0, by norm_num, l_sim', by simp, hl'.1⟩
      have sp1 := popLeftBit_cons_execV hpop1 (Or.inr rfl) hb_mid bL R
      rw [hif2_V, exits3_two] at sp1
      obtain ⟨hpop2, _, hg2_b, _⟩ := Installed.seq3_split hbr2 (by simp) (by simp) (by simp)
      have sp2 := popLeftBit_cons_execV hpop2 (Or.inl rfl) hl'.1 (bL - 1 + 1 + 1) R
      rw [hif1_V, exits3_one] at sp2
      have sg := gotoExit_execV 2 hg2_b (revApp l_sim' (blanksV (bL - 1 + 1 + 1 - 1 + 1 + 1))) 0 R
        (by norm_num)
      exact ⟨_, l_sim', _, hc, hl', ht_bound, run_comp2 sp1 sp2 sg⟩

private theorem popRightSym_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} (mid3 : List V) (hlen3 : mid3.length = 3)
    {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed popRightSym p base exits)
    (hmid3 : ValidMid mid3)
    {r r_sim : V} (hr : RSimEnc r r_sim) (u bL bR : V) :
    ∃ t r_sim' bR' : V,
      fstIdx r < 3 ∧
      RSimEnc (sndIdx r) r_sim' ∧
      t ≤ 2 * midSteps mid3 + 8 * len r + 16 ∧
      runP p (anchorCfg base u bL mid3 r_sim bR) t =
      anchorCfg (exits (finOfSymV (fstIdx r))) u bL mid3 r_sim' bR' := by
  have hd3 : 0 < mid3.length := by omega
  have hcl_pos : 0 < (crossLeft mid3.length).len := crossLeft_len_pos hd3
  have h_eq : popRightSym = (crossRight mid3.length).seq (seq3 popRightBit
      ((crossLeft mid3.length).retarget (fun _ => 0))
      (seq3 popRightBit
        ((crossLeft mid3.length).retarget (fun _ => 0))
        ((crossLeft mid3.length).retarget (fun _ => 0))
        ((crossLeft mid3.length).retarget (fun _ => 2)))
      (seq3 popRightBit
        ((crossLeft mid3.length).retarget (fun _ => 0))
        ((crossLeft mid3.length).retarget (fun _ => 1))
        ((crossLeft mid3.length).retarget (fun _ => 1)))) := by
    rw [hlen3]; rfl
  rw [h_eq] at h
  obtain ⟨hcr3, hbody⟩ := Installed.seq_split h (by simp [hcl_pos])
  obtain ⟨hpop1, hcl0, hbr1, hbr2⟩ := Installed.seq3_split hbody
    (by simp [hcl_pos]) (by simp [hcl_pos]) (by simp [hcl_pos])
  obtain ⟨bR₁, s_cr⟩ := crossRight_execV mid3 hcr3 hmid3 (revApp u (blanksV bL)) r_sim bR
  rw [entry_of_pos (crossRight_len_pos hd3), exits1_app] at s_cr
  rcases nil_or_adjoin r with rfl | ⟨c, r', rfl⟩
  · have hr0 : BinarySymbols r_sim 0 := by simpa using hr.1.1
    obtain rfl : r_sim = 0 := (binarySymbols_zero r_sim).mp hr0
    rw [vecApp_nil] at s_cr
    have sp1 := popRightBit_nil_execV hpop1 (fieldsLeft mid3 (revApp u (blanksV bL))) bR₁
    rw [exits3_zero] at sp1
    obtain ⟨bR', s_cl⟩ := crossLeft_execV mid3 hcl0.retarget hmid3 (revApp u (blanksV bL)) 0
      (bR₁ - 1 + 1)
    rw [entry_of_pos hcl_pos, vecApp_nil] at s_cl
    have hf0 : fstIdx (0 : V) = 0 := by simp [fstIdx, pi₁_zero]
    have hs0 : sndIdx (0 : V) = 0 := by simp [sndIdx, pi₂_zero]
    rw [hf0, hs0, finOfSymV_zero]
    refine ⟨midSteps mid3 + 3 + midSteps mid3, 0, bR', by norm_num, RSimEnc_zero, ?_,
      run_comp2 s_cr sp1 s_cl⟩
    calc midSteps mid3 + 3 + midSteps mid3
        = 2 * midSteps mid3 + 3 := by oring
      _ ≤ 2 * midSteps mid3 + 8 * len (0 : V) + 16 := by
          rw [len_nil, mul_zero, add_zero]; exact add_le_l (by norm_num)
  · obtain ⟨hc, r_sim', rfl, hr'⟩ := RSimEnc_uncons hr
    simp only [fstIdx_adjoin, sndIdx_adjoin]
    have ht_bound : midSteps mid3 + (2 * (2 * len r' + 1) + 7) + (2 * (2 * len r') + 7) +
        midSteps mid3 ≤ 2 * midSteps mid3 + 8 * len (c ∷ r') + 16 := by
      rw [len_adjoin]
      calc midSteps mid3 + (2 * (2 * len r' + 1) + 7) + (2 * (2 * len r') + 7) + midSteps mid3
          = 2 * midSteps mid3 + 8 * len r' + 16 := by oring
        _ ≤ 2 * midSteps mid3 + 8 * (len r' + 1) + 16 := le_add_eq (b := 8) (by oring)
    rcases sym_lt_three c hc with rfl | rfl | rfl
    · have hb1 : tokB1 (0 : V) = 1 := by classical simp [tokB1]
      have hb0 : tokB0 (0 : V) = 1 := by classical simp [tokB0]
      rw [hb1, hb0] at s_cr ⊢
      rw [finOfSymV_zero]
      have hmid_bs := binarySymbols_concat hr'.1.1 (Or.inl rfl)
      have sp1 := popRightBit_snoc_execV hpop1 hmid_bs (Or.inl rfl)
        (fieldsLeft mid3 (revApp u (blanksV bL))) bR₁
      rw [hif1_V, exits3_one] at sp1
      obtain ⟨hpop2, _, hcl_b, _⟩ := Installed.seq3_split hbr1
        (by simp [hcl_pos]) (by simp [hcl_pos]) (by simp [hcl_pos])
      have sp2 := popRightBit_snoc_execV hpop2 hr'.1.1 (Or.inl rfl)
        (fieldsLeft mid3 (revApp u (blanksV bL))) (bR₁ - 1 + 1 + 1)
      rw [hif1_V, exits3_one] at sp2
      obtain ⟨bR', s_cl⟩ := crossLeft_execV mid3 hcl_b.retarget hmid3 (revApp u (blanksV bL))
        r_sim' (bR₁ - 1 + 1 + 1 - 1 + 1 + 1)
      rw [entry_of_pos hcl_pos] at s_cl
      exact ⟨_, r_sim', bR', hc, hr', ht_bound, run_comp2 (run_comp s_cr sp1) sp2 s_cl⟩
    · have hb1 : tokB1 (1 : V) = 1 := by classical simp [tokB1]
      have hb0 : tokB0 (1 : V) = 2 := by classical simp [tokB0]
      rw [hb1, hb0] at s_cr ⊢
      rw [finOfSymV_one]
      have hmid_bs := binarySymbols_concat hr'.1.1 (Or.inl rfl)
      have sp1 := popRightBit_snoc_execV hpop1 hmid_bs (Or.inr rfl)
        (fieldsLeft mid3 (revApp u (blanksV bL))) bR₁
      rw [hif2_V, exits3_two] at sp1
      obtain ⟨hpop2, _, hcl_b, _⟩ := Installed.seq3_split hbr2
        (by simp [hcl_pos]) (by simp [hcl_pos]) (by simp [hcl_pos])
      have sp2 := popRightBit_snoc_execV hpop2 hr'.1.1 (Or.inl rfl)
        (fieldsLeft mid3 (revApp u (blanksV bL))) (bR₁ - 1 + 1 + 1)
      rw [hif1_V, exits3_one] at sp2
      obtain ⟨bR', s_cl⟩ := crossLeft_execV mid3 hcl_b.retarget hmid3 (revApp u (blanksV bL))
        r_sim' (bR₁ - 1 + 1 + 1 - 1 + 1 + 1)
      rw [entry_of_pos hcl_pos] at s_cl
      exact ⟨_, r_sim', bR', hc, hr', ht_bound, run_comp2 (run_comp s_cr sp1) sp2 s_cl⟩
    · have hb1 : tokB1 (2 : V) = 2 := by classical simp [tokB1]
      have hb0 : tokB0 (2 : V) = 1 := by classical simp [tokB0]
      rw [hb1, hb0] at s_cr ⊢
      rw [finOfSymV_two]
      have hmid_bs := binarySymbols_concat hr'.1.1 (Or.inr rfl)
      have sp1 := popRightBit_snoc_execV hpop1 hmid_bs (Or.inl rfl)
        (fieldsLeft mid3 (revApp u (blanksV bL))) bR₁
      rw [hif1_V, exits3_one] at sp1
      obtain ⟨hpop2, _, _, hcl_b⟩ := Installed.seq3_split hbr1
        (by simp [hcl_pos]) (by simp [hcl_pos]) (by simp [hcl_pos])
      have sp2 := popRightBit_snoc_execV hpop2 hr'.1.1 (Or.inr rfl)
        (fieldsLeft mid3 (revApp u (blanksV bL))) (bR₁ - 1 + 1 + 1)
      rw [hif2_V, exits3_two] at sp2
      obtain ⟨bR', s_cl⟩ := crossLeft_execV mid3 hcl_b.retarget hmid3 (revApp u (blanksV bL))
        r_sim' (bR₁ - 1 + 1 + 1 - 1 + 1 + 1)
      rw [entry_of_pos hcl_pos] at s_cl
      exact ⟨_, r_sim', bR', hc, hr', ht_bound, run_comp2 (run_comp s_cr sp1) sp2 s_cl⟩

private theorem cleanSimExit_execV [V↓[ℒₒᵣ] ⊧* Peano] (ex : Fin 3)
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (cleanSimExit ex) p base exits)
    {w_cur lw_cur w_x lw_x u mu v mv : V}
    (hw_cur : BinarySymbols w_cur lw_cur) (hcur_pos : 1 ≤ lw_cur)
    (hw_x : BinarySymbols w_x lw_x) (hx_pos : 1 ≤ lw_x)
    (hu : BinarySymbols u mu) (hv : BinarySymbols v mv)
    {m_done r_fuel H : V} (hmr : m_done + r_fuel = H) (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ (mu + 4) * (mu + 4) + (mv + 4) * (mv + 4) + (H + 5) * (H + 5) +
        2 * (lw_cur + lw_x) + 2 * H + 20 ∧
      runP p (anchorCfg base u bL [w_cur, w_x, unaryCounter m_done r_fuel] v bR) t =
      anchorCfg (exits ex) 0 bL' [w_cur, w_x] 0 bR' := by
  let u_cnt := unaryCounter m_done r_fuel
  let mid2 := [w_cur, w_x]
  let mid3 := [w_cur, w_x, u_cnt]
  have huc : BinarySymbols u_cnt (H + 1) := by
    simpa [u_cnt, hmr] using unaryCounter_binarySymbols m_done r_fuel
  have hmid2 := validMid_pair hw_cur hcur_pos hw_x hx_pos
  have hmid3 := validMid_cons hw_cur hcur_pos
    (validMid_cons hw_x hx_pos (validMid_singleton huc le_add_self))
  have hms2 : midSteps mid2 = lw_cur + lw_x + 4 := by
    dsimp only [mid2]; simp [midSteps, hw_cur.1, hw_x.1]; oring
  have hms3 : midSteps mid3 = lw_cur + lw_x + H + 7 := by
    dsimp only [mid3]; simp [midSteps, hw_cur.1, hw_x.1, huc.1]; oring
  obtain ⟨hwl, r1⟩ := Installed.seq_split h.retarget (by simp)
  obtain ⟨hcr3, r2⟩ := Installed.seq_split r1 (by simp)
  obtain ⟨hwr1, r3⟩ := Installed.seq_split r2 (by simp)
  obtain ⟨hcl1, r4⟩ := Installed.seq_split r3 (by simp)
  obtain ⟨hwr2, hcl2⟩ := Installed.seq_split r4 (by simp)
  -- 1. `wipeLeft`:
  obtain ⟨t₁, bL₁, ht₁, s₁⟩ := wipeLeft_execV hwl hu bL (chainRight mid3 v bR)
  rw [exits1_app] at s₁
  -- 2. `crossRight 3`:
  obtain ⟨bR₂, s₂⟩ := crossRight_execV mid3 hcr3 hmid3 (blanksV bL₁) v bR
  have hcr3_ent : entry (crossRight mid3.length) (base + wipeLeft.len)
      (exits1 (base + wipeLeft.len + (crossRight 3).len)) = base + wipeLeft.len :=
    entry_of_pos (crossRight_len_pos (Nat.zero_lt_succ 2)) _ _
  rw [hcr3_ent, exits1_app, hms3] at s₂
  -- 3. `wipeRight`:
  obtain ⟨t₃, bR₃, ht₃, s₃⟩ := wipeRight_execV hwr1 hv (fieldsLeft mid3 (blanksV bL₁)) bR₂
  rw [exits1_app] at s₃
  -- 4. `crossLeft 1`:
  have hfl3 : fieldsLeft mid3 (blanksV bL₁) = revApp u_cnt (0 ∷ fieldsLeft mid2 (blanksV bL₁)) := rfl
  rw [hfl3] at s₃
  have s₄ := crossOneLeft_two hcl1 huc (fieldsLeft mid2 (blanksV bL₁)) (blanksV bR₃)
  rw [exits1_app, zero_adjoin_blanksV] at s₄
  -- 5. `wipeRight` on `u_cnt`:
  obtain ⟨t₅, bR₄, ht₅, s₅⟩ := wipeRight_execV hwr2 huc (fieldsLeft mid2 (blanksV bL₁)) (bR₃ + 1)
  rw [exits1_app] at s₅
  -- 6. `crossLeft 2`:
  rw [← vecApp_nil (blanksV bR₄)] at s₅
  obtain ⟨bR₅, s₆⟩ := crossLeft_execV mid2 hcl2 hmid2 (blanksV bL₁) 0 bR₄
  have hcl2_ent : ∀ (b₀ : Nat) (ex₀ : Fin 1 → Nat),
      entry (crossLeft mid2.length) b₀ ex₀ = b₀ :=
    fun b₀ ex₀ => entry_of_pos (crossLeft_len_pos (Nat.zero_lt_succ 1)) b₀ ex₀
  rw [hcl2_ent, hms2] at s₆
  refine ⟨t₁ + (lw_cur + lw_x + H + 7) + t₃ + ((H + 1) + 2) + t₅ + (lw_cur + lw_x + 4),
    bL₁, bR₅, ?_, ?_⟩
  · have ht₅' : t₅ ≤ (H + 5) * (H + 5) := by
      simpa [show (H + 1) + 4 = H + 5 by oring] using ht₅
    calc t₁ + (lw_cur + lw_x + H + 7) + t₃ + ((H + 1) + 2) + t₅ + (lw_cur + lw_x + 4)
        ≤ (mu + 4) * (mu + 4) + (lw_cur + lw_x + H + 7) +
            (mv + 4) * (mv + 4) + ((H + 1) + 2) +
            (H + 5) * (H + 5) + (lw_cur + lw_x + 4) :=
          add_le_r (add_le_add (add_le_add (add_le_add
            (add_le_r ht₁) ht₃) (le_refl _)) ht₅')
      _ = (mu + 4) * (mu + 4) + (mv + 4) * (mv + 4) + (H + 5) * (H + 5) +
            2 * (lw_cur + lw_x) + 2 * H + 14 := by oring
      _ ≤ (mu + 4) * (mu + 4) + (mv + 4) * (mv + 4) + (H + 5) * (H + 5) +
            2 * (lw_cur + lw_x) + 2 * H + 20 := add_le_l (by norm_num)
  · conv_rhs at s₆ => rw [← revApp_nil (blanksV bL₁)]
    exact run_comp2 (run_comp2 (run_comp s₁ s₂) s₃ s₄) s₅ s₆

private theorem simExecActive_execV [V↓[ℒₒᵣ] ⊧* Peano]
    (sym : BinaryMachine.Symbol) (q' op : Nat)
    (hop : 1 ≤ op ∧ op ≤ 5)
    {p : BinaryMachine.Program} (mid3 : List V) (hlen3 : mid3.length = 3)
    {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (simExecActive sym q' op) p base exits)
    (hmid3 : ValidMid mid3)
    {s l_sim r_sim : V}
    (hhd : head s = ((Encodable.encode sym : Nat) : V))
    (hl : LSimEnc (leftTape s) l_sim)
    (hr : RSimEnc (rightTape s) r_sim)
    (bL bR : V) :
    ∃ t l_sim' r_sim' bL' bR' : V,
      label (ArithmeticExecution.action (q' : V) (op : V) s) = (q' : V) ∧
      head (ArithmeticExecution.action (q' : V) (op : V) s) < 3 ∧
      len (leftTape (ArithmeticExecution.action (q' : V) (op : V) s)) ≤ len (leftTape s) + 1 ∧
      len (rightTape (ArithmeticExecution.action (q' : V) (op : V) s)) ≤ len (rightTape s) + 1 ∧
      LSimEnc (leftTape (ArithmeticExecution.action (q' : V) (op : V) s)) l_sim' ∧
      RSimEnc (rightTape (ArithmeticExecution.action (q' : V) (op : V) s)) r_sim' ∧
      t ≤ 6 * midSteps mid3 + 8 * len (leftTape s) + 8 * len (rightTape s) +
        (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) + 32 ∧
      runP p (anchorCfg base l_sim bL mid3 r_sim bR) t =
      anchorCfg (exits 2) (repeatCons 2
        (3 * label (ArithmeticExecution.action (q' : V) (op : V) s) +
          head (ArithmeticExecution.action (q' : V) (op : V) s))
        (1 ∷ l_sim')) bL' mid3 r_sim' bR' := by
  let Bnd := 6 * midSteps mid3 + 8 * len (leftTape s) + 8 * len (rightTape s) +
    (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) + 32
  have hpu_bound : ∀ {mu : V} (d : Nat), d ≤ 2 → mu ≤ 2 * len (leftTape s) + 2 →
      (((3 * q' + d : Nat) : V) + 1) * (2 * (mu + ((3 * q' + d : Nat) : V) + 1) + 5) ≤
        (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) := by
    intro mu d hd hmu
    have hd_v : (d : V) ≤ 2 := by exact_mod_cast hd
    have hidx_le : ((3 * q' + d : Nat) : V) + 1 ≤ 3 * (q' : V) + 3 := by
      rw [Nat.cast_add, Nat.cast_mul]
      calc (3 : Nat) * (q' : V) + (d : V) + 1
          ≤ 3 * (q' : V) + 2 + 1 := add_le_r (add_le_l hd_v)
        _ = 3 * (q' : V) + 3 := by oring
    have h2_le : 2 * (mu + ((3 * q' + d : Nat) : V) + 1) + 5 ≤
        4 * len (leftTape s) + 6 * (q' : V) + 16 := by
      rw [Nat.cast_add, Nat.cast_mul]
      calc 2 * (mu + ((3 : Nat) * (q' : V) + (d : V)) + 1) + 5
          ≤ 2 * ((2 * len (leftTape s) + 2) + (3 * (q' : V) + 2) + 1) + 5 :=
            add_le_r (mlL
              (add_le_add (add_le_add hmu (add_le_l hd_v)) (le_refl 1)))
        _ ≤ 4 * len (leftTape s) + 6 * (q' : V) + 16 := by
            calc 2 * ((2 * len (leftTape s) + 2) + (3 * (q' : V) + 2) + 1) + 5
                = 4 * len (leftTape s) + 6 * (q' : V) + 15 := by oring
              _ ≤ 4 * len (leftTape s) + 6 * (q' : V) + 16 := add_le_l (by norm_num)
    exact mul_le_V hidx_le h2_le
  rcases (show op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · -- `op = 1` (move left):
    dsimp only [simExecActive, ↓reduceIte] at h
    obtain ⟨hpr, hseq⟩ := Installed.seq_split h (by simp)
    obtain ⟨hpl, hpu0, hpu1, hpu2⟩ := Installed.seq3_split hseq (by simp) (by simp) (by simp)
    obtain ⟨t₁, r_sim', bR₁, hr', ht₁, s₁⟩ := pushRightSym_execV sym mid3 hlen3 hpr hmid3 hr
      l_sim bL bR
    rw [exits1_app] at s₁
    rw [← hhd] at hr'
    obtain ⟨t₂, l_sim', bL₁, hfst_lt, hl', ht₂, s₂⟩ := popLeftSym_execV hpl hl bL
      (chainRight mid3 r_sim' bR₁)
    have hact1 : ArithmeticExecution.action (q' : V) ((1 : Nat) : V) s =
        state (q' : V) (sndIdx (leftTape s)) (fstIdx (leftTape s)) (head s ∷ rightTape s) := by
      simp [ArithmeticExecution.action]
    have hmu' : 2 * len (sndIdx (leftTape s)) ≤ 2 * len (leftTape s) + 2 := by
      calc 2 * len (sndIdx (leftTape s)) ≤ 2 * len (leftTape s) :=
            mlL (len_sndIdx_le _)
        _ ≤ 2 * len (leftTape s) + 2 := le_self_add
    have ht12_pre : ∀ {t₃ : V},
        t₃ ≤ (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) →
        t₁ + t₂ + t₃ ≤ Bnd := by
      intro t₃ ht₃
      dsimp only [Bnd]
      calc t₁ + t₂ + t₃
          ≤ (4 * midSteps mid3 + 8 * len (rightTape s) + 12) +
              (8 * len (leftTape s) + 16) +
              (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) :=
            add_le_add (add_le_add ht₁ ht₂) ht₃
        _ ≤ ((4 * midSteps mid3 + 8 * len (rightTape s) + 12) +
              (8 * len (leftTape s) + 16) +
              (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16)) +
              (2 * midSteps mid3 + 4) := le_self_add
        _ = 6 * midSteps mid3 + 8 * len (leftTape s) + 8 * len (rightTape s) +
              (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) + 32 := by oring
    rcases sym_lt_three (fstIdx (leftTape s)) hfst_lt with hf0 | hf1 | hf2
    · rw [hf0, finOfSymV_zero, exits3_zero] at s₂
      obtain ⟨t₃, bL', ht₃, s₃⟩ := pushUnaryIdx_execV (3 * q' + 0) hpu0.retarget hl'.1 bL₁
        (chainRight mid3 r_sim' bR₁)
      have hidx_eq : (((3 * q' + 0 : Nat) : V)) = 3 * (q' : V) + fstIdx (leftTape s) := by
        rw [hf0]; simp
      rw [hidx_eq] at s₃
      refine ⟨t₁ + t₂ + t₃, l_sim', r_sim', bL', bR₁, ?_⟩
      rw [hact1, state_label, state_head, state_left, state_right, len_adjoin]
      exact ⟨rfl, hfst_lt, le_trans (len_sndIdx_le _) le_self_add, le_refl _, hl', hr',
        ht12_pre (le_trans ht₃ (hpu_bound 0 (by omega) hmu')),
        run_comp2 s₁ s₂ s₃⟩
    · rw [hf1, finOfSymV_one, exits3_one] at s₂
      obtain ⟨t₃, bL', ht₃, s₃⟩ := pushUnaryIdx_execV (3 * q' + 1) hpu1.retarget hl'.1 bL₁
        (chainRight mid3 r_sim' bR₁)
      have hidx_eq : (((3 * q' + 1 : Nat) : V)) = 3 * (q' : V) + fstIdx (leftTape s) := by
        rw [hf1]; simp
      rw [hidx_eq] at s₃
      refine ⟨t₁ + t₂ + t₃, l_sim', r_sim', bL', bR₁, ?_⟩
      rw [hact1, state_label, state_head, state_left, state_right, len_adjoin]
      exact ⟨rfl, hfst_lt, le_trans (len_sndIdx_le _) le_self_add, le_refl _, hl', hr',
        ht12_pre (le_trans ht₃ (hpu_bound 1 (by omega) hmu')),
        run_comp2 s₁ s₂ s₃⟩
    · rw [hf2, finOfSymV_two, exits3_two] at s₂
      obtain ⟨t₃, bL', ht₃, s₃⟩ := pushUnaryIdx_execV (3 * q' + 2) hpu2.retarget hl'.1 bL₁
        (chainRight mid3 r_sim' bR₁)
      have hidx_eq : (((3 * q' + 2 : Nat) : V)) = 3 * (q' : V) + fstIdx (leftTape s) := by
        rw [hf2, Nat.cast_add, Nat.cast_mul]; simp
      rw [hidx_eq] at s₃
      refine ⟨t₁ + t₂ + t₃, l_sim', r_sim', bL', bR₁, ?_⟩
      rw [hact1, state_label, state_head, state_left, state_right, len_adjoin]
      exact ⟨rfl, hfst_lt, le_trans (len_sndIdx_le _) le_self_add, le_refl _, hl', hr',
        ht12_pre (le_trans ht₃ (hpu_bound 2 (by omega) hmu')),
        run_comp2 s₁ s₂ s₃⟩
  · -- `op = 2` (move right):
    have h21 : ¬((2 : Nat) = 1) := by decide
    dsimp only [simExecActive, h21, ↓reduceIte] at h
    obtain ⟨hpl, hseq⟩ := Installed.seq_split h (by simp)
    obtain ⟨hpr, hpu0, hpu1, hpu2⟩ := Installed.seq3_split hseq (by simp) (by simp) (by simp)
    obtain ⟨t₁, l_sim', bL₁, hl', ht₁, s₁⟩ := pushLeftSym_execV sym hpl hl bL
      (chainRight mid3 r_sim bR)
    rw [exits1_app] at s₁
    rw [← hhd] at hl'
    obtain ⟨t₂, r_sim', bR₁, hfst_lt, hr', ht₂, s₂⟩ := popRightSym_execV mid3 hlen3 hpr hmid3 hr
      l_sim' bL₁ bR
    have hact2 : ArithmeticExecution.action (q' : V) ((2 : Nat) : V) s =
        state (q' : V) (head s ∷ leftTape s) (fstIdx (rightTape s)) (sndIdx (rightTape s)) := by
      have hne1 : ¬(((2 : Nat) : V) = 1) := by norm_num
      have heq2 : (((2 : Nat) : V) = 2) := by simp
      simp [ArithmeticExecution.action, hne1, heq2]
    have hmu' : 2 * len (head s ∷ leftTape s) ≤ 2 * len (leftTape s) + 2 := by
      rw [len_adjoin]; ring_nf; exact le_refl _
    have ht12_pre : ∀ {t₃ : V},
        t₃ ≤ (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) →
        t₁ + t₂ + t₃ ≤ Bnd := by
      intro t₃ ht₃
      dsimp only [Bnd]
      calc t₁ + t₂ + t₃
          ≤ (8 * len (leftTape s) + 12) +
              (2 * midSteps mid3 + 8 * len (rightTape s) + 16) +
              (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) :=
            add_le_add (add_le_add ht₁ ht₂) ht₃
        _ ≤ ((8 * len (leftTape s) + 12) +
              (2 * midSteps mid3 + 8 * len (rightTape s) + 16) +
              (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16)) +
              (4 * midSteps mid3 + 4) := le_self_add
        _ = 6 * midSteps mid3 + 8 * len (leftTape s) + 8 * len (rightTape s) +
              (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) + 32 := by oring
    rcases sym_lt_three (fstIdx (rightTape s)) hfst_lt with hf0 | hf1 | hf2
    · rw [hf0, finOfSymV_zero, exits3_zero] at s₂
      obtain ⟨t₃, bL', ht₃, s₃⟩ := pushUnaryIdx_execV (3 * q' + 0) hpu0.retarget hl'.1 bL₁
        (chainRight mid3 r_sim' bR₁)
      have hidx_eq : (((3 * q' + 0 : Nat) : V)) = 3 * (q' : V) + fstIdx (rightTape s) := by
        rw [hf0]; simp
      rw [hidx_eq] at s₃
      refine ⟨t₁ + t₂ + t₃, l_sim', r_sim', bL', bR₁, ?_⟩
      rw [hact2, state_label, state_head, state_left, state_right, len_adjoin]
      exact ⟨rfl, hfst_lt, le_refl _, le_trans (len_sndIdx_le _) le_self_add, hl', hr',
        ht12_pre (le_trans ht₃ (hpu_bound 0 (by omega) hmu')),
        run_comp2 s₁ s₂ s₃⟩
    · rw [hf1, finOfSymV_one, exits3_one] at s₂
      obtain ⟨t₃, bL', ht₃, s₃⟩ := pushUnaryIdx_execV (3 * q' + 1) hpu1.retarget hl'.1 bL₁
        (chainRight mid3 r_sim' bR₁)
      have hidx_eq : (((3 * q' + 1 : Nat) : V)) = 3 * (q' : V) + fstIdx (rightTape s) := by
        rw [hf1]; simp
      rw [hidx_eq] at s₃
      refine ⟨t₁ + t₂ + t₃, l_sim', r_sim', bL', bR₁, ?_⟩
      rw [hact2, state_label, state_head, state_left, state_right, len_adjoin]
      exact ⟨rfl, hfst_lt, le_refl _, le_trans (len_sndIdx_le _) le_self_add, hl', hr',
        ht12_pre (le_trans ht₃ (hpu_bound 1 (by omega) hmu')),
        run_comp2 s₁ s₂ s₃⟩
    · rw [hf2, finOfSymV_two, exits3_two] at s₂
      obtain ⟨t₃, bL', ht₃, s₃⟩ := pushUnaryIdx_execV (3 * q' + 2) hpu2.retarget hl'.1 bL₁
        (chainRight mid3 r_sim' bR₁)
      have hidx_eq : (((3 * q' + 2 : Nat) : V)) = 3 * (q' : V) + fstIdx (rightTape s) := by
        rw [hf2, Nat.cast_add, Nat.cast_mul]; simp
      rw [hidx_eq] at s₃
      refine ⟨t₁ + t₂ + t₃, l_sim', r_sim', bL', bR₁, ?_⟩
      rw [hact2, state_label, state_head, state_left, state_right, len_adjoin]
      exact ⟨rfl, hfst_lt, le_refl _, le_trans (len_sndIdx_le _) le_self_add, hl', hr',
        ht12_pre (le_trans ht₃ (hpu_bound 2 (by omega) hmu')),
        run_comp2 s₁ s₂ s₃⟩
  · -- `op = 3` (write `0`):
    dsimp only [simExecActive, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide, ↓reduceIte] at h
    obtain ⟨t₃, bL', ht₃, s₃⟩ := pushUnaryIdx_execV (3 * q' + 0) h.retarget hl.1 bL
      (chainRight mid3 r_sim bR)
    have hact3 : ArithmeticExecution.action (q' : V) ((3 : Nat) : V) s =
        state (q' : V) (leftTape s) 0 (rightTape s) := by
      have hne1 : ¬(((3 : Nat) : V) = 1) := by norm_num
      have hne2 : ¬(((3 : Nat) : V) = 2) := by norm_num
      have heq3 : (((3 : Nat) : V) = 3) := by norm_num
      simp [ArithmeticExecution.action, hne1, hne2, heq3]
    have hidx_eq : (((3 * q' + 0 : Nat) : V)) = 3 * (q' : V) + 0 := by simp
    rw [hidx_eq] at s₃
    refine ⟨t₃, l_sim, r_sim, bL', bR, ?_⟩
    rw [hact3, state_label, state_head, state_left, state_right]
    refine ⟨rfl, by norm_num, le_self_add, le_self_add, hl, hr, ?_, s₃⟩
    calc t₃ ≤ (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) :=
          le_trans ht₃ (hpu_bound 0 (by omega) le_self_add)
      _ ≤ (6 * midSteps mid3 + 8 * len (leftTape s) + 8 * len (rightTape s)) +
            (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) := le_add_self
      _ ≤ (6 * midSteps mid3 + 8 * len (leftTape s) + 8 * len (rightTape s) +
            (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16)) + 32 := le_self_add
  · -- `op = 4` (write `1`):
    dsimp only [simExecActive, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide,
      show ¬(4 = 3) by decide, ↓reduceIte] at h
    obtain ⟨t₃, bL', ht₃, s₃⟩ := pushUnaryIdx_execV (3 * q' + 1) h.retarget hl.1 bL
      (chainRight mid3 r_sim bR)
    have hact4 : ArithmeticExecution.action (q' : V) ((4 : Nat) : V) s =
        state (q' : V) (leftTape s) 1 (rightTape s) := by
      have hne1 : ¬(((4 : Nat) : V) = 1) := by norm_num
      have hne2 : ¬(((4 : Nat) : V) = 2) := by norm_num
      have hne3 : ¬(((4 : Nat) : V) = 3) := by norm_num
      have heq4 : (((4 : Nat) : V) = 4) := by norm_num
      simp [ArithmeticExecution.action, hne1, hne2, hne3, heq4]
    have hidx_eq : (((3 * q' + 1 : Nat) : V)) = 3 * (q' : V) + 1 := by simp
    rw [hidx_eq] at s₃
    refine ⟨t₃, l_sim, r_sim, bL', bR, ?_⟩
    rw [hact4, state_label, state_head, state_left, state_right]
    refine ⟨rfl, by norm_num, le_self_add, le_self_add, hl, hr, ?_, s₃⟩
    calc t₃ ≤ (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) :=
          le_trans ht₃ (hpu_bound 1 (by omega) le_self_add)
      _ ≤ (6 * midSteps mid3 + 8 * len (leftTape s) + 8 * len (rightTape s)) +
            (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) := le_add_self
      _ ≤ (6 * midSteps mid3 + 8 * len (leftTape s) + 8 * len (rightTape s) +
            (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16)) + 32 := le_self_add
  · -- `op = 5` (write `2`):
    dsimp only [simExecActive, show ¬(5 = 1) by decide, show ¬(5 = 2) by decide,
      show ¬(5 = 3) by decide, show ¬(5 = 4) by decide, ↓reduceIte] at h
    obtain ⟨t₃, bL', ht₃, s₃⟩ := pushUnaryIdx_execV (3 * q' + 2) h.retarget hl.1 bL
      (chainRight mid3 r_sim bR)
    have hact5 : ArithmeticExecution.action (q' : V) ((5 : Nat) : V) s =
        state (q' : V) (leftTape s) 2 (rightTape s) := by
      have hne1 : ¬(((5 : Nat) : V) = 1) := by norm_num
      have hne2 : ¬(((5 : Nat) : V) = 2) := by norm_num
      have hne3 : ¬(((5 : Nat) : V) = 3) := by norm_num
      have hne4 : ¬(((5 : Nat) : V) = 4) := by norm_num
      have heq5 : (((5 : Nat) : V) = 5) := by norm_num
      simp [ArithmeticExecution.action, hne1, hne2, hne3, hne4, heq5]
    have hidx_eq : (((3 * q' + 2 : Nat) : V)) = 3 * (q' : V) + 2 := by
      rw [Nat.cast_add, Nat.cast_mul]; simp
    rw [hidx_eq] at s₃
    refine ⟨t₃, l_sim, r_sim, bL', bR, ?_⟩
    rw [hact5, state_label, state_head, state_left, state_right]
    refine ⟨rfl, by norm_num, le_self_add, le_self_add, hl, hr, ?_, s₃⟩
    calc t₃ ≤ (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) :=
          le_trans ht₃ (hpu_bound 2 (by omega) le_self_add)
      _ ≤ (6 * midSteps mid3 + 8 * len (leftTape s) + 8 * len (rightTape s)) +
            (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16) := le_add_self
      _ ≤ (6 * midSteps mid3 + 8 * len (leftTape s) + 8 * len (rightTape s) +
            (3 * (q' : V) + 3) * (4 * len (leftTape s) + 6 * (q' : V) + 16)) + 32 := le_self_add

private theorem simDispatchList_reach_idx [V↓[ℒₒᵣ] ⊧* Peano]
    (p_cand : BinaryMachine.Program) :
    ∀ (j : Nat) (xs : List Nat) (hj : j < xs.length)
      {p : BinaryMachine.Program} {base : Nat} {exits : Fin 3 → Nat},
      Installed (simDispatchList p_cand xs) p base exits →
      ∀ {l_sim mu : V}, BinarySymbols l_sim mu → ∀ (bL R : V),
        ∃ (b_j : Nat) (t bL' : V),
          Installed (simHandleIdx p_cand xs[j]) p b_j exits ∧
          t ≤ ((j : V) + 1) * (2 * mu + 2 * (j : V) + 9) ∧
          runP p (state (base : V) (revApp (repeatCons 2 (j : V) (1 ∷ l_sim)) (blanksV bL)) 0 R) t =
          state (b_j : V) (revApp l_sim (blanksV bL')) 0 R
  | _, [], hj, _, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | 0, idx₀ :: rest, _, p, base, exits, h, l_sim, mu, hl_bs, bL, R => by
      dsimp only [simDispatchList] at h
      obtain ⟨hpop, _, hhandle, _⟩ := Installed.seq3_split h (by simp) (by simp) (by simp)
      have sp := popLeftBit_cons_execV hpop (Or.inl rfl) hl_bs bL R
      rw [hif1_V, exits3_one] at sp
      refine ⟨_, 2 * mu + 7, bL - 1 + 1 + 1, hhandle, ?_, by simpa using sp⟩
      calc 2 * mu + 7 ≤ 2 * mu + 9 := add_le_l (by norm_num)
        _ = (((0 : Nat) : V) + 1) * (2 * mu + 2 * ((0 : Nat) : V) + 9) := by simp
  | j + 1, idx₀ :: rest, hj, p, base, exits, h, l_sim, mu, hl_bs, bL, R => by
      dsimp only [simDispatchList] at h
      obtain ⟨hpop, _, _, hrest⟩ := Installed.seq3_split h (by simp) (by simp) (by simp)
      have hb1 : BinarySymbols (1 ∷ l_sim) (mu + 1) :=
        (binarySymbols_succ _ _).mpr ⟨0, by norm_num, l_sim, by simp, hl_bs⟩
      have hbj : BinarySymbols (repeatCons 2 (j : V) (1 ∷ l_sim)) ((mu + 1) + (j : V)) := by
        rw [repeatCons_eq_vecApp, add_comm (mu + 1)]
        exact binarySymbols_vecApp (binarySymbols_repeatCons (Or.inr rfl) (j : V)) hb1
      have hrep_succ : repeatCons 2 (((j + 1 : Nat) : V)) (1 ∷ l_sim) =
          2 ∷ repeatCons 2 (j : V) (1 ∷ l_sim) := by
        rw [Nat.cast_add, Nat.cast_one, repeatCons_succ]
      have sp := popLeftBit_cons_execV hpop (Or.inr rfl) hbj bL R
      rw [hif2_V, exits3_two] at sp
      have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
      obtain ⟨b_j, t', bL', hh_j, ht', s_rec⟩ :=
        simDispatchList_reach_idx p_cand j rest hj' hrest hl_bs (bL - 1 + 1 + 1) R
      rw [hrep_succ]
      refine ⟨b_j, (2 * ((mu + 1) + (j : V)) + 7) + t', bL', hh_j, ?_, run_comp sp s_rec⟩
      rw [Nat.cast_add, Nat.cast_one]
      have h1 : 2 * ((mu + 1) + (j : V)) + 7 ≤ 2 * mu + 2 * ((j : V) + 1) + 9 := by
        calc 2 * ((mu + 1) + (j : V)) + 7 = 2 * mu + 2 * ((j : V) + 1) + 7 := by oring
          _ ≤ 2 * mu + 2 * ((j : V) + 1) + 9 := add_le_l (by norm_num)
      have h2 : ((j : V) + 1) * (2 * mu + 2 * (j : V) + 9) ≤
          ((j : V) + 1) * (2 * mu + 2 * ((j : V) + 1) + 9) :=
        mlL
          (add_le_r (add_le_l (mlL le_self_add)))
      calc (2 * ((mu + 1) + (j : V)) + 7) + t'
          ≤ (2 * mu + 2 * ((j : V) + 1) + 9) + ((j : V) + 1) * (2 * mu + 2 * ((j : V) + 1) + 9) :=
            add_le_add h1 (le_trans ht' h2)
        _ = (((j : V) + 1) + 1) * (2 * mu + 2 * ((j : V) + 1) + 9) := by oring

private theorem sym_of_lt_three_V {h_v : V} (hh : h_v < 3) :
    ∃ sym : BinaryMachine.Symbol, h_v = ((Encodable.encode sym : Nat) : V) := by
  rcases sym_lt_three h_v hh with rfl | rfl | rfl
  · exact ⟨none, encode_none_V.symm⟩
  · exact ⟨some false, encode_false_V.symm⟩
  · exact ⟨some true, encode_true_V.symm⟩

private theorem eval_of_fixed_step {e q_x s m_done r_fuel H : V}
    (hmr : m_done + r_fuel = H)
    (hs : s = ArithmeticExecution.run e (ArithmeticEvaluator.init q_x) m_done)
    (hfix : ArithmeticExecution.next e s = s) :
    ArithmeticEvaluator.evaluate e q_x H = ArithmeticExecution.observe e s := by
  rw [ArithmeticEvaluator.evaluate, ← hmr, ArithmeticRunLaws.run_add, ← hs,
    ArithmeticRunLaws.run_fixed e s r_fuel hfix]

private noncomputable def tailWith (u_cnt r_sim : V) : V :=
  if r_sim = 0 then u_cnt else vecApp u_cnt (0 ∷ r_sim)

private theorem vecApp_tailWith (u_cnt r_sim bR : V) :
    vecApp (tailWith u_cnt r_sim) (blanksV bR) = vecApp u_cnt (rightEnd r_sim bR) := by
  by_cases hr : r_sim = 0 <;> simp [tailWith, rightEnd, hr, vecApp_assoc]

private theorem chainRight_three_eq_tailWith {u_cnt : V} (hu : u_cnt ≠ 0)
    (w₁ w₂ r_sim bR : V) :
    chainRight [w₁, w₂, u_cnt] r_sim bR = chainRight [w₁, w₂] (tailWith u_cnt r_sim) bR := by
  have htw : tailWith u_cnt r_sim ≠ 0 := by
    by_cases hr : r_sim = 0
    · simp [tailWith, hr, hu]
    · simp only [tailWith, hr, ↓reduceIte]
      intro h0
      have hl := congrArg len h0
      simp [len_vecApp, len_adjoin] at hl
  simp [chainRight, rightEnd, htw, vecApp_tailWith]


private theorem simBounded_loop_definable (bLoop q_exit : Nat)
    (ep e_v q_x lq P_v H SimStep CleanBnd w_cur w_x : V) :
    Language.DefinablePred ℒₒᵣ fun r_fuel : V =>
      ∀ m_done s l_sim r_sim bL bR : V,
        m_done + r_fuel = H →
        s = ArithmeticExecution.run e_v (ArithmeticEvaluator.init q_x) m_done →
        label s < P_v →
        head s < 3 →
        LSimEnc (leftTape s) l_sim →
        RSimEnc (rightTape s) r_sim →
        len (leftTape s) ≤ lq + m_done →
        len (rightTape s) ≤ lq + m_done →
        ∃ t bL' bR' : V,
          t ≤ r_fuel * SimStep + CleanBnd ∧
          ArithmeticExecution.run ep
            (anchorCfg bLoop (repeatCons 2 (3 * label s + head s) (1 ∷ l_sim)) bL
              [w_cur, w_x, unaryCounter m_done r_fuel] r_sim bR) t =
          anchorCfg q_exit 0 bL' [w_cur, w_x] 0 bR' := by
  dsimp only [anchorCfg, chainRight]; change DPred _; fast_pred

private noncomputable def simExitFin (e q_x H : V) : Fin 2 :=
  @ite _ (ArithmeticEvaluator.evaluate e q_x H = 2) (Classical.propDecidable _) 1 0

private theorem simExitFin_eq_one {e q_x H : V}
    (h : ArithmeticEvaluator.evaluate e q_x H = 2) : simExitFin e q_x H = 1 := by
  simp [simExitFin, h]

private theorem simExitFin_eq_zero {e q_x H : V}
    (h : ArithmeticEvaluator.evaluate e q_x H ≠ 2) : simExitFin e q_x H = 0 := by
  simp [simExitFin, h]

private theorem cleanSimExit_bound_R {t_cl mu mv H lw_cur lw_x R : V}
    (h8_R : (8 : V) ≤ R) (hH_R : H ≤ R) (hsm_R : lw_cur + lw_x ≤ R)
    (hmu : mu ≤ 2 * R) (hmv : mv ≤ 2 * R)
    (htcl : t_cl ≤ (mu + 4) * (mu + 4) + (mv + 4) * (mv + 4) + (H + 5) * (H + 5) +
      2 * (lw_cur + lw_x) + 2 * H + 20) :
    t_cl ≤ 24 * R * R := by
  have hmu3 : mu + 4 ≤ 3 * R := by
    calc mu + 4 ≤ 2 * R + 8 := add_le_add hmu (by norm_num)
      _ ≤ 2 * R + R := add_le_l h8_R
      _ = 3 * R := by oring
  have hmv3 : mv + 4 ≤ 3 * R := by
    calc mv + 4 ≤ 2 * R + 8 := add_le_add hmv (by norm_num)
      _ ≤ 2 * R + R := add_le_l h8_R
      _ = 3 * R := by oring
  have hH5 : H + 5 ≤ 2 * R := by
    calc H + 5 ≤ R + 8 := add_le_add hH_R (by norm_num)
      _ ≤ R + R := add_le_l h8_R
      _ = 2 * R := by oring
  have hlin : 2 * (lw_cur + lw_x) + 2 * H + 20 ≤ 2 * R * R := by
    have h1 : 2 * (lw_cur + lw_x) + 2 * H + 20 ≤ 8 * R := by
      calc 2 * (lw_cur + lw_x) + 2 * H + 20
          ≤ 2 * R + 2 * R + 4 * 8 :=
            add_le_add (add_le_add (mlL hsm_R)
              (mlL hH_R)) (by norm_num)
        _ ≤ 2 * R + 2 * R + 4 * R :=
            add_le_l (mlL h8_R)
        _ = 8 * R := by oring
    calc 2 * (lw_cur + lw_x) + 2 * H + 20
        ≤ 8 * R := h1
      _ ≤ R * R := Arithmetic.mul_le_mul_right h8_R
      _ ≤ R * R + R * R := le_self_add
      _ = 2 * R * R := by oring
  have htcl_grp : t_cl ≤ ((mu + 4) * (mu + 4) + (mv + 4) * (mv + 4) + (H + 5) * (H + 5)) +
      (2 * (lw_cur + lw_x) + 2 * H + 20) := by
    calc t_cl
        ≤ (mu + 4) * (mu + 4) + (mv + 4) * (mv + 4) + (H + 5) * (H + 5) +
            2 * (lw_cur + lw_x) + 2 * H + 20 := htcl
      _ = ((mu + 4) * (mu + 4) + (mv + 4) * (mv + 4) + (H + 5) * (H + 5)) +
            (2 * (lw_cur + lw_x) + 2 * H + 20) := by oring
  calc t_cl
      ≤ ((3 * R) * (3 * R) + (3 * R) * (3 * R) + (2 * R) * (2 * R)) + 2 * R * R :=
        le_trans htcl_grp (add_le_add (add_le_add
          (add_le_add (mul_sq_mono hmu3) (mul_sq_mono hmv3)) (mul_sq_mono hH5)) hlin)
    _ = 24 * R * R := by oring

private theorem simBounded_loop_execV [V↓[ℒₒᵣ] ⊧* Peano] (e : Nat)
    {p : BinaryMachine.Program} (bLoop : Nat) {exits : Fin 2 → Nat}
    (hdisp : Installed
      (simDispatchList (BinaryMachine.decodeProgram e)
        (List.range (3 * (BinaryMachine.decodeProgram e).length)))
      p bLoop (exits3 (exits 0) (exits 1) bLoop))
    {w_cur lw_cur w_x lw_x H R : V}
    (hw_cur : BinarySymbols w_cur lw_cur) (hcur_pos : 1 ≤ lw_cur)
    (hw_x : BinarySymbols w_x lw_x) (hx_pos : 1 ≤ lw_x)
    (q_x : V)
    (h8_R : (8 : V) ≤ R) (hH_R : H ≤ R) (hsm_R : lw_cur + lw_x ≤ R)
    (hP_R : (((BinaryMachine.decodeProgram e).length : Nat) : V) ≤ R)
    (hlqH_R : WordNormalization.length q_x + H ≤ R)
    (hms3_R : lw_cur + lw_x + H + 7 ≤ R) :
    ∀ r_fuel m_done s l_sim r_sim bL₀ bR₀ : V,
      m_done + r_fuel = H →
      s = ArithmeticExecution.run (e : V) (ArithmeticEvaluator.init q_x) m_done →
      label s < (((BinaryMachine.decodeProgram e).length : Nat) : V) →
      head s < 3 →
      LSimEnc (leftTape s) l_sim →
      RSimEnc (rightTape s) r_sim →
      len (leftTape s) ≤ WordNormalization.length q_x + m_done →
      len (rightTape s) ≤ WordNormalization.length q_x + m_done →
      ∃ t bL' bR' : V,
        t ≤ r_fuel * (112 * ((((BinaryMachine.decodeProgram e).length : Nat) : V) + 1) * R) +
          68 * ((((BinaryMachine.decodeProgram e).length : Nat) : V) + 1) * (R * R) ∧
        runP p (anchorCfg bLoop (repeatCons 2 (3 * label s + head s) (1 ∷ l_sim)) bL₀
            [w_cur, w_x, unaryCounter m_done r_fuel] r_sim bR₀) t =
        anchorCfg (exits (simExitFin (e : V) q_x H)) 0 bL' [w_cur, w_x] 0 bR' := by
  let p_cand := BinaryMachine.decodeProgram e
  let P := p_cand.length
  let lq := WordNormalization.length q_x
  let SimStep := 112 * ((P : V) + 1) * R
  let CleanBnd := 68 * ((P : V) + 1) * (R * R)
  let ex_fin : Fin 2 := simExitFin (e : V) q_x H
  let q_exit : Nat := exits ex_fin
  have he_enc : ((Encodable.encode p_cand : Nat) : V) = (e : V) := by
    rw [ArithmeticCorrespondence.encode_decodeProgram]
  have hlen_e : len (e : V) = (P : V) := by
    rw [← he_enc, len_encode_natCast]
  have h1_R : (1 : V) ≤ R := le_trans (by norm_num : (1 : V) ≤ 8) h8_R
  have hdisp_bound : ∀ {t_d mu : V} (idx : Nat), idx < 3 * P → mu ≤ 2 * R →
      t_d ≤ ((idx : V) + 1) * (2 * mu + 2 * (idx : V) + 9) →
      t_d ≤ 36 * ((P : V) + 1) * R := by
    intro t_d mu idx hidx hmu htd
    have hidx1 : (idx : V) + 1 ≤ 3 * ((P : V) + 1) := by
      have hiv : (idx : V) + 1 ≤ 3 * (P : V) := by exact_mod_cast hidx
      calc (idx : V) + 1 ≤ 3 * (P : V) := hiv
        _ ≤ 3 * (P : V) + 3 := le_self_add
        _ = 3 * ((P : V) + 1) := by oring
    have h2m : 2 * mu + 2 * (idx : V) + 9 ≤ 12 * R := by
      have hiv : (idx : V) ≤ 3 * (P : V) := by exact_mod_cast (Nat.le_of_lt hidx)
      calc 2 * mu + 2 * (idx : V) + 9
          ≤ 2 * (2 * R) + 2 * (3 * R) + 2 * 8 :=
            add_le_add (add_le_add (mlL hmu)
              (mlL (le_trans hiv (mlL hP_R))))
              (by norm_num)
        _ ≤ 4 * R + 6 * R + 2 * R := by
            rw [show 2 * (2 * R) = 4 * R by oring, show 2 * (3 * R) = 6 * R by oring]
            exact add_le_l (mlL h8_R)
        _ = 12 * R := by oring
    calc t_d ≤ (3 * ((P : V) + 1)) * (12 * R) :=
          le_trans htd (mul_le_V hidx1 h2m)
      _ = 36 * ((P : V) + 1) * R := by oring
  have hterm0 : ∀ {t_d t_cl : V},
      t_d ≤ 36 * ((P : V) + 1) * R → t_cl ≤ 24 * R * R →
      t_d + t_cl ≤ CleanBnd := by
    intro t_d t_cl htd htcl
    dsimp only [CleanBnd]
    have htd_RR : 36 * ((P : V) + 1) * R ≤ 36 * ((P : V) + 1) * (R * R) := by
      calc 36 * ((P : V) + 1) * R
          = (36 * ((P : V) + 1) * R) * 1 := (mul_one _).symm
        _ ≤ (36 * ((P : V) + 1) * R) * R := mlL h1_R
        _ = 36 * ((P : V) + 1) * (R * R) := by oring
    have hcl_PP : 24 * R * R ≤ 24 * ((P : V) + 1) * (R * R) := by
      calc 24 * R * R = 24 * 1 * (R * R) := by oring
        _ ≤ 24 * ((P : V) + 1) * (R * R) :=
            Arithmetic.mul_le_mul_right (mlL le_add_self)
    calc t_d + t_cl
        ≤ 36 * ((P : V) + 1) * (R * R) + 24 * ((P : V) + 1) * (R * R) :=
          add_le_add (le_trans htd htd_RR) (le_trans htcl hcl_PP)
      _ ≤ (36 * ((P : V) + 1) * (R * R) + 24 * ((P : V) + 1) * (R * R)) +
            8 * ((P : V) + 1) * (R * R) := le_self_add
      _ = 68 * ((P : V) + 1) * (R * R) := by oring
  have hstep_or_halt : ∀ (m_done r_fuel s l_sim r_sim bL₀ bR₀ : V),
      m_done + r_fuel = H →
      s = ArithmeticExecution.run (e : V) (ArithmeticEvaluator.init q_x) m_done →
      label s < (P : V) →
      head s < 3 →
      LSimEnc (leftTape s) l_sim →
      RSimEnc (rightTape s) r_sim →
      len (leftTape s) ≤ lq + m_done →
      len (rightTape s) ≤ lq + m_done →
      (∃ t bL' bR' : V,
        t ≤ CleanBnd ∧
        runP p (anchorCfg bLoop (repeatCons 2 (3 * label s + head s) (1 ∷ l_sim)) bL₀
            [w_cur, w_x, unaryCounter m_done r_fuel] r_sim bR₀) t =
        anchorCfg q_exit 0 bL' [w_cur, w_x] 0 bR') ∨
      (∃ r' t_step s' l_sim' r_sim' bL' bR' : V,
        r_fuel = r' + 1 ∧
        t_step ≤ SimStep ∧
        s' = ArithmeticExecution.next (e : V) s ∧
        label s' < (P : V) ∧
        head s' < 3 ∧
        LSimEnc (leftTape s') l_sim' ∧
        RSimEnc (rightTape s') r_sim' ∧
        len (leftTape s') ≤ lq + (m_done + 1) ∧
        len (rightTape s') ≤ lq + (m_done + 1) ∧
        runP p (anchorCfg bLoop (repeatCons 2 (3 * label s + head s) (1 ∷ l_sim)) bL₀
            [w_cur, w_x, unaryCounter m_done r_fuel] r_sim bR₀) t_step =
        anchorCfg bLoop (repeatCons 2 (3 * label s' + head s') (1 ∷ l_sim')) bL'
          [w_cur, w_x, unaryCounter (m_done + 1) r'] r_sim' bR') := by
    intro m_done r_fuel s l_sim r_sim bL₀ bR₀ hmr hs hlab hhd hl hr hlen_l hlen_r
    have hm_le_H : m_done ≤ H := by rw [← hmr]; exact le_self_add
    have hl_R : len (leftTape s) ≤ R :=
      le_trans hlen_l (le_trans (add_le_l hm_le_H) hlqH_R)
    have hr_R : len (rightTape s) ≤ R :=
      le_trans hlen_r (le_trans (add_le_l hm_le_H) hlqH_R)
    have hmu_R : 2 * len (leftTape s) ≤ 2 * R := mlL hl_R
    have hmv_R : 2 * len (rightTape s) ≤ 2 * R := mlL hr_R
    have hlab_num : label s < ORingStructure.numeral P := by
      simpa [numeral_eq_natCast] using hlab
    obtain ⟨⟨q_nat, hq_lt⟩, hq_num⟩ := lt_numeral_iff.mp hlab_num
    have hq_eq : label s = (q_nat : V) := by simpa [numeral_eq_natCast] using hq_num
    obtain ⟨sym, hsym_eq⟩ := sym_of_lt_three_V hhd
    have henc_val : (sym = none ∧ Encodable.encode sym = 0) ∨
        (sym = some false ∧ Encodable.encode sym = 1) ∨
        (sym = some true ∧ Encodable.encode sym = 2) := by
      cases sym with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some b => cases b with
        | false => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | true => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    have henc_lt3 : Encodable.encode sym < 3 := by
      rcases henc_val with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
    let idx : Nat := 3 * q_nat + Encodable.encode sym
    have hidx_lt : idx < 3 * P := by dsimp only [idx]; omega
    have hidx_v : (idx : V) = 3 * label s + head s := by
      rw [hq_eq, hsym_eq]; dsimp only [idx]; push_cast; rfl
    have hidx_div : idx / 3 = q_nat := by dsimp only [idx]; omega
    have hidx_mod : symOfMod3 (idx % 3) = sym := by
      rcases henc_val with ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
      · have hm0 : idx % 3 = 0 := by dsimp only [idx]; omega
        simp [hm0, symOfMod3]
      · have hm1 : idx % 3 = 1 := by dsimp only [idx]; omega
        simp [hm1, symOfMod3]
      · have hm2 : idx % 3 = 2 := by dsimp only [idx]; omega
        simp [hm2, symOfMod3]
    have hj_len : idx < (List.range (3 * P)).length := by simpa using hidx_lt
    obtain ⟨b_idx, t_d, bL₁, hh_raw, ht_d, s_disp⟩ :=
      simDispatchList_reach_idx p_cand idx (List.range (3 * P)) hj_len hdisp hl.1 bL₀
        (chainRight [w_cur, w_x, unaryCounter m_done r_fuel] r_sim bR₀)
    rw [List.getElem_range] at hh_raw
    rw [hidx_v] at s_disp
    have htd_R : t_d ≤ 36 * ((P : V) + 1) * R := hdisp_bound idx hidx_lt hmu_R ht_d
    have hins_s : instruction (e : V) (label s) (head s) =
        ((Encodable.encode (BinaryMachine.lookup p_cand q_nat sym) : Nat) : V) := by
      rw [← he_enc, hq_eq, hsym_eq, instruction_natCast]
    dsimp only [simHandleIdx] at hh_raw
    rw [hidx_div, hidx_mod] at hh_raw
    cases hlk : BinaryMachine.lookup p_cand q_nat sym with
    | none =>
        rw [hlk] at hh_raw
        dsimp only at hh_raw
        have hins0 : instruction (e : V) (label s) (head s) = 0 := by rw [hins_s, hlk]; rfl
        have hfix : ArithmeticExecution.next (e : V) s = s := by
          unfold ArithmeticExecution.next; simp [hins0]
        have heval : ArithmeticEvaluator.evaluate (e : V) q_x H ≠ 2 := by
          rw [eval_of_fixed_step hmr hs hfix]
          unfold ArithmeticExecution.observe; simp [hins0]
        have hex0 : exits 0 = q_exit := by dsimp only [q_exit, ex_fin]; rw [simExitFin_eq_zero heval]
        obtain ⟨t_cl, bL', bR', ht_cl, s_cl⟩ := cleanSimExit_execV 0 hh_raw
          hw_cur hcur_pos hw_x hx_pos hl.1 hr.1.1 hmr bL₁ bR₀
        rw [exits3_zero, hex0] at s_cl
        exact Or.inl ⟨t_d + t_cl, bL', bR',
          hterm0 htd_R (cleanSimExit_bound_R h8_R hH_R hsm_R hmu_R hmv_R ht_cl),
          run_comp s_disp s_cl⟩
    | some pair =>
        rcases pair with ⟨q', op⟩
        rw [hlk] at hh_raw
        dsimp only at hh_raw
        have hins_some : instruction (e : V) (label s) (head s) = ⟪(q' : V), (op : V)⟫ + 1 := by
          rw [hins_s, hlk]
          simp [Encodable.encode_some, Encodable.encode_prod_val, pair_natCast]
        have hins_nz : instruction (e : V) (label s) (head s) ≠ 0 := by
          rw [hins_some]; simp
        have hsnd_ins : sndIdx (instruction (e : V) (label s) (head s)) = (op : V) := by
          rw [hins_some]; simp [sndIdx]
        have hfst_ins : π₁ (instruction (e : V) (label s) (head s) - 1) = (q' : V) ∧
            π₂ (instruction (e : V) (label s) (head s) - 1) = (op : V) := by
          rw [hins_some]; simp
        by_cases hop0 : op = 0
        · simp only [hop0, ↓reduceIte] at hh_raw
          subst hop0
          have hfix : ArithmeticExecution.next (e : V) s = s := by
            unfold ArithmeticExecution.next
            simp only [hins_nz, ↓reduceIte, hfst_ins.1, hfst_ins.2]
            split_ifs with hlt
            · simp [ArithmeticExecution.action]
            · rfl
          by_cases hsym_t : (sym == some true) = true
          · simp only [hsym_t, ↓reduceIte] at hh_raw
            have hsym_tr : sym = some true := by simpa using hsym_t
            have hhd2 : head s = 2 := by rw [hsym_eq, hsym_tr, encode_true_V]
            have heval : ArithmeticEvaluator.evaluate (e : V) q_x H = 2 := by
              rw [eval_of_fixed_step hmr hs hfix]
              unfold ArithmeticExecution.observe
              split_ifs with hc
              · exact hhd2
              · exfalso; exact hc ⟨hins_nz, hsnd_ins.trans Nat.cast_zero, Or.inr hhd2⟩
            have hex1 : exits 1 = q_exit := by
              dsimp only [q_exit, ex_fin]; rw [simExitFin_eq_one heval]
            obtain ⟨t_cl, bL', bR', ht_cl, s_cl⟩ := cleanSimExit_execV 1 hh_raw
              hw_cur hcur_pos hw_x hx_pos hl.1 hr.1.1 hmr bL₁ bR₀
            rw [exits3_one, hex1] at s_cl
            exact Or.inl ⟨t_d + t_cl, bL', bR',
              hterm0 htd_R (cleanSimExit_bound_R h8_R hH_R hsm_R hmu_R hmv_R ht_cl),
              run_comp s_disp s_cl⟩
          · have hbf : (sym == some true) = false := Bool.eq_false_iff.mpr hsym_t
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hh_raw
            have hhd_ne2 : head s ≠ 2 := by
              rcases henc_val with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
              · rw [hsym_eq, encode_none_V]; norm_num
              · rw [hsym_eq, encode_false_V]; norm_num
              · simp at hsym_t
            have heval : ArithmeticEvaluator.evaluate (e : V) q_x H ≠ 2 := by
              rw [eval_of_fixed_step hmr hs hfix]
              unfold ArithmeticExecution.observe
              split_ifs with hc
              · exact hhd_ne2
              · norm_num
            have hex0 : exits 0 = q_exit := by
              dsimp only [q_exit, ex_fin]; rw [simExitFin_eq_zero heval]
            obtain ⟨t_cl, bL', bR', ht_cl, s_cl⟩ := cleanSimExit_execV 0 hh_raw
              hw_cur hcur_pos hw_x hx_pos hl.1 hr.1.1 hmr bL₁ bR₀
            rw [exits3_zero, hex0] at s_cl
            exact Or.inl ⟨t_d + t_cl, bL', bR',
              hterm0 htd_R (cleanSimExit_bound_R h8_R hH_R hsm_R hmu_R hmv_R ht_cl),
              run_comp s_disp s_cl⟩
        · simp only [hop0, ↓reduceIte] at hh_raw
          have hop_v_ne0 : ((op : Nat) : V) ≠ 0 := by
            obtain ⟨m_op, rfl⟩ : ∃ m_op, op = m_op + 1 := ⟨op - 1, by omega⟩
            rw [Nat.cast_add, Nat.cast_one]; simp
          have hobs_s : ArithmeticExecution.observe (e : V) s = 0 := by
            unfold ArithmeticExecution.observe
            rw [hsnd_ins]
            simp [hop_v_ne0]
          by_cases hact : 1 ≤ op ∧ op ≤ 5 ∧ q' < P
          · have hdec_t : decide (1 ≤ op ∧ op ≤ 5 ∧ q' < p_cand.length) = true :=
              decide_eq_true hact
            simp only [hdec_t, ↓reduceIte] at hh_raw
            have hcl2_pos : 0 < (crossLeft 2).len := crossLeft_len_pos (Nat.zero_lt_succ 1)
            obtain ⟨hpre, hc0, hc1⟩ := Installed.seq2_split hh_raw
              (Nat.add_pos_left hcl2_pos _) (Nat.add_pos_left hcl2_pos _)
            obtain ⟨hcr2, hmk⟩ := Installed.seq_split hpre (by decide)
            let mid2 := [w_cur, w_x]
            have hmid2 := validMid_pair hw_cur hcur_pos hw_x hx_pos
            have hms2 : midSteps mid2 = lw_cur + lw_x + 4 := by
              dsimp only [mid2]; simp [midSteps, hw_cur.1, hw_x.1]; oring
            have hcr2_ent : ∀ (b₀ : Nat) (ex₀ : Fin 1 → Nat),
                entry (crossRight mid2.length) b₀ ex₀ = b₀ :=
              fun b₀ ex₀ => entry_of_pos (crossRight_len_pos (Nat.zero_lt_succ 1)) b₀ ex₀
            have hcl2_ent : ∀ (b₀ : Nat) (ex₀ : Fin 1 → Nat),
                entry (crossLeft mid2.length) b₀ ex₀ = b₀ :=
              fun b₀ ex₀ => entry_of_pos hcl2_pos b₀ ex₀
            let L₁ := revApp l_sim (blanksV bL₁)
            obtain ⟨bR₁, s_cr2⟩ := crossRight_execV mid2 hcr2 hmid2 L₁
              (tailWith (unaryCounter m_done r_fuel) r_sim) bR₀
            rw [hcr2_ent, exits1_app, hms2,
              ← chainRight_three_eq_tailWith (unaryCounter_ne_zero m_done r_fuel)
                w_cur w_x r_sim bR₀,
              vecApp_tailWith] at s_cr2
            have hmk_raw := markOneTwo_raw_execV hmk m_done r_fuel (fieldsLeft mid2 L₁)
              (rightEnd r_sim bR₁) (fstIdx_rightEnd r_sim bR₁)
            rcases zero_or_succ r_fuel with rfl | ⟨r', rfl⟩
            · -- Exhausted fuel (`r_fuel = 0`, `m_done = H`):
              have hmH : m_done = H := by simpa using hmr
              have heval : ArithmeticEvaluator.evaluate (e : V) q_x H ≠ 2 := by
                rw [ArithmeticEvaluator.evaluate, ← hmH, ← hs, hobs_s]; norm_num
              have hex0 : exits 0 = q_exit := by
                dsimp only [q_exit, ex_fin]; rw [simExitFin_eq_zero heval]
              have s_mk0 := hmk_raw.1 rfl
              rw [exits2_zero, sndIdx_rightEnd, zero_adjoin_vecApp_eq_rightEnd] at s_mk0
              conv_rhs at s_mk0 => rw [← vecApp_tailWith]
              obtain ⟨hcl_back, hclean0⟩ := Installed.seq_split hc0 (by simp)
              obtain ⟨bR₂, s_cl_back⟩ := crossLeft_execV mid2 hcl_back hmid2 L₁
                (tailWith (unaryCounter m_done 0) r_sim)
                (if r_sim = 0 then (if r_sim = 0 then bR₁ - 1 else bR₁) + 1
                  else if r_sim = 0 then bR₁ - 1 else bR₁)
              rw [hcl2_ent, exits1_app, hms2,
                ← chainRight_three_eq_tailWith (unaryCounter_ne_zero m_done 0)
                  w_cur w_x r_sim bR₂] at s_cl_back
              obtain ⟨t_cl, bL', bR', ht_cl, s_cl⟩ := cleanSimExit_execV 0 hclean0
                hw_cur hcur_pos hw_x hx_pos hl.1 hr.1.1 hmr bL₁ bR₂
              rw [exits3_zero, hex0] at s_cl
              have hcl_R := cleanSimExit_bound_R h8_R hH_R hsm_R hmu_R hmv_R ht_cl
              have htd_RR : t_d ≤ 36 * ((P : V) + 1) * (R * R) := by
                calc t_d ≤ 36 * ((P : V) + 1) * R := htd_R
                  _ = (36 * ((P : V) + 1) * R) * 1 := (mul_one _).symm
                  _ ≤ (36 * ((P : V) + 1) * R) * R := mlL h1_R
                  _ = 36 * ((P : V) + 1) * (R * R) := by oring
              have hmid_RR : (lw_cur + lw_x + 4) + (3 * m_done + 5) + (lw_cur + lw_x + 4) ≤
                  7 * ((P : V) + 1) * (R * R) := by
                have h7 := le_trans (scc_sim_mid7 (k := 5) hsm_R (le_trans hm_le_H hH_R) h8_R (by norm_num))
                  (scc_mul_succ_right (7 : V) (P : V) R)
                calc (lw_cur + lw_x + 4) + (3 * m_done + 5) + (lw_cur + lw_x + 4)
                    ≤ (7 * ((P : V) + 1) * R) * 1 := by simpa only [mul_one] using h7
                  _ ≤ (7 * ((P : V) + 1) * R) * R := mlL h1_R
                  _ = 7 * ((P : V) + 1) * (R * R) := by oring
              have hcl_PP : t_cl ≤ 24 * ((P : V) + 1) * (R * R) :=
                le_trans hcl_R (scc_mul_sq_succ 24 (P : V) R)
              refine Or.inl ⟨t_d + (lw_cur + lw_x + 4) + (3 * m_done + 5) +
                (lw_cur + lw_x + 4) + t_cl, bL', bR', ?_,
                run_comp2 (run_comp2 s_disp s_cr2 s_mk0) s_cl_back s_cl⟩
              dsimp only [CleanBnd]
              rw [add_assoc t_d, add_assoc t_d]
              calc t_d + ((lw_cur + lw_x + 4) + (3 * m_done + 5) + (lw_cur + lw_x + 4)) + t_cl
                  ≤ 36 * ((P : V) + 1) * (R * R) + 7 * ((P : V) + 1) * (R * R) +
                      24 * ((P : V) + 1) * (R * R) :=
                    add_le_add (add_le_add htd_RR hmid_RR) hcl_PP
                _ ≤ (36 * ((P : V) + 1) * (R * R) + 7 * ((P : V) + 1) * (R * R) +
                      24 * ((P : V) + 1) * (R * R)) + ((P : V) + 1) * (R * R) := le_self_add
                _ = 68 * ((P : V) + 1) * (R * R) := by oring
            · -- Active step (`r_fuel = r' + 1`, `1 ≤ op ≤ 5`, `q' < P`):
              have s_mk1 := hmk_raw.2 r' rfl
              rw [exits2_one] at s_mk1
              conv_rhs at s_mk1 => rw [← vecApp_tailWith]
              obtain ⟨hcl_back, hact_blk⟩ := Installed.seq_split hc1
                (simExecActive_len_pos sym q' op)
              obtain ⟨bR₂, s_cl_back⟩ := crossLeft_execV mid2 hcl_back hmid2 L₁
                (tailWith (unaryCounter (m_done + 1) r') r_sim) bR₁
              rw [hcl2_ent, exits1_app, hms2,
                ← chainRight_three_eq_tailWith (unaryCounter_ne_zero (m_done + 1) r')
                  w_cur w_x r_sim bR₂] at s_cl_back
              let mid3' := [w_cur, w_x, unaryCounter (m_done + 1) r']
              have hmr' : (m_done + 1) + r' = H := by rw [← hmr]; oring
              have huc' : BinarySymbols (unaryCounter (m_done + 1) r') (H + 1) := by
                simpa [hmr'] using unaryCounter_binarySymbols (m_done + 1) r'
              have hmid3' : ValidMid mid3' := validMid_cons hw_cur hcur_pos
                (validMid_cons hw_x hx_pos (validMid_singleton huc' le_add_self))
              have hms3' : midSteps mid3' = lw_cur + lw_x + H + 7 := by
                dsimp only [mid3']; simp [midSteps, hw_cur.1, hw_x.1, huc'.1]; oring
              obtain ⟨t_act, l_sim', r_sim', bL', bR',
                hlab_act, hhd_act, hll_act, hlr_act, hl_act, hr_act, ht_act, s_act⟩ :=
                simExecActive_execV sym q' op ⟨hact.1, hact.2.1⟩ mid3' rfl hact_blk hmid3'
                  hsym_eq hl hr bL₁ bR₂
              rw [exits3_two] at s_act
              have hnext_eq : ArithmeticExecution.next (e : V) s =
                  ArithmeticExecution.action (q' : V) (op : V) s := by
                conv_lhs => rw [← he_enc, ← state_eta s, hq_eq, hsym_eq]
                rw [next_of_lookup_some p_cand q_nat q' op sym hlk hact.2.2]
                rw [← hq_eq, ← hsym_eq, state_eta]
              let s' := ArithmeticExecution.next (e : V) s
              have hs'_act : s' = ArithmeticExecution.action (q' : V) (op : V) s := hnext_eq
              have hlab_s' : label s' < (P : V) := by
                rw [hs'_act, hlab_act]; exact_mod_cast hact.2.2
              have hhd_s' : head s' < 3 := by rwa [hs'_act]
              have hl_s' : LSimEnc (leftTape s') l_sim' := by rwa [hs'_act]
              have hr_s' : RSimEnc (rightTape s') r_sim' := by rwa [hs'_act]
              have hlen_l' : len (leftTape s') ≤ lq + (m_done + 1) := by
                rw [hs'_act, ← add_assoc]
                exact le_trans hll_act (add_le_r hlen_l)
              have hlen_r' : len (rightTape s') ≤ lq + (m_done + 1) := by
                rw [hs'_act, ← add_assoc]
                exact le_trans hlr_act (add_le_r hlen_r)
              rw [← hs'_act] at s_act
              have hms3'_R : midSteps mid3' ≤ R := by rwa [hms3']
              have ht_act_bound : t_act ≤ 62 * ((P : V) + 1) * R :=
                scc_sim_act_62 ht_act hms3'_R hl_R hr_R (by exact_mod_cast Nat.succ_le_of_lt hact.2.2) hP_R h8_R
              have hmid_step : (lw_cur + lw_x + 4) + (3 * m_done + 6) + (lw_cur + lw_x + 4) ≤
                  7 * ((P : V) + 1) * R :=
                le_trans (scc_sim_mid7 hsm_R (le_trans hm_le_H hH_R) h8_R (by norm_num))
                  (scc_mul_succ_right (7 : V) (P : V) R)
              refine Or.inr ⟨r',
                t_d + (lw_cur + lw_x + 4) + (3 * m_done + 6) + (lw_cur + lw_x + 4) + t_act,
                s', l_sim', r_sim', bL', bR', rfl, ?_, rfl,
                hlab_s', hhd_s', hl_s', hr_s', hlen_l', hlen_r',
                run_comp2 (run_comp2 s_disp s_cr2 s_mk1) s_cl_back s_act⟩
              dsimp only [SimStep]; rw [add_assoc t_d, add_assoc t_d]
              calc t_d + ((lw_cur + lw_x + 4) + (3 * m_done + 6) + (lw_cur + lw_x + 4)) + t_act
                  ≤ 36 * ((P : V) + 1) * R + 7 * ((P : V) + 1) * R + 62 * ((P : V) + 1) * R :=
                    add_le_add (add_le_add htd_R hmid_step) ht_act_bound
                _ ≤ (36 * ((P : V) + 1) * R + 7 * ((P : V) + 1) * R + 62 * ((P : V) + 1) * R) +
                      7 * ((P : V) + 1) * R := le_self_add
                _ = 112 * ((P : V) + 1) * R := by oring
          · -- Out-of-range opcode or state (`¬(1 ≤ op ∧ op ≤ 5 ∧ q' < P)`):
            have hdec_f : decide (1 ≤ op ∧ op ≤ 5 ∧ q' < p_cand.length) = false :=
              decide_eq_false hact
            simp only [hdec_f, Bool.false_eq_true, ↓reduceIte] at hh_raw
            have hfix : ArithmeticExecution.next (e : V) s = s := by
              unfold ArithmeticExecution.next
              simp only [hins_nz, ↓reduceIte, hfst_ins.1, hfst_ins.2]
              split_ifs with hlt
              · rw [hlen_e] at hlt
                have hq'_lt : q' < P := by
                  by_contra hge
                  have hle_v : (P : V) ≤ (q' : V) := by exact_mod_cast (Nat.le_of_not_lt hge)
                  exact not_lt_of_ge hle_v hlt
                have hop_ge6 : 6 ≤ op := by omega
                have h6_v : ((6 : Nat) : V) ≤ (op : V) := by exact_mod_cast hop_ge6
                have hne1 : (op : V) ≠ 1 := by intro hc; rw [hc] at h6_v; norm_num at h6_v
                have hne2 : (op : V) ≠ 2 := by intro hc; rw [hc] at h6_v; norm_num at h6_v
                have hne3 : (op : V) ≠ 3 := by intro hc; rw [hc] at h6_v; norm_num at h6_v
                have hne4 : (op : V) ≠ 4 := by intro hc; rw [hc] at h6_v; norm_num at h6_v
                have hne5 : (op : V) ≠ 5 := by intro hc; rw [hc] at h6_v; norm_num at h6_v
                simp [ArithmeticExecution.action, hne1, hne2, hne3, hne4, hne5]
              · rfl
            have heval : ArithmeticEvaluator.evaluate (e : V) q_x H ≠ 2 := by
              rw [eval_of_fixed_step hmr hs hfix, hobs_s]; norm_num
            have hex0 : exits 0 = q_exit := by
              dsimp only [q_exit, ex_fin]; rw [simExitFin_eq_zero heval]
            obtain ⟨t_cl, bL', bR', ht_cl, s_cl⟩ := cleanSimExit_execV 0 hh_raw
              hw_cur hcur_pos hw_x hx_pos hl.1 hr.1.1 hmr bL₁ bR₀
            rw [exits3_zero, hex0] at s_cl
            exact Or.inl ⟨t_d + t_cl, bL', bR',
              hterm0 htd_R (cleanSimExit_bound_R h8_R hH_R hsm_R hmu_R hmv_R ht_cl),
              run_comp s_disp s_cl⟩
  intro r_fuel
  induction r_fuel using peano_induction
  · exact simBounded_loop_definable bLoop q_exit _ (e : V) q_x lq (P : V) H SimStep CleanBnd
      w_cur w_x
  case zero =>
    intro m_done s l_sim r_sim bL₀ bR₀ hmr hs hlab hhd hl hr hlen_l hlen_r
    rcases hstep_or_halt m_done 0 s l_sim r_sim bL₀ bR₀ hmr hs hlab hhd hl hr hlen_l hlen_r with
      ⟨t, bL', bR', ht, s_end⟩ | ⟨r', _, _, _, _, _, _, h0_eq, _⟩
    · exact ⟨t, bL', bR', by simpa using ht, s_end⟩
    · simp at h0_eq
  case succ r' ih =>
    intro m_done s l_sim r_sim bL₀ bR₀ hmr hs hlab hhd hl hr hlen_l hlen_r
    rcases hstep_or_halt m_done (r' + 1) s l_sim r_sim bL₀ bR₀
        hmr hs hlab hhd hl hr hlen_l hlen_r with
      ⟨t, bL', bR', ht, s_end⟩ |
      ⟨r'', t_step, s', l_sim', r_sim', bL₁, bR₁,
        hr_eq, ht_step, hs', hlab', hhd', hl', hr', hll', hlr', s_one⟩
    · refine ⟨t, bL', bR', ?_, s_end⟩
      calc t ≤ CleanBnd := ht
        _ ≤ (r' + 1) * SimStep + CleanBnd := le_add_self
    · have hr'' : r'' = r' := add_right_cancel hr_eq.symm
      rw [hr''] at s_one
      have hmr' : (m_done + 1) + r' = H := by rw [← hmr]; oring
      have hs_run' : s' = ArithmeticExecution.run (e : V) (ArithmeticEvaluator.init q_x)
          (m_done + 1) := by
        rw [hs', hs, ArithmeticExecution.run_succ]
      obtain ⟨t_rem, bL', bR', ht_rem, s_rem⟩ :=
        ih (m_done + 1) s' l_sim' r_sim' bL₁ bR₁ hmr' hs_run' hlab' hhd' hl' hr' hll' hlr'
      refine ⟨t_step + t_rem, bL', bR', ?_, run_comp s_one s_rem⟩
      calc t_step + t_rem
          ≤ SimStep + (r' * SimStep + CleanBnd) := add_le_add ht_step ht_rem
        _ = (r' + 1) * SimStep + CleanBnd := by oring

private theorem simBounded_execV [V↓[ℒₒᵣ] ⊧* Peano] (e c k : Nat)
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (simBounded e c k) p base exits)
    {w_cur lw_cur w_x lw_x : V}
    (hw_cur : BinarySymbols w_cur lw_cur) (hcur_pos : 1 ≤ lw_cur)
    (hw_x : BinarySymbols w_x lw_x) (hx_pos : 1 ≤ lw_x)
    (q_x : V) (hq_pos : 1 ≤ WordNormalization.length q_x) (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ 256 * ((k : V) + ((BinaryMachine.decodeProgram e).length : V) + 1) *
        (((c : V) * power (WordNormalization.length q_x + 1) (k : V) +
          lw_cur + lw_x + WordNormalization.length q_x +
          ((BinaryMachine.decodeProgram e).length : V) + (c : V) + 8) *
         ((c : V) * power (WordNormalization.length q_x + 1) (k : V) +
          lw_cur + lw_x + WordNormalization.length q_x +
          ((BinaryMachine.decodeProgram e).length : V) + (c : V) + 8)) ∧
      runP p (anchorCfg base 0 bL [w_cur, w_x] (input q_x) bR) t =
      anchorCfg (exits (simExitFin (e : V) q_x
        ((c : V) * power (WordNormalization.length q_x + 1) (k : V)))) 0 bL' [w_cur, w_x] 0 bR' := by
  let p_cand := BinaryMachine.decodeProgram e
  let P := p_cand.length
  let lq := WordNormalization.length q_x
  let H := (c : V) * power (lq + 1) (k : V)
  let R := H + lw_cur + lw_x + lq + (P : V) + (c : V) + 8
  have he_enc : ((Encodable.encode p_cand : Nat) : V) = (e : V) := by
    rw [ArithmeticCorrespondence.encode_decodeProgram]
  have hlen_e : len (e : V) = (P : V) := by
    rw [← he_enc, len_encode_natCast]
  obtain ⟨hfuel, hr_sim⟩ := Installed.seq_split h (by simp)
  obtain ⟨hinit, hloop⟩ := Installed.seq_split hr_sim (by simp)
  have hdisp := Installed.loop2_body (simDispatchList_len_pos _ _) hloop
  obtain ⟨t_fuel, bL₁, bR₁, ht_fuel, s_fuel⟩ := buildFuelUnary_execV c k hfuel
    hw_cur hcur_pos hw_x hx_pos (input_binarySymbols q_x) hq_pos bL bR
  rw [exits1_app] at s_fuel
  obtain ⟨t_init, r_sim₀, bL₂, bR₂, hfst_init, hrs_init, hlen_r₀, ht_init, s_init⟩ :=
    initSimTape_execV hinit hw_cur hcur_pos hw_x hx_pos q_x hq_pos H bL₁ bR₁
  rw [exits1_app] at s_init
  let ex_fin : Fin 2 := simExitFin (e : V) q_x H
  obtain ⟨h8_R, hH_R, hlq_R, hsm_R, hP_R, hlqH_R, hms3_R, hfuel_le, hinit_le⟩ :=
    scc_simBounded_parts H lw_cur lw_x lq (P : V) (c : V)
  have hfuel_R : t_fuel ≤ (64 * (k : V) + 44) * (R * R) := by
    rw [mul_assoc] at ht_fuel
    exact le_trans ht_fuel (mlL (mul_sq_mono hfuel_le))
  have hinit_R : t_init ≤ 20 * (R * R) := by
    rw [mul_assoc] at ht_init
    exact le_trans ht_init (mlL (mul_sq_mono hinit_le))
  change ∃ t bL' bR' : V,
    t ≤ 256 * ((k : V) + (P : V) + 1) * (R * R) ∧
    runP p (anchorCfg base 0 bL [w_cur, w_x] (input q_x) bR) t =
    anchorCfg (exits ex_fin) 0 bL' [w_cur, w_x] 0 bR'
  rcases Nat.eq_zero_or_pos P with hP0 | hP_pos
  · -- `P = 0`: empty program `List.range (3 * P) = []`, `simDispatchList` is `cleanSimExit 0`!
    have hlen0 : (BinaryMachine.decodeProgram e).length = 0 := hP0
    have hdisp0 : Installed (cleanSimExit 0) p
        (base + (buildFuelUnary c k).len + initSimTape.len)
        (exits3 (exits 0) (exits 1) (base + (buildFuelUnary c k).len + initSimTape.len)) := by
      simpa [simDispatchList, hlen0] using hdisp
    have hobs0 : ArithmeticEvaluator.evaluate (e : V) q_x H ≠ 2 := by
      have hins0 : ∀ q_v a_v : V, instruction (e : V) q_v a_v = 0 := by
        intro q_v a_v; unfold instruction; rw [hlen_e, hP0]; simp
      have hfix0 : ∀ s : V, ArithmeticExecution.next (e : V) s = s := by
        intro s; unfold ArithmeticExecution.next; simp [hins0]
      rw [eval_of_fixed_step (zero_add H) (ArithmeticExecution.run_zero _ _).symm (hfix0 _)]
      unfold ArithmeticExecution.observe; simp [hins0]
    have hex0 : ex_fin = 0 := simExitFin_eq_zero hobs0
    rw [hex0]
    have hb1_0 : BinarySymbols ((1 : V) ∷ (0 : V)) 1 := by
      simpa using (binarySymbols_succ ((1 : V) ∷ (0 : V)) 0).mpr ⟨0, by norm_num, 0, by simp, by simp⟩
    have hu_init : BinarySymbols (repeatCons 2 (fstIdx (input q_x)) (1 ∷ 0))
        (fstIdx (input q_x) + 1) := by
      rw [repeatCons_eq_vecApp]
      exact binarySymbols_vecApp (binarySymbols_repeatCons (Or.inr rfl) _) hb1_0
    obtain ⟨t_cl, bL', bR', ht_cl, s_cl⟩ := cleanSimExit_execV 0 hdisp0
      hw_cur hcur_pos hw_x hx_pos hu_init hrs_init.1.1 (zero_add H) bL₂ bR₂
    rw [exits3_zero] at s_cl
    refine ⟨t_fuel + t_init + t_cl, bL', bR', ?_,
      run_comp2 s_fuel s_init s_cl⟩
    have hmu0 : fstIdx (input q_x) + 1 ≤ 2 * R := by
      have hfst_le2 : fstIdx (input q_x) ≤ 2 := by
        rcases hfst_init with hfst1 | hfst2
        · rw [hfst1]; norm_num
        · exact le_of_eq hfst2
      calc fstIdx (input q_x) + 1 ≤ 2 + 1 := add_le_r hfst_le2
        _ ≤ 8 := by norm_num
        _ ≤ R := h8_R
        _ ≤ R + R := le_self_add
        _ = 2 * R := by oring
    have hmv0 : 2 * len (sndIdx (input q_x)) ≤ 2 * R :=
      mlL (le_trans hlen_r₀ hlq_R)
    have hcl_R := cleanSimExit_bound_R h8_R hH_R hsm_R hmu0 hmv0 ht_cl
    rw [mul_assoc 24] at hcl_R
    exact le_trans (add_le_add (add_le_add hfuel_R hinit_R) hcl_R)
      (le_trans (le_self_add (b := (192 * (k : V) + 256 * (P : V) + 168) * (R * R))) (le_of_eq (by oring)))
  · -- `0 < P`: invoke `simBounded_loop_execV`!
    have hlab_init : label (ArithmeticEvaluator.init q_x) < (P : V) := by
      rw [ArithmeticEvaluator.init_label]; exact_mod_cast hP_pos
    have hhd_init : head (ArithmeticEvaluator.init q_x) < 3 := by
      rw [ArithmeticEvaluator.init_head]
      rcases hfst_init with hfst1 | hfst2
      · rw [hfst1]; norm_num
      · rw [hfst2]; norm_num
    have hl_init : LSimEnc (leftTape (ArithmeticEvaluator.init q_x)) 0 := by
      rw [ArithmeticEvaluator.init_left]; exact LSimEnc_zero
    have hr_init : RSimEnc (rightTape (ArithmeticEvaluator.init q_x)) r_sim₀ := by
      rw [ArithmeticEvaluator.init_right]; exact hrs_init
    have hll_init : len (leftTape (ArithmeticEvaluator.init q_x)) ≤ lq + 0 := by
      rw [ArithmeticEvaluator.init_left, len_nil]; exact z0
    have hlr_init : len (rightTape (ArithmeticEvaluator.init q_x)) ≤ lq + 0 := by
      rw [ArithmeticEvaluator.init_right, add_zero]; exact hlen_r₀
    obtain ⟨t_loop, bL', bR', ht_loop, s_loop⟩ :=
      simBounded_loop_execV e (base + (buildFuelUnary c k).len + initSimTape.len) hdisp
        hw_cur hcur_pos hw_x hx_pos q_x h8_R hH_R hsm_R hP_R hlqH_R hms3_R
        H 0 (ArithmeticEvaluator.init q_x) 0 r_sim₀ bL₂ bR₂
        (zero_add H) (ArithmeticExecution.run_zero _ _).symm
        hlab_init hhd_init hl_init hr_init hll_init hlr_init
    have hidx0 : 3 * label (ArithmeticEvaluator.init q_x) + head (ArithmeticEvaluator.init q_x) =
        fstIdx (input q_x) := by
      simp [ArithmeticEvaluator.init_label, ArithmeticEvaluator.init_head]
    rw [hidx0] at s_loop
    refine ⟨t_fuel + t_init + t_loop, bL', bR', ?_,
      run_comp2 s_fuel s_init s_loop⟩
    have hloop_R : t_loop ≤ 180 * ((P : V) + 1) * (R * R) := by
      have hHS : H * (112 * ((P : V) + 1) * R) ≤ 112 * ((P : V) + 1) * (R * R) := by
        calc H * (112 * ((P : V) + 1) * R)
            ≤ R * (112 * ((P : V) + 1) * R) := Arithmetic.mul_le_mul_right hH_R
          _ = 112 * ((P : V) + 1) * (R * R) := by oring
      calc t_loop
          ≤ 112 * ((P : V) + 1) * (R * R) + 68 * ((P : V) + 1) * (R * R) :=
            le_trans ht_loop (add_le_r hHS)
        _ = 180 * ((P : V) + 1) * (R * R) := by oring
    exact le_trans (add_le_add (add_le_add hfuel_R hinit_R) hloop_R)
      (le_trans (le_self_add (b := (192 * (k : V) + 76 * (P : V) + 12) * (R * R))) (le_of_eq (by oring)))

/-! ### Self-Reduction Candidate Block (`tryCandidateBlock`), `tryCandidatesList`, and `combineBlock` -/

private theorem tokNextState_left_le (sym st : V) :
    leftTape (tokNextState sym st) ≤ leftTape st + 1 := by
  unfold tokNextState
  by_cases hp0 : label st = 0
  · by_cases hs : sym = 2 <;> simp [hp0, hs, le_self_add]
  · by_cases hp1 : label st = 1
    · by_cases hs : sym = 2 <;> simp [hp0, hp1, hs, le_self_add]
    · by_cases hp2 : label st = 2
      · by_cases hs : sym = 2 <;> simp [hp0, hp1, hp2, hs, le_self_add]
      · by_cases hp3 : label st = 3
        · by_cases hs : sym = 2 <;> simp [hp0, hp1, hp2, hp3, hs, le_self_add]
        · by_cases hp4 : label st = 4
          · by_cases hs : sym = 2 <;> simp [hp0, hp1, hp2, hp3, hp4, hs]
          · by_cases hp5 : label st = 5
            · by_cases hs : sym = 2
              · simp [hp0, hp1, hp2, hp3, hp4, hp5, hs, le_self_add]
              · by_cases hc : head st < leftTape st <;>
                  simp [hp0, hp1, hp2, hp3, hp4, hp5, hs, hc, le_self_add]
            · simp [hp0, hp1, hp2, hp3, hp4, hp5]

private theorem tokIter_left_le (v₀ t : V) :
    leftTape (π₂ (tokIter v₀ t)) ≤ t := by
  induction t using ISigma1.sigma1_succ_induction
  · change HPred 𝚺 _; fast_hp
  case zero => simp
  case succ t ih =>
    rw [tokIter_succ, tokStepV]
    by_cases hv : π₁ (tokIter v₀ t) = 0
    · simp only [hv, ↓reduceIte]; exact le_add_r ih
    · simp only [hv, ↓reduceIte, pi₂_pair]
      exact le_trans (tokNextState_left_le _ _) (add_le_r ih)

private theorem arityHFS_le_length (x : V) : arityHFS x ≤ WordNormalization.length x :=
  tokIter_left_le (input x) (WordNormalization.length x)

private theorem evalZeroExitIdx_of_zero {y : V} (h : evalFormulaHFS y 0 = 0) :
    evalZeroExitIdx y = 0 := by
  classical simp [evalZeroExitIdx, h]

private theorem evalZeroExitIdx_of_one {y : V} (h : evalFormulaHFS y 0 = 1) :
    evalZeroExitIdx y = 1 := by
  classical simp [evalZeroExitIdx, h]

private theorem evalZeroExitIdx_of_two {y : V} (h : evalFormulaHFS y 0 = 2) :
    evalZeroExitIdx y = 2 := by
  classical simp [evalZeroExitIdx, h]

private theorem tryCandArityZero_len_pos : 0 < tryCandArityZero.len := by
  simp [tryCandArityZero, pushLeftBit_len_pos]
private theorem tryCandPrepQuery_len_pos : 0 < tryCandPrepQuery.len := by
  simp [tryCandPrepQuery, pushLeftBit_len_pos]
private theorem tryCandStep_len_pos (bit : Bool) : 0 < (tryCandStep bit).len := by
  simp [tryCandStep, crossRight_len_pos Nat.zero_lt_one]

attribute [local simp] tryCandArityZero_len_pos tryCandPrepQuery_len_pos tryCandStep_len_pos
  evalZeroAssign_len_pos restrictTransducer_len_pos simBounded_len_pos
  copyNextToLeft_len_pos moveRightToLeft_len_pos tryCandidateBlock_len_pos
  tryCandidatesList_len_pos

private theorem definable_const_prop (C : Prop) {k : Nat} :
    Language.Definable ℒₒᵣ (fun _ : Fin k → V => C) := by
  by_cases hC : C
  · exact Language.Definable.of_iff (Q := fun _ : Fin k → V => (0 : V) = 0)
      (by definability) (by simp [hC])
  · exact Language.Definable.of_iff (Q := fun _ : Fin k → V => (0 : V) = 1)
      (by definability) (by simp [hC])

private theorem satWord_proj_definable {k : Nat} (j : Fin k) :
    Language.Definable ℒₒᵣ (fun w : Fin k → V => satWordDef.Evalb ![w j]) :=
  ⟨⟨Rew.emb ▹ (satWordDef ⇜ ![#j]), fun w => by
    simp [Semiformula.Evalb, Semiformula.eval_substs, Matrix.constant_eq_singleton]⟩⟩

private theorem tryCandArityZero_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed tryCandArityZero p base exits)
    {x_cur x tl m_tl : V}
    (hvalid : evalFormulaHFS x_cur 0 ≠ 0) (har0 : arityHFS x_cur = 0)
    (htl : BinarySymbols tl m_tl) (had : input x_cur = 1 ∷ tl)
    (hx_pos : 1 ≤ WordNormalization.length x)
    (hcur_le : WordNormalization.length x_cur ≤ WordNormalization.length x)
    (bL bR : V) :
    (satWordDef.Evalb ![x_cur] ∧
      ∃ t bL' bR' : V,
        t ≤ 9500 * ((WordNormalization.length x + 1) * (WordNormalization.length x + 1)) ∧
        runP p (anchorCfg base tl bL [input x] 0 bR) t =
        anchorCfg (exits 0) 0 bL' [input x] 0 bR') ∨
    (¬satWordDef.Evalb ![x_cur] ∧
      ∃ t bL' bR' : V,
        t ≤ 9500 * ((WordNormalization.length x + 1) * (WordNormalization.length x + 1)) ∧
        runP p (anchorCfg base tl bL [input x] 0 bR) t =
        anchorCfg (exits 1) 0 bL' [input x] 0 bR') := by
  let lx := WordNormalization.length x
  let X := lx + 1
  have h2_X : (2 : V) ≤ X := by
    dsimp only [X]
    calc (2 : V) = 1 + 1 := one_add_one_eq_two.symm
      _ ≤ lx + 1 := add_le_r hx_pos
  have h1_X : (1 : V) ≤ X := le_trans (by norm_num) h2_X
  have hmtl_le : m_tl ≤ lx := by
    have hlen_cur : WordNormalization.length x_cur = m_tl + 1 := by
      have hb_cur := (input_binarySymbols x_cur).1
      rw [had, len_adjoin, htl.1] at hb_cur
      exact hb_cur.symm
    exact le_trans le_self_add (hlen_cur ▸ hcur_le)
  obtain ⟨hpush, hseq⟩ := Installed.seq_split h (by simp)
  obtain ⟨hev, _, hg1, hg0⟩ := Installed.seq3_split hseq (by simp) (by simp) (by simp)
  have s_push := pushLeftBit_execV false hpush htl bL (chainRight [input x] 0 bR)
  simp only [Bool.false_eq_true, ↓reduceIte, exits1_app, ← had] at s_push
  obtain ⟨t_ev, bL₁, bR₁, ht_ev, s_ev⟩ := evalZeroAssign_execV hev x_cur
    (input_binarySymbols x) hx_pos (bL - 1) bR
  have hbound : (2 * m_tl + 5) + t_ev + 1 ≤ 9500 * (X * X) := by
    have hev_X := scc_ev_9216 ht_ev (le_add_r hcur_le) le_self_add h2_X
    have hlin_X : 2 * m_tl + 6 ≤ 5 * (X * X) := by
      have h5 : 2 * m_tl + 6 ≤ 5 * X := by
        calc 2 * m_tl + 6 ≤ 2 * lx + 3 * 2 := add_le_add (mlL hmtl_le) (by norm_num)
          _ ≤ 2 * X + 3 * X := add_le_add (mlL (le_self_add : lx ≤ lx + 1)) (mlL h2_X)
          _ = 5 * X := by oring
      calc 2 * m_tl + 6 ≤ 5 * X := h5
        _ = 5 * (X * 1) := by oring
        _ ≤ 5 * (X * X) := mlL (mlL h1_X)
    calc (2 * m_tl + 5) + t_ev + 1 = (2 * m_tl + 6) + t_ev := by oring
      _ ≤ 5 * (X * X) + 9216 * (X * X) := add_le_add hlin_X hev_X
      _ ≤ 9500 * (X * X) := le_add_eq (b := 279 * (X * X)) (by oring)
  rcases evalFormulaHFS_range x_cur 0 with h0 | h1 | h2
  · exact absurd h0 hvalid
  · right
    have hnsat : ¬satWordDef.Evalb ![x_cur] := by
      rw [satWordDef_of_arity_zero har0, h1]; norm_num
    rw [evalZeroExitIdx_of_one h1, exits3_one] at s_ev
    have sg := gotoExit_execV 1 hg1 (blanksV bL₁) 0 (chainRight [input x] 0 bR₁) (by norm_num)
    exact ⟨hnsat, (2 * m_tl + 5) + t_ev + 1, bL₁, bR₁, hbound,
      run_comp2 s_push s_ev (by simpa [anchorCfg] using sg)⟩
  · left
    have hsat : satWordDef.Evalb ![x_cur] := (satWordDef_of_arity_zero har0).mpr h2
    rw [evalZeroExitIdx_of_two h2, exits3_two] at s_ev
    have sg := gotoExit_execV 0 hg0 (blanksV bL₁) 0 (chainRight [input x] 0 bR₁) (by norm_num)
    exact ⟨hsat, (2 * m_tl + 5) + t_ev + 1, bL₁, bR₁, hbound,
      run_comp2 s_push s_ev (by simpa [anchorCfg] using sg)⟩

private theorem tryCandPrepQuery_execV [V↓[ℒₒᵣ] ⊧* Peano]
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed tryCandPrepQuery p base exits)
    {x_cur x tl m_tl m' : V}
    (hvalid : evalFormulaHFS x_cur 0 ≠ 0) (har : arityHFS x_cur = m' + 1)
    (htl : BinarySymbols tl m_tl) (had : input x_cur = 2 ∷ tl)
    (hx_pos : 1 ≤ WordNormalization.length x)
    (hcur_le : WordNormalization.length x_cur ≤ WordNormalization.length x)
    (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ 200 * ((WordNormalization.length x + 1) * (WordNormalization.length x + 1)) ∧
      runP p (anchorCfg base tl bL [input x] 0 bR) t =
      anchorCfg (exits 0) 0 bL' [input x_cur, input x]
        (input (ofTapeVec (restrictVecV false (input x_cur)))) bR' := by
  let lx := WordNormalization.length x
  let lw_cur := WordNormalization.length x_cur
  let X := lx + 1
  have h2_X : (2 : V) ≤ X := by
    dsimp only [X]
    calc (2 : V) = 1 + 1 := one_add_one_eq_two.symm
      _ ≤ lx + 1 := add_le_r hx_pos
  have h1_X : (1 : V) ≤ X := le_trans (by norm_num) h2_X
  have hcur_pos := valid_length_pos hvalid
  have hw_cur := input_binarySymbols x_cur
  have hw_cur_len : BinarySymbols (input x_cur) (len (input x_cur)) := by rwa [hw_cur.1]
  have hw_x := input_binarySymbols x
  have hmtl_le : m_tl ≤ lx := by
    have hlen_cur : WordNormalization.length x_cur = m_tl + 1 := by
      have hb := hw_cur.1; rw [had, len_adjoin, htl.1] at hb; exact hb.symm
    exact le_trans le_self_add (hlen_cur ▸ hcur_le)
  obtain ⟨hbF, _, _, _, _, _, _⟩ := restrictVecV_spec false hvalid har
  obtain ⟨hpush, r1⟩ := Installed.seq_split h (by simp [crossLeft_len_pos Nat.zero_lt_one])
  obtain ⟨hcl1, r2⟩ := Installed.seq_split r1 (by simp)
  obtain ⟨hcp, hrt⟩ := Installed.seq_split r2 (by simp)
  have s_push := pushLeftBit_execV true hpush htl bL (chainRight [input x] 0 bR)
  simp only [↓reduceIte, exits1_app, ← had] at s_push
  obtain ⟨bR₁, s_cl1⟩ := crossLeft_one_shift hcl1 hw_cur_len (bL - 1) [input x] 0 bR
  rw [exits1_app, hw_cur.1] at s_cl1
  obtain ⟨t_cp, bL₁, bR₂, ht_cp, s_cp⟩ := copyNextToLeft_execV hcp hw_cur
    (bL - 1 - 1) [input x] 0 bR₁
  rw [exits1_app] at s_cp
  have hmid2 := validMid_pair hw_cur hcur_pos hw_x hx_pos
  obtain ⟨t_rt, bL', bR', ht_rt, s_rt⟩ := restrictTransducer_execV false
    [input x_cur, input x] hrt hmid2 hvalid har bL₁ bR₂
  rw [← input_ofTapeVec hbF] at s_rt
  refine ⟨(2 * m_tl + 5) + (lw_cur + 2) + t_cp + t_rt, bL', bR', ?_,
    run_comp2 (run_comp s_push s_cl1) s_cp s_rt⟩
  have hcur_X : lw_cur ≤ X := le_add_r hcur_le
  have hcur2_X : lw_cur + 2 ≤ 2 * X := by
    calc lw_cur + 2 ≤ X + X := add_le_add hcur_X h2_X
      _ = 2 * X := by oring
  have hms2_X : midSteps [input x_cur, input x] ≤ 4 * X := by
    simp only [midSteps, hw_cur.1, hw_x.1, add_zero]
    calc (lw_cur + 2) + (lx + 2) = lw_cur + lx + 2 * 2 := by oring
      _ ≤ X + X + 2 * X :=
          add_le_add (add_le_add hcur_X le_self_add) (mlL h2_X)
      _ = 4 * X := by oring
  have hcp_X : t_cp ≤ 16 * (X * X) := by
    have h2 : 2 * lw_cur + 12 ≤ 8 * X := by
      calc 2 * lw_cur + 12 = 2 * lw_cur + 6 * 2 := by oring
        _ ≤ 2 * X + 6 * X :=
            add_le_add (mlL hcur_X) (mlL h2_X)
        _ = 8 * X := by oring
    calc t_cp ≤ (2 * X) * (8 * X) :=
          le_trans ht_cp (mul_le_V hcur2_X h2)
      _ = 16 * (X * X) := by oring
  have hrt_X : t_rt ≤ 144 * (X * X) := by
    have h2 : 8 * midSteps [input x_cur, input x] + 10 * lw_cur + 60 ≤ 72 * X := by
      calc 8 * midSteps [input x_cur, input x] + 10 * lw_cur + 60
          ≤ 8 * (4 * X) + 10 * X + 30 * 2 :=
            add_le_add (add_le_add (mlL hms2_X)
              (mlL hcur_X)) (by norm_num)
        _ ≤ 8 * (4 * X) + 10 * X + 30 * X :=
            add_le_l (mlL h2_X)
        _ = 72 * X := by oring
    calc t_rt ≤ (2 * X) * (72 * X) :=
          le_trans ht_rt (mul_le_V hcur2_X h2)
      _ = 144 * (X * X) := by oring
  have hpre_X : (2 * m_tl + 5) + (lw_cur + 2) ≤ 7 * (X * X) := by
    have h7 : (2 * m_tl + 5) + (lw_cur + 2) ≤ 7 * X := by
      calc (2 * m_tl + 5) + (lw_cur + 2)
          ≤ (2 * lx + 5) + 2 * X :=
            add_le_add (add_le_r (mlL hmtl_le)) hcur2_X
        _ ≤ (2 * X + 3 * 2) + 2 * X :=
            add_le_add (add_le_add (mlL le_self_add) (by norm_num))
              (le_refl _)
        _ ≤ (2 * X + 3 * X) + 2 * X :=
            add_le_r (add_le_l (mlL h2_X))
        _ = 7 * X := by oring
    calc (2 * m_tl + 5) + (lw_cur + 2) ≤ 7 * X := h7
      _ = 7 * (X * 1) := by oring
      _ ≤ 7 * (X * X) := mlL (mlL h1_X)
  calc (2 * m_tl + 5) + (lw_cur + 2) + t_cp + t_rt
      ≤ 7 * (X * X) + 16 * (X * X) + 144 * (X * X) :=
        add_le_add (add_le_add hpre_X hcp_X) hrt_X
    _ ≤ 200 * (X * X) := le_add_eq (b := 33 * (X * X)) (by oring)

private theorem tryCandStep_execV [V↓[ℒₒᵣ] ⊧* Peano] (bit : Bool)
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (tryCandStep bit) p base exits)
    {x_cur x m' : V}
    (hvalid : evalFormulaHFS x_cur 0 ≠ 0) (har : arityHFS x_cur = m' + 1)
    (hx_pos : 1 ≤ WordNormalization.length x)
    (hcur_le : WordNormalization.length x_cur ≤ WordNormalization.length x)
    (bL bR : V) :
    ∃ t bL' bR' : V,
      t ≤ 200 * ((WordNormalization.length x + 1) * (WordNormalization.length x + 1)) ∧
      runP p (anchorCfg base 0 bL [input x_cur, input x] 0 bR) t =
      anchorCfg (exits 2) (input (ofTapeVec (restrictVecV bit (input x_cur))))
        bL' [input x] 0 bR' := by
  let lx := WordNormalization.length x
  let lw_cur := WordNormalization.length x_cur
  let X := lx + 1
  have h2_X : (2 : V) ≤ X := by
    dsimp only [X]
    calc (2 : V) = 1 + 1 := one_add_one_eq_two.symm
      _ ≤ lx + 1 := add_le_r hx_pos
  have h1_X : (1 : V) ≤ X := le_trans (by norm_num) h2_X
  have hw_cur := input_binarySymbols x_cur
  have hw_cur_len : BinarySymbols (input x_cur) (len (input x_cur)) := by rwa [hw_cur.1]
  have hw_x := input_binarySymbols x
  have hmid1 := validMid_singleton hw_x hx_pos
  obtain ⟨hb_nx, _, hl_nx_lt, _, _, _, _⟩ := restrictVecV_spec bit hvalid har
  obtain ⟨hcr1, r1⟩ := Installed.seq_split h (by simp)
  obtain ⟨hrt, hmv⟩ := Installed.seq_split r1 (by simp)
  obtain ⟨bR₁, s_cr1⟩ := crossRight_one_shift hcr1 hw_cur_len bL [input x] 0 bR
  rw [exits1_app, hw_cur.1] at s_cr1
  obtain ⟨t_rt, bL₁, bR₂, ht_rt, s_rt⟩ := restrictTransducer_execV bit [input x] hrt hmid1
    hvalid har (bL + 1) bR₁
  rw [exits1_app] at s_rt
  obtain ⟨t_mv, bL', bR', ht_mv, s_mv⟩ := moveRightToLeft_execV [input x] Nat.zero_lt_one
    hmv.retarget hmid1 hb_nx bL₁ bR₂
  conv_rhs at s_mv => rw [← input_ofTapeVec hb_nx]
  refine ⟨(lw_cur + 2) + t_rt + t_mv, bL', bR', ?_,
    run_comp2 s_cr1 s_rt s_mv⟩
  have hcur_X : lw_cur ≤ X := le_add_r hcur_le
  have hcur2_X : lw_cur + 2 ≤ 2 * X := by
    calc lw_cur + 2 ≤ X + X := add_le_add hcur_X h2_X
      _ = 2 * X := by oring
  have hms1_X : midSteps [input x] ≤ 2 * X := by
    simp only [midSteps, hw_x.1, add_zero]
    calc lx + 2 ≤ X + X := add_le_add le_self_add h2_X
      _ = 2 * X := by oring
  have hlnx_X : len (restrictVecV bit (input x_cur)) ≤ X :=
    le_trans (le_trans le_self_add hl_nx_lt) hcur_X
  have hrt_X : t_rt ≤ 112 * (X * X) := by
    have h2 : 8 * midSteps [input x] + 10 * lw_cur + 60 ≤ 56 * X := by
      calc 8 * midSteps [input x] + 10 * lw_cur + 60
          ≤ 8 * (2 * X) + 10 * X + 30 * 2 :=
            add_le_add (add_le_add (mlL hms1_X)
              (mlL hcur_X)) (by norm_num)
        _ ≤ 8 * (2 * X) + 10 * X + 30 * X :=
            add_le_l (mlL h2_X)
        _ = 56 * X := by oring
    calc t_rt ≤ (2 * X) * (56 * X) :=
          le_trans ht_rt (mul_le_V hcur2_X h2)
      _ = 112 * (X * X) := by oring
  have hmv_X : t_mv ≤ 26 * (X * X) := by
    have h1 : len (restrictVecV bit (input x_cur)) + 2 ≤ 2 * X := by
      calc len (restrictVecV bit (input x_cur)) + 2 ≤ X + X := add_le_add hlnx_X h2_X
        _ = 2 * X := by oring
    have h2 : 2 * midSteps [input x] + 2 * len (restrictVecV bit (input x_cur)) + 14 ≤ 13 * X := by
      calc 2 * midSteps [input x] + 2 * len (restrictVecV bit (input x_cur)) + 14
          ≤ 2 * (2 * X) + 2 * X + 7 * 2 :=
            add_le_add (add_le_add (mlL hms1_X)
              (mlL hlnx_X)) (by norm_num)
        _ ≤ 2 * (2 * X) + 2 * X + 7 * X :=
            add_le_l (mlL h2_X)
        _ = 13 * X := by oring
    calc t_mv ≤ (2 * X) * (13 * X) :=
          le_trans ht_mv (mul_le_V h1 h2)
      _ = 26 * (X * X) := by oring
  have hcr_XX : lw_cur + 2 ≤ 2 * (X * X) := by
    calc lw_cur + 2 ≤ 2 * X := hcur2_X
      _ = 2 * (X * 1) := by oring
      _ ≤ 2 * (X * X) := mlL (mlL h1_X)
  calc (lw_cur + 2) + t_rt + t_mv
      ≤ 2 * (X * X) + 112 * (X * X) + 26 * (X * X) := add_le_add (add_le_add hcr_XX hrt_X) hmv_X
    _ ≤ 200 * (X * X) := le_add_eq (b := 60 * (X * X)) (by oring)

private theorem dp_sat {k : Nat} (j : Fin k) : DPred (fun v : Fin k → V => satWordDef.Evalb ![v j]) := satWord_proj_definable j

private theorem tryCandidateBlock_loop_definable (C : Prop) (bLoop e0 e1 : Nat)
    (ep x lx RoundStep : V) :
    Language.DefinablePred ℒₒᵣ fun m : V =>
      ∀ x_cur bL bR : V,
        evalFormulaHFS x_cur 0 ≠ 0 →
        arityHFS x_cur = m →
        WordNormalization.length x_cur ≤ lx →
        (satWordDef.Evalb ![x_cur] ∧
          ∃ t bL' bR' : V,
            t ≤ (m + 1) * RoundStep ∧
            ArithmeticExecution.run ep
              (anchorCfg bLoop (input x_cur) bL [input x] 0 bR) t =
            anchorCfg e0 0 bL' [input x] 0 bR') ∨
        (¬(C ∧ satWordDef.Evalb ![x_cur]) ∧
          ∃ t bL' bR' : V,
            t ≤ (m + 1) * RoundStep ∧
            ArithmeticExecution.run ep
              (anchorCfg bLoop (input x_cur) bL [input x] 0 bR) t =
            anchorCfg e1 0 bL' [input x] 0 bR') := by
  change DPred _; fast_pred

private theorem tryCandidateBlock_execV [V↓[ℒₒᵣ] ⊧* Peano] (w : Nat)
    {p : BinaryMachine.Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (tryCandidateBlock w) p base exits)
    {x : V} (hvalid : evalFormulaHFS x 0 ≠ 0) (bL bR : V) :
    ∃ (ex : Fin 2) (t bL' bR' : V),
      (ex = 0 → satWordDef.Evalb ![x]) ∧
      (satCertRaw.Evalb (M := V) ![(w : V)] → satWordDef.Evalb ![x] → ex = 0) ∧
      t ≤ (candCoeff w : V) * power (WordNormalization.length x + 1) (candExp w : V) ∧
      runP p (anchorCfg base 0 bL [input x] 0 bR) t =
      anchorCfg (exits ex) 0 bL' [input x] 0 bR' := by
  let e := w.unpair.1
  let c := w.unpair.2.unpair.1
  let k := w.unpair.2.unpair.2
  let P := (BinaryMachine.decodeProgram e).length
  let lx := WordNormalization.length x
  let X := lx + 1
  let D := (P : V) + (c : V) + 2
  let KTerm := ((k : V) + (P : V) + 1) * (D * D * D) * power X (2 * (k : V) + 2)
  let RoundStep := 16384 * KTerm
  have hw_pack : (w : V) = pack (e : V) (c : V) (k : V) := by
    have hi : PNP.CodedClockedFamily.index e c k = w := by
      simp [PNP.CodedClockedFamily.index, e, c, k]
    rw [← hi, index_natCast]
  have hx_pos := valid_length_pos hvalid
  have h2_X : (2 : V) ≤ X := by
    dsimp only [X]
    calc (2 : V) = 1 + 1 := one_add_one_eq_two.symm
      _ ≤ lx + 1 := add_le_r hx_pos
  have h1_X : (1 : V) ≤ X := le_trans (by norm_num) h2_X
  have h2_D : (2 : V) ≤ D := by dsimp only [D]; exact le_add_self
  have h1_D : (1 : V) ≤ D := le_trans (by norm_num) h2_D
  have h8_D3 : (8 : V) ≤ D * D * D := by
    calc (8 : V) = 2 * 2 * 2 := by norm_num
      _ ≤ D * D * D :=
          mul_le_mul (mul_le_V h2_D h2_D)
            h2_D z0 z0
  have h1_kP : (1 : V) ≤ (k : V) + (P : V) + 1 := le_add_self
  have hX2_pow : X * X ≤ power X (2 * (k : V) + 2) := by
    have hp2 : power X 2 = X * X := by
      rw [show (2 : V) = 0 + 1 + 1 by norm_num, power_succ, power_succ, power_zero, one_mul]
    rw [← hp2]
    exact power_exp_mono h1_X le_add_self
  have h8XX_K : 8 * (X * X) ≤ KTerm := by
    dsimp only [KTerm]
    calc 8 * (X * X) = 1 * 8 * (X * X) := by oring
      _ ≤ ((k : V) + (P : V) + 1) * (D * D * D) * power X (2 * (k : V) + 2) :=
          mul_le_mul (mul_le_V h1_kP h8_D3)
            hX2_pow z0 z0
  have hXX_scale : ∀ (a q : V), a ≤ 8 * q → a * (X * X) ≤ q * KTerm := by
    intro a q ha
    calc a * (X * X) ≤ (8 * q) * (X * X) := Arithmetic.mul_le_mul_right ha
      _ = q * (8 * (X * X)) := by oring
      _ ≤ q * KTerm := mlL h8XX_K
  obtain ⟨hcp_init, hloop⟩ := Installed.seq_split h (by simp [popLeftBit_len_pos])
  obtain ⟨t_cp0, bL_cp0, bR_cp0, ht_cp0, s_cp0⟩ :=
    copyNextToLeft_execV hcp_init (input_binarySymbols x) bL [] 0 bR
  rw [exits1_app] at s_cp0
  generalize base + copyNextToLeft.len = bLoop at hloop s_cp0
  obtain ⟨hpop, _, har_blk, hstep_all⟩ := Installed.seq3_split
    (Installed.loop2_body (by simp [popLeftBit_len_pos]) hloop)
    (by simp) (by simp) (by simp)
  obtain ⟨hprep, hsim_seq⟩ := Installed.seq_split hstep_all (by simp)
  obtain ⟨hsim, hstepT, hstepF⟩ := Installed.seq2_split hsim_seq (by simp) (by simp)
  let C : Prop := satCertRaw.Evalb (M := V) ![(w : V)]
  have hraw_iff : C ↔ ∀ y : V,
      (satWordDef.Evalb ![y] → ArithmeticEvaluator.evaluate (program (w : V)) y (clock (w : V) y) = 2) ∧
      (¬satWordDef.Evalb ![y] → ArithmeticEvaluator.evaluate (program (w : V)) y (clock (w : V) y) = 1) := by
    simp [C, satCertRaw, PNP.WordCertificates.certificate_eval, relation_eval, one_add_one_eq_two]
  have hpop_XX_of : ∀ {x_cur : V}, WordNormalization.length x_cur ≤ lx →
      2 * (WordNormalization.length x_cur - 1) + 7 ≤ 6 * (X * X) := by
    intro x_cur hcur_le
    have h6 : 2 * (WordNormalization.length x_cur - 1) + 7 ≤ 6 * X := by
      calc 2 * (WordNormalization.length x_cur - 1) + 7
          ≤ 2 * lx + 4 * 2 := add_le_add (mlL (le_trans tsub_le_self hcur_le)) (by norm_num)
        _ ≤ 2 * X + 4 * X := add_le_add (mlL le_self_add) (mlL h2_X)
        _ = 6 * X := by oring
    calc 2 * (WordNormalization.length x_cur - 1) + 7 ≤ 6 * X := h6
      _ = 6 * (X * 1) := by oring
      _ ≤ 6 * (X * X) := mlL (mlL h1_X)
  have hloop_inv : ∀ m : V, ∀ x_cur bL₀ bR₀ : V,
      evalFormulaHFS x_cur 0 ≠ 0 →
      arityHFS x_cur = m →
      WordNormalization.length x_cur ≤ lx →
      (satWordDef.Evalb ![x_cur] ∧
        ∃ t bL' bR' : V,
          t ≤ (m + 1) * RoundStep ∧
          runP p (anchorCfg bLoop (input x_cur) bL₀ [input x] 0 bR₀) t =
          anchorCfg (exits 0) 0 bL' [input x] 0 bR') ∨
      (¬(C ∧ satWordDef.Evalb ![x_cur]) ∧
        ∃ t bL' bR' : V,
          t ≤ (m + 1) * RoundStep ∧
          runP p (anchorCfg bLoop (input x_cur) bL₀ [input x] 0 bR₀) t =
          anchorCfg (exits 1) 0 bL' [input x] 0 bR') := by
    intro m
    induction m using peano_induction
    · exact tryCandidateBlock_loop_definable C bLoop (exits 0) (exits 1) _ x lx RoundStep
    case zero =>
      intro x_cur bL₀ bR₀ hv_cur har0 hcur_le
      have hpos_cur := valid_length_pos hv_cur
      obtain ⟨sym0, tl, _, had, htl, _⟩ :=
        binarySymbols_pos_adjoin (input_binarySymbols x_cur) hpos_cur
      have hfst1 : fstIdx (input x_cur) = 1 := (valid_arity_iff_fstIdx hv_cur).1.mp har0
      obtain rfl : sym0 = 1 := by simpa [had] using hfst1
      have sp := popLeftBit_cons_execV hpop (Or.inl rfl) htl bL₀ (chainRight [input x] 0 bR₀)
      rw [hif1_V, exits3_one, ← had] at sp
      have hpop_XX := hpop_XX_of hcur_le
      have h0_bound : ∀ {t_a : V}, t_a ≤ 9500 * (X * X) →
          (2 * (WordNormalization.length x_cur - 1) + 7) + t_a ≤ (0 + 1) * RoundStep := by
        intro t_a hta
        dsimp only [RoundStep]
        calc (2 * (WordNormalization.length x_cur - 1) + 7) + t_a
            ≤ 6 * (X * X) + 9500 * (X * X) := add_le_add hpop_XX hta
          _ = 9506 * (X * X) := by oring
          _ ≤ 2048 * KTerm := hXX_scale 9506 2048 (by norm_num)
          _ ≤ 2048 * KTerm + 14336 * KTerm := le_self_add
          _ = (0 + 1) * (16384 * KTerm) := by oring
      rcases tryCandArityZero_execV har_blk hv_cur har0 htl had hx_pos hcur_le
          (bL₀ - 1 + 1 + 1) bR₀ with
        ⟨hsat, t_a, bL', bR', hta, s_a⟩ | ⟨hnsat, t_a, bL', bR', hta, s_a⟩
      · rw [exits3_zero] at s_a
        exact Or.inl ⟨hsat, _, bL', bR', h0_bound hta, run_comp sp s_a⟩
      · rw [exits3_one] at s_a
        exact Or.inr ⟨fun hc => hnsat hc.2, _, bL', bR', h0_bound hta, run_comp sp s_a⟩
    case succ m' ih =>
      intro x_cur bL₀ bR₀ hv_cur har hcur_le
      have hpos_cur := valid_length_pos hv_cur
      obtain ⟨sym0, tl, _, had, htl, _⟩ :=
        binarySymbols_pos_adjoin (input_binarySymbols x_cur) hpos_cur
      have hfst2 : fstIdx (input x_cur) = 2 :=
        (valid_arity_iff_fstIdx hv_cur).2.mp (by rw [har]; exact le_add_self)
      obtain rfl : sym0 = 2 := by simpa [had] using hfst2
      have sp := popLeftBit_cons_execV hpop (Or.inr rfl) htl bL₀ (chainRight [input x] 0 bR₀)
      rw [hif2_V, exits3_two, ← had] at sp
      obtain ⟨t_prep, bL₁, bR₁, ht_prep, s_prep⟩ :=
        tryCandPrepQuery_execV hprep hv_cur har htl had hx_pos hcur_le (bL₀ - 1 + 1 + 1) bR₀
      rw [exits1_app] at s_prep
      let x_F := ofTapeVec (restrictVecV false (input x_cur))
      let x_T := ofTapeVec (restrictVecV true (input x_cur))
      obtain ⟨hbF, h1_F, hlt_F, hlen_F, hv_F, har_F, _⟩ := restrictVecV_spec false hv_cur har
      obtain ⟨hbT, h1_T, hlt_T, hlen_T, hv_T, har_T, _⟩ := restrictVecV_spec true hv_cur har
      have hpos_F : 1 ≤ WordNormalization.length x_F := hlen_F.symm ▸ h1_F
      have hle_F : WordNormalization.length x_F ≤ lx :=
        le_trans (hlen_F ▸ le_trans le_self_add hlt_F) hcur_le
      have hle_T : WordNormalization.length x_T ≤ lx :=
        le_trans (hlen_T ▸ le_trans le_self_add hlt_T) hcur_le
      obtain ⟨t_sim, bL₂, bR₂, ht_sim, s_sim⟩ :=
        simBounded_execV e c k hsim (input_binarySymbols x_cur) hpos_cur
          (input_binarySymbols x) hx_pos x_F hpos_F bL₁ bR₁
      let lq := WordNormalization.length x_F
      let H_F := (c : V) * power (lq + 1) (k : V)
      have hsim_K : t_sim ≤ 9216 * KTerm := by
        let R_F := H_F + WordNormalization.length x_cur + lx + lq + (P : V) + (c : V) + 8
        have hpow_mono : power (lq + 1) (k : V) ≤ power X (k : V) :=
          power_base_mono (add_le_r hle_F) (k : V)
        have h1_pow : (1 : V) ≤ power X (k : V) := one_le_power h1_X (k : V)
        have hX_pow1 : X ≤ power X ((k : V) + 1) := by
          rw [power_succ]
          calc X = 1 * X := (one_mul X).symm
            _ ≤ power X (k : V) * X := Arithmetic.mul_le_mul_right h1_pow
        have hHF_le : H_F ≤ D * power X ((k : V) + 1) := by
          have hc_D : (c : V) ≤ D := by
            dsimp only [D]
            calc (c : V) ≤ (P : V) + (c : V) := le_add_self
              _ ≤ (P : V) + (c : V) + 2 := le_self_add
          calc H_F ≤ D * power X (k : V) :=
                mul_le_V hc_D hpow_mono
            _ = D * (power X (k : V) * 1) := by oring
            _ ≤ D * (power X (k : V) * X) :=
                mlL (mlL h1_X)
            _ = D * power X ((k : V) + 1) := by rw [← power_succ]
        have hrest_le : WordNormalization.length x_cur + lx + lq + (P : V) + (c : V) + 8 ≤
            5 * D * power X ((k : V) + 1) := by
          have h3X : WordNormalization.length x_cur + lx + lq ≤ 3 * X := by
            calc WordNormalization.length x_cur + lx + lq
                ≤ X + X + X := add_le_add (add_le_add
                  (le_add_r hcur_le) le_self_add) (le_add_r hle_F)
              _ = 3 * X := by oring
          have h4D : (P : V) + (c : V) + 8 ≤ 4 * D := by
            dsimp only [D]
            calc (P : V) + (c : V) + 8
                ≤ ((P : V) + (c : V) + 8) + (3 * (P : V) + 3 * (c : V)) := le_self_add
              _ = 4 * ((P : V) + (c : V) + 2) := by oring
          have h3DX : 3 * X ≤ 3 * D * X := by
            calc 3 * X = (3 * 1) * X := by oring
              _ ≤ (3 * D) * X := Arithmetic.mul_le_mul_right (mlL h1_D)
          have h2DX : 4 * D ≤ 2 * D * X := by
            calc 4 * D = (2 * D) * 2 := by oring
              _ ≤ (2 * D) * X := mlL h2_X
          calc WordNormalization.length x_cur + lx + lq + (P : V) + (c : V) + 8
              = (WordNormalization.length x_cur + lx + lq) + ((P : V) + (c : V) + 8) := by oring
            _ ≤ 3 * D * X + 2 * D * X := add_le_add (le_trans h3X h3DX) (le_trans h4D h2DX)
            _ = (5 * D) * X := by oring
            _ ≤ (5 * D) * power X ((k : V) + 1) := mlL hX_pow1
            _ = 5 * D * power X ((k : V) + 1) := by oring
        have hRF : R_F ≤ 6 * D * power X ((k : V) + 1) := by
          dsimp only [R_F]
          calc H_F + WordNormalization.length x_cur + lx + lq + (P : V) + (c : V) + 8
              = H_F + (WordNormalization.length x_cur + lx + lq + (P : V) + (c : V) + 8) := by oring
            _ ≤ D * power X ((k : V) + 1) + 5 * D * power X ((k : V) + 1) :=
                add_le_add hHF_le hrest_le
            _ = 6 * D * power X ((k : V) + 1) := by oring
        have hp_sq : power X ((k : V) + 1) * power X ((k : V) + 1) = power X (2 * (k : V) + 2) := by
          rw [← power_add, show ((k : V) + 1) + ((k : V) + 1) = 2 * (k : V) + 2 by oring]
        have hD2_D3 : D * D ≤ D * D * D := by
          calc D * D = (D * D) * 1 := (mul_one _).symm
            _ ≤ (D * D) * D := mlL h1_D
        calc t_sim
            ≤ 256 * ((k : V) + (P : V) + 1) *
                ((6 * D * power X ((k : V) + 1)) * (6 * D * power X ((k : V) + 1))) :=
              le_trans ht_sim (mlL (mul_sq_mono hRF))
          _ = 9216 * ((k : V) + (P : V) + 1) * (D * D) *
                (power X ((k : V) + 1) * power X ((k : V) + 1)) := by oring
          _ = 9216 * ((k : V) + (P : V) + 1) * (D * D) * power X (2 * (k : V) + 2) := by
              rw [hp_sq]
          _ ≤ 9216 * ((k : V) + (P : V) + 1) * (D * D * D) * power X (2 * (k : V) + 2) :=
              Arithmetic.mul_le_mul_right (mlL hD2_D3)
          _ = 9216 * KTerm := by dsimp only [KTerm]; oring
      have hpop_XX := hpop_XX_of hcur_le
      have hround_le : ∀ {t_st : V}, t_st ≤ 200 * (X * X) →
          (2 * (WordNormalization.length x_cur - 1) + 7) + t_prep + t_sim + t_st ≤ RoundStep := by
        intro t_st htst
        dsimp only [RoundStep]
        have h406 : (2 * (WordNormalization.length x_cur - 1) + 7) + t_prep + t_st ≤ 52 * KTerm := by
          calc (2 * (WordNormalization.length x_cur - 1) + 7) + t_prep + t_st
              ≤ 6 * (X * X) + 200 * (X * X) + 200 * (X * X) :=
                add_le_add (add_le_add hpop_XX ht_prep) htst
            _ = 406 * (X * X) := by oring
            _ ≤ 52 * KTerm := hXX_scale 406 52 (by norm_num)
        calc (2 * (WordNormalization.length x_cur - 1) + 7) + t_prep + t_sim + t_st
            = ((2 * (WordNormalization.length x_cur - 1) + 7) + t_prep + t_st) + t_sim := by oring
          _ ≤ 52 * KTerm + 9216 * KTerm := add_le_add h406 hsim_K
          _ ≤ 16384 * KTerm := le_add_eq (b := 7116 * KTerm) (by oring)
      have hiff_cur := satWordDef_restrict_iff hv_cur har
      by_cases hev_F : ArithmeticEvaluator.evaluate (e : V) x_F H_F = 2
      · -- Candidate accepts `x_F`: `simBounded` takes Exit `1` -> `tryCandStep false` (`x_F`)!
        rw [simExitFin_eq_one hev_F, exits2_one] at s_sim
        obtain ⟨t_st, bL₃, bR₃, ht_st, s_st⟩ :=
          tryCandStep_execV false hstepF hv_cur har hx_pos hcur_le bL₂ bR₂
        rw [exits3_two] at s_st
        have s_one := run_comp2 (run_comp sp s_prep) s_sim s_st
        have ht_one := hround_le ht_st
        rcases ih x_F bL₃ bR₃ hv_F har_F hle_F with
          ⟨hsat_F, t_rem, bL', bR', ht_rem, s_rem⟩ |
          ⟨hfail_F, t_rem, bL', bR', ht_rem, s_rem⟩
        · refine Or.inl ⟨hiff_cur.mpr (Or.inl hsat_F), _, bL', bR', ?_, run_comp s_one s_rem⟩
          exact le_trans (add_le_add ht_one ht_rem) (le_of_eq (scc_add_mul1 _ _))
        · refine Or.inr ⟨?_, _, bL', bR', ?_, run_comp s_one s_rem⟩
          · rintro ⟨hC, _⟩
            apply hfail_F
            refine ⟨hC, ?_⟩
            by_contra hnsat_F
            have h1_eval := ((hraw_iff.mp hC) x_F).2 hnsat_F
            rw [hw_pack, program_pack, clock_pack] at h1_eval
            have h21 : (2 : V) = 1 := hev_F.symm.trans h1_eval
            norm_num at h21
          · exact le_trans (add_le_add ht_one ht_rem) (le_of_eq (scc_add_mul1 _ _))
      · -- Candidate does not accept `x_F`: `simBounded` takes Exit `0` -> `tryCandStep true` (`x_T`)!
        rw [simExitFin_eq_zero hev_F, exits2_zero] at s_sim
        obtain ⟨t_st, bL₃, bR₃, ht_st, s_st⟩ :=
          tryCandStep_execV true hstepT hv_cur har hx_pos hcur_le bL₂ bR₂
        rw [exits3_two] at s_st
        have s_one := run_comp2 (run_comp sp s_prep) s_sim s_st
        have ht_one := hround_le ht_st
        rcases ih x_T bL₃ bR₃ hv_T har_T hle_T with
          ⟨hsat_T, t_rem, bL', bR', ht_rem, s_rem⟩ |
          ⟨hfail_T, t_rem, bL', bR', ht_rem, s_rem⟩
        · refine Or.inl ⟨hiff_cur.mpr (Or.inr hsat_T), _, bL', bR', ?_, run_comp s_one s_rem⟩
          exact le_trans (add_le_add ht_one ht_rem) (le_of_eq (scc_add_mul1 _ _))
        · refine Or.inr ⟨?_, _, bL', bR', ?_, run_comp s_one s_rem⟩
          · rintro ⟨hC, hsat_cur⟩
            apply hfail_T
            refine ⟨hC, ?_⟩
            rcases hiff_cur.mp hsat_cur with hsat_F | hsat_T
            · exfalso
              have h2_eval := ((hraw_iff.mp hC) x_F).1 hsat_F
              rw [hw_pack, program_pack, clock_pack] at h2_eval
              exact hev_F h2_eval
            · exact hsat_T
          · exact le_trans (add_le_add ht_one ht_rem) (le_of_eq (scc_add_mul1 _ _))
  have hcp0_R : t_cp0 ≤ RoundStep := by
    dsimp only [RoundStep]
    have h16 : t_cp0 ≤ 16 * (X * X) := by
      have h1 : lx + 2 ≤ 2 * X := by
        calc lx + 2 ≤ X + X := add_le_add le_self_add h2_X
          _ = 2 * X := by oring
      have h2 : 2 * lx + 12 ≤ 8 * X := by
        calc 2 * lx + 12 = 2 * lx + 6 * 2 := by oring
          _ ≤ 2 * X + 6 * X :=
              add_le_add (mlL le_self_add) (mlL h2_X)
          _ = 8 * X := by oring
      calc t_cp0 ≤ (2 * X) * (8 * X) :=
            le_trans ht_cp0 (mul_le_V h1 h2)
        _ = 16 * (X * X) := by oring
    calc t_cp0 ≤ 2 * KTerm := le_trans h16 (hXX_scale 16 2 (by norm_num))
      _ ≤ 2 * KTerm + 16382 * KTerm := le_self_add
      _ = 16384 * KTerm := by oring
  have htotal_bound : ∀ {t_lp : V}, t_lp ≤ (arityHFS x + 1) * RoundStep →
      t_cp0 + t_lp ≤ (candCoeff w : V) * power X (candExp w : V) := by
    intro t_lp htlp
    have har_X : arityHFS x + 1 ≤ X := add_le_r (arityHFS_le_length x)
    have hcand_exp : (candExp w : V) = (2 * (k : V) + 2) + 1 := by
      dsimp only [candExp, k]; push_cast; oring
    have hcand_coeff : (candCoeff w : V) =
        65536 * ((k : V) + (P : V) + 1) * (D * D * D) := by
      dsimp only [candCoeff, e, c, k, P, D]; push_cast; oring
    rw [hcand_exp, power_succ, hcand_coeff]
    calc t_cp0 + t_lp
        ≤ RoundStep + X * RoundStep :=
          add_le_add hcp0_R (le_trans htlp
            (mul_le_mul har_X (le_refl _) z0 z0))
      _ ≤ X * RoundStep + X * RoundStep :=
          add_le_r (by
            calc RoundStep = 1 * RoundStep := (one_mul _).symm
              _ ≤ X * RoundStep := Arithmetic.mul_le_mul_right h1_X)
      _ = 32768 * ((k : V) + (P : V) + 1) * (D * D * D) *
            (power X (2 * (k : V) + 2) * X) := by dsimp only [RoundStep, KTerm]; oring
      _ ≤ 2 * (32768 * ((k : V) + (P : V) + 1) * (D * D * D) *
            (power X (2 * (k : V) + 2) * X)) := le_two_mul _
      _ = 65536 * ((k : V) + (P : V) + 1) * (D * D * D) *
            (power X (2 * (k : V) + 2) * X) := by oring
  rcases hloop_inv (arityHFS x) x bL_cp0 bR_cp0 hvalid rfl (le_refl lx) with
    ⟨hsat, t_lp, bL', bR', htlp, s_lp⟩ | ⟨hfail, t_lp, bL', bR', htlp, s_lp⟩
  · exact ⟨0, t_cp0 + t_lp, bL', bR', fun _ => hsat, fun _ _ => rfl,
      htotal_bound htlp, run_comp s_cp0 s_lp⟩
  · exact ⟨1, t_cp0 + t_lp, bL', bR', fun h10 => absurd (congrArg Fin.val h10) Nat.one_ne_zero,
      fun hC hsat => absurd ⟨hC, hsat⟩ hfail,
      htotal_bound htlp, run_comp s_cp0 s_lp⟩

private theorem three_le_combineExp : ∀ ws : List Nat, 3 ≤ combineExp ws
  | [] => Nat.le_refl 3
  | _ :: ws => Nat.le_trans (three_le_combineExp ws) (Nat.le_max_right _ _)

private theorem candExp_le_combineExp_head (w : Nat) (ws : List Nat) :
    candExp w ≤ combineExp (w :: ws) :=
  Nat.le_max_left _ _

private theorem combineExp_tail_le (w : Nat) (ws : List Nat) :
    combineExp ws ≤ combineExp (w :: ws) :=
  Nat.le_max_right _ _

private theorem tryCandidatesList_execV [V↓[ℒₒᵣ] ⊧* Peano] :
    ∀ (ws : List Nat) {p : BinaryMachine.Program} {base : Nat},
      Installed (tryCandidatesList ws) p base Fin.elim0 →
      ∀ {x : V}, evalFormulaHFS x 0 ≠ 0 → ∀ (bL bR : V),
        (¬satWordDef.Evalb ![x] →
          ∃ (bHalt : Nat) (t bL' bR' : V),
            Installed (Block.haltBool false) p bHalt Fin.elim0 ∧
            t ≤ (((ws.map candCoeff).sum : Nat) : V) *
              power (WordNormalization.length x + 1) (combineExp ws : V) ∧
            runP p (anchorCfg base 0 bL [input x] 0 bR) t =
            anchorCfg bHalt 0 bL' [input x] 0 bR') ∧
        (satWordDef.Evalb ![x] →
          (∃ w ∈ ws, satCertRaw.Evalb (M := V) ![(w : V)]) →
          ∃ (bHalt : Nat) (t bL' bR' : V),
            Installed (Block.haltBool true) p bHalt Fin.elim0 ∧
            t ≤ (((ws.map candCoeff).sum : Nat) : V) *
              power (WordNormalization.length x + 1) (combineExp ws : V) ∧
            runP p (anchorCfg base 0 bL [input x] 0 bR) t =
            anchorCfg bHalt 0 bL' [input x] 0 bR')
  | [], _, base, h, _, _, bL, bR =>
      ⟨fun _ => ⟨base, 0, bL, bR, h, by simp, ArithmeticExecution.run_zero _ _⟩,
       fun _ ⟨_, hmem, _⟩ => by nomatch hmem⟩
  | w₀ :: ws', p, base, h, x, hvalid, bL, bR => by
      dsimp only [tryCandidatesList] at h
      obtain ⟨hcand, hhaltT, hrest⟩ := Installed.seq2_split h (by simp) (tryCandidatesList_len_pos ws')
      obtain ⟨ex, t₀, bL₁, bR₁, hex0_sat, hcomp, ht₀, s₀⟩ :=
        tryCandidateBlock_execV w₀ hcand hvalid bL bR
      let X := WordNormalization.length x + 1
      have h1_X : (1 : V) ≤ X := le_add_self
      have hexp_hd : (candExp w₀ : V) ≤ (combineExp (w₀ :: ws') : V) := by
        exact_mod_cast candExp_le_combineExp_head w₀ ws'
      have hexp_tl : (combineExp ws' : V) ≤ (combineExp (w₀ :: ws') : V) := by
        exact_mod_cast combineExp_tail_le w₀ ws'
      have ht₀_up : t₀ ≤ (candCoeff w₀ : V) * power X (combineExp (w₀ :: ws') : V) :=
        le_trans ht₀ (mlL (power_exp_mono h1_X hexp_hd))
      constructor
      · intro hnsat
        rcases ex with ⟨_ | _ | _, hi⟩
        · exact absurd (hex0_sat rfl) hnsat
        · change _ = anchorCfg (exits2 _ _ 1) 0 bL₁ [input x] 0 bR₁ at s₀
          rw [exits2_one] at s₀
          obtain ⟨bHalt, t₁, bL', bR', hhb, ht₁, s₁⟩ :=
            (tryCandidatesList_execV ws' hrest hvalid bL₁ bR₁).1 hnsat
          have ht₁_up : t₁ ≤ (((ws'.map candCoeff).sum : Nat) : V) *
              power X (combineExp (w₀ :: ws') : V) :=
            le_trans ht₁ (mlL (power_exp_mono h1_X hexp_tl))
          refine ⟨bHalt, t₀ + t₁, bL', bR', hhb, ?_, run_comp s₀ s₁⟩
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          rw [add_mul]
          exact add_le_add ht₀_up ht₁_up
        · omega
      · intro hsat ⟨w, hw_mem, hw_cert⟩
        rcases ex with ⟨_ | _ | _, hi⟩
        · change _ = anchorCfg (exits2 _ _ 0) 0 bL₁ [input x] 0 bR₁ at s₀
          rw [exits2_zero] at s₀
          refine ⟨base + (tryCandidateBlock w₀).len, t₀, bL₁, bR₁, hhaltT, ?_, s₀⟩
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          rw [add_mul]
          exact le_add_r ht₀_up
        · rcases List.mem_cons.mp hw_mem with rfl | hw_tail
          · exact absurd (congrArg Fin.val (hcomp hw_cert hsat)) Nat.one_ne_zero
          · change _ = anchorCfg (exits2 _ _ 1) 0 bL₁ [input x] 0 bR₁ at s₀
            rw [exits2_one] at s₀
            obtain ⟨bHalt, t₁, bL', bR', hhb, ht₁, s₁⟩ :=
              (tryCandidatesList_execV ws' hrest hvalid bL₁ bR₁).2 hsat ⟨w, hw_tail, hw_cert⟩
            have ht₁_up : t₁ ≤ (((ws'.map candCoeff).sum : Nat) : V) *
                power X (combineExp (w₀ :: ws') : V) :=
              le_trans ht₁ (mlL (power_exp_mono h1_X hexp_tl))
            refine ⟨bHalt, t₀ + t₁, bL', bR', hhb, ?_, run_comp s₀ s₁⟩
            simp only [List.map_cons, List.sum_cons, Nat.cast_add]
            rw [add_mul]
            exact add_le_add ht₀_up ht₁_up
        · omega

/-- Master `Peano`-model execution theorem for `combineBlock ws`: rejects every unsatisfiable input and matches any valid member `w ∈ ws` within `clock (combineCandidates ws) x`. -/
theorem combineBlock_execV [V↓[ℒₒᵣ] ⊧* Peano] (ws : List Nat) (x : V) :
    let wComb : V := ((combineCandidates ws : Nat) : V)
    (¬satWordDef.Evalb ![x] →
      ArithmeticEvaluator.evaluate (program wComb) x (clock wComb x) = 1) ∧
    (satWordDef.Evalb ![x] →
      (∃ w ∈ ws, satCertRaw.Evalb (M := V) ![(w : V)]) →
      ArithmeticEvaluator.evaluate (program wComb) x (clock wComb x) = 2) := by
  let p := combineProgram ws
  let ep : V := ((Encodable.encode p : Nat) : V)
  let lx := WordNormalization.length x
  let X := lx + 1
  let E := (combineExp ws : V)
  let T := (combineCoeff ws : V) * power X E
  have hwComb : ((combineCandidates ws : Nat) : V) =
      pack ep (combineCoeff ws : V) E := by
    rw [combineCandidates, index_natCast, combineCode, encodeProgramNat_eq]
  have hprog : program ((combineCandidates ws : Nat) : V) = ep := by
    rw [hwComb, program_pack]
  have hclk : clock ((combineCandidates ws : Nat) : V) x = T := by
    rw [hwComb, clock_pack]
  dsimp only
  rw [hprog, hclk]
  have h1_X : (1 : V) ≤ X := le_add_self
  have h3_E : (3 : V) ≤ E := by
    dsimp only [E]
    have h3 : ((3 : Nat) : V) ≤ (combineExp ws : V) := Nat.cast_le.mpr (three_le_combineExp ws)
    simpa using h3
  have h1_powE : (1 : V) ≤ power X E := one_le_power h1_X E
  have hpow3_E : power X 3 ≤ power X E := power_exp_mono h1_X h3_E
  have hcoeff_split : (combineCoeff ws : V) =
      65536 + (((ws.map candCoeff).sum : Nat) : V) := by
    simp [combineCoeff]
  have h : Installed (combineBlock ws) p 0 Fin.elim0 := Installed.toProgram (combineBlock ws)
  dsimp only [combineBlock] at h
  obtain ⟨hbr0, hhalt0, hmain⟩ := Installed.seq2_split h (by simp) (by simp)
  obtain ⟨hchk, hhalt1, htry⟩ := Installed.seq2_split hmain (by simp) (tryCandidatesList_len_pos ws)
  obtain ⟨hcp, hev_seq⟩ := Installed.seq_split hchk (by simp)
  obtain ⟨hev, hg0, hg1a, hg1b⟩ := Installed.seq3_split hev_seq (by simp) (by simp) (by simp)
  rcases zero_or_succ lx with hlx0 | ⟨m_x, hlx_succ⟩
  · -- Empty input (`WordNormalization.length x = 0`):
    have hnsat : ¬satWordDef.Evalb ![x] := by
      apply not_satWordDef_of_evalZero_zero
      by_contra hne
      have hpos := valid_length_pos hne
      change 1 ≤ lx at hpos
      rw [hlx0] at hpos; norm_num at hpos
    refine ⟨fun _ => ?_, fun hsat _ => absurd hsat hnsat⟩
    have hin0 : input x = 0 := by
      have hb := input_binarySymbols x
      change BinarySymbols (input x) lx at hb
      rw [hlx0] at hb
      exact (binarySymbols_zero (input x)).mp hb
    have hinit0 : ArithmeticEvaluator.init x = state 0 0 0 0 := by
      simp [ArithmeticEvaluator.init, hin0, fstIdx, sndIdx, pi₁_zero, pi₂_zero]
    have s0 : ArithmeticExecution.run ep (ArithmeticEvaluator.init x) 1 =
        state ((0 + (Block.branch3 ((0 : Fin 2), 3) (1, 1) (1, 1)).len : Nat) : V) 0 0 0 := by
      rw [hinit0]
      apply run_one_of_next
      simpa [ep, exits2_zero, ArithmeticExecution.action] using
        branch3_stepV_0 hbr0 (0 : V) (0 : V)
    have h2_T : (1 : V) + 1 ≤ T := by
      dsimp only [T]
      rw [hcoeff_split]
      calc (1 : V) + 1 = 2 * 1 := by oring
        _ ≤ 65536 * power X E :=
            mul_le_mul (by norm_num) h1_powE z0 z0
        _ ≤ (65536 + (((ws.map candCoeff).sum : Nat) : V)) * power X E := by
            rw [add_mul]; exact le_self_add
    simpa using haltBool_evalV false hhalt0 (by norm_num : (0 : V) < 3) h2_T s0
  · -- Nonempty input (`1 ≤ WordNormalization.length x`):
    have hx_pos : 1 ≤ lx := by rw [hlx_succ]; exact le_add_self
    have h2_X : (2 : V) ≤ X := by
      dsimp only [X]
      calc (2 : V) = 1 + 1 := one_add_one_eq_two.symm
        _ ≤ lx + 1 := add_le_r hx_pos
    obtain ⟨sym0, tl, hsym0, had, _, _⟩ :=
      binarySymbols_pos_adjoin (input_binarySymbols x) hx_pos
    have hinit_ad : ArithmeticEvaluator.init x = state 0 0 sym0 tl := by
      simp [ArithmeticEvaluator.init, had]
    set bMain := 0 + (Block.branch3 ((0 : Fin 2), 3) (1, 1) (1, 1)).len +
      (Block.haltBool false).len
    have s_br : ArithmeticExecution.run ep (ArithmeticEvaluator.init x) 1 =
        anchorCfg bMain 0 0 [input x] 0 0 := by
      have hanc : anchorCfg bMain 0 0 [input x] 0 0 = state (bMain : V) 0 0 (input x) := by
        simp [anchorCfg, chainRight, rightEnd, blanksV]
      rw [hinit_ad, hanc, had]
      apply run_one_of_next
      rcases hsym0 with rfl | rfl
      · simpa [ep, bMain, exits2_one, fstIdx, sndIdx, pi₁_zero, pi₂_zero,
          ArithmeticExecution.action] using branch3_stepV_1 hbr0 0 tl
      · simpa [ep, bMain, exits2_one, fstIdx, sndIdx, pi₁_zero, pi₂_zero,
          ArithmeticExecution.action] using branch3_stepV_2 hbr0 0 tl
    obtain ⟨t_cp, bL₁, bR₁, ht_cp, s_cp⟩ :=
      copyNextToLeft_execV hcp (input_binarySymbols x) 0 [] 0 0
    rw [exits1_app] at s_cp
    obtain ⟨t_ev, bL₂, bR₂, ht_ev, s_ev⟩ :=
      evalZeroAssign_execV hev x (input_binarySymbols x) hx_pos bL₁ bR₁
    have hpre_bound : (1 + t_cp + t_ev + 1) + 1 ≤ 65536 * power X E :=
      scc_combine_pre_bound ht_cp ht_ev le_self_add h1_X h2_X hpow3_E
    have htry_case : evalFormulaHFS x 0 ≠ 0 →
        ArithmeticExecution.run ep (ArithmeticEvaluator.init x) (1 + t_cp + t_ev + 1) =
          anchorCfg (bMain + (copyNextToLeft.seq (seq3 evalZeroAssign (gotoExit (k := 2) 0)
            (gotoExit (k := 2) 1) (gotoExit (k := 2) 1))).len +
            (Block.haltBool false).len) 0 bL₂ [input x] 0 bR₂ →
        (¬satWordDef.Evalb ![x] → ArithmeticEvaluator.evaluate ep x T = 1) ∧
        (satWordDef.Evalb ![x] → (∃ w ∈ ws, satCertRaw.Evalb (M := V) ![(w : V)]) →
          ArithmeticEvaluator.evaluate ep x T = 2) := by
      intro hvalid s_pre
      have htry_both := tryCandidatesList_execV ws htry hvalid bL₂ bR₂
      have hfin_bound : ∀ t_try : V,
          t_try ≤ (((ws.map candCoeff).sum : Nat) : V) * power X E →
          (1 + t_cp + t_ev + 1 + t_try) + 1 ≤ T := by
        intro t_try ht_try
        dsimp only [T]; rw [hcoeff_split, add_mul]
        calc (1 + t_cp + t_ev + 1 + t_try) + 1 = ((1 + t_cp + t_ev + 1) + 1) + t_try := by oring
          _ ≤ 65536 * power X E + (((ws.map candCoeff).sum : Nat) : V) * power X E :=
              add_le_add hpre_bound ht_try
      exact
        ⟨fun hnsat => let ⟨_, t_try, _, _, hhb, ht_try, s_try⟩ := htry_both.1 hnsat
          by simpa using haltBool_evalV false hhb (by norm_num : (0 : V) < 3) (hfin_bound t_try ht_try) (run_comp s_pre s_try),
         fun hsat hex_w => let ⟨_, t_try, _, _, hhb, ht_try, s_try⟩ := htry_both.2 hsat hex_w
          by simpa using haltBool_evalV true hhb (by norm_num : (0 : V) < 3) (hfin_bound t_try ht_try) (run_comp s_pre s_try)⟩
    rcases evalFormulaHFS_range x 0 with h0 | h1 | h2
    · have hnsat := not_satWordDef_of_evalZero_zero h0
      refine ⟨fun _ => ?_, fun hsat _ => absurd hsat hnsat⟩
      rw [evalZeroExitIdx_of_zero h0, exits3_zero] at s_ev
      have sg := gotoExit_execV 0 hg0 (blanksV bL₂) 0 (chainRight [input x] 0 bR₂) (by norm_num)
      rw [exits2_zero, ← revApp_nil (blanksV bL₂)] at sg
      have s_all := run_comp2 (run_comp s_br s_cp) s_ev sg
      have hbound_T : (1 + t_cp + t_ev + 1) + 1 ≤ T := by
        dsimp only [T]; rw [hcoeff_split, add_mul]; exact le_add_r hpre_bound
      simpa using haltBool_evalV false hhalt1 (by norm_num : (0 : V) < 3) hbound_T s_all
    · rw [evalZeroExitIdx_of_one h1, exits3_one] at s_ev
      have sg := gotoExit_execV 1 hg1a (blanksV bL₂) 0 (chainRight [input x] 0 bR₂) (by norm_num)
      rw [exits2_one, ← revApp_nil (blanksV bL₂)] at sg
      exact htry_case (by rw [h1]; norm_num) (run_comp2 (run_comp s_br s_cp) s_ev sg)
    · rw [evalZeroExitIdx_of_two h2, exits3_two] at s_ev
      have sg := gotoExit_execV 1 hg1b (blanksV bL₂) 0 (chainRight [input x] 0 bR₂) (by norm_num)
      rw [exits2_one, ← revApp_nil (blanksV bL₂)] at sg
      exact htry_case (by rw [h2]; norm_num) (run_comp2 (run_comp s_br s_cp) s_ev sg)

/-- Model-level branch implication in any `Peano` model `V`: `satCert w → satCert (combineCandidates ws)` for `w ∈ ws`. -/
theorem combineCandidates_model_branch [V↓[ℒₒᵣ] ⊧* Peano] {ws : List Nat} {w : Nat}
    (hw : w ∈ ws) (hcert : satCert.Evalb (M := V) ![(w : V)]) :
    satCert.Evalb (M := V) ![((combineCandidates ws : Nat) : V)] := by
  have heq := Theory.Proof.sound pa_satCert_equiv (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at heq
  have hraw_w : satCertRaw.Evalb (M := V) ![(w : V)] := (heq (w : V)).mpr hcert
  rw [← heq ((combineCandidates ws : Nat) : V)]
  have hraw_eval : satCertRaw.Evalb (M := V) ![((combineCandidates ws : Nat) : V)] ↔
      ∀ x : V,
        (satWordDef.Evalb ![x] →
          ArithmeticEvaluator.evaluate (program ((combineCandidates ws : Nat) : V)) x
            (clock ((combineCandidates ws : Nat) : V) x) = 2) ∧
        (¬satWordDef.Evalb ![x] →
          ArithmeticEvaluator.evaluate (program ((combineCandidates ws : Nat) : V)) x
            (clock ((combineCandidates ws : Nat) : V) x) = 1) := by
    simp [satCertRaw, PNP.WordCertificates.certificate_eval, relation_eval, one_add_one_eq_two]
  rw [hraw_eval]
  intro x
  have hcomb := combineBlock_execV (V := V) ws x
  exact ⟨fun hsat => hcomb.2 hsat ⟨w, hw, hraw_w⟩, hcomb.1⟩end BlockExecV
end PeanoExecution

/-! ## Section 4: `Peano` Branch Certificates, `FiniteCover` & `SATQuestions` Bridges, and `Nat` Corollaries

Scope Note:
- `combineCandidates : List Nat → Nat` (`Primrec`, proved in `combineCandidates_primrec`) maps any
  finite list `ws : List Nat` of packed candidate codes `w = ⟪e, ⟪c, k⟫⟫` to a single explicit
  program-and-clock code `CodedClockedFamily.index (combineCode ws) (combineCoeff ws) (combineExp ws)`.
- For every `ws : List Nat` and `w ∈ ws`, `Peano` proves the object-level branch implication
  `satCert/[↑w] 🡒 satCert/[↑(combineCandidates ws)]` (`pa_combineCandidates_branch`).
- Composing with `FiniteCover.pa_finite_candidate_conclusion` (and object-level finite disjunction
  elimination) yields a named `Peano`-verified SAT certificate `Peano ⊢ satCert/[↑(combineCandidates...)]`
  and `StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading satCert` from any single `Peano`-proved finite
  disjunction, `satCandidateCover`, or `satCandidateRectangle`.
- Obtaining a `Peano`-proved finite cover/rectangle from bare `Peano ⊢ satExists` is **not** claimed
  here; that extraction step remains the separate open `OrdinaryQ1` research question
  (`ordinaryQ1_of_pa_cover_extraction`, `ordinaryQ1_of_pa_rectangle_extraction`,
  `ordinaryQ1_of_finite_cover_extraction`). -/

section TopLevelCertificates
set_option maxHeartbeats 200000

/-! ### 4.1 Object-Level `Peano` Soundness and Uniform Branch Implications -/

open Entailment (mdp implyK implyS efq CA_of_C_of_C C_of_E_mp C_of_E_mpr)

private theorem pa_imp_trans {A B C : ArithmeticSentence}
    (h1 : Peano ⊢ (A 🡒 B)) (h2 : Peano ⊢ (B 🡒 C)) : Peano ⊢ (A 🡒 C) :=
  mdp (mdp implyS (mdp implyK h2)) h1

/-- Completeness transfer helper lifting semantic rejection of unsatisfiable inputs across all
`Peano` models `V` into syntactic provability `Peano ⊢ ∀ x, ¬satWordDef x → relation ↑wComb x 0`. -/
private theorem pa_soundness_of_model {wComb : Nat}
    (hm : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [V↓[ℒₒᵣ] ⊧* Peano] (x : V),
      ¬satWordDef.Evalb ![x] →
        ArithmeticEvaluator.evaluate (program ((wComb : Nat) : V)) x
          (clock ((wComb : Nat) : V) x) = 1) :
    Peano ⊢ (“∀ x, ¬!satWordDef x → !relation ↑wComb x 0” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
    Matrix.fun_eq_vec_three, numeral_eq_natCast]
  intro x hnsat
  have hnsat' : ¬satWordDef.Evalb (M := V) ![x] := by
    simpa [Semiformula.Evalb, Matrix.constant_eq_singleton] using hnsat
  exact hm V x hnsat'

/-- Unconditional `Peano` soundness of `combineCandidates ws`: for every candidate list `ws`
(including `[]` or arbitrary unverified/adversarial codes), `combineCandidates ws` halts within
its polynomial clock returning `0` (`false`) on every unsatisfiable input `x`. -/
theorem pa_combineCandidates_unconditional_soundness (ws : List Nat) :
    Peano ⊢ (“∀ x, ¬!satWordDef x → !relation ↑(combineCandidates ws) x 0” : ArithmeticSentence) :=
  pa_soundness_of_model fun V _ _ _ x => (combineBlock_execV (V := V) ws x).1

private theorem pa_cert_imp_of_model {w wComb : Nat}
    (hm : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [V↓[ℒₒᵣ] ⊧* Peano],
      satCert.Evalb (M := V) ![(w : V)] → satCert.Evalb (M := V) ![(wComb : V)]) :
    Peano ⊢ (satCert/[(↑w : ClosedTerm ℒₒᵣ)] 🡒 satCert/[(↑wComb : ClosedTerm ℒₒᵣ)]) := by
  apply complete.{0} Peano _
  intro V _ _
  simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton, numeral_eq_natCast]
    using hm V

/-- Uniform `Peano` branch implication on `satCert`: if `w ∈ ws`, then inside `Peano`
`satCert/[↑w]` implies `satCert/[↑(combineCandidates ws)]`. -/
theorem pa_combineCandidates_branch {ws : List Nat} {w : Nat} (hw : w ∈ ws) :
    Peano ⊢ (satCert/[(↑w : ClosedTerm ℒₒᵣ)] 🡒
      satCert/[(↑(combineCandidates ws) : ClosedTerm ℒₒᵣ)]) :=
  pa_cert_imp_of_model fun V _ _ _ => combineCandidates_model_branch (V := V) hw

/-- Uniform `Peano` branch implication on the raw evaluator certificate `satCertRaw`. -/
theorem pa_combineCandidates_raw_branch {ws : List Nat} {w : Nat} (hw : w ∈ ws) :
    Peano ⊢ (satCertRaw/[(↑w : ClosedTerm ℒₒᵣ)] 🡒
      satCertRaw/[(↑(combineCandidates ws) : ClosedTerm ℒₒᵣ)]) :=
  pa_imp_trans (C_of_E_mp (pa_satCert_instance_equiv w))
    (pa_imp_trans (pa_combineCandidates_branch hw)
      (C_of_E_mpr (pa_satCert_instance_equiv (combineCandidates ws))))

/-- Indexed `Fin n` branch implication matching `FiniteCover.pa_finite_candidate_conclusion`
and `SATQuestions.pa_cert_of_satCandidateRectangle`. -/
theorem pa_combineCandidates_index_branch {n : Nat} (candidates : Fin n → Nat) (i : Fin n) :
    Peano ⊢ (satCert/[(↑(candidates i) : ClosedTerm ℒₒᵣ)] 🡒
      satCert/[(↑(combineCandidates (List.ofFn candidates)) : ClosedTerm ℒₒᵣ)]) :=
  pa_combineCandidates_branch (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-! ### 4.2 `Peano` Disjunction, `FiniteCover`, `satCandidateRectangle`, and `Heyting` Certificates -/

/-- Object-level disjunction of `satCert/[↑w]` over a concrete list `ws : List Nat`. -/
noncomputable def candidateDisj (ws : List Nat) : ArithmeticSentence :=
  (ws.map fun (w : Nat) => satCert/[(↑w : ClosedTerm ℒₒᵣ)]).disj

private theorem pa_disj_imp_of_branches_gen {ws : List Nat} (F : Nat → ArithmeticSentence)
    (C : ArithmeticSentence)
    (hbr : ∀ {w : Nat}, w ∈ ws → Peano ⊢ (F w 🡒 C)) :
    Peano ⊢ ((ws.map F).disj 🡒 C) := by
  induction ws with
  | nil => exact efq
  | cons w ws ih => exact CA_of_C_of_C (hbr List.mem_cons_self) (ih fun hw => hbr (List.mem_cons_of_mem w hw))

/-- Object-level implication inside `Peano` from the finite disjunction over `ws` to the
combined certificate `satCert/[↑(combineCandidates ws)]`. -/
theorem pa_combineCandidates_of_disj_imp (ws : List Nat) :
    Peano ⊢ (candidateDisj ws 🡒 satCert/[(↑(combineCandidates ws) : ClosedTerm ℒₒᵣ)]) :=
  pa_disj_imp_of_branches_gen
    (fun (w : Nat) => satCert/[(↑w : ClosedTerm ℒₒᵣ)])
    (satCert/[(↑(combineCandidates ws) : ClosedTerm ℒₒᵣ)])
    fun hw => pa_combineCandidates_branch hw

/-- From a single `Peano` proof of the finite disjunction `(ws.map fun (w: Nat) => satCert/[↑w]).disj`,
`combineCandidates ws` is a `Peano`-proved SAT certificate. -/
theorem pa_cert_of_disj_cover (ws : List Nat)
    (hdisj : Peano ⊢ (ws.map fun (w : Nat) => satCert/[(↑w : ClosedTerm ℒₒᵣ)]).disj) :
    Peano ⊢ satCert/[(↑(combineCandidates ws) : ClosedTerm ℒₒᵣ)] :=
  mdp (pa_combineCandidates_of_disj_imp ws) hdisj

/-- Alias for `pa_cert_of_disj_cover`. -/
theorem pa_combineCandidates_of_disj (ws : List Nat)
    (hdisj : Peano ⊢ (ws.map fun (w : Nat) => satCert/[(↑w : ClosedTerm ℒₒᵣ)]).disj) :
    Peano ⊢ satCert/[(↑(combineCandidates ws) : ClosedTerm ℒₒᵣ)] :=
  pa_cert_of_disj_cover ws hdisj

/-- Constructive `Heyting` existential SAT witness from a `Peano`-proved finite candidate disjunction. -/
theorem heyting_exists_of_disj_cover (ws : List Nat)
    (hdisj : Peano ⊢ (ws.map fun (w : Nat) => satCert/[(↑w : ClosedTerm ℒₒᵣ)]).disj) :
    StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading satCert :=
  sat_existential_iff_pa_certificate.mpr ⟨combineCandidates ws, pa_cert_of_disj_cover ws hdisj⟩

/-- Direct composition of `pa_combineCandidates_index_branch` with
`FiniteCover.pa_finite_candidate_conclusion` on any `Peano`-proved `satCandidateRectangle`. -/
theorem pa_combine_of_rectangle {n : Nat} (candidates : Fin n → Nat)
    (hrect : Peano ⊢ satCandidateRectangle candidates) :
    Peano ⊢ satCert/[(↑(combineCandidates (List.ofFn candidates)) : ClosedTerm ℒₒᵣ)] :=
  FiniteCover.pa_finite_candidate_conclusion
    (fun i => satCandidateCheck (candidates i))
    (satCert/[(↑(combineCandidates (List.ofFn candidates)) : ClosedTerm ℒₒᵣ)])
    hrect
    (pa_combineCandidates_index_branch candidates)

/-- Both the named `Peano` certificate `satCert/[↑(combineCandidates (List.ofFn candidates))]`
and the constructive `Heyting` existential witness from a `Peano`-proved `satCandidateRectangle`,
discharging the branch hypothesis of `SATQuestions.pa_cert_of_satCandidateRectangle`. -/
theorem pa_cert_of_rectangle_cover {n : Nat} (candidates : Fin n → Nat)
    (hrect : Peano ⊢ satCandidateRectangle candidates) :
    (Peano ⊢ satCert/[(↑(combineCandidates (List.ofFn candidates)) : ClosedTerm ℒₒᵣ)]) ∧
      (StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading satCert) :=
  SATQuestions.pa_cert_of_satCandidateRectangle
    candidates
    (combineCandidates (List.ofFn candidates))
    hrect
    (pa_combineCandidates_index_branch candidates)

/-- Indexed `Fin n` cover theorem: from a `Peano` proof of
`FiniteCover.cover (fun i => satCandidateCheck (candidates i))` (`= satCandidateCover candidates`),
`combineCandidates (List.ofFn candidates)` is a `Peano`-proved SAT certificate via
`FiniteCover.pa_rectangle_iff_cover` and `FiniteCover.pa_finite_candidate_conclusion`. -/
theorem pa_combine_of_cover {n : Nat} (candidates : Fin n → Nat)
    (hcover : Peano ⊢ FiniteCover.cover (fun i => satCandidateCheck (candidates i))) :
    Peano ⊢ satCert/[(↑(combineCandidates (List.ofFn candidates)) : ClosedTerm ℒₒᵣ)] :=
  pa_combine_of_rectangle candidates
    (mdp (C_of_E_mpr (FiniteCover.pa_rectangle_iff_cover fun i => satCandidateCheck (candidates i))) hcover)

/-- Constructive `Heyting` existential SAT witness from a `Peano`-proved `satCandidateCover`. -/
theorem heyting_exists_of_cover {n : Nat} (candidates : Fin n → Nat)
    (hcover : Peano ⊢ satCandidateCover candidates) :
    StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading satCert :=
  sat_existential_iff_pa_certificate.mpr
    ⟨combineCandidates (List.ofFn candidates), pa_combine_of_cover candidates hcover⟩

private theorem pa_satExists_of_cert {w : Nat}
    (hcert : Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :
    Peano ⊢ satExists := by
  apply complete.{0} Peano _
  intro V _ _
  have hs := Theory.Proof.sound hcert (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] at hs
  simp [models_iff, satExists]
  exact ⟨ORingStructure.numeral w, hs⟩

/-- From any `Peano`-proved `satCandidateCover`, `Peano` also proves `satExists`. -/
theorem pa_satExists_of_cover {n : Nat} (candidates : Fin n → Nat)
    (hcover : Peano ⊢ satCandidateCover candidates) :
    Peano ⊢ satExists :=
  pa_satExists_of_cert (pa_combine_of_cover candidates hcover)

/-! ### 4.3 Conditional Bridges to `OrdinaryQ1` & `OrdinaryQ2` (Scope Boundary)

Discharging the finite candidate combiner unconditionally reduces the finite-cover route to
`OrdinaryQ1` / `OrdinaryQ2` to the cover-extraction obligation alone: obtaining a `Peano`-proved
finite candidate cover/rectangle from bare `Peano ⊢ satExists` remains an open research question
and is explicitly taken as a hypothesis below. -/

/-- Conditional bridge to `OrdinaryQ1` via `SATQuestions.ordinaryQ1_of_pa_rectangle_combiner`,
with the combiner obligation discharged unconditionally by `combineCandidates`:
if `Peano ⊢ satExists` implies the existence of a `Peano`-proved `satCandidateRectangle`,
then `OrdinaryQ1` holds. -/
theorem ordinaryQ1_of_pa_rectangle_extraction
    (hextract : (Peano ⊢ satExists) →
      ∃ (n : Nat) (candidates : Fin n → Nat), Peano ⊢ satCandidateRectangle candidates) :
    OrdinaryQ1 :=
  SATQuestions.ordinaryQ1_of_pa_rectangle_combiner fun hpa => by
    obtain ⟨n, candidates, hrect⟩ := hextract hpa
    exact ⟨n, candidates, combineCandidates (List.ofFn candidates),
      hrect, pa_combineCandidates_index_branch candidates⟩

/-- Conditional bridge to `OrdinaryQ1` from `Peano`-proved `satCandidateCover` extraction:
obtaining a `Peano`-proved finite cover from bare `Peano ⊢ satExists` remains an open extraction
question and is taken explicitly as a hypothesis. -/
theorem ordinaryQ1_of_pa_cover_extraction
    (hextract : (Peano ⊢ satExists) →
      ∃ (n : Nat) (candidates : Fin n → Nat), Peano ⊢ satCandidateCover candidates) :
    OrdinaryQ1 := fun hpa => by
  obtain ⟨_, candidates, hcov⟩ := hextract hpa
  exact heyting_exists_of_cover candidates hcov

/-- List-disjunction variant of `ordinaryQ1_of_pa_cover_extraction`. -/
theorem ordinaryQ1_of_finite_cover_extraction
    (hextract : (Peano ⊢ satExists) →
      ∃ ws : List Nat, Peano ⊢ (ws.map fun (w : Nat) => satCert/[(↑w : ClosedTerm ℒₒᵣ)]).disj) :
    OrdinaryQ1 := fun hpa => by
  obtain ⟨ws, hdisj⟩ := hextract hpa
  exact heyting_exists_of_disj_cover ws hdisj

/-- Conditional bridge to `OrdinaryQ2` via `SATQuestions.ordinaryQ2_of_conditional_satCandidateRectangle`,
with the combiner obligation discharged unconditionally by `combineCandidates`:
a single `Peano`-proved implication `satExists 🡒 satCandidateRectangle candidates` implies `OrdinaryQ2`. -/
theorem ordinaryQ2_of_pa_conditional_rectangle {n : Nat} (candidates : Fin n → Nat)
    (hrect : Peano ⊢ (satExists 🡒 satCandidateRectangle candidates)) :
    OrdinaryQ2 :=
  SATQuestions.ordinaryQ2_of_conditional_satCandidateRectangle
    candidates
    (combineCandidates (List.ofFn candidates))
    hrect
    (pa_combineCandidates_index_branch candidates)

/-- Conditional bridge to `OrdinaryQ2` from a `Peano`-proved implication
`satExists 🡒 satCandidateCover candidates`. -/
theorem ordinaryQ2_of_pa_conditional_cover {n : Nat} (candidates : Fin n → Nat)
    (hcov : Peano ⊢ (satExists 🡒 satCandidateCover candidates)) :
    OrdinaryQ2 :=
  ordinaryQ2_of_pa_conditional_rectangle candidates
    (pa_imp_trans hcov (C_of_E_mpr (FiniteCover.pa_rectangle_iff_cover fun i => satCandidateCheck (candidates i))))

/-- Conditional bridge to `OrdinaryQ2` from a `Peano`-proved implication
`satExists 🡒 candidateDisj ws`. -/
theorem ordinaryQ2_of_pa_conditional_disj (ws : List Nat)
    (hdisj : Peano ⊢ (satExists 🡒 candidateDisj ws)) :
    OrdinaryQ2 :=
  ordinaryQ2_iff_conditional_pa_cert.mpr
    ⟨combineCandidates ws, pa_imp_trans hdisj (pa_combineCandidates_of_disj_imp ws)⟩

/-! ### 4.4 Standard `Nat` Corollaries (`BinaryMachine.evalCode`, `CodedClockedFamily.run`, and `FiniteSearch.combine`) -/

/-- Induced `FiniteSearch.Candidate` oracle on typed formulas `Formula n` for a packed code `w : Nat`. -/
def candidateOfCode (w : Nat) : FiniteSearch.Candidate :=
  fun _ f => PNP.CodedClockedFamily.run w (encodeFormula f) == some true

/-- Any `Nat`-valid `satCert` code `w` induces a `FiniteSearch.Correct` candidate `candidateOfCode w`. -/
theorem candidateOfCode_correct {w : Nat} (hw : satCert.Evalb (M := Nat) ![w]) :
    FiniteSearch.Correct (candidateOfCode w) := by
  intro n f
  have hrun := (satCert_nat_iff w).mp hw (encodeFormula f)
  simp [candidateOfCode, hrun, satWord_encodeFormula]

/-- Unconditional standard-model rejection of unsatisfiable/malformed binary words: for *every*
list `ws : List Nat`, `combineCode ws` halts returning `some false` within its polynomial clock
on every `xs : List Bool` with `satWord xs = false`. -/
theorem combineCode_rejects_unsat_nat (ws : List Nat) {xs : List Bool} (h : satWord xs = false) :
    BinaryMachine.evalCode (combineCode ws) xs
      (combineCoeff ws * (xs.length + 1) ^ combineExp ws) = some false := by
  have hnsat : ¬satWordDef.Evalb (M := Nat) ![encodeWord xs] := by
    rw [satWordDef_encodeWord]; simp [h]
  have hev1 := (combineBlock_execV (V := Nat) ws (encodeWord xs)).1 hnsat
  rw [natCast_nat] at hev1
  have hrel : relation.Evalb (M := Nat)
      ![combineCandidates ws, encodeWord xs, Encodable.encode false] := by
    rw [relation_eval]
    exact ⟨by decide, hev1⟩
  exact (relation_index_encodeWord (combineCode ws) (combineCoeff ws) (combineExp ws) xs false).mp hrel

/-- Unconditional standard-model soundness of `combineCode ws`: if `combineCode ws` accepts `xs`
at its polynomial clock, `satWord xs = true` (`combineCandidates` never produces false positives,
regardless of the contents of `ws`). -/
theorem combineCode_sound_nat (ws : List Nat) {xs : List Bool}
    (h : BinaryMachine.evalCode (combineCode ws) xs
      (combineCoeff ws * (xs.length + 1) ^ combineExp ws) = some true) :
    satWord xs = true := by
  cases hs : satWord xs with
  | true => rfl
  | false =>
      have hf := combineCode_rejects_unsat_nat ws hs
      rw [hf] at h
      cases h

/-- Standard-model branch theorem on `satCert`: if `w ∈ ws` satisfies `satCert` on `Nat`,
so does `combineCandidates ws`. -/
theorem combineCandidates_satCert_nat {ws : List Nat} {w : Nat}
    (hw : w ∈ ws) (hcert : satCert.Evalb (M := Nat) ![w]) :
    satCert.Evalb (M := Nat) ![combineCandidates ws] := by
  have hout := combineCandidates_model_branch (V := Nat) hw (by rwa [natCast_nat])
  rwa [natCast_nat] at hout

/-- Standard-model `CodedClockedFamily.run` agreement whenever `ws` contains a valid SAT solver `w`. -/
theorem combineCandidates_run_eq_satWord {ws : List Nat} {w : Nat}
    (hw : w ∈ ws) (hcert : ∀ xs : List Bool, PNP.CodedClockedFamily.run w xs = some (satWord xs))
    (xs : List Bool) :
    PNP.CodedClockedFamily.run (combineCandidates ws) xs = some (satWord xs) :=
  (satCert_nat_iff (combineCandidates ws)).mp
    (combineCandidates_satCert_nat hw ((satCert_nat_iff w).mpr hcert)) xs

/-- Standard-model `BinaryMachine.evalCode` agreement with `satWord` within
`combineCoeff ws * (xs.length + 1) ^ combineExp ws` steps whenever `ws` contains a valid SAT solver `w`. -/
theorem combineCode_evalCode_eq_satWord {ws : List Nat} {w : Nat}
    (hw : w ∈ ws) (hcert : satCert.Evalb (M := Nat) ![w]) (xs : List Bool) :
    BinaryMachine.evalCode (combineCode ws) xs
      (combineCoeff ws * (xs.length + 1) ^ combineExp ws) = some (satWord xs) :=
  (satCert_pack_nat_iff (combineCode ws) (combineCoeff ws) (combineExp ws)).mp
    (combineCandidates_satCert_nat hw hcert) xs

/-- Standard-model correspondence with `FiniteSearch.combine`: whenever `ws` contains a valid
SAT certificate `w`, `combineCode ws` agrees on every encoded formula `encodeFormula f` with
`FiniteSearch.combine (ws.map candidateOfCode) f` within its polynomial clock. -/
theorem combineCode_evalCode_eq_finiteSearch_combine {ws : List Nat} {w : Nat}
    (hw : w ∈ ws) (hcert : satCert.Evalb (M := Nat) ![w]) {n : Nat} (f : Formula n) :
    BinaryMachine.evalCode (combineCode ws) (encodeFormula f)
      (combineCoeff ws * ((encodeFormula f).length + 1) ^ combineExp ws) =
      some (FiniteSearch.combine (ws.map candidateOfCode) f) := by
  rw [combineCode_evalCode_eq_satWord hw hcert (encodeFormula f), satWord_encodeFormula,
    FiniteSearch.combine_correct (ws.map candidateOfCode)
      ⟨candidateOfCode w, List.mem_map.mpr ⟨w, hw, rfl⟩, candidateOfCode_correct hcert⟩ f]

end TopLevelCertificates

end PNP.SATCandidateCombiner
