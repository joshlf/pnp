/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17BinVMToTMCore

/-!
# Verified Universal Compiler from First-Order Bit-Tree DSL `FExpr` to `KopTM`

Self-contained core-Lean, choice-free verified compiler from the first-order recursive
binary-tree value language `FExpr` (`var`, `nil`, `pair`, `matchPair`, `letE`, `call`)
to `BinVM` bytecode and end-to-end into deterministic single-tape `KopTM` via
`KopS17BinVMToTMCore`.

## Contents

1. **First-Order DSL `FExpr` and `BinVM` Bytecode Compiler (`emitExpr`, `compileProg`):**
   - Prefix-free value movement/copy/drop/variable gadgets, unary return dispatch, and layout proofs.
2. **Compositional Big-Step Semantics and End-to-End Compilation (`FExec`, `FRuns`, `compileFExpr_decides_kopTM`):**
   - Budgeted `FExec` semantics and verified `O((T n + n)^2)` compilation to `KopTM`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 5: First-Order DSL `FExpr`, `FExec` Semantics, and `FExpr` -> `BinVM` Compiler -/

/-- First-order recursive expression language over `Val` with de Bruijn variable indices. -/
inductive FExpr : Type where
  | var (idx : Nat) : FExpr
  | nil : FExpr
  | pair (a b : FExpr) : FExpr
  | matchPair (scrut onNil onPair : FExpr) : FExpr
  | letE (rhs body : FExpr) : FExpr
  | call (fn : Nat) (arg : FExpr) : FExpr
  deriving DecidableEq, Repr

/-- Number of `call` sites occurring inside an `FExpr`. -/
def FExpr.callCount : FExpr -> Nat
  | .var _ => 0 | .nil => 0
  | .pair a b => b.callCount + a.callCount
  | .matchPair s n p => s.callCount + n.callCount + p.callCount
  | .letE r b => r.callCount + b.callCount
  | .call _ a => a.callCount + 1

/-- Total number of return tags in a program (`1` for top-level finish + all `call` sites). -/
def progRetTags (prog : List FExpr) : Nat := 1 + (prog.map FExpr.callCount).sum

/-- Shared 7-instruction prefix scanning one `Val` from `src` into `tmp` (reversed) using `cnt`. -/
def emitScanToTmp (base : Nat) (src : StackId) (donePC errPC : Nat) : List BinInstr :=
  [ .push .cnt true (base + 1),
    .popBranch .cnt donePC (base + 2) (base + 2),
    .popBranch src errPC (base + 3) (base + 4),
    .push .tmp false (base + 1),
    .push .tmp true (base + 5),
    .push .cnt true (base + 6),
    .push .cnt true (base + 1) ]

/-- Exact length of `emitScanToTmp`. -/
@[simp] theorem emitScanToTmp_length (base : Nat) (src : StackId) (donePC errPC : Nat) :
    (emitScanToTmp base src donePC errPC).length = 7 := rfl

/-- Bytecode block (6 instructions) dropping the top `Val` from stack `src`. -/
def emitDrop (base : Nat) (src : StackId) (exitPC : Nat) : List BinInstr :=
  [ .push .cnt true (base + 1),
    .popBranch .cnt exitPC (base + 2) (base + 2),
    .popBranch src (base + 5) (base + 1) (base + 3),
    .push .cnt true (base + 4),
    .push .cnt true (base + 1),
    .halt false ]

/-- Exact length of `emitDrop`. -/
@[simp] theorem emitDrop_length (base : Nat) (src : StackId) (exitPC : Nat) :
    (emitDrop base src exitPC).length = 6 := rfl

/-- Bytecode block (11 instructions) moving the top `Val` from `src` to `dst`. -/
def emitMove (base : Nat) (src dst : StackId) (exitPC : Nat) : List BinInstr :=
  emitScanToTmp base src (base + 7) (base + 10) ++
  [ .popBranch .tmp exitPC (base + 8) (base + 9),
    .push dst false (base + 7),
    .push dst true (base + 7),
    .halt false ]

/-- Exact length of `emitMove`. -/
@[simp] theorem emitMove_length (base : Nat) (src dst : StackId) (exitPC : Nat) :
    (emitMove base src dst exitPC).length = 11 := rfl

/-- Bytecode block (13 instructions) copying the top `Val` from `src` to `dst` preserving `src`. -/
def emitCopy (base : Nat) (src dst : StackId) (exitPC : Nat) : List BinInstr :=
  emitScanToTmp base src (base + 7) (base + 12) ++
  [ .popBranch .tmp exitPC (base + 8) (base + 10),
    .push src false (base + 9),
    .push dst false (base + 7),
    .push src true (base + 11),
    .push dst true (base + 7),
    .halt false ]

/-- Exact length of `emitCopy`. -/
@[simp] theorem emitCopy_length (base : Nat) (src dst : StackId) (exitPC : Nat) :
    (emitCopy base src dst exitPC).length = 13 := rfl

/-- Bytecode block reading de Bruijn variable `idx` from `.env` onto `.val` using `.hold`. -/
def emitVar (base : Nat) : Nat -> Nat -> List BinInstr
  | 0, exitPC => emitCopy base .env .val exitPC
  | idx + 1, exitPC =>
    emitMove base .env .hold (base + 11) ++
    (emitVar (base + 11) idx (base + 11 + (13 + 22 * idx)) ++
      emitMove (base + 11 + (13 + 22 * idx)) .hold .env exitPC)

/-- Exact length of `emitVar base idx exitPC`. -/
theorem emitVar_length (base : Nat) : forall idx exitPC, (emitVar base idx exitPC).length = 13 + 22 * idx
  | 0, _ => rfl
  | k + 1, exitPC => by
    unfold emitVar
    rw [List.length_append, List.length_append, emitVar_length (base + 11) k _]
    change 11 + (13 + 22 * k + 11) = 13 + 22 * (k + 1)
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 11 (13 + 22 * k + 11), Nat.add_assoc (13 + 22 * k) 11 11,
      Nat.add_assoc 13 (22 * k) 22]

/-- Emits `k + 1` pushes of `true` onto `.ret`, jumping to `fnPC`. -/
def emitPushTrue (fnPC : Nat) : Nat -> Nat -> List BinInstr
  | _, 0 => [.push .ret true fnPC]
  | pos, k + 1 => .push .ret true (pos + 1) :: emitPushTrue fnPC (pos + 1) k

/-- Emits `retId + 1` instructions pushing unary return tag `retId` onto `.ret` and jumping to `fnPC`. -/
def emitPushRetTag (base retId fnPC : Nat) : List BinInstr :=
  match retId with
  | 0 => [.push .ret false fnPC]
  | k + 1 => .push .ret false (base + 1) :: emitPushTrue fnPC (base + 1) k

/-- Exact length of `emitPushRetTag base retId fnPC`. -/
theorem emitPushRetTag_length (base retId fnPC : Nat) :
    (emitPushRetTag base retId fnPC).length = retId + 1 := by
  have hgt : forall k p, (emitPushTrue fnPC p k).length = k + 1 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k' ih => intro p; unfold emitPushTrue; simp only [List.length_cons, ih]
  cases retId with
  | zero => rfl
  | succ k => unfold emitPushRetTag; simp only [List.length_cons, hgt]

/-- Emits the linear unary return dispatcher at `retBase` for return targets `targets`. -/
def emitRetDispatch : Nat -> List Nat -> List BinInstr
  | _, [] => [.halt false]
  | pos, tgt :: rest => .popBranch .ret (pos + rest.length + 1) tgt (pos + 1) :: emitRetDispatch (pos + 1) rest

/-- Pure layout pass computing `(codeLen, callCount)` of `emitExpr` independently of jump targets. -/
def exprLayout : FExpr -> Nat -> Prod Nat Nat
  | .var idx, _ => (13 + 22 * idx, 0)
  | .nil, _ => (1, 0)
  | .pair a b, r =>
    let lb := exprLayout b r; let la := exprLayout a (r + lb.2)
    (lb.1 + la.1 + 1, lb.2 + la.2)
  | .matchPair s n p, r =>
    let ls := exprLayout s r; let ln := exprLayout n (r + ls.2); let lp := exprLayout p (r + ls.2 + ln.2)
    (ls.1 + (1 + (ln.1 + (11 + (11 + (11 + (lp.1 + (6 + (6 + 1)))))))), ls.2 + ln.2 + lp.2)
  | .letE rhs body, r =>
    let lr := exprLayout rhs r; let lb := exprLayout body (r + lr.2)
    (lr.1 + (11 + (lb.1 + 6)), lr.2 + lb.2)
  | .call _ arg, r =>
    let la := exprLayout arg r
    (la.1 + (11 + ((r + la.2 + 1) + 6)), la.2 + 1)

/-- Second component of `exprLayout` equals `FExpr.callCount`. -/
theorem exprLayout_snd : forall (e : FExpr) (r : Nat), (exprLayout e r).2 = e.callCount
  | .var _, _ => rfl | .nil, _ => rfl
  | .pair a b, r => by unfold exprLayout FExpr.callCount; dsimp only; rw [exprLayout_snd b r, exprLayout_snd a _]
  | .matchPair s n p, r => by
    unfold exprLayout FExpr.callCount; dsimp only; rw [exprLayout_snd s r, exprLayout_snd n _, exprLayout_snd p _]
  | .letE rhs body, r => by
    unfold exprLayout FExpr.callCount; dsimp only; rw [exprLayout_snd rhs r, exprLayout_snd body _]
  | .call _ arg, r => by unfold exprLayout FExpr.callCount; dsimp only; rw [exprLayout_snd arg r]

/-- Compiles an `FExpr` at offset `base`, returning `(bytecode, callReturnTargets)`. -/
def emitExpr (base : Nat) (fnEntries : Nat -> Nat) (nextRet exitPC : Nat) :
    FExpr -> Prod (List BinInstr) (List Nat)
  | .var idx => (emitVar base idx exitPC, [])
  | .nil => ([.push .val false exitPC], [])
  | .pair a b =>
    let lb := exprLayout b nextRet
    let pcA := base + lb.1
    let la := exprLayout a (nextRet + lb.2)
    let pcP := pcA + la.1
    let rb := emitExpr base fnEntries nextRet pcA b
    let ra := emitExpr pcA fnEntries (nextRet + lb.2) pcP a
    (rb.1 ++ (ra.1 ++ [.push .val true exitPC]), rb.2 ++ ra.2)
  | .matchPair s n p =>
    let ls := exprLayout s nextRet
    let pcBr := base + ls.1; let pcNil := pcBr + 1
    let ln := exprLayout n (nextRet + ls.2)
    let pcP1 := pcNil + ln.1; let pcP2 := pcP1 + 11; let pcP3 := pcP2 + 11; let pcPB := pcP3 + 11
    let lp := exprLayout p (nextRet + ls.2 + ln.2)
    let pcD1 := pcPB + lp.1; let pcD2 := pcD1 + 6; let pcErr := pcD2 + 6
    let rs := emitExpr base fnEntries nextRet pcBr s
    let rn := emitExpr pcNil fnEntries (nextRet + ls.2) exitPC n
    let rp := emitExpr pcPB fnEntries (nextRet + ls.2 + ln.2) pcD1 p
    (rs.1 ++ ([.popBranch .val pcErr pcNil pcP1] ++ (rn.1 ++
      (emitMove pcP1 .val .hold pcP2 ++ (emitMove pcP2 .val .env pcP3 ++
        (emitMove pcP3 .hold .env pcPB ++ (rp.1 ++
          (emitDrop pcD1 .env pcD2 ++ (emitDrop pcD2 .env exitPC ++ [.halt false])))))))),
      rs.2 ++ (rn.2 ++ rp.2))
  | .letE rhs body =>
    let lr := exprLayout rhs nextRet
    let pcM := base + lr.1; let pcB := pcM + 11
    let lb := exprLayout body (nextRet + lr.2)
    let pcD := pcB + lb.1
    let rr := emitExpr base fnEntries nextRet pcM rhs
    let rb := emitExpr pcB fnEntries (nextRet + lr.2) pcD body
    (rr.1 ++ (emitMove pcM .val .env pcB ++ (rb.1 ++ emitDrop pcD .env exitPC)), rr.2 ++ rb.2)
  | .call fn arg =>
    let la := exprLayout arg nextRet
    let pcM := base + la.1; let pcPush := pcM + 11
    let retId := nextRet + la.2; let afterCall := pcPush + (retId + 1)
    let ra := emitExpr base fnEntries nextRet pcM arg
    (ra.1 ++ (emitMove pcM .val .env pcPush ++
      (emitPushRetTag pcPush retId (fnEntries fn) ++ emitDrop afterCall .env exitPC)),
      ra.2 ++ [afterCall])

/-- `emitExpr` matches `exprLayout` in both code length and target-list length. -/
theorem emitExpr_layout (fnEntries : Nat -> Nat) :
    forall (e : FExpr) (base nextRet exitPC : Nat),
      (emitExpr base fnEntries nextRet exitPC e).1.length = (exprLayout e nextRet).1 /\
      (emitExpr base fnEntries nextRet exitPC e).2.length = (exprLayout e nextRet).2
  | .var idx, base, _, exitPC => And.intro (emitVar_length base idx exitPC) rfl
  | .nil, _, _, _ => And.intro rfl rfl
  | .pair a b, base, nextRet, exitPC => by
    dsimp only [emitExpr, exprLayout]
    have hb := emitExpr_layout fnEntries b base nextRet (base + (exprLayout b nextRet).1)
    have ha := emitExpr_layout fnEntries a (base + (exprLayout b nextRet).1) (nextRet + (exprLayout b nextRet).2)
      (base + (exprLayout b nextRet).1 + (exprLayout a (nextRet + (exprLayout b nextRet).2)).1)
    refine And.intro ?_ ?_
    . simp only [List.length_append, List.length_singleton, hb.1, ha.1]
      rw [Nat.add_assoc]
    . simp only [List.length_append, hb.2, ha.2]
  | .matchPair s n p, base, nextRet, exitPC => by
    dsimp only [emitExpr, exprLayout]
    have hs := emitExpr_layout fnEntries s base nextRet (base + (exprLayout s nextRet).1)
    have hn := emitExpr_layout fnEntries n
      (base + (exprLayout s nextRet).1 + 1) (nextRet + (exprLayout s nextRet).2) exitPC
    have hp := emitExpr_layout fnEntries p
      (base + (exprLayout s nextRet).1 + 1 + (exprLayout n (nextRet + (exprLayout s nextRet).2)).1 + 11 + 11 + 11)
      (nextRet + (exprLayout s nextRet).2 + (exprLayout n (nextRet + (exprLayout s nextRet).2)).2)
      (base + (exprLayout s nextRet).1 + 1 + (exprLayout n (nextRet + (exprLayout s nextRet).2)).1 + 11 + 11 + 11 +
        (exprLayout p (nextRet + (exprLayout s nextRet).2 + (exprLayout n (nextRet + (exprLayout s nextRet).2)).2)).1)
    refine And.intro ?_ ?_
    . simp only [List.length_append, List.length_singleton, emitMove_length, emitDrop_length, hs.1, hn.1, hp.1]
    . simp only [List.length_append, hs.2, hn.2, hp.2]
      simp only [Nat.add_assoc]
  | .letE rhs body, base, nextRet, exitPC => by
    dsimp only [emitExpr, exprLayout]
    have hr := emitExpr_layout fnEntries rhs base nextRet (base + (exprLayout rhs nextRet).1)
    have hb := emitExpr_layout fnEntries body (base + (exprLayout rhs nextRet).1 + 11)
      (nextRet + (exprLayout rhs nextRet).2)
      (base + (exprLayout rhs nextRet).1 + 11 + (exprLayout body (nextRet + (exprLayout rhs nextRet).2)).1)
    refine And.intro ?_ ?_
    . simp only [List.length_append, emitMove_length, emitDrop_length, hr.1, hb.1]
    . simp only [List.length_append, hr.2, hb.2]
  | .call fn arg, base, nextRet, exitPC => by
    dsimp only [emitExpr, exprLayout]
    have ha := emitExpr_layout fnEntries arg base nextRet (base + (exprLayout arg nextRet).1)
    refine And.intro ?_ ?_
    . simp only [List.length_append, emitMove_length, emitDrop_length, ha.1, emitPushRetTag_length]
    . simp only [List.length_append, List.length_singleton, ha.2]

/-- Preamble (`0..19`) converting `.env = x.reverse` into `.env = [encBitList x]` and finish (`20..22`). -/
def emitPreambleAndFinish (fn0PC : Nat) : List BinInstr :=
  [ .push .val false 1,
    .popBranch .env 8 2 4,
    .push .val false 3,
    .push .val true 1,
    .push .val false 5,
    .push .val false 6,
    .push .val true 7,
    .push .val true 1 ] ++
  (emitMove 8 .val .env 19 ++
    [ .push .ret false fn0PC,
      .popBranch .val 21 21 22,
      .halt false,
      .halt true ])

/-- Computes per-function `(entryPC, nextRet)` pairs and final `(retBase, totalRets)`. -/
def layoutProgAux : Nat -> Nat -> List FExpr -> Prod (List (Prod Nat Nat)) (Prod Nat Nat)
  | base, nextRet, [] => ([], (base, nextRet))
  | base, nextRet, e :: es =>
    let le := exprLayout e nextRet
    let rest := layoutProgAux (base + le.1) (nextRet + le.2) es
    ((base, nextRet) :: rest.1, rest.2)

/-- Emits all function bodies for `prog`. -/
def emitProgAux (fnEntries : Nat -> Nat) (retBase : Nat) :
    Nat -> Nat -> List FExpr -> Prod (List BinInstr) (List Nat)
  | _, _, [] => ([], [])
  | base, nextRet, e :: es =>
    let le := exprLayout e nextRet
    let re := emitExpr base fnEntries nextRet retBase e
    let rest := emitProgAux fnEntries retBase (base + le.1) (nextRet + le.2) es
    (re.1 ++ rest.1, re.2 ++ rest.2)

/-- Compiles a full `FExpr` program `prog` into `BinVM` bytecode. -/
def compileProg (prog : List FExpr) : List BinInstr :=
  let layout := layoutProgAux 23 1 prog
  let fnEntry : Nat -> Nat := fun fn => match layout.1[fn]? with | some p => p.1 | none => 21
  let retBase := layout.2.1
  let emitted := emitProgAux fnEntry retBase 23 1 prog
  emitPreambleAndFinish (fnEntry 0) ++ emitted.1 ++ emitRetDispatch retBase (20 :: emitted.2)

/-- Budget for dropping a `Val`. -/
def dropCost (v : Val) : Nat := 4 * v.size + 2
/-- Budget for moving a `Val`. -/
def moveCost (v : Val) : Nat := 7 * v.size + 3
/-- Budget for copying a `Val`. -/
def copyCost (v : Val) : Nat := 8 * v.size + 3

/-- Budget for reading variable `idx` from `env`. -/
def varCost : List Val -> Nat -> Nat
  | [], _ => 0
  | v :: _, 0 => copyCost v
  | v :: vs, k + 1 => moveCost v + varCost vs k + moveCost v

/-- Big-step operational semantics of `FExpr` with compositional `BinVM` step cost bound. -/
inductive FExec (prog : List FExpr) : List Val -> FExpr -> Val -> Nat -> Prop where
  | nil {env : List Val} : FExec prog env .nil .nil 1
  | pair {env : List Val} {a b : FExpr} {va vb : Val} {ca cb : Nat} :
      FExec prog env b vb cb -> FExec prog env a va ca ->
      FExec prog env (.pair a b) (.pair va vb) (cb + ca + 1)
  | var {env : List Val} {idx : Nat} (h : idx < env.length) :
      FExec prog env (.var idx) (env[idx]'h) (varCost env idx)
  | letE {env : List Val} {rhs body : FExpr} {v res : Val} {c1 c2 : Nat} :
      FExec prog env rhs v c1 -> FExec prog (v :: env) body res c2 ->
      FExec prog env (.letE rhs body) res (c1 + moveCost v + c2 + dropCost v)
  | matchNil {env : List Val} {s n p : FExpr} {res : Val} {c1 c2 : Nat} :
      FExec prog env s .nil c1 -> FExec prog env n res c2 ->
      FExec prog env (.matchPair s n p) res (c1 + 1 + c2)
  | matchPair {env : List Val} {s n p : FExpr} {v1 v2 res : Val} {c1 c2 : Nat} :
      FExec prog env s (.pair v1 v2) c1 -> FExec prog (v1 :: v2 :: env) p res c2 ->
      FExec prog env (.matchPair s n p) res
        (c1 + 1 + moveCost v1 + moveCost v2 + moveCost v1 + c2 + dropCost v1 + dropCost v2)
  | call {env : List Val} {fn : Nat} {arg : FExpr} {v res : Val} {c1 c2 : Nat}
      (hfn : fn < prog.length) :
      FExec prog env arg v c1 -> FExec prog [v] (prog[fn]'hfn) res c2 ->
      FExec prog env (.call fn arg) res
        (c1 + moveCost v + progRetTags prog + c2 + progRetTags prog + dropCost v)

/-- Monotone budget wrapper around `FExec`. -/
def FRuns (prog : List FExpr) (env : List Val) (e : FExpr) (res : Val) (budget : Nat) : Prop :=
  Exists fun c => c <= budget /\ FExec prog env e res c

/-- Monotonicity of `FRuns` in its step budget. -/
theorem FRuns.mono {prog env e res b1 b2} (h : FRuns prog env e res b1) (hle : b1 <= b2) :
    FRuns prog env e res b2 :=
  match h with | Exists.intro c (And.intro hc he) => Exists.intro c (And.intro (Nat.le_trans hc hle) he)

private theorem vmRun_zero (code : List BinInstr) (cfg : VMConfig) : vmRun code 0 cfg = cfg := rfl
private theorem vmRun_one (code : List BinInstr) (cfg : VMConfig) : vmRun code 1 cfg = vmStep code cfg := rfl
private theorem vmRun_succ (code : List BinInstr) (k : Nat) (cfg : VMConfig) :
    vmRun code (k + 1) cfg = vmRun code k (vmStep code cfg) := rfl

private theorem vmStep_push {code : List BinInstr} {pc next : Nat} {s : StackId} {b : Bool} {st : VMStacks}
    (hg : code[pc]? = some (.push s b next)) :
    vmStep code { pc := pc, stacks := st, halted := none } =
      { pc := next, stacks := st.set s (b :: st.get s), halted := none } := by
  unfold vmStep; rw [hg]

private theorem vmStep_popEmpty {code : List BinInstr} {pc e f t : Nat} {s : StackId} {st : VMStacks}
    (hg : code[pc]? = some (.popBranch s e f t)) (hs : st.get s = []) :
    vmStep code { pc := pc, stacks := st, halted := none } = { pc := e, stacks := st, halted := none } := by
  unfold vmStep; rw [hg]; dsimp only; rw [hs]

private theorem vmStep_popFalse {code : List BinInstr} {pc e f t : Nat} {s : StackId}
    {rest : List Bool} {st : VMStacks}
    (hg : code[pc]? = some (.popBranch s e f t)) (hs : st.get s = false :: rest) :
    vmStep code { pc := pc, stacks := st, halted := none } =
      { pc := f, stacks := st.set s rest, halted := none } := by
  unfold vmStep; rw [hg]; dsimp only; rw [hs]

private theorem vmStep_popTrue {code : List BinInstr} {pc e f t : Nat} {s : StackId}
    {rest : List Bool} {st : VMStacks}
    (hg : code[pc]? = some (.popBranch s e f t)) (hs : st.get s = true :: rest) :
    vmStep code { pc := pc, stacks := st, halted := none } =
      { pc := t, stacks := st.set s rest, halted := none } := by
  unfold vmStep; rw [hg]; dsimp only; rw [hs]

private theorem vmStep_halt {code : List BinInstr} {pc : Nat} {acc : Bool} {st : VMStacks}
    (hg : code[pc]? = some (.halt acc)) :
    vmStep code { pc := pc, stacks := st, halted := none } = { pc := pc, stacks := st, halted := some acc } := by
  unfold vmStep; rw [hg]

private theorem emitScanToTmp_spec {code : List BinInstr} {base donePC errPC : Nat} {src : StackId}
    (hs1 : Not (src = .tmp)) (hs2 : Not (src = .cnt))
    (hsl : SliceAt code base (emitScanToTmp base src donePC errPC))
    (st : VMStacks) (v : Val) (rest : List Bool)
    (hsrc : st.get src = v.bits ++ rest) (htmp : st.tmp = []) (hcnt : st.cnt = []) :
    Exists fun k => k <= 5 * v.size + 2 /\
      vmRun code k { pc := base, stacks := st, halted := none } =
        { pc := donePC, stacks := { (st.set src rest) with tmp := v.bits.reverse, cnt := [] }, halted := none } := by
  have hscan : forall (u : Val) (st0 : VMStacks) (r0 t0 c0 : List Bool),
      st0.get src = u.bits ++ r0 -> st0.tmp = t0 -> st0.cnt = true :: c0 ->
      Exists fun k => k <= 5 * u.size /\
        vmRun code k { pc := base + 1, stacks := st0, halted := none } =
          { pc := base + 1,
            stacks := { (st0.set src r0) with tmp := u.bits.reverse ++ t0, cnt := c0 },
            halted := none } := by
    intro u; induction u with
    | nil =>
      intro st0 r0 t0 c0 hs ht hc
      have hg1 := hsl.get (i := 1) (by change 1 < 7; decide)
      have hg2 := hsl.get (i := 2) (by change 2 < 7; decide)
      have hg3 := hsl.get (i := 3) (by change 3 < 7; decide)
      refine Exists.intro 3 (And.intro (by decide) ?_)
      have hs' : (st0.set .cnt c0).get src = false :: r0 := by rw [VMStacks.get_set_other _ hs2, hs]; rfl
      have ht' : ((st0.set .cnt c0).set src r0).get .tmp = t0 := by
        rw [VMStacks.get_set_other _ (fun e => hs1 e.symm)]; exact ht
      rw [vmRun_succ, vmStep_popTrue hg1 hc]
      rw [vmRun_succ, vmStep_popFalse hg2 hs']
      rw [vmRun_one, vmStep_push hg3, ht']
      congr 1; refine VMStacks.ext (fun k => ?_)
      cases src <;> cases k <;> first | rfl | exact False.elim (hs1 rfl) | exact False.elim (hs2 rfl)
    | pair a b iha ihb =>
      intro st0 r0 t0 c0 hs ht hc
      have hg1 := hsl.get (i := 1) (by change 1 < 7; decide); have hg2 := hsl.get (i := 2) (by change 2 < 7; decide)
      have hg4 := hsl.get (i := 4) (by change 4 < 7; decide); have hg5 := hsl.get (i := 5) (by change 5 < 7; decide)
      have hg6 := hsl.get (i := 6) (by change 6 < 7; decide)
      let st1 : VMStacks :=
        { (st0.set src (a.bits ++ (b.bits ++ r0))) with tmp := true :: t0, cnt := true :: true :: c0 }
      have h5 : vmRun code 5 { pc := base + 1, stacks := st0, halted := none } =
          { pc := base + 1, stacks := st1, halted := none } := by
        have hs' : (st0.set .cnt c0).get src = true :: (a.bits ++ (b.bits ++ r0)) := by
          rw [VMStacks.get_set_other _ hs2, hs]; simp only [Val.bits, List.cons_append, List.append_assoc]
        have ht' : ((st0.set .cnt c0).set src (a.bits ++ (b.bits ++ r0))).get .tmp = t0 := by
          rw [VMStacks.get_set_other _ (fun e => hs1 e.symm)]; exact ht
        have hc1 : (((st0.set .cnt c0).set src (a.bits ++ (b.bits ++ r0))).set .tmp (true :: t0)).get .cnt = c0 := by
          change ((st0.set .cnt c0).set src (a.bits ++ (b.bits ++ r0))).get .cnt = c0
          rw [VMStacks.get_set_other _ (fun e => hs2 e.symm), VMStacks.get_set_same]
        rw [vmRun_succ, vmStep_popTrue hg1 hc]
        rw [vmRun_succ, vmStep_popTrue hg2 hs']
        rw [vmRun_succ, vmStep_push hg4, ht']
        rw [vmRun_succ, vmStep_push hg5, hc1]
        rw [vmRun_one, vmStep_push hg6, VMStacks.get_set_same]
        congr 1; refine VMStacks.ext (fun k => ?_)
        cases src <;> cases k <;> first | rfl | exact False.elim (hs1 rfl) | exact False.elim (hs2 rfl)
      have hsrc1 : st1.get src = a.bits ++ (b.bits ++ r0) := by
        cases src <;> first | rfl | exact False.elim (hs1 rfl) | exact False.elim (hs2 rfl)
      match iha st1 (b.bits ++ r0) (true :: t0) (true :: c0) hsrc1 rfl rfl with
      | Exists.intro ka (And.intro hka hra) =>
        let st2 : VMStacks :=
          { (st1.set src (b.bits ++ r0)) with tmp := a.bits.reverse ++ true :: t0, cnt := true :: c0 }
        have hsrc2 : st2.get src = b.bits ++ r0 := by
          cases src <;> first | rfl | exact False.elim (hs1 rfl) | exact False.elim (hs2 rfl)
        match ihb st2 r0 (a.bits.reverse ++ true :: t0) c0 hsrc2 rfl rfl with
        | Exists.intro kb (And.intro hkb hrb) =>
          refine Exists.intro (5 + ka + kb) (And.intro ?_ ?_)
          . simp only [Val.size, Nat.mul_add, Nat.mul_one]
            rw [Nat.add_comm (5 * a.size + 5 * b.size) 5, <- Nat.add_assoc]
            exact Nat.add_le_add (Nat.add_le_add_left hka 5) hkb
          . rw [vmRun_add code (5 + ka) kb, vmRun_add code 5 ka, h5, hra, hrb]
            congr 1; refine VMStacks.ext (fun k => ?_)
            cases src <;> cases k <;> first
              | rfl | exact False.elim (hs1 rfl) | exact False.elim (hs2 rfl)
              | (dsimp only [st2, st1, VMStacks.get, VMStacks.set]
                 simp only [Val.bits, List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append])
  have hg0 := hsl.get (i := 0) (by change 0 < 7; decide); rw [Nat.add_zero] at hg0
  have hg1 := hsl.get (i := 1) (by change 1 < 7; decide)
  have hinit : vmRun code 1 { pc := base, stacks := st, halted := none } =
      { pc := base + 1, stacks := { st with cnt := [true] }, halted := none } := by
    rw [vmRun_one, vmStep_push hg0]; have hc : st.get .cnt = [] := hcnt; rw [hc]; rfl
  have hsrc0 : ({ st with cnt := [true] } : VMStacks).get src = v.bits ++ rest := by
    cases src <;> first | exact hsrc | exact False.elim (hs2 rfl)
  match hscan v { st with cnt := [true] } rest [] [] hsrc0 htmp rfl with
  | Exists.intro ks (And.intro hks hrs) =>
    refine Exists.intro (1 + ks + 1) (And.intro ?_ ?_)
    . rw [Nat.add_comm 1 ks, Nat.add_assoc]; exact Nat.add_le_add_right hks 2
    . rw [vmRun_add code (1 + ks) 1, vmRun_add code 1 ks, hinit, hrs]
      rw [vmRun_one, vmStep_popEmpty hg1 rfl]
      congr 1; refine VMStacks.ext (fun k => ?_)
      cases src <;> cases k <;> first
        | rfl | exact False.elim (hs1 rfl) | exact False.elim (hs2 rfl)
        | (dsimp only [VMStacks.get, VMStacks.set]; rw [List.append_nil])

private theorem emitDrop_spec {code : List BinInstr} {base exitPC : Nat} {src : StackId}
    (hs2 : Not (src = .cnt)) (hsl : SliceAt code base (emitDrop base src exitPC))
    (st : VMStacks) (v : Val) (rest : List Bool) (hsrc : st.get src = v.bits ++ rest) (hcnt : st.cnt = []) :
    Exists fun k => k <= dropCost v /\
      vmRun code k { pc := base, stacks := st, halted := none } =
        { pc := exitPC, stacks := st.set src rest, halted := none } := by
  have hscan : forall (u : Val) (st0 : VMStacks) (r0 c0 : List Bool),
      st0.get src = u.bits ++ r0 -> st0.cnt = true :: c0 ->
      Exists fun k => k <= 4 * u.size /\
        vmRun code k { pc := base + 1, stacks := st0, halted := none } =
          { pc := base + 1, stacks := { (st0.set src r0) with cnt := c0 }, halted := none } := by
    intro u; induction u with
    | nil =>
      intro st0 r0 c0 hs hc
      have hg1 := hsl.get (i := 1) (by change 1 < 6; decide); have hg2 := hsl.get (i := 2) (by change 2 < 6; decide)
      refine Exists.intro 2 (And.intro (by decide) ?_)
      have hs' : (st0.set .cnt c0).get src = false :: r0 := by rw [VMStacks.get_set_other _ hs2, hs]; rfl
      rw [vmRun_succ, vmStep_popTrue hg1 hc]
      rw [vmRun_one, vmStep_popFalse hg2 hs']
      congr 1; refine VMStacks.ext (fun k => ?_)
      cases src <;> cases k <;> first | rfl | exact False.elim (hs2 rfl)
    | pair a b iha ihb =>
      intro st0 r0 c0 hs hc
      have hg1 := hsl.get (i := 1) (by change 1 < 6; decide); have hg2 := hsl.get (i := 2) (by change 2 < 6; decide)
      have hg3 := hsl.get (i := 3) (by change 3 < 6; decide); have hg4 := hsl.get (i := 4) (by change 4 < 6; decide)
      let st1 : VMStacks := { (st0.set src (a.bits ++ (b.bits ++ r0))) with cnt := true :: true :: c0 }
      have h4 : vmRun code 4 { pc := base + 1, stacks := st0, halted := none } =
          { pc := base + 1, stacks := st1, halted := none } := by
        have hs' : (st0.set .cnt c0).get src = true :: (a.bits ++ (b.bits ++ r0)) := by
          rw [VMStacks.get_set_other _ hs2, hs]; simp only [Val.bits, List.cons_append, List.append_assoc]
        have hc1 : ((st0.set .cnt c0).set src (a.bits ++ (b.bits ++ r0))).get .cnt = c0 := by
          rw [VMStacks.get_set_other _ (fun e => hs2 e.symm), VMStacks.get_set_same]
        rw [vmRun_succ, vmStep_popTrue hg1 hc]
        rw [vmRun_succ, vmStep_popTrue hg2 hs']
        rw [vmRun_succ, vmStep_push hg3, hc1]
        rw [vmRun_one, vmStep_push hg4, VMStacks.get_set_same]
        congr 1; refine VMStacks.ext (fun k => ?_)
        cases src <;> cases k <;> first | rfl | exact False.elim (hs2 rfl)
      have hs1 : st1.get src = a.bits ++ (b.bits ++ r0) := by cases src <;> first | rfl | exact False.elim (hs2 rfl)
      match iha st1 (b.bits ++ r0) (true :: c0) hs1 rfl with
      | Exists.intro ka (And.intro hka hra) =>
        let st2 : VMStacks := { (st1.set src (b.bits ++ r0)) with cnt := true :: c0 }
        have hs2' : st2.get src = b.bits ++ r0 := by cases src <;> first | rfl | exact False.elim (hs2 rfl)
        match ihb st2 r0 c0 hs2' rfl with
        | Exists.intro kb (And.intro hkb hrb) =>
          refine Exists.intro (4 + ka + kb) (And.intro ?_ ?_)
          . simp only [Val.size, Nat.mul_add, Nat.mul_one]
            rw [Nat.add_comm (4 * a.size + 4 * b.size) 4, <- Nat.add_assoc]
            exact Nat.add_le_add (Nat.add_le_add_left hka 4) hkb
          . rw [vmRun_add code (4 + ka) kb, vmRun_add code 4 ka, h4, hra, hrb]
            congr 1; refine VMStacks.ext (fun k => ?_)
            cases src <;> cases k <;> first | rfl | exact False.elim (hs2 rfl)
  have hg0 := hsl.get (i := 0) (by change 0 < 6; decide); rw [Nat.add_zero] at hg0
  have hg1 := hsl.get (i := 1) (by change 1 < 6; decide)
  have hinit : vmRun code 1 { pc := base, stacks := st, halted := none } =
      { pc := base + 1, stacks := { st with cnt := [true] }, halted := none } := by
    rw [vmRun_one, vmStep_push hg0]; have hc : st.get .cnt = [] := hcnt; rw [hc]; rfl
  have hsrc0 : ({ st with cnt := [true] } : VMStacks).get src = v.bits ++ rest := by
    cases src <;> first | exact hsrc | exact False.elim (hs2 rfl)
  match hscan v { st with cnt := [true] } rest [] hsrc0 rfl with
  | Exists.intro ks (And.intro hks hrs) =>
    refine Exists.intro (1 + ks + 1) (And.intro ?_ ?_)
    . unfold dropCost; rw [Nat.add_comm 1 ks, Nat.add_assoc]; exact Nat.add_le_add_right hks 2
    . rw [vmRun_add code (1 + ks) 1, vmRun_add code 1 ks, hinit, hrs]
      rw [vmRun_one, vmStep_popEmpty hg1 rfl]
      congr 1; refine VMStacks.ext (fun k => ?_)
      cases src <;> cases k <;> first | rfl | exact hcnt.symm | exact False.elim (hs2 rfl)

private theorem emitMove_spec {code : List BinInstr} {base exitPC : Nat} {src dst : StackId}
    (hs1 : Not (src = .tmp)) (hs2 : Not (src = .cnt)) (hd1 : Not (dst = .tmp))
    (hd2 : Not (dst = .cnt)) (hsd : Not (src = dst))
    (hsl : SliceAt code base (emitMove base src dst exitPC))
    (st : VMStacks) (v : Val) (rest : List Bool)
    (hsrc : st.get src = v.bits ++ rest) (htmp : st.tmp = []) (hcnt : st.cnt = []) :
    Exists fun k => k <= moveCost v /\
      vmRun code k { pc := base, stacks := st, halted := none } =
        { pc := exitPC, stacks := (st.set src rest).set dst (v.bits ++ st.get dst), halted := none } := by
  have hsp := hsl.split (n := 7) rfl
  match emitScanToTmp_spec hs1 hs2 hsp.1 st v rest hsrc htmp hcnt with
  | Exists.intro ks (And.intro hks hrs) =>
    have hrev : forall (bs : List Bool) (st0 : VMStacks), st0.tmp = bs ->
        vmRun code (2 * bs.length + 1) { pc := base + 7, stacks := st0, halted := none } =
          { pc := exitPC, stacks := { (st0.set dst (bs.reverse ++ st0.get dst)) with tmp := [] }, halted := none } := by
      intro bs; induction bs with
      | nil =>
        intro st0 ht
        have hg0 := hsp.2.get (i := 0) (by change 0 < 4; decide); rw [Nat.add_zero] at hg0
        change vmRun code 1 { pc := base + 7, stacks := st0, halted := none } = _
        rw [vmRun_one, vmStep_popEmpty hg0 ht]
        congr 1; refine VMStacks.ext (fun k => ?_)
        cases dst <;> cases k <;> first | rfl | exact ht | exact False.elim (hd1 rfl)
      | cons bit bs' ih =>
        intro st0 ht
        have hg0 := hsp.2.get (i := 0) (by change 0 < 4; decide); rw [Nat.add_zero] at hg0
        have hg1 := hsp.2.get (i := 1) (by change 1 < 4; decide)
        have hg2 := hsp.2.get (i := 2) (by change 2 < 4; decide)
        let st1 : VMStacks := { (st0.set dst (bit :: st0.get dst)) with tmp := bs' }
        have h2 : vmRun code 2 { pc := base + 7, stacks := st0, halted := none } =
            { pc := base + 7, stacks := st1, halted := none } := by
          cases bit with
          | false =>
            rw [vmRun_succ, vmStep_popFalse hg0 ht]
            rw [vmRun_one, vmStep_push hg1, VMStacks.get_set_other _ hd1]
            congr 1; refine VMStacks.ext (fun k => ?_)
            cases dst <;> cases k <;> first | rfl | exact False.elim (hd1 rfl)
          | true =>
            rw [vmRun_succ, vmStep_popTrue hg0 ht]
            rw [vmRun_one, vmStep_push hg2, VMStacks.get_set_other _ hd1]
            congr 1; refine VMStacks.ext (fun k => ?_)
            cases dst <;> cases k <;> first | rfl | exact False.elim (hd1 rfl)
        have hsum : 2 + (2 * bs'.length + 1) = 2 * (bit :: bs').length + 1 := by
          simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
          rw [Nat.add_comm 2 (2 * bs'.length + 1), Nat.add_assoc (2 * bs'.length) 1 2,
            Nat.add_comm 1 2, <- Nat.add_assoc (2 * bs'.length) 2 1]
        rw [<- hsum, vmRun_add code 2 (2 * bs'.length + 1), h2, ih st1 rfl]
        congr 1; refine VMStacks.ext (fun k => ?_)
        cases dst <;> cases k <;> first
          | rfl | exact False.elim (hd1 rfl)
          | (dsimp only [st1, VMStacks.get, VMStacks.set]
             simp only [List.reverse_cons, List.append_assoc, List.singleton_append])
    let stMid : VMStacks := { (st.set src rest) with tmp := v.bits.reverse, cnt := [] }
    have hrv := hrev v.bits.reverse stMid rfl
    refine Exists.intro (ks + (2 * v.bits.reverse.length + 1)) (And.intro ?_ ?_)
    . unfold moveCost; rw [List.length_reverse, Val.bits_length]
      have h52 : 5 * v.size + 2 + (2 * v.size + 1) = 7 * v.size + 3 := by
        have hmul : 5 * v.size + 2 * v.size = 7 * v.size := (Nat.add_mul 5 2 v.size).symm
        rw [<- hmul, Nat.add_assoc (5 * v.size) 2 (2 * v.size + 1), Nat.add_comm 2 (2 * v.size + 1),
          <- Nat.add_assoc (5 * v.size) (2 * v.size + 1) 2, <- Nat.add_assoc (5 * v.size) (2 * v.size) 1,
          Nat.add_assoc (5 * v.size + 2 * v.size) 1 2]
      rw [<- h52]; exact Nat.add_le_add_right hks _
    . rw [vmRun_add code ks _, hrs, hrv]
      congr 1; refine VMStacks.ext (fun k => ?_)
      cases src <;> cases dst <;> cases k <;> first
        | rfl | exact htmp.symm | exact hcnt.symm
        | exact False.elim (hs1 rfl) | exact False.elim (hs2 rfl)
        | exact False.elim (hd1 rfl) | exact False.elim (hd2 rfl) | exact False.elim (hsd rfl)
        | (dsimp only [stMid, VMStacks.get, VMStacks.set]; rw [List.reverse_reverse])

private theorem emitCopy_spec {code : List BinInstr} {base exitPC : Nat} {src dst : StackId}
    (hs1 : Not (src = .tmp)) (hs2 : Not (src = .cnt)) (hd1 : Not (dst = .tmp))
    (hd2 : Not (dst = .cnt)) (hsd : Not (src = dst))
    (hsl : SliceAt code base (emitCopy base src dst exitPC))
    (st : VMStacks) (v : Val) (rest : List Bool)
    (hsrc : st.get src = v.bits ++ rest) (htmp : st.tmp = []) (hcnt : st.cnt = []) :
    Exists fun k => k <= copyCost v /\
      vmRun code k { pc := base, stacks := st, halted := none } =
        { pc := exitPC, stacks := st.set dst (v.bits ++ st.get dst), halted := none } := by
  have hsp := hsl.split (n := 7) rfl
  match emitScanToTmp_spec hs1 hs2 hsp.1 st v rest hsrc htmp hcnt with
  | Exists.intro ks (And.intro hks hrs) =>
    have hrev : forall (bs : List Bool) (st0 : VMStacks), st0.tmp = bs ->
        vmRun code (3 * bs.length + 1) { pc := base + 7, stacks := st0, halted := none } =
          { pc := exitPC,
            stacks :=
              { ((st0.set src (bs.reverse ++ st0.get src)).set dst (bs.reverse ++ st0.get dst)) with tmp := [] },
            halted := none } := by
      intro bs; induction bs with
      | nil =>
        intro st0 ht
        have hg0 := hsp.2.get (i := 0) (by change 0 < 6; decide); rw [Nat.add_zero] at hg0
        change vmRun code 1 { pc := base + 7, stacks := st0, halted := none } = _
        rw [vmRun_one, vmStep_popEmpty hg0 ht]
        congr 1; refine VMStacks.ext (fun k => ?_)
        cases src <;> cases dst <;> cases k <;> first
          | rfl | exact ht | exact False.elim (hs1 rfl) | exact False.elim (hd1 rfl) | exact False.elim (hsd rfl)
      | cons bit bs' ih =>
        intro st0 ht
        have hg0 := hsp.2.get (i := 0) (by change 0 < 6; decide); rw [Nat.add_zero] at hg0
        have hg1 := hsp.2.get (i := 1) (by change 1 < 6; decide)
        have hg2 := hsp.2.get (i := 2) (by change 2 < 6; decide)
        have hg3 := hsp.2.get (i := 3) (by change 3 < 6; decide)
        have hg4 := hsp.2.get (i := 4) (by change 4 < 6; decide)
        let st1 : VMStacks := { ((st0.set src (bit :: st0.get src)).set dst (bit :: st0.get dst)) with tmp := bs' }
        have h3 : vmRun code 3 { pc := base + 7, stacks := st0, halted := none } =
            { pc := base + 7, stacks := st1, halted := none } := by
          cases bit with
          | false =>
            rw [vmRun_succ, vmStep_popFalse hg0 ht]
            rw [vmRun_succ, vmStep_push hg1, VMStacks.get_set_other _ hs1]
            rw [vmRun_one, vmStep_push hg2,
              VMStacks.get_set_other _ (fun e => hsd e.symm), VMStacks.get_set_other _ hd1]
            congr 1; refine VMStacks.ext (fun k => ?_)
            cases src <;> cases dst <;> cases k <;> first
              | rfl | exact False.elim (hs1 rfl) | exact False.elim (hd1 rfl) | exact False.elim (hsd rfl)
          | true =>
            rw [vmRun_succ, vmStep_popTrue hg0 ht]
            rw [vmRun_succ, vmStep_push hg3, VMStacks.get_set_other _ hs1]
            rw [vmRun_one, vmStep_push hg4,
              VMStacks.get_set_other _ (fun e => hsd e.symm), VMStacks.get_set_other _ hd1]
            congr 1; refine VMStacks.ext (fun k => ?_)
            cases src <;> cases dst <;> cases k <;> first
              | rfl | exact False.elim (hs1 rfl) | exact False.elim (hd1 rfl) | exact False.elim (hsd rfl)
        have hsum : 3 + (3 * bs'.length + 1) = 3 * (bit :: bs').length + 1 := by
          simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
          rw [Nat.add_comm 3 (3 * bs'.length + 1), Nat.add_assoc (3 * bs'.length) 1 3,
            Nat.add_comm 1 3, <- Nat.add_assoc (3 * bs'.length) 3 1]
        rw [<- hsum, vmRun_add code 3 (3 * bs'.length + 1), h3, ih st1 rfl]
        congr 1; refine VMStacks.ext (fun k => ?_)
        cases src <;> cases dst <;> cases k <;> first
          | rfl | exact False.elim (hs1 rfl) | exact False.elim (hd1 rfl) | exact False.elim (hsd rfl)
          | (dsimp only [st1, VMStacks.get, VMStacks.set]
             simp only [List.reverse_cons, List.append_assoc, List.singleton_append])
    let stMid : VMStacks := { (st.set src rest) with tmp := v.bits.reverse, cnt := [] }
    have hrv := hrev v.bits.reverse stMid rfl
    refine Exists.intro (ks + (3 * v.bits.reverse.length + 1)) (And.intro ?_ ?_)
    . unfold copyCost; rw [List.length_reverse, Val.bits_length]
      have h53 : 5 * v.size + 2 + (3 * v.size + 1) = 8 * v.size + 3 := by
        have hmul : 5 * v.size + 3 * v.size = 8 * v.size := (Nat.add_mul 5 3 v.size).symm
        rw [<- hmul, Nat.add_assoc (5 * v.size) 2 (3 * v.size + 1), Nat.add_comm 2 (3 * v.size + 1),
          <- Nat.add_assoc (5 * v.size) (3 * v.size + 1) 2, <- Nat.add_assoc (5 * v.size) (3 * v.size) 1,
          Nat.add_assoc (5 * v.size + 3 * v.size) 1 2]
      rw [<- h53]; exact Nat.add_le_add_right hks _
    . rw [vmRun_add code ks _, hrs, hrv]
      congr 1; refine VMStacks.ext (fun k => ?_)
      cases src <;> cases dst <;> cases k <;> first
        | rfl | exact htmp.symm | exact hcnt.symm
        | exact False.elim (hs1 rfl) | exact False.elim (hs2 rfl)
        | exact False.elim (hd1 rfl) | exact False.elim (hd2 rfl) | exact False.elim (hsd rfl)
        | (dsimp only [stMid, VMStacks.get, VMStacks.set]; rw [List.reverse_reverse, <- hsrc]; rfl)
        | (dsimp only [stMid, VMStacks.get, VMStacks.set]; rw [List.reverse_reverse])

private theorem emitVar_spec {code : List BinInstr} :
    forall (idx base exitPC : Nat) (env : List Val) (hi : idx < env.length)
      (st : VMStacks) (envTail : List Bool),
      SliceAt code base (emitVar base idx exitPC) ->
      st.env = encValStack env ++ envTail -> st.tmp = [] -> st.cnt = [] ->
      Exists fun k => k <= varCost env idx /\
        vmRun code k { pc := base, stacks := st, halted := none } =
          { pc := exitPC, stacks := { st with val := (env[idx]'hi).bits ++ st.val }, halted := none }
  | 0, base, exitPC, v :: vs, _, st, envTail, hsl, henv, htmp, hcnt =>
    emitCopy_spec (src := .env) (dst := .val) (fun h => nomatch h) (fun h => nomatch h)
      (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) hsl st v (encValStack vs ++ envTail)
      (by change st.env = _; rw [henv]; exact List.append_assoc v.bits (encValStack vs) envTail) htmp hcnt
  | 0, _, _, [], hi, _, _, _, _, _, _ => False.elim (Nat.not_lt_zero 0 hi)
  | _ + 1, _, _, [], hi, _, _, _, _, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | k + 1, base, exitPC, v :: vs, hi, st, envTail, hsl, henv, htmp, hcnt => by
    unfold emitVar at hsl
    have h1 := hsl.split (n := 11) rfl
    have h2 := h1.2.split (n := 13 + 22 * k) (emitVar_length (base + 11) k _)
    match emitMove_spec (src := .env) (dst := .hold) (fun h => nomatch h) (fun h => nomatch h)
        (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) h1.1 st v (encValStack vs ++ envTail)
        (by change st.env = _; rw [henv]; exact List.append_assoc v.bits (encValStack vs) envTail) htmp hcnt with
    | Exists.intro k1 (And.intro hk1 hr1) =>
      let st1 : VMStacks := { st with env := encValStack vs ++ envTail, hold := v.bits ++ st.hold }
      match emitVar_spec k (base + 11) (base + 11 + (13 + 22 * k)) vs (Nat.lt_of_succ_lt_succ hi)
          st1 envTail h2.1 rfl htmp hcnt with
      | Exists.intro k2 (And.intro hk2 hr2) =>
        let st2 : VMStacks := { st1 with val := (vs[k]'(Nat.lt_of_succ_lt_succ hi)).bits ++ st.val }
        match emitMove_spec (src := .hold) (dst := .env) (fun h => nomatch h) (fun h => nomatch h)
            (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) h2.2 st2 v st.hold rfl htmp hcnt with
        | Exists.intro k3 (And.intro hk3 hr3) =>
          refine Exists.intro (k1 + k2 + k3) (And.intro (Nat.add_le_add (Nat.add_le_add hk1 hk2) hk3) ?_)
          have hr1' : vmRun code k1 { pc := base, stacks := st, halted := none } =
              { pc := base + 11, stacks := st1, halted := none } := hr1
          rw [vmRun_add code (k1 + k2) k3, vmRun_add code k1 k2, hr1', hr2, hr3]
          congr 1; refine VMStacks.ext (fun j => ?_)
          cases j <;> try rfl
          change v.bits ++ (encValStack vs ++ envTail) = st.env
          rw [henv]; exact (List.append_assoc v.bits (encValStack vs) envTail).symm

private theorem emitPushRetTag_spec {code : List BinInstr} {base retId fnPC : Nat}
    (hsl : SliceAt code base (emitPushRetTag base retId fnPC)) (st : VMStacks) :
    vmRun code (retId + 1) { pc := base, stacks := st, halted := none } =
      { pc := fnPC, stacks := { st with ret := List.replicate retId true ++ false :: st.ret }, halted := none } := by
  have hgt : forall (k pos : Nat) (st0 : VMStacks),
      SliceAt code pos (emitPushTrue fnPC pos k) ->
      vmRun code (k + 1) { pc := pos, stacks := st0, halted := none } =
        { pc := fnPC, stacks := { st0 with ret := List.replicate (k + 1) true ++ st0.ret }, halted := none } := by
    intro k; induction k with
    | zero =>
      intro pos st0 h
      have hg := h.get (i := 0) (Nat.zero_lt_succ 0); rw [Nat.add_zero] at hg
      rw [vmRun_one, vmStep_push hg]; rfl
    | succ k' ih =>
      intro pos st0 h
      have hg : code[pos]? = some (.push .ret true (pos + 1)) := by
        have h0 := h.get (i := 0) (by unfold emitPushTrue; exact Nat.zero_lt_succ _)
        rw [Nat.add_zero] at h0; exact h0
      have htail : SliceAt code (pos + 1) (emitPushTrue fnPC (pos + 1) k') := fun i hi => by
        have h1 := h.get (i := i + 1) (Nat.succ_lt_succ hi); rw [Nat.add_assoc, Nat.add_comm 1 i]; exact h1
      have h1 : vmRun code 1 { pc := pos, stacks := st0, halted := none } =
          { pc := pos + 1, stacks := { st0 with ret := true :: st0.ret }, halted := none } := by
        rw [vmRun_one, vmStep_push hg]; rfl
      have hsum : 1 + (k' + 1) = k' + 1 + 1 := Nat.add_comm 1 (k' + 1)
      rw [<- hsum, vmRun_add code 1 (k' + 1), h1, ih (pos + 1) _ htail]
      congr 1; refine VMStacks.ext (fun j => ?_); cases j <;> try rfl
      dsimp only [VMStacks.get]
      have hrep : forall m, List.replicate m true ++ [true] = List.replicate (m + 1) true := by
        intro m; induction m with | zero => rfl | succ m' ihm => simp only [List.replicate_succ, List.cons_append, ihm]
      rw [<- List.singleton_append, <- List.append_assoc, hrep, hsum]
  cases retId with
  | zero =>
    have hg := hsl.get (i := 0) (Nat.zero_lt_succ 0); rw [Nat.add_zero] at hg
    rw [vmRun_one, vmStep_push hg]; rfl
  | succ k =>
    have hg : code[base]? = some (.push .ret false (base + 1)) := by
      have h0 := hsl.get (i := 0) (by unfold emitPushRetTag; exact Nat.zero_lt_succ _)
      rw [Nat.add_zero] at h0; exact h0
    have htail : SliceAt code (base + 1) (emitPushTrue fnPC (base + 1) k) := fun i hi => by
      have h1 := hsl.get (i := i + 1) (Nat.succ_lt_succ hi); rw [Nat.add_assoc, Nat.add_comm 1 i]; exact h1
    have h1 : vmRun code 1 { pc := base, stacks := st, halted := none } =
        { pc := base + 1, stacks := { st with ret := false :: st.ret }, halted := none } := by
      rw [vmRun_one, vmStep_push hg]; rfl
    have hsum : 1 + (k + 1) = k + 1 + 1 := Nat.add_comm 1 (k + 1)
    rw [<- hsum, vmRun_add code 1 (k + 1), h1, hgt k (base + 1) _ htail]

private theorem emitRetDispatch_spec {code : List BinInstr} :
    forall (targets : List Nat) (retBase r : Nat) (hr : r < targets.length) (st : VMStacks) (retRest : List Bool),
      SliceAt code retBase (emitRetDispatch retBase targets) ->
      st.ret = List.replicate r true ++ false :: retRest ->
      vmRun code (r + 1) { pc := retBase, stacks := st, halted := none } =
        { pc := targets[r]'hr, stacks := { st with ret := retRest }, halted := none }
  | [], _, r, hr, _, _, _, _ => False.elim (Nat.not_lt_zero r hr)
  | tgt :: rest, pos, r, hr, st, retRest, hs, hret => by
    have hg : code[pos]? = some (.popBranch .ret (pos + rest.length + 1) tgt (pos + 1)) := by
      have h0 := hs.get (i := 0) (by unfold emitRetDispatch; exact Nat.zero_lt_succ _)
      rw [Nat.add_zero] at h0; exact h0
    cases r with
    | zero =>
      rw [vmRun_one, vmStep_popFalse hg hret]; rfl
    | succ r' =>
      have h1 : vmRun code 1 { pc := pos, stacks := st, halted := none } =
          { pc := pos + 1,
            stacks := { st with ret := List.replicate r' true ++ false :: retRest },
            halted := none } := by
        rw [vmRun_one, vmStep_popTrue hg hret]; rfl
      have htail : SliceAt code (pos + 1) (emitRetDispatch (pos + 1) rest) := fun i hi => by
        have h0 := hs.get (i := i + 1) (Nat.succ_lt_succ hi); rw [Nat.add_assoc, Nat.add_comm 1 i]; exact h0
      have hsum : 1 + (r' + 1) = r' + 1 + 1 := Nat.add_comm 1 (r' + 1)
      rw [<- hsum, vmRun_add code 1 (r' + 1), h1,
        emitRetDispatch_spec rest (pos + 1) r' (Nat.lt_of_succ_lt_succ hr) _ retRest htail rfl]; rfl

private def TargetSliceAt (allTargets : List Nat) (nextRet : Nat) (sub : List Nat) : Prop :=
  forall (i : Nat) (hi : i < sub.length), allTargets[nextRet + i]? = some (sub[i]'hi)

private theorem TargetSliceAt.split {allTargets s1 s2 : List Nat} {base n : Nat}
    (h : TargetSliceAt allTargets base (s1 ++ s2)) (hn : s1.length = n) :
    TargetSliceAt allTargets base s1 /\ TargetSliceAt allTargets (base + n) s2 := by
  subst hn
  refine And.intro (fun i hi => ?_) (fun i hi => ?_)
  . have h1 := h i (Nat.lt_of_lt_of_le hi (by rw [List.length_append]; exact Nat.le_add_right _ _))
    simp only [List.getElem_append_left hi] at h1; exact h1
  . have h1 := h (s1.length + i) (by rw [List.length_append]; exact Nat.add_lt_add_left hi _)
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
    rw [Nat.add_assoc]; exact h1

private theorem emitExpr_sound {prog : List FExpr} {code : List BinInstr} {fnEntries : Nat -> Nat}
    {retBase : Nat} {allTargets : List Nat}
    (hlenTargets : allTargets.length = progRetTags prog)
    (hretDisp : SliceAt code retBase (emitRetDispatch retBase allTargets))
    (hfnSlice : forall fn (hfn : fn < prog.length),
      Exists fun nextRet : Nat =>
        SliceAt code (fnEntries fn) (emitExpr (fnEntries fn) fnEntries nextRet retBase (prog[fn]'hfn)).1 /\
        TargetSliceAt allTargets nextRet (emitExpr (fnEntries fn) fnEntries nextRet retBase (prog[fn]'hfn)).2) :
    forall {env : List Val} {e : FExpr} {res : Val} {cost : Nat},
      FExec prog env e res cost ->
      forall (base nextRet exitPC : Nat) (st : VMStacks) (envTail : List Bool),
        SliceAt code base (emitExpr base fnEntries nextRet exitPC e).1 ->
        TargetSliceAt allTargets nextRet (emitExpr base fnEntries nextRet exitPC e).2 ->
        st.env = encValStack env ++ envTail -> st.tmp = [] -> st.cnt = [] ->
        Exists fun k => k <= cost /\
          vmRun code k { pc := base, stacks := st, halted := none } =
            { pc := exitPC, stacks := { st with val := res.bits ++ st.val }, halted := none } := by
  intro env e res cost hex
  induction hex with
  | nil =>
    intro base _ exitPC st _ hsl _ _ _ _
    have hg := hsl.get (i := 0) (Nat.zero_lt_succ 0); rw [Nat.add_zero] at hg
    refine Exists.intro 1 (And.intro (Nat.le_refl 1) ?_)
    rw [vmRun_one, vmStep_push hg]; rfl
  | @pair env a b va vb ca cb _ _ ihb iha =>
    intro base nextRet exitPC st envTail hsl hts henv htmp hcnt
    dsimp only [emitExpr] at hsl hts
    let pcA := base + (exprLayout b nextRet).1
    let rA := nextRet + (exprLayout b nextRet).2
    let pcP := pcA + (exprLayout a rA).1
    have hlb := emitExpr_layout fnEntries b base nextRet pcA
    have hla := emitExpr_layout fnEntries a pcA rA pcP
    have hs1 := hsl.split hlb.1; have hs2 := hs1.2.split hla.1
    have ht := hts.split hlb.2
    match ihb base nextRet pcA st envTail hs1.1 ht.1 henv htmp hcnt with
    | Exists.intro kb (And.intro hkb hrb) =>
      match iha pcA rA pcP { st with val := vb.bits ++ st.val } envTail hs2.1 ht.2 henv htmp hcnt with
      | Exists.intro ka (And.intro hka hra) =>
        have hg := hs2.2.get (i := 0) (Nat.zero_lt_succ 0); rw [Nat.add_zero] at hg
        refine Exists.intro (kb + ka + 1) (And.intro (Nat.add_le_add_right (Nat.add_le_add hkb hka) 1) ?_)
        rw [vmRun_add code (kb + ka) 1, vmRun_add code kb ka, hrb, hra, vmRun_one, vmStep_push hg]
        dsimp only [VMStacks.get, VMStacks.set, Val.bits]
        simp only [List.cons_append, List.append_assoc]
  | var hi =>
    intro base _ exitPC st envTail hsl _ henv htmp hcnt
    exact emitVar_spec _ base exitPC _ hi st envTail hsl henv htmp hcnt
  | @letE env rhs body v res c1 c2 _ _ ih1 ih2 =>
    intro base nextRet exitPC st envTail hsl hts henv htmp hcnt
    dsimp only [emitExpr] at hsl hts
    let pcM := base + (exprLayout rhs nextRet).1
    let pcB := pcM + 11
    let rB := nextRet + (exprLayout rhs nextRet).2
    let pcD := pcB + (exprLayout body rB).1
    have hlr := emitExpr_layout fnEntries rhs base nextRet pcM
    have hlb := emitExpr_layout fnEntries body pcB rB pcD
    have hs1 := hsl.split hlr.1; have hs2 := hs1.2.split (n := 11) rfl; have hs3 := hs2.2.split hlb.1
    have ht := hts.split hlr.2
    match ih1 base nextRet pcM st envTail hs1.1 ht.1 henv htmp hcnt with
    | Exists.intro k1 (And.intro hk1 hr1) =>
      match emitMove_spec (src := .val) (dst := .env) (fun h => nomatch h) (fun h => nomatch h)
          (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
          hs2.1 { st with val := v.bits ++ st.val } v st.val rfl htmp hcnt with
      | Exists.intro km (And.intro hkm hrm) =>
        let st2 : VMStacks := { st with env := v.bits ++ st.env }
        match ih2 pcB rB pcD st2 envTail hs3.1 ht.2
            (by change v.bits ++ st.env = _; rw [henv]; exact (List.append_assoc v.bits (encValStack env) envTail).symm)
            htmp hcnt with
        | Exists.intro k2 (And.intro hk2 hr2) =>
          match emitDrop_spec (src := .env) (fun h => nomatch h) hs3.2
              { st2 with val := res.bits ++ st.val } v st.env rfl hcnt with
          | Exists.intro kd (And.intro hkd hrd) =>
            refine Exists.intro (k1 + km + k2 + kd)
              (And.intro (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hk1 hkm) hk2) hkd) ?_)
            have hrm' : vmRun code km { pc := pcM, stacks := { st with val := v.bits ++ st.val }, halted := none } =
                { pc := pcB, stacks := st2, halted := none } := hrm
            rw [vmRun_add code (k1 + km + k2) kd, vmRun_add code (k1 + km) k2, vmRun_add code k1 km,
              hr1, hrm', hr2, hrd]; rfl
  | @matchNil env s n p res c1 c2 _ _ ihs ihn =>
    intro base nextRet exitPC st envTail hsl hts henv htmp hcnt
    dsimp only [emitExpr] at hsl hts
    let pcBr := base + (exprLayout s nextRet).1
    let pcNil := pcBr + 1
    let rN := nextRet + (exprLayout s nextRet).2
    have hls := emitExpr_layout fnEntries s base nextRet pcBr
    have hln := emitExpr_layout fnEntries n pcNil rN exitPC
    have hs1 := hsl.split hls.1; have hs2 := hs1.2.split (n := 1) rfl; have hs3 := hs2.2.split hln.1
    have ht1 := hts.split hls.2; have ht2 := ht1.2.split hln.2
    match ihs base nextRet pcBr st envTail hs1.1 ht1.1 henv htmp hcnt with
    | Exists.intro ks (And.intro hks hrs) =>
      have hbr : vmRun code 1 (VMConfig.mk pcBr { st with val := Val.nil.bits ++ st.val } none) =
          VMConfig.mk pcNil st none := by
        have hg := hs2.1.get (i := 0) (Nat.zero_lt_succ 0); rw [Nat.add_zero] at hg
        rw [vmRun_one, vmStep_popFalse hg rfl]; rfl
      match ihn pcNil rN exitPC st envTail hs3.1 ht2.1 henv htmp hcnt with
      | Exists.intro kn (And.intro hkn hrn) =>
        refine Exists.intro (ks + 1 + kn) (And.intro (Nat.add_le_add (Nat.add_le_add_right hks 1) hkn) ?_)
        rw [vmRun_add code (ks + 1) kn, vmRun_add code ks 1, hrs, hbr, hrn]
  | @matchPair env s n p v1 v2 res c1 c2 _ _ ihs ihp =>
    intro base nextRet exitPC st envTail hsl hts henv htmp hcnt
    dsimp only [emitExpr] at hsl hts
    let pcBr := base + (exprLayout s nextRet).1
    let pcNil := pcBr + 1
    let rN := nextRet + (exprLayout s nextRet).2
    let pcP1 := pcNil + (exprLayout n rN).1
    let pcP2 := pcP1 + 11; let pcP3 := pcP2 + 11; let pcPB := pcP3 + 11
    let rP := rN + (exprLayout n rN).2
    let pcD1 := pcPB + (exprLayout p rP).1
    have hls := emitExpr_layout fnEntries s base nextRet pcBr
    have hln := emitExpr_layout fnEntries n pcNil rN exitPC
    have hlp := emitExpr_layout fnEntries p pcPB rP pcD1
    have hs1 := hsl.split hls.1; have hs2 := hs1.2.split (n := 1) rfl; have hs3 := hs2.2.split hln.1
    have hs4 := hs3.2.split (n := 11) rfl; have hs5 := hs4.2.split (n := 11) rfl; have hs6 := hs5.2.split (n := 11) rfl
    have hs7 := hs6.2.split hlp.1; have hs8 := hs7.2.split (n := 6) rfl; have hs9 := hs8.2.split (n := 6) rfl
    have ht1 := hts.split hls.2; have ht2 := ht1.2.split hln.2
    match ihs base nextRet pcBr st envTail hs1.1 ht1.1 henv htmp hcnt with
    | Exists.intro ks (And.intro hks hrs) =>
      let st1 : VMStacks := { st with val := v1.bits ++ (v2.bits ++ st.val) }
      have hbr : vmRun code 1 (VMConfig.mk pcBr { st with val := (Val.pair v1 v2).bits ++ st.val } none) =
          VMConfig.mk pcP1 st1 none := by
        have hg := hs2.1.get (i := 0) (Nat.zero_lt_succ 0); rw [Nat.add_zero] at hg
        have hv : ({ st with val := (Val.pair v1 v2).bits ++ st.val } : VMStacks).get .val =
            true :: (v1.bits ++ (v2.bits ++ st.val)) := by
          simp only [VMStacks.get, Val.bits, List.cons_append, List.append_assoc]
        rw [vmRun_one, vmStep_popTrue hg hv]; rfl
      match emitMove_spec (src := .val) (dst := .hold) (fun h => nomatch h) (fun h => nomatch h)
          (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
          hs4.1 st1 v1 (v2.bits ++ st.val) rfl htmp hcnt with
      | Exists.intro km1 (And.intro hkm1 hrm1) =>
        let st2 : VMStacks := { st with val := v2.bits ++ st.val, hold := v1.bits ++ st.hold }
        have hrm1' : vmRun code km1 { pc := pcP1, stacks := st1, halted := none } =
            { pc := pcP2, stacks := st2, halted := none } := hrm1
        match emitMove_spec (src := .val) (dst := .env) (fun h => nomatch h) (fun h => nomatch h)
            (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) hs5.1 st2 v2 st.val rfl htmp hcnt with
        | Exists.intro km2 (And.intro hkm2 hrm2) =>
          let st3 : VMStacks := { st with env := v2.bits ++ st.env, hold := v1.bits ++ st.hold }
          have hrm2' : vmRun code km2 { pc := pcP2, stacks := st2, halted := none } =
              { pc := pcP3, stacks := st3, halted := none } := hrm2
          match emitMove_spec (src := .hold) (dst := .env) (fun h => nomatch h) (fun h => nomatch h)
              (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) hs6.1 st3 v1 st.hold rfl htmp hcnt with
          | Exists.intro km3 (And.intro hkm3 hrm3) =>
            let st4 : VMStacks := { st with env := v1.bits ++ (v2.bits ++ st.env) }
            have hrm3' : vmRun code km3 { pc := pcP3, stacks := st3, halted := none } =
                { pc := pcPB, stacks := st4, halted := none } := hrm3
            match ihp pcPB rP pcD1 st4 envTail hs7.1 ht2.2
                (by change v1.bits ++ (v2.bits ++ st.env) = _; rw [henv]; simp only [encValStack, List.append_assoc])
                htmp hcnt with
            | Exists.intro kp (And.intro hkp hrp) =>
              match emitDrop_spec (src := .env) (fun h => nomatch h) hs8.1
                  { st4 with val := res.bits ++ st.val } v1 (v2.bits ++ st.env) rfl hcnt with
              | Exists.intro kd1 (And.intro hkd1 hrd1) =>
                have hrd1' : vmRun code kd1
                      { pc := pcD1, stacks := { st4 with val := res.bits ++ st.val }, halted := none } =
                    { pc := pcD1 + 6,
                      stacks := { st with val := res.bits ++ st.val, env := v2.bits ++ st.env },
                      halted := none } := hrd1
                match emitDrop_spec (src := .env) (fun h => nomatch h) hs9.1
                    { st with val := res.bits ++ st.val, env := v2.bits ++ st.env } v2 st.env rfl hcnt with
                | Exists.intro kd2 (And.intro hkd2 hrd2) =>
                  refine Exists.intro (ks + 1 + km1 + km2 + km3 + kp + kd1 + kd2)
                    (And.intro (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
                      (Nat.add_le_add (Nat.add_le_add
                        (Nat.add_le_add_right hks 1) hkm1) hkm2) hkm3) hkp) hkd1) hkd2) ?_)
                  rw [vmRun_add code (ks + 1 + km1 + km2 + km3 + kp + kd1) kd2,
                    vmRun_add code (ks + 1 + km1 + km2 + km3 + kp) kd1,
                    vmRun_add code (ks + 1 + km1 + km2 + km3) kp,
                    vmRun_add code (ks + 1 + km1 + km2) km3,
                    vmRun_add code (ks + 1 + km1) km2,
                    vmRun_add code (ks + 1) km1, vmRun_add code ks 1,
                    hrs, hbr, hrm1', hrm2', hrm3', hrp, hrd1', hrd2]; rfl
  | @call env fn arg v res c1 c2 hfn _ _ ih1 ih2 =>
    intro base nextRet exitPC st envTail hsl hts henv htmp hcnt
    dsimp only [emitExpr] at hsl hts
    let pcM := base + (exprLayout arg nextRet).1
    have hla := emitExpr_layout fnEntries arg base nextRet pcM
    let retId := nextRet + (exprLayout arg nextRet).2
    let afterCall := pcM + 11 + (retId + 1)
    have hs1 := hsl.split hla.1; have hs2 := hs1.2.split (n := 11) rfl
    have hs3 := hs2.2.split (n := retId + 1) (emitPushRetTag_length _ retId _)
    have ht := hts.split hla.2
    have hret_get : allTargets[retId]? = some afterCall := by
      have h0 := ht.2 0 (Nat.zero_lt_succ 0); rw [Nat.add_zero] at h0; exact h0
    have hret_lt : retId < allTargets.length := by
      cases hd : decide (retId < allTargets.length) with
      | true => exact of_decide_eq_true hd
      | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hd))] at hret_get; cases hret_get
    have hret_eq : allTargets[retId]'hret_lt = afterCall := by
      rw [List.getElem?_eq_getElem hret_lt] at hret_get; exact Option.some.inj hret_get
    have hret_bound : retId + 1 <= progRetTags prog := by rw [<- hlenTargets]; exact hret_lt
    match ih1 base nextRet pcM st envTail hs1.1 ht.1 henv htmp hcnt with
    | Exists.intro k1 (And.intro hk1 hr1) =>
      match emitMove_spec (src := .val) (dst := .env) (fun h => nomatch h) (fun h => nomatch h)
          (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
          hs2.1 { st with val := v.bits ++ st.val } v st.val rfl htmp hcnt with
      | Exists.intro km (And.intro hkm hrm) =>
        let st2 : VMStacks := { st with env := v.bits ++ st.env }
        have hpush := emitPushRetTag_spec hs3.1 st2
        let st3 : VMStacks := { st2 with ret := List.replicate retId true ++ false :: st.ret }
        match hfnSlice fn hfn with
        | Exists.intro fnNextRet (And.intro hfnS hfnT) =>
          match ih2 (fnEntries fn) fnNextRet retBase st3 st.env hfnS hfnT
              (by simp only [st3, st2, encValStack, List.append_nil]) htmp hcnt with
          | Exists.intro k2 (And.intro hk2 hr2) =>
            have hretRun := emitRetDispatch_spec allTargets retBase retId hret_lt
              { st3 with val := res.bits ++ st.val } st.ret hretDisp rfl
            rw [hret_eq] at hretRun
            match emitDrop_spec (src := .env) (fun h => nomatch h) hs3.2
                { st2 with val := res.bits ++ st.val } v st.env rfl hcnt with
            | Exists.intro kd (And.intro hkd hrd) =>
              refine Exists.intro (k1 + km + (retId + 1) + k2 + (retId + 1) + kd)
                (And.intro (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
                  (Nat.add_le_add hk1 hkm) hret_bound) hk2) hret_bound) hkd) ?_)
              have hrm' : vmRun code km { pc := pcM, stacks := { st with val := v.bits ++ st.val }, halted := none } =
                  { pc := pcM + 11, stacks := st2, halted := none } := hrm
              have hretRun' : vmRun code (retId + 1)
                    { pc := retBase, stacks := { st3 with val := res.bits ++ st.val }, halted := none } =
                  { pc := afterCall, stacks := { st2 with val := res.bits ++ st.val }, halted := none } := hretRun
              rw [vmRun_add code (k1 + km + (retId + 1) + k2 + (retId + 1)) kd,
                vmRun_add code (k1 + km + (retId + 1) + k2) (retId + 1),
                vmRun_add code (k1 + km + (retId + 1)) k2,
                vmRun_add code (k1 + km) (retId + 1),
                vmRun_add code k1 km, hr1, hrm', hpush, hr2, hretRun', hrd]; rfl

private theorem layoutProgAux_length :
    forall (ps : List FExpr) (base nextRet : Nat), (layoutProgAux base nextRet ps).1.length = ps.length
  | [], _, _ => rfl
  | e :: es, base, nextRet =>
    congrArg Nat.succ (layoutProgAux_length es (base + (exprLayout e nextRet).1) (nextRet + (exprLayout e nextRet).2))

private theorem emitProgAux_spec (fnEntries : Nat -> Nat) (retBase : Nat) :
    forall (ps : List FExpr) (base nextRet : Nat),
      let lay := layoutProgAux base nextRet ps
      let em := emitProgAux fnEntries retBase base nextRet ps
      em.1.length = lay.2.1 - base /\ base <= lay.2.1 /\
      em.2.length = (ps.map FExpr.callCount).sum /\
      forall (fn : Nat) (hfn : fn < ps.length),
        let p := lay.1[fn]'(by rw [layoutProgAux_length]; exact hfn)
        let ef := emitExpr p.1 fnEntries p.2 retBase (ps[fn]'hfn)
        SliceAt em.1 (p.1 - base) ef.1 /\ TargetSliceAt em.2 (p.2 - nextRet) ef.2 /\
        base <= p.1 /\ nextRet <= p.2 := by
  intro ps; induction ps with
  | nil =>
    intro base nextRet
    exact And.intro (by simp [emitProgAux, layoutProgAux])
      (And.intro (Nat.le_refl _) (And.intro rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))))
  | cons e es ih =>
    intro base nextRet
    let le := exprLayout e nextRet
    have hle := emitExpr_layout fnEntries e base nextRet retBase
    have hrec := ih (base + le.1) (nextRet + le.2)
    have hge : base <= (layoutProgAux (base + le.1) (nextRet + le.2) es).2.1 :=
      Nat.le_trans (Nat.le_add_right base le.1) hrec.2.1
    have hlen_c : (emitExpr base fnEntries nextRet retBase e).1.length +
        (emitProgAux fnEntries retBase (base + le.1) (nextRet + le.2) es).1.length =
        (layoutProgAux (base + le.1) (nextRet + le.2) es).2.1 - base := by
      rw [hle.1, hrec.1]
      have h1 : base + (le.1 + ((layoutProgAux (base + le.1) (nextRet + le.2) es).2.1 - (base + le.1))) =
          (layoutProgAux (base + le.1) (nextRet + le.2) es).2.1 := by
        rw [<- Nat.add_assoc]; exact Nat.add_sub_cancel' hrec.2.1
      exact (Nat.add_sub_cancel_left base _).symm.trans (congrArg (fun z => z - base) h1)
    have hlen_t : (emitExpr base fnEntries nextRet retBase e).2.length +
        (emitProgAux fnEntries retBase (base + le.1) (nextRet + le.2) es).2.length =
        ((e :: es).map FExpr.callCount).sum := by
      rw [hle.2, hrec.2.2.1, exprLayout_snd]; rfl
    refine And.intro (by unfold emitProgAux layoutProgAux; dsimp only; rw [List.length_append]; exact hlen_c)
      (And.intro hge (And.intro (by unfold emitProgAux; dsimp only; rw [List.length_append]; exact hlen_t) ?_))
    intro fn hfn
    cases fn with
    | zero =>
      simp only [layoutProgAux, emitProgAux, List.getElem_cons_zero, Nat.sub_self]
      refine And.intro (SliceAt.append_left (SliceAt.refl _))
        (And.intro (fun i hi => by rw [Nat.zero_add, List.getElem?_append_left hi, List.getElem?_eq_getElem hi])
          (And.intro (Nat.le_refl _) (Nat.le_refl _)))
    | succ k =>
      have hk := Nat.lt_of_succ_lt_succ hfn
      have hsub := hrec.2.2.2 k hk
      let p := (layoutProgAux (base + le.1) (nextRet + le.2) es).1[k]'(by rw [layoutProgAux_length]; exact hk)
      have hsub1 : (emitExpr base fnEntries nextRet retBase e).1.length + (p.1 - (base + le.1)) = p.1 - base := by
        rw [hle.1]
        have ha : base + (le.1 + (p.1 - (base + le.1))) = p.1 := by
          rw [<- Nat.add_assoc]; exact Nat.add_sub_cancel' hsub.2.2.1
        exact (Nat.add_sub_cancel_left base _).symm.trans (congrArg (fun z => z - base) ha)
      have hsub2 : (emitExpr base fnEntries nextRet retBase e).2.length + (p.2 - (nextRet + le.2)) = p.2 - nextRet := by
        rw [hle.2]
        have ha : nextRet + (le.2 + (p.2 - (nextRet + le.2))) = p.2 := by
          rw [<- Nat.add_assoc]; exact Nat.add_sub_cancel' hsub.2.2.2
        exact (Nat.add_sub_cancel_left nextRet _).symm.trans (congrArg (fun z => z - nextRet) ha)
      refine And.intro ?_ (And.intro ?_
        (And.intro (Nat.le_trans (Nat.le_add_right base le.1) hsub.2.2.1)
          (Nat.le_trans (Nat.le_add_right nextRet le.2) hsub.2.2.2)))
      . change SliceAt ((emitExpr base fnEntries nextRet retBase e).1 ++ _) (p.1 - base) _
        rw [<- hsub1]; exact SliceAt.append_right hsub.1
      . change TargetSliceAt ((emitExpr base fnEntries nextRet retBase e).2 ++ _) (p.2 - nextRet) _
        intro i hi
        rw [<- hsub2, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hsub.2.1 i hi

private theorem preamble_spec {code : List BinInstr} {fn0PC : Nat}
    (hsl : SliceAt code 0 (emitPreambleAndFinish fn0PC)) (x : List Bool) :
    let initSt : VMStacks := { val := [], env := x.reverse, ret := [], tmp := [], cnt := [], hold := [] }
    let postSt : VMStacks := { val := [], env := (encBitList x).bits, ret := [false], tmp := [], cnt := [], hold := [] }
    Exists fun k => k <= 35 * x.length + 15 /\
      vmRun code k { pc := 0, stacks := initSt, halted := none } =
        { pc := fn0PC, stacks := postSt, halted := none } := by
  intro initSt postSt
  have hlenPre : (emitPreambleAndFinish fn0PC).length = 23 := rfl
  have hloop : forall (ys : List Bool) (acc : Val) (st0 : VMStacks),
      st0.env = ys.reverse -> st0.val = acc.bits -> st0.ret = [] -> st0.tmp = [] -> st0.cnt = [] -> st0.hold = [] ->
      Exists fun k => k <= 5 * ys.length + 1 /\
        vmRun code k { pc := 1, stacks := st0, halted := none } =
          { pc := 8,
            stacks := { st0 with env := [], val := (ys.foldr (fun b v => Val.pair (encBool b) v) acc).bits },
            halted := none } := by
    intro ys
    refine list_reverse_rec (P := fun l => forall (acc : Val) (st0 : VMStacks),
        st0.env = l.reverse -> st0.val = acc.bits -> st0.ret = [] -> st0.tmp = [] -> st0.cnt = [] -> st0.hold = [] ->
        Exists fun k => k <= 5 * l.length + 1 /\
          vmRun code k { pc := 1, stacks := st0, halted := none } =
            { pc := 8,
              stacks := { st0 with env := [], val := (l.foldr (fun b v => Val.pair (encBool b) v) acc).bits },
              halted := none }) ?_ ?_ ys
    . intro acc st0 he hv _ _ _ _
      have hg1 := hsl.get (i := 1) (by rw [hlenPre]; decide); rw [Nat.zero_add] at hg1
      refine Exists.intro 1 (And.intro (Nat.le_refl 1) ?_)
      rw [vmRun_one, vmStep_popEmpty hg1 he]
      congr 1; refine VMStacks.ext (fun j => ?_); cases j <;> first | rfl | exact hv | exact he
    . intro pref b ih acc st0 he hv hr ht hc hh
      have hg1 := hsl.get (i := 1) (by rw [hlenPre]; decide); rw [Nat.zero_add] at hg1
      have hg2 := hsl.get (i := 2) (by rw [hlenPre]; decide); rw [Nat.zero_add] at hg2
      have hg3 := hsl.get (i := 3) (by rw [hlenPre]; decide); rw [Nat.zero_add] at hg3
      have hg4 := hsl.get (i := 4) (by rw [hlenPre]; decide); rw [Nat.zero_add] at hg4
      have hg5 := hsl.get (i := 5) (by rw [hlenPre]; decide); rw [Nat.zero_add] at hg5
      have hg6 := hsl.get (i := 6) (by rw [hlenPre]; decide); rw [Nat.zero_add] at hg6
      have hg7 := hsl.get (i := 7) (by rw [hlenPre]; decide); rw [Nat.zero_add] at hg7
      have he' : st0.get .env = b :: pref.reverse := by change st0.env = _; rw [he, List.reverse_append]; rfl
      let acc' := Val.pair (encBool b) acc
      let st1 : VMStacks := { st0 with env := pref.reverse, val := acc'.bits }
      have hstepB : Exists fun kb => kb <= 5 /\
          vmRun code kb { pc := 1, stacks := st0, halted := none } = { pc := 1, stacks := st1, halted := none } := by
        cases b with
        | false =>
          refine Exists.intro 3 (And.intro (by decide) ?_)
          rw [vmRun_succ, vmStep_popFalse hg1 he']
          rw [vmRun_succ, vmStep_push hg2]; dsimp only [VMStacks.get, VMStacks.set]; rw [hv]
          rw [vmRun_one, vmStep_push hg3]; rfl
        | true =>
          refine Exists.intro 5 (And.intro (Nat.le_refl 5) ?_)
          rw [vmRun_succ, vmStep_popTrue hg1 he']
          rw [vmRun_succ, vmStep_push hg4]; dsimp only [VMStacks.get, VMStacks.set]; rw [hv]
          rw [vmRun_succ, vmStep_push hg5]; dsimp only [VMStacks.get, VMStacks.set]
          rw [vmRun_succ, vmStep_push hg6]; dsimp only [VMStacks.get, VMStacks.set]
          rw [vmRun_one, vmStep_push hg7]; rfl
      match hstepB with
      | Exists.intro kb (And.intro hkb hrb) =>
        match ih acc' st1 rfl rfl hr ht hc hh with
        | Exists.intro kr (And.intro hkr hrr) =>
          refine Exists.intro (kb + kr) (And.intro ?_ ?_)
          . rw [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one,
              Nat.add_comm (5 * pref.length) 5, Nat.add_assoc]
            exact Nat.add_le_add hkb hkr
          . rw [vmRun_add code kb kr, hrb, hrr]
            congr 1; refine VMStacks.ext (fun j => ?_); cases j <;> try rfl
            change ((pref.foldr _ acc').bits) = ((pref ++ [b]).foldr _ acc).bits
            rw [List.foldr_append]; rfl
  have hg0 := hsl.get (i := 0) (by rw [hlenPre]; decide); rw [Nat.zero_add] at hg0
  have hg19 := hsl.get (i := 19) (by rw [hlenPre]; decide); rw [Nat.zero_add] at hg19
  have h1 : vmRun code 1 { pc := 0, stacks := initSt, halted := none } =
      { pc := 1, stacks := { initSt with val := Val.nil.bits }, halted := none } := by
    rw [vmRun_one, vmStep_push hg0]; rfl
  have hfold : forall l : List Bool, l.foldr (fun b v => Val.pair (encBool b) v) Val.nil = encBitList l := by
    intro l; induction l with | nil => rfl | cons b bs ih => simp only [List.foldr_cons, encBitList, ih]
  match hloop x Val.nil { initSt with val := Val.nil.bits } rfl rfl rfl rfl rfl rfl with
  | Exists.intro kl (And.intro hkl hrl) =>
    rw [hfold] at hrl
    have hmSlice : SliceAt code 8 (emitMove 8 .val .env 19) := by
      unfold emitPreambleAndFinish at hsl
      have hs1 := hsl.split (n := 8) rfl; have hs2 := hs1.2.split (n := 11) rfl
      exact hs2.1
    let st2 : VMStacks := { val := (encBitList x).bits, env := [], ret := [], tmp := [], cnt := [], hold := [] }
    match emitMove_spec (src := .val) (dst := .env) (fun h => nomatch h) (fun h => nomatch h)
        (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
        hmSlice st2 (encBitList x) [] (by change (encBitList x).bits = _; rw [List.append_nil]) rfl rfl with
    | Exists.intro km (And.intro hkm hrm) =>
      have hp19 : vmRun code 1
            { pc := 19, stacks := { st2 with val := [], env := (encBitList x).bits ++ [] }, halted := none } =
          { pc := fn0PC, stacks := postSt, halted := none } := by
        rw [vmRun_one, vmStep_push hg19]
        congr 1; refine VMStacks.ext (fun j => ?_); cases j <;> try rfl
        change (encBitList x).bits ++ [] = (encBitList x).bits; exact List.append_nil _
      refine Exists.intro (1 + kl + km + 1) (And.intro ?_ ?_)
      . have hmv : km <= 7 * (4 * x.length + 1) + 3 :=
          Nat.le_trans hkm (Nat.add_le_add_right (Nat.mul_le_mul_left 7 (encBitList_size_le x)) 3)
        have htot : 1 + kl + km + 1 <= 1 + (5 * x.length + 1) + (7 * (4 * x.length + 1) + 3) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hkl 1) hmv) 1
        have heq : 1 + (5 * x.length + 1) + (7 * (4 * x.length + 1) + 3) + 1 = 33 * x.length + 13 := by
          have h28 : 5 * x.length + 28 * x.length = 33 * x.length := (Nat.add_mul 5 28 x.length).symm
          rw [Nat.mul_add, Nat.mul_one, <- Nat.mul_assoc, <- h28]
          have ha1 : 1 + (5 * x.length + 1) = 5 * x.length + 2 := by
            rw [Nat.add_comm 1 (5 * x.length + 1), Nat.add_assoc (5 * x.length) 1 1]
          have ha2 : 28 * x.length + 7 + 3 = 28 * x.length + 10 := Nat.add_assoc _ 7 3
          rw [ha1, ha2, Nat.add_assoc (5 * x.length) 2 (28 * x.length + 10),
            Nat.add_comm 2 (28 * x.length + 10), <- Nat.add_assoc (5 * x.length) (28 * x.length + 10) 2,
            <- Nat.add_assoc (5 * x.length) (28 * x.length) 10, Nat.add_assoc (5 * x.length + 28 * x.length) 10 2,
            Nat.add_assoc (5 * x.length + 28 * x.length) 12 1]
        rw [heq] at htot
        exact Nat.le_trans htot (Nat.add_le_add (Nat.mul_le_mul_right x.length (by decide)) (by decide))
      . rw [vmRun_add code (1 + kl + km) 1, vmRun_add code (1 + kl) km, vmRun_add code 1 kl, h1]
        have hrl' : vmRun code kl { pc := 1, stacks := { initSt with val := Val.nil.bits }, halted := none } =
            { pc := 8, stacks := st2, halted := none } := hrl
        have hrm' : vmRun code km { pc := 8, stacks := st2, halted := none } =
            { pc := 19, stacks := { st2 with val := [], env := (encBitList x).bits ++ [] }, halted := none } := hrm
        rw [hrl', hrm', hp19]

/-- End-to-end verified compiler theorem: any `FExpr` program whose entry function `prog[0]`
decides `L` in `FExec` step budget `T n` compiles to a single-tape `KopTM` deciding `L`
in `O((T n + n)^2)` steps. -/
theorem compileFExpr_decides_kopTM (prog : List FExpr) (hprog : 1 <= prog.length)
    (L : List Bool -> Prop) (T : Nat -> Nat)
    (hspec : forall x : List Bool, 1 <= x.length ->
      Exists fun b : Bool => Exists fun cost : Nat =>
        FExec prog [encBitList x] (prog[0]'(Nat.lt_of_lt_of_le Nat.zero_lt_one hprog)) (encBool b) cost /\
        (b = true <-> L x) /\
        cost <= T x.length) :
    let M := vmToKopTM (compileProg prog)
    forall x : List Bool, 1 <= x.length ->
      let totalVM := T x.length + 35 * x.length + 20
      Exists fun steps : Nat => Exists fun cfg : TMConfig M =>
        steps <= (2 * x.length + 3) + totalVM * (2 * (x.length + totalVM) + 3) /\
        tmRun M steps (initConfig M x) = some cfg /\
        (L x -> cfg.state = M.acceptState) /\
        (Not (L x) -> cfg.state = M.rejectState) /\
        (cfg.state = M.acceptState \/ cfg.state = M.rejectState) := by
  intro M x hx totalVM
  let code := compileProg prog
  let layout := layoutProgAux 23 1 prog
  let fnEntry : Nat -> Nat := fun fn => match layout.1[fn]? with | some p => p.1 | none => 21
  let retBase := layout.2.1
  let emitted := emitProgAux fnEntry retBase 23 1 prog
  let allTargets := 20 :: emitted.2
  have hcode : code = emitPreambleAndFinish (fnEntry 0) ++ emitted.1 ++ emitRetDispatch retBase allTargets := rfl
  have hpreLen : (emitPreambleAndFinish (fnEntry 0)).length = 23 := rfl
  have haux := emitProgAux_spec fnEntry retBase prog 23 1
  have hlenTargets : allTargets.length = progRetTags prog := by
    dsimp only [allTargets, progRetTags]; rw [List.length_cons, haux.2.2.1, Nat.add_comm]
  have hpreSlice : SliceAt code 0 (emitPreambleAndFinish (fnEntry 0)) := by
    rw [hcode]; exact SliceAt.append_left (SliceAt.append_left (SliceAt.refl _))
  have hemSlice : SliceAt code 23 emitted.1 := by
    rw [hcode, <- hpreLen]; exact SliceAt.append_left (SliceAt.append_right (SliceAt.refl _))
  have hretSlice : SliceAt code retBase (emitRetDispatch retBase allTargets) := by
    rw [hcode]
    have hlen12 : (emitPreambleAndFinish (fnEntry 0) ++ emitted.1).length = retBase := by
      rw [List.length_append, hpreLen, haux.1]; exact Nat.add_sub_cancel' haux.2.1
    rw [<- hlen12, <- Nat.add_zero (emitPreambleAndFinish (fnEntry 0) ++ emitted.1).length]
    exact SliceAt.append_right (SliceAt.refl _)
  have hfnSlice : forall fn (hfn : fn < prog.length),
      Exists fun nextRet : Nat =>
        let em := emitExpr (fnEntry fn) fnEntry nextRet retBase (prog[fn]'hfn)
        SliceAt code (fnEntry fn) em.1 /\ TargetSliceAt allTargets nextRet em.2 := by
    intro fn hfn
    have hsub := haux.2.2.2 fn hfn
    have hfn_lt : fn < layout.1.length := by rw [layoutProgAux_length]; exact hfn
    let p := layout.1[fn]'hfn_lt
    have hfe : fnEntry fn = p.1 := by dsimp only [fnEntry, p]; rw [List.getElem?_eq_getElem hfn_lt]
    refine Exists.intro p.2 (And.intro ?_ ?_)
    . rw [hfe]; intro i hi
      have h1 := hsub.1 i hi
      have hlt_em : (p.1 - 23) + i < emitted.1.length := by
        cases hd : decide ((p.1 - 23) + i < emitted.1.length) with
        | true => exact of_decide_eq_true hd
        | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hd))] at h1; cases h1
      have h2 := hemSlice ((p.1 - 23) + i) hlt_em
      rw [List.getElem?_eq_getElem hlt_em] at h1; rw [Option.some.inj h1] at h2
      have hidx : 23 + (p.1 - 23 + i) = p.1 + i := by rw [<- Nat.add_assoc, Nat.add_sub_cancel' hsub.2.2.1]
      rw [hidx] at h2; exact h2
    . rw [hfe]; intro i hi
      have hidx : p.2 + i = (p.2 - 1 + i) + 1 := by
        rw [Nat.add_comm _ 1, <- Nat.add_assoc, Nat.add_sub_cancel' hsub.2.2.2]
      rw [hidx]; exact hsub.2.1 i hi
  match hspec x hx with
  | Exists.intro b (Exists.intro cost (And.intro hex (And.intro hbL hcost))) =>
    let initSt : VMStacks := { val := [], env := x.reverse, ret := [], tmp := [], cnt := [], hold := [] }
    have hinitMax : initSt.maxLen <= x.length := by
      refine VMStacks.maxLen_le (fun s => ?_)
      cases s <;> first
        | exact Nat.zero_le _
        | (change x.reverse.length <= x.length; rw [List.length_reverse]; exact Nat.le_refl _)
    match preamble_spec hpreSlice x with
    | Exists.intro kpre (And.intro hkpre hrpre) =>
      let postSt : VMStacks :=
        { val := [], env := (encBitList x).bits, ret := [false], tmp := [], cnt := [], hold := [] }
      match hfnSlice 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hprog) with
      | Exists.intro nr0 (And.intro hfnS0 hfnT0) =>
        match emitExpr_sound hlenTargets hretSlice hfnSlice hex (fnEntry 0) nr0 retBase postSt []
            hfnS0 hfnT0 (by simp only [postSt, encValStack, List.append_nil]) rfl rfl with
        | Exists.intro kbody (And.intro hkbody hrbody) =>
          have hret0 := emitRetDispatch_spec allTargets retBase 0 (Nat.zero_lt_succ _)
            { postSt with val := (encBool b).bits ++ [] } [] hretSlice rfl
          have hfin : vmRun code 2
                { pc := 20, stacks := { postSt with val := (encBool b).bits ++ [], ret := [] }, halted := none } =
              { pc := if b then 22 else 21,
                stacks := { postSt with val := if b then [false, false] else [], ret := [] },
                halted := some b } := by
            have hg20 := hpreSlice.get (i := 20) (by rw [hpreLen]; decide); rw [Nat.zero_add] at hg20
            have hg21 := hpreSlice.get (i := 21) (by rw [hpreLen]; decide); rw [Nat.zero_add] at hg21
            have hg22 := hpreSlice.get (i := 22) (by rw [hpreLen]; decide); rw [Nat.zero_add] at hg22
            cases b with
            | false =>
              rw [vmRun_succ, vmStep_popFalse hg20 (by rfl)]
              rw [vmRun_one, vmStep_halt hg21]; rfl
            | true =>
              rw [vmRun_succ, vmStep_popTrue hg20 (by rfl)]
              rw [vmRun_one, vmStep_halt hg22]; rfl
          let kVM := kpre + kbody + 1 + 2
          have hvmHalt : (vmRun code kVM { pc := 0, stacks := initSt, halted := none }).halted = some b := by
            dsimp only [kVM]
            rw [vmRun_add code (kpre + kbody + 1) 2, vmRun_add code (kpre + kbody) 1,
              vmRun_add code kpre kbody, hrpre, hrbody]
            have hst_eq : { postSt with val := (encBool b).bits ++ postSt.val } =
                { postSt with val := (encBool b).bits ++ [] } := rfl
            rw [hst_eq, hret0]
            have hfin' : vmRun code 2
                  { pc := allTargets[0]'(Nat.zero_lt_succ _),
                    stacks := { { postSt with val := (encBool b).bits ++ [] } with ret := [] },
                    halted := none } =
                { pc := if b then 22 else 21,
                  stacks := { postSt with val := if b then [false, false] else [], ret := [] },
                  halted := some b } := hfin
            rw [hfin']
          have hkVM_le : kVM <= totalVM := by
            dsimp only [kVM, totalVM]
            have h1 : kpre + kbody + 1 + 2 <= (35 * x.length + 15) + T x.length + 1 + 2 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hkpre (Nat.le_trans hkbody hcost)) 1) 2
            have h2 : (35 * x.length + 15) + T x.length + 1 + 2 <= T x.length + 35 * x.length + 20 := by
              rw [Nat.add_comm (35 * x.length + 15) (T x.length), <- Nat.add_assoc (T x.length) (35 * x.length) 15,
                Nat.add_assoc (T x.length + 35 * x.length) 15 1, Nat.add_assoc (T x.length + 35 * x.length) 16 2]
              exact Nat.add_le_add_left (by decide : 18 <= 20) (T x.length + 35 * x.length)
            exact Nat.le_trans h1 h2
          match kopTM_sim_vmRun code kVM 0 initSt b hvmHalt with
          | Exists.intro sVM (Exists.intro cfg1 (And.intro hsVM (And.intro hrVM hst1))) =>
            refine Exists.intro ((2 * x.length + 3) + sVM) (Exists.intro cfg1 (And.intro ?_ (And.intro ?_ ?_)))
            . refine Nat.add_le_add_left (Nat.le_trans hsVM ?_) _
              exact Nat.mul_le_mul hkVM_le
                (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add hinitMax hkVM_le)) 3)
            . rw [tmRun_add M (2 * x.length + 3) sVM (tm_init_phase code x)]; exact hrVM
            . cases b with
              | true =>
                simp only [ite_true] at hst1
                exact And.intro (fun _ => hst1) (And.intro (fun hnl => False.elim (hnl (hbL.mp rfl))) (Or.inl hst1))
              | false =>
                simp only [Bool.false_eq_true, ite_false] at hst1
                exact And.intro (fun hl => False.elim (Bool.false_ne_true (hbL.mpr hl)))
                  (And.intro (fun _ => hst1) (Or.inr hst1))

end PNP.KopS17
