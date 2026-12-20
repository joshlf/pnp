/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25TMCompilerCore

/-!
# Structured Multi-Tape Program Language, Relocatable Compiler, and Verified Combinators

This module extends `PNP.DaviaudPT25TMCompilerCore` with:
1. **Structured Multi-Tape Programs `MProg` and Relocatable Compilation (Section 1):**
   - `MProg k alpha`, compositional big-step semantics `EvalMProg`, determinism (`evalMProg_det`),
     space preservation (`evalMProg_inSpace`, `evalMProg_mono`), relocatable compilation
     (`compileProg`), universal soundness (`compileProg_sound`) and completeness
     (`compileProg_complete`), and `PSPACE` / `NPSPACE` lift theorems (`inPSPACE_of_MProg`,
     `inNPSPACE_of_MProg`).
2. **Core Verified Tape Primitives (Section 2):**
   - `rewind`, `copyCell`, `mapCell`, `combineCell`, `IsUnaryLen`, `forUnary`, and `copyTape`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

private theorem dite_left {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hp : p) :
    (if h' : p then a h' else b h') = a hp := by
  cases h with | isTrue _ => rfl | isFalse hnp => exact absurd hp hnp

private theorem dite_right {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hnp : Not p) :
    (if h' : p then a h' else b h') = b hnp := by
  cases h with | isTrue hp => exact absurd hp hnp | isFalse _ => rfl

/-- Polynomial space lower bound: `n + 1 <= polyBound c d n` whenever `1 <= c` and `1 <= d`. -/
theorem polyBound_ge_succ {c d n : Nat} (hc : 1 <= c) (hd : 1 <= d) :
    n + 1 <= polyBound c d n := by
  dsimp only [polyBound]
  have hp : n + 1 <= (n + 1) ^ d := by
    have h1 := Nat.pow_le_pow_right (Nat.succ_pos n) hd; rw [Nat.pow_one] at h1; exact h1
  have hm : (n + 1) ^ d <= c * (n + 1) ^ d := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((n + 1) ^ d) hc
  omega

/-- Sets head `t` of `st` to position `p`, leaving all other heads and all tapes unchanged. -/
def MState.setHead {k alpha : Nat} (st : MState k alpha) (t : Fin k) (p : Nat) : MState k alpha :=
  { heads := fun t' => if t' = t then p else st.heads t', tapes := st.tapes }

/-- Replaces tape `t` of `st` with function `f`, leaving all other tapes and all heads unchanged. -/
def MState.setTape {k alpha : Nat} (st : MState k alpha) (t : Fin k) (f : Nat -> Fin alpha) :
    MState k alpha :=
  { heads := st.heads, tapes := fun t' => if t' = t then f else st.tapes t' }

/-- Reading head `t` after `setHead t p` yields `p`. -/
theorem MState.setHead_heads_self {k alpha : Nat} (st : MState k alpha) (t : Fin k) (p : Nat) :
    (st.setHead t p).heads t = p := by dsimp only [MState.setHead]; exact ite_eq_left rfl

/-- Reading head `t'` (`t' != t`) after `setHead t p` is unchanged. -/
theorem MState.setHead_heads_ne {k alpha : Nat} (st : MState k alpha) {t t' : Fin k} (p : Nat)
    (hne : Not (t' = t)) : (st.setHead t p).heads t' = st.heads t' := by
  dsimp only [MState.setHead]; exact ite_eq_right hne

/-- Reading tape `t` after `setTape t f` yields `f`. -/
theorem MState.setTape_tapes_self {k alpha : Nat} (st : MState k alpha) (t : Fin k)
    (f : Nat -> Fin alpha) : (st.setTape t f).tapes t = f := by
  dsimp only [MState.setTape]; exact ite_eq_left rfl

/-- Reading tape `t'` (`t' != t`) after `setTape t f` is unchanged. -/
theorem MState.setTape_tapes_ne {k alpha : Nat} (st : MState k alpha) {t t' : Fin k}
    (f : Nat -> Fin alpha) (hne : Not (t' = t)) : (st.setTape t f).tapes t' = st.tapes t' := by
  dsimp only [MState.setTape]; exact ite_eq_right hne

/-- Setting head `t` to its current position is a no-op. -/
theorem MState.setHead_same {k alpha : Nat} (st : MState k alpha) (t : Fin k) :
    st.setHead t (st.heads t) = st := by
  cases st; dsimp only [MState.setHead]; congr 1; funext t'
  by_cases h : t' = t
  . subst h; exact ite_eq_left rfl
  . exact ite_eq_right h

/-- Setting tape `t` to its current contents is a no-op. -/
theorem MState.setTape_same {k alpha : Nat} (st : MState k alpha) (t : Fin k) :
    st.setTape t (st.tapes t) = st := by
  cases st; dsimp only [MState.setTape]; congr 1; funext t'
  by_cases h : t' = t
  . subst h; exact ite_eq_left rfl
  . exact ite_eq_right h

/-- Consecutive `setHead` updates on the same tape collapse to the outer update. -/
theorem MState.setHead_setHead {k alpha : Nat} (st : MState k alpha) (t : Fin k) (p q : Nat) :
    (st.setHead t p).setHead t q = st.setHead t q := by
  dsimp only [MState.setHead]; congr 1; funext t'
  by_cases h : t' = t
  . rw [ite_eq_left h, ite_eq_left h]
  . rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]

/-- Consecutive `setTape` updates on the same tape collapse to the outer update. -/
theorem MState.setTape_setTape {k alpha : Nat} (st : MState k alpha) (t : Fin k)
    (f g : Nat -> Fin alpha) : (st.setTape t f).setTape t g = st.setTape t g := by
  dsimp only [MState.setTape]; congr 1; funext t'
  by_cases h : t' = t
  . rw [ite_eq_left h, ite_eq_left h]
  . rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]

/-- `setHead` and `setTape` commute for any pair of tapes. -/
theorem MState.setHead_setTape {k alpha : Nat} (st : MState k alpha) (t1 t2 : Fin k)
    (p : Nat) (f : Nat -> Fin alpha) :
    (st.setHead t1 p).setTape t2 f = (st.setTape t2 f).setHead t1 p := rfl

/-- `setHead` on distinct tapes commutes. -/
theorem MState.setHead_comm {k alpha : Nat} (st : MState k alpha) {t1 t2 : Fin k}
    (hne : Not (t1 = t2)) (p1 p2 : Nat) :
    (st.setHead t1 p1).setHead t2 p2 = (st.setHead t2 p2).setHead t1 p1 := by
  dsimp only [MState.setHead]; congr 1; funext t'
  by_cases h1 : t' = t1
  . subst h1; rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl]
  . by_cases h2 : t' = t2
    . subst h2; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h1]
    . rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]

/-- `setTape` on distinct tapes commutes. -/
theorem MState.setTape_comm {k alpha : Nat} (st : MState k alpha) {t1 t2 : Fin k}
    (hne : Not (t1 = t2)) (f1 f2 : Nat -> Fin alpha) :
    (st.setTape t1 f1).setTape t2 f2 = (st.setTape t2 f2).setTape t1 f1 := by
  dsimp only [MState.setTape]; congr 1; funext t'
  by_cases h1 : t' = t1
  . subst h1; rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl]
  . by_cases h2 : t' = t2
    . subst h2; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h1]
    . rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]

/-- Writing the existing symbol and staying leaves `MState` unchanged. -/
theorem MState.stepTape_noop {k alpha : Nat} (st : MState k alpha) (t : Fin k) :
    st.stepTape t (st.read t) .stay = st := by
  cases st; dsimp only [MState.stepTape, MState.move, MState.write, MState.read, applyMove]; congr 1
  . funext t'; by_cases h : t' = t
    . subst h; exact ite_eq_left rfl
    . exact ite_eq_right h
  . funext t'; by_cases h : t' = t
    . subst h; rw [ite_eq_left rfl, writeTape_same]
    . exact ite_eq_right h

/-- `MState.setHead` preserves `InSpace S` whenever `p < S`. -/
theorem MState.inSpace_setHead {k alpha S : Nat} {st : MState k alpha} (t : Fin k) (p : Nat)
    (hsp : st.InSpace S) (hp : p < S) : (st.setHead t p).InSpace S :=
  And.intro (fun t' => by
    dsimp only [MState.setHead]; by_cases h : t' = t
    . rw [ite_eq_left h]; exact hp
    . rw [ite_eq_right h]; exact hsp.1 t') hsp.2

/-- `MState.setTape` preserves `InSpace S` whenever all cells `>= S` of `f` are blank (`0`). -/
theorem MState.inSpace_setTape {k alpha S : Nat} {st : MState k alpha} (t : Fin k)
    (f : Nat -> Fin alpha) (hsp : st.InSpace S) (hf : forall i, S <= i -> (f i).val = 0) :
    (st.setTape t f).InSpace S :=
  And.intro hsp.1 (fun t' i hi => by
    dsimp only [MState.setTape]; by_cases h : t' = t
    . rw [ite_eq_left h]; exact hf i hi
    . rw [ite_eq_right h]; exact hsp.2 t' i hi)

/-! ## Section 1: Structured `MProg` Language and Relocatable Compiler -/

/-- Structured imperative multi-tape program over `k` tapes and alphabet `Fin alpha`. -/
inductive MProg (k alpha : Nat) : Type where
  | skip
  | modify (t : Fin k) (w : Fin alpha -> Fin alpha) (mv : Fin alpha -> Move)
  | seq (p1 p2 : MProg k alpha)
  | branchSym (t : Fin k) (f : Fin alpha -> MProg k alpha)
  | condStart (t : Fin k) (pZ pP : MProg k alpha)
  | whileSym (t : Fin k) (pred : Fin alpha -> Bool) (body : MProg k alpha)
  | whilePos (t : Fin k) (body : MProg k alpha)
  | choose (p1 p2 : MProg k alpha)

/-- Writes symbol `v` under head `t` without moving. -/
def MProg.write {k alpha : Nat} (t : Fin k) (v : Fin alpha) : MProg k alpha :=
  .modify t (fun _ => v) (fun _ => .stay)

/-- Moves head `t` in direction `mv` without modifying the cell symbol. -/
def MProg.move {k alpha : Nat} (t : Fin k) (mv : Move) : MProg k alpha :=
  .modify t (fun a => a) (fun _ => mv)

/-- Branches on a boolean predicate of the symbol currently under head `t`. -/
def MProg.cond {k alpha : Nat} (t : Fin k) (pred : Fin alpha -> Bool)
    (pT pF : MProg k alpha) : MProg k alpha :=
  .branchSym t (fun a => if pred a then pT else pF)

/-- Returns `true` iff every branch of `p` is deterministic (no `choose`). -/
def MProg.isDet {k alpha : Nat} : MProg k alpha -> Bool
  | .skip => true
  | .modify _ _ _ => true
  | .seq p1 p2 => p1.isDet && p2.isDet
  | .branchSym _ f => (List.finRange alpha).all (fun a => (f a).isDet)
  | .condStart _ pZ pP => pZ.isDet && pP.isDet
  | .whileSym _ _ body => body.isDet
  | .whilePos _ body => body.isDet
  | .choose _ _ => false

/-- Determinism preservation for `MProg.cond`. -/
theorem MProg.cond_isDet {k alpha : Nat} {t : Fin k} {pred : Fin alpha -> Bool}
    {pT pF : MProg k alpha} (hT : pT.isDet = true) (hF : pF.isDet = true) :
    (MProg.cond t pred pT pF).isDet = true := by
  dsimp only [MProg.cond, MProg.isDet]; rw [List.all_eq_true]
  intro a _; cases pred a <;> assumption

/-- Big-step space-bounded evaluation relation for `MProg`. -/
inductive EvalMProg {k alpha : Nat} (S : Nat) :
    MProg k alpha -> MState k alpha -> MState k alpha -> Prop where
  | skip {st : MState k alpha} : st.InSpace S -> EvalMProg S .skip st st
  | modify {t : Fin k} {w : Fin alpha -> Fin alpha} {mv : Fin alpha -> Move} {st : MState k alpha} :
      st.InSpace S -> applyMove (st.heads t) (mv (st.read t)) < S ->
      EvalMProg S (.modify t w mv) st (st.stepTape t (w (st.read t)) (mv (st.read t)))
  | seq {p1 p2 : MProg k alpha} {st1 st2 st3 : MState k alpha} :
      EvalMProg S p1 st1 st2 -> EvalMProg S p2 st2 st3 -> EvalMProg S (.seq p1 p2) st1 st3
  | branchSym {t : Fin k} {f : Fin alpha -> MProg k alpha} {st st' : MState k alpha} :
      st.InSpace S -> EvalMProg S (f (st.read t)) st st' -> EvalMProg S (.branchSym t f) st st'
  | condStartZero {t : Fin k} {pZ pP : MProg k alpha} {st st' : MState k alpha} :
      st.InSpace S -> st.heads t = 0 -> EvalMProg S pZ st st' ->
      EvalMProg S (.condStart t pZ pP) st st'
  | condStartPos {t : Fin k} {pZ pP : MProg k alpha} {st st' : MState k alpha} :
      st.InSpace S -> Not (st.heads t = 0) -> EvalMProg S pP st st' ->
      EvalMProg S (.condStart t pZ pP) st st'
  | whileSymDone {t : Fin k} {pred : Fin alpha -> Bool} {body : MProg k alpha} {st : MState k alpha} :
      st.InSpace S -> pred (st.read t) = false -> EvalMProg S (.whileSym t pred body) st st
  | whileSymStep {t : Fin k} {pred : Fin alpha -> Bool} {body : MProg k alpha}
      {st1 st2 st3 : MState k alpha} :
      st1.InSpace S -> pred (st1.read t) = true ->
      EvalMProg S body st1 st2 -> EvalMProg S (.whileSym t pred body) st2 st3 ->
      EvalMProg S (.whileSym t pred body) st1 st3
  | whilePosDone {t : Fin k} {body : MProg k alpha} {st : MState k alpha} :
      st.InSpace S -> st.heads t = 0 -> EvalMProg S (.whilePos t body) st st
  | whilePosStep {t : Fin k} {body : MProg k alpha} {st1 st2 st3 : MState k alpha} :
      st1.InSpace S -> Not (st1.heads t = 0) ->
      EvalMProg S body st1 st2 -> EvalMProg S (.whilePos t body) st2 st3 ->
      EvalMProg S (.whilePos t body) st1 st3
  | chooseLeft {p1 p2 : MProg k alpha} {st st' : MState k alpha} :
      st.InSpace S -> EvalMProg S p1 st st' -> EvalMProg S (.choose p1 p2) st st'
  | chooseRight {p1 p2 : MProg k alpha} {st st' : MState k alpha} :
      st.InSpace S -> EvalMProg S p2 st st' -> EvalMProg S (.choose p1 p2) st st'

/-- Derived big-step rule for `MProg.write`. -/
theorem EvalMProg.write {k alpha S : Nat} {t : Fin k} {v : Fin alpha} {st : MState k alpha}
    (hsp : st.InSpace S) : EvalMProg S (.write t v) st (st.write t v) := by
  have heq : st.stepTape t v .stay = st.write t v := by
    cases st; dsimp only [MState.stepTape, MState.move, applyMove]; congr 1
    funext t'; by_cases h : t' = t
    . subst h; exact ite_eq_left rfl
    . exact ite_eq_right h
  rw [<- heq]; exact EvalMProg.modify hsp (hsp.1 t)

/-- Derived big-step rule for `MProg.move`. -/
theorem EvalMProg.move {k alpha S : Nat} {t : Fin k} {mv : Move} {st : MState k alpha}
    (hsp : st.InSpace S) (hmv : applyMove (st.heads t) mv < S) :
    EvalMProg S (.move t mv) st (st.move t mv) := by
  have heq : st.stepTape t (st.read t) mv = st.move t mv := by
    dsimp only [MState.stepTape, MState.move, MState.write, MState.read]; congr 1
    funext t'; by_cases h : t' = t
    . subst h; rw [ite_eq_left rfl, writeTape_same]
    . exact ite_eq_right h
  rw [<- heq]; exact EvalMProg.modify hsp hmv

/-- Derived big-step rule for `MProg.cond` when `pred (st.read t) = true`. -/
theorem EvalMProg.condTrue {k alpha S : Nat} {t : Fin k} {pred : Fin alpha -> Bool}
    {pT pF : MProg k alpha} {st st' : MState k alpha}
    (hsp : st.InSpace S) (hp : pred (st.read t) = true) (h : EvalMProg S pT st st') :
    EvalMProg S (.cond t pred pT pF) st st' :=
  EvalMProg.branchSym hsp (by rw [hp, ite_eq_left rfl]; exact h)

/-- Derived big-step rule for `MProg.cond` when `pred (st.read t) = false`. -/
theorem EvalMProg.condFalse {k alpha S : Nat} {t : Fin k} {pred : Fin alpha -> Bool}
    {pT pF : MProg k alpha} {st st' : MState k alpha}
    (hsp : st.InSpace S) (hp : pred (st.read t) = false) (h : EvalMProg S pF st st') :
    EvalMProg S (.cond t pred pT pF) st st' :=
  EvalMProg.branchSym hsp (by rw [hp, ite_eq_right (by decide)]; exact h)

/-- Both endpoints of any `EvalMProg S` derivation satisfy `MState.InSpace S`. -/
theorem evalMProg_inSpace {k alpha S : Nat} {p : MProg k alpha} {st1 st2 : MState k alpha}
    (h : EvalMProg S p st1 st2) : st1.InSpace S /\ st2.InSpace S := by
  induction h with
  | skip hsp => exact And.intro hsp hsp
  | @modify t _ _ st hsp hmv => exact And.intro hsp (st.inSpace_stepTape t _ _ hsp hmv)
  | seq _ _ ih1 ih2 => exact And.intro ih1.1 ih2.2
  | branchSym hsp _ ih => exact And.intro hsp ih.2
  | condStartZero hsp _ _ ih => exact And.intro hsp ih.2
  | condStartPos hsp _ _ ih => exact And.intro hsp ih.2
  | whileSymDone hsp _ => exact And.intro hsp hsp
  | whileSymStep hsp _ _ _ _ ih2 => exact And.intro hsp ih2.2
  | whilePosDone hsp _ => exact And.intro hsp hsp
  | whilePosStep hsp _ _ _ _ ih2 => exact And.intro hsp ih2.2
  | chooseLeft hsp _ ih => exact And.intro hsp ih.2
  | chooseRight hsp _ ih => exact And.intro hsp ih.2

/-- Monotonicity of `EvalMProg` with respect to the space bound `S`. -/
theorem evalMProg_mono {k alpha S1 S2 : Nat} {p : MProg k alpha} {st1 st2 : MState k alpha}
    (hle : S1 <= S2) (h : EvalMProg S1 p st1 st2) : EvalMProg S2 p st1 st2 := by
  induction h with
  | skip hsp => exact EvalMProg.skip (MState.inSpace_mono hle hsp)
  | modify hsp hmv => exact EvalMProg.modify (MState.inSpace_mono hle hsp) (Nat.lt_of_lt_of_le hmv hle)
  | seq _ _ ih1 ih2 => exact EvalMProg.seq ih1 ih2
  | branchSym hsp _ ih => exact EvalMProg.branchSym (MState.inSpace_mono hle hsp) ih
  | condStartZero hsp hz _ ih => exact EvalMProg.condStartZero (MState.inSpace_mono hle hsp) hz ih
  | condStartPos hsp hp _ ih => exact EvalMProg.condStartPos (MState.inSpace_mono hle hsp) hp ih
  | whileSymDone hsp hp => exact EvalMProg.whileSymDone (MState.inSpace_mono hle hsp) hp
  | whileSymStep hsp hp _ _ ih1 ih2 => exact EvalMProg.whileSymStep (MState.inSpace_mono hle hsp) hp ih1 ih2
  | whilePosDone hsp hz => exact EvalMProg.whilePosDone (MState.inSpace_mono hle hsp) hz
  | whilePosStep hsp hp _ _ ih1 ih2 => exact EvalMProg.whilePosStep (MState.inSpace_mono hle hsp) hp ih1 ih2
  | chooseLeft hsp _ ih => exact EvalMProg.chooseLeft (MState.inSpace_mono hle hsp) ih
  | chooseRight hsp _ ih => exact EvalMProg.chooseRight (MState.inSpace_mono hle hsp) ih

private theorem isDet_branchSym_of_all {k alpha : Nat} {t : Fin k} {f : Fin alpha -> MProg k alpha}
    (hdet : (MProg.branchSym t f).isDet = true) (a : Fin alpha) : (f a).isDet = true := by
  dsimp only [MProg.isDet] at hdet; rw [List.all_eq_true] at hdet; exact hdet a (List.mem_finRange a)

/-- Deterministic `MProg` evaluation produces a unique output state. -/
theorem evalMProg_det {k alpha S : Nat} {p : MProg k alpha} {st st1 st2 : MState k alpha}
    (hdet : p.isDet = true) (h1 : EvalMProg S p st st1) (h2 : EvalMProg S p st st2) :
    st1 = st2 := by
  induction h1 generalizing st2 with
  | skip _ => cases h2; rfl
  | modify _ _ => cases h2; rfl
  | seq _ _ ih1 ih2 =>
    dsimp only [MProg.isDet] at hdet; rw [Bool.and_eq_true] at hdet
    cases h2 with | seq hb1 hb2 => have hm := ih1 hdet.1 hb1; subst hm; exact ih2 hdet.2 hb2
  | branchSym _ _ ih => cases h2 with | branchSym _ hb => exact ih (isDet_branchSym_of_all hdet _) hb
  | condStartZero _ hz _ ih =>
    dsimp only [MProg.isDet] at hdet; rw [Bool.and_eq_true] at hdet
    cases h2 with | condStartZero _ _ hb => exact ih hdet.1 hb | condStartPos _ hnz _ => exact absurd hz hnz
  | condStartPos _ hnz _ ih =>
    dsimp only [MProg.isDet] at hdet; rw [Bool.and_eq_true] at hdet
    cases h2 with | condStartZero _ hz _ => exact absurd hz hnz | condStartPos _ _ hb => exact ih hdet.2 hb
  | whileSymDone _ hp => cases h2 with | whileSymDone _ _ => rfl | whileSymStep _ hpt _ _ => rw [hp] at hpt; cases hpt
  | whileSymStep _ hp _ _ ih1 ih2 =>
    dsimp only [MProg.isDet] at hdet
    cases h2 with
    | whileSymDone _ hpf => rw [hp] at hpf; cases hpf
    | whileSymStep _ _ hb1 hb2 => have hm := ih1 hdet hb1; subst hm; exact ih2 hdet hb2
  | whilePosDone _ hz => cases h2 with | whilePosDone _ _ => rfl | whilePosStep _ hnz _ _ => exact absurd hz hnz
  | whilePosStep _ hnz _ _ ih1 ih2 =>
    dsimp only [MProg.isDet] at hdet
    cases h2 with
    | whilePosDone _ hz => exact absurd hz hnz
    | whilePosStep _ _ hb1 hb2 => have hm := ih1 hdet hb1; subst hm; exact ih2 hdet hb2
  | chooseLeft _ _ => dsimp only [MProg.isDet] at hdet; cases hdet
  | chooseRight _ _ => dsimp only [MProg.isDet] at hdet; cases hdet

/-! ### Relocatable Compiler `compileProg` -/

/-- Relocates target PC `dst` from a local block `[0, oldExit)` placed at `off` to exit `newExit`. -/
def relocPC (off oldExit newExit dst : Nat) : Nat :=
  if dst = oldExit then newExit else off + dst

/-- Relocates every target PC inside a single `RawInstr`. -/
def relocInstr {k alpha : Nat} (off oldExit newExit : Nat) :
    RawInstr k alpha -> RawInstr k alpha
  | .halt acc => .halt acc
  | .act t fn =>
    .act t (fun a =>
      let tr := fn a
      { writeSym := tr.writeSym, move := tr.move, nextPC := relocPC off oldExit newExit tr.nextPC })
  | .branchStart t nZ nP =>
    .branchStart t (relocPC off oldExit newExit nZ) (relocPC off oldExit newExit nP)
  | .choose nF nT =>
    .choose (relocPC off oldExit newExit nF) (relocPC off oldExit newExit nT)

/-- Relocates every instruction in a compiled `RawInstr` list. -/
def relocCode {k alpha : Nat} (off oldExit newExit : Nat)
    (code : List (RawInstr k alpha)) : List (RawInstr k alpha) :=
  code.map (relocInstr off oldExit newExit)

private def packTwo {k alpha : Nat} (head : Nat -> Nat -> RawInstr k alpha)
    (c1 c2 : List (RawInstr k alpha)) : List (RawInstr k alpha) :=
  let exitPC := 1 + c1.length + c2.length
  [head (relocPC 1 c1.length exitPC 0) (relocPC (1 + c1.length) c2.length exitPC 0)] ++
    relocCode 1 c1.length exitPC c1 ++ relocCode (1 + c1.length) c2.length exitPC c2

private def packWhile {k alpha : Nat} (head : Nat -> Nat -> RawInstr k alpha)
    (b : List (RawInstr k alpha)) : List (RawInstr k alpha) :=
  [head (relocPC 1 b.length 0 0) (1 + b.length)] ++ relocCode 1 b.length 0 b

private def branchOff {k alpha : Nat} (f : Fin alpha -> List (RawInstr k alpha)) : Nat -> Nat
  | 0 => 1
  | j + 1 => branchOff f j + if h : j < alpha then (f (Fin.mk j h)).length else 0

private def packBranchesAux {k alpha : Nat} (f : Fin alpha -> List (RawInstr k alpha))
    (exitPC : Nat) : Nat -> List (RawInstr k alpha)
  | 0 => []
  | j + 1 =>
    packBranchesAux f exitPC j ++
      if h : j < alpha then relocCode (branchOff f j) (f (Fin.mk j h)).length exitPC (f (Fin.mk j h)) else []

private def packBranches {k alpha : Nat} (t : Fin k)
    (f : Fin alpha -> List (RawInstr k alpha)) : List (RawInstr k alpha) :=
  let exitPC := branchOff f alpha
  [.act t (fun a =>
    { writeSym := a, move := .stay,
      nextPC := relocPC (branchOff f a.val) (f a).length exitPC 0 })] ++
    packBranchesAux f exitPC alpha

/-- Compiles a structured `MProg` into a relocatable `RawInstr` block with entry `0` and exit `length`. -/
def compileProg {k alpha : Nat} : MProg k alpha -> List (RawInstr k alpha)
  | .skip => []
  | .modify t w mv => [.act t (fun a => { writeSym := w a, move := mv a, nextPC := 1 })]
  | .seq p1 p2 =>
    let c1 := compileProg p1
    let c2 := compileProg p2
    c1 ++ relocCode c1.length c2.length (c1.length + c2.length) c2
  | .branchSym t f => packBranches t (fun a => compileProg (f a))
  | .condStart t pZ pP => packTwo (fun eZ eP => .branchStart t eZ eP) (compileProg pZ) (compileProg pP)
  | .whileSym t pred body =>
    packWhile (fun eB eX => .act t (fun a => { writeSym := a, move := .stay, nextPC := if pred a then eB else eX }))
      (compileProg body)
  | .whilePos t body => packWhile (fun eB eX => .branchStart t eX eB) (compileProg body)
  | .choose p1 p2 => packTwo (fun e1 e2 => .choose e1 e2) (compileProg p1) (compileProg p2)

private def InstrWF {k alpha : Nat} (maxPC : Nat) : RawInstr k alpha -> Prop
  | .halt _ => False
  | .act _ fn => forall a, (fn a).nextPC <= maxPC
  | .branchStart _ nZ nP => nZ <= maxPC /\ nP <= maxPC
  | .choose nF nT => nF <= maxPC /\ nT <= maxPC

private theorem relocPC_le {off oldExit newExit maxPC dst : Nat}
    (hdst : dst <= oldExit) (hoff : off + oldExit <= maxPC) (hnew : newExit <= maxPC) :
    relocPC off oldExit newExit dst <= maxPC := by
  dsimp only [relocPC]; by_cases h : dst = oldExit
  . rw [ite_eq_left h]; exact hnew
  . rw [ite_eq_right h]; omega

private theorem relocInstr_wf {k alpha : Nat} {off oldExit newExit maxPC : Nat}
    {ins : RawInstr k alpha} (hwf : InstrWF oldExit ins)
    (hoff : off + oldExit <= maxPC) (hnew : newExit <= maxPC) :
    InstrWF maxPC (relocInstr off oldExit newExit ins) := by
  cases ins with
  | halt _ => exact False.elim hwf
  | act _ _ => intro a; exact relocPC_le (hwf a) hoff hnew
  | branchStart _ _ _ => exact And.intro (relocPC_le hwf.1 hoff hnew) (relocPC_le hwf.2 hoff hnew)
  | choose _ _ => exact And.intro (relocPC_le hwf.1 hoff hnew) (relocPC_le hwf.2 hoff hnew)

private theorem relocPC_comp {off outerLen exitPC off2 len2 newExit2 dst : Nat}
    (hdst : dst <= len2) (hbound : off2 + len2 <= outerLen) :
    relocPC off outerLen exitPC (relocPC off2 len2 newExit2 dst) =
      relocPC (off + off2) len2 (relocPC off outerLen exitPC newExit2) dst := by
  dsimp only [relocPC]; by_cases h : dst = len2
  . rw [ite_eq_left h, ite_eq_left h]
  . rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by omega), Nat.add_assoc]

private theorem relocInstr_comp {k alpha : Nat} {off outerLen exitPC off2 len2 newExit2 : Nat}
    {ins : RawInstr k alpha} (hwf : InstrWF len2 ins) (hbound : off2 + len2 <= outerLen) :
    relocInstr off outerLen exitPC (relocInstr off2 len2 newExit2 ins) =
      relocInstr (off + off2) len2 (relocPC off outerLen exitPC newExit2) ins := by
  cases ins with
  | halt _ => exact False.elim hwf
  | act _ _ => dsimp only [relocInstr]; congr 1; funext a; congr 1; exact relocPC_comp (hwf a) hbound
  | branchStart _ _ _ => dsimp only [relocInstr]; rw [relocPC_comp hwf.1 hbound, relocPC_comp hwf.2 hbound]
  | choose _ _ => dsimp only [relocInstr]; rw [relocPC_comp hwf.1 hbound, relocPC_comp hwf.2 hbound]

private theorem relocInstr_isDet {k alpha : Nat} (off oldExit newExit : Nat)
    (ins : RawInstr k alpha) : (relocInstr off oldExit newExit ins).isDet = ins.isDet := by
  cases ins <;> rfl

private theorem relocInstr_id {k alpha : Nat} {len : Nat} {ins : RawInstr k alpha}
    (hwf : InstrWF len ins) : relocInstr 0 len len ins = ins := by
  have hpc : forall d, d <= len -> relocPC 0 len len d = d := by
    intro d hd; dsimp only [relocPC]; by_cases h : d = len
    . rw [ite_eq_left h]; exact h.symm
    . rw [ite_eq_right h, Nat.zero_add]
  cases ins with
  | halt _ => exact False.elim hwf
  | act _ _ => dsimp only [relocInstr]; congr 1; funext a; rw [hpc _ (hwf a)]
  | branchStart _ _ _ => dsimp only [relocInstr]; rw [hpc _ hwf.1, hpc _ hwf.2]
  | choose _ _ => dsimp only [relocInstr]; rw [hpc _ hwf.1, hpc _ hwf.2]

private theorem packTwo_length {k alpha : Nat} (head : Nat -> Nat -> RawInstr k alpha)
    (c1 c2 : List (RawInstr k alpha)) : (packTwo head c1 c2).length = 1 + c1.length + c2.length := by
  dsimp only [packTwo, relocCode]; simp only [List.length_append, List.length_singleton, List.length_map]

private theorem packTwo_get0 {k alpha : Nat} (head : Nat -> Nat -> RawInstr k alpha)
    (c1 c2 : List (RawInstr k alpha)) :
    (packTwo head c1 c2)[0]? =
      some (head (relocPC 1 c1.length (1 + c1.length + c2.length) 0)
        (relocPC (1 + c1.length) c2.length (1 + c1.length + c2.length) 0)) := by
  dsimp only [packTwo]; rw [List.append_assoc]; rfl

private theorem packTwo_get_left {k alpha : Nat} (head : Nat -> Nat -> RawInstr k alpha)
    (c1 c2 : List (RawInstr k alpha)) (i : Nat) (ins : RawInstr k alpha) (hget : c1[i]? = some ins) :
    (packTwo head c1 c2)[1 + i]? = some (relocInstr 1 c1.length (1 + c1.length + c2.length) ins) := by
  have hi : i < c1.length := by
    by_cases h : i < c1.length
    . exact h
    . rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  dsimp only [packTwo]; rw [List.append_assoc]
  rw [List.getElem?_append_right (by rw [List.length_singleton]; omega), List.length_singleton,
      Nat.add_sub_cancel_left 1 i]
  rw [List.getElem?_append_left (by dsimp only [relocCode]; rw [List.length_map]; exact hi)]
  dsimp only [relocCode]; rw [List.getElem?_map, hget]; rfl

private theorem packTwo_get_right {k alpha : Nat} (head : Nat -> Nat -> RawInstr k alpha)
    (c1 c2 : List (RawInstr k alpha)) (i : Nat) (ins : RawInstr k alpha) (hget : c2[i]? = some ins) :
    (packTwo head c1 c2)[1 + c1.length + i]? =
      some (relocInstr (1 + c1.length) c2.length (1 + c1.length + c2.length) ins) := by
  dsimp only [packTwo]; rw [List.append_assoc]
  rw [List.getElem?_append_right (by rw [List.length_singleton]; omega), List.length_singleton]
  have h1 : 1 + c1.length + i - 1 = c1.length + i := by omega
  rw [h1, List.getElem?_append_right (by dsimp only [relocCode]; rw [List.length_map]; omega)]
  dsimp only [relocCode]; rw [List.length_map, List.getElem?_map, Nat.add_sub_cancel_left c1.length i, hget]; rfl

private theorem packTwo_cases {k alpha : Nat} (head : Nat -> Nat -> RawInstr k alpha)
    (c1 c2 : List (RawInstr k alpha)) {i : Nat} {ins : RawInstr k alpha}
    (h : (packTwo head c1 c2)[i]? = some ins) :
    ins = head (relocPC 1 c1.length (1 + c1.length + c2.length) 0)
        (relocPC (1 + c1.length) c2.length (1 + c1.length + c2.length) 0) \/
    (exists (j : Nat) (ins0 : RawInstr k alpha),
      c1[j]? = some ins0 /\ ins = relocInstr 1 c1.length (1 + c1.length + c2.length) ins0) \/
    (exists (j : Nat) (ins0 : RawInstr k alpha),
      c2[j]? = some ins0 /\ ins = relocInstr (1 + c1.length) c2.length (1 + c1.length + c2.length) ins0) := by
  cases i with
  | zero => rw [packTwo_get0] at h; injection h with h; exact Or.inl h.symm
  | succ j =>
    dsimp only [packTwo] at h; rw [List.append_assoc] at h
    rw [List.getElem?_append_right (by rw [List.length_singleton]; omega), List.length_singleton,
        Nat.add_sub_cancel j 1] at h
    by_cases hj : j < c1.length
    . rw [List.getElem?_append_left (by dsimp only [relocCode]; rw [List.length_map]; exact hj)] at h
      dsimp only [relocCode] at h; rw [List.getElem?_map] at h
      cases hg : c1[j]? with
      | none => rw [hg] at h; cases h
      | some ins0 =>
        rw [hg] at h; injection h with h
        exact Or.inr (Or.inl (Exists.intro j (Exists.intro ins0 (And.intro hg h.symm))))
    . rw [List.getElem?_append_right (by dsimp only [relocCode]; rw [List.length_map]; omega)] at h
      dsimp only [relocCode] at h; rw [List.length_map, List.getElem?_map] at h
      cases hg : c2[j - c1.length]? with
      | none => rw [hg] at h; cases h
      | some ins0 =>
        rw [hg] at h; injection h with h
        exact Or.inr (Or.inr (Exists.intro (j - c1.length) (Exists.intro ins0 (And.intro hg h.symm))))

private theorem packWhile_length {k alpha : Nat} (head : Nat -> Nat -> RawInstr k alpha)
    (b : List (RawInstr k alpha)) : (packWhile head b).length = 1 + b.length := by
  dsimp only [packWhile, relocCode]; simp only [List.length_append, List.length_singleton, List.length_map]

private theorem packWhile_get0 {k alpha : Nat} (head : Nat -> Nat -> RawInstr k alpha)
    (b : List (RawInstr k alpha)) :
    (packWhile head b)[0]? = some (head (relocPC 1 b.length 0 0) (1 + b.length)) := rfl

private theorem packWhile_get_body {k alpha : Nat} (head : Nat -> Nat -> RawInstr k alpha)
    (b : List (RawInstr k alpha)) (i : Nat) (ins : RawInstr k alpha) (hget : b[i]? = some ins) :
    (packWhile head b)[1 + i]? = some (relocInstr 1 b.length 0 ins) := by
  dsimp only [packWhile]
  rw [List.getElem?_append_right (by rw [List.length_singleton]; omega), List.length_singleton,
      Nat.add_sub_cancel_left 1 i]
  dsimp only [relocCode]; rw [List.getElem?_map, hget]; rfl

private theorem packWhile_cases {k alpha : Nat} (head : Nat -> Nat -> RawInstr k alpha)
    (b : List (RawInstr k alpha)) {i : Nat} {ins : RawInstr k alpha}
    (h : (packWhile head b)[i]? = some ins) :
    ins = head (relocPC 1 b.length 0 0) (1 + b.length) \/
    (exists (j : Nat) (ins0 : RawInstr k alpha), b[j]? = some ins0 /\ ins = relocInstr 1 b.length 0 ins0) := by
  cases i with
  | zero => rw [packWhile_get0] at h; injection h with h; exact Or.inl h.symm
  | succ j =>
    dsimp only [packWhile] at h
    rw [List.getElem?_append_right (by rw [List.length_singleton]; omega), List.length_singleton,
        Nat.add_sub_cancel j 1] at h
    dsimp only [relocCode] at h; rw [List.getElem?_map] at h
    cases hg : b[j]? with
    | none => rw [hg] at h; cases h
    | some ins0 =>
      rw [hg] at h; injection h with h
      exact Or.inr (Exists.intro j (Exists.intro ins0 (And.intro hg h.symm)))

private theorem branchOff_pos {k alpha : Nat} (f : Fin alpha -> List (RawInstr k alpha)) :
    forall m, 1 <= branchOff f m := by
  intro m; induction m with | zero => exact Nat.le_refl 1 | succ m ih => dsimp only [branchOff]; omega

private theorem branchOff_mono {k alpha : Nat} (f : Fin alpha -> List (RawInstr k alpha))
    {m1 m2 : Nat} (hle : m1 <= m2) : branchOff f m1 <= branchOff f m2 := by
  induction hle with | refl => exact Nat.le_refl _ | step _ ih => dsimp only [branchOff]; omega

private theorem packBranchesAux_length {k alpha : Nat} (f : Fin alpha -> List (RawInstr k alpha))
    (exitPC : Nat) : forall m, (packBranchesAux f exitPC m).length = branchOff f m - 1 := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [packBranchesAux, branchOff]; rw [List.length_append, ih]
    have hpos := branchOff_pos f m
    by_cases h : m < alpha
    . rw [dite_left h, dite_left h]; dsimp only [relocCode]; rw [List.length_map]; omega
    . rw [dite_right h, dite_right h]; simp only [List.length_nil]; omega

private theorem packBranches_length {k alpha : Nat} (t : Fin k)
    (f : Fin alpha -> List (RawInstr k alpha)) : (packBranches t f).length = branchOff f alpha := by
  dsimp only [packBranches]; rw [List.length_append, List.length_singleton, packBranchesAux_length]
  have hpos := branchOff_pos f alpha; omega

private theorem packBranchesAux_getElem? {k alpha : Nat} (f : Fin alpha -> List (RawInstr k alpha))
    (exitPC : Nat) (a : Fin alpha) (i : Nat) (hi : i < (f a).length) :
    forall m, a.val < m ->
      (packBranchesAux f exitPC m)[branchOff f a.val - 1 + i]? =
        some (relocInstr (branchOff f a.val) (f a).length exitPC (f a)[i]) := by
  intro m; induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro hm; dsimp only [packBranchesAux]
    by_cases heq : a.val = m
    . have ha : Fin.mk m (by omega) = a := Fin.ext heq.symm
      rw [dite_left (by omega : m < alpha), ha]
      rw [List.getElem?_append_right (by rw [packBranchesAux_length, heq]; omega), packBranchesAux_length, heq]
      have hsub : branchOff f m - 1 + i - (branchOff f m - 1) = i := by omega
      rw [hsub]; dsimp only [relocCode]; rw [List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    . have hbound : branchOff f a.val - 1 + i < (packBranchesAux f exitPC m).length := by
        rw [packBranchesAux_length]
        have h1 := branchOff_mono f (by omega : a.val + 1 <= m)
        have h2 : branchOff f (a.val + 1) = branchOff f a.val + (f a).length := by
          dsimp only [branchOff]; rw [dite_left a.isLt]
        have hpos := branchOff_pos f a.val; omega
      rw [List.getElem?_append_left hbound]; exact ih (by omega)

private theorem packBranches_getElem? {k alpha : Nat} (t : Fin k)
    (f : Fin alpha -> List (RawInstr k alpha)) (a : Fin alpha) (i : Nat) (hi : i < (f a).length) :
    (packBranches t f)[branchOff f a.val + i]? =
      some (relocInstr (branchOff f a.val) (f a).length (branchOff f alpha) (f a)[i]) := by
  dsimp only [packBranches]; have hpos := branchOff_pos f a.val
  rw [List.getElem?_append_right (by rw [List.length_singleton]; omega), List.length_singleton]
  have hidx : branchOff f a.val + i - 1 = branchOff f a.val - 1 + i := by omega
  rw [hidx]; exact packBranchesAux_getElem? f (branchOff f alpha) a i hi alpha a.isLt

private theorem packBranches_cases {k alpha : Nat} (t : Fin k)
    (f : Fin alpha -> List (RawInstr k alpha)) {i : Nat} {ins : RawInstr k alpha}
    (h : (packBranches t f)[i]? = some ins) :
    ins = .act t (fun a => MTMStep.mk a .stay
        (relocPC (branchOff f a.val) (f a).length (branchOff f alpha) 0)) \/
    exists (a : Fin alpha) (j : Nat) (ins0 : RawInstr k alpha),
      (f a)[j]? = some ins0 /\ ins = relocInstr (branchOff f a.val) (f a).length (branchOff f alpha) ins0 := by
  cases i with
  | zero => dsimp only [packBranches] at h; injection h with h; exact Or.inl h.symm
  | succ j =>
    dsimp only [packBranches] at h
    rw [List.getElem?_append_right (by rw [List.length_singleton]; omega), List.length_singleton,
        Nat.add_sub_cancel j 1] at h
    have haux : forall (m idx : Nat), m <= alpha ->
        (packBranchesAux f (branchOff f alpha) m)[idx]? = some ins ->
        exists (a : Fin alpha) (q : Nat) (ins0 : RawInstr k alpha),
          (f a)[q]? = some ins0 /\ ins = relocInstr (branchOff f a.val) (f a).length (branchOff f alpha) ins0 := by
      intro m; induction m with
      | zero => intro _ _ hx; cases hx
      | succ m ihm =>
        intro idx hm hx; dsimp only [packBranchesAux] at hx; rw [dite_left (by omega : m < alpha)] at hx
        by_cases hlt : idx < (packBranchesAux f (branchOff f alpha) m).length
        . rw [List.getElem?_append_left hlt] at hx; exact ihm idx (by omega) hx
        . rw [List.getElem?_append_right (by omega)] at hx
          dsimp only [relocCode] at hx; rw [List.getElem?_map] at hx
          let a : Fin alpha := Fin.mk m (by omega)
          cases hg : (f a)[idx - (packBranchesAux f (branchOff f alpha) m).length]? with
          | none => rw [hg] at hx; cases hx
          | some ins1 =>
            rw [hg] at hx; injection hx with hx
            exact Exists.intro a (Exists.intro _ (Exists.intro ins1 (And.intro hg hx.symm)))
    exact Or.inr (haux alpha j (Nat.le_refl alpha) h)

private theorem compileProg_wf {k alpha : Nat} (p : MProg k alpha) :
    forall (i : Nat) (ins : RawInstr k alpha),
      (compileProg p)[i]? = some ins -> InstrWF (compileProg p).length ins := by
  induction p with
  | skip => intro _ _ h; cases h
  | modify _ _ _ =>
    intro i ins h; cases i with
    | zero => injection h with h; subst h; intro _; exact Nat.le_refl 1
    | succ _ => cases h
  | seq p1 p2 ih1 ih2 =>
    intro i ins h; dsimp only [compileProg] at h |-
    rw [List.length_append]; dsimp only [relocCode]; rw [List.length_map]
    by_cases hi : i < (compileProg p1).length
    . rw [List.getElem?_append_left hi] at h; have hw := ih1 i ins h
      cases ins with
      | halt _ => exact False.elim hw
      | act _ _ => intro a; exact Nat.le_trans (hw a) (Nat.le_add_right _ _)
      | branchStart _ _ _ =>
        exact And.intro (Nat.le_trans hw.1 (Nat.le_add_right _ _)) (Nat.le_trans hw.2 (Nat.le_add_right _ _))
      | choose _ _ =>
        exact And.intro (Nat.le_trans hw.1 (Nat.le_add_right _ _)) (Nat.le_trans hw.2 (Nat.le_add_right _ _))
    . rw [List.getElem?_append_right (by omega)] at h
      dsimp only [relocCode] at h; rw [List.getElem?_map] at h
      cases hg : (compileProg p2)[i - (compileProg p1).length]? with
      | none => rw [hg] at h; cases h
      | some ins0 =>
        rw [hg] at h; injection h with h; subst h
        exact relocInstr_wf (ih2 _ _ hg) (Nat.le_refl _) (Nat.le_refl _)
  | branchSym t f ih =>
    intro i ins h; dsimp only [compileProg] at h |-; rw [packBranches_length]
    cases packBranches_cases t (fun a => compileProg (f a)) h with
    | inl h0 =>
      subst h0; intro a; dsimp only []
      have hb : branchOff (fun b => compileProg (f b)) a.val + (compileProg (f a)).length <=
          branchOff (fun b => compileProg (f b)) alpha := by
        have h1 := branchOff_mono (fun b => compileProg (f b)) a.isLt
        dsimp only [branchOff] at h1; rw [dite_left a.isLt] at h1; exact h1
      exact relocPC_le (Nat.zero_le _) hb (Nat.le_refl _)
    | inr hsub =>
      cases hsub with | intro a ha => cases ha with | intro j hj => cases hj with | intro ins0 h0 =>
      rw [h0.2]
      have hb : branchOff (fun b => compileProg (f b)) a.val + (compileProg (f a)).length <=
          branchOff (fun b => compileProg (f b)) alpha := by
        have h1 := branchOff_mono (fun b => compileProg (f b)) a.isLt
        dsimp only [branchOff] at h1; rw [dite_left a.isLt] at h1; exact h1
      exact relocInstr_wf (ih a j ins0 h0.1) hb (Nat.le_refl _)
  | condStart _ pZ pP ihZ ihP =>
    intro i ins h; dsimp only [compileProg] at h |-; rw [packTwo_length]
    cases packTwo_cases _ (compileProg pZ) (compileProg pP) h with
    | inl h0 =>
      subst h0; exact And.intro (relocPC_le (Nat.zero_le _) (by omega) (Nat.le_refl _))
        (relocPC_le (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _))
    | inr hr => cases hr with
      | inl h1 =>
        cases h1 with | intro j hj => cases hj with | intro ins0 h0 =>
        rw [h0.2]; exact relocInstr_wf (ihZ j ins0 h0.1) (by omega) (Nat.le_refl _)
      | inr h2 =>
        cases h2 with | intro j hj => cases hj with | intro ins0 h0 =>
        rw [h0.2]; exact relocInstr_wf (ihP j ins0 h0.1) (Nat.le_refl _) (Nat.le_refl _)
  | whileSym _ pred body ih =>
    intro i ins h; dsimp only [compileProg] at h |-; rw [packWhile_length]
    cases packWhile_cases _ (compileProg body) h with
    | inl h0 =>
      subst h0; intro a; dsimp only []
      cases pred a
      . exact Nat.le_refl _
      . exact relocPC_le (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_le _)
    | inr h1 =>
      cases h1 with | intro j hj => cases hj with | intro ins0 h0 =>
      rw [h0.2]; exact relocInstr_wf (ih j ins0 h0.1) (Nat.le_refl _) (Nat.zero_le _)
  | whilePos _ body ih =>
    intro i ins h; dsimp only [compileProg] at h |-; rw [packWhile_length]
    cases packWhile_cases _ (compileProg body) h with
    | inl h0 => subst h0; exact And.intro (Nat.le_refl _) (relocPC_le (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_le _))
    | inr h1 =>
      cases h1 with | intro j hj => cases hj with | intro ins0 h0 =>
      rw [h0.2]; exact relocInstr_wf (ih j ins0 h0.1) (Nat.le_refl _) (Nat.zero_le _)
  | choose p1 p2 ih1 ih2 =>
    intro i ins h; dsimp only [compileProg] at h |-; rw [packTwo_length]
    cases packTwo_cases _ (compileProg p1) (compileProg p2) h with
    | inl h0 =>
      subst h0; exact And.intro (relocPC_le (Nat.zero_le _) (by omega) (Nat.le_refl _))
        (relocPC_le (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _))
    | inr hr => cases hr with
      | inl h1 =>
        cases h1 with | intro j hj => cases hj with | intro ins0 h0 =>
        rw [h0.2]; exact relocInstr_wf (ih1 j ins0 h0.1) (by omega) (Nat.le_refl _)
      | inr h2 =>
        cases h2 with | intro j hj => cases hj with | intro ins0 h0 =>
        rw [h0.2]; exact relocInstr_wf (ih2 j ins0 h0.1) (Nat.le_refl _) (Nat.le_refl _)

/-- Compiling a deterministic `MProg` produces exclusively deterministic `RawInstr` instructions. -/
theorem compileProg_isDet {k alpha : Nat} (p : MProg k alpha) (hdet : p.isDet = true) :
    forall (i : Nat) (ins : RawInstr k alpha), (compileProg p)[i]? = some ins -> ins.isDet = true := by
  induction p with
  | skip => intro _ _ h; cases h
  | modify _ _ _ => intro i ins h; cases i with | zero => injection h with h; subst h; rfl | succ _ => cases h
  | seq p1 p2 ih1 ih2 =>
    dsimp only [MProg.isDet] at hdet; rw [Bool.and_eq_true] at hdet
    intro i ins h; dsimp only [compileProg] at h
    by_cases hi : i < (compileProg p1).length
    . rw [List.getElem?_append_left hi] at h; exact ih1 hdet.1 i ins h
    . rw [List.getElem?_append_right (by omega)] at h
      dsimp only [relocCode] at h; rw [List.getElem?_map] at h
      cases hg : (compileProg p2)[i - (compileProg p1).length]? with
      | none => rw [hg] at h; cases h
      | some ins0 => rw [hg] at h; injection h with h; subst h; rw [relocInstr_isDet]; exact ih2 hdet.2 _ ins0 hg
  | branchSym t f ih =>
    intro i ins h; dsimp only [compileProg] at h
    cases packBranches_cases t (fun a => compileProg (f a)) h with
    | inl h0 => subst h0; rfl
    | inr hsub =>
      cases hsub with | intro a ha => cases ha with | intro j hj => cases hj with | intro ins0 h0 =>
      rw [h0.2, relocInstr_isDet]; exact ih a (isDet_branchSym_of_all hdet a) j ins0 h0.1
  | condStart _ pZ pP ihZ ihP =>
    dsimp only [MProg.isDet] at hdet; rw [Bool.and_eq_true] at hdet
    intro i ins h; dsimp only [compileProg] at h
    cases packTwo_cases _ (compileProg pZ) (compileProg pP) h with
    | inl h0 => subst h0; rfl
    | inr hr => cases hr with
      | inl h1 =>
        cases h1 with | intro j hj => cases hj with | intro ins0 h0 =>
        rw [h0.2, relocInstr_isDet]; exact ihZ hdet.1 j ins0 h0.1
      | inr h2 =>
        cases h2 with | intro j hj => cases hj with | intro ins0 h0 =>
        rw [h0.2, relocInstr_isDet]; exact ihP hdet.2 j ins0 h0.1
  | whileSym _ _ body ih =>
    intro i ins h; dsimp only [compileProg] at h
    cases packWhile_cases _ (compileProg body) h with
    | inl h0 => subst h0; rfl
    | inr h1 =>
      cases h1 with | intro j hj => cases hj with | intro ins0 h0 =>
      rw [h0.2, relocInstr_isDet]; exact ih hdet j ins0 h0.1
  | whilePos _ body ih =>
    intro i ins h; dsimp only [compileProg] at h
    cases packWhile_cases _ (compileProg body) h with
    | inl h0 => subst h0; rfl
    | inr h1 =>
      cases h1 with | intro j hj => cases hj with | intro ins0 h0 =>
      rw [h0.2, relocInstr_isDet]; exact ih hdet j ins0 h0.1
  | choose _ _ => dsimp only [MProg.isDet] at hdet; cases hdet

/-- Predicate stating that `bigCode` embeds `compileProg p` relocated at `(off, exitPC)`. -/
def BlockEmbedded {k alpha : Nat} (bigCode : List (RawInstr k alpha))
    (off exitPC : Nat) (p : MProg k alpha) : Prop :=
  forall (i : Nat) (ins : RawInstr k alpha), (compileProg p)[i]? = some ins ->
    bigCode[off + i]? = some (relocInstr off (compileProg p).length exitPC ins)

private theorem blockEmbedded_sub {k alpha : Nat} {bigCode : List (RawInstr k alpha)}
    {off exitPC off2 newExit2 : Nat} {pOuter pSub : MProg k alpha}
    (hemb : BlockEmbedded bigCode off exitPC pOuter)
    (hbound : off2 + (compileProg pSub).length <= (compileProg pOuter).length)
    (hsub : forall (i : Nat) (ins : RawInstr k alpha), (compileProg pSub)[i]? = some ins ->
      (compileProg pOuter)[off2 + i]? = some (relocInstr off2 (compileProg pSub).length newExit2 ins)) :
    BlockEmbedded bigCode (off + off2) (relocPC off (compileProg pOuter).length exitPC newExit2) pSub := by
  intro i ins hget; have h1 := hemb (off2 + i) _ (hsub i ins hget)
  rw [<- Nat.add_assoc] at h1; rw [relocInstr_comp (compileProg_wf pSub i ins hget) hbound] at h1; exact h1

private theorem blockEmbedded_packTwo_left {k alpha : Nat} {bigCode : List (RawInstr k alpha)}
    {off exitPC : Nat} {head : Nat -> Nat -> RawInstr k alpha} {pOuter p1 p2 : MProg k alpha}
    (hEq : compileProg pOuter = packTwo head (compileProg p1) (compileProg p2))
    (hemb : BlockEmbedded bigCode off exitPC pOuter) : BlockEmbedded bigCode (off + 1) exitPC p1 := by
  let l1 := (compileProg p1).length; let l2 := (compileProg p2).length
  have hlen : (compileProg pOuter).length = 1 + l1 + l2 := by rw [hEq, packTwo_length]
  have hsub := blockEmbedded_sub (pSub := p1) (off2 := 1) (newExit2 := 1 + l1 + l2) hemb (by rw [hlen]; omega)
    (fun i ins hg => by rw [hEq]; exact packTwo_get_left head _ _ i ins hg)
  have hx : relocPC off (compileProg pOuter).length exitPC (1 + l1 + l2) = exitPC := by
    rw [hlen]; dsimp only [relocPC]; exact ite_eq_left rfl
  rw [hx] at hsub; exact hsub

private theorem blockEmbedded_packTwo_right {k alpha : Nat} {bigCode : List (RawInstr k alpha)}
    {off exitPC : Nat} {head : Nat -> Nat -> RawInstr k alpha} {pOuter p1 p2 : MProg k alpha}
    (hEq : compileProg pOuter = packTwo head (compileProg p1) (compileProg p2))
    (hemb : BlockEmbedded bigCode off exitPC pOuter) :
    BlockEmbedded bigCode (off + (1 + (compileProg p1).length)) exitPC p2 := by
  let l1 := (compileProg p1).length; let l2 := (compileProg p2).length
  have hlen : (compileProg pOuter).length = 1 + l1 + l2 := by rw [hEq, packTwo_length]
  have hsub := blockEmbedded_sub (pSub := p2) (off2 := 1 + l1) (newExit2 := 1 + l1 + l2)
    hemb (by rw [hlen]; exact Nat.le_refl _)
    (fun i ins hg => by rw [hEq]; exact packTwo_get_right head _ _ i ins hg)
  have hx : relocPC off (compileProg pOuter).length exitPC (1 + l1 + l2) = exitPC := by
    rw [hlen]; dsimp only [relocPC]; exact ite_eq_left rfl
  rw [hx] at hsub; exact hsub

private theorem blockEmbedded_packWhile_body {k alpha : Nat} {bigCode : List (RawInstr k alpha)}
    {off exitPC : Nat} {head : Nat -> Nat -> RawInstr k alpha} {pOuter body : MProg k alpha}
    (hEq : compileProg pOuter = packWhile head (compileProg body))
    (hemb : BlockEmbedded bigCode off exitPC pOuter) : BlockEmbedded bigCode (off + 1) off body := by
  let lb := (compileProg body).length
  have hlen : (compileProg pOuter).length = 1 + lb := by rw [hEq, packWhile_length]
  have hsub := blockEmbedded_sub (pSub := body) (off2 := 1) (newExit2 := 0) hemb (by rw [hlen]; exact Nat.le_refl _)
    (fun i ins hg => by rw [hEq]; exact packWhile_get_body head _ i ins hg)
  have hx : relocPC off (compileProg pOuter).length exitPC 0 = off := by
    rw [hlen]; dsimp only [relocPC]; rw [ite_eq_right (by omega), Nat.add_zero]
  rw [hx] at hsub; exact hsub

private theorem blockEmbedded_seq_left {k alpha : Nat} {bigCode : List (RawInstr k alpha)}
    {off exitPC : Nat} {p1 p2 : MProg k alpha}
    (hemb : BlockEmbedded bigCode off exitPC (.seq p1 p2)) :
    BlockEmbedded bigCode off
      (relocPC (off + (compileProg p1).length) (compileProg p2).length exitPC 0) p1 := by
  let l1 := (compileProg p1).length; let l2 := (compileProg p2).length
  have hlen : (compileProg (.seq p1 p2)).length = l1 + l2 := by
    dsimp only [compileProg, relocCode, l1, l2]; rw [List.length_append, List.length_map]
  have hsub := blockEmbedded_sub (pSub := p1) (off2 := 0) (newExit2 := l1) hemb (by rw [hlen]; omega) (by
    intro i ins hget
    have hi : i < l1 := by
      by_cases h : i < l1
      . exact h
      . rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    dsimp only [compileProg]; rw [Nat.zero_add, List.getElem?_append_left hi, hget,
      relocInstr_id (compileProg_wf p1 i ins hget)])
  have hx : relocPC off (compileProg (.seq p1 p2)).length exitPC l1 = relocPC (off + l1) l2 exitPC 0 := by
    rw [hlen]; dsimp only [relocPC]; by_cases hl2 : l2 = 0
    . rw [hl2, Nat.add_zero, ite_eq_left rfl, ite_eq_left rfl]
    . rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_zero]
  rw [Nat.add_zero, hx] at hsub; exact hsub

private theorem blockEmbedded_seq_right {k alpha : Nat} {bigCode : List (RawInstr k alpha)}
    {off exitPC : Nat} {p1 p2 : MProg k alpha}
    (hemb : BlockEmbedded bigCode off exitPC (.seq p1 p2)) :
    BlockEmbedded bigCode (off + (compileProg p1).length) exitPC p2 := by
  let l1 := (compileProg p1).length; let l2 := (compileProg p2).length
  have hlen : (compileProg (.seq p1 p2)).length = l1 + l2 := by
    dsimp only [compileProg, relocCode, l1, l2]; rw [List.length_append, List.length_map]
  have hsub := blockEmbedded_sub (pSub := p2) (off2 := l1) (newExit2 := l1 + l2)
    hemb (by rw [hlen]; exact Nat.le_refl _) (by
    intro i ins hget; dsimp only [compileProg]; rw [List.getElem?_append_right (by omega)]
    dsimp only [relocCode]; rw [List.getElem?_map, Nat.add_sub_cancel_left l1 i, hget]; rfl)
  have hx : relocPC off (compileProg (.seq p1 p2)).length exitPC (l1 + l2) = exitPC := by
    rw [hlen]; dsimp only [relocPC]; exact ite_eq_left rfl
  rw [hx] at hsub; exact hsub

private theorem blockEmbedded_branchSym {k alpha : Nat} {bigCode : List (RawInstr k alpha)}
    {off exitPC : Nat} {t : Fin k} {f : Fin alpha -> MProg k alpha}
    (hemb : BlockEmbedded bigCode off exitPC (.branchSym t f)) (a : Fin alpha) :
    BlockEmbedded bigCode (off + branchOff (fun b => compileProg (f b)) a.val) exitPC (f a) := by
  let cf := fun b => compileProg (f b)
  have hlen : (compileProg (.branchSym t f)).length = branchOff cf alpha := packBranches_length t cf
  have hbound : branchOff cf a.val + (cf a).length <= (compileProg (.branchSym t f)).length := by
    rw [hlen]; have h1 := branchOff_mono cf a.isLt; dsimp only [branchOff] at h1; rw [dite_left a.isLt] at h1; exact h1
  have hsub := blockEmbedded_sub (pSub := f a) (off2 := branchOff cf a.val)
    (newExit2 := branchOff cf alpha) hemb hbound (by
    intro i ins hget
    have hi : i < (cf a).length := by
      by_cases h : i < (cf a).length
      . exact h
      . rw [List.getElem?_eq_none (by dsimp only [cf] at h; omega)] at hget; cases hget
    dsimp only [compileProg]; rw [packBranches_getElem? t cf a i hi]
    have hgi : (cf a)[i] = ins := by
      have h1 : (cf a)[i]? = some (cf a)[i] := List.getElem?_eq_getElem hi
      rw [hget] at h1; injection h1 with h1; exact h1.symm
    rw [hgi])
  have hx : relocPC off (compileProg (.branchSym t f)).length exitPC (branchOff cf alpha) = exitPC := by
    rw [hlen]; dsimp only [relocPC]; exact ite_eq_left rfl
  rw [hx] at hsub; exact hsub

private theorem relocPC_two_left (off exitPC l1 l2 : Nat) :
    relocPC off (1 + l1 + l2) exitPC (relocPC 1 l1 (1 + l1 + l2) 0) = relocPC (off + 1) l1 exitPC 0 := by
  rw [relocPC_comp (Nat.zero_le l1) (by omega)]; dsimp only [relocPC]; rw [ite_eq_left rfl]

private theorem relocPC_two_right (off exitPC l1 l2 : Nat) :
    relocPC off (1 + l1 + l2) exitPC (relocPC (1 + l1) l2 (1 + l1 + l2) 0) =
      relocPC (off + (1 + l1)) l2 exitPC 0 := by
  rw [relocPC_comp (Nat.zero_le l2) (Nat.le_refl _)]; dsimp only [relocPC]; rw [ite_eq_left rfl]

private theorem relocPC_while_body (off exitPC lb : Nat) :
    relocPC off (1 + lb) exitPC (relocPC 1 lb 0 0) = relocPC (off + 1) lb off 0 := by
  rw [relocPC_comp (Nat.zero_le lb) (Nat.le_refl _)]
  have h0 : relocPC off (1 + lb) exitPC 0 = off := by dsimp only [relocPC]; rw [ite_eq_right (by omega), Nat.add_zero]
  rw [h0]

/-- Universal soundness of `compileProg`: any `EvalMProg` derivation compiles to a `RawExec` run
    from the relocated entry PC to `exitPC`. -/
theorem compileProg_sound {k alpha S off exitPC : Nat}
    {bigCode : List (RawInstr k alpha)} {p : MProg k alpha} {st1 st2 : MState k alpha}
    (hemb : BlockEmbedded bigCode off exitPC p) (heval : EvalMProg S p st1 st2) :
    exists n : Nat,
      RawExec bigCode S n (relocPC off (compileProg p).length exitPC 0) st1 exitPC st2 := by
  induction heval generalizing off exitPC with
  | skip hsp =>
    dsimp only [compileProg, relocPC]; rw [List.length_nil, ite_eq_left rfl]; exact Exists.intro 0 (RawExec.zero hsp)
  | @modify t w mv st hsp hmv =>
    have hc := hemb 0 _ (by dsimp only [compileProg]; rfl)
    dsimp only [compileProg, relocInstr, relocPC] at hc |-
    rw [List.length_singleton, Nat.add_zero] at hc; simp only [ite_true] at hc
    rw [List.length_singleton, ite_eq_right (by decide), Nat.add_zero]
    exact Exists.intro 1 (RawExec.succ (RawStep.act hc hsp hmv) (RawExec.zero (st.inSpace_stepTape t _ _ hsp hmv)))
  | @seq p1 p2 st1 st2 st3 _ _ ih1 ih2 =>
    let l1 := (compileProg p1).length; let l2 := (compileProg p2).length
    cases ih1 (blockEmbedded_seq_left hemb) with | intro n1 hn1 =>
    cases ih2 (blockEmbedded_seq_right hemb) with | intro n2 hn2 =>
    have hentry : relocPC off (compileProg (.seq p1 p2)).length exitPC 0 =
        relocPC off l1 (relocPC (off + l1) l2 exitPC 0) 0 := by
      have hlen : (compileProg (.seq p1 p2)).length = l1 + l2 := by
        dsimp only [compileProg, relocCode, l1, l2]; rw [List.length_append, List.length_map]
      rw [hlen]; dsimp only [relocPC]; by_cases h1 : l1 = 0
      . rw [h1, Nat.zero_add, Nat.add_zero, ite_eq_left rfl]
      . rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hentry]; exact Exists.intro (n1 + n2) (hn1.trans hn2)
  | @branchSym t f st st' hsp _ ih =>
    let cf := fun b => compileProg (f b); let a := st.read t
    have hlen : (compileProg (.branchSym t f)).length = branchOff cf alpha := packBranches_length t cf
    have hpos := branchOff_pos cf alpha
    have hc := hemb 0 _ (by dsimp only [compileProg, packBranches]; rfl); rw [Nat.add_zero] at hc
    have hstep := RawStep.act hc hsp (by dsimp only [relocInstr, applyMove]; exact hsp.1 t)
    dsimp only [relocInstr] at hstep; rw [st.stepTape_noop t] at hstep
    have hbound : branchOff cf a.val + (cf a).length <= (compileProg (.branchSym t f)).length := by
      rw [hlen]; have h1 := branchOff_mono cf a.isLt
      dsimp only [branchOff] at h1; rw [dite_left a.isLt] at h1; exact h1
    have hpc : relocPC off (compileProg (.branchSym t f)).length exitPC
        (relocPC (branchOff cf a.val) (cf a).length (branchOff cf alpha) 0) =
        relocPC (off + branchOff cf a.val) (cf a).length exitPC 0 := by
      rw [relocPC_comp (Nat.zero_le _) hbound]
      have hx : relocPC off (compileProg (.branchSym t f)).length exitPC (branchOff cf alpha) = exitPC := by
        rw [hlen]; dsimp only [relocPC]; exact ite_eq_left rfl
      rw [hx]
    rw [hpc] at hstep; rw [hlen]; dsimp only [relocPC]; rw [ite_eq_right (by omega), Nat.add_zero]
    cases ih (blockEmbedded_branchSym hemb a) with | intro n hn => exact Exists.intro (n + 1) (RawExec.succ hstep hn)
  | @condStartZero t pZ pP st st' hsp hz _ ih =>
    have hlen : (compileProg (.condStart t pZ pP)).length = 1 + (compileProg pZ).length + (compileProg pP).length :=
      packTwo_length _ _ _
    have hc := hemb 0 _ (packTwo_get0 _ _ _); rw [Nat.add_zero, hlen] at hc
    have hstep := RawStep.branchStart hc hsp; rw [ite_eq_left hz, relocPC_two_left] at hstep
    rw [hlen]; dsimp only [relocPC]; rw [ite_eq_right (by omega), Nat.add_zero]
    cases ih (blockEmbedded_packTwo_left rfl hemb) with | intro n hn =>
    exact Exists.intro (n + 1) (RawExec.succ hstep hn)
  | @condStartPos t pZ pP st st' hsp hnz _ ih =>
    have hlen : (compileProg (.condStart t pZ pP)).length = 1 + (compileProg pZ).length + (compileProg pP).length :=
      packTwo_length _ _ _
    have hc := hemb 0 _ (packTwo_get0 _ _ _); rw [Nat.add_zero, hlen] at hc
    have hstep := RawStep.branchStart hc hsp; rw [ite_eq_right hnz, relocPC_two_right] at hstep
    rw [hlen]; dsimp only [relocPC]; rw [ite_eq_right (by omega), Nat.add_zero]
    cases ih (blockEmbedded_packTwo_right rfl hemb) with | intro n hn =>
    exact Exists.intro (n + 1) (RawExec.succ hstep hn)
  | @whileSymDone t pred body st hsp hp =>
    have hlen : (compileProg (.whileSym t pred body)).length = 1 + (compileProg body).length := packWhile_length _ _
    have hc := hemb 0 _ (packWhile_get0 _ _); rw [Nat.add_zero, hlen] at hc
    have hstep := RawStep.act hc hsp (by dsimp only [relocInstr, applyMove]; exact hsp.1 t)
    dsimp only [relocInstr] at hstep; rw [st.stepTape_noop t, hp, ite_eq_right (by decide)] at hstep
    dsimp only [relocPC] at hstep; rw [ite_eq_left rfl] at hstep
    rw [hlen]; dsimp only [relocPC]; rw [ite_eq_right (by omega), Nat.add_zero]
    exact Exists.intro 1 (RawExec.succ hstep (RawExec.zero hsp))
  | @whileSymStep t pred body st1 st2 st3 hsp hp _ _ ih1 ih2 =>
    have hlen : (compileProg (.whileSym t pred body)).length = 1 + (compileProg body).length := packWhile_length _ _
    have hc := hemb 0 _ (packWhile_get0 _ _); rw [Nat.add_zero, hlen] at hc
    have hstep := RawStep.act hc hsp (by dsimp only [relocInstr, applyMove]; exact hsp.1 t)
    dsimp only [relocInstr] at hstep; rw [st1.stepTape_noop t, hp, ite_eq_left rfl, relocPC_while_body] at hstep
    cases ih1 (blockEmbedded_packWhile_body rfl hemb) with | intro n1 hn1 =>
    cases ih2 hemb with | intro n2 hn2 =>
    rw [hlen] at hn2 |-; dsimp only [relocPC] at hn2 |-; rw [ite_eq_right (by omega), Nat.add_zero] at hn2 |-
    exact Exists.intro (n1 + n2 + 1) (RawExec.succ hstep (hn1.trans hn2))
  | @whilePosDone t body st hsp hz =>
    have hlen : (compileProg (.whilePos t body)).length = 1 + (compileProg body).length := packWhile_length _ _
    have hc := hemb 0 _ (packWhile_get0 _ _); rw [Nat.add_zero, hlen] at hc
    have hstep := RawStep.branchStart hc hsp; rw [ite_eq_left hz] at hstep
    dsimp only [relocPC] at hstep; rw [ite_eq_left rfl] at hstep
    rw [hlen]; dsimp only [relocPC]; rw [ite_eq_right (by omega), Nat.add_zero]
    exact Exists.intro 1 (RawExec.succ hstep (RawExec.zero hsp))
  | @whilePosStep t body st1 st2 st3 hsp hnz _ _ ih1 ih2 =>
    have hlen : (compileProg (.whilePos t body)).length = 1 + (compileProg body).length := packWhile_length _ _
    have hc := hemb 0 _ (packWhile_get0 _ _); rw [Nat.add_zero, hlen] at hc
    have hstep := RawStep.branchStart hc hsp; rw [ite_eq_right hnz, relocPC_while_body] at hstep
    cases ih1 (blockEmbedded_packWhile_body rfl hemb) with | intro n1 hn1 =>
    cases ih2 hemb with | intro n2 hn2 =>
    rw [hlen] at hn2 |-; dsimp only [relocPC] at hn2 |-; rw [ite_eq_right (by omega), Nat.add_zero] at hn2 |-
    exact Exists.intro (n1 + n2 + 1) (RawExec.succ hstep (hn1.trans hn2))
  | @chooseLeft p1 p2 st st' hsp _ ih =>
    have hlen : (compileProg (.choose p1 p2)).length = 1 + (compileProg p1).length + (compileProg p2).length :=
      packTwo_length _ _ _
    have hc := hemb 0 _ (packTwo_get0 _ _ _); rw [Nat.add_zero, hlen] at hc
    have hstep := RawStep.choose false hc hsp; rw [ite_eq_right (by decide), relocPC_two_left] at hstep
    rw [hlen]; dsimp only [relocPC]; rw [ite_eq_right (by omega), Nat.add_zero]
    cases ih (blockEmbedded_packTwo_left rfl hemb) with | intro n hn =>
    exact Exists.intro (n + 1) (RawExec.succ hstep hn)
  | @chooseRight p1 p2 st st' hsp _ ih =>
    have hlen : (compileProg (.choose p1 p2)).length = 1 + (compileProg p1).length + (compileProg p2).length :=
      packTwo_length _ _ _
    have hc := hemb 0 _ (packTwo_get0 _ _ _); rw [Nat.add_zero, hlen] at hc
    have hstep := RawStep.choose true hc hsp; rw [ite_eq_left rfl, relocPC_two_right] at hstep
    rw [hlen]; dsimp only [relocPC]; rw [ite_eq_right (by omega), Nat.add_zero]
    cases ih (blockEmbedded_packTwo_right rfl hemb) with | intro n hn =>
    exact Exists.intro (n + 1) (RawExec.succ hstep hn)

private theorem rawExec_inSpace_start {k alpha S n pc1 pc2 : Nat}
    {code : List (RawInstr k alpha)} {st1 st2 : MState k alpha}
    (h : RawExec code S n pc1 st1 pc2 st2) : st1.InSpace S := by
  cases h with
  | zero hsp => exact hsp
  | succ hs _ => cases hs with | act _ hsp _ => exact hsp | branchStart _ hsp => exact hsp | choose _ _ hsp => exact hsp

private theorem rawExec_step_act_inv {k alpha S n pc pcEnd : Nat} {t : Fin k}
    {fn : Fin alpha -> MTMStep alpha} {code : List (RawInstr k alpha)} {st stEnd : MState k alpha}
    (hc : code[pc]? = some (.act t fn)) (hne : Not (pc = pcEnd))
    (hexec : RawExec code S n pc st pcEnd stEnd) :
    exists n' : Nat, n = n' + 1 /\ st.InSpace S /\ applyMove (st.heads t) (fn (st.read t)).move < S /\
      RawExec code S n' (fn (st.read t)).nextPC
        (st.stepTape t (fn (st.read t)).writeSym (fn (st.read t)).move) pcEnd stEnd := by
  cases hexec with
  | zero _ => exact absurd rfl hne
  | @succ n' _ _ _ _ _ _ hs hrest =>
    cases hs with
    | act hc' hsp hmv =>
      rw [hc] at hc'; injection hc' with h1; injection h1 with ht hfn; subst ht hfn
      exact Exists.intro n' (And.intro rfl (And.intro hsp (And.intro hmv hrest)))
    | branchStart hc' _ => rw [hc] at hc'; cases hc'
    | choose _ hc' _ => rw [hc] at hc'; cases hc'

private theorem rawExec_step_branchStart_inv {k alpha S n pc nZ nP pcEnd : Nat} {t : Fin k}
    {code : List (RawInstr k alpha)} {st stEnd : MState k alpha}
    (hc : code[pc]? = some (.branchStart t nZ nP)) (hne : Not (pc = pcEnd))
    (hexec : RawExec code S n pc st pcEnd stEnd) :
    exists n' : Nat, n = n' + 1 /\ st.InSpace S /\
      RawExec code S n' (if st.heads t = 0 then nZ else nP) st pcEnd stEnd := by
  cases hexec with
  | zero _ => exact absurd rfl hne
  | @succ n' _ _ _ _ _ _ hs hrest =>
    cases hs with
    | act hc' _ _ => rw [hc] at hc'; cases hc'
    | branchStart hc' hsp =>
      rw [hc] at hc'; injection hc' with h1; injection h1 with ht hz hp; subst ht hz hp
      exact Exists.intro n' (And.intro rfl (And.intro hsp hrest))
    | choose _ hc' _ => rw [hc] at hc'; cases hc'

private theorem rawExec_step_choose_inv {k alpha S n pc nF nT pcEnd : Nat}
    {code : List (RawInstr k alpha)} {st stEnd : MState k alpha}
    (hc : code[pc]? = some (.choose nF nT)) (hne : Not (pc = pcEnd))
    (hexec : RawExec code S n pc st pcEnd stEnd) :
    exists (n' : Nat) (b : Bool), n = n' + 1 /\ st.InSpace S /\
      RawExec code S n' (if b then nT else nF) st pcEnd stEnd := by
  cases hexec with
  | zero _ => exact absurd rfl hne
  | @succ n' _ _ _ _ _ _ hs hrest =>
    cases hs with
    | act hc' _ _ => rw [hc] at hc'; cases hc'
    | branchStart hc' _ => rw [hc] at hc'; cases hc'
    | choose b hc' hsp =>
      rw [hc] at hc'; injection hc' with h1; injection h1 with hf ht; subst hf ht
      exact Exists.intro n' (Exists.intro b (And.intro rfl (And.intro hsp hrest)))

/-- Universal completeness of `compileProg`: any `RawExec` entering an embedded `MProg` block and
    reaching a PC outside the block factors through `EvalMProg` exiting at `exitPC`. -/
theorem compileProg_complete {k alpha S : Nat} {bigCode : List (RawInstr k alpha)} :
    forall (n : Nat) (p : MProg k alpha) (off exitPC pcEnd : Nat) (st1 stEnd : MState k alpha),
      BlockEmbedded bigCode off exitPC p ->
      (exitPC < off \/ off + (compileProg p).length <= exitPC) ->
      (pcEnd < off \/ off + (compileProg p).length <= pcEnd) ->
      RawExec bigCode S n (relocPC off (compileProg p).length exitPC 0) st1 pcEnd stEnd ->
      exists (n2 : Nat) (stMid : MState k alpha),
        n2 <= n /\ EvalMProg S p st1 stMid /\ RawExec bigCode S n2 exitPC stMid pcEnd stEnd := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ihN =>
    intro p; induction p with
    | skip =>
      intro off exitPC pcEnd st1 stEnd _ _ _ hexec
      dsimp only [compileProg, relocPC] at hexec; rw [List.length_nil, ite_eq_left rfl] at hexec
      exact Exists.intro n (Exists.intro st1
        (And.intro (Nat.le_refl n) (And.intro (EvalMProg.skip (rawExec_inSpace_start hexec)) hexec)))
    | modify t w mv =>
      intro off exitPC pcEnd st1 stEnd hemb _ hendOut hexec
      have hc := hemb 0 _ (by dsimp only [compileProg]; rfl)
      dsimp only [compileProg, relocInstr, relocPC] at hc hendOut hexec
      rw [List.length_singleton, Nat.add_zero] at hc; simp only [ite_true] at hc
      rw [List.length_singleton, ite_eq_right (by decide), Nat.add_zero] at hexec
      rw [List.length_singleton] at hendOut
      cases rawExec_step_act_inv hc (by omega) hexec with | intro n' hn' =>
      exact Exists.intro n' (Exists.intro (st1.stepTape t (w (st1.read t)) (mv (st1.read t)))
        (And.intro (by omega) (And.intro (EvalMProg.modify hn'.2.1 hn'.2.2.1) hn'.2.2.2)))
    | seq p1 p2 ih1 ih2 =>
      intro off exitPC pcEnd st1 stEnd hemb hexitOut hendOut hexec
      let l1 := (compileProg p1).length; let l2 := (compileProg p2).length
      have hlen : (compileProg (.seq p1 p2)).length = l1 + l2 := by
        dsimp only [compileProg, relocCode, l1, l2]; rw [List.length_append, List.length_map]
      rw [hlen] at hexitOut hendOut
      let midPC := relocPC (off + l1) l2 exitPC 0
      have hentry : relocPC off (compileProg (.seq p1 p2)).length exitPC 0 = relocPC off l1 midPC 0 := by
        rw [hlen]; dsimp only [midPC, relocPC]; by_cases h1 : l1 = 0
        . rw [h1, Nat.zero_add, Nat.add_zero, ite_eq_left rfl]
        . rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hentry] at hexec
      have hmidOut : midPC < off \/ off + l1 <= midPC := by
        dsimp only [midPC, relocPC]; by_cases h2 : l2 = 0
        . rw [h2, ite_eq_left rfl]; omega
        . rw [ite_eq_right (by omega), Nat.add_zero]; exact Or.inr (Nat.le_refl _)
      cases ih1 off midPC pcEnd st1 stEnd (blockEmbedded_seq_left hemb) hmidOut (by omega) hexec with
      | intro n2 hn2 => cases hn2 with | intro stM1 hM1 =>
      have hstep2 : exists n3 stM2, n3 <= n2 /\ EvalMProg S p2 stM1 stM2 /\
          RawExec bigCode S n3 exitPC stM2 pcEnd stEnd := by
        by_cases hlt : n2 < n
        . exact ihN n2 hlt p2 (off + l1) exitPC pcEnd stM1 stEnd
            (blockEmbedded_seq_right hemb) (by omega) (by omega) hM1.2.2
        . have heqn : n2 = n := by omega
          subst heqn; exact ih2 (off + l1) exitPC pcEnd stM1 stEnd
            (blockEmbedded_seq_right hemb) (by omega) (by omega) hM1.2.2
      cases hstep2 with | intro n3 hn3 => cases hn3 with | intro stM2 hM2 =>
      exact Exists.intro n3 (Exists.intro stM2
        (And.intro (Nat.le_trans hM2.1 hM1.1) (And.intro (EvalMProg.seq hM1.2.1 hM2.2.1) hM2.2.2)))
    | branchSym t f _ =>
      intro off exitPC pcEnd st1 stEnd hemb hexitOut hendOut hexec
      let cf := fun b => compileProg (f b)
      have hlen : (compileProg (.branchSym t f)).length = branchOff cf alpha := packBranches_length t cf
      have hpos := branchOff_pos cf alpha; rw [hlen] at hexitOut hendOut hexec
      dsimp only [relocPC] at hexec; rw [ite_eq_right (by omega), Nat.add_zero] at hexec
      have hc := hemb 0 _ (by dsimp only [compileProg, packBranches]; rfl); rw [Nat.add_zero] at hc
      cases rawExec_step_act_inv hc (by omega) hexec with | intro n' hn' =>
      dsimp only [relocInstr] at hn'; rw [st1.stepTape_noop t] at hn'
      let a := st1.read t
      have hbound : branchOff cf a.val + (cf a).length <= branchOff cf alpha := by
        have h1 := branchOff_mono cf a.isLt; dsimp only [branchOff] at h1; rw [dite_left a.isLt] at h1; exact h1
      have hpc : relocPC off (compileProg (.branchSym t f)).length exitPC
          (relocPC (branchOff cf a.val) (cf a).length (branchOff cf alpha) 0) =
          relocPC (off + branchOff cf a.val) (cf a).length exitPC 0 := by
        rw [relocPC_comp (Nat.zero_le _) (by rw [hlen]; exact hbound)]
        have hx : relocPC off (compileProg (.branchSym t f)).length exitPC (branchOff cf alpha) = exitPC := by
          rw [hlen]; dsimp only [relocPC]; exact ite_eq_left rfl
        rw [hx]
      have hrest := hn'.2.2.2; rw [hpc] at hrest; have hposA := branchOff_pos cf a.val
      have hbound' : branchOff cf a.val + (compileProg (f a)).length <= branchOff cf alpha := hbound
      cases ihN n' (by omega) (f a) (off + branchOff cf a.val) exitPC pcEnd st1 stEnd
          (blockEmbedded_branchSym hemb a) (by omega) (by omega) hrest with
      | intro n2 hn2 => cases hn2 with | intro stM hM =>
      exact Exists.intro n2 (Exists.intro stM
        (And.intro (by omega) (And.intro (EvalMProg.branchSym hn'.2.1 hM.2.1) hM.2.2)))
    | condStart t pZ pP _ _ =>
      intro off exitPC pcEnd st1 stEnd hemb hexitOut hendOut hexec
      have hlen : (compileProg (.condStart t pZ pP)).length = 1 + (compileProg pZ).length + (compileProg pP).length :=
        packTwo_length _ _ _
      rw [hlen] at hexitOut hendOut hexec
      dsimp only [relocPC] at hexec; rw [ite_eq_right (by omega), Nat.add_zero] at hexec
      have hc := hemb 0 _ (packTwo_get0 _ _ _); rw [Nat.add_zero, hlen] at hc
      cases rawExec_step_branchStart_inv hc (by omega) hexec with | intro n' hn' =>
      have hrest := hn'.2.2; by_cases hz : st1.heads t = 0
      . rw [ite_eq_left hz, relocPC_two_left] at hrest
        cases ihN n' (by omega) pZ (off + 1) exitPC pcEnd st1 stEnd
            (blockEmbedded_packTwo_left rfl hemb) (by omega) (by omega) hrest with
        | intro n2 hn2 => cases hn2 with | intro stM hM =>
        exact Exists.intro n2 (Exists.intro stM
          (And.intro (by omega) (And.intro (EvalMProg.condStartZero hn'.2.1 hz hM.2.1) hM.2.2)))
      . rw [ite_eq_right hz, relocPC_two_right] at hrest
        cases ihN n' (by omega) pP (off + (1 + (compileProg pZ).length)) exitPC pcEnd st1 stEnd
            (blockEmbedded_packTwo_right rfl hemb) (by omega) (by omega) hrest with
        | intro n2 hn2 => cases hn2 with | intro stM hM =>
        exact Exists.intro n2 (Exists.intro stM
          (And.intro (by omega) (And.intro (EvalMProg.condStartPos hn'.2.1 hz hM.2.1) hM.2.2)))
    | whileSym t pred body _ =>
      intro off exitPC pcEnd st1 stEnd hemb hexitOut hendOut hexec
      have hlen : (compileProg (.whileSym t pred body)).length = 1 + (compileProg body).length := packWhile_length _ _
      rw [hlen] at hexitOut hendOut
      have hentry : relocPC off (compileProg (.whileSym t pred body)).length exitPC 0 = off := by
        rw [hlen]; dsimp only [relocPC]; rw [ite_eq_right (by omega), Nat.add_zero]
      rw [hentry] at hexec
      have hc := hemb 0 _ (packWhile_get0 _ _); rw [Nat.add_zero, hlen] at hc
      cases rawExec_step_act_inv hc (by omega) hexec with | intro n' hn' =>
      dsimp only [relocInstr] at hn'; rw [st1.stepTape_noop t] at hn'; have hrest := hn'.2.2.2
      cases hp : pred (st1.read t)
      . rw [hp, ite_eq_right (by decide)] at hrest; dsimp only [relocPC] at hrest; rw [ite_eq_left rfl] at hrest
        exact Exists.intro n' (Exists.intro st1
          (And.intro (by omega) (And.intro (EvalMProg.whileSymDone hn'.2.1 hp) hrest)))
      . rw [hp, ite_eq_left rfl, relocPC_while_body] at hrest
        cases ihN n' (by omega) body (off + 1) off pcEnd st1 stEnd
            (blockEmbedded_packWhile_body rfl hemb) (Or.inl (by omega)) (by omega) hrest with
        | intro n2 hn2 => cases hn2 with | intro stM1 hM1 =>
        have hrest2 := hM1.2.2; rw [<- hentry] at hrest2
        cases ihN n2 (by omega) (.whileSym t pred body) off exitPC pcEnd stM1 stEnd
            hemb (by rw [hlen]; exact hexitOut) (by rw [hlen]; exact hendOut) hrest2 with
        | intro n3 hn3 => cases hn3 with | intro stM2 hM2 =>
        exact Exists.intro n3 (Exists.intro stM2
          (And.intro (by omega) (And.intro (EvalMProg.whileSymStep hn'.2.1 hp hM1.2.1 hM2.2.1) hM2.2.2)))
    | whilePos t body _ =>
      intro off exitPC pcEnd st1 stEnd hemb hexitOut hendOut hexec
      have hlen : (compileProg (.whilePos t body)).length = 1 + (compileProg body).length := packWhile_length _ _
      rw [hlen] at hexitOut hendOut
      have hentry : relocPC off (compileProg (.whilePos t body)).length exitPC 0 = off := by
        rw [hlen]; dsimp only [relocPC]; rw [ite_eq_right (by omega), Nat.add_zero]
      rw [hentry] at hexec
      have hc := hemb 0 _ (packWhile_get0 _ _); rw [Nat.add_zero, hlen] at hc
      cases rawExec_step_branchStart_inv hc (by omega) hexec with | intro n' hn' =>
      have hrest := hn'.2.2; by_cases hz : st1.heads t = 0
      . rw [ite_eq_left hz] at hrest; dsimp only [relocPC] at hrest; rw [ite_eq_left rfl] at hrest
        exact Exists.intro n' (Exists.intro st1
          (And.intro (by omega) (And.intro (EvalMProg.whilePosDone hn'.2.1 hz) hrest)))
      . rw [ite_eq_right hz, relocPC_while_body] at hrest
        cases ihN n' (by omega) body (off + 1) off pcEnd st1 stEnd
            (blockEmbedded_packWhile_body rfl hemb) (Or.inl (by omega)) (by omega) hrest with
        | intro n2 hn2 => cases hn2 with | intro stM1 hM1 =>
        have hrest2 := hM1.2.2; rw [<- hentry] at hrest2
        cases ihN n2 (by omega) (.whilePos t body) off exitPC pcEnd stM1 stEnd
            hemb (by rw [hlen]; exact hexitOut) (by rw [hlen]; exact hendOut) hrest2 with
        | intro n3 hn3 => cases hn3 with | intro stM2 hM2 =>
        exact Exists.intro n3 (Exists.intro stM2
          (And.intro (by omega) (And.intro (EvalMProg.whilePosStep hn'.2.1 hz hM1.2.1 hM2.2.1) hM2.2.2)))
    | choose p1 p2 _ _ =>
      intro off exitPC pcEnd st1 stEnd hemb hexitOut hendOut hexec
      have hlen : (compileProg (.choose p1 p2)).length = 1 + (compileProg p1).length + (compileProg p2).length :=
        packTwo_length _ _ _
      rw [hlen] at hexitOut hendOut hexec
      dsimp only [relocPC] at hexec; rw [ite_eq_right (by omega), Nat.add_zero] at hexec
      have hc := hemb 0 _ (packTwo_get0 _ _ _); rw [Nat.add_zero, hlen] at hc
      cases rawExec_step_choose_inv hc (by omega) hexec with | intro n' hn' =>
      cases hn' with | intro b hb =>
      have hrest := hb.2.2; cases b
      . rw [ite_eq_right (by decide), relocPC_two_left] at hrest
        cases ihN n' (by omega) p1 (off + 1) exitPC pcEnd st1 stEnd
            (blockEmbedded_packTwo_left rfl hemb) (by omega) (by omega) hrest with
        | intro n2 hn2 => cases hn2 with | intro stM hM =>
        exact Exists.intro n2 (Exists.intro stM
          (And.intro (by omega) (And.intro (EvalMProg.chooseLeft hb.2.1 hM.2.1) hM.2.2)))
      . rw [ite_eq_left rfl, relocPC_two_right] at hrest
        cases ihN n' (by omega) p2 (off + (1 + (compileProg p1).length)) exitPC pcEnd st1 stEnd
            (blockEmbedded_packTwo_right rfl hemb) (by omega) (by omega) hrest with
        | intro n2 hn2 => cases hn2 with | intro stM hM =>
        exact Exists.intro n2 (Exists.intro stM
          (And.intro (by omega) (And.intro (EvalMProg.chooseRight hb.2.1 hM.2.1) hM.2.2)))

/-- Packages a compiled `MProg` with a final acceptance predicate on tape `tAcc` into a `StepMTM`. -/
def compileMProgMTM {k alpha : Nat} (hk : 1 <= k) (hAlpha : 3 <= alpha)
    (p : MProg k alpha) (tAcc : Fin k) (pred : Fin alpha -> Bool) : StepMTM k alpha :=
  let c := compileProg p
  let L := c.length
  { hk := hk, hAlpha := hAlpha
    code := c ++ [.act tAcc (fun a =>
      { writeSym := a, move := .stay, nextPC := if pred a then L + 1 else L + 2 }),
      .halt true, .halt false]
    start := relocPC 0 L L 0 }

private theorem compileMProgMTM_embedded {k alpha : Nat} (hk : 1 <= k) (hAlpha : 3 <= alpha)
    (p : MProg k alpha) (tAcc : Fin k) (pred : Fin alpha -> Bool) :
    BlockEmbedded (compileMProgMTM hk hAlpha p tAcc pred).code 0 (compileProg p).length p := by
  intro i ins hget
  have hi : i < (compileProg p).length := by
    by_cases h : i < (compileProg p).length
    . exact h
    . rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  dsimp only [compileMProgMTM]; rw [Nat.zero_add, List.getElem?_append_left hi, hget,
    relocInstr_id (compileProg_wf p i ins hget)]

private theorem compileMProgMTM_isDet {k alpha : Nat} (hk : 1 <= k) (hAlpha : 3 <= alpha)
    (p : MProg k alpha) (tAcc : Fin k) (pred : Fin alpha -> Bool) (hdet : p.isDet = true) :
    (compileMProgMTM hk hAlpha p tAcc pred).IsDet := by
  intro pc ins hget; dsimp only [compileMProgMTM] at hget
  by_cases h : pc < (compileProg p).length
  . rw [List.getElem?_append_left h] at hget; exact compileProg_isDet p hdet pc ins hget
  . rw [List.getElem?_append_right (by omega)] at hget
    match hsub : pc - (compileProg p).length with
    | 0 | 1 | 2 => rw [hsub] at hget; injection hget with hget; subst hget; rfl
    | _ + 3 => rw [hsub] at hget; cases hget

/-- Lifts a deterministic polynomial-space `MProg` decider to `InPSPACE L`. -/
theorem inPSPACE_of_MProg {k alpha c d : Nat} (hk : 1 <= k) (hAlpha : 3 <= alpha)
    (p : MProg k alpha) (hdet : p.isDet = true) (tAcc : Fin k) (pred : Fin alpha -> Bool)
    (L : Lang)
    (hEval : forall x : List Bool,
      exists stEnd : MState k alpha,
        EvalMProg (polyBound c d x.length) p (initMState hk hAlpha x) stEnd /\
        (pred (stEnd.read tAcc) = true <-> L x)) :
    InPSPACE L := by
  let M := compileMProgMTM hk hAlpha p tAcc pred
  let c' := c + 1; let d' := Nat.max d 1
  refine Exists.intro M.compileDet (Exists.intro c' (Exists.intro d' ?_))
  intro x; let S := polyBound c' d' x.length
  have hle : polyBound c d x.length <= S := by have := polyBound_add_le c d 1 1 x.length; dsimp only [S, c', d']; omega
  have hSx : x.length + 1 <= S := by
    have := polyBound_ge_succ (c := 1) (d := 1) (n := x.length) (Nat.le_refl 1) (Nat.le_refl 1)
    have := polyBound_add_le c d 1 1 x.length; dsimp only [S, c', d']; omega
  cases hEval x with | intro stEnd hEnd =>
  have hevS : EvalMProg S p (initMState hk hAlpha x) stEnd := evalMProg_mono hle hEnd.1
  have hspEnd : stEnd.InSpace S := (evalMProg_inSpace hevS).2
  cases compileProg_sound (compileMProgMTM_embedded hk hAlpha p tAcc pred) hevS with | intro n1 hn1 =>
  let Lc := (compileProg p).length
  have hcCheck : M.code[Lc]? = some (.act tAcc (fun a =>
      { writeSym := a, move := .stay, nextPC := if pred a then Lc + 1 else Lc + 2 })) := by
    dsimp only [M, compileMProgMTM, Lc]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  let flag := pred (stEnd.read tAcc); let pcHalt := if flag then Lc + 1 else Lc + 2
  have hstep : RawStep M.code S Lc stEnd pcHalt stEnd := by
    have hs := RawStep.act hcCheck hspEnd (hspEnd.1 tAcc)
    dsimp only [] at hs; rw [stEnd.stepTape_noop tAcc] at hs; exact hs
  have hcHalt : M.code[pcHalt]? = some (.halt flag) := by
    dsimp only [M, compileMProgMTM, pcHalt, Lc]; cases hf : flag
    . rw [ite_eq_right (by decide), List.getElem?_append_right (by omega)]
      have hsub : (compileProg p).length + 2 - (compileProg p).length = 2 := by omega
      rw [hsub]; rfl
    . rw [ite_eq_left rfl, List.getElem?_append_right (by omega)]
      have hsub : (compileProg p).length + 1 - (compileProg p).length = 1 := by omega
      rw [hsub]; rfl
  cases M.compileDet_sound (compileMProgMTM_isDet hk hAlpha p tAcc pred hdet) x (by omega)
      (by omega) (hn1.trans (RawExec.succ hstep (RawExec.zero hspEnd))) hcHalt with | intro tTot htTot =>
  refine Exists.intro tTot (And.intro htTot.1 ?_)
  cases hf : flag
  . rw [hf, ite_eq_right (by decide)] at htTot
    exact Or.inr (And.intro htTot.2 (fun hL => by
      have ht := hEnd.2.mpr hL; dsimp only [flag] at hf; rw [ht] at hf; cases hf))
  . rw [hf, ite_eq_left rfl] at htTot; exact Or.inl (And.intro htTot.2 (hEnd.2.mp hf))

/-- Lifts a nondeterministic polynomial-space `MProg` acceptor to `InNPSPACE L`. -/
theorem inNPSPACE_of_MProg {k alpha c d : Nat} (hk : 1 <= k) (hAlpha : 3 <= alpha)
    (hc : 1 <= c) (hd : 1 <= d)
    (p : MProg k alpha) (tAcc : Fin k) (pred : Fin alpha -> Bool) (L : Lang)
    (hIff : forall x : List Bool,
      L x <-> exists stEnd : MState k alpha,
        EvalMProg (polyBound c d x.length) p (initMState hk hAlpha x) stEnd /\
        pred (stEnd.read tAcc) = true) :
    InNPSPACE L := by
  let M := compileMProgMTM hk hAlpha p tAcc pred
  refine Exists.intro M.compileNondet (Exists.intro c (Exists.intro d ?_))
  intro x; let S := polyBound c d x.length
  have hSx : x.length + 1 <= S := polyBound_ge_succ hc hd
  rw [hIff x, M.compileNondet_accepts_iff x (by omega) (by omega)]
  let Lc := (compileProg p).length
  have hcCheck : M.code[Lc]? = some (.act tAcc (fun a =>
      { writeSym := a, move := .stay, nextPC := if pred a then Lc + 1 else Lc + 2 })) := by
    dsimp only [M, compileMProgMTM, Lc]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hcAcc : M.code[Lc + 1]? = some (.halt true) := by
    dsimp only [M, compileMProgMTM, Lc]; rw [List.getElem?_append_right (by omega)]
    have hsub : (compileProg p).length + 1 - (compileProg p).length = 1 := by omega
    rw [hsub]; rfl
  constructor
  . intro hex; cases hex with | intro stEnd hEnd =>
    have hspEnd : stEnd.InSpace S := (evalMProg_inSpace hEnd.1).2
    cases compileProg_sound (compileMProgMTM_embedded hk hAlpha p tAcc pred) hEnd.1 with | intro n1 hn1 =>
    have hstep : RawStep M.code S Lc stEnd (Lc + 1) stEnd := by
      have hs := RawStep.act hcCheck hspEnd (hspEnd.1 tAcc)
      dsimp only [] at hs; rw [stEnd.stepTape_noop tAcc, hEnd.2, ite_eq_left rfl] at hs; exact hs
    exact Exists.intro (n1 + 1) (Exists.intro (Lc + 1) (Exists.intro stEnd
      (And.intro (hn1.trans (RawExec.succ hstep (RawExec.zero hspEnd))) hcAcc)))
  . intro hex
    cases hex with | intro n hn => cases hn with | intro pcEnd hp => cases hp with | intro stEnd hE =>
    have hpcGe : Lc <= pcEnd := by
      by_cases hlt : pcEnd < Lc
      . dsimp only [M, compileMProgMTM] at hE; rw [List.getElem?_append_left hlt] at hE
        exact False.elim (compileProg_wf p pcEnd (.halt true) hE.2)
      . omega
    have hpcEq : pcEnd = Lc + 1 := by
      dsimp only [M, compileMProgMTM] at hE; rw [List.getElem?_append_right hpcGe] at hE
      match hsub : pcEnd - Lc with
      | 0 | 2 => rw [hsub] at hE; cases hE.2
      | 1 => omega
      | _ + 3 => rw [hsub] at hE; cases hE.2
    subst hpcEq
    cases compileProg_complete n p 0 Lc (Lc + 1) (initMState hk hAlpha x) stEnd
        (compileMProgMTM_embedded hk hAlpha p tAcc pred) (Or.inr (by omega))
        (Or.inr (by omega)) hE.1 with | intro n2 hn2 => cases hn2 with | intro stMid hM =>
    cases rawExec_step_act_inv hcCheck (by omega) hM.2.2 with | intro n3 hn3 =>
    dsimp only [] at hn3; rw [stMid.stepTape_noop tAcc] at hn3
    cases hp : pred (stMid.read tAcc)
    . rw [hp, ite_eq_right (by decide)] at hn3
      have hcRej : M.code[Lc + 2]? = some (.halt false) := by
        dsimp only [M, compileMProgMTM, Lc]; rw [List.getElem?_append_right (by omega)]
        have hsub : (compileProg p).length + 2 - (compileProg p).length = 2 := by omega
        rw [hsub]; rfl
      cases hn3.2.2.2 with
      | succ hs _ => cases hs with
        | act h1 _ _ => rw [hcRej] at h1; cases h1
        | branchStart h1 _ => rw [hcRej] at h1; cases h1
        | choose _ h1 _ => rw [hcRej] at h1; cases h1
    . exact Exists.intro stMid (And.intro hM.2.1 hp)

/-! ## Section 2: Core Tape Primitives (`rewind`, `copyCell`, `mapCell`, `combineCell`, `forUnary`, `copyTape`) -/

/-- Rewinds tape `t` back to cell `0`. -/
def rewind {k alpha : Nat} (t : Fin k) : MProg k alpha :=
  .whilePos t (.move t .left)

/-- `rewind` is deterministic. -/
theorem rewind_isDet {k alpha : Nat} (t : Fin k) : (rewind (alpha := alpha) t).isDet = true := rfl

/-- Big-step specification of `rewind`: sets head `t` to `0`, leaving all tapes and other heads unchanged. -/
theorem rewind_eval {k alpha S : Nat} {t : Fin k} {st : MState k alpha} (hsp : st.InSpace S) :
    EvalMProg S (rewind t) st (st.setHead t 0) := by
  have haux : forall (p : Nat) (s : MState k alpha),
      s.InSpace S -> s.heads t = p -> EvalMProg S (rewind t) s (s.setHead t 0) := by
    intro p; induction p with
    | zero =>
      intro s hs hh; rw [<- hh, s.setHead_same t]; exact EvalMProg.whilePosDone hs hh
    | succ p ih =>
      intro s hs hh
      have hmv : applyMove (s.heads t) .left < S := by have := hs.1 t; dsimp only [applyMove]; omega
      have hstep : EvalMProg S (.move t .left) s (s.setHead t p) := by
        have h := EvalMProg.move (t := t) (mv := .left) hs hmv
        have heq : s.move t .left = s.setHead t p := by
          dsimp only [MState.move, MState.setHead, applyMove]; congr 1; funext t'
          by_cases he : t' = t
          . rw [ite_eq_left he, ite_eq_left he, hh]; omega
          . rw [ite_eq_right he, ite_eq_right he]
        rw [heq] at h; exact h
      have hs' : (s.setHead t p).InSpace S := s.inSpace_setHead t p hs (by have := hs.1 t; omega)
      have hrest := ih (s.setHead t p) hs' (s.setHead_heads_self t p)
      rw [s.setHead_setHead t p 0] at hrest
      exact EvalMProg.whilePosStep hs (by omega) hstep hrest
  exact haux (st.heads t) st hsp rfl

/-- Copies the current cell of `src` into the current cell of `dst`. -/
def copyCell {k alpha : Nat} (src dst : Fin k) : MProg k alpha :=
  .branchSym src (fun a => .write dst a)

/-- `copyCell` is deterministic. -/
theorem copyCell_isDet {k alpha : Nat} (src dst : Fin k) :
    (copyCell (alpha := alpha) src dst).isDet = true := by
  dsimp only [copyCell, MProg.isDet, MProg.write]; rw [List.all_eq_true]; intro _ _; rfl

/-- Big-step specification of `copyCell`. -/
theorem copyCell_eval {k alpha S : Nat} {src dst : Fin k} {st : MState k alpha}
    (hsp : st.InSpace S) : EvalMProg S (copyCell src dst) st (st.write dst (st.read src)) :=
  EvalMProg.branchSym hsp (EvalMProg.write hsp)

/-- Applies `f` in-place to the symbol under head `t`. -/
def mapCell {k alpha : Nat} (t : Fin k) (f : Fin alpha -> Fin alpha) : MProg k alpha :=
  .modify t f (fun _ => .stay)

/-- `mapCell` is deterministic. -/
theorem mapCell_isDet {k alpha : Nat} (t : Fin k) (f : Fin alpha -> Fin alpha) :
    (mapCell t f).isDet = true := rfl

/-- Big-step specification of `mapCell`. -/
theorem mapCell_eval {k alpha S : Nat} {t : Fin k} {f : Fin alpha -> Fin alpha}
    {st : MState k alpha} (hsp : st.InSpace S) :
    EvalMProg S (mapCell t f) st (st.write t (f (st.read t))) := by
  have h := EvalMProg.modify (t := t) (w := f) (mv := fun _ => .stay) hsp (hsp.1 t)
  have heq : st.stepTape t (f (st.read t)) .stay = st.write t (f (st.read t)) := by
    cases st; dsimp only [MState.stepTape, MState.move, applyMove]; congr 1
    funext t'; by_cases he : t' = t
    . subst he; exact ite_eq_left rfl
    . exact ite_eq_right he
  rw [heq] at h; exact h

/-- Combines the symbol under `src` into `dst` via `dst := f (read src) (read dst)`. -/
def combineCell {k alpha : Nat} (src dst : Fin k)
    (f : Fin alpha -> Fin alpha -> Fin alpha) : MProg k alpha :=
  .branchSym src (fun a => mapCell dst (f a))

/-- `combineCell` is deterministic. -/
theorem combineCell_isDet {k alpha : Nat} (src dst : Fin k)
    (f : Fin alpha -> Fin alpha -> Fin alpha) : (combineCell src dst f).isDet = true := by
  dsimp only [combineCell, MProg.isDet, mapCell]; rw [List.all_eq_true]; intro _ _; rfl

/-- Big-step specification of `combineCell`. -/
theorem combineCell_eval {k alpha S : Nat} {src dst : Fin k}
    {f : Fin alpha -> Fin alpha -> Fin alpha} {st : MState k alpha} (hsp : st.InSpace S) :
    EvalMProg S (combineCell src dst f) st (st.write dst (f (st.read src) (st.read dst))) :=
  EvalMProg.branchSym hsp (mapCell_eval hsp)

/-- Predicate stating that cells `0 .. n - 1` of `f` are nonzero and cell `n` is blank (`0`). -/
def IsUnaryLen {alpha : Nat} (f : Nat -> Fin alpha) (n : Nat) : Prop :=
  (forall i : Nat, i < n -> Not ((f i).val = 0)) /\ (f n).val = 0

/-- `initTape alpha hA x` has exact unary prefix length `x.length`. -/
theorem isUnaryLen_initTape {alpha : Nat} (hA : 3 <= alpha) (x : List Bool) :
    IsUnaryLen (initTape alpha hA x) x.length :=
  And.intro (fun i hi => initTape_ne_zero_of_lt hA x i hi) (initTape_of_ge hA x x.length (Nat.le_refl _))

/-- Iterates `body` once for each nonzero cell in a unary prefix on `tCount`, then rewinds `tCount`. -/
def forUnary {k alpha : Nat} (tCount : Fin k) (body : MProg k alpha) : MProg k alpha :=
  .seq (.whileSym tCount (fun a => decide (Not (a.val = 0))) (.seq body (.move tCount .right)))
       (rewind tCount)

/-- `forUnary` preserves determinism. -/
theorem forUnary_isDet {k alpha : Nat} {tCount : Fin k} {body : MProg k alpha}
    (hdet : body.isDet = true) : (forUnary tCount body).isDet = true := by
  dsimp only [forUnary, MProg.isDet, MProg.move, rewind]; rw [hdet]; rfl

/-- Big-step specification of `forUnary` parameterized by an iteration state family `inv`. -/
theorem forUnary_eval {k alpha S n : Nat} {tCount : Fin k} {body : MProg k alpha}
    {inv : Nat -> MState k alpha}
    (hsp0 : (inv 0).InSpace S) (hhd0 : (inv 0).heads tCount = 0)
    (hn : n < S) (hu : IsUnaryLen ((inv 0).tapes tCount) n)
    (hstep : forall i : Nat, i < n -> (inv i).InSpace S -> (inv i).heads tCount = i ->
      (inv i).tapes tCount = (inv 0).tapes tCount ->
      exists st' : MState k alpha, EvalMProg S body (inv i) st' /\
        st'.heads tCount = i /\ st'.tapes tCount = (inv 0).tapes tCount /\
        st'.move tCount .right = inv (i + 1)) :
    EvalMProg S (forUnary tCount body) (inv 0) ((inv n).setHead tCount 0) := by
  have hloop : forall rem i : Nat, i + rem = n -> (inv i).InSpace S ->
      (inv i).heads tCount = i -> (inv i).tapes tCount = (inv 0).tapes tCount ->
      EvalMProg S (.whileSym tCount (fun a => decide (Not (a.val = 0))) (.seq body (.move tCount .right)))
        (inv i) (inv n) := by
    intro rem; induction rem with
    | zero =>
      intro i hi hspi hhdi htpi
      have hie : i = n := by omega
      subst hie
      have hp : decide (Not (((inv i).read tCount).val = 0)) = false :=
        decide_eq_false (fun h => h (by dsimp only [MState.read]; rw [hhdi, htpi]; exact hu.2))
      exact EvalMProg.whileSymDone hspi hp
    | succ rem ih =>
      intro i hi hspi hhdi htpi
      have hilt : i < n := by omega
      have hp : decide (Not (((inv i).read tCount).val = 0)) = true :=
        decide_eq_true (by dsimp only [MState.read]; rw [hhdi, htpi]; exact hu.1 i hilt)
      cases hstep i hilt hspi hhdi htpi with | intro st' hst' =>
      have hsp' : st'.InSpace S := (evalMProg_inSpace hst'.1).2
      have hmv : applyMove (st'.heads tCount) .right < S := by
        dsimp only [applyMove]; rw [hst'.2.1]; omega
      have hmove : EvalMProg S (.move tCount .right) st' (inv (i + 1)) := by
        rw [<- hst'.2.2.2]; exact EvalMProg.move hsp' hmv
      have hspN : (inv (i + 1)).InSpace S := (evalMProg_inSpace hmove).2
      have hhdN : (inv (i + 1)).heads tCount = i + 1 := by
        rw [<- hst'.2.2.2]; dsimp only [MState.move, applyMove]; rw [ite_eq_left rfl, hst'.2.1]
      have htpN : (inv (i + 1)).tapes tCount = (inv 0).tapes tCount := by
        rw [<- hst'.2.2.2]; exact hst'.2.2.1
      exact EvalMProg.whileSymStep hspi hp (EvalMProg.seq hst'.1 hmove) (ih (i + 1) (by omega) hspN hhdN htpN)
  have hL := hloop n 0 (Nat.zero_add n) hsp0 hhd0 rfl
  exact EvalMProg.seq hL (rewind_eval (evalMProg_inSpace hL).2)

/-- Copies the nonzero prefix of `src` onto `dst` and rewinds both heads to `0`. -/
def copyTape {k alpha : Nat} (src dst : Fin k) : MProg k alpha :=
  .seq (forUnary src (.seq (copyCell src dst) (.move dst .right))) (rewind dst)

/-- `copyTape` is deterministic. -/
theorem copyTape_isDet {k alpha : Nat} (src dst : Fin k) :
    (copyTape (alpha := alpha) src dst).isDet = true := by
  dsimp only [copyTape, MProg.isDet, MProg.move]
  rw [forUnary_isDet (by dsimp only [MProg.isDet, MProg.move]; rw [copyCell_isDet]; rfl), rewind_isDet]; rfl

/-- Big-step specification of `copyTape`. -/
theorem copyTape_eval {k alpha S n : Nat} {src dst : Fin k} {st : MState k alpha}
    (hne : Not (src = dst)) (hsp : st.InSpace S)
    (hhS : st.heads src = 0) (hhD : st.heads dst = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes src) n) :
    EvalMProg S (copyTape src dst) st
      (st.setTape dst (fun i => if i < n then st.tapes src i else st.tapes dst i)) := by
  let inv (i : Nat) : MState k alpha :=
    ((st.setHead src i).setHead dst i).setTape dst
      (fun j => if j < i then st.tapes src j else st.tapes dst j)
  have hinv0 : inv 0 = st := by
    dsimp only [inv]
    have hf : (fun j : Nat => if j < 0 then st.tapes src j else st.tapes dst j) = st.tapes dst := by
      funext j; exact ite_eq_right (Nat.not_lt_zero j)
    have hs0 : st.setHead src 0 = st := by rw [<- hhS, st.setHead_same src]
    rw [hf, hs0, <- hhD, st.setHead_same dst, st.setTape_same dst]
  have hfor : EvalMProg S (forUnary src (.seq (copyCell src dst) (.move dst .right)))
      (inv 0) ((inv n).setHead src 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact hsp) (by rw [hinv0]; exact hhS)
      hn (by rw [hinv0]; exact hu) ?_
    intro i hi hspi hhdi htpi
    have hcopy := copyCell_eval (src := src) (dst := dst) hspi
    have hsp1 := (evalMProg_inSpace hcopy).2
    have hhdD : ((inv i).write dst ((inv i).read src)).heads dst = i := by
      dsimp only [MState.write, inv, MState.setTape, MState.setHead]; exact ite_eq_left rfl
    have hmv : applyMove (((inv i).write dst ((inv i).read src)).heads dst) .right < S := by
      rw [hhdD]; dsimp only [applyMove]; omega
    have hbody := EvalMProg.seq hcopy (EvalMProg.move hsp1 hmv)
    refine Exists.intro _ (And.intro hbody (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.move, MState.write]; rw [ite_eq_right hne]; exact hhdi
    . dsimp only [MState.move, MState.write]; rw [ite_eq_right hne]; exact htpi
    . have hread : (inv i).read src = st.tapes src i := by
        dsimp only [MState.read]; rw [hhdi, htpi, hinv0]
      rw [hread]
      dsimp only [inv, MState.move, MState.write, MState.setHead, MState.setTape, applyMove]
      congr 1
      . funext t'; by_cases hs : t' = src
        . subst hs; simp only [ite_true, ite_eq_right hne]
        . by_cases hd : t' = dst
          . subst hd; simp only [ite_true, ite_eq_right hs]
          . simp only [ite_eq_right hs, ite_eq_right hd]
      . funext t'; by_cases hd : t' = dst
        . subst hd; simp only [ite_true]
          funext j; by_cases hj : j = i
          . rw [hj, writeTape_self, ite_eq_left (Nat.lt_succ_self i)]
          . rw [writeTape_ne _ _ hj]; by_cases hlt : j < i
            . rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
            . rw [ite_eq_right hlt, ite_eq_right (by omega)]
        . simp only [ite_eq_right hd]
  rw [hinv0] at hfor
  have hrew := rewind_eval (t := dst) (evalMProg_inSpace hfor).2
  have hend : ((inv n).setHead src 0).setHead dst 0 =
      st.setTape dst (fun i => if i < n then st.tapes src i else st.tapes dst i) := by
    dsimp only [inv, MState.setHead, MState.setTape]; congr 1
    funext t'; by_cases hd : t' = dst
    . subst hd; rw [ite_eq_left rfl, hhD]
    . by_cases hs : t' = src
      . subst hs; rw [ite_eq_right hd, ite_eq_left rfl, hhS]
      . rw [ite_eq_right hd, ite_eq_right hs, ite_eq_right hd, ite_eq_right hs]
  rw [hend] at hrew
  exact EvalMProg.seq hfor hrew

end PNP.DaviaudPT25
