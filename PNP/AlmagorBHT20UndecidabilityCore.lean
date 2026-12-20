/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlmagorBHT20ParamOCNCore
import PNP.Minsky61CounterMachineCore

/-!
# Undecidability of Initial-Value and Bounded Universality for One-Counter Nets

This module proves Theorems 1 and 2 of:

- Shaull Almagor, Udi Boker, Piotr Hofman, and Patrick Totzke,
  *"Parametrized Universality Problems for One-Counter Nets"*,
  *31st International Conference on Concurrency Theory (CONCUR 2020)*,
  LIPIcs Vol. 171, Article 47 (`doi:10.4230/LIPIcs.CONCUR.2020.47`, full version `arXiv:2005.03435v2`).

## Main Components

1. **Command Encoding and Reduction Constructions (`thm1OCN`, `thm2OCN`):**
   - Directly compiles any two-counter Minsky machine `M : Minsky61.Minsky2CM` (`MinskyMachine 2`)
     into finite one-counter nets `thm1OCN M` and `thm2OCN M` over the eight-symbol command alphabet
     `MinskySym`, fusing zero-test and decrement branches of `MinskyInstr.decJump`.
2. **Undecidability of Initial-Value Universality (`Theorem 1`):**
   - `thm1_minsky2CM_halts_iff_initialValUniversal`: `M` halts from `zeroConfig 2` if and only if
     `thm1OCN M` is initial-value universal from state `q0`.
3. **Undecidability of Bounded Universality (`Theorem 2`):**
   - `thm2_minsky2CM_halts_iff_boundedUniversal`: `M` halts from `zeroConfig 2` if and only if
     `thm2OCN M` is bounded-universal from `(q0p, 0)`, using non-empty trace segments of length
     `b + 1` and `b + 2` separator-delimited blocks so the backward direction holds uniformly for
     every counter bound `b : Nat` including `b = 0`.
4. **Boundary Witnesses:**
   - Immediate-halt (`L = 0`) and non-halting (`b = 0`) witnesses exercising both theorems.
-/

set_option autoImplicit false

namespace PNP.AlmagorBHT20UndecidabilityCore

open PNP.Almagor24CounterNetDimensionCore
open PNP.Minsky61
open PNP.AlmagorBHT20ParamOCNCore hiding ite_eq_left ite_eq_right

/-! ## Section 1: Command Alphabet, State Space, and OCN Reduction Constructions -/

/-- Eight-letter command alphabet encoding runs of a two-counter Minsky machine (`Minsky2CM`),
fusing zero-test and decrement branches of `MinskyInstr.decJump` into `decZero` and `decSucc`. -/
inductive MinskySym : Type where
  | sep : MinskySym
  | inc0 : MinskySym
  | inc1 : MinskySym
  | decZero0 : MinskySym
  | decZero1 : MinskySym
  | decSucc0 : MinskySym
  | decSucc1 : MinskySym
  | halt : MinskySym
  deriving DecidableEq, Repr

/-- Complete list of all eight symbols in `MinskySym`. -/
def allMinskySyms : List MinskySym :=
  [MinskySym.sep, MinskySym.inc0, MinskySym.inc1, MinskySym.decZero0,
   MinskySym.decZero1, MinskySym.decSucc0, MinskySym.decSucc1, MinskySym.halt]

/-- Every symbol of `MinskySym` appears in `allMinskySyms`. -/
theorem mem_allMinskySyms (s : MinskySym) : Membership.mem allMinskySyms s := by
  cases s <;> simp [allMinskySyms]

instance instFintypeMinskySym : Fintype MinskySym where
  elems := allMinskySyms.toFinset
  complete := fun s => List.mem_toFinset.mpr (mem_allMinskySyms s)

/-- Non-separator command symbols in `MinskySym`. -/
def nonSepSyms : List MinskySym :=
  [MinskySym.inc0, MinskySym.inc1, MinskySym.decZero0,
   MinskySym.decZero1, MinskySym.decSucc0, MinskySym.decSucc1, MinskySym.halt]

private theorem mem_nonSepSyms_iff (s : MinskySym) :
    Membership.mem nonSepSyms s <-> Not (s = MinskySym.sep) := by
  cases s <;> simp [nonSepSyms]

/-- Shared finite control-state space for the Theorem 1 (`thm1OCN`) and Theorem 2 (`thm2OCN`)
reductions from a two-counter Minsky machine `M`. -/
inductive ParamUndecState (M : Minsky2CM) : Type where
  | q0p : ParamUndecState M
  | q0 : ParamUndecState M
  | heaven : ParamUndecState M
  | q1 : ParamUndecState M
  | cmd (st : Fin (M.prog.length + 2)) : ParamUndecState M
  | q3 : ParamUndecState M
  | q4 : ParamUndecState M
  | q5 : ParamUndecState M
  | q6 : ParamUndecState M
  | q7 : ParamUndecState M
  deriving DecidableEq, Repr

/-- Complete list of all control states of `ParamUndecState M`. -/
def allParamUndecStates (M : Minsky2CM) : List (ParamUndecState M) :=
  [ParamUndecState.q0p, ParamUndecState.q0, ParamUndecState.heaven, ParamUndecState.q1,
   ParamUndecState.q3, ParamUndecState.q4, ParamUndecState.q5, ParamUndecState.q6,
   ParamUndecState.q7] ++
  (List.finRange (M.prog.length + 2)).map ParamUndecState.cmd

private theorem mem_allParamUndecStates (M : Minsky2CM) (q : ParamUndecState M) :
    Membership.mem (allParamUndecStates M) q := by
  cases q with
  | cmd st =>
    simp only [allParamUndecStates, List.mem_append, List.mem_map]
    right
    exact Exists.intro st (And.intro (List.mem_finRange st) rfl)
  | _ => simp [allParamUndecStates]

instance instFintypeParamUndecState (M : Minsky2CM) : Fintype (ParamUndecState M) where
  elems := (allParamUndecStates M).toFinset
  complete := fun q => List.mem_toFinset.mpr (mem_allParamUndecStates M q)

/-- Clamps a raw program counter `pc : Nat` into `Fin (M.prog.length + 2)` where index
`M.prog.length` represents any out-of-bounds halting location. -/
def capPC (M : Minsky2CM) (pc : Nat) : Fin (M.prog.length + 2) :=
  if h : pc < M.prog.length then Fin.mk pc (by omega) else Fin.mk M.prog.length (by omega)

/-- Dedicated command-checker state entered immediately after reading `MinskySym.halt`. -/
def afterHaltPC (M : Minsky2CM) : Fin (M.prog.length + 2) :=
  Fin.mk (M.prog.length + 1) (by omega)

/-- Deterministic control-flow transition of the command-checker gadget on a non-separator symbol.
Returns `none` iff the symbol violates `M`'s control structure (non-counting cheat). -/
def cmdNext (M : Minsky2CM) (st : Fin (M.prog.length + 2)) (s : MinskySym) :
    Option (Fin (M.prog.length + 2)) :=
  if st.val = M.prog.length + 1 then
    none
  else
    match M.prog[st.val]? with
    | none =>
      match s with
      | MinskySym.halt => some (afterHaltPC M)
      | _ => none
    | some MinskyInstr.halt =>
      match s with
      | MinskySym.halt => some (afterHaltPC M)
      | _ => none
    | some (MinskyInstr.inc r next) =>
      if r.val = 0 then
        match s with
        | MinskySym.inc0 => some (capPC M next)
        | _ => none
      else
        match s with
        | MinskySym.inc1 => some (capPC M next)
        | _ => none
    | some (MinskyInstr.decJump r nextZero nextSucc) =>
      if r.val = 0 then
        match s with
        | MinskySym.decZero0 => some (capPC M nextZero)
        | MinskySym.decSucc0 => some (capPC M nextSucc)
        | _ => none
      else
        match s with
        | MinskySym.decZero1 => some (capPC M nextZero)
        | MinskySym.decSucc1 => some (capPC M nextSucc)
        | _ => none

/-- Transition list for the Theorem 1 one-counter net `thm1OCN M`. -/
def thm1TransList (M : Minsky2CM) :
    List (Prod (ParamUndecState M) (Prod MinskySym (Prod (Fin 1 -> Int) (ParamUndecState M)))) :=
  (nonSepSyms.map fun s => (ParamUndecState.q0, s, eff1 0, ParamUndecState.q0)) ++
  [(ParamUndecState.q0, MinskySym.sep, eff1 0, ParamUndecState.q1),
   (ParamUndecState.q0, MinskySym.sep, eff1 0, ParamUndecState.cmd (capPC M 0)),
   (ParamUndecState.q0, MinskySym.sep, eff1 0, ParamUndecState.q3),
   (ParamUndecState.q0, MinskySym.sep, eff1 0, ParamUndecState.q4),
   (ParamUndecState.q0, MinskySym.sep, eff1 0, ParamUndecState.q5),
   (ParamUndecState.q0, MinskySym.sep, eff1 0, ParamUndecState.q6)] ++
  (allMinskySyms.map fun s => (ParamUndecState.heaven, s, eff1 0, ParamUndecState.heaven)) ++
  (nonSepSyms.map fun s => (ParamUndecState.q1, s, eff1 (-1), ParamUndecState.q1)) ++
  [(ParamUndecState.q1, MinskySym.sep, eff1 (-1), ParamUndecState.heaven)] ++
  ((List.finRange (M.prog.length + 2)).flatMap fun st =>
    nonSepSyms.map fun s =>
      match cmdNext M st s with
      | some st' => (ParamUndecState.cmd st, s, eff1 0, ParamUndecState.cmd st')
      | none => (ParamUndecState.cmd st, s, eff1 0, ParamUndecState.heaven)) ++
  [(ParamUndecState.q3, MinskySym.inc0, eff1 1, ParamUndecState.q3),
   (ParamUndecState.q3, MinskySym.decSucc0, eff1 (-1), ParamUndecState.q3),
   (ParamUndecState.q3, MinskySym.decZero0, eff1 0, ParamUndecState.q3),
   (ParamUndecState.q3, MinskySym.decZero0, eff1 (-1), ParamUndecState.q0),
   (ParamUndecState.q3, MinskySym.inc1, eff1 0, ParamUndecState.q3),
   (ParamUndecState.q3, MinskySym.decZero1, eff1 0, ParamUndecState.q3),
   (ParamUndecState.q3, MinskySym.decSucc1, eff1 0, ParamUndecState.q3),
   (ParamUndecState.q4, MinskySym.inc0, eff1 (-1), ParamUndecState.q4),
   (ParamUndecState.q4, MinskySym.decSucc0, eff1 1, ParamUndecState.q4),
   (ParamUndecState.q4, MinskySym.decSucc0, eff1 0, ParamUndecState.q0),
   (ParamUndecState.q4, MinskySym.decZero0, eff1 0, ParamUndecState.q4),
   (ParamUndecState.q4, MinskySym.inc1, eff1 0, ParamUndecState.q4),
   (ParamUndecState.q4, MinskySym.decZero1, eff1 0, ParamUndecState.q4),
   (ParamUndecState.q4, MinskySym.decSucc1, eff1 0, ParamUndecState.q4),
   (ParamUndecState.q5, MinskySym.inc1, eff1 1, ParamUndecState.q5),
   (ParamUndecState.q5, MinskySym.decSucc1, eff1 (-1), ParamUndecState.q5),
   (ParamUndecState.q5, MinskySym.decZero1, eff1 0, ParamUndecState.q5),
   (ParamUndecState.q5, MinskySym.decZero1, eff1 (-1), ParamUndecState.q0),
   (ParamUndecState.q5, MinskySym.inc0, eff1 0, ParamUndecState.q5),
   (ParamUndecState.q5, MinskySym.decZero0, eff1 0, ParamUndecState.q5),
   (ParamUndecState.q5, MinskySym.decSucc0, eff1 0, ParamUndecState.q5),
   (ParamUndecState.q6, MinskySym.inc1, eff1 (-1), ParamUndecState.q6),
   (ParamUndecState.q6, MinskySym.decSucc1, eff1 1, ParamUndecState.q6),
   (ParamUndecState.q6, MinskySym.decSucc1, eff1 0, ParamUndecState.q0),
   (ParamUndecState.q6, MinskySym.decZero1, eff1 0, ParamUndecState.q6),
   (ParamUndecState.q6, MinskySym.inc0, eff1 0, ParamUndecState.q6),
   (ParamUndecState.q6, MinskySym.decZero0, eff1 0, ParamUndecState.q6),
   (ParamUndecState.q6, MinskySym.decSucc0, eff1 0, ParamUndecState.q6)]

/-- Additional transitions for the Theorem 2 bounded-universality one-counter net `thm2OCN M`. -/
def thm2ExtraTransList (M : Minsky2CM) :
    List (Prod (ParamUndecState M) (Prod MinskySym (Prod (Fin 1 -> Int) (ParamUndecState M)))) :=
  (allMinskySyms.map fun s => (ParamUndecState.q0p, s, eff1 1, ParamUndecState.q0p)) ++
  (allMinskySyms.map fun s => (ParamUndecState.q0p, s, eff1 0, ParamUndecState.q0)) ++
  [(ParamUndecState.q0, MinskySym.sep, eff1 0, ParamUndecState.q7)] ++
  (allMinskySyms.map fun s => (ParamUndecState.q7, s, eff1 (-1), ParamUndecState.q7)) ++
  (allMinskySyms.map fun s => (ParamUndecState.q7, s, eff1 (-1), ParamUndecState.q0))

/-- One-counter net `A` constructed from `M : Minsky2CM` for Theorem 1 (Initial-Value Universality). -/
def thm1OCN (M : Minsky2CM) : CounterNet MinskySym (ParamUndecState M) 1 where
  init := {ParamUndecState.q0}
  final := {ParamUndecState.q0, ParamUndecState.q1, ParamUndecState.heaven}
  trans := (thm1TransList M).toFinset

/-- One-counter net `A'` constructed from `M : Minsky2CM` for Theorem 2 (Bounded Universality). -/
def thm2OCN (M : Minsky2CM) : CounterNet MinskySym (ParamUndecState M) 1 where
  init := {ParamUndecState.q0p}
  final := {ParamUndecState.q0p, ParamUndecState.q0, ParamUndecState.q1,
            ParamUndecState.heaven, ParamUndecState.q7}
  trans := (thm1TransList M ++ thm2ExtraTransList M).toFinset

/-- Legal next symbol emitted by `M` at configuration `cfg`. -/
def minskyLegalSym (M : Minsky2CM) (cfg : Minsky2Config) : MinskySym :=
  match M.prog[cfg.pc]? with
  | none => MinskySym.halt
  | some MinskyInstr.halt => MinskySym.halt
  | some (MinskyInstr.inc r _) => if r.val = 0 then MinskySym.inc0 else MinskySym.inc1
  | some (MinskyInstr.decJump r _ _) =>
    if r.val = 0 then
      if cfg.regs (Fin.mk 0 (by omega)) = 0 then MinskySym.decZero0 else MinskySym.decSucc0
    else
      if cfg.regs (Fin.mk 1 (by omega)) = 0 then MinskySym.decZero1 else MinskySym.decSucc1

/-- Configuration of `M` after `t` steps from `zeroConfig 2` (frozen once halted). -/
def minskyConfigAt (M : Minsky2CM) : Nat -> Minsky2Config
  | 0 => zeroConfig 2
  | t + 1 =>
    match minskyStep M (minskyConfigAt M t) with
    | some c' => c'
    | none => minskyConfigAt M t

/-- Legal command trace prefix of `M` of length `k` starting from `zeroConfig 2`. -/
def minskyTracePrefix (M : Minsky2CM) (k : Nat) : List MinskySym :=
  (List.range k).map fun t => minskyLegalSym M (minskyConfigAt M t)

/-- Repeated separator-prefixed faithful trace blocks `(# u)^m` for non-universality witnesses. -/
def repBlocks (u : List MinskySym) : Nat -> List MinskySym
  | 0 => []
  | m + 1 => MinskySym.sep :: u ++ repBlocks u m

/-! ## Section 2: Minsky Trace Helpers and Unified Cheat-Checker Invariants -/

private theorem minskyTracePrefix_length (M : Minsky2CM) (k : Nat) :
    (minskyTracePrefix M k).length = k := by
  simp [minskyTracePrefix]

private theorem minskyStepN_succ_right (M : Minsky2CM) (t : Nat) (c : Minsky2Config) :
    minskyStepN M (t + 1) c = (minskyStepN M t c).bind (minskyStep M) := by
  simp only [minskyStepN]
  rw [detStepN_add (minskyStep M) t 1 c]
  cases detStepN (minskyStep M) t c <;> simp [detStepN_one]

private theorem minskyStepN_some_configAt (M : Minsky2CM) :
    forall t c, minskyStepN M t (zeroConfig 2) = some c -> minskyConfigAt M t = c := by
  intro t
  induction t with
  | zero =>
    intro c h
    simp only [minskyStepN, detStepN, Option.some.injEq] at h
    exact h
  | succ t ih =>
    intro c h
    rw [minskyStepN_succ_right] at h
    cases hprev : minskyStepN M t (zeroConfig 2) with
    | none => rw [hprev] at h; cases h
    | some c0 =>
      rw [hprev, Option.bind_some] at h
      have hc0 := ih c0 hprev
      simp only [minskyConfigAt, hc0, h]

private theorem minskyConfigAt_regs_le (M : Minsky2CM) :
    forall t (r : Fin 2), (minskyConfigAt M t).regs r <= t := by
  intro t
  induction t with
  | zero => intro r; simp [minskyConfigAt, zeroConfig]
  | succ t ih =>
    intro r
    simp only [minskyConfigAt]
    cases hs : minskyStep M (minskyConfigAt M t) with
    | none => dsimp only; have h1 := ih r; omega
    | some c' =>
      simp only [minskyStep] at hs
      cases hprog : M.prog[(minskyConfigAt M t).pc]? with
      | none => rw [hprog] at hs; cases hs
      | some ins =>
        rw [hprog] at hs
        cases ins with
        | halt => cases hs
        | inc r0 next =>
          dsimp only at hs
          simp only [Option.some.injEq] at hs
          rw [<- hs]
          by_cases hEq : r = r0
          . subst hEq; simp only [Function.update_self]; have h1 := ih r; omega
          . simp only [Function.update_of_ne hEq]; have h1 := ih r; omega
        | decJump r0 nz ns =>
          dsimp only at hs
          by_cases hz : (minskyConfigAt M t).regs r0 = 0
          . rw [ite_eq_left hz] at hs
            simp only [Option.some.injEq] at hs
            rw [<- hs]
            dsimp only
            have h1 := ih r; omega
          . rw [ite_eq_right hz] at hs
            simp only [Option.some.injEq] at hs
            rw [<- hs]
            dsimp only
            by_cases hEq : r = r0
            . subst hEq; simp only [Function.update_self]; have h1 := ih r; omega
            . simp only [Function.update_of_ne hEq]; have h1 := ih r; omega

private theorem minskyConfigAt_step_of_not_halts (M : Minsky2CM)
    (hnh : Not (MinskyHaltsFrom M (zeroConfig 2))) :
    forall t, minskyStep M (minskyConfigAt M t) = some (minskyConfigAt M (t + 1)) /\
      minskyStepN M t (zeroConfig 2) = some (minskyConfigAt M t) := by
  intro t
  induction t with
  | zero =>
    have hs : Not (minskyStep M (zeroConfig 2) = none) := fun hnone =>
      hnh (Exists.intro 0 (Exists.intro (zeroConfig 2) (And.intro rfl hnone)))
    cases hst : minskyStep M (zeroConfig 2) with
    | none => exact absurd hst hs
    | some c1 =>
      refine And.intro ?_ rfl
      simp only [minskyConfigAt, hst]
  | succ t ih =>
    have hsn : minskyStepN M (t + 1) (zeroConfig 2) = some (minskyConfigAt M (t + 1)) := by
      rw [minskyStepN_succ_right, ih.2, Option.bind_some, ih.1]
    have hs : Not (minskyStep M (minskyConfigAt M (t + 1)) = none) := fun hnone =>
      hnh (Exists.intro (t + 1) (Exists.intro (minskyConfigAt M (t + 1)) (And.intro hsn hnone)))
    cases hst : minskyStep M (minskyConfigAt M (t + 1)) with
    | none => exact absurd hst hs
    | some c2 =>
      refine And.intro ?_ hsn
      congr 1
      change c2 =
        match minskyStep M (minskyConfigAt M (t + 1)) with
        | some c' => c'
        | none => minskyConfigAt M (t + 1)
      rw [hst]

private theorem minskyLegalSym_ne_sep (M : Minsky2CM) (cfg : Minsky2Config) :
    Not (minskyLegalSym M cfg = MinskySym.sep) := by
  simp only [minskyLegalSym]
  cases M.prog[cfg.pc]? with
  | none => intro h; cases h
  | some ins =>
    cases ins with
    | halt => intro h; cases h
    | inc r next =>
      dsimp only
      by_cases h0 : r.val = 0
      . rw [ite_eq_left h0]; intro h; cases h
      . rw [ite_eq_right h0]; intro h; cases h
    | decJump r nz ns =>
      dsimp only
      by_cases h0 : r.val = 0
      . rw [ite_eq_left h0]
        by_cases hz : cfg.regs (Fin.mk 0 (by omega)) = 0
        . rw [ite_eq_left hz]; intro h; cases h
        . rw [ite_eq_right hz]; intro h; cases h
      . rw [ite_eq_right h0]
        by_cases hz : cfg.regs (Fin.mk 1 (by omega)) = 0
        . rw [ite_eq_left hz]; intro h; cases h
        . rw [ite_eq_right hz]; intro h; cases h

private theorem cmdNext_of_legalSym (M : Minsky2CM) {cfg c' : Minsky2Config}
    (hs : minskyStep M cfg = some c') :
    cmdNext M (capPC M cfg.pc) (minskyLegalSym M cfg) = some (capPC M c'.pc) := by
  simp only [minskyStep] at hs
  by_cases hlt : cfg.pc < M.prog.length
  . have hcap : (capPC M cfg.pc).val = cfg.pc := by simp [capPC, hlt]
    have hne : Not (cfg.pc = M.prog.length + 1) := by omega
    simp only [cmdNext, hcap]
    rw [ite_eq_right hne]
    simp only [minskyLegalSym]
    cases hp : M.prog[cfg.pc]? with
    | none => rw [hp] at hs; cases hs
    | some ins =>
      rw [hp] at hs
      cases ins with
      | halt => cases hs
      | inc r next =>
        dsimp only at hs; dsimp only
        simp only [Option.some.injEq] at hs; rw [<- hs]
        by_cases h0 : r.val = 0
        . rw [ite_eq_left h0, ite_eq_left h0]
        . rw [ite_eq_right h0, ite_eq_right h0]
      | decJump r nz ns =>
        dsimp only at hs; dsimp only
        by_cases h0 : r.val = 0
        . rw [ite_eq_left h0, ite_eq_left h0]
          have hr : r = Fin.mk 0 Nat.zero_lt_two := Fin.ext h0; subst hr
          by_cases hz : cfg.regs (Fin.mk 0 Nat.zero_lt_two) = 0
          . rw [ite_eq_left hz] at hs; rw [ite_eq_left hz]
            simp only [Option.some.injEq] at hs; rw [<- hs]
          . rw [ite_eq_right hz] at hs; rw [ite_eq_right hz]
            simp only [Option.some.injEq] at hs; rw [<- hs]
        . rw [ite_eq_right h0, ite_eq_right h0]
          have h1 : r.val = 1 := by have := r.isLt; omega
          have hr : r = Fin.mk 1 Nat.one_lt_two := Fin.ext h1; subst hr
          by_cases hz : cfg.regs (Fin.mk 1 Nat.one_lt_two) = 0
          . rw [ite_eq_left hz] at hs; rw [ite_eq_left hz]
            simp only [Option.some.injEq] at hs; rw [<- hs]
          . rw [ite_eq_right hz] at hs; rw [ite_eq_right hz]
            simp only [Option.some.injEq] at hs; rw [<- hs]
  . have hnone : M.prog[cfg.pc]? = none := List.getElem?_eq_none (by omega)
    rw [hnone] at hs; cases hs

private theorem hasEdge_thm1_of_mem {M : Minsky2CM} {e : OCNEdge MinskySym (ParamUndecState M)}
    (h : Membership.mem (thm1TransList M) (e.src, e.sym, eff1 e.eff, e.dst)) :
    HasEdge (thm1OCN M) e :=
  List.mem_toFinset.mpr h

private theorem hasEdge_thm2_of_thm1 {M : Minsky2CM} {e : OCNEdge MinskySym (ParamUndecState M)}
    (h : HasEdge (thm1OCN M) e) : HasEdge (thm2OCN M) e := by
  simp only [HasEdge, thm1OCN, List.mem_toFinset] at h
  simp only [HasEdge, thm2OCN, List.mem_toFinset, List.mem_append]
  exact Or.inl h

private theorem hasEdge_thm2_of_extra {M : Minsky2CM} {e : OCNEdge MinskySym (ParamUndecState M)}
    (h : Membership.mem (thm2ExtraTransList M) (e.src, e.sym, eff1 e.eff, e.dst)) :
    HasEdge (thm2OCN M) e := by
  simp only [HasEdge, thm2OCN, List.mem_toFinset, List.mem_append]
  exact Or.inr h

private theorem validPath_thm2_of_thm1 {M : Minsky2CM} {p q : ParamUndecState M}
    {pi : List (OCNEdge MinskySym (ParamUndecState M))}
    (h : ValidPath (thm1OCN M) p pi q) : ValidPath (thm2OCN M) p pi q := by
  induction h with
  | nil p => exact ValidPath.nil p
  | cons hs hd he _ ih => exact ValidPath.cons hs hd (hasEdge_thm2_of_thm1 he) ih

/-- Unified parameterization of the four counting-cheat checkers (`q3`, `q4`, `q5`, `q6`). -/
private def stateOfMode (M : Minsky2CM) (m : Fin 4) : ParamUndecState M :=
  match m.val with
  | 0 => ParamUndecState.q3
  | 1 => ParamUndecState.q4
  | 2 => ParamUndecState.q5
  | _ => ParamUndecState.q6

private def regOfMode (m : Fin 4) : Fin 2 :=
  if m.val < 2 then Fin.mk 0 (by omega) else Fin.mk 1 (by omega)

private def isPosMode (m : Fin 4) : Bool :=
  m.val = 0 || m.val = 2

private def potOfMode (m : Fin 4) (c : Minsky2Config) : Int :=
  if isPosMode m then (c.regs (regOfMode m) : Int) else -(c.regs (regOfMode m) : Int)

private def selfEffOfMode (m : Fin 4) (s : MinskySym) : Int :=
  match m.val, s with
  | 0, MinskySym.inc0 => 1
  | 0, MinskySym.decSucc0 => -1
  | 1, MinskySym.inc0 => -1
  | 1, MinskySym.decSucc0 => 1
  | 2, MinskySym.inc1 => 1
  | 2, MinskySym.decSucc1 => -1
  | 3, MinskySym.inc1 => -1
  | 3, MinskySym.decSucc1 => 1
  | _, _ => 0

private theorem hasEdge_mode_self {M : Minsky2CM} (m : Fin 4) (s : MinskySym)
    (hneSep : Not (s = MinskySym.sep)) (hneHalt : Not (s = MinskySym.halt)) :
    HasEdge (thm1OCN M)
      { src := stateOfMode M m, sym := s, eff := selfEffOfMode m s, dst := stateOfMode M m } := by
  have hm : m.val = 0 \/ m.val = 1 \/ m.val = 2 \/ m.val = 3 := by omega
  apply hasEdge_thm1_of_mem
  rcases hm with h | h | h | h
  all_goals
    cases s with
    | sep => exact absurd rfl hneSep
    | halt => exact absurd rfl hneHalt
    | _ => simp [stateOfMode, selfEffOfMode, h, thm1TransList]

private theorem minskyLegalSym_ne_halt_of_step {M : Minsky2CM} {cfg c' : Minsky2Config}
    (hs : minskyStep M cfg = some c') : Not (minskyLegalSym M cfg = MinskySym.halt) := by
  simp only [minskyStep] at hs
  simp only [minskyLegalSym]
  cases hp : M.prog[cfg.pc]? with
  | none => rw [hp] at hs; cases hs
  | some ins =>
    rw [hp] at hs
    cases ins with
    | halt => cases hs
    | inc r _ =>
      dsimp only
      by_cases h0 : r.val = 0
      . rw [ite_eq_left h0]; intro h; cases h
      . rw [ite_eq_right h0]; intro h; cases h
    | decJump r _ _ =>
      dsimp only
      by_cases h0 : r.val = 0
      . rw [ite_eq_left h0]
        by_cases hz : cfg.regs (Fin.mk 0 (by omega)) = 0
        . rw [ite_eq_left hz]; intro h; cases h
        . rw [ite_eq_right hz]; intro h; cases h
      . rw [ite_eq_right h0]
        by_cases hz : cfg.regs (Fin.mk 1 (by omega)) = 0
        . rw [ite_eq_left hz]; intro h; cases h
        . rw [ite_eq_right hz]; intro h; cases h

private theorem selfEffOfMode_eq_potDiff {M : Minsky2CM} (m : Fin 4) {c c' : Minsky2Config}
    (hs : minskyStep M c = some c') :
    selfEffOfMode m (minskyLegalSym M c) = potOfMode m c' - potOfMode m c := by
  simp only [minskyStep] at hs
  cases hp : M.prog[c.pc]? with
  | none => rw [hp] at hs; cases hs
  | some ins =>
    rw [hp] at hs
    have hm : m.val = 0 \/ m.val = 1 \/ m.val = 2 \/ m.val = 3 := by omega
    cases ins with
    | halt => cases hs
    | inc r next =>
      dsimp only at hs
      simp only [Option.some.injEq] at hs; rw [<- hs]
      have h0ne1 : Not ((0 : Fin 2) = 1) := by decide
      have h1ne0 : Not ((1 : Fin 2) = 0) := by decide
      by_cases h0 : r.val = 0
      . have hr : r = 0 := Fin.ext h0; subst hr
        have hsym : minskyLegalSym M c = MinskySym.inc0 := by simp [minskyLegalSym, hp]
        rw [hsym]
        rcases hm with h | h | h | h <;>
          (simp [selfEffOfMode, potOfMode, isPosMode, regOfMode, h,
            Function.update_self, Function.update_of_ne, h1ne0]; try omega)
      . have h1 : r.val = 1 := by have := r.isLt; omega
        have hr : r = 1 := Fin.ext h1; subst hr
        have hsym : minskyLegalSym M c = MinskySym.inc1 := by simp [minskyLegalSym, hp]
        rw [hsym]
        rcases hm with h | h | h | h <;>
          (simp [selfEffOfMode, potOfMode, isPosMode, regOfMode, h,
            Function.update_self, Function.update_of_ne, h0ne1]; try omega)
    | decJump r nz ns =>
      dsimp only at hs
      have h0ne1 : Not ((0 : Fin 2) = 1) := by decide
      have h1ne0 : Not ((1 : Fin 2) = 0) := by decide
      by_cases h0 : r.val = 0
      . have hr : r = 0 := Fin.ext h0; subst hr
        by_cases hz : c.regs 0 = 0
        . rw [ite_eq_left hz] at hs; simp only [Option.some.injEq] at hs; rw [<- hs]
          have hsym : minskyLegalSym M c = MinskySym.decZero0 := by
            simp [minskyLegalSym, hp, hz]
          rw [hsym]
          rcases hm with h | h | h | h <;>
            (simp [selfEffOfMode, potOfMode, isPosMode, regOfMode, h]; try omega)
        . rw [ite_eq_right hz] at hs; simp only [Option.some.injEq] at hs; rw [<- hs]
          have hsym : minskyLegalSym M c = MinskySym.decSucc0 := by
            simp [minskyLegalSym, hp, hz]
          rw [hsym]
          rcases hm with h | h | h | h <;>
            (simp [selfEffOfMode, potOfMode, isPosMode, regOfMode, h,
              Function.update_self, Function.update_of_ne, h1ne0]; try omega)
      . have h1 : r.val = 1 := by have := r.isLt; omega
        have hr : r = 1 := Fin.ext h1; subst hr
        by_cases hz : c.regs 1 = 0
        . rw [ite_eq_left hz] at hs; simp only [Option.some.injEq] at hs; rw [<- hs]
          have hsym : minskyLegalSym M c = MinskySym.decZero1 := by
            simp [minskyLegalSym, hp, hz]
          rw [hsym]
          rcases hm with h | h | h | h <;>
            (simp [selfEffOfMode, potOfMode, isPosMode, regOfMode, h]; try omega)
        . rw [ite_eq_right hz] at hs; simp only [Option.some.injEq] at hs; rw [<- hs]
          have hsym : minskyLegalSym M c = MinskySym.decSucc1 := by
            simp [minskyLegalSym, hp, hz]
          rw [hsym]
          rcases hm with h | h | h | h <;>
            (simp [selfEffOfMode, potOfMode, isPosMode, regOfMode, h,
              Function.update_self, Function.update_of_ne, h0ne1]; try omega)

private theorem thm1_mode_track_prefix (M : Minsky2CM) (m : Fin 4) :
    forall t, (forall j, j < t ->
        minskyStep M (minskyConfigAt M j) = some (minskyConfigAt M (j + 1))) ->
      Exists fun pi =>
        ValidPath (thm1OCN M) (stateOfMode M m) pi (stateOfMode M m) /\
        pathWord pi = minskyTracePrefix M t /\
        pathEffect pi = potOfMode m (minskyConfigAt M t) /\
        (if isPosMode m then 0 else -(t : Int)) <= minPrefixEffect pi /\
        maxPrefixEffect pi <= (if isPosMode m then (t : Int) else 0) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine Exists.intro [] (And.intro (ValidPath.nil _) (And.intro rfl (And.intro ?_ (And.intro ?_ ?_))))
    . cases hp : isPosMode m <;> simp [pathEffect, potOfMode, hp, minskyConfigAt, zeroConfig]
    . cases hp : isPosMode m <;> simp [minPrefixEffect]
    . cases hp : isPosMode m <;> simp [maxPrefixEffect]
  | succ t ih =>
    intro hsteps
    cases ih (fun j hj => hsteps j (by omega)) with
    | intro pi hpi =>
      have hst := hsteps t (Nat.lt_succ_self t)
      let sym := minskyLegalSym M (minskyConfigAt M t)
      let d := selfEffOfMode m sym
      have hed : HasEdge (thm1OCN M)
          { src := stateOfMode M m, sym := sym, eff := d, dst := stateOfMode M m } :=
        hasEdge_mode_self m sym (minskyLegalSym_ne_sep M _) (minskyLegalSym_ne_halt_of_step hst)
      have hdiff : d = potOfMode m (minskyConfigAt M (t + 1)) - potOfMode m (minskyConfigAt M t) :=
        selfEffOfMode_eq_potDiff m hst
      let ed : OCNEdge MinskySym (ParamUndecState M) :=
        { src := stateOfMode M m, sym := sym, eff := d, dst := stateOfMode M m }
      have hregLe0 : (minskyConfigAt M t).regs (regOfMode m) <= t :=
        minskyConfigAt_regs_le M t (regOfMode m)
      have hregLe : (minskyConfigAt M (t + 1)).regs (regOfMode m) <= t + 1 :=
        minskyConfigAt_regs_le M (t + 1) (regOfMode m)
      refine Exists.intro (pi ++ [ed])
        (And.intro (validPath_append hpi.1 (ValidPath.cons rfl rfl hed (ValidPath.nil _)))
          (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
      . rw [pathWord_append, hpi.2.1]
        simp only [minskyTracePrefix, List.range_succ, List.map_append, List.map_singleton, pathWord, ed, sym]
      . rw [pathEffect_append, hpi.2.2.1]; simp only [pathEffect, ed]; omega
      . rw [minPrefixEffect_append, hpi.2.2.1]
        simp only [minPrefixEffect, ed]
        have hmin := hpi.2.2.2.1
        cases hp : isPosMode m
        . rw [hp] at hmin
          simp only [potOfMode, hp, Bool.false_eq_true, ite_false] at hdiff hmin
          simp only [potOfMode, hp, Bool.false_eq_true, ite_false]; omega
        . rw [hp] at hmin
          simp only [potOfMode, hp, ite_true] at hdiff hmin
          simp only [potOfMode, hp, ite_true]; omega
      . rw [maxPrefixEffect_append, hpi.2.2.1]
        simp only [maxPrefixEffect, ed]
        have hmax := hpi.2.2.2.2
        cases hp : isPosMode m
        . rw [hp] at hmax
          simp only [potOfMode, hp, Bool.false_eq_true, ite_false] at hdiff hmax
          simp only [potOfMode, hp, Bool.false_eq_true, ite_false]; omega
        . rw [hp] at hmax
          simp only [potOfMode, hp, ite_true] at hdiff hmax
          simp only [potOfMode, hp, ite_true]; omega

private theorem heaven_path_any (M : Minsky2CM) (w : List MinskySym) :
    Exists fun pi =>
      ValidPath (thm1OCN M) ParamUndecState.heaven pi ParamUndecState.heaven /\
      pathWord pi = w /\ pathEffect pi = 0 /\ minPrefixEffect pi = 0 /\ maxPrefixEffect pi = 0 := by
  induction w with
  | nil =>
    exact Exists.intro [] (And.intro (ValidPath.nil _) (And.intro rfl (And.intro rfl (And.intro rfl rfl))))
  | cons s rest ih =>
    cases ih with | intro pi hpi =>
      let ed : OCNEdge MinskySym (ParamUndecState M) :=
        { src := ParamUndecState.heaven, sym := s, eff := 0, dst := ParamUndecState.heaven }
      have hed : HasEdge (thm1OCN M) ed := by
        apply hasEdge_thm1_of_mem
        simp only [thm1TransList, List.mem_append, List.mem_map, ed]
        left; left; left; left; right
        exact Exists.intro s (And.intro (mem_allMinskySyms s) rfl)
      refine Exists.intro (ed :: pi) (And.intro (ValidPath.cons rfl rfl hed hpi.1)
        (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
      . exact congrArg (List.cons s) hpi.2.1
      . simp [pathEffect, ed, hpi.2.2.1]
      . simp [minPrefixEffect, ed, hpi.2.2.2.1]
      . simp [maxPrefixEffect, ed, hpi.2.2.2.2]

private theorem q0_selfloop_nonsep (M : Minsky2CM) (w : List MinskySym)
    (hns : forall s, Membership.mem w s -> Not (s = MinskySym.sep)) :
    Exists fun pi =>
      ValidPath (thm1OCN M) ParamUndecState.q0 pi ParamUndecState.q0 /\
      pathWord pi = w /\ pathEffect pi = 0 /\ minPrefixEffect pi = 0 /\ maxPrefixEffect pi = 0 := by
  induction w with
  | nil =>
    exact Exists.intro [] (And.intro (ValidPath.nil _) (And.intro rfl (And.intro rfl (And.intro rfl rfl))))
  | cons s rest ih =>
    have hs : Not (s = MinskySym.sep) := hns s List.mem_cons_self
    cases ih (fun x hx => hns x (List.mem_cons_of_mem s hx)) with | intro pi hpi =>
      let ed : OCNEdge MinskySym (ParamUndecState M) :=
        { src := ParamUndecState.q0, sym := s, eff := 0, dst := ParamUndecState.q0 }
      have hed : HasEdge (thm1OCN M) ed := by
        apply hasEdge_thm1_of_mem
        simp only [thm1TransList, List.mem_append, List.mem_map, ed]
        left; left; left; left; left; left
        exact Exists.intro s (And.intro ((mem_nonSepSyms_iff s).mpr hs) rfl)
      refine Exists.intro (ed :: pi) (And.intro (ValidPath.cons rfl rfl hed hpi.1)
        (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
      . exact congrArg (List.cons s) hpi.2.1
      . simp [pathEffect, ed, hpi.2.2.1]
      . simp [minPrefixEffect, ed, hpi.2.2.2.1]
      . simp [maxPrefixEffect, ed, hpi.2.2.2.2]

private theorem q1_selfloop_nonsep (M : Minsky2CM) (w : List MinskySym)
    (hns : forall s, Membership.mem w s -> Not (s = MinskySym.sep)) :
    Exists fun pi =>
      ValidPath (thm1OCN M) ParamUndecState.q1 pi ParamUndecState.q1 /\
      pathWord pi = w /\ pathEffect pi = -(w.length : Int) /\
      minPrefixEffect pi = -(w.length : Int) /\ maxPrefixEffect pi = 0 := by
  induction w with
  | nil =>
    exact Exists.intro [] (And.intro (ValidPath.nil _) (And.intro rfl (And.intro rfl (And.intro rfl rfl))))
  | cons s rest ih =>
    have hs : Not (s = MinskySym.sep) := hns s List.mem_cons_self
    cases ih (fun x hx => hns x (List.mem_cons_of_mem s hx)) with | intro pi hpi =>
      let ed : OCNEdge MinskySym (ParamUndecState M) :=
        { src := ParamUndecState.q1, sym := s, eff := -1, dst := ParamUndecState.q1 }
      have hed : HasEdge (thm1OCN M) ed := by
        apply hasEdge_thm1_of_mem
        simp only [thm1TransList, List.mem_append, List.mem_map, ed]
        left; left; left; right
        exact Exists.intro s (And.intro ((mem_nonSepSyms_iff s).mpr hs) rfl)
      refine Exists.intro (ed :: pi) (And.intro (ValidPath.cons rfl rfl hed hpi.1)
        (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
      . exact congrArg (List.cons s) hpi.2.1
      . simp only [pathEffect, ed, hpi.2.2.1, List.length_cons]; omega
      . simp only [minPrefixEffect, ed, hpi.2.2.2.1, List.length_cons]; omega
      . simp only [maxPrefixEffect, ed, hpi.2.2.2.2]; omega

private theorem q7_selfloop_any (M : Minsky2CM) (w : List MinskySym) :
    Exists fun pi =>
      ValidPath (thm2OCN M) ParamUndecState.q7 pi ParamUndecState.q7 /\
      pathWord pi = w /\ pathEffect pi = -(w.length : Int) /\
      minPrefixEffect pi = -(w.length : Int) /\ maxPrefixEffect pi = 0 := by
  induction w with
  | nil =>
    exact Exists.intro [] (And.intro (ValidPath.nil _) (And.intro rfl (And.intro rfl (And.intro rfl rfl))))
  | cons s rest ih =>
    cases ih with | intro pi hpi =>
      let ed : OCNEdge MinskySym (ParamUndecState M) :=
        { src := ParamUndecState.q7, sym := s, eff := -1, dst := ParamUndecState.q7 }
      have hed : HasEdge (thm2OCN M) ed := by
        apply hasEdge_thm2_of_extra
        simp only [thm2ExtraTransList, List.mem_append, List.mem_map, ed]
        left; right
        exact Exists.intro s (And.intro (mem_allMinskySyms s) rfl)
      refine Exists.intro (ed :: pi) (And.intro (ValidPath.cons rfl rfl hed hpi.1)
        (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
      . exact congrArg (List.cons s) hpi.2.1
      . simp only [pathEffect, ed, hpi.2.2.1, List.length_cons]; omega
      . simp only [minPrefixEffect, ed, hpi.2.2.2.1, List.length_cons]; omega
      . simp only [maxPrefixEffect, ed, hpi.2.2.2.2]; omega

private theorem q0p_selfloop_any (M : Minsky2CM) (w : List MinskySym) :
    Exists fun pi =>
      ValidPath (thm2OCN M) ParamUndecState.q0p pi ParamUndecState.q0p /\
      pathWord pi = w /\ pathEffect pi = (w.length : Int) /\
      minPrefixEffect pi = 0 /\ maxPrefixEffect pi = (w.length : Int) := by
  induction w with
  | nil =>
    exact Exists.intro [] (And.intro (ValidPath.nil _) (And.intro rfl (And.intro rfl (And.intro rfl rfl))))
  | cons s rest ih =>
    cases ih with | intro pi hpi =>
      let ed : OCNEdge MinskySym (ParamUndecState M) :=
        { src := ParamUndecState.q0p, sym := s, eff := 1, dst := ParamUndecState.q0p }
      have hed : HasEdge (thm2OCN M) ed := by
        apply hasEdge_thm2_of_extra
        simp only [thm2ExtraTransList, List.mem_append, List.mem_map, ed]
        left; left; left; left
        exact Exists.intro s (And.intro (mem_allMinskySyms s) rfl)
      refine Exists.intro (ed :: pi) (And.intro (ValidPath.cons rfl rfl hed hpi.1)
        (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
      . exact congrArg (List.cons s) hpi.2.1
      . simp only [pathEffect, ed, hpi.2.2.1, List.length_cons]; omega
      . simp only [minPrefixEffect, ed, hpi.2.2.2.1]; omega
      . simp only [maxPrefixEffect, ed, hpi.2.2.2.2, List.length_cons]; omega

private theorem thm1_cmd_track_prefix (M : Minsky2CM) :
    forall t, (forall j, j < t ->
        minskyStep M (minskyConfigAt M j) = some (minskyConfigAt M (j + 1))) ->
      Exists fun pi =>
        ValidPath (thm1OCN M) (ParamUndecState.cmd (capPC M 0)) pi
          (ParamUndecState.cmd (capPC M (minskyConfigAt M t).pc)) /\
        pathWord pi = minskyTracePrefix M t /\
        pathEffect pi = 0 /\ minPrefixEffect pi = 0 /\ maxPrefixEffect pi = 0 := by
  intro t
  induction t with
  | zero =>
    intro _
    exact Exists.intro [] (And.intro (ValidPath.nil _) (And.intro rfl (And.intro rfl (And.intro rfl rfl))))
  | succ t ih =>
    intro hsteps
    cases ih (fun j hj => hsteps j (by omega)) with | intro pi hpi =>
      have hst := hsteps t (Nat.lt_succ_self t)
      let sym := minskyLegalSym M (minskyConfigAt M t)
      have hcn := cmdNext_of_legalSym M hst
      let ed : OCNEdge MinskySym (ParamUndecState M) :=
        { src := ParamUndecState.cmd (capPC M (minskyConfigAt M t).pc),
          sym := sym, eff := 0,
          dst := ParamUndecState.cmd (capPC M (minskyConfigAt M (t + 1)).pc) }
      have hed : HasEdge (thm1OCN M) ed := by
        apply hasEdge_thm1_of_mem
        simp only [thm1TransList, List.mem_append, List.mem_flatMap, List.mem_map, ed]
        left; right
        refine Exists.intro (capPC M (minskyConfigAt M t).pc) (And.intro (List.mem_finRange _)
          (Exists.intro sym (And.intro ((mem_nonSepSyms_iff sym).mpr (minskyLegalSym_ne_sep M _)) ?_)))
        simp only [sym, hcn]
      refine Exists.intro (pi ++ [ed])
        (And.intro (validPath_append hpi.1 (ValidPath.cons rfl rfl hed (ValidPath.nil _)))
          (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
      . rw [pathWord_append, hpi.2.1]
        simp only [minskyTracePrefix, List.range_succ, List.map_append, List.map_singleton, pathWord, ed, sym]
      . rw [pathEffect_append, hpi.2.2.1]; simp [pathEffect, ed]
      . rw [minPrefixEffect_append, hpi.2.2.2.1, hpi.2.2.1]; simp [minPrefixEffect, ed]
      . rw [maxPrefixEffect_append, hpi.2.2.2.2, hpi.2.2.1]; simp [maxPrefixEffect, ed]

private theorem split_first_sep (w : List MinskySym) :
    (forall s, Membership.mem w s -> Not (s = MinskySym.sep)) \/
    Exists fun pre => Exists fun tail =>
      w = pre ++ MinskySym.sep :: tail /\
      (forall s, Membership.mem pre s -> Not (s = MinskySym.sep)) := by
  induction w with
  | nil => exact Or.inl (fun _ h => by cases h)
  | cons s rest ih =>
    by_cases hsep : s = MinskySym.sep
    . subst hsep
      exact Or.inr (Exists.intro [] (Exists.intro rest (And.intro rfl (fun _ h => by cases h))))
    . cases ih with
      | inl hns =>
        refine Or.inl (fun x hx => ?_)
        cases List.mem_cons.mp hx with
        | inl hEq => subst hEq; exact hsep
        | inr hT => exact hns x hT
      | inr hex =>
        cases hex with | intro pre h => cases h with | intro tail ht =>
          refine Or.inr (Exists.intro (s :: pre) (Exists.intro tail (And.intro (by rw [ht.1]; rfl) ?_)))
          intro x hx
          cases List.mem_cons.mp hx with
          | inl hEq => subst hEq; exact hsep
          | inr hT => exact ht.2 x hT

private theorem minsky_halts_step_prefix (M : Minsky2CM) {t : Nat} {cEnd : Minsky2Config}
    (hh : MinskyHaltsIn M t (zeroConfig 2) cEnd) :
    (forall j, j < t -> minskyStep M (minskyConfigAt M j) = some (minskyConfigAt M (j + 1))) /\
    minskyConfigAt M t = cEnd /\
    minskyStep M cEnd = none := by
  have hsn : minskyStepN M t (zeroConfig 2) = some cEnd := hh.1
  have hterm : minskyStep M cEnd = none := hh.2
  have hcAt : minskyConfigAt M t = cEnd := minskyStepN_some_configAt M t cEnd hsn
  refine And.intro ?_ (And.intro hcAt hterm)
  intro j hj
  have hsplit : forall k, k <= t -> Exists fun ck => minskyStepN M k (zeroConfig 2) = some ck := by
    intro k hk
    have hadd : k + (t - k) = t := by omega
    have hsn' : minskyStepN M (k + (t - k)) (zeroConfig 2) = some cEnd := by rw [hadd]; exact hsn
    simp only [minskyStepN] at hsn'
    rw [detStepN_add (minskyStep M) k (t - k) (zeroConfig 2)] at hsn'
    cases hsk : detStepN (minskyStep M) k (zeroConfig 2) with
    | none => rw [hsk] at hsn'; cases hsn'
    | some ck => exact Exists.intro ck hsk
  cases hsplit j (by omega) with | intro cj hcj =>
    cases hsplit (j + 1) (by omega) with | intro cj1 hcj1 =>
      have h1 := minskyStepN_some_configAt M j cj hcj
      have h2 := minskyStepN_some_configAt M (j + 1) cj1 hcj1
      rw [minskyStepN_succ_right, hcj, Option.bind_some] at hcj1
      rw [h1, h2, hcj1]

/-! ## Section 3: Forward Escapes and Halting-to-Universality Directions -/

private theorem thm1_long_segment_escape (M : Minsky2CM) {t : Nat} {cEnd : Minsky2Config}
    (hh : MinskyHaltsIn M t (zeroConfig 2) cEnd)
    (seg : List MinskySym) (hns : forall s, Membership.mem seg s -> Not (s = MinskySym.sep))
    (hlen : t + 2 <= seg.length) :
    (Exists fun pi =>
      ValidPath (thm1OCN M) ParamUndecState.q0 pi ParamUndecState.heaven /\
      pathWord pi = MinskySym.sep :: seg /\
      pathEffect pi = 0 /\ minPrefixEffect pi = 0 /\ maxPrefixEffect pi = 0) \/
    (Exists fun j => Exists fun pi =>
      j <= t /\
      ValidPath (thm1OCN M) ParamUndecState.q0 pi ParamUndecState.q0 /\
      pathWord pi = MinskySym.sep :: seg.take (j + 1) /\
      0 <= pathEffect pi /\ pathEffect pi <= (t : Int) /\
      -(t : Int) <= minPrefixEffect pi /\ maxPrefixEffect pi <= (t : Int)) := by
  have hpre := minsky_halts_step_prefix M hh
  have hsteps := hpre.1
  have hcEndEq := hpre.2.1
  have hterm := hpre.2.2
  have hdiff : (forall j, j <= t -> seg[j]? = some (minskyLegalSym M (minskyConfigAt M j))) \/
      Exists fun j => j <= t /\
        (forall i, i < j -> seg[i]? = some (minskyLegalSym M (minskyConfigAt M i))) /\
        Not (seg[j]? = some (minskyLegalSym M (minskyConfigAt M j))) := by
    have haux : forall k, k <= t + 1 ->
        (forall j, j < k -> seg[j]? = some (minskyLegalSym M (minskyConfigAt M j))) \/
        Exists fun j => j < k /\
          (forall i, i < j -> seg[i]? = some (minskyLegalSym M (minskyConfigAt M i))) /\
          Not (seg[j]? = some (minskyLegalSym M (minskyConfigAt M j))) := by
      intro k
      induction k with
      | zero => intro _; exact Or.inl (fun j hj => by omega)
      | succ k ih =>
        intro hk
        cases ih (by omega) with
        | inr hex =>
          cases hex with | intro j hj =>
            exact Or.inr (Exists.intro j (And.intro (by omega) hj.2))
        | inl hall =>
          by_cases heq : seg[k]? = some (minskyLegalSym M (minskyConfigAt M k))
          . refine Or.inl (fun j hj => ?_)
            by_cases hjk : j < k
            . exact hall j hjk
            . have hEq : j = k := by omega
              subst hEq; exact heq
          . exact Or.inr (Exists.intro k (And.intro (Nat.lt_succ_self k) (And.intro hall heq)))
    cases haux (t + 1) (Nat.le_refl _) with
    | inl hall => exact Or.inl (fun j hj => hall j (by omega))
    | inr hex => cases hex with | intro j hj => exact Or.inr (Exists.intro j (And.intro (by omega) hj.2))
  have heSepCmd : HasEdge (thm1OCN M)
      { src := ParamUndecState.q0, sym := MinskySym.sep, eff := 0,
        dst := ParamUndecState.cmd (capPC M 0) } := by
    apply hasEdge_thm1_of_mem; simp [thm1TransList]
  have htakeEq : forall k, k <= t ->
      (forall i, i < k -> seg[i]? = some (minskyLegalSym M (minskyConfigAt M i))) ->
      seg.take k = minskyTracePrefix M k := by
    intro k hk hall
    apply List.ext_getElem
    . rw [List.length_take, minskyTracePrefix_length]; omega
    . intro i h1 _
      rw [List.getElem_take]
      have hik : i < k := by rw [List.length_take] at h1; omega
      simp only [minskyTracePrefix, List.getElem_map, List.getElem_range]
      have hgi := hall i hik
      rw [List.getElem?_eq_getElem (by omega)] at hgi
      exact Option.some.inj hgi
  cases hdiff with
  | inl hall =>
    left
    cases thm1_cmd_track_prefix M t hsteps with | intro piCmd hCmd =>
      have hhaltSym : minskyLegalSym M (minskyConfigAt M t) = MinskySym.halt := by
        rw [hcEndEq]; simp only [minskyStep] at hterm; simp only [minskyLegalSym]
        cases hp : M.prog[cEnd.pc]? with
        | none => rfl
        | some ins =>
          rw [hp] at hterm
          cases ins with
          | halt => rfl
          | inc _ _ => cases hterm
          | decJump r _ _ =>
            dsimp only at hterm
            by_cases hz : cEnd.regs r = 0
            . rw [ite_eq_left hz] at hterm; cases hterm
            . rw [ite_eq_right hz] at hterm; cases hterm
      have hstT : seg[t]'(by omega) = MinskySym.halt := by
        have ht0 := hall t (Nat.le_refl t)
        rw [List.getElem?_eq_getElem (by omega), hhaltSym] at ht0
        exact Option.some.inj ht0
      have hcnT : cmdNext M (capPC M (minskyConfigAt M t).pc) MinskySym.halt = some (afterHaltPC M) := by
        rw [hcEndEq]; simp only [minskyStep] at hterm
        by_cases hlt : cEnd.pc < M.prog.length
        . have hcap : (capPC M cEnd.pc).val = cEnd.pc := by simp [capPC, hlt]
          have hne : Not (cEnd.pc = M.prog.length + 1) := by omega
          simp only [cmdNext, hcap]
          rw [ite_eq_right hne]
          cases hp : M.prog[cEnd.pc]? with
          | none => rfl
          | some ins =>
            rw [hp] at hterm
            cases ins with
            | halt => rfl
            | inc _ _ => cases hterm
            | decJump r _ _ =>
              dsimp only at hterm
              by_cases hz : cEnd.regs r = 0
              . rw [ite_eq_left hz] at hterm; cases hterm
              . rw [ite_eq_right hz] at hterm; cases hterm
        . have hcap : (capPC M cEnd.pc).val = M.prog.length := by simp [capPC, hlt]
          have hne : Not (M.prog.length = M.prog.length + 1) := by omega
          have hnone : M.prog[M.prog.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
          simp only [cmdNext, hcap]
          rw [ite_eq_right hne, hnone]
      let edHalt : OCNEdge MinskySym (ParamUndecState M) :=
        { src := ParamUndecState.cmd (capPC M (minskyConfigAt M t).pc),
          sym := MinskySym.halt, eff := 0, dst := ParamUndecState.cmd (afterHaltPC M) }
      have hedHalt : HasEdge (thm1OCN M) edHalt := by
        apply hasEdge_thm1_of_mem
        simp only [thm1TransList, List.mem_append, List.mem_flatMap, List.mem_map, edHalt]
        left; right
        refine Exists.intro (capPC M (minskyConfigAt M t).pc) (And.intro (List.mem_finRange _)
          (Exists.intro MinskySym.halt (And.intro ((mem_nonSepSyms_iff _).mpr (fun h => by cases h)) ?_)))
        simp only [hcnT]
      let sAfter := seg[t + 1]'(by omega)
      have hsAfterNe : Not (sAfter = MinskySym.sep) := hns sAfter (List.getElem_mem _)
      have hcnAfter : cmdNext M (afterHaltPC M) sAfter = none := by simp [cmdNext, afterHaltPC]
      let edCheat : OCNEdge MinskySym (ParamUndecState M) :=
        { src := ParamUndecState.cmd (afterHaltPC M), sym := sAfter, eff := 0,
          dst := ParamUndecState.heaven }
      have hedCheat : HasEdge (thm1OCN M) edCheat := by
        apply hasEdge_thm1_of_mem
        simp only [thm1TransList, List.mem_append, List.mem_flatMap, List.mem_map, edCheat]
        left; right
        refine Exists.intro (afterHaltPC M) (And.intro (List.mem_finRange _)
          (Exists.intro sAfter (And.intro ((mem_nonSepSyms_iff _).mpr hsAfterNe) ?_)))
        simp only [hcnAfter]
      cases heaven_path_any M (seg.drop (t + 2)) with | intro piHeav hHeav =>
        let edSep : OCNEdge MinskySym (ParamUndecState M) :=
          { src := ParamUndecState.q0, sym := MinskySym.sep, eff := 0,
            dst := ParamUndecState.cmd (capPC M 0) }
        let piFull := edSep :: (piCmd ++ [edHalt, edCheat] ++ piHeav)
        have hvalid : ValidPath (thm1OCN M) ParamUndecState.q0 piFull ParamUndecState.heaven :=
          ValidPath.cons rfl rfl heSepCmd
            (validPath_append (validPath_append hCmd.1
              (ValidPath.cons rfl rfl hedHalt (ValidPath.cons rfl rfl hedCheat (ValidPath.nil _)))) hHeav.1)
        have hsegSplit : seg = seg.take t ++ [seg[t]'(by omega), seg[t + 1]'(by omega)] ++ seg.drop (t + 2) := by
          have h1 : seg = seg.take (t + 2) ++ seg.drop (t + 2) := (List.take_append_drop (t + 2) seg).symm
          have h2 : seg.take (t + 2) = seg.take (t + 1) ++ [seg[t + 1]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          have h3 : seg.take (t + 1) = seg.take t ++ [seg[t]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          calc seg = seg.take (t + 2) ++ seg.drop (t + 2) := h1
            _ = (seg.take (t + 1) ++ [seg[t + 1]'(by omega)]) ++ seg.drop (t + 2) := by rw [h2]
            _ = ((seg.take t ++ [seg[t]'(by omega)]) ++ [seg[t + 1]'(by omega)]) ++ seg.drop (t + 2) := by rw [h3]
            _ = seg.take t ++ [seg[t]'(by omega), seg[t + 1]'(by omega)] ++ seg.drop (t + 2) := by
                simp [List.append_assoc]
        refine Exists.intro piFull (And.intro hvalid (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
        . simp only [piFull, pathWord, List.map_cons, List.map_append, edSep, edHalt, edCheat]
          have hwCmd : List.map OCNEdge.sym piCmd = minskyTracePrefix M t := hCmd.2.1
          have hwHeav : List.map OCNEdge.sym piHeav = seg.drop (t + 2) := hHeav.2.1
          rw [hwCmd, hwHeav, <- htakeEq t (Nat.le_refl t) (fun i hi => hall i (by omega)), <- hstT]
          congr 1
          exact Eq.trans (by simp [sAfter, List.append_assoc]) hsegSplit.symm
        . simp only [piFull, pathEffect, pathEffect_append, edSep, edHalt, edCheat,
            hCmd.2.2.1, hHeav.2.2.1]; omega
        . simp only [piFull, minPrefixEffect, minPrefixEffect_append, pathEffect_append, pathEffect,
            edSep, edHalt, edCheat, hCmd.2.2.1, hCmd.2.2.2.1, hHeav.2.2.2.1]; omega
        . simp only [piFull, maxPrefixEffect, maxPrefixEffect_append, pathEffect_append, pathEffect,
            edSep, edHalt, edCheat, hCmd.2.2.1, hCmd.2.2.2.2, hHeav.2.2.2.2]; omega
  | inr hex =>
    cases hex with | intro j hj =>
      have hjLe : j <= t := hj.1
      have hmatch := hj.2.1
      have hne0 := hj.2.2
      let sJ := seg[j]'(by omega)
      have hne : Not (sJ = minskyLegalSym M (minskyConfigAt M j)) := by
        intro heq
        apply hne0
        rw [List.getElem?_eq_getElem (by omega)]
        exact congrArg some heq
      have hsJNe : Not (sJ = MinskySym.sep) := hns sJ (List.getElem_mem _)
      have hstepsJ : forall i, i < j -> minskyStep M (minskyConfigAt M i) = some (minskyConfigAt M (i + 1)) :=
        fun i hi => hsteps i (by omega)
      have htakeJ1 : seg.take (j + 1) = minskyTracePrefix M j ++ [sJ] := by
        rw [List.take_succ_eq_append_getElem (by omega), htakeEq j hjLe hmatch]
      by_cases hcnNone : cmdNext M (capPC M (minskyConfigAt M j).pc) sJ = none
      . left
        cases thm1_cmd_track_prefix M j hstepsJ with | intro piCmd hCmd =>
          let edCheat : OCNEdge MinskySym (ParamUndecState M) :=
            { src := ParamUndecState.cmd (capPC M (minskyConfigAt M j).pc),
              sym := sJ, eff := 0, dst := ParamUndecState.heaven }
          have hedCheat : HasEdge (thm1OCN M) edCheat := by
            apply hasEdge_thm1_of_mem
            simp only [thm1TransList, List.mem_append, List.mem_flatMap, List.mem_map, edCheat]
            left; right
            refine Exists.intro (capPC M (minskyConfigAt M j).pc) (And.intro (List.mem_finRange _)
              (Exists.intro sJ (And.intro ((mem_nonSepSyms_iff _).mpr hsJNe) ?_)))
            simp only [hcnNone]
          cases heaven_path_any M (seg.drop (j + 1)) with | intro piHeav hHeav =>
            let edSep : OCNEdge MinskySym (ParamUndecState M) :=
              { src := ParamUndecState.q0, sym := MinskySym.sep, eff := 0,
                dst := ParamUndecState.cmd (capPC M 0) }
            let piFull := edSep :: (piCmd ++ [edCheat] ++ piHeav)
            have hvalid : ValidPath (thm1OCN M) ParamUndecState.q0 piFull ParamUndecState.heaven :=
              ValidPath.cons rfl rfl heSepCmd
                (validPath_append (validPath_append hCmd.1 (ValidPath.cons rfl rfl hedCheat (ValidPath.nil _))) hHeav.1)
            refine Exists.intro piFull (And.intro hvalid (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
            . simp only [piFull, pathWord, List.map_cons, List.map_append, edSep, edCheat]
              have hwCmd : List.map OCNEdge.sym piCmd = minskyTracePrefix M j := hCmd.2.1
              have hwHeav : List.map OCNEdge.sym piHeav = seg.drop (j + 1) := hHeav.2.1
              rw [hwCmd, hwHeav]; congr 1
              have hsp : seg = seg.take (j + 1) ++ seg.drop (j + 1) := (List.take_append_drop (j + 1) seg).symm
              rw [htakeJ1] at hsp; simpa [List.append_assoc] using hsp.symm
            . simp only [piFull, pathEffect, pathEffect_append, edSep, edCheat,
                hCmd.2.2.1, hHeav.2.2.1]; omega
            . simp only [piFull, minPrefixEffect, minPrefixEffect_append, pathEffect_append, pathEffect,
                edSep, edCheat, hCmd.2.2.1, hCmd.2.2.2.1, hHeav.2.2.2.1]; omega
            . simp only [piFull, maxPrefixEffect, maxPrefixEffect_append, pathEffect_append, pathEffect,
                edSep, edCheat, hCmd.2.2.1, hCmd.2.2.2.2, hHeav.2.2.2.2]; omega
      . right
        let cfgJ := minskyConfigAt M j
        have hltPC : cfgJ.pc < M.prog.length := by
          by_cases hlt : cfgJ.pc < M.prog.length
          . exact hlt
          . exfalso
            have hcap : (capPC M (minskyConfigAt M j).pc).val = M.prog.length := by
              have hlt' : Not ((minskyConfigAt M j).pc < M.prog.length) := hlt
              simp [capPC, hlt']
            have hne1 : Not (M.prog.length = M.prog.length + 1) := by omega
            have hnone : M.prog[M.prog.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
            have hnoneC : M.prog[cfgJ.pc]? = none := List.getElem?_eq_none (by omega)
            simp only [cmdNext, hcap] at hcnNone
            rw [ite_eq_right hne1, hnone] at hcnNone
            have hleg : minskyLegalSym M cfgJ = MinskySym.halt := by simp [minskyLegalSym, hnoneC]
            cases hsj : sJ with
            | halt => exact hne (hsj.trans hleg.symm)
            | _ => rw [hsj] at hcnNone; exact hcnNone rfl
        have hcap : (capPC M (minskyConfigAt M j).pc).val = cfgJ.pc := by
          have hlt' : (minskyConfigAt M j).pc < M.prog.length := hltPC
          simp [capPC, hlt', cfgJ]
        have hne1 : Not (cfgJ.pc = M.prog.length + 1) := by omega
        simp only [cmdNext, hcap] at hcnNone
        rw [ite_eq_right hne1] at hcnNone
        have hfinish : forall (m : Fin 4) (dBack : Int),
            HasEdge (thm1OCN M) { src := ParamUndecState.q0, sym := MinskySym.sep, eff := 0, dst := stateOfMode M m } ->
            HasEdge (thm1OCN M) { src := stateOfMode M m, sym := sJ, eff := dBack, dst := ParamUndecState.q0 } ->
            0 <= potOfMode m cfgJ + dBack ->
            potOfMode m cfgJ + dBack <= (t : Int) ->
            Exists fun j' => Exists fun pi =>
              j' <= t /\ ValidPath (thm1OCN M) ParamUndecState.q0 pi ParamUndecState.q0 /\
              pathWord pi = MinskySym.sep :: seg.take (j' + 1) /\
              0 <= pathEffect pi /\ pathEffect pi <= (t : Int) /\
              -(t : Int) <= minPrefixEffect pi /\ maxPrefixEffect pi <= (t : Int) := by
          intro m dBack hedSep hedBack hlo hhi
          dsimp only [cfgJ] at hlo hhi
          have hregJ : (minskyConfigAt M j).regs (regOfMode m) <= j := minskyConfigAt_regs_le M j (regOfMode m)
          cases thm1_mode_track_prefix M m j hstepsJ with | intro piM hM =>
            let edSep : OCNEdge MinskySym (ParamUndecState M) :=
              { src := ParamUndecState.q0, sym := MinskySym.sep, eff := 0, dst := stateOfMode M m }
            let edBack : OCNEdge MinskySym (ParamUndecState M) :=
              { src := stateOfMode M m, sym := sJ, eff := dBack, dst := ParamUndecState.q0 }
            let piFull := edSep :: (piM ++ [edBack])
            refine Exists.intro j (Exists.intro piFull (And.intro hjLe
              (And.intro (ValidPath.cons rfl rfl hedSep
                (validPath_append hM.1 (ValidPath.cons rfl rfl hedBack (ValidPath.nil _))))
                (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
            . simp only [piFull, pathWord, List.map_cons, List.map_append, edSep, edBack]
              have hwM : List.map OCNEdge.sym piM = minskyTracePrefix M j := hM.2.1
              rw [hwM, htakeJ1]; rfl
            . simp only [piFull, pathEffect, pathEffect_append, edSep, edBack, hM.2.2.1]; omega
            . simp only [piFull, pathEffect, pathEffect_append, edSep, edBack, hM.2.2.1]; omega
            . simp only [piFull, minPrefixEffect, minPrefixEffect_append, edSep, edBack, hM.2.2.1]
              have hmin := hM.2.2.2.1
              cases hp : isPosMode m
              . rw [hp] at hmin
                simp only [potOfMode, hp, Bool.false_eq_true, ite_false] at hlo hhi hmin
                simp only [potOfMode, hp, Bool.false_eq_true, ite_false]; omega
              . rw [hp] at hmin
                simp only [potOfMode, hp, ite_true] at hlo hhi hmin
                simp only [potOfMode, hp, ite_true]; omega
            . simp only [piFull, maxPrefixEffect, maxPrefixEffect_append, edSep, edBack, hM.2.2.1]
              have hmax := hM.2.2.2.2
              cases hp : isPosMode m
              . rw [hp] at hmax
                simp only [potOfMode, hp, Bool.false_eq_true, ite_false] at hlo hhi hmax
                simp only [potOfMode, hp, Bool.false_eq_true, ite_false]; omega
              . rw [hp] at hmax
                simp only [potOfMode, hp, ite_true] at hlo hhi hmax
                simp only [potOfMode, hp, ite_true]; omega
        cases hp : M.prog[cfgJ.pc]? with
        | none =>
          have h1 := List.getElem?_eq_some_iff.mpr (Exists.intro hltPC rfl)
          rw [hp] at h1; cases h1
        | some ins =>
          rw [hp] at hcnNone
          cases ins with
          | halt =>
            have hleg : minskyLegalSym M cfgJ = MinskySym.halt := by simp [minskyLegalSym, hp]
            cases hsj : sJ with
            | halt => exact absurd (hsj.trans hleg.symm) hne
            | _ => rw [hsj] at hcnNone; exact absurd rfl hcnNone
          | inc r next =>
            dsimp only at hcnNone
            by_cases h0 : r.val = 0
            . rw [ite_eq_left h0] at hcnNone
              have hr : r = 0 := Fin.ext h0
              have hleg : minskyLegalSym M cfgJ = MinskySym.inc0 := by simp [minskyLegalSym, hp, hr]
              cases hsj : sJ with
              | inc0 => exact absurd (hsj.trans hleg.symm) hne
              | _ => rw [hsj] at hcnNone; exact absurd rfl hcnNone
            . rw [ite_eq_right h0] at hcnNone
              have hr : Not (r = 0) := fun heq => h0 (congrArg Fin.val heq)
              have hleg : minskyLegalSym M cfgJ = MinskySym.inc1 := by simp [minskyLegalSym, hp, hr]
              cases hsj : sJ with
              | inc1 => exact absurd (hsj.trans hleg.symm) hne
              | _ => rw [hsj] at hcnNone; exact absurd rfl hcnNone
          | decJump r nz ns =>
            dsimp only at hcnNone
            by_cases h0 : r.val = 0
            . rw [ite_eq_left h0] at hcnNone
              have hr : r = 0 := Fin.ext h0
              by_cases hz : cfgJ.regs 0 = 0
              . have hleg : minskyLegalSym M cfgJ = MinskySym.decZero0 := by
                  simp [minskyLegalSym, hp, hr, hz]
                have hsJEq : sJ = MinskySym.decSucc0 := by
                  cases hsj : sJ with
                  | decSucc0 => rfl
                  | decZero0 => exact absurd (hsj.trans hleg.symm) hne
                  | _ => rw [hsj] at hcnNone; exact absurd rfl hcnNone
                refine hfinish (Fin.mk 1 (by omega)) 0 ?_ ?_ ?_ ?_
                . apply hasEdge_thm1_of_mem; simp [stateOfMode, thm1TransList]
                . rw [hsJEq]; apply hasEdge_thm1_of_mem; simp [stateOfMode, thm1TransList]
                . simp [potOfMode, isPosMode, regOfMode, hz]
                . simp [potOfMode, isPosMode, regOfMode, hz]
              . have hleg : minskyLegalSym M cfgJ = MinskySym.decSucc0 := by
                  simp [minskyLegalSym, hp, hr, hz]
                have hsJEq : sJ = MinskySym.decZero0 := by
                  cases hsj : sJ with
                  | decZero0 => rfl
                  | decSucc0 => exact absurd (hsj.trans hleg.symm) hne
                  | _ => rw [hsj] at hcnNone; exact absurd rfl hcnNone
                have hregLe : cfgJ.regs 0 <= j := minskyConfigAt_regs_le M j 0
                refine hfinish (Fin.mk 0 (by omega)) (-1) ?_ ?_ ?_ ?_
                . apply hasEdge_thm1_of_mem; simp [stateOfMode, thm1TransList]
                . rw [hsJEq]; apply hasEdge_thm1_of_mem; simp [stateOfMode, thm1TransList]
                . simp [potOfMode, isPosMode, regOfMode]; omega
                . simp [potOfMode, isPosMode, regOfMode]; omega
            . rw [ite_eq_right h0] at hcnNone
              have hr : Not (r = 0) := fun heq => h0 (congrArg Fin.val heq)
              by_cases hz : cfgJ.regs 1 = 0
              . have hleg : minskyLegalSym M cfgJ = MinskySym.decZero1 := by
                  simp [minskyLegalSym, hp, hr, hz]
                have hsJEq : sJ = MinskySym.decSucc1 := by
                  cases hsj : sJ with
                  | decSucc1 => rfl
                  | decZero1 => exact absurd (hsj.trans hleg.symm) hne
                  | _ => rw [hsj] at hcnNone; exact absurd rfl hcnNone
                refine hfinish (Fin.mk 3 (by omega)) 0 ?_ ?_ ?_ ?_
                . apply hasEdge_thm1_of_mem; simp [stateOfMode, thm1TransList]
                . rw [hsJEq]; apply hasEdge_thm1_of_mem; simp [stateOfMode, thm1TransList]
                . simp [potOfMode, isPosMode, regOfMode, hz]
                . simp [potOfMode, isPosMode, regOfMode, hz]
              . have hleg : minskyLegalSym M cfgJ = MinskySym.decSucc1 := by
                  simp [minskyLegalSym, hp, hr, hz]
                have hsJEq : sJ = MinskySym.decZero1 := by
                  cases hsj : sJ with
                  | decZero1 => rfl
                  | decSucc1 => exact absurd (hsj.trans hleg.symm) hne
                  | _ => rw [hsj] at hcnNone; exact absurd rfl hcnNone
                have hregLe : cfgJ.regs 1 <= j := minskyConfigAt_regs_le M j 1
                refine hfinish (Fin.mk 2 (by omega)) (-1) ?_ ?_ ?_ ?_
                . apply hasEdge_thm1_of_mem; simp [stateOfMode, thm1TransList]
                . rw [hsJEq]; apply hasEdge_thm1_of_mem; simp [stateOfMode, thm1TransList]
                . simp [potOfMode, isPosMode, regOfMode]; omega
                . simp [potOfMode, isPosMode, regOfMode]; omega

private theorem thm1_forward_strong (M : Minsky2CM) {t : Nat} {cEnd : Minsky2Config}
    (hh : MinskyHaltsIn M t (zeroConfig 2) cEnd) :
    forall (len : Nat) (w : List MinskySym) (c : Nat),
      w.length <= len -> t + 2 <= c -> LangFrom (thm1OCN M) ParamUndecState.q0 c w := by
  intro len
  induction len with
  | zero =>
    intro w c hlen _
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw
    rw [langFrom_iff_path]
    exact Exists.intro ParamUndecState.q0 (Exists.intro []
      (And.intro (ValidPath.nil _) (And.intro (by simp [thm1OCN])
        (And.intro rfl (by simp [ExecutableFrom, minPrefixEffect])))))
  | succ len ih =>
    intro w c hlen hc
    cases split_first_sep w with
    | inl hns =>
      cases q0_selfloop_nonsep M w hns with | intro pi hpi =>
        rw [langFrom_iff_path]
        refine Exists.intro ParamUndecState.q0 (Exists.intro pi
          (And.intro hpi.1 (And.intro (by simp [thm1OCN]) (And.intro hpi.2.1 ?_))))
        simp only [ExecutableFrom, hpi.2.2.2.1]; omega
    | inr hex =>
      cases hex with | intro pre h => cases h with | intro tail hpre =>
        cases q0_selfloop_nonsep M pre hpre.2 with | intro piPre hpiPre =>
          have hsegCase : forall (seg rest : List MinskySym),
              tail = seg ++ rest ->
              (forall s, Membership.mem seg s -> Not (s = MinskySym.sep)) ->
              (rest = [] \/ Exists fun after => rest = MinskySym.sep :: after) ->
              LangFrom (thm1OCN M) ParamUndecState.q0 c w := by
            intro seg rest htailEq hnsSeg hrestForm
            by_cases hshort : seg.length < t + 2
            . cases q1_selfloop_nonsep M seg hnsSeg with | intro piQ1 hQ1 =>
                let edSep1 : OCNEdge MinskySym (ParamUndecState M) :=
                  { src := ParamUndecState.q0, sym := MinskySym.sep, eff := 0, dst := ParamUndecState.q1 }
                have hed1 : HasEdge (thm1OCN M) edSep1 := by apply hasEdge_thm1_of_mem; simp [edSep1, thm1TransList]
                cases hrestForm with
                | inl hnil =>
                  rw [hnil, List.append_nil] at htailEq
                  rw [langFrom_iff_path]
                  refine Exists.intro ParamUndecState.q1 (Exists.intro (piPre ++ edSep1 :: piQ1)
                    (And.intro (validPath_append hpiPre.1 (ValidPath.cons rfl rfl hed1 hQ1.1))
                      (And.intro (by simp [thm1OCN]) (And.intro ?_ ?_))))
                  . rw [pathWord_append, hpiPre.2.1, hpre.1, htailEq]
                    have hwQ1 : List.map OCNEdge.sym piQ1 = seg := hQ1.2.1
                    simp [pathWord, edSep1, hwQ1]
                  . simp only [ExecutableFrom, minPrefixEffect_append, hpiPre.2.2.1, hpiPre.2.2.2.1,
                      minPrefixEffect, edSep1, hQ1.2.2.2.1]; omega
                | inr ha =>
                  cases ha with | intro after haEq =>
                    cases heaven_path_any M after with | intro piHeav hHeav =>
                      let edSep2 : OCNEdge MinskySym (ParamUndecState M) :=
                        { src := ParamUndecState.q1, sym := MinskySym.sep, eff := -1, dst := ParamUndecState.heaven }
                      have hed2 : HasEdge (thm1OCN M) edSep2 := by
                        apply hasEdge_thm1_of_mem; simp [edSep2, thm1TransList]
                      rw [langFrom_iff_path]
                      refine Exists.intro ParamUndecState.heaven
                        (Exists.intro (piPre ++ edSep1 :: (piQ1 ++ edSep2 :: piHeav))
                          (And.intro (validPath_append hpiPre.1 (ValidPath.cons rfl rfl hed1
                            (validPath_append hQ1.1 (ValidPath.cons rfl rfl hed2 hHeav.1))))
                            (And.intro (by simp [thm1OCN]) (And.intro ?_ ?_))))
                      . rw [pathWord_append, hpiPre.2.1, hpre.1, htailEq, haEq]
                        have hwQ1 : List.map OCNEdge.sym piQ1 = seg := hQ1.2.1
                        have hwH : List.map OCNEdge.sym piHeav = after := hHeav.2.1
                        simp [pathWord, edSep1, edSep2, hwQ1, hwH]
                      . simp only [ExecutableFrom, minPrefixEffect_append, hpiPre.2.2.1, hpiPre.2.2.2.1,
                          minPrefixEffect, edSep1, edSep2, hQ1.2.2.1, hQ1.2.2.2.1, hHeav.2.2.2.1]; omega
            . cases thm1_long_segment_escape M hh seg hnsSeg (by omega) with
              | inl hHeav =>
                cases hHeav with | intro piEsc hEsc =>
                  cases heaven_path_any M rest with | intro piTail hTail =>
                    rw [langFrom_iff_path]
                    refine Exists.intro ParamUndecState.heaven (Exists.intro (piPre ++ piEsc ++ piTail)
                      (And.intro (validPath_append (validPath_append hpiPre.1 hEsc.1) hTail.1)
                        (And.intro (by simp [thm1OCN]) (And.intro ?_ ?_))))
                    . rw [pathWord_append, pathWord_append, hpiPre.2.1, hEsc.2.1, hTail.2.1, hpre.1, htailEq]
                      simp [List.append_assoc]
                    . simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append,
                        hpiPre.2.2.1, hpiPre.2.2.2.1, hEsc.2.2.1, hEsc.2.2.2.1, hTail.2.2.2.1]; omega
              | inr hRet =>
                cases hRet with | intro j hj => cases hj with | intro piEsc hEsc =>
                  let c' : Nat := ((c : Int) + pathEffect piEsc).toNat
                  have hc'Ge : t + 2 <= c' := by have := hEsc.2.2.2.1; omega
                  let wRem := seg.drop (j + 1) ++ rest
                  have hwRemLen : wRem.length <= len := by
                    have hwL : w.length = pre.length + 1 + seg.length + rest.length := by
                      rw [hpre.1, htailEq, List.length_append, List.length_cons, List.length_append]; omega
                    simp only [wRem, List.length_append, List.length_drop]; omega
                  have hrem := ih wRem c' hwRemLen hc'Ge
                  rw [langFrom_iff_path] at hrem
                  rw [langFrom_iff_path]
                  cases hrem with | intro qf hqf => cases hqf with | intro piRem hRem =>
                    refine Exists.intro qf (Exists.intro (piPre ++ piEsc ++ piRem)
                      (And.intro (validPath_append (validPath_append hpiPre.1 hEsc.2.1) hRem.1)
                        (And.intro hRem.2.1 (And.intro ?_ ?_))))
                    . rw [pathWord_append, pathWord_append, hpiPre.2.1, hEsc.2.2.1, hRem.2.2.1, hpre.1, htailEq]
                      simp only [wRem, List.append_assoc, List.cons_append]
                      congr 1; congr 1
                      rw [<- List.append_assoc, List.take_append_drop]
                    . rw [executableFrom_append, executableFrom_append]
                      have h1 : ExecutableFrom c piPre := by
                        simp only [ExecutableFrom, hpiPre.2.2.2.1]; omega
                      have h2 : ExecutableFrom ((c : Int) + pathEffect piPre).toNat piEsc := by
                        simp only [ExecutableFrom, hpiPre.2.2.1]
                        have := hEsc.2.2.2.2.2.1; omega
                      have h3 : ((c : Int) + pathEffect (piPre ++ piEsc)).toNat = c' := by
                        rw [pathEffect_append, hpiPre.2.2.1]; omega
                      rw [h3]
                      exact And.intro (And.intro h1 h2) hRem.2.2.2
          cases split_first_sep tail with
          | inl hnsTail => exact hsegCase tail [] (List.append_nil tail).symm hnsTail (Or.inl rfl)
          | inr hex2 =>
            cases hex2 with | intro seg hseg => cases hseg with | intro after ha =>
              exact hsegCase seg (MinskySym.sep :: after) ha.1 ha.2 (Or.inr (Exists.intro after rfl))

private theorem thm2_forward_from_q0 (M : Minsky2CM) {t : Nat} {cEnd : Minsky2Config}
    (hh : MinskyHaltsIn M t (zeroConfig 2) cEnd) :
    forall (len : Nat) (w : List MinskySym) (c : Nat),
      w.length <= len -> t + 2 <= c -> c <= 2 * (t + 2) ->
      BoundedLangFrom (thm2OCN M) ParamUndecState.q0 c (2 * (t + 2)) w := by
  intro len
  induction len with
  | zero =>
    intro w c hlen _ hcHi
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw
    rw [boundedLangFrom_iff_path]
    exact Exists.intro ParamUndecState.q0 (Exists.intro []
      (And.intro (ValidPath.nil _) (And.intro (by simp [thm2OCN]) (And.intro rfl
        (And.intro (by simp [ExecutableFrom, minPrefixEffect]) (by simp [maxPrefixEffect]; omega))))))
  | succ len ih =>
    intro w c hlen hcLo hcHi
    let n : Nat := t + 2
    cases split_first_sep w with
    | inl hns =>
      cases q0_selfloop_nonsep M w hns with | intro pi hpi =>
        rw [boundedLangFrom_iff_path]
        refine Exists.intro ParamUndecState.q0 (Exists.intro pi
          (And.intro (validPath_thm2_of_thm1 hpi.1)
            (And.intro (by simp [thm2OCN]) (And.intro hpi.2.1 (And.intro ?_ ?_)))))
        . simp only [ExecutableFrom, hpi.2.2.2.1]; omega
        . simp only [hpi.2.2.2.2]; omega
    | inr hex =>
      cases hex with | intro pre h => cases h with | intro tail hpre =>
        cases q0_selfloop_nonsep M pre hpre.2 with | intro piPre hpiPre =>
          by_cases hgt : n < c
          . let d : Nat := c - n
            let edSep7 : OCNEdge MinskySym (ParamUndecState M) :=
              { src := ParamUndecState.q0, sym := MinskySym.sep, eff := 0, dst := ParamUndecState.q7 }
            have hedSep7 : HasEdge (thm2OCN M) edSep7 := by
              apply hasEdge_thm2_of_extra; simp [edSep7, thm2ExtraTransList]
            by_cases htailLt : tail.length < d
            . cases q7_selfloop_any M tail with | intro pi7 h7 =>
                rw [boundedLangFrom_iff_path]
                refine Exists.intro ParamUndecState.q7 (Exists.intro (piPre ++ edSep7 :: pi7)
                  (And.intro (validPath_append (validPath_thm2_of_thm1 hpiPre.1)
                    (ValidPath.cons rfl rfl hedSep7 h7.1))
                    (And.intro (by simp [thm2OCN]) (And.intro ?_ (And.intro ?_ ?_)))))
                . rw [pathWord_append, hpiPre.2.1, hpre.1]
                  have hw7 : List.map OCNEdge.sym pi7 = tail := h7.2.1
                  simp [pathWord, edSep7, hw7]
                . simp only [ExecutableFrom, minPrefixEffect_append, hpiPre.2.2.1, hpiPre.2.2.2.1,
                    minPrefixEffect, edSep7, h7.2.2.2.1]; omega
                . simp only [maxPrefixEffect_append, hpiPre.2.2.1, hpiPre.2.2.2.2,
                    maxPrefixEffect, edSep7, h7.2.2.2.2]; omega
            . let pref7 := tail.take (d - 1)
              let sLast := tail[d - 1]'(by omega)
              let wRem := tail.drop d
              cases q7_selfloop_any M pref7 with | intro pi7 h7 =>
                let edBack : OCNEdge MinskySym (ParamUndecState M) :=
                  { src := ParamUndecState.q7, sym := sLast, eff := -1, dst := ParamUndecState.q0 }
                have hedBack : HasEdge (thm2OCN M) edBack := by
                  apply hasEdge_thm2_of_extra
                  simp only [thm2ExtraTransList, List.mem_append, List.mem_map, edBack]
                  right; exact Exists.intro sLast (And.intro (mem_allMinskySyms sLast) rfl)
                have hwRemLen : wRem.length <= len := by
                  have hwL : w.length = pre.length + 1 + tail.length := by
                    rw [hpre.1, List.length_append, List.length_cons]; omega
                  simp only [wRem, List.length_drop]; omega
                have hrem := ih wRem n hwRemLen (Nat.le_refl _) (by omega)
                rw [boundedLangFrom_iff_path] at hrem
                rw [boundedLangFrom_iff_path]
                cases hrem with | intro qf hqf => cases hqf with | intro piRem hRem =>
                  let piBridge := piPre ++ edSep7 :: (pi7 ++ [edBack])
                  have hprefLen : pref7.length = d - 1 := by simp [pref7]; omega
                  have hbrEff : pathEffect piBridge = -(d : Int) := by
                    simp only [piBridge, pathEffect_append, pathEffect, edSep7, edBack,
                      hpiPre.2.2.1, h7.2.2.1, hprefLen]; omega
                  refine Exists.intro qf (Exists.intro (piBridge ++ piRem)
                    (And.intro (validPath_append (validPath_append (validPath_thm2_of_thm1 hpiPre.1)
                      (ValidPath.cons rfl rfl hedSep7
                        (validPath_append h7.1 (ValidPath.cons rfl rfl hedBack (ValidPath.nil _))))) hRem.1)
                      (And.intro hRem.2.1 (And.intro ?_ ?_))))
                  . rw [pathWord_append]
                    simp only [piBridge, pathWord, List.map_cons, List.map_append, edSep7, edBack]
                    have hwPre : List.map OCNEdge.sym piPre = pre := hpiPre.2.1
                    have hw7 : List.map OCNEdge.sym pi7 = pref7 := h7.2.1
                    have hwR : List.map OCNEdge.sym piRem = wRem := hRem.2.2.1
                    rw [hwPre, hw7, hwR, hpre.1]
                    simp only [List.append_assoc, List.cons_append]
                    congr 1; congr 1
                    have htSp : tail = tail.take d ++ tail.drop d := (List.take_append_drop d tail).symm
                    have hdEq : d = (d - 1) + 1 := by omega
                    have htTake : tail.take d = pref7 ++ [sLast] := by
                      conv => lhs; rw [hdEq]
                      exact List.take_succ_eq_append_getElem (by omega)
                    rw [htTake] at htSp
                    simpa [wRem, List.append_assoc] using htSp.symm
                  . rw [boundedExecutable_append]
                    have hbrBd : BoundedExecutable c (2 * n) piBridge := by
                      refine And.intro ?_ ?_
                      . simp only [ExecutableFrom, piBridge, minPrefixEffect_append, minPrefixEffect,
                          edSep7, edBack, hpiPre.2.2.1, hpiPre.2.2.2.1,
                          h7.2.2.1, h7.2.2.2.1, hprefLen]; omega
                      . simp only [piBridge, maxPrefixEffect_append, maxPrefixEffect,
                          edSep7, edBack, hpiPre.2.2.1, hpiPre.2.2.2.2,
                          h7.2.2.1, h7.2.2.2.2, hprefLen]; omega
                    have hcNext : ((c : Int) + pathEffect piBridge).toNat = n := by rw [hbrEff]; omega
                    rw [hcNext]
                    exact And.intro hbrBd hRem.2.2.2
          . have hcEq : c = n := by omega
            subst hcEq
            have hsegCase : forall (seg rest : List MinskySym),
                tail = seg ++ rest ->
                (forall s, Membership.mem seg s -> Not (s = MinskySym.sep)) ->
                (rest = [] \/ Exists fun after => rest = MinskySym.sep :: after) ->
                BoundedLangFrom (thm2OCN M) ParamUndecState.q0 n (2 * n) w := by
              intro seg rest htailEq hnsSeg hrestForm
              by_cases hshort : seg.length < n
              . cases q1_selfloop_nonsep M seg hnsSeg with | intro piQ1 hQ1 =>
                  let edSep1 : OCNEdge MinskySym (ParamUndecState M) :=
                    { src := ParamUndecState.q0, sym := MinskySym.sep, eff := 0, dst := ParamUndecState.q1 }
                  have hed1 : HasEdge (thm2OCN M) edSep1 :=
                    hasEdge_thm2_of_thm1 (by apply hasEdge_thm1_of_mem; simp [edSep1, thm1TransList])
                  cases hrestForm with
                  | inl hnil =>
                    rw [hnil, List.append_nil] at htailEq
                    rw [boundedLangFrom_iff_path]
                    refine Exists.intro ParamUndecState.q1 (Exists.intro (piPre ++ edSep1 :: piQ1)
                      (And.intro (validPath_append (validPath_thm2_of_thm1 hpiPre.1)
                        (ValidPath.cons rfl rfl hed1 (validPath_thm2_of_thm1 hQ1.1)))
                        (And.intro (by simp [thm2OCN]) (And.intro ?_ (And.intro ?_ ?_)))))
                    . rw [pathWord_append, hpiPre.2.1, hpre.1, htailEq]
                      have hwQ1 : List.map OCNEdge.sym piQ1 = seg := hQ1.2.1
                      simp [pathWord, edSep1, hwQ1]
                    . simp only [ExecutableFrom, minPrefixEffect_append, hpiPre.2.2.1, hpiPre.2.2.2.1,
                        minPrefixEffect, edSep1, hQ1.2.2.2.1]; omega
                    . simp only [maxPrefixEffect_append, hpiPre.2.2.1, hpiPre.2.2.2.2,
                        maxPrefixEffect, edSep1, hQ1.2.2.2.2]; omega
                  | inr ha =>
                    cases ha with | intro after haEq =>
                      cases heaven_path_any M after with | intro piHeav hHeav =>
                        let edSep2 : OCNEdge MinskySym (ParamUndecState M) :=
                          { src := ParamUndecState.q1, sym := MinskySym.sep, eff := -1, dst := ParamUndecState.heaven }
                        have hed2 : HasEdge (thm2OCN M) edSep2 :=
                          hasEdge_thm2_of_thm1 (by apply hasEdge_thm1_of_mem; simp [edSep2, thm1TransList])
                        rw [boundedLangFrom_iff_path]
                        refine Exists.intro ParamUndecState.heaven
                          (Exists.intro (piPre ++ edSep1 :: (piQ1 ++ edSep2 :: piHeav))
                            (And.intro (validPath_append (validPath_thm2_of_thm1 hpiPre.1)
                              (ValidPath.cons rfl rfl hed1 (validPath_append (validPath_thm2_of_thm1 hQ1.1)
                                (ValidPath.cons rfl rfl hed2 (validPath_thm2_of_thm1 hHeav.1)))))
                              (And.intro (by simp [thm2OCN]) (And.intro ?_ (And.intro ?_ ?_)))))
                        . rw [pathWord_append, hpiPre.2.1, hpre.1, htailEq, haEq]
                          have hwQ1 : List.map OCNEdge.sym piQ1 = seg := hQ1.2.1
                          have hwH : List.map OCNEdge.sym piHeav = after := hHeav.2.1
                          simp [pathWord, edSep1, edSep2, hwQ1, hwH]
                        . simp only [ExecutableFrom, minPrefixEffect_append, hpiPre.2.2.1, hpiPre.2.2.2.1,
                            minPrefixEffect, edSep1, edSep2, hQ1.2.2.1, hQ1.2.2.2.1, hHeav.2.2.2.1]; omega
                        . simp only [maxPrefixEffect_append, hpiPre.2.2.1, hpiPre.2.2.2.2,
                            maxPrefixEffect, edSep1, edSep2, hQ1.2.2.1, hQ1.2.2.2.2, hHeav.2.2.2.2]; omega
              . cases thm1_long_segment_escape M hh seg hnsSeg (by omega) with
                | inl hHeav =>
                  cases hHeav with | intro piEsc hEsc =>
                    cases heaven_path_any M rest with | intro piTail hTail =>
                      rw [boundedLangFrom_iff_path]
                      refine Exists.intro ParamUndecState.heaven (Exists.intro (piPre ++ piEsc ++ piTail)
                        (And.intro (validPath_append (validPath_append (validPath_thm2_of_thm1 hpiPre.1)
                          (validPath_thm2_of_thm1 hEsc.1)) (validPath_thm2_of_thm1 hTail.1))
                          (And.intro (by simp [thm2OCN]) (And.intro ?_ (And.intro ?_ ?_)))))
                      . rw [pathWord_append, pathWord_append, hpiPre.2.1, hEsc.2.1, hTail.2.1, hpre.1, htailEq]
                        simp [List.append_assoc]
                      . simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append,
                          hpiPre.2.2.1, hpiPre.2.2.2.1, hEsc.2.2.1, hEsc.2.2.2.1, hTail.2.2.2.1]; omega
                      . simp only [maxPrefixEffect_append, pathEffect_append,
                          hpiPre.2.2.1, hpiPre.2.2.2.2, hEsc.2.2.1, hEsc.2.2.2.2, hTail.2.2.2.2]; omega
                | inr hRet =>
                  cases hRet with | intro j hj => cases hj with | intro piEsc hEsc =>
                    let c' : Nat := ((n : Int) + pathEffect piEsc).toNat
                    have hc'Lo : n <= c' := by have := hEsc.2.2.2.1; omega
                    have hc'Hi : c' <= 2 * n := by have := hEsc.2.2.2.2.1; omega
                    let wRem := seg.drop (j + 1) ++ rest
                    have hwRemLen : wRem.length <= len := by
                      have hwL : w.length = pre.length + 1 + seg.length + rest.length := by
                        rw [hpre.1, htailEq, List.length_append, List.length_cons, List.length_append]; omega
                      simp only [wRem, List.length_append, List.length_drop]; omega
                    have hrem := ih wRem c' hwRemLen hc'Lo hc'Hi
                    rw [boundedLangFrom_iff_path] at hrem
                    rw [boundedLangFrom_iff_path]
                    cases hrem with | intro qf hqf => cases hqf with | intro piRem hRem =>
                      refine Exists.intro qf (Exists.intro (piPre ++ piEsc ++ piRem)
                        (And.intro (validPath_append (validPath_append (validPath_thm2_of_thm1 hpiPre.1)
                          (validPath_thm2_of_thm1 hEsc.2.1)) hRem.1)
                          (And.intro hRem.2.1 (And.intro ?_ ?_))))
                      . rw [pathWord_append, pathWord_append, hpiPre.2.1, hEsc.2.2.1, hRem.2.2.1,
                            hpre.1, htailEq]
                        simp only [wRem, List.append_assoc, List.cons_append]
                        congr 1; congr 1
                        rw [<- List.append_assoc, List.take_append_drop]
                      . rw [boundedExecutable_append]
                        have h1 : BoundedExecutable n (2 * n) (piPre ++ piEsc) := by
                          refine And.intro ?_ ?_
                          . simp only [ExecutableFrom, minPrefixEffect_append, hpiPre.2.2.1, hpiPre.2.2.2.1]
                            have := hEsc.2.2.2.2.2.1; omega
                          . simp only [maxPrefixEffect_append, hpiPre.2.2.1, hpiPre.2.2.2.2]
                            have := hEsc.2.2.2.2.2.2; omega
                        have h3 : ((n : Int) + pathEffect (piPre ++ piEsc)).toNat = c' := by
                          rw [pathEffect_append, hpiPre.2.2.1]; omega
                        rw [h3]
                        exact And.intro h1 hRem.2.2.2
            cases split_first_sep tail with
            | inl hnsTail => exact hsegCase tail [] (List.append_nil tail).symm hnsTail (Or.inl rfl)
            | inr hex2 =>
              cases hex2 with | intro seg hseg => cases hseg with | intro after ha =>
                exact hsegCase seg (MinskySym.sep :: after) ha.1 ha.2 (Or.inr (Exists.intro after rfl))

/-! ## Section 4: Per-State Edge Classification and Backward Impossibility -/

private theorem thm2_edge_from_q0 {M : Minsky2CM} {e : OCNEdge MinskySym (ParamUndecState M)}
    (h : HasEdge (thm2OCN M) e) (hsrc : e.src = ParamUndecState.q0) :
    (Not (e.sym = MinskySym.sep) /\ e.eff = 0 /\ e.dst = ParamUndecState.q0) \/
    (e.sym = MinskySym.sep /\ e.eff = 0 /\
      (e.dst = ParamUndecState.q1 \/ e.dst = ParamUndecState.cmd (capPC M 0) \/
       e.dst = ParamUndecState.q3 \/ e.dst = ParamUndecState.q4 \/
       e.dst = ParamUndecState.q5 \/ e.dst = ParamUndecState.q6 \/
       e.dst = ParamUndecState.q7)) := by
  simp only [HasEdge, thm2OCN, List.mem_toFinset, List.mem_append, thm1TransList,
    thm2ExtraTransList, List.mem_map, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
    or_false, hsrc, Prod.mk.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or] at h
  rcases h with ((hns | hsep) | hcmd) | hq7
  . cases hns with | intro s hs =>
      have hsSym : e.sym = s := hs.2.2.1.symm
      rw [<- hsSym] at hs
      exact Or.inl (And.intro ((mem_nonSepSyms_iff e.sym).mp hs.1)
        (And.intro (eff1_inj hs.2.2.2.1.symm) hs.2.2.2.2.symm))
  . rcases hsep with h1 | h1 | h1 | h1 | h1 | h1
    . exact Or.inr (And.intro h1.2.1 (And.intro (eff1_inj h1.2.2.1) (Or.inl h1.2.2.2)))
    . exact Or.inr (And.intro h1.2.1 (And.intro (eff1_inj h1.2.2.1) (Or.inr (Or.inl h1.2.2.2))))
    . exact Or.inr (And.intro h1.2.1 (And.intro (eff1_inj h1.2.2.1) (Or.inr (Or.inr (Or.inl h1.2.2.2)))))
    . exact Or.inr (And.intro h1.2.1 (And.intro (eff1_inj h1.2.2.1) (Or.inr (Or.inr (Or.inr (Or.inl h1.2.2.2))))))
    . exact Or.inr (And.intro h1.2.1 (And.intro (eff1_inj h1.2.2.1)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1.2.2.2)))))))
    . exact Or.inr (And.intro h1.2.1 (And.intro (eff1_inj h1.2.2.1)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1.2.2.2))))))))
  . cases hcmd with | intro st hst => cases hst.2 with | intro s hs =>
      cases hcn : cmdNext M st s <;> (have h2 := hs.2; rw [hcn] at h2; simp at h2)
  . exact Or.inr (And.intro hq7.2.1 (And.intro (eff1_inj hq7.2.2.1)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq7.2.2.2))))))))

private theorem thm2_edge_from_q1 {M : Minsky2CM} {e : OCNEdge MinskySym (ParamUndecState M)}
    (h : HasEdge (thm2OCN M) e) (hsrc : e.src = ParamUndecState.q1) :
    (Not (e.sym = MinskySym.sep) /\ e.eff = -1 /\ e.dst = ParamUndecState.q1) \/
    (e.sym = MinskySym.sep /\ e.eff = -1 /\ e.dst = ParamUndecState.heaven) := by
  simp only [HasEdge, thm2OCN, List.mem_toFinset, List.mem_append, thm1TransList,
    thm2ExtraTransList, List.mem_map, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
    or_false, hsrc, Prod.mk.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or] at h
  rcases h with (hns | hsep) | hcmd
  . cases hns with | intro s hs =>
      have hsSym : e.sym = s := hs.2.2.1.symm
      rw [<- hsSym] at hs
      exact Or.inl (And.intro ((mem_nonSepSyms_iff e.sym).mp hs.1)
        (And.intro (eff1_inj hs.2.2.2.1.symm) hs.2.2.2.2.symm))
  . exact Or.inr (And.intro hsep.2.1 (And.intro (eff1_inj hsep.2.2.1) hsep.2.2.2))
  . cases hcmd with | intro st hst => cases hst.2 with | intro s hs =>
      cases hcn : cmdNext M st s <;> (have h2 := hs.2; rw [hcn] at h2; simp at h2)

private theorem thm2_edge_from_cmd {M : Minsky2CM} {st : Fin (M.prog.length + 2)}
    {e : OCNEdge MinskySym (ParamUndecState M)}
    (h : HasEdge (thm2OCN M) e) (hsrc : e.src = ParamUndecState.cmd st) :
    Not (e.sym = MinskySym.sep) /\ e.eff = 0 /\
      ((Exists fun st' => cmdNext M st e.sym = some st' /\ e.dst = ParamUndecState.cmd st') \/
       (cmdNext M st e.sym = none /\ e.dst = ParamUndecState.heaven)) := by
  simp only [HasEdge, thm2OCN, List.mem_toFinset, List.mem_append, thm1TransList,
    thm2ExtraTransList, List.mem_map, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
    or_false, hsrc, Prod.mk.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or] at h
  cases h with | intro st0 hst0 => cases hst0.2 with | intro s hs =>
    cases hcn : cmdNext M st0 s with
    | some st' =>
      have h2 := hs.2; rw [hcn] at h2; simp only [Prod.mk.injEq, ParamUndecState.cmd.injEq] at h2
      have hstEq : st0 = st := h2.1
      have hsEq : s = e.sym := h2.2.1
      subst hstEq; subst hsEq
      exact And.intro ((mem_nonSepSyms_iff e.sym).mp hs.1)
        (And.intro (eff1_inj h2.2.2.1.symm) (Or.inl (Exists.intro st' (And.intro hcn h2.2.2.2.symm))))
    | none =>
      have h2 := hs.2; rw [hcn] at h2; simp only [Prod.mk.injEq, ParamUndecState.cmd.injEq] at h2
      have hstEq : st0 = st := h2.1
      have hsEq : s = e.sym := h2.2.1
      subst hstEq; subst hsEq
      exact And.intro ((mem_nonSepSyms_iff e.sym).mp hs.1)
        (And.intro (eff1_inj h2.2.2.1.symm) (Or.inr (And.intro hcn h2.2.2.2.symm)))

private theorem thm2_edge_from_q0p {M : Minsky2CM} {e : OCNEdge MinskySym (ParamUndecState M)}
    (h : HasEdge (thm2OCN M) e) (hsrc : e.src = ParamUndecState.q0p) :
    (e.eff = 1 /\ e.dst = ParamUndecState.q0p) \/ (e.eff = 0 /\ e.dst = ParamUndecState.q0) := by
  simp only [HasEdge, thm2OCN, List.mem_toFinset, List.mem_append, thm1TransList,
    thm2ExtraTransList, List.mem_map, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
    or_false, hsrc, Prod.mk.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or] at h
  rcases h with hcmd | (h1 | h2)
  . cases hcmd with | intro st hst => cases hst.2 with | intro s hs =>
      cases hcn : cmdNext M st s <;> (have h2 := hs.2; rw [hcn] at h2; simp at h2)
  . cases h1 with | intro s hs =>
      exact Or.inl (And.intro (eff1_inj hs.2.2.2.1.symm) hs.2.2.2.2.symm)
  . cases h2 with | intro s hs =>
      exact Or.inr (And.intro (eff1_inj hs.2.2.2.1.symm) hs.2.2.2.2.symm)

private theorem thm2_edge_from_q7 {M : Minsky2CM} {e : OCNEdge MinskySym (ParamUndecState M)}
    (h : HasEdge (thm2OCN M) e) (hsrc : e.src = ParamUndecState.q7) :
    (e.eff = -1 /\ e.dst = ParamUndecState.q7) \/ (e.eff = -1 /\ e.dst = ParamUndecState.q0) := by
  simp only [HasEdge, thm2OCN, List.mem_toFinset, List.mem_append, thm1TransList,
    thm2ExtraTransList, List.mem_map, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
    or_false, hsrc, Prod.mk.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or] at h
  rcases h with hcmd | (h1 | h2)
  . cases hcmd with | intro st hst => cases hst.2 with | intro s hs =>
      cases hcn : cmdNext M st s <;> (have h2 := hs.2; rw [hcn] at h2; simp at h2)
  . cases h1 with | intro s hs =>
      exact Or.inl (And.intro (eff1_inj hs.2.2.2.1.symm) hs.2.2.2.2.symm)
  . cases h2 with | intro s hs =>
      exact Or.inr (And.intro (eff1_inj hs.2.2.2.1.symm) hs.2.2.2.2.symm)

private theorem thm2_edge_from_mode {M : Minsky2CM} (m : Fin 4)
    {e : OCNEdge MinskySym (ParamUndecState M)}
    (h : HasEdge (thm2OCN M) e) (hsrc : e.src = stateOfMode M m) :
    Not (e.sym = MinskySym.sep) /\ Not (e.sym = MinskySym.halt) /\
      ((e.dst = stateOfMode M m /\ e.eff = selfEffOfMode m e.sym) \/
       (e.dst = ParamUndecState.q0 /\
         ((m.val = 0 /\ e.sym = MinskySym.decZero0 /\ e.eff = -1) \/
          (m.val = 1 /\ e.sym = MinskySym.decSucc0 /\ e.eff = 0) \/
          (m.val = 2 /\ e.sym = MinskySym.decZero1 /\ e.eff = -1) \/
          (m.val = 3 /\ e.sym = MinskySym.decSucc1 /\ e.eff = 0)))) := by
  have hm : m.val = 0 \/ m.val = 1 \/ m.val = 2 \/ m.val = 3 := by omega
  rcases hm with h0 | h1 | h2 | h3
  . simp only [stateOfMode, h0] at hsrc
    simp only [HasEdge, thm2OCN, List.mem_toFinset, List.mem_append, thm1TransList,
      thm2ExtraTransList, List.mem_map, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false, hsrc, Prod.mk.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or] at h
    rcases h with hcmd | hq
    . cases hcmd with | intro st hst => cases hst.2 with | intro s hs =>
        cases hcn : cmdNext M st s <;> (have hEq := hs.2; rw [hcn] at hEq; simp at hEq)
    . rcases hq with hq | hq | hq | hq | hq | hq | hq
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h0, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h0]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h0, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h0]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h0, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h0]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inr (And.intro hq.2.2.2 (Or.inl (And.intro h0 (And.intro hq.2.1 (eff1_inj hq.2.2.1)))))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h0, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h0]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h0, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h0]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h0, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h0]))))
  . simp only [stateOfMode, h1] at hsrc
    simp only [HasEdge, thm2OCN, List.mem_toFinset, List.mem_append, thm1TransList,
      thm2ExtraTransList, List.mem_map, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false, hsrc, Prod.mk.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or] at h
    rcases h with hcmd | hq
    . cases hcmd with | intro st hst => cases hst.2 with | intro s hs =>
        cases hcn : cmdNext M st s <;> (have hEq := hs.2; rw [hcn] at hEq; simp at hEq)
    . rcases hq with hq | hq | hq | hq | hq | hq | hq
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h1, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h1]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h1, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h1]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inr (And.intro hq.2.2.2 (Or.inr (Or.inl (And.intro h1 (And.intro hq.2.1 (eff1_inj hq.2.2.1))))))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h1, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h1]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h1, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h1]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h1, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h1]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h1, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h1]))))
  . simp only [stateOfMode, h2] at hsrc
    simp only [HasEdge, thm2OCN, List.mem_toFinset, List.mem_append, thm1TransList,
      thm2ExtraTransList, List.mem_map, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false, hsrc, Prod.mk.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or] at h
    rcases h with hcmd | hq
    . cases hcmd with | intro st hst => cases hst.2 with | intro s hs =>
        cases hcn : cmdNext M st s <;> (have hEq := hs.2; rw [hcn] at hEq; simp at hEq)
    . rcases hq with hq | hq | hq | hq | hq | hq | hq
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h2, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h2]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h2, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h2]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h2, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h2]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inr (And.intro hq.2.2.2
              (Or.inr (Or.inr (Or.inl (And.intro h2 (And.intro hq.2.1 (eff1_inj hq.2.2.1)))))))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h2, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h2]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h2, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h2]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h2, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h2]))))
  . simp only [stateOfMode, h3] at hsrc
    simp only [HasEdge, thm2OCN, List.mem_toFinset, List.mem_append, thm1TransList,
      thm2ExtraTransList, List.mem_map, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false, hsrc, Prod.mk.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or] at h
    rcases h with hcmd | hq
    . cases hcmd with | intro st hst => cases hst.2 with | intro s hs =>
        cases hcn : cmdNext M st s <;> (have hEq := hs.2; rw [hcn] at hEq; simp at hEq)
    . rcases hq with hq | hq | hq | hq | hq | hq | hq
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h3, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h3]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h3, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h3]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inr (And.intro hq.2.2.2
              (Or.inr (Or.inr (Or.inr (And.intro h3 (And.intro hq.2.1 (eff1_inj hq.2.2.1)))))))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h3, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h3]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h3, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h3]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h3, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h3]))))
      . refine And.intro (by rw [hq.2.1]; intro hc; cases hc)
          (And.intro (by rw [hq.2.1]; intro hc; cases hc)
            (Or.inl (And.intro (by simp [stateOfMode, h3, hq.2.2.2])
              (by rw [hq.2.1, eff1_inj hq.2.2.1]; simp [selfEffOfMode, h3]))))

private theorem thm2_q0_nonsep_stay {M : Minsky2CM} :
    forall {w : List MinskySym} {q : ParamUndecState M}
      {pi : List (OCNEdge MinskySym (ParamUndecState M))},
      ValidPath (thm2OCN M) ParamUndecState.q0 pi q ->
      pathWord pi = w ->
      (forall s, Membership.mem w s -> Not (s = MinskySym.sep)) ->
      q = ParamUndecState.q0 /\ pathEffect pi = 0 := by
  intro w q pi
  induction pi generalizing q w with
  | nil => intro hv _ _; cases hv; exact And.intro rfl rfl
  | cons e rest ih =>
    intro hv hw hns
    cases hv with | cons hs hd he hrest =>
      subst hd
      have hsNe : Not (e.sym = MinskySym.sep) := hns e.sym (by rw [<- hw]; exact List.mem_cons_self)
      cases thm2_edge_from_q0 he hs with
      | inl hstay =>
        rw [hstay.2.2] at hrest
        have hnsRest : forall s, Membership.mem (pathWord rest) s -> Not (s = MinskySym.sep) :=
          fun s hm => hns s (by rw [<- hw]; exact List.mem_cons_of_mem e.sym hm)
        have hih := ih hrest rfl hnsRest
        exact And.intro hih.1 (by simp only [pathEffect, hstay.2.1, hih.2]; rfl)
      | inr hsep => exact absurd hsep.1 hsNe

private theorem thm2_q1_nonsep_drop {M : Minsky2CM} :
    forall {w : List MinskySym} {q : ParamUndecState M}
      {pi : List (OCNEdge MinskySym (ParamUndecState M))},
      ValidPath (thm2OCN M) ParamUndecState.q1 pi q ->
      pathWord pi = w ->
      (forall s, Membership.mem w s -> Not (s = MinskySym.sep)) ->
      q = ParamUndecState.q1 /\ pathEffect pi = -(w.length : Int) := by
  intro w q pi
  induction pi generalizing q w with
  | nil => intro hv hw _; cases hv; rw [<- hw]; exact And.intro rfl rfl
  | cons e rest ih =>
    intro hv hw hns
    cases hv with | cons hs hd he hrest =>
      subst hd
      have hsNe : Not (e.sym = MinskySym.sep) := hns e.sym (by rw [<- hw]; exact List.mem_cons_self)
      cases thm2_edge_from_q1 he hs with
      | inl hstay =>
        rw [hstay.2.2] at hrest
        have hnsRest : forall s, Membership.mem (pathWord rest) s -> Not (s = MinskySym.sep) :=
          fun s hm => hns s (by rw [<- hw]; exact List.mem_cons_of_mem e.sym hm)
        have hih := ih hrest rfl hnsRest
        have hlen : w.length = rest.length + 1 := by rw [<- hw]; simp [pathWord]
        refine And.intro hih.1 ?_
        simp only [pathEffect, hstay.2.1, hih.2, pathWord_length, hlen]; omega
      | inr hsep => exact absurd hsep.1 hsNe

private theorem thm2_q7_nonsep_drop {M : Minsky2CM} :
    forall {w : List MinskySym} {q : ParamUndecState M}
      {pi : List (OCNEdge MinskySym (ParamUndecState M))},
      ValidPath (thm2OCN M) ParamUndecState.q7 pi q ->
      pathWord pi = w ->
      (forall s, Membership.mem w s -> Not (s = MinskySym.sep)) ->
      (q = ParamUndecState.q7 /\ pathEffect pi = -(w.length : Int)) \/
      (q = ParamUndecState.q0 /\ pathEffect pi <= -1) := by
  intro w q pi
  induction pi generalizing q w with
  | nil => intro hv hw _; cases hv; rw [<- hw]; left; exact And.intro rfl rfl
  | cons e rest ih =>
    intro hv hw hns
    cases hv with | cons hs hd he hrest =>
      subst hd
      have hnsRest : forall s, Membership.mem (pathWord rest) s -> Not (s = MinskySym.sep) :=
        fun s hm => hns s (by rw [<- hw]; exact List.mem_cons_of_mem e.sym hm)
      cases thm2_edge_from_q7 he hs with
      | inl hstay =>
        rw [hstay.2] at hrest
        cases ih hrest rfl hnsRest with
        | inl h1 =>
          left
          have hlen : w.length = rest.length + 1 := by rw [<- hw]; simp [pathWord]
          refine And.intro h1.1 ?_
          simp only [pathEffect, hstay.1, h1.2, pathWord_length, hlen]; omega
        | inr h2 =>
          right
          refine And.intro h2.1 ?_
          simp only [pathEffect, hstay.1]; have := h2.2; omega
      | inr hret =>
        rw [hret.2] at hrest
        have hq0 := thm2_q0_nonsep_stay hrest rfl hnsRest
        right
        refine And.intro hq0.1 ?_
        simp only [pathEffect, hret.1, hq0.2]; omega

private theorem thm2_cmd_faithful_stay {M : Minsky2CM}
    (hnh : Not (MinskyHaltsFrom M (zeroConfig 2))) :
    forall (len idx : Nat) {q : ParamUndecState M}
      {pi : List (OCNEdge MinskySym (ParamUndecState M))},
      ValidPath (thm2OCN M) (ParamUndecState.cmd (capPC M (minskyConfigAt M idx).pc)) pi q ->
      pathWord pi = (List.range len).map (fun j => minskyLegalSym M (minskyConfigAt M (idx + j))) ->
      q = ParamUndecState.cmd (capPC M (minskyConfigAt M (idx + len)).pc) := by
  intro len
  induction len with
  | zero =>
    intro idx q pi hv hw
    have hnil : pi = [] := by cases pi with | nil => rfl | cons _ _ => simp [pathWord] at hw
    subst hnil; cases hv; simp
  | succ len ih =>
    intro idx q pi hv hw
    cases pi with
    | nil => simp [pathWord] at hw
    | cons e rest =>
      cases hv with | cons hs hd he hrest =>
        subst hd
        have hstep := (minskyConfigAt_step_of_not_halts M hnh idx).1
        have hcn := cmdNext_of_legalSym M hstep
        have h0 : (List.range (len + 1)).map (fun j => minskyLegalSym M (minskyConfigAt M (idx + j))) =
            minskyLegalSym M (minskyConfigAt M idx) ::
            (List.range len).map (fun j => minskyLegalSym M (minskyConfigAt M (idx + 1 + j))) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Nat.add_zero]; congr 1
          apply List.map_congr_left; intro j _
          dsimp only [Function.comp]
          rw [show idx + (j + 1) = idx + 1 + j by omega]
        rw [h0] at hw; simp only [pathWord, List.map_cons] at hw
        injection hw with heSym hwRest
        have hcmd := thm2_edge_from_cmd he hs
        rw [heSym, hcn] at hcmd
        rcases hcmd.2.2 with hsome | hnone
        . cases hsome with | intro st' hst' =>
            injection hst'.1 with hst'Eq
            rw [hst'.2, <- hst'Eq] at hrest
            have hres := ih (idx + 1) hrest hwRest
            have hadd : idx + 1 + len = idx + (len + 1) := by omega
            rwa [hadd] at hres
        . cases hnone.1

private theorem thm2_mode_faithful_return {M : Minsky2CM}
    (hnh : Not (MinskyHaltsFrom M (zeroConfig 2))) (m : Fin 4) :
    forall (len idx : Nat) {q : ParamUndecState M}
      {pi : List (OCNEdge MinskySym (ParamUndecState M))},
      ValidPath (thm2OCN M) (stateOfMode M m) pi q ->
      pathWord pi = (List.range len).map (fun j => minskyLegalSym M (minskyConfigAt M (idx + j))) ->
      (q = stateOfMode M m /\
        pathEffect pi = potOfMode m (minskyConfigAt M (idx + len)) - potOfMode m (minskyConfigAt M idx)) \/
      (q = ParamUndecState.q0 /\ pathEffect pi <= -potOfMode m (minskyConfigAt M idx) - 1) := by
  intro len
  induction len with
  | zero =>
    intro idx q pi hv hw
    have hnil : pi = [] := by cases pi with | nil => rfl | cons _ _ => simp [pathWord] at hw
    subst hnil; cases hv
    left; exact And.intro rfl (by simp [pathEffect])
  | succ len ih =>
    intro idx q pi hv hw
    cases pi with
    | nil => simp [pathWord] at hw
    | cons e rest =>
      cases hv with | cons hs hd he hrest =>
        subst hd
        have hstep := (minskyConfigAt_step_of_not_halts M hnh idx).1
        have h0 : (List.range (len + 1)).map (fun j => minskyLegalSym M (minskyConfigAt M (idx + j))) =
            minskyLegalSym M (minskyConfigAt M idx) ::
            (List.range len).map (fun j => minskyLegalSym M (minskyConfigAt M (idx + 1 + j))) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Nat.add_zero]; congr 1
          apply List.map_congr_left; intro j _
          dsimp only [Function.comp]
          rw [show idx + (j + 1) = idx + 1 + j by omega]
        rw [h0] at hw; simp only [pathWord, List.map_cons] at hw
        injection hw with heSym hwRest
        have hnsRest : forall s, Membership.mem (pathWord rest) s -> Not (s = MinskySym.sep) := by
          intro s hm; rw [pathWord, hwRest, List.mem_map] at hm
          cases hm with | intro j hj => rw [<- hj.2]; exact minskyLegalSym_ne_sep M _
        have hme := thm2_edge_from_mode m he hs
        rcases hme.2.2 with hstay | hret
        . have heff : e.eff = potOfMode m (minskyConfigAt M (idx + 1)) - potOfMode m (minskyConfigAt M idx) := by
            rw [hstay.2, heSym]
            exact selfEffOfMode_eq_potDiff m hstep
          rw [hstay.1] at hrest
          cases ih (idx + 1) hrest hwRest with
          | inl h1 =>
            left
            have hadd : idx + 1 + len = idx + (len + 1) := by omega
            refine And.intro h1.1 ?_
            simp only [pathEffect, heff, h1.2, hadd]; omega
          | inr h2 =>
            right
            refine And.intro h2.1 ?_
            simp only [pathEffect, heff]; have := h2.2; omega
        . have hbound : e.eff <= -potOfMode m (minskyConfigAt M idx) - 1 := by
            have hst' := hstep
            simp only [minskyStep] at hst'
            have hleg := heSym
            simp only [minskyLegalSym] at hleg
            cases hp : M.prog[(minskyConfigAt M idx).pc]? with
            | none => rw [hp] at hst'; cases hst'
            | some ins =>
              rw [hp] at hleg
              rcases hret.2 with hcase | hcase | hcase | hcase
              . have hm := hcase.1; have hsE := hcase.2.1; have heE := hcase.2.2
                rw [hsE] at hleg
                cases ins with
                | halt => cases hleg
                | inc r _ =>
                  dsimp only at hleg
                  by_cases h0 : r.val = 0
                  . rw [ite_eq_left h0] at hleg; cases hleg
                  . rw [ite_eq_right h0] at hleg; cases hleg
                | decJump r _ _ =>
                  dsimp only at hleg
                  by_cases h0 : r.val = 0
                  . rw [ite_eq_left h0] at hleg
                    by_cases hz : (minskyConfigAt M idx).regs 0 = 0
                    . simp [potOfMode, isPosMode, regOfMode, hm, hz, heE]
                    . simp [hz] at hleg
                  . rw [ite_eq_right h0] at hleg
                    by_cases hz : (minskyConfigAt M idx).regs 1 = 0
                    . simp [hz] at hleg
                    . simp [hz] at hleg
              . have hm := hcase.1; have hsE := hcase.2.1; have heE := hcase.2.2
                rw [hsE] at hleg
                cases ins with
                | halt => cases hleg
                | inc r _ =>
                  dsimp only at hleg
                  by_cases h0 : r.val = 0
                  . rw [ite_eq_left h0] at hleg; cases hleg
                  . rw [ite_eq_right h0] at hleg; cases hleg
                | decJump r _ _ =>
                  dsimp only at hleg
                  by_cases h0 : r.val = 0
                  . rw [ite_eq_left h0] at hleg
                    by_cases hz : (minskyConfigAt M idx).regs 0 = 0
                    . simp [hz] at hleg
                    . simp [potOfMode, isPosMode, regOfMode, hm, heE]; omega
                  . rw [ite_eq_right h0] at hleg
                    by_cases hz : (minskyConfigAt M idx).regs 1 = 0
                    . simp [hz] at hleg
                    . simp [hz] at hleg
              . have hm := hcase.1; have hsE := hcase.2.1; have heE := hcase.2.2
                rw [hsE] at hleg
                cases ins with
                | halt => cases hleg
                | inc r _ =>
                  dsimp only at hleg
                  by_cases h0 : r.val = 0
                  . rw [ite_eq_left h0] at hleg; cases hleg
                  . rw [ite_eq_right h0] at hleg; cases hleg
                | decJump r _ _ =>
                  dsimp only at hleg
                  by_cases h0 : r.val = 0
                  . rw [ite_eq_left h0] at hleg
                    by_cases hz : (minskyConfigAt M idx).regs 0 = 0
                    . simp [hz] at hleg
                    . simp [hz] at hleg
                  . rw [ite_eq_right h0] at hleg
                    by_cases hz : (minskyConfigAt M idx).regs 1 = 0
                    . simp [potOfMode, isPosMode, regOfMode, hm, hz, heE]
                    . simp [hz] at hleg
              . have hm := hcase.1; have hsE := hcase.2.1; have heE := hcase.2.2
                rw [hsE] at hleg
                cases ins with
                | halt => cases hleg
                | inc r _ =>
                  dsimp only at hleg
                  by_cases h0 : r.val = 0
                  . rw [ite_eq_left h0] at hleg; cases hleg
                  . rw [ite_eq_right h0] at hleg; cases hleg
                | decJump r _ _ =>
                  dsimp only at hleg
                  by_cases h0 : r.val = 0
                  . rw [ite_eq_left h0] at hleg
                    by_cases hz : (minskyConfigAt M idx).regs 0 = 0
                    . simp [hz] at hleg
                    . simp [hz] at hleg
                  . rw [ite_eq_right h0] at hleg
                    by_cases hz : (minskyConfigAt M idx).regs 1 = 0
                    . simp [hz] at hleg
                    . simp [potOfMode, isPosMode, regOfMode, hm, heE]; omega
          rw [hret.1] at hrest
          have hq0 := thm2_q0_nonsep_stay hrest rfl hnsRest
          right
          refine And.intro hq0.1 ?_
          simp only [pathEffect, hq0.2]; omega

private theorem thm2_no_accept_repBlocks {M : Minsky2CM}
    (hnh : Not (MinskyHaltsFrom M (zeroConfig 2))) (k : Nat) :
    forall (m c : Nat), c <= m -> c <= k ->
      Not (LangFrom (thm2OCN M) ParamUndecState.q0 c (repBlocks (minskyTracePrefix M (k + 1)) (m + 1))) := by
  intro m
  induction m with
  | zero =>
    intro c hcm hck hacc
    have hc0 : c = 0 := by omega
    subst hc0
    rw [langFrom_iff_path] at hacc
    cases hacc with | intro qf hqf => cases hqf with | intro pi hpi =>
      cases pi with
      | nil => simp [repBlocks, pathWord] at hpi
      | cons eSep piU =>
        cases hpi.1 with | cons hs hd heSep hU =>
          subst hd
          have hwFull := hpi.2.2.1
          simp only [repBlocks, List.append_nil, pathWord, List.map_cons] at hwFull
          injection hwFull with hsymSep hwU
          have hdstCases : eSep.eff = 0 /\
              (eSep.dst = ParamUndecState.q1 \/ eSep.dst = ParamUndecState.cmd (capPC M 0) \/
               eSep.dst = ParamUndecState.q3 \/ eSep.dst = ParamUndecState.q4 \/
               eSep.dst = ParamUndecState.q5 \/ eSep.dst = ParamUndecState.q6 \/
               eSep.dst = ParamUndecState.q7) := by
            cases thm2_edge_from_q0 heSep hs with
            | inl hns => exact absurd hsymSep hns.1
            | inr hsep => exact hsep.2
          have hexU : 0 <= minPrefixEffect piU := by
            have hex := hpi.2.2.2
            simp only [ExecutableFrom, minPrefixEffect, hdstCases.1] at hex; omega
          have hleEff : minPrefixEffect piU <= pathEffect piU := minPrefixEffect_le_pathEffect piU
          have hnsU : forall s, Membership.mem (minskyTracePrefix M (k + 1)) s -> Not (s = MinskySym.sep) := by
            intro s hm; simp only [minskyTracePrefix, List.mem_map] at hm
            cases hm with | intro t ht => rw [<- ht.2]; exact minskyLegalSym_ne_sep M _
          have hmap0 : minskyTracePrefix M (k + 1) =
              (List.range (k + 1)).map (fun j => minskyLegalSym M (minskyConfigAt M (0 + j))) := by
            simp [minskyTracePrefix]
          have hfin := hpi.2.1
          simp only [thm2OCN, Finset.mem_insert, Finset.mem_singleton] at hfin
          have hmodeKill : forall (md : Fin 4), eSep.dst = stateOfMode M md -> False := by
            intro md hmd
            rw [hmd] at hU
            cases thm2_mode_faithful_return hnh md (k + 1) 0 hU (hwU.trans hmap0) with
            | inl hstay =>
              have hm4 : md.val = 0 \/ md.val = 1 \/ md.val = 2 \/ md.val = 3 := by omega
              rcases hm4 with h | h | h | h
              all_goals (simp only [stateOfMode, h] at hstay; rcases hfin with hf | hf | hf | hf | hf <;>
                (rw [hstay.1] at hf; cases hf))
            | inr hret =>
              have hpot0 : potOfMode md (minskyConfigAt M 0) = 0 := by
                cases hp : isPosMode md <;> simp [potOfMode, hp, minskyConfigAt, zeroConfig]
              rw [hpot0] at hret; omega
          rcases hdstCases.2 with hd | hd | hd | hd | hd | hd | hd
          . rw [hd] at hU; have h1 := thm2_q1_nonsep_drop hU hwU hnsU; rw [minskyTracePrefix_length] at h1; omega
          . rw [hd] at hU; have h1 := thm2_cmd_faithful_stay hnh (k + 1) 0 hU (hwU.trans hmap0)
            rcases hfin with hf | hf | hf | hf | hf <;> (rw [h1] at hf; cases hf)
          . exact hmodeKill (Fin.mk 0 (by decide)) (by simpa [stateOfMode] using hd)
          . exact hmodeKill (Fin.mk 1 (by decide)) (by simpa [stateOfMode] using hd)
          . exact hmodeKill (Fin.mk 2 (by decide)) (by simpa [stateOfMode] using hd)
          . exact hmodeKill (Fin.mk 3 (by decide)) (by simpa [stateOfMode] using hd)
          . rw [hd] at hU
            cases thm2_q7_nonsep_drop hU hwU hnsU with
            | inl hstay => rw [minskyTracePrefix_length] at hstay; omega
            | inr hret => omega
  | succ m ih =>
    intro c hcm hck hacc
    rw [langFrom_iff_path] at hacc
    cases hacc with | intro qf hqf => cases hqf with | intro pi hpi =>
      cases pi with
      | nil => simp [repBlocks, pathWord] at hpi
      | cons eSep piRest =>
        cases hpi.1 with | cons hs hd heSep hRest =>
          subst hd
          have hwFull := hpi.2.2.1
          simp only [repBlocks, List.cons_append, pathWord, List.map_cons] at hwFull
          injection hwFull with hsymSep hwRest
          let piU := piRest.take (k + 1)
          let piTail := piRest.drop (k + 1)
          have hpiSplit : piRest = piU ++ piTail := (List.take_append_drop (k + 1) piRest).symm
          have hlenU : (minskyTracePrefix M (k + 1)).length = k + 1 := minskyTracePrefix_length M (k + 1)
          have hwU : pathWord piU = minskyTracePrefix M (k + 1) := by
            have h1 : pathWord piU = (List.map OCNEdge.sym piRest).take (k + 1) := by simp [piU, pathWord]
            rw [h1, hwRest, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have hwTail : pathWord piTail = repBlocks (minskyTracePrefix M (k + 1)) (m + 1) := by
            have h1 : pathWord piTail = (List.map OCNEdge.sym piRest).drop (k + 1) := by simp [piTail, pathWord]
            rw [h1, hwRest, List.drop_append_of_le_length (by omega)]
            simp [hlenU, repBlocks]
          have hdstCases : eSep.eff = 0 /\
              (eSep.dst = ParamUndecState.q1 \/ eSep.dst = ParamUndecState.cmd (capPC M 0) \/
               eSep.dst = ParamUndecState.q3 \/ eSep.dst = ParamUndecState.q4 \/
               eSep.dst = ParamUndecState.q5 \/ eSep.dst = ParamUndecState.q6 \/
               eSep.dst = ParamUndecState.q7) := by
            cases thm2_edge_from_q0 heSep hs with
            | inl hns => exact absurd hsymSep hns.1
            | inr hsep => exact hsep.2
          rw [hpiSplit] at hRest
          cases validPath_append_iff.mp hRest with | intro qMid hMid =>
            have hU := hMid.1
            have hTail := hMid.2
            have hexRest : ExecutableFrom c (piU ++ piTail) := by
              have hex := hpi.2.2.2
              simp only [ExecutableFrom, minPrefixEffect, hdstCases.1] at hex
              rw [<- hpiSplit]; simp only [ExecutableFrom]; omega
            rw [executableFrom_append] at hexRest
            have hexU := hexRest.1
            have hexTail := hexRest.2
            have hleEff : minPrefixEffect piU <= pathEffect piU := minPrefixEffect_le_pathEffect piU
            have hnsU : forall s, Membership.mem (minskyTracePrefix M (k + 1)) s -> Not (s = MinskySym.sep) := by
              intro s hm; simp only [minskyTracePrefix, List.mem_map] at hm
              cases hm with | intro t ht => rw [<- ht.2]; exact minskyLegalSym_ne_sep M _
            have hmap0 : minskyTracePrefix M (k + 1) =
                (List.range (k + 1)).map (fun j => minskyLegalSym M (minskyConfigAt M (0 + j))) := by
              simp [minskyTracePrefix]
            have hq0Contrad : qMid = ParamUndecState.q0 -> pathEffect piU <= -1 -> False := by
              intro hq0 heffU
              simp only [ExecutableFrom] at hexU
              let c' : Nat := ((c : Int) + pathEffect piU).toNat
              have hc'Lt : c' < c := by omega
              rw [hq0] at hTail
              apply ih c' (by omega) (by omega)
              rw [langFrom_iff_path]
              exact Exists.intro qf (Exists.intro piTail
                (And.intro hTail (And.intro hpi.2.1 (And.intro hwTail hexTail))))
            have hnoSepCmd : forall pc, qMid = ParamUndecState.cmd pc -> False := by
              intro pc hpc
              rw [hpc] at hTail
              cases hpiT : piTail with
              | nil => rw [hpiT] at hwTail; simp [repBlocks, pathWord] at hwTail
              | cons e0 _ =>
                rw [hpiT] at hTail hwTail
                cases hTail with | cons hs0 _ he0 _ =>
                  have hsym0 : e0.sym = MinskySym.sep := by
                    simp only [repBlocks, List.cons_append, pathWord, List.map_cons] at hwTail
                    injection hwTail with h1 _
                  exact (thm2_edge_from_cmd he0 hs0).1 hsym0
            have hmodeKill : forall (md : Fin 4), eSep.dst = stateOfMode M md -> False := by
              intro md hmd
              rw [hmd] at hU
              cases thm2_mode_faithful_return hnh md (k + 1) 0 hU (hwU.trans hmap0) with
              | inl hstay =>
                rw [hstay.1] at hTail
                cases hpiT : piTail with
                | nil => rw [hpiT] at hwTail; simp [repBlocks, pathWord] at hwTail
                | cons e0 _ =>
                  rw [hpiT] at hTail hwTail
                  cases hTail with | cons hs0 _ he0 _ =>
                    have hsym0 : e0.sym = MinskySym.sep := by
                      simp only [repBlocks, List.cons_append, pathWord, List.map_cons] at hwTail
                      injection hwTail with h1 _
                    exact (thm2_edge_from_mode md he0 hs0).1 hsym0
              | inr hret =>
                have hpot0 : potOfMode md (minskyConfigAt M 0) = 0 := by
                  cases hp : isPosMode md <;> simp [potOfMode, hp, minskyConfigAt, zeroConfig]
                rw [hpot0] at hret
                exact hq0Contrad hret.1 (by omega)
            simp only [ExecutableFrom] at hexU
            rcases hdstCases.2 with hd | hd | hd | hd | hd | hd | hd
            . rw [hd] at hU; have h1 := thm2_q1_nonsep_drop hU hwU hnsU; rw [hlenU] at h1; omega
            . rw [hd] at hU; exact hnoSepCmd _ (thm2_cmd_faithful_stay hnh (k + 1) 0 hU (hwU.trans hmap0))
            . exact hmodeKill (Fin.mk 0 (by decide)) (by simpa [stateOfMode] using hd)
            . exact hmodeKill (Fin.mk 1 (by decide)) (by simpa [stateOfMode] using hd)
            . exact hmodeKill (Fin.mk 2 (by decide)) (by simpa [stateOfMode] using hd)
            . exact hmodeKill (Fin.mk 3 (by decide)) (by simpa [stateOfMode] using hd)
            . rw [hd] at hU
              cases thm2_q7_nonsep_drop hU hwU hnsU with
              | inl hstay => rw [hlenU] at hstay; omega
              | inr hret => exact hq0Contrad hret.1 hret.2

private theorem thm2_q0p_bounded_split {M : Minsky2CM} (b : Nat) :
    forall (w : List MinskySym) {q : ParamUndecState M}
      {pi : List (OCNEdge MinskySym (ParamUndecState M))},
      ValidPath (thm2OCN M) ParamUndecState.q0p pi q ->
      pathWord pi = w ->
      BoundedExecutable 0 b pi ->
      b < w.length ->
      Exists fun k => Exists fun pi1 => Exists fun pi2 =>
        k <= b /\ pi = pi1 ++ pi2 /\ pi1.length = k + 1 /\
        ValidPath (thm2OCN M) ParamUndecState.q0p pi1 ParamUndecState.q0 /\
        ValidPath (thm2OCN M) ParamUndecState.q0 pi2 q /\
        pathEffect pi1 = (k : Int) /\ ExecutableFrom k pi2 := by
  intro w q pi hv hw hbd hlt
  have haux : forall (pref : List (OCNEdge MinskySym (ParamUndecState M))) (c : Nat)
      {q' : ParamUndecState M},
      ValidPath (thm2OCN M) ParamUndecState.q0p pref q' ->
      BoundedExecutable c b pref ->
      b < c + pref.length ->
      Exists fun k => Exists fun p1 => Exists fun p2 =>
        c + k <= b /\ pref = p1 ++ p2 /\ p1.length = k + 1 /\
        ValidPath (thm2OCN M) ParamUndecState.q0p p1 ParamUndecState.q0 /\
        ValidPath (thm2OCN M) ParamUndecState.q0 p2 q' /\
        pathEffect p1 = (k : Int) /\ ExecutableFrom (c + k) p2 := by
    intro pref
    induction pref with
    | nil =>
      intro c q' _ hbd' hlt'
      have hm := hbd'.2; simp only [maxPrefixEffect] at hm; simp only [List.length_nil] at hlt'; omega
    | cons e rest ih =>
      intro c q' hv' hbd' hlt'
      cases hv' with | cons hs hd he hrest =>
        subst hd
        have hbdStep : BoundedExecutable c b ([e] ++ rest) := hbd'
        rw [boundedExecutable_append] at hbdStep
        have hcb : c <= b := by have hm := hbdStep.1.2; simp only [maxPrefixEffect] at hm; omega
        cases thm2_edge_from_q0p he hs with
        | inl hstay =>
          rw [hstay.2] at hrest
          have hc1 : ((c : Int) + pathEffect [e]).toNat = c + 1 := by simp [pathEffect, hstay.1]
          rw [hc1] at hbdStep
          have hltRest : b < (c + 1) + rest.length := by simp only [List.length_cons] at hlt'; omega
          cases ih (c + 1) hrest hbdStep.2 hltRest with
          | intro k hk => cases hk with | intro p1 hp1 => cases hp1 with | intro p2 hp2 =>
            refine Exists.intro (k + 1) (Exists.intro (e :: p1) (Exists.intro p2
              (And.intro (by have := hp2.1; omega)
                (And.intro (by rw [hp2.2.1]; rfl) (And.intro (by simp [hp2.2.2.1])
                  (And.intro (ValidPath.cons hs hstay.2 he hp2.2.2.2.1)
                    (And.intro hp2.2.2.2.2.1 (And.intro ?_ ?_))))))))
            . simp only [pathEffect, hstay.1, hp2.2.2.2.2.2.1]; omega
            . have hEq : c + (k + 1) = c + 1 + k := by omega
              rw [hEq]; exact hp2.2.2.2.2.2.2
        | inr hjump =>
          rw [hjump.2] at hrest
          have hc0 : ((c : Int) + pathEffect [e]).toNat = c := by simp [pathEffect, hjump.1]
          rw [hc0] at hbdStep
          refine Exists.intro 0 (Exists.intro [e] (Exists.intro rest
            (And.intro (by omega) (And.intro rfl (And.intro rfl
              (And.intro (ValidPath.cons hs hjump.2 he (ValidPath.nil _))
                (And.intro hrest (And.intro (by simp [pathEffect, hjump.1])
                  (by simp only [Nat.add_zero]; exact hbdStep.2.1)))))))))
  have hpiLen : pi.length = w.length := by rw [<- hw, pathWord_length]
  cases haux pi 0 hv hbd (by omega) with
  | intro k hk => cases hk with | intro p1 hp1 => cases hp1 with | intro p2 hp2 =>
    exact Exists.intro k (Exists.intro p1 (Exists.intro p2
      (And.intro (by have := hp2.1; omega) (And.intro hp2.2.1 (And.intro hp2.2.2.1
        (And.intro hp2.2.2.2.1 (And.intro hp2.2.2.2.2.1
          (And.intro hp2.2.2.2.2.2.1 (by simpa using hp2.2.2.2.2.2.2)))))))))

/-! ## Section 5: Main Undecidability Theorems (Theorems 1 and 2) and Boundary Witnesses -/

/-- **Theorem 1 (Almagor, Boker, Hofman, Totzke 2020):**
A two-counter Minsky machine `M : Minsky2CM` halts from `zeroConfig 2` if and only if the
constructed one-counter net `thm1OCN M` is initial-value universal from state `q0`. -/
theorem thm1_minsky2CM_halts_iff_initialValUniversal (M : Minsky2CM) :
    MinskyHaltsFrom M (zeroConfig 2) <-> IsInitialValUniversal (thm1OCN M) ParamUndecState.q0 := by
  constructor
  . intro hh
    cases hh with | intro t ht => cases ht with | intro cEnd hcEnd =>
      exact Exists.intro (t + 2)
        (fun w => thm1_forward_strong M hcEnd w.length w (t + 2) (Nat.le_refl _) (Nat.le_refl _))
  . intro hivu
    by_cases hh : MinskyHaltsFrom M (zeroConfig 2)
    . exact hh
    . exfalso
      cases hivu with | intro c0 hc0 =>
        have hacc1 := hc0 (repBlocks (minskyTracePrefix M (c0 + 1)) (c0 + 1))
        have hacc2 : LangFrom (thm2OCN M) ParamUndecState.q0 c0
            (repBlocks (minskyTracePrefix M (c0 + 1)) (c0 + 1)) := by
          rw [langFrom_iff_path] at hacc1
          rw [langFrom_iff_path]
          cases hacc1 with | intro qf hqf => cases hqf with | intro pi hpi =>
            refine Exists.intro qf (Exists.intro pi
              (And.intro (validPath_thm2_of_thm1 hpi.1) (And.intro ?_ (And.intro hpi.2.2.1 hpi.2.2.2))))
            have hfin := hpi.2.1
            simp only [thm1OCN, Finset.mem_insert, Finset.mem_singleton] at hfin
            simp only [thm2OCN, Finset.mem_insert, Finset.mem_singleton]
            rcases hfin with h | h | h
            . exact Or.inr (Or.inl h)
            . exact Or.inr (Or.inr (Or.inl h))
            . exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        exact thm2_no_accept_repBlocks hh c0 c0 c0 (Nat.le_refl _) (Nat.le_refl _) hacc2

/-- **Theorem 2 (Almagor, Boker, Hofman, Totzke 2020):**
A two-counter Minsky machine `M : Minsky2CM` halts from `zeroConfig 2` if and only if the
constructed one-counter net `thm2OCN M` is bounded-universal from `(q0p, 0)`. Uses segment length
`b + 1` and `b + 2` blocks so the proof holds uniformly for every `b : Nat` including `b = 0`. -/
theorem thm2_minsky2CM_halts_iff_boundedUniversal (M : Minsky2CM) :
    MinskyHaltsFrom M (zeroConfig 2) <-> IsBoundedUniversal (thm2OCN M) ParamUndecState.q0p 0 := by
  constructor
  . intro hh
    cases hh with | intro t ht => cases ht with | intro cEnd hcEnd =>
      let n : Nat := t + 2
      refine Exists.intro (2 * n) (fun w => ?_)
      by_cases hshort : w.length <= n
      . cases q0p_selfloop_any M w with | intro pi hpi =>
          rw [boundedLangFrom_iff_path]
          refine Exists.intro ParamUndecState.q0p (Exists.intro pi
            (And.intro hpi.1 (And.intro (by simp [thm2OCN]) (And.intro hpi.2.1 (And.intro ?_ ?_)))))
          . simp only [ExecutableFrom, hpi.2.2.2.1]; omega
          . simp only [hpi.2.2.2.2]; omega
      . let pref := w.take n
        let sJump := w[n]'(by omega)
        let wRem := w.drop (n + 1)
        cases q0p_selfloop_any M pref with | intro pi0 h0 =>
          let edJump : OCNEdge MinskySym (ParamUndecState M) :=
            { src := ParamUndecState.q0p, sym := sJump, eff := 0, dst := ParamUndecState.q0 }
          have hedJump : HasEdge (thm2OCN M) edJump := by
            apply hasEdge_thm2_of_extra
            simp only [thm2ExtraTransList, List.mem_append, List.mem_map, edJump]
            left; left; left; right
            exact Exists.intro sJump (And.intro (mem_allMinskySyms sJump) rfl)
          have hrem := thm2_forward_from_q0 M hcEnd wRem.length wRem n (Nat.le_refl _) (Nat.le_refl _) (by omega)
          rw [boundedLangFrom_iff_path] at hrem
          rw [boundedLangFrom_iff_path]
          cases hrem with | intro qf hqf => cases hqf with | intro piRem hRem =>
            let piPre := pi0 ++ [edJump]
            have hprefLen : pref.length = n := by simp [pref]; omega
            refine Exists.intro qf (Exists.intro (piPre ++ piRem)
              (And.intro (validPath_append
                (validPath_append h0.1 (ValidPath.cons rfl rfl hedJump (ValidPath.nil _))) hRem.1)
                (And.intro hRem.2.1 (And.intro ?_ ?_))))
            . rw [pathWord_append]
              simp only [piPre, pathWord, List.map_append, List.map_cons, List.map_nil, edJump]
              have hw0 : List.map OCNEdge.sym pi0 = pref := h0.2.1
              have hwR : List.map OCNEdge.sym piRem = wRem := hRem.2.2.1
              rw [hw0, hwR]
              have hsp : w = w.take (n + 1) ++ w.drop (n + 1) := (List.take_append_drop (n + 1) w).symm
              have htk : w.take (n + 1) = pref ++ [sJump] := List.take_succ_eq_append_getElem (by omega)
              rw [htk] at hsp; simpa [wRem] using hsp.symm
            . rw [boundedExecutable_append]
              have hpreBd : BoundedExecutable 0 (2 * n) piPre := by
                refine And.intro ?_ ?_
                . simp only [ExecutableFrom, piPre, minPrefixEffect_append, minPrefixEffect,
                    edJump, h0.2.2.1, h0.2.2.2.1, hprefLen]; omega
                . simp only [piPre, maxPrefixEffect_append, maxPrefixEffect,
                    edJump, h0.2.2.1, h0.2.2.2.2, hprefLen]; omega
              have hcN : ((0 : Int) + pathEffect piPre).toNat = n := by
                simp only [piPre, pathEffect_append, pathEffect, edJump, h0.2.2.1, hprefLen]; omega
              simp only [Nat.cast_zero]
              rw [hcN]
              exact And.intro hpreBd hRem.2.2.2
  . intro hbu
    by_cases hh : MinskyHaltsFrom M (zeroConfig 2)
    . exact hh
    . exfalso
      cases hbu with | intro b hb =>
        let u := minskyTracePrefix M (b + 1)
        let w := repBlocks u (b + 2)
        have hlenU : u.length = b + 1 := minskyTracePrefix_length M (b + 1)
        have hlenW : b < w.length := by
          simp only [w, repBlocks, List.length_append, List.length_cons, hlenU]; omega
        have hacc := hb w
        rw [boundedLangFrom_iff_path] at hacc
        cases hacc with | intro qf hqf => cases hqf with | intro pi hpi =>
          cases thm2_q0p_bounded_split b w hpi.1 hpi.2.2.1 hpi.2.2.2 hlenW with
          | intro k hk => cases hk with | intro p1 hp1 => cases hp1 with | intro p2 hp2 =>
            let rLen : Nat := (b + 1) - k
            let p2Mid := p2.take rLen
            let p2Tail := p2.drop rLen
            have hp2Sp : p2 = p2Mid ++ p2Tail := (List.take_append_drop rLen p2).symm
            have hw2 : pathWord p2 = w.drop (k + 1) := by
              have hwAll := hpi.2.2.1
              rw [hp2.2.1, pathWord_append] at hwAll
              have hlen1 : (pathWord p1).length = k + 1 := by rw [pathWord_length, hp2.2.2.1]
              have hd := congrArg (List.drop (k + 1)) hwAll
              rw [List.drop_append, List.drop_of_length_le (by omega), hlen1, Nat.sub_self,
                List.drop_zero, List.nil_append] at hd
              exact hd
            have hwDrop : w.drop (k + 1) = u.drop k ++ repBlocks u (b + 1) := by
              simp only [w, repBlocks, List.cons_append, List.drop_succ_cons]
              rw [List.drop_append_of_le_length (by omega)]
            have hulenDrop : (u.drop k).length = rLen := by rw [List.length_drop, hlenU]
            have hwMid : pathWord p2Mid = u.drop k := by
              have h1 : pathWord p2Mid = (pathWord p2).take rLen := by simp [p2Mid, pathWord]
              rw [h1, hw2, hwDrop, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            have hwTail : pathWord p2Tail = repBlocks u (b + 1) := by
              have h1 : pathWord p2Tail = (pathWord p2).drop rLen := by simp [p2Tail, pathWord]
              rw [h1, hw2, hwDrop, List.drop_append, List.drop_of_length_le (by omega), hulenDrop,
                Nat.sub_self, List.drop_zero, List.nil_append]
            have hnsMid : forall s, Membership.mem (u.drop k) s -> Not (s = MinskySym.sep) := by
              intro s hm
              have hmU : Membership.mem u s := List.mem_of_mem_drop hm
              simp only [u, minskyTracePrefix, List.mem_map] at hmU
              cases hmU with | intro t ht => rw [<- ht.2]; exact minskyLegalSym_ne_sep M _
            have hv2 := hp2.2.2.2.2.1
            rw [hp2Sp] at hv2
            cases validPath_append_iff.mp hv2 with | intro qMid hMid =>
              have hq0Stay := thm2_q0_nonsep_stay hMid.1 hwMid hnsMid
              have hex2 := hp2.2.2.2.2.2.2
              rw [hp2Sp, executableFrom_append] at hex2
              have hcTail : ((k : Int) + pathEffect p2Mid).toNat = k := by rw [hq0Stay.2]; simp
              have hexTail : ExecutableFrom k p2Tail := by rw [<- hcTail]; exact hex2.2
              have hTailV : ValidPath (thm2OCN M) ParamUndecState.q0 p2Tail qf := by
                rw [<- hq0Stay.1]; exact hMid.2
              apply thm2_no_accept_repBlocks hh b b k hp2.1 hp2.1
              rw [langFrom_iff_path]
              exact Exists.intro qf (Exists.intro p2Tail
                (And.intro hTailV (And.intro hpi.2.1 (And.intro hwTail hexTail))))

/-- Boundary sanity witness (`L = 0` immediate-halt machine `[MinskyInstr.halt]`): halts in `0` steps,
so `thm1OCN` is initial-value universal (from `c0 = 2`) and `thm2OCN` is bounded-universal (bound `4`). -/
theorem thm1_thm2_immediate_halt_witness :
    let M : Minsky2CM := { prog := [MinskyInstr.halt] }
    IsInitialValUniversal (thm1OCN M) ParamUndecState.q0 /\
    IsBoundedUniversal (thm2OCN M) ParamUndecState.q0p 0 := by
  intro M
  have hh : MinskyHaltsFrom M (zeroConfig 2) :=
    Exists.intro 0 (Exists.intro (zeroConfig 2) (And.intro rfl rfl))
  exact And.intro ((thm1_minsky2CM_halts_iff_initialValUniversal M).mp hh)
    ((thm2_minsky2CM_halts_iff_boundedUniversal M).mp hh)

/-- Boundary sanity witness (infinite-loop machine `[MinskyInstr.inc 0 0]`): does not halt,
so `thm1OCN` is not initial-value universal and `thm2OCN` is not bounded-universal (including `b = 0`). -/
theorem thm1_thm2_nonhalting_witness :
    let M : Minsky2CM := { prog := [MinskyInstr.inc (Fin.mk 0 (by omega)) 0] }
    Not (IsInitialValUniversal (thm1OCN M) ParamUndecState.q0) /\
    Not (IsBoundedUniversal (thm2OCN M) ParamUndecState.q0p 0) := by
  intro M
  have hnh : Not (MinskyHaltsFrom M (zeroConfig 2)) := by
    intro hh
    cases hh with | intro t ht => cases ht with | intro cEnd hcEnd =>
      have hpc : forall k c, minskyStepN M k (zeroConfig 2) = some c -> c.pc = 0 := by
        intro k
        induction k with
        | zero =>
          intro c h; simp only [minskyStepN, detStepN, Option.some.injEq] at h; rw [<- h]; rfl
        | succ k ih =>
          intro c h
          rw [minskyStepN_succ_right] at h
          cases hp : minskyStepN M k (zeroConfig 2) with
          | none => rw [hp] at h; cases h
          | some ck =>
            rw [hp, Option.bind_some] at h
            have hck := ih ck hp
            simp only [minskyStep, M, hck, List.getElem?_cons_zero, Option.some.injEq] at h
            rw [<- h]
      have hc0 := hpc t cEnd hcEnd.1
      have hterm := hcEnd.2
      simp only [minskyStep, M, hc0, List.getElem?_cons_zero] at hterm
      cases hterm
  exact And.intro
    (fun h => hnh ((thm1_minsky2CM_halts_iff_initialValUniversal M).mpr h))
    (fun h => hnh ((thm2_minsky2CM_halts_iff_boundedUniversal M).mpr h))

end PNP.AlmagorBHT20UndecidabilityCore
