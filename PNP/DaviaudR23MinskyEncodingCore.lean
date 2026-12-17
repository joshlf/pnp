/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudR23CRAModelCore
import PNP.Minsky61CounterMachineCore
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Minsky Machine Encoding and Pre-Run DFA (Daviaud & Ryzhikov 2023)

This module formalizes Sections 4.1–4.2 of Laure Daviaud and Andrew Ryzhikov,
*"Universality and Forall-Exactness of Cost Register Automata with Few Registers"*,
*MFCS 2023*, LIPIcs Vol. 272, Article 40, pp. 40:1–40:15 (`doi:10.4230/LIPIcs.MFCS.2023.40`).

## Main Components

1. **Section 4.1 — 2-Counter Minsky Machines and `PNP.Minsky61` Bridge:**
   - Formalizes `DRMinskyMachine`, operational semantics `DRRunFrom`, halting determinism, and
     the `2^{v_1} · 3^{v_2}` counter encoding `nu` with injectivity and exact operation equations.
   - Bridges live `PNP.Minsky61.Minsky2CM` into `DRMinskyMachine` via `normalizeMinsky2CM`,
     inserting a `test1` wrapper initial state so `init ≠ halt` (`p ≥ 2`) holds unconditionally
     while preserving exact halting equivalence (including the `0`-step immediate-halt boundary).
2. **Section 4.2 — Pre-Run Words and Exact `RS59DFA` (`preRunDFA`):**
   - Defines `encodeBlocks`, `IsPreRunWord`, `ArithConsistent`, and `IsRunWord`, proving
     `isRunWord_iff_preRun_and_arith`.
   - Constructs the concrete finite-state `RS59DFA` `preRunDFA` over `PreRunState Q` (tracking
     control state, block parity, previous/current operation, and `n_i mod 6` for `test1`/`test2`)
     and proves `(preRunDFA M).accepts w ↔ IsPreRunWord M w`.
3. **Section 4.3 — Unified 3-Register Copyless CRA Construction (`simCRANonTriv`, `simCRA`):**
   - Constructs the strictly copyless 3-register linear CRA with resets over any
     `OrderedPeakSemifield K` and any `DRMinskyMachine Q` (handling both `M.init ≠ M.halt` and
     the `M.init = M.halt` immediate-halt boundary).
-/

set_option autoImplicit false

namespace PNP.DaviaudR23

open PNP.RS59FiniteAutomataCore
open PNP.Minsky61

/-! ## Section 1: Minsky Machines (Section 4.1), `PNP.Minsky61` Bridge, and `ν` Encoding -/

/-- Six counter operations `P = {inc₁, inc₂, dec₁, dec₂, test₁, test₂}` (Section 4.1). -/
inductive DROp : Type where
  -- Increment counter 1.
  | inc1
  -- Increment counter 2.
  | inc2
  -- Decrement counter 1 (when positive).
  | dec1
  -- Decrement counter 2 (when positive).
  | dec2
  -- Test counter 1 for zero.
  | test1
  -- Test counter 2 for zero.
  | test2
  deriving DecidableEq, Repr

/-- `Fintype` instance for `DROp`. -/
instance : Fintype DROp where
  elems := {.inc1, .inc2, .dec1, .dec2, .test1, .test2}
  complete x := by cases x <;> simp

/-- Input alphabet `P ∪ {a, ♯}` of the 3-register CRA simulating a Minsky machine (Section 4.2). -/
inductive DRSym : Type where
  -- A Minsky counter operation letter `t ∈ P`.
  | op (t : DROp)
  -- Unary counter-encoding letter `a`.
  | a
  -- Final-block marker `♯`.
  | hash
  deriving DecidableEq, Repr

/-- `Fintype` instance for `DRSym`. -/
instance : Fintype DRSym where
  elems := {.op .inc1, .op .inc2, .op .dec1, .op .dec2, .op .test1, .op .test2, .a, .hash}
  complete x := by cases x with | op t => cases t <;> simp | a => simp | hash => simp

/-- Repaired first-block exponent multiplier `c(t)` (`1` for `test/dec`, `2` for `inc1`,
`3` for `inc2`, matching Section 4.3). -/
def opC : DROp → ℕ
  | .inc1 => 2
  | .inc2 => 3
  | _ => 1

/-- Second-block exponent multiplier `d(t)` (`1` for `test/inc`, `2` for `dec1`, `3` for `dec2`,
matching Section 4.3). -/
def opD : DROp → ℕ
  | .dec1 => 2
  | .dec2 => 3
  | _ => 1

/-- Regular zero-test divisibility condition on block length `n` for operation `t`. -/
def opTestOk (t : DROp) (n : ℕ) : Prop :=
  (t = .test1 → ¬ (2 ∣ n)) ∧ (t = .test2 → ¬ (3 ∣ n))

/-- Counter-pair update semantics of a single `DROp` operation (Section 4.1). -/
def opStep : DROp → ℕ × ℕ → Option (ℕ × ℕ)
  | .inc1, (v₁, v₂) => some (v₁ + 1, v₂)
  | .inc2, (v₁, v₂) => some (v₁, v₂ + 1)
  | .test1, (v₁, v₂) => if v₁ = 0 then some (0, v₂) else none
  | .test2, (v₁, v₂) => if v₂ = 0 then some (v₁, 0) else none
  | .dec1, (v₁, v₂) => if 0 < v₁ then some (v₁ - 1, v₂) else none
  | .dec2, (v₁, v₂) => if 0 < v₂ then some (v₁, v₂ - 1) else none

/-- Instruction at a control state of a Section 4.1 `DRMinskyMachine`. -/
inductive DRInstr (Q : Type) : Type where
  -- Unconditional increment of counter 1, jumping to `next`.
  | inc1 (next : Q)
  -- Unconditional increment of counter 2, jumping to `next`.
  | inc2 (next : Q)
  -- Zero-test / decrement branch on counter 1.
  | branch1 (onZero onPos : Q)
  -- Zero-test / decrement branch on counter 2.
  | branch2 (onZero onPos : Q)
  -- Unique halting instruction.
  | halt
  deriving DecidableEq, Repr

/-- A 2-counter Minsky machine in the exact format of Daviaud & Ryzhikov (Section 4.1). -/
structure DRMinskyMachine (Q : Type) where
  -- Designated initial state `q_init`.
  init : Q
  -- Designated unique halting state `q_halt`.
  halt : Q
  -- State-indexed instruction table.
  instr : Q → DRInstr Q
  -- Uniqueness of the halting state (`instr q = .halt ↔ q = halt`).
  halt_spec : ∀ q, instr q = .halt ↔ q = halt

namespace DRMinskyMachine

/-- Outgoing DFA transition `q --t--> q'` of `M`. -/
def trans {Q : Type} (M : DRMinskyMachine Q) (q : Q) (t : DROp) : Option Q :=
  match M.instr q, t with
  | .inc1 next, .inc1 => some next
  | .inc2 next, .inc2 => some next
  | .branch1 z _, .test1 => some z
  | .branch1 _ p, .dec1 => some p
  | .branch2 z _, .test2 => some z
  | .branch2 _ p, .dec2 => some p
  | _, _ => none

/-- No outgoing transition leaves `M.halt`. -/
theorem trans_halt_none {Q : Type} (M : DRMinskyMachine Q) (t : DROp) :
    M.trans M.halt t = none := by
  unfold trans; rw [(M.halt_spec M.halt).mpr rfl]

/-- Deterministic single step from `(q, v)`: unique enabled `(t, q', v')` when `q ≠ M.halt`. -/
theorem trans_opStep_det {Q : Type} (M : DRMinskyMachine Q) {q q₁ q₂ : Q} {v v₁ v₂ : ℕ × ℕ}
    {t₁ t₂ : DROp} (ht1 : M.trans q t₁ = some q₁) (hv1 : opStep t₁ v = some v₁)
    (ht2 : M.trans q t₂ = some q₂) (hv2 : opStep t₂ v = some v₂) :
    t₁ = t₂ ∧ q₁ = q₂ ∧ v₁ = v₂ := by
  rcases v with ⟨a, b⟩
  unfold trans at ht1 ht2
  cases hi : M.instr q <;> rw [hi] at ht1 ht2 <;>
    cases t₁ <;> cases t₂ <;> simp at ht1 ht2 <;> subst ht1 <;> subst ht2 <;>
    simp [opStep] at hv1 hv2
  all_goals first
    | exact ⟨rfl, rfl, by rw [← hv1, ← hv2]⟩
    | (obtain ⟨h1, h2⟩ := hv1; obtain ⟨h3, h4⟩ := hv2; first | omega | exact ⟨rfl, rfl, by rw [← h2, ← h4]⟩)

/-- Multi-step operational run `DRRunFrom M q v steps qEnd vEnd`, recording each `(t_i, v_i)`. -/
inductive DRRunFrom {Q : Type} (M : DRMinskyMachine Q) :
    Q → ℕ × ℕ → List (DROp × (ℕ × ℕ)) → Q → ℕ × ℕ → Prop where
  -- Zero-step run staying at `(q, v)`.
  | nil (q : Q) (v : ℕ × ℕ) : DRRunFrom M q v [] q v
  -- Single valid step `(q, v) --t--> (q', v')` followed by `rest`.
  | cons {q q' qEnd : Q} {v v' vEnd : ℕ × ℕ} {t : DROp} {rest : List (DROp × (ℕ × ℕ))}
      (ht : M.trans q t = some q') (hv : opStep t v = some v')
      (hrest : DRRunFrom M q' v' rest qEnd vEnd) :
      DRRunFrom M q v ((t, v) :: rest) qEnd vEnd

/-- `M` has a halting run starting from `(M.init, (0, 0))` and reaching `M.halt`. -/
def HasHaltingRun {Q : Type} (M : DRMinskyMachine Q) : Prop :=
  ∃ steps vEnd, M.DRRunFrom M.init (0, 0) steps M.halt vEnd

/-- Uniqueness of halting runs: any two runs from `(q, v)` ending at `M.halt` are identical. -/
theorem drRunFrom_halt_unique {Q : Type} (M : DRMinskyMachine Q) {q : Q} {v : ℕ × ℕ}
    {s₁ s₂ : List (DROp × (ℕ × ℕ))} {v₁ v₂ : ℕ × ℕ}
    (h1 : M.DRRunFrom q v s₁ M.halt v₁) (h2 : M.DRRunFrom q v s₂ M.halt v₂) :
    s₁ = s₂ ∧ v₁ = v₂ := by
  induction s₁ generalizing q v s₂ with
  | nil =>
    cases h1 with
    | nil =>
      cases h2 with
      | nil => exact ⟨rfl, rfl⟩
      | cons ht _ _ => rw [M.trans_halt_none] at ht; cases ht
  | cons p rest ih =>
    cases h1 with
    | cons ht1 hv1 hrest1 =>
      cases h2 with
      | nil => rw [M.trans_halt_none] at ht1; cases ht1
      | cons ht2 hv2 hrest2 =>
        obtain ⟨rfl, rfl, rfl⟩ := M.trans_opStep_det ht1 hv1 ht2 hv2
        obtain ⟨rfl, rfl⟩ := ih hrest1 hrest2
        exact ⟨rfl, rfl⟩

end DRMinskyMachine

/-- Helper mapping a program counter `pc` of `M : Minsky2CM` into `Fin (M.prog.length + 2)`,
redirecting out-of-bounds indices and `.halt` instructions to the unique halting state
`M.prog.length`. -/
def normTarget (M : Minsky2CM) (pc : ℕ) : Fin (M.prog.length + 2) :=
  match M.prog[pc]? with
  | some (.inc _ _) | some (.decJump _ _ _) =>
      if h : pc < M.prog.length then ⟨pc, by omega⟩ else ⟨M.prog.length, by omega⟩
  | _ => ⟨M.prog.length, by omega⟩

/-- Normalization of any `PNP.Minsky61.Minsky2CM` into a `DRMinskyMachine` with unique halting
state `M.prog.length` and a `test1` wrapper initial state `M.prog.length + 1`, guaranteeing
`init ≠ halt` (`p ≥ 2`) even when `M` halts in `0` steps (`[DR23-E4]`). -/
def normalizeMinsky2CM (M : Minsky2CM) : DRMinskyMachine (Fin (M.prog.length + 2)) where
  init := ⟨M.prog.length + 1, by omega⟩
  halt := ⟨M.prog.length, by omega⟩
  instr q :=
    if q.val = M.prog.length + 1 then
      .branch1 (normTarget M 0) (normTarget M 0)
    else if q.val = M.prog.length then
      .halt
    else
      match M.prog[q.val]? with
      | some (.inc r next) =>
          if r.val = 0 then .inc1 (normTarget M next) else .inc2 (normTarget M next)
      | some (.decJump r nz ns) =>
          if r.val = 0 then .branch1 (normTarget M nz) (normTarget M ns)
          else .branch2 (normTarget M nz) (normTarget M ns)
      | _ => .inc1 ⟨M.prog.length, by omega⟩
  halt_spec q := by
    constructor
    · intro h
      by_cases h1 : q.val = M.prog.length + 1
      · simp [h1] at h
      · by_cases h2 : q.val = M.prog.length
        · exact Fin.ext h2
        · simp only [h1, h2, ↓reduceIte] at h
          cases hget : M.prog[q.val]? with
          | none => simp [hget] at h
          | some ins =>
            cases ins with
            | halt => simp [hget] at h
            | inc r next =>
              by_cases hr : r.val = 0 <;> simp [hget, hr] at h
            | decJump r nz ns =>
              by_cases hr : r.val = 0 <;> simp [hget, hr] at h
    · intro h; subst h; simp

/-- `normalizeMinsky2CM M` always has `init ≠ halt` (`p ≥ 2` guard). -/
theorem normalizeMinsky2CM_init_ne_halt (M : Minsky2CM) :
    (normalizeMinsky2CM M).init ≠ (normalizeMinsky2CM M).halt := by
  intro h
  have hv := congrArg Fin.val h
  change M.prog.length + 1 = M.prog.length at hv
  omega

/-- Single-step correspondence between `minskyStep M` and `normalizeMinsky2CM M`. -/
private theorem normalizeMinsky2CM_step_iff (M : Minsky2CM) (c : Minsky2Config) :
    (minskyStep M c = none ↔ normTarget M c.pc = (normalizeMinsky2CM M).halt) ∧
    (∀ c', minskyStep M c = some c' →
      ∃ t, (normalizeMinsky2CM M).trans (normTarget M c.pc) t = some (normTarget M c'.pc) ∧
        opStep t (c.regs 0, c.regs 1) = some (c'.regs 0, c'.regs 1)) := by
  have hhalt : minskyStep M c = none ↔ normTarget M c.pc = (normalizeMinsky2CM M).halt := by
    unfold minskyStep normTarget normalizeMinsky2CM
    cases hget : M.prog[c.pc]? with
    | none => simp
    | some ins =>
      cases ins with
      | halt => simp
      | inc r next =>
        have hlt : c.pc < M.prog.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
        simp [hlt, Fin.ext_iff, Nat.ne_of_lt hlt]
      | decJump r nz ns =>
        have hlt : c.pc < M.prog.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
        by_cases hz : c.regs r = 0 <;> simp [hz, hlt, Fin.ext_iff, Nat.ne_of_lt hlt]
  refine ⟨hhalt, fun c' hstep => ?_⟩
  unfold minskyStep at hstep
  cases hget : M.prog[c.pc]? with
  | none => rw [hget] at hstep; cases hstep
  | some ins =>
    have hlt : c.pc < M.prog.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
    rw [hget] at hstep
    cases ins with
    | halt => cases hstep
    | inc r next =>
      injection hstep with hc'; subst hc'
      have hnt : normTarget M c.pc = ⟨c.pc, by omega⟩ := by
        unfold normTarget; rw [hget]; simp [hlt]
      rw [hnt]
      fin_cases r
      · refine ⟨.inc1, ?_, ?_⟩
        · unfold DRMinskyMachine.trans normalizeMinsky2CM
          simp [Nat.ne_of_lt hlt, show c.pc ≠ M.prog.length + 1 by omega, hget]
        · simp [opStep, Function.update]
      · refine ⟨.inc2, ?_, ?_⟩
        · unfold DRMinskyMachine.trans normalizeMinsky2CM
          simp [Nat.ne_of_lt hlt, show c.pc ≠ M.prog.length + 1 by omega, hget]
        · simp [opStep, Function.update]
    | decJump r nz ns =>
      have hnt : normTarget M c.pc = ⟨c.pc, by omega⟩ := by
        unfold normTarget; rw [hget]; simp [hlt]
      rw [hnt]
      fin_cases r
      · change (if c.regs 0 = 0 then some ⟨nz, c.regs⟩
            else some ⟨ns, Function.update c.regs 0 (c.regs 0 - 1)⟩) = some c' at hstep
        by_cases hz : c.regs 0 = 0
        · simp only [hz, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
          refine ⟨.test1, ?_, ?_⟩
          · unfold DRMinskyMachine.trans normalizeMinsky2CM
            simp [Nat.ne_of_lt hlt, show c.pc ≠ M.prog.length + 1 by omega, hget]
          · simp [opStep, hz]
        · simp only [hz, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
          refine ⟨.dec1, ?_, ?_⟩
          · unfold DRMinskyMachine.trans normalizeMinsky2CM
            simp [Nat.ne_of_lt hlt, show c.pc ≠ M.prog.length + 1 by omega, hget]
          · simp [opStep, Nat.pos_of_ne_zero hz, Function.update]
      · change (if c.regs 1 = 0 then some ⟨nz, c.regs⟩
            else some ⟨ns, Function.update c.regs 1 (c.regs 1 - 1)⟩) = some c' at hstep
        by_cases hz : c.regs 1 = 0
        · simp only [hz, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
          refine ⟨.test2, ?_, ?_⟩
          · unfold DRMinskyMachine.trans normalizeMinsky2CM
            simp [Nat.ne_of_lt hlt, show c.pc ≠ M.prog.length + 1 by omega, hget]
          · simp [opStep, hz]
        · simp only [hz, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
          refine ⟨.dec2, ?_, ?_⟩
          · unfold DRMinskyMachine.trans normalizeMinsky2CM
            simp [Nat.ne_of_lt hlt, show c.pc ≠ M.prog.length + 1 by omega, hget]
          · simp [opStep, Nat.pos_of_ne_zero hz, Function.update]

/-- Exact halting equivalence between `PNP.Minsky61.Minsky2CM` and `normalizeMinsky2CM M`
(covering both multi-step runs and `0`-step immediate-halt machines). -/
theorem normalizeMinsky2CM_halts_iff (M : Minsky2CM) :
    MinskyHaltsFrom M (mkCfg2 0 0 0) ↔ (normalizeMinsky2CM M).HasHaltingRun := by
  have hfwd : ∀ (t : ℕ) (c cEnd : Minsky2Config), MinskyHaltsIn M t c cEnd →
      ∃ steps vEnd, (normalizeMinsky2CM M).DRRunFrom (normTarget M c.pc)
        (c.regs 0, c.regs 1) steps (normalizeMinsky2CM M).halt vEnd := by
    intro t
    induction t with
    | zero =>
      intro c cEnd ⟨h0, hnone⟩
      simp only [detStepN, Option.some.injEq] at h0; subst h0
      rw [(normalizeMinsky2CM_step_iff M c).1.mp hnone]
      exact ⟨[], (c.regs 0, c.regs 1), DRMinskyMachine.DRRunFrom.nil _ _⟩
    | succ t ih =>
      intro c cEnd ⟨hrun, hnone⟩
      change (minskyStep M c).bind (minskyStepN M t) = some cEnd at hrun
      cases hst : minskyStep M c with
      | none => rw [hst] at hrun; cases hrun
      | some c' =>
        rw [hst, Option.bind_some] at hrun
        obtain ⟨tOp, ht, hv⟩ := (normalizeMinsky2CM_step_iff M c).2 c' hst
        obtain ⟨rest, vEnd, hrest⟩ := ih c' cEnd ⟨hrun, hnone⟩
        exact ⟨(tOp, (c.regs 0, c.regs 1)) :: rest, vEnd,
          DRMinskyMachine.DRRunFrom.cons ht hv hrest⟩
  have hbwd : ∀ (steps : List (DROp × (ℕ × ℕ))) (c : Minsky2Config) (vEnd : ℕ × ℕ),
      (normalizeMinsky2CM M).DRRunFrom (normTarget M c.pc) (c.regs 0, c.regs 1)
        steps (normalizeMinsky2CM M).halt vEnd →
      MinskyHaltsFrom M c := by
    intro steps
    induction steps with
    | nil =>
      intro c vEnd hrun
      generalize hq : normTarget M c.pc = q at hrun
      cases hrun with
      | nil =>
        exact ⟨0, c, rfl, (normalizeMinsky2CM_step_iff M c).1.mpr hq⟩
    | cons step rest ih =>
      intro c vEnd hrun
      cases hrun with
      | cons ht hv hrest =>
        cases hst : minskyStep M c with
        | none =>
          rw [(normalizeMinsky2CM_step_iff M c).1.mp hst,
              (normalizeMinsky2CM M).trans_halt_none] at ht
          cases ht
        | some c' =>
          obtain ⟨tOp', ht', hv'⟩ := (normalizeMinsky2CM_step_iff M c).2 c' hst
          obtain ⟨_, hq', hvEq⟩ := (normalizeMinsky2CM M).trans_opStep_det ht hv ht' hv'
          rw [hq', hvEq] at hrest
          obtain ⟨t, cEnd, htRun, hnone⟩ := ih c' vEnd hrest
          refine ⟨t + 1, cEnd, ?_, hnone⟩
          change (minskyStep M c).bind (minskyStepN M t) = some cEnd
          rw [hst, Option.bind_some]; exact htRun
  constructor
  · rintro ⟨t, cEnd, hhal⟩
    obtain ⟨steps, vEnd, hrun⟩ := hfwd t (mkCfg2 0 0 0) cEnd hhal
    have hinitT : (normalizeMinsky2CM M).trans (normalizeMinsky2CM M).init .test1 =
        some (normTarget M 0) := by
      unfold DRMinskyMachine.trans normalizeMinsky2CM; simp
    exact ⟨(.test1, (0, 0)) :: steps, vEnd,
      DRMinskyMachine.DRRunFrom.cons hinitT rfl hrun⟩
  · rintro ⟨steps, vEnd, hrun⟩
    generalize hq : (normalizeMinsky2CM M).init = q at hrun
    cases hrun with
    | nil => exact absurd hq (normalizeMinsky2CM_init_ne_halt M)
    | cons ht hv hrest =>
      rw [← hq] at ht
      have hinitT : (normalizeMinsky2CM M).trans (normalizeMinsky2CM M).init .test1 =
          some (normTarget M 0) := by
        unfold DRMinskyMachine.trans normalizeMinsky2CM; simp
      obtain ⟨_, hq', hvEq⟩ := (normalizeMinsky2CM M).trans_opStep_det ht hv hinitT rfl
      rw [hq', hvEq] at hrest
      exact hbwd _ (mkCfg2 0 0 0) vEnd hrest

/-- Counter encoding `ν(v₁, v₂) = 2^{v₁} · 3^{v₂}` (Section 4.2, p. 40:10). -/
def nu (v : ℕ × ℕ) : ℕ := 2 ^ v.1 * 3 ^ v.2

/-- `ν(v) > 0` for every counter pair `v`. -/
theorem nu_pos (v : ℕ × ℕ) : 0 < nu v :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

/-- `ν(0, 0) = 1`. -/
@[simp] theorem nu_zero : nu (0, 0) = 1 := rfl

/-- `2` never divides `3^k`. -/
private theorem not_two_dvd_three_pow (k : ℕ) : ¬ (2 ∣ 3 ^ k) := by
  intro h
  have h2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
  omega

/-- `3` never divides `2^k`. -/
private theorem not_three_dvd_two_pow (k : ℕ) : ¬ (3 ∣ 2 ^ k) := by
  intro h
  have h3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  omega

/-- `2 ∣ nu (a, b) ↔ 0 < a`. -/
theorem two_dvd_nu_iff (a b : ℕ) : 2 ∣ nu (a, b) ↔ 0 < a := by
  unfold nu
  constructor
  · intro h
    cases a with
    | zero => simp at h; exact absurd h (not_two_dvd_three_pow b)
    | succ a => exact Nat.succ_pos a
  · intro h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    exact ⟨2 ^ k * 3 ^ b, by rw [Nat.succ_eq_add_one]; ring⟩

/-- `3 ∣ nu (a, b) ↔ 0 < b`. -/
theorem three_dvd_nu_iff (a b : ℕ) : 3 ∣ nu (a, b) ↔ 0 < b := by
  unfold nu
  constructor
  · intro h
    cases b with
    | zero => simp at h; exact absurd h (not_three_dvd_two_pow a)
    | succ b => exact Nat.succ_pos b
  · intro h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    exact ⟨2 ^ a * 3 ^ k, by rw [Nat.succ_eq_add_one]; ring⟩

/-- Injectivity of `ν(v₁, v₂) = 2^{v₁} · 3^{v₂}` (Section 4.2, p. 40:10). -/
theorem nu_injective : Function.Injective nu := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
  suffices h : ∀ a₁ a₂ b₁ b₂ : ℕ, 2 ^ a₁ * 3 ^ b₁ = 2 ^ a₂ * 3 ^ b₂ → a₁ = a₂ ∧ b₁ = b₂ by
    obtain ⟨ha, hb⟩ := h a₁ a₂ b₁ b₂ heq; exact Prod.ext ha hb
  intro a₁
  induction a₁ with
  | zero =>
    intro a₂ b₁ b₂ h
    cases a₂ with
    | zero =>
      simp only [pow_zero, one_mul] at h
      exact ⟨rfl, Nat.pow_right_injective (by decide : 1 < 3) h⟩
    | succ a₂ =>
      exfalso; apply not_two_dvd_three_pow b₁
      refine ⟨2 ^ a₂ * 3 ^ b₂, ?_⟩; simpa [pow_succ, mul_assoc, mul_left_comm] using h
  | succ a₁ ih =>
    intro a₂ b₁ b₂ h
    cases a₂ with
    | zero =>
      exfalso; apply not_two_dvd_three_pow b₂
      refine ⟨2 ^ a₁ * 3 ^ b₁, ?_⟩; simpa [pow_succ, mul_assoc, mul_left_comm] using h.symm
    | succ a₂ =>
      have h' : 2 * (2 ^ a₁ * 3 ^ b₁) = 2 * (2 ^ a₂ * 3 ^ b₂) := by
        calc 2 * (2 ^ a₁ * 3 ^ b₁) = 2 ^ (a₁ + 1) * 3 ^ b₁ := by ring
          _ = 2 ^ (a₂ + 1) * 3 ^ b₂ := h
          _ = 2 * (2 ^ a₂ * 3 ^ b₂) := by ring
      obtain ⟨ha, hb⟩ := ih a₂ b₁ b₂ (Nat.eq_of_mul_eq_mul_left (by decide) h')
      exact ⟨congrArg Nat.succ ha, hb⟩

/-- Exact arithmetic characterization of all 6 operations on `ν`-encoded counters:
`opTestOk t (nu v) ∧ opC t * nu v = opD t * n' ↔ ∃ v', opStep t v = some v' ∧ n' = nu v'`. -/
theorem nu_opStep_iff (v : ℕ × ℕ) (t : DROp) (n' : ℕ) :
    opTestOk t (nu v) ∧ opC t * nu v = opD t * n' ↔
      ∃ v', opStep t v = some v' ∧ n' = nu v' := by
  rcases v with ⟨a, b⟩
  cases t with
  | inc1 =>
    simp only [opTestOk, opC, opD, opStep, one_mul, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨_, h⟩; unfold nu at h ⊢; linarith [show 2 ^ (a + 1) * 3 ^ b = 2 * (2 ^ a * 3 ^ b) by ring]
    · intro h; refine ⟨⟨(fun h => by cases h), (fun h => by cases h)⟩, ?_⟩; rw [h]; unfold nu; ring
  | inc2 =>
    simp only [opTestOk, opC, opD, opStep, one_mul, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨_, h⟩; unfold nu at h ⊢; linarith [show 2 ^ a * 3 ^ (b + 1) = 3 * (2 ^ a * 3 ^ b) by ring]
    · intro h; refine ⟨⟨(fun h => by cases h), (fun h => by cases h)⟩, ?_⟩; rw [h]; unfold nu; ring
  | test1 =>
    simp only [opTestOk, opC, opD, opStep, one_mul, true_implies]
    constructor
    · rintro ⟨⟨hndvd, _⟩, h⟩
      have ha0 : a = 0 := by
        by_contra hne
        exact hndvd ((two_dvd_nu_iff a b).mpr (Nat.pos_of_ne_zero hne))
      subst ha0; exact ⟨(0, b), by simp, h.symm⟩
    · rintro ⟨v', hst, rfl⟩
      by_cases ha0 : a = 0
      · subst ha0; simp only [↓reduceIte, Option.some.injEq] at hst; subst hst
        exact ⟨⟨(fun h => by have := (two_dvd_nu_iff 0 b).mp h; omega), (fun h => by cases h)⟩, rfl⟩
      · simp [ha0] at hst
  | test2 =>
    simp only [opTestOk, opC, opD, opStep, one_mul, true_implies]
    constructor
    · rintro ⟨⟨_, hndvd⟩, h⟩
      have hb0 : b = 0 := by
        by_contra hne
        exact hndvd ((three_dvd_nu_iff a b).mpr (Nat.pos_of_ne_zero hne))
      subst hb0; exact ⟨(a, 0), by simp, h.symm⟩
    · rintro ⟨v', hst, rfl⟩
      by_cases hb0 : b = 0
      · subst hb0; simp only [↓reduceIte, Option.some.injEq] at hst; subst hst
        exact ⟨⟨(fun h => by cases h), (fun h => by have := (three_dvd_nu_iff a 0).mp h; omega)⟩, rfl⟩
      · simp [hb0] at hst
  | dec1 =>
    simp only [opTestOk, opC, opD, opStep, one_mul]
    constructor
    · rintro ⟨_, h⟩
      have hdvd : 2 ∣ nu (a, b) := ⟨n', h⟩
      have hpos : 0 < a := (two_dvd_nu_iff a b).mp hdvd
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      refine ⟨(k, b), by simp, ?_⟩
      have h2 : 2 * n' = 2 * nu (k, b) := by
        calc 2 * n' = nu (k + 1, b) := h.symm
          _ = 2 * nu (k, b) := by unfold nu; ring
      exact Nat.eq_of_mul_eq_mul_left (by decide) h2
    · rintro ⟨v', hst, rfl⟩
      by_cases hpos : 0 < a
      · simp only [hpos, ↓reduceIte, Option.some.injEq] at hst; subst hst
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        exact ⟨⟨(fun h => by cases h), (fun h => by cases h)⟩, by unfold nu; simp; ring⟩
      · simp [hpos] at hst
  | dec2 =>
    simp only [opTestOk, opC, opD, opStep, one_mul]
    constructor
    · rintro ⟨_, h⟩
      have hdvd : 3 ∣ nu (a, b) := ⟨n', h⟩
      have hpos : 0 < b := (three_dvd_nu_iff a b).mp hdvd
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      refine ⟨(a, k), by simp, ?_⟩
      have h3 : 3 * n' = 3 * nu (a, k) := by
        calc 3 * n' = nu (a, k + 1) := h.symm
          _ = 3 * nu (a, k) := by unfold nu; ring
      exact Nat.eq_of_mul_eq_mul_left (by decide) h3
    · rintro ⟨v', hst, rfl⟩
      by_cases hpos : 0 < b
      · simp only [hpos, ↓reduceIte, Option.some.injEq] at hst; subst hst
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        exact ⟨⟨(fun h => by cases h), (fun h => by cases h)⟩, by unfold nu; simp; ring⟩
      · simp [hpos] at hst

/-! ## Section 2: Run Words, Pre-Run Words, and Exact `RS59DFA` (`preRunDFA`, Section 4.2) -/

/-- Encode a block list `[(t_1, n_1), ..., (t_{p-1}, n_{p-1})]` and final block `n_p` into
the word `t_1 a^{n_1} ... t_{p-1} a^{n_{p-1}} ♯ a^{n_p}` (Section 4.2). -/
def encodeBlocks (blocks : List (DROp × ℕ)) (nLast : ℕ) : List DRSym :=
  blocks.flatMap (fun p => DRSym.op p.1 :: List.replicate p.2 DRSym.a) ++
    (DRSym.hash :: List.replicate nLast DRSym.a)

/-- Encode a halting run `(steps, vEnd)` into its run word `W(ρ)` (empty word if `steps = []`). -/
def encodeRunWord (steps : List (DROp × (ℕ × ℕ))) (vEnd : ℕ × ℕ) : List DRSym :=
  match steps with
  | [] => []
  | _ => encodeBlocks (steps.map fun p => (p.1, nu p.2)) (nu vEnd)

/-- Control-state path validity in `M` starting at `q` and ending at `qEnd`. -/
def HasControlPath {Q : Type} (M : DRMinskyMachine Q) : Q → List DROp → Q → Prop
  | q, [], qEnd => q = qEnd
  | q, t :: ts, qEnd => ∃ q', M.trans q t = some q' ∧ HasControlPath M q' ts qEnd

/-- Appending one transition to `HasControlPath`. -/
theorem hasControlPath_append_singleton {Q : Type} (M : DRMinskyMachine Q) {q q' q'' : Q}
    {ts : List DROp} {t : DROp}
    (hp : HasControlPath M q ts q') (ht : M.trans q' t = some q'') :
    HasControlPath M q (ts ++ [t]) q'' := by
  induction ts generalizing q with
  | nil => subst hp; exact ⟨q'', ht, rfl⟩
  | cons t₀ ts ih =>
    obtain ⟨q₁, ht₀, hrest⟩ := hp
    exact ⟨q₁, ht₀, ih hrest⟩

/-- Pre-run block validity predicate (Section 4.2, p. 40:10):
nonempty blocks with `n_1 = 1`, all `n_i ≥ 1`, `nLast ≥ 1`, valid DFA control path
`M.init →* M.halt`, and `test1`/`test2` non-divisibility on every block. -/
def IsPreRunBlocks {Q : Type} (M : DRMinskyMachine Q)
    (blocks : List (DROp × ℕ)) (nLast : ℕ) : Prop :=
  ∃ t₁ rest, blocks = (t₁, 1) :: rest ∧
    0 < nLast ∧
    (∀ p ∈ rest, 0 < p.2) ∧
    HasControlPath M M.init (blocks.map Prod.fst) M.halt ∧
    (∀ p ∈ blocks, opTestOk p.1 p.2)

/-- A word `w` is a pre-run word of `M` (Section 4.2) iff it encodes valid pre-run blocks. -/
def IsPreRunWord {Q : Type} (M : DRMinskyMachine Q) (w : List DRSym) : Prop :=
  ∃ blocks nLast, w = encodeBlocks blocks nLast ∧ IsPreRunBlocks M blocks nLast

/-- Arithmetic consistency along adjacent blocks: `c(t_i) · n_i = d(t_i) · n_{i+1}`. -/
def ArithConsistent : List (DROp × ℕ) → ℕ → Prop
  | [], _ => True
  | [(t, n)], nLast => opC t * n = opD t * nLast
  | (t, n) :: (t', n') :: rest, nLast =>
      opC t * n = opD t * n' ∧ ArithConsistent ((t', n') :: rest) nLast

/-- `w` is a valid halting run word of `M` (handling `M.init = M.halt` with `[]`, `[DR23-E4]`). -/
def IsRunWord {Q : Type} (M : DRMinskyMachine Q) (w : List DRSym) : Prop :=
  ∃ steps vEnd, M.DRRunFrom M.init (0, 0) steps M.halt vEnd ∧ w = encodeRunWord steps vEnd

/-- Injectivity of `encodeBlocks`. -/
theorem encodeBlocks_injective {b₁ b₂ : List (DROp × ℕ)} {n₁ n₂ : ℕ}
    (h : encodeBlocks b₁ n₁ = encodeBlocks b₂ n₂) : b₁ = b₂ ∧ n₁ = n₂ := by
  have hrep : ∀ (k₁ k₂ : ℕ) (u₁ u₂ : List DRSym),
      (∀ s, u₁.head? = some s → s ≠ DRSym.a) →
      (∀ s, u₂.head? = some s → s ≠ DRSym.a) →
      List.replicate k₁ DRSym.a ++ u₁ = List.replicate k₂ DRSym.a ++ u₂ →
      k₁ = k₂ ∧ u₁ = u₂ := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ u₁ u₂ hu₁ _ heq
      cases k₂ with
      | zero => exact ⟨rfl, heq⟩
      | succ k₂ =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ] at heq
        exact absurd rfl (hu₁ DRSym.a (by rw [heq]; rfl))
    | succ k₁ ih =>
      intro k₂ u₁ u₂ hu₁ hu₂ heq
      cases k₂ with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ] at heq
        exact absurd rfl (hu₂ DRSym.a (by rw [← heq]; rfl))
      | succ k₂ =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
        obtain ⟨hk, hu⟩ := ih k₂ u₁ u₂ hu₁ hu₂ heq.2
        exact ⟨congrArg Nat.succ hk, hu⟩
  have hhead : ∀ (bs : List (DROp × ℕ)) (n : ℕ) (s : DRSym),
      (encodeBlocks bs n).head? = some s → s ≠ DRSym.a := by
    intro bs n s hs
    cases bs with
    | nil => simp [encodeBlocks] at hs; subst hs; intro h; cases h
    | cons p bs' => simp [encodeBlocks] at hs; subst hs; intro h; cases h
  induction b₁ generalizing b₂ with
  | nil =>
    cases b₂ with
    | nil =>
      simp only [encodeBlocks, List.flatMap_nil, List.nil_append, List.cons.injEq,
                 true_and] at h
      have hlen := congrArg List.length h
      simp at hlen
      exact ⟨rfl, hlen⟩
    | cons p b₂' => simp [encodeBlocks] at h
  | cons p₁ b₁' ih =>
    cases b₂ with
    | nil => simp [encodeBlocks] at h
    | cons p₂ b₂' =>
      simp only [encodeBlocks, List.flatMap_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨ht, htail⟩ := h
      injection ht with ht'
      have htail' : List.replicate p₁.2 DRSym.a ++ encodeBlocks b₁' n₁ =
          List.replicate p₂.2 DRSym.a ++ encodeBlocks b₂' n₂ := by
        simpa [encodeBlocks, List.append_assoc] using htail
      obtain ⟨hn, hrest⟩ := hrep p₁.2 p₂.2 _ _ (hhead b₁' n₁) (hhead b₂' n₂) htail'
      obtain ⟨hb, hnl⟩ := ih hrest
      exact ⟨by rw [Prod.ext ht' hn, hb], hnl⟩

/-- Fundamental equivalence: when `M.init ≠ M.halt`, `w` is a run word iff `w` is a pre-run
word whose block lengths satisfy `ArithConsistent`. -/
theorem isRunWord_iff_preRun_and_arith {Q : Type} (M : DRMinskyMachine Q)
    (hne : M.init ≠ M.halt) (w : List DRSym) :
    IsRunWord M w ↔
      ∃ blocks nLast, w = encodeBlocks blocks nLast ∧
        IsPreRunBlocks M blocks nLast ∧ ArithConsistent blocks nLast := by
  have hchainFwd : ∀ {q : Q} {v : ℕ × ℕ} {steps : List (DROp × (ℕ × ℕ))} {vEnd : ℕ × ℕ},
      M.DRRunFrom q v steps M.halt vEnd →
      steps ≠ [] →
      let blocks := steps.map (fun p => (p.1, nu p.2))
      (∃ t₁ rest, blocks = (t₁, nu v) :: rest) ∧
      (∀ p ∈ blocks, 0 < p.2) ∧
      HasControlPath M q (blocks.map Prod.fst) M.halt ∧
      (∀ p ∈ blocks, opTestOk p.1 p.2) ∧
      ArithConsistent blocks (nu vEnd) := by
    intro q v steps vEnd hrun
    induction steps generalizing q v with
    | nil => intro h; exact absurd rfl h
    | cons st rest' ih =>
      intro _
      rcases st with ⟨t₀, v₀⟩
      cases hrun with
      | @cons _ q₁ _ _ v₁ _ _ _ ht hv hrest =>
        have hop := (nu_opStep_iff v t₀ (nu v₁)).mpr ⟨v₁, hv, rfl⟩
        cases hrest with
        | nil =>
          refine ⟨⟨t₀, [], rfl⟩, ?_, ⟨M.halt, ht, rfl⟩, ?_, hop.2⟩
          · intro p hp; simp at hp; subst hp; exact nu_pos v
          · intro p hp; simp at hp; subst hp; exact hop.1
        | cons ht2 hv2 hrest2 =>
          obtain ⟨⟨t₂, restB, hbl⟩, hpos, hpath, htest, harith⟩ :=
            ih (DRMinskyMachine.DRRunFrom.cons ht2 hv2 hrest2) (List.cons_ne_nil _ _)
          refine ⟨⟨t₀, (t₂, nu v₁) :: restB, by simp [hbl]⟩, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact nu_pos v
            · exact hpos p hp'
          · exact ⟨q₁, ht, hpath⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hop.1
            · exact htest p hp'
          · exact ⟨hop.2, harith⟩
  have hchainBwd : ∀ {blocks : List (DROp × ℕ)} {nLast : ℕ} {q : Q} {v : ℕ × ℕ} {t₁ : DROp}
      {rest : List (DROp × ℕ)},
      blocks = (t₁, nu v) :: rest →
      HasControlPath M q (blocks.map Prod.fst) M.halt →
      (∀ p ∈ blocks, opTestOk p.1 p.2) →
      ArithConsistent blocks nLast →
      ∃ steps vEnd, M.DRRunFrom q v steps M.halt vEnd ∧
        steps ≠ [] ∧
        steps.map (fun p => (p.1, nu p.2)) = blocks ∧ nLast = nu vEnd := by
    intro blocks
    induction blocks with
    | nil => intro _ _ _ _ _ h; cases h
    | cons p restB ih =>
      intro nLast q v t₁ rest heq hpath htest harith
      injection heq with hp hr; subst hp; subst hr
      obtain ⟨q', ht, hpath'⟩ := hpath
      have htest₁ : opTestOk t₁ (nu v) := htest (t₁, nu v) List.mem_cons_self
      cases restB with
      | nil =>
        have hq' : q' = M.halt := hpath'
        subst hq'
        obtain ⟨v', hv, hnLast⟩ := (nu_opStep_iff v t₁ nLast).mp ⟨htest₁, harith⟩
        exact ⟨[(t₁, v)], v', DRMinskyMachine.DRRunFrom.cons ht hv (DRMinskyMachine.DRRunFrom.nil _ _),
          List.cons_ne_nil _ _, rfl, hnLast⟩
      | cons p₂ rest' =>
        rcases p₂ with ⟨t₂, n₂⟩
        obtain ⟨hstepEq, harith'⟩ := harith
        obtain ⟨v', hv, hn₂⟩ := (nu_opStep_iff v t₁ n₂).mp ⟨htest₁, hstepEq⟩
        subst hn₂
        obtain ⟨steps', vEnd, hrun', _, hmap', hnl⟩ := ih (q := q') (v := v') (t₁ := t₂)
          (rest := rest') rfl hpath'
          (fun p hp => htest p (List.mem_cons_of_mem _ hp)) harith'
        exact ⟨(t₁, v) :: steps', vEnd, DRMinskyMachine.DRRunFrom.cons ht hv hrun',
          List.cons_ne_nil _ _, by simp [hmap'], hnl⟩
  constructor
  · rintro ⟨steps, vEnd, hrun, rfl⟩
    have hneS : steps ≠ [] := by
      intro h; subst h; generalize hq : M.init = q at hrun; cases hrun; exact hne hq
    obtain ⟨⟨t₁, rest, hbl⟩, hpos, hpath, htest, harith⟩ := hchainFwd hrun hneS
    refine ⟨steps.map (fun p => (p.1, nu p.2)), nu vEnd, ?_, ?_, harith⟩
    · cases steps with | nil => exact absurd rfl hneS | cons _ _ => rfl
    · refine ⟨t₁, rest, by simpa [nu_zero] using hbl, nu_pos vEnd, ?_, hpath, htest⟩
      intro p hp; exact hpos p (by rw [hbl]; exact List.mem_cons_of_mem _ hp)
  · rintro ⟨blocks, nLast, rfl, ⟨t₁, rest, hbl, _, _, hpath, htest⟩, harith⟩
    obtain ⟨steps, vEnd, hrun, hneS, hmap, hnl⟩ := hchainBwd (v := (0, 0))
      (by simpa [nu_zero] using hbl) hpath htest harith
    refine ⟨steps, vEnd, hrun, ?_⟩
    cases steps with
    | nil => exact absurd rfl hneS
    | cons _ _ => unfold encodeRunWord; rw [hmap, hnl]

/-- States of the shared pre-run DFA `preRunDFA` (and of the 3-register CRA `simCRA`). -/
inductive PreRunState (Q : Type) : Type where
  -- Initial state before reading `t_1`.
  | init
  -- Just read `t_1`, awaiting the single `a` of `a^1`.
  | firstWaitA (t₁ : DROp) (q₂ : Q)
  -- Read `t_1 a`, awaiting `t_2` or `♯`.
  | firstDone (t₁ : DROp) (q₂ : Q)
  -- Read interior `t_i` (`i ≥ 2`), awaiting first `a` of `a^{n_i}`.
  | midWaitA (par : Bool) (tPrev tCurr : DROp) (qNext : Q)
  -- Inside interior block `a^{n_i}` (`n_i ≥ 1`), tracking `n_i mod 6`.
  | midReadA (par : Bool) (tPrev tCurr : DROp) (qNext : Q) (rem : Fin 6)
  -- Read `♯`, awaiting first `a` of final block `a^{n_p}`.
  | lastWaitA (par : Bool) (tPrev : DROp)
  -- Inside final block `a^{n_p}` (`n_p ≥ 1`): accepting state!
  | lastReadA (par : Bool) (tPrev : DROp)
  -- Rejecting sink state.
  | dead
  deriving DecidableEq, Repr

/-- Decidable `mod 6` divisibility check for `test1` (`n % 2 ≠ 0`) and `test2` (`n % 3 ≠ 0`). -/
def testRemOk (t : DROp) (r : Fin 6) : Bool :=
  match t with
  | .test1 => decide (r.val % 2 ≠ 0)
  | .test2 => decide (r.val % 3 ≠ 0)
  | _ => true

/-- `testRemOk t ⟨n % 6, _⟩ = true ↔ opTestOk t n`. -/
theorem testRemOk_iff (t : DROp) (n : ℕ) :
    testRemOk t ⟨n % 6, Nat.mod_lt n (by decide)⟩ = true ↔ opTestOk t n := by
  cases t <;> simp [testRemOk, opTestOk, Nat.dvd_iff_mod_eq_zero]

/-- Increment modulo 6 in `Fin 6`. -/
def incMod6 (r : Fin 6) : Fin 6 := ⟨(r.val + 1) % 6, Nat.mod_lt _ (by decide)⟩

/-- Deterministic transition function of `preRunDFA M`. -/
def preRunStep {Q : Type} [DecidableEq Q] (M : DRMinskyMachine Q)
    (s : PreRunState Q) (sym : DRSym) : PreRunState Q :=
  match s, sym with
  | .init, .op t₁ =>
      match M.trans M.init t₁ with
      | some q₂ => .firstWaitA t₁ q₂
      | none => .dead
  | .firstWaitA t₁ q₂, .a => .firstDone t₁ q₂
  | .firstDone t₁ q₂, .hash =>
      if q₂ = M.halt then .lastWaitA true t₁ else .dead
  | .firstDone t₁ q₂, .op t₂ =>
      match M.trans q₂ t₂ with
      | some q₃ => .midWaitA false t₁ t₂ q₃
      | none => .dead
  | .midWaitA par tPrev tCurr qNext, .a =>
      .midReadA par tPrev tCurr qNext ⟨1, by decide⟩
  | .midReadA par tPrev tCurr qNext rem, .a =>
      .midReadA par tPrev tCurr qNext (incMod6 rem)
  | .midReadA par _ tCurr qNext rem, .op tNext =>
      if testRemOk tCurr rem then
        match M.trans qNext tNext with
        | some qNext' => .midWaitA (!par) tCurr tNext qNext'
        | none => .dead
      else .dead
  | .midReadA par _ tCurr qNext rem, .hash =>
      if testRemOk tCurr rem && decide (qNext = M.halt) then .lastWaitA par tCurr else .dead
  | .lastWaitA par tPrev, .a => .lastReadA par tPrev
  | .lastReadA par tPrev, .a => .lastReadA par tPrev
  | _, _ => .dead

/-- Acceptance predicate of `preRunDFA M`: accepts iff in `lastReadA`. -/
def preRunAccept {Q : Type} : PreRunState Q → Bool
  | .lastReadA _ _ => true
  | _ => false

/-- Concrete `RS59DFA` recognizing exactly `IsPreRunWord M` (Section 4.2, p. 40:10). -/
def preRunDFA {Q : Type} [DecidableEq Q] (M : DRMinskyMachine Q) :
    RS59DFA (PreRunState Q) DRSym where
  start := .init
  step := preRunStep M
  accept := preRunAccept

/-- Running `preRunDFA` through `List.replicate n .a` inside `midReadA` advances `rem` by `n`. -/
theorem preRunDFA_evalFrom_midA {Q : Type} [DecidableEq Q] (M : DRMinskyMachine Q)
    (par : Bool) (tPrev tCurr : DROp) (qNext : Q) (r : Fin 6) (n : ℕ) :
    (preRunDFA M).evalFrom (.midReadA par tPrev tCurr qNext r) (List.replicate n .a) =
      .midReadA par tPrev tCurr qNext ⟨(r.val + n) % 6, Nat.mod_lt _ (by decide)⟩ := by
  induction n generalizing r with
  | zero =>
    simp only [List.replicate_zero, RS59DFA.evalFrom_nil, Nat.add_zero]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt r.isLt).symm
  | succ n ih =>
    rw [List.replicate_succ, RS59DFA.evalFrom_cons]
    change (preRunDFA M).evalFrom (.midReadA par tPrev tCurr qNext (incMod6 r))
      (List.replicate n .a) = _
    rw [ih (incMod6 r)]
    congr 1; apply Fin.ext; simp only [incMod6]; omega

/-- Running `preRunDFA` through `List.replicate n .a` inside `lastReadA` stays in `lastReadA`. -/
theorem preRunDFA_evalFrom_lastA {Q : Type} [DecidableEq Q] (M : DRMinskyMachine Q)
    (par : Bool) (tPrev : DROp) (n : ℕ) :
    (preRunDFA M).evalFrom (.lastReadA par tPrev) (List.replicate n .a) =
      .lastReadA par tPrev := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, RS59DFA.evalFrom_cons]; exact ih

/-- Forward execution of `preRunDFA` on any valid pre-run word reaches `lastReadA`. -/
theorem preRunDFA_eval_preRun {Q : Type} [DecidableEq Q] (M : DRMinskyMachine Q)
    {blocks : List (DROp × ℕ)} {nLast : ℕ} (h : IsPreRunBlocks M blocks nLast) :
    ∃ par tPrev, (preRunDFA M).eval (encodeBlocks blocks nLast) = .lastReadA par tPrev := by
  obtain ⟨t₁, rest, rfl, hlast, hpos, hpath, htest⟩ := h
  obtain ⟨q₂, ht₁, hpathRest⟩ := hpath
  have hfirst : (preRunDFA M).evalFrom .init [DRSym.op t₁, DRSym.a] = .firstDone t₁ q₂ := by
    simp [preRunDFA, RS59DFA.evalFrom, preRunStep, ht₁]
  have hloop : ∀ (par : Bool) (tPrev tCurr : DROp) (nCurr : ℕ) (qNext : Q) (bs : List (DROp × ℕ)),
      0 < nCurr →
      (∀ p ∈ bs, 0 < p.2) →
      HasControlPath M qNext (bs.map Prod.fst) M.halt →
      opTestOk tCurr nCurr →
      (∀ p ∈ bs, opTestOk p.1 p.2) →
      ∃ par' tLast,
        (preRunDFA M).evalFrom (.midWaitA (!par) tPrev tCurr qNext)
          (List.replicate nCurr .a ++
            bs.flatMap (fun p => DRSym.op p.1 :: List.replicate p.2 .a) ++
            (DRSym.hash :: List.replicate nLast .a)) = .lastReadA par' tLast := by
    intro par tPrev tCurr nCurr qNext bs
    induction bs generalizing par tPrev tCurr nCurr qNext with
    | nil =>
      intro hnPos _ hpathNext htestCurr _
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnPos)
      have hok : testRemOk tCurr ⟨(1 + m) % 6, Nat.mod_lt _ (by decide)⟩ = true := by
        rw [Nat.add_comm 1 m]; exact (testRemOk_iff tCurr (m + 1)).mpr htestCurr
      have hqHalt : qNext = M.halt := hpathNext
      simp only [List.flatMap_nil, List.append_nil, List.replicate_succ, List.cons_append,
                 RS59DFA.evalFrom_cons]
      have hs1 : (preRunDFA M).step (.midWaitA (!par) tPrev tCurr qNext) .a =
          .midReadA (!par) tPrev tCurr qNext ⟨1, by decide⟩ := rfl
      rw [hs1, RS59DFA.evalFrom_append, preRunDFA_evalFrom_midA, RS59DFA.evalFrom_cons]
      have hstepH : (preRunDFA M).step
          (.midReadA (!par) tPrev tCurr qNext ⟨(1 + m) % 6, Nat.mod_lt _ (by decide)⟩) .hash =
          .lastWaitA (!par) tCurr := by
        simp [preRunDFA, preRunStep, hok, hqHalt]
      rw [hstepH]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlast)
      rw [List.replicate_succ, RS59DFA.evalFrom_cons]
      exact ⟨!par, tCurr, preRunDFA_evalFrom_lastA M (!par) tCurr k⟩
    | cons p₂ bs'' ih =>
      rcases p₂ with ⟨t₂, n₂⟩
      intro hnPos hposB hpathNext htestCurr htestB
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnPos)
      have hok : testRemOk tCurr ⟨(1 + m) % 6, Nat.mod_lt _ (by decide)⟩ = true := by
        rw [Nat.add_comm 1 m]; exact (testRemOk_iff tCurr (m + 1)).mpr htestCurr
      obtain ⟨qNext', ht₂, hpath''⟩ := hpathNext
      simp only [List.flatMap_cons, List.append_assoc, List.replicate_succ, List.cons_append,
                 RS59DFA.evalFrom_cons]
      have hs1 : (preRunDFA M).step (.midWaitA (!par) tPrev tCurr qNext) .a =
          .midReadA (!par) tPrev tCurr qNext ⟨1, by decide⟩ := rfl
      rw [hs1, RS59DFA.evalFrom_append, preRunDFA_evalFrom_midA, RS59DFA.evalFrom_cons]
      have hstepOp : (preRunDFA M).step
          (.midReadA (!par) tPrev tCurr qNext ⟨(1 + m) % 6, Nat.mod_lt _ (by decide)⟩) (.op t₂) =
          .midWaitA (!(!par)) tCurr t₂ qNext' := by
        simp [preRunDFA, preRunStep, hok, ht₂]
      rw [hstepOp]
      simpa [List.append_assoc] using ih (!par) tCurr t₂ n₂ qNext'
        (hposB (t₂, n₂) List.mem_cons_self)
        (fun x hx => hposB x (List.mem_cons_of_mem _ hx))
        hpath''
        (htestB (t₂, n₂) List.mem_cons_self)
        (fun x hx => htestB x (List.mem_cons_of_mem _ hx))
  unfold RS59DFA.eval encodeBlocks
  simp only [List.flatMap_cons, List.replicate_one, List.cons_append, List.nil_append]
  have hpref : (preRunDFA M).evalFrom (preRunDFA M).start
      (DRSym.op t₁ :: DRSym.a :: (rest.flatMap (fun p => DRSym.op p.1 :: List.replicate p.2 .a) ++
        (DRSym.hash :: List.replicate nLast .a))) =
      (preRunDFA M).evalFrom (.firstDone t₁ q₂)
        (rest.flatMap (fun p => DRSym.op p.1 :: List.replicate p.2 .a) ++
          (DRSym.hash :: List.replicate nLast .a)) := by
    simp only [RS59DFA.evalFrom_cons, preRunDFA, preRunStep, ht₁]
  rw [hpref]
  cases rest with
  | nil =>
    have hq2 : q₂ = M.halt := hpathRest
    simp only [List.flatMap_nil, List.nil_append, RS59DFA.evalFrom_cons]
    have hstepH : (preRunDFA M).step (.firstDone t₁ q₂) .hash = .lastWaitA true t₁ := by
      simp [preRunDFA, preRunStep, hq2]
    rw [hstepH]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlast)
    rw [List.replicate_succ, RS59DFA.evalFrom_cons]
    exact ⟨true, t₁, preRunDFA_evalFrom_lastA M true t₁ k⟩
  | cons p₂ rest' =>
    rcases p₂ with ⟨t₂, n₂⟩
    obtain ⟨q₃, ht₂, hpath3⟩ := hpathRest
    simp only [List.flatMap_cons, List.cons_append, RS59DFA.evalFrom_cons]
    have hstepOp : (preRunDFA M).step (.firstDone t₁ q₂) (.op t₂) =
        .midWaitA false t₁ t₂ q₃ := by
      simp [preRunDFA, preRunStep, ht₂]
    rw [hstepOp]
    simpa [List.append_assoc] using hloop true t₁ t₂ n₂ q₃ rest'
      (hpos (t₂, n₂) List.mem_cons_self)
      (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
      hpath3
      (htest (t₂, n₂) (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun x hx => htest x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))

/-- Exact characterization of `preRunDFA M` acceptance: `(preRunDFA M).accepts w ↔ IsPreRunWord M w`
(Section 4.2, p. 40:10). -/
theorem preRunDFA_accepts_iff {Q : Type} [DecidableEq Q] (M : DRMinskyMachine Q)
    (w : List DRSym) :
    (preRunDFA M).accepts w ↔ IsPreRunWord M w := by
  have hinv : ∀ u : List DRSym,
      match (preRunDFA M).eval u with
      | .init => u = []
      | .firstWaitA t₁ q₂ => u = [.op t₁] ∧ M.trans M.init t₁ = some q₂
      | .firstDone t₁ q₂ => u = [.op t₁, .a] ∧ M.trans M.init t₁ = some q₂
      | .midWaitA _ _ tCurr qNext =>
          ∃ t₁ rest,
            (∀ p ∈ rest, 0 < p.2) ∧
            HasControlPath M M.init (((t₁, 1) :: rest).map Prod.fst ++ [tCurr]) qNext ∧
            (∀ p ∈ (t₁, 1) :: rest, opTestOk p.1 p.2) ∧
            u = ((t₁, 1) :: rest).flatMap (fun p => .op p.1 :: List.replicate p.2 .a) ++ [.op tCurr]
      | .midReadA _ _ tCurr qNext rem =>
          ∃ t₁ rest nCur,
            (∀ p ∈ rest, 0 < p.2) ∧ 0 < nCur ∧ rem.val = nCur % 6 ∧
            HasControlPath M M.init (((t₁, 1) :: rest).map Prod.fst ++ [tCurr]) qNext ∧
            (∀ p ∈ (t₁, 1) :: rest, opTestOk p.1 p.2) ∧
            u = ((t₁, 1) :: rest).flatMap (fun p => .op p.1 :: List.replicate p.2 .a) ++
                (.op tCurr :: List.replicate nCur .a)
      | .lastWaitA _ _ =>
          ∃ t₁ rest,
            (∀ p ∈ rest, 0 < p.2) ∧
            HasControlPath M M.init (((t₁, 1) :: rest).map Prod.fst) M.halt ∧
            (∀ p ∈ (t₁, 1) :: rest, opTestOk p.1 p.2) ∧
            u = ((t₁, 1) :: rest).flatMap (fun p => .op p.1 :: List.replicate p.2 .a) ++ [.hash]
      | .lastReadA _ _ => IsPreRunWord M u
      | .dead => True := by
    intro u
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u sym ih =>
      have hstep : (preRunDFA M).eval (u ++ [sym]) = preRunStep M ((preRunDFA M).eval u) sym := by
        simp [RS59DFA.eval_append, RS59DFA.evalFrom, preRunDFA]
      rw [hstep]
      cases hs : (preRunDFA M).eval u <;> rw [hs] at ih <;> cases sym <;>
        dsimp only [preRunStep] <;> try trivial
      · rename_i t₁
        cases ht : M.trans M.init t₁ with
        | none => trivial
        | some q₂ => subst ih; exact ⟨rfl, ht⟩
      · obtain ⟨rfl, ht⟩ := ih; exact ⟨rfl, ht⟩
      · rename_i t₁ q₂ t₂
        obtain ⟨rfl, ht₁⟩ := ih
        cases ht₂ : M.trans q₂ t₂ with
        | none => trivial
        | some q₃ =>
          refine ⟨t₁, [], by simp, ⟨q₂, ht₁, ⟨q₃, ht₂, rfl⟩⟩, ?_, by simp⟩
          intro p hp; simp at hp; subst hp
          exact ⟨fun _ h => by omega, fun _ h => by omega⟩
      · rename_i t₁ q₂
        obtain ⟨rfl, ht₁⟩ := ih
        by_cases hq : q₂ = M.halt
        · simp only [hq, ↓reduceIte]
          refine ⟨t₁, [], by simp, ⟨M.halt, hq ▸ ht₁, rfl⟩, ?_, by simp⟩
          intro p hp; simp at hp; subst hp
          exact ⟨fun _ h => by omega, fun _ h => by omega⟩
        · simp [hq]
      · obtain ⟨t₁, rest, hpos, hpath, htest, rfl⟩ := ih
        refine ⟨t₁, rest, 1, hpos, Nat.one_pos, rfl, hpath, htest, by simp [List.append_assoc]⟩
      · rename_i par tPrev tCurr qNext rem tNext
        obtain ⟨t₁, rest, nCur, hpos, hnPos, hrem, hpath, htest, rfl⟩ := ih
        by_cases hok : testRemOk tCurr rem = true
        · simp only [hok, ↓reduceIte]
          cases htN : M.trans qNext tNext with
          | none => trivial
          | some qNext' =>
            have hok' : opTestOk tCurr nCur := by
              have hfin : rem = ⟨nCur % 6, Nat.mod_lt nCur (by decide)⟩ := Fin.ext hrem
              rw [hfin] at hok; exact (testRemOk_iff tCurr nCur).mp hok
            refine ⟨t₁, rest ++ [(tCurr, nCur)], ?_, ?_, ?_, ?_⟩
            · intro p hp; rcases List.mem_append.mp hp with hp | hp
              · exact hpos p hp
              · simp at hp; subst hp; exact hnPos
            · have hmap : (((t₁, 1) :: (rest ++ [(tCurr, nCur)])).map Prod.fst) =
                  ((t₁, 1) :: rest).map Prod.fst ++ [tCurr] := by simp [List.map_append]
              rw [hmap]; exact hasControlPath_append_singleton M hpath htN
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact htest _ List.mem_cons_self
              · rcases List.mem_append.mp hp' with hp' | hp'
                · exact htest p (List.mem_cons_of_mem _ hp')
                · simp at hp'; subst hp'; exact hok'
            · simp [List.flatMap_append, List.append_assoc]
        · simp [hok]
      · rename_i par tPrev tCurr qNext rem
        obtain ⟨t₁, rest, nCur, hpos, hnPos, hrem, hpath, htest, rfl⟩ := ih
        refine ⟨t₁, rest, nCur + 1, hpos, by omega, ?_, hpath, htest, ?_⟩
        · simp only [incMod6, hrem]; omega
        · simp [List.replicate_succ', List.append_assoc]
      · rename_i par tPrev tCurr qNext rem
        obtain ⟨t₁, rest, nCur, hpos, hnPos, hrem, hpath, htest, rfl⟩ := ih
        by_cases hcond : (testRemOk tCurr rem && decide (qNext = M.halt)) = true
        · simp only [hcond, ↓reduceIte]
          have hok : testRemOk tCurr rem = true := (Bool.and_eq_true _ _).mp hcond |>.1
          have hqH : qNext = M.halt := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond |>.2)
          have hok' : opTestOk tCurr nCur := by
            have hfin : rem = ⟨nCur % 6, Nat.mod_lt nCur (by decide)⟩ := Fin.ext hrem
            rw [hfin] at hok; exact (testRemOk_iff tCurr nCur).mp hok
          refine ⟨t₁, rest ++ [(tCurr, nCur)], ?_, ?_, ?_, ?_⟩
          · intro p hp; rcases List.mem_append.mp hp with hp | hp
            · exact hpos p hp
            · simp at hp; subst hp; exact hnPos
          · have hmap : (((t₁, 1) :: (rest ++ [(tCurr, nCur)])).map Prod.fst) =
                ((t₁, 1) :: rest).map Prod.fst ++ [tCurr] := by simp [List.map_append]
            rw [hmap, ← hqH]; exact hpath
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact htest _ List.mem_cons_self
            · rcases List.mem_append.mp hp' with hp' | hp'
              · exact htest p (List.mem_cons_of_mem _ hp')
              · simp at hp'; subst hp'; exact hok'
          · simp [List.flatMap_append, List.append_assoc]
        · simp [hcond]
      · obtain ⟨t₁, rest, hpos, hpath, htest, rfl⟩ := ih
        exact ⟨(t₁, 1) :: rest, 1, by simp [encodeBlocks, List.append_assoc],
          ⟨t₁, rest, rfl, Nat.one_pos, hpos, hpath, htest⟩⟩
      · obtain ⟨blocks, nLast, rfl, ⟨t₁, rest, rfl, hlast, hpos, hpath, htest⟩⟩ := ih
        exact ⟨(t₁, 1) :: rest, nLast + 1,
          by simp [encodeBlocks, List.replicate_succ', List.append_assoc],
          ⟨t₁, rest, rfl, by omega, hpos, hpath, htest⟩⟩
  constructor
  · intro hacc
    unfold RS59DFA.accepts at hacc
    have hw := hinv w
    cases hs : (preRunDFA M).eval w <;> rw [hs] at hacc hw
    all_goals first | exact hw | (simp [preRunDFA, preRunAccept] at hacc)
  · rintro ⟨blocks, nLast, rfl, hpre⟩
    obtain ⟨par, tPrev, heval⟩ := preRunDFA_eval_preRun M hpre
    unfold RS59DFA.accepts; rw [heval]; rfl

/-! ## Section 3: 3-Register Semifield Updates and `simCRA` Construction (Section 4.3) -/

/-- Construct a 3-register valuation `(x, y, z)` in `Fin 3 → K`. -/
def sfVec3 {K : Type} (x y z : K) : Fin 3 → K
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

/-- Parity-indexed 3-register valuation: `(act, oth, z)` when `par = true`, `(oth, act, z)`
when `par = false`. -/
def parVec3 {K : Type} (par : Bool) (act oth z : K) : Fin 3 → K :=
  if par then sfVec3 act oth z else sfVec3 oth act z

/-- Diagonal 3-register `α`-power update `r_i ← α^{e_i} ⊗ r_i` over `F`. -/
def sfDiag3 {K : Type} (F : OrderedPeakSemifield K) (ex ey ez : ℤ) : Fin 3 → RegUpdate K 3 :=
  fun i => RegUpdate.scale F.toCRASemiring i
    (match i with
     | ⟨0, _⟩ => F.zpow F.alpha ex
     | ⟨1, _⟩ => F.zpow F.alpha ey
     | ⟨2, _⟩ => F.zpow F.alpha ez)

/-- Parity-indexed diagonal update scaling the active register by `α^{eAct}`, the other register
by `α^{eOth}`, and `z` by `α^{eZ}`. -/
def sfParDiag3 {K : Type} (F : OrderedPeakSemifield K) (par : Bool)
    (eAct eOth eZ : ℤ) : Fin 3 → RegUpdate K 3 :=
  if par then sfDiag3 F eAct eOth eZ else sfDiag3 F eOth eAct eZ

/-- Copyless merge `x ← 1, y ← 1 ⊗ y, z ← φ(x, z)` over `F`. -/
def sfMergeXZ {K : Type} (F : OrderedPeakSemifield K) : Fin 3 → RegUpdate K 3
  | ⟨0, _⟩ => .reset F.one
  | ⟨1, _⟩ => RegUpdate.scale F.toCRASemiring 1 F.one
  | ⟨2, _⟩ => RegUpdate.comb2 F.toCRASemiring 0 2 F.phiC F.phiD

/-- Copyless merge `x ← 1 ⊗ x, y ← 1, z ← φ(y, z)` over `F`. -/
def sfMergeYZ {K : Type} (F : OrderedPeakSemifield K) : Fin 3 → RegUpdate K 3
  | ⟨0, _⟩ => RegUpdate.scale F.toCRASemiring 0 F.one
  | ⟨1, _⟩ => .reset F.one
  | ⟨2, _⟩ => RegUpdate.comb2 F.toCRASemiring 1 2 F.phiC F.phiD

/-- `sfMergeXZ F` is strictly copyless. -/
theorem isCopyless_sfMergeXZ {K : Type} (F : OrderedPeakSemifield K) :
    IsCopyless F.toCRASemiring (sfMergeXZ F) := by
  intro j i₁ i₂ h1 h2
  fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp [sfMergeXZ, RegUpdate.usesReg, RegUpdate.scale, RegUpdate.comb2] at h1 h2 ⊢

/-- `sfMergeYZ F` is strictly copyless. -/
theorem isCopyless_sfMergeYZ {K : Type} (F : OrderedPeakSemifield K) :
    IsCopyless F.toCRASemiring (sfMergeYZ F) := by
  intro j i₁ i₂ h1 h2
  fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp [sfMergeYZ, RegUpdate.usesReg, RegUpdate.scale, RegUpdate.comb2] at h1 h2 ⊢

/-- Evaluation of `sfDiag3 F ex ey ez` on `sfVec3 x y z`. -/
theorem eval_sfDiag3 {K : Type} (F : OrderedPeakSemifield K) (ex ey ez : ℤ) (x y z : K) :
    (fun i : Fin 3 => evalRegUpdate F.toCRASemiring (sfDiag3 F ex ey ez i) (sfVec3 x y z)) =
      sfVec3 (F.mul (F.zpow F.alpha ex) x)
             (F.mul (F.zpow F.alpha ey) y)
             (F.mul (F.zpow F.alpha ez) z) := by
  funext i
  fin_cases i <;> (simp only [sfDiag3]; rw [evalRegUpdate_scale]; rfl)

/-- Evaluation of `sfParDiag3 F par eAct eOth eZ` on `parVec3 par act oth z`. -/
theorem eval_sfParDiag3 {K : Type} (F : OrderedPeakSemifield K) (par : Bool)
    (eAct eOth eZ : ℤ) (act oth z : K) :
    (fun i : Fin 3 => evalRegUpdate F.toCRASemiring (sfParDiag3 F par eAct eOth eZ i)
      (parVec3 par act oth z)) =
      parVec3 par (F.mul (F.zpow F.alpha eAct) act)
                  (F.mul (F.zpow F.alpha eOth) oth)
                  (F.mul (F.zpow F.alpha eZ) z) := by
  cases par
  · simpa [sfParDiag3, parVec3] using eval_sfDiag3 F eOth eAct eZ oth act z
  · simpa [sfParDiag3, parVec3] using eval_sfDiag3 F eAct eOth eZ act oth z

/-- Evaluation of `sfMergeXZ F` on `sfVec3 x y z`. -/
theorem eval_sfMergeXZ {K : Type} (F : OrderedPeakSemifield K) (x y z : K) :
    (fun i : Fin 3 => evalRegUpdate F.toCRASemiring (sfMergeXZ F i) (sfVec3 x y z)) =
      sfVec3 F.one y (F.phi x z) := by
  funext i
  fin_cases i
  · rfl
  · simp only [sfMergeXZ]; rw [evalRegUpdate_scale]; exact F.one_mul y
  · simp [sfMergeXZ, evalRegUpdate, RegUpdate.comb2, sfVec3,
          OrderedPeakSemifield.phi, F.zero_mul, F.zero_add, F.add_zero]

/-- Evaluation of `sfMergeYZ F` on `sfVec3 x y z`. -/
theorem eval_sfMergeYZ {K : Type} (F : OrderedPeakSemifield K) (x y z : K) :
    (fun i : Fin 3 => evalRegUpdate F.toCRASemiring (sfMergeYZ F i) (sfVec3 x y z)) =
      sfVec3 x F.one (F.phi y z) := by
  funext i
  fin_cases i
  · simp only [sfMergeYZ]; rw [evalRegUpdate_scale]; exact F.one_mul x
  · rfl
  · simp [sfMergeYZ, evalRegUpdate, RegUpdate.comb2, sfVec3,
          OrderedPeakSemifield.phi, F.zero_mul, F.zero_add, F.add_zero]

/-- Evaluation of parity-indexed merge (merges `oth` into `z` and resets `oth` to `1`). -/
theorem eval_sfParMerge {K : Type} (F : OrderedPeakSemifield K) (par : Bool) (act oth z : K) :
    (fun i : Fin 3 => evalRegUpdate F.toCRASemiring
      ((if par then sfMergeYZ F else sfMergeXZ F) i) (parVec3 par act oth z)) =
      parVec3 par act F.one (F.phi oth z) := by
  cases par
  · simpa [parVec3] using eval_sfMergeXZ F oth act z
  · simpa [parVec3] using eval_sfMergeYZ F act oth z

/-- Output function `φ(x, z)` when `par = true`, `φ(y, z)` when `par = false`. -/
def sfParOut {K : Type} (F : OrderedPeakSemifield K) (par : Bool) : OutputFn K 3 :=
  if par then
    .linear (fun j => match j with | ⟨0, _⟩ => F.phiC | ⟨1, _⟩ => F.zero | ⟨2, _⟩ => F.phiD)
  else
    .linear (fun j => match j with | ⟨0, _⟩ => F.zero | ⟨1, _⟩ => F.phiC | ⟨2, _⟩ => F.phiD)

/-- Evaluating `sfParOut F par` on `parVec3 par act oth z` yields `F.phi act z`. -/
theorem evalOutput_sfParOut {K : Type} (F : OrderedPeakSemifield K) (par : Bool)
    (act oth z : K) :
    evalOutput F.toCRASemiring (sfParOut F par) (parVec3 par act oth z) = F.phi act z := by
  cases par <;> simp [sfParOut, parVec3, sfVec3, evalOutput,
                      OrderedPeakSemifield.phi, F.zero_mul, F.zero_add, F.add_zero]

/-- Per-transition 3-register update function of `simCRANonTriv F M` (Section 4.3, triggering the
merge of the finishing register into `z` on the separator `t_{i+1}`). -/
def simTransUpd {K Q : Type} (F : OrderedPeakSemifield K)
    (s : PreRunState Q) (sym : DRSym) : Fin 3 → RegUpdate K 3 :=
  match s, sym with
  | .firstWaitA t₁ _, .a =>
      sfDiag3 F (opC t₁ : ℤ) 0 (-(opC t₁ : ℤ))
  | .midWaitA par tPrev tCurr _, .a =>
      sfParDiag3 F par (opC tCurr : ℤ) (-(opD tPrev : ℤ) - (opC tCurr : ℤ))
        (-(opC tCurr : ℤ) + (opD tPrev : ℤ))
  | .midReadA par tPrev tCurr _ _, .a =>
      sfParDiag3 F par (opC tCurr : ℤ) (-(opD tPrev : ℤ) - (opC tCurr : ℤ))
        (-(opC tCurr : ℤ) + (opD tPrev : ℤ))
  | .midReadA par _ _ _ _, .op _ =>
      if par then sfMergeYZ F else sfMergeXZ F
  | .midReadA par _ _ _ _, .hash =>
      if par then sfMergeYZ F else sfMergeXZ F
  | .lastWaitA par tPrev, .a =>
      sfParDiag3 F par (-(opD tPrev : ℤ)) 0 (opD tPrev : ℤ)
  | .lastReadA par tPrev, .a =>
      sfParDiag3 F par (-(opD tPrev : ℤ)) 0 (opD tPrev : ℤ)
  | _, _ => sfDiag3 F 0 0 0

/-- Every transition update of `simTransUpd` is strictly copyless. -/
theorem isCopyless_simTransUpd {K Q : Type} (F : OrderedPeakSemifield K)
    (s : PreRunState Q) (sym : DRSym) :
    IsCopyless F.toCRASemiring (simTransUpd F s sym) := by
  cases s with
  | init | firstDone _ _ | dead => exact isCopyless_diag _ _
  | firstWaitA t₁ q₂ => cases sym <;> exact isCopyless_diag _ _
  | midWaitA par tPrev tCurr qNext =>
    cases sym <;> first | exact isCopyless_diag _ _ | (cases par <;> exact isCopyless_diag _ _)
  | midReadA par tPrev tCurr qNext rem =>
    cases sym with
    | a => cases par <;> exact isCopyless_diag _ _
    | op _ =>
      cases par
      · exact isCopyless_sfMergeXZ F
      · exact isCopyless_sfMergeYZ F
    | hash =>
      cases par
      · exact isCopyless_sfMergeXZ F
      · exact isCopyless_sfMergeYZ F
  | lastWaitA par tPrev =>
    cases sym <;> first | exact isCopyless_diag _ _ | (cases par <;> exact isCopyless_diag _ _)
  | lastReadA par tPrev =>
    cases sym <;> first | exact isCopyless_diag _ _ | (cases par <;> exact isCopyless_diag _ _)

/-- Per-state output function of `simCRANonTriv F M`: `φ(active, z)` on `lastReadA`, and
strict-below-`1` sentinel `F.rejectVal` on all non-pre-run states. -/
def simOutFn {K Q : Type} (F : OrderedPeakSemifield K) : PreRunState Q → OutputFn K 3
  | .lastReadA par _ => sfParOut F par
  | _ => .const F.rejectVal

/-- The 3-register copyless linear CRA simulating a non-trivial (`init ≠ halt`) Minsky machine
`M` over any `OrderedPeakSemifield K` (Section 4.3, Theorem 8). -/
def simCRANonTriv {K Q : Type} [DecidableEq Q] (F : OrderedPeakSemifield K)
    (M : DRMinskyMachine Q) : CopylessLinearCRA F.toCRASemiring (PreRunState Q) DRSym 3 where
  start := .init
  step := preRunStep M
  initRegs _ := F.one
  transUpd := simTransUpd F
  copyless := isCopyless_simTransUpd F
  outFn := simOutFn F

/-- Complete 3-register copyless linear CRA simulating any `DRMinskyMachine Q`, handling both
`M.init ≠ M.halt` (`simCRANonTriv`) and the `M.init = M.halt` (`p = 1`) immediate-halt boundary. -/
def simCRA {K Q : Type} [DecidableEq Q] (F : OrderedPeakSemifield K)
    (M : DRMinskyMachine Q) : CopylessLinearCRA F.toCRASemiring (PreRunState Q) DRSym 3 :=
  if M.init = M.halt then
    { start := .init
      step := fun _ _ => .dead
      initRegs := fun _ => F.one
      transUpd := fun _ _ => sfDiag3 F 0 0 0
      copyless := fun _ _ => isCopyless_diag _ _
      outFn := fun s => match s with | .init => .const F.one | _ => .const F.rejectVal }
  else
    simCRANonTriv F M

end PNP.DaviaudR23
