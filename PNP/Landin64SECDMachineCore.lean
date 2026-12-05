/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Landin (1964) SECD Abstract Machine Core: Syntax, Closures, Bytecode, and Transitions

This module formalizes the syntactic and operational foundation of P. J. Landin's SECD abstract
machine from *"The Mechanical Evaluation of Expressions"*, *The Computer Journal* **6**(4):308–320
(January 1964), `doi:10.1093/comjnl/6.4.308`.

## Contents

1. **Applicative Expression Language (`AE`):**
   - De Bruijn indexed functional expressions with variables (`var k`), natural-number literals
     (`nat n`), primitive arithmetic (`add`, `sub`), zero-branching (`ifZero`), `λ`-abstraction
     (`lam`), function application (`app`), call-by-value `let`-binding (`letIn`), and explicit
     recursive closure construction (`fix`, representing Landin's circular environment / `Y`
     combinator for recursive functions).
   - Well-scopedness predicate `AE.WellScoped d e` (all free de Bruijn variables `< d`) and
     closedness (`AE.Closed e := AE.WellScoped 0 e`).
2. **SECD Bytecode & Lexical Closures (`Instr`, `Val`, `Env`):**
   - Concrete SECD instruction set (`ACCESS`, `CONST`, `CLOSURE`, `FIXCLOS`, `APPLY`, `TAILAPPLY`,
     `RETURN`, `ADD`, `SUB`, `BRANCH`).
   - Mutually inductive values `Val` (`vNat n`, `vClos code env`, `vRecClos code env`) pairing
     compiled code sequences with their definition-time lexical environments `Env := List Val`,
     together with structural value size (`Val.size`, `Env.size`) and decidable equality.
3. **SECD Machine State `(S, E, C, D)` & Deterministic Transition Relation (`secdStep`):**
   - Concrete Dump frames `DumpFrame` saving `(S, E, C)` triples, full machine states
     `SECDState := (S, E, C, D)`, and the deterministic single-step transition function
     `secdStep : SECDState → Option SECDState`.
   - Single-step relation `SECDStep`, step-indexed multi-step closure `SECDStepN`, reflexive-
     transitive closure `SECDStepStar`, maximum Dump-depth tracker `SECDStepMaxDump`, and bounded
     computable evaluator `secdRun` for kernel-checked execution traces.
4. **Standard and Tail-Call Optimizing Compilers (`compile`, `compileTail`):**
   - Standard applicative-order compiler `compile : AE → List Instr` emitting `APPLY` for calls.
   - Tail-call optimizing compiler `compileTail : AE → List Instr` emitting `TAILAPPLY` in tail
     positions (while reusing `compile` for non-tail subexpressions), plus a Dump-depth-bounded
     computable runner `secdRunWithMaxDump` for concrete verification.

## Prior Art & Design Notes

- P. J. Landin (1964) originally phrased the SECD control list `C` directly over named applicative
  expressions (using `ap` markers on `C`) and represented recursive definitions via circular
  environments. Following Plotkin (1975) call-by-value `λ_v`, Leroy's ZINC/CAM lineage, Danvy's
  functional correspondence between evaluators and abstract machines, and standard Coq/Isabelle/Lean
  SECD mechanizations, this module uses de Bruijn indices and compiled bytecode lists `List Instr`
  with an explicit self-referential closure constructor `vRecClos` for `fix` — keeping the state
  space purely inductive and kernel-computable while preserving the exact `(S, E, C, D)` machine
  architecture and lexical closure semantics.
-/

namespace PNP.Landin64SECDMachineCore

/-! ## Section 1: Applicative Expression Language (`AE`) -/

/-- Applicative Expressions (`AE`) in de Bruijn representation, modeling Landin's (1964)
applicative expression language with natural-number primitives, zero-branching, `λ`-abstraction,
application, `let`-binding, and recursive functions (`fix`). -/
inductive AE : Type where
  -- De Bruijn variable index `k` (`0` refers to the innermost binder).
  | var (k : Nat) : AE
  -- Natural-number literal.
  | nat (n : Nat) : AE
  -- Addition of two applicative expressions.
  | add (e₁ e₂ : AE) : AE
  -- Truncating subtraction (`Nat.sub`) of two applicative expressions.
  | sub (e₁ e₂ : AE) : AE
  -- Conditional branching on zero: if `c` evaluates to `0`, run `t`; otherwise run `f`.
  | ifZero (c t f : AE) : AE
  -- Function abstraction binding de Bruijn index `0` in `body`.
  | lam (body : AE) : AE
  -- Function application of `fn` to `arg`.
  | app (fn arg : AE) : AE
  -- Call-by-value `let`-binding: evaluate `rhs`, bind it at index `0`, and evaluate `body`.
  | letIn (rhs body : AE) : AE
  -- Recursive function abstraction `fix (λ f. λ x. body)`: index `0` is argument `x`,
  -- index `1` is the recursive function `f` itself.
  | fix (body : AE) : AE
  deriving DecidableEq, Repr

/-- Structural size of an applicative expression `AE`. -/
def AE.size : AE → Nat
  | .var _ => 1
  | .nat _ => 1
  | .add e₁ e₂ => 1 + e₁.size + e₂.size
  | .sub e₁ e₂ => 1 + e₁.size + e₂.size
  | .ifZero c t f => 1 + c.size + t.size + f.size
  | .lam body => 1 + body.size
  | .app fn arg => 1 + fn.size + arg.size
  | .letIn rhs body => 1 + rhs.size + body.size
  | .fix body => 1 + body.size

/-- Every applicative expression has strictly positive structural size. -/
theorem AE.size_pos (e : AE) : 0 < e.size := by
  cases e <;> simp [AE.size] <;> omega

/-- Well-scopedness predicate: every free de Bruijn variable in `e` is strictly below `d`. -/
def AE.WellScoped : Nat → AE → Prop
  | d, .var k => k < d
  | _, .nat _ => True
  | d, .add e₁ e₂ => e₁.WellScoped d ∧ e₂.WellScoped d
  | d, .sub e₁ e₂ => e₁.WellScoped d ∧ e₂.WellScoped d
  | d, .ifZero c t f => c.WellScoped d ∧ t.WellScoped d ∧ f.WellScoped d
  | d, .lam body => body.WellScoped (d + 1)
  | d, .app fn arg => fn.WellScoped d ∧ arg.WellScoped d
  | d, .letIn rhs body => rhs.WellScoped d ∧ body.WellScoped (d + 1)
  | d, .fix body => body.WellScoped (d + 2)

/-- An applicative expression is closed when it has no free variables (`WellScoped 0`). -/
def AE.Closed (e : AE) : Prop :=
  e.WellScoped 0

/-- Monotonicity of `AE.WellScoped` under weakening of the scope depth `d ≤ d'`. -/
theorem AE.WellScoped.mono {d d' : Nat} (hd : d ≤ d') {e : AE}
    (h : e.WellScoped d) : e.WellScoped d' := by
  induction e generalizing d d' with
  | var k => exact Nat.lt_of_lt_of_le h hd
  | nat _ => trivial
  | add e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ hd h.1, ih₂ hd h.2⟩
  | sub e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ hd h.1, ih₂ hd h.2⟩
  | ifZero c t f ihc iht ihf => exact ⟨ihc hd h.1, iht hd h.2.1, ihf hd h.2.2⟩
  | lam body ih => exact ih (Nat.add_le_add_right hd 1) h
  | app fn arg ihf iha => exact ⟨ihf hd h.1, iha hd h.2⟩
  | letIn rhs body ihr ihb => exact ⟨ihr hd h.1, ihb (Nat.add_le_add_right hd 1) h.2⟩
  | fix body ih => exact ih (Nat.add_le_add_right hd 2) h

/-! ## Section 2: SECD Bytecode Instructions & Lexical Closure Values -/

/-- SECD bytecode instruction set with explicit lexical closure creation, standard `APPLY`,
tail-call optimized `TAILAPPLY`, arithmetic, and conditional branching. -/
inductive Instr : Type where
  -- Push the `k`-th value from the current lexical environment `E` onto stack `S`.
  | ACCESS (k : Nat) : Instr
  -- Push natural-number constant `n` onto stack `S`.
  | CONST (n : Nat) : Instr
  -- Capture current environment `E` with compiled body `code` into a lexical closure `vClos`.
  | CLOSURE (code : List Instr) : Instr
  -- Capture current environment `E` with compiled recursive body `code` into `vRecClos`.
  | FIXCLOS (code : List Instr) : Instr
  -- Standard call-by-value application: pop `v` and closure, save `(S, E, C)` on Dump `D`.
  | APPLY : Instr
  -- Tail-call application: pop `v` and closure, transfer directly without pushing onto Dump `D`.
  | TAILAPPLY : Instr
  -- Return top stack value `v` to the caller frame saved at the head of Dump `D`.
  | RETURN : Instr
  -- Pop `n₂`, then `n₁`, and push `n₁ + n₂`.
  | ADD : Instr
  -- Pop `n₂`, then `n₁`, and push `n₁ - n₂`.
  | SUB : Instr
  -- Pop `n`; if `n = 0`, prepend `thenCode` to `C`, else prepend `elseCode` to `C`.
  | BRANCH (thenCode elseCode : List Instr) : Instr

mutual
  /-- Structural Boolean equality on SECD bytecode instructions `Instr`. -/
  def Instr.beq : Instr → Instr → Bool
    | .ACCESS k₁, .ACCESS k₂ => k₁ == k₂
    | .CONST n₁, .CONST n₂ => n₁ == n₂
    | .CLOSURE c₁, .CLOSURE c₂ => instrListBeq c₁ c₂
    | .FIXCLOS c₁, .FIXCLOS c₂ => instrListBeq c₁ c₂
    | .APPLY, .APPLY => true
    | .TAILAPPLY, .TAILAPPLY => true
    | .RETURN, .RETURN => true
    | .ADD, .ADD => true
    | .SUB, .SUB => true
    | .BRANCH t₁ e₁, .BRANCH t₂ e₂ => instrListBeq t₁ t₂ && instrListBeq e₁ e₂
    | _, _ => false

  /-- Structural Boolean equality on lists of SECD instructions. -/
  def instrListBeq : List Instr → List Instr → Bool
    | [], [] => true
    | i₁ :: is₁, i₂ :: is₂ => Instr.beq i₁ i₂ && instrListBeq is₁ is₂
    | _, _ => false
end

mutual
  /-- Correctness of `Instr.beq` with respect to propositional equality. -/
  theorem Instr.beq_iff_eq : ∀ i₁ i₂ : Instr, Instr.beq i₁ i₂ = true ↔ i₁ = i₂
    | .ACCESS k₁, .ACCESS k₂ => by simp [Instr.beq]
    | .CONST n₁, .CONST n₂ => by simp [Instr.beq]
    | .CLOSURE c₁, .CLOSURE c₂ => by
        simp only [Instr.beq, Instr.CLOSURE.injEq]
        exact instrListBeq_iff_eq c₁ c₂
    | .FIXCLOS c₁, .FIXCLOS c₂ => by
        simp only [Instr.beq, Instr.FIXCLOS.injEq]
        exact instrListBeq_iff_eq c₁ c₂
    | .APPLY, .APPLY => by simp [Instr.beq]
    | .TAILAPPLY, .TAILAPPLY => by simp [Instr.beq]
    | .RETURN, .RETURN => by simp [Instr.beq]
    | .ADD, .ADD => by simp [Instr.beq]
    | .SUB, .SUB => by simp [Instr.beq]
    | .BRANCH t₁ e₁, .BRANCH t₂ e₂ => by
        simp only [Instr.beq, Bool.and_eq_true, Instr.BRANCH.injEq]
        exact and_congr (instrListBeq_iff_eq t₁ t₂) (instrListBeq_iff_eq e₁ e₂)
    | .ACCESS _, .CONST _ | .ACCESS _, .CLOSURE _ | .ACCESS _, .FIXCLOS _ | .ACCESS _, .APPLY
    | .ACCESS _, .TAILAPPLY | .ACCESS _, .RETURN | .ACCESS _, .ADD | .ACCESS _, .SUB
    | .ACCESS _, .BRANCH _ _
    | .CONST _, .ACCESS _ | .CONST _, .CLOSURE _ | .CONST _, .FIXCLOS _ | .CONST _, .APPLY
    | .CONST _, .TAILAPPLY | .CONST _, .RETURN | .CONST _, .ADD | .CONST _, .SUB
    | .CONST _, .BRANCH _ _
    | .CLOSURE _, .ACCESS _ | .CLOSURE _, .CONST _ | .CLOSURE _, .FIXCLOS _ | .CLOSURE _, .APPLY
    | .CLOSURE _, .TAILAPPLY | .CLOSURE _, .RETURN | .CLOSURE _, .ADD | .CLOSURE _, .SUB
    | .CLOSURE _, .BRANCH _ _
    | .FIXCLOS _, .ACCESS _ | .FIXCLOS _, .CONST _ | .FIXCLOS _, .CLOSURE _ | .FIXCLOS _, .APPLY
    | .FIXCLOS _, .TAILAPPLY | .FIXCLOS _, .RETURN | .FIXCLOS _, .ADD | .FIXCLOS _, .SUB
    | .FIXCLOS _, .BRANCH _ _
    | .APPLY, .ACCESS _ | .APPLY, .CONST _ | .APPLY, .CLOSURE _ | .APPLY, .FIXCLOS _
    | .APPLY, .TAILAPPLY | .APPLY, .RETURN | .APPLY, .ADD | .APPLY, .SUB | .APPLY, .BRANCH _ _
    | .TAILAPPLY, .ACCESS _ | .TAILAPPLY, .CONST _ | .TAILAPPLY, .CLOSURE _
    | .TAILAPPLY, .FIXCLOS _ | .TAILAPPLY, .APPLY | .TAILAPPLY, .RETURN | .TAILAPPLY, .ADD
    | .TAILAPPLY, .SUB | .TAILAPPLY, .BRANCH _ _
    | .RETURN, .ACCESS _ | .RETURN, .CONST _ | .RETURN, .CLOSURE _ | .RETURN, .FIXCLOS _
    | .RETURN, .APPLY | .RETURN, .TAILAPPLY | .RETURN, .ADD | .RETURN, .SUB | .RETURN, .BRANCH _ _
    | .ADD, .ACCESS _ | .ADD, .CONST _ | .ADD, .CLOSURE _ | .ADD, .FIXCLOS _ | .ADD, .APPLY
    | .ADD, .TAILAPPLY | .ADD, .RETURN | .ADD, .SUB | .ADD, .BRANCH _ _
    | .SUB, .ACCESS _ | .SUB, .CONST _ | .SUB, .CLOSURE _ | .SUB, .FIXCLOS _ | .SUB, .APPLY
    | .SUB, .TAILAPPLY | .SUB, .RETURN | .SUB, .ADD | .SUB, .BRANCH _ _
    | .BRANCH _ _, .ACCESS _ | .BRANCH _ _, .CONST _ | .BRANCH _ _, .CLOSURE _
    | .BRANCH _ _, .FIXCLOS _ | .BRANCH _ _, .APPLY | .BRANCH _ _, .TAILAPPLY
    | .BRANCH _ _, .RETURN | .BRANCH _ _, .ADD | .BRANCH _ _, .SUB => by
        simp [Instr.beq]

  /-- Correctness of `instrListBeq` with respect to list equality. -/
  theorem instrListBeq_iff_eq : ∀ c₁ c₂ : List Instr, instrListBeq c₁ c₂ = true ↔ c₁ = c₂
    | [], [] => by simp [instrListBeq]
    | [], _ :: _ => by simp [instrListBeq]
    | _ :: _, [] => by simp [instrListBeq]
    | i₁ :: is₁, i₂ :: is₂ => by
        simp only [instrListBeq, Bool.and_eq_true, List.cons.injEq]
        exact and_congr (Instr.beq_iff_eq i₁ i₂) (instrListBeq_iff_eq is₁ is₂)
end

/-- Decidable equality instance on `Instr` certified by `Instr.beq_iff_eq`. -/
instance : DecidableEq Instr := fun i₁ i₂ =>
  if h : Instr.beq i₁ i₂ = true then
    isTrue ((Instr.beq_iff_eq i₁ i₂).mp h)
  else
    isFalse (fun heq => h ((Instr.beq_iff_eq i₁ i₂).mpr heq))

/-- Runtime values of Landin's SECD machine: natural numbers, lexical function closures
`vClos code env` pairing compiled code with its definition-time lexical environment, and
recursive lexical closures `vRecClos code env` whose call binds both argument and self. -/
inductive Val : Type where
  -- Natural-number value.
  | vNat (n : Nat) : Val
  -- Non-recursive lexical closure `(code, env)`.
  | vClos (code : List Instr) (env : List Val) : Val
  -- Recursive lexical closure `(code, env)` representing Landin's self-referential closure.
  | vRecClos (code : List Instr) (env : List Val) : Val

mutual
  /-- Structural size of a runtime value `Val`, mutually defined with `valListSize`. -/
  def Val.size : Val → Nat
    | .vNat _ => 1
    | .vClos _ env => 1 + valListSize env
    | .vRecClos _ env => 1 + valListSize env

  /-- Combined structural size of a list of runtime values (an environment). -/
  def valListSize : List Val → Nat
    | [] => 0
    | v :: vs => 1 + v.size + valListSize vs
end

mutual
  /-- Helper structural Boolean equality for `Val`. -/
  def Val.beq : Val → Val → Bool
    | .vNat n₁, .vNat n₂ => n₁ == n₂
    | .vClos c₁ e₁, .vClos c₂ e₂ => instrListBeq c₁ c₂ && valListBeq e₁ e₂
    | .vRecClos c₁ e₁, .vRecClos c₂ e₂ => instrListBeq c₁ c₂ && valListBeq e₁ e₂
    | _, _ => false

  /-- Structural Boolean equality for lists of runtime values. -/
  def valListBeq : List Val → List Val → Bool
    | [], [] => true
    | v₁ :: vs₁, v₂ :: vs₂ => Val.beq v₁ v₂ && valListBeq vs₁ vs₂
    | _, _ => false
end

mutual
  /-- Correctness of `Val.beq` with respect to propositional equality. -/
  theorem Val.beq_iff_eq : ∀ v₁ v₂ : Val, Val.beq v₁ v₂ = true ↔ v₁ = v₂
    | .vNat n₁, .vNat n₂ => by simp [Val.beq]
    | .vNat _, .vClos _ _ => by simp [Val.beq]
    | .vNat _, .vRecClos _ _ => by simp [Val.beq]
    | .vClos _ _, .vNat _ => by simp [Val.beq]
    | .vClos c₁ e₁, .vClos c₂ e₂ => by
        simp only [Val.beq, Bool.and_eq_true, Val.vClos.injEq]
        exact and_congr (instrListBeq_iff_eq c₁ c₂) (valListBeq_iff_eq e₁ e₂)
    | .vClos _ _, .vRecClos _ _ => by simp [Val.beq]
    | .vRecClos _ _, .vNat _ => by simp [Val.beq]
    | .vRecClos _ _, .vClos _ _ => by simp [Val.beq]
    | .vRecClos c₁ e₁, .vRecClos c₂ e₂ => by
        simp only [Val.beq, Bool.and_eq_true, Val.vRecClos.injEq]
        exact and_congr (instrListBeq_iff_eq c₁ c₂) (valListBeq_iff_eq e₁ e₂)

  /-- Correctness of `valListBeq` with respect to list equality. -/
  theorem valListBeq_iff_eq : ∀ e₁ e₂ : List Val, valListBeq e₁ e₂ = true ↔ e₁ = e₂
    | [], [] => by simp [valListBeq]
    | [], _ :: _ => by simp [valListBeq]
    | _ :: _, [] => by simp [valListBeq]
    | v₁ :: vs₁, v₂ :: vs₂ => by
        simp only [valListBeq, Bool.and_eq_true, List.cons.injEq]
        exact and_congr (Val.beq_iff_eq v₁ v₂) (valListBeq_iff_eq vs₁ vs₂)
end

/-- Decidable equality instance on `Val` certified by `Val.beq_iff_eq`. -/
instance : DecidableEq Val := fun v₁ v₂ =>
  if h : Val.beq v₁ v₂ = true then
    isTrue ((Val.beq_iff_eq v₁ v₂).mp h)
  else
    isFalse (fun heq => h ((Val.beq_iff_eq v₁ v₂).mpr heq))

/-- Lexical environment mapping de Bruijn indices to bound runtime values. -/
abbrev Env := List Val

/-- Evaluation stack holding intermediate operands and results. -/
abbrev Stack := List Val

/-- Control register holding the remaining SECD instruction stream. -/
abbrev Code := List Instr

/-! ## Section 3: SECD Machine State `(S, E, C, D)` and Deterministic Semantics -/

/-- A saved caller continuation frame pushed onto the SECD Dump `D` by `APPLY`. -/
structure DumpFrame where
  -- Caller's operand stack `S` (below the consumed function and argument).
  savedStack : Stack
  -- Caller's lexical environment `E`.
  savedEnv : Env
  -- Caller's remaining control instructions `C` after the `APPLY`.
  savedCode : Code
  deriving DecidableEq

/-- The SECD Dump `D`: stack of saved caller frames `(S, E, C)`. -/
abbrev Dump := List DumpFrame

/-- Full configuration `(S, E, C, D)` of Landin's SECD abstract machine. -/
structure SECDState where
  -- `S`: operand evaluation stack.
  stack : Stack
  -- `E`: current lexical environment.
  env : Env
  -- `C`: remaining bytecode control list.
  code : Code
  -- `D`: dump stack of suspended caller frames.
  dump : Dump
  deriving DecidableEq

/-- Current Dump depth `|D|` of an SECD state. -/
def SECDState.dumpDepth (st : SECDState) : Nat :=
  st.dump.length

/-- Deterministic single-step transition function `secdStep : SECDState → Option SECDState`
for Landin's SECD abstract machine.

- `ACCESS k`: looks up `E[k]?` and pushes it onto `S`.
- `CONST n`: pushes `vNat n` onto `S`.
- `CLOSURE code`: pushes lexical closure `vClos code E` capturing the current environment `E`.
- `FIXCLOS code`: pushes recursive closure `vRecClos code E` capturing the current environment `E`.
- `APPLY`: pops argument `v` and closure from `S`, saves `(S, E, C)` on `D`, and enters closure code.
- `TAILAPPLY`: pops argument `v` and closure from `S`, enters closure code WITHOUT pushing onto `D`
  (reusing the current Dump continuation — proper tail-call optimization!).
- `RETURN`: pops result `v` from `S` and restores top frame `(S', E', C')` from `D` with `v :: S'`.
- `ADD` / `SUB`: pops `vNat n₂` then `vNat n₁` and pushes `vNat (n₁ + n₂)` / `vNat (n₁ - n₂)`.
- `BRANCH cT cE`: pops `vNat n`; prepends `cT` if `n = 0`, else `cE`, onto `C`. -/
def secdStep : SECDState → Option SECDState
  | ⟨s, e, .ACCESS k :: c, d⟩ =>
      match e[k]? with
      | some v => some ⟨v :: s, e, c, d⟩
      | none => none
  | ⟨s, e, .CONST n :: c, d⟩ =>
      some ⟨.vNat n :: s, e, c, d⟩
  | ⟨s, e, .CLOSURE body :: c, d⟩ =>
      some ⟨.vClos body e :: s, e, c, d⟩
  | ⟨s, e, .FIXCLOS body :: c, d⟩ =>
      some ⟨.vRecClos body e :: s, e, c, d⟩
  | ⟨v :: .vClos body e' :: s, e, .APPLY :: c, d⟩ =>
      some ⟨[], v :: e', body, ⟨s, e, c⟩ :: d⟩
  | ⟨v :: .vRecClos body e' :: s, e, .APPLY :: c, d⟩ =>
      some ⟨[], v :: .vRecClos body e' :: e', body, ⟨s, e, c⟩ :: d⟩
  | ⟨v :: .vClos body e' :: _, _, .TAILAPPLY :: _, d⟩ =>
      some ⟨[], v :: e', body, d⟩
  | ⟨v :: .vRecClos body e' :: _, _, .TAILAPPLY :: _, d⟩ =>
      some ⟨[], v :: .vRecClos body e' :: e', body, d⟩
  | ⟨v :: _, _, .RETURN :: _, ⟨s', e', c'⟩ :: d⟩ =>
      some ⟨v :: s', e', c', d⟩
  | ⟨.vNat n₂ :: .vNat n₁ :: s, e, .ADD :: c, d⟩ =>
      some ⟨.vNat (n₁ + n₂) :: s, e, c, d⟩
  | ⟨.vNat n₂ :: .vNat n₁ :: s, e, .SUB :: c, d⟩ =>
      some ⟨.vNat (n₁ - n₂) :: s, e, c, d⟩
  | ⟨.vNat 0 :: s, e, .BRANCH cT _ :: c, d⟩ =>
      some ⟨s, e, cT ++ c, d⟩
  | ⟨.vNat (_ + 1) :: s, e, .BRANCH _ cE :: c, d⟩ =>
      some ⟨s, e, cE ++ c, d⟩
  | _ => none

/-- Propositional single-step SECD transition relation `st₁ ↦_SECD st₂`. -/
def SECDStep (st₁ st₂ : SECDState) : Prop :=
  secdStep st₁ = some st₂

/-- Single-step SECD transitions are strictly deterministic. -/
theorem secdStep_deterministic {st st₁ st₂ : SECDState}
    (h₁ : SECDStep st st₁) (h₂ : SECDStep st st₂) : st₁ = st₂ := by
  unfold SECDStep at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- A terminal SECD configuration has empty control list `C = []`, empty Dump `D = []`,
and a single result value on the stack `S = [v]`. -/
def SECDState.isFinal (st : SECDState) : Prop :=
  ∃ v e, st = ⟨[v], e, [], []⟩

/-- Any configuration with empty control list `C = []` cannot take a step. -/
theorem secdStep_nil_code (s : Stack) (e : Env) (d : Dump) :
    secdStep ⟨s, e, [], d⟩ = none := rfl

/-- Step-indexed multi-step SECD transition relation `SECDStepN n st₁ st₂`: `st₁` reaches `st₂`
in exactly `n` deterministic SECD steps. -/
inductive SECDStepN : Nat → SECDState → SECDState → Prop where
  -- Zero steps: reflexivity.
  | zero (st : SECDState) : SECDStepN 0 st st
  -- Prepend one deterministic step.
  | succ {n : Nat} {st₁ st₂ st₃ : SECDState} :
      SECDStep st₁ st₂ → SECDStepN n st₂ st₃ → SECDStepN (n + 1) st₁ st₃

/-- Reflexive-transitive closure `SECDStepStar st₁ st₂` (`st₁ ↦*_SECD st₂`). -/
inductive SECDStepStar : SECDState → SECDState → Prop where
  -- Zero steps.
  | refl (st : SECDState) : SECDStepStar st st
  -- One step followed by zero or more steps.
  | head {st₁ st₂ st₃ : SECDState} :
      SECDStep st₁ st₂ → SECDStepStar st₂ st₃ → SECDStepStar st₁ st₃

/-- A single SECD step embeds into `SECDStepStar`. -/
theorem SECDStepStar.single {st₁ st₂ : SECDState} (h : SECDStep st₁ st₂) :
    SECDStepStar st₁ st₂ :=
  .head h (.refl st₂)

/-- Transitivity of `SECDStepStar`. -/
theorem SECDStepStar.trans {st₁ st₂ st₃ : SECDState}
    (h₁ : SECDStepStar st₁ st₂) (h₂ : SECDStepStar st₂ st₃) :
    SECDStepStar st₁ st₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | head hstep _ ih => exact .head hstep (ih h₂)

/-- Transitivity of step-indexed `SECDStepN` adds step counts. -/
theorem SECDStepN.trans {n₁ n₂ : Nat} {st₁ st₂ st₃ : SECDState}
    (h₁ : SECDStepN n₁ st₁ st₂) (h₂ : SECDStepN n₂ st₂ st₃) :
    SECDStepN (n₁ + n₂) st₁ st₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | succ hstep _ ih =>
      rw [Nat.succ_add]
      exact .succ hstep (ih h₂)

/-- Every `SECDStepN n` derivation yields a `SECDStepStar` derivation. -/
theorem SECDStepN.toStar {n : Nat} {st₁ st₂ : SECDState}
    (h : SECDStepN n st₁ st₂) : SECDStepStar st₁ st₂ := by
  induction h with
  | zero st => exact .refl st
  | succ hstep _ ih => exact .head hstep ih

/-- Every `SECDStepStar` derivation has an exact step count `n`. -/
theorem SECDStepStar.exists_stepN {st₁ st₂ : SECDState}
    (h : SECDStepStar st₁ st₂) : ∃ n, SECDStepN n st₁ st₂ := by
  induction h with
  | refl st => exact ⟨0, .zero st⟩
  | head hstep _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .succ hstep hn⟩

/-- Determinism of `SECDStepN` at identical step counts. -/
theorem secdStepN_deterministic {n : Nat} {st st₁ st₂ : SECDState}
    (h₁ : SECDStepN n st st₁) (h₂ : SECDStepN n st st₂) : st₁ = st₂ := by
  induction h₁ generalizing st₂ with
  | zero _ =>
      cases h₂
      rfl
  | succ hs₁ _ ih =>
      cases h₂ with
      | succ hs₂ hrest₂ =>
          have heq := secdStep_deterministic hs₁ hs₂
          subst heq
          exact ih hrest₂

/-- A derivation reaching a stuck state (`secdStep st₁ = none`) cannot be strictly extended. -/
theorem secdStepStar_stuck_unique {st st₁ st₂ : SECDState}
    (h₁ : SECDStepStar st st₁) (h₂ : SECDStepStar st st₂)
    (hs₁ : secdStep st₁ = none) (hs₂ : secdStep st₂ = none) :
    st₁ = st₂ := by
  induction h₁ generalizing st₂ with
  | refl s =>
      cases h₂ with
      | refl _ => rfl
      | head hstep _ =>
          unfold SECDStep at hstep
          rw [hs₁] at hstep
          cases hstep
  | head hstep₁ _ ih =>
      cases h₂ with
      | refl _ =>
          unfold SECDStep at hstep₁
          rw [hs₂] at hstep₁
          cases hstep₁
      | head hstep₂ hrest₂ =>
          have heq := secdStep_deterministic hstep₁ hstep₂
          subst heq
          exact ih hrest₂ hs₁ hs₂

/-- Multi-step SECD execution tracking an upper bound `B` on the Dump depth `|D|` across
EVERY intermediate state in the trace (including initial and final states). -/
inductive SECDStepMaxDump (B : Nat) : SECDState → SECDState → Prop where
  -- Zero steps, requiring initial Dump depth `≤ B`.
  | refl {st : SECDState} (hb : st.dumpDepth ≤ B) : SECDStepMaxDump B st st
  -- One step whose source state has Dump depth `≤ B`, followed by a `B`-bounded trace.
  | head {st₁ st₂ st₃ : SECDState} (hb : st₁.dumpDepth ≤ B)
      (hstep : SECDStep st₁ st₂) (hrest : SECDStepMaxDump B st₂ st₃) :
      SECDStepMaxDump B st₁ st₃

/-- A Dump-bounded trace forgets its Dump bound to yield a plain `SECDStepStar` trace. -/
theorem SECDStepMaxDump.toStar {B : Nat} {st₁ st₂ : SECDState}
    (h : SECDStepMaxDump B st₁ st₂) : SECDStepStar st₁ st₂ := by
  induction h with
  | refl _ => exact .refl _
  | head _ hstep _ ih => exact .head hstep ih

/-- Transitivity of Dump-bounded traces `SECDStepMaxDump B`. -/
theorem SECDStepMaxDump.trans {B : Nat} {st₁ st₂ st₃ : SECDState}
    (h₁ : SECDStepMaxDump B st₁ st₂) (h₂ : SECDStepMaxDump B st₂ st₃) :
    SECDStepMaxDump B st₁ st₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | head hb hstep _ ih => exact .head hb hstep (ih h₂)

/-- Monotonicity of Dump-bounded traces under weakening `B₁ ≤ B₂`. -/
theorem SECDStepMaxDump.mono {B₁ B₂ : Nat} (hle : B₁ ≤ B₂) {st₁ st₂ : SECDState}
    (h : SECDStepMaxDump B₁ st₁ st₂) : SECDStepMaxDump B₂ st₁ st₂ := by
  induction h with
  | refl hb => exact .refl (Nat.le_trans hb hle)
  | head hb hstep _ ih => exact .head (Nat.le_trans hb hle) hstep ih

/-- Single-step embedding into `SECDStepMaxDump B`. -/
theorem SECDStepMaxDump.single {B : Nat} {st₁ st₂ : SECDState}
    (hb₁ : st₁.dumpDepth ≤ B) (hb₂ : st₂.dumpDepth ≤ B)
    (hstep : SECDStep st₁ st₂) : SECDStepMaxDump B st₁ st₂ :=
  .head hb₁ hstep (.refl hb₂)

/-- Witness that an SECD trace `st₁ ↦*_SECD st₂` visits at least one intermediate state whose
Dump depth is `≥ K`. -/
inductive SECDReachesDumpDepth (K : Nat) : SECDState → SECDState → Prop where
  -- Witnessed directly at the current state (`st.dumpDepth ≥ K`).
  | here {st st' : SECDState} (hge : K ≤ st.dumpDepth) (hstar : SECDStepStar st st') :
      SECDReachesDumpDepth K st st'
  -- Witnessed after taking one deterministic step.
  | later {st₁ st₂ st₃ : SECDState} (hstep : SECDStep st₁ st₂)
      (hrest : SECDReachesDumpDepth K st₂ st₃) :
      SECDReachesDumpDepth K st₁ st₃

/-- Any trace reaching Dump depth `≥ K` is a valid `SECDStepStar` trace. -/
theorem SECDReachesDumpDepth.toStar {K : Nat} {st₁ st₂ : SECDState}
    (h : SECDReachesDumpDepth K st₁ st₂) : SECDStepStar st₁ st₂ := by
  induction h with
  | here _ hstar => exact hstar
  | later hstep _ ih => exact .head hstep ih

/-- Prepending a `SECDStepStar` prefix preserves reaching Dump depth `≥ K`. -/
theorem SECDReachesDumpDepth.prepend {K : Nat} {st₁ st₂ st₃ : SECDState}
    (hpre : SECDStepStar st₁ st₂) (h : SECDReachesDumpDepth K st₂ st₃) :
    SECDReachesDumpDepth K st₁ st₃ := by
  induction hpre with
  | refl _ => exact h
  | head hstep _ ih => exact .later hstep (ih h)

/-- Appending a `SECDStepStar` suffix preserves reaching Dump depth `≥ K`. -/
theorem SECDReachesDumpDepth.append {K : Nat} {st₁ st₂ st₃ : SECDState}
    (h : SECDReachesDumpDepth K st₁ st₂) (hsuf : SECDStepStar st₂ st₃) :
    SECDReachesDumpDepth K st₁ st₃ := by
  induction h with
  | here hge hstar => exact .here hge (hstar.trans hsuf)
  | later hstep _ ih => exact .later hstep (ih hsuf)

/-- Sharpness incompatibility: a trace that reaches Dump depth `≥ K` cannot satisfy
`SECDStepMaxDump B` for any `B < K` (by determinism of `secdStep`). -/
theorem secdReachesDumpDepth_not_maxDump {K B : Nat} (hlt : B < K)
    {st₁ st₂ : SECDState}
    (hreach : SECDReachesDumpDepth K st₁ st₂)
    (hmax : SECDStepMaxDump B st₁ st₂)
    (hstuck : secdStep st₂ = none) : False := by
  induction hreach with
  | here hge _ =>
      cases hmax with
      | refl hb => omega
      | head hb _ _ => omega
  | later hstep _ ih =>
      cases hmax with
      | refl _ =>
          -- `st₁ = st₂`, contradicting `hstuck : secdStep st₂ = none` and `hstep : secdStep st₁ = some _`.
          unfold SECDStep at hstep
          rw [hstuck] at hstep
          cases hstep
      | head _ hstep' hrest' =>
          have heq := secdStep_deterministic hstep hstep'
          subst heq
          exact ih hrest' hstuck

/-! ## Section 4: Computable Fuel-Bounded SECD Runners -/

/-- Fuel-bounded computable SECD driver: takes up to `fuel` deterministic transitions, stopping
early when `secdStep` returns `none`. -/
def secdRun : Nat → SECDState → SECDState
  | 0, st => st
  | fuel + 1, st =>
      match secdStep st with
      | some st' => secdRun fuel st'
      | none => st

/-- Every execution of `secdRun fuel st` is a sound `SECDStepStar` trace. -/
theorem secdRun_sound (fuel : Nat) (st : SECDState) :
    SECDStepStar st (secdRun fuel st) := by
  induction fuel generalizing st with
  | zero => exact .refl st
  | succ n ih =>
      simp only [secdRun]
      cases h : secdStep st with
      | none => exact .refl st
      | some st' => exact .head h (ih st')

/-- Fuel-bounded SECD driver that simultaneously computes `(finalState, maxDumpDepth)` across
all visited configurations. -/
def secdRunWithMaxDump : Nat → SECDState → SECDState × Nat
  | 0, st => (st, st.dumpDepth)
  | fuel + 1, st =>
      match secdStep st with
      | some st' =>
          let (fin, md) := secdRunWithMaxDump fuel st'
          (fin, Nat.max st.dumpDepth md)
      | none => (st, st.dumpDepth)

/-- `secdRunWithMaxDump` produces a valid `SECDStepMaxDump` witness at its reported peak Dump depth. -/
theorem secdRunWithMaxDump_sound (fuel : Nat) (st : SECDState) :
    SECDStepMaxDump (secdRunWithMaxDump fuel st).2 st (secdRunWithMaxDump fuel st).1 := by
  induction fuel generalizing st with
  | zero =>
      exact .refl (Nat.le_refl _)
  | succ n ih =>
      simp only [secdRunWithMaxDump]
      cases h : secdStep st with
      | none =>
          exact .refl (Nat.le_refl _)
      | some st' =>
          dsimp only
          have hsub := ih st'
          exact .head (Nat.le_max_left _ _) h (hsub.mono (Nat.le_max_right _ _))

/-- `secdRunWithMaxDump` also witnesses `SECDReachesDumpDepth` at its exact reported peak depth. -/
theorem secdRunWithMaxDump_reaches (fuel : Nat) (st : SECDState) :
    SECDReachesDumpDepth (secdRunWithMaxDump fuel st).2 st (secdRunWithMaxDump fuel st).1 := by
  induction fuel generalizing st with
  | zero =>
      exact .here (Nat.le_refl _) (.refl _)
  | succ n ih =>
      simp only [secdRunWithMaxDump]
      cases h : secdStep st with
      | none =>
          exact .here (Nat.le_refl _) (.refl _)
      | some st' =>
          dsimp only
          by_cases hle : (secdRunWithMaxDump n st').2 ≤ st.dumpDepth
          · have hmax : Nat.max st.dumpDepth (secdRunWithMaxDump n st').2 = st.dumpDepth :=
              Nat.max_eq_left hle
            rw [hmax]
            exact .here (Nat.le_refl _)
              (.head h (secdRunWithMaxDump_sound n st').toStar)
          · have hlt : st.dumpDepth ≤ (secdRunWithMaxDump n st').2 := Nat.le_of_not_ge hle
            have hmax : Nat.max st.dumpDepth (secdRunWithMaxDump n st').2 =
                (secdRunWithMaxDump n st').2 := Nat.max_eq_right hlt
            rw [hmax]
            exact .later h (ih st')

/-! ## Section 5: Standard and Tail-Call Optimizing SECD Compilers -/

/-- Standard Landin (1964) applicative-order compiler `compile : AE → List Instr`.

Each expression compiles to a self-contained bytecode block whose execution pushes its evaluated
result onto stack `S` while leaving the environment `E`, remaining code `C`, and Dump `D` intact.
`letIn rhs body` compiles identically to `(λ. body) rhs` (syntactic sugar for call-by-value
binding via closure application), and `fix body` compiles to `FIXCLOS (compile body ++ [RETURN])`. -/
def compile : AE → List Instr
  | .var k => [.ACCESS k]
  | .nat n => [.CONST n]
  | .add e₁ e₂ => compile e₁ ++ compile e₂ ++ [.ADD]
  | .sub e₁ e₂ => compile e₁ ++ compile e₂ ++ [.SUB]
  | .ifZero c t f => compile c ++ [.BRANCH (compile t) (compile f)]
  | .lam body => [.CLOSURE (compile body ++ [.RETURN])]
  | .app fn arg => compile fn ++ compile arg ++ [.APPLY]
  | .letIn rhs body => [.CLOSURE (compile body ++ [.RETURN])] ++ compile rhs ++ [.APPLY]
  | .fix body => [.FIXCLOS (compile body ++ [.RETURN])]

/-! ### Tail-Call Optimizing Compiler (`compileTailSub` / `compileTail`)

Compiled tail-position expressions terminate by returning their result to the caller frame on the
Dump `D`:
- A tail call `app fn arg` emits `compileTailSub fn ++ compileTailSub arg ++ [TAILAPPLY]` (with NO
  trailing `RETURN` and NO Dump frame push).
- A tail `ifZero c t f` emits `compileTailSub c ++ [BRANCH (compileTail t) (compileTail f)]`.
- A tail `letIn rhs body` emits `[CLOSURE (compileTail body)] ++ compileTailSub rhs ++ [TAILAPPLY]`.
- All other expressions evaluate in non-tail mode (`compileTailSub`) followed by `[RETURN]`.
Meanwhile, `compileTailSub` compiles non-tail subexpressions while using `compileTail` for every
nested `lam` and `fix` body. -/

mutual
  /-- Compile an expression in non-tail position, using `compileTail` inside every nested
  function body (`lam`, `fix`, `letIn`). -/
  def compileTailSub : AE → List Instr
    | .var k => [.ACCESS k]
    | .nat n => [.CONST n]
    | .add e₁ e₂ => compileTailSub e₁ ++ compileTailSub e₂ ++ [.ADD]
    | .sub e₁ e₂ => compileTailSub e₁ ++ compileTailSub e₂ ++ [.SUB]
    | .ifZero c t f => compileTailSub c ++ [.BRANCH (compileTailSub t) (compileTailSub f)]
    | .lam body => [.CLOSURE (compileTail body)]
    | .app fn arg => compileTailSub fn ++ compileTailSub arg ++ [.APPLY]
    | .letIn rhs body => [.CLOSURE (compileTail body)] ++ compileTailSub rhs ++ [.APPLY]
    | .fix body => [.FIXCLOS (compileTail body)]

  /-- Compile an expression in tail position (expected to return to the top frame of Dump `D`). -/
  def compileTail : AE → List Instr
    | .var k => [.ACCESS k, .RETURN]
    | .nat n => [.CONST n, .RETURN]
    | .add e₁ e₂ => compileTailSub e₁ ++ compileTailSub e₂ ++ [.ADD, .RETURN]
    | .sub e₁ e₂ => compileTailSub e₁ ++ compileTailSub e₂ ++ [.SUB, .RETURN]
    | .ifZero c t f => compileTailSub c ++ [.BRANCH (compileTail t) (compileTail f)]
    | .lam body => [.CLOSURE (compileTail body), .RETURN]
    | .app fn arg => compileTailSub fn ++ compileTailSub arg ++ [.TAILAPPLY]
    | .letIn rhs body => [.CLOSURE (compileTail body)] ++ compileTailSub rhs ++ [.TAILAPPLY]
    | .fix body => [.FIXCLOS (compileTail body), .RETURN]
end

/-- Standard initial SECD machine state for evaluating closed expression `e` with `compile`. -/
def initSECD (e : AE) : SECDState :=
  ⟨[], [], compile e, []⟩

/-- Tail-optimized initial SECD machine state for evaluating closed expression `e` with
`compileTailSub`. -/
def initSECDTail (e : AE) : SECDState :=
  ⟨[], [], compileTailSub e, []⟩

/-- Evaluating a single `ACCESS k` instruction succeeds when `e[k]? = some v`. -/
theorem secdStep_access {s : Stack} {e : Env} {k : Nat} {v : Val} {c : Code} {d : Dump}
    (hlookup : e[k]? = some v) :
    SECDStep ⟨s, e, .ACCESS k :: c, d⟩ ⟨v :: s, e, c, d⟩ := by
  simp [SECDStep, secdStep, hlookup]

/-- Evaluating a single `CONST n` instruction pushes `vNat n`. -/
theorem secdStep_const (s : Stack) (e : Env) (n : Nat) (c : Code) (d : Dump) :
    SECDStep ⟨s, e, .CONST n :: c, d⟩ ⟨.vNat n :: s, e, c, d⟩ := rfl

/-- Evaluating `CLOSURE body` captures the current lexical environment `e`. -/
theorem secdStep_closure (s : Stack) (e : Env) (body c : Code) (d : Dump) :
    SECDStep ⟨s, e, .CLOSURE body :: c, d⟩ ⟨.vClos body e :: s, e, c, d⟩ := rfl

/-- Evaluating `FIXCLOS body` captures the current lexical environment `e` into a recursive
closure. -/
theorem secdStep_fixclos (s : Stack) (e : Env) (body c : Code) (d : Dump) :
    SECDStep ⟨s, e, .FIXCLOS body :: c, d⟩ ⟨.vRecClos body e :: s, e, c, d⟩ := rfl

/-- Evaluating `APPLY` on a non-recursive closure saves `(s, e, c)` on Dump `d`. -/
theorem secdStep_apply_clos (v : Val) (body : Code) (e' : Env)
    (s : Stack) (e : Env) (c : Code) (d : Dump) :
    SECDStep ⟨v :: .vClos body e' :: s, e, .APPLY :: c, d⟩
      ⟨[], v :: e', body, ⟨s, e, c⟩ :: d⟩ := rfl

/-- Evaluating `APPLY` on a recursive closure binds both argument `v` and self-closure. -/
theorem secdStep_apply_rec (v : Val) (body : Code) (e' : Env)
    (s : Stack) (e : Env) (c : Code) (d : Dump) :
    SECDStep ⟨v :: .vRecClos body e' :: s, e, .APPLY :: c, d⟩
      ⟨[], v :: .vRecClos body e' :: e', body, ⟨s, e, c⟩ :: d⟩ := rfl

/-- Evaluating `TAILAPPLY` on a non-recursive closure reuses Dump `d` without pushing a frame. -/
theorem secdStep_tailapply_clos (v : Val) (body : Code) (e' : Env)
    (s : Stack) (e : Env) (c : Code) (d : Dump) :
    SECDStep ⟨v :: .vClos body e' :: s, e, .TAILAPPLY :: c, d⟩
      ⟨[], v :: e', body, d⟩ := rfl

/-- Evaluating `TAILAPPLY` on a recursive closure reuses Dump `d` without pushing a frame. -/
theorem secdStep_tailapply_rec (v : Val) (body : Code) (e' : Env)
    (s : Stack) (e : Env) (c : Code) (d : Dump) :
    SECDStep ⟨v :: .vRecClos body e' :: s, e, .TAILAPPLY :: c, d⟩
      ⟨[], v :: .vRecClos body e' :: e', body, d⟩ := rfl

/-- Evaluating `RETURN` pops the top Dump frame `(s', e', c')` and pushes return value `v`. -/
theorem secdStep_return (v : Val) (s s' : Stack) (e e' : Env) (c c' : Code) (d : Dump) :
    SECDStep ⟨v :: s, e, .RETURN :: c, ⟨s', e', c'⟩ :: d⟩ ⟨v :: s', e', c', d⟩ := rfl

/-- Evaluating `ADD` pops `n₂` then `n₁` and pushes `n₁ + n₂`. -/
theorem secdStep_add (n₁ n₂ : Nat) (s : Stack) (e : Env) (c : Code) (d : Dump) :
    SECDStep ⟨.vNat n₂ :: .vNat n₁ :: s, e, .ADD :: c, d⟩
      ⟨.vNat (n₁ + n₂) :: s, e, c, d⟩ := rfl

/-- Evaluating `SUB` pops `n₂` then `n₁` and pushes `n₁ - n₂`. -/
theorem secdStep_sub (n₁ n₂ : Nat) (s : Stack) (e : Env) (c : Code) (d : Dump) :
    SECDStep ⟨.vNat n₂ :: .vNat n₁ :: s, e, .SUB :: c, d⟩
      ⟨.vNat (n₁ - n₂) :: s, e, c, d⟩ := rfl

/-- Evaluating `BRANCH cT cE` on `0` prepends `cT` to the remaining control list `c`. -/
theorem secdStep_branch_zero (s : Stack) (e : Env) (cT cE c : Code) (d : Dump) :
    SECDStep ⟨.vNat 0 :: s, e, .BRANCH cT cE :: c, d⟩ ⟨s, e, cT ++ c, d⟩ := rfl

/-- Evaluating `BRANCH cT cE` on `n + 1` prepends `cE` to the remaining control list `c`. -/
theorem secdStep_branch_succ (n : Nat) (s : Stack) (e : Env) (cT cE c : Code) (d : Dump) :
    SECDStep ⟨.vNat (n + 1) :: s, e, .BRANCH cT cE :: c, d⟩ ⟨s, e, cE ++ c, d⟩ := rfl

end PNP.Landin64SECDMachineCore
