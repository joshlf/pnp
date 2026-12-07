/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HVK98SessionTypesDualityCore

/-!
# Linear Polarized Channels, Binary Session Processes, & Linear Typing (Honda–Vasconcelos–Kubo 1998)

This module establishes the second layer of a four-module formalization of binary session types
following Kohei Honda, Vasco T. Vasconcelos, and Makoto Kubo (*"Language primitives and type
discipline for structured communication-based programming"*, ESOP '98, LNCS 1381, pp. 122–138,
1998, `doi:10.1007/bfb0053567`), using Vasconcelos's (2012) polarized dual-endpoint discipline.

## Contents

1. **Polarized Channel Endpoints (`Polarity`, `Endpoint`):** Binary session channels `c : Channel`
   have two opposite endpoints `⟨c, .pos⟩` (`c⁺`) and `⟨c, .neg⟩` (`c⁻`) with involution
   `Endpoint.dual`, irreflexivity (`dual_ne_self`), and injectivity.
2. **Binary Session `π`-Process Syntax (`Proc`):** Inactive process `inact`, value output `send`,
   typed value input `recv`, label selection `select`, external branching `branch`, conditional
   branching `cond`, parallel composition `par`, and dual-endpoint channel restriction `res`,
   together with structural size, capture-free value substitution (`substProc`), and free-endpoint /
   free-channel predicates (`freeEnd`, `freeChan`).
3. **Structural Congruence (`StructCong`), Labeled & Closed Operational Reduction (`LStep`, `Step`,
   `StepStar`), & Executable Stepper (`stepEvalL`, `stepEval`, `runFuel`):** Full commutative
   monoid laws for `par`, restriction swapping/garbage-collection/scope-extrusion, synchronous
   dual-endpoint value and label communication closing under `res c` into internal `τ`-reductions
   (`Step := LStep .tau`), and a sound computable stepper (`stepEval_sound`, `runFuel_sound`).
4. **Runtime Protocol Error Predicate (`DirectError`, `HasCommError`):** Explicit operational
   characterization of all communication faults: send/send, recv/recv, select/select,
   branch/branch, cross-kind mismatches (send/select, send/branch, recv/select, recv/branch),
   payload-type mismatch, missing branch label, stuck send/conditional expressions, and linear
   endpoint aliasing (duplicate head usage of the same endpoint), closed under parallel
   composition, channel restriction, and structural congruence.
5. **Linear Channel Typing Contexts (`SEnv`, `Split`, `Balanced`, `EndWeaken`, `CtxStep`) & Linear
   Process Typing (`HasProcType`):** Choice-free computable linear context splitting (`SplitAt`,
   `Split`), commutativity, associativity, `end`-only weakening (`hasProcType_endWeaken`),
   free-endpoint strengthening (`hasProcType_freeEnd_strengthen`), value-substitution preservation
   (`hasProcType_subst`), and active-endpoint inversion (`hasProcType_headEndpoint_active`).

## Prior Art & Scope

The polarized dual-endpoint presentation follows Vasconcelos (2012), building directly on
Honda (1993) and Honda–Vasconcelos–Kubo (1998), and aligns with prior mechanizations by Thiemann,
Rouvoet, Hinrichsen–Bengtson–Krebbers (`Actris`), and community Lean developments (`cslib`).
Channels carry first-order base values (`Val`) and branch labels (`Label`); session delegation
(passing channels over channels) and recursive processes are outside this module's scope.
-/

namespace PNP.HVK98LinearChannelProcessCore

open PNP.HVK98SessionTypesDualityCore

/-! ## Section 1: Polarized Session Channel Endpoints -/

/-- Channel identifier for a binary session connecting two polarized endpoints. -/
abbrev Channel := Nat

/-- Endpoint polarity distinguishing the two complementary ends (`c⁺` and `c⁻`) of a channel. -/
inductive Polarity : Type where
  -- Positive endpoint polarity (`c⁺`).
  | pos : Polarity
  -- Negative endpoint polarity (`c⁻`).
  | neg : Polarity
  deriving DecidableEq, Repr, BEq

/-- Flips an endpoint polarity between `pos` and `neg`. -/
def Polarity.flip : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

/-- Polarity flipping is an involution. -/
@[simp] theorem Polarity.flip_flip (p : Polarity) : p.flip.flip = p := by
  cases p <;> rfl

/-- No polarity equals its flip. -/
theorem Polarity.flip_ne_self (p : Polarity) : p.flip ≠ p := by
  cases p <;> simp [Polarity.flip]

/-- A polarized binary session channel endpoint (`c⁺` or `c⁻`). -/
structure Endpoint : Type where
  -- Underlying session channel identifier.
  chan : Channel
  -- Polarity (`pos` or `neg`) selecting one side of the binary session.
  pol  : Polarity
  deriving DecidableEq, Repr, BEq

/-- Complementary opposite endpoint of `k` on the same channel (`(c⁺).dual = c⁻`). -/
def Endpoint.dual (k : Endpoint) : Endpoint :=
  ⟨k.chan, k.pol.flip⟩

/-- Endpoint dualization is an involution. -/
@[simp] theorem Endpoint.dual_dual (k : Endpoint) : k.dual.dual = k := by
  cases k with
  | mk c p => simp [Endpoint.dual]

/-- Every endpoint is distinct from its opposite endpoint. -/
theorem Endpoint.dual_ne_self (k : Endpoint) : k.dual ≠ k := by
  cases k with
  | mk c p =>
      intro h
      injection h with _ hp
      exact Polarity.flip_ne_self p hp

/-- Endpoint dualization preserves the underlying channel identifier. -/
@[simp] theorem Endpoint.dual_chan (k : Endpoint) : k.dual.chan = k.chan := rfl

/-- Endpoint dualization is injective. -/
theorem Endpoint.dual_injective {k₁ k₂ : Endpoint} (h : k₁.dual = k₂.dual) : k₁ = k₂ := by
  have := congrArg Endpoint.dual h
  simpa using this

/-- Positive endpoint constructor `c⁺`. -/
abbrev epPos (c : Channel) : Endpoint := ⟨c, .pos⟩

/-- Negative endpoint constructor `c⁻`. -/
abbrev epNeg (c : Channel) : Endpoint := ⟨c, .neg⟩

/-- Positive and negative endpoints of the same channel are duals. -/
@[simp] theorem epPos_dual (c : Channel) : (epPos c).dual = epNeg c := rfl

/-- Negative and positive endpoints of the same channel are duals. -/
@[simp] theorem epNeg_dual (c : Channel) : (epNeg c).dual = epPos c := rfl

/-! ## Section 2: Binary Session `π`-Process Syntax, Substitution, & Free Names -/

/-- Binary session `π`-calculus processes with polarized channel endpoints and typed receives. -/
inductive Proc : Type where
  -- Terminated inactive process (`0`).
  | inact  : Proc
  -- Value output `k!⟨e⟩.P`: evaluate `e`, transmit on `k`, continue as `P`.
  | send   : Endpoint → Expr → Proc → Proc
  -- Typed value input `k?(x : T).P`: receive a value of base type `T` on `k`, bind `x` in `P`.
  | recv   : Endpoint → Var → BaseTy → Proc → Proc
  -- Internal label selection `k ◁ l.P`: send label `l` on `k` and continue as `P`.
  | select : Endpoint → Label → Proc → Proc
  -- External label branching `k ▷ {l_i : P_i}`: offer labeled process continuations on `k`.
  | branch : Endpoint → List (Label × Proc) → Proc
  -- Conditional branching `if e then P else Q`.
  | cond   : Expr → Proc → Proc → Proc
  -- Parallel composition `P | Q`.
  | par    : Proc → Proc → Proc
  -- Session channel restriction `(ν c⁺ c⁻) P` binding both polarized endpoints of channel `c`.
  | res    : Channel → Proc → Proc
  deriving Repr

/-- Structural size of a process term, used for well-founded induction over branching lists. -/
def Proc.size : Proc → Nat
  | .inact => 1
  | .send _ _ P => 1 + P.size
  | .recv _ _ _ P => 1 + P.size
  | .select _ _ P => 1 + P.size
  | .branch _ bs => 1 + sizeBranches bs
  | .cond _ P Q => 1 + P.size + Q.size
  | .par P Q => 1 + P.size + Q.size
  | .res _ P => 1 + P.size
where
  -- Sum of branch process sizes plus one per branch entry.
  sizeBranches : List (Label × Proc) → Nat
    | [] => 0
    | (_, P) :: rest => 1 + P.size + sizeBranches rest

/-- Capture-free substitution of closed value `v` for value variable `x` in process `P`,
respecting variable shadowing at `recv k y T Q` when `y = x`. -/
def substProc (x : Var) (v : Val) : Proc → Proc
  | .inact => .inact
  | .send k e P => .send k (substExpr x v e) (substProc x v P)
  | .recv k y T P => if y = x then .recv k y T P else .recv k y T (substProc x v P)
  | .select k l P => .select k l (substProc x v P)
  | .branch k bs => .branch k (substBranches x v bs)
  | .cond e P Q => .cond (substExpr x v e) (substProc x v P) (substProc x v Q)
  | .par P Q => .par (substProc x v P) (substProc x v Q)
  | .res c P => .res c (substProc x v P)
where
  -- Pointwise value substitution across a list of labeled process branches.
  substBranches (x : Var) (v : Val) : List (Label × Proc) → List (Label × Proc)
    | [] => []
    | (l, P) :: rest => (l, substProc x v P) :: substBranches x v rest

/-- `substProc.substBranches` coincides with mapping `substProc x v` over branch bodies. -/
theorem substBranches_eq_map (x : Var) (v : Val) (bs : List (Label × Proc)) :
    substProc.substBranches x v bs = bs.map (fun p => (p.1, substProc x v p.2)) := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with
      | mk l P => simp only [substProc.substBranches, List.map_cons, ih]

/-- Label lookup commutes with value substitution across process branches. -/
theorem lookupBranch_substBranches (x : Var) (v : Val) (l : Label) (bs : List (Label × Proc)) :
    lookupBranch l (substProc.substBranches x v bs) =
      (lookupBranch l bs).map (substProc x v) := by
  rw [substBranches_eq_map, lookupBranch_map]

/-- Boolean check whether polarized endpoint `k` occurs free in process `P`. -/
def freeEnd (k : Endpoint) : Proc → Bool
  | .inact => false
  | .send k' _ P => decide (k' = k) || freeEnd k P
  | .recv k' _ _ P => decide (k' = k) || freeEnd k P
  | .select k' _ P => decide (k' = k) || freeEnd k P
  | .branch k' bs => decide (k' = k) || freeEndBranches k bs
  | .cond _ P Q => freeEnd k P || freeEnd k Q
  | .par P Q => freeEnd k P || freeEnd k Q
  | .res c P => if c = k.chan then false else freeEnd k P
where
  -- Checks whether `k` occurs free in any branch continuation of `bs`.
  freeEndBranches (k : Endpoint) : List (Label × Proc) → Bool
    | [] => false
    | (_, P) :: rest => freeEnd k P || freeEndBranches k rest

/-- Boolean check whether either polarized endpoint of channel `c` occurs free in process `P`. -/
def freeChan (c : Channel) (P : Proc) : Bool :=
  freeEnd (epPos c) P || freeEnd (epNeg c) P

/-- If `freeEndBranches k bs = false` and `(l, P) ∈ bs`, then `freeEnd k P = false`. -/
theorem freeEnd_of_mem_branches_false {k : Endpoint} {l : Label} {P : Proc}
    {bs : List (Label × Proc)}
    (hbr : freeEnd.freeEndBranches k bs = false) (hmem : (l, P) ∈ bs) :
    freeEnd k P = false := by
  induction bs with
  | nil => cases hmem
  | cons hd tl ih =>
      cases hd with
      | mk l' P' =>
          simp only [freeEnd.freeEndBranches, Bool.or_eq_false_iff] at hbr
          rcases List.mem_cons.mp hmem with heq | htl
          · injection heq with _ hP
            subst hP
            exact hbr.1
          · exact ih hbr.2 htl

/-- If `freeChan c P = false`, then both `epPos c` and `epNeg c` are absent from `P`. -/
theorem freeEnd_of_freeChan_false {c : Channel} {P : Proc} (h : freeChan c P = false) :
    freeEnd (epPos c) P = false ∧ freeEnd (epNeg c) P = false := by
  simpa [freeChan, Bool.or_eq_false_iff] using h

/-- Value substitution never alters the free polarized endpoints of a process. -/
theorem freeEnd_substProc (k : Endpoint) (x : Var) (v : Val) (P : Proc) :
    freeEnd k (substProc x v P) = freeEnd k P := by
  have hmut :
      ∀ n,
        (∀ P : Proc, P.size ≤ n → freeEnd k (substProc x v P) = freeEnd k P) ∧
        (∀ bs : List (Label × Proc), Proc.size.sizeBranches bs ≤ n →
          freeEnd.freeEndBranches k (substProc.substBranches x v bs) =
            freeEnd.freeEndBranches k bs) := by
    intro n
    induction n with
    | zero =>
        constructor
        · intro P hsz; cases P <;> simp [Proc.size] at hsz
        · intro bs hsz
          cases bs with
          | nil => rfl
          | cons hd tl => cases hd; simp [Proc.size.sizeBranches] at hsz
    | succ n ih =>
        constructor
        · intro P hsz
          cases P with
          | inact => rfl
          | send k' e P' =>
              simp only [Proc.size] at hsz
              simp [substProc, freeEnd, ih.1 P' (by omega)]
          | recv k' y T P' =>
              simp only [Proc.size] at hsz
              simp only [substProc]
              by_cases h : y = x
              · simp [h]
              · simp [h, freeEnd, ih.1 P' (by omega)]
          | select k' l P' =>
              simp only [Proc.size] at hsz
              simp [substProc, freeEnd, ih.1 P' (by omega)]
          | branch k' bs =>
              simp only [Proc.size] at hsz
              simp [substProc, freeEnd, ih.2 bs (by omega)]
          | cond e P₁ P₂ =>
              simp only [Proc.size] at hsz
              simp [substProc, freeEnd, ih.1 P₁ (by omega), ih.1 P₂ (by omega)]
          | par P₁ P₂ =>
              simp only [Proc.size] at hsz
              simp [substProc, freeEnd, ih.1 P₁ (by omega), ih.1 P₂ (by omega)]
          | res c P' =>
              simp only [Proc.size] at hsz
              simp [substProc, freeEnd, ih.1 P' (by omega)]
        · intro bs hsz
          cases bs with
          | nil => rfl
          | cons hd tl =>
              cases hd with
              | mk l P' =>
                  simp only [Proc.size.sizeBranches] at hsz
                  simp [substProc.substBranches, freeEnd.freeEndBranches,
                    ih.1 P' (by omega), ih.2 tl (by omega)]
  exact (hmut P.size).1 P (Nat.le_refl _)

/-- Value substitution never alters the free channels of a process. -/
theorem freeChan_substProc (c : Channel) (x : Var) (v : Val) (P : Proc) :
    freeChan c (substProc x v P) = freeChan c P := by
  simp [freeChan, freeEnd_substProc]

/-! ## Section 3: Structural Congruence, Operational Reduction, & Executable Stepper -/

/-- Structural congruence `P ≡ Q` for the binary session `π`-calculus (Honda–Vasconcelos–Kubo
1998): commutative monoid for `par`/`inact`, restriction commutativity, inactive restriction
garbage collection, and scope extrusion. -/
inductive StructCong : Proc → Proc → Prop where
  -- Reflexivity: `P ≡ P`.
  | refl (P : Proc) : StructCong P P
  -- Symmetry: `P ≡ Q → Q ≡ P`.
  | symm {P Q : Proc} : StructCong P Q → StructCong Q P
  -- Transitivity: `P ≡ Q → Q ≡ R → P ≡ R`.
  | trans {P Q R : Proc} : StructCong P Q → StructCong Q R → StructCong P R
  -- Congruence under parallel composition.
  | parCong {P₁ P₂ Q₁ Q₂ : Proc} :
      StructCong P₁ P₂ → StructCong Q₁ Q₂ → StructCong (.par P₁ Q₁) (.par P₂ Q₂)
  -- Congruence under channel restriction.
  | resCong {c : Channel} {P Q : Proc} :
      StructCong P Q → StructCong (.res c P) (.res c Q)
  -- Left unit of parallel composition: `0 | P ≡ P`.
  | parInactL (P : Proc) : StructCong (.par .inact P) P
  -- Right unit of parallel composition: `P | 0 ≡ P`.
  | parInactR (P : Proc) : StructCong (.par P .inact) P
  -- Commutativity of parallel composition: `P | Q ≡ Q | P`.
  | parComm (P Q : Proc) : StructCong (.par P Q) (.par Q P)
  -- Associativity of parallel composition: `(P | Q) | R ≡ P | (Q | R)`.
  | parAssoc (P Q R : Proc) : StructCong (.par (.par P Q) R) (.par P (.par Q R))
  -- Commutativity of nested channel restrictions: `(ν c₁) (ν c₂) P ≡ (ν c₂) (ν c₁) P`.
  | resSwap (c₁ c₂ : Channel) (P : Proc) : StructCong (.res c₁ (.res c₂ P)) (.res c₂ (.res c₁ P))
  -- Garbage collection of an unused restriction over `0`: `(ν c) 0 ≡ 0`.
  | resInact (c : Channel) : StructCong (.res c .inact) .inact
  -- Scope extrusion: `((ν c) P) | Q ≡ (ν c) (P | Q)` whenever `c` is not free in `Q`.
  | scopeExtrude {c : Channel} {P Q : Proc} :
      freeChan c Q = false → StructCong (.par (.res c P) Q) (.res c (.par P Q))

/-- Synchronous binary communication kind exchanged across dual polarized endpoints. -/
inductive CommAct : Type where
  -- Value exchange of base type `T`.
  | msg : BaseTy → CommAct
  -- Label selection/branching on label `l`.
  | bra : Label → CommAct
  deriving DecidableEq, Repr, BEq

/-- Observable reduction label distinguishing internal silent (`τ`) steps (conditionals and
closed-channel synchronizations under `ν c`) from open-channel communications on a free channel. -/
inductive RedAct : Type where
  -- Internal silent reduction step (`τ`).
  | tau  : RedAct
  -- Open communication on channel `c` where endpoint `⟨c, p⟩` acts as sender/selector.
  | comm : Channel → Polarity → CommAct → RedAct
  deriving DecidableEq, Repr, BEq

/-- Extracts the channel identifier of an open communication label, or `none` for `τ`. -/
def RedAct.chan : RedAct → Option Channel
  | .tau => none
  | .comm c _ _ => some c

/-- Action observed by the sender/selector endpoint for a `CommAct`. -/
def CommAct.senderTrace : CommAct → TraceAction
  | .msg T => .sendAct T
  | .bra l => .selAct l

/-- Action observed by the receiver/brancher endpoint for a `CommAct`. -/
def CommAct.receiverTrace : CommAct → TraceAction
  | .msg T => .recvAct T
  | .bra l => .braAct l

/-- The receiver trace action is always the exact dual of the sender trace action. -/
@[simp] theorem CommAct.receiverTrace_eq_dual (k : CommAct) :
    k.receiverTrace = k.senderTrace.dual := by
  cases k <;> rfl

/-- Labeled single-step operational reduction `P --a--> Q` of binary session processes:
- `sendRecv` / `selBranch`: synchronous value/label exchange across dual endpoints `⟨c, p⟩` and
  `⟨c, p.flip⟩`, labeled by `.comm c p ...`.
- `resClose`: binding channel `c` via `ν(c⁺, c⁻)` closes a `.comm c` synchronization into a
  silent internal `τ`-step (`Step`).
- `resPass`: any reduction not targeting `c` passes freely under `res c`.
- `condTrue` / `condFalse`, `parL`, `struct`: conditionals, parallel context, structural
  congruence closure. -/
inductive LStep : RedAct → Proc → Proc → Prop where
  -- Synchronous value communication across dual endpoints `⟨c, p⟩` and `⟨c, p.flip⟩`.
  | sendRecv {c : Channel} {p : Polarity} {e : Expr} {v : Val} {x : Var}
      {T : BaseTy} {P Q : Proc} :
      evalExpr e = some v →
      v.ty = T →
      LStep (.comm c p (.msg T))
        (.par (.send ⟨c, p⟩ e P) (.recv ⟨c, p.flip⟩ x T Q))
        (.par P (substProc x v Q))
  -- Synchronous label selection/branching across dual endpoints `⟨c, p⟩` and `⟨c, p.flip⟩`.
  | selBranch {c : Channel} {p : Polarity} {l : Label} {P Q : Proc}
      {bs : List (Label × Proc)} :
      lookupBranch l bs = some Q →
      LStep (.comm c p (.bra l))
        (.par (.select ⟨c, p⟩ l P) (.branch ⟨c, p.flip⟩ bs))
        (.par P Q)
  -- Conditional taking the `true` branch (`τ`-step).
  | condTrue {e : Expr} {P Q : Proc} :
      evalExpr e = some (.bool true) →
      LStep .tau (.cond e P Q) P
  -- Conditional taking the `false` branch (`τ`-step).
  | condFalse {e : Expr} {P Q : Proc} :
      evalExpr e = some (.bool false) →
      LStep .tau (.cond e P Q) Q
  -- Reduction on the left side of a parallel composition.
  | parL {a : RedAct} {P P' Q : Proc} :
      LStep a P P' → LStep a (.par P Q) (.par P' Q)
  -- Channel restriction closes a communication on `c` into an internal `τ`-reduction.
  | resClose {c : Channel} {p : Polarity} {k : CommAct} {P P' : Proc} :
      LStep (.comm c p k) P P' → LStep .tau (.res c P) (.res c P')
  -- Reduction not targeting channel `c` passes through `res c`.
  | resPass {a : RedAct} {c : Channel} {P P' : Proc} :
      a.chan ≠ some c → LStep a P P' → LStep a (.res c P) (.res c P')
  -- Reduction closed under structural congruence.
  | struct {a : RedAct} {P P' Q' Q : Proc} :
      StructCong P P' → LStep a P' Q' → StructCong Q' Q → LStep a P Q

/-- Reduction on the right side of a parallel composition, derived via `parComm`. -/
theorem LStep.parR {a : RedAct} {P Q Q' : Proc} (h : LStep a Q Q') :
    LStep a (.par P Q) (.par P Q') :=
  LStep.struct (.parComm P Q) (.parL h) (.parComm Q' P)

/-- Standard internal (closed-channel / silent) single-step operational reduction `P ⟶ Q`. -/
abbrev Step (P Q : Proc) : Prop := LStep .tau P Q

/-- Internal reduction lifts under channel restriction (`Step P P' → Step (res c P) (res c P')`). -/
theorem Step.res {c : Channel} {P P' : Proc} (h : Step P P') : Step (.res c P) (.res c P') :=
  LStep.resPass (by simp [RedAct.chan]) h

/-- Reflexive-transitive closure `P ⟶* Q` of internal operational process reduction. -/
inductive StepStar : Proc → Proc → Prop where
  -- Zero-step reduction (`P ⟶* P`).
  | refl (P : Proc) : StepStar P P
  -- Prepending a single internal reduction step.
  | step {P Q R : Proc} : Step P Q → StepStar Q R → StepStar P R

/-- Single internal step embeds into multi-step reduction. -/
theorem StepStar.single {P Q : Proc} (h : Step P Q) : StepStar P Q :=
  .step h (.refl Q)

/-- Transitivity of multi-step reduction `⟶*`. -/
theorem StepStar.trans {P Q R : Proc} (h₁ : StepStar P Q) (h₂ : StepStar Q R) : StepStar P R := by
  induction h₁ with
  | refl => exact h₂
  | step hst _ ih => exact .step hst (ih h₂)

/-- Multi-step internal reduction lifts into the left branch of a parallel composition. -/
theorem StepStar.parL {P P' Q : Proc} (h : StepStar P P') : StepStar (.par P Q) (.par P' Q) := by
  induction h with
  | refl => exact .refl _
  | step hst _ ih => exact .step (.parL hst) ih

/-- Multi-step internal reduction lifts into the right branch of a parallel composition. -/
theorem StepStar.parR {P Q Q' : Proc} (h : StepStar Q Q') : StepStar (.par P Q) (.par P Q') := by
  induction h with
  | refl => exact .refl _
  | step hst _ ih => exact .step (.parR hst) ih

/-- Multi-step internal reduction lifts under channel restriction. -/
theorem StepStar.res {c : Channel} {P P' : Proc} (h : StepStar P P') :
    StepStar (.res c P) (.res c P') := by
  induction h with
  | refl => exact .refl _
  | step hst _ ih => exact .step (Step.res hst) ih

/-- Direct binary-session synchronization check between two adjacent parallel processes. -/
def stepEvalDirect : Proc → Proc → Option (RedAct × Proc)
  | .send k e P, .recv k' x T Q =>
      if k' = k.dual then
        match evalExpr e with
        | some v =>
            if v.ty = T then some (.comm k.chan k.pol (.msg T), .par P (substProc x v Q))
            else none
        | none => none
      else none
  | .recv k' x T Q, .send k e P =>
      if k' = k.dual then
        match evalExpr e with
        | some v =>
            if v.ty = T then some (.comm k.chan k.pol (.msg T), .par (substProc x v Q) P)
            else none
        | none => none
      else none
  | .select k l P, .branch k' bs =>
      if k' = k.dual then
        match lookupBranch l bs with
        | some Q => some (.comm k.chan k.pol (.bra l), .par P Q)
        | none => none
      else none
  | .branch k' bs, .select k l P =>
      if k' = k.dual then
        match lookupBranch l bs with
        | some Q => some (.comm k.chan k.pol (.bra l), .par Q P)
        | none => none
      else none
  | _, _ => none

/-- Soundness of `stepEvalDirect`: every direct synchronization produces a valid `LStep`. -/
theorem stepEvalDirect_sound {P Q R : Proc} {a : RedAct}
    (h : stepEvalDirect P Q = some (a, R)) : LStep a (.par P Q) R := by
  cases P <;> cases Q <;> simp only [stepEvalDirect] at h <;> try cases h
  · rename_i k e P' k' x T Q'
    by_cases hk : k' = k.dual
    · subst hk
      simp only [↓reduceIte] at h
      cases he : evalExpr e with
      | none => simp [he] at h
      | some v =>
          simp only [he] at h
          by_cases hty : v.ty = T
          · simp only [hty, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact LStep.sendRecv he hty
          · simp [hty] at h
    · simp [hk] at h
  · rename_i k' x T Q' k e P'
    by_cases hk : k' = k.dual
    · subst hk
      simp only [↓reduceIte] at h
      cases he : evalExpr e with
      | none => simp [he] at h
      | some v =>
          simp only [he] at h
          by_cases hty : v.ty = T
          · simp only [hty, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact LStep.struct (.parComm _ _) (LStep.sendRecv he hty) (.parComm _ _)
          · simp [hty] at h
    · simp [hk] at h
  · rename_i k l P' k' bs
    by_cases hk : k' = k.dual
    · subst hk
      simp only [↓reduceIte] at h
      cases hlk : lookupBranch l bs with
      | none => simp [hlk] at h
      | some Q' =>
          simp only [hlk, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact LStep.selBranch hlk
    · simp [hk] at h
  · rename_i k' bs k l P'
    by_cases hk : k' = k.dual
    · subst hk
      simp only [↓reduceIte] at h
      cases hlk : lookupBranch l bs with
      | none => simp [hlk] at h
      | some Q' =>
          simp only [hlk, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact LStep.struct (.parComm _ _) (LStep.selBranch hlk) (.parComm _ _)
    · simp [hk] at h

/-- Deterministic computable labeled single-step evaluator for binary session processes. -/
def stepEvalL : Proc → Option (RedAct × Proc)
  | .cond e P Q =>
      match evalExpr e with
      | some (.bool true) => some (.tau, P)
      | some (.bool false) => some (.tau, Q)
      | _ => none
  | .par P Q =>
      match stepEvalDirect P Q with
      | some res => some res
      | none =>
          match stepEvalL P with
          | some (a, P') => some (a, .par P' Q)
          | none =>
              match stepEvalL Q with
              | some (a, Q') => some (a, .par P Q')
              | none => none
  | .res c P =>
      match stepEvalL P with
      | some (.comm c' p k, P') =>
          if c' = c then some (.tau, .res c P')
          else some (.comm c' p k, .res c P')
      | some (.tau, P') => some (.tau, .res c P')
      | none => none
  | _ => none

/-- Soundness of `stepEvalL`: every `stepEvalL P = some (a, Q)` produces a valid `LStep a P Q`. -/
theorem stepEvalL_sound {P Q : Proc} {a : RedAct}
    (h : stepEvalL P = some (a, Q)) : LStep a P Q := by
  have hmain : ∀ n (P : Proc), P.size ≤ n →
      ∀ a Q, stepEvalL P = some (a, Q) → LStep a P Q := by
    intro n
    induction n with
    | zero =>
        intro P hsz
        cases P <;> simp [Proc.size] at hsz
    | succ n ih =>
        intro P hsz a Q h
        cases P with
        | inact => simp [stepEvalL] at h
        | send _ _ _ => simp [stepEvalL] at h
        | recv _ _ _ _ => simp [stepEvalL] at h
        | select _ _ _ => simp [stepEvalL] at h
        | branch _ _ => simp [stepEvalL] at h
        | cond e P₁ P₂ =>
            simp only [stepEvalL] at h
            cases he : evalExpr e with
            | none => simp [he] at h
            | some v =>
                cases v with
                | bool b =>
                    cases b
                    · simp only [he, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact .condFalse he
                    · simp only [he, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact .condTrue he
                | _ => simp [he] at h
        | par P₁ P₂ =>
            simp only [Proc.size] at hsz
            simp only [stepEvalL] at h
            cases hd : stepEvalDirect P₁ P₂ with
            | some res =>
                simp only [hd, Option.some.injEq] at h
                subst h
                exact stepEvalDirect_sound hd
            | none =>
                simp only [hd] at h
                cases h₁ : stepEvalL P₁ with
                | some res₁ =>
                    cases res₁ with
                    | mk a₁ P₁' =>
                        simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        exact .parL (ih P₁ (by omega) a₁ P₁' h₁)
                | none =>
                    simp only [h₁] at h
                    cases h₂ : stepEvalL P₂ with
                    | none => simp [h₂] at h
                    | some res₂ =>
                        cases res₂ with
                        | mk a₂ P₂' =>
                            simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl⟩
                            exact LStep.parR (ih P₂ (by omega) a₂ P₂' h₂)
        | res c P' =>
            simp only [Proc.size] at hsz
            simp only [stepEvalL] at h
            cases hs : stepEvalL P' with
            | none => simp [hs] at h
            | some res =>
                cases res with
                | mk a' P'' =>
                    have hsub := ih P' (by omega) a' P'' hs
                    cases a' with
                    | tau =>
                        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        exact Step.res hsub
                    | comm c' p k =>
                        simp only [hs] at h
                        by_cases hc : c' = c
                        · subst hc
                          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          exact LStep.resClose hsub
                        · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          exact LStep.resPass (by simp [RedAct.chan, hc]) hsub
  exact hmain P.size P (Nat.le_refl _) a Q h

/-- Computable single-step internal (`τ`) process evaluator. -/
def stepEval (P : Proc) : Option Proc :=
  match stepEvalL P with
  | some (.tau, Q) => some Q
  | _ => none

/-- Soundness of `stepEval`: every `stepEval P = some Q` yields a valid `Step P Q`. -/
theorem stepEval_sound {P Q : Proc} (h : stepEval P = some Q) : Step P Q := by
  simp only [stepEval] at h
  cases hs : stepEvalL P with
  | none => simp [hs] at h
  | some res =>
      cases res with
      | mk a Q' =>
          cases a with
          | tau =>
              simp only [hs, Option.some.injEq] at h
              subst h
              exact stepEvalL_sound hs
          | comm _ _ _ => simp [hs] at h

/-- Fuel-bounded computable multi-step runner iterating `stepEval` until termination or fuel 0. -/
def runFuel : Nat → Proc → Proc
  | 0, P => P
  | n + 1, P =>
      match stepEval P with
      | some P' => runFuel n P'
      | none => P

/-- Soundness of `runFuel`: every fuel-bounded execution trace is a valid `StepStar` derivation. -/
theorem runFuel_sound (n : Nat) (P : Proc) : StepStar P (runFuel n P) := by
  induction n generalizing P with
  | zero => exact .refl P
  | succ n ih =>
      simp only [runFuel]
      cases hs : stepEval P with
      | none => exact .refl P
      | some P' => exact .step (stepEval_sound hs) (ih P')

/-! ## Section 4: Explicit Runtime Communication Errors (`DirectError`, `HasCommError`) -/

/-- Predicate characterizing processes whose immediate top-level communication head acts on
polarized endpoint `k`. -/
def IsHeadEndpoint (k : Endpoint) : Proc → Prop
  | .send k' _ _ => k' = k
  | .recv k' _ _ _ => k' = k
  | .select k' _ _ => k' = k
  | .branch k' _ => k' = k
  | _ => False

/-- Direct (top-level) runtime communication and protocol faults in a binary session process:
covers all dual-endpoint direction/kind mismatches, payload-type mismatch, missing branch labels,
stuck payload/guard expressions, and linear endpoint duplication (aliasing). -/
inductive DirectError : Proc → Prop where
  -- Send/send clash on dual endpoints `k` and `k.dual`.
  | sendSend (k : Endpoint) (e₁ e₂ : Expr) (P₁ P₂ : Proc) :
      DirectError (.par (.send k e₁ P₁) (.send k.dual e₂ P₂))
  -- Receive/receive deadlock clash on dual endpoints `k` and `k.dual`.
  | recvRecv (k : Endpoint) (x₁ x₂ : Var) (T₁ T₂ : BaseTy) (P₁ P₂ : Proc) :
      DirectError (.par (.recv k x₁ T₁ P₁) (.recv k.dual x₂ T₂ P₂))
  -- Selection/selection clash on dual endpoints `k` and `k.dual`.
  | selectSelect (k : Endpoint) (l₁ l₂ : Label) (P₁ P₂ : Proc) :
      DirectError (.par (.select k l₁ P₁) (.select k.dual l₂ P₂))
  -- Branch/branch clash on dual endpoints `k` and `k.dual`.
  | branchBranch (k : Endpoint) (bs₁ bs₂ : List (Label × Proc)) :
      DirectError (.par (.branch k bs₁) (.branch k.dual bs₂))
  -- Cross-kind mismatch: send paired with select.
  | sendSelect (k : Endpoint) (e : Expr) (l : Label) (P₁ P₂ : Proc) :
      DirectError (.par (.send k e P₁) (.select k.dual l P₂))
  -- Cross-kind mismatch: send paired with branch.
  | sendBranch (k : Endpoint) (e : Expr) (P₁ : Proc) (bs : List (Label × Proc)) :
      DirectError (.par (.send k e P₁) (.branch k.dual bs))
  -- Cross-kind mismatch: receive paired with select.
  | recvSelect (k : Endpoint) (x : Var) (T : BaseTy) (l : Label) (P₁ P₂ : Proc) :
      DirectError (.par (.recv k x T P₁) (.select k.dual l P₂))
  -- Cross-kind mismatch: receive paired with branch.
  | recvBranch (k : Endpoint) (x : Var) (T : BaseTy) (P₁ : Proc) (bs : List (Label × Proc)) :
      DirectError (.par (.recv k x T P₁) (.branch k.dual bs))
  -- Payload-type mismatch: sent value's runtime type differs from receiver's expected base type.
  | payloadMismatch {k : Endpoint} {e : Expr} {v : Val} {x : Var} {T : BaseTy} {P Q : Proc} :
      evalExpr e = some v →
      v.ty ≠ T →
      DirectError (.par (.send k e P) (.recv k.dual x T Q))
  -- Missing branch label: selected label `l` is not offered by the dual `branch`.
  | missingLabel {k : Endpoint} {l : Label} {P : Proc} {bs : List (Label × Proc)} :
      lookupBranch l bs = none →
      DirectError (.par (.select k l P) (.branch k.dual bs))
  -- Stuck send payload expression (fails to evaluate to a closed value).
  | stuckSendExpr {k : Endpoint} {e : Expr} {P : Proc} :
      evalExpr e = none →
      DirectError (.send k e P)
  -- Stuck conditional guard (fails to evaluate to a Boolean value).
  | stuckCondExpr {e : Expr} {P Q : Proc} :
      (evalExpr e = none ∨ ∃ v, evalExpr e = some v ∧ v.ty ≠ .bool) →
      DirectError (.cond e P Q)
  -- Linear endpoint aliasing: two parallel components simultaneously act on the SAME endpoint `k`.
  | dupEndpoint {k : Endpoint} {P₁ P₂ : Proc} :
      IsHeadEndpoint k P₁ →
      IsHeadEndpoint k P₂ →
      DirectError (.par P₁ P₂)

/-- Full contextual runtime communication error predicate: `HasCommError P` holds iff `P` is
structurally congruent to a process containing a `DirectError` under parallel compositions and
channel restrictions. -/
inductive HasCommError : Proc → Prop where
  -- Direct top-level protocol or communication error.
  | direct {P : Proc} : DirectError P → HasCommError P
  -- Error inside the left component of a parallel composition.
  | parL {P Q : Proc} : HasCommError P → HasCommError (.par P Q)
  -- Error inside the right component of a parallel composition.
  | parR {P Q : Proc} : HasCommError Q → HasCommError (.par P Q)
  -- Error inside a channel restriction.
  | res {c : Channel} {P : Proc} : HasCommError P → HasCommError (.res c P)
  -- Error exposed via structural congruence.
  | struct {P Q : Proc} : StructCong P Q → HasCommError Q → HasCommError P

/-! ## Section 5: Linear Channel Typing Contexts (`SEnv`), Splitting, & Context Advancement -/

/-- Linear session typing context mapping polarized channel endpoints to optional session types. -/
abbrev SEnv := Endpoint → Option SType

/-- Empty linear session typing context (`∅`). -/
def emptySEnv : SEnv := fun _ => none

/-- Functional update setting endpoint `k` to session type `S`. -/
def updateSEnv (Γ : SEnv) (k : Endpoint) (S : SType) : SEnv :=
  fun k' => if k' = k then some S else Γ k'

/-- Removes a single endpoint `k` from `Γ` (mapping it to `none`). -/
def removeEnd (Γ : SEnv) (k : Endpoint) : SEnv :=
  fun k' => if k' = k then none else Γ k'

/-- Removes both polarized endpoints of channel `c` from `Γ`. -/
def removeChan (Γ : SEnv) (c : Channel) : SEnv :=
  fun k' => if k'.chan = c then none else Γ k'

/-- Binds both polarized endpoints of channel `c` to dual session types `S` and `dual S`. -/
def extendDual (Γ : SEnv) (c : Channel) (S : SType) : SEnv :=
  fun k' =>
    if k' = epPos c then some S
    else if k' = epNeg c then some (dual S)
    else Γ k'

/-- Reading `updateSEnv Γ k S` at `k` yields `some S`. -/
@[simp] theorem updateSEnv_eq (Γ : SEnv) (k : Endpoint) (S : SType) :
    updateSEnv Γ k S k = some S := by
  simp [updateSEnv]

/-- Reading `updateSEnv Γ k S` at `k' ≠ k` yields `Γ k'`. -/
theorem updateSEnv_ne (Γ : SEnv) {k k' : Endpoint} (S : SType) (h : k' ≠ k) :
    updateSEnv Γ k S k' = Γ k' := by
  simp [updateSEnv, h]

/-- Updating `k` twice shadows the first session type. -/
theorem updateSEnv_shadow (Γ : SEnv) (k : Endpoint) (S₁ S₂ : SType) :
    updateSEnv (updateSEnv Γ k S₁) k S₂ = updateSEnv Γ k S₂ := by
  funext k'
  by_cases h : k' = k <;> simp [updateSEnv, h]

/-- Updating two distinct endpoints `k₁ ≠ k₂` commutes. -/
theorem updateSEnv_comm (Γ : SEnv) {k₁ k₂ : Endpoint} (S₁ S₂ : SType) (h : k₁ ≠ k₂) :
    updateSEnv (updateSEnv Γ k₁ S₁) k₂ S₂ = updateSEnv (updateSEnv Γ k₂ S₂) k₁ S₁ := by
  funext k'
  by_cases h₁ : k' = k₁
  · subst h₁; simp [updateSEnv, h]
  · by_cases h₂ : k' = k₂
    · subst h₂; simp [updateSEnv, h₁]
    · simp [updateSEnv, h₁, h₂]

/-- Reading `extendDual Γ c S` at `c⁺` yields `some S`. -/
@[simp] theorem extendDual_pos (Γ : SEnv) (c : Channel) (S : SType) :
    extendDual Γ c S (epPos c) = some S := by
  simp [extendDual]

/-- Reading `extendDual Γ c S` at `c⁻` yields `some (dual S)`. -/
@[simp] theorem extendDual_neg (Γ : SEnv) (c : Channel) (S : SType) :
    extendDual Γ c S (epNeg c) = some (dual S) := by
  simp [extendDual]

/-- Reading `extendDual Γ c S` at any endpoint of a different channel `k.chan ≠ c` yields `Γ k`. -/
theorem extendDual_ne_chan (Γ : SEnv) {c : Channel} {k : Endpoint} (S : SType)
    (h : k.chan ≠ c) : extendDual Γ c S k = Γ k := by
  cases k with
  | mk c' p =>
      simp only [Endpoint.mk.injEq, extendDual]
      have hne : c' ≠ c := h
      simp [hne]

/-- `extendDual` at two distinct channels `c₁ ≠ c₂` commutes. -/
theorem extendDual_comm (Γ : SEnv) {c₁ c₂ : Channel} (S₁ S₂ : SType) (h : c₁ ≠ c₂) :
    extendDual (extendDual Γ c₁ S₁) c₂ S₂ = extendDual (extendDual Γ c₂ S₂) c₁ S₁ := by
  funext k
  by_cases hc₁ : k.chan = c₁
  · have hc₂ : k.chan ≠ c₂ := by rw [hc₁]; exact h
    rw [extendDual_ne_chan _ S₂ hc₂]
    cases k with
    | mk c' p =>
        simp only at hc₁
        subst hc₁
        cases p <;> simp [extendDual]
  · by_cases hc₂ : k.chan = c₂
    · rw [extendDual_ne_chan _ S₁ hc₁]
      cases k with
      | mk c' p =>
          simp only at hc₂
          subst hc₂
          cases p <;> simp [extendDual]
    · rw [extendDual_ne_chan _ S₂ hc₂, extendDual_ne_chan _ S₁ hc₁,
        extendDual_ne_chan _ S₁ hc₁, extendDual_ne_chan _ S₂ hc₂]

/-- `extendDual` overwrites `removeChan` on the same channel. -/
theorem extendDual_removeChan (Γ : SEnv) (c : Channel) (S : SType) :
    extendDual (removeChan Γ c) c S = extendDual Γ c S := by
  funext k
  by_cases h : k.chan = c
  · cases k with
    | mk c' p =>
        simp only at h
        subst h
        cases p <;> simp [extendDual]
  · rw [extendDual_ne_chan _ S h, extendDual_ne_chan _ S h]
    simp [removeChan, h]

/-- `removeEnd` at `k` commutes with `extendDual` on a different channel `k.chan ≠ c`. -/
theorem removeEnd_extendDual_comm (Γ : SEnv) {c : Channel} {k : Endpoint} (S : SType)
    (h : k.chan ≠ c) :
    removeEnd (extendDual Γ c S) k = extendDual (removeEnd Γ k) c S := by
  funext k'
  by_cases hk : k' = k
  · subst hk
    simp [removeEnd, extendDual_ne_chan _ S h]
  · simp only [removeEnd, hk, ite_false]
    by_cases hc : k'.chan = c
    · cases k' with
      | mk c' p =>
          simp only at hc
          subst hc
          cases p <;> simp [extendDual]
    · rw [extendDual_ne_chan _ S hc, extendDual_ne_chan _ S hc]
      simp [removeEnd, hk]

/-- `removeEnd` commutes with `updateSEnv` at distinct endpoints. -/
theorem removeEnd_updateSEnv_comm (Γ : SEnv) {k₁ k₂ : Endpoint} (S : SType) (h : k₁ ≠ k₂) :
    removeEnd (updateSEnv Γ k₁ S) k₂ = updateSEnv (removeEnd Γ k₂) k₁ S := by
  funext k'
  by_cases h₂ : k' = k₂
  · subst h₂; simp [removeEnd, updateSEnv, Ne.symm h]
  · by_cases h₁ : k' = k₁
    · subst h₁; simp [removeEnd, updateSEnv, h₂]
    · simp [removeEnd, updateSEnv, h₁, h₂]

/-- Updating both dual endpoints of channel `c` inside `extendDual Γ c S₀` produces
`extendDual Γ c S_pos` for the updated positive-polarity session type. -/
theorem updateSEnv_dual_extendDual (Γ : SEnv) (c : Channel) (p : Polarity) (S₀ S₁ : SType) :
    updateSEnv (updateSEnv (extendDual Γ c S₀) ⟨c, p⟩ S₁) ⟨c, p.flip⟩ (dual S₁) =
      extendDual Γ c (match p with | .pos => S₁ | .neg => dual S₁) := by
  funext k
  cases p
  · cases k with
    | mk c' q =>
        by_cases hc : c' = c
        · subst hc
          cases q <;> simp [updateSEnv, extendDual, Polarity.flip]
        · simp [updateSEnv, extendDual, hc]
  · cases k with
    | mk c' q =>
        by_cases hc : c' = c
        · subst hc
          cases q <;> simp [updateSEnv, extendDual, Polarity.flip, dual_dual]
        · simp [updateSEnv, extendDual, hc]

/-- An optional session type is inactive (`none` or `some .end`). -/
def IsEndOrNone : Option SType → Prop
  | none => True
  | some .end => True
  | some _ => False

/-- A session typing context `Γ` is completed (unrestricted / `end`-only) iff every endpoint in
`Γ` is either absent (`none`) or terminated (`some .end`). -/
def Completed (Γ : SEnv) : Prop :=
  ∀ k : Endpoint, IsEndOrNone (Γ k)

/-- `emptySEnv` is completed. -/
theorem completed_emptySEnv : Completed emptySEnv := fun _ => trivial

/-- `removeEnd` preserves `Completed`. -/
theorem completed_removeEnd {Γ : SEnv} (h : Completed Γ) (k : Endpoint) :
    Completed (removeEnd Γ k) := by
  intro k'
  by_cases hk : k' = k
  · simp [removeEnd, hk, IsEndOrNone]
  · simp [removeEnd, hk]; exact h k'

/-- `extendDual` with `.end` preserves `Completed`. -/
theorem completed_extendDual_end {Γ : SEnv} (h : Completed Γ) (c : Channel) :
    Completed (extendDual Γ c .end) := by
  intro k
  by_cases hc : k.chan = c
  · cases k with
    | mk c' p =>
        simp only at hc; subst hc
        cases p <;> simp [extendDual, dual, IsEndOrNone]
  · rw [extendDual_ne_chan _ .end hc]
    exact h k

/-- Pointwise `end`-only weakening (`EndWeaken Γ₁ Γ₂`): `Γ₂` agrees with `Γ₁` on every active
(and `end`) binding, and may additionally introduce `some .end` wherever `Γ₁` has `none`. -/
def EndWeaken (Γ₁ Γ₂ : SEnv) : Prop :=
  ∀ k : Endpoint,
    Γ₁ k = Γ₂ k ∨ (Γ₁ k = none ∧ Γ₂ k = some .end)

/-- Reflexivity of `EndWeaken`. -/
theorem endWeaken_refl (Γ : SEnv) : EndWeaken Γ Γ := fun _ => Or.inl rfl

/-- Transitivity of `EndWeaken`. -/
theorem endWeaken_trans {Γ₁ Γ₂ Γ₃ : SEnv} (h₁ : EndWeaken Γ₁ Γ₂) (h₂ : EndWeaken Γ₂ Γ₃) :
    EndWeaken Γ₁ Γ₃ := by
  intro k
  rcases h₁ k with h1 | ⟨h1a, h1b⟩
  · rw [h1]; exact h₂ k
  · rcases h₂ k with h2 | ⟨h2a, _⟩
    · exact Or.inr ⟨h1a, h2 ▸ h1b⟩
    · rw [h1b] at h2a; cases h2a

/-- `EndWeaken` preserves `Completed`. -/
theorem endWeaken_completed {Γ₁ Γ₂ : SEnv} (hw : EndWeaken Γ₁ Γ₂) (hc : Completed Γ₁) :
    Completed Γ₂ := by
  intro k
  rcases hw k with heq | ⟨_, h2⟩
  · rw [← heq]; exact hc k
  · rw [h2]; trivial

/-- `EndWeaken` preserves `IsEndOrNone` at any endpoint. -/
theorem endWeaken_isEndOrNone {Γ₁ Γ₂ : SEnv} (hw : EndWeaken Γ₁ Γ₂) {k : Endpoint}
    (h : IsEndOrNone (Γ₁ k)) : IsEndOrNone (Γ₂ k) := by
  rcases hw k with heq | ⟨_, h2⟩
  · rwa [← heq]
  · rw [h2]; trivial

/-- `EndWeaken` preserves any existing `some S` binding verbatim. -/
theorem endWeaken_some {Γ₁ Γ₂ : SEnv} (hw : EndWeaken Γ₁ Γ₂) {k : Endpoint} {S : SType}
    (h : Γ₁ k = some S) : Γ₂ k = some S := by
  rcases hw k with heq | ⟨h1, _⟩
  · rw [← heq, h]
  · rw [h] at h1; cases h1

/-- `EndWeaken` is preserved by `updateSEnv`. -/
theorem endWeaken_updateSEnv {Γ₁ Γ₂ : SEnv} (hw : EndWeaken Γ₁ Γ₂) (k : Endpoint) (S : SType) :
    EndWeaken (updateSEnv Γ₁ k S) (updateSEnv Γ₂ k S) := by
  intro k'
  by_cases h : k' = k
  · subst h; simp
  · simp only [updateSEnv, h, ite_false]; exact hw k'

/-- `EndWeaken` is preserved by `removeEnd`. -/
theorem endWeaken_removeEnd {Γ₁ Γ₂ : SEnv} (hw : EndWeaken Γ₁ Γ₂) (k : Endpoint) :
    EndWeaken (removeEnd Γ₁ k) (removeEnd Γ₂ k) := by
  intro k'
  by_cases h : k' = k
  · subst h; simp [removeEnd]
  · simp only [removeEnd, h, ite_false]; exact hw k'

/-- `EndWeaken` is preserved by `extendDual`. -/
theorem endWeaken_extendDual {Γ₁ Γ₂ : SEnv} (hw : EndWeaken Γ₁ Γ₂) (c : Channel) (S : SType) :
    EndWeaken (extendDual Γ₁ c S) (extendDual Γ₂ c S) := by
  intro k
  by_cases hc : k.chan = c
  · cases k with
    | mk c' p =>
        simp only at hc; subst hc
        cases p <;> simp [extendDual]
  · rw [extendDual_ne_chan _ S hc, extendDual_ne_chan _ S hc]
    exact hw k

/-- Pointwise linear context splitting `SplitAt o o₁ o₂`:
active (non-`end`) session types go strictly to either the left or right sub-context (never both),
while terminated `some .end` endpoints may be split linearly or shared across both sub-contexts. -/
inductive SplitAt : Option SType → Option SType → Option SType → Prop where
  -- Absent endpoint splits into absent on both sides.
  | none : SplitAt none none none
  -- Endpoint `S` routed exclusively to the left sub-context.
  | left (S : SType) : SplitAt (some S) (some S) none
  -- Endpoint `S` routed exclusively to the right sub-context.
  | right (S : SType) : SplitAt (some S) none (some S)
  -- Terminated `.end` endpoint shared across both sub-contexts.
  | bothEnd : SplitAt (some .end) (some .end) (some .end)

/-- Pointwise inversion: an active (non-`end`) left entry forces right `none` and parent `some S`. -/
theorem splitAt_left_active {o o₁ o₂ : Option SType} {S : SType}
    (hs : SplitAt o o₁ o₂) (h₁ : o₁ = some S) (hne : S ≠ .end) :
    o = some S ∧ o₂ = none := by
  cases hs with
  | none => cases h₁
  | left S' =>
      have heq : S' = S := Option.some.inj h₁
      subst heq; exact ⟨rfl, rfl⟩
  | right _ => cases h₁
  | bothEnd =>
      have heq : SType.end = S := Option.some.inj h₁
      exact absurd heq.symm hne

/-- Pointwise inversion: a `none` parent forces both children to be `none`. -/
theorem splitAt_none_eq {o o₁ o₂ : Option SType}
    (hs : SplitAt o o₁ o₂) (h : o = none) : o₁ = none ∧ o₂ = none := by
  cases hs with
  | none => exact ⟨rfl, rfl⟩
  | left _ => cases h
  | right _ => cases h
  | bothEnd => cases h

/-- Pointwise inversion: any `some S` in the left child appears verbatim in the parent. -/
theorem splitAt_left_some {o o₁ o₂ : Option SType} {S : SType}
    (hs : SplitAt o o₁ o₂) (h₁ : o₁ = some S) : o = some S := by
  cases hs with
  | none => cases h₁
  | left S' => exact h₁
  | right _ => cases h₁
  | bothEnd => exact h₁

/-- Pointwise inversion: if both children satisfy `IsEndOrNone`, so does the parent. -/
theorem splitAt_isEndOrNone {o o₁ o₂ : Option SType}
    (hs : SplitAt o o₁ o₂) (h₁ : IsEndOrNone o₁) (h₂ : IsEndOrNone o₂) : IsEndOrNone o := by
  cases hs with
  | none => trivial
  | left _ => exact h₁
  | right _ => exact h₂
  | bothEnd => trivial

/-- Pointwise `EndWeaken` when the left child satisfies `IsEndOrNone`. -/
theorem splitAt_endWeaken_of_left_end {o o₁ o₂ : Option SType}
    (hs : SplitAt o o₁ o₂) (h₁ : IsEndOrNone o₁) :
    o₂ = o ∨ (o₂ = none ∧ o = some .end) := by
  cases hs with
  | none => exact Or.inl rfl
  | left S =>
      cases S with
      | «end» => exact Or.inr ⟨rfl, rfl⟩
      | _ => simp [IsEndOrNone] at h₁
  | right _ => exact Or.inl rfl
  | bothEnd => exact Or.inl rfl

/-- Exact disjoint linear context splitting `Split Γ Γ₁ Γ₂` (`Γ = Γ₁ ∘ Γ₂`). -/
def Split (Γ Γ₁ Γ₂ : SEnv) : Prop :=
  ∀ k : Endpoint, SplitAt (Γ k) (Γ₁ k) (Γ₂ k)

/-- Symmetry of pointwise splitting. -/
theorem splitAt_comm {o o₁ o₂ : Option SType} (h : SplitAt o o₁ o₂) : SplitAt o o₂ o₁ := by
  cases h with
  | none => exact .none
  | left S => exact .right S
  | right S => exact .left S
  | bothEnd => exact .bothEnd

/-- Commutativity of linear context splitting (`Split Γ Γ₁ Γ₂ → Split Γ Γ₂ Γ₁`). -/
theorem split_comm {Γ Γ₁ Γ₂ : SEnv} (h : Split Γ Γ₁ Γ₂) : Split Γ Γ₂ Γ₁ :=
  fun k => splitAt_comm (h k)

/-- Left unit of linear context splitting: `Split Γ emptySEnv Γ`. -/
theorem split_emptyL (Γ : SEnv) : Split Γ emptySEnv Γ := by
  intro k
  cases h : Γ k with
  | none => exact .none
  | some S => exact .right S

/-- Right unit of linear context splitting: `Split Γ Γ emptySEnv`. -/
theorem split_emptyR (Γ : SEnv) : Split Γ Γ emptySEnv :=
  split_comm (split_emptyL Γ)

/-- Computable pointwise combination used to witness associativity of `Split` without choice. -/
def combineOpt : Option SType → Option SType → Option SType
  | none, o => o
  | some S, _ => some S

/-- Pointwise associativity of `SplitAt` using the computable witness `combineOpt`. -/
theorem splitAt_assoc {o o₁ o₂ o₁₁ o₁₂ : Option SType}
    (h12 : SplitAt o o₁ o₂) (h11 : SplitAt o₁ o₁₁ o₁₂) :
    SplitAt o o₁₁ (combineOpt o₁₂ o₂) ∧ SplitAt (combineOpt o₁₂ o₂) o₁₂ o₂ := by
  cases h12 with
  | none =>
      cases h11
      exact ⟨.none, .none⟩
  | left S =>
      cases h11 with
      | left _ => exact ⟨.left S, .none⟩
      | right _ => exact ⟨.right S, .left S⟩
      | bothEnd => exact ⟨.bothEnd, .left .end⟩
  | right S =>
      cases h11
      exact ⟨.right S, .right S⟩
  | bothEnd =>
      cases h11 with
      | left _ => exact ⟨.bothEnd, .right .end⟩
      | right _ => exact ⟨.right .end, .bothEnd⟩
      | bothEnd => exact ⟨.bothEnd, .bothEnd⟩

/-- Choice-free associativity of linear context splitting:
`Split Γ Γ₁ Γ₂ → Split Γ₁ Γ₁₁ Γ₁₂ → ∃ Γ₂₃, Split Γ Γ₁₁ Γ₂₃ ∧ Split Γ₂₃ Γ₁₂ Γ₂`. -/
theorem split_assoc {Γ Γ₁ Γ₂ Γ₁₁ Γ₁₂ : SEnv}
    (h12 : Split Γ Γ₁ Γ₂) (h11 : Split Γ₁ Γ₁₁ Γ₁₂) :
    ∃ Γ₂₃ : SEnv, Split Γ Γ₁₁ Γ₂₃ ∧ Split Γ₂₃ Γ₁₂ Γ₂ :=
  ⟨fun k => combineOpt (Γ₁₂ k) (Γ₂ k),
   fun k => (splitAt_assoc (h12 k) (h11 k)).1,
   fun k => (splitAt_assoc (h12 k) (h11 k)).2⟩

/-- Symmetric associativity of linear context splitting (`(P | (Q | R))` to `((P | Q) | R)`). -/
theorem split_assoc_symm {Γ Γ₁ Γ₂ Γ₂₁ Γ₂₂ : SEnv}
    (h12 : Split Γ Γ₁ Γ₂) (h22 : Split Γ₂ Γ₂₁ Γ₂₂) :
    ∃ Γ₁₂ : SEnv, Split Γ Γ₁₂ Γ₂₂ ∧ Split Γ₁₂ Γ₁ Γ₂₁ := by
  rcases split_assoc (split_comm h12) (split_comm h22) with ⟨Γ₁₂, hA, hB⟩
  exact ⟨Γ₁₂, split_comm hA, split_comm hB⟩

/-- Every active (non-`end`) binding in the left sub-context `Γ₁` forces `Γ₂ k = none` and
`Γ k = some S` (linear exclusivity). -/
theorem split_left_active {Γ Γ₁ Γ₂ : SEnv} (hs : Split Γ Γ₁ Γ₂) {k : Endpoint} {S : SType}
    (h₁ : Γ₁ k = some S) (hne : S ≠ .end) :
    Γ k = some S ∧ Γ₂ k = none :=
  splitAt_left_active (hs k) h₁ hne

/-- Every active (non-`end`) binding in the right sub-context `Γ₂` forces `Γ₁ k = none` and
`Γ k = some S`. -/
theorem split_right_active {Γ Γ₁ Γ₂ : SEnv} (hs : Split Γ Γ₁ Γ₂) {k : Endpoint} {S : SType}
    (h₂ : Γ₂ k = some S) (hne : S ≠ .end) :
    Γ k = some S ∧ Γ₁ k = none :=
  split_left_active (split_comm hs) h₂ hne

/-- If `Γ₁` is `Completed` and `Split Γ Γ₁ Γ₂`, then `EndWeaken Γ₂ Γ`. -/
theorem endWeaken_of_split_completedL {Γ Γ₁ Γ₂ : SEnv}
    (hs : Split Γ Γ₁ Γ₂) (hc : Completed Γ₁) : EndWeaken Γ₂ Γ :=
  fun k => splitAt_endWeaken_of_left_end (hs k) (hc k)

/-- If `Γ₂` is `Completed` and `Split Γ Γ₁ Γ₂`, then `EndWeaken Γ₁ Γ`. -/
theorem endWeaken_of_split_completedR {Γ Γ₁ Γ₂ : SEnv}
    (hs : Split Γ Γ₁ Γ₂) (hc : Completed Γ₂) : EndWeaken Γ₁ Γ :=
  endWeaken_of_split_completedL (split_comm hs) hc

/-- Computable choice-free lifting of `EndWeaken` across `Split`: if `Split Γ Γ₁ Γ₂` and
`EndWeaken Γ Γ'`, then `Γ'` splits into `end`-weakenings `Γ₁'` and `Γ₂'` of `Γ₁` and `Γ₂`. -/
theorem split_endWeaken {Γ Γ' Γ₁ Γ₂ : SEnv}
    (hs : Split Γ Γ₁ Γ₂) (hw : EndWeaken Γ Γ') :
    ∃ Γ₁' Γ₂', EndWeaken Γ₁ Γ₁' ∧ EndWeaken Γ₂ Γ₂' ∧ Split Γ' Γ₁' Γ₂' := by
  let Γ₁' : SEnv := fun k => if Γ k = none ∧ Γ' k = some .end then some .end else Γ₁ k
  refine ⟨Γ₁', Γ₂, ?_, endWeaken_refl Γ₂, ?_⟩
  · intro k
    change Γ₁ k = Γ₁' k ∨ (Γ₁ k = none ∧ Γ₁' k = some .end)
    by_cases h : Γ k = none ∧ Γ' k = some .end
    · have h1 : Γ₁' k = some .end := by simp [Γ₁', h]
      have h0 : Γ₁ k = none := (splitAt_none_eq (hs k) h.1).1
      exact Or.inr ⟨h0, h1⟩
    · have h1 : Γ₁' k = Γ₁ k := by simp [Γ₁', h]
      exact Or.inl h1.symm
  · intro k
    rcases hw k with heq | ⟨h1, h2⟩
    · have hnot : ¬ (Γ k = none ∧ Γ' k = some .end) := by
        intro hc
        rw [← heq, hc.1] at hc
        cases hc.2
      have h1' : Γ₁' k = Γ₁ k := by simp [Γ₁', hnot]
      rw [← heq, h1']
      exact hs k
    · have h1' : Γ₁' k = some .end := by simp [Γ₁', h1, h2]
      have h2' : Γ₂ k = none := (splitAt_none_eq (hs k) h1).2
      rw [h2, h1', h2']
      exact .left .end

/-- `Split` commutes with `removeEnd`. -/
theorem split_removeEnd {Γ Γ₁ Γ₂ : SEnv} (hs : Split Γ Γ₁ Γ₂) (k : Endpoint) :
    Split (removeEnd Γ k) (removeEnd Γ₁ k) (removeEnd Γ₂ k) := by
  intro k'
  by_cases h : k' = k
  · subst h; simp [removeEnd]; exact .none
  · simp [removeEnd, h]; exact hs k'

/-- If `Split Γ Γ₁ Γ₂` and both `Γ₁ k` and `Γ₂ k` are `IsEndOrNone`, then `IsEndOrNone (Γ k)`. -/
theorem isEndOrNone_of_split {Γ Γ₁ Γ₂ : SEnv} (hs : Split Γ Γ₁ Γ₂) {k : Endpoint}
    (h₁ : IsEndOrNone (Γ₁ k)) (h₂ : IsEndOrNone (Γ₂ k)) : IsEndOrNone (Γ k) :=
  splitAt_isEndOrNone (hs k) h₁ h₂

/-- Updating an active endpoint in `Γ₁` (forcing `Γ₂ k = none`) preserves `Split`. -/
theorem split_update_left {Γ Γ₁ Γ₂ : SEnv} (hs : Split Γ Γ₁ Γ₂) {k : Endpoint}
    {S S' : SType} (h₁ : Γ₁ k = some S) (hne : S ≠ .end) :
    Split (updateSEnv Γ k S') (updateSEnv Γ₁ k S') Γ₂ := by
  have h2none : Γ₂ k = none := (split_left_active hs h₁ hne).2
  intro k'
  by_cases hk : k' = k
  · subst hk
    rw [updateSEnv_eq, updateSEnv_eq, h2none]
    exact .left S'
  · rw [updateSEnv_ne _ S' hk, updateSEnv_ne _ S' hk]
    exact hs k'

/-- Updating both active endpoints `k` in `Γ₁` and `k.dual` in `Γ₂` preserves `Split`. -/
theorem split_update_dual_pair {Γ Γ₁ Γ₂ : SEnv} (hs : Split Γ Γ₁ Γ₂) {k : Endpoint}
    {S₁ S₂ S₁' S₂' : SType}
    (h₁ : Γ₁ k = some S₁) (hne₁ : S₁ ≠ .end)
    (h₂ : Γ₂ k.dual = some S₂) (hne₂ : S₂ ≠ .end) :
    Split (updateSEnv (updateSEnv Γ k S₁') k.dual S₂')
      (updateSEnv Γ₁ k S₁') (updateSEnv Γ₂ k.dual S₂') := by
  have h2none : Γ₂ k = none := (split_left_active hs h₁ hne₁).2
  have h1none : Γ₁ k.dual = none := (split_right_active hs h₂ hne₂).2
  have hkdne : k ≠ k.dual := (Endpoint.dual_ne_self k).symm
  intro k'
  by_cases hk : k' = k
  · subst hk
    rw [updateSEnv_ne _ S₂' hkdne, updateSEnv_eq, updateSEnv_eq,
      updateSEnv_ne _ S₂' hkdne, h2none]
    exact .left S₁'
  · by_cases hkd : k' = k.dual
    · subst hkd
      rw [updateSEnv_eq, updateSEnv_ne _ S₁' (Endpoint.dual_ne_self k), updateSEnv_eq, h1none]
      exact .right S₂'
    · rw [updateSEnv_ne _ S₂' hkd, updateSEnv_ne _ S₁' hk,
        updateSEnv_ne _ S₁' hk, updateSEnv_ne _ S₂' hkd]
      exact hs k'

/-- A session typing context `Γ` is **balanced** (dual-consistent) iff whenever both polarized
endpoints `k` and `k.dual` are present in `Γ`, their session types are exact duals. -/
def Balanced (Γ : SEnv) : Prop :=
  ∀ (k : Endpoint) (S₁ S₂ : SType),
    Γ k = some S₁ → Γ k.dual = some S₂ → S₂ = dual S₁

/-- `emptySEnv` is trivially balanced. -/
theorem balanced_emptySEnv : Balanced emptySEnv := by
  intro _ _ _ h; cases h

/-- Every completed (`end`-only) context is balanced (`dual .end = .end`). -/
theorem balanced_of_completed {Γ : SEnv} (hc : Completed Γ) : Balanced Γ := by
  intro k S₁ S₂ h₁ h₂
  have hc₁ := hc k
  have hc₂ := hc k.dual
  rw [h₁] at hc₁
  rw [h₂] at hc₂
  cases S₁ <;> try contradiction
  cases S₂ <;> try contradiction
  rfl

/-- Binding a channel `c` to dual session types `S` and `dual S` preserves context balance. -/
theorem balanced_extendDual {Γ : SEnv} (hb : Balanced Γ) (c : Channel) (S : SType) :
    Balanced (extendDual Γ c S) := by
  intro k S₁ S₂ h₁ h₂
  by_cases hc : k.chan = c
  · cases k with
    | mk c' p =>
        simp only at hc; subst hc
        cases p
        · simp only [extendDual_pos] at h₁
          simp only [Endpoint.dual, Polarity.flip, extendDual_neg] at h₂
          have hS₁ : S = S₁ := Option.some.inj h₁
          have hS₂ : dual S = S₂ := Option.some.inj h₂
          rw [← hS₁, ← hS₂]
        · simp only [extendDual_neg] at h₁
          simp only [Endpoint.dual, Polarity.flip, extendDual_pos] at h₂
          have hS₁ : dual S = S₁ := Option.some.inj h₁
          have hS₂ : S = S₂ := Option.some.inj h₂
          rw [← hS₁, ← hS₂, dual_dual]
  · have hcd : k.dual.chan ≠ c := hc
    rw [extendDual_ne_chan _ S hc] at h₁
    rw [extendDual_ne_chan _ S hcd] at h₂
    exact hb k S₁ S₂ h₁ h₂

/-- Updating dual endpoints `k` and `k.dual` simultaneously to dual continuations `S` and `dual S`
preserves `Balanced`. -/
theorem balanced_update_dual {Γ : SEnv} (hb : Balanced Γ) (k : Endpoint) (S : SType) :
    Balanced (updateSEnv (updateSEnv Γ k S) k.dual (dual S)) := by
  intro j S₁ S₂ h₁ h₂
  have hne : k ≠ k.dual := (Endpoint.dual_ne_self k).symm
  by_cases hjk : j = k
  · subst hjk
    rw [updateSEnv_ne _ (dual S) hne, updateSEnv_eq] at h₁
    rw [updateSEnv_eq] at h₂
    have hS₁ : S = S₁ := Option.some.inj h₁
    have hS₂ : dual S = S₂ := Option.some.inj h₂
    rw [← hS₁, ← hS₂]
  · by_cases hjkd : j = k.dual
    · subst hjkd
      rw [updateSEnv_eq] at h₁
      rw [Endpoint.dual_dual, updateSEnv_ne _ (dual S) hne, updateSEnv_eq] at h₂
      have hS₁ : dual S = S₁ := Option.some.inj h₁
      have hS₂ : S = S₂ := Option.some.inj h₂
      rw [← hS₁, ← hS₂, dual_dual]
    · have hjdk : j.dual ≠ k := fun h => hjkd (by rw [← h, Endpoint.dual_dual])
      have hjdkd : j.dual ≠ k.dual := fun h => hjk (Endpoint.dual_injective h)
      rw [updateSEnv_ne _ (dual S) hjkd, updateSEnv_ne _ S hjk] at h₁
      rw [updateSEnv_ne _ (dual S) hjdkd, updateSEnv_ne _ S hjdk] at h₂
      exact hb j S₁ S₂ h₁ h₂

/-- Context balance is hereditary under linear splitting (`Balanced Γ → Split Γ Γ₁ Γ₂ →
Balanced Γ₁ ∧ Balanced Γ₂`). -/
theorem balanced_of_split {Γ Γ₁ Γ₂ : SEnv} (hb : Balanced Γ) (hs : Split Γ Γ₁ Γ₂) :
    Balanced Γ₁ ∧ Balanced Γ₂ := by
  have hleft : ∀ {Γ Γ₁ Γ₂ : SEnv}, Balanced Γ → Split Γ Γ₁ Γ₂ → Balanced Γ₁ := by
    intro Γ Γ₁ Γ₂ hb hs k S₁ S₂ h₁ h₂
    have hG₁ : Γ k = some S₁ := splitAt_left_some (hs k) h₁
    have hG₂ : Γ k.dual = some S₂ := splitAt_left_some (hs k.dual) h₂
    exact hb k S₁ S₂ hG₁ hG₂
  exact ⟨hleft hb hs, hleft hb (split_comm hs)⟩

/-- Whenever `Balanced Γ` and `Split Γ Γ₁ Γ₂`, endpoints `k` in `Γ₁` and `k.dual` in `Γ₂`
must carry exact dual session types. -/
theorem split_balanced_dual {Γ Γ₁ Γ₂ : SEnv} (hb : Balanced Γ) (hs : Split Γ Γ₁ Γ₂)
    {k : Endpoint} {S₁ S₂ : SType}
    (h₁ : Γ₁ k = some S₁) (h₂ : Γ₂ k.dual = some S₂) : S₂ = dual S₁ := by
  have hG₁ : Γ k = some S₁ := splitAt_left_some (hs k) h₁
  have hG₂ : Γ k.dual = some S₂ := splitAt_left_some (splitAt_comm (hs k.dual)) h₂
  exact hb k S₁ S₂ hG₁ hG₂

/-- Session-context advancement relation `CtxStep Γ a Γ'` tracking lockstep protocol progression
(Session Fidelity):
- A silent `τ`-step leaves `Γ` unchanged (`Γ' = Γ`).
- An open communication `.comm c p k` advances `⟨c, p⟩` by `STypeStep S₁ k.senderTrace S₁'` and
  `⟨c, p.flip⟩` by the dual `STypeStep (dual S₁) k.receiverTrace (dual S₁')`. -/
inductive CtxStep : SEnv → RedAct → SEnv → Prop where
  -- Internal silent reduction preserves the session context verbatim.
  | tau (Γ : SEnv) : CtxStep Γ .tau Γ
  -- Open communication advances dual endpoints `⟨c, p⟩` and `⟨c, p.flip⟩` in lockstep duality.
  | comm {Γ : SEnv} {c : Channel} {p : Polarity} {k : CommAct} {S₁ S₁' : SType} :
      Γ ⟨c, p⟩ = some S₁ →
      Γ ⟨c, p.flip⟩ = some (dual S₁) →
      STypeStep S₁ k.senderTrace S₁' →
      CtxStep Γ (.comm c p k)
        (updateSEnv (updateSEnv Γ ⟨c, p⟩ S₁') ⟨c, p.flip⟩ (dual S₁'))

/-- `CtxStep` preserves context balance (`Balanced Γ → CtxStep Γ a Γ' → Balanced Γ'`). -/
theorem ctxStep_preserves_balanced {Γ Γ' : SEnv} {a : RedAct}
    (hb : Balanced Γ) (hcs : CtxStep Γ a Γ') : Balanced Γ' := by
  cases hcs with
  | tau => exact hb
  | @comm c p _ _ S₁' _ _ _ =>
      exact balanced_update_dual hb ⟨c, p⟩ S₁'

/-! ## Section 6: Linear Binary Session Process Typing Judgment (`HasProcType`) -/

/-- Linear binary session typing judgment `Θ ; Γ ⊢ P` (Honda–Vasconcelos–Kubo 1998):
- `inact`: every remaining endpoint in `Γ` must be terminated (`Completed Γ`).
- `send`: consumes `k : !T.S`, checks `Θ ⊢ e : T`, continues with `k : S`.
- `recv`: consumes `k : ?T.S`, binds `x : T` in `Θ`, continues with `k : S`.
- `select`: consumes `k : ⊕{l_i : S_i}`, requires `lookupBranch l bs = some S`, continues with `k : S`.
- `branch`: consumes `k : &{l_i : S_i}`, requires every offered label `l` in `bsT` to have a
  matching handler in `bsP`, types every matching handler with `k : S`, and forbids discarding
  unrelated linear channels when `bsT = []`.
- `cond`: checks `Θ ⊢ e : bool` and types both branches under the same linear context `Γ`.
- `par`: linearly splits `Γ` via `Split Γ Γ₁ Γ₂` between `P` and `Q`.
- `res`: binds a fresh/inactive channel `c` with dual session types `c⁺ : S` and `c⁻ : dual S`. -/
inductive HasProcType : ValCtx → SEnv → Proc → Prop where
  -- Inactive process requires all channel endpoints in `Γ` to be completed (`end` or `none`).
  | inact {Θ : ValCtx} {Γ : SEnv} :
      Completed Γ →
      HasProcType Θ Γ .inact
  -- Value send advances `k` from `!T.S` to `S`.
  | send {Θ : ValCtx} {Γ : SEnv} {k : Endpoint} {T : BaseTy} {S : SType} {e : Expr} {P : Proc} :
      Γ k = some (.send T S) →
      HasExprType Θ e T →
      HasProcType Θ (updateSEnv Γ k S) P →
      HasProcType Θ Γ (.send k e P)
  -- Typed value receive advances `k` from `?T.S` to `S` and extends `Θ` with `x : T`.
  | recv {Θ : ValCtx} {Γ : SEnv} {k : Endpoint} {x : Var} {T : BaseTy} {S : SType} {P : Proc} :
      Γ k = some (.recv T S) →
      HasProcType (updateValCtx Θ x T) (updateSEnv Γ k S) P →
      HasProcType Θ Γ (.recv k x T P)
  -- Internal selection advances `k` from `⊕ bs` to the selected branch continuation `S`.
  | select {Θ : ValCtx} {Γ : SEnv} {k : Endpoint} {bs : List (Label × SType)}
      {l : Label} {S : SType} {P : Proc} :
      Γ k = some (.select bs) →
      lookupBranch l bs = some S →
      HasProcType Θ (updateSEnv Γ k S) P →
      HasProcType Θ Γ (.select k l P)
  -- External branching advances `k` from `& bsT` to each matching branch handler in `bsP`.
  | branch {Θ : ValCtx} {Γ : SEnv} {k : Endpoint}
      {bsT : List (Label × SType)} {bsP : List (Label × Proc)} :
      Γ k = some (.branch bsT) →
      (bsT = [] → Completed (removeEnd Γ k)) →
      (∀ l S, lookupBranch l bsT = some S → ∃ P, lookupBranch l bsP = some P) →
      (∀ l S P, lookupBranch l bsT = some S → lookupBranch l bsP = some P →
        HasProcType Θ (updateSEnv Γ k S) P) →
      HasProcType Θ Γ (.branch k bsP)
  -- Conditional checks guard `e : bool` and types both branches in the same linear context `Γ`.
  | cond {Θ : ValCtx} {Γ : SEnv} {e : Expr} {P Q : Proc} :
      HasExprType Θ e .bool →
      HasProcType Θ Γ P →
      HasProcType Θ Γ Q →
      HasProcType Θ Γ (.cond e P Q)
  -- Parallel composition linearly splits `Γ` into disjoint sub-contexts `Γ₁` and `Γ₂`.
  | par {Θ : ValCtx} {Γ Γ₁ Γ₂ : SEnv} {P Q : Proc} :
      Split Γ Γ₁ Γ₂ →
      HasProcType Θ Γ₁ P →
      HasProcType Θ Γ₂ Q →
      HasProcType Θ Γ (.par P Q)
  -- Channel restriction binds dual endpoints `c⁺ : S` and `c⁻ : dual S`.
  | res {Θ : ValCtx} {Γ : SEnv} {c : Channel} {S : SType} {P : Proc} :
      IsEndOrNone (Γ (epPos c)) →
      IsEndOrNone (Γ (epNeg c)) →
      HasProcType Θ (extendDual Γ c S) P →
      HasProcType Θ Γ (.res c P)

/-- **Unrestricted (`end`-only) Weakening:** Adding terminated `some .end` endpoints to `Γ`
preserves process typing (`EndWeaken Γ Γ' → Θ ; Γ ⊢ P → Θ ; Γ' ⊢ P`). -/
theorem hasProcType_endWeaken {Θ : ValCtx} {Γ Γ' : SEnv} {P : Proc}
    (ht : HasProcType Θ Γ P) (hw : EndWeaken Γ Γ') : HasProcType Θ Γ' P := by
  induction ht generalizing Γ' with
  | inact hc =>
      exact .inact (endWeaken_completed hw hc)
  | send hk he _ ih =>
      exact .send (endWeaken_some hw hk) he (ih (endWeaken_updateSEnv hw _ _))
  | recv hk _ ih =>
      exact .recv (endWeaken_some hw hk) (ih (endWeaken_updateSEnv hw _ _))
  | select hk hlk _ ih =>
      exact .select (endWeaken_some hw hk) hlk (ih (endWeaken_updateSEnv hw _ _))
  | branch hk hempty hex _ ih =>
      refine .branch (endWeaken_some hw hk)
        (fun hnil => endWeaken_completed (endWeaken_removeEnd hw _) (hempty hnil)) hex ?_
      intro l S P' hlkT hlkP
      exact ih l S P' hlkT hlkP (endWeaken_updateSEnv hw _ _)
  | cond he _ _ ihP ihQ =>
      exact .cond he (ihP hw) (ihQ hw)
  | par hs _ _ ihP ihQ =>
      rcases split_endWeaken hs hw with ⟨Γ₁', Γ₂', hw₁, hw₂, hs'⟩
      exact .par hs' (ihP hw₁) (ihQ hw₂)
  | res hp hn _ ih =>
      exact .res (endWeaken_isEndOrNone hw hp) (endWeaken_isEndOrNone hw hn)
        (ih (endWeaken_extendDual hw _ _))

/-- Value-context monotonicity for process typing: extending `Θ` preserves `HasProcType Θ Γ P`. -/
theorem hasProcType_valCtx_mono {Θ₁ Θ₂ : ValCtx} {Γ : SEnv} {P : Proc}
    (ht : HasProcType Θ₁ Γ P)
    (hsub : ∀ x T, Θ₁ x = some T → Θ₂ x = some T) : HasProcType Θ₂ Γ P := by
  induction ht generalizing Θ₂ with
  | inact hc => exact .inact hc
  | send hk he _ ih =>
      exact .send hk (hasExprType_mono hsub he) (ih hsub)
  | @recv _ _ _ x T _ _ hk _ ih =>
      apply HasProcType.recv hk
      apply ih
      intro y Ty hy
      by_cases h : y = x
      · subst h; simp only [updateValCtx_eq] at hy ⊢; exact hy
      · rw [updateValCtx_ne _ T h] at hy ⊢; exact hsub y Ty hy
  | select hk hlk _ ih =>
      exact .select hk hlk (ih hsub)
  | branch hk hempty hex _ ih =>
      exact .branch hk hempty hex (fun l S P' hlkT hlkP => ih l S P' hlkT hlkP hsub)
  | cond he _ _ ihP ihQ =>
      exact .cond (hasExprType_mono hsub he) (ihP hsub) (ihQ hsub)
  | par hs _ _ ihP ihQ =>
      exact .par hs (ihP hsub) (ihQ hsub)
  | res hp hn _ ih =>
      exact .res hp hn (ih hsub)

/-- **Value Substitution Lemma:** Substituting a closed value `v` of base type `T` for variable `x`
preserves linear process typing (`updateValCtx Θ x T ; Γ ⊢ P → Θ ; Γ ⊢ substProc x v P`). -/
theorem hasProcType_subst {Θ : ValCtx} {Γ : SEnv} {x : Var} {T : BaseTy} {v : Val} {P : Proc}
    (ht : HasProcType (updateValCtx Θ x T) Γ P) (hv : v.ty = T) :
    HasProcType Θ Γ (substProc x v P) := by
  have hgen : ∀ {Θ' : ValCtx} {Γ' : SEnv} {P' : Proc},
      HasProcType Θ' Γ' P' →
      ∀ Θ₀ : ValCtx, Θ' = updateValCtx Θ₀ x T →
      HasProcType Θ₀ Γ' (substProc x v P') := by
    intro Θ' Γ' P' ht'
    induction ht' with
    | inact hc =>
        intro Θ₀ _
        exact .inact hc
    | send hk he _ ih =>
        intro Θ₀ hΘ
        subst hΘ
        exact .send hk (hasExprType_subst he hv) (ih Θ₀ rfl)
    | @recv _ _ k y Ty S Pbody hk hbody ih =>
        intro Θ₀ hΘ
        subst hΘ
        simp only [substProc]
        by_cases h : y = x
        · subst h
          simp only [↓reduceIte]
          apply HasProcType.recv hk
          rw [updateValCtx_shadow] at hbody
          exact hbody
        · simp only [h, ↓reduceIte]
          apply HasProcType.recv hk
          exact ih (updateValCtx Θ₀ y Ty) (updateValCtx_comm Θ₀ T Ty (Ne.symm h))
    | select hk hlk _ ih =>
        intro Θ₀ hΘ
        subst hΘ
        exact .select hk hlk (ih Θ₀ rfl)
    | @branch _ _ _ bsT bsP hk hempty hex _ ih =>
        intro Θ₀ hΘ
        subst hΘ
        refine .branch hk hempty ?_ ?_
        · intro l S hlkT
          rcases hex l S hlkT with ⟨Pbody, hlkP⟩
          refine ⟨substProc x v Pbody, ?_⟩
          rw [lookupBranch_substBranches, hlkP]
          rfl
        · intro l S Psub hlkT hlkPsub
          rw [lookupBranch_substBranches] at hlkPsub
          cases hlkP : lookupBranch l bsP with
          | none => simp [hlkP] at hlkPsub
          | some Pbody =>
              simp only [hlkP, Option.map_some, Option.some.injEq] at hlkPsub
              subst hlkPsub
              exact ih l S Pbody hlkT hlkP Θ₀ rfl
    | cond he _ _ ihP ihQ =>
        intro Θ₀ hΘ
        subst hΘ
        exact .cond (hasExprType_subst he hv) (ihP Θ₀ rfl) (ihQ Θ₀ rfl)
    | par hs _ _ ihP ihQ =>
        intro Θ₀ hΘ
        subst hΘ
        exact .par hs (ihP Θ₀ rfl) (ihQ Θ₀ rfl)
    | res hp hn _ ih =>
        intro Θ₀ hΘ
        subst hΘ
        exact .res hp hn (ih Θ₀ rfl)
  exact hgen ht Θ rfl

/-- **Free-Endpoint Strengthening (Linearity):** If endpoint `k` does not occur free in a
well-typed process `P`, then `k` must be inactive (`IsEndOrNone (Γ k)`) and may be removed from
`Γ` while preserving `HasProcType`. -/
theorem hasProcType_freeEnd_strengthen {Θ : ValCtx} {Γ : SEnv} {P : Proc} {k : Endpoint}
    (ht : HasProcType Θ Γ P) (hfr : freeEnd k P = false) :
    IsEndOrNone (Γ k) ∧ HasProcType Θ (removeEnd Γ k) P := by
  induction ht with
  | inact hc =>
      exact ⟨hc k, .inact (completed_removeEnd hc k)⟩
  | @send _ Γ₀ k₀ T S e P₀ hk he _ ih =>
      simp only [freeEnd, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hfr
      have hne : k₀ ≠ k := hfr.1
      rcases ih hfr.2 with ⟨hend, ht'⟩
      rw [updateSEnv_ne Γ₀ S (Ne.symm hne)] at hend
      rw [removeEnd_updateSEnv_comm Γ₀ S hne] at ht'
      refine ⟨hend, .send ?_ he ht'⟩
      simp [removeEnd, hne, hk]
  | @recv _ Γ₀ k₀ x T S P₀ hk _ ih =>
      simp only [freeEnd, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hfr
      have hne : k₀ ≠ k := hfr.1
      rcases ih hfr.2 with ⟨hend, ht'⟩
      rw [updateSEnv_ne Γ₀ S (Ne.symm hne)] at hend
      rw [removeEnd_updateSEnv_comm Γ₀ S hne] at ht'
      refine ⟨hend, .recv ?_ ht'⟩
      simp [removeEnd, hne, hk]
  | @select _ Γ₀ k₀ bs l S P₀ hk hlk _ ih =>
      simp only [freeEnd, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hfr
      have hne : k₀ ≠ k := hfr.1
      rcases ih hfr.2 with ⟨hend, ht'⟩
      rw [updateSEnv_ne Γ₀ S (Ne.symm hne)] at hend
      rw [removeEnd_updateSEnv_comm Γ₀ S hne] at ht'
      refine ⟨hend, .select ?_ hlk ht'⟩
      simp [removeEnd, hne, hk]
  | @branch _ Γ₀ k₀ bsT bsP hk hempty hex _ ih =>
      simp only [freeEnd, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hfr
      have hne : k₀ ≠ k := hfr.1
      have hend : IsEndOrNone (Γ₀ k) := by
        cases bsT with
        | nil =>
            have hc := hempty rfl k
            simp [removeEnd, Ne.symm hne] at hc
            exact hc
        | cons hd tl =>
            cases hd with
            | mk l₀ S₀ =>
                have hlk₀ : lookupBranch l₀ ((l₀, S₀) :: tl) = some S₀ := by
                  simp [lookupBranch]
                rcases hex l₀ S₀ hlk₀ with ⟨P₀, hlkP₀⟩
                have hfr₀ : freeEnd k P₀ = false :=
                  freeEnd_of_mem_branches_false hfr.2 (mem_of_lookupBranch_eq_some hlkP₀)
                rcases ih l₀ S₀ P₀ hlk₀ hlkP₀ hfr₀ with ⟨hend₀, _⟩
                rw [updateSEnv_ne Γ₀ S₀ (Ne.symm hne)] at hend₀
                exact hend₀
      refine ⟨hend, .branch ?_ ?_ hex ?_⟩
      · simp [removeEnd, hne, hk]
      · intro hnil
        have hc := completed_removeEnd (hempty hnil) k
        intro k'
        have hck := hc k'
        by_cases h1 : k' = k₀
        · subst h1; simp [removeEnd, IsEndOrNone]
        · by_cases h2 : k' = k
          · subst h2; simp [removeEnd, IsEndOrNone]
          · simp [removeEnd, h1, h2] at hck ⊢; exact hck
      · intro l S P₀ hlkT hlkP₀
        have hfr₀ : freeEnd k P₀ = false :=
          freeEnd_of_mem_branches_false hfr.2 (mem_of_lookupBranch_eq_some hlkP₀)
        rcases ih l S P₀ hlkT hlkP₀ hfr₀ with ⟨_, ht₁⟩
        rw [removeEnd_updateSEnv_comm Γ₀ S hne] at ht₁
        exact ht₁
  | cond he _ _ ihP ihQ =>
      simp only [freeEnd, Bool.or_eq_false_iff] at hfr
      rcases ihP hfr.1 with ⟨hend, htP⟩
      rcases ihQ hfr.2 with ⟨_, htQ⟩
      exact ⟨hend, .cond he htP htQ⟩
  | par hs _ _ ihP ihQ =>
      simp only [freeEnd, Bool.or_eq_false_iff] at hfr
      rcases ihP hfr.1 with ⟨hend₁, htP⟩
      rcases ihQ hfr.2 with ⟨hend₂, htQ⟩
      exact ⟨isEndOrNone_of_split hs hend₁ hend₂, .par (split_removeEnd hs k) htP htQ⟩
  | @res _ Γ₀ c S P₀ hp hn hbody ih =>
      by_cases hc : c = k.chan
      · cases k with
        | mk c' p =>
            simp only at hc
            subst c'
            have hend : IsEndOrNone (Γ₀ ⟨c, p⟩) := by
              cases p
              · exact hp
              · exact hn
            refine ⟨hend, HasProcType.res (S := S) ?_ ?_ ?_⟩
            · cases p
              · simp [removeEnd, epPos, IsEndOrNone]
              · simpa [removeEnd, epPos] using hp
            · cases p
              · simpa [removeEnd, epNeg] using hn
              · simp [removeEnd, epNeg, IsEndOrNone]
            · have heq : extendDual (removeEnd Γ₀ ⟨c, p⟩) c S = extendDual Γ₀ c S := by
                funext k'
                by_cases hkc : k'.chan = c
                · cases k' with
                  | mk c'' p' =>
                      simp only at hkc; subst c''
                      cases p' <;> simp [extendDual]
                · rw [extendDual_ne_chan _ S hkc, extendDual_ne_chan _ S hkc]
                  have hne : k' ≠ ⟨c, p⟩ := fun heq => hkc (congrArg Endpoint.chan heq)
                  simp [removeEnd, hne]
              rw [heq]
              exact hbody
      · simp only [freeEnd, hc, ite_false] at hfr
        have hne : k.chan ≠ c := Ne.symm hc
        rcases ih hfr with ⟨hend, ht'⟩
        rw [extendDual_ne_chan _ S hne] at hend
        rw [removeEnd_extendDual_comm Γ₀ S hne] at ht'
        have hnePos : epPos c ≠ k := fun h => hne (congrArg Endpoint.chan h).symm
        have hneNeg : epNeg c ≠ k := fun h => hne (congrArg Endpoint.chan h).symm
        refine ⟨hend, .res ?_ ?_ ht'⟩
        · simp [removeEnd, hnePos, hp]
        · simp [removeEnd, hneNeg, hn]

/-- Channel-level strengthening: if channel `c` does not occur free in a well-typed process `P`,
both `c⁺` and `c⁻` are inactive in `Γ` and `removeChan Γ c` still types `P`. -/
theorem hasProcType_freeChan_strengthen {Θ : ValCtx} {Γ : SEnv} {P : Proc} {c : Channel}
    (ht : HasProcType Θ Γ P) (hfr : freeChan c P = false) :
    IsEndOrNone (Γ (epPos c)) ∧ IsEndOrNone (Γ (epNeg c)) ∧
      HasProcType Θ (removeChan Γ c) P := by
  rcases freeEnd_of_freeChan_false hfr with ⟨hpos, hneg⟩
  rcases hasProcType_freeEnd_strengthen ht hpos with ⟨hp, ht₁⟩
  rcases hasProcType_freeEnd_strengthen ht₁ hneg with ⟨hn', ht₂⟩
  have hne : epNeg c ≠ epPos c := by intro h; cases h
  simp only [removeEnd, hne, ite_false] at hn'
  have heq : removeEnd (removeEnd Γ (epPos c)) (epNeg c) = removeChan Γ c := by
    funext k
    cases k with
    | mk c' p =>
        by_cases hc : c' = c
        · subst hc; cases p <;> simp [removeEnd, removeChan, epPos, epNeg]
        · simp [removeEnd, removeChan, epPos, epNeg, hc]
  rw [heq] at ht₂
  exact ⟨hp, hn', ht₂⟩

/-- **Active Head-Endpoint Inversion:** Any process whose top-level communication head acts on
endpoint `k` must find `k` mapped to an active (non-`end`) session type in `Γ`. -/
theorem hasProcType_headEndpoint_active {Θ : ValCtx} {Γ : SEnv} {P : Proc} {k : Endpoint}
    (ht : HasProcType Θ Γ P) (hh : IsHeadEndpoint k P) :
    ∃ S : SType, Γ k = some S ∧ S ≠ .end := by
  cases ht with
  | send hk _ _ =>
      simp only [IsHeadEndpoint] at hh
      subst hh
      exact ⟨_, hk, by intro h; cases h⟩
  | recv hk _ =>
      simp only [IsHeadEndpoint] at hh
      subst hh
      exact ⟨_, hk, by intro h; cases h⟩
  | select hk _ _ =>
      simp only [IsHeadEndpoint] at hh
      subst hh
      exact ⟨_, hk, by intro h; cases h⟩
  | branch hk _ _ _ =>
      simp only [IsHeadEndpoint] at hh
      subst hh
      exact ⟨_, hk, by intro h; cases h⟩
  | inact _ => cases hh
  | cond _ _ _ => cases hh
  | par _ _ _ => cases hh
  | res _ _ _ => cases hh

/-- **Module 2 Flagship Summary (`hvk98_linear_context_and_typing_core`):**
Bundles linear context splitting algebra (commutativity, choice-free associativity, linear
exclusivity), hereditary context balance, `end`-only weakening, value substitution preservation,
free-channel strengthening, active head-endpoint inversion, and executable stepper soundness. -/
theorem hvk98_linear_context_and_typing_core :
    (∀ {Γ Γ₁ Γ₂ : SEnv}, Split Γ Γ₁ Γ₂ → Split Γ Γ₂ Γ₁) ∧
    (∀ {Γ Γ₁ Γ₂ Γ₁₁ Γ₁₂ : SEnv}, Split Γ Γ₁ Γ₂ → Split Γ₁ Γ₁₁ Γ₁₂ →
      ∃ Γ₂₃, Split Γ Γ₁₁ Γ₂₃ ∧ Split Γ₂₃ Γ₁₂ Γ₂) ∧
    (∀ {Γ Γ₁ Γ₂ : SEnv} {k : Endpoint} {S : SType},
      Split Γ Γ₁ Γ₂ → Γ₁ k = some S → S ≠ .end → Γ k = some S ∧ Γ₂ k = none) ∧
    (∀ {Γ Γ₁ Γ₂ : SEnv}, Balanced Γ → Split Γ Γ₁ Γ₂ → Balanced Γ₁ ∧ Balanced Γ₂) ∧
    (∀ {Θ : ValCtx} {Γ Γ' : SEnv} {P : Proc},
      HasProcType Θ Γ P → EndWeaken Γ Γ' → HasProcType Θ Γ' P) ∧
    (∀ {Θ : ValCtx} {Γ : SEnv} {x : Var} {T : BaseTy} {v : Val} {P : Proc},
      HasProcType (updateValCtx Θ x T) Γ P → v.ty = T → HasProcType Θ Γ (substProc x v P)) ∧
    (∀ {Θ : ValCtx} {Γ : SEnv} {P : Proc} {c : Channel},
      HasProcType Θ Γ P → freeChan c P = false →
      IsEndOrNone (Γ (epPos c)) ∧ IsEndOrNone (Γ (epNeg c)) ∧ HasProcType Θ (removeChan Γ c) P) ∧
    (∀ n P, StepStar P (runFuel n P)) :=
  ⟨fun h => split_comm h,
   fun h1 h2 => split_assoc h1 h2,
   fun hs h1 hne => split_left_active hs h1 hne,
   fun hb hs => balanced_of_split hb hs,
   fun ht hw => hasProcType_endWeaken ht hw,
   fun ht hv => hasProcType_subst ht hv,
   fun ht hfr => hasProcType_freeChan_strengthen ht hfr,
   runFuel_sound⟩

end PNP.HVK98LinearChannelProcessCore
