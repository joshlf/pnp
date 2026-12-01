/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HeytingFPBinaryBridge
import PNP.SATTimeSpaceTradeoff
import PNP.LeivantTieredWordRecCore
import PNP.LeivantTieredWordRecFPEquiv

/-!
# Leivant–Marion Tiered `PSPACE` Infrastructure: In-Place Stack & Register Machines
(`PNP.LeivantMarionTieredPSpaceCore`)

This core infrastructure module provides the physical `BinaryMachine` polynomial-space model
(`BMPSpaceWitness`, `InBM_PSPACE`, `BoundedExec`) and the in-place bounded-cell `SProg` /
`RProg` compiler backing `PNP.LeivantMarionTieredPSpace`:

1. **Physical `BinaryMachine` Polynomial Space (`BMPSpaceWitness`, `InBM_PSPACE`, `Section 1`):**
   Formalizes `InBM_PSPACE L` over `PNP.BinaryMachine` (`Executes (step p)`, `haltOutput`) and
   `PNP.SATTimeSpaceTradeoff.SpaceBounded`, together with `BoundedExec` and `stepPadSpace`.
2. **Constant-Space `CellTM` Simulator (`Section 2`):**
   Compiles bounded 4-symbol single-tape machines `CellTM` (`24`-row stride layout) into
   physical `BinaryMachine.Program`s with constant zero-growth tape length.
3. **In-Place `CellBlock` & Multi-Stack Compiler (`bmPSpaceWitness_of_sprog`,
   `bmPSpaceWitness_of_rprog`, `Section 3`):**
   Compiles capacity-bounded multi-stack `SProg (k + 1)` and multi-register `RProg (n + 1)`
   runs (`t ≤ 2 ^ (timeC * S)`, `m ≤ cM * (|x| + 1)^dM`) into `BMPSpaceWitness` deciders using
   an `RProg 6` polynomial-time setup phase followed by an in-place zero-growth `CellTM` arena.

Prior art context: standard Turing-machine space libraries formalize tape complexity directly over
single-tape transition systems without a two-phase polynomial setup plus zero-growth `CellTM`
multi-stack compiler.
-/

set_option autoImplicit false

namespace PNP.LeivantMarionTieredPSpace

open PNP.BinaryMachine hiding Word
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.HeytingFPBinaryBridge
open PNP.SATTimeSpaceTradeoff hiding Word
open PNP.LeivantTieredWordRecCore
open PNP.LeivantTieredWordRecFPEquiv

/-- Binary word type `List Bool` shared across `LeivantMarionTieredPSpace`. -/
abbrev Word := List Bool

/-! ## Section 1: Physical `BinaryMachine` `PSPACE` & `BoundedExec` -/

section PhysicalPSpace

/-- Physical polynomial-space `BinaryMachine` decider witness for `L : Word → Bool`.
Every transition visited along the derivation from `BinaryMachine.initial x` to the halted
configuration satisfies `SpaceBounded S mid`, within `2 ^ (timeCoeff * S)` transitions. -/
structure BMPSpaceWitness (L : Word → Bool) where
  -- Finite 3-symbol `BinaryMachine` transition table.
  prog : BinaryMachine.Program
  -- Leading polynomial coefficient for the space bound `S`.
  spaceCoeff : Nat
  -- Polynomial degree for the space bound `S`.
  spaceDeg : Nat
  -- Exponential time constant `timeCoeff` giving transition budget `2 ^ (timeCoeff * S)`.
  timeCoeff : Nat
  -- Exact polynomial-space halting decidability specification.
  spec : ∀ x : Word,
    let S := spaceCoeff * (x.length + 1) ^ spaceDeg + x.length + 1
    ∃ t ≤ 2 ^ (timeCoeff * S), ∃ final : BinaryMachine.Config,
      Executes (BinaryMachine.step prog) (BinaryMachine.initial x) t final ∧
      SpaceBounded S final ∧
      (∀ k ≤ t, ∀ mid : BinaryMachine.Config,
        Executes (BinaryMachine.step prog) (BinaryMachine.initial x) k mid →
        SpaceBounded S mid) ∧
      BinaryMachine.haltOutput prog final = some (L x)

/-- Uniform deterministic polynomial space on physical 3-symbol `BinaryMachine`s (`PSPACE`). -/
def InBM_PSPACE (L : Word → Bool) : Prop := Nonempty (BMPSpaceWitness L)

/-- Step-counted deterministic execution maintaining `SpaceBounded S` across every prefix state. -/
def BoundedExec (S : Nat) (p : BinaryMachine.Program) (c₀ : BinaryMachine.Config)
    (t : Nat) (c₁ : BinaryMachine.Config) : Prop :=
  Executes (BinaryMachine.step p) c₀ t c₁ ∧
  ∀ k ≤ t, ∀ mid : BinaryMachine.Config,
    Executes (BinaryMachine.step p) c₀ k mid → SpaceBounded S mid

/-- Exact determinism for `Executes` over any `Option`-valued partial transition function. -/
theorem executes_det {C : Type} {f : C → Option C} :
    ∀ {k : Nat} {c₀ c₁ c₂ : C},
      Executes f c₀ k c₁ → Executes f c₀ k c₂ → c₁ = c₂
  | 0, _, _, _, .refl _, .refl _ => rfl
  | k + 1, _, _, _, .next hs1 h1, .next hs2 h2 => by
      have hmid : _ = _ := Option.some.inj (hs1.symm.trans hs2)
      rw [hmid] at h1
      exact executes_det h1 h2

/-- Splitting an `(a + b)`-step `Executes` derivation into an `a`-step prefix and `b`-step suffix. -/
theorem executes_add_split {C : Type} {f : C → Option C} :
    ∀ {a b : Nat} {c₀ c₂ : C},
      Executes f c₀ (a + b) c₂ → ∃ c₁ : C, Executes f c₀ a c₁ ∧ Executes f c₁ b c₂
  | 0, _, c₀, _, h => ⟨c₀, .refl _, by simpa using h⟩
  | a + 1, b, _, _, h => by
      rw [Nat.succ_add] at h
      cases h with
      | next hs hrest =>
          obtain ⟨c₁, ha, hb⟩ := executes_add_split hrest
          exact ⟨c₁, .next hs ha, hb⟩

/-- Zero-step `BoundedExec` when the initial configuration is `SpaceBounded S`. -/
theorem boundedExec_refl {S : Nat} {p : BinaryMachine.Program} {c : BinaryMachine.Config}
    (hs : SpaceBounded S c) : BoundedExec S p c 0 c :=
  ⟨.refl c, fun k hk _ he => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have := executes_det he (.refl c)
    subst this
    exact hs⟩

/-- Single-step `BoundedExec` when both endpoints satisfy `SpaceBounded S`. -/
theorem boundedExec_single {S : Nat} {p : BinaryMachine.Program} {c₀ c₁ : BinaryMachine.Config}
    (hstep : BinaryMachine.step p c₀ = some c₁)
    (hs0 : SpaceBounded S c₀) (hs1 : SpaceBounded S c₁) : BoundedExec S p c₀ 1 c₁ :=
  ⟨.next hstep (.refl c₁), fun k hk _ he => by
    rcases k with _ | k'
    · have := executes_det he (.refl c₀); subst this; exact hs0
    · have hk0 : k' = 0 := by omega
      subst hk0
      have := executes_det he (.next hstep (.refl c₁))
      subst this; exact hs1⟩

/-- Sequential composition of `BoundedExec` derivations preserving `SpaceBounded S`. -/
theorem boundedExec_comp {S : Nat} {p : BinaryMachine.Program} {c₀ c₁ c₂ : BinaryMachine.Config}
    {m n : Nat} (h1 : BoundedExec S p c₀ m c₁) (h2 : BoundedExec S p c₁ n c₂) :
    BoundedExec S p c₀ (m + n) c₂ := by
  refine ⟨execComp h1.1 h2.1, fun k hk mid he => ?_⟩
  by_cases hkm : k ≤ m
  · exact h1.2 k hkm mid he
  · have hmk : m + (k - m) = k := by omega
    rw [← hmk] at he
    obtain ⟨mid₀, hm, hrest⟩ := executes_add_split he
    have hmid0 : mid₀ = c₁ := executes_det hm h1.1
    rw [hmid0] at hrest
    exact h2.2 (k - m) (by omega) mid hrest

/-- Monotonicity of `BoundedExec` under weakening the space bound `S ≤ S'`. -/
theorem boundedExec_mono {S S' : Nat} {p : BinaryMachine.Program} {c₀ c₁ : BinaryMachine.Config}
    {t : Nat} (hle : S ≤ S') (h : BoundedExec S p c₀ t c₁) : BoundedExec S' p c₀ t c₁ :=
  ⟨h.1, fun k hk mid he => Nat.le_trans (h.2 k hk mid he) hle⟩

private theorem tape_len_step_le {p : BinaryMachine.Program} {c c' : BinaryMachine.Config}
    (hst : BinaryMachine.step p c = some c') :
    c'.2.1.length + 1 + c'.2.2.2.length ≤ c.2.1.length + 1 + c.2.2.2.length + 1 := by
  simp only [BinaryMachine.step] at hst
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [hl] at hst
  | some ins =>
      simp only [hl, Option.bind_some] at hst
      by_cases hlt : ins.1 < p.length
      · simp only [hlt, ↓reduceIte] at hst
        obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp hst
        dsimp only
        unfold BinaryMachine.action at ht'
        have htail : ∀ xs : List BinaryMachine.Symbol, xs.tail.length ≤ xs.length := fun xs => by
          cases xs <;> simp
        split_ifs at ht' <;>
          first
          | exact Option.noConfusion ht'
          | (obtain ⟨rfl⟩ := Option.some.inj ht'
             simp only [BinaryMachine.left, BinaryMachine.right, BinaryMachine.write, List.length_cons]
             have := htail c.2.1
             have := htail c.2.2.2
             omega)
      · simp [hlt] at hst

/-- Any `t`-step execution stays within initial tape size `+ t` at every intermediate state. -/
theorem boundedExec_of_executes {p : BinaryMachine.Program} :
    ∀ {t : Nat} {c₀ c₁ : BinaryMachine.Config},
      Executes (BinaryMachine.step p) c₀ t c₁ →
      BoundedExec (c₀.2.1.length + 1 + c₀.2.2.2.length + t) p c₀ t c₁
  | 0, c₀, _, .refl _ => boundedExec_refl (Nat.le_refl _)
  | t + 1, c₀, c₂, .next hst hrest => by
      have ih := boundedExec_of_executes hrest
      have htp := tape_len_step_le hst
      have h0 : SpaceBounded (c₀.2.1.length + 1 + c₀.2.2.2.length + (t + 1)) c₀ := by
        unfold SpaceBounded; omega
      have h1 := boundedExec_single hst h0 (by
        unfold SpaceBounded; omega)
      have ih' := boundedExec_mono (S' := c₀.2.1.length + 1 + c₀.2.2.2.length + (t + 1))
        (by omega) ih
      simpa only [Nat.one_add, Nat.add_comm 1 t] using boundedExec_comp h1 ih'

/-- Every intermediate space-`S` execution `BoundedExec S p c₀ t c₁` lifts to `stepNSpace p S t c₀ = some c₁`
and hence `stepPadSpace` on halting derivations. -/
theorem boundedExec_to_stepNSpace {S : Nat} {p : BinaryMachine.Program} :
    ∀ {t : Nat} {c₀ c₁ : BinaryMachine.Config},
      BoundedExec S p c₀ t c₁ → stepNSpace p S t c₀ = some c₁
  | 0, c₀, c₁, h => by
      have hs := h.2 0 (Nat.le_refl 0) c₀ (.refl c₀)
      have heq := executes_det h.1 (.refl c₀)
      subst heq
      simp only [stepNSpace, hs, ↓reduceIte]
  | t + 1, c₀, c₂, h => by
      cases h.1 with
      | next hst hrest =>
          have hs0 := h.2 0 (Nat.zero_le _) c₀ (.refl c₀)
          have hsub : BoundedExec S p _ t c₂ := ⟨hrest, fun k hk mid hm =>
            h.2 (k + 1) (Nat.succ_le_succ hk) mid (.next hst hm)⟩
          simp only [stepNSpace, hs0, ↓reduceIte, hst, Option.bind_some]
          exact boundedExec_to_stepNSpace hsub

/-- Any `BMPSpaceWitness` induces exact space-bounded padded trajectories `stepPadSpace`. -/
theorem bmPSpaceWitness_stepPadSpace {L : Word → Bool} (w : BMPSpaceWitness L) (x : Word) :
    let S := w.spaceCoeff * (x.length + 1) ^ w.spaceDeg + x.length + 1
    ∃ final : BinaryMachine.Config,
      stepPadSpace w.prog S (2 ^ (w.timeCoeff * S)) (BinaryMachine.initial x) = some final ∧
      BinaryMachine.haltOutput w.prog final = some (L x) := by
  intro S
  obtain ⟨t, ht, final, hex, hsf, hall, ho⟩ := w.spec x
  have hns : stepNSpace w.prog S t (BinaryMachine.initial x) = some final :=
    boundedExec_to_stepNSpace ⟨hex, hall⟩
  refine ⟨final, stepPadSpace_of_executes_halt w.prog S ht
    (BinaryMachine.haltOutput_halts w.prog final ho) hsf hex (fun _ _ => trivial) hns, ho⟩

end PhysicalPSpace

/-! ## Section 2: Constant-Space `CellTM` & In-Place `SProg` Compiler -/

section BoundedCellTM

/-- Four-symbol cell alphabet (`Fin 4`: `0` blank, `1` zero, `2` one, `3` separator). -/
abbrev Sym4 := Fin 4

/-- Two-bit physical encoding of `Sym4` (`(false,false)=blank`, `(false,true)=0`,
`(true,false)=1`, `(true,true)=separator`). -/
def sym4Bits : Sym4 → Bool × Bool
  | ⟨0, _⟩ => (false, false)
  | ⟨1, _⟩ => (false, true)
  | ⟨2, _⟩ => (true, false)
  | ⟨3, _⟩ => (true, true)

/-- Physical 2-symbol block for `s : Sym4` on `BinaryMachine`. -/
def encSym4 (s : Sym4) : List BinaryMachine.Symbol :=
  [some (sym4Bits s).1, some (sym4Bits s).2]

/-- Reversed 2-symbol block for left-half tape layout `l : List Sym4`. -/
def encSym4Rev (s : Sym4) : List BinaryMachine.Symbol :=
  [some (sym4Bits s).2, some (sym4Bits s).1]

/-- Head movement direction for `CellTM`. -/
inductive CellDir : Type where
  -- Remain on the current 2-bit cell.
  | stay : CellDir
  -- Shift left by one 2-bit cell.
  | left : CellDir
  -- Shift right by one 2-bit cell.
  | right : CellDir
  deriving DecidableEq, Repr

/-- Transition action of a `CellTM` with `Q` states. -/
inductive CellAct (Q : Nat) : Type where
  -- Write symbol, move in direction, and transition to next state.
  | step : Fin Q → Sym4 → CellDir → CellAct Q
  -- Halt immediately with Boolean output `ans`.
  | halt : Bool → CellAct Q
  deriving Repr

/-- Bounded-tape 4-symbol single-tape machine specification with `Q` states. -/
structure CellTM (Q : Nat) where
  -- Initial state index.
  start : Fin Q
  -- Deterministic transition function from `(state, scanned cell)`.
  delta : Fin Q → Sym4 → CellAct Q

/-- Logical tape configuration `(leftRev, head, right)` of a `CellTM`. -/
structure CellTape where
  -- Reversed prefix of `Sym4` cells strictly left of the head.
  leftRev : List Sym4
  -- Currently scanned `Sym4` cell.
  head : Sym4
  -- Suffix of `Sym4` cells strictly right of the head.
  right : List Sym4
  deriving DecidableEq

/-- Exact 1-step logical transition of `CellTM` when boundary cells are present on moves. -/
def cellTapeStep {Q : Nat} (M : CellTM Q) (q : Fin Q) (t : CellTape) :
    Sum (Option (Fin Q × CellTape)) Bool :=
  match M.delta q t.head with
  | .halt b => Sum.inr b
  | .step q' w .stay => Sum.inl (some (q', ⟨t.leftRev, w, t.right⟩))
  | .step q' w .left =>
      match t.leftRev with
      | [] => Sum.inl none
      | a :: ls => Sum.inl (some (q', ⟨ls, a, w :: t.right⟩))
  | .step q' w .right =>
      match t.right with
      | [] => Sum.inl none
      | c :: rs => Sum.inl (some (q', ⟨w :: t.leftRev, c, rs⟩))

/-- Physical `BinaryMachine.TapeData` representation of `t : CellTape` with fixed non-empty
external left/right pads (`padL, padR`). Head always rests at bit `0` of `t.head`. -/
def bmTapeOfCell (padL padR : List BinaryMachine.Symbol) (t : CellTape) :
    BinaryMachine.TapeData :=
  (t.leftRev.flatMap encSym4Rev ++ padL,
   some (sym4Bits t.head).1,
   some (sym4Bits t.head).2 :: (t.right.flatMap encSym4 ++ padR))

/-- Total physical tape length of `bmTapeOfCell padL padR t`. -/
theorem bmTapeOfCell_len (padL padR : List BinaryMachine.Symbol) (t : CellTape) :
    (bmTapeOfCell padL padR t).1.length + 1 + (bmTapeOfCell padL padR t).2.2.length =
      2 * (t.leftRev.length + 1 + t.right.length) + padL.length + padR.length := by
  have hl : (t.leftRev.flatMap encSym4Rev).length = 2 * t.leftRev.length := by
    induction t.leftRev with
    | nil => rfl
    | cons a _ ih => simp [encSym4Rev, ih]; omega
  have hr : (t.right.flatMap encSym4).length = 2 * t.right.length := by
    induction t.right with
    | nil => rfl
    | cons a _ ih => simp [encSym4, ih]; omega
  simp only [bmTapeOfCell, List.length_append, List.length_cons, hl, hr]
  omega

/-- Action table rows for a single `(act, q)` branch at state block `base + sub`.
Each branch uses exactly `5` rows (`+0` write bit1, `+1` move L, `+2` write bit0, `+3,+4` move dir).
Offset `24 * Q` is `halt false` and `24 * Q + 1` is `halt true`. -/
def compileCellActRows {Q : Nat} (sub base : Nat) : CellAct Q → BinaryMachine.Program
  | .halt false =>
      [constRow (base + 24 * Q) 4, constRow (sub + 1) 0, constRow (sub + 2) 0,
       constRow (sub + 3) 0, constRow (sub + 4) 0]
  | .halt true =>
      [constRow (base + 24 * Q + 1) 5, constRow (sub + 1) 0, constRow (sub + 2) 0,
       constRow (sub + 3) 0, constRow (sub + 4) 0]
  | .step q' w .stay =>
      let b0 := if (sym4Bits w).1 then 5 else 4
      let b1 := if (sym4Bits w).2 then 5 else 4
      [constRow (sub + 1) b1, constRow (sub + 2) 1,
       constRow (base + 24 * q'.val) b0,
       constRow (sub + 3) 0, constRow (sub + 4) 0]
  | .step q' w .left =>
      let b0 := if (sym4Bits w).1 then 5 else 4
      let b1 := if (sym4Bits w).2 then 5 else 4
      [constRow (sub + 1) b1, constRow (sub + 2) 1,
       constRow (sub + 3) b0, constRow (sub + 4) 1,
       constRow (base + 24 * q'.val) 1]
  | .step q' w .right =>
      let b0 := if (sym4Bits w).1 then 5 else 4
      let b1 := if (sym4Bits w).2 then 5 else 4
      [constRow (sub + 1) b1, constRow (sub + 2) 1,
       constRow (sub + 3) b0, constRow (sub + 4) 2,
       constRow (base + 24 * q'.val) 2]

/-- Length of `compileCellActRows` is identically `5`. -/
@[simp] theorem compileCellActRows_len {Q : Nat} (sub base : Nat) (a : CellAct Q) :
    (compileCellActRows sub base a).length = 5 := by
  cases a with
  | halt b => cases b <;> rfl
  | step _ _ d => cases d <;> rfl

/-- `24`-row state block for `q : Fin Q` inside `compileCellTM`: rows `0..2` read `(b0, b1)`
via non-mutating write ops on `b1` (`4` for `false`, `5` for `true`), leaving head at `b1`
before entering the 5-row action branch at `qs + 3, 8, 13, 18`. -/
def compileCellStateRows {Q : Nat} (M : CellTM Q) (base : Nat) (q : Fin Q) :
    BinaryMachine.Program :=
  let qs := base + 24 * q.val
  let r0 := branchRow (0, 0) (qs + 1, 2) (qs + 2, 2)
  let r1 := branchRow (0, 0) (qs + 3, 4) (qs + 8, 5)
  let r2 := branchRow (0, 0) (qs + 13, 4) (qs + 18, 5)
  r0 :: r1 :: r2 ::
    (compileCellActRows (qs + 3) base (M.delta q ⟨0, by decide⟩) ++
     compileCellActRows (qs + 8) base (M.delta q ⟨1, by decide⟩) ++
     compileCellActRows (qs + 13) base (M.delta q ⟨2, by decide⟩) ++
     compileCellActRows (qs + 18) base (M.delta q ⟨3, by decide⟩) ++
     [constRow qs 0])

/-- Exact row count `24` for `compileCellStateRows`. -/
@[simp] theorem compileCellStateRows_len {Q : Nat} (M : CellTM Q) (base : Nat) (q : Fin Q) :
    (compileCellStateRows M base q).length = 24 := by
  simp [compileCellStateRows]

/-- Full flat `BinaryMachine` rows for `M : CellTM Q` installed at offset `base`,
consisting of `Q` 24-row state blocks followed by two halt rows at `base + 24 * Q` (`false`)
and `base + 24 * Q + 1` (`true`). -/
def compileCellTMRows {Q : Nat} (M : CellTM Q) (base : Nat) : BinaryMachine.Program :=
  (List.finRange Q).flatMap (compileCellStateRows M base) ++
    [constRow (base + 24 * Q) 0, constRow (base + 24 * Q + 1) 0]

/-- Exact row count `24 * Q + 2` for `compileCellTMRows`. -/
@[simp] theorem compileCellTMRows_len {Q : Nat} (M : CellTM Q) (base : Nat) :
    (compileCellTMRows M base).length = 24 * Q + 2 := by
  have hfm : ((List.finRange Q).flatMap (compileCellStateRows M base)).length = 24 * Q := by
    have hgen : ∀ (qs : List (Fin Q)),
        (qs.flatMap (compileCellStateRows M base)).length = 24 * qs.length := by
      intro qs
      induction qs with
      | nil => rfl
      | cons q tl ih =>
          simp only [List.flatMap_cons, List.length_append, compileCellStateRows_len, ih,
            List.length_cons, Nat.mul_add, Nat.mul_one]
          omega
    rw [hgen, List.length_finRange]
  simp only [compileCellTMRows, List.length_append, hfm, List.length_cons, List.length_nil]

private theorem flatMap_cellStateRows_len {Q : Nat} (M : CellTM Q) (base : Nat) (qs : List (Fin Q)) :
    (qs.flatMap (compileCellStateRows M base)).length = 24 * qs.length := by
  induction qs with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, compileCellStateRows_len, ih,
        List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem list_split_at_getElem {α : Type} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length),
      xs = xs.take i ++ xs[i] :: xs.drop (i + 1)
  | _ :: _, 0, _ => rfl
  | a :: tl, i + 1, hi => by
      have h := list_split_at_getElem tl i (Nat.lt_of_succ_lt_succ hi)
      conv_lhs => rw [h]
      rfl

private theorem flatMap_cellStateRows_get {Q : Nat} (M : CellTM Q) (base : Nat)
    (q : Fin Q) (j : Nat) (hj : j < 24) :
    let allRows := (List.finRange Q).flatMap (compileCellStateRows M base)
    let qRows := compileCellStateRows M base q
    allRows[24 * q.val + j]? = qRows[j]? := by
  intro allRows qRows
  let fr := List.finRange Q
  have hlt : q.val < fr.length := by simp [fr]
  have hget : fr[q.val] = q := by simp [fr]
  have hsplit : fr = fr.take q.val ++ q :: fr.drop (q.val + 1) := by
    have ht := list_split_at_getElem fr q.val hlt
    rwa [hget] at ht
  have hpre : ((fr.take q.val).flatMap (compileCellStateRows M base)).length = 24 * q.val := by
    rw [flatMap_cellStateRows_len, List.length_take_of_le (by simp [fr])]
  have hall : allRows = fr.flatMap (compileCellStateRows M base) := rfl
  rw [hall, hsplit, List.flatMap_append, List.flatMap_cons, ← hpre,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact List.getElem?_append_left (by simp [hj])

/-- Installation predicate asserting `compileCellTMRows M base` resides verbatim inside `p`
starting at `base`. -/
def CellTMInstalled {Q : Nat} (M : CellTM Q) (p : BinaryMachine.Program) (base : Nat) : Prop :=
  base + (24 * Q + 2) ≤ p.length ∧
  ∀ j < 24 * Q + 2, let rows := compileCellTMRows M base; p[base + j]? = rows[j]?

private theorem cellTMInstalled_state_row {Q : Nat} {M : CellTM Q} {p : BinaryMachine.Program}
    {base : Nat} (hi : CellTMInstalled M p base) (q : Fin Q) {j : Nat} (hj : j < 24) :
    let qRows := compileCellStateRows M base q
    p[base + 24 * q.val + j]? = qRows[j]? := by
  intro qRows
  have hjtot : 24 * q.val + j < 24 * Q + 2 := by
    have : q.val + 1 ≤ Q := q.isLt
    have hmul : 24 * q.val + 24 ≤ 24 * Q := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 24 this
    omega
  rw [Nat.add_assoc, hi.2 (24 * q.val + j) hjtot]
  unfold compileCellTMRows
  rw [List.getElem?_append_left (by
    rw [flatMap_cellStateRows_len, List.length_finRange]
    have : q.val + 1 ≤ Q := q.isLt
    have hmul : 24 * q.val + 24 ≤ 24 * Q := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 24 this
    omega)]
  exact flatMap_cellStateRows_get M base q j hj

private theorem cellTMInstalled_halt_row {Q : Nat} {M : CellTM Q} {p : BinaryMachine.Program}
    {base : Nat} (hi : CellTMInstalled M p base) (b : Bool) :
    p[base + 24 * Q + (if b then 1 else 0)]? =
      some (constRow (base + 24 * Q + (if b then 1 else 0)) 0) := by
  have hjtot : 24 * Q + (if b then 1 else 0) < 24 * Q + 2 := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self _
  rw [Nat.add_assoc, hi.2 _ hjtot]
  unfold compileCellTMRows
  have hpre : ((List.finRange Q).flatMap (compileCellStateRows M base)).length = 24 * Q := by
    rw [flatMap_cellStateRows_len, List.length_finRange]
  rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left]
  cases b <;> rfl

private theorem branchRow_get {i0 i1 i2 : BinaryMachine.Instruction} (s : BinaryMachine.Symbol) :
    let row := branchRow i0 i1 i2
    row[Encodable.encode s]? =
      match s with | none => some i0 | some false => some i1 | some true => some i2 := by
  cases s with | none => rfl | some b => cases b <;> rfl

private theorem step_constRow {p : BinaryMachine.Program} {q next op : Nat} {t t' : BinaryMachine.TapeData}
    (hrow : p[q]? = some (constRow next op)) (hn : next < p.length)
    (ha : BinaryMachine.action op t = some t') :
    BinaryMachine.step p (q, t) = some (next, t') := by
  simp only [BinaryMachine.step, BinaryMachine.lookup, hrow, Option.bind_some, constRow_get, hn, ↓reduceIte, ha]
  rfl

private theorem flatMap_encSym4Rev_nonempty_cons (a : Sym4) (ls : List Sym4)
    (padL : List BinaryMachine.Symbol) :
    (a :: ls).flatMap encSym4Rev ++ padL =
      some (sym4Bits a).2 :: some (sym4Bits a).1 :: (ls.flatMap encSym4Rev ++ padL) := rfl

private theorem flatMap_encSym4_nonempty_cons (c : Sym4) (rs : List Sym4)
    (padR : List BinaryMachine.Symbol) :
    (c :: rs).flatMap encSym4 ++ padR =
      some (sym4Bits c).1 :: some (sym4Bits c).2 :: (rs.flatMap encSym4 ++ padR) := rfl

private theorem encSym4_write_eq (b : Bool) (t : BinaryMachine.TapeData) :
    BinaryMachine.action (if b then 5 else 4) t = some (BinaryMachine.write (some b) t) := by
  cases b <;> rfl

/-- Exact micro-step compilation of a single `CellTM` transition (`≤ 7` `BinaryMachine` steps)
preserving constant tape length `S := 2 * (t.leftRev.length + 1 + t.right.length) + padL.length + padR.length`
across every intermediate step. -/
theorem cellTM_step_boundedExec {Q : Nat} {M : CellTM Q} {p : BinaryMachine.Program}
    {base : Nat} (hi : CellTMInstalled M p base) (padL padR : List BinaryMachine.Symbol)
    (q : Fin Q) (t : CellTape) :
    let S := 2 * (t.leftRev.length + 1 + t.right.length) + padL.length + padR.length
    match cellTapeStep M q t with
    | Sum.inl none => True
    | Sum.inl (some (q', t')) =>
        ∃ k ≤ 7, BoundedExec S p
          (base + 24 * q.val, bmTapeOfCell padL padR t) k
          (base + 24 * q'.val, bmTapeOfCell padL padR t')
    | Sum.inr b =>
        ∃ final : BinaryMachine.Config, ∃ k ≤ 3,
          BoundedExec S p (base + 24 * q.val, bmTapeOfCell padL padR t) k final ∧
          BinaryMachine.haltOutput p final = some b := by
  intro S
  have hS0 : SpaceBounded S (base + 24 * q.val, bmTapeOfCell padL padR t) := by
    unfold SpaceBounded; rw [bmTapeOfCell_len]
  have hqs_lt : ∀ k < 24, base + 24 * q.val + k < p.length := fun k hk => by
    have : q.val + 1 ≤ Q := q.isLt
    have hmul : 24 * q.val + 24 ≤ 24 * Q := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 24 this
    exact Nat.lt_of_lt_of_le (by omega) hi.1
  have hq'_lt : ∀ q' : Fin Q, base + 24 * q'.val < p.length := fun q' => by
    have : q'.val + 1 ≤ Q := q'.isLt
    have hmul : 24 * q'.val + 24 ≤ 24 * Q := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 24 this
    exact Nat.lt_of_lt_of_le (by omega) hi.1
  have hhalt_lt : ∀ b : Bool, base + 24 * Q + (if b then 1 else 0) < p.length := fun b => by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact Nat.lt_of_lt_of_le (by omega) hi.1
  let b0 := (sym4Bits t.head).1; let b1 := (sym4Bits t.head).2
  let t1 : BinaryMachine.TapeData :=
    (some b0 :: (t.leftRev.flatMap encSym4Rev ++ padL), some b1, t.right.flatMap encSym4 ++ padR)
  have ht1_len : t1.1.length + 1 + t1.2.2.length = S := by
    have hlen := bmTapeOfCell_len padL padR t
    simp only [t1, bmTapeOfCell, List.length_cons] at hlen ⊢; omega
  have hs_row0 : p[base + 24 * q.val]? =
      some (branchRow (0, 0) (base + 24 * q.val + 1, 2) (base + 24 * q.val + 2, 2)) := by
    simpa [compileCellStateRows] using cellTMInstalled_state_row hi q (j := 0) (by decide)
  have he1 : BinaryMachine.step p (base + 24 * q.val, bmTapeOfCell padL padR t) =
      some (base + 24 * q.val + (if b0 then 2 else 1), t1) := by
    have hbr := branchRow_get (i0 := (0, 0)) (i1 := (base + 24 * q.val + 1, 2))
      (i2 := (base + 24 * q.val + 2, 2)) (some b0)
    dsimp only at hbr
    cases hb0 : b0 <;>
    · simp only [BinaryMachine.step, BinaryMachine.lookup]
      simp only [bmTapeOfCell, b0, hb0] at hbr ⊢
      rw [hs_row0]; simp only [Option.bind_some, hbr]
      simp only [hqs_lt 1 (by decide), hqs_lt 2 (by decide), ↓reduceIte,
        BinaryMachine.action, BinaryMachine.right, t1, b0, hb0]; rfl
  have hbe1 := boundedExec_single he1 hS0 (by unfold SpaceBounded; rw [ht1_len])
  let subOff : Nat := match t.head with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 18
  have he2 : BinaryMachine.step p (base + 24 * q.val + (if b0 then 2 else 1), t1) =
      some (base + 24 * q.val + subOff, t1) := by
    have hs1 : p[base + 24 * q.val + 1]? =
        some (branchRow (0, 0) (base + 24 * q.val + 3, 4) (base + 24 * q.val + 8, 5)) := by
      simpa [compileCellStateRows] using cellTMInstalled_state_row hi q (j := 1) (by decide)
    have hs2 : p[base + 24 * q.val + 2]? =
        some (branchRow (0, 0) (base + 24 * q.val + 13, 4) (base + 24 * q.val + 18, 5)) := by
      simpa [compileCellStateRows] using cellTMInstalled_state_row hi q (j := 2) (by decide)
    rcases hth : t.head with ⟨_ | _ | _ | _ | _, hlt⟩
    · simp only [b0, b1, subOff, t1, sym4Bits, hth, ↓reduceIte, Bool.false_eq_true]
      simp only [BinaryMachine.step, BinaryMachine.lookup, hs1, Option.bind_some, branchRow_get,
        hqs_lt 3 (by decide), ↓reduceIte, BinaryMachine.action, BinaryMachine.write]; rfl
    · simp only [b0, b1, subOff, t1, sym4Bits, hth, ↓reduceIte, Bool.false_eq_true]
      simp only [BinaryMachine.step, BinaryMachine.lookup, hs1, Option.bind_some, branchRow_get,
        hqs_lt 8 (by decide), ↓reduceIte, BinaryMachine.action, BinaryMachine.write]; rfl
    · simp only [b0, b1, subOff, t1, sym4Bits, hth, ↓reduceIte]
      simp only [BinaryMachine.step, BinaryMachine.lookup, hs2, Option.bind_some, branchRow_get,
        hqs_lt 13 (by decide), ↓reduceIte, BinaryMachine.action, BinaryMachine.write]; rfl
    · simp only [b0, b1, subOff, t1, sym4Bits, hth, ↓reduceIte]
      simp only [BinaryMachine.step, BinaryMachine.lookup, hs2, Option.bind_some, branchRow_get,
        hqs_lt 18 (by decide), ↓reduceIte, BinaryMachine.action, BinaryMachine.write]; rfl
    · exact absurd hlt (by omega)
  have hbe2 := boundedExec_comp hbe1 (boundedExec_single he2
    (by unfold SpaceBounded; rw [ht1_len]) (by unfold SpaceBounded; rw [ht1_len]))
  have hcons3 : ∀ (a b c : List BinaryMachine.Instruction) (xs : BinaryMachine.Program) (n : Nat),
      let rows := a :: b :: c :: xs; rows[n + 3]? = xs[n]? := fun _ _ _ _ _ => rfl
  have hact_row : ∀ (k : Fin 5),
      let actRows := compileCellActRows (base + 24 * q.val + subOff) base (M.delta q t.head)
      p[base + 24 * q.val + subOff + k.val]? = actRows[k.val]? := by
    intro k
    dsimp only
    have hj24 : subOff + k.val < 24 := by
      rcases hth : t.head with ⟨_ | _ | _ | _ | _, hlt⟩
      · simp [subOff, hth]; omega
      · simp [subOff, hth]; omega
      · simp [subOff, hth]; omega
      · simp [subOff, hth]; omega
      · exact absurd hlt (by omega)
    rw [Nat.add_assoc _ subOff k.val, cellTMInstalled_state_row hi q hj24]
    rcases hth : t.head with ⟨_ | _ | _ | _ | _, hlt⟩
    · simp only [compileCellStateRows, subOff, hth, Nat.add_comm 3 k.val, List.append_assoc]
      rw [hcons3, List.getElem?_append_left (by simp [k.isLt])]
    · simp only [compileCellStateRows, subOff, hth, show 8 + k.val = (5 + k.val) + 3 by omega, List.append_assoc]
      rw [hcons3, List.getElem?_append_right (by simp), compileCellActRows_len, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp [k.isLt])]
    · simp only [compileCellStateRows, subOff, hth,
        show 13 + k.val = (5 + (5 + k.val)) + 3 by omega, List.append_assoc]
      rw [hcons3, List.getElem?_append_right (by simp), compileCellActRows_len, Nat.add_sub_cancel_left,
        List.getElem?_append_right (by simp), compileCellActRows_len, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp [k.isLt])]
    · simp only [compileCellStateRows, subOff, hth,
        show 18 + k.val = (5 + (5 + (5 + k.val))) + 3 by omega, List.append_assoc]
      rw [hcons3, List.getElem?_append_right (by simp), compileCellActRows_len, Nat.add_sub_cancel_left,
        List.getElem?_append_right (by simp), compileCellActRows_len, Nat.add_sub_cancel_left,
        List.getElem?_append_right (by simp), compileCellActRows_len, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp [k.isLt])]
    · exact absurd hlt (by omega)
  have hlt_sub : ∀ k : Fin 5, base + 24 * q.val + subOff + k.val < p.length := fun k => by
    have hj24 : subOff + k.val < 24 := by
      rcases hth : t.head with ⟨_ | _ | _ | _ | _, hlt⟩
      · simp [subOff, hth]; omega
      · simp [subOff, hth]; omega
      · simp [subOff, hth]; omega
      · simp [subOff, hth]; omega
      · exact absurd hlt (by omega)
    rw [Nat.add_assoc]; exact hqs_lt _ hj24
  dsimp only [cellTapeStep]
  cases hdel : M.delta q t.head with
  | halt ans =>
      have hr0 := hact_row ⟨0, by decide⟩
      dsimp only at hr0; rw [hdel] at hr0
      have hrow0 : p[base + 24 * q.val + subOff]? =
          some (constRow (base + 24 * Q + (if ans then 1 else 0)) (if ans then 5 else 4)) := by
        cases ans <;> simpa [compileCellActRows] using hr0
      let tf : BinaryMachine.TapeData := (t1.1, some ans, t1.2.2)
      have htf_len : tf.1.length + 1 + tf.2.2.length = S := ht1_len
      have he3 := step_constRow hrow0 (hhalt_lt ans)
        (show BinaryMachine.action (if ans then 5 else 4) t1 = some tf by rw [encSym4_write_eq ans t1]; rfl)
      have hlt_h : BinaryMachine.haltOutput p (base + 24 * Q + (if ans then 1 else 0), tf) = some ans := by
        simp only [BinaryMachine.haltOutput, BinaryMachine.lookup, cellTMInstalled_halt_row hi ans,
          Option.bind_some, constRow_get, ↓reduceIte]
        rfl
      exact ⟨_, 3, by omega,
        boundedExec_comp hbe2 (boundedExec_single he3 (by unfold SpaceBounded; rw [ht1_len])
          (by unfold SpaceBounded; rw [htf_len])),
        hlt_h⟩
  | step q' w dir =>
      have hr0 := hact_row ⟨0, by decide⟩
      have hr1 := hact_row ⟨1, by decide⟩
      have hr2 := hact_row ⟨2, by decide⟩
      have hr3 := hact_row ⟨3, by decide⟩
      have hr4 := hact_row ⟨4, by decide⟩
      dsimp only at hr0 hr1 hr2 hr3 hr4
      rw [hdel] at hr0 hr1 hr2 hr3 hr4
      let w0 := (sym4Bits w).1; let w1 := (sym4Bits w).2
      let t2 : BinaryMachine.TapeData :=
        (some b0 :: (t.leftRev.flatMap encSym4Rev ++ padL), some w1, t.right.flatMap encSym4 ++ padR)
      let t3 : BinaryMachine.TapeData :=
        (t.leftRev.flatMap encSym4Rev ++ padL, some b0, some w1 :: (t.right.flatMap encSym4 ++ padR))
      let t4 : BinaryMachine.TapeData := bmTapeOfCell padL padR ⟨t.leftRev, w, t.right⟩
      have ht2_len : t2.1.length + 1 + t2.2.2.length = S := ht1_len
      have ht3_len : t3.1.length + 1 + t3.2.2.length = S := by
        have hlen := bmTapeOfCell_len padL padR t
        simp only [t3, bmTapeOfCell, List.length_cons] at hlen ⊢; omega
      have ht4_len : t4.1.length + 1 + t4.2.2.length = S :=
        bmTapeOfCell_len padL padR ⟨t.leftRev, w, t.right⟩
      have hrow0 : p[base + 24 * q.val + subOff]? =
          some (constRow (base + 24 * q.val + subOff + 1) (if w1 then 5 else 4)) := by
        cases dir <;> simpa [compileCellActRows, w1] using hr0
      have hrow1 : p[base + 24 * q.val + subOff + 1]? =
          some (constRow (base + 24 * q.val + subOff + 2) 1) := by
        cases dir <;> simpa [compileCellActRows] using hr1
      have he3 := step_constRow hrow0 (hlt_sub ⟨1, by decide⟩)
        (show BinaryMachine.action (if w1 then 5 else 4) t1 = some t2 by rw [encSym4_write_eq w1 t1]; rfl)
      have he4 := step_constRow hrow1 (hlt_sub ⟨2, by decide⟩)
        (show BinaryMachine.action 1 t2 = some t3 from rfl)
      have hbe4 := boundedExec_comp hbe2 (boundedExec_comp
        (boundedExec_single he3 (by unfold SpaceBounded; rw [ht1_len]) (by unfold SpaceBounded; rw [ht2_len]))
        (boundedExec_single he4 (by unfold SpaceBounded; rw [ht2_len]) (by unfold SpaceBounded; rw [ht3_len])))
      cases dir with
      | stay =>
          have hrow2 : p[base + 24 * q.val + subOff + 2]? =
              some (constRow (base + 24 * q'.val) (if w0 then 5 else 4)) := by
            simpa [compileCellActRows, w0] using hr2
          have he5 := step_constRow hrow2 (hq'_lt q')
            (show BinaryMachine.action (if w0 then 5 else 4) t3 = some t4 by
              rw [encSym4_write_eq w0 t3]; rfl)
          exact ⟨5, by omega, boundedExec_comp hbe4
            (boundedExec_single he5 (by unfold SpaceBounded; rw [ht3_len]) (by unfold SpaceBounded; rw [ht4_len]))⟩
      | left =>
          cases htl : t.leftRev with
          | nil => exact trivial
          | cons a ls =>
              have hrow2 : p[base + 24 * q.val + subOff + 2]? =
                  some (constRow (base + 24 * q.val + subOff + 3) (if w0 then 5 else 4)) := by
                simpa [compileCellActRows, w0] using hr2
              have hrow3 : p[base + 24 * q.val + subOff + 3]? =
                  some (constRow (base + 24 * q.val + subOff + 4) 1) := by
                simpa [compileCellActRows] using hr3
              have hrow4 : p[base + 24 * q.val + subOff + 4]? =
                  some (constRow (base + 24 * q'.val) 1) := by
                simpa [compileCellActRows] using hr4
              have ht4_eq : t4 = bmTapeOfCell padL padR ⟨a :: ls, w, t.right⟩ := by
                simp only [t4, htl]
              let t5 : BinaryMachine.TapeData :=
                (some (sym4Bits a).1 :: (ls.flatMap encSym4Rev ++ padL), some (sym4Bits a).2,
                  some w0 :: some w1 :: (t.right.flatMap encSym4 ++ padR))
              let t6 : BinaryMachine.TapeData := bmTapeOfCell padL padR ⟨ls, a, w :: t.right⟩
              have ht5_len : t5.1.length + 1 + t5.2.2.length = S := by
                have := ht4_len; rw [ht4_eq] at this
                simp only [t5, bmTapeOfCell, flatMap_encSym4Rev_nonempty_cons, List.length_cons,
                  List.length_append] at this ⊢; omega
              have ht6_len : t6.1.length + 1 + t6.2.2.length = S := by
                have := ht4_len; rw [ht4_eq] at this
                simp only [t6, bmTapeOfCell, List.length_cons, List.length_append, List.flatMap_cons,
                  encSym4Rev, encSym4] at this ⊢; omega
              have he5 := step_constRow hrow2 (hlt_sub ⟨3, by decide⟩)
                (show BinaryMachine.action (if w0 then 5 else 4) t3 = some t4 by
                  rw [encSym4_write_eq w0]; rfl)
              have he6 := step_constRow hrow3 (hlt_sub ⟨4, by decide⟩)
                (show BinaryMachine.action 1 t4 = some t5 by
                  rw [ht4_eq]; dsimp only [t5, bmTapeOfCell, flatMap_encSym4Rev_nonempty_cons]; rfl)
              have he7 := step_constRow hrow4 (hq'_lt q')
                (show BinaryMachine.action 1 t5 = some t6 by
                  dsimp only [t5, t6, bmTapeOfCell, flatMap_encSym4_nonempty_cons, w0, w1]; rfl)
              exact ⟨7, by omega, boundedExec_comp hbe4 (boundedExec_comp
                (boundedExec_single he5 (by unfold SpaceBounded; rw [ht3_len]) (by unfold SpaceBounded; rw [ht4_len]))
                (boundedExec_comp
                  (boundedExec_single he6 (by unfold SpaceBounded; rw [ht4_len]) (by unfold SpaceBounded; rw [ht5_len]))
                  (boundedExec_single he7 (by unfold SpaceBounded; rw [ht5_len])
                    (by unfold SpaceBounded; rw [ht6_len]))))⟩
      | right =>
          cases htr : t.right with
          | nil => exact trivial
          | cons c rs =>
              have hrow2 : p[base + 24 * q.val + subOff + 2]? =
                  some (constRow (base + 24 * q.val + subOff + 3) (if w0 then 5 else 4)) := by
                simpa [compileCellActRows, w0] using hr2
              have hrow3 : p[base + 24 * q.val + subOff + 3]? =
                  some (constRow (base + 24 * q.val + subOff + 4) 2) := by
                simpa [compileCellActRows] using hr3
              have hrow4 : p[base + 24 * q.val + subOff + 4]? =
                  some (constRow (base + 24 * q'.val) 2) := by
                simpa [compileCellActRows] using hr4
              have ht4_eq : t4 = bmTapeOfCell padL padR ⟨t.leftRev, w, c :: rs⟩ := by
                simp only [t4, htr]
              let t5 : BinaryMachine.TapeData :=
                (some w0 :: (t.leftRev.flatMap encSym4Rev ++ padL), some w1,
                  some (sym4Bits c).1 :: some (sym4Bits c).2 :: (rs.flatMap encSym4 ++ padR))
              let t6 : BinaryMachine.TapeData := bmTapeOfCell padL padR ⟨w :: t.leftRev, c, rs⟩
              have ht5_len : t5.1.length + 1 + t5.2.2.length = S := by
                have := ht4_len; rw [ht4_eq] at this
                simp only [t5, bmTapeOfCell, flatMap_encSym4_nonempty_cons, List.length_cons,
                  List.length_append] at this ⊢; omega
              have ht6_len : t6.1.length + 1 + t6.2.2.length = S := by
                have := ht4_len; rw [ht4_eq] at this
                simp only [t6, bmTapeOfCell, List.length_cons, List.length_append, List.flatMap_cons,
                  encSym4Rev, encSym4] at this ⊢; omega
              have he5 := step_constRow hrow2 (hlt_sub ⟨3, by decide⟩)
                (show BinaryMachine.action (if w0 then 5 else 4) t3 = some t4 by
                  rw [encSym4_write_eq w0]; rfl)
              have he6 := step_constRow hrow3 (hlt_sub ⟨4, by decide⟩)
                (show BinaryMachine.action 2 t4 = some t5 by
                  rw [ht4_eq]; dsimp only [t5, bmTapeOfCell, flatMap_encSym4_nonempty_cons, w0, w1]; rfl)
              have he7 := step_constRow hrow4 (hq'_lt q')
                (show BinaryMachine.action 2 t5 = some t6 by
                  dsimp only [t5, t6, bmTapeOfCell, flatMap_encSym4Rev_nonempty_cons, w0, w1]; rfl)
              exact ⟨7, by omega, boundedExec_comp hbe4 (boundedExec_comp
                (boundedExec_single he5 (by unfold SpaceBounded; rw [ht3_len]) (by unfold SpaceBounded; rw [ht4_len]))
                (boundedExec_comp
                  (boundedExec_single he6 (by unfold SpaceBounded; rw [ht4_len]) (by unfold SpaceBounded; rw [ht5_len]))
                  (boundedExec_single he7 (by unfold SpaceBounded; rw [ht5_len])
                    (by unfold SpaceBounded; rw [ht6_len]))))⟩

end BoundedCellTM

/-! ## Section 3: Relocatable `CellBlock`s & In-Place Constant-Space `SProg` Machine -/

section InPlaceStackMachine

/-- Cell-level symbolic transition action targeting raw `Nat` state offsets before linking. -/
inductive CellRawAct : Type where
  -- Write symbol, move head, and jump to raw state index `next`.
  | step : Nat → Sym4 → CellDir → CellRawAct
  -- Halt immediately with Boolean output `b`.
  | halt : Bool → CellRawAct
  deriving DecidableEq, Repr

/-- Cell-level symbolic transition row (`4` branches indexed by `Sym4`). -/
abbrev CellRow := Sym4 → CellRawAct

/-- Relocatable `CellTM` assembly block with `k` outgoing control-flow exits. -/
structure CellBlock (k : Nat) where
  -- Number of `CellTM` state rows allocated by this block.
  len : Nat
  -- Row generator given base state `base` and exit targets `exits : Fin k → Nat`.
  rows : Nat → (Fin k → Nat) → List CellRow
  -- Length invariant guaranteeing `rows` always emits exactly `len` rows.
  rows_len : ∀ base exits, (rows base exits).length = len
  -- Exit index used when `len = 0` (`0` by default; preserved through `retarget` and `seq`).
  zeroExit : Nat
  -- Proof that `zeroExit < k` whenever `0 < k`.
  zeroExit_lt : 0 < k → zeroExit < k

/-- Entry state index of a `CellBlock k` placed at `base`. -/
def cellEntry {k : Nat} (B : CellBlock k) (base : Nat) (exits : Fin k → Nat) : Nat :=
  if B.len = 0 then (if hk : 0 < k then exits ⟨B.zeroExit, B.zeroExit_lt hk⟩ else base) else base

/-- Installation predicate asserting `B` sits verbatim inside table `rows : List CellRow`
at offset `base`, with all exits strictly below `rows.length`. -/
def CellBlkInst {k : Nat} (B : CellBlock k) (rows : List CellRow)
    (base : Nat) (exits : Fin k → Nat) : Prop :=
  (∀ i : Fin k, exits i < rows.length) ∧ base + B.len ≤ rows.length ∧
  ∀ j < B.len, let bs := B.rows base exits; rows[base + j]? = bs[j]?

/-- Empty 0-state `CellBlock 1` immediately forwarding exit `0`. -/
def CellBlock.nop : CellBlock 1 :=
  ⟨0, fun _ _ => [], fun _ _ => rfl, 0, fun h => h⟩

/-- Single-row unconditional action `CellBlock 1`. -/
def CellBlock.atom (act : CellRawAct) : CellBlock 1 :=
  ⟨1, fun _ exits => [fun _ => match act with
    | .step _ w d => .step (exits 0) w d
    | .halt b => .halt b], fun _ _ => rfl, 0, fun h => h⟩

/-- Single-row 4-way dispatch on the scanned `Sym4` cell (`0..3`). -/
def CellBlock.branch4 {k : Nat} (f : Sym4 → Fin k × Sym4 × CellDir) : CellBlock k :=
  ⟨1, fun _ exits => [fun s => let p := f s; .step (exits p.1) p.2.1 p.2.2], fun _ _ => rfl,
    0, fun h => h⟩

/-- Reindex exits of a `CellBlock` without adding rows. -/
def CellBlock.retarget {m k : Nat} (B : CellBlock m) (f : Fin m → Fin k) : CellBlock k :=
  ⟨B.len, fun base exits => B.rows base (fun i => exits (f i)), fun _ _ => B.rows_len _ _,
    if h : 0 < m then (f ⟨B.zeroExit, B.zeroExit_lt h⟩).val else 0,
    fun hk => by
      by_cases hm : 0 < m
      · simp only [hm, ↓reduceDIte]; exact (f _).isLt
      · simp only [hm, ↓reduceDIte]; exact hk⟩

/-- Sequential composition `B₁.seq B₂` wiring `B₁`'s unique exit to `B₂`'s entry. -/
def CellBlock.seq {k : Nat} (B₁ : CellBlock 1) (B₂ : CellBlock k) : CellBlock k :=
  ⟨B₁.len + B₂.len, fun base exits =>
    B₁.rows base (fun _ => cellEntry B₂ (base + B₁.len) exits) ++ B₂.rows (base + B₁.len) exits,
    fun _ _ => by rw [List.length_append, B₁.rows_len, B₂.rows_len],
    B₂.zeroExit, B₂.zeroExit_lt⟩

/-- Two-way branching composition `B.seq2 C₀ C₁` routing exit `0` to `C₀` and exit `1` to `C₁`. -/
def CellBlock.seq2 {k : Nat} (B : CellBlock 2) (C₀ C₁ : CellBlock k) : CellBlock k :=
  ⟨B.len + C₀.len + C₁.len, fun base exits =>
    let ex := exits2 (cellEntry C₀ (base + B.len) exits) (cellEntry C₁ (base + B.len + C₀.len) exits)
    B.rows base ex ++ C₀.rows (base + B.len) exits ++ C₁.rows (base + B.len + C₀.len) exits,
    fun _ _ => by simp only [List.length_append, B.rows_len, C₀.rows_len, C₁.rows_len],
    0, fun h => h⟩

/-- Three-way branching composition `B.seq3 C₀ C₁ C₂`. -/
def CellBlock.seq3 {k : Nat} (B : CellBlock 3) (C₀ C₁ C₂ : CellBlock k) : CellBlock k :=
  ⟨B.len + C₀.len + C₁.len + C₂.len, fun base exits =>
    let ex : Fin 3 → Nat := fun i => match i with
      | ⟨0, _⟩ => cellEntry C₀ (base + B.len) exits
      | ⟨1, _⟩ => cellEntry C₁ (base + B.len + C₀.len) exits
      | ⟨2, _⟩ => cellEntry C₂ (base + B.len + C₀.len + C₁.len) exits
    B.rows base ex ++ C₀.rows (base + B.len) exits ++
      C₁.rows (base + B.len + C₀.len) exits ++ C₂.rows (base + B.len + C₀.len + C₁.len) exits,
    fun _ _ => by simp only [List.length_append, B.rows_len, C₀.rows_len, C₁.rows_len, C₂.rows_len],
    0, fun h => h⟩

/-- Loop combinator wrapping a 2-exit body `B` (`exit 0` escapes loop, `exit 1` jumps back to
`cellEntry B base ...`). Requires `0 < B.len`. -/
def CellBlock.loop (B : CellBlock 2) : CellBlock 1 :=
  ⟨B.len, fun base exits => B.rows base (exits2 (exits 0) base), fun _ _ => B.rows_len _ _,
    0, fun h => h⟩

/-- Repeat block `B : CellBlock 1` `n` times in sequence. -/
def cellRep : Nat → CellBlock 1 → CellBlock 1
  | 0, _ => CellBlock.nop
  | n + 1, B => B.seq (cellRep n B)

/-- Convert any closed non-empty `List CellRow` table into a concrete `CellTM table.length`
transition machine starting at `0`. -/
def cellTMOfRows (rows : List CellRow) (hne : 0 < rows.length) : CellTM rows.length where
  start := ⟨0, hne⟩
  delta q s := match rows[q.val] s with
    | .halt b => .halt b
    | .step nxt w d =>
        if h : nxt < rows.length then .step ⟨nxt, h⟩ w d else .halt false

/-- Multi-step transition relation `CellExec M steps q₀ t₀ q₁ t₁` counting exact `CellTM` steps
with boundary-preserving moves. -/
inductive CellExec {Q : Nat} (M : CellTM Q) : Nat → Fin Q → CellTape → Fin Q → CellTape → Prop where
  | refl (q : Fin Q) (t : CellTape) : CellExec M 0 q t q t
  | step {n : Nat} {q₀ q₁ q₂ : Fin Q} {t₀ t₁ t₂ : CellTape} :
      cellTapeStep M q₀ t₀ = Sum.inl (some (q₁, t₁)) →
      CellExec M n q₁ t₁ q₂ t₂ →
      CellExec M (n + 1) q₀ t₀ q₂ t₂

/-- Transitivity of `CellExec`. -/
theorem CellExec.trans {Q : Nat} {M : CellTM Q} {m n : Nat} {q₀ q₁ q₂ : Fin Q}
    {t₀ t₁ t₂ : CellTape} (h1 : CellExec M m q₀ t₀ q₁ t₁) (h2 : CellExec M n q₁ t₁ q₂ t₂) :
    CellExec M (m + n) q₀ t₀ q₂ t₂ := by
  induction h1 with
  | refl => rwa [Nat.zero_add]
  | step hs _ ih => rw [Nat.succ_add]; exact .step hs (ih h2)

/-- Compile every `CellExec M n q₀ t₀ q₁ t₁` derivation into a physical `BoundedExec` on any
`p` installing `M` at `base`, using `≤ 7 * n` physical transitions and constant space `S`. -/
theorem cellExec_to_boundedExec {Q : Nat} {M : CellTM Q} {p : BinaryMachine.Program}
    {base : Nat} (hi : CellTMInstalled M p base) (padL padR : List BinaryMachine.Symbol) :
    ∀ {n : Nat} {q₀ q₁ : Fin Q} {t₀ t₁ : CellTape},
      CellExec M n q₀ t₀ q₁ t₁ →
      ∃ k ≤ 7 * n,
        2 * (t₁.leftRev.length + 1 + t₁.right.length) + padL.length + padR.length =
          2 * (t₀.leftRev.length + 1 + t₀.right.length) + padL.length + padR.length ∧
        BoundedExec (2 * (t₀.leftRev.length + 1 + t₀.right.length) + padL.length + padR.length)
          p (base + 24 * q₀.val, bmTapeOfCell padL padR t₀) k
          (base + 24 * q₁.val, bmTapeOfCell padL padR t₁)
  | 0, q₀, _, t₀, _, .refl _ _ =>
      ⟨0, Nat.zero_le _, rfl, boundedExec_refl (by unfold SpaceBounded; rw [bmTapeOfCell_len])⟩
  | n + 1, q₀, q₂, t₀, t₂, .step (q₁ := q₁) (t₁ := t₁) hs hrest => by
      have h1 := cellTM_step_boundedExec hi padL padR q₀ t₀
      rw [hs] at h1
      obtain ⟨k1, hk1, hbe1⟩ := h1
      obtain ⟨k2, hk2, hlen2, hbe2⟩ := cellExec_to_boundedExec hi padL padR hrest
      have hlen1 : 2 * (t₁.leftRev.length + 1 + t₁.right.length) + padL.length + padR.length =
          2 * (t₀.leftRev.length + 1 + t₀.right.length) + padL.length + padR.length := by
        dsimp only [cellTapeStep] at hs
        cases hdel : M.delta q₀ t₀.head with
        | halt _ => simp [hdel] at hs
        | step _ _ dir =>
            simp only [hdel] at hs
            cases dir with
            | stay =>
                simp only [Sum.inl.injEq, Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨_, rfl⟩; rfl
            | left =>
                cases htl : t₀.leftRev <;> simp [htl] at hs
                rcases hs with ⟨_, rfl⟩; simp [List.length_cons]; omega
            | right =>
                cases htr : t₀.right <;> simp [htr] at hs
                rcases hs with ⟨_, rfl⟩; simp [List.length_cons]; omega
      rw [hlen1] at hbe2 hlen2
      exact ⟨k1 + k2, by omega, hlen2, boundedExec_comp hbe1 hbe2⟩

/-- `Sym4` tape symbols: `0=blank`, `1=zero`, `2=one`, `3=sep`. -/
def symBlank : Sym4 := ⟨0, by decide⟩
/-- `Sym4` zero bit symbol `1`. -/
def symZero : Sym4 := ⟨1, by decide⟩
/-- `Sym4` one bit symbol `2`. -/
def symOne : Sym4 := ⟨2, by decide⟩
/-- `Sym4` stack separator symbol `3`. -/
def symSep : Sym4 := ⟨3, by decide⟩

/-- Encode a Boolean bit into `symZero` / `symOne`. -/
def symOfBit (b : Bool) : Sym4 := if b then symOne else symZero

/-- Encode a `Word` as `Sym4` bit symbols followed by `symSep`. -/
def encSlot4 (w : Word) : List Sym4 := w.map symOfBit ++ [symSep]

/-- Encode an entire `SState k` into the `Sym4` arena payload `encSlots4 s`. -/
def encSlots4 {k : Nat} (s : SState k) : List Sym4 :=
  (stoList s).flatMap encSlot4

/-- Fixed-capacity `CellTape` representing `s : SState k` when `totalLen s ≤ Cap`.
Head sits on `#₀` (`symSep`), preceded by `[symBlank]` left guard and followed by `encSlots4 s`
plus `Cap - totalLen s + 1` trailing `symBlank`s and right guard `[symSep]`. -/
def arenaTape {k : Nat} (Cap : Nat) (s : SState k) : CellTape :=
  ⟨[symBlank], symSep, encSlots4 s ++ List.replicate (Cap - totalLen s + 1) symBlank ++ [symSep]⟩

/-- Total cell count of `arenaTape Cap s` whenever `totalLen s ≤ Cap` depends only on `Cap` and `k`. -/
theorem arenaTape_cell_count {k : Nat} (Cap : Nat) (s : SState k) (hle : totalLen s ≤ Cap) :
    (arenaTape Cap s).leftRev.length + 1 + (arenaTape Cap s).right.length = Cap + k + 4 := by
  have henc_len : (encSlots4 s).length = totalLen s + k := by
    unfold encSlots4 totalLen
    have hgen : ∀ ws : List Word, (ws.flatMap encSlot4).length = (ws.map List.length).sum + ws.length := by
      intro ws; induction ws with
      | nil => rfl
      | cons w tl ih =>
          simp only [List.flatMap_cons, List.length_append, encSlot4, List.length_map,
            List.length_cons, List.length_nil, List.map_cons, List.sum_cons, ih]
          omega
    have hsto : (stoList s).length = k := by simp [stoList]
    rw [hgen, hsto]
  simp only [arenaTape, List.length_cons, List.length_nil, List.length_append, List.length_replicate,
    henc_len]
  omega

/-- Skip forward past the next `symSep` cell (assuming head starts inside/at start of a slot). -/
def skipSepCell : CellBlock 1 :=
  CellBlock.loop <| CellBlock.branch4 fun s =>
    if s = symSep then (⟨0, by decide⟩, symSep, .right) else (⟨1, by decide⟩, s, .right)

/-- Walk left from anywhere strictly right of the left-guard `symBlank` back onto `#₀`,
leaving `symBlank` intact on the left and resting head on `#₀` (`symSep`). -/
def walkHomeCell : CellBlock 1 :=
  CellBlock.loop <| CellBlock.branch4 fun s =>
    if s = symBlank then (⟨0, by decide⟩, symBlank, .right) else (⟨1, by decide⟩, s, .left)

private def shiftInsertBody (b : Bool) : CellBlock 1 := ⟨4, fun base exits =>
  let nextH := exits 0
  [fun s =>
     if s = symBlank then .step nextH (symOfBit b) .stay
     else if s = symZero then .step (base + 1) (symOfBit b) .right
     else if s = symOne then .step (base + 2) (symOfBit b) .right
     else .step (base + 3) (symOfBit b) .right,
   fun s =>
     if s = symBlank then .step nextH symZero .stay
     else if s = symZero then .step (base + 1) symZero .right
     else if s = symOne then .step (base + 2) symZero .right
     else .step (base + 3) symZero .right,
   fun s =>
     if s = symBlank then .step nextH symOne .stay
     else if s = symZero then .step (base + 1) symOne .right
     else if s = symOne then .step (base + 2) symOne .right
     else .step (base + 3) symOne .right,
   fun s =>
     if s = symBlank then .step nextH symSep .stay
     else if s = symZero then .step (base + 1) symSep .right
     else if s = symOne then .step (base + 2) symSep .right
     else .step (base + 3) symSep .right],
  fun _ _ => rfl, 0, fun h => h⟩

/-- Shift cells right starting with incoming bit symbol `symOfBit b` until hitting
`symBlank` (consuming one padding blank), then return home via `walkHomeCell`. -/
def shiftInsertCell (b : Bool) : CellBlock 1 :=
  (shiftInsertBody b).seq walkHomeCell

private def findBlankCell : CellBlock 1 :=
  CellBlock.loop <| CellBlock.branch4 fun s =>
    if s = symBlank then (⟨0, by decide⟩, symBlank, .left) else (⟨1, by decide⟩, s, .right)

private def shiftLeftBody : CellBlock 1 := ⟨4, fun base exits =>
  let nextH := exits 0
  [fun s =>
     if s = symBlank then .step nextH symBlank .stay
     else if s = symZero then .step (base + 1) symBlank .left
     else if s = symOne then .step (base + 2) symBlank .left
     else .step (base + 3) symBlank .left,
   fun s =>
     if s = symBlank then .step nextH symZero .stay
     else if s = symZero then .step (base + 1) symZero .left
     else if s = symOne then .step (base + 2) symZero .left
     else .step (base + 3) symZero .left,
   fun s =>
     if s = symBlank then .step nextH symOne .stay
     else if s = symZero then .step (base + 1) symOne .left
     else if s = symOne then .step (base + 2) symOne .left
     else .step (base + 3) symOne .left,
   fun s =>
     if s = symBlank then .step nextH symSep .stay
     else if s = symZero then .step (base + 1) symSep .left
     else if s = symOne then .step (base + 2) symSep .left
     else .step (base + 3) symSep .left],
  fun _ _ => rfl, 0, fun h => h⟩

/-- Walk right until seeing trailing `symBlank`, step left once, then shift left until
filling the marked `symBlank` hole, then return home via `walkHomeCell`. -/
def shiftDeleteLeftCell : CellBlock 1 :=
  findBlankCell.seq (shiftLeftBody.seq walkHomeCell)

private def seekStepCell : CellBlock 1 :=
  CellBlock.branch4 fun s => (⟨0, by decide⟩, s, .right)

/-- Seek from `#₀` to slot `j`'s first cell (`move R` once, then `cellRep j skipSepCell`). -/
def seekSlotCell (j : Nat) : CellBlock 1 :=
  seekStepCell.seq (cellRep j skipSepCell)

/-- Compile `SProg.push j b` to `CellBlock 1`. -/
def pushSlotCell (j : Nat) (b : Bool) : CellBlock 1 :=
  (seekSlotCell j).seq (shiftInsertCell b)

private def popDispCell : CellBlock 3 :=
  CellBlock.branch4 fun s =>
    if s = symZero then (⟨1, by decide⟩, symBlank, .right)
    else if s = symOne then (⟨2, by decide⟩, symBlank, .right)
    else (⟨0, by decide⟩, s, .left)

private def popTailCell : CellBlock 3 :=
  popDispCell.seq3
    (walkHomeCell.retarget fun _ => ⟨0, by decide⟩)
    (shiftDeleteLeftCell.retarget fun _ => ⟨1, by decide⟩)
    (shiftDeleteLeftCell.retarget fun _ => ⟨2, by decide⟩)

/-- Dispatch 3-way on the top symbol of slot `j` (`0=nil` -> walkHome & exit 0,
`1=false` -> mark hole & shiftDeleteLeftCell & exit 1, `2=true` -> mark hole & shiftDeleteLeftCell & exit 2). -/
def popSlotCell (j : Nat) : CellBlock 3 :=
  (seekSlotCell j).seq popTailCell

private def compileWhileBody {k : Nat} (j : Fin k) (body0 body1 : CellBlock 1) : CellBlock 2 :=
  (popSlotCell j.val).seq3
    (CellBlock.nop.retarget fun _ => ⟨0, by decide⟩)
    (body0.retarget fun _ => ⟨1, by decide⟩)
    (body1.retarget fun _ => ⟨1, by decide⟩)

/-- Compile any structured `SProg k` into a `CellBlock 1`. -/
def compileSProgCell {k : Nat} : SProg k → CellBlock 1
  | .nop => CellBlock.nop
  | .push j b => pushSlotCell j.val b
  | .pop j pN p0 p1 =>
      (popSlotCell j.val).seq3 (compileSProgCell pN) (compileSProgCell p0) (compileSProgCell p1)
  | .seq p1 p2 => (compileSProgCell p1).seq (compileSProgCell p2)
  | .whilePop j p0 p1 =>
      CellBlock.loop (compileWhileBody j (compileSProgCell p0) (compileSProgCell p1))

private def wrapExtCell : CellBlock 0 :=
  seekStepCell.seq ⟨1, fun _ _ => [fun s => .halt (s = symOne)], fun _ _ => rfl, 0, fun h => h⟩

/-- Wrap a `CellBlock 1` with final output extraction: after exiting `B`, move right onto
`(s' 0)[0]` and halt with `true` iff `(s' 0).head? = some true` (`symOne`), else `false`. -/
def wrapDeciderCell (B : CellBlock 1) : CellBlock 0 :=
  B.seq wrapExtCell

private theorem cellBlkInst_toProgram {k : Nat} (B : CellBlock k) (exits : Fin k → Nat) :
    CellBlkInst B (B.rows 0 exits) 0 exits ↔ ∀ i : Fin k, exits i < B.len := by
  constructor
  · intro h i; simpa [B.rows_len] using h.1 i
  · intro hex
    refine ⟨?_, ?_, ?_⟩
    · intro i; rw [B.rows_len]; exact hex i
    · rw [Nat.zero_add, B.rows_len]
    · intro j hj; rw [Nat.zero_add]

private theorem cellBlkInst_retarget {m k : Nat} {B : CellBlock m} {f : Fin m → Fin k}
    {rows : List CellRow} {base : Nat} {exits : Fin k → Nat}
    (h : CellBlkInst (B.retarget f) rows base exits) :
    CellBlkInst B rows base (fun i => exits (f i)) :=
  ⟨fun i => h.1 (f i), h.2.1, h.2.2⟩

/-- Entry state index of any positive-length `CellBlock k` placed at `base` equals `base`. -/
theorem cellEntry_pos {k : Nat} {B : CellBlock k} (hp : 0 < B.len)
    (base : Nat) (exits : Fin k → Nat) :
    cellEntry B base exits = base := by
  unfold cellEntry; simp [Nat.ne_of_gt hp]

private theorem cellEntry_retarget {m k : Nat} (hm : 0 < m) (B : CellBlock m)
    (f : Fin m → Fin k) (base : Nat) (exits : Fin k → Nat) :
    cellEntry (B.retarget f) base exits = cellEntry B base (fun i => exits (f i)) := by
  have hzero : (B.retarget f).zeroExit = (f ⟨B.zeroExit, B.zeroExit_lt hm⟩).val := by
    change (if h : 0 < m then (f ⟨B.zeroExit, B.zeroExit_lt h⟩).val else 0) = _
    simp [hm]
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (f ⟨B.zeroExit, B.zeroExit_lt hm⟩).isLt
  unfold cellEntry
  change (if B.len = 0 then
      (if hk : 0 < k then exits ⟨(B.retarget f).zeroExit, (B.retarget f).zeroExit_lt hk⟩ else base)
    else base) =
    if B.len = 0 then (if h : 0 < m then exits (f ⟨B.zeroExit, B.zeroExit_lt h⟩) else base) else base
  by_cases hb : B.len = 0
  · simp only [hb, ↓reduceIte, hkpos, ↓reduceDIte, hm]
    congr 1; exact Fin.ext hzero
  · simp only [hb, ↓reduceIte]

private theorem cellEntry_seq {k : Nat} (B₁ : CellBlock 1) (B₂ : CellBlock k)
    (base : Nat) (exits : Fin k → Nat) :
    cellEntry (B₁.seq B₂) base exits =
      cellEntry B₁ base (fun _ => cellEntry B₂ (base + B₁.len) exits) := by
  unfold cellEntry
  change (if B₁.len + B₂.len = 0 then (if hk : 0 < k then exits ⟨B₂.zeroExit, B₂.zeroExit_lt hk⟩ else base) else base) =
    if B₁.len = 0 then
      (if B₂.len = 0 then (if hk : 0 < k then exits ⟨B₂.zeroExit, B₂.zeroExit_lt hk⟩ else base + B₁.len)
       else base + B₁.len)
    else base
  by_cases h1 : B₁.len = 0
  · simp [h1]
  · have hadd : B₁.len + B₂.len ≠ 0 := by omega
    simp only [h1, hadd, ↓reduceIte]

private theorem cellBlkInst_seq_left {k : Nat} {B₁ : CellBlock 1} {B₂ : CellBlock k}
    {rows : List CellRow} {base : Nat} {exits : Fin k → Nat}
    (h : CellBlkInst (B₁.seq B₂) rows base exits) (hpos : 0 < B₂.len ∨ 0 < k) :
    CellBlkInst B₁ rows base (fun _ => cellEntry B₂ (base + B₁.len) exits) := by
  have h1 : cellEntry B₂ (base + B₁.len) exits < rows.length := by
    unfold cellEntry
    split_ifs with hlen hk
    · exact h.1 ⟨B₂.zeroExit, B₂.zeroExit_lt hk⟩
    · rcases hpos with hp | hk <;> omega
    · have := h.2.1; change base + (B₁.len + B₂.len) ≤ rows.length at this; omega
  refine ⟨fun _ => h1, ?_, ?_⟩
  · have := h.2.1; change base + (B₁.len + B₂.len) ≤ rows.length at this; omega
  · intro j hj
    have hrow := h.2.2 j (by change j < B₁.len + B₂.len; omega)
    dsimp only [CellBlock.seq] at hrow
    rw [List.getElem?_append_left (by rw [B₁.rows_len]; exact hj)] at hrow
    exact hrow

private theorem cellBlkInst_seq_right {k : Nat} {B₁ : CellBlock 1} {B₂ : CellBlock k}
    {rows : List CellRow} {base : Nat} {exits : Fin k → Nat}
    (h : CellBlkInst (B₁.seq B₂) rows base exits) :
    CellBlkInst B₂ rows (base + B₁.len) exits := by
  refine ⟨h.1, ?_, ?_⟩
  · have := h.2.1; change base + (B₁.len + B₂.len) ≤ rows.length at this; omega
  · intro j hj
    have hrow := h.2.2 (B₁.len + j) (by change B₁.len + j < B₁.len + B₂.len; omega)
    dsimp only [CellBlock.seq] at hrow
    rw [← Nat.add_assoc] at hrow
    rw [List.getElem?_append_right (by rw [B₁.rows_len]; omega), B₁.rows_len,
      Nat.add_sub_cancel_left] at hrow
    exact hrow

private theorem cellBlkInst_seq2_head {k : Nat} {B : CellBlock 2} {C₀ C₁ : CellBlock k}
    {rows : List CellRow} {base : Nat} {exits : Fin k → Nat}
    (h : CellBlkInst (B.seq2 C₀ C₁) rows base exits) (h0 : 0 < C₀.len ∨ 0 < k)
    (h1 : 0 < C₁.len ∨ 0 < k) :
    CellBlkInst B rows base
      (exits2 (cellEntry C₀ (base + B.len) exits) (cellEntry C₁ (base + B.len + C₀.len) exits)) := by
  have he0 : cellEntry C₀ (base + B.len) exits < rows.length := by
    unfold cellEntry; split_ifs with hl hk
    · exact h.1 ⟨C₀.zeroExit, C₀.zeroExit_lt hk⟩
    · rcases h0 with _ | _ <;> omega
    · have := h.2.1; change base + (B.len + C₀.len + C₁.len) ≤ rows.length at this; omega
  have he1 : cellEntry C₁ (base + B.len + C₀.len) exits < rows.length := by
    unfold cellEntry; split_ifs with hl hk
    · exact h.1 ⟨C₁.zeroExit, C₁.zeroExit_lt hk⟩
    · rcases h1 with _ | _ <;> omega
    · have := h.2.1; change base + (B.len + C₀.len + C₁.len) ≤ rows.length at this; omega
  refine ⟨fun i => by fin_cases i <;> assumption, ?_, ?_⟩
  · have := h.2.1; change base + (B.len + C₀.len + C₁.len) ≤ rows.length at this; omega
  · intro j hj
    have hrow := h.2.2 j (by change j < B.len + C₀.len + C₁.len; omega)
    dsimp only [CellBlock.seq2] at hrow
    rw [List.append_assoc, List.getElem?_append_left (by rw [B.rows_len]; exact hj)] at hrow
    exact hrow

private theorem cellBlkInst_seq3_head {k : Nat} {B : CellBlock 3} {C₀ C₁ C₂ : CellBlock k}
    {rows : List CellRow} {base : Nat} {exits : Fin k → Nat}
    (h : CellBlkInst (B.seq3 C₀ C₁ C₂) rows base exits)
    (h0 : 0 < C₀.len ∨ 0 < k) (h1 : 0 < C₁.len ∨ 0 < k) (h2 : 0 < C₂.len ∨ 0 < k) :
    CellBlkInst B rows base (fun i => match i with
      | ⟨0, _⟩ => cellEntry C₀ (base + B.len) exits
      | ⟨1, _⟩ => cellEntry C₁ (base + B.len + C₀.len) exits
      | ⟨2, _⟩ => cellEntry C₂ (base + B.len + C₀.len + C₁.len) exits) := by
  have hc0 : cellEntry C₀ (base + B.len) exits < rows.length := by
    unfold cellEntry; split_ifs with hl hk
    · exact h.1 ⟨C₀.zeroExit, C₀.zeroExit_lt hk⟩
    · rcases h0 with _ | _ <;> omega
    · have := h.2.1; change base + (B.len + C₀.len + C₁.len + C₂.len) ≤ rows.length at this; omega
  have hc1 : cellEntry C₁ (base + B.len + C₀.len) exits < rows.length := by
    unfold cellEntry; split_ifs with hl hk
    · exact h.1 ⟨C₁.zeroExit, C₁.zeroExit_lt hk⟩
    · rcases h1 with _ | _ <;> omega
    · have := h.2.1; change base + (B.len + C₀.len + C₁.len + C₂.len) ≤ rows.length at this; omega
  have hc2 : cellEntry C₂ (base + B.len + C₀.len + C₁.len) exits < rows.length := by
    unfold cellEntry; split_ifs with hl hk
    · exact h.1 ⟨C₂.zeroExit, C₂.zeroExit_lt hk⟩
    · rcases h2 with _ | _ <;> omega
    · have := h.2.1; change base + (B.len + C₀.len + C₁.len + C₂.len) ≤ rows.length at this; omega
  refine ⟨fun i => by fin_cases i <;> assumption, ?_, ?_⟩
  · have := h.2.1; change base + (B.len + C₀.len + C₁.len + C₂.len) ≤ rows.length at this; omega
  · intro j hj
    have hrow := h.2.2 j (by change j < B.len + C₀.len + C₁.len + C₂.len; omega)
    dsimp only [CellBlock.seq3] at hrow
    rw [List.append_assoc, List.append_assoc,
      List.getElem?_append_left (by rw [B.rows_len]; exact hj)] at hrow
    exact hrow

private theorem cellBlkInst_seq3_c0 {k : Nat} {B : CellBlock 3} {C₀ C₁ C₂ : CellBlock k}
    {rows : List CellRow} {base : Nat} {exits : Fin k → Nat}
    (h : CellBlkInst (B.seq3 C₀ C₁ C₂) rows base exits) :
    CellBlkInst C₀ rows (base + B.len) exits := by
  refine ⟨h.1, ?_, ?_⟩
  · have := h.2.1; change base + (B.len + C₀.len + C₁.len + C₂.len) ≤ rows.length at this; omega
  · intro j hj
    have hrow := h.2.2 (B.len + j) (by change B.len + j < B.len + C₀.len + C₁.len + C₂.len; omega)
    dsimp only [CellBlock.seq3] at hrow
    rw [← Nat.add_assoc] at hrow
    simp only [List.append_assoc] at hrow
    rw [List.getElem?_append_right (by rw [B.rows_len]; omega),
      B.rows_len, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [C₀.rows_len]; exact hj)] at hrow
    exact hrow

private theorem cellBlkInst_seq3_c1 {k : Nat} {B : CellBlock 3} {C₀ C₁ C₂ : CellBlock k}
    {rows : List CellRow} {base : Nat} {exits : Fin k → Nat}
    (h : CellBlkInst (B.seq3 C₀ C₁ C₂) rows base exits) :
    CellBlkInst C₁ rows (base + B.len + C₀.len) exits := by
  refine ⟨h.1, ?_, ?_⟩
  · have := h.2.1; change base + (B.len + C₀.len + C₁.len + C₂.len) ≤ rows.length at this; omega
  · intro j hj
    have hrow := h.2.2 (B.len + C₀.len + j)
      (by change B.len + C₀.len + j < B.len + C₀.len + C₁.len + C₂.len; omega)
    dsimp only [CellBlock.seq3] at hrow
    rw [← Nat.add_assoc, ← Nat.add_assoc] at hrow
    simp only [List.append_assoc] at hrow
    have hsub1 : B.len + C₀.len + j - (B.rows base (fun i => match i with
      | ⟨0, _⟩ => cellEntry C₀ (base + B.len) exits
      | ⟨1, _⟩ => cellEntry C₁ (base + B.len + C₀.len) exits
      | ⟨2, _⟩ => cellEntry C₂ (base + B.len + C₀.len + C₁.len) exits)).length = C₀.len + j := by
      rw [B.rows_len]; omega
    have hsub2 : C₀.len + j - (C₀.rows (base + B.len) exits).length = j := by
      rw [C₀.rows_len]; omega
    rw [List.getElem?_append_right (by rw [B.rows_len]; omega), hsub1,
      List.getElem?_append_right (by rw [C₀.rows_len]; omega), hsub2,
      List.getElem?_append_left (by rw [C₁.rows_len]; exact hj)] at hrow
    exact hrow

private theorem cellBlkInst_seq3_c2 {k : Nat} {B : CellBlock 3} {C₀ C₁ C₂ : CellBlock k}
    {rows : List CellRow} {base : Nat} {exits : Fin k → Nat}
    (h : CellBlkInst (B.seq3 C₀ C₁ C₂) rows base exits) :
    CellBlkInst C₂ rows (base + B.len + C₀.len + C₁.len) exits := by
  refine ⟨h.1, ?_, ?_⟩
  · have := h.2.1; change base + (B.len + C₀.len + C₁.len + C₂.len) ≤ rows.length at this; omega
  · intro j hj
    have hrow := h.2.2 (B.len + C₀.len + C₁.len + j)
      (by change B.len + C₀.len + C₁.len + j < B.len + C₀.len + C₁.len + C₂.len; omega)
    dsimp only [CellBlock.seq3] at hrow
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at hrow
    have hle : ((B.rows base (fun i => match i with
        | ⟨0, _⟩ => cellEntry C₀ (base + B.len) exits
        | ⟨1, _⟩ => cellEntry C₁ (base + B.len + C₀.len) exits
        | ⟨2, _⟩ => cellEntry C₂ (base + B.len + C₀.len + C₁.len) exits) ++
        C₀.rows (base + B.len) exits) ++ C₁.rows (base + B.len + C₀.len) exits).length ≤
        B.len + C₀.len + C₁.len + j := by
      simp only [List.length_append, B.rows_len, C₀.rows_len, C₁.rows_len]; omega
    have hsub : B.len + C₀.len + C₁.len + j - ((B.rows base (fun i => match i with
        | ⟨0, _⟩ => cellEntry C₀ (base + B.len) exits
        | ⟨1, _⟩ => cellEntry C₁ (base + B.len + C₀.len) exits
        | ⟨2, _⟩ => cellEntry C₂ (base + B.len + C₀.len + C₁.len) exits) ++
        C₀.rows (base + B.len) exits) ++ C₁.rows (base + B.len + C₀.len) exits).length = j := by
      simp only [List.length_append, B.rows_len, C₀.rows_len, C₁.rows_len]; omega
    rw [List.getElem?_append_right hle, hsub] at hrow
    exact hrow

private theorem cellBlkInst_loop {B : CellBlock 2} {rows : List CellRow}
    {base : Nat} {exits : Fin 1 → Nat}
    (h : CellBlkInst (CellBlock.loop B) rows base exits) (hpos : 0 < B.len) :
    CellBlkInst B rows base (exits2 (exits 0) base) :=
  ⟨fun i => by
     fin_cases i
     · simpa [exits2] using h.1 0
     · have := h.2.1; change base + B.len ≤ rows.length at this; simp [exits2]; omega,
   h.2.1, h.2.2⟩

private def cellMoveTape (t : CellTape) (w : Sym4) : CellDir → Option CellTape
  | .stay => some ⟨t.leftRev, w, t.right⟩
  | .left => match t.leftRev with | [] => none | a :: ls => some ⟨ls, a, w :: t.right⟩
  | .right => match t.right with | [] => none | c :: rs => some ⟨w :: t.leftRev, c, rs⟩

private theorem cellStep_of_row? {rows : List CellRow} {hne : 0 < rows.length}
    {q : Fin rows.length} (t : CellTape) {row : CellRow}
    (hrow : rows[q.val]? = some row)
    {nxt : Nat} {w : Sym4} {d : CellDir}
    (hact : row t.head = .step nxt w d) (hn : nxt < rows.length)
    {t' : CellTape} (ht' : cellMoveTape t w d = some t') :
    CellExec (cellTMOfRows rows hne) 1 q t ⟨nxt, hn⟩ t' := by
  have hq : rows[q.val] = row :=
    Option.some.inj ((List.getElem?_eq_getElem q.isLt).symm.trans hrow)
  refine .step ?_ (.refl _ _)
  dsimp only [cellTapeStep, cellTMOfRows]
  rw [hq, hact]
  simp only [hn, ↓reduceDIte]
  cases d with
  | stay => simp only [cellMoveTape, Option.some.injEq] at ht'; subst ht'; rfl
  | left =>
      cases htl : t.leftRev with
      | nil => simp [cellMoveTape, htl] at ht'
      | cons a ls => simp [cellMoveTape, htl] at ht'; subst ht'; rfl
  | right =>
      cases htr : t.right with
      | nil => simp [cellMoveTape, htr] at ht'
      | cons c rs => simp [cellMoveTape, htr] at ht'; subst ht'; rfl

private theorem cellBlkInst_branch4_row {k : Nat} {f : Sym4 → Fin k × Sym4 × CellDir}
    {rows : List CellRow} {base : Nat} {exits : Fin k → Nat}
    (h : CellBlkInst (CellBlock.branch4 f) rows base exits) :
    base < rows.length ∧
      rows[base]? = some (fun s => let p := f s; CellRawAct.step (exits p.1) p.2.1 p.2.2) := by
  refine ⟨by have := h.2.1; change base + 1 ≤ rows.length at this; omega, ?_⟩
  have h0 := h.2.2 0 Nat.zero_lt_one
  rw [Nat.add_zero] at h0
  exact h0

private theorem branch4_exec {k : Nat} {rows : List CellRow} {hne : 0 < rows.length}
    {base : Nat} {exits : Fin k → Nat} {f : Sym4 → Fin k × Sym4 × CellDir}
    (hi : CellBlkInst (CellBlock.branch4 f) rows base exits) (t : CellTape)
    {t' : CellTape}
    (ht' : let p := f t.head; cellMoveTape t p.2.1 p.2.2 = some t') :
    ∃ q₀ : Fin rows.length, ∃ q₁ : Fin rows.length,
      q₀.val = base ∧ q₁.val = exits (f t.head).1 ∧
      CellExec (cellTMOfRows rows hne) 1 q₀ t q₁ t' := by
  obtain ⟨hltb, hrow⟩ := cellBlkInst_branch4_row hi
  have he := hi.1 (f t.head).1
  exact ⟨⟨base, hltb⟩, ⟨exits (f t.head).1, he⟩, rfl, rfl,
    cellStep_of_row? t hrow rfl he ht'⟩

private theorem skipSepCell_exec {rows : List CellRow} {hne : 0 < rows.length}
    {base : Nat} {exits : Fin 1 → Nat}
    (hi : CellBlkInst skipSepCell rows base exits) :
    ∀ (w : Word) (ls : List Sym4) (s : Sym4) (suf : List Sym4),
      ∃ q₀ q₁ : Fin rows.length, q₀.val = base ∧ q₁.val = exits 0 ∧
        CellExec (cellTMOfRows rows hne) (w.length + 1) q₀
          ⟨ls, (w.map symOfBit ++ symSep :: s :: suf).head (by cases w <;> simp),
            (w.map symOfBit ++ symSep :: s :: suf).tail⟩
          q₁
          ⟨symSep :: (w.map symOfBit).reverse ++ ls, s, suf⟩ := by
  intro w
  unfold skipSepCell at hi
  have hb := cellBlkInst_loop hi Nat.zero_lt_one
  obtain ⟨hltb, hrow⟩ := cellBlkInst_branch4_row hb
  have he0 : exits2 (exits 0) base 0 = exits 0 := by simp [exits2]
  have he1 : exits2 (exits 0) base 1 = base := by simp [exits2]
  induction w with
  | nil =>
      intro ls s suf
      have h1 := cellStep_of_row? (hne := hne) ⟨ls, symSep, s :: suf⟩ (q := ⟨base, hltb⟩)
        hrow (nxt := exits 0) (w := symSep) (d := .right)
        (by dsimp only; simp only [↓reduceIte]; exact congrArg (fun x => CellRawAct.step x _ _) he0)
        (hi.1 0) (t' := ⟨symSep :: ls, s, suf⟩) rfl
      exact ⟨⟨base, hltb⟩, ⟨exits 0, hi.1 0⟩, rfl, rfl, h1⟩
  | cons b bs ih =>
      intro ls s suf
      have hne_sep : symOfBit b ≠ symSep := by cases b <;> decide
      have h1 := cellStep_of_row? (hne := hne)
        ⟨ls, symOfBit b, bs.map symOfBit ++ symSep :: s :: suf⟩ (q := ⟨base, hltb⟩)
        hrow (nxt := base) (w := symOfBit b) (d := .right)
        (by dsimp only; simp only [hne_sep, ↓reduceIte]; exact congrArg (fun x => CellRawAct.step x _ _) he1)
        hltb
        (t' := ⟨symOfBit b :: ls, (bs.map symOfBit ++ symSep :: s :: suf).head (by cases bs <;> simp),
          (bs.map symOfBit ++ symSep :: s :: suf).tail⟩) (by cases bs <;> rfl)
      obtain ⟨_, q₁, hq0, hq1, hrest⟩ := ih (symOfBit b :: ls) s suf
      have hqeq : (⟨base, hltb⟩ : Fin rows.length) = _ := Fin.ext hq0.symm
      rw [← hqeq] at hrest
      refine ⟨⟨base, hltb⟩, q₁, rfl, hq1, ?_⟩
      have hlen : (b :: bs).length + 1 = 1 + (bs.length + 1) := by
        simp only [List.length_cons]; omega
      have hlrev : symSep :: ((b :: bs).map symOfBit).reverse ++ ls =
          symSep :: ((bs.map symOfBit).reverse ++ (symOfBit b :: ls)) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hlen, hlrev]
      exact h1.trans hrest

private theorem list_snoc_head_nonempty {α : Type} :
    ∀ (xs : List α) (h : xs ≠ []) (y : α), (xs ++ [y]).head (by simp) = xs.head h
  | [], h, _ => absurd rfl h
  | _ :: _, _, _ => rfl

private theorem list_snoc_tail_nonempty {α : Type} :
    ∀ (xs : List α) (_h : xs ≠ []) (y : α), (xs ++ [y]).tail = xs.tail ++ [y]
  | [], h, _ => absurd rfl h
  | _ :: _, _, _ => rfl

private theorem walkHomeCell_gen {rows : List CellRow} {hne : 0 < rows.length}
    {base : Nat} {exits : Fin 1 → Nat}
    (hi : CellBlkInst walkHomeCell rows base exits) :
    ∀ (lrev : List Sym4) (hd : Sym4) (rs : List Sym4),
      (∀ x ∈ lrev, x ≠ symBlank) → hd ≠ symBlank →
      ∃ q₀ q₁ : Fin rows.length, q₀.val = base ∧ q₁.val = exits 0 ∧
        CellExec (cellTMOfRows rows hne) (lrev.length + 2) q₀
          ⟨lrev ++ [symBlank], hd, rs⟩ q₁
          ⟨[symBlank], (lrev.reverse ++ [hd]).head (by simp),
            (lrev.reverse ++ [hd]).tail ++ rs⟩ := by
  intro lrev
  unfold walkHomeCell at hi
  have hb := cellBlkInst_loop hi Nat.zero_lt_one
  obtain ⟨hltb, hrow⟩ := cellBlkInst_branch4_row hb
  have he0 : exits2 (exits 0) base 0 = exits 0 := by simp [exits2]
  have he1 : exits2 (exits 0) base 1 = base := by simp [exits2]
  induction lrev with
  | nil =>
      intro hd rs _ hhd
      have s1 := cellStep_of_row? (hne := hne) ⟨[symBlank], hd, rs⟩ (q := ⟨base, hltb⟩)
        hrow (nxt := base) (w := hd) (d := .left)
        (by dsimp only; simp only [hhd, ↓reduceIte]; exact congrArg (fun x => CellRawAct.step x _ _) he1)
        hltb (t' := ⟨[], symBlank, hd :: rs⟩) rfl
      have s2 := cellStep_of_row? (hne := hne) ⟨[], symBlank, hd :: rs⟩ (q := ⟨base, hltb⟩)
        hrow (nxt := exits 0) (w := symBlank) (d := .right)
        (by dsimp only; simp only [↓reduceIte]; exact congrArg (fun x => CellRawAct.step x _ _) he0)
        (hi.1 0) (t' := ⟨[symBlank], hd, rs⟩) rfl
      exact ⟨⟨base, hltb⟩, ⟨exits 0, hi.1 0⟩, rfl, rfl, by simpa using s1.trans s2⟩
  | cons a ls ih =>
      intro hd rs hlrev hhd
      have ha : a ≠ symBlank := hlrev a (List.mem_cons_self ..)
      have hls : ∀ x ∈ ls, x ≠ symBlank := fun x hx => hlrev x (List.mem_cons_of_mem _ hx)
      have s1 := cellStep_of_row? (hne := hne) ⟨a :: ls ++ [symBlank], hd, rs⟩ (q := ⟨base, hltb⟩)
        hrow (nxt := base) (w := hd) (d := .left)
        (by dsimp only; simp only [hhd, ↓reduceIte]; exact congrArg (fun x => CellRawAct.step x _ _) he1)
        hltb (t' := ⟨ls ++ [symBlank], a, hd :: rs⟩) rfl
      obtain ⟨_, q₁, hq0, hq1, hrest⟩ := ih a (hd :: rs) hls ha
      have hqeq : (⟨base, hltb⟩ : Fin rows.length) = _ := Fin.ext hq0.symm
      rw [← hqeq] at hrest
      have hhd_eq : ((a :: ls).reverse ++ [hd]).head (by simp) = (ls.reverse ++ [a]).head (by simp) := by
        simp only [List.reverse_cons]
        exact list_snoc_head_nonempty (ls.reverse ++ [a]) (by simp) hd
      have htl_eq : ((a :: ls).reverse ++ [hd]).tail ++ rs =
          (ls.reverse ++ [a]).tail ++ hd :: rs := by
        simp only [List.reverse_cons]
        rw [list_snoc_tail_nonempty (ls.reverse ++ [a]) (by simp) hd, List.append_assoc]
        rfl
      refine ⟨⟨base, hltb⟩, q₁, rfl, hq1, ?_⟩
      rw [hhd_eq, htl_eq, show (a :: ls).length + 2 = 1 + (ls.length + 2) by simp [List.length_cons]; omega]
      exact s1.trans hrest

private theorem walkHomeCell_exec {rows : List CellRow} {hne : 0 < rows.length}
    {base : Nat} {exits : Fin 1 → Nat}
    (hi : CellBlkInst walkHomeCell rows base exits) :
    ∀ (mid : List Sym4) (hd : Sym4) (rs : List Sym4),
      (∀ x ∈ mid, x ≠ symBlank) → hd ≠ symBlank →
      ∃ q₀ q₁ : Fin rows.length, q₀.val = base ∧ q₁.val = exits 0 ∧
        CellExec (cellTMOfRows rows hne) (mid.length + 3) q₀
          ⟨mid.reverse ++ [symSep, symBlank], hd, rs⟩ q₁
          ⟨[symBlank], symSep, mid ++ hd :: rs⟩ := by
  intro mid hd rs hmid hhd
  have hlrev : ∀ x ∈ mid.reverse ++ [symSep], x ≠ symBlank := by
    intro x hx
    rcases List.mem_append.mp hx with hm | hsep
    · exact hmid x (List.mem_reverse.mp hm)
    · simp only [List.mem_singleton] at hsep; subst hsep; decide
  obtain ⟨q₀, q₁, hq0, hq1, hex⟩ := walkHomeCell_gen hi (mid.reverse ++ [symSep]) hd rs hlrev hhd
  have hex' : CellExec (cellTMOfRows rows hne) (mid.length + 3) q₀
      ⟨mid.reverse ++ [symSep, symBlank], hd, rs⟩ q₁
      ⟨[symBlank], symSep, mid ++ hd :: rs⟩ := by
    simpa [List.length_append, List.reverse_append, List.reverse_reverse, List.append_assoc] using hex
  exact ⟨q₀, q₁, hq0, hq1, hex'⟩

private def shiftCarrySym (b : Bool) : Fin 4 → Sym4
  | ⟨0, _⟩ => symOfBit b
  | ⟨1, _⟩ => symZero
  | ⟨2, _⟩ => symOne
  | ⟨3, _⟩ => symSep

private def symCarryIdx (s : Sym4) : Nat :=
  if s = symZero then 1 else if s = symOne then 2 else 3

private theorem shiftCarrySym_symCarryIdx (b : Bool) {s : Sym4} (hs : s ≠ symBlank) :
    shiftCarrySym b ⟨symCarryIdx s, by unfold symCarryIdx; split_ifs <;> omega⟩ = s := by
  rcases s with ⟨_ | _ | _ | _ | _, hlt⟩
  · exact absurd rfl hs
  · rfl
  · rfl
  · rfl
  · omega

private theorem shiftInsertBody_row? {b : Bool} (i : Fin 4) (base : Nat) (exits : Fin 1 → Nat) :
    let rs := (shiftInsertBody b).rows base exits
    rs[i.val]? = some (fun s =>
      if s = symBlank then .step (exits 0) (shiftCarrySym b i) .stay
      else .step (base + symCarryIdx s) (shiftCarrySym b i) .right) := by
  fin_cases i <;> simp [shiftInsertBody] <;> funext s <;> fin_cases s <;> rfl

private theorem shiftInsert_loop_exec {rows : List CellRow} {hne : 0 < rows.length}
    {base : Nat} {exits : Fin 1 → Nat} {b : Bool}
    (hb : CellBlkInst (shiftInsertBody b) rows base exits) :
    ∀ (xs : List Sym4) (i : Fin 4) (ls R : List Sym4),
      (∀ x ∈ xs, x ≠ symBlank) →
      ∃ q₀ q₁ : Fin rows.length, q₀.val = base + i.val ∧ q₁.val = exits 0 ∧
        CellExec (cellTMOfRows rows hne) (xs.length + 1) q₀
          ⟨ls, (xs ++ symBlank :: R).head (by cases xs <;> simp),
            (xs ++ symBlank :: R).tail⟩
          q₁
          ⟨((shiftCarrySym b i) :: xs).reverse.tail ++ ls,
            ((shiftCarrySym b i) :: xs).reverse.head (by simp), R⟩ := by
  intro xs
  have hblen : (shiftInsertBody b).len = 4 := rfl
  induction xs with
  | nil =>
      intro i ls R _
      have hlti : base + i.val < rows.length := by
        have := hb.2.1; rw [hblen] at this; exact Nat.lt_of_lt_of_le (by omega) this
      have hrow := (hb.2.2 i.val i.isLt).trans (shiftInsertBody_row? i base exits)
      have h1 := cellStep_of_row? (hne := hne) ⟨ls, symBlank, R⟩ (q := ⟨base + i.val, hlti⟩)
        hrow (nxt := exits 0) (w := shiftCarrySym b i) (d := .stay) rfl (hb.1 0)
        (t' := ⟨ls, shiftCarrySym b i, R⟩) rfl
      exact ⟨⟨base + i.val, hlti⟩, ⟨exits 0, hb.1 0⟩, rfl, rfl, by simpa using h1⟩
  | cons x xs' ih =>
      intro i ls R hxs
      have hx : x ≠ symBlank := hxs x (List.mem_cons_self ..)
      have hxs' : ∀ u ∈ xs', u ≠ symBlank := fun u hu => hxs u (List.mem_cons_of_mem _ hu)
      let j : Fin 4 := ⟨symCarryIdx x, by unfold symCarryIdx; split_ifs <;> omega⟩
      have hlti : base + i.val < rows.length := by
        have := hb.2.1; rw [hblen] at this; exact Nat.lt_of_lt_of_le (by omega) this
      have hltj : base + j.val < rows.length := by
        have := hb.2.1; rw [hblen] at this; exact Nat.lt_of_lt_of_le (by omega) this
      have hrow := (hb.2.2 i.val i.isLt).trans (shiftInsertBody_row? i base exits)
      have h1 := cellStep_of_row? (hne := hne)
        ⟨ls, x, xs' ++ symBlank :: R⟩ (q := ⟨base + i.val, hlti⟩)
        hrow (nxt := base + j.val) (w := shiftCarrySym b i) (d := .right)
        (by dsimp only; simp only [hx, ↓reduceIte]; rfl) hltj
        (t' := ⟨shiftCarrySym b i :: ls,
          (xs' ++ symBlank :: R).head (by cases xs' <;> simp),
          (xs' ++ symBlank :: R).tail⟩) (by cases xs' <;> rfl)
      obtain ⟨_, q₁, hq0, hq1, hrest⟩ := ih j (shiftCarrySym b i :: ls) R hxs'
      have hqeq : (⟨base + j.val, hltj⟩ : Fin rows.length) = _ := Fin.ext hq0.symm
      rw [← hqeq] at hrest
      have hcj : shiftCarrySym b j = x := shiftCarrySym_symCarryIdx b hx
      rw [hcj] at hrest
      have hhd : ((shiftCarrySym b i :: x :: xs').reverse).head (by simp) =
          (x :: xs').reverse.head (by simp) := by
        simp only [List.reverse_cons]
        exact list_snoc_head_nonempty (xs'.reverse ++ [x]) (by simp) (shiftCarrySym b i)
      have htl : ((shiftCarrySym b i :: x :: xs').reverse).tail ++ ls =
          (x :: xs').reverse.tail ++ (shiftCarrySym b i :: ls) := by
        simp only [List.reverse_cons]
        rw [list_snoc_tail_nonempty (xs'.reverse ++ [x]) (by simp) (shiftCarrySym b i),
          List.append_assoc]
        rfl
      refine ⟨⟨base + i.val, hlti⟩, q₁, rfl, hq1, ?_⟩
      rw [hhd, htl, show (x :: xs').length + 1 = 1 + (xs'.length + 1) by
        simp only [List.length_cons]; omega]
      exact h1.trans hrest

private theorem list_tail_rev_snoc {α : Type} :
    ∀ (xs : List α) (h : xs ≠ []), xs.tail.reverse ++ [xs.head h] = xs.reverse
  | [], h => absurd rfl h
  | _ :: _, _ => by simp [List.reverse_cons]

private theorem shiftInsertCell_exec {rows : List CellRow} {hne : 0 < rows.length}
    {base : Nat} {exits : Fin 1 → Nat} {b : Bool}
    (hi : CellBlkInst (shiftInsertCell b) rows base exits) :
    ∀ (pre xs R : List Sym4),
      (∀ u ∈ pre, u ≠ symBlank) → (∀ u ∈ xs, u ≠ symBlank) →
      ∃ q₀ q₁ : Fin rows.length, q₀.val = base ∧ q₁.val = exits 0 ∧
        CellExec (cellTMOfRows rows hne) (xs.length + pre.length + xs.length + 4) q₀
          ⟨pre.reverse ++ [symSep, symBlank],
            (xs ++ symBlank :: R).head (by cases xs <;> simp),
            (xs ++ symBlank :: R).tail⟩
          q₁
          ⟨[symBlank], symSep, pre ++ (symOfBit b :: xs) ++ R⟩ := by
  intro pre xs R hpre hxs
  unfold shiftInsertCell at hi
  have h1i := cellBlkInst_seq_left hi (Or.inl (by decide))
  have h2i := cellBlkInst_seq_right hi
  have hblen : (shiftInsertBody b).len = 4 := rfl
  have hent2 : cellEntry walkHomeCell (base + 4) exits = base + 4 := cellEntry_pos (by decide) _ _
  rw [hblen, hent2] at h1i
  rw [hblen] at h2i
  obtain ⟨q₀, qm, hq0, hqm, hex1⟩ := shiftInsert_loop_exec h1i xs ⟨0, by decide⟩
    (pre.reverse ++ [symSep, symBlank]) R hxs
  have hnew_nb : ∀ u ∈ (symOfBit b :: xs), u ≠ symBlank := by
    intro u hu; rcases List.mem_cons.mp hu with rfl | hx
    · cases b <;> decide
    · exact hxs u hx
  let mid' := pre ++ (symOfBit b :: xs).reverse.tail.reverse
  have heq_rev : ((symOfBit b :: xs).reverse.tail ++ (pre.reverse ++ [symSep, symBlank])) =
      ((pre ++ ((symOfBit b :: xs).reverse.tail.reverse)).reverse ++ [symSep, symBlank]) := by
    simp [List.reverse_append, List.append_assoc]
  have hmid'_nb : ∀ u ∈ mid', u ≠ symBlank := by
    intro u hu; rcases List.mem_append.mp hu with hp | hs
    · exact hpre u hp
    · exact hnew_nb u (List.mem_reverse.mp (List.mem_of_mem_tail (List.mem_reverse.mp hs)))
  have hhd'_nb : (symOfBit b :: xs).reverse.head (by simp) ≠ symBlank :=
    hnew_nb _ (List.mem_reverse.mp (List.head_mem (by simp : (symOfBit b :: xs).reverse ≠ [])))
  obtain ⟨qw, q₁, hqw, hq1, hex2⟩ := walkHomeCell_exec h2i mid'
    ((symOfBit b :: xs).reverse.head (by simp)) R hmid'_nb hhd'_nb
  have hqeq : qm = qw := Fin.ext (hqm.trans hqw.symm)
  have htmid : mid' ++ ((symOfBit b :: xs).reverse.head (by simp) :: R) =
      pre ++ (symOfBit b :: xs) ++ R := by
    have hrw : (symOfBit b :: xs).reverse.tail.reverse ++ [(symOfBit b :: xs).reverse.head (by simp)] =
        symOfBit b :: xs := by
      have hne_r : (symOfBit b :: xs).reverse ≠ [] := by simp
      calc (symOfBit b :: xs).reverse.tail.reverse ++ [(symOfBit b :: xs).reverse.head hne_r]
          = ((symOfBit b :: xs).reverse).reverse := list_tail_rev_snoc _ hne_r
        _ = symOfBit b :: xs := List.reverse_reverse _
    calc mid' ++ ((symOfBit b :: xs).reverse.head (by simp) :: R)
        = pre ++ ((symOfBit b :: xs).reverse.tail.reverse ++
            [(symOfBit b :: xs).reverse.head (by simp)]) ++ R := by
            dsimp only [mid']; simp [List.append_assoc]
      _ = pre ++ (symOfBit b :: xs) ++ R := by rw [hrw]
  have hlen_mid : mid'.length = pre.length + xs.length := by
    dsimp only [mid']; simp only [List.length_append, List.length_reverse, List.length_tail,
      List.length_cons]
    omega
  rw [hqeq] at hex1
  rw [← heq_rev] at hex2
  rw [htmid] at hex2
  refine ⟨q₀, q₁, hq0, hq1, ?_⟩
  have hexc := hex1.trans hex2
  have hst_eq : (xs.length + 1) + (mid'.length + 3) = xs.length + pre.length + xs.length + 4 := by
    rw [hlen_mid]; omega
  rw [hst_eq] at hexc
  exact hexc

private theorem findBlankCell_exec {rows : List CellRow} {hne : 0 < rows.length}
    {base : Nat} {exits : Fin 1 → Nat}
    (hi : CellBlkInst findBlankCell rows base exits) :
    ∀ (lrev : List Sym4) (hd : Sym4) (suf R : List Sym4),
      hd ≠ symBlank → (∀ u ∈ suf, u ≠ symBlank) →
      ∃ q₀ q₁ : Fin rows.length, q₀.val = base ∧ q₁.val = exits 0 ∧
        CellExec (cellTMOfRows rows hne) (suf.length + 2) q₀
          ⟨lrev, hd, suf ++ symBlank :: R⟩ q₁
          ⟨(hd :: suf).reverse.tail ++ lrev, (hd :: suf).reverse.head (by simp), symBlank :: R⟩ := by
  intro lrev hd suf R hhd hsuf
  unfold findBlankCell at hi
  have hb := cellBlkInst_loop hi Nat.zero_lt_one
  obtain ⟨hltb, hrow⟩ := cellBlkInst_branch4_row hb
  have he0 : exits2 (exits 0) base 0 = exits 0 := by simp [exits2]
  have he1 : exits2 (exits 0) base 1 = base := by simp [exits2]
  have hgen : ∀ (xs : List Sym4) (lr : List Sym4) (c : Sym4),
      c ≠ symBlank → (∀ u ∈ xs, u ≠ symBlank) →
      ∃ q₀ q₁ : Fin rows.length, q₀.val = base ∧ q₁.val = exits 0 ∧
        CellExec (cellTMOfRows rows hne) (xs.length + 2) q₀
          ⟨lr, c, xs ++ symBlank :: R⟩ q₁
          ⟨(c :: xs).reverse.tail ++ lr, (c :: xs).reverse.head (by simp), symBlank :: R⟩ := by
    intro xs
    induction xs with
    | nil =>
        intro lr c hc _
        have s1 := cellStep_of_row? (hne := hne) ⟨lr, c, symBlank :: R⟩ (q := ⟨base, hltb⟩)
          hrow (nxt := base) (w := c) (d := .right)
          (by dsimp only; simp only [hc, ↓reduceIte]; exact congrArg (fun x => CellRawAct.step x _ _) he1)
          hltb (t' := ⟨c :: lr, symBlank, R⟩) rfl
        have s2 := cellStep_of_row? (hne := hne) ⟨c :: lr, symBlank, R⟩ (q := ⟨base, hltb⟩)
          hrow (nxt := exits 0) (w := symBlank) (d := .left)
          (by dsimp only; simp only [↓reduceIte]; exact congrArg (fun x => CellRawAct.step x _ _) he0)
          (hi.1 0) (t' := ⟨lr, c, symBlank :: R⟩) rfl
        exact ⟨⟨base, hltb⟩, ⟨exits 0, hi.1 0⟩, rfl, rfl, by simpa using s1.trans s2⟩
    | cons y ys ih =>
        intro lr c hc hyys
        have hy : y ≠ symBlank := hyys y (List.mem_cons_self ..)
        have hys : ∀ u ∈ ys, u ≠ symBlank := fun u hu => hyys u (List.mem_cons_of_mem _ hu)
        have s1 := cellStep_of_row? (hne := hne) ⟨lr, c, y :: ys ++ symBlank :: R⟩ (q := ⟨base, hltb⟩)
          hrow (nxt := base) (w := c) (d := .right)
          (by dsimp only; simp only [hc, ↓reduceIte]; exact congrArg (fun x => CellRawAct.step x _ _) he1)
          hltb (t' := ⟨c :: lr, y, ys ++ symBlank :: R⟩) rfl
        obtain ⟨_, q₁, hq0, hq1, hrest⟩ := ih (c :: lr) y hy hys
        have hqeq : (⟨base, hltb⟩ : Fin rows.length) = _ := Fin.ext hq0.symm
        rw [← hqeq] at hrest
        have hhd_eq : (c :: y :: ys).reverse.head (by simp) = (y :: ys).reverse.head (by simp) := by
          simp only [List.reverse_cons]
          exact list_snoc_head_nonempty (ys.reverse ++ [y]) (by simp) c
        have htl_eq : (c :: y :: ys).reverse.tail ++ lr = (y :: ys).reverse.tail ++ (c :: lr) := by
          simp only [List.reverse_cons]
          rw [list_snoc_tail_nonempty (ys.reverse ++ [y]) (by simp) c, List.append_assoc]; rfl
        refine ⟨⟨base, hltb⟩, q₁, rfl, hq1, ?_⟩
        rw [hhd_eq, htl_eq, show (y :: ys).length + 2 = 1 + (ys.length + 2) by
          simp only [List.length_cons]; omega]
        exact s1.trans hrest
  exact hgen suf lrev hd hhd hsuf

private def leftCarrySym : Fin 4 → Sym4
  | ⟨0, _⟩ => symBlank
  | ⟨1, _⟩ => symZero
  | ⟨2, _⟩ => symOne
  | ⟨3, _⟩ => symSep

private theorem leftCarrySym_symCarryIdx {s : Sym4} (hs : s ≠ symBlank) :
    leftCarrySym ⟨symCarryIdx s, by unfold symCarryIdx; split_ifs <;> omega⟩ = s := by
  rcases s with ⟨_ | _ | _ | _ | _, hlt⟩
  · exact absurd rfl hs
  · rfl
  · rfl
  · rfl
  · omega

private theorem shiftLeftBody_row? (i : Fin 4) (base : Nat) (exits : Fin 1 → Nat) :
    let rs := shiftLeftBody.rows base exits
    rs[i.val]? = some (fun s =>
      if s = symBlank then .step (exits 0) (leftCarrySym i) .stay
      else .step (base + symCarryIdx s) (leftCarrySym i) .left) := by
  fin_cases i <;> simp [shiftLeftBody] <;> funext s <;> fin_cases s <;> rfl

private def shiftLeftTape (lzs ls rs : List Sym4) : CellTape :=
  match lzs with
  | [] => ⟨ls, symBlank, rs⟩
  | z :: lzs' => ⟨lzs' ++ symBlank :: ls, z, rs⟩

private theorem shiftLeft_loop_exec {rows : List CellRow} {hne : 0 < rows.length}
    {base : Nat} {exits : Fin 1 → Nat}
    (hb : CellBlkInst shiftLeftBody rows base exits) :
    ∀ (lzs : List Sym4) (i : Fin 4) (ls rs : List Sym4),
      (∀ z ∈ lzs, z ≠ symBlank) →
      ∃ q₀ q₁ : Fin rows.length, q₀.val = base + i.val ∧ q₁.val = exits 0 ∧
        CellExec (cellTMOfRows rows hne) (lzs.length + 1) q₀
          (shiftLeftTape lzs ls rs)
          q₁
          ⟨ls, ((leftCarrySym i :: lzs).reverse).head (by simp),
            ((leftCarrySym i :: lzs).reverse).tail ++ rs⟩ := by
  intro lzs
  have hblen : shiftLeftBody.len = 4 := rfl
  induction lzs with
  | nil =>
      intro i ls rs _
      have hlti : base + i.val < rows.length := by
        have := hb.2.1; rw [hblen] at this; exact Nat.lt_of_lt_of_le (by omega) this
      have hrow := (hb.2.2 i.val i.isLt).trans (shiftLeftBody_row? i base exits)
      have h1 := cellStep_of_row? (hne := hne) (shiftLeftTape [] ls rs) (q := ⟨base + i.val, hlti⟩)
        hrow (nxt := exits 0) (w := leftCarrySym i) (d := .stay) rfl (hb.1 0)
        (t' := ⟨ls, leftCarrySym i, rs⟩) rfl
      exact ⟨⟨base + i.val, hlti⟩, ⟨exits 0, hb.1 0⟩, rfl, rfl, by simpa using h1⟩
  | cons z lzs' ih =>
      intro i ls rs hlzs
      have hz : z ≠ symBlank := hlzs z (List.mem_cons_self ..)
      have hlzs' : ∀ u ∈ lzs', u ≠ symBlank := fun u hu => hlzs u (List.mem_cons_of_mem _ hu)
      let j : Fin 4 := ⟨symCarryIdx z, by unfold symCarryIdx; split_ifs <;> omega⟩
      have hlti : base + i.val < rows.length := by
        have := hb.2.1; rw [hblen] at this; exact Nat.lt_of_lt_of_le (by omega) this
      have hltj : base + j.val < rows.length := by
        have := hb.2.1; rw [hblen] at this; exact Nat.lt_of_lt_of_le (by omega) this
      have hrow := (hb.2.2 i.val i.isLt).trans (shiftLeftBody_row? i base exits)
      have h1 := cellStep_of_row? (hne := hne)
        (shiftLeftTape (z :: lzs') ls rs) (q := ⟨base + i.val, hlti⟩)
        hrow (nxt := base + j.val) (w := leftCarrySym i) (d := .left)
        (by dsimp only [shiftLeftTape]; simp only [hz, ↓reduceIte]; rfl) hltj
        (t' := shiftLeftTape lzs' ls (leftCarrySym i :: rs))
        (by cases lzs' <;> rfl)
      obtain ⟨_, q₁, hq0, hq1, hrest⟩ := ih j ls (leftCarrySym i :: rs) hlzs'
      have hqeq : (⟨base + j.val, hltj⟩ : Fin rows.length) = _ := Fin.ext hq0.symm
      rw [← hqeq] at hrest
      have hcj : leftCarrySym j = z := leftCarrySym_symCarryIdx hz
      have hhd_eq : ((leftCarrySym i :: z :: lzs').reverse).head (by simp) =
          ((leftCarrySym j :: lzs').reverse).head (by simp) := by
        rw [hcj]; simp only [List.reverse_cons]
        exact list_snoc_head_nonempty (lzs'.reverse ++ [z]) (by simp) (leftCarrySym i)
      have htl_eq : ((leftCarrySym i :: z :: lzs').reverse).tail ++ rs =
          ((leftCarrySym j :: lzs').reverse).tail ++ leftCarrySym i :: rs := by
        rw [hcj]; simp only [List.reverse_cons]
        rw [list_snoc_tail_nonempty (lzs'.reverse ++ [z]) (by simp) (leftCarrySym i),
          List.append_assoc]; rfl
      refine ⟨⟨base + i.val, hlti⟩, q₁, rfl, hq1, ?_⟩
      rw [hhd_eq, htl_eq, show (z :: lzs').length + 1 = 1 + (lzs'.length + 1) by
        simp only [List.length_cons]; omega]
      exact h1.trans hrest

private theorem cellTape_list_congr (ls : List Sym4) {a b : List Sym4}
    (ha : a ≠ []) (hb : b ≠ []) (h : a = b) :
    (⟨ls, a.head ha, a.tail⟩ : CellTape) = ⟨ls, b.head hb, b.tail⟩ := by
  subst h; rfl

private theorem list_head_tail_congr {α : Type} {a b : List α} (ha : a ≠ []) (hb : b ≠ [])
    (h : a = b) : a.head ha = b.head hb ∧ a.tail = b.tail := by
  subst h; exact ⟨rfl, rfl⟩

private theorem shiftLeftTape_rev_cons (hd : Sym4) (suf holeL rs : List Sym4) :
    shiftLeftTape (hd :: suf).reverse holeL rs =
      ⟨(hd :: suf).reverse.tail ++ symBlank :: holeL,
        (hd :: suf).reverse.head (by simp), rs⟩ := by
  have hne : (hd :: suf).reverse ≠ [] := by simp
  conv_lhs => rw [← List.cons_head_tail hne]
  rfl

private theorem shiftDeleteLeftCell_exec {rows : List CellRow} {hne : 0 < rows.length}
    {base : Nat} {exits : Fin 1 → Nat}
    (hi : CellBlkInst shiftDeleteLeftCell rows base exits) :
    ∀ (pre : List Sym4) (hd : Sym4) (suf R : List Sym4),
      (∀ u ∈ pre, u ≠ symBlank) → hd ≠ symBlank → (∀ u ∈ suf, u ≠ symBlank) →
      ∃ q₀ q₁ : Fin rows.length, q₀.val = base ∧ q₁.val = exits 0 ∧
        CellExec (cellTMOfRows rows hne) (2 * suf.length + pre.length + 7) q₀
          ⟨symBlank :: pre.reverse ++ [symSep, symBlank], hd, suf ++ symBlank :: R⟩
          q₁
          ⟨[symBlank], symSep, pre ++ hd :: suf ++ symBlank :: symBlank :: R⟩ := by
  intro pre hd suf R hpre hhd hsuf
  unfold shiftDeleteLeftCell at hi
  have h1i := cellBlkInst_seq_left hi (Or.inr Nat.zero_lt_one)
  have h2i := cellBlkInst_seq_right hi
  have h21i := cellBlkInst_seq_left h2i (Or.inr Nat.zero_lt_one)
  have h22i := cellBlkInst_seq_right h2i
  have hfblen : findBlankCell.len = 1 := rfl
  have hslen : shiftLeftBody.len = 4 := rfl
  have hent2 : cellEntry (shiftLeftBody.seq walkHomeCell) (base + 1) exits = base + 1 :=
    cellEntry_pos (by change 0 < shiftLeftBody.len + walkHomeCell.len; rw [hslen]; omega) _ _
  have hent3 : cellEntry walkHomeCell (base + 1 + 4) exits = base + 1 + 4 :=
    cellEntry_pos Nat.zero_lt_one _ _
  rw [hfblen, hent2] at h1i
  rw [hfblen] at h21i h22i
  rw [hslen, hent3] at h21i
  rw [hslen] at h22i
  obtain ⟨q₀, qm1, hq0, hqm1, hex1⟩ :=
    findBlankCell_exec (hne := hne) h1i
      (symBlank :: pre.reverse ++ [symSep, symBlank]) hd suf R hhd hsuf
  let lzs := (hd :: suf).reverse
  have hxs_nb : ∀ u ∈ (hd :: suf), u ≠ symBlank := fun u hu => by
    rcases List.mem_cons.mp hu with rfl | hsu
    · exact hhd
    · exact hsuf u hsu
  have hlzs_nb : ∀ u ∈ lzs, u ≠ symBlank := fun u hu => hxs_nb u (List.mem_reverse.mp hu)
  obtain ⟨qsl, qm2, hqsl, hqm2, hex2⟩ :=
    shiftLeft_loop_exec (hne := hne) h21i lzs ⟨0, by decide⟩ (pre.reverse ++ [symSep, symBlank])
      (symBlank :: R) hlzs_nb
  have hst_eq : shiftLeftTape lzs (pre.reverse ++ [symSep, symBlank]) (symBlank :: R) =
      ⟨(hd :: suf).reverse.tail ++ (symBlank :: pre.reverse ++ [symSep, symBlank]),
        (hd :: suf).reverse.head (by simp), symBlank :: R⟩ :=
    shiftLeftTape_rev_cons hd suf (pre.reverse ++ [symSep, symBlank]) (symBlank :: R)
  have hrev_eq : (leftCarrySym ⟨0, by decide⟩ :: lzs).reverse = hd :: (suf ++ [symBlank]) := by
    dsimp only [lzs, leftCarrySym]; simp [List.reverse_cons]
  have hht := list_head_tail_congr (by simp) (by simp) hrev_eq
  rw [hst_eq, hht.1, hht.2] at hex2
  simp only [List.tail_cons, List.append_assoc] at hex2
  obtain ⟨qw, q₁, hqw, hq1, hex3⟩ :=
    walkHomeCell_exec (hne := hne) h22i pre hd (suf ++ symBlank :: symBlank :: R) hpre hhd
  have hqm1_eq : qm1 = qsl := Fin.ext (hqm1.trans hqsl.symm)
  have hqm2_eq : qm2 = qw := Fin.ext (hqm2.trans hqw.symm)
  rw [hqm1_eq] at hex1
  rw [hqm2_eq] at hex2
  have hex := (hex1.trans hex2).trans hex3
  have hsteps : (suf.length + 2) + (lzs.length + 1) + (pre.length + 3) =
      2 * suf.length + pre.length + 7 := by
    have hlzs_len : lzs.length = suf.length + 1 := by
      dsimp only [lzs]; simp [List.length_reverse]
    omega
  rw [hsteps] at hex
  have hex' : CellExec (cellTMOfRows rows hne) (2 * suf.length + pre.length + 7) q₀
      ⟨symBlank :: pre.reverse ++ [symSep, symBlank], hd, suf ++ symBlank :: R⟩ q₁
      ⟨[symBlank], symSep, pre ++ hd :: suf ++ symBlank :: symBlank :: R⟩ := by
    simpa only [List.append_assoc, List.cons_append] using hex
  exact ⟨q₀, q₁, hq0, hq1, hex'⟩

private theorem list_split_elem {α : Type} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length),
      xs = xs.take i ++ xs.get ⟨i, hi⟩ :: xs.drop (i + 1)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | x :: xs, i + 1, hi => by
      simp only [List.take_succ_cons, List.get_cons_succ, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (list_split_elem xs i (Nat.lt_of_succ_lt_succ hi))

private def preSlots {k : Nat} (s : SState k) (j : Nat) : List Sym4 :=
  ((stoList s).take j).flatMap encSlot4

private def postSlots {k : Nat} (s : SState k) (j : Nat) : List Sym4 :=
  ((stoList s).drop (j + 1)).flatMap encSlot4

private theorem symOfBit_ne_symBlank (b : Bool) : symOfBit b ≠ symBlank := by
  cases b <;> decide

private theorem encSlot4_ne_symBlank (w : Word) : ∀ u ∈ encSlot4 w, u ≠ symBlank := by
  intro u hu
  unfold encSlot4 at hu
  rcases List.mem_append.mp hu with hw | hsep
  · rcases List.mem_map.mp hw with ⟨b, _, rfl⟩
    exact symOfBit_ne_symBlank b
  · simp only [List.mem_singleton] at hsep; subst hsep; decide

private theorem flatMap_encSlot4_ne_symBlank (ws : List Word) :
    ∀ u ∈ ws.flatMap encSlot4, u ≠ symBlank := by
  intro u hu
  rcases List.mem_flatMap.mp hu with ⟨w, _, huw⟩
  exact encSlot4_ne_symBlank w u huw

private theorem flatMap_encSlot4_ne_nil_snoc_sep (ws : List Word) (hne : ws ≠ []) :
    ∃ mid : List Sym4, (∀ u ∈ mid, u ≠ symBlank) ∧ ws.flatMap encSlot4 = mid ++ [symSep] := by
  induction ws using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton ws' w _ =>
      refine ⟨ws'.flatMap encSlot4 ++ w.map symOfBit, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact flatMap_encSlot4_ne_symBlank ws' u h1
        · rcases List.mem_map.mp h2 with ⟨b, _, rfl⟩; exact symOfBit_ne_symBlank b
      · simp [encSlot4, List.flatMap_append, List.append_assoc]

private theorem encSlots4_split {k : Nat} (s : SState k) (j : Fin k) :
    encSlots4 s = preSlots s j.val ++ encSlot4 (s j) ++ postSlots s j.val := by
  have hjlen : j.val < (stoList s).length := by simp [stoList]
  have hsp := list_split_elem (stoList s) j.val hjlen
  have hget : (stoList s).get ⟨j.val, hjlen⟩ = s j := by
    simp [stoList]
  unfold encSlots4 preSlots postSlots
  conv_lhs => rw [hsp]; rw [hget]
  simp [List.flatMap_append, List.append_assoc]

private theorem stoList_take_supd {k : Nat} (s : SState k) (j : Fin k) (w : Word) :
    (stoList (supd s j w)).take j.val = (stoList s).take j.val := by
  apply List.ext_getElem (by simp [List.length_take, stoList])
  intro i hi _
  rw [List.length_take, stoList, List.length_map, List.length_finRange,
    Nat.min_eq_left (Nat.le_of_lt j.isLt)] at hi
  have hik : i < k := Nat.lt_trans hi j.isLt
  simp only [List.getElem_take, stoList, List.getElem_map, List.getElem_finRange, supd]
  simp only [ite_eq_right_iff]
  intro h; have := congrArg Fin.val h; dsimp at this; omega

private theorem stoList_drop_supd {k : Nat} (s : SState k) (j : Fin k) (w : Word) :
    (stoList (supd s j w)).drop (j.val + 1) = (stoList s).drop (j.val + 1) := by
  apply List.ext_getElem (by simp [List.length_drop, stoList])
  intro i hi _
  have hik : j.val + 1 + i < k := by simp [List.length_drop, stoList] at hi; omega
  simp only [List.getElem_drop, stoList, List.getElem_map, List.getElem_finRange, supd]
  simp only [ite_eq_right_iff]
  intro h; have := congrArg Fin.val h; dsimp at this; omega

private theorem encSlots4_supd {k : Nat} (s : SState k) (j : Fin k) (w : Word) :
    encSlots4 (supd s j w) = preSlots s j.val ++ encSlot4 w ++ postSlots s j.val := by
  rw [encSlots4_split (supd s j w) j]
  unfold preSlots postSlots
  rw [stoList_take_supd, stoList_drop_supd]
  simp [supd]

private theorem encSlots4_length {k : Nat} (s : SState k) :
    (encSlots4 s).length = totalLen s + k := by
  unfold encSlots4 totalLen
  have hgen : ∀ ws : List Word, (ws.flatMap encSlot4).length = (ws.map List.length).sum + ws.length := by
    intro ws; induction ws with
    | nil => rfl
    | cons w tl ih =>
        simp only [List.flatMap_cons, List.length_append, encSlot4, List.length_map,
          List.length_cons, List.length_nil, List.map_cons, List.sum_cons, ih]
        omega
  have hsto : (stoList s).length = k := by simp [stoList]
  rw [hgen, hsto]

private theorem encSlot4_nonempty (w : Word) : encSlot4 w ≠ [] := by
  unfold encSlot4; simp

private theorem cellRep_skipSep_exec {rows : List CellRow} {hne : 0 < rows.length} :
    ∀ (n : Nat) {base : Nat} {exits : Fin 1 → Nat},
      CellBlkInst (cellRep n skipSepCell) rows base exits →
      ∀ (ws : List Word) (_ : ws.length = n) (ls : List Sym4) (s : Sym4) (suf : List Sym4),
        ∃ q₀ q₁ : Fin rows.length,
          q₀.val = cellEntry (cellRep n skipSepCell) base exits ∧ q₁.val = exits 0 ∧
          CellExec (cellTMOfRows rows hne) (ws.flatMap encSlot4).length q₀
            ⟨ls, (ws.flatMap encSlot4 ++ s :: suf).head (by cases ws <;> simp [encSlot4]),
              (ws.flatMap encSlot4 ++ s :: suf).tail⟩
            q₁
            ⟨(ws.flatMap encSlot4).reverse ++ ls, s, suf⟩
  | 0, base, exits, hi, [], _, ls, s, suf => by
      have he0 : cellEntry (cellRep 0 skipSepCell) base exits = exits 0 := rfl
      refine ⟨⟨exits 0, hi.1 0⟩, ⟨exits 0, hi.1 0⟩, he0.symm, rfl, .refl _ _⟩
  | 0, _, _, _, _ :: _, hwlen, _, _, _ => by simp at hwlen
  | _ + 1, _, _, _, [], hwlen, _, _, _ => by simp at hwlen
  | n + 1, base, exits, hi, w :: ws, hwlen, ls, s, suf => by
      have hwlen' : ws.length = n := by simp only [List.length_cons] at hwlen; omega
      have h1i := cellBlkInst_seq_left hi (Or.inr Nat.zero_lt_one)
      have h2i := cellBlkInst_seq_right hi
      have hskip_len : skipSepCell.len = 1 := rfl
      rw [hskip_len] at h1i h2i
      have hne_tail : ws.flatMap encSlot4 ++ s :: suf ≠ [] := by
        cases ws <;> simp [encSlot4]
      obtain ⟨q₀, qm, hq0, hqm, hex1⟩ := skipSepCell_exec (hne := hne) h1i w ls
        ((ws.flatMap encSlot4 ++ s :: suf).head hne_tail)
        ((ws.flatMap encSlot4 ++ s :: suf).tail)
      obtain ⟨qm', q₁, hqm', hq1, hex2⟩ :=
        cellRep_skipSep_exec n h2i ws hwlen' (symSep :: (w.map symOfBit).reverse ++ ls) s suf
      have hqm_eq : qm = qm' := Fin.ext (hqm.trans hqm'.symm)
      rw [hqm_eq] at hex1
      have hne_lhs : (w :: ws).flatMap encSlot4 ++ s :: suf ≠ [] := by
        simp [encSlot4, List.flatMap_cons]
      have hne_rhs : w.map symOfBit ++ symSep ::
          ((ws.flatMap encSlot4 ++ s :: suf).head hne_tail ::
            (ws.flatMap encSlot4 ++ s :: suf).tail) ≠ [] := by
        cases w <;> simp
      have hstart_eq :
          (⟨ls, ((w :: ws).flatMap encSlot4 ++ s :: suf).head (by simp [encSlot4]),
            ((w :: ws).flatMap encSlot4 ++ s :: suf).tail⟩ : CellTape) =
          ⟨ls, (w.map symOfBit ++ symSep ::
              ((ws.flatMap encSlot4 ++ s :: suf).head hne_tail ::
                (ws.flatMap encSlot4 ++ s :: suf).tail)).head (by cases w <;> simp),
            (w.map symOfBit ++ symSep ::
              ((ws.flatMap encSlot4 ++ s :: suf).head hne_tail ::
                (ws.flatMap encSlot4 ++ s :: suf).tail)).tail⟩ :=
        cellTape_list_congr ls (by simp [encSlot4]) hne_rhs (by
          rw [List.cons_head_tail hne_tail]
          simp [encSlot4, List.flatMap_cons, List.append_assoc])
      have hend_eq : (ws.flatMap encSlot4).reverse ++ (symSep :: (w.map symOfBit).reverse ++ ls) =
          ((w :: ws).flatMap encSlot4).reverse ++ ls := by
        simp [encSlot4, List.flatMap_cons, List.reverse_append, List.append_assoc]
      have hent_pos : cellEntry (cellRep (n + 1) skipSepCell) base exits = base :=
        cellEntry_pos (by change 0 < skipSepCell.len + (cellRep n skipSepCell).len; rw [hskip_len]; omega) _ _
      rw [hstart_eq]
      rw [hend_eq] at hex2
      refine ⟨q₀, q₁, hq0.trans hent_pos.symm, hq1, ?_⟩
      have hex := hex1.trans hex2
      have hlen_sum : w.length + 1 + (ws.flatMap encSlot4).length =
          ((w :: ws).flatMap encSlot4).length := by
        simp [encSlot4, List.flatMap_cons, List.length_append]; omega
      rw [hlen_sum] at hex
      exact hex

private theorem seekSlotCell_exec {k : Nat} {rows : List CellRow} {hne : 0 < rows.length}
    {base : Nat} {exits : Fin 1 → Nat} (j : Fin k)
    (hi : CellBlkInst (seekSlotCell j.val) rows base exits)
    (s : SState k) (sufPad : List Sym4) :
    let pre := preSlots s j.val
    let tgt := encSlot4 (s j) ++ postSlots s j.val ++ sufPad
    ∃ hne_tgt : tgt ≠ [],
    ∃ q₀ q₁ : Fin rows.length, q₀.val = base ∧ q₁.val = exits 0 ∧
      CellExec (cellTMOfRows rows hne) (pre.length + 1) q₀
        ⟨[symBlank], symSep, encSlots4 s ++ sufPad⟩
        q₁
        ⟨pre.reverse ++ [symSep, symBlank], tgt.head hne_tgt, tgt.tail⟩ := by
  intro pre tgt
  have hne_tgt : tgt ≠ [] := by
    dsimp only [tgt]; intro h
    have := List.append_eq_nil_iff.mp h
    have := List.append_eq_nil_iff.mp this.1
    exact encSlot4_nonempty (s j) this.1
  refine ⟨hne_tgt, ?_⟩
  unfold seekSlotCell at hi
  have h1i := cellBlkInst_seq_left hi (Or.inr Nat.zero_lt_one)
  have h2i := cellBlkInst_seq_right hi
  have hbr_len : seekStepCell.len = 1 := rfl
  rw [hbr_len] at h1i h2i
  have hspl : encSlots4 s ++ sufPad = pre ++ tgt := by
    rw [encSlots4_split s j]; simp [pre, tgt, List.append_assoc]
  have hne_all : encSlots4 s ++ sufPad ≠ [] := by
    rw [hspl]; intro h; exact hne_tgt (List.append_eq_nil_iff.mp h).2
  obtain ⟨u_all, us_all, hu_all⟩ := List.exists_cons_of_ne_nil hne_all
  have hht_all := list_head_tail_congr hne_all (by simp) hu_all
  obtain ⟨q₀, qm, hq0, hqm, hex1⟩ := branch4_exec (hne := hne) h1i ⟨[symBlank], symSep, encSlots4 s ++ sufPad⟩
    (t' := ⟨[symSep, symBlank], (encSlots4 s ++ sufPad).head hne_all, (encSlots4 s ++ sufPad).tail⟩)
    (by dsimp only; rw [hht_all.1, hht_all.2, hu_all]; rfl)
  have hws_len : ((stoList s).take j.val).length = j.val := by
    simp [List.length_take, stoList]
  obtain ⟨qr, q₁, hqr, hq1, hex2⟩ := cellRep_skipSep_exec (hne := hne) j.val h2i
    ((stoList s).take j.val) hws_len [symSep, symBlank] (tgt.head hne_tgt) tgt.tail
  have hqm_eq : qm = qr := Fin.ext (hqm.trans hqr.symm)
  rw [hqm_eq] at hex1
  have hne_pt : ((stoList s).take j.val).flatMap encSlot4 ++ tgt.head hne_tgt :: tgt.tail ≠ [] :=
    fun h => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2
  rw [cellTape_list_congr [symSep, symBlank] hne_pt hne_all (by
    change pre ++ tgt.head hne_tgt :: tgt.tail = encSlots4 s ++ sufPad
    rw [List.cons_head_tail hne_tgt, ← hspl])] at hex2
  refine ⟨q₀, q₁, hq0, hq1, ?_⟩
  rw [show pre.length + 1 = 1 + pre.length by omega]
  exact hex1.trans hex2

private theorem preSlots_ne_symBlank {k : Nat} (s : SState k) (j : Nat) :
    ∀ u ∈ preSlots s j, u ≠ symBlank :=
  flatMap_encSlot4_ne_symBlank _

private theorem postSlots_ne_symBlank {k : Nat} (s : SState k) (j : Nat) :
    ∀ u ∈ postSlots s j, u ≠ symBlank :=
  flatMap_encSlot4_ne_symBlank _

private theorem preSlots_total_le {k : Nat} (s : SState k) (j : Fin k) :
    (preSlots s j.val).length + (encSlot4 (s j)).length + (postSlots s j.val).length =
      totalLen s + k := by
  have := encSlots4_split s j
  have hlen := congrArg List.length this
  rw [encSlots4_length, List.length_append, List.length_append] at hlen
  exact hlen.symm

private theorem totalLen_supd_push {k : Nat} (s : SState k) (j : Fin k) (b : Bool) :
    totalLen (supd s j (b :: s j)) = totalLen s + 1 := by
  have := totalLen_supd s j (b :: s j)
  simp only [List.length_cons] at this
  omega

private theorem totalLen_supd_pop {k : Nat} (s : SState k) (j : Fin k) {b : Bool} {bs : Word}
    (hsj : s j = b :: bs) :
    totalLen (supd s j bs) + 1 = totalLen s := by
  have := totalLen_supd s j bs
  rw [hsj, List.length_cons] at this
  omega

private theorem pushSlotCell_exec {k : Nat} {rows : List CellRow} {hne : 0 < rows.length}
    {base : Nat} {exits : Fin 1 → Nat} (j : Fin k) (b : Bool)
    (hi : CellBlkInst (pushSlotCell j.val b) rows base exits)
    (Cap : Nat) (s : SState k) (hle : totalLen s + 1 ≤ Cap) :
    ∃ steps ≤ 4 * (Cap + k + 3), ∃ q₀ q₁ : Fin rows.length, q₀.val = base ∧ q₁.val = exits 0 ∧
      CellExec (cellTMOfRows rows hne) steps q₀
        (arenaTape Cap s) q₁ (arenaTape Cap (supd s j (b :: s j))) := by
  unfold pushSlotCell at hi
  have h1i := cellBlkInst_seq_left hi (Or.inr Nat.zero_lt_one)
  have h2i := cellBlkInst_seq_right hi
  have hs_len : 0 < (shiftInsertCell b).len := by
    change 0 < 4 + walkHomeCell.len; omega
  have hent2 : cellEntry (shiftInsertCell b) (base + (seekSlotCell j.val).len) exits =
      base + (seekSlotCell j.val).len := cellEntry_pos hs_len _ _
  rw [hent2] at h1i
  let padTail := List.replicate (Cap - totalLen s) symBlank ++ [symSep]
  let sufPad := symBlank :: padTail
  have hsuf_eq : List.replicate (Cap - totalLen s + 1) symBlank ++ [symSep] = sufPad := by
    rw [show Cap - totalLen s + 1 = 1 + (Cap - totalLen s) by omega,
      List.replicate_add, List.replicate_one, List.append_assoc]; rfl
  obtain ⟨hne_tgt, q₀, qm, hq0, hqm, hex1⟩ :=
    seekSlotCell_exec (hne := hne) j h1i s sufPad
  let pre := preSlots s j.val
  let xs := encSlot4 (s j) ++ postSlots s j.val
  have hpre_nb := preSlots_ne_symBlank s j.val
  have hxs_nb : ∀ u ∈ xs, u ≠ symBlank := fun u hu => by
    rcases List.mem_append.mp hu with h1 | h2
    · exact encSlot4_ne_symBlank (s j) u h1
    · exact postSlots_ne_symBlank s j.val u h2
  obtain ⟨qi, q₁, hqi, hq1, hex2⟩ :=
    shiftInsertCell_exec (hne := hne) h2i pre xs padTail hpre_nb hxs_nb
  have hqm_eq : qm = qi := Fin.ext (hqm.trans hqi.symm)
  rw [hqm_eq] at hex1
  have hne_xs : xs ++ symBlank :: padTail ≠ [] := by cases xs <;> simp
  have hmid_eq :
      (⟨pre.reverse ++ [symSep, symBlank],
        (encSlot4 (s j) ++ postSlots s j.val ++ sufPad).head hne_tgt,
        (encSlot4 (s j) ++ postSlots s j.val ++ sufPad).tail⟩ : CellTape) =
      ⟨pre.reverse ++ [symSep, symBlank],
        (xs ++ symBlank :: padTail).head hne_xs,
        (xs ++ symBlank :: padTail).tail⟩ :=
    cellTape_list_congr _ hne_tgt hne_xs (by simp only [xs, sufPad, List.append_assoc])
  rw [hmid_eq] at hex1
  have hstart_eq : arenaTape Cap s = ⟨[symBlank], symSep, encSlots4 s ++ sufPad⟩ := by
    unfold arenaTape; rw [List.append_assoc, hsuf_eq]
  have hend_eq : ⟨[symBlank], symSep, pre ++ (symOfBit b :: xs) ++ padTail⟩ =
      arenaTape Cap (supd s j (b :: s j)) := by
    unfold arenaTape
    have hgap : Cap - totalLen (supd s j (b :: s j)) + 1 = Cap - totalLen s := by
      rw [totalLen_supd_push]; omega
    rw [hgap, encSlots4_supd s j (b :: s j)]
    simp [pre, xs, padTail, encSlot4, List.append_assoc]
  rw [← hstart_eq] at hex1
  rw [hend_eq] at hex2
  have htot := preSlots_total_le s j
  have hsteps_le : (pre.length + 1) + (xs.length + pre.length + xs.length + 4) ≤ 4 * (Cap + k + 3) := by
    have hpx : pre.length + xs.length = totalLen s + k := by
      dsimp only [pre, xs]; rw [List.length_append]; omega
    omega
  exact ⟨_, hsteps_le, q₀, q₁, hq0, hq1, hex1.trans hex2⟩

private theorem popSlotCell_tail_len_pos : 0 < popTailCell.len :=
  Nat.zero_lt_succ _

private theorem popSlotCell_len_pos (j : Nat) : 0 < (popSlotCell j).len := by
  unfold popSlotCell
  change 0 < (seekSlotCell j).len + popTailCell.len
  have := popSlotCell_tail_len_pos
  omega

private theorem popSlotCell_exec {k : Nat} {rows : List CellRow} {hne : 0 < rows.length}
    {base : Nat} {exits : Fin 3 → Nat} (j : Fin k)
    (hi : CellBlkInst (popSlotCell j.val) rows base exits)
    (Cap : Nat) (s : SState k) (hle : totalLen s ≤ Cap) :
    match s j with
    | [] =>
        ∃ steps ≤ 4 * (Cap + k + 3), ∃ q₀ q₁ : Fin rows.length, q₀.val = base ∧ q₁.val = exits 0 ∧
          CellExec (cellTMOfRows rows hne) steps q₀ (arenaTape Cap s) q₁ (arenaTape Cap s)
    | b :: bs =>
        ∃ steps ≤ 4 * (Cap + k + 3), ∃ q₀ q₁ : Fin rows.length,
          q₀.val = base ∧ q₁.val = exits (if b then 2 else 1) ∧
          CellExec (cellTMOfRows rows hne) steps q₀
            (arenaTape Cap s) q₁ (arenaTape Cap (supd s j bs)) := by
  unfold popSlotCell at hi
  have hdisp_pos := popSlotCell_tail_len_pos
  have hseeki := cellBlkInst_seq_left hi (Or.inl hdisp_pos)
  have htaili := cellBlkInst_seq_right hi
  have hent_tail : cellEntry popTailCell (base + (seekSlotCell j.val).len) exits =
      base + (seekSlotCell j.val).len := cellEntry_pos hdisp_pos _ _
  rw [hent_tail] at hseeki
  unfold popTailCell at htaili
  have hdispi := cellBlkInst_seq3_head htaili (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
  have hc0i := cellBlkInst_retarget (cellBlkInst_seq3_c0 htaili)
  have hc1i := cellBlkInst_retarget (cellBlkInst_seq3_c1 htaili)
  have hc2i := cellBlkInst_retarget (cellBlkInst_seq3_c2 htaili)
  let padTail := List.replicate (Cap - totalLen s) symBlank ++ [symSep]
  let sufPad := symBlank :: padTail
  have hsuf_eq : List.replicate (Cap - totalLen s + 1) symBlank ++ [symSep] = sufPad := by
    rw [show Cap - totalLen s + 1 = 1 + (Cap - totalLen s) by omega,
      List.replicate_add, List.replicate_one, List.append_assoc]; rfl
  have hstart_eq : arenaTape Cap s = ⟨[symBlank], symSep, encSlots4 s ++ sufPad⟩ := by
    unfold arenaTape; rw [List.append_assoc, hsuf_eq]
  obtain ⟨hne_tgt, q₀, qseek, hq0, hqseek, hex1⟩ :=
    seekSlotCell_exec (hne := hne) j hseeki s sufPad
  rw [← hstart_eq] at hex1
  let pre := preSlots s j.val
  have htot := preSlots_total_le s j
  have hpre_le : pre.length ≤ Cap + k := by dsimp only [pre]; omega
  cases hsj : s j with
  | nil =>
      have htg_eq : encSlot4 (s j) ++ postSlots s j.val ++ sufPad =
          symSep :: (postSlots s j.val ++ sufPad) := by
        rw [hsj]; rfl
      have hmid_eq : (⟨pre.reverse ++ [symSep, symBlank],
          (encSlot4 (s j) ++ postSlots s j.val ++ sufPad).head hne_tgt,
          (encSlot4 (s j) ++ postSlots s j.val ++ sufPad).tail⟩ : CellTape) =
          ⟨pre.reverse ++ [symSep, symBlank], symSep, postSlots s j.val ++ sufPad⟩ :=
        cellTape_list_congr _ hne_tgt (by simp) htg_eq
      rw [hmid_eq] at hex1
      have hne_prev : pre.reverse ++ [symSep, symBlank] ≠ [] := by simp
      obtain ⟨p_rev_hd, p_rev_tl, hp_rev⟩ := List.exists_cons_of_ne_nil hne_prev
      have hht_prev := list_head_tail_congr hne_prev (by simp) hp_rev
      obtain ⟨qd, qwh, hqd, hqwh, hex2⟩ := branch4_exec (hne := hne) hdispi
        ⟨pre.reverse ++ [symSep, symBlank], symSep, postSlots s j.val ++ sufPad⟩
        (t' := ⟨(pre.reverse ++ [symSep, symBlank]).tail,
          (pre.reverse ++ [symSep, symBlank]).head hne_prev,
          symSep :: (postSlots s j.val ++ sufPad)⟩)
        (by
          have hs0 : symSep = symZero ↔ False := by decide
          have hs1 : symSep = symOne ↔ False := by decide
          dsimp only [popDispCell]
          simp only [hs0, ↓reduceIte, hs1]
          have hmv : cellMoveTape
              ⟨pre.reverse ++ [symSep, symBlank], symSep, postSlots s j.val ++ sufPad⟩
              symSep .left =
              some ⟨p_rev_tl, p_rev_hd, symSep :: (postSlots s j.val ++ sufPad)⟩ := by
            dsimp only [cellMoveTape]; rw [hp_rev]
          rw [hmv, hht_prev.1, hht_prev.2]; rfl)
      have hqseek_eq : qseek = qd := Fin.ext (hqseek.trans hqd.symm)
      rw [hqseek_eq] at hex1
      have hqd_next : qwh.val = base + (seekSlotCell j.val).len + popDispCell.len :=
        hqwh.trans (cellEntry_pos Nat.zero_lt_one _ _)
      cases hpre_nil : pre with
      | nil =>
          have hp_eq : pre.reverse ++ [symSep, symBlank] = [symSep, symBlank] := by
            rw [hpre_nil]; rfl
          have hht_eq := list_head_tail_congr (by simp : pre.reverse ++ [symSep, symBlank] ≠ [])
            (by simp : [symSep, symBlank] ≠ []) hp_eq
          have hst_wh : (⟨(pre.reverse ++ [symSep, symBlank]).tail,
              (pre.reverse ++ [symSep, symBlank]).head (by simp),
              symSep :: (postSlots s j.val ++ sufPad)⟩ : CellTape) =
              ⟨[] ++ [symBlank], symSep, symSep :: (postSlots s j.val ++ sufPad)⟩ := by
            congr 1
            · rw [hht_eq.2]; rfl
            · exact hht_eq.1
          rw [hst_wh] at hex2
          obtain ⟨qw0, q₁, hqw0, hq1, hex3⟩ :=
            walkHomeCell_gen (hne := hne) hc0i [] symSep (symSep :: (postSlots s j.val ++ sufPad))
              (by simp) (by decide)
          have hqw_eq : qwh = qw0 := Fin.ext (hqd_next.trans hqw0.symm)
          rw [hqw_eq] at hex2
          have hend_wh : (⟨[symBlank], ([].reverse ++ [symSep]).head (by simp),
              ([].reverse ++ [symSep]).tail ++ symSep :: (postSlots s j.val ++ sufPad)⟩ : CellTape) =
              arenaTape Cap s := by
            unfold arenaTape
            rw [List.append_assoc, hsuf_eq, encSlots4_split s j, hsj,
              show preSlots s j.val = pre from rfl, hpre_nil]
            simp [encSlot4]
          rw [hend_wh] at hex3
          refine ⟨(pre.length + 1) + 1 + 2, by rw [hpre_nil]; simp only [List.length_nil]; omega,
            q₀, q₁, hq0, hq1, (hex1.trans hex2).trans hex3⟩
      | cons p0 ps0 =>
          have htake_ne : (stoList s).take j.val ≠ [] := by
            intro hnil; simp [pre, preSlots, hnil] at hpre_nil
          obtain ⟨mid, hmid_nb, hmid_eq⟩ := flatMap_encSlot4_ne_nil_snoc_sep _ htake_ne
          have hpre_mid : pre = mid ++ [symSep] := hmid_eq
          have hst_wh : (⟨(pre.reverse ++ [symSep, symBlank]).tail,
              (pre.reverse ++ [symSep, symBlank]).head (by simp),
              symSep :: (postSlots s j.val ++ sufPad)⟩ : CellTape) =
              ⟨mid.reverse ++ [symSep, symBlank], symSep, symSep :: (postSlots s j.val ++ sufPad)⟩ := by
            rw [hpre_mid]; simp [List.reverse_append]
          rw [hst_wh] at hex2
          obtain ⟨qw0, q₁, hqw0, hq1, hex3⟩ :=
            walkHomeCell_exec (hne := hne) hc0i mid symSep (symSep :: (postSlots s j.val ++ sufPad))
              hmid_nb (by decide)
          have hqw_eq : qwh = qw0 := Fin.ext (hqd_next.trans hqw0.symm)
          rw [hqw_eq] at hex2
          have hmid_len : mid.length + 1 = pre.length := by
            rw [hpre_mid, List.length_append, List.length_singleton]
          have hend_wh : (⟨[symBlank], symSep, mid ++ symSep :: (symSep :: (postSlots s j.val ++ sufPad))⟩ : CellTape) =
              arenaTape Cap s := by
            unfold arenaTape
            rw [List.append_assoc, hsuf_eq, encSlots4_split s j, hsj,
              show preSlots s j.val = pre from rfl, hpre_mid]
            simp [encSlot4, List.append_assoc]
          rw [hend_wh] at hex3
          refine ⟨(pre.length + 1) + 1 + (mid.length + 3), by omega, q₀, q₁, hq0, hq1,
            (hex1.trans hex2).trans hex3⟩
  | cons b bs =>
      let suf := bs.map symOfBit ++ [symSep] ++ postSlots s j.val
      have hxs_eq : encSlot4 (s j) ++ postSlots s j.val ++ sufPad =
          symOfBit b :: (suf ++ sufPad) := by
        rw [hsj]; simp [encSlot4, suf, List.append_assoc]
      have hmid_eq : (⟨pre.reverse ++ [symSep, symBlank],
          (encSlot4 (s j) ++ postSlots s j.val ++ sufPad).head hne_tgt,
          (encSlot4 (s j) ++ postSlots s j.val ++ sufPad).tail⟩ : CellTape) =
          ⟨pre.reverse ++ [symSep, symBlank], symOfBit b, suf ++ sufPad⟩ :=
        cellTape_list_congr _ hne_tgt (by simp) hxs_eq
      rw [hmid_eq] at hex1
      have hsuf_ne : suf ++ sufPad ≠ [] := by simp [suf, sufPad]
      obtain ⟨qd, qsl, hqd, hqsl, hex2⟩ := branch4_exec (hne := hne) hdispi
        ⟨pre.reverse ++ [symSep, symBlank], symOfBit b, suf ++ sufPad⟩
        (t' := ⟨symBlank :: pre.reverse ++ [symSep, symBlank],
          (suf ++ sufPad).head hsuf_ne, (suf ++ sufPad).tail⟩)
        (by
          have hsu : ∃ u us, suf ++ sufPad = u :: us := List.exists_cons_of_ne_nil hsuf_ne
          rcases hsu with ⟨u, us, hu⟩
          cases b <;> simp [symOfBit, symZero, symOne, cellMoveTape, hu])
      have hqseek_eq : qseek = qd := Fin.ext (hqseek.trans hqd.symm)
      rw [hqseek_eq] at hex1
      have hsuf_nb : ∀ u ∈ suf, u ≠ symBlank := by
        intro u hu
        dsimp only [suf] at hu
        rcases List.mem_append.mp hu with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b
          · rcases List.mem_map.mp h1a with ⟨c, _, rfl⟩; exact symOfBit_ne_symBlank c
          · simp only [List.mem_singleton] at h1b; subst h1b; decide
        · exact postSlots_ne_symBlank s j.val u h2
      have hdel_len : 0 < shiftDeleteLeftCell.len := Nat.zero_lt_succ _
      have hsuf_cons : suf = (encSlot4 bs ++ postSlots s j.val) := by
        dsimp only [suf, encSlot4]
      have hsuf_head_tail : (suf ++ sufPad).head hsuf_ne =
          (encSlot4 bs ++ postSlots s j.val).head (by simp [encSlot4]) ∧
          (suf ++ sufPad).tail =
          (encSlot4 bs ++ postSlots s j.val).tail ++ symBlank :: padTail := by
        have hne_s : encSlot4 bs ++ postSlots s j.val ≠ [] := by simp [encSlot4]
        have hcons := List.cons_head_tail hne_s
        have h2 : suf ++ sufPad = (encSlot4 bs ++ postSlots s j.val).head hne_s ::
            ((encSlot4 bs ++ postSlots s j.val).tail ++ sufPad) := by
          rw [hsuf_cons, ← List.cons_append, hcons]
        exact list_head_tail_congr hsuf_ne (by simp) h2
      rw [hsuf_head_tail.1, hsuf_head_tail.2] at hex2
      have hc_ne : encSlot4 bs ++ postSlots s j.val ≠ [] := by simp [encSlot4]
      obtain ⟨hd_del, tl_del, hdel_eq⟩ := List.exists_cons_of_ne_nil hc_ne
      have hht_del := list_head_tail_congr hc_ne (by simp) hdel_eq
      have hhd_nb : hd_del ≠ symBlank := hsuf_nb hd_del (by rw [hsuf_cons, hdel_eq]; exact List.mem_cons_self ..)
      have htl_nb : ∀ u ∈ tl_del, u ≠ symBlank := fun u hu =>
        hsuf_nb u (by rw [hsuf_cons, hdel_eq]; exact List.mem_cons_of_mem _ hu)
      rw [hht_del.1, hht_del.2] at hex2
      have hpre_nb := preSlots_ne_symBlank s j.val
      have hfinish : ∀ {idx : Fin 3} {baseDel : Nat}
          (hcd : CellBlkInst shiftDeleteLeftCell rows baseDel (fun _ => exits idx))
          (hqnext : qsl.val = baseDel),
          ∃ steps ≤ 4 * (Cap + k + 3), ∃ q₁ : Fin rows.length, q₁.val = exits idx ∧
            CellExec (cellTMOfRows rows hne) steps q₀
              (arenaTape Cap s) q₁ (arenaTape Cap (supd s j bs)) := by
        intro idx baseDel hcd hqnext
        obtain ⟨qd0, q₁, hqd0, hq1, hex3⟩ :=
          shiftDeleteLeftCell_exec (hne := hne) hcd pre hd_del tl_del padTail hpre_nb hhd_nb htl_nb
        have hqsl_eq : qsl = qd0 := Fin.ext (hqnext.trans hqd0.symm)
        have hend_del : (⟨[symBlank], symSep, pre ++ hd_del :: tl_del ++ symBlank :: symBlank :: padTail⟩ : CellTape) =
            arenaTape Cap (supd s j bs) := by
          unfold arenaTape
          have hgap : Cap - totalLen (supd s j bs) + 1 = Cap - totalLen s + 2 := by
            have := totalLen_supd_pop s j hsj; omega
          rw [hgap, encSlots4_supd s j bs, show preSlots s j.val = pre from rfl]
          have h1 : hd_del :: tl_del = encSlot4 bs ++ postSlots s j.val := hdel_eq.symm
          rw [← List.cons_append, h1, show Cap - totalLen s + 2 = 2 + (Cap - totalLen s) by omega,
            List.replicate_add]
          simp [List.append_assoc]
        rw [hend_del] at hex3
        have hlen_sum : pre.length + tl_del.length + 1 ≤ totalLen s + k := by
          have hpre_eq : preSlots s j.val = pre := rfl
          have htot' := htot
          rw [hpre_eq] at htot'
          have : (hd_del :: tl_del).length = (encSlot4 bs ++ postSlots s j.val).length :=
            congrArg List.length hdel_eq.symm
          have henc : (encSlot4 bs).length + 1 = (encSlot4 (s j)).length := by
            rw [hsj]; simp [encSlot4]
          simp only [List.length_cons, List.length_append] at this henc
          omega
        exact ⟨(pre.length + 1) + 1 + (2 * tl_del.length + pre.length + 7), by omega, q₁, hq1,
          (hex1.trans (hqsl_eq ▸ hex2)).trans hex3⟩
      cases b
      · have hent1 : cellEntry (shiftDeleteLeftCell.retarget fun _ => ⟨1, by decide⟩)
            (base + (seekSlotCell j.val).len + popDispCell.len + walkHomeCell.len) exits =
            base + (seekSlotCell j.val).len + popDispCell.len + walkHomeCell.len :=
          cellEntry_pos
            (show 0 < (shiftDeleteLeftCell.retarget (fun _ : Fin 1 => (⟨1, by decide⟩ : Fin 3))).len
              from hdel_len)
            _ exits
        obtain ⟨steps, hst, q₁, hq1, hex⟩ := hfinish hc1i (by rw [hqsl]; simp [symOfBit, symZero]; exact hent1)
        exact ⟨steps, hst, q₀, q₁, hq0, hq1, hex⟩
      · have hent2 : cellEntry (shiftDeleteLeftCell.retarget fun _ => ⟨2, by decide⟩)
            (base + (seekSlotCell j.val).len + popDispCell.len + walkHomeCell.len + shiftDeleteLeftCell.len) exits =
            base + (seekSlotCell j.val).len + popDispCell.len + walkHomeCell.len + shiftDeleteLeftCell.len :=
          cellEntry_pos
            (show 0 < (shiftDeleteLeftCell.retarget (fun _ : Fin 1 => (⟨2, by decide⟩ : Fin 3))).len
              from hdel_len)
            _ exits
        obtain ⟨steps, hst, q₁, hq1, hex⟩ :=
          hfinish hc2i (by rw [hqsl]; simp [symOfBit, symZero, symOne]; exact hent2)
        exact ⟨steps, hst, q₀, q₁, hq0, hq1, hex⟩

private theorem sruns_totalLen_le {k : Nat} {P : SProg k} {s s' : SState k} {t m : Nat}
    (hr : SRuns P s t m s') : totalLen s ≤ m ∧ totalLen s' ≤ m := by
  induction hr with
  | nop s => exact ⟨le_rfl, le_rfl⟩
  | push j b s => exact ⟨Nat.le_succ _, le_of_eq (totalLen_supd_push s j b)⟩
  | popNil _ _ ih => exact ⟨le_max_left _ _, le_trans ih.2 (le_max_right _ _)⟩
  | popCons _ _ ih => exact ⟨le_max_left _ _, le_trans ih.2 (le_max_right _ _)⟩
  | seq _ _ ih1 ih2 => exact ⟨le_trans ih1.1 (le_max_left _ _), le_trans ih2.2 (le_max_right _ _)⟩
  | whileNil _ => exact ⟨le_rfl, le_rfl⟩
  | whileCons _ _ _ ih1 ih2 => exact ⟨le_max_left _ _, le_trans ih2.2 (le_trans (le_max_right _ _) (le_max_right _ _))⟩

private theorem compileSProgCell_exec {k : Nat} (_hk : 0 < k) :
    ∀ {P : SProg k} {s s' : SState k} {t m : Nat},
      SRuns P s t m s' →
      ∀ {rows : List CellRow} {hne : 0 < rows.length} {base : Nat} {exits : Fin 1 → Nat},
        CellBlkInst (compileSProgCell P) rows base exits →
        ∀ (Cap : Nat), m ≤ Cap →
        ∃ steps ≤ 4 * t * (Cap + k + 3), ∃ q₀ q₁ : Fin rows.length,
          q₀.val = cellEntry (compileSProgCell P) base exits ∧ q₁.val = exits 0 ∧
          CellExec (cellTMOfRows rows hne) steps q₀ (arenaTape Cap s) q₁ (arenaTape Cap s') := by
  intro P s s' t m hr
  induction hr with
  | nop s =>
      intro rows hne base exits hi Cap _
      have he0 : cellEntry (compileSProgCell (k := k) .nop) base exits = exits 0 := rfl
      exact ⟨0, Nat.zero_le _, ⟨exits 0, hi.1 0⟩, ⟨exits 0, hi.1 0⟩, he0.symm, rfl, .refl _ _⟩
  | push j b s =>
      intro rows hne base exits hi Cap hm
      have hlen : totalLen s + 1 ≤ Cap := hm
      have hpos : 0 < (pushSlotCell j.val b).len := by
        change 0 < (seekSlotCell j.val).len + (shiftInsertCell b).len
        have : 0 < (shiftInsertCell b).len := by
          change 0 < 4 + walkHomeCell.len; omega
        omega
      obtain ⟨steps, hst, q₀, q₁, hq0, hq1, hex⟩ := pushSlotCell_exec (hne := hne) j b hi Cap s hlen
      exact ⟨steps, by omega, q₀, q₁, hq0.trans (cellEntry_pos hpos base exits).symm, hq1, hex⟩
  | @popNil j pN p0 p1 s s' t m hsj hN ih =>
      intro rows hne base exits hi Cap hm
      have hpopi := cellBlkInst_seq3_head hi (Or.inr Nat.zero_lt_one) (Or.inr Nat.zero_lt_one)
        (Or.inr Nat.zero_lt_one)
      have hc0i := cellBlkInst_seq3_c0 hi
      have hslen : totalLen s ≤ Cap := le_trans (sruns_totalLen_le hN).1 (le_trans (le_max_right _ _) hm)
      have hpop := popSlotCell_exec (hne := hne) j hpopi Cap s hslen
      rw [hsj] at hpop
      obtain ⟨st1, hst1, q₀, qm, hq0, hqm, hex1⟩ := hpop
      obtain ⟨st2, hst2, qm', q₁, hqm', hq1, hex2⟩ := ih hc0i Cap (le_trans (le_max_right _ _) hm)
      have hqm_eq : qm = qm' := Fin.ext (hqm.trans hqm'.symm)
      rw [hqm_eq] at hex1
      have hpos : 0 < (popSlotCell j.val).len := popSlotCell_len_pos j.val
      have hcomp_pos : 0 < (compileSProgCell (.pop j pN p0 p1)).len := by
        change 0 < (popSlotCell j.val).len + _ + _ + _; omega
      have hst : st1 + st2 ≤ 4 * (t + 1) * (Cap + k + 3) := by
        have hmul : 4 * (t + 1) * (Cap + k + 3) = 4 * (Cap + k + 3) + 4 * t * (Cap + k + 3) := by ring
        omega
      exact ⟨st1 + st2, hst, q₀, q₁, hq0.trans (cellEntry_pos hcomp_pos base exits).symm, hq1, hex1.trans hex2⟩
  | @popCons j pN p0 p1 b bs s s' t m hsj hb ih =>
      intro rows hne base exits hi Cap hm
      have hpopi := cellBlkInst_seq3_head hi (Or.inr Nat.zero_lt_one) (Or.inr Nat.zero_lt_one)
        (Or.inr Nat.zero_lt_one)
      have hc1i := cellBlkInst_seq3_c1 hi
      have hc2i := cellBlkInst_seq3_c2 hi
      have hslen : totalLen s ≤ Cap := le_trans (le_max_left _ _) hm
      have hpop := popSlotCell_exec (hne := hne) j hpopi Cap s hslen
      rw [hsj] at hpop
      obtain ⟨st1, hst1, q₀, qm, hq0, hqm, hex1⟩ := hpop
      have hpos : 0 < (popSlotCell j.val).len := popSlotCell_len_pos j.val
      have hcomp_pos : 0 < (compileSProgCell (.pop j pN p0 p1)).len := by
        change 0 < (popSlotCell j.val).len + _ + _ + _; omega
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at ih
        obtain ⟨st2, hst2, qm', q₁, hqm', hq1, hex2⟩ := ih hc1i Cap (le_trans (le_max_right _ _) hm)
        have hqm_eq : qm = qm' := Fin.ext (hqm.trans hqm'.symm)
        rw [hqm_eq] at hex1
        have hst : st1 + st2 ≤ 4 * (t + 1) * (Cap + k + 3) := by
          have hmul : 4 * (t + 1) * (Cap + k + 3) = 4 * (Cap + k + 3) + 4 * t * (Cap + k + 3) := by ring
          omega
        exact ⟨st1 + st2, hst, q₀, q₁, hq0.trans (cellEntry_pos hcomp_pos base exits).symm, hq1, hex1.trans hex2⟩
      · simp only [↓reduceIte] at ih
        obtain ⟨st2, hst2, qm', q₁, hqm', hq1, hex2⟩ := ih hc2i Cap (le_trans (le_max_right _ _) hm)
        have hqm_eq : qm = qm' := Fin.ext (hqm.trans hqm'.symm)
        rw [hqm_eq] at hex1
        have hst : st1 + st2 ≤ 4 * (t + 1) * (Cap + k + 3) := by
          have hmul : 4 * (t + 1) * (Cap + k + 3) = 4 * (Cap + k + 3) + 4 * t * (Cap + k + 3) := by ring
          omega
        exact ⟨st1 + st2, hst, q₀, q₁, hq0.trans (cellEntry_pos hcomp_pos base exits).symm, hq1, hex1.trans hex2⟩
  | @seq p1 p2 s s1 s2 t1 t2 m1 m2 h1 h2 ih1 ih2 =>
      intro rows hne base exits hi Cap hm
      have h1i := cellBlkInst_seq_left hi (Or.inr Nat.zero_lt_one)
      have h2i := cellBlkInst_seq_right hi
      obtain ⟨st1, hst1, q₀, qm, hq0, hqm, hex1⟩ := ih1 h1i Cap (le_trans (le_max_left _ _) hm)
      obtain ⟨st2, hst2, qm', q₁, hqm', hq1, hex2⟩ := ih2 h2i Cap (le_trans (le_max_right _ _) hm)
      have hqm_eq : qm = qm' := Fin.ext (hqm.trans hqm'.symm)
      rw [hqm_eq] at hex1
      have hst : st1 + st2 ≤ 4 * (t1 + t2) * (Cap + k + 3) := by
        have hmul : 4 * (t1 + t2) * (Cap + k + 3) =
            4 * t1 * (Cap + k + 3) + 4 * t2 * (Cap + k + 3) := by ring
        omega
      have hent_seq : cellEntry (compileSProgCell (p1.seq p2)) base exits =
          cellEntry (compileSProgCell p1) base
            (fun _ => cellEntry (compileSProgCell p2) (base + (compileSProgCell p1).len) exits) :=
        cellEntry_seq (compileSProgCell p1) (compileSProgCell p2) base exits
      exact ⟨st1 + st2, hst, q₀, q₁, hq0.trans hent_seq.symm, hq1, hex1.trans hex2⟩
  | @whileNil j p0 p1 s hsj =>
      intro rows hne base exits hi Cap hm
      have hpop_pos := popSlotCell_len_pos j.val
      have hbody_pos : 0 < (compileWhileBody j (compileSProgCell p0) (compileSProgCell p1)).len := by
        change 0 < (popSlotCell j.val).len + _ + _ + _; omega
      have hloopi := cellBlkInst_loop hi hbody_pos
      have hpopi := cellBlkInst_seq3_head hloopi (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
      have hpop := popSlotCell_exec (hne := hne) j hpopi Cap s hm
      rw [hsj] at hpop
      obtain ⟨steps, hst, q₀, q₁, hq0, hq1, hex⟩ := hpop
      have hq1' : q₁.val = exits 0 := by rw [hq1]; rfl
      have hcomp_pos : 0 < (compileSProgCell (.whilePop j p0 p1)).len := hbody_pos
      have hent : cellEntry (compileSProgCell (.whilePop j p0 p1)) base exits = base :=
        cellEntry_pos hcomp_pos base exits
      exact ⟨steps, by omega, q₀, q₁, hq0.trans hent.symm, hq1', hex⟩
  | @whileCons j p0 p1 b bs s s1 s2 t1 t2 m1 m2 hsj hb hrest ihb ihrest =>
      intro rows hne base exits hi Cap hm
      have hpop_pos := popSlotCell_len_pos j.val
      have hbody_pos : 0 < (compileWhileBody j (compileSProgCell p0) (compileSProgCell p1)).len := by
        change 0 < (popSlotCell j.val).len + _ + _ + _; omega
      have hloopi := cellBlkInst_loop hi hbody_pos
      have hpopi := cellBlkInst_seq3_head hloopi (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
      have hc1i := cellBlkInst_retarget (cellBlkInst_seq3_c1 hloopi)
      have hc2i := cellBlkInst_retarget (cellBlkInst_seq3_c2 hloopi)
      have hslen : totalLen s ≤ Cap := le_trans (le_max_left _ _) hm
      have hpop := popSlotCell_exec (hne := hne) j hpopi Cap s hslen
      rw [hsj] at hpop
      obtain ⟨st1, hst1, q₀, qm, hq0, hqm, hex1⟩ := hpop
      obtain ⟨st3, hst3, qw0, q₁, hqw0, hq1, hex3⟩ :=
        ihrest hi Cap (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
      have hcomp_pos : 0 < (compileSProgCell (.whilePop j p0 p1)).len := hbody_pos
      have hent : cellEntry (compileSProgCell (.whilePop j p0 p1)) base exits = base :=
        cellEntry_pos hcomp_pos base exits
      have hret_ex : (fun (_ : Fin 1) => exits2 (exits 0) base ⟨1, by decide⟩) = fun _ => base :=
        funext fun _ => by simp [exits2]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at ihb
        obtain ⟨st2, hst2, qm', qw, hqm', hqw, hex2⟩ :=
          ihb hc1i Cap (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm))
        have hqm_eq : qm = qm' := Fin.ext (by
          rw [hqm]
          change cellEntry ((compileSProgCell p0).retarget fun _ => ⟨1, by decide⟩)
              (base + (popSlotCell j.val).len + (CellBlock.nop.retarget fun _ => ⟨0, by decide⟩).len)
              (exits2 (exits 0) base) = qm'.val
          rw [cellEntry_retarget Nat.zero_lt_one, hqm'])
        have hqw_eq : qw = qw0 := Fin.ext (by rw [hqw, hqw0, hent]; simp [exits2])
        rw [hqm_eq] at hex1; rw [hqw_eq] at hex2
        have hst : st1 + st2 + st3 ≤ 4 * (t1 + t2 + 1) * (Cap + k + 3) := by
          have hmul : 4 * (t1 + t2 + 1) * (Cap + k + 3) =
              4 * t1 * (Cap + k + 3) + 4 * t2 * (Cap + k + 3) + 4 * (Cap + k + 3) := by ring
          omega
        exact ⟨st1 + st2 + st3, hst, q₀, q₁, hq0.trans hent.symm, hq1, (hex1.trans hex2).trans hex3⟩
      · simp only [↓reduceIte] at ihb
        obtain ⟨st2, hst2, qm', qw, hqm', hqw, hex2⟩ :=
          ihb hc2i Cap (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm))
        have hqm_eq : qm = qm' := Fin.ext (by
          rw [hqm]
          change cellEntry ((compileSProgCell p1).retarget fun _ => ⟨1, by decide⟩)
              (base + (popSlotCell j.val).len + (CellBlock.nop.retarget fun _ => ⟨0, by decide⟩).len +
                ((compileSProgCell p0).retarget fun _ => ⟨1, by decide⟩).len)
              (exits2 (exits 0) base) = qm'.val
          rw [cellEntry_retarget Nat.zero_lt_one, hqm'])
        have hqw_eq : qw = qw0 := Fin.ext (by rw [hqw, hqw0, hent]; simp [exits2])
        rw [hqm_eq] at hex1; rw [hqw_eq] at hex2
        have hst : st1 + st2 + st3 ≤ 4 * (t1 + t2 + 1) * (Cap + k + 3) := by
          have hmul : 4 * (t1 + t2 + 1) * (Cap + k + 3) =
              4 * t1 * (Cap + k + 3) + 4 * t2 * (Cap + k + 3) + 4 * (Cap + k + 3) := by ring
          omega
        exact ⟨st1 + st2 + st3, hst, q₀, q₁, hq0.trans hent.symm, hq1, (hex1.trans hex2).trans hex3⟩

/-- Execute a capacity-bounded `SRuns` derivation on `CellTM` through `wrapDeciderCell (compileSProgCell P)`,
halting with the Boolean head output of slot `0`. -/
theorem wrapDeciderCell_exec {k : Nat} (hk : 0 < k)
    {P : SProg k} {s s' : SState k} {t m : Nat} (hr : SRuns P s t m s')
    (Cap : Nat) (hm : m ≤ Cap) :
    let B := wrapDeciderCell (compileSProgCell P)
    let rows := B.rows 0 Fin.elim0
    have hne : 0 < rows.length := by
      rw [B.rows_len]; change 0 < (compileSProgCell P).len + (seekStepCell.len + 1); omega
    let M := cellTMOfRows rows hne
    ∃ steps ≤ 4 * t * (Cap + k + 3) + 1, ∃ q₁ : Fin rows.length, ∃ t_fin : CellTape,
      CellExec M steps ⟨cellEntry B 0 Fin.elim0, by
          rw [B.rows_len, cellEntry_pos (by
            change 0 < (compileSProgCell P).len + (seekStepCell.len + 1); omega)]
          change 0 < (compileSProgCell P).len + (seekStepCell.len + 1); omega⟩
        (arenaTape Cap s) q₁ t_fin ∧
      cellTapeStep M q₁ t_fin = Sum.inr ((s' ⟨0, hk⟩).head?.getD false) := by
  intro B rows hne M
  have hbi : CellBlkInst B rows 0 Fin.elim0 :=
    (cellBlkInst_toProgram B Fin.elim0).mpr (fun i => i.elim0)
  have hpi := cellBlkInst_seq_left hbi (Or.inl (by change 0 < seekStepCell.len + 1; omega))
  have hei := cellBlkInst_seq_right hbi
  have h1i := cellBlkInst_seq_left hei (Or.inl Nat.zero_lt_one)
  have h2i := cellBlkInst_seq_right hei
  have hent_ext : cellEntry wrapExtCell (0 + (compileSProgCell P).len) Fin.elim0 =
      (compileSProgCell P).len := by
    rw [cellEntry_pos (by change 0 < seekStepCell.len + 1; omega), Nat.zero_add]
  rw [hent_ext] at hpi
  obtain ⟨steps, hst, q₀, qm, hq0, hqm, hex1⟩ :=
    compileSProgCell_exec hk hr hpi Cap hm
  have hne_right : encSlots4 s' ++ List.replicate (Cap - totalLen s' + 1) symBlank ++ [symSep] ≠ [] := by
    have : encSlots4 s' ≠ [] := by
      rw [encSlots4_split s' ⟨0, hk⟩]; simp [preSlots, encSlot4_nonempty]
    simp [this]
  have hhd_eq : (encSlots4 s' ++ List.replicate (Cap - totalLen s' + 1) symBlank ++ [symSep]).head hne_right =
      match s' ⟨0, hk⟩ with | [] => symSep | b :: _ => symOfBit b := by
    have hspl := encSlots4_split s' ⟨0, hk⟩
    have hpre0 : preSlots s' 0 = [] := rfl
    have heq_list : encSlots4 s' ++ List.replicate (Cap - totalLen s' + 1) symBlank ++ [symSep] =
        (match s' ⟨0, hk⟩ with | [] => symSep | b :: _ => symOfBit b) ::
          (match s' ⟨0, hk⟩ with
           | [] => postSlots s' 0 ++ List.replicate (Cap - totalLen s' + 1) symBlank ++ [symSep]
           | _ :: bs => bs.map symOfBit ++ [symSep] ++ postSlots s' 0 ++
               List.replicate (Cap - totalLen s' + 1) symBlank ++ [symSep]) := by
      rw [hspl, hpre0, List.nil_append]
      cases s' ⟨0, hk⟩ <;> simp [encSlot4, List.append_assoc]
    exact (list_head_tail_congr hne_right (by simp) heq_list).1
  obtain ⟨u_r, us_r, hu_r⟩ := List.exists_cons_of_ne_nil hne_right
  have hht_r := list_head_tail_congr hne_right (by simp) hu_r
  obtain ⟨qs, q₁, hqs, hq1, hex2⟩ := branch4_exec (hne := hne) h1i (arenaTape Cap s')
    (t' := ⟨symSep :: [symBlank],
      (encSlots4 s' ++ List.replicate (Cap - totalLen s' + 1) symBlank ++ [symSep]).head hne_right,
      (encSlots4 s' ++ List.replicate (Cap - totalLen s' + 1) symBlank ++ [symSep]).tail⟩)
    (by
      dsimp only [arenaTape]
      rw [hht_r.1, hht_r.2, hu_r]
      rfl)
  have hqm_eq : qm = qs := Fin.ext (hqm.trans (by rw [hqs, Nat.zero_add]))
  rw [hqm_eq] at hex1
  have h2_row : rows[q₁.val]? = some (fun x => CellRawAct.halt (x = symOne)) := by
    rw [hq1, cellEntry_pos Nat.zero_lt_one]; simpa [Nat.add_zero] using h2i.2.2 0 Nat.zero_lt_one
  have h2_get : rows[q₁.val] = fun x => CellRawAct.halt (x = symOne) :=
    Option.some.inj ((List.getElem?_eq_getElem q₁.isLt).symm.trans h2_row)
  have hhalt : cellTapeStep M q₁
      ⟨symSep :: [symBlank],
        (encSlots4 s' ++ List.replicate (Cap - totalLen s' + 1) symBlank ++ [symSep]).head hne_right,
        (encSlots4 s' ++ List.replicate (Cap - totalLen s' + 1) symBlank ++ [symSep]).tail⟩ =
      Sum.inr ((s' ⟨0, hk⟩).head?.getD false) := by
    dsimp only [cellTapeStep, M, cellTMOfRows]
    rw [h2_get]
    dsimp only
    rw [hhd_eq]
    cases hs0' : s' ⟨0, hk⟩ with
    | nil => simp [symSep, symOne]
    | cons b _ => cases b <;> simp [symOfBit, symZero, symOne]
  have hB_pos : 0 < B.len := by
    change 0 < (compileSProgCell P).len + (seekStepCell.len + 1); omega
  have hent_B : cellEntry B 0 Fin.elim0 = cellEntry (compileSProgCell P) 0
      (fun _ => (compileSProgCell P).len) := by
    rw [cellEntry_pos hB_pos]
    unfold cellEntry
    split_ifs with hlen _
    · rw [hlen]
    · rfl
    · rfl
  have hq0_eq : (⟨cellEntry B 0 Fin.elim0, by rw [B.rows_len, cellEntry_pos hB_pos]; exact hB_pos⟩ :
      Fin rows.length) = q₀ := Fin.ext (hent_B.trans hq0.symm)
  rw [← hq0_eq] at hex1
  exact ⟨steps + 1, by omega, q₁, _, hex1.trans hex2, hhalt⟩

end InPlaceStackMachine

end PNP.LeivantMarionTieredPSpace

