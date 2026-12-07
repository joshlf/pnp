/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GoIPartialInvolutionTraceCore
import PNP.BCKLS14TransparentRegisterCore

/-!
# Danos–Regnier Reversible Interaction Abstract Machine (`IAM`) & Catalytic Register Restoration

This module formalizes the bijective Interaction Abstract Machine (`IAM`) of Vincent Danos and
Laurent Regnier (*Theoretical Computer Science* 227:199–238, 1999,
`doi:10.1016/S0304-3975(99)00049-3`) over finite proof-net graphs, proves exact step-by-step
bijectivity and excursion reversibility, embeds the transition relation into `PInj` and
`PartialInvolution` (`PNP.GoIPartialInvolutionTraceCore`), and connects reversible token
excursions directly to transparent catalytic register restoration in
`PNP.BCKLS14TransparentRegisterCore` (*STOC 2014*, `doi:10.1145/2591796.2591874`).

## Main Results

1. **Finite Proof-Net Graphs (`TopPort`, `BotPort`, `ProofNet`, `ProofNet.WellFormed`):**
   - Port-indexed representation supporting axiom (`axMate`), cut (`cutMate`), multiplicative
     tensor (`tensorOut`/`tensorLeft`/`tensorRight`), par (`parOut`/`parLeft`/`parRight`),
     exponential contraction (`contrOut`/`contrLeft`/`contrRight`), and box doors
     (`boxOut`/`boxIn`).
2. **Reversible `IAM` Transitions (`iamStep`, `flipDir`, `iamStepRev`, `Section 2`):**
   - **Orientation Symmetry (`iamStep_involutive_under_flip`):** for every well-formed proof net,
     `iamStep N t = some t' → iamStep N (flipDir t') = some (flipDir t)`.
   - **Exact Reversibility & Injectivity:** `iamStepRev_iamStep`, `iamStep_iamStepRev`,
     `iamStep_injective`, and `k`-step excursion restoration `iamRunRev_iamRun`.
   - **GoI Embedding:** `iamPInj N hN : PInj (Token N) (Token N)` and the canonical port partial
     involution `iamGraphInvolution N hN : PartialInvolution (Token N)`.
   - **Concrete Witness:** `cutElim4WireNet` verified well-formed and multi-step reversible via
     `decide`.
3. **Catalytic Register Restoration & `BCKLS14` Bridge (`Section 3`):**
   - `catalytic_iam_excursion_restores`: forward `IAM` excursion -> clean target accumulation ->
     reverse `IAM` excursion restores the token to `t₀` and preserves all non-target registers.
   - `wirePath_bckls14_cleanup_bridge`: compiles an input-gated GoI wire path into
     `BCKLS14.Prog R ι ρ`, proving exact reversibility (`BCKLS14.exec_inv_exec`) and clean
     catalytic restoration (`BCKLS14.computesInto_cleanup`) alongside the four-call product
     combinator (`BCKLS14.transparent_mul_compress`).

All definitions and proofs in Sections 1–2 are constructive (`Classical.choice`-free), while the
`BCKLS14` cleanup bridge inherits only Lean's standard axioms (`[propext, Quot.sound,
Classical.choice]`).
-/

set_option autoImplicit false

namespace PNP.DanosRegnierReversibleIAMCore

open PNP.GoIPartialInvolutionTraceCore
open PNP.BCKLS14

/-! ## Section 1: Finite Proof-Net Graphs & Port Well-Formedness -/

/-- Top endpoint descriptor of a wire `w : Fin n` (entered when travelling upward along `w`). -/
inductive TopPort (n : Nat) : Type where
  -- Free top hypothesis boundary (no incident link above).
  | freeTop
  -- Axiom link connecting the top of `w` to the top of `w'`.
  | axMate (w' : Fin n)
  -- Bottom conclusion of a tensor link whose premises are `wL` and `wR`.
  | tensorOut (wL wR : Fin n)
  -- Bottom conclusion of a par link whose premises are `wL` and `wR`.
  | parOut (wL wR : Fin n)
  -- Bottom conclusion of a contraction link whose premises are `wL` and `wR`.
  | contrOut (wL wR : Fin n)
  -- Bottom conclusion of an exponential box door whose interior wire is `wIn`.
  | boxOut (wIn : Fin n)
  deriving DecidableEq, Repr

/-- Bottom endpoint descriptor of a wire `w : Fin n` (entered when travelling downward along `w`). -/
inductive BotPort (n : Nat) : Type where
  -- Free bottom conclusion boundary (no incident link below).
  | freeBot
  -- Cut link connecting the bottom of `w` to the bottom of `w'`.
  | cutMate (w' : Fin n)
  -- Left premise above tensor conclusion `wOut`.
  | tensorLeft (wOut : Fin n)
  -- Right premise above tensor conclusion `wOut`.
  | tensorRight (wOut : Fin n)
  -- Left premise above par conclusion `wOut`.
  | parLeft (wOut : Fin n)
  -- Right premise above par conclusion `wOut`.
  | parRight (wOut : Fin n)
  -- Left premise above contraction conclusion `wOut`.
  | contrLeft (wOut : Fin n)
  -- Right premise above contraction conclusion `wOut`.
  | contrRight (wOut : Fin n)
  -- Interior wire above box door conclusion `wOut`.
  | boxIn (wOut : Fin n)
  deriving DecidableEq, Repr

/-- Finite proof-net graph with `numWires` wires and explicit top/bottom endpoint wiring. -/
structure ProofNet : Type where
  -- Number of wires in the proof net.
  numWires : Nat
  -- Endpoint descriptor at the top of each wire.
  topEnd : Fin numWires → TopPort numWires
  -- Endpoint descriptor at the bottom of each wire.
  botEnd : Fin numWires → BotPort numWires

/-- Structural consistency of a `ProofNet`: every axiom, cut, tensor, par, contraction, and box
link agrees at both incident endpoints. -/
structure ProofNet.WellFormed (N : ProofNet) : Prop where
  -- Axiom links are symmetric (`topEnd w = axMate w' → topEnd w' = axMate w`).
  ax_symm : ∀ w w', N.topEnd w = .axMate w' → N.topEnd w' = .axMate w
  -- Cut links are symmetric (`botEnd w = cutMate w' → botEnd w' = cutMate w`).
  cut_symm : ∀ w w', N.botEnd w = .cutMate w' → N.botEnd w' = .cutMate w
  -- Tensor conclusions match their left and right premises.
  tensor_top : ∀ wOut wL wR, N.topEnd wOut = .tensorOut wL wR →
    N.botEnd wL = .tensorLeft wOut ∧ N.botEnd wR = .tensorRight wOut
  -- Tensor left premises point back to a matching tensor conclusion.
  tensor_botL : ∀ wL wOut, N.botEnd wL = .tensorLeft wOut →
    ∃ wR, N.topEnd wOut = .tensorOut wL wR
  -- Tensor right premises point back to a matching tensor conclusion.
  tensor_botR : ∀ wR wOut, N.botEnd wR = .tensorRight wOut →
    ∃ wL, N.topEnd wOut = .tensorOut wL wR
  -- Par conclusions match their left and right premises.
  par_top : ∀ wOut wL wR, N.topEnd wOut = .parOut wL wR →
    N.botEnd wL = .parLeft wOut ∧ N.botEnd wR = .parRight wOut
  -- Par left premises point back to a matching par conclusion.
  par_botL : ∀ wL wOut, N.botEnd wL = .parLeft wOut →
    ∃ wR, N.topEnd wOut = .parOut wL wR
  -- Par right premises point back to a matching par conclusion.
  par_botR : ∀ wR wOut, N.botEnd wR = .parRight wOut →
    ∃ wL, N.topEnd wOut = .parOut wL wR
  -- Contraction conclusions match their left and right premises.
  contr_top : ∀ wOut wL wR, N.topEnd wOut = .contrOut wL wR →
    N.botEnd wL = .contrLeft wOut ∧ N.botEnd wR = .contrRight wOut
  -- Contraction left premises point back to a matching contraction conclusion.
  contr_botL : ∀ wL wOut, N.botEnd wL = .contrLeft wOut →
    ∃ wR, N.topEnd wOut = .contrOut wL wR
  -- Contraction right premises point back to a matching contraction conclusion.
  contr_botR : ∀ wR wOut, N.botEnd wR = .contrRight wOut →
    ∃ wL, N.topEnd wOut = .contrOut wL wR
  -- Box conclusions match their interior wire.
  box_top : ∀ wOut wIn, N.topEnd wOut = .boxOut wIn → N.botEnd wIn = .boxIn wOut
  -- Box interior wires point back to a matching box conclusion.
  box_bot : ∀ wIn wOut, N.botEnd wIn = .boxIn wOut → N.topEnd wOut = .boxOut wIn

/-! ## Section 2: Danos–Regnier Reversible `IAM` Transitions & `PInj` Embedding -/

/-- Token travel direction along a wire (`up` toward axioms, `down` toward conclusions). -/
inductive Dir : Type where
  -- Travelling upward toward top ports / axioms.
  | up
  -- Travelling downward toward bottom ports / cuts / conclusions.
  | down
  deriving DecidableEq, Repr

/-- Reverse a token travel direction. -/
def Dir.flip : Dir → Dir
  | .up => .down
  | .down => .up

/-- `Dir.flip` is an involution. -/
@[simp] theorem Dir.flip_flip (d : Dir) : d.flip.flip = d := by
  cases d <;> rfl

/-- Multiplicative stack tag distinguishing tensor and par left/right branch tokens. -/
inductive MTag : Type where
  -- Left premise branch of a tensor node.
  | tensorL
  -- Right premise branch of a tensor node.
  | tensorR
  -- Left premise branch of a par node.
  | parL
  -- Right premise branch of a par node.
  | parR
  deriving DecidableEq, Repr

/-- Token configuration of the Danos–Regnier Interaction Abstract Machine (`IAM`) on `N`:
wire location, travel direction, multiplicative stack, and exponential contraction tag stack. -/
structure Token (N : ProofNet) : Type where
  -- Current wire index.
  wire : Fin N.numWires
  -- Current travel direction (`up` or `down`).
  dir : Dir
  -- Multiplicative stack for tensor/par traversal.
  mStack : List MTag
  -- Exponential stack for contraction branch tags.
  eStack : List Bool
  deriving DecidableEq, Repr

/-- Reverse token travel direction while preserving wire and stacks. -/
def flipDir {N : ProofNet} (t : Token N) : Token N :=
  { t with dir := t.dir.flip }

/-- `flipDir` is an involution on `Token N`. -/
@[simp] theorem flipDir_flipDir {N : ProofNet} (t : Token N) : flipDir (flipDir t) = t := by
  cases t with
  | mk w d ms es =>
    dsimp only [flipDir]
    cases d <;> rfl

/-- Single transition step of the Danos–Regnier Interaction Abstract Machine (`IAM`). -/
def iamStep (N : ProofNet) (t : Token N) : Option (Token N) :=
  match t.dir with
  | .up =>
    match N.topEnd t.wire with
    | .freeTop => none
    | .axMate w' => some ⟨w', .down, t.mStack, t.eStack⟩
    | .tensorOut wL wR =>
      match t.mStack with
      | .tensorL :: ms => some ⟨wL, .up, ms, t.eStack⟩
      | .tensorR :: ms => some ⟨wR, .up, ms, t.eStack⟩
      | _ => none
    | .parOut wL wR =>
      match t.mStack with
      | .parL :: ms => some ⟨wL, .up, ms, t.eStack⟩
      | .parR :: ms => some ⟨wR, .up, ms, t.eStack⟩
      | _ => none
    | .contrOut wL wR =>
      match t.eStack with
      | false :: es => some ⟨wL, .up, t.mStack, es⟩
      | true :: es => some ⟨wR, .up, t.mStack, es⟩
      | [] => none
    | .boxOut wIn => some ⟨wIn, .up, t.mStack, t.eStack⟩
  | .down =>
    match N.botEnd t.wire with
    | .freeBot => none
    | .cutMate w' => some ⟨w', .up, t.mStack, t.eStack⟩
    | .tensorLeft wOut => some ⟨wOut, .down, .tensorL :: t.mStack, t.eStack⟩
    | .tensorRight wOut => some ⟨wOut, .down, .tensorR :: t.mStack, t.eStack⟩
    | .parLeft wOut => some ⟨wOut, .down, .parL :: t.mStack, t.eStack⟩
    | .parRight wOut => some ⟨wOut, .down, .parR :: t.mStack, t.eStack⟩
    | .contrLeft wOut => some ⟨wOut, .down, t.mStack, false :: t.eStack⟩
    | .contrRight wOut => some ⟨wOut, .down, t.mStack, true :: t.eStack⟩
    | .boxIn wOut => some ⟨wOut, .down, t.mStack, t.eStack⟩

/-- Reverse `IAM` step obtained by reversing orientation, stepping forward, and flipping back. -/
def iamStepRev (N : ProofNet) (t : Token N) : Option (Token N) :=
  (iamStep N (flipDir t)).map flipDir

/-- **Danos–Regnier Orientation Symmetry (`iamStep_involutive_under_flip`):**
For every well-formed proof net `N`, `iamStep` commutes with reversing token orientation:
`iamStep N t = some t' → iamStep N (flipDir t') = some (flipDir t)`. -/
theorem iamStep_involutive_under_flip (N : ProofNet) (hN : N.WellFormed)
    {t t' : Token N} (h : iamStep N t = some t') :
    iamStep N (flipDir t') = some (flipDir t) := by
  rcases t with ⟨w, d, ms, es⟩
  cases d with
  | up =>
    dsimp only [iamStep] at h
    cases htop : N.topEnd w with
    | freeTop => rw [htop] at h; cases h
    | axMate w' =>
      rw [htop] at h; cases h
      dsimp only [flipDir, Dir.flip, iamStep]
      rw [hN.ax_symm w w' htop]
    | tensorOut wL wR =>
      rw [htop] at h
      obtain ⟨hL, hR⟩ := hN.tensor_top w wL wR htop
      cases ms with
      | nil => cases h
      | cons m ms' =>
        cases m with
        | tensorL =>
          cases h; dsimp only [flipDir, Dir.flip, iamStep]; rw [hL]
        | tensorR =>
          cases h; dsimp only [flipDir, Dir.flip, iamStep]; rw [hR]
        | parL => cases h
        | parR => cases h
    | parOut wL wR =>
      rw [htop] at h
      obtain ⟨hL, hR⟩ := hN.par_top w wL wR htop
      cases ms with
      | nil => cases h
      | cons m ms' =>
        cases m with
        | tensorL => cases h
        | tensorR => cases h
        | parL =>
          cases h; dsimp only [flipDir, Dir.flip, iamStep]; rw [hL]
        | parR =>
          cases h; dsimp only [flipDir, Dir.flip, iamStep]; rw [hR]
    | contrOut wL wR =>
      rw [htop] at h
      obtain ⟨hL, hR⟩ := hN.contr_top w wL wR htop
      cases es with
      | nil => cases h
      | cons b es' =>
        cases b with
        | false =>
          cases h; dsimp only [flipDir, Dir.flip, iamStep]; rw [hL]
        | true =>
          cases h; dsimp only [flipDir, Dir.flip, iamStep]; rw [hR]
    | boxOut wIn =>
      rw [htop] at h; cases h
      dsimp only [flipDir, Dir.flip, iamStep]
      rw [hN.box_top w wIn htop]
  | down =>
    dsimp only [iamStep] at h
    cases hbot : N.botEnd w with
    | freeBot => rw [hbot] at h; cases h
    | cutMate w' =>
      rw [hbot] at h; cases h
      dsimp only [flipDir, Dir.flip, iamStep]
      rw [hN.cut_symm w w' hbot]
    | tensorLeft wOut =>
      rw [hbot] at h; cases h
      obtain ⟨wR, htop⟩ := hN.tensor_botL w wOut hbot
      dsimp only [flipDir, Dir.flip, iamStep]
      rw [htop]
    | tensorRight wOut =>
      rw [hbot] at h; cases h
      obtain ⟨wL, htop⟩ := hN.tensor_botR w wOut hbot
      dsimp only [flipDir, Dir.flip, iamStep]
      rw [htop]
    | parLeft wOut =>
      rw [hbot] at h; cases h
      obtain ⟨wR, htop⟩ := hN.par_botL w wOut hbot
      dsimp only [flipDir, Dir.flip, iamStep]
      rw [htop]
    | parRight wOut =>
      rw [hbot] at h; cases h
      obtain ⟨wL, htop⟩ := hN.par_botR w wOut hbot
      dsimp only [flipDir, Dir.flip, iamStep]
      rw [htop]
    | contrLeft wOut =>
      rw [hbot] at h; cases h
      obtain ⟨wR, htop⟩ := hN.contr_botL w wOut hbot
      dsimp only [flipDir, Dir.flip, iamStep]
      rw [htop]
    | contrRight wOut =>
      rw [hbot] at h; cases h
      obtain ⟨wL, htop⟩ := hN.contr_botR w wOut hbot
      dsimp only [flipDir, Dir.flip, iamStep]
      rw [htop]
    | boxIn wOut =>
      rw [hbot] at h; cases h
      dsimp only [flipDir, Dir.flip, iamStep]
      rw [hN.box_bot w wOut hbot]

/-- Exact left-inverse law for single-step `IAM` transitions: `iamStep N t = some t' →
iamStepRev N t' = some t`. -/
theorem iamStepRev_iamStep (N : ProofNet) (hN : N.WellFormed)
    {t t' : Token N} (h : iamStep N t = some t') :
    iamStepRev N t' = some t := by
  dsimp only [iamStepRev]
  rw [iamStep_involutive_under_flip N hN h]
  simp

/-- Exact right-inverse law for single-step `IAM` transitions: `iamStepRev N t' = some t →
iamStep N t = some t'`. -/
theorem iamStep_iamStepRev (N : ProofNet) (hN : N.WellFormed)
    {t t' : Token N} (h : iamStepRev N t' = some t) :
    iamStep N t = some t' := by
  dsimp only [iamStepRev] at h
  cases hs : iamStep N (flipDir t') with
  | none => rw [hs] at h; cases h
  | some u =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hinv := iamStep_involutive_under_flip N hN hs
    rw [h] at hinv
    simpa using hinv

/-- Every well-formed `ProofNet` has injective `IAM` forward transitions (`iamStep_injective`). -/
theorem iamStep_injective (N : ProofNet) (hN : N.WellFormed)
    {t₁ t₂ t' : Token N} (h₁ : iamStep N t₁ = some t') (h₂ : iamStep N t₂ = some t') :
    t₁ = t₂ := by
  have r1 := iamStepRev_iamStep N hN h₁
  have r2 := iamStepRev_iamStep N hN h₂
  rw [r1] at r2
  exact Option.some.inj r2

/-- Run `k` forward `iamStep` transitions starting from `t`. -/
def iamRun (N : ProofNet) : Nat → Token N → Option (Token N)
  | 0, t => some t
  | k + 1, t => (iamStep N t).bind (iamRun N k)

/-- Run `k` reverse `iamStepRev` transitions starting from `t`. -/
def iamRunRev (N : ProofNet) : Nat → Token N → Option (Token N)
  | 0, t => some t
  | k + 1, t => (iamRunRev N k t).bind (iamStepRev N)

/-- **Multi-Step Excursion Reversibility (`iamRunRev_iamRun`):**
Running `k` forward `iamStep` transitions followed by `k` reverse `iamStepRev` transitions restores
the exact initial token state `t₀`. -/
theorem iamRunRev_iamRun (N : ProofNet) (hN : N.WellFormed) :
    ∀ (k : Nat) (t₀ tₖ : Token N),
      iamRun N k t₀ = some tₖ → iamRunRev N k tₖ = some t₀
  | 0, t₀, tₖ, h => by
    simp only [iamRun, Option.some.injEq] at h
    subst h; rfl
  | k + 1, t₀, tₖ, h => by
    dsimp only [iamRun] at h
    cases h1 : iamStep N t₀ with
    | none => rw [h1] at h; cases h
    | some t₁ =>
      rw [h1, Option.bind_some] at h
      have ih := iamRunRev_iamRun N hN k t₁ tₖ h
      dsimp only [iamRunRev]
      rw [ih, Option.bind_some]
      exact iamStepRev_iamStep N hN h1

/-- Multi-step reverse excursion followed by forward excursion (`iamRun_iamRunRev`). -/
theorem iamRun_iamRunRev (N : ProofNet) (hN : N.WellFormed) :
    ∀ (k : Nat) (t₀ tₖ : Token N),
      iamRunRev N k tₖ = some t₀ → iamRun N k t₀ = some tₖ
  | 0, t₀, tₖ, h => by
    simp only [iamRunRev, Option.some.injEq] at h
    subst h; rfl
  | k + 1, t₀, tₖ, h => by
    dsimp only [iamRunRev] at h
    cases hprev : iamRunRev N k tₖ with
    | none => rw [hprev] at h; cases h
    | some t₁ =>
      rw [hprev, Option.bind_some] at h
      have hstep := iamStep_iamStepRev N hN h
      dsimp only [iamRun]
      rw [hstep, Option.bind_some]
      exact iamRun_iamRunRev N hN k t₁ tₖ hprev

/-- Embed the `IAM` transition function of a well-formed `ProofNet` into `PInj (Token N)
(Token N)`. -/
def iamPInj (N : ProofNet) (hN : N.WellFormed) : PInj (Token N) (Token N) where
  toFun := iamStep N
  invFun := iamStepRev N
  left_inv _ _ h := iamStepRev_iamStep N hN h
  right_inv _ _ h := iamStep_iamStepRev N hN h

/-- **Port Partial Involution (`iamGraphInvolution`):**
Composing `iamStep N` with `flipDir` turns any well-formed proof net into a genuine
`PartialInvolution (Token N)` in the sense of `PNP.GoIPartialInvolutionTraceCore`. -/
def iamGraphInvolution (N : ProofNet) (hN : N.WellFormed) : PartialInvolution (Token N) :=
  PartialInvolution.mkOfSymm (fun t => (iamStep N t).map flipDir) (by
    intro a b h
    cases ha : iamStep N a with
    | none => rw [ha] at h; cases h
    | some t' =>
      rw [ha] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rw [iamStep_involutive_under_flip N hN ha]
      simp)

/-- Concrete 4-wire cut-elimination proof-net witness (`w0` tensor `w1` into `w2` cut with `w3`,
where `w0` and `w1` are linked by an axiom). -/
def cutElim4WireNet : ProofNet where
  numWires := 4
  topEnd
    | ⟨0, _⟩ => .axMate ⟨1, by decide⟩
    | ⟨1, _⟩ => .axMate ⟨0, by decide⟩
    | ⟨2, _⟩ => .tensorOut ⟨0, by decide⟩ ⟨1, by decide⟩
    | ⟨3, _⟩ => .freeTop
  botEnd
    | ⟨0, _⟩ => .tensorLeft ⟨2, by decide⟩
    | ⟨1, _⟩ => .tensorRight ⟨2, by decide⟩
    | ⟨2, _⟩ => .cutMate ⟨3, by decide⟩
    | ⟨3, _⟩ => .cutMate ⟨2, by decide⟩

/-- `cutElim4WireNet` satisfies `ProofNet.WellFormed`. -/
theorem cutElim4WireNet_wellFormed : cutElim4WireNet.WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Concrete 5-step `IAM` excursion on `cutElim4WireNet` reaching `w3` (up) and returning to
`w3` (down) via `iamRunRev`, verified constructively by `decide`. -/
theorem cutElim4WireNet_excursion_decide :
    let t0 : Token cutElim4WireNet := ⟨⟨3, by decide⟩, .down, [.tensorL], []⟩
    let tk : Token cutElim4WireNet := ⟨⟨3, by decide⟩, .up, [.tensorR], []⟩
    iamRun cutElim4WireNet 5 t0 = some tk ∧
    iamRunRev cutElim4WireNet 5 tk = some t0 := by
  decide

/-! ## Section 3: Clean-Tape Catalytic Register Restoration & `BCKLS14` Bridge -/

/-- State of a paired reversible `IAM` token and clean/catalytic register bank `ρ → R`. -/
structure CatalyticIAMState (N : ProofNet) (R : Type _) (ρ : Type _) : Type _ where
  -- Current `IAM` token state.
  token : Token N
  -- Register bank over ring `R`.
  regs : ρ → R

/-- Execute a compute-accumulate-uncompute catalytic `IAM` excursion:
1. Run `k` forward `iamStep` transitions (`t₀ ↦ tₖ`),
2. Add `readout tₖ` to target register `r`, leaving every `j ≠ r` untouched,
3. Run `k` reverse `iamStepRev` transitions (`tₖ ↦ t₀`). -/
def catalyticIAMExcursion {N : ProofNet} {R ι ρ : Type _} [DecidableEq ρ] [Ring R]
    (k : Nat) (r : ρ) (readout : Token N → (ι → R) → R) (x : ι → R)
    (st : CatalyticIAMState N R ρ) : Option (CatalyticIAMState N R ρ) :=
  match iamRun N k st.token with
  | none => none
  | some tk =>
    let regs' := Function.update st.regs r (st.regs r + readout tk x)
    match iamRunRev N k tk with
    | none => none
    | some t0' => some ⟨t0', regs'⟩

/-- **Clean-Tape Catalytic `IAM` Restoration (`catalytic_iam_excursion_restores`):**
Whenever a `k`-step `IAM` excursion terminates at `tₖ`, `catalyticIAMExcursion` outputs the exact
initial token `t₀`, adds `readout tₖ x` to clean target register `r`, and leaves every catalytic
register `j ≠ r` completely unchanged. -/
theorem catalytic_iam_excursion_restores {N : ProofNet} (hN : N.WellFormed)
    {R ι ρ : Type _} [DecidableEq ρ] [Ring R]
    (k : Nat) (r : ρ) (readout : Token N → (ι → R) → R) (x : ι → R)
    (st : CatalyticIAMState N R ρ) {tk : Token N} (htk : iamRun N k st.token = some tk) :
    catalyticIAMExcursion k r readout x st =
      some ⟨st.token, Function.update st.regs r (st.regs r + readout tk x)⟩ := by
  dsimp only [catalyticIAMExcursion]
  rw [htk]
  dsimp only
  rw [iamRunRev_iamRun N hN k st.token tk htk]

/-- Compile a linear GoI input-wire path `List (ι × R)` into a `BCKLS14.Prog R ι ρ` that
accumulates the weighted path sum into register `t`. -/
def compileLinearPathProg {R ι ρ : Type _} (t : ρ) (path : List (ι × R)) : Prog R ι ρ :=
  path.map fun entry => Instr.addInput t entry.1 entry.2

/-- Exact value accumulated by a linear GoI wire path on input `x`. -/
def evalLinearPath {R ι : Type _} [Ring R] (path : List (ι × R)) (x : ι → R) : R :=
  (path.map fun entry => entry.2 * x entry.1).sum

/-- `compileLinearPathProg` transparently computes `evalLinearPath` into `t` without disturbing
any other register. -/
theorem compileLinearPathProg_computesInto {R ι ρ : Type _} [DecidableEq ρ] [Ring R]
    (t : ρ) (path : List (ι × R)) :
    ComputesInto (compileLinearPathProg (R := R) t path) t (evalLinearPath path) := by
  induction path with
  | nil =>
    intro x τ
    simp [compileLinearPathProg, evalLinearPath]
  | cons hd tl ih =>
    dsimp only [compileLinearPathProg]
    have hhd : ComputesInto ([Instr.addInput t hd.1 hd.2] : Prog R ι ρ) t
        (fun x => hd.2 * x hd.1) := computesInto_addInput t hd.1 hd.2
    have hcomb := ComputesInto.append hhd ih
    intro x τ
    have hx := hcomb x τ
    simpa [compileLinearPathProg, evalLinearPath] using hx

/-- **Reversible `IAM` Excursion & `BCKLS14` Cleanup Bridge (`wirePath_bckls14_cleanup_bridge`):**
Connects Danos–Regnier reversible `IAM` excursions directly with `BCKLS14TransparentRegisterCore`:
1. Every `k`-step `IAM` excursion and its reverse `iamRunRev` cancel identically on `Token N`
   (`iamRunRev_iamRun`).
2. Every `BCKLS14.Prog` and its syntactic reverse `Prog.inv` cancel identically on every catalytic
   register bank `τ : ρ → R` (`exec_inv_exec`).
3. Combining two linear GoI path programs `P_A`, `P_B` (into registers `a`, `b`) with `cleanup`
   and `compress` yields a clean transparent program computing `c · evalLinearPath pA ·
   evalLinearPath pB` into `r` while restoring every catalytic register `j ≠ r`. -/
theorem wirePath_bckls14_cleanup_bridge {N : ProofNet} (hN : N.WellFormed)
    {R ι ρ : Type _} [DecidableEq ρ] [Ring R]
    (pA pB : List (ι × R)) {t a b r : ρ}
    (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b) (hrt : r ≠ t)
    (c : R) :
    (∀ (k : Nat) (t₀ tₖ : Token N), iamRun N k t₀ = some tₖ → iamRunRev N k tₖ = some t₀) ∧
    (∀ (P : Prog R ι ρ) (x : ι → R) (τ : ρ → R), exec (Prog.inv P) x (exec P x τ) = τ) ∧
    ComputesInto
      (cleanup (compress (compileLinearPathProg a pA) (compileLinearPathProg b pB)
        t a b hta htb c) t r hrt)
      r (fun x => c * evalLinearPath pA x * evalLinearPath pB x) := by
  refine ⟨fun k t₀ tₖ h => iamRunRev_iamRun N hN k t₀ tₖ h,
    fun P x τ => exec_inv_exec P x τ, ?_⟩
  have hA := compileLinearPathProg_computesInto (R := R) a pA
  have hB := compileLinearPathProg_computesInto (R := R) b pB
  have hComp : ComputesInto
      (compress (compileLinearPathProg a pA) (compileLinearPathProg b pB) t a b hta htb c)
      t (fun x => c * evalLinearPath pA x * evalLinearPath pB x) :=
    transparent_mul_compress hta htb hab c hA hB
  have hav : Avoids
      (compress (compileLinearPathProg a pA) (compileLinearPathProg b pB) t a b hta htb c) r := by
    refine hComp.avoids (fun x => ?_)
    simp [Ne.symm hrt]
  exact computesInto_cleanup hrt (fun x τ => (computesInto_iff _ _ _).mp hComp x τ |>.1) hav

end PNP.DanosRegnierReversibleIAMCore