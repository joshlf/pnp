/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Karpinski–Verbeek (1987) Probabilistic Space-Bounded Machine Core and Coin-Cascade Engine

This module provides the concrete two-way space-bounded Turing machine models, exact pure-`ℚ`
probabilistic transition semantics, complexity classes, and randomness-driven coin-cascade
verification engine underlying our formalization of Marek Karpinski and Rutger Verbeek (1987),
*"On the Monte Carlo space constructible functions and separation results for probabilistic
complexity classes"*, *Information and Computation* **75**(2):178–189, November 1987
(`doi:10.1016/0890-5401(87)90057-5`).

## Main Contents

1. **Concrete Two-Way Space-Bounded Machines (`Section 1`):**
   - Read-only two-way input tape with endmarkers (`TapeEndSym`, `readInput`, `moveInput`) and
     bounded worktape (`moveWork`, `Config`, `InternalCfg`) with exact `Fintype` cardinality
     `|Q| · (S + 1) · |Γ|^{S + 1}`.
   - Deterministic (`DSpaceTM`), nondeterministic (`NSpaceTM`), and fair-coin probabilistic
     (`PSpaceTM`) two-way space-bounded Turing machines.
   - Executable pure-`ℚ` finite-horizon acceptance and rejection probabilities (`probInSteps`,
     `rejInSteps`), monotonicity, conservation, exact support correspondence with `NSpaceTM`
     reachability (`probInSteps_pos_iff_reachesAccept`), superharmonic upper-bound invariance
     (`probInSteps_le_of_superharmonic`), and monotone sub-recurrence restart-loop limits
     (`restart_loop_bounds`).
2. **Space-Bounded Complexity Classes (`Section 2`):**
   - `InDSPACE`, `InNSPACE`, `InBPSPACEWith`, `InMonteCarloSpace`, `InZPSPACE`, `InRSPACE`,
     and `InUnboundedProbSpace`, together with clean structural inclusions
     `DSPACE ⊆ ZPSPACE ⊆ RSPACE ⊆ NSPACE` and `ZPSPACE ⊆ MC-SPACE ⊆ PP-SPACE`.
3. **Randomness-Driven Ruler, All-Pairs Coin Competition, and Majority Amplification (`Section 3`):**
   - Exact pure-`ℚ` geometric coin-cascade weights (`base32WeightA`, `base32WeightB`, `pairProb`,
     `diffProb`, `sameProb`), universal `(2p - 1)² ≥ 0` dominance (`diffProb_le_sameProb`),
     sharp `31 : 2` mismatch separation (`mismatch_ratio_31_2`), and arbitrary-length multi-pair
     product competition (`allPairsHaltAccProb`: exact `4/5` when all pairs match vs. `≤ 8/39`
     when any single pair mismatches, completely independent of the number of pairs).
   - Pure-`ℚ` 3-trial majority amplification (`maj3Prob`) and small-prime / smallest-non-divisor
     arithmetical witnesses (`smallestNonDivisor`, `lcmUpTo`).
4. **Concrete `O(1)`-Space Monte Carlo Machine for `L_KV` (`Section 4`):**
   - Explicit non-regular witness language `kvWitnessLang` (`{0^a 1^b 0^c | a = b ∧ b ≥ 1}`) and
     concrete zero-worktape (`S = 0`) probabilistic machine `kvPairCheckerTM` deciding
     `kvWitnessLang` with exact acceptance probability `4/5 ≥ 3/4` on YES inputs, `≤ 8/39 < 1/4`
     on NO inputs, and halting probability `1` (`kvWitnessLang_in_mc_const_space`).
-/

set_option autoImplicit false

namespace PNP.KV87ProbSpaceAndConstructibilityCore

open scoped BigOperators

/-! ## Section 1: Concrete Two-Way Space-Bounded Turing Machine Models -/

/-- Binary input word (`List Bool`). -/
abbrev Word := List Bool

/-- Input tape symbols including left (`⊢`) and right (`⊣`) endmarkers. -/
inductive TapeEndSym : Type
  -- Left endmarker `⊢` at position `0`.
  | leftEnd
  -- Input bit `b` at position `i + 1` for `i < x.length`.
  | sym (b : Bool)
  -- Right endmarker `⊣` at position `x.length + 1`.
  | rightEnd
  deriving DecidableEq, Repr

/-- Head movement direction on either the input tape or the worktape. -/
inductive Dir : Type
  -- Move one cell left (clamped at `0`).
  | left
  -- Stay on the current cell.
  | stay
  -- Move one cell right (clamped at the right boundary).
  | right
  deriving DecidableEq, Repr

/-- Reads the symbol at position `pos` on the input tape for word `x` (with endmarkers). -/
def readInput (x : Word) : Nat → TapeEndSym
  | 0 => .leftEnd
  | i + 1 =>
    match x[i]? with
    | some b => .sym b
    | none => .rightEnd

/-- Moves a head inside `Fin (n + 1)` by one step according to `d`, clamping at the boundaries. -/
def moveFin (n : Nat) (p : Fin (n + 1)) (d : Dir) : Fin (n + 1) :=
  match d with
  | .left => ⟨p.val - 1, by omega⟩
  | .stay => p
  | .right => if h : p.val + 1 ≤ n then ⟨p.val + 1, by omega⟩ else p

/-- Moves the input head on a word of length `n` (positions `0 .. n + 1`). -/
abbrev moveInput (n : Nat) (p : Fin (n + 2)) (d : Dir) : Fin (n + 2) :=
  moveFin (n + 1) p d

/-- Moves the worktape head inside a worktape of `S + 1` cells (`0 .. S`). -/
abbrev moveWork (S : Nat) (p : Fin (S + 1)) (d : Dir) : Fin (S + 1) :=
  moveFin S p d

/-- Moving by `Dir` changes the numeric position by at most `1`. -/
theorem moveFin_dist_le_one (n : Nat) (p : Fin (n + 1)) (d : Dir) :
    (moveFin n p d).val ≤ p.val + 1 ∧ p.val ≤ (moveFin n p d).val + 1 := by
  cases d with
  | left => simp [moveFin]; omega
  | stay => simp [moveFin]
  | right =>
    simp only [moveFin]
    split_ifs
    · simp; omega
    · simp

/-- Internal configuration of a space-bounded machine using `S + 1` worktape cells (excluding the
input head position). -/
structure InternalCfg (Q Γ : Type) (S : Nat) where
  -- Finite control state.
  q : Q
  -- Worktape head position in `0 .. S`.
  wpos : Fin (S + 1)
  -- Worktape cell contents on `0 .. S`.
  wtape : Fin (S + 1) → Γ
  deriving DecidableEq

/-- Equivalence between `InternalCfg Q Γ S` and the explicit product type. -/
def internalCfgEquiv (Q Γ : Type) (S : Nat) :
    InternalCfg Q Γ S ≃ Q × Fin (S + 1) × (Fin (S + 1) → Γ) where
  toFun c := (c.q, c.wpos, c.wtape)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv c := by cases c; rfl
  right_inv t := by rcases t with ⟨q, w, t⟩; rfl

/-- `Fintype` instance for `InternalCfg Q Γ S`. -/
instance instFintypeInternalCfg {Q Γ : Type} [Fintype Q] [Fintype Γ] (S : Nat) :
    Fintype (InternalCfg Q Γ S) :=
  Fintype.ofEquiv _ (internalCfgEquiv Q Γ S).symm

/-- Exact cardinality of `InternalCfg Q Γ S`: `|Q| * (S + 1) * |Γ|^(S + 1)`. -/
theorem card_internalCfg (Q Γ : Type) [Fintype Q] [Fintype Γ] (S : Nat) :
    Fintype.card (InternalCfg Q Γ S) = Fintype.card Q * (S + 1) * Fintype.card Γ ^ (S + 1) := by
  rw [Fintype.card_congr (internalCfgEquiv Q Γ S)]
  simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]

/-- Full machine configuration on input `x` with `S + 1` worktape cells. -/
structure Config (Q Γ : Type) (x : Word) (S : Nat) where
  -- Finite control state.
  q : Q
  -- Input head position (`0` = `⊢`, `1..|x|` = input bits, `|x|+1` = `⊣`).
  pos : Fin (x.length + 2)
  -- Worktape head position (`0 .. S`).
  wpos : Fin (S + 1)
  -- Worktape contents (`0 .. S`).
  wtape : Fin (S + 1) → Γ
  deriving DecidableEq

/-- Projects a full configuration to its internal (input-position-independent) configuration. -/
def Config.toInternal {Q Γ : Type} {x : Word} {S : Nat} (c : Config Q Γ x S) :
    InternalCfg Q Γ S :=
  ⟨c.q, c.wpos, c.wtape⟩

/-- Combines an internal configuration and an input head position into a full configuration. -/
def Config.ofInternal {Q Γ : Type} {x : Word} {S : Nat}
    (ic : InternalCfg Q Γ S) (pos : Fin (x.length + 2)) : Config Q Γ x S :=
  ⟨ic.q, pos, ic.wpos, ic.wtape⟩

/-- Equivalence between `Config Q Γ x S` and `InternalCfg Q Γ S × Fin (x.length + 2)`. -/
def configEquiv (Q Γ : Type) (x : Word) (S : Nat) :
    Config Q Γ x S ≃ InternalCfg Q Γ S × Fin (x.length + 2) where
  toFun c := (c.toInternal, c.pos)
  invFun p := Config.ofInternal p.1 p.2
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨⟨q, w, t⟩, pos⟩; rfl

/-- `Fintype` instance for `Config Q Γ x S`. -/
instance instFintypeConfig {Q Γ : Type} [Fintype Q] [Fintype Γ] (x : Word) (S : Nat) :
    Fintype (Config Q Γ x S) :=
  Fintype.ofEquiv _ (configEquiv Q Γ x S).symm

/-- Exact cardinality of `Config Q Γ x S`. -/
theorem card_config (Q Γ : Type) [Fintype Q] [Fintype Γ] (x : Word) (S : Nat) :
    Fintype.card (Config Q Γ x S) =
      Fintype.card Q * (S + 1) * Fintype.card Γ ^ (S + 1) * (x.length + 2) := by
  rw [Fintype.card_congr (configEquiv Q Γ x S), Fintype.card_prod, card_internalCfg,
    Fintype.card_fin]

/-- Updates a single worktape cell `idx` to symbol `g`. -/
def updateTape {Γ : Type} {S : Nat} (t : Fin (S + 1) → Γ) (idx : Fin (S + 1)) (g : Γ) :
    Fin (S + 1) → Γ :=
  fun i => if i = idx then g else t i

/-- Applies a raw transition outcome `(q', g', dIn, dW)` to configuration `c`. -/
def applyTransition {Q Γ : Type} {x : Word} {S : Nat} (c : Config Q Γ x S)
    (out : Q × Γ × Dir × Dir) : Config Q Γ x S :=
  ⟨out.1, moveInput x.length c.pos out.2.2.1, moveWork S c.wpos out.2.2.2,
    updateTape c.wtape c.wpos out.2.1⟩

/-- Concrete two-way deterministic space-bounded Turing machine. -/
structure DSpaceTM (Q Γ : Type) where
  -- Initial control state.
  start : Q
  -- Accepting halting state.
  accept : Q
  -- Rejecting halting state.
  reject : Q
  -- Accepting and rejecting states are distinct.
  accept_ne_reject : accept ≠ reject
  -- Blank worktape symbol.
  blank : Γ
  -- Deterministic transition table `(q, inputSym, workSym) ↦ (q', writeSym, inDir, workDir)`.
  step : Q → TapeEndSym → Γ → (Q × Γ × Dir × Dir)

/-- Initial configuration of a deterministic space-bounded TM on input `x` with space `S`. -/
def DSpaceTM.initCfg {Q Γ : Type} (M : DSpaceTM Q Γ) (x : Word) (S : Nat) :
    Config Q Γ x S :=
  ⟨M.start, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, fun _ => M.blank⟩

/-- Single configuration step of a `DSpaceTM` (halting states are absorbing). -/
def DSpaceTM.stepCfg {Q Γ : Type} [DecidableEq Q] (M : DSpaceTM Q Γ) {x : Word} {S : Nat}
    (c : Config Q Γ x S) : Config Q Γ x S :=
  if c.q = M.accept ∨ c.q = M.reject then c
  else applyTransition c (M.step c.q (readInput x c.pos.val) (c.wtape c.wpos))

/-- Runs `M` for `t` steps from configuration `c`. -/
def DSpaceTM.runFrom {Q Γ : Type} [DecidableEq Q] (M : DSpaceTM Q Γ) {x : Word} {S : Nat} :
    Nat → Config Q Γ x S → Config Q Γ x S
  | 0, c => c
  | t + 1, c => M.runFrom t (M.stepCfg c)

/-- Additive composition of `DSpaceTM.runFrom`. -/
theorem DSpaceTM.runFrom_add {Q Γ : Type} [DecidableEq Q] (M : DSpaceTM Q Γ)
    {x : Word} {S : Nat} (t₁ t₂ : Nat) (c : Config Q Γ x S) :
    M.runFrom (t₁ + t₂) c = M.runFrom t₂ (M.runFrom t₁ c) := by
  induction t₁ generalizing c with
  | zero => simp [DSpaceTM.runFrom]
  | succ t₁ ih =>
    rw [Nat.succ_add]
    exact ih (M.stepCfg c)

/-- Once in `accept`, `DSpaceTM.runFrom` stays in `accept`. -/
theorem DSpaceTM.runFrom_accept {Q Γ : Type} [DecidableEq Q] (M : DSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) (c : Config Q Γ x S) (hq : c.q = M.accept) :
    (M.runFrom t c).q = M.accept := by
  induction t generalizing c with
  | zero => exact hq
  | succ t ih =>
    simp only [DSpaceTM.runFrom, DSpaceTM.stepCfg, hq, true_or, ↓reduceIte]
    exact ih c hq

/-- Once in `reject`, `DSpaceTM.runFrom` stays in `reject`. -/
theorem DSpaceTM.runFrom_reject {Q Γ : Type} [DecidableEq Q] (M : DSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) (c : Config Q Γ x S) (hq : c.q = M.reject) :
    (M.runFrom t c).q = M.reject := by
  induction t generalizing c with
  | zero => exact hq
  | succ t ih =>
    simp only [DSpaceTM.runFrom, DSpaceTM.stepCfg, hq, or_true, ↓reduceIte]
    exact ih c hq

/-- Deterministic acceptance of `x` in space `S`. -/
def DSpaceTM.Accepts {Q Γ : Type} [DecidableEq Q] (M : DSpaceTM Q Γ) (S : Nat) (x : Word) :
    Prop :=
  ∃ t : Nat, (M.runFrom t (M.initCfg x S)).q = M.accept

/-- Deterministic rejection of `x` in space `S`. -/
def DSpaceTM.Rejects {Q Γ : Type} [DecidableEq Q] (M : DSpaceTM Q Γ) (S : Nat) (x : Word) :
    Prop :=
  ∃ t : Nat, (M.runFrom t (M.initCfg x S)).q = M.reject

/-- Deterministic decision of `L` at space bound `s`: halts on every input with the right verdict. -/
def DSpaceTM.Decides {Q Γ : Type} [DecidableEq Q] (M : DSpaceTM Q Γ) (s : Nat → Nat)
    (L : Word → Bool) : Prop :=
  ∀ x : Word,
    (L x = true → M.Accepts (s x.length) x) ∧
    (L x = false → M.Rejects (s x.length) x)

/-- Concrete two-way nondeterministic space-bounded Turing machine. -/
structure NSpaceTM (Q Γ : Type) where
  -- Initial control state.
  start : Q
  -- Accepting halting state.
  accept : Q
  -- Rejecting halting state.
  reject : Q
  -- Accepting and rejecting states are distinct.
  accept_ne_reject : accept ≠ reject
  -- Blank worktape symbol.
  blank : Γ
  -- Finite list of nondeterministic transition choices.
  step : Q → TapeEndSym → Γ → List (Q × Γ × Dir × Dir)

/-- Initial configuration of an `NSpaceTM` on input `x` with space `S`. -/
def NSpaceTM.initCfg {Q Γ : Type} (M : NSpaceTM Q Γ) (x : Word) (S : Nat) :
    Config Q Γ x S :=
  ⟨M.start, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, fun _ => M.blank⟩

/-- Single nondeterministic step relation (halting states do not step further). -/
def NSpaceTM.StepRel {Q Γ : Type} (M : NSpaceTM Q Γ) {x : Word} {S : Nat}
    (c c' : Config Q Γ x S) : Prop :=
  c.q ≠ M.accept ∧ c.q ≠ M.reject ∧
    ∃ out ∈ M.step c.q (readInput x c.pos.val) (c.wtape c.wpos),
      c' = applyTransition c out

/-- Nondeterministic reachability in at most `t` steps. -/
inductive NSpaceTM.ReachesIn {Q Γ : Type} (M : NSpaceTM Q Γ) {x : Word} {S : Nat} :
    Nat → Config Q Γ x S → Config Q Γ x S → Prop
  | refl (t : Nat) (c : Config Q Γ x S) : M.ReachesIn t c c
  | step {t : Nat} {c c₁ c₂ : Config Q Γ x S} :
      M.StepRel c c₁ → M.ReachesIn t c₁ c₂ → M.ReachesIn (t + 1) c c₂

/-- Monotonicity of `NSpaceTM.ReachesIn` in the step budget. -/
theorem NSpaceTM.reachesIn_mono {Q Γ : Type} (M : NSpaceTM Q Γ) {x : Word} {S : Nat}
    {t₁ t₂ : Nat} {c₁ c₂ : Config Q Γ x S} (h : M.ReachesIn t₁ c₁ c₂) (hle : t₁ ≤ t₂) :
    M.ReachesIn t₂ c₁ c₂ := by
  induction h generalizing t₂ with
  | refl _ c => exact .refl t₂ c
  | step hs _ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ => exact .step hs (ih (by omega))

/-- Transitivity of `NSpaceTM.ReachesIn` adding step budgets. -/
theorem NSpaceTM.reachesIn_trans {Q Γ : Type} (M : NSpaceTM Q Γ) {x : Word} {S : Nat}
    {t₁ t₂ : Nat} {c₁ c₂ c₃ : Config Q Γ x S}
    (h₁ : M.ReachesIn t₁ c₁ c₂) (h₂ : M.ReachesIn t₂ c₂ c₃) :
    M.ReachesIn (t₁ + t₂) c₁ c₃ := by
  induction h₁ with
  | refl t c => exact M.reachesIn_mono h₂ (Nat.le_add_left t₂ t)
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact .step hs (ih h₂)

/-- Nondeterministic acceptance of `x` in space `S`. -/
def NSpaceTM.Accepts {Q Γ : Type} (M : NSpaceTM Q Γ) (S : Nat) (x : Word) : Prop :=
  ∃ t : Nat, ∃ c : Config Q Γ x S, M.ReachesIn t (M.initCfg x S) c ∧ c.q = M.accept

/-- Embeds a deterministic machine as a single-branch nondeterministic machine. -/
def DSpaceTM.toNSpaceTM {Q Γ : Type} (M : DSpaceTM Q Γ) : NSpaceTM Q Γ where
  start := M.start
  accept := M.accept
  reject := M.reject
  accept_ne_reject := M.accept_ne_reject
  blank := M.blank
  step q a g := [M.step q a g]

/-- Helper: `DSpaceTM.runFrom` produces a valid `toNSpaceTM` reachability path. -/
theorem DSpaceTM.reachesIn_runFrom {Q Γ : Type} [DecidableEq Q] (M : DSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) (c : Config Q Γ x S) :
    M.toNSpaceTM.ReachesIn t c (M.runFrom t c) := by
  induction t generalizing c with
  | zero => exact .refl 0 c
  | succ t ih =>
    by_cases hhalt : c.q = M.accept ∨ c.q = M.reject
    · simp only [DSpaceTM.runFrom, DSpaceTM.stepCfg, hhalt, ↓reduceIte]
      exact M.toNSpaceTM.reachesIn_mono (ih c) (Nat.le_succ t)
    · push Not at hhalt
      simp only [DSpaceTM.runFrom, DSpaceTM.stepCfg, not_or.mpr hhalt, ↓reduceIte]
      exact .step ⟨hhalt.1, hhalt.2, _, List.mem_singleton_self _, rfl⟩ (ih _)

/-- Helper: any `toNSpaceTM` path from `c` stays on the deterministic `runFrom` trajectory. -/
theorem DSpaceTM.toNSpaceTM_reachesIn_eq {Q Γ : Type} [DecidableEq Q] (M : DSpaceTM Q Γ)
    {x : Word} {S : Nat} {t : Nat} {c₁ c₂ : Config Q Γ x S}
    (h : M.toNSpaceTM.ReachesIn t c₁ c₂) : ∃ k : Nat, k ≤ t ∧ M.runFrom k c₁ = c₂ := by
  induction h with
  | refl _ c => exact ⟨0, Nat.zero_le _, rfl⟩
  | @step t c c₁ c₂ hs _ ih =>
    rcases hs with ⟨h1, h2, out, hout, rfl⟩
    simp only [DSpaceTM.toNSpaceTM, List.mem_singleton] at hout
    subst hout
    rcases ih with ⟨k, hk, heq⟩
    refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
    have hnh : ¬(c.q = M.accept ∨ c.q = M.reject) := not_or.mpr ⟨h1, h2⟩
    simpa [DSpaceTM.runFrom, DSpaceTM.stepCfg, hnh] using heq

/-- Concrete two-way fair-coin probabilistic space-bounded Turing machine. -/
structure PSpaceTM (Q Γ : Type) where
  -- Initial control state.
  start : Q
  -- Accepting halting state.
  accept : Q
  -- Rejecting halting state.
  reject : Q
  -- Accepting and rejecting states are distinct.
  accept_ne_reject : accept ≠ reject
  -- Blank worktape symbol.
  blank : Γ
  -- Fair-coin transition table `(q, inputSym, workSym, coin) ↦ (q', writeSym, inDir, workDir)`.
  step : Q → TapeEndSym → Γ → Bool → (Q × Γ × Dir × Dir)

/-- Initial configuration of a `PSpaceTM` on input `x` with space `S`. -/
def PSpaceTM.initCfg {Q Γ : Type} (M : PSpaceTM Q Γ) (x : Word) (S : Nat) :
    Config Q Γ x S :=
  ⟨M.start, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, fun _ => M.blank⟩

/-- Single coin-conditioned step of a `PSpaceTM` (halting states are absorbing). -/
def PSpaceTM.stepCoin {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ) {x : Word} {S : Nat}
    (c : Config Q Γ x S) (b : Bool) : Config Q Γ x S :=
  if c.q = M.accept ∨ c.q = M.reject then c
  else applyTransition c (M.step c.q (readInput x c.pos.val) (c.wtape c.wpos) b)

/-- Embeds a `DSpaceTM` as a `PSpaceTM` that ignores its coin flips. -/
def DSpaceTM.toPSpaceTM {Q Γ : Type} (M : DSpaceTM Q Γ) : PSpaceTM Q Γ where
  start := M.start
  accept := M.accept
  reject := M.reject
  accept_ne_reject := M.accept_ne_reject
  blank := M.blank
  step q a g _ := M.step q a g

/-- Forgets coin weights to view a `PSpaceTM` as a two-branch `NSpaceTM`. -/
def PSpaceTM.toNSpaceTM {Q Γ : Type} (M : PSpaceTM Q Γ) : NSpaceTM Q Γ where
  start := M.start
  accept := M.accept
  reject := M.reject
  accept_ne_reject := M.accept_ne_reject
  blank := M.blank
  step q a g := [M.step q a g false, M.step q a g true]

/-- Exact pure-`ℚ` probability of reaching `accept` within `t` steps from configuration `c`. -/
def PSpaceTM.probInSteps {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ) {x : Word} {S : Nat} :
    Nat → Config Q Γ x S → ℚ
  | 0, c => if c.q = M.accept then 1 else 0
  | t + 1, c =>
    if c.q = M.accept then 1
    else if c.q = M.reject then 0
    else (M.probInSteps t (M.stepCoin c false) + M.probInSteps t (M.stepCoin c true)) / 2

/-- Exact pure-`ℚ` probability of reaching `reject` within `t` steps from configuration `c`. -/
def PSpaceTM.rejInSteps {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ) {x : Word} {S : Nat} :
    Nat → Config Q Γ x S → ℚ
  | 0, c => if c.q = M.reject then 1 else 0
  | t + 1, c =>
    if c.q = M.reject then 1
    else if c.q = M.accept then 0
    else (M.rejInSteps t (M.stepCoin c false) + M.rejInSteps t (M.stepCoin c true)) / 2

/-- Non-negativity of `probInSteps`. -/
theorem PSpaceTM.probInSteps_nonneg {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) (c : Config Q Γ x S) :
    0 ≤ M.probInSteps t c := by
  induction t generalizing c with
  | zero => simp only [PSpaceTM.probInSteps]; split_ifs <;> norm_num
  | succ t ih =>
    simp only [PSpaceTM.probInSteps]
    split_ifs
    · norm_num
    · norm_num
    · linarith [ih (M.stepCoin c false), ih (M.stepCoin c true)]

/-- Non-negativity of `rejInSteps`. -/
theorem PSpaceTM.rejInSteps_nonneg {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) (c : Config Q Γ x S) :
    0 ≤ M.rejInSteps t c := by
  induction t generalizing c with
  | zero => simp only [PSpaceTM.rejInSteps]; split_ifs <;> norm_num
  | succ t ih =>
    simp only [PSpaceTM.rejInSteps]
    split_ifs
    · norm_num
    · norm_num
    · linarith [ih (M.stepCoin c false), ih (M.stepCoin c true)]

/-- Acceptance and rejection probabilities at any horizon sum to at most `1`. -/
theorem PSpaceTM.probInSteps_add_rejInSteps_le_one {Q Γ : Type} [DecidableEq Q]
    (M : PSpaceTM Q Γ) {x : Word} {S : Nat} (t : Nat) (c : Config Q Γ x S) :
    M.probInSteps t c + M.rejInSteps t c ≤ 1 := by
  induction t generalizing c with
  | zero =>
    simp only [PSpaceTM.probInSteps, PSpaceTM.rejInSteps]
    by_cases ha : c.q = M.accept
    · simp only [ha, ↓reduceIte, M.accept_ne_reject]; norm_num
    · by_cases hr : c.q = M.reject
      · simp only [hr, ↓reduceIte, M.accept_ne_reject.symm]; norm_num
      · simp only [ha, hr, ↓reduceIte]; norm_num
  | succ t ih =>
    simp only [PSpaceTM.probInSteps, PSpaceTM.rejInSteps]
    by_cases ha : c.q = M.accept
    · simp only [ha, ↓reduceIte, M.accept_ne_reject]; norm_num
    · by_cases hr : c.q = M.reject
      · simp only [hr, ↓reduceIte, M.accept_ne_reject.symm]; norm_num
      · simp only [ha, hr, ↓reduceIte]
        linarith [ih (M.stepCoin c false), ih (M.stepCoin c true)]

/-- One-step Bellman equation for `probInSteps` on non-halting states (unfolds only the outer
step). -/
theorem PSpaceTM.probInSteps_succ_of_nonhalt {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) {c : Config Q Γ x S}
    (ha : c.q ≠ M.accept) (hr : c.q ≠ M.reject) :
    M.probInSteps (t + 1) c =
      (M.probInSteps t (M.stepCoin c false) + M.probInSteps t (M.stepCoin c true)) / 2 := by
  simp only [PSpaceTM.probInSteps, ha, hr, ↓reduceIte]

/-- One-step Bellman equation for `rejInSteps` on non-halting states (unfolds only the outer
step). -/
theorem PSpaceTM.rejInSteps_succ_of_nonhalt {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) {c : Config Q Γ x S}
    (ha : c.q ≠ M.accept) (hr : c.q ≠ M.reject) :
    M.rejInSteps (t + 1) c =
      (M.rejInSteps t (M.stepCoin c false) + M.rejInSteps t (M.stepCoin c true)) / 2 := by
  simp only [PSpaceTM.rejInSteps, ha, hr, ↓reduceIte]

/-- `probInSteps` is monotone non-decreasing in the step horizon `t`. -/
theorem PSpaceTM.probInSteps_mono_succ {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) (c : Config Q Γ x S) :
    M.probInSteps t c ≤ M.probInSteps (t + 1) c := by
  induction t generalizing c with
  | zero =>
    by_cases ha : c.q = M.accept
    · simp [PSpaceTM.probInSteps, ha]
    · by_cases hr : c.q = M.reject
      · simp [PSpaceTM.probInSteps, hr]
      · rw [M.probInSteps_succ_of_nonhalt 0 ha hr]
        have h0 : M.probInSteps 0 c = 0 := by simp [PSpaceTM.probInSteps, ha]
        rw [h0]
        linarith [M.probInSteps_nonneg 0 (M.stepCoin c false),
          M.probInSteps_nonneg 0 (M.stepCoin c true)]
  | succ t ih =>
    by_cases ha : c.q = M.accept
    · simp [PSpaceTM.probInSteps, ha]
    · by_cases hr : c.q = M.reject
      · simp [PSpaceTM.probInSteps, hr]
      · rw [M.probInSteps_succ_of_nonhalt (t + 1) ha hr, M.probInSteps_succ_of_nonhalt t ha hr]
        linarith [ih (M.stepCoin c false), ih (M.stepCoin c true)]

/-- `probInSteps` is monotone for arbitrary `t₁ ≤ t₂`. -/
theorem PSpaceTM.probInSteps_mono {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (c : Config Q Γ x S) :
    M.probInSteps t₁ c ≤ M.probInSteps t₂ c := by
  induction hle with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (M.probInSteps_mono_succ _ c)

/-- `rejInSteps` is monotone non-decreasing in the step horizon `t`. -/
theorem PSpaceTM.rejInSteps_mono_succ {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) (c : Config Q Γ x S) :
    M.rejInSteps t c ≤ M.rejInSteps (t + 1) c := by
  induction t generalizing c with
  | zero =>
    by_cases hr : c.q = M.reject
    · simp [PSpaceTM.rejInSteps, hr]
    · by_cases ha : c.q = M.accept
      · simp [PSpaceTM.rejInSteps, ha]
      · rw [M.rejInSteps_succ_of_nonhalt 0 ha hr]
        have h0 : M.rejInSteps 0 c = 0 := by simp [PSpaceTM.rejInSteps, hr]
        rw [h0]
        linarith [M.rejInSteps_nonneg 0 (M.stepCoin c false),
          M.rejInSteps_nonneg 0 (M.stepCoin c true)]
  | succ t ih =>
    by_cases hr : c.q = M.reject
    · simp [PSpaceTM.rejInSteps, hr]
    · by_cases ha : c.q = M.accept
      · simp [PSpaceTM.rejInSteps, ha]
      · rw [M.rejInSteps_succ_of_nonhalt (t + 1) ha hr, M.rejInSteps_succ_of_nonhalt t ha hr]
        linarith [ih (M.stepCoin c false), ih (M.stepCoin c true)]

/-- `rejInSteps` is monotone for arbitrary `t₁ ≤ t₂`. -/
theorem PSpaceTM.rejInSteps_mono {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (c : Config Q Γ x S) :
    M.rejInSteps t₁ c ≤ M.rejInSteps t₂ c := by
  induction hle with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (M.rejInSteps_mono_succ _ c)

/-- `probInSteps` equals `1` on an accepting configuration. -/
theorem PSpaceTM.probInSteps_of_accept {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) {c : Config Q Γ x S} (hq : c.q = M.accept) :
    M.probInSteps t c = 1 := by
  cases t <;> simp [PSpaceTM.probInSteps, hq]

/-- `probInSteps` equals `0` on a rejecting configuration. -/
theorem PSpaceTM.probInSteps_of_reject {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) {c : Config Q Γ x S} (hq : c.q = M.reject) :
    M.probInSteps t c = 0 := by
  cases t <;> simp [PSpaceTM.probInSteps, hq, M.accept_ne_reject.symm]

/-- `rejInSteps` equals `1` on a rejecting configuration. -/
theorem PSpaceTM.rejInSteps_of_reject {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) {c : Config Q Γ x S} (hq : c.q = M.reject) :
    M.rejInSteps t c = 1 := by
  cases t <;> simp [PSpaceTM.rejInSteps, hq]

/-- `rejInSteps` equals `0` on an accepting configuration. -/
theorem PSpaceTM.rejInSteps_of_accept {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) {c : Config Q Γ x S} (hq : c.q = M.accept) :
    M.rejInSteps t c = 0 := by
  cases t <;> simp [PSpaceTM.rejInSteps, hq, M.accept_ne_reject]

/-- Exact support equivalence: `probInSteps t c > 0` iff `M.toNSpaceTM` can reach `accept`
within `t` steps from `c`. -/
theorem PSpaceTM.probInSteps_pos_iff_reachesAccept {Q Γ : Type} [DecidableEq Q]
    (M : PSpaceTM Q Γ) {x : Word} {S : Nat} (t : Nat) (c : Config Q Γ x S) :
    0 < M.probInSteps t c ↔
      ∃ c' : Config Q Γ x S, M.toNSpaceTM.ReachesIn t c c' ∧ c'.q = M.accept := by
  induction t generalizing c with
  | zero =>
    simp only [PSpaceTM.probInSteps]
    constructor
    · intro h
      by_cases ha : c.q = M.accept
      · exact ⟨c, .refl 0 c, ha⟩
      · simp [ha] at h
    · rintro ⟨c', hreach, hacc⟩
      cases hreach with
      | refl => simp [hacc]
  | succ t ih =>
    by_cases ha : c.q = M.accept
    · simp only [PSpaceTM.probInSteps, ha, ↓reduceIte]
      exact ⟨fun _ => ⟨c, .refl (t + 1) c, ha⟩, fun _ => by norm_num⟩
    · by_cases hr : c.q = M.reject
      · simp only [PSpaceTM.probInSteps, hr, M.accept_ne_reject.symm, ↓reduceIte]
        constructor
        · intro h; norm_num at h
        · rintro ⟨c', hreach, hacc⟩
          cases hreach with
          | refl => exact (M.accept_ne_reject (hacc.symm.trans hr)).elim
          | step hs _ => exact (hs.2.1 hr).elim
      · rw [M.probInSteps_succ_of_nonhalt t ha hr]
        have hstepF : M.toNSpaceTM.StepRel c (M.stepCoin c false) := by
          refine ⟨ha, hr, M.step c.q (readInput x c.pos.val) (c.wtape c.wpos) false,
            by simp [PSpaceTM.toNSpaceTM], ?_⟩
          simp [PSpaceTM.stepCoin, ha, hr]
        have hstepT : M.toNSpaceTM.StepRel c (M.stepCoin c true) := by
          refine ⟨ha, hr, M.step c.q (readInput x c.pos.val) (c.wtape c.wpos) true,
            by simp [PSpaceTM.toNSpaceTM], ?_⟩
          simp [PSpaceTM.stepCoin, ha, hr]
        constructor
        · intro hpos
          have hnnF := M.probInSteps_nonneg t (M.stepCoin c false)
          have hnnT := M.probInSteps_nonneg t (M.stepCoin c true)
          have hor : 0 < M.probInSteps t (M.stepCoin c false) ∨
              0 < M.probInSteps t (M.stepCoin c true) := by
            by_contra h
            push Not at h
            linarith
          rcases hor with hf | ht
          · obtain ⟨c', hr', ha'⟩ := (ih _).mp hf
            exact ⟨c', .step hstepF hr', ha'⟩
          · obtain ⟨c', hr', ha'⟩ := (ih _).mp ht
            exact ⟨c', .step hstepT hr', ha'⟩
        · rintro ⟨c', hreach, hacc⟩
          cases hreach with
          | refl => exact (ha hacc).elim
          | step hs hr' =>
            rcases hs with ⟨_, _, out, hout, hnext⟩
            simp only [PSpaceTM.toNSpaceTM, List.mem_cons, List.not_mem_nil, or_false] at hout
            have hnnF := M.probInSteps_nonneg t (M.stepCoin c false)
            have hnnT := M.probInSteps_nonneg t (M.stepCoin c true)
            rcases hout with rfl | rfl
            · have heq : applyTransition c (M.step c.q (readInput x c.pos.val)
                  (c.wtape c.wpos) false) = M.stepCoin c false := by
                simp [PSpaceTM.stepCoin, ha, hr]
              rw [hnext, heq] at hr'
              have hpos := (ih _).mpr ⟨c', hr', hacc⟩
              linarith
            · have heq : applyTransition c (M.step c.q (readInput x c.pos.val)
                  (c.wtape c.wpos) true) = M.stepCoin c true := by
                simp [PSpaceTM.stepCoin, ha, hr]
              rw [hnext, heq] at hr'
              have hpos := (ih _).mpr ⟨c', hr', hacc⟩
              linarith

/-- Superharmonic upper-bound principle for `probInSteps`: any non-negative function `U`
dominating `1` on `accept` and the average of successor values on non-halting states bounds
`probInSteps t c` for ALL `t`. -/
theorem PSpaceTM.probInSteps_le_of_superharmonic {Q Γ : Type} [DecidableEq Q]
    (M : PSpaceTM Q Γ) {x : Word} {S : Nat} (U : Config Q Γ x S → ℚ)
    (hnonneg : ∀ c, 0 ≤ U c)
    (hacc : ∀ c, c.q = M.accept → 1 ≤ U c)
    (hstep : ∀ c, c.q ≠ M.accept → c.q ≠ M.reject →
      (U (M.stepCoin c false) + U (M.stepCoin c true)) / 2 ≤ U c) :
    ∀ (t : Nat) (c : Config Q Γ x S), M.probInSteps t c ≤ U c := by
  intro t
  induction t with
  | zero =>
    intro c
    simp only [PSpaceTM.probInSteps]
    split_ifs with h
    · exact hacc c h
    · exact hnonneg c
  | succ t ih =>
    intro c
    simp only [PSpaceTM.probInSteps]
    split_ifs with ha hr
    · exact hacc c ha
    · exact hnonneg c
    · linarith [ih (M.stepCoin c false), ih (M.stepCoin c true), hstep c ha hr]

/-- Superharmonic upper-bound principle for `rejInSteps`. -/
theorem PSpaceTM.rejInSteps_le_of_superharmonic {Q Γ : Type} [DecidableEq Q]
    (M : PSpaceTM Q Γ) {x : Word} {S : Nat} (U : Config Q Γ x S → ℚ)
    (hnonneg : ∀ c, 0 ≤ U c)
    (hrej : ∀ c, c.q = M.reject → 1 ≤ U c)
    (hstep : ∀ c, c.q ≠ M.accept → c.q ≠ M.reject →
      (U (M.stepCoin c false) + U (M.stepCoin c true)) / 2 ≤ U c) :
    ∀ (t : Nat) (c : Config Q Γ x S), M.rejInSteps t c ≤ U c := by
  intro t
  induction t with
  | zero =>
    intro c
    simp only [PSpaceTM.rejInSteps]
    split_ifs with h
    · exact hrej c h
    · exact hnonneg c
  | succ t ih =>
    intro c
    simp only [PSpaceTM.rejInSteps]
    split_ifs with hr ha
    · exact hrej c hr
    · exact hnonneg c
    · linarith [ih (M.stepCoin c false), ih (M.stepCoin c true), hstep c ha hr]

/-- Pure-`ℚ` infinite-horizon predicate: acceptance probability is at least `α`. -/
def PSpaceTM.AccProbGe {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ) (S : Nat) (x : Word)
    (α : ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ t : Nat, α - ε ≤ M.probInSteps t (M.initCfg x S)

/-- Pure-`ℚ` infinite-horizon predicate: acceptance probability is at most `β`. -/
def PSpaceTM.AccProbLe {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ) (S : Nat) (x : Word)
    (β : ℚ) : Prop :=
  ∀ t : Nat, M.probInSteps t (M.initCfg x S) ≤ β

/-- Pure-`ℚ` infinite-horizon predicate: rejection probability is at least `α`. -/
def PSpaceTM.RejProbGe {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ) (S : Nat) (x : Word)
    (α : ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ t : Nat, α - ε ≤ M.rejInSteps t (M.initCfg x S)

/-- Pure-`ℚ` infinite-horizon predicate: rejection probability is at most `β`. -/
def PSpaceTM.RejProbLe {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ) (S : Nat) (x : Word)
    (β : ℚ) : Prop :=
  ∀ t : Nat, M.rejInSteps t (M.initCfg x S) ≤ β

/-- Pure-`ℚ` infinite-horizon predicate: `M` halts with probability `1` on `x` in space `S`. -/
def PSpaceTM.HaltProbOne {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ) (S : Nat) (x : Word) :
    Prop :=
  ∀ ε : ℚ, 0 < ε →
    ∃ t : Nat, 1 - ε ≤ M.probInSteps t (M.initCfg x S) + M.rejInSteps t (M.initCfg x S)

/-- If `M` halts with probability `1` and has acceptance probability `≤ β`, then its rejection
probability is `≥ 1 - β`. -/
theorem PSpaceTM.rejProbGe_of_halt_accLe {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {S : Nat} {x : Word} {β : ℚ}
    (hhalt : M.HaltProbOne S x) (hle : M.AccProbLe S x β) :
    M.RejProbGe S x (1 - β) := by
  intro ε hε
  obtain ⟨t, ht⟩ := hhalt ε hε
  exact ⟨t, by linarith [hle t]⟩

/-- If `M` has acceptance probability `≥ α`, then its rejection probability is `≤ 1 - α`. -/
theorem PSpaceTM.rejProbLe_of_accGe {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {S : Nat} {x : Word} {α : ℚ} (hge : M.AccProbGe S x α) :
    M.RejProbLe S x (1 - α) := by
  intro t
  by_contra hgt
  push Not at hgt
  set δ := M.rejInSteps t (M.initCfg x S) - (1 - α)
  have hδ : 0 < δ := sub_pos.mpr hgt
  obtain ⟨t', ht'⟩ := hge (δ / 2) (by linarith)
  let m := max t t'
  have h1 := M.rejInSteps_mono (le_max_left t t') (M.initCfg x S)
  have h2 := M.probInSteps_mono (le_max_right t t') (M.initCfg x S)
  have h3 := M.probInSteps_add_rejInSteps_le_one m (M.initCfg x S)
  linarith

/-- If `M` has rejection probability `≥ α`, then its acceptance probability is `≤ 1 - α`. -/
theorem PSpaceTM.accProbLe_of_rejGe {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {S : Nat} {x : Word} {α : ℚ} (hge : M.RejProbGe S x α) :
    M.AccProbLe S x (1 - α) := by
  intro t
  by_contra hgt
  push Not at hgt
  set δ := M.probInSteps t (M.initCfg x S) - (1 - α)
  have hδ : 0 < δ := sub_pos.mpr hgt
  obtain ⟨t', ht'⟩ := hge (δ / 2) (by linarith)
  let m := max t t'
  have h1 := M.probInSteps_mono (le_max_left t t') (M.initCfg x S)
  have h2 := M.rejInSteps_mono (le_max_right t t') (M.initCfg x S)
  have h3 := M.probInSteps_add_rejInSteps_le_one m (M.initCfg x S)
  linarith

/-- Pure-`ℚ` Bernoulli lower bound: `1 + k * d ≤ (1 + d)^k` for `0 ≤ d`. -/
theorem rat_bernoulli {d : ℚ} (hd : 0 ≤ d) : ∀ k : Nat, 1 + (k : ℚ) * d ≤ (1 + d) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := rat_bernoulli hd k
    have hpow : 1 + (k : ℚ) * d ≤ (1 + d) ^ k := ih
    have hmul : (1 + (k : ℚ) * d) * (1 + d) ≤ (1 + d) ^ k * (1 + d) :=
      mul_le_mul_of_nonneg_right hpow (by linarith)
    have hsq : 0 ≤ (k : ℚ) * d * d := by positivity
    push_cast
    rw [pow_succ]
    linarith

/-- Pure-`ℚ` geometric decay: for `0 ≤ r < 1` and `0 < ε`, there exists `k` with `r^k ≤ ε`. -/
theorem rat_pow_le_of_lt_one {r ε : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ k : Nat, r ^ k ≤ ε := by
  by_cases hrz : r = 0
  · refine ⟨1, ?_⟩
    simp [hrz, le_of_lt hε]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    set d : ℚ := (1 - r) / r
    have hd : 0 < d := div_pos (sub_pos.mpr hr1) hrpos
    have hinv : 1 + d = 1 / r := by
      dsimp only [d]
      field_simp
      ring
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 / ε) / d)
    refine ⟨k, ?_⟩
    have hk' : 1 / ε < (k : ℚ) * d := (div_lt_iff₀ hd).mp hk
    have hbern := rat_bernoulli (le_of_lt hd) k
    have h1 : 1 / ε ≤ (1 / r) ^ k := by
      rw [← hinv]
      linarith
    have hrk : 0 < r ^ k := pow_pos hrpos k
    have hdiv : (1 / r) ^ k = 1 / r ^ k := by rw [one_div, inv_pow, one_div]
    rw [hdiv] at h1
    rw [one_div, one_div] at h1
    exact (inv_le_inv₀ hε hrk).mp h1

/-- Monotone sub-recurrence geometric lower bound: if `f (t + R) ≥ a + r * f t` with
`0 ≤ r < 1` and `0 ≤ f 0`, then `f (k * R) ≥ (a / (1 - r)) * (1 - r ^ k)`. -/
theorem subrecurrence_geom_lower {f : Nat → ℚ} {R : Nat} {a r : ℚ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hf0 : 0 ≤ f 0)
    (hstep : ∀ t : Nat, a + r * f t ≤ f (t + R)) :
    ∀ k : Nat, (a / (1 - r)) * (1 - r ^ k) ≤ f (k * R) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  intro k
  induction k with
  | zero => simpa using hf0
  | succ k ih =>
    have h1 := hstep (k * R)
    have hmul : r * ((a / (1 - r)) * (1 - r ^ k)) ≤ r * f (k * R) :=
      mul_le_mul_of_nonneg_left ih hr0
    have halg : (a / (1 - r)) * (1 - r ^ (k + 1)) =
        a + r * ((a / (1 - r)) * (1 - r ^ k)) := by
      rw [pow_succ']
      field_simp [ne_of_gt h1r]
      ring
    rw [Nat.succ_mul]
    linarith

/-- Restart-loop pure-`ℚ` limit theorem: if every round of length `≤ R` advances `f` by
`≥ p_acc + p_ret * f t` and `g` by `≥ p_rej + p_ret * g t` with `p_acc + p_rej + p_ret = 1`
and `p_acc + p_rej > 0`, then `f` approaches `≥ p_acc / (p_acc + p_rej)`, `g` approaches
`≥ p_rej / (p_acc + p_rej)`, and `f + g` approaches `1`. -/
theorem restart_loop_bounds {f g : Nat → ℚ} {R : Nat} {pAcc pRej pRet : ℚ}
    (hpA : 0 ≤ pAcc) (hpR : 0 ≤ pRej) (hpRet : 0 ≤ pRet)
    (hsum : pAcc + pRej + pRet = 1) (hpos : 0 < pAcc + pRej)
    (hf0 : 0 ≤ f 0) (hg0 : 0 ≤ g 0)
    (hfStep : ∀ t, pAcc + pRet * f t ≤ f (t + R))
    (hgStep : ∀ t, pRej + pRet * g t ≤ g (t + R)) :
    (∀ ε : ℚ, 0 < ε → ∃ t, pAcc / (pAcc + pRej) - ε ≤ f t) ∧
    (∀ ε : ℚ, 0 < ε → ∃ t, pRej / (pAcc + pRej) - ε ≤ g t) ∧
    (∀ ε : ℚ, 0 < ε → ∃ t, 1 - ε ≤ f t + g t) := by
  have hr1 : pRet < 1 := by linarith
  have h1r : 1 - pRet = pAcc + pRej := by linarith
  have hf := subrecurrence_geom_lower hpRet hr1 hf0 hfStep
  have hg := subrecurrence_geom_lower hpRet hr1 hg0 hgStep
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨k, hk⟩ := rat_pow_le_of_lt_one hpRet hr1 hε
    refine ⟨k * R, ?_⟩
    have hfk := hf k
    rw [h1r] at hfk
    have hqle : pAcc / (pAcc + pRej) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hqnn : 0 ≤ pAcc / (pAcc + pRej) := div_nonneg hpA (le_of_lt hpos)
    have hpk : 0 ≤ pRet ^ k := pow_nonneg hpRet k
    have hprod : (pAcc / (pAcc + pRej)) * pRet ^ k ≤ 1 * ε :=
      mul_le_mul hqle hk hpk (by norm_num)
    linarith
  · intro ε hε
    obtain ⟨k, hk⟩ := rat_pow_le_of_lt_one hpRet hr1 hε
    refine ⟨k * R, ?_⟩
    have hgk := hg k
    rw [h1r] at hgk
    have hqle : pRej / (pAcc + pRej) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hpk : 0 ≤ pRet ^ k := pow_nonneg hpRet k
    have hprod : (pRej / (pAcc + pRej)) * pRet ^ k ≤ 1 * ε :=
      mul_le_mul hqle hk hpk (by norm_num)
    linarith
  · intro ε hε
    obtain ⟨k, hk⟩ := rat_pow_le_of_lt_one hpRet hr1 hε
    refine ⟨k * R, ?_⟩
    have hfk := hf k
    have hgk := hg k
    rw [h1r] at hfk hgk
    have hadd : (pAcc / (pAcc + pRej)) * (1 - pRet ^ k) +
        (pRej / (pAcc + pRej)) * (1 - pRet ^ k) = 1 - pRet ^ k := by
      field_simp [ne_of_gt hpos]
    linarith

/-- Probability of NOT having halted (neither `accept` nor `reject`) within `t` steps from `c`. -/
def PSpaceTM.unhaltedInSteps {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ) {x : Word} {S : Nat}
    (t : Nat) (c : Config Q Γ x S) : ℚ :=
  1 - (M.probInSteps t c + M.rejInSteps t c)

/-- `unhaltedInSteps` is non-negative. -/
theorem PSpaceTM.unhaltedInSteps_nonneg {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) (c : Config Q Γ x S) :
    0 ≤ M.unhaltedInSteps t c := by
  dsimp [PSpaceTM.unhaltedInSteps]
  linarith [M.probInSteps_add_rejInSteps_le_one t c]

/-- `unhaltedInSteps` equals `0` on any halting configuration. -/
theorem PSpaceTM.unhaltedInSteps_of_halt {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) {c : Config Q Γ x S}
    (hh : c.q = M.accept ∨ c.q = M.reject) :
    M.unhaltedInSteps t c = 0 := by
  dsimp [PSpaceTM.unhaltedInSteps]
  rcases hh with ha | hr
  · rw [M.probInSteps_of_accept t ha, M.rejInSteps_of_accept t ha]; ring
  · rw [M.probInSteps_of_reject t hr, M.rejInSteps_of_reject t hr]; ring

/-- One-step Bellman recurrence for `unhaltedInSteps` on non-halting states. -/
theorem PSpaceTM.unhaltedInSteps_succ {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (t : Nat) {c : Config Q Γ x S}
    (ha : c.q ≠ M.accept) (hr : c.q ≠ M.reject) :
    M.unhaltedInSteps (t + 1) c =
      (M.unhaltedInSteps t (M.stepCoin c false) + M.unhaltedInSteps t (M.stepCoin c true)) / 2 := by
  dsimp [PSpaceTM.unhaltedInSteps]
  simp only [PSpaceTM.probInSteps, PSpaceTM.rejInSteps, ha, hr, ↓reduceIte]
  ring

/-- Sub-multiplicative composition of `unhaltedInSteps` over an invariant region `Inv`. -/
theorem PSpaceTM.unhaltedInSteps_add_le {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (Inv : Config Q Γ x S → Prop)
    (hInvStep : ∀ c b, Inv c → Inv (M.stepCoin c b))
    {t₂ : Nat} {ρ : ℚ} (hρ : ∀ c, Inv c → M.unhaltedInSteps t₂ c ≤ ρ) :
    ∀ (t₁ : Nat) (c : Config Q Γ x S), Inv c →
      M.unhaltedInSteps (t₁ + t₂) c ≤ M.unhaltedInSteps t₁ c * ρ := by
  intro t₁
  induction t₁ with
  | zero =>
    intro c hc
    rw [Nat.zero_add]
    by_cases hh : c.q = M.accept ∨ c.q = M.reject
    · rw [M.unhaltedInSteps_of_halt t₂ hh, M.unhaltedInSteps_of_halt 0 hh]; norm_num
    · push Not at hh
      have h0 : M.unhaltedInSteps 0 c = 1 := by
        simp [PSpaceTM.unhaltedInSteps, PSpaceTM.probInSteps, PSpaceTM.rejInSteps, hh.1, hh.2]
      rw [h0, one_mul]
      exact hρ c hc
  | succ t₁ ih =>
    intro c hc
    by_cases hh : c.q = M.accept ∨ c.q = M.reject
    · rw [M.unhaltedInSteps_of_halt (t₁ + 1 + t₂) hh, M.unhaltedInSteps_of_halt (t₁ + 1) hh]
      norm_num
    · push Not at hh
      rw [Nat.succ_add, M.unhaltedInSteps_succ (t₁ + t₂) hh.1 hh.2,
        M.unhaltedInSteps_succ t₁ hh.1 hh.2]
      have hF := ih (M.stepCoin c false) (hInvStep c false hc)
      have hT := ih (M.stepCoin c true) (hInvStep c true hc)
      linarith

/-- Uniform escape halting theorem: if every configuration in a step-closed invariant `Inv`
(containing `initCfg`) halts within `D` steps with probability at least `δ > 0`, then
`M.HaltProbOne S x` holds. -/
theorem PSpaceTM.haltProbOne_of_uniform_escape {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} (Inv : Config Q Γ x S → Prop)
    (hinit : Inv (M.initCfg x S))
    (hInvStep : ∀ c b, Inv c → Inv (M.stepCoin c b))
    {D : Nat} {δ : ℚ} (hδ : 0 < δ)
    (hesc : ∀ c, Inv c → δ ≤ M.probInSteps D c + M.rejInSteps D c) :
    M.HaltProbOne S x := by
  have hρ : ∀ c, Inv c → M.unhaltedInSteps D c ≤ 1 - δ := fun c hc => by
    dsimp [PSpaceTM.unhaltedInSteps]; linarith [hesc c hc]
  have hρ0 : 0 ≤ 1 - δ := by
    have := M.unhaltedInSteps_nonneg D (M.initCfg x S)
    linarith [hρ (M.initCfg x S) hinit]
  have hρ1 : 1 - δ < 1 := by linarith
  have hpow : ∀ k : Nat, ∀ c, Inv c → M.unhaltedInSteps (k * D) c ≤ (1 - δ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro c _
      simp only [Nat.zero_mul, pow_zero, PSpaceTM.unhaltedInSteps]
      linarith [M.probInSteps_nonneg 0 c, M.rejInSteps_nonneg 0 c]
    | succ k ih =>
      intro c hc
      rw [Nat.succ_mul, pow_succ]
      have h1 := M.unhaltedInSteps_add_le Inv hInvStep hρ (k * D) c hc
      have h2 := mul_le_mul_of_nonneg_right (ih c hc) hρ0
      exact h1.trans h2
  intro ε hε
  obtain ⟨k, hk⟩ := rat_pow_le_of_lt_one hρ0 hρ1 hε
  refine ⟨k * D, ?_⟩
  have hu := hpow k (M.initCfg x S) hinit
  dsimp [PSpaceTM.unhaltedInSteps] at hu
  linarith

/-- Quantitative halting lower bound along a single reachability path: if `c` reaches a halting
configuration within `d` steps in `M.toNSpaceTM`, then `probInSteps d c + rejInSteps d c ≥ 2^{-d}`. -/
theorem PSpaceTM.halt_prob_ge_of_reachesIn {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} {d : Nat} {c h : Config Q Γ x S}
    (hreach : M.toNSpaceTM.ReachesIn d c h) (hh : h.q = M.accept ∨ h.q = M.reject) :
    (1 / 2 : ℚ) ^ d ≤ M.probInSteps d c + M.rejInSteps d c := by
  induction hreach with
  | refl t c =>
    rcases hh with ha | hr
    · rw [M.probInSteps_of_accept t ha, M.rejInSteps_of_accept t ha]
      have : (1 / 2 : ℚ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · rw [M.probInSteps_of_reject t hr, M.rejInSteps_of_reject t hr]
      have : (1 / 2 : ℚ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
  | @step t c c₁ c₂ hs _ ih =>
    rcases hs with ⟨ha, hr, out, hout, hnext⟩
    simp only [PSpaceTM.toNSpaceTM] at ha hr
    simp only [PSpaceTM.toNSpaceTM, List.mem_cons, List.not_mem_nil, or_false] at hout
    have hih := ih hh
    rw [M.probInSteps_succ_of_nonhalt t ha hr, M.rejInSteps_succ_of_nonhalt t ha hr]
    have hnnF := M.probInSteps_nonneg t (M.stepCoin c false)
    have hrnF := M.rejInSteps_nonneg t (M.stepCoin c false)
    have hnnT := M.probInSteps_nonneg t (M.stepCoin c true)
    have hrnT := M.rejInSteps_nonneg t (M.stepCoin c true)
    rw [pow_succ']
    rcases hout with rfl | rfl
    · have heq : c₁ = M.stepCoin c false := by
        rw [hnext]; simp [PSpaceTM.stepCoin, ha, hr]
      rw [← heq]
      linarith
    · have heq : c₁ = M.stepCoin c true := by
        rw [hnext]; simp [PSpaceTM.stepCoin, ha, hr]
      rw [← heq]
      linarith

/-- Embedding a deterministic `DSpaceTM` into `PSpaceTM` preserves exact acceptance at the
deterministic halting horizon. -/
theorem DSpaceTM.toPSpaceTM_probInSteps_eq_one {Q Γ : Type} [DecidableEq Q]
    (M : DSpaceTM Q Γ) {x : Word} {S : Nat} (t : Nat) (c : Config Q Γ x S)
    (h : (M.runFrom t c).q = M.accept) :
    M.toPSpaceTM.probInSteps t c = 1 := by
  induction t generalizing c with
  | zero =>
    simp only [DSpaceTM.runFrom] at h
    simp [PSpaceTM.probInSteps, DSpaceTM.toPSpaceTM, h]
  | succ t ih =>
    simp only [DSpaceTM.runFrom] at h
    by_cases ha : c.q = M.accept
    · simp [PSpaceTM.probInSteps, DSpaceTM.toPSpaceTM, ha]
    · by_cases hr : c.q = M.reject
      · have hrun : (M.runFrom t (M.stepCfg c)).q = M.reject := by
          have hs : M.stepCfg c = c := by simp [DSpaceTM.stepCfg, hr]
          rw [hs]
          exact M.runFrom_reject t c hr
        exact (M.accept_ne_reject (h.symm.trans hrun)).elim
      · have hs : M.toPSpaceTM.stepCoin c false = M.stepCfg c ∧
            M.toPSpaceTM.stepCoin c true = M.stepCfg c := by
          simp [PSpaceTM.stepCoin, DSpaceTM.stepCfg, DSpaceTM.toPSpaceTM, ha, hr]
        rw [M.toPSpaceTM.probInSteps_succ_of_nonhalt t ha hr, hs.1, hs.2, ih _ h]
        norm_num

/-- Embedding a deterministic `DSpaceTM` into `PSpaceTM` preserves exact rejection at the
deterministic halting horizon. -/
theorem DSpaceTM.toPSpaceTM_rejInSteps_eq_one {Q Γ : Type} [DecidableEq Q]
    (M : DSpaceTM Q Γ) {x : Word} {S : Nat} (t : Nat) (c : Config Q Γ x S)
    (h : (M.runFrom t c).q = M.reject) :
    M.toPSpaceTM.rejInSteps t c = 1 := by
  induction t generalizing c with
  | zero =>
    simp only [DSpaceTM.runFrom] at h
    simp [PSpaceTM.rejInSteps, DSpaceTM.toPSpaceTM, h]
  | succ t ih =>
    simp only [DSpaceTM.runFrom] at h
    by_cases hr : c.q = M.reject
    · simp [PSpaceTM.rejInSteps, DSpaceTM.toPSpaceTM, hr]
    · by_cases ha : c.q = M.accept
      · have hrun : (M.runFrom t (M.stepCfg c)).q = M.accept := by
          have hs : M.stepCfg c = c := by simp [DSpaceTM.stepCfg, ha]
          rw [hs]
          exact M.runFrom_accept t c ha
        exact (M.accept_ne_reject (hrun.symm.trans h)).elim
      · have hs : M.toPSpaceTM.stepCoin c false = M.stepCfg c ∧
            M.toPSpaceTM.stepCoin c true = M.stepCfg c := by
          simp [PSpaceTM.stepCoin, DSpaceTM.stepCfg, DSpaceTM.toPSpaceTM, ha, hr]
        rw [M.toPSpaceTM.rejInSteps_succ_of_nonhalt t ha hr, hs.1, hs.2, ih _ h]
        norm_num

/-! ## Section 2: Concrete Space-Bounded Complexity Classes -/

/-- Deterministic space class `DSPACE(s)`: decided by a concrete two-way `DSpaceTM` using
`s(|x|) + 1` worktape cells. -/
def InDSPACE (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : DSpaceTM Q Γ), M.Decides s L

/-- Nondeterministic space class `NSPACE(s)`: accepted by a concrete two-way `NSpaceTM` using
`s(|x|) + 1` worktape cells. -/
def InNSPACE (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : NSpaceTM Q Γ), ∀ x : Word, L x = true ↔ M.Accepts (s x.length) x

/-- Bounded-error probabilistic space with error bound `ε` (`0 ≤ ε < 1/2`) and halting
probability `1` (`BP-SPACE_ε(s)`). -/
def InBPSPACEWith (ε : ℚ) (s : Nat → Nat) (L : Word → Bool) : Prop :=
  0 ≤ ε ∧ ε < 1 / 2 ∧
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : PSpaceTM Q Γ), ∀ x : Word,
      M.HaltProbOne (s x.length) x ∧
      (L x = true → M.AccProbGe (s x.length) x (1 - ε)) ∧
      (L x = false → M.RejProbGe (s x.length) x (1 - ε))

/-- Canonical Karpinski–Verbeek (1987) Monte Carlo space class `MC-SPACE(s)` (bounded two-sided
error `ε = 1/4`, acceptance/rejection probability `≥ 3/4`, halting probability `1`). -/
def InMonteCarloSpace (s : Nat → Nat) (L : Word → Bool) : Prop :=
  InBPSPACEWith (1 / 4) s L

/-- Zero-error (Las Vegas) probabilistic space class `ZPSPACE(s)`: halts with probability `1`
and never outputs the wrong decision on any finite path. -/
def InZPSPACE (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : PSpaceTM Q Γ), ∀ x : Word,
      M.HaltProbOne (s x.length) x ∧
      (L x = true → M.RejProbLe (s x.length) x 0) ∧
      (L x = false → M.AccProbLe (s x.length) x 0)

/-- One-sided error probabilistic space class `RSPACE(s)`: zero false positives, acceptance
probability `≥ 1/2` on YES inputs, and halting probability `1`. -/
def InRSPACE (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : PSpaceTM Q Γ), ∀ x : Word,
      M.HaltProbOne (s x.length) x ∧
      (L x = true → M.AccProbGe (s x.length) x (1 / 2)) ∧
      (L x = false → M.AccProbLe (s x.length) x 0)

/-- Unbounded-error (`PP`-style) probabilistic space class `PrSPACE(s)`: halts with probability
`1`, accepts YES inputs with probability strictly `> 1/2`, and rejects NO inputs with probability
strictly `> 1/2` (no uniform margin required). -/
def InUnboundedProbSpace (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : PSpaceTM Q Γ), ∀ x : Word,
      M.HaltProbOne (s x.length) x ∧
      (L x = true → ∃ t : Nat, 1 / 2 < M.probInSteps t (M.initCfg x (s x.length))) ∧
      (L x = false → ∃ t : Nat, 1 / 2 < M.rejInSteps t (M.initCfg x (s x.length)))

/-- `DSPACE(s) ⊆ NSPACE(s)`. -/
theorem dspace_subset_nspace {s : Nat → Nat} {L : Word → Bool} (h : InDSPACE s L) :
    InNSPACE s L := by
  rcases h with ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, hdec⟩
  refine ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M.toNSpaceTM, fun x => ?_⟩
  constructor
  · intro hL
    obtain ⟨t, ht⟩ := (hdec x).1 hL
    exact ⟨t, M.runFrom t (M.initCfg x (s x.length)), M.reachesIn_runFrom t _, ht⟩
  · rintro ⟨t, c, hreach, hacc⟩
    obtain ⟨k, _, hrun⟩ := M.toNSpaceTM_reachesIn_eq hreach
    cases hLx : L x with
    | true => rfl
    | false =>
      obtain ⟨t', ht'⟩ := (hdec x).2 hLx
      let m := max k t'
      have hrun' : M.runFrom k (M.initCfg x (s x.length)) = c := hrun
      have h1 : (M.runFrom m (M.initCfg x (s x.length))).q = M.accept := by
        rw [show m = k + (m - k) by omega, M.runFrom_add, hrun']
        exact M.runFrom_accept _ c hacc
      have h2 : (M.runFrom m (M.initCfg x (s x.length))).q = M.reject := by
        rw [show m = t' + (m - t') by omega, M.runFrom_add]
        exact M.runFrom_reject _ _ ht'
      exact (M.accept_ne_reject (h1.symm.trans h2)).elim

/-- `DSPACE(s) ⊆ ZPSPACE(s)`. -/
theorem dspace_subset_zpspace {s : Nat → Nat} {L : Word → Bool} (h : InDSPACE s L) :
    InZPSPACE s L := by
  rcases h with ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, hdec⟩
  refine ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M.toPSpaceTM, fun x => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    cases hLx : L x with
    | true =>
      obtain ⟨t, ht⟩ := (hdec x).1 hLx
      refine ⟨t, ?_⟩
      have hp := M.toPSpaceTM_probInSteps_eq_one t (M.initCfg x (s x.length)) ht
      have hr := M.toPSpaceTM.rejInSteps_nonneg t (M.initCfg x (s x.length))
      change 1 - ε ≤ M.toPSpaceTM.probInSteps t (M.initCfg x (s x.length)) +
        M.toPSpaceTM.rejInSteps t (M.initCfg x (s x.length))
      linarith
    | false =>
      obtain ⟨t, ht⟩ := (hdec x).2 hLx
      refine ⟨t, ?_⟩
      have hr := M.toPSpaceTM_rejInSteps_eq_one t (M.initCfg x (s x.length)) ht
      have hp := M.toPSpaceTM.probInSteps_nonneg t (M.initCfg x (s x.length))
      change 1 - ε ≤ M.toPSpaceTM.probInSteps t (M.initCfg x (s x.length)) +
        M.toPSpaceTM.rejInSteps t (M.initCfg x (s x.length))
      linarith
  · intro hLx
    obtain ⟨t, ht⟩ := (hdec x).1 hLx
    have hp := M.toPSpaceTM_probInSteps_eq_one t (M.initCfg x (s x.length)) ht
    have hge : M.toPSpaceTM.AccProbGe (s x.length) x 1 := fun ε hε =>
      ⟨t, by change 1 - ε ≤ M.toPSpaceTM.probInSteps t (M.initCfg x (s x.length)); linarith⟩
    simpa using M.toPSpaceTM.rejProbLe_of_accGe hge
  · intro hLx
    obtain ⟨t, ht⟩ := (hdec x).2 hLx
    have hr := M.toPSpaceTM_rejInSteps_eq_one t (M.initCfg x (s x.length)) ht
    have hge : M.toPSpaceTM.RejProbGe (s x.length) x 1 := fun ε hε =>
      ⟨t, by change 1 - ε ≤ M.toPSpaceTM.rejInSteps t (M.initCfg x (s x.length)); linarith⟩
    simpa using M.toPSpaceTM.accProbLe_of_rejGe hge

/-- `ZPSPACE(s) ⊆ RSPACE(s)`. -/
theorem zpspace_subset_rspace {s : Nat → Nat} {L : Word → Bool} (h : InZPSPACE s L) :
    InRSPACE s L := by
  rcases h with ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, hzp⟩
  refine ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, fun x => ?_⟩
  obtain ⟨hhalt, hT, hF⟩ := hzp x
  refine ⟨hhalt, ?_, hF⟩
  intro hLx ε hε
  obtain ⟨t, ht⟩ := hhalt ε hε
  have hrej0 : M.rejInSteps t (M.initCfg x (s x.length)) ≤ 0 := hT hLx t
  exact ⟨t, by linarith⟩

/-- `ZPSPACE(s) ⊆ MC-SPACE(s)`. -/
theorem zpspace_subset_mc_space {s : Nat → Nat} {L : Word → Bool} (h : InZPSPACE s L) :
    InMonteCarloSpace s L := by
  rcases h with ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, hzp⟩
  refine ⟨by norm_num, by norm_num, Q, Γ, hQ, hdQ, hΓ, hdΓ, M, fun x => ?_⟩
  obtain ⟨hhalt, hT, hF⟩ := hzp x
  refine ⟨hhalt, ?_, ?_⟩
  · intro hLx ε hε
    obtain ⟨t, ht⟩ := hhalt ε hε
    have hrej0 := hT hLx t
    exact ⟨t, by linarith⟩
  · intro hLx ε hε
    obtain ⟨t, ht⟩ := hhalt ε hε
    have hacc0 := hF hLx t
    exact ⟨t, by linarith⟩

/-- `RSPACE(s) ⊆ NSPACE(s)` via exact positive-support equivalence. -/
theorem rspace_subset_nspace {s : Nat → Nat} {L : Word → Bool} (h : InRSPACE s L) :
    InNSPACE s L := by
  rcases h with ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, hrp⟩
  refine ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M.toNSpaceTM, fun x => ?_⟩
  obtain ⟨_, hT, hF⟩ := hrp x
  constructor
  · intro hLx
    obtain ⟨t, ht⟩ := hT hLx (1 / 4) (by norm_num)
    have hpos : 0 < M.probInSteps t (M.initCfg x (s x.length)) := by linarith
    obtain ⟨c', hreach, hacc⟩ := (M.probInSteps_pos_iff_reachesAccept t _).mp hpos
    exact ⟨t, c', hreach, hacc⟩
  · rintro ⟨t, c', hreach, hacc⟩
    have hpos : 0 < M.probInSteps t (M.initCfg x (s x.length)) :=
      (M.probInSteps_pos_iff_reachesAccept t _).mpr ⟨c', hreach, hacc⟩
    cases hLx : L x with
    | true => rfl
    | false =>
      have hle := hF hLx t
      linarith

/-- `ZPSPACE(s) ⊆ NSPACE(s)` (immediate composition of `zpspace_subset_rspace` and
`rspace_subset_nspace`). -/
theorem zpspace_subset_nspace {s : Nat → Nat} {L : Word → Bool} (h : InZPSPACE s L) :
    InNSPACE s L :=
  rspace_subset_nspace (zpspace_subset_rspace h)

/-- Every bounded-error probabilistic space class `BP-SPACE_ε(s)` (`ε < 1/2`) is contained in
unbounded-error `PrSPACE(s)`. -/
theorem bpspace_subset_unbounded_prob {ε : ℚ} {s : Nat → Nat} {L : Word → Bool}
    (h : InBPSPACEWith ε s L) : InUnboundedProbSpace s L := by
  rcases h with ⟨_, hlt, Q, Γ, hQ, hdQ, hΓ, hdΓ, M, hM⟩
  refine ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, fun x => ?_⟩
  obtain ⟨hhalt, hT, hF⟩ := hM x
  set δ : ℚ := (1 / 2 - ε) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨hhalt, ?_, ?_⟩
  · intro hLx
    obtain ⟨t, ht⟩ := hT hLx δ hδ
    exact ⟨t, by dsimp [δ] at ht; linarith⟩
  · intro hLx
    obtain ⟨t, ht⟩ := hF hLx δ hδ
    exact ⟨t, by dsimp [δ] at ht; linarith⟩

/-- In particular, `MC-SPACE(s) ⊆ PrSPACE(s)`. -/
theorem mc_space_subset_unbounded_prob {s : Nat → Nat} {L : Word → Bool}
    (h : InMonteCarloSpace s L) : InUnboundedProbSpace s L :=
  bpspace_subset_unbounded_prob h

/-! ## Section 3: Pure-`ℚ` Coin-Cascade Engine, All-Pairs Competition, and Majority Amplification -/

/-- Exact pure-`ℚ` probability that `k` independent fair coins all land heads (`2^{-k}`). -/
def coinCascadeProb (k : Nat) : ℚ := (1 / 2 : ℚ) ^ k

/-- Exact pure-`ℚ` probability that `5 * a` fair coins (base `32`) all land heads (`32^{-a}`). -/
def base32AllHeads (a : Nat) : ℚ := (1 / 32 : ℚ) ^ a

/-- `base32AllHeads a` equals `coinCascadeProb (5 * a)`. -/
theorem base32AllHeads_eq_cascade (a : Nat) : base32AllHeads a = coinCascadeProb (5 * a) := by
  simp only [base32AllHeads, coinCascadeProb, pow_mul]
  congr 1
  norm_num

/-- Strict positivity of `base32AllHeads a`. -/
theorem base32AllHeads_pos (a : Nat) : 0 < base32AllHeads a := by
  dsimp [base32AllHeads]; positivity

/-- For `a ≥ 1`, `base32AllHeads a ≤ 1/32 < 1`. -/
theorem base32AllHeads_lt_one {a : Nat} (ha : 1 ≤ a) : base32AllHeads a < 1 := by
  dsimp [base32AllHeads]
  calc (1 / 32 : ℚ) ^ a ≤ (1 / 32 : ℚ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
    _ < 1 := by norm_num

/-- Single-round A-only weight `32^{-a} * (1 - 32^{-b})` for pair `(a, b)`. -/
def base32WeightA (a b : Nat) : ℚ := base32AllHeads a * (1 - base32AllHeads b)

/-- Single-round B-only weight `32^{-b} * (1 - 32^{-a})` for pair `(a, b)`. -/
def base32WeightB (a b : Nat) : ℚ := base32AllHeads b * (1 - base32AllHeads a)

/-- Positivity of `base32WeightA` for positive lengths `a, b ≥ 1`. -/
theorem base32WeightA_pos {a b : Nat} (hb : 1 ≤ b) : 0 < base32WeightA a b :=
  mul_pos (base32AllHeads_pos a) (sub_pos.mpr (base32AllHeads_lt_one hb))

/-- Positivity of `base32WeightB` for positive lengths `a, b ≥ 1`. -/
theorem base32WeightB_pos {a b : Nat} (ha : 1 ≤ a) : 0 < base32WeightB a b :=
  mul_pos (base32AllHeads_pos b) (sub_pos.mpr (base32AllHeads_lt_one ha))

/-- Decisive-round conditional probability that side A wins: `wA / (wA + wB)`. -/
def pairProb (a b : Nat) : ℚ :=
  base32WeightA a b / (base32WeightA a b + base32WeightB a b)

/-- Probability that two independent decisive rounds on `(a, b)` yield opposite winners. -/
def diffProb (a b : Nat) : ℚ := 2 * pairProb a b * (1 - pairProb a b)

/-- Probability that two independent decisive rounds on `(a, b)` yield the same winner. -/
def sameProb (a b : Nat) : ℚ := 1 - diffProb a b

/-- On equal block lengths `a = b ≥ 1`, `pairProb a a = 1/2`. -/
theorem pairProb_eq_half {a : Nat} (ha : 1 ≤ a) : pairProb a a = 1 / 2 := by
  have hw : 0 < base32WeightA a a := base32WeightA_pos ha
  have hsym : base32WeightB a a = base32WeightA a a := rfl
  simp only [pairProb, hsym]
  field_simp [ne_of_gt hw]
  ring

/-- On equal block lengths `a = b ≥ 1`, `diffProb a a = 1/2` and `sameProb a a = 1/2`. -/
theorem diffProb_sameProb_eq_half {a : Nat} (ha : 1 ≤ a) :
    diffProb a a = 1 / 2 ∧ sameProb a a = 1 / 2 := by
  simp only [diffProb, sameProb, pairProb_eq_half ha]
  norm_num

/-- Universal `(2p - 1)² ≥ 0` inequality: `diffProb a b ≤ sameProb a b` for ALL `a, b`. -/
theorem diffProb_le_sameProb (a b : Nat) : diffProb a b ≤ sameProb a b := by
  dsimp [diffProb, sameProb]
  have hsq : 0 ≤ (2 * pairProb a b - 1) ^ 2 := sq_nonneg _
  linarith

/-- Non-negativity and unit upper bound of `pairProb a b` for `a, b ≥ 1`. -/
theorem pairProb_bounds {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < pairProb a b ∧ pairProb a b < 1 := by
  have hA := base32WeightA_pos (a := a) hb
  have hB := base32WeightB_pos (b := b) ha
  have hS : 0 < base32WeightA a b + base32WeightB a b := by linarith
  refine ⟨div_pos hA hS, (div_lt_one hS).mpr (by linarith)⟩

/-- Positivity of `diffProb` and `sameProb` for `a, b ≥ 1`. -/
theorem diffProb_sameProb_pos {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < diffProb a b ∧ 0 < sameProb a b := by
  obtain ⟨hp0, hp1⟩ := pairProb_bounds ha hb
  have hd : 0 < diffProb a b := by
    dsimp [diffProb]
    have : 0 < 1 - pairProb a b := sub_pos.mpr hp1
    positivity
  exact ⟨hd, lt_of_lt_of_le hd (diffProb_le_sameProb a b)⟩

/-- If `a < b`, then `32 * wB ≤ wA`. -/
theorem base32Weight_gap_lt {a b : Nat} (hlt : a < b) :
    32 * base32WeightB a b ≤ base32WeightA a b := by
  have hab : a + 1 ≤ b := hlt
  have hpow : base32AllHeads b ≤ (1 / 32 : ℚ) * base32AllHeads a := by
    dsimp [base32AllHeads]
    calc (1 / 32 : ℚ) ^ b ≤ (1 / 32 : ℚ) ^ (a + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
      _ = (1 / 32 : ℚ) * (1 / 32 : ℚ) ^ a := by rw [pow_succ']
  have hpow2 : base32AllHeads b ≤ base32AllHeads a := by
    have hnn := base32AllHeads_pos a
    linarith
  have h1 : 1 - base32AllHeads a ≤ 1 - base32AllHeads b := by linarith
  have h32 : 32 * base32AllHeads b ≤ base32AllHeads a := by linarith
  have hnn1 : 0 ≤ 1 - base32AllHeads a := by
    by_cases ha0 : a = 0
    · simp [ha0, base32AllHeads]
    · exact le_of_lt (sub_pos.mpr (base32AllHeads_lt_one (Nat.one_le_iff_ne_zero.mpr ha0)))
  dsimp [base32WeightA, base32WeightB]
  calc 32 * (base32AllHeads b * (1 - base32AllHeads a))
      = (32 * base32AllHeads b) * (1 - base32AllHeads a) := by ring
    _ ≤ base32AllHeads a * (1 - base32AllHeads a) :=
        mul_le_mul_of_nonneg_right h32 hnn1
    _ ≤ base32AllHeads a * (1 - base32AllHeads b) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt (base32AllHeads_pos a))

/-- Sharp `31 : 2` mismatch gap: whenever `a ≠ b` and `a, b ≥ 1`, `31 * diffProb ≤ 2 * sameProb`. -/
theorem mismatch_ratio_31_2 {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : a ≠ b) :
    31 * diffProb a b ≤ 2 * sameProb a b := by
  have hA := base32WeightA_pos (a := a) hb
  have hB := base32WeightB_pos (b := b) ha
  have hS : 0 < base32WeightA a b + base32WeightB a b := by linarith
  obtain ⟨hp0, hp1⟩ := pairProb_bounds ha hb
  have hmin : pairProb a b ≤ 1 / 33 ∨ 1 - pairProb a b ≤ 1 / 33 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      have hgap := base32Weight_gap_lt hlt
      have h1mp : 1 - pairProb a b = base32WeightB a b / (base32WeightA a b + base32WeightB a b) := by
        dsimp [pairProb]; field_simp [ne_of_gt hS]; ring
      rw [h1mp, div_le_iff₀ hS]
      linarith
    · left
      have hgap : 32 * base32WeightA a b ≤ base32WeightB a b := by
        simpa [base32WeightA, base32WeightB] using base32Weight_gap_lt hgt
      dsimp [pairProb]
      rw [div_le_iff₀ hS]
      linarith
  have hdle : diffProb a b ≤ 2 / 33 := by
    dsimp [diffProb]
    rcases hmin with h | h
    · have : 2 * pairProb a b * (1 - pairProb a b) ≤ 2 * (1 / 33) * 1 := by
        have h1 : 0 ≤ 1 - pairProb a b := by linarith
        nlinarith
      linarith
    · have : 2 * pairProb a b * (1 - pairProb a b) ≤ 2 * 1 * (1 / 33) := by nlinarith
      linarith
  dsimp [sameProb]
  linarith

/-- Global product acceptance weight over a list of block pairs: `∏ diffProb(a_i, b_i)`. -/
def allPairsAccWeight : List (Nat × Nat) → ℚ
  | [] => 1
  | p :: ps => diffProb p.1 p.2 * allPairsAccWeight ps

/-- Global product rejection weight over a list of block pairs (scaled by `1/4` from 2 extra
coins): `(1/4) * ∏ sameProb(a_i, b_i)`. -/
def allPairsSameProd : List (Nat × Nat) → ℚ
  | [] => 1
  | p :: ps => sameProb p.1 p.2 * allPairsSameProd ps

/-- Scaled rejection weight `(1/4) * allPairsSameProd ps`. -/
def allPairsRejWeight (ps : List (Nat × Nat)) : ℚ := (1 / 4 : ℚ) * allPairsSameProd ps

/-- Exact halting acceptance probability of the `O(1)`-space all-pairs competition on `ps`. -/
def allPairsHaltAccProb (ps : List (Nat × Nat)) : ℚ :=
  allPairsAccWeight ps / (allPairsAccWeight ps + allPairsRejWeight ps)

/-- Positivity of `allPairsAccWeight` and `allPairsSameProd` when all block lengths are `≥ 1`. -/
theorem allPairsWeights_pos (ps : List (Nat × Nat))
    (hpos : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    0 < allPairsAccWeight ps ∧ 0 < allPairsSameProd ps := by
  induction ps with
  | nil => simp [allPairsAccWeight, allPairsSameProd]
  | cons p ps ih =>
    have hp := hpos p (List.mem_cons_self ..)
    have hps := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    obtain ⟨hd, hs⟩ := diffProb_sameProb_pos hp.1 hp.2
    exact ⟨mul_pos hd hps.1, mul_pos hs hps.2⟩

/-- Universal product domination: `allPairsAccWeight ps ≤ allPairsSameProd ps`. -/
theorem allPairsAccWeight_le_sameProd (ps : List (Nat × Nat))
    (hpos : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    allPairsAccWeight ps ≤ allPairsSameProd ps := by
  induction ps with
  | nil => simp [allPairsAccWeight, allPairsSameProd]
  | cons p ps ih =>
    have hp := hpos p (List.mem_cons_self ..)
    have hps := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    have hnn := (allPairsWeights_pos ps (fun q hq => hpos q (List.mem_cons_of_mem _ hq))).1
    have hdp := (diffProb_sameProb_pos hp.1 hp.2).1
    have hle := diffProb_le_sameProb p.1 p.2
    simp only [allPairsAccWeight, allPairsSameProd]
    exact mul_le_mul hle hps (le_of_lt hnn) (le_of_lt (lt_of_lt_of_le hdp hle))

/-- If every pair in `ps` is equal (`p.1 = p.2 ≥ 1`), then `allPairsAccWeight ps = allPairsSameProd ps`. -/
theorem allPairsAccWeight_eq_sameProd (ps : List (Nat × Nat))
    (hpos : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2) (heq : ∀ p ∈ ps, p.1 = p.2) :
    allPairsAccWeight ps = allPairsSameProd ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hpos p (List.mem_cons_self ..)
    have hpe := heq p (List.mem_cons_self ..)
    have hps := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
      (fun q hq => heq q (List.mem_cons_of_mem _ hq))
    obtain ⟨hd, hs⟩ := diffProb_sameProb_eq_half hp.1
    simp only [allPairsAccWeight, allPairsSameProd, ← hpe, hd, hs, hps]

/-- Exact `4/5` halting acceptance probability when all block pairs match (completely independent
of the number of pairs `ps.length`). -/
theorem allPairsHaltAccProb_eq_four_fifths (ps : List (Nat × Nat))
    (hpos : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2) (heq : ∀ p ∈ ps, p.1 = p.2) :
    allPairsHaltAccProb ps = 4 / 5 := by
  have hEq := allPairsAccWeight_eq_sameProd ps hpos heq
  have hP := (allPairsWeights_pos ps hpos).2
  simp only [allPairsHaltAccProb, allPairsRejWeight, hEq]
  field_simp [ne_of_gt hP]
  ring

/-- Product mismatch inequality: if ANY pair in `ps` mismatches (`p.1 ≠ p.2`), then
`31 * allPairsAccWeight ps ≤ 2 * allPairsSameProd ps`. -/
theorem allPairsAccWeight_mismatch_31_2 (ps : List (Nat × Nat))
    (hpos : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2) (hmis : ∃ p ∈ ps, p.1 ≠ p.2) :
    31 * allPairsAccWeight ps ≤ 2 * allPairsSameProd ps := by
  induction ps with
  | nil => rcases hmis with ⟨_, h, _⟩; cases h
  | cons p ps ih =>
    have hp := hpos p (List.mem_cons_self ..)
    have htail_pos : ∀ q ∈ ps, 1 ≤ q.1 ∧ 1 ≤ q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    obtain ⟨hA_tail, hS_tail⟩ := allPairsWeights_pos ps htail_pos
    obtain ⟨hd_p, hs_p⟩ := diffProb_sameProb_pos hp.1 hp.2
    simp only [allPairsAccWeight, allPairsSameProd]
    by_cases hne : p.1 ≠ p.2
    · have hgap := mismatch_ratio_31_2 hp.1 hp.2 hne
      have hdom := allPairsAccWeight_le_sameProd ps htail_pos
      calc 31 * (diffProb p.1 p.2 * allPairsAccWeight ps)
          = (31 * diffProb p.1 p.2) * allPairsAccWeight ps := by ring
        _ ≤ (2 * sameProb p.1 p.2) * allPairsSameProd ps :=
            mul_le_mul hgap hdom (le_of_lt hA_tail) (by linarith)
        _ = 2 * (sameProb p.1 p.2 * allPairsSameProd ps) := by ring
    · have htail_mis : ∃ q ∈ ps, q.1 ≠ q.2 := by
        rcases hmis with ⟨q, hq, hqne⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact (hne hqne).elim
        · exact ⟨q, hq', hqne⟩
      have hgap := ih htail_pos htail_mis
      have hdom := diffProb_le_sameProb p.1 p.2
      calc 31 * (diffProb p.1 p.2 * allPairsAccWeight ps)
          = diffProb p.1 p.2 * (31 * allPairsAccWeight ps) := by ring
        _ ≤ sameProb p.1 p.2 * (2 * allPairsSameProd ps) :=
            mul_le_mul hdom hgap (by linarith) (le_of_lt hs_p)
        _ = 2 * (sameProb p.1 p.2 * allPairsSameProd ps) := by ring

/-- Sharp `≤ 8/39 < 1/4` halting acceptance probability whenever ANY single block pair mismatches
(completely independent of the number of pairs `ps.length`). -/
theorem allPairsHaltAccProb_le_eight_39 (ps : List (Nat × Nat))
    (hpos : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2) (hmis : ∃ p ∈ ps, p.1 ≠ p.2) :
    allPairsHaltAccProb ps ≤ 8 / 39 := by
  obtain ⟨hA, hS⟩ := allPairsWeights_pos ps hpos
  have hgap := allPairsAccWeight_mismatch_31_2 ps hpos hmis
  have hden : 0 < allPairsAccWeight ps + allPairsRejWeight ps := by
    dsimp [allPairsRejWeight]; linarith
  dsimp [allPairsHaltAccProb]
  rw [div_le_iff₀ hden]
  dsimp [allPairsRejWeight]
  linarith

/-- Pure-`ℚ` majority acceptance probability over `3` independent trials of success prob `p`:
`3 p² - 2 p³`. -/
def maj3Prob (p : ℚ) : ℚ := 3 * p ^ 2 - 2 * p ^ 3

/-- Symmetry of `maj3Prob`: `maj3Prob (1 - p) = 1 - maj3Prob p`. -/
theorem maj3Prob_one_sub (p : ℚ) : maj3Prob (1 - p) = 1 - maj3Prob p := by
  dsimp [maj3Prob]; ring

/-- Monotonicity of `maj3Prob` on `[0, 1]`. -/
theorem maj3Prob_mono {p q : ℚ} (hp0 : 0 ≤ p) (hq1 : q ≤ 1) (hpq : p ≤ q) :
    maj3Prob p ≤ maj3Prob q := by
  have hdiff : maj3Prob q - maj3Prob p =
      (q - p) * (3 * (p + q) - 2 * (p ^ 2 + p * q + q ^ 2)) := by
    dsimp [maj3Prob]; ring
  have hqp : 0 ≤ q - p := sub_nonneg.mpr hpq
  have hquad : 0 ≤ 3 * (p + q) - 2 * (p ^ 2 + p * q + q ^ 2) := by
    nlinarith [sq_nonneg (q - p), mul_nonneg hp0 (sub_nonneg.mpr hq1)]
  linarith [mul_nonneg hqp hquad]

/-- Majority amplification at `2/3`: `2/3 ≤ p ≤ 1 → 20/27 ≤ maj3Prob p`. -/
theorem maj3Prob_ge_of_two_thirds {p : ℚ} (hlo : 2 / 3 ≤ p) (hhi : p ≤ 1) :
    20 / 27 ≤ maj3Prob p := by
  have hm := maj3Prob_mono (by norm_num) hhi hlo
  have hval : maj3Prob (2 / 3) = 20 / 27 := by dsimp [maj3Prob]; norm_num
  linarith

/-- Majority amplification at `1/3`: `0 ≤ p ≤ 1/3 → maj3Prob p ≤ 7/27`. -/
theorem maj3Prob_le_of_one_third {p : ℚ} (hlo : 0 ≤ p) (hhi : p ≤ 1 / 3) :
    maj3Prob p ≤ 7 / 27 := by
  have hm := maj3Prob_mono hlo (by norm_num) hhi
  have hval : maj3Prob (1 / 3) = 7 / 27 := by dsimp [maj3Prob]; norm_num
  linarith

/-- Majority amplification at `17/24`: `17/24 ≤ p ≤ 1 → 3/4 ≤ maj3Prob p`. -/
theorem maj3Prob_ge_three_fourths_of_17_24 {p : ℚ} (hlo : 17 / 24 ≤ p) (hhi : p ≤ 1) :
    3 / 4 ≤ maj3Prob p := by
  have hm := maj3Prob_mono (by norm_num) hhi hlo
  have hval : maj3Prob (17 / 24) = 10982 / 13824 := by dsimp [maj3Prob]; norm_num
  linarith

/-- Majority amplification at `7/24`: `0 ≤ p ≤ 7/24 → maj3Prob p ≤ 1/4`. -/
theorem maj3Prob_le_one_fourth_of_7_24 {p : ℚ} (hlo : 0 ≤ p) (hhi : p ≤ 7 / 24) :
    maj3Prob p ≤ 1 / 4 := by
  have hm := maj3Prob_mono hlo (by norm_num) hhi
  have hval : maj3Prob (7 / 24) = 2842 / 13824 := by dsimp [maj3Prob]; norm_num
  linarith

/-- Least common multiple of `{1, 2, ..., k}` (`lcm(1..k)`), used for prime/factorial period
witnesses. -/
def lcmUpTo : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.lcm (k + 1) (lcmUpTo k)

/-- `lcmUpTo k` is always positive. -/
theorem lcmUpTo_pos : ∀ k : Nat, 0 < lcmUpTo k
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.lcm_pos (Nat.succ_pos k) (lcmUpTo_pos k)

/-- Every `d` with `1 ≤ d ≤ k` divides `lcmUpTo k`. -/
theorem dvd_lcmUpTo {d k : Nat} (hd1 : 1 ≤ d) (hdk : d ≤ k) : d ∣ lcmUpTo k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
    · exact Nat.dvd_lcm_left (k + 1) (lcmUpTo k)
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (Nat.dvd_lcm_right (k + 1) (lcmUpTo k))

/-- Smallest positive integer `d ∈ {1, ..., n + 1}` that does not divide `n` (the classical
`O(log log n)` deterministic non-divisor witness function). -/
def smallestNonDivisor (n : Nat) : Nat :=
  (List.range (n + 2)).find? (fun d => 1 ≤ d && !(d ∣ n)) |>.getD (n + 1)

/-- For `n ≥ 1`, `smallestNonDivisor n` genuinely does not divide `n`. -/
theorem not_dvd_smallestNonDivisor {n : Nat} (hn : 1 ≤ n) :
    ¬ (smallestNonDivisor n ∣ n) := by
  unfold smallestNonDivisor
  cases hf : (List.range (n + 2)).find? (fun d => decide (1 ≤ d) && !decide (d ∣ n)) with
  | none =>
    simp only [Option.getD_none]
    intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  | some d =>
    simp only [Option.getD_some]
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      at hpred
    exact hpred.2

/-! ## Section 4: Concrete `O(1)`-Space Monte Carlo Machine Deciding `L_KV` -/

/-- Executable predicate deciding the Karpinski–Verbeek witness language
`L_KV = { false^a ++ true^b ++ false^c | a = b ∧ b ≥ 1 }`. -/
def kvWitnessLang (x : Word) : Bool :=
  let a := (x.takeWhile (· == false)).length
  let rest1 := x.drop a
  let b := (rest1.takeWhile (· == true)).length
  let rest2 := rest1.drop b
  decide (1 ≤ a ∧ a = b ∧ rest2.all (· == false))

private theorem mem_takeWhile_pred {p : Bool → Bool} :
    ∀ {l : Word} {z : Bool}, z ∈ l.takeWhile p → p z = true
  | [], _, h => by simp at h
  | y :: ys, z, h => by
    cases hpy : p y with
    | false => simp [hpy] at h
    | true =>
      simp only [List.takeWhile_cons_of_pos hpy, List.mem_cons] at h
      rcases h with rfl | h'
      · exact hpy
      · exact mem_takeWhile_pred h'

private theorem takeWhile_replicate_append_ne (n : Nat) (b : Bool) (ys : Word)
    (hy : ∀ y, ys.head? = some y → y ≠ b) :
    (List.replicate n b ++ ys).takeWhile (· == b) = List.replicate n b := by
  induction n with
  | zero =>
    cases ys with
    | nil => rfl
    | cons y ys' =>
      have hne : (y == b) = false := beq_eq_false_iff_ne.mpr (hy y rfl)
      simp [hne]
  | succ n ih =>
    simp [List.replicate_succ, ih]

/-- Structural characterization of `kvWitnessLang`: `kvWitnessLang x = true` iff `x` has the exact
block decomposition `false^a ++ true^a ++ false^c` with `a ≥ 1`. -/
theorem kvWitnessLang_iff (x : Word) :
    kvWitnessLang x = true ↔
      ∃ a c : Nat, 1 ≤ a ∧ x = List.replicate a false ++ List.replicate a true ++
        List.replicate c false := by
  constructor
  · intro h
    simp only [kvWitnessLang, decide_eq_true_eq] at h
    rcases h with ⟨ha, hab, hrest⟩
    let a := (x.takeWhile (· == false)).length
    let rest1 := x.drop a
    let b := (rest1.takeWhile (· == true)).length
    let rest2 := rest1.drop b
    change a = b at hab
    refine ⟨a, rest2.length, ha, ?_⟩
    have hpref1 : x.takeWhile (· == false) = List.replicate a false := by
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun z hz => ?_⟩
      simpa using mem_takeWhile_pred hz
    have hpref2 : rest1.takeWhile (· == true) = List.replicate b true := by
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun z hz => ?_⟩
      simpa using mem_takeWhile_pred hz
    have hrest_eq : rest2 = List.replicate rest2.length false := by
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun z hz => ?_⟩
      have := List.all_eq_true.mp hrest z hz
      simpa using this
    have hx1 : x = x.takeWhile (· == false) ++ rest1 := by
      have htake : x.take a = x.takeWhile (· == false) := by
        have hpw := List.takeWhile_append_dropWhile (p := (· == false)) (l := x)
        have hlen : (x.takeWhile (· == false)).length = a := rfl
        have htake_eq := congrArg (List.take a) hpw
        rw [List.take_left' hlen] at htake_eq
        exact htake_eq.symm
      rw [← htake, List.take_append_drop]
    have hr1 : rest1 = rest1.takeWhile (· == true) ++ rest2 := by
      have htake : rest1.take b = rest1.takeWhile (· == true) := by
        have hpw := List.takeWhile_append_dropWhile (p := (· == true)) (l := rest1)
        have hlen : (rest1.takeWhile (· == true)).length = b := rfl
        have htake_eq := congrArg (List.take b) hpw
        rw [List.take_left' hlen] at htake_eq
        exact htake_eq.symm
      rw [← htake, List.take_append_drop]
    have hfinal : x = List.replicate a false ++ List.replicate a true ++
        List.replicate rest2.length false := by
      rw [hx1, hpref1, hr1, hpref2, ← hab]
      conv_lhs => rw [hrest_eq]
      rw [List.append_assoc]
    exact hfinal
  · rintro ⟨a, c, ha, rfl⟩
    have htw1 : (List.replicate a false ++ List.replicate a true ++
        List.replicate c false).takeWhile (· == false) = List.replicate a false := by
      rw [List.append_assoc]
      apply takeWhile_replicate_append_ne
      cases a with
      | zero => omega
      | succ a' => intro y hy; simp [List.replicate_succ] at hy; subst hy; decide
    have hdrop1 : (List.replicate a false ++ List.replicate a true ++
        List.replicate c false).drop a = List.replicate a true ++ List.replicate c false := by
      rw [List.append_assoc, List.drop_left' (List.length_replicate ..)]
    have htw2 : (List.replicate a true ++ List.replicate c false).takeWhile (· == true) =
        List.replicate a true := by
      apply takeWhile_replicate_append_ne
      cases c with
      | zero => intro y hy; simp at hy
      | succ c' => intro y hy; simp [List.replicate_succ] at hy; subst hy; decide
    have hdrop2 : (List.replicate a true ++ List.replicate c false).drop a =
        List.replicate c false := by
      rw [List.drop_left' (List.length_replicate ..)]
    simp only [kvWitnessLang, htw1, List.length_replicate, hdrop1, htw2, hdrop2,
      decide_eq_true_eq]
    refine ⟨ha, ?_, List.all_eq_true.mpr (fun z hz => by simp [List.eq_of_mem_replicate hz])⟩
    simp

/-- Helper lemma: decomposing a well-formed word `0^a 1^b 0^c` (`a ≥ 1, b ≥ 1`). -/
def IsBlockForm (x : Word) (a b c : Nat) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ x = List.replicate a false ++ List.replicate b true ++ List.replicate c false

/-- Reading `x` inside the `0^a`, `1^b`, `0^c` blocks when `IsBlockForm x a b c`. -/
theorem readInput_blockForm {x : Word} {a b c : Nat} (hf : IsBlockForm x a b c) :
    x.length = a + b + c ∧
    readInput x 0 = .leftEnd ∧
    (∀ i : Nat, 1 ≤ i → i ≤ a → readInput x i = .sym false) ∧
    (∀ i : Nat, a + 1 ≤ i → i ≤ a + b → readInput x i = .sym true) ∧
    (∀ i : Nat, a + b + 1 ≤ i → i ≤ a + b + c → readInput x i = .sym false) ∧
    readInput x (a + b + c + 1) = .rightEnd := by
  rcases hf with ⟨ha, hb, rfl⟩
  have hlen : (List.replicate a false ++ List.replicate b true ++ List.replicate c false).length =
      a + b + c := by simp [Nat.add_assoc]
  refine ⟨hlen, rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hia
    cases i with
    | zero => omega
    | succ j =>
      simp only [readInput]
      have hj : j < a := by omega
      have hget : (List.replicate a false ++ List.replicate b true ++
          List.replicate c false)[j]? = some false := by
        rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate]
        simp [hj]
      rw [hget]
  · intro i hi1 hi2
    cases i with
    | zero => omega
    | succ j =>
      simp only [readInput]
      have hj1 : a ≤ j := by omega
      have hj2 : j < a + b := by omega
      have hget : (List.replicate a false ++ List.replicate b true ++
          List.replicate c false)[j]? = some true := by
        rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp; omega),
            List.length_replicate, List.getElem?_replicate]
        simp [show j - a < b by omega]
      rw [hget]
  · intro i hi1 hi2
    cases i with
    | zero => omega
    | succ j =>
      simp only [readInput]
      have hj1 : a + b ≤ j := by omega
      have hj2 : j < a + b + c := by omega
      have hget : (List.replicate a false ++ List.replicate b true ++
          List.replicate c false)[j]? = some false := by
        rw [List.getElem?_append_right (by simp; omega),
            List.length_append, List.length_replicate, List.length_replicate,
            List.getElem?_replicate]
        simp [show j - (a + b) < c by omega]
      rw [hget]
  · simp only [readInput]
    rw [List.getElem?_eq_none (by simp [Nat.add_assoc])]

/-- Context tracked across the two decisive rounds of one Freivalds competition pass. -/
inductive RoundCtx : Type
  -- First decisive round (no previous winner recorded yet).
  | first
  -- Second decisive round, remembering the first round's winner (`false` = A, `true` = B).
  | second (prevWin : Bool)
  deriving DecidableEq, Repr

/-- `Fintype` instance for `RoundCtx`. -/
instance instFintypeRoundCtx : Fintype RoundCtx where
  elems := {.first, .second false, .second true}
  complete c := by cases c with | first => simp | second b => cases b <;> simp

/-- Finite control states of the concrete zero-worktape (`S = 0`) Monte Carlo machine
`kvPairCheckerTM` deciding `L_KV = { 0^a 1^b 0^c | a = b ∧ b ≥ 1 }`. -/
inductive KVPairState : Type
  -- Format check: start on `⊢`.
  | fmtStart
  -- Format check: must see at least one `0`.
  | fmtA0
  -- Format check: scanning `0^a`, waiting for first `1`.
  | fmtA
  -- Format check: scanning `1^b`, waiting for `0` or `⊣`.
  | fmtB
  -- Format check: scanning trailing `0^c`, rejecting any further `1`.
  | fmtC
  -- Rewinding to `⊢` after format verification succeeds.
  | fmtRewind
  -- Ready at `⊢` to begin a decisive-round attempt in context `ctx`.
  | roundStart (ctx : RoundCtx)
  -- Scanning `0^a`: flipping coin `k ∈ Fin 5` on current cell, tracking `aAll`.
  | scanA (ctx : RoundCtx) (k : Fin 5) (aAll : Bool)
  -- Scanning `1^b`: flipping coin `k ∈ Fin 5` on current cell, tracking `aAll` and `bAll`.
  | scanB (ctx : RoundCtx) (k : Fin 5) (aAll bAll : Bool)
  -- Rewinding to `⊢` after scanning `0^a 1^b` to resolve the round outcome.
  | rewindRound (ctx : RoundCtx) (aAll bAll : Bool)
  -- First of two extra rejection coins (`1/2` chance to advance to `rejCoin2`).
  | rejCoin1
  -- Second extra rejection coin (`1/2` chance to halt in `reject`, else restart pass).
  | rejCoin2
  -- Accepting halting state.
  | accept
  -- Rejecting halting state.
  | reject
  deriving DecidableEq, Repr

/-- `Fintype` instance for `KVPairState`. -/
instance instFintypeKVPairState : Fintype KVPairState := by
  let e : KVPairState ≃
      Fin 10 ⊕ (RoundCtx ⊕ (RoundCtx × Fin 5 × Bool) ⊕
        (RoundCtx × Fin 5 × Bool × Bool) ⊕ (RoundCtx × Bool × Bool)) :=
    { toFun := fun
        | .fmtStart => .inl 0
        | .fmtA0 => .inl 1
        | .fmtA => .inl 2
        | .fmtB => .inl 3
        | .fmtC => .inl 4
        | .fmtRewind => .inl 5
        | .rejCoin1 => .inl 6
        | .rejCoin2 => .inl 7
        | .accept => .inl 8
        | .reject => .inl 9
        | .roundStart ctx => .inr (.inl ctx)
        | .scanA ctx k a => .inr (.inr (.inl (ctx, k, a)))
        | .scanB ctx k a b => .inr (.inr (.inr (.inl (ctx, k, a, b))))
        | .rewindRound ctx a b => .inr (.inr (.inr (.inr (ctx, a, b))))
      invFun := fun
        | .inl ⟨0, _⟩ => .fmtStart
        | .inl ⟨1, _⟩ => .fmtA0
        | .inl ⟨2, _⟩ => .fmtA
        | .inl ⟨3, _⟩ => .fmtB
        | .inl ⟨4, _⟩ => .fmtC
        | .inl ⟨5, _⟩ => .fmtRewind
        | .inl ⟨6, _⟩ => .rejCoin1
        | .inl ⟨7, _⟩ => .rejCoin2
        | .inl ⟨8, _⟩ => .accept
        | .inl ⟨9, _⟩ => .reject
        | .inr (.inl ctx) => .roundStart ctx
        | .inr (.inr (.inl (ctx, k, a))) => .scanA ctx k a
        | .inr (.inr (.inr (.inl (ctx, k, a, b)))) => .scanB ctx k a b
        | .inr (.inr (.inr (.inr (ctx, a, b)))) => .rewindRound ctx a b
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by
        rcases s with ⟨n, hn⟩ | (ctx | ⟨ctx, k, a⟩ | ⟨ctx, k, a, b⟩ | ⟨ctx, a, b⟩)
        · rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega
        · rfl
        · rfl
        · rfl
        · rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Transition function for the zero-worktape (`S = 0`) Monte Carlo machine deciding `L_KV`. -/
def kvPairStep (q : KVPairState) (sym : TapeEndSym) (_ : Unit) (coin : Bool) :
    KVPairState × Unit × Dir × Dir :=
  match q with
  | .fmtStart =>
    match sym with
    | .leftEnd => (.fmtA0, (), .right, .stay)
    | _ => (.reject, (), .stay, .stay)
  | .fmtA0 =>
    match sym with
    | .sym false => (.fmtA, (), .right, .stay)
    | _ => (.reject, (), .stay, .stay)
  | .fmtA =>
    match sym with
    | .sym false => (.fmtA, (), .right, .stay)
    | .sym true => (.fmtB, (), .right, .stay)
    | _ => (.reject, (), .stay, .stay)
  | .fmtB =>
    match sym with
    | .sym true => (.fmtB, (), .right, .stay)
    | .sym false => (.fmtC, (), .right, .stay)
    | .rightEnd => (.fmtRewind, (), .left, .stay)
    | .leftEnd => (.reject, (), .stay, .stay)
  | .fmtC =>
    match sym with
    | .sym false => (.fmtC, (), .right, .stay)
    | .rightEnd => (.fmtRewind, (), .left, .stay)
    | _ => (.reject, (), .stay, .stay)
  | .fmtRewind =>
    match sym with
    | .leftEnd => (.roundStart .first, (), .stay, .stay)
    | _ => (.fmtRewind, (), .left, .stay)
  | .roundStart ctx =>
    match sym with
    | .leftEnd => (.scanA ctx ⟨0, by decide⟩ true, (), .right, .stay)
    | _ => (.reject, (), .stay, .stay)
  | .scanA ctx k aAll =>
    match sym with
    | .sym false =>
      let aNext := aAll && coin
      if h : k.val < 4 then
        (.scanA ctx ⟨k.val + 1, by omega⟩ aNext, (), .stay, .stay)
      else
        (.scanA ctx ⟨0, by decide⟩ aNext, (), .right, .stay)
    | .sym true =>
      (.scanB ctx ⟨0, by decide⟩ aAll true, (), .stay, .stay)
    | _ => (.reject, (), .stay, .stay)
  | .scanB ctx k aAll bAll =>
    match sym with
    | .sym true =>
      let bNext := bAll && coin
      if h : k.val < 4 then
        (.scanB ctx ⟨k.val + 1, by omega⟩ aAll bNext, (), .stay, .stay)
      else
        (.scanB ctx ⟨0, by decide⟩ aAll bNext, (), .right, .stay)
    | .sym false | .rightEnd =>
      (.rewindRound ctx aAll bAll, (), .left, .stay)
    | .leftEnd => (.reject, (), .stay, .stay)
  | .rewindRound ctx aAll bAll =>
    match sym with
    | .leftEnd =>
      if aAll == bAll then
        (.roundStart ctx, (), .stay, .stay)
      else
        match ctx with
        | .first => (.roundStart (.second bAll), (), .stay, .stay)
        | .second prevWin =>
          if bAll != prevWin then (.accept, (), .stay, .stay)
          else (.rejCoin1, (), .stay, .stay)
    | _ => (.rewindRound ctx aAll bAll, (), .left, .stay)
  | .rejCoin1 =>
    if coin then (.rejCoin2, (), .stay, .stay) else (.roundStart .first, (), .stay, .stay)
  | .rejCoin2 =>
    if coin then (.reject, (), .stay, .stay) else (.roundStart .first, (), .stay, .stay)
  | .accept => (.accept, (), .stay, .stay)
  | .reject => (.reject, (), .stay, .stay)

/-- Concrete zero-worktape (`S = 0`) two-way probabilistic machine deciding `kvWitnessLang`. -/
def kvPairCheckerTM : PSpaceTM KVPairState Unit where
  start := .fmtStart
  accept := .accept
  reject := .reject
  accept_ne_reject := by decide
  blank := ()
  step := kvPairStep

private def kvTargetP (a b : Nat) : ℚ :=
  allPairsHaltAccProb [(a, b)]

private theorem kvTargetP_eq (a b : Nat) :
    kvTargetP a b = diffProb a b / (diffProb a b + (1 / 4 : ℚ) * sameProb a b) := by
  simp [kvTargetP, allPairsHaltAccProb, allPairsAccWeight, allPairsRejWeight, allPairsSameProd]

private theorem kvTargetP_bounds {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 ≤ kvTargetP a b ∧ kvTargetP a b ≤ 1 := by
  rw [kvTargetP_eq]
  obtain ⟨hd, hs⟩ := diffProb_sameProb_pos ha hb
  have hden : 0 < diffProb a b + (1 / 4 : ℚ) * sameProb a b := by linarith
  exact ⟨le_of_lt (div_pos hd hden), (div_le_one hden).mpr (by linarith)⟩

private def kvVCtx (a b : Nat) : RoundCtx → ℚ
  | .first => kvTargetP a b
  | .second false => pairProb a b * ((3 / 4 : ℚ) * kvTargetP a b) + (1 - pairProb a b)
  | .second true => pairProb a b + (1 - pairProb a b) * ((3 / 4 : ℚ) * kvTargetP a b)

private def kvResA (a b : Nat) : RoundCtx → ℚ
  | .first => kvVCtx a b (.second false)
  | .second false => (3 / 4 : ℚ) * kvTargetP a b
  | .second true => 1

private def kvResB (a b : Nat) : RoundCtx → ℚ
  | .first => kvVCtx a b (.second true)
  | .second false => 1
  | .second true => (3 / 4 : ℚ) * kvTargetP a b

private theorem kvVCtx_eq_avg {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (ctx : RoundCtx) :
    kvVCtx a b ctx = pairProb a b * kvResA a b ctx + (1 - pairProb a b) * kvResB a b ctx := by
  cases ctx with
  | second w =>
    cases w <;> simp [kvVCtx, kvResA, kvResB]
  | first =>
    simp only [kvVCtx, kvResA, kvResB]
    have hP := kvTargetP_eq a b
    obtain ⟨hd, hs⟩ := diffProb_sameProb_pos ha hb
    have hden : diffProb a b + (1 / 4 : ℚ) * sameProb a b ≠ 0 := by linarith
    have hPmul : kvTargetP a b * (diffProb a b + (1 / 4 : ℚ) * sameProb a b) = diffProb a b := by
      rw [hP]; exact div_mul_cancel₀ _ hden
    have hdiff : diffProb a b = 2 * pairProb a b * (1 - pairProb a b) := rfl
    have hsame : sameProb a b = 1 - diffProb a b := rfl
    nlinarith

private theorem kvVCtx_bounds {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (ctx : RoundCtx) :
    0 ≤ kvVCtx a b ctx ∧ kvVCtx a b ctx ≤ 1 := by
  obtain ⟨hP0, hP1⟩ := kvTargetP_bounds ha hb
  obtain ⟨hp0, hp1⟩ := pairProb_bounds ha hb
  cases ctx with
  | first => exact ⟨hP0, hP1⟩
  | second w =>
    cases w <;> simp only [kvVCtx] <;> constructor <;> nlinarith

private theorem kvRes_bounds {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (ctx : RoundCtx) :
    0 ≤ kvResA a b ctx ∧ kvResA a b ctx ≤ 1 ∧ 0 ≤ kvResB a b ctx ∧ kvResB a b ctx ≤ 1 := by
  obtain ⟨hP0, hP1⟩ := kvTargetP_bounds ha hb
  cases ctx with
  | first =>
    obtain ⟨h1, h2⟩ := kvVCtx_bounds ha hb (.second false)
    obtain ⟨h3, h4⟩ := kvVCtx_bounds ha hb (.second true)
    exact ⟨h1, h2, h3, h4⟩
  | second w =>
    cases w <;> simp only [kvResA, kvResB] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private def kvRewindVal (a b : Nat) (ctx : RoundCtx) (aAll bAll : Bool) : ℚ :=
  if aAll == bAll then kvVCtx a b ctx
  else if bAll then kvResB a b ctx else kvResA a b ctx

private def kvScanBVal (a b : Nat) (ctx : RoundCtx) (aAll bAll : Bool) (rem : Nat) : ℚ :=
  if bAll then
    (1 / 2 : ℚ) ^ rem * kvRewindVal a b ctx aAll true +
      (1 - (1 / 2 : ℚ) ^ rem) * kvRewindVal a b ctx aAll false
  else
    kvRewindVal a b ctx aAll false

private def kvScanAVal (a b : Nat) (ctx : RoundCtx) (aAll : Bool) (rem : Nat) : ℚ :=
  if aAll then
    (1 / 2 : ℚ) ^ rem * kvScanBVal a b ctx true true (5 * b) +
      (1 - (1 / 2 : ℚ) ^ rem) * kvScanBVal a b ctx false true (5 * b)
  else
    kvScanBVal a b ctx false true (5 * b)

private theorem kvScanAVal_full {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (ctx : RoundCtx) :
    kvScanAVal a b ctx true (5 * a) = kvVCtx a b ctx := by
  have hpowA : (1 / 2 : ℚ) ^ (5 * a) = base32AllHeads a := by
    rw [base32AllHeads_eq_cascade, coinCascadeProb]
  have hpowB : (1 / 2 : ℚ) ^ (5 * b) = base32AllHeads b := by
    rw [base32AllHeads_eq_cascade, coinCascadeProb]
  simp only [kvScanAVal, kvScanBVal, kvRewindVal, ↓reduceIte, hpowA, hpowB,
    beq_self_eq_true, Bool.false_eq_true, Bool.true_eq_false, beq_iff_eq]
  have hA := base32WeightA_pos (a := a) hb
  have hB := base32WeightB_pos (b := b) ha
  have hS : base32WeightA a b + base32WeightB a b ≠ 0 := by linarith
  have havg := kvVCtx_eq_avg ha hb ctx
  have hp : pairProb a b = base32WeightA a b / (base32WeightA a b + base32WeightB a b) := rfl
  have h1mp : 1 - pairProb a b =
      base32WeightB a b / (base32WeightA a b + base32WeightB a b) := by
    rw [hp]; field_simp [hS]; ring
  rw [h1mp, hp] at havg
  have hlin : (base32WeightA a b + base32WeightB a b) * kvVCtx a b ctx =
      base32WeightA a b * kvResA a b ctx + base32WeightB a b * kvResB a b ctx := by
    have := congrArg ((base32WeightA a b + base32WeightB a b) * ·) havg
    field_simp [hS] at this
    linarith
  dsimp [base32WeightA, base32WeightB] at hlin
  linarith

private def kvReachInv {x : Word} (a b c : Nat) (cfg : Config KVPairState Unit x 0) : Prop :=
  match cfg.q with
  | .fmtStart => cfg.pos.val = 0
  | .fmtA0 => cfg.pos.val = 1
  | .fmtA => 2 ≤ cfg.pos.val ∧ cfg.pos.val ≤ a + 1
  | .fmtB => a + 2 ≤ cfg.pos.val ∧ cfg.pos.val ≤ a + b + 1
  | .fmtC => a + b + 2 ≤ cfg.pos.val ∧ cfg.pos.val ≤ a + b + c + 1
  | .fmtRewind => cfg.pos.val ≤ a + b + c
  | .roundStart _ => cfg.pos.val = 0
  | .scanA _ k _ => (1 ≤ cfg.pos.val ∧ cfg.pos.val ≤ a) ∨ (cfg.pos.val = a + 1 ∧ k.val = 0)
  | .scanB _ k _ _ =>
    (a + 1 ≤ cfg.pos.val ∧ cfg.pos.val ≤ a + b) ∨ (cfg.pos.val = a + b + 1 ∧ k.val = 0)
  | .rewindRound _ _ _ => cfg.pos.val ≤ a + b
  | .rejCoin1 => cfg.pos.val = 0
  | .rejCoin2 => cfg.pos.val = 0
  | .accept => True
  | .reject => True

private def kvHarmonic {x : Word} (a b : Nat) (cfg : Config KVPairState Unit x 0) : ℚ :=
  match cfg.q with
  | .fmtStart | .fmtA0 | .fmtA | .fmtB | .fmtC | .fmtRewind => kvTargetP a b
  | .roundStart ctx => kvVCtx a b ctx
  | .scanA ctx k aAll =>
    if cfg.pos.val ≤ a then kvScanAVal a b ctx aAll (5 * (a - cfg.pos.val) + (5 - k.val))
    else kvScanAVal a b ctx aAll 0
  | .scanB ctx k aAll bAll =>
    if cfg.pos.val ≤ a + b then
      kvScanBVal a b ctx aAll bAll (5 * (a + b - cfg.pos.val) + (5 - k.val))
    else kvScanBVal a b ctx aAll bAll 0
  | .rewindRound ctx aAll bAll => kvRewindVal a b ctx aAll bAll
  | .rejCoin1 => (3 / 4 : ℚ) * kvTargetP a b
  | .rejCoin2 => (1 / 2 : ℚ) * kvTargetP a b
  | .accept => 1
  | .reject => 0

private theorem kvReachInv_step {x : Word} {a b c : Nat} (hf : IsBlockForm x a b c)
    (cfg : Config KVPairState Unit x 0) (coin : Bool) (hinv : kvReachInv a b c cfg) :
    kvReachInv a b c (kvPairCheckerTM.stepCoin cfg coin) := by
  obtain ⟨hlen, hr0, hrA, hrB, hrC, hrEnd⟩ := readInput_blockForm hf
  have ha := hf.1; have hb := hf.2.1
  cases hq : cfg.q with
  | accept => simp [PSpaceTM.stepCoin, kvPairCheckerTM, hq, kvReachInv]
  | reject => simp [PSpaceTM.stepCoin, kvPairCheckerTM, hq, kvReachInv]
  | fmtStart =>
    simp only [kvReachInv, hq] at hinv
    simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hinv, hr0,
      moveInput, moveFin, hlen, reduceCtorEq, or_self, ↓reduceIte, kvReachInv,
      show 0 + 1 ≤ a + b + c + 1 by omega, ↓reduceDIte]
  | fmtA0 =>
    simp only [kvReachInv, hq] at hinv
    have hread : readInput x cfg.pos.val = .sym false := hrA cfg.pos.val (by omega) (by omega)
    simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
      moveInput, moveFin, hlen, reduceCtorEq, or_self, ↓reduceIte, kvReachInv,
      show cfg.pos.val + 1 ≤ a + b + c + 1 by omega, ↓reduceDIte]
    omega
  | fmtA =>
    simp only [kvReachInv, hq] at hinv
    by_cases hle : cfg.pos.val ≤ a
    · have hread : readInput x cfg.pos.val = .sym false := hrA cfg.pos.val (by omega) hle
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        moveInput, moveFin, hlen, reduceCtorEq, or_self, ↓reduceIte, kvReachInv,
        show cfg.pos.val + 1 ≤ a + b + c + 1 by omega, ↓reduceDIte]
      omega
    · have heq : cfg.pos.val = a + 1 := by omega
      have hread : readInput x cfg.pos.val = .sym true := hrB cfg.pos.val (by omega) (by omega)
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        moveInput, moveFin, hlen, reduceCtorEq, or_self, ↓reduceIte, kvReachInv,
        show cfg.pos.val + 1 ≤ a + b + c + 1 by omega, ↓reduceDIte]
      omega
  | fmtB =>
    simp only [kvReachInv, hq] at hinv
    by_cases hle : cfg.pos.val ≤ a + b
    · have hread : readInput x cfg.pos.val = .sym true := hrB cfg.pos.val (by omega) hle
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        moveInput, moveFin, hlen, reduceCtorEq, or_self, ↓reduceIte, kvReachInv,
        show cfg.pos.val + 1 ≤ a + b + c + 1 by omega, ↓reduceDIte]
      omega
    · have heq : cfg.pos.val = a + b + 1 := by omega
      by_cases hc : c = 0
      · have hread : readInput x cfg.pos.val = .rightEnd := by rw [heq]; simpa [hc] using hrEnd
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
          moveInput, moveFin, reduceCtorEq, or_self, ↓reduceIte, kvReachInv]
        omega
      · have hread : readInput x cfg.pos.val = .sym false := hrC cfg.pos.val (by omega) (by omega)
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
          moveInput, moveFin, hlen, reduceCtorEq, or_self, ↓reduceIte, kvReachInv,
          show cfg.pos.val + 1 ≤ a + b + c + 1 by omega, ↓reduceDIte]
        exact ⟨by omega, trivial⟩
  | fmtC =>
    simp only [kvReachInv, hq] at hinv
    by_cases hle : cfg.pos.val ≤ a + b + c
    · have hread : readInput x cfg.pos.val = .sym false := hrC cfg.pos.val (by omega) hle
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        moveInput, moveFin, hlen, reduceCtorEq, or_self, ↓reduceIte, kvReachInv,
        show cfg.pos.val + 1 ≤ a + b + c + 1 by omega, ↓reduceDIte]
      exact ⟨by omega, trivial⟩
    · have heq : cfg.pos.val = a + b + c + 1 := by omega
      have hread : readInput x cfg.pos.val = .rightEnd := by rw [heq]; exact hrEnd
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        moveInput, moveFin, reduceCtorEq, or_self, ↓reduceIte, kvReachInv]
      omega
  | fmtRewind =>
    simp only [kvReachInv, hq] at hinv
    by_cases h0 : cfg.pos.val = 0
    · have hread : readInput x cfg.pos.val = .leftEnd := by rw [h0]; exact hr0
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        moveInput, moveFin, reduceCtorEq, or_self, ↓reduceIte, kvReachInv]
      exact h0
    · cases hread : readInput x cfg.pos.val with
      | leftEnd =>
        exfalso
        rcases Nat.lt_or_ge cfg.pos.val (a + 1) with h1 | h1
        · have := hrA cfg.pos.val (by omega) (by omega); rw [this] at hread; cases hread
        · rcases Nat.lt_or_ge cfg.pos.val (a + b + 1) with h2 | h2
          · have := hrB cfg.pos.val (by omega) (by omega); rw [this] at hread; cases hread
          · have := hrC cfg.pos.val (by omega) (by omega); rw [this] at hread; cases hread
      | sym _ =>
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
          moveInput, moveFin, reduceCtorEq, or_self, ↓reduceIte, kvReachInv]
        omega
      | rightEnd =>
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
          moveInput, moveFin, reduceCtorEq, or_self, ↓reduceIte, kvReachInv]
        omega
  | roundStart ctx =>
    simp only [kvReachInv, hq] at hinv
    simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hinv, hr0,
      moveInput, moveFin, hlen, reduceCtorEq, or_self, ↓reduceIte, kvReachInv,
      show 0 + 1 ≤ a + b + c + 1 by omega, ↓reduceDIte]
    left; omega
  | scanA ctx k aAll =>
    simp only [kvReachInv, hq] at hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨hpos, hk0⟩
    · have hread : readInput x cfg.pos.val = .sym false := hrA cfg.pos.val h1 h2
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        reduceCtorEq, or_self, ↓reduceIte]
      split_ifs with hk
      · simp only [kvReachInv, moveInput, moveFin]; left; exact ⟨h1, h2⟩
      · simp only [kvReachInv, moveInput, moveFin, hlen,
          show cfg.pos.val + 1 ≤ a + b + c + 1 by omega, ↓reduceDIte]
        by_cases hlast : cfg.pos.val + 1 ≤ a
        · left; omega
        · right; exact ⟨by omega, trivial⟩
    · have hread : readInput x cfg.pos.val = .sym true := hrB cfg.pos.val (by omega) (by omega)
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        reduceCtorEq, or_self, ↓reduceIte, kvReachInv, moveInput, moveFin]
      left; omega
  | scanB ctx k aAll bAll =>
    simp only [kvReachInv, hq] at hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨hpos, hk0⟩
    · have hread : readInput x cfg.pos.val = .sym true := hrB cfg.pos.val h1 h2
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        reduceCtorEq, or_self, ↓reduceIte]
      split_ifs with hk
      · simp only [kvReachInv, moveInput, moveFin]; left; exact ⟨h1, h2⟩
      · simp only [kvReachInv, moveInput, moveFin, hlen,
          show cfg.pos.val + 1 ≤ a + b + c + 1 by omega, ↓reduceDIte]
        by_cases hlast : cfg.pos.val + 1 ≤ a + b
        · left; omega
        · right; exact ⟨by omega, trivial⟩
    · have hread : readInput x cfg.pos.val = .sym false ∨ readInput x cfg.pos.val = .rightEnd := by
        by_cases hc : c = 0
        · right; rw [hpos]; simpa [hc] using hrEnd
        · left; exact hrC cfg.pos.val (by omega) (by omega)
      rcases hread with hr | hr <;>
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hr,
          reduceCtorEq, or_self, ↓reduceIte, kvReachInv, moveInput, moveFin] <;> omega
  | rewindRound ctx aAll bAll =>
    simp only [kvReachInv, hq] at hinv
    by_cases h0 : cfg.pos.val = 0
    · have hread : readInput x cfg.pos.val = .leftEnd := by rw [h0]; exact hr0
      have hsc : kvPairCheckerTM.stepCoin cfg coin =
          applyTransition cfg (kvPairStep (.rewindRound ctx aAll bAll) .leftEnd () coin) := by
        simp [PSpaceTM.stepCoin, kvPairCheckerTM, hq, hread]
      rw [hsc]
      by_cases heq : (aAll == bAll) = true
      · simp [kvPairStep, applyTransition, heq, kvReachInv, moveInput, moveFin, h0]
      · cases ctx with
        | first => simp [kvPairStep, applyTransition, heq, kvReachInv, moveInput, moveFin, h0]
        | second prev =>
          by_cases hne : (bAll != prev) = true <;>
            simp [kvPairStep, applyTransition, heq, hne, kvReachInv, moveInput, moveFin, h0]
    · cases hread : readInput x cfg.pos.val with
      | leftEnd =>
        exfalso
        rcases Nat.lt_or_ge cfg.pos.val (a + 1) with h1 | h1
        · have := hrA cfg.pos.val (by omega) (by omega); rw [this] at hread; cases hread
        · have := hrB cfg.pos.val (by omega) (by omega); rw [this] at hread; cases hread
      | sym _ =>
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
          reduceCtorEq, or_self, ↓reduceIte, kvReachInv, moveInput, moveFin]
        omega
      | rightEnd =>
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
          reduceCtorEq, or_self, ↓reduceIte, kvReachInv, moveInput, moveFin]
        omega
  | rejCoin1 =>
    simp only [kvReachInv, hq] at hinv
    cases coin <;> simp [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq,
      kvReachInv, moveInput, moveFin, hinv]
  | rejCoin2 =>
    simp only [kvReachInv, hq] at hinv
    cases coin <;> simp [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq,
      kvReachInv, moveInput, moveFin, hinv]

private theorem kvHarmonic_bounds {x : Word} {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (cfg : Config KVPairState Unit x 0) :
    0 ≤ kvHarmonic a b cfg ∧ kvHarmonic a b cfg ≤ 1 := by
  obtain ⟨hP0, hP1⟩ := kvTargetP_bounds ha hb
  have hrew : ∀ ctx aAll bAll,
      0 ≤ kvRewindVal a b ctx aAll bAll ∧ kvRewindVal a b ctx aAll bAll ≤ 1 := by
    intro ctx aAll bAll
    obtain ⟨hv0, hv1⟩ := kvVCtx_bounds ha hb ctx
    obtain ⟨hA0, hA1, hB0, hB1⟩ := kvRes_bounds ha hb ctx
    dsimp [kvRewindVal]
    split_ifs <;> exact ⟨by assumption, by assumption⟩
  have hscanB : ∀ ctx aAll bAll rem,
      0 ≤ kvScanBVal a b ctx aAll bAll rem ∧ kvScanBVal a b ctx aAll bAll rem ≤ 1 := by
    intro ctx aAll bAll rem
    obtain ⟨hT0, hT1⟩ := hrew ctx aAll true
    obtain ⟨hF0, hF1⟩ := hrew ctx aAll false
    have hp0 : 0 ≤ (1 / 2 : ℚ) ^ rem := by positivity
    have hp1 : (1 / 2 : ℚ) ^ rem ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [kvScanBVal]
    split_ifs
    · constructor <;> nlinarith
    · exact ⟨hF0, hF1⟩
  have hscanA : ∀ ctx aAll rem,
      0 ≤ kvScanAVal a b ctx aAll rem ∧ kvScanAVal a b ctx aAll rem ≤ 1 := by
    intro ctx aAll rem
    obtain ⟨hT0, hT1⟩ := hscanB ctx true true (5 * b)
    obtain ⟨hF0, hF1⟩ := hscanB ctx false true (5 * b)
    have hp0 : 0 ≤ (1 / 2 : ℚ) ^ rem := by positivity
    have hp1 : (1 / 2 : ℚ) ^ rem ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [kvScanAVal]
    split_ifs
    · constructor <;> nlinarith
    · exact ⟨hF0, hF1⟩
  cases hq : cfg.q with
  | fmtStart | fmtA0 | fmtA | fmtB | fmtC | fmtRewind =>
    simp [kvHarmonic, hq]; exact ⟨hP0, hP1⟩
  | roundStart ctx =>
    simp [kvHarmonic, hq]; exact kvVCtx_bounds ha hb ctx
  | scanA ctx k aAll =>
    simp only [kvHarmonic, hq]; split_ifs <;> exact hscanA ctx aAll _
  | scanB ctx k aAll bAll =>
    simp only [kvHarmonic, hq]; split_ifs <;> exact hscanB ctx aAll bAll _
  | rewindRound ctx aAll bAll =>
    simp [kvHarmonic, hq]; exact hrew ctx aAll bAll
  | rejCoin1 => simp [kvHarmonic, hq]; constructor <;> linarith
  | rejCoin2 => simp [kvHarmonic, hq]; constructor <;> linarith
  | accept => simp [kvHarmonic, hq]
  | reject => simp [kvHarmonic, hq]

private theorem kvHarmonic_avg {x : Word} {a b c : Nat} (hf : IsBlockForm x a b c)
    (cfg : Config KVPairState Unit x 0) (hinv : kvReachInv a b c cfg)
    (hna : cfg.q ≠ .accept) (hnr : cfg.q ≠ .reject) :
    (kvHarmonic a b (kvPairCheckerTM.stepCoin cfg false) +
      kvHarmonic a b (kvPairCheckerTM.stepCoin cfg true)) / 2 = kvHarmonic a b cfg := by
  obtain ⟨hlen, hr0, hrA, hrB, hrC, hrEnd⟩ := readInput_blockForm hf
  have ha := hf.1; have hb := hf.2.1
  cases hq : cfg.q with
  | accept => exact (hna hq).elim
  | reject => exact (hnr hq).elim
  | fmtStart =>
    simp only [kvReachInv, hq] at hinv
    simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hinv, hr0,
      reduceCtorEq, or_self, ↓reduceIte, kvHarmonic]
    ring
  | fmtA0 =>
    simp only [kvReachInv, hq] at hinv
    have hread : readInput x cfg.pos.val = .sym false := hrA cfg.pos.val (by omega) (by omega)
    simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
      reduceCtorEq, or_self, ↓reduceIte, kvHarmonic]
    ring
  | fmtA =>
    simp only [kvReachInv, hq] at hinv
    by_cases hle : cfg.pos.val ≤ a
    · have hread : readInput x cfg.pos.val = .sym false := hrA cfg.pos.val (by omega) hle
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        reduceCtorEq, or_self, ↓reduceIte, kvHarmonic]
      ring
    · have hread : readInput x cfg.pos.val = .sym true := hrB cfg.pos.val (by omega) (by omega)
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        reduceCtorEq, or_self, ↓reduceIte, kvHarmonic]
      ring
  | fmtB =>
    simp only [kvReachInv, hq] at hinv
    by_cases hle : cfg.pos.val ≤ a + b
    · have hread : readInput x cfg.pos.val = .sym true := hrB cfg.pos.val (by omega) hle
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        reduceCtorEq, or_self, ↓reduceIte, kvHarmonic]
      ring
    · by_cases hc : c = 0
      · have hread : readInput x cfg.pos.val = .rightEnd := by
          rw [show cfg.pos.val = a + b + 1 by omega]; simpa [hc] using hrEnd
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
          reduceCtorEq, or_self, ↓reduceIte, kvHarmonic]
        ring
      · have hread : readInput x cfg.pos.val = .sym false := hrC cfg.pos.val (by omega) (by omega)
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
          reduceCtorEq, or_self, ↓reduceIte, kvHarmonic]
        ring
  | fmtC =>
    simp only [kvReachInv, hq] at hinv
    by_cases hle : cfg.pos.val ≤ a + b + c
    · have hread : readInput x cfg.pos.val = .sym false := hrC cfg.pos.val (by omega) hle
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        reduceCtorEq, or_self, ↓reduceIte, kvHarmonic]
      ring
    · have hread : readInput x cfg.pos.val = .rightEnd := by
        rw [show cfg.pos.val = a + b + c + 1 by omega]; exact hrEnd
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        reduceCtorEq, or_self, ↓reduceIte, kvHarmonic]
      ring
  | fmtRewind =>
    simp only [kvReachInv, hq] at hinv
    by_cases h0 : cfg.pos.val = 0
    · have hread : readInput x cfg.pos.val = .leftEnd := by rw [h0]; exact hr0
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        reduceCtorEq, or_self, ↓reduceIte, kvHarmonic, kvVCtx]
      ring
    · cases hread : readInput x cfg.pos.val with
      | leftEnd =>
        exfalso
        rcases Nat.lt_or_ge cfg.pos.val (a + 1) with h1 | h1
        · have := hrA cfg.pos.val (by omega) (by omega); rw [this] at hread; cases hread
        · rcases Nat.lt_or_ge cfg.pos.val (a + b + 1) with h2 | h2
          · have := hrB cfg.pos.val (by omega) (by omega); rw [this] at hread; cases hread
          · have := hrC cfg.pos.val (by omega) (by omega); rw [this] at hread; cases hread
      | sym _ =>
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
          reduceCtorEq, or_self, ↓reduceIte, kvHarmonic]
        ring
      | rightEnd =>
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
          reduceCtorEq, or_self, ↓reduceIte, kvHarmonic]
        ring
  | roundStart ctx =>
    simp only [kvReachInv, hq] at hinv
    simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hinv, hr0,
      reduceCtorEq, or_self, ↓reduceIte, kvHarmonic, moveInput, moveFin, hlen]
    have h1le : 1 ≤ a + b + c + 1 := by omega
    simp only [h1le, ↓reduceDIte, ha, ↓reduceIte]
    have hrem : 5 * (a - 1) + (5 - 0) = 5 * a := by omega
    rw [hrem, kvScanAVal_full ha hb ctx]
    ring
  | scanA ctx k aAll =>
    simp only [kvReachInv, hq] at hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨hpos, hk0⟩
    · have hread : readInput x cfg.pos.val = .sym false := hrA cfg.pos.val h1 h2
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        reduceCtorEq, or_self, ↓reduceIte]
      by_cases hk : k.val < 4
      · simp only [hk, ↓reduceDIte, kvHarmonic, hq, moveInput, moveFin, h2, ↓reduceIte,
          Bool.and_false, Bool.and_true]
        have hrem : 5 * (a - cfg.pos.val) + (5 - k.val) =
            (5 * (a - cfg.pos.val) + (5 - (k.val + 1))) + 1 := by omega
        rw [hrem]
        cases aAll with | false => simp [kvScanAVal] | true => simp [kvScanAVal, pow_succ']; ring
      · have hk4 : k.val = 4 := by omega
        have hlt : cfg.pos.val + 1 ≤ a + b + c + 1 := by omega
        simp only [hk, ↓reduceDIte, kvHarmonic, hq, moveInput, moveFin, hlen, hlt,
          Bool.and_false, Bool.and_true, h2, ↓reduceIte]
        by_cases hlast : cfg.pos.val + 1 ≤ a
        · simp only [hlast, ↓reduceIte]
          have hrem : 5 * (a - cfg.pos.val) + (5 - k.val) =
              (5 * (a - (cfg.pos.val + 1)) + (5 - 0)) + 1 := by omega
          rw [hrem]
          cases aAll with | false => simp [kvScanAVal] | true => simp [kvScanAVal, pow_succ']; ring
        · simp only [hlast, ↓reduceIte]
          have hrem : 5 * (a - cfg.pos.val) + (5 - k.val) = 1 := by omega
          rw [hrem]
          cases aAll with | false => simp [kvScanAVal] | true => simp [kvScanAVal]; ring
    · have hread : readInput x cfg.pos.val = .sym true := hrB cfg.pos.val (by omega) (by omega)
      have hna_pos : ¬ cfg.pos.val ≤ a := by omega
      have hle_ab : cfg.pos.val ≤ a + b := by omega
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        reduceCtorEq, or_self, ↓reduceIte, kvHarmonic, moveInput, moveFin, hna_pos, hle_ab,
        ↓reduceIte]
      have hremB : 5 * (a + b - cfg.pos.val) + (5 - 0) = 5 * b := by omega
      rw [hremB]
      cases aAll <;> simp [kvScanAVal]
  | scanB ctx k aAll bAll =>
    simp only [kvReachInv, hq] at hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨hpos, hk0⟩
    · have hread : readInput x cfg.pos.val = .sym true := hrB cfg.pos.val h1 h2
      simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
        reduceCtorEq, or_self, ↓reduceIte]
      by_cases hk : k.val < 4
      · simp only [hk, ↓reduceDIte, kvHarmonic, hq, moveInput, moveFin, h2, ↓reduceIte,
          Bool.and_false, Bool.and_true]
        have hrem : 5 * (a + b - cfg.pos.val) + (5 - k.val) =
            (5 * (a + b - cfg.pos.val) + (5 - (k.val + 1))) + 1 := by omega
        rw [hrem]
        cases bAll with | false => simp [kvScanBVal] | true => simp [kvScanBVal, pow_succ']; ring
      · have hk4 : k.val = 4 := by omega
        have hlt : cfg.pos.val + 1 ≤ a + b + c + 1 := by omega
        simp only [hk, ↓reduceDIte, kvHarmonic, hq, moveInput, moveFin, hlen, hlt,
          Bool.and_false, Bool.and_true, h2, ↓reduceIte]
        by_cases hlast : cfg.pos.val + 1 ≤ a + b
        · simp only [hlast, ↓reduceIte]
          have hrem : 5 * (a + b - cfg.pos.val) + (5 - k.val) =
              (5 * (a + b - (cfg.pos.val + 1)) + (5 - 0)) + 1 := by omega
          rw [hrem]
          cases bAll with | false => simp [kvScanBVal] | true => simp [kvScanBVal, pow_succ']; ring
        · simp only [hlast, ↓reduceIte]
          have hrem : 5 * (a + b - cfg.pos.val) + (5 - k.val) = 1 := by omega
          rw [hrem]
          cases bAll with | false => simp [kvScanBVal] | true => simp [kvScanBVal]; ring
    · have hread : readInput x cfg.pos.val = .sym false ∨ readInput x cfg.pos.val = .rightEnd := by
        by_cases hc : c = 0
        · right; rw [hpos]; simpa [hc] using hrEnd
        · left; exact hrC cfg.pos.val (by omega) (by omega)
      have hnab : ¬ cfg.pos.val ≤ a + b := by omega
      rcases hread with hr | hr <;>
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hr,
          reduceCtorEq, or_self, ↓reduceIte, kvHarmonic, hnab] <;>
        cases bAll <;> simp [kvScanBVal]
  | rewindRound ctx aAll bAll =>
    simp only [kvReachInv, hq] at hinv
    by_cases h0 : cfg.pos.val = 0
    · have hread : readInput x cfg.pos.val = .leftEnd := by rw [h0]; exact hr0
      have hst : ∀ b : Bool, kvPairCheckerTM.stepCoin cfg b =
          applyTransition cfg (kvPairStep (.rewindRound ctx aAll bAll) .leftEnd () b) := by
        intro b
        simp [PSpaceTM.stepCoin, kvPairCheckerTM, hq, hread]
      rw [hst false, hst true]
      by_cases heq : (aAll == bAll) = true
      · simp [kvPairStep, applyTransition, heq, kvHarmonic, hq, kvRewindVal]
      · simp only [kvPairStep, applyTransition, heq, Bool.false_eq_true, ↓reduceIte,
          kvHarmonic, hq, kvRewindVal]
        cases ctx with
        | first =>
          cases bAll <;> simp [kvResA, kvResB]
        | second prev =>
          cases prev <;> cases bAll <;> simp [kvResA, kvResB]
    · cases hread : readInput x cfg.pos.val with
      | leftEnd =>
        exfalso
        rcases Nat.lt_or_ge cfg.pos.val (a + 1) with h1 | h1
        · have := hrA cfg.pos.val (by omega) (by omega); rw [this] at hread; cases hread
        · have := hrB cfg.pos.val (by omega) (by omega); rw [this] at hread; cases hread
      | sym _ =>
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
          reduceCtorEq, or_self, ↓reduceIte, kvHarmonic]
        ring
      | rightEnd =>
        simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hread,
          reduceCtorEq, or_self, ↓reduceIte, kvHarmonic]
        ring
  | rejCoin1 =>
    simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq,
      reduceCtorEq, or_self, ↓reduceIte, kvHarmonic, kvVCtx]
    ring
  | rejCoin2 =>
    simp only [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq,
      reduceCtorEq, or_self, ↓reduceIte, kvHarmonic, kvVCtx]
    ring

private theorem kvPairCheckerTM_upper_bounds {x : Word} {a b c : Nat} (hf : IsBlockForm x a b c) :
    kvPairCheckerTM.AccProbLe 0 x (kvTargetP a b) ∧
    kvPairCheckerTM.RejProbLe 0 x (1 - kvTargetP a b) := by
  have ha := hf.1; have hb := hf.2.1
  have hacc : ∀ (t : Nat) (cfg : Config KVPairState Unit x 0),
      kvReachInv a b c cfg → kvPairCheckerTM.probInSteps t cfg ≤ kvHarmonic a b cfg := by
    intro t
    induction t with
    | zero =>
      intro cfg _
      by_cases h1 : cfg.q = .accept
      · rw [kvPairCheckerTM.probInSteps_of_accept 0 h1]; simp [kvHarmonic, h1]
      · have h0 : kvPairCheckerTM.probInSteps 0 cfg = 0 := by
          simp [PSpaceTM.probInSteps, kvPairCheckerTM, h1]
        rw [h0]; exact (kvHarmonic_bounds ha hb cfg).1
    | succ t ih =>
      intro cfg hinv
      by_cases h1 : cfg.q = .accept
      · rw [kvPairCheckerTM.probInSteps_of_accept (t + 1) h1]; simp [kvHarmonic, h1]
      · by_cases h2 : cfg.q = .reject
        · rw [kvPairCheckerTM.probInSteps_of_reject (t + 1) h2]
          exact (kvHarmonic_bounds ha hb cfg).1
        · rw [kvPairCheckerTM.probInSteps_succ_of_nonhalt t h1 h2]
          have hF := ih (kvPairCheckerTM.stepCoin cfg false) (kvReachInv_step hf cfg false hinv)
          have hT := ih (kvPairCheckerTM.stepCoin cfg true) (kvReachInv_step hf cfg true hinv)
          have havg := kvHarmonic_avg hf cfg hinv h1 h2
          linarith
  have hrej : ∀ (t : Nat) (cfg : Config KVPairState Unit x 0),
      kvReachInv a b c cfg → kvPairCheckerTM.rejInSteps t cfg ≤ 1 - kvHarmonic a b cfg := by
    intro t
    induction t with
    | zero =>
      intro cfg _
      by_cases h1 : cfg.q = .reject
      · rw [kvPairCheckerTM.rejInSteps_of_reject 0 h1]; simp [kvHarmonic, h1]
      · have h0 : kvPairCheckerTM.rejInSteps 0 cfg = 0 := by
          simp [PSpaceTM.rejInSteps, kvPairCheckerTM, h1]
        rw [h0]; linarith [(kvHarmonic_bounds ha hb cfg).2]
    | succ t ih =>
      intro cfg hinv
      by_cases h1 : cfg.q = .reject
      · rw [kvPairCheckerTM.rejInSteps_of_reject (t + 1) h1]; simp [kvHarmonic, h1]
      · by_cases h2 : cfg.q = .accept
        · rw [kvPairCheckerTM.rejInSteps_of_accept (t + 1) h2]
          linarith [(kvHarmonic_bounds ha hb cfg).2]
        · rw [kvPairCheckerTM.rejInSteps_succ_of_nonhalt t h2 h1]
          have hF := ih (kvPairCheckerTM.stepCoin cfg false) (kvReachInv_step hf cfg false hinv)
          have hT := ih (kvPairCheckerTM.stepCoin cfg true) (kvReachInv_step hf cfg true hinv)
          have havg := kvHarmonic_avg hf cfg hinv h2 h1
          linarith
  have hinit : kvReachInv a b c (kvPairCheckerTM.initCfg x 0) := by
    simp [kvReachInv, PSpaceTM.initCfg, kvPairCheckerTM]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · simpa [kvHarmonic, PSpaceTM.initCfg, kvPairCheckerTM] using hacc t _ hinit
  · simpa [kvHarmonic, PSpaceTM.initCfg, kvPairCheckerTM] using hrej t _ hinit

private theorem kvStep_reaches {x : Word} (cfg : Config KVPairState Unit x 0) (coin : Bool)
    (hna : cfg.q ≠ .accept) (hnr : cfg.q ≠ .reject) :
    kvPairCheckerTM.toNSpaceTM.StepRel cfg (kvPairCheckerTM.stepCoin cfg coin) := by
  refine ⟨hna, hnr, kvPairCheckerTM.step cfg.q (readInput x cfg.pos.val) (cfg.wtape cfg.wpos) coin,
    ?_, ?_⟩
  · cases coin <;> simp [PSpaceTM.toNSpaceTM]
  · simp [PSpaceTM.stepCoin, kvPairCheckerTM, hna, hnr]

private theorem kvPairCheckerTM_reaches_halt_block {x : Word} {a b c : Nat}
    (hf : IsBlockForm x a b c) :
    ∀ cfg : Config KVPairState Unit x 0, kvReachInv a b c cfg →
      ∃ h : Config KVPairState Unit x 0,
        kvPairCheckerTM.toNSpaceTM.ReachesIn (2 * (a + b + c) + 25 * (a + b) + 40) cfg h ∧
        (h.q = .accept ∨ h.q = .reject) := by
  obtain ⟨hlen, hr0, hrA, hrB, hrC, hrEnd⟩ := readInput_blockForm hf
  have ha := hf.1; have hb := hf.2.1
  let step1 : ∀ (cfg : Config KVPairState Unit x 0) (coin : Bool),
      cfg.q ≠ .accept → cfg.q ≠ .reject →
      kvPairCheckerTM.toNSpaceTM.ReachesIn 1 cfg (kvPairCheckerTM.stepCoin cfg coin) :=
    fun cfg coin h1 h2 => .step (kvStep_reaches cfg coin h1 h2) (.refl 0 _)
  -- Helper: from `rewindRound ctx aAll bAll` at any `p ≤ a + b`, reaches `pos = 0` in `p` steps.
  have hrewind : ∀ (ctx : RoundCtx) (aAll bAll : Bool) (p : Nat) (hp : p ≤ a + b)
      (cfg : Config KVPairState Unit x 0),
      cfg.q = .rewindRound ctx aAll bAll → cfg.pos.val = p →
      ∃ cfg0 : Config KVPairState Unit x 0,
        kvPairCheckerTM.toNSpaceTM.ReachesIn p cfg cfg0 ∧
        cfg0.q = .rewindRound ctx aAll bAll ∧ cfg0.pos.val = 0 := by
    intro ctx aAll bAll p
    induction p with
    | zero => intro _ cfg hq hpos; exact ⟨cfg, .refl 0 cfg, hq, hpos⟩
    | succ p ih =>
      intro hp cfg hq hpos
      have hread : readInput x cfg.pos.val ≠ .leftEnd := by
        rcases Nat.lt_or_ge cfg.pos.val (a + 1) with h1 | h1
        · rw [hrA cfg.pos.val (by omega) (by omega)]; decide
        · rw [hrB cfg.pos.val (by omega) (by omega)]; decide
      have hs := step1 cfg false (by simp [hq]) (by simp [hq])
      set next := kvPairCheckerTM.stepCoin cfg false
      have hnq : next.q = .rewindRound ctx aAll bAll := by
        dsimp [next, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition]
        rw [hq]
        cases hr : readInput x cfg.pos.val with
        | leftEnd => exact (hread hr).elim
        | sym _ => rfl
        | rightEnd => rfl
      have hnp : next.pos.val = p := by
        dsimp [next, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition]
        rw [hq]
        cases hr : readInput x cfg.pos.val with
        | leftEnd => exact (hread hr).elim
        | sym _ => simp [kvPairStep, moveInput, moveFin, hpos]
        | rightEnd => simp [kvPairStep, moveInput, moveFin, hpos]
      obtain ⟨cfg0, hr0', hq0, hp0⟩ := ih (by omega) next hnq hnp
      exact ⟨cfg0, by simpa [Nat.add_comm] using kvPairCheckerTM.toNSpaceTM.reachesIn_trans hs hr0',
        hq0, hp0⟩
  -- Helper: from `scanB ctx k aAll bAll` at `a + 1 ≤ pos ≤ a + b + 1`, reaches `rewindRound` at `pos = a + b`.
  have hscanB_to_rew : ∀ (ctx : RoundCtx) (aAll : Bool) (rem : Nat)
      (cfg : Config KVPairState Unit x 0) (k : Fin 5) (bAll : Bool),
      cfg.q = .scanB ctx k aAll bAll →
      ((a + 1 ≤ cfg.pos.val ∧ cfg.pos.val ≤ a + b ∧
          rem = 5 * (a + b - cfg.pos.val) + (5 - k.val)) ∨
        (cfg.pos.val = a + b + 1 ∧ k.val = 0 ∧ rem = 0)) →
      ∀ (wantB : Bool), (wantB = true → bAll = true) →
      ∃ cfg1 : Config KVPairState Unit x 0,
        kvPairCheckerTM.toNSpaceTM.ReachesIn (rem + 1) cfg cfg1 ∧
        cfg1.q = .rewindRound ctx aAll (if rem = 0 then bAll else wantB) ∧
        cfg1.pos.val = a + b := by
    intro ctx aAll rem
    induction rem with
    | zero =>
      intro cfg k bAll hq hpos wantB _
      have hpeq : cfg.pos.val = a + b + 1 := by omega
      have hread : readInput x cfg.pos.val = .sym false ∨ readInput x cfg.pos.val = .rightEnd := by
        by_cases hc : c = 0
        · right; rw [hpeq]; simpa [hc] using hrEnd
        · left; exact hrC cfg.pos.val (by omega) (by omega)
      have hs := step1 cfg false (by simp [hq]) (by simp [hq])
      have hsc : kvPairCheckerTM.stepCoin cfg false =
          applyTransition cfg (.rewindRound ctx aAll bAll, (), .left, .stay) := by
        rcases hread with hr | hr <;>
          simp [PSpaceTM.stepCoin, kvPairCheckerTM, hq, hr, kvPairStep]
      refine ⟨kvPairCheckerTM.stepCoin cfg false, hs, ?_, ?_⟩
      · rw [hsc]; rfl
      · rw [hsc]; simp [applyTransition, moveInput, moveFin, hpeq]
    | succ rem ih =>
      intro cfg k bAll hq hpos wantB hw
      rcases hpos with ⟨h1, h2, hrem⟩ | ⟨_, _, h0⟩
      · have hread : readInput x cfg.pos.val = .sym true := hrB cfg.pos.val h1 h2
        have hs := step1 cfg wantB (by simp [hq]) (by simp [hq])
        set next := kvPairCheckerTM.stepCoin cfg wantB
        by_cases hk : k.val < 4
        · have hsc : next = applyTransition cfg
              (.scanB ctx ⟨k.val + 1, by omega⟩ aAll (bAll && wantB), (), .stay, .stay) := by
            simp [next, PSpaceTM.stepCoin, kvPairCheckerTM, hq, hread, kvPairStep, hk]
          have hnq : next.q = .scanB ctx ⟨k.val + 1, by omega⟩ aAll (bAll && wantB) := by
            rw [hsc]; rfl
          have hnp : next.pos.val = cfg.pos.val := by
            rw [hsc]; rfl
          have hb_next : wantB = true → (bAll && wantB) = true := fun h => by simp [hw h, h]
          obtain ⟨cfg1, hr1, hq1, hp1⟩ :=
            ih next ⟨k.val + 1, by omega⟩ (bAll && wantB) hnq
              (Or.inl ⟨by omega, by omega, by dsimp; omega⟩) wantB hb_next
          refine ⟨cfg1, ?_, ?_, hp1⟩
          · have := kvPairCheckerTM.toNSpaceTM.reachesIn_trans hs hr1
            simpa [Nat.add_comm, Nat.add_left_comm] using this
          · rw [hq1]; by_cases hrz : rem = 0
            · simp [hrz]; cases wantB
              · simp
              · simp [hw rfl]
            · simp [hrz]
        · have hk4 : k.val = 4 := by omega
          have hlt : cfg.pos.val + 1 ≤ a + b + c + 1 := by omega
          have hsc : next = applyTransition cfg
              (.scanB ctx ⟨0, by decide⟩ aAll (bAll && wantB), (), .right, .stay) := by
            simp [next, PSpaceTM.stepCoin, kvPairCheckerTM, hq, hread, kvPairStep, hk]
          have hnq : next.q = .scanB ctx ⟨0, by decide⟩ aAll (bAll && wantB) := by
            rw [hsc]; rfl
          have hnp : next.pos.val = cfg.pos.val + 1 := by
            rw [hsc]; simp [applyTransition, moveInput, moveFin, hlen, hlt]
          have hb_next : wantB = true → (bAll && wantB) = true := fun h => by simp [hw h, h]
          have hinv' : (a + 1 ≤ next.pos.val ∧ next.pos.val ≤ a + b ∧
              rem = 5 * (a + b - next.pos.val) + (5 - 0)) ∨
              (next.pos.val = a + b + 1 ∧ 0 = 0 ∧ rem = 0) := by
            by_cases hlast : cfg.pos.val + 1 ≤ a + b
            · left; omega
            · right; omega
          obtain ⟨cfg1, hr1, hq1, hp1⟩ :=
            ih next ⟨0, by decide⟩ (bAll && wantB) hnq hinv' wantB hb_next
          refine ⟨cfg1, ?_, ?_, hp1⟩
          · have := kvPairCheckerTM.toNSpaceTM.reachesIn_trans hs hr1
            simpa [Nat.add_comm, Nat.add_left_comm] using this
          · rw [hq1]; by_cases hrz : rem = 0
            · simp [hrz]; cases wantB
              · simp
              · simp [hw rfl]
            · simp [hrz]
      · omega
  -- Helper: from `scanA ctx k aAll` at `1 ≤ pos ≤ a + 1`, reaches `scanB ctx 0 _ true` at `pos = a + 1`.
  have hscanA_to_B : ∀ (ctx : RoundCtx) (rem : Nat)
      (cfg : Config KVPairState Unit x 0) (k : Fin 5) (aAll : Bool),
      cfg.q = .scanA ctx k aAll →
      ((1 ≤ cfg.pos.val ∧ cfg.pos.val ≤ a ∧
          rem = 5 * (a - cfg.pos.val) + (5 - k.val)) ∨
        (cfg.pos.val = a + 1 ∧ k.val = 0 ∧ rem = 0)) →
      ∀ (wantA : Bool), (wantA = true → aAll = true) →
      ∃ cfg1 : Config KVPairState Unit x 0,
        kvPairCheckerTM.toNSpaceTM.ReachesIn (rem + 1) cfg cfg1 ∧
        cfg1.q = .scanB ctx ⟨0, by decide⟩ (if rem = 0 then aAll else wantA) true ∧
        cfg1.pos.val = a + 1 := by
    intro ctx rem
    induction rem with
    | zero =>
      intro cfg k aAll hq hpos wantA _
      have hpeq : cfg.pos.val = a + 1 := by omega
      have hread : readInput x cfg.pos.val = .sym true := hrB cfg.pos.val (by omega) (by omega)
      have hs := step1 cfg false (by simp [hq]) (by simp [hq])
      have hsc : kvPairCheckerTM.stepCoin cfg false =
          applyTransition cfg (.scanB ctx ⟨0, by decide⟩ aAll true, (), .stay, .stay) := by
        simp [PSpaceTM.stepCoin, kvPairCheckerTM, hq, hread, kvPairStep]
      refine ⟨kvPairCheckerTM.stepCoin cfg false, hs, ?_, ?_⟩
      · rw [hsc]; rfl
      · rw [hsc]; simp [applyTransition, moveInput, moveFin, hpeq]
    | succ rem ih =>
      intro cfg k aAll hq hpos wantA hw
      rcases hpos with ⟨h1, h2, hrem⟩ | ⟨_, _, h0⟩
      · have hread : readInput x cfg.pos.val = .sym false := hrA cfg.pos.val h1 h2
        have hs := step1 cfg wantA (by simp [hq]) (by simp [hq])
        set next := kvPairCheckerTM.stepCoin cfg wantA
        by_cases hk : k.val < 4
        · have hsc : next = applyTransition cfg
              (.scanA ctx ⟨k.val + 1, by omega⟩ (aAll && wantA), (), .stay, .stay) := by
            simp [next, PSpaceTM.stepCoin, kvPairCheckerTM, hq, hread, kvPairStep, hk]
          have hnq : next.q = .scanA ctx ⟨k.val + 1, by omega⟩ (aAll && wantA) := by
            rw [hsc]; rfl
          have hnp : next.pos.val = cfg.pos.val := by
            rw [hsc]; rfl
          have ha_next : wantA = true → (aAll && wantA) = true := fun h => by simp [hw h, h]
          obtain ⟨cfg1, hr1, hq1, hp1⟩ :=
            ih next ⟨k.val + 1, by omega⟩ (aAll && wantA) hnq
              (Or.inl ⟨by omega, by omega, by dsimp; omega⟩) wantA ha_next
          refine ⟨cfg1, ?_, ?_, hp1⟩
          · have := kvPairCheckerTM.toNSpaceTM.reachesIn_trans hs hr1
            simpa [Nat.add_comm, Nat.add_left_comm] using this
          · rw [hq1]; by_cases hrz : rem = 0
            · simp [hrz]; cases wantA
              · simp
              · simp [hw rfl]
            · simp [hrz]
        · have hk4 : k.val = 4 := by omega
          have hlt : cfg.pos.val + 1 ≤ a + b + c + 1 := by omega
          have hsc : next = applyTransition cfg
              (.scanA ctx ⟨0, by decide⟩ (aAll && wantA), (), .right, .stay) := by
            simp [next, PSpaceTM.stepCoin, kvPairCheckerTM, hq, hread, kvPairStep, hk]
          have hnq : next.q = .scanA ctx ⟨0, by decide⟩ (aAll && wantA) := by
            rw [hsc]; rfl
          have hnp : next.pos.val = cfg.pos.val + 1 := by
            rw [hsc]; simp [applyTransition, moveInput, moveFin, hlen, hlt]
          have ha_next : wantA = true → (aAll && wantA) = true := fun h => by simp [hw h, h]
          have hinv' : (1 ≤ next.pos.val ∧ next.pos.val ≤ a ∧
              rem = 5 * (a - next.pos.val) + (5 - 0)) ∨
              (next.pos.val = a + 1 ∧ 0 = 0 ∧ rem = 0) := by
            by_cases hlast : cfg.pos.val + 1 ≤ a
            · left; omega
            · right; omega
          obtain ⟨cfg1, hr1, hq1, hp1⟩ :=
            ih next ⟨0, by decide⟩ (aAll && wantA) hnq hinv' wantA ha_next
          refine ⟨cfg1, ?_, ?_, hp1⟩
          · have := kvPairCheckerTM.toNSpaceTM.reachesIn_trans hs hr1
            simpa [Nat.add_comm, Nat.add_left_comm] using this
          · rw [hq1]; by_cases hrz : rem = 0
            · simp [hrz]; cases wantA
              · simp
              · simp [hw rfl]
            · simp [hrz]
      · omega
  -- Helper: from `roundStart (.second prev)` at `pos = 0`, reaches `.accept` in `6*(a+b)+4` steps.
  have hsecond_halt : ∀ (prev : Bool) (cfg : Config KVPairState Unit x 0),
      cfg.q = .roundStart (.second prev) → cfg.pos.val = 0 →
      ∃ h : Config KVPairState Unit x 0,
        kvPairCheckerTM.toNSpaceTM.ReachesIn (6 * (a + b) + 4) cfg h ∧
        (h.q = .accept ∨ h.q = .reject) := by
    intro prev cfg hq hpos
    have hs0 := step1 cfg false (by simp [hq]) (by simp [hq])
    set c1 := kvPairCheckerTM.stepCoin cfg false
    have hsc1 : c1 = applyTransition cfg (.scanA (.second prev) ⟨0, by decide⟩ true, (), .right, .stay) := by
      simp [c1, PSpaceTM.stepCoin, kvPairCheckerTM, hq, hpos, hr0, kvPairStep]
    have hc1q : c1.q = .scanA (.second prev) ⟨0, by decide⟩ true := by rw [hsc1]; rfl
    have hc1p : c1.pos.val = 1 := by
      rw [hsc1]; simp [applyTransition, moveInput, moveFin, hpos, hlen, show 1 ≤ a + b + c + 1 by omega]
    obtain ⟨c2, hr12, hc2q, hc2p⟩ :=
      hscanA_to_B (.second prev) (5 * a) c1 ⟨0, by decide⟩ true hc1q
        (Or.inl ⟨by omega, by omega, by dsimp; omega⟩) prev (fun _ => rfl)
    have hremA0 : 5 * a ≠ 0 := by omega
    simp only [hremA0, ↓reduceIte] at hc2q
    obtain ⟨c3, hr23, hc3q, hc3p⟩ :=
      hscanB_to_rew (.second prev) prev (5 * b) c2 ⟨0, by decide⟩ true hc2q
        (Or.inl ⟨by omega, by omega, by dsimp; omega⟩) (!prev) (fun _ => rfl)
    have hremB0 : 5 * b ≠ 0 := by omega
    simp only [hremB0, ↓reduceIte] at hc3q
    obtain ⟨c4, hr34, hc4q, hc4p⟩ := hrewind (.second prev) prev (!prev) (a + b) (le_refl _) c3 hc3q hc3p
    have hs4 := step1 c4 false (by simp [hc4q]) (by simp [hc4q])
    set c5 := kvPairCheckerTM.stepCoin c4 false
    have hc5q : c5.q = .accept := by
      dsimp [c5, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition]
      rw [hc4q, hc4p, hr0]
      cases prev <;> rfl
    have htot := kvPairCheckerTM.toNSpaceTM.reachesIn_trans hs0
      (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr12
        (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr23
          (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr34 hs4)))
    exact ⟨c5, kvPairCheckerTM.toNSpaceTM.reachesIn_mono htot (by omega), Or.inl hc5q⟩
  -- Helper: from `roundStart .first` at `pos = 0`, reaches `.accept` in `12*(a+b)+8` steps.
  have hfirst_halt : ∀ (cfg : Config KVPairState Unit x 0),
      cfg.q = .roundStart .first → cfg.pos.val = 0 →
      ∃ h : Config KVPairState Unit x 0,
        kvPairCheckerTM.toNSpaceTM.ReachesIn (12 * (a + b) + 8) cfg h ∧
        (h.q = .accept ∨ h.q = .reject) := by
    intro cfg hq hpos
    have hs0 := step1 cfg false (by simp [hq]) (by simp [hq])
    set c1 := kvPairCheckerTM.stepCoin cfg false
    have hsc1 : c1 = applyTransition cfg (.scanA .first ⟨0, by decide⟩ true, (), .right, .stay) := by
      simp [c1, PSpaceTM.stepCoin, kvPairCheckerTM, hq, hpos, hr0, kvPairStep]
    have hc1q : c1.q = .scanA .first ⟨0, by decide⟩ true := by rw [hsc1]; rfl
    have hc1p : c1.pos.val = 1 := by
      rw [hsc1]; simp [applyTransition, moveInput, moveFin, hpos, hlen, show 1 ≤ a + b + c + 1 by omega]
    obtain ⟨c2, hr12, hc2q, hc2p⟩ :=
      hscanA_to_B .first (5 * a) c1 ⟨0, by decide⟩ true hc1q
        (Or.inl ⟨by omega, by omega, by dsimp; omega⟩) true (fun _ => rfl)
    have hremA0 : 5 * a ≠ 0 := by omega
    simp only [hremA0, ↓reduceIte] at hc2q
    obtain ⟨c3, hr23, hc3q, hc3p⟩ :=
      hscanB_to_rew .first true (5 * b) c2 ⟨0, by decide⟩ true hc2q
        (Or.inl ⟨by omega, by omega, by dsimp; omega⟩) false (fun h => by cases h)
    have hremB0 : 5 * b ≠ 0 := by omega
    simp only [hremB0, ↓reduceIte] at hc3q
    obtain ⟨c4, hr34, hc4q, hc4p⟩ := hrewind .first true false (a + b) (le_refl _) c3 hc3q hc3p
    have hs4 := step1 c4 false (by simp [hc4q]) (by simp [hc4q])
    set c5 := kvPairCheckerTM.stepCoin c4 false
    have hsc5 : c5 = applyTransition c4 (.roundStart (.second false), (), .stay, .stay) := by
      simp [c5, PSpaceTM.stepCoin, kvPairCheckerTM, hc4q, hc4p, hr0, kvPairStep]
    have hc5q : c5.q = .roundStart (.second false) := by rw [hsc5]; rfl
    have hc5p : c5.pos.val = 0 := by rw [hsc5]; simp [applyTransition, moveInput, moveFin, hc4p]
    obtain ⟨h, hr5h, hh⟩ := hsecond_halt false c5 hc5q hc5p
    have htot := kvPairCheckerTM.toNSpaceTM.reachesIn_trans hs0
      (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr12
        (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr23
          (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr34
            (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hs4 hr5h))))
    exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono htot (by omega), hh⟩
  -- Helper: from any `rewindRound ctx aAll bAll` at `pos ≤ a + b`, reaches halt within `13*(a+b)+12`.
  have hrew_halt : ∀ (ctx : RoundCtx) (aAll bAll : Bool) (cfg : Config KVPairState Unit x 0),
      cfg.q = .rewindRound ctx aAll bAll → cfg.pos.val ≤ a + b →
      ∃ h : Config KVPairState Unit x 0,
        kvPairCheckerTM.toNSpaceTM.ReachesIn (13 * (a + b) + 12) cfg h ∧
        (h.q = .accept ∨ h.q = .reject) := by
    intro ctx aAll bAll cfg hq hple
    obtain ⟨c0, hr0', hc0q, hc0p⟩ := hrewind ctx aAll bAll cfg.pos.val hple cfg hq rfl
    have hs0 := step1 c0 false (by simp [hc0q]) (by simp [hc0q])
    set c1 := kvPairCheckerTM.stepCoin c0 false
    have hfin : ∃ h : Config KVPairState Unit x 0,
        kvPairCheckerTM.toNSpaceTM.ReachesIn (12 * (a + b) + 10) c1 h ∧
        (h.q = .accept ∨ h.q = .reject) := by
      by_cases heq : (aAll == bAll) = true
      · cases ctx with
        | first =>
          have hq1 : c1.q = .roundStart .first := by
            simp [c1, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hc0q, hc0p,
              hr0, heq]
          have hp1 : c1.pos.val = 0 := by
            simp [c1, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hc0q, hc0p,
              hr0, heq, moveInput, moveFin]
          obtain ⟨h, hr, hh⟩ := hfirst_halt c1 hq1 hp1
          exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono hr (by omega), hh⟩
        | second prev =>
          have hq1 : c1.q = .roundStart (.second prev) := by
            simp [c1, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hc0q, hc0p,
              hr0, heq]
          have hp1 : c1.pos.val = 0 := by
            simp [c1, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hc0q, hc0p,
              hr0, heq, moveInput, moveFin]
          obtain ⟨h, hr, hh⟩ := hsecond_halt prev c1 hq1 hp1
          exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono hr (by omega), hh⟩
      · cases ctx with
        | first =>
          have hq1 : c1.q = .roundStart (.second bAll) := by
            simp [c1, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hc0q, hc0p,
              hr0, heq]
          have hp1 : c1.pos.val = 0 := by
            simp [c1, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hc0q, hc0p,
              hr0, heq, moveInput, moveFin]
          obtain ⟨h, hr, hh⟩ := hsecond_halt bAll c1 hq1 hp1
          exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono hr (by omega), hh⟩
        | second prev =>
          by_cases hne : (bAll != prev) = true
          · have hq1 : c1.q = .accept := by
              simp [c1, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hc0q, hc0p,
                hr0, heq, hne]
            exact ⟨c1, .refl _ c1, Or.inl hq1⟩
          · have hq1 : c1.q = .rejCoin1 := by
              simp [c1, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hc0q, hc0p,
                hr0, heq, hne]
            have hs1 := step1 c1 true (by rw [hq1]; decide) (by rw [hq1]; decide)
            set c2 := kvPairCheckerTM.stepCoin c1 true
            have hq2 : c2.q = .rejCoin2 := by
              simp [c2, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq1]
            have hs2 := step1 c2 true (by rw [hq2]; decide) (by rw [hq2]; decide)
            set c3 := kvPairCheckerTM.stepCoin c2 true
            have hq3 : c3.q = .reject := by
              simp [c3, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq2]
            exact ⟨c3, kvPairCheckerTM.toNSpaceTM.reachesIn_mono
              (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hs1 hs2) (by omega), Or.inr hq3⟩
    obtain ⟨h, hr1h, hh⟩ := hfin
    have htot := kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr0'
      (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hs0 hr1h)
    exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono htot (by omega), hh⟩
  -- Helper: from `fmtRewind` at `p ≤ a + b + c`, reaches `roundStart .first` at `pos = 0`.
  have hfmtRew : ∀ (p : Nat) (hp : p ≤ a + b + c) (cfg : Config KVPairState Unit x 0),
      cfg.q = .fmtRewind → cfg.pos.val = p →
      ∃ c0 : Config KVPairState Unit x 0,
        kvPairCheckerTM.toNSpaceTM.ReachesIn (p + 1) cfg c0 ∧
        c0.q = .roundStart .first ∧ c0.pos.val = 0 := by
    intro p
    induction p with
    | zero =>
      intro _ cfg hq hpos
      have hs := step1 cfg false (by rw [hq]; decide) (by rw [hq]; decide)
      refine ⟨kvPairCheckerTM.stepCoin cfg false, hs, ?_, ?_⟩
      · simp [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hpos, hr0]
      · simp [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq, hpos, hr0,
          moveInput, moveFin]
    | succ p ih =>
      intro hp cfg hq hpos
      have hread : readInput x cfg.pos.val ≠ .leftEnd := by
        rcases Nat.lt_or_ge cfg.pos.val (a + 1) with h1 | h1
        · rw [hrA cfg.pos.val (by omega) (by omega)]; decide
        · rcases Nat.lt_or_ge cfg.pos.val (a + b + 1) with h2 | h2
          · rw [hrB cfg.pos.val (by omega) (by omega)]; decide
          · rw [hrC cfg.pos.val (by omega) (by omega)]; decide
      have hs := step1 cfg false (by rw [hq]; decide) (by rw [hq]; decide)
      set next := kvPairCheckerTM.stepCoin cfg false
      have hnq : next.q = .fmtRewind := by
        dsimp [next, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition]; rw [hq]
        cases hr : readInput x cfg.pos.val with
        | leftEnd => exact (hread hr).elim
        | sym _ => rfl
        | rightEnd => rfl
      have hnp : next.pos.val = p := by
        dsimp [next, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition]; rw [hq]
        cases hr : readInput x cfg.pos.val with
        | leftEnd => exact (hread hr).elim
        | sym _ => simp [kvPairStep, moveInput, moveFin, hpos]
        | rightEnd => simp [kvPairStep, moveInput, moveFin, hpos]
      obtain ⟨c0, hr0', hq0, hp0⟩ := ih (by omega) next hnq hnp
      exact ⟨c0, by simpa [Nat.add_comm, Nat.add_left_comm] using
        kvPairCheckerTM.toNSpaceTM.reachesIn_trans hs hr0', hq0, hp0⟩
  -- Helper: from any format-scan state (`fmtStart`/`fmtA0`/`fmtA`/`fmtB`/`fmtC`), reaches `fmtRewind`
  -- in at most `a + b + c + 2 - cfg.pos.val` steps.
  have hfmtScan : ∀ (rem : Nat) (cfg : Config KVPairState Unit x 0),
      kvReachInv a b c cfg →
      (cfg.q = .fmtStart ∨ cfg.q = .fmtA0 ∨ cfg.q = .fmtA ∨ cfg.q = .fmtB ∨ cfg.q = .fmtC) →
      a + b + c + 1 - cfg.pos.val = rem →
      ∃ c1 : Config KVPairState Unit x 0,
        kvPairCheckerTM.toNSpaceTM.ReachesIn (rem + 1) cfg c1 ∧
        c1.q = .fmtRewind ∧ c1.pos.val ≤ a + b + c := by
    intro rem
    induction rem with
    | zero =>
      intro cfg hinv hfmt hrem
      have hpeq : cfg.pos.val = a + b + c + 1 := by
        have hlt := cfg.pos.isLt; omega
      have hread : readInput x cfg.pos.val = .rightEnd := by rw [hpeq]; exact hrEnd
      have hne : cfg.q ≠ .accept ∧ cfg.q ≠ .reject := by
        rcases hfmt with h | h | h | h | h <;> rw [h] <;> decide
      have hs := step1 cfg false hne.1 hne.2
      refine ⟨kvPairCheckerTM.stepCoin cfg false, hs, ?_, ?_⟩
      · rcases hfmt with h | h | h | h | h
        · simp only [kvReachInv, h] at hinv; omega
        · simp only [kvReachInv, h] at hinv; omega
        · simp only [kvReachInv, h] at hinv; omega
        · simp [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, h, hread]
        · simp [PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, h, hread]
      · rcases hfmt with h | h | h | h | h
        · simp only [kvReachInv, h] at hinv; omega
        · simp only [kvReachInv, h] at hinv; omega
        · simp only [kvReachInv, h] at hinv; omega
        · have hsc : kvPairCheckerTM.stepCoin cfg false =
              applyTransition cfg (.fmtRewind, (), .left, .stay) := by
            simp [PSpaceTM.stepCoin, kvPairCheckerTM, h, hread, kvPairStep]
          rw [hsc]; simp [applyTransition, moveInput, moveFin, hpeq]
        · have hsc : kvPairCheckerTM.stepCoin cfg false =
              applyTransition cfg (.fmtRewind, (), .left, .stay) := by
            simp [PSpaceTM.stepCoin, kvPairCheckerTM, h, hread, kvPairStep]
          rw [hsc]; simp [applyTransition, moveInput, moveFin, hpeq]
    | succ rem ih =>
      intro cfg hinv hfmt hrem
      have hne : cfg.q ≠ .accept ∧ cfg.q ≠ .reject := by
        rcases hfmt with h | h | h | h | h <;> rw [h] <;> decide
      have hs := step1 cfg false hne.1 hne.2
      set next := kvPairCheckerTM.stepCoin cfg false
      have hinv' := kvReachInv_step hf cfg false hinv
      have hpos_lt : cfg.pos.val + 1 ≤ a + b + c + 1 := by omega
      have hgoRight : ∀ q' : KVPairState,
          kvPairStep cfg.q (readInput x cfg.pos.val) () false = (q', (), .right, .stay) →
          next.q = q' ∧ next.pos.val = cfg.pos.val + 1 := by
        intro q' hst
        have hsc : next = applyTransition cfg (q', (), .right, .stay) := by
          simp [next, PSpaceTM.stepCoin, kvPairCheckerTM, hne.1, hne.2, hst]
        rw [hsc]
        simp [applyTransition, moveInput, moveFin, hlen, hpos_lt]
      have hnext_fmt : (next.q = .fmtStart ∨ next.q = .fmtA0 ∨ next.q = .fmtA ∨
          next.q = .fmtB ∨ next.q = .fmtC) ∧ next.pos.val = cfg.pos.val + 1 := by
        rcases hfmt with h | h | h | h | h
        · simp only [kvReachInv, h] at hinv
          obtain ⟨hq', hp'⟩ := hgoRight .fmtA0 (by rw [h, hinv, hr0]; rfl)
          exact ⟨Or.inr (Or.inl hq'), hp'⟩
        · simp only [kvReachInv, h] at hinv
          have hread : readInput x cfg.pos.val = .sym false := hrA cfg.pos.val (by omega) (by omega)
          obtain ⟨hq', hp'⟩ := hgoRight .fmtA (by rw [h, hread]; rfl)
          exact ⟨Or.inr (Or.inr (Or.inl hq')), hp'⟩
        · simp only [kvReachInv, h] at hinv
          by_cases hle : cfg.pos.val ≤ a
          · have hread : readInput x cfg.pos.val = .sym false := hrA cfg.pos.val (by omega) hle
            obtain ⟨hq', hp'⟩ := hgoRight .fmtA (by rw [h, hread]; rfl)
            exact ⟨Or.inr (Or.inr (Or.inl hq')), hp'⟩
          · have hread : readInput x cfg.pos.val = .sym true := hrB cfg.pos.val (by omega) (by omega)
            obtain ⟨hq', hp'⟩ := hgoRight .fmtB (by rw [h, hread]; rfl)
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hq'))), hp'⟩
        · simp only [kvReachInv, h] at hinv
          by_cases hle : cfg.pos.val ≤ a + b
          · have hread : readInput x cfg.pos.val = .sym true := hrB cfg.pos.val (by omega) hle
            obtain ⟨hq', hp'⟩ := hgoRight .fmtB (by rw [h, hread]; rfl)
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hq'))), hp'⟩
          · have hread : readInput x cfg.pos.val = .sym false := hrC cfg.pos.val (by omega) (by omega)
            obtain ⟨hq', hp'⟩ := hgoRight .fmtC (by rw [h, hread]; rfl)
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hq'))), hp'⟩
        · simp only [kvReachInv, h] at hinv
          have hread : readInput x cfg.pos.val = .sym false := hrC cfg.pos.val (by omega) (by omega)
          obtain ⟨hq', hp'⟩ := hgoRight .fmtC (by rw [h, hread]; rfl)
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hq'))), hp'⟩
      obtain ⟨c1, hr1, hq1, hp1⟩ := ih next hinv' hnext_fmt.1 (by omega)
      exact ⟨c1, by simpa [Nat.add_comm, Nat.add_left_comm] using
        kvPairCheckerTM.toNSpaceTM.reachesIn_trans hs hr1, hq1, hp1⟩
  -- Now dispatch all 14 states of `KVPairState`!
  intro cfg hinv
  cases hq : cfg.q with
  | accept => exact ⟨cfg, .refl _ cfg, Or.inl hq⟩
  | reject => exact ⟨cfg, .refl _ cfg, Or.inr hq⟩
  | rejCoin1 =>
    have hs1 := step1 cfg true (by rw [hq]; decide) (by rw [hq]; decide)
    set c2 := kvPairCheckerTM.stepCoin cfg true
    have hq2 : c2.q = .rejCoin2 := by
      simp [c2, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq]
    have hs2 := step1 c2 true (by rw [hq2]; decide) (by rw [hq2]; decide)
    set c3 := kvPairCheckerTM.stepCoin c2 true
    have hq3 : c3.q = .reject := by
      simp [c3, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq2]
    exact ⟨c3, kvPairCheckerTM.toNSpaceTM.reachesIn_mono
      (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hs1 hs2) (by omega), Or.inr hq3⟩
  | rejCoin2 =>
    have hs1 := step1 cfg true (by rw [hq]; decide) (by rw [hq]; decide)
    set c2 := kvPairCheckerTM.stepCoin cfg true
    have hq2 : c2.q = .reject := by
      simp [c2, PSpaceTM.stepCoin, kvPairCheckerTM, applyTransition, kvPairStep, hq]
    exact ⟨c2, kvPairCheckerTM.toNSpaceTM.reachesIn_mono hs1 (by omega), Or.inr hq2⟩
  | roundStart ctx =>
    simp only [kvReachInv, hq] at hinv
    cases ctx with
    | first =>
      obtain ⟨h, hr, hh⟩ := hfirst_halt cfg hq hinv
      exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono hr (by omega), hh⟩
    | second prev =>
      obtain ⟨h, hr, hh⟩ := hsecond_halt prev cfg hq hinv
      exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono hr (by omega), hh⟩
  | rewindRound ctx aAll bAll =>
    simp only [kvReachInv, hq] at hinv
    obtain ⟨h, hr, hh⟩ := hrew_halt ctx aAll bAll cfg hq hinv
    exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono hr (by omega), hh⟩
  | scanB ctx k aAll bAll =>
    simp only [kvReachInv, hq] at hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨hpos, hk0⟩
    · obtain ⟨c1, hr1, hq1, hp1⟩ :=
        hscanB_to_rew ctx aAll (5 * (a + b - cfg.pos.val) + (5 - k.val)) cfg k bAll hq
          (Or.inl ⟨h1, h2, rfl⟩) false (fun h => by cases h)
      obtain ⟨h, hr2, hh⟩ := hrew_halt ctx aAll _ c1 hq1 (by omega)
      exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono
        (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr1 hr2) (by omega), hh⟩
    · obtain ⟨c1, hr1, hq1, hp1⟩ :=
        hscanB_to_rew ctx aAll 0 cfg k bAll hq (Or.inr ⟨hpos, hk0, rfl⟩) false (fun h => by cases h)
      obtain ⟨h, hr2, hh⟩ := hrew_halt ctx aAll _ c1 hq1 (by omega)
      exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono
        (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr1 hr2) (by omega), hh⟩
  | scanA ctx k aAll =>
    simp only [kvReachInv, hq] at hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨hpos, hk0⟩
    · obtain ⟨c1, hr1, hq1, hp1⟩ :=
        hscanA_to_B ctx (5 * (a - cfg.pos.val) + (5 - k.val)) cfg k aAll hq
          (Or.inl ⟨h1, h2, rfl⟩) false (fun h => by cases h)
      obtain ⟨c2, hr2, hq2, hp2⟩ :=
        hscanB_to_rew ctx _ (5 * b) c1 ⟨0, by decide⟩ true hq1
          (Or.inl ⟨by omega, by omega, by dsimp; omega⟩) false (fun h => by cases h)
      obtain ⟨h, hr3, hh⟩ := hrew_halt ctx _ _ c2 hq2 (by omega)
      exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono
        (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr1
          (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr2 hr3)) (by omega), hh⟩
    · obtain ⟨c1, hr1, hq1, hp1⟩ :=
        hscanA_to_B ctx 0 cfg k aAll hq (Or.inr ⟨hpos, hk0, rfl⟩) false (fun h => by cases h)
      obtain ⟨c2, hr2, hq2, hp2⟩ :=
        hscanB_to_rew ctx _ (5 * b) c1 ⟨0, by decide⟩ true hq1
          (Or.inl ⟨by omega, by omega, by dsimp; omega⟩) false (fun h => by cases h)
      obtain ⟨h, hr3, hh⟩ := hrew_halt ctx _ _ c2 hq2 (by omega)
      exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono
        (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr1
          (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr2 hr3)) (by omega), hh⟩
  | fmtRewind =>
    simp only [kvReachInv, hq] at hinv
    obtain ⟨c0, hr0', hq0, hp0⟩ := hfmtRew cfg.pos.val hinv cfg hq rfl
    obtain ⟨h, hr1, hh⟩ := hfirst_halt c0 hq0 hp0
    exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono
      (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr0' hr1) (by omega), hh⟩
  | fmtStart | fmtA0 | fmtA | fmtB | fmtC =>
    have hfmt : cfg.q = .fmtStart ∨ cfg.q = .fmtA0 ∨ cfg.q = .fmtA ∨
        cfg.q = .fmtB ∨ cfg.q = .fmtC := by
      first | exact Or.inl hq | exact Or.inr (Or.inl hq) | exact Or.inr (Or.inr (Or.inl hq)) |
        exact Or.inr (Or.inr (Or.inr (Or.inl hq))) | exact Or.inr (Or.inr (Or.inr (Or.inr hq)))
    obtain ⟨c1, hr1, hq1, hp1⟩ := hfmtScan (a + b + c + 1 - cfg.pos.val) cfg hinv hfmt rfl
    obtain ⟨c0, hr2, hq0, hp0⟩ := hfmtRew c1.pos.val hp1 c1 hq1 rfl
    obtain ⟨h, hr3, hh⟩ := hfirst_halt c0 hq0 hp0
    exact ⟨h, kvPairCheckerTM.toNSpaceTM.reachesIn_mono
      (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr1
        (kvPairCheckerTM.toNSpaceTM.reachesIn_trans hr2 hr3)) (by omega), hh⟩

private theorem kvPairCheckerTM_rejects_nonBlock {x : Word}
    (hnb : ¬ ∃ a b c : Nat, IsBlockForm x a b c) :
    ∃ t : Nat, kvPairCheckerTM.rejInSteps t (kvPairCheckerTM.initCfg x 0) = 1 := by
  -- Deterministic scan of the format phase: if it ever reached `fmtRewind`, `x` would have
  -- `IsBlockForm`. Instead we prove by induction on remaining positions `x.length + 2 - pos`
  -- that starting from any format state consistent with prefix `x.take (pos - 1)`, the machine
  -- deterministically rejects.
  have hfmtDet : ∀ (rem : Nat) (cfg : Config KVPairState Unit x 0),
      x.length + 2 - cfg.pos.val = rem →
      ((cfg.q = .fmtStart ∧ cfg.pos.val = 0) ∨
       (cfg.q = .fmtA0 ∧ cfg.pos.val = 1) ∨
       (cfg.q = .fmtA ∧ 1 ≤ cfg.pos.val ∧ cfg.pos.val ≤ x.length + 1 ∧
         ∃ a : Nat, 1 ≤ a ∧ a = cfg.pos.val - 1 ∧ x.take a = List.replicate a false) ∨
       (cfg.q = .fmtB ∧ 2 ≤ cfg.pos.val ∧ cfg.pos.val ≤ x.length + 1 ∧
         ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ a + b = cfg.pos.val - 1 ∧
           x.take (a + b) = List.replicate a false ++ List.replicate b true) ∨
       (cfg.q = .fmtC ∧ 3 ≤ cfg.pos.val ∧ cfg.pos.val ≤ x.length + 1 ∧
         ∃ a b c : Nat, 1 ≤ a ∧ 1 ≤ b ∧ a + b + c = cfg.pos.val - 1 ∧
           x.take (a + b + c) =
             List.replicate a false ++ List.replicate b true ++ List.replicate c false)) →
      kvPairCheckerTM.rejInSteps (rem + 1) cfg = 1 := by
    intro rem
    induction rem with
    | zero =>
      intro cfg hrem _
      have := cfg.pos.isLt
      omega
    | succ rem ih =>
      intro cfg hrem hst
      have hdet : ∀ (q' : KVPairState) (d : Dir),
          (∀ b : Bool, kvPairStep cfg.q (readInput x cfg.pos.val) () b = (q', (), d, .stay)) →
          cfg.q ≠ .accept → cfg.q ≠ .reject →
          kvPairCheckerTM.rejInSteps (rem + 2) cfg =
            kvPairCheckerTM.rejInSteps (rem + 1) (kvPairCheckerTM.stepCoin cfg false) := by
        intro q' d hFT hna hnr
        have hstepEq : kvPairCheckerTM.stepCoin cfg true = kvPairCheckerTM.stepCoin cfg false := by
          simp [PSpaceTM.stepCoin, kvPairCheckerTM, hna, hnr, hFT false, hFT true]
        rw [kvPairCheckerTM.rejInSteps_succ_of_nonhalt (rem + 1) hna hnr, hstepEq]
        ring
      have hrejNow :
          (∀ b : Bool, kvPairStep cfg.q (readInput x cfg.pos.val) () b = (.reject, (), .stay, .stay)) →
          cfg.q ≠ .accept → cfg.q ≠ .reject → kvPairCheckerTM.rejInSteps (rem + 2) cfg = 1 := by
        intro hFT hna hnr
        rw [hdet .reject .stay hFT hna hnr]
        exact kvPairCheckerTM.rejInSteps_of_reject _
          (by simp [PSpaceTM.stepCoin, kvPairCheckerTM, hna, hnr, hFT false, applyTransition])
      have hstepPos : ∀ (q' : KVPairState),
          kvPairStep cfg.q (readInput x cfg.pos.val) () false = (q', (), .right, .stay) →
          cfg.q ≠ .accept → cfg.q ≠ .reject → cfg.pos.val + 1 ≤ x.length + 1 →
          (kvPairCheckerTM.stepCoin cfg false).q = q' ∧
          (kvPairCheckerTM.stepCoin cfg false).pos.val = cfg.pos.val + 1 := by
        intro q' hF hna hnr hle
        have hsc : kvPairCheckerTM.stepCoin cfg false =
            applyTransition cfg (q', (), .right, .stay) := by
          simp [PSpaceTM.stepCoin, kvPairCheckerTM, hna, hnr, hF]
        rw [hsc]
        simp [applyTransition, moveInput, moveFin, hle]
      have htake_succ : ∀ (k : Nat) (b : Bool), k < x.length → x[k]? = some b →
          x.take (k + 1) = x.take k ++ [b] := fun k b _ hget => by rw [List.take_add_one, hget]; rfl
      rcases hst with ⟨hq, hp0⟩ | ⟨hq, hp1⟩ | ⟨hq, hp1, hple, a, ha, hae, htake⟩ |
        ⟨hq, hp2, hple, a, b, ha, hb, habe, htake⟩ |
        ⟨hq, hp3, hple, a, b, c, ha, hb, habce, htake⟩
      · have hr0 : readInput x cfg.pos.val = .leftEnd := by rw [hp0]; rfl
        have hFT : ∀ b, kvPairStep cfg.q (readInput x cfg.pos.val) () b = (.fmtA0, (), .right, .stay) :=
          fun _ => by rw [hq, hr0]; rfl
        have hna : cfg.q ≠ .accept := by rw [hq]; decide
        have hnr : cfg.q ≠ .reject := by rw [hq]; decide
        obtain ⟨hnq, hnp⟩ := hstepPos .fmtA0 (hFT false) hna hnr (by omega)
        rw [hdet .fmtA0 .right hFT hna hnr]
        exact ih _ (by omega) (Or.inr (Or.inl ⟨hnq, by omega⟩))
      · have hna : cfg.q ≠ .accept := by rw [hq]; decide
        have hnr : cfg.q ≠ .reject := by rw [hq]; decide
        cases hx0 : x[0]? with
        | none =>
          have hread : readInput x cfg.pos.val = .rightEnd := by rw [hp1]; simp [readInput, hx0]
          exact hrejNow (fun _ => by rw [hq, hread]; rfl) hna hnr
        | some b0 =>
          have hread : readInput x cfg.pos.val = .sym b0 := by rw [hp1]; simp [readInput, hx0]
          cases b0 with
          | true => exact hrejNow (fun _ => by rw [hq, hread]; rfl) hna hnr
          | false =>
            have hxpos : 0 < x.length := by
              by_contra h; push Not at h
              rw [List.getElem?_eq_none (by omega)] at hx0; cases hx0
            have hFT : ∀ b, kvPairStep cfg.q (readInput x cfg.pos.val) () b = (.fmtA, (), .right, .stay) :=
              fun _ => by rw [hq, hread]; rfl
            obtain ⟨hnq, hnp⟩ := hstepPos .fmtA (hFT false) hna hnr (by omega)
            rw [hdet .fmtA .right hFT hna hnr]
            refine ih _ (by omega) (Or.inr (Or.inr (Or.inl ⟨hnq, by omega, by omega, 1, le_refl 1,
              by omega, by simpa using htake_succ 0 false hxpos hx0⟩)))
      · have hidx : cfg.pos.val = a + 1 := by omega
        have hna : cfg.q ≠ .accept := by rw [hq]; decide
        have hnr : cfg.q ≠ .reject := by rw [hq]; decide
        cases hxa : x[a]? with
        | none =>
          have hread : readInput x cfg.pos.val = .rightEnd := by rw [hidx]; simp [readInput, hxa]
          exact hrejNow (fun _ => by rw [hq, hread]; rfl) hna hnr
        | some ba =>
          have hread : readInput x cfg.pos.val = .sym ba := by rw [hidx]; simp [readInput, hxa]
          have hlt : a < x.length := by
            by_contra h; push Not at h
            rw [List.getElem?_eq_none (by omega)] at hxa; cases hxa
          cases ba with
          | false =>
            have hFT : ∀ b, kvPairStep cfg.q (readInput x cfg.pos.val) () b = (.fmtA, (), .right, .stay) :=
              fun _ => by rw [hq, hread]; rfl
            obtain ⟨hnq, hnp⟩ := hstepPos .fmtA (hFT false) hna hnr (by omega)
            rw [hdet .fmtA .right hFT hna hnr]
            refine ih _ (by omega) (Or.inr (Or.inr (Or.inl ⟨hnq, by omega, by omega, a + 1, by omega,
              by omega, by rw [htake_succ a false hlt hxa, htake, List.replicate_succ']⟩)))
          | true =>
            have hFT : ∀ b, kvPairStep cfg.q (readInput x cfg.pos.val) () b = (.fmtB, (), .right, .stay) :=
              fun _ => by rw [hq, hread]; rfl
            obtain ⟨hnq, hnp⟩ := hstepPos .fmtB (hFT false) hna hnr (by omega)
            rw [hdet .fmtB .right hFT hna hnr]
            refine ih _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnq, by omega, by omega, a, 1,
              ha, le_refl 1, by omega, by rw [htake_succ a true hlt hxa, htake]; simp⟩))))
      · have hidx : cfg.pos.val = a + b + 1 := by omega
        have hna : cfg.q ≠ .accept := by rw [hq]; decide
        have hnr : cfg.q ≠ .reject := by rw [hq]; decide
        cases hxab : x[a + b]? with
        | none =>
          exfalso
          have hlen : x.length ≤ a + b := List.getElem?_eq_none_iff.mp hxab
          have heq : x.length = a + b := by omega
          exact hnb ⟨a, b, 0, ha, hb, by simpa [List.take_of_length_le (le_of_eq heq)] using htake⟩
        | some bab =>
          have hread : readInput x cfg.pos.val = .sym bab := by rw [hidx]; simp [readInput, hxab]
          have hlt : a + b < x.length := by
            by_contra h; push Not at h
            rw [List.getElem?_eq_none (by omega)] at hxab; cases hxab
          cases bab with
          | true =>
            have hFT : ∀ b, kvPairStep cfg.q (readInput x cfg.pos.val) () b = (.fmtB, (), .right, .stay) :=
              fun _ => by rw [hq, hread]; rfl
            obtain ⟨hnq, hnp⟩ := hstepPos .fmtB (hFT false) hna hnr (by omega)
            rw [hdet .fmtB .right hFT hna hnr]
            refine ih _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnq, by omega, by omega, a, b + 1,
              ha, by omega, by omega, by
                rw [show a + (b + 1) = a + b + 1 by omega, htake_succ (a + b) true hlt hxab, htake,
                  List.append_assoc, List.replicate_succ']⟩))))
          | false =>
            have hFT : ∀ b, kvPairStep cfg.q (readInput x cfg.pos.val) () b = (.fmtC, (), .right, .stay) :=
              fun _ => by rw [hq, hread]; rfl
            obtain ⟨hnq, hnp⟩ := hstepPos .fmtC (hFT false) hna hnr (by omega)
            rw [hdet .fmtC .right hFT hna hnr]
            refine ih _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr ⟨hnq, by omega, by omega, a, b, 1,
              ha, hb, by omega, by rw [htake_succ (a + b) false hlt hxab, htake]; simp⟩))))
      · have hidx : cfg.pos.val = a + b + c + 1 := by omega
        have hna : cfg.q ≠ .accept := by rw [hq]; decide
        have hnr : cfg.q ≠ .reject := by rw [hq]; decide
        cases hxabc : x[a + b + c]? with
        | none =>
          exfalso
          have hlen : x.length ≤ a + b + c := List.getElem?_eq_none_iff.mp hxabc
          have heq : x.length = a + b + c := by omega
          exact hnb ⟨a, b, c, ha, hb, by simpa [List.take_of_length_le (le_of_eq heq)] using htake⟩
        | some babc =>
          have hread : readInput x cfg.pos.val = .sym babc := by rw [hidx]; simp [readInput, hxabc]
          have hlt : a + b + c < x.length := by
            by_contra h; push Not at h
            rw [List.getElem?_eq_none (by omega)] at hxabc; cases hxabc
          cases babc with
          | true => exact hrejNow (fun _ => by rw [hq, hread]; rfl) hna hnr
          | false =>
            have hFT : ∀ b, kvPairStep cfg.q (readInput x cfg.pos.val) () b = (.fmtC, (), .right, .stay) :=
              fun _ => by rw [hq, hread]; rfl
            obtain ⟨hnq, hnp⟩ := hstepPos .fmtC (hFT false) hna hnr (by omega)
            rw [hdet .fmtC .right hFT hna hnr]
            refine ih _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr ⟨hnq, by omega, by omega, a, b, c + 1,
              ha, hb, by omega, by
                rw [show a + b + (c + 1) = a + b + c + 1 by omega,
                  htake_succ (a + b + c) false hlt hxabc, htake, List.append_assoc,
                  List.replicate_succ']⟩))))
  exact ⟨x.length + 3, hfmtDet (x.length + 2) (kvPairCheckerTM.initCfg x 0)
    (by simp [PSpaceTM.initCfg]) (Or.inl ⟨rfl, rfl⟩)⟩

/-- **Concrete `O(1)`-space Monte Carlo upper bound for `L_KV`:** `kvPairCheckerTM` decides
`kvWitnessLang` in zero worktape space (`S = 0`), halting with probability `1` on every word,
accepting YES inputs with exact probability `4/5 ≥ 3/4`, and rejecting NO inputs with probability
`≥ 31/39 ≥ 3/4` (exact `1` on malformed inputs). -/
theorem kvWitnessLang_in_mc_const_space :
    InMonteCarloSpace (fun _ => 0) kvWitnessLang := by
  refine ⟨by norm_num, by norm_num, KVPairState, Unit, inferInstance, inferInstance,
    inferInstance, inferInstance, kvPairCheckerTM, fun x => ?_⟩
  by_cases hbf : ∃ a b c : Nat, IsBlockForm x a b c
  · rcases hbf with ⟨a, b, c, hf⟩
    have ha := hf.1; have hb := hf.2.1
    have hhalt : kvPairCheckerTM.HaltProbOne 0 x := by
      let D := 2 * (a + b + c) + 25 * (a + b) + 40
      apply kvPairCheckerTM.haltProbOne_of_uniform_escape (kvReachInv a b c)
        (by simp [kvReachInv, PSpaceTM.initCfg, kvPairCheckerTM])
        (fun cfg coin hinv => kvReachInv_step hf cfg coin hinv)
        (D := D) (δ := (1 / 2 : ℚ) ^ D) (by positivity)
      intro cfg hinv
      obtain ⟨h, hr, hh⟩ := kvPairCheckerTM_reaches_halt_block hf cfg hinv
      exact kvPairCheckerTM.halt_prob_ge_of_reachesIn hr hh
    obtain ⟨haccLe, hrejLe⟩ := kvPairCheckerTM_upper_bounds hf
    refine ⟨hhalt, ?_, ?_⟩
    · intro hLx
      have hab : a = b := by
        obtain ⟨a', c', ha', hx'⟩ := (kvWitnessLang_iff x).mp hLx
        have htw1 : (x.takeWhile (· == false)).length = a := by
          rcases hf with ⟨ha, hb, rfl⟩
          rw [List.append_assoc, takeWhile_replicate_append_ne]
          · simp
          · cases b with
            | zero => omega
            | succ b' => intro y hy; simp [List.replicate_succ] at hy; subst hy; decide
        have htw1' : (x.takeWhile (· == false)).length = a' := by
          rw [hx', List.append_assoc, takeWhile_replicate_append_ne]
          · simp
          · cases a' with
            | zero => omega
            | succ a'' => intro y hy; simp [List.replicate_succ] at hy; subst hy; decide
        have htw2 : ((x.drop a).takeWhile (· == true)).length = b := by
          rcases hf with ⟨ha, hb, rfl⟩
          rw [List.append_assoc, List.drop_left' (List.length_replicate ..),
            takeWhile_replicate_append_ne]
          · simp
          · cases c with
            | zero => intro y hy; simp at hy
            | succ c' => intro y hy; simp [List.replicate_succ] at hy; subst hy; decide
        have htw2' : ((x.drop a').takeWhile (· == true)).length = a' := by
          rw [hx', List.append_assoc, List.drop_left' (List.length_replicate ..),
            takeWhile_replicate_append_ne]
          · simp
          · cases c' with
            | zero => intro y hy; simp at hy
            | succ c'' => intro y hy; simp [List.replicate_succ] at hy; subst hy; decide
        have haa : a = a' := by omega
        rw [haa] at htw2
        omega
      have hP : kvTargetP a b = 4 / 5 := by
        dsimp [kvTargetP]
        exact allPairsHaltAccProb_eq_four_fifths [(a, b)]
          (fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨ha, hb⟩)
          (fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hab)
      intro ε hε
      obtain ⟨t, ht⟩ := hhalt ε hε
      have hrl := hrejLe t
      rw [hP] at hrl
      exact ⟨t, by linarith⟩
    · intro hLx
      have hne : a ≠ b := by
        intro hab
        have htrue : kvWitnessLang x = true :=
          (kvWitnessLang_iff x).mpr ⟨a, c, ha, by simpa [hab] using hf.2.2⟩
        rw [htrue] at hLx; cases hLx
      have hPle : kvTargetP a b ≤ 8 / 39 := by
        dsimp [kvTargetP]
        exact allPairsHaltAccProb_le_eight_39 [(a, b)]
          (fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨ha, hb⟩)
          ⟨(a, b), List.mem_singleton_self _, hne⟩
      intro ε hε
      obtain ⟨t, ht⟩ := hhalt ε hε
      have hal := haccLe t
      exact ⟨t, by linarith⟩
  · obtain ⟨t0, ht0⟩ := kvPairCheckerTM_rejects_nonBlock hbf
    have hhalt : kvPairCheckerTM.HaltProbOne 0 x := fun ε hε =>
      ⟨t0, by linarith [kvPairCheckerTM.probInSteps_nonneg t0 (kvPairCheckerTM.initCfg x 0)]⟩
    refine ⟨hhalt, ?_, ?_⟩
    · intro hLx
      obtain ⟨a, c, ha, hx⟩ := (kvWitnessLang_iff x).mp hLx
      exact (hbf ⟨a, a, c, ha, ha, hx⟩).elim
    · intro _ ε hε
      exact ⟨t0, by linarith⟩

end PNP.KV87ProbSpaceAndConstructibilityCore
