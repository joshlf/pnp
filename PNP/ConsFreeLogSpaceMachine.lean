/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedAlternationCore
import PNP.PolyTimeTransducerBridge
import PNP.LeivantMarionTieredPSpace

/-!
# Read-Only Input `LOGSPACE` Machines (`PNP.ConsFreeLogSpaceMachine`)

This module formalizes deterministic read-only input `LOGSPACE` Turing machines (`LogSpaceProg`,
`InBM_L`) and derives polynomial halting time (`logSpace_poly_time`) together with containment in
`ClockedAlternationCore.InBM_P` (`inBM_L_implies_inBM_P`) and `InBM_PSPACE`
(`inBM_L_implies_inBM_PSPACE`).
-/

set_option autoImplicit false

namespace PNP.ConsFreePrograms

open PNP.BinaryMachine hiding Word
open PNP.ClockedSearch
open PNP.ClockedAlternationCore hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge hiding Word
open PNP.SATTimeSpaceTradeoff hiding Word encSym encSym_length encSymList encSymList_length decSym decSymListAux
open PNP.LeivantTieredWordRecFPEquiv
open PNP.LeivantMarionTieredPSpace hiding Word

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 3: Physical Read-Only Input `LOGSPACE` Machines (`LogSpaceProg`, `InBM_L`) -/

/-- Symbols observed by the read-only input head: explicit endmarkers `leftEnd` (`0`) and
`rightEnd` (`|x| + 1`), plus input bits `bit b` (`1 .. |x|`). -/
inductive LSInputSym : Type where
  | leftEnd
  | rightEnd
  | bit (b : Bool)
  deriving DecidableEq, Repr

/-- Head movement direction for both the read-only input head and the work-tape head. -/
inductive LSMove : Type where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Clamp input-head movement to `[0, n + 1]`. -/
def LSMove.applyInput (n pos : Nat) : LSMove → Nat
  | .left => pos - 1
  | .stay => pos
  | .right => min (pos + 1) (n + 1)

private theorem LSMove.applyInput_le (n pos : Nat) (hpos : pos ≤ n + 1) (m : LSMove) :
    m.applyInput n pos ≤ n + 1 := by
  cases m with
  | left => simp [LSMove.applyInput]; omega
  | stay => exact hpos
  | right => simp [LSMove.applyInput]

/-- Read the delimited read-only input tape on `x : Word` at head coordinate `pos`. -/
def readLSInput (x : Word) (pos : Nat) : LSInputSym :=
  if pos = 0 then .leftEnd
  else if h : pos - 1 < x.length then .bit x[pos - 1]
  else .rightEnd

/-- Single transition outcome of a two-tape log-space machine over `Q` control states: either halt
with Boolean output `b` or move to `q'`, shift the input head, write `wSym`, and move work head. -/
inductive LSStepAction (Q : Nat) : Type where
  | halt (b : Bool)
  | cont (q' : Fin Q) (inMove : LSMove) (wSym : BinaryMachine.Symbol) (wMove : LSMove)
  deriving DecidableEq, Repr

/-- Deterministic two-tape log-space program (`numStates ≥ 1`, initial state `0`). -/
structure LogSpaceProg where
  -- Number of finite-control states.
  numStates : Nat
  -- Positivity of `numStates`.
  numStates_pos : 0 < numStates
  -- Total transition table `(state, inputSym, workHeadSym) ↦ LSStepAction numStates`.
  trans : Fin numStates → LSInputSym → BinaryMachine.Symbol → LSStepAction numStates

/-- Physical runtime configuration of a two-tape log-space machine: control state, read-only input
head coordinate `inPos ∈ [0, |x| + 1]`, and explicit `BinaryMachine.TapeData` work tape. -/
structure LogSpaceConfig where
  -- Finite-control state index.
  state : Nat
  -- Read-only input-tape head coordinate (`0` at left endmarker).
  inPos : Nat
  -- Explicit finite work tape `(left, head, right)` over `BinaryMachine.Symbol`.
  work : BinaryMachine.TapeData
  deriving DecidableEq

/-- Initial log-space configuration: state `0`, input head at `0` (`leftEnd`), blank work tape. -/
def initialLSConfig : LogSpaceConfig :=
  ⟨0, 0, ([], none, [])⟩

/-- Apply `LSMove` to a `BinaryMachine.TapeData` work tape. -/
def LSMove.applyWork (t : BinaryMachine.TapeData) : LSMove → BinaryMachine.TapeData
  | .left => BinaryMachine.left t
  | .stay => t
  | .right => BinaryMachine.right t

/-- Single transition step of `M : LogSpaceProg` on input `x` from `cfg`. -/
def stepLSConfig (M : LogSpaceProg) (x : Word) (cfg : LogSpaceConfig) :
    Sum Bool LogSpaceConfig :=
  if h : cfg.state < M.numStates then
    match M.trans ⟨cfg.state, h⟩ (readLSInput x cfg.inPos) cfg.work.2.1 with
    | .halt b => .inl b
    | .cont q' inMove wSym wMove =>
        let t1 := BinaryMachine.write wSym cfg.work
        .inr ⟨q'.1, inMove.applyInput x.length cfg.inPos, wMove.applyWork t1⟩
  else .inl false

/-- Iterated `t`-step execution of `M` on `x` starting from `cfg`. -/
def runLSFrom (M : LogSpaceProg) (x : Word) :
    Nat → LogSpaceConfig → Sum Bool LogSpaceConfig
  | 0, cfg => .inr cfg
  | t + 1, cfg =>
      match stepLSConfig M x cfg with
      | .inl b => .inl b
      | .inr cfg' => runLSFrom M x t cfg'

/-- Configuration or halted output reached after `t` steps from `initialLSConfig`. -/
def runLSOutcome (M : LogSpaceProg) (x : Word) (t : Nat) : Sum Bool LogSpaceConfig :=
  runLSFrom M x t initialLSConfig

/-- Fuel-bounded Boolean evaluator returning `some b` iff `M` halts with `b` within `fuel` steps. -/
def evalLS (M : LogSpaceProg) (x : Word) (fuel : Nat) : Option Bool :=
  match runLSOutcome M x fuel with
  | .inl b => some b
  | .inr _ => none

/-- Composition law for iterated `runLSFrom`. -/
theorem runLSFrom_add (M : LogSpaceProg) (x : Word) :
    ∀ (t₁ t₂ : Nat) (cfg : LogSpaceConfig),
      runLSFrom M x (t₁ + t₂) cfg =
        match runLSFrom M x t₁ cfg with
        | .inl b => .inl b
        | .inr cfg' => runLSFrom M x t₂ cfg'
  | 0, t₂, cfg => by rw [Nat.zero_add]; rfl
  | t₁ + 1, t₂, cfg => by
      rw [Nat.succ_add]
      dsimp only [runLSFrom]
      cases h : stepLSConfig M x cfg with
      | inl _ => rfl
      | inr cfg' => exact runLSFrom_add M x t₁ t₂ cfg'

/-- Fuel monotonicity of `evalLS`. -/
theorem evalLS_mono (M : LogSpaceProg) (x : Word) {f₁ f₂ : Nat} {b : Bool}
    (hle : f₁ ≤ f₂) (hev : evalLS M x f₁ = some b) : evalLS M x f₂ = some b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  simp only [evalLS, runLSOutcome, runLSFrom_add] at hev ⊢
  cases h : runLSFrom M x f₁ initialLSConfig with
  | inl b₀ =>
      rw [h] at hev
      exact hev
  | inr _ =>
      rw [h] at hev
      simp at hev

/-- Uniqueness of halting outputs for `evalLS`. -/
theorem evalLS_unique (M : LogSpaceProg) (x : Word) {f₁ f₂ : Nat} {b₁ b₂ : Bool}
    (h₁ : evalLS M x f₁ = some b₁) (h₂ : evalLS M x f₂ = some b₂) : b₁ = b₂ := by
  have m₁ := evalLS_mono M x (Nat.le_max_left f₁ f₂) h₁
  have m₂ := evalLS_mono M x (Nat.le_max_right f₁ f₂) h₂
  rw [m₁] at m₂
  exact Option.some.inj m₂

private theorem runLSFrom_inBounds (M : LogSpaceProg) (x : Word) :
    ∀ (t : Nat) (cfg cfg' : LogSpaceConfig),
      cfg.state < M.numStates → cfg.inPos ≤ x.length + 1 →
      runLSFrom M x t cfg = .inr cfg' →
      cfg'.state < M.numStates ∧ cfg'.inPos ≤ x.length + 1
  | 0, _, _, hq, hpos, heq => by
      cases heq
      exact ⟨hq, hpos⟩
  | t + 1, cfg, cfg', hq, hpos, heq => by
      dsimp only [runLSFrom, stepLSConfig] at heq
      simp only [hq, ↓reduceDIte] at heq
      cases htr : M.trans ⟨cfg.state, hq⟩ (readLSInput x cfg.inPos) cfg.work.2.1 with
      | halt _ =>
          rw [htr] at heq
          cases heq
      | cont q' inMove wSym wMove =>
          rw [htr] at heq
          exact runLSFrom_inBounds M x t _ cfg' q'.2
            (inMove.applyInput_le x.length cfg.inPos hpos) heq

private theorem runLSOutcome_inBounds (M : LogSpaceProg) (x : Word) (t : Nat)
    {cfg : LogSpaceConfig} (h : runLSOutcome M x t = .inr cfg) :
    cfg.state < M.numStates ∧ cfg.inPos ≤ x.length + 1 :=
  runLSFrom_inBounds M x t initialLSConfig cfg M.numStates_pos (Nat.zero_le _) h

/-- `LogSpaceProg` space-bounded computation predicate: on every input `x`, `M` halts with `L x`
while keeping every intermediate work tape `SpaceBounded (S x.length)`. -/
def LogSpaceProg.ComputesInSpace (M : LogSpaceProg) (S : Nat → Nat) (L : Word → Bool) : Prop :=
  ∀ x : Word, ∃ steps : Nat,
    evalLS M x steps = some (L x) ∧
    ∀ t ≤ steps, match runLSOutcome M x t with
      | .inr cfg => SpaceBounded (S x.length) (cfg.state, cfg.work)
      | .inl _ => True

/-- Deterministic logarithmic-space languages (`L`): decided by some `LogSpaceProg` using
`c * (Nat.log2 (|x| + 1) + 1) + (d + 1)` explicit work-tape cells. -/
def InBM_L (L : Word → Bool) : Prop :=
  ∃ (M : LogSpaceProg) (c d : Nat),
    M.ComputesInSpace (fun n => c * (Nat.log2 (n + 1) + 1) + (d + 1)) L

private def symCode : BinaryMachine.Symbol → Nat
  | none => 0
  | some false => 1
  | some true => 2

private theorem symCode_lt (s : BinaryMachine.Symbol) : symCode s < 3 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

private theorem symCode_inj {s₁ s₂ : BinaryMachine.Symbol} (h : symCode s₁ = symCode s₂) :
    s₁ = s₂ := by
  rcases s₁ with _ | (_ | _) <;> rcases s₂ with _ | (_ | _) <;> simp [symCode] at h ⊢

/-- Prefix-free base-`4` injective numeral for explicit symbol stacks (`0 ↦ []`). -/
def encodeSymsBase4 : List BinaryMachine.Symbol → Nat
  | [] => 0
  | s :: tl => (symCode s + 1) + 4 * encodeSymsBase4 tl

private theorem encodeSymsBase4_inj :
    ∀ {xs ys : List BinaryMachine.Symbol}, encodeSymsBase4 xs = encodeSymsBase4 ys → xs = ys
  | [], [], _ => rfl
  | [], s :: _, h => by
      simp only [encodeSymsBase4] at h
      omega
  | s :: _, [], h => by
      simp only [encodeSymsBase4] at h
      omega
  | s₁ :: xs, s₂ :: ys, h => by
      simp only [encodeSymsBase4] at h
      have hs1 := symCode_lt s₁
      have hs2 := symCode_lt s₂
      have hmod : symCode s₁ + 1 = symCode s₂ + 1 := by omega
      have htl : encodeSymsBase4 xs = encodeSymsBase4 ys := by omega
      have hs := symCode_inj (Nat.succ.inj hmod)
      subst hs
      rw [encodeSymsBase4_inj htl]

private theorem encodeSymsBase4_lt :
    ∀ (xs : List BinaryMachine.Symbol), encodeSymsBase4 xs < 4 ^ xs.length
  | [] => by decide
  | s :: tl => by
      simp only [encodeSymsBase4, List.length_cons, Nat.pow_succ]
      have hs := symCode_lt s
      have ih := encodeSymsBase4_lt tl
      omega

/-- Injective bounded numeral for `SpaceBounded S (_, t)` work tapes (`< 3 * 16 ^ S`). -/
def encodeTapeSpace (S : Nat) (t : BinaryMachine.TapeData) : Nat :=
  symCode t.2.1 + 3 * (encodeSymsBase4 t.1 + 4 ^ S * encodeSymsBase4 t.2.2)

private theorem encodeTapeSpace_lt (S : Nat) (t : BinaryMachine.TapeData)
    (hl : t.1.length ≤ S) (hr : t.2.2.length ≤ S) :
    encodeTapeSpace S t < 3 * 16 ^ S := by
  have h1 : encodeSymsBase4 t.1 < 4 ^ S :=
    lt_of_lt_of_le (encodeSymsBase4_lt t.1) (Nat.pow_le_pow_right (by decide) hl)
  have h2 : encodeSymsBase4 t.2.2 < 4 ^ S :=
    lt_of_lt_of_le (encodeSymsBase4_lt t.2.2) (Nat.pow_le_pow_right (by decide) hr)
  have hs := symCode_lt t.2.1
  have hpow : 4 ^ S * 4 ^ S = 16 ^ S := by
    rw [← Nat.mul_pow]
  have hmul : encodeSymsBase4 t.1 + 4 ^ S * encodeSymsBase4 t.2.2 < 16 ^ S := by
    have h4pos : 0 < 4 ^ S := Nat.pow_pos (by decide)
    have hle : encodeSymsBase4 t.2.2 + 1 ≤ 4 ^ S := h2
    calc
      encodeSymsBase4 t.1 + 4 ^ S * encodeSymsBase4 t.2.2
          < 4 ^ S + 4 ^ S * encodeSymsBase4 t.2.2 := by omega
      _ = 4 ^ S * (encodeSymsBase4 t.2.2 + 1) := by ring
      _ ≤ 4 ^ S * 4 ^ S := Nat.mul_le_mul_left _ hle
      _ = 16 ^ S := hpow
  unfold encodeTapeSpace
  omega

private theorem encodeTapeSpace_inj (S : Nat) {t₁ t₂ : BinaryMachine.TapeData}
    (hl₁ : t₁.1.length ≤ S) (hl₂ : t₂.1.length ≤ S)
    (heq : encodeTapeSpace S t₁ = encodeTapeSpace S t₂) : t₁ = t₂ := by
  rcases t₁ with ⟨l₁, h₁, r₁⟩
  rcases t₂ with ⟨l₂, h₂, r₂⟩
  simp only [encodeTapeSpace] at heq
  have hs₁ := symCode_lt h₁
  have hs₂ := symCode_lt h₂
  have hhead : symCode h₁ = symCode h₂ := by omega
  have hrest : encodeSymsBase4 l₁ + 4 ^ S * encodeSymsBase4 r₁ =
      encodeSymsBase4 l₂ + 4 ^ S * encodeSymsBase4 r₂ := by omega
  have hl1 : encodeSymsBase4 l₁ < 4 ^ S :=
    lt_of_lt_of_le (encodeSymsBase4_lt l₁) (Nat.pow_le_pow_right (by decide) hl₁)
  have hl2 : encodeSymsBase4 l₂ < 4 ^ S :=
    lt_of_lt_of_le (encodeSymsBase4_lt l₂) (Nat.pow_le_pow_right (by decide) hl₂)
  have hl_eq : encodeSymsBase4 l₁ = encodeSymsBase4 l₂ := by
    have hm := congrArg (· % 4 ^ S) hrest
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hm
  have hr_eq : encodeSymsBase4 r₁ = encodeSymsBase4 r₂ := by
    rw [hl_eq] at hrest
    have h4pos : 0 < 4 ^ S := Nat.pow_pos (by decide)
    exact Nat.eq_of_mul_eq_mul_left h4pos (Nat.add_left_cancel hrest)
  have hh := symCode_inj hhead
  have hl := encodeSymsBase4_inj hl_eq
  have hr := encodeSymsBase4_inj hr_eq
  subst hh; subst hl; subst hr; rfl

/-- Total numeric configuration capacity for `(M, n, S)`: `M.numStates * (n + 2) * (3 * 16 ^ S)`. -/
def lsConfigCapacity (Q n S : Nat) : Nat :=
  Q * (n + 2) * (3 * 16 ^ S)

/-- Injective bounded numeral for `LogSpaceConfig` on input length `n` and work space `S`. -/
def encodeLSConfig (Q n S : Nat) (cfg : LogSpaceConfig) : Nat :=
  cfg.state + Q * (cfg.inPos + (n + 2) * encodeTapeSpace S cfg.work)

private theorem encodeLSConfig_lt (Q n S : Nat) (cfg : LogSpaceConfig)
    (hq : cfg.state < Q) (hpos : cfg.inPos ≤ n + 1)
    (hspace : SpaceBounded S (cfg.state, cfg.work)) :
    encodeLSConfig Q n S cfg < lsConfigCapacity Q n S := by
  unfold SpaceBounded at hspace
  dsimp only at hspace
  have hl : cfg.work.1.length ≤ S := by omega
  have hr : cfg.work.2.2.length ≤ S := by omega
  have ht := encodeTapeSpace_lt S cfg.work hl hr
  have h1 : cfg.inPos + (n + 2) * encodeTapeSpace S cfg.work < (n + 2) * (3 * 16 ^ S) := by
    calc
      cfg.inPos + (n + 2) * encodeTapeSpace S cfg.work
          < (n + 2) + (n + 2) * encodeTapeSpace S cfg.work := by omega
      _ = (n + 2) * (encodeTapeSpace S cfg.work + 1) := by ring
      _ ≤ (n + 2) * (3 * 16 ^ S) := Nat.mul_le_mul_left _ ht
  calc
    encodeLSConfig Q n S cfg
        = cfg.state + Q * (cfg.inPos + (n + 2) * encodeTapeSpace S cfg.work) := rfl
    _ < Q + Q * (cfg.inPos + (n + 2) * encodeTapeSpace S cfg.work) := by omega
    _ = Q * ((cfg.inPos + (n + 2) * encodeTapeSpace S cfg.work) + 1) := by ring
    _ ≤ Q * ((n + 2) * (3 * 16 ^ S)) := Nat.mul_le_mul_left _ h1
    _ = lsConfigCapacity Q n S := by simp only [lsConfigCapacity, Nat.mul_assoc]

private theorem encodeLSConfig_inj (Q n S : Nat) {c₁ c₂ : LogSpaceConfig}
    (hq₁ : c₁.state < Q) (hq₂ : c₂.state < Q)
    (hp₁ : c₁.inPos ≤ n + 1) (hp₂ : c₂.inPos ≤ n + 1)
    (hs₁ : SpaceBounded S (c₁.state, c₁.work)) (hs₂ : SpaceBounded S (c₂.state, c₂.work))
    (heq : encodeLSConfig Q n S c₁ = encodeLSConfig Q n S c₂) : c₁ = c₂ := by
  unfold SpaceBounded at hs₁ hs₂
  dsimp only at hs₁ hs₂
  have hl₁ : c₁.work.1.length ≤ S := by omega
  have hl₂ : c₂.work.1.length ≤ S := by omega
  simp only [encodeLSConfig] at heq
  have hQ_pos : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) hq₁
  have hq_eq : c₁.state = c₂.state := by
    have hm := congrArg (· % Q) heq
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] at hm
  have hmid : c₁.inPos + (n + 2) * encodeTapeSpace S c₁.work =
      c₂.inPos + (n + 2) * encodeTapeSpace S c₂.work := by
    rw [hq_eq] at heq
    exact Nat.eq_of_mul_eq_mul_left hQ_pos (Nat.add_left_cancel heq)
  have hp1_lt : c₁.inPos < n + 2 := Nat.lt_succ_of_le hp₁
  have hp2_lt : c₂.inPos < n + 2 := Nat.lt_succ_of_le hp₂
  have hp_eq : c₁.inPos = c₂.inPos := by
    have hm := congrArg (· % (n + 2)) hmid
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hp1_lt, Nat.mod_eq_of_lt hp2_lt] at hm
  have ht_eq : encodeTapeSpace S c₁.work = encodeTapeSpace S c₂.work := by
    rw [hp_eq] at hmid
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel hmid)
  have hw_eq := encodeTapeSpace_inj S hl₁ hl₂ ht_eq
  rcases c₁ with ⟨q₁, p₁, w₁⟩
  rcases c₂ with ⟨q₂, p₂, w₂⟩
  simp only at hq_eq hp_eq hw_eq
  subst hq_eq; subst hp_eq; subst hw_eq; rfl

private theorem fin_list_dup {V : Nat} (l : List (Fin V)) (hlen : V < l.length) : ¬ l.Nodup := by
  intro hnd
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  have hle : l.toFinset.card ≤ Fintype.card (Fin V) := Finset.card_le_univ _
  rw [Fintype.card_fin] at hle
  omega

private theorem not_nodup_exists_indices {α : Type} [DecidableEq α] :
    ∀ (l : List α), ¬ l.Nodup →
      ∃ i j : Nat, i < j ∧ ∃ (hi : i < l.length) (hj : j < l.length), l[i] = l[j]
  | [], h => absurd List.nodup_nil h
  | a :: tl, h => by
      rw [List.nodup_cons] at h
      by_cases ha : a ∈ tl
      · obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ha
        exact ⟨0, j + 1, Nat.zero_lt_succ j, Nat.zero_lt_succ _, Nat.succ_lt_succ hj, hget.symm⟩
      · have htl : ¬ tl.Nodup := fun hnd => h ⟨ha, hnd⟩
        obtain ⟨i, j, hij, hi, hj, heq⟩ := not_nodup_exists_indices tl htl
        exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, heq⟩

private theorem ls_halting_steps_le_capacity (M : LogSpaceProg) (x : Word) (S : Nat) :
    ∀ (steps : Nat) {b : Bool},
      evalLS M x steps = some b →
      (∀ t ≤ steps, match runLSOutcome M x t with
        | .inr cfg => SpaceBounded S (cfg.state, cfg.work)
        | .inl _ => True) →
      ∃ steps' ≤ lsConfigCapacity M.numStates x.length S,
        evalLS M x steps' = some b ∧
        ∀ t ≤ steps', match runLSOutcome M x t with
          | .inr cfg => SpaceBounded S (cfg.state, cfg.work)
          | .inl _ => True := by
  intro steps
  induction steps using Nat.strong_induction_on with
  | h steps ih =>
      intro b hev hspace
      by_cases hle : steps ≤ lsConfigCapacity M.numStates x.length S
      · exact ⟨steps, hle, hev, hspace⟩
      · have hgt : lsConfigCapacity M.numStates x.length S < steps := Nat.lt_of_not_ge hle
        by_cases hsmall : ∃ t < steps, (evalLS M x t).isSome
        · rcases hsmall with ⟨t, ht, hts⟩
          obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hts
          have hb_eq : b' = b := evalLS_unique M x hb' hev
          subst hb_eq
          exact ih t ht hb' fun u hu => hspace u (Nat.le_trans hu (Nat.le_of_lt ht))
        · have hrun : ∀ t < steps, ∃ cfg : LogSpaceConfig,
              runLSOutcome M x t = .inr cfg ∧ cfg.state < M.numStates ∧
              cfg.inPos ≤ x.length + 1 ∧ SpaceBounded S (cfg.state, cfg.work) := by
            intro t ht
            cases hres : runLSOutcome M x t with
            | inl b' =>
                exfalso
                exact hsmall ⟨t, ht, by simp [evalLS, hres]⟩
            | inr cfg =>
                have hbd := runLSOutcome_inBounds M x t hres
                have hsp := hspace t (Nat.le_of_lt ht)
                rw [hres] at hsp
                exact ⟨cfg, rfl, hbd.1, hbd.2, hsp⟩
          let V := lsConfigCapacity M.numStates x.length S
          let mkCode : Fin (V + 1) → Fin V := fun i =>
            let cfg := (hrun i.1 (lt_of_le_of_lt (Nat.le_of_lt_succ i.2) hgt)).choose
            have hcfg := (hrun i.1 (lt_of_le_of_lt (Nat.le_of_lt_succ i.2) hgt)).choose_spec
            ⟨encodeLSConfig M.numStates x.length S cfg,
              encodeLSConfig_lt M.numStates x.length S cfg hcfg.2.1 hcfg.2.2.1 hcfg.2.2.2⟩
          let l : List (Fin V) := (List.finRange (V + 1)).map mkCode
          have hlen : V < l.length := by simp [l]
          have hdup := fin_list_dup l hlen
          obtain ⟨i, j, hij, hi, hj, hget⟩ := not_nodup_exists_indices l hdup
          have hiV : i < V + 1 := by
            simp only [l, List.length_map, List.length_finRange] at hi; exact hi
          have hjV : j < V + 1 := by
            simp only [l, List.length_map, List.length_finRange] at hj; exact hj
          have hget_mk : mkCode ⟨i, hiV⟩ = mkCode ⟨j, hjV⟩ := by
            have hmi : l[i] = mkCode ⟨i, hiV⟩ := by
              dsimp only [l]
              rw [List.getElem_map, List.getElem_finRange]
            have hmj : l[j] = mkCode ⟨j, hjV⟩ := by
              dsimp only [l]
              rw [List.getElem_map, List.getElem_finRange]
            exact hmi.symm.trans (hget.trans hmj)
          have hcode_eq : (mkCode ⟨i, hiV⟩).1 = (mkCode ⟨j, hjV⟩).1 := congrArg Fin.val hget_mk
          have hi_lt : i < steps := lt_of_le_of_lt (Nat.le_of_lt_succ hiV) hgt
          have hj_lt : j < steps := lt_of_le_of_lt (Nat.le_of_lt_succ hjV) hgt
          have hci := (hrun i hi_lt).choose_spec
          have hcj := (hrun j hj_lt).choose_spec
          have hcfg_eq := encodeLSConfig_inj M.numStates x.length S
            hci.2.1 hcj.2.1 hci.2.2.1 hcj.2.2.1 hci.2.2.2 hcj.2.2.2 hcode_eq
          have hj_le : j ≤ steps := Nat.le_of_lt hj_lt
          have hsplit : steps = j + (steps - j) := (Nat.add_sub_of_le hj_le).symm
          let steps' := i + (steps - j)
          have hsteps'_lt : steps' < steps := by omega
          have hev_eq : runLSOutcome M x steps = runLSOutcome M x steps' := by
            rw [hsplit]
            change runLSFrom M x (j + (steps - j)) initialLSConfig =
              runLSFrom M x (i + (steps - j)) initialLSConfig
            rw [runLSFrom_add, runLSFrom_add]
            change (match runLSOutcome M x j with
              | Sum.inl b => Sum.inl b
              | Sum.inr c => runLSFrom M x (steps - j) c) =
              (match runLSOutcome M x i with
              | Sum.inl b => Sum.inl b
              | Sum.inr c => runLSFrom M x (steps - j) c)
            rw [hcj.1, hci.1, hcfg_eq]
          have hev' : evalLS M x steps' = some b := by
            unfold evalLS at hev ⊢
            rw [← hev_eq]
            exact hev
          have hspace' : ∀ u ≤ steps', match runLSOutcome M x u with
              | .inr cfg => SpaceBounded S (cfg.state, cfg.work)
              | .inl _ => True := by
            intro u hu
            by_cases hui : u ≤ i
            · exact hspace u (Nat.le_trans hui (Nat.le_of_lt hi_lt))
            · have hik : u = i + (u - i) := (Nat.add_sub_of_le (Nat.le_of_not_ge hui)).symm
              rw [hik]
              have hrun_eq : runLSOutcome M x (i + (u - i)) = runLSOutcome M x (j + (u - i)) := by
                change runLSFrom M x (i + (u - i)) initialLSConfig =
                  runLSFrom M x (j + (u - i)) initialLSConfig
                rw [runLSFrom_add, runLSFrom_add]
                change (match runLSOutcome M x i with
                  | Sum.inl b => Sum.inl b
                  | Sum.inr c => runLSFrom M x (u - i) c) =
                  (match runLSOutcome M x j with
                  | Sum.inl b => Sum.inl b
                  | Sum.inr c => runLSFrom M x (u - i) c)
                rw [hci.1, hcj.1, hcfg_eq]
              rw [hrun_eq]
              exact hspace (j + (u - i)) (by omega)
          exact ih steps' hsteps'_lt hev' hspace'

private theorem two_pow_log2_le (m : Nat) (hm : 1 ≤ m) : 2 ^ Nat.log2 m ≤ m :=
  Nat.log2_self_le (Nat.ne_of_gt hm)

private theorem logSpace_capacity_poly_bound (Q c d n : Nat) :
    lsConfigCapacity Q n (c * (Nat.log2 (n + 1) + 1) + (d + 1)) ≤
      (Q * 3 * 16 ^ (c + d + 1)) * (n + 2) ^ (4 * c + 1) := by
  have hlog : 2 ^ Nat.log2 (n + 1) ≤ n + 1 := two_pow_log2_le (n + 1) (Nat.succ_pos n)
  have h16_eq : 16 ^ (c * (Nat.log2 (n + 1) + 1) + (d + 1)) =
      16 ^ (c + d + 1) * (2 ^ Nat.log2 (n + 1)) ^ (4 * c) := by
    calc
      16 ^ (c * (Nat.log2 (n + 1) + 1) + (d + 1))
          = 16 ^ ((c + d + 1) + c * Nat.log2 (n + 1)) := by ring_nf
      _ = 16 ^ (c + d + 1) * 16 ^ (c * Nat.log2 (n + 1)) := Nat.pow_add _ _ _
      _ = 16 ^ (c + d + 1) * (2 ^ 4) ^ (c * Nat.log2 (n + 1)) := by
            congr 1
      _ = 16 ^ (c + d + 1) * (2 ^ Nat.log2 (n + 1)) ^ (4 * c) := by
            rw [← Nat.pow_mul, ← Nat.pow_mul, show 4 * (c * Nat.log2 (n + 1)) = Nat.log2 (n + 1) * (4 * c) by ring]
  have hpow : (2 ^ Nat.log2 (n + 1)) ^ (4 * c) ≤ (n + 2) ^ (4 * c) :=
    Nat.pow_le_pow_left (le_trans hlog (by omega)) (4 * c)
  calc
    lsConfigCapacity Q n (c * (Nat.log2 (n + 1) + 1) + (d + 1))
        = Q * (n + 2) * (3 * 16 ^ (c * (Nat.log2 (n + 1) + 1) + (d + 1))) := rfl
    _ = Q * (n + 2) * (3 * (16 ^ (c + d + 1) * (2 ^ Nat.log2 (n + 1)) ^ (4 * c))) := by
          rw [h16_eq]
    _ = (Q * 3 * 16 ^ (c + d + 1)) * ((2 ^ Nat.log2 (n + 1)) ^ (4 * c) * (n + 2)) := by ring
    _ ≤ (Q * 3 * 16 ^ (c + d + 1)) * ((n + 2) ^ (4 * c) * (n + 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
    _ = (Q * 3 * 16 ^ (c + d + 1)) * (n + 2) ^ (4 * c + 1) := by
          rw [← Nat.pow_succ]

/-- **Pigeonhole Halting-Time Derivation (`logSpace_poly_time`):**
Every `InBM_L` language admits a `LogSpaceProg` halting within explicit polynomial steps
`C * (|x| + 2) ^ K` while staying within `c * (Nat.log2 (|x| + 1) + 1) + (d + 1)` cells. -/
theorem logSpace_poly_time {L : Word → Bool} (h : InBM_L L) :
    ∃ (M : LogSpaceProg) (c d C K : Nat),
      M.ComputesInSpace (fun n => c * (Nat.log2 (n + 1) + 1) + (d + 1)) L ∧
      ∀ x : Word, evalLS M x (C * (x.length + 2) ^ K) = some (L x) := by
  rcases h with ⟨M, c, d, hcomp⟩
  refine ⟨M, c, d, M.numStates * 3 * 16 ^ (c + d + 1), 4 * c + 1, hcomp, fun x => ?_⟩
  obtain ⟨steps, hev, hspace⟩ := hcomp x
  obtain ⟨steps', hle, hev', _⟩ :=
    ls_halting_steps_le_capacity M x (c * (Nat.log2 (x.length + 1) + 1) + (d + 1))
      steps hev hspace
  exact evalLS_mono M x (le_trans hle (logSpace_capacity_poly_bound M.numStates c d x.length)) hev'

private def moveLSInputW (m : LSMove) (inStateW : Word) : Word :=
  let atLeft := fstWord inStateW
  let lr := sndWord inStateW
  let inL := fstWord lr
  let inR := sndWord lr
  match m with
  | .stay => inStateW
  | .right =>
      if atLeft.isEmpty then
        if inR.isEmpty then inStateW
        else pairWord [] (pairWord (inR.headD false :: inL) inR.tail)
      else pairWord [] (pairWord inL inR)
  | .left =>
      if !atLeft.isEmpty then inStateW
      else if inL.isEmpty then pairWord [true] (pairWord [] inR)
      else pairWord [] (pairWord inL.tail (inL.headD false :: inR))

private def moveWorkW (m : LSMove) (tapeW : Word) : Word :=
  match m with
  | .left => leftTapeW tapeW
  | .stay => tapeW
  | .right => rightTapeW tapeW

private def encLSInState (x : Word) (pos : Nat) : Word :=
  if pos = 0 then pairWord [true] (pairWord [] x)
  else pairWord [] (pairWord (x.take (pos - 1)).reverse (x.drop (pos - 1)))

private theorem take_succ_eq_cf {α : Type} :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length),
      xs.take (k + 1) = xs.take k ++ [xs[k]]
  | _ :: _, 0, _ => rfl
  | x :: xs, k + 1, hk => by
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (x :: ·) (take_succ_eq_cf xs k (Nat.lt_of_succ_lt_succ hk))

private theorem drop_eq_cons_cf {α : Type} :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length),
      xs.drop k = xs[k] :: xs.drop (k + 1)
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => drop_eq_cons_cf xs k (Nat.lt_of_succ_lt_succ hk)

private theorem encLSInState_correct (x : Word) (pos : Nat) (hpos : pos ≤ x.length + 1)
    (m : LSMove) :
    moveLSInputW m (encLSInState x pos) = encLSInState x (m.applyInput x.length pos) := by
  cases m with
  | stay => rfl
  | right =>
      by_cases h0 : pos = 0
      · subst h0
        simp [encLSInState, moveLSInputW, LSMove.applyInput]
      · simp only [encLSInState, h0, ↓reduceIte, moveLSInputW, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_nil, ↓reduceIte, LSMove.applyInput]
        by_cases hdrop : x.drop (pos - 1) = []
        · have hge : x.length ≤ pos - 1 := List.drop_eq_nil_iff.mp hdrop
          have hpos_eq : pos = x.length + 1 := by omega
          subst hpos_eq
          simp
        · obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hdrop
          have hlt : pos - 1 < x.length := by
            by_contra hge
            rw [List.drop_of_length_le (Nat.le_of_not_lt hge)] at hcons
            cases hcons
          have hmin : min (pos + 1) (x.length + 1) = pos + 1 := Nat.min_eq_left (by omega)
          have hdrop_eq := drop_eq_cons_cf x (pos - 1) hlt
          rw [show pos - 1 + 1 = pos by omega] at hdrop_eq
          rw [hcons] at hdrop_eq
          have hhd : x[pos - 1] = hd := (List.cons.inj hdrop_eq).1.symm
          have hdrop' : x.drop pos = tl := (List.cons.inj hdrop_eq).2.symm
          have htake : x.take pos = x.take (pos - 1) ++ [hd] := by
            have h1 : pos = (pos - 1) + 1 := by omega
            conv_lhs => rw [h1]
            rw [take_succ_eq_cf x (pos - 1) hlt, hhd]
          rw [hcons]
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
            List.tail_cons, hmin, Nat.add_eq_zero_iff, Nat.add_sub_cancel, htake,
            List.reverse_append, List.reverse_singleton, List.singleton_append, hdrop']
          simp [h0]
  | left =>
      by_cases h0 : pos = 0
      · subst h0
        simp [encLSInState, moveLSInputW, LSMove.applyInput]
      · simp only [encLSInState, h0, ↓reduceIte, moveLSInputW, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, LSMove.applyInput]
        by_cases h1 : pos = 1
        · subst h1
          simp
        · have hpos2 : 2 ≤ pos := by omega
          have hlt : pos - 2 < x.length := by omega
          have htake : x.take (pos - 1) = x.take (pos - 2) ++ [x[pos - 2]] := by
            rw [show pos - 1 = (pos - 2) + 1 by omega, take_succ_eq_cf x (pos - 2) hlt]
          have hrev_cons : (x.take (pos - 1)).reverse =
              x[pos - 2] :: (x.take (pos - 2)).reverse := by
            rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
          have hdrop_cons : x[pos - 2] :: x.drop (pos - 1) = x.drop (pos - 2) := by
            have := (drop_eq_cons_cf x (pos - 2) hlt).symm
            simpa [show pos - 2 + 1 = pos - 1 by omega] using this
          rw [hrev_cons]
          simp [show pos - 1 ≠ 0 by omega, show pos - 1 - 1 = pos - 2 by omega, hdrop_cons]

private def encLSTape (t : BinaryMachine.TapeData) : Word :=
  pairWord (encSymList t.1) (pairWord (encSym t.2.1) (encSymList t.2.2))

private theorem moveWorkW_correct (m : LSMove) (t : BinaryMachine.TapeData) :
    moveWorkW m (encLSTape t) = encLSTape (m.applyWork t) := by
  cases m with
  | left => exact leftTapeW_enc t
  | stay => rfl
  | right => exact rightTapeW_enc t

private def encLSCfgOn (x : Word) : Sum Bool LogSpaceConfig → Word
  | .inl b => pairWord [b] []
  | .inr cfg =>
      pairWord [] (pairWord (List.replicate cfg.state true)
        (pairWord (encLSInState x cfg.inPos) (encLSTape cfg.work)))

private def lsExecActionW (Q : Nat) (act : LSStepAction Q) (inStateW tapeW : Word) : Word :=
  match act with
  | .halt b => pairWord [b] []
  | .cont q' inMove wSym wMove =>
      pairWord [] (pairWord (List.replicate q'.1 true)
        (pairWord (moveLSInputW inMove inStateW) (moveWorkW wMove (writeTapeW wSym tapeW))))

private def lsDispatchSymW (M : LogSpaceProg) (q : Fin M.numStates)
    (inStateW tapeW : Word) : Word :=
  let atLeft := fstWord inStateW
  let inR := sndWord (sndWord inStateW)
  let wHead := fstWord (sndWord tapeW)
  let bySym (inSym : LSInputSym) : Word :=
    if wHead == encSym none then lsExecActionW M.numStates (M.trans q inSym none) inStateW tapeW
    else if wHead == encSym (some false) then
      lsExecActionW M.numStates (M.trans q inSym (some false)) inStateW tapeW
    else lsExecActionW M.numStates (M.trans q inSym (some true)) inStateW tapeW
  if !atLeft.isEmpty then bySym .leftEnd
  else if inR.isEmpty then bySym .rightEnd
  else bySym (.bit (inR.headD false))

private def lsDispatchStatesW (M : LogSpaceProg) : (k : Nat) → k ≤ M.numStates → Word → Word
  | 0, _, cfgW => cfgW
  | k + 1, hk, cfgW =>
      let qW := fstWord (sndWord cfgW)
      let inStateW := fstWord (sndWord (sndWord cfgW))
      let tapeW := sndWord (sndWord (sndWord cfgW))
      if qW == List.replicate k true then
        lsDispatchSymW M ⟨k, hk⟩ inStateW tapeW
      else
        lsDispatchStatesW M k (Nat.le_of_lt hk) cfgW

private def lsStepWord (M : LogSpaceProg) (cfgW : Word) : Word :=
  if !(fstWord cfgW).isEmpty then cfgW
  else lsDispatchStatesW M M.numStates le_rfl cfgW

private theorem lsDispatchSymW_eq (M : LogSpaceProg) (q : Fin M.numStates)
    (x : Word) (pos : Nat) (t : BinaryMachine.TapeData) :
    lsDispatchSymW M q (encLSInState x pos) (encLSTape t) =
      lsExecActionW M.numStates (M.trans q (readLSInput x pos) t.2.1)
        (encLSInState x pos) (encLSTape t) := by
  dsimp only [lsDispatchSymW]
  have hbranch : ∀ (inW : Word) (inSym : LSInputSym),
      (if fstWord (sndWord (encLSTape t)) == encSym none then
        lsExecActionW M.numStates (M.trans q inSym none) inW (encLSTape t)
       else if fstWord (sndWord (encLSTape t)) == encSym (some false) then
        lsExecActionW M.numStates (M.trans q inSym (some false)) inW (encLSTape t)
       else
        lsExecActionW M.numStates (M.trans q inSym (some true)) inW (encLSTape t)) =
      lsExecActionW M.numStates (M.trans q inSym t.2.1) inW (encLSTape t) := by
    intro inW inSym
    simp only [encLSTape, sndWord_pairWord, fstWord_pairWord]
    cases t.2.1 with
    | none => simp [encSym]
    | some b => cases b <;> simp [encSym]
  by_cases h0 : pos = 0
  · subst h0
    simp only [encLSInState, ↓reduceIte, fstWord_pairWord, List.isEmpty_cons, Bool.not_false,
      readLSInput]
    exact hbranch _ .leftEnd
  · have h_at : (fstWord (encLSInState x pos)).isEmpty = true := by
      simp [encLSInState, h0]
    rw [h_at]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, readLSInput, h0]
    by_cases hlt : pos - 1 < x.length
    · have h_r : (sndWord (sndWord (encLSInState x pos))).isEmpty = false := by
        simp only [encLSInState, h0, ↓reduceIte, sndWord_pairWord]
        rw [drop_eq_cons_cf x (pos - 1) hlt]
        rfl
      have h_hd : (sndWord (sndWord (encLSInState x pos))).headD false = x[pos - 1] := by
        simp only [encLSInState, h0, ↓reduceIte, sndWord_pairWord]
        rw [drop_eq_cons_cf x (pos - 1) hlt]
        rfl
      rw [h_r, h_hd]
      simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
      exact hbranch _ (.bit x[pos - 1])
    · have hdrop : x.drop (pos - 1) = [] := List.drop_of_length_le (Nat.le_of_not_lt hlt)
      have h_r : (sndWord (sndWord (encLSInState x pos))).isEmpty = true := by
        simp [encLSInState, h0, hdrop]
      rw [h_r]
      simp only [↓reduceIte, hlt, ↓reduceDIte]
      exact hbranch _ .rightEnd

private theorem lsStepWord_halt (M : LogSpaceProg) (x : Word) (b : Bool) :
    lsStepWord M (encLSCfgOn x (.inl b)) = encLSCfgOn x (.inl b) := by
  simp [lsStepWord, encLSCfgOn]

private theorem lsStepWord_correct (M : LogSpaceProg) (x : Word) (cfg : LogSpaceConfig)
    (hq : cfg.state < M.numStates) (hpos : cfg.inPos ≤ x.length + 1) :
    lsStepWord M (encLSCfgOn x (.inr cfg)) = encLSCfgOn x (stepLSConfig M x cfg) := by
  have hdisp : ∀ (k : Nat) (hk : k ≤ M.numStates),
      cfg.state < k →
      lsDispatchStatesW M k hk (encLSCfgOn x (.inr cfg)) =
        lsDispatchSymW M ⟨cfg.state, hq⟩ (encLSInState x cfg.inPos) (encLSTape cfg.work) := by
    intro k hk hlt
    induction k with
    | zero => omega
    | succ k ih =>
        dsimp only [lsDispatchStatesW, encLSCfgOn]
        simp only [fstWord_pairWord, sndWord_pairWord]
        by_cases heq : cfg.state = k
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte]
        · have hne : (List.replicate cfg.state true == List.replicate k true) = false := by
            by_cases hbeq : (List.replicate cfg.state true == List.replicate k true) = true
            · rw [beq_iff_eq] at hbeq
              exact absurd (by simpa using congrArg List.length hbeq) heq
            · cases h : (List.replicate cfg.state true == List.replicate k true) <;> simp_all
          rw [hne]
          exact ih (Nat.le_of_lt hk) (by omega)
  dsimp only [lsStepWord]
  have h_at : (fstWord (encLSCfgOn x (.inr cfg))).isEmpty = true := by simp [encLSCfgOn]
  rw [h_at]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hdisp M.numStates le_rfl hq, lsDispatchSymW_eq]
  simp only [stepLSConfig, hq, ↓reduceDIte]
  cases M.trans ⟨cfg.state, hq⟩ (readLSInput x cfg.inPos) cfg.work.2.1 with
  | halt b => rfl
  | cont q' inMove wSym wMove =>
      simp only [lsExecActionW, encLSCfgOn]
      rw [encLSInState_correct x cfg.inPos hpos inMove]
      have hwr : writeTapeW wSym (encLSTape cfg.work) = encLSTape (BinaryMachine.write wSym cfg.work) :=
        writeTapeW_enc wSym cfg.work
      rw [hwr, moveWorkW_correct]

private theorem core_moveLSInputW (m : LSMove) : CorePolyTimeFn (moveLSInputW m) := by
  have hatLeft := core_fst
  have hlr := core_snd
  have hinL := core_fst_of hlr
  have hinR := core_snd_of hlr
  cases m with
  | stay => exact core_id.of_eq fun _ => rfl
  | right =>
      have hnonEmpty := core_pair (core_const [])
        (core_pair (core_ite (core_comp core_headBit hinR) (core_consBit_of hinL true)
          (core_consBit_of hinL false)) (core_tailW_of hinR))
      have hres := core_ite (core_isNil_of hatLeft)
        (core_ite (core_isNil_of hinR) core_id hnonEmpty)
        (core_pair (core_const []) (core_pair hinL hinR))
      refine hres.of_eq fun w => ?_
      dsimp only [moveLSInputW]
      cases (fstWord w).isEmpty <;> cases sndWord (sndWord w) with
      | nil => simp
      | cons b _ => cases b <;> simp
  | left =>
      have hnonEmptyL := core_pair (core_const [])
        (core_pair (core_tailW_of hinL)
          (core_ite (core_comp core_headBit hinL) (core_consBit_of hinR true)
            (core_consBit_of hinR false)))
      have hres := core_ite (core_isNil_of hatLeft)
        (core_ite (core_isNil_of hinL)
          (core_pair (core_const [true]) (core_pair (core_const []) hinR))
          hnonEmptyL)
        core_id
      refine hres.of_eq fun w => ?_
      dsimp only [moveLSInputW]
      cases (fstWord w).isEmpty with
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases fstWord (sndWord w) with
          | nil => simp
          | cons b _ => cases b <;> simp
      | false =>
          simp

private theorem core_moveWorkW (m : LSMove) : CorePolyTimeFn (moveWorkW m) := by
  cases m with
  | left => exact core_leftTapeW
  | stay => exact core_id.of_eq fun _ => rfl
  | right => exact core_rightTapeW

private theorem core_lsExecActionW (Q : Nat) (act : LSStepAction Q) :
    CorePolyTimeFn (fun z => lsExecActionW Q act (fstWord z) (sndWord z)) := by
  cases act with
  | halt b => exact (core_const (pairWord [b] [])).of_eq fun _ => rfl
  | cont q' inMove wSym wMove =>
      exact (core_pair (core_const [])
        (core_pair (core_const (List.replicate q'.1 true))
          (core_pair (core_comp (core_moveLSInputW inMove) core_fst)
            (core_comp (core_moveWorkW wMove)
              (core_comp (core_writeTapeW wSym) core_snd))))).of_eq fun _ => rfl

private theorem core_lsDispatchSymW (M : LogSpaceProg) (q : Fin M.numStates) :
    CorePolyTimeFn (fun z => lsDispatchSymW M q (fstWord z) (sndWord z)) := by
  have hIn : CorePolyTimeFn fstWord := core_fst
  have hTape : CorePolyTimeFn sndWord := core_snd
  have hatLeft := core_fst_of hIn
  have hinR := core_snd_of (core_snd_of hIn)
  have hwHead := core_fst_of (core_snd_of hTape)
  let hBySym : (inSym : LSInputSym) →
      CorePolyTimeFn (fun z =>
        if fstWord (sndWord (sndWord z)) == encSym none then
          lsExecActionW M.numStates (M.trans q inSym none) (fstWord z) (sndWord z)
        else if fstWord (sndWord (sndWord z)) == encSym (some false) then
          lsExecActionW M.numStates (M.trans q inSym (some false)) (fstWord z) (sndWord z)
        else
          lsExecActionW M.numStates (M.trans q inSym (some true)) (fstWord z) (sndWord z)) :=
    fun inSym =>
      (core_ite (core_eq hwHead (core_const (encSym none)))
        (core_lsExecActionW M.numStates (M.trans q inSym none))
        (core_ite (core_eq hwHead (core_const (encSym (some false))))
          (core_lsExecActionW M.numStates (M.trans q inSym (some false)))
          (core_lsExecActionW M.numStates (M.trans q inSym (some true))))).of_eq fun z => by
        cases fstWord (sndWord (sndWord z)) == encSym none <;>
          cases fstWord (sndWord (sndWord z)) == encSym (some false) <;> simp
  have hres := core_ite (core_isNil_of hatLeft)
    (core_ite (core_isNil_of hinR) (hBySym .rightEnd)
      (core_ite (core_comp core_headBit hinR) (hBySym (.bit true)) (hBySym (.bit false))))
    (hBySym .leftEnd)
  refine hres.of_eq fun z => ?_
  dsimp only [lsDispatchSymW]
  cases (fstWord (fstWord z)).isEmpty with
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases sndWord (sndWord (fstWord z)) with
      | nil => simp
      | cons b _ => cases b <;> simp
  | false =>
      simp

private theorem core_lsDispatchStatesW (M : LogSpaceProg) :
    ∀ (k : Nat) (hk : k ≤ M.numStates), CorePolyTimeFn (lsDispatchStatesW M k hk)
  | 0, _ => core_id.of_eq fun _ => rfl
  | k + 1, hk => by
      have hqW := core_fst_of core_snd
      have hinW := core_fst_of (core_snd_of core_snd)
      have htW := core_snd_of (core_snd_of core_snd)
      have hcur := core_comp (core_lsDispatchSymW M ⟨k, hk⟩) (core_pair hinW htW)
      have hrest := core_lsDispatchStatesW M k (Nat.le_of_lt hk)
      refine (core_ite (core_eq hqW (core_const (List.replicate k true))) hcur hrest).of_eq
        fun w => ?_
      dsimp only [lsDispatchStatesW]
      cases (fstWord (sndWord w) == List.replicate k true) <;> simp

private theorem core_lsStepWord (M : LogSpaceProg) : CorePolyTimeFn (lsStepWord M) :=
  (core_ite (core_isNil_of core_fst) (core_lsDispatchStatesW M M.numStates le_rfl) core_id).of_eq
    fun w => by
      dsimp only [lsStepWord]
      cases fstWord w <;> simp

private theorem nat_log2_le_self : ∀ m : Nat, Nat.log2 m ≤ m
  | 0 => by decide
  | k + 1 =>
      Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le (Nat.succ_ne_zero k)))

private theorem encLSCfgOn_length_le (c d Q : Nat) (x : Word)
    (out : Sum Bool LogSpaceConfig)
    (hout : match out with
      | .inl _ => True
      | .inr cfg => cfg.state < Q ∧ cfg.inPos ≤ x.length + 1 ∧
          SpaceBounded (c * (Nat.log2 (x.length + 1) + 1) + (d + 1)) (cfg.state, cfg.work)) :
    (encLSCfgOn x out).length ≤ (2 * Q + 8 * c + 4 * d + 25) * (x.length + 1) := by
  have hx1 : 1 ≤ x.length + 1 := Nat.succ_pos _
  cases out with
  | inl b =>
      simp only [encLSCfgOn, pairWord_length, List.length_singleton, List.length_nil]
      nlinarith
  | inr cfg =>
      obtain ⟨hq, _, hspace⟩ := hout
      unfold SpaceBounded at hspace
      dsimp only at hspace
      have hlog : Nat.log2 (x.length + 1) ≤ x.length + 1 := nat_log2_le_self (x.length + 1)
      have hS_le : c * (Nat.log2 (x.length + 1) + 1) + (d + 1) ≤
          (2 * c + d + 1) * (x.length + 1) := by
        have h1 : Nat.log2 (x.length + 1) + 1 ≤ 2 * (x.length + 1) := by omega
        calc
          c * (Nat.log2 (x.length + 1) + 1) + (d + 1)
              ≤ c * (2 * (x.length + 1)) + (d + 1) * (x.length + 1) := by
                have := Nat.mul_le_mul_left c h1
                nlinarith
          _ = (2 * c + d + 1) * (x.length + 1) := by ring
      have hin_len : (encLSInState x cfg.inPos).length ≤ 2 * x.length + 4 := by
        by_cases h0 : cfg.inPos = 0
        · rw [h0]
          simp only [encLSInState, ↓reduceIte, pairWord_length, List.length_singleton,
            List.length_nil]
          omega
        · simp only [encLSInState, h0, ↓reduceIte, pairWord_length, List.length_reverse,
            List.length_nil]
          have htd := congrArg List.length (List.take_append_drop (cfg.inPos - 1) x)
          rw [List.length_append] at htd
          omega
      have ht_len : (encLSTape cfg.work).length ≤
          4 * (c * (Nat.log2 (x.length + 1) + 1) + (d + 1)) + 6 := by
        simp only [encLSTape, pairWord_length, encSymList_length,
          HeytingFPBinaryBridge.encSym_length]
        omega
      have hrep_len : (List.replicate cfg.state true).length ≤ Q := by
        simp only [List.length_replicate]
        omega
      simp only [encLSCfgOn, pairWord_length, List.length_nil]
      nlinarith

/-- Every deterministic logarithmic-space language `InBM_L L` is computable as a singleton Boolean
`CorePolyTimeFn`. -/
theorem inBM_L_implies_corePolyTimeFn {L : Word → Bool} (h : InBM_L L) :
    CorePolyTimeFn (fun x => [L x]) := by
  rcases h with ⟨M, c, d, hcomp⟩
  let S : Nat → Nat := fun n => c * (Nat.log2 (n + 1) + 1) + (d + 1)
  let K := 4 * c + 1
  let C := M.numStates * 3 * 16 ^ (c + d + 1)
  let C' := C * 2 ^ K + 1
  let T : Word → Nat := fun x => C' * (x.length + 1) ^ K
  have hrun_ok : ∀ x : Word, ∃ steps ≤ T x,
      evalLS M x steps = some (L x) ∧
      ∀ t ≤ steps, match runLSOutcome M x t with
        | .inr cfg => SpaceBounded (S x.length) (cfg.state, cfg.work)
        | .inl _ => True := by
    intro x
    obtain ⟨steps₀, hev₀, hsp₀⟩ := hcomp x
    obtain ⟨steps, hcap, hev, hsp⟩ :=
      ls_halting_steps_le_capacity M x (S x.length) steps₀ hev₀ hsp₀
    have hpoly : lsConfigCapacity M.numStates x.length (S x.length) ≤ T x := by
      have hb := logSpace_capacity_poly_bound M.numStates c d x.length
      have hx2 : x.length + 2 ≤ 2 * (x.length + 1) := by omega
      have hpow : (x.length + 2) ^ K ≤ 2 ^ K * (x.length + 1) ^ K :=
        (Nat.pow_le_pow_left hx2 K).trans_eq (Nat.mul_pow _ _ _)
      calc
        lsConfigCapacity M.numStates x.length (S x.length)
            ≤ C * (x.length + 2) ^ K := hb
        _ ≤ C * (2 ^ K * (x.length + 1) ^ K) := Nat.mul_le_mul_left C hpow
        _ = (C * 2 ^ K) * (x.length + 1) ^ K := by simp only [Nat.mul_assoc]
        _ ≤ C' * (x.length + 1) ^ K := Nat.mul_le_mul_right _ (Nat.le_succ _)
    exact ⟨steps, le_trans hcap hpoly, hev, hsp⟩
  let stepFn : Bool → Word → Word → Word := fun _ acc _ => lsStepWord M acc
  have hbud : CorePolyTimeFn (fun x => List.replicate (T x) true) := core_polyBudget C' K
  have hinit : CorePolyTimeFn (fun x => encLSCfgOn x (.inr initialLSConfig)) :=
    (core_pair (core_const [])
      (core_pair (core_const [])
        (core_pair (core_pair (core_const [true]) (core_pair (core_const []) core_id))
          (core_const (encLSTape ([], none, [])))))).of_eq fun _ => by
      simp only [encLSCfgOn, initialLSConfig, encLSInState, ↓reduceIte, List.replicate_zero]
  have hstep : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp (core_lsStepWord M) (core_fst_of core_snd)).of_eq fun _ => rfl
  let Inv (x acc : Word) : Prop :=
    ∃ steps : Nat, steps ≤ T x ∧ evalLS M x steps = some (L x) ∧
      (∀ u ≤ steps, match runLSOutcome M x u with
        | .inr cfg => SpaceBounded (S x.length) (cfg.state, cfg.work)
        | .inl _ => True) ∧
      ∃ t ≤ steps, acc = encLSCfgOn x (runLSOutcome M x t)
  let cB := 2 * M.numStates + 8 * c + 4 * d + 25
  have hloop := core_loopBits_bounded hbud hinit hstep Inv cB 1
    (fun x => by
      obtain ⟨steps, hle, hev, hsp⟩ := hrun_ok x
      exact ⟨steps, hle, hev, hsp, 0, Nat.zero_le _, rfl⟩)
    (fun x _ acc ⟨steps, hle, hev, hsp, t, ht_le, hacc⟩ => by
      subst hacc
      have ht_ok : match runLSOutcome M x t with
          | .inl _ => True
          | .inr cfg => cfg.state < M.numStates ∧ cfg.inPos ≤ x.length + 1 ∧
              SpaceBounded (S x.length) (cfg.state, cfg.work) := by
        cases hres : runLSOutcome M x t with
        | inl _ => trivial
        | inr cfg =>
            have hbd := runLSOutcome_inBounds M x t hres
            have hsp_t := hsp t ht_le
            rw [hres] at hsp_t
            exact ⟨hbd.1, hbd.2, hsp_t⟩
      refine ⟨?_, ?_⟩
      · simpa only [Nat.pow_one] using encLSCfgOn_length_le c d M.numStates x _ ht_ok
      · cases hres : runLSOutcome M x t with
        | inl b =>
            refine ⟨steps, hle, hev, hsp, t, ht_le, ?_⟩
            dsimp only [stepFn]
            rw [lsStepWord_halt, hres]
        | inr cfg =>
            rw [hres] at ht_ok
            have hne : t ≠ steps := by
              intro heq
              subst heq
              simp only [evalLS, hres] at hev
              cases hev
            have ht_lt : t < steps := lt_of_le_of_ne ht_le hne
            refine ⟨steps, hle, hev, hsp, t + 1, ht_lt, ?_⟩
            dsimp only [stepFn]
            rw [lsStepWord_correct M x cfg ht_ok.1 ht_ok.2.1]
            have hsucc : runLSOutcome M x (t + 1) = stepLSConfig M x cfg := by
              dsimp only [runLSOutcome] at hres ⊢
              rw [runLSFrom_add, hres]
              dsimp only [runLSFrom]
              cases stepLSConfig M x cfg <;> rfl
            rw [hsucc])
  have hstep_run : ∀ (x : Word) (k : Nat),
      (List.replicate k true).foldl (fun a b => stepFn b a x)
        (encLSCfgOn x (.inr initialLSConfig)) = encLSCfgOn x (runLSOutcome M x k) := by
    intro x k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.replicate_add, List.foldl_append, ih]
        dsimp only [List.replicate, List.foldl, stepFn]
        cases hres : runLSOutcome M x k with
        | inl b =>
            rw [lsStepWord_halt]
            have hsucc : runLSOutcome M x (k + 1) = .inl b := by
              dsimp only [runLSOutcome] at hres ⊢
              rw [runLSFrom_add, hres]
            rw [hsucc]
        | inr cfg =>
            have hbd := runLSOutcome_inBounds M x k hres
            rw [lsStepWord_correct M x cfg hbd.1 hbd.2]
            have hsucc : runLSOutcome M x (k + 1) = stepLSConfig M x cfg := by
              dsimp only [runLSOutcome] at hres ⊢
              rw [runLSFrom_add, hres]
              dsimp only [runLSFrom]
              cases stepLSConfig M x cfg <;> rfl
            rw [hsucc]
  have hhalt_rep : ∀ (x : Word) (m : Nat) (b : Bool),
      (List.replicate m true).foldl (fun a c => stepFn c a x) (encLSCfgOn x (.inl b)) =
        encLSCfgOn x (.inl b) := by
    intro x m b
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [List.replicate_add, List.foldl_append, ih]
        exact lsStepWord_halt M x b
  refine (core_fst_of hloop).of_eq fun x => ?_
  obtain ⟨steps, hle, hev, _⟩ := hrun_ok x
  have hsplit : T x = steps + (T x - steps) := (Nat.add_sub_of_le hle).symm
  have hfold : (List.replicate (T x) true).foldl (fun a b => stepFn b a x)
      (encLSCfgOn x (.inr initialLSConfig)) = pairWord [L x] [] := by
    conv_lhs => rw [hsplit, List.replicate_add, List.foldl_append]
    rw [hstep_run x steps]
    have h_inl : runLSOutcome M x steps = .inl (L x) := by
      unfold evalLS at hev
      cases hres : runLSOutcome M x steps with
      | inl b =>
          rw [hres] at hev
          cases hev
          rfl
      | inr _ =>
          rw [hres] at hev
          cases hev
    rw [h_inl, hhalt_rep]
    rfl
  dsimp only [T] at hfold
  rw [hfold, fstWord_pairWord]

/-- **Log-Space lies in Deterministic Polynomial Time (`inBM_L_implies_inBM_P`):**
Every `InBM_L` language belongs to `ClockedAlternationCore.InBM_P`. -/
theorem inBM_L_implies_inBM_P {L : Word → Bool} (h : InBM_L L) :
    ClockedAlternationCore.InBM_P L :=
  (inBM_P_iff_clockedInBM_P L).mp
    ((inBM_P_iff_corePolyTimeFn_singleton L).mpr (inBM_L_implies_corePolyTimeFn h))

/-- **Log-Space lies in Deterministic Polynomial Space (`inBM_L_implies_inBM_PSPACE`):**
Every `InBM_L` language belongs to `InBM_PSPACE`. -/
theorem inBM_L_implies_inBM_PSPACE {L : Word → Bool} (h : InBM_L L) :
    InBM_PSPACE L :=
  inTieredWordComputable_implies_inBM_PSPACE
    (bmPolyTimeFn_to_inTieredWordComputable_one
      ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (inBM_L_implies_corePolyTimeFn h)))


end PNP.ConsFreePrograms
