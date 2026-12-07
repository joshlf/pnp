/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Uniform Circuit Complexity (Ruzzo 1981): Core Circuits, Connection Languages, and Alternating Machines

This module establishes the foundational definitions and structural theorems for Walter L. Ruzzo,
*On uniform circuit complexity*, Journal of Computer and System Sciences 22(3):365–383, 1981,
`doi:10.1016/0022-0000(81)90038-6`.

1. **Bounded fan-in Boolean circuits (`RuzzoCircuit`):** Top-down indexed acyclic DAGs over `AND`,
   `OR`, `NOT`, input, and constant gates, with designated output gate `0` and topological child
   ordering (`g < child < size`), exact evaluation `eval`, depth `depth`, and Boolean/composition
   constructions (`negCircuit`, `andCircuit`, `orCircuit`, `composeCircuit`).
2. **Connection languages (`L_DC` and `L_EC`):** The direct connection language `directConnLang`
   (immediate gate types and single-edge parent-to-child links) and extended connection language
   `extendedConnLang` (directed paths of length `≤ bitWidth (Z n)` = `O(log Z(n))` in `{L, R}*`),
   with canonical register encodings and path roundtrip lemmas.
3. **Concrete alternating bit-register machines (`RuzzoATM`):** A finite-program random-access
   alternating machine model with explicit halting time (`HaltsIn`), space accounting
   (`SpaceBoundedRun`), deterministic and nondeterministic subclasses (`IsDet`, `IsNondet`),
   duality/Boolean closure (`dualATM`, `andATM`, `orATM`), and simultaneous complexity classes
   `InATISP`, `InDTIME`, `InDSPACE`, `InNSPACE`, `InALOGTIME`, `InL`, `InNL`, `InP`.
4. **Ruzzo's uniformity hierarchy (`U_E`, `U_D`, `U_E^*`, `U_BC`):**
   - `IsUEUniform` (`L_EC ∈ DTIME(O(log Z))`),
   - `IsUDUniform` (`L_DC ∈ DTIME(O(log Z))`),
   - `IsUEStarUniform` (`L_EC ∈ ATISP(O(T), O(log Z))`),
   - `IsUBCUniform` (`L_DC ∈ DSPACE(O(log Z))`, Borodin–Cook logspace uniformity).
   Proves the exact inclusion chain `U_E ⊆ U_D ⊆ U_BC` and `U_E ⊆ U_E^*` (for `log Z ≤ O(T)`),
   program relocation combinators (`relocateProg`), verified `O(S)` bit-register gadgets, and
   unconditional closure under Boolean operations (`¬`, `∧`, `∨`).
-/

namespace PNP.Ruzzo81UniformCircuitCore

/-! ## Section 1: Words, Bit Widths, and Bounded Fan-In Circuits -/

/-- A binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Convert a binary word `x` to a function `Fin x.length → Bool`. -/
def wordToVec (x : Word) : Fin x.length → Bool :=
  fun i => x[i.1]'i.2

/-- Binary bit width `⌊log₂ m⌋ + 1`, always at least `1`. -/
def bitWidth (m : Nat) : Nat :=
  Nat.log2 m + 1

/-- `bitWidth m` is always positive. -/
theorem bitWidth_pos (m : Nat) : 0 < bitWidth m := by
  unfold bitWidth; omega

/-- Every natural number `m` is strictly bounded by `2 ^ bitWidth m`. -/
theorem lt_two_pow_bitWidth (m : Nat) : m < 2 ^ bitWidth m := by
  unfold bitWidth
  by_cases hm : m = 0
  · subst hm; simp
  · exact Nat.lt_log2_self

/-- `bitWidth` is monotone. -/
theorem bitWidth_mono {a b : Nat} (h : a ≤ b) : bitWidth a ≤ bitWidth b := by
  unfold bitWidth
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    have hpow : 2 ^ Nat.log2 a ≤ a := (Nat.le_log2 ha).1 (le_refl _)
    have hle : Nat.log2 a ≤ Nat.log2 b := (Nat.le_log2 hb).2 (le_trans hpow h)
    omega

/-- Upper bound `bitWidth m ≤ k` whenever `m < 2 ^ k` and `0 < k`. -/
theorem bitWidth_le_of_lt_two_pow {m k : Nat} (hk : 0 < k) (h : m < 2 ^ k) : bitWidth m ≤ k := by
  unfold bitWidth
  by_cases hm : m = 0
  · subst hm; simp; omega
  · have hlt : Nat.log2 m < k := (Nat.log2_lt hm).2 h
    omega

/-- `bitWidth (2 ^ k) = k + 1`. -/
theorem bitWidth_two_pow (k : Nat) : bitWidth (2 ^ k) = k + 1 := by
  unfold bitWidth
  have h1 : 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos k)
  have hle : k ≤ Nat.log2 (2 ^ k) := (Nat.le_log2 h1).2 (le_refl _)
  have hlt : Nat.log2 (2 ^ k) < k + 1 :=
    (Nat.log2_lt h1).2 (Nat.pow_lt_pow_right (by omega) (by omega))
  omega

/-- `bitWidth (m / 2) ≤ bitWidth m`. -/
theorem bitWidth_div_two_le (m : Nat) : bitWidth (m / 2) ≤ bitWidth m :=
  bitWidth_mono (Nat.div_le_self m 2)

/-- For `m ≥ 2`, `bitWidth (m / 2) + 1 = bitWidth m`. -/
theorem bitWidth_div_two_succ {m : Nat} (hm : 2 ≤ m) : bitWidth (m / 2) + 1 = bitWidth m := by
  unfold bitWidth
  have hm0 : m ≠ 0 := by omega
  have hd0 : m / 2 ≠ 0 := by omega
  have hle1 : Nat.log2 (m / 2) + 1 ≤ Nat.log2 m := by
    rw [Nat.le_log2 hm0, Nat.pow_succ]
    have h1 : 2 ^ Nat.log2 (m / 2) ≤ m / 2 := (Nat.le_log2 hd0).1 (le_refl _)
    omega
  have hlt2 : Nat.log2 m < Nat.log2 (m / 2) + 2 := by
    rw [Nat.log2_lt hm0, Nat.pow_succ, Nat.pow_succ]
    have h2 : m / 2 < 2 ^ (Nat.log2 (m / 2) + 1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at h2
    omega
  omega

/-- Gate operations of a bounded fan-in Boolean circuit. -/
inductive GateType where
  | constFalse
  | constTrue
  | input (idx : Nat)
  | notGate
  | andGate
  | orGate
  deriving DecidableEq, Repr

/-- A single gate node storing its operation and up to two child indices. -/
structure RuzzoGate where
  -- Operation computed at this gate.
  kind : GateType
  -- Left (or unary) child gate index.
  left : Nat
  -- Right child gate index.
  right : Nat
  deriving DecidableEq, Repr

/-- A bounded fan-in acyclic Boolean circuit on `n` inputs, top-down indexed with output at gate `0`. -/
structure RuzzoCircuit (n : Nat) where
  -- Number of gates (`0 .. size - 1`).
  size : Nat
  -- Every circuit has at least one gate (so gate `0` is in bounds).
  size_pos : 0 < size
  -- Gate description at each index.
  gate : Nat → RuzzoGate
  -- Top-down acyclicity (`g < child < size`) and input-index validity.
  acyclic : ∀ g < size,
    match (gate g).kind with
    | .andGate | .orGate =>
      g < (gate g).left ∧ (gate g).left < size ∧ g < (gate g).right ∧ (gate g).right < size
    | .notGate => g < (gate g).left ∧ (gate g).left < size
    | .input i => i < n
    | .constFalse | .constTrue => True

/-- Evaluate gate `g` of circuit `C` on input vector `x`. -/
def RuzzoCircuit.evalGate {n : Nat} (C : RuzzoCircuit n) (x : Fin n → Bool) (g : Nat) : Bool :=
  if hg : g < C.size then
    let gt := C.gate g
    match gt.kind with
    | .constFalse => false
    | .constTrue => true
    | .input i => if hi : i < n then x ⟨i, hi⟩ else false
    | .notGate =>
      if h : g < gt.left ∧ gt.left < C.size then
        have _ : C.size - gt.left < C.size - g := by omega
        !(C.evalGate x gt.left)
      else false
    | .andGate =>
      if h : g < gt.left ∧ gt.left < C.size ∧ g < gt.right ∧ gt.right < C.size then
        have _ : C.size - gt.left < C.size - g := by omega
        have _ : C.size - gt.right < C.size - g := by omega
        C.evalGate x gt.left && C.evalGate x gt.right
      else false
    | .orGate =>
      if h : g < gt.left ∧ gt.left < C.size ∧ g < gt.right ∧ gt.right < C.size then
        have _ : C.size - gt.left < C.size - g := by omega
        have _ : C.size - gt.right < C.size - g := by omega
        C.evalGate x gt.left || C.evalGate x gt.right
      else false
  else
    false
termination_by C.size - g

/-- Evaluate circuit `C` at its designated output gate `0`. -/
def RuzzoCircuit.eval {n : Nat} (C : RuzzoCircuit n) (x : Fin n → Bool) : Bool :=
  C.evalGate x 0

/-- Depth of gate `g` (longest directed path of edges from `g` to an input or constant leaf). -/
def RuzzoCircuit.gateDepth {n : Nat} (C : RuzzoCircuit n) (g : Nat) : Nat :=
  if hg : g < C.size then
    let gt := C.gate g
    match gt.kind with
    | .constFalse | .constTrue | .input _ => 0
    | .notGate =>
      if h : g < gt.left ∧ gt.left < C.size then
        have _ : C.size - gt.left < C.size - g := by omega
        C.gateDepth gt.left + 1
      else 0
    | .andGate | .orGate =>
      if h : g < gt.left ∧ gt.left < C.size ∧ g < gt.right ∧ gt.right < C.size then
        have _ : C.size - gt.left < C.size - g := by omega
        have _ : C.size - gt.right < C.size - g := by omega
        max (C.gateDepth gt.left) (C.gateDepth gt.right) + 1
      else 0
  else
    0
termination_by C.size - g

/-- Depth of circuit `C`, measured at its output gate `0`. -/
def RuzzoCircuit.depth {n : Nat} (C : RuzzoCircuit n) : Nat :=
  C.gateDepth 0

/-- Unfolding lemma for `evalGate` out of bounds. -/
theorem RuzzoCircuit.evalGate_of_ge {n : Nat} (C : RuzzoCircuit n) (x : Fin n → Bool)
    {g : Nat} (hg : ¬ g < C.size) : C.evalGate x g = false := by
  rw [RuzzoCircuit.evalGate, dite_eq_right_iff.mpr (fun h => False.elim (hg h))]

/-- Unfolding lemma for `evalGate` on a valid `constFalse` gate. -/
theorem RuzzoCircuit.evalGate_constFalse {n : Nat} (C : RuzzoCircuit n) (x : Fin n → Bool)
    {g : Nat} (hg : g < C.size) (hk : (C.gate g).kind = .constFalse) :
    C.evalGate x g = false := by
  rw [RuzzoCircuit.evalGate]; simp [hg, hk]

/-- Unfolding lemma for `evalGate` on a valid `constTrue` gate. -/
theorem RuzzoCircuit.evalGate_constTrue {n : Nat} (C : RuzzoCircuit n) (x : Fin n → Bool)
    {g : Nat} (hg : g < C.size) (hk : (C.gate g).kind = .constTrue) :
    C.evalGate x g = true := by
  rw [RuzzoCircuit.evalGate]; simp [hg, hk]

/-- Unfolding lemma for `evalGate` on a valid `input` gate. -/
theorem RuzzoCircuit.evalGate_input {n : Nat} (C : RuzzoCircuit n) (x : Fin n → Bool)
    {g i : Nat} (hg : g < C.size) (hk : (C.gate g).kind = .input i) (hi : i < n) :
    C.evalGate x g = x ⟨i, hi⟩ := by
  rw [RuzzoCircuit.evalGate]; simp [hg, hk, hi]

/-- Unfolding lemma for `evalGate` on a valid `notGate`. -/
theorem RuzzoCircuit.evalGate_not {n : Nat} (C : RuzzoCircuit n) (x : Fin n → Bool)
    {g : Nat} (hg : g < C.size) (hk : (C.gate g).kind = .notGate) :
    C.evalGate x g = !(C.evalGate x (C.gate g).left) := by
  have ha := C.acyclic g hg; rw [hk] at ha
  rw [RuzzoCircuit.evalGate]; simp [hg, hk, ha.1, ha.2]

/-- Unfolding lemma for `evalGate` on a valid `andGate`. -/
theorem RuzzoCircuit.evalGate_and {n : Nat} (C : RuzzoCircuit n) (x : Fin n → Bool)
    {g : Nat} (hg : g < C.size) (hk : (C.gate g).kind = .andGate) :
    C.evalGate x g = (C.evalGate x (C.gate g).left && C.evalGate x (C.gate g).right) := by
  have ha := C.acyclic g hg; rw [hk] at ha
  rw [RuzzoCircuit.evalGate]; simp [hg, hk, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]

/-- Unfolding lemma for `evalGate` on a valid `orGate`. -/
theorem RuzzoCircuit.evalGate_or {n : Nat} (C : RuzzoCircuit n) (x : Fin n → Bool)
    {g : Nat} (hg : g < C.size) (hk : (C.gate g).kind = .orGate) :
    C.evalGate x g = (C.evalGate x (C.gate g).left || C.evalGate x (C.gate g).right) := by
  have ha := C.acyclic g hg; rw [hk] at ha
  rw [RuzzoCircuit.evalGate]; simp [hg, hk, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]

/-- Unfolding lemma for `gateDepth` out of bounds. -/
theorem RuzzoCircuit.gateDepth_of_ge {n : Nat} (C : RuzzoCircuit n) {g : Nat} (hg : ¬ g < C.size) :
    C.gateDepth g = 0 := by
  rw [RuzzoCircuit.gateDepth]; simp [hg]

/-- Unfolding lemma for `gateDepth` on a leaf (`constFalse`, `constTrue`, or `input`). -/
theorem RuzzoCircuit.gateDepth_leaf {n : Nat} (C : RuzzoCircuit n) {g : Nat} (hg : g < C.size)
    (hk : (C.gate g).kind = .constFalse ∨ (C.gate g).kind = .constTrue ∨
      ∃ i, (C.gate g).kind = .input i) : C.gateDepth g = 0 := by
  rw [RuzzoCircuit.gateDepth]
  rcases hk with h | h | ⟨i, h⟩ <;> simp [hg, h]

/-- Unfolding lemma for `gateDepth` on a valid `notGate`. -/
theorem RuzzoCircuit.gateDepth_not {n : Nat} (C : RuzzoCircuit n) {g : Nat} (hg : g < C.size)
    (hk : (C.gate g).kind = .notGate) : C.gateDepth g = C.gateDepth (C.gate g).left + 1 := by
  have ha := C.acyclic g hg; rw [hk] at ha
  rw [RuzzoCircuit.gateDepth]; simp [hg, hk, ha.1, ha.2]

/-- Unfolding lemma for `gateDepth` on a valid `andGate`. -/
theorem RuzzoCircuit.gateDepth_and {n : Nat} (C : RuzzoCircuit n) {g : Nat} (hg : g < C.size)
    (hk : (C.gate g).kind = .andGate) :
    C.gateDepth g = max (C.gateDepth (C.gate g).left) (C.gateDepth (C.gate g).right) + 1 := by
  have ha := C.acyclic g hg; rw [hk] at ha
  rw [RuzzoCircuit.gateDepth]; simp [hg, hk, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]

/-- Unfolding lemma for `gateDepth` on a valid `orGate`. -/
theorem RuzzoCircuit.gateDepth_or {n : Nat} (C : RuzzoCircuit n) {g : Nat} (hg : g < C.size)
    (hk : (C.gate g).kind = .orGate) :
    C.gateDepth g = max (C.gateDepth (C.gate g).left) (C.gateDepth (C.gate g).right) + 1 := by
  have ha := C.acyclic g hg; rw [hk] at ha
  rw [RuzzoCircuit.gateDepth]; simp [hg, hk, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]

/-- Every gate's depth is bounded by `C.size - 1 - g`. -/
theorem RuzzoCircuit.gateDepth_le_sub {n : Nat} (C : RuzzoCircuit n) (g : Nat) :
    C.gateDepth g ≤ C.size - 1 - g := by
  suffices ∀ k g, C.size - g ≤ k → C.gateDepth g ≤ C.size - 1 - g from this (C.size - g) g (le_refl _)
  intro k
  induction k with
  | zero =>
    intro g hle
    rw [C.gateDepth_of_ge (by omega)]
    omega
  | succ k ih =>
    intro g hle
    by_cases hg : g < C.size
    · have ha := C.acyclic g hg
      cases hk : (C.gate g).kind with
      | constFalse => rw [C.gateDepth_leaf hg (Or.inl hk)]; omega
      | constTrue => rw [C.gateDepth_leaf hg (Or.inr (Or.inl hk))]; omega
      | input i => rw [C.gateDepth_leaf hg (Or.inr (Or.inr ⟨i, hk⟩))]; omega
      | notGate =>
        rw [hk] at ha
        rw [C.gateDepth_not hg hk]
        have h1 := ih (C.gate g).left (by omega)
        omega
      | andGate =>
        rw [hk] at ha
        rw [C.gateDepth_and hg hk]
        have h1 := ih (C.gate g).left (by omega)
        have h2 := ih (C.gate g).right (by omega)
        omega
      | orGate =>
        rw [hk] at ha
        rw [C.gateDepth_or hg hk]
        have h1 := ih (C.gate g).left (by omega)
        have h2 := ih (C.gate g).right (by omega)
        omega
    · rw [C.gateDepth_of_ge hg]; omega

/-- Circuit depth is strictly less than circuit size. -/
theorem RuzzoCircuit.depth_lt_size {n : Nat} (C : RuzzoCircuit n) : C.depth < C.size := by
  have h := C.gateDepth_le_sub 0
  have hp := C.size_pos
  unfold RuzzoCircuit.depth
  omega

/-- A family of bounded fan-in circuits, one per input length `n`. -/
abbrev CircuitFamily := (n : Nat) → RuzzoCircuit n

/-- A circuit family `F` computes language `L : Word → Bool`. -/
def CircuitFamily.Computes (F : CircuitFamily) (L : Word → Bool) : Prop :=
  ∀ x : Word, (F x.length).eval (wordToVec x) = L x

/-- Size bound `∀ n, (F n).size ≤ Z n`. -/
def CircuitFamily.SizeBound (F : CircuitFamily) (Z : Nat → Nat) : Prop :=
  ∀ n, (F n).size ≤ Z n

/-- Depth bound `∀ n, (F n).depth ≤ T n`. -/
def CircuitFamily.DepthBound (F : CircuitFamily) (T : Nat → Nat) : Prop :=
  ∀ n, (F n).depth ≤ T n

/-! ## Section 2: Direct and Extended Connection Languages (`L_DC` and `L_EC`) -/

/-- Edge direction from a gate to one of its immediate inputs. -/
inductive Dir where
  | left
  | right
  deriving DecidableEq, Repr

/-- A path of left/right edge steps descending through a circuit. -/
abbrev ConnPath := List Dir

/-- Follow one edge direction from gate `g` in circuit `C`. -/
def RuzzoCircuit.followDir {n : Nat} (C : RuzzoCircuit n) (g : Nat) (d : Dir) : Option Nat :=
  if g < C.size then
    match (C.gate g).kind, d with
    | .andGate, .left => some (C.gate g).left
    | .andGate, .right => some (C.gate g).right
    | .orGate, .left => some (C.gate g).left
    | .orGate, .right => some (C.gate g).right
    | .notGate, .left => some (C.gate g).left
    | _, _ => none
  else
    none

/-- Follow a path `p : ConnPath` starting from gate `g` in circuit `C`. -/
def RuzzoCircuit.followPath {n : Nat} (C : RuzzoCircuit n) : Nat → ConnPath → Option Nat
  | g, [] => if g < C.size then some g else none
  | g, d :: ds =>
    match C.followDir g d with
    | none => none
    | some g' => C.followPath g' ds

/-- `followDir` strictly increases gate index while remaining strictly below `C.size`. -/
theorem RuzzoCircuit.followDir_gt {n : Nat} (C : RuzzoCircuit n) {g h : Nat} {d : Dir}
    (hf : C.followDir g d = some h) : g < h ∧ g < C.size ∧ h < C.size := by
  unfold RuzzoCircuit.followDir at hf
  split_ifs at hf with hg
  have ha := C.acyclic g hg
  cases hk : (C.gate g).kind <;> rw [hk] at hf ha <;> cases d <;> simp at hf
  · subst hf; exact ⟨ha.1, hg, ha.2⟩
  · subst hf; exact ⟨ha.1, hg, ha.2.1⟩
  · subst hf; exact ⟨ha.2.2.1, hg, ha.2.2.2⟩
  · subst hf; exact ⟨ha.1, hg, ha.2.1⟩
  · subst hf; exact ⟨ha.2.2.1, hg, ha.2.2.2⟩

/-- `followDir` strictly decreases `gateDepth`. -/
theorem RuzzoCircuit.followDir_depth_lt {n : Nat} (C : RuzzoCircuit n) {g h : Nat} {d : Dir}
    (hf : C.followDir g d = some h) : C.gateDepth h + 1 ≤ C.gateDepth g := by
  have ⟨_, hg, _⟩ := C.followDir_gt hf
  unfold RuzzoCircuit.followDir at hf
  simp only [hg, ↓reduceIte] at hf
  cases hk : (C.gate g).kind <;> rw [hk] at hf <;> cases d <;> simp at hf
  · subst hf; rw [C.gateDepth_not hg hk]
  · subst hf; rw [C.gateDepth_and hg hk]; omega
  · subst hf; rw [C.gateDepth_and hg hk]; omega
  · subst hf; rw [C.gateDepth_or hg hk]; omega
  · subst hf; rw [C.gateDepth_or hg hk]; omega

/-- Path concatenation law for `followPath`. -/
theorem RuzzoCircuit.followPath_append {n : Nat} (C : RuzzoCircuit n) (g : Nat)
    (p₁ p₂ : ConnPath) :
    C.followPath g (p₁ ++ p₂) =
      match C.followPath g p₁ with
      | none => none
      | some h => C.followPath h p₂ := by
  induction p₁ generalizing g with
  | nil =>
    simp only [List.nil_append, RuzzoCircuit.followPath]
    split_ifs with hg
    · rfl
    · cases p₂ with
      | nil => simp [RuzzoCircuit.followPath, hg]
      | cons d ds => simp [RuzzoCircuit.followPath, RuzzoCircuit.followDir, hg]
  | cons d ds ih =>
    simp only [List.cons_append, RuzzoCircuit.followPath]
    cases hdir : C.followDir g d with
    | none => rfl
    | some g' => exact ih g'

/-- Following a path `p` reduces `gateDepth` by at least `p.length`. -/
theorem RuzzoCircuit.followPath_depth_le {n : Nat} (C : RuzzoCircuit n) {g h : Nat} {p : ConnPath}
    (hf : C.followPath g p = some h) : C.gateDepth h + p.length ≤ C.gateDepth g := by
  induction p generalizing g with
  | nil =>
    simp only [RuzzoCircuit.followPath] at hf
    split_ifs at hf with hg
    injection hf with hEq; subst hEq; simp
  | cons d ds ih =>
    simp only [RuzzoCircuit.followPath] at hf
    cases hdir : C.followDir g d with
    | none => rw [hdir] at hf; simp at hf
    | some g' =>
      rw [hdir] at hf
      have h1 := C.followDir_depth_lt hdir
      have h2 := ih hf
      simp only [List.length_cons]
      omega

/-- Following a path `p` stays within `< C.size`. -/
theorem RuzzoCircuit.followPath_lt_size {n : Nat} (C : RuzzoCircuit n) {g h : Nat} {p : ConnPath}
    (hf : C.followPath g p = some h) : g < C.size ∧ h < C.size := by
  induction p generalizing g with
  | nil =>
    simp only [RuzzoCircuit.followPath] at hf
    split_ifs at hf with hg
    injection hf with hEq; subst hEq; exact ⟨hg, hg⟩
  | cons d ds ih =>
    simp only [RuzzoCircuit.followPath] at hf
    cases hdir : C.followDir g d with
    | none => rw [hdir] at hf; simp at hf
    | some g' =>
      rw [hdir] at hf
      have ⟨_, hg, _⟩ := C.followDir_gt hdir
      have ⟨_, hh⟩ := ih hf
      exact ⟨hg, hh⟩

/-- Queries to the direct connection language `L_DC`. -/
inductive DCQuery where
  | gateKind (n g : Nat) (k : GateType)
  | edge (n g : Nat) (d : Dir) (h : Nat)
  deriving DecidableEq, Repr

/-- Input length parameter `n` carried by a direct connection query. -/
def DCQuery.inputLen : DCQuery → Nat
  | .gateKind n _ _ => n
  | .edge n _ _ _ => n

/-- Direct connection language `L_DC(F)` of a circuit family `F`. -/
def directConnLang (F : CircuitFamily) : DCQuery → Bool
  | .gateKind n g k => decide (g < (F n).size ∧ ((F n).gate g).kind = k)
  | .edge n g d h => decide ((F n).followDir g d = some h)

/-- Queries to the extended connection language `L_EC`. -/
inductive ECQuery where
  | gateKind (n g : Nat) (k : GateType)
  | path (n g : Nat) (p : ConnPath) (h : Nat)
  deriving DecidableEq, Repr

/-- Input length parameter `n` carried by an extended connection query. -/
def ECQuery.inputLen : ECQuery → Nat
  | .gateKind n _ _ => n
  | .path n _ _ _ => n

/-- Extended connection language `L_EC(F, Z)` of a circuit family `F` with path bound `bitWidth (Z n)`. -/
def extendedConnLang (F : CircuitFamily) (Z : Nat → Nat) : ECQuery → Bool
  | .gateKind n g k => decide (g < (F n).size ∧ ((F n).gate g).kind = k)
  | .path n g p h => decide (p.length ≤ bitWidth (Z n) ∧ (F n).followPath g p = some h)

/-- Embed any direct connection query into an extended connection query (1-step path). -/
def DCQuery.toEC : DCQuery → ECQuery
  | .gateKind n g k => .gateKind n g k
  | .edge n g d h => .path n g [d] h

/-- `DCQuery.toEC` preserves the input length parameter. -/
@[simp] theorem DCQuery.toEC_inputLen (q : DCQuery) : q.toEC.inputLen = q.inputLen := by
  cases q <;> rfl

/-- `L_DC` is the exact restriction of `L_EC` along `DCQuery.toEC`. -/
theorem directConnLang_eq_extendedConnLang_toEC (F : CircuitFamily) (Z : Nat → Nat) (q : DCQuery) :
    directConnLang F q = extendedConnLang F Z q.toEC := by
  cases q with
  | gateKind n g k => rfl
  | edge n g d h =>
    have hbw : 1 ≤ bitWidth (Z n) := bitWidth_pos (Z n)
    unfold directConnLang DCQuery.toEC extendedConnLang RuzzoCircuit.followPath
    cases hf : (F n).followDir g d with
    | none => simp [hf]
    | some g' =>
      have ⟨_, _, hg'⟩ := (F n).followDir_gt hf
      simp [hf, RuzzoCircuit.followPath, hg', hbw]

/-! ## Section 3: Canonical Binary Encodings of Paths and Queries -/

/-- Encode a `ConnPath` as a natural number LSB-first (head at bit `0`). -/
def encodePath : ConnPath → Nat
  | [] => 0
  | .left :: ds => 2 * encodePath ds
  | .right :: ds => 2 * encodePath ds + 1

/-- Decode `len` bits LSB-first into a `ConnPath`. -/
def decodePath : Nat → Nat → ConnPath
  | 0, _ => []
  | len + 1, code =>
    (if code % 2 == 1 then Dir.right else Dir.left) :: decodePath len (code / 2)

/-- `decodePath` is a left inverse to `encodePath`. -/
theorem decodePath_encodePath (p : ConnPath) : decodePath p.length (encodePath p) = p := by
  induction p with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | left => simp [encodePath, decodePath, ih]
    | right =>
      have hdiv : (2 * encodePath ds + 1) / 2 = encodePath ds := by omega
      simp [encodePath, decodePath, hdiv, ih]

/-- `encodePath p` fits strictly within `p.length` bits. -/
theorem encodePath_lt_two_pow (p : ConnPath) : encodePath p < 2 ^ p.length := by
  induction p with
  | nil => simp [encodePath]
  | cons d ds ih =>
    cases d <;> simp [encodePath, Nat.pow_succ] <;> omega

/-- Encode a `GateType` into a tag (`0..5`) and an auxiliary parameter (`idx` for `.input`, else `0`). -/
def encodeGateType : GateType → Nat × Nat
  | .constFalse => (0, 0)
  | .constTrue => (1, 0)
  | .notGate => (2, 0)
  | .andGate => (3, 0)
  | .orGate => (4, 0)
  | .input i => (5, i)

/-- Decode a `(tag, param)` pair back to `Option GateType`. -/
def decodeGateType : Nat → Nat → Option GateType
  | 0, 0 => some .constFalse
  | 1, 0 => some .constTrue
  | 2, 0 => some .notGate
  | 3, 0 => some .andGate
  | 4, 0 => some .orGate
  | 5, i => some (.input i)
  | _, _ => none

/-- `decodeGateType` inverts `encodeGateType`. -/
theorem decodeGateType_encodeGateType (k : GateType) :
    decodeGateType (encodeGateType k).1 (encodeGateType k).2 = some k := by
  cases k <;> rfl

/-- Number of input registers carrying an encoded `ECQuery` or `DCQuery`. -/
abbrev queryArity : Nat := 7

/-- Canonical 7-register input layout for an `ECQuery`:
`(r0 = n, r1 = qTag, r2 = g, r3 = pCode, r4 = pLen, r5 = hOrKindTag, r6 = kindParam)`. -/
def encodeECQueryRegs (q : ECQuery) : Fin queryArity → Nat :=
  match q with
  | .gateKind n g k =>
    let tk := encodeGateType k
    fun r =>
      match r.1 with
      | 0 => n
      | 1 => 0
      | 2 => g
      | 3 => 0
      | 4 => 0
      | 5 => tk.1
      | _ => tk.2
  | .path n g p h =>
    fun r =>
      match r.1 with
      | 0 => n
      | 1 => 1
      | 2 => g
      | 3 => encodePath p
      | 4 => p.length
      | 5 => h
      | _ => 0

/-- Canonical 7-register input layout for a `DCQuery`. -/
def encodeDCQueryRegs (q : DCQuery) : Fin queryArity → Nat :=
  encodeECQueryRegs q.toEC

/-- Per-query register bit size (always at least `3` and at least `bitWidth q.inputLen`). -/
def ECQuery.bitSize : ECQuery → Nat
  | .gateKind n g k =>
    max 3 (max (bitWidth n) (max (bitWidth g) (bitWidth (encodeGateType k).2)))
  | .path n g p h =>
    max 3 (max (bitWidth n) (max (bitWidth g) (max p.length (bitWidth h))))

/-- `3 ≤ q.bitSize` for every query `q`. -/
theorem three_le_bitSize (q : ECQuery) : 3 ≤ q.bitSize := by
  cases q <;> exact le_max_left _ _

/-- `bitWidth q.inputLen ≤ q.bitSize` for every query `q`. -/
theorem bitWidth_inputLen_le_bitSize (q : ECQuery) : bitWidth q.inputLen ≤ q.bitSize := by
  cases q <;> exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- Every encoded register of `q` is strictly bounded by `2 ^ q.bitSize`. -/
theorem encodeECQueryRegs_lt_two_pow_bitSize (q : ECQuery) (r : Fin queryArity) :
    encodeECQueryRegs q r < 2 ^ q.bitSize := by
  have h3 : 3 ≤ q.bitSize := three_le_bitSize q
  have h8 : 8 ≤ 2 ^ q.bitSize := by
    have : 2 ^ 3 ≤ 2 ^ q.bitSize := Nat.pow_le_pow_right (by omega) h3
    omega
  rcases r with ⟨idx, hidx⟩
  have hidx7 : idx < 7 := hidx
  cases q with
  | gateKind n g k =>
    have hn : bitWidth n ≤ (ECQuery.gateKind n g k).bitSize :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hg : bitWidth g ≤ (ECQuery.gateKind n g k).bitSize :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hp : bitWidth (encodeGateType k).2 ≤ (ECQuery.gateKind n g k).bitSize :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hk1 : (encodeGateType k).1 < 8 := by cases k <;> simp [encodeGateType]
    match idx with
    | 0 => exact Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n) (Nat.pow_le_pow_right (by omega) hn)
    | 1 => simp only [encodeECQueryRegs]; exact Nat.lt_of_lt_of_le (by omega) h8
    | 2 => exact Nat.lt_of_lt_of_le (lt_two_pow_bitWidth g) (Nat.pow_le_pow_right (by omega) hg)
    | 3 => simp only [encodeECQueryRegs]; exact Nat.lt_of_lt_of_le (by omega) h8
    | 4 => simp only [encodeECQueryRegs]; exact Nat.lt_of_lt_of_le (by omega) h8
    | 5 => simp only [encodeECQueryRegs]; omega
    | 6 => exact Nat.lt_of_lt_of_le (lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by omega) hp)
    | idx + 7 => omega
  | path n g p h =>
    have hn : bitWidth n ≤ (ECQuery.path n g p h).bitSize :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hg : bitWidth g ≤ (ECQuery.path n g p h).bitSize :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hpl : p.length ≤ (ECQuery.path n g p h).bitSize :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hh : bitWidth h ≤ (ECQuery.path n g p h).bitSize :=
      le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    match idx with
    | 0 => exact Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n) (Nat.pow_le_pow_right (by omega) hn)
    | 1 => simp only [encodeECQueryRegs]; exact Nat.lt_of_lt_of_le (by omega) h8
    | 2 => exact Nat.lt_of_lt_of_le (lt_two_pow_bitWidth g) (Nat.pow_le_pow_right (by omega) hg)
    | 3 =>
      exact Nat.lt_of_lt_of_le (encodePath_lt_two_pow p) (Nat.pow_le_pow_right (by omega) hpl)
    | 4 => exact Nat.lt_of_le_of_lt hpl Nat.lt_two_pow_self
    | 5 => exact Nat.lt_of_lt_of_le (lt_two_pow_bitWidth h) (Nat.pow_le_pow_right (by omega) hh)
    | 6 => simp only [encodeECQueryRegs]; exact Nat.lt_of_lt_of_le (by omega) h8
    | idx + 7 => omega

/-- Canonical logarithmic scale `max 3 (max (bitWidth n) (bitWidth (Z n)))` for circuit family size `Z`. -/
def logBound (Z : Nat → Nat) (n : Nat) : Nat :=
  max 3 (max (bitWidth n) (bitWidth (Z n)))

/-- `3 ≤ logBound Z n`. -/
theorem three_le_logBound (Z : Nat → Nat) (n : Nat) : 3 ≤ logBound Z n :=
  le_max_left _ _

/-- `bitWidth n ≤ logBound Z n`. -/
theorem bitWidth_le_logBound (Z : Nat → Nat) (n : Nat) : bitWidth n ≤ logBound Z n :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- `bitWidth (Z n) ≤ logBound Z n`. -/
theorem bitWidth_size_le_logBound (Z : Nat → Nat) (n : Nat) : bitWidth (Z n) ≤ logBound Z n :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- Monotonicity of `logBound` in `Z`. -/
theorem logBound_mono {Z₁ Z₂ : Nat → Nat} (h : ∀ n, Z₁ n ≤ Z₂ n) (n : Nat) :
    logBound Z₁ n ≤ logBound Z₂ n := by
  unfold logBound
  have hb := bitWidth_mono (h n)
  omega

/-! ## Section 4: Concrete Alternating Bit-Register Machine (`RuzzoATM`) -/

/-- Instruction set of a concrete alternating bit-register machine with `R` registers. -/
inductive Instr (R : Nat) where
  | accept
  | reject
  | checkInputBit (idxReg : Fin R) (expected : Bool) (oobVal : Bool := false)
  | branchExist (q₀ q₁ : Nat)
  | branchUniv (q₀ q₁ : Nat)
  | goto (q : Nat)
  | branchZero (reg : Fin R) (qZero qPos : Nat)
  | branchOdd (reg : Fin R) (qEven qOdd : Nat)
  | setConst (dst : Fin R) (val : Nat) (next : Nat)
  | copy (dst src : Fin R) (next : Nat)
  | loadLen (dst : Fin R) (next : Nat)
  | shlBit (dst : Fin R) (b : Bool) (next : Nat)
  | shr (dst : Fin R) (next : Nat)
  | inc (dst : Fin R) (next : Nat)
  | dec (dst : Fin R) (next : Nat)
  deriving DecidableEq, Repr

/-- Shift jump targets within `[0, len)` by `off`, clamping out-of-range targets to `off + len`. -/
def clampTarget (len off q : Nat) : Nat :=
  if q < len then off + q else off + len

/-- Shift all jump targets inside an instruction using `clampTarget len off`. -/
def Instr.shiftStateBounded {R : Nat} (len off : Nat) : Instr R → Instr R
  | .accept => .accept
  | .reject => .reject
  | .checkInputBit idx exp oob => .checkInputBit idx exp oob
  | .branchExist q₀ q₁ => .branchExist (clampTarget len off q₀) (clampTarget len off q₁)
  | .branchUniv q₀ q₁ => .branchUniv (clampTarget len off q₀) (clampTarget len off q₁)
  | .goto q => .goto (clampTarget len off q)
  | .branchZero r qZ qP => .branchZero r (clampTarget len off qZ) (clampTarget len off qP)
  | .branchOdd r qE qO => .branchOdd r (clampTarget len off qE) (clampTarget len off qO)
  | .setConst dst v q => .setConst dst v (clampTarget len off q)
  | .copy dst src q => .copy dst src (clampTarget len off q)
  | .loadLen dst q => .loadLen dst (clampTarget len off q)
  | .shlBit dst b q => .shlBit dst b (clampTarget len off q)
  | .shr dst q => .shr dst (clampTarget len off q)
  | .inc dst q => .inc dst (clampTarget len off q)
  | .dec dst q => .dec dst (clampTarget len off q)

/-- Remap register indices inside an instruction along `f : Fin R₁ → Fin R₂`. -/
def Instr.mapReg {R₁ R₂ : Nat} (f : Fin R₁ → Fin R₂) : Instr R₁ → Instr R₂
  | .accept => .accept
  | .reject => .reject
  | .checkInputBit idx exp oob => .checkInputBit (f idx) exp oob
  | .branchExist q₀ q₁ => .branchExist q₀ q₁
  | .branchUniv q₀ q₁ => .branchUniv q₀ q₁
  | .goto q => .goto q
  | .branchZero r qZ qP => .branchZero (f r) qZ qP
  | .branchOdd r qE qO => .branchOdd (f r) qE qO
  | .setConst dst v q => .setConst (f dst) v q
  | .copy dst src q => .copy (f dst) (f src) q
  | .loadLen dst q => .loadLen (f dst) q
  | .shlBit dst b q => .shlBit (f dst) b q
  | .shr dst q => .shr (f dst) q
  | .inc dst q => .inc (f dst) q
  | .dec dst q => .dec (f dst) q

/-- Dualize an instruction by swapping `accept ↔ reject`, `branchExist ↔ branchUniv`,
and negating `expected` in `checkInputBit`. -/
def Instr.dual {R : Nat} : Instr R → Instr R
  | .accept => .reject
  | .reject => .accept
  | .checkInputBit idx exp oob => .checkInputBit idx (!exp) (!oob)
  | .branchExist q₀ q₁ => .branchUniv q₀ q₁
  | .branchUniv q₀ q₁ => .branchExist q₀ q₁
  | ins => ins

/-- A concrete finite-program alternating bit-register machine. -/
structure RuzzoATM where
  -- Number of bit registers.
  numRegs : Nat
  -- Finite list of instructions indexed by program counter `pc`.
  prog : List (Instr numRegs)
  deriving DecidableEq, Repr

/-- Configuration of a `RuzzoATM`: program counter and `R` register values. -/
abbrev Cfg (R : Nat) := Nat × (Fin R → Nat)

/-- Pointwise register update. -/
def updateReg {R : Nat} (regs : Fin R → Nat) (dst : Fin R) (val : Nat) : Fin R → Nat :=
  fun r => if r = dst then val else regs r

/-- Updating and reading the same register returns `val`. -/
@[simp] theorem updateReg_same {R : Nat} (regs : Fin R → Nat) (dst : Fin R) (val : Nat) :
    updateReg regs dst val dst = val := by
  simp [updateReg]

/-- Updating a different register preserves `r`. -/
@[simp] theorem updateReg_ne {R : Nat} (regs : Fin R → Nat) {dst r : Fin R} (h : r ≠ dst) (val : Nat) :
    updateReg regs dst val r = regs r := by
  simp [updateReg, h]

/-- One-step classification of a `RuzzoATM` configuration, independent of input bits (only `n = x.length`). -/
inductive StepKind (R : Nat) where
  | acc
  | rej
  | readBit (idx : Nat) (expected : Bool) (oobVal : Bool)
  | exist (c₀ c₁ : Cfg R)
  | univ (c₀ c₁ : Cfg R)
  | det (c' : Cfg R)

/-- Classify one transition step of `M` at input length `n` and configuration `c`. -/
def RuzzoATM.stepNext (M : RuzzoATM) (n : Nat) (c : Cfg M.numRegs) : StepKind M.numRegs :=
  match M.prog[c.1]? with
  | none => .rej
  | some .accept => .acc
  | some .reject => .rej
  | some (.checkInputBit idxReg exp oob) => .readBit (c.2 idxReg) exp oob
  | some (.branchExist q₀ q₁) => .exist (q₀, c.2) (q₁, c.2)
  | some (.branchUniv q₀ q₁) => .univ (q₀, c.2) (q₁, c.2)
  | some (.goto q) => .det (q, c.2)
  | some (.branchZero r qZ qP) => .det (if c.2 r == 0 then qZ else qP, c.2)
  | some (.branchOdd r qE qO) => .det (if c.2 r % 2 == 1 then qO else qE, c.2)
  | some (.setConst dst v q) => .det (q, updateReg c.2 dst v)
  | some (.copy dst src q) => .det (q, updateReg c.2 dst (c.2 src))
  | some (.loadLen dst q) => .det (q, updateReg c.2 dst n)
  | some (.shlBit dst b q) => .det (q, updateReg c.2 dst (2 * c.2 dst + b.toNat))
  | some (.shr dst q) => .det (q, updateReg c.2 dst (c.2 dst / 2))
  | some (.inc dst q) => .det (q, updateReg c.2 dst (c.2 dst + 1))
  | some (.dec dst q) => .det (q, updateReg c.2 dst (c.2 dst - 1))

/-- Alternating minimax evaluation of `M` on input `x` with step budget `fuel`. -/
def RuzzoATM.eval (M : RuzzoATM) (x : Word) : Nat → Cfg M.numRegs → Bool
  | 0, _ => false
  | fuel + 1, c =>
    match M.stepNext x.length c with
    | .acc => true
    | .rej => false
    | .readBit i exp oob => if h : i < x.length then x[i] == exp else oob
    | .exist c₀ c₁ => M.eval x fuel c₀ || M.eval x fuel c₁
    | .univ c₀ c₁ => M.eval x fuel c₀ && M.eval x fuel c₁
    | .det c' => M.eval x fuel c'

/-- Every computation path from `c` reaches a halting instruction within `fuel` steps. -/
def RuzzoATM.HaltsIn (M : RuzzoATM) (x : Word) : Nat → Cfg M.numRegs → Prop
  | 0, _ => False
  | fuel + 1, c =>
    match M.stepNext x.length c with
    | .acc | .rej | .readBit _ _ _ => True
    | .exist c₀ c₁ | .univ c₀ c₁ => M.HaltsIn x fuel c₀ ∧ M.HaltsIn x fuel c₁
    | .det c' => M.HaltsIn x fuel c'

/-- Every register in configuration `c` is strictly below `2 ^ S`. -/
def Cfg.InSpace {R : Nat} (S : Nat) (c : Cfg R) : Prop :=
  ∀ r : Fin R, c.2 r < 2 ^ S

/-- Every configuration reachable from `c` within `fuel` steps stays within `S`-bit registers. -/
def RuzzoATM.SpaceBoundedRun (M : RuzzoATM) (x : Word) (S : Nat) : Nat → Cfg M.numRegs → Prop
  | 0, c => c.InSpace S
  | fuel + 1, c =>
    c.InSpace S ∧
      match M.stepNext x.length c with
      | .acc | .rej | .readBit _ _ _ => True
      | .exist c₀ c₁ | .univ c₀ c₁ =>
        M.SpaceBoundedRun x S fuel c₀ ∧ M.SpaceBoundedRun x S fuel c₁
      | .det c' => M.SpaceBoundedRun x S fuel c'

/-- Initial configuration for a standard word-language computation: `pc = 0`, all registers `0`. -/
def initWordCfg (R : Nat) : Cfg R := (0, fun _ => 0)

/-- Initial configuration for a query computation (`R ≥ queryArity`): `pc = 0`, first `7` registers loaded. -/
def initQueryCfg (R : Nat) (q : ECQuery) : Cfg R :=
  (0, fun r => if h : r.1 < queryArity then encodeECQueryRegs q ⟨r.1, h⟩ else 0)

/-- A `RuzzoATM` is deterministic if it contains neither `branchExist` nor `branchUniv`. -/
def RuzzoATM.IsDet (M : RuzzoATM) : Prop :=
  ∀ instr ∈ M.prog,
    (∀ q₀ q₁, instr ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, instr ≠ .branchUniv q₀ q₁)

/-- A `RuzzoATM` is nondeterministic if it contains no `branchUniv` instructions. -/
def RuzzoATM.IsNondet (M : RuzzoATM) : Prop :=
  ∀ instr ∈ M.prog, ∀ q₀ q₁, instr ≠ .branchUniv q₀ q₁

/-- A `RuzzoATM` performs no `checkInputBit` instructions (its execution depends only on `x.length`). -/
def RuzzoATM.NoInputReads (M : RuzzoATM) : Prop :=
  ∀ instr ∈ M.prog, ∀ idx exp oob, instr ≠ .checkInputBit idx exp oob

/-- Every deterministic `RuzzoATM` is nondeterministic. -/
theorem RuzzoATM.IsDet.isNondet {M : RuzzoATM} (h : M.IsDet) : M.IsNondet :=
  fun instr hi => (h instr hi).2

/-- Monotonicity of `HaltsIn` in fuel. -/
theorem RuzzoATM.haltsIn_mono {M : RuzzoATM} {x : Word} {t₁ t₂ : Nat} {c : Cfg M.numRegs}
    (h : M.HaltsIn x t₁ c) (hle : t₁ ≤ t₂) : M.HaltsIn x t₂ c := by
  induction t₁ generalizing t₂ c with
  | zero => exact False.elim h
  | succ t₁ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      have hle' : t₁ ≤ t₂ := Nat.le_of_succ_le_succ hle
      unfold RuzzoATM.HaltsIn at h ⊢
      cases hs : M.stepNext x.length c with
      | acc | rej | readBit _ _ _ => trivial
      | exist c₀ c₁ => rw [hs] at h; exact ⟨ih h.1 hle', ih h.2 hle'⟩
      | univ c₀ c₁ => rw [hs] at h; exact ⟨ih h.1 hle', ih h.2 hle'⟩
      | det c' => rw [hs] at h; exact ih h hle'

/-- Once a `RuzzoATM` halts within `t₁` steps, adding extra fuel does not change `eval`. -/
theorem RuzzoATM.eval_eq_of_haltsIn {M : RuzzoATM} {x : Word} {t₁ t₂ : Nat} {c : Cfg M.numRegs}
    (h : M.HaltsIn x t₁ c) (hle : t₁ ≤ t₂) : M.eval x t₂ c = M.eval x t₁ c := by
  induction t₁ generalizing t₂ c with
  | zero => exact False.elim h
  | succ t₁ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      have hle' : t₁ ≤ t₂ := Nat.le_of_succ_le_succ hle
      unfold RuzzoATM.HaltsIn at h
      unfold RuzzoATM.eval
      cases hs : M.stepNext x.length c with
      | acc | rej | readBit _ _ _ => rfl
      | exist c₀ c₁ =>
        rw [hs] at h; dsimp only; rw [ih h.1 hle', ih h.2 hle']
      | univ c₀ c₁ =>
        rw [hs] at h; dsimp only; rw [ih h.1 hle', ih h.2 hle']
      | det c' => rw [hs] at h; exact ih h hle'

/-- Monotonicity of `SpaceBoundedRun` in the space parameter `S`. -/
theorem RuzzoATM.spaceBoundedRun_mono_space {M : RuzzoATM} {x : Word} {S₁ S₂ t : Nat}
    {c : Cfg M.numRegs} (h : M.SpaceBoundedRun x S₁ t c) (hS : S₁ ≤ S₂) :
    M.SpaceBoundedRun x S₂ t c := by
  have hpow : 2 ^ S₁ ≤ 2 ^ S₂ := Nat.pow_le_pow_right (by omega) hS
  induction t generalizing c with
  | zero => intro r; exact Nat.lt_of_lt_of_le (h r) hpow
  | succ t ih =>
    unfold RuzzoATM.SpaceBoundedRun at h ⊢
    refine ⟨fun r => Nat.lt_of_lt_of_le (h.1 r) hpow, ?_⟩
    cases hs : M.stepNext x.length c with
    | acc | rej | readBit _ _ => trivial
    | exist c₀ c₁ => rw [hs] at h; exact ⟨ih h.2.1, ih h.2.2⟩
    | univ c₀ c₁ => rw [hs] at h; exact ⟨ih h.2.1, ih h.2.2⟩
    | det c' => rw [hs] at h; exact ih h.2

/-- A halted space-bounded run remains space-bounded for all larger fuels. -/
theorem RuzzoATM.spaceBoundedRun_mono_fuel_of_haltsIn {M : RuzzoATM} {x : Word} {S t₁ t₂ : Nat}
    {c : Cfg M.numRegs} (hh : M.HaltsIn x t₁ c) (hsb : M.SpaceBoundedRun x S t₁ c) (hle : t₁ ≤ t₂) :
    M.SpaceBoundedRun x S t₂ c := by
  induction t₁ generalizing t₂ c with
  | zero => exact False.elim hh
  | succ t₁ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      have hle' : t₁ ≤ t₂ := Nat.le_of_succ_le_succ hle
      unfold RuzzoATM.HaltsIn at hh
      unfold RuzzoATM.SpaceBoundedRun at hsb ⊢
      refine ⟨hsb.1, ?_⟩
      cases hs : M.stepNext x.length c with
      | acc | rej | readBit _ _ _ => trivial
      | exist c₀ c₁ => rw [hs] at hh hsb; exact ⟨ih hh.1 hsb.2.1 hle', ih hh.2 hsb.2.2 hle'⟩
      | univ c₀ c₁ => rw [hs] at hh hsb; exact ⟨ih hh.1 hsb.2.1 hle', ih hh.2 hsb.2.2 hle'⟩
      | det c' => rw [hs] at hh hsb; exact ih hh hsb.2 hle'

/-- A `NoInputReads` machine gives identical results on any two words of the same length. -/
theorem RuzzoATM.eval_noInputReads {M : RuzzoATM} (hni : M.NoInputReads) {x y : Word}
    (hlen : x.length = y.length) (t : Nat) (c : Cfg M.numRegs) :
    M.eval x t c = M.eval y t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    unfold RuzzoATM.eval
    have hsn : M.stepNext x.length c = M.stepNext y.length c := by rw [hlen]
    cases hs : M.stepNext x.length c with
    | acc => rw [← hsn, hs]
    | rej => rw [← hsn, hs]
    | readBit i exp oob =>
      exfalso
      rcases c with ⟨pc, regs⟩
      unfold RuzzoATM.stepNext at hs
      cases hget : M.prog[pc]? with
      | none => rw [hget] at hs; simp at hs
      | some ins =>
        rw [hget] at hs
        cases ins <;> simp at hs
        exact hni _ (List.mem_of_getElem? hget) _ _ _ rfl
    | exist c₀ c₁ => rw [← hsn, hs]; dsimp only; rw [ih c₀, ih c₁]
    | univ c₀ c₁ => rw [← hsn, hs]; dsimp only; rw [ih c₀, ih c₁]
    | det c' => rw [← hsn, hs]; exact ih c'

/-- `HaltsIn` depends only on `x.length`. -/
theorem RuzzoATM.haltsIn_congr_len {M : RuzzoATM} {x y : Word} (hlen : x.length = y.length)
    (t : Nat) (c : Cfg M.numRegs) : M.HaltsIn x t c ↔ M.HaltsIn y t c := by
  induction t generalizing c with
  | zero => exact Iff.rfl
  | succ t ih =>
    unfold RuzzoATM.HaltsIn
    rw [hlen]
    cases M.stepNext y.length c with
    | acc | rej | readBit _ _ _ => exact Iff.rfl
    | exist c₀ c₁ | univ c₀ c₁ => exact and_congr (ih c₀) (ih c₁)
    | det c' => exact ih c'

/-- `SpaceBoundedRun` depends only on `x.length`. -/
theorem RuzzoATM.spaceBoundedRun_congr_len {M : RuzzoATM} {x y : Word} (hlen : x.length = y.length)
    (S t : Nat) (c : Cfg M.numRegs) : M.SpaceBoundedRun x S t c ↔ M.SpaceBoundedRun y S t c := by
  induction t generalizing c with
  | zero => exact Iff.rfl
  | succ t ih =>
    unfold RuzzoATM.SpaceBoundedRun
    rw [hlen]
    cases M.stepNext y.length c with
    | acc | rej | readBit _ _ _ => exact Iff.rfl
    | exist c₀ c₁ | univ c₀ c₁ => exact and_congr Iff.rfl (and_congr (ih c₀) (ih c₁))
    | det c' => exact and_congr Iff.rfl (ih c')

/-- Helper accumulator for `RuzzoATM.constBound`. -/
def constBoundAux {R : Nat} (init : Nat) (l : List (Instr R)) : Nat :=
  l.foldl (fun acc ins =>
    match ins with
    | .setConst _ v _ => max acc (bitWidth v)
    | _ => acc) init

/-- Maximum bit width of any literal constant embedded in a `RuzzoATM` program. -/
def RuzzoATM.constBound (M : RuzzoATM) : Nat :=
  constBoundAux 1 M.prog

private theorem foldl_max_ge {R : Nat} (init : Nat) (l : List (Instr R)) :
    init ≤ constBoundAux init l := by
  unfold constBoundAux
  induction l generalizing init with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases x <;> try exact ih init
    exact le_trans (le_max_left _ _) (ih _)

private theorem bitWidth_le_constBound_aux {R : Nat} (init : Nat) (l : List (Instr R))
    {dst : Fin R} {v q : Nat} (hm : Instr.setConst dst v q ∈ l) :
    bitWidth v ≤ constBoundAux init l := by
  unfold constBoundAux
  induction l generalizing init with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact le_trans (le_max_right _ _) (foldl_max_ge _ xs)
    · cases x <;> exact ih _ hmem

/-- Every `setConst` value in `M.prog` is strictly below `2 ^ M.constBound`. -/
theorem RuzzoATM.setConst_lt_constBound {M : RuzzoATM} {dst : Fin M.numRegs} {v q : Nat}
    (hm : Instr.setConst dst v q ∈ M.prog) : v < 2 ^ M.constBound := by
  have hle : bitWidth v ≤ M.constBound := bitWidth_le_constBound_aux 1 M.prog hm
  exact Nat.lt_of_lt_of_le (lt_two_pow_bitWidth v) (Nat.pow_le_pow_right (by omega) hle)

/-- A single step of `RuzzoATM` increases the maximum register bit width by at most `+ 1`. -/
theorem RuzzoATM.spaceBoundedRun_of_time (M : RuzzoATM) (x : Word) (B : Nat)
    (hB_const : M.constBound ≤ B) (hB_len : bitWidth x.length ≤ B) :
    ∀ (t : Nat) (c : Cfg M.numRegs), c.InSpace B → M.SpaceBoundedRun x (B + t) t c := by
  intro t
  induction t generalizing B with
  | zero => intro c hc; exact hc
  | succ t ih =>
    intro c hc
    rcases c with ⟨pc, regs⟩
    have hB1 : B ≤ B + (t + 1) := by omega
    unfold RuzzoATM.SpaceBoundedRun
    refine ⟨fun r => Nat.lt_of_lt_of_le (hc r) (Nat.pow_le_pow_right (by omega) hB1), ?_⟩
    have hstep : ∀ c' : Cfg M.numRegs, c'.InSpace (B + 1) → M.SpaceBoundedRun x (B + (t + 1)) t c' := by
      intro c' hc'
      have heq : B + 1 + t = B + (t + 1) := by omega
      rw [← heq]
      exact ih (B + 1) (by omega) (by omega) c' hc'
    have hlift : Cfg.InSpace (B + 1) (pc, regs) := fun r =>
      Nat.lt_of_lt_of_le (hc r) (Nat.pow_le_pow_right (by omega) (by omega))
    simp only [RuzzoATM.stepNext]
    cases hget : M.prog[pc]? with
    | none => trivial
    | some ins =>
      cases ins with
      | accept | reject | checkInputBit _ _ _ => trivial
      | branchExist q₀ q₁ => exact ⟨hstep (q₀, regs) hlift, hstep (q₁, regs) hlift⟩
      | branchUniv q₀ q₁ => exact ⟨hstep (q₀, regs) hlift, hstep (q₁, regs) hlift⟩
      | goto q => exact hstep (q, regs) hlift
      | branchZero r qZ qP => exact hstep _ hlift
      | branchOdd r qE qO => exact hstep _ hlift
      | setConst dst v q =>
        apply hstep; intro r
        by_cases hr : r = dst
        · subst hr; simp only [updateReg_same]
          have hv := M.setConst_lt_constBound (List.mem_of_getElem? hget)
          exact Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
        · simp only [updateReg_ne _ hr]; exact hlift r
      | copy dst src q =>
        apply hstep; intro r
        by_cases hr : r = dst
        · subst hr; simp only [updateReg_same]; exact hlift src
        · simp only [updateReg_ne _ hr]; exact hlift r
      | loadLen dst q =>
        apply hstep; intro r
        by_cases hr : r = dst
        · subst hr; simp only [updateReg_same]
          exact Nat.lt_of_lt_of_le (lt_two_pow_bitWidth x.length)
            (Nat.pow_le_pow_right (by omega) (by omega))
        · simp only [updateReg_ne _ hr]; exact hlift r
      | shlBit dst b q =>
        apply hstep; intro r
        by_cases hr : r = dst
        · subst hr; simp only [updateReg_same]
          have hd : regs r < 2 ^ B := hc r
          cases b <;> simp [Nat.pow_succ] <;> omega
        · simp only [updateReg_ne _ hr]; exact hlift r
      | shr dst q =>
        apply hstep; intro r
        by_cases hr : r = dst
        · subst hr; simp only [updateReg_same]
          exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hlift r)
        · simp only [updateReg_ne _ hr]; exact hlift r
      | inc dst q =>
        apply hstep; intro r
        by_cases hr : r = dst
        · subst hr; simp only [updateReg_same]
          have hd : regs r < 2 ^ B := hc r
          have hpow : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [Nat.pow_succ]; omega
          have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
          omega
        · simp only [updateReg_ne _ hr]; exact hlift r
      | dec dst q =>
        apply hstep; intro r
        by_cases hr : r = dst
        · subst hr; simp only [updateReg_same]
          exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hlift r)
        · simp only [updateReg_ne _ hr]; exact hlift r

/-! ## Section 5: Complexity Classes on Words and Queries -/

/-- `M` decides language `L` in simultaneous alternating time `T` and space `S`. -/
def RuzzoATM.DecidesIn (M : RuzzoATM) (T S : Nat → Nat) (L : Word → Bool) : Prop :=
  ∀ x : Word,
    M.HaltsIn x (T x.length) (initWordCfg M.numRegs) ∧
    M.SpaceBoundedRun x (S x.length) (T x.length) (initWordCfg M.numRegs) ∧
    M.eval x (T x.length) (initWordCfg M.numRegs) = L x

/-- Simultaneous alternating time `O(T)` and space `O(S)` (`ATISP(O(T), O(S))`). -/
def InATISP (T S : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (M : RuzzoATM) (cT dT cS dS : Nat),
    M.DecidesIn (fun n => cT * T n + dT) (fun n => cS * S n + dS) L

/-- Deterministic time `O(T)` (`DTIME(O(T))`). -/
def InDTIME (T : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (M : RuzzoATM) (cT dT : Nat),
    M.IsDet ∧
    ∀ x : Word,
      M.HaltsIn x (cT * T x.length + dT) (initWordCfg M.numRegs) ∧
      M.eval x (cT * T x.length + dT) (initWordCfg M.numRegs) = L x

/-- Deterministic space `O(S)` (`DSPACE(O(S))`, halting within `2^{O(S)}` steps). -/
def InDSPACE (S : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (M : RuzzoATM) (cT dT cS dS : Nat),
    M.IsDet ∧
    M.DecidesIn (fun n => 2 ^ (cT * S n + dT)) (fun n => cS * S n + dS) L

/-- Nondeterministic space `O(S)` (`NSPACE(O(S))`, halting within `2^{O(S)}` steps). -/
def InNSPACE (S : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (M : RuzzoATM) (cT dT cS dS : Nat),
    M.IsNondet ∧
    M.DecidesIn (fun n => 2 ^ (cT * S n + dT)) (fun n => cS * S n + dS) L

/-- Alternating logarithmic time (`ALOGTIME = ATISP(O(log n), O(log n))`). -/
def InALOGTIME (L : Word → Bool) : Prop :=
  InATISP bitWidth bitWidth L

/-- Deterministic logspace (`L = DSPACE(O(log n))`). -/
def InL (L : Word → Bool) : Prop :=
  InDSPACE bitWidth L

/-- Nondeterministic logspace (`NL = NSPACE(O(log n))`). -/
def InNL (L : Word → Bool) : Prop :=
  InNSPACE bitWidth L

/-- Deterministic polynomial time (`P = ⋃_k DTIME(O(n^k))`). -/
def InP (L : Word → Bool) : Prop :=
  ∃ k : Nat, InDTIME (fun n => (n + 1) ^ k) L

/-- `DTIME(O(T)) ⊆ ATISP(O(T), O(T + log n))`. -/
theorem inDTIME_subset_inATISP {T : Nat → Nat} {L : Word → Bool} (h : InDTIME T L) :
    InATISP T (fun n => T n + bitWidth n) L := by
  obtain ⟨M, cT, dT, _, hdec⟩ := h
  refine ⟨M, cT, dT, cT + 1, dT + M.constBound, ?_⟩
  intro x
  obtain ⟨hh, hev⟩ := hdec x
  refine ⟨hh, ?_, hev⟩
  have hB := M.spaceBoundedRun_of_time x (max M.constBound (bitWidth x.length))
    (le_max_left _ _) (le_max_right _ _) (cT * T x.length + dT) (initWordCfg M.numRegs)
    (fun _ => Nat.two_pow_pos _)
  refine M.spaceBoundedRun_mono_space hB ?_
  have h1 : cT * T x.length ≤ (cT + 1) * T x.length := Nat.mul_le_mul_right _ (by omega)
  have h2 : bitWidth x.length ≤ (cT + 1) * bitWidth x.length :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hmax : max M.constBound (bitWidth x.length) ≤ M.constBound + bitWidth x.length :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hdist : (cT + 1) * (T x.length + bitWidth x.length) =
      (cT + 1) * T x.length + (cT + 1) * bitWidth x.length := Nat.mul_add _ _ _
  linarith

/-- `DSPACE(O(S)) ⊆ NSPACE(O(S))`. -/
theorem inDSPACE_subset_inNSPACE {S : Nat → Nat} {L : Word → Bool} (h : InDSPACE S L) :
    InNSPACE S L := by
  obtain ⟨M, cT, dT, cS, dS, hdet, hdec⟩ := h
  exact ⟨M, cT, dT, cS, dS, hdet.isNondet, hdec⟩

/-- `L ⊆ NL`. -/
theorem inL_subset_inNL {L : Word → Bool} (h : InL L) : InNL L :=
  inDSPACE_subset_inNSPACE h

/-- Monotonicity of `InATISP` in time and space bounds. -/
theorem inATISP_mono {T₁ T₂ S₁ S₂ : Nat → Nat} {L : Word → Bool}
    (hT : ∃ a b, ∀ n, T₁ n ≤ a * T₂ n + b)
    (hS : ∃ a b, ∀ n, S₁ n ≤ a * S₂ n + b)
    (h : InATISP T₁ S₁ L) : InATISP T₂ S₂ L := by
  obtain ⟨M, cT, dT, cS, dS, hdec⟩ := h
  obtain ⟨aT, bT, hT⟩ := hT
  obtain ⟨aS, bS, hS⟩ := hS
  refine ⟨M, cT * aT, cT * bT + dT, cS * aS, cS * bS + dS, ?_⟩
  intro x
  obtain ⟨hh, hsb, hev⟩ := hdec x
  have ht : cT * T₁ x.length + dT ≤ cT * aT * T₂ x.length + (cT * bT + dT) := by
    have := Nat.mul_le_mul_left cT (hT x.length)
    rw [Nat.mul_add, ← Nat.mul_assoc] at this
    omega
  have hs : cS * S₁ x.length + dS ≤ cS * aS * S₂ x.length + (cS * bS + dS) := by
    have := Nat.mul_le_mul_left cS (hS x.length)
    rw [Nat.mul_add, ← Nat.mul_assoc] at this
    omega
  exact ⟨M.haltsIn_mono hh ht,
    M.spaceBoundedRun_mono_space (M.spaceBoundedRun_mono_fuel_of_haltsIn hh hsb ht) hs,
    by rw [M.eval_eq_of_haltsIn hh ht, hev]⟩

/-! ### Query-Language Complexity (for `L_DC` and `L_EC`) -/

/-- `M` decides an `ECQuery` predicate `P` in time `T(n, b)` and space `S(n, b)` where `n = q.inputLen`
and `b = q.bitSize`. -/
def RuzzoATM.DecidesQueryIn (M : RuzzoATM) (T S : Nat → Nat → Nat) (P : ECQuery → Bool) : Prop :=
  queryArity ≤ M.numRegs ∧
  M.NoInputReads ∧
  ∀ q : ECQuery,
    let n := q.inputLen
    let b := q.bitSize
    let x := List.replicate n false
    M.HaltsIn x (T n b) (initQueryCfg M.numRegs q) ∧
    M.SpaceBoundedRun x (S n b) (T n b) (initQueryCfg M.numRegs q) ∧
    M.eval x (T n b) (initQueryCfg M.numRegs q) = P q

/-- `ECQuery` predicate decidable in alternating time `O(T(n) + b)` and space `O(S(n) + b)`. -/
def QueryInATISP (T S : Nat → Nat) (P : ECQuery → Bool) : Prop :=
  ∃ (M : RuzzoATM) (cT dT cS dS : Nat),
    M.DecidesQueryIn (fun n b => cT * (T n + b) + dT) (fun n b => cS * (S n + b) + dS) P

/-- `ECQuery` predicate decidable in deterministic time `O(T(n) + b)`. -/
def QueryInDTIME (T : Nat → Nat) (P : ECQuery → Bool) : Prop :=
  ∃ (M : RuzzoATM) (cT dT : Nat),
    M.IsDet ∧
    queryArity ≤ M.numRegs ∧
    M.NoInputReads ∧
    ∀ q : ECQuery,
      let n := q.inputLen
      let b := q.bitSize
      let x := List.replicate n false
      M.HaltsIn x (cT * (T n + b) + dT) (initQueryCfg M.numRegs q) ∧
      M.eval x (cT * (T n + b) + dT) (initQueryCfg M.numRegs q) = P q

/-- `ECQuery` predicate decidable in deterministic space `O(S(n) + b)`. -/
def QueryInDSPACE (S : Nat → Nat) (P : ECQuery → Bool) : Prop :=
  ∃ (M : RuzzoATM) (cT dT cS dS : Nat),
    M.IsDet ∧
    M.DecidesQueryIn
      (fun n b => 2 ^ (cT * (S n + b) + dT)) (fun n b => cS * (S n + b) + dS) P

/-- Lift a `DCQuery` predicate to `ECQuery` (returning `false` on paths of length `≠ 1`). -/
def liftDCPred (P : DCQuery → Bool) : ECQuery → Bool
  | .gateKind n g k => P (.gateKind n g k)
  | .path n g [d] h => P (.edge n g d h)
  | .path _ _ _ _ => false

/-- `liftDCPred` agrees with `P` on `q.toEC`. -/
@[simp] theorem liftDCPred_toEC (P : DCQuery → Bool) (q : DCQuery) :
    liftDCPred P q.toEC = P q := by
  cases q <;> rfl

/-- Deterministic query time `O(T(n) + b)` unconditionally implies `QueryInATISP T T`. -/
theorem queryInDTIME_subset_queryInATISP {T : Nat → Nat} {P : ECQuery → Bool}
    (h : QueryInDTIME T P) : QueryInATISP T T P := by
  obtain ⟨M, cT, dT, _, hReg, hni, hdec⟩ := h
  refine ⟨M, cT, dT, cT + 1, dT + M.constBound, hReg, hni, ?_⟩
  intro q
  obtain ⟨hh, hev⟩ := hdec q
  refine ⟨hh, ?_, hev⟩
  let n := q.inputLen
  let b := q.bitSize
  let B := max b M.constBound
  have hinit : (initQueryCfg M.numRegs q).InSpace B := by
    intro r
    unfold initQueryCfg
    simp only
    split_ifs with hr
    · exact Nat.lt_of_lt_of_le
        (encodeECQueryRegs_lt_two_pow_bitSize q ⟨r.1, hr⟩)
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    · exact Nat.two_pow_pos B
  have hsb := M.spaceBoundedRun_of_time (List.replicate n false) B
    (le_max_right _ _)
    (by simp only [List.length_replicate]; exact le_trans (bitWidth_inputLen_le_bitSize q) (le_max_left _ _))
    (cT * (T n + b) + dT) (initQueryCfg M.numRegs q) hinit
  refine M.spaceBoundedRun_mono_space hsb ?_
  have hB : B ≤ b + M.constBound := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hmul : (cT + 1) * (T n + b) = cT * (T n + b) + (T n + b) := by rw [Nat.add_mul, Nat.one_mul]
  linarith

/-- Deterministic query time `O(T(n) + b)` unconditionally implies `QueryInDSPACE T`. -/
theorem queryInDTIME_subset_queryInDSPACE {T : Nat → Nat} {P : ECQuery → Bool}
    (h : QueryInDTIME T P) : QueryInDSPACE T P := by
  obtain ⟨M, cT, dT, hdet, hReg, hni, hdec⟩ := h
  refine ⟨M, cT, dT, cT + 1, dT + M.constBound, hdet, hReg, hni, ?_⟩
  intro q
  obtain ⟨hh, hev⟩ := hdec q
  let n := q.inputLen
  let b := q.bitSize
  let t := cT * (T n + b) + dT
  have hle : t ≤ 2 ^ t := le_of_lt Nat.lt_two_pow_self
  let B := max b M.constBound
  have hinit : (initQueryCfg M.numRegs q).InSpace B := by
    intro r
    unfold initQueryCfg
    simp only
    split_ifs with hr
    · exact Nat.lt_of_lt_of_le
        (encodeECQueryRegs_lt_two_pow_bitSize q ⟨r.1, hr⟩)
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    · exact Nat.two_pow_pos B
  have hsb0 := M.spaceBoundedRun_of_time (List.replicate n false) B
    (le_max_right _ _)
    (by simp only [List.length_replicate]; exact le_trans (bitWidth_inputLen_le_bitSize q) (le_max_left _ _))
    t (initQueryCfg M.numRegs q) hinit
  have hsb1 := M.spaceBoundedRun_mono_fuel_of_haltsIn hh hsb0 hle
  have hsb2 : M.SpaceBoundedRun (List.replicate n false) ((cT + 1) * (T n + b) + (dT + M.constBound))
      (2 ^ t) (initQueryCfg M.numRegs q) := by
    refine M.spaceBoundedRun_mono_space hsb1 ?_
    have hB : B ≤ b + M.constBound := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hmul : (cT + 1) * (T n + b) = cT * (T n + b) + (T n + b) := by rw [Nat.add_mul, Nat.one_mul]
    dsimp only [t]
    linarith
  exact ⟨M.haltsIn_mono hh hle, hsb2, by rw [M.eval_eq_of_haltsIn hh hle, hev]⟩

/-! ## Section 6: Program Relocation Combinators -/

/-- Relocate a `RuzzoATM` `M` into a larger register file `R'` at state offset `off`,
appending a terminal `.reject` at `off + M.prog.length` to trap out-of-range jumps. -/
def RuzzoATM.relocateProg (M : RuzzoATM) {R' : Nat} (rmap : Fin M.numRegs → Fin R') (off : Nat) :
    List (Instr R') :=
  M.prog.map (fun ins => (ins.mapReg rmap).shiftStateBounded M.prog.length off) ++ [.reject]

/-- Length of `relocateProg` is `M.prog.length + 1`. -/
@[simp] theorem RuzzoATM.relocateProg_length (M : RuzzoATM) {R' : Nat}
    (rmap : Fin M.numRegs → Fin R') (off : Nat) :
    (M.relocateProg rmap off).length = M.prog.length + 1 := by
  simp [RuzzoATM.relocateProg]

/-- Host machine `H` embeds `M` at state offset `off` along register injection `rmap`. -/
def EmbedsAt (H M : RuzzoATM) (rmap : Fin M.numRegs → Fin H.numRegs) (off : Nat) : Prop :=
  Function.Injective rmap ∧
  (∀ pc < M.prog.length,
    H.prog[off + pc]? =
      (M.prog[pc]?).map (fun ins => (ins.mapReg rmap).shiftStateBounded M.prog.length off)) ∧
  H.prog[off + M.prog.length]? = some .reject

/-- Convenience lemma: if `H.prog = pref ++ M.relocateProg rmap pref.length ++ suff` and `rmap` is
injective, then `EmbedsAt H M rmap pref.length`. -/
theorem embedsAt_of_split {H M : RuzzoATM} {rmap : Fin M.numRegs → Fin H.numRegs}
    (hinj : Function.Injective rmap) (pref suff : List (Instr H.numRegs))
    (hprog : H.prog = pref ++ M.relocateProg rmap pref.length ++ suff) :
    EmbedsAt H M rmap pref.length := by
  refine ⟨hinj, ?_, ?_⟩
  · intro pc hpc
    rw [hprog, List.append_assoc, List.getElem?_append_right (by omega)]
    have hsub : pref.length + pc - pref.length = pc := by omega
    rw [hsub]
    unfold RuzzoATM.relocateProg
    rw [List.append_assoc, List.getElem?_append_left (by simp [hpc])]
    simp [List.getElem?_map]
  · rw [hprog, List.append_assoc, List.getElem?_append_right (by omega)]
    have hsub : pref.length + M.prog.length - pref.length = M.prog.length := by omega
    rw [hsub]
    unfold RuzzoATM.relocateProg
    rw [List.append_assoc, List.getElem?_append_right (by simp)]
    simp

private theorem updateReg_comp_inj {R₁ R₂ : Nat} {f : Fin R₁ → Fin R₂} (hf : Function.Injective f)
    (regs : Fin R₂ → Nat) (dst : Fin R₁) (v : Nat) :
    (fun r => updateReg regs (f dst) v (f r)) = updateReg (fun r => regs (f r)) dst v := by
  funext r
  by_cases hr : r = dst
  · subst hr; simp
  · have hne : f r ≠ f dst := fun h => hr (hf h)
    simp [updateReg, hr, hne]

/-- Exact simulation of `eval` for a relocated sub-program embedded in `H`. -/
theorem embed_eval {H M : RuzzoATM} {rmap : Fin M.numRegs → Fin H.numRegs} {off : Nat}
    (hemb : EmbedsAt H M rmap off) (x : Word) :
    ∀ (t pc : Nat) (regs : Fin H.numRegs → Nat),
      H.eval x t (clampTarget M.prog.length off pc, regs) =
        M.eval x t (pc, fun r => regs (rmap r)) := by
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro pc regs
    unfold RuzzoATM.eval
    simp only [RuzzoATM.stepNext]
    by_cases hpc : pc < M.prog.length
    · have hct : clampTarget M.prog.length off pc = off + pc := by simp [clampTarget, hpc]
      rw [hct, hemb.2.1 pc hpc]
      cases hget : M.prog[pc]? with
      | none =>
        exfalso; exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
      | some ins =>
        simp only [Option.map_some]
        cases ins with
        | accept => rfl
        | reject => rfl
        | checkInputBit idx exp oob => rfl
        | branchExist q₀ q₁ =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]; rw [ih q₀ regs, ih q₁ regs]
        | branchUniv q₀ q₁ =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]; rw [ih q₀ regs, ih q₁ regs]
        | goto q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]; exact ih q regs
        | branchZero r qZ qP =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          split_ifs <;> [exact ih qZ regs; exact ih qP regs]
        | branchOdd r qE qO =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          split_ifs <;> [exact ih qO regs; exact ih qE regs]
        | setConst dst v q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
        | copy dst src q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
        | loadLen dst q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
        | shlBit dst b q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
        | shr dst q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
        | inc dst q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
        | dec dst q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
    · have hct : clampTarget M.prog.length off pc = off + M.prog.length := by simp [clampTarget, hpc]
      have hnone : M.prog[pc]? = none := List.getElem?_eq_none (by omega)
      rw [hct, hemb.2.2, hnone]

/-- Exact simulation of `HaltsIn` for a relocated sub-program embedded in `H`. -/
theorem embed_haltsIn {H M : RuzzoATM} {rmap : Fin M.numRegs → Fin H.numRegs} {off : Nat}
    (hemb : EmbedsAt H M rmap off) (x : Word) :
    ∀ (t pc : Nat) (regs : Fin H.numRegs → Nat),
      H.HaltsIn x t (clampTarget M.prog.length off pc, regs) ↔
        M.HaltsIn x t (pc, fun r => regs (rmap r)) := by
  intro t
  induction t with
  | zero => intros; exact Iff.rfl
  | succ t ih =>
    intro pc regs
    unfold RuzzoATM.HaltsIn
    simp only [RuzzoATM.stepNext]
    by_cases hpc : pc < M.prog.length
    · have hct : clampTarget M.prog.length off pc = off + pc := by simp [clampTarget, hpc]
      rw [hct, hemb.2.1 pc hpc]
      cases hget : M.prog[pc]? with
      | none =>
        exfalso; exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
      | some ins =>
        simp only [Option.map_some]
        cases ins with
        | accept | reject | checkInputBit _ _ _ => exact Iff.rfl
        | branchExist q₀ q₁ =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          exact and_congr (ih q₀ regs) (ih q₁ regs)
        | branchUniv q₀ q₁ =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          exact and_congr (ih q₀ regs) (ih q₁ regs)
        | goto q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]; exact ih q regs
        | branchZero r qZ qP =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          split_ifs <;> [exact ih qZ regs; exact ih qP regs]
        | branchOdd r qE qO =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          split_ifs <;> [exact ih qO regs; exact ih qE regs]
        | setConst dst v q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
        | copy dst src q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
        | loadLen dst q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
        | shlBit dst b q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
        | shr dst q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
        | inc dst q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
        | dec dst q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          rw [ih q _, updateReg_comp_inj hemb.1]
    · have hct : clampTarget M.prog.length off pc = off + M.prog.length := by simp [clampTarget, hpc]
      have hnone : M.prog[pc]? = none := List.getElem?_eq_none (by omega)
      rw [hct, hemb.2.2, hnone]

/-- Exact space preservation for a relocated sub-program embedded in `H`, provided untouched
host registers stay `< 2 ^ S`. -/
theorem embed_spaceBoundedRun {H M : RuzzoATM} {rmap : Fin M.numRegs → Fin H.numRegs} {off : Nat}
    (hemb : EmbedsAt H M rmap off) (x : Word) (S : Nat) :
    ∀ (t pc : Nat) (regs : Fin H.numRegs → Nat),
      (∀ r : Fin H.numRegs, (∀ i, rmap i ≠ r) → regs r < 2 ^ S) →
      M.SpaceBoundedRun x S t (pc, fun r => regs (rmap r)) →
      H.SpaceBoundedRun x S t (clampTarget M.prog.length off pc, regs) := by
  intro t
  induction t with
  | zero =>
    intro pc regs hother hsb r
    by_cases hex : ∃ i, rmap i = r
    · obtain ⟨i, rfl⟩ := hex; exact hsb i
    · exact hother r (fun i h => hex ⟨i, h⟩)
  | succ t ih =>
    intro pc regs hother hsb
    have hin : Cfg.InSpace S (clampTarget M.prog.length off pc, regs) := by
      intro r
      by_cases hex : ∃ i, rmap i = r
      · obtain ⟨i, rfl⟩ := hex; exact hsb.1 i
      · exact hother r (fun i h => hex ⟨i, h⟩)
    unfold RuzzoATM.SpaceBoundedRun at hsb ⊢
    refine ⟨hin, ?_⟩
    have hother_upd : ∀ (dst : Fin M.numRegs) (v : Nat) (r : Fin H.numRegs),
        (∀ i, rmap i ≠ r) → updateReg regs (rmap dst) v r < 2 ^ S := by
      intro dst v r hr
      have hne : r ≠ rmap dst := fun h => hr dst h.symm
      rw [updateReg_ne _ hne]; exact hother r hr
    simp only [RuzzoATM.stepNext] at hsb ⊢
    by_cases hpc : pc < M.prog.length
    · have hct : clampTarget M.prog.length off pc = off + pc := by simp [clampTarget, hpc]
      rw [hct, hemb.2.1 pc hpc]
      cases hget : M.prog[pc]? with
      | none =>
        exfalso; exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
      | some ins =>
        rw [hget] at hsb
        simp only [Option.map_some]
        cases ins with
        | accept | reject | checkInputBit _ _ _ => trivial
        | branchExist q₀ q₁ =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          exact ⟨ih q₀ regs hother hsb.2.1, ih q₁ regs hother hsb.2.2⟩
        | branchUniv q₀ q₁ =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          exact ⟨ih q₀ regs hother hsb.2.1, ih q₁ regs hother hsb.2.2⟩
        | goto q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]; exact ih q regs hother hsb.2
        | branchZero r qZ qP =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          by_cases hz : regs (rmap r) == 0
          · simp only [hz, ↓reduceIte] at hsb ⊢; exact ih qZ regs hother hsb.2
          · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hsb ⊢; exact ih qP regs hother hsb.2
        | branchOdd r qE qO =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          by_cases ho : regs (rmap r) % 2 == 1
          · simp only [ho, ↓reduceIte] at hsb ⊢; exact ih qO regs hother hsb.2
          · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hsb ⊢; exact ih qE regs hother hsb.2
        | setConst dst v q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          apply ih q _ (hother_upd dst v); rw [updateReg_comp_inj hemb.1]; exact hsb.2
        | copy dst src q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          apply ih q _ (hother_upd dst _); rw [updateReg_comp_inj hemb.1]; exact hsb.2
        | loadLen dst q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          apply ih q _ (hother_upd dst _); rw [updateReg_comp_inj hemb.1]; exact hsb.2
        | shlBit dst b q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          apply ih q _ (hother_upd dst _); rw [updateReg_comp_inj hemb.1]; exact hsb.2
        | shr dst q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          apply ih q _ (hother_upd dst _); rw [updateReg_comp_inj hemb.1]; exact hsb.2
        | inc dst q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          apply ih q _ (hother_upd dst _); rw [updateReg_comp_inj hemb.1]; exact hsb.2
        | dec dst q =>
          simp only [Instr.mapReg, Instr.shiftStateBounded]
          apply ih q _ (hother_upd dst _); rw [updateReg_comp_inj hemb.1]; exact hsb.2
    · have hct : clampTarget M.prog.length off pc = off + M.prog.length := by simp [clampTarget, hpc]
      rw [hct, hemb.2.2]; trivial

/-- `relocateProg` preserves determinism (`IsDet`). -/
theorem relocateProg_isDet {M : RuzzoATM} (hdet : M.IsDet) {R' : Nat}
    (rmap : Fin M.numRegs → Fin R') (off : Nat) :
    ∀ ins ∈ M.relocateProg rmap off,
      (∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁) := by
  intro ins hins
  unfold RuzzoATM.relocateProg at hins
  rcases List.mem_append.mp hins with hmap | hrej
  · rcases List.mem_map.mp hmap with ⟨ins₀, hmem₀, rfl⟩
    have hd := hdet ins₀ hmem₀
    cases ins₀ with
    | branchExist q₀ q₁ => exact False.elim (hd.1 q₀ q₁ rfl)
    | branchUniv q₀ q₁ => exact False.elim (hd.2 q₀ q₁ rfl)
    | _ => simp [Instr.mapReg, Instr.shiftStateBounded]
  · simp only [List.mem_singleton] at hrej; subst hrej; simp

/-- `relocateProg` preserves `NoInputReads`. -/
theorem relocateProg_noInputReads {M : RuzzoATM} (hni : M.NoInputReads) {R' : Nat}
    (rmap : Fin M.numRegs → Fin R') (off : Nat) :
    ∀ ins ∈ M.relocateProg rmap off, ∀ idx exp oob, ins ≠ .checkInputBit idx exp oob := by
  intro ins hins idx exp oob
  unfold RuzzoATM.relocateProg at hins
  rcases List.mem_append.mp hins with hmap | hrej
  · rcases List.mem_map.mp hmap with ⟨ins₀, hmem₀, rfl⟩
    cases ins₀ with
    | checkInputBit i e o => exact False.elim (hni _ hmem₀ i e o rfl)
    | _ => simp [Instr.mapReg, Instr.shiftStateBounded]
  · simp only [List.mem_singleton] at hrej; subst hrej; simp


/-! ## Section 7: Alternating Machine Duality and Boolean Closure (`¬`, `∧`, `∨`) -/

/-- Dualize a `RuzzoATM` by swapping `accept ↔ reject`, `branchExist ↔ branchUniv`, and flipping
`checkInputBit` expectations and out-of-bounds values. -/
abbrev RuzzoATM.dual (M : RuzzoATM) : RuzzoATM where
  numRegs := M.numRegs
  prog := M.prog.map Instr.dual

/-- One-step classification of `M.dual` expressed directly via `M.stepNext`. -/
theorem RuzzoATM.stepNext_dual (M : RuzzoATM) (n : Nat) (c : Cfg M.numRegs) :
    M.dual.stepNext n c =
      match M.stepNext n c with
      | .acc => .rej
      | .rej => if c.1 < M.prog.length then .acc else .rej
      | .readBit i exp oob => .readBit i (!exp) (!oob)
      | .exist c₀ c₁ => .univ c₀ c₁
      | .univ c₀ c₁ => .exist c₀ c₁
      | .det c' => .det c' := by
  unfold RuzzoATM.stepNext
  have hmap : M.dual.prog[c.1]? = (M.prog[c.1]?).map Instr.dual := List.getElem?_map
  rw [hmap]
  cases hget : M.prog[c.1]? with
  | none =>
    have hge : ¬ c.1 < M.prog.length := fun h => by
      have := List.getElem?_eq_none_iff.mp hget; omega
    simp [hge]
  | some ins =>
    have hlt : c.1 < M.prog.length := by
      by_contra h
      have := List.getElem?_eq_none (by omega : M.prog.length ≤ c.1)
      rw [this] at hget; cases hget
    cases ins <;> simp [Instr.dual, hlt]

/-- `dual` preserves `HaltsIn` identically. -/
theorem RuzzoATM.dual_haltsIn (M : RuzzoATM) (x : Word) :
    ∀ (t : Nat) (c : Cfg M.numRegs), M.dual.HaltsIn x t c ↔ M.HaltsIn x t c := by
  intro t
  induction t with
  | zero => intro _; exact Iff.rfl
  | succ t ih =>
    intro c
    simp only [RuzzoATM.HaltsIn, M.stepNext_dual]
    cases M.stepNext x.length c with
    | acc => exact Iff.rfl
    | rej => split_ifs <;> exact Iff.rfl
    | readBit _ _ _ => exact Iff.rfl
    | exist c₀ c₁ => exact and_congr (ih c₀) (ih c₁)
    | univ c₀ c₁ => exact and_congr (ih c₀) (ih c₁)
    | det c' => exact ih c'

/-- `dual` preserves `SpaceBoundedRun` identically. -/
theorem RuzzoATM.dual_spaceBoundedRun (M : RuzzoATM) (x : Word) (S : Nat) :
    ∀ (t : Nat) (c : Cfg M.numRegs),
      M.dual.SpaceBoundedRun x S t c ↔ M.SpaceBoundedRun x S t c := by
  intro t
  induction t with
  | zero => intro _; exact Iff.rfl
  | succ t ih =>
    intro c
    simp only [RuzzoATM.SpaceBoundedRun, M.stepNext_dual]
    cases M.stepNext x.length c with
    | acc => exact Iff.rfl
    | rej => split_ifs <;> exact Iff.rfl
    | readBit _ _ _ => exact Iff.rfl
    | exist c₀ c₁ => exact and_congr Iff.rfl (and_congr (ih c₀) (ih c₁))
    | univ c₀ c₁ => exact and_congr Iff.rfl (and_congr (ih c₀) (ih c₁))
    | det c' => exact and_congr Iff.rfl (ih c')

/-- On every halted configuration, `M.dual` computes the exact negation of `M` when out-of-range
jumps are trapped (which holds after `relocateProg`). -/
def RuzzoATM.ClosedPC (M : RuzzoATM) : Prop :=
  ∀ pc < M.prog.length, ∀ ins, M.prog[pc]? = some ins →
    match ins with
    | .branchExist q₀ q₁ | .branchUniv q₀ q₁ | .branchZero _ q₀ q₁ | .branchOdd _ q₀ q₁ =>
      q₀ < M.prog.length ∧ q₁ < M.prog.length
    | .goto q | .setConst _ _ q | .copy _ _ q | .loadLen _ q | .shlBit _ _ q
    | .shr _ q | .inc _ q | .dec _ q => q < M.prog.length
    | _ => True

/-- Wrap any `RuzzoATM` with an explicit terminal `.reject` so `ClosedPC` holds identically. -/
def RuzzoATM.closePC (M : RuzzoATM) : RuzzoATM where
  numRegs := M.numRegs
  prog := M.relocateProg id 0

/-- `closePC M` satisfies `ClosedPC`. -/
theorem RuzzoATM.closePC_closedPC (M : RuzzoATM) : M.closePC.ClosedPC := by
  intro pc hpc ins hget
  unfold RuzzoATM.closePC RuzzoATM.relocateProg at hpc hget
  have hlen : M.closePC.prog.length = M.prog.length + 1 := by simp [RuzzoATM.closePC]
  by_cases hlt : pc < M.prog.length
  · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map] at hget
    cases hg : M.prog[pc]? with
    | none => rw [hg] at hget; simp at hget
    | some ins₀ =>
      rw [hg] at hget
      simp only [Option.map_some] at hget
      injection hget with hEq
      rw [← hEq]
      have hclamp : ∀ q, clampTarget M.prog.length 0 q < M.prog.length + 1 := by
        intro q; unfold clampTarget; split_ifs <;> omega
      cases ins₀ <;> simp [Instr.mapReg, Instr.shiftStateBounded, hlen] <;>
        first | trivial | exact hclamp _ | exact ⟨hclamp _, hclamp _⟩
  · have heq : pc = M.prog.length := by simp at hpc; omega
    subst heq
    rw [List.getElem?_append_right (by simp)] at hget
    have hsub : M.prog.length -
        (List.map (fun ins => (ins.mapReg id).shiftStateBounded M.prog.length 0) M.prog).length = 0 := by
      simp
    rw [hsub] at hget
    injection hget with hEq
    rw [← hEq]
    trivial

/-- On a `ClosedPC` machine starting in bounds, `dual` negates `eval` on halted runs. -/
theorem RuzzoATM.dual_eval_of_closedPC {M : RuzzoATM} (hcl : M.ClosedPC) (x : Word) :
    ∀ (t : Nat) (c : Cfg M.numRegs), c.1 < M.prog.length → M.HaltsIn x t c →
      M.dual.eval x t c = !(M.eval x t c) := by
  intro t
  induction t with
  | zero => intro _ _ hh; exact False.elim hh
  | succ t ih =>
    intro c hpc hh
    simp only [RuzzoATM.eval, M.stepNext_dual]
    unfold RuzzoATM.HaltsIn at hh
    have hstep_sub : ∀ {c' : Cfg M.numRegs},
        (M.stepNext x.length c = .det c' ∨ (∃ c₁, M.stepNext x.length c = .exist c' c₁) ∨
         (∃ c₀, M.stepNext x.length c = .exist c₀ c') ∨
         (∃ c₁, M.stepNext x.length c = .univ c' c₁) ∨
         (∃ c₀, M.stepNext x.length c = .univ c₀ c')) → c'.1 < M.prog.length := by
      intro c' hrel
      cases hget : M.prog[c.1]? with
      | none =>
        exfalso; exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
      | some ins =>
        have hcl' := hcl c.1 hpc ins hget
        unfold RuzzoATM.stepNext at hrel
        rw [hget] at hrel
        cases ins <;> simp at hrel hcl'
        · rcases hrel with rfl | rfl <;> [exact hcl'.1; exact hcl'.2]
        · rcases hrel with rfl | rfl <;> [exact hcl'.1; exact hcl'.2]
        · subst hrel; exact hcl'
        · subst hrel; split_ifs <;> [exact hcl'.1; exact hcl'.2]
        · subst hrel; split_ifs <;> [exact hcl'.2; exact hcl'.1]
        · subst hrel; exact hcl'
        · subst hrel; exact hcl'
        · subst hrel; exact hcl'
        · subst hrel; exact hcl'
        · subst hrel; exact hcl'
        · subst hrel; exact hcl'
        · subst hrel; exact hcl'
    cases hs : M.stepNext x.length c with
    | acc => rfl
    | rej => simp [hpc]
    | readBit i exp oob =>
      dsimp only
      split_ifs with hi
      · cases x[i] <;> cases exp <;> rfl
      · cases oob <;> rfl
    | exist c₀ c₁ =>
      dsimp only
      rw [hs] at hh
      rw [ih c₀ (hstep_sub (Or.inr (Or.inl ⟨c₁, hs⟩))) hh.1,
        ih c₁ (hstep_sub (Or.inr (Or.inr (Or.inl ⟨c₀, hs⟩)))) hh.2, Bool.not_or]
    | univ c₀ c₁ =>
      dsimp only
      rw [hs] at hh
      rw [ih c₀ (hstep_sub (Or.inr (Or.inr (Or.inr (Or.inl ⟨c₁, hs⟩))))) hh.1,
        ih c₁ (hstep_sub (Or.inr (Or.inr (Or.inr (Or.inr ⟨c₀, hs⟩))))) hh.2, Bool.not_and]
    | det c' =>
      dsimp only
      rw [hs] at hh
      exact ih c' (hstep_sub (Or.inl hs)) hh

/-- `InATISP T S` is closed under complement (`¬`). -/
theorem inATISP_not {T S : Nat → Nat} {L : Word → Bool} (h : InATISP T S L) :
    InATISP T S (fun x => !(L x)) := by
  obtain ⟨M, cT, dT, cS, dS, hdec⟩ := h
  let M' := M.closePC.dual
  refine ⟨M', cT, dT, cS, dS, ?_⟩
  intro x
  obtain ⟨hh, hsb, hev⟩ := hdec x
  have hemb : EmbedsAt M.closePC M (id : Fin M.numRegs → Fin M.closePC.numRegs) 0 := by
    let p0 : List (Instr M.numRegs) := []
    have hsplit : (⟨M.numRegs, M.relocateProg id 0⟩ : RuzzoATM).prog =
        p0 ++ M.relocateProg id p0.length ++ [] := by simp [p0]
    exact embedsAt_of_split (H := ⟨M.numRegs, M.relocateProg id 0⟩) (M := M)
      Function.injective_id p0 [] hsplit
  have hcl0 : (0 : Nat) = clampTarget M.prog.length 0 0 := by
    unfold clampTarget; split_ifs <;> omega
  have hcfg0 : initWordCfg M.closePC.numRegs = (clampTarget M.prog.length 0 0, fun _ => 0) :=
    Prod.ext hcl0 rfl
  have hh1 : M.closePC.HaltsIn x (cT * T x.length + dT) (initWordCfg M.closePC.numRegs) := by
    rw [hcfg0, embed_haltsIn hemb]; exact hh
  have hsb1 : M.closePC.SpaceBoundedRun x (cS * S x.length + dS) (cT * T x.length + dT)
      (initWordCfg M.closePC.numRegs) := by
    rw [hcfg0]
    exact embed_spaceBoundedRun hemb x _ _ 0 (fun _ => 0) (fun r hr => False.elim (hr r rfl)) hsb
  have hev1 : M.closePC.eval x (cT * T x.length + dT) (initWordCfg M.closePC.numRegs) = L x := by
    rw [hcfg0, embed_eval hemb]; exact hev
  have hpc0 : (initWordCfg M.numRegs).1 < M.closePC.prog.length := by
    simp [initWordCfg, RuzzoATM.closePC]
  have hev_dual : M'.eval x (cT * T x.length + dT) (initWordCfg M'.numRegs) = !(L x) := by
    have h1 := M.closePC.dual_eval_of_closedPC M.closePC_closedPC x (cT * T x.length + dT)
      (initWordCfg M.numRegs) hpc0 hh1
    exact h1.trans (congrArg (!·) hev1)
  exact ⟨(M.closePC.dual_haltsIn x _ _).2 hh1,
    (M.closePC.dual_spaceBoundedRun x _ _ _).2 hsb1, hev_dual⟩

/-- Combine two `RuzzoATM`s with a root `branchUniv` (`isAnd = true`) or `branchExist` (`isAnd = false`). -/
def combineATM (isAnd : Bool) (M₁ M₂ : RuzzoATM) : RuzzoATM :=
  let R := max M₁.numRegs M₂.numRegs
  let rmap₁ : Fin M₁.numRegs → Fin R := fun r => ⟨r.1, Nat.lt_of_lt_of_le r.2 (le_max_left _ _)⟩
  let rmap₂ : Fin M₂.numRegs → Fin R := fun r => ⟨r.1, Nat.lt_of_lt_of_le r.2 (le_max_right _ _)⟩
  let off₁ := 1
  let p₁ := M₁.relocateProg rmap₁ off₁
  let off₂ := 1 + p₁.length
  let p₂ := M₂.relocateProg rmap₂ off₂
  let root : Instr R := if isAnd then .branchUniv off₁ off₂ else .branchExist off₁ off₂
  { numRegs := R, prog := [root] ++ p₁ ++ p₂ }

/-- `InATISP T S` is closed under binary conjunction (`∧`) and disjunction (`∨`). -/
theorem inATISP_binOp (isAnd : Bool) {T S : Nat → Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InATISP T S L₁) (h₂ : InATISP T S L₂) :
    InATISP T S (fun x => if isAnd then L₁ x && L₂ x else L₁ x || L₂ x) := by
  obtain ⟨M₁, cT₁, dT₁, cS₁, dS₁, hdec₁⟩ := h₁
  obtain ⟨M₂, cT₂, dT₂, cS₂, dS₂, hdec₂⟩ := h₂
  let H := combineATM isAnd M₁ M₂
  let R := max M₁.numRegs M₂.numRegs
  let rmap₁ : Fin M₁.numRegs → Fin R := fun r => ⟨r.1, Nat.lt_of_lt_of_le r.2 (le_max_left _ _)⟩
  let rmap₂ : Fin M₂.numRegs → Fin R := fun r => ⟨r.1, Nat.lt_of_lt_of_le r.2 (le_max_right _ _)⟩
  have hinj₁ : Function.Injective rmap₁ := fun a b h => Fin.ext (by simpa [rmap₁] using congrArg Fin.val h)
  have hinj₂ : Function.Injective rmap₂ := fun a b h => Fin.ext (by simpa [rmap₂] using congrArg Fin.val h)
  let root : Instr R := if isAnd then .branchUniv 1 (1 + (M₁.relocateProg rmap₁ 1).length)
    else .branchExist 1 (1 + (M₁.relocateProg rmap₁ 1).length)
  have hemb₁ : EmbedsAt H M₁ rmap₁ 1 :=
    embedsAt_of_split hinj₁ [root] (M₂.relocateProg rmap₂ (1 + (M₁.relocateProg rmap₁ 1).length)) rfl
  have hemb₂ : EmbedsAt H M₂ rmap₂ (1 + (M₁.relocateProg rmap₁ 1).length) := by
    let pref₂ : List (Instr R) := [root] ++ M₁.relocateProg rmap₁ 1
    have hlen : pref₂.length = 1 + (M₁.relocateProg rmap₁ 1).length := by simp [pref₂]; omega
    have hsplit : (⟨R, [root] ++ M₁.relocateProg rmap₁ 1 ++
          M₂.relocateProg rmap₂ (1 + (M₁.relocateProg rmap₁ 1).length)⟩ : RuzzoATM).prog =
        pref₂ ++ M₂.relocateProg rmap₂ pref₂.length ++ [] := by
      rw [hlen]; simp [pref₂]
    have hE := embedsAt_of_split
      (H := ⟨R, [root] ++ M₁.relocateProg rmap₁ 1 ++
        M₂.relocateProg rmap₂ (1 + (M₁.relocateProg rmap₁ 1).length)⟩) (M := M₂)
      hinj₂ pref₂ [] hsplit
    rw [hlen] at hE
    exact hE
  refine ⟨H, max cT₁ cT₂, max dT₁ dT₂ + 1, max cS₁ cS₂, max dS₁ dS₂, ?_⟩
  intro x
  let n := x.length
  let t := max cT₁ cT₂ * T n + max dT₁ dT₂
  let s := max cS₁ cS₂ * S n + max dS₁ dS₂
  have ht₁ : cT₁ * T n + dT₁ ≤ t := by
    have := Nat.mul_le_mul_right (T n) (le_max_left cT₁ cT₂); omega
  have ht₂ : cT₂ * T n + dT₂ ≤ t := by
    have := Nat.mul_le_mul_right (T n) (le_max_right cT₁ cT₂); omega
  have hs₁ : cS₁ * S n + dS₁ ≤ s := by
    have := Nat.mul_le_mul_right (S n) (le_max_left cS₁ cS₂); omega
  have hs₂ : cS₂ * S n + dS₂ ≤ s := by
    have := Nat.mul_le_mul_right (S n) (le_max_right cS₁ cS₂); omega
  obtain ⟨hh₁, hsb₁, hev₁⟩ := hdec₁ x
  obtain ⟨hh₂, hsb₂, hev₂⟩ := hdec₂ x
  have hcl₁ : (1 : Nat) = clampTarget M₁.prog.length 1 0 := by unfold clampTarget; split_ifs <;> omega
  have hcl₂ : (1 + (M₁.relocateProg rmap₁ 1).length) =
      clampTarget M₂.prog.length (1 + (M₁.relocateProg rmap₁ 1).length) 0 := by
    unfold clampTarget; split_ifs <;> omega
  have hH₁ : H.HaltsIn x t (1, fun _ => 0) := by
    rw [hcl₁, embed_haltsIn hemb₁]; exact M₁.haltsIn_mono hh₁ ht₁
  have hH₂ : H.HaltsIn x t (1 + (M₁.relocateProg rmap₁ 1).length, fun _ => 0) := by
    rw [hcl₂, embed_haltsIn hemb₂]; exact M₂.haltsIn_mono hh₂ ht₂
  have hS₁ : H.SpaceBoundedRun x s t (1, fun _ => 0) := by
    rw [hcl₁]
    exact embed_spaceBoundedRun hemb₁ x s t 0 _ (fun _ _ => Nat.two_pow_pos s)
      (M₁.spaceBoundedRun_mono_space (M₁.spaceBoundedRun_mono_fuel_of_haltsIn hh₁ hsb₁ ht₁) hs₁)
  have hS₂ : H.SpaceBoundedRun x s t (1 + (M₁.relocateProg rmap₁ 1).length, fun _ => 0) := by
    rw [hcl₂]
    exact embed_spaceBoundedRun hemb₂ x s t 0 _ (fun _ _ => Nat.two_pow_pos s)
      (M₂.spaceBoundedRun_mono_space (M₂.spaceBoundedRun_mono_fuel_of_haltsIn hh₂ hsb₂ ht₂) hs₂)
  have hE₁ : H.eval x t (1, fun _ => 0) = L₁ x := by
    rw [hcl₁, embed_eval hemb₁]
    exact (M₁.eval_eq_of_haltsIn hh₁ ht₁).trans hev₁
  have hE₂ : H.eval x t (1 + (M₁.relocateProg rmap₁ 1).length, fun _ => 0) = L₂ x := by
    rw [hcl₂, embed_eval hemb₂]
    exact (M₂.eval_eq_of_haltsIn hh₂ ht₂).trans hev₂
  have hstep : H.stepNext x.length (initWordCfg H.numRegs) =
      if isAnd then .univ (1, fun _ => 0) (1 + (M₁.relocateProg rmap₁ 1).length, fun _ => 0)
      else .exist (1, fun _ => 0) (1 + (M₁.relocateProg rmap₁ 1).length, fun _ => 0) := by
    cases isAnd <;> rfl
  have ht_eq : max cT₁ cT₂ * T x.length + (max dT₁ dT₂ + 1) = t + 1 := by dsimp only [t, n]; omega
  change H.HaltsIn x (max cT₁ cT₂ * T x.length + (max dT₁ dT₂ + 1)) (initWordCfg H.numRegs) ∧
    H.SpaceBoundedRun x s (max cT₁ cT₂ * T x.length + (max dT₁ dT₂ + 1)) (initWordCfg H.numRegs) ∧
    H.eval x (max cT₁ cT₂ * T x.length + (max dT₁ dT₂ + 1)) (initWordCfg H.numRegs) = _
  rw [ht_eq]
  cases isAnd <;> simp only [↓reduceIte, Bool.false_eq_true] at hstep ⊢
  · refine ⟨?_, ?_, ?_⟩
    · unfold RuzzoATM.HaltsIn; rw [hstep]; exact ⟨hH₁, hH₂⟩
    · unfold RuzzoATM.SpaceBoundedRun; rw [hstep]
      exact ⟨fun _ => Nat.two_pow_pos s, ⟨hS₁, hS₂⟩⟩
    · unfold RuzzoATM.eval; rw [hstep]; dsimp only; rw [hE₁, hE₂]
  · refine ⟨?_, ?_, ?_⟩
    · unfold RuzzoATM.HaltsIn; rw [hstep]; exact ⟨hH₁, hH₂⟩
    · unfold RuzzoATM.SpaceBoundedRun; rw [hstep]
      exact ⟨fun _ => Nat.two_pow_pos s, ⟨hS₁, hS₂⟩⟩
    · unfold RuzzoATM.eval; rw [hstep]; dsimp only; rw [hE₁, hE₂]

/-- `InATISP T S` is closed under conjunction (`∧`). -/
theorem inATISP_and {T S : Nat → Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InATISP T S L₁) (h₂ : InATISP T S L₂) :
    InATISP T S (fun x => L₁ x && L₂ x) :=
  inATISP_binOp true h₁ h₂

/-- `InATISP T S` is closed under disjunction (`∨`). -/
theorem inATISP_or {T S : Nat → Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InATISP T S L₁) (h₂ : InATISP T S L₂) :
    InATISP T S (fun x => L₁ x || L₂ x) :=
  inATISP_binOp false h₁ h₂

/-! ## Section 8: Ruzzo's Four Uniformity Notions (`U_E`, `U_D`, `U_E^*`, `U_BC`) & Hierarchy -/

/-- Ruzzo's `U_E`-uniformity: `L_EC(F, Z) ∈ DTIME(O(log Z))`. -/
def IsUEUniform (F : CircuitFamily) (Z : Nat → Nat) : Prop :=
  QueryInDTIME (logBound Z) (extendedConnLang F Z)

/-- Ruzzo's `U_D`-uniformity (`DLOGTIME`-uniformity): `L_DC(F) ∈ DTIME(O(log Z))`. -/
def IsUDUniform (F : CircuitFamily) (Z : Nat → Nat) : Prop :=
  QueryInDTIME (logBound Z) (liftDCPred (directConnLang F))

/-- Ruzzo's canonical `U_E^*`-uniformity: `L_EC(F, Z) ∈ ATISP(O(T), O(log Z))`. -/
def IsUEStarUniform (F : CircuitFamily) (Z T : Nat → Nat) : Prop :=
  QueryInATISP T (logBound Z) (extendedConnLang F Z)

/-- Borodin–Cook logspace uniformity (`U_BC`): `L_DC(F) ∈ DSPACE(O(log Z))`. -/
def IsUBCUniform (F : CircuitFamily) (Z : Nat → Nat) : Prop :=
  QueryInDSPACE (logBound Z) (liftDCPred (directConnLang F))

/-- **Hierarchy Step 1 (`U_E ⊆ U_D`):** Every `U_E`-uniform circuit family is `U_D`-uniform. -/
theorem isUDUniform_of_isUEUniform {F : CircuitFamily} {Z : Nat → Nat}
    (h : IsUEUniform F Z) : IsUDUniform F Z := by
  obtain ⟨M, cT, dT, hdet, hReg, hni, hdec⟩ := h
  have hReg7 : 7 ≤ M.numRegs := hReg
  let R' := M.numRegs + 1
  let rTag : Fin R' := ⟨1, by omega⟩
  let rPLen : Fin R' := ⟨4, by omega⟩
  let rTmp : Fin R' := ⟨M.numRegs, by omega⟩
  let rmap : Fin M.numRegs → Fin R' := fun r => ⟨r.1, by omega⟩
  have hinj : Function.Injective rmap := fun a b hab =>
    Fin.ext (by simpa [rmap] using congrArg Fin.val hab)
  let pref : List (Instr R') := [
    .branchZero rTag 8 1,
    .copy rTmp rTag 2,
    .dec rTmp 3,
    .branchZero rTmp 4 7,
    .branchZero rPLen 7 5,
    .copy rTmp rPLen 6,
    .dec rTmp 8,
    .reject,
    .branchZero rTmp 9 7
  ]
  let H : RuzzoATM := { numRegs := R', prog := pref ++ M.relocateProg rmap pref.length }
  have hplen9 : pref.length = 9 := rfl
  have hemb : EmbedsAt H M rmap 9 := by
    have hsplit : H.prog = pref ++ M.relocateProg rmap pref.length ++ [] := by simp [H]
    have hE := embedsAt_of_split (H := H) hinj pref [] hsplit
    rw [hplen9] at hE
    exact hE
  refine ⟨H, cT, dT + 9, ?_, by change queryArity ≤ R'; unfold queryArity; omega, ?_, ?_⟩
  · intro ins hins
    rcases List.mem_append.mp hins with hp | hm
    · simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · exact relocateProg_isDet hdet rmap pref.length ins hm
  · intro ins hins idx exp oob
    rcases List.mem_append.mp hins with hp | hm
    · simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · exact relocateProg_noInputReads hni rmap pref.length ins hm idx exp oob
  · intro q
    let n := q.inputLen
    let b := q.bitSize
    let x := List.replicate n false
    let tM := cT * (logBound Z n + b) + dT
    have hM := hdec q
    have hget : ∀ pc (hpc : pc < 9), H.prog[pc]? = pref[pc]? := fun pc hpc =>
      List.getElem?_append_left (by omega)
    have hstep_det : ∀ {pc : Nat} (hpc : pc < 9) {regs : Fin R' → Nat} {c' : Cfg R'},
        (⟨R', pref⟩ : RuzzoATM).stepNext x.length (pc, regs) = StepKind.det c' →
        ∀ t, (H.HaltsIn x (t + 1) (pc, regs) ↔ H.HaltsIn x t c') ∧
          H.eval x (t + 1) (pc, regs) = H.eval x t c' := by
      intro pc hpc regs c' hs t
      have hsH : H.stepNext x.length (pc, regs) = StepKind.det c' := by
        have hget' : (pref ++ M.relocateProg rmap pref.length)[pc]? = pref[pc]? :=
          List.getElem?_append_left (by omega)
        change (⟨R', pref ++ M.relocateProg rmap pref.length⟩ : RuzzoATM).stepNext x.length (pc, regs) = _
        unfold RuzzoATM.stepNext at hs ⊢; dsimp only at hs ⊢; rw [hget']
        cases h1 : pref[pc]? with
        | none => rw [h1] at hs; exact hs
        | some ins => rw [h1] at hs; cases ins <;> exact hs
      exact ⟨by simp only [RuzzoATM.HaltsIn, hsH], by simp only [RuzzoATM.eval, hsH]⟩
    have hrej : ∀ regs t, H.HaltsIn x (t + 1) (7, regs) ∧ H.eval x (t + 1) (7, regs) = false := by
      intro regs t
      have hs : H.stepNext x.length (7, regs) = StepKind.rej := by
        unfold RuzzoATM.stepNext
        change match H.prog[7]? with | _ => _ = _
        rw [hget 7 (by omega)]; rfl
      exact ⟨by unfold RuzzoATM.HaltsIn; rw [hs]; trivial, by unfold RuzzoATM.eval; rw [hs]⟩
    have hcall : ∀ regs : Fin R' → Nat,
        (fun r : Fin M.numRegs => regs (rmap r)) = (initQueryCfg M.numRegs q).2 →
        H.HaltsIn x tM (9, regs) ∧ H.eval x tM (9, regs) = extendedConnLang F Z q := by
      intro regs hregs
      have hc0 : (9 : Nat) = clampTarget M.prog.length 9 0 := by
        unfold clampTarget; split_ifs <;> omega
      rw [hc0, embed_haltsIn hemb, embed_eval hemb, hregs]
      exact hM
    have hne_plen_tmp : rPLen ≠ rTmp := fun hEq => by
      have := congrArg Fin.val hEq; simp [rPLen, rTmp] at this; omega
    have ht_le_2 : tM + 2 ≤ cT * (logBound Z n + b) + (dT + 9) := by dsimp only [tM]; omega
    have ht_le_6 : 6 ≤ cT * (logBound Z n + b) + (dT + 9) := by omega
    have ht_le_8 : tM + 8 ≤ cT * (logBound Z n + b) + (dT + 9) := by dsimp only [tM]; omega
    have ht_le_9 : 9 ≤ cT * (logBound Z n + b) + (dT + 9) := by omega
    have hstep0 : ∀ (regs : Fin R' → Nat) (t : Nat),
        (H.HaltsIn x (t + 1) (0, regs) ↔ H.HaltsIn x t (if regs rTag == 0 then 8 else 1, regs)) ∧
        H.eval x (t + 1) (0, regs) = H.eval x t (if regs rTag == 0 then 8 else 1, regs) :=
      fun regs t => hstep_det (by omega : 0 < 9) (regs := regs) rfl t
    have hstep1 : ∀ (regs : Fin R' → Nat) (t : Nat),
        (H.HaltsIn x (t + 1) (1, regs) ↔ H.HaltsIn x t (2, updateReg regs rTmp (regs rTag))) ∧
        H.eval x (t + 1) (1, regs) = H.eval x t (2, updateReg regs rTmp (regs rTag)) :=
      fun regs t => hstep_det (by omega : 1 < 9) (regs := regs) rfl t
    have hstep2 : ∀ (regs : Fin R' → Nat) (t : Nat),
        (H.HaltsIn x (t + 1) (2, regs) ↔ H.HaltsIn x t (3, updateReg regs rTmp (regs rTmp - 1))) ∧
        H.eval x (t + 1) (2, regs) = H.eval x t (3, updateReg regs rTmp (regs rTmp - 1)) :=
      fun regs t => hstep_det (by omega : 2 < 9) (regs := regs) rfl t
    have hstep3 : ∀ (regs : Fin R' → Nat) (t : Nat),
        (H.HaltsIn x (t + 1) (3, regs) ↔ H.HaltsIn x t (if regs rTmp == 0 then 4 else 7, regs)) ∧
        H.eval x (t + 1) (3, regs) = H.eval x t (if regs rTmp == 0 then 4 else 7, regs) :=
      fun regs t => hstep_det (by omega : 3 < 9) (regs := regs) rfl t
    have hstep4 : ∀ (regs : Fin R' → Nat) (t : Nat),
        (H.HaltsIn x (t + 1) (4, regs) ↔ H.HaltsIn x t (if regs rPLen == 0 then 7 else 5, regs)) ∧
        H.eval x (t + 1) (4, regs) = H.eval x t (if regs rPLen == 0 then 7 else 5, regs) :=
      fun regs t => hstep_det (by omega : 4 < 9) (regs := regs) rfl t
    have hstep5 : ∀ (regs : Fin R' → Nat) (t : Nat),
        (H.HaltsIn x (t + 1) (5, regs) ↔ H.HaltsIn x t (6, updateReg regs rTmp (regs rPLen))) ∧
        H.eval x (t + 1) (5, regs) = H.eval x t (6, updateReg regs rTmp (regs rPLen)) :=
      fun regs t => hstep_det (by omega : 5 < 9) (regs := regs) rfl t
    have hstep6 : ∀ (regs : Fin R' → Nat) (t : Nat),
        (H.HaltsIn x (t + 1) (6, regs) ↔ H.HaltsIn x t (8, updateReg regs rTmp (regs rTmp - 1))) ∧
        H.eval x (t + 1) (6, regs) = H.eval x t (8, updateReg regs rTmp (regs rTmp - 1)) :=
      fun regs t => hstep_det (by omega : 6 < 9) (regs := regs) rfl t
    have hstep8 : ∀ (regs : Fin R' → Nat) (t : Nat),
        (H.HaltsIn x (t + 1) (8, regs) ↔ H.HaltsIn x t (if regs rTmp == 0 then 9 else 7, regs)) ∧
        H.eval x (t + 1) (8, regs) = H.eval x t (if regs rTmp == 0 then 9 else 7, regs) :=
      fun regs t => hstep_det (by omega : 8 < 9) (regs := regs) rfl t
    cases q with
    | gateKind n' g k =>
      let regs0 := (initQueryCfg R' (.gateKind n' g k)).2
      have htag : regs0 rTag = 0 := by simp [regs0, initQueryCfg, rTag, encodeECQueryRegs, queryArity]
      have htmp0 : regs0 rTmp = 0 := by
        have hlt : ¬ (M.numRegs < queryArity) := by unfold queryArity; omega
        simp [regs0, initQueryCfg, rTmp, hlt]
      have hreg_eq : (fun r : Fin M.numRegs => regs0 (rmap r)) =
          (initQueryCfg M.numRegs (.gateKind n' g k)).2 := by
        funext r; simp [regs0, initQueryCfg, rmap]
      have hc := hcall regs0 hreg_eq
      have hRun : H.HaltsIn x (tM + 2) (0, regs0) ∧
          H.eval x (tM + 2) (0, regs0) = extendedConnLang F Z (.gateKind n' g k) := by
        have s0 := hstep0 regs0 (tM + 1)
        rw [s0.1, s0.2, htag]; simp only [beq_self_eq_true, ↓reduceIte]
        have s8 := hstep8 regs0 tM
        rw [s8.1, s8.2, htmp0]; simp only [beq_self_eq_true, ↓reduceIte]
        exact hc
      refine ⟨H.haltsIn_mono hRun.1 ht_le_2, ?_⟩
      exact (H.eval_eq_of_haltsIn hRun.1 ht_le_2).trans hRun.2
    | path n' g p h =>
      let regs0 := (initQueryCfg R' (.path n' g p h)).2
      have htag : regs0 rTag = 1 := by simp [regs0, initQueryCfg, rTag, encodeECQueryRegs, queryArity]
      have hplen : regs0 rPLen = p.length := by
        simp [regs0, initQueryCfg, rPLen, encodeECQueryRegs, queryArity]
      have hupd_ow : ∀ (f : Fin R' → Nat) a b,
          updateReg (updateReg f rTmp a) rTmp b = updateReg f rTmp b := fun f a b => by
        funext r; by_cases h : r = rTmp <;> simp [updateReg, h]
      cases p with
      | nil =>
        have hRun : H.HaltsIn x 6 (0, regs0) ∧ H.eval x 6 (0, regs0) = false := by
          have s0 := hstep0 regs0 5
          rw [s0.1, s0.2, htag]; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          have s1 := hstep1 regs0 4; rw [s1.1, s1.2, htag]
          have s2 := hstep2 (updateReg regs0 rTmp 1) 3
          rw [s2.1, s2.2, updateReg_same, hupd_ow, Nat.sub_self]
          have s3 := hstep3 (updateReg regs0 rTmp 0) 2
          rw [s3.1, s3.2, updateReg_same]; simp only [beq_self_eq_true, ↓reduceIte]
          have s4 := hstep4 (updateReg regs0 rTmp 0) 1
          rw [s4.1, s4.2, updateReg_ne _ hne_plen_tmp, hplen]
          simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]; exact hrej _ 0
        exact ⟨H.haltsIn_mono hRun.1 ht_le_6, (H.eval_eq_of_haltsIn hRun.1 ht_le_6).trans hRun.2⟩
      | cons d ds =>
        cases ds with
        | nil =>
          have hregs' : (fun r : Fin M.numRegs => updateReg regs0 rTmp 0 (rmap r)) =
              (initQueryCfg M.numRegs (.path n' g [d] h)).2 := by
            funext r
            have hne : rmap r ≠ rTmp := fun hEq => by
              have := congrArg Fin.val hEq; simp [rmap, rTmp] at this; omega
            simp [regs0, updateReg_ne _ hne, initQueryCfg, rmap]
          have hc := hcall _ hregs'
          have hRun : H.HaltsIn x (tM + 8) (0, regs0) ∧
              H.eval x (tM + 8) (0, regs0) = extendedConnLang F Z (.path n' g [d] h) := by
            have s0 := hstep0 regs0 (tM + 7)
            rw [s0.1, s0.2, htag]; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
            have s1 := hstep1 regs0 (tM + 6); rw [s1.1, s1.2, htag]
            have s2 := hstep2 (updateReg regs0 rTmp 1) (tM + 5)
            rw [s2.1, s2.2, updateReg_same, hupd_ow, Nat.sub_self]
            have s3 := hstep3 (updateReg regs0 rTmp 0) (tM + 4)
            rw [s3.1, s3.2, updateReg_same]; simp only [beq_self_eq_true, ↓reduceIte]
            have s4 := hstep4 (updateReg regs0 rTmp 0) (tM + 3)
            rw [s4.1, s4.2, updateReg_ne _ hne_plen_tmp, hplen]
            simp only [List.length_singleton, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
            have s5 := hstep5 (updateReg regs0 rTmp 0) (tM + 2)
            rw [s5.1, s5.2, updateReg_ne _ hne_plen_tmp, hplen, hupd_ow, List.length_singleton]
            have s6 := hstep6 (updateReg regs0 rTmp 1) (tM + 1)
            rw [s6.1, s6.2, updateReg_same, hupd_ow, Nat.sub_self]
            have s8 := hstep8 (updateReg regs0 rTmp 0) tM
            rw [s8.1, s8.2, updateReg_same]; simp only [beq_self_eq_true, ↓reduceIte]; exact hc
          refine ⟨H.haltsIn_mono hRun.1 ht_le_8, ?_⟩
          have hev := (H.eval_eq_of_haltsIn hRun.1 ht_le_8).trans hRun.2
          have hEq := directConnLang_eq_extendedConnLang_toEC F Z (.edge n' g d h)
          exact hev.trans (by simpa [liftDCPred, DCQuery.toEC] using hEq.symm)
        | cons d₂ ds₂ =>
          have hRun : H.HaltsIn x 9 (0, regs0) ∧ H.eval x 9 (0, regs0) = false := by
            have s0 := hstep0 regs0 8
            rw [s0.1, s0.2, htag]; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
            have s1 := hstep1 regs0 7; rw [s1.1, s1.2, htag]
            have s2 := hstep2 (updateReg regs0 rTmp 1) 6
            rw [s2.1, s2.2, updateReg_same, hupd_ow, Nat.sub_self]
            have s3 := hstep3 (updateReg regs0 rTmp 0) 5
            rw [s3.1, s3.2, updateReg_same]; simp only [beq_self_eq_true, ↓reduceIte]
            have s4 := hstep4 (updateReg regs0 rTmp 0) 4
            rw [s4.1, s4.2, updateReg_ne _ hne_plen_tmp, hplen]
            simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
            have s5 := hstep5 (updateReg regs0 rTmp 0) 3
            rw [s5.1, s5.2, updateReg_ne _ hne_plen_tmp, hplen, hupd_ow]
            have s6 := hstep6 (updateReg regs0 rTmp (d :: d₂ :: ds₂).length) 2
            rw [s6.1, s6.2, updateReg_same, hupd_ow, List.length_cons, Nat.add_sub_cancel]
            have s8 := hstep8 (updateReg regs0 rTmp (d₂ :: ds₂).length) 1
            rw [s8.1, s8.2, updateReg_same]
            simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
            exact hrej _ 0
          exact ⟨H.haltsIn_mono hRun.1 ht_le_9, (H.eval_eq_of_haltsIn hRun.1 ht_le_9).trans hRun.2⟩

/-- **Hierarchy Step 2 (`U_D ⊆ U_BC`):** Every `U_D`-uniform circuit family is Borodin–Cook logspace uniform. -/
theorem isUBCUniform_of_isUDUniform {F : CircuitFamily} {Z : Nat → Nat}
    (h : IsUDUniform F Z) : IsUBCUniform F Z :=
  queryInDTIME_subset_queryInDSPACE h

/-- **Hierarchy Corollary (`U_E ⊆ U_BC`):** Every `U_E`-uniform circuit family is Borodin–Cook logspace uniform. -/
theorem isUBCUniform_of_isUEUniform {F : CircuitFamily} {Z : Nat → Nat}
    (h : IsUEUniform F Z) : IsUBCUniform F Z :=
  isUBCUniform_of_isUDUniform (isUDUniform_of_isUEUniform h)

/-- **Hierarchy Step 3 (`U_E ⊆ U_E^*` for `log Z ≤ O(T)`):** Every `U_E`-uniform family is `U_E^*`-uniform
whenever depth `T(n)` is at least `Ω(log Z(n))`. -/
theorem isUEStarUniform_of_isUEUniform {F : CircuitFamily} {Z T : Nat → Nat}
    (hT : ∃ a b, ∀ n, logBound Z n ≤ a * T n + b)
    (h : IsUEUniform F Z) : IsUEStarUniform F Z T := by
  have hat := queryInDTIME_subset_queryInATISP h
  obtain ⟨M, cT, dT, cS, dS, hReg, hni, hdec⟩ := hat
  obtain ⟨a, b, hT⟩ := hT
  refine ⟨M, cT * max a 1, cT * b + dT, cS, dS, hReg, hni, ?_⟩
  intro q
  obtain ⟨hh, hsb, hev⟩ := hdec q
  have hle : cT * (logBound Z q.inputLen + q.bitSize) + dT ≤
      cT * max a 1 * (T q.inputLen + q.bitSize) + (cT * b + dT) := by
    have h1 := hT q.inputLen
    have h2 : a * T q.inputLen ≤ max a 1 * T q.inputLen :=
      Nat.mul_le_mul_right _ (le_max_left a 1)
    have h3 : q.bitSize ≤ max a 1 * q.bitSize :=
      Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by omega) (le_max_right a 1))
    have h4 : logBound Z q.inputLen + q.bitSize ≤
        max a 1 * (T q.inputLen + q.bitSize) + b := by
      rw [Nat.mul_add]; omega
    have h5 : cT * (logBound Z q.inputLen + q.bitSize) ≤
        cT * max a 1 * (T q.inputLen + q.bitSize) + cT * b :=
      calc cT * (logBound Z q.inputLen + q.bitSize)
          ≤ cT * (max a 1 * (T q.inputLen + q.bitSize) + b) := Nat.mul_le_mul_left cT h4
        _ = cT * (max a 1 * (T q.inputLen + q.bitSize)) + cT * b := Nat.mul_add _ _ _
        _ = cT * max a 1 * (T q.inputLen + q.bitSize) + cT * b := by rw [Nat.mul_assoc]
    omega
  exact ⟨M.haltsIn_mono hh hle, M.spaceBoundedRun_mono_fuel_of_haltsIn hh hsb hle,
    (M.eval_eq_of_haltsIn hh hle).trans hev⟩

/-! ## Section 9: Reusable `O(S)` Bit-Register Gadgets -/

/-- Deterministic `O(S)` equality-comparison block (10 instructions starting at `off`). -/
def cmpEqBlock {R : Nat} (r₁ r₂ tmp₁ tmp₂ : Fin R) (off qEq qNe : Nat) : List (Instr R) := [
  .copy tmp₁ r₁ (off + 1),
  .copy tmp₂ r₂ (off + 2),
  .branchZero tmp₁ (off + 3) (off + 4),
  .branchZero tmp₂ qEq qNe,
  .branchZero tmp₂ qNe (off + 5),
  .branchOdd tmp₁ (off + 6) (off + 7),
  .branchOdd tmp₂ (off + 8) qNe,
  .branchOdd tmp₂ qNe (off + 8),
  .shr tmp₁ (off + 9),
  .shr tmp₂ (off + 2)
]

/-- Deterministic `O(S)` bit-width block (5 instructions starting at `off`). -/
def bitWidthBlock {R : Nat} (src dst tmp : Fin R) (off qDone : Nat) : List (Instr R) := [
  .copy tmp src (off + 1),
  .setConst dst 1 (off + 2),
  .shr tmp (off + 3),
  .branchZero tmp qDone (off + 4),
  .inc dst (off + 2)
]

/-- Existential `O(k)` bit-guessing block (7 instructions starting at `off`). -/
def guessBitsBlock {R : Nat} (dst cnt tmp : Fin R) (off qDone : Nat) : List (Instr R) := [
  .setConst dst 0 (off + 1),
  .copy tmp cnt (off + 2),
  .branchZero tmp qDone (off + 3),
  .dec tmp (off + 4),
  .branchExist (off + 5) (off + 6),
  .shlBit dst false (off + 2),
  .shlBit dst true (off + 2)
]

/-- Deterministic `O(S)` strict less-than block (13 instructions starting at `off`). -/
def cmpLtBlock {R : Nat} (r₁ r₂ tmp₁ tmp₂ flag : Fin R) (off qLt qGe : Nat) : List (Instr R) := [
  .copy tmp₁ r₁ (off + 1),
  .copy tmp₂ r₂ (off + 2),
  .setConst flag 0 (off + 3),
  .branchZero tmp₁ (off + 4) (off + 6),
  .branchZero tmp₂ (off + 5) (off + 6),
  .branchZero flag qGe qLt,
  .branchOdd tmp₁ (off + 7) (off + 8),
  .branchOdd tmp₂ (off + 11) (off + 9),
  .branchOdd tmp₂ (off + 10) (off + 11),
  .setConst flag 1 (off + 11),
  .setConst flag 0 (off + 11),
  .shr tmp₁ (off + 12),
  .shr tmp₂ (off + 3)
]

/-- Deterministic `O(k)` bit-reversing peel block (7 instructions starting at `off`). -/
def peelRevBitsBlock {R : Nat} (src dst cnt tmp : Fin R) (off qDone : Nat) : List (Instr R) := [
  .copy tmp cnt (off + 1),
  .branchZero tmp qDone (off + 2),
  .dec tmp (off + 3),
  .branchOdd src (off + 4) (off + 5),
  .shlBit dst false (off + 6),
  .shlBit dst true (off + 6),
  .shr src (off + 1)
]

/-! ## Section 10: Boolean Circuit Closure (`¬`, `∧`, `∨`, Composition) & Uniformity Closure -/

/-- Negation circuit `¬C`: places a `NOT` gate at `0` pointing to `1`, shifting `C`'s gates by `+ 1`. -/
def negCircuit {n : Nat} (C : RuzzoCircuit n) : RuzzoCircuit n where
  size := C.size + 1
  size_pos := by omega
  gate := fun g =>
    match g with
    | 0 => ⟨.notGate, 1, 0⟩
    | k + 1 =>
      let gt := C.gate k
      ⟨gt.kind, gt.left + 1, gt.right + 1⟩
  acyclic := by
    intro g hg
    cases g with
    | zero =>
      dsimp only
      exact ⟨by omega, by have := C.size_pos; omega⟩
    | succ k =>
      have hk : k < C.size := by omega
      have ha := C.acyclic k hk
      dsimp only
      cases hkind : (C.gate k).kind <;> rw [hkind] at ha
      · trivial
      · trivial
      · exact ha
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩

/-- Gate-by-gate evaluation of `negCircuit C` at shifted indices `k + 1`. -/
theorem negCircuit_evalGate_succ {n : Nat} (C : RuzzoCircuit n) (x : Fin n → Bool) (k : Nat) :
    (negCircuit C).evalGate x (k + 1) = C.evalGate x k := by
  suffices ∀ m k, C.size - k ≤ m → (negCircuit C).evalGate x (k + 1) = C.evalGate x k from
    this (C.size - k) k (le_refl _)
  intro m
  induction m with
  | zero =>
    intro k hle
    have hk : ¬ k < C.size := by omega
    have hk1 : ¬ k + 1 < (negCircuit C).size := by simp [negCircuit]; omega
    rw [(negCircuit C).evalGate_of_ge x hk1, C.evalGate_of_ge x hk]
  | succ m ih =>
    intro k hle
    by_cases hk : k < C.size
    · have hk1 : k + 1 < (negCircuit C).size := by simp [negCircuit]; omega
      have ha := C.acyclic k hk
      cases hkind : (C.gate k).kind with
      | constFalse =>
        rw [RuzzoCircuit.evalGate_constFalse _ _ hk1 hkind, RuzzoCircuit.evalGate_constFalse _ _ hk hkind]
      | constTrue =>
        rw [RuzzoCircuit.evalGate_constTrue _ _ hk1 hkind, RuzzoCircuit.evalGate_constTrue _ _ hk hkind]
      | input i =>
        rw [hkind] at ha
        rw [RuzzoCircuit.evalGate_input _ _ hk1 hkind ha, RuzzoCircuit.evalGate_input _ _ hk hkind ha]
      | notGate =>
        rw [hkind] at ha
        rw [RuzzoCircuit.evalGate_not _ _ hk1 hkind, RuzzoCircuit.evalGate_not _ _ hk hkind]
        have hl : ((negCircuit C).gate (k + 1)).left = (C.gate k).left + 1 := rfl
        rw [hl, ih (C.gate k).left (by omega)]
      | andGate =>
        rw [hkind] at ha
        rw [RuzzoCircuit.evalGate_and _ _ hk1 hkind, RuzzoCircuit.evalGate_and _ _ hk hkind]
        have hl : ((negCircuit C).gate (k + 1)).left = (C.gate k).left + 1 := rfl
        have hr : ((negCircuit C).gate (k + 1)).right = (C.gate k).right + 1 := rfl
        rw [hl, hr, ih (C.gate k).left (by omega), ih (C.gate k).right (by omega)]
      | orGate =>
        rw [hkind] at ha
        rw [RuzzoCircuit.evalGate_or _ _ hk1 hkind, RuzzoCircuit.evalGate_or _ _ hk hkind]
        have hl : ((negCircuit C).gate (k + 1)).left = (C.gate k).left + 1 := rfl
        have hr : ((negCircuit C).gate (k + 1)).right = (C.gate k).right + 1 := rfl
        rw [hl, hr, ih (C.gate k).left (by omega), ih (C.gate k).right (by omega)]
    · have hk1 : ¬ k + 1 < (negCircuit C).size := by simp [negCircuit]; omega
      rw [(negCircuit C).evalGate_of_ge x hk1, C.evalGate_of_ge x hk]

/-- `negCircuit C` computes `!(C.eval x)`. -/
theorem negCircuit_eval {n : Nat} (C : RuzzoCircuit n) (x : Fin n → Bool) :
    (negCircuit C).eval x = !(C.eval x) := by
  unfold RuzzoCircuit.eval
  rw [RuzzoCircuit.evalGate_not _ _ (negCircuit C).size_pos rfl]
  have hl : ((negCircuit C).gate 0).left = 1 := rfl
  rw [hl]
  exact congrArg (!·) (negCircuit_evalGate_succ C x 0)

/-- Depth of `negCircuit C` equals `C.depth + 1`. -/
theorem negCircuit_depth {n : Nat} (C : RuzzoCircuit n) : (negCircuit C).depth = C.depth + 1 := by
  have haux : ∀ m k, C.size - k ≤ m → (negCircuit C).gateDepth (k + 1) = C.gateDepth k := by
    intro m
    induction m with
    | zero =>
      intro k hle
      have hk : ¬ k < C.size := by omega
      have hk1 : ¬ k + 1 < (negCircuit C).size := by simp [negCircuit]; omega
      rw [(negCircuit C).gateDepth_of_ge hk1, C.gateDepth_of_ge hk]
    | succ m ih =>
      intro k hle
      by_cases hk : k < C.size
      · have hk1 : k + 1 < (negCircuit C).size := by simp [negCircuit]; omega
        have ha := C.acyclic k hk
        cases hkind : (C.gate k).kind with
        | constFalse =>
          rw [(negCircuit C).gateDepth_leaf hk1 (Or.inl hkind), C.gateDepth_leaf hk (Or.inl hkind)]
        | constTrue =>
          rw [(negCircuit C).gateDepth_leaf hk1 (Or.inr (Or.inl hkind)),
            C.gateDepth_leaf hk (Or.inr (Or.inl hkind))]
        | input i =>
          rw [(negCircuit C).gateDepth_leaf hk1 (Or.inr (Or.inr ⟨i, hkind⟩)),
            C.gateDepth_leaf hk (Or.inr (Or.inr ⟨i, hkind⟩))]
        | notGate =>
          rw [hkind] at ha
          rw [(negCircuit C).gateDepth_not hk1 hkind, C.gateDepth_not hk hkind]
          have hl : ((negCircuit C).gate (k + 1)).left = (C.gate k).left + 1 := rfl
          rw [hl, ih (C.gate k).left (by omega)]
        | andGate =>
          rw [hkind] at ha
          rw [(negCircuit C).gateDepth_and hk1 hkind, C.gateDepth_and hk hkind]
          have hl : ((negCircuit C).gate (k + 1)).left = (C.gate k).left + 1 := rfl
          have hr : ((negCircuit C).gate (k + 1)).right = (C.gate k).right + 1 := rfl
          rw [hl, hr, ih (C.gate k).left (by omega), ih (C.gate k).right (by omega)]
        | orGate =>
          rw [hkind] at ha
          rw [(negCircuit C).gateDepth_or hk1 hkind, C.gateDepth_or hk hkind]
          have hl : ((negCircuit C).gate (k + 1)).left = (C.gate k).left + 1 := rfl
          have hr : ((negCircuit C).gate (k + 1)).right = (C.gate k).right + 1 := rfl
          rw [hl, hr, ih (C.gate k).left (by omega), ih (C.gate k).right (by omega)]
      · have hk1 : ¬ k + 1 < (negCircuit C).size := by simp [negCircuit]; omega
        rw [(negCircuit C).gateDepth_of_ge hk1, C.gateDepth_of_ge hk]
  unfold RuzzoCircuit.depth
  rw [(negCircuit C).gateDepth_not (negCircuit C).size_pos rfl]
  have hl : ((negCircuit C).gate 0).left = 1 := rfl
  rw [hl, haux (C.size - 0) 0 (le_refl _)]

/-- Binary combination circuit (`AND` or `OR`) interleaving `C₁` on odd indices `2k+1` and `C₂` on
even positive indices `2k+2`, with root at gate `0`. -/
def binOpCircuit {n : Nat} (isAnd : Bool) (C₁ C₂ : RuzzoCircuit n) : RuzzoCircuit n where
  size := 2 * max C₁.size C₂.size + 1
  size_pos := by omega
  gate := fun g =>
    match g with
    | 0 => ⟨if isAnd then .andGate else .orGate, 1, 2⟩
    | g' + 1 =>
      if g' % 2 == 0 then
        let k := g' / 2
        if k < C₁.size then
          let gt := C₁.gate k
          ⟨gt.kind, 2 * gt.left + 1, 2 * gt.right + 1⟩
        else ⟨.constFalse, 0, 0⟩
      else
        let k := g' / 2
        if k < C₂.size then
          let gt := C₂.gate k
          ⟨gt.kind, 2 * gt.left + 2, 2 * gt.right + 2⟩
        else ⟨.constFalse, 0, 0⟩
  acyclic := by
    intro g hg
    cases g with
    | zero =>
      have h1 := C₁.size_pos; have h2 := C₂.size_pos
      cases isAnd <;> simp <;> omega
    | succ g' =>
      dsimp only
      split_ifs with hpar hk₁ hk₂
      · have hmod : g' % 2 = 0 := by simpa using hpar
        have hmax1 : C₁.size ≤ max C₁.size C₂.size := le_max_left _ _
        have ha := C₁.acyclic (g' / 2) hk₁
        have heq : 2 * (g' / 2) = g' := by omega
        cases hkind : (C₁.gate (g' / 2)).kind with
        | constFalse => trivial
        | constTrue => trivial
        | input i => simp only [hkind] at ha; exact ha
        | notGate => simp only [hkind] at ha; rcases ha with ⟨h1, h2⟩; dsimp only; exact ⟨by omega, by omega⟩
        | andGate =>
          simp only [hkind] at ha; rcases ha with ⟨h1, h2, h3, h4⟩; dsimp only
          exact ⟨by omega, by omega, by omega, by omega⟩
        | orGate =>
          simp only [hkind] at ha; rcases ha with ⟨h1, h2, h3, h4⟩; dsimp only
          exact ⟨by omega, by omega, by omega, by omega⟩
      · trivial
      · have hmod : g' % 2 = 1 := by simp at hpar; omega
        have hmax2 : C₂.size ≤ max C₁.size C₂.size := le_max_right _ _
        have ha := C₂.acyclic (g' / 2) hk₂
        have heq : 2 * (g' / 2) + 1 = g' := by omega
        cases hkind : (C₂.gate (g' / 2)).kind with
        | constFalse => trivial
        | constTrue => trivial
        | input i => simp only [hkind] at ha; exact ha
        | notGate => simp only [hkind] at ha; rcases ha with ⟨h1, h2⟩; dsimp only; exact ⟨by omega, by omega⟩
        | andGate =>
          simp only [hkind] at ha; rcases ha with ⟨h1, h2, h3, h4⟩; dsimp only
          exact ⟨by omega, by omega, by omega, by omega⟩
        | orGate =>
          simp only [hkind] at ha; rcases ha with ⟨h1, h2, h3, h4⟩; dsimp only
          exact ⟨by omega, by omega, by omega, by omega⟩
      · trivial

/-- Conjunction circuit `C₁ ∧ C₂`. -/
def andCircuit {n : Nat} (C₁ C₂ : RuzzoCircuit n) : RuzzoCircuit n := binOpCircuit true C₁ C₂

/-- Disjunction circuit `C₁ ∨ C₂`. -/
def orCircuit {n : Nat} (C₁ C₂ : RuzzoCircuit n) : RuzzoCircuit n := binOpCircuit false C₁ C₂

private theorem binOpCircuit_evalGate_left {n : Nat} (isAnd : Bool) (C₁ C₂ : RuzzoCircuit n)
    (x : Fin n → Bool) (k : Nat) (hk : k < C₁.size) :
    (binOpCircuit isAnd C₁ C₂).evalGate x (2 * k + 1) = C₁.evalGate x k := by
  suffices ∀ m k, k < C₁.size → C₁.size - k ≤ m →
      (binOpCircuit isAnd C₁ C₂).evalGate x (2 * k + 1) = C₁.evalGate x k from
    this (C₁.size - k) k hk (le_refl _)
  intro m
  induction m with
  | zero => intro k hk hle; omega
  | succ m ih =>
    intro k hk hle
    have hlt : 2 * k + 1 < (binOpCircuit isAnd C₁ C₂).size := by simp [binOpCircuit]; omega
    have hgate : (binOpCircuit isAnd C₁ C₂).gate (2 * k + 1) =
        ⟨(C₁.gate k).kind, 2 * (C₁.gate k).left + 1, 2 * (C₁.gate k).right + 1⟩ := by
      simp [binOpCircuit, hk]
    have ha := C₁.acyclic k hk
    cases hkind : (C₁.gate k).kind with
    | constFalse =>
      rw [RuzzoCircuit.evalGate_constFalse _ _ hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_constFalse _ _ hk hkind]
    | constTrue =>
      rw [RuzzoCircuit.evalGate_constTrue _ _ hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_constTrue _ _ hk hkind]
    | input i =>
      rw [hkind] at ha
      rw [RuzzoCircuit.evalGate_input _ _ hlt (by rw [hgate]; exact hkind) ha,
        RuzzoCircuit.evalGate_input _ _ hk hkind ha]
    | notGate =>
      rw [hkind] at ha
      rw [RuzzoCircuit.evalGate_not _ _ hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_not _ _ hk hkind, hgate]
      simp only; rw [ih _ ha.2 (by omega)]
    | andGate =>
      rw [hkind] at ha
      rw [RuzzoCircuit.evalGate_and _ _ hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_and _ _ hk hkind, hgate]
      simp only; rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]
    | orGate =>
      rw [hkind] at ha
      rw [RuzzoCircuit.evalGate_or _ _ hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_or _ _ hk hkind, hgate]
      simp only; rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]

private theorem binOpCircuit_evalGate_right {n : Nat} (isAnd : Bool) (C₁ C₂ : RuzzoCircuit n)
    (x : Fin n → Bool) (k : Nat) (hk : k < C₂.size) :
    (binOpCircuit isAnd C₁ C₂).evalGate x (2 * k + 2) = C₂.evalGate x k := by
  suffices ∀ m k, k < C₂.size → C₂.size - k ≤ m →
      (binOpCircuit isAnd C₁ C₂).evalGate x (2 * k + 2) = C₂.evalGate x k from
    this (C₂.size - k) k hk (le_refl _)
  intro m
  induction m with
  | zero => intro k hk hle; omega
  | succ m ih =>
    intro k hk hle
    have hlt : 2 * k + 2 < (binOpCircuit isAnd C₁ C₂).size := by simp [binOpCircuit]; omega
    have hgate : (binOpCircuit isAnd C₁ C₂).gate (2 * k + 2) =
        ⟨(C₂.gate k).kind, 2 * (C₂.gate k).left + 2, 2 * (C₂.gate k).right + 2⟩ := by
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      show (if (2 * k + 1) % 2 == 0 then _ else _) = _
      simp [hmod, hdiv, hk]
    have ha := C₂.acyclic k hk
    cases hkind : (C₂.gate k).kind with
    | constFalse =>
      rw [RuzzoCircuit.evalGate_constFalse _ _ hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_constFalse _ _ hk hkind]
    | constTrue =>
      rw [RuzzoCircuit.evalGate_constTrue _ _ hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_constTrue _ _ hk hkind]
    | input i =>
      rw [hkind] at ha
      rw [RuzzoCircuit.evalGate_input _ _ hlt (by rw [hgate]; exact hkind) ha,
        RuzzoCircuit.evalGate_input _ _ hk hkind ha]
    | notGate =>
      rw [hkind] at ha
      rw [RuzzoCircuit.evalGate_not _ _ hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_not _ _ hk hkind, hgate]
      simp only; rw [ih _ ha.2 (by omega)]
    | andGate =>
      rw [hkind] at ha
      rw [RuzzoCircuit.evalGate_and _ _ hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_and _ _ hk hkind, hgate]
      simp only; rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]
    | orGate =>
      rw [hkind] at ha
      rw [RuzzoCircuit.evalGate_or _ _ hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_or _ _ hk hkind, hgate]
      simp only; rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]

/-- `andCircuit C₁ C₂` computes `C₁.eval x && C₂.eval x`. -/
theorem andCircuit_eval {n : Nat} (C₁ C₂ : RuzzoCircuit n) (x : Fin n → Bool) :
    (andCircuit C₁ C₂).eval x = (C₁.eval x && C₂.eval x) := by
  unfold RuzzoCircuit.eval andCircuit
  rw [RuzzoCircuit.evalGate_and _ _ (binOpCircuit true C₁ C₂).size_pos rfl]
  have hl : ((binOpCircuit true C₁ C₂).gate 0).left = 1 := rfl
  have hr : ((binOpCircuit true C₁ C₂).gate 0).right = 2 := rfl
  rw [hl, hr]
  have h1 := binOpCircuit_evalGate_left true C₁ C₂ x 0 C₁.size_pos
  have h2 := binOpCircuit_evalGate_right true C₁ C₂ x 0 C₂.size_pos
  simpa using congrArg₂ (· && ·) h1 h2

/-- `orCircuit C₁ C₂` computes `C₁.eval x || C₂.eval x`. -/
theorem orCircuit_eval {n : Nat} (C₁ C₂ : RuzzoCircuit n) (x : Fin n → Bool) :
    (orCircuit C₁ C₂).eval x = (C₁.eval x || C₂.eval x) := by
  unfold RuzzoCircuit.eval orCircuit
  rw [RuzzoCircuit.evalGate_or _ _ (binOpCircuit false C₁ C₂).size_pos rfl]
  have hl : ((binOpCircuit false C₁ C₂).gate 0).left = 1 := rfl
  have hr : ((binOpCircuit false C₁ C₂).gate 0).right = 2 := rfl
  rw [hl, hr]
  have h1 := binOpCircuit_evalGate_left false C₁ C₂ x 0 C₁.size_pos
  have h2 := binOpCircuit_evalGate_right false C₁ C₂ x 0 C₂.size_pos
  simpa using congrArg₂ (· || ·) h1 h2

private theorem binOpCircuit_gateDepth_left {n : Nat} (isAnd : Bool) (C₁ C₂ : RuzzoCircuit n)
    (k : Nat) (hk : k < C₁.size) :
    (binOpCircuit isAnd C₁ C₂).gateDepth (2 * k + 1) = C₁.gateDepth k := by
  suffices ∀ m k, k < C₁.size → C₁.size - k ≤ m →
      (binOpCircuit isAnd C₁ C₂).gateDepth (2 * k + 1) = C₁.gateDepth k from
    this (C₁.size - k) k hk (le_refl _)
  intro m
  induction m with
  | zero => intro k hk hle; omega
  | succ m ih =>
    intro k hk hle
    have hlt : 2 * k + 1 < (binOpCircuit isAnd C₁ C₂).size := by simp [binOpCircuit]; omega
    have hgate : (binOpCircuit isAnd C₁ C₂).gate (2 * k + 1) =
        ⟨(C₁.gate k).kind, 2 * (C₁.gate k).left + 1, 2 * (C₁.gate k).right + 1⟩ := by
      simp [binOpCircuit, hk]
    have ha := C₁.acyclic k hk
    cases hkind : (C₁.gate k).kind with
    | constFalse =>
      rw [(binOpCircuit isAnd C₁ C₂).gateDepth_leaf hlt (Or.inl (by rw [hgate]; exact hkind)),
        C₁.gateDepth_leaf hk (Or.inl hkind)]
    | constTrue =>
      rw [(binOpCircuit isAnd C₁ C₂).gateDepth_leaf hlt (Or.inr (Or.inl (by rw [hgate]; exact hkind))),
        C₁.gateDepth_leaf hk (Or.inr (Or.inl hkind))]
    | input i =>
      rw [(binOpCircuit isAnd C₁ C₂).gateDepth_leaf hlt
          (Or.inr (Or.inr ⟨i, by rw [hgate]; exact hkind⟩)),
        C₁.gateDepth_leaf hk (Or.inr (Or.inr ⟨i, hkind⟩))]
    | notGate =>
      rw [hkind] at ha
      rw [(binOpCircuit isAnd C₁ C₂).gateDepth_not hlt (by rw [hgate]; exact hkind),
        C₁.gateDepth_not hk hkind, hgate]
      simp only; rw [ih _ ha.2 (by omega)]
    | andGate =>
      rw [hkind] at ha
      rw [(binOpCircuit isAnd C₁ C₂).gateDepth_and hlt (by rw [hgate]; exact hkind),
        C₁.gateDepth_and hk hkind, hgate]
      simp only; rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]
    | orGate =>
      rw [hkind] at ha
      rw [(binOpCircuit isAnd C₁ C₂).gateDepth_or hlt (by rw [hgate]; exact hkind),
        C₁.gateDepth_or hk hkind, hgate]
      simp only; rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]

private theorem binOpCircuit_gateDepth_right {n : Nat} (isAnd : Bool) (C₁ C₂ : RuzzoCircuit n)
    (k : Nat) (hk : k < C₂.size) :
    (binOpCircuit isAnd C₁ C₂).gateDepth (2 * k + 2) = C₂.gateDepth k := by
  suffices ∀ m k, k < C₂.size → C₂.size - k ≤ m →
      (binOpCircuit isAnd C₁ C₂).gateDepth (2 * k + 2) = C₂.gateDepth k from
    this (C₂.size - k) k hk (le_refl _)
  intro m
  induction m with
  | zero => intro k hk hle; omega
  | succ m ih =>
    intro k hk hle
    have hlt : 2 * k + 2 < (binOpCircuit isAnd C₁ C₂).size := by simp [binOpCircuit]; omega
    have hgate : (binOpCircuit isAnd C₁ C₂).gate (2 * k + 2) =
        ⟨(C₂.gate k).kind, 2 * (C₂.gate k).left + 2, 2 * (C₂.gate k).right + 2⟩ := by
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      show (if (2 * k + 1) % 2 == 0 then _ else _) = _
      simp [hmod, hdiv, hk]
    have ha := C₂.acyclic k hk
    cases hkind : (C₂.gate k).kind with
    | constFalse =>
      rw [(binOpCircuit isAnd C₁ C₂).gateDepth_leaf hlt (Or.inl (by rw [hgate]; exact hkind)),
        C₂.gateDepth_leaf hk (Or.inl hkind)]
    | constTrue =>
      rw [(binOpCircuit isAnd C₁ C₂).gateDepth_leaf hlt (Or.inr (Or.inl (by rw [hgate]; exact hkind))),
        C₂.gateDepth_leaf hk (Or.inr (Or.inl hkind))]
    | input i =>
      rw [(binOpCircuit isAnd C₁ C₂).gateDepth_leaf hlt
          (Or.inr (Or.inr ⟨i, by rw [hgate]; exact hkind⟩)),
        C₂.gateDepth_leaf hk (Or.inr (Or.inr ⟨i, hkind⟩))]
    | notGate =>
      rw [hkind] at ha
      rw [(binOpCircuit isAnd C₁ C₂).gateDepth_not hlt (by rw [hgate]; exact hkind),
        C₂.gateDepth_not hk hkind, hgate]
      simp only; rw [ih _ ha.2 (by omega)]
    | andGate =>
      rw [hkind] at ha
      rw [(binOpCircuit isAnd C₁ C₂).gateDepth_and hlt (by rw [hgate]; exact hkind),
        C₂.gateDepth_and hk hkind, hgate]
      simp only; rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]
    | orGate =>
      rw [hkind] at ha
      rw [(binOpCircuit isAnd C₁ C₂).gateDepth_or hlt (by rw [hgate]; exact hkind),
        C₂.gateDepth_or hk hkind, hgate]
      simp only; rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]

/-- Depth of `andCircuit C₁ C₂` equals `max C₁.depth C₂.depth + 1`. -/
theorem andCircuit_depth {n : Nat} (C₁ C₂ : RuzzoCircuit n) :
    (andCircuit C₁ C₂).depth = max C₁.depth C₂.depth + 1 := by
  unfold RuzzoCircuit.depth andCircuit
  rw [(binOpCircuit true C₁ C₂).gateDepth_and (binOpCircuit true C₁ C₂).size_pos rfl]
  have hl : ((binOpCircuit true C₁ C₂).gate 0).left = 1 := rfl
  have hr : ((binOpCircuit true C₁ C₂).gate 0).right = 2 := rfl
  rw [hl, hr]
  have h1 := binOpCircuit_gateDepth_left true C₁ C₂ 0 C₁.size_pos
  have h2 := binOpCircuit_gateDepth_right true C₁ C₂ 0 C₂.size_pos
  simp only [Nat.mul_zero, Nat.zero_add] at h1 h2
  rw [h1, h2]

/-- Depth of `orCircuit C₁ C₂` equals `max C₁.depth C₂.depth + 1`. -/
theorem orCircuit_depth {n : Nat} (C₁ C₂ : RuzzoCircuit n) :
    (orCircuit C₁ C₂).depth = max C₁.depth C₂.depth + 1 := by
  unfold RuzzoCircuit.depth orCircuit
  rw [(binOpCircuit false C₁ C₂).gateDepth_or (binOpCircuit false C₁ C₂).size_pos rfl]
  have hl : ((binOpCircuit false C₁ C₂).gate 0).left = 1 := rfl
  have hr : ((binOpCircuit false C₁ C₂).gate 0).right = 2 := rfl
  rw [hl, hr]
  have h1 := binOpCircuit_gateDepth_left false C₁ C₂ 0 C₁.size_pos
  have h2 := binOpCircuit_gateDepth_right false C₁ C₂ 0 C₂.size_pos
  simp only [Nat.mul_zero, Nat.zero_add] at h1 h2
  rw [h1, h2]

/-- Circuit composition: substitute `m` subcircuits `sub : Fin m → RuzzoCircuit n` (with stride
`stride ≥ max_i (sub i).size`) into the inputs of an outer circuit `outer : RuzzoCircuit m`. -/
def composeCircuit {m n : Nat} (outer : RuzzoCircuit m) (sub : Fin m → RuzzoCircuit n)
    (stride : Nat) (hstride : ∀ i : Fin m, (sub i).size ≤ stride) (hstride_pos : 0 < stride) :
    RuzzoCircuit n where
  size := outer.size + m * stride
  size_pos := by have := outer.size_pos; omega
  gate := fun g =>
    if hg : g < outer.size then
      match (outer.gate g).kind with
      | .input i => ⟨.orGate, outer.size + i * stride, outer.size + i * stride⟩
      | _ => outer.gate g
    else
      let rem := g - outer.size
      let i := rem / stride
      let k := rem % stride
      if hi : i < m then
        let C := sub ⟨i, hi⟩
        if k < C.size then
          let gt := C.gate k
          let base := outer.size + i * stride
          ⟨gt.kind, base + gt.left, base + gt.right⟩
        else ⟨.constFalse, 0, 0⟩
      else ⟨.constFalse, 0, 0⟩
  acyclic := by
    intro g hg
    dsimp only
    by_cases hgo : g < outer.size
    · simp only [hgo, ↓reduceDIte]
      have ha := outer.acyclic g hgo
      cases hkind : (outer.gate g).kind with
      | constFalse => dsimp only; rw [hkind]; trivial
      | constTrue => dsimp only; rw [hkind]; trivial
      | input i =>
        rw [hkind] at ha
        dsimp only
        have hmul : (i + 1) * stride ≤ m * stride := Nat.mul_le_mul_right stride (by omega)
        have hadd : (i + 1) * stride = i * stride + stride := by rw [Nat.add_mul, Nat.one_mul]
        exact ⟨by omega, by omega, by omega, by omega⟩
      | notGate =>
        rw [hkind] at ha; dsimp only; rw [hkind]; exact ⟨ha.1, by omega⟩
      | andGate =>
        rw [hkind] at ha; dsimp only; rw [hkind]; exact ⟨ha.1, by omega, ha.2.2.1, by omega⟩
      | orGate =>
        rw [hkind] at ha; dsimp only; rw [hkind]; exact ⟨ha.1, by omega, ha.2.2.1, by omega⟩
    · simp only [hgo, ↓reduceDIte]
      split_ifs with hi hk
      · have ha := (sub ⟨(g - outer.size) / stride, hi⟩).acyclic ((g - outer.size) % stride) hk
        have hsub_le := hstride ⟨(g - outer.size) / stride, hi⟩
        have hdivmod : stride * ((g - outer.size) / stride) + (g - outer.size) % stride =
            g - outer.size := Nat.div_add_mod (g - outer.size) stride
        have hmul_comm : ((g - outer.size) / stride) * stride =
            stride * ((g - outer.size) / stride) := Nat.mul_comm _ _
        have hbase_bound : ((g - outer.size) / stride + 1) * stride ≤ m * stride :=
          Nat.mul_le_mul_right stride (by omega)
        have hbase_add : ((g - outer.size) / stride + 1) * stride =
            ((g - outer.size) / stride) * stride + stride := by rw [Nat.add_mul, Nat.one_mul]
        cases hkind : ((sub ⟨(g - outer.size) / stride, hi⟩).gate ((g - outer.size) % stride)).kind with
        | constFalse => trivial
        | constTrue => trivial
        | input j => rw [hkind] at ha; exact ha
        | notGate => rw [hkind] at ha; dsimp only; exact ⟨by omega, by omega⟩
        | andGate => rw [hkind] at ha; dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩
        | orGate => rw [hkind] at ha; dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩
      · trivial
      · trivial

private theorem composeCircuit_evalGate_sub {m n : Nat} (outer : RuzzoCircuit m)
    (sub : Fin m → RuzzoCircuit n) (stride : Nat)
    (hstride : ∀ i : Fin m, (sub i).size ≤ stride) (hstride_pos : 0 < stride)
    (x : Fin n → Bool) (i : Fin m) (k : Nat) (hk : k < (sub i).size) :
    (composeCircuit outer sub stride hstride hstride_pos).evalGate x (outer.size + i.1 * stride + k) =
      (sub i).evalGate x k := by
  suffices ∀ fuel k, k < (sub i).size → (sub i).size - k ≤ fuel →
      (composeCircuit outer sub stride hstride hstride_pos).evalGate x (outer.size + i.1 * stride + k) =
        (sub i).evalGate x k from
    this ((sub i).size - k) k hk (le_refl _)
  intro fuel
  induction fuel with
  | zero => intro k hk hle; omega
  | succ fuel ih =>
    intro k hk hle
    let C := composeCircuit outer sub stride hstride hstride_pos
    have hk_str : k < stride := Nat.lt_of_lt_of_le hk (hstride i)
    have hlt : outer.size + i.1 * stride + k < C.size := by
      have h1 : (i.1 + 1) * stride ≤ m * stride := Nat.mul_le_mul_right stride i.2
      have h2 : (i.1 + 1) * stride = i.1 * stride + stride := by rw [Nat.add_mul, Nat.one_mul]
      simp only [C, composeCircuit]; omega
    have hrem : outer.size + i.1 * stride + k - outer.size = k + stride * i.1 := by
      have := Nat.mul_comm i.1 stride; omega
    have hdiv : (outer.size + i.1 * stride + k - outer.size) / stride = i.1 := by
      rw [hrem, Nat.add_mul_div_left _ _ hstride_pos, Nat.div_eq_of_lt hk_str, Nat.zero_add]
    have hmod : (outer.size + i.1 * stride + k - outer.size) % stride = k := by
      rw [hrem, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk_str]
    have hgate : C.gate (outer.size + i.1 * stride + k) =
        ⟨((sub i).gate k).kind,
          outer.size + i.1 * stride + ((sub i).gate k).left,
          outer.size + i.1 * stride + ((sub i).gate k).right⟩ := by
      have hnot : ¬ (outer.size + i.1 * stride + k < outer.size) := by omega
      simp only [C, composeCircuit, hnot, ↓reduceDIte, hdiv, hmod, i.2, hk, ↓reduceIte]
    have ha := (sub i).acyclic k hk
    cases hkind : ((sub i).gate k).kind with
    | constFalse =>
      rw [RuzzoCircuit.evalGate_constFalse C x hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_constFalse (sub i) x hk hkind]
    | constTrue =>
      rw [RuzzoCircuit.evalGate_constTrue C x hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_constTrue (sub i) x hk hkind]
    | input j =>
      rw [hkind] at ha
      rw [RuzzoCircuit.evalGate_input C x hlt (by rw [hgate]; exact hkind) ha,
        RuzzoCircuit.evalGate_input (sub i) x hk hkind ha]
    | notGate =>
      rw [hkind] at ha
      rw [RuzzoCircuit.evalGate_not C x hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_not (sub i) x hk hkind, hgate]
      simp only; rw [ih _ ha.2 (by omega)]
    | andGate =>
      rw [hkind] at ha
      rw [RuzzoCircuit.evalGate_and C x hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_and (sub i) x hk hkind, hgate]
      simp only; rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]
    | orGate =>
      rw [hkind] at ha
      rw [RuzzoCircuit.evalGate_or C x hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_or (sub i) x hk hkind, hgate]
      simp only; rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]

/-- `composeCircuit` computes `outer.eval (fun i => (sub i).eval x)`. -/
theorem composeCircuit_eval {m n : Nat} (outer : RuzzoCircuit m)
    (sub : Fin m → RuzzoCircuit n) (stride : Nat)
    (hstride : ∀ i : Fin m, (sub i).size ≤ stride) (hstride_pos : 0 < stride)
    (x : Fin n → Bool) :
    (composeCircuit outer sub stride hstride hstride_pos).eval x =
      outer.eval (fun i => (sub i).eval x) := by
  let C := composeCircuit outer sub stride hstride hstride_pos
  suffices ∀ fuel g, g < outer.size → outer.size - g ≤ fuel →
      C.evalGate x g = outer.evalGate (fun i => (sub i).eval x) g from
    this outer.size 0 outer.size_pos (by omega)
  intro fuel
  induction fuel with
  | zero => intro g hg hle; omega
  | succ fuel ih =>
    intro g hg hle
    have hlt : g < C.size := by simp only [C, composeCircuit]; omega
    have ha := outer.acyclic g hg
    cases hkind : (outer.gate g).kind with
    | constFalse =>
      have hgk : (C.gate g).kind = .constFalse := by simp [C, composeCircuit, hg, hkind]
      rw [RuzzoCircuit.evalGate_constFalse C x hlt hgk,
        RuzzoCircuit.evalGate_constFalse outer _ hg hkind]
    | constTrue =>
      have hgk : (C.gate g).kind = .constTrue := by simp [C, composeCircuit, hg, hkind]
      rw [RuzzoCircuit.evalGate_constTrue C x hlt hgk,
        RuzzoCircuit.evalGate_constTrue outer _ hg hkind]
    | input i =>
      rw [hkind] at ha
      have hgate : C.gate g = ⟨.orGate, outer.size + i * stride, outer.size + i * stride⟩ := by
        simp [C, composeCircuit, hg, hkind]
      rw [RuzzoCircuit.evalGate_or C x hlt (by rw [hgate]), hgate,
        RuzzoCircuit.evalGate_input outer _ hg hkind ha]
      simp only [Bool.or_self]
      have hsub := composeCircuit_evalGate_sub outer sub stride hstride hstride_pos x ⟨i, ha⟩ 0
        (sub ⟨i, ha⟩).size_pos
      simpa [C, RuzzoCircuit.eval] using hsub
    | notGate =>
      rw [hkind] at ha
      have hgate : C.gate g = outer.gate g := by simp [C, composeCircuit, hg, hkind]
      rw [RuzzoCircuit.evalGate_not C x hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_not outer _ hg hkind, hgate]
      rw [ih _ ha.2 (by omega)]
    | andGate =>
      rw [hkind] at ha
      have hgate : C.gate g = outer.gate g := by simp [C, composeCircuit, hg, hkind]
      rw [RuzzoCircuit.evalGate_and C x hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_and outer _ hg hkind, hgate]
      rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]
    | orGate =>
      rw [hkind] at ha
      have hgate : C.gate g = outer.gate g := by simp [C, composeCircuit, hg, hkind]
      rw [RuzzoCircuit.evalGate_or C x hlt (by rw [hgate]; exact hkind),
        RuzzoCircuit.evalGate_or outer _ hg hkind, hgate]
      rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]

/-- Depth bound for `composeCircuit`: at most `outer.depth + max_i (sub i).depth + 1`. -/
theorem composeCircuit_depth_le {m n : Nat} (outer : RuzzoCircuit m)
    (sub : Fin m → RuzzoCircuit n) (stride D_sub : Nat)
    (hstride : ∀ i : Fin m, (sub i).size ≤ stride) (hstride_pos : 0 < stride)
    (hD : ∀ i : Fin m, (sub i).depth ≤ D_sub) :
    (composeCircuit outer sub stride hstride hstride_pos).depth ≤ outer.depth + D_sub + 1 := by
  let C := composeCircuit outer sub stride hstride hstride_pos
  have hsub_depth : ∀ (i : Fin m) (k : Nat), k < (sub i).size →
      C.gateDepth (outer.size + i.1 * stride + k) = (sub i).gateDepth k := by
    intro i k hk
    suffices ∀ fuel k, k < (sub i).size → (sub i).size - k ≤ fuel →
        C.gateDepth (outer.size + i.1 * stride + k) = (sub i).gateDepth k from
      this ((sub i).size - k) k hk (le_refl _)
    intro fuel
    induction fuel with
    | zero => intro k hk hle; omega
    | succ fuel ih =>
      intro k hk hle
      have hk_str : k < stride := Nat.lt_of_lt_of_le hk (hstride i)
      have hlt : outer.size + i.1 * stride + k < C.size := by
        have h1 : (i.1 + 1) * stride ≤ m * stride := Nat.mul_le_mul_right stride i.2
        have h2 : (i.1 + 1) * stride = i.1 * stride + stride := by rw [Nat.add_mul, Nat.one_mul]
        simp only [C, composeCircuit]; omega
      have hrem : outer.size + i.1 * stride + k - outer.size = k + stride * i.1 := by
        have := Nat.mul_comm i.1 stride; omega
      have hdiv : (outer.size + i.1 * stride + k - outer.size) / stride = i.1 := by
        rw [hrem, Nat.add_mul_div_left _ _ hstride_pos, Nat.div_eq_of_lt hk_str, Nat.zero_add]
      have hmod : (outer.size + i.1 * stride + k - outer.size) % stride = k := by
        rw [hrem, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk_str]
      have hgate : C.gate (outer.size + i.1 * stride + k) =
          ⟨((sub i).gate k).kind,
            outer.size + i.1 * stride + ((sub i).gate k).left,
            outer.size + i.1 * stride + ((sub i).gate k).right⟩ := by
        have hnot : ¬ (outer.size + i.1 * stride + k < outer.size) := by omega
        simp only [C, composeCircuit, hnot, ↓reduceDIte, hdiv, hmod, i.2, hk, ↓reduceIte]
      have ha := (sub i).acyclic k hk
      cases hkind : ((sub i).gate k).kind with
      | constFalse =>
        rw [C.gateDepth_leaf hlt (Or.inl (by rw [hgate]; exact hkind)),
          (sub i).gateDepth_leaf hk (Or.inl hkind)]
      | constTrue =>
        rw [C.gateDepth_leaf hlt (Or.inr (Or.inl (by rw [hgate]; exact hkind))),
          (sub i).gateDepth_leaf hk (Or.inr (Or.inl hkind))]
      | input j =>
        rw [C.gateDepth_leaf hlt (Or.inr (Or.inr ⟨j, by rw [hgate]; exact hkind⟩)),
          (sub i).gateDepth_leaf hk (Or.inr (Or.inr ⟨j, hkind⟩))]
      | notGate =>
        rw [hkind] at ha
        rw [C.gateDepth_not hlt (by rw [hgate]; exact hkind),
          (sub i).gateDepth_not hk hkind, hgate]
        simp only; rw [ih _ ha.2 (by omega)]
      | andGate =>
        rw [hkind] at ha
        rw [C.gateDepth_and hlt (by rw [hgate]; exact hkind),
          (sub i).gateDepth_and hk hkind, hgate]
        simp only; rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]
      | orGate =>
        rw [hkind] at ha
        rw [C.gateDepth_or hlt (by rw [hgate]; exact hkind),
          (sub i).gateDepth_or hk hkind, hgate]
        simp only; rw [ih _ ha.2.1 (by omega), ih _ ha.2.2.2 (by omega)]
  suffices ∀ fuel g, g < outer.size → outer.size - g ≤ fuel →
      C.gateDepth g ≤ outer.gateDepth g + D_sub + 1 from
    this outer.size 0 outer.size_pos (by omega)
  intro fuel
  induction fuel with
  | zero => intro g hg hle; omega
  | succ fuel ih =>
    intro g hg hle
    have hlt : g < C.size := by simp only [C, composeCircuit]; omega
    have ha := outer.acyclic g hg
    cases hkind : (outer.gate g).kind with
    | constFalse =>
      have hgk : (C.gate g).kind = .constFalse := by simp [C, composeCircuit, hg, hkind]
      rw [C.gateDepth_leaf hlt (Or.inl hgk), outer.gateDepth_leaf hg (Or.inl hkind)]; omega
    | constTrue =>
      have hgk : (C.gate g).kind = .constTrue := by simp [C, composeCircuit, hg, hkind]
      rw [C.gateDepth_leaf hlt (Or.inr (Or.inl hgk)),
        outer.gateDepth_leaf hg (Or.inr (Or.inl hkind))]; omega
    | input i =>
      rw [hkind] at ha
      have hgate : C.gate g = ⟨.orGate, outer.size + i * stride, outer.size + i * stride⟩ := by
        simp [C, composeCircuit, hg, hkind]
      rw [C.gateDepth_or hlt (by rw [hgate]), hgate,
        outer.gateDepth_leaf hg (Or.inr (Or.inr ⟨i, hkind⟩))]
      simp only [max_self]
      have hd := hsub_depth ⟨i, ha⟩ 0 (sub ⟨i, ha⟩).size_pos
      simp only [Nat.add_zero] at hd
      rw [hd]
      have hiD := hD ⟨i, ha⟩
      unfold RuzzoCircuit.depth at hiD
      omega
    | notGate =>
      rw [hkind] at ha
      have hgate : C.gate g = outer.gate g := by simp [C, composeCircuit, hg, hkind]
      rw [C.gateDepth_not hlt (by rw [hgate]; exact hkind), outer.gateDepth_not hg hkind, hgate]
      have h1 := ih _ ha.2 (by omega); omega
    | andGate =>
      rw [hkind] at ha
      have hgate : C.gate g = outer.gate g := by simp [C, composeCircuit, hg, hkind]
      rw [C.gateDepth_and hlt (by rw [hgate]; exact hkind), outer.gateDepth_and hg hkind, hgate]
      have h1 := ih _ ha.2.1 (by omega); have h2 := ih _ ha.2.2.2 (by omega); omega
    | orGate =>
      rw [hkind] at ha
      have hgate : C.gate g = outer.gate g := by simp [C, composeCircuit, hg, hkind]
      rw [C.gateDepth_or hlt (by rw [hgate]; exact hkind), outer.gateDepth_or hg hkind, hgate]
      have h1 := ih _ ha.2.1 (by omega); have h2 := ih _ ha.2.2.2 (by omega); omega

/-- Negated circuit family `fun n => negCircuit (F n)`. -/
def negFamily (F : CircuitFamily) : CircuitFamily := fun n => negCircuit (F n)

/-- Conjunction circuit family `fun n => andCircuit (F₁ n) (F₂ n)`. -/
def andFamily (F₁ F₂ : CircuitFamily) : CircuitFamily := fun n => andCircuit (F₁ n) (F₂ n)

/-- Disjunction circuit family `fun n => orCircuit (F₁ n) (F₂ n)`. -/
def orFamily (F₁ F₂ : CircuitFamily) : CircuitFamily := fun n => orCircuit (F₁ n) (F₂ n)

/-- `negFamily` computes the negated language. -/
theorem negFamily_computes {F : CircuitFamily} {L : Word → Bool} (h : F.Computes L) :
    (negFamily F).Computes (fun x => !(L x)) := by
  intro x; simp [negFamily, negCircuit_eval, h x]

/-- `andFamily` computes the conjunction language. -/
theorem andFamily_computes {F₁ F₂ : CircuitFamily} {L₁ L₂ : Word → Bool}
    (h₁ : F₁.Computes L₁) (h₂ : F₂.Computes L₂) :
    (andFamily F₁ F₂).Computes (fun x => L₁ x && L₂ x) := by
  intro x; simp [andFamily, andCircuit_eval, h₁ x, h₂ x]

/-- `orFamily` computes the disjunction language. -/
theorem orFamily_computes {F₁ F₂ : CircuitFamily} {L₁ L₂ : Word → Bool}
    (h₁ : F₁.Computes L₁) (h₂ : F₂.Computes L₂) :
    (orFamily F₁ F₂).Computes (fun x => L₁ x || L₂ x) := by
  intro x; simp [orFamily, orCircuit_eval, h₁ x, h₂ x]

/-- `followDir` on `negCircuit C` at shifted indices `k + 1`. -/
theorem negCircuit_followDir_succ {n : Nat} (C : RuzzoCircuit n) (k : Nat) (d : Dir) :
    (negCircuit C).followDir (k + 1) d = (C.followDir k d).map (· + 1) := by
  unfold RuzzoCircuit.followDir
  by_cases hk : k < C.size
  · have hk1 : k + 1 < (negCircuit C).size := by simp [negCircuit]; omega
    simp only [hk1, hk, ↓reduceIte]
    have hgate : (negCircuit C).gate (k + 1) =
        ⟨(C.gate k).kind, (C.gate k).left + 1, (C.gate k).right + 1⟩ := rfl
    rw [hgate]
    cases (C.gate k).kind <;> cases d <;> rfl
  · have hk1 : ¬ k + 1 < (negCircuit C).size := by simp [negCircuit]; omega
    simp only [hk1, hk, ↓reduceIte]; rfl

/-- One-step deterministic reduction for `HaltsIn`. -/
theorem RuzzoATM.haltsIn_step_det {M : RuzzoATM} {x : Word} {t : Nat} {c c' : Cfg M.numRegs}
    (hs : M.stepNext x.length c = .det c') : M.HaltsIn x (t + 1) c ↔ M.HaltsIn x t c' := by
  simp only [RuzzoATM.HaltsIn, hs]

/-- One-step deterministic reduction for `eval`. -/
theorem RuzzoATM.eval_step_det {M : RuzzoATM} {x : Word} {t : Nat} {c c' : Cfg M.numRegs}
    (hs : M.stepNext x.length c = .det c') : M.eval x (t + 1) c = M.eval x t c' := by
  simp only [RuzzoATM.eval, hs]

/-- One-step deterministic reduction for `SpaceBoundedRun`. -/
theorem RuzzoATM.space_step_det {M : RuzzoATM} {x : Word} {S t : Nat} {c c' : Cfg M.numRegs}
    (hs : M.stepNext x.length c = .det c') :
    M.SpaceBoundedRun x S (t + 1) c ↔ c.InSpace S ∧ M.SpaceBoundedRun x S t c' := by
  simp only [RuzzoATM.SpaceBoundedRun, hs]

/-- One-step existential reduction for `HaltsIn` and `eval`. -/
theorem RuzzoATM.step_exist {M : RuzzoATM} {x : Word} {t : Nat} {c c₀ c₁ : Cfg M.numRegs}
    (hs : M.stepNext x.length c = .exist c₀ c₁) :
    (M.HaltsIn x (t + 1) c ↔ M.HaltsIn x t c₀ ∧ M.HaltsIn x t c₁) ∧
    M.eval x (t + 1) c = (M.eval x t c₀ || M.eval x t c₁) := by
  simp only [RuzzoATM.HaltsIn, RuzzoATM.eval, hs, and_self]

/-- One-step universal reduction for `HaltsIn` and `eval`. -/
theorem RuzzoATM.step_univ {M : RuzzoATM} {x : Word} {t : Nat} {c c₀ c₁ : Cfg M.numRegs}
    (hs : M.stepNext x.length c = .univ c₀ c₁) :
    (M.HaltsIn x (t + 1) c ↔ M.HaltsIn x t c₀ ∧ M.HaltsIn x t c₁) ∧
    M.eval x (t + 1) c = (M.eval x t c₀ && M.eval x t c₁) := by
  simp only [RuzzoATM.HaltsIn, RuzzoATM.eval, hs, and_self]

/-- Prefix program of length 29 used by `negDCWrapper` to answer `L_DC` queries for `negFamily F`. -/
def negDCPrefix (R' : Nat) (hR : 7 < R') : List (Instr R') :=
  let rTag : Fin R' := ⟨1, by omega⟩
  let rG : Fin R' := ⟨2, by omega⟩
  let rPCode : Fin R' := ⟨3, by omega⟩
  let rPLen : Fin R' := ⟨4, by omega⟩
  let rH : Fin R' := ⟨5, by omega⟩
  let rParam : Fin R' := ⟨6, by omega⟩
  let rTmp : Fin R' := ⟨R' - 1, by omega⟩
  [
    .branchZero rG 1 17,           -- 0
    .branchZero rTag 2 7,          -- 1
    .copy rTmp rH 3,               -- 2
    .branchZero rTmp 23 4,         -- 3
    .dec rTmp 5,                   -- 4
    .branchZero rTmp 23 6,         -- 5
    .dec rTmp 21,                  -- 6
    .copy rTmp rTag 8,             -- 7
    .dec rTmp 9,                   -- 8
    .branchZero rTmp 10 23,        -- 9
    .branchZero rPLen 23 11,       -- 10
    .copy rTmp rPLen 12,           -- 11
    .dec rTmp 13,                  -- 12
    .branchZero rTmp 14 23,        -- 13
    .branchOdd rPCode 15 23,       -- 14
    .branchZero rH 23 16,          -- 15
    .copy rTmp rH 20,              -- 16
    .branchZero rTag 18 19,        -- 17
    .dec rG 27,                    -- 18
    .branchZero rH 23 22,          -- 19
    .dec rTmp 21,                  -- 20
    .branchZero rTmp 25 23,        -- 21
    .dec rG 26,                    -- 22
    .reject,                       -- 23
    .reject,                       -- 24
    .branchZero rParam 28 23,      -- 25
    .dec rH 27,                    -- 26
    .goto 29,                      -- 27
    .accept                        -- 28
  ]

/-- Wrapper transforming any `L_DC` machine `M` for `F` into an `L_DC` machine for `negFamily F`. -/
def negDCWrapper (M : RuzzoATM) : RuzzoATM :=
  let R' := max M.numRegs queryArity + 1
  let hR : 7 < R' := by dsimp [R', queryArity]; omega
  let rmap : Fin M.numRegs → Fin R' := fun r => ⟨r.1, by omega⟩
  let pref := negDCPrefix R' hR
  { numRegs := R', prog := pref ++ M.relocateProg rmap pref.length }

/-- `negDCWrapper` preserves determinism (`IsDet`). -/
theorem negDCWrapper_isDet {M : RuzzoATM} (hdet : M.IsDet) : (negDCWrapper M).IsDet := by
  intro ins hins
  dsimp only [negDCWrapper] at hins
  rcases List.mem_append.mp hins with hp | hm
  · change ins ∈ negDCPrefix _ _ at hp
    simp only [negDCPrefix, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact relocateProg_isDet hdet _ _ ins hm

/-- `negDCWrapper` preserves `NoInputReads`. -/
theorem negDCWrapper_noInputReads {M : RuzzoATM} (hni : M.NoInputReads) :
    (negDCWrapper M).NoInputReads := by
  intro ins hins idx exp oob
  dsimp only [negDCWrapper] at hins
  rcases List.mem_append.mp hins with hp | hm
  · change ins ∈ negDCPrefix _ _ at hp
    simp only [negDCPrefix, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact relocateProg_noInputReads hni _ _ ins hm idx exp oob

private theorem negDCWrapper_prog_getElem? (M : RuzzoATM) {pc : Nat} (hpc : pc < 29) :
    (negDCWrapper M).prog[pc]? =
      (negDCPrefix (max M.numRegs queryArity + 1) (by dsimp [queryArity]; omega))[pc]? := by
  dsimp only [negDCWrapper]
  have hlen : (negDCPrefix (max M.numRegs queryArity + 1)
      (by dsimp [queryArity]; omega)).length = 29 := rfl
  exact List.getElem?_append_left (by omega)

/-- `negFamily` preserves `U_D`-uniformity (unconditionally for size `Z n + 1`). -/
theorem isUDUniform_negFamily {F : CircuitFamily} {Z : Nat → Nat}
    (h : IsUDUniform F Z) : IsUDUniform (negFamily F) (fun n => Z n + 1) := by
  obtain ⟨M, cT, dT, hdet, hReg, hni, hdec⟩ := h
  let R' := max M.numRegs queryArity + 1
  have hR' : 7 < R' := by dsimp [R', queryArity]; omega
  let rTag : Fin R' := ⟨1, by omega⟩; let rG : Fin R' := ⟨2, by omega⟩
  let rPCode : Fin R' := ⟨3, by omega⟩; let rPLen : Fin R' := ⟨4, by omega⟩
  let rH : Fin R' := ⟨5, by omega⟩; let rParam : Fin R' := ⟨6, by omega⟩
  let rTmp : Fin R' := ⟨R' - 1, by omega⟩
  let rmap : Fin M.numRegs → Fin R' := fun r => ⟨r.1, by omega⟩
  have hinj : Function.Injective rmap := fun a b hab =>
    Fin.ext (by simpa [rmap] using congrArg Fin.val hab)
  let H : RuzzoATM := ⟨R', negDCPrefix R' hR' ++ M.relocateProg rmap (negDCPrefix R' hR').length⟩
  have hemb : EmbedsAt H M rmap 29 := by
    have hsplit : H.prog = negDCPrefix R' hR' ++ M.relocateProg rmap (negDCPrefix R' hR').length ++ [] := by
      simp [H]
    exact embedsAt_of_split (H := H) hinj (negDCPrefix R' hR') [] hsplit
  have hlog : ∀ n, logBound Z n ≤ logBound (fun n => Z n + 1) n := logBound_mono (fun n => Nat.le_succ _)
  refine ⟨H, cT, dT + 17, negDCWrapper_isDet hdet, by change queryArity ≤ R'; omega,
    negDCWrapper_noInputReads hni, ?_⟩
  intro q
  let n := q.inputLen; let b := q.bitSize; let x := List.replicate n false
  have hget : ∀ pc (hpc : pc < 29), H.prog[pc]? = (negDCPrefix R' hR')[pc]? :=
    fun pc hpc => negDCWrapper_prog_getElem? M hpc
  have hstep_det : ∀ {pc : Nat} (hpc : pc < 29) {regs : Fin R' → Nat} {c' : Cfg R'},
      (⟨R', negDCPrefix R' hR'⟩ : RuzzoATM).stepNext x.length (pc, regs) = StepKind.det c' →
      ∀ t, (H.HaltsIn x (t + 1) (pc, regs) ↔ H.HaltsIn x t c') ∧
        H.eval x (t + 1) (pc, regs) = H.eval x t c' := by
    intro pc hpc regs c' hs t
    have hsH : H.stepNext x.length (pc, regs) = StepKind.det c' := by
      have hlen : (negDCPrefix R' hR').length = 29 := rfl
      have hget' : (negDCPrefix R' hR' ++ M.relocateProg rmap (negDCPrefix R' hR').length)[pc]? =
          (negDCPrefix R' hR')[pc]? := List.getElem?_append_left (by omega)
      change (⟨R', negDCPrefix R' hR' ++ M.relocateProg rmap (negDCPrefix R' hR').length⟩ :
        RuzzoATM).stepNext x.length (pc, regs) = _
      unfold RuzzoATM.stepNext at hs ⊢; dsimp only at hs ⊢; rw [hget']
      cases h1 : (negDCPrefix R' hR')[pc]? with
      | none => rw [h1] at hs; exact hs
      | some ins => rw [h1] at hs; cases ins <;> exact hs
    exact ⟨H.haltsIn_step_det hsH, H.eval_step_det hsH⟩
  have hrej : ∀ regs t, H.HaltsIn x (t + 1) (23, regs) ∧ H.eval x (t + 1) (23, regs) = false := by
    intro regs t
    have hs : H.stepNext x.length (23, regs) = StepKind.rej := by
      unfold RuzzoATM.stepNext; dsimp only; rw [hget 23 (by omega)]; rfl
    exact ⟨by simp only [RuzzoATM.HaltsIn, hs], by simp only [RuzzoATM.eval, hs]⟩
  have hacc : ∀ regs t, H.HaltsIn x (t + 1) (28, regs) ∧ H.eval x (t + 1) (28, regs) = true := by
    intro regs t
    have hs : H.stepNext x.length (28, regs) = StepKind.acc := by
      unfold RuzzoATM.stepNext; dsimp only; rw [hget 28 (by omega)]; rfl
    exact ⟨by simp only [RuzzoATM.HaltsIn, hs], by simp only [RuzzoATM.eval, hs]⟩
  have hcall : ∀ (q' : ECQuery) (regs : Fin R' → Nat),
      q'.inputLen = n → q'.bitSize ≤ b →
      (fun r : Fin M.numRegs => regs (rmap r)) = (initQueryCfg M.numRegs q').2 →
      H.HaltsIn x (cT * (logBound (fun n => Z n + 1) n + b) + dT) (29, regs) ∧
      H.eval x (cT * (logBound (fun n => Z n + 1) n + b) + dT) (29, regs) =
        liftDCPred (directConnLang F) q' := by
    intro q' regs hqn hqb hregs
    have hc0 : (29 : Nat) = clampTarget M.prog.length 29 0 := by unfold clampTarget; split_ifs <;> omega
    have hM := hdec q'; rw [hqn] at hM
    have hle : cT * (logBound Z n + q'.bitSize) + dT ≤
        cT * (logBound (fun n => Z n + 1) n + b) + dT := by
      have := Nat.mul_le_mul_left cT (Nat.add_le_add (hlog n) hqb); omega
    rw [hc0, embed_haltsIn hemb, embed_eval hemb, hregs]
    exact ⟨M.haltsIn_mono hM.1 hle, (M.eval_eq_of_haltsIn hM.1 hle).trans hM.2⟩
  have hne_param_tmp : rParam ≠ rTmp := fun h => by
    have := congrArg Fin.val h; simp [rParam, rTmp, R'] at this; omega
  have hne_plen_tmp : rPLen ≠ rTmp := fun h => by
    have := congrArg Fin.val h; simp [rPLen, rTmp, R'] at this; omega
  have hne_pcode_tmp : rPCode ≠ rTmp := fun h => by
    have := congrArg Fin.val h; simp [rPCode, rTmp, R'] at this; omega
  have hne_h_tmp : rH ≠ rTmp := fun h => by
    have := congrArg Fin.val h; simp [rH, rTmp, R'] at this; omega
  have hne_h_g : rH ≠ rG := fun h => by have := congrArg Fin.val h; simp [rH, rG] at this
  have hupd_ow : ∀ (f : Fin R' → Nat) a b,
      updateReg (updateReg f rTmp a) rTmp b = updateReg f rTmp b := fun f a b => by
    funext r; by_cases h : r = rTmp <;> simp [updateReg, h]
  have hcheck21 : ∀ (regs : Fin R' → Nat) (t : Nat),
      H.HaltsIn x (t + 3) (21, regs) ∧
      H.eval x (t + 3) (21, regs) = (regs rTmp == 0 && regs rParam == 0) := by
    intro regs t
    have s21 := hstep_det (by omega : 21 < 29) (regs := regs) rfl (t + 2)
    rw [s21.1, s21.2]; dsimp only
    by_cases ht0 : regs rTmp = 0
    · simp only [rTmp, ht0, beq_self_eq_true, ↓reduceIte, Bool.true_and]
      have s25 := hstep_det (by omega : 25 < 29) (regs := regs) rfl (t + 1)
      rw [s25.1, s25.2]; dsimp only
      by_cases hp0 : regs rParam = 0
      · simp only [rParam, hp0, beq_self_eq_true, ↓reduceIte]; exact hacc regs t
      · have hne : (regs rParam == 0) = false := beq_false_of_ne hp0
        simp only [rParam, hne, Bool.false_eq_true, ↓reduceIte]; exact hrej regs t
    · have hne : (regs rTmp == 0) = false := beq_false_of_ne ht0
      simp only [rTmp, hne, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      exact hrej regs (t + 1)
  cases q with
  | gateKind n' g k =>
    let regs0 := (initQueryCfg R' (.gateKind n' g k)).2
    have hrG : regs0 rG = g := by simp [regs0, initQueryCfg, rG, encodeECQueryRegs, queryArity]
    have hrTag : regs0 rTag = 0 := by simp [regs0, initQueryCfg, rTag, encodeECQueryRegs, queryArity]
    have hrH : regs0 rH = (encodeGateType k).1 := by
      simp [regs0, initQueryCfg, rH, encodeECQueryRegs, queryArity]
    have hrParam : regs0 rParam = (encodeGateType k).2 := by
      simp [regs0, initQueryCfg, rParam, encodeECQueryRegs, queryArity]
    cases g with
    | zero =>
      have hRun : H.HaltsIn x 10 (0, regs0) ∧
          H.eval x 10 (0, regs0) = decide ((encodeGateType k).1 = 2 ∧ (encodeGateType k).2 = 0) := by
        have s0 := hstep_det (by omega : 0 < 29) (regs := regs0) rfl 9
        rw [s0.1, s0.2]; dsimp only
        simp only [show regs0 ⟨2, by omega⟩ = 0 from hrG, beq_self_eq_true, ↓reduceIte]
        have s1 := hstep_det (by omega : 1 < 29) (regs := regs0) rfl 8
        rw [s1.1, s1.2]; dsimp only
        simp only [show regs0 ⟨1, by omega⟩ = 0 from hrTag, beq_self_eq_true, ↓reduceIte]
        have s2 := hstep_det (by omega : 2 < 29) (regs := regs0) rfl 7
        rw [s2.1, s2.2]; dsimp only
        simp only [show regs0 ⟨5, by omega⟩ = (encodeGateType k).1 from hrH]
        set v := (encodeGateType k).1
        have s3 := hstep_det (by omega : 3 < 29) (regs := updateReg regs0 rTmp v) rfl 6
        rw [s3.1, s3.2]; dsimp only; simp only [rTmp, updateReg_same]
        cases v with
        | zero => simp; exact hrej _ 5
        | succ v₁ =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
          have s4 := hstep_det (by omega : 4 < 29) (regs := updateReg regs0 rTmp (v₁ + 1)) rfl 5
          rw [s4.1, s4.2]; dsimp only
          simp only [rTmp, updateReg_same, Nat.add_sub_cancel]; rw [hupd_ow]
          have s5 := hstep_det (by omega : 5 < 29) (regs := updateReg regs0 rTmp v₁) rfl 4
          rw [s5.1, s5.2]; dsimp only; simp only [rTmp, updateReg_same]
          cases v₁ with
          | zero => simp; exact hrej _ 3
          | succ v₂ =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
            have s6 := hstep_det (by omega : 6 < 29) (regs := updateReg regs0 rTmp (v₂ + 1)) rfl 3
            rw [s6.1, s6.2]; dsimp only
            simp only [rTmp, updateReg_same, Nat.add_sub_cancel]; rw [hupd_ow]
            have hc := hcheck21 (updateReg regs0 rTmp v₂) 0
            refine ⟨hc.1, ?_⟩
            rw [hc.2, updateReg_same, updateReg_ne _ hne_param_tmp, hrParam]
            cases v₂ <;> cases (encodeGateType k).2 <;> simp
      have ht_le : 10 ≤ cT * (logBound (fun n => Z n + 1) n + b) + (dT + 17) := by omega
      refine ⟨H.haltsIn_mono hRun.1 ht_le, ((H.eval_eq_of_haltsIn hRun.1 ht_le).trans hRun.2).trans ?_⟩
      cases k <;> simp [encodeGateType, liftDCPred, directConnLang, negFamily, negCircuit]
    | succ k' =>
      have hqb : (ECQuery.gateKind n' k' k).bitSize ≤ (ECQuery.gateKind n' (k' + 1) k).bitSize :=
        max_le_max_left _ (max_le_max_left _ (max_le_max_right _ (bitWidth_mono (Nat.le_succ k'))))
      let tM := cT * (logBound (fun n => Z n + 1) n + b) + dT
      have hregs : (fun r : Fin M.numRegs => updateReg regs0 rG k' (rmap r)) =
          (initQueryCfg M.numRegs (.gateKind n' k' k)).2 := by
        funext ⟨idx, hidx⟩
        rcases idx with _ | _ | _ | _ | _ | _ | _ | idx' <;>
          simp [regs0, updateReg, rmap, rG, initQueryCfg, encodeECQueryRegs, queryArity]
      have hc := hcall (.gateKind n' k' k) _ rfl hqb hregs
      have hRun : H.HaltsIn x (tM + 4) (0, regs0) ∧
          H.eval x (tM + 4) (0, regs0) = liftDCPred (directConnLang F) (.gateKind n' k' k) := by
        have s0 := hstep_det (by omega : 0 < 29) (regs := regs0) rfl (tM + 3)
        rw [s0.1, s0.2]; dsimp only
        simp only [show regs0 ⟨2, by omega⟩ = k' + 1 from hrG, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
        have s17 := hstep_det (by omega : 17 < 29) (regs := regs0) rfl (tM + 2)
        rw [s17.1, s17.2]; dsimp only
        simp only [show regs0 ⟨1, by omega⟩ = 0 from hrTag, beq_self_eq_true, ↓reduceIte]
        have s18 := hstep_det (by omega : 18 < 29) (regs := regs0) rfl (tM + 1)
        rw [s18.1, s18.2]; dsimp only
        simp only [show regs0 ⟨2, by omega⟩ = k' + 1 from hrG, Nat.add_sub_cancel]
        have s27 := hstep_det (by omega : 27 < 29) (regs := updateReg regs0 rG k') rfl tM
        rw [s27.1, s27.2]; exact hc
      have ht_le : tM + 4 ≤ cT * (logBound (fun n => Z n + 1) n + b) + (dT + 17) := by
        dsimp only [tM]; omega
      refine ⟨H.haltsIn_mono hRun.1 ht_le, ((H.eval_eq_of_haltsIn hRun.1 ht_le).trans hRun.2).trans ?_⟩
      simp [liftDCPred, directConnLang, negFamily, negCircuit]
  | path n' g p h =>
    let regs0 := (initQueryCfg R' (.path n' g p h)).2
    have hrG : regs0 rG = g := by simp [regs0, initQueryCfg, rG, encodeECQueryRegs, queryArity]
    have hrTag : regs0 rTag = 1 := by simp [regs0, initQueryCfg, rTag, encodeECQueryRegs, queryArity]
    have hrPCode : regs0 rPCode = encodePath p := by
      simp [regs0, initQueryCfg, rPCode, encodeECQueryRegs, queryArity]
    have hrPLen : regs0 rPLen = p.length := by
      simp [regs0, initQueryCfg, rPLen, encodeECQueryRegs, queryArity]
    have hrH : regs0 rH = h := by simp [regs0, initQueryCfg, rH, encodeECQueryRegs, queryArity]
    have hrParam : regs0 rParam = 0 := by
      simp [regs0, initQueryCfg, rParam, encodeECQueryRegs, queryArity]
    cases g with
    | zero =>
      have hRun : H.HaltsIn x 16 (0, regs0) ∧
          H.eval x 16 (0, regs0) = decide (p = [.left] ∧ h = 1) := by
        have s0 := hstep_det (by omega : 0 < 29) (regs := regs0) rfl 15
        rw [s0.1, s0.2]; dsimp only
        simp only [show regs0 ⟨2, by omega⟩ = 0 from hrG, beq_self_eq_true, ↓reduceIte]
        have s1 := hstep_det (by omega : 1 < 29) (regs := regs0) rfl 14
        rw [s1.1, s1.2]; dsimp only
        simp only [show regs0 ⟨1, by omega⟩ = 1 from hrTag,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        have s7 := hstep_det (by omega : 7 < 29) (regs := regs0) rfl 13
        rw [s7.1, s7.2]; dsimp only; simp only [show regs0 ⟨1, by omega⟩ = 1 from hrTag]
        have s8 := hstep_det (by omega : 8 < 29) (regs := updateReg regs0 rTmp 1) rfl 12
        rw [s8.1, s8.2]; dsimp only; simp only [rTmp, updateReg_same, Nat.sub_self]; rw [hupd_ow]
        have s9 := hstep_det (by omega : 9 < 29) (regs := updateReg regs0 rTmp 0) rfl 11
        rw [s9.1, s9.2]; dsimp only; simp only [rTmp, updateReg_same, beq_self_eq_true, ↓reduceIte]
        have s10 := hstep_det (by omega : 10 < 29) (regs := updateReg regs0 rTmp 0) rfl 10
        rw [s10.1, s10.2]; dsimp only
        simp only [show updateReg regs0 rTmp 0 ⟨4, by omega⟩ = p.length by
          rw [updateReg_ne _ hne_plen_tmp, hrPLen]]
        cases p with
        | nil => simp; exact hrej _ 9
        | cons d ds =>
          simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
          have s11 := hstep_det (by omega : 11 < 29) (regs := updateReg regs0 rTmp 0) rfl 9
          rw [s11.1, s11.2]; dsimp only
          simp only [show updateReg regs0 rTmp 0 ⟨4, by omega⟩ = (d :: ds).length by
            rw [updateReg_ne _ hne_plen_tmp, hrPLen]]
          rw [hupd_ow]
          have s12 := hstep_det (by omega : 12 < 29) (regs := updateReg regs0 rTmp (d :: ds).length) rfl 8
          rw [s12.1, s12.2]; dsimp only
          simp only [rTmp, updateReg_same, List.length_cons, Nat.add_sub_cancel]; rw [hupd_ow]
          have s13 := hstep_det (by omega : 13 < 29) (regs := updateReg regs0 rTmp ds.length) rfl 7
          rw [s13.1, s13.2]; dsimp only; simp only [rTmp, updateReg_same]
          cases ds with
          | cons d₂ ds₂ =>
            simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
            simpa using hrej _ 6
          | nil =>
            simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
            have s14 := hstep_det (by omega : 14 < 29) (regs := updateReg regs0 rTmp 0) rfl 6
            rw [s14.1, s14.2]; dsimp only
            simp only [show updateReg regs0 rTmp 0 ⟨3, by omega⟩ = encodePath [d] by
              rw [updateReg_ne _ hne_pcode_tmp, hrPCode]]
            cases d with
            | right =>
              simp only [encodePath, Nat.mul_zero, Nat.zero_add, Nat.reduceMod,
                beq_self_eq_true, ↓reduceIte]
              simpa using hrej _ 5
            | left =>
              simp only [encodePath, Nat.mul_zero, Nat.zero_mod, Nat.reduceBEq, Bool.false_eq_true,
                ↓reduceIte]
              have s15 := hstep_det (by omega : 15 < 29) (regs := updateReg regs0 rTmp 0) rfl 5
              rw [s15.1, s15.2]; dsimp only
              simp only [show updateReg regs0 rTmp 0 ⟨5, by omega⟩ = h by
                rw [updateReg_ne _ hne_h_tmp, hrH]]
              cases h with
              | zero => simp; exact hrej _ 4
              | succ h' =>
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
                have s16 := hstep_det (by omega : 16 < 29) (regs := updateReg regs0 rTmp 0) rfl 4
                rw [s16.1, s16.2]; dsimp only
                simp only [show updateReg regs0 rTmp 0 ⟨5, by omega⟩ = h' + 1 by
                  rw [updateReg_ne _ hne_h_tmp, hrH]]
                rw [hupd_ow]
                have s20 := hstep_det (by omega : 20 < 29) (regs := updateReg regs0 rTmp (h' + 1)) rfl 3
                rw [s20.1, s20.2]; dsimp only
                simp only [rTmp, updateReg_same, Nat.add_sub_cancel]; rw [hupd_ow]
                have hc := hcheck21 (updateReg regs0 rTmp h') 0
                refine ⟨hc.1, ?_⟩
                rw [hc.2, updateReg_same, updateReg_ne _ hne_param_tmp, hrParam]
                cases h' <;> simp
      have ht_le : 16 ≤ cT * (logBound (fun n => Z n + 1) n + b) + (dT + 17) := by omega
      refine ⟨H.haltsIn_mono hRun.1 ht_le, ((H.eval_eq_of_haltsIn hRun.1 ht_le).trans hRun.2).trans ?_⟩
      cases p with
      | nil => simp [liftDCPred]
      | cons d ds =>
        cases ds with
        | nil =>
          cases d <;> cases h <;> simp [liftDCPred, directConnLang, RuzzoCircuit.followDir, negFamily, negCircuit]
        | cons _ _ => simp [liftDCPred]
    | succ k' =>
      cases h with
      | zero =>
        have hRun : H.HaltsIn x 4 (0, regs0) ∧ H.eval x 4 (0, regs0) = false := by
          have s0 := hstep_det (by omega : 0 < 29) (regs := regs0) rfl 3
          rw [s0.1, s0.2]; dsimp only
          simp only [show regs0 ⟨2, by omega⟩ = k' + 1 from hrG, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
          have s17 := hstep_det (by omega : 17 < 29) (regs := regs0) rfl 2
          rw [s17.1, s17.2]; dsimp only
          simp only [show regs0 ⟨1, by omega⟩ = 1 from hrTag, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          have s19 := hstep_det (by omega : 19 < 29) (regs := regs0) rfl 1
          rw [s19.1, s19.2]; dsimp only
          simp only [show regs0 ⟨5, by omega⟩ = 0 from hrH, beq_self_eq_true, ↓reduceIte]
          exact hrej _ 0
        have ht_le : 4 ≤ cT * (logBound (fun n => Z n + 1) n + b) + (dT + 17) := by omega
        refine ⟨H.haltsIn_mono hRun.1 ht_le, ((H.eval_eq_of_haltsIn hRun.1 ht_le).trans hRun.2).trans ?_⟩
        cases p with
        | nil => rfl
        | cons d ds =>
          cases ds with
          | nil =>
            simp only [liftDCPred, directConnLang, negFamily, negCircuit_followDir_succ]
            cases (F n').followDir k' d <;> simp
          | cons _ _ => rfl
      | succ h' =>
        have hqb : (ECQuery.path n' k' p h').bitSize ≤ (ECQuery.path n' (k' + 1) p (h' + 1)).bitSize :=
          max_le_max_left _ (max_le_max_left _ (max_le_max (bitWidth_mono (Nat.le_succ k'))
            (max_le_max_left _ (bitWidth_mono (Nat.le_succ h')))))
        let tM := cT * (logBound (fun n => Z n + 1) n + b) + dT
        have hregs : (fun r : Fin M.numRegs => updateReg (updateReg regs0 rG k') rH h' (rmap r)) =
            (initQueryCfg M.numRegs (.path n' k' p h')).2 := by
          funext ⟨idx, hidx⟩
          rcases idx with _ | _ | _ | _ | _ | _ | _ | idx' <;>
            simp [regs0, updateReg, rmap, rG, rH, initQueryCfg, encodeECQueryRegs, queryArity]
        have hc := hcall (.path n' k' p h') _ rfl hqb hregs
        have hRun : H.HaltsIn x (tM + 6) (0, regs0) ∧
            H.eval x (tM + 6) (0, regs0) = liftDCPred (directConnLang F) (.path n' k' p h') := by
          have s0 := hstep_det (by omega : 0 < 29) (regs := regs0) rfl (tM + 5)
          rw [s0.1, s0.2]; dsimp only
          simp only [show regs0 ⟨2, by omega⟩ = k' + 1 from hrG, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
          have s17 := hstep_det (by omega : 17 < 29) (regs := regs0) rfl (tM + 4)
          rw [s17.1, s17.2]; dsimp only
          simp only [show regs0 ⟨1, by omega⟩ = 1 from hrTag, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          have s19 := hstep_det (by omega : 19 < 29) (regs := regs0) rfl (tM + 3)
          rw [s19.1, s19.2]; dsimp only
          simp only [show regs0 ⟨5, by omega⟩ = h' + 1 from hrH, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
          have s22 := hstep_det (by omega : 22 < 29) (regs := regs0) rfl (tM + 2)
          rw [s22.1, s22.2]; dsimp only
          simp only [show regs0 ⟨2, by omega⟩ = k' + 1 from hrG, Nat.add_sub_cancel]
          have s26 := hstep_det (by omega : 26 < 29) (regs := updateReg regs0 rG k') rfl (tM + 1)
          rw [s26.1, s26.2]; dsimp only
          simp only [show updateReg regs0 rG k' ⟨5, by omega⟩ = h' + 1 by
            rw [updateReg_ne _ hne_h_g, hrH], Nat.add_sub_cancel]
          have s27 := hstep_det (by omega : 27 < 29)
            (regs := updateReg (updateReg regs0 rG k') rH h') rfl tM
          rw [s27.1, s27.2]; exact hc
        have ht_le : tM + 6 ≤ cT * (logBound (fun n => Z n + 1) n + b) + (dT + 17) := by
          dsimp only [tM]; omega
        refine ⟨H.haltsIn_mono hRun.1 ht_le, ((H.eval_eq_of_haltsIn hRun.1 ht_le).trans hRun.2).trans ?_⟩
        cases p with
        | nil => rfl
        | cons d ds =>
          cases ds with
          | nil =>
            simp only [liftDCPred, directConnLang, negFamily, negCircuit_followDir_succ]
            cases (F n').followDir k' d <;> simp
          | cons _ _ => rfl

end PNP.Ruzzo81UniformCircuitCore
