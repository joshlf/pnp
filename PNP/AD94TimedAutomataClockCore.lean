/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-!
# Timed Automata, Dense Clocks, and Union/Intersection Closure (Alur & Dill 1994)

This module formalizes the core definitions and positive closure properties of Rajeev Alur and
David L. Dill's *A theory of timed automata* (*Theoretical Computer Science* **126**(2):183–235,
April 1994, `doi:10.1016/0304-3975(94)90010-8`), building on their earlier ICALP 1990 work:

1. **Dense Non-Negative Time Domain (`Time := ℚ≥0`):**
   - Exact dense non-negative rational time (`time_dense`) with floor (`tfloor`) and fractional
     part (`tfrac ∈ [0, 1)`), supporting algebraic clock arithmetic and computable verification.
2. **Clock Valuations & Guards:**
   - Clock valuations `Val k := Fin k → Time`, time elapse `delayVal v d`, clock reset
     `resetVal v R`, and integer-bounded clock constraints `ClockConstr k` (`<`, `≤`, `=`, `≥`,
     `>`, conjunction, `true`), together with computable satisfaction (`satConstrBool`), maximal
     clock constants (`maxConstrConst`), and clock index remapping (`shiftConstr`).
3. **Timed Automata & Timed Languages (`TimedAut Q α k`):**
   - Finite-word timed automata over monotone timed words `TimedWord α := List (α × Time)`,
     inductive runs `TARun`, accepted timed languages `timedLang A`, and untimed projections
     `untimeLang (timedLang A)`.
   - Equivalent delay-step characterization (`TADelayRun`) separating timestamp monotonicity from
     relative elapsed delays, which directly feeds the region-automaton bisimulation.
4. **Closure Under Union & Intersection (Alur–Dill 1994 §3.2):**
   - Constructive disjoint-union timed automaton `taUnion A B` (`timedLang_taUnion`) and
     synchronized product timed automaton `taInter A B` over disjoint clock sets `k₁ + k₂`
     (`timedLang_taInter`).

## Prior Art Note

Timed automata were introduced by Rajeev Alur and David L. Dill (ICALP 1990; TCS 1994,
`doi:10.1016/0304-3975(94)90010-8`). Notable prior interactive theorem-prover mechanizations
include Simon Wimmer's Isabelle/HOL AFP `Timed_Automata` and `MunTa` model checker, as well as
Coq and Lean formalizations of timed transition systems. This module provides a self-contained
Lean 4 foundation over `ℚ≥0`.
-/

namespace PNP.AD94TimedAutomata

/-- Dense non-negative time domain `ℚ≥0`. -/
abbrev Time : Type := NNRat

/-- Integer floor `⌊t⌋₊` of a non-negative timestamp `t : Time`. -/
def tfloor (t : Time) : ℕ := ⌊t⌋₊

/-- Fractional part `t - ⌊t⌋₊ ∈ [0, 1)` of a non-negative timestamp `t : Time`, valued in `ℚ`. -/
def tfrac (t : Time) : ℚ := (t : ℚ) - (tfloor t : ℚ)

/-- Every timestamp satisfies `(tfloor t : ℚ) ≤ (t : ℚ)`. -/
theorem tfloor_le_coe (t : Time) : (tfloor t : ℚ) ≤ (t : ℚ) := by
  exact_mod_cast Nat.floor_le (show (0 : Time) ≤ t from zero_le)

/-- Every timestamp satisfies `(t : ℚ) < (tfloor t : ℚ) + 1`. -/
theorem coe_lt_tfloor_add_one (t : Time) : (t : ℚ) < (tfloor t : ℚ) + 1 := by
  have h : t < (tfloor t : Time) + 1 := Nat.lt_floor_add_one t
  exact_mod_cast h

/-- The fractional part `tfrac t` is always non-negative. -/
theorem tfrac_nonneg (t : Time) : 0 ≤ tfrac t := by
  unfold tfrac
  linarith [tfloor_le_coe t]

/-- The fractional part `tfrac t` is always strictly less than `1`. -/
theorem tfrac_lt_one (t : Time) : tfrac t < 1 := by
  unfold tfrac
  linarith [coe_lt_tfloor_add_one t]

/-- Decomposition of `(t : ℚ)` into integer floor plus fractional part. -/
theorem coe_eq_tfloor_add_tfrac (t : Time) : (t : ℚ) = (tfloor t : ℚ) + tfrac t := by
  unfold tfrac
  ring

/-- Floor characterization from lower and upper integer bounds in `ℚ`. -/
theorem tfloor_eq_of_bounds {t : Time} {n : ℕ}
    (hlo : (n : ℚ) ≤ (t : ℚ)) (hhi : (t : ℚ) < (n : ℚ) + 1) :
    tfloor t = n := by
  unfold tfloor
  rw [Nat.floor_eq_iff (show (0 : Time) ≤ t from zero_le)]
  constructor
  · exact_mod_cast hlo
  · exact_mod_cast hhi

/-- Floor of `0` is `0`. -/
@[simp] theorem tfloor_zero : tfloor 0 = 0 := by
  unfold tfloor
  simp

/-- Fractional part of `0` is `0`. -/
@[simp] theorem tfrac_zero : tfrac 0 = 0 := by
  simp [tfrac]

/-- Floor of a natural-number timestamp `(n : Time)` is `n`. -/
@[simp] theorem tfloor_natCast (n : ℕ) : tfloor (n : Time) = n := by
  unfold tfloor
  exact Nat.floor_natCast n

/-- Fractional part of a natural-number timestamp `(n : Time)` is `0`. -/
@[simp] theorem tfrac_natCast (n : ℕ) : tfrac (n : Time) = 0 := by
  simp [tfrac]

/-- Adding a natural number `n` shifts `tfloor` by `n`. -/
theorem tfloor_add_nat (t : Time) (n : ℕ) : tfloor (t + (n : Time)) = tfloor t + n := by
  apply tfloor_eq_of_bounds
  · push_cast
    linarith [tfloor_le_coe t]
  · push_cast
    linarith [coe_lt_tfloor_add_one t]

/-- Adding a natural number `n` preserves `tfrac`. -/
theorem tfrac_add_nat (t : Time) (n : ℕ) : tfrac (t + (n : Time)) = tfrac t := by
  unfold tfrac
  rw [tfloor_add_nat]
  push_cast
  ring

/-- A timestamp has zero fractional part iff it equals its floor. -/
theorem tfrac_eq_zero_iff (t : Time) : tfrac t = 0 ↔ t = (tfloor t : Time) := by
  constructor
  · intro h
    apply NNRat.coe_injective
    have h1 := coe_eq_tfloor_add_tfrac t
    rw [h, add_zero] at h1
    exact_mod_cast h1
  · intro h
    rw [h]
    simp

/-- A timestamp equals a natural number `n` iff `tfloor t = n` and `tfrac t = 0`. -/
theorem eq_natCast_iff_tfloor_tfrac (t : Time) (n : ℕ) :
    t = (n : Time) ↔ tfloor t = n ∧ tfrac t = 0 := by
  constructor
  · rintro rfl
    exact ⟨tfloor_natCast n, tfrac_natCast n⟩
  · rintro ⟨hf, hfr⟩
    rw [(tfrac_eq_zero_iff t).mp hfr, hf]

/-- Density of the non-negative time domain `Time = ℚ≥0`: between any `t₁ < t₂` lies `(t₁ + t₂) / 2`. -/
theorem time_dense (t₁ t₂ : Time) (h : t₁ < t₂) : ∃ t : Time, t₁ < t ∧ t < t₂ := by
  refine ⟨(t₁ + t₂) / 2, ?_, ?_⟩
  · rw [← NNRat.coe_lt_coe] at h ⊢
    push_cast
    linarith
  · rw [← NNRat.coe_lt_coe] at h ⊢
    push_cast
    linarith

/-- If `t ≤ (c : Time)` then `tfloor t ≤ c`. -/
theorem tfloor_le_of_le_nat {t : Time} {c : ℕ} (h : t ≤ (c : Time)) : tfloor t ≤ c := by
  have hq : (tfloor t : ℚ) ≤ (c : ℚ) := le_trans (tfloor_le_coe t) (by exact_mod_cast h)
  exact_mod_cast hq

/-- If `t ≤ (c : Time)` and `tfloor t = c`, then `tfrac t = 0`. -/
theorem tfrac_eq_zero_of_le_and_floor_eq {t : Time} {c : ℕ}
    (hle : t ≤ (c : Time)) (hf : tfloor t = c) : tfrac t = 0 := by
  have hq : (t : ℚ) ≤ (c : ℚ) := by exact_mod_cast hle
  have h1 : (t : ℚ) = (c : ℚ) + tfrac t := by
    rw [← hf]
    exact coe_eq_tfloor_add_tfrac t
  linarith [tfrac_nonneg t]

/-- Comparison `t < n` in terms of `tfloor t`. -/
theorem lt_natCast_iff_tfloor_lt (t : Time) (n : ℕ) : t < (n : Time) ↔ tfloor t < n := by
  constructor
  · intro h
    have hq : (tfloor t : ℚ) < (n : ℚ) := lt_of_le_of_lt (tfloor_le_coe t) (by exact_mod_cast h)
    exact_mod_cast hq
  · intro h
    have h1 : (tfloor t : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast h
    have hq : (t : ℚ) < (n : ℚ) := lt_of_lt_of_le (coe_lt_tfloor_add_one t) h1
    exact_mod_cast hq

/-- Comparison `t ≤ n` in terms of `tfloor t` and `tfrac t`. -/
theorem le_natCast_iff_tfloor_tfrac (t : Time) (n : ℕ) :
    t ≤ (n : Time) ↔ tfloor t < n ∨ (tfloor t = n ∧ tfrac t = 0) := by
  rw [le_iff_lt_or_eq, lt_natCast_iff_tfloor_lt, eq_natCast_iff_tfloor_tfrac]

/-! ## Clock Valuations, Time Elapse, and Clock Resets -/

/-- A clock valuation assigning a non-negative rational reading to each of `k` clocks. -/
abbrev Val (k : ℕ) : Type := Fin k → Time

/-- The initial all-zero clock valuation. -/
def zeroVal (k : ℕ) : Val k := fun _ => 0

/-- Advances every clock in valuation `v` uniformly by delay `d : Time`. -/
def delayVal {k : ℕ} (v : Val k) (d : Time) : Val k := fun x => v x + d

/-- Resets every clock in `R : Finset (Fin k)` to `0` while leaving all other clocks unchanged. -/
def resetVal {k : ℕ} (v : Val k) (R : Finset (Fin k)) : Val k :=
  fun x => if x ∈ R then 0 else v x

/-- Delaying by `0` leaves a clock valuation unchanged. -/
@[simp] theorem delayVal_zero {k : ℕ} (v : Val k) : delayVal v 0 = v := by
  funext x
  simp [delayVal]

/-- Consecutive delays compose additively. -/
theorem delayVal_add {k : ℕ} (v : Val k) (d₁ d₂ : Time) :
    delayVal (delayVal v d₁) d₂ = delayVal v (d₁ + d₂) := by
  funext x
  simp [delayVal, add_assoc]

/-- Resetting the empty set of clocks leaves a valuation unchanged. -/
@[simp] theorem resetVal_empty {k : ℕ} (v : Val k) : resetVal v ∅ = v := by
  funext x
  simp [resetVal]

/-- Evaluating a reset valuation at a reset clock returns `0`. -/
theorem resetVal_mem {k : ℕ} (v : Val k) {R : Finset (Fin k)} {x : Fin k} (hx : x ∈ R) :
    resetVal v R x = 0 := by
  simp [resetVal, hx]

/-- Evaluating a reset valuation at a non-reset clock preserves its reading. -/
theorem resetVal_not_mem {k : ℕ} (v : Val k) {R : Finset (Fin k)} {x : Fin k} (hx : x ∉ R) :
    resetVal v R x = v x := by
  simp [resetVal, hx]

/-! ## Clock Constraints (Guards) -/

/-- Syntax of integer-bounded clock constraints over `k` clocks (Alur–Dill 1994 §3.1). -/
inductive ClockConstr (k : ℕ) where
  | tt : ClockConstr k
  | lt : Fin k → ℕ → ClockConstr k
  | le : Fin k → ℕ → ClockConstr k
  | eq : Fin k → ℕ → ClockConstr k
  | ge : Fin k → ℕ → ClockConstr k
  | gt : Fin k → ℕ → ClockConstr k
  | and : ClockConstr k → ClockConstr k → ClockConstr k
  deriving DecidableEq, Repr

/-- Propositional satisfaction of a clock constraint `g` by valuation `v`. -/
def satConstr {k : ℕ} (v : Val k) : ClockConstr k → Prop
  | .tt => True
  | .lt x n => v x < (n : Time)
  | .le x n => v x ≤ (n : Time)
  | .eq x n => v x = (n : Time)
  | .ge x n => (n : Time) ≤ v x
  | .gt x n => (n : Time) < v x
  | .and g₁ g₂ => satConstr v g₁ ∧ satConstr v g₂

/-- Computable Boolean evaluator for clock constraint satisfaction. -/
def satConstrBool {k : ℕ} (v : Val k) : ClockConstr k → Bool
  | .tt => true
  | .lt x n => decide (v x < (n : Time))
  | .le x n => decide (v x ≤ (n : Time))
  | .eq x n => decide (v x = (n : Time))
  | .ge x n => decide ((n : Time) ≤ v x)
  | .gt x n => decide ((n : Time) < v x)
  | .and g₁ g₂ => satConstrBool v g₁ && satConstrBool v g₂

/-- Soundness and completeness of `satConstrBool` with respect to `satConstr`. -/
theorem satConstrBool_eq_true_iff {k : ℕ} (v : Val k) (g : ClockConstr k) :
    satConstrBool v g = true ↔ satConstr v g := by
  induction g with
  | tt => simp [satConstrBool, satConstr]
  | lt x n => simp [satConstrBool, satConstr]
  | le x n => simp [satConstrBool, satConstr]
  | eq x n => simp [satConstrBool, satConstr]
  | ge x n => simp [satConstrBool, satConstr]
  | gt x n => simp [satConstrBool, satConstr]
  | and g₁ g₂ ih₁ ih₂ =>
    simp [satConstrBool, satConstr, ih₁, ih₂]

/-- Decidability instance for `satConstr` backed by `satConstrBool`. -/
instance instDecidableSatConstr {k : ℕ} (v : Val k) (g : ClockConstr k) :
    Decidable (satConstr v g) :=
  decidable_of_iff (satConstrBool v g = true) (satConstrBool_eq_true_iff v g)

/-- Maximal natural-number constant compared against clock `x` in guard `g`. -/
def maxConstrConst {k : ℕ} : ClockConstr k → Fin k → ℕ
  | .tt, _ => 0
  | .lt y n, x => if y = x then n else 0
  | .le y n, x => if y = x then n else 0
  | .eq y n, x => if y = x then n else 0
  | .ge y n, x => if y = x then n else 0
  | .gt y n, x => if y = x then n else 0
  | .and g₁ g₂, x => max (maxConstrConst g₁ x) (maxConstrConst g₂ x)

/-- Predicate asserting that every atomic comparison on clock `x` in `g` uses a constant `≤ c x`. -/
def ConstrBoundedBy {k : ℕ} (c : Fin k → ℕ) : ClockConstr k → Prop
  | .tt => True
  | .lt x n => n ≤ c x
  | .le x n => n ≤ c x
  | .eq x n => n ≤ c x
  | .ge x n => n ≤ c x
  | .gt x n => n ≤ c x
  | .and g₁ g₂ => ConstrBoundedBy c g₁ ∧ ConstrBoundedBy c g₂

/-- A guard `g` is bounded by `c` iff `maxConstrConst g x ≤ c x` for every clock `x`. -/
theorem constrBoundedBy_iff_maxConstrConst_le {k : ℕ} (c : Fin k → ℕ) (g : ClockConstr k) :
    ConstrBoundedBy c g ↔ ∀ x : Fin k, maxConstrConst g x ≤ c x := by
  induction g with
  | tt =>
    simp [ConstrBoundedBy, maxConstrConst]
  | lt y n =>
    constructor
    · intro h x
      by_cases hxy : y = x
      · subst hxy; simpa [ConstrBoundedBy, maxConstrConst] using h
      · simp [maxConstrConst, hxy]
    · intro h
      simpa [ConstrBoundedBy, maxConstrConst] using h y
  | le y n =>
    constructor
    · intro h x
      by_cases hxy : y = x
      · subst hxy; simpa [ConstrBoundedBy, maxConstrConst] using h
      · simp [maxConstrConst, hxy]
    · intro h
      simpa [ConstrBoundedBy, maxConstrConst] using h y
  | eq y n =>
    constructor
    · intro h x
      by_cases hxy : y = x
      · subst hxy; simpa [ConstrBoundedBy, maxConstrConst] using h
      · simp [maxConstrConst, hxy]
    · intro h
      simpa [ConstrBoundedBy, maxConstrConst] using h y
  | ge y n =>
    constructor
    · intro h x
      by_cases hxy : y = x
      · subst hxy; simpa [ConstrBoundedBy, maxConstrConst] using h
      · simp [maxConstrConst, hxy]
    · intro h
      simpa [ConstrBoundedBy, maxConstrConst] using h y
  | gt y n =>
    constructor
    · intro h x
      by_cases hxy : y = x
      · subst hxy; simpa [ConstrBoundedBy, maxConstrConst] using h
      · simp [maxConstrConst, hxy]
    · intro h
      simpa [ConstrBoundedBy, maxConstrConst] using h y
  | and g₁ g₂ ih₁ ih₂ =>
    simp only [ConstrBoundedBy, maxConstrConst, ih₁, ih₂, max_le_iff]
    exact ⟨fun ⟨h₁, h₂⟩ x => ⟨h₁ x, h₂ x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

/-- Every guard is bounded by its own `maxConstrConst` ceiling vector. -/
theorem constrBoundedBy_maxConstrConst {k : ℕ} (g : ClockConstr k) :
    ConstrBoundedBy (maxConstrConst g) g :=
  (constrBoundedBy_iff_maxConstrConst_le (maxConstrConst g) g).mpr (fun _ => le_rfl)

/-- Monotonicity of `ConstrBoundedBy` in the ceiling vector `c`. -/
theorem constrBoundedBy_mono {k : ℕ} {c₁ c₂ : Fin k → ℕ} {g : ClockConstr k}
    (hle : ∀ x, c₁ x ≤ c₂ x) (hb : ConstrBoundedBy c₁ g) :
    ConstrBoundedBy c₂ g := by
  rw [constrBoundedBy_iff_maxConstrConst_le] at hb ⊢
  intro x
  exact le_trans (hb x) (hle x)

/-- Reindexes clock references in a guard along a map `f : Fin k₁ → Fin k₂`. -/
def shiftConstr {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) : ClockConstr k₁ → ClockConstr k₂
  | .tt => .tt
  | .lt x n => .lt (f x) n
  | .le x n => .le (f x) n
  | .eq x n => .eq (f x) n
  | .ge x n => .ge (f x) n
  | .gt x n => .gt (f x) n
  | .and g₁ g₂ => .and (shiftConstr f g₁) (shiftConstr f g₂)

/-- Satisfaction of a reindexed guard equals satisfaction under the pulled-back valuation. -/
theorem satConstr_shiftConstr {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂)
    (v : Val k₂) (g : ClockConstr k₁) :
    satConstr v (shiftConstr f g) ↔ satConstr (fun x => v (f x)) g := by
  induction g with
  | tt => simp [shiftConstr, satConstr]
  | lt x n => simp [shiftConstr, satConstr]
  | le x n => simp [shiftConstr, satConstr]
  | eq x n => simp [shiftConstr, satConstr]
  | ge x n => simp [shiftConstr, satConstr]
  | gt x n => simp [shiftConstr, satConstr]
  | and g₁ g₂ ih₁ ih₂ => simp [shiftConstr, satConstr, ih₁, ih₂]

/-! ## Timed Automata, Timed Words, and Runs -/

/-- A discrete transition edge `(src, label, guard, reset, dst)` of a `k`-clock timed automaton. -/
structure TAEdge (Q α : Type) (k : ℕ) where
  -- Source location.
  src : Q
  -- Input alphabet symbol consumed by the transition.
  label : α
  -- Clock constraint enabling the transition.
  guard : ClockConstr k
  -- Subset of clocks reset to `0` upon taking the transition.
  reset : Finset (Fin k)
  -- Destination location.
  dst : Q
  deriving DecidableEq

/-- A finite-word timed automaton over locations `Q`, alphabet `α`, and `k` clocks. -/
structure TimedAut (Q α : Type) (k : ℕ) where
  -- Boolean indicator of initial locations.
  init : Q → Bool
  -- Boolean indicator of accepting locations.
  accept : Q → Bool
  -- Finite list of guarded reset transitions.
  edges : List (TAEdge Q α k)

/-- Maximal integer constant appearing on clock `x` across all edges of `A`. -/
def TimedAut.maxConst {Q α : Type} {k : ℕ} (A : TimedAut Q α k) (x : Fin k) : ℕ :=
  A.edges.foldl (fun m e => max m (maxConstrConst e.guard x)) 0

/-- Helper: `foldl max` is always at least its initial accumulator. -/
private theorem foldl_max_ge_init {β : Type} (f : β → ℕ) (l : List β) (m : ℕ) :
    m ≤ l.foldl (fun acc a => max acc (f a)) m := by
  induction l generalizing m with
  | nil => exact le_rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left m (f a)) (ih (max m (f a)))

/-- Helper: `foldl max` dominates `f e` for every `e ∈ l`. -/
private theorem foldl_max_ge_mem {β : Type} (f : β → ℕ) (l : List β) (m : ℕ)
    {e : β} (he : e ∈ l) :
    f e ≤ l.foldl (fun acc a => max acc (f a)) m := by
  induction l generalizing m with
  | nil => cases he
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | hmem
    · exact le_trans (le_max_right m (f e)) (foldl_max_ge_init f rest (max m (f e)))
    · exact ih (max m (f a)) hmem

/-- Every edge guard in `A.edges` is bounded by `A.maxConst`. -/
theorem TimedAut.guard_boundedBy_maxConst {Q α : Type} {k : ℕ} (A : TimedAut Q α k)
    {e : TAEdge Q α k} (he : e ∈ A.edges) :
    ConstrBoundedBy A.maxConst e.guard := by
  rw [constrBoundedBy_iff_maxConstrConst_le]
  intro x
  exact foldl_max_ge_mem (fun e' => maxConstrConst e'.guard x) A.edges 0 he

/-- A finite timed word is a list of `(symbol, timestamp)` pairs. -/
abbrev TimedWord (α : Type) : Type := List (α × Time)

/-- Monotonicity predicate asserting timestamps in `w` are non-decreasing starting from `t₀`. -/
def IsMonotoneFrom {α : Type} (t₀ : Time) : TimedWord α → Prop
  | [] => True
  | (_, t) :: rest => t₀ ≤ t ∧ IsMonotoneFrom t rest

/-- A valid finite timed word has non-decreasing non-negative timestamps (starting from `0`). -/
def IsTimedWord {α : Type} (w : TimedWord α) : Prop :=
  IsMonotoneFrom 0 w

/-- Weakening the lower bound `t₀` in `IsMonotoneFrom`. -/
theorem isMonotoneFrom_mono {α : Type} {t₀ t₁ : Time} {w : TimedWord α}
    (hle : t₀ ≤ t₁) (hw : IsMonotoneFrom t₁ w) : IsMonotoneFrom t₀ w := by
  cases w with
  | nil => trivial
  | cons hd tl =>
    exact ⟨le_trans hle hw.1, hw.2⟩

/-- Every timestamp in a word satisfying `IsMonotoneFrom t₀` is at least `t₀`. -/
theorem isMonotoneFrom_le_get {α : Type} {t₀ : Time} {w : TimedWord α}
    (hw : IsMonotoneFrom t₀ w) (i : Fin w.length) : t₀ ≤ (w.get i).2 := by
  induction w generalizing t₀ with
  | nil => exact Fin.elim0 i
  | cons hd tl ih =>
    rcases hd with ⟨a, t⟩
    rcases hw with ⟨ht, htl⟩
    cases i using Fin.cases with
    | zero => exact ht
    | succ j => exact le_trans ht (ih htl j)

/-- Indices in a monotone timed word satisfy `i ≤ j → (w.get i).2 ≤ (w.get j).2`. -/
theorem isMonotoneFrom_monotone {α : Type} {t₀ : Time} {w : TimedWord α}
    (hw : IsMonotoneFrom t₀ w) {i j : Fin w.length} (hij : i ≤ j) :
    (w.get i).2 ≤ (w.get j).2 := by
  induction w generalizing t₀ with
  | nil => exact Fin.elim0 i
  | cons hd tl ih =>
    rcases hd with ⟨a, t⟩
    rcases hw with ⟨_, htl⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j' => exact isMonotoneFrom_le_get htl j'
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact False.elim (Nat.not_succ_le_zero i'.val hij)
      | succ j' => exact ih htl (Nat.le_of_succ_le_succ hij)

/-- Untime projection erasing timestamps from a timed word. -/
def untimeWord {α : Type} (w : TimedWord α) : List α :=
  w.map Prod.fst

/-- Untime projection of a timed language `L ⊆ TimedWord α`. -/
def untimeLang {α : Type} (L : Set (TimedWord α)) : Set (List α) :=
  untimeWord '' L

/-- Inductive run relation `TARun A q v t₀ w q' v'` executing `A` on timed word `w` starting from
    location `q`, clock valuation `v`, and global timestamp `t₀`. -/
inductive TARun {Q α : Type} {k : ℕ} (A : TimedAut Q α k) :
    Q → Val k → Time → TimedWord α → Q → Val k → Prop where
  | nil {q : Q} {v : Val k} {t₀ : Time} :
      TARun A q v t₀ [] q v
  | cons {q q' q'' : Q} {v v' v'' : Val k} {t₀ t : Time} {a : α}
      {rest : TimedWord α} {e : TAEdge Q α k}
      (ht : t₀ ≤ t)
      (he : e ∈ A.edges)
      (hsrc : e.src = q)
      (hlab : e.label = a)
      (hgd : satConstr (delayVal v (t - t₀)) e.guard)
      (hrst : v' = resetVal (delayVal v (t - t₀)) e.reset)
      (hdst : e.dst = q')
      (hrest : TARun A q' v' t rest q'' v'') :
      TARun A q v t₀ ((a, t) :: rest) q'' v''

/-- Every timed word with a valid run from timestamp `t₀` is monotone from `t₀`. -/
theorem TARun.isMonotoneFrom {Q α : Type} {k : ℕ} {A : TimedAut Q α k}
    {q q' : Q} {v v' : Val k} {t₀ : Time} {w : TimedWord α}
    (h : TARun A q v t₀ w q' v') : IsMonotoneFrom t₀ w := by
  induction h with
  | nil => trivial
  | cons ht _ _ _ _ _ _ _ ih => exact ⟨ht, ih⟩

/-- Concatenation of two consecutive timed automaton runs across an append `w₁ ++ w₂`. -/
theorem TARun.append {Q α : Type} {k : ℕ} {A : TimedAut Q α k}
    {q₀ q₁ q₂ : Q} {v₀ v₁ v₂ : Val k} {t₀ t₁ : Time} {w₁ w₂ : TimedWord α}
    (h₁ : TARun A q₀ v₀ t₀ w₁ q₁ v₁)
    (ht : (w₁ = [] ∧ t₁ = t₀) ∨ ∃ a, w₁.getLast? = some (a, t₁))
    (h₂ : TARun A q₁ v₁ t₁ w₂ q₂ v₂) :
    TARun A q₀ v₀ t₀ (w₁ ++ w₂) q₂ v₂ := by
  induction h₁ with
  | nil =>
    rcases ht with ⟨_, rfl⟩ | ⟨a, hlast⟩
    · exact h₂
    · simp at hlast
  | @cons q q' q'' v v' v'' t₀' t a rest e ht₀ he hsrc hlab hgd hrst hdst hrest ih =>
    cases rest with
    | nil =>
      cases hrest
      have ht_eq : t₁ = t := by
        rcases ht with ⟨hnil, _⟩ | ⟨a', hlast⟩
        · cases hnil
        · simp at hlast
          exact hlast.2.symm
      subst ht_eq
      exact TARun.cons ht₀ he hsrc hlab hgd hrst hdst h₂
    | cons hd tl =>
      have ht' : (hd :: tl = [] ∧ t₁ = t) ∨ ∃ a', (hd :: tl).getLast? = some (a', t₁) := by
        right
        rcases ht with ⟨hnil, _⟩ | ⟨a', hlast⟩
        · cases hnil
        · rw [List.getLast?_cons_cons] at hlast
          exact ⟨a', hlast⟩
      exact TARun.cons ht₀ he hsrc hlab hgd hrst hdst (ih ht' h₂)

/-- Splitting a timed automaton run along `w₁ ++ w₂` at the final timestamp of `w₁`. -/
theorem TARun.split_append {Q α : Type} {k : ℕ} {A : TimedAut Q α k}
    {q₀ q₂ : Q} {v₀ v₂ : Val k} {t₀ : Time} {w₁ w₂ : TimedWord α}
    (h : TARun A q₀ v₀ t₀ (w₁ ++ w₂) q₂ v₂) :
    ∃ q₁ v₁ t₁,
      TARun A q₀ v₀ t₀ w₁ q₁ v₁ ∧
      ((w₁ = [] ∧ t₁ = t₀) ∨ ∃ a, w₁.getLast? = some (a, t₁)) ∧
      TARun A q₁ v₁ t₁ w₂ q₂ v₂ := by
  induction w₁ generalizing q₀ v₀ t₀ with
  | nil =>
    exact ⟨q₀, v₀, t₀, TARun.nil, Or.inl ⟨rfl, rfl⟩, h⟩
  | cons hd tl ih =>
    rcases hd with ⟨a, t⟩
    cases h with
    | cons ht he hsrc hlab hgd hrst hdst hrest =>
      obtain ⟨q₁, v₁, t₁, h₁, hlast, h₂⟩ := ih hrest
      refine ⟨q₁, v₁, t₁, TARun.cons ht he hsrc hlab hgd hrst hdst h₁, ?_, h₂⟩
      cases tl with
      | nil =>
        rcases hlast with ⟨_, rfl⟩ | ⟨a', hnone⟩
        · right; exact ⟨a, by simp⟩
        · simp at hnone
      | cons hd' tl' =>
        rcases hlast with ⟨habs, _⟩ | ⟨a', hsome⟩
        · cases habs
        · right; exact ⟨a', by rw [List.getLast?_cons_cons]; exact hsome⟩

/-- Acceptance of a timed word `w` by timed automaton `A`. -/
def TimedAut.Accepts {Q α : Type} {k : ℕ} (A : TimedAut Q α k) (w : TimedWord α) : Prop :=
  ∃ q₀ qf vf, A.init q₀ = true ∧ A.accept qf = true ∧ TARun A q₀ (zeroVal k) 0 w qf vf

/-- The timed language recognized by timed automaton `A`. -/
def timedLang {Q α : Type} {k : ℕ} (A : TimedAut Q α k) : Set (TimedWord α) :=
  { w | A.Accepts w }

/-- Every word in `timedLang A` is a valid monotone timed word. -/
theorem isTimedWord_of_mem_timedLang {Q α : Type} {k : ℕ} {A : TimedAut Q α k}
    {w : TimedWord α} (hw : w ∈ timedLang A) : IsTimedWord w := by
  rcases hw with ⟨_, _, _, _, _, hrun⟩
  exact hrun.isMonotoneFrom

/-! ## Equivalent Delay-Based Run Semantics -/

/-- Delay-based run relation `TADelayRun A q v u q' v'` over an untimed word `u : List α`,
    quantifying existentially over non-negative delays at each symbol. -/
inductive TADelayRun {Q α : Type} {k : ℕ} (A : TimedAut Q α k) :
    Q → Val k → List α → Q → Val k → Prop where
  | nil {q : Q} {v : Val k} :
      TADelayRun A q v [] q v
  | cons {q q' q'' : Q} {v v' v'' : Val k} {d : Time} {a : α} {rest : List α}
      {e : TAEdge Q α k}
      (he : e ∈ A.edges)
      (hsrc : e.src = q)
      (hlab : e.label = a)
      (hgd : satConstr (delayVal v d) e.guard)
      (hrst : v' = resetVal (delayVal v d) e.reset)
      (hdst : e.dst = q')
      (hrest : TADelayRun A q' v' rest q'' v'') :
      TADelayRun A q v (a :: rest) q'' v''

/-- Every timestamped `TARun` projects to a `TADelayRun` on `untimeWord w`. -/
theorem TARun.toDelayRun {Q α : Type} {k : ℕ} {A : TimedAut Q α k}
    {q q' : Q} {v v' : Val k} {t₀ : Time} {w : TimedWord α}
    (h : TARun A q v t₀ w q' v') :
    TADelayRun A q v (untimeWord w) q' v' := by
  induction h with
  | nil => exact TADelayRun.nil
  | cons _ he hsrc hlab hgd hrst hdst _ ih =>
    exact TADelayRun.cons he hsrc hlab hgd hrst hdst ih

/-- Every `TADelayRun` lifts from any starting timestamp `t₀` to a concrete timestamped `TARun`
    whose untiming equals `u`. -/
theorem TADelayRun.toTARun {Q α : Type} {k : ℕ} {A : TimedAut Q α k}
    {q q' : Q} {v v' : Val k} {u : List α}
    (h : TADelayRun A q v u q' v') (t₀ : Time) :
    ∃ w : TimedWord α, untimeWord w = u ∧ TARun A q v t₀ w q' v' := by
  induction h generalizing t₀ with
  | nil =>
    exact ⟨[], rfl, TARun.nil⟩
  | @cons q q' q'' v v' v'' d a rest e he hsrc hlab hgd hrst hdst _ ih =>
    obtain ⟨wrest, hu, hrun⟩ := ih (t₀ + d)
    refine ⟨(a, t₀ + d) :: wrest, ?_, ?_⟩
    · change a :: untimeWord wrest = a :: rest
      rw [hu]
    · have hle : t₀ ≤ t₀ + d := le_self_add
      have hsub : t₀ + d - t₀ = d := add_tsub_cancel_left t₀ d
      exact TARun.cons hle he hsrc hlab (by rwa [hsub]) (by rwa [hsub]) hdst hrun

/-- An untimed word `u` lies in `untimeLang (timedLang A)` iff `A` has an accepting `TADelayRun`
    on `u`. -/
theorem mem_untimeLang_timedLang_iff_delayRun {Q α : Type} {k : ℕ}
    (A : TimedAut Q α k) (u : List α) :
    u ∈ untimeLang (timedLang A) ↔
      ∃ q₀ qf vf, A.init q₀ = true ∧ A.accept qf = true ∧
        TADelayRun A q₀ (zeroVal k) u qf vf := by
  constructor
  · rintro ⟨w, ⟨q₀, qf, vf, hi, ha, hrun⟩, rfl⟩
    exact ⟨q₀, qf, vf, hi, ha, hrun.toDelayRun⟩
  · rintro ⟨q₀, qf, vf, hi, ha, hdrun⟩
    obtain ⟨w, rfl, hrun⟩ := hdrun.toTARun 0
    exact ⟨w, ⟨q₀, qf, vf, hi, ha, hrun⟩, rfl⟩

/-! ## Closure Under Union and Intersection (Alur–Dill 1994 §3.2) -/

/-- Lifts a left automaton edge into the disjoint-union clock/location space. -/
def liftLeftEdge {Q₁ Q₂ α : Type} {k₁ k₂ : ℕ} (e : TAEdge Q₁ α k₁) :
    TAEdge (Q₁ ⊕ Q₂) α (k₁ + k₂) where
  src := Sum.inl e.src
  label := e.label
  guard := shiftConstr (Fin.castAdd k₂) e.guard
  reset := e.reset.image (Fin.castAdd k₂)
  dst := Sum.inl e.dst

/-- Lifts a right automaton edge into the disjoint-union clock/location space. -/
def liftRightEdge {Q₁ Q₂ α : Type} {k₁ k₂ : ℕ} (e : TAEdge Q₂ α k₂) :
    TAEdge (Q₁ ⊕ Q₂) α (k₁ + k₂) where
  src := Sum.inr e.src
  label := e.label
  guard := shiftConstr (Fin.natAdd k₁) e.guard
  reset := e.reset.image (Fin.natAdd k₁)
  dst := Sum.inr e.dst

/-- Constructive union timed automaton recognizing `timedLang A ∪ timedLang B`. -/
def taUnion {Q₁ Q₂ α : Type} {k₁ k₂ : ℕ} (A : TimedAut Q₁ α k₁) (B : TimedAut Q₂ α k₂) :
    TimedAut (Q₁ ⊕ Q₂) α (k₁ + k₂) where
  init := Sum.elim A.init B.init
  accept := Sum.elim A.accept B.accept
  edges := A.edges.map liftLeftEdge ++ B.edges.map liftRightEdge

/-- Projection of a combined valuation `Val (k₁ + k₂)` onto the left `k₁` clocks. -/
def projLeft {k₁ k₂ : ℕ} (v : Val (k₁ + k₂)) : Val k₁ :=
  fun x => v (Fin.castAdd k₂ x)

/-- Projection of a combined valuation `Val (k₁ + k₂)` onto the right `k₂` clocks. -/
def projRight {k₁ k₂ : ℕ} (v : Val (k₁ + k₂)) : Val k₂ :=
  fun y => v (Fin.natAdd k₁ y)

/-- Glues a pair of valuations `(v₁, v₂)` into a combined valuation `Val (k₁ + k₂)`. -/
def glueVal {k₁ k₂ : ℕ} (v₁ : Val k₁) (v₂ : Val k₂) : Val (k₁ + k₂) :=
  Fin.addCases v₁ v₂

/-- Left projection of `glueVal v₁ v₂` recovers `v₁`. -/
@[simp] theorem projLeft_glueVal {k₁ k₂ : ℕ} (v₁ : Val k₁) (v₂ : Val k₂) :
    projLeft (glueVal v₁ v₂) = v₁ := by
  funext x
  simp [projLeft, glueVal]

/-- Right projection of `glueVal v₁ v₂` recovers `v₂`. -/
@[simp] theorem projRight_glueVal {k₁ k₂ : ℕ} (v₁ : Val k₁) (v₂ : Val k₂) :
    projRight (glueVal v₁ v₂) = v₂ := by
  funext y
  simp [projRight, glueVal]

/-- Gluing the two projections reconstructs the original valuation. -/
theorem glueVal_proj {k₁ k₂ : ℕ} (v : Val (k₁ + k₂)) :
    glueVal (projLeft v) (projRight v) = v := by
  funext z
  refine Fin.addCases ?_ ?_ z
  · intro x; simp [glueVal, projLeft]
  · intro y; simp [glueVal, projRight]

/-- Gluing zero valuations yields the combined zero valuation. -/
@[simp] theorem glueVal_zeroVal (k₁ k₂ : ℕ) :
    glueVal (zeroVal k₁) (zeroVal k₂) = zeroVal (k₁ + k₂) := by
  funext z
  refine Fin.addCases ?_ ?_ z <;> intro _ <;> simp [glueVal, zeroVal]

/-- Delay distributes over `glueVal`. -/
theorem delayVal_glueVal {k₁ k₂ : ℕ} (v₁ : Val k₁) (v₂ : Val k₂) (d : Time) :
    delayVal (glueVal v₁ v₂) d = glueVal (delayVal v₁ d) (delayVal v₂ d) := by
  funext z
  refine Fin.addCases ?_ ?_ z <;> intro _ <;> simp [delayVal, glueVal]

/-- Left projection commutes with `delayVal`. -/
theorem projLeft_delayVal {k₁ k₂ : ℕ} (v : Val (k₁ + k₂)) (d : Time) :
    projLeft (delayVal v d) = delayVal (projLeft v) d := rfl

/-- Right projection commutes with `delayVal`. -/
theorem projRight_delayVal {k₁ k₂ : ℕ} (v : Val (k₁ + k₂)) (d : Time) :
    projRight (delayVal v d) = delayVal (projRight v) d := rfl

/-- Helper: `Fin.castAdd k₂ x` is never equal to `Fin.natAdd k₁ y`. -/
private theorem castAdd_ne_natAdd {k₁ k₂ : ℕ} (x : Fin k₁) (y : Fin k₂) :
    Fin.castAdd k₂ x ≠ Fin.natAdd k₁ y := by
  intro h
  have hv := congr_arg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- Resetting images of `R₁` and `R₂` acts independently on the left and right components. -/
theorem resetVal_glueVal_union {k₁ k₂ : ℕ} (v₁ : Val k₁) (v₂ : Val k₂)
    (R₁ : Finset (Fin k₁)) (R₂ : Finset (Fin k₂)) :
    resetVal (glueVal v₁ v₂) (R₁.image (Fin.castAdd k₂) ∪ R₂.image (Fin.natAdd k₁)) =
      glueVal (resetVal v₁ R₁) (resetVal v₂ R₂) := by
  funext z
  refine Fin.addCases ?_ ?_ z
  · intro x
    simp only [resetVal, glueVal, Fin.addCases_left, Finset.mem_union, Finset.mem_image]
    have hiff : (∃ a ∈ R₁, Fin.castAdd k₂ a = Fin.castAdd k₂ x) ∨
        (∃ b ∈ R₂, Fin.natAdd k₁ b = Fin.castAdd k₂ x) ↔ x ∈ R₁ := by
      constructor
      · rintro (⟨a, ha, heq⟩ | ⟨b, _, heq⟩)
        · have : a = x := Fin.castAdd_injective k₁ k₂ heq
          rwa [← this]
        · exact False.elim (castAdd_ne_natAdd x b heq.symm)
      · intro hx
        exact Or.inl ⟨x, hx, rfl⟩
    simp only [hiff]
  · intro y
    simp only [resetVal, glueVal, Fin.addCases_right, Finset.mem_union, Finset.mem_image]
    have hiff : (∃ a ∈ R₁, Fin.castAdd k₂ a = Fin.natAdd k₁ y) ∨
        (∃ b ∈ R₂, Fin.natAdd k₁ b = Fin.natAdd k₁ y) ↔ y ∈ R₂ := by
      constructor
      · rintro (⟨a, _, heq⟩ | ⟨b, hb, heq⟩)
        · exact False.elim (castAdd_ne_natAdd a y heq)
        · have : b = y := Fin.natAdd_injective k₂ k₁ heq
          rwa [← this]
      · intro hy
        exact Or.inr ⟨y, hy, rfl⟩
    simp only [hiff]

/-- Left projection of resetting only left clocks equals resetting left clocks on `projLeft`. -/
theorem projLeft_resetVal_left {k₁ k₂ : ℕ} (v : Val (k₁ + k₂)) (R₁ : Finset (Fin k₁)) :
    projLeft (resetVal v (R₁.image (Fin.castAdd k₂))) = resetVal (projLeft v) R₁ := by
  funext x
  simp only [projLeft, resetVal, Finset.mem_image]
  have hiff : (∃ a ∈ R₁, Fin.castAdd k₂ a = Fin.castAdd k₂ x) ↔ x ∈ R₁ :=
    ⟨fun ⟨a, ha, h⟩ => by rwa [← Fin.castAdd_injective k₁ k₂ h], fun hx => ⟨x, hx, rfl⟩⟩
  simp only [hiff]

/-- Right projection of resetting only right clocks equals resetting right clocks on `projRight`. -/
theorem projRight_resetVal_right {k₁ k₂ : ℕ} (v : Val (k₁ + k₂)) (R₂ : Finset (Fin k₂)) :
    projRight (resetVal v (R₂.image (Fin.natAdd k₁))) = resetVal (projRight v) R₂ := by
  funext y
  simp only [projRight, resetVal, Finset.mem_image]
  have hiff : (∃ b ∈ R₂, Fin.natAdd k₁ b = Fin.natAdd k₁ y) ↔ y ∈ R₂ :=
    ⟨fun ⟨b, hb, h⟩ => by rwa [← Fin.natAdd_injective k₂ k₁ h], fun hy => ⟨y, hy, rfl⟩⟩
  simp only [hiff]

/-- Lifting a run of `A` into the left component of `taUnion A B`. -/
theorem TARun.liftLeft_union {Q₁ Q₂ α : Type} {k₁ k₂ : ℕ}
    {A : TimedAut Q₁ α k₁} {B : TimedAut Q₂ α k₂}
    {q q' : Q₁} {v v' : Val k₁} {t₀ : Time} {w : TimedWord α}
    (h : TARun A q v t₀ w q' v') (v₂ : Val k₂) :
    ∃ v₂' : Val k₂,
      TARun (taUnion A B) (Sum.inl q) (glueVal v v₂) t₀ w (Sum.inl q') (glueVal v' v₂') := by
  induction h generalizing v₂ with
  | nil => exact ⟨v₂, TARun.nil⟩
  | @cons q q' q'' v v' v'' t₀ t a rest e ht he hsrc hlab hgd hrst hdst _ ih =>
    obtain ⟨v₂'', hrest'⟩ := ih (delayVal v₂ (t - t₀))
    refine ⟨v₂'', ?_⟩
    have he' : liftLeftEdge (Q₂ := Q₂) (k₂ := k₂) e ∈ (taUnion A B).edges :=
      List.mem_append_left _ (List.mem_map_of_mem he)
    have hgd' : satConstr (delayVal (glueVal v v₂) (t - t₀))
        (liftLeftEdge (Q₂ := Q₂) (k₂ := k₂) e).guard := by
      rw [liftLeftEdge, satConstr_shiftConstr, delayVal_glueVal]
      simpa [glueVal] using hgd
    have hrst' : glueVal v' (delayVal v₂ (t - t₀)) =
        resetVal (delayVal (glueVal v v₂) (t - t₀))
          (liftLeftEdge (Q₂ := Q₂) (k₂ := k₂) e).reset := by
      rw [delayVal_glueVal, hrst, liftLeftEdge]
      have h0 := resetVal_glueVal_union (delayVal v (t - t₀)) (delayVal v₂ (t - t₀)) e.reset ∅
      simpa using h0.symm
    exact TARun.cons ht he' (by simp [liftLeftEdge, hsrc]) (by simp [liftLeftEdge, hlab])
      hgd' hrst' (by simp [liftLeftEdge, hdst]) hrest'

/-- Lifting a run of `B` into the right component of `taUnion A B`. -/
theorem TARun.liftRight_union {Q₁ Q₂ α : Type} {k₁ k₂ : ℕ}
    {A : TimedAut Q₁ α k₁} {B : TimedAut Q₂ α k₂}
    {q q' : Q₂} {v v' : Val k₂} {t₀ : Time} {w : TimedWord α}
    (h : TARun B q v t₀ w q' v') (v₁ : Val k₁) :
    ∃ v₁' : Val k₁,
      TARun (taUnion A B) (Sum.inr q) (glueVal v₁ v) t₀ w (Sum.inr q') (glueVal v₁' v') := by
  induction h generalizing v₁ with
  | nil => exact ⟨v₁, TARun.nil⟩
  | @cons q q' q'' v v' v'' t₀ t a rest e ht he hsrc hlab hgd hrst hdst _ ih =>
    obtain ⟨v₁'', hrest'⟩ := ih (delayVal v₁ (t - t₀))
    refine ⟨v₁'', ?_⟩
    have he' : liftRightEdge (Q₁ := Q₁) (k₁ := k₁) e ∈ (taUnion A B).edges :=
      List.mem_append_right _ (List.mem_map_of_mem he)
    have hgd' : satConstr (delayVal (glueVal v₁ v) (t - t₀))
        (liftRightEdge (Q₁ := Q₁) (k₁ := k₁) e).guard := by
      rw [liftRightEdge, satConstr_shiftConstr, delayVal_glueVal]
      simpa [glueVal] using hgd
    have hrst' : glueVal (delayVal v₁ (t - t₀)) v' =
        resetVal (delayVal (glueVal v₁ v) (t - t₀))
          (liftRightEdge (Q₁ := Q₁) (k₁ := k₁) e).reset := by
      rw [delayVal_glueVal, hrst, liftRightEdge]
      have h0 := resetVal_glueVal_union (delayVal v₁ (t - t₀)) (delayVal v (t - t₀)) ∅ e.reset
      simpa using h0.symm
    exact TARun.cons ht he' (by simp [liftRightEdge, hsrc]) (by simp [liftRightEdge, hlab])
      hgd' hrst' (by simp [liftRightEdge, hdst]) hrest'

/-- Projecting a run of `taUnion A B` starting in `Sum.inl q` down to `A`. -/
theorem TARun.projLeft_union {Q₁ Q₂ α : Type} {k₁ k₂ : ℕ}
    {A : TimedAut Q₁ α k₁} {B : TimedAut Q₂ α k₂}
    {q : Q₁} {qf : Q₁ ⊕ Q₂} {v vf : Val (k₁ + k₂)} {t₀ : Time} {w : TimedWord α}
    (h : TARun (taUnion A B) (Sum.inl q) v t₀ w qf vf) :
    ∃ qf₁ : Q₁, qf = Sum.inl qf₁ ∧ TARun A q (projLeft v) t₀ w qf₁ (projLeft vf) := by
  generalize hq : (Sum.inl q : Q₁ ⊕ Q₂) = qs at h
  induction h generalizing q with
  | nil =>
    subst hq
    exact ⟨q, rfl, TARun.nil⟩
  | @cons qs q' q'' v v' v'' t₀ t a rest e ht he hsrc hlab hgd hrst hdst _ ih =>
    subst hq
    rcases List.mem_append.mp he with hL | hR
    · rcases List.mem_map.mp hL with ⟨e₁, he₁, rfl⟩
      have hsrc₁ : e₁.src = q := Sum.inl.inj hsrc
      have hdst₁ : q' = Sum.inl e₁.dst := hdst.symm
      obtain ⟨qf₁, rfl, hrun₁⟩ := ih hdst₁.symm
      refine ⟨qf₁, rfl, ?_⟩
      have hgd₁ : satConstr (delayVal (projLeft v) (t - t₀)) e₁.guard := by
        rw [liftLeftEdge, satConstr_shiftConstr] at hgd
        exact hgd
      have hrst₁ : projLeft v' = resetVal (delayVal (projLeft v) (t - t₀)) e₁.reset := by
        rw [hrst, liftLeftEdge, projLeft_resetVal_left, projLeft_delayVal]
      exact TARun.cons ht he₁ hsrc₁ hlab hgd₁ hrst₁ rfl hrun₁
    · rcases List.mem_map.mp hR with ⟨e₂, _, rfl⟩
      simp [liftRightEdge] at hsrc

/-- Projecting a run of `taUnion A B` starting in `Sum.inr q` down to `B`. -/
theorem TARun.projRight_union {Q₁ Q₂ α : Type} {k₁ k₂ : ℕ}
    {A : TimedAut Q₁ α k₁} {B : TimedAut Q₂ α k₂}
    {q : Q₂} {qf : Q₁ ⊕ Q₂} {v vf : Val (k₁ + k₂)} {t₀ : Time} {w : TimedWord α}
    (h : TARun (taUnion A B) (Sum.inr q) v t₀ w qf vf) :
    ∃ qf₂ : Q₂, qf = Sum.inr qf₂ ∧ TARun B q (projRight v) t₀ w qf₂ (projRight vf) := by
  generalize hq : (Sum.inr q : Q₁ ⊕ Q₂) = qs at h
  induction h generalizing q with
  | nil =>
    subst hq
    exact ⟨q, rfl, TARun.nil⟩
  | @cons qs q' q'' v v' v'' t₀ t a rest e ht he hsrc hlab hgd hrst hdst _ ih =>
    subst hq
    rcases List.mem_append.mp he with hL | hR
    · rcases List.mem_map.mp hL with ⟨e₁, _, rfl⟩
      simp [liftLeftEdge] at hsrc
    · rcases List.mem_map.mp hR with ⟨e₂, he₂, rfl⟩
      have hsrc₂ : e₂.src = q := Sum.inr.inj hsrc
      have hdst₂ : q' = Sum.inr e₂.dst := hdst.symm
      obtain ⟨qf₂, rfl, hrun₂⟩ := ih hdst₂.symm
      refine ⟨qf₂, rfl, ?_⟩
      have hgd₂ : satConstr (delayVal (projRight v) (t - t₀)) e₂.guard := by
        rw [liftRightEdge, satConstr_shiftConstr] at hgd
        exact hgd
      have hrst₂ : projRight v' = resetVal (delayVal (projRight v) (t - t₀)) e₂.reset := by
        rw [hrst, liftRightEdge, projRight_resetVal_right, projRight_delayVal]
      exact TARun.cons ht he₂ hsrc₂ hlab hgd₂ hrst₂ rfl hrun₂

/-- **Alur–Dill (1994 §3.2) Union Closure Theorem:**
    `timedLang (taUnion A B) = timedLang A ∪ timedLang B`. -/
theorem timedLang_taUnion {Q₁ Q₂ α : Type} {k₁ k₂ : ℕ}
    (A : TimedAut Q₁ α k₁) (B : TimedAut Q₂ α k₂) :
    timedLang (taUnion A B) = timedLang A ∪ timedLang B := by
  ext w
  constructor
  · rintro ⟨q₀, qf, vf, hi, ha, hrun⟩
    cases q₀ with
    | inl q₁ =>
      obtain ⟨qf₁, rfl, hrun₁⟩ := hrun.projLeft_union
      left
      refine ⟨q₁, qf₁, projLeft vf, hi, ha, ?_⟩
      have hz : projLeft (zeroVal (k₁ + k₂)) = zeroVal k₁ := rfl
      rwa [hz] at hrun₁
    | inr q₂ =>
      obtain ⟨qf₂, rfl, hrun₂⟩ := hrun.projRight_union
      right
      refine ⟨q₂, qf₂, projRight vf, hi, ha, ?_⟩
      have hz : projRight (zeroVal (k₁ + k₂)) = zeroVal k₂ := rfl
      rwa [hz] at hrun₂
  · rintro (⟨q₀, qf, vf, hi, ha, hrun⟩ | ⟨q₀, qf, vf, hi, ha, hrun⟩)
    · obtain ⟨v₂', hrun'⟩ := hrun.liftLeft_union (B := B) (zeroVal k₂)
      rw [glueVal_zeroVal] at hrun'
      exact ⟨Sum.inl q₀, Sum.inl qf, glueVal vf v₂', hi, ha, hrun'⟩
    · obtain ⟨v₁', hrun'⟩ := hrun.liftRight_union (A := A) (zeroVal k₁)
      rw [glueVal_zeroVal] at hrun'
      exact ⟨Sum.inr q₀, Sum.inr qf, glueVal v₁' vf, hi, ha, hrun'⟩

/-- Synchronized product edge combining label-matching edges `e₁` and `e₂` over disjoint clocks. -/
def prodEdge {Q₁ Q₂ α : Type} {k₁ k₂ : ℕ}
    (e₁ : TAEdge Q₁ α k₁) (e₂ : TAEdge Q₂ α k₂) : TAEdge (Q₁ × Q₂) α (k₁ + k₂) where
  src := (e₁.src, e₂.src)
  label := e₁.label
  guard := ClockConstr.and (shiftConstr (Fin.castAdd k₂) e₁.guard)
    (shiftConstr (Fin.natAdd k₁) e₂.guard)
  reset := e₁.reset.image (Fin.castAdd k₂) ∪ e₂.reset.image (Fin.natAdd k₁)
  dst := (e₁.dst, e₂.dst)

/-- Constructive synchronized product timed automaton recognizing `timedLang A ∩ timedLang B`. -/
def taInter {Q₁ Q₂ α : Type} [DecidableEq α] {k₁ k₂ : ℕ}
    (A : TimedAut Q₁ α k₁) (B : TimedAut Q₂ α k₂) :
    TimedAut (Q₁ × Q₂) α (k₁ + k₂) where
  init := fun p => A.init p.1 && B.init p.2
  accept := fun p => A.accept p.1 && B.accept p.2
  edges := A.edges.flatMap fun e₁ =>
    (B.edges.filter fun e₂ => decide (e₁.label = e₂.label)).map fun e₂ => prodEdge e₁ e₂

/-- Membership characterization for edges of `taInter A B`. -/
theorem mem_taInter_edges {Q₁ Q₂ α : Type} [DecidableEq α] {k₁ k₂ : ℕ}
    (A : TimedAut Q₁ α k₁) (B : TimedAut Q₂ α k₂) (e : TAEdge (Q₁ × Q₂) α (k₁ + k₂)) :
    e ∈ (taInter A B).edges ↔
      ∃ e₁ ∈ A.edges, ∃ e₂ ∈ B.edges, e₁.label = e₂.label ∧ e = prodEdge e₁ e₂ := by
  simp only [taInter, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e₁, he₁, e₂, ⟨he₂, hlab⟩, rfl⟩
    exact ⟨e₁, he₁, e₂, he₂, hlab, rfl⟩
  · rintro ⟨e₁, he₁, e₂, he₂, hlab, rfl⟩
    exact ⟨e₁, he₁, e₂, ⟨he₂, hlab⟩, rfl⟩

/-- Pairing two synchronized runs of `A` and `B` on the same timed word `w` into a run of
    `taInter A B`. -/
theorem TARun.pair_inter {Q₁ Q₂ α : Type} [DecidableEq α] {k₁ k₂ : ℕ}
    {A : TimedAut Q₁ α k₁} {B : TimedAut Q₂ α k₂}
    {q₁ q₁' : Q₁} {q₂ q₂' : Q₂} {v₁ v₁' : Val k₁} {v₂ v₂' : Val k₂}
    {t₀ : Time} {w : TimedWord α}
    (h₁ : TARun A q₁ v₁ t₀ w q₁' v₁')
    (h₂ : TARun B q₂ v₂ t₀ w q₂' v₂') :
    TARun (taInter A B) (q₁, q₂) (glueVal v₁ v₂) t₀ w (q₁', q₂') (glueVal v₁' v₂') := by
  induction h₁ generalizing q₂ v₂ with
  | nil =>
    cases h₂
    exact TARun.nil
  | @cons q₁ q₁m q₁f v₁ v₁m v₁f t₀ t a rest e₁ ht he₁ hsrc₁ hlab₁ hgd₁ hrst₁ hdst₁ _ ih =>
    cases h₂ with
    | @cons _ q₂m _ _ v₂m _ _ _ _ _ e₂ _ he₂ hsrc₂ hlab₂ hgd₂ hrst₂ hdst₂ hrest₂ =>
      have he : prodEdge e₁ e₂ ∈ (taInter A B).edges :=
        (mem_taInter_edges A B _).mpr ⟨e₁, he₁, e₂, he₂, hlab₁.trans hlab₂.symm, rfl⟩
      have hgd : satConstr (delayVal (glueVal v₁ v₂) (t - t₀)) (prodEdge e₁ e₂).guard := by
        rw [prodEdge, satConstr, satConstr_shiftConstr, satConstr_shiftConstr, delayVal_glueVal]
        exact ⟨by simpa [glueVal] using hgd₁, by simpa [glueVal] using hgd₂⟩
      have hrst : glueVal v₁m v₂m =
          resetVal (delayVal (glueVal v₁ v₂) (t - t₀)) (prodEdge e₁ e₂).reset := by
        rw [delayVal_glueVal, hrst₁, hrst₂, prodEdge, resetVal_glueVal_union]
      exact TARun.cons ht he (by simp [prodEdge, hsrc₁, hsrc₂])
        (by simp [prodEdge, hlab₁]) hgd hrst (by simp [prodEdge, hdst₁, hdst₂]) (ih hrest₂)

/-- Projecting a run of `taInter A B` onto both component runs of `A` and `B`. -/
theorem TARun.unpair_inter {Q₁ Q₂ α : Type} [DecidableEq α] {k₁ k₂ : ℕ}
    {A : TimedAut Q₁ α k₁} {B : TimedAut Q₂ α k₂}
    {q q' : Q₁ × Q₂} {v v' : Val (k₁ + k₂)} {t₀ : Time} {w : TimedWord α}
    (h : TARun (taInter A B) q v t₀ w q' v') :
    TARun A q.1 (projLeft v) t₀ w q'.1 (projLeft v') ∧
      TARun B q.2 (projRight v) t₀ w q'.2 (projRight v') := by
  induction h with
  | nil => exact ⟨TARun.nil, TARun.nil⟩
  | @cons q q' q'' v v' v'' t₀ t a rest e ht he hsrc hlab hgd hrst hdst _ ih =>
    obtain ⟨e₁, he₁, e₂, he₂, hlabEq, rfl⟩ := (mem_taInter_edges A B e).mp he
    rw [prodEdge] at hsrc hlab hgd hrst hdst
    have hsrc₁ : e₁.src = q.1 := congr_arg Prod.fst hsrc
    have hsrc₂ : e₂.src = q.2 := congr_arg Prod.snd hsrc
    have hdst₁ : e₁.dst = q'.1 := congr_arg Prod.fst hdst
    have hdst₂ : e₂.dst = q'.2 := congr_arg Prod.snd hdst
    have hlab₂ : e₂.label = a := hlabEq.symm.trans hlab
    rw [satConstr, satConstr_shiftConstr, satConstr_shiftConstr] at hgd
    have hrst_glued : v' = glueVal (resetVal (delayVal (projLeft v) (t - t₀)) e₁.reset)
        (resetVal (delayVal (projRight v) (t - t₀)) e₂.reset) := by
      rw [hrst]
      conv_lhs => rw [← glueVal_proj v]
      rw [delayVal_glueVal, resetVal_glueVal_union]
    have hrst₁ : projLeft v' = resetVal (delayVal (projLeft v) (t - t₀)) e₁.reset := by
      rw [hrst_glued, projLeft_glueVal]
    have hrst₂ : projRight v' = resetVal (delayVal (projRight v) (t - t₀)) e₂.reset := by
      rw [hrst_glued, projRight_glueVal]
    exact ⟨TARun.cons ht he₁ hsrc₁ hlab hgd.1 hrst₁ hdst₁ ih.1,
           TARun.cons ht he₂ hsrc₂ hlab₂ hgd.2 hrst₂ hdst₂ ih.2⟩

/-- **Alur–Dill (1994 §3.2) Intersection Closure Theorem:**
    `timedLang (taInter A B) = timedLang A ∩ timedLang B`. -/
theorem timedLang_taInter {Q₁ Q₂ α : Type} [DecidableEq α] {k₁ k₂ : ℕ}
    (A : TimedAut Q₁ α k₁) (B : TimedAut Q₂ α k₂) :
    timedLang (taInter A B) = timedLang A ∩ timedLang B := by
  ext w
  constructor
  · rintro ⟨⟨q₁, q₂⟩, ⟨qf₁, qf₂⟩, vf, hi, ha, hrun⟩
    simp only [taInter, Bool.and_eq_true] at hi ha
    obtain ⟨h₁, h₂⟩ := hrun.unpair_inter
    exact ⟨⟨q₁, qf₁, projLeft vf, hi.1, ha.1, h₁⟩,
           ⟨q₂, qf₂, projRight vf, hi.2, ha.2, h₂⟩⟩
  · rintro ⟨⟨q₁, qf₁, vf₁, hi₁, ha₁, h₁⟩, ⟨q₂, qf₂, vf₂, hi₂, ha₂, h₂⟩⟩
    have hpair := h₁.pair_inter h₂
    rw [glueVal_zeroVal] at hpair
    refine ⟨(q₁, q₂), (qf₁, qf₂), glueVal vf₁ vf₂, ?_, ?_, hpair⟩
    · simp [taInter, hi₁, hi₂]
    · simp [taInter, ha₁, ha₂]

end PNP.AD94TimedAutomata
