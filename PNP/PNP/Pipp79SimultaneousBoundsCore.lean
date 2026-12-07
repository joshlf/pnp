/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PippengerFischerObliviousTMCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Simultaneous Resource Complexity Models (Pippenger 1979, Part I)

This module establishes the foundational computational models and complexity classes for
Nicholas Pippenger, *On simultaneous resource bounds*, 20th Annual Symposium on Foundations of
Computer Science (FOCS 1979), pp. 307–311, `doi:10.1109/sfcs.1979.29`.

1. **Section 1 (asymptotic growth classes):** polynomial (`IsPoly`), logarithmic (`IsLogBound`),
   and polylogarithmic (`IsPolyLog`) growth predicates using `Nat.log 2 (n + 2) ≥ 1`, together
   with closure under sums, products, powers, logarithms, and exponentiation (`2 ^ O(log n)` is
   polynomial).
2. **Section 2 (layered fan-in-2 Boolean circuits):** `BinOp`, `LayerGate`, and `LayeredCircuit`
   with explicit simultaneous `(size, depth, width)` measures, well-formedness, wire evaluation,
   and simultaneous circuit complexity classes `SIZE_DEPTH`, `SIZE_WIDTH`, `SIZE_DEPTH_WIDTH`,
   `InNCk` (`NC^k`), `InNC` (`NC = ⋃_k NC^k`), `InSizeWidthPolyPolyLog`, and `InPCircuit`.
3. **Section 3 (simultaneous multi-tape Turing machines):** `SimTM k Q Γ` with a read-only input
   tape, a read-only advice/program tape (empty for uniform machines), and `k` read-write work
   tapes. Defines exact simultaneous time, work-tape space (`WorkSpaceBounded`), and head-direction
   reversal counts (`countDirReversals`, `totalReversals`).
4. **Section 4 (oblivious schedules and monotone reversal phases):** `ObliviousSchedule k`,
   `FollowsSchedule`, and `MonotonePhase k`. Proves the exact phase-decomposition theorem
   (`schedule_phase_decomp`): any `T`-step schedule with `R` total reversals partitions `[0, T)`
   into at most `R + 1` contiguous monotone phases, within each of which no head ever revisits a
   cell after leaving it (`monotone_phase_no_revisit`).
5. **Section 5 (simultaneous machine complexity classes):** `TISP`, `TISP_oblivious`,
   `TISP_oblivious_adv`, `REV_TIME_oblivious`, `REV_TIME_oblivious_adv`, `InL`, `InSCk`, `InSC`,
   `InP_TM`, and their basic monotone inclusions.
6. **Section 6 (layered-circuit combinators and Kogge–Stone parallel prefix):** `LayerValid`,
   `mkLayer`, `andAllLayers`, `parAndAll`, `accAcceptLayers`, `compInterval`, `ksStep`, and the
   exact `m × m` Boolean matrix pointer-doubling network (`ksFullLayers`,
   `evalLayers_ksFullLayers`).
7. **Section 7 (universal 3-work-tape micro-instruction machine):** `MicroOp`, `microTM`,
   `execMicroProg`, `microSchedule`, `microTM_run_program`, and composable head/copy combinators.
-/

namespace PNP.Pipp79

open PNP.OracleCircuit
open PNP.PippengerFischerObliviousTMCore

/-! ## Section 1: Asymptotic Growth Predicates (`Poly`, `Log`, `PolyLog`) -/

/-- The shifted binary logarithm `⌊log₂(n + 2)⌋`, which is always at least `1`. -/
def log2Plus2 (n : ℕ) : ℕ := Nat.log 2 (n + 2)

/-- `log2Plus2 n` is always at least `1`. -/
theorem one_le_log2Plus2 (n : ℕ) : 1 ≤ log2Plus2 n := by
  unfold log2Plus2
  exact Nat.le_log_of_pow_le (by omega) (by omega)

/-- `log2Plus2` is monotone. -/
theorem log2Plus2_mono {a b : ℕ} (h : a ≤ b) : log2Plus2 a ≤ log2Plus2 b :=
  Nat.log_mono_right (by omega)

/-- `log2Plus2 n ≤ n + 1` for all `n`. -/
theorem log2Plus2_le_succ (n : ℕ) : log2Plus2 n ≤ n + 1 := by
  unfold log2Plus2
  have hlt : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
  have hlog : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_of_lt_pow (by omega) hlt
  omega

/-- `Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1`. -/
theorem nat_log_mul_le (a b : ℕ) : Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have ha' : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
  have hb' : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega) b
  have hmul : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) := Nat.mul_lt_mul'' ha' hb'
      _ = 2 ^ ((Nat.log 2 a + 1) + (Nat.log 2 b + 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by ring_nf
  have hlt : Nat.log 2 (a * b) < Nat.log 2 a + Nat.log 2 b + 2 :=
    Nat.log_lt_of_lt_pow (Nat.mul_ne_zero (by omega) (by omega)) hmul
  omega

/-- `Nat.log 2 (a ^ e) ≤ e * (Nat.log 2 a + 1)`. -/
theorem nat_log_pow_le (a e : ℕ) : Nat.log 2 (a ^ e) ≤ e * (Nat.log 2 a + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [pow_succ']
      have h := nat_log_mul_le a (a ^ e)
      calc Nat.log 2 (a * a ^ e)
          ≤ Nat.log 2 a + Nat.log 2 (a ^ e) + 1 := h
        _ ≤ Nat.log 2 a + e * (Nat.log 2 a + 1) + 1 := by omega
        _ = (e + 1) * (Nat.log 2 a + 1) := by ring

/-- Polynomial growth: `f n ≤ c · (n + 1)^e` for all `n`. -/
def IsPoly (f : ℕ → ℕ) : Prop :=
  ∃ c e : ℕ, ∀ n, f n ≤ c * (n + 1) ^ e

/-- Logarithmic growth: `f n ≤ c · log2Plus2 n` for all `n`. -/
def IsLogBound (f : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ n, f n ≤ c * log2Plus2 n

/-- Polylogarithmic growth of degree `k`: `f n ≤ c · (log2Plus2 n)^k` for all `n`. -/
def IsPolyLogDeg (k : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ n, f n ≤ c * (log2Plus2 n) ^ k

/-- Polylogarithmic growth: `f n ≤ c · (log2Plus2 n)^k` for some `c, k`. -/
def IsPolyLog (f : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, IsPolyLogDeg k f

/-- Constant functions are polynomially bounded. -/
theorem IsPoly.const (c : ℕ) : IsPoly (fun _ => c) :=
  ⟨c, 0, fun n => by simp⟩

/-- The identity function is polynomially bounded. -/
theorem IsPoly.id : IsPoly (fun n => n) :=
  ⟨1, 1, fun n => by simp⟩

/-- Downward closure of `IsPoly`. -/
theorem IsPoly.of_le {f g : ℕ → ℕ} (hfg : ∀ n, f n ≤ g n) (hg : IsPoly g) : IsPoly f := by
  obtain ⟨c, e, h⟩ := hg
  exact ⟨c, e, fun n => (hfg n).trans (h n)⟩

/-- Sum of two polynomially bounded functions is polynomially bounded. -/
theorem IsPoly.add {f g : ℕ → ℕ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun n => f n + g n) := by
  obtain ⟨c₁, e₁, h₁⟩ := hf
  obtain ⟨c₂, e₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, max e₁ e₂, fun n => ?_⟩
  have hp₁ : (n + 1) ^ e₁ ≤ (n + 1) ^ max e₁ e₂ :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hp₂ : (n + 1) ^ e₂ ≤ (n + 1) ^ max e₁ e₂ :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  calc f n + g n ≤ c₁ * (n + 1) ^ e₁ + c₂ * (n + 1) ^ e₂ := Nat.add_le_add (h₁ n) (h₂ n)
    _ ≤ c₁ * (n + 1) ^ max e₁ e₂ + c₂ * (n + 1) ^ max e₁ e₂ :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hp₁) (Nat.mul_le_mul_left _ hp₂)
    _ = (c₁ + c₂) * (n + 1) ^ max e₁ e₂ := by ring

/-- Product of two polynomially bounded functions is polynomially bounded. -/
theorem IsPoly.mul {f g : ℕ → ℕ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun n => f n * g n) := by
  obtain ⟨c₁, e₁, h₁⟩ := hf
  obtain ⟨c₂, e₂, h₂⟩ := hg
  refine ⟨c₁ * c₂, e₁ + e₂, fun n => ?_⟩
  calc f n * g n ≤ (c₁ * (n + 1) ^ e₁) * (c₂ * (n + 1) ^ e₂) := Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = (c₁ * c₂) * (n + 1) ^ (e₁ + e₂) := by rw [pow_add]; ring

/-- Fixed power of a polynomially bounded function is polynomially bounded. -/
theorem IsPoly.pow {f : ℕ → ℕ} (hf : IsPoly f) (d : ℕ) : IsPoly (fun n => (f n) ^ d) := by
  induction d with
  | zero => simpa using IsPoly.const 1
  | succ d ih =>
      have h := hf.mul ih
      simpa [pow_succ'] using h

/-- `IsLogBound` is equivalent to `IsPolyLogDeg 1`. -/
theorem isLogBound_iff_isPolyLogDeg_one (f : ℕ → ℕ) : IsLogBound f ↔ IsPolyLogDeg 1 f := by
  simp [IsLogBound, IsPolyLogDeg]

/-- Every logarithmic function is polylogarithmic. -/
theorem IsLogBound.to_isPolyLog {f : ℕ → ℕ} (hf : IsLogBound f) : IsPolyLog f :=
  ⟨1, (isLogBound_iff_isPolyLogDeg_one f).mp hf⟩

/-- Monotonicity of `IsPolyLogDeg` in the exponent `k`. -/
theorem IsPolyLogDeg.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {f : ℕ → ℕ} (hf : IsPolyLogDeg k₁ f) :
    IsPolyLogDeg k₂ f := by
  obtain ⟨c, h⟩ := hf
  refine ⟨c, fun n => (h n).trans ?_⟩
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_right (one_le_log2Plus2 n) hk)

/-- Downward closure of `IsPolyLogDeg`. -/
theorem IsPolyLogDeg.of_le {k : ℕ} {f g : ℕ → ℕ} (hfg : ∀ n, f n ≤ g n) (hg : IsPolyLogDeg k g) :
    IsPolyLogDeg k f := by
  obtain ⟨c, h⟩ := hg
  exact ⟨c, fun n => (hfg n).trans (h n)⟩

/-- Downward closure of `IsPolyLog`. -/
theorem IsPolyLog.of_le {f g : ℕ → ℕ} (hfg : ∀ n, f n ≤ g n) (hg : IsPolyLog g) : IsPolyLog f := by
  obtain ⟨k, hk⟩ := hg
  exact ⟨k, hk.of_le hfg⟩

/-- Constant functions are polylogarithmic of degree `0`. -/
theorem IsPolyLogDeg.const (c : ℕ) : IsPolyLogDeg 0 (fun _ => c) :=
  ⟨c, fun n => by simp⟩

/-- Sum of two polylogarithmic functions is polylogarithmic. -/
theorem IsPolyLog.add {f g : ℕ → ℕ} (hf : IsPolyLog f) (hg : IsPolyLog g) :
    IsPolyLog (fun n => f n + g n) := by
  obtain ⟨k₁, c₁, h₁⟩ := hf
  obtain ⟨k₂, c₂, h₂⟩ := hg
  refine ⟨max k₁ k₂, c₁ + c₂, fun n => ?_⟩
  have hp₁ := Nat.pow_le_pow_right (one_le_log2Plus2 n) (le_max_left k₁ k₂)
  have hp₂ := Nat.pow_le_pow_right (one_le_log2Plus2 n) (le_max_right k₁ k₂)
  calc f n + g n ≤ c₁ * (log2Plus2 n) ^ k₁ + c₂ * (log2Plus2 n) ^ k₂ :=
        Nat.add_le_add (h₁ n) (h₂ n)
    _ ≤ c₁ * (log2Plus2 n) ^ max k₁ k₂ + c₂ * (log2Plus2 n) ^ max k₁ k₂ :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hp₁) (Nat.mul_le_mul_left _ hp₂)
    _ = (c₁ + c₂) * (log2Plus2 n) ^ max k₁ k₂ := by ring

/-- Product of two polylogarithmic functions is polylogarithmic. -/
theorem IsPolyLog.mul {f g : ℕ → ℕ} (hf : IsPolyLog f) (hg : IsPolyLog g) :
    IsPolyLog (fun n => f n * g n) := by
  obtain ⟨k₁, c₁, h₁⟩ := hf
  obtain ⟨k₂, c₂, h₂⟩ := hg
  refine ⟨k₁ + k₂, c₁ * c₂, fun n => ?_⟩
  calc f n * g n ≤ (c₁ * (log2Plus2 n) ^ k₁) * (c₂ * (log2Plus2 n) ^ k₂) :=
        Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = (c₁ * c₂) * (log2Plus2 n) ^ (k₁ + k₂) := by rw [pow_add]; ring

/-- Every polylogarithmic function is polynomially bounded. -/
theorem IsPolyLog.to_isPoly {f : ℕ → ℕ} (hf : IsPolyLog f) : IsPoly f := by
  obtain ⟨k, c, h⟩ := hf
  refine ⟨c, k, fun n => (h n).trans ?_⟩
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (log2Plus2_le_succ n) k)

/-- The shifted logarithm of a polynomially bounded function is `O(log n)`. -/
theorem IsPoly.log_isLogBound {f : ℕ → ℕ} (hf : IsPoly f) :
    IsLogBound (fun n => Nat.log 2 (f n + 2)) := by
  obtain ⟨c, e, h⟩ := hf
  refine ⟨Nat.log 2 (c + 2) + 2 * e + 2, fun n => ?_⟩
  have h1 : f n + 2 ≤ (c + 2) * (n + 2) ^ e := by
    have hpow : 1 ≤ (n + 1) ^ e := Nat.one_le_pow e (n + 1) (by omega)
    have hpow2 : (n + 1) ^ e ≤ (n + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    calc f n + 2 ≤ c * (n + 1) ^ e + 2 := by have := h n; omega
      _ ≤ c * (n + 1) ^ e + 2 * (n + 1) ^ e := by nlinarith
      _ = (c + 2) * (n + 1) ^ e := by ring
      _ ≤ (c + 2) * (n + 2) ^ e := Nat.mul_le_mul_left _ hpow2
  have h2 : Nat.log 2 (f n + 2) ≤ Nat.log 2 ((c + 2) * (n + 2) ^ e) := Nat.log_mono_right h1
  have h3 := nat_log_mul_le (c + 2) ((n + 2) ^ e)
  have h4 := nat_log_pow_le (n + 2) e
  have hl : 1 ≤ log2Plus2 n := one_le_log2Plus2 n
  have hsum : Nat.log 2 (f n + 2) ≤ Nat.log 2 (c + 2) + e * (log2Plus2 n + 1) + 1 := by
    unfold log2Plus2; omega
  have hle1 : Nat.log 2 (c + 2) ≤ Nat.log 2 (c + 2) * log2Plus2 n := Nat.le_mul_of_pos_right _ hl
  have hle2 : e * (log2Plus2 n + 1) ≤ 2 * e * log2Plus2 n := by nlinarith
  have hle3 : 1 ≤ 2 * log2Plus2 n := by omega
  calc Nat.log 2 (f n + 2)
      ≤ Nat.log 2 (c + 2) + e * (log2Plus2 n + 1) + 1 := hsum
    _ ≤ Nat.log 2 (c + 2) * log2Plus2 n + 2 * e * log2Plus2 n + 2 * log2Plus2 n := by omega
    _ = (Nat.log 2 (c + 2) + 2 * e + 2) * log2Plus2 n := by ring

/-- `2 ^ O(log n)` is polynomially bounded (key arithmetic bridge for `NC¹ ⊆ L`). -/
theorem two_pow_isLogBound_isPoly {f : ℕ → ℕ} (hf : IsLogBound f) :
    IsPoly (fun n => 2 ^ f n) := by
  obtain ⟨c, h⟩ := hf
  refine ⟨2 ^ c, c, fun n => ?_⟩
  have hpow : 2 ^ log2Plus2 n ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have h2 : n + 2 ≤ 2 * (n + 1) := by omega
  calc 2 ^ f n ≤ 2 ^ (c * log2Plus2 n) := Nat.pow_le_pow_right (by omega) (h n)
    _ = (2 ^ log2Plus2 n) ^ c := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (n + 2) ^ c := Nat.pow_le_pow_left hpow c
    _ ≤ (2 * (n + 1)) ^ c := Nat.pow_le_pow_left h2 c
    _ = 2 ^ c * (n + 1) ^ c := Nat.mul_pow 2 (n + 1) c

/-! ## Section 2: Fan-in-2 Layered Boolean Circuits and Simultaneous Classes -/

/-- Truth-table representation of an arbitrary binary (fan-in-2) Boolean connective. -/
structure BinOp where
  -- Output on `(false, false)`.
  tt00 : Bool
  -- Output on `(false, true)`.
  tt01 : Bool
  -- Output on `(true, false)`.
  tt10 : Bool
  -- Output on `(true, true)`.
  tt11 : Bool
  deriving DecidableEq, Repr

namespace BinOp

/-- Evaluate a binary connective on two Boolean inputs. -/
def eval (op : BinOp) : Bool → Bool → Bool
  | false, false => op.tt00
  | false, true => op.tt01
  | true, false => op.tt10
  | true, true => op.tt11

/-- Constant-`false` binary connective. -/
def cFalse : BinOp := ⟨false, false, false, false⟩

/-- Constant-`true` binary connective. -/
def cTrue : BinOp := ⟨true, true, true, true⟩

/-- Left projection `(a, b) ↦ a`. -/
def fst : BinOp := ⟨false, false, true, true⟩

/-- Right projection `(a, b) ↦ b`. -/
def snd : BinOp := ⟨false, true, false, true⟩

/-- Negation of the left input `(a, b) ↦ !a`. -/
def notFst : BinOp := ⟨true, true, false, false⟩

/-- Conjunction `(a, b) ↦ a && b`. -/
def and : BinOp := ⟨false, false, false, true⟩

/-- Disjunction `(a, b) ↦ a || b`. -/
def or : BinOp := ⟨false, true, true, true⟩

/-- Exclusive-or `(a, b) ↦ xor a b`. -/
def xor : BinOp := ⟨false, true, true, false⟩

/-- Evaluating `fst` returns the first argument. -/
@[simp] theorem eval_fst (a b : Bool) : fst.eval a b = a := by cases a <;> cases b <;> rfl

/-- Evaluating `snd` returns the second argument. -/
@[simp] theorem eval_snd (a b : Bool) : snd.eval a b = b := by cases a <;> cases b <;> rfl

/-- Evaluating `notFst` negates the first argument. -/
@[simp] theorem eval_notFst (a b : Bool) : notFst.eval a b = !a := by cases a <;> cases b <;> rfl

/-- Evaluating `and` returns `a && b`. -/
@[simp] theorem eval_and (a b : Bool) : and.eval a b = (a && b) := by cases a <;> cases b <;> rfl

/-- Evaluating `or` returns `a || b`. -/
@[simp] theorem eval_or (a b : Bool) : or.eval a b = (a || b) := by cases a <;> cases b <;> rfl

/-- Evaluating `xor` returns `Bool.xor a b`. -/
@[simp] theorem eval_xor (a b : Bool) : xor.eval a b = Bool.xor a b := by cases a <;> cases b <;> rfl

/-- Equivalence between `BinOp` and `Bool × Bool × Bool × Bool`. -/
def toTuple (op : BinOp) : Bool × Bool × Bool × Bool := (op.tt00, op.tt01, op.tt10, op.tt11)

/-- Construct a `BinOp` from its 4-bit truth-table tuple. -/
def ofTuple (t : Bool × Bool × Bool × Bool) : BinOp := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

/-- `BinOp` has 16 elements. -/
instance : Fintype BinOp :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool)
    { toFun := ofTuple
      invFun := toTuple
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

end BinOp

/-- A single gate in a layered fan-in-2 Boolean circuit. A `const` gate outputs a Boolean literal,
an `input` gate reads an external input bit `x[idx]`, and a `gate` combines two wires from the
immediately preceding layer via an arbitrary fan-in-2 Boolean operator. -/
inductive LayerGate where
  | const (b : Bool)
  | input (idx : ℕ)
  | gate (op : BinOp) (left right : ℕ)
  deriving DecidableEq, Repr

namespace LayerGate

/-- Validity of a layer gate with respect to `n` external inputs and layer width `W`. -/
def Valid (n W : ℕ) : LayerGate → Prop
  | .const _ => True
  | .input idx => idx < n
  | .gate _ l r => l < W ∧ r < W

/-- Evaluate a single gate given external input `x` and previous-layer wire values `prev`. -/
def eval (x prev : List Bool) : LayerGate → Bool
  | .const b => b
  | .input idx => lookup x idx
  | .gate op l r => op.eval (lookup prev l) (lookup prev r)

/-- A pass-through identity gate forwarding wire `u` from the previous layer. -/
def copy (u : ℕ) : LayerGate := .gate BinOp.fst u u

/-- Evaluating `copy u` forwards wire `u` from `prev`. -/
@[simp] theorem eval_copy (x prev : List Bool) (u : ℕ) :
    (copy u).eval x prev = lookup prev u := by
  simp [copy, eval]

end LayerGate

/-- A layered fan-in-2 Boolean circuit with `varCount` inputs, `width` wires per layer,
`layers.length` layers (depth), and designated `outputWire` in the final layer. -/
structure LayeredCircuit where
  -- Number of Boolean input variables.
  varCount : ℕ
  -- Number of gates (wires) in every layer.
  width : ℕ
  -- Sequence of layers from layer `0` (bottom) to layer `depth - 1` (output).
  layers : List (List LayerGate)
  -- Wire index read as the circuit output after the final layer.
  outputWire : ℕ
  deriving DecidableEq, Repr

namespace LayeredCircuit

/-- Circuit depth: the number of layers. -/
def depth (C : LayeredCircuit) : ℕ := C.layers.length

/-- Circuit size: total number of gates (`depth * width`). -/
def size (C : LayeredCircuit) : ℕ := C.depth * C.width

/-- Well-formedness: positive width, in-range output wire, every layer has length `width`, and
every gate references only valid inputs (`< varCount`) and valid previous-layer wires (`< width`). -/
def WellFormed (C : LayeredCircuit) : Prop :=
  0 < C.width ∧
  C.outputWire < C.width ∧
  ∀ layer ∈ C.layers, layer.length = C.width ∧ ∀ g ∈ layer, g.Valid C.varCount C.width

/-- Evaluate one layer of gates against input `x` and previous-layer vector `prev`. -/
def evalLayer (x prev : List Bool) (layer : List LayerGate) : List Bool :=
  layer.map (LayerGate.eval x prev)

/-- Evaluate a sequence of layers starting from an initial wire vector `init`. -/
def evalLayers (x : List Bool) : List (List LayerGate) → List Bool → List Bool
  | [], prev => prev
  | layer :: rest, prev => evalLayers x rest (evalLayer x prev layer)

/-- Evaluate a layered circuit on input word `x`, starting from an all-`false` wire vector. -/
def eval (C : LayeredCircuit) (x : Word) : Bool :=
  lookup (evalLayers x C.layers (List.replicate C.width false)) C.outputWire

/-- Evaluating a single layer preserves its gate count as output vector length. -/
@[simp] theorem evalLayer_length (x prev : List Bool) (layer : List LayerGate) :
    (evalLayer x prev layer).length = layer.length := by
  simp [evalLayer]

/-- Lookup into an evaluated layer retrieves the evaluation of the corresponding gate. -/
theorem lookup_evalLayer (x prev : List Bool) (layer : List LayerGate) (i : ℕ)
    (hi : i < layer.length) :
    lookup (evalLayer x prev layer) i = (layer[i]).eval x prev := by
  simp [evalLayer, lookup, hi]

/-- Evaluating concatenated layer lists equals sequential evaluation. -/
theorem evalLayers_append (x : List Bool) (ls₁ ls₂ : List (List LayerGate)) (prev : List Bool) :
    evalLayers x (ls₁ ++ ls₂) prev = evalLayers x ls₂ (evalLayers x ls₁ prev) := by
  induction ls₁ generalizing prev with
  | nil => rfl
  | cons l ls ih => exact ih (evalLayer x prev l)

/-- If every layer has length `W`, then `evalLayers` preserves vector length `W`. -/
theorem evalLayers_length (x : List Bool) (W : ℕ) (ls : List (List LayerGate))
    (hlen : ∀ l ∈ ls, l.length = W) (prev : List Bool) (hp : prev.length = W) :
    (evalLayers x ls prev).length = W := by
  induction ls generalizing prev with
  | nil => exact hp
  | cons l ls ih =>
      apply ih (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl'))
      rw [evalLayer_length, hlen l (List.mem_cons_self ..)]

/-- An identity pass-through layer of width `W` forwarding every wire `u < W`. -/
def idLayer (W : ℕ) : List LayerGate :=
  (List.range W).map LayerGate.copy

/-- Evaluating `idLayer W` preserves every wire below `W`. -/
theorem evalLayer_idLayer (x prev : List Bool) (W : ℕ) (hp : prev.length = W) :
    evalLayer x prev (idLayer W) = prev := by
  apply List.ext_getElem
  · simp [idLayer, hp]
  · intro i hi₁ hi₂
    have hiW : i < W := by simpa [idLayer] using hi₁
    simp [evalLayer, idLayer, LayerGate.eval_copy, lookup, hi₂]

/-- Pad a layer of width `W` up to width `W'` (`W ≤ W'`) by appending constant-`false` gates. -/
def padLayer (W' : ℕ) (layer : List LayerGate) : List LayerGate :=
  layer ++ List.replicate (W' - layer.length) (.const false)

/-- Widen a layered circuit from width `C.width` to `W'` (`C.width ≤ W'`) without changing its
depth or computed function. -/
def widen (C : LayeredCircuit) (W' : ℕ) : LayeredCircuit :=
  ⟨C.varCount, W', C.layers.map (padLayer W'), C.outputWire⟩

/-- Widening preserves well-formedness when `C.width ≤ W'`. -/
theorem widen_wellFormed (C : LayeredCircuit) (W' : ℕ) (hC : C.WellFormed) (hW : C.width ≤ W') :
    (C.widen W').WellFormed := by
  have hpos : 0 < C.width := hC.1
  have hout : C.outputWire < C.width := hC.2.1
  refine ⟨by simp [widen]; omega, by simp [widen]; omega, fun l hl => ?_⟩
  simp only [widen, List.mem_map] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := hl
  obtain ⟨hlen, hval⟩ := hC.2.2 l₀ hl₀
  refine ⟨by simp [widen, padLayer, hlen]; omega, fun g hg => ?_⟩
  simp only [padLayer, List.mem_append, List.mem_replicate] at hg
  rcases hg with hg | ⟨_, rfl⟩
  · have hv := hval g hg
    cases g with
    | const b => trivial
    | input i => exact hv
    | gate op l r =>
        obtain ⟨hl, hr⟩ := hv
        exact ⟨by simp [widen]; omega, by simp [widen]; omega⟩
  · trivial

/-- Widening preserves depth. -/
@[simp] theorem widen_depth (C : LayeredCircuit) (W' : ℕ) : (C.widen W').depth = C.depth := by
  simp [widen, depth]

/-- Widening preserves lookup on all original wires `< C.width`. -/
theorem evalLayers_widen_agree (x : Word) (W W' : ℕ) (hW : W ≤ W') (ls : List (List LayerGate))
    (hvalid : ∀ l ∈ ls, l.length = W ∧ ∀ g ∈ l, g.Valid x.length W)
    (p₁ p₂ : List Bool) (hp₁ : p₁.length = W) (hp₂ : p₂.length = W')
    (hagree : ∀ i < W, lookup p₁ i = lookup p₂ i) :
    ∀ i < W, lookup (evalLayers x ls p₁) i =
      lookup (evalLayers x (ls.map (padLayer W')) p₂) i := by
  induction ls generalizing p₁ p₂ with
  | nil => exact hagree
  | cons l ls ih =>
      obtain ⟨hlen, hvg⟩ := hvalid l (List.mem_cons_self ..)
      apply ih (fun l' hl' => hvalid l' (List.mem_cons_of_mem _ hl'))
        (evalLayer x p₁ l) (evalLayer x p₂ (padLayer W' l))
      · rw [evalLayer_length, hlen]
      · rw [evalLayer_length]; simp [padLayer, hlen]; omega
      · intro i hi
        have hil : i < l.length := by omega
        have hip : i < (padLayer W' l).length := by simp [padLayer, hlen]; omega
        rw [lookup_evalLayer x p₁ l i hil, lookup_evalLayer x p₂ (padLayer W' l) i hip]
        have hget : (padLayer W' l)[i] = l[i] := by simp [padLayer, List.getElem_append_left hil]
        rw [hget]
        have hgi := hvg l[i] (List.getElem_mem hil)
        cases hg : l[i] with
        | const b => rfl
        | input idx => rfl
        | gate op a b =>
            rw [hg] at hgi
            simp only [LayerGate.eval, hagree a hgi.1, hagree b hgi.2]

/-- Widening preserves circuit evaluation on every input of length `C.varCount`. -/
theorem widen_eval (C : LayeredCircuit) (W' : ℕ) (hC : C.WellFormed) (hW : C.width ≤ W')
    (x : Word) (hx : x.length = C.varCount) :
    (C.widen W').eval x = C.eval x := by
  have h := evalLayers_widen_agree x C.width W' hW C.layers
    (by simpa [hx] using hC.2.2)
    (List.replicate C.width false) (List.replicate W' false)
    (by simp) (by simp)
    (fun i hi => by
      have hi' : i < W' := by omega
      simp [lookup, hi, hi'])
    C.outputWire hC.2.1
  exact h.symm

end LayeredCircuit

/-- Simultaneous circuit size and depth class `SIZE_DEPTH(S, D)`: for each input length `n`,
there is a well-formed layered circuit of size `≤ S n` and depth `≤ D n` deciding `L` on
length-`n` words. -/
def SIZE_DEPTH (S D : ℕ → ℕ) (L : Word → Bool) : Prop :=
  ∀ n : ℕ, ∃ C : LayeredCircuit,
    C.WellFormed ∧ C.varCount = n ∧ C.size ≤ S n ∧ C.depth ≤ D n ∧
    ∀ x : Word, x.length = n → C.eval x = L x

/-- Simultaneous circuit size and width class `SIZE_WIDTH(S, W)`: for each input length `n`,
there is a well-formed layered circuit of size `≤ S n` and width `≤ W n` deciding `L` on
length-`n` words. -/
def SIZE_WIDTH (S W : ℕ → ℕ) (L : Word → Bool) : Prop :=
  ∀ n : ℕ, ∃ C : LayeredCircuit,
    C.WellFormed ∧ C.varCount = n ∧ C.size ≤ S n ∧ C.width ≤ W n ∧
    ∀ x : Word, x.length = n → C.eval x = L x

/-- Simultaneous circuit size, depth, and width class `SIZE_DEPTH_WIDTH(S, D, W)`. -/
def SIZE_DEPTH_WIDTH (S D W : ℕ → ℕ) (L : Word → Bool) : Prop :=
  ∀ n : ℕ, ∃ C : LayeredCircuit,
    C.WellFormed ∧ C.varCount = n ∧ C.size ≤ S n ∧ C.depth ≤ D n ∧ C.width ≤ W n ∧
    ∀ x : Word, x.length = n → C.eval x = L x

/-- Pippenger's class `NC^k`: languages decided by layered fan-in-2 circuits of simultaneous
polynomial size and `O((log n)^k)` depth. -/
def InNCk (k : ℕ) (L : Word → Bool) : Prop :=
  ∃ S D : ℕ → ℕ, IsPoly S ∧ IsPolyLogDeg k D ∧ SIZE_DEPTH S D L

/-- Pippenger's class `NC = ⋃_k NC^k`: simultaneous polynomial size and polylogarithmic depth. -/
def InNC (L : Word → Bool) : Prop :=
  ∃ k : ℕ, InNCk k L

/-- Simultaneous polynomial size and polylogarithmic width (`SIZE_WIDTH(poly, polylog)`). -/
def InSizeWidthPolyPolyLog (L : Word → Bool) : Prop :=
  ∃ S W : ℕ → ℕ, IsPoly S ∧ IsPolyLog W ∧ SIZE_WIDTH S W L

/-- Polynomial-size layered Boolean circuits (`P/poly` in layered form). -/
def InPCircuit (L : Word → Bool) : Prop :=
  ∃ S D : ℕ → ℕ, IsPoly S ∧ SIZE_DEPTH S D L

/-- Monotonicity of `SIZE_DEPTH`. -/
theorem SIZE_DEPTH_mono {S₁ S₂ D₁ D₂ : ℕ → ℕ} (hS : ∀ n, S₁ n ≤ S₂ n) (hD : ∀ n, D₁ n ≤ D₂ n)
    {L : Word → Bool} (h : SIZE_DEPTH S₁ D₁ L) : SIZE_DEPTH S₂ D₂ L := by
  intro n
  obtain ⟨C, hwf, hvc, hsz, hdp, hev⟩ := h n
  exact ⟨C, hwf, hvc, hsz.trans (hS n), hdp.trans (hD n), hev⟩

/-- Monotonicity of `SIZE_WIDTH`. -/
theorem SIZE_WIDTH_mono {S₁ S₂ W₁ W₂ : ℕ → ℕ} (hS : ∀ n, S₁ n ≤ S₂ n) (hW : ∀ n, W₁ n ≤ W₂ n)
    {L : Word → Bool} (h : SIZE_WIDTH S₁ W₁ L) : SIZE_WIDTH S₂ W₂ L := by
  intro n
  obtain ⟨C, hwf, hvc, hsz, hwd, hev⟩ := h n
  exact ⟨C, hwf, hvc, hsz.trans (hS n), hwd.trans (hW n), hev⟩

/-- `NC^k ⊆ NC^m` for `k ≤ m`. -/
theorem InNCk_mono {k m : ℕ} (hkm : k ≤ m) {L : Word → Bool} (h : InNCk k L) : InNCk m L := by
  obtain ⟨S, D, hS, hD, hSD⟩ := h
  exact ⟨S, D, hS, hD.mono hkm, hSD⟩

/-- Equivalent polylogarithmic characterization of `NC`. -/
theorem inNC_iff_poly_polylog (L : Word → Bool) :
    InNC L ↔ ∃ S D : ℕ → ℕ, IsPoly S ∧ IsPolyLog D ∧ SIZE_DEPTH S D L := by
  constructor
  · rintro ⟨k, S, D, hS, hD, hSD⟩
    exact ⟨S, D, hS, ⟨k, hD⟩, hSD⟩
  · rintro ⟨S, D, hS, ⟨k, hD⟩, hSD⟩
    exact ⟨k, S, D, hS, hD, hSD⟩

/-- Every `NC` language has polynomial-size layered circuits (`NC ⊆ P/poly`). -/
theorem inNC_subset_inPCircuit {L : Word → Bool} (h : InNC L) : InPCircuit L := by
  obtain ⟨_, S, D, hS, _, hSD⟩ := h
  exact ⟨S, D, hS, hSD⟩

/-- Every `SIZE_WIDTH(poly, polylog)` language has polynomial-size layered circuits. -/
theorem inSizeWidthPolyPolyLog_subset_inPCircuit {L : Word → Bool}
    (h : InSizeWidthPolyPolyLog L) : InPCircuit L := by
  obtain ⟨S, W, hS, _, hSW⟩ := h
  refine ⟨S, fun n => S n, hS, fun n => ?_⟩
  obtain ⟨C, hwf, hvc, hsz, _, hev⟩ := hSW n
  have hdp : C.depth ≤ C.size := by
    unfold LayeredCircuit.size
    exact Nat.le_mul_of_pos_right C.depth hwf.1
  exact ⟨C, hwf, hvc, hsz, hdp.trans hsz, hev⟩

/-! ## Section 3: Simultaneous Multi-Tape Turing Machines (`SimTM`) -/

/-- Read a cell from a read-only binary tape (`some b` when in range, `none` on endmarkers). -/
def readROTape (w : Word) (pos : ℤ) : Option Bool :=
  if h : 0 ≤ pos ∧ pos.toNat < w.length then some (w[pos.toNat]'(h.2)) else none

/-- Reading a read-only tape at a valid nonnegative index returns `some (lookup w i)`. -/
theorem readROTape_of_lt (w : Word) (i : ℕ) (hi : i < w.length) :
    readROTape w (i : ℤ) = some (lookup w i) := by
  simp [readROTape, hi, lookup]

/-- A deterministic offline multi-tape Turing machine with a read-only input tape, a read-only
advice/program tape (empty for uniform machines), and `k` read-write work tapes. Separating the
read-only input tape from the read-write work tapes is essential for sublinear-space classes such
as `L` and `SC`. -/
structure SimTM (k : ℕ) (Q Γ : Type) where
  -- Initial control state.
  start : Q
  -- Accepting-state predicate.
  accept : Q → Bool
  -- Initial blank symbol on all work tapes.
  blank : Γ
  -- Transition function `(state, inputSym, adviceSym, workSyms) ↦ (nextState, inDir, advDir, writes, dirs)`.
  δ : Q → Option Bool → Option Bool → (Fin k → Γ) →
      Q × Dir × Dir × (Fin k → Γ) × (Fin k → Dir)

/-- Instantaneous configuration of a `SimTM k Q Γ`. -/
structure SimCfg (k : ℕ) (Q Γ : Type) where
  -- Current control state.
  state : Q
  -- Current head position on the read-only input tape.
  inHead : ℤ
  -- Current head position on the read-only advice tape.
  advHead : ℤ
  -- Contents of the `k` read-write work tapes.
  workTape : Fin k → ℤ → Γ
  -- Head positions on the `k` read-write work tapes.
  workHead : Fin k → ℤ

namespace SimTM

variable {k : ℕ} {Q Γ : Type}

/-- Initial configuration: start state, all heads at cell `0`, all work tapes blank. -/
def initCfg (M : SimTM k Q Γ) : SimCfg k Q Γ :=
  ⟨M.start, 0, 0, fun _ _ => M.blank, fun _ => 0⟩

/-- Symbols currently scanned by the `k` work heads. -/
def scannedWork (c : SimCfg k Q Γ) : Fin k → Γ :=
  fun j => c.workTape j (c.workHead j)

/-- One small execution step on input `x` and advice `α`. -/
def step (M : SimTM k Q Γ) (x α : Word) (c : SimCfg k Q Γ) : SimCfg k Q Γ :=
  let tr := M.δ c.state (readROTape x c.inHead) (readROTape α c.advHead) (scannedWork c)
  ⟨tr.1,
   c.inHead + tr.2.1.toInt,
   c.advHead + tr.2.2.1.toInt,
   fun j => Function.update (c.workTape j) (c.workHead j) (tr.2.2.2.1 j),
   fun j => c.workHead j + (tr.2.2.2.2 j).toInt⟩

/-- Configuration reached after `t` steps on input `x` and advice `α`. -/
def run (M : SimTM k Q Γ) (x α : Word) : ℕ → SimCfg k Q Γ
  | 0 => M.initCfg
  | t + 1 => M.step x α (M.run x α t)

/-- Acceptance bit after `T` steps on input `x` and advice `α`. -/
def accepts (M : SimTM k Q Γ) (x α : Word) (T : ℕ) : Bool :=
  M.accept (M.run x α T).state

/-- Work-tape space bound `S`: at every step `t ≤ T`, every work head stays in `[0, S)`. -/
def WorkSpaceBounded (M : SimTM k Q Γ) (x α : Word) (T S : ℕ) : Prop :=
  ∀ t ≤ T, ∀ j : Fin k, 0 ≤ (M.run x α t).workHead j ∧ (M.run x α t).workHead j < S

/-- Direction taken by the input head at step `t`. -/
def inDirAt (M : SimTM k Q Γ) (x α : Word) (t : ℕ) : Dir :=
  let c := M.run x α t
  (M.δ c.state (readROTape x c.inHead) (readROTape α c.advHead) (scannedWork c)).2.1

/-- Direction taken by the advice head at step `t`. -/
def advDirAt (M : SimTM k Q Γ) (x α : Word) (t : ℕ) : Dir :=
  let c := M.run x α t
  (M.δ c.state (readROTape x c.inHead) (readROTape α c.advHead) (scannedWork c)).2.2.1

/-- Direction taken by work head `j` at step `t`. -/
def workDirAt (M : SimTM k Q Γ) (x α : Word) (t : ℕ) (j : Fin k) : Dir :=
  let c := M.run x α t
  (M.δ c.state (readROTape x c.inHead) (readROTape α c.advHead) (scannedWork c)).2.2.2.2 j

end SimTM

/-! ### Exact Head-Reversal Counting -/

/-- Count direction reversals in a list of head moves, given the last non-stationary direction
(`none` = not yet moved, `some true` = last moved right, `some false` = last moved left). -/
def countDirReversalsAux : Option Bool → List Dir → ℕ
  | _, [] => 0
  | last, .S :: rest => countDirReversalsAux last rest
  | none, .R :: rest => countDirReversalsAux (some true) rest
  | none, .L :: rest => countDirReversalsAux (some false) rest
  | some true, .R :: rest => countDirReversalsAux (some true) rest
  | some true, .L :: rest => 1 + countDirReversalsAux (some false) rest
  | some false, .L :: rest => countDirReversalsAux (some false) rest
  | some false, .R :: rest => 1 + countDirReversalsAux (some true) rest

/-- Number of head-direction reversals in a finite sequence of moves. -/
def countDirReversals (ds : List Dir) : ℕ := countDirReversalsAux none ds

/-- A sequence of moves containing only `.S` and `.R` has `0` reversals starting from `none` or
`some true`. -/
theorem countDirReversalsAux_nonNeg (ds : List Dir) (h : ∀ d ∈ ds, d = .S ∨ d = .R) :
    ∀ last, (last = none ∨ last = some true) → countDirReversalsAux last ds = 0 := by
  induction ds with
  | nil => intro _ _; rfl
  | cons d rest ih =>
      intro last hlast
      have hd := h d (List.mem_cons_self ..)
      have hrest : ∀ d' ∈ rest, d' = .S ∨ d' = .R :=
        fun d' hd' => h d' (List.mem_cons_of_mem _ hd')
      rcases hd with rfl | rfl
      · exact ih hrest last hlast
      · rcases hlast with rfl | rfl <;> exact ih hrest (some true) (Or.inr rfl)

/-- A sequence of moves containing only `.S` and `.L` has `0` reversals starting from `none` or
`some false`. -/
theorem countDirReversalsAux_nonPos (ds : List Dir) (h : ∀ d ∈ ds, d = .S ∨ d = .L) :
    ∀ last, (last = none ∨ last = some false) → countDirReversalsAux last ds = 0 := by
  induction ds with
  | nil => intro _ _; rfl
  | cons d rest ih =>
      intro last hlast
      have hd := h d (List.mem_cons_self ..)
      have hrest : ∀ d' ∈ rest, d' = .S ∨ d' = .L :=
        fun d' hd' => h d' (List.mem_cons_of_mem _ hd')
      rcases hd with rfl | rfl
      · exact ih hrest last hlast
      · rcases hlast with rfl | rfl <;> exact ih hrest (some false) (Or.inr rfl)

/-- Changing the starting state of `countDirReversalsAux` from `none` to `some b` adds at most `1`
reversal. -/
theorem countDirReversalsAux_some_le_none_add_one (b : Bool) (ds : List Dir) :
    countDirReversalsAux (some b) ds ≤ countDirReversalsAux none ds + 1 := by
  induction ds generalizing b with
  | nil => simp [countDirReversalsAux]
  | cons d rest ih =>
      cases d with
      | S => exact ih b
      | R =>
          cases b with
          | true => simp [countDirReversalsAux]
          | false => simp [countDirReversalsAux]; omega
      | L =>
          cases b with
          | true => simp [countDirReversalsAux]; omega
          | false => simp [countDirReversalsAux]

/-- Starting from `none` never produces more reversals than starting from `some b`. -/
theorem countDirReversalsAux_none_le (last : Option Bool) (ds : List Dir) :
    countDirReversalsAux none ds ≤ countDirReversalsAux last ds := by
  induction ds generalizing last with
  | nil => simp [countDirReversalsAux]
  | cons d rest ih =>
      cases d with
      | S => exact ih last
      | R =>
          cases last with
          | none => exact le_rfl
          | some b =>
              cases b with
              | true => exact le_rfl
              | false => simp [countDirReversalsAux]
      | L =>
          cases last with
          | none => exact le_rfl
          | some b =>
              cases b with
              | true => simp [countDirReversalsAux]
              | false => exact le_rfl

/-- Track the final non-stationary direction after scanning a move list. -/
def lastDirAux : Option Bool → List Dir → Option Bool
  | last, [] => last
  | last, .S :: rest => lastDirAux last rest
  | _, .R :: rest => lastDirAux (some true) rest
  | _, .L :: rest => lastDirAux (some false) rest

/-- Exact additivity of `countDirReversalsAux` over list concatenation. -/
theorem countDirReversalsAux_append (last : Option Bool) (ds₁ ds₂ : List Dir) :
    countDirReversalsAux last (ds₁ ++ ds₂) =
      countDirReversalsAux last ds₁ + countDirReversalsAux (lastDirAux last ds₁) ds₂ := by
  induction ds₁ generalizing last with
  | nil => simp [countDirReversalsAux, lastDirAux]
  | cons d rest ih =>
      cases d with
      | S => exact ih last
      | R =>
          cases last with
          | none => exact ih (some true)
          | some b =>
              cases b with
              | true => exact ih (some true)
              | false => simp [countDirReversalsAux, lastDirAux, ih (some true), Nat.add_assoc]
      | L =>
          cases last with
          | none => exact ih (some false)
          | some b =>
              cases b with
              | true => simp [countDirReversalsAux, lastDirAux, ih (some false), Nat.add_assoc]
              | false => exact ih (some false)

/-- Subadditivity of `countDirReversals` over concatenation: splitting adds at most `1` boundary
switch. -/
theorem countDirReversals_append_le (ds₁ ds₂ : List Dir) :
    countDirReversals (ds₁ ++ ds₂) ≤ countDirReversals ds₁ + countDirReversals ds₂ + 1 := by
  unfold countDirReversals
  rw [countDirReversalsAux_append]
  cases h : lastDirAux none ds₁ with
  | none => omega
  | some b =>
      have := countDirReversalsAux_some_le_none_add_one b ds₂
      omega

/-- Prefix monotonicity of `countDirReversalsAux`: taking a prefix never increases reversals. -/
theorem countDirReversalsAux_le_append (last : Option Bool) (ds₁ ds₂ : List Dir) :
    countDirReversalsAux last ds₁ ≤ countDirReversalsAux last (ds₁ ++ ds₂) := by
  rw [countDirReversalsAux_append]
  omega

/-- Reversal count is at most the number of moves. -/
theorem countDirReversalsAux_le_length (last : Option Bool) (ds : List Dir) :
    countDirReversalsAux last ds ≤ ds.length := by
  induction ds generalizing last with
  | nil => simp [countDirReversalsAux]
  | cons d rest ih =>
      cases d with
      | S => have := ih last; simp [countDirReversalsAux]; omega
      | R =>
          cases last with
          | none => have := ih (some true); simp [countDirReversalsAux]; omega
          | some b =>
              cases b with
              | true => have := ih (some true); simp [countDirReversalsAux]; omega
              | false => have := ih (some true); simp [countDirReversalsAux]; omega
      | L =>
          cases last with
          | none => have := ih (some false); simp [countDirReversalsAux]; omega
          | some b =>
              cases b with
              | true => have := ih (some false); simp [countDirReversalsAux]; omega
              | false => have := ih (some false); simp [countDirReversalsAux]; omega

/-- Total reversals across all `k + 2` heads of a `SimTM` during steps `0, …, T - 1`. -/
def SimTM.totalReversals {k : ℕ} {Q Γ : Type} (M : SimTM k Q Γ) (x α : Word) (T : ℕ) : ℕ :=
  countDirReversals ((List.range T).map (M.inDirAt x α)) +
  countDirReversals ((List.range T).map (M.advDirAt x α)) +
  ∑ j : Fin k, countDirReversals ((List.range T).map (fun t => M.workDirAt x α t j))

/-! ## Section 4: Oblivious Schedules and Monotone Phase Decompositions -/

/-- An input-independent (oblivious) head-movement schedule for a `SimTM` with `k` work tapes. -/
structure ObliviousSchedule (k : ℕ) where
  -- Move direction of the read-only input head at step `t`.
  inDir : ℕ → Dir
  -- Move direction of the read-only advice head at step `t`.
  advDir : ℕ → Dir
  -- Move direction of work head `j` at step `t`.
  workDir : ℕ → Fin k → Dir

namespace ObliviousSchedule

/-- Cumulative head position after `t` steps starting from `0` under direction function `f`. -/
def posOf (f : ℕ → Dir) : ℕ → ℤ
  | 0 => 0
  | t + 1 => posOf f t + (f t).toInt

/-- Input-head position at step `t`. -/
def inPos {k : ℕ} (s : ObliviousSchedule k) (t : ℕ) : ℤ := posOf s.inDir t

/-- Advice-head position at step `t`. -/
def advPos {k : ℕ} (s : ObliviousSchedule k) (t : ℕ) : ℤ := posOf s.advDir t

/-- Work-head `j` position at step `t`. -/
def workPos {k : ℕ} (s : ObliviousSchedule k) (t : ℕ) (j : Fin k) : ℤ :=
  posOf (fun u => s.workDir u j) t

/-- Total head reversals of schedule `s` during steps `0, …, T - 1`. -/
def totalReversals {k : ℕ} (s : ObliviousSchedule k) (T : ℕ) : ℕ :=
  countDirReversals ((List.range T).map s.inDir) +
  countDirReversals ((List.range T).map s.advDir) +
  ∑ j : Fin k, countDirReversals ((List.range T).map (fun t => s.workDir t j))

/-- Work-space bound of a schedule over steps `0..T`. -/
def SpaceBounded {k : ℕ} (s : ObliviousSchedule k) (T S : ℕ) : Prop :=
  ∀ t ≤ T, ∀ j : Fin k, 0 ≤ s.workPos t j ∧ s.workPos t j < S

/-- Monotonicity of `posOf`: if all moves on `[a, b)` are in `{S, R}`, then `posOf` is
non-decreasing on `[a, b]`. -/
theorem posOf_mono_nonNeg (f : ℕ → Dir) (a b : ℕ)
    (h : ∀ t, a ≤ t → t < b → f t = .S ∨ f t = .R) :
    ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → posOf f t₁ ≤ posOf f t₂ := by
  intro t₁ t₂ ha h₁₂ hb
  induction t₂ with
  | zero =>
      have : t₁ = 0 := by omega
      subst this; exact le_rfl
  | succ t₂ ih =>
      by_cases heq : t₁ = t₂ + 1
      · subst heq; exact le_rfl
      · have hle : t₁ ≤ t₂ := by omega
        have hstep : 0 ≤ (f t₂).toInt := by
          rcases h t₂ (by omega) (by omega) with hf | hf <;> simp [hf, Dir.toInt]
        have := ih hle (by omega)
        simp only [posOf]
        omega

/-- Anti-monotonicity of `posOf`: if all moves on `[a, b)` are in `{S, L}`, then `posOf` is
non-increasing on `[a, b]`. -/
theorem posOf_mono_nonPos (f : ℕ → Dir) (a b : ℕ)
    (h : ∀ t, a ≤ t → t < b → f t = .S ∨ f t = .L) :
    ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → posOf f t₂ ≤ posOf f t₁ := by
  intro t₁ t₂ ha h₁₂ hb
  induction t₂ with
  | zero =>
      have : t₁ = 0 := by omega
      subst this; exact le_rfl
  | succ t₂ ih =>
      by_cases heq : t₁ = t₂ + 1
      · subst heq; exact le_rfl
      · have hle : t₁ ≤ t₂ := by omega
        have hstep : (f t₂).toInt ≤ 0 := by
          rcases h t₂ (by omega) (by omega) with hf | hf <;> simp [hf, Dir.toInt]
        have := ih hle (by omega)
        simp only [posOf]
        omega

end ObliviousSchedule

/-- `M.FollowsSchedule n α T sched` states that on every input word `x` of length `n` and every
step `t < T`, all head moves of `M` match the fixed schedule `sched`. -/
def SimTM.FollowsSchedule {k : ℕ} {Q Γ : Type} (M : SimTM k Q Γ) (n : ℕ) (α : Word) (T : ℕ)
    (sched : ObliviousSchedule k) : Prop :=
  ∀ x : Word, x.length = n → ∀ t < T,
    M.inDirAt x α t = sched.inDir t ∧
    M.advDirAt x α t = sched.advDir t ∧
    ∀ j : Fin k, M.workDirAt x α t j = sched.workDir t j

/-- When `M` follows `sched` for `T` steps, every head position at `t ≤ T` equals the schedule's
position. -/
theorem SimTM.followsSchedule_positions {k : ℕ} {Q Γ : Type} (M : SimTM k Q Γ) (n : ℕ) (α : Word)
    (T : ℕ) (sched : ObliviousSchedule k) (hf : M.FollowsSchedule n α T sched)
    (x : Word) (hx : x.length = n) :
    ∀ t ≤ T,
      (M.run x α t).inHead = sched.inPos t ∧
      (M.run x α t).advHead = sched.advPos t ∧
      ∀ j : Fin k, (M.run x α t).workHead j = sched.workPos t j := by
  intro t ht
  induction t with
  | zero => exact ⟨rfl, rfl, fun _ => rfl⟩
  | succ t ih =>
      obtain ⟨hin, hadv, hwk⟩ := ih (by omega)
      obtain ⟨din, dadv, dwk⟩ := hf x hx t (by omega)
      refine ⟨?_, ?_, fun j => ?_⟩
      · change (M.run x α t).inHead + (M.inDirAt x α t).toInt =
          ObliviousSchedule.posOf sched.inDir t + (sched.inDir t).toInt
        rw [hin, din]; rfl
      · change (M.run x α t).advHead + (M.advDirAt x α t).toInt =
          ObliviousSchedule.posOf sched.advDir t + (sched.advDir t).toInt
        rw [hadv, dadv]; rfl
      · change (M.run x α t).workHead j + (M.workDirAt x α t j).toInt =
          ObliviousSchedule.posOf (fun u => sched.workDir u j) t + (sched.workDir t j).toInt
        rw [hwk j, dwk j]; rfl

/-- When `M` follows `sched`, its total reversal count equals the schedule's reversal count. -/
theorem SimTM.followsSchedule_reversals {k : ℕ} {Q Γ : Type} (M : SimTM k Q Γ) (n : ℕ) (α : Word)
    (T : ℕ) (sched : ObliviousSchedule k) (hf : M.FollowsSchedule n α T sched)
    (x : Word) (hx : x.length = n) :
    M.totalReversals x α T = sched.totalReversals T := by
  unfold SimTM.totalReversals ObliviousSchedule.totalReversals
  have h1 : (List.range T).map (M.inDirAt x α) = (List.range T).map sched.inDir := by
    apply List.map_congr_left
    intro t ht; exact (hf x hx t (List.mem_range.mp ht)).1
  have h2 : (List.range T).map (M.advDirAt x α) = (List.range T).map sched.advDir := by
    apply List.map_congr_left
    intro t ht; exact (hf x hx t (List.mem_range.mp ht)).2.1
  have h3 : ∀ j : Fin k, (List.range T).map (fun t => M.workDirAt x α t j) =
      (List.range T).map (fun t => sched.workDir t j) := by
    intro j
    apply List.map_congr_left
    intro t ht; exact (hf x hx t (List.mem_range.mp ht)).2.2 j
  simp [h1, h2, h3]

/-- A single monotone phase `[start, start + len)` of a `k`-work-tape schedule: every head moves
exclusively in `{S, R}` (polarity `true`) or exclusively in `{S, L}` (polarity `false`) throughout
the phase. -/
structure MonotonePhase (k : ℕ) where
  -- First step index of the phase.
  start : ℕ
  -- Number of steps in the phase.
  len : ℕ
  -- Polarity of the input head (`true` = non-decreasing, `false` = non-increasing).
  inRight : Bool
  -- Polarity of the advice head.
  advRight : Bool
  -- Polarity of each work head `j`.
  workRight : Fin k → Bool

/-- Predicate that direction `d` respects polarity `isRight` (`true` = `{S, R}`,
`false` = `{S, L}`). -/
def DirMatchesPolarity (isRight : Bool) (d : Dir) : Prop :=
  if isRight then (d = .S ∨ d = .R) else (d = .S ∨ d = .L)

/-- Decidable check for `DirMatchesPolarity`. -/
def dirMatchesBool (isRight : Bool) (d : Dir) : Bool :=
  match isRight, d with
  | true, .L => false
  | false, .R => false
  | _, _ => true

/-- Equivalence between `dirMatchesBool` and `DirMatchesPolarity`. -/
theorem dirMatchesBool_eq_true_iff (isRight : Bool) (d : Dir) :
    dirMatchesBool isRight d = true ↔ DirMatchesPolarity isRight d := by
  cases isRight <;> cases d <;> simp [dirMatchesBool, DirMatchesPolarity]

/-- Validity of a `MonotonePhase` with respect to an `ObliviousSchedule`. -/
def MonotonePhase.ValidFor {k : ℕ} (ph : MonotonePhase k) (s : ObliviousSchedule k) : Prop :=
  ∀ t, ph.start ≤ t → t < ph.start + ph.len →
    DirMatchesPolarity ph.inRight (s.inDir t) ∧
    DirMatchesPolarity ph.advRight (s.advDir t) ∧
    ∀ j : Fin k, DirMatchesPolarity (ph.workRight j) (s.workDir t j)

/-- **No-revisit lemma for monotone phases:** within any valid monotone phase, if work head `j`
occupies the same cell at times `t₁ ≤ t₂`, then it occupies that cell at every intermediate step
`t₁ ≤ u ≤ t₂`. In particular, once a head leaves a cell during a monotone phase, it never returns
to that cell before the phase ends. -/
theorem monotone_phase_no_revisit {k : ℕ} (s : ObliviousSchedule k) (ph : MonotonePhase k)
    (hph : ph.ValidFor s) (j : Fin k) {t₁ t₂ u : ℕ}
    (h₁ : ph.start ≤ t₁) (h₁u : t₁ ≤ u) (hu₂ : u ≤ t₂) (h₂ : t₂ ≤ ph.start + ph.len)
    (heq : s.workPos t₁ j = s.workPos t₂ j) :
    s.workPos u j = s.workPos t₁ j := by
  cases hpol : ph.workRight j with
  | true =>
      have hdir : ∀ t, ph.start ≤ t → t < ph.start + ph.len →
          s.workDir t j = .S ∨ s.workDir t j = .R := by
        intro t ht₁ ht₂
        have := (hph t ht₁ ht₂).2.2 j
        simpa [DirMatchesPolarity, hpol] using this
      have hle₁ := ObliviousSchedule.posOf_mono_nonNeg _ ph.start (ph.start + ph.len) hdir
        t₁ u h₁ h₁u (by omega)
      have hle₂ := ObliviousSchedule.posOf_mono_nonNeg _ ph.start (ph.start + ph.len) hdir
        u t₂ (by omega) hu₂ h₂
      change ObliviousSchedule.posOf _ u = ObliviousSchedule.posOf _ t₁
      change ObliviousSchedule.posOf _ t₁ = ObliviousSchedule.posOf _ t₂ at heq
      omega
  | false =>
      have hdir : ∀ t, ph.start ≤ t → t < ph.start + ph.len →
          s.workDir t j = .S ∨ s.workDir t j = .L := by
        intro t ht₁ ht₂
        have := (hph t ht₁ ht₂).2.2 j
        simpa [DirMatchesPolarity, hpol] using this
      have hle₁ := ObliviousSchedule.posOf_mono_nonPos _ ph.start (ph.start + ph.len) hdir
        t₁ u h₁ h₁u (by omega)
      have hle₂ := ObliviousSchedule.posOf_mono_nonPos _ ph.start (ph.start + ph.len) hdir
        u t₂ (by omega) hu₂ h₂
      change ObliviousSchedule.posOf _ u = ObliviousSchedule.posOf _ t₁
      change ObliviousSchedule.posOf _ t₁ = ObliviousSchedule.posOf _ t₂ at heq
      omega

/-- Contiguous phase decomposition covering `[a, b)` of schedule `s`. -/
def IsPhaseCover {k : ℕ} (s : ObliviousSchedule k) : ℕ → ℕ → List (MonotonePhase k) → Prop
  | a, b, [] => a = b
  | a, b, ph :: rest =>
      ph.start = a ∧ ph.ValidFor s ∧ IsPhaseCover s (a + ph.len) b rest

/-- Helper tracking the current last non-stationary direction of every head during greedy phase
segmentation. -/
private structure TrackState (k : ℕ) where
  inLast : Option Bool
  advLast : Option Bool
  workLast : Fin k → Option Bool

/-- Update a single optional direction tracker with move `d`, returning `(newLast, reversed?)`. -/
private def stepTrack (last : Option Bool) (d : Dir) : Option Bool × Bool :=
  match last, d with
  | _, .S => (last, false)
  | none, .R => (some true, false)
  | none, .L => (some false, false)
  | some true, .R => (some true, false)
  | some true, .L => (some false, true)
  | some false, .L => (some false, false)
  | some false, .R => (some true, true)

/-- Exact correspondence between `stepTrack` and `countDirReversalsAux` on a single step. -/
private theorem countDirReversalsAux_cons_eq (last : Option Bool) (d : Dir) (rest : List Dir) :
    countDirReversalsAux last (d :: rest) =
      (if (stepTrack last d).2 then 1 else 0) +
        countDirReversalsAux (stepTrack last d).1 rest := by
  cases last with
  | none => cases d <;> simp [countDirReversalsAux, stepTrack]
  | some b => cases b <;> cases d <;> simp [countDirReversalsAux, stepTrack]

/-- Remaining reversals from step `t` to `T` under a direction function `f` starting from `last`. -/
private def remRev (f : ℕ → Dir) (last : Option Bool) (t T : ℕ) : ℕ :=
  countDirReversalsAux last ((List.range (T - t)).map (fun i => f (t + i)))

/-- One-step unfolding of `remRev` when `t < T`. -/
private theorem remRev_step (f : ℕ → Dir) (last : Option Bool) (t T : ℕ) (ht : t < T) :
    remRev f last t T =
      (if (stepTrack last (f t)).2 then 1 else 0) +
        remRev f (stepTrack last (f t)).1 (t + 1) T := by
  unfold remRev
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  rw [countDirReversalsAux_cons_eq]
  congr 1
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  congr 1; omega

/-- Total remaining reversals across all `k + 2` heads from step `t` to `T`. -/
private def totalRemRev {k : ℕ} (s : ObliviousSchedule k) (st : TrackState k) (t T : ℕ) : ℕ :=
  remRev s.inDir st.inLast t T +
  remRev s.advDir st.advLast t T +
  ∑ j : Fin k, remRev (fun u => s.workDir u j) (st.workLast j) t T

/-- Resetting a single tracker to `none` never increases `remRev`. -/
private theorem remRev_none_le (f : ℕ → Dir) (last : Option Bool) (t T : ℕ) :
    remRev f none t T ≤ remRev f last t T :=
  countDirReversalsAux_none_le last _

/-- If `stepTrack` does NOT signal a reversal for a single head, then all future moves up to the
next reversal share a common polarity determined by the final non-`none` state. -/
private theorem stepTrack_no_rev_matches (last : Option Bool) (d : Dir)
    (hn : (stepTrack last d).2 = false) (pol : Bool)
    (hpol : (stepTrack last d).1 = none ∨ (stepTrack last d).1 = some pol) :
    (last = none ∨ last = some pol) ∧ DirMatchesPolarity pol d := by
  cases last with
  | none =>
      cases d <;> cases pol <;> simp_all [stepTrack, DirMatchesPolarity]
  | some b =>
      cases b <;> cases d <;> cases pol <;> simp_all [stepTrack, DirMatchesPolarity]

/-- Greedy monotone segment builder: from step `t`, advance while no head reverses direction. -/
private theorem greedy_phase_segment {k : ℕ} (s : ObliviousSchedule k) (T : ℕ) :
    ∀ (rem t : ℕ), t + rem = T → ∀ (st : TrackState k),
      ∃ (phases : List (MonotonePhase k)) (inP advP : Bool) (wkP : Fin k → Bool),
        (st.inLast = none ∨ st.inLast = some inP) ∧
        (st.advLast = none ∨ st.advLast = some advP) ∧
        (∀ j, st.workLast j = none ∨ st.workLast j = some (wkP j)) ∧
        ∃ (ph0 : MonotonePhase k),
          ph0.start = t ∧ ph0.inRight = inP ∧ ph0.advRight = advP ∧ ph0.workRight = wkP ∧
          ph0.ValidFor s ∧
          IsPhaseCover s (t + ph0.len) T phases ∧
          phases.length ≤ totalRemRev s st t T := by
  intro rem
  induction rem with
  | zero =>
      intro t ht st
      have htT : t = T := by omega
      let inP := st.inLast.getD true
      let advP := st.advLast.getD true
      let wkP : Fin k → Bool := fun j => (st.workLast j).getD true
      refine ⟨[], inP, advP, wkP, ?_, ?_, ?_, ⟨t, 0, inP, advP, wkP⟩, rfl, rfl, rfl, rfl,
        ?_, ?_, by simp⟩
      · cases h : st.inLast <;> simp [inP, h]
      · cases h : st.advLast <;> simp [advP, h]
      · intro j; cases h : st.workLast j <;> simp [wkP, h]
      · intro u h₁ h₂; dsimp at h₁ h₂; omega
      · simp [IsPhaseCover, htT]
  | succ rem ih =>
      intro t ht st
      have htT : t < T := by omega
      let st' : TrackState k :=
        ⟨(stepTrack st.inLast (s.inDir t)).1,
         (stepTrack st.advLast (s.advDir t)).1,
         fun j => (stepTrack (st.workLast j) (s.workDir t j)).1⟩
      have htot : totalRemRev s st t T =
          (if (stepTrack st.inLast (s.inDir t)).2 then 1 else 0) +
          (if (stepTrack st.advLast (s.advDir t)).2 then 1 else 0) +
          (∑ j : Fin k, if (stepTrack (st.workLast j) (s.workDir t j)).2 then 1 else 0) +
          totalRemRev s st' (t + 1) T := by
        unfold totalRemRev
        rw [remRev_step s.inDir st.inLast t T htT,
            remRev_step s.advDir st.advLast t T htT]
        have hsum : ∑ j : Fin k, remRev (fun u => s.workDir u j) (st.workLast j) t T =
            (∑ j : Fin k, if (stepTrack (st.workLast j) (s.workDir t j)).2 then 1 else 0) +
            ∑ j : Fin k, remRev (fun u => s.workDir u j) (st'.workLast j) (t + 1) T := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          exact remRev_step (fun u => s.workDir u j) (st.workLast j) t T htT
        rw [hsum]
        dsimp only [st']
        omega
      by_cases hrev :
          (stepTrack st.inLast (s.inDir t)).2 = true ∨
          (stepTrack st.advLast (s.advDir t)).2 = true ∨
          ∃ j : Fin k, (stepTrack (st.workLast j) (s.workDir t j)).2 = true
      · -- At least one head reverses at step `t`: end current phase at `t` and start a fresh
        -- phase from `t` with reset tracker `⟨none, none, fun _ => none⟩` on `t + 1`!
        have hpos : 1 ≤
            (if (stepTrack st.inLast (s.inDir t)).2 then 1 else 0) +
            (if (stepTrack st.advLast (s.advDir t)).2 then 1 else 0) +
            (∑ j : Fin k, if (stepTrack (st.workLast j) (s.workDir t j)).2 then 1 else 0) := by
          rcases hrev with h1 | h2 | ⟨j0, hj0⟩
          · simp only [h1, ↓reduceIte]; omega
          · simp only [h2, ↓reduceIte]; omega
          · have hmem : j0 ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ j0
            have hle := Finset.single_le_sum
              (f := fun j : Fin k => if (stepTrack (st.workLast j) (s.workDir t j)).2 then 1 else 0)
              (fun j _ => Nat.zero_le _) hmem
            simp only [hj0, ↓reduceIte] at hle
            omega
        let stFresh : TrackState k :=
          ⟨(stepTrack none (s.inDir t)).1,
           (stepTrack none (s.advDir t)).1,
           fun j => (stepTrack none (s.workDir t j)).1⟩
        have hfresh_le : totalRemRev s stFresh (t + 1) T ≤ totalRemRev s st' (t + 1) T := by
          -- Notice: `stepTrack none d` equals `(stepTrack last d).1` whenever `d ≠ .S`,
          -- and when `d = .S`, `(stepTrack none .S).1 = none`, whose `remRev` is `≤` any `last`!
          have h1 : ∀ (f : ℕ → Dir) (last : Option Bool),
              remRev f (stepTrack none (f t)).1 (t + 1) T ≤
              remRev f (stepTrack last (f t)).1 (t + 1) T := by
            intro f last
            cases hft : f t with
            | S => simpa [stepTrack] using remRev_none_le f last (t + 1) T
            | R => cases last with
                | none => simp [stepTrack]
                | some b => cases b <;> simp [stepTrack]
            | L => cases last with
                | none => simp [stepTrack]
                | some b => cases b <;> simp [stepTrack]
          unfold totalRemRev
          have ha := h1 s.inDir st.inLast
          have hb := h1 s.advDir st.advLast
          have hc : ∑ j : Fin k, remRev (fun u => s.workDir u j) (stFresh.workLast j) (t + 1) T ≤
              ∑ j : Fin k, remRev (fun u => s.workDir u j) (st'.workLast j) (t + 1) T :=
            Finset.sum_le_sum fun j _ => h1 (fun u => s.workDir u j) (st.workLast j)
          dsimp only [stFresh, st'] at ha hb hc ⊢
          omega
        obtain ⟨phases₁, inP₁, advP₁, wkP₁, hIn₁, hAdv₁, hWk₁, ph₁, hst₁, hin₁, hadv₁, hwk₁,
          hval₁, hcov₁, hlen₁⟩ := ih (t + 1) (by omega) stFresh
        have hnIn : (stepTrack none (s.inDir t)).2 = false := by
          cases s.inDir t <;> rfl
        have hnAdv : (stepTrack none (s.advDir t)).2 = false := by
          cases s.advDir t <;> rfl
        have hnWk : ∀ j, (stepTrack none (s.workDir t j)).2 = false := by
          intro j; cases s.workDir t j <;> rfl
        have hmtIn := (stepTrack_no_rev_matches none (s.inDir t) hnIn inP₁ hIn₁).2
        have hmtAdv := (stepTrack_no_rev_matches none (s.advDir t) hnAdv advP₁ hAdv₁).2
        have hmtWk := fun j =>
          (stepTrack_no_rev_matches none (s.workDir t j) (hnWk j) (wkP₁ j) (hWk₁ j)).2
        let phNew : MonotonePhase k := ⟨t, ph₁.len + 1, inP₁, advP₁, wkP₁⟩
        have hvalNew : phNew.ValidFor s := by
          intro u hu₁ hu₂
          dsimp [phNew] at hu₁ hu₂
          by_cases hut : u = t
          · subst hut; exact ⟨hmtIn, hmtAdv, hmtWk⟩
          · have hu' := hval₁ u (by omega) (by omega)
            simpa [phNew, hin₁, hadv₁, hwk₁] using hu'
        let inP0 := st.inLast.getD true
        let advP0 := st.advLast.getD true
        let wkP0 : Fin k → Bool := fun j => (st.workLast j).getD true
        refine ⟨phNew :: phases₁, inP0, advP0, wkP0, ?_, ?_, ?_, ⟨t, 0, inP0, advP0, wkP0⟩,
          rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
        · cases h : st.inLast <;> simp [inP0, h]
        · cases h : st.advLast <;> simp [advP0, h]
        · intro j; cases h : st.workLast j <;> simp [wkP0, h]
        · intro u h₁ h₂; dsimp at h₁ h₂; omega
        · simp only [Nat.add_zero, IsPhaseCover]
          refine ⟨rfl, hvalNew, ?_⟩
          simpa [phNew, Nat.add_assoc, Nat.add_comm 1 ph₁.len] using hcov₁
        · simp only [List.length_cons]
          omega
      · -- No head reverses at step `t`: extend the phase from `t + 1` backwards to `t`!
        push Not at hrev
        obtain ⟨hnIn, hnAdv, hnWk⟩ := hrev
        have hnIn' : (stepTrack st.inLast (s.inDir t)).2 = false :=
          Bool.eq_false_iff.mpr hnIn
        have hnAdv' : (stepTrack st.advLast (s.advDir t)).2 = false :=
          Bool.eq_false_iff.mpr hnAdv
        have hnWk' : ∀ j, (stepTrack (st.workLast j) (s.workDir t j)).2 = false :=
          fun j => Bool.eq_false_iff.mpr (hnWk j)
        obtain ⟨phases₁, inP₁, advP₁, wkP₁, hIn₁, hAdv₁, hWk₁, ph₁, hst₁, hin₁, hadv₁, hwk₁,
          hval₁, hcov₁, hlen₁⟩ := ih (t + 1) (by omega) st'
        have hmIn := stepTrack_no_rev_matches st.inLast (s.inDir t) hnIn' inP₁ hIn₁
        have hmAdv := stepTrack_no_rev_matches st.advLast (s.advDir t) hnAdv' advP₁ hAdv₁
        have hmWk := fun j =>
          stepTrack_no_rev_matches (st.workLast j) (s.workDir t j) (hnWk' j) (wkP₁ j) (hWk₁ j)
        let phExt : MonotonePhase k := ⟨t, ph₁.len + 1, inP₁, advP₁, wkP₁⟩
        have hvalExt : phExt.ValidFor s := by
          intro u hu₁ hu₂
          dsimp [phExt] at hu₁ hu₂
          by_cases hut : u = t
          · subst hut; exact ⟨hmIn.2, hmAdv.2, fun j => (hmWk j).2⟩
          · have hu' := hval₁ u (by omega) (by omega)
            simpa [phExt, hin₁, hadv₁, hwk₁] using hu'
        refine ⟨phases₁, inP₁, advP₁, wkP₁, hmIn.1, hmAdv.1, fun j => (hmWk j).1,
          phExt, rfl, rfl, rfl, rfl, hvalExt, ?_, ?_⟩
        · simpa [phExt, Nat.add_assoc, Nat.add_comm 1 ph₁.len] using hcov₁
        · omega

/-- **Exact Phase Decomposition Theorem:** Every `T`-step oblivious schedule `s` partitions
`[0, T)` into a contiguous list of valid `MonotonePhase` segments whose count is at most
`s.totalReversals T + 1`. -/
theorem schedule_phase_decomp {k : ℕ} (s : ObliviousSchedule k) (T : ℕ) :
    ∃ phases : List (MonotonePhase k),
      IsPhaseCover s 0 T phases ∧ phases.length ≤ s.totalReversals T + 1 := by
  let st0 : TrackState k := ⟨none, none, fun _ => none⟩
  obtain ⟨phases, _, _, _, _, _, _, ph0, hst0, _, _, _, hval0, hcov0, hlen0⟩ :=
    greedy_phase_segment s T T 0 (Nat.zero_add T) st0
  refine ⟨ph0 :: phases, ?_, ?_⟩
  · refine ⟨hst0, hval0, ?_⟩
    simpa [hst0] using hcov0
  · have hrem : totalRemRev s st0 0 T = s.totalReversals T := by
      simp [totalRemRev, remRev, st0, ObliviousSchedule.totalReversals, countDirReversals]
    simp only [List.length_cons]
    omega

/-- In a valid phase cover of `[a, b)`, every phase has `start + len ≤ b`. -/
theorem isPhaseCover_bounds {k : ℕ} (s : ObliviousSchedule k) :
    ∀ {a b : ℕ} {phases : List (MonotonePhase k)},
      IsPhaseCover s a b phases →
      a ≤ b ∧ ∀ ph ∈ phases, a ≤ ph.start ∧ ph.start + ph.len ≤ b
  | a, b, [], h => by
      subst h
      exact ⟨le_rfl, fun _ hm => absurd hm (by simp)⟩
  | a, b, ph :: rest, ⟨hst, _, hrest⟩ => by
      obtain ⟨hle, hb⟩ := isPhaseCover_bounds s hrest
      refine ⟨by omega, fun ph' hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := hb ph' hmem'
        exact ⟨by omega, h2⟩

/-- The sum of phase lengths in a phase cover of `[a, b)` equals `b - a`. -/
theorem isPhaseCover_sum_len {k : ℕ} (s : ObliviousSchedule k) :
    ∀ {a b : ℕ} {phases : List (MonotonePhase k)},
      IsPhaseCover s a b phases →
      (phases.map MonotonePhase.len).sum = b - a
  | a, b, [], h => by subst h; simp
  | a, b, ph :: rest, ⟨_, _, hrest⟩ => by
      have ih := isPhaseCover_sum_len s hrest
      have hle := (isPhaseCover_bounds s hrest).1
      simp only [List.map_cons, List.sum_cons, ih]
      omega

/-! ## Section 5: Simultaneous Machine Complexity Classes (`TISP`, `SC`, `L`, `REV_TIME`) -/

/-- General (non-oblivious) simultaneous time-space class `TISP(T, S)` (uniform, zero advice). -/
def TISP (T S : ℕ → ℕ) (L : Word → Bool) : Prop :=
  ∃ (k : ℕ) (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : SimTM k Q Γ),
    ∀ x : Word,
      M.WorkSpaceBounded x [] (T x.length) (S x.length) ∧
      M.accepts x [] (T x.length) = L x

/-- Uniform oblivious simultaneous time-space class `TISP_oblivious(T, S)` (zero advice). -/
def TISP_oblivious (T S : ℕ → ℕ) (L : Word → Bool) : Prop :=
  ∃ (k : ℕ) (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : SimTM k Q Γ) (sched : ℕ → ObliviousSchedule k),
    ∀ n : ℕ,
      M.FollowsSchedule n [] (T n) (sched n) ∧
      (sched n).SpaceBounded (T n) (S n) ∧
      ∀ x : Word, x.length = n → M.accepts x [] (T n) = L x

/-- Advice-assisted oblivious simultaneous time-space class `TISP_oblivious_adv(T, S)`: the
machine runs on input `x` with per-length read-only advice `α |x|`, obeying an oblivious schedule
in simultaneous time `T n` and work space `S n`. -/
def TISP_oblivious_adv (T S : ℕ → ℕ) (L : Word → Bool) : Prop :=
  ∃ (k : ℕ) (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : SimTM k Q Γ) (α : ℕ → Word) (sched : ℕ → ObliviousSchedule k),
    ∀ n : ℕ,
      M.FollowsSchedule n (α n) (T n) (sched n) ∧
      (sched n).SpaceBounded (T n) (S n) ∧
      ∀ x : Word, x.length = n → M.accepts x (α n) (T n) = L x

/-- Uniform oblivious simultaneous reversal-time class `REV_TIME_oblivious(R, T)` (zero advice). -/
def REV_TIME_oblivious (R T : ℕ → ℕ) (L : Word → Bool) : Prop :=
  ∃ (k : ℕ) (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : SimTM k Q Γ) (sched : ℕ → ObliviousSchedule k),
    ∀ n : ℕ,
      M.FollowsSchedule n [] (T n) (sched n) ∧
      (sched n).totalReversals (T n) ≤ R n ∧
      ∀ x : Word, x.length = n → M.accepts x [] (T n) = L x

/-- Advice-assisted oblivious simultaneous reversal-time class `REV_TIME_oblivious_adv(R, T)`:
oblivious `SimTM` with per-length read-only advice `α n`, running in simultaneous reversals `≤ R n`
and time `T n`. -/
def REV_TIME_oblivious_adv (R T : ℕ → ℕ) (L : Word → Bool) : Prop :=
  ∃ (k : ℕ) (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : SimTM k Q Γ) (α : ℕ → Word) (sched : ℕ → ObliviousSchedule k),
    ∀ n : ℕ,
      M.FollowsSchedule n (α n) (T n) (sched n) ∧
      (sched n).totalReversals (T n) ≤ R n ∧
      ∀ x : Word, x.length = n → M.accepts x (α n) (T n) = L x

/-- Uniform deterministic log-space `L = TISP(poly, O(log n))`. -/
def InL (L : Word → Bool) : Prop :=
  ∃ T S : ℕ → ℕ, IsPoly T ∧ IsLogBound S ∧ TISP T S L

/-- Uniform `SC^k = TISP(poly, O((log n)^k))` (Steve's Class at level `k`). -/
def InSCk (k : ℕ) (L : Word → Bool) : Prop :=
  ∃ T S : ℕ → ℕ, IsPoly T ∧ IsPolyLogDeg k S ∧ TISP T S L

/-- Uniform `SC = ⋃_k SC^k = TISP(poly, polylog)`. -/
def InSC (L : Word → Bool) : Prop :=
  ∃ k : ℕ, InSCk k L

/-- Uniform deterministic polynomial time `P` on `SimTM`. -/
def InP_TM (L : Word → Bool) : Prop :=
  ∃ T S : ℕ → ℕ, IsPoly T ∧ TISP T S L

/-- Advice-assisted oblivious log-space `L_oblivious/poly`. -/
def InL_oblivious_adv (L : Word → Bool) : Prop :=
  ∃ T S : ℕ → ℕ, IsPoly T ∧ IsLogBound S ∧ TISP_oblivious_adv T S L

/-- Advice-assisted oblivious `SC^k`. -/
def InSCk_oblivious_adv (k : ℕ) (L : Word → Bool) : Prop :=
  ∃ T S : ℕ → ℕ, IsPoly T ∧ IsPolyLogDeg k S ∧ TISP_oblivious_adv T S L

/-- Advice-assisted oblivious `SC = TISP_oblivious_adv(poly, polylog)`. -/
def InSC_oblivious_adv (L : Word → Bool) : Prop :=
  ∃ T S : ℕ → ℕ, IsPoly T ∧ IsPolyLog S ∧ TISP_oblivious_adv T S L

/-- Advice-assisted oblivious `REV_TIME(polylog, poly)`. -/
def InRevTimePolyLogPoly_adv (L : Word → Bool) : Prop :=
  ∃ R T : ℕ → ℕ, IsPolyLog R ∧ IsPoly T ∧ REV_TIME_oblivious_adv R T L

/-- Uniform oblivious `REV_TIME(polylog, poly)`. -/
def InRevTimePolyLogPoly_uniform (L : Word → Bool) : Prop :=
  ∃ R T : ℕ → ℕ, IsPolyLog R ∧ IsPoly T ∧ REV_TIME_oblivious R T L

/-- Every uniform oblivious `TISP_oblivious(T, S)` language lies in `TISP(T, S)`. -/
theorem tisp_oblivious_subset_tisp {T S : ℕ → ℕ} {L : Word → Bool}
    (h : TISP_oblivious T S L) : TISP T S L := by
  obtain ⟨k, Q, Γ, hQ, hQd, hG, hGd, M, sched, hM⟩ := h
  refine ⟨k, Q, Γ, hQ, hQd, hG, hGd, M, fun x => ?_⟩
  obtain ⟨hfol, hsp, hacc⟩ := hM x.length
  refine ⟨fun t ht j => ?_, hacc x rfl⟩
  have hpos := (M.followsSchedule_positions x.length [] (T x.length) (sched x.length) hfol x rfl t
    ht).2.2 j
  rw [hpos]
  exact hsp t ht j

/-- Every uniform oblivious `TISP_oblivious(T, S)` language lies in `TISP_oblivious_adv(T, S)`
(with empty advice). -/
theorem tisp_oblivious_subset_adv {T S : ℕ → ℕ} {L : Word → Bool}
    (h : TISP_oblivious T S L) : TISP_oblivious_adv T S L := by
  obtain ⟨k, Q, Γ, hQ, hQd, hG, hGd, M, sched, hM⟩ := h
  exact ⟨k, Q, Γ, hQ, hQd, hG, hGd, M, fun _ => [], sched, hM⟩

/-- Every uniform oblivious `REV_TIME_oblivious(R, T)` language lies in
`REV_TIME_oblivious_adv(R, T)` (with empty advice). -/
theorem rev_time_oblivious_subset_adv {R T : ℕ → ℕ} {L : Word → Bool}
    (h : REV_TIME_oblivious R T L) : REV_TIME_oblivious_adv R T L := by
  obtain ⟨k, Q, Γ, hQ, hQd, hG, hGd, M, sched, hM⟩ := h
  exact ⟨k, Q, Γ, hQ, hQd, hG, hGd, M, fun _ => [], sched, hM⟩

/-- `L ⊆ SC¹` (uniform). -/
theorem inL_subset_inSC1 {L : Word → Bool} (h : InL L) : InSCk 1 L := by
  obtain ⟨T, S, hT, hS, hTS⟩ := h
  exact ⟨T, S, hT, (isLogBound_iff_isPolyLogDeg_one S).mp hS, hTS⟩

/-- `SC^k ⊆ SC^m` for `k ≤ m` (uniform). -/
theorem inSCk_mono {k m : ℕ} (hkm : k ≤ m) {L : Word → Bool} (h : InSCk k L) : InSCk m L := by
  obtain ⟨T, S, hT, hS, hTS⟩ := h
  exact ⟨T, S, hT, hS.mono hkm, hTS⟩

/-- `SC^k ⊆ SC` (uniform). -/
theorem inSCk_subset_inSC {k : ℕ} {L : Word → Bool} (h : InSCk k L) : InSC L := ⟨k, h⟩

/-- `SC ⊆ P` (uniform). -/
theorem inSC_subset_inP_TM {L : Word → Bool} (h : InSC L) : InP_TM L := by
  obtain ⟨_, T, S, hT, _, hTS⟩ := h
  exact ⟨T, S, hT, hTS⟩

/-- `L_oblivious/poly ⊆ SC¹_oblivious/poly`. -/
theorem inL_oblivious_adv_subset_inSC1 {L : Word → Bool} (h : InL_oblivious_adv L) :
    InSCk_oblivious_adv 1 L := by
  obtain ⟨T, S, hT, hS, hTS⟩ := h
  exact ⟨T, S, hT, (isLogBound_iff_isPolyLogDeg_one S).mp hS, hTS⟩

/-- `SC^k_oblivious/poly ⊆ SC_oblivious/poly`. -/
theorem inSCk_oblivious_adv_subset_inSC {k : ℕ} {L : Word → Bool} (h : InSCk_oblivious_adv k L) :
    InSC_oblivious_adv L := by
  obtain ⟨T, S, hT, hS, hTS⟩ := h
  exact ⟨T, S, hT, ⟨k, hS⟩, hTS⟩

/-! ## Section 6: Layered-Circuit Combinators and Kogge–Stone Parallel Prefix -/

open LayeredCircuit

/-- Layer-list validity at input count `n` and fixed layer width `W`. -/
def LayerValid (n W : ℕ) (ls : List (List LayerGate)) : Prop :=
  ∀ l ∈ ls, l.length = W ∧ ∀ g ∈ l, g.Valid n W

/-- Empty layer list is valid. -/
theorem layerValid_nil (n W : ℕ) : LayerValid n W [] :=
  fun _ hm => absurd hm (by simp)

/-- Concatenation of valid layer lists is valid. -/
theorem layerValid_append {n W : ℕ} {ls₁ ls₂ : List (List LayerGate)}
    (h₁ : LayerValid n W ls₁) (h₂ : LayerValid n W ls₂) :
    LayerValid n W (ls₁ ++ ls₂) := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact h₁ l h
  · exact h₂ l h

/-- Build a single layer of width `W` from a wire-index function `f : ℕ → LayerGate`. -/
def mkLayer (W : ℕ) (f : ℕ → LayerGate) : List LayerGate :=
  (List.range W).map f

/-- Length of `mkLayer W f` is `W`. -/
@[simp] theorem mkLayer_length (W : ℕ) (f : ℕ → LayerGate) : (mkLayer W f).length = W := by
  simp [mkLayer]

/-- Pointwise evaluation of `mkLayer W f` at any wire `i < W`. -/
theorem lookup_evalLayer_mkLayer (x prev : List Bool) (W : ℕ) (f : ℕ → LayerGate)
    (i : ℕ) (hi : i < W) :
    lookup (evalLayer x prev (mkLayer W f)) i = (f i).eval x prev := by
  have hi' : i < (mkLayer W f).length := by simp [hi]
  rw [lookup_evalLayer x prev (mkLayer W f) i hi']
  simp [mkLayer]

/-- Validity of a singleton `mkLayer` list from pointwise gate validity. -/
theorem layerValid_mkLayer (n W : ℕ) (f : ℕ → LayerGate) (hf : ∀ i < W, (f i).Valid n W) :
    LayerValid n W [mkLayer W f] := by
  intro l hl
  rcases List.mem_singleton.mp hl with rfl
  refine ⟨mkLayer_length W f, fun g hg => ?_⟩
  simp only [mkLayer, List.mem_map, List.mem_range] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  exact hf i hi

/-- `evalLayers` preserves wire-vector length `W` on valid layer lists. -/
theorem evalLayers_length_of_valid {n W : ℕ} {ls : List (List LayerGate)} (hv : LayerValid n W ls)
    (x prev : List Bool) (hp : prev.length = W) :
    (evalLayers x ls prev).length = W :=
  evalLayers_length x W ls (fun l hl => (hv l hl).1) prev hp

/-- Exact quotient of `a * m + b` by `m` when `b < m`. -/
theorem mul_add_div_eq {a b m : ℕ} (hb : b < m) : (a * m + b) / m = a := by
  have hm : 0 < m := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right b a hm, Nat.div_eq_of_lt hb, Nat.zero_add]

/-- Exact remainder of `a * m + b` modulo `m` when `b < m`. -/
theorem mul_add_mod_eq {a b m : ℕ} (hb : b < m) : (a * m + b) % m = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Congruence lemma for `List.all`. -/
theorem list_all_congr {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.all_cons, h x (List.mem_cons_self ..),
        list_all_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Length of `xs.flatMap f` when every image has constant length `c`. -/
theorem list_flatMap_length_const {α β : Type} (xs : List α) (f : α → List β) (c : ℕ)
    (hc : ∀ x ∈ xs, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        hc x (List.mem_cons_self ..), ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))]
      ring

/-- Conjunction accumulator layers: ANDs every wire `w ∈ ws` into `dst` while copying `i ≠ dst`. -/
def andChainLayers (W dst : ℕ) : List ℕ → List (List LayerGate)
  | [] => []
  | w :: ws =>
      mkLayer W (fun i => if i = dst then .gate BinOp.and dst w else LayerGate.copy i) ::
        andChainLayers W dst ws

/-- Full conjunction of wire list `ws` into target wire `dst`, preserving every wire `i ≠ dst`. -/
def andAllLayers (W dst : ℕ) (ws : List ℕ) : List (List LayerGate) :=
  mkLayer W (fun i => if i = dst then .const true else LayerGate.copy i) ::
    andChainLayers W dst ws

/-- Exact depth of `andChainLayers`. -/
@[simp] theorem andChainLayers_length (W dst : ℕ) (ws : List ℕ) :
    (andChainLayers W dst ws).length = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => simp [andChainLayers, ih]

/-- Exact depth of `andAllLayers`. -/
@[simp] theorem andAllLayers_length (W dst : ℕ) (ws : List ℕ) :
    (andAllLayers W dst ws).length = ws.length + 1 := by
  simp [andAllLayers]

/-- Validity of `andChainLayers`. -/
theorem layerValid_andChainLayers (n W dst : ℕ) (hd : dst < W) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < W) : LayerValid n W (andChainLayers W dst ws) := by
  induction ws with
  | nil => exact layerValid_nil n W
  | cons w ws ih =>
      have hw : w < W := hws w (List.mem_cons_self ..)
      have h1 : LayerValid n W
          [mkLayer W (fun i => if i = dst then .gate BinOp.and dst w else LayerGate.copy i)] :=
        layerValid_mkLayer n W _ fun i hi => by
          by_cases hid : i = dst
          · simp [hid, LayerGate.Valid, hd, hw]
          · simp [hid, LayerGate.copy, LayerGate.Valid, hi]
      exact layerValid_append h1 (ih fun u hu => hws u (List.mem_cons_of_mem _ hu))

/-- Validity of `andAllLayers`. -/
theorem layerValid_andAllLayers (n W dst : ℕ) (hd : dst < W) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < W) : LayerValid n W (andAllLayers W dst ws) := by
  have h0 : LayerValid n W
      [mkLayer W (fun i => if i = dst then .const true else LayerGate.copy i)] :=
    layerValid_mkLayer n W _ fun i hi => by
      by_cases hid : i = dst
      · simp [hid, LayerGate.Valid]
      · simp [hid, LayerGate.copy, LayerGate.Valid, hi]
  exact layerValid_append h0 (layerValid_andChainLayers n W dst hd ws hws)

/-- Evaluation semantics of `andChainLayers` when `dst ∉ ws`. -/
theorem evalLayers_andChainLayers (x : Word) (W dst : ℕ) (hd : dst < W) :
    ∀ (ws : List ℕ) (prev : List Bool),
      dst ∉ ws → (∀ w ∈ ws, w < W) →
      let out := evalLayers x (andChainLayers W dst ws) prev
      lookup out dst = (lookup prev dst && ws.all (fun w => lookup prev w)) ∧
      ∀ i < W, i ≠ dst → lookup out i = lookup prev i
  | [], prev, _, _ => by simp [andChainLayers, evalLayers]
  | w :: ws, prev, hnot, hws => by
      have hw : w < W := hws w (List.mem_cons_self ..)
      have hnot' : dst ∉ ws := fun hm => hnot (List.mem_cons_of_mem _ hm)
      have hws' : ∀ u ∈ ws, u < W := fun u hu => hws u (List.mem_cons_of_mem _ hu)
      set prev₁ := evalLayer x prev
        (mkLayer W (fun i => if i = dst then .gate BinOp.and dst w else LayerGate.copy i))
      have hdst₁ : lookup prev₁ dst = (lookup prev dst && lookup prev w) := by
        rw [lookup_evalLayer_mkLayer x prev W _ dst hd]; simp [LayerGate.eval]
      have hoth₁ : ∀ i < W, i ≠ dst → lookup prev₁ i = lookup prev i := by
        intro i hi hid; rw [lookup_evalLayer_mkLayer x prev W _ i hi]; simp [hid]
      have ih := evalLayers_andChainLayers x W dst hd ws prev₁ hnot' hws'
      refine ⟨?_, fun i hi hid => ?_⟩
      · simp only [andChainLayers, evalLayers]
        have hall : ws.all (fun u => lookup prev₁ u) = ws.all (fun u => lookup prev u) :=
          list_all_congr fun u hu => hoth₁ u (hws' u hu) (fun heq => hnot' (heq ▸ hu))
        have h1 := ih.1
        rw [hdst₁, hall] at h1
        simpa [Bool.and_assoc] using h1
      · simp only [andChainLayers, evalLayers]
        rw [ih.2 i hi hid, hoth₁ i hi hid]

/-- Evaluation semantics of `andAllLayers`: computes `ws.all (lookup prev)` into `dst` and
preserves every wire `i ≠ dst`. -/
theorem evalLayers_andAllLayers (x : Word) (W dst : ℕ) (hd : dst < W) (ws : List ℕ)
    (prev : List Bool) (hnot : dst ∉ ws) (hws : ∀ w ∈ ws, w < W) :
    let out := evalLayers x (andAllLayers W dst ws) prev
    lookup out dst = ws.all (fun w => lookup prev w) ∧
    ∀ i < W, i ≠ dst → lookup out i = lookup prev i := by
  set prev₀ := evalLayer x prev
    (mkLayer W (fun i => if i = dst then .const true else LayerGate.copy i))
  have hdst₀ : lookup prev₀ dst = true := by
    rw [lookup_evalLayer_mkLayer x prev W _ dst hd]; simp [LayerGate.eval]
  have hoth₀ : ∀ i < W, i ≠ dst → lookup prev₀ i = lookup prev i := by
    intro i hi hid; rw [lookup_evalLayer_mkLayer x prev W _ i hi]; simp [hid]
  have hch := evalLayers_andChainLayers x W dst hd ws prev₀ hnot hws
  have hall : ws.all (fun u => lookup prev₀ u) = ws.all (fun u => lookup prev u) :=
    list_all_congr fun u hu => hoth₀ u (hws u hu) (fun heq => hnot (heq ▸ hu))
  refine ⟨?_, fun i hi hid => ?_⟩
  · simp only [andAllLayers, evalLayers]
    have h1 := hch.1
    rw [hdst₀, Bool.true_and, hall] at h1
    exact h1
  · simp only [andAllLayers, evalLayers]
    rw [hch.2 i hi hid, hoth₀ i hi hid]

/-- Parallel wire-list conjunction chain across `L` slots simultaneously. -/
def parAndChain (W matchBase L : ℕ) : (d : ℕ) → (ℕ → Fin d → ℕ) → List (List LayerGate)
  | 0, _ => []
  | d + 1, conds =>
      mkLayer W (fun i =>
        if matchBase ≤ i ∧ i < matchBase + L then
          .gate BinOp.and i (conds (i - matchBase) ⟨0, Nat.zero_lt_succ d⟩)
        else LayerGate.copy i) ::
      parAndChain W matchBase L d (fun ℓ r => conds ℓ r.succ)

/-- Parallel conjunction across `L` slots (`d + 1` layers total). -/
def parAndAll (W matchBase L d : ℕ) (conds : ℕ → Fin d → ℕ) : List (List LayerGate) :=
  mkLayer W (fun i =>
    if matchBase ≤ i ∧ i < matchBase + L then .const true else LayerGate.copy i) ::
  parAndChain W matchBase L d conds

/-- Exact depth of `parAndAll`. -/
theorem parAndAll_length (W matchBase L d : ℕ) (conds : ℕ → Fin d → ℕ) :
    (parAndAll W matchBase L d conds).length = d + 1 := by
  unfold parAndAll
  suffices h : ∀ (d : ℕ) (cs : ℕ → Fin d → ℕ), (parAndChain W matchBase L d cs).length = d by
    simp [h]
  intro d; induction d with
  | zero => intro _; rfl
  | succ d ih => intro cs; simp [parAndChain, ih]

/-- Validity of `parAndAll`. -/
theorem layerValid_parAndAll (n W matchBase L d : ℕ) (conds : ℕ → Fin d → ℕ)
    (hc : ∀ ℓ < L, ∀ r : Fin d, conds ℓ r < W) :
    LayerValid n W (parAndAll W matchBase L d conds) := by
  have hch : ∀ (d : ℕ) (cs : ℕ → Fin d → ℕ), (∀ ℓ < L, ∀ r : Fin d, cs ℓ r < W) →
      LayerValid n W (parAndChain W matchBase L d cs) := by
    intro d; induction d with
    | zero => intro _ _; exact layerValid_nil n W
    | succ d ih =>
        intro cs hcs
        unfold parAndChain
        refine layerValid_append (layerValid_mkLayer n W _ fun i hi => ?_)
          (ih _ fun ℓ hℓ r => hcs ℓ hℓ r.succ)
        split_ifs with hreg
        · have hlt : i - matchBase < L := by omega
          exact ⟨hi, hcs (i - matchBase) hlt 0⟩
        · simp [LayerGate.copy, LayerGate.Valid, hi]
  unfold parAndAll
  refine layerValid_append (layerValid_mkLayer n W _ fun i hi => ?_) (hch d conds hc)
  split_ifs <;> simp [LayerGate.copy, LayerGate.Valid, hi]

/-- Evaluation semantics of `parAndAll`. -/
theorem evalLayers_parAndAll (x : Word) (W matchBase L d : ℕ) (conds : ℕ → Fin d → ℕ)
    (hm : matchBase + L ≤ W)
    (hdisj : ∀ ℓ < L, ∀ r : Fin d, conds ℓ r < matchBase) (prev : List Bool) :
    let out := evalLayers x (parAndAll W matchBase L d conds) prev
    (∀ i < W, ¬ (matchBase ≤ i ∧ i < matchBase + L) → lookup out i = lookup prev i) ∧
    ∀ ℓ < L, lookup out (matchBase + ℓ) =
      decide (∀ r : Fin d, lookup prev (conds ℓ r) = true) := by
  have hch : ∀ (d : ℕ) (cs : ℕ → Fin d → ℕ),
      (∀ ℓ < L, ∀ r : Fin d, cs ℓ r < matchBase) →
      ∀ (v : List Bool),
        let out := evalLayers x (parAndChain W matchBase L d cs) v
        (∀ i < W, ¬ (matchBase ≤ i ∧ i < matchBase + L) → lookup out i = lookup v i) ∧
        ∀ ℓ < L, lookup out (matchBase + ℓ) =
          (lookup v (matchBase + ℓ) && decide (∀ r : Fin d, lookup v (cs ℓ r) = true)) := by
    intro d; induction d with
    | zero =>
        intro cs _ v
        exact ⟨fun _ _ _ => rfl, fun ℓ _ => by simp [parAndChain, evalLayers]⟩
    | succ d ih =>
        intro cs hcs v
        set v₁ := evalLayer x v (mkLayer W fun i =>
          if matchBase ≤ i ∧ i < matchBase + L then
            .gate BinOp.and i (cs (i - matchBase) ⟨0, Nat.zero_lt_succ d⟩)
          else LayerGate.copy i)
        have hv₁_out : ∀ i < W, ¬ (matchBase ≤ i ∧ i < matchBase + L) →
            lookup v₁ i = lookup v i := by
          intro i hi hnot; rw [lookup_evalLayer_mkLayer x v W _ i hi]; simp [hnot]
        have hv₁_in : ∀ ℓ < L, lookup v₁ (matchBase + ℓ) =
            (lookup v (matchBase + ℓ) && lookup v (cs ℓ ⟨0, Nat.zero_lt_succ d⟩)) := by
          intro ℓ hℓ
          rw [lookup_evalLayer_mkLayer x v W _ _ (by omega)]
          have hin : matchBase ≤ matchBase + ℓ ∧ matchBase + ℓ < matchBase + L := by omega
          simp [hin, LayerGate.eval]
        obtain ⟨ih_out, ih_in⟩ := ih (fun ℓ r => cs ℓ r.succ)
          (fun ℓ hℓ r => hcs ℓ hℓ r.succ) v₁
        simp only [parAndChain, evalLayers]
        refine ⟨fun i hi hnot => (ih_out i hi hnot).trans (hv₁_out i hi hnot), fun ℓ hℓ => ?_⟩
        rw [ih_in ℓ hℓ, hv₁_in ℓ hℓ]
        have hsucc : (∀ r : Fin d, lookup v₁ (cs ℓ r.succ) = true) ↔
            (∀ r : Fin d, lookup v (cs ℓ r.succ) = true) := by
          constructor <;> intro h r
          · have hlt := hcs ℓ hℓ r.succ
            rw [← hv₁_out _ (by omega) (by omega)]; exact h r
          · have hlt := hcs ℓ hℓ r.succ
            rw [hv₁_out _ (by omega) (by omega)]; exact h r
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, hsucc, Fin.forall_fin_succ]
        tauto
  set v0 := evalLayer x prev (mkLayer W fun i =>
    if matchBase ≤ i ∧ i < matchBase + L then .const true else LayerGate.copy i)
  have hv0_out : ∀ i < W, ¬ (matchBase ≤ i ∧ i < matchBase + L) → lookup v0 i = lookup prev i := by
    intro i hi hnot; rw [lookup_evalLayer_mkLayer x prev W _ i hi]; simp [hnot]
  have hv0_in : ∀ ℓ < L, lookup v0 (matchBase + ℓ) = true := by
    intro ℓ hℓ
    rw [lookup_evalLayer_mkLayer x prev W _ _ (by omega)]
    have hin : matchBase ≤ matchBase + ℓ ∧ matchBase + ℓ < matchBase + L := by omega
    simp [hin, LayerGate.eval]
  obtain ⟨hout, hin⟩ := hch d conds hdisj v0
  simp only [parAndAll, evalLayers]
  refine ⟨fun i hi hnot => (hout i hi hnot).trans (hv0_out i hi hnot), fun ℓ hℓ => ?_⟩
  rw [hin ℓ hℓ, hv0_in ℓ hℓ, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor <;> intro h r
  · have hlt := hdisj ℓ hℓ r; rw [← hv0_out _ (by omega) (by omega)]; exact h r
  · have hlt := hdisj ℓ hℓ r; rw [hv0_out _ (by omega) (by omega)]; exact h r

/-- Accumulate acceptance predicate `acc : Q → Bool` from one-hot state wires `eQ q` into `outW`. -/
def accAcceptLayers {Q : Type} [Fintype Q] (eQ : Q ≃ Fin (Fintype.card Q)) (acc : Q → Bool)
    (W outW : ℕ) : List Q → List (List LayerGate)
  | [] => []
  | q :: qs =>
      mkLayer W (fun i =>
        if i = outW then
          if acc q then .gate BinOp.or outW (eQ q).val else LayerGate.copy outW
        else LayerGate.copy i) :: accAcceptLayers eQ acc W outW qs

/-- Exact depth of `accAcceptLayers`. -/
@[simp] theorem accAcceptLayers_length {Q : Type} [Fintype Q] (eQ : Q ≃ Fin (Fintype.card Q))
    (acc : Q → Bool) (W outW : ℕ) (qs : List Q) :
    (accAcceptLayers eQ acc W outW qs).length = qs.length := by
  induction qs with
  | nil => rfl
  | cons _ _ ih => simp [accAcceptLayers, ih]

/-- Validity of `accAcceptLayers`. -/
theorem layerValid_accAcceptLayers {Q : Type} [Fintype Q] (eQ : Q ≃ Fin (Fintype.card Q))
    (acc : Q → Bool) (n W outW : ℕ) (hout : outW < W) (hqW : Fintype.card Q ≤ W) (qs : List Q) :
    LayerValid n W (accAcceptLayers eQ acc W outW qs) := by
  induction qs with
  | nil => exact layerValid_nil n W
  | cons q qs ih =>
      refine layerValid_append (layerValid_mkLayer n W _ fun i hi => ?_) ih
      split_ifs
      · have := (eQ q).isLt; simp [LayerGate.Valid, hout]; omega
      · simp [LayerGate.copy, LayerGate.Valid, hout]
      · simp [LayerGate.copy, LayerGate.Valid, hi]

/-- Evaluation semantics of `accAcceptLayers`: ORs `acc s` into `outW` when `s ∈ qs` and wires
`0 .. |Q| - 1` carry the one-hot encoding of `s`. -/
theorem evalLayers_accAcceptLayers {Q : Type} [Fintype Q] [DecidableEq Q]
    (eQ : Q ≃ Fin (Fintype.card Q)) (acc : Q → Bool) (W outW : ℕ) (hout : outW < W)
    (hqOut : Fintype.card Q ≤ outW) (x : Word) (s : Q) :
    ∀ (qs : List Q) (v : List Bool),
      (∀ q : Q, lookup v (eQ q).val = decide (s = q)) →
      lookup (evalLayers x (accAcceptLayers eQ acc W outW qs) v) outW =
        (lookup v outW || (decide (s ∈ qs) && acc s))
  | [], v, _ => by simp [accAcceptLayers, evalLayers]
  | q :: qs, v, hv => by
      set v' := evalLayer x v (mkLayer W fun i =>
        if i = outW then
          if acc q then .gate BinOp.or outW (eQ q).val else LayerGate.copy outW
        else LayerGate.copy i)
      have hv'_q : ∀ q' : Q, lookup v' (eQ q').val = decide (s = q') := by
        intro q'
        have hlt : (eQ q').val < outW := lt_of_lt_of_le (eQ q').isLt hqOut
        rw [lookup_evalLayer_mkLayer x v W _ _ (by omega)]
        have hne : (eQ q').val ≠ outW := by omega
        simp [hne, hv q']
      have hv'_out : lookup v' outW = (lookup v outW || (decide (s = q) && acc q)) := by
        rw [lookup_evalLayer_mkLayer x v W _ outW hout]
        simp only [↓reduceIte]
        cases ha : acc q with
        | false => simp [LayerGate.eval_copy]
        | true => simp [LayerGate.eval, hv q]
      simp only [accAcceptLayers, evalLayers]
      rw [evalLayers_accAcceptLayers eQ acc W outW hout hqOut x s qs v' hv'_q, hv'_out]
      by_cases hsq : s = q
      · subst hsq
        simp only [List.mem_cons, true_or, decide_true, Bool.true_and]
        cases lookup v outW <;> cases acc s <;> simp
      · simp [List.mem_cons, hsq]

/-- Forward composition `F (start + len - 1) ∘ ⋯ ∘ F start` on a finite state space `α`. -/
def compInterval {α : Type} (F : ℕ → α → α) (start : ℕ) : ℕ → (α → α)
  | 0 => id
  | len + 1 => fun x => F (start + len) (compInterval F start len x)

/-- Concatenation law for `compInterval`. -/
theorem compInterval_add {α : Type} (F : ℕ → α → α) (start m k : ℕ) (x : α) :
    compInterval F start (m + k) x = compInterval F (start + m) k (compInterval F start m x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [← Nat.add_assoc]
      change F (start + (m + k)) (compInterval F start (m + k) x) =
        F (start + m + k) (compInterval F (start + m) k (compInterval F start m x))
      rw [ih, Nat.add_assoc]

/-- Pure Kogge–Stone doubling recurrence over `F : ℕ → α → α`. -/
def ksStep {α : Type} (F : ℕ → α → α) : ℕ → ℕ → (α → α)
  | 0, i => F i
  | s + 1, i =>
      if i < 2 ^ s then ksStep F s i else fun x => ksStep F s i (ksStep F s (i - 2 ^ s) x)

/-- Exact Kogge–Stone invariant: after `s` doubling rounds, slot `i` holds the composition of the
`min (i + 1) (2 ^ s)` maps ending at index `i`. -/
theorem ksStep_invariant {α : Type} (F : ℕ → α → α) :
    ∀ (s i : ℕ) (x : α),
      ksStep F s i x = compInterval F (i + 1 - min (i + 1) (2 ^ s)) (min (i + 1) (2 ^ s)) x
  | 0, i, x => by simp [ksStep, compInterval]
  | s + 1, i, x => by
      simp only [ksStep]
      split_ifs with hlt
      · have h1 : min (i + 1) (2 ^ s) = i + 1 := Nat.min_eq_left (by omega)
        have h2 : min (i + 1) (2 ^ (s + 1)) = i + 1 := by
          have : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.min_eq_left (by omega)
        rw [ksStep_invariant F s i x, h1, h2]
      · dsimp only
        have hm1 : min (i + 1) (2 ^ s) = 2 ^ s := Nat.min_eq_right (by omega)
        set d₂ := min (i - 2 ^ s + 1) (2 ^ s)
        have hsum : d₂ + 2 ^ s = min (i + 1) (2 ^ (s + 1)) := by
          have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; ring
          dsimp only [d₂]; omega
        have hstart : i - 2 ^ s + 1 - d₂ + d₂ = i + 1 - 2 ^ s := by dsimp only [d₂]; omega
        have hstart2 : i - 2 ^ s + 1 - d₂ = i + 1 - min (i + 1) (2 ^ (s + 1)) := by
          dsimp only [d₂]; omega
        rw [ksStep_invariant F s (i - 2 ^ s) x, ksStep_invariant F s i _, hm1]
        rw [← hstart, ← compInterval_add F (i - 2 ^ s + 1 - d₂) d₂ (2 ^ s) x, hsum, hstart2]

/-- **Kogge–Stone completion theorem:** after `Nat.log 2 L + 1` doubling rounds, every slot
`i < L` holds the complete prefix composition `F i ∘ ⋯ ∘ F 0`. -/
theorem ksStep_complete {α : Type} (F : ℕ → α → α) (L i : ℕ) (hi : i < L) (x : α) :
    ksStep F (Nat.log 2 L + 1) i x = compInterval F 0 (i + 1) x := by
  have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
  have hm : min (i + 1) (2 ^ (Nat.log 2 L + 1)) = i + 1 := Nat.min_eq_left (by omega)
  have hsub : i + 1 - (i + 1) = 0 := Nat.sub_self _
  simpa [hm, hsub] using ksStep_invariant F (Nat.log 2 L + 1) i x

/-- Wire index for matrix entry `(ℓ, a, b)` in a block of `L` matrices of size `m × m`. -/
def matWire (base m ℓ a b : ℕ) : ℕ := base + (ℓ * m + a) * m + b

/-- Helper bound: `matWire base m ℓ a b < base + L * m * m` for `ℓ < L, a < m, b < m`. -/
theorem matWire_lt (base L m ℓ a b : ℕ) (hℓ : ℓ < L) (ha : a < m) (hb : b < m) :
    matWire base m ℓ a b < base + L * m * m := by
  unfold matWire
  have h1 : ℓ * m + a + 1 ≤ L * m := by
    have : (ℓ + 1) * m ≤ L * m := Nat.mul_le_mul_right m (by omega)
    nlinarith
  have h2 : (ℓ * m + a) * m + m ≤ L * m * m := by
    have : (ℓ * m + a + 1) * m ≤ L * m * m := Nat.mul_le_mul_right m h1
    nlinarith
  omega

/-- Decoding helper for flattened matrix offset `(ℓ * m + a) * m + b`. -/
theorem mat_offset_decode (m ℓ a b : ℕ) (ha : a < m) (hb : b < m) :
    let off := (ℓ * m + a) * m + b
    off % m = b ∧ (off / m) % m = a ∧ (off / m) / m = ℓ := by
  have h1 : ((ℓ * m + a) * m + b) % m = b := mul_add_mod_eq hb
  have h2 : ((ℓ * m + a) * m + b) / m = ℓ * m + a := mul_add_div_eq hb
  have h3 : (ℓ * m + a) % m = a := mul_add_mod_eq ha
  have h4 : (ℓ * m + a) / m = ℓ := mul_add_div_eq ha
  exact ⟨h1, by rw [h2, h3], by rw [h2, h4]⟩

/-- Upper-bound decoding helper for flattened matrix offset `< L * m * m`. -/
theorem mat_offset_bounds (L m off : ℕ) (hm : 0 < m) (hoff : off < L * m * m) :
    off % m < m ∧ (off / m) % m < m ∧ (off / m) / m < L := by
  refine ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm, ?_⟩
  have h1 : off / m < L * m := (Nat.div_lt_iff_lt_mul hm).mpr hoff
  exact (Nat.div_lt_iff_lt_mul hm).mpr h1

/-- Product layer for round `r` of parallel Kogge–Stone matrix multiplication. -/
def ksMatProdLayer (W matBase prodBase L m shift r : ℕ) : List LayerGate :=
  mkLayer W fun i =>
    if prodBase ≤ i ∧ i < prodBase + L * m * m then
      let off := i - prodBase
      let b := off % m
      let q := off / m
      let a := q % m
      let ℓ := q / m
      if ℓ < shift then LayerGate.copy (matWire matBase m ℓ a b)
      else .gate BinOp.and (matWire matBase m (ℓ - shift) a r) (matWire matBase m ℓ r b)
    else LayerGate.copy i

/-- Accumulation layer for round `r` of parallel Kogge–Stone matrix multiplication. -/
def ksMatAccLayer (W matBase prodBase accBase L m shift : ℕ) : List LayerGate :=
  mkLayer W fun i =>
    if accBase ≤ i ∧ i < accBase + L * m * m then
      let off := i - accBase
      let b := off % m
      let q := off / m
      let a := q % m
      let ℓ := q / m
      if ℓ < shift then LayerGate.copy (matWire matBase m ℓ a b)
      else .gate BinOp.or i (matWire prodBase m ℓ a b)
    else LayerGate.copy i

/-- One inner-product accumulation round `r` (`[prodLayer, accLayer]`). -/
def ksMatRoundLayers (W matBase prodBase accBase L m shift r : ℕ) : List (List LayerGate) :=
  [ksMatProdLayer W matBase prodBase L m shift r, ksMatAccLayer W matBase prodBase accBase L m shift]

/-- Full `m`-round accumulation loop `r = 0 .. lim - 1`. -/
def ksMatLoopLayers (W matBase prodBase accBase L m shift : ℕ) : ℕ → List (List LayerGate)
  | 0 => []
  | lim + 1 =>
      ksMatLoopLayers W matBase prodBase accBase L m shift lim ++
        ksMatRoundLayers W matBase prodBase accBase L m shift lim

/-- Single Kogge–Stone doubling step (`2 * m + 2` layers). -/
def ksDoublingLayers (W matBase prodBase accBase L m shift : ℕ) : List (List LayerGate) :=
  let sz := L * m * m
  let lZero := mkLayer W fun i =>
    if accBase ≤ i ∧ i < accBase + sz then .const false else LayerGate.copy i
  let lCopy := mkLayer W fun i =>
    if matBase ≤ i ∧ i < matBase + sz then LayerGate.copy (accBase + (i - matBase))
    else LayerGate.copy i
  [lZero] ++ ksMatLoopLayers W matBase prodBase accBase L m shift m ++ [lCopy]

/-- Multi-round Kogge–Stone doubling network (`d` rounds with shifts `2^0, …, 2^(d-1)`). -/
def ksFullLayers (W matBase prodBase accBase L m : ℕ) : ℕ → List (List LayerGate)
  | 0 => []
  | d + 1 =>
      ksFullLayers W matBase prodBase accBase L m d ++
        ksDoublingLayers W matBase prodBase accBase L m (2 ^ d)

/-- Exact depth of `ksMatLoopLayers`. -/
@[simp] theorem ksMatLoopLayers_length (W matBase prodBase accBase L m shift lim : ℕ) :
    (ksMatLoopLayers W matBase prodBase accBase L m shift lim).length = 2 * lim := by
  induction lim with
  | zero => rfl
  | succ lim ih => simp [ksMatLoopLayers, ksMatRoundLayers, ih]; omega

/-- Exact depth of `ksDoublingLayers`: `2 * m + 2`. -/
@[simp] theorem ksDoublingLayers_length (W matBase prodBase accBase L m shift : ℕ) :
    (ksDoublingLayers W matBase prodBase accBase L m shift).length = 2 * m + 2 := by
  simp [ksDoublingLayers]

/-- Exact depth of `ksFullLayers`: `(2 * m + 2) * d`. -/
@[simp] theorem ksFullLayers_length (W matBase prodBase accBase L m d : ℕ) :
    (ksFullLayers W matBase prodBase accBase L m d).length = (2 * m + 2) * d := by
  induction d with
  | zero => simp [ksFullLayers]
  | succ d ih => simp [ksFullLayers, ih]; ring

/-- Validity of `ksMatRoundLayers`. -/
theorem layerValid_ksMatRoundLayers (n W matBase prodBase accBase L m shift r : ℕ)
    (hm : 0 < m) (hr : r < m)
    (hmat : matBase + L * m * m ≤ W) (hprod : prodBase + L * m * m ≤ W) :
    LayerValid n W (ksMatRoundLayers W matBase prodBase accBase L m shift r) := by
  unfold ksMatRoundLayers ksMatProdLayer ksMatAccLayer
  refine layerValid_append (layerValid_mkLayer n W _ fun i hi => ?_)
    (layerValid_mkLayer n W _ fun i hi => ?_)
  · dsimp only
    split_ifs with hreg hlt
    · obtain ⟨hb, ha, hℓ⟩ := mat_offset_bounds L m (i - prodBase) hm (by omega)
      have hmw := matWire_lt matBase L m _ _ _ hℓ ha hb
      simp only [LayerGate.copy, LayerGate.Valid]; omega
    · obtain ⟨hb, ha, hℓ⟩ := mat_offset_bounds L m (i - prodBase) hm (by omega)
      have hℓ' : (i - prodBase) / m / m - shift < L := by omega
      have hmw1 := matWire_lt matBase L m _ _ _ hℓ' ha hr
      have hmw2 := matWire_lt matBase L m _ _ _ hℓ hr hb
      simp only [LayerGate.Valid]; omega
    · simp [LayerGate.copy, LayerGate.Valid, hi]
  · dsimp only
    split_ifs with hreg hlt
    · obtain ⟨hb, ha, hℓ⟩ := mat_offset_bounds L m (i - accBase) hm (by omega)
      have hmw := matWire_lt matBase L m _ _ _ hℓ ha hb
      simp only [LayerGate.copy, LayerGate.Valid]; omega
    · obtain ⟨hb, ha, hℓ⟩ := mat_offset_bounds L m (i - accBase) hm (by omega)
      have hmw := matWire_lt prodBase L m _ _ _ hℓ ha hb
      simp only [LayerGate.Valid]; omega
    · simp [LayerGate.copy, LayerGate.Valid, hi]

/-- Validity of `ksDoublingLayers`. -/
theorem layerValid_ksDoublingLayers (n W matBase prodBase accBase L m shift : ℕ)
    (hm : 0 < m)
    (hmat : matBase + L * m * m ≤ W) (hprod : prodBase + L * m * m ≤ W)
    (hacc : accBase + L * m * m ≤ W) :
    LayerValid n W (ksDoublingLayers W matBase prodBase accBase L m shift) := by
  unfold ksDoublingLayers
  dsimp only
  have hloop : ∀ lim ≤ m, LayerValid n W (ksMatLoopLayers W matBase prodBase accBase L m shift lim) := by
    intro lim; induction lim with
    | zero => intro _; exact layerValid_nil n W
    | succ lim ih =>
        intro hle
        exact layerValid_append (ih (by omega))
          (layerValid_ksMatRoundLayers n W matBase prodBase accBase L m shift lim hm (by omega)
            hmat hprod)
  refine layerValid_append (layerValid_append (layerValid_mkLayer n W _ fun i hi => ?_)
    (hloop m le_rfl)) (layerValid_mkLayer n W _ fun i hi => ?_)
  · split_ifs <;> simp [LayerGate.copy, LayerGate.Valid, hi]
  · split_ifs with hreg
    · simp [LayerGate.copy, LayerGate.Valid]; omega
    · simp [LayerGate.copy, LayerGate.Valid, hi]

/-- Validity of `ksFullLayers`. -/
theorem layerValid_ksFullLayers (n W matBase prodBase accBase L m d : ℕ) (hm : 0 < m)
    (h1 : matBase + L * m * m ≤ W) (h2 : prodBase + L * m * m ≤ W)
    (h3 : accBase + L * m * m ≤ W) :
    LayerValid n W (ksFullLayers W matBase prodBase accBase L m d) := by
  induction d with
  | zero => exact layerValid_nil n W
  | succ d ih =>
      exact layerValid_append ih (layerValid_ksDoublingLayers n W matBase prodBase accBase L m _
        hm h1 h2 h3)

/-- Exact evaluation invariant of `ksMatLoopLayers`, preserving all wires outside `[prodBase, accBase + sz)`. -/
theorem evalLayers_ksMatLoopLayers (x : Word) (W matBase prodBase accBase L m shift : ℕ)
    (h1 : matBase + L * m * m ≤ prodBase) (h2 : prodBase + L * m * m ≤ accBase)
    (h3 : accBase + L * m * m ≤ W) :
    ∀ (lim : ℕ), lim ≤ m → ∀ (prev : List Bool),
      (∀ ℓ a b, ℓ < L → a < m → b < m → lookup prev (matWire accBase m ℓ a b) = false) →
      let out := evalLayers x (ksMatLoopLayers W matBase prodBase accBase L m shift lim) prev
      (∀ i < W, (i < prodBase ∨ accBase + L * m * m ≤ i) → lookup out i = lookup prev i) ∧
      ∀ ℓ a b, ℓ < L → a < m → b < m →
        lookup out (matWire accBase m ℓ a b) =
          if ℓ < shift then
            if lim = 0 then false else lookup prev (matWire matBase m ℓ a b)
          else
            (List.range lim).any (fun r =>
              lookup prev (matWire matBase m (ℓ - shift) a r) &&
              lookup prev (matWire matBase m ℓ r b)) := by
  intro lim
  induction lim with
  | zero =>
      intro _ prev hzero
      exact ⟨fun _ _ _ => rfl, fun ℓ a b hℓ ha hb => by
        simp [ksMatLoopLayers, evalLayers, hzero ℓ a b hℓ ha hb]⟩
  | succ lim ih =>
      intro hle prev hzero
      obtain ⟨hpref, hacc⟩ := ih (by omega) prev hzero
      set mid := evalLayers x (ksMatLoopLayers W matBase prodBase accBase L m shift lim) prev
      have hmat_eq : ∀ ℓ a b, ℓ < L → a < m → b < m →
          lookup mid (matWire matBase m ℓ a b) = lookup prev (matWire matBase m ℓ a b) := by
        intro ℓ a b hℓ ha hb
        have hlt := matWire_lt matBase L m ℓ a b hℓ ha hb
        exact hpref _ (by omega) (Or.inl (by omega))
      set v₁ := evalLayer x mid (ksMatProdLayer W matBase prodBase L m shift lim)
      have hv₁_out : ∀ i < W, ¬ (prodBase ≤ i ∧ i < prodBase + L * m * m) →
          lookup v₁ i = lookup mid i := by
        intro i hi hnot
        dsimp only [v₁, ksMatProdLayer]
        rw [lookup_evalLayer_mkLayer x mid W _ i hi]
        simp [hnot]
      have hv₁_prod : ∀ ℓ a b, ℓ < L → a < m → b < m →
          lookup v₁ (matWire prodBase m ℓ a b) =
            if ℓ < shift then lookup prev (matWire matBase m ℓ a b)
            else lookup prev (matWire matBase m (ℓ - shift) a lim) &&
                 lookup prev (matWire matBase m ℓ lim b) := by
        intro ℓ a b hℓ ha hb
        have hlt := matWire_lt prodBase L m ℓ a b hℓ ha hb
        dsimp only [v₁, ksMatProdLayer]
        rw [lookup_evalLayer_mkLayer x mid W _ _ (by omega)]
        have hin : prodBase ≤ matWire prodBase m ℓ a b ∧
            matWire prodBase m ℓ a b < prodBase + L * m * m := ⟨by unfold matWire; omega, hlt⟩
        have hoff : matWire prodBase m ℓ a b - prodBase = (ℓ * m + a) * m + b := by
          unfold matWire; omega
        obtain ⟨hb', ha', hℓ'⟩ := mat_offset_decode m ℓ a b ha hb
        simp only [hin, and_self, ↓reduceIte, hoff, hb', ha', hℓ']
        split_ifs with hls
        · simp [LayerGate.eval_copy, hmat_eq ℓ a b hℓ ha hb]
        · simp only [LayerGate.eval, BinOp.eval_and]
          rw [hmat_eq (ℓ - shift) a lim (by omega) ha (by omega),
              hmat_eq ℓ lim b hℓ (by omega) hb]
      have hround : evalLayers x (ksMatLoopLayers W matBase prodBase accBase L m shift (lim + 1)) prev =
          evalLayer x v₁ (ksMatAccLayer W matBase prodBase accBase L m shift) := by
        simp [ksMatLoopLayers, ksMatRoundLayers, evalLayers_append, evalLayers, mid, v₁]
      rw [hround]
      refine ⟨fun i hi hout => ?_, fun ℓ a b hℓ ha hb => ?_⟩
      · dsimp only [ksMatAccLayer]
        rw [lookup_evalLayer_mkLayer x v₁ W _ i hi]
        have hna : ¬ (accBase ≤ i ∧ i < accBase + L * m * m) := by omega
        have hnp : ¬ (prodBase ≤ i ∧ i < prodBase + L * m * m) := by omega
        simp [hna, hv₁_out i hi hnp, hpref i hi hout]
      · have hlt := matWire_lt accBase L m ℓ a b hℓ ha hb
        dsimp only [ksMatAccLayer]
        rw [lookup_evalLayer_mkLayer x v₁ W _ _ (by omega)]
        have hin : accBase ≤ matWire accBase m ℓ a b ∧
            matWire accBase m ℓ a b < accBase + L * m * m := ⟨by unfold matWire; omega, hlt⟩
        have hoff : matWire accBase m ℓ a b - accBase = (ℓ * m + a) * m + b := by
          unfold matWire; omega
        obtain ⟨hb', ha', hℓ'⟩ := mat_offset_decode m ℓ a b ha hb
        simp only [hin, and_self, ↓reduceIte, hoff, hb', ha', hℓ']
        by_cases hls : ℓ < shift
        · simp only [hls, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            LayerGate.eval_copy]
          have hltm := matWire_lt matBase L m ℓ a b hℓ ha hb
          rw [hv₁_out _ (by omega) (by omega), hmat_eq ℓ a b hℓ ha hb]
        · simp only [hls, ↓reduceIte, LayerGate.eval, BinOp.eval_or]
          have hna : ¬ (prodBase ≤ matWire accBase m ℓ a b ∧
              matWire accBase m ℓ a b < prodBase + L * m * m) := by unfold matWire; omega
          rw [hv₁_out _ (by omega) hna, hacc ℓ a b hℓ ha hb,
              hv₁_prod ℓ a b hℓ ha hb]
          simp only [hls, ↓reduceIte, List.range_succ, List.any_append, List.any_cons,
            List.any_nil, Bool.or_false]

/-- **Exact Semantics of `ksDoublingLayers`** on any active prefix `L_act ≤ L`, preserving all
wires `< matBase` and all wires `≥ accBase + L * m * m`. -/
theorem evalLayers_ksDoublingLayers (x : Word) (W matBase prodBase accBase L L_act m shift : ℕ)
    (hm : 0 < m) (hact : L_act ≤ L)
    (h1 : matBase + L * m * m ≤ prodBase) (h2 : prodBase + L * m * m ≤ accBase)
    (h3 : accBase + L * m * m ≤ W)
    (prev : List Bool) (f : ℕ → Fin m → Fin m)
    (hmat : ∀ (ℓ : ℕ) (a b : Fin m), ℓ < L_act →
      lookup prev (matWire matBase m ℓ a.val b.val) = decide (f ℓ a = b)) :
    let out := evalLayers x (ksDoublingLayers W matBase prodBase accBase L m shift) prev
    (∀ i < W, (i < matBase ∨ accBase + L * m * m ≤ i) → lookup out i = lookup prev i) ∧
    ∀ (ℓ : ℕ) (a b : Fin m), ℓ < L_act →
      lookup out (matWire matBase m ℓ a.val b.val) =
        decide ((if ℓ < shift then f ℓ a else f ℓ (f (ℓ - shift) a)) = b) := by
  let sz := L * m * m
  set lZero := mkLayer W fun i =>
    if accBase ≤ i ∧ i < accBase + sz then .const false else LayerGate.copy i
  set lCopy := mkLayer W fun i =>
    if matBase ≤ i ∧ i < matBase + sz then LayerGate.copy (accBase + (i - matBase))
    else LayerGate.copy i
  set v0 := evalLayer x prev lZero
  have hv0_out : ∀ i < W, ¬ (accBase ≤ i ∧ i < accBase + sz) → lookup v0 i = lookup prev i := by
    intro i hi hnot
    dsimp only [v0, lZero]; rw [lookup_evalLayer_mkLayer x prev W _ i hi]; simp [hnot]
  have hv0_zero : ∀ ℓ a b, ℓ < L → a < m → b < m →
      lookup v0 (matWire accBase m ℓ a b) = false := by
    intro ℓ a b hℓ ha hb
    have hlt := matWire_lt accBase L m ℓ a b hℓ ha hb
    dsimp only [v0, lZero]; rw [lookup_evalLayer_mkLayer x prev W _ _ (by omega)]
    have hin : accBase ≤ matWire accBase m ℓ a b ∧ matWire accBase m ℓ a b < accBase + sz :=
      ⟨by unfold matWire; omega, hlt⟩
    simp [hin, LayerGate.eval]
  obtain ⟨hmid_out, hmid_acc⟩ :=
    evalLayers_ksMatLoopLayers x W matBase prodBase accBase L m shift h1 h2 h3 m le_rfl v0 hv0_zero
  set mid := evalLayers x (ksMatLoopLayers W matBase prodBase accBase L m shift m) v0
  have heq_out : evalLayers x (ksDoublingLayers W matBase prodBase accBase L m shift) prev =
      evalLayer x mid lCopy := by
    simp [ksDoublingLayers, evalLayers_append, evalLayers, v0, lZero, lCopy, mid, sz]
  rw [heq_out]
  refine ⟨fun i hi hout => ?_, fun ℓ a b hℓ => ?_⟩
  · dsimp only [lCopy]
    rw [lookup_evalLayer_mkLayer x mid W _ i hi]
    have hnm : ¬ (matBase ≤ i ∧ i < matBase + sz) := by omega
    have hna : ¬ (accBase ≤ i ∧ i < accBase + sz) := by omega
    have hout' : i < prodBase ∨ accBase + L * m * m ≤ i := by omega
    simp [hnm, hmid_out i hi hout', hv0_out i hi hna]
  · have hlt := matWire_lt matBase L m ℓ a.val b.val (by omega) a.isLt b.isLt
    dsimp only [lCopy]
    rw [lookup_evalLayer_mkLayer x mid W _ _ (by omega)]
    have hin : matBase ≤ matWire matBase m ℓ a.val b.val ∧
        matWire matBase m ℓ a.val b.val < matBase + sz := ⟨by unfold matWire; omega, hlt⟩
    have hwire : accBase + (matWire matBase m ℓ a.val b.val - matBase) =
        matWire accBase m ℓ a.val b.val := by unfold matWire; omega
    simp only [hin, and_self, ↓reduceIte, LayerGate.eval_copy, hwire]
    rw [hmid_acc ℓ a.val b.val (by omega) a.isLt b.isLt]
    by_cases hls : ℓ < shift
    · simp only [hls, ↓reduceIte]
      have hm0 : m ≠ 0 := by omega
      simp only [hm0, ↓reduceIte]
      rw [hv0_out _ (by omega) (by omega)]
      exact hmat ℓ a b hℓ
    · simp only [hls, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨r, hr, hr1, hr2⟩
        have hlt1 := matWire_lt matBase L m (ℓ - shift) a.val r (by omega) a.isLt hr
        have hlt2 := matWire_lt matBase L m ℓ r b.val (by omega) hr b.isLt
        rw [hv0_out _ (by omega) (by omega),
            hmat (ℓ - shift) a ⟨r, hr⟩ (by omega)] at hr1
        rw [hv0_out _ (by omega) (by omega),
            hmat ℓ ⟨r, hr⟩ b hℓ] at hr2
        simp only [decide_eq_true_eq] at hr1 hr2
        rw [hr1]; exact hr2
      · intro hcomp
        refine ⟨(f (ℓ - shift) a).val, (f (ℓ - shift) a).isLt, ?_, ?_⟩
        · have hlt1 := matWire_lt matBase L m (ℓ - shift) a.val _ (by omega) a.isLt
            (f (ℓ - shift) a).isLt
          rw [hv0_out _ (by omega) (by omega),
              hmat (ℓ - shift) a (f (ℓ - shift) a) (by omega)]
          simp
        · have hlt2 := matWire_lt matBase L m ℓ _ b.val (by omega)
            (f (ℓ - shift) a).isLt b.isLt
          rw [hv0_out _ (by omega) (by omega),
              hmat ℓ (f (ℓ - shift) a) b hℓ]
          simp [hcomp]

/-- **Exact Semantics of `ksFullLayers`** on any active prefix `L_act ≤ L`. -/
theorem evalLayers_ksFullLayers (x : Word) (W matBase prodBase accBase L L_act m : ℕ)
    (hm : 0 < m) (hact : L_act ≤ L)
    (h1 : matBase + L * m * m ≤ prodBase) (h2 : prodBase + L * m * m ≤ accBase)
    (h3 : accBase + L * m * m ≤ W) (prev : List Bool) (F : ℕ → Fin m → Fin m)
    (hmat : ∀ (ℓ : ℕ) (a b : Fin m), ℓ < L_act →
      lookup prev (matWire matBase m ℓ a.val b.val) = decide (F ℓ a = b)) :
    ∀ d : ℕ,
      let out := evalLayers x (ksFullLayers W matBase prodBase accBase L m d) prev
      (∀ i < W, (i < matBase ∨ accBase + L * m * m ≤ i) → lookup out i = lookup prev i) ∧
      ∀ (ℓ : ℕ) (a b : Fin m), ℓ < L_act →
        lookup out (matWire matBase m ℓ a.val b.val) = decide (ksStep F d ℓ a = b) := by
  intro d
  induction d with
  | zero => exact ⟨fun _ _ _ => rfl, hmat⟩
  | succ d ih =>
      obtain ⟨hpref, hstep⟩ := ih
      simp only [ksFullLayers, evalLayers_append]
      obtain ⟨hpref', hstep'⟩ := evalLayers_ksDoublingLayers x W matBase prodBase accBase L L_act m
        (2 ^ d) hm hact h1 h2 h3 _ (ksStep F d) hstep
      refine ⟨fun i hi hout => (hpref' i hi hout).trans (hpref i hi hout), fun ℓ a b hℓ => ?_⟩
      have hres := hstep' ℓ a b hℓ
      by_cases hls : ℓ < 2 ^ d
      · simpa [ksStep, hls] using hres
      · simpa [ksStep, hls] using hres

/-! ## Section 7: Universal 3-Work-Tape Oblivious Micro-Instruction Machine (`microTM`) -/

/-- Atomic micro-instructions executed by the universal 3-work-tape oblivious machine `microTM`.
Every instruction moves every head by a data-independent direction, so any fixed program yields an
oblivious schedule on `SimTM 3 MicroState Bool`. -/
inductive MicroOp where
  -- Move the read-only input head by `d`.
  | moveIn (d : Dir)
  -- Move work head `j ∈ Fin 3` by `d`.
  | moveWork (j : Fin 3) (d : Dir)
  -- Load the current input-tape bit (default `false` out of bounds) into register `rA`.
  | loadInA
  -- Load the current input-tape bit (default `false` out of bounds) into register `rB`.
  | loadInB
  -- Load the current bit on work tape `j` into register `rA`.
  | loadWorkA (j : Fin 3)
  -- Load the current bit on work tape `j` into register `rB`.
  | loadWorkB (j : Fin 3)
  -- Write register `rA` to the current cell of work tape `j`.
  | storeWorkA (j : Fin 3)
  -- Set register `rA` to constant `b`.
  | setA (b : Bool)
  -- Set register `rB` to constant `b`.
  | setB (b : Bool)
  -- Swap registers `rA` and `rB`.
  | swapAB
  -- Replace `rA` with `op.eval rA rB`.
  | applyOp (op : BinOp)
  -- No-op instruction.
  | noop
  deriving DecidableEq

namespace MicroOp

/-- Encode a `Dir` into `{0, 1, 2}`. -/
def dirToNat : Dir → ℕ
  | .L => 0
  | .S => 1
  | .R => 2

/-- Decode `{0, 1, 2}` back into `Dir`. -/
def natToDir : ℕ → Dir
  | 0 => .L
  | 1 => .S
  | _ => .R

/-- Encode a 4-bit `BinOp` truth table into `0..15`. -/
def binOpToNat (op : BinOp) : ℕ :=
  (if op.tt00 then 1 else 0) + (if op.tt01 then 2 else 0) +
  (if op.tt10 then 4 else 0) + (if op.tt11 then 8 else 0)

/-- Decode `0..15` back into a `BinOp`. -/
def natToBinOp (c : ℕ) : BinOp :=
  ⟨c.testBit 0, c.testBit 1, c.testBit 2, c.testBit 3⟩

/-- `natToBinOp` is a left inverse to `binOpToNat`. -/
theorem natToBinOp_binOpToNat (op : BinOp) : natToBinOp (binOpToNat op) = op := by
  rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Encode a `MicroOp` into a 6-bit natural opcode `< 64`. -/
def toNat : MicroOp → ℕ
  | .moveIn d => dirToNat d
  | .moveWork j d => 3 + 3 * j.val + dirToNat d
  | .loadInA => 12
  | .loadInB => 13
  | .loadWorkA j => 14 + j.val
  | .loadWorkB j => 17 + j.val
  | .storeWorkA j => 20 + j.val
  | .setA false => 23
  | .setA true => 24
  | .setB false => 25
  | .setB true => 26
  | .swapAB => 27
  | .applyOp op => 28 + binOpToNat op
  | .noop => 44

/-- Decode a 6-bit opcode back into a `MicroOp`. -/
def ofNat (c : ℕ) : MicroOp :=
  if c < 3 then .moveIn (natToDir c)
  else if hc : c < 12 then
    .moveWork ⟨(c - 3) / 3, by omega⟩ (natToDir ((c - 3) % 3))
  else if c = 12 then .loadInA
  else if c = 13 then .loadInB
  else if h1 : c < 17 then .loadWorkA ⟨c - 14, by omega⟩
  else if h2 : c < 20 then .loadWorkB ⟨c - 17, by omega⟩
  else if h3 : c < 23 then .storeWorkA ⟨c - 20, by omega⟩
  else if c = 23 then .setA false
  else if c = 24 then .setA true
  else if c = 25 then .setB false
  else if c = 26 then .setB true
  else if c = 27 then .swapAB
  else if c < 44 then .applyOp (natToBinOp (c - 28))
  else .noop

/-- Every `MicroOp` opcode fits in 6 bits (`< 64`). -/
theorem toNat_lt (op : MicroOp) : op.toNat < 64 := by
  cases op with
  | moveIn d => cases d <;> decide
  | moveWork j d => fin_cases j <;> cases d <;> decide
  | loadWorkA j | loadWorkB j | storeWorkA j => fin_cases j <;> decide
  | setA b | setB b => cases b <;> decide
  | applyOp op =>
      rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
  | _ => decide

/-- `ofNat` is a left inverse to `toNat`. -/
theorem ofNat_toNat (op : MicroOp) : ofNat op.toNat = op := by
  cases op with
  | moveIn d => cases d <;> rfl
  | moveWork j d => fin_cases j <;> cases d <;> rfl
  | loadWorkA j | loadWorkB j | storeWorkA j => fin_cases j <;> rfl
  | setA b | setB b => cases b <;> rfl
  | applyOp op =>
      rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
  | _ => rfl

/-- Input-head direction of a micro-instruction. -/
def inDir : MicroOp → Dir
  | .moveIn d => d
  | _ => .S

/-- Work-head `j` direction of a micro-instruction. -/
def workDir : MicroOp → Fin 3 → Dir
  | .moveWork j' d, j => if j = j' then d else .S
  | _, _ => .S

end MicroOp

/-- Finite control state of `microTM`: two 1-bit registers `(rA, rB)`, a 6-step opcode bit counter
`bitIdx`, and a 5-bit opcode shift accumulator `acc`. -/
structure MicroState where
  -- Primary 1-bit accumulator (also the acceptance bit at halt).
  rA : Bool
  -- Secondary 1-bit operand register.
  rB : Bool
  -- Position `0..5` within the current 6-bit opcode.
  bitIdx : Fin 6
  -- High 5 bits of the opcode being shifted in from the advice tape.
  acc : Fin 32
  deriving DecidableEq, Repr

instance : Fintype MicroState :=
  Fintype.ofEquiv (Bool × Bool × Fin 6 × Fin 32)
    { toFun := fun ⟨a, b, i, c⟩ => ⟨a, b, i, c⟩
      invFun := fun s => (s.rA, s.rB, s.bitIdx, s.acc)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Encode a 6-bit natural number `c < 64` as a 6-bit MSB-first `Word`. -/
def encode6 (c : ℕ) : Word :=
  [c.testBit 5, c.testBit 4, c.testBit 3, c.testBit 2, c.testBit 1, c.testBit 0]

/-- Encode a list of `MicroOp`s as a binary advice word of length `6 * ops.length`. -/
def encodeMicroProg (ops : List MicroOp) : Word :=
  ops.flatMap (fun op => encode6 op.toNat)

/-- Length of `encodeMicroProg ops` is `6 * ops.length`. -/
theorem encodeMicroProg_length (ops : List MicroOp) :
    (encodeMicroProg ops).length = 6 * ops.length := by
  have h := list_flatMap_length_const ops (fun op => encode6 op.toNat) 6 (fun _ _ => rfl)
  simpa [encodeMicroProg, Nat.mul_comm] using h

/-- Primary register update for a decoded `MicroOp`. -/
def microNextA (rA rB inBit : Bool) (wSym : Fin 3 → Bool) : MicroOp → Bool
  | .loadInA => inBit
  | .loadWorkA j => wSym j
  | .setA b => b
  | .swapAB => rB
  | .applyOp f => f.eval rA rB
  | _ => rA

/-- Secondary register update for a decoded `MicroOp`. -/
def microNextB (rA rB inBit : Bool) (wSym : Fin 3 → Bool) : MicroOp → Bool
  | .loadInB => inBit
  | .loadWorkB j => wSym j
  | .setB b => b
  | .swapAB => rA
  | _ => rB

/-- Work-tape symbol write update for a decoded `MicroOp`. -/
def microWriteSym (rA : Bool) (wSym : Fin 3 → Bool) : MicroOp → Fin 3 → Bool
  | .storeWorkA j' => fun j => if j = j' then rA else wSym j
  | _ => wSym

/-- Universal 3-work-tape oblivious `SimTM` decoding 6-bit binary `MicroOp` opcodes from the
read-only advice tape while keeping all data heads stationary during decode cycles. -/
def microTM : SimTM 3 MicroState Bool where
  start := ⟨false, false, 0, 0⟩
  blank := false
  accept s := s.rA
  δ s inSym advSym wSym :=
    let bit : ℕ := if advSym = some true then 1 else 0
    if h5 : s.bitIdx.val < 5 then
      (⟨s.rA, s.rB, ⟨s.bitIdx.val + 1, by omega⟩, ⟨(2 * s.acc.val + bit) % 32,
          Nat.mod_lt _ (by omega)⟩⟩,
        .S, .R, wSym, fun _ => .S)
    else
      let op := MicroOp.ofNat (2 * s.acc.val + bit)
      let inBit := match inSym with | some b => b | none => false
      (⟨microNextA s.rA s.rB inBit wSym op, microNextB s.rA s.rB inBit wSym op, 0, 0⟩,
        op.inDir, .R, microWriteSym s.rA wSym op, op.workDir)

/-- High-level memory snapshot of `microTM` between 6-step instruction boundaries. -/
structure MicroMem where
  -- Primary 1-bit register.
  rA : Bool
  -- Secondary 1-bit register.
  rB : Bool
  -- Read-only input head position.
  inHead : ℤ
  -- Three work-tape head positions.
  workHead : Fin 3 → ℤ
  -- Three read-write Boolean work tapes.
  workTape : Fin 3 → ℤ → Bool

/-- Initial memory state of `microTM`. -/
def initMicroMem : MicroMem :=
  ⟨false, false, 0, fun _ => 0, fun _ _ => false⟩

/-- High-level single-instruction semantics of `MicroOp` on `MicroMem`. -/
def execMicroOp (x : Word) (op : MicroOp) (m : MicroMem) : MicroMem :=
  let inBit := match readROTape x m.inHead with | some b => b | none => false
  let wSym : Fin 3 → Bool := fun j => m.workTape j (m.workHead j)
  ⟨microNextA m.rA m.rB inBit wSym op,
   microNextB m.rA m.rB inBit wSym op,
   m.inHead + op.inDir.toInt,
   fun j => m.workHead j + (op.workDir j).toInt,
   fun j pos => if pos = m.workHead j then microWriteSym m.rA wSym op j else m.workTape j pos⟩

/-- Non-store instructions leave all work tapes untouched. -/
@[simp] theorem execMicroOp_workTape_moveIn (x : Word) (d : Dir) (m : MicroMem) :
    (execMicroOp x (.moveIn d) m).workTape = m.workTape := by
  funext j pos; simp only [execMicroOp, microWriteSym]; split_ifs with h <;> simp [h]

/-- `moveWork` leaves all work tapes untouched. -/
@[simp] theorem execMicroOp_workTape_moveWork (x : Word) (j' : Fin 3) (d : Dir) (m : MicroMem) :
    (execMicroOp x (.moveWork j' d) m).workTape = m.workTape := by
  funext j pos; simp only [execMicroOp, microWriteSym]; split_ifs with h <;> simp [h]

/-- `loadInA` leaves all work tapes untouched. -/
@[simp] theorem execMicroOp_workTape_loadInA (x : Word) (m : MicroMem) :
    (execMicroOp x .loadInA m).workTape = m.workTape := by
  funext j pos; simp only [execMicroOp, microWriteSym]; split_ifs with h <;> simp [h]

/-- `loadWorkA` leaves all work tapes untouched. -/
@[simp] theorem execMicroOp_workTape_loadWorkA (x : Word) (j' : Fin 3) (m : MicroMem) :
    (execMicroOp x (.loadWorkA j') m).workTape = m.workTape := by
  funext j pos; simp only [execMicroOp, microWriteSym]; split_ifs with h <;> simp [h]

/-- `loadWorkB` leaves all work tapes untouched. -/
@[simp] theorem execMicroOp_workTape_loadWorkB (x : Word) (j' : Fin 3) (m : MicroMem) :
    (execMicroOp x (.loadWorkB j') m).workTape = m.workTape := by
  funext j pos; simp only [execMicroOp, microWriteSym]; split_ifs with h <;> simp [h]

/-- `setA` leaves all work tapes untouched. -/
@[simp] theorem execMicroOp_workTape_setA (x : Word) (b : Bool) (m : MicroMem) :
    (execMicroOp x (.setA b) m).workTape = m.workTape := by
  funext j pos; simp only [execMicroOp, microWriteSym]; split_ifs with h <;> simp [h]

/-- `applyOp` leaves all work tapes untouched. -/
@[simp] theorem execMicroOp_workTape_applyOp (x : Word) (f : BinOp) (m : MicroMem) :
    (execMicroOp x (.applyOp f) m).workTape = m.workTape := by
  funext j pos; simp only [execMicroOp, microWriteSym]; split_ifs with h <;> simp [h]

/-- `storeWorkA j'` writes `m.rA` only at `(j', m.workHead j')`. -/
@[simp] theorem execMicroOp_workTape_storeWorkA (x : Word) (j' : Fin 3) (m : MicroMem)
    (j : Fin 3) (pos : ℤ) :
    (execMicroOp x (.storeWorkA j') m).workTape j pos =
      if j = j' ∧ pos = m.workHead j' then m.rA else m.workTape j pos := by
  simp only [execMicroOp, microWriteSym]
  by_cases hj : j = j'
  · subst hj; by_cases hp : pos = m.workHead j <;> simp [hp]
  · by_cases hp : pos = m.workHead j <;> simp [hj, hp]

/-- Execute a sequence of `MicroOp`s left-to-right on `MicroMem`. -/
def execMicroProg (x : Word) (ops : List MicroOp) (m : MicroMem) : MicroMem :=
  ops.foldl (fun acc op => execMicroOp x op acc) m

/-- `execMicroProg` distributes over list append. -/
@[simp] theorem execMicroProg_append (x : Word) (ops₁ ops₂ : List MicroOp) (m : MicroMem) :
    execMicroProg x (ops₁ ++ ops₂) m = execMicroProg x ops₂ (execMicroProg x ops₁ m) :=
  List.foldl_append

/-- `execMicroProg` on empty list is identity. -/
@[simp] theorem execMicroProg_nil (x : Word) (m : MicroMem) : execMicroProg x [] m = m := rfl

/-- `execMicroProg` on cons executes the head op first. -/
@[simp] theorem execMicroProg_cons (x : Word) (op : MicroOp) (ops : List MicroOp) (m : MicroMem) :
    execMicroProg x (op :: ops) m = execMicroProg x ops (execMicroOp x op m) := rfl

/-- Work-head and input-head positions of `execMicroOp` are independent of the input word `x`. -/
theorem execMicroOp_heads_indep (x y : Word) (op : MicroOp) (m₁ m₂ : MicroMem)
    (hi : m₁.inHead = m₂.inHead) (hw : m₁.workHead = m₂.workHead) :
    (execMicroOp x op m₁).inHead = (execMicroOp y op m₂).inHead ∧
    (execMicroOp x op m₁).workHead = (execMicroOp y op m₂).workHead := by
  simp [execMicroOp, hi, hw]

/-- Oblivious head-movement schedule induced by a `MicroOp` program `ops`. -/
def microSchedule (ops : List MicroOp) : ObliviousSchedule 3 where
  inDir t := if t % 6 = 5 then (ops.getD (t / 6) .noop).inDir else .S
  advDir _ := .R
  workDir t j := if t % 6 = 5 then (ops.getD (t / 6) .noop).workDir j else .S

/-- Total head reversals of a `MicroOp` list across the input head and all 3 work heads. -/
def microProgReversals (ops : List MicroOp) : ℕ :=
  countDirReversals (ops.map MicroOp.inDir) +
  ∑ j : Fin 3, countDirReversals (ops.map (fun op => op.workDir j))

/-- Reversal bound for concatenated `MicroOp` programs: at most `4` boundary switches across the
input head and 3 work heads. -/
theorem microProgReversals_append_le (ops₁ ops₂ : List MicroOp) :
    microProgReversals (ops₁ ++ ops₂) ≤ microProgReversals ops₁ + microProgReversals ops₂ + 4 := by
  unfold microProgReversals
  have h0 : countDirReversals ((ops₁ ++ ops₂).map MicroOp.inDir) ≤
      countDirReversals (ops₁.map MicroOp.inDir) +
        countDirReversals (ops₂.map MicroOp.inDir) + 1 := by
    rw [List.map_append]; exact countDirReversals_append_le _ _
  have hwk : ∑ j : Fin 3, countDirReversals ((ops₁ ++ ops₂).map (fun op => op.workDir j)) ≤
      (∑ j : Fin 3, countDirReversals (ops₁.map (fun op => op.workDir j))) +
      (∑ j : Fin 3, countDirReversals (ops₂.map (fun op => op.workDir j))) + 3 := by
    calc ∑ j : Fin 3, countDirReversals ((ops₁ ++ ops₂).map (fun op => op.workDir j))
        ≤ ∑ j : Fin 3, (countDirReversals (ops₁.map (fun op => op.workDir j)) +
            countDirReversals (ops₂.map (fun op => op.workDir j)) + 1) :=
          Finset.sum_le_sum fun j _ => by
            rw [List.map_append]; exact countDirReversals_append_le _ _
      _ = (∑ j : Fin 3, countDirReversals (ops₁.map (fun op => op.workDir j))) +
          (∑ j : Fin 3, countDirReversals (ops₂.map (fun op => op.workDir j))) + 3 := by
            simp [Finset.sum_add_distrib]
  omega

/-- A program whose moves are non-negative (`∈ {.S, .R}`) on every head incurs `0` reversals. -/
theorem microProgReversals_nonNeg (ops : List MicroOp)
    (hin : ∀ op ∈ ops, op.inDir = .S ∨ op.inDir = .R)
    (hw : ∀ op ∈ ops, ∀ j : Fin 3, op.workDir j = .S ∨ op.workDir j = .R) :
    microProgReversals ops = 0 := by
  unfold microProgReversals countDirReversals
  have h0 := countDirReversalsAux_nonNeg (ops.map MicroOp.inDir)
    (by intro d hd; simp only [List.mem_map] at hd; obtain ⟨op, ho, rfl⟩ := hd; exact hin op ho)
    none (Or.inl rfl)
  have h1 : ∀ j : Fin 3, countDirReversalsAux none (ops.map (fun op => op.workDir j)) = 0 := by
    intro j
    exact countDirReversalsAux_nonNeg _
      (by intro d hd; simp only [List.mem_map] at hd; obtain ⟨op, ho, rfl⟩ := hd; exact hw op ho j)
      none (Or.inl rfl)
  simp [h0, h1]

/-- A program whose moves are non-positive (`∈ {.S, .L}`) on every head incurs `0` reversals. -/
theorem microProgReversals_nonPos (ops : List MicroOp)
    (hin : ∀ op ∈ ops, op.inDir = .S ∨ op.inDir = .L)
    (hw : ∀ op ∈ ops, ∀ j : Fin 3, op.workDir j = .S ∨ op.workDir j = .L) :
    microProgReversals ops = 0 := by
  unfold microProgReversals countDirReversals
  have h0 := countDirReversalsAux_nonPos (ops.map MicroOp.inDir)
    (by intro d hd; simp only [List.mem_map] at hd; obtain ⟨op, ho, rfl⟩ := hd; exact hin op ho)
    none (Or.inl rfl)
  have h1 : ∀ j : Fin 3, countDirReversalsAux none (ops.map (fun op => op.workDir j)) = 0 := by
    intro j
    exact countDirReversalsAux_nonPos _
      (by intro d hd; simp only [List.mem_map] at hd; obtain ⟨op, ho, rfl⟩ := hd; exact hw op ho j)
      none (Or.inl rfl)
  simp [h0, h1]

/-- Composable work-head space invariant for a `MicroOp` program starting from `m`: every work head
stays in `[0, S)` before and after every instruction. -/
def MicroSpaceBound (S : ℕ) : MicroMem → List MicroOp → Prop
  | m, [] => ∀ j : Fin 3, 0 ≤ m.workHead j ∧ m.workHead j < S
  | m, op :: rest =>
      (∀ j : Fin 3, 0 ≤ m.workHead j ∧ m.workHead j < S) ∧
      MicroSpaceBound S (execMicroOp [] op m) rest

/-- `MicroSpaceBound` depends only on the initial work-head positions. -/
theorem microSpaceBound_congr (S : ℕ) (ops : List MicroOp) (m₁ m₂ : MicroMem)
    (hw : m₁.workHead = m₂.workHead) (h : MicroSpaceBound S m₁ ops) :
    MicroSpaceBound S m₂ ops := by
  induction ops generalizing m₁ m₂ with
  | nil => intro j; rw [← hw]; exact h j
  | cons op rest ih =>
      refine ⟨fun j => by rw [← hw]; exact h.1 j, ih _ _ ?_ h.2⟩
      simp [execMicroOp, hw]

/-- `MicroSpaceBound` composes cleanly across list concatenation. -/
theorem microSpaceBound_append (S : ℕ) (x : Word) (m : MicroMem) (ops₁ ops₂ : List MicroOp)
    (h₁ : MicroSpaceBound S m ops₁)
    (h₂ : MicroSpaceBound S (execMicroProg x ops₁ m) ops₂) :
    MicroSpaceBound S m (ops₁ ++ ops₂) := by
  induction ops₁ generalizing m with
  | nil => exact h₂
  | cons op rest ih =>
      refine ⟨h₁.1, ih (execMicroOp [] op m) h₁.2 ?_⟩
      refine microSpaceBound_congr S ops₂ (execMicroProg x rest (execMicroOp x op m))
        (execMicroProg x rest (execMicroOp [] op m)) ?_ h₂
      have hwh : ∀ (l : List MicroOp) (a b : MicroMem), a.workHead = b.workHead →
          (execMicroProg x l a).workHead = (execMicroProg x l b).workHead := by
        intro l; induction l with
        | nil => intro a b h; exact h
        | cons o r ihr => intro a b h; exact ihr _ _ (by simp [execMicroOp, h])
      exact hwh rest _ _ (by simp [execMicroOp])

private theorem readROTape_encodeMicroProg (ops : List MicroOp) (idx r : ℕ)
    (hidx : idx < ops.length) (hr : r < 6) :
    readROTape (encodeMicroProg ops) ((6 * idx + r : ℕ) : ℤ) =
      some ((ops[idx]).toNat.testBit (5 - r)) := by
  induction ops generalizing idx with
  | nil => simp at hidx
  | cons op rest ih =>
      cases idx with
      | zero =>
          unfold encodeMicroProg readROTape
          simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, Int.natCast_nonneg,
            Int.toNat_natCast, true_and, List.length_append]
          have h6 : (encode6 op.toNat).length = 6 := rfl
          have hlt : r < (encode6 op.toNat).length + (rest.flatMap (fun o => encode6 o.toNat)).length := by
            omega
          simp only [hlt, ↓reduceDIte, List.getElem_append_left (by omega : r < (encode6 op.toNat).length)]
          match r, hr with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
      | succ idx =>
          have hidx' : idx < rest.length := by simpa using hidx
          have hih := ih idx hidx'
          unfold encodeMicroProg readROTape at hih ⊢
          simp only [List.flatMap_cons, List.length_append, Int.natCast_nonneg, Int.toNat_natCast,
            true_and] at hih ⊢
          have h6 : (encode6 op.toNat).length = 6 := rfl
          have hlt' : 6 * idx + r < (rest.flatMap (fun o => encode6 o.toNat)).length := by
            have := encodeMicroProg_length rest; unfold encodeMicroProg at this; omega
          have hlt : 6 * (idx + 1) + r <
              (encode6 op.toNat).length + (rest.flatMap (fun o => encode6 o.toNat)).length := by
            omega
          have hge : ¬ 6 * (idx + 1) + r < (encode6 op.toNat).length := by omega
          simp only [hlt, hlt', ↓reduceDIte] at hih ⊢
          rw [List.getElem_append_right (by omega)]
          have hsub : 6 * (idx + 1) + r - (encode6 op.toNat).length = 6 * idx + r := by omega
          simpa [hsub] using hih

private theorem encode6_exact (c : ℕ) (hc : c < 64) :
    let b (k : ℕ) := if c.testBit k then 1 else 0
    let a1 := (2 * 0 + b 5) % 32
    let a2 := (2 * a1 + b 4) % 32
    let a3 := (2 * a2 + b 3) % 32
    let a4 := (2 * a3 + b 2) % 32
    let a5 := (2 * a4 + b 1) % 32
    2 * a5 + b 0 = c := by
  have hfin : ∀ n : Fin 64,
      let b (k : ℕ) := if n.val.testBit k then 1 else 0
      let a1 := (2 * 0 + b 5) % 32
      let a2 := (2 * a1 + b 4) % 32
      let a3 := (2 * a2 + b 3) % 32
      let a4 := (2 * a3 + b 2) % 32
      let a5 := (2 * a4 + b 1) % 32
      2 * a5 + b 0 = n.val := by decide
  exact hfin ⟨c, hc⟩

private def memToCfg (m : MicroMem) (advPos : ℤ) : SimCfg 3 MicroState Bool :=
  ⟨⟨m.rA, m.rB, 0, 0⟩, m.inHead, advPos, m.workTape, m.workHead⟩

private def stepN (x α : Word) : ℕ → SimCfg 3 MicroState Bool → SimCfg 3 MicroState Bool
  | 0, c => c
  | k + 1, c => microTM.step x α (stepN x α k c)

private theorem microTM_run_add (x α : Word) (a b : ℕ) :
    microTM.run x α (a + b) = stepN x α b (microTM.run x α a) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (microTM.step x α) ih

private theorem microTM_delta_exec (rA rB : Bool) (acc : Fin 32)
    (inSym advSym : Option Bool) (wSym : Fin 3 → Bool) (b : Bool) (hadv : advSym = some b) :
    let op := MicroOp.ofNat (2 * acc.val + if b then 1 else 0)
    let inBit := match inSym with | some v => v | none => false
    microTM.δ ⟨rA, rB, 5, acc⟩ inSym advSym wSym =
      (⟨microNextA rA rB inBit wSym op, microNextB rA rB inBit wSym op, 0, 0⟩,
        op.inDir, .R, microWriteSym rA wSym op, op.workDir) := by
  subst hadv; cases b <;> rfl

private theorem microTM_delta_decode (rA rB : Bool) (i : Fin 6) (hi : i.val < 5) (acc : Fin 32)
    (inSym advSym : Option Bool) (wSym : Fin 3 → Bool) :
    (microTM.δ ⟨rA, rB, i, acc⟩ inSym advSym wSym).2.1 = .S ∧
    (microTM.δ ⟨rA, rB, i, acc⟩ inSym advSym wSym).2.2.1 = .R ∧
    (microTM.δ ⟨rA, rB, i, acc⟩ inSym advSym wSym).2.2.2.2 = fun _ => .S := by
  simp [microTM, hi]

private theorem microTM_step_decode (x α : Word) (rA rB : Bool) (i : Fin 6) (hi : i.val < 5)
    (acc : Fin 32) (inH advH : ℤ) (wt : Fin 3 → ℤ → Bool) (wh : Fin 3 → ℤ) (b : Bool)
    (hadv : readROTape α advH = some b) :
    microTM.step x α ⟨⟨rA, rB, i, acc⟩, inH, advH, wt, wh⟩ =
      ⟨⟨rA, rB, ⟨i.val + 1, by omega⟩, ⟨(2 * acc.val + if b then 1 else 0) % 32,
          Nat.mod_lt _ (by omega)⟩⟩,
        inH, advH + 1, wt, wh⟩ := by
  have hb : (if some b = some true then 1 else 0) = (if b then 1 else 0) := by cases b <;> rfl
  simp only [SimTM.step, SimTM.scannedWork, microTM, hadv, hb, hi, ↓reduceDIte, Dir.toInt, add_zero]
  congr 1
  funext j pos; by_cases hp : pos = wh j <;> simp [hp]

private theorem microTM_step6 (x : Word) (ops : List MicroOp) (idx : ℕ) (hidx : idx < ops.length)
    (m : MicroMem) :
    let α := encodeMicroProg ops
    let c0 := memToCfg m ((6 * idx : ℕ) : ℤ)
    stepN x α 6 c0 = memToCfg (execMicroOp x ops[idx] m) ((6 * (idx + 1) : ℕ) : ℤ) ∧
    (∀ r < 6,
      let cr := stepN x α r c0
      let tr := microTM.δ cr.state (readROTape x cr.inHead) (readROTape α cr.advHead)
        (fun j => cr.workTape j (cr.workHead j))
      tr.2.1 = (microSchedule ops).inDir (6 * idx + r) ∧
      tr.2.2.1 = (microSchedule ops).advDir (6 * idx + r) ∧
      tr.2.2.2.2 = (microSchedule ops).workDir (6 * idx + r)) := by
  intro α c0
  have hr0 : readROTape α ((6 * idx : ℕ) : ℤ) = some (ops[idx].toNat.testBit 5) := by
    have := readROTape_encodeMicroProg ops idx 0 hidx (by omega)
    simpa only [Nat.add_zero, Nat.sub_zero] using this
  have hr1 : readROTape α (((6 * idx : ℕ) : ℤ) + 1) = some (ops[idx].toNat.testBit 4) := by
    have := readROTape_encodeMicroProg ops idx 1 hidx (by omega); push_cast at this ⊢; exact this
  have hr2 : readROTape α ((((6 * idx : ℕ) : ℤ) + 1) + 1) = some (ops[idx].toNat.testBit 3) := by
    have := readROTape_encodeMicroProg ops idx 2 hidx (by omega)
    simpa [show ((6 * idx + 2 : ℕ) : ℤ) = ((6 * idx : ℕ) : ℤ) + 1 + 1 by omega] using this
  have hr3 : readROTape α (((((6 * idx : ℕ) : ℤ) + 1) + 1) + 1) = some (ops[idx].toNat.testBit 2) := by
    have := readROTape_encodeMicroProg ops idx 3 hidx (by omega)
    simpa [show ((6 * idx + 3 : ℕ) : ℤ) = ((6 * idx : ℕ) : ℤ) + 1 + 1 + 1 by omega] using this
  have hr4 : readROTape α ((((((6 * idx : ℕ) : ℤ) + 1) + 1) + 1) + 1) =
      some (ops[idx].toNat.testBit 1) := by
    have := readROTape_encodeMicroProg ops idx 4 hidx (by omega)
    simpa [show ((6 * idx + 4 : ℕ) : ℤ) = ((6 * idx : ℕ) : ℤ) + 1 + 1 + 1 + 1 by omega] using this
  have hr5 : readROTape α (((((((6 * idx : ℕ) : ℤ) + 1) + 1) + 1) + 1) + 1) =
      some (ops[idx].toNat.testBit 0) := by
    have := readROTape_encodeMicroProg ops idx 5 hidx (by omega)
    simpa [show ((6 * idx + 5 : ℕ) : ℤ) = ((6 * idx : ℕ) : ℤ) + 1 + 1 + 1 + 1 + 1 by omega] using this
  have hcode := encode6_exact (ops[idx]).toNat (MicroOp.toNat_lt ops[idx])
  have hop := MicroOp.ofNat_toNat ops[idx]
  have hgetD : ops.getD idx .noop = ops[idx] := by simp [List.getD, hidx]
  set a1 : Fin 32 := ⟨(2 * (0 : Fin 32).val + if ops[idx].toNat.testBit 5 then 1 else 0) % 32,
    Nat.mod_lt _ (by omega)⟩
  set a2 : Fin 32 := ⟨(2 * a1.val + if ops[idx].toNat.testBit 4 then 1 else 0) % 32,
    Nat.mod_lt _ (by omega)⟩
  set a3 : Fin 32 := ⟨(2 * a2.val + if ops[idx].toNat.testBit 3 then 1 else 0) % 32,
    Nat.mod_lt _ (by omega)⟩
  set a4 : Fin 32 := ⟨(2 * a3.val + if ops[idx].toNat.testBit 2 then 1 else 0) % 32,
    Nat.mod_lt _ (by omega)⟩
  set a5 : Fin 32 := ⟨(2 * a4.val + if ops[idx].toNat.testBit 1 then 1 else 0) % 32,
    Nat.mod_lt _ (by omega)⟩
  have hc1 : stepN x α 1 c0 = ⟨⟨m.rA, m.rB, 1, a1⟩, m.inHead, ((6 * idx : ℕ) : ℤ) + 1,
      m.workTape, m.workHead⟩ :=
    microTM_step_decode x α m.rA m.rB 0 (by decide) 0 m.inHead ((6 * idx : ℕ) : ℤ)
      m.workTape m.workHead _ hr0
  have hc2 : stepN x α 2 c0 = ⟨⟨m.rA, m.rB, 2, a2⟩, m.inHead, (((6 * idx : ℕ) : ℤ) + 1) + 1,
      m.workTape, m.workHead⟩ := by
    change microTM.step x α (stepN x α 1 c0) = _; rw [hc1]
    exact microTM_step_decode x α m.rA m.rB 1 (by decide) a1 m.inHead _ m.workTape m.workHead _ hr1
  have hc3 : stepN x α 3 c0 = ⟨⟨m.rA, m.rB, 3, a3⟩, m.inHead, ((((6 * idx : ℕ) : ℤ) + 1) + 1) + 1,
      m.workTape, m.workHead⟩ := by
    change microTM.step x α (stepN x α 2 c0) = _; rw [hc2]
    exact microTM_step_decode x α m.rA m.rB 2 (by decide) a2 m.inHead _ m.workTape m.workHead _ hr2
  have hc4 : stepN x α 4 c0 = ⟨⟨m.rA, m.rB, 4, a4⟩, m.inHead,
      (((((6 * idx : ℕ) : ℤ) + 1) + 1) + 1) + 1, m.workTape, m.workHead⟩ := by
    change microTM.step x α (stepN x α 3 c0) = _; rw [hc3]
    exact microTM_step_decode x α m.rA m.rB 3 (by decide) a3 m.inHead _ m.workTape m.workHead _ hr3
  have hc5 : stepN x α 5 c0 = ⟨⟨m.rA, m.rB, 5, a5⟩, m.inHead,
      ((((((6 * idx : ℕ) : ℤ) + 1) + 1) + 1) + 1) + 1, m.workTape, m.workHead⟩ := by
    change microTM.step x α (stepN x α 4 c0) = _; rw [hc4]
    exact microTM_step_decode x α m.rA m.rB 4 (by decide) a4 m.inHead _ m.workTape m.workHead _ hr4
  have hcode' : 2 * a5.val + (if ops[idx].toNat.testBit 0 then 1 else 0) = ops[idx].toNat := hcode
  have hdelta5 := microTM_delta_exec m.rA m.rB a5 (readROTape x m.inHead)
    (readROTape α ((((((6 * idx : ℕ) : ℤ) + 1) + 1) + 1) + 1 + 1))
    (fun j => m.workTape j (m.workHead j)) _ hr5
  rw [hcode', hop] at hdelta5
  constructor
  · change microTM.step x α (stepN x α 5 c0) = _
    rw [hc5]
    unfold SimTM.step SimTM.scannedWork
    dsimp only
    rw [hdelta5]
    simp only [memToCfg, execMicroOp, Dir.toInt, SimCfg.mk.injEq]
    refine ⟨trivial, trivial, by omega, ?_, trivial⟩
    funext j pos; by_cases hp : pos = m.workHead j <;> simp [hp]
  · intro r hr
    match r, hr with
    | 0, _ =>
        have hd := microTM_delta_decode m.rA m.rB 0 (by decide) 0
          (readROTape x m.inHead) (readROTape α ((6 * idx : ℕ) : ℤ))
          (fun j => m.workTape j (m.workHead j))
        simpa [stepN, c0, memToCfg, microSchedule] using hd
    | 1, _ =>
        have hd := microTM_delta_decode m.rA m.rB 1 (by decide) a1
          (readROTape x m.inHead) (readROTape α (((6 * idx : ℕ) : ℤ) + 1))
          (fun j => m.workTape j (m.workHead j))
        simpa [hc1, microSchedule, show (6 * idx + 1) % 6 ≠ 5 by omega] using hd
    | 2, _ =>
        have hd := microTM_delta_decode m.rA m.rB 2 (by decide) a2
          (readROTape x m.inHead) (readROTape α ((((6 * idx : ℕ) : ℤ) + 1) + 1))
          (fun j => m.workTape j (m.workHead j))
        simpa [hc2, microSchedule, show (6 * idx + 2) % 6 ≠ 5 by omega] using hd
    | 3, _ =>
        have hd := microTM_delta_decode m.rA m.rB 3 (by decide) a3
          (readROTape x m.inHead) (readROTape α (((((6 * idx : ℕ) : ℤ) + 1) + 1) + 1))
          (fun j => m.workTape j (m.workHead j))
        simpa [hc3, microSchedule, show (6 * idx + 3) % 6 ≠ 5 by omega] using hd
    | 4, _ =>
        have hd := microTM_delta_decode m.rA m.rB 4 (by decide) a4
          (readROTape x m.inHead) (readROTape α ((((((6 * idx : ℕ) : ℤ) + 1) + 1) + 1) + 1))
          (fun j => m.workTape j (m.workHead j))
        simpa [hc4, microSchedule, show (6 * idx + 4) % 6 ≠ 5 by omega] using hd
    | 5, _ =>
        dsimp only
        rw [hc5, hdelta5]
        simp only [microSchedule, show (6 * idx + 5) % 6 = 5 by omega, ↓reduceIte,
          show (6 * idx + 5) / 6 = idx by omega, hgetD, and_self]

private theorem countDirReversalsAux_padS6 (last : Option Bool) (ds : List Dir) :
    countDirReversalsAux last (ds.flatMap (fun d => [.S, .S, .S, .S, .S, d])) =
      countDirReversalsAux last ds := by
  induction ds generalizing last with
  | nil => rfl
  | cons d rest ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, countDirReversalsAux]
      cases d with
      | S => exact ih last
      | R => cases last with | none => exact ih (some true) | some b => cases b <;> simp [countDirReversalsAux, ih]
      | L => cases last with | none => exact ih (some false) | some b => cases b <;> simp [countDirReversalsAux, ih]

private theorem range_map_microSchedule_eq (ops : List MicroOp) (f : MicroOp → Dir) :
    (List.range (6 * ops.length)).map
      (fun t => if t % 6 = 5 then f (ops.getD (t / 6) .noop) else .S) =
    (ops.map f).flatMap (fun d => [.S, .S, .S, .S, .S, d]) := by
  apply List.ext_getElem
  · have hlen := list_flatMap_length_const (ops.map f) (fun d => [.S, .S, .S, .S, .S, d]) 6
      (fun _ _ => rfl)
    simp only [List.length_map, List.length_range] at hlen ⊢
    omega
  · intro t ht1 ht2
    simp only [List.getElem_map, List.getElem_range]
    have ht : t < 6 * ops.length := by simpa using ht1
    have hq : t / 6 < ops.length := by omega
    have hrec : ∀ (l : List Dir) (i : ℕ) (hi : i < (l.flatMap (fun d => [.S, .S, .S, .S, .S, d])).length),
        (l.flatMap (fun d => [.S, .S, .S, .S, .S, d]))[i] =
          if i % 6 = 5 then l[i / 6]'(by
            have := list_flatMap_length_const l (fun d => [.S, .S, .S, .S, .S, d]) 6 (fun _ _ => rfl)
            omega) else .S := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons d rest ih =>
          intro i hi
          have h6len : ([.S, .S, .S, .S, .S, d] : List Dir).length = 6 := rfl
          by_cases h6 : i < 6
          · simp only [List.flatMap_cons]
            rw [List.getElem_append_left (by omega : i < ([.S, .S, .S, .S, .S, d] : List Dir).length)]
            match i, h6 with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
          · simp only [List.flatMap_cons]
            rw [List.getElem_append_right (by omega : ([.S, .S, .S, .S, .S, d] : List Dir).length ≤ i)]
            simp only [h6len]
            have hsub : (i - 6) % 6 = i % 6 := by omega
            have hdiv : (i - 6) / 6 + 1 = i / 6 := by omega
            rw [ih (i - 6) (by simp only [List.flatMap_cons, List.length_append] at hi; omega)]
            simp only [hsub]
            split_ifs
            · have hq0 : i / 6 = (i - 6) / 6 + 1 := by omega
              simp [hq0]
            · rfl
    rw [hrec (ops.map f) t ht2]
    split_ifs <;> simp [List.getD, hq]

/-- **Master `microTM` Program Bridge Theorem:** Executing `ops` on `microTM` with advice
`encodeMicroProg ops` for `T = 6 * ops.length` steps computes `(execMicroProg x ops initMicroMem).rA`
obliviously along `microSchedule ops`, with exact total reversals `microProgReversals ops` and
work space bounded whenever `MicroSpaceBound S initMicroMem ops` holds. -/
theorem microTM_run_program (n : ℕ) (ops : List MicroOp) :
    let α := encodeMicroProg ops
    let T := 6 * ops.length
    let sched := microSchedule ops
    microTM.FollowsSchedule n α T sched ∧
    sched.totalReversals T = microProgReversals ops ∧
    (∀ x : Word,
      microTM.run x α T = memToCfg (execMicroProg x ops initMicroMem) (T : ℤ) ∧
      microTM.accepts x α T = (execMicroProg x ops initMicroMem).rA) ∧
    (∀ S : ℕ, MicroSpaceBound S initMicroMem ops → sched.SpaceBounded T S) := by
  intro α T sched
  have hprefix : ∀ (x : Word) (q : ℕ), q ≤ ops.length →
      microTM.run x α (6 * q) = memToCfg (execMicroProg x (ops.take q) initMicroMem) ((6 * q : ℕ) : ℤ) ∧
      ∀ t < 6 * q,
        let cfg := microTM.run x α t
        let tr := microTM.δ cfg.state (readROTape x cfg.inHead) (readROTape α cfg.advHead)
          (fun j => cfg.workTape j (cfg.workHead j))
        tr.2.1 = sched.inDir t ∧ tr.2.2.1 = sched.advDir t ∧ tr.2.2.2.2 = sched.workDir t := by
    intro x q
    induction q with
    | zero =>
        intro _
        exact ⟨rfl, fun t ht => by omega⟩
    | succ q ih =>
        intro hq
        obtain ⟨hrun, hfol⟩ := ih (by omega)
        have hqlt : q < ops.length := by omega
        obtain ⟨hstep6, hfol6⟩ := microTM_step6 x ops q hqlt (execMicroProg x (ops.take q) initMicroMem)
        have htake : ops.take (q + 1) = ops.take q ++ [ops[q]] := List.take_succ_eq_append_getElem hqlt
        have h6 : microTM.run x α (6 * (q + 1)) =
            memToCfg (execMicroProg x (ops.take (q + 1)) initMicroMem) ((6 * (q + 1) : ℕ) : ℤ) := by
          rw [htake, execMicroProg_append, execMicroProg_cons, execMicroProg_nil,
            show 6 * (q + 1) = 6 * q + 6 by omega, microTM_run_add, hrun]
          exact hstep6
        refine ⟨h6, fun t ht => ?_⟩
        by_cases hlt : t < 6 * q
        · exact hfol t hlt
        · have hr : t - 6 * q < 6 := by omega
          rw [show t = 6 * q + (t - 6 * q) by omega]
          dsimp only
          rw [microTM_run_add, hrun]
          exact hfol6 (t - 6 * q) hr
  have hfol_any : ∀ m : ℕ, microTM.FollowsSchedule m α T sched := by
    intro m x _ t ht
    have h := (hprefix x ops.length le_rfl).2 t ht
    exact ⟨h.1, h.2.1, fun j => congrFun h.2.2 j⟩
  refine ⟨hfol_any n, ?_, ?_, ?_⟩
  · unfold ObliviousSchedule.totalReversals microProgReversals
    have hadv : countDirReversals ((List.range T).map sched.advDir) = 0 :=
      countDirReversalsAux_nonNeg _ (by intro d hd; simp [sched, microSchedule] at hd; exact Or.inr hd.2)
        none (Or.inl rfl)
    have hin : countDirReversals ((List.range T).map sched.inDir) =
        countDirReversals (ops.map MicroOp.inDir) := by
      unfold countDirReversals
      dsimp only [sched, T, microSchedule]
      rw [range_map_microSchedule_eq ops MicroOp.inDir, countDirReversalsAux_padS6]
    have hwk : ∀ j : Fin 3, countDirReversals ((List.range T).map (fun t => sched.workDir t j)) =
        countDirReversals (ops.map (fun op => op.workDir j)) := by
      intro j; unfold countDirReversals
      dsimp only [sched, T, microSchedule]
      rw [range_map_microSchedule_eq ops (fun op => op.workDir j), countDirReversalsAux_padS6]
    simp [hadv, hin, hwk]
  · intro x
    have h := (hprefix x ops.length le_rfl).1
    simp only [List.take_length] at h
    exact ⟨h, by rw [SimTM.accepts, h]; rfl⟩
  · intro S hsb t ht j
    have hwh_eq : ∀ q ≤ ops.length,
        sched.workPos (6 * q) j = (execMicroProg [] (ops.take q) initMicroMem).workHead j := by
      intro q hq
      have hpos := (SimTM.followsSchedule_positions microTM 0 α T sched
        (hfol_any 0) [] rfl (6 * q) (by omega)).2.2 j
      have hrun := (hprefix [] q hq).1
      rw [hrun] at hpos
      exact hpos.symm
    have hsub_pos : sched.workPos t j = sched.workPos (6 * (t / 6)) j := by
      have hq : 6 * (t / 6) ≤ t := by omega
      have hr : t - 6 * (t / 6) < 6 := by omega
      have hstepS : ∀ u, 6 * (t / 6) ≤ u → u < t → sched.workDir u j = .S := by
        intro u hu1 hu2
        simp [sched, microSchedule, show u % 6 ≠ 5 by omega]
      have hle1 := ObliviousSchedule.posOf_mono_nonNeg (fun u => sched.workDir u j)
        (6 * (t / 6)) t (fun u h1 h2 => Or.inl (hstepS u h1 h2)) (6 * (t / 6)) t le_rfl hq le_rfl
      have hle2 := ObliviousSchedule.posOf_mono_nonPos (fun u => sched.workDir u j)
        (6 * (t / 6)) t (fun u h1 h2 => Or.inl (hstepS u h1 h2)) (6 * (t / 6)) t le_rfl hq le_rfl
      exact le_antisymm hle2 hle1
    rw [hsub_pos, hwh_eq (t / 6) (by omega)]
    have hsb_take : ∀ (l : List MicroOp) (m : MicroMem) (q : ℕ), q ≤ l.length →
        MicroSpaceBound S m l →
        ∀ j : Fin 3, 0 ≤ (execMicroProg [] (l.take q) m).workHead j ∧
          (execMicroProg [] (l.take q) m).workHead j < S := by
      intro l; induction l with
      | nil =>
          intro m q hq hm j
          simp only [List.length_nil, Nat.le_zero] at hq
          subst hq; exact hm j
      | cons op rest ih =>
          intro m q hq hm j
          cases q with
          | zero => exact hm.1 j
          | succ q => exact ih (execMicroOp [] op m) q (by simpa using hq) hm.2 j
    exact hsb_take ops initMicroMem (t / 6) (by omega) hsb j

/-! ### Reusable `MicroOp` Combinators (Head Moves, Tape Copies, Space/Reversal Bounds) -/

/-- Move the read-only input head `k` cells in direction `d`. -/
def moveInN (d : Dir) (k : ℕ) : List MicroOp := List.replicate k (.moveIn d)

/-- Move work head `j` by `k` cells in direction `d`. -/
def moveWorkN (j : Fin 3) (d : Dir) (k : ℕ) : List MicroOp := List.replicate k (.moveWork j d)

/-- Exact effect of `moveInN d k` on `MicroMem`. -/
theorem execMicroProg_moveInN (x : Word) (d : Dir) (k : ℕ) (m : MicroMem) :
    execMicroProg x (moveInN d k) m =
      ⟨m.rA, m.rB, m.inHead + (k : ℤ) * d.toInt, m.workHead, m.workTape⟩ := by
  induction k generalizing m with
  | zero => simp [moveInN]
  | succ k ih =>
      have hstep : moveInN d (k + 1) = .moveIn d :: moveInN d k := rfl
      rw [hstep, execMicroProg_cons, ih]
      simp only [execMicroOp, microNextA, microNextB, microWriteSym, MicroOp.inDir, MicroOp.workDir,
        Dir.toInt, add_zero]
      congr 1
      · push_cast; ring
      · funext j pos; by_cases hp : pos = m.workHead j <;> simp [hp]

/-- Exact effect of `moveWorkN j d k` on `MicroMem`. -/
theorem execMicroProg_moveWorkN (x : Word) (j : Fin 3) (d : Dir) (k : ℕ) (m : MicroMem) :
    execMicroProg x (moveWorkN j d k) m =
      ⟨m.rA, m.rB, m.inHead,
        fun i => if i = j then m.workHead j + (k : ℤ) * d.toInt else m.workHead i, m.workTape⟩ := by
  induction k generalizing m with
  | zero =>
      simp only [moveWorkN, List.replicate_zero, execMicroProg_nil, Nat.cast_zero, zero_mul, add_zero]
      cases m; simp only [MicroMem.mk.injEq, true_and, and_true]
      funext i; by_cases hi : i = j <;> simp [hi]
  | succ k ih =>
      have hstep : moveWorkN j d (k + 1) = .moveWork j d :: moveWorkN j d k := rfl
      rw [hstep, execMicroProg_cons, ih]
      simp only [execMicroOp, microNextA, microNextB, microWriteSym, MicroOp.inDir, MicroOp.workDir,
        Dir.toInt, add_zero]
      congr 1
      · funext i
        by_cases hi : i = j
        · subst hi; simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
        · simp [hi]
      · funext i pos; by_cases hp : pos = m.workHead i <;> simp [hp]

/-- `moveInN` preserves `MicroSpaceBound` without moving any work head. -/
theorem microSpaceBound_moveInN (S : ℕ) (d : Dir) (k : ℕ) (m : MicroMem)
    (hm : ∀ j : Fin 3, 0 ≤ m.workHead j ∧ m.workHead j < S) :
    MicroSpaceBound S m (moveInN d k) := by
  induction k generalizing m with
  | zero => exact hm
  | succ k ih =>
      refine ⟨hm, ih (execMicroOp [] (.moveIn d) m) fun j => ?_⟩
      simpa [execMicroOp, MicroOp.workDir, Dir.toInt] using hm j

/-- `moveWorkN j .R k` stays within `[0, S)` whenever `m.workHead j + k < S`. -/
theorem microSpaceBound_moveWorkN_R (S : ℕ) (j : Fin 3) (k : ℕ) (m : MicroMem)
    (hm : ∀ i : Fin 3, 0 ≤ m.workHead i ∧ m.workHead i < S)
    (hk : m.workHead j + (k : ℤ) < S) :
    MicroSpaceBound S m (moveWorkN j .R k) := by
  induction k generalizing m with
  | zero => exact hm
  | succ k ih =>
      refine ⟨hm, ih (execMicroOp [] (.moveWork j .R) m) (fun i => ?_) ?_⟩
      · by_cases hi : i = j
        · subst hi; have := hm i; simp only [execMicroOp, MicroOp.workDir, ↓reduceIte, Dir.toInt]; omega
        · simp only [execMicroOp, MicroOp.workDir, hi, ↓reduceIte, Dir.toInt, add_zero]; exact hm i
      · simp only [execMicroOp, MicroOp.workDir, ↓reduceIte, Dir.toInt]; push_cast at hk ⊢; omega

/-- `moveWorkN j .L k` stays within `[0, S)` whenever `k ≤ m.workHead j`. -/
theorem microSpaceBound_moveWorkN_L (S : ℕ) (j : Fin 3) (k : ℕ) (m : MicroMem)
    (hm : ∀ i : Fin 3, 0 ≤ m.workHead i ∧ m.workHead i < S)
    (hk : (k : ℤ) ≤ m.workHead j) :
    MicroSpaceBound S m (moveWorkN j .L k) := by
  induction k generalizing m with
  | zero => exact hm
  | succ k ih =>
      refine ⟨hm, ih (execMicroOp [] (.moveWork j .L) m) (fun i => ?_) ?_⟩
      · by_cases hi : i = j
        · subst hi; have := hm i; simp only [execMicroOp, MicroOp.workDir, ↓reduceIte, Dir.toInt]; omega
        · simp only [execMicroOp, MicroOp.workDir, hi, ↓reduceIte, Dir.toInt, add_zero]; exact hm i
      · simp only [execMicroOp, MicroOp.workDir, ↓reduceIte, Dir.toInt]; push_cast at hk ⊢; omega

/-- Copy `len` consecutive cells rightward from work tape `src` to work tape `dst` (`src ≠ dst`). -/
def copyWorkR (src dst : Fin 3) (len : ℕ) : List MicroOp :=
  (List.replicate len [.loadWorkA src, .storeWorkA dst, .moveWork src .R, .moveWork dst .R]).flatten

/-- Exact effect of `copyWorkR src dst len` when `src ≠ dst`. -/
theorem execMicroProg_copyWorkR (x : Word) (src dst : Fin 3) (hne : src ≠ dst)
    (len : ℕ) (m : MicroMem) :
    let out := execMicroProg x (copyWorkR src dst len) m
    out.inHead = m.inHead ∧
    (∀ j : Fin 3, out.workHead j =
      if j = src ∨ j = dst then m.workHead j + (len : ℤ) else m.workHead j) ∧
    (∀ j pos, out.workTape j pos =
      if j = dst ∧ m.workHead dst ≤ pos ∧ pos < m.workHead dst + (len : ℤ) then
        m.workTape src (m.workHead src + (pos - m.workHead dst))
      else m.workTape j pos) := by
  induction len generalizing m with
  | zero =>
      refine ⟨rfl, fun j => by split_ifs <;> simp [copyWorkR], fun j pos => ?_⟩
      simp [copyWorkR]
  | succ len ih =>
      have hstep_eq : copyWorkR src dst (len + 1) =
          [.loadWorkA src, .storeWorkA dst, .moveWork src .R, .moveWork dst .R] ++
            copyWorkR src dst len := by
        simp [copyWorkR, List.replicate_succ]
      rw [hstep_eq, execMicroProg_append]
      set m1 := execMicroProg x [.loadWorkA src, .storeWorkA dst, .moveWork src .R, .moveWork dst .R] m
      have hm1_in : m1.inHead = m.inHead := by simp [m1, execMicroOp, MicroOp.inDir, Dir.toInt]
      have hm1_wh : ∀ j : Fin 3, m1.workHead j =
          if j = src ∨ j = dst then m.workHead j + 1 else m.workHead j := by
        intro j
        by_cases hs : j = src
        · subst hs; simp [m1, execMicroOp, MicroOp.workDir, hne, Dir.toInt]
        · by_cases hd : j = dst
          · subst hd; simp [m1, execMicroOp, MicroOp.workDir, hs, Dir.toInt]
          · simp [m1, execMicroOp, MicroOp.workDir, hs, hd, Dir.toInt]
      have hm1_tp : ∀ j pos, m1.workTape j pos =
          if j = dst ∧ pos = m.workHead dst then m.workTape src (m.workHead src)
          else m.workTape j pos := by
        intro j pos
        simp only [m1, execMicroProg_cons, execMicroProg_nil, execMicroOp_workTape_moveWork,
          execMicroOp_workTape_storeWorkA, execMicroOp_workTape_loadWorkA]
        simp only [execMicroOp, microNextA, MicroOp.workDir, Dir.toInt, add_zero]
      obtain ⟨h_in, h_wh, h_tp⟩ := ih m1
      refine ⟨h_in.trans hm1_in, fun j => ?_, fun j pos => ?_⟩
      · rw [h_wh j, hm1_wh j]
        split_ifs
        · push_cast; ring
        · rfl
      · rw [h_tp j pos, hm1_wh dst, hm1_wh src]
        simp only [or_true, true_or, ↓reduceIte]
        by_cases hj : j = dst
        · subst hj
          by_cases hpos : pos = m.workHead j
          · subst hpos
            have h1 : ¬ (m.workHead j + 1 ≤ m.workHead j ∧
                m.workHead j < m.workHead j + 1 + (len : ℤ)) := by omega
            have h2 : m.workHead j ≤ m.workHead j ∧
                m.workHead j < m.workHead j + ((len + 1 : ℕ) : ℤ) := by omega
            simp only [h1, h2, true_and, ↓reduceIte, hm1_tp j (m.workHead j), sub_self, add_zero]
          · by_cases hrange : m.workHead j + 1 ≤ pos ∧ pos < m.workHead j + 1 + (len : ℤ)
            · have h2 : m.workHead j ≤ pos ∧ pos < m.workHead j + ((len + 1 : ℕ) : ℤ) := by omega
              simp only [hrange, h2, true_and, ↓reduceIte, hm1_tp src _, hne, false_and]
              congr 1; omega
            · have h2 : ¬ (m.workHead j ≤ pos ∧ pos < m.workHead j + ((len + 1 : ℕ) : ℤ)) := by
                omega
              simp only [hrange, h2, ↓reduceIte, hm1_tp j pos, hpos, and_false]
        · simp only [hj, false_and, ↓reduceIte, hm1_tp j pos]

/-- `copyWorkR` stays within work space `S` whenever both heads have room for `len` right steps. -/
theorem microSpaceBound_copyWorkR (S : ℕ) (src dst : Fin 3) (hne : src ≠ dst)
    (len : ℕ) (m : MicroMem)
    (hm : ∀ j : Fin 3, 0 ≤ m.workHead j ∧ m.workHead j < S)
    (hs : m.workHead src + (len : ℤ) < S) (hd : m.workHead dst + (len : ℤ) < S) :
    MicroSpaceBound S m (copyWorkR src dst len) := by
  induction len generalizing m with
  | zero => exact hm
  | succ len ih =>
      have hstep_eq : copyWorkR src dst (len + 1) =
          [.loadWorkA src, .storeWorkA dst, .moveWork src .R, .moveWork dst .R] ++
            copyWorkR src dst len := by
        simp [copyWorkR, List.replicate_succ]
      rw [hstep_eq]
      refine microSpaceBound_append S [] m
        [.loadWorkA src, .storeWorkA dst, .moveWork src .R, .moveWork dst .R] _ ?_ ?_
      · refine ⟨hm, fun j => by simpa [execMicroOp, MicroOp.workDir, Dir.toInt] using hm j,
          fun j => by simpa [execMicroOp, MicroOp.workDir, Dir.toInt] using hm j,
          fun j => ?_, fun j => ?_⟩
        · by_cases hj : j = src
          · subst hj; have := hm j; simp only [execMicroOp, MicroOp.workDir, ↓reduceIte, Dir.toInt]; omega
          · simp only [execMicroOp, MicroOp.workDir, hj, ↓reduceIte, Dir.toInt, add_zero]; exact hm j
        · by_cases hj : j = src
          · subst hj; have := hm j; simp only [execMicroOp, MicroOp.workDir, hne, ↓reduceIte, Dir.toInt]; omega
          · by_cases hjd : j = dst
            · subst hjd; have := hm j
              simp only [execMicroOp, MicroOp.workDir, hj, ↓reduceIte, Dir.toInt, add_zero]; omega
            · simp only [execMicroOp, MicroOp.workDir, hj, hjd, ↓reduceIte, Dir.toInt, add_zero]; exact hm j
      · apply ih
        · intro j
          by_cases hj : j = src
          · subst hj; have := hm j; simp [execMicroOp, MicroOp.workDir, hne, Dir.toInt]; omega
          · by_cases hjd : j = dst
            · subst hjd; have := hm j; simp [execMicroOp, MicroOp.workDir, hj, Dir.toInt]; omega
            · simp [execMicroOp, MicroOp.workDir, hj, hjd, Dir.toInt]; exact hm j
        · simp [execMicroOp, MicroOp.workDir, hne, Dir.toInt]; push_cast at hs ⊢; omega
        · simp [execMicroOp, MicroOp.workDir, hne.symm, Dir.toInt]; push_cast at hd ⊢; omega


end PNP.Pipp79
