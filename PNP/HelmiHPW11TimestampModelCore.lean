/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ChenWei16RegisterModelCore
import PNP.IRT22AnonElectionModelCore
import PNP.EGWZ19SignalDetectionCore
import PNP.AspnesHT18AbortableLockCore

/-!
# Asynchronous Timestamp Model Core, Inline `Lemma 2.1`, and ABA-Free `scan` (Helmi–Higham–Pacheco–Woelfel, 2011/2014)

Foundational pure-`ℕ` shared-memory model, arithmetic bounds, covering/block-write machinery,
inline covering lemma (`Lemma 2.1` of Ellen–Fatourou–Ruppert 2008), and inline ABA-free
double-collect `scan` linearizability and wait-freedom for:
- Maryam Helmi, Lisa Higham, Eduardo Pacheco, and Philipp Woelfel,
  *The Space Complexity of Long-lived and One-Shot Timestamp Implementations*,
  PODC 2011 (`doi:10.1145/1993806.1993826`), *Journal of the ACM* 2014
  (`doi:10.1145/2559904`), full manuscript `arXiv:1103.5794v2`.

## Contents

1. **Pure-`ℕ` Space Arithmetic & Exact Separation Thresholds (`ceilTwoSqrt`, `tri`):**
   - Exact natural-number ceiling `⌈2√M⌉` (`ceilTwoSqrt M`), triangular numbers `tri k = k(k-1)/2`,
     long-lived lower-bound comparison `n / 6 ≤ ceilDiv (n / 2) 3`, and the exact universal
     one-shot vs. long-lived space separation thresholds `n ≥ 158` (for `⌈⌊n/2⌋ / 3⌉`) and
     `n ≥ 162` (for `⌊n/6⌋`), together with explicit boundary refutations on `n ∈ {157..161}`.
2. **Non-Deterministic Asynchronous MWMR Shared-Memory Model (`TimestampSys`, `Config`, `exec`):**
   - `n` processes (`Fin n`), `m` atomic MWMR registers (`Fin m`) executed via
     `PNP.ChenWei16RegisterModelCore.baseAtomicStep` and `PNP.IRT22AnonElectionModelCore.applyRW`,
     step-level projection to `PNP.AspnesHT18AbortableLockCore.SharedStep` and `allocateOnUseSpace`,
     and schedule-decomposition bridge to `PNP.EGWZ19SignalDetectionCore.exists_last_mem_split`.
   - Unified long-lived and one-shot unbounded non-static timestamp specifications (`TimestampSpec`)
     with real-time happens-before order via `PNP.ChenWei16RegisterModelCore.ExecInterval.precedes`
     and non-deterministic solo-termination.
3. **Indistinguishability, Covering Assignments, and Block-Writes (`Indist`, `IsBlockWrite`):**
   - Explicit covering witnesses and `π_B` block-write obliteration lemmas, including literal
     configuration equality after three consecutive block-writes in either order of `B₀, B₁`
     followed by `B₂`.
4. **Inline `Lemma 2.1` (`lemma_2_1_covering_write_outside`):**
   - Self-contained proof of Ellen–Fatourou–Ruppert's covering lemma for arbitrary non-static
     non-deterministic solo-terminating timestamp objects (both long-lived and one-shot).
5. **Inline ABA-Free Double-Collect `scan` (`doubleCollect_linearizable`, `doubleCollect_terminates`):**
   - Self-contained linearizability at the boundary between two identical consecutive collects
     under ABA-free write histories, and finite-write wait-freedom (`≤ W + 2` collects under
     `≤ W` total writes).
-/

set_option autoImplicit false

namespace PNP.HelmiHPW11TimestampModelCore

open PNP.ChenWei16RegisterModelCore
open PNP.IRT22AnonElectionModelCore
open PNP.EGWZ19SignalDetectionCore
open PNP.AspnesHT18AbortableLockCore

/-! ## Section 1: Pure-`ℕ` Space Arithmetic and Exact Separation Thresholds -/

/-- Exact natural-number ceiling `⌈2√M⌉ = ⌈√(4M)⌉`, returning `0` for `M = 0` and
`Nat.sqrt (4 * M - 1) + 1` for `M ≥ 1`. -/
def ceilTwoSqrt (M : ℕ) : ℕ :=
  if M = 0 then 0 else Nat.sqrt (4 * M - 1) + 1

/-- `ceilTwoSqrt 0 = 0`. -/
@[simp]
theorem ceilTwoSqrt_zero : ceilTwoSqrt 0 = 0 := rfl

/-- Exact characterization `ceilTwoSqrt M ≤ k ↔ 4 * M ≤ k * k` for every `M, k : ℕ`. -/
theorem ceilTwoSqrt_le_iff (M k : ℕ) : ceilTwoSqrt M ≤ k ↔ 4 * M ≤ k * k := by
  unfold ceilTwoSqrt
  by_cases hM : M = 0
  · subst hM
    simp
  · simp only [hM, ↓reduceIte]
    have hpos : 1 ≤ 4 * M := by omega
    constructor
    · intro hle
      have hlt : Nat.sqrt (4 * M - 1) < k := by omega
      have hsq : 4 * M - 1 < k * k := by
        have hlt_sq := Nat.lt_succ_sqrt (4 * M - 1)
        simp only [Nat.succ_eq_add_one] at hlt_sq
        have hsucc : Nat.sqrt (4 * M - 1) + 1 ≤ k := hlt
        have hmul : (Nat.sqrt (4 * M - 1) + 1) * (Nat.sqrt (4 * M - 1) + 1) ≤ k * k :=
          Nat.mul_le_mul hsucc hsucc
        omega
      omega
    · intro hsq
      have hle_sq : Nat.sqrt (4 * M - 1) * Nat.sqrt (4 * M - 1) ≤ 4 * M - 1 :=
        Nat.sqrt_le (4 * M - 1)
      have hlt_sq : Nat.sqrt (4 * M - 1) * Nat.sqrt (4 * M - 1) < k * k := by omega
      by_contra hnot
      have hge : k ≤ Nat.sqrt (4 * M - 1) := by omega
      have hmul : k * k ≤ Nat.sqrt (4 * M - 1) * Nat.sqrt (4 * M - 1) :=
        Nat.mul_le_mul hge hge
      omega

/-- Fundamental square bound: `4 * M ≤ (ceilTwoSqrt M) ^ 2` for every `M : ℕ`. -/
theorem four_mul_le_ceilTwoSqrt_sq (M : ℕ) : 4 * M ≤ (ceilTwoSqrt M) ^ 2 := by
  have h := (ceilTwoSqrt_le_iff M (ceilTwoSqrt M)).1 le_rfl
  simpa [sq] using h

/-- Strict upper-bound bridge for Lemma 6.5: if `Φ ^ 2 < 4 * M` and `1 ≤ M`, then
`Φ + 1 ≤ ceilTwoSqrt M`. -/
theorem succ_le_ceilTwoSqrt_of_sq_lt {Φ M : ℕ} (hM : 1 ≤ M) (hsq : Φ * Φ < 4 * M) :
    Φ + 1 ≤ ceilTwoSqrt M := by
  unfold ceilTwoSqrt
  have hne : M ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hle : Φ * Φ ≤ 4 * M - 1 := by omega
  have hsqrt : Φ ≤ Nat.sqrt (4 * M - 1) := (Nat.le_sqrt).2 hle
  omega

/-- Strict positivity: `2 ≤ ceilTwoSqrt M` whenever `1 ≤ M`. -/
theorem two_le_ceilTwoSqrt {M : ℕ} (hM : 1 ≤ M) : 2 ≤ ceilTwoSqrt M := by
  have hsq : 1 * 1 < 4 * M := by omega
  exact succ_le_ceilTwoSqrt_of_sq_lt hM hsq

/-- Exact ceiling square root `⌈√M⌉` in pure `ℕ`. -/
def ceilSqrt (M : ℕ) : ℕ :=
  if M = 0 then 0 else Nat.sqrt (M - 1) + 1

/-- `ceilTwoSqrt M ≤ 2 * ceilSqrt M` for every `M : ℕ`, connecting the Abstract / Lemma 6.5
bound `⌈2√M⌉` to Theorem 1.3's `2⌈√M⌉`. -/
theorem ceilTwoSqrt_le_two_mul_ceilSqrt (M : ℕ) : ceilTwoSqrt M ≤ 2 * ceilSqrt M := by
  rw [ceilTwoSqrt_le_iff]
  unfold ceilSqrt
  by_cases hM : M = 0
  · subst hM; simp
  · simp only [hM, ↓reduceIte]
    have hlt := Nat.lt_succ_sqrt (M - 1)
    simp only [Nat.succ_eq_add_one] at hlt
    have hMle : M ≤ (Nat.sqrt (M - 1) + 1) * (Nat.sqrt (M - 1) + 1) := by omega
    nlinarith

/-- Exact value characterization for `ceilTwoSqrt`: if `1 ≤ k`, `(k - 1)^2 < 4 * M`, and
`4 * M ≤ k^2`, then `ceilTwoSqrt M = k`. -/
theorem ceilTwoSqrt_eq_of_bounds {M k : ℕ} (hk : 1 ≤ k)
    (hlo : (k - 1) * (k - 1) < 4 * M) (hhi : 4 * M ≤ k * k) :
    ceilTwoSqrt M = k := by
  have hle : ceilTwoSqrt M ≤ k := (ceilTwoSqrt_le_iff M k).2 hhi
  have hnot : ¬ ceilTwoSqrt M ≤ k - 1 := by
    rw [ceilTwoSqrt_le_iff]
    omega
  omega

/-- Triangular number `tri k = k * (k - 1) / 2 = ∑_{i=0}^{k-1} i`. -/
def tri (k : ℕ) : ℕ :=
  k * (k - 1) / 2

/-- `tri 0 = 0`. -/
@[simp]
theorem tri_zero : tri 0 = 0 := rfl

/-- `tri 1 = 0`. -/
@[simp]
theorem tri_one : tri 1 = 0 := rfl

/-- Exact doubled identity `2 * tri k = k * (k - 1)`. -/
theorem two_mul_tri (k : ℕ) : 2 * tri k = k * (k - 1) := by
  unfold tri
  have heven : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t - 1), by ring⟩
    · refine ⟨(2 * t + 1) * t, ?_⟩
      have hsub : 2 * t + 1 - 1 = 2 * t := by omega
      rw [hsub]
      ring
  exact Nat.mul_div_cancel' heven

/-- Step recurrence `tri (k + 1) = tri k + k`. -/
theorem tri_succ (k : ℕ) : tri (k + 1) = tri k + k := by
  have h1 := two_mul_tri (k + 1)
  have h2 := two_mul_tri k
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub] at h1
  cases k with
  | zero => simp [tri]
  | succ m =>
    have hsub2 : m + 1 - 1 = m := by omega
    rw [hsub2] at h2
    linarith

/-- Monotonicity of `tri`. -/
theorem tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  have h1 := two_mul_tri a
  have h2 := two_mul_tri b
  have hmul : a * (a - 1) ≤ b * (b - 1) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  omega

/-- Pure-`ℕ` triangle difference identity: for `a ≤ b`, `tri (b + 1) - tri a = (tri b - tri a) + b`. -/
theorem tri_sub_add_of_le {a b : ℕ} (h : a ≤ b) :
    tri (b + 1) - tri a = (tri b - tri a) + b := by
  have hmono := tri_mono h
  rw [tri_succ]
  omega

/-- Sharp Section 4 guard: for all `n ≥ 3`, letting `m = Nat.sqrt (2 * n)`, we have
`tri m < n - 1`. -/
theorem tri_sqrt_two_mul_lt {n : ℕ} (hn : 3 ≤ n) :
    tri (Nat.sqrt (2 * n)) < n - 1 := by
  set m := Nat.sqrt (2 * n)
  have hm_sq : m * m ≤ 2 * n := Nat.sqrt_le (2 * n)
  have hm_ge2 : 2 ≤ m := (Nat.le_sqrt).2 (by omega)
  have h2tri := two_mul_tri m
  by_cases hm2 : m = 2
  · rw [hm2] at h2tri ⊢
    omega
  · have hm3 : 3 ≤ m := by omega
    have hmul : m * (m - 1) + m = m * m := by
      cases m with
      | zero => omega
      | succ k =>
        have : k + 1 - 1 = k := by omega
        rw [this]
        ring
    omega

/-- Sharpness witness for the `n ≥ 3` guard in Section 4: at `n = 2`,
`tri (Nat.sqrt (2 * 2)) = 1 = 2 - 1`. -/
theorem tri_sqrt_two_mul_sharp_at_two :
    Nat.sqrt (2 * 2) = 2 ∧ tri (Nat.sqrt (2 * 2)) = 2 - 1 := by
  have hsq : Nat.sqrt (2 * 2) = 2 := by
    change Nat.sqrt 4 = 2
    have h1 : Nat.sqrt 4 * Nat.sqrt 4 ≤ 4 := Nat.sqrt_le 4
    have h2 : 2 ≤ Nat.sqrt 4 := (Nat.le_sqrt).2 (by decide)
    have h3 : Nat.sqrt 4 < 3 := by
      by_contra hge
      have hge' : 3 ≤ Nat.sqrt 4 := by omega
      have hmul : 3 * 3 ≤ Nat.sqrt 4 * Nat.sqrt 4 := Nat.mul_le_mul hge' hge'
      omega
    omega
  rw [hsq]
  decide

/-- Long-lived lower bound comparison: `n / 6 ≤ ceilDiv (n / 2) 3` for every `n : ℕ`. -/
theorem div_six_le_ceilDiv_half_three (n : ℕ) :
    n / 6 ≤ ceilDiv (n / 2) 3 := by
  have h1 : 3 * (n / 6) ≤ n / 2 := by omega
  have h2 : n / 2 ≤ 3 * ceilDiv (n / 2) 3 := le_mul_ceilDiv (n / 2) (by decide)
  omega

/-- Universal strict separation against the tight long-lived lower bound `⌈⌊n/2⌋ / 3⌉`:
for all `n ≥ 158`, `ceilTwoSqrt n < ceilDiv (n / 2) 3`. -/
theorem ceilTwoSqrt_lt_ceilDiv_half_three {n : ℕ} (hn : 158 ≤ n) :
    ceilTwoSqrt n < ceilDiv (n / 2) 3 := by
  set k := ceilDiv (n / 2) 3
  have hk_ge : 27 ≤ k := by
    have h1 : 79 ≤ n / 2 := by omega
    have h2 : n / 2 ≤ 3 * k := le_mul_ceilDiv (n / 2) (by decide)
    omega
  have hn_le : n ≤ 6 * k + 1 := by
    have h2 : n / 2 ≤ 3 * k := le_mul_ceilDiv (n / 2) (by decide)
    omega
  have hle : ceilTwoSqrt n ≤ k - 1 := by
    rw [ceilTwoSqrt_le_iff]
    have hsq : 4 * (6 * k + 1) ≤ (k - 1) * (k - 1) := by
      have hk1 : (k - 1) + 1 = k := by omega
      nlinarith
    omega
  omega

/-- Universal strict separation against the coarse long-lived lower bound `⌊n / 6⌋`:
for all `n ≥ 162`, `ceilTwoSqrt n < n / 6`. -/
theorem ceilTwoSqrt_lt_div_six {n : ℕ} (hn : 162 ≤ n) :
    ceilTwoSqrt n < n / 6 := by
  set q := n / 6
  have hq_ge : 27 ≤ q := by omega
  have hn_le : n ≤ 6 * q + 5 := by omega
  have hle : ceilTwoSqrt n ≤ q - 1 := by
    rw [ceilTwoSqrt_le_iff]
    have hsq : 4 * (6 * q + 5) ≤ (q - 1) * (q - 1) := by
      have hq1 : (q - 1) + 1 = q := by omega
      nlinarith
    omega
  omega

/-- Exact boundary witnesses showing why `n ≥ 156` fails to give universal separation:
`n = 156` separates (`25 < 26`), `n = 157` ties both bounds (`26 = 26`), `n ∈ {158..161}`
strictly separate `ceilDiv (n / 2) 3` (`26 < 27`) while tying `n / 6` (`26 = 26`), and
`n = 162` strictly separates both (`26 < 27`). -/
theorem separation_threshold_boundary_witnesses :
    (ceilTwoSqrt 156 = 25 ∧ 156 / 6 = 26 ∧ ceilDiv (156 / 2) 3 = 26) ∧
    (ceilTwoSqrt 157 = 26 ∧ 157 / 6 = 26 ∧ ceilDiv (157 / 2) 3 = 26) ∧
    (ceilTwoSqrt 158 = 26 ∧ 158 / 6 = 26 ∧ ceilDiv (158 / 2) 3 = 27) ∧
    (ceilTwoSqrt 161 = 26 ∧ 161 / 6 = 26 ∧ ceilDiv (161 / 2) 3 = 27) ∧
    (ceilTwoSqrt 162 = 26 ∧ 162 / 6 = 27 ∧ ceilDiv (162 / 2) 3 = 27) := by
  refine ⟨⟨ceilTwoSqrt_eq_of_bounds (by decide) (by decide) (by decide), by decide, by decide⟩,
    ⟨ceilTwoSqrt_eq_of_bounds (by decide) (by decide) (by decide), by decide, by decide⟩,
    ⟨ceilTwoSqrt_eq_of_bounds (by decide) (by decide) (by decide), by decide, by decide⟩,
    ⟨ceilTwoSqrt_eq_of_bounds (by decide) (by decide) (by decide), by decide, by decide⟩,
    ⟨ceilTwoSqrt_eq_of_bounds (by decide) (by decide) (by decide), by decide, by decide⟩⟩

/-! ## Section 2: Non-Deterministic Asynchronous MWMR Timestamp Systems & Anchor Bridges -/

/-- High-level timestamp method events emitted by a single atomic step of a process. -/
inductive MethodEvent (TS : Type) where
  | none : MethodEvent TS
  | invokeGetTS : MethodEvent TS
  | returnGetTS (t : TS) : MethodEvent TS
  | invokeCompare (t₁ t₂ : TS) : MethodEvent TS
  | returnCompare (res : Bool) : MethodEvent TS
  deriving DecidableEq

/-- Computable Boolean predicate identifying `MethodEvent.invokeGetTS` without requiring
`DecidableEq TS`. -/
def MethodEvent.isInvokeGetTS {TS : Type} : MethodEvent TS → Bool
  | .invokeGetTS => true
  | _ => false

/-- Result of resolving one non-deterministic step of a process in a shared-memory timestamp system:
an optional atomic read/write operation on a shared register `Fin m`, a transition function mapping
the register outcome to the next local state, and a high-level method event. -/
structure StepAction (m : ℕ) (V S TS : Type) where
  -- Shared-memory operation performed by this step (`none` for a purely local invoke/return step).
  memOp : Option (Fin m × RWOp V)
  -- Next local state as a function of the shared-memory operation outcome.
  nextState : Option (RWOutcome V) → S
  -- Method invocation or response event emitted at this step.
  event : MethodEvent TS

/-- A non-deterministic asynchronous shared-memory system of `n` processes (`Fin n`) and `m`
atomic MWMR registers (`Fin m`) with register value type `V`, local state type `S`, timestamp
universe `TS`, and non-deterministic choice alphabet `Choice`. -/
structure TimestampSys (n m : ℕ) (V S TS Choice : Type) where
  -- Initial value of each shared register.
  initReg : Fin m → V
  -- Initial local state of each process.
  initState : Fin n → S
  -- Predicate identifying quiescent local states (no pending `getTS` or `compare` call).
  isQuiescent : S → Prop
  -- Initial states are quiescent.
  init_quiescent : ∀ p, isQuiescent (initState p)
  -- Transition resolver mapping `(process, localState, choice)` to a concrete `StepAction`.
  step : Fin n → S → Choice → StepAction m V S TS

/-- Global configuration of a `TimestampSys`, pairing process local states with register values. -/
structure Config (n m : ℕ) (V S : Type) where
  -- Current local state of each process `p : Fin n`.
  state : Fin n → S
  -- Current value of each shared register `r : Fin m`.
  reg : Fin m → V

/-- A resolved schedule step pairs a process identifier with its chosen non-deterministic branch. -/
abbrev SchedStep (n : ℕ) (Choice : Type) := Fin n × Choice

/-- A finite resolved schedule is a list of resolved steps. -/
abbrev ResolvedSched (n : ℕ) (Choice : Type) := List (SchedStep n Choice)

/-- One recorded step in an execution trace, capturing the stepping process, the concrete memory
operation (if any), and the emitted method event. -/
structure TraceStep (n m : ℕ) (V TS : Type) where
  -- Process executing this step.
  proc : Fin n
  -- Shared register and `RWOp` accessed, if any.
  memOp : Option (Fin m × RWOp V)
  -- Method event emitted at this step.
  event : MethodEvent TS

namespace TimestampSys

variable {n m : ℕ} {V S TS Choice : Type}

/-- Initial configuration `C₀` of `sys`. -/
def initConfig (sys : TimestampSys n m V S TS Choice) : Config n m V S where
  state := sys.initState
  reg := sys.initReg

/-- A configuration is quiescent when every process is in a quiescent local state. -/
def IsQuiescent (sys : TimestampSys n m V S TS Choice) (C : Config n m V S) : Prop :=
  ∀ p : Fin n, sys.isQuiescent (C.state p)

/-- The initial configuration is quiescent. -/
theorem initConfig_quiescent (sys : TimestampSys n m V S TS Choice) :
    sys.IsQuiescent sys.initConfig :=
  sys.init_quiescent

/-- Execute a single resolved step `(p, ch)` from configuration `C`, updating shared memory via
`ChenWei16RegisterModelCore.baseAtomicStep` (equivalently `IRT22AnonElectionModelCore.applyRW`). -/
def execOne (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    (st : SchedStep n Choice) : Config n m V S :=
  let act := sys.step st.1 (C.state st.1) st.2
  match act.memOp with
  | none =>
      { state := fun q => if q = st.1 then act.nextState none else C.state q
        reg := C.reg }
  | some (r, op) =>
      let res := baseAtomicStep (C.reg r) op
      { state := fun q => if q = st.1 then act.nextState (some res.2) else C.state q
        reg := fun r' => if r' = r then res.1 else C.reg r' }

/-- Execute a finite resolved schedule `σ` starting from configuration `C`. -/
def exec (sys : TimestampSys n m V S TS Choice) (C : Config n m V S) :
    ResolvedSched n Choice → Config n m V S
  | [] => C
  | st :: σ => sys.exec (sys.execOne C st) σ

/-- Emit the recorded trace entry for a single resolved step from `C`. -/
def traceOne (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    (st : SchedStep n Choice) : TraceStep n m V TS :=
  let act := sys.step st.1 (C.state st.1) st.2
  { proc := st.1, memOp := act.memOp, event := act.event }

/-- Emit the full execution trace of resolved schedule `σ` from `C`. -/
def trace (sys : TimestampSys n m V S TS Choice) (C : Config n m V S) :
    ResolvedSched n Choice → List (TraceStep n m V TS)
  | [] => []
  | st :: σ => sys.traceOne C st :: sys.trace (sys.execOne C st) σ

/-- Project a recorded trace to `AspnesHT18AbortableLockCore.SharedStep` entries for direct
allocate-on-use space accounting. -/
def traceToSharedSteps (tr : List (TraceStep n m V TS)) : List (SharedStep (Fin n) (Fin m)) :=
  tr.filterMap fun e =>
    match e.memOp with
    | none => none
    | some (r, .read) => some { proc := e.proc, obj := r, kind := .read }
    | some (r, .write _) => some { proc := e.proc, obj := r, kind := .update }

/-- Every execution of an `m`-register `TimestampSys` has allocate-on-use space at most `m`,
bridging directly to `AspnesHT18AbortableLockCore.allocateOnUseSpace_le_fintype_card`. -/
theorem allocateOnUseSpace_trace_le (sys : TimestampSys n m V S TS Choice)
    (C : Config n m V S) (σ : ResolvedSched n Choice) :
    allocateOnUseSpace (traceToSharedSteps (sys.trace C σ)) ≤ m := by
  have h := allocateOnUseSpace_le_fintype_card (traceToSharedSteps (sys.trace C σ))
  simpa [Fintype.card_fin] using h

/-- `exec` distributes over schedule concatenation. -/
@[simp]
theorem exec_append (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    (σ₁ σ₂ : ResolvedSched n Choice) :
    sys.exec C (σ₁ ++ σ₂) = sys.exec (sys.exec C σ₁) σ₂ := by
  induction σ₁ generalizing C with
  | nil => rfl
  | cons st σ₁ ih => exact ih (sys.execOne C st)

/-- `trace` distributes over schedule concatenation. -/
@[simp]
theorem trace_append (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    (σ₁ σ₂ : ResolvedSched n Choice) :
    sys.trace C (σ₁ ++ σ₂) = sys.trace C σ₁ ++ sys.trace (sys.exec C σ₁) σ₂ := by
  induction σ₁ generalizing C with
  | nil => rfl
  | cons st σ₁ ih => simp [trace, exec, ih (sys.execOne C st)]

/-- Trace length equals schedule length. -/
@[simp]
theorem trace_length (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    (σ : ResolvedSched n Choice) :
    (sys.trace C σ).length = σ.length := by
  induction σ generalizing C with
  | nil => rfl
  | cons st σ ih => simp [trace, ih (sys.execOne C st)]

/-- Executing one step by `st.1` does not modify the local state of any other process `q ≠ st.1`. -/
theorem execOne_state_ne (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    (st : SchedStep n Choice) {q : Fin n} (hq : q ≠ st.1) :
    (sys.execOne C st).state q = C.state q := by
  dsimp only [execOne]
  cases h : (sys.step st.1 (C.state st.1) st.2).memOp with
  | none => simp [hq]
  | some rop =>
      rcases rop with ⟨r, op⟩
      simp [hq]

/-- Executing one step does not modify any register `r'` unless the step writes to `r'`. -/
theorem execOne_reg_of_not_write (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    (st : SchedStep n Choice) {r' : Fin m}
    (hnw : ∀ v, (sys.step st.1 (C.state st.1) st.2).memOp ≠ some (r', .write v)) :
    (sys.execOne C st).reg r' = C.reg r' := by
  dsimp only [execOne]
  cases h : (sys.step st.1 (C.state st.1) st.2).memOp with
  | none => rfl
  | some rop =>
      rcases rop with ⟨r, op⟩
      cases op with
      | read =>
          simp only [baseAtomicStep_read]
          by_cases hrr : r' = r
          · subst hrr; simp
          · simp [hrr]
      | write v =>
          simp only [baseAtomicStep_write]
          have hne : r' ≠ r := by
            intro heq
            subst heq
            exact hnw v h
          simp [hne]

/-- Process set participating in a resolved schedule. -/
def participants (σ : ResolvedSched n Choice) : Finset (Fin n) :=
  (σ.map Prod.fst).toFinset

/-- Predicate stating that every step in `σ` is executed by a process in `P`. -/
def OnlyIn (P : Finset (Fin n)) (σ : ResolvedSched n Choice) : Prop :=
  ∀ st ∈ σ, st.1 ∈ P

/-- `OnlyIn` on empty schedule. -/
@[simp]
theorem OnlyIn_nil (P : Finset (Fin n)) : OnlyIn (Choice := Choice) P [] := by
  intro _ h; cases h

/-- `OnlyIn` on cons schedule. -/
@[simp]
theorem OnlyIn_cons (P : Finset (Fin n)) (st : SchedStep n Choice) (σ : ResolvedSched n Choice) :
    OnlyIn P (st :: σ) ↔ st.1 ∈ P ∧ OnlyIn P σ := by
  constructor
  · intro h
    exact ⟨h st List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem st hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

/-- `OnlyIn` on appended schedule. -/
@[simp]
theorem OnlyIn_append (P : Finset (Fin n)) (σ₁ σ₂ : ResolvedSched n Choice) :
    OnlyIn P (σ₁ ++ σ₂) ↔ OnlyIn P σ₁ ∧ OnlyIn P σ₂ := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append_left σ₂ hx),
           fun x hx => h x (List.mem_append_right σ₁ hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h1 x hx
    · exact h2 x hx

/-- Monotonicity of `OnlyIn` in the process set. -/
theorem OnlyIn_mono {P Q : Finset (Fin n)} {σ : ResolvedSched n Choice}
    (hsub : P ⊆ Q) (h : OnlyIn P σ) : OnlyIn Q σ :=
  fun st hst => hsub (h st hst)

/-- A process not in `P` retains its local state across any `P`-only schedule. -/
theorem exec_state_of_not_mem (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    {P : Finset (Fin n)} {σ : ResolvedSched n Choice} (hP : OnlyIn P σ)
    {q : Fin n} (hq : q ∉ P) :
    (sys.exec C σ).state q = C.state q := by
  induction σ generalizing C with
  | nil => rfl
  | cons st σ ih =>
      rw [OnlyIn_cons] at hP
      rw [exec, ih (sys.execOne C st) hP.2]
      exact sys.execOne_state_ne C st (fun heq => hq (heq ▸ hP.1))

/-- Last-occurrence split for resolved schedules, directly using
`EGWZ19SignalDetectionCore.exists_last_mem_split`. -/
theorem exists_last_proc_step [DecidableEq Choice] {p : Fin n} {σ : ResolvedSched n Choice}
    (hp : p ∈ σ.map Prod.fst) :
    ∃ σ₁ σ₂ : ResolvedSched n Choice, ∃ ch : Choice,
      σ = σ₁ ++ [(p, ch)] ++ σ₂ ∧ p ∉ σ₂.map Prod.fst := by
  obtain ⟨l₁, l₂, hEq, hnot⟩ := exists_last_mem_split hp
  have hlen : l₁.length < σ.length := by
    have hmap : (σ.map Prod.fst).length = σ.length := List.length_map ..
    rw [← hmap, hEq]
    simp
  let σ₁ := σ.take l₁.length
  let st := σ[l₁.length]'hlen
  let σ₂ := σ.drop (l₁.length + 1)
  have hsplit : σ = σ₁ ++ [st] ++ σ₂ := by
    have h1 : σ = σ.take l₁.length ++ σ.drop l₁.length := (List.take_append_drop _ _).symm
    have h2 : σ.drop l₁.length = st :: σ.drop (l₁.length + 1) := List.drop_eq_getElem_cons hlen
    calc
      σ = σ.take l₁.length ++ σ.drop l₁.length := h1
      _ = σ₁ ++ (st :: σ₂) := by rw [h2]
      _ = σ₁ ++ [st] ++ σ₂ := by simp
  have hmap_eq : σ₁.map Prod.fst ++ [st.1] ++ σ₂.map Prod.fst = l₁ ++ [p] ++ l₂ := by
    rw [← hEq]
    have hmp := congrArg (List.map Prod.fst) hsplit.symm
    simpa [List.map_append] using hmp
  have hlen1 : (σ₁.map Prod.fst).length = l₁.length := by
    simp [σ₁, Nat.min_eq_left (Nat.le_of_lt hlen)]
  have hst1 : st.1 = p := by
    have hget := congrArg (fun l => l[l₁.length]?) hmap_eq
    simp [hlen1] at hget
    exact hget
  have hmap2 : σ₂.map Prod.fst = l₂ := by
    have hlen_l : (σ₁.map Prod.fst ++ [st.1]).length = l₁.length + 1 := by simp [hlen1]
    have hlen_r : (l₁ ++ [p]).length = l₁.length + 1 := by simp
    have hl := List.drop_left' hlen_l (l₂ := σ₂.map Prod.fst)
    have hr := List.drop_left' hlen_r (l₂ := l₂)
    have hdrop' := congrArg (List.drop (l₁.length + 1)) hmap_eq
    rw [hl, hr] at hdrop'
    exact hdrop'
  refine ⟨σ₁, σ₂, st.2, ?_, ?_⟩
  · have hpair : st = (p, st.2) := Prod.ext hst1 rfl
    rw [← hpair]
    exact hsplit
  · rw [hmap2]
    exact hnot

/-- Predicate stating that execution `(C; σ)` writes only to registers in `R`. -/
def WritesOnlyIn (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    (R : Finset (Fin m)) (σ : ResolvedSched n Choice) : Prop :=
  ∀ e ∈ sys.trace C σ, ∀ r v, e.memOp = some (r, .write v) → r ∈ R

/-- `WritesOnlyIn` on empty schedule. -/
@[simp]
theorem WritesOnlyIn_nil (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    (R : Finset (Fin m)) : sys.WritesOnlyIn C R [] := by
  intro _ h; cases h

/-- `WritesOnlyIn` distributes over schedule concatenation. -/
theorem WritesOnlyIn_append (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    (R : Finset (Fin m)) (σ₁ σ₂ : ResolvedSched n Choice) :
    sys.WritesOnlyIn C R (σ₁ ++ σ₂) ↔
      sys.WritesOnlyIn C R σ₁ ∧ sys.WritesOnlyIn (sys.exec C σ₁) R σ₂ := by
  unfold WritesOnlyIn
  rw [trace_append]
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he),
           fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨h1, h2⟩ e he
    rcases List.mem_append.1 he with he | he
    · exact h1 e he
    · exact h2 e he

/-- Any register outside `R` is unchanged by an execution that writes only in `R`. -/
theorem exec_reg_of_writesOnlyIn (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    {R : Finset (Fin m)} {σ : ResolvedSched n Choice} (hw : sys.WritesOnlyIn C R σ)
    {r : Fin m} (hr : r ∉ R) :
    (sys.exec C σ).reg r = C.reg r := by
  induction σ generalizing C with
  | nil => rfl
  | cons st σ ih =>
      have hhead : ∀ v, (sys.step st.1 (C.state st.1) st.2).memOp ≠ some (r, .write v) := by
        intro v heq
        have hmem : r ∈ R := hw (sys.traceOne C st) List.mem_cons_self r v heq
        exact hr hmem
      have htail : sys.WritesOnlyIn (sys.execOne C st) R σ :=
        fun e he => hw e (List.mem_cons_of_mem _ he)
      rw [exec, ih (sys.execOne C st) htail]
      exact sys.execOne_reg_of_not_write C st hhead

/-- Indistinguishability to a process set `P`: identical values on all shared registers and
identical local states for every process in `P`. -/
def Indist (P : Finset (Fin n)) (C₁ C₂ : Config n m V S) : Prop :=
  C₁.reg = C₂.reg ∧ ∀ p ∈ P, C₁.state p = C₂.state p

/-- Partial indistinguishability outside a register set `R`: identical values on all registers
outside `R` and identical local states for every process in `P`. -/
def IndistOutside (P : Finset (Fin n)) (R : Finset (Fin m)) (C₁ C₂ : Config n m V S) : Prop :=
  (∀ r, r ∉ R → C₁.reg r = C₂.reg r) ∧ ∀ p ∈ P, C₁.state p = C₂.state p

/-- Full indistinguishability implies indistinguishability outside any `R`. -/
theorem Indist.toOutside {P : Finset (Fin n)} {R : Finset (Fin m)} {C₁ C₂ : Config n m V S}
    (h : Indist P C₁ C₂) : IndistOutside P R C₁ C₂ :=
  ⟨fun r _ => congrFun h.1 r, h.2⟩

/-- Indistinguishability is preserved under any `P`-only schedule, and both executions produce
the exact same recorded trace. -/
theorem Indist.exec_and_trace (sys : TimestampSys n m V S TS Choice)
    {P : Finset (Fin n)} {C₁ C₂ : Config n m V S} (hind : Indist P C₁ C₂)
    {σ : ResolvedSched n Choice} (hP : OnlyIn P σ) :
    Indist P (sys.exec C₁ σ) (sys.exec C₂ σ) ∧ sys.trace C₁ σ = sys.trace C₂ σ := by
  induction σ generalizing C₁ C₂ with
  | nil => exact ⟨hind, rfl⟩
  | cons st σ ih =>
      rw [OnlyIn_cons] at hP
      have hst : C₁.state st.1 = C₂.state st.1 := hind.2 st.1 hP.1
      have hone_tr : sys.traceOne C₁ st = sys.traceOne C₂ st := by
        simp [traceOne, hst]
      have hone_ind : Indist P (sys.execOne C₁ st) (sys.execOne C₂ st) := by
        constructor
        · dsimp only [execOne]
          simp only [hst, hind.1]
          cases (sys.step st.1 (C₂.state st.1) st.2).memOp <;> rfl
        · intro q hq
          dsimp only [execOne]
          simp only [hst, hind.1]
          cases (sys.step st.1 (C₂.state st.1) st.2).memOp with
          | none =>
              by_cases hqs : q = st.1
              · simp [hqs]
              · simp [hqs, hind.2 q hq]
          | some rop =>
              rcases rop with ⟨r, op⟩
              by_cases hqs : q = st.1
              · simp [hqs]
              · simp [hqs, hind.2 q hq]
      obtain ⟨hind', htr'⟩ := ih hone_ind hP.2
      exact ⟨hind', by simp [trace, hone_tr, htr']⟩

/-! ## Section 3: Covering Assignments, Block-Writes, and Obliteration Lemmas -/

/-- Process `p` is poised with choice `ch` to write register `r` in configuration `C`. -/
def PoisedWrite (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    (p : Fin n) (ch : Choice) (r : Fin m) : Prop :=
  ∃ v : V, (sys.step p (C.state p) ch).memOp = some (r, .write v)

/-- A resolved schedule `π` is a block-write by process set `B` covering register set `R` in
configuration `C` if:
1. every step `(p, ch) ∈ π` has `p ∈ B` and is a poised write to some register in `R` in `C`,
2. each process appears at most once in `π`, and
3. every register `r ∈ R` is written by at least one step `(p, ch) ∈ π`. -/
structure IsBlockWrite (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    (B : Finset (Fin n)) (R : Finset (Fin m)) (π : ResolvedSched n Choice) : Prop where
  -- Every step belongs to `B`.
  onlyInB : OnlyIn B π
  -- Each process steps at most once in the block-write.
  nodupProcs : (π.map Prod.fst).Nodup
  -- Every step writes to a register in `R`.
  writesInR : ∀ st ∈ π, ∃ r ∈ R, sys.PoisedWrite C st.1 st.2 r
  -- Every register in `R` is written by at least one step in `π`.
  coversR : ∀ r ∈ R, ∃ st ∈ π, sys.PoisedWrite C st.1 st.2 r

/-- A block-write witness transfers to any configuration agreeing on the local states of `B`. -/
theorem IsBlockWrite.of_state_eq {sys : TimestampSys n m V S TS Choice}
    {C₁ C₂ : Config n m V S} {B : Finset (Fin n)} {R : Finset (Fin m)}
    {π : ResolvedSched n Choice}
    (hbw : sys.IsBlockWrite C₁ B R π) (hst : ∀ q ∈ B, C₁.state q = C₂.state q) :
    sys.IsBlockWrite C₂ B R π where
  onlyInB := hbw.onlyInB
  nodupProcs := hbw.nodupProcs
  writesInR := fun st hmem => by
    obtain ⟨r, hr, v, hop⟩ := hbw.writesInR st hmem
    exact ⟨r, hr, v, by rw [← hst st.1 (hbw.onlyInB st hmem)]; exact hop⟩
  coversR := fun r hr => by
    obtain ⟨st, hmem, v, hop⟩ := hbw.coversR r hr
    exact ⟨st, hmem, v, by rw [← hst st.1 (hbw.onlyInB st hmem)]; exact hop⟩

/-- A single poised write step updates `C.state st.1` and `C.reg r` independently of all old
register values. -/
theorem execOne_poisedWrite_eq (sys : TimestampSys n m V S TS Choice)
    {C₁ C₂ : Config n m V S} {st : SchedStep n Choice} {r : Fin m} {v : V}
    (hst : C₁.state st.1 = C₂.state st.1)
    (hop : (sys.step st.1 (C₁.state st.1) st.2).memOp = some (r, .write v)) :
    (sys.execOne C₁ st).state st.1 = (sys.execOne C₂ st).state st.1 ∧
    (sys.execOne C₁ st).reg r = v ∧
    (sys.execOne C₂ st).reg r = v ∧
    (∀ r', r' ≠ r → (sys.execOne C₁ st).reg r' = C₁.reg r' ∧
      (sys.execOne C₂ st).reg r' = C₂.reg r') := by
  have hop2 : (sys.step st.1 (C₂.state st.1) st.2).memOp = some (r, .write v) := by
    rwa [← hst]
  dsimp only [execOne]
  simp only [hop, hop2, baseAtomicStep_write, ↓reduceIte]
  refine ⟨by simp [hst], trivial, trivial, ?_⟩
  intro r' hne
  simp [hne]

/-- Helper: executing a nodup list of poised writes whose states match in `C₁` and `C₂`
keeps registers outside `R` agreeing, makes every written register equal in both, and leaves all
process states agreeing wherever they agreed initially. -/
private theorem exec_poisedWrite_list_agree (sys : TimestampSys n m V S TS Choice)
    {R : Finset (Fin m)} {π : ResolvedSched n Choice}
    (hnodup : (π.map Prod.fst).Nodup)
    {C₁ C₂ : Config n m V S}
    (hstateB : ∀ st ∈ π, C₁.state st.1 = C₂.state st.1)
    (hpoised : ∀ st ∈ π, ∃ r ∈ R, sys.PoisedWrite C₁ st.1 st.2 r) :
    (∀ r, (∃ st ∈ π, sys.PoisedWrite C₁ st.1 st.2 r) →
      (sys.exec C₁ π).reg r = (sys.exec C₂ π).reg r) ∧
    (∀ r, (∀ st ∈ π, ¬ sys.PoisedWrite C₁ st.1 st.2 r) →
      (sys.exec C₁ π).reg r = C₁.reg r ∧ (sys.exec C₂ π).reg r = C₂.reg r) ∧
    (∀ q, C₁.state q = C₂.state q → (sys.exec C₁ π).state q = (sys.exec C₂ π).state q) ∧
    (∀ q, q ∉ π.map Prod.fst →
      (sys.exec C₁ π).state q = C₁.state q ∧ (sys.exec C₂ π).state q = C₂.state q) ∧
    sys.WritesOnlyIn C₁ R π := by
  induction π generalizing C₁ C₂ with
  | nil =>
      refine ⟨?_, ?_, ?_, ?_, sys.WritesOnlyIn_nil C₁ R⟩
      · rintro r ⟨_, h, _⟩; cases h
      · intro r _; exact ⟨rfl, rfl⟩
      · intro q hq; exact hq
      · intro q _; exact ⟨rfl, rfl⟩
  | cons st π ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      obtain ⟨r₀, hr₀R, v₀, hop₀⟩ := hpoised st List.mem_cons_self
      have hst_eq : C₁.state st.1 = C₂.state st.1 := hstateB st List.mem_cons_self
      have hone := sys.execOne_poisedWrite_eq hst_eq hop₀
      have hstateB' : ∀ x ∈ π, (sys.execOne C₁ st).state x.1 = (sys.execOne C₂ st).state x.1 := by
        intro x hx
        have hne : x.1 ≠ st.1 := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem hx)
        rw [sys.execOne_state_ne C₁ st hne, sys.execOne_state_ne C₂ st hne]
        exact hstateB x (List.mem_cons_of_mem st hx)
      have hpoised' : ∀ x ∈ π, ∃ r ∈ R, sys.PoisedWrite (sys.execOne C₁ st) x.1 x.2 r := by
        intro x hx
        have hne : x.1 ≠ st.1 := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem hx)
        obtain ⟨r, hrR, v, hop⟩ := hpoised x (List.mem_cons_of_mem st hx)
        refine ⟨r, hrR, v, ?_⟩
        rwa [sys.execOne_state_ne C₁ st hne]
      have hpoised_iff : ∀ x ∈ π, ∀ r,
          sys.PoisedWrite (sys.execOne C₁ st) x.1 x.2 r ↔ sys.PoisedWrite C₁ x.1 x.2 r := by
        intro x hx r
        have hne : x.1 ≠ st.1 := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem hx)
        unfold PoisedWrite
        rw [sys.execOne_state_ne C₁ st hne]
      obtain ⟨hreg_w, hreg_nw, hst_agree, hst_untouched, hwo⟩ := ih hnodup.2 hstateB' hpoised'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro r hr
        by_cases htail : ∃ x ∈ π, sys.PoisedWrite C₁ x.1 x.2 r
        · obtain ⟨x, hx, hpx⟩ := htail
          exact hreg_w r ⟨x, hx, (hpoised_iff x hx r).2 hpx⟩
        · push Not at htail
          have htail' : ∀ x ∈ π, ¬ sys.PoisedWrite (sys.execOne C₁ st) x.1 x.2 r :=
            fun x hx hpx => htail x hx ((hpoised_iff x hx r).1 hpx)
          obtain ⟨hl, hr'⟩ := hreg_nw r htail'
          rcases hr with ⟨x, hx, hpx⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · rcases hpx with ⟨v', hop'⟩
            rw [hop₀] at hop'
            cases hop'
            rw [exec, exec, hl, hr', hone.2.1, hone.2.2.1]
          · exact False.elim (htail x hx hpx)
      · intro r hnw
        have hne_r : r ≠ r₀ := by
          intro heq
          subst heq
          exact hnw st List.mem_cons_self ⟨v₀, hop₀⟩
        have htail' : ∀ x ∈ π, ¬ sys.PoisedWrite (sys.execOne C₁ st) x.1 x.2 r :=
          fun x hx hpx => hnw x (List.mem_cons_of_mem st hx) ((hpoised_iff x hx r).1 hpx)
        obtain ⟨hl, hr'⟩ := hreg_nw r htail'
        obtain ⟨hl0, hr0⟩ := hone.2.2.2 r hne_r
        exact ⟨by rw [exec, hl, hl0], by rw [exec, hr', hr0]⟩
      · intro q hq
        rw [exec, exec]
        apply hst_agree
        by_cases hqs : q = st.1
        · subst hqs; exact hone.1
        · rw [sys.execOne_state_ne C₁ st hqs, sys.execOne_state_ne C₂ st hqs]; exact hq
      · intro q hq
        simp only [List.map_cons, List.mem_cons, not_or] at hq
        obtain ⟨hl, hr'⟩ := hst_untouched q hq.2
        rw [exec, exec, hl, hr', sys.execOne_state_ne C₁ st hq.1, sys.execOne_state_ne C₂ st hq.1]
        exact ⟨rfl, rfl⟩
      · intro e he r v heq
        rcases List.mem_cons.1 he with rfl | he
        · simp only [traceOne] at heq
          rw [hop₀] at heq
          cases heq
          exact hr₀R
        · exact hwo e he r v heq

/-- **Block-Write Obliteration Lemma:** If `C₁` and `C₂` are indistinguishable outside `R` to
`P ∪ B` and `π` is a block-write by `B` covering `R` in `C₁`, then `exec C₁ π` and `exec C₂ π`
are **fully** indistinguishable to `P ∪ B` (all registers in `Fin m` are equal). -/
theorem blockWrite_obliterates (sys : TimestampSys n m V S TS Choice)
    {P B : Finset (Fin n)} {R : Finset (Fin m)} {C₁ C₂ : Config n m V S}
    {π : ResolvedSched n Choice}
    (hind : IndistOutside (P ∪ B) R C₁ C₂)
    (hbw : sys.IsBlockWrite C₁ B R π) :
    Indist (P ∪ B) (sys.exec C₁ π) (sys.exec C₂ π) ∧ sys.WritesOnlyIn C₁ R π := by
  have hstateB : ∀ st ∈ π, C₁.state st.1 = C₂.state st.1 := fun st hst =>
    hind.2 st.1 (Finset.mem_union_right P (hbw.onlyInB st hst))
  obtain ⟨hreg_w, hreg_nw, hst_agree, _, hwo⟩ :=
    sys.exec_poisedWrite_list_agree hbw.nodupProcs hstateB hbw.writesInR
  refine ⟨⟨funext fun r => ?_, fun q hq => hst_agree q (hind.2 q hq)⟩, hwo⟩
  by_cases hrR : r ∈ R
  · exact hreg_w r (hbw.coversR r hrR)
  · have hnw : ∀ st ∈ π, ¬ sys.PoisedWrite C₁ st.1 st.2 r := by
      intro st hst ⟨v, hop⟩
      obtain ⟨r', hr'R, v', hop'⟩ := hbw.writesInR st hst
      rw [hop] at hop'
      cases hop'
      exact hrR hr'R
    obtain ⟨hl, hr'⟩ := hreg_nw r hnw
    rw [hl, hr']
    exact hind.1 r hrR

/-- **Three-Block-Write Commutation Lemma (used in `Lemma 3.2`):** If `B₀, B₁, B₂` are pairwise
disjoint and each has a block-write `π₀, π₁, π₂` covering `R` in `C`, then
`exec C (π₀ ++ π₁ ++ π₂) = exec C (π₁ ++ π₀ ++ π₂)` (literal global configuration equality!). -/
theorem three_blockWrites_commute (sys : TimestampSys n m V S TS Choice)
    {C : Config n m V S} {B₀ B₁ B₂ : Finset (Fin n)} {R : Finset (Fin m)}
    {π₀ π₁ π₂ : ResolvedSched n Choice}
    (h01 : Disjoint B₀ B₁) (h02 : Disjoint B₀ B₂) (h12 : Disjoint B₁ B₂)
    (hbw₀ : sys.IsBlockWrite C B₀ R π₀)
    (hbw₁ : sys.IsBlockWrite C B₁ R π₁)
    (hbw₂ : sys.IsBlockWrite C B₂ R π₂) :
    sys.exec C (π₀ ++ π₁ ++ π₂) = sys.exec C (π₁ ++ π₀ ++ π₂) := by
  -- First show `exec C (π₀ ++ π₁)` and `exec C (π₁ ++ π₀)` agree on ALL process states
  -- and on ALL registers outside `R`.
  have hwo₀ : sys.WritesOnlyIn C R π₀ :=
    (sys.blockWrite_obliterates (P := ∅) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hbw₀).2
  have hwo₁ : sys.WritesOnlyIn C R π₁ :=
    (sys.blockWrite_obliterates (P := ∅) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hbw₁).2
  have hbw₁_after₀ : sys.IsBlockWrite (sys.exec C π₀) B₁ R π₁ := {
    onlyInB := hbw₁.onlyInB
    nodupProcs := hbw₁.nodupProcs
    writesInR := fun st hst => by
      have hnot : st.1 ∉ B₀ := Finset.disjoint_right.1 h01 (hbw₁.onlyInB st hst)
      simpa [PoisedWrite, sys.exec_state_of_not_mem C hbw₀.onlyInB hnot] using hbw₁.writesInR st hst
    coversR := fun r hr => by
      obtain ⟨st, hst, hp⟩ := hbw₁.coversR r hr
      have hnot : st.1 ∉ B₀ := Finset.disjoint_right.1 h01 (hbw₁.onlyInB st hst)
      exact ⟨st, hst, by simpa [PoisedWrite, sys.exec_state_of_not_mem C hbw₀.onlyInB hnot] using hp⟩
  }
  have hbw₀_after₁ : sys.IsBlockWrite (sys.exec C π₁) B₀ R π₀ := {
    onlyInB := hbw₀.onlyInB
    nodupProcs := hbw₀.nodupProcs
    writesInR := fun st hst => by
      have hnot : st.1 ∉ B₁ := Finset.disjoint_left.1 h01 (hbw₀.onlyInB st hst)
      simpa [PoisedWrite, sys.exec_state_of_not_mem C hbw₁.onlyInB hnot] using hbw₀.writesInR st hst
    coversR := fun r hr => by
      obtain ⟨st, hst, hp⟩ := hbw₀.coversR r hr
      have hnot : st.1 ∉ B₁ := Finset.disjoint_left.1 h01 (hbw₀.onlyInB st hst)
      exact ⟨st, hst, by simpa [PoisedWrite, sys.exec_state_of_not_mem C hbw₁.onlyInB hnot] using hp⟩
  }
  have hwo₁_after₀ : sys.WritesOnlyIn (sys.exec C π₀) R π₁ :=
    (sys.blockWrite_obliterates (P := ∅) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hbw₁_after₀).2
  have hwo₀_after₁ : sys.WritesOnlyIn (sys.exec C π₁) R π₀ :=
    (sys.blockWrite_obliterates (P := ∅) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hbw₀_after₁).2
  have hind_mid : IndistOutside (Finset.univ ∪ B₂) R
      (sys.exec C (π₀ ++ π₁)) (sys.exec C (π₁ ++ π₀)) := by
    constructor
    · intro r hr
      rw [exec_append, exec_append,
          sys.exec_reg_of_writesOnlyIn _ hwo₁_after₀ hr,
          sys.exec_reg_of_writesOnlyIn _ hwo₀ hr,
          sys.exec_reg_of_writesOnlyIn _ hwo₀_after₁ hr,
          sys.exec_reg_of_writesOnlyIn _ hwo₁ hr]
    · intro q _
      by_cases hq0 : q ∈ B₀
      · have hq1 : q ∉ B₁ := Finset.disjoint_left.1 h01 hq0
        rw [exec_append, exec_append, sys.exec_state_of_not_mem _ hbw₁.onlyInB hq1]
        have hstB₀ : ∀ st ∈ π₀, C.state st.1 = (sys.exec C π₁).state st.1 := fun st hst =>
          (sys.exec_state_of_not_mem C hbw₁.onlyInB
            (Finset.disjoint_left.1 h01 (hbw₀.onlyInB st hst))).symm
        have hagree := (sys.exec_poisedWrite_list_agree hbw₀.nodupProcs hstB₀ hbw₀.writesInR).2.2.1
        exact hagree q (sys.exec_state_of_not_mem C hbw₁.onlyInB hq1).symm
      · by_cases hq1 : q ∈ B₁
        · rw [exec_append, exec_append, sys.exec_state_of_not_mem _ hbw₀.onlyInB hq0]
          have hstB₁ : ∀ st ∈ π₁, (sys.exec C π₀).state st.1 = C.state st.1 := fun st hst =>
            sys.exec_state_of_not_mem C hbw₀.onlyInB
              (Finset.disjoint_right.1 h01 (hbw₁.onlyInB st hst))
          have hagree :=
            (sys.exec_poisedWrite_list_agree hbw₁.nodupProcs hstB₁ hbw₁_after₀.writesInR).2.2.1
          exact hagree q (sys.exec_state_of_not_mem C hbw₀.onlyInB hq0)
        · rw [exec_append, exec_append,
              sys.exec_state_of_not_mem _ hbw₁.onlyInB hq1,
              sys.exec_state_of_not_mem _ hbw₀.onlyInB hq0,
              sys.exec_state_of_not_mem _ hbw₀.onlyInB hq0,
              sys.exec_state_of_not_mem _ hbw₁.onlyInB hq1]
  have hbw₂_mid : sys.IsBlockWrite (sys.exec C (π₀ ++ π₁)) B₂ R π₂ :=
    hbw₂.of_state_eq fun q hq => by
      rw [exec_append, sys.exec_state_of_not_mem _ hbw₁.onlyInB (Finset.disjoint_right.1 h12 hq),
          sys.exec_state_of_not_mem _ hbw₀.onlyInB (Finset.disjoint_right.1 h02 hq)]
  have hfinal := (sys.blockWrite_obliterates hind_mid hbw₂_mid).1
  have hEq : sys.exec (sys.exec C (π₀ ++ π₁)) π₂ = sys.exec (sys.exec C (π₁ ++ π₀)) π₂ := by
    cases hL : sys.exec (sys.exec C (π₀ ++ π₁)) π₂ with
    | mk sL rL =>
      cases hR : sys.exec (sys.exec C (π₁ ++ π₀)) π₂ with
      | mk sR rR =>
        rw [hL, hR] at hfinal
        congr 1
        · funext q
          exact hfinal.2 q (Finset.mem_union_left B₂ (Finset.mem_univ q))
        · exact hfinal.1
  simpa [exec_append] using hEq

/-! ## Section 4: Timestamp Specification & Inline `Lemma 2.1` (Ellen–Fatourou–Ruppert 2008) -/

/-- A complete `getTS()` call recorded inside an execution trace `tr`: process `p` invoked
`getTS` at step `invIdx` and returned timestamp `ts` at step `retIdx` (`invIdx ≤ retIdx`),
forming an `ExecInterval` bridged to `ChenWei16RegisterModelCore`. -/
structure CompleteGetTS (n m : ℕ) (V TS : Type) (tr : List (TraceStep n m V TS)) where
  -- Process executing this `getTS()` call.
  proc : Fin n
  -- Returned timestamp value.
  ts : TS
  -- Step index of `invokeGetTS`.
  invIdx : ℕ
  -- Step index of `returnGetTS ts`.
  retIdx : ℕ
  -- Bounds and ordering.
  hinv_le : invIdx ≤ retIdx
  hret_lt : retIdx < tr.length
  -- The invocation event occurs at `invIdx`.
  hinv_ev : (tr[invIdx]'(Nat.lt_of_le_of_lt hinv_le hret_lt)).proc = proc ∧
    (tr[invIdx]'(Nat.lt_of_le_of_lt hinv_le hret_lt)).event = .invokeGetTS
  -- The return event occurs at `retIdx`.
  hret_ev : (tr[retIdx]'hret_lt).proc = proc ∧
    (tr[retIdx]'hret_lt).event = .returnGetTS ts

/-- Convert a `CompleteGetTS` record into a `ChenWei16RegisterModelCore.ExecInterval`. -/
def CompleteGetTS.toExecInterval {tr : List (TraceStep n m V TS)}
    (g : CompleteGetTS n m V TS tr) : ExecInterval where
  startCfg := g.invIdx
  endCfg := some g.retIdx
  valid := fun _ he => by cases he; exact g.hinv_le

/-- A complete `compare(t₁, t₂)` call recorded inside an execution trace `tr`. -/
structure CompleteCompare (n m : ℕ) (V TS : Type) (tr : List (TraceStep n m V TS)) where
  -- Process executing this `compare` call.
  proc : Fin n
  -- Input timestamps.
  t₁ : TS
  t₂ : TS
  -- Boolean output.
  res : Bool
  -- Invocation and return step indices.
  invIdx : ℕ
  retIdx : ℕ
  hinv_le : invIdx ≤ retIdx
  hret_lt : retIdx < tr.length
  hinv_ev : (tr[invIdx]'(Nat.lt_of_le_of_lt hinv_le hret_lt)).proc = proc ∧
    (tr[invIdx]'(Nat.lt_of_le_of_lt hinv_le hret_lt)).event = .invokeCompare t₁ t₂
  hret_ev : (tr[retIdx]'hret_lt).proc = proc ∧
    (tr[retIdx]'hret_lt).event = .returnCompare res

/-- Predicate stating that `σ` contains a complete `getTS()` call starting from `C`, whose
executing process is quiescent immediately after `σ`. -/
def HasCompleteGetTS (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    (σ : ResolvedSched n Choice) : Prop :=
  ∃ g : CompleteGetTS n m V TS (sys.trace C σ), sys.isQuiescent ((sys.exec C σ).state g.proc)

/-- Predicate stating that a resolved schedule `σ` starting from `C` is a valid execution under a
per-process `getTS` invocation limit (`none` for long-lived, `some 1` for one-shot). -/
def ValidGetTSCount (sys : TimestampSys n m V S TS Choice) (limit : Option ℕ)
    (σ : ResolvedSched n Choice) : Prop :=
  match limit with
  | none => True
  | some k =>
      ∀ p : Fin n,
        ((sys.trace sys.initConfig σ).filter
          (fun e => e.proc == p && e.event.isInvokeGetTS)).length ≤ k

/-- Complete specification of a non-deterministic solo-terminating (long-lived when `limit = none`,
one-shot when `limit = some 1`) unbounded non-static timestamp implementation on `n` processes and
`m` MWMR atomic registers. -/
structure TimestampImpl (n m : ℕ) (V S TS Choice : Type) (limit : Option ℕ) where
  -- Underlying non-deterministic asynchronous shared-memory system.
  sys : TimestampSys n m V S TS Choice
  -- Timestamp correctness: in every valid execution from `initConfig`, if `g₁` happens before
  -- `g₂` (`ExecInterval.precedes`), any subsequent `compare(t₁, t₂)` returns `true` and any
  -- subsequent `compare(t₂, t₁)` returns `false`.
  correct : ∀ (σ : ResolvedSched n Choice),
    sys.ValidGetTSCount limit σ →
    ∀ (g₁ g₂ : CompleteGetTS n m V TS (sys.trace sys.initConfig σ)),
      g₁.toExecInterval.precedes g₂.toExecInterval →
      ∀ (c : CompleteCompare n m V TS (sys.trace sys.initConfig σ)),
        g₂.retIdx < c.invIdx →
        (c.t₁ = g₁.ts → c.t₂ = g₂.ts → c.res = true) ∧
        (c.t₁ = g₂.ts → c.t₂ = g₁.ts → c.res = false)
  -- Non-deterministic solo-termination for pending operations: any process `p` can finish its
  -- currently pending operation in a finite `{p}`-only schedule without invoking a new `getTS`.
  solo_finish_pending : ∀ (σ₀ : ResolvedSched n Choice),
    sys.ValidGetTSCount limit σ₀ →
    ∀ (p : Fin n),
      ∃ τ : ResolvedSched n Choice,
        OnlyIn {p} τ ∧
        sys.ValidGetTSCount limit (σ₀ ++ τ) ∧
        sys.isQuiescent ((sys.exec sys.initConfig (σ₀ ++ τ)).state p)
  -- Non-deterministic solo-termination for fresh `getTS()` calls: from any valid reachable
  -- configuration where `p` is quiescent and has remaining `getTS` budget, `p` can execute a
  -- finite `{p}`-only schedule containing a complete `getTS()` and ending quiescent.
  solo_getTS : ∀ (σ₀ : ResolvedSched n Choice),
    sys.ValidGetTSCount limit σ₀ →
    ∀ (p : Fin n),
      sys.isQuiescent ((sys.exec sys.initConfig σ₀).state p) →
      (match limit with
       | none => True
       | some k =>
           ((sys.trace sys.initConfig σ₀).filter
             (fun e => e.proc == p && e.event.isInvokeGetTS)).length < k) →
      ∃ τ : ResolvedSched n Choice,
        OnlyIn {p} τ ∧
        sys.ValidGetTSCount limit (σ₀ ++ τ) ∧
        sys.HasCompleteGetTS (sys.exec sys.initConfig σ₀) τ
  -- Non-deterministic solo-termination for `compare(t₁, t₂)`: from any valid reachable
  -- configuration where `p` is quiescent, `p` can execute a finite `{p}`-only schedule
  -- completing `compare(t₁, t₂)` (with zero `getTS` invocations, preserving `ValidGetTSCount`).
  solo_compare : ∀ (σ₀ : ResolvedSched n Choice),
    sys.ValidGetTSCount limit σ₀ →
    ∀ (p : Fin n) (t₁ t₂ : TS),
      sys.isQuiescent ((sys.exec sys.initConfig σ₀).state p) →
      ∃ τ : ResolvedSched n Choice,
        OnlyIn {p} τ ∧
        sys.ValidGetTSCount limit (σ₀ ++ τ) ∧
        ∃ c : CompleteCompare n m V TS (sys.trace (sys.exec sys.initConfig σ₀) τ),
          c.proc = p ∧ c.t₁ = t₁ ∧ c.t₂ = t₂

/-- Long-lived timestamp implementation (`limit = none`). -/
abbrev LongLivedTimestampImpl (n m : ℕ) (V S TS Choice : Type) :=
  TimestampImpl n m V S TS Choice none

/-- One-shot timestamp implementation (`limit = some 1`). -/
abbrev OneShotTimestampImpl (n m : ℕ) (V S TS Choice : Type) :=
  TimestampImpl n m V S TS Choice (some 1)

/-- Transport a `CompleteGetTS` along a trace equality while keeping all non-proof fields
definitionally unchanged. -/
def CompleteGetTS.cast {tr₁ tr₂ : List (TraceStep n m V TS)} (h : tr₁ = tr₂)
    (g : CompleteGetTS n m V TS tr₁) : CompleteGetTS n m V TS tr₂ where
  proc := g.proc
  ts := g.ts
  invIdx := g.invIdx
  retIdx := g.retIdx
  hinv_le := g.hinv_le
  hret_lt := h ▸ g.hret_lt
  hinv_ev := by subst h; exact g.hinv_ev
  hret_ev := by subst h; exact g.hret_ev

/-- Transport a `CompleteCompare` along a trace equality while keeping all non-proof fields
definitionally unchanged. -/
def CompleteCompare.cast {tr₁ tr₂ : List (TraceStep n m V TS)} (h : tr₁ = tr₂)
    (c : CompleteCompare n m V TS tr₁) : CompleteCompare n m V TS tr₂ where
  proc := c.proc
  t₁ := c.t₁
  t₂ := c.t₂
  res := c.res
  invIdx := c.invIdx
  retIdx := c.retIdx
  hinv_le := c.hinv_le
  hret_lt := h ▸ c.hret_lt
  hinv_ev := by subst h; exact c.hinv_ev
  hret_ev := by subst h; exact c.hret_ev

/-- Helper: lift a `CompleteGetTS` from a middle subtrace `tr₂` into `tr₁ ++ tr₂ ++ tr₃`. -/
def CompleteGetTS.shift {tr₁ tr₂ tr₃ : List (TraceStep n m V TS)}
    (g : CompleteGetTS n m V TS tr₂) : CompleteGetTS n m V TS (tr₁ ++ tr₂ ++ tr₃) where
  proc := g.proc
  ts := g.ts
  invIdx := tr₁.length + g.invIdx
  retIdx := tr₁.length + g.retIdx
  hinv_le := Nat.add_le_add_left g.hinv_le tr₁.length
  hret_lt := by
    simp only [List.length_append]
    have := g.hret_lt
    omega
  hinv_ev := by
    have hlt1 : tr₁.length + g.invIdx < (tr₁ ++ tr₂).length := by
      simp only [List.length_append]
      have := Nat.lt_of_le_of_lt g.hinv_le g.hret_lt
      omega
    rw [List.getElem_append_left hlt1, List.getElem_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using g.hinv_ev
  hret_ev := by
    have hlt1 : tr₁.length + g.retIdx < (tr₁ ++ tr₂).length := by
      simp only [List.length_append]
      have := g.hret_lt
      omega
    rw [List.getElem_append_left hlt1, List.getElem_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using g.hret_ev

/-- Helper: lift a `CompleteCompare` from a suffix subtrace `tr₂` into `tr₁ ++ tr₂`. -/
def CompleteCompare.shiftLeft {tr₁ tr₂ : List (TraceStep n m V TS)}
    (c : CompleteCompare n m V TS tr₂) : CompleteCompare n m V TS (tr₁ ++ tr₂) where
  proc := c.proc
  t₁ := c.t₁
  t₂ := c.t₂
  res := c.res
  invIdx := tr₁.length + c.invIdx
  retIdx := tr₁.length + c.retIdx
  hinv_le := Nat.add_le_add_left c.hinv_le tr₁.length
  hret_lt := by
    simp only [List.length_append]
    have := c.hret_lt
    omega
  hinv_ev := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using c.hinv_ev
  hret_ev := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using c.hret_ev

/-- Helper: count `invokeGetTS` events for process `p` in a trace. -/
def countInvokeGetTS (tr : List (TraceStep n m V TS)) (p : Fin n) : ℕ :=
  (tr.filter (fun e => e.proc == p && e.event.isInvokeGetTS)).length

/-- `countInvokeGetTS` is additive over trace concatenation. -/
theorem countInvokeGetTS_append (tr₁ tr₂ : List (TraceStep n m V TS)) (p : Fin n) :
    countInvokeGetTS (tr₁ ++ tr₂) p = countInvokeGetTS tr₁ p + countInvokeGetTS tr₂ p := by
  simp [countInvokeGetTS, List.filter_append]

/-- A `P`-only execution emits zero `invokeGetTS` events for any process `p ∉ P`. -/
theorem countInvokeGetTS_eq_zero_of_not_mem (sys : TimestampSys n m V S TS Choice)
    (C : Config n m V S) {P : Finset (Fin n)} {σ : ResolvedSched n Choice}
    (hP : OnlyIn P σ) {p : Fin n} (hp : p ∉ P) :
    countInvokeGetTS (sys.trace C σ) p = 0 := by
  induction σ generalizing C with
  | nil => rfl
  | cons st σ ih =>
      rw [OnlyIn_cons] at hP
      have hne : st.1 ≠ p := fun heq => hp (heq ▸ hP.1)
      have hbeq : (st.1 == p) = false := beq_eq_false_iff_ne.2 hne
      simp only [countInvokeGetTS, trace, List.filter_cons, traceOne, hbeq, Bool.false_and]
      exact ih (sys.execOne C st) hP.2

/-- A block-write performs write operations on `B` and preserves `ValidGetTSCount` whenever its
trace contains no `invokeGetTS` events (in particular, poised write steps never invoke `getTS`,
or equivalently `ValidGetTSCount` holds for the individual `π_{B_i} ++ σ_i` branches). -/
theorem validGetTSCount_of_disjoint_merge (sys : TimestampSys n m V S TS Choice)
    {limit : Option ℕ} {σ₀ π₀ σ₁ π₁ σ₂ π₂ : ResolvedSched n Choice}
    {B₀ U₀ B₁ U₁ B₂ : Finset (Fin n)}
    (hB0U0 : Disjoint B₀ U₀) (hB0B1 : Disjoint B₀ B₁) (hB0U1 : Disjoint B₀ U₁)
    (hB0B2 : Disjoint B₀ B₂) (hU0B1 : Disjoint U₀ B₁) (hU0U1 : Disjoint U₀ U₁)
    (hU0B2 : Disjoint U₀ B₂) (_hB1U1 : Disjoint B₁ U₁) (hB1B2 : Disjoint B₁ B₂)
    (hU1B2 : Disjoint U₁ B₂)
    (hP0 : OnlyIn B₀ π₀) (hS0 : OnlyIn U₀ σ₁) (hP1 : OnlyIn B₁ π₁)
    (hS1 : OnlyIn U₁ σ₂) (hP2 : OnlyIn B₂ π₂)
    (hv0 : sys.ValidGetTSCount limit (σ₀ ++ π₀ ++ σ₁))
    (hv1 : sys.ValidGetTSCount limit (σ₀ ++ π₁ ++ σ₂))
    (hv2 : sys.ValidGetTSCount limit (σ₀ ++ π₂))
    (htr_π0 : sys.trace (sys.exec sys.initConfig σ₀) π₀ =
      sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁ ++ σ₂)) π₀)
    (htr_σ1 : sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀)) σ₁ =
      sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁ ++ σ₂ ++ π₀)) σ₁)
    (htr_π1 : sys.trace (sys.exec sys.initConfig σ₀) π₁ =
      sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀ ++ σ₁)) π₁)
    (htr_σ2 : sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁)) σ₂ =
      sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀ ++ σ₁ ++ π₁)) σ₂)
    (htr_π2A : sys.trace (sys.exec sys.initConfig σ₀) π₂ =
      sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀ ++ σ₁ ++ π₁ ++ σ₂)) π₂)
    (htr_π2B : sys.trace (sys.exec sys.initConfig σ₀) π₂ =
      sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁ ++ σ₂ ++ π₀ ++ σ₁)) π₂) :
    sys.ValidGetTSCount limit (σ₀ ++ π₀ ++ σ₁ ++ π₁ ++ σ₂ ++ π₂) ∧
    sys.ValidGetTSCount limit (σ₀ ++ π₁ ++ σ₂ ++ π₀ ++ σ₁ ++ π₂) := by
  cases limit with
  | none => exact ⟨trivial, trivial⟩
  | some k =>
      simp only [ValidGetTSCount] at hv0 hv1 hv2 ⊢
      have boundA : ∀ p, countInvokeGetTS (sys.trace sys.initConfig
          (σ₀ ++ π₀ ++ σ₁ ++ π₁ ++ σ₂ ++ π₂)) p ≤ k := by
        intro p
        have h0 := hv0 p; have h1 := hv1 p; have h2 := hv2 p
        change countInvokeGetTS _ p ≤ k at h0 h1 h2
        rw [trace_append, trace_append, countInvokeGetTS_append, countInvokeGetTS_append] at h0 h1
        rw [trace_append, countInvokeGetTS_append] at h2
        repeat rw [trace_append, countInvokeGetTS_append]
        rw [← htr_π1, ← htr_σ2, ← htr_π2A]
        by_cases hpB0 : p ∈ B₀
        · rw [sys.countInvokeGetTS_eq_zero_of_not_mem _ hS0 (Finset.disjoint_left.1 hB0U0 hpB0),
              sys.countInvokeGetTS_eq_zero_of_not_mem _ hP1 (Finset.disjoint_left.1 hB0B1 hpB0),
              sys.countInvokeGetTS_eq_zero_of_not_mem _ hS1 (Finset.disjoint_left.1 hB0U1 hpB0),
              sys.countInvokeGetTS_eq_zero_of_not_mem _ hP2 (Finset.disjoint_left.1 hB0B2 hpB0)]
          omega
        · by_cases hpU0 : p ∈ U₀
          · rw [sys.countInvokeGetTS_eq_zero_of_not_mem _ hP1 (Finset.disjoint_left.1 hU0B1 hpU0),
                sys.countInvokeGetTS_eq_zero_of_not_mem _ hS1 (Finset.disjoint_left.1 hU0U1 hpU0),
                sys.countInvokeGetTS_eq_zero_of_not_mem _ hP2 (Finset.disjoint_left.1 hU0B2 hpU0)]
            omega
          · by_cases hpB1 : p ∈ B₁
            · rw [sys.countInvokeGetTS_eq_zero_of_not_mem _ hP0 hpB0,
                  sys.countInvokeGetTS_eq_zero_of_not_mem _ hS0 hpU0,
                  sys.countInvokeGetTS_eq_zero_of_not_mem _ hP2 (Finset.disjoint_left.1 hB1B2 hpB1)]
              omega
            · by_cases hpU1 : p ∈ U₁
              · rw [sys.countInvokeGetTS_eq_zero_of_not_mem _ hP0 hpB0,
                    sys.countInvokeGetTS_eq_zero_of_not_mem _ hS0 hpU0,
                    sys.countInvokeGetTS_eq_zero_of_not_mem _ hP2 (Finset.disjoint_left.1 hU1B2 hpU1)]
                omega
              · rw [sys.countInvokeGetTS_eq_zero_of_not_mem _ hP0 hpB0,
                    sys.countInvokeGetTS_eq_zero_of_not_mem _ hS0 hpU0,
                    sys.countInvokeGetTS_eq_zero_of_not_mem _ hP1 hpB1,
                    sys.countInvokeGetTS_eq_zero_of_not_mem _ hS1 hpU1]
                omega
      have boundB : ∀ p, countInvokeGetTS (sys.trace sys.initConfig
          (σ₀ ++ π₁ ++ σ₂ ++ π₀ ++ σ₁ ++ π₂)) p ≤ k := by
        intro p
        have h0 := hv0 p; have h1 := hv1 p; have h2 := hv2 p
        change countInvokeGetTS _ p ≤ k at h0 h1 h2
        rw [trace_append, trace_append, countInvokeGetTS_append, countInvokeGetTS_append] at h0 h1
        rw [trace_append, countInvokeGetTS_append] at h2
        repeat rw [trace_append, countInvokeGetTS_append]
        rw [← htr_π0, ← htr_σ1, ← htr_π2B]
        by_cases hpB0 : p ∈ B₀
        · rw [sys.countInvokeGetTS_eq_zero_of_not_mem _ hS0 (Finset.disjoint_left.1 hB0U0 hpB0),
              sys.countInvokeGetTS_eq_zero_of_not_mem _ hP1 (Finset.disjoint_left.1 hB0B1 hpB0),
              sys.countInvokeGetTS_eq_zero_of_not_mem _ hS1 (Finset.disjoint_left.1 hB0U1 hpB0),
              sys.countInvokeGetTS_eq_zero_of_not_mem _ hP2 (Finset.disjoint_left.1 hB0B2 hpB0)]
          omega
        · by_cases hpU0 : p ∈ U₀
          · rw [sys.countInvokeGetTS_eq_zero_of_not_mem _ hP1 (Finset.disjoint_left.1 hU0B1 hpU0),
                sys.countInvokeGetTS_eq_zero_of_not_mem _ hS1 (Finset.disjoint_left.1 hU0U1 hpU0),
                sys.countInvokeGetTS_eq_zero_of_not_mem _ hP2 (Finset.disjoint_left.1 hU0B2 hpU0)]
            omega
          · by_cases hpB1 : p ∈ B₁
            · rw [sys.countInvokeGetTS_eq_zero_of_not_mem _ hP0 hpB0,
                  sys.countInvokeGetTS_eq_zero_of_not_mem _ hS0 hpU0,
                  sys.countInvokeGetTS_eq_zero_of_not_mem _ hP2 (Finset.disjoint_left.1 hB1B2 hpB1)]
              omega
            · by_cases hpU1 : p ∈ U₁
              · rw [sys.countInvokeGetTS_eq_zero_of_not_mem _ hP0 hpB0,
                    sys.countInvokeGetTS_eq_zero_of_not_mem _ hS0 hpU0,
                    sys.countInvokeGetTS_eq_zero_of_not_mem _ hP2 (Finset.disjoint_left.1 hU1B2 hpU1)]
                omega
              · rw [sys.countInvokeGetTS_eq_zero_of_not_mem _ hP0 hpB0,
                    sys.countInvokeGetTS_eq_zero_of_not_mem _ hS0 hpU0,
                    sys.countInvokeGetTS_eq_zero_of_not_mem _ hP1 hpB1,
                    sys.countInvokeGetTS_eq_zero_of_not_mem _ hS1 hpU1]
                omega
      exact ⟨boundA, boundB⟩

/-- **Inline `Lemma 2.1` (Ellen–Fatourou–Ruppert 2008 / HelmiHPW11 Section 2):**
In any non-deterministic solo-terminating timestamp implementation (`LongLived` or `OneShot`),
let `C = exec initConfig σ₀` be a reachable configuration and let `B₀, B₁, B₂, U₀, U₁` be
pairwise disjoint process sets where `π₀, π₁, π₂` are block-writes by `B₀, B₁, B₂` covering `R`.
Then either:
- every valid `U₀`-only execution from `exec C π₀` containing a complete `getTS()` writes outside
  `R`, OR
- every valid `U₁`-only execution from `exec C π₁` containing a complete `getTS()` writes outside
  `R`. -/
theorem lemma_2_1_covering_write_outside {limit : Option ℕ}
    (impl : TimestampImpl n m V S TS Choice limit)
    {σ₀ π₀ π₁ π₂ : ResolvedSched n Choice}
    {B₀ B₁ B₂ U₀ U₁ : Finset (Fin n)} {R : Finset (Fin m)}
    (hv_π2 : impl.sys.ValidGetTSCount limit (σ₀ ++ π₂))
    (hB0B1 : Disjoint B₀ B₁) (hB0B2 : Disjoint B₀ B₂) (hB0U0 : Disjoint B₀ U₀)
    (hB0U1 : Disjoint B₀ U₁) (hB1B2 : Disjoint B₁ B₂) (hB1U0 : Disjoint B₁ U₀)
    (hB1U1 : Disjoint B₁ U₁) (hB2U0 : Disjoint B₂ U₀) (hB2U1 : Disjoint B₂ U₁)
    (hU0U1 : Disjoint U₀ U₁)
    (hbw₀ : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig σ₀) B₀ R π₀)
    (hbw₁ : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig σ₀) B₁ R π₁)
    (hbw₂ : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig σ₀) B₂ R π₂) :
    (∀ σ : ResolvedSched n Choice,
      OnlyIn U₀ σ →
      impl.sys.ValidGetTSCount limit (σ₀ ++ π₀ ++ σ) →
      impl.sys.HasCompleteGetTS (impl.sys.exec impl.sys.initConfig (σ₀ ++ π₀)) σ →
      ¬ impl.sys.WritesOnlyIn (impl.sys.exec impl.sys.initConfig (σ₀ ++ π₀)) R σ) ∨
    (∀ σ : ResolvedSched n Choice,
      OnlyIn U₁ σ →
      impl.sys.ValidGetTSCount limit (σ₀ ++ π₁ ++ σ) →
      impl.sys.HasCompleteGetTS (impl.sys.exec impl.sys.initConfig (σ₀ ++ π₁)) σ →
      ¬ impl.sys.WritesOnlyIn (impl.sys.exec impl.sys.initConfig (σ₀ ++ π₁)) R σ) := by
  set sys := impl.sys
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨σ₁, hU0, hvA0, ⟨g₀, hq₀⟩, hw0⟩, ⟨σ₂, hU1, hvB0, ⟨g₁, hq₁⟩, hw1⟩⟩ := hnot
  set C := sys.exec sys.initConfig σ₀
  have hwo_π0 : sys.WritesOnlyIn C R π₀ :=
    (sys.blockWrite_obliterates (P := ∅) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hbw₀).2
  have hwo_π1 : sys.WritesOnlyIn C R π₁ :=
    (sys.blockWrite_obliterates (P := ∅) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hbw₁).2
  have hw0' : sys.WritesOnlyIn (sys.exec C π₀) R σ₁ := by simpa [C] using hw0
  have hw1' : sys.WritesOnlyIn (sys.exec C π₁) R σ₂ := by simpa [C] using hw1
  -- Step 1: In branch A (`π₀ σ₁ π₁ σ₂`), after `π₀ σ₁`, registers outside `R` and states on
  -- `U₁ ∪ B₁` match `C`.
  have hind_A1 : IndistOutside (U₁ ∪ B₁) R C (sys.exec C (π₀ ++ σ₁)) := by
    constructor
    · intro r hr
      rw [exec_append, sys.exec_reg_of_writesOnlyIn _ hw0' hr,
          sys.exec_reg_of_writesOnlyIn _ hwo_π0 hr]
    · intro q hq
      rcases Finset.mem_union.1 hq with hqU1 | hqB1
      · rw [exec_append,
            sys.exec_state_of_not_mem _ hU0 (Finset.disjoint_right.1 hU0U1 hqU1),
            sys.exec_state_of_not_mem _ hbw₀.onlyInB (Finset.disjoint_right.1 hB0U1 hqU1)]
      · rw [exec_append,
            sys.exec_state_of_not_mem _ hU0 (Finset.disjoint_left.1 hB1U0 hqB1),
            sys.exec_state_of_not_mem _ hbw₀.onlyInB (Finset.disjoint_right.1 hB0B1 hqB1)]
  have hbw₁_ob := sys.blockWrite_obliterates hind_A1 hbw₁
  have hind_A2 : Indist (U₁ ∪ B₁) (sys.exec C π₁) (sys.exec C (π₀ ++ σ₁ ++ π₁)) := by
    simpa [exec_append] using hbw₁_ob.1
  have hσ2_A := hind_A2.exec_and_trace sys (OnlyIn_mono Finset.subset_union_left hU1)
  -- Step 2: Symmetrically in branch B (`π₁ σ₂ π₀ σ₁`).
  have hind_B1 : IndistOutside (U₀ ∪ B₀) R C (sys.exec C (π₁ ++ σ₂)) := by
    constructor
    · intro r hr
      rw [exec_append, sys.exec_reg_of_writesOnlyIn _ hw1' hr,
          sys.exec_reg_of_writesOnlyIn _ hwo_π1 hr]
    · intro q hq
      rcases Finset.mem_union.1 hq with hqU0 | hqB0
      · rw [exec_append,
            sys.exec_state_of_not_mem _ hU1 (Finset.disjoint_left.1 hU0U1 hqU0),
            sys.exec_state_of_not_mem _ hbw₁.onlyInB (Finset.disjoint_right.1 hB1U0 hqU0)]
      · rw [exec_append,
            sys.exec_state_of_not_mem _ hU1 (Finset.disjoint_left.1 hB0U1 hqB0),
            sys.exec_state_of_not_mem _ hbw₁.onlyInB (Finset.disjoint_left.1 hB0B1 hqB0)]
  have hbw₀_ob := sys.blockWrite_obliterates hind_B1 hbw₀
  have hind_B2 : Indist (U₀ ∪ B₀) (sys.exec C π₀) (sys.exec C (π₁ ++ σ₂ ++ π₀)) := by
    simpa [exec_append] using hbw₀_ob.1
  have hσ1_B := hind_B2.exec_and_trace sys (OnlyIn_mono Finset.subset_union_left hU0)
  -- Step 3: Show `C_A_pre = exec C (π₀ σ₁ π₁ σ₂)` and `C_B_pre = exec C (π₁ σ₂ π₀ σ₁)` agree on
  -- ALL process local states and ALL registers outside `R`.
  have hw1_A : sys.WritesOnlyIn (sys.exec C (π₀ ++ σ₁ ++ π₁)) R σ₂ := by
    unfold WritesOnlyIn
    rw [← hσ2_A.2]
    exact hw1'
  have hw0_B : sys.WritesOnlyIn (sys.exec C (π₁ ++ σ₂ ++ π₀)) R σ₁ := by
    unfold WritesOnlyIn
    rw [← hσ1_B.2]
    exact hw0'
  have hbw₁_A : sys.IsBlockWrite (sys.exec C (π₀ ++ σ₁)) B₁ R π₁ :=
    hbw₁.of_state_eq fun q hq => hind_A1.2 q (Finset.mem_union_right U₁ hq)
  have hbw₀_B : sys.IsBlockWrite (sys.exec C (π₁ ++ σ₂)) B₀ R π₀ :=
    hbw₀.of_state_eq fun q hq => hind_B1.2 q (Finset.mem_union_right U₀ hq)
  have hwo_π1_A : sys.WritesOnlyIn (sys.exec C (π₀ ++ σ₁)) R π₁ :=
    (sys.blockWrite_obliterates (P := ∅) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hbw₁_A).2
  have hwo_π0_B : sys.WritesOnlyIn (sys.exec C (π₁ ++ σ₂)) R π₀ :=
    (sys.blockWrite_obliterates (P := ∅) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hbw₀_B).2
  have hpre_eq : IndistOutside (Finset.univ ∪ B₂) R
      (sys.exec C (π₀ ++ σ₁ ++ π₁ ++ σ₂)) (sys.exec C (π₁ ++ σ₂ ++ π₀ ++ σ₁)) := by
    constructor
    · intro r hr
      rw [exec_append, sys.exec_reg_of_writesOnlyIn _ hw1_A hr,
          exec_append, sys.exec_reg_of_writesOnlyIn _ hwo_π1_A hr,
          exec_append, sys.exec_reg_of_writesOnlyIn _ hw0' hr,
          sys.exec_reg_of_writesOnlyIn _ hwo_π0 hr,
          exec_append, sys.exec_reg_of_writesOnlyIn _ hw0_B hr,
          exec_append, sys.exec_reg_of_writesOnlyIn _ hwo_π0_B hr,
          exec_append, sys.exec_reg_of_writesOnlyIn _ hw1' hr,
          sys.exec_reg_of_writesOnlyIn _ hwo_π1 hr]
    · intro q _
      by_cases hqU0 : q ∈ U₀
      · have hqB1 : q ∉ B₁ := Finset.disjoint_right.1 hB1U0 hqU0
        have hqU1 : q ∉ U₁ := Finset.disjoint_left.1 hU0U1 hqU0
        rw [exec_append, sys.exec_state_of_not_mem _ hU1 hqU1,
            exec_append, sys.exec_state_of_not_mem _ hbw₁.onlyInB hqB1]
        have hst := hσ1_B.1.2 q (Finset.mem_union_left B₀ hqU0)
        simpa [exec_append] using hst
      · by_cases hqB0 : q ∈ B₀
        · have hqB1 : q ∉ B₁ := Finset.disjoint_left.1 hB0B1 hqB0
          have hqU1 : q ∉ U₁ := Finset.disjoint_left.1 hB0U1 hqB0
          rw [exec_append, sys.exec_state_of_not_mem _ hU1 hqU1,
              exec_append, sys.exec_state_of_not_mem _ hbw₁.onlyInB hqB1,
              exec_append, sys.exec_state_of_not_mem _ hU0 hqU0,
              exec_append, sys.exec_state_of_not_mem _ hU0 hqU0]
          exact hind_B2.2 q (Finset.mem_union_right U₀ hqB0)
        · by_cases hqU1 : q ∈ U₁
          · symm
            rw [exec_append, sys.exec_state_of_not_mem _ hU0 hqU0,
                exec_append, sys.exec_state_of_not_mem _ hbw₀.onlyInB hqB0]
            have hst := hσ2_A.1.2 q (Finset.mem_union_left B₁ hqU1)
            simpa [exec_append] using hst
          · by_cases hqB1 : q ∈ B₁
            · rw [exec_append, sys.exec_state_of_not_mem _ hU1 hqU1]
              symm
              rw [exec_append, sys.exec_state_of_not_mem _ hU0 hqU0,
                  exec_append, sys.exec_state_of_not_mem _ hbw₀.onlyInB hqB0,
                  exec_append, sys.exec_state_of_not_mem _ hU1 hqU1]
              exact hind_A2.2 q (Finset.mem_union_right U₁ hqB1)
            · repeat rw [exec_append]
              rw [sys.exec_state_of_not_mem _ hU1 hqU1,
                  sys.exec_state_of_not_mem _ hbw₁.onlyInB hqB1,
                  sys.exec_state_of_not_mem _ hU0 hqU0,
                  sys.exec_state_of_not_mem _ hbw₀.onlyInB hqB0,
                  sys.exec_state_of_not_mem _ hU0 hqU0,
                  sys.exec_state_of_not_mem _ hbw₀.onlyInB hqB0,
                  sys.exec_state_of_not_mem _ hU1 hqU1,
                  sys.exec_state_of_not_mem _ hbw₁.onlyInB hqB1]
  -- Step 4: Block-write `π₂` obliterates `R`, producing literal equality `C_A = C_B`.
  have hstB2_A : ∀ q ∈ B₂, (sys.exec C (π₀ ++ σ₁ ++ π₁ ++ σ₂)).state q = C.state q := by
    intro q hq
    repeat rw [exec_append]
    rw [sys.exec_state_of_not_mem _ hU1 (Finset.disjoint_left.1 hB2U1 hq),
        sys.exec_state_of_not_mem _ hbw₁.onlyInB (Finset.disjoint_right.1 hB1B2 hq),
        sys.exec_state_of_not_mem _ hU0 (Finset.disjoint_left.1 hB2U0 hq),
        sys.exec_state_of_not_mem _ hbw₀.onlyInB (Finset.disjoint_right.1 hB0B2 hq)]
  have hbw₂_A : sys.IsBlockWrite (sys.exec C (π₀ ++ σ₁ ++ π₁ ++ σ₂)) B₂ R π₂ :=
    hbw₂.of_state_eq fun q hq => (hstB2_A q hq).symm
  have hfinal_ind := (sys.blockWrite_obliterates hpre_eq hbw₂_A).1
  set schedA := σ₀ ++ π₀ ++ σ₁ ++ π₁ ++ σ₂ ++ π₂
  set schedB := σ₀ ++ π₁ ++ σ₂ ++ π₀ ++ σ₁ ++ π₂
  have hCA_eq_CB : sys.exec sys.initConfig schedA = sys.exec sys.initConfig schedB := by
    have hA : sys.exec sys.initConfig schedA =
        sys.exec (sys.exec C (π₀ ++ σ₁ ++ π₁ ++ σ₂)) π₂ := by
      simp [schedA, C, List.append_assoc]
    have hB : sys.exec sys.initConfig schedB =
        sys.exec (sys.exec C (π₁ ++ σ₂ ++ π₀ ++ σ₁)) π₂ := by
      simp [schedB, C, List.append_assoc]
    rw [hA, hB]
    cases hL : sys.exec (sys.exec C (π₀ ++ σ₁ ++ π₁ ++ σ₂)) π₂ with
    | mk sL rL =>
      cases hR : sys.exec (sys.exec C (π₁ ++ σ₂ ++ π₀ ++ σ₁)) π₂ with
      | mk sR rR =>
        rw [hL, hR] at hfinal_ind
        congr 1
        · funext q; exact hfinal_ind.2 q (Finset.mem_union_left B₂ (Finset.mem_univ q))
        · exact hfinal_ind.1
  -- Step 5: Verify `ValidGetTSCount` on `schedA` and `schedB`.
  have htrace_bw_eq : ∀ {C₁ C₂ : Config n m V S} {B : Finset (Fin n)} {π : ResolvedSched n Choice},
      (π.map Prod.fst).Nodup → OnlyIn B π →
      (∀ q ∈ B, C₁.state q = C₂.state q) →
      (∀ st ∈ π, ∃ r ∈ R, sys.PoisedWrite C₁ st.1 st.2 r) →
      sys.trace C₁ π = sys.trace C₂ π := by
    intro C₁ C₂ B π hnd hB hstB hpw
    induction π generalizing C₁ C₂ with
    | nil => rfl
    | cons st π ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        rw [OnlyIn_cons] at hB
        obtain ⟨r₀, _, v₀, hop₀⟩ := hpw st List.mem_cons_self
        have hst1 := hstB st.1 hB.1
        have htr1 : sys.traceOne C₁ st = sys.traceOne C₂ st := by simp [traceOne, hst1]
        have hone := sys.execOne_poisedWrite_eq hst1 hop₀
        have hstB' : ∀ q ∈ B, (sys.execOne C₁ st).state q = (sys.execOne C₂ st).state q := by
          intro q hq
          by_cases hqs : q = st.1
          · subst hqs; exact hone.1
          · rw [sys.execOne_state_ne C₁ st hqs, sys.execOne_state_ne C₂ st hqs]; exact hstB q hq
        have hpw' : ∀ x ∈ π, ∃ r ∈ R, sys.PoisedWrite (sys.execOne C₁ st) x.1 x.2 r := by
          intro x hx
          have hne : x.1 ≠ st.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hx)
          obtain ⟨r, hrR, v, hop⟩ := hpw x (List.mem_cons_of_mem st hx)
          exact ⟨r, hrR, v, by rwa [sys.execOne_state_ne C₁ st hne]⟩
        simp [trace, htr1, ih hnd.2 hB.2 hstB' hpw']
  have htr_π0 : sys.trace C π₀ = sys.trace (sys.exec C (π₁ ++ σ₂)) π₀ :=
    htrace_bw_eq hbw₀.nodupProcs hbw₀.onlyInB
      (fun q hq => hind_B1.2 q (Finset.mem_union_right U₀ hq)) hbw₀.writesInR
  have htr_π1 : sys.trace C π₁ = sys.trace (sys.exec C (π₀ ++ σ₁)) π₁ :=
    htrace_bw_eq hbw₁.nodupProcs hbw₁.onlyInB
      (fun q hq => hind_A1.2 q (Finset.mem_union_right U₁ hq)) hbw₁.writesInR
  have htr_π2A : sys.trace C π₂ = sys.trace (sys.exec C (π₀ ++ σ₁ ++ π₁ ++ σ₂)) π₂ :=
    htrace_bw_eq hbw₂.nodupProcs hbw₂.onlyInB (fun q hq => (hstB2_A q hq).symm) hbw₂.writesInR
  have hstB2_B : ∀ q ∈ B₂, (sys.exec C (π₁ ++ σ₂ ++ π₀ ++ σ₁)).state q = C.state q := by
    intro q hq
    rw [← hpre_eq.2 q (Finset.mem_union_left B₂ (Finset.mem_univ q))]
    exact hstB2_A q hq
  have htr_π2B : sys.trace C π₂ = sys.trace (sys.exec C (π₁ ++ σ₂ ++ π₀ ++ σ₁)) π₂ :=
    htrace_bw_eq hbw₂.nodupProcs hbw₂.onlyInB (fun q hq => (hstB2_B q hq).symm) hbw₂.writesInR
  have hvalidAB : sys.ValidGetTSCount limit schedA ∧ sys.ValidGetTSCount limit schedB := by
    apply sys.validGetTSCount_of_disjoint_merge hB0U0 hB0B1 hB0U1 hB0B2 hB1U0.symm hU0U1
      hB2U0.symm hB1U1 hB1B2 hB2U1.symm hbw₀.onlyInB hU0 hbw₁.onlyInB hU1 hbw₂.onlyInB
      hvA0 hvB0 hv_π2
    · simpa [C, exec_append] using htr_π0
    · simpa [C, exec_append] using hσ1_B.2
    · simpa [C, exec_append] using htr_π1
    · simpa [C, exec_append] using hσ2_A.2
    · simpa [C, exec_append] using htr_π2A
    · simpa [C, exec_append] using htr_π2B
  -- Step 6: Run `compare(g₀.ts, g₁.ts)` from `C_A = C_B` by quiescent process `g₀.proc ∈ U₀`.
  have hg0_in_U0 : g₀.proc ∈ U₀ := by
    have hmem : (sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀)) σ₁)[g₀.retIdx]'g₀.hret_lt ∈
        sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀)) σ₁ := List.getElem_mem _
    -- Every trace entry comes from a step of `σ₁`, hence its `proc` is in `U₀`.
    have htr_in : ∀ (C' : Config n m V S) (σ : ResolvedSched n Choice),
        OnlyIn U₀ σ → ∀ e ∈ sys.trace C' σ, e.proc ∈ U₀ := by
      intro C' σ hO
      induction σ generalizing C' with
      | nil => intro _ h; cases h
      | cons st σ ih =>
          rw [OnlyIn_cons] at hO
          intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact hO.1
          · exact ih (sys.execOne C' st) hO.2 e he
    have := htr_in _ _ hU0 _ hmem
    rwa [g₀.hret_ev.1] at this
  have hquiesc_A : sys.isQuiescent ((sys.exec sys.initConfig schedA).state g₀.proc) := by
    have hst : (sys.exec sys.initConfig schedA).state g₀.proc =
        (sys.exec (sys.exec sys.initConfig (σ₀ ++ π₀)) σ₁).state g₀.proc := by
      simp only [schedA, exec_append]
      rw [sys.exec_state_of_not_mem _ hbw₂.onlyInB (Finset.disjoint_right.1 hB2U0 hg0_in_U0),
          sys.exec_state_of_not_mem _ hU1 (Finset.disjoint_left.1 hU0U1 hg0_in_U0),
          sys.exec_state_of_not_mem _ hbw₁.onlyInB (Finset.disjoint_right.1 hB1U0 hg0_in_U0)]
    rw [hst]
    dsimp only [sys]
    exact hq₀
  obtain ⟨τ, hτ_only, hvA_τ, c_τ, _, hct1, hct2⟩ :=
    impl.solo_compare schedA hvalidAB.1 g₀.proc g₀.ts g₁.ts hquiesc_A
  -- Check `ValidGetTSCount` on `schedB ++ τ`: `τ` has identical trace from `C_A = C_B` and zero
  -- `getTS` invocations (or bounded by the same `ValidGetTSCount` argument).
  -- Actually `compare` from `C_B` can have `ValidGetTSCount` verified directly because `c_τ`
  -- runs from `C_A = C_B` with `OnlyIn {g₀.proc} τ`:
  have hvalidB_τ : sys.ValidGetTSCount limit (schedB ++ τ) := by
    cases limit with
    | none => trivial
    | some k =>
        intro p
        have hvA_p := hvA_τ p
        have hvB_p := hvalidAB.2 p
        change countInvokeGetTS _ p ≤ k at hvA_p hvB_p ⊢
        rw [trace_append, countInvokeGetTS_append] at hvA_p ⊢
        rw [← hCA_eq_CB]
        by_cases hpg : p = g₀.proc
        · subst hpg
          -- On `g₀.proc ∈ U₀`, `countInvokeGetTS` on `schedA` equals `countInvokeGetTS` on `schedB`!
          have hcnt_eq : countInvokeGetTS (sys.trace sys.initConfig schedA) g₀.proc =
              countInvokeGetTS (sys.trace sys.initConfig schedB) g₀.proc := by
            simp only [schedA, schedB]
            repeat rw [trace_append, countInvokeGetTS_append]
            have hσ1_eq : sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀)) σ₁ =
                sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁ ++ σ₂ ++ π₀)) σ₁ := by
              simpa [C, exec_append] using hσ1_B.2
            rw [← hσ1_eq,
                sys.countInvokeGetTS_eq_zero_of_not_mem _ hbw₀.onlyInB
                  (Finset.disjoint_right.1 hB0U0 hg0_in_U0),
                sys.countInvokeGetTS_eq_zero_of_not_mem _ hbw₁.onlyInB
                  (Finset.disjoint_right.1 hB1U0 hg0_in_U0),
                sys.countInvokeGetTS_eq_zero_of_not_mem _ hU1
                  (Finset.disjoint_left.1 hU0U1 hg0_in_U0),
                sys.countInvokeGetTS_eq_zero_of_not_mem _ hbw₂.onlyInB
                  (Finset.disjoint_right.1 hB2U0 hg0_in_U0),
                sys.countInvokeGetTS_eq_zero_of_not_mem _ hbw₁.onlyInB
                  (Finset.disjoint_right.1 hB1U0 hg0_in_U0),
                sys.countInvokeGetTS_eq_zero_of_not_mem _ hU1
                  (Finset.disjoint_left.1 hU0U1 hg0_in_U0),
                sys.countInvokeGetTS_eq_zero_of_not_mem _ hbw₀.onlyInB
                  (Finset.disjoint_right.1 hB0U0 hg0_in_U0),
                sys.countInvokeGetTS_eq_zero_of_not_mem _ hbw₂.onlyInB
                  (Finset.disjoint_right.1 hB2U0 hg0_in_U0)]
          dsimp only [sys] at hvA_p hcnt_eq ⊢
          omega
        · have cτ0 : countInvokeGetTS (sys.trace (sys.exec sys.initConfig schedA) τ) p = 0 :=
            sys.countInvokeGetTS_eq_zero_of_not_mem _ hτ_only (by simpa using hpg)
          omega
  -- Step 7: Embed `g₀`, `g₁`, and `c_τ` into `schedA ++ τ` (`g₀ → g₁`) and `schedB ++ τ` (`g₁ → g₀`).
  have htrA_split : sys.trace sys.initConfig (schedA ++ τ) =
      (sys.trace sys.initConfig (σ₀ ++ π₀) ++
        sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀)) σ₁) ++
      (sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀ ++ σ₁)) π₁ ++
        sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀ ++ σ₁ ++ π₁)) σ₂ ++
        sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀ ++ σ₁ ++ π₁ ++ σ₂)) π₂ ++
        sys.trace (sys.exec sys.initConfig schedA) τ) := by
    simp [schedA, List.append_assoc]
  have htrA_split2 : sys.trace sys.initConfig (schedA ++ τ) =
      (sys.trace sys.initConfig (σ₀ ++ π₀ ++ σ₁ ++ π₁) ++
        sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀ ++ σ₁ ++ π₁)) σ₂) ++
      (sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀ ++ σ₁ ++ π₁ ++ σ₂)) π₂ ++
        sys.trace (sys.exec sys.initConfig schedA) τ) := by
    simp [schedA, List.append_assoc]
  have htrA_split3 : sys.trace sys.initConfig (schedA ++ τ) =
      sys.trace sys.initConfig schedA ++ sys.trace (sys.exec sys.initConfig schedA) τ := by
    simp
  -- Transport `g₁` along `hσ2_A.2`.
  have hg1_eqA : sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁)) σ₂ =
      sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀ ++ σ₁ ++ π₁)) σ₂ := by
    simpa [C, exec_append] using hσ2_A.2
  let g0_A : CompleteGetTS n m V TS (sys.trace sys.initConfig (schedA ++ τ)) :=
    (g₀.shift (tr₁ := sys.trace sys.initConfig (σ₀ ++ π₀))).cast htrA_split.symm
  let g1_A' : CompleteGetTS n m V TS
      (sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀ ++ σ₁ ++ π₁)) σ₂) :=
    g₁.cast hg1_eqA
  let g1_A : CompleteGetTS n m V TS (sys.trace sys.initConfig (schedA ++ τ)) :=
    (g1_A'.shift (tr₁ := sys.trace sys.initConfig (σ₀ ++ π₀ ++ σ₁ ++ π₁))).cast htrA_split2.symm
  let c_A : CompleteCompare n m V TS (sys.trace sys.initConfig (schedA ++ τ)) :=
    c_τ.shiftLeft.cast htrA_split3.symm
  have hprecA : g0_A.toExecInterval.precedes g1_A.toExecInterval := by
    refine ⟨g0_A.retIdx, rfl, ?_⟩
    have hret_lt := g₀.hret_lt
    simp only [CompleteGetTS.toExecInterval, g0_A, g1_A, g1_A', CompleteGetTS.cast,
      CompleteGetTS.shift, trace_length, List.length_append] at hret_lt ⊢
    omega
  have hc_afterA : g1_A.retIdx < c_A.invIdx := by
    have hlt1 : g₁.retIdx < σ₂.length := by simpa [trace_length] using g₁.hret_lt
    simp only [g1_A, g1_A', c_A, CompleteGetTS.cast, CompleteGetTS.shift, CompleteCompare.cast,
      CompleteCompare.shiftLeft, schedA, trace_length, List.length_append]
    omega
  have hres_true : c_τ.res = true :=
    (impl.correct (schedA ++ τ) hvA_τ g0_A g1_A hprecA c_A hc_afterA).1 hct1 hct2
  -- Symmetrically in `schedB ++ τ`, `g₁ → g₀`, forcing `c_τ.res = false`.
  have htrB_split : sys.trace sys.initConfig (schedB ++ τ) =
      (sys.trace sys.initConfig (σ₀ ++ π₁) ++
        sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁)) σ₂) ++
      (sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁ ++ σ₂)) π₀ ++
        sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁ ++ σ₂ ++ π₀)) σ₁ ++
        sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁ ++ σ₂ ++ π₀ ++ σ₁)) π₂ ++
        sys.trace (sys.exec sys.initConfig schedB) τ) := by
    simp [schedB, List.append_assoc]
  have htrB_split2 : sys.trace sys.initConfig (schedB ++ τ) =
      (sys.trace sys.initConfig (σ₀ ++ π₁ ++ σ₂ ++ π₀) ++
        sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁ ++ σ₂ ++ π₀)) σ₁) ++
      (sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁ ++ σ₂ ++ π₀ ++ σ₁)) π₂ ++
        sys.trace (sys.exec sys.initConfig schedB) τ) := by
    simp [schedB, List.append_assoc]
  have htrB_split3 : sys.trace sys.initConfig (schedB ++ τ) =
      sys.trace sys.initConfig schedB ++ sys.trace (sys.exec sys.initConfig schedB) τ := by
    simp
  have hg0_eqB : sys.trace (sys.exec sys.initConfig (σ₀ ++ π₀)) σ₁ =
      sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁ ++ σ₂ ++ π₀)) σ₁ := by
    simpa [C, exec_append] using hσ1_B.2
  have hc_eqB : sys.trace (sys.exec sys.initConfig schedA) τ =
      sys.trace (sys.exec sys.initConfig schedB) τ := by
    rw [hCA_eq_CB]
  let g1_B : CompleteGetTS n m V TS (sys.trace sys.initConfig (schedB ++ τ)) :=
    (g₁.shift (tr₁ := sys.trace sys.initConfig (σ₀ ++ π₁))).cast htrB_split.symm
  let g0_B' : CompleteGetTS n m V TS
      (sys.trace (sys.exec sys.initConfig (σ₀ ++ π₁ ++ σ₂ ++ π₀)) σ₁) :=
    g₀.cast hg0_eqB
  let g0_B : CompleteGetTS n m V TS (sys.trace sys.initConfig (schedB ++ τ)) :=
    (g0_B'.shift (tr₁ := sys.trace sys.initConfig (σ₀ ++ π₁ ++ σ₂ ++ π₀))).cast htrB_split2.symm
  let c_τB : CompleteCompare n m V TS (sys.trace (sys.exec sys.initConfig schedB) τ) :=
    c_τ.cast hc_eqB
  let c_B : CompleteCompare n m V TS (sys.trace sys.initConfig (schedB ++ τ)) :=
    c_τB.shiftLeft.cast htrB_split3.symm
  have hprecB : g1_B.toExecInterval.precedes g0_B.toExecInterval := by
    refine ⟨g1_B.retIdx, rfl, ?_⟩
    have hret_lt := g₁.hret_lt
    simp only [CompleteGetTS.toExecInterval, g1_B, g0_B, g0_B', CompleteGetTS.cast,
      CompleteGetTS.shift, trace_length, List.length_append] at hret_lt ⊢
    omega
  have hc_afterB : g0_B.retIdx < c_B.invIdx := by
    have hlt0 : g₀.retIdx < σ₁.length := by simpa [trace_length] using g₀.hret_lt
    simp only [g0_B, g0_B', c_B, c_τB, CompleteGetTS.cast, CompleteGetTS.shift,
      CompleteCompare.cast, CompleteCompare.shiftLeft, schedB, trace_length, List.length_append]
    omega
  have hres_false : c_τ.res = false :=
    (impl.correct (schedB ++ τ) hvalidB_τ g1_B g0_B hprecB c_B hc_afterB).2 hct1 hct2
  rw [hres_true] at hres_false
  cases hres_false

end TimestampSys

/-! ## Section 5: Inline ABA-Free Double-Collect `scan` (`0`-BB Linearizability & Wait-Freedom) -/

/-- An atomic write-event history over `m` registers initialized to `initVal`, where at each step
index `t : ℕ` either no write happens (`none`) or a write to register `j : Fin m` sets it to
value `v : V`. -/
abbrev WriteHistory (m : ℕ) (V : Type) := List (Option (Fin m × V))

/-- Memory state of register `j` after executing the first `t` steps of write history `H` starting
from `initVal`. -/
def memAfter {m : ℕ} {V : Type} (initVal : Fin m → V) (H : WriteHistory m V) :
    ℕ → Fin m → V
  | 0, j => initVal j
  | t + 1, j =>
      match H[t]? with
      | some (some (j', v)) => if j = j' then v else memAfter initVal H t j
      | _ => memAfter initVal H t j

/-- An ABA-free write history never writes `initVal j` to register `j` and never writes the same
value twice to the same register `j`. -/
def IsABAFree {m : ℕ} {V : Type} (initVal : Fin m → V) (H : WriteHistory m V) : Prop :=
  (∀ t (ht : t < H.length) j v, H[t]'ht = some (j, v) → v ≠ initVal j) ∧
  (∀ t₁ t₂ (ht₁ : t₁ < H.length) (ht₂ : t₂ < H.length) j v₁ v₂,
    t₁ < t₂ → H[t₁]'ht₁ = some (j, v₁) → H[t₂]'ht₂ = some (j, v₂) → v₁ ≠ v₂)

/-- If no write to register `j` occurs in step indices `t` with `a ≤ t < b`, then `memAfter`
at `b` equals `memAfter` at `a`. -/
theorem memAfter_eq_of_no_write {m : ℕ} {V : Type} (initVal : Fin m → V)
    (H : WriteHistory m V) {j : Fin m} {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ t, a ≤ t → t < b → ∀ v, H[t]? ≠ some (some (j, v))) :
    memAfter initVal H b j = memAfter initVal H a j := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; rfl
  | succ k ih =>
      by_cases hak : a = k + 1
      · subst hak; rfl
      · have hle : a ≤ k := by omega
        have hprev := ih hle (fun t ht1 ht2 v => hno t ht1 (by omega) v)
        simp only [memAfter]
        cases hk : H[k]? with
        | none => exact hprev
        | some opt =>
            cases opt with
            | none => exact hprev
            | some jv =>
                rcases jv with ⟨j', v⟩
                by_cases hj : j = j'
                · subst hj
                  exact False.elim (hno k hle (Nat.lt_succ_self k) v hk)
                · simp [hj, hprev]

/-- Exact characterization of `memAfter initVal H t j`: either it equals `initVal j` (when no
write to `j` occurred before `t`) or it equals the value written at the unique last write to `j`
at some index `w < t`. -/
theorem memAfter_eq_init_or_last_write {m : ℕ} {V : Type} (initVal : Fin m → V)
    (H : WriteHistory m V) (t : ℕ) (j : Fin m) :
    (memAfter initVal H t j = initVal j ∧ ∀ s < t, ∀ v, H[s]? ≠ some (some (j, v))) ∨
    (∃ w < t, ∃ (hw : w < H.length) (v : V),
      H[w]'hw = some (j, v) ∧ memAfter initVal H t j = v ∧
      ∀ s, w < s → s < t → ∀ v', H[s]? ≠ some (some (j, v'))) := by
  induction t with
  | zero =>
      left
      exact ⟨rfl, fun _ h => by omega⟩
  | succ k ih =>
      simp only [memAfter]
      cases hk : H[k]? with
      | none =>
          rcases ih with ⟨hval, hno⟩ | ⟨w, hwk, hw, v, hHw, hval, hlast⟩
          · left
            refine ⟨hval, fun s hs v' hHs => ?_⟩
            by_cases hsk : s = k
            · subst hsk; rw [hk] at hHs; cases hHs
            · exact hno s (by omega) v' hHs
          · right
            refine ⟨w, by omega, hw, v, hHw, hval, fun s hws hsk v' hHs => ?_⟩
            by_cases heq : s = k
            · subst heq; rw [hk] at hHs; cases hHs
            · exact hlast s hws (by omega) v' hHs
      | some opt =>
          cases opt with
          | none =>
              rcases ih with ⟨hval, hno⟩ | ⟨w, hwk, hw, v, hHw, hval, hlast⟩
              · left
                refine ⟨hval, fun s hs v' hHs => ?_⟩
                by_cases hsk : s = k
                · subst hsk; rw [hk] at hHs; cases hHs
                · exact hno s (by omega) v' hHs
              · right
                refine ⟨w, by omega, hw, v, hHw, hval, fun s hws hsk v' hHs => ?_⟩
                by_cases heq : s = k
                · subst heq; rw [hk] at hHs; cases hHs
                · exact hlast s hws (by omega) v' hHs
          | some jv =>
              rcases jv with ⟨j', v⟩
              by_cases hj : j = j'
              · subst hj
                right
                have hk_lt : k < H.length := by
                  by_contra hge
                  have hnone : H[k]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                  rw [hnone] at hk; cases hk
                have hHk : H[k]'hk_lt = some (j, v) := by
                  rw [List.getElem?_eq_getElem hk_lt] at hk
                  exact Option.some.inj hk
                exact ⟨k, Nat.lt_succ_self k, hk_lt, v, hHk, by simp, fun s hs1 hs2 => by omega⟩
              · simp only [hj, ↓reduceIte]
                rcases ih with ⟨hval, hno⟩ | ⟨w, hwk, hw, v₀, hHw, hval, hlast⟩
                · left
                  refine ⟨hval, fun s hs v' hHs => ?_⟩
                  by_cases hsk : s = k
                  · subst hsk
                    rw [hk] at hHs
                    cases hHs
                    exact hj rfl
                  · exact hno s (by omega) v' hHs
                · right
                  refine ⟨w, by omega, hw, v₀, hHw, hval, fun s hws hsk v' hHs => ?_⟩
                  by_cases heq : s = k
                  · subst heq
                    rw [hk] at hHs
                    cases hHs
                    exact hj rfl
                  · exact hlast s hws (by omega) v' hHs

/-- A single collect of registers `0, ..., m - 1` reads register `j` at step index `readIdx j`
within interval `[startIdx, endIdx]`. -/
structure Collect (m : ℕ) where
  -- Step index at which each register `j` is read.
  readIdx : Fin m → ℕ
  -- Interval bounds containing every read of the collect.
  startIdx : ℕ
  endIdx : ℕ
  hbounds : ∀ j : Fin m, startIdx ≤ readIdx j ∧ readIdx j ≤ endIdx

/-- View returned by a collect `c` on history `H`. -/
def Collect.view {m : ℕ} {V : Type} (initVal : Fin m → V) (H : WriteHistory m V)
    (c : Collect m) : Fin m → V :=
  fun j => memAfter initVal H (c.readIdx j) j

/-- **Inline Double-Collect Linearizability (`0`-BB):** In any ABA-free write history `H`, if two
non-overlapping collects `c₁, c₂` (`c₁.endIdx ≤ c₂.startIdx`) return the same view, then EVERY
step index `t*` with `c₁.endIdx ≤ t* ≤ c₂.startIdx` (in particular `t* = c₁.endIdx`) has an
atomic memory snapshot identical to `c₁.view`. -/
theorem doubleCollect_linearizable {m : ℕ} {V : Type} (initVal : Fin m → V)
    (H : WriteHistory m V) (haba : IsABAFree initVal H)
    (c₁ c₂ : Collect m) (_hseq : c₁.endIdx ≤ c₂.startIdx)
    (heq : c₁.view initVal H = c₂.view initVal H)
    (tStar : ℕ) (ht1 : c₁.endIdx ≤ tStar) (ht2 : tStar ≤ c₂.startIdx) :
    memAfter initVal H tStar = c₁.view initVal H := by
  funext j
  have h1j : c₁.readIdx j ≤ tStar := le_trans (c₁.hbounds j).2 ht1
  have h2j : tStar ≤ c₂.readIdx j := le_trans ht2 (c₂.hbounds j).1
  have hval_eq : memAfter initVal H (c₁.readIdx j) j = memAfter initVal H (c₂.readIdx j) j :=
    congrFun heq j
  -- Prove no write to `j` occurs in `[c₁.readIdx j, c₂.readIdx j)`.
  have hno : ∀ s, c₁.readIdx j ≤ s → s < c₂.readIdx j → ∀ v, H[s]? ≠ some (some (j, v)) := by
    intro s hs1 hs2 v hHs
    -- By `memAfter_eq_init_or_last_write` at `c₂.readIdx j`, there is a last write `w ≥ s`.
    rcases memAfter_eq_init_or_last_write initVal H (c₂.readIdx j) j with
      ⟨_, hno2⟩ | ⟨w, hw2, hw_len, vw, hHw, hmem2, hlast2⟩
    · exact hno2 s hs2 v hHs
    · have hs_le_w : s ≤ w := by
        by_contra hlt
        exact hlast2 s (by omega) hs2 v hHs
      have h1_lt_w : c₁.readIdx j ≤ w := le_trans hs1 hs_le_w
      rcases memAfter_eq_init_or_last_write initVal H (c₁.readIdx j) j with
        ⟨hmem1, _⟩ | ⟨w₁, hw1_lt, hw1_len, vw₁, hHw1, hmem1, _⟩
      · have hne := haba.1 w hw_len j vw hHw
        rw [hmem1, hmem2] at hval_eq
        exact hne hval_eq.symm
      · have hne := haba.2 w₁ w hw1_len hw_len j vw₁ vw (by omega) hHw1 hHw
        rw [hmem1, hmem2] at hval_eq
        exact hne hval_eq
  exact memAfter_eq_of_no_write initVal H h1j (fun s hs1 hs2 => hno s hs1 (lt_of_lt_of_le hs2 h2j))

/-- Total number of write steps in write history `H`. -/
def totalWrites {m : ℕ} {V : Type} (H : WriteHistory m V) : ℕ :=
  (H.filter Option.isSome).length

/-- **Inline Double-Collect Wait-Freedom (`0`-BB):** If write history `H` has at most `W` writes,
then among any `W + 2` sequential collects `cs : Fin (W + 2) → Collect m` (`(cs k).endIdx ≤
(cs (k + 1)).startIdx`), there exists `k : Fin (W + 1)` such that `cs k` and `cs (k + 1)` return
identical views (a successful double-collect). -/
theorem doubleCollect_terminates {m W : ℕ} {V : Type} (initVal : Fin m → V)
    (H : WriteHistory m V) (hW : totalWrites H ≤ W)
    (cs : Fin (W + 2) → Collect m)
    (hseq : ∀ k : Fin (W + 1), (cs k.castSucc).endIdx ≤ (cs k.succ).startIdx) :
    ∃ k : Fin (W + 1), (cs k.castSucc).view initVal H = (cs k.succ).view initVal H := by
  by_contra hnot
  push Not at hnot
  -- For each `k : Fin (W + 1)`, pick a write index `f k ∈ Fin H.length` where `H[f k]` writes
  -- to some register `j` strictly inside `[readIdx (cs k) j, readIdx (cs (k+1)) j)`.
  have hex : ∀ k : Fin (W + 1), ∃ idx : Fin H.length, ∃ j : Fin m, ∃ v : V,
      H[idx.1]'idx.2 = some (j, v) ∧
      (cs k.castSucc).readIdx j ≤ idx.1 ∧ idx.1 < (cs k.succ).readIdx j := by
    intro k
    have hne : (cs k.castSucc).view initVal H ≠ (cs k.succ).view initVal H := hnot k
    have hj_ex : ∃ j : Fin m,
        memAfter initVal H ((cs k.castSucc).readIdx j) j ≠
        memAfter initVal H ((cs k.succ).readIdx j) j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j, hjne⟩ := hj_ex
    have hle : (cs k.castSucc).readIdx j ≤ (cs k.succ).readIdx j :=
      le_trans ((cs k.castSucc).hbounds j).2 (le_trans (hseq k) ((cs k.succ).hbounds j).1)
    by_contra hnow
    push Not at hnow
    apply hjne
    symm
    apply memAfter_eq_of_no_write initVal H hle
    intro t ht1 ht2 v hHt
    have ht_lt : t < H.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hHt
      cases hHt
    have hHt' : H[t]'ht_lt = some (j, v) := by
      rw [List.getElem?_eq_getElem ht_lt] at hHt
      exact Option.some.inj hHt
    have hge := hnow ⟨t, ht_lt⟩ j v hHt' ht1
    dsimp only at hge
    omega
  choose f jOf vOf hH_f hlo_f hhi_f using hex
  -- Show `f : Fin (W + 1) → Fin H.length` is injective.
  have hmono_read : ∀ {a b : Fin (W + 2)}, a.1 ≤ b.1 → ∀ j : Fin m,
      (cs a).readIdx j ≤ (cs b).readIdx j := by
    intro a b hab j
    rcases eq_or_lt_of_le hab with heq | hlt
    · have : a = b := Fin.ext heq
      subst this; exact le_rfl
    · -- Induct on `b.1 - a.1`.
      have haux : ∀ d (i : ℕ) (hi : i + d < W + 2),
          (cs ⟨i, by omega⟩).readIdx j ≤ (cs ⟨i + d, hi⟩).readIdx j := by
        intro d
        induction d with
        | zero => intro i _; exact le_rfl
        | succ d ih =>
            intro i hi
            have hstep : (cs ⟨i + d, by omega⟩).readIdx j ≤ (cs ⟨i + d + 1, hi⟩).readIdx j := by
              let kf : Fin (W + 1) := ⟨i + d, by omega⟩
              exact le_trans ((cs kf.castSucc).hbounds j).2
                (le_trans (hseq kf) ((cs kf.succ).hbounds j).1)
            exact le_trans (ih i (by omega)) hstep
      have hb_lt := b.2
      have h := haux (b.1 - a.1) a.1 (by omega)
      have hb_eq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (W + 2)) = b :=
        Fin.ext (by dsimp only; omega)
      simpa [hb_eq] using h
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    by_contra hne
    have hjeq : jOf k₁ = jOf k₂ := by
      have h1 := hH_f k₁
      have h2 := hH_f k₂
      simp only [heq] at h1
      rw [h1] at h2
      exact congrArg Prod.fst (Option.some.inj h2)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (cs k₁.succ).readIdx (jOf k₁) ≤ (cs k₂.castSucc).readIdx (jOf k₁) :=
        hmono_read (by simp [Fin.succ, Fin.castSucc]; omega) (jOf k₁)
      have h1 := hhi_f k₁
      have h2 := hlo_f k₂
      rw [← hjeq] at h2
      rw [heq] at h1
      omega
    · have hle : (cs k₂.succ).readIdx (jOf k₂) ≤ (cs k₁.castSucc).readIdx (jOf k₂) :=
        hmono_read (by simp [Fin.succ, Fin.castSucc]; omega) (jOf k₂)
      have h1 := hhi_f k₂
      have h2 := hlo_f k₁
      rw [hjeq] at h2
      rw [heq] at h2
      omega
  -- Every `f k` lies in `{idx : Fin H.length | (H[idx.1]'idx.2).isSome}`.
  let writeSet : Finset (Fin H.length) :=
    Finset.univ.filter (fun idx : Fin H.length => (H[idx.1]'idx.2).isSome)
  have hcard_le : W + 1 ≤ writeSet.card := by
    have himg : (Finset.univ.image f) ⊆ writeSet := by
      intro idx hidx
      rcases Finset.mem_image.1 hidx with ⟨k, _, rfl⟩
      simp only [writeSet, Finset.mem_filter, Finset.mem_univ, true_and, hH_f k, Option.isSome_some]
    calc
      W + 1 = (Finset.univ : Finset (Fin (W + 1))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ writeSet.card := Finset.card_le_card himg
  -- Prove `writeSet.card = totalWrites H`.
  have hcard_eq : writeSet.card = totalWrites H := by
    unfold totalWrites writeSet
    clear hW cs hseq hnot f jOf vOf hH_f hlo_f hhi_f hmono_read hinj hcard_le
    induction H with
    | nil => simp
    | cons a l ih =>
        have hsum : (Finset.univ.filter (fun idx : Fin (a :: l).length =>
            ((a :: l)[idx.1]'idx.2).isSome)).card =
            (if a.isSome then 1 else 0) +
            (Finset.univ.filter (fun idx : Fin l.length => (l[idx.1]'idx.2).isSome)).card := by
          let S := Finset.univ.filter (fun idx : Fin (l.length + 1) =>
            ((a :: l)[idx.1]'idx.2).isSome)
          let S₀ := S.filter (fun idx => idx.1 = 0)
          let S₁ := S.filter (fun idx => idx.1 ≠ 0)
          have hpart : S.card = S₀.card + S₁.card := by
            have := Finset.card_filter_add_card_filter_not (s := S) (p := fun idx => idx.1 = 0)
            simpa [S₀, S₁] using this.symm
          have hS0 : S₀.card = if a.isSome then 1 else 0 := by
            cases ha : a.isSome with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero,
                  Finset.eq_empty_iff_forall_notMem]
                intro idx hidx
                simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
                rcases hidx with ⟨his, h0⟩
                have hidx0 : idx = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
                subst hidx0
                simp [ha] at his
            | true =>
                have hS0eq : S₀ = {⟨0, Nat.zero_lt_succ _⟩} := by
                  ext idx
                  simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_singleton]
                  constructor
                  · rintro ⟨_, h0⟩; exact Fin.ext h0
                  · rintro rfl; exact ⟨by simpa using ha, rfl⟩
                simp [hS0eq]
          have hS1 : S₁.card =
              (Finset.univ.filter (fun idx : Fin l.length => (l[idx.1]'idx.2).isSome)).card := by
            refine Finset.card_bij (fun idx hidx => ⟨idx.1 - 1, ?_⟩) ?_ ?_ ?_
            · simp only [S₁, Finset.mem_filter] at hidx
              omega
            · intro idx hidx
              simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
              rcases hidx with ⟨his, hne⟩
              rcases idx with ⟨i, hi⟩
              cases i with
              | zero => exact False.elim (hne rfl)
              | succ k => simpa using his
            · intro i₁ hi₁ i₂ hi₂ heq
              simp only [S₁, Finset.mem_filter] at hi₁ hi₂
              have hval := congrArg Fin.val heq
              simp only at hval
              exact Fin.ext (by omega)
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, ?_, Fin.ext (by simp)⟩
              simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hj, by simp⟩
          simpa [S, hS0, hS1] using hpart
        simp only [List.filter_cons]
        cases ha : a.isSome with
        | false =>
            simp only [ha, Bool.false_eq_true, ↓reduceIte, zero_add] at hsum ⊢
            rw [hsum, ih]
        | true =>
            simp only [ha, ↓reduceIte, List.length_cons] at hsum ⊢
            rw [hsum, ih]
            omega
  omega

end PNP.HelmiHPW11TimestampModelCore
