/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import PNP.EGWZ19SignalDetectionCore
import PNP.IRT22AnonElectionModelCore

/-!
# Single-Writer Register Model, Linearizability, and Handshaking (Chen & Wei, 2016)

Foundational asynchronous shared-memory definitions, specifications, arithmetic bounds, and
inline handshaking invariants for:
- Tian Ze Chen and Yuanhao Wei, *Step Optimal Implementations of Large Single-Writer Registers*,
  20th International Conference on Principles of Distributed Systems (OPODIS 2016),
  LIPIcs Vol. 70, Art. 32, pp. 32:1–32:16, `doi:10.4230/LIPIcs.OPODIS.2016.32`
  (journal version: *Theoretical Computer Science*, 2020, `doi:10.1016/j.tcs.2020.04.008`).

## Contents

1. **Processes, Schedules, and Anchor Bridges (`SWMRProc`, `swmrProcEquivProc`):**
   - Single-writer multi-reader process type (`writer`, `reader i` for `i : Fin n`) with an
     exact equivalence into `PNP.EGWZ19SignalDetectionCore.Proc` and atomic base-register
     transitions via `PNP.IRT22AnonElectionModelCore.applyRW`.
2. **Bit-Width and Ceiling Arithmetic (`ceilDiv`, `ceilLog2`, `bitChunks`):**
   - Self-contained natural-number bounds for register chunk counts `⌈l / k⌉` and announcement
     array sizes `⌈log₂(4n) / k⌉`.
3. **Execution Intervals, Regularity, and Linearizability (`IsRegularRegTrace`,
   `IsAtomicRegTrace`, `IsAtomicModCounterTrace`):**
   - Pure-`ℕ` lexicographic linearization points `LinPt := ℕ × ℕ`, preservation of real-time
     operation order, and proof that every atomic register trace is regular.
4. **Base SWMR Register Semantics (`BaseRegKind`, `BaseTrace`):**
   - Unified trace characterization for atomic and regular `k`-bit base SWMR registers used by
     Algorithms 1, 2, and 3 and the lower bound.
5. **Handshaking Object and Inline Properties `P1–P4` (`HandshakeTrace`):**
   - Complete self-contained proofs of all four handshaking properties (`handshake_P1` through
     `handshake_P4`) directly from single-writer / single-reader sequential execution invariants.
-/

set_option autoImplicit false

namespace PNP.ChenWei16RegisterModelCore

open PNP.EGWZ19SignalDetectionCore
open PNP.IRT22AnonElectionModelCore

/-! ## Section 1: Single-Writer Multi-Reader Processes and Anchor Bridges -/

/-- The `n + 1` processes in an `n`-reader single-writer shared-memory system: one writer and `n`
readers indexed by `Fin n`. -/
inductive SWMRProc (n : ℕ) where
  | writer : SWMRProc n
  | reader (i : Fin n) : SWMRProc n
  deriving DecidableEq, Repr

/-- Explicit equivalence between `SWMRProc n` and `PNP.EGWZ19SignalDetectionCore.Proc n`,
identifying the single writer with `Proc.sig`. -/
def swmrProcEquivProc (n : ℕ) : SWMRProc n ≃ Proc n where
  toFun
    | .writer => .sig
    | .reader i => .reader i
  invFun
    | .sig => .writer
    | .reader i => .reader i
  left_inv p := by cases p <;> rfl
  right_inv p := by cases p <;> rfl

/-- Step-counting equivalence between an `SWMRProc n` list and its mapped `Proc n` schedule. -/
theorem count_swmrProc_eq_countSteps {n : ℕ} (p : SWMRProc n) (l : List (SWMRProc n)) :
    l.count p = countSteps (swmrProcEquivProc n p) (l.map (swmrProcEquivProc n)) := by
  unfold countSteps
  induction l with
  | nil => rfl
  | cons q l ih =>
      simp only [List.map_cons, List.count_cons, ih]
      have hinj : (swmrProcEquivProc n q == swmrProcEquivProc n p) = (q == p) := by
        cases h : (q == p)
        · simp only [beq_eq_false_iff_ne] at h ⊢
          exact fun heq => h ((swmrProcEquivProc n).injective heq)
        · simp only [beq_iff_eq] at h ⊢
          exact congrArg (swmrProcEquivProc n) h
      rw [hinj]

/-- Last-occurrence decomposition for `SWMRProc` schedules, inherited from
`PNP.EGWZ19SignalDetectionCore.exists_last_mem_split`. -/
theorem exists_last_swmr_step {n : ℕ} {p : SWMRProc n} {l : List (SWMRProc n)} (hp : p ∈ l) :
    ∃ l₁ l₂ : List (SWMRProc n), l = l₁ ++ [p] ++ l₂ ∧ p ∉ l₂ :=
  exists_last_mem_split hp

/-- Map a shared-memory base register read/write step into `IRT22AnonElectionModelCore.applyRW`,
returning the updated register value and read/ack outcome. -/
def baseAtomicStep {V : Type} (cur : V) (op : RWOp V) : V × RWOutcome V :=
  applyRW cur op

/-- Executing a base atomic read leaves the register unchanged and returns its current value. -/
theorem baseAtomicStep_read {V : Type} (cur : V) :
    baseAtomicStep cur .read = (cur, .readVal cur) := rfl

/-- Executing a base atomic write updates the register to the written value. -/
theorem baseAtomicStep_write {V : Type} (cur v : V) :
    baseAtomicStep cur (.write v) = (v, .writeAck) := rfl

/-! ## Section 2: Bit-Width and Ceiling Arithmetic Helpers -/

/-- Natural-number ceiling division `⌈a / b⌉`, returning `0` when `a = 0` and `b ≥ 1`. -/
def ceilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- `ceilDiv a 1 = a` for every natural number `a`. -/
@[simp]
theorem ceilDiv_one (a : ℕ) : ceilDiv a 1 = a := by
  simp [ceilDiv]

/-- `ceilDiv 0 b = 0` whenever `b ≥ 1`. -/
@[simp]
theorem ceilDiv_zero {b : ℕ} (hb : 1 ≤ b) : ceilDiv 0 b = 0 := by
  unfold ceilDiv
  exact Nat.div_eq_of_lt (by omega)

/-- `ceilDiv a b ≥ 1` whenever `1 ≤ a` and `1 ≤ b`. -/
theorem one_le_ceilDiv {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ ceilDiv a b := by
  unfold ceilDiv
  exact Nat.div_pos (by omega) hb

/-- Fundamental ceiling bound: `a ≤ b * ceilDiv a b` whenever `1 ≤ b`. -/
theorem le_mul_ceilDiv (a : ℕ) {b : ℕ} (hb : 1 ≤ b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt := Nat.mod_lt (a + b - 1) hb
  omega

/-- Upper bound on ceiling division: `b * ceilDiv a b < a + b` whenever `1 ≤ a` and `1 ≤ b`. -/
theorem mul_ceilDiv_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : b * ceilDiv a b < a + b := by
  unfold ceilDiv
  have hle : b * ((a + b - 1) / b) ≤ a + b - 1 := Nat.mul_div_le (a + b - 1) b
  omega

/-- Tight upper bound `ceilDiv a b ≤ a / b + 1` for `b ≥ 1`. -/
theorem ceilDiv_le_div_add_one (a : ℕ) {b : ℕ} (hb : 1 ≤ b) : ceilDiv a b ≤ a / b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp [ceilDiv_zero hb]
  · have h1 : b * ceilDiv a b < a + b := mul_ceilDiv_lt (Nat.pos_of_ne_zero ha) hb
    have h2 : a < b * (a / b + 1) := by
      have hmod := Nat.div_add_mod a b
      have hlt := Nat.mod_lt a hb
      nlinarith
    by_contra hnot
    have hge : a / b + 2 ≤ ceilDiv a b := by omega
    have hmul : b * (a / b + 2) ≤ b * ceilDiv a b := Nat.mul_le_mul_left b hge
    nlinarith

/-- Monotonicity of `ceilDiv` in the numerator. -/
theorem ceilDiv_mono_left {a₁ a₂ b : ℕ} (ha : a₁ ≤ a₂) : ceilDiv a₁ b ≤ ceilDiv a₂ b := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

/-- Characterization `ceilDiv a b ≤ q ↔ a ≤ b * q` when `1 ≤ b`. -/
theorem ceilDiv_le_iff {a b q : ℕ} (hb : 1 ≤ b) : ceilDiv a b ≤ q ↔ a ≤ b * q := by
  constructor
  · intro h
    exact le_trans (le_mul_ceilDiv a hb) (Nat.mul_le_mul_left b h)
  · intro h
    unfold ceilDiv
    by_cases ha : a = 0
    · subst ha
      have h0 : (0 + b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · have hle : a + b - 1 < b * q + b := by omega
      have hq : a + b - 1 < b * (q + 1) := by nlinarith
      have hlt := Nat.div_lt_of_lt_mul hq
      omega

/-- Number of `k`-bit chunks needed to store an `l`-bit value: `⌈l / k⌉`. -/
def bitChunks (l k : ℕ) : ℕ :=
  ceilDiv l k

/-- Exact ceiling base-2 logarithm `⌈log₂ m⌉`, coinciding with `Nat.clog 2 m`. -/
def ceilLog2 (m : ℕ) : ℕ :=
  Nat.clog 2 m

/-- `m ≤ 2 ^ ceilLog2 m` for every natural number `m`. -/
theorem le_two_pow_ceilLog2 (m : ℕ) : m ≤ 2 ^ ceilLog2 m :=
  Nat.le_pow_clog (by decide) m

/-- For `m ≥ 2`, `2 ^ (ceilLog2 m - 1) < m`. -/
theorem two_pow_ceilLog2_pred_lt {m : ℕ} (hm : 2 ≤ m) : 2 ^ (ceilLog2 m - 1) < m := by
  by_contra hnot
  have hle : m ≤ 2 ^ (ceilLog2 m - 1) := Nat.le_of_not_lt hnot
  have hclog : ceilLog2 m ≤ ceilLog2 m - 1 := Nat.clog_le_of_le_pow hle
  have hpos : 1 ≤ ceilLog2 m := by
    by_contra h0
    have h0' : ceilLog2 m = 0 := by omega
    have h1 := le_two_pow_ceilLog2 m
    rw [h0'] at h1
    omega
  omega

/-- For any `n ≥ 1`, `ceilLog2 (4 * n) = ceilLog2 n + 2`. -/
theorem ceilLog2_four_mul {n : ℕ} (hn : 1 ≤ n) : ceilLog2 (4 * n) = ceilLog2 n + 2 := by
  unfold ceilLog2
  have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hle : Nat.clog 2 (4 * n) ≤ Nat.clog 2 n + 2 := by
    refine Nat.clog_le_of_le_pow ?_
    rw [pow_add]
    omega
  have hge : Nat.clog 2 n + 2 ≤ Nat.clog 2 (4 * n) := by
    by_cases hn1 : n = 1
    · subst hn1
      decide
    · have hlt : 2 ^ (Nat.clog 2 n - 1) < n := two_pow_ceilLog2_pred_lt (by omega)
      have hpos : 1 ≤ Nat.clog 2 n := by
        by_contra h0
        have h0' : Nat.clog 2 n = 0 := by omega
        rw [h0'] at h1
        omega
      have hlt4 : 2 ^ (Nat.clog 2 n + 1) < 4 * n := by
        have hexp : Nat.clog 2 n + 1 = (Nat.clog 2 n - 1) + 2 := by omega
        rw [hexp, pow_add]
        omega
      by_contra hltc
      have hle' : Nat.clog 2 (4 * n) ≤ Nat.clog 2 n + 1 := by omega
      have h2 : 4 * n ≤ 2 ^ (Nat.clog 2 n + 1) :=
        le_trans (Nat.le_pow_clog (by decide) (4 * n)) (Nat.pow_le_pow_right (by decide) hle')
      omega
  omega

/-- Announcement array width `⌈log₂(4n) / k⌉` for Algorithm 3 (`n ≥ 1, k ≥ 1`). -/
def alg3AnnChunks (n k : ℕ) : ℕ :=
  ceilDiv (ceilLog2 (4 * n)) k

/-- `alg3AnnChunks n k ≥ 1` whenever `n ≥ 1` and `k ≥ 1`. -/
theorem one_le_alg3AnnChunks {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : 1 ≤ alg3AnnChunks n k := by
  unfold alg3AnnChunks
  have hclog : 2 ≤ ceilLog2 (4 * n) := by
    rw [ceilLog2_four_mul hn]
    omega
  exact one_le_ceilDiv (by omega) hk

/-- `4 * n ≤ 2 ^ (k * alg3AnnChunks n k)` whenever `k ≥ 1`. -/
theorem four_mul_le_two_pow_annChunks {n k : ℕ} (hk : 1 ≤ k) :
    4 * n ≤ 2 ^ (k * alg3AnnChunks n k) := by
  have h1 : ceilLog2 (4 * n) ≤ k * alg3AnnChunks n k := le_mul_ceilDiv _ hk
  exact le_trans (le_two_pow_ceilLog2 (4 * n)) (Nat.pow_le_pow_right (by decide) h1)

/-! ## Section 3: Execution Intervals, Regularity, and Linearizability -/

/-- Execution interval `[startCfg, endCfg]` of an operation in a finite execution trace.
`startCfg` is the configuration immediately after the operation's first step (`≥ 1`), and
`endCfg = some e` (with `startCfg ≤ e`) when the operation completes at configuration `e`. -/
structure ExecInterval where
  -- Configuration index immediately after the operation's first step.
  startCfg : ℕ
  -- Configuration index immediately after the operation's last step (`none` if incomplete).
  endCfg : Option ℕ
  -- Well-formedness: completion configuration is at least `startCfg`.
  valid : ∀ e, endCfg = some e → startCfg ≤ e

/-- Membership of configuration index `t` in execution interval `iv`. -/
def ExecInterval.contains (iv : ExecInterval) (t : ℕ) : Prop :=
  iv.startCfg ≤ t ∧ ∀ e, iv.endCfg = some e → t ≤ e

/-- Real-time precedence: `iv₁` completes strictly before `iv₂` begins. -/
def ExecInterval.precedes (iv₁ iv₂ : ExecInterval) : Prop :=
  ∃ e₁, iv₁.endCfg = some e₁ ∧ e₁ < iv₂.startCfg

/-- Two execution intervals overlap (are concurrent) iff neither precedes the other. -/
def ExecInterval.concurrent (iv₁ iv₂ : ExecInterval) : Prop :=
  ¬ iv₁.precedes iv₂ ∧ ¬ iv₂.precedes iv₁

/-- Precedence is irreflexive. -/
theorem ExecInterval.not_precedes_self (iv : ExecInterval) : ¬ iv.precedes iv := by
  rintro ⟨e, he, hlt⟩
  have hle := iv.valid e he
  omega

/-- Precedence is transitive. -/
theorem ExecInterval.precedes_trans {iv₁ iv₂ iv₃ : ExecInterval}
    (h12 : iv₁.precedes iv₂) (h23 : iv₂.precedes iv₃) : iv₁.precedes iv₃ := by
  rcases h12 with ⟨e₁, he₁, hlt₁⟩
  rcases h23 with ⟨e₂, he₂, hlt₂⟩
  have hv := iv₂.valid e₂ he₂
  exact ⟨e₁, he₁, by omega⟩

/-- If configuration `t₁` lies in `iv₁`, `t₂` lies in `iv₂`, and `iv₁` precedes `iv₂`, then
`t₁ < t₂`. -/
theorem ExecInterval.lt_of_precedes {iv₁ iv₂ : ExecInterval} {t₁ t₂ : ℕ}
    (h1 : iv₁.contains t₁) (h2 : iv₂.contains t₂) (hprec : iv₁.precedes iv₂) : t₁ < t₂ := by
  rcases hprec with ⟨e₁, he₁, hlt⟩
  have hle1 := h1.2 e₁ he₁
  have hle2 := h2.1
  omega

/-- An operation record in a high-level SWMR register execution trace. -/
structure RegOpRecord (n : ℕ) (Val : Type) where
  -- Process executing the operation (`writer` for writes, `reader i` for reads).
  proc : SWMRProc n
  -- `true` for a `Write`, `false` for a `Read`.
  isWrite : Bool
  -- Value written (for writes) or returned (for complete reads).
  val : Val
  -- Execution interval `[startCfg, endCfg]`.
  iv : ExecInterval

/-- Regularity specification for a single-writer register over `Val` initialized to `initVal`.
Every complete read returns either:
1. `initVal` when no write completed before the read began,
2. the value of the last complete write preceding the read, or
3. the value of a write concurrent with the read. -/
def IsRegularRegTrace {n : ℕ} {Val : Type} (initVal : Val)
    (writes : List (RegOpRecord n Val)) (reads : List (RegOpRecord n Val)) : Prop :=
  (∀ w ∈ writes, w.isWrite = true ∧ w.proc = .writer) ∧
  (∀ r ∈ reads, r.isWrite = false) ∧
  (∀ i j, (hij : i < j) → (h : j < writes.length) →
    (writes[i]'(Nat.lt_trans hij h)).iv.precedes (writes[j]'h).iv) ∧
  (∀ r ∈ reads, ∀ e, r.iv.endCfg = some e →
    (r.val = initVal ∧ ∀ w ∈ writes, ¬ w.iv.precedes r.iv) ∨
    (∃ w ∈ writes, w.val = r.val ∧
      ((w.iv.precedes r.iv ∧
        ∀ w' ∈ writes, w'.iv.precedes r.iv → w' = w ∨ w'.iv.precedes w.iv) ∨
       w.iv.concurrent r.iv)))

/-- Pure-`ℕ` lexicographic linearization point `(cfgIdx, tieBreak)`. Using `ℕ × ℕ` keeps
linearizability free of rational or real numbers while supporting multiple operations linearized
immediately after the same step. -/
abbrev LinPt := ℕ × ℕ

/-- Strict lexicographic order on pure-`ℕ` linearization points. -/
def LinPt.lt (a b : LinPt) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- `LinPt.lt` is irreflexive. -/
theorem LinPt.not_lt_self (a : LinPt) : ¬ LinPt.lt a a := by
  rintro (h | ⟨_, h⟩) <;> omega

/-- `LinPt.lt` is transitive. -/
theorem LinPt.lt_trans {a b c : LinPt} (hab : LinPt.lt a b) (hbc : LinPt.lt b c) :
    LinPt.lt a c := by
  simp only [LinPt.lt] at *
  rcases hab with hab1 | ⟨hab1, hab2⟩ <;> rcases hbc with hbc1 | ⟨hbc1, hbc2⟩
  · exact Or.inl (Nat.lt_trans hab1 hbc1)
  · rw [← hbc1]; exact Or.inl hab1
  · rw [hab1]; exact Or.inl hbc1
  · exact Or.inr ⟨hab1.trans hbc1, Nat.lt_trans hab2 hbc2⟩

/-- `LinPt.lt` is trichotomous (total strict order). -/
theorem LinPt.lt_trichotomy (a b : LinPt) : LinPt.lt a b ∨ a = b ∨ LinPt.lt b a := by
  rcases Nat.lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases Nat.lt_trichotomy a.2 b.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

/-- If `a.1 < b.1`, then `LinPt.lt a b`. -/
theorem LinPt.lt_of_fst_lt {a b : LinPt} (h : a.1 < b.1) : LinPt.lt a b :=
  Or.inl h

/-- Linearizability witness assigning pure-`ℕ` linearization points to writes and reads of a
single-writer register trace. -/
structure AtomicRegWitness {n : ℕ} {Val : Type} (initVal : Val)
    (writes : List (RegOpRecord n Val)) (reads : List (RegOpRecord n Val)) where
  -- All entries in `writes` are writer write operations.
  writes_valid : ∀ w ∈ writes, w.isWrite = true ∧ w.proc = .writer
  -- All entries in `reads` are reader read operations.
  reads_valid : ∀ r ∈ reads, r.isWrite = false
  -- Writes are sequential (single writer).
  writes_seq : ∀ i j, (hij : i < j) → (h : j < writes.length) →
    (writes[i]'(Nat.lt_trans hij h)).iv.precedes (writes[j]'h).iv
  -- Assignment of optional linearization points to writes (`some` for all complete writes).
  wLin : Fin writes.length → Option LinPt
  -- Assignment of linearization points to complete reads.
  rLin : Fin reads.length → Option LinPt
  -- Every complete write is linearized.
  w_complete_lin : ∀ idx : Fin writes.length,
    (writes[idx]).iv.endCfg.isSome → (wLin idx).isSome
  -- Every complete read is linearized.
  r_complete_lin : ∀ idx : Fin reads.length,
    (reads[idx]).iv.endCfg.isSome → (rLin idx).isSome
  -- Every write linearization point lies in its execution interval (`1 ≤ pt.1`).
  w_in_iv : ∀ idx pt, wLin idx = some pt →
    (writes[idx]).iv.contains pt.1 ∧ 1 ≤ pt.1
  -- Every read linearization point lies in its execution interval (`1 ≤ pt.1`).
  r_in_iv : ∀ idx pt, rLin idx = some pt →
    (reads[idx]).iv.contains pt.1 ∧ 1 ≤ pt.1
  -- Distinct writes have distinct linearization points ordered by list index.
  w_mono : ∀ i j : Fin writes.length, ∀ pi pj,
    i < j → wLin i = some pi → wLin j = some pj → LinPt.lt pi pj
  -- No read shares a linearization point with any write.
  rw_disjoint : ∀ iw pw ir pr, wLin iw = some pw → rLin ir = some pr → pw ≠ pr
  -- Correctness of read return values: either no write precedes `pr` and `r` returns `initVal`,
  -- or `r` returns the value of a write `iw` linearized before `pr` with no intermediate write.
  read_correct : ∀ ir pr, rLin ir = some pr →
    ((reads[ir]).val = initVal ∧ ∀ iw pw, wLin iw = some pw → LinPt.lt pr pw) ∨
    (∃ iw pw, wLin iw = some pw ∧ LinPt.lt pw pr ∧ (reads[ir]).val = (writes[iw]).val ∧
      ∀ iw' pw', wLin iw' = some pw' → LinPt.lt pw' pr → iw' = iw ∨ LinPt.lt pw' pw)

/-- Atomicity (linearizability) specification for a single-writer register over `Val` with
initial value `initVal`. -/
def IsAtomicRegTrace {n : ℕ} {Val : Type} (initVal : Val)
    (writes : List (RegOpRecord n Val)) (reads : List (RegOpRecord n Val)) : Prop :=
  Nonempty (AtomicRegWitness initVal writes reads)

/-- Helper: if `w` precedes `r` and `w` is linearized at `pw`, `r` at `pr`, then `LinPt.lt pw pr`. -/
private theorem linPt_lt_of_precedes {n : ℕ} {Val : Type}
    {w r : RegOpRecord n Val} {pw pr : LinPt}
    (hw : w.iv.contains pw.1) (hr : r.iv.contains pr.1) (hprec : w.iv.precedes r.iv) :
    LinPt.lt pw pr :=
  LinPt.lt_of_fst_lt (ExecInterval.lt_of_precedes hw hr hprec)

/-- Every linearizable (atomic) SWMR register trace satisfies regularity. -/
theorem IsAtomicRegTrace.toRegular {n : ℕ} {Val : Type} {initVal : Val}
    {writes reads : List (RegOpRecord n Val)}
    (hat_ne : IsAtomicRegTrace initVal writes reads) :
    IsRegularRegTrace initVal writes reads := by
  rcases hat_ne with ⟨hat⟩
  refine ⟨hat.writes_valid, hat.reads_valid, hat.writes_seq, ?_⟩
  intro r hr e he
  obtain ⟨irN, hir_lt, hir⟩ := List.mem_iff_getElem.1 hr
  let ir : Fin reads.length := ⟨irN, hir_lt⟩
  have hir' : reads[ir] = r := hir
  have hcomplete : (reads[ir]).iv.endCfg.isSome := by
    rw [hir', he]; rfl
  have hsome := hat.r_complete_lin ir hcomplete
  obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp hsome
  have hr_iv : (reads[ir]).iv.contains pr.1 := (hat.r_in_iv ir pr hpr).1
  rcases hat.read_correct ir pr hpr with ⟨hval, hnone⟩ | ⟨iw, pw, hpw, hlt, hval, hlast⟩
  · left
    refine ⟨by simpa [hir'] using hval, ?_⟩
    intro w hw hprec
    obtain ⟨iwN, hiw_lt, hiw⟩ := List.mem_iff_getElem.1 hw
    let iw : Fin writes.length := ⟨iwN, hiw_lt⟩
    have hiw' : writes[iw] = w := hiw
    have hw_comp : (writes[iw]).iv.endCfg.isSome := by
      rcases hprec with ⟨ew, hew, _⟩
      rw [hiw', hew]; rfl
    obtain ⟨pw, hpw⟩ := Option.isSome_iff_exists.mp (hat.w_complete_lin iw hw_comp)
    have h1 := linPt_lt_of_precedes (hat.w_in_iv iw pw hpw).1 hr_iv
      (by simpa [hiw', hir'] using hprec)
    have h2 := hnone iw pw hpw
    exact LinPt.not_lt_self pw (LinPt.lt_trans h1 h2)
  · right
    refine ⟨writes[iw], List.getElem_mem iw.isLt, by simpa [hir'] using hval.symm, ?_⟩
    by_cases hprec : (writes[iw]).iv.precedes r.iv
    · left
      refine ⟨by simpa [hir'] using hprec, ?_⟩
      intro w' hw' hprec'
      obtain ⟨iw'N, hiw'_lt, hiw'⟩ := List.mem_iff_getElem.1 hw'
      let iw' : Fin writes.length := ⟨iw'N, hiw'_lt⟩
      have hiw'' : writes[iw'] = w' := hiw'
      have hw'_comp : (writes[iw']).iv.endCfg.isSome := by
        rcases hprec' with ⟨ew', hew', _⟩
        rw [hiw'', hew']; rfl
      obtain ⟨pw', hpw'⟩ := Option.isSome_iff_exists.mp (hat.w_complete_lin iw' hw'_comp)
      have hlt' : LinPt.lt pw' pr :=
        linPt_lt_of_precedes (hat.w_in_iv iw' pw' hpw').1 hr_iv
          (by simpa [hiw'', hir'] using hprec')
      rcases hlast iw' pw' hpw' hlt' with heq_idx | hlt_pw
      · left; subst heq_idx; exact hiw''.symm
      · right
        have hlt_idx : iw'.1 < iw.1 := by
          rcases Nat.lt_trichotomy iw'.1 iw.1 with h | h | h
          · exact h
          · have hfin : iw' = iw := Fin.ext h
            subst hfin
            rw [hpw] at hpw'; cases hpw'
            exact False.elim (LinPt.not_lt_self pw hlt_pw)
          · have hm := hat.w_mono iw iw' pw pw' h hpw hpw'
            exact False.elim (LinPt.not_lt_self pw (LinPt.lt_trans hm hlt_pw))
        rw [← hiw'']; exact hat.writes_seq iw'.1 iw.1 hlt_idx iw.isLt
    · right
      refine ⟨by simpa [hir'] using hprec, ?_⟩
      intro hrw
      have hlt2 := linPt_lt_of_precedes hr_iv (hat.w_in_iv iw pw hpw).1
        (by simpa [hir'] using hrw)
      exact LinPt.not_lt_self pw (LinPt.lt_trans hlt hlt2)

/-- Operation record for a single-incrementer modulo-`m` counter (`Increment` or `ReadCounter`). -/
structure CounterOpRecord (n m : ℕ) where
  -- Process executing the operation (`writer` for `Increment`, `reader i` for `ReadCounter`).
  proc : SWMRProc n
  -- `true` for `Increment`, `false` for `ReadCounter`.
  isInc : Bool
  -- Value returned by a complete `ReadCounter` (in `Fin m`; arbitrary for `Increment`).
  val : Fin m
  -- Execution interval `[startCfg, endCfg]`.
  iv : ExecInterval

/-- Linearizability witness for an atomic single-incrementer modulo-`m` counter (`m ≥ 1`). -/
structure AtomicModCounterWitness {n m : ℕ} (_hm : 1 ≤ m)
    (incs reads : List (CounterOpRecord n m)) where
  -- All entries in `incs` are writer `Increment` operations.
  incs_valid : ∀ c ∈ incs, c.isInc = true ∧ c.proc = .writer
  -- All entries in `reads` are reader `ReadCounter` operations.
  reads_valid : ∀ r ∈ reads, r.isInc = false
  -- Increments are sequential (single incrementer).
  incs_seq : ∀ i j, (hij : i < j) → (h : j < incs.length) →
    (incs[i]'(Nat.lt_trans hij h)).iv.precedes (incs[j]'h).iv
  -- Linearization points for increments and counter reads.
  iLin : Fin incs.length → Option LinPt
  rLin : Fin reads.length → Option LinPt
  -- Every complete increment is linearized.
  i_complete_lin : ∀ idx : Fin incs.length,
    (incs[idx]).iv.endCfg.isSome → (iLin idx).isSome
  -- Every complete counter read is linearized.
  r_complete_lin : ∀ idx : Fin reads.length,
    (reads[idx]).iv.endCfg.isSome → (rLin idx).isSome
  -- Every increment linearization point lies in its execution interval.
  i_in_iv : ∀ idx pt, iLin idx = some pt → (incs[idx]).iv.contains pt.1 ∧ 1 ≤ pt.1
  -- Every counter-read linearization point lies in its execution interval.
  r_in_iv : ∀ idx pt, rLin idx = some pt → (reads[idx]).iv.contains pt.1 ∧ 1 ≤ pt.1
  -- Increments are linearized strictly in sequential order.
  i_mono : ∀ i j : Fin incs.length, ∀ pi pj,
    i < j → iLin i = some pi → iLin j = some pj → LinPt.lt pi pj
  -- No counter read shares a linearization point with an increment.
  ri_disjoint : ∀ ii pi ir pr, iLin ii = some pi → rLin ir = some pr → pi ≠ pr
  -- Every linearized counter read returns `(count of increments with iLin < rLin) % m`.
  read_correct : ∀ ir pr, rLin ir = some pr →
    ∃ count : ℕ,
      (∀ ii : Fin incs.length, ∀ pi, iLin ii = some pi → (LinPt.lt pi pr ↔ ii.1 < count)) ∧
      (reads[ir]).val.1 = count % m

/-- Linearizability specification for an atomic single-incrementer modulo-`m` counter (`m ≥ 1`). -/
def IsAtomicModCounterTrace {n m : ℕ} (hm : 1 ≤ m)
    (incs reads : List (CounterOpRecord n m)) : Prop :=
  Nonempty (AtomicModCounterWitness hm incs reads)

/-! ## Section 4: Base SWMR Register Semantics (Atomic and Regular) -/

/-- Whether a shared base SWMR register provides atomic or regular semantics. -/
inductive BaseRegKind
  | atomic
  | regular
  deriving DecidableEq, Repr

/-- A single base-register access event (read or write) at the `k`-bit register layer. -/
structure BaseRegAccess (RegId Val : Type) where
  -- Target shared base register identifier.
  reg : RegId
  -- `true` for a write to `reg`, `false` for a read from `reg`.
  isWrite : Bool
  -- Value written (for writes) or returned (for reads).
  val : Val
  -- Step interval `[startCfg, endCfg]` of this base operation.
  iv : ExecInterval

/-- Validity of a base SWMR trace for register `r` with initial value `init r` and kind `kind r`.
For atomic registers, every base access is instantaneous (`startCfg = endCfg`) and reads the
latest prior write; for regular registers, reads may return the last prior write or any
concurrent write to `r`. -/
def ValidBaseReg {RegId Val : Type} [DecidableEq RegId]
    (kind : RegId → BaseRegKind) (init : RegId → Val)
    (events : List (BaseRegAccess RegId Val)) (r : RegId) : Prop :=
  let writes := (events.filter (fun e => decide (e.reg = r) && e.isWrite)).map
    (fun e => (⟨.writer, true, e.val, e.iv⟩ : RegOpRecord 0 Val))
  let reads := (events.filter (fun e => decide (e.reg = r) && !e.isWrite)).map
    (fun e => (⟨.writer, false, e.val, e.iv⟩ : RegOpRecord 0 Val))
  match kind r with
  | .regular => IsRegularRegTrace (init r) writes reads
  | .atomic => IsAtomicRegTrace (init r) writes reads

/-- Every valid atomic base-register trace is also a valid regular base-register trace. -/
theorem validBaseReg_atomic_toRegular {RegId Val : Type} [DecidableEq RegId]
    {kind : RegId → BaseRegKind} {init : RegId → Val}
    {events : List (BaseRegAccess RegId Val)} {r : RegId}
    (hk : kind r = .atomic) (h : ValidBaseReg kind init events r) :
    IsRegularRegTrace (init r)
      ((events.filter (fun e => decide (e.reg = r) && e.isWrite)).map
        (fun e => (⟨.writer, true, e.val, e.iv⟩ : RegOpRecord 0 Val)))
      ((events.filter (fun e => decide (e.reg = r) && !e.isWrite)).map
        (fun e => (⟨.writer, false, e.val, e.iv⟩ : RegOpRecord 0 Val))) := by
  unfold ValidBaseReg at h
  rw [hk] at h
  exact h.toRegular

/-! ## Section 5: Handshaking Object and Inline Proofs of `P1–P4` -/

/-- Abstract two-bit handshake trace for a single reader `p_i` and the writer (`H_i.r`, `H_i.w`).
Captures the exact single-writer / single-reader sequential update constraints of Algorithm 3
(`Read_i` lines 2–3 and `Write_i` lines 6–7) without external axioms. -/
structure HandshakeTrace where
  -- Reader's handshaking bit `H_i.r` at configuration index `t`.
  hr : ℕ → Bool
  -- Writer's handshaking bit `H_i.w` at configuration index `t`.
  hw : ℕ → Bool
  -- Initial equality `H_i.r = H_i.w` at configuration `0`.
  init_eq : hr 0 = hw 0
  -- Reader line-2 / line-3 pairs `(C(R, 2), C(R, 3))` (`t2 < t3`).
  rPair : ℕ → ℕ → Prop
  -- Writer line-6 / line-7 pairs `(C(W, 6), C(W, 7))` (`t6 < t7`).
  wPair : ℕ → ℕ → Prop
  -- Every `rPair t2 t3` has `t2 < t3` and sets `H_i.r(t3) = H_i.w(t2)`.
  rPair_spec : ∀ {t2 t3}, rPair t2 t3 → t2 < t3 ∧ hr t3 = hw t2
  -- Every `wPair t6 t7` has `t6 < t7` and sets `H_i.w(t7) = !H_i.r(t6)`.
  wPair_spec : ∀ {t6 t7}, wPair t6 t7 → t6 < t7 ∧ hw t7 = !(hr t6)
  -- Only `rPair` completion steps `t3` can change `H_i.r`.
  hr_change : ∀ t, hr (t + 1) ≠ hr t → ∃ t2, rPair t2 (t + 1)
  -- Only `wPair` completion steps `t7` can change `H_i.w`.
  hw_change : ∀ t, hw (t + 1) ≠ hw t → ∃ t6, wPair t6 (t + 1)
  -- Sequential reader: distinct `rPair` intervals `(t2, t3]` do not overlap.
  rPair_seq : ∀ {t2 t3 t2' t3'}, rPair t2 t3 → rPair t2' t3' → t3' < t3 → t3' ≤ t2
  -- Sequential writer: distinct `wPair` intervals `(t6, t7]` do not overlap.
  wPair_seq : ∀ {t6 t7 t6' t7'}, wPair t6 t7 → wPair t6' t7' → t7' < t7 → t7' ≤ t6

section HandshakeProofs

-- If `hr a ≠ hr b` with `a ≤ b`, there exists an `rPair` completing in `(a, b]`.
private theorem exists_rPair_of_hr_ne (H : HandshakeTrace) {a b : ℕ} (hab : a ≤ b)
    (hne : H.hr a ≠ H.hr b) : ∃ t2 t3, H.rPair t2 t3 ∧ a < t3 ∧ t3 ≤ b := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; exact absurd rfl hne
  | succ b ih =>
      by_cases heq : H.hr (b + 1) = H.hr b
      · have hle : a ≤ b := by
          by_cases hab' : a = b + 1
          · subst hab'; exact absurd rfl hne
          · omega
        obtain ⟨t2, t3, hp, h1, h2⟩ := ih hle (by rw [← heq]; exact hne)
        exact ⟨t2, t3, hp, h1, Nat.le_succ_of_le h2⟩
      · obtain ⟨t2, hp⟩ := H.hr_change b heq
        exact ⟨t2, b + 1, hp, by
          by_cases ha' : a = b + 1
          · subst ha'; exact absurd rfl hne
          · omega, le_rfl⟩

-- If `hw a ≠ hw b` with `a ≤ b`, there exists a `wPair` completing in `(a, b]`.
private theorem exists_wPair_of_hw_ne (H : HandshakeTrace) {a b : ℕ} (hab : a ≤ b)
    (hne : H.hw a ≠ H.hw b) : ∃ t6 t7, H.wPair t6 t7 ∧ a < t7 ∧ t7 ≤ b := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; exact absurd rfl hne
  | succ b ih =>
      by_cases heq : H.hw (b + 1) = H.hw b
      · have hle : a ≤ b := by
          by_cases hab' : a = b + 1
          · subst hab'; exact absurd rfl hne
          · omega
        obtain ⟨t6, t7, hp, h1, h2⟩ := ih hle (by rw [← heq]; exact hne)
        exact ⟨t6, t7, hp, h1, Nat.le_succ_of_le h2⟩
      · obtain ⟨t6, hp⟩ := H.hw_change b heq
        exact ⟨t6, b + 1, hp, by
          by_cases ha' : a = b + 1
          · subst ha'; exact absurd rfl hne
          · omega, le_rfl⟩

-- Constant `hr` on `[a, b]` when no `rPair` completes in `(a, b]`.
private theorem hr_eq_of_no_rPair (H : HandshakeTrace) {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ t2 t3, H.rPair t2 t3 → a < t3 → ¬ t3 ≤ b) : H.hr a = H.hr b := by
  by_contra hne
  obtain ⟨t2, t3, hp, h1, h2⟩ := exists_rPair_of_hr_ne H hab hne
  exact hno t2 t3 hp h1 h2

-- Constant `hw` on `[a, b]` when no `wPair` completes in `(a, b]`.
private theorem hw_eq_of_no_wPair (H : HandshakeTrace) {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ t6 t7, H.wPair t6 t7 → a < t7 → ¬ t7 ≤ b) : H.hw a = H.hw b := by
  by_contra hne
  obtain ⟨t6, t7, hp, h1, h2⟩ := exists_wPair_of_hw_ne H hab hne
  exact hno t6 t7 hp h1 h2

-- Extract the latest `rPair` completing in `(a, b]` given one exists.
private theorem exists_last_rPair (H : HandshakeTrace) {a b : ℕ}
    (hex : ∃ t2 t3, H.rPair t2 t3 ∧ a < t3 ∧ t3 ≤ b) :
    ∃ t2 t3, H.rPair t2 t3 ∧ a < t3 ∧ t3 ≤ b ∧
      (∀ t2' t3', H.rPair t2' t3' → t3 < t3' → ¬ t3' ≤ b) := by
  classical
  let S : Finset ℕ := (Finset.range (b + 1)).filter (fun t3 => a < t3 ∧ ∃ t2, H.rPair t2 t3)
  have hne : S.Nonempty := by
    rcases hex with ⟨t2, t3, hp, h1, h2⟩
    exact ⟨t3, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h1, t2, hp⟩⟩
  let m := S.max' hne
  have hm := Finset.mem_filter.1 (Finset.max'_mem S hne)
  have hm_le : m ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm.1)
  obtain ⟨t2, hpt2⟩ := hm.2.2
  refine ⟨t2, m, hpt2, hm.2.1, hm_le, ?_⟩
  intro t2' t3' hp' hgt hle
  have hmem : t3' ∈ S := Finset.mem_filter.2
    ⟨Finset.mem_range.2 (by omega), Nat.lt_trans hm.2.1 hgt, t2', hp'⟩
  have hle_m := Finset.le_max' S t3' hmem
  omega

-- Extract the latest `wPair` completing in `(a, b]` given one exists.
private theorem exists_last_wPair (H : HandshakeTrace) {a b : ℕ}
    (hex : ∃ t6 t7, H.wPair t6 t7 ∧ a < t7 ∧ t7 ≤ b) :
    ∃ t6 t7, H.wPair t6 t7 ∧ a < t7 ∧ t7 ≤ b ∧
      (∀ t6' t7', H.wPair t6' t7' → t7 < t7' → ¬ t7' ≤ b) := by
  classical
  let S : Finset ℕ := (Finset.range (b + 1)).filter (fun t7 => a < t7 ∧ ∃ t6, H.wPair t6 t7)
  have hne : S.Nonempty := by
    rcases hex with ⟨t6, t7, hp, h1, h2⟩
    exact ⟨t7, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h1, t6, hp⟩⟩
  let m := S.max' hne
  have hm := Finset.mem_filter.1 (Finset.max'_mem S hne)
  have hm_le : m ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm.1)
  obtain ⟨t6, hpt6⟩ := hm.2.2
  refine ⟨t6, m, hpt6, hm.2.1, hm_le, ?_⟩
  intro t6' t7' hp' hgt hle
  have hmem : t7' ∈ S := Finset.mem_filter.2
    ⟨Finset.mem_range.2 (by omega), Nat.lt_trans hm.2.1 hgt, t6', hp'⟩
  have hle_m := Finset.le_max' S t7' hmem
  omega

-- Extract the earliest `c' > c` satisfying a decidable predicate given one exists.
private theorem exists_first_after (P : ℕ → Prop) [DecidablePred P] {c c' : ℕ}
    (hlt : c < c') (hc' : P c') :
    ∃ m, c < m ∧ m ≤ c' ∧ P m ∧ (∀ k, c < k → k < m → ¬ P k) := by
  have hex : ∃ d, P (c + 1 + d) := ⟨c' - (c + 1), by
    have : c + 1 + (c' - (c + 1)) = c' := by omega
    rw [this]; exact hc'⟩
  let d := Nat.find hex
  refine ⟨c + 1 + d, by omega, ?_, Nat.find_spec hex, ?_⟩
  · have hd : d ≤ c' - (c + 1) := Nat.find_le (by
      have : c + 1 + (c' - (c + 1)) = c' := by omega
      rw [this]; exact hc')
    omega
  · intro k hk1 hk2
    have hlt_d : k - (c + 1) < d := by omega
    have hmin := Nat.find_min hex hlt_d
    have heq : c + 1 + (k - (c + 1)) = k := by omega
    rwa [heq] at hmin

-- Helper for Bool inequality: `a ≠ b → a = !b`.
private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

-- Simultaneous strong-induction proof of handshaking properties P3 and P4.
private theorem handshake_P3_P4_aux (H : HandshakeTrace) :
    ∀ b : ℕ,
      (∀ c, c ≤ b → H.hr c ≠ H.hw c → H.hr b = H.hw b →
        ∃ t2 t3, H.rPair t2 t3 ∧ c < t3 ∧ t3 ≤ b) ∧
      (∀ c, c ≤ b → H.hr c = H.hw c → H.hr b ≠ H.hw b →
        ∃ t6 t7, H.wPair t6 t7 ∧ c < t7 ∧ t7 ≤ b) := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
      constructor
      · -- Proof of P3 up to `b`
        intro c hcb hne_c heq_b
        have hlt_cb : c < b := by
          by_cases hcb' : c = b
          · subst hcb'; exact absurd heq_b hne_c
          · omega
        by_contra hno
        have hno' : ∀ t2 t3, H.rPair t2 t3 → c < t3 → ¬ t3 ≤ b := by
          intro t2 t3 hp h1 h2
          exact hno ⟨t2, t3, hp, h1, h2⟩
        classical
        obtain ⟨m, hcm, hmb, heq_m, hmin⟩ :=
          exists_first_after (fun k => H.hr k = H.hw k) hlt_cb heq_b
        have hm1 : 1 ≤ m := by omega
        have hne_prev : H.hr (m - 1) ≠ H.hw (m - 1) := by
          by_cases hprev : m - 1 = c
          · rw [hprev]; exact hne_c
          · exact hmin (m - 1) (by omega) (by omega)
        have hno_m : ∀ t2 t3, H.rPair t2 t3 → c < t3 → ¬ t3 ≤ m :=
          fun t2 t3 hp h1 h2 => hno' t2 t3 hp h1 (le_trans h2 hmb)
        have hrcm : H.hr c = H.hr m := hr_eq_of_no_rPair H (le_of_lt hcm) hno_m
        have hrcm1 : H.hr c = H.hr (m - 1) := hr_eq_of_no_rPair H (by omega)
          (fun t2 t3 hp h1 h2 => hno_m t2 t3 hp h1 (by omega))
        have hw_chg : H.hw (m - 1) ≠ H.hw m := by
          intro heq
          apply hne_prev
          rw [← hrcm1, hrcm, heq_m, heq]
        have hm_succ : m - 1 + 1 = m := by omega
        obtain ⟨t6, hw_pair⟩ := H.hw_change (m - 1) (by rw [hm_succ]; exact hw_chg.symm)
        rw [hm_succ] at hw_pair
        have ⟨ht6_lt, hw_val⟩ := H.wPair_spec hw_pair
        have hrc_ne_t6 : H.hr t6 ≠ H.hr c := by
          rw [hrcm, heq_m, hw_val]
          cases H.hr t6 <;> decide
        have ht6_lt_c : t6 < c := by
          by_contra hge
          have h1 : c ≤ t6 := by omega
          have h2 : t6 ≤ m := le_of_lt ht6_lt
          exact hrc_ne_t6 (hr_eq_of_no_rPair H h1
            (fun t2 t3 hp ha hb => hno_m t2 t3 hp ha (le_trans hb h2))).symm
        obtain ⟨t2_0, t3_0, hp0, ha0, hb0⟩ :=
          exists_rPair_of_hr_ne H (le_of_lt ht6_lt_c) hrc_ne_t6
        obtain ⟨t2, t3, hr_pair, ht6_lt_t3, ht3_le_c, hlast_r⟩ :=
          exists_last_rPair H ⟨t2_0, t3_0, hp0, ha0, hb0⟩
        have ⟨ht2_lt_t3, hr_val⟩ := H.rPair_spec hr_pair
        have hw_no_t6_c : ∀ t6' t7', H.wPair t6' t7' → t6 < t7' → ¬ t7' ≤ c := by
          intro t6' t7' hp' h1 h2
          have hlt_m : t7' < m := lt_of_le_of_lt h2 hcm
          have hle_t6 := H.wPair_seq hw_pair hp' hlt_m
          omega
        have hw_c_eq_t6 : H.hw t6 = H.hw c := hw_eq_of_no_wPair H (le_of_lt ht6_lt_c) hw_no_t6_c
        have hr_c_eq_t3 : H.hr t3 = H.hr c := hr_eq_of_no_rPair H ht3_le_c
          (fun t2' t3' hp' h1 h2 => hlast_r t2' t3' hp' h1 h2)
        have hw_t2_ne_t6 : H.hw t2 ≠ H.hw t6 := by
          rw [← hr_val, hr_c_eq_t3, hw_c_eq_t6]
          exact hne_c
        have ht2_lt_t6 : t2 < t6 := by
          by_contra hge
          have h1 : t6 ≤ t2 := by omega
          have h2 : t2 ≤ c := by omega
          exact hw_t2_ne_t6 (hw_eq_of_no_wPair H h1
            (fun t6' t7' hp' ha hb => hw_no_t6_c t6' t7' hp' ha (le_trans hb h2))).symm
        have hr_no_t2_t6 : ∀ t2' t3', H.rPair t2' t3' → t2 < t3' → ¬ t3' ≤ t6 := by
          intro t2' t3' hp' h1 h2
          have hlt_t3 : t3' < t3 := lt_of_le_of_lt h2 ht6_lt_t3
          have hle_t2 := H.rPair_seq hr_pair hp' hlt_t3
          omega
        have hr_t2_eq_t6 : H.hr t2 = H.hr t6 :=
          hr_eq_of_no_rPair H (le_of_lt ht2_lt_t6) hr_no_t2_t6
        have hne_t2 : H.hr t2 ≠ H.hw t2 := by
          intro heq
          apply hrc_ne_t6
          rw [← hr_c_eq_t3, hr_val, ← heq, hr_t2_eq_t6]
        have heq_t6 : H.hr t6 = H.hw t6 := by
          have h1 : H.hr c = !(H.hw c) := bool_eq_not_of_ne hne_c
          have h2 : H.hr c = !(H.hr t6) := by rw [hrcm, heq_m, hw_val]
          have h3 : (!H.hr t6) = (!H.hw t6) :=
            h2.symm.trans (h1.trans (congrArg Bool.not hw_c_eq_t6.symm))
          by_cases hA : H.hr t6 <;> by_cases hB : H.hw t6 <;> simp [hA, hB] at h3 ⊢
        have ht6_lt_b : t6 < b := lt_of_lt_of_le ht6_lt hmb
        obtain ⟨t2', t3', hp', h1', h2'⟩ :=
          (ih t6 ht6_lt_b).1 t2 (le_of_lt ht2_lt_t6) hne_t2 heq_t6
        exact hr_no_t2_t6 t2' t3' hp' h1' h2'
      · -- Proof of P4 up to `b`
        intro c hcb heq_c hne_b
        have hlt_cb : c < b := by
          by_cases hcb' : c = b
          · subst hcb'; exact absurd heq_c hne_b
          · omega
        by_contra hno
        have hno' : ∀ t6 t7, H.wPair t6 t7 → c < t7 → ¬ t7 ≤ b := by
          intro t6 t7 hp h1 h2
          exact hno ⟨t6, t7, hp, h1, h2⟩
        classical
        obtain ⟨m, hcm, hmb, hne_m, hmin⟩ :=
          exists_first_after (fun k => H.hr k ≠ H.hw k) hlt_cb hne_b
        have hm1 : 1 ≤ m := by omega
        have heq_prev : H.hr (m - 1) = H.hw (m - 1) := by
          by_cases hprev : m - 1 = c
          · rw [hprev]; exact heq_c
          · by_contra hne'
            exact hmin (m - 1) (by omega) (by omega) hne'
        have hno_m : ∀ t6 t7, H.wPair t6 t7 → c < t7 → ¬ t7 ≤ m :=
          fun t6 t7 hp h1 h2 => hno' t6 t7 hp h1 (le_trans h2 hmb)
        have hwcm : H.hw c = H.hw m := hw_eq_of_no_wPair H (le_of_lt hcm) hno_m
        have hwcm1 : H.hw c = H.hw (m - 1) := hw_eq_of_no_wPair H (by omega)
          (fun t6 t7 hp h1 h2 => hno_m t6 t7 hp h1 (by omega))
        have hr_chg : H.hr (m - 1) ≠ H.hr m := by
          intro heq
          apply hne_m
          rw [← heq, heq_prev, ← hwcm1, hwcm]
        have hm_succ : m - 1 + 1 = m := by omega
        obtain ⟨t2, hr_pair⟩ := H.hr_change (m - 1) (by rw [hm_succ]; exact hr_chg.symm)
        rw [hm_succ] at hr_pair
        have ⟨ht2_lt, hr_val⟩ := H.rPair_spec hr_pair
        have hwc_ne_t2 : H.hw t2 ≠ H.hw c := by
          intro heq
          apply hne_m
          rw [hr_val, heq, hwcm]
        have ht2_lt_c : t2 < c := by
          by_contra hge
          have h1 : c ≤ t2 := by omega
          have h2 : t2 ≤ m := le_of_lt ht2_lt
          exact hwc_ne_t2 (hw_eq_of_no_wPair H h1
            (fun t6 t7 hp ha hb => hno_m t6 t7 hp ha (le_trans hb h2))).symm
        obtain ⟨t6_0, t7_0, hp0, ha0, hb0⟩ :=
          exists_wPair_of_hw_ne H (le_of_lt ht2_lt_c) hwc_ne_t2
        obtain ⟨t6, t7, hw_pair, ht2_lt_t7, ht7_le_c, hlast_w⟩ :=
          exists_last_wPair H ⟨t6_0, t7_0, hp0, ha0, hb0⟩
        have ⟨ht6_lt_t7, hw_val⟩ := H.wPair_spec hw_pair
        have hr_no_t2_c : ∀ t2' t3', H.rPair t2' t3' → t2 < t3' → ¬ t3' ≤ c := by
          intro t2' t3' hp' h1 h2
          have hlt_m : t3' < m := lt_of_le_of_lt h2 hcm
          have hle_t2 := H.rPair_seq hr_pair hp' hlt_m
          omega
        have hr_c_eq_t2 : H.hr t2 = H.hr c := hr_eq_of_no_rPair H (le_of_lt ht2_lt_c) hr_no_t2_c
        have hw_c_eq_t7 : H.hw t7 = H.hw c := hw_eq_of_no_wPair H ht7_le_c
          (fun t6' t7' hp' h1 h2 => hlast_w t6' t7' hp' h1 h2)
        have hr_t6_ne_t2 : H.hr t6 ≠ H.hr t2 := by
          intro heq
          have h1 : H.hw t7 = !(H.hr t6) := hw_val
          rw [heq, hr_c_eq_t2, heq_c, ← hw_c_eq_t7] at h1
          cases h : H.hw t7 <;> simp [h] at h1
        have ht6_lt_t2 : t6 < t2 := by
          by_contra hge
          have h1 : t2 ≤ t6 := by omega
          have h2 : t6 ≤ c := by omega
          exact hr_t6_ne_t2 (hr_eq_of_no_rPair H h1
            (fun t2' t3' hp' ha hb => hr_no_t2_c t2' t3' hp' ha (le_trans hb h2))).symm
        have hw_no_t6_t2 : ∀ t6' t7', H.wPair t6' t7' → t6 < t7' → ¬ t7' ≤ t2 := by
          intro t6' t7' hp' h1 h2
          have hlt_t7 : t7' < t7 := lt_of_le_of_lt h2 ht2_lt_t7
          have hle_t6 := H.wPair_seq hw_pair hp' hlt_t7
          omega
        have hw_t6_eq_t2 : H.hw t6 = H.hw t2 :=
          hw_eq_of_no_wPair H (le_of_lt ht6_lt_t2) hw_no_t6_t2
        have heq_t6 : H.hr t6 = H.hw t6 := by
          have h1 : H.hw t7 = !(H.hr t6) := hw_val
          rw [hw_c_eq_t7] at h1
          have h2 : H.hw t2 = !(H.hw c) := bool_eq_not_of_ne hwc_ne_t2
          rw [hw_t6_eq_t2, h2, h1, Bool.not_not]
        have hne_t2 : H.hr t2 ≠ H.hw t2 := by
          rw [hr_c_eq_t2, heq_c]
          exact fun h => hwc_ne_t2 h.symm
        have ht2_lt_b : t2 < b := lt_of_lt_of_le ht2_lt hmb
        obtain ⟨t6', t7', hp', h1', h2'⟩ :=
          (ih t2 ht2_lt_b).2 t6 (le_of_lt ht6_lt_t2) heq_t6 hne_t2
        exact hw_no_t6_t2 t6' t7' hp' h1' h2'

/-- **Handshaking Property `P3` (Section 5.4):** If `H_i.r ≠ H_i.w` at `c` and `H_i.r = H_i.w` at
a later configuration `c'`, then some `Read_i` completes line 3 between `c` and `c'`. -/
theorem handshake_P3 (H : HandshakeTrace) {c c' : ℕ} (hle : c ≤ c')
    (hne : H.hr c ≠ H.hw c) (heq : H.hr c' = H.hw c') :
    ∃ t2 t3, H.rPair t2 t3 ∧ c < t3 ∧ t3 ≤ c' :=
  (handshake_P3_P4_aux H c').1 c hle hne heq

/-- **Handshaking Property `P4` (Section 5.4):** If `H_i.r = H_i.w` at `c` and `H_i.r ≠ H_i.w` at
a later configuration `c'`, then some `Write_i` completes line 7 between `c` and `c'`. -/
theorem handshake_P4 (H : HandshakeTrace) {c c' : ℕ} (hle : c ≤ c')
    (heq : H.hr c = H.hw c) (hne : H.hr c' ≠ H.hw c') :
    ∃ t6 t7, H.wPair t6 t7 ∧ c < t7 ∧ t7 ≤ c' :=
  (handshake_P3_P4_aux H c').2 c hle heq hne

/-- **Handshaking Property `P1` (Section 5.4):** If `H_i.r ≠ H_i.w` at `c` and `(t2, t3)` is the
last `Read_i` line-2/line-3 pair with `t3 ≤ c`, then some `Write_i` executes line 7 between
`t2` and `c`. -/
theorem handshake_P1 (H : HandshakeTrace) {c t2 t3 : ℕ}
    (hne : H.hr c ≠ H.hw c) (hr_pair : H.rPair t2 t3) (ht3 : t3 ≤ c)
    (hlast : ∀ t2' t3', H.rPair t2' t3' → t3 < t3' → ¬ t3' ≤ c) :
    ∃ t6 t7, H.wPair t6 t7 ∧ t2 < t7 ∧ t7 ≤ c := by
  have ⟨ht2_lt, hr_val⟩ := H.rPair_spec hr_pair
  have hr_const : H.hr t3 = H.hr c := hr_eq_of_no_rPair H ht3 hlast
  by_cases heq3 : H.hr t3 = H.hw t3
  · obtain ⟨t6, t7, hw_pair, h1, h2⟩ := handshake_P4 H ht3 heq3 (hr_const ▸ hne)
    exact ⟨t6, t7, hw_pair, lt_trans ht2_lt h1, h2⟩
  · have hw_ne : H.hw t2 ≠ H.hw t3 := by
      intro h
      exact heq3 (hr_val.trans h)
    obtain ⟨t6, t7, hw_pair, h1, h2⟩ := exists_wPair_of_hw_ne H (le_of_lt ht2_lt) hw_ne
    exact ⟨t6, t7, hw_pair, h1, le_trans h2 ht3⟩

/-- **Handshaking Property `P2` (Section 5.4):** If `H_i.r = H_i.w` at `c` and `t3 ≤ c` is the
last `Read_i` line-3 completion before `c`, then no `Write_i` executes both line 6 and line 7
between `t3` and `c`. -/
theorem handshake_P2 (H : HandshakeTrace) {c t3 : ℕ}
    (heq : H.hr c = H.hw c)
    (hlast : ∀ t2' t3', H.rPair t2' t3' → t3 < t3' → ¬ t3' ≤ c) :
    ∀ t6 t7, H.wPair t6 t7 → t3 ≤ t6 → ¬ t7 ≤ c := by
  intro t6 t7 hw_pair ht6 ht7
  have ⟨ht6_lt, hw_val⟩ := H.wPair_spec hw_pair
  have hr_c6 : H.hr t3 = H.hr t6 := hr_eq_of_no_rPair H ht6
    (fun t2' t3' hp h1 h2 => hlast t2' t3' hp h1 (le_trans h2 (le_trans (le_of_lt ht6_lt) ht7)))
  have hr_c7 : H.hr t3 = H.hr t7 := hr_eq_of_no_rPair H (le_trans ht6 (le_of_lt ht6_lt))
    (fun t2' t3' hp h1 h2 => hlast t2' t3' hp h1 (le_trans h2 ht7))
  have hne7 : H.hr t7 ≠ H.hw t7 := by
    rw [← hr_c7, hr_c6, hw_val]
    cases H.hr t6 <;> decide
  obtain ⟨t2', t3', hp', h1', h2'⟩ := handshake_P3 H ht7 hne7 heq
  exact hlast t2' t3' hp' (lt_of_le_of_lt (le_trans ht6 (le_of_lt ht6_lt)) h1') h2'

end HandshakeProofs

end PNP.ChenWei16RegisterModelCore
