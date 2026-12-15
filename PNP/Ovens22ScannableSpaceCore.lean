/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scannable Objects with Bounded Components — Shared-Memory Core (Ovens 2022)

Foundational discrete and asynchronous shared-memory infrastructure for Sean Ovens,
*"The Space Complexity of Scannable Objects with Bounded Components"*, 36th International
Symposium on Distributed Computing (*DISC 2022*), LIPIcs Vol. 246, Art. 30, pp. 30:1–30:18
(`https://doi.org/10.4230/LIPIcs.DISC.2022.30`):

1. **Pure-`Nat` Multiplicative AM-GM (`Section 1`):**
   - Elementary integer Bernoulli proof of the pure-`Nat` multiplicative AM-GM inequality
     `s.card ^ s.card * ∏ i ∈ s, f i ≤ (∑ i ∈ s, f i) ^ s.card`, specialized to
     `|B| ^ |B| * (∏ y, c y - h) ≤ (∑ x, b x - h) ^ |B|`.
2. **Scannable Object Specification and Full Reusability (`Section 2`):**
   - Deterministic `k`-component `ScannableSpec k c` with readable components, `Scan`, `Apply`,
     and `FullyReusable` component transitions.
3. **Asynchronous Shared-Memory Executions and Linearizability (`Section 3`):**
   - Single-step-per-primitive execution semantics `runExec`, process-set indistinguishability
     `IndistExec`, `ObstructionFree`, `SingleUpdater`, and explicit `LinearizableFrom` traces.
4. **Inline `Observation 3` (`Section 4`), `Lemmas 4–5` (`Section 5`), and `Lemma 6` (`Section 6`):**
   - Complete first-principles proofs of `W`-absence (`observation3_b`), `W`-exclusion (`observation3_a`),
     Ovens reachability/reset (`lemma4_reach`, `lemma5_reset`), hidden-process covering sets
     `X_h(B_x)` (`lemma6_covering_invariant`, `lemma6_state_count`), and `ovens22_covering_amgm_nat`.
-/

set_option autoImplicit false

namespace PNP.Ovens22ScannableSpaceCore

open scoped BigOperators

/-! ## Section 1: Pure-`Nat` Arithmetic and Multiplicative AM-GM -/

section NatArith

/-- Pure-`Nat` helper for the log-difference step: `(h + 1) * (c - h) ≥ c` whenever `h + 1 ≤ c`. -/
theorem nat_prod_sub_mul_succ_ge {c h : ℕ} (hc : h + 1 ≤ c) :
    c ≤ (h + 1) * (c - h) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  have hsub : h + 1 + d - h = d + 1 := by omega
  rw [hsub]
  have hmul : (h + 1) * (d + 1) = h + 1 + d + h * d := by ring
  omega

/-- Pure-`Nat` comparison between `∏ c_y` and `1 + ∑ (c_y - 1)` for positive components. -/
theorem sum_pred_add_one_le_prod {ι : Type*} (s : Finset ι) (c : ι → ℕ)
    (hc : ∀ y ∈ s, 1 ≤ c y) :
    1 + ∑ y ∈ s, (c y - 1) ≤ ∏ y ∈ s, c y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hca : 1 ≤ c a := hc a (Finset.mem_insert_self a s)
      have hcs : ∀ y ∈ s, 1 ≤ c y := fun y hy => hc y (Finset.mem_insert_of_mem hy)
      have ihs := ih hcs
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hprod_pos : 1 ≤ ∏ y ∈ s, c y :=
        Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun y hy => Nat.ne_of_gt (hcs y hy))
      have hmul : ∏ y ∈ s, c y + (c a - 1) ≤ c a * ∏ y ∈ s, c y := by
        obtain ⟨ca', hca'⟩ := Nat.exists_eq_add_of_le hca
        obtain ⟨p', hp'⟩ := Nat.exists_eq_add_of_le hprod_pos
        rw [hca', hp']
        have hsub : 1 + ca' - 1 = ca' := by omega
        rw [hsub]
        have hexp : (1 + ca') * (1 + p') = (1 + p') + ca' + ca' * p' := by ring
        omega
      omega

/-- Integer Bernoulli inequality `u ^ m + m * u ^ (m - 1) * v ≤ (u + v) ^ m` for `m ≥ 1`,
`u ≥ 0`, and `u + v ≥ 0`. -/
private theorem bernoulli_int {u v : ℤ} (hu : 0 ≤ u) (huv : 0 ≤ u + v) :
    ∀ {m : ℕ}, 1 ≤ m → u ^ m + (m : ℤ) * u ^ (m - 1) * v ≤ (u + v) ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | n + 2, _ => by
      have ih := bernoulli_int hu huv (m := n + 1) (by omega)
      rw [show n + 1 - 1 = n from rfl] at ih
      rw [show n + 2 - 1 = n + 1 from rfl]
      have hmul : (u ^ (n + 1) + ((n + 1 : ℕ) : ℤ) * u ^ n * v) * (u + v) ≤
          (u + v) ^ (n + 1) * (u + v) :=
        mul_le_mul_of_nonneg_right ih huv
      have hpow : (u + v) ^ (n + 1) * (u + v) = (u + v) ^ (n + 2) := by ring
      have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℤ) * u ^ n * v ^ 2 := by positivity
      have hexp :
          (u ^ (n + 1) + ((n + 1 : ℕ) : ℤ) * u ^ n * v) * (u + v) =
            u ^ (n + 2) + ((n + 2 : ℕ) : ℤ) * u ^ (n + 1) * v +
              ((n + 1 : ℕ) : ℤ) * u ^ n * v ^ 2 := by
        push_cast
        ring
      linarith

/-- Weighted two-term AM-GM inequality in `Nat`:
`(m + 1) ^ (m + 1) * A ^ m * B ≤ (m * A + B) ^ (m + 1)`. -/
theorem nat_weighted_two_amgm (A B m : ℕ) :
    (m + 1) ^ (m + 1) * A ^ m * B ≤ (m * A + B) ^ (m + 1) := by
  zify
  have hu : (0 : ℤ) ≤ ((m : ℤ) + 1) * (A : ℤ) := by positivity
  have huv : (0 : ℤ) ≤ ((m : ℤ) + 1) * (A : ℤ) + ((B : ℤ) - (A : ℤ)) := by
    have hmul : 0 ≤ (m : ℤ) * (A : ℤ) := by positivity
    linarith [Int.natCast_nonneg B]
  have hbern := bernoulli_int hu huv (m := m + 1) (by omega)
  rw [show m + 1 - 1 = m from rfl] at hbern
  have hlhs : (((m : ℤ) + 1) * (A : ℤ)) ^ (m + 1) +
      ((m + 1 : ℕ) : ℤ) * (((m : ℤ) + 1) * (A : ℤ)) ^ m * ((B : ℤ) - (A : ℤ)) =
      ((m : ℤ) + 1) ^ (m + 1) * (A : ℤ) ^ m * (B : ℤ) := by rw [mul_pow, mul_pow, pow_succ]; push_cast; ring
  rw [hlhs, show (((m : ℤ) + 1) * (A : ℤ) + ((B : ℤ) - (A : ℤ))) ^ (m + 1) =
    ((m : ℤ) * (A : ℤ) + (B : ℤ)) ^ (m + 1) by ring] at hbern
  exact hbern

/-- Inductive AM-GM step `(m + 1) ^ (m + 1) * S ^ m * x ≤ m ^ m * (S + x) ^ (m + 1)`. -/
theorem nat_step_amgm (S x m : ℕ) :
    (m + 1) ^ (m + 1) * S ^ m * x ≤ m ^ m * (S + x) ^ (m + 1) := by
  cases m with
  | zero => simp
  | succ k =>
      set m := k + 1
      have hw := nat_weighted_two_amgm S (m * x) m
      rw [show (m + 1) ^ (m + 1) * S ^ m * (m * x) = m * ((m + 1) ^ (m + 1) * S ^ m * x) by ring,
        show (m * S + m * x) ^ (m + 1) = m * (m ^ m * (S + x) ^ (m + 1)) by
          rw [show m * S + m * x = m * (S + x) by ring, mul_pow, pow_succ']; ring] at hw
      exact Nat.le_of_mul_le_mul_left hw (by omega)

/-- Pure-`Nat` multiplicative AM-GM inequality over any `Finset`:
`s.card ^ s.card * ∏ i ∈ s, f i ≤ (∑ i ∈ s, f i) ^ s.card`. -/
theorem finset_prod_amgm_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    s.card ^ s.card * ∏ i ∈ s, f i ≤ (∑ i ∈ s, f i) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.sum_insert ha]
      by_cases hm0 : s.card = 0
      · obtain rfl := Finset.card_eq_zero.1 hm0; simp
      · have hm_pos : 0 < s.card ^ s.card := Nat.pow_pos (Nat.pos_of_ne_zero hm0)
        have h1 : s.card ^ s.card * ((s.card + 1) ^ (s.card + 1) * (f a * ∏ i ∈ s, f i)) =
            ((s.card + 1) ^ (s.card + 1) * f a) * (s.card ^ s.card * ∏ i ∈ s, f i) := by ring
        have h3 : ((s.card + 1) ^ (s.card + 1) * f a) * (∑ i ∈ s, f i) ^ s.card =
            (s.card + 1) ^ (s.card + 1) * (∑ i ∈ s, f i) ^ s.card * f a := by ring
        have h5 : s.card ^ s.card * ((s.card + 1) ^ (s.card + 1) * (f a * ∏ i ∈ s, f i)) ≤
            s.card ^ s.card * (f a + ∑ i ∈ s, f i) ^ (s.card + 1) := by
          rw [Nat.add_comm (f a) (∑ i ∈ s, f i)]
          exact le_trans (le_trans (le_of_eq h1) (le_trans (Nat.mul_le_mul_left _ ih) (le_of_eq h3)))
            (nat_step_amgm (∑ i ∈ s, f i) (f a) s.card)
        exact Nat.le_of_mul_le_mul_left h5 hm_pos

/-- Pure-`Nat` multiplicative AM-GM bound specialized to `Fin m` and forbidden-value counts `g x`:
if `g x ≤ b x`, `∑ x, g x = h`, and `prodC - h ≤ ∏ x, (b x - g x)`, then
`m ^ m * (prodC - h) ≤ (∑ x, b x - h) ^ m`. -/
theorem prod_sub_amgm_nat {m prodC h : ℕ} (b g : Fin m → ℕ)
    (hgb : ∀ x : Fin m, g x ≤ b x) (hsum : ∑ x : Fin m, g x = h)
    (hprod : prodC - h ≤ ∏ x : Fin m, (b x - g x)) :
    m ^ m * (prodC - h) ≤ (∑ x : Fin m, b x - h) ^ m := by
  have hamgm := finset_prod_amgm_nat (Finset.univ : Finset (Fin m)) (fun x => b x - g x)
  simp only [Finset.card_univ, Fintype.card_fin] at hamgm
  have hsum_eq : ∑ x : Fin m, (b x - g x) = ∑ x : Fin m, b x - h := by
    have hadd : ∑ x : Fin m, ((b x - g x) + g x) = ∑ x : Fin m, b x :=
      Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hgb x)
    rw [Finset.sum_add_distrib, hsum] at hadd; omega
  rw [hsum_eq] at hamgm
  exact le_trans (Nat.mul_le_mul_left (m ^ m) hprod) hamgm

end NatArith

/-! ## Section 2: Scannable Object Specification and Full Reusability -/

section ScannableSpecSec

/-- Deterministic specification of a `k`-component scannable object `O` whose `y`-th component has
finite domain `Fin (c y)` (initially `0`), supports component invocations `Op y` (including a
non-mutating `readOp y`), and returns `Resp y`. -/
structure ScannableSpec (k : ℕ) (c : Fin k → ℕ) where
  -- Every component domain has at least one value (`0`).
  c_pos : ∀ y : Fin k, 0 < c y
  -- Invocation type supported by component `y`.
  Op : Fin k → Type
  -- Response type returned by component `y`.
  Resp : Fin k → Type
  -- Deterministic sequential specification `(newVal, resp) = compStep y oldVal op`.
  compStep : (y : Fin k) → Fin (c y) → Op y → Fin (c y) × Resp y
  -- Distinguished `Read` invocation on component `y`.
  readOp : (y : Fin k) → Op y
  -- Decoding function extracting the read value from the response to `readOp y`.
  readDecode : (y : Fin k) → Resp y → Fin (c y)
  -- `readOp y` leaves the component value unchanged.
  readOp_val : ∀ (y : Fin k) (v : Fin (c y)), (compStep y v (readOp y)).1 = v
  -- `readOp y` returns a response decoding to `v`.
  readOp_resp : ∀ (y : Fin k) (v : Fin (c y)),
    readDecode y (compStep y v (readOp y)).2 = v

/-- Vector of component values for a `k`-component scannable object. -/
abbrev Vec {k : ℕ} (c : Fin k → ℕ) : Type := (y : Fin k) → Fin (c y)

/-- All-zero initial vector `[0, ..., 0]` of a scannable object. -/
def zeroVec {k : ℕ} {c : Fin k → ℕ} (hc : ∀ y : Fin k, 0 < c y) : Vec c := fun y => ⟨0, hc y⟩

/-- Sequential fold of component operations on component `y`. -/
def ScannableSpec.compFold {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (y : Fin k) :
    Fin (c y) → List (O.Op y) → Fin (c y)
  | v, [] => v
  | v, op :: ops => O.compFold y (O.compStep y v op).1 ops

/-- Concatenation law for `compFold`. -/
theorem ScannableSpec.compFold_append {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (y : Fin k) (v : Fin (c y)) (ops₁ ops₂ : List (O.Op y)) :
    O.compFold y v (ops₁ ++ ops₂) = O.compFold y (O.compFold y v ops₁) ops₂ := by
  induction ops₁ generalizing v with | nil => rfl | cons op ops₁ ih => exact ih (O.compStep y v op).1

/-- Full reusability: every component `O[y]` can transition between any two values `u, v`. -/
def ScannableSpec.FullyReusable {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) : Prop :=
  ∀ (y : Fin k) (u v : Fin (c y)), ∃ ops : List (O.Op y), O.compFold y u ops = v

/-- Operations supported by the scannable object `O`: either `Apply(y, op)` or `Scan`. -/
abbrev ScannableOp {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) : Type := (Σ y : Fin k, O.Op y) ⊕ Unit

/-- Response type corresponding to a `ScannableOp O`. -/
def ScannableResp {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) : ScannableOp O → Type
  | .inl ⟨y, _⟩ => O.Resp y
  | .inr () => Vec c

/-- Sequential step of the scannable object `O` on state vector `v`. -/
def ScannableSpec.seqStep {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (v : Vec c) : (op : ScannableOp O) → Vec c × ScannableResp O op
  | .inl ⟨y, op⟩ => let res := O.compStep y (v y) op; (Function.update v y res.1, res.2)
  | .inr () => (v, v)

/-- Sequential fold of `Apply` operations starting from vector `v`. -/
def ScannableSpec.applyFold {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) :
    Vec c → List (Σ y : Fin k, O.Op y) → Vec c
  | v, [] => v
  | v, ⟨y, op⟩ :: ops => O.applyFold (Function.update v y (O.compStep y (v y) op).1) ops

/-- Concatenation law for `applyFold`. -/
theorem ScannableSpec.applyFold_append {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (v : Vec c) (ops₁ ops₂ : List (Σ y : Fin k, O.Op y)) :
    O.applyFold v (ops₁ ++ ops₂) = O.applyFold (O.applyFold v ops₁) ops₂ := by
  induction ops₁ generalizing v with | nil => rfl | cons p ops₁ ih => exact ih _

/-- Applying a list of operations purely on component `y` updates only coordinate `y`. -/
theorem ScannableSpec.applyFold_map_single {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (v : Vec c) (y : Fin k) (ops : List (O.Op y)) :
    O.applyFold v (ops.map (fun op => ⟨y, op⟩)) = Function.update v y (O.compFold y (v y) ops) := by
  induction ops generalizing v with
  | nil => simp [ScannableSpec.applyFold, ScannableSpec.compFold]
  | cons op ops ih =>
      simp only [List.map_cons, ScannableSpec.applyFold, ScannableSpec.compFold]
      rw [ih (Function.update v y (O.compStep y (v y) op).1)]
      simp only [Function.update_idem, Function.update_self]

end ScannableSpecSec

/-! ## Section 3: Shared-Memory Implementation Model and Linearizability -/

section SharedMemoryModel

/-- A deterministic shared base object with finite value domain `Dom`, initial value `init`,
primitives `Prim`, and sequential specification `spec`. -/
structure BaseObj where
  -- Value domain of the base object.
  Dom : Type
  [fintypeDom : Fintype Dom]
  [decEqDom : DecidableEq Dom]
  -- Initial value of the base object.
  init : Dom
  -- Invocations (primitives) supported by the base object.
  Prim : Type
  -- Responses returned by primitives.
  Resp : Type
  -- Deterministic sequential transition `(newVal, resp) = spec oldVal prim`.
  spec : Dom → Prim → Dom × Resp

attribute [instance] BaseObj.fintypeDom BaseObj.decEqDom

/-- An asynchronous `n`-process implementation `I` of a `k`-component scannable object `O` over
`numBase` shared base objects. -/
structure SharedMemImpl (n : ℕ) {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) where
  -- Number of shared base objects `|B|`.
  numBase : ℕ
  -- Base object specification for each index `x : Fin numBase`.
  base : Fin numBase → BaseObj
  -- Local state of process `i` while executing an operation `op`.
  ActiveState : (i : Fin n) → ScannableOp O → Type
  -- Operations allowed to process `i` (used to distinguish single-updater from multi-updater).
  allowedOp : Fin n → ScannableOp O → Prop
  -- Initial active state when idle process `i` begins `op`.
  initActive : (i : Fin n) → (op : ScannableOp O) → ActiveState i op
  -- Base object and primitive selected by process `i` in state `st`.
  nextAct : {i : Fin n} → {op : ScannableOp O} →
    ActiveState i op → Σ x : Fin numBase, (base x).Prim
  -- Transition of process `i` upon receiving the base response, either continuing in a new
  -- active state (`Sum.inl`) or returning the operation response (`Sum.inr`).
  nextStep : {i : Fin n} → {op : ScannableOp O} → (st : ActiveState i op) →
    (base (nextAct st).1).Resp → ActiveState i op ⊕ ScannableResp O op

/-- Configuration of a shared-memory implementation: base object values and per-process local
states (`none` denotes an idle process). -/
structure Config {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) where
  -- Current value stored in each base object `x`.
  baseVal : (x : Fin I.numBase) → (I.base x).Dom
  -- Local state of each process `i` (`none` = idle).
  procState : (i : Fin n) → Option (Σ op : ScannableOp O, I.ActiveState i op)

/-- Initial configuration `C₀` where every base object holds its initial value and every process
is idle. -/
def initConfig {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c} (I : SharedMemImpl n O) : Config I :=
  ⟨fun x => (I.base x).init, fun _ => none⟩

/-- Process-set idle predicate: every process in `P` is idle in configuration `C`. -/
def Config.IsIdleOn {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (C : Config I) (P : Fin n → Prop) : Prop :=
  ∀ i : Fin n, P i → C.procState i = none

/-- Process-set configuration indistinguishability (`C₁ ∼_P C₂`). -/
def Config.IndistOn {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (C₁ C₂ : Config I) (P : Fin n → Prop) : Prop :=
  ∀ i : Fin n, P i → C₁.procState i = C₂.procState i

/-- A single scheduler action: process `proc` either begins a new operation (`some op`) or takes
the next step of its ongoing operation (`none`). -/
structure SchedAction {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) where
  -- Process selected by the scheduler.
  proc : Fin n
  -- Operation invoked if idle, or `none` if continuing an ongoing operation.
  op? : Option (ScannableOp O)

/-- Recorded outcome of executing a single step. -/
structure StepOutcome {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) where
  -- Process taking the step.
  proc : Fin n
  -- Operation instance executed during this step.
  op : ScannableOp O
  -- `true` iff this step invoked a new operation from the idle state.
  started : Bool
  -- `some r` iff this step completed the operation and returned `r`.
  finished : Option (ScannableResp O op)
  -- Base object accessed by this step.
  baseIdx : Fin I.numBase
  -- Primitive applied to `baseIdx`.
  prim : (I.base baseIdx).Prim
  -- Response received from `baseIdx`.
  baseResp : (I.base baseIdx).Resp

/-- Execute one primitive step from active local state `st`. -/
noncomputable def stepFromActive {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) (C : Config I) (p : Fin n) (op : ScannableOp O)
    (started : Bool) (st : I.ActiveState p op) : StepOutcome I × Config I :=
  let res := (I.base (I.nextAct st).1).spec (C.baseVal (I.nextAct st).1) (I.nextAct st).2
  let baseVal' := Function.update C.baseVal (I.nextAct st).1 res.1
  match I.nextStep st res.2 with
  | .inl st' => (⟨p, op, started, none, (I.nextAct st).1, (I.nextAct st).2, res.2⟩,
      ⟨baseVal', Function.update C.procState p (some ⟨op, st'⟩)⟩)
  | .inr r => (⟨p, op, started, some r, (I.nextAct st).1, (I.nextAct st).2, res.2⟩,
      ⟨baseVal', Function.update C.procState p none⟩)

section
open Classical in
/-- Execute one scheduler action if valid in configuration `C`, returning the step outcome and
updated configuration. -/
noncomputable def stepExec {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) (C : Config I) (act : SchedAction (n := n) O) :
    Option (StepOutcome I × Config I) :=
  match C.procState act.proc, act.op? with
  | none, some op =>
      if _ : I.allowedOp act.proc op then
        some (stepFromActive I C act.proc op true (I.initActive act.proc op))
      else
        none
  | some ⟨op, st⟩, none =>
      some (stepFromActive I C act.proc op false st)
  | _, _ => none
end

/-- Execute a finite schedule `α` starting from configuration `C`. -/
noncomputable def runExec {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) : Config I → List (SchedAction (n := n) O) →
    Option (List (StepOutcome I) × Config I)
  | C, [] => some ([], C)
  | C, act :: rest =>
      match stepExec I C act with
      | none => none
      | some (out, C') =>
          match runExec I C' rest with
          | none => none
          | some (tr, C'') => some (out :: tr, C'')

/-- Characterization of a successful single step `stepExec I C act = some (out, C')`. -/
theorem stepExec_some {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C C' : Config I} {act : SchedAction (n := n) O}
    {out : StepOutcome I} (h : stepExec I C act = some (out, C')) :
    (∃ op, ∃ _ : I.allowedOp act.proc op,
      C.procState act.proc = none ∧ act.op? = some op ∧
      stepFromActive I C act.proc op true (I.initActive act.proc op) = (out, C')) ∨
    (∃ op st,
      C.procState act.proc = some ⟨op, st⟩ ∧ act.op? = none ∧
      stepFromActive I C act.proc op false st = (out, C')) := by
  unfold stepExec at h
  cases hps : C.procState act.proc with
  | none =>
      rw [hps] at h; cases hop : act.op? with
      | none => simp [hop] at h
      | some op =>
          rw [hop] at h; dsimp only at h
          by_cases hall : I.allowedOp act.proc op
          · simp only [hall, ↓reduceDIte, Option.some.injEq] at h; exact Or.inl ⟨op, hall, rfl, rfl, h⟩
          · simp only [hall, ↓reduceDIte] at h; simp at h
  | some s =>
      rcases s with ⟨op, st⟩; rw [hps] at h; cases hop : act.op? with
      | some _ => simp [hop] at h
      | none => rw [hop] at h; dsimp only at h; simp only [Option.some.injEq] at h; exact Or.inr ⟨op, st, rfl, rfl, h⟩

/-- Characterization of a non-empty successful schedule execution `runExec I C (act :: rest)`. -/
theorem runExec_cons_some {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C C'' : Config I} {act : SchedAction (n := n) O}
    {rest : List (SchedAction (n := n) O)} {tr : List (StepOutcome I)}
    (h : runExec I C (act :: rest) = some (tr, C'')) :
    ∃ out C' tr', stepExec I C act = some (out, C') ∧
      runExec I C' rest = some (tr', C'') ∧ tr = out :: tr' := by
  unfold runExec at h
  cases hs : stepExec I C act with
  | none => rw [hs] at h; simp at h
  | some p =>
      rcases p with ⟨out, C'⟩; rw [hs] at h; dsimp only at h
      cases hr : runExec I C' rest with
      | none => rw [hr] at h; simp at h
      | some q =>
          rcases q with ⟨tr', C'''⟩; rw [hr] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, hC⟩; subst hC; exact ⟨out, C', tr', rfl, hr, rfl⟩

/-- Trace length returned by `runExec` always equals schedule length. -/
theorem runExec_length {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C C' : Config I} {α : List (SchedAction (n := n) O)}
    {tr : List (StepOutcome I)} (h : runExec I C α = some (tr, C')) : tr.length = α.length := by
  induction α generalizing C tr with
  | nil => simp [runExec] at h; rcases h with ⟨rfl, _⟩; rfl
  | cons act α ih => obtain ⟨_, _, _, _, hr, rfl⟩ := runExec_cons_some h; simp [ih hr]

/-- `runExec` splits cleanly across schedule concatenation `α ++ β`. -/
theorem runExec_append {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) (C : Config I) (α β : List (SchedAction (n := n) O)) :
    runExec I C (α ++ β) =
      match runExec I C α with
      | none => none
      | some (tr₁, C₁) =>
          match runExec I C₁ β with
          | none => none
          | some (tr₂, C₂) => some (tr₁ ++ tr₂, C₂) := by
  induction α generalizing C with
  | nil => simp only [List.nil_append, runExec]; cases runExec I C β <;> rfl
  | cons act α ih =>
      simp only [List.cons_append, runExec]
      cases hstep : stepExec I C act with
      | none => rfl
      | some p =>
          rcases p with ⟨out, C'⟩; dsimp only; rw [ih C']
          cases h1 : runExec I C' α with
          | none => rfl
          | some q => rcases q with ⟨tr₁, C₁⟩; dsimp only; cases runExec I C₁ β <;> rfl

/-- Taking a prefix of a valid schedule yields the corresponding prefix of the trace. -/
theorem runExec_take {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C C' : Config I} {α : List (SchedAction (n := n) O)}
    {tr : List (StepOutcome I)} (h : runExec I C α = some (tr, C')) (m : ℕ) :
    ∃ C_m, runExec I C (α.take m) = some (tr.take m, C_m) := by
  induction α generalizing C tr m with
  | nil => simp [runExec] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨C, by simp [runExec]⟩
  | cons act α ih =>
      cases m with
      | zero => exact ⟨C, by simp [runExec]⟩
      | succ m =>
          obtain ⟨out, C₁, tr', hs, hr, rfl⟩ := runExec_cons_some h
          obtain ⟨C_m, hm⟩ := ih hr m
          exact ⟨C_m, by simp only [List.take_succ_cons, runExec, hs, hm]⟩

/-- `stepFromActive` updates only the stepping process's local state. -/
theorem stepFromActive_proc_other {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C : Config I} {p : Fin n} {op : ScannableOp O}
    {started : Bool} {st : I.ActiveState p op} {i : Fin n} (hne : i ≠ p) :
    (stepFromActive I C p op started st).2.procState i = C.procState i ∧
      (stepFromActive I C p op started st).1.proc = p := by
  unfold stepFromActive; dsimp only; split <;> exact ⟨Function.update_of_ne hne _ _, rfl⟩

/-- Every process outside `act.proc` stays untouched across `stepExec`. -/
theorem stepExec_proc_other {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C C' : Config I} {act : SchedAction (n := n) O}
    {out : StepOutcome I} (h : stepExec I C act = some (out, C'))
    {i : Fin n} (hne : i ≠ act.proc) :
    C'.procState i = C.procState i ∧ out.proc = act.proc := by
  rcases stepExec_some h with ⟨op, _, _, _, hsf⟩ | ⟨op, st, _, _, hsf⟩
  · have := stepFromActive_proc_other (I := I) (C := C) (p := act.proc) (op := op)
      (started := true) (st := I.initActive act.proc op) hne
    rwa [hsf] at this
  · have := stepFromActive_proc_other (I := I) (C := C) (p := act.proc) (op := op)
      (started := false) (st := st) hne
    rwa [hsf] at this

/-- A schedule `α` is `P`-only if every step in `α` belongs to a process satisfying `P`. -/
def IsOnlyOn {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (P : Fin n → Prop) (α : List (SchedAction (n := n) O)) : Prop :=
  ∀ act ∈ α, P act.proc

/-- Every process `i` with `¬ P i` retains its exact local state throughout a `P`-only schedule. -/
theorem runExec_proc_invariant_outside {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {P : Fin n → Prop} {C C' : Config I}
    {α : List (SchedAction (n := n) O)} {tr : List (StepOutcome I)}
    (honly : IsOnlyOn O P α) (hrun : runExec I C α = some (tr, C'))
    {i : Fin n} (hni : ¬ P i) : C'.procState i = C.procState i := by
  induction α generalizing C tr with
  | nil => simp [runExec] at hrun; rcases hrun with ⟨_, rfl⟩; rfl
  | cons act α ih =>
      obtain ⟨out, C₁, tr', hs, hr, rfl⟩ := runExec_cons_some hrun
      have hne : i ≠ act.proc := fun heq => hni (heq ▸ honly act (List.mem_cons_self ..))
      exact (ih (fun a ha => honly a (List.mem_cons_of_mem _ ha)) hr).trans (stepExec_proc_other hs hne).1

/-- Every trace outcome produced by a `P`-only schedule satisfies `P out.proc`. -/
theorem runExec_trace_only_on {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {P : Fin n → Prop} {C C' : Config I}
    {α : List (SchedAction (n := n) O)} {tr : List (StepOutcome I)}
    (honly : IsOnlyOn O P α) (hrun : runExec I C α = some (tr, C')) :
    ∀ out ∈ tr, P out.proc := by
  induction α generalizing C tr with
  | nil => simp [runExec] at hrun; rcases hrun with ⟨rfl, _⟩; simp
  | cons act α ih =>
      obtain ⟨out, C₁, tr', hs, hr, rfl⟩ := runExec_cons_some hrun
      have hout_p : out.proc = act.proc := by
        rcases stepExec_some hs with ⟨op, _, _, _, hsf⟩ | ⟨op, st, _, _, hsf⟩
        · have h := congrArg (fun p => p.1.proc) hsf; unfold stepFromActive at h; dsimp only at h
          split at h <;> exact h.symm
        · have h := congrArg (fun p => p.1.proc) hsf; unfold stepFromActive at h; dsimp only at h
          split at h <;> exact h.symm
      intro o ho; rcases List.mem_cons.1 ho with rfl | ho'
      · rw [hout_p]; exact honly act (List.mem_cons_self ..)
      · exact ih (fun a ha => honly a (List.mem_cons_of_mem _ ha)) hr o ho'

/-- Trace projection onto process set `P` for execution indistinguishability. -/
def traceProj {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (P : Fin n → Prop) [DecidablePred P]
    (tr : List (StepOutcome I)) : List (StepOutcome I) :=
  tr.filter (fun out => decide (P out.proc))

/-- Two executions `(C₁, α₁)` and `(C₂, α₂)` are indistinguishable to `P` (`α₁ ∼_P α₂`) if
`C₁ ∼_P C₂` and `P`-processes observe the exact same sequence of step outcomes. -/
def IndistExec {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) (P : Fin n → Prop) [DecidablePred P]
    (C₁ C₂ : Config I) (α₁ α₂ : List (SchedAction (n := n) O)) : Prop :=
  C₁.IndistOn C₂ P ∧ ∃ tr₁ C₁' tr₂ C₂',
    runExec I C₁ α₁ = some (tr₁, C₁') ∧ runExec I C₂ α₂ = some (tr₂, C₂') ∧
    traceProj P tr₁ = traceProj P tr₂ ∧ C₁'.IndistOn C₂' P

/-- `traceProj` distributes over trace concatenation. -/
theorem traceProj_append {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (P : Fin n → Prop) [DecidablePred P]
    (tr₁ tr₂ : List (StepOutcome I)) :
    traceProj P (tr₁ ++ tr₂) = traceProj P tr₁ ++ traceProj P tr₂ := by
  unfold traceProj; exact List.filter_append _ _

private theorem stepFromActive_indist_of_base_eq {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C₁ C₂ : Config I} {p : Fin n} {op : ScannableOp O}
    {started : Bool} {st : I.ActiveState p op}
    (hbase : C₁.baseVal (I.nextAct st).1 = C₂.baseVal (I.nextAct st).1) :
    (stepFromActive I C₁ p op started st).1 = (stepFromActive I C₂ p op started st).1 ∧
    (stepFromActive I C₁ p op started st).2.procState p =
      (stepFromActive I C₂ p op started st).2.procState p := by
  unfold stepFromActive; dsimp only; rw [hbase]; split <;> simp [Function.update_self]

/-- A single-step simulation lemma (`[Attiya-Ellen]`): if `C₁ ∼_{p} C₂`, process `p` has matching
next step on base object `w` with `C₁.baseVal w = C₂.baseVal w`, then taking the same action
for `p` produces identical outcomes and indistinguishable post-configurations for `p`. -/
theorem single_step_indist_of_base_eq {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C₁ C₂ : Config I} {p : Fin n}
    (hind : C₁.procState p = C₂.procState p)
    (act : SchedAction (n := n) O) (hproc : act.proc = p)
    {out₁ : StepOutcome I} {C₁' : Config I}
    (hstep₁ : stepExec I C₁ act = some (out₁, C₁'))
    (hbase : C₁.baseVal out₁.baseIdx = C₂.baseVal out₁.baseIdx) :
    ∃ C₂', stepExec I C₂ act = some (out₁, C₂') ∧ C₁'.procState p = C₂'.procState p := by
  subst hproc
  rcases stepExec_some hstep₁ with ⟨op, hall, hps, hop, hsf⟩ | ⟨op, st, hps, hop, hsf⟩
  · have h1 : out₁ = (stepFromActive I C₁ act.proc op true (I.initActive act.proc op)).1 :=
      (congrArg Prod.fst hsf).symm
    have hbx : out₁.baseIdx = (I.nextAct (I.initActive act.proc op)).1 := by
      rw [h1]; unfold stepFromActive; dsimp only; split <;> rfl
    rw [hbx] at hbase
    obtain ⟨h_out, h_proc⟩ := stepFromActive_indist_of_base_eq (I := I) (C₁ := C₁) (C₂ := C₂)
      (st := I.initActive act.proc op) hbase
    have hc1' := congrArg (fun p => p.2.procState act.proc) hsf.symm
    refine ⟨(stepFromActive I C₂ act.proc op true (I.initActive act.proc op)).2, ?_, hc1'.trans h_proc⟩
    unfold stepExec; rw [← hind, hps, hop]; dsimp only; simp only [hall, ↓reduceDIte]
    exact congrArg some (Prod.ext (h_out.symm.trans h1.symm) rfl)
  · have h1 : out₁ = (stepFromActive I C₁ act.proc op false st).1 := (congrArg Prod.fst hsf).symm
    have hbx : out₁.baseIdx = (I.nextAct st).1 := by
      rw [h1]; unfold stepFromActive; dsimp only; split <;> rfl
    rw [hbx] at hbase
    obtain ⟨h_out, h_proc⟩ := stepFromActive_indist_of_base_eq (I := I) (C₁ := C₁) (C₂ := C₂) (st := st) hbase
    have hc1' : C₁'.procState act.proc =
        (stepFromActive I C₁ act.proc op false st).2.procState act.proc :=
      congrArg (fun p => p.2.procState act.proc) hsf.symm
    refine ⟨(stepFromActive I C₂ act.proc op false st).2, ?_, hc1'.trans h_proc⟩
    unfold stepExec; rw [← hind, hps, hop]; dsimp only
    exact congrArg some (Prod.ext (h_out.symm.trans h1.symm) rfl)

/-- Single-updater condition: process `0` (`p₀`) is the sole updater; all other processes
`i ≠ 0` can only invoke `Scan`. -/
def SingleUpdater {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) : Prop :=
  ∀ (i : Fin n) (op : ScannableOp O), i.val ≠ 0 → I.allowedOp i op → op = .inr ()

/-- Reachable configuration from `initC` under `runExec`. -/
def Reachable {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) (initC C : Config I) : Prop :=
  ∃ α tr, runExec I initC α = some (tr, C)

/-- Obstruction-freedom: from any reachable configuration where process `i` has an ongoing
operation, running `i` solo completes that operation in finitely many `started = false` steps. -/
def ObstructionFree {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) (initC : Config I) : Prop :=
  ∀ (C : Config I) (i : Fin n), Reachable I initC C → (C.procState i).isSome →
    ∃ (β : List (SchedAction (n := n) O)) (tr : List (StepOutcome I)) (C' : Config I),
      runExec I C β = some (tr, C') ∧
      IsOnlyOn O (fun p => p = i) β ∧
      (∀ out ∈ tr, out.started = false) ∧
      C'.procState i = none ∧
      (∀ m (hm : m < tr.length), (tr[m]).finished.isSome ↔ m + 1 = tr.length)

/-- Extract the chronological sequence of `Apply(y, op)` invocations from an execution trace. -/
def applyHistory {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} : List (StepOutcome I) → List (Σ y : Fin k, O.Op y)
  | [] => []
  | out :: rest =>
      match out.started, out.op with
      | true, .inl ⟨y, op⟩ => ⟨y, op⟩ :: applyHistory rest
      | _, _ => applyHistory rest

/-- `applyHistory` distributes over trace concatenation. -/
theorem applyHistory_append {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (tr₁ tr₂ : List (StepOutcome I)) :
    applyHistory (tr₁ ++ tr₂) = applyHistory tr₁ ++ applyHistory tr₂ := by
  induction tr₁ with
  | nil => rfl
  | cons out tr₁ ih =>
      rcases out with ⟨_, op, started, _, _, _, _⟩; cases started <;> cases op <;> simp [applyHistory, ih]

/-- Value of the scannable object `O` after executing the `Apply` history of `tr` from `v₀`. -/
def objValOfTrace {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (v₀ : Vec c) (tr : List (StepOutcome I)) : Vec c :=
  O.applyFold v₀ (applyHistory tr)

/-- Predicate stating that operation instance invoked at step `s` completes at step `e` with
response `r`. -/
def CompleteAt {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (tr : List (StepOutcome I))
    (s e : Fin tr.length) (r : ScannableResp O (tr[s]).op) : Prop :=
  (tr[s]).started = true ∧
  s.1 ≤ e.1 ∧
  ∃ heq : (tr[e]).op = (tr[s]).op,
    (tr[e]).proc = (tr[s]).proc ∧
    (tr[e]).finished = some (heq ▸ r) ∧
    (∀ m : Fin tr.length, s.1 < m.1 → m.1 < e.1 → (tr[m]).proc = (tr[s]).proc →
      (tr[m]).finished = none ∧ (tr[m]).started = false)

/-- An entry in a linearization of `tr`: operation invocation step `idx` paired with its
linearized response `resp`. -/
structure LinItem {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (tr : List (StepOutcome I)) where
  -- Step index where the operation was invoked.
  idx : Fin tr.length
  -- Linearized response assigned to this operation instance.
  resp : ScannableResp O (tr[idx]).op

/-- Sequential validity of a linearization list `Π` starting from object state `v`. -/
def LinSeqValid {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)}
    (v : Vec c) : List (LinItem tr) → Prop
  | [] => True
  | item :: rest =>
      item.resp = (O.seqStep v (tr[item.idx]).op).2 ∧
      LinSeqValid (O.seqStep v (tr[item.idx]).op).1 rest

/-- A valid linearization `Π` of execution trace `tr` starting from object state `v₀`. -/
structure Linearization {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (v₀ : Vec c) (tr : List (StepOutcome I)) where
  -- Ordered list of linearized operation instances and responses.
  items : List (LinItem tr)
  -- Every item in `items` corresponds to an invocation step.
  all_started : ∀ item ∈ items, (tr[item.idx]).started = true
  -- Each invocation step appears at most once.
  nodup_idx : (items.map LinItem.idx).Nodup
  -- Every complete operation instance appears in `items` with its actual response.
  complete_mem : ∀ (s e : Fin tr.length) (r : ScannableResp O (tr[s]).op),
    CompleteAt tr s e r → ⟨s, r⟩ ∈ items
  -- Real-time ordering: if `s₁` completes at `e₁` strictly before `item₂` starts, then `s₁`
  -- precedes `item₂` in `items`.
  realtime : ∀ (s₁ e₁ : Fin tr.length) (r₁ : ScannableResp O (tr[s₁]).op)
    (item₂ : LinItem tr), CompleteAt tr s₁ e₁ r₁ → item₂ ∈ items → e₁.1 < item₂.idx.1 →
    ∃ i : Fin items.length, ∃ j : Fin items.length,
      i.1 < j.1 ∧ items[i].idx = s₁ ∧ items[j].idx = item₂.idx
  -- Sequential specification of `O` is satisfied along `items` starting from `v₀`.
  seq_valid : LinSeqValid v₀ items

/-- An implementation `I` is linearizable from initial configuration `initC` with initial object
value `v₀` if every reachable execution trace from `initC` admits a `Linearization`. -/
def LinearizableFrom {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) (initC : Config I) (v₀ : Vec c) : Prop :=
  ∀ (α : List (SchedAction (n := n) O)) (tr : List (StepOutcome I)) (C' : Config I),
    runExec I initC α = some (tr, C') → Nonempty (Linearization v₀ tr)

end SharedMemoryModel

/-! ## Section 4: Single-Updater Invariance and Inline `Observation 3` -/

section Observation3Sec

/-- Valid completion schedule for `p₀` starting from `C`: `p₀`-only, no new invocations
(`started = false`), leaving `p₀` idle (`procState = none`). -/
def IsP0Completion {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) (C : Config I)
    (α' : List (SchedAction (n := n) O)) : Prop :=
  ∃ tr' C', runExec I C α' = some (tr', C') ∧
    IsOnlyOn O (fun p => p.val = 0) α' ∧
    (∀ out ∈ tr', out.started = false) ∧
    (∀ i : Fin n, i.val = 0 → C'.procState i = none)

/-- `W`-absence of execution `α` from `Cγ` (reached by `γ` from `initC`): for every `p₀`-completion
`α'` from `Cα`, every `p₀`-idle prefix along `α ++ α'` yields an object value outside `W`. -/
def WAbsent {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) (initC : Config I) (v₀ : Vec c)
    (γ α : List (SchedAction (n := n) O)) (W : Finset (Vec c)) : Prop :=
  ∃ (trγ : List (StepOutcome I)) (Cγ : Config I)
    (trα : List (StepOutcome I)) (Cα : Config I),
    runExec I initC γ = some (trγ, Cγ) ∧
    (∀ i : Fin n, i.val = 0 → Cγ.procState i = none) ∧
    runExec I Cγ α = some (trα, Cα) ∧
    (∀ (α' : List (SchedAction (n := n) O)) (tr' : List (StepOutcome I)) (C' : Config I),
      runExec I Cα α' = some (tr', C') →
      IsOnlyOn O (fun p => p.val = 0) α' →
      (∀ out ∈ tr', out.started = false) →
      (∀ i : Fin n, i.val = 0 → C'.procState i = none) →
      ∀ m ≤ (trα ++ tr').length,
        ∀ (tr_m : List (StepOutcome I)) (C_m : Config I),
          runExec I Cγ ((α ++ α').take m) = some (tr_m, C_m) →
          (∀ i : Fin n, i.val = 0 → C_m.procState i = none) →
          objValOfTrace v₀ (trγ ++ tr_m) ∉ W)

/-- Every step outcome with `started = true` satisfies `I.allowedOp out.proc out.op`. -/
theorem stepExec_allowedOp {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C C' : Config I} {act : SchedAction (n := n) O}
    {out : StepOutcome I} (h : stepExec I C act = some (out, C'))
    (hst : out.started = true) :
    I.allowedOp out.proc out.op := by
  rcases stepExec_some h with ⟨op, hall, _, _, hsf⟩ | ⟨op, st, _, _, hsf⟩
  · have h1 : out = (stepFromActive I C act.proc op true (I.initActive act.proc op)).1 :=
      (congrArg Prod.fst hsf).symm
    have hproc : out.proc = act.proc := by
      rw [h1]; unfold stepFromActive; dsimp only; split <;> rfl
    have hop : out.op = op := by rw [h1]; unfold stepFromActive; dsimp only; split <;> rfl
    rw [hproc, hop]; exact hall
  · have hf : out.started = false := by
      have h1 : out = (stepFromActive I C act.proc op false st).1 := (congrArg Prod.fst hsf).symm
      rw [h1]; unfold stepFromActive; dsimp only; split <;> rfl
    rw [hf] at hst; exact absurd hst (by decide)

/-- Every step in a valid trace produced from `C` satisfies `started = true → allowedOp`. -/
theorem runExec_allowedOp {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C C' : Config I} {α : List (SchedAction (n := n) O)}
    {tr : List (StepOutcome I)} (h : runExec I C α = some (tr, C')) :
    ∀ out ∈ tr, out.started = true → I.allowedOp out.proc out.op := by
  induction α generalizing C tr with
  | nil => simp [runExec] at h; rcases h with ⟨rfl, _⟩; simp
  | cons act α ih =>
      obtain ⟨out, C₁, tr', hs, hr, rfl⟩ := runExec_cons_some h; intro o ho hst
      exact (List.mem_cons.1 ho).elim (fun e => by subst e; exact stepExec_allowedOp hs hst)
        (fun ho' => ih hr o ho' hst)

/-- Trace invariance: a trace with no `started = true` `p₀` steps adds nothing to `applyHistory`
under `SingleUpdater I`. -/
theorem applyHistory_eq_nil_of_no_p0_start {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (hsu : SingleUpdater I) {tr : List (StepOutcome I)}
    (hallow : ∀ out ∈ tr, out.started = true → I.allowedOp out.proc out.op)
    (hno : ∀ out ∈ tr, out.started = true → out.proc.val ≠ 0) : applyHistory tr = [] := by
  induction tr with
  | nil => rfl
  | cons out tr ih =>
      have hrest := ih (fun o ho => hallow o (List.mem_cons_of_mem _ ho))
        (fun o ho => hno o (List.mem_cons_of_mem _ ho))
      rcases out with ⟨proc, op, started, _, _, _, _⟩; cases started with
      | false => simp [applyHistory, hrest]
      | true =>
          have hop : op = .inr () :=
            hsu proc op (hno _ (List.mem_cons_self ..) rfl) (hallow _ (List.mem_cons_self ..) rfl)
          simp [applyHistory, hop, hrest]

/-- From any reachable configuration `C`, there exists a valid `p₀`-completion schedule `α'`
under `ObstructionFree I initC`. -/
theorem exists_p0_completion {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC C : Config I}
    (hof : ObstructionFree I initC) (hreach : Reachable I initC C) : ∃ α', IsP0Completion I C α' := by
  by_cases hn : 0 < n
  · let p0 : Fin n := ⟨0, hn⟩
    cases hp0 : C.procState p0 with
    | none =>
        refine ⟨[], [], C, rfl, fun _ h => by simp at h, fun _ h => by simp at h, fun i hi => ?_⟩
        rw [show i = p0 from Fin.ext hi]; exact hp0
    | some s =>
        obtain ⟨β, tr', C', hrun, honly, hst, hidle, _⟩ := hof C p0 hreach (by simp [hp0])
        exact ⟨β, tr', C', hrun, fun act ha => by rw [honly act ha], hst, fun i hi => by
          rw [show i = p0 from Fin.ext hi]; exact hidle⟩
  · have hn0 : n = 0 := by omega
    exact ⟨[], [], C, rfl, fun _ h => by simp at h, fun _ h => by simp at h, fun i => Fin.elim0 (hn0 ▸ i)⟩

/-- **Observation 3 (b):** Under `SingleUpdater` and `ObstructionFree`, any scanner-only
execution `β` starting from `Cα` is a `W`-absent extension of `α`. -/
theorem observation3_b {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC : Config I} {v₀ : Vec c}
    (hsu : SingleUpdater I) (hof : ObstructionFree I initC)
    {γ α β : List (SchedAction (n := n) O)} {W : Finset (Vec c)}
    (hw : WAbsent I initC v₀ γ α W) (hscan : IsOnlyOn O (fun p => p.val ≠ 0) β)
    (hvalid : ∃ trγ Cγ trα Cα trβ Cβ, runExec I initC γ = some (trγ, Cγ) ∧
      runExec I Cγ α = some (trα, Cα) ∧ runExec I Cα β = some (trβ, Cβ)) :
    WAbsent I initC v₀ γ (α ++ β) W := by
  rcases hw with ⟨trγ, Cγ, trα, Cα, hγ, hγ_idle, hα, hcomp⟩
  rcases hvalid with ⟨trγ', Cγ', trα', Cα', trβ, Cβ, hγ', hα', hβ⟩
  rw [hγ] at hγ'; cases hγ'; rw [hα] at hα'; cases hα'
  refine ⟨trγ, Cγ, trα ++ trβ, Cβ, hγ, hγ_idle, by simp [runExec_append, hα, hβ], ?_⟩
  intro α'' tr'' C'' hα'' honly'' hst'' hidle'' m hm tr_m C_m htake hCm_idle
  have hreachCα : Reachable I initC Cα := ⟨γ ++ α, trγ ++ trα, by simp [runExec_append, hγ, hα]⟩
  obtain ⟨α₀, tr₀, C₀, hα₀, honly₀, hst₀, hidle₀⟩ := exists_p0_completion (C := Cα) hof hreachCα
  by_cases hm_le : m ≤ α.length
  · rw [List.append_assoc, List.take_append_of_le_length hm_le, ← List.take_append_of_le_length hm_le] at htake
    have hlen₀ := runExec_length hα₀; have hlenα := runExec_length hα
    have hlenβ := runExec_length hβ; have hlen'' := runExec_length hα''
    exact hcomp α₀ tr₀ C₀ hα₀ honly₀ hst₀ hidle₀ m (by simp; omega) tr_m C_m htake hCm_idle
  · have hm_gt : α.length < m := Nat.lt_of_not_le hm_le
    rw [List.append_assoc, List.take_append, List.take_of_length_le (le_of_lt hm_gt), runExec_append, hα] at htake
    dsimp only at htake
    cases hrem : runExec I Cα ((β ++ α'').take (m - α.length)) with
    | none => simp [hrem] at htake
    | some p =>
        rcases p with ⟨tr_rem, C_rem⟩; simp [hrem] at htake; rcases htake with ⟨rfl, _⟩
        have hfull₀ : runExec I Cγ (α ++ α₀) = some (trα ++ tr₀, C₀) := by simp [runExec_append, hα, hα₀]
        have hnotW := hcomp α₀ tr₀ C₀ hα₀ honly₀ hst₀ hidle₀ (trα ++ tr₀).length (le_refl _) (trα ++ tr₀) C₀
          (by rw [List.take_of_length_le (by simp [runExec_length hα, runExec_length hα₀])]; exact hfull₀) hidle₀
        have hfull_rem : runExec I Cα (β ++ α'') = some (trβ ++ tr'', C'') := by simp [runExec_append, hβ, hα'']
        have hno_p0_full : ∀ out ∈ trβ ++ tr'', out.started = true → out.proc.val ≠ 0 := fun out ho hst => by
          rcases List.mem_append.1 ho with hoβ | ho''
          · exact runExec_trace_only_on hscan hβ out hoβ
          · exact absurd (hst'' out ho'') (by rw [hst]; decide)
        have hsub_tr_rem : ∀ out ∈ tr_rem, out ∈ trβ ++ tr'' := fun out ho => by
          obtain ⟨_, hdrop⟩ := runExec_take hfull_rem (m - α.length)
          rw [hrem] at hdrop; cases hdrop; exact List.mem_of_mem_take ho
        have happ_rem : applyHistory tr_rem = [] := applyHistory_eq_nil_of_no_p0_start hsu
          (fun out ho hst => runExec_allowedOp hfull_rem out (hsub_tr_rem out ho) hst)
          (fun out ho hst => hno_p0_full out (hsub_tr_rem out ho) hst)
        have happ_₀ : applyHistory tr₀ = [] := applyHistory_eq_nil_of_no_p0_start hsu (runExec_allowedOp hα₀)
          (fun out ho hst => absurd (hst₀ out ho) (by rw [hst]; decide))
        simpa [objValOfTrace, applyHistory_append, happ_rem, happ_₀] using hnotW

/-- Boolean predicate identifying whether a step outcome invokes an `Apply` operation. -/
def isApplyStep {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (out : StepOutcome I) : Bool :=
  out.started && match out.op with | .inl _ => true | .inr _ => false

/-- Extract the component operation `(y, op)` from a step outcome if it is an `Apply`. -/
def stepApplyOp? {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (out : StepOutcome I) : Option (Σ y : Fin k, O.Op y) :=
  if out.started then match out.op with | .inl p => some p | .inr _ => none else none

/-- Extract all `Apply` operations from the items of a linearization trace. -/
def linApplyOps {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} (items : List (LinItem tr)) :
    List (Σ y : Fin k, O.Op y) :=
  items.filterMap fun it => match (tr[it.idx]).op with | .inl p => some p | .inr _ => none

private theorem linApplyOps_cons {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} (item : LinItem tr) (rest : List (LinItem tr)) :
    linApplyOps (item :: rest) =
      match (tr[item.idx]).op with | .inl p => p :: linApplyOps rest | .inr _ => linApplyOps rest := by
  simp only [linApplyOps, List.filterMap_cons]; cases (tr[item.idx]).op <;> rfl

/-- Folding `O.seqStep` along a valid linearization `items` tracks `O.applyFold` on `linApplyOps`
and evaluates the response at any index `q`. -/
theorem linSeqValid_fold {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} :
    ∀ (v : Vec c) (items : List (LinItem tr)), LinSeqValid v items → ∀ (q : Fin items.length),
      items[q].resp =
        (O.seqStep (O.applyFold v (linApplyOps (items.take q.1))) (tr[items[q].idx]).op).2 := by
  intro v items hval q; induction items generalizing v with
  | nil => exact Fin.elim0 q
  | cons item rest ih =>
      rcases q with ⟨idx, hidx⟩; rcases hval with ⟨hhead, hrest⟩
      cases idx with
      | zero =>
          change item.resp = (O.seqStep (O.applyFold v (linApplyOps [])) (tr[item.idx]).op).2
          simpa [linApplyOps, ScannableSpec.applyFold] using hhead
      | succ m =>
          have hm : m < rest.length := Nat.lt_of_succ_lt_succ hidx
          have ih_m := ih (O.seqStep v (tr[item.idx]).op).1 hrest ⟨m, hm⟩
          change rest[m].resp =
            (O.seqStep (O.applyFold v (linApplyOps ((item :: rest).take (m + 1)))) (tr[rest[m].idx]).op).2
          rw [List.take_succ_cons, linApplyOps_cons]
          cases hop : (tr[item.idx]).op with
          | inl p => rw [hop] at ih_m; simpa [ScannableSpec.seqStep, ScannableSpec.applyFold] using ih_m
          | inr u => rw [hop] at ih_m; simpa [ScannableSpec.seqStep] using ih_m

private theorem stepExec_proc_eq {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C C' : Config I} {act : SchedAction (n := n) O}
    {out : StepOutcome I} (h : stepExec I C act = some (out, C')) : out.proc = act.proc := by
  rcases stepExec_some h with ⟨op, _, _, _, hsf⟩ | ⟨op, st, _, _, hsf⟩ <;>
    · have := congrArg (fun x => x.1.proc) hsf
      unfold stepFromActive at this; dsimp only at this; split at this <;> exact this.symm

private theorem stepExec_proc_inv {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C C' : Config I} {act : SchedAction (n := n) O}
    {out : StepOutcome I} (h : stepExec I C act = some (out, C')) (p : Fin n) :
    (C.procState p = none → out.proc = p →
      out.started = true ∧
      ((∃ r, out.finished = some r ∧ C'.procState p = none) ∨
       (out.finished = none ∧ ∃ st', C'.procState p = some ⟨out.op, st'⟩))) ∧
    (∀ op₀ st₀, C.procState p = some ⟨op₀, st₀⟩ → out.proc = p →
      out.started = false ∧ out.op = op₀ ∧
      ((∃ r, out.finished = some r ∧ C'.procState p = none) ∨
       (out.finished = none ∧ ∃ st', C'.procState p = some ⟨op₀, st'⟩))) := by
  have pact : ∀ {op st stf}, out = (stepFromActive I C act.proc op stf st).1 → out.proc = p → act.proc = p := by
    intro op st stf ho hp; rw [ho] at hp; unfold stepFromActive at hp; dsimp only at hp; split at hp <;> exact hp
  constructor
  · intro hnone hp
    rcases stepExec_some h with ⟨op, _, hps, _, hsf⟩ | ⟨op, st, hps, _, hsf⟩
    · have hout := (congrArg Prod.fst hsf).symm; have hC' := (congrArg Prod.snd hsf).symm
      obtain rfl := pact hout hp; unfold stepFromActive at hout hC'; dsimp only at hout hC'
      cases hns : I.nextStep (I.initActive act.proc op)
          ((I.base (I.nextAct (I.initActive act.proc op)).1).spec
            (C.baseVal (I.nextAct (I.initActive act.proc op)).1) (I.nextAct (I.initActive act.proc op)).2).2 with
      | inl st' => rw [hns] at hout hC'; dsimp only at hout hC'; rw [hout, hC']
                   exact ⟨rfl, Or.inr ⟨rfl, st', Function.update_self ..⟩⟩
      | inr r => rw [hns] at hout hC'; dsimp only at hout hC'; rw [hout, hC']
                 exact ⟨rfl, Or.inl ⟨r, rfl, Function.update_self ..⟩⟩
    · obtain rfl := pact (congrArg Prod.fst hsf).symm hp; simp [hnone] at hps
  · intro op₀ st₀ hsome hp
    rcases stepExec_some h with ⟨op, _, hps, _, hsf⟩ | ⟨op, st, hps, _, hsf⟩
    · obtain rfl := pact (congrArg Prod.fst hsf).symm hp; simp [hsome] at hps
    · have hout := (congrArg Prod.fst hsf).symm; have hC' := (congrArg Prod.snd hsf).symm
      obtain rfl := pact hout hp; rw [hsome] at hps; cases hps
      unfold stepFromActive at hout hC'; dsimp only at hout hC'
      cases hns : I.nextStep st₀
          ((I.base (I.nextAct st₀).1).spec (C.baseVal (I.nextAct st₀).1) (I.nextAct st₀).2).2 with
      | inl st' => rw [hns] at hout hC'; dsimp only at hout hC'; rw [hout, hC']
                   exact ⟨rfl, rfl, Or.inr ⟨rfl, st', Function.update_self ..⟩⟩
      | inr r => rw [hns] at hout hC'; dsimp only at hout hC'; rw [hout, hC']
                 exact ⟨rfl, rfl, Or.inl ⟨r, rfl, Function.update_self ..⟩⟩

private theorem find_finish_of_ongoing {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} :
    ∀ (α : List (SchedAction (n := n) O)) (C C' : Config I) (tr : List (StepOutcome I))
      (p : Fin n) (op₀ : ScannableOp O) (st₀ : I.ActiveState p op₀),
      runExec I C α = some (tr, C') → C.procState p = some ⟨op₀, st₀⟩ → C'.procState p = none →
      ∃ (e : Fin tr.length) (heq : (tr[e]).op = op₀) (r : ScannableResp O op₀),
        (tr[e]).proc = p ∧ (tr[e]).started = false ∧ (tr[e]).finished = some (heq ▸ r) ∧
        (∀ m : Fin tr.length, m.1 < e.1 → (tr[m]).proc = p →
          (tr[m]).finished = none ∧ (tr[m]).started = false)
  | [], C, C', tr, p, op₀, st₀, hrun, hsome, hidle => by
      simp [runExec] at hrun; rcases hrun with ⟨_, rfl⟩; simp [hsome] at hidle
  | act :: rest, C, C'', tr, p, op₀, st₀, hrun, hsome, hidle => by
      obtain ⟨out, C₁, tr', hs, hr, rfl⟩ := runExec_cons_some hrun
      by_cases hp : out.proc = p
      · obtain ⟨hst, hop, hres⟩ := (stepExec_proc_inv hs p).2 op₀ st₀ hsome hp
        rcases hres with ⟨r, hfin, _⟩ | ⟨hfin, st', hC₁⟩
        · refine ⟨⟨0, Nat.zero_lt_succ _⟩, hop, hop ▸ r, hp, hst, ?_, fun m hm => by simp at hm⟩
          change out.finished = some (hop ▸ (hop ▸ r)); rw [hfin]
          rcases out with ⟨_, op_out, _, _, _, _, _⟩; dsimp only at hop; cases hop; rfl
        · obtain ⟨e', heq', r', heproc, hest, hefin, hprev⟩ :=
            find_finish_of_ongoing rest C₁ C'' tr' p op₀ st' hr hC₁ hidle
          refine ⟨e'.succ, heq', r', heproc, hest, hefin, fun m hm hmp => ?_⟩
          cases m using Fin.cases with
          | zero => exact ⟨hfin, hst⟩
          | succ m' => exact hprev m' (Nat.lt_of_succ_lt_succ hm) hmp
      · have hact_ne : p ≠ act.proc := fun heq => hp ((stepExec_proc_eq hs).trans heq.symm)
        have hC₁ : C₁.procState p = some ⟨op₀, st₀⟩ := by rw [(stepExec_proc_other hs hact_ne).1]; exact hsome
        obtain ⟨e', heq', r', heproc, hest, hefin, hprev⟩ :=
          find_finish_of_ongoing rest C₁ C'' tr' p op₀ st₀ hr hC₁ hidle
        refine ⟨e'.succ, heq', r', heproc, hest, hefin, fun m hm hmp => ?_⟩
        cases m using Fin.cases with
        | zero => exact absurd hmp hp
        | succ m' => exact hprev m' (Nat.lt_of_succ_lt_succ hm) hmp

/-- Every started operation in a trace ending with process `p` idle completes inside the trace. -/
theorem completeAt_of_idle_end {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} :
    ∀ (α : List (SchedAction (n := n) O)) (C C' : Config I) (tr : List (StepOutcome I)) (s : Fin tr.length),
      runExec I C α = some (tr, C') → (tr[s]).started = true → C'.procState (tr[s]).proc = none →
      ∃ e : Fin tr.length, ∃ r : ScannableResp O (tr[s]).op,
        CompleteAt tr s e r ∧ (s.1 < e.1 → (tr[e]).started = false)
  | [], C, C', tr, s, hrun, _, _ => by simp [runExec] at hrun; rcases hrun with ⟨rfl, _⟩; exact Fin.elim0 s
  | act :: rest, C, C'', tr, s, hrun, hst, hidle => by
      obtain ⟨out, C₁, tr', hs, hr, rfl⟩ := runExec_cons_some hrun
      cases s using Fin.cases with
      | zero =>
          dsimp only [Fin.getElem_fin, List.getElem_cons_zero] at hst hidle ⊢
          have hCnone : C.procState out.proc = none := by
            rcases stepExec_some hs with ⟨op, _, _, _, _⟩ | ⟨op, st, _, _, hsf⟩
            · rwa [stepExec_proc_eq hs]
            · exfalso; have h1 := congrArg (fun x => x.1.started) hsf
              have hfalse : out.started = false := by
                unfold stepFromActive at h1; dsimp only at h1; split at h1 <;> exact h1.symm
              simp only [Fin.val_zero, List.getElem_cons_zero] at hst; rw [hfalse] at hst; exact Bool.false_ne_true hst
          obtain ⟨_, hres⟩ := (stepExec_proc_inv hs out.proc).1 hCnone rfl
          rcases hres with ⟨r, hfin, _⟩ | ⟨_, st', hC₁⟩
          · exact ⟨0, r, ⟨hst, le_rfl, rfl, rfl, hfin, fun _ _ _ => by omega⟩, fun _ => by omega⟩
          · obtain ⟨e', heq', r', heproc, hest, hefin, hprev⟩ :=
              find_finish_of_ongoing rest C₁ C'' tr' out.proc out.op st' hr hC₁ hidle
            refine ⟨e'.succ, r', ⟨hst, Nat.zero_le _, heq', heproc, hefin, fun m hm₁ hm₂ hmp => ?_⟩, fun _ => hest⟩
            cases m using Fin.cases with
            | zero => simp only [Fin.val_zero] at hm₁; omega
            | succ m' => exact hprev m' (Nat.lt_of_succ_lt_succ hm₂) hmp
      | succ s' =>
          dsimp only [Fin.getElem_fin, List.getElem_cons_succ] at hst hidle ⊢
          obtain ⟨e', r', ⟨hc1, hc2, heq, hc3, hc4, hc5⟩, hlate⟩ :=
            completeAt_of_idle_end rest C₁ C'' tr' s' hr hst hidle
          refine ⟨e'.succ, r', ⟨hc1, Nat.succ_le_succ hc2, heq, hc3, hc4, fun m hm₁ hm₂ hmp => ?_⟩,
            fun hlt => hlate (Nat.lt_of_succ_lt_succ hlt)⟩
          cases m using Fin.cases with
          | zero => simp only [Fin.val_zero, Fin.val_succ] at hm₁; omega
          | succ m' => exact hc5 m' (Nat.lt_of_succ_lt_succ hm₁) (Nat.lt_of_succ_lt_succ hm₂) hmp

/-- Sequentiality of operations by the same process: if `s₁` completes at `e₁` and `s₂ > s₁`
is another invocation by the same process, then `e₁ < s₂`. -/
theorem completeAt_end_lt_next_start {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)}
    {s₁ e₁ s₂ : Fin tr.length} {r₁ : ScannableResp O (tr[s₁]).op}
    (hcomp : CompleteAt tr s₁ e₁ r₁) (hlate : s₁.1 < e₁.1 → (tr[e₁]).started = false)
    (hproc : (tr[s₂]).proc = (tr[s₁]).proc) (hst₂ : (tr[s₂]).started = true)
    (hlt : s₁.1 < s₂.1) : e₁.1 < s₂.1 := by
  by_contra hge
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt2
  · have hf := hlate (heq ▸ hlt); rw [← (Fin.ext heq : s₂ = e₁), hst₂] at hf; simp at hf
  · have hm := hcomp.2.2.2.2.2 s₂ hlt hlt2 hproc; rw [hst₂] at hm; simp at hm

private theorem eqRec_resp_heq {k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {op₁ op₂ : ScannableOp O} (h : op₁ = op₂) (x : ScannableResp O op₂) : HEq (h ▸ x) x := by cases h; rfl

private theorem eqRec_resp_heq_inr {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    {op : ScannableOp O} (h : op = .inr ()) (x : Vec c) : HEq (h ▸ x : ScannableResp O op) x := by subst h; rfl

private theorem seqStep_inr_heq {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (v : Vec c) (op : ScannableOp O) (hop : op = .inr ()) : HEq (O.seqStep v op).2 v := by subst hop; rfl

private theorem linItem_resp_heq {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} {a b : LinItem tr} (h : a = b) :
    HEq a.resp b.resp := by subst h; rfl

private theorem step_finished_cast {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {x y xs ys : StepOutcome I}
    (hx : xs = x) (hy : ys = y) (hop : y.op = x.op) (hop' : ys.op = xs.op)
    {r : ScannableResp O x.op} {r' : ScannableResp O xs.op}
    (hr : HEq r' r) (hfin : y.finished = some (hop.symm ▸ r)) : ys.finished = some (hop'.symm ▸ r') := by
  cases hx; cases hy; cases eq_of_heq hr; exact hfin

private theorem stepFromActive_finished_procState {n k : ℕ} {c : Fin k → ℕ}
    {O : ScannableSpec k c} {I : SharedMemImpl n O} (C : Config I)
    (p : Fin n) (op : ScannableOp O) (started : Bool) (st : I.ActiveState p op)
    {out : StepOutcome I} {C' : Config I} {r : ScannableResp O out.op}
    (hsf : stepFromActive I C p op started st = (out, C')) (hfin : out.finished = some r) :
    C'.procState out.proc = none := by
  unfold stepFromActive at hsf; dsimp only at hsf
  cases hns : I.nextStep st
      ((I.base (I.nextAct st).1).spec (C.baseVal (I.nextAct st).1) (I.nextAct st).2).2 with
  | inl st' => rw [hns] at hsf; have h1 := congrArg (fun x => x.1.finished.isSome) hsf; simp [hfin] at h1
  | inr r' =>
      rw [hns] at hsf
      have hp : out.proc = p := (congrArg (fun x => x.1.proc) hsf).symm
      have hC : C'.procState = Function.update C.procState p none :=
        (congrArg (fun x => x.2.procState) hsf).symm
      rw [hC, hp, Function.update_self]

/-- If a prefix ends with `p` idle, any invocation inside that prefix already completes inside
that prefix. -/
theorem completeAt_prefix_of_idle {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C₁ C₂ C₃ : Config I} {α₁ α₂ : List (SchedAction (n := n) O)}
    {tr₁ tr₂ : List (StepOutcome I)} (h₁ : runExec I C₁ α₁ = some (tr₁, C₂))
    (_h₂ : runExec I C₂ α₂ = some (tr₂, C₃)) (sFull : Fin (tr₁ ++ tr₂).length)
    (hs_lt : sFull.1 < tr₁.length) (hst : ((tr₁ ++ tr₂)[sFull]).started = true)
    (hidle : C₂.procState ((tr₁ ++ tr₂)[sFull]).proc = none) :
    ∃ (eFull : Fin (tr₁ ++ tr₂).length) (r : ScannableResp O ((tr₁ ++ tr₂)[sFull]).op),
      eFull.1 < tr₁.length ∧ CompleteAt (tr₁ ++ tr₂) sFull eFull r := by
  let s : Fin tr₁.length := ⟨sFull.1, hs_lt⟩
  have hget_s : (tr₁ ++ tr₂)[sFull] = tr₁[s] := List.getElem_append_left hs_lt
  obtain ⟨e, r, ⟨hc1, hc2, heq, hc3, hc4, hc5⟩, _⟩ :=
    completeAt_of_idle_end α₁ C₁ C₂ tr₁ s h₁ (by rw [← hget_s]; exact hst) (by rw [← hget_s]; exact hidle)
  let eFull : Fin (tr₁ ++ tr₂).length := ⟨e.1, by simp; omega⟩
  have hget_e : (tr₁ ++ tr₂)[eFull] = tr₁[e] := List.getElem_append_left e.2
  have hop_eq : (tr₁[s]).op = ((tr₁ ++ tr₂)[sFull]).op := by rw [hget_s]
  have hop_full : ((tr₁ ++ tr₂)[eFull]).op = ((tr₁ ++ tr₂)[sFull]).op := by rw [hget_e, hget_s]; exact heq
  refine ⟨eFull, hop_eq ▸ r, e.2, hst, hc2, hop_full, by rw [hget_e, hget_s]; exact hc3,
    step_finished_cast hget_s hget_e heq hop_full (eqRec_resp_heq hop_eq.symm r) hc4, fun m hm₁ hm₂ hmp => ?_⟩
  have hm_lt : m.1 < tr₁.length := lt_trans hm₂ e.2
  let m₁ : Fin tr₁.length := ⟨m.1, hm_lt⟩
  have hgetm : (tr₁ ++ tr₂)[m] = tr₁[m₁] := by simpa [m₁] using List.getElem_append_left hm_lt
  rw [hgetm]; exact hc5 m₁ hm₁ hm₂ (by rw [← hgetm, ← hget_s]; exact hmp)

/-- Right after a completion step `e` in `runExec`, the stepping process is idle (`none`). -/
theorem proc_idle_after_completeAt {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} :
    ∀ (α : List (SchedAction (n := n) O)) (C C' : Config I) (tr : List (StepOutcome I))
      (e : Fin tr.length) (r : ScannableResp O (tr[e]).op),
      runExec I C α = some (tr, C') → (tr[e]).finished = some r →
      ∀ C_e, (∃ tr_e, runExec I C (α.take (e.1 + 1)) = some (tr_e, C_e)) → C_e.procState (tr[e]).proc = none
  | [], C, C', tr, e, r, hrun, _, _, _ => by
      simp only [runExec, Option.some.injEq, Prod.mk.injEq] at hrun; rcases hrun with ⟨rfl, _⟩; exact Fin.elim0 e
  | act :: rest, C, C'', tr, e, r, hrun, hfin, C_e, ⟨tr_e, htake⟩ => by
      obtain ⟨out, C₁, tr', hs, hr, rfl⟩ := runExec_cons_some hrun
      cases e using Fin.cases with
      | zero =>
          simp only [List.take_succ_cons, runExec] at htake; rw [hs] at htake; dsimp only at htake; cases htake
          dsimp only [Fin.getElem_fin, List.getElem_cons_zero] at hfin ⊢
          rcases stepExec_some hs with ⟨op, _, _, _, hsf⟩ | ⟨op, st, _, _, hsf⟩ <;>
            exact stepFromActive_finished_procState C act.proc op _ _ hsf hfin
      | succ e' =>
          simp only [Fin.val_succ, List.take_succ_cons, runExec] at htake; rw [hs] at htake; dsimp only at htake
          cases hrun_t : runExec I C₁ (rest.take (e'.1 + 1)) with
          | none => simp [hrun_t] at htake
          | some p =>
              rcases p with ⟨tr_t, C_t⟩; rw [hrun_t] at htake; simp only [Option.some.injEq, Prod.mk.injEq] at htake
              rcases htake with ⟨_, rfl⟩; dsimp only [Fin.getElem_fin, List.getElem_cons_succ] at hfin ⊢
              exact proc_idle_after_completeAt rest C₁ C'' tr' e' r hr hfin C_t ⟨tr_t, hrun_t⟩

private theorem list_eq_of_pairwise_lt_mem {N : ℕ} :
    ∀ {l₁ l₂ : List (Fin N)},
      l₁.Pairwise (fun a b => a.1 < b.1) → l₂.Pairwise (fun a b => a.1 < b.1) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).2 (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: _, [], _, _, hmem => absurd ((hmem a).1 (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: t₁, b :: t₂, hp₁, hp₂, hmem => by
      have hab : a = b := by
        rcases List.mem_cons.1 ((hmem a).1 (List.mem_cons_self ..)) with rfl | ha_t2
        · rfl
        · rcases List.mem_cons.1 ((hmem b).2 (List.mem_cons_self ..)) with rfl | hb_t1
          · rfl
          · have hba := (List.pairwise_cons.1 hp₂).1 a ha_t2
            have hab' := (List.pairwise_cons.1 hp₁).1 b hb_t1; omega
      subst hab; congr 1
      refine list_eq_of_pairwise_lt_mem (List.pairwise_cons.1 hp₁).2 (List.pairwise_cons.1 hp₂).2 fun x => ?_
      have hx1 : x ∈ a :: t₁ ↔ x ∈ a :: t₂ := hmem x
      exact ⟨fun hx => by
          have hne : x ≠ a := fun heq => by subst heq; have := (List.pairwise_cons.1 hp₁).1 x hx; omega
          exact (List.mem_cons.1 (hx1.1 (List.mem_cons_of_mem _ hx))).elim (fun h => absurd h hne) id,
        fun hx => by
          have hne : x ≠ a := fun heq => by subst heq; have := (List.pairwise_cons.1 hp₂).1 x hx; omega
          exact (List.mem_cons.1 (hx1.2 (List.mem_cons_of_mem _ hx))).elim (fun h => absurd h hne) id⟩

private theorem applyHistory_take_eq_filter_finRange {n k : ℕ} {c : Fin k → ℕ}
    {O : ScannableSpec k c} {I : SharedMemImpl n O} :
    ∀ (tr : List (StepOutcome I)) (M : ℕ) (hM : M ≤ tr.length),
      applyHistory (tr.take M) =
        (((List.finRange M).map (fun j => (⟨j.1, lt_of_lt_of_le j.2 hM⟩ : Fin tr.length))).filter
          (fun i => isApplyStep tr[i])).filterMap (fun i =>
            match tr[i].op with
            | .inl p => some p
            | .inr _ => none)
  | [], M, hM => by
      dsimp only [List.length_nil] at hM; cases Nat.le_zero.1 hM; rfl
  | out :: rest, 0, _ => rfl
  | out :: rest, M + 1, hM => by
      have ih := applyHistory_take_eq_filter_finRange rest M (Nat.le_of_succ_le_succ hM)
      rw [List.take_succ_cons, List.finRange_succ, List.map_cons, List.filter_cons]
      have hmap :
          ((List.finRange M).map Fin.succ).map (fun j => (⟨j.1, lt_of_lt_of_le j.2 hM⟩ : Fin (out :: rest).length)) =
          ((List.finRange M).map (fun j =>
            (⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le_succ hM)⟩ : Fin rest.length))).map Fin.succ := by
        rw [List.map_map, List.map_map]; rfl
      have htail :
          ((((List.finRange M).map Fin.succ).map
            (fun j => (⟨j.1, lt_of_lt_of_le j.2 hM⟩ : Fin (out :: rest).length))).filter
            (fun i => isApplyStep (out :: rest)[i])).filterMap
            (fun i => match (out :: rest)[i].op with | .inl p => some p | .inr _ => none) =
          applyHistory (rest.take M) := by rw [ih, hmap, List.filter_map, List.filterMap_map]; rfl
      rcases out with ⟨proc, op, started, finished, baseIdx, prim, baseResp⟩
      cases started with
      | false =>
          have hhead : isApplyStep ((⟨proc, op, false, finished, baseIdx, prim, baseResp⟩ :: rest)[
              (⟨(0 : Fin (M + 1)).1, lt_of_lt_of_le (0 : Fin (M + 1)).2 hM⟩ : Fin (_ :: rest).length)]) = false :=
            rfl
          change applyHistory (rest.take M) = _
          rw [hhead]; simp only [Bool.false_eq_true, ↓reduceIte]; exact htail.symm
      | true =>
          cases op with
          | inl p =>
              have hhead : isApplyStep ((⟨proc, .inl p, true, finished, baseIdx, prim, baseResp⟩ :: rest)[
                  (⟨(0 : Fin (M + 1)).1, lt_of_lt_of_le (0 : Fin (M + 1)).2 hM⟩ : Fin (_ :: rest).length)]) =
                  true := rfl
              change p :: applyHistory (rest.take M) = _; rw [hhead]
              simp only [↓reduceIte, List.filterMap_cons]; exact congrArg (p :: ·) htail.symm
          | inr u =>
              have hhead : isApplyStep ((⟨proc, .inr u, true, finished, baseIdx, prim, baseResp⟩ :: rest)[
                  (⟨(0 : Fin (M + 1)).1, lt_of_lt_of_le (0 : Fin (M + 1)).2 hM⟩ : Fin (_ :: rest).length)]) =
                  false := rfl
              change applyHistory (rest.take M) = _
              rw [hhead]; simp only [Bool.false_eq_true, ↓reduceIte]; exact htail.symm

private theorem linApplyOps_eq_of_isApplyStep {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)}
    (l : List (LinItem tr)) (hall : ∀ it ∈ l, (tr[it.idx]).started = true) :
    linApplyOps l =
      ((l.filter (fun it => isApplyStep tr[it.idx])).map LinItem.idx).filterMap (fun i =>
        match tr[i].op with
        | .inl p => some p
        | .inr _ => none) := by
  induction l with
  | nil => rfl
  | cons it rest ih =>
      have hrest := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hst : (tr[it.idx]).started = true := hall it (List.mem_cons_self ..)
      rw [linApplyOps_cons]
      cases hop : (tr[it.idx]).op with
      | inl p =>
          have hhead : isApplyStep (tr[it.idx]) = true := by
            unfold isApplyStep; rw [hst, hop]; rfl
          rw [List.filter_cons]; simp only [hhead, ↓reduceIte, List.map_cons, List.filterMap_cons]
          rw [hop]; exact congrArg (p :: ·) hrest
      | inr u =>
          have hhead : isApplyStep (tr[it.idx]) = false := by unfold isApplyStep; rw [hop]; exact Bool.and_false _
          rw [List.filter_cons]; simp only [hhead, Bool.false_eq_true, ↓reduceIte]; exact hrest

private theorem mem_filter_map_idx_iff {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} (l : List (LinItem tr)) (u : Fin tr.length) :
    u ∈ (l.filter (fun it => isApplyStep tr[it.idx])).map LinItem.idx ↔
      isApplyStep tr[u] = true ∧ ∃ r, ⟨u, r⟩ ∈ l := by
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨idx, resp⟩, ⟨hmem, hst⟩, rfl⟩; exact ⟨hst, resp, hmem⟩
  · rintro ⟨hst, r, hmem⟩; exact ⟨⟨u, r⟩, ⟨hmem, hst⟩, rfl⟩

private theorem isApplyStep_started {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {out : StepOutcome I} (h : isApplyStep out = true) : out.started = true := by
  simp only [isApplyStep, Bool.and_eq_true] at h; exact h.1

private theorem lin_idx_injective {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} {v₀ : Vec c}
    (lin : Linearization v₀ tr) {i₁ i₂ : Fin lin.items.length}
    (heq : lin.items[i₁].idx = lin.items[i₂].idx) : i₁ = i₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have h1 := List.pairwise_iff_getElem.1 lin.nodup_idx i₁.1 i₂.1 (by simp) (by simp) hlt
    simp only [List.getElem_map] at h1; exact h1 heq
  · have h1 := List.pairwise_iff_getElem.1 lin.nodup_idx i₂.1 i₁.1 (by simp) (by simp) hlt
    simp only [List.getElem_map] at h1; exact h1 heq.symm

private theorem applyIdxs_pairwise_aux {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {trFull : List (StepOutcome I)} {v₀ : Vec c}
    (lin : Linearization v₀ trFull) (q : ℕ)
    (happly_p0 : ∀ u : Fin trFull.length, isApplyStep trFull[u] = true → (trFull[u]).proc.val = 0)
    (happly_comp : ∀ u : Fin trFull.length, isApplyStep trFull[u] = true →
      ∃ eu : Fin trFull.length, ∃ ru : ScannableResp O (trFull[u]).op,
        CompleteAt trFull u eu ru ∧ (u.1 < eu.1 → (trFull[eu]).started = false)) :
    (((lin.items.take q).filter (fun it => isApplyStep trFull[it.idx])).map LinItem.idx).Pairwise
      (fun a b => a.1 < b.1) := by
  have hall_pair : lin.items.Pairwise (fun a b =>
      isApplyStep trFull[a.idx] = true → isApplyStep trFull[b.idx] = true → a.idx.1 < b.idx.1) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij hai hbi
    have hne : lin.items[i].idx ≠ lin.items[j].idx := fun heq => by
      have h2 := congrArg Fin.val (lin_idx_injective lin (i₁ := ⟨i, hi⟩) (i₂ := ⟨j, hj⟩) heq)
      dsimp only at h2; omega
    by_contra hnot
    have hlt_ba : lin.items[j].idx.1 < lin.items[i].idx.1 :=
      lt_of_le_of_ne (Nat.le_of_not_lt hnot) (fun h => hne (Fin.ext h.symm))
    obtain ⟨eb, rb, hcomp_b, hlate_b⟩ := happly_comp lin.items[j].idx hbi
    have hproc_eq : (trFull[lin.items[i].idx]).proc = (trFull[lin.items[j].idx]).proc :=
      Fin.ext (by rw [happly_p0 _ hai, happly_p0 _ hbi])
    have heb_lt_a := completeAt_end_lt_next_start hcomp_b hlate_b hproc_eq (isApplyStep_started hai) hlt_ba
    obtain ⟨p₁, p₂, hp₁₂, hp₁, hp₂⟩ :=
      lin.realtime lin.items[j].idx eb rb lin.items[i] hcomp_b (List.getElem_mem hi) heb_lt_a
    have hpi₁ : p₁.1 = j := congrArg Fin.val (lin_idx_injective lin (i₁ := p₁) (i₂ := ⟨j, hj⟩) hp₁)
    have hpi₂ : p₂.1 = i := congrArg Fin.val (lin_idx_injective lin (i₁ := p₂) (i₂ := ⟨i, hi⟩) hp₂)
    omega
  have hf : ((lin.items.take q).filter (fun it => isApplyStep trFull[it.idx])).Pairwise
      (fun a b => a.idx.1 < b.idx.1) := by
    refine List.Pairwise.imp_of_mem ?_ ((hall_pair.sublist (List.take_sublist q lin.items)).sublist List.filter_sublist)
    intro a b ha hb hfn; simp only [List.mem_filter] at ha hb; exact hfn ha.2 hb.2
  exact List.pairwise_map.2 hf

private theorem mem_linItem_mk_of_mem {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} {l : List (LinItem tr)}
    {it : LinItem tr} (hmem : it ∈ l) {u : Fin tr.length} (hidx : it.idx = u) :
    ∃ r : ScannableResp O (tr[u]).op, (⟨u, r⟩ : LinItem tr) ∈ l := by
  rcases it with ⟨i, r⟩; dsimp only at hidx; subst hidx; exact ⟨r, hmem⟩

private theorem applyIdxs_down_closed_aux {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {trFull : List (StepOutcome I)} {v₀ : Vec c}
    (lin : Linearization v₀ trFull) (q : ℕ)
    (happly_p0 : ∀ u : Fin trFull.length, isApplyStep trFull[u] = true → (trFull[u]).proc.val = 0)
    (happly_comp : ∀ u : Fin trFull.length, isApplyStep trFull[u] = true →
      ∃ eu : Fin trFull.length, ∃ ru : ScannableResp O (trFull[u]).op,
        CompleteAt trFull u eu ru ∧ (u.1 < eu.1 → (trFull[eu]).started = false))
    {u v : Fin trFull.length} (hu : isApplyStep trFull[u] = true)
    (hv : v ∈ ((lin.items.take q).filter (fun it => isApplyStep trFull[it.idx])).map LinItem.idx)
    (hlt_uv : u.1 < v.1) :
    u ∈ ((lin.items.take q).filter (fun it => isApplyStep trFull[it.idx])).map LinItem.idx := by
  rw [mem_filter_map_idx_iff] at hv; rcases hv with ⟨hv_app, rv, hv_mem⟩
  obtain ⟨eu, ru, hcomp_u, hlate_u⟩ := happly_comp u hu
  have hproc_eq : (trFull[v]).proc = (trFull[u]).proc := Fin.ext (by rw [happly_p0 v hv_app, happly_p0 u hu])
  have heu_lt : eu.1 < v.1 := completeAt_end_lt_next_start hcomp_u hlate_u hproc_eq (isApplyStep_started hv_app) hlt_uv
  obtain ⟨j₁, j₂, hj₁₂, hj₁, hj₂⟩ := lin.realtime u eu ru ⟨v, rv⟩ hcomp_u (List.mem_of_mem_take hv_mem) heu_lt
  obtain ⟨pv, hpv_lt, hpv⟩ := List.mem_iff_getElem.1 hv_mem
  rw [List.length_take] at hpv_lt
  let pvFin : Fin lin.items.length := ⟨pv, lt_of_lt_of_le hpv_lt (Nat.min_le_right ..)⟩
  have hpv_idx : (lin.items[pvFin]).idx = v := by
    have h0 := congrArg LinItem.idx hpv; rwa [List.getElem_take] at h0
  have hj₂_eq : j₂.1 = pv := congrArg Fin.val (lin_idx_injective lin (i₁ := j₂) (i₂ := pvFin) (hj₂.trans hpv_idx.symm))
  have hj₁_lt : j₁.1 < q := lt_trans (hj₂_eq ▸ hj₁₂) (lt_of_lt_of_le hpv_lt (Nat.min_le_left ..))
  have hj_lt_take : j₁.1 < (lin.items.take q).length := by rw [List.length_take]; exact lt_min hj₁_lt j₁.2
  have hmem_take : lin.items[j₁] ∈ lin.items.take q := by
    have hget : (lin.items.take q)[j₁.1]'hj_lt_take = lin.items[j₁.1]'j₁.2 := List.getElem_take
    change lin.items[j₁.1]'j₁.2 ∈ lin.items.take q; rw [← hget]; exact List.getElem_mem _
  obtain ⟨r_u, hr_u⟩ := mem_linItem_mk_of_mem hmem_take hj₁; rw [mem_filter_map_idx_iff]; exact ⟨hu, r_u, hr_u⟩

private theorem applyIdxs_cut_aux {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC Cγ C' : Config I}
    {γ α α' : List (SchedAction (n := n) O)}
    {trγ trα tr' trFull : List (StepOutcome I)}
    (htr_eq : trFull = trγ ++ (trα ++ tr'))
    (hγ : runExec I initC γ = some (trγ, Cγ))
    (hγ_idle : ∀ i : Fin n, i.val = 0 → Cγ.procState i = none)
    (hfull : runExec I initC (γ ++ (α ++ α')) = some (trFull, C'))
    (applyIdxs : List (Fin trFull.length))
    (happly_pair : applyIdxs.Pairwise (fun a b => a.1 < b.1))
    (happly_p0 : ∀ u : Fin trFull.length, isApplyStep trFull[u] = true → (trFull[u]).proc.val = 0)
    (happly_comp : ∀ u : Fin trFull.length, isApplyStep trFull[u] = true →
      ∃ eu : Fin trFull.length, ∃ ru : ScannableResp O (trFull[u]).op,
        CompleteAt trFull u eu ru ∧ (u.1 < eu.1 → (trFull[eu]).started = false))
    (hmem_app : ∀ u ∈ applyIdxs, isApplyStep trFull[u] = true)
    (hmem_prefix : ∀ u : Fin trFull.length,
      isApplyStep trFull[u] = true → u.1 < trγ.length → u ∈ applyIdxs)
    (hdown_closed : ∀ u v : Fin trFull.length,
      isApplyStep trFull[u] = true → v ∈ applyIdxs → u.1 < v.1 → u ∈ applyIdxs) :
    ∃ m_cut ≤ (trα ++ tr').length,
      (∀ (tr_m : List (StepOutcome I)) (C_m : Config I),
        runExec I Cγ ((α ++ α').take m_cut) = some (tr_m, C_m) →
        (∀ i : Fin n, i.val = 0 → C_m.procState i = none)) ∧
      (∀ u : Fin trFull.length, u ∈ applyIdxs ↔
        isApplyStep trFull[u] = true ∧ u.1 < trγ.length + m_cut) := by
  by_cases hα_nonempty : ∃ v ∈ applyIdxs, trγ.length ≤ v.1
  · have hne : applyIdxs ≠ [] := fun hemp => by rcases hα_nonempty with ⟨v, hv, _⟩; simp [hemp] at hv
    let u_last : Fin trFull.length := applyIdxs.getLast hne
    have hu_mem : u_last ∈ applyIdxs := List.getLast_mem hne
    have hu_last_app : isApplyStep trFull[u_last] = true := hmem_app u_last hu_mem
    have hu_le : ∀ v ∈ applyIdxs, v.1 ≤ u_last.1 := fun v hv => by
      obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.1 hv
      have hk_last := Nat.sub_lt (List.length_pos_iff.2 hne) Nat.zero_lt_one
      rw [show u_last = applyIdxs[applyIdxs.length - 1]'hk_last from List.getLast_eq_getElem hne, ← hvk]
      rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with rfl | hlt
      · rfl
      · exact Nat.le_of_lt (List.pairwise_iff_getElem.1 happly_pair k (applyIdxs.length - 1) hk hk_last hlt)
    have hu_ge : trγ.length ≤ u_last.1 := by rcases hα_nonempty with ⟨v, hv, hv_ge⟩; exact le_trans hv_ge (hu_le v hv)
    obtain ⟨e_last, r_last, hcomp_last, hlate_last⟩ := happly_comp u_last hu_last_app
    let m_cut := e_last.1 + 1 - trγ.length
    have he_ge : trγ.length ≤ e_last.1 := le_trans hu_ge hcomp_last.2.1
    have hlen : trFull.length = trγ.length + (trα ++ tr').length := by rw [htr_eq, List.length_append]
    have hm_le : m_cut ≤ (trα ++ tr').length := by have := lt_of_lt_of_eq e_last.2 hlen; omega
    refine ⟨m_cut, hm_le, fun tr_m C_m htake i hi => ?_, fun u => ?_⟩
    · have htake_full : runExec I initC ((γ ++ (α ++ α')).take (e_last.1 + 1)) = some (trγ ++ tr_m, C_m) := by
        have htrγ_len : trγ.length = γ.length := runExec_length hγ
        rw [show (γ ++ (α ++ α')).take (e_last.1 + 1) = γ ++ (α ++ α').take m_cut by
          dsimp only [m_cut]; rw [List.take_append, List.take_of_length_le (by omega), ← htrγ_len],
          runExec_append, hγ]; dsimp only; rw [htake]
      have hp_e : (trFull[e_last]).proc = i :=
        Fin.ext (by rw [hcomp_last.2.2.2.1, happly_p0 u_last hu_last_app, hi])
      rw [← hp_e]
      exact proc_idle_after_completeAt (γ ++ (α ++ α')) initC C' trFull e_last _ hfull
        hcomp_last.2.2.2.2.1 C_m ⟨trγ ++ tr_m, htake_full⟩
    · rw [show trγ.length + m_cut = e_last.1 + 1 by omega]
      refine ⟨fun hu => ⟨hmem_app u hu, Nat.lt_succ_of_le (le_trans (hu_le u hu) hcomp_last.2.1)⟩, ?_⟩
      rintro ⟨hu_app, hu_lt⟩
      rcases lt_trichotomy u.1 u_last.1 with hlt | heq | hgt
      · exact hdown_closed u u_last hu_app hu_mem hlt
      · rw [Fin.ext heq]; exact hu_mem
      · exfalso
        have hproc_eq : (trFull[u]).proc = (trFull[u_last]).proc :=
          Fin.ext (by rw [happly_p0 u hu_app, happly_p0 u_last hu_last_app])
        have he_lt_u := completeAt_end_lt_next_start hcomp_last hlate_last hproc_eq
          (isApplyStep_started hu_app) hgt
        omega
  · push Not at hα_nonempty
    refine ⟨0, Nat.zero_le _, fun tr_m C_m htake i hi => ?_, ?_⟩
    · simp only [List.take_zero, runExec, Option.some.injEq, Prod.mk.injEq] at htake
      rcases htake with ⟨_, rfl⟩; exact hγ_idle i hi
    · intro u
      simp only [Nat.add_zero]
      constructor
      · intro hu
        exact ⟨hmem_app u hu, hα_nonempty u hu⟩
      · rintro ⟨hu_app, hu_lt⟩
        exact hmem_prefix u hu_app hu_lt

private theorem completeAt_append_left {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (tr₁ tr₂ : List (StepOutcome I))
    {s e : Fin tr₁.length} {op₀ : ScannableOp O}
    (hop : (tr₁[s]).op = op₀) {resp : ScannableResp O op₀}
    (hcomp : CompleteAt tr₁ s e (hop ▸ resp)) :
    let s' : Fin (tr₁ ++ tr₂).length := ⟨s.1, by simp only [List.length_append]; omega⟩
    let e' : Fin (tr₁ ++ tr₂).length := ⟨e.1, by simp only [List.length_append]; omega⟩
    ∃ hs' : ((tr₁ ++ tr₂)[s']).op = op₀, CompleteAt (tr₁ ++ tr₂) s' e' (hs' ▸ resp) := by
  intro s' e'
  have hs'_get : (tr₁ ++ tr₂)[s'] = tr₁[s] := List.getElem_append_left s.2
  have he'_get : (tr₁ ++ tr₂)[e'] = tr₁[e] := List.getElem_append_left e.2
  have hs'_op : ((tr₁ ++ tr₂)[s']).op = op₀ := by rw [hs'_get]; exact hop
  rcases hcomp with ⟨hc1, hc2, heq, hc3, hc4, hc5⟩
  have hop_full : ((tr₁ ++ tr₂)[e']).op = ((tr₁ ++ tr₂)[s']).op := by rw [he'_get, hs'_get]; exact heq
  refine ⟨hs'_op, by rw [hs'_get]; exact hc1, hc2, hop_full, by rw [he'_get, hs'_get]; exact hc3,
    step_finished_cast hs'_get he'_get heq hop_full
      ((eqRec_resp_heq hs'_op resp).trans (eqRec_resp_heq hop resp).symm) hc4, fun m hm₁ hm₂ hmp => ?_⟩
  have hm_lt : m.1 < tr₁.length := Nat.lt_trans hm₂ e.2
  have hm_get : (tr₁ ++ tr₂)[m] = tr₁[(⟨m.1, hm_lt⟩ : Fin tr₁.length)] := List.getElem_append_left hm_lt
  rw [hm_get]; exact hc5 ⟨m.1, hm_lt⟩ hm₁ hm₂ (by rw [← hm_get, ← hs'_get]; exact hmp)

private theorem completeAt_append_right {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (tr₁ tr₂ : List (StepOutcome I))
    {s e : Fin tr₂.length} {op₀ : ScannableOp O}
    (hop : (tr₂[s]).op = op₀) {resp : ScannableResp O op₀}
    (hcomp : CompleteAt tr₂ s e (hop ▸ resp)) :
    let s' : Fin (tr₁ ++ tr₂).length := ⟨tr₁.length + s.1, by simp⟩
    let e' : Fin (tr₁ ++ tr₂).length := ⟨tr₁.length + e.1, by simp⟩
    ∃ hs' : ((tr₁ ++ tr₂)[s']).op = op₀, CompleteAt (tr₁ ++ tr₂) s' e' (hs' ▸ resp) := by
  intro s' e'
  have hs'_get : (tr₁ ++ tr₂)[s'] = tr₂[s] := by
    simp only [s', Fin.getElem_fin]; rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
  have he'_get : (tr₁ ++ tr₂)[e'] = tr₂[e] := by
    simp only [e', Fin.getElem_fin]; rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
  have hs'_op : ((tr₁ ++ tr₂)[s']).op = op₀ := by rw [hs'_get]; exact hop
  rcases hcomp with ⟨hc1, hc2, heq, hc3, hc4, hc5⟩
  have hop_full : ((tr₁ ++ tr₂)[e']).op = ((tr₁ ++ tr₂)[s']).op := by rw [he'_get, hs'_get]; exact heq
  refine ⟨hs'_op, by rw [hs'_get]; exact hc1, by simp [s', e', hc2], hop_full, by rw [he'_get, hs'_get]; exact hc3,
    step_finished_cast hs'_get he'_get heq hop_full
      ((eqRec_resp_heq hs'_op resp).trans (eqRec_resp_heq hop resp).symm) hc4, fun m hm₁ hm₂ hmp => ?_⟩
  have hm_ge : tr₁.length ≤ m.1 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt hm₁)
  let m₂ : Fin tr₂.length := ⟨m.1 - tr₁.length, by have : m.1 < tr₁.length + e.1 := hm₂; omega⟩
  have hm_get : (tr₁ ++ tr₂)[m] = tr₂[m₂] := by simp only [Fin.getElem_fin, m₂]; exact List.getElem_append_right hm_ge
  rw [hm_get]
  exact hc5 m₂ (by simp [s'] at hm₁; dsimp [m₂]; omega) (by simp [e'] at hm₂; dsimp [m₂]; omega)
    (by rw [← hm_get, ← hs'_get]; exact hmp)

private theorem apply_p0_and_complete {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC F : Config I} (hsu : SingleUpdater I)
    {δ : List (SchedAction (n := n) O)} {trFull : List (StepOutcome I)}
    (hfull : runExec I initC δ = some (trFull, F))
    (hF : ∀ i : Fin n, i.val = 0 → F.procState i = none) :
    (∀ u : Fin trFull.length, isApplyStep trFull[u] = true → (trFull[u]).proc.val = 0) ∧
    (∀ u : Fin trFull.length, isApplyStep trFull[u] = true →
      ∃ eu : Fin trFull.length, ∃ ru : ScannableResp O (trFull[u]).op,
        CompleteAt trFull u eu ru ∧ (u.1 < eu.1 → (trFull[eu]).started = false)) := by
  have hp0 : ∀ u : Fin trFull.length, isApplyStep trFull[u] = true → (trFull[u]).proc.val = 0 := fun u hu => by
    have hallow := runExec_allowedOp hfull trFull[u] (List.getElem_mem u.2) (isApplyStep_started hu)
    by_contra hne; have hop := hsu (trFull[u]).proc (trFull[u]).op hne hallow
    unfold isApplyStep at hu; rw [hop] at hu; simp at hu
  exact ⟨hp0, fun u hu => completeAt_of_idle_end δ initC F trFull u hfull (isApplyStep_started hu) (hF _ (hp0 u hu))⟩

private theorem lin_applyOps_take_eq_of_lt {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {trFull : List (StepOutcome I)} {v₀ : Vec c}
    (lin : Linearization v₀ trFull) (q M : ℕ) (hM : M ≤ trFull.length)
    (hpair : (((lin.items.take q).filter (fun it => isApplyStep trFull[it.idx])).map LinItem.idx).Pairwise
      (fun a b => a.1 < b.1))
    (hm_iff : ∀ u : Fin trFull.length,
      u ∈ ((lin.items.take q).filter (fun it => isApplyStep trFull[it.idx])).map LinItem.idx ↔
        isApplyStep trFull[u] = true ∧ u.1 < M) :
    linApplyOps (lin.items.take q) = applyHistory (trFull.take M) := by
  let cutIdxs : List (Fin trFull.length) := (List.finRange M).map (fun j => ⟨j.1, lt_of_lt_of_le j.2 hM⟩)
  let cutApplyIdxs : List (Fin trFull.length) := cutIdxs.filter (fun u => isApplyStep trFull[u])
  have hcut_pair : cutApplyIdxs.Pairwise (fun a b => a.1 < b.1) := by
    have h1 : (List.finRange M).Pairwise (fun a b => a.1 < b.1) :=
      List.pairwise_iff_getElem.2 fun a b _ _ hab => by simpa using hab
    dsimp only [cutApplyIdxs, cutIdxs]
    exact List.Pairwise.filter _
      (List.pairwise_map.2 (List.Pairwise.imp (fun {a b : Fin M} (h : a.1 < b.1) => h) h1))
  have heq_idxs :
      ((lin.items.take q).filter (fun it => isApplyStep trFull[it.idx])).map LinItem.idx = cutApplyIdxs := by
    apply list_eq_of_pairwise_lt_mem hpair hcut_pair; intro u; rw [hm_iff u]
    simp only [cutApplyIdxs, List.mem_filter, cutIdxs, List.mem_map, List.mem_finRange]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨⟨u.1, h2⟩, trivial, Fin.ext rfl⟩, h1⟩,
      fun ⟨⟨⟨j, hj⟩, _, heq⟩, h1⟩ => ⟨h1, (congrArg Fin.val heq.symm) ▸ hj⟩⟩
  rw [linApplyOps_eq_of_isApplyStep (lin.items.take q) (fun it hit => lin.all_started it (List.mem_of_mem_take hit))]
  change (((lin.items.take q).filter (fun it => isApplyStep trFull[it.idx])).map LinItem.idx).filterMap
    (fun i => match trFull[i].op with | .inl p => some p | .inr _ => none) = _
  rw [heq_idxs, applyHistory_take_eq_filter_finRange trFull M hM]

private theorem seqStep_inl_heq {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (v : Vec c) (op : ScannableOp O) (y : Fin k) (op_y : O.Op y) (hop : op = .inl ⟨y, op_y⟩) :
    HEq (O.seqStep v op).2 (O.compStep y (v y) op_y).2 := by
  subst hop; rfl

/-- Under `SingleUpdater`, `ObstructionFree`, and `LinearizableFrom`, any `Scan` operation that
starts and completes inside `α` after a `p₀`-idle prefix `γ` linearizes to the object value
reached after some `p₀`-idle prefix `(trα ++ tr').take m_cut` of any `p₀`-completion `α'` of `Cα`. -/
theorem scan_resp_eq_prefix_objVal {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC : Config I} {v₀ : Vec c}
    (hsu : SingleUpdater I) (hlin : LinearizableFrom I initC v₀)
    {γ α α' : List (SchedAction (n := n) O)}
    {trγ : List (StepOutcome I)} {Cγ : Config I}
    {trα : List (StepOutcome I)} {Cα : Config I}
    {tr' : List (StepOutcome I)} {C' : Config I}
    (hγ : runExec I initC γ = some (trγ, Cγ))
    (hγ_idle : ∀ i : Fin n, i.val = 0 → Cγ.procState i = none)
    (hα : runExec I Cγ α = some (trα, Cα))
    (hα' : runExec I Cα α' = some (tr', C'))
    (_honly' : IsOnlyOn O (fun p => p.val = 0) α')
    (_hst' : ∀ out ∈ tr', out.started = false)
    (hidle' : ∀ i : Fin n, i.val = 0 → C'.procState i = none)
    {s e : Fin trα.length} {resp : Vec c}
    (hop : (trα[s]).op = .inr ()) (hcomp : CompleteAt trα s e (hop ▸ resp)) :
    ∃ m_cut ≤ (trα ++ tr').length, ∃ C_m,
      runExec I Cγ ((α ++ α').take m_cut) = some ((trα ++ tr').take m_cut, C_m) ∧
      (∀ i : Fin n, i.val = 0 → C_m.procState i = none) ∧
      resp = objValOfTrace v₀ (trγ ++ (trα ++ tr').take m_cut) := by
  set trFull : List (StepOutcome I) := trγ ++ (trα ++ tr')
  have hfull : runExec I initC (γ ++ (α ++ α')) = some (trFull, C') := by
    simp [runExec_append, hγ, hα, hα', trFull]
  obtain ⟨lin⟩ := hlin (γ ++ (α ++ α')) trFull C' hfull
  let s' : Fin trFull.length := ⟨trγ.length + s.1, by simp [trFull]; omega⟩
  let e' : Fin trFull.length := ⟨trγ.length + e.1, by simp [trFull]; omega⟩
  obtain ⟨hs1, hc1⟩ := completeAt_append_left trα tr' hop hcomp
  obtain ⟨hs'_op, hcomp_full⟩ := completeAt_append_right trγ (trα ++ tr') hs1 hc1
  have hmem := lin.complete_mem s' e' (hs'_op ▸ resp) hcomp_full
  obtain ⟨q, hq_lt, hq⟩ := List.mem_iff_getElem.1 hmem
  let qFin : Fin lin.items.length := ⟨q, hq_lt⟩
  have hq_idx : (lin.items[qFin]).idx = s' := by simpa [qFin] using congrArg LinItem.idx hq
  have hq_resp : resp = O.applyFold v₀ (linApplyOps (lin.items.take q)) := by
    have h1 : HEq (lin.items[qFin]).resp resp :=
      (linItem_resp_heq hq).trans (eqRec_resp_heq_inr O hs'_op resp)
    have h2 : HEq (lin.items[qFin]).resp (O.applyFold v₀ (linApplyOps (lin.items.take q))) :=
      (heq_of_eq (linSeqValid_fold v₀ lin.items lin.seq_valid qFin)).trans
        (seqStep_inr_heq O _ _ ((congrArg (fun i : Fin trFull.length => (trFull[i]).op) hq_idx).trans hs'_op))
    exact eq_of_heq (h1.symm.trans h2)
  have happly_p0 : ∀ u : Fin trFull.length, isApplyStep trFull[u] = true → (trFull[u]).proc.val = 0 := by
    intro u hu; have hallow := runExec_allowedOp hfull trFull[u] (List.getElem_mem u.2) (isApplyStep_started hu)
    by_contra hne; have hop_scan := hsu (trFull[u]).proc (trFull[u]).op hne hallow
    unfold isApplyStep at hu; rw [hop_scan] at hu; simp at hu
  have happly_comp : ∀ u : Fin trFull.length, isApplyStep trFull[u] = true →
      ∃ eu : Fin trFull.length, ∃ ru : ScannableResp O (trFull[u]).op,
        CompleteAt trFull u eu ru ∧ (u.1 < eu.1 → (trFull[eu]).started = false) :=
    fun u hu => completeAt_of_idle_end (γ ++ (α ++ α')) initC C' trFull u hfull
      (isApplyStep_started hu) (hidle' _ (happly_p0 u hu))
  let applyIdxs : List (Fin trFull.length) :=
    ((lin.items.take q).filter (fun it => isApplyStep trFull[it.idx])).map LinItem.idx
  have happly_pair : applyIdxs.Pairwise (fun a b => a.1 < b.1) := applyIdxs_pairwise_aux lin q happly_p0 happly_comp
  have hmem_prefix_idx : ∀ u : Fin trFull.length, isApplyStep trFull[u] = true →
      u.1 < trγ.length → u ∈ applyIdxs := fun u hu hult => by
    have hsub_full : runExec I Cγ (α ++ α') = some (trα ++ tr', C') := by simp [runExec_append, hα, hα']
    obtain ⟨eu, ru, _, hcomp_u⟩ :=
      completeAt_prefix_of_idle hγ hsub_full u hult (isApplyStep_started hu) (hγ_idle _ (happly_p0 u hu))
    obtain ⟨j₁, j₂, hj₁₂, hj₁, hj₂⟩ := lin.realtime u eu ru ⟨s', hs'_op ▸ resp⟩ hcomp_u hmem (by simp [s']; omega)
    have hj₂_eq : j₂.1 = q := congrArg Fin.val (lin_idx_injective lin (i₁ := j₂) (i₂ := qFin) (hj₂.trans hq_idx.symm))
    have hj_lt_take : j₁.1 < (lin.items.take q).length := by rw [List.length_take]; exact lt_min (hj₂_eq ▸ hj₁₂) j₁.2
    have hmem_take : lin.items[j₁] ∈ lin.items.take q := by
      have hget : (lin.items.take q)[j₁.1]'hj_lt_take = lin.items[j₁.1]'j₁.2 := List.getElem_take
      change lin.items[j₁.1]'j₁.2 ∈ lin.items.take q; rw [← hget]; exact List.getElem_mem _
    obtain ⟨r_u, hr_u⟩ := mem_linItem_mk_of_mem hmem_take hj₁; rw [mem_filter_map_idx_iff]; exact ⟨hu, r_u, hr_u⟩
  obtain ⟨m_cut, hm_le, hm_idle, hm_iff⟩ := applyIdxs_cut_aux rfl hγ hγ_idle hfull applyIdxs happly_pair
    happly_p0 happly_comp (fun u hu => (mem_filter_map_idx_iff _ _).1 hu |>.1) hmem_prefix_idx
    (fun _ _ hu hv hlt => applyIdxs_down_closed_aux lin q happly_p0 happly_comp hu hv hlt)
  have hsub : runExec I Cγ (α ++ α') = some (trα ++ tr', C') := by simp [runExec_append, hα, hα']
  obtain ⟨C_m, htake_m⟩ := runExec_take hsub m_cut
  have hM_le : trγ.length + m_cut ≤ trFull.length := by
    have hlen : trFull.length = trγ.length + (trα ++ tr').length := by rw [List.length_append]
    omega
  have hlin_eq_app := lin_applyOps_take_eq_of_lt lin q (trγ.length + m_cut) hM_le happly_pair hm_iff
  have htr_cut_eq : trFull.take (trγ.length + m_cut) = trγ ++ (trα ++ tr').take m_cut := by
    conv_lhs => rw [show trFull = trγ ++ (trα ++ tr') from rfl, List.take_append,
      List.take_of_length_le (Nat.le_add_right trγ.length m_cut), Nat.add_sub_cancel_left]
  exact ⟨m_cut, hm_le, C_m, htake_m, hm_idle _ C_m htake_m, by rw [hq_resp, hlin_eq_app, htr_cut_eq]; rfl⟩

/-- **Observation 3 (a):** Under `SingleUpdater`, `ObstructionFree`, and `LinearizableFrom`, if
`α` is `W`-absent from `Cγ` and a `Scan` operation starts and completes inside `α`, then its
return value cannot lie in `W`. -/
theorem observation3_a {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC : Config I} {v₀ : Vec c}
    (hsu : SingleUpdater I) (hof : ObstructionFree I initC) (hlin : LinearizableFrom I initC v₀)
    {γ α : List (SchedAction (n := n) O)} {W : Finset (Vec c)}
    (hw : WAbsent I initC v₀ γ α W)
    {trγ : List (StepOutcome I)} {Cγ : Config I} {trα : List (StepOutcome I)} {Cα : Config I}
    (hγ : runExec I initC γ = some (trγ, Cγ)) (hα : runExec I Cγ α = some (trα, Cα))
    {s e : Fin trα.length} {resp : Vec c}
    (hop : (trα[s]).op = .inr ()) (hcomp : CompleteAt trα s e (hop ▸ resp)) :
    resp ∉ W := by
  rcases hw with ⟨trγ', Cγ', trα', Cα', hγ', hγ_idle, hα', hcompW⟩
  rw [hγ] at hγ'; cases hγ'; rw [hα] at hα'; cases hα'
  obtain ⟨α', tr', C', hα', honly', hst', hidle'⟩ :=
    exists_p0_completion (C := Cα) hof ⟨γ ++ α, trγ ++ trα, by simp [runExec_append, hγ, hα]⟩
  obtain ⟨m_cut, hm_le, C_m, htake_m, hm_idle, hresp⟩ :=
    scan_resp_eq_prefix_objVal hsu hlin hγ hγ_idle hα hα' honly' hst' hidle' hop hcomp
  rw [hresp]
  exact hcompW α' tr' C' hα' honly' hst' hidle' m_cut hm_le ((trα ++ tr').take m_cut) C_m htake_m hm_idle

private theorem applyHistory_eq_nil_of_no_p0_started {n k : ℕ} {c : Fin k → ℕ}
    {O : ScannableSpec k c} {I : SharedMemImpl n O} (hsu : SingleUpdater I) :
    ∀ (ts : List (StepOutcome I)),
      (∀ o ∈ ts, o.proc.val = 0 → o.started = false) →
      (∀ o ∈ ts, o.started = true → I.allowedOp o.proc o.op) →
      applyHistory ts = []
  | [], _, _ => rfl
  | o :: rest, hno, hallow => by
      have hrest := applyHistory_eq_nil_of_no_p0_started hsu rest
        (fun x hx => hno x (List.mem_cons_of_mem _ hx))
        (fun x hx => hallow x (List.mem_cons_of_mem _ hx))
      rcases o with ⟨proc, op, started, finished, baseIdx, prim, baseResp⟩
      cases started with
      | false => simpa [applyHistory] using hrest
      | true =>
          have hne : proc.val ≠ 0 := fun h => by
            have := hno ⟨proc, op, true, finished, baseIdx, prim, baseResp⟩ (List.mem_cons_self ..) h
            simp at this
          have hop := hsu proc op hne
            (hallow ⟨proc, op, true, finished, baseIdx, prim, baseResp⟩ (List.mem_cons_self ..) rfl)
          simpa [applyHistory, hop] using hrest

/-- If `α` invokes no operations by `p₀`, any `Scan` starting and completing inside `α` returns
the exact object state at `Cγ`. -/
theorem scan_resp_eq_of_no_p0_steps {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC : Config I} {v₀ : Vec c}
    (hsu : SingleUpdater I) (hof : ObstructionFree I initC) (hlin : LinearizableFrom I initC v₀)
    {γ α : List (SchedAction (n := n) O)}
    {trγ : List (StepOutcome I)} {Cγ : Config I} {trα : List (StepOutcome I)} {Cα : Config I}
    (hγ : runExec I initC γ = some (trγ, Cγ))
    (hγ_idle : ∀ i : Fin n, i.val = 0 → Cγ.procState i = none)
    (hα : runExec I Cγ α = some (trα, Cα))
    (hno : ∀ o ∈ trα, o.proc.val = 0 → o.started = false)
    {s e : Fin trα.length} {resp : Vec c}
    (hop : (trα[s]).op = .inr ()) (hcomp : CompleteAt trα s e (hop ▸ resp)) :
    resp = objValOfTrace v₀ trγ := by
  obtain ⟨α', tr', C', hα', honly', hst', hidle'⟩ :=
    exists_p0_completion (C := Cα) hof ⟨γ ++ α, trγ ++ trα, by simp [runExec_append, hγ, hα]⟩
  obtain ⟨m_cut, _, _, _, _, hresp⟩ :=
    scan_resp_eq_prefix_objVal hsu hlin hγ hγ_idle hα hα' honly' hst' hidle' hop hcomp
  have hfull : runExec I initC (γ ++ (α ++ α')) = some (trγ ++ (trα ++ tr'), C') := by
    simp [runExec_append, hγ, hα, hα']
  have happ_nil : applyHistory ((trα ++ tr').take m_cut) = [] := by
    apply applyHistory_eq_nil_of_no_p0_started hsu
    · intro o ho hp
      rcases List.mem_append.1 (List.mem_of_mem_take ho) with ha | h'
      · exact hno o ha hp
      · exact hst' o h'
    · intro o ho hst
      exact runExec_allowedOp hfull o (List.mem_append_right _ (List.mem_of_mem_take ho)) hst
  simpa [objValOfTrace, applyHistory_append, O.applyFold_append, happ_nil] using hresp

private theorem stepFromActive_indist_full {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C₁ C₂ : Config I} {p : Fin n} {op : ScannableOp O}
    {started : Bool} {st : I.ActiveState p op} (hbase : C₁.baseVal = C₂.baseVal) :
    (stepFromActive I C₁ p op started st).1 = (stepFromActive I C₂ p op started st).1 ∧
    (stepFromActive I C₁ p op started st).2.baseVal =
      (stepFromActive I C₂ p op started st).2.baseVal ∧
    (stepFromActive I C₁ p op started st).2.procState p =
      (stepFromActive I C₂ p op started st).2.procState p := by
  unfold stepFromActive; dsimp only; rw [hbase]; split <;> simp [Function.update_self]

/-- A solo schedule by `p` produces identical outcomes and post-base-state from any two
configurations with matching `baseVal` and `procState p`. -/
theorem solo_runExec_of_base_eq {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {p : Fin n} :
    ∀ {β : List (SchedAction (n := n) O)} {C₁ C₂ C₁' : Config I} {tr : List (StepOutcome I)},
      IsOnlyOn O (fun q => q = p) β → C₁.baseVal = C₂.baseVal → C₁.procState p = C₂.procState p →
      runExec I C₁ β = some (tr, C₁') →
      ∃ C₂', runExec I C₂ β = some (tr, C₂') ∧ C₁'.baseVal = C₂'.baseVal ∧
        C₁'.procState p = C₂'.procState p
  | [], C₁, C₂, C₁', tr, _, hb, hp, hr => by
      simp [runExec] at hr; rcases hr with ⟨rfl, rfl⟩
      exact ⟨C₂, rfl, hb, hp⟩
  | act :: rest, C₁, C₂, C₁', tr, honly, hb, hp, hr => by
      obtain ⟨out, C₁m, tr', hs, hrest, rfl⟩ := runExec_cons_some hr
      have hap : act.proc = p := honly act (List.mem_cons_self ..)
      subst hap
      obtain ⟨C₂m, hs₂, hb_m, hp_m⟩ : ∃ C₂m, stepExec I C₂ act = some (out, C₂m) ∧
          C₁m.baseVal = C₂m.baseVal ∧ C₁m.procState act.proc = C₂m.procState act.proc := by
        rcases stepExec_some hs with ⟨op, hall, hps, hop, hsf⟩ | ⟨op, st, hps, hop, hsf⟩
        · obtain ⟨h1, h2, h3⟩ := stepFromActive_indist_full (I := I) (p := act.proc) (op := op)
            (started := true) (st := I.initActive act.proc op) hb
          have hc1 : C₁m = (stepFromActive I C₁ act.proc op true (I.initActive act.proc op)).2 :=
            (congrArg Prod.snd hsf).symm
          have ho1 : out = (stepFromActive I C₁ act.proc op true (I.initActive act.proc op)).1 :=
            (congrArg Prod.fst hsf).symm
          refine ⟨_, ?_, hc1 ▸ h2, hc1 ▸ h3⟩
          unfold stepExec; rw [← hp, hps, hop]; dsimp only; simp only [hall, ↓reduceDIte]
          rw [ho1, h1]
        · obtain ⟨h1, h2, h3⟩ := stepFromActive_indist_full (I := I) (p := act.proc) (op := op)
            (started := false) (st := st) hb
          have hc1 : C₁m = (stepFromActive I C₁ act.proc op false st).2 :=
            (congrArg Prod.snd hsf).symm
          have ho1 : out = (stepFromActive I C₁ act.proc op false st).1 :=
            (congrArg Prod.fst hsf).symm
          refine ⟨_, ?_, hc1 ▸ h2, hc1 ▸ h3⟩
          unfold stepExec; rw [← hp, hps, hop]; dsimp only; rw [ho1, h1]
      obtain ⟨C₂', hr₂, hbf, hpf⟩ := solo_runExec_of_base_eq
        (fun a ha => honly a (List.mem_cons_of_mem _ ha)) hb_m hp_m hrest
      exact ⟨C₂', by simp [runExec, hs₂, hr₂], hbf, hpf⟩

end Observation3Sec

/-! ## Section 5: Reachable Multi-Component Set `V`, Ordering `γ`, and Lemmas 4–5 -/

section Lemma45Sec

open Classical

/-- An implementation supports all `Apply` operations on process `p` if every component
invocation `Apply(y, op)` is allowed for `p`. -/
def SupportsAllApply {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) (p : Fin n) : Prop :=
  ∀ (y : Fin k) (op : O.Op y), I.allowedOp p (.inl ⟨y, op⟩)

/-- An implementation supports `Scan` for every process if `Scan()` is allowed for all `i`. -/
def SupportsAllScan {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) : Prop :=
  ∀ i : Fin n, I.allowedOp i (.inr ())

private theorem p0_solo_readOp_val {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC : Config I} {v₀ : Vec c}
    (hn : 0 < n) (hsu : SingleUpdater I) (hlin : LinearizableFrom I initC v₀)
    {δ σ : List (SchedAction (n := n) O)} {trδ trσ : List (StepOutcome I)} {D F : Config I}
    (hδ : runExec I initC δ = some (trδ, D)) (hD : D.procState ⟨0, hn⟩ = none)
    (hσ : runExec I D σ = some (trσ, F)) (hF : F.procState ⟨0, hn⟩ = none)
    (hst_tail : ∀ m : Fin trσ.length, m.1 ≠ 0 → (trσ[m]).started = false)
    {y : Fin k} {s₀ e₀ : Fin trσ.length} (hs₀ : s₀.1 = 0)
    (hop : (trσ[s₀]).op = .inl ⟨y, O.readOp y⟩) {r_y : O.Resp y}
    (hcomp : CompleteAt trσ s₀ e₀ (hop ▸ r_y)) :
    O.readDecode y r_y = (objValOfTrace v₀ trδ) y := by
  let p₀ : Fin n := ⟨0, hn⟩
  set trFull : List (StepOutcome I) := trδ ++ trσ
  have hfull : runExec I initC (δ ++ σ) = some (trFull, F) := by simp [runExec_append, hδ, hσ, trFull]
  obtain ⟨lin⟩ := hlin (δ ++ σ) trFull F hfull
  let s' : Fin trFull.length := ⟨trδ.length + s₀.1, by simp [trFull]⟩
  let e' : Fin trFull.length := ⟨trδ.length + e₀.1, by simp [trFull]⟩
  obtain ⟨hs'_op, hcomp_full⟩ := completeAt_append_right trδ trσ hop hcomp
  have hmem := lin.complete_mem s' e' (hs'_op ▸ r_y) hcomp_full
  obtain ⟨q, hq_lt, hq⟩ := List.mem_iff_getElem.1 hmem
  let qFin : Fin lin.items.length := ⟨q, hq_lt⟩
  have hq_idx : (lin.items[qFin]).idx = s' := by simpa [qFin] using congrArg LinItem.idx hq
  have hF_all : ∀ i : Fin n, i.val = 0 → F.procState i = none := fun i hi => by
    have : i = p₀ := Fin.ext hi; rw [this]; exact hF
  obtain ⟨happly_p0, happly_comp⟩ := apply_p0_and_complete hsu hfull hF_all
  let applyIdxs := ((lin.items.take q).filter (fun it => isApplyStep trFull[it.idx])).map LinItem.idx
  have happly_pair := applyIdxs_pairwise_aux lin q happly_p0 happly_comp
  have hmem_iff : ∀ u : Fin trFull.length, u ∈ applyIdxs ↔
      isApplyStep trFull[u] = true ∧ u.1 < trδ.length := fun u => by
    constructor
    · intro hu; obtain ⟨hu_app, r_u, hr_u⟩ := (mem_filter_map_idx_iff _ _).1 hu; refine ⟨hu_app, ?_⟩
      by_contra hge; have hge' : trδ.length ≤ u.1 := Nat.le_of_not_lt hge
      have hlt_σ : u.1 - trδ.length < trσ.length := by
        have : trFull.length = trδ.length + trσ.length := List.length_append; omega
      by_cases hz : u.1 - trδ.length = 0
      · have hus' : u = s' := Fin.ext (by simp [s', hs₀]; omega); subst hus'
        obtain ⟨j₁, hj₁_lt, hj₁⟩ := List.mem_iff_getElem.1 hr_u
        have hj₁_q : j₁ < q := lt_of_lt_of_le (by simpa [List.length_take] using hj₁_lt) (Nat.min_le_left _ _)
        have hj₁_len : j₁ < lin.items.length := lt_trans hj₁_q hq_lt
        have hj_idx : (lin.items[j₁]'hj₁_len).idx = s' := by
          have htake_get : (lin.items.take q)[j₁]'hj₁_lt = lin.items[j₁]'hj₁_len := List.getElem_take
          simpa [htake_get] using congrArg LinItem.idx hj₁
        have hjeq : j₁ = q := congrArg Fin.val
          (lin_idx_injective lin (i₁ := ⟨j₁, hj₁_len⟩) (i₂ := qFin) (hj_idx.trans hq_idx.symm))
        omega
      · have hst_u := isApplyStep_started hu_app
        have hget : trFull[u] = trσ[u.1 - trδ.length]'hlt_σ := by
          simp only [trFull, Fin.getElem_fin]; exact List.getElem_append_right hge'
        rw [hget] at hst_u; exact absurd (hst_tail ⟨u.1 - trδ.length, hlt_σ⟩ hz) (by simpa using hst_u)
    · rintro ⟨hu_app, hu_lt⟩
      have hidle_u : D.procState (trFull[u]).proc = none := by
        rw [show (trFull[u]).proc = p₀ from Fin.ext (happly_p0 u hu_app)]; exact hD
      obtain ⟨eu, ru, _, hcomp_u⟩ := completeAt_prefix_of_idle hδ hσ u hu_lt (isApplyStep_started hu_app) hidle_u
      obtain ⟨j₁, j₂, hj₁₂, hj₁, hj₂⟩ := lin.realtime u eu ru ⟨s', hs'_op ▸ r_y⟩ hcomp_u hmem (by simp [s', hs₀]; omega)
      have hj₂_eq : j₂.1 = q := congrArg Fin.val (lin_idx_injective lin (i₁ := j₂) (i₂ := qFin) (hj₂.trans hq_idx.symm))
      have hj_lt_take : j₁.1 < (lin.items.take q).length := by rw [List.length_take]; exact lt_min (hj₂_eq ▸ hj₁₂) j₁.2
      have hmem_take : lin.items[j₁] ∈ lin.items.take q := by
        have hget : (lin.items.take q)[j₁.1]'hj_lt_take = lin.items[j₁.1]'j₁.2 := List.getElem_take
        change lin.items[j₁.1]'j₁.2 ∈ lin.items.take q; rw [← hget]; exact List.getElem_mem _
      obtain ⟨r_u, hr_u⟩ := mem_linItem_mk_of_mem hmem_take hj₁; rw [mem_filter_map_idx_iff]; exact ⟨hu_app, r_u, hr_u⟩
  have hM_le : trδ.length ≤ trFull.length := by simp [trFull]
  have hlin_eq : linApplyOps (lin.items.take q) = applyHistory trδ := by
    have h1 := lin_applyOps_take_eq_of_lt lin q trδ.length hM_le happly_pair hmem_iff
    simpa [trFull, List.take_append_of_le_length le_rfl] using h1
  have hseq := linSeqValid_fold v₀ lin.items lin.seq_valid qFin
  have hr_eq : r_y = (O.compStep y ((objValOfTrace v₀ trδ) y) (O.readOp y)).2 := by
    have h1 : HEq (lin.items[qFin]).resp r_y := (linItem_resp_heq hq).trans (eqRec_resp_heq hs'_op r_y)
    have hop_q : (trFull[lin.items[qFin].idx]).op = .inl ⟨y, O.readOp y⟩ :=
      (congrArg (fun i : Fin trFull.length => (trFull[i]).op) hq_idx).trans hs'_op
    have h2 : HEq (O.seqStep (O.applyFold v₀ (linApplyOps (lin.items.take q)))
        (trFull[lin.items[qFin].idx]).op).2
        (O.compStep y ((objValOfTrace v₀ trδ) y) (O.readOp y)).2 := by
      have happ_eq : O.applyFold v₀ (linApplyOps (lin.items.take q)) = objValOfTrace v₀ trδ := by
        rw [hlin_eq]; rfl
      simpa [happ_eq] using seqStep_inl_heq O (objValOfTrace v₀ trδ) _ y (O.readOp y) hop_q
    exact eq_of_heq (h1.symm.trans ((heq_of_eq hseq).trans h2))
  rw [hr_eq]; exact O.readOp_resp y ((objValOfTrace v₀ trδ) y)

/-- Under `SingleUpdater`, `ObstructionFree`, `LinearizableFrom`, and `SupportsAllApply`,
two `p₀`-idle reachable configurations with identical base-object states represent the exact same
sequential object value (even when all scanners `p₁..p_{n-1}` are mid-operation). -/
theorem p0_readOp_distinguishes {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC D₁ D₂ : Config I} {v₀ : Vec c}
    (hn : 0 < n) (hsu : SingleUpdater I) (hof : ObstructionFree I initC)
    (hlin : LinearizableFrom I initC v₀) (happ : SupportsAllApply I ⟨0, hn⟩)
    {δ₁ δ₂ : List (SchedAction (n := n) O)} {tr₁ tr₂ : List (StepOutcome I)}
    (hδ₁ : runExec I initC δ₁ = some (tr₁, D₁))
    (hδ₂ : runExec I initC δ₂ = some (tr₂, D₂))
    (hD₁ : ∀ p : Fin n, p.val = 0 → D₁.procState p = none)
    (hD₂ : ∀ p : Fin n, p.val = 0 → D₂.procState p = none)
    (hbase : D₁.baseVal = D₂.baseVal) :
    objValOfTrace v₀ tr₁ = objValOfTrace v₀ tr₂ := by
  let p₀ : Fin n := ⟨0, hn⟩
  funext y
  let op_y : ScannableOp O := .inl ⟨y, O.readOp y⟩
  let act_y : SchedAction (n := n) O := ⟨p₀, some op_y⟩
  have hid₁ : D₁.procState p₀ = none := hD₁ p₀ rfl
  have hid₂ : D₂.procState p₀ = none := hD₂ p₀ rfl
  have hall : I.allowedOp p₀ op_y := happ y (O.readOp y)
  have hs₁ : ∃ out₀ C₁', stepExec I D₁ act_y = some (out₀, C₁') ∧
      out₀.started = true ∧ out₀.op = op_y := by
    unfold stepExec; rw [hid₁]; dsimp only [act_y]
    simp only [hall, ↓reduceDIte, stepFromActive]
    refine ⟨_, _, rfl, ?_, ?_⟩ <;> (split <;> rfl)
  rcases hs₁ with ⟨out₀, C₁', hs₀, hst₀, hop₀⟩
  have hreach₁' : Reachable I initC C₁' :=
    ⟨δ₁ ++ [act_y], tr₁ ++ [out₀], by simp [runExec_append, hδ₁, runExec, hs₀]⟩
  obtain ⟨β, trβ, F₁, hβ, honlyβ, hstβ, hidF₁⟩ :
      ∃ (β : List (SchedAction (n := n) O)) (trβ : List (StepOutcome I)) (F₁ : Config I),
        runExec I C₁' β = some (trβ, F₁) ∧ IsOnlyOn O (fun p => p = p₀) β ∧
        (∀ o ∈ trβ, o.started = false) ∧ F₁.procState p₀ = none := by
    by_cases hnone : C₁'.procState p₀ = none
    · exact ⟨[], [], C₁', rfl, fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h), hnone⟩
    · have hsome : (C₁'.procState p₀).isSome = true := by
        cases hps : C₁'.procState p₀ with
        | none => exact absurd hps hnone
        | some _ => rfl
      obtain ⟨β, trβ, F₁, hβ, honlyβ, hstβ, hidF₁, _⟩ := hof C₁' p₀ hreach₁' hsome
      exact ⟨β, trβ, F₁, hβ, honlyβ, hstβ, hidF₁⟩
  let σ := act_y :: β
  let trσ := out₀ :: trβ
  have hσ₁ : runExec I D₁ σ = some (trσ, F₁) := by simp [σ, trσ, runExec, hs₀, hβ]
  have honlyσ : IsOnlyOn O (fun p => p = p₀) σ := fun a ha => by
    rcases List.mem_cons.1 ha with rfl | hb
    · rfl
    · exact honlyβ a hb
  obtain ⟨F₂, hσ₂, _, hF₂_eq⟩ := solo_runExec_of_base_eq honlyσ hbase (hid₁.trans hid₂.symm) hσ₁
  have hidF₂ : F₂.procState p₀ = none := hF₂_eq.symm.trans hidF₁
  have hlen0 : 0 < trσ.length := by simp [trσ]
  let s₀ : Fin trσ.length := ⟨0, hlen0⟩
  have hst₀' : (trσ[s₀]).started = true := hst₀
  have hproc₀ : (trσ[s₀]).proc = p₀ := stepExec_proc_eq hs₀
  obtain ⟨e₀, r_y_raw, hcomp₀, _⟩ := completeAt_of_idle_end σ D₁ F₁ trσ s₀ hσ₁ hst₀'
    (by rw [hproc₀]; exact hidF₁)
  have hop₀' : (trσ[s₀]).op = .inl ⟨y, O.readOp y⟩ := hop₀
  let r_y : ScannableResp O (.inl ⟨y, O.readOp y⟩) := hop₀' ▸ r_y_raw
  have hcomp₀' : CompleteAt trσ s₀ e₀ (hop₀' ▸ r_y) := by
    have hr : (hop₀' ▸ r_y : ScannableResp O (trσ[s₀]).op) = r_y_raw := by
      dsimp only [r_y]; exact eq_of_heq ((eqRec_resp_heq hop₀' _).trans (eqRec_resp_heq hop₀'.symm _))
    rwa [hr]
  have hst_tail : ∀ m : Fin trσ.length, m.1 ≠ 0 → (trσ[m]).started = false := fun m hm => by
    cases m using Fin.cases with
    | zero => exact absurd rfl hm
    | succ m' => exact hstβ _ (List.getElem_mem _)
  have h1 := p0_solo_readOp_val hn hsu hlin hδ₁ hid₁ hσ₁ hidF₁ hst_tail rfl hop₀' hcomp₀'
  have h2 := p0_solo_readOp_val hn hsu hlin hδ₂ hid₂ hσ₂ hidF₂ hst_tail rfl hop₀' hcomp₀'
  exact h1.symm.trans h2

/-- The set `V` of component vectors having at least two nonzero coordinates. -/
noncomputable def VSet (k : ℕ) (c : Fin k → ℕ) : Finset (Vec c) :=
  Finset.univ.filter (fun v => ∃ y₁ y₂ : Fin k, y₁ ≠ y₂ ∧ (v y₁).val ≠ 0 ∧ (v y₂).val ≠ 0)

private theorem finset_sum_const_le {α : Type*} (s : Finset α) (a : ℕ) (f : α → ℕ)
    (hf : ∀ x ∈ s, a ≤ f x) : s.card * a ≤ ∑ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.sum_insert hx]
      have hx_le := hf x (Finset.mem_insert_self ..)
      have hs_le := ih fun y hy => hf y (Finset.mem_insert_of_mem hy)
      nlinarith

/-- Component vectors having a single nonzero coordinate at `y` (with all other coordinates `0`). -/
noncomputable def singleNonzeroVec {k : ℕ} {c : Fin k → ℕ} (y : Fin k) : Finset (Vec c) :=
  Finset.univ.filter (fun v => (v y).val ≠ 0 ∧ ∀ z : Fin k, z ≠ y → (v z).val = 0)

/-- Cardinality of `singleNonzeroVec y` is `c y - 1`. -/
theorem singleNonzeroVec_card {k : ℕ} {c : Fin k → ℕ} (hc : ∀ y : Fin k, 0 < c y)
    (y : Fin k) : (singleNonzeroVec (c := c) y).card = c y - 1 := by
  have hcard : (singleNonzeroVec (c := c) y).card = (Finset.univ : Finset (Fin (c y - 1))).card :=
    Finset.card_bij
      (fun v hv => ⟨(v y).val - 1, by have := (v y).isLt; have := (Finset.mem_filter.1 hv).2.1; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ heq => by
        simp only [singleNonzeroVec, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        have h1 := congrArg Fin.val heq; dsimp only at h1
        funext z; by_cases hzy : z = y
        · subst hzy; have := hv₁.1; have := hv₂.1; exact Fin.ext (by omega)
        · exact Fin.ext ((hv₁.2 z hzy).trans (hv₂.2 z hzy).symm))
      (fun a _ => by
        let v : Vec c := Function.update (zeroVec hc) y ⟨a.1 + 1, by have := a.isLt; omega⟩
        refine ⟨v, ?_, Fin.ext (by simp [v])⟩
        simp only [singleNonzeroVec, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by simp [v], fun z hz => by simp [v, Function.update_of_ne hz, zeroVec]⟩)
  simpa using hcard

/-- Product dominates sum when `1 ≤ k` and every `c y ≥ 2`. -/
theorem sum_le_prod_of_two_le : ∀ (k : ℕ), 1 ≤ k → ∀ (c : Fin k → ℕ),
    (∀ y : Fin k, 2 ≤ c y) → ∑ y : Fin k, c y ≤ ∏ y : Fin k, c y
  | 0, hk, _, _ => by omega
  | 1, _, _, _ => by simp
  | m + 2, _, c, hc => by
      let c' : Fin (m + 1) → ℕ := fun i => c i.succ
      have hc' : ∀ i : Fin (m + 1), 2 ≤ c' i := fun i => hc i.succ
      have ih := sum_le_prod_of_two_le (m + 1) (Nat.succ_pos m) c' hc'
      have hS2 : 2 ≤ ∑ i : Fin (m + 1), c' i := by
        have h1 := finset_sum_const_le (Finset.univ : Finset (Fin (m + 1))) 2 c' fun i _ => hc' i
        simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
      have hc0 : 2 ≤ c 0 := hc 0; rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      change c 0 + ∑ i : Fin (m + 1), c' i ≤ c 0 * ∏ i : Fin (m + 1), c' i
      exact le_trans (by nlinarith) (Nat.mul_le_mul_left (c 0) ih)

/-- Exact cardinality of `VSet`: `∏ y, c y - ∑ y, c y + k - 1` when `1 ≤ k` and `∀ y, 2 ≤ c y`. -/
theorem VSet_card {k : ℕ} {c : Fin k → ℕ} (hk : 1 ≤ k) (hc : ∀ y : Fin k, 2 ≤ c y) :
    (VSet k c).card = ∏ y : Fin k, c y - ∑ y : Fin k, c y + k - 1 := by
  have hcpos : ∀ y : Fin k, 0 < c y := fun y => lt_of_lt_of_le (by omega) (hc y)
  let complFin : Finset (Vec c) :=
    insert (zeroVec hcpos) (Finset.univ.biUnion (singleNonzeroVec (c := c)))
  have hcompl_eq : (VSet k c)ᶜ = complFin := by
    ext v
    simp only [Finset.mem_compl, VSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and, complFin, Finset.mem_insert, Finset.mem_biUnion, singleNonzeroVec]
    constructor
    · intro hno
      by_cases hex : ∃ y : Fin k, (v y).val ≠ 0
      · rcases hex with ⟨y, hy⟩
        exact Or.inr ⟨y, hy, fun z hzy => by by_contra hnz; exact hno y z (Ne.symm hzy) hy hnz⟩
      · push Not at hex; exact Or.inl (funext fun y => Fin.ext (hex y))
    · rintro (rfl | ⟨y, _, hz⟩) y₁ y₂ hne h₁ h₂
      · simp [zeroVec] at h₁
      · by_cases hy₁ : y₁ = y
        · subst hy₁; exact h₂ (hz y₂ hne.symm)
        · exact h₁ (hz y₁ hy₁)
  have hzero_not_mem : zeroVec hcpos ∉ Finset.univ.biUnion (singleNonzeroVec (c := c)) := by
    simp [singleNonzeroVec, zeroVec]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (singleNonzeroVec (c := c)) := by
    intro y₁ _ y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro v hv₁ hv₂; simp only [singleNonzeroVec, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact absurd (hv₁.2 y₂ hne.symm) hv₂.1
  have hcompl_card : (VSet k c)ᶜ.card = 1 + ∑ y : Fin k, (c y - 1) := by
    rw [hcompl_eq, Finset.card_insert_of_notMem hzero_not_mem, Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl fun y _ => singleNonzeroVec_card hcpos y, Nat.add_comm]
  have htot : (VSet k c).card + (VSet k c)ᶜ.card = ∏ y : Fin k, c y := by
    rw [Finset.card_add_card_compl]; simp [Fintype.card_pi]
  have hsum_pred : ∑ y : Fin k, (c y - 1) + k = ∑ y : Fin k, c y := by
    have hadd : ∑ y : Fin k, ((c y - 1) + 1) = ∑ y : Fin k, c y :=
      Finset.sum_congr rfl fun y _ => Nat.sub_add_cancel (hcpos y)
    simpa [Finset.sum_add_distrib] using hadd
  have hk_le_sum : k ≤ ∑ y : Fin k, c y := by
    simpa using finset_sum_const_le (Finset.univ : Finset (Fin k)) 1 c fun y _ => hcpos y
  have hsum_le_prod := sum_le_prod_of_two_le k hk c hc
  omega

/-- Minimum number of component operations needed under `O.FullyReusable` to move component `y`
from `u` to `w`. -/
noncomputable def minDist {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (y : Fin k) (u w : Fin (c y)) : ℕ :=
  Nat.find (show ∃ m : ℕ, ∃ ops : List (O.Op y), ops.length = m ∧ O.compFold y u ops = w from
    let ⟨ops, hops⟩ := hfr y u w; ⟨ops.length, ops, rfl, hops⟩)

/-- Realizing shortest operation list achieving `minDist O hfr y u w`. -/
theorem exists_ops_of_minDist {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (y : Fin k) (u w : Fin (c y)) :
    ∃ ops : List (O.Op y), ops.length = minDist O hfr y u w ∧ O.compFold y u ops = w :=
  Nat.find_spec (show ∃ m : ℕ, ∃ ops : List (O.Op y), ops.length = m ∧ O.compFold y u ops = w from
    let ⟨ops, hops⟩ := hfr y u w; ⟨ops.length, ops, rfl, hops⟩)

/-- Upper bound on `minDist` by any realizing list's length. -/
theorem minDist_le_length {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) {y : Fin k} {u w : Fin (c y)} {ops : List (O.Op y)}
    (hfold : O.compFold y u ops = w) : minDist O hfr y u w ≤ ops.length :=
  Nat.find_min' _ ⟨ops, rfl, hfold⟩

/-- `minDist` equals `0` iff start and target component values are equal. -/
theorem minDist_eq_zero_iff {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (y : Fin k) (u w : Fin (c y)) : minDist O hfr y u w = 0 ↔ u = w := by
  constructor
  · intro h0
    obtain ⟨ops, hlen, hfold⟩ := exists_ops_of_minDist O hfr y u w
    rw [h0] at hlen; cases List.length_eq_zero_iff.1 hlen; exact hfold
  · rintro rfl; exact Nat.eq_zero_of_le_zero (minDist_le_length O hfr (ops := []) rfl)

/-- Shortest number of component steps from `0` to `d`. -/
noncomputable def reachLen {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (y : Fin k) (d : Fin (c y)) : ℕ :=
  minDist O hfr y ⟨0, O.c_pos y⟩ d

/-- Shortest number of component steps from `d` back to `0`. -/
noncomputable def resetLen {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (y : Fin k) (d : Fin (c y)) : ℕ :=
  minDist O hfr y d ⟨0, O.c_pos y⟩

/-- Along a shortest `0 → d` list `ops`, every strict prefix ends at smaller `reachLen`. -/
theorem reachLen_take_lt {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) {y : Fin k} {d : Fin (c y)} {ops : List (O.Op y)}
    (hlen : ops.length = reachLen O hfr y d) {t : ℕ} (ht : t < ops.length) :
    reachLen O hfr y (O.compFold y ⟨0, O.c_pos y⟩ (ops.take t)) < reachLen O hfr y d := by
  have hle : reachLen O hfr y (O.compFold y ⟨0, O.c_pos y⟩ (ops.take t)) ≤ (ops.take t).length :=
    minDist_le_length O hfr (u := ⟨0, O.c_pos y⟩) (ops := ops.take t) rfl
  rw [List.length_take_of_le (le_of_lt ht)] at hle; omega

/-- Along a shortest `d → 0` list `ops`, every non-empty prefix ends at smaller `resetLen`. -/
theorem resetLen_take_lt {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) {y : Fin k} {d : Fin (c y)} {ops : List (O.Op y)}
    (hlen : ops.length = resetLen O hfr y d) (hfold : O.compFold y d ops = ⟨0, O.c_pos y⟩)
    {t : ℕ} (ht0 : 0 < t) (ht : t ≤ ops.length) :
    resetLen O hfr y (O.compFold y d (ops.take t)) < resetLen O hfr y d := by
  have hsplit : O.compFold y (O.compFold y d (ops.take t)) (ops.drop t) = ⟨0, O.c_pos y⟩ := by
    rw [← O.compFold_append, List.take_append_drop]; exact hfold
  have hle : resetLen O hfr y (O.compFold y d (ops.take t)) ≤ (ops.drop t).length :=
    minDist_le_length O hfr hsplit
  rw [List.length_drop] at hle; omega

/-- Index `j` of the first nonzero coordinate of `v` (or `k` if `v = 0`). -/
noncomputable def firstNonzero {k : ℕ} {c : Fin k → ℕ} (v : Vec c) : ℕ :=
  if h : ∃ j : ℕ, ∃ hj : j < k, (v ⟨j, hj⟩).val ≠ 0 then Nat.find h else k

/-- Upper bound `firstNonzero v ≤ k`. -/
theorem firstNonzero_le {k : ℕ} {c : Fin k → ℕ} (v : Vec c) : firstNonzero v ≤ k := by
  unfold firstNonzero; split
  · next h => exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

/-- Every nonzero coordinate `y` satisfies `firstNonzero v ≤ y.1`. -/
theorem firstNonzero_le_of_ne_zero {k : ℕ} {c : Fin k → ℕ} {v : Vec c} {y : Fin k}
    (hy : (v y).val ≠ 0) : firstNonzero v ≤ y.1 := by
  unfold firstNonzero; have hex : ∃ j : ℕ, ∃ hj : j < k, (v ⟨j, hj⟩).val ≠ 0 := ⟨y.1, y.2, hy⟩
  simp only [hex, ↓reduceDIte]; exact Nat.find_min' hex ⟨y.2, hy⟩

/-- Every coordinate strictly before `firstNonzero v` equals `0`. -/
theorem zero_of_lt_firstNonzero {k : ℕ} {c : Fin k → ℕ} {v : Vec c} {y : Fin k}
    (hy : y.1 < firstNonzero v) : (v y).val = 0 := by
  by_contra hnz; have := firstNonzero_le_of_ne_zero hnz; omega

/-- If `firstNonzero v < k`, the coordinate `⟨firstNonzero v, h⟩` is nonzero. -/
theorem ne_zero_at_firstNonzero {k : ℕ} {c : Fin k → ℕ} {v : Vec c}
    (h : firstNonzero v < k) : (v ⟨firstNonzero v, h⟩).val ≠ 0 := by
  by_cases hex : ∃ j : ℕ, ∃ hj : j < k, (v ⟨j, hj⟩).val ≠ 0
  · have hfn : firstNonzero v = Nat.find hex := by simp [firstNonzero, hex]
    rw [congrArg (fun z : Fin k => (v z).val) (Fin.ext hfn : (⟨firstNonzero v, h⟩ : Fin k) =
      ⟨Nat.find hex, (Nat.find_spec hex).1⟩)]; exact (Nat.find_spec hex).2
  · have hfn : firstNonzero v = k := by simp [firstNonzero, hex]
    omega

/-- Every vector in `VSet k c` has `firstNonzero v < k`. -/
theorem firstNonzero_lt_of_mem_VSet {k : ℕ} {c : Fin k → ℕ} {v : Vec c}
    (hv : v ∈ VSet k c) : firstNonzero v < k := by
  obtain ⟨y₁, _, _, h₁, _⟩ := (Finset.mem_filter.1 hv).2; exact lt_of_le_of_lt (firstNonzero_le_of_ne_zero h₁) y₁.2

/-- Strict lexicographic order on `ℤ × ℤ × ℕ`. -/
def tripleLT (a b : ℤ × ℤ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

/-- `tripleLT` is irreflexive. -/
theorem tripleLT_irrefl (a : ℤ × ℤ × ℕ) : ¬tripleLT a a := by rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> omega

/-- `tripleLT` is transitive. -/
theorem tripleLT_trans {a b d : ℤ × ℤ × ℕ} (hab : tripleLT a b) (hbd : tripleLT b d) : tripleLT a d := by
  rcases hab with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩ <;> rcases hbd with k1 | ⟨f1, k2 | ⟨f2, k3⟩⟩ <;>
    first | exact Or.inl (by omega) | exact Or.inr ⟨e1.trans f1, Or.inl (by omega)⟩ |
      exact Or.inr ⟨e1.trans f1, Or.inr ⟨e2.trans f2, by omega⟩⟩

/-- Trichotomy of `tripleLT`. -/
theorem tripleLT_trichotomous (a b : ℤ × ℤ × ℕ) : a = b ∨ tripleLT a b ∨ tripleLT b a := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  rcases lt_trichotomy a1 b1 with h1 | rfl | h1
  · exact Or.inr (Or.inl (Or.inl h1))
  · rcases lt_trichotomy a2 b2 with h2 | rfl | h2
    · exact Or.inr (Or.inl (Or.inr ⟨rfl, Or.inl h2⟩))
    · rcases lt_trichotomy a3 b3 with h3 | rfl | h3
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, h3⟩⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, h3⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

/-- Strict lexicographic order on lists of `ℤ × ℤ × ℕ`. -/
def listTripleLT : List (ℤ × ℤ × ℕ) → List (ℤ × ℤ × ℕ) → Prop
  | [], [] => False | [], _ :: _ => True | _ :: _, [] => False
  | a :: as, b :: bs => tripleLT a b ∨ (a = b ∧ listTripleLT as bs)

/-- `listTripleLT` is irreflexive. -/
theorem listTripleLT_irrefl : ∀ l : List (ℤ × ℤ × ℕ), ¬listTripleLT l l
  | [], h => h | a :: _, Or.inl ha => tripleLT_irrefl a ha | _ :: l, Or.inr ⟨_, hl⟩ => listTripleLT_irrefl l hl

/-- `listTripleLT` is transitive. -/
theorem listTripleLT_trans : ∀ {l₁ l₂ l₃ : List (ℤ × ℤ × ℕ)},
    listTripleLT l₁ l₂ → listTripleLT l₂ l₃ → listTripleLT l₁ l₃
  | [], [], _, h, _ => False.elim h | [], _ :: _, [], _, h => False.elim h | [], _ :: _, _ :: _, _, _ => trivial
  | _ :: _, [], _, h, _ => False.elim h | _ :: _, _ :: _, [], _, h => False.elim h
  | _ :: as, _ :: bs, _ :: ds, h₁₂, h₂₃ => by
      rcases h₁₂ with ha | ⟨eab, has⟩ <;> rcases h₂₃ with hb | ⟨ebd, hbs⟩
      · exact Or.inl (tripleLT_trans ha hb)
      · subst ebd; exact Or.inl ha
      · subst eab; exact Or.inl hb
      · exact Or.inr ⟨eab.trans ebd, listTripleLT_trans has hbs⟩

/-- Trichotomy of `listTripleLT`. -/
theorem listTripleLT_trichotomous : ∀ l₁ l₂ : List (ℤ × ℤ × ℕ),
    l₁ = l₂ ∨ listTripleLT l₁ l₂ ∨ listTripleLT l₂ l₁
  | [], [] => Or.inl rfl
  | [], _ :: _ => Or.inr (Or.inl trivial)
  | _ :: _, [] => Or.inr (Or.inr trivial)
  | a :: as, b :: bs => by
      rcases tripleLT_trichotomous a b with rfl | h | h
      · rcases listTripleLT_trichotomous as bs with rfl | hs | hs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, hs⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hs⟩))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))

/-- Tail-key sequence indexed from `k - 1` down to `0` used by Ovens' ordering `γ` on `V`. -/
noncomputable def tailKeyList {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (v : Vec c) : List (ℤ × ℤ × ℕ) :=
  (List.finRange k).reverse.map fun y =>
    if firstNonzero v < y.1 then
      (-(reachLen O hfr y (v y) : ℤ), -(resetLen O hfr y (v y) : ℤ), (v y).val)
    else (0, 0, 0)

/-- Head-key triple on coordinate `j = firstNonzero v` prioritizing negated `resetLen`. -/
noncomputable def headKeyTriple {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (v : Vec c) : ℤ × ℤ × ℕ :=
  if h : firstNonzero v < k then
    let j : Fin k := ⟨firstNonzero v, h⟩
    (-(resetLen O hfr j (v j) : ℤ), -(reachLen O hfr j (v j) : ℤ), (v j).val)
  else (0, 0, 0)

/-- Full canonical ordering key `(firstNonzero v, tailKeyList v, headKeyTriple v)` for `γ`. -/
noncomputable def gammaKey {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (v : Vec c) : ℕ × List (ℤ × ℤ × ℕ) × (ℤ × ℤ × ℕ) :=
  (firstNonzero v, tailKeyList O hfr v, headKeyTriple O hfr v)

/-- `gammaKey` is injective on `Vec c`. -/
theorem gammaKey_injective {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) {u w : Vec c} (heq : gammaKey O hfr u = gammaKey O hfr w) : u = w := by
  have hfn : firstNonzero u = firstNonzero w := congrArg Prod.fst heq
  have htail : tailKeyList O hfr u = tailKeyList O hfr w := congrArg (fun p => p.2.1) heq
  have hhead : headKeyTriple O hfr u = headKeyTriple O hfr w := congrArg (fun p => p.2.2) heq
  funext y; rcases lt_trichotomy y.1 (firstNonzero u) with hlt | heqj | hgt
  · exact Fin.ext ((zero_of_lt_firstNonzero hlt).trans (zero_of_lt_firstNonzero (hfn ▸ hlt)).symm)
  · have hk : firstNonzero u < k := heqj ▸ y.2; have hkw : firstNonzero w < k := hfn ▸ hk
    unfold headKeyTriple at hhead; simp only [hk, hkw, ↓reduceDIte] at hhead
    have hv : (u ⟨firstNonzero u, hk⟩).val = (w ⟨firstNonzero w, hkw⟩).val := congrArg (·.2.2) hhead
    exact Fin.ext ((congrArg (fun z : Fin k => (u z).val) (Fin.ext heqj)).trans
      (hv.trans (congrArg (fun z : Fin k => (w z).val) (Fin.ext (hfn.symm.trans heqj.symm)))))
  · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 (List.mem_finRange y))
    have h1 := congrArg (fun l => l[idx]?) htail
    simp only [tailKeyList, List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some,
      Option.some.injEq, hget, hgt, hfn ▸ hgt, ↓reduceIte] at h1
    exact Fin.ext (congrArg (·.2.2) h1)

/-- Strict Ovens total order `γ` on `Vec c`. -/
def gammaLT {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable) (u w : Vec c) : Prop :=
  let ku := gammaKey O hfr u; let kw := gammaKey O hfr w
  ku.1 < kw.1 ∨ (ku.1 = kw.1 ∧ (listTripleLT ku.2.1 kw.2.1 ∨ (ku.2.1 = kw.2.1 ∧ tripleLT ku.2.2 kw.2.2)))

/-- Weak Ovens total order `≤_γ` on `Vec c`. -/
def gammaLE {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable) (u w : Vec c) : Prop :=
  u = w ∨ gammaLT O hfr u w

/-- `gammaLT` is irreflexive. -/
theorem gammaLT_irrefl {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (u : Vec c) : ¬gammaLT O hfr u u := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> [omega; exact listTripleLT_irrefl _ h; exact tripleLT_irrefl _ h]

/-- `gammaLT` is transitive. -/
theorem gammaLT_trans {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable)
    {u w z : Vec c} (huw : gammaLT O hfr u w) (hwz : gammaLT O hfr w z) : gammaLT O hfr u z := by
  rcases huw with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩ <;> rcases hwz with k1 | ⟨f1, k2 | ⟨f2, k3⟩⟩ <;> first
    | exact Or.inl (by omega)
    | exact Or.inr ⟨e1.trans f1, Or.inl (listTripleLT_trans h2 k2)⟩
    | exact Or.inr ⟨e1.trans f1, Or.inl (f2 ▸ h2)⟩
    | exact Or.inr ⟨e1.trans f1, Or.inl (e2 ▸ k2)⟩
    | exact Or.inr ⟨e1.trans f1, Or.inr ⟨e2.trans f2, tripleLT_trans h3 k3⟩⟩

/-- Trichotomy of `gammaLT`. -/
theorem gammaLT_trichotomous {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (u w : Vec c) : u = w ∨ gammaLT O hfr u w ∨ gammaLT O hfr w u := by
  rcases lt_trichotomy (gammaKey O hfr u).1 (gammaKey O hfr w).1 with h1 | h1 | h1
  · exact Or.inr (Or.inl (Or.inl h1))
  · rcases listTripleLT_trichotomous (gammaKey O hfr u).2.1 (gammaKey O hfr w).2.1 with h2 | h2 | h2
    · rcases tripleLT_trichotomous (gammaKey O hfr u).2.2 (gammaKey O hfr w).2.2 with h3 | h3 | h3
      · exact Or.inl (gammaKey_injective O hfr (Prod.ext h1 (Prod.ext h2 h3)))
      · exact Or.inr (Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, h3⟩⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨h1, Or.inl h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, Or.inl h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

instance instIsTransGammaLE {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable) :
    IsTrans (Vec c) (gammaLE O hfr) :=
  ⟨fun _ _ _ huw hwz => match huw, hwz with
    | Or.inl rfl, h => h | Or.inr h, Or.inl rfl => Or.inr h
    | Or.inr h₁, Or.inr h₂ => Or.inr (gammaLT_trans O hfr h₁ h₂)⟩

instance instIsAntisymmGammaLE {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable) :
    Std.Antisymm (gammaLE O hfr) :=
  ⟨fun u _ huw hwu => match huw, hwu with
    | Or.inl h, _ => h | _, Or.inl h => h.symm
    | Or.inr h₁, Or.inr h₂ => absurd (gammaLT_trans O hfr h₁ h₂) (gammaLT_irrefl O hfr u)⟩

instance instIsTotalGammaLE {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable) :
    Std.Total (gammaLE O hfr) :=
  ⟨fun u w => match gammaLT_trichotomous O hfr u w with
    | Or.inl rfl => Or.inl (Or.inl rfl) | Or.inr (Or.inl h) => Or.inl (Or.inr h)
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)⟩

/-- Sorted list `V₁, ..., V_m` enumerating `VSet k c` in increasing Ovens `γ`-order. -/
noncomputable def VList {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable) : List (Vec c) :=
  (VSet k c).sort (gammaLE O hfr)

/-- Length of `VList O hfr` equals `∏ y, c y - ∑ y, c y + k - 1` when `1 ≤ k` and `∀ y, 2 ≤ c y`. -/
theorem VList_length {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (hk : 1 ≤ k) (hc : ∀ y : Fin k, 2 ≤ c y) :
    (VList O hfr).length = ∏ y : Fin k, c y - ∑ y : Fin k, c y + k - 1 := by
  rw [VList, Finset.length_sort, VSet_card hk hc]

/-- Membership in `VList` is equivalent to membership in `VSet`. -/
theorem mem_VList_iff {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (v : Vec c) : v ∈ VList O hfr ↔ v ∈ VSet k c := by simp [VList, Finset.mem_sort]

/-- Any vector `w` with `VList[i] ≤_γ w` cannot lie in `VList.take i`. -/
theorem not_mem_VList_take_of_gammaLE {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) {i : ℕ} (hi : i < (VList O hfr).length)
    {w : Vec c} (hle : gammaLE O hfr ((VList O hfr)[i]) w) : w ∉ (VList O hfr).take i := by
  intro hmem; obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.1 hmem; rw [List.length_take] at hr
  have hri : r < i := by omega
  have hr_len : r < (VList O hfr).length := lt_trans hri hi
  have hget' : (VList O hfr)[r] = w := by simpa [List.getElem_take] using hget
  have hle_ri := (List.pairwise_iff_getElem.1 (Finset.pairwise_sort (VSet k c) (gammaLE O hfr))) r i hr_len hi hri
  have hne : (VList O hfr)[r] ≠ (VList O hfr)[i] := fun heq => by
    have hfin : (⟨r, hr_len⟩ : Fin (VList O hfr).length) = ⟨i, hi⟩ :=
      (List.nodup_iff_injective_getElem.1 (Finset.sort_nodup _ _)) heq
    have : r = i := congrArg Fin.val hfin; omega
  change gammaLE O hfr ((VList O hfr)[r]) ((VList O hfr)[i]) at hle_ri
  rw [hget'] at hle_ri hne; exact hne (Std.Antisymm.antisymm _ _ hle_ri hle)

/-- Any vector `w` strictly `γ`-greater than `VList[i]` cannot lie in `VList.take (i + 1)`. -/
theorem not_mem_VList_take_of_gammaLT {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) {i : ℕ} (hi : i < (VList O hfr).length)
    {w : Vec c} (hlt : gammaLT O hfr ((VList O hfr)[i]) w) : w ∉ (VList O hfr).take (i + 1) := by
  intro hmem; obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.1 hmem; rw [List.length_take] at hr
  have hget' : (VList O hfr)[r] = w := by simpa [List.getElem_take] using hget
  rcases eq_or_lt_of_le (show r ≤ i by omega) with rfl | hri
  · rw [hget'] at hlt; exact gammaLT_irrefl O hfr w hlt
  · exact not_mem_VList_take_of_gammaLE O hfr hi (Or.inr hlt)
      (List.mem_iff_getElem.2 ⟨r, by rw [List.length_take]; omega, by simpa [List.getElem_take] using hget⟩)

private theorem tailKeyList_eq_of_eq_above {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) {u w : Vec c} (hfn : firstNonzero u = firstNonzero w)
    (habove : ∀ y : Fin k, firstNonzero u < y.1 → u y = w y) : tailKeyList O hfr u = tailKeyList O hfr w := by
  unfold tailKeyList; congr 1; funext y; rw [hfn]; split
  · next hy => rw [habove y (hfn ▸ hy)]
  · rfl

private theorem listTripleLT_of_reverse_index {k : ℕ} {f g : Fin k → ℤ × ℤ × ℕ}
    {r₀ : Fin k} (hlt_r : tripleLT (f r₀) (g r₀)) (heq_above : ∀ r : Fin k, r₀.1 < r.1 → f r = g r) :
    listTripleLT ((List.finRange k).reverse.map f) ((List.finRange k).reverse.map g) := by
  have hgt_idx : ∀ {l : List (Fin k)}, l.Pairwise (fun a b => b.1 < a.1) →
      (∀ r ∈ l, r₀.1 < r.1 → f r = g r) → r₀ ∈ l → listTripleLT (l.map f) (l.map g) := by
    intro l; induction l with
    | nil => intro _ _ hm; exact absurd hm List.not_mem_nil
    | cons x xs ih =>
        intro hp ha hm
        rcases List.mem_cons.1 hm with rfl | hxs
        · exact Or.inl hlt_r
        · exact Or.inr ⟨ha x (List.mem_cons_self ..) ((List.pairwise_cons.1 hp).1 r₀ hxs),
            ih (List.pairwise_cons.1 hp).2 (fun r hr hgt => ha r (List.mem_cons_of_mem _ hr) hgt) hxs⟩
  have hpair : (List.finRange k).reverse.Pairwise (fun a b => b.1 < a.1) := by
    rw [List.pairwise_reverse, List.pairwise_iff_getElem]; intro a b _ _ hab; simpa using hab
  exact hgt_idx hpair (fun r _ hgt => heq_above r hgt) (List.mem_reverse.2 (List.mem_finRange r₀))

private theorem take_map_eq {α β : Type*} (f : α → β) :
    ∀ (m : ℕ) (l : List α), (l.map f).take m = (l.take m).map f
  | 0, _ | _ + 1, [] => rfl
  | m + 1, a :: l => congrArg (f a :: ·) (take_map_eq f m l)

private abbrev segOps {k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (opsOf : (y : Fin k) → List (O.Op y)) (z : Fin k) : List (Σ y : Fin k, O.Op y) :=
  (opsOf z).map (fun op => ⟨z, op⟩)

private theorem applyFold_const_of_forall_ne {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (ops : List (Σ y : Fin k, O.Op y)) (x : Fin k) (hne : ∀ p ∈ ops, p.1 ≠ x) (u : Vec c) :
    O.applyFold u ops x = u x := by
  induction ops generalizing u with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨yp, opp⟩; have hne' : yp ≠ x := hne ⟨yp, opp⟩ (List.mem_cons_self ..)
      change O.applyFold (Function.update u yp (O.compStep yp (u yp) opp).1) ps x = u x
      rw [ih (fun q hq => hne q (List.mem_cons_of_mem _ hq)), Function.update_of_ne hne'.symm]

private theorem applyFold_not_mem_seg {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (opsOf : (y : Fin k) → List (O.Op y)) {l : List (Fin k)} {x : Fin k} (hx : x ∉ l) (u : Vec c) (r : ℕ) :
    O.applyFold u ((l.flatMap (segOps opsOf)).take r) x = u x := by
  refine applyFold_const_of_forall_ne O _ x (fun p hp => ?_) u
  obtain ⟨y', hy', hseg⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hp)
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hseg; rintro rfl; exact hx hy'

private theorem applyFold_flatMap_seg {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (opsOf : (y : Fin k) → List (O.Op y)) :
    ∀ (l : List (Fin k)), l.Pairwise (fun a b => a.1 < b.1) → ∀ (u : Vec c) (y : Fin k),
      O.applyFold u (l.flatMap (segOps opsOf)) y = if y ∈ l then O.compFold y (u y) (opsOf y) else u y
  | [], _, u, y => by simp only [List.not_mem_nil, ↓reduceIte]; rfl
  | x :: xs, hl, u, y => by
      have hp := List.pairwise_cons.1 hl
      rw [List.flatMap_cons, O.applyFold_append, segOps, O.applyFold_map_single, applyFold_flatMap_seg O opsOf xs hp.2]
      by_cases hyx : y = x
      · subst hyx; have hnot : y ∉ xs := fun hm => by have := hp.1 y hm; omega
        simp [hnot]
      · simp [hyx]

private theorem applyFold_flatMap_seg_take {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (opsOf : (y : Fin k) → List (O.Op y)) :
    ∀ (l : List (Fin k)), l.Pairwise (fun a b => a.1 < b.1) → ∀ (u : Vec c) {r : ℕ},
      1 ≤ r → r ≤ (l.flatMap (segOps opsOf)).length →
      ∃ (y₀ : Fin k) (t : ℕ), y₀ ∈ l ∧ 1 ≤ t ∧ t ≤ (opsOf y₀).length ∧
        (∀ z : Fin k, z.1 < y₀.1 →
          O.applyFold u ((l.flatMap (segOps opsOf)).take r) z =
            if z ∈ l then O.compFold z (u z) (opsOf z) else u z) ∧
        O.applyFold u ((l.flatMap (segOps opsOf)).take r) y₀ = O.compFold y₀ (u y₀) ((opsOf y₀).take t) ∧
        (∀ z : Fin k, y₀.1 < z.1 → O.applyFold u ((l.flatMap (segOps opsOf)).take r) z = u z)
  | [], _, _, _, _, hr => by simp at hr; omega
  | x :: xs, hl, u, r, hr1, hr => by
      have hp := List.pairwise_cons.1 hl
      rw [List.flatMap_cons, List.length_append] at hr; rw [List.flatMap_cons]
      have hseg_len : (segOps opsOf x).length = (opsOf x).length := List.length_map _
      by_cases hrx : r ≤ (segOps opsOf x).length
      · refine ⟨x, r, List.mem_cons_self .., hr1, hseg_len ▸ hrx, ?_, ?_, ?_⟩
        · intro z hz; have hzx : z ≠ x := fun heq => by subst heq; omega
          have hz_not : z ∉ xs := fun hm => by have := hp.1 z hm; omega
          rw [List.take_append_of_le_length hrx, segOps, take_map_eq, O.applyFold_map_single]; simp [hzx, hz_not]
        · rw [List.take_append_of_le_length hrx, segOps, take_map_eq, O.applyFold_map_single]; simp
        · intro z hz; have hzx : z ≠ x := fun heq => by subst heq; omega
          rw [List.take_append_of_le_length hrx, segOps, take_map_eq, O.applyFold_map_single]
          simp [Function.update_of_ne hzx]
      · have hr_gt : (segOps opsOf x).length < r := Nat.lt_of_not_le hrx
        rw [List.take_append, List.take_of_length_le (le_of_lt hr_gt), O.applyFold_append, segOps,
          O.applyFold_map_single]
        let u' := Function.update u x (O.compFold x (u x) (opsOf x))
        obtain ⟨y₀, t, hy₀_xs, ht1, ht_le, hbelow, hy₀_eq, habove⟩ :=
          applyFold_flatMap_seg_take O opsOf xs hp.2 u' (r := r - (opsOf x).length) (by omega) (by omega)
        refine ⟨y₀, t, List.mem_cons_of_mem _ hy₀_xs, ht1, ht_le, ?_, ?_, ?_⟩
        · intro z hz
          by_cases hzx : z = x
          · subst hzx; have hnot_xs : z ∉ xs := fun hm => by have := hp.1 z hm; omega
            simpa [u', hnot_xs, hseg_len] using applyFold_not_mem_seg O opsOf hnot_xs u' (r - (opsOf z).length)
          · have hmem_iff : z ∈ x :: xs ↔ z ∈ xs := by simp [hzx]
            simpa [hmem_iff, u', Function.update_of_ne hzx, hseg_len] using hbelow z hz
        · have hy₀_ne : y₀ ≠ x := fun heq => by have := hp.1 y₀ hy₀_xs; subst heq; omega
          simpa [u', Function.update_of_ne hy₀_ne, hseg_len] using hy₀_eq
        · intro z hz; have hzx : z ≠ x := fun heq => by have := hp.1 y₀ hy₀_xs; subst heq; omega
          simpa [u', Function.update_of_ne hzx, hseg_len] using habove z hz

/-- Operation list for **Lemma 4**: from `zeroVec`, moves component `j = firstNonzero v` to `v j`,
then moves coordinates `j+1..k-1` sequentially via shortest component paths `reachLen`. -/
noncomputable def lemma4Ops {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (v : Vec c) : List (Σ y : Fin k, O.Op y) :=
  ((List.finRange k).filter (fun y => firstNonzero v ≤ y.1)).flatMap
    (segOps (fun y => Classical.choose (exists_ops_of_minDist O hfr y ⟨0, O.c_pos y⟩ (v y))))

/-- `lemma4Ops` moves `zeroVec O.c_pos` to `v` and every intermediate `VSet` state is `≥_γ v`. -/
theorem lemma4Ops_spec {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) {v : Vec c} (hv : v ∈ VSet k c) :
    O.applyFold (zeroVec O.c_pos) (lemma4Ops O hfr v) = v ∧
    ∀ r ≤ (lemma4Ops O hfr v).length,
      let w := O.applyFold (zeroVec O.c_pos) ((lemma4Ops O hfr v).take r)
      w = v ∨ w ∉ VSet k c ∨ gammaLT O hfr v w := by
  have hj_lt : firstNonzero v < k := firstNonzero_lt_of_mem_VSet hv
  let jFin : Fin k := ⟨firstNonzero v, hj_lt⟩
  have hj_nz : (v jFin).val ≠ 0 := ne_zero_at_firstNonzero hj_lt
  obtain ⟨y₁, y₂, hne, hy₁, hy₂⟩ := (Finset.mem_filter.1 hv).2
  have hex_gt : ∃ y : Fin k, firstNonzero v < y.1 ∧ (v y).val ≠ 0 := by
    by_cases h₁ : y₁ = jFin
    · exact ⟨y₂, lt_of_le_of_ne (firstNonzero_le_of_ne_zero hy₂) fun h => hne (h₁.trans (Fin.ext h)), hy₂⟩
    · exact ⟨y₁, lt_of_le_of_ne (firstNonzero_le_of_ne_zero hy₁) fun h => h₁ (Fin.ext h.symm), hy₁⟩
  let S : Finset (Fin k) := Finset.univ.filter (fun y => firstNonzero v < y.1 ∧ (v y).val ≠ 0)
  have hSne : S.Nonempty := let ⟨y, h1, h2⟩ := hex_gt; ⟨y, by simp [S, h1, h2]⟩
  let r_last_fin : Fin k := S.max' hSne
  have hmx := Finset.mem_filter.1 (Finset.max'_mem S hSne)
  have hr_gt : firstNonzero v < r_last_fin.1 := hmx.2.1
  have hr_nz : (v r_last_fin).val ≠ 0 := hmx.2.2
  have hr_above : ∀ y : Fin k, r_last_fin.1 < y.1 → (v y).val = 0 := fun y hy => by
    by_contra hnz
    have hle := Finset.le_max' S y (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_trans hr_gt hy, hnz⟩)
    change y.1 ≤ r_last_fin.1 at hle; omega
  let opsOf : (y : Fin k) → List (O.Op y) := fun y =>
    Classical.choose (exists_ops_of_minDist O hfr y ⟨0, O.c_pos y⟩ (v y))
  have hops_len : ∀ y : Fin k, (opsOf y).length = reachLen O hfr y (v y) :=
    fun y => (Classical.choose_spec (exists_ops_of_minDist O hfr y ⟨0, O.c_pos y⟩ (v y))).1
  have hops_fold : ∀ y : Fin k, O.compFold y ⟨0, O.c_pos y⟩ (opsOf y) = v y :=
    fun y => (Classical.choose_spec (exists_ops_of_minDist O hfr y ⟨0, O.c_pos y⟩ (v y))).2
  let ys : List (Fin k) := (List.finRange k).filter (fun y => firstNonzero v ≤ y.1)
  have hys_pair : ys.Pairwise (fun a b => a.1 < b.1) :=
    (List.pairwise_iff_getElem.2 fun a b _ _ hab => by simp [hab]).filter _
  have hys_mem : ∀ z : Fin k, z ∈ ys ↔ firstNonzero v ≤ z.1 := fun z => by simp [ys]
  have hfinal : O.applyFold (zeroVec O.c_pos) (lemma4Ops O hfr v) = v := by
    funext y
    change O.applyFold (zeroVec O.c_pos) (ys.flatMap (segOps opsOf)) y = v y
    rw [applyFold_flatMap_seg O opsOf ys hys_pair]
    by_cases hy : y ∈ ys
    · simpa [hy, zeroVec] using hops_fold y
    · simp only [hy, ↓reduceIte]
      exact Fin.ext (zero_of_lt_firstNonzero (Nat.lt_of_not_le fun h => hy ((hys_mem y).2 h))).symm
  refine ⟨hfinal, fun r hr => ?_⟩
  by_cases hr0 : r = 0
  · subst hr0; right; left; change zeroVec O.c_pos ∉ VSet k c; simp [VSet, zeroVec]
  obtain ⟨y₀, t, hy₀_ys, ht1, ht_le, hbelow, hy₀_eq, habove⟩ :=
    applyFold_flatMap_seg_take O opsOf ys hys_pair (zeroVec O.c_pos) (Nat.pos_of_ne_zero hr0) hr
  set w := O.applyFold (zeroVec O.c_pos) ((lemma4Ops O hfr v).take r)
  have hy₀_ge : firstNonzero v ≤ y₀.1 := (hys_mem y₀).1 hy₀_ys
  have hy₀_le_r : y₀.1 ≤ r_last_fin.1 := by
    by_contra hgt
    have hv0 : v y₀ = ⟨0, O.c_pos y₀⟩ := Fin.ext (hr_above y₀ (Nat.lt_of_not_le hgt))
    have hlen0 : (opsOf y₀).length = 0 := by rw [hops_len, hv0, reachLen, minDist_eq_zero_iff]
    omega
  by_cases hwin : w ∈ VSet k c
  · have hbelow' : ∀ z : Fin k, z.1 < y₀.1 →
        w z = if z ∈ ys then O.compFold z (zeroVec O.c_pos z) (opsOf z) else zeroVec O.c_pos z := hbelow
    have hy₀_eq' : w y₀ = O.compFold y₀ (zeroVec O.c_pos y₀) ((opsOf y₀).take t) := hy₀_eq
    have habove' : ∀ z : Fin k, y₀.1 < z.1 → w z = zeroVec O.c_pos z := habove
    by_cases hdone : y₀ = r_last_fin ∧ t = (opsOf r_last_fin).length
    · rcases hdone with ⟨hy₀_r, ht_end⟩; subst hy₀_r; left; funext z
      rcases lt_trichotomy z.1 r_last_fin.1 with hz_lt | hz_eq | hz_gt
      · have hz_eq' := hbelow' z hz_lt
        by_cases hzs : z ∈ ys
        · simpa [hzs, zeroVec, hops_fold z] using hz_eq'
        · simp only [hzs, ↓reduceIte, zeroVec] at hz_eq'
          exact hz_eq'.trans (Fin.ext (zero_of_lt_firstNonzero
            (Nat.lt_of_not_le fun h => hzs ((hys_mem z).2 h))).symm)
      · have hzr : z = r_last_fin := Fin.ext hz_eq
        subst hzr; simpa [hy₀_eq', zeroVec, ht_end] using hops_fold r_last_fin
      · exact (habove' z hz_gt).trans (Fin.ext (hr_above z hz_gt).symm)
    · right; right
      have hy₀_gt_fn : firstNonzero v < y₀.1 := by
        rcases eq_or_lt_of_le hy₀_ge with heq_fn | hgt_fn
        · exfalso; have hyj : y₀ = jFin := Fin.ext heq_fn.symm; subst hyj
          have hw_above : ∀ z : Fin k, z ≠ jFin → (w z).val = 0 := fun z hzne => by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hzne) with hz_lt | hz_gt
            · have hnot : z ∉ ys := fun h => by have := (hys_mem z).1 h; omega
              simpa [hnot, zeroVec] using congrArg Fin.val (hbelow' z hz_lt)
            · simpa [zeroVec] using congrArg Fin.val (habove' z hz_gt)
          obtain ⟨a, b, hab, ha, hb⟩ := (Finset.mem_filter.1 hwin).2
          by_cases haj : a = jFin
          · subst haj; exact hb (hw_above b hab.symm)
          · exact ha (hw_above a haj)
        · exact hgt_fn
      have hw_fn : firstNonzero w = firstNonzero v := by
        have hwa : w jFin = v jFin := by
          simpa [(hys_mem jFin).2 le_rfl, zeroVec, hops_fold jFin] using hbelow' jFin hy₀_gt_fn
        have hle := firstNonzero_le_of_ne_zero (by rw [hwa]; exact hj_nz : (w jFin).val ≠ 0)
        have hge : firstNonzero v ≤ firstNonzero w := by
          have hw_lt := firstNonzero_lt_of_mem_VSet hwin
          by_contra hlt; have hlt' : firstNonzero w < firstNonzero v := Nat.lt_of_not_le hlt
          let wfFin : Fin k := ⟨firstNonzero w, hw_lt⟩
          have hwf_val : wfFin.1 = firstNonzero w := rfl
          have hnot : wfFin ∉ ys := fun h => by have := (hys_mem wfFin).1 h; omega
          have h0 := hbelow' wfFin (lt_trans hlt' hy₀_gt_fn)
          simp only [hnot, ↓reduceIte, zeroVec] at h0
          exact absurd (congrArg Fin.val h0) (ne_zero_at_firstNonzero hw_lt)
        exact le_antisymm hle hge
      right; refine ⟨hw_fn.symm, Or.inl ?_⟩
      apply listTripleLT_of_reverse_index (r₀ := r_last_fin)
      · have hrl_lt : reachLen O hfr r_last_fin (w r_last_fin) <
            reachLen O hfr r_last_fin (v r_last_fin) := by
          rcases eq_or_lt_of_le hy₀_le_r with heq_r | hlt_r
          · have hyr : y₀ = r_last_fin := Fin.ext heq_r; subst hyr
            have ht_lt : t < (opsOf r_last_fin).length := lt_of_le_of_ne ht_le (fun ht => hdone ⟨rfl, ht⟩)
            have hwy : w r_last_fin = O.compFold r_last_fin ⟨0, O.c_pos r_last_fin⟩ ((opsOf r_last_fin).take t) := by
              simpa [zeroVec] using hy₀_eq'
            rw [hwy]; exact reachLen_take_lt O hfr (hops_len r_last_fin) ht_lt
          · have hw0 : w r_last_fin = ⟨0, O.c_pos r_last_fin⟩ := by simpa [zeroVec] using habove' r_last_fin hlt_r
            have hrl_w : reachLen O hfr r_last_fin (w r_last_fin) = 0 := by rw [hw0, reachLen, minDist_eq_zero_iff]
            have hrl_v : 1 ≤ reachLen O hfr r_last_fin (v r_last_fin) := by
              by_contra hlt0
              have h0 : reachLen O hfr r_last_fin (v r_last_fin) = 0 := by omega
              rw [reachLen, minDist_eq_zero_iff] at h0; exact hr_nz (congrArg Fin.val h0).symm
            omega
        simp only [hw_fn, hr_gt, ↓reduceIte, tripleLT]; left; omega
      · intro z hz_gt
        have hv0 := hr_above z hz_gt
        have hw0 : (w z).val = 0 := by
          simpa [zeroVec] using congrArg Fin.val (habove' z (lt_of_le_of_lt hy₀_le_r hz_gt))
        have hrw : w z = v z := Fin.ext (hw0.trans hv0.symm)
        simp only [hw_fn, lt_trans hr_gt hz_gt, ↓reduceIte, hrw]
  · right; left; exact hwin

/-- Operation list for **Lemma 5**: resets vector `v` coordinate-by-coordinate (`0, 1, ..., k-1`)
to `zeroVec` along shortest `resetLen` paths. -/
noncomputable def lemma5Ops {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (v : Vec c) : List (Σ y : Fin k, O.Op y) :=
  (List.finRange k).flatMap
    (segOps (fun y => Classical.choose (exists_ops_of_minDist O hfr y (v y) ⟨0, O.c_pos y⟩)))

/-- `lemma5Ops` resets `v` to `zeroVec O.c_pos` and every non-empty prefix lands outside `VSet`
or `(v ∈ VSet ∧ gammaLT O hfr v w)`. -/
theorem lemma5Ops_spec {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (v : Vec c) :
    O.applyFold v (lemma5Ops O hfr v) = zeroVec O.c_pos ∧
    ∀ r, 1 ≤ r → r ≤ (lemma5Ops O hfr v).length →
      let w := O.applyFold v ((lemma5Ops O hfr v).take r)
      w ∉ VSet k c ∨ (v ∈ VSet k c ∧ gammaLT O hfr v w) := by
  let opsOf : (y : Fin k) → List (O.Op y) := fun y =>
    Classical.choose (exists_ops_of_minDist O hfr y (v y) ⟨0, O.c_pos y⟩)
  have hops_len : ∀ y : Fin k, (opsOf y).length = resetLen O hfr y (v y) :=
    fun y => (Classical.choose_spec (exists_ops_of_minDist O hfr y (v y) ⟨0, O.c_pos y⟩)).1
  have hops_fold : ∀ y : Fin k, O.compFold y (v y) (opsOf y) = ⟨0, O.c_pos y⟩ :=
    fun y => (Classical.choose_spec (exists_ops_of_minDist O hfr y (v y) ⟨0, O.c_pos y⟩)).2
  have hfin_pair : (List.finRange k).Pairwise (fun a b => a.1 < b.1) :=
    List.pairwise_iff_getElem.2 fun a b _ _ hab => by simpa using hab
  have hfinal : O.applyFold v (lemma5Ops O hfr v) = zeroVec O.c_pos := by
    funext y; change O.applyFold v ((List.finRange k).flatMap (segOps opsOf)) y = zeroVec O.c_pos y
    rw [applyFold_flatMap_seg O opsOf (List.finRange k) hfin_pair]; simpa [zeroVec] using hops_fold y
  refine ⟨hfinal, fun r hr1 hr_le => ?_⟩
  obtain ⟨y₀, t, _, ht1, ht_le, hbelow, hy₀_eq, habove⟩ :=
    applyFold_flatMap_seg_take O opsOf (List.finRange k) hfin_pair v hr1 hr_le
  set w := O.applyFold v ((lemma5Ops O hfr v).take r)
  have hbelow' : ∀ z : Fin k, z.1 < y₀.1 →
      w z = if z ∈ List.finRange k then O.compFold z (v z) (opsOf z) else v z := hbelow
  have hy₀_eq' : w y₀ = O.compFold y₀ (v y₀) ((opsOf y₀).take t) := hy₀_eq
  have habove' : ∀ z : Fin k, y₀.1 < z.1 → w z = v z := habove
  have hw_below0 : ∀ z : Fin k, z.1 < y₀.1 → (w z).val = 0 := fun z hz =>
    congrArg Fin.val ((hbelow' z hz).trans (by simpa using hops_fold z))
  by_cases hvin : v ∈ VSet k c
  · by_cases hwin : w ∈ VSet k c
    · right; refine ⟨hvin, ?_⟩
      have hj_lt := firstNonzero_lt_of_mem_VSet hvin; let jFin : Fin k := ⟨firstNonzero v, hj_lt⟩
      have hy₀_ge : firstNonzero v ≤ y₀.1 := by
        by_contra hlt
        have hv0' : v y₀ = ⟨0, O.c_pos y₀⟩ := Fin.ext (zero_of_lt_firstNonzero (Nat.lt_of_not_le hlt))
        have hlen0 : (opsOf y₀).length = 0 := by rw [hops_len, hv0', resetLen, minDist_eq_zero_iff]
        omega
      rcases eq_or_lt_of_le hy₀_ge with heqj | hgtj
      · have hyj : y₀ = jFin := Fin.ext heqj.symm; subst hyj
        by_cases hwj0 : (w jFin).val = 0
        · refine Or.inl ?_; have hw_lt := firstNonzero_lt_of_mem_VSet hwin; by_contra hle
          change ¬(firstNonzero v < firstNonzero w) at hle
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with heq | hlt
          · have h0 : (w ⟨firstNonzero w, hw_lt⟩).val = 0 := by
              rw [show (⟨firstNonzero w, hw_lt⟩ : Fin k) = jFin from Fin.ext heq]; exact hwj0
            exact absurd h0 (ne_zero_at_firstNonzero hw_lt)
          · exact absurd (hw_below0 ⟨firstNonzero w, hw_lt⟩ hlt) (ne_zero_at_firstNonzero hw_lt)
        · have hw_fn : firstNonzero w = firstNonzero v := by
            have hw_lt := firstNonzero_lt_of_mem_VSet hwin
            refine le_antisymm (firstNonzero_le_of_ne_zero hwj0) (by
              by_contra hlt
              exact absurd (hw_below0 ⟨firstNonzero w, hw_lt⟩ (Nat.lt_of_not_le hlt)) (ne_zero_at_firstNonzero hw_lt))
          right; refine ⟨hw_fn.symm, Or.inr
            ⟨tailKeyList_eq_of_eq_above O hfr hw_fn.symm (fun z hz => (habove' z hz).symm), ?_⟩⟩
          have hrl : resetLen O hfr jFin (w jFin) < resetLen O hfr jFin (v jFin) := by
            rw [hy₀_eq']; exact resetLen_take_lt O hfr (hops_len jFin) (hops_fold jFin) ht1 ht_le
          have hkw : firstNonzero w < k := hw_fn ▸ hj_lt
          change tripleLT (headKeyTriple O hfr v) (headKeyTriple O hfr w)
          unfold tripleLT headKeyTriple; simp only [hj_lt, hkw, ↓reduceDIte]; left
          rw [show (⟨firstNonzero w, hkw⟩ : Fin k) = jFin from Fin.ext hw_fn]; dsimp only [jFin] at hrl ⊢; omega
      · refine Or.inl ?_; have hw_lt := firstNonzero_lt_of_mem_VSet hwin; by_contra hle
        exact absurd (hw_below0 ⟨firstNonzero w, hw_lt⟩ (lt_of_le_of_lt (Nat.le_of_not_lt hle) hgtj))
          (ne_zero_at_firstNonzero hw_lt)
    · exact Or.inl hwin
  · left; intro hwin
    have hw_imp : ∀ z : Fin k, (w z).val ≠ 0 → (v z).val ≠ 0 := fun z hwz hvz0 => by
      rcases lt_trichotomy z.1 y₀.1 with hz_lt | hz_eq | hz_gt
      · exact hwz (hw_below0 z hz_lt)
      · have hzy : z = y₀ := Fin.ext hz_eq; subst hzy
        have hlen0 : (opsOf z).length = 0 := by
          rw [hops_len, show v z = ⟨0, O.c_pos z⟩ from Fin.ext hvz0, resetLen, minDist_eq_zero_iff]
        omega
      · exact hwz (by rw [habove' z hz_gt]; exact hvz0)
    obtain ⟨y₁, y₂, hne, hy₁, hy₂⟩ := (Finset.mem_filter.1 hwin).2
    exact hvin (Finset.mem_filter.2 ⟨Finset.mem_univ _, y₁, y₂, hne, hw_imp y₁ hy₁, hw_imp y₂ hy₂⟩)

private theorem applyHistory_eq_nil_of_started_false {n k : ℕ} {c : Fin k → ℕ}
    {O : ScannableSpec k c} {I : SharedMemImpl n O} (ts : List (StepOutcome I))
    (hts : ∀ o ∈ ts, o.started = false) : applyHistory ts = [] := by
  induction ts with
  | nil => rfl
  | cons o rest ih =>
      have ho := hts o (List.mem_cons_self ..)
      have hrest := ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))
      rcases o with ⟨proc, op, started, finished, baseIdx, prim, baseResp⟩
      dsimp only at ho; subst ho; simpa [applyHistory] using hrest

private theorem index_ge_of_not_mem_VList_take {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) {j : ℕ} {v : Vec c}
    (hv_in : v ∈ VSet k c) (hv_not : v ∉ ((VList O hfr).take j).toFinset) :
    ∃ (i : ℕ) (hi : i < (VList O hfr).length), (VList O hfr)[i]'hi = v ∧ j ≤ i := by
  obtain ⟨i, hi, hv_get⟩ := List.mem_iff_getElem.1 ((mem_VList_iff O hfr v).2 hv_in)
  refine ⟨i, hi, hv_get, ?_⟩
  by_contra hlt
  apply hv_not; rw [List.mem_toFinset]
  exact List.mem_iff_getElem.2 ⟨i, by simp [List.length_take]; omega, by simpa [List.getElem_take] using hv_get⟩

/-- Every `p₀`-idle reachable configuration executes any sequence of `Apply` operations under `p₀`
solo while every intermediate trace prefix realizes a prefix of `ops`. -/
theorem exists_p0_apply_list {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC : Config I} (hn : 0 < n)
    (hof : ObstructionFree I initC) (happ : SupportsAllApply I ⟨0, hn⟩) :
    ∀ (ops : List (Σ y : Fin k, O.Op y)) (C : Config I),
      Reachable I initC C → C.procState ⟨0, hn⟩ = none →
      ∃ (α : List (SchedAction (n := n) O)) (tr : List (StepOutcome I)) (C' : Config I),
        runExec I C α = some (tr, C') ∧ IsOnlyOn O (fun p => p.val = 0) α ∧
        C'.procState ⟨0, hn⟩ = none ∧ applyHistory tr = ops ∧
        (∀ m ≤ tr.length, ∃ r ≤ ops.length, applyHistory (tr.take m) = ops.take r) := by
  intro ops; induction ops with
  | nil =>
      intro C _ hidle
      refine ⟨[], [], C, rfl, fun _ h => False.elim (List.not_mem_nil h), hidle, rfl, fun m hm => ?_⟩
      simp only [List.length_nil] at hm
      have hm0 : m = 0 := by omega
      subst hm0; exact ⟨0, le_rfl, rfl⟩
  | cons op₀ rest ih =>
      intro C hreach hidle
      let p₀ : Fin n := ⟨0, hn⟩
      let act₀ : SchedAction (n := n) O := ⟨p₀, some (.inl op₀)⟩
      have hall : I.allowedOp p₀ (.inl op₀) := happ op₀.1 op₀.2
      have hs : ∃ out C₁, stepExec I C act₀ = some (out, C₁) ∧ out.started = true ∧ out.op = .inl op₀ := by
        unfold stepExec; rw [hidle]; dsimp only [act₀]; simp only [hall, ↓reduceDIte, stepFromActive]
        refine ⟨_, _, rfl, ?_, ?_⟩ <;> (split <;> rfl)
      rcases hs with ⟨out₀, C₁, hs₀, hst₀, hop₀⟩
      have hreach₁ : Reachable I initC C₁ :=
        let ⟨γ, trγ, hγ⟩ := hreach; ⟨γ ++ [act₀], trγ ++ [out₀], by simp [runExec_append, hγ, runExec, hs₀]⟩
      have hcomp₀ : ∃ (β₀ : List (SchedAction (n := n) O)) (tr₀ : List (StepOutcome I)) (C₂ : Config I),
          runExec I C₁ β₀ = some (tr₀, C₂) ∧ IsOnlyOn O (fun p => p.val = 0) β₀ ∧
          (∀ out ∈ tr₀, out.started = false) ∧ C₂.procState p₀ = none := by
        by_cases hnone : C₁.procState p₀ = none
        · exact ⟨[], [], C₁, rfl, fun _ h => False.elim (List.not_mem_nil h),
            fun _ h => False.elim (List.not_mem_nil h), hnone⟩
        · have hsome : (C₁.procState p₀).isSome = true := by
            cases hps : C₁.procState p₀ with | none => exact absurd hps hnone | some _ => rfl
          obtain ⟨β, trβ, C₂, hβ, honlyβ, hstβ, hidleβ, _⟩ := hof C₁ p₀ hreach₁ hsome
          exact ⟨β, trβ, C₂, hβ, fun a ha => by rw [honlyβ a ha], hstβ, hidleβ⟩
      rcases hcomp₀ with ⟨β₀, tr₀, C₂, hβ₀, honlyβ₀, hstβ₀, hidle₂⟩
      have hreach₂ : Reachable I initC C₂ :=
        let ⟨γ₁, trγ₁, hγ₁⟩ := hreach₁; ⟨γ₁ ++ β₀, trγ₁ ++ tr₀, by simp [runExec_append, hγ₁, hβ₀]⟩
      obtain ⟨α', tr', C', hα', honly', hidle', happ', hpref'⟩ := ih C₂ hreach₂ hidle₂
      have happ₀_step : applyHistory [out₀] = [op₀] := by
        rcases out₀ with ⟨_, _, _, _, _, _, _⟩; dsimp only at hst₀ hop₀; subst hst₀ hop₀; rfl
      have happ₀_tail : applyHistory tr₀ = [] := applyHistory_eq_nil_of_started_false tr₀ hstβ₀
      refine ⟨act₀ :: (β₀ ++ α'), (out₀ :: tr₀) ++ tr', C',
        by rw [← List.singleton_append, runExec_append]; simp [runExec, hs₀, runExec_append, hβ₀, hα'],
        fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ rfl) fun h =>
          (List.mem_append.1 h).elim (honlyβ₀ a) (honly' a),
        hidle',
        by change applyHistory (([out₀] ++ tr₀) ++ tr') = op₀ :: rest
           rw [applyHistory_append, applyHistory_append, happ₀_step, happ₀_tail, List.append_nil, happ']; rfl,
        fun m hm => ?_⟩
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨0, Nat.zero_le _, rfl⟩
      · by_cases hm_le : m ≤ (out₀ :: tr₀).length
        · refine ⟨1, by simp, ?_⟩
          have htake : ((out₀ :: tr₀) ++ tr').take m = out₀ :: tr₀.take (m - 1) := by
            rw [List.take_append_of_le_length hm_le]; cases m with | zero => omega | succ _ => rfl
          rw [htake]; change applyHistory ([out₀] ++ tr₀.take (m - 1)) = [op₀]
          rw [applyHistory_append, happ₀_step,
            applyHistory_eq_nil_of_started_false _ fun o ho => hstβ₀ o (List.mem_of_mem_take ho), List.append_nil]
        · have hm_gt : (out₀ :: tr₀).length < m := Nat.lt_of_not_le hm_le
          rw [List.length_append] at hm
          obtain ⟨r', _, htake'⟩ := hpref' (m - (out₀ :: tr₀).length) (by omega)
          refine ⟨r' + 1, by simp; omega, ?_⟩
          rw [List.take_append, List.take_of_length_le (le_of_lt hm_gt), applyHistory_append]
          change applyHistory ([out₀] ++ tr₀) ++ applyHistory (tr'.take (m - (out₀ :: tr₀).length)) =
            (op₀ :: rest).take (r' + 1)
          rw [applyHistory_append, happ₀_step, happ₀_tail, List.append_nil, htake']; simp

/-- Helper turning a prefix-safe `ops` list into a `WAbsent` `p₀`-only execution. -/
theorem wabsent_of_p0_apply_list {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC Cγ : Config I} {v₀ : Vec c}
    {γ : List (SchedAction (n := n) O)} {trγ : List (StepOutcome I)}
    (hn : 0 < n) (hof : ObstructionFree I initC) (happ : SupportsAllApply I ⟨0, hn⟩)
    (hγ : runExec I initC γ = some (trγ, Cγ)) (hidle : ∀ i : Fin n, i.val = 0 → Cγ.procState i = none)
    {W : Finset (Vec c)} (ops : List (Σ y : Fin k, O.Op y))
    (hinit : objValOfTrace v₀ trγ ∉ W)
    (hstep : ∀ r, 1 ≤ r → r ≤ ops.length → O.applyFold (objValOfTrace v₀ trγ) (ops.take r) ∉ W) :
    ∃ (α : List (SchedAction (n := n) O)) (tr : List (StepOutcome I)) (C' : Config I),
      runExec I Cγ α = some (tr, C') ∧ IsOnlyOn O (fun p => p.val = 0) α ∧
      (∀ i : Fin n, i.val = 0 → C'.procState i = none) ∧
      applyHistory tr = ops ∧ WAbsent I initC v₀ γ α W := by
  obtain ⟨α, tr, C', hα, honly, hidle', happ_tr, hpref⟩ :=
    exists_p0_apply_list hn hof happ ops Cγ ⟨γ, trγ, hγ⟩ (hidle ⟨0, hn⟩ rfl)
  refine ⟨α, tr, C', hα, honly, fun i hi => by rw [show i = ⟨0, hn⟩ from Fin.ext hi]; exact hidle',
    happ_tr, trγ, Cγ, tr, C', hγ, hidle, hα, fun α' tr' C'' hα' _ hst' _ m _ tr_m C_m htake _ => ?_⟩
  obtain ⟨C_m', htake_full⟩ := runExec_take (show runExec I Cγ (α ++ α') = some (tr ++ tr', C'')
    by simp [runExec_append, hα, hα']) m
  have h1 := htake.symm.trans htake_full; simp only [Option.some.injEq, Prod.mk.injEq] at h1
  have happ_eq : applyHistory tr_m = applyHistory (tr.take (min m tr.length)) := by
    rw [h1.1]; by_cases hm_le : m ≤ tr.length
    · rw [Nat.min_eq_left hm_le, List.take_append_of_le_length hm_le]
    · have hm_gt : tr.length < m := Nat.lt_of_not_le hm_le
      rw [Nat.min_eq_right (le_of_lt hm_gt), List.take_of_length_le le_rfl, List.take_append,
        List.take_of_length_le (le_of_lt hm_gt), applyHistory_append,
        applyHistory_eq_nil_of_started_false _ fun o ho => hst' o (List.mem_of_mem_take ho), List.append_nil]
  obtain ⟨r, hr_le, hr_eq⟩ := hpref (min m tr.length) (Nat.min_le_right _ _)
  rw [show objValOfTrace v₀ (trγ ++ tr_m) = O.applyFold (objValOfTrace v₀ trγ) (ops.take r) by
    simp only [objValOfTrace, applyHistory_append, O.applyFold_append, happ_eq, hr_eq]]
  by_cases hr0 : r = 0
  · subst hr0; exact hinit
  · exact hstep r (Nat.pos_of_ne_zero hr0) hr_le

/-- Concatenation of two `p₀`-only `W`-absent executions preserves `WAbsent`. -/
theorem WAbsent_concat {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC Cγ C₁ C₂ : Config I} {v₀ : Vec c}
    {γ α₁ α₂ : List (SchedAction (n := n) O)}
    {trγ tr₁ tr₂ : List (StepOutcome I)} {W : Finset (Vec c)}
    (hγ : runExec I initC γ = some (trγ, Cγ)) (hα₁ : runExec I Cγ α₁ = some (tr₁, C₁))
    (hα₂ : runExec I C₁ α₂ = some (tr₂, C₂)) (hidleγ : ∀ i : Fin n, i.val = 0 → Cγ.procState i = none)
    (_hidle₂ : ∀ i : Fin n, i.val = 0 → C₂.procState i = none)
    (wa₁ : WAbsent I initC v₀ γ α₁ W) (wa₂ : WAbsent I initC v₀ (γ ++ α₁) α₂ W) :
    WAbsent I initC v₀ γ (α₁ ++ α₂) W := by
  have hrun₁₂ : runExec I Cγ (α₁ ++ α₂) = some (tr₁ ++ tr₂, C₂) := by simp [runExec_append, hα₁, hα₂]
  have hrun_g₁ : runExec I initC (γ ++ α₁) = some (trγ ++ tr₁, C₁) := by simp [runExec_append, hγ, hα₁]
  rcases wa₁ with ⟨trγ₁, Cγ₁, tr₁', C₁', hγ₁, _, hα₁', hwa₁⟩
  have hdet₁ := hγ.symm.trans hγ₁; simp only [Option.some.injEq, Prod.mk.injEq] at hdet₁; rcases hdet₁ with ⟨rfl, rfl⟩
  have hdet₁' := hα₁.symm.trans hα₁'
  simp only [Option.some.injEq, Prod.mk.injEq] at hdet₁'; rcases hdet₁' with ⟨rfl, rfl⟩
  rcases wa₂ with ⟨trγ₂, Cγ₂, tr₂', C₂', hγ₂, hidle₂g, hα₂', hwa₂⟩
  have hdet₂ := hrun_g₁.symm.trans hγ₂
  simp only [Option.some.injEq, Prod.mk.injEq] at hdet₂; rcases hdet₂ with ⟨hγ₂_eq, rfl⟩
  have hdet₂' := hα₂.symm.trans hα₂'
  simp only [Option.some.injEq, Prod.mk.injEq] at hdet₂'; rcases hdet₂' with ⟨rfl, rfl⟩
  refine ⟨trγ, Cγ, tr₁ ++ tr₂, C₂, hγ, hidleγ, hrun₁₂,
    fun α' tr' C'' hα' honly' hst' hidle'' m hm tr_m C_m htake hpos => ?_⟩
  by_cases hm₁ : m ≤ α₁.length
  · rw [List.append_assoc, List.take_append_of_le_length hm₁] at htake
    exact hwa₁ [] [] C₁ rfl (fun _ hm => False.elim (List.not_mem_nil hm))
      (fun _ hm => False.elim (List.not_mem_nil hm)) hidle₂g m (by simpa [runExec_length hα₁] using hm₁)
      tr_m C_m (by simpa using htake) hpos
  · have hm_gt : α₁.length < m := Nat.lt_of_not_le hm₁
    have hrem_le : m - α₁.length ≤ (tr₂ ++ tr').length := by
      rw [List.length_append, List.length_append, runExec_length hα₁, runExec_length hα₂, runExec_length hα'] at hm
      rw [List.length_append, runExec_length hα₂, runExec_length hα']; omega
    rw [List.append_assoc, List.take_append, List.take_of_length_le (le_of_lt hm_gt),
      runExec_append, hα₁] at htake; dsimp only at htake
    cases hr : runExec I C₁ ((α₂ ++ α').take (m - α₁.length)) with
    | none => rw [hr] at htake; simp at htake
    | some p =>
        rcases p with ⟨tr_r, C_r⟩; rw [hr] at htake
        simp only [Option.some.injEq, Prod.mk.injEq] at htake; rcases htake with ⟨rfl, rfl⟩
        have hwa := hwa₂ α' tr' C'' hα' honly' hst' hidle'' (m - α₁.length) hrem_le tr_r C_r hr hpos
        rwa [← hγ₂_eq, List.append_assoc] at hwa

/-- **Lemma 4 (Ovens 2022):** From a `p₀`-idle configuration at `zeroVec`, `p₀` reaches any
`v ∈ VSet` with `VList[j] ≤_γ v` via a `((VList.take j).toFinset)`-absent execution. -/
theorem lemma4_reach {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable)
    {I : SharedMemImpl n O} {initC Cγ : Config I}
    {γ : List (SchedAction (n := n) O)} {trγ : List (StepOutcome I)}
    (hn : 0 < n) (hof : ObstructionFree I initC) (happ : SupportsAllApply I ⟨0, hn⟩)
    (hγ : runExec I initC γ = some (trγ, Cγ)) (hidle : ∀ i : Fin n, i.val = 0 → Cγ.procState i = none)
    (hzero : objValOfTrace (zeroVec O.c_pos) trγ = zeroVec O.c_pos)
    {j : ℕ} (hj : j < (VList O hfr).length)
    {v : Vec c} (hv : v ∈ VSet k c) (hge : gammaLE O hfr ((VList O hfr)[j]) v) :
    ∃ (α : List (SchedAction (n := n) O)) (tr : List (StepOutcome I)) (C' : Config I),
      runExec I Cγ α = some (tr, C') ∧ IsOnlyOn O (fun p => p.val = 0) α ∧
      (∀ i : Fin n, i.val = 0 → C'.procState i = none) ∧
      objValOfTrace (zeroVec O.c_pos) (trγ ++ tr) = v ∧
      WAbsent I initC (zeroVec O.c_pos) γ α ((VList O hfr).take j).toFinset := by
  let W : Finset (Vec c) := ((VList O hfr).take j).toFinset
  have hsub_V : ∀ w ∈ W, w ∈ VSet k c := fun w hw =>
    (mem_VList_iff O hfr w).1 (List.mem_of_mem_take ((List.mem_toFinset).1 hw))
  have hinit : objValOfTrace (zeroVec O.c_pos) trγ ∉ W := by
    rw [hzero]; intro hw; have := hsub_V _ hw; simp [VSet, zeroVec] at this
  have hstep : ∀ r, 1 ≤ r → r ≤ (lemma4Ops O hfr v).length →
      O.applyFold (objValOfTrace (zeroVec O.c_pos) trγ) ((lemma4Ops O hfr v).take r) ∉ W := by
    intro r _ hr hw; rw [hzero] at hw
    rcases (lemma4Ops_spec O hfr hv).2 r hr with heq | hnout | hlt
    · rw [heq, List.mem_toFinset] at hw; exact not_mem_VList_take_of_gammaLE O hfr hj hge hw
    · exact hnout (hsub_V _ hw)
    · rw [List.mem_toFinset] at hw
      have hlt_j : gammaLT O hfr ((VList O hfr)[j])
          (O.applyFold (zeroVec O.c_pos) ((lemma4Ops O hfr v).take r)) := by
        rcases hge with heq | hlt'
        · rw [heq]; exact hlt
        · exact gammaLT_trans O hfr hlt' hlt
      exact not_mem_VList_take_of_gammaLE O hfr hj (Or.inr hlt_j) hw
  obtain ⟨α, tr, C', hα, honly, hidle', happ_tr, hwa⟩ :=
    wabsent_of_p0_apply_list hn hof happ hγ hidle (lemma4Ops O hfr v) hinit hstep
  refine ⟨α, tr, C', hα, honly, hidle', ?_, hwa⟩
  simp only [objValOfTrace, applyHistory_append, O.applyFold_append]
  change O.applyFold (objValOfTrace (zeroVec O.c_pos) trγ) (applyHistory tr) = v
  rw [hzero, happ_tr, (lemma4Ops_spec O hfr hv).1]

/-- **Lemma 5 (Ovens 2022):** From a `p₀`-idle configuration whose value `v ∉ (VList.take j).toFinset`,
`p₀` resets the object to `zeroVec` via a `((VList.take j).toFinset)`-absent execution. -/
theorem lemma5_reset {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable)
    {I : SharedMemImpl n O} {initC Cγ : Config I}
    {γ : List (SchedAction (n := n) O)} {trγ : List (StepOutcome I)}
    (hn : 0 < n) (hof : ObstructionFree I initC) (happ : SupportsAllApply I ⟨0, hn⟩)
    (hγ : runExec I initC γ = some (trγ, Cγ)) (hidle : ∀ i : Fin n, i.val = 0 → Cγ.procState i = none)
    {j : ℕ} (_hj : j ≤ (VList O hfr).length)
    (hinit : objValOfTrace (zeroVec O.c_pos) trγ ∉ ((VList O hfr).take j).toFinset) :
    ∃ (α : List (SchedAction (n := n) O)) (tr : List (StepOutcome I)) (C' : Config I),
      runExec I Cγ α = some (tr, C') ∧ IsOnlyOn O (fun p => p.val = 0) α ∧
      (∀ i : Fin n, i.val = 0 → C'.procState i = none) ∧
      objValOfTrace (zeroVec O.c_pos) (trγ ++ tr) = zeroVec O.c_pos ∧
      WAbsent I initC (zeroVec O.c_pos) γ α ((VList O hfr).take j).toFinset := by
  let W : Finset (Vec c) := ((VList O hfr).take j).toFinset
  set v := objValOfTrace (zeroVec O.c_pos) trγ
  have hsub_V : ∀ w ∈ W, w ∈ VSet k c := fun w hw =>
    (mem_VList_iff O hfr w).1 (List.mem_of_mem_take ((List.mem_toFinset).1 hw))
  have hstep : ∀ r, 1 ≤ r → r ≤ (lemma5Ops O hfr v).length →
      O.applyFold v ((lemma5Ops O hfr v).take r) ∉ W := by
    intro r hr1 hr hw
    rcases (lemma5Ops_spec O hfr v).2 r hr1 hr with hnout | ⟨hv_in, hlt⟩
    · exact hnout (hsub_V _ hw)
    · obtain ⟨i₀, hi₀, hv_get, hi₀_ge⟩ := index_ge_of_not_mem_VList_take O hfr hv_in hinit
      rw [List.mem_toFinset] at hw
      have hlt' : gammaLT O hfr ((VList O hfr)[i₀]'hi₀) (O.applyFold v ((lemma5Ops O hfr v).take r)) := by
        rw [hv_get]; exact hlt
      exact not_mem_VList_take_of_gammaLE O hfr hi₀ (Or.inr hlt')
        (List.mem_of_mem_take (by rw [List.take_take, Nat.min_eq_left hi₀_ge]; exact hw))
  obtain ⟨α, tr, C', hα, honly, hidle', happ_tr, hwa⟩ :=
    wabsent_of_p0_apply_list hn hof happ hγ hidle (lemma5Ops O hfr v) hinit hstep
  refine ⟨α, tr, C', hα, honly, hidle', ?_, hwa⟩
  simp only [objValOfTrace, applyHistory_append, O.applyFold_append]
  change O.applyFold v (applyHistory tr) = zeroVec O.c_pos
  rw [happ_tr, (lemma5Ops_spec O hfr v).1]

/-- Combined **Lemma 4 + Lemma 5**: from any `p₀`-idle configuration outside `W = (VList.take j).toFinset`,
`p₀` reaches any vector `v ∉ W` via a `p₀`-only `W`-absent execution. -/
theorem exists_p0_reach_vec_outside_W {n k : ℕ} {c : Fin k → ℕ}
    (O : ScannableSpec k c) (hfr : O.FullyReusable)
    {I : SharedMemImpl n O} {initC Cγ : Config I}
    {γ : List (SchedAction (n := n) O)} {trγ : List (StepOutcome I)}
    (hn : 0 < n) (hof : ObstructionFree I initC) (happ : SupportsAllApply I ⟨0, hn⟩)
    (hγ : runExec I initC γ = some (trγ, Cγ))
    (hidle : ∀ i : Fin n, i.val = 0 → Cγ.procState i = none)
    {j : ℕ} (hj : j ≤ (VList O hfr).length)
    (hinit : objValOfTrace (zeroVec O.c_pos) trγ ∉ ((VList O hfr).take j).toFinset)
    {v : Vec c} (hv : v ∉ ((VList O hfr).take j).toFinset) :
    ∃ (α : List (SchedAction (n := n) O)) (tr : List (StepOutcome I)) (C' : Config I),
      runExec I Cγ α = some (tr, C') ∧ IsOnlyOn O (fun p => p.val = 0) α ∧
      (∀ i : Fin n, i.val = 0 → C'.procState i = none) ∧
      objValOfTrace (zeroVec O.c_pos) (trγ ++ tr) = v ∧
      WAbsent I initC (zeroVec O.c_pos) γ α ((VList O hfr).take j).toFinset := by
  obtain ⟨α₁, tr₁, C₁, hα₁, honly₁, hidle₁, hzero₁, wa₁⟩ :=
    lemma5_reset O hfr hn hof happ hγ hidle hj hinit
  have hrun₁ : runExec I initC (γ ++ α₁) = some (trγ ++ tr₁, C₁) := by simp [runExec_append, hγ, hα₁]
  have hreach₂ : ∃ (α₂ : List (SchedAction (n := n) O)) (tr₂ : List (StepOutcome I)) (C₂ : Config I),
      runExec I C₁ α₂ = some (tr₂, C₂) ∧ IsOnlyOn O (fun p => p.val = 0) α₂ ∧
      (∀ i : Fin n, i.val = 0 → C₂.procState i = none) ∧
      objValOfTrace (zeroVec O.c_pos) ((trγ ++ tr₁) ++ tr₂) = v ∧
      WAbsent I initC (zeroVec O.c_pos) (γ ++ α₁) α₂ ((VList O hfr).take j).toFinset := by
    by_cases hv_in : v ∈ VSet k c
    · obtain ⟨i, hi, hv_get, hij⟩ := index_ge_of_not_mem_VList_take O hfr hv_in hv
      have hj_lt : j < (VList O hfr).length := lt_of_le_of_lt hij hi
      have hge : gammaLE O hfr ((VList O hfr)[j]) v := (eq_or_lt_of_le hij).elim
        (fun h => Or.inl (by subst h; exact hv_get))
        (fun hlt_ji => by
          have hle : gammaLE O hfr ((VList O hfr)[j]) ((VList O hfr)[i]) :=
            (List.pairwise_iff_getElem.1 (Finset.pairwise_sort (VSet k c) (gammaLE O hfr))) j i hj_lt hi hlt_ji
          rwa [hv_get] at hle)
      exact lemma4_reach O hfr hn hof happ hrun₁ hidle₁ hzero₁ hj_lt hv_in hge
    · have hzero_not_W : objValOfTrace (zeroVec O.c_pos) (trγ ++ tr₁) ∉ ((VList O hfr).take j).toFinset := by
        rw [hzero₁, List.mem_toFinset]
        exact fun hm => absurd ((mem_VList_iff O hfr _).1 (List.mem_of_mem_take hm)) (by simp [VSet, zeroVec])
      by_cases hex : ∃ y : Fin k, (v y).val ≠ 0
      · rcases hex with ⟨y, hy⟩
        have hz_other : ∀ z : Fin k, z ≠ y → (v z).val = 0 := fun z hzy => by
          by_contra hnz; exact hv_in (Finset.mem_filter.2 ⟨Finset.mem_univ _, y, z, hzy.symm, hy, hnz⟩)
        let ops_y := Classical.choose (exists_ops_of_minDist O hfr y ⟨0, O.c_pos y⟩ (v y))
        have hops_fold := (Classical.choose_spec (exists_ops_of_minDist O hfr y ⟨0, O.c_pos y⟩ (v y))).2
        let ops : List (Σ z : Fin k, O.Op z) := ops_y.map (fun op => ⟨y, op⟩)
        have hstep_single : ∀ r, 1 ≤ r → r ≤ ops.length →
            O.applyFold (objValOfTrace (zeroVec O.c_pos) (trγ ++ tr₁)) (ops.take r) ∉
              ((VList O hfr).take j).toFinset := fun r _ _ hw => by
          rw [List.mem_toFinset] at hw; have hwV := (mem_VList_iff O hfr _).1 (List.mem_of_mem_take hw)
          simp only [ops, take_map_eq, hzero₁, O.applyFold_map_single] at hwV
          obtain ⟨a, b, hab, ha, hb⟩ := (Finset.mem_filter.1 hwV).2
          by_cases hay : a = y
          · subst hay; rw [Function.update_of_ne hab.symm] at hb; simp [zeroVec] at hb
          · rw [Function.update_of_ne hay] at ha; simp [zeroVec] at ha
        obtain ⟨α₂, tr₂, C₂, hα₂, honly₂, hidle₂, happ₂, wa₂⟩ :=
          wabsent_of_p0_apply_list hn hof happ hrun₁ hidle₁ ops hzero_not_W hstep_single
        refine ⟨α₂, tr₂, C₂, hα₂, honly₂, hidle₂, ?_, wa₂⟩
        simp only [objValOfTrace, applyHistory_append, O.applyFold_append] at hzero₁ ⊢
        rw [hzero₁, happ₂]; funext z; simp only [ops, O.applyFold_map_single]
        by_cases hzy : z = y
        · subst hzy; simpa [Function.update_self, zeroVec] using hops_fold
        · simp [Function.update_of_ne hzy, zeroVec, (hz_other z hzy).symm]
      · push Not at hex
        obtain ⟨α₂, tr₂, C₂, hα₂, honly₂, hidle₂, happ₂, wa₂⟩ := wabsent_of_p0_apply_list
          hn hof happ hrun₁ hidle₁ [] hzero_not_W (fun _ _ hr => by simp at hr; omega)
        exact ⟨α₂, tr₂, C₂, hα₂, honly₂, hidle₂, by
          simp only [objValOfTrace, applyHistory_append, O.applyFold_append, happ₂,
            show v = zeroVec O.c_pos from funext fun y => Fin.ext (hex y)] at hzero₁ ⊢
          exact hzero₁, wa₂⟩
  obtain ⟨α₂, tr₂, C₂, hα₂, honly₂, hidle₂, hval₂, wa₂⟩ := hreach₂
  refine ⟨α₁ ++ α₂, tr₁ ++ tr₂, C₂, by simp [runExec_append, hα₁, hα₂],
    fun a ha => (List.mem_append.1 ha).elim (honly₁ a) (honly₂ a), hidle₂,
    by simpa [List.append_assoc] using hval₂, WAbsent_concat hγ hα₁ hα₂ hidle hidle₂ wa₁ wa₂⟩

end Lemma45Sec

/-! ## Section 6: Hidden-Process Covering Invariant (`Lemma 6`) and Multiplicative AM-GM -/

section Lemma6Sec

open Classical

private theorem WAbsent_empty {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC Cγ : Config I} {v₀ : Vec c}
    {γ : List (SchedAction (n := n) O)} {trγ : List (StepOutcome I)} {W : Finset (Vec c)}
    (hγ : runExec I initC γ = some (trγ, Cγ))
    (hidle : ∀ i : Fin n, i.val = 0 → Cγ.procState i = none)
    (hinit : objValOfTrace v₀ trγ ∉ W) : WAbsent I initC v₀ γ [] W := by
  refine ⟨trγ, Cγ, [], Cγ, hγ, hidle, rfl, fun α' tr' C' hα' _ hst' _ m _ tr_m C_m htake _ => ?_⟩
  obtain ⟨_, htf⟩ := runExec_take (show runExec I Cγ ([] ++ α') = some ([] ++ tr', C') from hα') m
  have h1 := htake.symm.trans htf; simp only [Option.some.injEq, Prod.mk.injEq] at h1
  have hnil : applyHistory tr_m = [] := by
    rw [h1.1, List.nil_append]
    exact applyHistory_eq_nil_of_started_false _ fun o ho => hst' o (List.mem_of_mem_take ho)
  simpa [objValOfTrace, applyHistory_append, hnil] using hinit

private theorem WAbsent_mono {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {initC : Config I} {v₀ : Vec c}
    {γ α : List (SchedAction (n := n) O)} {W₁ W₂ : Finset (Vec c)}
    (hsub : W₁ ⊆ W₂) (hw : WAbsent I initC v₀ γ α W₂) : WAbsent I initC v₀ γ α W₁ := by
  rcases hw with ⟨trγ, Cγ, trα, Cα, hγ, hidle, hα, h⟩
  exact ⟨trγ, Cγ, trα, Cα, hγ, hidle, hα,
    fun α' tr' C' hα' ho hs hi m hm trm Cm ht hp hm0 => h α' tr' C' hα' ho hs hi m hm trm Cm ht hp (hsub hm0)⟩

private theorem list_take_succ {α : Type*} :
    ∀ (xs : List α) {r : ℕ} (hr : r < xs.length), xs.take (r + 1) = xs.take r ++ [xs[r]'hr]
  | [], _, hr => absurd hr (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | x :: xs, r + 1, hr => by
      simp only [List.take_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (list_take_succ xs (Nat.lt_of_succ_lt_succ hr))

private def filterNth {α : Type*} (q : α → Bool) :
    (xs : List α) → Fin (xs.filter q).length → Fin xs.length
  | [], i => Fin.elim0 i
  | x :: xs, i =>
      if hq : q x = true then match i with
        | ⟨0, _⟩ => ⟨0, Nat.succ_pos _⟩
        | ⟨j + 1, hj⟩ =>
            have hj' : j < (xs.filter q).length := by
              simp only [List.filter_cons, hq, ↓reduceIte, List.length_cons] at hj; omega
            ⟨(filterNth q xs ⟨j, hj'⟩).1 + 1, Nat.succ_lt_succ (filterNth q xs ⟨j, hj'⟩).2⟩
      else
        have hi' : i.1 < (xs.filter q).length := by
          have hi := i.2; simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte] at hi; exact hi
        ⟨(filterNth q xs ⟨i.1, hi'⟩).1 + 1, Nat.succ_lt_succ (filterNth q xs ⟨i.1, hi'⟩).2⟩

private theorem filterNth_getElem {α : Type*} (q : α → Bool) :
    ∀ (xs : List α) (i : Fin (xs.filter q).length), xs[filterNth q xs i] = (xs.filter q)[i]
  | [], i => Fin.elim0 i
  | x :: xs, i => by
      by_cases hq : q x = true <;> unfold filterNth <;> simp only [hq, ↓reduceDIte]
      · rcases i with ⟨_ | j, hj⟩
        · simp [hq]
        · have hj' : j < (xs.filter q).length := by
            simp only [List.filter_cons, hq, ↓reduceIte, List.length_cons] at hj; omega
          have ih := filterNth_getElem q xs ⟨j, hj'⟩
          simpa [hq] using ih
      · have hi' : i.1 < (xs.filter q).length := by
          have hi := i.2; simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte] at hi; exact hi
        have ih := filterNth_getElem q xs ⟨i.1, hi'⟩
        simpa [hq] using ih

private theorem filterNth_strictMono {α : Type*} (q : α → Bool) :
    ∀ (xs : List α) {i₁ i₂ : Fin (xs.filter q).length}, i₁.1 < i₂.1 → (filterNth q xs i₁).1 < (filterNth q xs i₂).1
  | [], i₁, _, _ => Fin.elim0 i₁
  | _ :: _, ⟨0, _⟩, ⟨0, _⟩, hlt => absurd hlt (Nat.lt_irrefl _)
  | x :: xs, ⟨0, _⟩, ⟨j₂ + 1, _⟩, _ => by
      by_cases hq : q x = true <;> unfold filterNth <;> simp only [hq, ↓reduceDIte]
      · exact Nat.succ_pos _
      · exact Nat.succ_lt_succ (filterNth_strictMono q xs (Nat.zero_lt_succ j₂))
  | _ :: _, ⟨_ + 1, _⟩, ⟨0, _⟩, hlt => absurd hlt (Nat.not_lt_zero _)
  | x :: xs, ⟨j₁ + 1, hj₁⟩, ⟨j₂ + 1, hj₂⟩, hlt => by
      by_cases hq : q x = true <;> unfold filterNth <;> simp only [hq, ↓reduceDIte]
      · simp only [List.filter_cons, hq, ↓reduceIte, List.length_cons] at hj₁ hj₂
        exact Nat.succ_lt_succ (filterNth_strictMono q xs (i₁ := ⟨j₁, by omega⟩) (i₂ := ⟨j₂, by omega⟩)
          (Nat.lt_of_succ_lt_succ hlt))
      · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte] at hj₁ hj₂
        exact Nat.succ_lt_succ (filterNth_strictMono q xs (i₁ := ⟨j₁ + 1, hj₁⟩) (i₂ := ⟨j₂ + 1, hj₂⟩) hlt)

private theorem filterNth_surj {α : Type*} (q : α → Bool) :
    ∀ (xs : List α) (m : Fin xs.length), q xs[m] = true → ∃ i : Fin (xs.filter q).length, filterNth q xs i = m
  | [], m, _ => Fin.elim0 m
  | x :: xs, ⟨0, _⟩, hm => by
      have hq : q x = true := hm
      refine ⟨⟨0, by simp [hq]⟩, ?_⟩; unfold filterNth; split_ifs; rfl
  | x :: xs, ⟨m' + 1, hm'⟩, hm => by
      obtain ⟨i, hi⟩ := filterNth_surj q xs ⟨m', Nat.lt_of_succ_lt_succ hm'⟩ hm
      by_cases hq : q x = true
      · refine ⟨⟨i.1 + 1, by simp [hq, i.2]⟩, ?_⟩; unfold filterNth; split_ifs; exact Fin.ext (by simp [hi])
      · refine ⟨⟨i.1, by simp [hq, i.2]⟩, ?_⟩; unfold filterNth; split_ifs; exact Fin.ext (by simp [hi])

private theorem completeAt_of_traceProj_eq {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {p : Fin n} {tr trσ : List (StepOutcome I)}
    (hproj : traceProj (fun q => q = p) tr = trσ) {s e : Fin trσ.length} {op₀ : ScannableOp O}
    {resp : ScannableResp O op₀} (hop : (trσ[s]).op = op₀) (hc : CompleteAt trσ s e (hop ▸ resp)) :
    ∃ (s' e' : Fin tr.length) (hop' : (tr[s']).op = op₀), CompleteAt tr s' e' (hop' ▸ resp) := by
  let q : StepOutcome I → Bool := fun o => decide (o.proc = p)
  have htr_f : tr.filter q = trσ := hproj
  let s₀ : Fin (tr.filter q).length := ⟨s.1, htr_f ▸ s.2⟩; let e₀ : Fin (tr.filter q).length := ⟨e.1, htr_f ▸ e.2⟩
  let s' := filterNth q tr s₀; let e' := filterNth q tr e₀
  have hgs : tr[s'] = trσ[s] := (filterNth_getElem q tr s₀).trans (by subst htr_f; rfl)
  have hge : tr[e'] = trσ[e] := (filterNth_getElem q tr e₀).trans (by subst htr_f; rfl)
  have hop' : (tr[s']).op = op₀ := (congrArg StepOutcome.op hgs).trans hop
  have heq' : (tr[e']).op = (tr[s']).op :=
    (congrArg StepOutcome.op hge).trans (hc.2.2.1.trans (congrArg StepOutcome.op hgs).symm)
  have hfin_heq : HEq (tr[e']).finished (trσ[e]).finished := by
    have : ∀ a b : StepOutcome I, a = b → HEq a.finished b.finished := by rintro a _ rfl; rfl
    exact this _ _ hge
  have hrec : ∀ {op₁ op₂ : ScannableOp O} (h : op₁ = op₂) (v : ScannableResp O op₂), HEq (h ▸ v) v := by
    rintro _ _ rfl _; rfl
  have hsome : ∀ {α β : Type} {a : α} {b : β}, α = β → HEq a b → HEq (some a) (some b) := by
    rintro α _ a b rfl h; cases h; rfl
  have hfin' : (tr[e']).finished = some (heq' ▸ (hop' ▸ resp)) := eq_of_heq <|
    hfin_heq.trans <| (heq_of_eq hc.2.2.2.2.1).trans <|
      hsome (congrArg (fun o : StepOutcome I => ScannableResp O o.op) hge.symm)
        (((hrec hc.2.2.1 _).trans (hrec hop resp)).trans ((hrec heq' _).trans (hrec hop' resp)).symm)
  have hse' : s'.1 ≤ e'.1 := (eq_or_lt_of_le hc.2.1).elim
    (fun hse => le_of_eq (congrArg Fin.val (congrArg (filterNth q tr) (Fin.ext hse))))
    (fun hse => le_of_lt (filterNth_strictMono q tr hse))
  have hqs : q tr[s'] = true := (List.mem_filter.1 ((filterNth_getElem q tr s₀) ▸ List.getElem_mem s₀.2)).2
  refine ⟨s', e', hop', hgs ▸ hc.1, hse', heq', by rw [hge, hgs]; exact hc.2.2.2.1, hfin', fun m hm₁ hm₂ hmp => ?_⟩
  have hqm : q tr[m] = true := by simp only [q, decide_eq_true_eq] at hqs ⊢; exact hmp.trans hqs
  obtain ⟨m₀, rfl⟩ := filterNth_surj q tr m hqm
  have hsm : s.1 < m₀.1 := by
    by_contra hle; rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with heqm | hltm
    · have hm0 : m₀ = s₀ := Fin.ext heqm; rw [hm0] at hm₁; omega
    · exact Nat.not_lt_of_le (le_of_lt (filterNth_strictMono q tr hltm)) hm₁
  have hme : m₀.1 < e.1 := by
    by_contra hle; rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with heqm | hltm
    · have hm0 : m₀ = e₀ := Fin.ext heqm.symm; rw [hm0] at hm₂; omega
    · exact Nat.not_lt_of_le (le_of_lt (filterNth_strictMono q tr hltm)) hm₂
  have hgm : tr[filterNth q tr m₀] = trσ[(⟨m₀.1, htr_f ▸ m₀.2⟩ : Fin trσ.length)] :=
    (filterNth_getElem q tr m₀).trans (by subst htr_f; rfl)
  rw [hgm]; exact hc.2.2.2.2.2 ⟨m₀.1, htr_f ▸ m₀.2⟩ hsm hme (by rw [← hgm, ← hgs]; exact hmp)

/-- Stage-`h` Ovens covering invariant: there exists a `p₀`-idle reachable configuration `C`
outside `W_h` and forbidden-value sets `X x` totaling `h` values such that no `W_h`-absent
`{p₀} ∪ {q | h < q}`-execution enters `X`. -/
def AvoidInvariant {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable)
    (I : SharedMemImpl n O) (initC : Config I) (h : ℕ) : Prop :=
  ∃ (γ : List (SchedAction (n := n) O)) (trγ : List (StepOutcome I)) (C : Config I)
    (X : (x : Fin I.numBase) → Finset (I.base x).Dom),
    runExec I initC γ = some (trγ, C) ∧ (∀ i : Fin n, i.val = 0 → C.procState i = none) ∧
    objValOfTrace (zeroVec O.c_pos) trγ ∉ ((VList O hfr).take h).toFinset ∧
    (∑ x : Fin I.numBase, (X x).card = h) ∧
    (∀ (ξ : List (SchedAction (n := n) O)) (trξ : List (StepOutcome I)) (D : Config I),
      runExec I C ξ = some (trξ, D) → IsOnlyOn O (fun p => p.val = 0 ∨ h < p.val) ξ →
      (∀ i : Fin n, i.val = 0 → D.procState i = none) →
      WAbsent I initC (zeroVec O.c_pos) γ ξ ((VList O hfr).take h).toFinset →
      ∀ x : Fin I.numBase, D.baseVal x ∉ X x)

private theorem lemma6_step {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable)
    {I : SharedMemImpl n O} {initC : Config I} (hn : 0 < n) (hsu : SingleUpdater I)
    (hof : ObstructionFree I initC) (hlin : LinearizableFrom I initC (zeroVec O.c_pos))
    (happ : SupportsAllApply I ⟨0, hn⟩) (hsall : SupportsAllScan I)
    {h : ℕ} (hh_n : h + 1 < n) (hh_v : h < (VList O hfr).length)
    (hinv : AvoidInvariant O hfr I initC h) : AvoidInvariant O hfr I initC (h + 1) := by
  rcases hinv with ⟨γ, trγ, C, X, hγ, hidle, hinit, hsum, hforb⟩
  let p : Fin n := ⟨h + 1, hh_n⟩
  have hp0 : p.val ≠ 0 := by dsimp [p]; omega
  let W : Finset (Vec c) := ((VList O hfr).take h).toFinset
  let W' : Finset (Vec c) := ((VList O hfr).take (h + 1)).toFinset
  let v : Vec c := (VList O hfr)[h]
  have hv_not_W : v ∉ W := by
    rw [List.mem_toFinset]; exact not_mem_VList_take_of_gammaLE O hfr hh_v (Or.inl rfl)
  have hv_in_W' : v ∈ W' := List.mem_toFinset.2 (List.mem_iff_getElem.2
    ⟨h, by simp [List.length_take]; omega, by simp [List.getElem_take, v]⟩)
  have hsubW : W ⊆ W' := fun w hw => by
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hw)
    rw [List.length_take] at hr
    exact List.mem_toFinset.2 (List.mem_iff_getElem.2
      ⟨r, by rw [List.length_take]; omega, by simpa [List.getElem_take] using hget⟩)
  obtain ⟨βp, trp, C_idle, hβp, honly_p, hidle_p, hp_idle_C⟩ : ∃ βp trp C_idle,
      runExec I C βp = some (trp, C_idle) ∧ IsOnlyOn O (fun q => q = p) βp ∧
      (∀ i : Fin n, i.val = 0 → C_idle.procState i = none) ∧ C_idle.procState p = none := by
    by_cases hnone : C.procState p = none
    · exact ⟨[], [], C, rfl, fun _ h => False.elim (List.not_mem_nil h), hidle, hnone⟩
    · have hsome : (C.procState p).isSome = true := by cases hps : C.procState p <;> simp_all
      obtain ⟨βp, trp, C_idle, hβp, honly_p, _, hp_idle, _⟩ := hof C p ⟨γ, trγ, hγ⟩ hsome
      exact ⟨βp, trp, C_idle, hβp, honly_p, fun i hi => by
        rw [runExec_proc_invariant_outside honly_p hβp (by intro e; rw [e] at hi; exact hp0 hi)]; exact hidle i hi,
        hp_idle⟩
  have hwa_p : WAbsent I initC (zeroVec O.c_pos) γ βp W := observation3_b hsu hof
    (WAbsent_empty hγ hidle hinit) (fun a ha => (honly_p a ha) ▸ hp0) ⟨trγ, C, [], C, trp, C_idle, hγ, rfl, hβp⟩
  have hrun_gp : runExec I initC (γ ++ βp) = some (trγ ++ trp, C_idle) := by simp [runExec_append, hγ, hβp]
  have hinit_p : objValOfTrace (zeroVec O.c_pos) (trγ ++ trp) ∉ W := by
    rcases hwa_p with ⟨trγ', Cγ', trp', Cp', hγ', _, hβp', hp'⟩
    have h1 := hγ.symm.trans hγ'; simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
    have h2 := hβp.symm.trans hβp'; simp only [Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
    exact hp' [] [] C_idle rfl (fun _ hm => False.elim (List.not_mem_nil hm))
      (fun _ hm => False.elim (List.not_mem_nil hm)) hidle_p trp.length (by simp) trp C_idle
      (by simpa [runExec_length hβp] using hβp) hidle_p
  obtain ⟨α, trα, D₀, hα, honly_α, hidle_D₀, hv_D₀, hwa_α⟩ :=
    exists_p0_reach_vec_outside_W O hfr hn hof happ hrun_gp hidle_p (le_of_lt hh_v) hinit_p hv_not_W
  have hp_idle_D₀ : D₀.procState p = none := by
    rw [runExec_proc_invariant_outside honly_α hα (fun hp' => hp0 hp')]; exact hp_idle_C
  have hrun_gD₀ : runExec I initC ((γ ++ βp) ++ α) = some ((trγ ++ trp) ++ trα, D₀) := by
    rw [runExec_append, hrun_gp]; dsimp only; rw [hα]
  obtain ⟨σ, trσ, DL, htrσ_pos, hσ, honly_σ, hidle_DL, hp_DL, hproj_σ, e₀, he₀_op, hcomp_σ⟩ :
      ∃ (σ : List (SchedAction (n := n) O)) (trσ : List (StepOutcome I)) (DL : Config I)
        (htr : 0 < trσ.length), runExec I D₀ σ = some (trσ, DL) ∧ IsOnlyOn O (fun q => q = p) σ ∧
      (∀ i : Fin n, i.val = 0 → DL.procState i = none) ∧ DL.procState p = none ∧
      traceProj (fun q => q = p) trσ = trσ ∧
      ∃ e₀ : Fin trσ.length, ∃ hop₀ : (trσ[0]'htr).op = Sum.inr (),
        CompleteAt trσ ⟨0, htr⟩ e₀ (hop₀ ▸ v) := by
    let act₀ : SchedAction (n := n) O := ⟨p, some (.inr ())⟩
    have hs₀ : ∃ out₀ D₁, stepExec I D₀ act₀ = some (out₀, D₁) ∧ out₀.started = true ∧ out₀.op = .inr () := by
      unfold stepExec; rw [hp_idle_D₀]; dsimp only [act₀]; simp only [hsall p, ↓reduceDIte, stepFromActive]
      refine ⟨_, _, rfl, ?_, ?_⟩ <;> (split <;> rfl)
    rcases hs₀ with ⟨out₀, D₁, hstep₀, hst₀, hop₀⟩
    obtain ⟨β, trβ, DL, hβ, honly_β, hp_DL⟩ : ∃ β trβ DL, runExec I D₁ β = some (trβ, DL) ∧
        IsOnlyOn O (fun q => q = p) β ∧ DL.procState p = none := by
      by_cases hn1 : D₁.procState p = none
      · exact ⟨[], [], D₁, rfl, fun _ h => False.elim (List.not_mem_nil h), hn1⟩
      · have hs1 : (D₁.procState p).isSome = true := by cases hps : D₁.procState p <;> simp_all
        obtain ⟨β, trβ, DL, hβ, honly_β, _, hp_DL, _⟩ :=
          hof D₁ p ⟨((γ ++ βp) ++ α) ++ [act₀], ((trγ ++ trp) ++ trα) ++ [out₀], by
            rw [runExec_append, hrun_gD₀]; dsimp only; simp [runExec, hstep₀]⟩ hs1
        exact ⟨β, trβ, DL, hβ, honly_β, hp_DL⟩
    let σ := act₀ :: β
    have hσ : runExec I D₀ σ = some (out₀ :: trβ, DL) := by simp [σ, runExec, hstep₀, hβ]
    have honly_σ : IsOnlyOn O (fun q => q = p) σ := fun a ha =>
      (List.mem_cons.1 ha).elim (fun e => e ▸ rfl) (honly_β a)
    have hidle_DL : ∀ i : Fin n, i.val = 0 → DL.procState i = none := fun i hi => by
      rw [runExec_proc_invariant_outside honly_σ hσ (by intro e; rw [e] at hi; exact hp0 hi)]; exact hidle_D₀ i hi
    have htr_only := runExec_trace_only_on honly_σ hσ
    have hproj_σ : traceProj (fun q => q = p) (out₀ :: trβ) = out₀ :: trβ := by
      unfold traceProj; rw [List.filter_eq_self]; intro o ho; simp [htr_only o ho]
    let s₀ : Fin (out₀ :: trβ).length := ⟨0, Nat.succ_pos _⟩
    have hp_s₀ : ((out₀ :: trβ)[s₀]).proc = p := stepExec_proc_eq hstep₀
    obtain ⟨e₀, r₀, hcomp₀, _⟩ := completeAt_of_idle_end σ D₀ DL (out₀ :: trβ) s₀ hσ hst₀
      (by rw [hp_s₀]; exact hp_DL)
    have hop₀' : ((out₀ :: trβ)[s₀]).op = Sum.inr () := hop₀
    let resp₀ : Vec c := cast (congrArg (ScannableResp O) hop₀') r₀
    have hrec_eq : hop₀' ▸ resp₀ = r₀ :=
      eq_of_heq ((eqRec_resp_heq hop₀' resp₀).trans (cast_heq (congrArg (ScannableResp O) hop₀') r₀))
    have hcomp₀' : CompleteAt (out₀ :: trβ) s₀ e₀ (hop₀' ▸ resp₀) := hrec_eq.symm ▸ hcomp₀
    have hresp_eq := scan_resp_eq_of_no_p0_steps hsu hof hlin hrun_gD₀ hidle_D₀ hσ
      (fun o ho hpo => absurd ((htr_only o ho) ▸ hp0) (fun h => h hpo)) hop₀' hcomp₀'
    rw [hv_D₀] at hresp_eq
    exact ⟨σ, out₀ :: trβ, DL, Nat.succ_pos _, hσ, honly_σ, hidle_DL, hp_DL, hproj_σ,
      e₀, hop₀', hresp_eq ▸ hcomp₀'⟩
  obtain ⟨αz, trz, C', hαz, honly_z, hidle_C', hzero_z, hwa_z⟩ :=
    lemma5_reset O hfr hn hof happ hrun_gp hidle_p (le_of_lt hh_v) hinit_p
  have hp_idle_C' : C'.procState p = none := by
    rw [runExec_proc_invariant_outside honly_z hαz (fun e => hp0 e)]; exact hp_idle_C
  let γ' := γ ++ (βp ++ αz)
  have hγ' : runExec I initC γ' = some (trγ ++ (trp ++ trz), C') := by
    dsimp only [γ']; rw [runExec_append, hγ]; dsimp only; rw [runExec_append, hβp]; dsimp only; rw [hαz]
  have hzero_not_W' : objValOfTrace (zeroVec O.c_pos) (trγ ++ (trp ++ trz)) ∉ W' := by
    rw [show trγ ++ (trp ++ trz) = (trγ ++ trp) ++ trz by simp [List.append_assoc], hzero_z, List.mem_toFinset]
    exact fun hm => absurd ((mem_VList_iff O hfr _).1 (List.mem_of_mem_take hm)) (by simp [VSet, zeroVec])
  have hstep_r : ∀ r ≤ σ.length, AvoidInvariant O hfr I initC (h + 1) ∨
      ∃ π trπ E D_r, runExec I D₀ (σ.take r) = some (trσ.take r, D_r) ∧
        runExec I C' π = some (trπ, E) ∧ IsOnlyOn O (fun q => q.val = 0 ∨ h < q.val) π ∧
        (∀ i : Fin n, i.val = 0 → E.procState i = none) ∧ E.procState p = D_r.procState p ∧
        traceProj (fun q => q = p) trπ = trσ.take r ∧ WAbsent I initC (zeroVec O.c_pos) γ' π W' := by
    intro r; induction r with
    | zero =>
        intro _; right; refine ⟨[], [], C', D₀, rfl, rfl, fun _ hm => False.elim (List.not_mem_nil hm),
          hidle_C', hp_idle_C'.trans hp_idle_D₀.symm, rfl, WAbsent_empty hγ' hidle_C' hzero_not_W'⟩
    | succ r ih =>
        intro hr_le
        rcases ih (Nat.le_of_succ_le hr_le) with
          hinv1 | ⟨π, trπ, E, D_r, hDr, hπ, honly_π, hidle_E, hp_E, hproj_π, hwa_π⟩
        · exact Or.inl hinv1
        · have hr_lt : r < σ.length := Nat.lt_of_succ_le hr_le
          have hr_tr : r < trσ.length := by rwa [runExec_length hσ]
          obtain ⟨D_r1, hDr1⟩ := runExec_take hσ (r + 1)
          have hstep_r : stepExec I D_r σ[r] = some (trσ[r], D_r1) := by
            rw [list_take_succ σ hr_lt, runExec_append, hDr] at hDr1; dsimp only at hDr1
            cases hs : runExec I D_r [σ[r]] with
            | none => rw [hs] at hDr1; simp at hDr1
            | some q =>
                rcases q with ⟨tq, Cq⟩; rw [hs] at hDr1; simp only [Option.some.injEq, Prod.mk.injEq] at hDr1
                have htq : tq = [trσ[r]] := List.append_cancel_left (hDr1.1.trans (list_take_succ trσ hr_tr))
                have hCq : Cq = D_r1 := hDr1.2
                subst htq hCq; dsimp only [runExec] at hs
                cases hsr : stepExec I D_r σ[r] with
                | none => rw [hsr] at hs; simp at hs
                | some p1 =>
                    rcases p1 with ⟨o1, C1⟩; rw [hsr] at hs
                    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hs
                    rcases hs with ⟨rfl, rfl⟩; exact rfl
          let x := trσ[r].baseIdx; let d_r := D_r.baseVal x
          by_cases hreach_d : ∃ (ξ : List (SchedAction (n := n) O)) (trξ : List (StepOutcome I)) (F : Config I),
              runExec I E ξ = some (trξ, F) ∧ IsOnlyOn O (fun q => q.val = 0 ∨ h + 1 < q.val) ξ ∧
              (∀ i : Fin n, i.val = 0 → F.procState i = none) ∧
              WAbsent I initC (zeroVec O.c_pos) (γ' ++ π) ξ W' ∧ F.baseVal x = d_r
          · rcases hreach_d with ⟨ξ, trξ, F, hξ, honly_ξ, hidle_F, hwa_ξ, hF_val⟩
            have hp_F : F.procState p = D_r.procState p := by
              rw [runExec_proc_invariant_outside honly_ξ hξ
                (by rintro (h0 | hlt); exact hp0 h0; dsimp [p] at hlt; omega)]
              exact hp_E
            obtain ⟨E', hstep_E, hp_E'⟩ :=
              single_step_indist_of_base_eq hp_F.symm σ[r] (honly_σ _ (List.getElem_mem _)) hstep_r hF_val.symm
            have hwa_πξ : WAbsent I initC (zeroVec O.c_pos) γ' (π ++ ξ) W' :=
              WAbsent_concat hγ' hπ hξ hidle_C' hidle_F hwa_π hwa_ξ
            have hwa_next : WAbsent I initC (zeroVec O.c_pos) γ' ((π ++ ξ) ++ [σ[r]]) W' := observation3_b hsu hof
              hwa_πξ (fun a ha => by rw [List.mem_singleton.1 ha, honly_σ _ (List.getElem_mem _)]; exact hp0)
              ⟨_, C', _, F, [trσ[r]], E', hγ', by rw [runExec_append, hπ]; dsimp only; rw [hξ],
                by simp only [runExec, hstep_E]⟩
            have hp_σr : (σ[r]).proc = p := honly_σ _ (List.getElem_mem _)
            have htr_ξ : ∀ o ∈ trξ, o.proc ≠ p := fun o ho he => (runExec_trace_only_on honly_ξ hξ o ho).elim
              (fun h0 => hp0 (he ▸ h0)) (fun hlt => by rw [he] at hlt; dsimp [p] at hlt; omega)
            have hproj_ξ : traceProj (fun q => q = p) trξ = [] := by
              unfold traceProj; rw [List.filter_eq_nil_iff]; intro o ho; simp [htr_ξ o ho]
            have htr_σr : trσ[r].proc = p := (runExec_trace_only_on honly_σ hσ) _ (List.getElem_mem _)
            right; refine ⟨(π ++ ξ) ++ [σ[r]], (trπ ++ trξ) ++ [trσ[r]], E', D_r1, hDr1,
              by rw [runExec_append, runExec_append, hπ]; dsimp only; rw [hξ]; dsimp only; simp [runExec, hstep_E],
              fun a ha => (List.mem_append.1 ha).elim
                (fun h1 => (List.mem_append.1 h1).elim (honly_π a) fun h2 =>
                  (honly_ξ a h2).elim Or.inl fun hlt => Or.inr (Nat.lt_trans (Nat.lt_succ_self h) hlt))
                (fun h1 => by rw [List.mem_singleton.1 h1, hp_σr]; right; dsimp [p]; omega),
              fun i hi => by
                rw [(stepExec_proc_other hstep_E (by rw [hp_σr]; intro e; rw [e] at hi; exact hp0 hi)).1]
                exact hidle_F i hi, hp_E'.symm, by
                rw [traceProj_append, traceProj_append, hproj_π, hproj_ξ, List.append_nil,
                  list_take_succ trσ hr_tr]
                simp [traceProj, htr_σr], hwa_next⟩
          · push Not at hreach_d
            have hwa_Dr : WAbsent I initC (zeroVec O.c_pos) γ ((βp ++ α) ++ σ.take r) W :=
              observation3_b hsu hof (WAbsent_concat hγ hβp hα hidle hidle_D₀ hwa_p hwa_α)
                (fun a ha => (honly_σ a (List.mem_of_mem_take ha)) ▸ hp0)
                ⟨_, C, _, D₀, _, _, hγ, by rw [runExec_append, hβp]; dsimp only; rw [hα], hDr⟩
            have hd_notin : d_r ∉ X x := hforb ((βp ++ α) ++ σ.take r) ((trp ++ trα) ++ trσ.take r) D_r
              (by simp [runExec_append, hβp, hα, hDr])
              (fun a ha => (List.mem_append.1 ha).elim
                (fun h1 => (List.mem_append.1 h1).elim
                  (fun hp => by rw [honly_p a hp]; right; dsimp [p]; omega)
                  (fun ha => Or.inl (honly_α a ha)))
                (fun hs => by rw [honly_σ a (List.mem_of_mem_take hs)]; right; dsimp [p]; omega))
              (fun i hi => by
                rw [runExec_proc_invariant_outside (P := fun q => q = p)
                  (fun a ha => honly_σ a (List.mem_of_mem_take ha)) hDr (fun e => hp0 (e ▸ hi))]
                exact hidle_D₀ i hi) hwa_Dr x
            let X' : (y : Fin I.numBase) → Finset (I.base y).Dom :=
              fun y => if heq : y = x then heq ▸ insert d_r (X x) else X y
            have hsum' : ∑ y : Fin I.numBase, (X' y).card = h + 1 := by
              have hcard_x : (X' x).card = (X x).card + 1 := by
                simp only [X', ↓reduceDIte, Finset.card_insert_of_notMem hd_notin]
              have hother : ∀ y : Fin I.numBase, y ≠ x → (X' y).card = (X y).card := fun y hy => by
                dsimp only [X']; split; { next h => exact absurd h hy }; rfl
              have hsum_erase := Finset.add_sum_erase Finset.univ (fun y => (X y).card) (Finset.mem_univ x)
              rw [← Finset.add_sum_erase Finset.univ (fun y => (X' y).card) (Finset.mem_univ x),
                Finset.sum_congr rfl fun y hy => hother y (Finset.mem_erase.1 hy).1, hcard_x]; omega
            have hinit' : objValOfTrace (zeroVec O.c_pos) ((trγ ++ (trp ++ trz)) ++ trπ) ∉ W' := by
              rcases hwa_π with ⟨tr1, C1, tr2, C2, h1, _, h2, hpi⟩
              have e1 := hγ'.symm.trans h1; simp only [Option.some.injEq, Prod.mk.injEq] at e1
              rcases e1 with ⟨rfl, rfl⟩
              have e2 := hπ.symm.trans h2; simp only [Option.some.injEq, Prod.mk.injEq] at e2; rcases e2 with ⟨rfl, rfl⟩
              exact hpi [] [] E rfl (fun _ hm => False.elim (List.not_mem_nil hm))
                (fun _ hm => False.elim (List.not_mem_nil hm)) hidle_E trπ.length (by simp) trπ E
                (by simpa [runExec_length hπ] using hπ) hidle_E
            left; refine ⟨γ' ++ π, (trγ ++ (trp ++ trz)) ++ trπ, E, X',
              by simp [runExec_append, hγ', hπ], hidle_E, hinit', hsum', ?_⟩
            intro ζ trζ G hζ honly_ζ hidle_G hwa_ζ y
            have hwa_full : WAbsent I initC (zeroVec O.c_pos) γ (((βp ++ αz) ++ π) ++ ζ) W :=
              WAbsent_concat hγ
                (by rw [runExec_append, runExec_append, hβp]; dsimp only; rw [hαz]; dsimp only; rw [hπ])
                hζ hidle hidle_G
                (WAbsent_concat hγ (by rw [runExec_append, hβp]; dsimp only; rw [hαz]) hπ hidle hidle_E
                  (WAbsent_concat hγ hβp hαz hidle hidle_C' hwa_p hwa_z) (WAbsent_mono hsubW hwa_π))
                (WAbsent_mono hsubW (by simpa [γ', List.append_assoc] using hwa_ζ))
            have hnotin_X : G.baseVal y ∉ X y := hforb (((βp ++ αz) ++ π) ++ ζ) (((trp ++ trz) ++ trπ) ++ trζ) G
              (by simp [runExec_append, hβp, hαz, hπ, hζ])
              (fun a ha => (List.mem_append.1 ha).elim
                (fun h1 => (List.mem_append.1 h1).elim
                  (fun h2 => (List.mem_append.1 h2).elim
                    (fun hp => by rw [honly_p a hp]; right; dsimp [p]; omega) (fun hz => Or.inl (honly_z a hz)))
                  (honly_π a))
                (fun hz => (honly_ζ a hz).elim Or.inl fun hlt => Or.inr (Nat.lt_trans (Nat.lt_succ_self h) hlt)))
              hidle_G hwa_full y
            by_cases hyx : y = x
            · subst hyx; simp only [X', ↓reduceDIte, Finset.mem_insert, not_or]
              exact ⟨fun heq => hreach_d ζ trζ G hζ honly_ζ hidle_G hwa_ζ heq, hnotin_X⟩
            · dsimp only [X']; split; { next h => exact absurd h hyx }; exact hnotin_X
  rcases hstep_r σ.length le_rfl with hinv1 | ⟨π, trπ, E, DL', _, hπ, _, hidle_E, _, hproj_π, hwa_π⟩
  · exact hinv1
  · rw [List.take_of_length_le (by rw [runExec_length hσ])] at hproj_π
    obtain ⟨s', e', hop', hcomp'⟩ := completeAt_of_traceProj_eq hproj_π he₀_op hcomp_σ
    exact absurd (observation3_a hsu hof hlin hwa_π hγ' hπ hop' hcomp') (fun h => h hv_in_W')

/-- **Lemma 6 (Ovens 2022):** Every obstruction-free linearizable implementation of `O`
maintains a `p₀`-idle covering configuration at `h = min (n - 1) |V|` whose reachable
`W_h`-absent `(p₀ ∪ {q | h < q})`-configurations avoid `h` distinct base-object values. -/
theorem lemma6_covering_invariant {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable)
    {I : SharedMemImpl n O} {initC : Config I} (hn : 1 ≤ n) (hsu : SingleUpdater I)
    (hof : ObstructionFree I initC) (hlin : LinearizableFrom I initC (zeroVec O.c_pos))
    (happ : SupportsAllApply I ⟨0, hn⟩) (hsall : SupportsAllScan I)
    (hinit_idle : ∀ i : Fin n, initC.procState i = none) :
    AvoidInvariant O hfr I initC (min (n - 1) (VList O hfr).length) := by
  have hrec : ∀ h ≤ min (n - 1) (VList O hfr).length, AvoidInvariant O hfr I initC h := fun h => by
    induction h with
    | zero =>
        intro _; refine ⟨[], [], initC, fun _ => ∅, rfl, fun i _ => hinit_idle i, ?_, by simp, by simp⟩
        rw [List.take_zero, List.toFinset_nil]; exact Finset.notMem_empty _
    | succ h ih =>
        intro hh; exact lemma6_step O hfr hn hsu hof hlin happ hsall (by omega) (by omega) (ih (Nat.le_of_succ_le hh))
  exact hrec _ le_rfl

/-- Cardinality bound from **Lemma 6**: the `∏ c_y - h` states outside `W_h` inject into
the `∏_x (|Dom_x| - |X_x|)` unforbidden base-object configurations. -/
theorem lemma6_state_count {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable)
    {I : SharedMemImpl n O} {initC : Config I} (hn : 1 ≤ n) (_hk : 1 ≤ k) (_hc : ∀ y : Fin k, 2 ≤ c y)
    (hsu : SingleUpdater I) (hof : ObstructionFree I initC) (hlin : LinearizableFrom I initC (zeroVec O.c_pos))
    (happ : SupportsAllApply I ⟨0, hn⟩) (hsall : SupportsAllScan I)
    (hinit_idle : ∀ i : Fin n, initC.procState i = none) :
    let h := min (n - 1) (VSet k c).card
    ∃ X : (x : Fin I.numBase) → Finset (I.base x).Dom,
      (∑ x : Fin I.numBase, (X x).card = h) ∧
      ∏ y : Fin k, c y - h ≤
        ∏ x : Fin I.numBase, (@Fintype.card (I.base x).Dom (I.base x).fintypeDom - (X x).card) := by
  let : ∀ x : Fin I.numBase, Fintype (I.base x).Dom := fun x => (I.base x).fintypeDom
  have hlen_eq : (VList O hfr).length = (VSet k c).card := by rw [VList, Finset.length_sort]
  set h := min (n - 1) (VSet k c).card
  obtain ⟨γ, trγ, C, X, hγ, hidle, hinit, hsum, hforb⟩ := by
    simpa [hlen_eq, h] using lemma6_covering_invariant O hfr hn hsu hof hlin happ hsall hinit_idle
  let W : Finset (Vec c) := ((VList O hfr).take h).toFinset
  have hreach : ∀ v : {v : Vec c // v ∉ W}, ∃ (α : List (SchedAction (n := n) O)) (tr : List (StepOutcome I))
      (D : Config I), runExec I C α = some (tr, D) ∧ IsOnlyOn O (fun p => p.val = 0) α ∧
      (∀ i : Fin n, i.val = 0 → D.procState i = none) ∧
      objValOfTrace (zeroVec O.c_pos) (trγ ++ tr) = v.1 ∧ WAbsent I initC (zeroVec O.c_pos) γ α W :=
    fun v => exists_p0_reach_vec_outside_W O hfr hn hof happ hγ hidle
      (by rw [hlen_eq]; exact min_le_right _ _) hinit v.2
  let f : {v : Vec c // v ∉ W} → ((x : Fin I.numBase) → {d : (I.base x).Dom // d ∉ X x}) := fun v x =>
    let α := Classical.choose (hreach v); let tr := Classical.choose (Classical.choose_spec (hreach v))
    let D := Classical.choose (Classical.choose_spec (Classical.choose_spec (hreach v)))
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hreach v)))
    ⟨D.baseVal x, hforb α tr D hsp.1 (fun a ha => Or.inl (hsp.2.1 a ha)) hsp.2.2.1 hsp.2.2.2.2 x⟩
  have hf_inj : Function.Injective f := fun v₁ v₂ heq => by
    have h1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hreach v₁)))
    have h2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hreach v₂)))
    have hbase : (Classical.choose (Classical.choose_spec (Classical.choose_spec (hreach v₁)))).baseVal =
        (Classical.choose (Classical.choose_spec (Classical.choose_spec (hreach v₂)))).baseVal :=
      funext fun x => congrArg Subtype.val (congrFun heq x)
    have hbind : ∀ {α' : List (SchedAction (n := n) O)} {tr' : List (StepOutcome I)} {D' : Config I},
        runExec I C α' = some (tr', D') → runExec I initC (γ ++ α') = some (trγ ++ tr', D') := fun h => by
      rw [runExec_append, hγ]; dsimp only; rw [h]
    have hval := p0_readOp_distinguishes hn hsu hof hlin happ (hbind h1.1) (hbind h2.1) h1.2.2.1 h2.2.2.1 hbase
    exact Subtype.ext (h1.2.2.2.1.symm.trans (hval.trans h2.2.2.2.1))
  have hcard_le := Fintype.card_le_of_injective f hf_inj
  have hW_card : W.card = h := by
    have hnodup : (VList O hfr).Nodup := Finset.sort_nodup (VSet k c) (gammaLE O hfr)
    change (List.take h (VList O hfr)).toFinset.card = h
    rw [List.toFinset_card_of_nodup (List.Pairwise.sublist (List.take_sublist h _) hnodup), List.length_take, hlen_eq]
    exact min_eq_left (min_le_right _ _)
  have hdom_card : Fintype.card {v : Vec c // v ∉ W} = ∏ y : Fin k, c y - h := by
    have hun : Finset.univ.filter (fun v : Vec c => v ∉ W) ∪ W = Finset.univ := by
      ext v; by_cases hv : v ∈ W <;> simp [hv]
    have hdisj : Disjoint (Finset.univ.filter (fun v : Vec c => v ∉ W)) W :=
      Finset.disjoint_left.2 fun v hv1 hv2 => (Finset.mem_filter.1 hv1).2 hv2
    have hsum_c := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_pi, hW_card] at hsum_c
    simp only [Fintype.card_fin] at hsum_c; rw [Fintype.card_subtype]; omega
  have hcod_card : Fintype.card ((x : Fin I.numBase) → {d : (I.base x).Dom // d ∉ X x}) =
      ∏ x : Fin I.numBase, (Fintype.card (I.base x).Dom - (X x).card) := by
    rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun x _ => ?_
    have hun : Finset.univ.filter (fun d : (I.base x).Dom => d ∉ X x) ∪ X x = Finset.univ := by
      ext d; by_cases hd : d ∈ X x <;> simp [hd]
    have hdisj : Disjoint (Finset.univ.filter (fun d : (I.base x).Dom => d ∉ X x)) (X x) :=
      Finset.disjoint_left.2 fun d hd1 hd2 => (Finset.mem_filter.1 hd1).2 hd2
    have hsum_c := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ] at hsum_c; rw [Fintype.card_subtype]; omega
  exact ⟨X, hsum, by rwa [← hdom_card, ← hcod_card]⟩

/-- Pure-`Nat` Ovens (2022) covering + multiplicative AM-GM inequality:
`|B|^|B| * (∏ c_y - h) ≤ (∑ b_x - h)^|B|` where `h = min (n - 1) |V|`. -/
theorem ovens22_covering_amgm_nat {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable)
    {I : SharedMemImpl n O} {initC : Config I} (hn : 1 ≤ n) (hk : 1 ≤ k) (hc : ∀ y : Fin k, 2 ≤ c y)
    (hsu : SingleUpdater I) (hof : ObstructionFree I initC) (hlin : LinearizableFrom I initC (zeroVec O.c_pos))
    (happ : SupportsAllApply I ⟨0, hn⟩) (hsall : SupportsAllScan I)
    (hinit_idle : ∀ i : Fin n, initC.procState i = none) :
    let h := min (n - 1) (VSet k c).card
    I.numBase ^ I.numBase * (∏ y : Fin k, c y - h) ≤
      (∑ x : Fin I.numBase, @Fintype.card (I.base x).Dom (I.base x).fintypeDom - h) ^ I.numBase := by
  intro h
  let : ∀ x : Fin I.numBase, Fintype (I.base x).Dom := fun x => (I.base x).fintypeDom
  obtain ⟨X, hsum, hprod⟩ := lemma6_state_count O hfr hn hk hc hsu hof hlin happ hsall hinit_idle
  exact prod_sub_amgm_nat (fun x => Fintype.card (I.base x).Dom) (fun x => (X x).card)
    (fun x => Finset.card_le_univ (X x)) hsum hprod

end Lemma6Sec

end PNP.Ovens22ScannableSpaceCore
