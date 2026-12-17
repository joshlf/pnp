/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ovens23SwapModelCore
import PNP.Ovens23ReadableSwapBoundsTheorem
import PNP.HelmiHPW11TimestampModelCore
import PNP.EllenGS16SyncHierarchyCore
import PNP.EllenGS16MaxRegAndIncTheorem
import PNP.EllenGS16BufferPackingBoundsTheorem

/-!
# Swap Consensus, Timestamp Linearization, and Unbounded Test-and-Set (EGSZ 2016/2020, Sections 8–9)

This module formalizes Sections 8–9 of Faith Ellen, Rati Gelashvili, Nir Shavit, and Leqi Zhu,
*"A Complexity-Based Hierarchy for Multiprocessor Synchronization"* (`PODC 2016`,
`doi:10.1145/2933057.2933113`; *Distributed Computing* **33**:21–37, 2020,
`doi:10.1007/s00446-019-00361-3`; `arXiv:1607.06139v2`):

1. **Swap and Read (`Section 8`, `Algorithm 1`, `Obs 8.1`, `Lemmas 8.2–8.7`, `Theorem 8.8`):**
   - Repaired `Algorithm 1` over `n - 1` locations for `n ≥ 2` (fixing the `0..n-1` index bug and
     proving strong validity `[EllenGS16-E6]`).
   - Counterexample refuting `Lemma 8.2` at `ℓ_v(S) = 1` (`[EllenGS16-P2-1]`) together with the
     repaired `Lemma 8.2` (`2 ≤ ℓ_v(S)`).
   - Counterexample refuting `Lemma 8.3` when `S` merely returns the same value everywhere without
     matching `ℓ(S)` (`[EllenGS16-P2-2]`), paired with the repaired `Lemma 8.3` (`∀ j, a_j(S) = ℓ(S)`).
   - `Lemmas 8.4–8.7` (`≤ 3n - 2` solo scans) and `Theorem 8.8` (`[EllenGS16-E7]`) instantiated for
     both (a) anonymous atomic `scan + swap` over `n - 1` locations and (b) non-anonymous `(pid, seq)`
     `{read, swap}` `DetAlgo` linearized via `HelmiHPW11TimestampModelCore.doubleCollect_linearizable`,
     plus the 3-process anonymous ABA counterexample and pairing against `Ovens23ReadableSwapBoundsTheorem`.
2. **Test-and-Set and Read (`Section 9`, `Lemma 9.1`, `Theorems 9.2–9.3`, Unary Lifting `[E8]`):**
   - 3-process counterexample refuting unsplit multi-step `β` diversion in `Lemma 9.1` (`[EllenGS16-E8]`)
     and repaired `Lemma 9.1` (`β = β_pre · τ_z` where `β_pre` leaves `objVal` unchanged).
   - `Theorem 9.2` (`SP({read, TAS}, n) = ∞` for `n ≥ 3`).
   - `Theorem 9.3` (unbounded-address `InfDetAlgo` and finite `m * (K + 1)` prefix-monotone track
     `m`-consensus over `{read, write(1)}` and `{read, TAS}`, linearized via `doubleCollect_linearizable`).
   - Unary `n`-bit designated-slot implementations over `readWrite01ObjSpec` and `readTasResetObjSpec`
     plugged into `lemma52_binary_to_m_valued_lift` (`(c + 2 * n) * Nat.clog 2 n - 2 * n` objects).
-/

set_option autoImplicit false

namespace PNP.EllenGS16SwapAndUnboundedTasTheorem

open PNP.Ovens23SwapModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.HelmiHPW11TimestampModelCore
open PNP.EllenGS16SyncHierarchyCore
open PNP.EllenGS16MaxRegAndIncTheorem
open PNP.EllenGS16BufferPackingBoundsTheorem

/-! ## Section 8.0: Computable Finite Vector and Search Helpers -/

section FinSearchHelpers

/-- Maximum value of `f : Fin k → ℕ` (returning `0` when `k = 0`). -/
def finMax : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => max (f 0) (finMax (fun i => f i.succ))

/-- Every coordinate `f i` is bounded above by `finMax f`. -/
lemma le_finMax : ∀ {k : ℕ} (f : Fin k → ℕ) (i : Fin k), f i ≤ finMax f
  | 0, _f, i => Fin.elim0 i
  | _ + 1, _f, ⟨0, _⟩ => le_max_left _ _
  | _ + 1, f, ⟨i + 1, hi⟩ =>
    le_trans (le_finMax (fun j => f j.succ) ⟨i, Nat.lt_of_succ_lt_succ hi⟩) (le_max_right _ _)

/-- `finMax f ≤ M` whenever every coordinate satisfies `f i ≤ M`. -/
lemma finMax_le : ∀ {k : ℕ} (f : Fin k → ℕ) {M : ℕ}, (∀ i, f i ≤ M) → finMax f ≤ M
  | 0, _f, _M, _ => Nat.zero_le _
  | _ + 1, f, _M, h => max_le (h 0) (finMax_le (fun j => f j.succ) (fun j => h j.succ))

/-- `finMax f < M` whenever `0 < M` and every coordinate satisfies `f i < M`. -/
lemma finMax_lt : ∀ {k : ℕ} (f : Fin k → ℕ) {M : ℕ}, 0 < M → (∀ i, f i < M) → finMax f < M
  | 0, _f, _M, hM, _ => hM
  | _ + 1, f, _M, hM, h => max_lt (h 0) (finMax_lt (fun j => f j.succ) hM (fun j => h j.succ))

/-- When `0 < k`, `finMax f` is attained at some coordinate `i : Fin k`. -/
lemma exists_finMax : ∀ {k : ℕ} (_hk : 0 < k) (f : Fin k → ℕ), ∃ i : Fin k, f i = finMax f
  | 0, hk, _f => absurd hk (Nat.lt_irrefl 0)
  | k + 1, _hk, f => by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨0, by simp [finMax]⟩
    · rcases exists_finMax hkpos (fun j : Fin k => f j.succ) with ⟨j, hj⟩
      by_cases hle : f 0 ≤ finMax (fun j : Fin k => f j.succ)
      · refine ⟨j.succ, ?_⟩
        change f j.succ = max (f 0) (finMax (fun j : Fin k => f j.succ))
        rw [max_eq_right hle, hj]
      · refine ⟨0, ?_⟩
        change f 0 = max (f 0) (finMax (fun j : Fin k => f j.succ))
        rw [max_eq_left (Nat.le_of_not_ge hle)]

/-- `finMax` is monotone under pointwise `≤`. -/
lemma finMax_mono {k : ℕ} {f g : Fin k → ℕ} (h : ∀ i, f i ≤ g i) : finMax f ≤ finMax g :=
  finMax_le f fun i => le_trans (h i) (le_finMax g i)

/-- Smallest index `i : Fin k` satisfying boolean predicate `P`, if any. -/
def findFirstFin : {k : ℕ} → (Fin k → Bool) → Option (Fin k)
  | 0, _ => none
  | _ + 1, P => if P 0 then some 0 else (findFirstFin (fun i => P i.succ)).map Fin.succ

/-- If `findFirstFin P = some i`, then `P i = true`. -/
lemma findFirstFin_true : ∀ {k : ℕ} (P : Fin k → Bool) {i : Fin k},
    findFirstFin P = some i → P i = true
  | 0, _P, i, _ => Fin.elim0 i
  | _ + 1, P, i, h => by
    unfold findFirstFin at h
    by_cases h0 : P 0 = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h
      subst h; exact h0
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨j, hj, rfl⟩
      exact findFirstFin_true (fun x => P x.succ) hj

/-- Any index strictly smaller than `findFirstFin P` evaluates `P` to `false`. -/
lemma findFirstFin_min : ∀ {k : ℕ} (P : Fin k → Bool) {i j : Fin k},
    findFirstFin P = some i → j.val < i.val → P j = false
  | 0, _P, i, _, _, _ => Fin.elim0 i
  | k + 1, P, i, j, h, hlt => by
    unfold findFirstFin at h
    by_cases h0 : P 0 = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h
      subst h; cases hlt
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨i', hi', rfl⟩
      cases hj : j.val with
      | zero =>
        have hzero : j = (0 : Fin (k + 1)) := Fin.ext hj
        subst hzero; exact Bool.eq_false_iff.mpr h0
      | succ j' =>
        have hj' : j' < k := by have := j.isLt; omega
        have hjeq : j = Fin.succ ⟨j', hj'⟩ := Fin.ext (by simp [hj])
        rw [hjeq]
        exact findFirstFin_min (fun x => P x.succ) hi' (by simpa [hj] using hlt)

/-- `findFirstFin P = none` iff `P i = false` for every `i`. -/
lemma findFirstFin_none : ∀ {k : ℕ} (P : Fin k → Bool),
    findFirstFin P = none ↔ ∀ i, P i = false
  | 0, _P => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | k + 1, P => by
    unfold findFirstFin
    constructor
    · intro h i
      by_cases h0 : P 0 = true
      · simp [h0] at h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at h
        cases hi : i.val with
        | zero =>
          have hiz : i = (0 : Fin (k + 1)) := Fin.ext hi
          exact hiz ▸ Bool.eq_false_iff.mpr h0
        | succ i' =>
          have hi' : i' < k := by have := i.isLt; omega
          rw [show i = Fin.succ ⟨i', hi'⟩ from Fin.ext (by simp [hi])]
          exact (findFirstFin_none (fun x => P x.succ)).mp h ⟨i', hi'⟩
    · intro hall
      have h0 : P 0 = false := hall 0
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff]
      exact (findFirstFin_none (fun x => P x.succ)).mpr fun j => hall j.succ

/-- If `P i = true` for some `i`, `findFirstFin P` returns `some j` with `j.val ≤ i.val`. -/
lemma findFirstFin_some_of_true {k : ℕ} (P : Fin k → Bool) {i : Fin k} (hi : P i = true) :
    ∃ j : Fin k, findFirstFin P = some j ∧ j.val ≤ i.val := by
  cases h : findFirstFin P with
  | none =>
    have hf := (findFirstFin_none P).mp h i
    rw [hf] at hi; cases hi
  | some j =>
    refine ⟨j, rfl, ?_⟩
    by_contra hlt
    have hf := findFirstFin_min P h (Nat.lt_of_not_ge hlt)
    rw [hf] at hi; cases hi

/-- Computable vector inequality test on `Fin n → ℕ`. -/
def vecNe {n : ℕ} (u v : Fin n → ℕ) : Bool :=
  (findFirstFin (fun i => decide (u i ≠ v i))).isSome

/-- `vecNe u v = true` iff `u ≠ v`. -/
lemma vecNe_iff {n : ℕ} (u v : Fin n → ℕ) : vecNe u v = true ↔ u ≠ v := by
  unfold vecNe
  constructor
  · intro h heq
    subst heq
    have hnone : findFirstFin (fun i : Fin n => decide (u i ≠ u i)) = none :=
      (findFirstFin_none _).mpr fun i => by simp
    rw [hnone] at h; cases h
  · intro hne
    have hex : ∃ i, u i ≠ v i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    obtain ⟨j, hj, _⟩ := findFirstFin_some_of_true (fun x => decide (u x ≠ v x)) (by simpa using hi)
    rw [hj]; rfl

/-- Smallest value index `v* : Fin n` achieving `ell v* = finMax ell`. -/
def pickMaxIdx {n : ℕ} (hn : 1 ≤ n) (ell : Fin n → ℕ) : Fin n :=
  (findFirstFin (fun v => decide (ell v = finMax ell))).getD ⟨0, hn⟩

/-- `pickMaxIdx` attains `finMax ell`. -/
lemma pickMaxIdx_eq {n : ℕ} (hn : 1 ≤ n) (ell : Fin n → ℕ) :
    ell (pickMaxIdx hn ell) = finMax ell := by
  obtain ⟨i, hi⟩ := exists_finMax hn ell
  obtain ⟨j, hj, _⟩ := findFirstFin_some_of_true (fun v => decide (ell v = finMax ell)) (by simpa using hi)
  have hpk : pickMaxIdx hn ell = j := by simp [pickMaxIdx, hj]
  rw [hpk]
  exact of_decide_eq_true (findFirstFin_true _ hj)

/-- Every index maximizing `ell` is at least `pickMaxIdx`. -/
lemma pickMaxIdx_min {n : ℕ} (hn : 1 ≤ n) (ell : Fin n → ℕ) {v : Fin n}
    (hv : ell v = finMax ell) : (pickMaxIdx hn ell).val ≤ v.val := by
  obtain ⟨j, hj, hle⟩ := findFirstFin_some_of_true (fun x => decide (ell x = finMax ell)) (by simpa using hv)
  have hpk : pickMaxIdx hn ell = j := by simp [pickMaxIdx, hj]
  rw [hpk]; exact hle

/-- Computable check that all `n - 1` buffer entries equal `ell`. -/
def allBufMatch {n : ℕ} (a : Fin (n - 1) → Fin n → ℕ) (ell : Fin n → ℕ) : Bool :=
  (findFirstFin (fun j => vecNe (a j) ell)).isNone

/-- `allBufMatch a ell = true` iff `∀ j, a j = ell`. -/
lemma allBufMatch_iff {n : ℕ} (a : Fin (n - 1) → Fin n → ℕ) (ell : Fin n → ℕ) :
    allBufMatch a ell = true ↔ ∀ j, a j = ell := by
  unfold allBufMatch
  constructor
  · intro h j
    cases hfind : findFirstFin (fun j => vecNe (a j) ell) with
    | some k => rw [hfind] at h; cases h
    | none =>
      have hf := (findFirstFin_none (fun j => vecNe (a j) ell)).mp hfind j
      by_contra hne
      have ht := (vecNe_iff (a j) ell).mpr hne
      rw [ht] at hf; cases hf
  · intro hall
    have hnone : findFirstFin (fun j => vecNe (a j) ell) = none :=
      (findFirstFin_none _).mpr fun j => by
        by_cases ht : vecNe (a j) ell = true
        · exact absurd (hall j) ((vecNe_iff _ _).mp ht)
        · exact Bool.eq_false_iff.mpr ht
    rw [hnone]; rfl

/-- Smallest mismatching register `j : Fin (n - 1)` when `a ≠ fun _ => ell` (for `n ≥ 2`). -/
def firstMismatchBuf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → Fin n → ℕ) (ell : Fin n → ℕ) :
    Fin (n - 1) :=
  (findFirstFin (fun j => vecNe (a j) ell)).getD ⟨0, by omega⟩

/-- Whenever `¬ ∀ j, a j = ell`, `firstMismatchBuf` witnesses an index `j` with `a j ≠ ell`. -/
lemma firstMismatchBuf_spec {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → Fin n → ℕ) (ell : Fin n → ℕ)
    (hne : ¬ ∀ j, a j = ell) :
    a (firstMismatchBuf hn a ell) ≠ ell ∧
    ∀ j' : Fin (n - 1), j'.val < (firstMismatchBuf hn a ell).val → a j' = ell := by
  have hex : ∃ j, a j ≠ ell := by
    by_contra hall
    push Not at hall
    exact hne hall
  rcases hex with ⟨j, hj⟩
  obtain ⟨k, hk, _⟩ := findFirstFin_some_of_true (fun x => vecNe (a x) ell) ((vecNe_iff _ _).mpr hj)
  have hfm : firstMismatchBuf hn a ell = k := by simp [firstMismatchBuf, hk]
  rw [hfm]
  refine ⟨(vecNe_iff _ _).mp (findFirstFin_true _ hk), fun j' hj' => ?_⟩
  have hf := findFirstFin_min (fun x => vecNe (a x) ell) hk hj'
  by_contra hne'
  have ht := (vecNe_iff (a j') ell).mpr hne'
  rw [ht] at hf; cases hf

/-- Computable check that `ell vStar ≥ ell v + 2` for every `v ≠ vStar`. -/
def hasLeadTwo {n : ℕ} (ell : Fin n → ℕ) (vStar : Fin n) : Bool :=
  (findFirstFin (fun v => decide (v ≠ vStar) && decide (¬ ell v + 2 ≤ ell vStar))).isNone

/-- `hasLeadTwo ell vStar = true` iff `∀ v ≠ vStar, ell v + 2 ≤ ell vStar`. -/
lemma hasLeadTwo_iff {n : ℕ} (ell : Fin n → ℕ) (vStar : Fin n) :
    hasLeadTwo ell vStar = true ↔ ∀ v, v ≠ vStar → ell v + 2 ≤ ell vStar := by
  unfold hasLeadTwo
  constructor
  · intro h v hv
    cases hfind : findFirstFin (fun x => decide (x ≠ vStar) && decide (¬ ell x + 2 ≤ ell vStar)) with
    | some _ => rw [hfind] at h; cases h
    | none =>
      have hf := (findFirstFin_none _).mp hfind v
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hf
      rcases hf with h1 | h2
      · exact False.elim (hv h1)
      · exact h2
  · intro hall
    have hnone : findFirstFin (fun x => decide (x ≠ vStar) && decide (¬ ell x + 2 ≤ ell vStar)) = none :=
      (findFirstFin_none _).mpr fun v => by
        by_cases hv : v = vStar
        · simp [hv]
        · simp [hv, hall v hv]
    rw [hnone]; rfl

end FinSearchHelpers

/-! ## Section 8.1: Anonymous `{scan, swap}` Model and `Algorithm 1` (`[E6, P2-1, P2-2]`) -/

section ScanSwapAlg1

/-- Atomic step action in a `{scan, swap}` shared-memory system over `numObj` locations. -/
inductive ScanSwapAct (numObj : ℕ) (Val : Type) where
  | none : ScanSwapAct numObj Val
  | scan : ScanSwapAct numObj Val
  | swap (o : Fin numObj) (v : Val) : ScanSwapAct numObj Val
  deriving DecidableEq

/-- Deterministic `n`-process shared-memory algorithm supporting atomic whole-memory `scan` and
single-location `swap` over `numObj` shared locations of type `Val`. -/
structure ScanSwapAlgo (n numObj : ℕ) (Val InVal OutVal : Type) where
  -- Local process state type.
  State : Type
  -- Initial value stored in every shared location.
  initVal : Val
  -- Initial local state of process `p` given input `v`.
  initState : Fin n → InVal → State
  -- Write-once decision register (`none` if undecided).
  decided : State → Option OutVal
  -- Next atomic action poised by undecided process `p`.
  nextAct : Fin n → State → ScanSwapAct numObj Val
  -- Local transition when `nextAct p s = .none`.
  stepLocal : Fin n → State → State
  -- Local transition after atomic `scan` returning snapshot `mem`.
  stepScan : Fin n → State → (Fin numObj → Val) → State
  -- Local transition after `swap o _` returning previous contents `old`.
  stepSwap : Fin n → State → Fin numObj → Val → State
  -- Write-once decision monotonicity for local steps.
  stepLocal_decided_mono : ∀ p s v, decided s = some v → decided (stepLocal p s) = some v
  -- Write-once decision monotonicity for `scan` steps.
  stepScan_decided_mono : ∀ p s mem v, decided s = some v → decided (stepScan p s mem) = some v
  -- Write-once decision monotonicity for `swap` steps.
  stepSwap_decided_mono : ∀ p s o old v, decided s = some v → decided (stepSwap p s o old) = some v

/-- Global configuration of a `ScanSwapAlgo`. -/
@[ext]
structure ScanSwapConfig {n numObj : ℕ} {Val InVal OutVal : Type}
    (A : ScanSwapAlgo n numObj Val InVal OutVal) where
  -- Current values of all `numObj` shared memory locations.
  mem : Fin numObj → Val
  -- Current local state of each process `p`.
  procState : Fin n → A.State

/-- Initial configuration of `ScanSwapAlgo` on input `inp`. -/
def ScanSwapAlgo.initConfig {n numObj : ℕ} {Val InVal OutVal : Type}
    (A : ScanSwapAlgo n numObj Val InVal OutVal) (inp : Fin n → InVal) : ScanSwapConfig A where
  mem := fun _ => A.initVal
  procState := fun p => A.initState p (inp p)

/-- Single atomic step by process `p` in a `ScanSwapAlgo`. -/
def ScanSwapAlgo.step {n numObj : ℕ} {Val InVal OutVal : Type}
    (A : ScanSwapAlgo n numObj Val InVal OutVal) (C : ScanSwapConfig A) (p : Fin n) :
    ScanSwapConfig A :=
  match A.decided (C.procState p) with
  | some _ => C
  | none =>
    match A.nextAct p (C.procState p) with
    | .none =>
      { mem := C.mem
        procState := Function.update C.procState p (A.stepLocal p (C.procState p)) }
    | .scan =>
      { mem := C.mem
        procState := Function.update C.procState p (A.stepScan p (C.procState p) C.mem) }
    | .swap o v =>
      { mem := Function.update C.mem o v
        procState := Function.update C.procState p (A.stepSwap p (C.procState p) o (C.mem o)) }

/-- Execute a finite schedule `α : List (Fin n)` in a `ScanSwapAlgo`. -/
def ScanSwapAlgo.exec {n numObj : ℕ} {Val InVal OutVal : Type}
    (A : ScanSwapAlgo n numObj Val InVal OutVal) (C : ScanSwapConfig A) :
    List (Fin n) → ScanSwapConfig A
  | [] => C
  | p :: α => A.exec (A.step C p) α

/-- `ScanSwapAlgo.exec` on `[]` is the identity. -/
@[simp]
lemma ScanSwapAlgo.exec_nil {n numObj : ℕ} {Val InVal OutVal : Type}
    (A : ScanSwapAlgo n numObj Val InVal OutVal) (C : ScanSwapConfig A) :
    A.exec C [] = C := rfl

/-- `ScanSwapAlgo.exec` on `p :: α` steps `p` and continues. -/
@[simp]
lemma ScanSwapAlgo.exec_cons {n numObj : ℕ} {Val InVal OutVal : Type}
    (A : ScanSwapAlgo n numObj Val InVal OutVal) (C : ScanSwapConfig A)
    (p : Fin n) (α : List (Fin n)) :
    A.exec C (p :: α) = A.exec (A.step C p) α := rfl

/-- `ScanSwapAlgo.exec` distributes over schedule concatenation. -/
lemma ScanSwapAlgo.exec_append {n numObj : ℕ} {Val InVal OutVal : Type}
    (A : ScanSwapAlgo n numObj Val InVal OutVal) (C : ScanSwapConfig A)
    (α β : List (Fin n)) :
    A.exec C (α ++ β) = A.exec (A.exec C α) β := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih => exact ih (A.step C p)

/-- Reachability in a `ScanSwapAlgo`. -/
def ScanSwapAlgo.Reachable {n numObj : ℕ} {Val InVal OutVal : Type}
    (A : ScanSwapAlgo n numObj Val InVal OutVal) (C : ScanSwapConfig A) : Prop :=
  ∃ (inp : Fin n → InVal) (α : List (Fin n)), A.exec (A.initConfig inp) α = C

/-- Stepping `p` preserves distinct `q ≠ p`'s local state in `ScanSwapAlgo`. -/
lemma ScanSwapAlgo.step_procState_ne {n numObj : ℕ} {Val InVal OutVal : Type}
    (A : ScanSwapAlgo n numObj Val InVal OutVal) (C : ScanSwapConfig A)
    (p : Fin n) {q : Fin n} (hq : q ≠ p) :
    (A.step C p).procState q = C.procState q := by
  unfold ScanSwapAlgo.step
  cases A.decided (C.procState p) with
  | some _ => rfl
  | none =>
    cases A.nextAct p (C.procState p) <;> simp [Function.update_of_ne hq]

/-- Anonymity predicate for a `ScanSwapAlgo`: every component ignores process IDs. -/
structure IsAnonymousScanSwap {n numObj : ℕ} {Val InVal OutVal : Type}
    (A : ScanSwapAlgo n numObj Val InVal OutVal) : Prop where
  -- Initial local state depends only on the input value.
  initState_anon : ∀ p q v, A.initState p v = A.initState q v
  -- Next action depends only on the local state.
  nextAct_anon : ∀ p q s, A.nextAct p s = A.nextAct q s
  -- Local transition depends only on the local state.
  stepLocal_anon : ∀ p q s, A.stepLocal p s = A.stepLocal q s
  -- Scan transition depends only on the local state and memory snapshot.
  stepScan_anon : ∀ p q s mem, A.stepScan p s mem = A.stepScan q s mem
  -- Swap transition depends only on the local state, target location, and old value.
  stepSwap_anon : ∀ p q s o old, A.stepSwap p s o old = A.stepSwap q s o old

/-- Obstruction-free `ValOut`-valued consensus specification for a `ScanSwapAlgo`. -/
structure SolvesOFConsensusScanSwap {n numObj : ℕ} {MemVal OutVal : Type}
    (A : ScanSwapAlgo n numObj MemVal OutVal OutVal) : Prop where
  -- All decided values across any reachable configuration agree.
  agreement : ∀ C, A.Reachable C → ∀ p q u v,
    A.decided (C.procState p) = some u → A.decided (C.procState q) = some v → u = v
  -- Every decided value equals some process's input.
  validity : ∀ inp α p v,
    A.decided ((A.exec (A.initConfig inp) α).procState p) = some v → ∃ q, inp q = v
  -- Every process decides in a finite solo execution from any reachable configuration.
  obstructionFree : ∀ C, A.Reachable C → ∀ p,
    ∃ t : ℕ, (A.decided ((A.exec C (List.replicate t p)).procState p)).isSome

/-- Control phase of a process in `Algorithm 1` (`Section 8`). -/
inductive Alg1Phase (n : ℕ) where
  | scan
  | poisedSwap (j : Fin (n - 1))
  | done (out : Fin n)
  deriving DecidableEq

/-- Local state of a process in `Algorithm 1` (`Section 8`). -/
structure Alg1State (n : ℕ) where
  -- Current lap estimate `ℓ_v` for each value `v : Fin n`.
  ell : Fin n → ℕ
  -- Cached vector values `(a_1, ..., a_{n-1})` from the last scan.
  a : Fin (n - 1) → (Fin n → ℕ)
  -- Value returned by the last swap (`0` initially).
  s : Fin n → ℕ
  -- Control phase inside the scan/swap loop.
  phase : Alg1Phase n

/-- Line 5 of `Algorithm 1` (`[EllenGS16-E6]` `1 ≤ j ≤ n - 1`): coordinatewise maximum of
`ell`, `s`, and `{a_j : j : Fin (n - 1)}`. -/
def alg1UpdateEll (n : ℕ) (ell s : Fin n → ℕ) (a : Fin (n - 1) → Fin n → ℕ) : Fin n → ℕ :=
  fun v => max (max (ell v) (s v)) (finMax (fun j => a j v))

/-- Lines 4–12 of `Algorithm 1` executed immediately upon completing a scan returning `mem`. -/
def alg1AfterScan (n : ℕ) (hn : 2 ≤ n) (st : Alg1State n) (mem : Fin (n - 1) → Fin n → ℕ) :
    Alg1State n :=
  let ell1 := alg1UpdateEll n st.ell st.s mem
  let vStar := pickMaxIdx (by omega) ell1
  if allBufMatch mem ell1 then
    if hasLeadTwo ell1 vStar then
      { ell := ell1, a := mem, s := st.s, phase := .done vStar }
    else
      let ell2 := Function.update ell1 vStar (ell1 vStar + 1)
      { ell := ell2, a := mem, s := st.s, phase := .poisedSwap ⟨0, by omega⟩ }
  else
    { ell := ell1, a := mem, s := st.s, phase := .poisedSwap (firstMismatchBuf hn mem ell1) }

private lemma alg1AfterScan_ell_ge (n : ℕ) (hn : 2 ≤ n) (st : Alg1State n)
    (mem : Fin (n - 1) → Fin n → ℕ) (v : Fin n) :
    alg1UpdateEll n st.ell st.s mem v ≤ (alg1AfterScan n hn st mem).ell v := by
  unfold alg1AfterScan; dsimp only
  split_ifs <;> dsimp only
  · exact le_rfl
  · by_cases hv : v = pickMaxIdx (by omega) (alg1UpdateEll n st.ell st.s mem)
    · rw [hv, Function.update_self]; exact Nat.le_succ _
    · rw [Function.update_of_ne hv]
  · exact le_rfl

private lemma alg1AfterScan_ell_strict {n : ℕ} (hn : 2 ≤ n) (st : Alg1State n)
    (mem : Fin (n - 1) → Fin n → ℕ) {v : Fin n}
    (hlt : alg1UpdateEll n st.ell st.s mem v < (alg1AfterScan n hn st mem).ell v) :
    (alg1AfterScan n hn st mem).ell v = alg1UpdateEll n st.ell st.s mem v + 1 ∧
    (∀ v' : Fin n, v' ≠ v →
      (alg1AfterScan n hn st mem).ell v' = alg1UpdateEll n st.ell st.s mem v') ∧
    (∀ v' : Fin n, alg1UpdateEll n st.ell st.s mem v' ≤ alg1UpdateEll n st.ell st.s mem v) ∧
    (∀ j' : Fin (n - 1), mem j' = alg1UpdateEll n st.ell st.s mem) := by
  unfold alg1AfterScan at hlt ⊢; dsimp only at hlt ⊢
  split_ifs at hlt ⊢ with hmatch hlead <;> dsimp only at hlt ⊢
  · exact absurd hlt (Nat.lt_irrefl _)
  · let ell1 := alg1UpdateEll n st.ell st.s mem
    let vStar := pickMaxIdx (by omega) ell1
    have hv : v = vStar := by
      by_contra hne
      change ell1 v < Function.update ell1 vStar (ell1 vStar + 1) v at hlt
      rw [Function.update_of_ne hne] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
    have hall : ∀ j', mem j' = ell1 := (allBufMatch_iff mem ell1).mp hmatch
    refine ⟨?_, ?_, ?_, hall⟩
    · rw [hv, Function.update_self]
    · intro v' hv'; rw [Function.update_of_ne (fun h => hv' (h.trans hv.symm))]
    · intro v'; rw [hv]; change ell1 v' ≤ ell1 vStar
      rw [pickMaxIdx_eq (by omega) ell1]; exact le_finMax ell1 v'
  · exact absurd hlt (Nat.lt_irrefl _)

/-- Anonymous `{scan, swap}` `Algorithm 1` over `n - 1` locations (`[EllenGS16-E6]`, `n ≥ 2`). -/
@[reducible] def alg1ScanSwap (n : ℕ) (hn : 2 ≤ n) :
    ScanSwapAlgo n (n - 1) (Fin n → ℕ) (Fin n) (Fin n) where
  State := Alg1State n
  initVal := fun _ => 0
  initState := fun _ x =>
    { ell := fun v => if v = x then 1 else 0
      a := fun _ _ => 0
      s := fun _ => 0
      phase := .scan }
  decided := fun st => match st.phase with | .done out => some out | _ => none
  nextAct := fun _ st =>
    match st.phase with
    | .scan => .scan
    | .poisedSwap j => .swap j st.ell
    | .done _ => .none
  stepLocal := fun _ st => st
  stepScan := fun _ st mem =>
    match st.phase with
    | .scan => alg1AfterScan n hn st mem
    | _ => st
  stepSwap := fun _ st _ old =>
    match st.phase with
    | .poisedSwap _ => { ell := st.ell, a := st.a, s := old, phase := .scan }
    | _ => st
  stepLocal_decided_mono := fun _ _ _ hv => hv
  stepScan_decided_mono := fun _ st _ _ hv => by
    cases hph : st.phase <;> simp_all
  stepSwap_decided_mono := fun _ st _ _ _ hv => by
    cases hph : st.phase <;> simp_all

/-- `alg1ScanSwap` is genuinely anonymous (`Theorem 8.8`). -/
theorem alg1ScanSwap_anonymous (n : ℕ) (hn : 2 ≤ n) :
    IsAnonymousScanSwap (alg1ScanSwap n hn) where
  initState_anon := fun _ _ _ => rfl
  nextAct_anon := fun _ _ _ => rfl
  stepLocal_anon := fun _ _ _ => rfl
  stepScan_anon := fun _ _ _ _ => rfl
  stepSwap_anon := fun _ _ _ _ _ => rfl

/-- Configuration of `alg1ScanSwap` after executing the first `t` steps of `α`. -/
def cfgAt {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) (t : ℕ) :
    ScanSwapConfig (alg1ScanSwap n hn) :=
  (alg1ScanSwap n hn).exec ((alg1ScanSwap n hn).initConfig inp) (α.take t)

/-- Relation between `cfgAt (t + 1)` and `cfgAt t` for `t < α.length`. -/
lemma cfgAt_succ {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {t : ℕ} (ht : t < α.length) :
    cfgAt hn inp α (t + 1) = (alg1ScanSwap n hn).step (cfgAt hn inp α t) (α[t]'ht) := by
  unfold cfgAt
  rw [List.take_succ_eq_append_getElem ht, ScanSwapAlgo.exec_append, ScanSwapAlgo.exec_cons,
    ScanSwapAlgo.exec_nil]

private lemma alg1ScanSwap_step_done {n : ℕ} (hn : 2 ≤ n)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) {p : Fin n} {out : Fin n}
    (hph : (C.procState p).phase = .done out) :
    (alg1ScanSwap n hn).step C p = C := by
  unfold ScanSwapAlgo.step; dsimp only [alg1ScanSwap]; rw [hph]

private lemma alg1ScanSwap_step_poisedSwap {n : ℕ} (hn : 2 ≤ n)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) {p : Fin n} {j : Fin (n - 1)}
    (hph : (C.procState p).phase = .poisedSwap j) :
    (alg1ScanSwap n hn).step C p =
      { mem := Function.update C.mem j (C.procState p).ell
        procState := Function.update C.procState p
          { ell := (C.procState p).ell, a := (C.procState p).a,
            s := C.mem j, phase := .scan } } := by
  unfold ScanSwapAlgo.step; dsimp only [alg1ScanSwap]; rw [hph]

private lemma alg1ScanSwap_step_scan {n : ℕ} (hn : 2 ≤ n)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) {p : Fin n}
    (hph : (C.procState p).phase = .scan) :
    (alg1ScanSwap n hn).step C p =
      { mem := C.mem
        procState := Function.update C.procState p (alg1AfterScan n hn (C.procState p) C.mem) } := by
  unfold ScanSwapAlgo.step; dsimp only [alg1ScanSwap]; rw [hph]

/-- Step `t < α.length` executes a `scan` by `α[t]`. -/
def IsScanStep {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) (t : ℕ) : Prop :=
  ∃ ht : t < α.length, ((cfgAt hn inp α t).procState (α[t]'ht)).phase = .scan

/-- Step `t < α.length` executes a `swap` on register `j` by `α[t]`. -/
def IsSwapStep {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    (t : ℕ) (j : Fin (n - 1)) : Prop :=
  ∃ ht : t < α.length, ((cfgAt hn inp α t).procState (α[t]'ht)).phase = .poisedSwap j

/-- Vector `ℓ(S)` computed on line 5 immediately after scan step `t`. -/
def scanEll {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) (t : ℕ) :
    Fin n → ℕ :=
  if ht : t < α.length then
    let st := (cfgAt hn inp α t).procState (α[t]'ht)
    alg1UpdateEll n st.ell st.s (cfgAt hn inp α t).mem
  else fun _ => 0

/-- Vector contents `a_j(S)` observed from location `j` during scan step `t`. -/
def scanMem {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) (t : ℕ) :
    Fin (n - 1) → (Fin n → ℕ) :=
  (cfgAt hn inp α t).mem

/-- Vector `ℓ(U)` swapped into shared memory at swap step `t`. -/
def swapEll {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) (t : ℕ) :
    Fin n → ℕ :=
  if ht : t < α.length then ((cfgAt hn inp α t).procState (α[t]'ht)).ell else fun _ => 0

private lemma scanEll_eq {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {t : ℕ} (ht : t < α.length) :
    scanEll hn inp α t = alg1UpdateEll n ((cfgAt hn inp α t).procState (α[t]'ht)).ell
      ((cfgAt hn inp α t).procState (α[t]'ht)).s (cfgAt hn inp α t).mem := by
  unfold scanEll; split_ifs; rfl

private lemma isSwapStep_inj {n : ℕ} {hn : 2 ≤ n} {inp : Fin n → Fin n} {α : List (Fin n)}
    {t : ℕ} {j₁ j₂ : Fin (n - 1)} (h1 : IsSwapStep hn inp α t j₁)
    (h2 : IsSwapStep hn inp α t j₂) : j₁ = j₂ :=
  Alg1Phase.poisedSwap.inj (h1.2.symm.trans h2.2)

private lemma isScanStep_ne_isSwapStep {n : ℕ} {hn : 2 ≤ n} {inp : Fin n → Fin n}
    {α : List (Fin n)} {t : ℕ} {j : Fin (n - 1)}
    (h1 : IsScanStep hn inp α t) (h2 : IsSwapStep hn inp α t j) : False := by
  have heq : Alg1Phase.scan = Alg1Phase.poisedSwap j := h1.2.symm.trans h2.2
  cases heq

private lemma ell_le_alg1UpdateEll (n : ℕ) (ell s : Fin n → ℕ) (a : Fin (n - 1) → Fin n → ℕ)
    (v : Fin n) : ell v ≤ alg1UpdateEll n ell s a v :=
  le_trans (le_max_left _ _) (le_max_left _ _)

private lemma s_le_alg1UpdateEll (n : ℕ) (ell s : Fin n → ℕ) (a : Fin (n - 1) → Fin n → ℕ)
    (v : Fin n) : s v ≤ alg1UpdateEll n ell s a v :=
  le_trans (le_max_right _ _) (le_max_left _ _)

private lemma mem_le_alg1UpdateEll (n : ℕ) (ell s : Fin n → ℕ) (a : Fin (n - 1) → Fin n → ℕ)
    (j : Fin (n - 1)) (v : Fin n) : a j v ≤ alg1UpdateEll n ell s a v :=
  le_trans (le_finMax (fun j' => a j' v) j) (le_max_right _ _)

/-- Monotonicity of local `ell` across a single step in `alg1ScanSwap`. -/
private lemma alg1_step_ell_mono {n : ℕ} (hn : 2 ≤ n)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) (p q : Fin n) (v : Fin n) :
    (C.procState q).ell v ≤ (((alg1ScanSwap n hn).step C p).procState q).ell v := by
  by_cases hqp : q = p
  · subst hqp
    unfold ScanSwapAlgo.step; dsimp only [alg1ScanSwap]
    cases hph : (C.procState q).phase with
    | done _ => simp
    | poisedSwap _ => simp [Function.update_self]
    | scan =>
      simp only [Function.update_self, alg1AfterScan]
      split_ifs
      · exact ell_le_alg1UpdateEll _ _ _ _ _
      · dsimp only
        by_cases hv : v = pickMaxIdx (by omega)
            (alg1UpdateEll n (C.procState q).ell (C.procState q).s C.mem)
        · rw [hv, Function.update_self]
          exact le_trans (ell_le_alg1UpdateEll _ _ _ _ _) (Nat.le_succ _)
        · rw [Function.update_of_ne hv]
          exact ell_le_alg1UpdateEll _ _ _ _ _
      · exact ell_le_alg1UpdateEll _ _ _ _ _
  · rw [ScanSwapAlgo.step_procState_ne _ C p hqp]

/-- Monotonicity of `ell` between any two step indices `t₁ ≤ t₂`. -/
private lemma cfgAt_ell_mono {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ α.length) (p v : Fin n) :
    ((cfgAt hn inp α t₁).procState p).ell v ≤ ((cfgAt hn inp α t₂).procState p).ell v := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ k ih =>
    by_cases hle : t₁ ≤ k
    · have hk : k < α.length := by omega
      rw [cfgAt_succ hn inp α hk]
      exact le_trans (ih hle (Nat.le_of_lt hk)) (alg1_step_ell_mono hn _ _ p v)
    · have heq : t₁ = k + 1 := by omega
      subst heq; exact le_rfl

/-- Active steps of process `p` alternate `scan` and `poisedSwap`, so every `poisedSwap` step
`t_U` is preceded by a `scan` step `t_S < t_U` by the same process `p` with no intervening active
steps of `p` (`Observation 8.1`). -/
theorem obs81_scanSwap {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {t_U : ℕ} {j : Fin (n - 1)} (hU : IsSwapStep hn inp α t_U j) :
    ∃ t_S : ℕ, ∃ htS : t_S < t_U,
      α[t_S]'(lt_trans htS hU.1) = α[t_U]'hU.1 ∧
      IsScanStep hn inp α t_S ∧
      (∀ t, t_S < t → t < t_U → ∀ ht : t < α.length, α[t]'ht ≠ α[t_U]'hU.1) ∧
      (∀ v : Fin n, scanEll hn inp α t_S v ≤ swapEll hn inp α t_U v) ∧
      (∀ v : Fin n, scanEll hn inp α t_S v < swapEll hn inp α t_U v →
        swapEll hn inp α t_U v = scanEll hn inp α t_S v + 1 ∧
        (∀ v' : Fin n, v' ≠ v → swapEll hn inp α t_U v' = scanEll hn inp α t_S v') ∧
        (∀ v' : Fin n, scanEll hn inp α t_S v' ≤ scanEll hn inp α t_S v) ∧
        (∀ j' : Fin (n - 1), scanMem hn inp α t_S j' = scanEll hn inp α t_S)) := by
  rcases hU with ⟨htU, hphU⟩
  let p := α[t_U]'htU
  have hex : ∃ t < t_U, ∃ ht : t < α.length, α[t]'ht = p ∧
      ((cfgAt hn inp α t).procState p).phase ≠ .poisedSwap j := by
    by_contra hno
    push Not at hno
    have hinv : ∀ k ≤ t_U,
        ((cfgAt hn inp α k).procState p).phase = .scan ∨
        ∃ t' < k, ∃ ht' : t' < α.length, α[t']'ht' = p ∧
          ((cfgAt hn inp α t').procState p).phase ≠ .poisedSwap j := by
      intro k hk
      induction k with
      | zero => left; rfl
      | succ k ih =>
        rcases ih (by omega) with hsc | hprev
        · by_cases hkp : α[k]'(by omega) = p
          · rw [cfgAt_succ hn inp α (by omega)]
            unfold ScanSwapAlgo.step; dsimp only [alg1ScanSwap]
            rw [hkp, hsc]
            dsimp only [alg1AfterScan]
            split_ifs
            · right; refine ⟨k, Nat.lt_succ_self k, by omega, hkp, by rw [hsc]; simp⟩
            · right; refine ⟨k, Nat.lt_succ_self k, by omega, hkp, by rw [hsc]; simp⟩
            · right; refine ⟨k, Nat.lt_succ_self k, by omega, hkp, by rw [hsc]; simp⟩
          · left; rw [cfgAt_succ hn inp α (by omega),
              ScanSwapAlgo.step_procState_ne _ _ _ (Ne.symm hkp), hsc]
        · rcases hprev with ⟨t', ht', hlt', htp, hne⟩
          exact Or.inr ⟨t', Nat.lt_succ_of_lt ht', hlt', htp, hne⟩
    rcases hinv t_U le_rfl with hsc | ⟨t', ht', hlt', htp, hne⟩
    · change ((cfgAt hn inp α t_U).procState p).phase = .poisedSwap j at hphU
      rw [hsc] at hphU; cases hphU
    · exact absurd (hno t' ht' hlt' htp) hne
  have hexP : ∃ t < t_U, ∃ ht : t < α.length, α[t]'ht = p := by
    rcases hex with ⟨t, ht, hlen, htp, _⟩
    exact ⟨t, ht, hlen, htp⟩
  let P : ℕ → Prop := fun d => d < t_U ∧ ∃ ht : t_U - 1 - d < α.length,
    α[t_U - 1 - d]'ht = p
  have hP_ex : ∃ d, P d := by
    rcases hexP with ⟨t, ht, hlen, htp⟩
    refine ⟨t_U - 1 - t, by omega, by omega, ?_⟩
    simpa [show t_U - 1 - (t_U - 1 - t) = t by omega] using htp
  obtain ⟨d, hd_lt, ⟨_, hd_eq⟩, hd_min⟩ :
      ∃ d, d < t_U ∧ (∃ ht : t_U - 1 - d < α.length, α[t_U - 1 - d]'ht = p) ∧
        ∀ d', d' < d → ¬ P d' := by
    obtain ⟨ht, heq⟩ := (Nat.find_spec hP_ex).2
    exact ⟨Nat.find hP_ex, (Nat.find_spec hP_ex).1, ⟨ht, heq⟩,
      fun _ h => Nat.find_min hP_ex h⟩
  let t_S := t_U - 1 - d
  have htS_lt : t_S < t_U := by dsimp [t_S]; omega
  have htS_len : t_S < α.length := lt_trans htS_lt htU
  have htS_p : α[t_S]'htS_len = p := hd_eq
  have hno_between : ∀ t, t_S < t → t < t_U → ∀ ht : t < α.length, α[t]'ht ≠ p := by
    intro t ht1 ht2 ht heq
    have hd' : t_U - 1 - t < d := by dsimp [t_S] at ht1; omega
    apply hd_min _ hd'
    refine ⟨by omega, by omega, ?_⟩
    simpa [show t_U - 1 - (t_U - 1 - t) = t by omega] using heq
  have hstate_eq : (cfgAt hn inp α t_U).procState p = (cfgAt hn inp α (t_S + 1)).procState p := by
    have haux : ∀ k, t_S + 1 ≤ k → k ≤ t_U →
        (cfgAt hn inp α k).procState p = (cfgAt hn inp α (t_S + 1)).procState p := by
      intro k hk1 hk2
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hkeq : k = t_S
        · subst hkeq; rfl
        · have hk_ge : t_S + 1 ≤ k := by omega
          have hk_lt : k < t_U := by omega
          have hk_len : k < α.length := lt_trans hk_lt htU
          rw [cfgAt_succ hn inp α hk_len,
            ScanSwapAlgo.step_procState_ne _ _ _ (Ne.symm (hno_between k (by omega) hk_lt hk_len))]
          exact ih hk_ge (Nat.le_of_lt hk_lt)
    exact haux t_U htS_lt le_rfl
  have hphS : ((cfgAt hn inp α t_S).procState p).phase = .scan := by
    rw [cfgAt_succ hn inp α htS_len] at hstate_eq
    unfold ScanSwapAlgo.step at hstate_eq; dsimp only [alg1ScanSwap] at hstate_eq
    rw [htS_p] at hstate_eq
    have hphU' : ((cfgAt hn inp α t_U).procState p).phase = .poisedSwap j := hphU
    cases hph0 : ((cfgAt hn inp α t_S).procState p).phase with
    | scan => rfl
    | done _ =>
      rw [hph0] at hstate_eq; rw [hstate_eq, hph0] at hphU'; cases hphU'
    | poisedSwap _ =>
      rw [hph0] at hstate_eq; simp only [Function.update_self] at hstate_eq
      rw [hstate_eq] at hphU'; cases hphU'
  have hst_U : (cfgAt hn inp α t_U).procState p =
      alg1AfterScan n hn ((cfgAt hn inp α t_S).procState p) (cfgAt hn inp α t_S).mem := by
    rw [hstate_eq, cfgAt_succ hn inp α htS_len]
    unfold ScanSwapAlgo.step; dsimp only [alg1ScanSwap]
    rw [htS_p, hphS]; simp [Function.update_self]
  refine ⟨t_S, htS_lt, htS_p, ⟨htS_len, by rw [htS_p]; exact hphS⟩, hno_between, ?_, ?_⟩
  · intro v
    rw [scanEll_eq hn inp α htS_len, htS_p, show swapEll hn inp α t_U v =
        ((cfgAt hn inp α t_U).procState p).ell v by simp [swapEll, htU, p], hst_U]
    exact alg1AfterScan_ell_ge n hn ((cfgAt hn inp α t_S).procState p)
      (cfgAt hn inp α t_S).mem v
  · intro v hlt
    have hse : scanEll hn inp α t_S =
        alg1UpdateEll n ((cfgAt hn inp α t_S).procState p).ell
          ((cfgAt hn inp α t_S).procState p).s (cfgAt hn inp α t_S).mem := by
      rw [scanEll_eq hn inp α htS_len, htS_p]
    have hwe : swapEll hn inp α t_U = ((cfgAt hn inp α t_U).procState p).ell := by
      simp [swapEll, htU, p]
    rw [hse, hwe, hst_U] at hlt ⊢
    obtain ⟨h1, h2, h3, h4⟩ := alg1AfterScan_ell_strict hn
      ((cfgAt hn inp α t_S).procState p) (cfgAt hn inp α t_S).mem hlt
    exact ⟨h1, h2, h3, fun j' => by simpa [scanMem] using h4 j'⟩

/-- **Counterexample (`[EllenGS16-P2-1]`):** Published `Lemma 8.2` is false at `ℓ_v(S) = 1`:
on Step 0 of `n = 2` with `inp = ![0, 1]`, process `0` performs scan `S` with `ℓ_0(S) = 1 > 0`,
with zero prior scans (`¬ ∃ t_T < 0, ...`). -/
theorem erratum_P2_1_lemma82_at_ell_1 :
    let inp : Fin 2 → Fin 2 := ![0, 1]
    let α : List (Fin 2) := [0]
    IsScanStep (by decide : 2 ≤ 2) inp α 0 ∧
    0 < scanEll (by decide : 2 ≤ 2) inp α 0 0 ∧
    ¬ ∃ t_T < 0, IsScanStep (by decide : 2 ≤ 2) inp α t_T := by
  refine ⟨⟨by decide, rfl⟩, ?_, fun ⟨t_T, ht, _⟩ => by omega⟩
  decide

private def maxCoordAt {n : ℕ} (hn : 2 ≤ n)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) (v : Fin n) : ℕ :=
  max (finMax (fun j => C.mem j v))
    (finMax (fun p => max ((C.procState p).ell v) ((C.procState p).s v)))

private lemma maxCoordAt_init {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (v : Fin n) :
    maxCoordAt hn ((alg1ScanSwap n hn).initConfig inp) v ≤ 1 := by
  unfold maxCoordAt
  refine max_le (finMax_le _ fun _ => by simp [ScanSwapAlgo.initConfig, alg1ScanSwap]) ?_
  refine finMax_le _ fun _ => max_le ?_ (by simp [ScanSwapAlgo.initConfig, alg1ScanSwap])
  simp only [ScanSwapAlgo.initConfig, alg1ScanSwap]
  split_ifs <;> omega

private lemma le_maxCoordAt_mem {n : ℕ} (hn : 2 ≤ n)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) (j : Fin (n - 1)) (v : Fin n) :
    C.mem j v ≤ maxCoordAt hn C v :=
  le_trans (le_finMax (fun j' => C.mem j' v) j) (le_max_left _ _)

private lemma le_maxCoordAt_ell {n : ℕ} (hn : 2 ≤ n)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) (q v : Fin n) :
    (C.procState q).ell v ≤ maxCoordAt hn C v :=
  le_trans (le_max_left ((C.procState q).ell v) ((C.procState q).s v))
    (le_trans (le_finMax (fun p => max ((C.procState p).ell v) ((C.procState p).s v)) q)
      (le_max_right _ _))

private lemma le_maxCoordAt_s {n : ℕ} (hn : 2 ≤ n)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) (q v : Fin n) :
    (C.procState q).s v ≤ maxCoordAt hn C v :=
  le_trans (le_max_right ((C.procState q).ell v) ((C.procState q).s v))
    (le_trans (le_finMax (fun p => max ((C.procState p).ell v) ((C.procState p).s v)) q)
      (le_max_right _ _))

private lemma maxCoordAt_step_le {n : ℕ} (hn : 2 ≤ n)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) (p v : Fin n) :
    maxCoordAt hn ((alg1ScanSwap n hn).step C p) v ≤ maxCoordAt hn C v + 1 := by
  have hm_mem : ∀ j, C.mem j v ≤ maxCoordAt hn C v := fun j => le_maxCoordAt_mem hn C j v
  have hm_ell : ∀ q, (C.procState q).ell v ≤ maxCoordAt hn C v := fun q => le_maxCoordAt_ell hn C q v
  have hm_s : ∀ q, (C.procState q).s v ≤ maxCoordAt hn C v := fun q => le_maxCoordAt_s hn C q v
  cases hph : (C.procState p).phase with
  | done out =>
    rw [alg1ScanSwap_step_done hn C hph]; exact Nat.le_succ _
  | poisedSwap j =>
    rw [alg1ScanSwap_step_poisedSwap hn C hph]
    unfold maxCoordAt
    refine max_le (finMax_le _ fun j' => ?_) (finMax_le _ fun q => ?_)
    · by_cases hj : j' = j
      · subst hj; simp only [Function.update_self]; exact le_trans (hm_ell p) (Nat.le_succ _)
      · simp only [Function.update_of_ne hj]; exact le_trans (hm_mem j') (Nat.le_succ _)
    · by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self]
        exact max_le (le_trans (hm_ell q) (Nat.le_succ _)) (le_trans (hm_mem j) (Nat.le_succ _))
      · simp only [Function.update_of_ne hqp]
        exact max_le (le_trans (hm_ell q) (Nat.le_succ _)) (le_trans (hm_s q) (Nat.le_succ _))
  | scan =>
    rw [alg1ScanSwap_step_scan hn C hph]
    unfold maxCoordAt
    have hupd_le : alg1UpdateEll n (C.procState p).ell (C.procState p).s C.mem v ≤
        maxCoordAt hn C v :=
      max_le (max_le (hm_ell p) (hm_s p)) (finMax_le _ hm_mem)
    refine max_le (finMax_le _ fun j' => le_trans (hm_mem j') (Nat.le_succ _))
      (finMax_le _ fun q => ?_)
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self, alg1AfterScan]
      split_ifs <;> dsimp only
      · exact max_le (le_trans hupd_le (Nat.le_succ _)) (le_trans (hm_s q) (Nat.le_succ _))
      · refine max_le ?_ (le_trans (hm_s q) (Nat.le_succ _))
        by_cases hv : v = pickMaxIdx (by omega)
            (alg1UpdateEll n (C.procState q).ell (C.procState q).s C.mem)
        · rw [hv, Function.update_self, ← hv]; exact Nat.succ_le_succ hupd_le
        · rw [Function.update_of_ne hv]; exact le_trans hupd_le (Nat.le_succ _)
      · exact max_le (le_trans hupd_le (Nat.le_succ _)) (le_trans (hm_s q) (Nat.le_succ _))
    · simp only [Function.update_of_ne hqp]
      exact max_le (le_trans (hm_ell q) (Nat.le_succ _)) (le_trans (hm_s q) (Nat.le_succ _))

/-- **Repaired `Lemma 8.2` (`[EllenGS16-P2-1]`):** For any scan step `S` and `v : Fin n`, if
`2 ≤ ℓ_v(S)`, then there exists a strictly prior scan step `T` returning the exact vector
`ℓ(T)` from every shared location with `ℓ_v(T) = ℓ_v(S) - 1` and `∀ v', ℓ_{v'}(T) ≤ ℓ_v(T)`. -/
theorem lemma82_repaired {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {t_S : ℕ} (hS : IsScanStep hn inp α t_S) {v : Fin n} (hge : 2 ≤ scanEll hn inp α t_S v) :
    ∃ t_T : ℕ, t_T < t_S ∧
      IsScanStep hn inp α t_T ∧
      (∀ j : Fin (n - 1), scanMem hn inp α t_T j = scanEll hn inp α t_T) ∧
      scanEll hn inp α t_T v = scanEll hn inp α t_S v - 1 ∧
      ∀ v' : Fin n, scanEll hn inp α t_T v' ≤ scanEll hn inp α t_T v := by
  let k := scanEll hn inp α t_S v
  have hk_ge : 2 ≤ k := hge
  have hk_at_S : k ≤ maxCoordAt hn (cfgAt hn inp α t_S) v := by
    rcases hS with ⟨htS, _⟩
    have hse : k = alg1UpdateEll n ((cfgAt hn inp α t_S).procState (α[t_S]'htS)).ell
        ((cfgAt hn inp α t_S).procState (α[t_S]'htS)).s (cfgAt hn inp α t_S).mem v := by
      rw [show k = scanEll hn inp α t_S v from rfl, scanEll_eq hn inp α htS]
    rw [hse]
    refine max_le (max_le ?_ ?_) (finMax_le _ fun j => ?_)
    · exact le_maxCoordAt_ell hn (cfgAt hn inp α t_S) (α[t_S]'htS) v
    · exact le_maxCoordAt_s hn (cfgAt hn inp α t_S) (α[t_S]'htS) v
    · exact le_maxCoordAt_mem hn (cfgAt hn inp α t_S) j v
  have h0_lt : maxCoordAt hn (cfgAt hn inp α 0) v < k :=
    lt_of_le_of_lt (maxCoordAt_init hn inp v) (by omega)
  obtain ⟨t_T, htT_lt, hlo, hhi⟩ :=
    exists_last_pred_before (fun t => maxCoordAt hn (cfgAt hn inp α t) v < k) t_S h0_lt
      (Nat.not_lt_of_ge hk_at_S)
  have htT_len : t_T < α.length := lt_trans htT_lt hS.1
  let C_T := cfgAt hn inp α t_T
  let p := α[t_T]'htT_len
  have hk_lt_next : k ≤ maxCoordAt hn (cfgAt hn inp α (t_T + 1)) v := Nat.le_of_not_lt hhi
  have hm_mem : ∀ j, C_T.mem j v < k := fun j =>
    lt_of_le_of_lt (le_maxCoordAt_mem hn C_T j v) hlo
  have hm_ell : ∀ q, (C_T.procState q).ell v < k := fun q =>
    lt_of_le_of_lt (le_maxCoordAt_ell hn C_T q v) hlo
  have hm_s : ∀ q, (C_T.procState q).s v < k := fun q =>
    lt_of_le_of_lt (le_maxCoordAt_s hn C_T q v) hlo
  rw [cfgAt_succ hn inp α htT_len] at hk_lt_next
  cases hph : (C_T.procState p).phase with
  | done _ =>
    exfalso
    rw [alg1ScanSwap_step_done hn C_T hph] at hk_lt_next
    exact absurd hlo (Nat.not_lt_of_ge hk_lt_next)
  | poisedSwap j =>
    exfalso
    rw [alg1ScanSwap_step_poisedSwap hn C_T hph] at hk_lt_next
    have hlt' : maxCoordAt hn {
        mem := Function.update C_T.mem j (C_T.procState p).ell
        procState := Function.update C_T.procState p
          { ell := (C_T.procState p).ell, a := (C_T.procState p).a,
            s := C_T.mem j, phase := .scan } } v < k := by
      unfold maxCoordAt
      refine max_lt (finMax_lt _ (by omega) fun j' => ?_) (finMax_lt _ (by omega) fun q => ?_)
      · by_cases hj : j' = j
        · subst hj; simp only [Function.update_self]; exact hm_ell p
        · simp only [Function.update_of_ne hj]; exact hm_mem j'
      · by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]; exact max_lt (hm_ell p) (hm_mem j)
        · simp only [Function.update_of_ne hqp]; exact max_lt (hm_ell q) (hm_s q)
    exact absurd hlt' (Nat.not_lt_of_ge hk_lt_next)
  | scan =>
    let ell1 := alg1UpdateEll n (C_T.procState p).ell (C_T.procState p).s C_T.mem
    have hell1_lt : ell1 v < k :=
      max_lt (max_lt (hm_ell p) (hm_s p)) (finMax_lt _ (by omega) hm_mem)
    have hall : allBufMatch C_T.mem ell1 = true := by
      by_contra hf
      have hff : allBufMatch C_T.mem ell1 = false := Bool.eq_false_iff.mpr hf
      have hlt_step : maxCoordAt hn ((alg1ScanSwap n hn).step C_T p) v < k := by
        rw [alg1ScanSwap_step_scan hn C_T hph]
        unfold maxCoordAt alg1AfterScan; dsimp only
        rw [show alg1UpdateEll n (C_T.procState p).ell (C_T.procState p).s C_T.mem = ell1 from rfl]
        simp only [hff, Bool.false_eq_true, ↓reduceIte]
        refine max_lt (finMax_lt _ (by omega) hm_mem) (finMax_lt _ (by omega) fun q => ?_)
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]; exact max_lt hell1_lt (hm_s p)
        · simp only [Function.update_of_ne hqp]; exact max_lt (hm_ell q) (hm_s q)
      exact absurd hlt_step (Nat.not_lt_of_ge hk_lt_next)
    have hnot_lead : hasLeadTwo ell1 (pickMaxIdx (by omega) ell1) = false := by
      by_contra ht
      have htt : hasLeadTwo ell1 (pickMaxIdx (by omega) ell1) = true := by simpa using ht
      have hlt_step : maxCoordAt hn ((alg1ScanSwap n hn).step C_T p) v < k := by
        rw [alg1ScanSwap_step_scan hn C_T hph]
        unfold maxCoordAt alg1AfterScan; dsimp only
        rw [show alg1UpdateEll n (C_T.procState p).ell (C_T.procState p).s C_T.mem = ell1 from rfl]
        simp only [hall, htt, ↓reduceIte]
        refine max_lt (finMax_lt _ (by omega) hm_mem) (finMax_lt _ (by omega) fun q => ?_)
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]; exact max_lt hell1_lt (hm_s p)
        · simp only [Function.update_of_ne hqp]; exact max_lt (hm_ell q) (hm_s q)
      exact absurd hlt_step (Nat.not_lt_of_ge hk_lt_next)
    have hv_eq : v = pickMaxIdx (by omega) ell1 := by
      by_contra hvne
      have hlt_step : maxCoordAt hn ((alg1ScanSwap n hn).step C_T p) v < k := by
        rw [alg1ScanSwap_step_scan hn C_T hph]
        unfold maxCoordAt alg1AfterScan; dsimp only
        rw [show alg1UpdateEll n (C_T.procState p).ell (C_T.procState p).s C_T.mem = ell1 from rfl]
        simp only [hall, hnot_lead, Bool.false_eq_true, ↓reduceIte]
        refine max_lt (finMax_lt _ (by omega) hm_mem) (finMax_lt _ (by omega) fun q => ?_)
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self, Function.update_of_ne hvne]
          exact max_lt hell1_lt (hm_s p)
        · simp only [Function.update_of_ne hqp]; exact max_lt (hm_ell q) (hm_s q)
      exact absurd hlt_step (Nat.not_lt_of_ge hk_lt_next)
    have hkeq : ell1 v + 1 = k := by
      have hk_le : k ≤ ell1 v + 1 := by
        by_contra hlt_k
        have hlt_e : ell1 v + 1 < k := Nat.lt_of_not_ge hlt_k
        have hlt_step : maxCoordAt hn ((alg1ScanSwap n hn).step C_T p) v < k := by
          rw [alg1ScanSwap_step_scan hn C_T hph]
          unfold maxCoordAt alg1AfterScan; dsimp only
          rw [show alg1UpdateEll n (C_T.procState p).ell (C_T.procState p).s C_T.mem = ell1 from rfl]
          simp only [hall, hnot_lead, Bool.false_eq_true, ↓reduceIte]
          refine max_lt (finMax_lt _ (by omega) hm_mem) (finMax_lt _ (by omega) fun q => ?_)
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self]; rw [← hv_eq, Function.update_self]
            exact max_lt hlt_e (hm_s p)
          · simp only [Function.update_of_ne hqp]; exact max_lt (hm_ell q) (hm_s q)
        exact absurd hlt_step (Nat.not_lt_of_ge hk_lt_next)
      omega
    have hse_T : scanEll hn inp α t_T = ell1 := scanEll_eq hn inp α htT_len
    refine ⟨t_T, htT_lt, ⟨htT_len, hph⟩, fun j => ?_, ?_, fun v' => ?_⟩
    · simp only [scanMem, hse_T]; exact (allBufMatch_iff _ _).mp hall j
    · simp only [hse_T]; change ell1 v = k - 1; omega
    · simp only [hse_T]; rw [hv_eq, pickMaxIdx_eq (by omega) ell1]; exact le_finMax ell1 v'

/-- **Counterexample (`[EllenGS16-P2-2]`):** Published `Lemma 8.3` is false without requiring `S`
to match `ℓ(S)`: on `n = 2`, `inp = ![0, 1]`, schedule `[0, 1]`, scan `0` sees `(0, 0)` on all
shared locations (`n - 1 = 1`), yet scan `1` has `ℓ_0(T) = 0 < 1 = ℓ_0(S)`. -/
theorem erratum_P2_2_lemma83_without_uniform_scan :
    let inp : Fin 2 → Fin 2 := ![0, 1]
    let α : List (Fin 2) := [0, 1]
    IsScanStep (by decide : 2 ≤ 2) inp α 0 ∧
    IsScanStep (by decide : 2 ≤ 2) inp α 1 ∧
    (∀ j₁ j₂ : Fin 1, scanMem (by decide : 2 ≤ 2) inp α 0 j₁ =
      scanMem (by decide : 2 ≤ 2) inp α 0 j₂) ∧
    scanEll (by decide : 2 ≤ 2) inp α 1 0 < scanEll (by decide : 2 ≤ 2) inp α 0 0 := by
  refine ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, fun j₁ j₂ => ?_, ?_⟩
  · rw [Fin.eq_zero j₁, Fin.eq_zero j₂]
  · decide

/-- Between two steps `t₁ ≤ t₂`, if register `j` is untouched by swaps in `[t₁, t₂)`, then its
memory value at `t₂` equals its value at `t₁`; otherwise it equals `swapEll` of the last swap on
`j` in `[t₁, t₂)`. -/
private lemma mem_between_eq {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    (j : Fin (n - 1)) : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ α.length →
      (cfgAt hn inp α t₂).mem j = (cfgAt hn inp α t₁).mem j ∨
      ∃ t_sw, t₁ ≤ t_sw ∧ t_sw < t₂ ∧ IsSwapStep hn inp α t_sw j ∧
        (cfgAt hn inp α t₂).mem j = swapEll hn inp α t_sw := by
  intro t₁ t₂ h12 ht2
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0; exact Or.inl rfl
  | succ k ih =>
    by_cases h1k : t₁ = k + 1
    · subst h1k; exact Or.inl rfl
    · have hle : t₁ ≤ k := by omega
      have hk_len : k < α.length := by omega
      rw [cfgAt_succ hn inp α hk_len]
      by_cases hsw : IsSwapStep hn inp α k j
      · right
        refine ⟨k, hle, Nat.lt_succ_self k, hsw, ?_⟩
        rcases hsw with ⟨htk, hphk⟩
        unfold ScanSwapAlgo.step; dsimp only [alg1ScanSwap]
        rw [hphk]
        simp [swapEll, hk_len, Function.update_self]
      · have hmem_eq : ((alg1ScanSwap n hn).step (cfgAt hn inp α k) (α[k]'hk_len)).mem j =
            (cfgAt hn inp α k).mem j := by
          unfold ScanSwapAlgo.step; dsimp only [alg1ScanSwap]
          cases hph : ((cfgAt hn inp α k).procState (α[k]'hk_len)).phase with
          | done _ | scan => rfl
          | poisedSwap j' =>
            have hj' : j' ≠ j := fun heq => hsw ⟨hk_len, heq ▸ hph⟩
            simp [Function.update_of_ne hj'.symm]
        rw [hmem_eq]
        rcases ih hle (Nat.le_of_lt hk_len) with heq | ⟨t_sw, h1, h2, hsw', heq⟩
        · exact Or.inl heq
        · exact Or.inr ⟨t_sw, h1, Nat.lt_succ_of_lt h2, hsw', heq⟩

/-- **Repaired `Lemma 8.3` (`[EllenGS16-P2-2]`):** If scan step `S` observes `(ℓ_0(S), ..., ℓ_{n-1}(S))`
in every shared memory location (`∀ j, scanMem S j = scanEll S`), then every subsequent scan step
`T` (`t_S < t_T`) satisfies `ℓ_v(S) ≤ ℓ_v(T)` for all `v : Fin n`. -/
theorem lemma83_repaired {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {t_S : ℕ} (hS : IsScanStep hn inp α t_S)
    (hunif : ∀ j : Fin (n - 1), scanMem hn inp α t_S j = scanEll hn inp α t_S)
    {t_T : ℕ} (hT : IsScanStep hn inp α t_T) (hlt : t_S < t_T) (v : Fin n) :
    scanEll hn inp α t_S v ≤ scanEll hn inp α t_T v := by
  classical
  by_contra hbad
  have hexBad : ∃ t, t_S < t ∧ ∃ (_ : IsScanStep hn inp α t) (w : Fin n),
      scanEll hn inp α t w < scanEll hn inp α t_S w :=
    ⟨t_T, hlt, hT, v, Nat.lt_of_not_ge hbad⟩
  obtain ⟨t₁, htS_lt_t1, hT1, ⟨w, hw_lt⟩, hmin_t1⟩ :
      ∃ t₁, t_S < t₁ ∧ IsScanStep hn inp α t₁ ∧
        (∃ w : Fin n, scanEll hn inp α t₁ w < scanEll hn inp α t_S w) ∧
        ∀ t', t' < t₁ → ¬ (t_S < t' ∧ ∃ (_ : IsScanStep hn inp α t') (w : Fin n),
          scanEll hn inp α t' w < scanEll hn inp α t_S w) := by
    obtain ⟨w, hw⟩ := (Nat.find_spec hexBad).2.2
    exact ⟨Nat.find hexBad, (Nat.find_spec hexBad).1, (Nat.find_spec hexBad).2.1, ⟨w, hw⟩,
      fun _ h => Nat.find_min hexBad h⟩
  have hmin : ∀ t', t_S < t' → t' < t₁ → IsScanStep hn inp α t' →
      ∀ u : Fin n, scanEll hn inp α t_S u ≤ scanEll hn inp α t' u := by
    intro t' h1 h2 hT' u
    by_contra hbad'
    exact hmin_t1 t' h2 ⟨h1, hT', u, Nat.lt_of_not_ge hbad'⟩
  rcases hT1 with ⟨ht1_len, hph1⟩
  let q := α[t₁]'ht1_len
  let p_S := α[t_S]'hS.1
  have hq_ne_pS : q ≠ p_S := by
    intro heq
    have hs_ge : scanEll hn inp α t_S w ≤ ((cfgAt hn inp α (t_S + 1)).procState p_S).ell w := by
      rw [cfgAt_succ hn inp α hS.1, alg1ScanSwap_step_scan hn (cfgAt hn inp α t_S) hS.2,
        scanEll_eq hn inp α hS.1, show (α[t_S]'hS.1) = p_S from rfl]
      dsimp only
      rw [Function.update_self]
      exact alg1AfterScan_ell_ge n hn ((cfgAt hn inp α t_S).procState p_S) (cfgAt hn inp α t_S).mem w
    have hmono := cfgAt_ell_mono hn inp α (by omega : t_S + 1 ≤ t₁) (Nat.le_of_lt ht1_len) p_S w
    have hq_le : ((cfgAt hn inp α t₁).procState q).ell w ≤ scanEll hn inp α t₁ w := by
      rw [scanEll_eq hn inp α ht1_len]; exact ell_le_alg1UpdateEll _ _ _ _ _
    rw [heq] at hq_le
    omega
  -- Every register `j` must be swapped in `(t_S, t₁)`.
  have hj_swapped : ∀ j : Fin (n - 1),
      ∃ t_sw, t_S < t_sw ∧ t_sw < t₁ ∧ IsSwapStep hn inp α t_sw j ∧
        (cfgAt hn inp α t₁).mem j = swapEll hn inp α t_sw := by
    intro j
    rcases mem_between_eq hn inp α j (t_S + 1) t₁ (by omega) (Nat.le_of_lt ht1_len) with heq | hex_sw
    · exfalso
      have hmem_S : (cfgAt hn inp α (t_S + 1)).mem j = (cfgAt hn inp α t_S).mem j := by
        rw [cfgAt_succ hn inp α hS.1, alg1ScanSwap_step_scan hn (cfgAt hn inp α t_S) hS.2]
      have hle_T : (cfgAt hn inp α t₁).mem j w ≤ scanEll hn inp α t₁ w := by
        rw [scanEll_eq hn inp α ht1_len]; exact mem_le_alg1UpdateEll _ _ _ _ j w
      have hmem_val : (cfgAt hn inp α t₁).mem j = scanEll hn inp α t_S := by
        have hunif_j : (cfgAt hn inp α t_S).mem j = scanEll hn inp α t_S := hunif j
        rw [heq, hmem_S, hunif_j]
      rw [hmem_val] at hle_T
      omega
    · rcases hex_sw with ⟨t_sw, h1, h2, hsw, heq⟩
      exact ⟨t_sw, by omega, h2, hsw, heq⟩
  -- Define `t_sw ∈ W'` if the preceding scan of `α[t_sw]` occurs at `t_pre ≥ t_S`.
  have hobs_ge : ∀ t_sw j, t_S < t_sw → t_sw < t₁ → (hsw : IsSwapStep hn inp α t_sw j) →
      (∃ t_pre, t_S ≤ t_pre ∧ t_pre < t_sw ∧
        (∃ hpre : t_pre < α.length, α[t_pre]'hpre = α[t_sw]'hsw.1) ∧
        IsScanStep hn inp α t_pre) →
      ∀ u : Fin n, scanEll hn inp α t_S u ≤ swapEll hn inp α t_sw u := by
    intro t_sw j _ ht2 hsw ⟨t_pre, hp1, hp2, ⟨hpre, hp_eq⟩, hpre_sc⟩ u
    obtain ⟨t_last, hlt_last, _, hlast_scan, hno_bt, hle_last, _⟩ := obs81_scanSwap hn inp α hsw
    have hpre_le : t_pre ≤ t_last := by
      by_contra hlt'
      exact hno_bt t_pre (Nat.lt_of_not_ge hlt') hp2 hpre hp_eq
    have hS_le_last : t_S ≤ t_last := le_trans hp1 hpre_le
    have hlast_ge : scanEll hn inp α t_S u ≤ scanEll hn inp α t_last u := by
      by_cases heq : t_last = t_S
      · rw [heq]
      · exact hmin t_last (by omega) (lt_trans hlt_last ht2) hlast_scan u
    exact le_trans hlast_ge (hle_last u)
  -- Case split: either some location's last swap in `(t_S, t₁)` is in `W'`, or all are in `W`.
  by_cases hcase1 : ∃ (j : Fin (n - 1)) (t_sw : ℕ),
      t_S < t_sw ∧ t_sw < t₁ ∧ ∃ hsw : IsSwapStep hn inp α t_sw j,
      (cfgAt hn inp α t₁).mem j = swapEll hn inp α t_sw ∧
      (∃ t_pre, t_S ≤ t_pre ∧ t_pre < t_sw ∧
        (∃ hpre : t_pre < α.length, α[t_pre]'hpre = α[t_sw]'hsw.1) ∧
        IsScanStep hn inp α t_pre)
  · rcases hcase1 with ⟨j, t_sw, ht1, ht2, hsw, hmem_eq, hW'⟩
    have hge_w := hobs_ge t_sw j ht1 ht2 hsw hW' w
    have hle_T : (cfgAt hn inp α t₁).mem j w ≤ scanEll hn inp α t₁ w := by
      rw [scanEll_eq hn inp α ht1_len]; exact mem_le_alg1UpdateEll _ _ _ _ j w
    rw [hmem_eq] at hle_T; omega
  · -- For every `j`, pick its last swap `lastSw j` in `(t_S, t₁)`; each is in `W`.
    choose lastSw hls_gt hls_lt hls_sw hls_mem using hj_swapped
    let procOf : Fin (n - 1) → Fin n := fun j => α[lastSw j]'(lt_trans (hls_lt j) ht1_len)
    have hnot_in_W' : ∀ j : Fin (n - 1), ¬ ∃ t_pre, t_S ≤ t_pre ∧ t_pre < lastSw j ∧
        (∃ hpre : t_pre < α.length, α[t_pre]'hpre = procOf j) ∧
        IsScanStep hn inp α t_pre := fun j hex =>
      hcase1 ⟨j, lastSw j, hls_gt j, hls_lt j, hls_sw j, hls_mem j, hex⟩
    have hproc_ne_pS : ∀ j, procOf j ≠ p_S := fun j heq =>
      hnot_in_W' j ⟨t_S, le_rfl, hls_gt j, ⟨hS.1, heq.symm⟩, hS⟩
    have hproc_inj : Function.Injective procOf := by
      intro j₁ j₂ heq
      by_contra hjne
      have hne_sw : lastSw j₁ ≠ lastSw j₂ := fun hsw_eq =>
        hjne (isSwapStep_inj (hsw_eq ▸ hls_sw j₁) (hls_sw j₂))
      have horder : ∀ a b : Fin (n - 1), procOf a = procOf b → lastSw a < lastSw b → False := by
        intro a b hab hlt_ab
        obtain ⟨t_scan_b, hlt_sb, hsb_eq, hsb_scan, hno, _⟩ := obs81_scanSwap hn inp α (hls_sw b)
        have hlt_a_sb : lastSw a < t_scan_b := by
          by_contra hge
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with hts_eq | hlt_sb_a
          · exact isScanStep_ne_isSwapStep (hts_eq ▸ hsb_scan) (hls_sw a)
          · exact hno (lastSw a) hlt_sb_a hlt_ab (lt_trans (hls_lt a) ht1_len) hab
        have hS_lt_sb : t_S < t_scan_b := lt_trans (hls_gt a) hlt_a_sb
        exact hnot_in_W' b ⟨t_scan_b, Nat.le_of_lt hS_lt_sb, hlt_sb, ⟨hsb_scan.1, hsb_eq⟩, hsb_scan⟩
      rcases lt_or_gt_of_ne hne_sw with hlt_12 | hlt_21
      · exact horder j₁ j₂ heq hlt_12
      · exact horder j₂ j₁ heq.symm hlt_21
    -- Since `procOf : Fin (n - 1) → Finset.univ.erase p_S` is injective between equal-size finsets,
    -- it is surjective onto `Finset.univ.erase p_S`, so `∃ j₀, procOf j₀ = q`!
    let img : Finset (Fin n) := Finset.univ.image procOf
    have himg_sub : img ⊆ Finset.univ.erase p_S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨hproc_ne_pS j, Finset.mem_univ _⟩
    have himg_card : img.card = n - 1 := by
      rw [Finset.card_image_of_injective _ hproc_inj, Finset.card_fin]
    have herase_card : (Finset.univ.erase p_S).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p_S), Finset.card_fin]
    have himg_eq : img = Finset.univ.erase p_S :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hq_mem : q ∈ img := by
      rw [himg_eq]; exact Finset.mem_erase.mpr ⟨hq_ne_pS, Finset.mem_univ q⟩
    rcases Finset.mem_image.mp hq_mem with ⟨j₀, _, hj₀_eq⟩
    have hj₀_eq' : α[lastSw j₀]'(lt_trans (hls_lt j₀) ht1_len) = q := hj₀_eq
    -- Prove `q` takes no steps in `(lastSw j₀, t₁)`: its first step there would be a `.scan`
    -- `t_q ∈ (t_S, t₁)` giving `scanEll t_S w ≤ scanEll t_q w ≤ ell_q(t₁) w ≤ scanEll t₁ w`.
    have hq_no_after : ∀ t, lastSw j₀ < t → t < t₁ → ∀ ht : t < α.length, α[t]'ht ≠ q := by
      intro t ht1 ht2 ht heq
      have hstate_after : ∀ k, lastSw j₀ + 1 ≤ k → k ≤ t₁ →
          (∀ t', lastSw j₀ < t' → t' < k → ∀ ht' : t' < α.length, α[t']'ht' ≠ q) →
          ((cfgAt hn inp α k).procState q).phase = .scan := by
        intro k hk1 hk2 hno
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hkeq : k = lastSw j₀
          · subst hkeq
            rw [cfgAt_succ hn inp α (lt_trans (hls_lt j₀) ht1_len)]
            unfold ScanSwapAlgo.step; dsimp only [alg1ScanSwap]
            rw [hj₀_eq']; rcases hls_sw j₀ with ⟨_, hph0⟩; rw [hj₀_eq'] at hph0; rw [hph0]
            simp [Function.update_self]
          · have hk_lt : k < α.length := by omega
            rw [cfgAt_succ hn inp α hk_lt,
              ScanSwapAlgo.step_procState_ne _ _ _ (Ne.symm (hno k (by omega) (by omega) hk_lt))]
            exact ih (by omega) (by omega) (fun t' h1 h2 => hno t' h1 (by omega))
      let Pq : ℕ → Prop := fun k => lastSw j₀ < k ∧ k < t₁ ∧ ∃ hk : k < α.length, α[k]'hk = q
      have hPq_ex : ∃ k, Pq k := ⟨t, ht1, ht2, ht, heq⟩
      obtain ⟨t_q, htq_1, htq_2, ⟨htq_len, htq_q⟩, htq_min⟩ :
          ∃ t_q, lastSw j₀ < t_q ∧ t_q < t₁ ∧ (∃ hk : t_q < α.length, α[t_q]'hk = q) ∧
            ∀ k', k' < t_q → ¬ Pq k' := by
        obtain ⟨hk, hq'⟩ := (Nat.find_spec hPq_ex).2.2
        exact ⟨Nat.find hPq_ex, (Nat.find_spec hPq_ex).1, (Nat.find_spec hPq_ex).2.1, ⟨hk, hq'⟩,
          fun _ h => Nat.find_min hPq_ex h⟩
      have hno_before_tq : ∀ t', lastSw j₀ < t' → t' < t_q → ∀ ht' : t' < α.length, α[t']'ht' ≠ q :=
        fun t' h1 h2 ht' hq' => htq_min t' h2 ⟨h1, lt_trans h2 htq_2, ht', hq'⟩
      have hsc_tq : ((cfgAt hn inp α t_q).procState q).phase = .scan :=
        hstate_after t_q htq_1 (Nat.le_of_lt htq_2) hno_before_tq
      have hT_q : IsScanStep hn inp α t_q :=
        ⟨htq_len, by rw [htq_q]; exact hsc_tq⟩
      have hge_q := hmin t_q (lt_trans (hls_gt j₀) htq_1) htq_2 hT_q w
      have hell_tq : scanEll hn inp α t_q w ≤ ((cfgAt hn inp α (t_q + 1)).procState q).ell w := by
        rw [cfgAt_succ hn inp α htq_len,
          alg1ScanSwap_step_scan hn (cfgAt hn inp α t_q) (by rw [htq_q]; exact hsc_tq),
          scanEll_eq hn inp α htq_len, htq_q]
        dsimp only
        rw [Function.update_self]
        exact alg1AfterScan_ell_ge n hn ((cfgAt hn inp α t_q).procState q) (cfgAt hn inp α t_q).mem w
      have hmono := cfgAt_ell_mono hn inp α (by omega : t_q + 1 ≤ t₁) (Nat.le_of_lt ht1_len) q w
      have hle_T : ((cfgAt hn inp α t₁).procState q).ell w ≤ scanEll hn inp α t₁ w := by
        rw [scanEll_eq hn inp α ht1_len]; exact ell_le_alg1UpdateEll _ _ _ _ _
      omega
    -- Hence `q.s` at `t₁` equals `mem j₀` immediately before `lastSw j₀`.
    have hs_eq_before : ((cfgAt hn inp α t₁).procState q).s = (cfgAt hn inp α (lastSw j₀)).mem j₀ := by
      have hs_after : ((cfgAt hn inp α (lastSw j₀ + 1)).procState q).s =
          (cfgAt hn inp α (lastSw j₀)).mem j₀ := by
        rw [cfgAt_succ hn inp α (lt_trans (hls_lt j₀) ht1_len)]
        unfold ScanSwapAlgo.step; dsimp only [alg1ScanSwap]
        rw [hj₀_eq']; rcases hls_sw j₀ with ⟨_, hph0⟩; rw [hj₀_eq'] at hph0; rw [hph0]
        simp [Function.update_self]
      have hkeep : ∀ k, lastSw j₀ + 1 ≤ k → k ≤ t₁ →
          (cfgAt hn inp α k).procState q = (cfgAt hn inp α (lastSw j₀ + 1)).procState q := by
        intro k hk1 hk2
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hkeq : k = lastSw j₀
          · subst hkeq; rfl
          · have hk_lt : k < α.length := by omega
            rw [cfgAt_succ hn inp α hk_lt,
              ScanSwapAlgo.step_procState_ne _ _ _
                (Ne.symm (hq_no_after k (by omega) (by omega) hk_lt))]
            exact ih (by omega) (by omega)
      rw [hkeep t₁ (hls_lt j₀) le_rfl, hs_after]
    -- What was `mem j₀` right before `lastSw j₀`?
    have hs_ge_S : scanEll hn inp α t_S w ≤ ((cfgAt hn inp α t₁).procState q).s w := by
      rw [hs_eq_before]
      rcases mem_between_eq hn inp α j₀ (t_S + 1) (lastSw j₀) (hls_gt j₀)
          (Nat.le_of_lt (lt_trans (hls_lt j₀) ht1_len)) with heq | hex_sw
      · have hmem_S : (cfgAt hn inp α (t_S + 1)).mem j₀ = (cfgAt hn inp α t_S).mem j₀ := by
          rw [cfgAt_succ hn inp α hS.1, alg1ScanSwap_step_scan hn (cfgAt hn inp α t_S) hS.2]
        have hunif_j0 : (cfgAt hn inp α t_S).mem j₀ = scanEll hn inp α t_S := hunif j₀
        rw [heq, hmem_S, hunif_j0]
      · rcases hex_sw with ⟨t_sw', h1, h2, hsw', hmem'⟩
        rw [hmem']
        -- Any swap `t_sw'` on `j₀` in `(t_S, lastSw j₀)` MUST belong to `W'`, since every process
        -- `procOf j'` already uses its at-most-one `W` slot at `lastSw j'`.
        have hW'_sw' : ∃ t_pre, t_S ≤ t_pre ∧ t_pre < t_sw' ∧
            (∃ hpre : t_pre < α.length, α[t_pre]'hpre = α[t_sw']'hsw'.1) ∧
            IsScanStep hn inp α t_pre := by
          by_contra hno_pre
          let p' := α[t_sw']'hsw'.1
          have hp'_ne_pS : p' ≠ p_S := fun heq =>
            hno_pre ⟨t_S, le_rfl, by omega, ⟨hS.1, heq.symm⟩, hS⟩
          have hp'_mem : p' ∈ img := by
            rw [himg_eq]; exact Finset.mem_erase.mpr ⟨hp'_ne_pS, Finset.mem_univ p'⟩
          rcases Finset.mem_image.mp hp'_mem with ⟨j', _, hj'_eq⟩
          have hne_sw : t_sw' ≠ lastSw j' := by
            intro hsw_eq
            have hj_eq : j₀ = j' := isSwapStep_inj (hsw_eq ▸ hsw') (hls_sw j')
            subst hj_eq; omega
          have horder' : ∀ a b : Fin (n - 1), ∀ ta tb, ta < tb →
              (hswa : IsSwapStep hn inp α ta a) → (hswb : IsSwapStep hn inp α tb b) →
              α[ta]'hswa.1 = α[tb]'hswb.1 →
              t_S < ta →
              ∃ t_pre, t_S ≤ t_pre ∧ t_pre < tb ∧
                (∃ hpre : t_pre < α.length, α[t_pre]'hpre = α[tb]'hswb.1) ∧
                IsScanStep hn inp α t_pre := by
            intro a b ta tb hlt_ab hswa hswb hab hSta
            obtain ⟨t_sc, hlt_sc, hsc_eq, hsc_scan, hno_sc, _⟩ := obs81_scanSwap hn inp α hswb
            have hta_lt : ta < t_sc := by
              by_contra hge
              rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq_ts | hlt_sc_a
              · exact isScanStep_ne_isSwapStep (heq_ts ▸ hsc_scan) hswa
              · exact hno_sc ta hlt_sc_a hlt_ab hswa.1 hab
            exact ⟨t_sc, Nat.le_of_lt (lt_trans hSta hta_lt), hlt_sc, ⟨hsc_scan.1, hsc_eq⟩, hsc_scan⟩
          rcases lt_or_gt_of_ne hne_sw with hlt_1 | hlt_2
          · obtain ⟨t_pre, h1p, h2p, hpre, hscp⟩ := horder' j₀ j' t_sw' (lastSw j') hlt_1
              hsw' (hls_sw j') hj'_eq.symm h1
            exact hnot_in_W' j' ⟨t_pre, h1p, h2p, hpre, hscp⟩
          · obtain ⟨t_pre, h1p, h2p, hpre, hscp⟩ := horder' j' j₀ (lastSw j') t_sw' hlt_2
              (hls_sw j') hsw' hj'_eq (hls_gt j')
            exact hno_pre ⟨t_pre, h1p, h2p, hpre, hscp⟩
        exact hobs_ge t_sw' j₀ h1 (lt_trans h2 (hls_lt j₀)) hsw' hW'_sw' w
    have hle_T : ((cfgAt hn inp α t₁).procState q).s w ≤ scanEll hn inp α t₁ w := by
      rw [scanEll_eq hn inp α ht1_len]
      exact s_le_alg1UpdateEll n _ _ _ w
    omega

/-- Any process `p` whose phase is `.done out` after `k` steps of `α` executed a uniform
scan step `t < k` witnessing `hasLeadTwo` for `out` and `2 ≤ ℓ_{out}(t)`. -/
private lemma done_has_uniform_lead_scan {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n)
    (α : List (Fin n)) : ∀ k ≤ α.length, ∀ p out : Fin n,
      ((cfgAt hn inp α k).procState p).phase = .done out →
      ∃ t < k, ∃ ht : t < α.length, α[t]'ht = p ∧ IsScanStep hn inp α t ∧
        (∀ j : Fin (n - 1), scanMem hn inp α t j = scanEll hn inp α t) ∧
        (∀ v' : Fin n, v' ≠ out → scanEll hn inp α t v' + 2 ≤ scanEll hn inp α t out) ∧
        2 ≤ scanEll hn inp α t out := by
  intro k hk p out hph
  induction k with
  | zero =>
    change (match ((alg1ScanSwap n hn).initConfig inp).procState p with | st => st).phase = .done out at hph
    simp only [ScanSwapAlgo.initConfig, alg1ScanSwap] at hph
    cases hph
  | succ k ih =>
    have hk_len : k < α.length := hk
    rw [cfgAt_succ hn inp α hk_len] at hph
    by_cases hkp : α[k]'hk_len = p
    · cases hphk : ((cfgAt hn inp α k).procState p).phase with
      | done out' =>
        rw [alg1ScanSwap_step_done hn (cfgAt hn inp α k) (by rw [hkp]; exact hphk)] at hph
        rw [hphk] at hph
        have heq := Alg1Phase.done.inj hph
        subst heq
        obtain ⟨t, ht, hlen, htp, hsc, hunif, hlead, hge⟩ := ih (Nat.le_of_lt hk_len) hphk
        exact ⟨t, Nat.lt_succ_of_lt ht, hlen, htp, hsc, hunif, hlead, hge⟩
      | poisedSwap j =>
        rw [alg1ScanSwap_step_poisedSwap hn (cfgAt hn inp α k) (by rw [hkp]; exact hphk)] at hph
        dsimp only at hph; rw [hkp, Function.update_self] at hph; cases hph
      | scan =>
        rw [alg1ScanSwap_step_scan hn (cfgAt hn inp α k) (by rw [hkp]; exact hphk)] at hph
        dsimp only at hph; rw [hkp, Function.update_self] at hph
        unfold alg1AfterScan at hph; dsimp only at hph
        split_ifs at hph with hmatch hlead
        · have hout : pickMaxIdx (by omega) (alg1UpdateEll n ((cfgAt hn inp α k).procState p).ell
              ((cfgAt hn inp α k).procState p).s (cfgAt hn inp α k).mem) = out :=
            Alg1Phase.done.inj hph
          have hse : scanEll hn inp α k = alg1UpdateEll n ((cfgAt hn inp α k).procState p).ell
              ((cfgAt hn inp α k).procState p).s (cfgAt hn inp α k).mem := by
            rw [scanEll_eq hn inp α hk_len, hkp]
          have hall : ∀ j : Fin (n - 1), scanMem hn inp α k j = scanEll hn inp α k := by
            intro j; rw [hse]; exact (allBufMatch_iff _ _).mp hmatch j
          have hld : ∀ v' : Fin n, v' ≠ out →
              scanEll hn inp α k v' + 2 ≤ scanEll hn inp α k out := by
            intro v' hv'
            rw [hse, ← hout]
            exact (hasLeadTwo_iff _ _).mp hlead v' (by rwa [hout])
          have hother : ∃ v' : Fin n, v' ≠ out := by
            by_cases h0 : (⟨0, by omega⟩ : Fin n) = out
            · refine ⟨⟨1, by omega⟩, ?_⟩; intro h1
              have : (1 : ℕ) = 0 := congrArg Fin.val (h1.trans h0.symm)
              omega
            · exact ⟨⟨0, by omega⟩, h0⟩
          rcases hother with ⟨v', hv'⟩
          have hge2 : 2 ≤ scanEll hn inp α k out := by
            have := hld v' hv'; omega
          exact ⟨k, Nat.lt_succ_self k, hk_len, hkp, ⟨hk_len, by rw [hkp]; exact hphk⟩,
            hall, hld, hge2⟩
    · rw [ScanSwapAlgo.step_procState_ne _ _ _ (Ne.symm hkp)] at hph
      obtain ⟨t, ht, hlen, htp, hsc, hunif, hlead, hge⟩ := ih (Nat.le_of_lt hk_len) hph
      exact ⟨t, Nat.lt_succ_of_lt ht, hlen, htp, hsc, hunif, hlead, hge⟩

/-- **`Lemma 8.4` (`Algorithm 1`):** Once a uniform scan `S` puts value `v` at least `2` laps ahead
of all `v' ≠ v`, no scan step `T` in the execution ever reaches lap `ℓ_{v'}(S) + 2` for any `v' ≠ v`. -/
theorem lemma84_lead_bound {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {t_S : ℕ} (hS : IsScanStep hn inp α t_S)
    (hunif : ∀ j : Fin (n - 1), scanMem hn inp α t_S j = scanEll hn inp α t_S)
    {v : Fin n} (hlead : ∀ v' : Fin n, v' ≠ v → scanEll hn inp α t_S v' + 2 ≤ scanEll hn inp α t_S v)
    {t_T : ℕ} (hT : IsScanStep hn inp α t_T) {v' : Fin n} (hne : v' ≠ v) :
    scanEll hn inp α t_T v' ≤ scanEll hn inp α t_S v' + 1 := by
  classical
  by_contra hbad
  have hex : ∃ t, IsScanStep hn inp α t ∧ scanEll hn inp α t_S v' + 2 ≤ scanEll hn inp α t v' :=
    ⟨t_T, hT, Nat.lt_of_not_le hbad⟩
  obtain ⟨t₁, hT₁, hge₁, hmin₁⟩ :
      ∃ t₁, IsScanStep hn inp α t₁ ∧ scanEll hn inp α t_S v' + 2 ≤ scanEll hn inp α t₁ v' ∧
        ∀ t' < t₁, ¬ (IsScanStep hn inp α t' ∧
          scanEll hn inp α t_S v' + 2 ≤ scanEll hn inp α t' v') :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun _ h => Nat.find_min hex h⟩
  obtain ⟨t', ht'_lt, hT', hunif', heq', hmax'⟩ :=
    lemma82_repaired hn inp α hT₁ (by omega : 2 ≤ scanEll hn inp α t₁ v')
  have hlt_S2 : scanEll hn inp α t' v' < scanEll hn inp α t_S v' + 2 := by
    by_contra hge'
    exact hmin₁ t' ht'_lt ⟨hT', Nat.le_of_not_lt hge'⟩
  have heq_t' : scanEll hn inp α t' v' = scanEll hn inp α t_S v' + 1 := by omega
  have hS_lt_t' : t_S < t' := by
    by_contra hle
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt_S
    · omega
    · have hmono := lemma83_repaired hn inp α hT' hunif' hS hlt_S v'
      omega
  have hv_mono := lemma83_repaired hn inp α hS hunif hT' hS_lt_t' v
  have hv_le := hmax' v
  have hv'_lead := hlead v' hne
  omega

/-- **`Lemma 8.5` (`Algorithm 1` Agreement):** No two processes ever decide different values in any
reachable configuration of `alg1ScanSwap`. -/
theorem lemma85_agreement {n : ℕ} (hn : 2 ≤ n) :
    ∀ C, (alg1ScanSwap n hn).Reachable C → ∀ p q u v : Fin n,
      (alg1ScanSwap n hn).decided (C.procState p) = some u →
      (alg1ScanSwap n hn).decided (C.procState q) = some v → u = v := by
  rintro C ⟨inp, α, rfl⟩ p q u v hdp hdq
  have htake : (alg1ScanSwap n hn).exec ((alg1ScanSwap n hn).initConfig inp) α =
      cfgAt hn inp α α.length := by
    unfold cfgAt; rw [List.take_length]
  rw [htake] at hdp hdq
  change (match ((cfgAt hn inp α α.length).procState p).phase with
    | .done out => some out | _ => none) = some u at hdp
  change (match ((cfgAt hn inp α α.length).procState q).phase with
    | .done out => some out | _ => none) = some v at hdq
  have hph_eq : ∀ {st : Alg1State n} {x : Fin n},
      (match st.phase with | .done out => some out | _ => none) = some x → st.phase = .done x := by
    intro st x hx; cases h : st.phase <;> simp_all
  have hpu := hph_eq hdp
  have hqv := hph_eq hdq
  obtain ⟨t₁, _, _, _, hS₁, hunif₁, hlead₁, _⟩ :=
    done_has_uniform_lead_scan hn inp α α.length le_rfl p u hpu
  obtain ⟨t₂, _, _, _, hS₂, hunif₂, hlead₂, _⟩ :=
    done_has_uniform_lead_scan hn inp α α.length le_rfl q v hqv
  by_contra huv
  rcases le_total t₁ t₂ with h12 | h21
  · rcases eq_or_lt_of_le h12 with rfl | hlt
    · have h1 := hlead₁ v (Ne.symm huv)
      have h2 := hlead₂ u huv
      omega
    · have hmono := lemma83_repaired hn inp α hS₁ hunif₁ hS₂ hlt u
      have hbd := lemma84_lead_bound hn inp α hS₁ hunif₁ hlead₁ hS₂ (Ne.symm huv)
      have h1 := hlead₁ v (Ne.symm huv)
      have h2 := hlead₂ u huv
      omega
  · rcases eq_or_lt_of_le h21 with rfl | hlt
    · have h1 := hlead₁ v (Ne.symm huv)
      have h2 := hlead₂ u huv
      omega
    · have hmono := lemma83_repaired hn inp α hS₂ hunif₂ hS₁ hlt v
      have hbd := lemma84_lead_bound hn inp α hS₂ hunif₂ hlead₂ hS₁ huv
      have h1 := hlead₁ v (Ne.symm huv)
      have h2 := hlead₂ u huv
      omega

/-- **`Lemma 8.6` (`Algorithm 1` Strong Validity, `[EllenGS16-E6]`):** Every decided value equals
the input of some process (strictly stronger than unanimous-input validity). -/
theorem lemma86_strong_validity {n : ℕ} (hn : 2 ≤ n) :
    ∀ (inp : Fin n → Fin n) (α : List (Fin n)) (p v : Fin n),
      (alg1ScanSwap n hn).decided
        (((alg1ScanSwap n hn).exec ((alg1ScanSwap n hn).initConfig inp) α).procState p) =
        some v →
      ∃ q : Fin n, inp q = v := by
  intro inp α p v hdv
  by_contra hno
  push Not at hno
  have hinv : ∀ k ≤ α.length,
      (∀ j : Fin (n - 1), (cfgAt hn inp α k).mem j v = 0) ∧
      (∀ q : Fin n, ((cfgAt hn inp α k).procState q).ell v = 0) ∧
      (∀ q : Fin n, ((cfgAt hn inp α k).procState q).s v = 0) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => rfl, fun q => ?_, fun _ => rfl⟩
      change (if v = inp q then 1 else 0) = 0
      simp only [ite_eq_right_iff]
      exact fun h => absurd h.symm (hno q)
    | succ k ih =>
      rcases ih (Nat.le_of_lt hk) with ⟨hmem, hell, hs⟩
      let r := α[k]'hk
      rw [cfgAt_succ hn inp α hk]
      cases hph : ((cfgAt hn inp α k).procState r).phase with
      | done _ =>
        rw [alg1ScanSwap_step_done hn (cfgAt hn inp α k) hph]
        exact ⟨hmem, hell, hs⟩
      | poisedSwap j =>
        rw [alg1ScanSwap_step_poisedSwap hn (cfgAt hn inp α k) hph]
        refine ⟨fun j' => ?_, fun q => ?_, fun q => ?_⟩
        · by_cases hj : j' = j
          · subst hj; simp only [Function.update_self]; exact hell r
          · simp only [Function.update_of_ne hj]; exact hmem j'
        · by_cases hqr : q = r
          · subst hqr; simp only [Function.update_self]; exact hell r
          · simp only [Function.update_of_ne hqr]; exact hell q
        · by_cases hqr : q = r
          · subst hqr; simp only [Function.update_self]; exact hmem j
          · simp only [Function.update_of_ne hqr]; exact hs q
      | scan =>
        rw [alg1ScanSwap_step_scan hn (cfgAt hn inp α k) hph]
        have hell_r : 1 ≤ ((cfgAt hn inp α k).procState r).ell (inp r) := by
          have h0 : ((cfgAt hn inp α 0).procState r).ell (inp r) = 1 := by
            change (if inp r = inp r then 1 else 0) = 1; simp
          exact le_trans (by rw [h0])
            (cfgAt_ell_mono hn inp α (Nat.zero_le k) (Nat.le_of_lt hk) r (inp r))
        let ell1 := alg1UpdateEll n ((cfgAt hn inp α k).procState r).ell
          ((cfgAt hn inp α k).procState r).s (cfgAt hn inp α k).mem
        have hell1_v : ell1 v = 0 := by
          change max (max (((cfgAt hn inp α k).procState r).ell v)
            (((cfgAt hn inp α k).procState r).s v))
            (finMax fun j => (cfgAt hn inp α k).mem j v) = 0
          rw [hell r, hs r]
          have hfm0 : finMax (fun j => (cfgAt hn inp α k).mem j v) = 0 :=
            Nat.le_zero.mp (finMax_le _ fun j => Nat.le_of_eq (hmem j))
          rw [hfm0]; simp
        have hell1_r : 1 ≤ ell1 (inp r) :=
          le_trans hell_r (ell_le_alg1UpdateEll _ _ _ _ _)
        have hv_ne_max : v ≠ pickMaxIdx (by omega) ell1 := by
          intro heq
          have h1 : 1 ≤ ell1 (pickMaxIdx (by omega) ell1) := by
            rw [pickMaxIdx_eq (by omega) ell1]; exact le_trans hell1_r (le_finMax ell1 (inp r))
          rw [← heq, hell1_v] at h1
          omega
        refine ⟨hmem, fun q => ?_, fun q => ?_⟩
        · by_cases hqr : q = r
          · subst hqr; simp only [Function.update_self, alg1AfterScan]
            split_ifs <;> dsimp only
            · exact hell1_v
            · rw [Function.update_of_ne hv_ne_max]; exact hell1_v
            · exact hell1_v
          · simp only [Function.update_of_ne hqr]; exact hell q
        · by_cases hqr : q = r
          · subst hqr; simp only [Function.update_self, alg1AfterScan]
            split_ifs <;> dsimp only <;> exact hs r
          · simp only [Function.update_of_ne hqr]; exact hs q
  have htake : (alg1ScanSwap n hn).exec ((alg1ScanSwap n hn).initConfig inp) α =
      cfgAt hn inp α α.length := by
    unfold cfgAt; rw [List.take_length]
  rw [htake] at hdv
  have hph_done : ((cfgAt hn inp α α.length).procState p).phase = .done v := by
    change (match ((cfgAt hn inp α α.length).procState p).phase with
      | .done out => some out | _ => none) = some v at hdv
    cases h : ((cfgAt hn inp α α.length).procState p).phase <;> simp_all
  obtain ⟨t, ht, hlen, htp, _, _, _, hge2⟩ :=
    done_has_uniform_lead_scan hn inp α α.length le_rfl p v hph_done
  rcases hinv t (Nat.le_of_lt ht) with ⟨hmem, hell, hs⟩
  rw [scanEll_eq hn inp α hlen, htp] at hge2
  change 2 ≤ max (max (((cfgAt hn inp α t).procState p).ell v)
    (((cfgAt hn inp α t).procState p).s v))
    (finMax fun j => (cfgAt hn inp α t).mem j v) at hge2
  rw [hell p, hs p] at hge2
  have hfm0 : finMax (fun j => (cfgAt hn inp α t).mem j v) = 0 :=
    Nat.le_zero.mp (finMax_le _ fun j => Nat.le_of_eq (hmem j))
  rw [hfm0] at hge2
  omega

/-- Number of `.scan` steps performed by process `p` during the first `t` solo steps of `p`
starting from configuration `C`. -/
def countSoloScans {n : ℕ} (hn : 2 ≤ n) (C : ScanSwapConfig (alg1ScanSwap n hn))
    (p : Fin n) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    countSoloScans hn C p t +
      match (((alg1ScanSwap n hn).exec C (List.replicate t p)).procState p).phase with
      | .scan => 1
      | _ => 0

private lemma countSoloScans_succ {n : ℕ} (hn : 2 ≤ n)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) (p : Fin n) (t : ℕ) :
    countSoloScans hn C p (t + 1) = countSoloScans hn C p t +
      match (((alg1ScanSwap n hn).exec C (List.replicate t p)).procState p).phase with
      | .scan => 1
      | _ => 0 := rfl

private lemma countSoloScans_shift {n : ℕ} (hn : 2 ≤ n)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) (p : Fin n) (a b : ℕ) :
    countSoloScans hn C p (a + b) =
      countSoloScans hn C p a + countSoloScans hn ((alg1ScanSwap n hn).exec C (List.replicate a p)) p b := by
  induction b with
  | zero => simp [countSoloScans]
  | succ b ih =>
    rw [← Nat.add_assoc, countSoloScans_succ, countSoloScans_succ, ih,
      List.replicate_add, ScanSwapAlgo.exec_append, Nat.add_assoc]

private lemma filter_ne_card_le {n : ℕ} (mem : Fin (n - 1) → Fin n → ℕ) (target : Fin n → ℕ) :
    (Finset.univ.filter fun j : Fin (n - 1) => mem j ≠ target).card ≤ n - 1 :=
  le_trans (Finset.card_filter_le _ _) (by simp)

/-- One bounded sweep starting in `.poisedSwap j₀` with `C.mem j₀ ≠ target`, synchronizing
all `n - 1` shared locations to `target` in at most `2 * m + 2` solo steps (`≤ m + 1` scans). -/
private lemma solo_sweep_step1 {n : ℕ} (hn : 2 ≤ n) (p : Fin n) (target : Fin n → ℕ)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) (j₀ : Fin (n - 1))
    (hell : (C.procState p).ell = target)
    (hmem : ∀ j v, C.mem j v ≤ target v)
    (hph : (C.procState p).phase = .poisedSwap j₀) :
    let C₁ := (alg1ScanSwap n hn).step C p
    C₁ = ⟨Function.update C.mem j₀ target,
        Function.update C.procState p ⟨target, (C.procState p).a, C.mem j₀, .scan⟩⟩ ∧
    (C₁.procState p).phase = .scan ∧
    (∀ j v, C₁.mem j v ≤ target v) ∧
    alg1UpdateEll n (C₁.procState p).ell (C₁.procState p).s C₁.mem = target ∧
    countSoloScans hn C p 2 = 1 ∧
    ((∀ j : Fin (n - 1), C₁.mem j = target) →
      let C' := (alg1ScanSwap n hn).exec C (List.replicate 2 p)
      (C'.procState p).phase = .done (pickMaxIdx (by omega) target) ∨
      (hasLeadTwo target (pickMaxIdx (by omega) target) = false ∧
       (C'.procState p).ell = Function.update target (pickMaxIdx (by omega) target)
         (target (pickMaxIdx (by omega) target) + 1) ∧
       (∀ v, (C'.procState p).s v ≤ target v) ∧
       (∀ j, C'.mem j = target) ∧
       (C'.procState p).phase = .poisedSwap ⟨0, by omega⟩)) := by
  intro C₁
  have hC₁ : C₁ = ⟨Function.update C.mem j₀ target,
      Function.update C.procState p ⟨target, (C.procState p).a, C.mem j₀, .scan⟩⟩ := by
    rw [show C₁ = (alg1ScanSwap n hn).step C p from rfl, alg1ScanSwap_step_poisedSwap hn C hph, hell]
  have hph1 : (C₁.procState p).phase = .scan := by rw [hC₁]; simp [Function.update_self]
  have hC1_mem_le : ∀ j v, C₁.mem j v ≤ target v := fun j v => by
    rw [hC₁]; by_cases hj : j = j₀ <;> simp [hj, hmem j v]
  have hupd1 : alg1UpdateEll n (C₁.procState p).ell (C₁.procState p).s C₁.mem = target := by
    funext v
    have hC1_ell : (C₁.procState p).ell = target := by rw [hC₁]; simp [Function.update_self]
    have hC1_s : (C₁.procState p).s = C.mem j₀ := by rw [hC₁]; simp [Function.update_self]
    change max (max ((C₁.procState p).ell v) ((C₁.procState p).s v))
      (finMax fun j => C₁.mem j v) = target v
    rw [hC1_ell, hC1_s]
    exact Nat.le_antisymm
      (max_le (max_le le_rfl (hmem j₀ v)) (finMax_le _ fun j => hC1_mem_le j v))
      (le_max_of_le_left (le_max_left _ _))
  have hcnt2 : countSoloScans hn C p 2 = 1 := by
    have h0 : countSoloScans hn C p 1 = 0 := by
      rw [countSoloScans_succ, List.replicate_zero, ScanSwapAlgo.exec_nil, hph]; rfl
    rw [countSoloScans_succ, List.replicate_one, ScanSwapAlgo.exec_cons, ScanSwapAlgo.exec_nil]
    change (countSoloScans hn C p 1 + match (C₁.procState p).phase with | .scan => 1 | _ => 0) = 1
    rw [h0, hph1]; rfl
  refine ⟨hC₁, hph1, hC1_mem_le, hupd1, hcnt2, fun hall1 => ?_⟩
  have hC₂ : (alg1ScanSwap n hn).exec C (List.replicate 2 p) = (alg1ScanSwap n hn).step C₁ p := rfl
  rw [hC₂, alg1ScanSwap_step_scan hn C₁ hph1]
  have hmatch : allBufMatch C₁.mem target = true := (allBufMatch_iff _ _).mpr hall1
  dsimp only; rw [Function.update_self]; unfold alg1AfterScan; dsimp only
  rw [hupd1]; simp only [hmatch, ↓reduceIte]
  by_cases hlead : hasLeadTwo target (pickMaxIdx (by omega) target) = true
  · left; simp only [hlead, ↓reduceIte]
  · right
    have hlead_f : hasLeadTwo target (pickMaxIdx (by omega) target) = false :=
      Bool.eq_false_iff.mpr hlead
    split_ifs with hbad
    · exact absurd hbad hlead
    · refine ⟨hlead_f, rfl, fun v => ?_, hall1, rfl⟩
      rw [hC₁]; simp only [Function.update_self]; exact hmem j₀ v

private lemma solo_sweep_phase {n : ℕ} (hn : 2 ≤ n) (p : Fin n) (target : Fin n → ℕ) :
    ∀ m : ℕ, ∀ C : ScanSwapConfig (alg1ScanSwap n hn), ∀ j₀ : Fin (n - 1),
      (C.procState p).ell = target →
      (∀ v, (C.procState p).s v ≤ target v) →
      (∀ j v, C.mem j v ≤ target v) →
      (C.procState p).phase = .poisedSwap j₀ →
      C.mem j₀ ≠ target →
      (Finset.univ.filter fun j : Fin (n - 1) => C.mem j ≠ target).card ≤ m + 1 →
      ∃ k ≤ 2 * m + 2, countSoloScans hn C p k ≤ m + 1 ∧
        let C' := (alg1ScanSwap n hn).exec C (List.replicate k p)
        (C'.procState p).phase = .done (pickMaxIdx (by omega) target) ∨
        (hasLeadTwo target (pickMaxIdx (by omega) target) = false ∧
         (C'.procState p).ell = Function.update target (pickMaxIdx (by omega) target)
           (target (pickMaxIdx (by omega) target) + 1) ∧
         (∀ v, (C'.procState p).s v ≤ target v) ∧
         (∀ j, C'.mem j = target) ∧
         (C'.procState p).phase = .poisedSwap ⟨0, by omega⟩) := by
  intro m
  induction m with
  | zero =>
    intro C j₀ hell _ hmem hph hne hcard
    let C₁ := (alg1ScanSwap n hn).step C p
    obtain ⟨hC₁, _, _, _, hcnt2, hwin⟩ := solo_sweep_step1 hn p target C j₀ hell hmem hph
    have hall1 : ∀ j : Fin (n - 1), C₁.mem j = target := by
      have hj₀_mem : j₀ ∈ Finset.univ.filter fun j : Fin (n - 1) => C.mem j ≠ target :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hne⟩
      intro j; dsimp only [C₁]; rw [hC₁]
      by_cases hj : j = j₀
      · subst hj; simp [Function.update_self]
      · simp only [Function.update_of_ne hj]; by_contra hne_t
        have hcard2 := Finset.one_lt_card.mpr ⟨j₀, hj₀_mem,
          j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_t⟩, fun h => hj h.symm⟩
        omega
    exact ⟨2, le_rfl, by rw [hcnt2], hwin hall1⟩
  | succ m ih =>
    intro C j₀ hell _ hmem hph hne hcard
    let C₁ := (alg1ScanSwap n hn).step C p
    obtain ⟨hC₁, hph1, hC1_mem_le, hupd1, hcnt2, hwin⟩ :=
      solo_sweep_step1 hn p target C j₀ hell hmem hph
    by_cases hall1 : ∀ j : Fin (n - 1), C₁.mem j = target
    · exact ⟨2, by omega, by rw [hcnt2]; omega, hwin hall1⟩
    · have hflt_sub : (Finset.univ.filter fun j : Fin (n - 1) => C₁.mem j ≠ target) ⊆
          (Finset.univ.filter fun j : Fin (n - 1) => C.mem j ≠ target).erase j₀ := by
        intro j hj; rw [Finset.mem_filter] at hj
        dsimp only [C₁] at hj
        refine Finset.mem_erase.mpr ⟨fun heq => by subst heq; exact hj.2 (by rw [hC₁]; simp [Function.update_self]),
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
        rw [hC₁] at hj
        have hjne : j ≠ j₀ := fun heq => by subst heq; exact hj.2 (by simp [Function.update_self])
        simpa [Function.update_of_ne hjne] using hj.2
      have hcard1 : (Finset.univ.filter fun j : Fin (n - 1) => C₁.mem j ≠ target).card ≤ m + 1 := by
        have h1 := Finset.card_le_card hflt_sub
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hne⟩)] at h1; omega
      let C₂ := (alg1ScanSwap n hn).step C₁ p
      have hmatch_f : allBufMatch C₁.mem target = false :=
        Bool.eq_false_iff.mpr fun h => hall1 ((allBufMatch_iff _ _).mp h)
      have hC₂_eq : C₂ = ⟨C₁.mem, Function.update C₁.procState p
          ⟨target, C₁.mem, (C₁.procState p).s, .poisedSwap (firstMismatchBuf hn C₁.mem target)⟩⟩ := by
        rw [show C₂ = (alg1ScanSwap n hn).step C₁ p from rfl, alg1ScanSwap_step_scan hn C₁ hph1]
        congr 1; funext q; by_cases hqp : q = p
        · rw [hqp]; simp only [Function.update_self, alg1AfterScan]
          rw [hupd1]; simp only [hmatch_f, Bool.false_eq_true, ↓reduceIte]
        · simp only [Function.update_of_ne hqp]
      obtain ⟨k', hk', hcnt', hres⟩ := ih C₂ (firstMismatchBuf hn C₁.mem target)
        (by rw [hC₂_eq]; simp [Function.update_self])
        (fun v => by rw [hC₂_eq]; dsimp only [C₁]; rw [hC₁]; simp [Function.update_self]; exact hmem j₀ v)
        (fun j v => by rw [hC₂_eq]; exact hC1_mem_le j v)
        (by rw [hC₂_eq]; simp [Function.update_self])
        (by rw [hC₂_eq]; exact (firstMismatchBuf_spec hn C₁.mem target hall1).1)
        (by rw [hC₂_eq]; exact hcard1)
      refine ⟨2 + k', by omega, ?_, ?_⟩
      · rw [countSoloScans_shift, hcnt2,
          show (alg1ScanSwap n hn).exec C (List.replicate 2 p) = C₂ from rfl]; omega
      · rw [List.replicate_add, ScanSwapAlgo.exec_append,
          show (alg1ScanSwap n hn).exec C (List.replicate 2 p) = C₂ from rfl]; exact hres

/-- **`Lemma 8.7` (`Algorithm 1` Solo Termination, `[EllenGS16-E6]`):** Starting from any
configuration `C` (and hence any reachable configuration), any process `p` decides in a solo
execution within at most `6n - 4` steps and at most `3n - 2` scans. -/
theorem lemma87_solo_termination {n : ℕ} (hn : 2 ≤ n)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) (p : Fin n) :
    ∃ t ≤ 6 * n - 4, countSoloScans hn C p t ≤ 3 * n - 2 ∧
      ((alg1ScanSwap n hn).decided
        (((alg1ScanSwap n hn).exec C (List.replicate t p)).procState p)).isSome = true := by
  have from_scan : ∀ C0 : ScanSwapConfig (alg1ScanSwap n hn),
      (C0.procState p).phase = .scan →
      ∃ t ≤ 6 * n - 5, countSoloScans hn C0 p t ≤ 3 * n - 2 ∧
        ((alg1ScanSwap n hn).decided
          (((alg1ScanSwap n hn).exec C0 (List.replicate t p)).procState p)).isSome = true := by
    intro C0 hph0
    -- Round 1: reach either `.done` or `.poisedSwap 0` with `∀ j, mem j = ell1`.
    let ell1 := alg1UpdateEll n (C0.procState p).ell (C0.procState p).s C0.mem
    have hround1 : ∃ t1 ≤ 2 * n - 1, countSoloScans hn C0 p t1 ≤ n ∧
        let C1 := (alg1ScanSwap n hn).exec C0 (List.replicate t1 p)
        (∃ out, (C1.procState p).phase = .done out) ∨
        ((C1.procState p).ell = Function.update ell1 (pickMaxIdx (by omega) ell1)
           (ell1 (pickMaxIdx (by omega) ell1) + 1) ∧
         (∀ v, (C1.procState p).s v ≤ ell1 v) ∧
         (∀ j, C1.mem j = ell1) ∧
         (C1.procState p).phase = .poisedSwap ⟨0, by omega⟩) := by
      let C_a := (alg1ScanSwap n hn).step C0 p
      have hcnt1 : countSoloScans hn C0 p 1 = 1 := by
        rw [countSoloScans_succ, List.replicate_zero, ScanSwapAlgo.exec_nil, hph0]; rfl
      by_cases hall0 : ∀ j : Fin (n - 1), C0.mem j = ell1
      · refine ⟨1, by omega, by rw [hcnt1]; omega, ?_⟩
        rw [List.replicate_one, ScanSwapAlgo.exec_cons, ScanSwapAlgo.exec_nil,
          alg1ScanSwap_step_scan hn C0 hph0]
        dsimp only; rw [Function.update_self]; unfold alg1AfterScan; dsimp only
        have hm0 : allBufMatch C0.mem ell1 = true := (allBufMatch_iff _ _).mpr hall0
        rw [show alg1UpdateEll n (C0.procState p).ell (C0.procState p).s C0.mem = ell1 from rfl]
        simp only [hm0, ↓reduceIte]
        by_cases hlead0 : hasLeadTwo ell1 (pickMaxIdx (by omega) ell1) = true
        · left; refine ⟨pickMaxIdx (by omega) ell1, ?_⟩; simp only [hlead0, ↓reduceIte]
        · right
          simp only [hlead0]
          exact ⟨rfl, fun v => s_le_alg1UpdateEll _ _ _ _ v, hall0, rfl⟩
      · have hm0_f : allBufMatch C0.mem ell1 = false :=
          Bool.eq_false_iff.mpr fun h => hall0 ((allBufMatch_iff _ _).mp h)
        have hCa_eq : C_a = ⟨C0.mem,
            Function.update C0.procState p
              ⟨ell1, C0.mem, (C0.procState p).s,
                .poisedSwap (firstMismatchBuf hn C0.mem ell1)⟩⟩ := by
          rw [show C_a = (alg1ScanSwap n hn).step C0 p from rfl, alg1ScanSwap_step_scan hn C0 hph0]
          congr 1; funext q; by_cases hqp : q = p
          · rw [hqp]; simp only [Function.update_self, alg1AfterScan]
            rw [show alg1UpdateEll n (C0.procState p).ell (C0.procState p).s C0.mem = ell1 from rfl]
            simp only [hm0_f, Bool.false_eq_true, ↓reduceIte]
          · simp only [Function.update_of_ne hqp]
        have hcard0 : (Finset.univ.filter fun j : Fin (n - 1) => C_a.mem j ≠ ell1).card ≤ (n - 2) + 1 := by
          rw [hCa_eq, show n - 2 + 1 = n - 1 by omega]
          exact filter_ne_card_le C0.mem ell1
        obtain ⟨k1, hk1, hcntk1, hres1⟩ := solo_sweep_phase hn p ell1 (n - 2) C_a
          (firstMismatchBuf hn C0.mem ell1)
          (by rw [hCa_eq]; simp [Function.update_self])
          (fun v => by rw [hCa_eq]; simp [Function.update_self]; exact s_le_alg1UpdateEll _ _ _ _ v)
          (fun j v => by rw [hCa_eq]; exact mem_le_alg1UpdateEll _ _ _ _ j v)
          (by rw [hCa_eq]; simp [Function.update_self])
          (by rw [hCa_eq]; exact (firstMismatchBuf_spec hn C0.mem ell1 hall0).1)
          hcard0
        refine ⟨1 + k1, by omega, ?_, ?_⟩
        · rw [countSoloScans_shift, hcnt1, List.replicate_one, ScanSwapAlgo.exec_cons,
            ScanSwapAlgo.exec_nil, show (alg1ScanSwap n hn).step C0 p = C_a from rfl]
          omega
        · rw [List.replicate_add, ScanSwapAlgo.exec_append, List.replicate_one,
            ScanSwapAlgo.exec_cons, ScanSwapAlgo.exec_nil,
            show (alg1ScanSwap n hn).step C0 p = C_a from rfl]
          rcases hres1 with hd | ⟨_, hell1', hs1', hmem1', hph1'⟩
          · exact Or.inl ⟨pickMaxIdx (by omega) ell1, hd⟩
          · exact Or.inr ⟨hell1', hs1', hmem1', hph1'⟩
    rcases hround1 with ⟨t1, ht1_le, hcnt1_le, hres1⟩
    let C1 := (alg1ScanSwap n hn).exec C0 (List.replicate t1 p)
    rcases hres1 with ⟨out, hout⟩ | ⟨hell1', hs1', hmem1', hph1'⟩
    · refine ⟨t1, by omega, by omega, ?_⟩
      change (match (C1.procState p).phase with | .done o => some o | _ => none).isSome = true
      rw [hout]; rfl
    · let vStar := pickMaxIdx (by omega) ell1
      let ell2 := Function.update ell1 vStar (ell1 vStar + 1)
      have hupd_ge : ∀ (f : Fin n → ℕ) v, f v ≤ Function.update f vStar (f vStar + 1) v := fun f v => by
        by_cases hv : v = vStar <;> simp [hv]
      have hne_0 : C1.mem ⟨0, by omega⟩ ≠ ell2 := fun heq => by
        have hv := congrFun heq vStar; rw [hmem1' ⟨0, by omega⟩] at hv
        simp only [ell2, Function.update_self] at hv; omega
      have hcard1 : (Finset.univ.filter fun j : Fin (n - 1) => C1.mem j ≠ ell2).card ≤ (n - 2) + 1 := by
        rw [show n - 2 + 1 = n - 1 by omega]; exact filter_ne_card_le C1.mem ell2
      obtain ⟨k2, hk2, hcntk2, hres2⟩ := solo_sweep_phase hn p ell2 (n - 2) C1 ⟨0, by omega⟩
        hell1' (fun v => le_trans (hs1' v) (hupd_ge ell1 v))
        (fun j v => by rw [hmem1' j]; exact hupd_ge ell1 v) hph1' hne_0 hcard1
      let C2 := (alg1ScanSwap n hn).exec C1 (List.replicate k2 p)
      rcases hres2 with hd2 | ⟨_, hell2', hs2', hmem2', hph2'⟩
      · refine ⟨t1 + k2, by omega, ?_, ?_⟩
        · rw [countSoloScans_shift]; exact Nat.le_trans (Nat.add_le_add hcnt1_le hcntk2) (by omega)
        · rw [List.replicate_add, ScanSwapAlgo.exec_append]
          change (match (C2.procState p).phase with | .done o => some o | _ => none).isSome = true
          rw [hd2]; rfl
      · have hvStar2 : pickMaxIdx (by omega) ell2 = vStar := by
          by_contra hne2
          have h1 := pickMaxIdx_eq (by omega : 1 ≤ n) ell2
          have h2 : ell2 (pickMaxIdx (by omega) ell2) ≤ finMax ell1 := by
            simp only [ell2, Function.update_of_ne hne2]; exact le_finMax ell1 _
          have h3 := le_finMax ell2 vStar
          have h4 : ell2 vStar = finMax ell1 + 1 := by simp only [ell2, Function.update_self, vStar, pickMaxIdx_eq]
          omega
        let ell3 := Function.update ell2 vStar (ell2 vStar + 1)
        have hne_0' : C2.mem ⟨0, by omega⟩ ≠ ell3 := fun heq => by
          have hv := congrFun heq vStar; rw [hmem2' ⟨0, by omega⟩] at hv
          simp only [ell3, Function.update_self] at hv; omega
        have hcard2 : (Finset.univ.filter fun j : Fin (n - 1) => C2.mem j ≠ ell3).card ≤ (n - 2) + 1 := by
          rw [show n - 2 + 1 = n - 1 by omega]; exact filter_ne_card_le C2.mem ell3
        obtain ⟨k3, hk3, hcntk3, hres3⟩ := solo_sweep_phase hn p ell3 (n - 2) C2 ⟨0, by omega⟩
          (by rw [hell2', hvStar2]) (fun v => le_trans (hs2' v) (hupd_ge ell2 v))
          (fun j v => by rw [hmem2' j]; exact hupd_ge ell2 v) hph2' hne_0' hcard2
        have hlead3 : hasLeadTwo ell3 (pickMaxIdx (by omega) ell3) = true := by
          have hvStar3 : pickMaxIdx (by omega) ell3 = vStar := by
            by_contra hne3
            have h1 := pickMaxIdx_eq (by omega : 1 ≤ n) ell3
            have h2 : ell3 (pickMaxIdx (by omega) ell3) ≤ finMax ell1 := by
              change Function.update ell2 vStar _ _ ≤ _; rw [Function.update_of_ne hne3]
              change Function.update ell1 vStar _ _ ≤ _; rw [Function.update_of_ne hne3]; exact le_finMax ell1 _
            have h3 := le_finMax ell3 vStar
            have h4 : ell3 vStar = finMax ell1 + 2 := by
              simp only [ell3, Function.update_self, ell2, vStar, pickMaxIdx_eq]
            omega
          rw [hvStar3]
          refine (hasLeadTwo_iff ell3 vStar).mpr fun v' hv' => ?_
          simp only [ell3, Function.update_self, Function.update_of_ne hv', ell2, vStar, pickMaxIdx_eq]
          have := le_finMax ell1 v'; omega
        rcases hres3 with hd3 | ⟨hfalse, _⟩
        · refine ⟨t1 + k2 + k3, by omega, ?_, ?_⟩
          · rw [countSoloScans_shift, countSoloScans_shift, List.replicate_add,
              ScanSwapAlgo.exec_append,
              show (alg1ScanSwap n hn).exec C0 (List.replicate t1 p) = C1 from rfl,
              show (alg1ScanSwap n hn).exec C1 (List.replicate k2 p) = C2 from rfl]
            omega
          · rw [List.replicate_add, ScanSwapAlgo.exec_append, List.replicate_add,
              ScanSwapAlgo.exec_append]
            change (match (((alg1ScanSwap n hn).exec C2 (List.replicate k3 p)).procState p).phase with
              | .done o => some o | _ => none).isSome = true
            rw [hd3]; rfl
        · rw [hlead3] at hfalse; cases hfalse
  cases hph : (C.procState p).phase with
  | done out =>
    refine ⟨0, Nat.zero_le _, Nat.zero_le _, ?_⟩
    change (match (C.procState p).phase with | .done o => some o | _ => none).isSome = true
    rw [hph]; rfl
  | scan =>
    obtain ⟨t, ht, hcnt, hd⟩ := from_scan C hph
    exact ⟨t, by omega, hcnt, hd⟩
  | poisedSwap j =>
    let C1 := (alg1ScanSwap n hn).step C p
    have hph1 : (C1.procState p).phase = .scan := by
      rw [show C1 = (alg1ScanSwap n hn).step C p from rfl, alg1ScanSwap_step_poisedSwap hn C hph]
      simp [Function.update_self]
    have hcnt1 : countSoloScans hn C p 1 = 0 := by
      rw [countSoloScans_succ, List.replicate_zero, ScanSwapAlgo.exec_nil, hph]; rfl
    obtain ⟨t, ht, hcnt, hd⟩ := from_scan C1 hph1
    refine ⟨1 + t, by omega, ?_, ?_⟩
    · rw [countSoloScans_shift, hcnt1, List.replicate_one, ScanSwapAlgo.exec_cons,
        ScanSwapAlgo.exec_nil, show (alg1ScanSwap n hn).step C p = C1 from rfl]
      omega
    · rw [List.replicate_add, ScanSwapAlgo.exec_append, List.replicate_one,
        ScanSwapAlgo.exec_cons, ScanSwapAlgo.exec_nil,
        show (alg1ScanSwap n hn).step C p = C1 from rfl]
      exact hd

/-- **`Theorem 8.8` (Part A — Anonymous `{scan, swap}` Upper Bound, `[EllenGS16-E6]`):**
For `n ≥ 2`, `alg1ScanSwap n hn` is anonymous and solves `n`-valued obstruction-free consensus
using only `n - 1` shared `{scan, swap}` memory locations (and at most `3n - 2` solo scans). -/
theorem theorem88a_anon_scan_swap_consensus (n : ℕ) (hn : 2 ≤ n) :
    IsAnonymousScanSwap (alg1ScanSwap n hn) ∧
    SolvesOFConsensusScanSwap (alg1ScanSwap n hn) ∧
    (∀ C, ∀ p : Fin n, ∃ t ≤ 6 * n - 4, countSoloScans hn C p t ≤ 3 * n - 2 ∧
      ((alg1ScanSwap n hn).decided
        (((alg1ScanSwap n hn).exec C (List.replicate t p)).procState p)).isSome = true) :=
  ⟨alg1ScanSwap_anonymous n hn,
   { agreement := lemma85_agreement hn
     validity := lemma86_strong_validity hn
     obstructionFree := fun C _ p => by
       obtain ⟨t, _, _, ht⟩ := lemma87_solo_termination hn C p
       exact ⟨t, ht⟩ },
   fun C p => lemma87_solo_termination hn C p⟩

end ScanSwapAlg1

/-! ## Section 8.2: Non-Anonymous `(pid, seq)` `{read, swap}` (`[E7]`) & `Ovens23` Pairing -/

section ReadSwapAlg1

open PNP.Ovens23SwapModelCore
open PNP.Ovens23ReadableSwapBoundsTheorem
open PNP.HelmiHPW11TimestampModelCore

/-- **Counterexample (`[EllenGS16-E7]`):** Unstamped `{read, swap}` double-collects fail
linearizability under a `3`-process ABA trace: location `0` (of `2` locations initialized to
`fun _ => 0 : Fin 3 → ℕ`) is swapped to `![1, 0, 0]` (`A → B`) and back to `fun _ => 0` (`B → A`)
between two identical collects `c₁` and `c₂`, violating `IsABAFree` and atomic snapshot equality. -/
theorem erratum_E7_anonymous_aba_non_linearizable :
    let initVal : Fin 2 → (Fin 3 → ℕ) := fun _ _ => 0
    let H : WriteHistory 2 (Fin 3 → ℕ) :=
      [none, some (⟨0, by decide⟩, ![1, 0, 0]), some (⟨0, by decide⟩, fun _ => 0), none]
    let c₁ : Collect 2 :=
      { readIdx := fun _ => 0, startIdx := 0, endIdx := 0, hbounds := fun _ => ⟨le_rfl, le_rfl⟩ }
    let c₂ : Collect 2 :=
      { readIdx := fun _ => 4, startIdx := 4, endIdx := 4, hbounds := fun _ => ⟨le_rfl, le_rfl⟩ }
    c₁.endIdx ≤ c₂.startIdx ∧
    c₁.view initVal H = c₂.view initVal H ∧
    ¬ IsABAFree initVal H ∧
    ∃ tStar, c₁.endIdx ≤ tStar ∧ tStar ≤ c₂.startIdx ∧
      memAfter initVal H tStar ≠ c₁.view initVal H := by
  dsimp only
  refine ⟨by decide, ?_, ?_, 2, by decide, by decide, ?_⟩
  · funext j; fin_cases j <;> rfl
  · rintro ⟨hne_init, _⟩
    exact hne_init 2 (by decide) ⟨0, by decide⟩ (fun _ => 0) rfl rfl
  · intro heq
    have h0 := congrFun (congrFun heq ⟨0, by decide⟩) ⟨0, by decide⟩
    simp [memAfter, Collect.view] at h0

/-- ABA-free tagged payload written into `readableSwapObjSpec` by non-anonymous `Algorithm 1`
(`[EllenGS16-E7]`): `(pid, seq, ℓ)` guarantees global uniqueness of every written value. -/
structure SwapStamp (n : ℕ) where
  -- Identifier of the swapping process.
  pid : Fin n
  -- Per-process strictly increasing swap counter.
  seq : ℕ
  -- Vector `ℓ` carried by the swap.
  vec : Fin n → ℕ
  deriving DecidableEq

/-- Unpack the `Fin n → ℕ` vector from an optional `SwapStamp`, returning `0` on `none`. -/
def unpackStamp {n : ℕ} : Option (SwapStamp n) → Fin n → ℕ
  | none => fun _ => 0
  | some st => st.vec

/-- Sub-phase of the `{read, swap}` simulation inside `Algorithm 1`'s `scan()`:
either `.idle` or `.collect firstPass j prev acc`. -/
inductive Alg1CollectPhase (n : ℕ) where
  | idle
  | collect (firstPass : Bool) (j : Fin (n - 1)) (prev acc : Fin (n - 1) → Option (SwapStamp n))

/-- Full local state of non-anonymous `{read, swap}` `Algorithm 1` (`[EllenGS16-E7]`). -/
structure Alg1RSState (n : ℕ) where
  -- Underlying `Algorithm 1` variables `(ℓ, a, s, phase)`.
  core : Alg1State n
  -- Monotonic per-process swap counter ensuring `IsABAFree` writes.
  seq : ℕ
  -- Current double-collect stage inside `scan()`.
  sub : Alg1CollectPhase n

/-- Computable equality check on `Fin (n - 1) → Option (SwapStamp n)`. -/
def vecStampEq {n : ℕ} (u v : Fin (n - 1) → Option (SwapStamp n)) : Bool :=
  (findFirstFin (fun i => decide (u i ≠ v i))).isNone

/-- `vecStampEq u v = true` iff `u = v`. -/
lemma vecStampEq_iff {n : ℕ} (u v : Fin (n - 1) → Option (SwapStamp n)) :
    vecStampEq u v = true ↔ u = v := by
  unfold vecStampEq
  constructor
  · intro h
    cases hfind : findFirstFin (fun i => decide (u i ≠ v i)) with
    | some _ => rw [hfind] at h; cases h
    | none =>
      funext i
      have hf := (findFirstFin_none (fun i => decide (u i ≠ v i))).mp hfind i
      by_contra hne
      simp [hne] at hf
  · intro heq
    subst heq
    have hnone : findFirstFin (fun i : Fin (n - 1) => decide (u i ≠ u i)) = none :=
      (findFirstFin_none _).mpr fun i => by simp
    rw [hnone]; rfl

/-- Local transition of `alg1ReadSwap` upon receiving object response `resp`. -/
def alg1RSAfterObj {n : ℕ} (hn : 2 ≤ n) (st : Alg1RSState n)
    (resp : Option (SwapStamp n)) : Alg1RSState n :=
  match st.core.phase with
  | .done _ => st
  | .poisedSwap _ =>
    { core := { ell := st.core.ell, a := st.core.a, s := unpackStamp resp, phase := .scan }
      seq := st.seq + 1
      sub := .collect true ⟨0, by omega⟩ (fun _ => none) (fun _ => none) }
  | .scan =>
    match st.sub with
    | .idle => st
    | .collect firstPass j prev acc =>
      let acc' := Function.update acc j resp
      if h : j.val + 1 < n - 1 then
        { st with sub := .collect firstPass ⟨j.val + 1, h⟩ prev acc' }
      else if !firstPass && vecStampEq prev acc' then
        let memVec : Fin (n - 1) → Fin n → ℕ := fun i => unpackStamp (acc' i)
        { st with core := alg1AfterScan n hn st.core memVec, sub := .idle }
      else
        { st with sub := .collect false ⟨0, by omega⟩ acc' (fun _ => none) }

/-- Non-anonymous `(pid, seq)` `{read, swap}` `Algorithm 1` over `n - 1` `readableSwapObjSpec`
locations (`n ≥ 2`, `Theorem 8.8`, `[EllenGS16-E7]`). -/
@[reducible] def alg1ReadSwap (n : ℕ) (hn : 2 ≤ n) :
    DetAlgo n (n - 1) (fun _ => readableSwapObjSpec (Option (SwapStamp n)) none) (Fin n) (Fin n) where
  State := Alg1RSState n
  initState := fun _ x =>
    { core := { ell := fun v => if v = x then 1 else 0, a := fun _ _ => 0, s := fun _ => 0, phase := .scan }
      seq := 0, sub := .collect true ⟨0, by omega⟩ (fun _ => none) (fun _ => none) }
  decided := fun st => match st.core.phase with | .done out => some out | _ => none
  nextAct := fun p st =>
    match st.core.phase with
    | .done _ => none
    | .poisedSwap j => some ⟨j, .swap (some ⟨p, st.seq, st.core.ell⟩)⟩
    | .scan => match st.sub with | .idle => none | .collect _ j _ _ => some ⟨j, .read⟩
  stepLocal := fun _ st => st
  stepObj := fun _ st _ resp => alg1RSAfterObj hn st resp
  stepLocal_decided_mono := fun _ _ _ hv => hv
  stepObj_decided_mono := fun _ st _ _ v hv => by
    cases hph : st.core.phase with
    | done out => unfold alg1RSAfterObj; rw [hph]; exact hv
    | poisedSwap _ | scan => simp [hph] at hv

/-- Step-level configuration accessor for `alg1ReadSwap`. -/
def rsCfg {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) (t : ℕ) :
    DetConfig (alg1ReadSwap n hn) :=
  (alg1ReadSwap n hn).exec ((alg1ReadSwap n hn).initConfig inp) (α.take t)

private lemma rsCfg_succ {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {t : ℕ} (ht : t < α.length) :
    rsCfg hn inp α (t + 1) = (alg1ReadSwap n hn).step (rsCfg hn inp α t) (α[t]'ht) := by
  unfold rsCfg
  rw [List.take_succ_eq_append_getElem ht, DetAlgo.exec_append, DetAlgo.exec_cons,
    DetAlgo.exec_nil]

private lemma alg1ReadSwap_step_done {n : ℕ} {hn : 2 ≤ n}
    (C : DetConfig (alg1ReadSwap n hn)) {q out} (h : (C.procState q).core.phase = .done out) :
    (alg1ReadSwap n hn).step C q = C := by
  unfold DetAlgo.step; dsimp only [alg1ReadSwap, readableSwapObjSpec]; rw [h]

private lemma alg1ReadSwap_step_poised {n : ℕ} {hn : 2 ≤ n}
    (C : DetConfig (alg1ReadSwap n hn)) {q j} (h : (C.procState q).core.phase = .poisedSwap j) :
    (alg1ReadSwap n hn).step C q =
      ⟨fun o' => if o' = j then some ⟨q, (C.procState q).seq, (C.procState q).core.ell⟩ else C.objVal o',
       Function.update C.procState q
         ⟨⟨(C.procState q).core.ell, (C.procState q).core.a,
            unpackStamp (C.objVal j : Option (SwapStamp n)), .scan⟩,
          (C.procState q).seq + 1,
          .collect true ⟨0, by omega⟩ (fun _ => none) (fun _ => none)⟩⟩ := by
  unfold DetAlgo.step; dsimp only [alg1ReadSwap, readableSwapObjSpec]; rw [h]; dsimp only
  simp only [alg1RSAfterObj, h]
  exact congrArg₂ DetConfig.mk (funext fun o' => by by_cases ho : o' = j <;> simp [ho]) rfl

private lemma alg1ReadSwap_step_scan_idle {n : ℕ} {hn : 2 ≤ n}
    (C : DetConfig (alg1ReadSwap n hn)) {q} (h : (C.procState q).core.phase = .scan)
    (hs : (C.procState q).sub = .idle) :
    (alg1ReadSwap n hn).step C q = C := by
  unfold DetAlgo.step; dsimp only [alg1ReadSwap, readableSwapObjSpec]; rw [h, hs]; dsimp only
  refine congrArg₂ DetConfig.mk rfl ?_
  funext r; by_cases hr : r = q
  · rw [hr, Function.update_self]
  · rw [Function.update_of_ne hr]

private lemma alg1ReadSwap_step_scan_collect {n : ℕ} {hn : 2 ≤ n}
    (C : DetConfig (alg1ReadSwap n hn)) {q fp j prev acc}
    (h : (C.procState q).core.phase = .scan)
    (hs : (C.procState q).sub = .collect fp j prev acc) :
    (alg1ReadSwap n hn).step C q =
      ⟨C.objVal,
       Function.update C.procState q
         (alg1RSAfterObj hn (C.procState q) (C.objVal j : Option (SwapStamp n)))⟩ := by
  unfold DetAlgo.step; dsimp only [alg1ReadSwap, readableSwapObjSpec]; rw [h, hs]; dsimp only
  refine congrArg₂ DetConfig.mk ?_ rfl
  funext o'; by_cases ho : o' = j
  · subst ho; simp
  · simp [ho]

/-- Write event recorded in `WriteHistory (n - 1) (Option (SwapStamp n))` at step `t`. -/
def rsWriteEvent {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) (t : ℕ) :
    Option (Fin (n - 1) × Option (SwapStamp n)) :=
  if ht : t < α.length then
    let p := α[t]'ht
    let st := (rsCfg hn inp α t).procState p
    match st.core.phase with
    | .poisedSwap j => some (j, some ⟨p, st.seq, st.core.ell⟩)
    | _ => none
  else none

/-- Full write history of `alg1ReadSwap` along schedule `α`. -/
def rsWriteHistory {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) :
    WriteHistory (n - 1) (Option (SwapStamp n)) :=
  (List.range α.length).map (rsWriteEvent hn inp α)

private lemma rsWriteHistory_length {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n)
    (α : List (Fin n)) : (rsWriteHistory hn inp α).length = α.length := by
  simp [rsWriteHistory]

private lemma rsCfg_objVal_eq_memAfter {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n)
    (α : List (Fin n)) : ∀ k ≤ α.length, ∀ j : Fin (n - 1),
      (rsCfg hn inp α k).objVal j = memAfter (fun _ => none) (rsWriteHistory hn inp α) k j := by
  intro k hk j
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < α.length := hk
    rw [rsCfg_succ hn inp α hk_lt]
    have hmem_succ : memAfter (fun _ => none) (rsWriteHistory hn inp α) (k + 1) j =
        match rsWriteEvent hn inp α k with
        | some (j', v) =>
          if j = j' then v else memAfter (fun _ => none) (rsWriteHistory hn inp α) k j
        | none => memAfter (fun _ => none) (rsWriteHistory hn inp α) k j := by
      simp only [memAfter, rsWriteHistory, List.getElem?_map, List.getElem?_range hk_lt,
        Option.map_some]
      cases rsWriteEvent hn inp α k <;> rfl
    rw [hmem_succ, ← ih (Nat.le_of_lt hk_lt)]
    unfold DetAlgo.step rsWriteEvent; dsimp only [alg1ReadSwap]
    simp only [hk_lt, ↓reduceDIte]
    cases hph : ((rsCfg hn inp α k).procState (α[k]'hk_lt)).core.phase with
    | done _ => rfl
    | poisedSwap j0 =>
      dsimp only
      by_cases hj : j = j0
      · subst hj; simp [readableSwapObjSpec]
      · simp [hj]
    | scan =>
      cases hsub : ((rsCfg hn inp α k).procState (α[k]'hk_lt)).sub with
      | idle => rfl
      | collect _ j0 _ _ =>
        dsimp only; by_cases hj : j = j0
        · subst hj; simp [readableSwapObjSpec]
        · simp [hj, readableSwapObjSpec]

private lemma rsCfg_seq_mono_and_inc {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n)
    (α : List (Fin n)) :
    ∀ t₁ t₂, t₁ < t₂ → t₂ < α.length → ∀ p : Fin n,
      ((rsCfg hn inp α t₁).procState p).seq ≤ ((rsCfg hn inp α t₂).procState p).seq ∧
      (∀ j : Fin (n - 1),
        rsWriteEvent hn inp α t₁ =
          some (j, some ⟨p, ((rsCfg hn inp α t₁).procState p).seq,
            ((rsCfg hn inp α t₁).procState p).core.ell⟩) →
        ((rsCfg hn inp α t₁).procState p).seq < ((rsCfg hn inp α t₂).procState p).seq) := by
  have hstep_le : ∀ k (hk : k < α.length) p,
      ((rsCfg hn inp α k).procState p).seq ≤ ((rsCfg hn inp α (k + 1)).procState p).seq := by
    intro k hk p
    rw [rsCfg_succ hn inp α hk]
    by_cases hkp : p = α[k]'hk
    · subst hkp; unfold DetAlgo.step; dsimp only [alg1ReadSwap]
      cases hph : ((rsCfg hn inp α k).procState (α[k]'hk)).core.phase with
      | done _ => exact Nat.le_refl _
      | poisedSwap _ => simp only [hph, Function.update_self, alg1RSAfterObj]; omega
      | scan =>
        cases hsub : ((rsCfg hn inp α k).procState (α[k]'hk)).sub with
        | idle => dsimp only; rw [Function.update_self]
        | collect _ _ _ _ =>
          simp only [hph, hsub, Function.update_self, alg1RSAfterObj]; split_ifs <;> exact Nat.le_refl _
    · rw [DetAlgo.step_procState_ne _ _ _ hkp]
  have hmono : ∀ a b, a ≤ b → b ≤ α.length → ∀ p,
      ((rsCfg hn inp α a).procState p).seq ≤ ((rsCfg hn inp α b).procState p).seq := by
    intro a b hab hb p
    induction b with
    | zero => rw [show a = 0 by omega]
    | succ b ih =>
      by_cases ha : a = b + 1
      · rw [ha]
      · exact le_trans (ih (by omega) (Nat.le_of_lt hb)) (hstep_le b hb p)
  intro t₁ t₂ h12 ht2 p
  refine ⟨hmono t₁ t₂ (Nat.le_of_lt h12) (Nat.le_of_lt ht2) p, fun j hwr => ?_⟩
  have ht1 : t₁ < α.length := lt_trans h12 ht2
  unfold rsWriteEvent at hwr; simp only [ht1, ↓reduceDIte] at hwr
  cases hph : ((rsCfg hn inp α t₁).procState (α[t₁]'ht1)).core.phase with
  | done _ | scan => rw [hph] at hwr; cases hwr
  | poisedSwap _ =>
    rw [hph] at hwr; dsimp only at hwr
    have hp_t1 : α[t₁]'ht1 = p :=
      congrArg SwapStamp.pid (Option.some.inj (Prod.mk.inj (Option.some.inj hwr)).2)
    have hinc1 : ((rsCfg hn inp α t₁).procState p).seq <
        ((rsCfg hn inp α (t₁ + 1)).procState p).seq := by
      rw [rsCfg_succ hn inp α ht1]
      unfold DetAlgo.step; dsimp only [alg1ReadSwap]
      rw [hp_t1] at hph ⊢; rw [hph]; dsimp only
      simp only [Function.update_self, alg1RSAfterObj, hph]; exact Nat.lt_succ_self _
    exact lt_of_lt_of_le hinc1 (hmono (t₁ + 1) t₂ h12 (Nat.le_of_lt ht2) p)

/-- **`alg1ReadSwap` Write History is `IsABAFree` (`[EllenGS16-E7]`):** Because every write
tags `(pid, seq, vec)` (`≠ none`) with strictly increasing per-process `seq`, no value ever
matches initial `none` or repeats at any location. -/
theorem alg1ReadSwap_writeHistory_abaFree {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n)
    (α : List (Fin n)) :
    IsABAFree (fun _ => none) (rsWriteHistory hn inp α) := by
  have extract : ∀ t (ht : t < α.length) j v,
      rsWriteEvent hn inp α t = some (j, v) →
      ∃ st : SwapStamp n, v = some st ∧
        st = ⟨α[t]'ht, ((rsCfg hn inp α t).procState (α[t]'ht)).seq,
          ((rsCfg hn inp α t).procState (α[t]'ht)).core.ell⟩ := by
    intro t ht j v hwr
    unfold rsWriteEvent at hwr; simp only [ht, ↓reduceDIte] at hwr
    cases hph : ((rsCfg hn inp α t).procState (α[t]'ht)).core.phase with
    | done _ | scan => rw [hph] at hwr; cases hwr
    | poisedSwap _ =>
      rw [hph] at hwr; dsimp only at hwr
      exact ⟨_, (Prod.mk.inj (Option.some.inj hwr)).2.symm, rfl⟩
  constructor
  · intro t ht j v hH
    rw [rsWriteHistory_length] at ht
    simp only [rsWriteHistory, List.getElem_map, List.getElem_range] at hH
    obtain ⟨st, rfl, _⟩ := extract t ht j v hH
    simp
  · intro t₁ t₂ ht₁ ht₂ j v₁ v₂ h12 hH₁ hH₂ heq
    rw [rsWriteHistory_length] at ht₁ ht₂
    simp only [rsWriteHistory, List.getElem_map, List.getElem_range] at hH₁ hH₂
    obtain ⟨st₁, rfl, hst₁⟩ := extract t₁ ht₁ j v₁ hH₁
    obtain ⟨st₂, rfl, hst₂⟩ := extract t₂ ht₂ j v₂ hH₂
    have hst : st₁ = st₂ := Option.some.inj heq
    have hp2 : α[t₂]'ht₂ = α[t₁]'ht₁ := by
      have := congrArg SwapStamp.pid hst; rw [hst₁, hst₂] at this; exact this.symm
    have hinc := (rsCfg_seq_mono_and_inc hn inp α t₁ t₂ h12 ht₂ (α[t₁]'ht₁)).2 j
      (by rw [← hst₁]; exact hH₁)
    have hseq_eq : ((rsCfg hn inp α t₁).procState (α[t₁]'ht₁)).seq =
        ((rsCfg hn inp α t₂).procState (α[t₂]'ht₂)).seq := by
      have := congrArg SwapStamp.seq hst; rw [hst₁, hst₂] at this; exact this
    rw [hp2] at hseq_eq; omega

private structure CollectMeta (n : ℕ) where
  prevStart : ℕ
  curStart : ℕ
  prevReads : Fin (n - 1) → ℕ
  curReads : Fin (n - 1) → ℕ

private def initCollectMeta (n : ℕ) : CollectMeta n :=
  ⟨0, 0, fun _ => 0, fun _ => 0⟩

private def stepCollectMeta {n : ℕ} (_hn : 2 ≤ n) (st : Alg1RSState n) (t : ℕ)
    (resp : Option (SwapStamp n)) (m : CollectMeta n) : CollectMeta n :=
  match st.core.phase with
  | .done _ => m
  | .poisedSwap _ => ⟨t + 1, t + 1, fun _ => t + 1, fun _ => t + 1⟩
  | .scan =>
    match st.sub with
    | .idle => m
    | .collect firstPass j prev acc =>
      let acc' := Function.update acc j resp
      let cs' := if j.val = 0 then t else m.curStart
      let cr' := Function.update m.curReads j t
      if j.val + 1 < n - 1 then { m with curStart := cs', curReads := cr' }
      else if !firstPass && vecStampEq prev acc' then { m with curStart := cs', curReads := cr' }
      else ⟨cs', t + 1, cr', cr'⟩

private def metaAt {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) :
    ℕ → Fin n → CollectMeta n
  | 0, _ => initCollectMeta n
  | k + 1, q =>
    if hk : k < α.length then
      let p := α[k]'hk
      if q = p then
        let st := (rsCfg hn inp α k).procState p
        let resp :=
          match (alg1ReadSwap n hn).nextAct p st with
          | some ⟨o, _⟩ => (rsCfg hn inp α k).objVal o
          | none => none
        stepCollectMeta hn st k resp (metaAt hn inp α k p)
      else metaAt hn inp α k q
    else metaAt hn inp α k q

private def isWinCollect2 {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    (t₂ : ℕ) : Bool :=
  if ht : t₂ < α.length then
    let p := α[t₂]'ht
    let st := (rsCfg hn inp α t₂).procState p
    match st.core.phase, st.sub with
    | .scan, .collect false j prev acc =>
      if j.val + 1 < n - 1 then false
      else vecStampEq prev (Function.update acc j ((rsCfg hn inp α t₂).objVal j))
    | _, _ => false
  else false

private def winT1 {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) (t₂ : ℕ) : ℕ :=
  if ht : t₂ < α.length then
    (metaAt hn inp α t₂ (α[t₂]'ht)).prevReads ⟨n - 2, by omega⟩
  else 0

private def linEventAt {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    (t : ℕ) : Option (Fin n) :=
  if ht : t < α.length then
    let p := α[t]'ht
    match ((rsCfg hn inp α t).procState p).core.phase with
    | .poisedSwap _ => some p
    | _ =>
      if (findFirstFin (fun i : Fin α.length =>
          decide (isWinCollect2 hn inp α i.val = true ∧ winT1 hn inp α i.val = t))).isSome then
        some p
      else none
  else none

/-- Linearized `alg1ScanSwap` schedule prefix extracted from `α` (`[EllenGS16-E7]`). -/
def linSchedPrefix {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    (k : ℕ) : List (Fin n) :=
  (List.range k).filterMap (linEventAt hn inp α)

private def pSteps {n : ℕ} (α : List (Fin n)) (s : ℕ) : ℕ → Fin n → ℕ
  | 0, _ => 0
  | k + 1, p =>
    pSteps α s k p + if h : s ≤ k ∧ k < α.length then if α[k]'h.2 = p then 1 else 0 else 0

private lemma pSteps_succ {n : ℕ} (α : List (Fin n)) (s k : ℕ) (p : Fin n) :
    pSteps α s (k + 1) p =
      pSteps α s k p + if h : s ≤ k ∧ k < α.length then if α[k]'h.2 = p then 1 else 0 else 0 := rfl

private lemma pSteps_le_self {n : ℕ} (α : List (Fin n)) (s : ℕ) (p : Fin n) :
    ∀ {k}, k ≤ s → pSteps α s k p = 0 := by
  intro k hk; induction k with
  | zero => rfl
  | succ k ih => rw [pSteps_succ, ih (by omega), Nat.zero_add]; simp only [dite_eq_right_iff]; intro h; omega

private lemma pSteps_mono_start {n : ℕ} (α : List (Fin n)) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (k : ℕ) (p : Fin n) : pSteps α s₂ k p ≤ pSteps α s₁ k p := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [pSteps_succ, pSteps_succ]; split_ifs <;> omega

private lemma pSteps_solo_eq {n : ℕ} (α : List (Fin n)) (s : ℕ) (p : Fin n) :
    ∀ k ≤ α.length, s ≤ k → (∀ t (ht : t < α.length), s ≤ t → t < k → α[t]'ht = p) →
      pSteps α s k p = k - s := by
  intro k hk hsk hsolo; induction k with
  | zero => rw [show s = 0 by omega]; rfl
  | succ k ih =>
    by_cases hsk' : s ≤ k
    · rw [pSteps_succ]; have hkt : k < α.length := hk
      have hpk := hsolo k hkt hsk' (Nat.lt_succ_self k)
      have hc : s ≤ k ∧ k < α.length := ⟨hsk', hkt⟩
      have hstep1 : (if h : s ≤ k ∧ k < α.length then if α[k]'h.2 = p then 1 else 0 else 0) = 1 := by
        simp [hc, hpk]
      rw [hstep1, ih (Nat.le_of_lt hk) hsk' (fun t ht h1 h2 => hsolo t ht h1 (Nat.lt_succ_of_lt h2))]
      omega
    · rw [show k + 1 = s by omega, pSteps_le_self α s p le_rfl]; omega

private lemma metaAt_succ_eq {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {k : ℕ} (hk : k < α.length) :
    let p := α[k]'hk
    let st := (rsCfg hn inp α k).procState p
    let resp : Option (SwapStamp n) := match (alg1ReadSwap n hn).nextAct p st with
      | some ⟨o, _⟩ => (rsCfg hn inp α k).objVal o | none => none
    metaAt hn inp α (k + 1) p = stepCollectMeta hn st k resp (metaAt hn inp α k p) := by
  dsimp only; rw [metaAt]; simp only [hk, ↓reduceDIte, ↓reduceIte]

private lemma alg1ReadSwap_step_scan_collect_eq {n : ℕ} {hn : 2 ≤ n}
    (C : DetConfig (alg1ReadSwap n hn)) {q fp j prev acc} {r : Option (SwapStamp n)}
    (h : (C.procState q).core.phase = .scan) (hs : (C.procState q).sub = .collect fp j prev acc)
    (hr : (C.objVal j : Option (SwapStamp n)) = r) :
    (alg1ReadSwap n hn).step C q =
      ⟨C.objVal, Function.update C.procState q (alg1RSAfterObj hn (C.procState q) r)⟩ := by
  rw [alg1ReadSwap_step_scan_collect C h hs, hr]

private lemma metaAt_succ_scan_collect_eq {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {k : ℕ} (hk : k < α.length) {fp j prev acc} {r : Option (SwapStamp n)}
    (hph : ((rsCfg hn inp α k).procState (α[k]'hk)).core.phase = .scan)
    (hsub : ((rsCfg hn inp α k).procState (α[k]'hk)).sub = .collect fp j prev acc)
    (hr : ((rsCfg hn inp α k).objVal j : Option (SwapStamp n)) = r) :
    metaAt hn inp α (k + 1) (α[k]'hk) =
      stepCollectMeta hn ((rsCfg hn inp α k).procState (α[k]'hk)) k r (metaAt hn inp α k (α[k]'hk)) := by
  rw [metaAt_succ_eq hn inp α hk]; dsimp only [alg1ReadSwap, readableSwapObjSpec]; rw [hph, hsub]
  dsimp only; rw [hr]

private lemma metaAt_succ_ne {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {k : ℕ} (hk : k < α.length) {p : Fin n} (hkp : p ≠ α[k]'hk) :
    metaAt hn inp α (k + 1) p = metaAt hn inp α k p := by
  rw [metaAt]; simp only [hk, ↓reduceDIte, hkp, ↓reduceIte]

private lemma collectMeta_inv {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) :
    ∀ k (hk : k ≤ α.length) (p : Fin n),
      let st := (rsCfg hn inp α k).procState p
      let m := metaAt hn inp α k p
      match st.core.phase, st.sub with
      | .scan, .collect firstPass j prev acc =>
        m.prevStart ≤ m.curStart ∧ m.curStart ≤ k ∧
        pSteps α m.curStart k p = j.val ∧
        pSteps α m.prevStart k p = (if firstPass then 0 else n - 1) + j.val ∧
        (∀ s, m.prevStart ≤ s → s < k → ∀ hs : s < α.length, α[s]'hs = p →
          ((rsCfg hn inp α s).procState p).core.phase = .scan) ∧
        (∀ i : Fin (n - 1), i.val < j.val →
          m.curStart ≤ m.curReads i ∧ m.curReads i < k ∧
          memAfter (fun _ => none) (rsWriteHistory hn inp α) (m.curReads i) i = acc i) ∧
        (firstPass = false →
          m.prevStart ≤ m.prevReads ⟨n - 2, by omega⟩ ∧
          m.prevReads ⟨n - 2, by omega⟩ < m.curStart ∧
          (∀ i : Fin (n - 1),
            m.prevStart ≤ m.prevReads i ∧ m.prevReads i ≤ m.prevReads ⟨n - 2, by omega⟩ ∧
            memAfter (fun _ => none) (rsWriteHistory hn inp α) (m.prevReads i) i = prev i) ∧
          ∃ ht1 : m.prevReads ⟨n - 2, by omega⟩ < k,
            α[m.prevReads ⟨n - 2, by omega⟩]'(Nat.lt_of_lt_of_le ht1 hk) = p ∧
            ((rsCfg hn inp α (m.prevReads ⟨n - 2, by omega⟩)).procState p).core.phase = .scan ∧
            ¬ isWinCollect2 hn inp α (m.prevReads ⟨n - 2, by omega⟩) = true ∧
            (∃ first1 j1 prev1 acc1,
              ((rsCfg hn inp α (m.prevReads ⟨n - 2, by omega⟩)).procState p).sub =
                .collect first1 j1 prev1 acc1 ∧ ¬ j1.val + 1 < n - 1) ∧
            ∀ t', m.prevReads ⟨n - 2, by omega⟩ < t' → t' < k →
              ∀ ht' : t' < α.length, α[t']'ht' = p →
              ∃ j' prev' acc', j'.val < j.val ∧
                ((rsCfg hn inp α t').procState p).core.phase = .scan ∧
                ((rsCfg hn inp α t').procState p).sub = .collect false j' prev' acc')
      | _, _ => True := by
  intro k
  induction k with
  | zero =>
    intro _ _
    exact ⟨le_rfl, le_rfl, rfl, rfl, fun _ h1 _ => absurd h1 (by omega),
      fun i hi => absurd hi (Nat.not_lt_zero _), fun h => by cases h⟩
  | succ k ih =>
    intro hk p
    have hk_lt : k < α.length := hk
    specialize ih (Nat.le_of_lt hk_lt) p
    rw [rsCfg_succ hn inp α hk_lt]
    by_cases hkp : p = α[k]'hk_lt
    · subst hkp
      have hresp_eq : ∀ o : Fin (n - 1), (rsCfg hn inp α k).objVal o =
          memAfter (fun _ => none) (rsWriteHistory hn inp α) k o := fun o =>
        rsCfg_objVal_eq_memAfter hn inp α k (Nat.le_of_lt hk_lt) o
      cases hph : ((rsCfg hn inp α k).procState (α[k]'hk_lt)).core.phase with
      | done _ =>
        rw [alg1ReadSwap_step_done _ hph]
        dsimp only; rw [hph]; exact trivial
      | poisedSwap j =>
        rw [alg1ReadSwap_step_poised _ hph, metaAt_succ_eq]
        dsimp only [alg1ReadSwap]; rw [hph]
        simp only [Function.update_self, stepCollectMeta, hph]
        exact ⟨le_rfl, le_rfl, pSteps_le_self _ _ _ le_rfl, pSteps_le_self _ _ _ le_rfl,
          fun _ h1 _ => absurd h1 (by omega), fun i hi => absurd hi (Nat.not_lt_zero _),
          fun h => by cases h⟩
      | scan =>
        cases hsub : ((rsCfg hn inp α k).procState (α[k]'hk_lt)).sub with
        | idle =>
          rw [alg1ReadSwap_step_scan_idle _ hph hsub]
          dsimp only; rw [hph, hsub]; exact trivial
        | collect firstPass j prev acc =>
          dsimp only at ih; rw [hph, hsub] at ih; dsimp only at ih
          rcases ih with ⟨ih_pm, ih_ck, ih_pc, ih_pp, ih_sc, ih_acc, ih_f⟩
          rw [alg1ReadSwap_step_scan_collect_eq _ hph hsub (hresp_eq j),
            metaAt_succ_scan_collect_eq hn inp α hk_lt hph hsub (hresp_eq j)]
          dsimp only
          have hstep_p : ∀ s ≤ k, pSteps α s (k + 1) (α[k]'hk_lt) = pSteps α s k (α[k]'hk_lt) + 1 :=
            fun s hs => by rw [pSteps_succ]; simp [hs, hk_lt]
          have hsc_succ : ∀ s₀, (metaAt hn inp α k (α[k]'hk_lt)).prevStart ≤ s₀ →
              ∀ s, s₀ ≤ s → s < k + 1 → ∀ hs : s < α.length, α[s]'hs = α[k]'hk_lt →
              ((rsCfg hn inp α s).procState (α[k]'hk_lt)).core.phase = .scan :=
            fun s₀ hs₀ s h1 h2 hs hsp => by
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | rfl
              · exact ih_sc s (le_trans hs₀ h1) hlt hs hsp
              · exact hph
          have hcs_le : (if j.val = 0 then k else (metaAt hn inp α k (α[k]'hk_lt)).curStart) ≤ k := by
            split_ifs; exact le_rfl; exact ih_ck
          have hacc' : ∀ i : Fin (n - 1), i.val < j.val + 1 →
              (if j.val = 0 then k else (metaAt hn inp α k (α[k]'hk_lt)).curStart) ≤
                Function.update (metaAt hn inp α k (α[k]'hk_lt)).curReads j k i ∧
              Function.update (metaAt hn inp α k (α[k]'hk_lt)).curReads j k i < k + 1 ∧
              memAfter (fun _ => none) (rsWriteHistory hn inp α)
                (Function.update (metaAt hn inp α k (α[k]'hk_lt)).curReads j k i) i =
                Function.update acc j (memAfter (fun _ => none) (rsWriteHistory hn inp α) k j) i := by
            intro i hi; by_cases hij : i = j
            · subst hij; rw [Function.update_self, Function.update_self]
              exact ⟨hcs_le, Nat.lt_succ_self k, rfl⟩
            · have hi_lt : i.val < j.val := by
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h; exact h; exact absurd (Fin.ext h) hij
              obtain ⟨h1, h2, h3⟩ := ih_acc i hi_lt; have hj0 : j.val ≠ 0 := by omega
              simp only [hj0, ↓reduceIte, Function.update_of_ne hij]
              exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
          by_cases hnext : j.val + 1 < n - 1
          · simp only [Function.update_self, alg1RSAfterObj, stepCollectMeta, hph, hsub,
              hnext, ↓reduceDIte, ↓reduceIte]
            have hpm' : (metaAt hn inp α k (α[k]'hk_lt)).prevStart ≤
                if j.val = 0 then k else (metaAt hn inp α k (α[k]'hk_lt)).curStart := by
              split_ifs; exact le_trans ih_pm ih_ck; exact ih_pm
            have hpc' : pSteps α (if j.val = 0 then k else (metaAt hn inp α k (α[k]'hk_lt)).curStart)
                (k + 1) (α[k]'hk_lt) = j.val + 1 := by
              split_ifs with hj0
              · rw [hstep_p k le_rfl, pSteps_le_self _ _ _ le_rfl, hj0]
              · rw [hstep_p _ ih_ck, ih_pc]
            refine ⟨hpm', Nat.le_trans hcs_le (Nat.le_succ k), hpc',
              by rw [hstep_p _ (le_trans ih_pm ih_ck), ih_pp]; omega, hsc_succ _ le_rfl, hacc', fun hf => ?_⟩
            obtain ⟨ih_ps, ih_pncs, ih_prev, ht1_lt, ih_t1p, ih_t1ph, ih_t1nw,
              ⟨f1, j1, p1, a1, ih_t1sub, ih_t1end⟩, ih_bt⟩ := ih_f hf
            have hcs_gt_pe : (metaAt hn inp α k (α[k]'hk_lt)).prevReads ⟨n - 2, by omega⟩ <
                if j.val = 0 then k else (metaAt hn inp α k (α[k]'hk_lt)).curStart := by
              split_ifs; exact ht1_lt; exact ih_pncs
            refine ⟨ih_ps, hcs_gt_pe, fun i => ih_prev i, Nat.lt_succ_of_lt ht1_lt, ih_t1p, ih_t1ph,
              ih_t1nw, ⟨f1, j1, p1, a1, ih_t1sub, ih_t1end⟩, fun t' h1 h2 ht' htp' => ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt' | rfl
            · obtain ⟨j', p', a', hj'lt, hph', hsub'⟩ := ih_bt t' h1 hlt' ht' htp'
              exact ⟨j', p', a', Nat.lt_succ_of_lt hj'lt, hph', hsub'⟩
            · exact ⟨j, prev, acc, Nat.lt_succ_self j.val, hph, by rw [hf] at hsub; exact hsub⟩
          · by_cases hwin : (!firstPass && vecStampEq prev
                (Function.update acc j (memAfter (fun _ => none) (rsWriteHistory hn inp α) k j))) = true
            · simp only [Function.update_self, alg1RSAfterObj, stepCollectMeta, hph, hsub,
                hnext, ↓reduceDIte, ↓reduceIte, hwin]
              cases (alg1AfterScan n hn ((rsCfg hn inp α k).procState (α[k]'hk_lt)).core _).phase <;>
                exact trivial
            · simp only [Function.update_self, alg1RSAfterObj, stepCollectMeta, hph, hsub,
                hnext, ↓reduceDIte, ↓reduceIte, hwin, Bool.false_eq_true]
              have hj_eq : j = ⟨n - 2, by have := j.isLt; omega⟩ :=
                Fin.ext (by dsimp only; have := j.isLt; omega)
              have hpr : Function.update (metaAt hn inp α k (α[k]'hk_lt)).curReads j k ⟨n - 2, by omega⟩ = k := by
                simp only [Function.update_apply]; split_ifs with h
                · rfl
                · exact absurd hj_eq.symm h
              have hnw : ¬ isWinCollect2 hn inp α k = true := by
                unfold isWinCollect2; simp only [hk_lt, ↓reduceDIte, hph, hsub]
                intro hw; cases firstPass
                · simp only [hnext, ↓reduceIte, hresp_eq j] at hw; simp [hw] at hwin
                · cases hw
              refine ⟨Nat.le_trans hcs_le (Nat.le_succ k), le_rfl, pSteps_le_self _ _ _ le_rfl, ?_,
                ?_, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => ?_⟩
              · split_ifs with hj0
                · rw [hstep_p k le_rfl, pSteps_le_self _ _ _ le_rfl]; have := j.isLt; omega
                · rw [hstep_p _ ih_ck, ih_pc]; have := j.isLt; omega
              · apply hsc_succ; split_ifs; exact le_trans ih_pm ih_ck; exact ih_pm
              · simp only [hpr]
                refine ⟨hcs_le, Nat.lt_succ_self k, fun i => ?_, Nat.lt_succ_self k, trivial, hph, hnw,
                  ⟨firstPass, j, prev, acc, hsub, hnext⟩, fun t' h1 h2 => by omega⟩
                obtain ⟨h1, h2, h3⟩ := hacc' i (by omega : i.val < j.val + 1)
                exact ⟨h1, Nat.le_of_lt_succ h2, h3⟩
    · rw [DetAlgo.step_procState_ne _ _ _ hkp, metaAt_succ_ne _ _ _ hk_lt hkp]
      cases hph : ((rsCfg hn inp α k).procState p).core.phase with
      | done _ | poisedSwap _ => dsimp only; rw [hph]; exact trivial
      | scan =>
        cases hsub : ((rsCfg hn inp α k).procState p).sub with
        | idle => dsimp only; rw [hph, hsub]; exact trivial
        | collect firstPass j prev acc =>
          dsimp only at ih; rw [hph, hsub] at ih; dsimp only at ih
          rcases ih with ⟨a0, a1, a_pc, a_pp, a_sc, c, d⟩
          have hstep_ne : ∀ s, pSteps α s (k + 1) p = pSteps α s k p := fun s => by
            rw [pSteps_succ]
            have h0 : (if h : s ≤ k ∧ k < α.length then if α[k]'h.2 = p then 1 else 0 else 0) = 0 := by
              split_ifs <;> first | rfl | exact absurd ‹α[k]'_ = p›.symm hkp
            rw [h0, Nat.add_zero]
          dsimp only; rw [hph, hsub]
          refine ⟨a0, Nat.le_trans a1 (Nat.le_succ k), by rw [hstep_ne, a_pc],
            by rw [hstep_ne, a_pp], fun s h1 h2 hs hsp => ?_,
            fun i hi => ⟨(c i hi).1, Nat.lt_succ_of_lt (c i hi).2.1, (c i hi).2.2⟩, fun hf => ?_⟩
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | rfl
            · exact a_sc s h1 hlt hs hsp
            · exact absurd hsp.symm hkp
          · rcases d hf with ⟨e1, e2, e3, ht1, g1, g2, gnw, gsub, gbt⟩
            refine ⟨e1, e2, e3, Nat.lt_succ_of_lt ht1, g1, g2, gnw, gsub,
              fun t' h1 h2 ht' htp' => ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt' | rfl
            · exact gbt t' h1 hlt' ht' htp'
            · exact absurd htp'.symm hkp

private lemma metaAt_after_win {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {t₂ : ℕ} (ht₂ : t₂ < α.length) (hw₂ : isWinCollect2 hn inp α t₂ = true) :
    ∀ k ≤ α.length, t₂ < k →
      let p := α[t₂]'ht₂
      let t₁ := winT1 hn inp α t₂
      let st := (rsCfg hn inp α k).procState p
      let m := metaAt hn inp α k p
      match st.core.phase, st.sub with
      | .scan, .collect true _ _ _ => t₂ < m.curStart
      | .scan, .collect false _ _ _ => t₁ < m.prevReads ⟨n - 2, by omega⟩
      | _, _ => True := by
  intro k hk hgt p t₁
  have hinv_t2 := collectMeta_inv hn inp α t₂ (Nat.le_of_lt ht₂) p
  have ht1_lt_t2 : t₁ < t₂ := by
    unfold isWinCollect2 at hw₂; simp only [ht₂, ↓reduceDIte] at hw₂
    cases hph : ((rsCfg hn inp α t₂).procState p).core.phase with
    | done _ | poisedSwap _ => rw [hph] at hw₂; cases hw₂
    | scan =>
      cases hsub : ((rsCfg hn inp α t₂).procState p).sub with
      | idle => rw [hph, hsub] at hw₂; cases hw₂
      | collect fp j prev acc =>
        cases fp
        · dsimp only at hinv_t2; rw [hph, hsub] at hinv_t2; dsimp only at hinv_t2
          have hw : t₁ = (metaAt hn inp α t₂ p).prevReads ⟨n - 2, by omega⟩ := by
            dsimp only [t₁, p]; unfold winT1; simp only [ht₂, ↓reduceDIte]
          rcases hinv_t2 with ⟨_, _, _, _, _, _, h_f⟩
          obtain ⟨_, _, _, ht1_lt, _⟩ := h_f rfl
          rw [hw]; exact ht1_lt
        · rw [hph, hsub] at hw₂; cases hw₂
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hkeq : k = t₂
    · subst hkeq; rw [rsCfg_succ hn inp α ht₂]
      unfold isWinCollect2 at hw₂; simp only [ht₂, ↓reduceDIte] at hw₂
      cases hph : ((rsCfg hn inp α k).procState p).core.phase with
      | done _ | poisedSwap _ => rw [hph] at hw₂; cases hw₂
      | scan =>
        cases hsub : ((rsCfg hn inp α k).procState p).sub with
        | idle => rw [hph, hsub] at hw₂; cases hw₂
        | collect fp j prev acc =>
          cases fp
          · rw [hph, hsub] at hw₂; dsimp only at hw₂
            by_cases hj : j.val + 1 < n - 1
            · simp only [hj, ↓reduceIte, Bool.false_eq_true] at hw₂
            · simp only [hj, ↓reduceIte] at hw₂
              rw [alg1ReadSwap_step_scan_collect _ hph hsub]
              dsimp only; simp only [Function.update_self, alg1RSAfterObj, hph, hsub]
              simp only [hj, Bool.not_false, Bool.true_and, hw₂, ↓reduceDIte, ↓reduceIte]
              cases (alg1AfterScan n hn ((rsCfg hn inp α k).procState p).core _).phase <;> exact trivial
          · rw [hph, hsub] at hw₂; cases hw₂
    · have hgt' : t₂ < k := by omega
      have hk_lt : k < α.length := hk
      specialize ih (Nat.le_of_lt hk_lt) hgt'
      rw [rsCfg_succ hn inp α hk_lt]
      by_cases hkp : p = α[k]'hk_lt
      · rw [hkp] at ih ⊢
        cases hph : ((rsCfg hn inp α k).procState (α[k]'hk_lt)).core.phase with
        | done _ => rw [alg1ReadSwap_step_done _ hph, metaAt_succ_eq]; dsimp only; rw [hph]; exact trivial
        | poisedSwap _ =>
          rw [alg1ReadSwap_step_poised _ hph, metaAt_succ_eq]
          dsimp only [alg1ReadSwap]; rw [hph]
          simp only [Function.update_self, stepCollectMeta, hph]; omega
        | scan =>
          cases hsub : ((rsCfg hn inp α k).procState (α[k]'hk_lt)).sub with
          | idle =>
            rw [alg1ReadSwap_step_scan_idle _ hph hsub, metaAt_succ_eq]
            dsimp only; rw [hph, hsub]; exact trivial
          | collect firstPass j prev acc =>
            dsimp only at ih; rw [hph, hsub] at ih
            have hresp_k := rsCfg_objVal_eq_memAfter hn inp α k (Nat.le_of_lt hk_lt) j
            rw [alg1ReadSwap_step_scan_collect_eq _ hph hsub hresp_k,
              metaAt_succ_scan_collect_eq hn inp α hk_lt hph hsub hresp_k]
            dsimp only
            by_cases hnext : j.val + 1 < n - 1
            · simp only [Function.update_self, alg1RSAfterObj, stepCollectMeta, hph, hsub,
                hnext, ↓reduceDIte, ↓reduceIte]
              cases firstPass
              · exact ih
              · by_cases hj0 : j.val = 0
                · simp only [hj0, ↓reduceIte]; exact hgt'
                · simp only [hj0, ↓reduceIte]; exact ih
            · by_cases hw : (!firstPass && vecStampEq prev (Function.update acc j
                  (memAfter (fun _ => none) (rsWriteHistory hn inp α) k j))) = true
              · simp only [Function.update_self, alg1RSAfterObj, stepCollectMeta, hph, hsub,
                  hnext, ↓reduceDIte, ↓reduceIte, hw]
                cases (alg1AfterScan n hn ((rsCfg hn inp α k).procState (α[k]'hk_lt)).core _).phase <;>
                  exact trivial
              · simp only [Function.update_self, alg1RSAfterObj, stepCollectMeta, hph, hsub,
                  hnext, ↓reduceDIte, ↓reduceIte, hw, Bool.false_eq_true]
                have hj_eq : j = ⟨n - 2, by have := j.isLt; omega⟩ :=
                  Fin.ext (by dsimp only; have := j.isLt; omega)
                have hpr : Function.update (metaAt hn inp α k (α[k]'hk_lt)).curReads j k ⟨n - 2, by omega⟩ = k := by
                  simp only [Function.update_apply]; split_ifs with h
                  · rfl
                  · exact absurd hj_eq.symm h
                rw [hpr]; exact Nat.lt_trans ht1_lt_t2 hgt'
      · rw [DetAlgo.step_procState_ne _ _ _ hkp, metaAt_succ_ne _ _ _ hk_lt hkp]; exact ih

private lemma win_spec {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {t₂ : ℕ} (ht₂ : t₂ < α.length) (hw₂ : isWinCollect2 hn inp α t₂ = true) :
    let p := α[t₂]'ht₂
    let t₁ := winT1 hn inp α t₂
    ∃ (ht1 : t₁ < t₂) (prev acc : Fin (n - 1) → Option (SwapStamp n)) (j : Fin (n - 1)),
      ((rsCfg hn inp α t₂).procState p).core.phase = .scan ∧
      ((rsCfg hn inp α t₂).procState p).sub = .collect false j prev acc ∧
      ¬ j.val + 1 < n - 1 ∧
      Function.update acc j ((rsCfg hn inp α t₂).objVal j) = prev ∧
      α[t₁]'(lt_trans ht1 ht₂) = p ∧
      ((rsCfg hn inp α t₁).procState p).core.phase = .scan ∧
      ¬ isWinCollect2 hn inp α t₁ = true ∧
      (∃ first1 j1 prev1 acc1,
        ((rsCfg hn inp α t₁).procState p).sub = .collect first1 j1 prev1 acc1 ∧
        ¬ j1.val + 1 < n - 1) ∧
      (∀ t', t₁ < t' → t' < t₂ → ∀ ht' : t' < α.length, α[t']'ht' = p →
        ∃ j' prev' acc', j'.val < j.val ∧
          ((rsCfg hn inp α t').procState p).core.phase = .scan ∧
          ((rsCfg hn inp α t').procState p).sub = .collect false j' prev' acc') ∧
      (∀ i : Fin (n - 1),
        memAfter (fun _ => none) (rsWriteHistory hn inp α) t₁ i = prev i) := by
  have hw2' := hw₂
  unfold isWinCollect2 at hw2'; simp only [ht₂, ↓reduceDIte] at hw2'
  cases hph : ((rsCfg hn inp α t₂).procState (α[t₂]'ht₂)).core.phase with
  | done _ | poisedSwap _ => rw [hph] at hw2'; cases hw2'
  | scan =>
    cases hsub : ((rsCfg hn inp α t₂).procState (α[t₂]'ht₂)).sub with
    | idle => rw [hph, hsub] at hw2'; cases hw2'
    | collect fp j prev acc =>
      cases fp
      · rw [hph, hsub] at hw2'; dsimp only at hw2'
        by_cases hj : j.val + 1 < n - 1
        · simp only [hj, ↓reduceIte, Bool.false_eq_true] at hw2'
        · simp only [hj, ↓reduceIte] at hw2'
          have hacc_eq : Function.update acc j ((rsCfg hn inp α t₂).objVal j) = prev :=
            ((vecStampEq_iff _ _).mp hw2').symm
          have hinv := collectMeta_inv hn inp α t₂ (Nat.le_of_lt ht₂) (α[t₂]'ht₂)
          dsimp only at hinv; rw [hph, hsub] at hinv; dsimp only at hinv
          rcases hinv with ⟨h_pm, h_ck, _, _, _, h_acc, h_f⟩
          obtain ⟨h_ps, h_pncs, h_prev, ht1_lt, ht1_p, ht1_ph, ht1_nw, h_sub1, h_bt⟩ := h_f rfl
          have ht1_def : winT1 hn inp α t₂ = (metaAt hn inp α t₂ (α[t₂]'ht₂)).prevReads ⟨n - 2, by omega⟩ := by
            unfold winT1; simp only [ht₂, ↓reduceDIte]
          have h_lin : memAfter (fun _ => none) (rsWriteHistory hn inp α) (winT1 hn inp α t₂) = prev := by
            let cs2 := if j.val = 0 then t₂ else (metaAt hn inp α t₂ (α[t₂]'ht₂)).curStart
            have hcs2_le : cs2 ≤ t₂ := by dsimp only [cs2]; split_ifs; exact le_rfl; exact h_ck
            have ht1_lt_cs2 : winT1 hn inp α t₂ < cs2 := by
              rw [ht1_def]; dsimp only [cs2]; split_ifs; exact ht1_lt; exact h_pncs
            let c₁ : Collect (n - 1) :=
              { readIdx := (metaAt hn inp α t₂ (α[t₂]'ht₂)).prevReads
                startIdx := (metaAt hn inp α t₂ (α[t₂]'ht₂)).prevStart
                endIdx := winT1 hn inp α t₂
                hbounds := fun i => by rw [ht1_def]; exact ⟨(h_prev i).1, (h_prev i).2.1⟩ }
            let c₂ : Collect (n - 1) :=
              { readIdx := Function.update (metaAt hn inp α t₂ (α[t₂]'ht₂)).curReads j t₂
                startIdx := cs2, endIdx := t₂
                hbounds := fun i => by
                  by_cases hij : i = j
                  · subst hij; simp only [Function.update_self]; exact ⟨hcs2_le, le_rfl⟩
                  · have hi_lt : i.val < j.val :=
                      Nat.lt_of_le_of_ne (by have := i.isLt; omega) (fun h => hij (Fin.ext h))
                    have hj0 : j.val ≠ 0 := by omega
                    simp only [Function.update_of_ne hij]
                    exact ⟨by dsimp only [cs2]; simp only [hj0, ↓reduceIte]; exact (h_acc i hi_lt).1,
                      Nat.le_of_lt (h_acc i hi_lt).2.1⟩ }
            have hc1_view : c₁.view (fun _ => none) (rsWriteHistory hn inp α) = prev := by
              funext i; exact (h_prev i).2.2
            have hobj_j : ((rsCfg hn inp α t₂).objVal j : Option (SwapStamp n)) =
                memAfter (fun _ => none) (rsWriteHistory hn inp α) t₂ j :=
              rsCfg_objVal_eq_memAfter hn inp α t₂ (Nat.le_of_lt ht₂) j
            have hacc_mem : Function.update acc j
                (memAfter (fun _ => none) (rsWriteHistory hn inp α) t₂ j) = prev := by
              have h0 : Function.update acc j ((rsCfg hn inp α t₂).objVal j : Option (SwapStamp n)) = prev :=
                hacc_eq
              rw [hobj_j] at h0; exact h0
            have hc2_view : c₂.view (fun _ => none) (rsWriteHistory hn inp α) = prev := by
              funext i; by_cases hij : i = j
              · subst hij; simp only [Collect.view, c₂, Function.update_self]
                rw [← hacc_mem, Function.update_self]
              · have hi_lt : i.val < j.val :=
                  Nat.lt_of_le_of_ne (by have := i.isLt; omega) (fun h => hij (Fin.ext h))
                simp only [Collect.view, c₂, Function.update_of_ne hij]
                rw [(h_acc i hi_lt).2.2, ← hacc_mem, Function.update_of_ne hij]
            exact (doubleCollect_linearizable (fun _ => none) (rsWriteHistory hn inp α)
              (alg1ReadSwap_writeHistory_abaFree hn inp α) c₁ c₂ (Nat.le_of_lt ht1_lt_cs2)
              (hc1_view.trans hc2_view.symm) (winT1 hn inp α t₂) le_rfl (Nat.le_of_lt ht1_lt_cs2)).trans
              hc1_view
          have ht1_lt' : winT1 hn inp α t₂ < t₂ := ht1_def ▸ ht1_lt
          refine ⟨ht1_lt', prev, acc, j, hph, hsub, hj, hacc_eq, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩
          · simpa only [ht1_def] using ht1_p
          · simpa only [ht1_def] using ht1_ph
          · simpa only [ht1_def] using ht1_nw
          · simpa only [ht1_def] using h_sub1
          · intro t' h1 h2 ht' htp'; rw [ht1_def] at h1; exact h_bt t' h1 h2 ht' htp'
          · exact congrFun h_lin i
      · rw [hph, hsub] at hw2'; cases hw2'

private lemma linEventAt_iff {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {t : ℕ} (ht : t < α.length) :
    linEventAt hn inp α t = some (α[t]'ht) ↔
      (∃ j, ((rsCfg hn inp α t).procState (α[t]'ht)).core.phase = .poisedSwap j) ∨
      (∃ (t₂ : ℕ) (_ht₂ : t₂ < α.length),
        isWinCollect2 hn inp α t₂ = true ∧ winT1 hn inp α t₂ = t) := by
  unfold linEventAt; simp only [ht, ↓reduceDIte]
  cases hph : ((rsCfg hn inp α t).procState (α[t]'ht)).core.phase with
  | poisedSwap j => exact ⟨fun _ => Or.inl ⟨j, rfl⟩, fun _ => rfl⟩
  | done _ | scan =>
    constructor
    · intro h
      split_ifs at h with hsome
      · obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hsome
        have htrue := of_decide_eq_true (findFirstFin_true _ hidx)
        exact Or.inr ⟨idx.val, idx.isLt, htrue.1, htrue.2⟩
    · rintro (⟨j, hj⟩ | ⟨t₂, ht₂, hw, hwt⟩)
      · cases hj
      · obtain ⟨idx, hidx, _⟩ := findFirstFin_some_of_true
          (fun i : Fin α.length => decide (isWinCollect2 hn inp α i.val = true ∧ winT1 hn inp α i.val = t))
          (i := ⟨t₂, ht₂⟩) (decide_eq_true ⟨hw, hwt⟩)
        simp only [hidx, Option.isSome_some, ↓reduceIte]

private lemma linEventAt_none_of_not_mem {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n)
    (α : List (Fin n)) {t : ℕ} (ht : t < α.length)
    (hne : linEventAt hn inp α t ≠ some (α[t]'ht)) : linEventAt hn inp α t = none := by
  unfold linEventAt at hne ⊢; simp only [ht, ↓reduceDIte] at hne ⊢
  cases hph : ((rsCfg hn inp α t).procState (α[t]'ht)).core.phase with
  | poisedSwap _ => rw [hph] at hne; exact absurd rfl hne
  | done _ | scan => dsimp only at hne ⊢; split_ifs at hne ⊢ <;> simp_all

private def Stradling {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    (k : ℕ) (p : Fin n) : Prop :=
  ∃ (t₂ : ℕ) (_ht₂ : t₂ < α.length),
    isWinCollect2 hn inp α t₂ = true ∧ α[t₂]'_ht₂ = p ∧
    winT1 hn inp α t₂ < k ∧ k ≤ t₂

private lemma stradling_succ_iff_of_no_win_no_t1 {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n)
    (α : List (Fin n)) {k : ℕ} (hk : k < α.length) {p : Fin n}
    (h1 : p = α[k]'hk → ¬ isWinCollect2 hn inp α k = true)
    (h2 : p = α[k]'hk → ∀ t₂ (_ht₂ : t₂ < α.length),
      isWinCollect2 hn inp α t₂ = true → winT1 hn inp α t₂ ≠ k) :
    Stradling hn inp α (k + 1) p ↔ Stradling hn inp α k p := by
  constructor
  · rintro ⟨t₂, ht₂, hw, htp, hlt1, hle2⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt1) with h1' | heq
    · exact ⟨t₂, ht₂, hw, htp, h1', Nat.le_of_lt hle2⟩
    · obtain ⟨_, _, _, _, _, _, _, _, htp1, _⟩ := win_spec hn inp α ht₂ hw
      have htpk : α[k]'hk = p := by simpa only [heq] using htp1.trans htp
      exact absurd heq (h2 htpk.symm t₂ ht₂ hw)
  · rintro ⟨t₂, ht₂, hw, htp, hlt1, hle2⟩
    rcases Nat.lt_or_eq_of_le hle2 with h2' | rfl
    · exact ⟨t₂, ht₂, hw, htp, Nat.lt_succ_of_lt hlt1, h2'⟩
    · exact absurd hw (h1 htp.symm)

private lemma win_not_phase_ne_scan {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n))
    {k : ℕ} (hk : k < α.length) (hne : ((rsCfg hn inp α k).procState (α[k]'hk)).core.phase ≠ .scan) :
    ¬ isWinCollect2 hn inp α k = true ∧
    ∀ t₂ (_ht₂ : t₂ < α.length), isWinCollect2 hn inp α t₂ = true → winT1 hn inp α t₂ ≠ k := by
  refine ⟨fun hw => ?_, fun t₂ ht₂ hw hwt => ?_⟩
  · obtain ⟨_, _, _, _, hph2, _⟩ := win_spec hn inp α hk hw; exact hne hph2
  · obtain ⟨_, _, _, _, _, _, _, _, ht1p, ht1ph, _⟩ := win_spec hn inp α ht₂ hw
    have hpk : α[t₂]'ht₂ = α[k]'hk := by simpa only [hwt] using ht1p.symm
    rw [hpk, hwt] at ht1ph; exact hne ht1ph

private lemma lin_prefix_inv {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) :
    ∀ k (_hk : k ≤ α.length),
      let AC := (alg1ScanSwap n hn).exec ((alg1ScanSwap n hn).initConfig inp)
        (linSchedPrefix hn inp α k)
      let RC := rsCfg hn inp α k
      AC.mem = (fun j => unpackStamp (RC.objVal j)) ∧
      ∀ p : Fin n,
        (∃ (t₂ : ℕ) (ht₂ : t₂ < α.length),
          isWinCollect2 hn inp α t₂ = true ∧ α[t₂]'ht₂ = p ∧
          winT1 hn inp α t₂ < k ∧ k ≤ t₂ ∧
          AC.procState p = alg1AfterScan n hn (RC.procState p).core
            (fun i => unpackStamp ((rsCfg hn inp α (winT1 hn inp α t₂)).objVal i))) ∨
        (¬ Stradling hn inp α k p ∧ AC.procState p = (RC.procState p).core) := by
  intro k hk
  induction k with
  | zero => refine ⟨rfl, fun p => Or.inr ⟨fun ⟨_, _, _, _, h1, _⟩ => by omega, rfl⟩⟩
  | succ k ih =>
    have hk_lt : k < α.length := hk
    obtain ⟨ih_mem, ih_proc⟩ := ih (Nat.le_of_lt hk_lt)
    have hpref : linSchedPrefix hn inp α (k + 1) =
        linSchedPrefix hn inp α k ++
          match linEventAt hn inp α k with | some e => [e] | none => [] := by
      unfold linSchedPrefix; rw [List.range_succ, List.filterMap_append]
      cases hlin : linEventAt hn inp α k <;> simp [hlin]
    let AC := (alg1ScanSwap n hn).exec ((alg1ScanSwap n hn).initConfig inp) (linSchedPrefix hn inp α k)
    let RC := rsCfg hn inp α k
    have hAC_succ : (alg1ScanSwap n hn).exec ((alg1ScanSwap n hn).initConfig inp)
        (linSchedPrefix hn inp α (k + 1)) =
        match linEventAt hn inp α k with
        | some e => (alg1ScanSwap n hn).step AC e
        | none => AC := by
      rw [hpref, ScanSwapAlgo.exec_append]; dsimp only [AC]
      cases linEventAt hn inp α k <;> simp
    have step_strad : ∀ p : Fin n,
        ((∃ (t₂ : ℕ) (ht₂ : t₂ < α.length), isWinCollect2 hn inp α t₂ = true ∧ α[t₂]'ht₂ = p ∧
            winT1 hn inp α t₂ < k ∧ k ≤ t₂ ∧
            AC.procState p = alg1AfterScan n hn (RC.procState p).core
              (fun i => unpackStamp ((rsCfg hn inp α (winT1 hn inp α t₂)).objVal i))) ∨
          (¬ Stradling hn inp α k p ∧ AC.procState p = (RC.procState p).core)) →
        (p = α[k]'hk_lt → ¬ isWinCollect2 hn inp α k = true) →
        (p = α[k]'hk_lt → ∀ t₂ (ht₂ : t₂ < α.length), isWinCollect2 hn inp α t₂ = true → winT1 hn inp α t₂ ≠ k) →
        ((∃ (t₂ : ℕ) (ht₂ : t₂ < α.length), isWinCollect2 hn inp α t₂ = true ∧ α[t₂]'ht₂ = p ∧
            winT1 hn inp α t₂ < k + 1 ∧ k + 1 ≤ t₂ ∧
            AC.procState p = alg1AfterScan n hn (RC.procState p).core
              (fun i => unpackStamp ((rsCfg hn inp α (winT1 hn inp α t₂)).objVal i))) ∨
          (¬ Stradling hn inp α (k + 1) p ∧ AC.procState p = (RC.procState p).core)) := by
      rintro p (⟨t₂, ht₂, hw, htp, h1, h2, hact⟩ | ⟨hno, heq⟩) hn1 hn2
      · exact Or.inl ⟨t₂, ht₂, hw, htp, Nat.lt_succ_of_lt h1,
          lt_of_le_of_ne h2 (fun heq => by subst heq; exact hn1 htp.symm hw), hact⟩
      · exact Or.inr ⟨(not_congr (stradling_succ_iff_of_no_win_no_t1 hn inp α hk_lt hn1 hn2)).mpr hno, heq⟩
    let q := α[k]'hk_lt
    cases hph : (RC.procState q).core.phase with
    | poisedSwap j =>
      have hlin : linEventAt hn inp α k = some q := (linEventAt_iff hn inp α hk_lt).mpr (Or.inl ⟨j, hph⟩)
      obtain ⟨hno1_q, hno2_q⟩ := win_not_phase_ne_scan hn inp α hk_lt (by rw [hph]; simp)
      have hq_not_strad : ¬ Stradling hn inp α k q := by
        rintro ⟨t₂, ht₂, hw, htp, h1, h2⟩
        rcases Nat.lt_or_eq_of_le h2 with hlt2 | rfl
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbt, _⟩ := win_spec hn inp α ht₂ hw
          obtain ⟨_, _, _, _, hph_k, _⟩ := hbt k h1 hlt2 hk_lt htp.symm
          rw [htp, hph] at hph_k; cases hph_k
        · exact hno1_q hw
      have hq_core : AC.procState q = (RC.procState q).core := by
        rcases ih_proc q with ⟨t₂, ht₂, hw, htp, h1, h2, _⟩ | ⟨_, heq⟩
        · exact absurd ⟨t₂, ht₂, hw, htp, h1, h2⟩ hq_not_strad
        · exact heq
      rw [hAC_succ, hlin]; dsimp only
      rw [rsCfg_succ hn inp α hk_lt, alg1ScanSwap_step_poisedSwap hn AC (by rw [hq_core, hph]),
        alg1ReadSwap_step_poised RC hph]; dsimp only
      refine ⟨?_, fun p => ?_⟩
      · funext o'; by_cases ho : o' = j
        · subst ho; simp [Function.update_self, hq_core, unpackStamp]
        · simp only [Function.update_of_ne ho, ho, ↓reduceIte]; exact congrFun ih_mem o'
      · by_cases hpq : p = q
        · subst hpq
          refine Or.inr ⟨(not_congr (stradling_succ_iff_of_no_win_no_t1 hn inp α hk_lt
            (fun _ => hno1_q) (fun _ => hno2_q))).mpr hq_not_strad, ?_⟩
          rw [Function.update_self, Function.update_self, hq_core]; dsimp only
          congr 1; exact congrFun ih_mem j
        · rw [Function.update_of_ne hpq, Function.update_of_ne hpq]
          exact step_strad p (ih_proc p) (fun _ => hno1_q) (fun _ => hno2_q)
    | done out =>
      obtain ⟨hno1_q, hno2_q⟩ := win_not_phase_ne_scan hn inp α hk_lt (by rw [hph]; simp)
      have hno_lin : linEventAt hn inp α k = none := by
        apply linEventAt_none_of_not_mem hn inp α hk_lt
        rintro hlin; rcases (linEventAt_iff hn inp α hk_lt).mp hlin with ⟨j, hj⟩ | ⟨t₂, ht₂, hw, hwt⟩
        · rw [hph] at hj; cases hj
        · exact hno2_q t₂ ht₂ hw hwt
      have hRC_step : (alg1ReadSwap n hn).step RC q = RC := alg1ReadSwap_step_done RC hph
      rw [hAC_succ, hno_lin]; dsimp only; rw [rsCfg_succ hn inp α hk_lt, hRC_step]
      exact ⟨ih_mem, fun p => step_strad p (ih_proc p) (fun _ => hno1_q) (fun _ => hno2_q)⟩
    | scan =>
      by_cases hwin_k : isWinCollect2 hn inp α k = true
      · have hno_lin : linEventAt hn inp α k = none := by
          apply linEventAt_none_of_not_mem hn inp α hk_lt
          intro hlin; rcases (linEventAt_iff hn inp α hk_lt).mp hlin with ⟨j, hj⟩ | ⟨t₂', ht₂', hw', hwt'⟩
          · rw [hph] at hj; cases hj
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, hnw', _⟩ := win_spec hn inp α ht₂' hw'
            rw [hwt'] at hnw'; exact hnw' hwin_k
        obtain ⟨ht1_k, prev_k, acc_k, j_k, _, hsub_k, hj_k, hacc_k, _, _, _, _, _, hprev_mem⟩ :=
          win_spec hn inp α hk_lt hwin_k
        have hno_t2_gt : ∀ t₂ (ht₂ : t₂ < α.length), isWinCollect2 hn inp α t₂ = true →
            α[t₂]'ht₂ = q → winT1 hn inp α t₂ ≤ k → k < t₂ → False := by
          intro t₂ ht₂ hw htp hle hlt2
          obtain ⟨_, _, _, j2, _, _, _, _, _, _, hnw2, _, hbt2, _⟩ := win_spec hn inp α ht₂ hw
          rcases Nat.lt_or_eq_of_le hle with hlt1 | heq1
          · obtain ⟨j', prev', acc', hj'lt, _, hsub_k'⟩ :=
              hbt2 k hlt1 hlt2 hk_lt (by dsimp only [q] at htp; exact htp.symm)
            dsimp only [q] at htp; rw [htp, hsub_k] at hsub_k'
            have hinj := Alg1CollectPhase.collect.inj hsub_k'
            have : j_k.val = j'.val := congrArg Fin.val hinj.2.1
            have := j2.isLt; omega
          · rw [heq1] at hnw2; exact hnw2 hwin_k
        have hq_state : AC.procState q = alg1AfterScan n hn (RC.procState q).core
            (fun i => unpackStamp ((rsCfg hn inp α (winT1 hn inp α k)).objVal i)) := by
          rcases ih_proc q with ⟨t₂, ht₂, hw, htp, h1, h2, hact⟩ | ⟨hno, _⟩
          · have ht2_eq : t₂ = k := by
              rcases lt_or_eq_of_le h2 with hlt2 | rfl
              · exact absurd hlt2 (fun h => hno_t2_gt t₂ ht₂ hw htp (le_of_lt h1) h)
              · rfl
            subst ht2_eq; exact hact
          · exact absurd ⟨k, hk_lt, hwin_k, rfl, ht1_k, le_rfl⟩ hno
        have hacc_opt : Function.update acc_k j_k (RC.objVal j_k : Option (SwapStamp n)) = prev_k := hacc_k
        have hRC_step : (alg1ReadSwap n hn).step RC q =
            ⟨RC.objVal, Function.update RC.procState q { (RC.procState q) with
              core := alg1AfterScan n hn (RC.procState q).core
                (fun i => unpackStamp (Function.update acc_k j_k (RC.objVal j_k) i)), sub := .idle }⟩ := by
          rw [alg1ReadSwap_step_scan_collect RC hph hsub_k]
          refine congrArg₂ DetConfig.mk rfl (congrArg (Function.update RC.procState q) ?_)
          dsimp only [alg1RSAfterObj]; rw [hph, hsub_k]; dsimp only
          have hveq : vecStampEq prev_k
              (Function.update acc_k j_k (RC.objVal j_k : Option (SwapStamp n))) = true :=
            (vecStampEq_iff _ _).mpr hacc_opt.symm
          simp only [hj_k, Bool.not_false, Bool.true_and, hveq, ↓reduceDIte, ↓reduceIte]
        have hview_k : (fun i => unpackStamp ((rsCfg hn inp α (winT1 hn inp α k)).objVal i)) =
            (fun i => unpackStamp (Function.update acc_k j_k (RC.objVal j_k) i)) := by
          funext i
          have h1 : ((rsCfg hn inp α (winT1 hn inp α k)).objVal i : Option (SwapStamp n)) =
              memAfter (fun _ => none) (rsWriteHistory hn inp α) (winT1 hn inp α k) i :=
            rsCfg_objVal_eq_memAfter hn inp α (winT1 hn inp α k) (Nat.le_of_lt (lt_trans ht1_k hk_lt)) i
          rw [h1, hprev_mem i, hacc_opt]
        rw [hAC_succ, hno_lin]; dsimp only; rw [rsCfg_succ hn inp α hk_lt, hRC_step]; dsimp only
        refine ⟨ih_mem, fun p => ?_⟩
        by_cases hpq : p = q
        · subst hpq
          have hno_next : ¬ Stradling hn inp α (k + 1) q := fun ⟨t₂, ht₂, hw, htp, h1, h2⟩ =>
            hno_t2_gt t₂ ht₂ hw htp (Nat.lt_succ_iff.mp h1) h2
          exact Or.inr ⟨hno_next, by rw [Function.update_self, hq_state, hview_k]⟩
        · rw [Function.update_of_ne hpq]
          exact step_strad p (ih_proc p) (fun h => absurd h hpq) (fun h => absurd h hpq)
      · have hRC_obj_eq : ((alg1ReadSwap n hn).step RC q).objVal = RC.objVal := by
          cases hsub : (RC.procState q).sub with
          | idle => rw [alg1ReadSwap_step_scan_idle RC hph hsub]
          | collect _ j _ _ => rw [alg1ReadSwap_step_scan_collect RC hph hsub]
        have hRC_core_eq : ∀ p, (((alg1ReadSwap n hn).step RC q).procState p).core =
            (RC.procState p).core := by
          intro p; by_cases hpq : p = q
          · subst hpq; cases hsub : (RC.procState q).sub with
            | idle => rw [alg1ReadSwap_step_scan_idle RC hph hsub]
            | collect firstPass j prev acc =>
              rw [alg1ReadSwap_step_scan_collect RC hph hsub]
              simp only [Function.update_self, alg1RSAfterObj, hph, hsub]
              split_ifs with hj hwin
              · rfl
              · exfalso; apply hwin_k
                unfold isWinCollect2; simp only [hk_lt, ↓reduceDIte]; dsimp only [RC, q] at hph hsub
                rw [hph, hsub]
                cases firstPass
                · simp only [hj, ↓reduceIte]; exact hwin
                · simp at hwin
              · rfl
          · rw [DetAlgo.step_procState_ne _ _ _ hpq]
        by_cases hex_w : ∃ (t₂ : ℕ) (ht₂ : t₂ < α.length),
            isWinCollect2 hn inp α t₂ = true ∧ winT1 hn inp α t₂ = k
        · rcases hex_w with ⟨t₂, ht₂, hw₂, hwt₂⟩
          have hlin : linEventAt hn inp α k = some q :=
            (linEventAt_iff hn inp α hk_lt).mpr (Or.inr ⟨t₂, ht₂, hw₂, hwt₂⟩)
          obtain ⟨ht1_lt, _, _, _, _, _, _, _, hwt1_p, _, _, ⟨f1, j1, p1, a1, hsub_t1, hj1_end⟩, _, _⟩ :=
            win_spec hn inp α ht₂ hw₂
          have hq_t2 : α[t₂]'ht₂ = q := by
            have := hwt1_p; simp only [hwt₂] at this; exact this.symm
          have hq_not_strad : ¬ Stradling hn inp α k q := by
            rintro ⟨t₂', ht₂', hw', hp', h1', h2'⟩
            rcases Nat.lt_or_eq_of_le h2' with hlt2' | rfl
            · obtain ⟨_, _, _, j2', _, _, _, _, _, _, _, _, hbt', _⟩ := win_spec hn inp α ht₂' hw'
              obtain ⟨j', prev', acc', hj'lt, _, hsub_k⟩ := hbt' k h1' hlt2' hk_lt hp'.symm
              have hsub_t1' := hsub_t1; simp only [hwt₂] at hsub_t1'
              dsimp only [q] at hp' hq_t2; rw [hq_t2, ← hp'] at hsub_t1'; rw [hsub_t1'] at hsub_k
              have hj_eq := Alg1CollectPhase.collect.inj hsub_k
              have : j1.val = j'.val := congrArg Fin.val hj_eq.2.1
              have : j2'.val < n - 1 := j2'.isLt; omega
            · exact hwin_k hw'
          have hq_core : AC.procState q = (RC.procState q).core := by
            rcases ih_proc q with ⟨t₂', ht₂', hw', htp', h1', h2', _⟩ | ⟨_, heq⟩
            · exact absurd ⟨t₂', ht₂', hw', htp', h1', h2'⟩ hq_not_strad
            · exact heq
          rw [hlin] at hAC_succ
          rw [hAC_succ]; dsimp only
          rw [alg1ScanSwap_step_scan hn AC (by rw [hq_core, hph]), rsCfg_succ hn inp α hk_lt]; dsimp only
          refine ⟨by rw [ih_mem, hRC_obj_eq], fun p => ?_⟩
          by_cases hpq : p = q
          · subst hpq; left
            refine ⟨t₂, ht₂, hw₂, hq_t2, by omega, by omega, ?_⟩
            rw [Function.update_self, hRC_core_eq q, hq_core, ih_mem, hwt₂]
          · rw [Function.update_of_ne hpq, hRC_core_eq p]
            exact step_strad p (ih_proc p) (fun h => absurd h hpq) (fun h => absurd h hpq)
        · have hno_lin : linEventAt hn inp α k = none := by
            apply linEventAt_none_of_not_mem hn inp α hk_lt
            rintro hlin; rcases (linEventAt_iff hn inp α hk_lt).mp hlin with ⟨j, hj⟩ | ⟨t₂, ht₂, hw, hwt⟩
            · rw [hph] at hj; cases hj
            · exact hex_w ⟨t₂, ht₂, hw, hwt⟩
          have hno2 : ∀ p, p = q → ∀ t₂ (ht₂ : t₂ < α.length),
              isWinCollect2 hn inp α t₂ = true → winT1 hn inp α t₂ ≠ k :=
            fun _ _ t₂ ht₂ hw hwt => hex_w ⟨t₂, ht₂, hw, hwt⟩
          rw [hAC_succ, hno_lin]; dsimp only; rw [rsCfg_succ hn inp α hk_lt]
          refine ⟨by rw [ih_mem, hRC_obj_eq], fun p => ?_⟩
          rw [hRC_core_eq p]
          exact step_strad p (ih_proc p) (fun _ => hwin_k) (hno2 p)

/-- **Linearization Theorem for `alg1ReadSwap` (`[EllenGS16-E7]`):** At the end of any finite
execution `α`, every shared object matches `alg1ScanSwap` memory (via `unpackStamp`) and every
process's `core` local state equals its `alg1ScanSwap` state along `linSchedPrefix`. -/
theorem alg1ReadSwap_linearizes {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) :
    let AC := (alg1ScanSwap n hn).exec ((alg1ScanSwap n hn).initConfig inp)
      (linSchedPrefix hn inp α α.length)
    let RC := (alg1ReadSwap n hn).exec ((alg1ReadSwap n hn).initConfig inp) α
    AC.mem = (fun j => unpackStamp (RC.objVal j)) ∧
    ∀ p : Fin n, (RC.procState p).core = AC.procState p := by
  obtain ⟨hmem, hproc⟩ := lin_prefix_inv hn inp α α.length le_rfl
  have htake : rsCfg hn inp α α.length =
      (alg1ReadSwap n hn).exec ((alg1ReadSwap n hn).initConfig inp) α := by
    unfold rsCfg; rw [List.take_length]
  rw [htake] at hmem hproc
  refine ⟨hmem, fun p => ?_⟩
  rcases hproc p with ⟨t₂, ht₂, _, _, _, hle, _⟩ | ⟨_, heq⟩
  · omega
  · exact heq.symm

private lemma rs_no_idle_of_scan {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n) (α : List (Fin n)) :
    ∀ k ≤ α.length, ∀ p : Fin n,
      ((rsCfg hn inp α k).procState p).core.phase = .scan →
      ((rsCfg hn inp α k).procState p).sub ≠ .idle := by
  intro k hk p hph
  induction k with
  | zero => simp [rsCfg, DetAlgo.initConfig, alg1ReadSwap]
  | succ k ih =>
    have hk_lt : k < α.length := hk
    rw [rsCfg_succ hn inp α hk_lt] at hph ⊢
    by_cases hkp : p = α[k]'hk_lt
    · subst hkp
      cases hphk : ((rsCfg hn inp α k).procState (α[k]'hk_lt)).core.phase with
      | done _ =>
        rw [alg1ReadSwap_step_done _ hphk] at hph; rw [hphk] at hph; cases hph
      | poisedSwap _ =>
        rw [alg1ReadSwap_step_poised _ hphk] at hph ⊢; simp [Function.update_self]
      | scan =>
        cases hsub : ((rsCfg hn inp α k).procState (α[k]'hk_lt)).sub with
        | idle => exact absurd hsub (ih (Nat.le_of_lt hk_lt) hphk)
        | collect firstPass j prev acc =>
          rw [alg1ReadSwap_step_scan_collect _ hphk hsub] at hph ⊢
          simp only [Function.update_self, alg1RSAfterObj, hphk, hsub] at hph ⊢
          split_ifs at hph ⊢
          · simp
          · dsimp only [alg1AfterScan] at hph; split_ifs at hph
          · simp
    · rw [DetAlgo.step_procState_ne _ _ _ hkp] at hph ⊢
      exact ih (Nat.le_of_lt hk_lt) hph

private lemma rs_solo_no_done_all {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n)
    (β : List (Fin n)) (p : Fin n)
    (hnd : ((alg1ReadSwap n hn).decided ((rsCfg hn inp β β.length).procState p)).isSome = false) :
    ∀ k ≤ β.length, ∀ out : Fin n, ((rsCfg hn inp β k).procState p).core.phase ≠ .done out := by
  intro k hk out hph
  have hdec : (alg1ReadSwap n hn).decided ((rsCfg hn inp β k).procState p) = some out := by
    change (match ((rsCfg hn inp β k).procState p).core.phase with | .done o => some o | _ => none) = _
    rw [hph]
  have htake : rsCfg hn inp β β.length = (alg1ReadSwap n hn).exec (rsCfg hn inp β k) (β.drop k) := by
    unfold rsCfg; rw [List.take_length, ← DetAlgo.exec_append, List.take_append_drop]
  have hmono : (alg1ReadSwap n hn).decided ((rsCfg hn inp β β.length).procState p) = some out :=
    htake ▸ (alg1ReadSwap n hn).exec_decided_mono _ _ hdec
  rw [hmono] at hnd; cases hnd

private lemma rs_solo_objVal_const {n : ℕ} (hn : 2 ≤ n) (inp : Fin n → Fin n)
    (α : List (Fin n)) (p : Fin n) (T : ℕ) :
    let β := α ++ List.replicate T p
    ∀ s t, t ≤ β.length → α.length ≤ s → s ≤ t →
      (∀ u, s ≤ u → u < t → ((rsCfg hn inp β u).procState p).core.phase = .scan) →
      (rsCfg hn inp β t).objVal = (rsCfg hn inp β s).objVal := by
  intro β s t ht hαs hst hsc; induction t with
  | zero => rw [show s = 0 by omega]
  | succ t ih =>
    by_cases heq : t + 1 = s
    · rw [heq]
    · have ht_lt : t < β.length := ht
      have ih' := ih (Nat.le_of_lt ht_lt) (by omega) (fun u h1 h2 => hsc u h1 (Nat.lt_succ_of_lt h2))
      rw [rsCfg_succ hn inp β ht_lt, ← ih']
      have hpt : β[t]'ht_lt = p := by
        simp only [β, List.getElem_append_right (by omega : α.length ≤ t), List.getElem_replicate]
      have hph : ((rsCfg hn inp β t).procState p).core.phase = .scan := hsc t (by omega) (Nat.lt_succ_self t)
      rw [hpt]; cases hsub : ((rsCfg hn inp β t).procState p).sub with
      | idle => rw [alg1ReadSwap_step_scan_idle _ hph hsub]
      | collect _ j _ _ => rw [alg1ReadSwap_step_scan_collect _ hph hsub]

private lemma filterMap_blocks_length_ge {β : Type} (f : ℕ → Option β) (a B step : ℕ)
    (hwin : ∀ m < B, ∃ s, a + m * step ≤ s ∧ s < a + (m + 1) * step ∧ (f s).isSome) :
    B ≤ ((List.range (B * step)).map (a + ·) |>.filterMap f).length := by
  induction B with
  | zero => exact Nat.zero_le _
  | succ B ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, List.filterMap_append, List.length_append]
    have ih' := ih (fun m hm => hwin m (Nat.lt_succ_of_lt hm))
    obtain ⟨s, hs1, hs2, hfs⟩ := hwin B (Nat.lt_succ_self B)
    rw [Nat.succ_mul] at hs2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hfs
    have hmem : y ∈ ((List.range step).map (fun x => a + (B * step + x)) |>.filterMap f) := by
      rw [List.mem_filterMap]
      exact ⟨s, List.mem_map.mpr ⟨s - (a + B * step), List.mem_range.mpr (by omega), by omega⟩, hy⟩
    have hpos : 1 ≤ ((List.range step).map (fun x => a + (B * step + x)) |>.filterMap f).length := by
      cases hfm : ((List.range step).map (fun x => a + (B * step + x)) |>.filterMap f) with
      | nil => rw [hfm] at hmem; cases hmem
      | cons _ _ => simp
    have hmap : ((List.range step).map (B * step + ·)).map (a + ·) =
        (List.range step).map (fun x => a + (B * step + x)) := by
      rw [List.map_map]; rfl
    rw [hmap]; omega

private def soloScanRank {n : ℕ} (st : Alg1RSState n) : ℕ :=
  match st.core.phase, st.sub with
  | .scan, .collect true j _ _ => 2 * (n - 1) - j.val
  | .scan, .collect false j _ _ => (n - 1) - j.val
  | _, _ => 0

private lemma alg1ScanSwap_exec_done_rep {n : ℕ} (hn : 2 ≤ n)
    (C : ScanSwapConfig (alg1ScanSwap n hn)) (p : Fin n) {out : Fin n}
    (h : (C.procState p).phase = .done out) :
    ∀ k, (((alg1ScanSwap n hn).exec C (List.replicate k p)).procState p).phase = .done out := by
  intro k; induction k generalizing C with
  | zero => exact h
  | succ k ih =>
    rw [List.replicate_succ, ScanSwapAlgo.exec_cons]
    exact ih _ (by rw [alg1ScanSwap_step_done hn C h]; exact h)

/-- **`Theorem 8.8` (Part B — Non-Anonymous `{read, swap}` Upper Bound, `[EllenGS16-E7]`):**
For `n ≥ 2`, `alg1ReadSwap n hn` uses only `n - 1` `readableSwapObjSpec` locations with `(pid, seq)`
ABA-free tags and solves `n`-valued obstruction-free consensus. -/
theorem theorem88b_nonanon_readSwap_consensus (n : ℕ) (hn : 2 ≤ n) :
    SolvesOFConsensus (alg1ReadSwap n hn) := by
  refine { agreement := ?_, validity := ?_, obstructionFree := ?_ }
  · intro inp α; by_contra hbad
    have hcard_le1 : ((alg1ReadSwap n hn).decidedSet
        ((alg1ReadSwap n hn).exec ((alg1ReadSwap n hn).initConfig inp) α)).card ≤ 1 := by
      by_cases hne : ((alg1ReadSwap n hn).decidedSet
          ((alg1ReadSwap n hn).exec ((alg1ReadSwap n hn).initConfig inp) α)).Nonempty
      · obtain ⟨u, hu⟩ := hne
        rw [(alg1ReadSwap n hn).mem_decidedSet_iff] at hu; rcases hu with ⟨p, hp⟩
        refine Finset.card_le_one.mpr fun w hw w' hw' => ?_
        have hpair : ∀ x ∈ (alg1ReadSwap n hn).decidedSet
            ((alg1ReadSwap n hn).exec ((alg1ReadSwap n hn).initConfig inp) α), x = u := by
          intro v hv; rw [(alg1ReadSwap n hn).mem_decidedSet_iff] at hv; rcases hv with ⟨q, hq⟩
          have hlin := (alg1ReadSwap_linearizes hn inp α).2
          have hp' : (alg1ScanSwap n hn).decided (((alg1ScanSwap n hn).exec
              ((alg1ScanSwap n hn).initConfig inp) (linSchedPrefix hn inp α α.length)).procState p) = some u := by
            change (match (((alg1ScanSwap n hn).exec _ _).procState p).phase with | .done o => some o | _ => none) = _
            rw [← hlin p]; exact hp
          have hq' : (alg1ScanSwap n hn).decided (((alg1ScanSwap n hn).exec
              ((alg1ScanSwap n hn).initConfig inp) (linSchedPrefix hn inp α α.length)).procState q) = some v := by
            change (match (((alg1ScanSwap n hn).exec _ _).procState q).phase with | .done o => some o | _ => none) = _
            rw [← hlin q]; exact hq
          exact lemma85_agreement hn _ ⟨inp, linSchedPrefix hn inp α α.length, rfl⟩ q p v u hq' hp'
        exact (hpair w hw).trans (hpair w' hw').symm
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
    exact hbad hcard_le1
  · intro inp α p v hdv
    have hlin := (alg1ReadSwap_linearizes hn inp α).2 p
    have hdv' : (alg1ScanSwap n hn).decided (((alg1ScanSwap n hn).exec
        ((alg1ScanSwap n hn).initConfig inp) (linSchedPrefix hn inp α α.length)).procState p) = some v := by
      change (match (((alg1ScanSwap n hn).exec _ _).procState p).phase with | .done o => some o | _ => none) = some v
      rw [← hlin]; exact hdv
    exact lemma86_strong_validity hn inp (linSchedPrefix hn inp α α.length) p v hdv'
  · rintro C ⟨inp, α, rfl⟩ p
    let T := 2 * n + (6 * n - 4) * (2 * n)
    refine ⟨T, ?_⟩; by_contra hnd_bool
    rw [← (alg1ReadSwap n hn).exec_append] at hnd_bool
    have hnd : ((alg1ReadSwap n hn).decided (((alg1ReadSwap n hn).exec
        ((alg1ReadSwap n hn).initConfig inp) (α ++ List.replicate T p)).procState p)).isSome = false :=
      Bool.eq_false_iff.mpr hnd_bool
    let β := α ++ List.replicate T p
    have hlen_β : β.length = α.length + T := by simp [β]
    have htake_β : rsCfg hn inp β β.length = (alg1ReadSwap n hn).exec ((alg1ReadSwap n hn).initConfig inp) β := by
      unfold rsCfg; rw [List.take_length]
    have hnd' : ((alg1ReadSwap n hn).decided ((rsCfg hn inp β β.length).procState p)).isSome = false := by
      rw [htake_β]; exact hnd
    have hno_done := rs_solo_no_done_all hn inp β p hnd'
    have hβ_p : ∀ t (ht : t < β.length), α.length ≤ t → β[t]'ht = p := fun t ht hge => by
      simp only [β, List.getElem_append_right hge, List.getElem_replicate]
    have hsolo_win : ∀ t₂ (ht₂ : t₂ < β.length), α.length + 2 * n ≤ t₂ →
        ∀ j prev acc,
          ((rsCfg hn inp β t₂).procState p).core.phase = .scan →
          ((rsCfg hn inp β t₂).procState p).sub = .collect false j prev acc →
          ¬ j.val + 1 < n - 1 →
          isWinCollect2 hn inp β t₂ = true := by
      intro t₂ ht₂ hge j prev acc hph hsub hj
      have hinv := collectMeta_inv hn inp β t₂ (Nat.le_of_lt ht₂) p
      dsimp only at hinv; rw [hph, hsub] at hinv; dsimp only at hinv
      rcases hinv with ⟨hpm, hck, hpc, hpp, hsc, h_acc, h_f⟩
      obtain ⟨h_ps, h_pncs, h_prev, _, _, _, _, _, _⟩ := h_f rfl
      have hps_ge : α.length ≤ (metaAt hn inp β t₂ p).prevStart := by
        by_contra hps_lt
        have h1 : pSteps β α.length t₂ p = t₂ - α.length :=
          pSteps_solo_eq β α.length p t₂ (Nat.le_of_lt ht₂) (by omega) (fun t ht h1 _ => hβ_p t ht h1)
        have h2 : pSteps β α.length t₂ p ≤ pSteps β (metaAt hn inp β t₂ p).prevStart t₂ p :=
          pSteps_mono_start β (Nat.le_of_lt (Nat.lt_of_not_le hps_lt)) t₂ p
        have hj_le : j.val ≤ n - 2 := by omega
        have h_cmp : t₂ - α.length ≤ n - 1 + j.val := by
          rw [← h1]; have hpp' : pSteps β (metaAt hn inp β t₂ p).prevStart t₂ p = n - 1 + j.val := hpp
          rw [← hpp']; exact h2
        omega
      have hobj_const : ∀ s, (metaAt hn inp β t₂ p).prevStart ≤ s → s ≤ t₂ →
          (rsCfg hn inp β s).objVal = (rsCfg hn inp β (metaAt hn inp β t₂ p).prevStart).objVal :=
        fun s hs1 hs2 => rs_solo_objVal_const hn inp α p T (metaAt hn inp β t₂ p).prevStart s
          (le_trans hs2 (Nat.le_of_lt ht₂)) hps_ge hs1
          (fun u hu1 hu2 => hsc u hu1 (lt_of_lt_of_le hu2 hs2) (by omega)
            (hβ_p u (by omega) (le_trans hps_ge hu1)))
      have hmem_eq : ∀ s (hs : s ≤ t₂) (i : Fin (n - 1)), (metaAt hn inp β t₂ p).prevStart ≤ s →
          memAfter (fun _ => none) (rsWriteHistory hn inp β) s i =
            ((rsCfg hn inp β (metaAt hn inp β t₂ p).prevStart).objVal i : Option (SwapStamp n)) :=
        fun s hs i hps => by
          rw [← rsCfg_objVal_eq_memAfter hn inp β s (le_trans hs (Nat.le_of_lt ht₂)) i, hobj_const s hps hs]
      have hprev_eq_acc : prev = Function.update acc j ((rsCfg hn inp β t₂).objVal j) := by
        refine .trans ?_ (congrArg (Function.update acc j)
          (rsCfg_objVal_eq_memAfter hn inp β t₂ (Nat.le_of_lt ht₂) j).symm)
        funext i; obtain ⟨hp1, hp2, hp3⟩ := h_prev i
        have hp_le : (metaAt hn inp β t₂ p).prevReads i ≤ t₂ := by omega
        by_cases hij : i = j
        · subst hij; rw [Function.update_self, ← hp3, hmem_eq _ hp_le i hp1, hmem_eq t₂ le_rfl i (le_trans hpm hck)]
        · have hij_lt : i.val < j.val := Nat.lt_of_le_of_ne (by have := i.isLt; omega) (fun h => hij (Fin.ext h))
          obtain ⟨hc1, hc2, hc3⟩ := h_acc i hij_lt
          have hcs_ge_ps : (metaAt hn inp β t₂ p).prevStart ≤ (metaAt hn inp β t₂ p).curReads i :=
            le_trans (le_trans h_ps (Nat.le_of_lt h_pncs)) hc1
          rw [← hp3, hmem_eq _ hp_le i hp1, Function.update_of_ne hij, ← hc3,
            hmem_eq _ (Nat.le_of_lt hc2) i hcs_ge_ps]
      unfold isWinCollect2
      simp only [ht₂, ↓reduceDIte, hβ_p t₂ ht₂ (by omega), hph, hsub, hj, ↓reduceIte]
      exact (vecStampEq_iff _ _).mpr hprev_eq_acc
    have hwin_event : ∀ w, α.length + 2 * n ≤ w → w + 2 * n ≤ β.length →
        ∃ s, w ≤ s ∧ s < w + 2 * n ∧ linEventAt hn inp β s = some p := by
      intro w hw1 hw2
      have hrank : ∀ r t, w ≤ t → t + r < w + 2 * n →
          soloScanRank ((rsCfg hn inp β t).procState p) ≤ r →
          ∃ s, t ≤ s ∧ s ≤ t + r ∧ linEventAt hn inp β s = some p := by
        intro r; induction r with
        | zero =>
          intro t hwt htr hr; have ht_lt : t < β.length := by omega
          cases hph : ((rsCfg hn inp β t).procState p).core.phase with
          | done out => exact absurd hph (hno_done t (Nat.le_of_lt ht_lt) out)
          | poisedSwap _ =>
            refine ⟨t, le_rfl, le_rfl, ?_⟩
            unfold linEventAt; simp only [ht_lt, ↓reduceDIte, hβ_p t ht_lt (by omega), hph]
          | scan =>
            cases hsub : ((rsCfg hn inp β t).procState p).sub with
            | idle => exact absurd hsub (rs_no_idle_of_scan hn inp β t (Nat.le_of_lt ht_lt) p hph)
            | collect fp j _ _ =>
              unfold soloScanRank at hr; rw [hph, hsub] at hr
              cases fp <;> dsimp only at hr <;> omega
        | succ r ih =>
          intro t hwt htr hr; have ht_lt : t < β.length := by omega
          cases hph : ((rsCfg hn inp β t).procState p).core.phase with
          | done out => exact absurd hph (hno_done t (Nat.le_of_lt ht_lt) out)
          | poisedSwap _ =>
            refine ⟨t, le_rfl, by omega, ?_⟩
            unfold linEventAt; simp only [ht_lt, ↓reduceDIte, hβ_p t ht_lt (by omega), hph]
          | scan =>
            cases hsub : ((rsCfg hn inp β t).procState p).sub with
            | idle => exact absurd hsub (rs_no_idle_of_scan hn inp β t (Nat.le_of_lt ht_lt) p hph)
            | collect fp j prev acc =>
              by_cases hwin_case : fp = false ∧ ¬ j.val + 1 < n - 1
              · have hwin2 := hsolo_win t ht_lt (by omega) j prev acc hph
                  (by rw [hwin_case.1] at hsub; exact hsub) hwin_case.2
                have hst1 : ((rsCfg hn inp β (t + 1)).procState p).core.phase =
                    (alg1AfterScan n hn ((rsCfg hn inp β t).procState p).core
                      (fun i => unpackStamp (Function.update acc j ((rsCfg hn inp β t).objVal j) i))).phase := by
                  rw [rsCfg_succ hn inp β ht_lt, hβ_p t ht_lt (by omega),
                    alg1ReadSwap_step_scan_collect _ hph hsub]
                  simp only [Function.update_self, alg1RSAfterObj, hph, hsub, hwin_case.1,
                    Bool.not_false, Bool.true_and, hwin_case.2, ↓reduceDIte]
                  have hveq : vecStampEq prev (Function.update acc j ((rsCfg hn inp β t).objVal j)) = true := by
                    unfold isWinCollect2 at hwin2
                    simp only [ht_lt, ↓reduceDIte, hβ_p t ht_lt (by omega), hph, hsub,
                      hwin_case.1, hwin_case.2, ↓reduceIte] at hwin2
                    exact hwin2
                  simp only [hveq, ↓reduceIte]
                have hpoised : ∃ j', ((rsCfg hn inp β (t + 1)).procState p).core.phase = .poisedSwap j' := by
                  rw [hst1]; unfold alg1AfterScan; dsimp only
                  split_ifs with hm hl
                  · have h_done_eq : ∃ out, ((rsCfg hn inp β (t + 1)).procState p).core.phase = .done out :=
                      ⟨_, by rw [hst1]; unfold alg1AfterScan; dsimp only; simp only [hm, hl, ↓reduceIte]; rfl⟩
                    exact absurd h_done_eq.choose_spec (hno_done (t + 1) ht_lt _)
                  · exact ⟨⟨0, by omega⟩, rfl⟩
                  · exact ⟨_, rfl⟩
                obtain ⟨j', hj'⟩ := hpoised
                have ht1 : t + 1 < β.length := by omega
                refine ⟨t + 1, by omega, by omega, ?_⟩
                unfold linEventAt
                simp only [ht1, ↓reduceDIte, hβ_p (t + 1) ht1 (by omega), hj']
              · have hrank_dec : soloScanRank ((rsCfg hn inp β (t + 1)).procState p) ≤ r := by
                  unfold soloScanRank at hr ⊢
                  rw [rsCfg_succ hn inp β ht_lt, hβ_p t ht_lt (by omega),
                    alg1ReadSwap_step_scan_collect _ hph hsub]
                  simp only [Function.update_self, alg1RSAfterObj, hph, hsub]
                  rw [hph, hsub] at hr
                  split_ifs with hj1 hwin1
                  · cases fp <;> simp_all <;> omega
                  · exfalso; exact hwin_case ⟨by cases fp <;> simp_all, hj1⟩
                  · cases fp <;> simp_all; omega
                obtain ⟨s, hs1, hs2, hlin⟩ := ih (t + 1) (by omega) (by omega) hrank_dec
                exact ⟨s, by omega, by omega, hlin⟩
      have hrank0 : soloScanRank ((rsCfg hn inp β w).procState p) ≤ 2 * (n - 1) := by
        unfold soloScanRank; cases ((rsCfg hn inp β w).procState p).core.phase with
        | done _ | poisedSwap _ => exact Nat.zero_le _
        | scan => cases ((rsCfg hn inp β w).procState p).sub with
          | idle => exact Nat.zero_le _
          | collect fp j _ _ => cases fp <;> dsimp only <;> omega
      obtain ⟨s, hs1, hs2, hlin⟩ := hrank (2 * (n - 1)) w le_rfl (by omega) hrank0
      exact ⟨s, hs1, by omega, hlin⟩
    let pre := linSchedPrefix hn inp β (α.length + 2 * n)
    let suf := ((List.range ((6 * n - 4) * (2 * n))).map (α.length + 2 * n + ·)).filterMap
      (linEventAt hn inp β)
    have hsplit : linSchedPrefix hn inp β β.length = pre ++ suf := by
      unfold linSchedPrefix pre suf
      rw [hlen_β, show T = 2 * n + (6 * n - 4) * (2 * n) from rfl, ← Nat.add_assoc,
        List.range_add, List.filterMap_append]
      rfl
    have hsuf_rep : suf = List.replicate suf.length p := by
      refine List.eq_replicate_iff.mpr ⟨rfl, fun q hq => ?_⟩
      obtain ⟨t, ht_mem, hft⟩ := List.mem_filterMap.mp hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht_mem
      have hi_lt : i < (6 * n - 4) * (2 * n) := List.mem_range.mp hi
      have ht_lt : α.length + 2 * n + i < β.length := by rw [hlen_β]; omega
      unfold linEventAt at hft
      simp only [ht_lt, ↓reduceDIte, hβ_p _ ht_lt (by omega)] at hft
      cases hph : ((rsCfg hn inp β (α.length + 2 * n + i)).procState p).core.phase with
      | poisedSwap _ => rw [hph] at hft; exact (Option.some.inj hft).symm
      | done _ | scan =>
        rw [hph] at hft; dsimp only at hft
        split_ifs at hft with hsome
        exact (Option.some.inj hft).symm
    have hsuf_len : 6 * n - 4 ≤ suf.length :=
      filterMap_blocks_length_ge (linEventAt hn inp β) (α.length + 2 * n) (6 * n - 4) (2 * n)
        fun m hm => by
          have hmul : m * (2 * n) + 2 * n ≤ (6 * n - 4) * (2 * n) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          obtain ⟨s, hs1, hs2, hlin⟩ := hwin_event (α.length + 2 * n + m * (2 * n))
            (by omega) (by rw [hlen_β]; dsimp only [T]; omega)
          exact ⟨s, hs1, by calc
            s < α.length + 2 * n + m * (2 * n) + 2 * n := hs2
            _ = α.length + 2 * n + (m + 1) * (2 * n) := by simp only [Nat.succ_mul, Nat.add_assoc],
            by rw [hlin]; rfl⟩
    let Cpre := (alg1ScanSwap n hn).exec ((alg1ScanSwap n hn).initConfig inp) pre
    obtain ⟨t_done, ht_done_le, _, hdec_done⟩ := lemma87_solo_termination hn Cpre p
    obtain ⟨out_done, hout_done⟩ : ∃ out,
        (((alg1ScanSwap n hn).exec Cpre (List.replicate t_done p)).procState p).phase = .done out := by
      cases hph : (((alg1ScanSwap n hn).exec Cpre (List.replicate t_done p)).procState p).phase with
      | done o => exact ⟨o, rfl⟩
      | poisedSwap _ | scan =>
        change (match (((alg1ScanSwap n hn).exec Cpre (List.replicate t_done p)).procState p).phase with
          | .done o => some o | _ => none).isSome = true at hdec_done
        rw [hph] at hdec_done; cases hdec_done
    have hAC_done : (((alg1ScanSwap n hn).exec ((alg1ScanSwap n hn).initConfig inp)
        (linSchedPrefix hn inp β β.length)).procState p).phase = .done out_done := by
      rw [hsplit, hsuf_rep, show suf.length = t_done + (suf.length - t_done) by omega,
        List.replicate_add, ScanSwapAlgo.exec_append, ScanSwapAlgo.exec_append]
      exact alg1ScanSwap_exec_done_rep hn _ p hout_done _
    have hRC_core := (alg1ReadSwap_linearizes hn inp β).2 p
    rw [← htake_β] at hRC_core
    have hdec_beta : (alg1ReadSwap n hn).decided ((rsCfg hn inp β β.length).procState p) = some out_done := by
      change (match ((rsCfg hn inp β β.length).procState p).core.phase with
        | .done o => some o | _ => none) = some out_done
      rw [hRC_core, hAC_done]
    rw [hdec_beta] at hnd'; cases hnd'

/-- Binary specialization of `alg1ReadSwap` solving obstruction-free binary consensus on `n - 1`
readable swap locations (`n ≥ 2`). -/
@[reducible] def alg1ReadSwapBinary (n : ℕ) (hn : 2 ≤ n) :
    ReadableSwapAlgo n (n - 1) (Option (SwapStamp n)) (fun _ => none) where
  State := Alg1RSState n
  initState := fun p b => (alg1ReadSwap n hn).initState p (if b then ⟨1, by omega⟩ else ⟨0, by omega⟩)
  decided := fun st => ((alg1ReadSwap n hn).decided st).map (fun v => v.val == 1)
  nextAct := (alg1ReadSwap n hn).nextAct
  stepLocal := (alg1ReadSwap n hn).stepLocal
  stepObj := (alg1ReadSwap n hn).stepObj
  stepLocal_decided_mono := fun p s v hv => let ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp hv;
    Option.map_eq_some_iff.mpr ⟨w, (alg1ReadSwap n hn).stepLocal_decided_mono p s w hw, he⟩
  stepObj_decided_mono := fun p s o r v hv => let ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp hv;
    Option.map_eq_some_iff.mpr ⟨w, (alg1ReadSwap n hn).stepObj_decided_mono p s o r w hw, he⟩

/-- `alg1ReadSwapBinary` solves obstruction-free binary consensus using `n - 1` readable swap
objects (`[EllenGS16-E7]`). -/
theorem theorem88b_nonanon_readSwap_binary_consensus (n : ℕ) (hn : 2 ≤ n) :
    (alg1ReadSwapBinary n hn).SolvesOFBinaryConsensus := by
  have hsol := theorem88b_nonanon_readSwap_consensus n hn
  let enc : Bool → Fin n := fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let dec : Fin n → Bool := fun v => v.val == 1
  have hinit : ∀ inp : Fin n → Bool, (alg1ReadSwapBinary n hn).initConfig inp =
      ⟨((alg1ReadSwap n hn).initConfig (fun p => enc (inp p))).objVal,
       ((alg1ReadSwap n hn).initConfig (fun p => enc (inp p))).procState⟩ := fun _ => rfl
  have hstep : ∀ (C : DetConfig (alg1ReadSwap n hn)) p,
      (alg1ReadSwapBinary n hn).step ⟨C.objVal, C.procState⟩ p =
        ⟨((alg1ReadSwap n hn).step C p).objVal, ((alg1ReadSwap n hn).step C p).procState⟩ := by
    intro C p; unfold DetAlgo.step; dsimp only [alg1ReadSwapBinary, alg1ReadSwap]
    cases hph : (C.procState p).core.phase with
    | done _ | poisedSwap _ => rfl
    | scan => cases (C.procState p).sub with | idle | collect _ _ _ _ => rfl
  have hexec : ∀ (C : DetConfig (alg1ReadSwap n hn)) α,
      (alg1ReadSwapBinary n hn).exec ⟨C.objVal, C.procState⟩ α =
        ⟨((alg1ReadSwap n hn).exec C α).objVal, ((alg1ReadSwap n hn).exec C α).procState⟩ := by
    intro C α; induction α generalizing C with
    | nil => rfl
    | cons p α ih => exact (congrArg (fun x => (alg1ReadSwapBinary n hn).exec x α) (hstep C p)).trans (ih _)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨inp, α, rfl⟩ p q u v hp hq; rw [hinit, hexec] at hp hq
    obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hp; obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hq
    exact congrArg dec (pairwiseAgreement_of_solvesOFConsensus hsol ⟨fun r => enc (inp r), α, rfl⟩ hu' hv')
  · intro inp α p v hv; rw [hinit, hexec] at hv; obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨q, hq⟩ := hsol.validity (fun r => enc (inp r)) α p v' hv'
    exact ⟨q, by rw [← hq]; cases inp q <;> rfl⟩
  · rintro _ ⟨inp, α, rfl⟩ p; rw [hinit, hexec]
    obtain ⟨t, ht⟩ := hsol.obstructionFree
      ((alg1ReadSwap n hn).exec ((alg1ReadSwap n hn).initConfig (fun r => enc (inp r))) α)
      ⟨fun r => enc (inp r), α, rfl⟩ p
    refine ⟨t, ?_⟩; rw [hexec]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
    change (((alg1ReadSwap n hn).decided (((alg1ReadSwap n hn).exec ((alg1ReadSwap n hn).exec
      ((alg1ReadSwap n hn).initConfig (fun r => enc (inp r))) α) (List.replicate t p)).procState p)).map
      dec).isSome = true
    rw [hw]; rfl

/-- **Paired Readable-Swap Space Bounds (`EllenGS16 §8` vs `Ovens23 §§5.1–5.2`):**
Combining `Ovens23` lower bounds with `Algorithm 1`'s `n - 1` upper bound (`n ≥ 2`, `b ≥ 2`):
- Binary domain (`Bool`) requires `numObj ≥ n - 2` (`Theorem 18`); `b`-bounded (`Fintype.card Dom ≤ b`)
  requires `n - 2 ≤ (3 * b + 1) * numObj` and `ceilDiv (n - 2) (3 * b + 1) ≤ numObj` (`Theorem 22`).
- Unbounded `(pid, seq, vec)` domain solves BOTH `n`-valued and binary OF consensus in `n - 1`
  locations (`Theorem 8.8`, `[EllenGS16-E7]`). -/
theorem paired_readable_swap_bounds (n : ℕ) (hn : 2 ≤ n) :
    (∀ (numObj : ℕ) (initObj : Fin numObj → Bool)
      (R : ReadableSwapAlgo n numObj Bool initObj), R.SolvesOFBinaryConsensus → n - 2 ≤ numObj) ∧
    (∀ (b numObj : ℕ) (_hb : 2 ≤ b) {Dom : Type} [Fintype Dom] [DecidableEq Dom]
      (_hDom : Fintype.card Dom ≤ b) (initObj : Fin numObj → Dom)
      (R : ReadableSwapAlgo n numObj Dom initObj), R.SolvesOFBinaryConsensus →
      n - 2 ≤ (3 * b + 1) * numObj ∧ ceilDiv (n - 2) (3 * b + 1) ≤ numObj) ∧
    (SolvesOFConsensus (alg1ReadSwap n hn) ∧ (alg1ReadSwapBinary n hn).SolvesOFBinaryConsensus) :=
  ⟨fun _ _ R h => theorem18_readable_binary_swap_lb hn R h,
   fun _ _ hb _ _ _ hDom _ R h => theorem22_readable_bounded_swap_lb hn hb hDom R h,
   ⟨theorem88b_nonanon_readSwap_consensus n hn, theorem88b_nonanon_readSwap_binary_consensus n hn⟩⟩

end ReadSwapAlg1

