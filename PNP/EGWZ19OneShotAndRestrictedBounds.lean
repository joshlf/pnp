/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import PNP.EGWZ19SignalDetectionCore

/-!
# One-Shot, Identical-Signals, and Oblivious Bounds (Ellen–Gelashvili–Woelfel–Zhu, 2019/2021)

Formalizes Sections 3, 4, and 5 (plus the Section 1.4 dictionary reduction) of:
- Faith Ellen, Rati Gelashvili, Philipp Woelfel, and Leqi Zhu,
  *Space Lower Bounds for the Signal Detection Problem*,
  STACS 2019 (`doi:10.4230/LIPIcs.STACS.2019.26`) and
  *Theory of Computing Systems* 65:791–804, 2021 (`doi:10.1007/s00224-020-09993-6`).

## Contents

1. **Finite-Range Tail-Maximum Pigeonhole (`exists_infinitely_many_max_tail`):**
   - Reusable sequence lemma extracting the maximum value `M : Fin (N + 1)` occurring infinitely
     often in a sequence `f : ℕ → Fin (N + 1)` together with a threshold `k₀` beyond which all
     terms satisfy `f j ≤ M` (shared by both Lemma 6 and Lemma 7).
2. **One-Shot (`m = n + 1`) and Repaired `b`-Shot (`m = b n + 1`) Characterizations (Section 3):**
   - `oneShotProtocol`: explicit `m = n + 1` protocol solving `SolvesOneShot`.
   - `bShotProtocol`: repaired `m = b n + 1` protocol solving `SolvesBoundedShot b` for all `n, b`
     (updating `v_i` to the post-write blackboard value even on nonzero reads during steps
     `1, ..., b`, repairing the literal-prose omission that causes a false positive on
     `[r_0, r_1, s, r_0, r_1, r_1]` for `n = 2, b = 2`, explicitly witnessed by
     `bShotLiteralProseBuggy_fails`).
   - `lemma5_oneShot_bb_disjoint` (Lemma 5) and `theorem2_oneShot_lower_bound` (Theorem 2:
     `n + 1 ≤ m` for all `n ≥ 0`, including `n = 0`, matching `oneShotProtocol` tightly).
3. **Identical Signals (`m ≥ 2^n`) and Write-First Read/Write Signaller Corollary (Section 4):**
   - Sorted reader schedules `sortedReaders R` (`R~`) and prefix bounds `prefixBound R` (`M(R)`).
   - `lemma6_identicalSignals_recurrence` (repaired Lemma 6, correcting the off-by-one index in
     the printed recurrence argument `v(C_{k-1} T~_k) ≠ v(C_{l-1} T~_l)`).
   - `theorem4_identicalSignals_lower_bound` (Theorem 4: `2^n ≤ m` for identical signals, even
     with an arbitrarily stateful signaller) and `corollary_writeFirstSignaller_lower_bound`
     (repaired read/write signaller corollary for blackboard-independent / write-first signallers),
     paired with an explicit refutation (`readFirstSignaller_violates_bb_eq`) showing that a
     read-first signaller can branch on reader writes.
4. **Oblivious Processes (`m ≥ 2^n`, Section 5) and Dictionary Reduction (Section 1.4):**
   - `theorem3_oblivious_lower_bound` (Theorem 3: `2^n ≤ m` for oblivious processes via periodic
     repetitions of `s R~`, valid for all `n ≥ 0`).
   - `SeqDictionary.toObliviousSys`: reduction from sequential dictionaries (`insert`, `query`,
     `reset`) to oblivious signal detection protocols (Section 1.4).
-/

namespace PNP.EGWZ19OneShotAndRestrictedBounds

open PNP.EGWZ19SignalDetectionCore
open PNP.EGWZ19SignalDetectionCore.SignalDetectionSys

/-! ## Section 1: Finite-Range Tail-Maximum Pigeonhole -/

/-- Any sequence `f : ℕ → Fin (N + 1)` into a finite nonempty totally ordered type attains some
maximum value `M` infinitely often, with a tail threshold `k₀` past which `f j ≤ M` holds for
all `j ≥ k₀`. -/
theorem exists_infinitely_many_max_tail {N : Nat} (f : Nat → Fin (N + 1)) :
    ∃ M : Fin (N + 1), ∃ k₀ : Nat,
      (∀ j ≥ k₀, f j ≤ M) ∧ (∀ K : Nat, ∃ j ≥ K, f j = M) := by
  classical
  let infSet : Finset (Fin (N + 1)) :=
    Finset.univ.filter (fun m => ∀ K : Nat, ∃ j ≥ K, f j = m)
  have hne : infSet.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hfin : ∀ m : Fin (N + 1), ∃ K : Nat, ∀ j ≥ K, f j ≠ m := by
      intro m
      have hm : m ∉ infSet := by rw [hemp]; exact Finset.notMem_empty m
      simp only [infSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_exists,
        not_and] at hm
      exact hm
    choose B hB using hfin
    let J : Nat := Finset.univ.sup B
    have hBJ : B (f J) ≤ J := Finset.le_sup (f := B) (Finset.mem_univ (f J))
    exact hB (f J) J hBJ rfl
  let M : Fin (N + 1) := infSet.max' hne
  have hM_mem : M ∈ infSet := Finset.max'_mem infSet hne
  have hM_inf : ∀ K : Nat, ∃ j ≥ K, f j = M := (Finset.mem_filter.1 hM_mem).2
  have hgt_fin : ∀ m : Fin (N + 1), M < m → ∃ K : Nat, ∀ j ≥ K, f j ≠ m := by
    intro m hm
    have hnot : m ∉ infSet := fun hin => not_le_of_gt hm (Finset.le_max' infSet m hin)
    simp only [infSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_exists,
      not_and] at hnot
    exact hnot
  let bound : Fin (N + 1) → Nat := fun m =>
    if h : M < m then Classical.choose (hgt_fin m h) else 0
  let k₀ : Nat := Finset.univ.sup bound
  refine ⟨M, k₀, ?_, hM_inf⟩
  intro j hj
  by_contra hnotle
  have hgt : M < f j := lt_of_not_ge hnotle
  have hle : bound (f j) ≤ j :=
    le_trans (Finset.le_sup (f := bound) (Finset.mem_univ (f j))) hj
  have hspec := Classical.choose_spec (hgt_fin (f j) hgt)
  have hbj : Classical.choose (hgt_fin (f j) hgt) ≤ j := by
    simpa [bound, hgt] using hle
  exact hspec j hbj rfl

/-- Given a predicate `P : ℕ → Prop` that holds for arbitrarily large indices, extract a strictly
increasing sequence `idx : ℕ → ℕ` starting at `≥ k₀` along which `P (idx r)` holds for every `r`. -/
theorem exists_strictMono_of_frequently {P : Nat → Prop}
    (hfreq : ∀ K : Nat, ∃ j ≥ K, P j) (k₀ : Nat) :
    ∃ idx : Nat → Nat, StrictMono idx ∧ k₀ ≤ idx 0 ∧ ∀ r : Nat, P (idx r) := by
  classical
  let nextIdx : Nat → Nat := fun K => Classical.choose (hfreq K)
  have hnext_ge : ∀ K, K ≤ nextIdx K := fun K => (Classical.choose_spec (hfreq K)).1
  have hnext_P : ∀ K, P (nextIdx K) := fun K => (Classical.choose_spec (hfreq K)).2
  let idx : Nat → Nat := Nat.rec (nextIdx k₀) (fun _ prev => nextIdx (prev + 1))
  refine ⟨idx, ?_, hnext_ge k₀, ?_⟩
  · refine strictMono_nat_of_lt_succ ?_
    intro r
    have hge : idx r + 1 ≤ nextIdx (idx r + 1) := hnext_ge (idx r + 1)
    exact Nat.lt_of_succ_le hge
  · intro r
    cases r with
    | zero => exact hnext_P k₀
    | succ r => exact hnext_P (idx r + 1)

/-! ## Section 2: One-Shot (`m = n + 1`) and Repaired `b`-Shot (`m = b n + 1`) -/

/-- Repaired `b`-shot signal detection protocol using `m = b * n + 1` blackboard values
(`Option (Fin n × Fin b)`), where each reader takes at most `b + 1` steps. On step `k < b`
(0-indexed), if the blackboard holds `none` (`0`), reader `r_i` writes `some (i, k)`; otherwise
it leaves the blackboard unchanged. Crucially, in BOTH cases it stores the post-write blackboard
value in its local register `v_i` (repairing the literal-prose omission on nonzero reads). -/
def bShotProtocol (n b : Nat) :
    SignalDetectionSys n (Option (Fin n × Fin b)) Unit (Nat × Option (Fin n × Fin b)) where
  initVal := none
  initSig := ()
  initReader := fun _ => (0, none)
  sigStep := fun _ _ => ((), none)
  readerStep := fun i st bb =>
    let k := st.1
    let vi := st.2
    let ret : Bool := if k = 0 then false else decide (bb ≠ vi)
    let bb' : Option (Fin n × Fin b) :=
      if h : bb = none ∧ k < b then some (i, ⟨k, h.2⟩) else bb
    let vi' : Option (Fin n × Fin b) := if k < b then bb' else vi
    ((k + 1, vi'), bb', ret)

/-- The repaired `b`-shot protocol uses exactly `b * n + 1` blackboard values. -/
theorem bShotProtocol_card (n b : Nat) :
    Fintype.card (Option (Fin n × Fin b)) = b * n + 1 := by
  simp [Fintype.card_option, Fintype.card_prod, Nat.mul_comm]

/-- In `bShotProtocol`, each reader's local step counter tracks `countSteps (.reader i) α`
exactly. -/
private theorem bShot_stepCount_gen {n b : Nat}
    (C : Config n (Option (Fin n × Fin b)) Unit (Nat × Option (Fin n × Fin b)))
    (α : Schedule n) (i : Fin n) :
    (((bShotProtocol n b).exec C α).readerState i).1 =
      (C.readerState i).1 + countSteps (.reader i) α := by
  induction α generalizing C with
  | nil => simp
  | cons p α ih =>
    rw [exec_cons, ih ((bShotProtocol n b).step C p), countSteps_cons]
    cases p with
    | sig => simp [step, bShotProtocol]
    | reader j =>
      by_cases hij : i = j
      · subst hij
        simp [step, bShotProtocol, Function.update_self]
        omega
      · have hne : Proc.reader j ≠ Proc.reader i := fun h => hij (Proc.reader.inj h).symm
        simp [step, bShotProtocol, Function.update_of_ne hij, hne]

/-- Freshness invariant for `bShotProtocol`: whenever the blackboard holds `some (j, t)`,
reader `r_j` has already completed strictly more than `t.1` steps. -/
private theorem bShot_freshness_step {n b : Nat}
    (C : Config n (Option (Fin n × Fin b)) Unit (Nat × Option (Fin n × Fin b)))
    (hinv : ∀ j t, C.bb = some (j, t) → t.1 < (C.readerState j).1) (p : Proc n) :
    ∀ j t, ((bShotProtocol n b).step C p).bb = some (j, t) →
      t.1 < (((bShotProtocol n b).step C p).readerState j).1 := by
  cases p with
  | sig =>
    intro j t hbb
    simp [step, bShotProtocol] at hbb
  | reader i =>
    intro j t hbb
    simp only [step, bShotProtocol] at hbb ⊢
    by_cases hcond : C.bb = none ∧ (C.readerState i).1 < b
    · simp only [hcond] at hbb ⊢
      have hpair := Option.some.inj hbb
      cases hpair
      simp [Function.update_self]
    · simp only [hcond, ↓reduceDIte] at hbb ⊢
      have hlt := hinv j t hbb
      by_cases hij : j = i
      · subst hij
        simp [Function.update_self]
        omega
      · simp [Function.update_of_ne hij, hlt]

/-- Freshness invariant holds along every schedule starting from `initConfig`. -/
private theorem bShot_freshness {n b : Nat} (α : Schedule n) :
    ∀ j t, ((bShotProtocol n b).exec (bShotProtocol n b).initConfig α).bb = some (j, t) →
      t.1 < (((bShotProtocol n b).exec (bShotProtocol n b).initConfig α).readerState j).1 := by
  suffices ∀ C, (∀ j t, C.bb = some (j, t) → t.1 < (C.readerState j).1) →
      ∀ j t, ((bShotProtocol n b).exec C α).bb = some (j, t) →
        t.1 < (((bShotProtocol n b).exec C α).readerState j).1 by
    apply this (bShotProtocol n b).initConfig
    intro j t hbb
    simp [initConfig, bShotProtocol] at hbb
  induction α with
  | nil => intro C hinv; exact hinv
  | cons p α ih =>
    intro C hinv
    exact ih ((bShotProtocol n b).step C p) (bShot_freshness_step C hinv p)

/-- In `bShotProtocol`, once the blackboard holds a non-`none` value `some x`, no reader-only
schedule can alter it. -/
private theorem bShot_some_persists {n b : Nat}
    (C : Config n (Option (Fin n × Fin b)) Unit (Nat × Option (Fin n × Fin b)))
    {x : Fin n × Fin b} (hbb : C.bb = some x) {β : Schedule n} (hns : Proc.sig ∉ β) :
    ((bShotProtocol n b).exec C β).bb = some x := by
  induction β generalizing C with
  | nil => exact hbb
  | cons p β ih =>
    have hp : p ≠ Proc.sig := fun h => hns (by subst h; exact List.mem_cons_self)
    have hβ : Proc.sig ∉ β := fun h => hns (List.mem_cons_of_mem p h)
    cases p with
    | sig => exact False.elim (hp rfl)
    | reader i =>
      apply ih ((bShotProtocol n b).step C (.reader i)) _ hβ
      simp [step, bShotProtocol, hbb]

/-- In `bShotProtocol`, if the blackboard is `none` at `C` and a reader-only schedule `β` ends
with `some (j, t)`, then `t.1` is at least `r_j`'s step count at `C`. -/
private theorem bShot_written_ge_stepCount {n b : Nat}
    (C : Config n (Option (Fin n × Fin b)) Unit (Nat × Option (Fin n × Fin b)))
    (hbb : C.bb = none) {β : Schedule n} (hns : Proc.sig ∉ β)
    {j : Fin n} {t : Fin b} (hend : ((bShotProtocol n b).exec C β).bb = some (j, t)) :
    (C.readerState j).1 ≤ t.1 := by
  induction β generalizing C with
  | nil =>
    rw [exec_nil, hbb] at hend
    cases hend
  | cons p β ih =>
    have hp : p ≠ Proc.sig := fun h => hns (by subst h; exact List.mem_cons_self)
    have hβ : Proc.sig ∉ β := fun h => hns (List.mem_cons_of_mem p h)
    cases p with
    | sig => exact False.elim (hp rfl)
    | reader i =>
      rw [exec_cons] at hend
      by_cases hk : (C.readerState i).1 < b
      · have hstep_bb : ((bShotProtocol n b).step C (.reader i)).bb =
            some (i, ⟨(C.readerState i).1, hk⟩) := by
          simp [step, bShotProtocol, hbb, hk]
        have hpers := bShot_some_persists ((bShotProtocol n b).step C (.reader i)) hstep_bb hβ
        rw [hpers] at hend
        have hpair := Option.some.inj hend
        cases hpair
        exact le_refl _
      · have hstep_bb : ((bShotProtocol n b).step C (.reader i)).bb = none := by
          simp [step, bShotProtocol, hbb, hk]
        have hle := ih ((bShotProtocol n b).step C (.reader i)) hstep_bb hβ hend
        have hmono : (C.readerState j).1 ≤ (((bShotProtocol n b).step C (.reader i)).readerState j).1 := by
          by_cases hij : j = i
          · subst hij; simp [step, bShotProtocol, Function.update_self]
          · simp [step, bShotProtocol, Function.update_of_ne hij]
        exact le_trans hmono hle

/-- **Repaired `b`-Shot Upper Bound (Section 3):** For all `n, b : ℕ`, `bShotProtocol n b`
solves `b`-shot signal detection (every reader taking at most `b + 1` steps) using
`m = b * n + 1` blackboard values. -/
theorem bShotProtocol_solves (n b : Nat) :
    (bShotProtocol n b).SolvesBoundedShot b := by
  intro α₁ α₂ i hnot hadm
  set sys := bShotProtocol n b
  set C₀ := sys.exec sys.initConfig α₁
  set C₁ := sys.step C₀ (.reader i)
  set C₂ := sys.exec C₁ α₂
  have hexec₁ : sys.exec sys.initConfig (α₁ ++ [.reader i]) = C₁ := by
    rw [exec_append, exec_singleton]
  have hexec₂ : sys.exec sys.initConfig (α₁ ++ [.reader i] ++ α₂) = C₂ := by
    rw [exec_append, hexec₁]
  rw [hexec₂]
  have hcnt_all : countSteps (.reader i) (α₁ ++ [.reader i] ++ α₂ ++ [.reader i]) ≤ b + 1 :=
    hadm i
  have hcnt_α₁ : countSteps (.reader i) α₁ + 1 ≤ b := by
    simp only [countSteps_append, countSteps_cons, countSteps_nil, ↓reduceIte] at hcnt_all
    omega
  have hk0_eq : (C₀.readerState i).1 = countSteps (.reader i) α₁ := by
    have h := bShot_stepCount_gen sys.initConfig α₁ i
    simpa [sys, C₀, initConfig, bShotProtocol] using h
  have hk0_lt : (C₀.readerState i).1 < b := by omega
  have hst₁_cnt : (C₁.readerState i).1 = (C₀.readerState i).1 + 1 := by
    simp [C₁, step, sys, bShotProtocol, Function.update_self]
  have hst₁_vi : (C₁.readerState i).2 = C₁.bb := by
    simp [C₁, step, sys, bShotProtocol, Function.update_self, hk0_lt]
  have hbb₁_ne : C₁.bb ≠ none := by
    simp only [C₁, step, sys, bShotProtocol]
    by_cases h0 : C₀.bb = none
    · simp [h0, hk0_lt]
    · simp [h0]
  have hst₂ : C₂.readerState i = C₁.readerState i :=
    readerState_exec_of_not_mem sys C₁ hnot
  have hne0 : (C₁.readerState i).1 ≠ 0 := by
    rw [hst₁_cnt]
    omega
  have hout : sys.readerOut C₂ i = decide (C₂.bb ≠ C₁.bb) := by
    simp only [readerOut, sys, bShotProtocol, hst₂, hst₁_vi, hne0, ↓reduceIte]
  rw [hout]
  by_cases hsig : Proc.sig ∈ α₂
  · rw [decide_eq_true hsig]
    obtain ⟨β₁, β₂, hsplit, hns⟩ := exists_last_mem_split hsig
    set Cs := sys.step (sys.exec C₁ β₁) .sig
    have hC₂_eq : C₂ = sys.exec Cs β₂ := by
      simp only [C₂, Cs, hsplit, exec_append, exec_singleton]
    have hCs_bb : Cs.bb = none := by
      simp [Cs, step, sys, bShotProtocol]
    rw [decide_eq_true_iff]
    intro hbb_eq
    obtain ⟨⟨j₀, t₀⟩, hC₁_bb⟩ : ∃ x, C₁.bb = some x := Option.ne_none_iff_exists'.1 hbb₁_ne
    have hC₂_some : (sys.exec Cs β₂).bb = some (j₀, t₀) := by
      rw [← hC₂_eq, hbb_eq, hC₁_bb]
    have hge_Cs : (Cs.readerState j₀).1 ≤ t₀.1 :=
      bShot_written_ge_stepCount Cs hCs_bb hns hC₂_some
    have hfresh : t₀.1 < (C₁.readerState j₀).1 := by
      have hf := bShot_freshness (n := n) (b := b) (α₁ ++ [.reader i]) j₀ t₀
      rw [hexec₁] at hf
      exact hf hC₁_bb
    have hmono : (C₁.readerState j₀).1 ≤ (Cs.readerState j₀).1 := by
      have hsc := bShot_stepCount_gen C₁ (β₁ ++ [.sig]) j₀
      have hCs_eq : Cs = sys.exec C₁ (β₁ ++ [.sig]) := by
        rw [exec_append, exec_singleton]
      rw [← hCs_eq] at hsc
      omega
    omega
  · rw [decide_eq_false hsig]
    obtain ⟨x, hC₁_bb⟩ : ∃ x, C₁.bb = some x := Option.ne_none_iff_exists'.1 hbb₁_ne
    have hpers : C₂.bb = some x := bShot_some_persists C₁ hC₁_bb hsig
    rw [hpers, hC₁_bb]
    simp

/-- Literal-prose buggy `b`-shot variant (omitting the `v_i` update when a reader reads a nonzero
value during steps `1, ..., b`). -/
def bShotLiteralProseBuggy (n b : Nat) :
    SignalDetectionSys n (Option (Fin n × Fin b)) Unit (Nat × Option (Fin n × Fin b)) where
  initVal := none
  initSig := ()
  initReader := fun _ => (0, none)
  sigStep := fun _ _ => ((), none)
  readerStep := fun i st bb =>
    let k := st.1
    let vi := st.2
    let ret : Bool := if k = 0 then false else decide (bb ≠ vi)
    if h : bb = none ∧ k < b then
      let bb' := some (i, ⟨k, h.2⟩)
      ((k + 1, bb'), bb', ret)
    else
      ((k + 1, vi), bb, ret)

/-- Explicit refutation of the literal-prose `b`-shot omission for `n = 2, b = 2`: along the
admissible 6-step schedule `[r_0, r_1, s, r_0, r_1, r_1]` (each reader taking at most `3 = b + 1`
steps), reader `r_1` falsely returns `true` on its third step despite no intervening signal. -/
theorem bShotLiteralProseBuggy_fails :
    ¬ (bShotLiteralProseBuggy 2 2).SolvesBoundedShot 2 := by
  intro hsol
  let r0 : Proc 2 := .reader ⟨0, by omega⟩
  let r1 : Proc 2 := .reader ⟨1, by omega⟩
  have hadm : AtMostStepsPerReader 3 ([r0, r1, .sig, r0] ++ [r1] ++ [] ++ [r1]) := by
    intro i
    fin_cases i <;> decide
  have hout := hsol [r0, r1, .sig, r0] [] ⟨1, by omega⟩ (by simp) hadm
  have hval : (bShotLiteralProseBuggy 2 2).readerOut
      ((bShotLiteralProseBuggy 2 2).exec (bShotLiteralProseBuggy 2 2).initConfig
        ([r0, r1, .sig, r0] ++ [r1] ++ [])) ⟨1, by omega⟩ = true := by
    decide
  rw [hval] at hout
  cases hout

/-- Explicit `m = n + 1` one-shot signal detection protocol from Section 3 (`V = Option (Fin n)`
with `none` representing `0` and `some i` representing `i + 1`). -/
def oneShotProtocol (n : Nat) :
    SignalDetectionSys n (Option (Fin n)) Unit (Option (Option (Fin n))) where
  initVal := none
  initSig := ()
  initReader := fun _ => none
  sigStep := fun _ _ => ((), none)
  readerStep := fun i st bb =>
    match st with
    | none =>
        let bb' := match bb with | none => some i | some j => some j
        (some bb', bb', false)
    | some vi =>
        (some vi, bb, decide (bb ≠ vi))

/-- The one-shot protocol stores exactly `n + 1` distinct blackboard values. -/
theorem oneShotProtocol_card (n : Nat) :
    Fintype.card (Option (Fin n)) = n + 1 := by
  simp [Fintype.card_option]

/-- In `oneShotProtocol`, if the blackboard holds `some j`, then reader `r_j` has already taken
at least one step (`readerState j ≠ none`). -/
private theorem oneShot_freshness_step {n : Nat}
    (C : Config n (Option (Fin n)) Unit (Option (Option (Fin n))))
    (hinv : ∀ j, C.bb = some j → C.readerState j ≠ none) (p : Proc n) :
    ∀ j, ((oneShotProtocol n).step C p).bb = some j →
      ((oneShotProtocol n).step C p).readerState j ≠ none := by
  cases p with
  | sig =>
    intro j hbb
    simp [step, oneShotProtocol] at hbb
  | reader i =>
    intro j hbb
    simp only [step, oneShotProtocol] at hbb ⊢
    cases hst : C.readerState i with
    | none =>
      rw [hst] at hbb
      cases hcb : C.bb with
      | none =>
        rw [hcb] at hbb
        have hij := Option.some.inj hbb
        subst hij
        simp [Function.update_self]
      | some k =>
        rw [hcb] at hbb
        have hjk := Option.some.inj hbb
        subst hjk
        by_cases hki : k = i
        · subst hki; simp [Function.update_self]
        · simp [Function.update_of_ne hki]
          exact hinv k hcb
    | some vi =>
      rw [hst] at hbb
      by_cases hji : j = i
      · subst hji; simp [Function.update_self]
      · simp [Function.update_of_ne hji]
        exact hinv j hbb

/-- Freshness invariant for `oneShotProtocol` from `initConfig`. -/
private theorem oneShot_freshness {n : Nat} (α : Schedule n) :
    ∀ j, ((oneShotProtocol n).exec (oneShotProtocol n).initConfig α).bb = some j →
      ((oneShotProtocol n).exec (oneShotProtocol n).initConfig α).readerState j ≠ none := by
  suffices ∀ C, (∀ j, C.bb = some j → C.readerState j ≠ none) →
      ∀ j, ((oneShotProtocol n).exec C α).bb = some j →
        ((oneShotProtocol n).exec C α).readerState j ≠ none by
    apply this (oneShotProtocol n).initConfig
    intro j hbb
    simp [initConfig, oneShotProtocol] at hbb
  induction α with
  | nil => intro C hinv; exact hinv
  | cons p α ih =>
    intro C hinv
    exact ih ((oneShotProtocol n).step C p) (oneShot_freshness_step C hinv p)

/-- In `oneShotProtocol`, a non-`none` blackboard value persists across any reader-only schedule. -/
private theorem oneShot_some_persists {n : Nat}
    (C : Config n (Option (Fin n)) Unit (Option (Option (Fin n))))
    {j : Fin n} (hbb : C.bb = some j) {β : Schedule n} (hns : Proc.sig ∉ β) :
    ((oneShotProtocol n).exec C β).bb = some j := by
  induction β generalizing C with
  | nil => exact hbb
  | cons p β ih =>
    have hp : p ≠ Proc.sig := fun h => hns (by subst h; exact List.mem_cons_self)
    have hβ : Proc.sig ∉ β := fun h => hns (List.mem_cons_of_mem p h)
    cases p with
    | sig => exact False.elim (hp rfl)
    | reader i =>
      apply ih ((oneShotProtocol n).step C (.reader i)) _ hβ
      simp only [step, oneShotProtocol]
      cases C.readerState i <;> simp [hbb]

/-- In `oneShotProtocol`, if `C.bb = none` and a reader-only schedule `β` ends with `some j`,
then reader `r_j` had not stepped yet at `C` (`C.readerState j = none`). -/
private theorem oneShot_written_was_none {n : Nat}
    (C : Config n (Option (Fin n)) Unit (Option (Option (Fin n))))
    (hbb : C.bb = none) {β : Schedule n} (hns : Proc.sig ∉ β)
    {j : Fin n} (hend : ((oneShotProtocol n).exec C β).bb = some j) :
    C.readerState j = none := by
  induction β generalizing C with
  | nil =>
    rw [exec_nil, hbb] at hend
    cases hend
  | cons p β ih =>
    have hp : p ≠ Proc.sig := fun h => hns (by subst h; exact List.mem_cons_self)
    have hβ : Proc.sig ∉ β := fun h => hns (List.mem_cons_of_mem p h)
    cases p with
    | sig => exact False.elim (hp rfl)
    | reader i =>
      rw [exec_cons] at hend
      cases hst : C.readerState i with
      | none =>
        have hstep_bb : ((oneShotProtocol n).step C (.reader i)).bb = some i := by
          simp [step, oneShotProtocol, hst, hbb]
        have hpers := oneShot_some_persists ((oneShotProtocol n).step C (.reader i)) hstep_bb hβ
        rw [hpers] at hend
        have hij := Option.some.inj hend
        subst hij
        exact hst
      | some vi =>
        have hstep_bb : ((oneShotProtocol n).step C (.reader i)).bb = none := by
          simp [step, oneShotProtocol, hst, hbb]
        have hprev := ih ((oneShotProtocol n).step C (.reader i)) hstep_bb hβ hend
        by_cases hji : j = i
        · subst hji
          simp [step, oneShotProtocol, hst, Function.update_self] at hprev
        · simpa [step, oneShotProtocol, hst, Function.update_of_ne hji] using hprev

/-- Monotonicity of `readerState ≠ none` in `oneShotProtocol`. -/
private theorem oneShot_seen_mono {n : Nat}
    (C : Config n (Option (Fin n)) Unit (Option (Option (Fin n))))
    (β : Schedule n) {j : Fin n} (hseen : C.readerState j ≠ none) :
    ((oneShotProtocol n).exec C β).readerState j ≠ none := by
  induction β generalizing C with
  | nil => exact hseen
  | cons p β ih =>
    apply ih ((oneShotProtocol n).step C p)
    cases p with
    | sig => exact hseen
    | reader i =>
      by_cases hji : j = i
      · subst hji
        simp only [step, oneShotProtocol]
        cases C.readerState j <;> simp [Function.update_self]
      · simp only [step, oneShotProtocol]
        cases C.readerState i <;> simp [Function.update_of_ne hji, hseen]

/-- **One-Shot Upper Bound (Section 3):** `oneShotProtocol n` solves one-shot signal detection
using `m = n + 1` blackboard values for every `n : ℕ`. -/
theorem oneShotProtocol_solves (n : Nat) :
    (oneShotProtocol n).SolvesOneShot := by
  intro α₁ α₂ i hnot hadm
  set sys := oneShotProtocol n
  set C₀ := sys.exec sys.initConfig α₁
  set C₁ := sys.step C₀ (.reader i)
  set C₂ := sys.exec C₁ α₂
  have hexec₁ : sys.exec sys.initConfig (α₁ ++ [.reader i]) = C₁ := by
    rw [exec_append, exec_singleton]
  have hexec₂ : sys.exec sys.initConfig (α₁ ++ [.reader i] ++ α₂) = C₂ := by
    rw [exec_append, hexec₁]
  rw [hexec₂]
  have hcnt := hadm i
  have hnot_α₁ : Proc.reader i ∉ α₁ := by
    rw [← countSteps_eq_zero_iff_not_mem]
    simp only [countSteps_append, countSteps_cons, countSteps_nil, ↓reduceIte] at hcnt
    omega
  have hst₀ : C₀.readerState i = none := by
    rw [readerState_exec_of_not_mem sys sys.initConfig hnot_α₁]
    rfl
  have hst₁ : C₁.readerState i = some C₁.bb := by
    simp only [C₁, step, sys, oneShotProtocol, hst₀, Function.update_self]
  have hbb₁_ne : C₁.bb ≠ none := by
    simp only [C₁, step, sys, oneShotProtocol, hst₀]
    cases C₀.bb <;> simp
  have hst₂ : C₂.readerState i = some C₁.bb := by
    rw [readerState_exec_of_not_mem sys C₁ hnot, hst₁]
  have hout : sys.readerOut C₂ i = decide (C₂.bb ≠ C₁.bb) := by
    simp [readerOut, sys, oneShotProtocol, hst₂]
  rw [hout]
  by_cases hsig : Proc.sig ∈ α₂
  · rw [decide_eq_true hsig, decide_eq_true_iff]
    obtain ⟨β₁, β₂, hsplit, hns⟩ := exists_last_mem_split hsig
    set Cs := sys.step (sys.exec C₁ β₁) .sig
    have hC₂_eq : C₂ = sys.exec Cs β₂ := by
      simp only [C₂, Cs, hsplit, exec_append, exec_singleton]
    have hCs_bb : Cs.bb = none := by simp [Cs, step, sys, oneShotProtocol]
    intro hbb_eq
    obtain ⟨j₀, hC₁_bb⟩ := Option.ne_none_iff_exists'.1 hbb₁_ne
    have hC₂_some : (sys.exec Cs β₂).bb = some j₀ := by
      rw [← hC₂_eq, hbb_eq, hC₁_bb]
    have hCs_none : Cs.readerState j₀ = none :=
      oneShot_written_was_none Cs hCs_bb hns hC₂_some
    have hC₁_seen : C₁.readerState j₀ ≠ none := by
      have hf := oneShot_freshness (n := n) (α₁ ++ [.reader i]) j₀
      rw [hexec₁] at hf
      exact hf hC₁_bb
    have hCs_seen : Cs.readerState j₀ ≠ none := by
      have hCs_exec : Cs = sys.exec C₁ (β₁ ++ [.sig]) := by
        rw [exec_append, exec_singleton]
      rw [hCs_exec]
      exact oneShot_seen_mono C₁ (β₁ ++ [.sig]) hC₁_seen
    exact hCs_seen hCs_none
  · rw [decide_eq_false hsig]
    obtain ⟨j₀, hC₁_bb⟩ := Option.ne_none_iff_exists'.1 hbb₁_ne
    have hpers : C₂.bb = some j₀ := oneShot_some_persists C₁ hC₁_bb hsig
    rw [hpers, hC₁_bb]
    simp

/-- **Lemma 5 (Section 3):** Let `C' = C r_i` be reached by `α₀ ++ [r_i]`. If `α = α₁ ++ α₂`
contains neither `s` nor `r_i`, and `β = β₁ ++ β₂` does not contain `r_i`, then for the
intermediate configuration `D = C' α₁` in `α` and `E = (C' α s) β₁` in `β`, provided both
extensions ending with `r_i` are admissible, `D.bb ≠ E.bb`. -/
theorem lemma5_oneShot_bb_disjoint {n : Nat} {V S_s S_r : Type}
    {sys : SignalDetectionSys n V S_s S_r} {Adm : Schedule n → Prop}
    (hsol : sys.SolvesOnPrefix Adm)
    {α₀ α₁ α₂ β₁ : Schedule n} {i : Fin n}
    (hns₁ : Proc.sig ∉ α₁)
    (hni₁ : Proc.reader i ∉ α₁)
    (hni₂ : Proc.reader i ∉ α₂)
    (hniβ : Proc.reader i ∉ β₁)
    (hadmD : Adm (α₀ ++ [.reader i] ++ α₁ ++ [.reader i]))
    (hadmE : Adm (α₀ ++ [.reader i] ++ ((α₁ ++ α₂) ++ [.sig] ++ β₁) ++ [.reader i])) :
    (sys.exec sys.initConfig (α₀ ++ [.reader i] ++ α₁)).bb ≠
      (sys.exec sys.initConfig (α₀ ++ [.reader i] ++ ((α₁ ++ α₂) ++ [.sig] ++ β₁))).bb := by
  set C' := sys.exec sys.initConfig (α₀ ++ [.reader i])
  set D := sys.exec C' α₁
  set E := sys.exec C' ((α₁ ++ α₂) ++ [.sig] ++ β₁)
  have hD_eq : sys.exec sys.initConfig (α₀ ++ [.reader i] ++ α₁) = D := by
    rw [exec_append]
  have hE_eq : sys.exec sys.initConfig (α₀ ++ [.reader i] ++ ((α₁ ++ α₂) ++ [.sig] ++ β₁)) = E := by
    rw [exec_append]
  rw [hD_eq, hE_eq]
  have hniE : Proc.reader i ∉ (α₁ ++ α₂) ++ [.sig] ++ β₁ := by
    simp [hni₁, hni₂, hniβ]
  have hst : D.readerState i = E.readerState i := by
    rw [readerState_exec_of_not_mem sys C' hni₁, readerState_exec_of_not_mem sys C' hniE]
  have houtD : sys.readerOut D i = false := by
    have h := hsol α₀ α₁ i hni₁ hadmD
    rw [hD_eq, decide_eq_false hns₁] at h
    exact h
  have houtE : sys.readerOut E i = true := by
    have h := hsol α₀ ((α₁ ++ α₂) ++ [.sig] ++ β₁) i hniE hadmE
    rw [hE_eq] at h
    have hsigE : Proc.sig ∈ (α₁ ++ α₂) ++ [.sig] ++ β₁ := by simp
    rw [decide_eq_true hsigE] at h
    exact h
  exact bb_ne_of_readerOut_ne sys hst (by rw [houtD, houtE]; decide)

/-- Helper schedule `s r_0 s r_1 ... s r_{k-1}` building configuration `C_k` in Theorem 2. -/
def oneShotChain (n : Nat) : (k : Nat) → k ≤ n → Schedule n
  | 0, _ => []
  | k + 1, hk => oneShotChain n k (Nat.le_of_succ_le hk) ++ [.sig, .reader ⟨k, hk⟩]

/-- Exact reader step count in `oneShotChain n k`: `1` if `r.1 < k`, and `0` otherwise. -/
private theorem countSteps_oneShotChain (n : Nat) (k : Nat) (hk : k ≤ n) (r : Fin n) :
    countSteps (.reader r) (oneShotChain n k hk) = if r.1 < k then 1 else 0 := by
  induction k with
  | zero => simp [oneShotChain]
  | succ k ih =>
    simp only [oneShotChain, countSteps_append, countSteps_cons, countSteps_nil,
      ih (Nat.le_of_succ_le hk)]
    have hns : Proc.sig ≠ Proc.reader r := fun h => by cases h
    simp only [hns, ↓reduceIte]
    by_cases hrk : r.1 < k
    · have hne : Proc.reader ⟨k, hk⟩ ≠ Proc.reader r := by
        intro h; have hval := congrArg Fin.val (Proc.reader.inj h); dsimp only at hval; omega
      have hlt : r.1 < k + 1 := by omega
      simp [hrk, hlt, hne]
    · by_cases heq : r.1 = k
      · have hreq : Proc.reader ⟨k, hk⟩ = Proc.reader r := by
          congr 1; exact Fin.ext heq.symm
        have hlt : r.1 < k + 1 := by omega
        simp [hrk, hlt, hreq]
      · have hne : Proc.reader ⟨k, hk⟩ ≠ Proc.reader r := by
          intro h; have hval := congrArg Fin.val (Proc.reader.inj h); dsimp only at hval; omega
        have hnlt : ¬ r.1 < k + 1 := by omega
        simp [hrk, hnlt, hne]

/-- Prefix split of `oneShotChain`: for `k₁ < k₂ ≤ n`, `oneShotChain n k₂` extends
`oneShotChain n k₁` by a suffix beginning with `.sig` and containing only readers with index
`≥ k₁`. -/
private theorem oneShotChain_split (n : Nat) {k₁ k₂ : Nat} (hlt : k₁ < k₂) (hk₂ : k₂ ≤ n) :
    ∃ β : Schedule n,
      oneShotChain n k₂ hk₂ = oneShotChain n k₁ (by omega) ++ [.sig] ++ β ∧
      ∀ r : Fin n, r.1 < k₁ → Proc.reader r ∉ β := by
  induction k₂ with
  | zero => omega
  | succ k ih =>
    by_cases hkeq : k₁ = k
    · subst hkeq
      refine ⟨[.reader ⟨k₁, hk₂⟩], ?_, ?_⟩
      · simp [oneShotChain]
      · intro r hr hmem
        simp only [List.mem_singleton] at hmem
        have hval := congrArg Fin.val (Proc.reader.inj hmem)
        dsimp only at hval
        omega
    · have hlt' : k₁ < k := by omega
      obtain ⟨β, hEq, hnot⟩ := ih hlt' (Nat.le_of_succ_le hk₂)
      refine ⟨β ++ [.sig, .reader ⟨k, hk₂⟩], ?_, ?_⟩
      · simp [oneShotChain, hEq, List.append_assoc]
      · intro r hr hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hβ | hsig | hreq
        · exact hnot r hr hβ
        · cases hsig
        · have hval := congrArg Fin.val (Proc.reader.inj hreq)
          dsimp only at hval
          omega

/-- The `n + 1` schedules `C_1, ..., C_n, C_{n+1}` used in Theorem 2:
for `j < n`, `oneShotChain n (j + 1)`; for `j = n`, `oneShotChain n n ++ [.sig]`. -/
def oneShotTestSched (n : Nat) (j : Fin (n + 1)) : Schedule n :=
  if h : j.1 < n then oneShotChain n (j.1 + 1) h
  else oneShotChain n n (le_refl n) ++ [.sig]

/-- Every reader occurs at most once in `oneShotTestSched n j`. -/
private theorem countSteps_oneShotTestSched_le_one (n : Nat) (j : Fin (n + 1)) (r : Fin n) :
    countSteps (.reader r) (oneShotTestSched n j) ≤ 1 := by
  unfold oneShotTestSched
  split_ifs with h
  · rw [countSteps_oneShotChain]; split_ifs <;> omega
  · rw [countSteps_append, countSteps_oneShotChain, countSteps_cons, countSteps_nil]
    have hns : Proc.sig ≠ Proc.reader r := fun h => by cases h
    simp only [hns, ↓reduceIte]
    split_ifs <;> omega

/-- **Theorem 2 Lower Bound (Section 3):** Any algorithm solving one-shot signal detection
for `n` readers (including `n = 0`) requires at least `n + 1` distinct reachable blackboard
values, hence `n + 1 ≤ Fintype.card V`. -/
theorem theorem2_oneShot_lower_bound {n : Nat} {V S_s S_r : Type} [Fintype V]
    {sys : SignalDetectionSys n V S_s S_r} (hsol : sys.SolvesOneShot) :
    n + 1 ≤ Fintype.card V := by
  let enc : Fin (n + 1) → V := fun j => (sys.exec sys.initConfig (oneShotTestSched n j)).bb
  have hinj : Function.Injective enc := by
    intro j₁ j₂ heq
    by_contra hne
    wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
    · exact this heq.symm (Ne.symm hne) (by omega)
    have hj₁_lt : j₁.1 < n := by omega
    let ri : Fin n := ⟨j₁.1, hj₁_lt⟩
    let α₀ : Schedule n := oneShotChain n j₁.1 (Nat.le_of_succ_le hj₁_lt) ++ [.sig]
    have hsched₁ : oneShotTestSched n j₁ = α₀ ++ [.reader ri] := by
      simp [oneShotTestSched, hj₁_lt, α₀, ri, oneShotChain, List.append_assoc]
    have hsplit₂ : ∃ β : Schedule n,
        oneShotTestSched n j₂ = α₀ ++ [.reader ri] ++ [.sig] ++ β ∧ Proc.reader ri ∉ β := by
      by_cases hj₂_lt : j₂.1 < n
      · obtain ⟨β, hEq, hnot⟩ := oneShotChain_split n (k₁ := j₁.1 + 1) (k₂ := j₂.1 + 1)
          (by omega) hj₂_lt
        refine ⟨β, ?_, hnot ri (by simp [ri])⟩
        simpa [oneShotTestSched, hj₂_lt, α₀, ri, oneShotChain, List.append_assoc] using hEq
      · have hj₂_eq : j₂.1 = n := by omega
        by_cases hlast : j₁.1 + 1 = n
        · refine ⟨[], ?_, by simp⟩
          simp only [oneShotTestSched, hj₂_lt, ↓reduceDIte, List.append_nil]
          have hchain : oneShotChain n n (le_refl n) = α₀ ++ [.reader ri] := by
            have := oneShotChain n (j₁.1 + 1) hj₁_lt
            have hEq : oneShotChain n n (le_refl n) = oneShotChain n (j₁.1 + 1) hj₁_lt := by
              congr 1; exact hlast.symm
            rw [hEq]
            simp [oneShotChain, α₀, ri, List.append_assoc]
          rw [hchain]
        · obtain ⟨β, hEq, hnot⟩ := oneShotChain_split n (k₁ := j₁.1 + 1) (k₂ := n)
            (by omega) (le_refl n)
          refine ⟨β ++ [.sig], ?_, ?_⟩
          · simp only [oneShotTestSched, hj₂_lt, ↓reduceDIte]
            rw [hEq]
            simp [α₀, ri, oneShotChain, List.append_assoc]
          · intro hmem
            simp only [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with hβ | hsig
            · exact hnot ri (by simp [ri]) hβ
            · cases hsig
    obtain ⟨β, hsched₂, hniβ⟩ := hsplit₂
    have hadmD : AtMostStepsPerReader 2 (α₀ ++ [.reader ri] ++ [] ++ [.reader ri]) := by
      intro r
      rw [List.append_nil, ← hsched₁, countSteps_append, countSteps_cons, countSteps_nil]
      have hle := countSteps_oneShotTestSched_le_one n j₁ r
      split_ifs <;> omega
    have hadmE : AtMostStepsPerReader 2
        (α₀ ++ [.reader ri] ++ (([] ++ []) ++ [.sig] ++ β) ++ [.reader ri]) := by
      intro r
      have hEq : α₀ ++ [.reader ri] ++ (([] ++ []) ++ [.sig] ++ β) = oneShotTestSched n j₂ := by
        simpa [List.append_assoc] using hsched₂.symm
      rw [hEq, countSteps_append, countSteps_cons, countSteps_nil]
      have hle := countSteps_oneShotTestSched_le_one n j₂ r
      split_ifs <;> omega
    have hdisj := lemma5_oneShot_bb_disjoint hsol (α₀ := α₀) (α₁ := []) (α₂ := []) (β₁ := β)
      (i := ri) (by simp) (by simp) (by simp) hniβ hadmD hadmE
    have h1 : α₀ ++ [.reader ri] ++ [] = oneShotTestSched n j₁ := by
      rw [List.append_nil, hsched₁]
    have h2 : α₀ ++ [.reader ri] ++ (([] ++ []) ++ [.sig] ++ β) = oneShotTestSched n j₂ := by
      simpa [List.append_assoc] using hsched₂.symm
    rw [h1, h2] at hdisj
    exact hdisj heq
  have hcard := card_le_bb_via_succinctDS enc hinj
  simpa using hcard

/-- **Theorem 2 Tightness (Section 3):** Exact `m = n + 1` characterization for one-shot signal
detection across all `n : ℕ` (both necessity and sufficiency). -/
theorem theorem2_oneShot_tight (n : Nat) :
    (Fintype.card (Option (Fin n)) = n + 1 ∧ (oneShotProtocol n).SolvesOneShot) ∧
    (∀ {V S_s S_r : Type} [Fintype V] (sys : SignalDetectionSys n V S_s S_r),
      sys.SolvesOneShot → n + 1 ≤ Fintype.card V) :=
  ⟨⟨oneShotProtocol_card n, oneShotProtocol_solves n⟩,
    fun _ hsol => theorem2_oneShot_lower_bound hsol⟩

/-! ## Section 3: Sorted Reader Schedules, Prefix Sets `M(R)`, and Repaired Lemma 6 -/

/-- Sorted reader schedule `R~` executing each reader in `R` once in increasing index order. -/
def sortedReaders {n : Nat} (R : Finset (Fin n)) : Schedule n :=
  ((List.finRange n).filter (fun i => i ∈ R)).map Proc.reader

/-- Numeric bound characterizing `M(R) = {r_i : i ≤ max(R)}`: `0` when `R = ∅`, and
`(max R).1 + 1` otherwise. Ranges over `{0, ..., n}` (`n + 1` values). -/
def prefixBound {n : Nat} (R : Finset (Fin n)) : Nat :=
  if h : R.Nonempty then (R.max' h).1 + 1 else 0

/-- The prefix set of readers with index `< k` (`M(R)` when `k = prefixBound R`). -/
def prefixSet {n : Nat} (k : Nat) (p : Proc n) : Prop :=
  match p with
  | .sig => False
  | .reader i => i.1 < k

/-- `prefixBound R` always lies in `{0, ..., n}`. -/
theorem prefixBound_le {n : Nat} (R : Finset (Fin n)) : prefixBound R ≤ n := by
  unfold prefixBound
  split_ifs with h
  · exact (R.max' h).2
  · exact Nat.zero_le n

/-- Every reader in `R` has index strictly below `prefixBound R`. -/
theorem lt_prefixBound_of_mem {n : Nat} {R : Finset (Fin n)} {i : Fin n} (hi : i ∈ R) :
    i.1 < prefixBound R := by
  have hne : R.Nonempty := ⟨i, hi⟩
  simp only [prefixBound, hne, ↓reduceDIte]
  have hle : i ≤ R.max' hne := Finset.le_max' R i hi
  exact Nat.lt_succ_of_le hle

/-- If every reader in `R` has index `< k`, then `prefixBound R ≤ k`. -/
theorem prefixBound_le_of_forall_lt {n : Nat} {R : Finset (Fin n)} {k : Nat}
    (h : ∀ i ∈ R, i.1 < k) : prefixBound R ≤ k := by
  unfold prefixBound
  split_ifs with hne
  · exact h (R.max' hne) (Finset.max'_mem R hne)
  · exact Nat.zero_le k

/-- Membership in `sortedReaders R` characterizes exactly the readers in `R`. -/
theorem mem_sortedReaders_iff {n : Nat} (R : Finset (Fin n)) (p : Proc n) :
    p ∈ sortedReaders R ↔ ∃ i ∈ R, p = .reader i := by
  simp only [sortedReaders, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩

/-- The signaller never occurs in `sortedReaders R`. -/
theorem sig_not_mem_sortedReaders {n : Nat} (R : Finset (Fin n)) :
    Proc.sig ∉ sortedReaders R := by
  intro h
  obtain ⟨i, _, hi⟩ := (mem_sortedReaders_iff R .sig).1 h
  cases hi

/-- Every process in `sortedReaders R` belongs to `prefixSet (prefixBound R)`. -/
theorem onlyFrom_prefixSet_sortedReaders {n : Nat} (R : Finset (Fin n)) :
    OnlyFrom (prefixSet (prefixBound R)) (sortedReaders R) := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := (mem_sortedReaders_iff R p).1 hp
  exact lt_prefixBound_of_mem hi

/-- Helper: splitting a strictly increasing list of `Fin n` around a pivot `x : Fin n`. -/
private theorem filter_split_pairwise {n : Nat} (l : List (Fin n))
    (hsort : l.Pairwise (· < ·)) (P : Fin n → Bool) (x : Fin n) :
    l.filter P =
      l.filter (fun i => P i && decide (i.1 < x.1)) ++
      (if x ∈ l ∧ P x = true then [x] else []) ++
      l.filter (fun i => P i && decide (x.1 < i.1)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hsort
    obtain ⟨hlt_all, hsort_t⟩ := hsort
    have ih' := ih hsort_t
    by_cases hax : a.1 < x.1
    · have hne : x ≠ a := fun h => by subst h; omega
      have hgt : ¬ x.1 < a.1 := by omega
      have hmem : (x ∈ a :: t) ↔ (x ∈ t) := by simp [hne]
      simp only [List.filter_cons, hax, hgt, decide_true, decide_false, Bool.and_true,
        Bool.and_false, hmem]
      cases hPa : P a
      · simpa using ih'
      · simp [ih']
    · by_cases heq : a = x
      · subst heq
        have hlt_zero : ∀ y ∈ t, a.1 < y.1 := fun y hy => hlt_all y hy
        have hfilt_lt : t.filter (fun i => P i && decide (i.1 < a.1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          have hya := hlt_zero y hy
          have hnot : ¬ y.1 < a.1 := by omega
          simp [hnot]
        have hfilt_gt : t.filter (fun i => P i && decide (a.1 < i.1)) = t.filter P := by
          apply List.filter_congr
          intro y hy
          simp [hlt_zero y hy]
        have hna : ¬ a.1 < a.1 := Nat.lt_irrefl a.1
        simp only [List.filter_cons, hna, decide_false, Bool.and_false, List.mem_cons,
          true_or, true_and, hfilt_lt, hfilt_gt]
        cases hPa : P a <;> simp
      · have hgt : x.1 < a.1 := by
          have : a.1 ≠ x.1 := fun h => heq (Fin.ext h)
          omega
        have hxt : x ∉ t := fun hmem => by
          have hlt := hlt_all x hmem
          have hval : a.1 < x.1 := hlt
          omega
        have hfilt_lt : t.filter (fun i => P i && decide (i.1 < x.1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          have hlt : a.1 < y.1 := hlt_all y hy
          have hnot : ¬ y.1 < x.1 := by omega
          simp [hnot]
        have hfilt_gt : t.filter (fun i => P i && decide (x.1 < i.1)) = t.filter P := by
          apply List.filter_congr
          intro y hy
          have hlt : a.1 < y.1 := hlt_all y hy
          have hyx : x.1 < y.1 := by omega
          simp [hyx]
        have hne : x ≠ a := Ne.symm heq
        have hnx : x ∉ a :: t := by simp [hne, hxt]
        simp only [List.filter_cons, hax, hgt, decide_false, decide_true, Bool.and_false,
          Bool.and_true, hnx, false_and, ↓reduceIte, hfilt_lt, hfilt_gt,
          List.append_nil]
        cases hPa : P a <;> simp

/-- Splitting `sortedReaders R` around any reader `x ∈ R` into `< x`, `[x]`, and `> x`. -/
theorem sortedReaders_split_of_mem {n : Nat} (R : Finset (Fin n)) {x : Fin n} (hx : x ∈ R) :
    sortedReaders R =
      sortedReaders (R.filter (fun i => i.1 < x.1)) ++ [.reader x] ++
      sortedReaders (R.filter (fun i => x.1 < i.1)) := by
  have hsort : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [hij]
  have hsplit := filter_split_pairwise (List.finRange n) hsort (fun i => decide (i ∈ R)) x
  have hxm : x ∈ List.finRange n := List.mem_finRange x
  simp only [hxm, hx, decide_true, and_self, ↓reduceIte] at hsplit
  have hL : (List.finRange n).filter (fun i => decide (i ∈ R) && decide (i.1 < x.1)) =
      (List.finRange n).filter (fun i => decide (i ∈ R.filter (fun j => j.1 < x.1))) := by
    apply List.filter_congr
    intro y _
    simp [Finset.mem_filter]
  have hR : (List.finRange n).filter (fun i => decide (i ∈ R) && decide (x.1 < i.1)) =
      (List.finRange n).filter (fun i => decide (i ∈ R.filter (fun j => x.1 < j.1))) := by
    apply List.filter_congr
    intro y _
    simp [Finset.mem_filter]
  unfold sortedReaders
  rw [hsplit, hL, hR]
  simp [List.map_append]

/-- Splitting `sortedReaders R` around any reader `x ∉ R` into `< x` and `> x`. -/
theorem sortedReaders_split_of_not_mem {n : Nat} (R : Finset (Fin n)) {x : Fin n} (hx : x ∉ R) :
    sortedReaders R =
      sortedReaders (R.filter (fun i => i.1 < x.1)) ++
      sortedReaders (R.filter (fun i => x.1 < i.1)) := by
  have hsort : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [hij]
  have hsplit := filter_split_pairwise (List.finRange n) hsort (fun i => decide (i ∈ R)) x
  simp only [hx, decide_false, Bool.false_eq_true, and_false, ↓reduceIte, List.append_nil] at hsplit
  have hL : (List.finRange n).filter (fun i => decide (i ∈ R) && decide (i.1 < x.1)) =
      (List.finRange n).filter (fun i => decide (i ∈ R.filter (fun j => j.1 < x.1))) := by
    apply List.filter_congr
    intro y _
    simp [Finset.mem_filter]
  have hR : (List.finRange n).filter (fun i => decide (i ∈ R) && decide (x.1 < i.1)) =
      (List.finRange n).filter (fun i => decide (i ∈ R.filter (fun j => x.1 < j.1))) := by
    apply List.filter_congr
    intro y _
    simp [Finset.mem_filter]
  unfold sortedReaders
  rw [hsplit, hL, hR]
  simp [List.map_append]

/-- Any two distinct finite sets of readers `R ≠ R'` have a smallest distinguishing index `x`
where one contains `x`, the other does not, and they agree on all indices `< x`. -/
theorem exists_min_symmDiff {n : Nat} {R R' : Finset (Fin n)} (hne : R ≠ R') :
    ∃ x : Fin n,
      ((x ∈ R ∧ x ∉ R') ∨ (x ∈ R' ∧ x ∉ R)) ∧
      (∀ i : Fin n, i.1 < x.1 → (i ∈ R ↔ i ∈ R')) := by
  let D : Finset (Fin n) := (R \ R') ∪ (R' \ R)
  have hneD : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext i
    have hi : i ∉ D := by rw [hemp]; exact Finset.notMem_empty i
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, Classical.not_not] at hi
    exact ⟨hi.1, hi.2⟩
  let x : Fin n := D.min' hneD
  have hxD : x ∈ D := Finset.min'_mem D hneD
  refine ⟨x, ?_, ?_⟩
  · simpa [D, Finset.mem_union, Finset.mem_sdiff] using hxD
  · intro i hi
    have hni : i ∉ D := fun hin => not_le_of_gt hi (Finset.min'_le D i hin)
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, Classical.not_not] at hni
    exact ⟨hni.1, hni.2⟩

/-- **Repaired Lemma 6 (Section 4):** For any system over a finite blackboard domain `V`,
there exists a reachable configuration `D` such that for every set of readers `T`, some
`(M(T) ∪ {s})`-only schedule `β` restores the blackboard value `v(D T~ s β) = v(D T~)`.
(Corrects the printed off-by-one index `C_k T~_k` to `C_{k-1} T~_k` via 0-indexed `seq k`.) -/
theorem lemma6_identicalSignals_recurrence {n : Nat} {V S_s S_r : Type} [Fintype V]
    (sys : SignalDetectionSys n V S_s S_r) :
    ∃ D : Config n V S_s S_r, sys.Reachable D ∧
      ∀ T : Finset (Fin n), ∃ β : Schedule n,
        OnlyFrom (fun p => p = Proc.sig ∨ prefixSet (prefixBound T) p) β ∧
        (sys.exec D (sortedReaders T ++ [.sig] ++ β)).bb = (sys.exec D (sortedReaders T)).bb := by
  classical
  by_contra hno
  push Not at hno
  choose Tof hTof using fun C : {C // sys.Reachable C} => hno C.1 C.2
  let stepRec : {C // sys.Reachable C} → {C // sys.Reachable C} := fun C =>
    ⟨sys.exec C.1 (sortedReaders (Tof C) ++ [.sig]),
      C.2.exec (sortedReaders (Tof C) ++ [.sig])⟩
  let seq : Nat → {C // sys.Reachable C} :=
    Nat.rec ⟨sys.initConfig, Reachable.init sys⟩ (fun _ prev => stepRec prev)
  let f : Nat → Fin (n + 1) := fun j =>
    ⟨prefixBound (Tof (seq j)), Nat.lt_succ_of_le (prefixBound_le (Tof (seq j)))⟩
  obtain ⟨M, k₀, htail, hinf⟩ := exists_infinitely_many_max_tail f
  obtain ⟨idx, hstrict, hk₀_le, hidx_eq⟩ := exists_strictMono_of_frequently hinf k₀
  have hseg : ∀ a b : Nat, k₀ ≤ a → a ≤ b →
      ∃ γ : Schedule n,
        OnlyFrom (fun p => p = Proc.sig ∨ prefixSet M.1 p) γ ∧
        sys.exec (seq a).1 γ = (seq b).1 := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact ⟨[], OnlyFrom_nil _, rfl⟩
    | succ d ih =>
      obtain ⟨γ, hγ_only, hγ_eq⟩ := ih (by omega)
      refine ⟨γ ++ (sortedReaders (Tof (seq (a + d))) ++ [.sig]), ?_, ?_⟩
      · rw [OnlyFrom_append, OnlyFrom_append]
        refine ⟨hγ_only, ?_, ?_⟩
        · exact OnlyFrom_mono (fun p hp => by
            right
            cases p with
            | sig => cases hp
            | reader i =>
              have hle : (f (a + d)).1 ≤ M.1 := htail (a + d) (by omega)
              exact lt_of_lt_of_le hp hle)
            (onlyFrom_prefixSet_sortedReaders (Tof (seq (a + d))))
        · intro p hp
          simp only [List.mem_singleton] at hp
          left; exact hp
      · rw [exec_append, hγ_eq]
        rfl
  let val : Nat → V := fun r => (sys.exec (seq (idx r)).1 (sortedReaders (Tof (seq (idx r))))).bb
  have hinj : Function.Injective val := by
    intro r₁ r₂ heq
    by_contra hne
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this heq.symm (Ne.symm hne) (by omega)
    have hk_lt : idx r₁ < idx r₂ := hstrict hlt
    have hk_ge : k₀ ≤ idx r₁ := le_trans hk₀_le (hstrict.monotone (Nat.zero_le r₁))
    obtain ⟨γ, hγ_only, hγ_eq⟩ := hseg (idx r₁ + 1) (idx r₂) (by omega) hk_lt
    let β : Schedule n := γ ++ sortedReaders (Tof (seq (idx r₂)))
    have hM_k : prefixBound (Tof (seq (idx r₁))) = M.1 := congrArg Fin.val (hidx_eq r₁)
    have hM_l : prefixBound (Tof (seq (idx r₂))) = M.1 := congrArg Fin.val (hidx_eq r₂)
    have hβ_only : OnlyFrom (fun p => p = Proc.sig ∨ prefixSet (prefixBound (Tof (seq (idx r₁)))) p) β := by
      rw [hM_k, OnlyFrom_append]
      refine ⟨hγ_only, ?_⟩
      exact OnlyFrom_mono (fun p hp => by right; rw [← hM_l]; exact hp)
        (onlyFrom_prefixSet_sortedReaders (Tof (seq (idx r₂))))
    have hne_bb := hTof (seq (idx r₁)) β hβ_only
    have hchain : sys.exec (seq (idx r₁)).1 (sortedReaders (Tof (seq (idx r₁))) ++ [.sig] ++ β) =
        sys.exec (seq (idx r₂)).1 (sortedReaders (Tof (seq (idx r₂)))) := by
      simp only [β]
      rw [← List.append_assoc, exec_append, exec_append]
      change sys.exec (sys.exec (seq (idx r₁ + 1)).1 γ) (sortedReaders (Tof (seq (idx r₂)))) = _
      rw [hγ_eq]
    rw [hchain] at hne_bb
    exact hne_bb heq.symm
  have hinj_fin : Function.Injective (fun t : Fin (Fintype.card V + 1) => val t.1) :=
    fun a b h => Fin.ext (hinj h)
  have h := card_le_bb_via_succinctDS (fun t : Fin (Fintype.card V + 1) => val t.1) hinj_fin
  simp at h

/-! ## Section 4: Identical Signals (`Theorem 4`) and Write-First Signaller Corollary -/

/-- Unified `2^n` lower bound engine for Section 4: if a signal detection protocol over finite `V`
preserves blackboard equality between `D T~ x s β` and `D T~ s β` whenever `prefixBound T ≤ x.1`
and `β` is `(M(T) ∪ {s})`-only, then `R ↦ v(D R~)` is injective on the recurrence configuration
`D` from Lemma 6, yielding `2^n ≤ |V|` and `n ≤ Nat.log 2 |V|`. -/
theorem card_ge_two_pow_of_prefix_extension {n : Nat} {V S_s S_r : Type} [Fintype V]
    {sys : SignalDetectionSys n V S_s S_r} (hsol : sys.SolvesSignalDetection)
    (hext : ∀ (D : Config n V S_s S_r) (T : Finset (Fin n)) (x : Fin n) (β : Schedule n),
      sys.Reachable D →
      prefixBound T ≤ x.1 →
      OnlyFrom (fun p => p = Proc.sig ∨ prefixSet (prefixBound T) p) β →
      (sys.exec D (sortedReaders T ++ [.reader x, .sig] ++ β)).bb =
        (sys.exec D (sortedReaders T ++ [.sig] ++ β)).bb) :
    2 ^ n ≤ Fintype.card V ∧ n ≤ Nat.log 2 (Fintype.card V) := by
  obtain ⟨D, hD_reach, hD_rec⟩ := lemma6_identicalSignals_recurrence sys
  obtain ⟨αD, rfl⟩ := hD_reach
  let enc : Finset (Fin n) → V := fun R =>
    (sys.exec (sys.exec sys.initConfig αD) (sortedReaders R)).bb
  have hinj : Function.Injective enc := by
    intro R R' heq
    by_contra hne
    obtain ⟨x, hx_symm, hagree⟩ := exists_min_symmDiff hne
    wlog hxR : x ∈ R ∧ x ∉ R' generalizing R R'
    · rcases hx_symm with h1 | h2
      · exact False.elim (hxR h1)
      · exact this heq.symm (Ne.symm hne) (Or.inl h2)
          (fun i hi => (hagree i hi).symm) h2
    obtain ⟨hx_in, hx_out⟩ := hxR
    let T : Finset (Fin n) := R.filter (fun i => i.1 < x.1)
    let X : Finset (Fin n) := R.filter (fun i => x.1 < i.1)
    let X' : Finset (Fin n) := R'.filter (fun i => x.1 < i.1)
    have hT_eq : R'.filter (fun i => i.1 < x.1) = T := by
      ext i
      simp only [T, Finset.mem_filter]
      constructor
      · rintro ⟨hiR', hilt⟩; exact ⟨(hagree i hilt).2 hiR', hilt⟩
      · rintro ⟨hiR, hilt⟩; exact ⟨(hagree i hilt).1 hiR, hilt⟩
    have hsplitR : sortedReaders R = sortedReaders T ++ [.reader x] ++ sortedReaders X :=
      sortedReaders_split_of_mem R hx_in
    have hsplitR' : sortedReaders R' = sortedReaders T ++ sortedReaders X' := by
      rw [sortedReaders_split_of_not_mem R' hx_out, hT_eq]
    have hT_bound : prefixBound T ≤ x.1 :=
      prefixBound_le_of_forall_lt (fun i hi => (Finset.mem_filter.1 hi).2)
    obtain ⟨β, hβ_only, hβ_eq⟩ := hD_rec T
    have hbb_bridge :
        (sys.exec (sys.exec sys.initConfig αD) (sortedReaders T ++ [.reader x, .sig] ++ β)).bb =
          (sys.exec (sys.exec sys.initConfig αD) (sortedReaders T)).bb := by
      rw [hext _ T x β ⟨αD, rfl⟩ hT_bound hβ_only, hβ_eq]
    set DT := sys.exec (sys.exec sys.initConfig αD) (sortedReaders T)
    set DTxsβ := sys.exec (sys.exec sys.initConfig αD) (sortedReaders T ++ [.reader x, .sig] ++ β)
    have hInd_X' : Indist (fun p => ∃ i ∈ X', p = .reader i) DTxsβ DT := by
      refine ⟨hbb_bridge, ?_, ?_⟩
      · rintro ⟨i, _, h⟩; cases h
      · intro i ⟨j, hj, hij⟩
        have hji : i = j := Proc.reader.inj hij
        subst hji
        have hlt_x : x.1 < i.1 := (Finset.mem_filter.1 hj).2
        have hni_seg : Proc.reader i ∉ ([.reader x, .sig] ++ β) := by
          intro hmem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with (hrx | hsig) | hβ
          · have hval := congrArg Fin.val (Proc.reader.inj hrx); omega
          · cases hsig
          · rcases hβ_only (.reader i) hβ with hsig | hpref
            · cases hsig
            · exact absurd hpref (not_lt_of_ge (le_trans hT_bound (Nat.le_of_lt hlt_x)))
        change (sys.exec (sys.exec sys.initConfig αD) (sortedReaders T ++ [.reader x, .sig] ++ β)).readerState i =
          DT.readerState i
        rw [List.append_assoc, exec_append]
        exact readerState_exec_of_not_mem sys DT hni_seg
    have hX'_only : OnlyFrom (fun p => ∃ i ∈ X', p = .reader i) (sortedReaders X') :=
      fun p hp => (mem_sortedReaders_iff X' p).1 hp
    have hInd_after := hInd_X'.exec sys hX'_only
    have hbb_final :
        (sys.exec DTxsβ (sortedReaders X')).bb =
          (sys.exec (sys.exec sys.initConfig αD) (sortedReaders T ++ [.reader x] ++ sortedReaders X)).bb := by
      rw [hInd_after.1]
      change (sys.exec (sys.exec (sys.exec sys.initConfig αD) (sortedReaders T)) (sortedReaders X')).bb = _
      rw [← exec_append, ← hsplitR', ← hsplitR]
      exact heq.symm
    have hnx_X : Proc.reader x ∉ sortedReaders X := by
      intro hmem
      obtain ⟨j, hj, hxj⟩ := (mem_sortedReaders_iff X (.reader x)).1 hmem
      have hjeq := Proc.reader.inj hxj
      subst hjeq
      have := (Finset.mem_filter.1 hj).2
      omega
    have hnx_β : Proc.reader x ∉ β := by
      intro hmem
      rcases hβ_only (.reader x) hmem with hsig | hpref
      · cases hsig
      · exact absurd hpref (not_lt_of_ge hT_bound)
    have hnx_X' : Proc.reader x ∉ sortedReaders X' := by
      intro hmem
      obtain ⟨j, hj, hxj⟩ := (mem_sortedReaders_iff X' (.reader x)).1 hmem
      have hjeq := Proc.reader.inj hxj
      subst hjeq
      have := (Finset.mem_filter.1 hj).2
      omega
    have hnx_right : Proc.reader x ∉ ([.sig] ++ β ++ sortedReaders X') := by
      simp [hnx_β, hnx_X']
    let pref : Schedule n := αD ++ sortedReaders T
    have hC1_eq : sys.exec sys.initConfig (pref ++ [.reader x] ++ sortedReaders X) =
        sys.exec (sys.exec sys.initConfig αD) (sortedReaders T ++ [.reader x] ++ sortedReaders X) := by
      simp [pref, exec_append, List.append_assoc]
    have hC2_eq : sys.exec sys.initConfig (pref ++ [.reader x] ++ ([.sig] ++ β ++ sortedReaders X')) =
        sys.exec DTxsβ (sortedReaders X') := by
      simp [pref, DTxsβ, exec_append, List.append_assoc]
    have hst_x :
        (sys.exec sys.initConfig (pref ++ [.reader x] ++ sortedReaders X)).readerState x =
          (sys.exec sys.initConfig (pref ++ [.reader x] ++ ([.sig] ++ β ++ sortedReaders X'))).readerState x := by
      set Cx := sys.exec sys.initConfig (pref ++ [.reader x])
      have hl : sys.exec sys.initConfig (pref ++ [.reader x] ++ sortedReaders X) =
          sys.exec Cx (sortedReaders X) := by
        simp [Cx, exec_append, List.append_assoc]
      have hr : sys.exec sys.initConfig (pref ++ [.reader x] ++ ([.sig] ++ β ++ sortedReaders X')) =
          sys.exec Cx ([.sig] ++ β ++ sortedReaders X') := by
        simp [Cx, exec_append, List.append_assoc]
      rw [hl, hr, readerState_exec_of_not_mem sys Cx hnx_X,
        readerState_exec_of_not_mem sys Cx hnx_right]
    have hout1 := hsol pref (sortedReaders X) x hnx_X trivial
    have hns_X : Proc.sig ∉ sortedReaders X := sig_not_mem_sortedReaders X
    rw [decide_eq_false hns_X] at hout1
    have hout2 := hsol pref ([.sig] ++ β ++ sortedReaders X') x hnx_right trivial
    have hsig_r : Proc.sig ∈ [.sig] ++ β ++ sortedReaders X' := by simp
    rw [decide_eq_true hsig_r] at hout2
    have hbb_ne := bb_ne_of_readerOut_ne sys hst_x (by rw [hout1, hout2]; decide)
    rw [hC1_eq, hC2_eq] at hbb_ne
    exact hbb_ne hbb_final.symm
  have hcard := card_le_bb_via_succinctDS enc hinj
  rw [Fintype.card_finset, Fintype.card_fin] at hcard
  exact ⟨hcard, (bitSpace_le_log2_card hcard).1⟩

/-- **Theorem 4 (Section 4 — Identical Signals):** In any signal detection algorithm where
the signaller always resets the blackboard to a fixed value `v₀` (even with arbitrary signaller
local state), the blackboard stores `m ≥ 2^n` values (and `≥ n` bits), for all `n : ℕ`. -/
theorem theorem4_identicalSignals_lower_bound {n : Nat} {V S_s S_r : Type} [Fintype V]
    {sys : SignalDetectionSys n V S_s S_r}
    (hsol : sys.SolvesSignalDetection) (hid : sys.HasIdenticalSignals) :
    2 ^ n ≤ Fintype.card V ∧ n ≤ Nat.log 2 (Fintype.card V) := by
  obtain ⟨v₀, hv₀⟩ := hid
  apply card_ge_two_pow_of_prefix_extension hsol
  intro D T x β _ hT_bound hβ_only
  set C₁ := sys.exec D (sortedReaders T ++ [.reader x, .sig])
  set C₂ := sys.exec D (sortedReaders T ++ [.sig])
  have hstep_inv : ∀ (A B : Config n V S_s S_r) (γ : Schedule n),
      Indist (prefixSet (prefixBound T)) A B →
      OnlyFrom (fun p => p = Proc.sig ∨ prefixSet (prefixBound T) p) γ →
      Indist (prefixSet (prefixBound T)) (sys.exec A γ) (sys.exec B γ) := by
    intro A B γ hAB hγ
    induction γ generalizing A B with
    | nil => exact hAB
    | cons p γ ih =>
      rw [OnlyFrom_cons] at hγ
      apply ih _ _ _ hγ.2
      rcases hγ.1 with rfl | hpref
      · refine ⟨?_, fun h => False.elim h, fun i hi => hAB.2.2 i hi⟩
        simp only [step, hv₀]
      · exact hAB.step sys hpref
  have hbase : Indist (prefixSet (prefixBound T)) C₁ C₂ := by
    refine ⟨?_, fun h => False.elim h, ?_⟩
    · simp only [C₁, C₂, exec_append, exec_cons, exec_nil, step, hv₀]
    · intro i hi
      have hne : Proc.reader x ≠ Proc.reader i := by
        intro h
        have hxi := congrArg Fin.val (Proc.reader.inj h)
        exact absurd (hxi ▸ hi) (not_lt_of_ge hT_bound)
      simp only [C₁, C₂, exec_append, exec_cons, exec_nil, readerState_step_sig]
      exact readerState_step_of_ne sys _ hne
  have hfin := hstep_inv C₁ C₂ β hbase hβ_only
  simpa [C₁, C₂, exec_append] using hfin.1

/-- **Repaired Read/Write Signaller Corollary (Section 4):** In any signal detection algorithm
whose signaller is blackboard-independent (modeling a non-RMW read/write signaller whose solo
executions begin with a write / emit a reader-independent sequence of values), the blackboard
stores `m ≥ 2^n` values (and `≥ n` bits), for all `n : ℕ`. -/
theorem corollary_writeFirstSignaller_lower_bound {n : Nat} {V S_s S_r : Type} [Fintype V]
    {sys : SignalDetectionSys n V S_s S_r}
    (hsol : sys.SolvesSignalDetection) (hbi : sys.HasBlackboardIndependentSignaller) :
    2 ^ n ≤ Fintype.card V ∧ n ≤ Nat.log 2 (Fintype.card V) := by
  apply card_ge_two_pow_of_prefix_extension hsol
  intro D T x β _ hT_bound hβ_only
  set DT := sys.exec D (sortedReaders T)
  set C₁ := sys.step (sys.step DT (.reader x)) .sig
  set C₂ := sys.step DT .sig
  have hbase : Indist (fun p => p = Proc.sig ∨ prefixSet (prefixBound T) p) C₁ C₂ := by
    have hsig_eq : sys.sigStep (sys.step DT (.reader x)).sigState (sys.step DT (.reader x)).bb =
        sys.sigStep DT.sigState DT.bb := by
      rw [sigState_step_reader]
      exact hbi DT.sigState _ _
    refine ⟨?_, ?_, ?_⟩
    · exact congrArg Prod.snd hsig_eq
    · intro _
      exact congrArg Prod.fst hsig_eq
    · intro i hi
      rcases hi with hcontra | hpref
      · cases hcontra
      · have hne : Proc.reader x ≠ Proc.reader i := by
          intro h
          have hxi := congrArg Fin.val (Proc.reader.inj h)
          exact absurd (hxi ▸ hpref) (not_lt_of_ge hT_bound)
        simp only [C₁, C₂, readerState_step_sig]
        exact readerState_step_of_ne sys DT hne
  have hfin := hbase.exec sys hβ_only
  simpa [C₁, C₂, DT, exec_append, exec_cons, exec_nil] using hfin.1

/-- Concrete 1-reader system whose signaller begins by reading the blackboard and echoes what
it read, demonstrating why a read-first non-RMW signaller violates `v(D T~ x s) = v(D T~ s)`. -/
def readFirstSignallerCounterexample : SignalDetectionSys 1 Bool Unit Unit where
  initVal := false
  initSig := ()
  initReader := fun _ => ()
  sigStep := fun _ bb => ((), bb)
  readerStep := fun _ _ _ => ((), true, false)

/-- Explicit falsification of the read-first wording in Section 4: when the signaller reads
first and branches on the blackboard value, `v(C₀ r₀ s) ≠ v(C₀ s)`. -/
theorem readFirstSignaller_violates_bb_eq :
    (readFirstSignallerCounterexample.exec readFirstSignallerCounterexample.initConfig
      [.reader ⟨0, Nat.zero_lt_one⟩, .sig]).bb ≠
    (readFirstSignallerCounterexample.exec readFirstSignallerCounterexample.initConfig
      [.sig]).bb := by
  decide

/-! ## Section 5: Oblivious Processes (`Theorem 3`) and Dictionary Reduction -/

/-- The repeated schedule `ρ_k(R) = (s R~)^k` used in the proof of Theorem 3 (Section 5). -/
def rho {n : Nat} (R : Finset (Fin n)) : Nat → Schedule n
  | 0 => []
  | k + 1 => rho R k ++ (.sig :: sortedReaders R)

/-- `rho R` is additive in the repetition count: `ρ_{a + b}(R) = ρ_a(R) ++ ρ_b(R)`. -/
theorem rho_add {n : Nat} (R : Finset (Fin n)) (a b : Nat) :
    rho R (a + b) = rho R a ++ rho R b := by
  induction b with
  | zero => simp [rho]
  | succ b ih =>
    rw [Nat.add_succ, rho, ih, rho, List.append_assoc]

/-- Reader `r_k` appears in `rho R m` (for `m > 0`) iff `k ∈ R`; in particular, if `k ∉ R`,
then `r_k ∉ rho R m` for all `m`. -/
theorem reader_not_mem_rho {n : Nat} {R : Finset (Fin n)} {k : Fin n} (hk : k ∉ R) (m : Nat) :
    Proc.reader k ∉ rho R m := by
  induction m with
  | zero => simp [rho]
  | succ m ih =>
    intro hmem
    simp only [rho, List.mem_append, List.mem_cons] at hmem
    rcases hmem with hm | hsig | hr
    · exact ih hm
    · cases hsig
    · obtain ⟨j, hj, hkj⟩ := (mem_sortedReaders_iff R (.reader k)).1 hr
      have := Proc.reader.inj hkj
      subst this
      exact hk hj

/-- For `m > 0`, the signaller appears in `rho R m`. -/
theorem sig_mem_rho_of_pos {n : Nat} (R : Finset (Fin n)) {m : Nat} (hm : 0 < m) :
    Proc.sig ∈ rho R m := by
  cases m with
  | zero => omega
  | succ m =>
    simp [rho]

/-- On a finite blackboard domain `V`, every sequence `k ↦ v(C₀ ρ_k(R))` (`k ≥ 1`) repeats
within at most `|V| + 1` iterations. -/
theorem exists_rho_repeat {n : Nat} {V S_s S_r : Type} [Fintype V]
    (sys : SignalDetectionSys n V S_s S_r) (R : Finset (Fin n)) :
    ∃ i j : Nat, 0 < i ∧ i < j ∧
      (sys.exec sys.initConfig (rho R i)).bb = (sys.exec sys.initConfig (rho R j)).bb := by
  let f : Fin (Fintype.card V + 1) → V := fun t => (sys.exec sys.initConfig (rho R (t.1 + 1))).bb
  by_contra hno
  have hinj : Function.Injective f := by
    intro a b heq
    by_contra hne
    by_cases hab : a.1 < b.1
    · exact hno ⟨a.1 + 1, b.1 + 1, Nat.succ_pos _, by omega, heq⟩
    · have hba : b.1 < a.1 := by
        have : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
        omega
      exact hno ⟨b.1 + 1, a.1 + 1, Nat.succ_pos _, by omega, heq.symm⟩
  have hcard := card_le_bb_via_succinctDS f hinj
  simp at hcard

/-- **Theorem 3 (Section 5 — Oblivious Processes):** In any signal detection algorithm with
oblivious processes over a finite blackboard domain `V`, the map `R ↦ L(R)` (canonical repeating
blackboard value along `(s R~)^k`) is injective on `Finset (Fin n)`, yielding `2^n ≤ |V|` and
`n ≤ Nat.log 2 |V|` for every `n : ℕ`. -/
theorem theorem3_oblivious_lower_bound {n : Nat} {V S_s S_r : Type} [Fintype V]
    {sys : SignalDetectionSys n V S_s S_r}
    (hsol : sys.SolvesSignalDetection) (hobl : sys.IsOblivious) :
    2 ^ n ≤ Fintype.card V ∧ n ≤ Nat.log 2 (Fintype.card V) := by
  classical
  let idxI : Finset (Fin n) → Nat := fun R => Classical.choose (exists_rho_repeat sys R)
  let idxJ : Finset (Fin n) → Nat := fun R =>
    Classical.choose (Classical.choose_spec (exists_rho_repeat sys R))
  have hspec : ∀ R : Finset (Fin n),
      0 < idxI R ∧ idxI R < idxJ R ∧
      (sys.exec sys.initConfig (rho R (idxI R))).bb =
        (sys.exec sys.initConfig (rho R (idxJ R))).bb :=
    fun R => Classical.choose_spec (Classical.choose_spec (exists_rho_repeat sys R))
  let L : Finset (Fin n) → V := fun R => (sys.exec sys.initConfig (rho R (idxI R))).bb
  have hinj : Function.Injective L := by
    intro R R' heq
    by_contra hne
    have hk_ex : ∃ k : Fin n, (k ∈ R ∧ k ∉ R') ∨ (k ∈ R' ∧ k ∉ R) := by
      obtain ⟨k, hk, _⟩ := exists_min_symmDiff hne
      exact ⟨k, hk⟩
    obtain ⟨k, hk_symm⟩ := hk_ex
    wlog hk : k ∈ R' ∧ k ∉ R generalizing R R'
    · rcases hk_symm with h1 | h2
      · exact this heq.symm (Ne.symm hne) (Or.inr h1) h1
      · exact False.elim (hk h2)
    obtain ⟨hk_in, hk_out⟩ := hk
    obtain ⟨hi_pos, hij, hrep⟩ := hspec R
    obtain ⟨hi'_pos, _, _⟩ := hspec R'
    set i := idxI R
    set j := idxJ R
    set i' := idxI R'
    have hdiff_pos : 0 < j - i := by omega
    have hbb_cycle :
        (sys.exec sys.initConfig (rho R' i' ++ rho R (j - i))).bb =
          (sys.exec sys.initConfig (rho R' i')).bb := by
      rw [exec_append]
      have hobl_eq := bb_exec_eq_of_oblivious hobl (α := rho R (j - i))
        (C₁ := sys.exec sys.initConfig (rho R' i'))
        (C₂ := sys.exec sys.initConfig (rho R i)) heq.symm
      rw [hobl_eq, ← exec_append, ← rho_add, Nat.add_sub_of_le (Nat.le_of_lt hij), ← hrep]
      exact heq
    have hnk_rho : Proc.reader k ∉ rho R (j - i) := reader_not_mem_rho hk_out (j - i)
    have hst_eq :
        (sys.exec sys.initConfig (rho R' i' ++ rho R (j - i))).readerState k =
          (sys.exec sys.initConfig (rho R' i')).readerState k := by
      rw [exec_append]
      exact readerState_exec_of_not_mem sys _ hnk_rho
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi'_pos)
    have hsplitR' : sortedReaders R' =
        sortedReaders (R'.filter (fun r => r.1 < k.1)) ++ [.reader k] ++
        sortedReaders (R'.filter (fun r => k.1 < r.1)) :=
      sortedReaders_split_of_mem R' hk_in
    let pref : Schedule n :=
      rho R' m' ++ [.sig] ++ sortedReaders (R'.filter (fun r => r.1 < k.1))
    let tail : Schedule n := sortedReaders (R'.filter (fun r => k.1 < r.1))
    have hrho'_eq : rho R' i' = pref ++ [.reader k] ++ tail := by
      rw [hm', rho]
      simp [pref, tail, hsplitR', List.append_assoc]
    have hnk_tail : Proc.reader k ∉ tail := by
      intro hmem
      obtain ⟨r, hr, hkr⟩ := (mem_sortedReaders_iff _ (.reader k)).1 hmem
      have hreq := Proc.reader.inj hkr
      subst hreq
      have := (Finset.mem_filter.1 hr).2
      omega
    have hns_tail : Proc.sig ∉ tail := sig_not_mem_sortedReaders _
    have hout1 : sys.readerOut (sys.exec sys.initConfig (rho R' i')) k = false := by
      rw [hrho'_eq]
      have h := hsol pref tail k hnk_tail trivial
      rw [decide_eq_false hns_tail] at h
      exact h
    have hnk_tail2 : Proc.reader k ∉ tail ++ rho R (j - i) := by
      simp [hnk_tail, hnk_rho]
    have hsig_tail2 : Proc.sig ∈ tail ++ rho R (j - i) :=
      List.mem_append_right tail (sig_mem_rho_of_pos R hdiff_pos)
    have hout2 :
        sys.readerOut (sys.exec sys.initConfig (rho R' i' ++ rho R (j - i))) k = true := by
      have hEq : rho R' i' ++ rho R (j - i) = pref ++ [.reader k] ++ (tail ++ rho R (j - i)) := by
        rw [hrho'_eq, List.append_assoc]
      rw [hEq]
      have h := hsol pref (tail ++ rho R (j - i)) k hnk_tail2 trivial
      rw [decide_eq_true hsig_tail2] at h
      exact h
    have hbb_ne := bb_ne_of_readerOut_ne sys hst_eq (by rw [hout2, hout1]; decide)
    exact hbb_ne hbb_cycle
  have hcard := card_le_bb_via_succinctDS L hinj
  rw [Fintype.card_finset, Fintype.card_fin] at hcard
  exact ⟨hcard, (bitSpace_le_log2_card hcard).1⟩

/-- A sequential dictionary over universe `Fin n` with state space `V` supporting `insert`,
`query`, and `reset` (Section 1.4). -/
structure SeqDictionary (n : Nat) (V : Type) where
  -- Initial empty-dictionary state.
  init : V
  -- Insert key `i` into the dictionary.
  insert : Fin n → V → V
  -- Query whether `i` has been inserted since the last `reset` (or start).
  query : Fin n → V → Bool
  -- Reset the dictionary to empty.
  reset : V → V
  -- Specification: after executing any sequence of `reset` and `insert` operations, `query i`
  -- returns `true` iff `insert i` occurred after the most recent `reset`.
  query_reset : ∀ v i, query i (reset v) = false
  -- `insert i` makes `query i` return `true`.
  query_insert_self : ∀ v i, query i (insert i v) = true
  -- `insert j` (`j ≠ i`) preserves `query i`.
  query_insert_ne : ∀ v {i j}, i ≠ j → query i (insert j v) = query i v

/-- Any sequential dictionary over `V` induces an oblivious signal detection system over `V`
(Section 1.4): `s` runs `reset`, and `r_i` runs `query i` followed by `insert i` and returns
`!(query i)` (signalling `true` iff `i` was erased by `reset` since `r_i`'s preceding step). -/
def SeqDictionary.toObliviousSys {n : Nat} {V : Type} (D : SeqDictionary n V) :
    SignalDetectionSys n V Unit Unit where
  initVal := D.init
  initSig := ()
  initReader := fun _ => ()
  sigStep := fun _ v => ((), D.reset v)
  readerStep := fun i _ v => ((), D.insert i v, !(D.query i v))

/-- The dictionary-induced signal detection system is oblivious. -/
theorem SeqDictionary.toObliviousSys_isOblivious {n : Nat} {V : Type} (D : SeqDictionary n V) :
    D.toObliviousSys.IsOblivious where
  sig_oblivious := fun _ _ _ => rfl
  reader_oblivious := fun _ _ _ _ => rfl

/-- Helper tracking `D.query i` along a schedule avoiding `r_i`. -/
private theorem SeqDictionary.query_exec_of_not_mem {n : Nat} {V : Type} (D : SeqDictionary n V)
    (C : Config n V Unit Unit) {i : Fin n} {β : Schedule n} (hnot : Proc.reader i ∉ β) :
    D.query i (D.toObliviousSys.exec C β).bb = (D.query i C.bb && !(decide (Proc.sig ∈ β))) := by
  induction β generalizing C with
  | nil => simp
  | cons p β ih =>
    have hp : p ≠ .reader i := fun h => hnot (by subst h; exact List.mem_cons_self)
    have hβ : Proc.reader i ∉ β := fun h => hnot (List.mem_cons_of_mem p h)
    rw [exec_cons, ih (D.toObliviousSys.step C p) hβ]
    cases p with
    | sig =>
      simp [step, toObliviousSys, D.query_reset]
    | reader j =>
      have hij : i ≠ j := fun h => hp (by subst h; rfl)
      simp [step, toObliviousSys, D.query_insert_ne _ hij]

/-- The dictionary-induced oblivious system solves unrestricted signal detection, hence
Theorem 3 immediately implies `2^n ≤ |V|` for any sequential dictionary as well. -/
theorem SeqDictionary.toObliviousSys_solves {n : Nat} {V : Type} (D : SeqDictionary n V) :
    D.toObliviousSys.SolvesSignalDetection := by
  intro α₁ α₂ i hnot _
  set C₁ := D.toObliviousSys.exec D.toObliviousSys.initConfig (α₁ ++ [.reader i])
  have hq₁ : D.query i C₁.bb = true := by
    simp [C₁, exec_append, step, toObliviousSys, D.query_insert_self]
  rw [exec_append]
  change (!D.query i (D.toObliviousSys.exec C₁ α₂).bb) = decide (Proc.sig ∈ α₂)
  rw [D.query_exec_of_not_mem C₁ hnot, hq₁, Bool.true_and, Bool.not_not]

end PNP.EGWZ19OneShotAndRestrictedBounds
