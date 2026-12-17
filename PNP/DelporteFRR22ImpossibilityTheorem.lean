/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DelporteFRR22AgreementEquivTheorem

/-!
# Impossibility of `k`-Immediate Snapshot in Pure Read/Write Systems (Delporte et al. 2022, Section 3.2)

Theorem 3 of
- Carole Delporte, Hugues Fauconnier, Sergio Rajsbaum, and Michel Raynal,
  *"$t$-Resilient $k$-Immediate Snapshot and its Relation with Agreement Problems"*
  (`arXiv:2010.00096v1`), published as *"Distributed computability: Relating $k$-immediate
  snapshot and $x$-set agreement"*, *Information and Computation* **285**, Art. 104815, 2022,
  `doi:10.1016/j.ic.2021.104815`,

together with a self-contained proof of the Loui–Abu-Amara (1987) 1-resilient SWMR atomic-register
consensus impossibility (for every `n ≥ 2`, and specialized to wait-free 2-process consensus for
use in Theorem 7).

## Main Contents

1. **Schedule and subsequence toolkit** (`applySched_append`, `splice`, `stepConfig_decided_mono`,
   `countBefore`, `nthTrue`): finite/infinite schedule splicing, persistence of write-once
   decisions, and order-preserving compression of infinite schedules onto an infinite subsequence.
2. **Loui–Abu-Amara (1987) impossibility** (`no_swmr_consensus_ge2`, `no_swmr_consensus_two`):
   FLP-style bivalence argument over pure SWMR registers (`OId = Empty`). Every pair of steps by
   distinct processes `p ≠ q` either commutes or leaves the two post-configurations
   indistinguishable to all processes other than one of `{p, q}` (`swmr_diamond_agreeExcept`),
   yielding an infinite fair bivalent (hence non-deciding) run whenever `n ≥ 2` and two distinct
   input values exist.
3. **Interleaved composition and Theorem 3** (`redAlgo`, `theorem3_kIS_impossible_pure_swmr`,
   `theorem3_kIS_t_le_k_impossible`): composing an arbitrary pure-SWMR `t`-resilient `k`-IS
   implementation (`1 ≤ t ≤ k < n - 1`) with Algorithm 1 post-processing (writing binary inputs
   to `PROP`, alternating `k`-IS steps and post-steps, collecting `≥ n - 1` views, selecting the
   minimum view via `theorem4_core`, and reading `PROP` of its least process id) solves
   1-resilient binary consensus in pure SWMR registers, contradicting `no_swmr_consensus_ge2`.
   Combining with `theorem2_k_lt_t_impossible` eliminates every `k < n - 1` for `1 ≤ t < n`.
-/

set_option autoImplicit false

namespace PNP.DelporteFRR22ImpossibilityTheorem

open PNP.DelporteFRR22KISModelCore PNP.DelporteFRR22BorowskyGafniIS PNP.DelporteFRR22BGSimulation
  PNP.DelporteFRR22BorowskyGafniTheorem PNP.DelporteFRR22AgreementEquivTheorem

/-! ## Section 1: Schedule Splicing, Decision Persistence, and Subsequence Compression -/

section SchedTools

variable {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
  {OIn OOut : OId → Type} {State In Out : Type}

/-- Applying a concatenated finite schedule applies its two halves in order. -/
theorem applySched_append (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out)
    (σ τ : List (StepEvent n OId OOut)) :
    applySched A C (σ ++ τ) = applySched A (applySched A C σ) τ := by
  induction σ generalizing C with
  | nil => rfl
  | cons e rest ih => exact ih (stepConfig A C e)

/-- Shifting an infinite schedule by one step advances the starting configuration by `sched 0`. -/
theorem cfgAt_shift (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C0 : CARWConfig n RId RVal OId OIn OOut State Out) (sched : ℕ → StepEvent n OId OOut) :
    ∀ m, cfgAt A C0 sched (m + 1) =
      cfgAt A (stepConfig A C0 (sched 0)) (fun i => sched (i + 1)) m
  | 0 => rfl
  | m + 1 => by rw [cfgAt_succ, cfgAt_shift A C0 sched m]; rfl

/-- Splitting an infinite execution at time `a`. -/
theorem cfgAt_add (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C0 : CARWConfig n RId RVal OId OIn OOut State Out) (sched : ℕ → StepEvent n OId OOut)
    (a : ℕ) : ∀ b, cfgAt A C0 sched (a + b) =
      cfgAt A (cfgAt A C0 sched a) (fun i => sched (a + i)) b
  | 0 => rfl
  | b + 1 => by
      rw [show a + (b + 1) = (a + b) + 1 by omega, cfgAt_succ, cfgAt_add A C0 sched a b]; rfl

/-- If the first `σ.length` events of an infinite schedule agree with a finite list `σ`, then
`cfgAt` at `σ.length` equals `applySched A C0 σ`. -/
theorem cfgAt_eq_applySched (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (σ : List (StepEvent n OId OOut)) :
    ∀ (C0 : CARWConfig n RId RVal OId OIn OOut State Out) (sched : ℕ → StepEvent n OId OOut),
      (∀ i (hi : i < σ.length), sched i = σ[i]'hi) →
      cfgAt A C0 sched σ.length = applySched A C0 σ := by
  induction σ with
  | nil => intro C0 sched _; rfl
  | cons e rest ih =>
      intro C0 sched hEq
      have h0 : sched 0 = e := hEq 0 (by simp)
      rw [List.length_cons, cfgAt_shift, h0]
      exact ih (stepConfig A C0 e) (fun i => sched (i + 1)) fun i hi => by
        simpa using hEq (i + 1) (Nat.succ_lt_succ hi)

/-- Prefix an infinite schedule `τ` with a finite schedule `σ`. -/
def splice {n : ℕ} {OId : Type} {OOut : OId → Type}
    (σ : List (StepEvent n OId OOut)) (τ : ℕ → StepEvent n OId OOut) (m : ℕ) :
    StepEvent n OId OOut :=
  if h : m < σ.length then σ[m]'h else τ (m - σ.length)

/-- At time `σ.length`, the spliced execution reaches `applySched A C0 σ`. -/
theorem cfgAt_splice_len (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C0 : CARWConfig n RId RVal OId OIn OOut State Out)
    (σ : List (StepEvent n OId OOut)) (τ : ℕ → StepEvent n OId OOut) :
    cfgAt A C0 (splice σ τ) σ.length = applySched A C0 σ :=
  cfgAt_eq_applySched A σ C0 (splice σ τ) fun i hi => by simp [splice, hi]

/-- Past the prefix `σ`, the spliced execution tracks `τ` starting from `applySched A C0 σ`. -/
theorem cfgAt_splice_add (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C0 : CARWConfig n RId RVal OId OIn OOut State Out)
    (σ : List (StepEvent n OId OOut)) (τ : ℕ → StepEvent n OId OOut) (m : ℕ) :
    cfgAt A C0 (splice σ τ) (σ.length + m) = cfgAt A (applySched A C0 σ) τ m := by
  rw [cfgAt_add, cfgAt_splice_len]
  have hTail : (fun i => splice σ τ (σ.length + i)) = τ := by funext i; simp [splice]
  rw [hTail]

/-- Write-once decisions persist across any single step. -/
theorem stepConfig_decided_mono (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out) (e : StepEvent n OId OOut)
    {p : Fin n} {v : Out} (h : C.decided p = some v) :
    (stepConfig A C e).decided p = some v := by
  by_cases hact : e.actor = p
  · cases e with
    | procStep a =>
        dsimp only [StepEvent.actor] at hact; subst hact
        by_cases hr : ∃ s, C.proc a = .running s
        · obtain ⟨s, hs⟩ := hr
          rw [stepConfig_procStep_running A C hs]
          generalize A.step a s = act
          cases act with
          | decide out next => simp [execAction, h]
          | invokeOracle oid arg cont => dsimp only [execAction]; split_ifs <;> exact h
          | _ => exact h
        · simp only [not_exists] at hr
          rw [stepConfig_procStep_of_not_running A C hr]; exact h
    | oracleStep oid a out =>
        by_cases hw : ∃ arg k, C.proc a = .waiting oid arg k
        · obtain ⟨arg, k, hk⟩ := hw
          rw [stepConfig_oracleStep_waiting A C hk]; exact h
        · simp only [not_exists] at hw
          rw [stepConfig_oracleStep_of_not_waiting A C out hw]; exact h
  · rw [(stepConfig_local_of_ne A C e hact).1]; exact h

/-- Write-once decisions persist across any finite schedule. -/
theorem applySched_decided_mono (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out) (σ : List (StepEvent n OId OOut))
    {p : Fin n} {v : Out} (h : C.decided p = some v) :
    (applySched A C σ).decided p = some v := by
  induction σ generalizing C with
  | nil => exact h
  | cons e rest ih => exact ih (stepConfig A C e) (stepConfig_decided_mono A C e h)

/-- Write-once decisions persist forward in time along any infinite schedule. -/
theorem cfgAt_decided_mono (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C0 : CARWConfig n RId RVal OId OIn OOut State Out) (sched : ℕ → StepEvent n OId OOut)
    {p : Fin n} {v : Out} {m1 m2 : ℕ} (hle : m1 ≤ m2)
    (h : (cfgAt A C0 sched m1).decided p = some v) :
    (cfgAt A C0 sched m2).decided p = some v := by
  induction m2 with
  | zero => rw [show m1 = 0 by omega] at h; exact h
  | succ m2 ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact h
      · exact stepConfig_decided_mono A _ (sched m2) (ih (by omega))

/-- Take the first `m` events of an infinite schedule as a finite list. -/
def takeSched {n : ℕ} {OId : Type} {OOut : OId → Type}
    (sched : ℕ → StepEvent n OId OOut) : ℕ → List (StepEvent n OId OOut)
  | 0 => []
  | m + 1 => takeSched sched m ++ [sched m]

/-- Applying `takeSched sched m` yields `cfgAt A C0 sched m`. -/
theorem applySched_takeSched (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C0 : CARWConfig n RId RVal OId OIn OOut State Out) (sched : ℕ → StepEvent n OId OOut) :
    ∀ m, applySched A C0 (takeSched sched m) = cfgAt A C0 sched m
  | 0 => rfl
  | m + 1 => by simp only [takeSched, applySched_append, applySched_takeSched A C0 sched m]; rfl

/-- Every event in `takeSched sched m` is `sched j` for some `j < m`. -/
theorem mem_takeSched {n : ℕ} {OId : Type} {OOut : OId → Type}
    (sched : ℕ → StepEvent n OId OOut) {e : StepEvent n OId OOut} :
    ∀ {m}, e ∈ takeSched sched m → ∃ j < m, sched j = e
  | 0, h => by cases h
  | m + 1, h => by
      simp only [takeSched, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · obtain ⟨j, hj, he⟩ := mem_takeSched sched h; exact ⟨j, by omega, he⟩
      · exact ⟨m, by omega, rfl⟩

/-- If a predicate `P` holds at configuration `C` and fails after applying `σ`, then some single
step along `σ` flips `P` from true to false. -/
theorem exists_flip_step (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (P : CARWConfig n RId RVal OId OIn OOut State Out → Prop)
    (C : CARWConfig n RId RVal OId OIn OOut State Out) (σ : List (StepEvent n OId OOut))
    (h0 : P C) (h1 : ¬ P (applySched A C σ)) :
    ∃ τ e, P (applySched A C τ) ∧ ¬ P (stepConfig A (applySched A C τ) e) := by
  induction σ generalizing C with
  | nil => exact absurd h0 h1
  | cons e rest ih =>
      by_cases hP : P (stepConfig A C e)
      · obtain ⟨τ, e', hT0, hT1⟩ := ih (stepConfig A C e) hP h1; exact ⟨e :: τ, e', hT0, hT1⟩
      · exact ⟨[], e, h0, hP⟩

end SchedTools

section Subsequence

/-- Number of indices `j < m` satisfying `P j`. -/
def countBefore (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => countBefore P m + if P m then 1 else 0

/-- `countBefore` is bounded by `m`. -/
theorem countBefore_le (P : ℕ → Bool) : ∀ m, countBefore P m ≤ m
  | 0 => le_rfl
  | m + 1 => by have := countBefore_le P m; simp only [countBefore]; split_ifs <;> omega

/-- `countBefore` is monotone in `m`. -/
theorem countBefore_mono (P : ℕ → Bool) {m1 m2 : ℕ} (h : m1 ≤ m2) :
    countBefore P m1 ≤ countBefore P m2 := by
  induction m2 with
  | zero => rw [show m1 = 0 by omega]
  | succ m2 ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · exact le_rfl
      · have := ih (by omega); simp only [countBefore]; omega

/-- If `P` is false on `[m1, m2)`, then `countBefore P m2 = countBefore P m1`. -/
theorem countBefore_eq_of_false (P : ℕ → Bool) {m1 m2 : ℕ} (h : m1 ≤ m2)
    (hf : ∀ j, m1 ≤ j → j < m2 → P j = false) :
    countBefore P m2 = countBefore P m1 := by
  induction m2 with
  | zero => rw [show m1 = 0 by omega]
  | succ m2 ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · rfl
      · have h1 := ih (by omega) fun j hj1 hj2 => hf j hj1 (by omega)
        simp only [countBefore, hf m2 (by omega) (by omega), Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero]
        exact h1

/-- If `P` holds infinitely often, every count `k : ℕ` is attained at a unique index where `P` is
true. -/
theorem exists_with_count (P : ℕ → Bool) (hInf : ∀ k, ∃ m ≥ k, P m = true) :
    ∀ k, ∃ m, P m = true ∧ countBefore P m = k := by
  classical
  intro k
  induction k with
  | zero =>
      have hex : ∃ m, P m = true := by obtain ⟨m, -, hm⟩ := hInf 0; exact ⟨m, hm⟩
      refine ⟨Nat.find hex, Nat.find_spec hex, countBefore_eq_of_false P (Nat.zero_le _) fun j _ hj => ?_⟩
      cases hPj : P j with
      | false => rfl
      | true => exact absurd hPj (Nat.find_min hex hj)
  | succ k ih =>
      obtain ⟨m, hPm, hcm⟩ := ih
      have hex : ∃ j, m + 1 ≤ j ∧ P j = true := hInf (m + 1)
      have hm' := Nat.find_spec hex
      refine ⟨Nat.find hex, hm'.2, ?_⟩
      rw [countBefore_eq_of_false P hm'.1 fun j hj1 hj2 => ?_, show countBefore P (m + 1) = k + 1 by
        simp [countBefore, hPm, hcm]]
      cases hPj : P j with
      | false => rfl
      | true => exact absurd ⟨hj1, hPj⟩ (Nat.find_min hex hj2)

/-- The `k`-th index where `P` is true (0-indexed), given that `P` holds infinitely often. -/
noncomputable def nthTrue (P : ℕ → Bool) (hInf : ∀ k, ∃ m ≥ k, P m = true) (k : ℕ) : ℕ :=
  open Classical in Nat.find (exists_with_count P hInf k)

/-- `P` is true at `nthTrue P hInf k`. -/
theorem nthTrue_true (P : ℕ → Bool) (hInf : ∀ k, ∃ m ≥ k, P m = true) (k : ℕ) :
    P (nthTrue P hInf k) = true := by
  classical
  exact (Nat.find_spec (exists_with_count P hInf k)).1

/-- The count of `P`-indices strictly before `nthTrue P hInf k` is `k`. -/
theorem countBefore_nthTrue (P : ℕ → Bool) (hInf : ∀ k, ∃ m ≥ k, P m = true) (k : ℕ) :
    countBefore P (nthTrue P hInf k) = k := by
  classical
  exact (Nat.find_spec (exists_with_count P hInf k)).2

/-- Any index `m` where `P m = true` is uniquely recovered from its `countBefore`. -/
theorem nthTrue_countBefore (P : ℕ → Bool) (hInf : ∀ k, ∃ m ≥ k, P m = true)
    {m : ℕ} (hPm : P m = true) :
    nthTrue P hInf (countBefore P m) = m := by
  have hP2 := nthTrue_true P hInf (countBefore P m)
  have hc2 := countBefore_nthTrue P hInf (countBefore P m)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := countBefore_mono P (show nthTrue P hInf (countBefore P m) + 1 ≤ m by omega)
    simp only [countBefore, hP2, ↓reduceIte, hc2] at h1; omega
  · have h1 := countBefore_mono P (show m + 1 ≤ nthTrue P hInf (countBefore P m) by omega)
    simp only [countBefore, hPm, ↓reduceIte, hc2] at h1; omega

/-- `k ≤ nthTrue P hInf k`. -/
theorem le_nthTrue (P : ℕ → Bool) (hInf : ∀ k, ∃ m ≥ k, P m = true) (k : ℕ) :
    k ≤ nthTrue P hInf k := by
  have h1 := countBefore_le P (nthTrue P hInf k); rw [countBefore_nthTrue] at h1; exact h1

end Subsequence

/-! ## Section 2: Loui–Abu-Amara (1987) 1-Resilient SWMR Consensus Impossibility -/

section LAA87

variable {n : ℕ} {RId RVal State V : Type} [DecidableEq RId]

/-- Pure-SWMR configurations (`OId = Empty`). -/
abbrev SWMRConfig (n : ℕ) (RId RVal State Out : Type) : Type :=
  CARWConfig n RId RVal Empty Empty.elim Empty.elim State Out

/-- Pure-SWMR algorithms (`OId = Empty`). -/
abbrev SWMRAlgo (n : ℕ) (RId RVal State In Out : Type) : Type :=
  CARWAlgo n RId RVal Empty Empty.elim Empty.elim State In Out

/-- Every pure-SWMR event is a `procStep`. -/
theorem swmr_event_eq_procStep (e : StepEvent n Empty Empty.elim) :
    e = .procStep e.actor := by
  cases e with
  | procStep p => rfl
  | oracleStep oid _ _ => exact oid.elim

/-- Every pure-SWMR step is valid under `emptyOracleSpec`. -/
theorem swmr_validInfRun {In Out : Type} (A : SWMRAlgo n RId RVal State In Out)
    (C0 : SWMRConfig n RId RVal State Out) (sched : ℕ → StepEvent n Empty Empty.elim) :
    ValidInfRun A (emptyOracleSpec n) C0 sched := fun m => by
  rw [swmr_event_eq_procStep (sched m)]; trivial

/-- Prepending a finite schedule preserves `FairOn` in pure SWMR executions. -/
theorem swmr_fairOn_splice (A : SWMRAlgo n RId RVal State V V)
    (C0 : SWMRConfig n RId RVal State V) (correct : Finset (Fin n))
    (σ : List (StepEvent n Empty Empty.elim)) (τ : ℕ → StepEvent n Empty Empty.elim)
    (hF : FairOn A (emptyOracleSpec n) (applySched A C0 σ) correct τ) :
    FairOn A (emptyOracleSpec n) C0 correct (splice σ τ) := by
  refine ⟨fun p hp k => ?_, fun p _ k => ?_, fun q hq => ?_⟩
  · obtain ⟨m, hm, hsm⟩ := hF.1 p hp k
    exact ⟨σ.length + m, by omega, by simp [splice, hsm]⟩
  · refine ⟨k, le_rfl, ?_⟩
    cases (cfgAt A C0 (splice σ τ) k).proc p with
    | running _ => trivial
    | halted => trivial
    | waiting oid _ _ => exact oid.elim
  · obtain ⟨K, hK⟩ := hF.2.2 q hq
    refine ⟨σ.length + K, fun m hm => ?_⟩
    have hge : ¬ m < σ.length := by omega
    simp only [splice, hge, ↓reduceDIte]
    exact hK (m - σ.length) (by omega)

/-- Two pure-SWMR configurations are indistinguishable to every process other than `x`:
identical shared memory, and identical local state and decision for every `q ≠ x`. -/
def AgreeExcept (x : Fin n) (C1 C2 : SWMRConfig n RId RVal State V) : Prop :=
  C1.mem = C2.mem ∧
    (∀ q, q ≠ x → C1.proc q = C2.proc q) ∧
    (∀ q, q ≠ x → C1.decided q = C2.decided q)

omit [DecidableEq RId] in
/-- `AgreeExcept x` is reflexive. -/
theorem agreeExcept_refl (x : Fin n) (C : SWMRConfig n RId RVal State V) :
    AgreeExcept x C C :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A step by an actor `≠ x` preserves `AgreeExcept x`. -/
theorem agreeExcept_step (A : SWMRAlgo n RId RVal State V V) {x : Fin n}
    {C1 C2 : SWMRConfig n RId RVal State V} (h : AgreeExcept x C1 C2)
    (e : StepEvent n Empty Empty.elim) (hne : e.actor ≠ x) :
    AgreeExcept x (stepConfig A C1 e) (stepConfig A C2 e) := by
  obtain ⟨hmem, hproc, hdec⟩ := h
  cases e with
  | oracleStep oid _ _ => exact oid.elim
  | procStep p =>
      dsimp only [StepEvent.actor] at hne
      have hp : C1.proc p = C2.proc p := hproc p hne
      cases hs1 : C1.proc p with
      | waiting oid _ _ => exact oid.elim
      | halted =>
          have hs2 : C2.proc p = .halted := hp ▸ hs1
          rw [stepConfig_procStep_of_not_running A C1 (fun s h => by rw [hs1] at h; cases h),
            stepConfig_procStep_of_not_running A C2 (fun s h => by rw [hs2] at h; cases h)]
          exact ⟨hmem, hproc, hdec⟩
      | running s =>
          have hs2 : C2.proc p = .running s := hp ▸ hs1
          rw [stepConfig_procStep_running A C1 hs1, stepConfig_procStep_running A C2 hs2]
          generalize A.step p s = act
          cases act with
          | invokeOracle oid _ _ => exact oid.elim
          | readSWMR r target cont =>
              refine ⟨hmem, fun q hq => ?_, hdec⟩
              by_cases hqp : q = p <;> simp [execAction, hqp, hmem, hproc q hq]
          | writeSWMR r val next =>
              refine ⟨by funext r' q'; simp [execAction, hmem], fun q hq => ?_, hdec⟩
              by_cases hqp : q = p <;> simp [execAction, hqp, hproc q hq]
          | decide out next =>
              refine ⟨hmem, fun q hq => ?_, fun q hq => ?_⟩
              · by_cases hqp : q = p <;> simp [execAction, hqp, hproc q hq]
              · by_cases hqp : q = p
                · subst hqp; simp [execAction, hdec q hne]
                · simp [execAction, hqp, hdec q hq]
          | localStep next =>
              refine ⟨hmem, fun q hq => ?_, hdec⟩
              by_cases hqp : q = p <;> simp [execAction, hqp, hproc q hq]
          | done =>
              refine ⟨hmem, fun q hq => ?_, hdec⟩
              by_cases hqp : q = p <;> simp [execAction, hqp, hproc q hq]

/-- Any `x`-free finite schedule preserves `AgreeExcept x`. -/
theorem agreeExcept_applySched (A : SWMRAlgo n RId RVal State V V) {x : Fin n}
    {C1 C2 : SWMRConfig n RId RVal State V} (h : AgreeExcept x C1 C2)
    (σ : List (StepEvent n Empty Empty.elim)) (hno : ∀ e ∈ σ, e.actor ≠ x) :
    AgreeExcept x (applySched A C1 σ) (applySched A C2 σ) := by
  induction σ generalizing C1 C2 with
  | nil => exact h
  | cons e rest ih =>
      exact ih (agreeExcept_step A h e (hno e (List.mem_cons_self ..)))
        fun e' he' => hno e' (List.mem_cons_of_mem _ he')

/-- **SWMR Diamond Lemma:** For any configuration `C` and any two distinct processes `p ≠ q`,
executing `p` then `q` versus `q` then `p` yields two configurations that either coincide or differ
solely in the local state of one of `{p, q}` (`AgreeExcept p` or `AgreeExcept q`). Because SWMR
writes target disjoint registers `(rp, p) ≠ (rq, q)`, two writes always commute. -/
theorem swmr_diamond_agreeExcept (A : SWMRAlgo n RId RVal State V V)
    (C : SWMRConfig n RId RVal State V) {p q : Fin n} (hpq : p ≠ q) :
    ∃ x : Fin n, AgreeExcept x
      (stepConfig A (stepConfig A C (.procStep p)) (.procStep q))
      (stepConfig A (stepConfig A C (.procStep q)) (.procStep p)) := by
  have hqp : q ≠ p := hpq.symm
  cases hp : C.proc p with
  | waiting oid _ _ => exact oid.elim
  | halted =>
      have hp1 : stepConfig A C (.procStep p) = C :=
        stepConfig_procStep_of_not_running A C (fun s h => by rw [hp] at h; cases h)
      have hp2 : (stepConfig A C (.procStep q)).proc p = .halted := by
        rw [stepConfig_proc_of_ne A C (.procStep q) hqp, hp]
      have hp3 : stepConfig A (stepConfig A C (.procStep q)) (.procStep p) =
          stepConfig A C (.procStep q) :=
        stepConfig_procStep_of_not_running A (stepConfig A C (.procStep q))
          (fun s h => by rw [hp2] at h; cases h)
      rw [hp1, hp3]; exact ⟨p, agreeExcept_refl p _⟩
  | running sp =>
      cases hq : C.proc q with
      | waiting oid _ _ => exact oid.elim
      | halted =>
          have hq1 : stepConfig A C (.procStep q) = C :=
            stepConfig_procStep_of_not_running A C (fun s h => by rw [hq] at h; cases h)
          have hq2 : (stepConfig A C (.procStep p)).proc q = .halted := by
            rw [stepConfig_proc_of_ne A C (.procStep p) hpq, hq]
          have hq3 : stepConfig A (stepConfig A C (.procStep p)) (.procStep q) =
              stepConfig A C (.procStep p) :=
            stepConfig_procStep_of_not_running A (stepConfig A C (.procStep p))
              (fun s h => by rw [hq2] at h; cases h)
          rw [hq1, hq3]; exact ⟨p, agreeExcept_refl p _⟩
      | running sq =>
          have hqp_run : (stepConfig A C (.procStep p)).proc q = .running sq := by
            rw [stepConfig_proc_of_ne A C (.procStep p) hpq, hq]
          have hpq_run : (stepConfig A C (.procStep q)).proc p = .running sp := by
            rw [stepConfig_proc_of_ne A C (.procStep q) hqp, hp]
          rw [stepConfig_procStep_running A _ hqp_run, stepConfig_procStep_running A C hp,
            stepConfig_procStep_running A _ hpq_run, stepConfig_procStep_running A C hq]
          generalize A.step p sp = actp
          generalize A.step q sq = actq
          cases actp with
          | invokeOracle oid _ _ => exact oid.elim
          | writeSWMR rp valp nextp =>
              cases actq with
              | invokeOracle oid _ _ => exact oid.elim
              | readSWMR rq targetq contq =>
                  refine ⟨q, by funext r' a'; simp [execAction], fun r hr => ?_, fun _ _ => rfl⟩
                  by_cases hrp : r = p <;> simp [execAction, hr, hrp, hpq]
              | writeSWMR rq valq nextq =>
                  refine ⟨p, ?_, fun r hr => ?_, fun _ _ => rfl⟩
                  · funext r' a'
                    simp only [execAction]
                    by_cases haq : a' = q
                    · subst haq; simp [hqp]
                    · by_cases hap : a' = p
                      · subst hap; simp [hpq]
                      · simp [haq, hap]
                  · by_cases hrq : r = q <;> simp [execAction, hr, hrq, hqp]
              | _ =>
                  refine ⟨p, by funext r' a'; simp [execAction], fun r hr => ?_, fun r hr => ?_⟩ <;>
                    (by_cases hrq : r = q <;> simp [execAction, hr, hrq, hqp])
          | _ =>
              cases actq with
              | invokeOracle oid _ _ => exact oid.elim
              | _ =>
                  refine ⟨p, by funext r' a'; simp [execAction], fun r hr => ?_, fun r hr => ?_⟩ <;>
                    (by_cases hrq : r = q <;> simp [execAction, hr, hrq, hqp])

/-- Reachability from a binary `{v0, v1}` initial configuration. -/
def ReachableBin (A : SWMRAlgo n RId RVal State V V) (v0 v1 : V)
    (C : SWMRConfig n RId RVal State V) : Prop :=
  ∃ (inp : Fin n → V) (σ : List (StepEvent n Empty Empty.elim)),
    (∀ p, inp p = v0 ∨ inp p = v1) ∧ C = applySched A (initCARWConfig A inp) σ

/-- Extending a reachable configuration by any finite schedule stays reachable. -/
theorem reachableBin_applySched {A : SWMRAlgo n RId RVal State V V} {v0 v1 : V}
    {C : SWMRConfig n RId RVal State V} (h : ReachableBin A v0 v1 C)
    (τ : List (StepEvent n Empty Empty.elim)) :
    ReachableBin A v0 v1 (applySched A C τ) := by
  obtain ⟨inp, σ, hbin, rfl⟩ := h
  exact ⟨inp, σ ++ τ, hbin, (applySched_append A _ σ τ).symm⟩

/-- Configuration `C` can reach a decision `v` along some finite schedule. -/
def CanReachDec (A : SWMRAlgo n RId RVal State V V)
    (C : SWMRConfig n RId RVal State V) (v : V) : Prop :=
  ∃ (σ : List (StepEvent n Empty Empty.elim)) (p : Fin n),
    (applySched A C σ).decided p = some v

/-- Bivalent configuration: both `v0` and `v1` are reachable decisions. -/
def Bivalent (A : SWMRAlgo n RId RVal State V V) (v0 v1 : V)
    (C : SWMRConfig n RId RVal State V) : Prop :=
  CanReachDec A C v0 ∧ CanReachDec A C v1

/-- Univalent configuration with value `v`: `v` is reachable and every reachable decision equals
`v`. -/
def Univalent (A : SWMRAlgo n RId RVal State V V) (C : SWMRConfig n RId RVal State V) (v : V) :
    Prop :=
  CanReachDec A C v ∧ ∀ w, CanReachDec A C w → w = v

/-- Reachability of a decision pulls back across a finite schedule. -/
theorem canReachDec_of_applySched {A : SWMRAlgo n RId RVal State V V}
    {C : SWMRConfig n RId RVal State V} {σ : List (StepEvent n Empty Empty.elim)} {v : V}
    (h : CanReachDec A (applySched A C σ) v) : CanReachDec A C v := by
  obtain ⟨τ, p, hp⟩ := h
  exact ⟨σ ++ τ, p, by rw [applySched_append]; exact hp⟩

/-- Decisions in any reachable configuration of a 1-resilient consensus algorithm lie in `{v0, v1}`
and agree with each other. -/
theorem reachableBin_safety {A : SWMRAlgo n RId RVal State V V} {v0 v1 : V}
    (hn : 2 ≤ n) (hCons : SolvesConsensus A (emptyOracleSpec n) 1)
    {C : SWMRConfig n RId RVal State V} (hR : ReachableBin A v0 v1 C) :
    (∀ p v, C.decided p = some v → v = v0 ∨ v = v1) ∧
    (∀ p q u w, C.decided p = some u → C.decided q = some w → u = w) := by
  obtain ⟨inp, σ, hbin, rfl⟩ := hR
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.card_pos.mp (by simp; omega)
  obtain ⟨τ, -, hF, -⟩ := exists_fair_run_from A (emptyOracleSpec n)
    (fun oid => oid.elim) (C0 := applySched A (initCARWConfig A inp) σ) hne
  have hS := (hCons inp Finset.univ (splice σ τ) (by simp)
    (swmr_validInfRun A _ _) (swmr_fairOn_splice A _ _ σ τ hF)).2 σ.length
  rw [cfgAt_splice_len] at hS
  refine ⟨fun p v hv => ?_, fun p q u w hu hw => ?_⟩
  · obtain ⟨j, hj⟩ := hS.1 p v hv; rw [← Option.some.inj hj]; exact hbin j
  · exact (consAgreement_iff_agreement_one _).mpr hS.2 p q u w hu hw

/-- From any reachable configuration `C` and any process `x`, some `x`-free finite schedule makes a
process `p ≠ x` decide a value in `{v0, v1}`. -/
theorem exists_solo_free_dec {A : SWMRAlgo n RId RVal State V V} {v0 v1 : V}
    (hn : 2 ≤ n) (hCons : SolvesConsensus A (emptyOracleSpec n) 1)
    {C : SWMRConfig n RId RVal State V} (hR : ReachableBin A v0 v1 C) (x : Fin n) :
    ∃ (σ : List (StepEvent n Empty Empty.elim)) (p : Fin n) (v : V),
      p ≠ x ∧ (∀ e ∈ σ, e.actor ≠ x) ∧ (applySched A C σ).decided p = some v ∧
      (v = v0 ∨ v = v1) := by
  obtain ⟨inp, σ0, hbin, rfl⟩ := hR
  let corr : Finset (Fin n) := Finset.univ.erase x
  have hcard : corr.card = n - 1 := by simp [corr, Finset.card_erase_of_mem (Finset.mem_univ x)]
  have hne : corr.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨τ, -, hF, hOnly⟩ := exists_fair_run_from A (emptyOracleSpec n)
    (fun oid => oid.elim) (C0 := applySched A (initCARWConfig A inp) σ0) hne
  obtain ⟨hT, -⟩ := hCons inp corr (splice σ0 τ) (by omega)
    (swmr_validInfRun A _ _) (swmr_fairOn_splice A _ _ σ0 τ hF)
  obtain ⟨p, hp⟩ := hne
  obtain ⟨m, v, hmv⟩ := hT p hp
  have hdec := cfgAt_decided_mono A _ (splice σ0 τ) (Nat.le_add_left m σ0.length) hmv
  rw [cfgAt_splice_add, ← applySched_takeSched] at hdec
  have hvbin := (reachableBin_safety hn hCons
    (reachableBin_applySched ⟨inp, σ0, hbin, rfl⟩ (takeSched τ m))).1 p v hdec
  refine ⟨takeSched τ m, p, v, Finset.ne_of_mem_erase hp, fun e he => ?_, hdec, hvbin⟩
  obtain ⟨j, -, rfl⟩ := mem_takeSched τ he
  intro hact
  exact (hOnly j).1 x (Finset.notMem_erase x _) (by rw [swmr_event_eq_procStep (τ j), hact])

/-- Every reachable non-bivalent configuration is univalent (`v0` or `v1`). -/
theorem univalent_of_not_bivalent {A : SWMRAlgo n RId RVal State V V} {v0 v1 : V}
    (hn : 2 ≤ n) (hCons : SolvesConsensus A (emptyOracleSpec n) 1)
    {C : SWMRConfig n RId RVal State V} (hR : ReachableBin A v0 v1 C)
    (hnb : ¬ Bivalent A v0 v1 C) :
    Univalent A C v0 ∨ Univalent A C v1 := by
  obtain ⟨σ, p, v, -, -, hdec, hv⟩ := exists_solo_free_dec hn hCons hR ⟨0, by omega⟩
  have hall : ∀ w, CanReachDec A C w → w = v0 ∨ w = v1 := fun w ⟨τ, q, hq⟩ =>
    (reachableBin_safety hn hCons (reachableBin_applySched hR τ)).1 q w hq
  rcases hv with rfl | rfl
  · left
    refine ⟨⟨σ, p, hdec⟩, fun w hw => ?_⟩
    rcases hall w hw with rfl | rfl
    · rfl
    · exact absurd ⟨⟨σ, p, hdec⟩, hw⟩ hnb
  · right
    refine ⟨⟨σ, p, hdec⟩, fun w hw => ?_⟩
    rcases hall w hw with rfl | rfl
    · exact absurd ⟨hw, ⟨σ, p, hdec⟩⟩ hnb
    · rfl

/-- Univalence is preserved forward along any step from a reachable configuration. -/
theorem univalent_of_step {A : SWMRAlgo n RId RVal State V V} {v0 v1 : V}
    (hn : 2 ≤ n) (hCons : SolvesConsensus A (emptyOracleSpec n) 1)
    {C : SWMRConfig n RId RVal State V} (hR : ReachableBin A v0 v1 C)
    (e : StepEvent n Empty Empty.elim) {v : V} (hU : Univalent A C v) :
    Univalent A (stepConfig A C e) v := by
  obtain ⟨σ, p, w, -, -, hdec, -⟩ :=
    exists_solo_free_dec hn hCons (reachableBin_applySched hR [e]) ⟨0, by omega⟩
  have hw : w = v := hU.2 w (canReachDec_of_applySched (σ := [e]) ⟨σ, p, hdec⟩)
  subst hw
  exact ⟨⟨σ, p, hdec⟩, fun u hu => hU.2 u (canReachDec_of_applySched (σ := [e]) hu)⟩

/-- No process has decided in a reachable bivalent configuration. -/
theorem bivalent_decided_none {A : SWMRAlgo n RId RVal State V V} {v0 v1 : V}
    (hn : 2 ≤ n) (hne : v0 ≠ v1) (hCons : SolvesConsensus A (emptyOracleSpec n) 1)
    {C : SWMRConfig n RId RVal State V} (hR : ReachableBin A v0 v1 C)
    (hB : Bivalent A v0 v1 C) (p : Fin n) : C.decided p = none := by
  cases hd : C.decided p with
  | none => rfl
  | some v =>
      have huniq : ∀ w, CanReachDec A C w → w = v := fun w ⟨σ, q, hq⟩ =>
        (reachableBin_safety hn hCons (reachableBin_applySched hR σ)).2 q p w v hq
          (applySched_decided_mono A C σ hd)
      exact absurd ((huniq v0 hB.1).trans (huniq v1 hB.2).symm) hne

/-- **Bivalent initial configuration:** Some binary `{v0, v1}` input assignment yields a bivalent
initial configuration. -/
theorem exists_bivalent_init {A : SWMRAlgo n RId RVal State V V} {v0 v1 : V}
    (hn : 2 ≤ n) (hne : v0 ≠ v1) (hCons : SolvesConsensus A (emptyOracleSpec n) 1) :
    ∃ inp : Fin n → V, (∀ p, inp p = v0 ∨ inp p = v1) ∧
      Bivalent A v0 v1 (initCARWConfig A inp) := by
  let inpOf : ℕ → Fin n → V := fun k i => if i.val < k then v1 else v0
  have hbin : ∀ k p, inpOf k p = v0 ∨ inpOf k p = v1 := fun k p => by
    dsimp only [inpOf]; split_ifs <;> simp
  have hneU : (Finset.univ : Finset (Fin n)).Nonempty := Finset.card_pos.mp (by simp; omega)
  have hAllV0 : ¬ CanReachDec A (initCARWConfig A (inpOf 0)) v1 := by
    rintro ⟨σ, p, hp⟩
    obtain ⟨τ, -, hF, -⟩ := exists_fair_run_from A (emptyOracleSpec n)
      (fun oid => oid.elim) (C0 := applySched A (initCARWConfig A (inpOf 0)) σ) hneU
    have hS := (hCons (inpOf 0) Finset.univ (splice σ τ) (by simp)
      (swmr_validInfRun A _ _) (swmr_fairOn_splice A _ _ σ τ hF)).2 σ.length
    rw [cfgAt_splice_len] at hS
    obtain ⟨j, hj⟩ := hS.1 p v1 hp
    simp only [inpOf, Nat.not_lt_zero, ↓reduceIte, Option.some.injEq] at hj
    exact hne hj
  have hReachV1 : CanReachDec A (initCARWConfig A (inpOf n)) v1 := by
    obtain ⟨σ, p, v, -, -, hdec, -⟩ :=
      exists_solo_free_dec hn hCons ⟨inpOf n, [], hbin n, rfl⟩ ⟨0, by omega⟩
    obtain ⟨τ, -, hF, -⟩ := exists_fair_run_from A (emptyOracleSpec n)
      (fun oid => oid.elim) (C0 := applySched A (initCARWConfig A (inpOf n)) σ) hneU
    have hS := (hCons (inpOf n) Finset.univ (splice σ τ) (by simp)
      (swmr_validInfRun A _ _) (swmr_fairOn_splice A _ _ σ τ hF)).2 σ.length
    rw [cfgAt_splice_len] at hS
    obtain ⟨j, hj⟩ := hS.1 p v hdec
    simp only [inpOf, j.isLt, ↓reduceIte, Option.some.injEq] at hj
    subst hj; exact ⟨σ, p, hdec⟩
  have hStep : ∃ k < n, ¬ CanReachDec A (initCARWConfig A (inpOf k)) v1 ∧
      CanReachDec A (initCARWConfig A (inpOf (k + 1))) v1 := by
    suffices ∀ m, m ≤ n → CanReachDec A (initCARWConfig A (inpOf m)) v1 →
        ∃ k < m, ¬ CanReachDec A (initCARWConfig A (inpOf k)) v1 ∧
          CanReachDec A (initCARWConfig A (inpOf (k + 1))) v1 from this n le_rfl hReachV1
    intro m
    induction m with
    | zero => intro _ h; exact absurd h hAllV0
    | succ m ih =>
        intro hm h1
        by_cases h0 : CanReachDec A (initCARWConfig A (inpOf m)) v1
        · obtain ⟨k, hkm, hk0, hk1⟩ := ih (by omega) h0; exact ⟨k, by omega, hk0, hk1⟩
        · exact ⟨m, by omega, h0, h1⟩
  obtain ⟨k, hkn, hk0, hk1⟩ := hStep
  let px : Fin n := ⟨k, hkn⟩
  obtain ⟨σ, p, v, hpx, hno, hdec, hvbin⟩ :=
    exists_solo_free_dec hn hCons ⟨inpOf k, [], hbin k, rfl⟩ px
  have hv0 : v = v0 := by
    rcases hvbin with rfl | rfl
    · rfl
    · exact absurd ⟨σ, p, hdec⟩ hk0
  subst hv0
  have hAgr0 : AgreeExcept px (initCARWConfig A (inpOf k)) (initCARWConfig A (inpOf (k + 1))) := by
    refine ⟨rfl, fun q hq => ?_, fun _ _ => rfl⟩
    have hqv : q.val ≠ k := fun h => hq (Fin.ext h)
    have heq : inpOf k q = inpOf (k + 1) q := by
      dsimp only [inpOf]
      by_cases hlt : q.val < k
      · have hlt1 : q.val < k + 1 := by omega
        simp [hlt, hlt1]
      · have hlt1 : ¬ q.val < k + 1 := by omega
        simp [hlt, hlt1]
    simp [initCARWConfig, heq]
  have hAgr := agreeExcept_applySched A hAgr0 σ hno
  exact ⟨inpOf (k + 1), hbin (k + 1), ⟨σ, p, by rw [← hAgr.2.2 p hpx]; exact hdec⟩, hk1⟩

/-- **Critical extension:** From any reachable bivalent configuration `C` and any process `p`,
there exists a finite schedule `σ` such that `applySched A C (σ ++ [.procStep p])` is still
bivalent. -/
theorem exists_bivalent_extension {A : SWMRAlgo n RId RVal State V V} {v0 v1 : V}
    (hn : 2 ≤ n) (hne : v0 ≠ v1) (hCons : SolvesConsensus A (emptyOracleSpec n) 1)
    {C : SWMRConfig n RId RVal State V} (hR : ReachableBin A v0 v1 C)
    (hB : Bivalent A v0 v1 C) (p : Fin n) :
    ∃ σ : List (StepEvent n Empty Empty.elim),
      Bivalent A v0 v1 (applySched A C (σ ++ [.procStep p])) := by
  by_contra hAll
  simp only [not_exists] at hAll
  have hUniv : ∀ τ, Univalent A (stepConfig A (applySched A C τ) (.procStep p)) v0 ∨
      Univalent A (stepConfig A (applySched A C τ) (.procStep p)) v1 := fun τ => by
    have hEq : applySched A C (τ ++ [.procStep p]) =
        stepConfig A (applySched A C τ) (.procStep p) := by rw [applySched_append]; rfl
    exact univalent_of_not_bivalent hn hCons
      (hEq ▸ reachableBin_applySched hR (τ ++ [.procStep p])) (hEq ▸ hAll τ)
  have hReachFlip : ∀ w, w = v0 ∨ w = v1 →
      ∃ σ, Univalent A (stepConfig A (applySched A C σ) (.procStep p)) w := by
    intro w hw
    have hCw : CanReachDec A C w := by rcases hw with rfl | rfl; exact hB.1; exact hB.2
    obtain ⟨σ, r, hr⟩ := hCw
    have hCan : CanReachDec A (stepConfig A (applySched A C σ) (.procStep p)) w :=
      ⟨[], r, stepConfig_decided_mono A _ _ hr⟩
    rcases hUniv σ with hU0 | hU1
    · have := hU0.2 w hCan; subst this; exact ⟨σ, hU0⟩
    · have := hU1.2 w hCan; subst this; exact ⟨σ, hU1⟩
  have hFlipOf : ∀ u w, u ≠ w → (u = v0 ∨ u = v1) → (w = v0 ∨ w = v1) →
      Univalent A (stepConfig A C (.procStep p)) u →
      ∃ (C' : SWMRConfig n RId RVal State V) (q : Fin n),
        ReachableBin A v0 v1 C' ∧ Univalent A (stepConfig A C' (.procStep p)) u ∧
        Univalent A (stepConfig A (stepConfig A C' (.procStep q)) (.procStep p)) w := by
    intro u w huw hu hw hUu
    obtain ⟨σw, hUσw⟩ := hReachFlip w hw
    obtain ⟨τ, e, hT0, hT1⟩ := exists_flip_step A
      (fun D => Univalent A (stepConfig A D (.procStep p)) u) C σw hUu
      (fun h => huw (h.2 w hUσw.1).symm)
    rw [swmr_event_eq_procStep e] at hT1
    have hUw : Univalent A (stepConfig A (stepConfig A (applySched A C τ) (.procStep e.actor))
        (.procStep p)) w := by
      rcases hUniv (τ ++ [.procStep e.actor]) with h0 | h1 <;> rw [applySched_append] at *
      · rcases hw with rfl | rfl
        · exact h0
        · rcases hu with rfl | rfl
          · exact absurd h0 hT1
          · exact absurd rfl huw
      · rcases hw with rfl | rfl
        · rcases hu with rfl | rfl
          · exact absurd rfl huw
          · exact absurd h1 hT1
        · exact h1
    exact ⟨applySched A C τ, e.actor, reachableBin_applySched hR τ, hT0, hUw⟩
  have hFlip : ∃ (C' : SWMRConfig n RId RVal State V) (q : Fin n) (u w : V),
      ReachableBin A v0 v1 C' ∧ u ≠ w ∧
      Univalent A (stepConfig A C' (.procStep p)) u ∧
      Univalent A (stepConfig A (stepConfig A C' (.procStep q)) (.procStep p)) w := by
    rcases hUniv [] with hU0 | hU1
    · obtain ⟨C', q, h1, h2, h3⟩ := hFlipOf v0 v1 hne (Or.inl rfl) (Or.inr rfl) hU0
      exact ⟨C', q, v0, v1, h1, hne, h2, h3⟩
    · obtain ⟨C', q, h1, h2, h3⟩ := hFlipOf v1 v0 hne.symm (Or.inr rfl) (Or.inl rfl) hU1
      exact ⟨C', q, v1, v0, h1, hne.symm, h2, h3⟩
  obtain ⟨C', q, u, w, hRC', huw, hUp, hUqp⟩ := hFlip
  have hpq : p ≠ q := by
    rintro rfl
    have hUp' := univalent_of_step hn hCons (reachableBin_applySched hRC' [.procStep p])
      (.procStep p) hUp
    exact huw (hUp'.2 w hUqp.1).symm
  have hUpq := univalent_of_step hn hCons (reachableBin_applySched hRC' [.procStep p])
    (.procStep q) hUp
  obtain ⟨x, hAgr⟩ := swmr_diamond_agreeExcept A C' hpq
  obtain ⟨σ, r, val, hrx, hno, hdec, -⟩ := exists_solo_free_dec hn hCons
    (reachableBin_applySched hRC' [.procStep p, .procStep q]) x
  have hval_u : val = u := hUpq.2 val ⟨σ, r, hdec⟩
  rw [hval_u] at hdec
  have hAgr' := agreeExcept_applySched A hAgr σ hno
  exact huw (hUqp.2 u ⟨σ, r, by rw [← hAgr'.2.2 r hrx]; exact hdec⟩)

/-- **Loui–Abu-Amara (1987) Impossibility:** No deterministic algorithm solves 1-resilient
consensus in pure asynchronous SWMR read/write memory (`OId = Empty`) for `n ≥ 2` processes and
two distinct input values `v0 ≠ v1`. -/
theorem no_swmr_consensus_ge2 {A : SWMRAlgo n RId RVal State V V} {v0 v1 : V}
    (hn : 2 ≤ n) (hne : v0 ≠ v1) :
    ¬ SolvesConsensus A (emptyOracleSpec n) 1 := by
  classical
  intro hCons
  obtain ⟨inp0, hbin0, hB0⟩ := exists_bivalent_init hn hne hCons
  let BivCfg := { C : SWMRConfig n RId RVal State V //
    ReachableBin A v0 v1 C ∧ Bivalent A v0 v1 C }
  let seq : ℕ → BivCfg := Nat.rec ⟨initCARWConfig A inp0, ⟨inp0, [], hbin0, rfl⟩, hB0⟩
    fun r prev =>
      let p : Fin n := ⟨r % n, Nat.mod_lt r (by omega)⟩
      let σ := Classical.choose (exists_bivalent_extension hn hne hCons prev.2.1 prev.2.2 p)
      ⟨applySched A prev.1 (σ ++ [.procStep p]), reachableBin_applySched prev.2.1 _,
        Classical.choose_spec (exists_bivalent_extension hn hne hCons prev.2.1 prev.2.2 p)⟩
  let seg : ℕ → List (StepEvent n Empty Empty.elim) := fun r =>
    let p : Fin n := ⟨r % n, Nat.mod_lt r (by omega)⟩
    Classical.choose (exists_bivalent_extension hn hne hCons (seq r).2.1 (seq r).2.2 p) ++
      [.procStep p]
  have hSegLen : ∀ r, 1 ≤ (seg r).length := fun r => by
    simp only [seg, List.length_append, List.length_singleton]; omega
  let off : ℕ → ℕ := Nat.rec 0 fun r acc => acc + (seg r).length
  have hOffSucc : ∀ r, off (r + 1) = off r + (seg r).length := fun _ => rfl
  have hOffGe : ∀ r, r ≤ off r := by
    intro r; induction r with
    | zero => exact le_rfl
    | succ r ih => have := hSegLen r; rw [hOffSucc]; omega
  have hOffMono : ∀ r1 r2, r1 ≤ r2 → off r1 ≤ off r2 := by
    intro r1 r2 h; induction r2 with
    | zero => rw [show r1 = 0 by omega]
    | succ r2 ih =>
        rcases Nat.eq_or_lt_of_le h with rfl | hlt
        · exact le_rfl
        · have := ih (by omega); rw [hOffSucc]; omega
  have hExBlock : ∀ m, ∃ r, m < off (r + 1) := fun m => ⟨m, by have := hOffGe (m + 1); omega⟩
  let blk : ℕ → ℕ := fun m => Nat.find (hExBlock m)
  have hBlkSpec : ∀ m, off (blk m) ≤ m ∧ m < off (blk m + 1) := fun m =>
    ⟨by cases hb : blk m with
        | zero => exact Nat.zero_le m
        | succ r =>
            have hmin : ¬ m < off (r + 1) :=
              Nat.find_min (hExBlock m) (show r < blk m by rw [hb]; omega)
            omega,
      Nat.find_spec (hExBlock m)⟩
  have hBlkEq : ∀ r j, j < (seg r).length → blk (off r + j) = r := by
    intro r j hj
    have hsp := hBlkSpec (off r + j)
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have := hOffMono (blk (off r + j) + 1) r (by omega); omega
    · have := hOffMono (r + 1) (blk (off r + j)) (by omega); rw [hOffSucc] at this; omega
  let sched : ℕ → StepEvent n Empty Empty.elim := fun m =>
    (seg (blk m))[m - off (blk m)]'(by have h1 := hBlkSpec m; rw [hOffSucc] at h1; omega)
  have hSchedAt : ∀ r j (hj : j < (seg r).length), sched (off r + j) = (seg r)[j]'hj := by
    have hget : ∀ (r1 r2 i1 i2 : ℕ) (h1 : i1 < (seg r1).length) (h2 : i2 < (seg r2).length),
        r1 = r2 → i1 = i2 → (seg r1)[i1]'h1 = (seg r2)[i2]'h2 := by
      rintro r1 _ i1 _ _ _ rfl rfl; rfl
    intro r j hj
    exact hget _ _ _ _ _ hj (hBlkEq r j hj) (by rw [hBlkEq r j hj]; omega)
  have hCfgOff : ∀ r, cfgAt A (initCARWConfig A inp0) sched (off r) = (seq r).1 := by
    intro r; induction r with
    | zero => rfl
    | succ r ih =>
        rw [hOffSucc, cfgAt_add, ih]
        exact cfgAt_eq_applySched A (seg r) (seq r).1 _ fun i hi => hSchedAt r i hi
  have hFair : FairOn A (emptyOracleSpec n) (initCARWConfig A inp0) Finset.univ sched := by
    refine ⟨fun p _ k => ?_, fun p _ k => ?_, fun q hq => absurd (Finset.mem_univ q) hq⟩
    · let r := k * n + p.val
      have hrk : k ≤ r := by
        have hkn : k ≤ k * n := Nat.le_mul_of_pos_right k (by omega)
        dsimp only [r]; omega
      let σ := Classical.choose (exists_bivalent_extension hn hne hCons (seq r).2.1 (seq r).2.2
        ⟨r % n, Nat.mod_lt r (by omega)⟩)
      have hpr : (⟨r % n, Nat.mod_lt r (by omega)⟩ : Fin n) = p := by
        apply Fin.ext; dsimp only [r]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt]
      have hj : σ.length < (seg r).length := by
        simp only [seg, σ, List.length_append, List.length_singleton]; omega
      refine ⟨off r + σ.length, le_trans hrk (le_trans (hOffGe r) (Nat.le_add_right _ _)), ?_⟩
      rw [hSchedAt r σ.length hj]; simp only [seg, σ]; simp [hpr]
    · refine ⟨k, le_rfl, ?_⟩
      cases (cfgAt A (initCARWConfig A inp0) sched k).proc p with
      | running _ => trivial
      | halted => trivial
      | waiting oid _ _ => exact oid.elim
  obtain ⟨hTerm, -⟩ := hCons inp0 Finset.univ sched (by simp) (swmr_validInfRun A _ _) hFair
  obtain ⟨m, v, hmv⟩ := hTerm ⟨0, by omega⟩ (Finset.mem_univ _)
  have hdec := cfgAt_decided_mono A _ sched (hOffGe m) hmv
  rw [hCfgOff m, bivalent_decided_none hn hne hCons (seq m).2.1 (seq m).2.2 ⟨0, by omega⟩] at hdec
  cases hdec

/-- **Loui–Abu-Amara (1987), 2-process wait-free specialization** (reused in Theorem 7):
no deterministic algorithm solves wait-free (`1`-resilient) 2-process consensus in pure SWMR
registers when two distinct input values exist. -/
theorem no_swmr_consensus_two {A : SWMRAlgo 2 RId RVal State V V} {v0 v1 : V} (hne : v0 ≠ v1) :
    ¬ SolvesConsensus A (emptyOracleSpec 2) 1 :=
  no_swmr_consensus_ge2 le_rfl hne

end LAA87

/-! ## Section 3: Theorem 3 — `k`-IS Is Impossible in Pure SWMR (`k < n - 1`) -/

section FirstPid

/-- Least process identifier in `viewPids S` strictly below `i`. -/
def firstPidAux {n : ℕ} {V : Type} [DecidableEq V] (S : Finset (Fin n × V)) : ℕ → Option (Fin n)
  | 0 => none
  | i + 1 =>
      match firstPidAux S i with
      | some j => some j
      | none =>
          if h : i < n then
            if (⟨i, h⟩ : Fin n) ∈ viewPids S then some ⟨i, h⟩ else none
          else none

/-- Least process identifier appearing in snapshot view `S`, or `none` if `S` is empty. -/
def firstPid {n : ℕ} {V : Type} [DecidableEq V] (S : Finset (Fin n × V)) : Option (Fin n) :=
  firstPidAux S n

/-- Any process id returned by `firstPidAux` lies in `viewPids S`. -/
theorem firstPidAux_mem {n : ℕ} {V : Type} [DecidableEq V] (S : Finset (Fin n × V)) :
    ∀ i j, firstPidAux S i = some j → j ∈ viewPids S
  | 0, _, h => by cases h
  | i + 1, j, h => by
      dsimp only [firstPidAux] at h
      cases h1 : firstPidAux S i with
      | some j0 => rw [h1] at h; rw [← Option.some.inj h]; exact firstPidAux_mem S i j0 h1
      | none =>
          rw [h1] at h; split_ifs at h with hi hmem; cases Option.some.inj h; exact hmem

/-- If `firstPidAux S i = none`, then no process with index `< i` lies in `viewPids S`. -/
theorem firstPidAux_eq_none {n : ℕ} {V : Type} [DecidableEq V] (S : Finset (Fin n × V)) :
    ∀ i, firstPidAux S i = none → ∀ j : Fin n, j.val < i → j ∉ viewPids S
  | 0, _, _, hj => by omega
  | i + 1, h, j, hj => by
      dsimp only [firstPidAux] at h
      cases h1 : firstPidAux S i with
      | some _ => rw [h1] at h; cases h
      | none =>
          rw [h1] at h
          by_cases hji : j.val = i
          · have hi : i < n := by rw [← hji]; exact j.isLt
            simp only [hi, ↓reduceDIte] at h
            rw [show j = ⟨i, hi⟩ from Fin.ext hji]
            intro hmem; simp [hmem] at h
          · exact firstPidAux_eq_none S i h1 j (by omega)

/-- A non-empty view has a defined `firstPid` belonging to `viewPids S`. -/
theorem firstPid_of_nonempty {n : ℕ} {V : Type} [DecidableEq V] {S : Finset (Fin n × V)}
    (hne : S.Nonempty) : ∃ j, firstPid S = some j ∧ j ∈ viewPids S := by
  cases h : firstPid S with
  | some j => exact ⟨j, rfl, firstPidAux_mem S n j h⟩
  | none =>
      obtain ⟨⟨j, v⟩, hjv⟩ := hne
      exact absurd (Finset.mem_image.mpr ⟨(j, v), hjv, rfl⟩) (firstPidAux_eq_none S n h j j.isLt)

end FirstPid

section Reduction

/-- Register identifiers for the interleaved `k`-IS + Algorithm 1 binary consensus reduction:
the base registers of `A`, a proposal array `PROP`, and a published-view array `VIEW`. -/
inductive RedRId (RId : Type) where
  -- Register `r` of the underlying `k`-IS implementation `A`.
  | base (r : RId)
  -- Binary consensus proposal register `PROP[i]`.
  | prop
  -- Published `k`-IS view register `VIEW[i]`.
  | view
  deriving DecidableEq

/-- Register values of the interleaved reduction. -/
inductive RedRVal (n : ℕ) (RVal V : Type) where
  -- Register value of `A`.
  | base (rv : RVal)
  -- Entry of `PROP[i]`.
  | prop (ob : Option Bool)
  -- Entry of `VIEW[i]`.
  | view (os : Option (Finset (Fin n × V)))

/-- Decode a base register value (falling back to `d` on unrelated tags). -/
def decBase {n : ℕ} {RVal V : Type} (d : RVal) : RedRVal n RVal V → RVal
  | .base rv => rv
  | _ => d

/-- Decode a `PROP` register value. -/
def decProp {n : ℕ} {RVal V : Type} : RedRVal n RVal V → Option Bool
  | .prop ob => ob
  | _ => none

/-- Decode a `VIEW` register value. -/
def decView {n : ℕ} {RVal V : Type} : RedRVal n RVal V → Option (Finset (Fin n × V))
  | .view os => os
  | _ => none

/-- Post-processing phase of Algorithm 1 (operating on views returned by `A`). -/
inductive PostPh (n : ℕ) (V : Type) where
  -- Waiting for `A` to return a view.
  | waitA
  -- About to publish `S` into `VIEW[p]`.
  | got (S : Finset (Fin n × V))
  -- Collecting `VIEW[0..n-1]`.
  | coll (idx : ℕ) (acc : Fin n → Option (Finset (Fin n × V)))
  -- About to read `PROP[j0]` for the least process id `j0` in the chosen minimum view.
  | readProp (j0 : Fin n)
  -- About to decide `b`.
  | dec (b : Bool)
  -- Already decided (remains idle in post-steps while continuing to advance `A`).
  | fin

/-- Local state of the interleaved reduction: initially writing the binary proposal to `PROP[p]`,
then strictly alternating one step of `A` (`turnA = true`) with one post-processing step
(`turnA = false`). -/
inductive RedState (n : ℕ) (State V : Type) where
  -- First step: publish binary input `b` in `PROP[p]`.
  | init (b : Bool)
  -- Interleaved execution of `A` (`aSt`, `aDec`) and post-processing (`post`).
  | run (aSt : Option State) (aDec : Option (Finset (Fin n × V))) (post : PostPh n V) (turnA : Bool)

/-- Next post-processing phase after a completed collect of `VIEW[0..n-1]`: if at least `n - 1`
entries are present and the smallest collected view has a least process id `j0`, proceed to
`.readProp j0`; otherwise restart the collect. -/
def collNext (n : ℕ) {V : Type} [DecidableEq V] (acc : Fin n → Option (Finset (Fin n × V))) :
    PostPh n V :=
  if n - 1 ≤ collCount acc then
    match bestUpTo acc n with
    | some w => match firstPid w with
      | some j0 => .readProp j0
      | none => .coll 0 fun _ => none
    | none => .coll 0 fun _ => none
  else .coll 0 fun _ => none

/-- One local step of `redAlgo` (defined separately so rewriting `(redAlgo A v0).step` never
unfolds `redAlgo` inside `cfgAt`). -/
def redStep {n : ℕ} {RId RVal State V : Type} [DecidableEq V]
    (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V) (p : Fin n) :
    RedState n State V →
      Action n (RedRId RId) (RedRVal n RVal V) Empty Empty.elim Empty.elim
        (RedState n State V) Bool
  | .init b => .writeSWMR .prop (.prop (some b)) (.run (some (A.init p v0)) none .waitA true)
  | .run aSt aDec post true =>
      match aSt with
      | none => .localStep (.run none aDec post false)
      | some s =>
          match A.step p s with
          | .readSWMR r target cont =>
              .readSWMR (.base r) target fun rv =>
                .run (some (cont (decBase (A.initMem r target) rv))) aDec post false
          | .writeSWMR r val next =>
              .writeSWMR (.base r) (.base val) (.run (some next) aDec post false)
          | .invokeOracle oid _ _ => oid.elim
          | .decide out next => .localStep (.run (some next) (writeOnce aDec out) post false)
          | .localStep next => .localStep (.run (some next) aDec post false)
          | .done => .localStep (.run none aDec post false)
  | .run aSt aDec post false =>
      match post with
      | .waitA =>
          match aDec with
          | none => .localStep (.run aSt aDec .waitA true)
          | some S => .localStep (.run aSt aDec (.got S) true)
      | .got S =>
          .writeSWMR .view (.view (some S)) (.run aSt aDec (.coll 0 fun _ => none) true)
      | .coll idx acc =>
          if h : idx < n then
            .readSWMR .view ⟨idx, h⟩ fun rv =>
              .run aSt aDec (.coll (idx + 1) (Function.update acc ⟨idx, h⟩ (decView rv))) true
          else .localStep (.run aSt aDec (collNext n acc) true)
      | .readProp j0 =>
          .readSWMR .prop j0 fun rv =>
            .run aSt aDec (.dec ((decProp rv).getD false)) true
      | .dec b => .decide b (.run aSt aDec .fin true)
      | .fin => .localStep (.run aSt aDec .fin true)

/-- **Interleaved `k`-IS + Algorithm 1 binary consensus reduction (`Theorem 3`):**
each process writes its binary input to `PROP[p]`, then alternates steps of the pure-SWMR `k`-IS
implementation `A` (called with constant input `v0`) with Algorithm 1's view-collection and
minimum-view decision steps. -/
def redAlgo {n : ℕ} {RId RVal State V : Type} [DecidableEq V]
    (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V) :
    SWMRAlgo n (RedRId RId) (RedRVal n RVal V) (RedState n State V) Bool Bool where
  initMem r q := match r with
    | .base rb => .base (A.initMem rb q)
    | .prop => .prop none
    | .view => .view none
  init _ b := .init b
  step := redStep A v0

/-- `(redAlgo A v0).step` unfolds to `redStep A v0` without exposing `redAlgo` inside `cfgAt`. -/
theorem redAlgo_step_eq {n : ℕ} {RId RVal State V : Type} [DecidableEq V]
    (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V) (p : Fin n)
    (st : RedState n State V) : (redAlgo A v0).step p st = redStep A v0 p st := rfl

/-- Configurations of `redAlgo`. -/
abbrev RedConfig (n : ℕ) (RId RVal State V : Type) : Type :=
  SWMRConfig n (RedRId RId) (RedRVal n RVal V) (RedState n State V) Bool

section RedProof

variable {n k : ℕ} {RId RVal State V : Type} [DecidableEq RId] [DecidableEq V]

/-- Project a composite configuration onto the underlying configuration of `A`. -/
def projA (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V)
    (C : RedConfig n RId RVal State V) : SWMRConfig n RId RVal State (Finset (Fin n × V)) where
  mem r q := decBase (A.initMem r q) (C.mem (.base r) q)
  proc q := match C.proc q with
    | .running (.run (some s) _ _ _) => .running s
    | .running (.run none _ _ _) => .halted
    | _ => .running (A.init q v0)
  decided q := match C.proc q with
    | .running (.run _ aDec _ _) => aDec
    | _ => none
  oracle oid := oid.elim

/-- Predicate identifying steps in a composite execution that execute an `A`-step (`turnA = true`). -/
def isAStep (C : RedConfig n RId RVal State V) (e : StepEvent n Empty Empty.elim) : Bool :=
  match C.proc e.actor with
  | .running (.run _ _ _ true) => true
  | _ => false

/-- Compact per-phase register/decision invariant for post-processing of `redAlgo`. -/
def PostLocalOk (aDec : Option (Finset (Fin n × V))) (post : PostPh n V)
    (mv : RedRVal n RVal V) (dec : Option Bool) : Prop :=
  match post with
  | .waitA => mv = .view none
  | .got S => aDec = some S ∧ mv = .view none
  | .coll _ _ => ∃ S, mv = .view (some S) ∧ aDec = some S
  | .readProp _ => ∃ S, mv = .view (some S) ∧ aDec = some S
  | .dec _ => ∃ S, mv = .view (some S) ∧ aDec = some S
  | .fin => (∃ S, mv = .view (some S) ∧ aDec = some S) ∧ dec.isSome

/-- Structural invariant on composite configurations of `redAlgo`. -/
def RedBaseInv (inp : Fin n → Bool) (C : RedConfig n RId RVal State V) : Prop :=
  ∀ p, (C.proc p = .running (.init (inp p)) ∧ C.mem .prop p = .prop none ∧
          C.mem .view p = .view none ∧ C.decided p = none) ∨
        (∃ aSt aDec post turnA, C.proc p = .running (.run aSt aDec post turnA) ∧
          C.mem .prop p = .prop (some (inp p)) ∧
          PostLocalOk aDec post (C.mem .view p) (C.decided p))

omit [DecidableEq RId] [DecidableEq V] in
/-- Extracting `aDec = some S` from `PostLocalOk` and `decView mv = some S`. -/
theorem postLocalOk_aDec_of_decView {aDec : Option (Finset (Fin n × V))} {post : PostPh n V}
    {mv : RedRVal n RVal V} {dec : Option Bool} (hOk : PostLocalOk aDec post mv dec)
    {S : Finset (Fin n × V)} (hS : decView mv = some S) : aDec = some S := by
  cases post with
  | waitA => rw [hOk] at hS; simp [decView] at hS
  | got _ => rw [hOk.2] at hS; simp [decView] at hS
  | coll _ _ =>
      obtain ⟨S', h1, h2⟩ := hOk; rw [h1] at hS
      simp only [decView, Option.some.injEq] at hS; rw [← hS]; exact h2
  | readProp _ =>
      obtain ⟨S', h1, h2⟩ := hOk; rw [h1] at hS
      simp only [decView, Option.some.injEq] at hS; rw [← hS]; exact h2
  | dec _ =>
      obtain ⟨S', h1, h2⟩ := hOk; rw [h1] at hS
      simp only [decView, Option.some.injEq] at hS; rw [← hS]; exact h2
  | fin =>
      obtain ⟨⟨S', h1, h2⟩, -⟩ := hOk; rw [h1] at hS
      simp only [decView, Option.some.injEq] at hS; rw [← hS]; exact h2

omit [DecidableEq RId] in
/-- Exhaustive characterization of `collNext n acc`: either `.readProp j0` backed by a qualifying
collect (`≥ n - 1` entries, `bestUpTo = some w`, `firstPid w = some j0`), or a collect restart. -/
theorem collNext_cases (acc : Fin n → Option (Finset (Fin n × V))) :
    (∃ j0 w, collNext n acc = .readProp j0 ∧ n - 1 ≤ collCount acc ∧
      bestUpTo acc n = some w ∧ firstPid w = some j0) ∨
    collNext n acc = .coll 0 fun _ => none := by
  by_cases hc : n - 1 ≤ collCount acc
  · cases hb : bestUpTo acc n with
    | none => exact Or.inr (by simp [collNext, hc, hb])
    | some w =>
        cases hf : firstPid w with
        | none => exact Or.inr (by simp [collNext, hc, hb, hf])
        | some j0 => exact Or.inl ⟨j0, w, by simp [collNext, hc, hb, hf], hc, rfl, hf⟩
  · exact Or.inr (by simp [collNext, hc])

omit [DecidableEq RId] in
/-- Helper: `projA` of the initial composite configuration is `initCARWConfig A (fun _ => v0)`. -/
theorem projA_init (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V)
    (inp : Fin n → Bool) :
    projA A v0 (initCARWConfig (redAlgo A v0) inp) = initCARWConfig A (fun _ => v0) := by
  dsimp only [projA, initCARWConfig, redAlgo]
  congr 1
  funext oid; exact oid.elim

/-- Single-step effect of an `A`-step (`turnA = true`) in `redAlgo`: preserves `post`, `decided`,
`PROP`, and `VIEW`, updates `aDec` via identity or `writeOnce`, and flips `turnA` to `false`. -/
theorem red_step_turnA_true (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V)
    (C : RedConfig n RId RVal State V) {p : Fin n} {aSt : Option State}
    {aDec : Option (Finset (Fin n × V))} {post : PostPh n V}
    (hP : C.proc p = .running (.run aSt aDec post true)) :
    ∃ aSt' aDec',
      (stepConfig (redAlgo A v0) C (.procStep p)).proc p = .running (.run aSt' aDec' post false) ∧
      (∀ S, aDec = some S → aDec' = some S) ∧
      (stepConfig (redAlgo A v0) C (.procStep p)).decided p = C.decided p ∧
      (stepConfig (redAlgo A v0) C (.procStep p)).mem .prop p = C.mem .prop p ∧
      (stepConfig (redAlgo A v0) C (.procStep p)).mem .view p = C.mem .view p := by
  rw [stepConfig_procStep_running _ _ hP, redAlgo_step_eq]
  cases aSt with
  | none =>
      exact ⟨none, aDec, by simp [redStep, execAction], fun _ h => h, rfl, rfl, rfl⟩
  | some s =>
      dsimp only [redStep]
      generalize A.step p s = act
      cases act with
      | invokeOracle oid _ _ => exact oid.elim
      | readSWMR r target cont =>
          exact ⟨some (cont (decBase (A.initMem r target) (C.mem (.base r) target))), aDec,
            by simp [execAction], fun _ h => h, rfl, rfl, rfl⟩
      | writeSWMR r val next =>
          exact ⟨some next, aDec, by simp [execAction], fun _ h => h, rfl,
            by simp [execAction], by simp [execAction]⟩
      | decide out next =>
          exact ⟨some next, writeOnce aDec out, by simp [execAction],
            fun S h => by rw [h]; rfl, rfl, rfl, rfl⟩
      | localStep next =>
          exact ⟨some next, aDec, by simp [execAction], fun _ h => h, rfl, rfl, rfl⟩
      | done =>
          exact ⟨none, aDec, by simp [execAction], fun _ h => h, rfl, rfl, rfl⟩

/-- Single-step effect of a post-step (`turnA = false`) in `redAlgo`: preserves all `.base`
registers, `PROP`, `aSt`, and `aDec`, preserves `VIEW` outside `.got`, and flips `turnA` to
`true`. -/
theorem red_step_turnA_false (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V)
    (C : RedConfig n RId RVal State V) {p : Fin n} {aSt : Option State}
    {aDec : Option (Finset (Fin n × V))} {post : PostPh n V}
    (hP : C.proc p = .running (.run aSt aDec post false)) :
    ∃ post',
      (stepConfig (redAlgo A v0) C (.procStep p)).proc p = .running (.run aSt aDec post' true) ∧
      (∀ r q, (stepConfig (redAlgo A v0) C (.procStep p)).mem (.base r) q = C.mem (.base r) q) ∧
      (stepConfig (redAlgo A v0) C (.procStep p)).mem .prop p = C.mem .prop p ∧
      ((∀ S, post ≠ .got S) →
        (stepConfig (redAlgo A v0) C (.procStep p)).mem .view p = C.mem .view p) := by
  rw [stepConfig_procStep_running _ _ hP, redAlgo_step_eq]
  cases post with
  | waitA =>
      cases aDec with
      | none => exact ⟨.waitA, by simp [redStep, execAction], fun _ _ => rfl, rfl, fun _ => rfl⟩
      | some S => exact ⟨.got S, by simp [redStep, execAction], fun _ _ => rfl, rfl, fun _ => rfl⟩
  | got S =>
      exact ⟨.coll 0 fun _ => none, by simp [redStep, execAction],
        fun _ _ => by simp [redStep, execAction], by simp [redStep, execAction],
        fun h => absurd rfl (h S)⟩
  | coll idx acc =>
      dsimp only [redStep]
      by_cases hidx : idx < n
      · simp only [hidx, ↓reduceDIte]
        exact ⟨.coll (idx + 1) (Function.update acc ⟨idx, hidx⟩ (decView (C.mem .view ⟨idx, hidx⟩))),
          by simp [execAction], fun _ _ => rfl, rfl, fun _ => rfl⟩
      · simp only [hidx, ↓reduceDIte]
        exact ⟨collNext n acc, by simp [execAction], fun _ _ => rfl, rfl, fun _ => rfl⟩
  | readProp j0 =>
      exact ⟨.dec ((decProp (C.mem .prop j0)).getD false), by simp [redStep, execAction],
        fun _ _ => rfl, rfl, fun _ => rfl⟩
  | dec b =>
      exact ⟨.fin, by simp [redStep, execAction], fun _ _ => rfl, rfl, fun _ => rfl⟩
  | fin =>
      exact ⟨.fin, by simp [redStep, execAction], fun _ _ => rfl, rfl, fun _ => rfl⟩

/-- Single-step commutation between `redAlgo` and `projA`: an `A`-step advances `projA` by one
step of `A`, and every non-`A`-step leaves `projA` completely unchanged. -/
theorem projA_step (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V)
    (C : RedConfig n RId RVal State V) (e : StepEvent n Empty Empty.elim) :
    projA A v0 (stepConfig (redAlgo A v0) C e) =
      if isAStep C e then stepConfig A (projA A v0 C) e else projA A v0 C := by
  have hProjEq : ∀ (C' : RedConfig n RId RVal State V) (p : Fin n),
      (∀ r q, C'.mem (.base r) q = C.mem (.base r) q) →
      (∀ q, q ≠ p → C'.proc q = C.proc q) →
      (projA A v0 C').proc p = (projA A v0 C).proc p →
      (projA A v0 C').decided p = (projA A v0 C).decided p →
      projA A v0 C' = projA A v0 C := by
    intro C' p hm hp hpp hdp
    cases h1 : projA A v0 C'; cases h2 : projA A v0 C
    have hm' : ∀ r q, (projA A v0 C').mem r q = (projA A v0 C).mem r q := fun r q => by simp [projA, hm r q]
    have hp' : ∀ q, (projA A v0 C').proc q = (projA A v0 C).proc q := fun q => by
      by_cases hq : q = p; · subst hq; exact hpp
      · simp [projA, hp q hq]
    have hd' : ∀ q, (projA A v0 C').decided q = (projA A v0 C).decided q := fun q => by
      by_cases hq : q = p; · subst hq; exact hdp
      · simp [projA, hp q hq]
    rw [h1, h2] at hm' hp' hd'
    congr 1; · funext r q; exact hm' r q
    · funext q; exact hp' q
    · funext q; exact hd' q
    · funext oid; exact oid.elim
  cases e with
  | oracleStep oid _ _ => exact oid.elim
  | procStep p =>
      cases hP : C.proc p with
      | waiting oid _ _ => exact oid.elim
      | halted =>
          rw [stepConfig_procStep_of_not_running _ _ (fun s h => by rw [hP] at h; cases h)]
          simp [isAStep, StepEvent.actor, hP]
      | running st =>
          cases st with
          | init b =>
              have hno : isAStep C (.procStep p) = false := by simp [isAStep, StepEvent.actor, hP]
              simp only [hno, Bool.false_eq_true, ↓reduceIte]
              rw [stepConfig_procStep_running _ _ hP, redAlgo_step_eq]
              exact hProjEq _ p (fun _ _ => by simp [redStep, execAction])
                (fun q hq => by simp [redStep, execAction, hq])
                (by simp [projA, redStep, execAction, hP]) (by simp [projA, redStep, execAction, hP])
          | run aSt aDec post turnA =>
              cases turnA with
              | false =>
                  have hno : isAStep C (.procStep p) = false := by simp [isAStep, StepEvent.actor, hP]
                  simp only [hno, Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨post', hP', hm, -, -⟩ := red_step_turnA_false A v0 C hP
                  exact hProjEq _ p hm
                    (fun q hq => stepConfig_proc_of_ne _ C (.procStep p) fun h => hq h.symm)
                    (by cases aSt <;> simp [projA, hP', hP]) (by simp [projA, hP', hP])
              | true =>
                  have hyes : isAStep C (.procStep p) = true := by simp [isAStep, StepEvent.actor, hP]
                  simp only [hyes, ↓reduceIte]
                  rw [stepConfig_procStep_running _ _ hP, redAlgo_step_eq]
                  cases aSt with
                  | none =>
                      have hH : (projA A v0 C).proc p = .halted := by simp [projA, hP]
                      rw [stepConfig_procStep_of_not_running A _ (fun s h => by rw [hH] at h; cases h)]
                      exact hProjEq _ p (fun _ _ => rfl) (fun q hq => by simp [redStep, execAction, hq])
                        (by simp [projA, redStep, execAction, hP]) (by simp [projA, redStep, execAction, hP])
                  | some s =>
                      have hR : (projA A v0 C).proc p = .running s := by simp [projA, hP]
                      rw [stepConfig_procStep_running A _ hR]; dsimp only [redStep]
                      generalize A.step p s = act
                      cases act with
                      | invokeOracle oid _ _ => exact oid.elim
                      | writeSWMR r val next =>
                          dsimp only [execAction, projA]; congr 1
                          · funext r' q'
                            by_cases h1 : r' = r ∧ q' = p
                            · obtain ⟨rfl, rfl⟩ := h1; simp [decBase]
                            · simp [h1]
                          · funext q; by_cases hqp : q = p <;> simp [hqp]
                          · funext q; by_cases hqp : q = p <;> simp [hqp, hP]
                      | _ =>
                          dsimp only [execAction, projA]; congr 1
                          · funext q; by_cases hqp : q = p <;> simp [hqp]
                          · funext q; by_cases hqp : q = p <;> simp [hqp, hP]

/-- `RedBaseInv` is preserved by every step of `redAlgo`. -/
theorem redBaseInv_step (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V)
    (inp : Fin n → Bool) {C : RedConfig n RId RVal State V} (hI : RedBaseInv inp C)
    (e : StepEvent n Empty Empty.elim) :
    RedBaseInv inp (stepConfig (redAlgo A v0) C e) := by
  intro q
  by_cases hact : e.actor = q
  · have he : e = .procStep q := by rw [swmr_event_eq_procStep e, hact]
    subst he
    rcases hI q with ⟨hP, hProp, hView, hDec⟩ | ⟨aSt, aDec, post, turnA, hP, hProp, hOk⟩
    · rw [stepConfig_procStep_running _ _ hP, redAlgo_step_eq]
      right
      exact ⟨some (A.init q v0), none, .waitA, true, by simp [redStep, execAction],
        by simp [redStep, execAction], by simpa [PostLocalOk, redStep, execAction] using hView⟩
    · cases turnA with
      | true =>
          obtain ⟨aSt', aDec', hP', hWO, hDec', hProp', hView'⟩ := red_step_turnA_true A v0 C hP
          right
          refine ⟨aSt', aDec', post, false, hP', hProp'.trans hProp, ?_⟩
          rw [hView', hDec']
          cases post with
          | waitA => exact hOk
          | got S => exact ⟨hWO S hOk.1, hOk.2⟩
          | coll _ _ => obtain ⟨S, h1, h2⟩ := hOk; exact ⟨S, h1, hWO S h2⟩
          | readProp _ => obtain ⟨S, h1, h2⟩ := hOk; exact ⟨S, h1, hWO S h2⟩
          | dec _ => obtain ⟨S, h1, h2⟩ := hOk; exact ⟨S, h1, hWO S h2⟩
          | fin => obtain ⟨⟨S, h1, h2⟩, h3⟩ := hOk; exact ⟨⟨S, h1, hWO S h2⟩, h3⟩
      | false =>
          rw [stepConfig_procStep_running _ _ hP, redAlgo_step_eq]
          right
          cases post with
          | waitA =>
              cases ha : aDec with
              | none => exact ⟨aSt, none, .waitA, true, by simp [redStep, execAction], hProp, hOk⟩
              | some S => exact ⟨aSt, some S, .got S, true, by simp [redStep, execAction], hProp, ⟨rfl, hOk⟩⟩
          | got S =>
              exact ⟨aSt, aDec, .coll 0 fun _ => none, true, by simp [redStep, execAction],
                by simpa [redStep, execAction] using hProp,
                ⟨S, by simp [redStep, execAction], hOk.1⟩⟩
          | coll idx acc =>
              dsimp only [redStep]
              by_cases hidx : idx < n
              · simp only [hidx, ↓reduceDIte]
                exact ⟨aSt, aDec, .coll (idx + 1) (Function.update acc ⟨idx, hidx⟩
                  (decView (C.mem .view ⟨idx, hidx⟩))), true, by simp [execAction], hProp, hOk⟩
              · simp only [hidx, ↓reduceDIte]
                refine ⟨aSt, aDec, collNext n acc, true, by simp [execAction], hProp, ?_⟩
                rcases collNext_cases acc with ⟨j0, _, hcn, -⟩ | hcn <;> rw [hcn] <;> exact hOk
          | readProp j0 =>
              exact ⟨aSt, aDec, .dec ((decProp (C.mem .prop j0)).getD false), true,
                by simp [redStep, execAction], hProp, hOk⟩
          | dec b =>
              exact ⟨aSt, aDec, .fin, true, by simp [redStep, execAction], hProp,
                ⟨hOk, by simp [redStep, execAction, writeOnce_isSome]⟩⟩
          | fin =>
              exact ⟨aSt, aDec, .fin, true, by simp [redStep, execAction], hProp, hOk⟩
  · have hloc := stepConfig_local_of_ne (redAlgo A v0) C e hact
    rw [stepConfig_proc_of_ne _ C e hact, hloc.1, hloc.2.1 .prop, hloc.2.1 .view]
    exact hI q

/-- `RedBaseInv` holds at every step along any composite execution. -/
theorem redBaseInv_cfgAt (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V)
    (inp : Fin n → Bool) (sched : ℕ → StepEvent n Empty Empty.elim) :
    ∀ m, RedBaseInv inp (cfgAt (redAlgo A v0) (initCARWConfig (redAlgo A v0) inp) sched m)
  | 0 => fun _ => Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | m + 1 => redBaseInv_step A v0 inp (redBaseInv_cfgAt A v0 inp sched m) (sched m)

/-- Both `PROP[p] = .prop (some (inp p))` and `VIEW[p] = .view (some S)` persist once written. -/
theorem red_mem_mono (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V)
    (inp : Fin n → Bool) (sched : ℕ → StepEvent n Empty Empty.elim) (p : Fin n) :
    (∀ {m1 m2}, m1 ≤ m2 →
      (cfgAt (redAlgo A v0) (initCARWConfig (redAlgo A v0) inp) sched m1).mem .prop p =
        .prop (some (inp p)) →
      (cfgAt (redAlgo A v0) (initCARWConfig (redAlgo A v0) inp) sched m2).mem .prop p =
        .prop (some (inp p))) ∧
    (∀ {S m1 m2}, m1 ≤ m2 →
      (cfgAt (redAlgo A v0) (initCARWConfig (redAlgo A v0) inp) sched m1).mem .view p =
        .view (some S) →
      (cfgAt (redAlgo A v0) (initCARWConfig (redAlgo A v0) inp) sched m2).mem .view p =
        .view (some S)) := by
  refine ⟨fun {m1 m2} h12 h1 => ?_, fun {S m1 m2} h12 h1 => ?_⟩
  · induction m2 with
    | zero => rw [show m1 = 0 by omega] at h1; exact h1
    | succ m2 ih =>
        rcases Nat.eq_or_lt_of_le h12 with rfl | hlt; · exact h1
        have hm2 := ih (by omega)
        by_cases hact : (sched m2).actor = p
        · rw [cfgAt_succ, show sched m2 = .procStep p by rw [swmr_event_eq_procStep (sched m2), hact]]
          rcases redBaseInv_cfgAt A v0 inp sched m2 p with ⟨-, hPn, -⟩ | ⟨_, _, _, tA, hP, hPrp, -⟩
          · rw [hPn] at hm2; cases hm2
          · cases tA
            · exact (red_step_turnA_false A v0 _ hP).choose_spec.2.2.1.trans hPrp
            · exact (red_step_turnA_true A v0 _ hP).choose_spec.choose_spec.2.2.2.1.trans hPrp
        · rw [cfgAt_succ, (stepConfig_local_of_ne (redAlgo A v0) _ _ hact).2.1 .prop]; exact hm2
  · induction m2 with
    | zero => rw [show m1 = 0 by omega] at h1; exact h1
    | succ m2 ih =>
        rcases Nat.eq_or_lt_of_le h12 with rfl | hlt; · exact h1
        have hm2 := ih (by omega)
        by_cases hact : (sched m2).actor = p
        · rw [cfgAt_succ, show sched m2 = .procStep p by rw [swmr_event_eq_procStep (sched m2), hact]]
          rcases redBaseInv_cfgAt A v0 inp sched m2 p with ⟨-, -, hVn, -⟩ | ⟨_, _, post, tA, hP, -, hOk⟩
          · rw [hVn] at hm2; cases hm2
          · cases tA
            · have hng : ∀ S', post ≠ .got S' := by rintro S' rfl; rw [hOk.2] at hm2; cases hm2
              exact ((red_step_turnA_false A v0 _ hP).choose_spec.2.2.2 hng).trans hm2
            · exact (red_step_turnA_true A v0 _ hP).choose_spec.choose_spec.2.2.2.2.trans hm2
        · rw [cfgAt_succ, (stepConfig_local_of_ne (redAlgo A v0) _ _ hact).2.1 .view]; exact hm2

/-- Every `redAlgo` step of a process in `.run _ _ _ turnA` flips `turnA` to `!turnA`. -/
theorem red_step_flips_turn (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V)
    (C : RedConfig n RId RVal State V) {p : Fin n} {aSt : Option State}
    {aDec : Option (Finset (Fin n × V))} {post : PostPh n V} {turnA : Bool}
    (hP : C.proc p = .running (.run aSt aDec post turnA)) :
    ∃ aSt' aDec' post', (stepConfig (redAlgo A v0) C (.procStep p)).proc p =
      .running (.run aSt' aDec' post' (!turnA)) := by
  cases turnA with
  | true =>
      obtain ⟨aSt', aDec', hP', -⟩ := red_step_turnA_true A v0 C hP
      exact ⟨aSt', aDec', post, hP'⟩
  | false =>
      obtain ⟨post', hP', -⟩ := red_step_turnA_false A v0 C hP
      exact ⟨aSt, aDec, post', hP'⟩

/-- Any process that takes infinitely many steps in `redAlgo` takes infinitely many `A`-steps and
infinitely many post-steps. -/
theorem red_inf_turns (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V)
    (inp : Fin n → Bool) (sched : ℕ → StepEvent n Empty Empty.elim) (p : Fin n)
    (hinf : ∀ m, ∃ j ≥ m, sched j = .procStep p) (want : Bool) :
    ∀ k, ∃ m ≥ k, sched m = .procStep p ∧
      ∃ aSt aDec post, (cfgAt (redAlgo A v0) (initCARWConfig (redAlgo A v0) inp) sched m).proc p =
        .running (.run aSt aDec post want) := by
  intro k
  obtain ⟨m1, hm1, hs1, -⟩ := exists_first_procStep sched p k (hinf k)
  rcases redBaseInv_cfgAt A v0 inp sched m1 p with ⟨hP1, -⟩ | ⟨aSt1, aDec1, post1, t1, hP1, -⟩
  · have hP2 : (cfgAt (redAlgo A v0) (initCARWConfig (redAlgo A v0) inp) sched (m1 + 1)).proc p =
        .running (.run (some (A.init p v0)) none .waitA true) := by
      rw [cfgAt_succ, hs1, stepConfig_procStep_running _ _ hP1, redAlgo_step_eq]
      simp [redStep, execAction]
    obtain ⟨m2, hm2, hs2, hno2⟩ := exists_first_procStep sched p (m1 + 1) (hinf (m1 + 1))
    have hP2' := proc_stable (redAlgo A v0) _ sched p hP2 m2 hm2 hno2
    cases want with
    | true => exact ⟨m2, by omega, hs2, _, _, _, hP2'⟩
    | false =>
        obtain ⟨aSt3, aDec3, post3, hP3⟩ := red_step_flips_turn A v0 _ hP2'
        have hP3' : (cfgAt (redAlgo A v0) (initCARWConfig (redAlgo A v0) inp) sched (m2 + 1)).proc p =
            .running (.run aSt3 aDec3 post3 false) := by rw [cfgAt_succ, hs2]; exact hP3
        obtain ⟨m3, hm3, hs3, hno3⟩ := exists_first_procStep sched p (m2 + 1) (hinf (m2 + 1))
        exact ⟨m3, by omega, hs3, _, _, _, proc_stable (redAlgo A v0) _ sched p hP3' m3 hm3 hno3⟩
  · by_cases htw : t1 = want
    · subst htw; exact ⟨m1, hm1, hs1, _, _, _, hP1⟩
    · obtain ⟨aSt2, aDec2, post2, hP2⟩ := red_step_flips_turn A v0 _ hP1
      have hflip : (!t1) = want := by cases t1 <;> cases want <;> simp_all
      rw [hflip] at hP2
      have hP2' : (cfgAt (redAlgo A v0) (initCARWConfig (redAlgo A v0) inp) sched (m1 + 1)).proc p =
          .running (.run aSt2 aDec2 post2 want) := by rw [cfgAt_succ, hs1]; exact hP2
      obtain ⟨m2, hm2, hs2, hno2⟩ := exists_first_procStep sched p (m1 + 1) (hinf (m1 + 1))
      exact ⟨m2, by omega, hs2, _, _, _, proc_stable (redAlgo A v0) _ sched p hP2' m2 hm2 hno2⟩

/-- Helper: reach the next post-step (`turnA = false`) of `p` preserving the current `post` phase
(if currently at `turnA = true`, advance through one `A`-step first). -/
theorem red_next_post_step (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V)
    (C0 : RedConfig n RId RVal State V) (sched : ℕ → StepEvent n Empty Empty.elim) (p : Fin n)
    (hinf : ∀ m, ∃ j ≥ m, sched j = .procStep p) {m : ℕ} {aSt : Option State}
    {aDec : Option (Finset (Fin n × V))} {post : PostPh n V} {tA : Bool}
    (hP : (cfgAt (redAlgo A v0) C0 sched m).proc p = .running (.run aSt aDec post tA)) :
    ∃ m' ≥ m, sched m' = .procStep p ∧ ∃ aSt' aDec',
      (cfgAt (redAlgo A v0) C0 sched m').proc p = .running (.run aSt' aDec' post false) := by
  obtain ⟨m1, hm1, hs1, hno1⟩ := exists_first_procStep sched p m (hinf m)
  have hP1 := proc_stable (redAlgo A v0) C0 sched p hP m1 hm1 hno1
  cases tA with
  | false => exact ⟨m1, hm1, hs1, aSt, aDec, hP1⟩
  | true =>
      obtain ⟨aSt', aDec', hP2, -⟩ := red_step_turnA_true A v0 _ hP1
      have hP2' : (cfgAt (redAlgo A v0) C0 sched (m1 + 1)).proc p =
          .running (.run aSt' aDec' post false) := by rw [cfgAt_succ, hs1]; exact hP2
      obtain ⟨m2, hm2, hs2, hno2⟩ := exists_first_procStep sched p (m1 + 1) (hinf (m1 + 1))
      exact ⟨m2, by omega, hs2, aSt', aDec', proc_stable (redAlgo A v0) C0 sched p hP2' m2 hm2 hno2⟩

/-- **Core Reduction (`Theorem 3`, `t = 1`):** If `A` implements a `1`-resilient `k`-IS object
in pure SWMR registers with `k < n - 1`, then `redAlgo A v0` solves `1`-resilient binary consensus
in pure SWMR registers. -/
theorem redAlgo_solvesConsensus (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) (v0 : V)
    (hk : k < n - 1) (hImpl : ImplementsKIS A (emptyOracleSpec n) 1 k) :
    SolvesConsensus (redAlgo A v0) (emptyOracleSpec n) 1 := by
  intro inp correct sched hcard _ hF
  have hn2 : 2 ≤ n := by omega
  have hne : correct.Nonempty := Finset.card_pos.mp (by omega)
  let C0 := initCARWConfig (redAlgo A v0) inp
  let C0A := initCARWConfig A (fun _ => v0)
  let P : ℕ → Bool := fun m => isAStep (cfgAt (redAlgo A v0) C0 sched m) (sched m)
  have hBase : ∀ m, RedBaseInv inp (cfgAt (redAlgo A v0) C0 sched m) := redBaseInv_cfgAt A v0 inp sched
  have hInfCorr : ∀ p ∈ correct, ∀ j, ∃ m ≥ j, sched m = .procStep p ∧ P m = true := by
    intro p hp j
    obtain ⟨m, hm, hsm, aSt, aDec, post, hPm⟩ := red_inf_turns A v0 inp sched p (hF.1 p hp) true j
    refine ⟨m, hm, hsm, ?_⟩
    show isAStep (cfgAt (redAlgo A v0) (initCARWConfig (redAlgo A v0) inp) sched m) (sched m) = true
    simp [isAStep, hsm, StepEvent.actor, hPm]
  have hInf : ∀ j, ∃ m ≥ j, P m = true := fun j => by
    obtain ⟨p, hp⟩ := hne; obtain ⟨m, hm, -, hPm⟩ := hInfCorr p hp j; exact ⟨m, hm, hPm⟩
  let schedA : ℕ → StepEvent n Empty Empty.elim := fun r => sched (nthTrue P hInf r)
  have hProj : ∀ m, projA A v0 (cfgAt (redAlgo A v0) C0 sched m) =
      cfgAt A C0A schedA (countBefore P m) := by
    intro m; induction m with
    | zero => exact projA_init A v0 inp
    | succ m ih =>
        rw [cfgAt_succ, projA_step, ih]; simp only [countBefore]
        cases hPm : P m with
        | false =>
            have h1 : isAStep (cfgAt (redAlgo A v0) C0 sched m) (sched m) = false := hPm
            simp [h1]
        | true =>
            have h1 : isAStep (cfgAt (redAlgo A v0) C0 sched m) (sched m) = true := hPm
            simp only [h1, ↓reduceIte]; rw [cfgAt_succ]
            have hsched : schedA (countBefore P m) = sched m := by
              dsimp only [schedA]; rw [nthTrue_countBefore P hInf hPm]
            rw [hsched]
  have hFairA : FairOn A (emptyOracleSpec n) C0A correct schedA := by
    refine ⟨fun p hp j => ?_, fun p _ j => ?_, fun q hq => ?_⟩
    · obtain ⟨m, hm, hsm, hPm⟩ := hInfCorr p hp (nthTrue P hInf j)
      refine ⟨countBefore P m, ?_, ?_⟩
      · have := countBefore_mono P hm; rw [countBefore_nthTrue] at this; exact this
      · dsimp only [schedA]; rw [nthTrue_countBefore P hInf hPm]; exact hsm
    · refine ⟨j, le_rfl, ?_⟩
      cases (cfgAt A C0A schedA j).proc p with
      | running _ => trivial | halted => trivial | waiting oid _ _ => exact oid.elim
    · obtain ⟨K, hK⟩ := hF.2.2 q hq
      exact ⟨K, fun r hr => hK (nthTrue P hInf r) (le_trans hr (le_nthTrue P hInf r))⟩
  obtain ⟨hTermA, hKISA⟩ := hImpl (fun _ => v0) correct schedA hcard
    (swmr_validInfRun A C0A schedA) hFairA
  let runAt : ℕ → KISRun n V := fun m =>
    { invoked := fun q => if hasTakenStepBefore schedA (countBefore P m) q then some v0 else none
      view := (projA A v0 (cfgAt (redAlgo A v0) C0 sched m)).decided }
  have hKISm : ∀ m, IsValidKIS k (runAt m) := fun m => by
    have h := hKISA (countBefore P m); rw [← hProj m] at h; exact h
  have hPropOfStep : ∀ m j, hasTakenStepBefore schedA (countBefore P m) j = true →
      (cfgAt (redAlgo A v0) C0 sched m).mem .prop j = .prop (some (inp j)) := by
    intro m j htk
    simp only [hasTakenStepBefore, decide_eq_true_eq] at htk
    obtain ⟨r, hr, hsr⟩ := htk
    have hlt : nthTrue P hInf r < m := by
      by_contra hge
      have h1 := countBefore_mono P (Nat.le_of_not_lt hge); rw [countBefore_nthTrue] at h1; omega
    have hPr := nthTrue_true P hInf r
    have hPropR : (cfgAt (redAlgo A v0) C0 sched (nthTrue P hInf r)).mem .prop j =
        .prop (some (inp j)) := by
      rcases hBase (nthTrue P hInf r) j with ⟨hPj, -⟩ | ⟨_, _, _, _, _, hPrp, -⟩
      · have hsr' : sched (nthTrue P hInf r) = .procStep j := hsr
        change isAStep (cfgAt (redAlgo A v0) C0 sched (nthTrue P hInf r))
          (sched (nthTrue P hInf r)) = true at hPr
        rw [hsr'] at hPr
        simp only [isAStep, StepEvent.actor, hPj] at hPr
        cases hPr
      · exact hPrp
    exact (red_mem_mono A v0 inp sched j).1 (by omega) hPropR
  -- Safety invariant on post-processing states and decisions.
  have hPostInv : ∀ m p,
      (∀ aSt aDec idx acc tA,
        (cfgAt (redAlgo A v0) C0 sched m).proc p = .running (.run aSt aDec (.coll idx acc) tA) →
        ∀ j S, acc j = some S → (runAt m).view j = some S) ∧
      (∀ aSt aDec j0 tA,
        (cfgAt (redAlgo A v0) C0 sched m).proc p = .running (.run aSt aDec (.readProp j0) tA) →
        ∃ w, ChosenView 1 (runAt m) w ∧ firstPid w = some j0) ∧
      (∀ aSt aDec b tA,
        (cfgAt (redAlgo A v0) C0 sched m).proc p = .running (.run aSt aDec (.dec b) tA) →
        ∃ w j0, ChosenView 1 (runAt m) w ∧ firstPid w = some j0 ∧ b = inp j0) ∧
      (∀ b, (cfgAt (redAlgo A v0) C0 sched m).decided p = some b →
        ∃ w j0, ChosenView 1 (runAt m) w ∧ firstPid w = some j0 ∧ b = inp j0) := by
    intro m; induction m with
    | zero =>
        intro p
        exact ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h),
          fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
    | succ m ih =>
        have hVM : ∀ j S, (runAt m).view j = some S → (runAt (m + 1)).view j = some S := by
          intro j S hS
          change (projA A v0 (cfgAt (redAlgo A v0) C0 sched (m + 1))).decided j = some S
          rw [hProj (m + 1)]
          change (projA A v0 (cfgAt (redAlgo A v0) C0 sched m)).decided j = some S at hS
          rw [hProj m] at hS
          exact cfgAt_decided_mono A C0A schedA (countBefore_mono P (Nat.le_succ m)) hS
        intro p
        have hDecOld : ∀ b, (cfgAt (redAlgo A v0) C0 sched m).decided p = some b →
            ∃ w j0, ChosenView 1 (runAt (m + 1)) w ∧ firstPid w = some j0 ∧ b = inp j0 := by
          intro b hb
          obtain ⟨w, j0, hw, hf, hbi⟩ := (ih p).2.2.2 b hb
          exact ⟨w, j0, chosenView_mono hVM hw, hf, hbi⟩
        by_cases hact : (sched m).actor = p
        · have hsm : sched m = .procStep p := by rw [swmr_event_eq_procStep (sched m), hact]
          rw [cfgAt_succ, hsm]
          rcases hBase m p with ⟨hP, -, -, hDec⟩ | ⟨aSt, aDec, post, tA, hP, -⟩
          · rw [stepConfig_procStep_running _ _ hP, redAlgo_step_eq]
            exact ⟨fun _ _ _ _ _ h => by simp [redStep, execAction] at h,
              fun _ _ _ _ h => by simp [redStep, execAction] at h,
              fun _ _ _ _ h => by simp [redStep, execAction] at h,
              fun b hb => by simp [redStep, execAction, hDec] at hb⟩
          · cases tA with
            | true =>
                obtain ⟨aSt', aDec', hP', -, hDec', -⟩ := red_step_turnA_true A v0 _ hP
                rw [hP', hDec']
                refine ⟨fun _ _ idx acc _ h j S hS => ?_, fun _ _ j0 _ h => ?_,
                  fun _ _ b _ h => ?_, hDecOld⟩
                · cases h; exact hVM j S ((ih p).1 aSt aDec idx acc true hP j S hS)
                · cases h; obtain ⟨w, hw, hf⟩ := (ih p).2.1 aSt aDec j0 true hP
                  exact ⟨w, chosenView_mono hVM hw, hf⟩
                · cases h; obtain ⟨w, j0, hw, hf, hb⟩ := (ih p).2.2.1 aSt aDec b true hP
                  exact ⟨w, j0, chosenView_mono hVM hw, hf, hb⟩
            | false =>
                rw [stepConfig_procStep_running _ _ hP, redAlgo_step_eq]
                cases post with
                | waitA =>
                    cases aDec <;>
                      exact ⟨fun _ _ _ _ _ h => by simp [redStep, execAction] at h,
                        fun _ _ _ _ h => by simp [redStep, execAction] at h,
                        fun _ _ _ _ h => by simp [redStep, execAction] at h, hDecOld⟩
                | got _ =>
                    refine ⟨fun _ _ _ _ _ h j S hS => ?_,
                      fun _ _ _ _ h => by simp [redStep, execAction] at h,
                      fun _ _ _ _ h => by simp [redStep, execAction] at h, hDecOld⟩
                    simp only [redStep, execAction, ↓reduceIte, ProcStatus.running.injEq,
                      RedState.run.injEq, PostPh.coll.injEq] at h
                    obtain ⟨-, -, ⟨-, rfl⟩, -⟩ := h; cases hS
                | coll idx acc =>
                    dsimp only [redStep]
                    by_cases hidx : idx < n
                    · simp only [hidx, ↓reduceDIte]
                      refine ⟨fun _ _ idx' acc' _ h j S hS => ?_,
                        fun _ _ _ _ h => by simp [execAction] at h,
                        fun _ _ _ _ h => by simp [execAction] at h, hDecOld⟩
                      simp only [execAction, ↓reduceIte, ProcStatus.running.injEq,
                        RedState.run.injEq, PostPh.coll.injEq] at h
                      obtain ⟨-, -, ⟨-, rfl⟩, -⟩ := h
                      by_cases hj : j = ⟨idx, hidx⟩
                      · subst hj; simp only [Function.update_self] at hS
                        apply hVM
                        rcases hBase m ⟨idx, hidx⟩ with ⟨-, -, hVn, -⟩ |
                            ⟨aStj, aDecj, postj, tAj, hPj, -, hOkj⟩
                        · rw [hVn] at hS; simp [decView] at hS
                        · have hSj := postLocalOk_aDec_of_decView hOkj hS
                          show (projA A v0 (cfgAt (redAlgo A v0) C0 sched m)).decided _ = some S
                          simp [projA, hPj, hSj]
                      · rw [Function.update_of_ne hj] at hS
                        exact hVM j S ((ih p).1 aSt aDec idx acc false hP j S hS)
                    · simp only [hidx, ↓reduceDIte]
                      rcases collNext_cases acc with ⟨j0, w, hcn, hc, hb, hf⟩ | hcn
                      · rw [hcn]
                        refine ⟨fun _ _ _ _ _ h => by simp [execAction] at h,
                          fun _ _ j0' _ h => ?_,
                          fun _ _ _ _ h => by simp [execAction] at h, hDecOld⟩
                        simp only [execAction, ↓reduceIte, ProcStatus.running.injEq,
                          RedState.run.injEq, PostPh.readProp.injEq] at h
                        obtain ⟨-, -, rfl, -⟩ := h
                        obtain ⟨⟨ja, hja⟩, hmin⟩ := bestUpTo_spec acc n w hb
                        have hacc := (ih p).1 aSt aDec idx acc false hP
                        have hCh : ChosenView 1 (runAt m) w := by
                          refine ⟨Finset.univ.filter fun j => (acc j).isSome, hc,
                            ⟨ja, hacc ja w hja⟩, fun j hj => ?_⟩
                          obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
                          exact ⟨S, hacc j S hS, subset_of_card_le (hKISm m) (hacc ja w hja)
                            (hacc j S hS) (hmin j j.isLt S hS)⟩
                        exact ⟨w, chosenView_mono hVM hCh, hf⟩
                      · rw [hcn]
                        refine ⟨fun _ _ _ _ _ h j S hS => ?_,
                          fun _ _ _ _ h => by simp [execAction] at h,
                          fun _ _ _ _ h => by simp [execAction] at h, hDecOld⟩
                        simp only [execAction, ↓reduceIte, ProcStatus.running.injEq,
                          RedState.run.injEq, PostPh.coll.injEq] at h
                        obtain ⟨-, -, ⟨-, rfl⟩, -⟩ := h; cases hS
                | readProp j0 =>
                    obtain ⟨w, hw, hf⟩ := (ih p).2.1 aSt aDec j0 false hP
                    refine ⟨fun _ _ _ _ _ h => by simp [redStep, execAction] at h,
                      fun _ _ _ _ h => by simp [redStep, execAction] at h,
                      fun _ _ b _ h => ?_, hDecOld⟩
                    simp only [redStep, execAction, ↓reduceIte, ProcStatus.running.injEq,
                      RedState.run.injEq, PostPh.dec.injEq] at h
                    obtain ⟨-, -, rfl, -⟩ := h
                    obtain ⟨⟨j', vj⟩, hjv, hFst⟩ := Finset.mem_image.mp (firstPidAux_mem w n j0 hf)
                    dsimp only at hFst; subst j'
                    obtain ⟨-, -, ⟨r0, hr0⟩, -⟩ := id hw
                    have hInvJ := (hKISm m).1.2.2.1 r0 w j0 vj hr0 hjv
                    dsimp only [runAt] at hInvJ
                    have htkJ : hasTakenStepBefore schedA (countBefore P m) j0 = true := by
                      cases h : hasTakenStepBefore schedA (countBefore P m) j0
                      · simp [h] at hInvJ
                      · rfl
                    refine ⟨w, j0, chosenView_mono hVM hw, hf, ?_⟩
                    rw [hPropOfStep m j0 htkJ]; rfl
                | dec b =>
                    obtain ⟨w, j0, hw, hf, hbi⟩ := (ih p).2.2.1 aSt aDec b false hP
                    refine ⟨fun _ _ _ _ _ h => by simp [redStep, execAction] at h,
                      fun _ _ _ _ h => by simp [redStep, execAction] at h,
                      fun _ _ _ _ h => by simp [redStep, execAction] at h, fun b' hb' => ?_⟩
                    simp only [redStep, execAction, ↓reduceIte] at hb'
                    cases hd0 : (cfgAt (redAlgo A v0) C0 sched m).decided p with
                    | some old =>
                        rw [hd0, writeOnce_some] at hb'
                        rw [← Option.some.inj hb']
                        exact hDecOld old hd0
                    | none =>
                        rw [hd0, writeOnce_none] at hb'; cases Option.some.inj hb'
                        exact ⟨w, j0, chosenView_mono hVM hw, hf, hbi⟩
                | fin =>
                    exact ⟨fun _ _ _ _ _ h => by simp [redStep, execAction] at h,
                      fun _ _ _ _ h => by simp [redStep, execAction] at h,
                      fun _ _ _ _ h => by simp [redStep, execAction] at h, hDecOld⟩
        · rw [cfgAt_succ, stepConfig_proc_of_ne _ _ _ hact, (stepConfig_local_of_ne _ _ _ hact).1]
          refine ⟨fun aSt aDec idx acc tA h j S hS => hVM j S ((ih p).1 aSt aDec idx acc tA h j S hS),
            fun aSt aDec j0 tA h => ?_, fun aSt aDec b tA h => ?_, hDecOld⟩
          · obtain ⟨w, hw, hf⟩ := (ih p).2.1 aSt aDec j0 tA h; exact ⟨w, chosenView_mono hVM hw, hf⟩
          · obtain ⟨w, j0, hw, hf, hb⟩ := (ih p).2.2.1 aSt aDec b tA h
            exact ⟨w, j0, chosenView_mono hVM hw, hf, hb⟩
  -- Assemble termination, validity, and 1-agreement.
  refine ⟨fun p hp => ?_, fun m => ⟨?_, ?_⟩⟩
  · -- Termination for `p ∈ correct`.
    have hViewEv : ∀ q ∈ correct, ∃ m S,
        (cfgAt (redAlgo A v0) C0 sched m).mem .view q = .view (some S) := by
      intro q hq
      obtain ⟨rA, Sq, hSq⟩ := hTermA q hq
      let m0 := nthTrue P hInf rA
      obtain ⟨m1, hm1, hs1, aSt1, aDec1, post1, hP1⟩ :=
        red_inf_turns A v0 inp sched q (hF.1 q hq) false m0
      have hP1' : (cfgAt (redAlgo A v0) C0 sched m1).proc q =
          .running (.run aSt1 aDec1 post1 false) := hP1
      have haDec1 : aDec1 = some Sq := by
        have hle : rA ≤ countBefore P m1 := by
          have := countBefore_mono P hm1; rw [countBefore_nthTrue] at this; exact this
        have := cfgAt_decided_mono A C0A schedA hle hSq
        rw [← hProj m1] at this; simpa [projA, hP1'] using this
      subst haDec1
      rcases hBase m1 q with ⟨hPi, -⟩ | ⟨_, _, _, _, hP1b, -, hOk1⟩
      · rw [hP1'] at hPi; cases hPi
      · rw [hP1'] at hP1b; cases hP1b
        cases post1 with
        | waitA =>
            have hP2 : (cfgAt (redAlgo A v0) C0 sched (m1 + 1)).proc q =
                .running (.run aSt1 (some Sq) (.got Sq) true) := by
              rw [cfgAt_succ, hs1, stepConfig_procStep_running _ _ hP1', redAlgo_step_eq]
              simp [redStep, execAction]
            obtain ⟨m3, -, hs3, aSt3, aDec3, hP3⟩ :=
              red_next_post_step A v0 C0 sched q (hF.1 q hq) hP2
            refine ⟨m3 + 1, Sq, ?_⟩
            rw [cfgAt_succ, hs3, stepConfig_procStep_running _ _ hP3, redAlgo_step_eq]
            simp [redStep, execAction]
        | got S =>
            refine ⟨m1 + 1, S, ?_⟩
            rw [cfgAt_succ, hs1, stepConfig_procStep_running _ _ hP1', redAlgo_step_eq]
            simp [redStep, execAction]
        | coll _ _ => exact ⟨m1, hOk1.choose, hOk1.choose_spec.1⟩
        | readProp _ => exact ⟨m1, hOk1.choose, hOk1.choose_spec.1⟩
        | dec _ => exact ⟨m1, hOk1.choose, hOk1.choose_spec.1⟩
        | fin => exact ⟨m1, hOk1.1.choose, hOk1.1.choose_spec.1⟩
    obtain ⟨M3, hM3⟩ := exists_common_bound
      (fun q m => ∃ S, (cfgAt (redAlgo A v0) C0 sched m).mem .view q = .view (some S))
      (fun q m1 m2 h ⟨S, hS⟩ => ⟨S, (red_mem_mono A v0 inp sched q).2 h hS⟩) correct hViewEv
    have hDecViewSome : ∀ m ≥ M3, ∀ q ∈ correct,
        (decView ((cfgAt (redAlgo A v0) C0 sched m).mem .view q)).isSome := by
      intro m hm q hq; obtain ⟨S, hS⟩ := hM3 q hq
      rw [(red_mem_mono A v0 inp sched q).2 hm hS]; rfl
    have hFromDec : ∀ m aSt aDec b tA,
        (cfgAt (redAlgo A v0) C0 sched m).proc p = .running (.run aSt aDec (.dec b) tA) →
        ∃ m' v, (cfgAt (redAlgo A v0) C0 sched m').decided p = some v := by
      intro m aSt aDec b tA hPm
      obtain ⟨m1, -, hs1, aSt1, aDec1, hP1⟩ := red_next_post_step A v0 C0 sched p (hF.1 p hp) hPm
      refine ⟨m1 + 1, Option.isSome_iff_exists.mp ?_⟩
      rw [cfgAt_succ, hs1, stepConfig_procStep_running _ _ hP1, redAlgo_step_eq]
      simp [redStep, execAction, writeOnce_isSome]
    have hFromRP : ∀ m aSt aDec j0 tA,
        (cfgAt (redAlgo A v0) C0 sched m).proc p = .running (.run aSt aDec (.readProp j0) tA) →
        ∃ m' v, (cfgAt (redAlgo A v0) C0 sched m').decided p = some v := by
      intro m aSt aDec j0 tA hPm
      obtain ⟨m1, -, hs1, aSt1, aDec1, hP1⟩ := red_next_post_step A v0 C0 sched p (hF.1 p hp) hPm
      have hP2 : (cfgAt (redAlgo A v0) C0 sched (m1 + 1)).proc p =
          .running (.run aSt1 aDec1 (.dec ((decProp ((cfgAt (redAlgo A v0) C0 sched m1).mem
            .prop j0)).getD false)) true) := by
        rw [cfgAt_succ, hs1, stepConfig_procStep_running _ _ hP1, redAlgo_step_eq]
        simp [redStep, execAction]
      exact hFromDec (m1 + 1) _ _ _ true hP2
    let collMeas : RedState n State V → ℕ
      | .run _ _ (.coll idx _) turnA => 2 * (n - idx) + if turnA then 1 else 0
      | _ => 0
    have hPhaseB : ∀ m0 aSt0 aDec0 tA0, M3 ≤ m0 →
        (cfgAt (redAlgo A v0) C0 sched m0).proc p =
          .running (.run aSt0 aDec0 (.coll 0 fun _ => none) tA0) →
        ∃ m' v, (cfgAt (redAlgo A v0) C0 sched m').decided p = some v := by
      intro m0 aSt0 aDec0 tA0 hm0 hP0
      obtain ⟨m', -, hG⟩ := eventually_of_measure (redAlgo A v0) C0 sched p (hF.1 p hp)
        (fun m => ∃ aSt aDec j0 tA,
          (cfgAt (redAlgo A v0) C0 sched m).proc p = .running (.run aSt aDec (.readProp j0) tA))
        (fun m s => M3 ≤ m ∧ ∃ aSt aDec idx acc tA, s = .run aSt aDec (.coll idx acc) tA ∧
          ∀ j : Fin n, j.val < idx → j ∈ correct → (acc j).isSome)
        collMeas
        (fun m m' s h ⟨hm, hq⟩ => ⟨le_trans hm h, hq⟩)
        (by
          rintro m s hs ⟨hm, aSt, aDec, idx, acc, tA, rfl, hacc⟩ hsm
          rw [cfgAt_succ, hsm]
          cases tA with
          | true =>
              obtain ⟨aSt', aDec', hP', -⟩ := red_step_turnA_true A v0 _ hs
              exact Or.inr ⟨.run aSt' aDec' (.coll idx acc) false, hP',
                ⟨by omega, aSt', aDec', idx, acc, false, rfl, hacc⟩,
                by simp only [collMeas, ↓reduceIte, Bool.false_eq_true]; omega⟩
          | false =>
              rw [stepConfig_procStep_running _ _ hs, redAlgo_step_eq]; dsimp only [redStep]
              by_cases hidx : idx < n
              · right; simp only [hidx, ↓reduceDIte]
                refine ⟨.run aSt aDec (.coll (idx + 1) (Function.update acc ⟨idx, hidx⟩
                  (decView ((cfgAt (redAlgo A v0) C0 sched m).mem .view ⟨idx, hidx⟩)))) true,
                  by simp [execAction], ⟨by omega, _, _, idx + 1, _, true, rfl, fun j hj hjc => ?_⟩,
                  by simp only [collMeas, ↓reduceIte, Bool.false_eq_true]; omega⟩
                by_cases hjx : j = ⟨idx, hidx⟩
                · subst hjx; simp only [Function.update_self]; exact hDecViewSome m hm _ hjc
                · rw [Function.update_of_ne hjx]
                  exact hacc j (by have : j.val ≠ idx := fun h => hjx (Fin.ext h); omega) hjc
              · left; simp only [hidx, ↓reduceDIte]
                have hc : n - 1 ≤ collCount acc := le_trans hcard (Finset.card_le_card fun j hj =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc j (by have := j.isLt; omega) hj⟩)
                obtain ⟨w, hb⟩ : ∃ w, bestUpTo acc n = some w := by
                  cases hb : bestUpTo acc n with
                  | some w => exact ⟨w, rfl⟩
                  | none =>
                      have h1 := bestUpTo_eq_none acc n hb p p.isLt
                      have h2 := hacc p (by have := p.isLt; omega) hp
                      rw [h1] at h2; cases h2
                obtain ⟨⟨ja, hja⟩, -⟩ := bestUpTo_spec acc n w hb
                have hvw := (hPostInv m p).1 aSt aDec idx acc false hs ja w hja
                have hwSize : n - k ≤ w.card := (hKISm m).2 ja w hvw
                obtain ⟨j0, hf, -⟩ := firstPid_of_nonempty (Finset.card_pos.mp (show 0 < w.card by omega))
                have hcn : collNext n acc = .readProp j0 := by simp [collNext, hc, hb, hf]
                rw [hcn]
                exact ⟨aSt, aDec, j0, true, by simp [execAction]⟩)
        _ m0 _ hP0 ⟨hm0, aSt0, aDec0, 0, _, tA0, rfl, fun j hj => absurd hj (by omega)⟩ rfl
      obtain ⟨aSt', aDec', j0, tA', hP'⟩ := hG
      exact hFromRP m' aSt' aDec' j0 tA' hP'
    obtain ⟨Sp, hSp⟩ := hM3 p hp
    rcases hBase M3 p with ⟨-, -, hVn, -⟩ | ⟨aSt, aDec, post, tA, hP, -, hOk⟩
    · rw [hVn] at hSp; cases hSp
    · cases post with
      | waitA => rw [hOk] at hSp; cases hSp
      | got _ => rw [hOk.2] at hSp; cases hSp
      | readProp j0 => exact hFromRP M3 aSt aDec j0 tA hP
      | dec b => exact hFromDec M3 aSt aDec b tA hP
      | fin =>
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hOk.2
          exact ⟨M3, v, hv⟩
      | coll idx acc =>
          obtain ⟨m', -, hG⟩ := eventually_of_measure (redAlgo A v0) C0 sched p (hF.1 p hp)
            (fun m => (∃ aSt' aDec' j0 tA',
              (cfgAt (redAlgo A v0) C0 sched m).proc p = .running (.run aSt' aDec' (.readProp j0) tA')) ∨
              (M3 ≤ m ∧ ∃ aSt' aDec' tA',
                (cfgAt (redAlgo A v0) C0 sched m).proc p =
                  .running (.run aSt' aDec' (.coll 0 fun _ => none) tA')))
            (fun m s => M3 ≤ m ∧ ∃ aSt' aDec' idx' acc' tA', s = .run aSt' aDec' (.coll idx' acc') tA')
            collMeas
            (fun m m' s h ⟨hm, hq⟩ => ⟨le_trans hm h, hq⟩)
            (by
              rintro m s hs ⟨hm, aSt', aDec', idx', acc', tA', rfl⟩ hsm
              rw [cfgAt_succ, hsm]
              cases tA' with
              | true =>
                  obtain ⟨aSt2, aDec2, hP2, -⟩ := red_step_turnA_true A v0 _ hs
                  exact Or.inr ⟨.run aSt2 aDec2 (.coll idx' acc') false, hP2,
                    ⟨by omega, aSt2, aDec2, idx', acc', false, rfl⟩,
                    by simp only [collMeas, ↓reduceIte, Bool.false_eq_true]; omega⟩
              | false =>
                  rw [stepConfig_procStep_running _ _ hs, redAlgo_step_eq]; dsimp only [redStep]
                  by_cases hidx : idx' < n
                  · right; simp only [hidx, ↓reduceDIte]
                    exact ⟨.run aSt' aDec' (.coll (idx' + 1) (Function.update acc' ⟨idx', hidx⟩
                      (decView ((cfgAt (redAlgo A v0) C0 sched m).mem .view ⟨idx', hidx⟩)))) true,
                      by simp [execAction], ⟨by omega, _, _, idx' + 1, _, true, rfl⟩,
                      by simp only [collMeas, ↓reduceIte, Bool.false_eq_true]; omega⟩
                  · left; simp only [hidx, ↓reduceDIte]
                    rcases collNext_cases acc' with ⟨j0, _, hcn, -⟩ | hcn <;> rw [hcn]
                    · exact Or.inl ⟨aSt', aDec', j0, true, by simp [execAction]⟩
                    · exact Or.inr ⟨by omega, aSt', aDec', true, by simp [execAction]⟩)
            _ M3 _ hP ⟨le_rfl, aSt, aDec, idx, acc, tA, rfl⟩ rfl
          rcases hG with ⟨aSt', aDec', j0, tA', hP'⟩ | ⟨hm', aSt', aDec', tA', hP'⟩
          · exact hFromRP m' aSt' aDec' j0 tA' hP'
          · exact hPhaseB m' aSt' aDec' tA' hm' hP'
  · -- Validity of `redAlgo`.
    intro i b hb
    obtain ⟨_, j0, -, -, rfl⟩ := (hPostInv m i).2.2.2 b hb
    exact ⟨j0, rfl⟩
  · -- 1-Agreement (`ConsAgreement`) via `theorem4_core` at `t = 1`, `k < n - 1`.
    rw [← consAgreement_iff_agreement_one]
    intro i j bi bj hbi hbj
    obtain ⟨wi, ji, hwi, hfi, rfl⟩ := (hPostInv m i).2.2.2 bi hbi
    obtain ⟨wj, jj, hwj, hfj, rfl⟩ := (hPostInv m j).2.2.2 bj hbj
    have hcard1 : ({wi, wj} : Finset (Finset (Fin n × V))).card ≤ 1 := by
      have hT4 := theorem4_core hn2 (hKISm m) ({wi, wj} : Finset _) fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hwi
        · exact hwj
      rw [Nat.max_eq_left (by omega)] at hT4; exact hT4
    have hweq : wi = wj := by by_contra hne'; have := Finset.card_pair hne'; omega
    subst hweq; rw [hfi] at hfj; cases Option.some.inj hfj; rfl

end RedProof

end Reduction

section Theorem3

variable {n t k : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
  {OIn OOut : OId → Type} {State V : Type}

/-- Monotonicity of `ImplementsKIS` in the resilience parameter: any `t`-resilient `k`-IS
implementation is automatically `t'`-resilient for every `t' ≤ t`. -/
theorem implementsKIS_of_le_t {t' : ℕ} (htt : t' ≤ t)
    {A : CARWAlgo n RId RVal OId OIn OOut State V (Finset (Fin n × V))}
    {O : OracleSpec n OId OIn OOut} (h : ImplementsKIS A O t k) :
    ImplementsKIS A O t' k :=
  fun inp correct sched hcard hV hF => h inp correct sched (by omega) hV hF

/-- **Theorem 3 (`Section 3.2`, combined):** For every `1 ≤ t < n` and `k < n - 1`, it is
impossible to implement a `t`-resilient `k`-IS object in pure asynchronous SWMR read/write
memory (`CARW_{n,t}`, `OId = Empty`).

- When `k < t`, impossibility holds by `theorem2_k_lt_t_impossible` (even with arbitrary oracles).
- When `1 ≤ t ≤ k < n - 1`, any `t`-resilient implementation is `1`-resilient; composing it with
  Algorithm 1 post-processing (`redAlgo`) yields a `1`-resilient binary consensus algorithm in pure
  SWMR registers, contradicting Loui–Abu-Amara (`no_swmr_consensus_ge2`). -/
theorem theorem3_kIS_impossible_pure_swmr [Nonempty V] (ht1 : 1 ≤ t) (htn : t < n) (hk : k < n - 1)
    (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) :
    ¬ ImplementsKIS A (emptyOracleSpec n) t k := by
  classical
  by_cases hkt : k < t
  · exact theorem2_k_lt_t_impossible hkt htn A (emptyOracleSpec n)
  · intro hImpl
    have h1 : ImplementsKIS A (emptyOracleSpec n) 1 k := implementsKIS_of_le_t ht1 hImpl
    let v0 : V := Classical.arbitrary V
    have hCons : SolvesConsensus (redAlgo A v0) (emptyOracleSpec n) 1 :=
      redAlgo_solvesConsensus A v0 hk h1
    exact no_swmr_consensus_ge2 (v0 := false) (v1 := true) (by omega) Bool.false_ne_true hCons

/-- **Theorem 3 (`Section 3.2`, `1 ≤ t ≤ k < n - 1` form):** Direct specialization to the regime
`1 ≤ t ≤ k < n - 1` stated in Theorem 3 of Delporte et al. (2022). -/
theorem theorem3_kIS_t_le_k_impossible [Nonempty V] (ht1 : 1 ≤ t) (htk : t ≤ k) (hk : k < n - 1)
    (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))) :
    ¬ ImplementsKIS A (emptyOracleSpec n) t k :=
  theorem3_kIS_impossible_pure_swmr ht1 (by omega) hk A

end Theorem3

end PNP.DelporteFRR22ImpossibilityTheorem
