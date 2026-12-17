/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DelporteFRR22KISModelCore

/-!
# Borowsky–Gafni (1993) Wait-Free Immediate Snapshot on SWMR Registers (Delporte et al. 2022)

The `0`-black-box wait-free Immediate Snapshot (`IS`) algorithm of Borowsky and Gafni, which the
proofs of Delporte et al. 2022 use as a building block:
- Carole Delporte, Hugues Fauconnier, Sergio Rajsbaum, and Michel Raynal,
  *"$t$-Resilient $k$-Immediate Snapshot and its Relation with Agreement Problems"*
  (`arXiv:2010.00096v1`), *Information and Computation* **285**, Art. 104815, 2022,
  `doi:10.1016/j.ic.2021.104815`.
- Elizabeth Borowsky and Eli Gafni, *"Immediate atomic snapshots and fast renaming"*,
  *PODC 1993*, `doi:10.1145/164051.164056`.

## Algorithm

Each `IS` object owns three SWMR arrays `VAL[0..n-1]`, `LEVEL[0..n-1]` (initially `n + 1`), and
`OUT[0..n-1]`. A process `p` invoking the object with value `v`:
1. writes `VAL[p] := v` and sets `lvl := n`;
2. writes `LEVEL[p] := lvl`;
3. reads `LEVEL[0..n-1]` one register at a time into `snap`, and lets
   `W := {j | snap j ≤ lvl}`;
4. if `|W| ≥ lvl` (or `lvl ≤ 1`), reads `VAL[j]` for every `j` and returns
   `{(j, VAL[j]) | j ∈ W}`, publishing it in `OUT[p]`; otherwise sets `lvl := lvl - 1` and goes
   back to step 2.

The level scan uses plain sequential reads (a *collect*), not an atomic snapshot.

## Main Contents

1. **Generic step characterization** (`execAction`, `stepConfig_procStep_running`,
   `stepConfig_oracleStep_waiting`): how one event changes a `CARW_{n,t}` configuration.
2. **Register-snapshot semantics** (`BGPh`, `BGSnap`, `bgStepP`, `bgInvoke`): the algorithm
   phrased as transitions on the per-object register snapshot.
3. **Correctness invariant** (`BGInv`, `bgInv_stepP`, `bgInv_invoke`): the inductive invariant,
   including the level-counting bound `|{q | LEVEL[q] ≤ M}| ≤ M` (`BGInv.card_spec`).
4. **`IS` safety** (`bgInv_isValidIS`): every reachable snapshot induces a valid `IS` run.
5. **Wait-freedom measure** (`bgMeasure`, `bgMeasure_stepP_lt`): each own step strictly
   decreases a natural-number measure until the invocation returns.
-/

set_option autoImplicit false

namespace PNP.DelporteFRR22BorowskyGafniIS

open PNP.DelporteFRR22KISModelCore

/-! ## Section 1: Generic Step Characterization -/

section Generic

variable {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
  {OIn OOut : OId → Type} {State In Out : Type}

/-- Configuration reached when the running process `p` performs the atomic action `act`
(mirrors the `.procStep` branch of `stepConfig`). -/
def execAction (C : CARWConfig n RId RVal OId OIn OOut State Out) (p : Fin n) :
    Action n RId RVal OId OIn OOut State Out → CARWConfig n RId RVal OId OIn OOut State Out
  | .readSWMR r target cont =>
      { C with proc := fun q => if q = p then .running (cont (C.mem r target)) else C.proc q }
  | .writeSWMR r val next =>
      { C with
        mem := fun r' q => if r' = r ∧ q = p then val else C.mem r' q
        proc := fun q => if q = p then .running next else C.proc q }
  | .invokeOracle oid arg cont =>
      if (C.oracle oid).invoked p = none then
        { C with
          proc := fun q => if q = p then .waiting oid arg cont else C.proc q
          oracle := fun o =>
            if hO : o = oid then hO ▸ (C.oracle oid).withInvoked p arg else C.oracle o }
      else
        { C with proc := fun q => if q = p then .halted else C.proc q }
  | .decide out next =>
      { C with
        decided := fun q => if q = p then writeOnce (C.decided p) out else C.decided q
        proc := fun q => if q = p then .running next else C.proc q }
  | .localStep next =>
      { C with proc := fun q => if q = p then .running next else C.proc q }
  | .done =>
      { C with proc := fun q => if q = p then .halted else C.proc q }

/-- A `procStep p` of a running process executes its next action via `execAction`. -/
theorem stepConfig_procStep_running (B : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out) {p : Fin n} {s : State}
    (h : C.proc p = .running s) :
    stepConfig B C (.procStep p) = execAction C p (B.step p s) := by
  simp only [stepConfig, h]
  generalize B.step p s = act
  cases act <;> rfl

/-- A `procStep p` of a waiting or halted process leaves the configuration unchanged. -/
theorem stepConfig_procStep_of_not_running (B : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out) {p : Fin n}
    (h : ∀ s, C.proc p ≠ .running s) :
    stepConfig B C (.procStep p) = C := by
  simp only [stepConfig]
  generalize hP : C.proc p = st
  cases st with
  | running s => exact absurd hP (h s)
  | waiting _ _ _ => rfl
  | halted => rfl

/-- An `oracleStep o p out` delivered to a process waiting on `o` resumes it with `k out` and
records the response. -/
theorem stepConfig_oracleStep_waiting (B : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out) {p : Fin n} {o : OId} {arg : OIn o}
    {k : OOut o → State} (h : C.proc p = .waiting o arg k) (out : OOut o) :
    stepConfig B C (.oracleStep o p out) =
      { C with
        proc := fun q => if q = p then .running (k out) else C.proc q
        oracle := fun o' =>
          if hO : o' = o then hO ▸ (C.oracle o).withResp p out else C.oracle o' } := by
  simp only [stepConfig, h, ↓reduceDIte]

/-- An `oracleStep o p out` is a no-op unless `p` is waiting on `o`. -/
theorem stepConfig_oracleStep_of_not_waiting (B : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out) {p : Fin n} {o : OId} (out : OOut o)
    (h : ∀ arg k, C.proc p ≠ .waiting o arg k) :
    stepConfig B C (.oracleStep o p out) = C := by
  simp only [stepConfig]
  generalize hP : C.proc p = st
  cases st with
  | running _ => rfl
  | halted => rfl
  | waiting o' arg k =>
      dsimp only
      split_ifs with hEq
      · subst hEq; exact absurd hP (h arg k)
      · rfl

/-- Generic invariant transfer for waiting statuses: if every oracle invocation issued by `B`
carries a continuation satisfying `P`, then one more step keeps every `.waiting` status
satisfying `P`. -/
theorem stepConfig_waiting_inv (B : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (P : (o : OId) → (OOut o → State) → Prop)
    (hB : ∀ p s o arg k, B.step p s = .invokeOracle o arg k → P o k)
    (C : CARWConfig n RId RVal OId OIn OOut State Out)
    (hC : ∀ p o arg k, C.proc p = .waiting o arg k → P o k) (e : StepEvent n OId OOut) :
    ∀ p o arg k, (stepConfig B C e).proc p = .waiting o arg k → P o k := by
  intro p o arg k h
  by_cases hAct : e.actor = p
  · cases e with
    | procStep p0 =>
        dsimp only [StepEvent.actor] at hAct; subst hAct
        by_cases hr : ∃ s, C.proc p0 = .running s
        · obtain ⟨s, hs⟩ := hr
          rw [stepConfig_procStep_running B C hs] at h
          generalize hAct' : B.step p0 s = act at h
          cases act with
          | invokeOracle o' arg' k' =>
              dsimp only [execAction] at h
              split_ifs at h
              · simp only [↓reduceIte, ProcStatus.waiting.injEq] at h
                obtain ⟨rfl, -, hk⟩ := h
                exact eq_of_heq hk ▸ hB p0 s o' arg' k' hAct'
              · simp at h
          | _ => simp [execAction] at h
        · simp only [not_exists] at hr
          rw [stepConfig_procStep_of_not_running B C hr] at h
          exact hC p0 o arg k h
    | oracleStep o0 p0 out0 =>
        dsimp only [StepEvent.actor] at hAct; subst hAct
        by_cases hw : ∃ arg' k', C.proc p0 = .waiting o0 arg' k'
        · obtain ⟨arg', k', hk⟩ := hw
          rw [stepConfig_oracleStep_waiting B C hk] at h
          simp at h
        · simp only [not_exists] at hw
          rw [stepConfig_oracleStep_of_not_waiting B C out0 hw] at h
          exact hC p0 o arg k h
  · rw [stepConfig_proc_of_ne B C e hAct] at h
    exact hC p o arg k h

end Generic

/-! ## Section 2: Borowsky–Gafni Phases on Register Snapshots -/

/-- Program counter of a process inside one Borowsky–Gafni `IS` invocation. -/
inductive BGPh (n : ℕ) (V : Type) where
  -- Step 1: write the input value to `VAL[self]`.
  | writeVal
  -- Step 2: write the current level `lvl` to `LEVEL[self]`.
  | writeLvl (lvl : ℕ)
  -- Step 3: collect `LEVEL[0..n-1]`; `idx` is the next index, `snap` holds the values read.
  | readLvl (lvl idx : ℕ) (snap : Fin n → ℕ)
  -- Step 4: collect `VAL[0..n-1]` for the returned set `W`; `snapV` holds the values read.
  | readVal (W : Finset (Fin n)) (idx : ℕ) (snapV : Fin n → Option V)

/-- Per-object register snapshot of the Borowsky–Gafni algorithm: the `VAL`, `LEVEL`, and
`OUT` arrays together with each process's current phase (`none` when not inside the object). -/
@[ext]
structure BGSnap (n : ℕ) (V : Type) where
  -- `VAL[q]`: the input value written by `q`, if any.
  val : Fin n → Option V
  -- `LEVEL[q]`: the current level of `q` (`n + 1` before its first level write).
  lvl : Fin n → ℕ
  -- `OUT[q]`: the view returned to `q`, if any.
  out : Fin n → Option (Finset (Fin n × V))
  -- Current input value and phase of `q`, or `none` when `q` is not inside the object.
  phase : Fin n → Option (V × BGPh n V)

/-- Snapshot before any invocation. -/
def BGSnap.init (n : ℕ) (V : Type) : BGSnap n V where
  val := fun _ => none
  lvl := fun _ => n + 1
  out := fun _ => none
  phase := fun _ => none

/-- Processes whose collected level is at most `lvl` (the set `W` of step 3). -/
def bgWin {n : ℕ} (snap : Fin n → ℕ) (lvl : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => snap j ≤ lvl

/-- View returned from the set `W` and the collected values `snapV` (step 4). -/
def bgViewOf {n : ℕ} {V : Type} [DecidableEq V] (v : V) (W : Finset (Fin n))
    (snapV : Fin n → Option V) :
    Finset (Fin n × V) :=
  (W.filter fun j => (snapV j).isSome).image fun j => (j, (snapV j).getD v)

/-- Decision at the end of a level collect: return with `W` or descend one level. -/
def bgDecide {n : ℕ} {V : Type} (lvl : ℕ) (snap : Fin n → ℕ) : BGPh n V :=
  if lvl ≤ (bgWin snap lvl).card ∨ lvl ≤ 1 then .readVal (bgWin snap lvl) 0 (fun _ => none)
  else .writeLvl (lvl - 1)

/-- One step of process `p` inside the object, acting on the register snapshot. -/
def bgStepP {n : ℕ} {V : Type} [DecidableEq V] (s : BGSnap n V) (p : Fin n) : BGSnap n V :=
  match s.phase p with
  | none => s
  | some (v, .writeVal) =>
      { s with
        val := Function.update s.val p (some v)
        phase := Function.update s.phase p (some (v, .writeLvl n)) }
  | some (v, .writeLvl lvl) =>
      { s with
        lvl := Function.update s.lvl p lvl
        phase := Function.update s.phase p (some (v, .readLvl lvl 0 (fun _ => n + 1))) }
  | some (v, .readLvl lvl idx snap) =>
      if h : idx < n then
        { s with
          phase := Function.update s.phase p
            (some (v, .readLvl lvl (idx + 1) (Function.update snap ⟨idx, h⟩ (s.lvl ⟨idx, h⟩)))) }
      else
        { s with phase := Function.update s.phase p (some (v, bgDecide lvl snap)) }
  | some (v, .readVal W idx snapV) =>
      if h : idx < n then
        { s with
          phase := Function.update s.phase p
            (some (v, .readVal W (idx + 1) (Function.update snapV ⟨idx, h⟩ (s.val ⟨idx, h⟩)))) }
      else
        { s with
          out := Function.update s.out p (some (bgViewOf v W snapV))
          phase := Function.update s.phase p none }

/-- Invocation of the object by process `p` with input `v`. -/
def bgInvoke {n : ℕ} {V : Type} (s : BGSnap n V) (p : Fin n) (v : V) : BGSnap n V :=
  { s with phase := Function.update s.phase p (some (v, .writeVal)) }

/-- Processes whose current level is at most `L`. -/
def bgR {n : ℕ} {V : Type} (s : BGSnap n V) (L : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => s.lvl j ≤ L

/-- Level written by a pending `writeLvl` phase, if any. -/
def phaseWriteLvl {n : ℕ} {V : Type} : Option (V × BGPh n V) → Option ℕ
  | some (_, .writeLvl l) => some l
  | _ => none

/-- Processes that already failed the level-`M` test: their level is below `M`, or they are
about to write level `M - 1`. -/
def bgFailed {n : ℕ} {V : Type} (s : BGSnap n V) (M : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => s.lvl j < M ∨ phaseWriteLvl (s.phase j) = some (M - 1)

/-! ## Section 3: The Borowsky–Gafni Correctness Invariant -/

section Invariant

variable {n : ℕ} {V : Type}

/-- Inductive invariant of the Borowsky–Gafni algorithm on one object's register snapshot.

The key field is `card_spec`: at most `M` processes ever have level `≤ M`, and when exactly `M`
do, one of them (the last to arrive) has not failed the level-`M` test and, while it is still
collecting levels, has already seen or will see every one of them. -/
structure BGInv (s : BGSnap n V) : Prop where
  -- Levels lie in `[1, n + 1]`.
  lvl_le : ∀ q, s.lvl q ≤ n + 1
  -- Levels are positive.
  lvl_pos : ∀ q, 1 ≤ s.lvl q
  -- A process with a written level has already written its value.
  lvl_val : ∀ q, s.lvl q ≤ n → (s.val q).isSome
  -- A process outside the object has either never entered it or has returned.
  idle_spec : ∀ q, s.phase q = none →
    (s.val q = none ∧ s.lvl q = n + 1 ∧ s.out q = none) ∨ (s.out q).isSome
  -- Registers of a process about to write its value.
  writeVal_spec : ∀ q v, s.phase q = some (v, .writeVal) →
    s.val q = none ∧ s.lvl q = n + 1 ∧ s.out q = none
  -- Registers of a process about to write level `lvl`.
  writeLvl_spec : ∀ q v lvl, s.phase q = some (v, .writeLvl lvl) →
    s.val q = some v ∧ 1 ≤ lvl ∧ lvl ≤ n ∧ s.lvl q = lvl + 1 ∧ s.out q = none
  -- Registers and collected levels of a process collecting levels at level `lvl`.
  readLvl_spec : ∀ q v lvl idx snap, s.phase q = some (v, .readLvl lvl idx snap) →
    s.val q = some v ∧ lvl ≤ n ∧ idx ≤ n ∧ s.lvl q = lvl ∧ s.out q = none ∧
    ∀ j : Fin n, j.val < idx → s.lvl j ≤ snap j ∧ (j = q → snap j = lvl)
  -- A process collecting values returns exactly the (frozen) set of level-`≤ lvl` processes.
  readVal_spec : ∀ q v W idx snapV, s.phase q = some (v, .readVal W idx snapV) →
    s.val q = some v ∧ s.out q = none ∧ s.lvl q ≤ n ∧ W = bgR s (s.lvl q) ∧
    (bgR s (s.lvl q)).card = s.lvl q ∧ ∀ j ∈ W, j.val < idx → snapV j = s.val j
  -- A returned view consists of the values of all processes at level `≤` the caller's level.
  out_spec : ∀ q S, s.out q = some S →
    s.phase q = none ∧ s.lvl q ≤ n ∧ (bgR s (s.lvl q)).card = s.lvl q ∧
    ∀ j w, (j, w) ∈ S ↔ s.lvl j ≤ s.lvl q ∧ s.val j = some w
  -- Level counting (see the structure docstring).
  card_spec : ∀ M, 1 ≤ M → M ≤ n → (bgR s M).card ≤ M ∧
    ((bgR s M).card = M → ∃ p, s.lvl p = M ∧ phaseWriteLvl (s.phase p) ≠ some (M - 1) ∧
      ∀ v lvl idx snap, s.phase p = some (v, .readLvl lvl idx snap) →
        ∀ j, s.lvl j ≤ M → j.val < idx → snap j ≤ M)

/-- A pending level write comes from a `writeLvl` phase. -/
theorem phaseWriteLvl_eq_some {ph : Option (V × BGPh n V)} {l : ℕ}
    (h : phaseWriteLvl ph = some l) : ∃ v, ph = some (v, .writeLvl l) := by
  rcases ph with _ | ⟨v, _ | l' | _ | _⟩ <;> simp [phaseWriteLvl] at h
  exact ⟨v, by rw [h]⟩

/-- Membership in a level set. -/
theorem mem_bgR {s : BGSnap n V} {L : ℕ} {j : Fin n} : j ∈ bgR s L ↔ s.lvl j ≤ L := by
  simp [bgR]

/-- The initial snapshot satisfies the invariant. -/
theorem bgInv_init : BGInv (BGSnap.init n V) := by
  have hR : ∀ M, M ≤ n → bgR (BGSnap.init n V) M = ∅ := by
    intro M hM
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_bgR] at hj
    simp only [BGSnap.init] at hj
    omega
  refine ⟨fun _ => le_rfl, fun _ => by simp [BGSnap.init], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; simp only [BGSnap.init] at hq; omega
  · intro q _; left; simp [BGSnap.init]
  · intro q v hq; simp [BGSnap.init] at hq
  · intro q v lvl hq; simp [BGSnap.init] at hq
  · intro q v lvl idx snap hq; simp [BGSnap.init] at hq
  · intro q v W idx snapV hq; simp [BGSnap.init] at hq
  · intro q S hq; simp [BGSnap.init] at hq
  · intro M h1 h2
    rw [hR M h2]
    refine ⟨by simp, fun h => ?_⟩
    simp at h; omega

/-- At most `M - 1` processes have failed the level-`M` test. -/
theorem bgFailed_card {s : BGSnap n V} (hI : BGInv s) {M : ℕ} (h1 : 1 ≤ M) (h2 : M ≤ n) :
    (bgFailed s M).card ≤ M - 1 := by
  have hSub : bgFailed s M ⊆ bgR s M := by
    intro j hj
    simp only [bgFailed, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [mem_bgR]
    rcases hj with h | h
    · omega
    · obtain ⟨v, hv⟩ := phaseWriteLvl_eq_some h
      have := hI.writeLvl_spec j v (M - 1) hv
      omega
  obtain ⟨hLe, hEq⟩ := hI.card_spec M h1 h2
  by_cases hc : (bgR s M).card = M
  · obtain ⟨p, hp, hpW, -⟩ := hEq hc
    have hpR : p ∈ bgR s M := mem_bgR.mpr (by omega)
    have hpF : p ∉ bgFailed s M := by
      simp only [bgFailed, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      exact ⟨by omega, hpW⟩
    have hSub' : bgFailed s M ⊆ (bgR s M).erase p := fun j hj =>
      Finset.mem_erase.mpr ⟨fun h => hpF (h ▸ hj), hSub hj⟩
    have := Finset.card_le_card hSub'
    rw [Finset.card_erase_of_mem hpR] at this
    omega
  · have := Finset.card_le_card hSub
    omega

/-- Step `writeVal` preserves the invariant. -/
theorem bgInv_stepP_writeVal [DecidableEq V] {s : BGSnap n V} {p : Fin n} {v : V} (hI : BGInv s)
    (h : s.phase p = some (v, .writeVal)) : BGInv (bgStepP s p) := by
  have hs : bgStepP s p = { s with
      val := Function.update s.val p (some v)
      phase := Function.update s.phase p (some (v, .writeLvl n)) } := by
    simp only [bgStepP, h]
  rw [hs]
  obtain ⟨hV0, hL0, hO0⟩ := hI.writeVal_spec p v h
  have hpR : ∀ L, L ≤ n → p ∉ bgR s L := by
    intro L hL; rw [mem_bgR]; omega
  refine ⟨hI.lvl_le, hI.lvl_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases eq_or_ne q p with rfl | hqp
    · simp
    · simpa [Function.update_of_ne hqp] using hI.lvl_val q hq
  · intro q hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq ⊢; exact hI.idle_spec q hq
  · intro q v' hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq ⊢; exact hI.writeVal_spec q v' hq
  · intro q v' lvl hq
    rcases eq_or_ne q p with rfl | hqp
    · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq, BGPh.writeLvl.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      have := q.isLt
      exact ⟨by simp, by omega, le_rfl, hL0, hO0⟩
    · simp only [Function.update_of_ne hqp] at hq ⊢; exact hI.writeLvl_spec q v' lvl hq
  · intro q v' lvl idx snap hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq ⊢; exact hI.readLvl_spec q v' lvl idx snap hq
  · intro q v' W idx snapV hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI.readVal_spec q v' W idx snapV hq
      refine ⟨by simpa [Function.update_of_ne hqp] using h1, h2, h3, h4, h5, ?_⟩
      intro j hj hjx
      have hjp : j ≠ p := by rintro rfl; exact hpR _ h3 (h4 ▸ hj)
      simpa [Function.update_of_ne hjp] using h6 j hj hjx
  · intro q S hq
    have hqp : q ≠ p := by rintro rfl; rw [hO0] at hq; cases hq
    obtain ⟨h1, h2, h3, h4⟩ := hI.out_spec q S hq
    refine ⟨by simpa [Function.update_of_ne hqp] using h1, h2, h3, ?_⟩
    intro j w
    rcases eq_or_ne j p with rfl | hjp
    · have := h4 j w
      simp only [Function.update_self]
      constructor
      · intro hm; have := (this.mp hm).1; omega
      · intro hm; omega
    · simpa [Function.update_of_ne hjp] using h4 j w
  · intro M h1 h2
    refine ⟨(hI.card_spec M h1 h2).1, fun hc => ?_⟩
    obtain ⟨p', hp', hpW, hpR'⟩ := (hI.card_spec M h1 h2).2 hc
    have hne : p' ≠ p := by rintro rfl; omega
    refine ⟨p', hp', ?_, ?_⟩
    · simpa [Function.update_of_ne hne] using hpW
    · intro v' lvl idx snap hph
      simp only [Function.update_of_ne hne] at hph
      exact hpR' v' lvl idx snap hph

/-- Step `writeLvl L` preserves the invariant. The writer joins `bgR s L` and no other level
set; the bound on `bgR s L` comes from the bound on processes that failed the level-`(L + 1)`
test (`bgFailed_card`). -/
theorem bgInv_stepP_writeLvl [DecidableEq V] {s : BGSnap n V} {p : Fin n} {v : V} {L : ℕ}
    (hI : BGInv s) (h : s.phase p = some (v, .writeLvl L)) : BGInv (bgStepP s p) := by
  have hs : bgStepP s p = { s with
      lvl := Function.update s.lvl p L
      phase := Function.update s.phase p (some (v, .readLvl L 0 (fun _ => n + 1))) } := by
    simp only [bgStepP, h]
  rw [hs]
  set s' : BGSnap n V := { s with
      lvl := Function.update s.lvl p L
      phase := Function.update s.phase p (some (v, .readLvl L 0 (fun _ => n + 1))) } with hs'
  obtain ⟨hV0, hL1, hLn, hLp, hO0⟩ := hI.writeLvl_spec p v L h
  have hLvlIff : ∀ M j, M ≠ L → (s'.lvl j ≤ M ↔ s.lvl j ≤ M) := by
    intro M j hM
    rcases eq_or_ne j p with rfl | hjp
    · simp only [hs', Function.update_self, hLp]; omega
    · simp only [hs', Function.update_of_ne hjp]
  have hR : ∀ M, M ≠ L → bgR s' M = bgR s M := by
    intro M hM; ext j; rw [mem_bgR, mem_bgR]; exact hLvlIff M j hM
  have hRL : bgR s' L = insert p (bgR s L) := by
    ext j; rw [Finset.mem_insert, mem_bgR, mem_bgR]
    rcases eq_or_ne j p with rfl | hjp
    · simp [hs']
    · simp [hs', hjp]
  have hpRL : p ∉ bgR s L := by rw [mem_bgR]; omega
  have hCardL : (bgR s' L).card ≤ L := by
    by_cases hLn' : L = n
    · subst hLn'
      calc (bgR s' L).card ≤ Fintype.card (Fin L) := Finset.card_le_univ _
        _ = L := Fintype.card_fin L
    · have hSub : bgR s' L ⊆ bgFailed s (L + 1) := by
        intro j hj
        rw [hRL, Finset.mem_insert] at hj
        simp only [bgFailed, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | hj
        · right; rw [h]; simp [phaseWriteLvl]
        · left; rw [mem_bgR] at hj; omega
      have := Finset.card_le_card hSub
      have := bgFailed_card hI (M := L + 1) (by omega) (by omega)
      omega
  have hCard' : ∀ M, 1 ≤ M → M ≤ n → (bgR s' M).card ≤ M := by
    intro M h1 h2
    by_cases hM : M = L
    · subst hM; exact hCardL
    · rw [hR M hM]; exact (hI.card_spec M h1 h2).1
  have hNotFull : (bgR s L).card ≠ L := by
    intro hc
    have := hCardL
    rw [hRL, Finset.card_insert_of_notMem hpRL] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rcases eq_or_ne q p with rfl | hqp
    · simp [hs']; omega
    · simpa [hs', Function.update_of_ne hqp] using hI.lvl_le q
  · intro q
    rcases eq_or_ne q p with rfl | hqp
    · simp [hs']; omega
    · simpa [hs', Function.update_of_ne hqp] using hI.lvl_pos q
  · intro q hq
    rcases eq_or_ne q p with rfl | hqp
    · simp [hs', hV0]
    · simp only [hs', Function.update_of_ne hqp] at hq ⊢; exact hI.lvl_val q hq
  · intro q hq
    rcases eq_or_ne q p with rfl | hqp
    · simp [hs'] at hq
    · simp only [hs', Function.update_of_ne hqp] at hq ⊢; exact hI.idle_spec q hq
  · intro q v' hq
    rcases eq_or_ne q p with rfl | hqp
    · simp [hs'] at hq
    · simp only [hs', Function.update_of_ne hqp] at hq ⊢; exact hI.writeVal_spec q v' hq
  · intro q v' lvl hq
    rcases eq_or_ne q p with rfl | hqp
    · simp [hs'] at hq
    · simp only [hs', Function.update_of_ne hqp] at hq ⊢; exact hI.writeLvl_spec q v' lvl hq
  · intro q v' lvl idx snap hq
    rcases eq_or_ne q p with rfl | hqp
    · simp only [hs', Function.update_self, Option.some.injEq, Prod.mk.injEq,
        BGPh.readLvl.injEq] at hq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
      refine ⟨hV0, hLn, Nat.zero_le _, by simp [hs'], hO0, ?_⟩
      intro j hj; exact absurd hj (Nat.not_lt_zero _)
    · simp only [hs', Function.update_of_ne hqp] at hq ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI.readLvl_spec q v' lvl idx snap hq
      refine ⟨h1, h2, h3, h4, h5, ?_⟩
      intro j hj
      obtain ⟨h7, h8⟩ := h6 j hj
      refine ⟨?_, h8⟩
      rcases eq_or_ne j p with rfl | hjp
      · simp only [Function.update_self]; omega
      · simpa [Function.update_of_ne hjp] using h7
  · intro q v' W idx snapV hq
    rcases eq_or_ne q p with rfl | hqp
    · simp [hs'] at hq
    · simp only [hs', Function.update_of_ne hqp] at hq
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI.readVal_spec q v' W idx snapV hq
      have hqL : s.lvl q ≠ L := by intro hq'; rw [hq'] at h5; exact hNotFull h5
      have hlq : s'.lvl q = s.lvl q := by simp [hs', Function.update_of_ne hqp]
      refine ⟨h1, h2, by rw [hlq]; exact h3, by rw [hlq, hR _ hqL]; exact h4,
        by rw [hlq, hR _ hqL]; exact h5, h6⟩
  · intro q S hq
    change s.out q = some S at hq
    have hqp : q ≠ p := by rintro rfl; rw [hO0] at hq; cases hq
    obtain ⟨h1, h2, h3, h4⟩ := hI.out_spec q S hq
    have hqL : s.lvl q ≠ L := by intro hq'; rw [hq'] at h3; exact hNotFull h3
    have hlq : s'.lvl q = s.lvl q := by simp [hs', Function.update_of_ne hqp]
    refine ⟨by simpa [hs', Function.update_of_ne hqp] using h1, by rw [hlq]; exact h2,
      by rw [hlq, hR _ hqL]; exact h3, ?_⟩
    intro j w
    rw [hlq, hLvlIff _ j hqL]
    exact h4 j w
  · intro M h1 h2
    refine ⟨hCard' M h1 h2, fun hc => ?_⟩
    by_cases hM : M = L
    · subst hM
      refine ⟨p, by simp [hs'], by simp [hs', phaseWriteLvl], ?_⟩
      intro v' lvl idx snap hph j _ hj
      simp only [hs', Function.update_self, Option.some.injEq, Prod.mk.injEq,
        BGPh.readLvl.injEq] at hph
      obtain ⟨-, -, rfl, -⟩ := hph
      exact absurd hj (Nat.not_lt_zero _)
    · rw [hR M hM] at hc
      obtain ⟨p', hp', hpW, hpR'⟩ := (hI.card_spec M h1 h2).2 hc
      have hne : p' ≠ p := by
        rintro rfl
        apply hpW
        rw [h]
        simp only [phaseWriteLvl, Option.some.injEq]
        omega
      refine ⟨p', by simpa [hs', Function.update_of_ne hne] using hp',
        by simpa [hs', Function.update_of_ne hne] using hpW, ?_⟩
      intro v' lvl idx snap hph j hj hjx
      simp only [hs', Function.update_of_ne hne] at hph
      exact hpR' v' lvl idx snap hph j ((hLvlIff M j hM).mp hj) hjx

/-- Step "read `LEVEL[idx]`" preserves the invariant. -/
theorem bgInv_stepP_readLvl_lt [DecidableEq V] {s : BGSnap n V} {p : Fin n} {v : V}
    {L idx : ℕ} {snap : Fin n → ℕ} (hI : BGInv s) (h : s.phase p = some (v, .readLvl L idx snap))
    (hidx : idx < n) : BGInv (bgStepP s p) := by
  have hs : bgStepP s p = { s with
      phase := Function.update s.phase p (some (v, .readLvl L (idx + 1)
        (Function.update snap ⟨idx, hidx⟩ (s.lvl ⟨idx, hidx⟩)))) } := by
    simp only [bgStepP, h, hidx, ↓reduceDIte]
  rw [hs]
  set snap' := Function.update snap ⟨idx, hidx⟩ (s.lvl ⟨idx, hidx⟩) with hsnap'
  obtain ⟨hV0, hLn, _, hLp, hO0, hSnap⟩ := hI.readLvl_spec p v L idx snap h
  have hSnap' : ∀ j : Fin n, j.val < idx + 1 → (s.lvl j ≤ snap' j ∧ (j = p → snap' j = L)) ∧
      (j.val < idx → snap' j = snap j) := by
    intro j hj
    by_cases hje : j = ⟨idx, hidx⟩
    · subst hje
      simp only [hsnap', Function.update_self]
      exact ⟨⟨le_rfl, fun hjp => by rw [hjp]; exact hLp⟩, fun h' => absurd h' (Nat.lt_irrefl _)⟩
    · have hjv : j.val < idx := by
        have : j.val ≠ idx := fun h' => hje (Fin.ext h')
        omega
      have hup : snap' j = snap j := by simp only [hsnap', Function.update_of_ne hje]
      rw [hup]
      exact ⟨hSnap j hjv, fun _ => rfl⟩
  refine ⟨hI.lvl_le, hI.lvl_pos, hI.lvl_val, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq; exact hI.idle_spec q hq
  · intro q v' hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq; exact hI.writeVal_spec q v' hq
  · intro q v' lvl hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq; exact hI.writeLvl_spec q v' lvl hq
  · intro q v' lvl idx' snapq hq
    rcases eq_or_ne q p with rfl | hqp
    · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq,
        BGPh.readLvl.injEq] at hq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
      exact ⟨hV0, hLn, hidx, hLp, hO0, fun j hj => (hSnap' j hj).1⟩
    · simp only [Function.update_of_ne hqp] at hq; exact hI.readLvl_spec q v' lvl idx' snapq hq
  · intro q v' W idx' snapV hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq; exact hI.readVal_spec q v' W idx' snapV hq
  · intro q S hq
    have hqp : q ≠ p := by
      rintro rfl; change s.out q = some S at hq; rw [hO0] at hq; cases hq
    obtain ⟨h1, h2⟩ := hI.out_spec q S hq
    exact ⟨by simpa [Function.update_of_ne hqp] using h1, h2⟩
  · intro M h1 h2
    refine ⟨(hI.card_spec M h1 h2).1, fun hc => ?_⟩
    obtain ⟨p', hp', hpW, hpR'⟩ := (hI.card_spec M h1 h2).2 hc
    refine ⟨p', hp', ?_, ?_⟩
    · rcases eq_or_ne p' p with rfl | hne
      · simp [phaseWriteLvl]
      · simpa [Function.update_of_ne hne] using hpW
    · intro v' lvl idx' snapq hph j hj hjx
      rcases eq_or_ne p' p with rfl | hne
      · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq,
          BGPh.readLvl.injEq] at hph
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hph
        by_cases hjv : j.val < idx
        · rw [(hSnap' j hjx).2 hjv]; exact hpR' v L idx snap h j hj hjv
        · have hje : j = ⟨idx, hidx⟩ := Fin.ext (show j.val = idx by omega)
          subst hje
          simp only [hsnap', Function.update_self]
          exact hj
      · simp only [Function.update_of_ne hne] at hph; exact hpR' v' lvl idx' snapq hph j hj hjx

/-- The end-of-collect decision preserves the invariant. On success the collected set `W`
equals the (full) level set; a failing process cannot be the distinguished last arrival. -/
theorem bgInv_stepP_readLvl_done [DecidableEq V] {s : BGSnap n V} {p : Fin n} {v : V}
    {L idx : ℕ} {snap : Fin n → ℕ} (hI : BGInv s) (h : s.phase p = some (v, .readLvl L idx snap))
    (hidx : ¬ idx < n) : BGInv (bgStepP s p) := by
  have hs : bgStepP s p = { s with
      phase := Function.update s.phase p (some (v, bgDecide L snap)) } := by
    simp only [bgStepP, h, hidx, ↓reduceDIte]
  rw [hs]
  obtain ⟨hV0, hLn, _, hLp, hO0, hSnap⟩ := hI.readLvl_spec p v L idx snap h
  have hAll : ∀ j : Fin n, s.lvl j ≤ snap j := fun j => (hSnap j (by have := j.isLt; omega)).1
  have hpSnap : snap p = L := (hSnap p (by have := p.isLt; omega)).2 rfl
  have hL1 : 1 ≤ L := hLp ▸ hI.lvl_pos p
  have hWsub : bgWin snap L ⊆ bgR s L := by
    intro j hj
    simp only [bgWin, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [mem_bgR]; exact le_trans (hAll j) hj
  have hpW : p ∈ bgWin snap L := by simp [bgWin, hpSnap]
  -- Fields untouched by a phase change of `p` (whose `OUT` register is still empty).
  have hOut : ∀ (ph : Option (V × BGPh n V)) (q : Fin n) (S : Finset (Fin n × V)),
      ({ s with phase := Function.update s.phase p ph } : BGSnap n V).out q = some S →
      ({ s with phase := Function.update s.phase p ph } : BGSnap n V).phase q = none ∧
      s.lvl q ≤ n ∧ (bgR s (s.lvl q)).card = s.lvl q ∧
      ∀ j w, (j, w) ∈ S ↔ s.lvl j ≤ s.lvl q ∧ s.val j = some w :=
    fun ph q S hq => by
      have hqp : q ≠ p := by
        rintro rfl; change s.out q = some S at hq; rw [hO0] at hq; cases hq
      obtain ⟨h1, h2⟩ := hI.out_spec q S hq
      exact ⟨by simpa [Function.update_of_ne hqp] using h1, h2⟩
  by_cases hc : L ≤ (bgWin snap L).card ∨ L ≤ 1
  · have hdec : bgDecide (V := V) L snap = .readVal (bgWin snap L) 0 (fun _ => none) := by
      simp [bgDecide, hc]
    rw [hdec]
    have hcW : L ≤ (bgWin snap L).card := by
      rcases hc with hc | hc
      · exact hc
      · have := Finset.card_pos.mpr ⟨p, hpW⟩; omega
    have hRle := (hI.card_spec L hL1 hLn).1
    have hWeq : bgWin snap L = bgR s L := Finset.eq_of_subset_of_card_le hWsub (by omega)
    have hRc : (bgR s L).card = L := by rw [← hWeq]; rw [← hWeq] at hRle; omega
    refine ⟨hI.lvl_le, hI.lvl_pos, hI.lvl_val, ?_, ?_, ?_, ?_, ?_, hOut _, ?_⟩
    · intro q hq
      rcases eq_or_ne q p with rfl | hqp
      · simp at hq
      · simp only [Function.update_of_ne hqp] at hq; exact hI.idle_spec q hq
    · intro q v' hq
      rcases eq_or_ne q p with rfl | hqp
      · simp at hq
      · simp only [Function.update_of_ne hqp] at hq; exact hI.writeVal_spec q v' hq
    · intro q v' lvl hq
      rcases eq_or_ne q p with rfl | hqp
      · simp at hq
      · simp only [Function.update_of_ne hqp] at hq; exact hI.writeLvl_spec q v' lvl hq
    · intro q v' lvl idx' snapq hq
      rcases eq_or_ne q p with rfl | hqp
      · simp at hq
      · simp only [Function.update_of_ne hqp] at hq
        exact hI.readLvl_spec q v' lvl idx' snapq hq
    · intro q v' W idx' snapV hq
      rcases eq_or_ne q p with rfl | hqp
      · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq,
          BGPh.readVal.injEq] at hq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
        refine ⟨hV0, hO0, hLp ▸ hLn, by rw [hLp]; exact hWeq, by rw [hLp]; exact hRc, ?_⟩
        intro j _ hj; exact absurd hj (Nat.not_lt_zero _)
      · simp only [Function.update_of_ne hqp] at hq
        exact hI.readVal_spec q v' W idx' snapV hq
    · intro M h1 h2
      refine ⟨(hI.card_spec M h1 h2).1, fun hcM => ?_⟩
      obtain ⟨p', hp', hpW', hpR'⟩ := (hI.card_spec M h1 h2).2 hcM
      refine ⟨p', hp', ?_, ?_⟩
      · rcases eq_or_ne p' p with rfl | hne
        · simp [phaseWriteLvl]
        · simpa [Function.update_of_ne hne] using hpW'
      · intro v' lvl idx' snapq hph
        rcases eq_or_ne p' p with rfl | hne
        · simp at hph
        · simp only [Function.update_of_ne hne] at hph; exact hpR' v' lvl idx' snapq hph
  · have hdec : bgDecide (V := V) L snap = .writeLvl (L - 1) := by simp [bgDecide, hc]
    rw [hdec]
    simp only [not_or, not_le] at hc
    obtain ⟨hc1, hc2⟩ := hc
    refine ⟨hI.lvl_le, hI.lvl_pos, hI.lvl_val, ?_, ?_, ?_, ?_, ?_, hOut _, ?_⟩
    · intro q hq
      rcases eq_or_ne q p with rfl | hqp
      · simp at hq
      · simp only [Function.update_of_ne hqp] at hq; exact hI.idle_spec q hq
    · intro q v' hq
      rcases eq_or_ne q p with rfl | hqp
      · simp at hq
      · simp only [Function.update_of_ne hqp] at hq; exact hI.writeVal_spec q v' hq
    · intro q v' lvl hq
      rcases eq_or_ne q p with rfl | hqp
      · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq,
          BGPh.writeLvl.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq
        exact ⟨hV0, by omega, by omega, by change s.lvl _ = _; omega, hO0⟩
      · simp only [Function.update_of_ne hqp] at hq; exact hI.writeLvl_spec q v' lvl hq
    · intro q v' lvl idx' snapq hq
      rcases eq_or_ne q p with rfl | hqp
      · simp at hq
      · simp only [Function.update_of_ne hqp] at hq
        exact hI.readLvl_spec q v' lvl idx' snapq hq
    · intro q v' W idx' snapV hq
      rcases eq_or_ne q p with rfl | hqp
      · simp at hq
      · simp only [Function.update_of_ne hqp] at hq
        exact hI.readVal_spec q v' W idx' snapV hq
    · intro M h1 h2
      refine ⟨(hI.card_spec M h1 h2).1, fun hcM => ?_⟩
      obtain ⟨p', hp', hpW', hpR'⟩ := (hI.card_spec M h1 h2).2 hcM
      change (bgR s M).card = M at hcM
      have hne : p' ≠ p := by
        rintro rfl
        have hML : M = L := by rw [← hp', hLp]
        subst hML
        have hSub : bgR s M ⊆ bgWin snap M := by
          intro j hj
          rw [mem_bgR] at hj
          simp only [bgWin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hpR' v M idx snap h j hj (by have := j.isLt; omega)
        have := Finset.card_le_card hSub
        omega
      refine ⟨p', hp', by simpa [Function.update_of_ne hne] using hpW', ?_⟩
      intro v' lvl idx' snapq hph
      simp only [Function.update_of_ne hne] at hph
      exact hpR' v' lvl idx' snapq hph

/-- Step "read `VAL[idx]`" preserves the invariant. -/
theorem bgInv_stepP_readVal_lt [DecidableEq V] {s : BGSnap n V} {p : Fin n} {v : V}
    {W : Finset (Fin n)} {idx : ℕ} {snapV : Fin n → Option V} (hI : BGInv s)
    (h : s.phase p = some (v, .readVal W idx snapV)) (hidx : idx < n) :
    BGInv (bgStepP s p) := by
  have hs : bgStepP s p = { s with
      phase := Function.update s.phase p (some (v, .readVal W (idx + 1)
        (Function.update snapV ⟨idx, hidx⟩ (s.val ⟨idx, hidx⟩)))) } := by
    simp only [bgStepP, h, hidx, ↓reduceDIte]
  rw [hs]
  set snapV' := Function.update snapV ⟨idx, hidx⟩ (s.val ⟨idx, hidx⟩) with hsnapV'
  obtain ⟨hV0, hO0, hLn, hW, hRc, hSnapV⟩ := hI.readVal_spec p v W idx snapV h
  refine ⟨hI.lvl_le, hI.lvl_pos, hI.lvl_val, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq; exact hI.idle_spec q hq
  · intro q v' hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq; exact hI.writeVal_spec q v' hq
  · intro q v' lvl hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq; exact hI.writeLvl_spec q v' lvl hq
  · intro q v' lvl idx' snapq hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq; exact hI.readLvl_spec q v' lvl idx' snapq hq
  · intro q v' W' idx' snapq hq
    rcases eq_or_ne q p with rfl | hqp
    · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq,
        BGPh.readVal.injEq] at hq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
      refine ⟨hV0, hO0, hLn, hW, hRc, ?_⟩
      intro j hj hjx
      by_cases hje : j = ⟨idx, hidx⟩
      · subst hje; simp only [hsnapV', Function.update_self]
      · have hjv : j.val < idx := by
          have : j.val ≠ idx := fun h' => hje (Fin.ext h')
          omega
        simp only [hsnapV', Function.update_of_ne hje]
        exact hSnapV j hj hjv
    · simp only [Function.update_of_ne hqp] at hq; exact hI.readVal_spec q v' W' idx' snapq hq
  · intro q S hq
    have hqp : q ≠ p := by
      rintro rfl; change s.out q = some S at hq; rw [hO0] at hq; cases hq
    obtain ⟨h1, h2⟩ := hI.out_spec q S hq
    exact ⟨by simpa [Function.update_of_ne hqp] using h1, h2⟩
  · intro M h1 h2
    refine ⟨(hI.card_spec M h1 h2).1, fun hc => ?_⟩
    obtain ⟨p', hp', hpW, hpR'⟩ := (hI.card_spec M h1 h2).2 hc
    refine ⟨p', hp', ?_, ?_⟩
    · rcases eq_or_ne p' p with rfl | hne
      · simp [phaseWriteLvl]
      · simpa [Function.update_of_ne hne] using hpW
    · intro v' lvl idx' snapq hph
      rcases eq_or_ne p' p with rfl | hne
      · simp at hph
      · simp only [Function.update_of_ne hne] at hph; exact hpR' v' lvl idx' snapq hph

/-- The final step of an invocation (publish `OUT[p]` and leave the object) preserves the
invariant: the published view is exactly the frozen level set's values. -/
theorem bgInv_stepP_readVal_done [DecidableEq V] {s : BGSnap n V} {p : Fin n} {v : V}
    {W : Finset (Fin n)} {idx : ℕ} {snapV : Fin n → Option V} (hI : BGInv s)
    (h : s.phase p = some (v, .readVal W idx snapV)) (hidx : ¬ idx < n) :
    BGInv (bgStepP s p) := by
  have hs : bgStepP s p = { s with
      out := Function.update s.out p (some (bgViewOf v W snapV))
      phase := Function.update s.phase p none } := by
    simp only [bgStepP, h, hidx, ↓reduceDIte]
  rw [hs]
  obtain ⟨hV0, hO0, hLn, hW, hRc, hSnapV⟩ := hI.readVal_spec p v W idx snapV h
  have hAllV : ∀ j ∈ W, snapV j = s.val j :=
    fun j hj => hSnapV j hj (by have := j.isLt; omega)
  have hMem : ∀ j w, (j, w) ∈ bgViewOf v W snapV ↔ s.lvl j ≤ s.lvl p ∧ s.val j = some w := by
    intro j w
    simp only [bgViewOf, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ⟨haW, hSome⟩, rfl, hw⟩
      have haR : a ∈ bgR s (s.lvl p) := hW ▸ haW
      rw [mem_bgR] at haR
      refine ⟨haR, ?_⟩
      rw [hAllV a haW] at hSome hw
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hSome
      rw [hx] at hw ⊢
      rw [← hw]; rfl
    · rintro ⟨hl, hv⟩
      have hjW : j ∈ W := hW ▸ mem_bgR.mpr hl
      refine ⟨j, ⟨hjW, by rw [hAllV j hjW, hv]; rfl⟩, rfl, by rw [hAllV j hjW, hv]; rfl⟩
  refine ⟨hI.lvl_le, hI.lvl_pos, hI.lvl_val, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases eq_or_ne q p with rfl | hqp
    · right; simp
    · simp only [Function.update_of_ne hqp] at hq ⊢; exact hI.idle_spec q hq
  · intro q v' hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq ⊢; exact hI.writeVal_spec q v' hq
  · intro q v' lvl hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq ⊢; exact hI.writeLvl_spec q v' lvl hq
  · intro q v' lvl idx' snapq hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq ⊢; exact hI.readLvl_spec q v' lvl idx' snapq hq
  · intro q v' W' idx' snapq hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq ⊢; exact hI.readVal_spec q v' W' idx' snapq hq
  · intro q S hq
    rcases eq_or_ne q p with rfl | hqp
    · simp only [Function.update_self, Option.some.injEq] at hq
      subst hq
      exact ⟨by simp, hLn, hRc, hMem⟩
    · simp only [Function.update_of_ne hqp] at hq ⊢
      exact hI.out_spec q S hq
  · intro M h1 h2
    refine ⟨(hI.card_spec M h1 h2).1, fun hc => ?_⟩
    obtain ⟨p', hp', hpW, hpR'⟩ := (hI.card_spec M h1 h2).2 hc
    refine ⟨p', hp', ?_, ?_⟩
    · rcases eq_or_ne p' p with rfl | hne
      · simp [phaseWriteLvl]
      · simpa [Function.update_of_ne hne] using hpW
    · intro v' lvl idx' snapq hph
      rcases eq_or_ne p' p with rfl | hne
      · simp at hph
      · simp only [Function.update_of_ne hne] at hph; exact hpR' v' lvl idx' snapq hph

/-- Every step of a process inside the object preserves the invariant. -/
theorem bgInv_stepP [DecidableEq V] {s : BGSnap n V} (hI : BGInv s) (p : Fin n) :
    BGInv (bgStepP s p) := by
  match hph : s.phase p with
  | none => simpa only [bgStepP, hph] using hI
  | some (v, .writeVal) => exact bgInv_stepP_writeVal hI hph
  | some (v, .writeLvl L) => exact bgInv_stepP_writeLvl hI hph
  | some (v, .readLvl L idx snap) =>
      by_cases hidx : idx < n
      · exact bgInv_stepP_readLvl_lt hI hph hidx
      · exact bgInv_stepP_readLvl_done hI hph hidx
  | some (v, .readVal W idx snapV) =>
      by_cases hidx : idx < n
      · exact bgInv_stepP_readVal_lt hI hph hidx
      · exact bgInv_stepP_readVal_done hI hph hidx

/-- A fresh invocation by a process that never entered the object preserves the invariant. -/
theorem bgInv_invoke {s : BGSnap n V} {p : Fin n} (v : V) (hI : BGInv s)
    (h : s.phase p = none) (hv : s.val p = none) : BGInv (bgInvoke s p v) := by
  unfold bgInvoke
  have hpre : s.lvl p = n + 1 ∧ s.out p = none := by
    rcases hI.idle_spec p h with ⟨_, h2, h3⟩ | hO
    · exact ⟨h2, h3⟩
    · obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp hO
      have := hI.lvl_val p (hI.out_spec p S hS).2.1
      rw [hv] at this; cases this
  refine ⟨hI.lvl_le, hI.lvl_pos, hI.lvl_val, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq; exact hI.idle_spec q hq
  · intro q v' hq
    rcases eq_or_ne q p with rfl | hqp
    · exact ⟨hv, hpre.1, hpre.2⟩
    · simp only [Function.update_of_ne hqp] at hq; exact hI.writeVal_spec q v' hq
  · intro q v' lvl hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq; exact hI.writeLvl_spec q v' lvl hq
  · intro q v' lvl idx snap hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq; exact hI.readLvl_spec q v' lvl idx snap hq
  · intro q v' W idx snapV hq
    rcases eq_or_ne q p with rfl | hqp
    · simp at hq
    · simp only [Function.update_of_ne hqp] at hq; exact hI.readVal_spec q v' W idx snapV hq
  · intro q S hq
    have hqp : q ≠ p := by
      rintro rfl; change s.out q = some S at hq; rw [hpre.2] at hq; cases hq
    obtain ⟨h1, h2⟩ := hI.out_spec q S hq
    exact ⟨by simpa [Function.update_of_ne hqp] using h1, h2⟩
  · intro M h1 h2
    refine ⟨(hI.card_spec M h1 h2).1, fun hc => ?_⟩
    obtain ⟨p', hp', hpW, hpR'⟩ := (hI.card_spec M h1 h2).2 hc
    have hne : p' ≠ p := by rintro rfl; omega
    refine ⟨p', hp', by simpa [Function.update_of_ne hne] using hpW, ?_⟩
    intro v' lvl idx snap hph
    simp only [Function.update_of_ne hne] at hph
    exact hpR' v' lvl idx snap hph

/-! ### `IS` safety of reachable snapshots -/

/-- Input value of `q` in the induced `IS` run: its pending value while about to write `VAL`,
and `VAL[q]` otherwise. -/
def bgInvoked (s : BGSnap n V) (q : Fin n) : Option V :=
  match s.phase q with
  | some (v, .writeVal) => some v
  | _ => s.val q

/-- The `IS` run induced by a snapshot: inputs from `bgInvoked`, views from `OUT`. -/
def bgRun (s : BGSnap n V) : KISRun n V where
  invoked := bgInvoked s
  view := s.out

/-- Once `VAL[q]` is written, it is `q`'s induced input. -/
theorem bgInvoked_of_val_isSome {s : BGSnap n V} (hI : BGInv s) {q : Fin n}
    (h : (s.val q).isSome) : bgInvoked s q = s.val q := by
  unfold bgInvoked
  split
  · rename_i v hph
    rw [(hI.writeVal_spec q v hph).1] at h; cases h
  · rfl

/-- **Borowsky–Gafni safety:** every snapshot satisfying `BGInv` induces a valid `IS` run
(self-inclusion, validity, containment, and immediacy). -/
theorem bgInv_isValidIS {s : BGSnap n V} (hI : BGInv s) : IsValidIS (bgRun s) := by
  have hOutVal : ∀ q S, s.out q = some S → bgInvoked s q = s.val q := fun q S hS =>
    bgInvoked_of_val_isSome hI (hI.lvl_val q (hI.out_spec q S hS).2.1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i S hS
    change (bgInvoked s i).isSome
    rw [hOutVal i S hS]; exact hI.lvl_val i (hI.out_spec i S hS).2.1
  · intro i v S hv hS
    change bgInvoked s i = some v at hv
    change s.out i = some S at hS
    rw [hOutVal i S hS] at hv
    exact ((hI.out_spec i S hS).2.2.2 i v).mpr ⟨le_rfl, hv⟩
  · intro i S j v hS hj
    change s.out i = some S at hS
    change bgInvoked s j = some v
    have hjv := (((hI.out_spec i S hS).2.2.2 j v).mp hj).2
    rw [bgInvoked_of_val_isSome hI (by rw [hjv]; rfl), hjv]
  · intro i j Si Sj hi hj
    change s.out i = some Si at hi
    change s.out j = some Sj at hj
    have hiM := (hI.out_spec i Si hi).2.2.2
    have hjM := (hI.out_spec j Sj hj).2.2.2
    rcases le_total (s.lvl i) (s.lvl j) with hle | hle
    · left; intro x hx
      obtain ⟨a, w⟩ := x
      obtain ⟨h1, h2⟩ := (hiM a w).mp hx
      exact (hjM a w).mpr ⟨le_trans h1 hle, h2⟩
    · right; intro x hx
      obtain ⟨a, w⟩ := x
      obtain ⟨h1, h2⟩ := (hjM a w).mp hx
      exact (hiM a w).mpr ⟨le_trans h1 hle, h2⟩
  · intro i j Si Sj v hi hj hij
    change s.out i = some Si at hi
    change s.out j = some Sj at hj
    have hiM := (hI.out_spec i Si hi).2.2.2
    have hjM := (hI.out_spec j Sj hj).2.2.2
    have hle : s.lvl i ≤ s.lvl j := ((hjM i v).mp hij).1
    intro x hx
    obtain ⟨a, w⟩ := x
    obtain ⟨h1, h2⟩ := (hiM a w).mp hx
    exact (hjM a w).mpr ⟨le_trans h1 hle, h2⟩

/-! ### Wait-freedom measure -/

/-- A process's own steps never change the induced `IS` inputs. -/
theorem bgInvoked_stepP [DecidableEq V] (s : BGSnap n V) (p : Fin n) :
    bgInvoked (bgStepP s p) = bgInvoked s := by
  funext q
  match hph : s.phase p with
  | none => simp only [bgStepP, hph]
  | some (v, .writeVal) =>
      rcases eq_or_ne q p with rfl | hqp
      · simp [bgStepP, bgInvoked, hph]
      · simp [bgStepP, bgInvoked, hph, Function.update_of_ne hqp]
  | some (v, .writeLvl L) =>
      rcases eq_or_ne q p with rfl | hqp
      · simp [bgStepP, bgInvoked, hph]
      · simp [bgStepP, bgInvoked, hph, Function.update_of_ne hqp]
  | some (v, .readLvl L idx snap) =>
      rcases eq_or_ne q p with rfl | hqp
      · by_cases hidx : idx < n
        · simp [bgStepP, bgInvoked, hph, hidx]
        · simp only [bgStepP, bgInvoked, hph, hidx, ↓reduceDIte, Function.update_self]
          unfold bgDecide; split_ifs <;> rfl
      · by_cases hidx : idx < n <;>
          simp [bgStepP, bgInvoked, hph, hidx, Function.update_of_ne hqp]
  | some (v, .readVal W idx snapV) =>
      rcases eq_or_ne q p with rfl | hqp
      · by_cases hidx : idx < n <;> simp [bgStepP, bgInvoked, hph, hidx]
      · by_cases hidx : idx < n <;>
          simp [bgStepP, bgInvoked, hph, hidx, Function.update_of_ne hqp]

/-- An invocation sets the induced input of the invoker. -/
theorem bgInvoked_invoke {s : BGSnap n V} (p : Fin n) (v : V) :
    bgInvoked (bgInvoke s p v) = Function.update (bgInvoked s) p (some v) := by
  funext q
  rcases eq_or_ne q p with rfl | hqp
  · simp [bgInvoke, bgInvoked]
  · simp [bgInvoke, bgInvoked, Function.update_of_ne hqp]

/-- Only the final step of an invocation writes `OUT`. -/
theorem bgStepP_out [DecidableEq V] (s : BGSnap n V) (p : Fin n) :
    (bgStepP s p).out =
      match s.phase p with
      | some (v, .readVal W idx snapV) =>
          if idx < n then s.out else Function.update s.out p (some (bgViewOf v W snapV))
      | _ => s.out := by
  match hph : s.phase p with
  | none => simp only [bgStepP, hph]
  | some (v, .writeVal) => simp only [bgStepP, hph]
  | some (v, .writeLvl L) => simp only [bgStepP, hph]
  | some (v, .readLvl L idx snap) => by_cases hidx : idx < n <;> simp [bgStepP, hph, hidx]
  | some (v, .readVal W idx snapV) => by_cases hidx : idx < n <;> simp [bgStepP, hph, hidx]

/-- Remaining-work measure of one phase (`K = n + 2` units per level). -/
def bgPhMeasure (n : ℕ) {V : Type} : BGPh n V → ℕ
  | .writeVal => 2 * ((n + 2) * n) + (n + 2) + 2
  | .writeLvl L => 2 * ((n + 2) * L) + (n + 2) + 1
  | .readLvl L idx _ => 2 * ((n + 2) * L) + (n + 1 - idx) + 1
  | .readVal _ idx _ => n + 1 - idx

/-- Remaining-work measure of process `p` inside the object (`0` when outside). -/
def bgMeasure (s : BGSnap n V) (p : Fin n) : ℕ :=
  match s.phase p with
  | none => 0
  | some (_, ph) => bgPhMeasure n ph + 1

/-- Every step of a process inside the object strictly decreases its measure. -/
theorem bgMeasure_stepP_lt [DecidableEq V] {s : BGSnap n V} (hI : BGInv s) {p : Fin n}
    (h : s.phase p ≠ none) : bgMeasure (bgStepP s p) p < bgMeasure s p := by
  match hph : s.phase p with
  | none => exact absurd hph h
  | some (v, .writeVal) =>
      simp only [bgMeasure, bgStepP, hph, Function.update_self, bgPhMeasure]
      omega
  | some (v, .writeLvl L) =>
      simp only [bgMeasure, bgStepP, hph, Function.update_self, bgPhMeasure]
      omega
  | some (v, .readLvl L idx snap) =>
      obtain ⟨-, hLn, hIdx, hLp, -, -⟩ := hI.readLvl_spec p v L idx snap hph
      have hL1 : 1 ≤ L := hLp ▸ hI.lvl_pos p
      have hK : (n + 2) * (L - 1) + (n + 2) = (n + 2) * L := by
        rw [← Nat.mul_succ]; congr 1; omega
      have hK1 : n + 2 ≤ (n + 2) * L := Nat.le_mul_of_pos_right _ hL1
      by_cases hidx : idx < n
      · simp only [bgMeasure, bgStepP, hph, hidx, ↓reduceDIte, Function.update_self, bgPhMeasure]
        omega
      · simp only [bgMeasure, bgStepP, hph, hidx, ↓reduceDIte, Function.update_self]
        unfold bgDecide
        split_ifs <;> simp only [bgPhMeasure] <;> omega
  | some (v, .readVal W idx snapV) =>
      obtain ⟨-, -, -, -, -, -⟩ := hI.readVal_spec p v W idx snapV hph
      by_cases hidx : idx < n
      · simp only [bgMeasure, bgStepP, hph, hidx, ↓reduceDIte, Function.update_self, bgPhMeasure]
        omega
      · simp only [bgMeasure, bgStepP, hph, hidx, ↓reduceDIte, Function.update_self]
        omega

end Invariant

/-! ## Section 4: The `compileIS` Oracle Compiler -/

/-- Register kinds of one Borowsky–Gafni object (`VAL`, `LEVEL`, `OUT`). -/
inductive BGReg where
  -- `VAL[q]`.
  | val
  -- `LEVEL[q]`.
  | lvl
  -- `OUT[q]`.
  | out
  deriving DecidableEq

/-- Register values of one Borowsky–Gafni object. -/
inductive BGVal (n : ℕ) (V : Type) where
  -- Content of a `VAL` register.
  | val (ov : Option V)
  -- Content of a `LEVEL` register.
  | lvl (l : ℕ)
  -- Content of an `OUT` register.
  | out (os : Option (Finset (Fin n × V)))

/-- Register identifiers of the compiled algorithm: host registers plus, for every `IS` object
`o2`, its `VAL`, `LEVEL`, and `OUT` arrays. -/
abbrev CompileISRId (RId OId2 : Type) : Type := RId ⊕ (OId2 × BGReg)

/-- Register values of the compiled algorithm. -/
abbrev CompileISRVal (n : ℕ) (RVal V : Type) : Type := RVal ⊕ BGVal n V

/-- Decode a `VAL` register (`none` for any other content). -/
def rvVal {n : ℕ} {RVal V : Type} : CompileISRVal n RVal V → Option V
  | .inr (.val ov) => ov
  | _ => none

/-- Decode a `LEVEL` register (`n + 1` for any other content). -/
def rvLvl {n : ℕ} {RVal V : Type} : CompileISRVal n RVal V → ℕ
  | .inr (.lvl l) => l
  | _ => n + 1

/-- Decode an `OUT` register (`none` for any other content). -/
def rvOut {n : ℕ} {RVal V : Type} : CompileISRVal n RVal V → Option (Finset (Fin n × V))
  | .inr (.out os) => os
  | _ => none

/-- Decode a host register (default `d` for any other content). -/
def hostVal {n : ℕ} {RVal V : Type} (d : RVal) : CompileISRVal n RVal V → RVal
  | .inl x => x
  | .inr _ => d

/-- Data of a pending `IS` invocation: the object and the host continuation. -/
structure BGCall (n : ℕ) (OId2 State V : Type) where
  -- The invoked `IS` object.
  o2 : OId2
  -- Host continuation receiving the returned view.
  cont : Finset (Fin n × V) → State

/-- Local state of the compiled algorithm: host execution, a Borowsky–Gafni phase, or the
terminal state reached by a repeated invocation of a one-shot object. -/
inductive CompileISState (n : ℕ) (OId2 State V : Type) where
  -- Host state `s`.
  | host (s : State)
  -- Inside invocation `c` with input `v`, at phase `ph`.
  | bg (c : BGCall n OId2 State V) (v : V) (ph : BGPh n V)
  -- About to halt after a repeated invocation (keeps the last host state `s`).
  | stop (s : State)

/-- Host algorithms over oracles `OId1` plus wait-free `IS` objects `OId2` with values `V`. -/
abbrev HostAlgo (n : ℕ) (RId RVal OId1 OId2 : Type) (OIn1 OOut1 : OId1 → Type)
    (State In Out V : Type) : Type :=
  CARWAlgo n RId RVal (OId1 ⊕ OId2) (Sum.elim OIn1 (fun _ => V))
    (Sum.elim OOut1 (fun _ => Finset (Fin n × V))) State In Out

/-- Configurations of the compiled algorithm. -/
abbrev CompConfig (n : ℕ) (RId RVal OId1 OId2 : Type) (OIn1 OOut1 : OId1 → Type)
    (State Out V : Type) : Type :=
  CARWConfig n (CompileISRId RId OId2) (CompileISRVal n RVal V) OId1 OIn1 OOut1
    (CompileISState n OId2 State V) Out

section Compile

variable {n : ℕ} {RId RVal OId1 OId2 : Type} {OIn1 OOut1 : OId1 → Type} {State In Out V : Type}

/-- One local step of `compileIS A`: host actions are forwarded (an `IS` invocation enters the
Borowsky–Gafni phases instead), and each phase acts on the object's registers. -/
def compileISStep [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V) (p : Fin n) :
    CompileISState n OId2 State V →
      Action n (CompileISRId RId OId2) (CompileISRVal n RVal V) OId1 OIn1 OOut1
        (CompileISState n OId2 State V) Out
  | .host s =>
      match A.step p s with
      | .readSWMR r target cont =>
          .readSWMR (.inl r) target fun rv => .host (cont (hostVal (A.initMem r target) rv))
      | .writeSWMR r val next => .writeSWMR (.inl r) (.inl val) (.host next)
      | .invokeOracle (.inl o1) arg cont =>
          .invokeOracle o1 arg (fun out1 => .host (cont out1))
      | .invokeOracle (.inr o2) arg cont =>
          -- One-shot check: a non-empty `VAL[o2][self]` means `o2` was already invoked.
          .readSWMR (.inr (o2, .val)) p fun rv =>
            if (rvVal rv).isSome then .stop s else .bg ⟨o2, cont⟩ arg .writeVal
      | .decide out next => .decide out (.host next)
      | .localStep next => .localStep (.host next)
      | .done => .done
  | .stop _ => .done
  | .bg c v .writeVal =>
      .writeSWMR (.inr (c.o2, .val)) (.inr (.val (some v))) (.bg c v (.writeLvl n))
  | .bg c v (.writeLvl lvl) =>
      .writeSWMR (.inr (c.o2, .lvl)) (.inr (.lvl lvl)) (.bg c v (.readLvl lvl 0 (fun _ => n + 1)))
  | .bg c v (.readLvl lvl idx snap) =>
      if h : idx < n then
        .readSWMR (.inr (c.o2, .lvl)) ⟨idx, h⟩ fun rv =>
          .bg c v (.readLvl lvl (idx + 1) (Function.update snap ⟨idx, h⟩ (rvLvl rv)))
      else .localStep (.bg c v (bgDecide lvl snap))
  | .bg c v (.readVal W idx snapV) =>
      if h : idx < n then
        .readSWMR (.inr (c.o2, .val)) ⟨idx, h⟩ fun rv =>
          .bg c v (.readVal W (idx + 1) (Function.update snapV ⟨idx, h⟩ (rvVal rv)))
      else
        .writeSWMR (.inr (c.o2, .out)) (.inr (.out (some (bgViewOf v W snapV))))
          (.host (c.cont (bgViewOf v W snapV)))

/-- **Oracle compiler:** replace every wait-free `IS` object of `A` by the Borowsky–Gafni
algorithm on fresh SWMR registers, keeping the other oracles `OId1`. -/
def compileIS [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V) :
    CARWAlgo n (CompileISRId RId OId2) (CompileISRVal n RVal V) OId1 OIn1 OOut1
      (CompileISState n OId2 State V) In Out where
  initMem r q := match r with
    | .inl rh => .inl (A.initMem rh q)
    | .inr (_, .val) => .inr (.val none)
    | .inr (_, .lvl) => .inr (.lvl (n + 1))
    | .inr (_, .out) => .inr (.out none)
  init q x := .host (A.init q x)
  step := compileISStep A

/-- `compileIS A` steps by `compileISStep A` (keeps `compileIS A` folded elsewhere). -/
theorem compileIS_step_eq [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V) (p : Fin n)
    (st : CompileISState n OId2 State V) :
    (compileIS A).step p st = compileISStep A p st := rfl

/-- Phase of a process with respect to object `o2`. -/
def bgPhaseOf [DecidableEq OId2] (o2 : OId2) :
    ProcStatus OId1 OIn1 OOut1 (CompileISState n OId2 State V) → Option (V × BGPh n V)
  | .running (.bg c v ph) => if c.o2 = o2 then some (v, ph) else none
  | _ => none

/-- Register snapshot of object `o2` in a compiled configuration. -/
def snapOf [DecidableEq OId2] (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V)
    (o2 : OId2) : BGSnap n V where
  val q := rvVal (C.mem (.inr (o2, .val)) q)
  lvl q := rvLvl (C.mem (.inr (o2, .lvl)) q)
  out q := rvOut (C.mem (.inr (o2, .out)) q)
  phase q := bgPhaseOf o2 (C.proc q)

/-- Every waiting process resumes into a host state. -/
def WaitHost (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) : Prop :=
  ∀ p o arg k, C.proc p = .waiting o arg k → ∀ out, ∃ s, k out = CompileISState.host s

/-- A Borowsky–Gafni step of `p` acts on object `c.o2`'s snapshot by `bgStepP`. -/
theorem snapOf_step_bg_self [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) {p : Fin n}
    {c : BGCall n OId2 State V} {v : V} {ph : BGPh n V}
    (hP : C.proc p = .running (.bg c v ph)) :
    snapOf (stepConfig (compileIS A) C (.procStep p)) c.o2 = bgStepP (snapOf C c.o2) p := by
  have hph : (snapOf C c.o2).phase p = some (v, ph) := by simp [snapOf, bgPhaseOf, hP]
  rw [stepConfig_procStep_running _ _ hP, compileIS_step_eq]
  cases ph with
  | writeVal =>
      simp only [bgStepP, hph, compileISStep]
      ext q <;> by_cases hq : q = p <;>
        simp [snapOf, execAction, bgPhaseOf, hq, Function.update_apply, rvVal, rvLvl, rvOut]
  | writeLvl lvl =>
      simp only [bgStepP, hph, compileISStep]
      ext q <;> by_cases hq : q = p <;>
        simp [snapOf, execAction, bgPhaseOf, hq, Function.update_apply, rvVal, rvLvl, rvOut]
  | readLvl lvl idx snap =>
      by_cases hidx : idx < n
      · simp only [bgStepP, hph, compileISStep, hidx, ↓reduceDIte]
        ext q <;> by_cases hq : q = p <;>
          simp [snapOf, execAction, bgPhaseOf, hq, Function.update_apply]
      · simp only [bgStepP, hph, compileISStep, hidx, ↓reduceDIte]
        ext q <;> by_cases hq : q = p <;>
          simp [snapOf, execAction, bgPhaseOf, hq, Function.update_apply]
  | readVal W idx snapV =>
      by_cases hidx : idx < n
      · simp only [bgStepP, hph, compileISStep, hidx, ↓reduceDIte]
        ext q <;> by_cases hq : q = p <;>
          simp [snapOf, execAction, bgPhaseOf, hq, Function.update_apply]
      · simp only [bgStepP, hph, compileISStep, hidx, ↓reduceDIte]
        ext q <;> by_cases hq : q = p <;>
          simp [snapOf, execAction, bgPhaseOf, hq, Function.update_apply, rvVal, rvLvl, rvOut]

/-- A Borowsky–Gafni step on object `c.o2` leaves every other object's snapshot unchanged. -/
theorem snapOf_step_bg_other [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) {p : Fin n}
    {c : BGCall n OId2 State V} {v : V} {ph : BGPh n V}
    (hP : C.proc p = .running (.bg c v ph)) {o2 : OId2} (ho : c.o2 ≠ o2) :
    snapOf (stepConfig (compileIS A) C (.procStep p)) o2 = snapOf C o2 := by
  have ho' : o2 ≠ c.o2 := Ne.symm ho
  rw [stepConfig_procStep_running _ _ hP, compileIS_step_eq]
  cases ph with
  | writeVal =>
      simp only [compileISStep]
      ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP, ho, ho']
  | writeLvl lvl =>
      simp only [compileISStep]
      ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP, ho, ho']
  | readLvl lvl idx snap =>
      by_cases hidx : idx < n
      · simp only [compileISStep, hidx, ↓reduceDIte]
        ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP, ho]
      · simp only [compileISStep, hidx, ↓reduceDIte]
        ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP, ho]
  | readVal W idx snapV =>
      by_cases hidx : idx < n
      · simp only [compileISStep, hidx, ↓reduceDIte]
        ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP, ho]
      · simp only [compileISStep, hidx, ↓reduceDIte]
        ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP, ho, ho']

/-- A host invocation of `IS` object `o2` reads `VAL[o2][p]`; if it is empty the process enters
the object (`bgInvoke`), and otherwise it stops. -/
theorem snapOf_step_host_inr [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) {p : Fin n} {s : State}
    (hP : C.proc p = .running (.host s)) {o2 : OId2} {arg : V}
    {cont : Finset (Fin n × V) → State} (hA : A.step p s = .invokeOracle (.inr o2) arg cont)
    (o2' : OId2) :
    snapOf (stepConfig (compileIS A) C (.procStep p)) o2' =
      if o2 = o2' ∧ (snapOf C o2).val p = none then bgInvoke (snapOf C o2') p arg
      else snapOf C o2' := by
  rw [stepConfig_procStep_running _ _ hP, compileIS_step_eq]
  simp only [compileISStep, hA]
  by_cases hv : (snapOf C o2).val p = none
  · have hv' : (rvVal (C.mem (.inr (o2, .val)) p)).isSome = false := by
      simpa [snapOf] using hv
    by_cases ho : o2 = o2'
    · subst ho
      simp only [hv, and_self, ↓reduceIte]
      ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, bgInvoke, hq, hv']
    · simp only [ho, false_and, ↓reduceIte]
      ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP, ho, hv']
  · have hv' : (rvVal (C.mem (.inr (o2, .val)) p)).isSome = true := by
      simpa [snapOf, Option.isSome_iff_ne_none] using hv
    simp only [hv, and_false, ↓reduceIte]
    ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP, hv']

/-- Any host step other than an `IS` invocation leaves every object's snapshot unchanged. -/
theorem snapOf_step_host_other [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) {p : Fin n} {s : State}
    (hP : C.proc p = .running (.host s))
    (hA : ∀ o2 arg cont, A.step p s ≠ .invokeOracle (.inr o2) arg cont)
    (o2' : OId2) :
    snapOf (stepConfig (compileIS A) C (.procStep p)) o2' = snapOf C o2' := by
  rw [stepConfig_procStep_running _ _ hP, compileIS_step_eq]
  simp only [compileISStep]
  generalize hAct : A.step p s = act at hA
  cases act with
  | readSWMR r target cont =>
      ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP]
  | writeSWMR r val next =>
      ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP]
  | invokeOracle oid arg cont =>
      cases oid with
      | inl o1 =>
          dsimp only [execAction]
          split_ifs <;> ext q <;> by_cases hq : q = p <;> simp [snapOf, bgPhaseOf, hq, hP]
      | inr o2 => exact absurd rfl (hA o2 arg cont)
  | decide out next =>
      ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP]
  | localStep next =>
      ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP]
  | done =>
      ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP]

/-- A `stop` step (halting) leaves every object's snapshot unchanged. -/
theorem snapOf_step_stop [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) {p : Fin n} {s : State}
    (hP : C.proc p = .running (.stop s)) (o2' : OId2) :
    snapOf (stepConfig (compileIS A) C (.procStep p)) o2' = snapOf C o2' := by
  rw [stepConfig_procStep_running _ _ hP, compileIS_step_eq]
  simp only [compileISStep]
  ext q <;> by_cases hq : q = p <;> simp [snapOf, execAction, bgPhaseOf, hq, hP]

/-- Oracle responses (to host-continuation waits) leave every object's snapshot unchanged. -/
theorem snapOf_step_oracle [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) (hW : WaitHost C)
    (o1 : OId1) (p : Fin n) (out : OOut1 o1) (o2 : OId2) :
    snapOf (stepConfig (compileIS A) C (.oracleStep o1 p out)) o2 = snapOf C o2 := by
  by_cases hw : ∃ arg k, C.proc p = .waiting o1 arg k
  · obtain ⟨arg, k, hk⟩ := hw
    obtain ⟨s, hs⟩ := hW p o1 arg k hk out
    have hold : bgPhaseOf o2 (C.proc p) = none := by rw [hk]; rfl
    have hnew : bgPhaseOf (n := n) (OIn1 := OIn1) (OOut1 := OOut1) o2 (.running (k out)) = none := by
      rw [hs]; rfl
    rw [stepConfig_oracleStep_waiting _ _ hk]
    ext q <;> by_cases hq : q = p <;> simp [snapOf, hq, hold, hnew]
  · simp only [not_exists] at hw
    rw [stepConfig_oracleStep_of_not_waiting _ _ out hw]

/-- Only host oracle invocations of the compiled algorithm wait, and they resume into hosts. -/
theorem compileIS_step_invoke_host [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V) :
    ∀ p st o1 arg k, (compileIS A).step p st = .invokeOracle o1 arg k →
      ∀ out, ∃ s, k out = CompileISState.host s := by
  intro p st o1 arg k h out
  rw [compileIS_step_eq] at h
  cases st with
  | host s =>
      dsimp only [compileISStep] at h
      generalize hA : A.step p s = act at h
      cases act with
      | invokeOracle oid a c =>
          cases oid with
          | inl o =>
              dsimp only at h
              injection h with h1 h2 h3
              subst h1
              exact ⟨c out, by rw [← eq_of_heq h3]⟩
          | inr o2 => cases h
      | _ => cases h
  | stop s => cases h
  | bg c v ph =>
      cases ph with
      | writeVal => simp [compileISStep] at h
      | writeLvl _ => simp [compileISStep] at h
      | readLvl _ _ _ => simp only [compileISStep] at h; split_ifs at h
      | readVal _ _ _ => simp only [compileISStep] at h; split_ifs at h

/-- Reachable-configuration invariant of the compiled algorithm. -/
structure CompInv [DecidableEq OId2] (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) : Prop where
  -- Waiting processes resume into host states.
  wait : WaitHost C
  -- Every object's snapshot satisfies the Borowsky–Gafni invariant.
  bg : ∀ o2, BGInv (snapOf (OId2 := OId2) C o2)

/-- The initial compiled configuration satisfies `CompInv`. -/
theorem compInv_init [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V) (inp : Fin n → In) :
    CompInv (initCARWConfig (compileIS A) inp) := by
  refine ⟨?_, fun o2 => ?_⟩
  · intro p o arg k h
    simp [initCARWConfig] at h
  · have : snapOf (initCARWConfig (compileIS A) inp) o2 = BGSnap.init n V := by
      ext q <;> simp [snapOf, initCARWConfig, compileIS, bgPhaseOf, BGSnap.init, rvVal, rvLvl,
        rvOut]
    rw [this]
    exact bgInv_init

/-- Every step of the compiled algorithm preserves `CompInv` (no oracle validity is needed:
the `IS` objects are implemented, not trusted). -/
theorem compInv_step [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    {C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V} (hI : CompInv C)
    (e : StepEvent n OId1 OOut1) : CompInv (stepConfig (compileIS A) C e) := by
  refine ⟨stepConfig_waiting_inv (compileIS A) (fun _ k => ∀ out, ∃ s, k out = .host s)
    (compileIS_step_invoke_host A) C hI.wait e, fun o2 => ?_⟩
  cases e with
  | oracleStep o1 p out => rw [snapOf_step_oracle A C hI.wait]; exact hI.bg o2
  | procStep p =>
      cases hP : C.proc p with
      | waiting _ _ _ =>
          rw [stepConfig_procStep_of_not_running (compileIS A) C
            (fun s h => by rw [hP] at h; cases h)]
          exact hI.bg o2
      | halted =>
          rw [stepConfig_procStep_of_not_running (compileIS A) C
            (fun s h => by rw [hP] at h; cases h)]
          exact hI.bg o2
      | running st =>
          cases st with
          | host s =>
              by_cases hinr : ∃ o2' arg cont, A.step p s = .invokeOracle (.inr o2') arg cont
              · obtain ⟨o2', arg, cont, hA⟩ := hinr
                rw [snapOf_step_host_inr A C hP hA]
                split_ifs with hc
                · obtain ⟨rfl, hv⟩ := hc
                  exact bgInv_invoke arg (hI.bg _) (by simp [snapOf, bgPhaseOf, hP]) hv
                · exact hI.bg o2
              · simp only [not_exists] at hinr
                rw [snapOf_step_host_other A C hP hinr]; exact hI.bg o2
          | bg c v ph =>
              by_cases ho : c.o2 = o2
              · subst ho; rw [snapOf_step_bg_self A C hP]; exact bgInv_stepP (hI.bg _) p
              · rw [snapOf_step_bg_other A C hP ho]; exact hI.bg o2
          | stop s => rw [snapOf_step_stop A C hP]; exact hI.bg o2

/-- `CompInv` holds along every schedule of the compiled algorithm. -/
theorem compInv_cfgAt [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V) (inp : Fin n → In)
    (sched : ℕ → StepEvent n OId1 OOut1) :
    ∀ m, CompInv (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m)
  | 0 => compInv_init A inp
  | m + 1 => compInv_step A (compInv_cfgAt A inp sched m) (sched m)

end Compile

end PNP.DelporteFRR22BorowskyGafniIS
