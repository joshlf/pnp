/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DelporteFRR22BGSimulation

/-!
# Wait-Free Immediate Snapshot from SWMR Registers (Borowsky–Gafni 1993, Delporte et al. 2022)

The standalone Borowsky–Gafni theorem used by
- Carole Delporte, Hugues Fauconnier, Sergio Rajsbaum, and Michel Raynal,
  *"$t$-Resilient $k$-Immediate Snapshot and its Relation with Agreement Problems"*
  (`arXiv:2010.00096v1`), *Information and Computation* **285**, Art. 104815, 2022,
  `doi:10.1016/j.ic.2021.104815`,

namely that a wait-free Immediate Snapshot (`IS`) object can be implemented from SWMR registers
alone (`CARW_{n,n-1}`), together with a small toolkit of run-level lemmas reused by the
algorithm proofs of later modules.

## Main Contents

1. **Run toolkit** (`configInv_cfgAt`, `hasTakenStepBefore_succ`, `stepConfig_local_of_ne`,
   `isValidKIS_of_sub`): invariants along valid runs, the "has taken a step" predicate, locality
   of a step to its actor, and transfer of `k`-IS safety to sub-runs.
2. **The one-shot `IS` client** (`isHost`): invoke one `IS` object with the input and decide the
   returned view; it implements a wait-free `IS` object on top of an `IS` oracle
   (`isHost_implementsIS`).
3. **Borowsky–Gafni theorem** (`bgAlgo`, `bgAlgo_implements_waitFree_IS`): compiling the `IS`
   oracle away with `compileIS` yields a wait-free `IS` implementation from SWMR registers only.
-/

set_option autoImplicit false

namespace PNP.DelporteFRR22BorowskyGafniTheorem

open PNP.DelporteFRR22KISModelCore PNP.DelporteFRR22BorowskyGafniIS PNP.DelporteFRR22BGSimulation

/-! ## Section 1: Run Toolkit -/

section Toolkit

variable {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
  {OIn OOut : OId → Type} {State In Out : Type}

/-- Configurations along a run unfold one step at a time. -/
theorem cfgAt_succ (B : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C0 : CARWConfig n RId RVal OId OIn OOut State Out) (sched : ℕ → StepEvent n OId OOut)
    (m : ℕ) : cfgAt B C0 sched (m + 1) = stepConfig B (cfgAt B C0 sched m) (sched m) := rfl

/-- The oracle invariant holds along every valid run. -/
theorem configInv_cfgAt (B : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (O : OracleSpec n OId OIn OOut) {C0 : CARWConfig n RId RVal OId OIn OOut State Out}
    (h0 : ConfigInv O C0) {sched : ℕ → StepEvent n OId OOut} (hV : ValidInfRun B O C0 sched) :
    ∀ m, ConfigInv O (cfgAt B C0 sched m)
  | 0 => h0
  | m + 1 => stepConfig_preserves_inv B O (configInv_cfgAt B O h0 hV m) (hV m)

/-- A step by another process changes neither the decision, the registers, nor the per-object
invocation and response records of process `q`. -/
theorem stepConfig_local_of_ne (B : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out) (e : StepEvent n OId OOut) {q : Fin n}
    (hne : e.actor ≠ q) :
    (stepConfig B C e).decided q = C.decided q ∧
    (∀ r, (stepConfig B C e).mem r q = C.mem r q) ∧
    (∀ o, ((stepConfig B C e).oracle o).invoked q = (C.oracle o).invoked q) ∧
    (∀ o, ((stepConfig B C e).oracle o).resp q = (C.oracle o).resp q) := by
  cases e with
  | procStep p =>
      have hqp : q ≠ p := fun h => hne (h ▸ rfl)
      by_cases hr : ∃ s, C.proc p = .running s
      · obtain ⟨s, hs⟩ := hr
        rw [stepConfig_procStep_running B C hs]
        generalize B.step p s = act
        cases act with
        | invokeOracle oid arg cont =>
            dsimp only [execAction]
            split_ifs
            · refine ⟨rfl, fun _ => rfl, fun o => ?_, fun o => ?_⟩ <;>
                by_cases ho : o = oid <;>
                  (try subst ho) <;> simp [OracleState.withInvoked, *]
            · exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        | writeSWMR r val next =>
            refine ⟨rfl, fun r' => ?_, fun _ => rfl, fun _ => rfl⟩
            simp [execAction, hqp]
        | decide out next =>
            refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
            simp [execAction, hqp]
        | readSWMR _ _ _ => exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        | localStep _ => exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        | done => exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      · simp only [not_exists] at hr
        rw [stepConfig_procStep_of_not_running B C hr]
        exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | oracleStep oid p out =>
      have hqp : q ≠ p := fun h => hne (h ▸ rfl)
      by_cases hw : ∃ arg k, C.proc p = .waiting oid arg k
      · obtain ⟨arg, k, hk⟩ := hw
        rw [stepConfig_oracleStep_waiting B C hk]
        refine ⟨rfl, fun _ => rfl, fun o => ?_, fun o => ?_⟩ <;>
          by_cases ho : o = oid <;> (try subst ho) <;> simp [OracleState.withResp, *]
      · simp only [not_exists] at hw
        rw [stepConfig_oracleStep_of_not_waiting B C out hw]
        exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **Progress by a decreasing measure.** Suppose process `p` takes infinitely many steps, and
whenever `p` is running in a state `s` satisfying `Q` and takes its next step, either the goal
`G` holds afterwards or `p` is again running in a state satisfying `Q` with a strictly smaller
measure `μ`. If `Q` is stable while `p` is idle (steps of other processes only move time
forward), then `G` eventually holds from any `Q`-state. -/
theorem eventually_of_measure (B : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C0 : CARWConfig n RId RVal OId OIn OOut State Out) (sched : ℕ → StepEvent n OId OOut)
    (p : Fin n) (hinf : ∀ k, ∃ m ≥ k, sched m = .procStep p)
    (G : ℕ → Prop) (Q : ℕ → State → Prop) (μ : State → ℕ)
    (hmono : ∀ m m' s, m ≤ m' → Q m s → Q m' s)
    (hstep : ∀ m s, (cfgAt B C0 sched m).proc p = .running s → Q m s → sched m = .procStep p →
      G (m + 1) ∨
        ∃ s', (cfgAt B C0 sched (m + 1)).proc p = .running s' ∧ Q (m + 1) s' ∧ μ s' < μ s) :
    ∀ μ0 m s, (cfgAt B C0 sched m).proc p = .running s → Q m s → μ s = μ0 → ∃ m' ≥ m, G m' := by
  intro μ0
  induction μ0 using Nat.strong_induction_on
  rename_i μ0 ih
  intro m s hs hq hμ
  obtain ⟨m2, hm2, hs2, hno⟩ := exists_first_procStep sched p m (hinf m)
  have hP2 := proc_stable B C0 sched p hs m2 hm2 hno
  rcases hstep m2 s hP2 (hmono m m2 s hm2 hq) hs2 with hG | ⟨s', hs', hq', hlt⟩
  · exact ⟨m2 + 1, by omega, hG⟩
  · obtain ⟨m', hm', hG⟩ := ih (μ s') (hμ ▸ hlt) (m2 + 1) s' hs' hq' rfl
    exact ⟨m', by omega, hG⟩

/-- If the oracle contract only allows a response to a process without one, then responses
recorded by the oracles persist along every valid step. -/
theorem resp_mono_of_allowed (B : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (O : OracleSpec n OId OIn OOut)
    (hA : ∀ o os p out, O.Allowed o os p out → os.resp p = none)
    (C : CARWConfig n RId RVal OId OIn OOut State Out) (e : StepEvent n OId OOut)
    (hV : StepValid O C e) :
    ∀ o j S, (C.oracle o).resp j = some S → ((stepConfig B C e).oracle o).resp j = some S := by
  intro o j S h
  cases e with
  | procStep p =>
      by_cases hr : ∃ s, C.proc p = .running s
      · obtain ⟨s, hs⟩ := hr
        rw [stepConfig_procStep_running B C hs]
        generalize B.step p s = act
        cases act with
        | invokeOracle oid arg cont =>
            dsimp only [execAction]
            split_ifs
            · by_cases ho : o = oid
              · subst ho; simpa [OracleState.withInvoked] using h
              · simpa [ho] using h
            · exact h
        | _ => exact h
      · simp only [not_exists] at hr
        rw [stepConfig_procStep_of_not_running B C hr]
        exact h
  | oracleStep oid p out =>
      obtain ⟨arg, cont, hP, hAl⟩ := hV
      rw [stepConfig_oracleStep_waiting B C hP]
      by_cases ho : o = oid
      · subst ho
        by_cases hj : j = p
        · subst hj; rw [hA _ _ _ _ hAl] at h; cases h
        · simpa [OracleState.withResp, hj] using h
      · simpa [ho] using h

/-- A register of `q` only changes when `q` itself performs a write. -/
theorem stepConfig_mem_of_not_write (B : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out) (e : StepEvent n OId OOut) (q : Fin n)
    (hw : ∀ s, C.proc q = .running s → ∀ r v next, B.step q s ≠ .writeSWMR r v next) (r : RId) :
    (stepConfig B C e).mem r q = C.mem r q := by
  by_cases hact : e.actor = q
  · cases e with
    | procStep p =>
        dsimp only [StepEvent.actor] at hact; subst hact
        by_cases hr : ∃ s, C.proc p = .running s
        · obtain ⟨s, hs⟩ := hr
          rw [stepConfig_procStep_running B C hs]
          have hws := hw s hs
          generalize B.step p s = act at hws
          cases act with
          | writeSWMR r' v next => exact absurd rfl (hws r' v next)
          | invokeOracle oid arg cont => dsimp only [execAction]; split_ifs <;> rfl
          | _ => rfl
        · simp only [not_exists] at hr
          rw [stepConfig_procStep_of_not_running B C hr]
    | oracleStep oid p out =>
        by_cases hw' : ∃ arg k, C.proc p = .waiting oid arg k
        · obtain ⟨arg, k, hk⟩ := hw'
          rw [stepConfig_oracleStep_waiting B C hk]
        · simp only [not_exists] at hw'
          rw [stepConfig_oracleStep_of_not_waiting B C out hw']
  · exact (stepConfig_local_of_ne B C e hact).2.1 r

/-- A write-once register is always set after a decision. -/
theorem writeOnce_isSome {Out' : Type} (cur : Option Out') (out : Out') :
    (writeOnce cur out).isSome := by
  cases cur <;> rfl

end Toolkit

section Taken

variable {n : ℕ} {OId : Type} {OOut : OId → Type}

/-- No process has taken a step before time `0`. -/
theorem hasTakenStepBefore_zero (sched : ℕ → StepEvent n OId OOut) (p : Fin n) :
    hasTakenStepBefore sched 0 p = false := by
  simp [hasTakenStepBefore]

/-- One more time step adds exactly the event scheduled at that step. -/
theorem hasTakenStepBefore_succ (sched : ℕ → StepEvent n OId OOut) (m : ℕ) (p : Fin n) :
    hasTakenStepBefore sched (m + 1) p = true ↔
      hasTakenStepBefore sched m p = true ∨ sched m = .procStep p := by
  simp only [hasTakenStepBefore, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, he⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact Or.inl ⟨j, h, he⟩
    · subst h; exact Or.inr he
  · rintro (⟨j, hj, he⟩ | he)
    · exact ⟨j, by omega, he⟩
    · exact ⟨m, by omega, he⟩

/-- Taking a step is monotone in time. -/
theorem hasTakenStepBefore_mono (sched : ℕ → StepEvent n OId OOut) (p : Fin n) {m1 m2 : ℕ}
    (h12 : m1 ≤ m2) (h : hasTakenStepBefore sched m1 p = true) :
    hasTakenStepBefore sched m2 p = true := by
  simp only [hasTakenStepBefore, decide_eq_true_eq] at h ⊢
  obtain ⟨j, hj, he⟩ := h
  exact ⟨j, by omega, he⟩

end Taken

/-- A family of eventually-true, time-monotone properties indexed by a finite set holds
simultaneously from some common time on. -/
theorem exists_common_bound {β : Type} [DecidableEq β] (P : β → ℕ → Prop)
    (hmono : ∀ q m m', m ≤ m' → P q m → P q m') :
    ∀ s : Finset β, (∀ q ∈ s, ∃ m, P q m) → ∃ M, ∀ q ∈ s, P q M := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨0, fun q hq => absurd hq (by simp)⟩
  | insert a s _ ih =>
      intro h
      obtain ⟨M1, hM1⟩ := ih fun q hq => h q (Finset.mem_insert_of_mem hq)
      obtain ⟨ma, hma⟩ := h a (Finset.mem_insert_self _ _)
      refine ⟨max M1 ma, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hmono q ma _ (le_max_right _ _) hma
      · exact hmono q M1 _ (le_max_left _ _) (hM1 q hq)

section SubRun

variable {n : ℕ} {V : Type}

/-- `IS` safety transfers to any run with the same invocations whose returned views are among
the returned views of a valid run. -/
theorem isValidIS_of_sub {r r' : KISRun n V} (hinv : r'.invoked = r.invoked)
    (hview : ∀ p S, r'.view p = some S → r.view p = some S) (h : IsValidIS r) : IsValidIS r' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun i S hS => ?_, fun i v S hi hS => ?_, fun i S j v hS hj => ?_,
    fun i j Si Sj hSi hSj => h4 i j Si Sj (hview i Si hSi) (hview j Sj hSj),
    fun i j Si Sj v hSi hSj hi => h5 i j Si Sj v (hview i Si hSi) (hview j Sj hSj) hi⟩
  · rw [hinv]; exact h1 i S (hview i S hS)
  · rw [hinv] at hi; exact h2 i v S hi (hview i S hS)
  · rw [hinv]; exact h3 i S j v (hview i S hS) hj

/-- `k`-IS safety transfers to sub-runs in the same way. -/
theorem isValidKIS_of_sub {k : ℕ} {r r' : KISRun n V} (hinv : r'.invoked = r.invoked)
    (hview : ∀ p S, r'.view p = some S → r.view p = some S) (h : IsValidKIS k r) :
    IsValidKIS k r' :=
  ⟨isValidIS_of_sub hinv hview h.1, fun i S hS => h.2 i S (hview i S hS)⟩

end SubRun

/-! ## Section 2: The One-Shot `IS` Client -/

/-- Local state of the one-shot `IS` client: about to invoke with input `v`, holding the
returned view `S`, or finished. -/
inductive ISHostState (n : ℕ) (V : Type) where
  -- About to invoke the `IS` object with input `v`.
  | start (v : V)
  -- Holding the view `S` returned by the `IS` object.
  | got (S : Finset (Fin n × V))
  -- Decided; the next step halts.
  | fin

/-- The one-shot `IS` client over no host registers, no other oracles, and a single `IS` object:
invoke the object with the input, decide the returned view, halt. -/
def isHost (n : ℕ) (V : Type) :
    HostAlgo n Empty Unit Empty Unit Empty.elim Empty.elim (ISHostState n V) V
      (Finset (Fin n × V)) V where
  initMem r _ := r.elim
  init _ v := .start v
  step _
    | .start v => .invokeOracle (.inr ()) v fun S => .got S
    | .got S => .decide S .fin
    | .fin => .done

/-- Configurations of the one-shot `IS` client. -/
abbrev ISHostConfig (n : ℕ) (V : Type) : Type :=
  HostConfig n Empty Unit Empty Unit Empty.elim Empty.elim (ISHostState n V) (Finset (Fin n × V)) V

/-- Oracle contract of the one-shot `IS` client: no host oracles plus one wait-free `IS` object. -/
noncomputable abbrev isHostSpec (n : ℕ) (V : Type) :
    OracleSpec n (Empty ⊕ Unit) (Sum.elim Empty.elim (fun _ => V))
      (Sum.elim Empty.elim (fun _ => Finset (Fin n × V))) :=
  sumOracleSpec (emptyOracleSpec n) (isOracleSpec n Unit V)

section ISHost

variable {n : ℕ} {V : Type}

/-- Per-process invariant of the one-shot `IS` client, indexed by whether the process has taken
a step (`tk`): before its first step, waiting on the object, holding its view, or decided. -/
def ISHostLocal (inp : Fin n → V) (C : ISHostConfig n V) (tk : Bool) (p : Fin n) : Prop :=
  (tk = false ∧ C.proc p = .running (.start (inp p)) ∧ (C.oracle (.inr ())).invoked p = none ∧
    (C.oracle (.inr ())).resp p = none ∧ C.decided p = none) ∨
  (tk = true ∧ C.proc p = .waiting (.inr ()) (inp p) (fun S => .got S) ∧
    (C.oracle (.inr ())).invoked p = some (inp p) ∧ (C.oracle (.inr ())).resp p = none ∧
    C.decided p = none) ∨
  (tk = true ∧ ∃ S, C.proc p = .running (.got S) ∧
    (C.oracle (.inr ())).invoked p = some (inp p) ∧ (C.oracle (.inr ())).resp p = some S ∧
    C.decided p = none) ∨
  (tk = true ∧ ∃ S, (C.proc p = .running .fin ∨ C.proc p = .halted) ∧
    (C.oracle (.inr ())).invoked p = some (inp p) ∧ (C.oracle (.inr ())).resp p = some S ∧
    C.decided p = some S)

/-- The invariant only depends on the components local to `p`. -/
theorem isHostLocal_congr {inp : Fin n → V} {C D : ISHostConfig n V} {tk : Bool} {p : Fin n}
    (hproc : D.proc p = C.proc p) (hdec : D.decided p = C.decided p)
    (hinv : (D.oracle (.inr ())).invoked p = (C.oracle (.inr ())).invoked p)
    (hresp : (D.oracle (.inr ())).resp p = (C.oracle (.inr ())).resp p)
    (h : ISHostLocal inp C tk p) : ISHostLocal inp D tk p := by
  unfold ISHostLocal at h ⊢
  rw [hproc, hdec, hinv, hresp]
  exact h

/-- One valid step preserves the per-process invariant (with the updated "has taken a step"
flag). -/
theorem isHostLocal_step [DecidableEq V] (inp : Fin n → V) (C : ISHostConfig n V)
    (tk : Fin n → Bool) (hC : ∀ p, ISHostLocal inp C (tk p) p)
    (e : StepEvent n (Empty ⊕ Unit) (Sum.elim Empty.elim (fun _ => Finset (Fin n × V))))
    (hV : StepValid (isHostSpec n V) C e) (p : Fin n) (tk' : Bool)
    (htk' : tk' = true ↔ tk p = true ∨ e = .procStep p) :
    ISHostLocal inp (stepConfig (isHost n V) C e) tk' p := by
  by_cases hact : e.actor = p
  · cases e with
    | oracleStep o a out =>
        dsimp only [StepEvent.actor] at hact; subst hact
        rw [Bool.eq_iff_iff.mpr (htk'.trans (or_iff_left (by simp)))]
        obtain ⟨arg, k, hk, hA⟩ := hV
        rcases o with o | u
        · exact o.elim
        · cases u
          rcases hC a with ⟨-, hP, -⟩ | ⟨htk, hP, hI, -, hD⟩ | ⟨-, S, hP, -⟩ | ⟨-, S, hP | hP, -⟩ <;>
            rw [hP] at hk <;> try cases hk
          rw [stepConfig_oracleStep_waiting _ _ hP]
          refine Or.inr (Or.inr (Or.inl ⟨htk, out, ?_, ?_, ?_, hD⟩)) <;>
            simp [OracleState.withResp, hI]
    | procStep a =>
        dsimp only [StepEvent.actor] at hact; subst hact
        rw [htk'.mpr (Or.inr rfl)]
        rcases hC a with ⟨-, hP, hI, hR, hD⟩ | ⟨-, hP, hI, hR, hD⟩ | ⟨-, S, hP, hI, hR, hD⟩ |
            ⟨-, S, hP | hP, hI, hR, hD⟩
        · rw [stepConfig_procStep_running _ _ hP]
          refine Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩) <;>
            simp [execAction, isHost, hI, hR, hD, OracleState.withInvoked]
        · rw [stepConfig_procStep_of_not_running _ _ (fun s h => by rw [hP] at h; cases h)]
          exact Or.inr (Or.inl ⟨rfl, hP, hI, hR, hD⟩)
        · rw [stepConfig_procStep_running _ _ hP]
          refine Or.inr (Or.inr (Or.inr ⟨rfl, S, Or.inl ?_, ?_, ?_, ?_⟩)) <;>
            simp [execAction, isHost, hI, hR, hD]
        · rw [stepConfig_procStep_running _ _ hP]
          refine Or.inr (Or.inr (Or.inr ⟨rfl, S, Or.inr ?_, ?_, ?_, ?_⟩)) <;>
            simp [execAction, isHost, hI, hR, hD]
        · rw [stepConfig_procStep_of_not_running _ _ (fun s h => by rw [hP] at h; cases h)]
          exact Or.inr (Or.inr (Or.inr ⟨rfl, S, Or.inr hP, hI, hR, hD⟩))
  · have hne : ¬ e = .procStep p := fun he => hact (by rw [he]; rfl)
    rw [Bool.eq_iff_iff.mpr (htk'.trans (or_iff_left hne))]
    obtain ⟨hdec, -, hinv, hresp⟩ := stepConfig_local_of_ne (isHost n V) C e hact
    exact isHostLocal_congr (stepConfig_proc_of_ne _ C e hact) hdec (hinv _) (hresp _) (hC p)

/-- The per-process invariant holds along every valid run of the one-shot `IS` client. -/
theorem isHostLocal_cfgAt [DecidableEq V] (inp : Fin n → V)
    (sched : ℕ → StepEvent n (Empty ⊕ Unit) (Sum.elim Empty.elim (fun _ => Finset (Fin n × V))))
    (hV : ValidInfRun (isHost n V) (isHostSpec n V) (initCARWConfig (isHost n V) inp) sched) :
    ∀ m p, ISHostLocal inp (cfgAt (isHost n V) (initCARWConfig (isHost n V) inp) sched m)
      (hasTakenStepBefore sched m p) p
  | 0, p => by
      rw [hasTakenStepBefore_zero]
      exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  | m + 1, p => by
      exact isHostLocal_step inp _ (hasTakenStepBefore sched m)
        (isHostLocal_cfgAt inp sched hV m) (sched m) (hV m) p _ (hasTakenStepBefore_succ sched m p)

/-- **The one-shot `IS` client implements a wait-free `IS` object on top of an `IS` oracle.** -/
theorem isHost_implementsIS [DecidableEq V] : ImplementsIS (isHost n V) (isHostSpec n V) := by
  intro inp correct sched _ hV hF
  have hL := isHostLocal_cfgAt inp sched hV
  have hI := configInv_cfgAt (isHost n V) (isHostSpec n V)
    (init_configInv (isHost n V) (isHostSpec n V) inp) hV
  refine ⟨fun p hp => ?_, fun m => ?_⟩
  · -- Termination.
    obtain ⟨m1, -, hs1⟩ := hF.1 p hp 0
    have htk : ∀ m, m1 + 1 ≤ m → hasTakenStepBefore sched m p = true := fun m hm =>
      hasTakenStepBefore_mono sched p hm ((hasTakenStepBefore_succ sched m1 p).mpr (Or.inr hs1))
    obtain ⟨m3, hm3, hcond⟩ := hF.2.1 p hp (m1 + 1)
    rcases hL m3 p with ⟨hf, -⟩ | ⟨-, hP, hInv, hR, -⟩ | ⟨-, S, hP, -⟩ | ⟨-, S, -, -, -, hD⟩
    · rw [htk m3 hm3] at hf; cases hf
    · simp only [hP] at hcond
      exact absurd ⟨by rw [hInv]; rfl, hR⟩ hcond
    · obtain ⟨m4, hm4, hs4, hno⟩ := exists_first_procStep sched p m3 (hF.1 p hp m3)
      have hP4 := proc_stable (isHost n V) _ sched p hP m4 hm4 hno
      refine ⟨m4 + 1, ?_⟩
      rw [cfgAt_succ, hs4, stepConfig_procStep_running _ _ hP4]
      simp only [execAction, isHost, ↓reduceIte]
      exact Option.isSome_iff_exists.mp (writeOnce_isSome _ _)
    · exact ⟨m3, S, hD⟩
  · -- Safety.
    have hInvM : IsValidIS ((cfgAt (isHost n V) (initCARWConfig (isHost n V) inp) sched m).oracle
        (.inr ())).toKISRun := hI m (.inr ())
    refine isValidIS_of_sub ?_ ?_ hInvM
    · funext p
      show (if hasTakenStepBefore sched m p = true then some (inp p) else none) =
        ((cfgAt (isHost n V) (initCARWConfig (isHost n V) inp) sched m).oracle (.inr ())).invoked p
      rcases hL m p with ⟨ht, -, hInv, -⟩ | ⟨ht, -, hInv, -⟩ | ⟨ht, -, -, hInv, -⟩ |
          ⟨ht, -, -, hInv, -⟩ <;> rw [ht, hInv] <;> rfl
    · intro p S hS
      change (cfgAt (isHost n V) (initCARWConfig (isHost n V) inp) sched m).decided p = some S at hS
      show ((cfgAt (isHost n V) (initCARWConfig (isHost n V) inp) sched m).oracle (.inr ())).resp p =
        some S
      rcases hL m p with ⟨-, -, -, -, hD⟩ | ⟨-, -, -, -, hD⟩ | ⟨-, S', -, -, -, hD⟩ |
          ⟨-, S', -, -, hR, hD⟩
      · rw [hD] at hS; cases hS
      · rw [hD] at hS; cases hS
      · rw [hD] at hS; cases hS
      · rw [hD] at hS; cases hS; exact hR

end ISHost

/-! ## Section 3: The Borowsky–Gafni Theorem -/

/-- The Borowsky–Gafni wait-free `IS` algorithm on SWMR registers: the one-shot `IS` client with
its `IS` object compiled into the Borowsky–Gafni `LEVEL`/`VAL`/`OUT` register protocol. -/
def bgAlgo (n : ℕ) (V : Type) [DecidableEq V] :=
  compileIS (isHost n V)

/-- **Borowsky–Gafni (1993):** the algorithm `bgAlgo` implements a wait-free Immediate Snapshot
object in `CARW_{n,n-1}` using SWMR registers only (no oracles), for every number of processes
and every value type. -/
theorem bgAlgo_implements_waitFree_IS (n : ℕ) (V : Type) [DecidableEq V] :
    ImplementsIS (bgAlgo n V) (emptyOracleSpec n) :=
  compileIS_implementsIS (isHost n V) (emptyOracleSpec n) isHost_implementsIS

end PNP.DelporteFRR22BorowskyGafniTheorem
