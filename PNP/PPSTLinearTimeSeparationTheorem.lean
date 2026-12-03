/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PPSTSigma4TimeSpeedupCore

/-!
# Linear-Time Universal Simulation, Sharp Diagonalization, and PPST (1983) `DTIME(n) ⊊ NTIME(n)`

This module completes the Paul–Pippenger–Szemerédi–Trotter (*FOCS 1983*, pp. 429–438) separation
between deterministic and nondeterministic multi-tape Turing-machine time complexity:

1. **Concrete Book–Greibach–Wegbreit (1970) Linear-Time Execution Traces (`Section 1`):**
   We define a concrete step-by-step multi-tape execution trace (`BGWStep`, `BGWTrace`) and a
   computable boolean verifier `bgwTraceValid M x tr` checking initial configuration, local
   transition-table consistency, per-tape cell-history consistency, and acceptance, proving
   `bgwTraceValid_iff_accepts` and `bgw_trace_extract_length` (`(T + 1)` steps, with zero
   logarithmic Hennie–Stearns slowdown).
2. **Linear-Time Universal `NTIME` Simulator Interface & Monotonicity (`Section 2`):**
   We package the linear-time universal nondeterministic language (`HasLinearUniversalNTIME`)
   together with concrete monotonicity `inNTIME_mono_of_id` (`InNTIME id L → InNTIME t L` via
   `checkLenRatioTM` and `seqTM`) and deduce `InDTIME id U.univLang` (respectively
   `InDTIME t U.univLang`) under `NTIME(n) ⊆ DTIME(n)` (respectively `NTIME(t) ⊆ DTIME(t)`).
3. **Sharp `ω(1)` Deterministic Time Hierarchy & `DTIME(n) ⊊ NTIME(n)` (`Section 3`):**
   We prove `sharp_dtime_hierarchy_of_linear_universal` (any unbounded slowdown `u = o(T)` yields
   a concrete diagonal language `L_diag ∈ DTIME(r ∘ T) \ DTIME(u)` when `U.univLang ∈ DTIME(r)`),
   specialize it to `r = id` (`sharp_linear_dtime_hierarchy`), and combine it with
   `ppst_sigma4_linear_speedup` and `dtime_eq_ntime_collapses_sigma_k_linear` to prove
   `ppst_1983_dtime_ne_ntime` (`DTIME(n) ⊊ NTIME(n)`) and its `logStar`-rate instantiation
   `ppst_1983_dtime_ne_ntime_of_logStar_rate`.
4. **Weakly-Superlinear Separation `DTIME(t) ⊊ NTIME(t)` (`Section 4`):**
   We prove `dtime_t_eq_ntime_t_collapses_sigma_k_linear` (if `NTIME(t) ⊆ DTIME(t)` for monotone
   linearly-scalable `t ≥ id`, then `Σ_m-TIME(n) ⊆ DTIME(t)` for every constant `m`) and combine
   it with `ppst_sigma4_linear_speedup` and `sharp_dtime_hierarchy_of_linear_universal` to prove
   `ppst_1983_weakly_superlinear_separation` (`DTIME(t) ⊊ NTIME(t)`).

### Honest Scope & Model Boundary
- The combinatorial BGW trace soundness/completeness (`bgwTraceValid_iff_accepts`), `NTIME`
  monotonicity (`inNTIME_mono_of_id`), sharp `ω(1)` diagonalization
  (`sharp_dtime_hierarchy_of_linear_universal`), alternation collapse
  (`dtime_t_eq_ntime_t_collapses_sigma_k_linear`), and both separation contradiction chains
  (`ppst_1983_dtime_ne_ntime` and `ppst_1983_weakly_superlinear_separation`) are proved completely
  without extra axioms.
- The main separation theorems take explicit typed machine-model interfaces
  `S : HasPushdownSegregator`, `M4 : HasPPSTSigma4Machine S`, and `U : HasLinearUniversalNTIME`
  (plus `TimeConstructible` witnesses for the diagonal padding bound), isolating low-level
  universal-machine compilation and pushdown-segregator construction from the formal separation
  architecture.
-/

namespace PNP

namespace PPSTLinearTimeSeparationTheorem

open PNP.PPSTBlockComputationDAGCore
open PNP.PPSTSigma4TimeSpeedupCore

/-! ## Section 1: Concrete BGW (1970) Linear-Time Nondeterministic Execution Trace -/

/-- One recorded step of a `k`-tape `S`-state deterministic Turing machine in a
Book–Greibach–Wegbreit execution transcript. -/
structure BGWStep (k S : Nat) where
  -- Control state at this step.
  state : Fin S
  -- Head positions on all `k` tapes at this step.
  heads : Fin k → Int
  -- Symbols read under each tape head at this step.
  reads : Fin k → Sym
  -- Symbols written under each tape head at this step.
  writes : Fin k → Sym
  -- Head movements executed on each tape at this step.
  moves : Fin k → Move

/-- Multi-tape execution trace: a list of per-step transition records. -/
abbrev BGWTrace (k S : Nat) := List (BGWStep k S)

/-- Tape cell contents after executing the first `t` steps of trace `tr` on input `x`. -/
def bgwTapeValue {k S : Nat} (x : Word) (tr : BGWTrace k S) : Nat → Fin k → Int → Sym
  | 0, j, pos => if j.val = 0 then initInputCell x pos else Sym.blank
  | t + 1, j, pos =>
      match tr[t]? with
      | some st => if pos = st.heads j then st.writes j else bgwTapeValue x tr t j pos
      | none => bgwTapeValue x tr t j pos

/-- Local transition-table and head-update consistency check for a single trace step `st` and its
optional successor `next?`. -/
def bgwStepLocalOk {k : Nat} (M : DetMultiTapeTM k)
    (st : BGWStep k M.numStates) (next? : Option (BGWStep k M.numStates)) : Bool :=
  match M.haltOut st.state with
  | some _ =>
      ((List.finRange k).all fun j => decide (st.writes j = st.reads j ∧ st.moves j = Move.stay)) &&
      match next? with
      | none => true
      | some st' =>
          decide (st'.state = st.state) &&
          ((List.finRange k).all fun j => decide (st'.heads j = st.heads j))
  | none =>
      let res := M.trans st.state st.reads
      ((List.finRange k).all fun j =>
        decide (st.writes j = (res.2 j).1 ∧ st.moves j = (res.2 j).2)) &&
      match next? with
      | none => true
      | some st' =>
          decide (st'.state = res.1) &&
          ((List.finRange k).all fun j => decide (st'.heads j = st.heads j + (res.2 j).2.delta))

/-- Computable verifier checking that `tr` is a valid accepting `BGWTrace` of `M` on input `x`. -/
def bgwTraceValid {k : Nat} (M : DetMultiTapeTM k) (x : Word)
    (tr : BGWTrace k M.numStates) : Bool :=
  match tr[0]?, tr[tr.length - 1]? with
  | some st0, some stLast =>
      decide (st0.state = M.init) &&
      ((List.finRange k).all fun j => decide (st0.heads j = 0)) &&
      ((List.range tr.length).all fun t =>
        match tr[t]? with
        | none => false
        | some st =>
            ((List.finRange k).all fun j =>
              decide (st.reads j = bgwTapeValue x tr t j (st.heads j))) &&
            bgwStepLocalOk M st tr[t + 1]?) &&
      decide (M.haltOut stLast.state = some true)
  | _, _ => false

/-- Extract the step record of `M` at time `t` on input `x`. -/
def bgwStepOfRun {k : Nat} (M : DetMultiTapeTM k) (x : Word) (t : Nat) :
    BGWStep k M.numStates where
  state := (M.run x t).state
  heads := (M.run x t).heads
  reads := fun j => (M.run x t).tapes j ((M.run x t).heads j)
  writes := fun j =>
    match M.haltOut (M.run x t).state with
    | some _ => (M.run x t).tapes j ((M.run x t).heads j)
    | none =>
        ((M.trans (M.run x t).state (fun i => (M.run x t).tapes i ((M.run x t).heads i))).2 j).1
  moves := fun j =>
    match M.haltOut (M.run x t).state with
    | some _ => Move.stay
    | none =>
        ((M.trans (M.run x t).state (fun i => (M.run x t).tapes i ((M.run x t).heads i))).2 j).2

/-- Extract the `(T + 1)`-step BGW execution trace of `M` on input `x` up to time `T`. -/
def bgwTraceExtract {k : Nat} (M : DetMultiTapeTM k) (x : Word) (T : Nat) :
    BGWTrace k M.numStates :=
  (List.range (T + 1)).map (bgwStepOfRun M x)

/-- `bgwTraceExtract M x T` has exact length `T + 1` (linear in `T`, no logarithmic factor). -/
theorem bgwTraceExtract_length {k : Nat} (M : DetMultiTapeTM k) (x : Word) (T : Nat) :
    (bgwTraceExtract M x T).length = T + 1 := by
  simp [bgwTraceExtract]

/-- Indexing into `bgwTraceExtract M x T` at `t ≤ T` recovers `bgwStepOfRun M x t`. -/
theorem bgwTraceExtract_getElem? {k : Nat} (M : DetMultiTapeTM k) (x : Word) (T t : Nat)
    (ht : t ≤ T) :
    GetElem?.getElem? (bgwTraceExtract M x T) t = some (bgwStepOfRun M x t) := by
  unfold bgwTraceExtract
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- Tape replay equivalence for `bgwTraceExtract`: `bgwTapeValue` agrees pointwise with
`(M.run x t).tapes` for every `t ≤ T`. -/
theorem bgwTapeValue_extract {k : Nat} (M : DetMultiTapeTM k) (x : Word) (T : Nat) :
    ∀ t ≤ T, ∀ (j : Fin k) (pos : Int),
      bgwTapeValue x (bgwTraceExtract M x T) t j pos = (M.run x t).tapes j pos := by
  intro t
  induction t with
  | zero =>
      intro _ j pos
      simp [bgwTapeValue, DetMultiTapeTM.run, DetMultiTapeTM.initCfg]
  | succ t ih =>
      intro ht j pos
      have ih_t := ih (by omega)
      have hget : GetElem?.getElem? (bgwTraceExtract M x T) t = some (bgwStepOfRun M x t) :=
        bgwTraceExtract_getElem? M x T t (by omega)
      simp only [bgwTapeValue]
      rw [hget]
      have hrun : M.run x (t + 1) = M.step (M.run x t) := by
        unfold DetMultiTapeTM.run; rw [Function.iterate_succ_apply']
      rw [hrun]
      set c := M.run x t
      cases hho : M.haltOut c.state with
      | some b =>
          rw [step_of_haltOut_some M c hho]
          simp only [bgwStepOfRun, c, hho]
          split_ifs with hp
          · rw [hp]
          · exact ih_t j pos
      | none =>
          rw [step_of_haltOut_none M c hho]
          simp only [bgwStepOfRun, c, hho]
          split_ifs with hp
          · rfl
          · exact ih_t j pos

/-- Soundness replay lemma: any trace satisfying initial conditions, per-step read consistency,
and local transition checks agrees with `M.run x t` at every index `t < tr.length`. -/
theorem bgwTrace_replay_eq {k : Nat} (M : DetMultiTapeTM k) (x : Word)
    (tr : BGWTrace k M.numStates) (hne : 0 < tr.length)
    (hinitS : (tr[0]'hne).state = M.init)
    (hinitH : ∀ j : Fin k, (tr[0]'hne).heads j = 0)
    (hreads : ∀ (t : Nat) (ht : t < tr.length) (j : Fin k),
      (tr[t]'ht).reads j = bgwTapeValue x tr t j ((tr[t]'ht).heads j))
    (hlocal : ∀ (t : Nat) (ht : t < tr.length),
      bgwStepLocalOk M (tr[t]'ht) tr[t + 1]? = true) :
    ∀ (t : Nat) (ht : t < tr.length),
      (M.run x t).state = (tr[t]'ht).state ∧
      (M.run x t).heads = (tr[t]'ht).heads ∧
      (∀ (j : Fin k) (pos : Int), (M.run x t).tapes j pos = bgwTapeValue x tr t j pos) := by
  intro t
  induction t with
  | zero =>
      intro ht
      refine ⟨hinitS.symm, funext fun j => (hinitH j).symm, fun j pos => ?_⟩
      simp [DetMultiTapeTM.run, DetMultiTapeTM.initCfg, bgwTapeValue]
  | succ t ih =>
      intro ht
      have ht0 : t < tr.length := by omega
      obtain ⟨hS, hH, hT⟩ := ih ht0
      have hloc := hlocal t ht0
      have hnext : tr[t + 1]? = some (tr[t + 1]'ht) := List.getElem?_eq_getElem ht
      rw [hnext] at hloc
      have hrun : M.run x (t + 1) = M.step (M.run x t) := by
        unfold DetMultiTapeTM.run; rw [Function.iterate_succ_apply']
      rw [hrun]
      set c := M.run x t
      set st := tr[t]'ht0
      set st' := tr[t + 1]'ht
      have htr_t : tr[t]? = some st := List.getElem?_eq_getElem ht0
      have hread_eq : (fun j => c.tapes j (c.heads j)) = st.reads := by
        funext j; rw [hT j (c.heads j), hH, hreads t ht0 j]
      cases hho : M.haltOut st.state with
      | some b =>
          have hho_c : M.haltOut c.state = some b := by rw [hS]; exact hho
          rw [step_of_haltOut_some M c hho_c]
          simp only [bgwStepLocalOk, hho, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
            forall_true_left, decide_eq_true_eq] at hloc
          rcases hloc with ⟨hwm, hS', hH'⟩
          refine ⟨hS.trans hS'.symm, funext fun j => by rw [hH, hH' j], fun j pos => ?_⟩
          simp only [bgwTapeValue, htr_t]
          split_ifs with hp
          · rw [hp, (hwm j).1, hreads t ht0 j, hT j (st.heads j)]
          · exact hT j pos
      | none =>
          have hho_c : M.haltOut c.state = none := by rw [hS]; exact hho
          rw [step_of_haltOut_none M c hho_c]
          simp only [bgwStepLocalOk, hho, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
            forall_true_left, decide_eq_true_eq] at hloc
          rcases hloc with ⟨hwm, hS', hH'⟩
          have htrans_eq : M.trans c.state (fun j => c.tapes j (c.heads j)) =
              M.trans st.state st.reads := by rw [hS, hread_eq]
          refine ⟨?_, ?_, ?_⟩
          · dsimp only; rw [htrans_eq]; exact hS'.symm
          · funext j; dsimp only; rw [htrans_eq, hH, hH' j]
          · intro j pos; dsimp only; rw [htrans_eq]; simp only [bgwTapeValue, htr_t, hH]
            split_ifs with hp
            · exact (hwm j).1.symm
            · exact hT j pos

/-- **BGW Trace Soundness and Completeness (`bgwTraceValid_iff_accepts`):**
`M` accepts input `x` within `T` steps if and only if there exists a valid `BGWTrace` of length
at most `T + 1` accepted by the computable verifier `bgwTraceValid M x`. -/
theorem bgwTraceValid_iff_accepts {k : Nat} (M : DetMultiTapeTM k) (x : Word) (T : Nat) :
    (∃ tr : BGWTrace k M.numStates, tr.length ≤ T + 1 ∧ bgwTraceValid M x tr = true) ↔
      M.observe (M.run x T) = some true := by
  constructor
  · rintro ⟨tr, hlen, hval⟩
    cases htr_len : tr.length with
    | zero =>
        have h0 : tr[0]? = none := List.getElem?_eq_none (by omega)
        simp [bgwTraceValid, h0] at hval
    | succ m =>
        have hpos : 0 < tr.length := by omega
        have hm_lt : m < tr.length := by omega
        have h0 : tr[0]? = some (tr[0]'hpos) := List.getElem?_eq_getElem hpos
        have hlast_get : tr[tr.length - 1]? = some (tr[m]'hm_lt) := by
          rw [show tr.length - 1 = m by omega]; exact List.getElem?_eq_getElem hm_lt
        simp only [bgwTraceValid, h0, hlast_get, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, List.mem_finRange, forall_true_left, List.mem_range] at hval
        rcases hval with ⟨⟨⟨hinitS, hinitH⟩, hsteps⟩, hlast⟩
        have hreads : ∀ (t : Nat) (ht : t < tr.length) (j : Fin k),
            (tr[t]'ht).reads j = bgwTapeValue x tr t j ((tr[t]'ht).heads j) := by
          intro t ht j
          have hs := hsteps t ht
          rw [List.getElem?_eq_getElem ht] at hs
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
            forall_true_left, decide_eq_true_eq] at hs
          exact hs.1 j
        have hlocal : ∀ (t : Nat) (ht : t < tr.length),
            bgwStepLocalOk M (tr[t]'ht) tr[t + 1]? = true := by
          intro t ht
          have hs := hsteps t ht
          rw [List.getElem?_eq_getElem ht] at hs
          simp only [Bool.and_eq_true] at hs
          exact hs.2
        obtain ⟨hSm, _, _⟩ := bgwTrace_replay_eq M x tr hpos hinitS hinitH hreads hlocal m hm_lt
        have hobs_m : M.observe (M.run x m) = some true := by
          unfold DetMultiTapeTM.observe; rw [hSm]; exact hlast
        rw [M.run_mono x (by omega) hobs_m]; exact hobs_m
  · intro hacc
    let tr := bgwTraceExtract M x T
    refine ⟨tr, by rw [bgwTraceExtract_length], ?_⟩
    have hlen : tr.length = T + 1 := bgwTraceExtract_length M x T
    have h0 : tr[0]? = some (bgwStepOfRun M x 0) :=
      bgwTraceExtract_getElem? M x T 0 (Nat.zero_le T)
    have hlast_get : tr[tr.length - 1]? = some (bgwStepOfRun M x T) := by
      rw [show tr.length - 1 = T by omega]
      exact bgwTraceExtract_getElem? M x T T le_rfl
    rw [bgwTraceValid, h0, hlast_get, hlen]
    simp only [Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_finRange, forall_true_left, List.mem_range]
    refine ⟨⟨⟨rfl, fun _ => rfl⟩, ?_⟩, hacc⟩
    intro t ht
    have ht_get : tr[t]? = some (bgwStepOfRun M x t) :=
      bgwTraceExtract_getElem? M x T t (by omega)
    rw [ht_get]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      forall_true_left, decide_eq_true_eq]
    refine ⟨fun j => (bgwTapeValue_extract M x T t (by omega) j ((M.run x t).heads j)).symm, ?_⟩
    by_cases ht' : t + 1 ≤ T
    · have ht1_get : tr[t + 1]? = some (bgwStepOfRun M x (t + 1)) :=
        bgwTraceExtract_getElem? M x T (t + 1) ht'
      rw [ht1_get]
      have hrun : M.run x (t + 1) = M.step (M.run x t) := by
        unfold DetMultiTapeTM.run; rw [Function.iterate_succ_apply']
      unfold bgwStepLocalOk bgwStepOfRun
      cases hho : M.haltOut (M.run x t).state with
      | some b =>
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
            forall_true_left, decide_eq_true_eq]
          have hstep : M.run x (t + 1) = M.run x t := by
            rw [hrun, step_of_haltOut_some M _ hho]
          exact ⟨fun _ => ⟨trivial, trivial⟩, by rw [hstep], fun _ => by rw [hstep]⟩
      | none =>
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
            forall_true_left, decide_eq_true_eq]
          have hstep : M.run x (t + 1) = M.step (M.run x t) := hrun
          rw [step_of_haltOut_none M _ hho] at hstep
          exact ⟨fun _ => ⟨trivial, trivial⟩, by rw [hstep], fun _ => by rw [hstep]⟩
    · have hnone : tr[t + 1]? = none :=
        List.getElem?_eq_none (by rw [hlen]; omega)
      rw [hnone]
      unfold bgwStepLocalOk bgwStepOfRun
      cases hho : M.haltOut (M.run x t).state <;> simp

/-! ## Section 2: Linear-Time Universal `NTIME` Simulator & `NTIME` Monotonicity -/

/-- Explicit linear-time universal `NTIME(n)` simulator interface (abstracting the
Book–Greibach–Wegbreit 1970 `O(t)` nondeterministic simulation of any `k`-tape deterministic TM
on a fixed `2`-tape nondeterministic machine). -/
structure HasLinearUniversalNTIME where
  -- Universal language accepted in linear nondeterministic time `NTIME(n)`.
  univLang : Word → Bool
  -- `univLang` lies in `InNTIME id` with a single constant independent of the simulated machine.
  univ_inNTIME : InNTIME id univLang
  -- Effective binary code assigned to each `k`-tape deterministic machine (`1 ≤ k`).
  code : ∀ {k : Nat}, 1 ≤ k → DetMultiTapeTM k → Word
  -- Machine-dependent linear simulation overhead constant (`≥ 1`).
  overhead : ∀ {k : Nat}, 1 ≤ k → DetMultiTapeTM k → Nat
  -- Positivity of the machine-dependent overhead constant.
  overhead_pos : ∀ {k : Nat} (hk : 1 ≤ k) (M : DetMultiTapeTM k), 1 ≤ overhead hk M
  -- Exact simulation on padded self-delimiting pairs `padWord (encodePair (code hk M) y) B`.
  sim_spec : ∀ {k : Nat} (hk : 1 ≤ k) (M : DetMultiTapeTM k) (y : Word) (T B : Nat) (b : Bool),
    overhead hk M * (T + 1) ≤ B →
    M.observe (M.run (encodePair (code hk M) y) T) = some b →
    univLang (padWord (encodePair (code hk M) y) B) = b

/-- Under `NTIME(n) ⊆ DTIME(n)`, the linear-time universal `NTIME` language lies in `DTIME(n)`. -/
theorem linear_universal_dtime_of_eq (U : HasLinearUniversalNTIME)
    (hEq : ∀ L : Word → Bool, InNTIME id L → InDTIME id L) :
    InDTIME id U.univLang :=
  hEq U.univLang U.univ_inNTIME

/-- Unconditional monotonicity from `InNTIME id` to `InNTIME t` for any `t ≥ id`: implemented
concretely by prefixing the verifier with `checkLenRatioTM` via `seqTM` so witnesses longer than
`c_w * (|x| + 1)` are rejected in `O(|x|)` steps. -/
theorem inNTIME_mono_of_id {t : Nat → Nat} (hle : ∀ n, n ≤ t n) {L : Word → Bool}
    (hL : InNTIME id L) : InNTIME t L := by
  rw [inNTIME_iff_exists_verifier] at hL ⊢
  obtain ⟨k, c_w, c_t, hk, hcw, hct, V, htot, hspec⟩ := hL
  let fChk : Fin 2 → Fin k := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hfChk : Function.Injective fChk := by
    intro a b hab; fin_cases a <;> fin_cases b <;>
      (try rfl) <;> (have hv := congrArg Fin.val hab; dsimp [fChk] at hv; omega)
  let Mchk := remapTapesTM (checkLenRatioTM c_w hcw) fChk
  let V' := seqTM Mchk V
  let C_t := (2 * c_w + 2) + 7 + c_t + 1
  have hrunV' : ∀ (x w : Word),
      let T_tot := C_t * (t x.length + 1)
      (∃ b : Bool, V'.observe (runMulti V' x [w] T_tot) = some b) ∧
      (V'.observe (runMulti V' x [w] T_tot) = some true ↔
        w.length ≤ c_w * (x.length + 1) ∧
        V.observe (runMulti V x [w] (c_t * (x.length + 1))) = some true) := by
    intro x w
    let T_chk := (2 * c_w + 2) * (x.length + 1) + 6
    let T_v := c_t * (x.length + 1)
    let T_tot := C_t * (t x.length + 1)
    let cChk : TMConfig k Mchk.numStates := initCfgMulti Mchk x [w]
    let c2 : TMConfig 2 (checkLenRatioTM c_w hcw).numStates :=
      { state := (checkLenRatioTM c_w hcw).init
        heads := fun _ => 0
        tapes := fun i => if i.val = 0 then initInputCell x else initInputCell w }
    have hrem := remapTapesTM_iterate (checkLenRatioTM c_w hcw) hfChk c2 cChk rfl
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> (funext pos; simp [c2, cChk, initCfgMulti, fChk])) T_chk
    have hsp := checkLenRatioTM_spec c_w hcw x w c2 rfl rfl rfl rfl
    have hobs_chk : Mchk.observe ((Mchk.step)^[T_chk] cChk) =
        some (decide (w.length ≤ c_w * (x.length + 1))) := by
      unfold DetMultiTapeTM.observe; change (checkLenRatioTM c_w hcw).haltOut _ = _
      rw [hrem.1]; exact hsp.1
    have hEnd_heads : ((Mchk.step)^[T_chk] cChk).heads = cChk.heads := by
      funext j
      by_cases hj0 : j = ⟨0, by omega⟩
      · subst hj0
        exact (hrem.2.1 ⟨0, by decide⟩).trans (by rw [hsp.2.1]; rfl)
      · by_cases hj1 : j = ⟨1, by omega⟩
        · subst hj1
          exact (hrem.2.1 ⟨1, by decide⟩).trans (by rw [hsp.2.1]; rfl)
        · have hnot : ∀ i : Fin 2, fChk i ≠ j := by
            intro i; fin_cases i; exact Ne.symm hj0; exact Ne.symm hj1
          exact (hrem.2.2.2 j hnot).1
    have hEnd_tapes : ((Mchk.step)^[T_chk] cChk).tapes = cChk.tapes := by
      funext j
      by_cases hj0 : j = ⟨0, by omega⟩
      · subst hj0
        exact (hrem.2.2.1 ⟨0, by decide⟩).trans (hsp.2.2.1.trans (by simp [cChk, initCfgMulti]))
      · by_cases hj1 : j = ⟨1, by omega⟩
        · subst hj1
          exact (hrem.2.2.1 ⟨1, by decide⟩).trans (hsp.2.2.2.trans (by simp [cChk, initCfgMulti]))
        · have hnot : ∀ i : Fin 2, fChk i ≠ j := by
            intro i; fin_cases i; exact Ne.symm hj0; exact Ne.symm hj1
          exact (hrem.2.2.2 j hnot).2
    have hinit_eq : initCfgMulti V' x [w] = liftCfg1 Mchk V (constTM k false) cChk := by
      simp [V', seqTM, seqBranchTM, liftCfg1, cChk, initCfgMulti]
    have hleT : T_chk + 1 + T_v ≤ T_tot := by
      have hxt := hle x.length
      dsimp only [T_chk, T_v, T_tot, C_t]; nlinarith
    by_cases hw : w.length ≤ c_w * (x.length + 1)
    · have hdec : decide (w.length ≤ c_w * (x.length + 1)) = true := decide_eq_true hw
      rw [hdec] at hobs_chk
      obtain ⟨b, hb⟩ := htot x w hw
      simp only [id] at hb
      have hV_eq : TMConfig.mk V.init ((Mchk.step)^[T_chk] cChk).heads
          ((Mchk.step)^[T_chk] cChk).tapes = initCfgMulti V x [w] := by
        rw [hEnd_heads, hEnd_tapes]; rfl
      have hseq := seqBranchTM_run_of_halts Mchk V (constTM k false) cChk T_chk T_v hobs_chk
        (by simp only [↓reduceIte]; rw [hV_eq]; exact hb)
      have hobs1 : V'.observe (runMulti V' x [w] (T_chk + 1 + T_v)) = some b := by
        unfold runMulti; rw [hinit_eq]; exact hseq.1
      have hobs_tot : V'.observe (runMulti V' x [w] T_tot) = some b := by
        rw [runMulti_mono V' x [w] hleT hobs1]; exact hobs1
      refine ⟨⟨b, hobs_tot⟩, ?_⟩
      rw [hobs_tot, hb]; simp [hw]
    · have hdec : decide (w.length ≤ c_w * (x.length + 1)) = false := decide_eq_false hw
      rw [hdec] at hobs_chk
      have hseq := seqBranchTM_run_of_halts Mchk V (constTM k false) cChk T_chk T_v hobs_chk
        (by simp only [Bool.false_eq_true, ↓reduceIte]; exact (constTM_iterate false _ T_v).2)
      have hobs1 : V'.observe (runMulti V' x [w] (T_chk + 1 + T_v)) = some false := by
        unfold runMulti; rw [hinit_eq]; exact hseq.1
      have hobs_tot : V'.observe (runMulti V' x [w] T_tot) = some false := by
        rw [runMulti_mono V' x [w] hleT hobs1]; exact hobs1
      refine ⟨⟨false, hobs_tot⟩, ?_⟩
      rw [hobs_tot]; simp [hw]
  refine ⟨k, c_w, C_t, hk, hcw, by dsimp [C_t]; omega, V',
    fun x w _ => (hrunV' x w).1, fun x => ?_⟩
  rw [hspec x]
  constructor
  · rintro ⟨w, hw, hacc⟩
    have hxt := hle x.length
    exact ⟨w, le_trans hw (Nat.mul_le_mul_left c_w (Nat.add_le_add_right hxt 1)),
      (hrunV' x w).2.mpr ⟨hw, hacc⟩⟩
  · rintro ⟨w, _, hacc⟩
    obtain ⟨hw, hV⟩ := (hrunV' x w).2.mp hacc
    exact ⟨w, hw, hV⟩

/-- Under `NTIME(t) ⊆ DTIME(t)` with `t ≥ id`, the universal `NTIME` language lies in `DTIME(t)`. -/
theorem linear_universal_dtime_of_superlinear_eq (U : HasLinearUniversalNTIME)
    {t : Nat → Nat} (hle : ∀ n, n ≤ t n)
    (hEq : ∀ L : Word → Bool, InNTIME t L → InDTIME t L) :
    InDTIME t U.univLang :=
  hEq U.univLang (inNTIME_mono_of_id hle U.univ_inNTIME)

/-! ## Section 3: Sharp `ω(1)` Diagonalization & PPST (1983) `DTIME(n) ⊊ NTIME(n)` -/

/-- **Sharp `ω(1)` Deterministic Time Hierarchy (`sharp_dtime_hierarchy_of_linear_universal`):**
if `U.univLang ∈ DTIME(r)` where `r` is monotone, satisfies `id ≤ r`, and is linearly scalable
(`∀ c, ∃ C ≥ 1, ∀ n, r (c * (n + 1)) ≤ C * (r n + 1)`), then for any time-constructible
`T ≥ id` strictly dominating `u` (`∀ C, ∃ n₀, ∀ n ≥ n₀, C * (u n + 1) ≤ T n`), the explicit
diagonal language `L_diag z := ! U.univLang (padWord z (T |z|))` lies in `DTIME(r ∘ T) \ DTIME(u)`. -/
theorem sharp_dtime_hierarchy_of_linear_universal (U : HasLinearUniversalNTIME)
    {r T u : Nat → Nat}
    (hr_le : ∀ n, n ≤ r n) (hr_mono : Monotone r)
    (hr_lin : ∀ c : Nat, ∃ C ≥ 1, ∀ n, r (c * (n + 1)) ≤ C * (r n + 1))
    (hU_D : InDTIME r U.univLang)
    (hT : TimeConstructible T) (hT_le : ∀ n, n ≤ T n)
    (ho : ∀ C : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → C * (u n + 1) ≤ T n) :
    ∃ L_diag : Word → Bool, InDTIME (fun n => r (T n)) L_diag ∧ ¬ InDTIME u L_diag := by
  let L_diag : Word → Bool := fun z => ! U.univLang (padWord z (T z.length))
  refine ⟨L_diag, ?_, ?_⟩
  · -- Upper bound: `L_diag ∈ DTIME(r ∘ T)` by composing `hT.genTM` with `invertTM` of `hU_D`.
    have hgen : ComputesWordIn hT.genTM hT.hkGen (fun z => padWord z (T z.length))
        (fun n => (2 * hT.cGen) * (r (T n) + 1)) := by
      refine ⟨fun z => ?_, fun z => ?_, fun z pos => ?_⟩
      · have h1 := hT.gen_spec.1 z
        have hle1 : hT.cGen * (z.length + T z.length + 1) ≤
            (2 * hT.cGen) * (r (T z.length) + 1) := by
          have hz := hT_le z.length
          have hrT := hr_le (T z.length)
          nlinarith
        rw [hT.genTM.run_mono z hle1 h1]; exact h1
      · have h1 := hT.gen_spec.1 z
        have h2 := hT.gen_spec.2 z
        have hle1 : hT.cGen * (z.length + T z.length + 1) ≤
            (2 * hT.cGen) * (r (T z.length) + 1) := by
          have hz := hT_le z.length
          have hrT := hr_le (T z.length)
          nlinarith
        have hstep : hT.genTM.run z ((2 * hT.cGen) * (r (T z.length) + 1)) =
            hT.genTM.run z (hT.cGen * (z.length + T z.length + 1)) := by
          unfold DetMultiTapeTM.run
          rw [show (2 * hT.cGen) * (r (T z.length) + 1) =
            ((2 * hT.cGen) * (r (T z.length) + 1) - hT.cGen * (z.length + T z.length + 1)) +
            hT.cGen * (z.length + T z.length + 1) by omega, Function.iterate_add_apply]
          exact hT.genTM.iterate_step_of_halted h1 _
        rw [hstep]; exact h2
      · have h1 := hT.gen_spec.1 z
        have h3 := hT.gen_spec.3 z pos
        have hle1 : hT.cGen * (z.length + T z.length + 1) ≤
            (2 * hT.cGen) * (r (T z.length) + 1) := by
          have hz := hT_le z.length
          have hrT := hr_le (T z.length)
          nlinarith
        have hstep : hT.genTM.run z ((2 * hT.cGen) * (r (T z.length) + 1)) =
            hT.genTM.run z (hT.cGen * (z.length + T z.length + 1)) := by
          unfold DetMultiTapeTM.run
          rw [show (2 * hT.cGen) * (r (T z.length) + 1) =
            ((2 * hT.cGen) * (r (T z.length) + 1) - hT.cGen * (z.length + T z.length + 1)) +
            hT.cGen * (z.length + T z.length + 1) by omega, Function.iterate_add_apply]
          exact hT.genTM.iterate_step_of_halted h1 _
        rw [hstep]; exact h3
    obtain ⟨C5, hC5, hlin5⟩ := hr_lin 5
    have hlen : ∀ z : Word, r (padWord z (T z.length)).length ≤ C5 * (r (T z.length) + 1) := by
      intro z
      have hplen : (padWord z (T z.length)).length ≤ 5 * (T z.length + 1) := by
        rw [padWord_length]; have := hT_le z.length; omega
      exact le_trans (hr_mono hplen) (hlin5 (T z.length))
    exact inDTIME_comp hT.hkGen (by have := hT.hcGen; omega) hC5 hgen hlen
      (inDTIME_complement hU_D)
  · -- Lower bound: diagonalize against every deterministic machine `M` running in `O(u)`.
    rintro ⟨k, c, hk, hc, M, hM⟩
    let e := U.code hk M
    let ce := U.overhead hk M
    obtain ⟨n₀, hn₀⟩ := ho (ce * (c + 1))
    let y : Word := List.replicate n₀ false
    let z : Word := encodePair e y
    have hzn : n₀ ≤ z.length := by
      dsimp only [z, y]; rw [encodePair_length, List.length_replicate]; omega
    have hB : ce * (c * (u z.length + 1) + 1) ≤ T z.length := by
      have hT_ge := hn₀ z.length hzn
      have hce := U.overhead_pos hk M
      have h1 : c * (u z.length + 1) + 1 ≤ (c + 1) * (u z.length + 1) := by nlinarith
      exact le_trans (Nat.mul_le_mul_left ce h1) (by rw [← Nat.mul_assoc]; exact hT_ge)
    have hsim := U.sim_spec hk M y (c * (u z.length + 1)) (T z.length) (L_diag z) hB (hM z)
    have hcontra : U.univLang (padWord z (T z.length)) = ! U.univLang (padWord z (T z.length)) :=
      hsim
    cases hv : U.univLang (padWord z (T z.length)) <;> simp [hv] at hcontra

/-- **Linear-Universal Sharp Hierarchy (`sharp_linear_dtime_hierarchy`):**
specialization of `sharp_dtime_hierarchy_of_linear_universal` to `r = id`, showing that
`U.univLang ∈ DTIME(n)` implies `DTIME(u) ⊊ DTIME(T)` for every time-constructible `T ≥ id`
with `u = o(T)`. -/
theorem sharp_linear_dtime_hierarchy (U : HasLinearUniversalNTIME)
    (hU_D : InDTIME id U.univLang) {T u : Nat → Nat}
    (hT : TimeConstructible T) (hT_le : ∀ n, n ≤ T n)
    (ho : ∀ C : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → C * (u n + 1) ≤ T n) :
    ∃ L_diag : Word → Bool, InDTIME T L_diag ∧ ¬ InDTIME u L_diag :=
  sharp_dtime_hierarchy_of_linear_universal U (r := id) (fun _ => le_rfl) monotone_id
    (fun c => ⟨c + 1, by omega, fun n => by dsimp [id]; nlinarith⟩) hU_D hT hT_le ho

/-- **PPST (1983) Main Separation Theorem (`ppst_1983_dtime_ne_ntime`):**
combining:
1. `ppst_sigma4_linear_speedup` (`DTIME(t) ⊆ Σ_4-TIME(n)`),
2. `dtime_eq_ntime_collapses_sigma_k_linear` (`NTIME(n) ⊆ DTIME(n) ⇒ Σ_4-TIME(n) ⊆ DTIME(n)`), and
3. `sharp_linear_dtime_hierarchy` (`NTIME(n) ⊆ DTIME(n) ⇒ DTIME(n) ⊊ DTIME(t)` for `t = ω(n)`),
we obtain the strict separation `DTIME(n) ⊊ NTIME(n)`: every language in `DTIME(n)` lies in
`NTIME(n)`, and there exists a language in `NTIME(n)` outside `DTIME(n)`. -/
theorem ppst_1983_dtime_ne_ntime
    (S : HasPushdownSegregator) (M4 : HasPPSTSigma4Machine S) (U : HasLinearUniversalNTIME)
    {t : Nat → Nat} {C₀ : Nat} (hC₀ : 1 ≤ C₀)
    (ht : TimeConstructible t) (ht_le : ∀ n, n ≤ t n)
    (hspeed : ∀ n, t n ≤ C₀ * (n + 1) * max 1 (S.rate (t n)))
    (hsuper : ∀ C : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → C * (n + 1) ≤ t n) :
    (∀ L : Word → Bool, InDTIME id L → InNTIME id L) ∧
    (∃ L : Word → Bool, InNTIME id L ∧ ¬ InDTIME id L) := by
  refine ⟨fun _ h => inDTIME_subset_inNTIME h, ?_⟩
  by_contra hnot
  push Not at hnot
  have hU_D : InDTIME id U.univLang := linear_universal_dtime_of_eq U hnot
  obtain ⟨L_diag, hL_t, hL_not_id⟩ :=
    sharp_linear_dtime_hierarchy U hU_D ht ht_le hsuper
  have hL_sig4 : InSigmaTime 4 id L_diag :=
    ppst_sigma4_linear_speedup S M4 hC₀ ht_le hspeed hL_t
  have hL_id : InDTIME id L_diag :=
    dtime_eq_ntime_collapses_sigma_k_linear hnot 4 L_diag hL_sig4
  exact hL_not_id hL_id

/-- **PPST (1983) `logStar`-Rate Instantiation (`ppst_1983_dtime_ne_ntime_of_logStar_rate`):**
when the pushdown-segregator rate is `logStar` (so `t(n) = n * max 1 (logStar n)` is superlinear
unconditionally via `logStar_unbounded` and satisfies `t(n) ≤ (n + 1) * max 1 (logStar (t n))`
via `logStar_mono`), `DTIME(n) ⊊ NTIME(n)` follows directly from `TimeConstructible t`. -/
theorem ppst_1983_dtime_ne_ntime_of_logStar_rate
    (S : HasPushdownSegregator) (hRate : S.rate = logStar)
    (M4 : HasPPSTSigma4Machine S) (U : HasLinearUniversalNTIME)
    (ht : TimeConstructible (fun n => n * max 1 (logStar n))) :
    (∀ L : Word → Bool, InDTIME id L → InNTIME id L) ∧
    (∃ L : Word → Bool, InNTIME id L ∧ ¬ InDTIME id L) := by
  let t : Nat → Nat := fun n => n * max 1 (logStar n)
  have ht_le : ∀ n, n ≤ t n := fun n =>
    le_trans (by simp) (Nat.mul_le_mul_left n (Nat.le_max_left 1 (logStar n)))
  have hspeed : ∀ n, t n ≤ 1 * (n + 1) * max 1 (S.rate (t n)) := by
    intro n
    rw [one_mul, hRate]
    have hm : max 1 (logStar n) ≤ max 1 (logStar (t n)) :=
      max_le_max le_rfl (logStar_mono (ht_le n))
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ n)) (Nat.mul_le_mul_left (n + 1) hm)
  have hsuper : ∀ C : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → C * (n + 1) ≤ t n := by
    intro C
    obtain ⟨N₀, hN₀⟩ := logStar_unbounded (2 * C)
    refine ⟨max N₀ 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
    have hlog : 2 * C ≤ max 1 (logStar n) :=
      le_trans (hN₀ n (le_trans (le_max_left N₀ 1) hn)) (le_max_right 1 _)
    have h2 : n + 1 ≤ 2 * n := by omega
    calc C * (n + 1) ≤ C * (2 * n) := Nat.mul_le_mul_left C h2
      _ = n * (2 * C) := by ring
      _ ≤ n * max 1 (logStar n) := Nat.mul_le_mul_left n hlog
  exact ppst_1983_dtime_ne_ntime S M4 U le_rfl ht ht_le hspeed hsuper

/-! ## Section 4: Weakly-Superlinear Separation `DTIME(t) ⊊ NTIME(t)` -/

/-- **Superlinear Alternation Collapse (`dtime_t_eq_ntime_t_collapses_sigma_k_linear`):**
if `NTIME(t) ⊆ DTIME(t)` for a monotone, linearly-scalable bound `t ≥ id`, then for EVERY
constant `m : Nat`, linear-time `Σ_m-TIME(n)` collapses directly into `DTIME(t)`. -/
theorem dtime_t_eq_ntime_t_collapses_sigma_k_linear
    {t : Nat → Nat} (ht_le : ∀ n, n ≤ t n) (ht_mono : Monotone t)
    (ht_lin : ∀ c : Nat, ∃ C ≥ 1, ∀ n, t (c * (n + 1)) ≤ C * (t n + 1))
    (hEq : ∀ L : Word → Bool, InNTIME t L → InDTIME t L) :
    ∀ (m : Nat) (L : Word → Bool), InSigmaTime m id L → InDTIME t L := by
  intro m
  induction m with
  | zero =>
      intro L hL
      exact inDTIME_mono (c₀ := 1) (fun n => by have := ht_le n; dsimp [id]; omega)
        (inSigmaTime_zero_iff_inDTIME.mp hL)
  | succ m ih =>
      intro L hL
      obtain ⟨c_w, hcw, R_pos, hR_pi, hL_char⟩ := peel_sigma_succ_to_pi hL
      have hR_dtime : InDTIME t R_pos := by
        have h := inDTIME_complement (ih (fun z => ! R_pos z) (inPiTime_iff_co_inSigmaTime.mp hR_pi))
        simpa only [Bool.not_not] using h
      have hL_ntime : InNTIME t L :=
        inNTIME_of_dtime_pair_witness hcw ht_le ht_mono ht_lin hR_dtime hL_char
      exact hEq L hL_ntime

/-- **PPST (1983) Weakly-Superlinear Separation (`ppst_1983_weakly_superlinear_separation`):**
for any monotone, linearly-scalable `t ≥ id` and any time-constructible `T ≥ id` such that
`t = o(T)` and `(t ∘ T)(n) ≤ C₀ * (n + 1) * max 1 (S.rate ((t ∘ T) n))` (e.g.
`t(n) = n * (log* n)^{1/3}`, `T(n) = n * (log* n)^{2/3}`), we obtain `DTIME(t) ⊊ NTIME(t)`. -/
theorem ppst_1983_weakly_superlinear_separation
    (S : HasPushdownSegregator) (M4 : HasPPSTSigma4Machine S) (U : HasLinearUniversalNTIME)
    {t T : Nat → Nat} {C₀ : Nat} (hC₀ : 1 ≤ C₀)
    (ht_le : ∀ n, n ≤ t n) (ht_mono : Monotone t)
    (ht_lin : ∀ c : Nat, ∃ C ≥ 1, ∀ n, t (c * (n + 1)) ≤ C * (t n + 1))
    (hT : TimeConstructible T) (hT_le : ∀ n, n ≤ T n)
    (ho : ∀ C : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → C * (t n + 1) ≤ T n)
    (hspeed : ∀ n, t (T n) ≤ C₀ * (n + 1) * max 1 (S.rate (t (T n)))) :
    (∀ L : Word → Bool, InDTIME t L → InNTIME t L) ∧
    (∃ L : Word → Bool, InNTIME t L ∧ ¬ InDTIME t L) := by
  refine ⟨fun _ h => inDTIME_subset_inNTIME h, ?_⟩
  by_contra hnot
  push Not at hnot
  have hU_D : InDTIME t U.univLang :=
    linear_universal_dtime_of_superlinear_eq U ht_le hnot
  obtain ⟨L_diag, hL_tT, hL_not_t⟩ :=
    sharp_dtime_hierarchy_of_linear_universal U ht_le ht_mono ht_lin hU_D hT hT_le ho
  have htT_le : ∀ n, n ≤ t (T n) := fun n => le_trans (hT_le n) (ht_le (T n))
  have hL_sig4 : InSigmaTime 4 id L_diag :=
    ppst_sigma4_linear_speedup S M4 hC₀ htT_le hspeed hL_tT
  have hL_t : InDTIME t L_diag :=
    dtime_t_eq_ntime_t_collapses_sigma_k_linear ht_le ht_mono ht_lin hnot 4 L_diag hL_sig4
  exact hL_not_t hL_t

end PPSTLinearTimeSeparationTheorem

end PNP
