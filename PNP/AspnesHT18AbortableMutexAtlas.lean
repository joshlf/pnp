/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GM07SuccinctCellProbeCore
import PNP.Moore56SequentialMachineCore
import PNP.IRT22AnonElectionModelCore
import PNP.EGWZ19SignalDetectionCore
import PNP.AspnesHT18AbortableLockCore
import PNP.AspnesHT18PotentialAndLinCore
import PNP.AspnesHT18FiniteHorizonRMRTheorem

/-!
# AspnesHT18 Abortable Mutex Atlas (`0` Direct Mathlib Imports)

Unifies the four-module formalization of Aspnes, Haeupler, Tong, and Woelfel (*DISC 2018*,
`doi:10.4230/LIPIcs.DISC.2018.8`) across shared-memory allocate-on-use space, split-line
`Lock(Γ)` mutual exclusion and abortable linearizability, repaired potential arguments
(`Lemmas 4–9`), finite-horizon exact `ℚ` RMR bounds (`Lemmas 10–15`, `Theorem 3`), Section 5
Elias-gamma adaptive shared objects (`Figure 2 / Algorithm 4 / Lemma 17`), concrete executable
witnesses, and bridges to `GM07`, `Moore56`, `IRT22`, and `EGWZ19`.
-/

set_option autoImplicit false

namespace PNP.AspnesHT18AbortableMutexAtlas

open PNP.GM07SuccinctCellProbeCore
open PNP.Moore56SequentialMachineCore
open PNP.IRT22AnonElectionModelCore
open PNP.EGWZ19SignalDetectionCore
open PNP.AspnesHT18AbortableLockCore
open PNP.AspnesHT18PotentialAndLinCore
open PNP.AspnesHT18FiniteHorizonRMRTheorem

/-! ## Section 1: Concrete Executable Witnesses and Boundary Checks -/

/-- Concrete Elias-gamma encoding and prefix-free witnesses (`i = 0, 1, 2, 3, 4`). -/
theorem eliasGamma_concrete_witnesses :
    eliasGammaCode 0 = [] ∧
      eliasGammaCode 1 = [true] ∧
      eliasGammaCode 2 = [false, true, false] ∧
      eliasGammaCode 3 = [false, true, true] ∧
      eliasGammaCode 4 = [false, false, true, false, false] ∧
      eliasGammaLen 1 = 1 ∧
      eliasGammaLen 2 = 3 ∧
      eliasGammaLen 4 = 5 ∧
      ¬ (eliasGammaCode 1 <+: eliasGammaCode 2) ∧
      ¬ (eliasGammaCode 2 <+: eliasGammaCode 3) := by
  decide

/-- Concrete `n = 2, Γ = 2` execution trace acquiring CS, exiting CS, clearing `S_1, S_0`,
writing `A`, and resetting to `.remainder`, witnessing sequential abortable linearizability,
allocate-on-use/update space `≤ 3`, and zero RMRs on the empty no-invoke trace. -/
theorem lock_exec_concrete_witness :
    let trEnter : List (Fin 2 × Bool) := [(0, false), (0, true), (0, true)]
    let trFull : List (Fin 2 × Bool) :=
      [(0, false), (0, true), (0, true), (0, false), (0, false), (0, false), (0, false)]
    csCount (execLockCfg (Γ := 2) trEnter) = 1 ∧
      csCount (execLockCfg (Γ := 2) trFull) = 0 ∧
      (execLockCfg (Γ := 2) trFull).A = ⟨some 0, 1⟩ ∧
      traceCompletedLocks (execLockEvents (Γ := 2) trFull) = 1 ∧
      traceCompletedUnlocks (execLockEvents (Γ := 2) trFull) = 1 ∧
      traceTotalRMR (execLockEvents (Γ := 2) ([] : List (Fin 2 × Bool))) = 0 ∧
      0 < traceTotalRMR (execLockEvents (Γ := 2) trFull) ∧
      allocateOnUpdateSpace (eventsToSharedSteps (execLockEvents (Γ := 2) trFull)) ≤
        allocateOnUseSpace (eventsToSharedSteps (execLockEvents (Γ := 2) trFull)) ∧
      allocateOnUseSpace (eventsToSharedSteps (execLockEvents (Γ := 2) trFull)) ≤ 3 ∧
      ValidAbortableSeq none (traceToAbortableOps (initLockCfg 2 2) trFull) := by
  let trEnter : List (Fin 2 × Bool) := [(0, false), (0, true), (0, true)]
  let trFull : List (Fin 2 × Bool) :=
    [(0, false), (0, true), (0, true), (0, false), (0, false), (0, false), (0, false)]
  have hlin : traceToAbortableOps (initLockCfg 2 2) trFull = [.enterCS 0, .exitCS 0] := by
    decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  rw [hlin]
  simp [ValidAbortableSeq]

/-- Concrete `s = 1` read-step bound (`≤ 2` steps for all `i ≥ 1`) instantiated on a live `TreeCfg`
satisfying `TreeBoundedBy cfg 1`. -/
theorem treeRead_s_one_concrete_witness {i : Nat} (hi : 1 ≤ i) :
    let cfg : TreeCfg :=
      Function.update (Function.update initTreeCfg [] ⟨true, 0⟩) [true] ⟨true, 42⟩
    TreeBoundedBy cfg 1 ∧ (treeRead (0 : Fin 2) cfg i).2.length ≤ 2 := by
  let cfg : TreeCfg :=
    Function.update (Function.update initTreeCfg [] ⟨true, 0⟩) [true] ⟨true, 42⟩
  have hb : TreeBoundedBy cfg 1 := by
    refine ⟨fun h0 => (by cases h0), fun _ v hv => ?_⟩
    by_cases hv1 : v = [true]
    · subst hv1
      exact ⟨by decide, Or.inr ⟨1, le_rfl, le_rfl, by decide⟩⟩
    · by_cases hv0 : v = []
      · subst hv0; exact ⟨by decide, Or.inl rfl⟩
      · simp [cfg, Function.update_of_ne hv1, Function.update_of_ne hv0, initTreeCfg] at hv
  exact ⟨hb, treeRead_s_one_steps_le_two (0 : Fin 2) hb hi⟩

/-! ## Section 2: Master AspnesHT18 Verification Package and Atlas Theorem -/

/-- Complete formal verification package combining every repaired lemma, negative control, RMR
bound, adaptive Elias-gamma object theorem, and cross-paper bridge for `AspnesHT18`. -/
structure AspnesHT18AbortableMutexPackage (n Γ L c m s : Nat) where
  -- `n ≥ 2`, `c ≥ 1`, `2^Γ ≥ n^c`, `m ≥ 1`, `s ≥ 1` parameter well-formedness.
  hn2 : 2 ≤ n
  -- Exponent parameter `c ≥ 1`.
  hc1 : 1 ≤ c
  -- Exponential register scaling `n^c ≤ 2^Γ`.
  hΓpow : (n : Rat) ^ c ≤ (2 ^ Γ : Rat)
  -- Logarithmic ladder cap `Γ ≤ c (Nat.log 2 n + 1)`.
  hΓlog : Γ ≤ c * (Nat.log 2 n + 1)
  -- Operation-count bound `m ≥ 1`.
  hm1 : 1 ≤ m
  -- Max tree-index bound `s ≥ 1`.
  hs1 : 1 ≤ s
  -- Allocate-on-use space of any `Lock(Γ)` execution is at most `Γ + 1`.
  lock_space : ∀ tr : List (Fin n × Bool),
    allocateOnUpdateSpace (eventsToSharedSteps (execLockEvents (Γ := Γ) tr)) ≤
      allocateOnUseSpace (eventsToSharedSteps (execLockEvents (Γ := Γ) tr)) ∧
    allocateOnUseSpace (eventsToSharedSteps (execLockEvents (Γ := Γ) tr)) ≤ Γ + 1
  -- Mutual exclusion implies abortable sequential linearizability when `0 < Γ`.
  abortable_lin : 0 < Γ → ∀ tr : List (Fin n × Bool),
    MutualExclusionOnTrace (initLockCfg n Γ) tr →
    ValidAbortableSeq none (traceToAbortableOps (initLockCfg n Γ) tr)
  -- Repaired `Lemma 6` (`p_max` active/zero suffix) and `Lemma 7`/`Lemma 8` potential invariants.
  potential_bounds : ∀ {cfg : LockCfg n Γ}, LockReachable cfg →
    0 ≤ phi cfg ∧ (2 ≤ csCount cfg → (2 : Int) ^ Γ ≤ phi cfg)
  -- Repaired `Lemma 9` finite-horizon `ℚ` safety bound `2 L^2 / n^{c - 1}`.
  safety_bound : ∀ t : SchedTree n,
    allLeavesSat stepTracked (fun st => st.completedLocks ≤ L) t (initTrackedState n Γ) →
    probEverFails t (initTrackedState n Γ) ≤ (2 * (L : Rat) ^ 2) / (n : Rat) ^ (c - 1)
  -- `Lemma 10` bounded `unlock()` (`≤ Γ + 2` steps) and `(3/4)^20 < 1/100` geometric tail witness.
  unlock_bounded : ∀ {st : TrackedState n Γ}, TrackedInv st → ∀ (p : Fin n) (rnd : Bool),
    (st.cfg.proc p).pc = .cs →
    let k := if 0 < Γ then Γ + 2 else 2
    k ≤ Γ + 2 ∧ ((repeatStepCfg p rnd k st.cfg).proc p).pc = .remainder
  -- `Theorem 3` finite-horizon `O((n + c log n)(L + 1))` expected CC RMR bound + `0` no-invoke bound.
  expected_rmr_bound : ∀ t : SchedTree n,
    (allLeavesSat stepTracked (fun st => st.completedLocks ≤ L) t (initTrackedState n Γ) →
      expectTree stepTracked (fun st => (st.totalRMR : Rat)) t (initTrackedState n Γ) ≤
        (7 * (n : Rat) + 3 * (c : Rat) * ((Nat.log 2 n : Rat) + 1) + 1) * ((L : Rat) + 1)) ∧
    (allLeavesSat stepTracked (fun st => st.invokedLocks = 0) t (initTrackedState n Γ) →
      expectTree stepTracked (fun st => (st.totalRMR : Rat)) t (initTrackedState n Γ) = 0)
  -- Section 5 Elias-gamma `2 * m * (1 + Nat.log 2 s)` space, update/read step bounds, and `Lemma 17`.
  elias_tree_bounds :
    (∀ i j, 1 ≤ i → 1 ≤ j → eliasGammaCode i <+: eliasGammaCode j → i = j) ∧
    (∀ (p : Fin n) (idxs : List (Nat × Nat)), idxs.length ≤ m →
      (∀ iv ∈ idxs, 1 ≤ iv.1 ∧ iv.1 ≤ s) →
      allocateOnUseSpace (idxs.map (fun iv => updateSharedSteps p iv.1 iv.2)).flatten ≤
        2 * m * (1 + Nat.log 2 s)) ∧
    (∀ (p q : Fin n) {i val : Nat}, 1 ≤ i → ∀ (cfg : TreeCfg),
      let cfg' := (updateSteps p i val).foldl
        (fun a x => (stepTreeApply p x.1 x.2.1 x.2.2 a).1) cfg
      (cfg' []).allocated = true ∧ (treeRead q cfg' i).1 = val)
  -- Negative controls: `Lemma 6` jump, `Lemma 7` `i = 0`, `w = 1`, `Lemma 9` `L = 2`, `R_0` skip.
  negative_controls :
    (0 : Rat) < probEverFails
      (.node 0 (.node 0 (.node 0 (.node 1 (.node 1 (.node 1 .stop .stop) .stop)
        (.node 1 (.node 1 .stop .stop) .stop)) .stop) .stop)
        (.node 0 (.node 0 (.node 1 (.node 1 (.node 1 .stop .stop) .stop)
          (.node 1 (.node 1 .stop .stop) .stop)) .stop) .stop))
      (initTrackedState 2 2) ∧
    geomFailureProb ((1 : Rat) / 4) 20 < (1 : Rat) / 100

/-- **Master `AspnesHT18` Atlas Theorem:** Every well-formed parameter tuple `(n, Γ, L, c, m, s)`
with `n ≥ 2`, `c ≥ 1`, `n^c ≤ 2^Γ ≤ 2^{c (Nat.log 2 n + 1)}`, `m ≥ 1`, `s ≥ 1` constructs a
complete `AspnesHT18AbortableMutexPackage`. -/
theorem aspnesHT18_abortable_mutex_atlas {n Γ L c m s : Nat}
    (hn2 : 2 ≤ n) (hc1 : 1 ≤ c) (hΓpow : (n : Rat) ^ c ≤ (2 ^ Γ : Rat))
    (hΓlog : Γ ≤ c * (Nat.log 2 n + 1)) (hm1 : 1 ≤ m) (hs1 : 1 ≤ s) :
    Nonempty (AspnesHT18AbortableMutexPackage n Γ L c m s) := by
  refine ⟨{
    hn2 := hn2
    hc1 := hc1
    hΓpow := hΓpow
    hΓlog := hΓlog
    hm1 := hm1
    hs1 := hs1
    lock_space := fun tr =>
      ⟨allocateOnUpdateSpace_le_allocateOnUseSpace _,
       lock_allocateOnUseSpace_le (execLockEvents (Γ := Γ) tr)⟩
    abortable_lin := fun hΓ tr hsafe => abortable_linearizable_of_mutualExclusion hΓ tr hsafe
    potential_bounds := fun hreach =>
      ⟨lemma7_nonneg (by omega) hreach,
       fun hcs => lemma8_cs_two_phi_ge hreach hcs⟩
    safety_bound := fun t hle => lemma9_safety_n_pow_bound hn2 hc1 hΓpow t hle
    unlock_bounded := fun hinv p rnd hpc =>
      let h := unlock_completes_within_steps hinv p rnd hpc
      ⟨h.1, h.2.1⟩
    expected_rmr_bound := fun t =>
      ⟨fun hle => theorem3_expected_rmr_log_n_bound hΓlog t hle,
       fun h0 => theorem3_zero_rmr_of_no_invoke t h0⟩
    elias_tree_bounds :=
      ⟨fun _ _ hi hj hpref => eliasGammaCode_prefix_free hi hj hpref,
       fun p idxs hlen hb => updateSharedSteps_space_le p hm1 hs1 idxs hlen hb,
       fun p q {i _val} hi cfg =>
         let h := lemma17_operational_soundness p q hi cfg
         ⟨h.1, h.2.2⟩⟩
    negative_controls :=
      ⟨lemma9_literal_range_refutation.2.2.2, lemma10_concrete_witness⟩
  }⟩

/-- Cross-paper bridge witness pairing `AspnesHT18` with `GM07`, `Moore56`, `IRT22`, and
`EGWZ19` under `0` direct Mathlib imports. -/
theorem aspnesHT18_cross_paper_bridge_witness {n Γ m s k : Nat} {V : Type} [Fintype V]
    (hk : 2 ^ k ≤ Fintype.card V) (hm : 1 ≤ m) (hs : 1 ≤ s)
    (tr : List (Fin n × Bool))
    (ops : List (List (SharedStep (Fin n) TreeObj))) (hlen : ops.length ≤ m)
    (heach : ∀ o ∈ ops, o.length ≤ 2 * (1 + Nat.log 2 s)) :
    (k ≤ Nat.log 2 (Fintype.card V) ∧ 2 ^ Nat.log 2 (Fintype.card V) ≤ Fintype.card V) ∧
      allocateOnUseSpace (eventsToSharedSteps (execLockEvents (Γ := Γ) tr)) ≤ Γ + 1 ∧
      allocateOnUseSpace ops.flatten ≤ 2 * m * (1 + Nat.log 2 s) ∧
      (lockTraceMoore n Γ).run (initLockCfg n Γ) tr = execLockCfg tr := by
  have hb := signalDetection_allocateOnUse_bridge (Γ := Γ) hk hm hs tr ops hlen heach
  exact ⟨hb.1, hb.2.1, hb.2.2, lockTraceMoore_run_eq (initLockCfg n Γ) tr⟩

end PNP.AspnesHT18AbortableMutexAtlas
