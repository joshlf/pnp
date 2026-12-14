/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.IRT22AnonElectionModelCore
import PNP.IRT22RingSymmetryImpossibility

/-!
# RMW Election Algorithms, Positive Bézout Theorem, and Tight Bounds (Imbs–Raynal–Taubenfeld 2022)

Complete constructive formalization of Algorithms 1 and 2, the positive Bézout theorem,
repaired inductive invariants, and exact space-feasibility characterizations from Sections 2.2–4
of:
- Damien Imbs, Michel Raynal, and Gadi Taubenfeld, *Election in Fully Anonymous Shared Memory
  Systems: Tight Space Bounds and Algorithms*, *SIROCCO 2022*, LNCS Vol. 13298,
  `https://doi.org/10.1007/978-3-031-09993-9_10` (full version:
  `https://doi.org/10.48550/arXiv.2203.02988`).

## Main Results and Audited Repairs

1. **Fair-Schedule Stabilization Infrastructure (Section 1):**
   - Monotone bounded sequences stabilize (`exists_stabilize_of_monotone_le`), and fair schedules
     hit every participating process at a minimal next step preserving its state
     (`exists_next_step_of_fair`).
2. **Algorithm 1 — Non-Mandatory RMW `d`-Election (Section 2, Theorem 2):**
   - Pure-`ℕ` threshold test `counter * (n - round + 1) < m`, register-ownership disjointness
     invariants (`Algo1Inv`), and **Repaired Lemma 1** (`algo1_repaired_lemma1`): in every
     reachable configuration `cfg` and every `1 ≤ r ≤ n - d + 1`, the instantaneous qualified
     set `algo1QualifiedSet cfg r` has cardinality at most `n - r + 1`.
   - **Lemma 2 (`algo1_lemma2_at_most_d_leaders`):** At most `d` processes are elected.
   - **Refutation of Literal Lemma 3 Off-by-1 (`algo1_round_le_n_sub_d_add_1`):** No process
     ever reaches round `n - d + 2`, refuting literal Lemma 3 at `r = n - d + 1`.
   - **Repaired Lemma 3 (`algo1_repaired_lemma3_at_least_one_leader`):** Every terminating
     execution with nonempty participation elects at least one leader via the maximum reached
     round `r*` and first `check` instant `t*`.
   - **Fair Termination & Exact Characterization (`irt22_theorem2_algo1_solves`,
     `irt22_nonmandatory_delection_iff`):** Non-mandatory RMW `d`-election is solvable iff
     `m ∈ M(n, d)`.
3. **Constructive Positive Bézout Identity & Algorithm 2 (Section 3, Theorems 4, 5, 7, Cor. 1):**
   - **Theorem 4 (`irt22_theorem4_positive_bezout`):** Computable minimal strictly positive
     integers `(u, v) ≥ (1, 1)` solving `u * m = v * n + d` whenever `gcd(m, n) ∣ d`
     (strictly enforcing `v ≥ 1` even when `m ∣ d`), plus minimality and reduced-equation form.
   - **Algorithm 2 (`irt22_theorem5_algo2_solves`, `irt22_mandatory_exact_delection_iff`):**
     Non-atomic register scan + CAS protocol with exact conservation `∑ R[x] = ∑ won_i + L`,
     verified non-atomic phase barrier (`seenSum ≥ v * n → ∀ q, won_q = v`), exact `d` leaders,
     and fair termination, proving mandatory exact `d`-election is solvable iff `gcd(m, n) ∣ d`.
   - **Corollary 1 (`irt22_corollary1_exact_gcd_election`) & Theorem 7
     (`irt22_theorem7_mandatory_delection_iff`):** Unconditional exact `gcd(m, n)`-election,
     and mandatory `d`-election solvable iff `gcd(m, n) ≤ d`.

The Appendix A single-register Algorithm 3 (`m = 1`), the explicit `(n = 5, d = 1, m = 7)`
counterexample refuting literal Lemma 1, and the cross-domain anchor bridges live in
`PNP.IRT22AnonElectionSpaceAtlas`.
-/

set_option autoImplicit false

namespace PNP.IRT22RMWAlgorithmsAndBezoutTheorem

open scoped BigOperators
open PNP.IRT22AnonElectionModelCore
open PNP.IRT22RingSymmetryImpossibility

/-! ## Section 1: Fair-Schedule Stabilization Helpers -/

/-- Any non-decreasing natural-number sequence bounded above by `B` eventually stabilizes. -/
theorem exists_stabilize_of_monotone_le :
    ∀ (B : ℕ) (f : ℕ → ℕ), (∀ t, f t ≤ f (t + 1)) → (∀ t, f t ≤ B) →
      ∃ T : ℕ, ∀ t ≥ T, f t = f T
  | 0, f, _, hle => ⟨0, fun t _ => by have h0 := hle 0; have ht := hle t; omega⟩
  | B + 1, f, hmono, hle => by
      have hmono_le : ∀ {a b}, a ≤ b → f a ≤ f b := by
        intro a b hab
        induction b with
        | zero =>
            have ha : a = 0 := by omega
            subst ha; exact le_refl _
        | succ b ih =>
            by_cases h : a = b + 1
            · subst h; exact le_refl _
            · exact le_trans (ih (by omega)) (hmono b)
      by_cases hhit : ∃ T, f T = B + 1
      · obtain ⟨T, hT⟩ := hhit
        refine ⟨T, fun t ht => ?_⟩
        have h1 : B + 1 ≤ f t := hT ▸ hmono_le ht
        have h2 : f t ≤ B + 1 := hle t
        omega
      · push Not at hhit
        exact exists_stabilize_of_monotone_le B f hmono
          (fun t => by have := hle t; have := hhit t; omega)

/-- Under a fair schedule on `P`, for every `p ∈ P` and time `T`, there is a first time `t ≥ T`
at which `sched t = p`, so `p` does not take any step during `[T, t)`. -/
theorem exists_next_step_of_fair {n : ℕ} {P : Finset (Fin n)} {sched : ℕ → Fin n}
    (hfair : IsFairSchedule P sched) {p : Fin n} (hp : p ∈ P) (T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ sched t = p ∧ ∀ t', T ≤ t' → t' < t → sched t' ≠ p := by
  classical
  have hex : ∃ d : ℕ, sched (T + d) = p := by
    obtain ⟨t, ht, hst⟩ := hfair.2 p hp T
    exact ⟨t - T, by rwa [Nat.add_sub_of_le ht]⟩
  let d := Nat.find hex
  refine ⟨T + d, by omega, Nat.find_spec hex, fun t' ht' hlt => ?_⟩
  have hlt' : t' - T < d := by omega
  have hne := Nat.find_min hex hlt'
  rwa [Nat.add_sub_of_le ht'] at hne

/-- Unfolding `stepAnonCfg` in terms of `A.step`. -/
theorem stepAnonCfg_eq {n m : ℕ} {S V : Type} [DecidableEq V]
    (A : AnonRMWAlgo m S V) (perms : MemPerms n m) (cfg : SysCfg n m S V) (p : Fin n) :
    stepAnonCfg A perms cfg p =
      match A.step (cfg.proc p) with
      | .done _ => cfg
      | .localStep next => ⟨cfg.mem, Function.update cfg.proc p next⟩
      | .memOp reg op cont =>
          let phys := perms p reg
          let res := applyRMW (cfg.mem phys) op
          ⟨Function.update cfg.mem phys res.1, Function.update cfg.proc p (cont res.2)⟩ := rfl

/-- One-step recurrence for `execAnon`. -/
theorem execAnon_succ {n m : ℕ} {S V : Type} [DecidableEq V]
    (A : AnonRMWAlgo m S V) (perms : MemPerms n m) (sched : ℕ → Fin n) (t : ℕ) :
    execAnon A perms sched (t + 1) =
      stepAnonCfg A perms (execAnon A perms sched t) (sched t) := rfl

/-- Unscheduled processes keep their local state across a step of `execAnon`. -/
theorem execAnon_proc_ne {n m : ℕ} {S V : Type} [DecidableEq V]
    (A : AnonRMWAlgo m S V) (perms : MemPerms n m) (sched : ℕ → Fin n) (t : ℕ)
    {q : Fin n} (hne : q ≠ sched t) :
    (execAnon A perms sched (t + 1)).proc q = (execAnon A perms sched t).proc q :=
  stepSymCfg_proc_ne (A.toSymRMWAlgo n) perms (execAnon A perms sched t) hne

/-- If process `p` is not scheduled during `[T, t)`, its local state at `t` equals its local
state at `T`. -/
theorem execAnon_proc_eq_of_unscheduled {n m : ℕ} {S V : Type} [DecidableEq V]
    (A : AnonRMWAlgo m S V) (perms : MemPerms n m) (sched : ℕ → Fin n)
    (p : Fin n) {T t : ℕ} (hTt : T ≤ t) (hun : ∀ t', T ≤ t' → t' < t → sched t' ≠ p) :
    (execAnon A perms sched t).proc p = (execAnon A perms sched T).proc p := by
  induction t with
  | zero =>
      have h0 : T = 0 := by omega
      subst h0; rfl
  | succ t ih =>
      by_cases hEq : T = t + 1
      · subst hEq; rfl
      · rw [execAnon_proc_ne A perms sched t (hun t (by omega) (Nat.lt_succ_self t)).symm]
        exact ih (by omega) (fun t' h1 h2 => hun t' h1 (by omega))

/-- If every scheduled process lies in `P`, then any process `p ∉ P` remains in `A.initState`
forever. -/
theorem execAnon_proc_init_of_not_mem {n m : ℕ} {S V : Type} [DecidableEq V]
    (A : AnonRMWAlgo m S V) (perms : MemPerms n m) {P : Finset (Fin n)} {sched : ℕ → Fin n}
    (hP : ∀ t, sched t ∈ P) {p : Fin n} (hp : p ∉ P) (t : ℕ) :
    (execAnon A perms sched t).proc p = A.initState := by
  have hun : ∀ t', 0 ≤ t' → t' < t → sched t' ≠ p := fun t' _ _ hEq => hp (hEq ▸ hP t')
  simpa [execAnon, execSym, initSymCfg, AnonRMWAlgo.toSymRMWAlgo] using
    execAnon_proc_eq_of_unscheduled A perms sched p (Nat.zero_le t) hun

/-- Cardinality of a `Finset` filter after updating one Boolean entry from `false` to `true`. -/
private theorem card_filter_update_true {m : ℕ} (f : Fin m → Bool) (k : Fin m)
    (hf : f k = false) :
    (Finset.univ.filter (fun j : Fin m => Function.update f k true j = true)).card =
      (Finset.univ.filter (fun j : Fin m => f j = true)).card + 1 := by
  have hset : Finset.univ.filter (fun j : Fin m => Function.update f k true j = true) =
      insert k (Finset.univ.filter (fun j : Fin m => f j = true)) := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [Function.update]
    · simp [Function.update, hjk]
  have hnotmem : k ∉ Finset.univ.filter (fun j : Fin m => f j = true) := by simp [hf]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- Cardinality of a `Finset` filter after updating one Boolean entry from `true` to `false`. -/
private theorem card_filter_update_false {m : ℕ} (f : Fin m → Bool) (k : Fin m)
    (hf : f k = true) :
    (Finset.univ.filter (fun j : Fin m => Function.update f k false j = true)).card =
      (Finset.univ.filter (fun j : Fin m => f j = true)).card - 1 := by
  have hset : Finset.univ.filter (fun j : Fin m => Function.update f k false j = true) =
      (Finset.univ.filter (fun j : Fin m => f j = true)).erase k := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [Function.update]
    · simp [Function.update, hjk]
  have hmem : k ∈ Finset.univ.filter (fun j : Fin m => f j = true) := by simp [hf]
  rw [hset, Finset.card_erase_of_mem hmem]

/-! ## Section 2: Algorithm 1 — Non-Mandatory RMW `d`-Election -/

/-- Control-flow phases of a process executing Algorithm 1 (Figure 2). -/
inductive Algo1Phase
  | inc
  | writeOwned (j : ℕ)
  | scanRead (j : ℕ)
  | scanCas (j : ℕ)
  | check
  | freeOwned (j : ℕ)
  | leader
  | notLeader
  deriving DecidableEq, Repr

/-- Local state of an anonymous process executing Algorithm 1 over `m` registers. -/
structure Algo1State (m : ℕ) where
  -- Current control-flow phase.
  phase : Algo1Phase
  -- Current round number `round_i ∈ {0, ..., n - d + 1}`.
  round : ℕ
  -- Local ownership bitmap `myview_i : Fin m → Bool`.
  myview : Fin m → Bool
  -- Number of registers currently owned by this process (`counter_i`).
  counter : ℕ

/-- Initial local state of every process in Algorithm 1. -/
def algo1Init (m : ℕ) : Algo1State m :=
  ⟨.inc, 0, fun _ => false, 0⟩

/-- Single atomic action of Algorithm 1 (using exact pure-`ℕ` test
`counter * (n - round + 1) < m` at line 10). -/
def algo1Step (n d m : ℕ) (s : Algo1State m) : RMWAction m (Algo1State m) ℕ :=
  match s.phase with
  | .leader => .done .leader
  | .notLeader => .done .notLeader
  | .inc => .localStep { s with phase := .writeOwned 0, round := s.round + 1 }
  | .writeOwned j =>
      if hj : j < m then
        if s.myview ⟨j, hj⟩ = true then
          .memOp ⟨j, hj⟩ (.write s.round) (fun _ => { s with phase := .writeOwned (j + 1) })
        else
          .localStep { s with phase := .writeOwned (j + 1) }
      else
        .localStep { s with phase := .scanRead 0 }
  | .scanRead j =>
      if hj : j < m then
        .memOp ⟨j, hj⟩ .read (fun out =>
          match out with
          | .readVal v =>
              if v < s.round then { s with phase := .scanCas j }
              else { s with phase := .scanRead (j + 1) }
          | _ => s)
      else
        .localStep { s with phase := .check }
  | .scanCas j =>
      if hj : j < m then
        .memOp ⟨j, hj⟩ (.cas 0 s.round) (fun out =>
          match out with
          | .casRes true =>
              { s with
                phase := .scanRead (j + 1)
                myview := Function.update s.myview ⟨j, hj⟩ true
                counter := s.counter + 1 }
          | _ => { s with phase := .scanRead j })
      else
        .localStep { s with phase := .check }
  | .check =>
      if s.counter * (n - s.round + 1) < m then
        .localStep { s with phase := .freeOwned 0 }
      else if s.round = n - d + 1 then
        .localStep { s with phase := .leader }
      else
        .localStep { s with phase := .inc }
  | .freeOwned j =>
      if hj : j < m then
        if s.myview ⟨j, hj⟩ = true then
          .memOp ⟨j, hj⟩ (.write 0) (fun _ =>
            { s with
              phase := .freeOwned (j + 1)
              myview := Function.update s.myview ⟨j, hj⟩ false
              counter := s.counter - 1 })
        else
          .localStep { s with phase := .freeOwned (j + 1) }
      else
        .localStep { s with phase := .notLeader }

/-- Algorithm 1 packaged as a fully anonymous RMW algorithm over `m` registers initialized
to `0`. -/
def algo1 (n d m : ℕ) : AnonRMWAlgo m (Algo1State m) ℕ where
  initState := algo1Init m
  initVal := 0
  step := algo1Step n d m

/-- Decision characterization for Algorithm 1. -/
theorem algo1_decision_eq_leader (n d m : ℕ) (s : Algo1State m) :
    (algo1 n d m).decision s = some .leader ↔ s.phase = .leader := by
  unfold AnonRMWAlgo.decision algo1 algo1Step
  cases hph : s.phase <;> simp only [hph] <;>
    (try split_ifs) <;> simp [RMWAction.decision?]

/-- Termination characterization for Algorithm 1. -/
theorem algo1_decision_isSome (n d m : ℕ) (s : Algo1State m) :
    ((algo1 n d m).decision s).isSome ↔ s.phase = .leader ∨ s.phase = .notLeader := by
  unfold AnonRMWAlgo.decision algo1 algo1Step
  cases hph : s.phase <;> simp only [hph] <;>
    (try split_ifs) <;> simp [RMWAction.decision?]

/-- Ownership predicate for Algorithm 1: process `p` owns physical register `x` iff its local
bitmap marks `(perms p).symm x` as `true`. -/
def owns1 {n m : ℕ} (perms : MemPerms n m) (cfg : SysCfg n m (Algo1State m) ℕ)
    (p : Fin n) (x : Fin m) : Prop :=
  (cfg.proc p).myview ((perms p).symm x) = true

/-- Instantaneous qualification predicate `Qualified(cfg, r)` (repairing Lemma 1):
process `p` is qualified for round `r` in configuration `cfg` iff it has passed round `r - 1`
without withdrawing (or is still eligible at `r = 1`). -/
def algo1Qualified {n m : ℕ} (cfg : SysCfg n m (Algo1State m) ℕ) (r : ℕ) (p : Fin n) : Prop :=
  match (cfg.proc p).phase with
  | .inc => r ≤ (cfg.proc p).round + 1
  | .writeOwned _ | .scanRead _ | .scanCas _ | .check | .leader => r ≤ (cfg.proc p).round
  | .freeOwned _ | .notLeader => False

/-- Decidability of `algo1Qualified`. -/
instance instDecidableAlgo1Qualified {n m : ℕ} (cfg : SysCfg n m (Algo1State m) ℕ)
    (r : ℕ) (p : Fin n) : Decidable (algo1Qualified cfg r p) := by
  unfold algo1Qualified
  cases (cfg.proc p).phase <;> infer_instance

/-- Finite set of processes currently qualified for round `r` in configuration `cfg`. -/
def algo1QualifiedSet {n m : ℕ} (cfg : SysCfg n m (Algo1State m) ℕ) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (algo1Qualified cfg r)

/-- Per-process local invariant of Algorithm 1 (independent of other processes and memory). -/
structure Algo1ProcInv (n d m : ℕ) (s : Algo1State m) : Prop where
  -- Round never exceeds `n - d + 1`.
  round_le : s.round ≤ n - d + 1
  -- Processes in `.inc` have strictly fewer than `n - d + 1` completed rounds.
  inc_lt : s.phase = .inc → s.round < n - d + 1
  -- Processes outside `.inc` are at round at least `1`.
  round_pos : s.phase ≠ .inc → 1 ≤ s.round
  -- A process at round `0` owns no registers.
  round_zero_empty : s.round = 0 → ∀ j, s.myview j = false
  -- A withdrawn process in `.notLeader` owns no registers.
  notLeader_empty : s.phase = .notLeader → ∀ j, s.myview j = false
  -- All indices `< k` have already been freed during `.freeOwned k`.
  freeOwned_cleared : ∀ k (j : Fin m), s.phase = .freeOwned k → j.val < k → s.myview j = false
  -- Elected leaders are at the final round `n - d + 1`.
  leader_round : s.phase = .leader → s.round = n - d + 1
  -- `counter` equals the exact number of `true` entries in `myview`.
  counter_eq : s.counter = (Finset.univ.filter (fun j : Fin m => s.myview j = true)).card
  -- `scanCas j` is only entered on an index not currently owned.
  scanCas_not_owned : ∀ j (hj : j < m), s.phase = .scanCas j → s.myview ⟨j, hj⟩ = false
  -- Loop index bounds across phases.
  phase_j_le :
    (∀ j, s.phase = .writeOwned j → j ≤ m) ∧
    (∀ j, s.phase = .scanRead j → j ≤ m) ∧
    (∀ j, s.phase = .scanCas j → j < m) ∧
    (∀ j, s.phase = .freeOwned j → j ≤ m)
  -- Qualification counter lower bounds preserved from passing previous `check` gates.
  qual_bound_inc : s.phase = .inc → 1 ≤ s.round → m ≤ s.counter * (n - s.round + 1)
  qual_bound_leader : s.phase = .leader → m ≤ s.counter * d
  qual_bound_active :
    (∀ k, s.phase ≠ .freeOwned k) → s.phase ≠ .notLeader →
    s.phase ≠ .inc → 2 ≤ s.round → m ≤ s.counter * (n - s.round + 2)

/-- Complete inductive safety invariant for Algorithm 1. -/
structure Algo1Inv {n m : ℕ} (d : ℕ) (perms : MemPerms n m)
    (cfg : SysCfg n m (Algo1State m) ℕ) : Prop where
  -- Per-process local invariant holds for every process.
  proc_inv : ∀ p, Algo1ProcInv n d m (cfg.proc p)
  -- A physical register holds a nonzero value iff some process owns it.
  mem_nonzero_iff : ∀ x : Fin m, cfg.mem x ≠ 0 ↔ ∃ p, owns1 perms cfg p x
  -- At most one process owns any given physical register.
  owner_unique : ∀ p q x, owns1 perms cfg p x → owns1 perms cfg q x → p = q
  -- Value invariant on owned registers: `round - 1` before `writeOwned` updates them, else `round`.
  mem_val_owned : ∀ p x, owns1 perms cfg p x →
    match (cfg.proc p).phase with
    | .writeOwned k =>
        if k ≤ ((perms p).symm x).val then
          cfg.mem x = (cfg.proc p).round - 1 ∧ 2 ≤ (cfg.proc p).round
        else cfg.mem x = (cfg.proc p).round
    | _ => cfg.mem x = (cfg.proc p).round

/-- Initial configuration of Algorithm 1 satisfies `Algo1Inv`. -/
theorem algo1Inv_init {n d m : ℕ} (perms : MemPerms n m) :
    Algo1Inv d perms (initAnonCfg n (algo1 n d m)) := by
  refine
    { proc_inv := fun _ =>
        { round_le := Nat.zero_le _
          inc_lt := fun _ => by change 0 < n - d + 1; omega
          round_pos := fun h => False.elim (h rfl)
          round_zero_empty := fun _ _ => rfl
          notLeader_empty := fun h => by cases h
          freeOwned_cleared := fun _ _ h => by cases h
          leader_round := fun h => by cases h
          counter_eq := by simp [initAnonCfg, algo1, algo1Init]
          scanCas_not_owned := fun _ _ h => by cases h
          phase_j_le := ⟨(fun _ h => by cases h), (fun _ h => by cases h),
            (fun _ h => by cases h), (fun _ h => by cases h)⟩
          qual_bound_inc := fun _ hr => by change 1 ≤ 0 at hr; omega
          qual_bound_leader := fun h => by cases h
          qual_bound_active := fun _ _ h => False.elim (h rfl) }
      mem_nonzero_iff := fun _ => by simp [initAnonCfg, algo1, algo1Init, owns1]
      owner_unique := fun _ _ _ h => by simp [initAnonCfg, algo1, algo1Init, owns1] at h
      mem_val_owned := fun _ _ h => by simp [initAnonCfg, algo1, algo1Init, owns1] at h }

/-- Factored invariant preservation for Algorithm 1 transitions updating only `cfg.proc p`
without modifying `cfg.mem` or `(cfg.proc p).myview`. -/
private theorem algo1Inv_update_local {n d m : ℕ} {perms : MemPerms n m}
    {cfg : SysCfg n m (Algo1State m) ℕ} (hinv : Algo1Inv d perms cfg)
    (p : Fin n) (s' : Algo1State m)
    (hmy : s'.myview = (cfg.proc p).myview)
    (hproc : Algo1ProcInv n d m s')
    (hval : ∀ x, owns1 perms cfg p x →
      match s'.phase with
      | .writeOwned k =>
          if k ≤ ((perms p).symm x).val then cfg.mem x = s'.round - 1 ∧ 2 ≤ s'.round
          else cfg.mem x = s'.round
      | _ => cfg.mem x = s'.round) :
    Algo1Inv d perms ⟨cfg.mem, Function.update cfg.proc p s'⟩ := by
  have howns : ∀ q x, owns1 perms ⟨cfg.mem, Function.update cfg.proc p s'⟩ q x ↔
      owns1 perms cfg q x := by
    intro q x
    by_cases hqp : q = p
    · subst hqp; simp [owns1, Function.update, hmy]
    · simp [owns1, Function.update, hqp]
  refine
    { proc_inv := fun q => by
        by_cases hqp : q = p
        · subst hqp; simpa [Function.update] using hproc
        · simpa [Function.update, hqp] using hinv.proc_inv q
      mem_nonzero_iff := fun x => by
        rw [hinv.mem_nonzero_iff x]
        exact exists_congr (fun q => (howns q x).symm)
      owner_unique := fun q₁ q₂ x h1 h2 =>
        hinv.owner_unique q₁ q₂ x ((howns q₁ x).mp h1) ((howns q₂ x).mp h2)
      mem_val_owned := fun q x hq => by
        by_cases hqp : q = p
        · subst hqp; simpa [Function.update] using hval x ((howns q x).mp hq)
        · simpa [Function.update, hqp] using hinv.mem_val_owned q x ((howns q x).mp hq) }

/-- Helper constructing `Algo1ProcInv` when only `phase` changes to an active non-terminal phase. -/
private theorem algo1ProcInv_active_phase {n d m : ℕ} {s : Algo1State m}
    (hp : Algo1ProcInv n d m s) (hrpos : 1 ≤ s.round)
    (hqact : 2 ≤ s.round → m ≤ s.counter * (n - s.round + 2))
    (ph' : Algo1Phase)
    (hni : ph' ≠ .inc) (hnl : ph' ≠ .notLeader) (hlead : ph' ≠ .leader)
    (hfree : ∀ k, ph' ≠ .freeOwned k)
    (hcas : ∀ j (hj : j < m), ph' = .scanCas j → s.myview ⟨j, hj⟩ = false)
    (hjle : (∀ j, ph' = .writeOwned j → j ≤ m) ∧ (∀ j, ph' = .scanRead j → j ≤ m) ∧
      (∀ j, ph' = .scanCas j → j < m) ∧ (∀ j, ph' = .freeOwned j → j ≤ m)) :
    Algo1ProcInv n d m { s with phase := ph' } :=
  { round_le := hp.round_le
    inc_lt := fun h => False.elim (hni h)
    round_pos := fun _ => hrpos
    round_zero_empty := fun h => by dsimp only at h; omega
    notLeader_empty := fun h => False.elim (hnl h)
    freeOwned_cleared := fun k _ h => False.elim (hfree k h)
    leader_round := fun h => False.elim (hlead h)
    counter_eq := hp.counter_eq
    scanCas_not_owned := hcas
    phase_j_le := hjle
    qual_bound_inc := fun h => False.elim (hni h)
    qual_bound_leader := fun h => False.elim (hlead h)
    qual_bound_active := fun _ _ _ hr => hqact hr }

/-- Every atomic step of Algorithm 1 preserves `Algo1Inv`. -/
theorem algo1Inv_step {n d m : ℕ} (hd : 1 ≤ d) (hdn : d < n) (perms : MemPerms n m)
    {cfg : SysCfg n m (Algo1State m) ℕ} (hinv : Algo1Inv d perms cfg) (p : Fin n) :
    Algo1Inv d perms (stepAnonCfg (algo1 n d m) perms cfg p) := by
  rw [stepAnonCfg_eq]
  simp only [algo1]
  have hp := hinv.proc_inv p
  have hrle := hp.round_le
  cases hph : (cfg.proc p).phase with
  | leader => simpa [algo1Step, hph] using hinv
  | notLeader => simpa [algo1Step, hph] using hinv
  | inc =>
      simp only [algo1Step, hph]
      have hinc_lt := hp.inc_lt hph
      have hqb_inc := hp.qual_bound_inc hph
      refine algo1Inv_update_local hinv p _ rfl ?_ ?_
      · exact
          { round_le := by dsimp only; omega
            inc_lt := fun h => by cases h
            round_pos := fun _ => by dsimp only; omega
            round_zero_empty := fun h => by dsimp only at h; omega
            notLeader_empty := fun h => by cases h
            freeOwned_cleared := fun _ _ h => by cases h
            leader_round := fun h => by cases h
            counter_eq := hp.counter_eq
            scanCas_not_owned := fun _ _ h => by cases h
            phase_j_le := ⟨(fun _ h => by cases h; omega), (fun _ h => by cases h),
              (fun _ h => by cases h), (fun _ h => by cases h)⟩
            qual_bound_inc := fun h => by cases h
            qual_bound_leader := fun h => by cases h
            qual_bound_active := fun _ _ _ hr => by
              dsimp only at hr ⊢
              have hsub : n - ((cfg.proc p).round + 1) + 2 = n - (cfg.proc p).round + 1 := by omega
              rw [hsub]; exact hqb_inc (by omega) }
      · intro x hown
        have hval := hinv.mem_val_owned p x hown
        rw [hph] at hval
        have hrpos : 1 ≤ (cfg.proc p).round := by
          by_contra h0
          have hfl := hp.round_zero_empty (by omega) ((perms p).symm x)
          simp [owns1, hfl] at hown
        simp only [Nat.zero_le, ite_true]
        exact ⟨by simpa using hval, by omega⟩
  | writeOwned j =>
      simp only [algo1Step, hph]
      have hrpos : 1 ≤ (cfg.proc p).round := hp.round_pos (fun h => by rw [hph] at h; cases h)
      have hjle : j ≤ m := hp.phase_j_le.1 j hph
      have hqact_old : 2 ≤ (cfg.proc p).round →
          m ≤ (cfg.proc p).counter * (n - (cfg.proc p).round + 2) :=
        hp.qual_bound_active (fun _ h => by rw [hph] at h; cases h)
          (fun h => by rw [hph] at h; cases h) (fun h => by rw [hph] at h; cases h)
      by_cases hj : j < m
      · simp only [hj, dite_true]
        have hproc_next : Algo1ProcInv n d m { cfg.proc p with phase := .writeOwned (j + 1) } :=
          algo1ProcInv_active_phase hp hrpos hqact_old (.writeOwned (j + 1))
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
            (fun _ h => by cases h) (fun _ _ h => by cases h)
            ⟨(fun _ h => by cases h; omega), (fun _ h => by cases h),
             (fun _ h => by cases h), (fun _ h => by cases h)⟩
        by_cases hmy : (cfg.proc p).myview ⟨j, hj⟩ = true
        · simp only [hmy, ite_true, applyRMW]
          set phys : Fin m := perms p ⟨j, hj⟩
          have hp_owns : owns1 perms cfg p phys := by simp [owns1, phys, hmy]
          let s' : Algo1State m := { cfg.proc p with phase := .writeOwned (j + 1) }
          have howns : ∀ q x, owns1 perms
              ⟨Function.update cfg.mem phys (cfg.proc p).round,
                Function.update cfg.proc p s'⟩ q x ↔ owns1 perms cfg q x := by
            intro q x
            by_cases hqp : q = p
            · subst hqp; simp [owns1, Function.update, s']
            · simp [owns1, Function.update, hqp]
          refine
            { proc_inv := fun q => by
                by_cases hqp : q = p
                · subst hqp; simpa [Function.update] using hproc_next
                · simpa [Function.update, hqp] using hinv.proc_inv q
              mem_nonzero_iff := fun x => by
                by_cases hxp : x = phys
                · subst hxp; simp only [Function.update_self]
                  exact ⟨fun _ => ⟨p, (howns p phys).mpr hp_owns⟩, fun _ => by omega⟩
                · simp only [Function.update_of_ne hxp]
                  rw [hinv.mem_nonzero_iff x]
                  exact exists_congr (fun q => (howns q x).symm)
              owner_unique := fun q₁ q₂ x h1 h2 =>
                hinv.owner_unique q₁ q₂ x ((howns q₁ x).mp h1) ((howns q₂ x).mp h2)
              mem_val_owned := fun q x hq => by
                have hq' := (howns q x).mp hq
                by_cases hqp : q = p
                · subst hqp
                  have hval := hinv.mem_val_owned q x hq'
                  rw [hph] at hval
                  simp only [Function.update_self]
                  by_cases hxp : x = phys
                  · subst hxp
                    have hsymm : ((perms q).symm phys).val = j := by simp [phys]
                    have hnot : ¬ j + 1 ≤ ((perms q).symm phys).val := by omega
                    simp [hnot, Function.update]
                  · have hsymm_ne : ((perms q).symm x).val ≠ j := fun heq => hxp (by
                      have h2 := congrArg (perms q) (Fin.ext heq : (perms q).symm x = ⟨j, hj⟩)
                      simpa [phys] using h2)
                    simp only [Function.update_of_ne hxp]
                    by_cases hle1 : j + 1 ≤ ((perms q).symm x).val
                    · simpa [hle1, show j ≤ ((perms q).symm x).val by omega] using hval
                    · simpa [hle1, show ¬ j ≤ ((perms q).symm x).val by omega] using hval
                · have hxp : x ≠ phys := fun hEq => hqp (hinv.owner_unique q p x hq' (hEq ▸ hp_owns))
                  simpa [Function.update, hqp, hxp] using hinv.mem_val_owned q x hq' }
        · simp only [hmy]
          refine algo1Inv_update_local hinv p _ rfl hproc_next ?_
          intro x hown
          have hval := hinv.mem_val_owned p x hown
          rw [hph] at hval
          have hne : ((perms p).symm x).val ≠ j := fun heq => by
            have hfin : (perms p).symm x = ⟨j, hj⟩ := Fin.ext heq
            rw [owns1, hfin] at hown; exact hmy hown
          dsimp only
          by_cases hle1 : j + 1 ≤ ((perms p).symm x).val
          · simpa [hle1, show j ≤ ((perms p).symm x).val by omega] using hval
          · simpa [hle1, show ¬ j ≤ ((perms p).symm x).val by omega] using hval
      · simp only [hj, dite_false]
        have hjm : j = m := by omega
        refine algo1Inv_update_local hinv p _ rfl ?_ ?_
        · exact algo1ProcInv_active_phase hp hrpos hqact_old (.scanRead 0)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
            (fun _ h => by cases h) (fun _ _ h => by cases h)
            ⟨(fun _ h => by cases h), (fun _ h => by cases h; omega),
             (fun _ h => by cases h), (fun _ h => by cases h)⟩
        · intro x hown
          have hval := hinv.mem_val_owned p x hown
          rw [hph, hjm] at hval
          have hnot : ¬ m ≤ ((perms p).symm x).val := by have := ((perms p).symm x).isLt; omega
          simpa [hnot] using hval
  | scanRead j =>
      simp only [algo1Step, hph]
      have hrpos : 1 ≤ (cfg.proc p).round := hp.round_pos (fun h => by rw [hph] at h; cases h)
      have hqact_old : 2 ≤ (cfg.proc p).round →
          m ≤ (cfg.proc p).counter * (n - (cfg.proc p).round + 2) :=
        hp.qual_bound_active (fun _ h => by rw [hph] at h; cases h)
          (fun h => by rw [hph] at h; cases h) (fun h => by rw [hph] at h; cases h)
      have hval_old : ∀ x, owns1 perms cfg p x → cfg.mem x = (cfg.proc p).round := by
        intro x hown; have h := hinv.mem_val_owned p x hown; rwa [hph] at h
      by_cases hj : j < m
      · simp only [hj, dite_true, applyRMW, Function.update_eq_self]
        by_cases hlt : cfg.mem (perms p ⟨j, hj⟩) < (cfg.proc p).round
        · simp only [hlt, ite_true]
          have hnot_own : (cfg.proc p).myview ⟨j, hj⟩ = false := by
            cases hv : (cfg.proc p).myview ⟨j, hj⟩
            · rfl
            · exfalso; have := hval_old (perms p ⟨j, hj⟩) (by simp [owns1, hv]); omega
          refine algo1Inv_update_local hinv p _ rfl ?_ hval_old
          exact algo1ProcInv_active_phase hp hrpos hqact_old (.scanCas j)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
            (fun _ h => by cases h) (fun _ _ h => by cases h; exact hnot_own)
            ⟨(fun _ h => by cases h), (fun _ h => by cases h),
             (fun _ h => by cases h; exact hj), (fun _ h => by cases h)⟩
        · simp only [hlt, ite_false]
          refine algo1Inv_update_local hinv p _ rfl ?_ hval_old
          exact algo1ProcInv_active_phase hp hrpos hqact_old (.scanRead (j + 1))
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
            (fun _ h => by cases h) (fun _ _ h => by cases h)
            ⟨(fun _ h => by cases h), (fun _ h => by cases h; omega),
             (fun _ h => by cases h), (fun _ h => by cases h)⟩
      · simp only [hj, dite_false]
        refine algo1Inv_update_local hinv p _ rfl ?_ hval_old
        exact algo1ProcInv_active_phase hp hrpos hqact_old .check
          (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
          (fun _ h => by cases h) (fun _ _ h => by cases h)
          ⟨(fun _ h => by cases h), (fun _ h => by cases h),
           (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | scanCas j =>
      simp only [algo1Step, hph]
      have hj : j < m := hp.phase_j_le.2.2.1 j hph
      have hrpos : 1 ≤ (cfg.proc p).round := hp.round_pos (fun h => by rw [hph] at h; cases h)
      have hnot_own : (cfg.proc p).myview ⟨j, hj⟩ = false := hp.scanCas_not_owned j hj hph
      have hqact_old : 2 ≤ (cfg.proc p).round →
          m ≤ (cfg.proc p).counter * (n - (cfg.proc p).round + 2) :=
        hp.qual_bound_active (fun _ h => by rw [hph] at h; cases h)
          (fun h => by rw [hph] at h; cases h) (fun h => by rw [hph] at h; cases h)
      have hval_old : ∀ x, owns1 perms cfg p x → cfg.mem x = (cfg.proc p).round := by
        intro x hown; have h := hinv.mem_val_owned p x hown; rwa [hph] at h
      simp only [hj, dite_true, applyRMW]
      set phys : Fin m := perms p ⟨j, hj⟩
      by_cases hz : cfg.mem phys = 0
      · simp only [hz, ite_true]
        have hno_owner : ∀ q, ¬ owns1 perms cfg q phys := fun q hq =>
          (hinv.mem_nonzero_iff phys).mpr ⟨q, hq⟩ hz
        let s' : Algo1State m :=
          { cfg.proc p with
            phase := .scanRead (j + 1)
            myview := Function.update (cfg.proc p).myview ⟨j, hj⟩ true
            counter := (cfg.proc p).counter + 1 }
        have hne_idx : ∀ x : Fin m, x ≠ phys → (perms p).symm x ≠ ⟨j, hj⟩ := fun x hxp hEq =>
          hxp (by have h2 := congrArg (perms p) hEq; simpa [phys] using h2)
        have hproc_s' : Algo1ProcInv n d m s' :=
          { round_le := hrle
            inc_lt := fun h => by cases h
            round_pos := fun _ => hrpos
            round_zero_empty := fun h => by dsimp only [s'] at h; omega
            notLeader_empty := fun h => by cases h
            freeOwned_cleared := fun _ _ h => by cases h
            leader_round := fun h => by cases h
            counter_eq := by dsimp only [s']; rw [card_filter_update_true _ ⟨j, hj⟩ hnot_own, hp.counter_eq]
            scanCas_not_owned := fun _ _ h => by cases h
            phase_j_le := ⟨(fun _ h => by cases h), (fun _ h => by cases h; omega),
              (fun _ h => by cases h), (fun _ h => by cases h)⟩
            qual_bound_inc := fun h => by cases h
            qual_bound_leader := fun h => by cases h
            qual_bound_active := fun _ _ _ hr =>
              le_trans (hqact_old hr) (Nat.mul_le_mul_right _ (Nat.le_succ _)) }
        refine
          { proc_inv := fun q => by
              by_cases hqp : q = p
              · subst hqp; simpa [Function.update] using hproc_s'
              · simpa [Function.update, hqp] using hinv.proc_inv q
            mem_nonzero_iff := fun x => by
              by_cases hxp : x = phys
              · subst hxp; simp only [Function.update_self]
                exact ⟨fun _ => ⟨p, by simp [owns1, phys, Function.update]⟩, fun _ => by omega⟩
              · simp only [Function.update_of_ne hxp]
                rw [hinv.mem_nonzero_iff x]
                constructor <;> rintro ⟨q, hq⟩ <;> refine ⟨q, ?_⟩
                · by_cases hqp : q = p
                  · subst hqp; simpa [owns1, Function.update, s', hne_idx x hxp] using hq
                  · simpa [owns1, Function.update, hqp] using hq
                · by_cases hqp : q = p
                  · subst hqp; simpa [owns1, Function.update, s', hne_idx x hxp] using hq
                  · simpa [owns1, Function.update, hqp] using hq
            owner_unique := fun q₁ q₂ x h1 h2 => by
              by_cases hxp : x = phys
              · subst hxp
                have hq1 : q₁ = p := by
                  by_contra hne; exact hno_owner q₁ (by simpa [owns1, Function.update, hne] using h1)
                have hq2 : q₂ = p := by
                  by_contra hne; exact hno_owner q₂ (by simpa [owns1, Function.update, hne] using h2)
                rw [hq1, hq2]
              · have h1' : owns1 perms cfg q₁ x := by
                  by_cases h : q₁ = p
                  · subst h; simpa [owns1, Function.update, s', hne_idx x hxp] using h1
                  · simpa [owns1, Function.update, h] using h1
                have h2' : owns1 perms cfg q₂ x := by
                  by_cases h : q₂ = p
                  · subst h; simpa [owns1, Function.update, s', hne_idx x hxp] using h2
                  · simpa [owns1, Function.update, h] using h2
                exact hinv.owner_unique q₁ q₂ x h1' h2'
            mem_val_owned := fun q x hq => by
              by_cases hxp : x = phys
              · subst hxp
                have hqp : q = p := by
                  by_contra hne; exact hno_owner q (by simpa [owns1, Function.update, hne] using hq)
                subst hqp; simp [Function.update]
              · by_cases hqp : q = p
                · subst hqp
                  have hq' : owns1 perms cfg q x := by
                    simpa [owns1, Function.update, s', hne_idx x hxp] using hq
                  simpa [Function.update, s', hxp] using hval_old x hq'
                · have hq' : owns1 perms cfg q x := by
                    simpa [owns1, Function.update, hqp] using hq
                  simpa [Function.update, hqp, hxp] using hinv.mem_val_owned q x hq' }
      · simp only [hz, ite_false, Function.update_eq_self]
        refine algo1Inv_update_local hinv p _ rfl ?_ hval_old
        exact algo1ProcInv_active_phase hp hrpos hqact_old (.scanRead j)
          (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
          (fun _ h => by cases h) (fun _ _ h => by cases h)
          ⟨(fun _ h => by cases h), (fun _ h => by cases h; omega),
           (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | check =>
      simp only [algo1Step, hph]
      have hrpos : 1 ≤ (cfg.proc p).round := hp.round_pos (fun h => by rw [hph] at h; cases h)
      have hqact_old : 2 ≤ (cfg.proc p).round →
          m ≤ (cfg.proc p).counter * (n - (cfg.proc p).round + 2) :=
        hp.qual_bound_active (fun _ h => by rw [hph] at h; cases h)
          (fun h => by rw [hph] at h; cases h) (fun h => by rw [hph] at h; cases h)
      have hval_old : ∀ x, owns1 perms cfg p x → cfg.mem x = (cfg.proc p).round := by
        intro x hown; have h := hinv.mem_val_owned p x hown; rwa [hph] at h
      by_cases hfail : (cfg.proc p).counter * (n - (cfg.proc p).round + 1) < m
      · simp only [hfail, ite_true]
        refine algo1Inv_update_local hinv p _ rfl ?_ hval_old
        exact
          { round_le := hrle
            inc_lt := fun h => by cases h
            round_pos := fun _ => hrpos
            round_zero_empty := fun h => by dsimp only at h; omega
            notLeader_empty := fun h => by cases h
            freeOwned_cleared := fun _ _ h hlt => by cases h; omega
            leader_round := fun h => by cases h
            counter_eq := hp.counter_eq
            scanCas_not_owned := fun _ _ h => by cases h
            phase_j_le := ⟨(fun _ h => by cases h), (fun _ h => by cases h),
              (fun _ h => by cases h), (fun _ h => by cases h; omega)⟩
            qual_bound_inc := fun h => by cases h
            qual_bound_leader := fun h => by cases h
            qual_bound_active := fun h1 _ _ _ => False.elim (h1 0 rfl) }
      · simp only [hfail, ite_false]
        have hpass : m ≤ (cfg.proc p).counter * (n - (cfg.proc p).round + 1) := by omega
        split_ifs with hlast
        · have hlead_bound : m ≤ (cfg.proc p).counter * d := by
            have hsub : n - (cfg.proc p).round + 1 = d := by omega
            rwa [hsub] at hpass
          refine algo1Inv_update_local hinv p _ rfl ?_ hval_old
          exact
            { round_le := hrle
              inc_lt := fun h => by cases h
              round_pos := fun _ => hrpos
              round_zero_empty := fun h => by dsimp only at h; omega
              notLeader_empty := fun h => by cases h
              freeOwned_cleared := fun _ _ h => by cases h
              leader_round := fun _ => hlast
              counter_eq := hp.counter_eq
              scanCas_not_owned := fun _ _ h => by cases h
              phase_j_le := ⟨(fun _ h => by cases h), (fun _ h => by cases h),
                (fun _ h => by cases h), (fun _ h => by cases h)⟩
              qual_bound_inc := fun h => by cases h
              qual_bound_leader := fun _ => hlead_bound
              qual_bound_active := fun _ _ _ hr => hqact_old hr }
        · refine algo1Inv_update_local hinv p _ rfl ?_ hval_old
          exact
            { round_le := hrle
              inc_lt := fun _ => by dsimp only; omega
              round_pos := fun h => False.elim (h rfl)
              round_zero_empty := fun h => by dsimp only at h; omega
              notLeader_empty := fun h => by cases h
              freeOwned_cleared := fun _ _ h => by cases h
              leader_round := fun h => by cases h
              counter_eq := hp.counter_eq
              scanCas_not_owned := fun _ _ h => by cases h
              phase_j_le := ⟨(fun _ h => by cases h), (fun _ h => by cases h),
                (fun _ h => by cases h), (fun _ h => by cases h)⟩
              qual_bound_inc := fun _ _ => hpass
              qual_bound_leader := fun h => by cases h
              qual_bound_active := fun _ _ h3 _ => False.elim (h3 rfl) }
  | freeOwned j =>
      simp only [algo1Step, hph]
      have hrpos : 1 ≤ (cfg.proc p).round := hp.round_pos (fun h => by rw [hph] at h; cases h)
      have hjle : j ≤ m := hp.phase_j_le.2.2.2 j hph
      have hval_old : ∀ x, owns1 perms cfg p x → cfg.mem x = (cfg.proc p).round := by
        intro x hown; have h := hinv.mem_val_owned p x hown; rwa [hph] at h
      by_cases hj : j < m
      · simp only [hj, dite_true]
        by_cases hmy : (cfg.proc p).myview ⟨j, hj⟩ = true
        · simp only [hmy, ite_true, applyRMW]
          set phys : Fin m := perms p ⟨j, hj⟩
          have hp_owns : owns1 perms cfg p phys := by simp [owns1, phys, hmy]
          let s' : Algo1State m :=
            { cfg.proc p with
              phase := .freeOwned (j + 1)
              myview := Function.update (cfg.proc p).myview ⟨j, hj⟩ false
              counter := (cfg.proc p).counter - 1 }
          have hne_idx : ∀ x : Fin m, x ≠ phys → (perms p).symm x ≠ ⟨j, hj⟩ := fun x hxp hEq =>
            hxp (by have h2 := congrArg (perms p) hEq; simpa [phys] using h2)
          have hproc_s' : Algo1ProcInv n d m s' :=
            { round_le := hrle
              inc_lt := fun h => by cases h
              round_pos := fun _ => hrpos
              round_zero_empty := fun h => by dsimp only [s'] at h; omega
              notLeader_empty := fun h => by cases h
              freeOwned_cleared := fun _ idx hk hidx => by
                cases hk
                dsimp only [s']
                by_cases hix : idx = ⟨j, hj⟩
                · subst hix; simp [Function.update]
                · have hne : idx.val ≠ j := fun h => hix (Fin.ext h)
                  rw [Function.update_of_ne hix]
                  exact hp.freeOwned_cleared j idx hph (by omega)
              leader_round := fun h => by cases h
              counter_eq := by dsimp only [s']; rw [card_filter_update_false _ ⟨j, hj⟩ hmy, hp.counter_eq]
              scanCas_not_owned := fun _ _ h => by cases h
              phase_j_le := ⟨(fun _ h => by cases h), (fun _ h => by cases h),
                (fun _ h => by cases h), (fun _ h => by cases h; omega)⟩
              qual_bound_inc := fun h => by cases h
              qual_bound_leader := fun h => by cases h
              qual_bound_active := fun h1 _ _ _ => False.elim (h1 (j + 1) rfl) }
          refine
            { proc_inv := fun q => by
                by_cases hqp : q = p
                · subst hqp; simpa [Function.update] using hproc_s'
                · simpa [Function.update, hqp] using hinv.proc_inv q
              mem_nonzero_iff := fun x => by
                by_cases hxp : x = phys
                · subst hxp
                  simp only [Function.update_self, ne_eq, not_true_eq_false, false_iff, not_exists]
                  intro q hq
                  by_cases hqp : q = p
                  · subst hqp; simp [owns1, phys, Function.update] at hq
                  · exact hqp (hinv.owner_unique q p phys
                      (by simpa [owns1, Function.update, hqp] using hq) hp_owns)
                · simp only [Function.update_of_ne hxp]
                  rw [hinv.mem_nonzero_iff x]
                  constructor <;> rintro ⟨q, hq⟩ <;> refine ⟨q, ?_⟩
                  · by_cases hqp : q = p
                    · subst hqp; simpa [owns1, Function.update, s', hne_idx x hxp] using hq
                    · simpa [owns1, Function.update, hqp] using hq
                  · by_cases hqp : q = p
                    · subst hqp; simpa [owns1, Function.update, s', hne_idx x hxp] using hq
                    · simpa [owns1, Function.update, hqp] using hq
              owner_unique := fun q₁ q₂ x h1 h2 => by
                by_cases hxp : x = phys
                · subst hxp; exfalso
                  by_cases hqp : q₁ = p
                  · subst hqp; simp [owns1, phys, Function.update] at h1
                  · exact hqp (hinv.owner_unique q₁ p phys
                      (by simpa [owns1, Function.update, hqp] using h1) hp_owns)
                · have h1' : owns1 perms cfg q₁ x := by
                    by_cases h : q₁ = p
                    · subst h; simpa [owns1, Function.update, s', hne_idx x hxp] using h1
                    · simpa [owns1, Function.update, h] using h1
                  have h2' : owns1 perms cfg q₂ x := by
                    by_cases h : q₂ = p
                    · subst h; simpa [owns1, Function.update, s', hne_idx x hxp] using h2
                    · simpa [owns1, Function.update, h] using h2
                  exact hinv.owner_unique q₁ q₂ x h1' h2'
              mem_val_owned := fun q x hq => by
                by_cases hxp : x = phys
                · subst hxp; exfalso
                  by_cases hqp : q = p
                  · subst hqp; simp [owns1, phys, Function.update] at hq
                  · exact hqp (hinv.owner_unique q p phys
                      (by simpa [owns1, Function.update, hqp] using hq) hp_owns)
                · by_cases hqp : q = p
                  · subst hqp
                    have hq' : owns1 perms cfg q x := by
                      simpa [owns1, Function.update, s', hne_idx x hxp] using hq
                    simpa [Function.update, s', hxp] using hval_old x hq'
                  · have hq' : owns1 perms cfg q x := by
                      simpa [owns1, Function.update, hqp] using hq
                    simpa [Function.update, hqp, hxp] using hinv.mem_val_owned q x hq' }
        · simp only [hmy]
          have hmy_f : (cfg.proc p).myview ⟨j, hj⟩ = false := by
            cases hv : (cfg.proc p).myview ⟨j, hj⟩
            · rfl
            · exact False.elim (hmy hv)
          refine algo1Inv_update_local hinv p _ rfl ?_ hval_old
          exact
            { round_le := hrle
              inc_lt := fun h => by cases h
              round_pos := fun _ => hrpos
              round_zero_empty := fun h => by dsimp only at h; omega
              notLeader_empty := fun h => by cases h
              freeOwned_cleared := fun _ idx hk hidx => by
                cases hk
                by_cases hix : idx = ⟨j, hj⟩
                · subst hix; exact hmy_f
                · have hne : idx.val ≠ j := fun h => hix (Fin.ext h)
                  exact hp.freeOwned_cleared j idx hph (by omega)
              leader_round := fun h => by cases h
              counter_eq := hp.counter_eq
              scanCas_not_owned := fun _ _ h => by cases h
              phase_j_le := ⟨(fun _ h => by cases h), (fun _ h => by cases h),
                (fun _ h => by cases h), (fun _ h => by cases h; omega)⟩
              qual_bound_inc := fun h => by cases h
              qual_bound_leader := fun h => by cases h
              qual_bound_active := fun h1 _ _ _ => False.elim (h1 (j + 1) rfl) }
      · simp only [hj, dite_false]
        have hjm : j = m := by omega
        refine algo1Inv_update_local hinv p _ rfl ?_ hval_old
        exact
          { round_le := hrle
            inc_lt := fun h => by cases h
            round_pos := fun _ => hrpos
            round_zero_empty := fun h => by dsimp only at h; omega
            notLeader_empty := fun _ idx => hp.freeOwned_cleared j idx hph (by have := idx.isLt; omega)
            freeOwned_cleared := fun _ _ h => by cases h
            leader_round := fun h => by cases h
            counter_eq := hp.counter_eq
            scanCas_not_owned := fun _ _ h => by cases h
            phase_j_le := ⟨(fun _ h => by cases h), (fun _ h => by cases h),
              (fun _ h => by cases h), (fun _ h => by cases h)⟩
            qual_bound_inc := fun h => by cases h
            qual_bound_leader := fun h => by cases h
            qual_bound_active := fun _ h2 _ _ => False.elim (h2 rfl) }

/-- `Algo1Inv` holds at every step `t` of any asynchronous execution of Algorithm 1. -/
theorem algo1Inv_exec {n d m : ℕ} (hd : 1 ≤ d) (hdn : d < n) (perms : MemPerms n m)
    (sched : ℕ → Fin n) (t : ℕ) :
    Algo1Inv d perms (execAnon (algo1 n d m) perms sched t) := by
  induction t with
  | zero => exact algo1Inv_init perms
  | succ t ih => exact algo1Inv_step hd hdn perms ih (sched t)

/-- **Refutation of Literal Lemma 3 Off-by-1:** In every reachable configuration of Algorithm 1,
every process has `round ≤ n - d + 1`; hence no process ever executes round `n - d + 2`. -/
theorem algo1_round_le_n_sub_d_add_1 {n d m : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    (perms : MemPerms n m) (sched : ℕ → Fin n) (t : ℕ) (p : Fin n) :
    ((execAnon (algo1 n d m) perms sched t).proc p).round ≤ n - d + 1 :=
  ((algo1Inv_exec hd hdn perms sched t).proc_inv p).round_le

/-- Shared ownership-partition counting lemma: for any `S`, `∑_{p ∈ S} counter_p` equals the
cardinality of the disjoint union of registers owned by processes in `S`. -/
private theorem algo1_sum_counter_eq_biUnion {n d m : ℕ} {perms : MemPerms n m}
    {cfg : SysCfg n m (Algo1State m) ℕ} (hinv : Algo1Inv d perms cfg) (S : Finset (Fin n)) :
    ∑ p ∈ S, (cfg.proc p).counter =
      (S.biUnion (fun p => Finset.univ.filter (fun x : Fin m =>
        (cfg.proc p).myview ((perms p).symm x) = true))).card := by
  let ownedBy : Fin n → Finset (Fin m) := fun p =>
    Finset.univ.filter (fun x : Fin m => (cfg.proc p).myview ((perms p).symm x) = true)
  have hcard : ∀ p, (cfg.proc p).counter = (ownedBy p).card := by
    intro p
    rw [(hinv.proc_inv p).counter_eq]
    refine Finset.card_bij (fun j _ => perms p j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ hEq
      exact (perms p).injective hEq
    · intro x hx
      exact ⟨(perms p).symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩,
        by simp⟩
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint ownedBy := by
    intro p _ q _ hne
    change Disjoint (ownedBy p) (ownedBy q)
    rw [Finset.disjoint_left]
    intro x hxp hxq
    exact hne (hinv.owner_unique p q x (Finset.mem_filter.mp hxp).2 (Finset.mem_filter.mp hxq).2)
  rw [Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl (fun p _ => hcard p)

/-- Sum of `counter` over any subset `S : Finset (Fin n)` is at most `m`. -/
theorem algo1_sum_counter_le {n d m : ℕ} {perms : MemPerms n m}
    {cfg : SysCfg n m (Algo1State m) ℕ} (hinv : Algo1Inv d perms cfg) (S : Finset (Fin n)) :
    ∑ p ∈ S, (cfg.proc p).counter ≤ m := by
  rw [algo1_sum_counter_eq_biUnion hinv S]
  calc (S.biUnion _).card ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = m := Fintype.card_fin m

/-- Exact sum `∑_{p ∈ S} counter_p = m` whenever every physical register is owned by some
process in `S`. -/
theorem algo1_sum_counter_eq_of_cover {n d m : ℕ} {perms : MemPerms n m}
    {cfg : SysCfg n m (Algo1State m) ℕ} (hinv : Algo1Inv d perms cfg) (S : Finset (Fin n))
    (hcover : ∀ x : Fin m, ∃ p ∈ S, owns1 perms cfg p x) :
    ∑ p ∈ S, (cfg.proc p).counter = m := by
  rw [algo1_sum_counter_eq_biUnion hinv S]
  have huniv : S.biUnion (fun p => Finset.univ.filter (fun x : Fin m =>
      (cfg.proc p).myview ((perms p).symm x) = true)) = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hcover x
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- Every process qualified for round `r + 1` (`1 ≤ r < n - d + 1`) owns enough registers to
satisfy `m ≤ counter_p * (n - r + 1)`. -/
theorem algo1_qualified_counter_ge {n d m r : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    {perms : MemPerms n m} {cfg : SysCfg n m (Algo1State m) ℕ} (hinv : Algo1Inv d perms cfg)
    (hr1 : 1 ≤ r) (hrlt : r < n - d + 1) {p : Fin n} (hq : algo1Qualified cfg (r + 1) p) :
    m ≤ (cfg.proc p).counter * (n - r + 1) := by
  have hp := hinv.proc_inv p
  have hrle := hp.round_le
  unfold algo1Qualified at hq
  cases hph : (cfg.proc p).phase with
  | inc =>
      rw [hph] at hq
      exact le_trans (hp.qual_bound_inc hph (by omega))
        (Nat.mul_le_mul_left _ (by omega : n - (cfg.proc p).round + 1 ≤ n - r + 1))
  | leader =>
      exact le_trans (hp.qual_bound_leader hph)
        (Nat.mul_le_mul_left _ (by omega : d ≤ n - r + 1))
  | freeOwned _ => rw [hph] at hq; exact False.elim hq
  | notLeader => rw [hph] at hq; exact False.elim hq
  | writeOwned _ =>
      rw [hph] at hq
      have h2 := hp.qual_bound_active (fun _ h => by rw [hph] at h; cases h)
        (fun h => by rw [hph] at h; cases h) (fun h => by rw [hph] at h; cases h) (by omega)
      exact le_trans h2 (Nat.mul_le_mul_left _ (by omega : n - (cfg.proc p).round + 2 ≤ n - r + 1))
  | scanRead _ =>
      rw [hph] at hq
      have h2 := hp.qual_bound_active (fun _ h => by rw [hph] at h; cases h)
        (fun h => by rw [hph] at h; cases h) (fun h => by rw [hph] at h; cases h) (by omega)
      exact le_trans h2 (Nat.mul_le_mul_left _ (by omega : n - (cfg.proc p).round + 2 ≤ n - r + 1))
  | scanCas _ =>
      rw [hph] at hq
      have h2 := hp.qual_bound_active (fun _ h => by rw [hph] at h; cases h)
        (fun h => by rw [hph] at h; cases h) (fun h => by rw [hph] at h; cases h) (by omega)
      exact le_trans h2 (Nat.mul_le_mul_left _ (by omega : n - (cfg.proc p).round + 2 ≤ n - r + 1))
  | check =>
      rw [hph] at hq
      have h2 := hp.qual_bound_active (fun _ h => by rw [hph] at h; cases h)
        (fun h => by rw [hph] at h; cases h) (fun h => by rw [hph] at h; cases h) (by omega)
      exact le_trans h2 (Nat.mul_le_mul_left _ (by omega : n - (cfg.proc p).round + 2 ≤ n - r + 1))

/-- **Repaired Lemma 1 (Instantaneous Qualified-Set Cardinality Bound):**
Assuming `m ∈ M(n, d)` (`1 ≤ d < n`), in every reachable configuration `cfg` and every round
`1 ≤ r ≤ n - d + 1`, at most `n - r + 1` processes belong to `algo1QualifiedSet cfg r`. -/
theorem algo1_repaired_lemma1 {n d m : ℕ} (hd : 1 ≤ d) (hdn : d < n) (hM : inMSet n d m)
    {perms : MemPerms n m} {cfg : SysCfg n m (Algo1State m) ℕ} (hinv : Algo1Inv d perms cfg) :
    ∀ r : ℕ, 1 ≤ r → r ≤ n - d + 1 → (algo1QualifiedSet cfg r).card ≤ n - r + 1 := by
  intro r hr1 hrle
  induction r with
  | zero => omega
  | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        calc (algo1QualifiedSet cfg 1).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := Fintype.card_fin n
          _ = n - 1 + 1 := by omega
      · have hr_ge1 : 1 ≤ r := by omega
        have hr_lt : r < n - d + 1 := by omega
        have hih := ih hr_ge1 (by omega)
        have hsub : algo1QualifiedSet cfg (r + 1) ⊆ algo1QualifiedSet cfg r := by
          intro p hp
          simp only [algo1QualifiedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          unfold algo1Qualified at hp ⊢
          cases hph : (cfg.proc p).phase <;> rw [hph] at hp <;> omega
        have hle_prev := le_trans (Finset.card_le_card hsub) hih
        by_contra hgt
        set ℓ := n - r + 1
        have hcard_eq : (algo1QualifiedSet cfg (r + 1)).card = ℓ := by omega
        have hsum_le := algo1_sum_counter_le hinv (algo1QualifiedSet cfg (r + 1))
        have hterm_ge : ∀ p ∈ algo1QualifiedSet cfg (r + 1), m ≤ (cfg.proc p).counter * ℓ :=
          fun p hp => algo1_qualified_counter_ge hd hdn hinv hr_ge1 hr_lt
            (Finset.mem_filter.mp hp).2
        have hsum_ge : ℓ * m ≤ ∑ p ∈ algo1QualifiedSet cfg (r + 1), ((cfg.proc p).counter * ℓ) := by
          calc ℓ * m = (algo1QualifiedSet cfg (r + 1)).card * m := by rw [hcard_eq]
            _ = ∑ _p ∈ algo1QualifiedSet cfg (r + 1), m := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ p ∈ algo1QualifiedSet cfg (r + 1), ((cfg.proc p).counter * ℓ) :=
                Finset.sum_le_sum hterm_ge
        have hsum_ub : ∑ p ∈ algo1QualifiedSet cfg (r + 1), ((cfg.proc p).counter * ℓ) ≤ ℓ * m := by
          calc ∑ p ∈ algo1QualifiedSet cfg (r + 1), ((cfg.proc p).counter * ℓ)
              = (∑ p ∈ algo1QualifiedSet cfg (r + 1), (cfg.proc p).counter) * ℓ :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ m * ℓ := Nat.mul_le_mul_right ℓ hsum_le
            _ = ℓ * m := mul_comm m ℓ
        have hall_eq : ∀ p ∈ algo1QualifiedSet cfg (r + 1), (cfg.proc p).counter * ℓ = m := by
          intro p hp
          by_contra hne
          have hstrict : m < (cfg.proc p).counter * ℓ := by have := hterm_ge p hp; omega
          have hlt_sum := Finset.sum_lt_sum hterm_ge ⟨p, hp, hstrict⟩
          rw [Finset.sum_const, smul_eq_mul, hcard_eq] at hlt_sum
          omega
        obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < (algo1QualifiedSet cfg (r + 1)).card)
        have hdvd : ℓ ∣ m := ⟨(cfg.proc p₀).counter, by rw [mul_comm, hall_eq p₀ hp₀]⟩
        exact not_dvd_of_inMSet hM hd (by omega : d < ℓ) (by omega : ℓ ≤ n) hdvd

/-- **Lemma 2 (At Most `d` Elected Leaders):** Under `m ∈ M(n, d)`, every reachable
configuration of Algorithm 1 has at most `d` processes in `.leader`. -/
theorem algo1_lemma2_at_most_d_leaders {n d m : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    (hM : inMSet n d m) {perms : MemPerms n m} {cfg : SysCfg n m (Algo1State m) ℕ}
    (hinv : Algo1Inv d perms cfg) (P : Finset (Fin n)) :
    electedCount P (algo1 n d m).decision cfg ≤ d := by
  have hsub : electedSet P (algo1 n d m).decision cfg ⊆ algo1QualifiedSet cfg (n - d + 1) := by
    intro p hp
    have hph := (algo1_decision_eq_leader n d m _).mp (Finset.mem_filter.mp hp).2
    simp only [algo1QualifiedSet, Finset.mem_filter, Finset.mem_univ, true_and, algo1Qualified]
    rw [hph, (hinv.proc_inv p).leader_round hph]
  calc electedCount P (algo1 n d m).decision cfg
      ≤ (algo1QualifiedSet cfg (n - d + 1)).card := Finset.card_le_card hsub
    _ ≤ n - (n - d + 1) + 1 := algo1_repaired_lemma1 hd hdn hM hinv (n - d + 1) (by omega) (le_refl _)
    _ = d := by omega

/-- Definitional step accessor for Algorithm 1 (avoids unfolding `algo1` inside `execAnon`). -/
private theorem algo1_step_eq (n d m : ℕ) : (algo1 n d m).step = algo1Step n d m := rfl

/-- Helper: trace witness showing that whenever `p` has passed scan index `j` at round `r`,
physical register `perms p j` held a value `≥ r` at some time `t' ≤ t`. -/
private theorem algo1_scan_witness {n d m : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    (perms : MemPerms n m) (sched : ℕ → Fin n) (p : Fin n) (j : Fin m) :
    ∀ t : ℕ,
      (((execAnon (algo1 n d m) perms sched t).proc p).phase = .check ∨
        (∃ k, ((execAnon (algo1 n d m) perms sched t).proc p).phase = .scanRead k ∧ j.val < k) ∨
        (∃ k, ((execAnon (algo1 n d m) perms sched t).proc p).phase = .scanCas k ∧ j.val < k)) →
      ∃ t' ≤ t, ((execAnon (algo1 n d m) perms sched t).proc p).round ≤
        (execAnon (algo1 n d m) perms sched t').mem (perms p j) := by
  intro t
  induction t with
  | zero =>
      intro h
      simp only [execAnon, execSym, initSymCfg, AnonRMWAlgo.toSymRMWAlgo, algo1, algo1Init] at h
      rcases h with h | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
  | succ t ih =>
      intro h
      by_cases hsp : sched t = p
      · have hinv := algo1Inv_exec hd hdn perms sched t
        have hstep : execAnon (algo1 n d m) perms sched (t + 1) =
            stepAnonCfg (algo1 n d m) perms (execAnon (algo1 n d m) perms sched t) p := by
          rw [execAnon_succ, hsp]
        rw [hstep, stepAnonCfg_eq] at h ⊢
        set cfg := execAnon (algo1 n d m) perms sched t
        cases hph : (cfg.proc p).phase with
        | leader =>
            simp only [algo1_step_eq, algo1Step, hph] at h
            rcases h with h | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
        | notLeader =>
            simp only [algo1_step_eq, algo1Step, hph] at h
            rcases h with h | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
        | inc =>
            simp only [algo1_step_eq, algo1Step, hph, Function.update_self] at h
            rcases h with h | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
        | writeOwned k =>
            simp only [algo1_step_eq, algo1Step, hph] at h
            by_cases hk : k < m
            · simp only [hk, dite_true] at h
              cases hmy : (cfg.proc p).myview ⟨k, hk⟩ <;>
                simp only [hmy, Bool.false_eq_true, ite_true, ite_false, applyRMW,
                  Function.update_self] at h <;>
                (rcases h with h | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h)
            · simp only [hk, dite_false, Function.update_self] at h
              rcases h with h | ⟨_, h, hlt⟩ | ⟨_, h, _⟩ <;> cases h
              omega
        | scanRead k =>
            simp only [algo1_step_eq, algo1Step, hph] at h ⊢
            by_cases hk : k < m
            · simp only [hk, dite_true, applyRMW, Function.update_self] at h ⊢
              by_cases hlt : cfg.mem (perms p ⟨k, hk⟩) < (cfg.proc p).round
              · simp only [hlt, ite_true] at h ⊢
                have hjk : j.val < k := by
                  rcases h with h | ⟨_, h, _⟩ | ⟨_, h, h2⟩ <;> cases h; exact h2
                obtain ⟨t', ht', hmem⟩ := ih (Or.inr (Or.inl ⟨k, hph, hjk⟩))
                exact ⟨t', by omega, hmem⟩
              · simp only [hlt, ite_false] at h ⊢
                have hjk : j.val < k + 1 := by
                  rcases h with h | ⟨_, h, h2⟩ | ⟨_, h, _⟩ <;> cases h; exact h2
                by_cases hEq : j.val = k
                · have hfin : j = ⟨k, hk⟩ := Fin.ext hEq
                  subst hfin
                  exact ⟨t, Nat.le_succ t, by change (cfg.proc p).round ≤ cfg.mem (perms p ⟨k, hk⟩); omega⟩
                · obtain ⟨t', ht', hmem⟩ := ih (Or.inr (Or.inl ⟨k, hph, by omega⟩))
                  exact ⟨t', by omega, hmem⟩
            · simp only [hk, dite_false, Function.update_self] at h ⊢
              obtain ⟨t', ht', hmem⟩ := ih (Or.inr (Or.inl ⟨k, hph, by have := j.isLt; omega⟩))
              exact ⟨t', by omega, hmem⟩
        | scanCas k =>
            have hk : k < m := (hinv.proc_inv p).phase_j_le.2.2.1 k hph
            simp only [algo1_step_eq, algo1Step, hph, hk, dite_true, applyRMW] at h ⊢
            by_cases hz : cfg.mem (perms p ⟨k, hk⟩) = 0
            · simp only [hz, ite_true, Function.update_self] at h ⊢
              have hjk : j.val < k + 1 := by
                rcases h with h | ⟨_, h, h2⟩ | ⟨_, h, _⟩ <;> cases h; exact h2
              by_cases hEq : j.val = k
              · have hfin : j = ⟨k, hk⟩ := Fin.ext hEq
                subst hfin
                refine ⟨t + 1, le_refl _, ?_⟩
                rw [hstep, stepAnonCfg_eq]
                simp [algo1_step_eq, algo1Step, hph, hk, applyRMW, hz, Function.update]
              · obtain ⟨t', ht', hmem⟩ := ih (Or.inr (Or.inr ⟨k, hph, by omega⟩))
                exact ⟨t', by omega, hmem⟩
            · simp only [hz, ite_false, Function.update_self] at h ⊢
              have hjk : j.val < k := by
                rcases h with h | ⟨_, h, h2⟩ | ⟨_, h, _⟩ <;> cases h; exact h2
              obtain ⟨t', ht', hmem⟩ := ih (Or.inr (Or.inr ⟨k, hph, hjk⟩))
              exact ⟨t', by omega, hmem⟩
        | check =>
            simp only [algo1_step_eq, algo1Step, hph] at h
            split_ifs at h <;> simp only [Function.update_self] at h <;>
              (rcases h with h | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h)
        | freeOwned k =>
            simp only [algo1_step_eq, algo1Step, hph] at h
            by_cases hk : k < m
            · simp only [hk, dite_true] at h
              cases hmy : (cfg.proc p).myview ⟨k, hk⟩ <;>
                simp only [hmy, Bool.false_eq_true, ite_true, ite_false, applyRMW,
                  Function.update_self] at h <;>
                (rcases h with h | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h)
            · simp only [hk, dite_false, Function.update_self] at h
              rcases h with h | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
      · rw [execAnon_proc_ne (algo1 n d m) perms sched t (Ne.symm hsp)] at h ⊢
        obtain ⟨t', ht', hmem⟩ := ih h
        exact ⟨t', by omega, hmem⟩

/-- Helper: entering `.freeOwned`, `.notLeader`, `.leader`, or `.inc` at round `r ≥ 1`
requires having been in `.check` at round `r` at a strictly earlier time. -/
private theorem algo1_visited_check_before {n d m : ℕ} (perms : MemPerms n m)
    (sched : ℕ → Fin n) (p : Fin n) :
    ∀ t : ℕ,
      ((∃ k, ((execAnon (algo1 n d m) perms sched t).proc p).phase = .freeOwned k) ∨
        ((execAnon (algo1 n d m) perms sched t).proc p).phase = .notLeader ∨
        ((execAnon (algo1 n d m) perms sched t).proc p).phase = .leader ∨
        (((execAnon (algo1 n d m) perms sched t).proc p).phase = .inc ∧
          1 ≤ ((execAnon (algo1 n d m) perms sched t).proc p).round)) →
      ∃ t' < t,
        ((execAnon (algo1 n d m) perms sched t').proc p).phase = .check ∧
        ((execAnon (algo1 n d m) perms sched t').proc p).round =
          ((execAnon (algo1 n d m) perms sched t).proc p).round := by
  intro t
  induction t with
  | zero =>
      intro h
      simp only [execAnon, execSym, initSymCfg, AnonRMWAlgo.toSymRMWAlgo, algo1, algo1Init] at h
      rcases h with ⟨_, h⟩ | h | h | ⟨_, hr⟩
      · cases h
      · cases h
      · cases h
      · omega
  | succ t ih =>
      intro h
      by_cases hsp : sched t = p
      · have hstep : execAnon (algo1 n d m) perms sched (t + 1) =
            stepAnonCfg (algo1 n d m) perms (execAnon (algo1 n d m) perms sched t) p := by
          rw [execAnon_succ, hsp]
        rw [hstep, stepAnonCfg_eq] at h ⊢
        set cfg := execAnon (algo1 n d m) perms sched t
        cases hph : (cfg.proc p).phase with
        | check =>
            refine ⟨t, Nat.lt_succ_self t, hph, ?_⟩
            simp only [algo1_step_eq, algo1Step, hph]
            split_ifs <;> simp [cfg, Function.update]
        | leader =>
            simp only [algo1_step_eq, algo1Step, hph] at h ⊢
            obtain ⟨t', ht', hc, hr⟩ := ih (Or.inr (Or.inr (Or.inl hph)))
            exact ⟨t', by omega, hc, hr⟩
        | notLeader =>
            simp only [algo1_step_eq, algo1Step, hph] at h ⊢
            obtain ⟨t', ht', hc, hr⟩ := ih (Or.inr (Or.inl hph))
            exact ⟨t', by omega, hc, hr⟩
        | freeOwned k =>
            obtain ⟨t', ht', hc, hr⟩ := ih (Or.inl ⟨k, hph⟩)
            refine ⟨t', by omega, hc, ?_⟩
            rw [hr]
            simp only [algo1_step_eq, algo1Step, hph]
            by_cases hk : k < m
            · simp only [hk, dite_true]
              cases (cfg.proc p).myview ⟨k, hk⟩ <;> simp [applyRMW, Function.update]
            · simp [hk, Function.update]
        | inc =>
            simp only [algo1_step_eq, algo1Step, hph, Function.update_self] at h
            rcases h with ⟨_, h⟩ | h | h | ⟨h, _⟩ <;> cases h
        | writeOwned k =>
            simp only [algo1_step_eq, algo1Step, hph] at h
            by_cases hk : k < m
            · simp only [hk, dite_true] at h
              cases hmy : (cfg.proc p).myview ⟨k, hk⟩ <;>
                simp only [hmy, Bool.false_eq_true, ite_true, ite_false, applyRMW,
                  Function.update_self] at h <;>
                (rcases h with ⟨_, h⟩ | h | h | ⟨h, _⟩ <;> cases h)
            · simp only [hk, dite_false, Function.update_self] at h
              rcases h with ⟨_, h⟩ | h | h | ⟨h, _⟩ <;> cases h
        | scanRead k =>
            simp only [algo1_step_eq, algo1Step, hph] at h
            by_cases hk : k < m
            · simp only [hk, dite_true, applyRMW] at h
              split_ifs at h <;> simp only [Function.update_self] at h <;>
                (rcases h with ⟨_, h⟩ | h | h | ⟨h, _⟩ <;> cases h)
            · simp only [hk, dite_false, Function.update_self] at h
              rcases h with ⟨_, h⟩ | h | h | ⟨h, _⟩ <;> cases h
        | scanCas k =>
            simp only [algo1_step_eq, algo1Step, hph] at h
            by_cases hk : k < m
            · simp only [hk, dite_true, applyRMW] at h
              split_ifs at h <;> simp only [Function.update_self] at h <;>
                (rcases h with ⟨_, h⟩ | h | h | ⟨h, _⟩ <;> cases h)
            · simp only [hk, dite_false, Function.update_self] at h
              rcases h with ⟨_, h⟩ | h | h | ⟨h, _⟩ <;> cases h
      · rw [execAnon_proc_ne (algo1 n d m) perms sched t (Ne.symm hsp)] at h ⊢
        obtain ⟨t', ht', hc, hr⟩ := ih h
        exact ⟨t', by omega, hc, hr⟩

/-- Helper: a process at round `r*` (the trace maximum) with `m ≤ counter * (n - r* + 1)`
outside `{freeOwned, notLeader}` can never enter `.notLeader` at any later time `≤ T`. -/
private theorem algo1_passing_never_notLeader {n d m rStar : ℕ}
    (perms : MemPerms n m) (sched : ℕ → Fin n) (q : Fin n) (t₁ T : ℕ)
    (hmax : ∀ t ≤ T, ((execAnon (algo1 n d m) perms sched t).proc q).round ≤ rStar)
    (hstart_r : ((execAnon (algo1 n d m) perms sched t₁).proc q).round = rStar)
    (hstart_ge : m ≤ ((execAnon (algo1 n d m) perms sched t₁).proc q).counter * (n - rStar + 1))
    (hstart_ph : (∀ k, ((execAnon (algo1 n d m) perms sched t₁).proc q).phase ≠ .freeOwned k) ∧
      ((execAnon (algo1 n d m) perms sched t₁).proc q).phase ≠ .notLeader) :
    ∀ t, t₁ ≤ t → t ≤ T →
      ((execAnon (algo1 n d m) perms sched t).proc q).round = rStar ∧
      m ≤ ((execAnon (algo1 n d m) perms sched t).proc q).counter * (n - rStar + 1) ∧
      (∀ k, ((execAnon (algo1 n d m) perms sched t).proc q).phase ≠ .freeOwned k) ∧
      ((execAnon (algo1 n d m) perms sched t).proc q).phase ≠ .notLeader := by
  intro t ht₁ htT
  induction t with
  | zero =>
      have h0 : t₁ = 0 := by omega
      subst h0; exact ⟨hstart_r, hstart_ge, hstart_ph.1, hstart_ph.2⟩
  | succ t ih =>
      by_cases hEq : t₁ = t + 1
      · subst hEq; exact ⟨hstart_r, hstart_ge, hstart_ph.1, hstart_ph.2⟩
      · obtain ⟨hr, hge, hnf, hnl⟩ := ih (by omega) (by omega)
        by_cases hsq : sched t = q
        · have hstep : execAnon (algo1 n d m) perms sched (t + 1) =
              stepAnonCfg (algo1 n d m) perms (execAnon (algo1 n d m) perms sched t) q := by
            rw [execAnon_succ, hsq]
          rw [hstep, stepAnonCfg_eq]
          set cfg := execAnon (algo1 n d m) perms sched t
          have hr' : (cfg.proc q).round = rStar := hr
          have hge' : m ≤ (cfg.proc q).counter * (n - rStar + 1) := hge
          cases hph : (cfg.proc q).phase with
          | freeOwned k => exact False.elim (hnf k hph)
          | notLeader => exact False.elim (hnl hph)
          | leader =>
              simp only [algo1, algo1Step, hph]
              exact ⟨hr', hge', (fun _ h => by cases h), (fun h => by cases h)⟩
          | inc =>
              exfalso
              have hmax' := hmax (t + 1) htT
              rw [hstep, stepAnonCfg_eq] at hmax'
              simp only [algo1, algo1Step, hph, Function.update_self] at hmax'
              omega
          | writeOwned k =>
              simp only [algo1, algo1Step, hph]
              by_cases hk : k < m
              · simp only [hk, dite_true]
                cases (cfg.proc q).myview ⟨k, hk⟩ <;>
                  simp [applyRMW, Function.update, hr', hge']
              · simp [hk, Function.update, hr', hge']
          | scanRead k =>
              simp only [algo1, algo1Step, hph]
              by_cases hk : k < m
              · simp only [hk, dite_true, applyRMW]
                split_ifs <;> simp [Function.update, hr', hge']
              · simp [hk, Function.update, hr', hge']
          | scanCas k =>
              simp only [algo1, algo1Step, hph]
              by_cases hk : k < m
              · simp only [hk, dite_true, applyRMW]
                by_cases hz : cfg.mem (perms q ⟨k, hk⟩) = 0
                · simp only [hz, ite_true, Function.update_self]
                  exact ⟨hr', le_trans hge' (Nat.mul_le_mul_right _ (Nat.le_succ _)),
                    (fun _ h => by cases h), (fun h => by cases h)⟩
                · simp [hz, Function.update, hr', hge']
              · simp [hk, Function.update, hr', hge']
          | check =>
              have hnotfail : ¬ (cfg.proc q).counter * (n - (cfg.proc q).round + 1) < m := by
                rw [hr']; omega
              simp only [algo1, algo1Step, hph, hnotfail, ite_false]
              split_ifs <;> simp [Function.update, hr', hge']
        · rw [execAnon_proc_ne (algo1 n d m) perms sched t (Ne.symm hsq)]
          exact ⟨hr, hge, hnf, hnl⟩

/-- Helper: every process's `round` in Algorithm 1 is non-decreasing across steps. -/
private theorem algo1_round_mono {n d m : ℕ} (perms : MemPerms n m) (sched : ℕ → Fin n)
    (p : Fin n) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    ((execAnon (algo1 n d m) perms sched t₁).proc p).round ≤
      ((execAnon (algo1 n d m) perms sched t₂).proc p).round := by
  induction t₂ with
  | zero =>
      have h0 : t₁ = 0 := by omega
      subst h0; exact le_refl _
  | succ t₂ ih =>
      by_cases hEq : t₁ = t₂ + 1
      · subst hEq; exact le_refl _
      · refine le_trans (ih (by omega)) ?_
        by_cases hsp : sched t₂ = p
        · rw [execAnon_succ, hsp, stepAnonCfg_eq]
          set cfg := execAnon (algo1 n d m) perms sched t₂
          cases hph : (cfg.proc p).phase with
          | inc => simp [algo1, algo1Step, hph, Function.update]
          | leader => simp [algo1, algo1Step, hph]
          | notLeader => simp [algo1, algo1Step, hph]
          | check =>
              simp only [algo1, algo1Step, hph]
              split_ifs <;> simp [Function.update]
          | writeOwned k =>
              simp only [algo1, algo1Step, hph]
              by_cases hk : k < m
              · simp only [hk, dite_true]
                cases (cfg.proc p).myview ⟨k, hk⟩ <;> simp [applyRMW, Function.update]
              · simp [hk, Function.update]
          | scanRead k =>
              simp only [algo1, algo1Step, hph]
              by_cases hk : k < m
              · simp only [hk, dite_true, applyRMW]; split_ifs <;> simp [Function.update]
              · simp [hk, Function.update]
          | scanCas k =>
              simp only [algo1, algo1Step, hph]
              by_cases hk : k < m
              · simp only [hk, dite_true, applyRMW]; split_ifs <;> simp [Function.update]
              · simp [hk, Function.update]
          | freeOwned k =>
              simp only [algo1, algo1Step, hph]
              by_cases hk : k < m
              · simp only [hk, dite_true]
                cases (cfg.proc p).myview ⟨k, hk⟩ <;> simp [applyRMW, Function.update]
              · simp [hk, Function.update]
        · rw [execAnon_proc_ne (algo1 n d m) perms sched t₂ (Ne.symm hsp)]

/-- **Repaired Lemma 3 (At Least One Elected Leader):**
Assuming `1 ≤ d < n`, `1 ≤ m`, and `m ∈ M(n, d)`, if an execution of Algorithm 1 on any
nonempty participating subset `P` terminates at step `T`, then at least one process in `P` is
elected `leader`. -/
theorem algo1_repaired_lemma3_at_least_one_leader {n d m : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    (hm : 0 < m) (hM : inMSet n d m) {P : Finset (Fin n)} (hPne : P.Nonempty)
    (perms : MemPerms n m) (sched : ℕ → Fin n) (hP : ∀ t, sched t ∈ P) {T : ℕ}
    (hterm : TerminatedOn P (algo1 n d m).decision (execAnon (algo1 n d m) perms sched T)) :
    1 ≤ electedCount P (algo1 n d m).decision (execAnon (algo1 n d m) perms sched T) := by
  classical
  by_contra hzero
  have hno_lead : ∀ p ∈ P, ((execAnon (algo1 n d m) perms sched T).proc p).phase = .notLeader := by
    intro p hp
    rcases (algo1_decision_isSome n d m _).mp (hterm p hp) with hlead | hnl
    · exfalso
      have hmem : p ∈ electedSet P (algo1 n d m).decision
          (execAnon (algo1 n d m) perms sched T) :=
        Finset.mem_filter.mpr ⟨hp, (algo1_decision_eq_leader n d m _).mpr hlead⟩
      have hpos : 0 < electedCount P (algo1 n d m).decision
          (execAnon (algo1 n d m) perms sched T) := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    · exact hnl
  let dom : Finset (ℕ × Fin n) := Finset.range (T + 1) ×ˢ Finset.univ
  obtain ⟨p₀, hp₀⟩ := hPne
  have hdom_ne : dom.Nonempty := ⟨(T, p₀), by simp [dom]⟩
  let rStar := dom.sup' hdom_ne
    (fun tp => ((execAnon (algo1 n d m) perms sched tp.1).proc tp.2).round)
  have hmax_all : ∀ t ≤ T, ∀ q : Fin n,
      ((execAnon (algo1 n d m) perms sched t).proc q).round ≤ rStar :=
    fun t ht q => Finset.le_sup' (f := fun tp : ℕ × Fin n =>
      ((execAnon (algo1 n d m) perms sched tp.1).proc tp.2).round)
      (by simp [dom]; omega : (t, q) ∈ dom)
  have hrStar_pos : 1 ≤ rStar := by
    have h1 := ((algo1Inv_exec hd hdn perms sched T).proc_inv p₀).round_pos
      (fun h => by rw [hno_lead p₀ hp₀] at h; cases h)
    exact le_trans h1 (hmax_all T (le_refl T) p₀)
  have hrStar_le : rStar ≤ n - d + 1 := by
    obtain ⟨⟨tm, pm⟩, _, heq⟩ := Finset.exists_mem_eq_sup' hdom_ne
      (fun tp => ((execAnon (algo1 n d m) perms sched tp.1).proc tp.2).round)
    have hr_eq : rStar = ((execAnon (algo1 n d m) perms sched tm).proc pm).round := heq
    rw [hr_eq]
    exact ((algo1Inv_exec hd hdn perms sched tm).proc_inv pm).round_le
  have hex_check : ∃ t ≤ T, ∃ p : Fin n,
      ((execAnon (algo1 n d m) perms sched t).proc p).phase = .check ∧
      ((execAnon (algo1 n d m) perms sched t).proc p).round = rStar := by
    obtain ⟨⟨tm, pm⟩, hmem, heq⟩ := Finset.exists_mem_eq_sup' hdom_ne
      (fun tp => ((execAnon (algo1 n d m) perms sched tp.1).proc tp.2).round)
    have hr_eq : ((execAnon (algo1 n d m) perms sched tm).proc pm).round = rStar := heq.symm
    have htm : tm ≤ T := by simp [dom] at hmem; omega
    have hpm_P : pm ∈ P := by
      by_contra hnot
      have hinit := execAnon_proc_init_of_not_mem (algo1 n d m) perms hP hnot tm
      have h0 : ((execAnon (algo1 n d m) perms sched tm).proc pm).round = 0 := by rw [hinit]; rfl
      omega
    have hpm_rT : ((execAnon (algo1 n d m) perms sched T).proc pm).round = rStar :=
      le_antisymm (hmax_all T (le_refl T) pm)
        (by rw [← hr_eq]; exact algo1_round_mono perms sched pm htm)
    obtain ⟨tc, htc_lt, htc_ch, htc_r⟩ :=
      algo1_visited_check_before perms sched pm T (Or.inr (Or.inl (hno_lead pm hpm_P)))
    exact ⟨tc, by omega, pm, htc_ch, by rw [htc_r, hpm_rT]⟩
  have hex_check' : ∃ t, ∃ p : Fin n,
      ((execAnon (algo1 n d m) perms sched t).proc p).phase = .check ∧
      ((execAnon (algo1 n d m) perms sched t).proc p).round = rStar := by
    obtain ⟨t, _, p, h1, h2⟩ := hex_check; exact ⟨t, p, h1, h2⟩
  let tStar := Nat.find hex_check'
  have htStar_le : tStar ≤ T := by
    obtain ⟨t, htT, p, h1, h2⟩ := hex_check
    exact le_trans (Nat.find_min' hex_check' ⟨p, h1, h2⟩) htT
  obtain ⟨pStar, hpStar_ch, hpStar_r⟩ := Nat.find_spec hex_check'
  have hno_check_before : ∀ t < tStar, ∀ q : Fin n,
      ¬ (((execAnon (algo1 n d m) perms sched t).proc q).phase = .check ∧
        ((execAnon (algo1 n d m) perms sched t).proc q).round = rStar) :=
    fun t hlt q h => Nat.find_min hex_check' hlt ⟨q, h.1, h.2⟩
  have hall_mem_ge : ∀ x : Fin m, rStar ≤ (execAnon (algo1 n d m) perms sched tStar).mem x := by
    intro x
    let j : Fin m := (perms pStar).symm x
    obtain ⟨tx, htx_le, hmem_tx⟩ :=
      algo1_scan_witness hd hdn perms sched pStar j tStar (Or.inl hpStar_ch)
    rw [hpStar_r, show perms pStar j = x by simp [j]] at hmem_tx
    have hpers : ∀ t, tx ≤ t → t ≤ tStar →
        rStar ≤ (execAnon (algo1 n d m) perms sched t).mem x := by
      intro t htx htS
      induction t with
      | zero =>
          have h0 : tx = 0 := by omega
          subst h0; exact hmem_tx
      | succ t ih =>
          by_cases hEq : tx = t + 1
          · subst hEq; exact hmem_tx
          · have hprev := ih (by omega) (by omega)
            have hinv_t := algo1Inv_exec hd hdn perms sched t
            rw [execAnon_succ, stepAnonCfg_eq]
            set q := sched t
            set cfg := execAnon (algo1 n d m) perms sched t
            cases hph : (cfg.proc q).phase with
            | leader => simpa [algo1, algo1Step, hph] using hprev
            | notLeader => simpa [algo1, algo1Step, hph] using hprev
            | inc => simpa [algo1, algo1Step, hph] using hprev
            | check =>
                simp only [algo1, algo1Step, hph]
                split_ifs <;> exact hprev
            | scanRead k =>
                simp only [algo1, algo1Step, hph]
                by_cases hk : k < m
                · simp only [hk, dite_true, applyRMW, Function.update_eq_self]; exact hprev
                · simp only [hk, dite_false]; exact hprev
            | scanCas k =>
                simp only [algo1, algo1Step, hph]
                by_cases hk : k < m
                · simp only [hk, dite_true, applyRMW]
                  by_cases hz : cfg.mem (perms q ⟨k, hk⟩) = 0
                  · simp only [hz, ite_true]
                    by_cases hxq : x = perms q ⟨k, hk⟩
                    · subst hxq; omega
                    · simpa [Function.update, hxq] using hprev
                  · simpa [hz, Function.update_eq_self] using hprev
                · simp only [hk, dite_false]; exact hprev
            | writeOwned k =>
                simp only [algo1, algo1Step, hph]
                by_cases hk : k < m
                · simp only [hk, dite_true]
                  cases hmy : (cfg.proc q).myview ⟨k, hk⟩
                  · simpa using hprev
                  · simp only [ite_true, applyRMW]
                    by_cases hxq : x = perms q ⟨k, hk⟩
                    · subst hxq
                      simp only [Function.update_self]
                      have hval := hinv_t.mem_val_owned q (perms q ⟨k, hk⟩) (by simp [owns1, hmy])
                      simp only [hph] at hval
                      by_cases hle_k : k ≤ ((perms q).symm (perms q ⟨k, hk⟩)).val
                      · simp only [hle_k, ite_true] at hval; omega
                      · simp only [hle_k, ite_false] at hval; omega
                    · simpa [Function.update, hxq] using hprev
                · simp only [hk, dite_false]; exact hprev
            | freeOwned k =>
                simp only [algo1, algo1Step, hph]
                by_cases hk : k < m
                · simp only [hk, dite_true]
                  cases hmy : (cfg.proc q).myview ⟨k, hk⟩
                  · simpa using hprev
                  · simp only [ite_true, applyRMW]
                    by_cases hxq : x = perms q ⟨k, hk⟩
                    · subst hxq; exfalso
                      have hval := hinv_t.mem_val_owned q (perms q ⟨k, hk⟩) (by simp [owns1, hmy])
                      simp only [hph] at hval
                      have hqr : (cfg.proc q).round = rStar :=
                        le_antisymm (hmax_all t (by omega) q) (by omega)
                      obtain ⟨tc, htc_lt, htc_ch, htc_r⟩ :=
                        algo1_visited_check_before perms sched q t (Or.inl ⟨k, hph⟩)
                      exact hno_check_before tc (by omega) q ⟨htc_ch, by rw [htc_r, hqr]⟩
                    · simpa [Function.update, hxq] using hprev
                · simp only [hk, dite_false]; exact hprev
    exact hpers tStar htx_le (le_refl tStar)
  set cfgS := execAnon (algo1 n d m) perms sched tStar
  have hinvS : Algo1Inv d perms cfgS := algo1Inv_exec hd hdn perms sched tStar
  let Sown : Finset (Fin n) := Finset.univ.filter (fun q : Fin n => ∃ x : Fin m, owns1 perms cfgS q x)
  have hSown_prop : ∀ q ∈ Sown,
      (cfgS.proc q).round = rStar ∧
      (∀ k, (cfgS.proc q).phase ≠ .freeOwned k) ∧
      (cfgS.proc q).phase ≠ .notLeader ∧
      algo1Qualified cfgS rStar q := by
    intro q hq
    obtain ⟨x, hown⟩ := (Finset.mem_filter.mp hq).2
    have hmx : rStar ≤ cfgS.mem x := hall_mem_ge x
    have hval := hinvS.mem_val_owned q x hown
    have hqr_ge : rStar ≤ (cfgS.proc q).round := by
      cases hph : (cfgS.proc q).phase with
      | writeOwned k =>
          simp only [hph] at hval
          by_cases hle_k : k ≤ ((perms q).symm x).val
          · simp only [hle_k, ite_true] at hval; omega
          · simp only [hle_k, ite_false] at hval; omega
      | inc => simp only [hph] at hval; omega
      | scanRead _ => simp only [hph] at hval; omega
      | scanCas _ => simp only [hph] at hval; omega
      | check => simp only [hph] at hval; omega
      | freeOwned _ => simp only [hph] at hval; omega
      | leader => simp only [hph] at hval; omega
      | notLeader => simp only [hph] at hval; omega
    have hqr : (cfgS.proc q).round = rStar := le_antisymm (hmax_all tStar htStar_le q) hqr_ge
    have hnf : ∀ k, (cfgS.proc q).phase ≠ .freeOwned k := by
      intro k hk
      obtain ⟨tc, htc_lt, htc_ch, htc_r⟩ :=
        algo1_visited_check_before perms sched q tStar (Or.inl ⟨k, hk⟩)
      exact hno_check_before tc htc_lt q ⟨htc_ch, by rw [htc_r, hqr]⟩
    have hnl : (cfgS.proc q).phase ≠ .notLeader := by
      intro hk
      have hfl := (hinvS.proc_inv q).notLeader_empty hk ((perms q).symm x)
      rw [owns1, hfl] at hown; cases hown
    have hqual : algo1Qualified cfgS rStar q := by
      unfold algo1Qualified
      cases hph : (cfgS.proc q).phase
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact False.elim (hnf _ hph)
      · omega
      · exact False.elim (hnl hph)
    exact ⟨hqr, hnf, hnl, hqual⟩
  have hSown_sub : Sown ⊆ algo1QualifiedSet cfgS rStar := fun q hq =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ q, (hSown_prop q hq).2.2.2⟩
  have hSown_card : Sown.card ≤ n - rStar + 1 :=
    le_trans (Finset.card_le_card hSown_sub)
      (algo1_repaired_lemma1 hd hdn hM hinvS rStar hrStar_pos hrStar_le)
  have hcover : ∀ x : Fin m, ∃ q ∈ Sown, owns1 perms cfgS q x := by
    intro x
    obtain ⟨q, hown⟩ := (hinvS.mem_nonzero_iff x).mp (by have := hall_mem_ge x; change cfgS.mem x ≠ 0; omega)
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, ⟨x, hown⟩⟩, hown⟩
  have hsum_m := algo1_sum_counter_eq_of_cover hinvS Sown hcover
  have hSown_ne : Sown.Nonempty := by obtain ⟨q, hq, _⟩ := hcover ⟨0, hm⟩; exact ⟨q, hq⟩
  have hex_good : ∃ q ∈ Sown, m ≤ (cfgS.proc q).counter * (n - rStar + 1) := by
    by_contra hnone
    push Not at hnone
    have hlt_sum := Finset.sum_lt_sum_of_nonempty hSown_ne hnone
    rw [← Finset.sum_mul, hsum_m, Finset.sum_const, smul_eq_mul] at hlt_sum
    have hle_rhs : Sown.card * m ≤ (n - rStar + 1) * m := Nat.mul_le_mul_right m hSown_card
    have hcomm : m * (n - rStar + 1) = (n - rStar + 1) * m := mul_comm _ _
    omega
  obtain ⟨qStar, hqStar_mem, hqStar_ge⟩ := hex_good
  obtain ⟨hqStar_r, hqStar_nf, hqStar_nl, _⟩ := hSown_prop qStar hqStar_mem
  have hqStar_P : qStar ∈ P := by
    by_contra hnot
    have hinit := execAnon_proc_init_of_not_mem (algo1 n d m) perms hP hnot tStar
    have h0 : (cfgS.proc qStar).round = 0 := by rw [hinit]; rfl
    omega
  have hnever := algo1_passing_never_notLeader perms sched qStar tStar T
    (fun t ht => hmax_all t ht qStar) hqStar_r hqStar_ge ⟨hqStar_nf, hqStar_nl⟩
    T htStar_le (le_refl T)
  exact hnever.2.2.2 (hno_lead qStar hqStar_P)

/-- Per-process bounded progress rank for Algorithm 1 fair-schedule termination. -/
private def algo1PhaseRank (m : ℕ) : Algo1Phase → ℕ
  | .writeOwned j => j
  | .scanRead j => m + 1 + j
  | .scanCas j => m + 1 + j
  | .check => 2 * m + 2
  | .inc => 2 * m + 3
  | .freeOwned j => 2 * m + 4 + j
  | .leader => 3 * m + 5
  | .notLeader => 3 * m + 5

/-- Per-process progress measure for Algorithm 1. -/
private def algo1ProcProgress (m : ℕ) (s : Algo1State m) : ℕ :=
  s.round * (4 * m + 6) + algo1PhaseRank m s.phase

/-- Global progress sum over all `n` processes in Algorithm 1. -/
private def algo1TotalProgress {n m : ℕ} (cfg : SysCfg n m (Algo1State m) ℕ) : ℕ :=
  ∑ p : Fin n, algo1ProcProgress m (cfg.proc p)

/-- Per-step monotonicity of `algo1ProcProgress` plus memory-freeze characterization. -/
private theorem algo1_step_progress_and_mem {n d m : ℕ} {perms : MemPerms n m}
    {cfg : SysCfg n m (Algo1State m) ℕ} (hinv : Algo1Inv d perms cfg) (p : Fin n) :
    algo1ProcProgress m (cfg.proc p) ≤
      algo1ProcProgress m ((stepAnonCfg (algo1 n d m) perms cfg p).proc p) ∧
    (algo1ProcProgress m ((stepAnonCfg (algo1 n d m) perms cfg p).proc p) =
      algo1ProcProgress m (cfg.proc p) →
      (stepAnonCfg (algo1 n d m) perms cfg p).mem = cfg.mem) := by
  rw [stepAnonCfg_eq]
  have hple := (hinv.proc_inv p).phase_j_le
  cases hph : (cfg.proc p).phase with
  | leader => simp [algo1, algo1Step, hph]
  | notLeader => simp [algo1, algo1Step, hph]
  | inc =>
      simp only [algo1, algo1Step, hph, Function.update_self, algo1ProcProgress, algo1PhaseRank]
      constructor
      · have : ((cfg.proc p).round + 1) * (4 * m + 6) + 0 =
            (cfg.proc p).round * (4 * m + 6) + (4 * m + 6) := by ring
        omega
      · intro h
        have : ((cfg.proc p).round + 1) * (4 * m + 6) + 0 =
            (cfg.proc p).round * (4 * m + 6) + (4 * m + 6) := by ring
        omega
  | writeOwned j =>
      have hjle := hple.1 j hph
      simp only [algo1, algo1Step, hph]
      by_cases hj : j < m
      · simp only [hj, dite_true]
        cases (cfg.proc p).myview ⟨j, hj⟩ <;>
          simp only [Bool.false_eq_true, ite_true, ite_false, applyRMW, Function.update_self,
            algo1ProcProgress, hph, algo1PhaseRank] <;>
          exact ⟨by omega, fun h => by omega⟩
      · simp only [hj, dite_false, Function.update_self, algo1ProcProgress, hph, algo1PhaseRank]
        exact ⟨by omega, fun h => by omega⟩
  | scanRead j =>
      have hjle := hple.2.1 j hph
      simp only [algo1, algo1Step, hph]
      by_cases hj : j < m
      · simp only [hj, dite_true, applyRMW, Function.update_eq_self]
        by_cases hlt : cfg.mem (perms p ⟨j, hj⟩) < (cfg.proc p).round <;>
          simp only [hlt, ite_true, ite_false, Function.update_self,
            algo1ProcProgress, hph, algo1PhaseRank] <;>
          exact ⟨by omega, fun _ => trivial⟩
      · simp only [hj, dite_false, Function.update_self, algo1ProcProgress, hph, algo1PhaseRank]
        exact ⟨by omega, fun _ => trivial⟩
  | scanCas j =>
      have hj := hple.2.2.1 j hph
      simp only [algo1, algo1Step, hph, hj, dite_true, applyRMW]
      by_cases hz : cfg.mem (perms p ⟨j, hj⟩) = 0
      · simp only [hz, ite_true, Function.update_self, algo1ProcProgress, hph, algo1PhaseRank]
        exact ⟨by omega, fun h => by omega⟩
      · simp only [hz, ite_false, Function.update_eq_self, Function.update_self,
          algo1ProcProgress, hph, algo1PhaseRank]
        exact ⟨by omega, fun _ => trivial⟩
  | check =>
      simp only [algo1, algo1Step, hph]
      split_ifs <;>
        simp only [Function.update_self, algo1ProcProgress, hph, algo1PhaseRank] <;>
        exact ⟨by omega, fun _ => trivial⟩
  | freeOwned j =>
      have hjle := hple.2.2.2 j hph
      simp only [algo1, algo1Step, hph]
      by_cases hj : j < m
      · simp only [hj, dite_true]
        cases (cfg.proc p).myview ⟨j, hj⟩ <;>
          simp only [Bool.false_eq_true, ite_true, ite_false, applyRMW, Function.update_self,
            algo1ProcProgress, hph, algo1PhaseRank] <;>
          exact ⟨by omega, fun h => by omega⟩
      · simp only [hj, dite_false, Function.update_self, algo1ProcProgress, hph, algo1PhaseRank]
        exact ⟨by omega, fun h => by omega⟩

/-- **Fair-Schedule Termination of Algorithm 1:** Every fair execution of Algorithm 1 on any
participating set `P` terminates in finitely many steps. -/
theorem algo1_fair_terminates {n d m : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    (P : Finset (Fin n)) (perms : MemPerms n m) (sched : ℕ → Fin n)
    (hfair : IsFairSchedule P sched) :
    ∃ T : ℕ, TerminatedOn P (algo1 n d m).decision (execAnon (algo1 n d m) perms sched T) := by
  classical
  have hstep_mono : ∀ t,
      algo1ProcProgress m ((execAnon (algo1 n d m) perms sched t).proc (sched t)) ≤
        algo1ProcProgress m ((execAnon (algo1 n d m) perms sched (t + 1)).proc (sched t)) :=
    fun t => (algo1_step_progress_and_mem (algo1Inv_exec hd hdn perms sched t) (sched t)).1
  have htot_mono : ∀ t,
      algo1TotalProgress (execAnon (algo1 n d m) perms sched t) ≤
        algo1TotalProgress (execAnon (algo1 n d m) perms sched (t + 1)) := by
    intro t
    apply Finset.sum_le_sum
    intro q _
    by_cases hq : q = sched t
    · subst hq; exact hstep_mono t
    · rw [execAnon_proc_ne (algo1 n d m) perms sched t hq]
  have htot_le : ∀ t,
      algo1TotalProgress (execAnon (algo1 n d m) perms sched t) ≤
        n * ((n - d + 1) * (4 * m + 6) + (3 * m + 5)) := by
    intro t
    have hinv := algo1Inv_exec hd hdn perms sched t
    calc ∑ q : Fin n, algo1ProcProgress m ((execAnon (algo1 n d m) perms sched t).proc q)
        ≤ ∑ _q : Fin n, ((n - d + 1) * (4 * m + 6) + (3 * m + 5)) := by
          apply Finset.sum_le_sum
          intro q _
          have hq := hinv.proc_inv q
          have hple := hq.phase_j_le
          unfold algo1ProcProgress
          have hrank : algo1PhaseRank m ((execAnon (algo1 n d m) perms sched t).proc q).phase ≤
              3 * m + 5 := by
            cases hph : ((execAnon (algo1 n d m) perms sched t).proc q).phase
            · simp [algo1PhaseRank]; omega
            · have := hple.1 _ hph; simp [algo1PhaseRank]; omega
            · have := hple.2.1 _ hph; simp [algo1PhaseRank]; omega
            · have := hple.2.2.1 _ hph; simp [algo1PhaseRank]; omega
            · simp [algo1PhaseRank]; omega
            · have := hple.2.2.2 _ hph; simp [algo1PhaseRank]; omega
            · simp [algo1PhaseRank]
            · simp [algo1PhaseRank]
          have hmul := Nat.mul_le_mul_right (4 * m + 6) hq.round_le
          omega
      _ = n * ((n - d + 1) * (4 * m + 6) + (3 * m + 5)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨T, hstab⟩ := exists_stabilize_of_monotone_le _ _ htot_mono htot_le
  have hproc_eq_of_stab : ∀ t ≥ T,
      algo1ProcProgress m ((execAnon (algo1 n d m) perms sched (t + 1)).proc (sched t)) =
        algo1ProcProgress m ((execAnon (algo1 n d m) perms sched t).proc (sched t)) := by
    intro t ht
    have hsum_eq : algo1TotalProgress (execAnon (algo1 n d m) perms sched (t + 1)) =
        algo1TotalProgress (execAnon (algo1 n d m) perms sched t) := by
      rw [hstab (t + 1) (by omega), hstab t ht]
    by_contra hne
    have hlt : algo1ProcProgress m ((execAnon (algo1 n d m) perms sched t).proc (sched t)) <
        algo1ProcProgress m ((execAnon (algo1 n d m) perms sched (t + 1)).proc (sched t)) := by
      have := hstep_mono t; omega
    have hsum_lt : algo1TotalProgress (execAnon (algo1 n d m) perms sched t) <
        algo1TotalProgress (execAnon (algo1 n d m) perms sched (t + 1)) := by
      apply Finset.sum_lt_sum
      · intro q _
        by_cases hq : q = sched t
        · subst hq; exact hstep_mono t
        · rw [execAnon_proc_ne (algo1 n d m) perms sched t hq]
      · exact ⟨sched t, Finset.mem_univ _, hlt⟩
    omega
  have hmem_frozen : ∀ t ≥ T,
      (execAnon (algo1 n d m) perms sched t).mem = (execAnon (algo1 n d m) perms sched T).mem := by
    intro t ht
    induction t with
    | zero =>
        have h0 : T = 0 := by omega
        subst h0; rfl
    | succ t ih =>
        by_cases hEq : T = t + 1
        · subst hEq; rfl
        · rw [← ih (by omega), execAnon_succ]
          exact (algo1_step_progress_and_mem (algo1Inv_exec hd hdn perms sched t) (sched t)).2
            (hproc_eq_of_stab t (by omega))
  refine ⟨T, ?_⟩
  by_contra hnot_term
  unfold TerminatedOn at hnot_term
  push Not at hnot_term
  let active : Finset (Fin n) := P.filter (fun p => !((algo1 n d m).decision
    ((execAnon (algo1 n d m) perms sched T).proc p)).isSome)
  have hact_ne : active.Nonempty := by
    obtain ⟨p, hp, hnd⟩ := hnot_term
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, by simp [hnd]⟩⟩
  have hact_stuck : ∀ p ∈ active,
      ∃ j : Fin m,
        (((execAnon (algo1 n d m) perms sched T).proc p).phase = .scanRead j.val ∨
         ((execAnon (algo1 n d m) perms sched T).proc p).phase = .scanCas j.val) ∧
        0 < (execAnon (algo1 n d m) perms sched T).mem (perms p j) ∧
        (execAnon (algo1 n d m) perms sched T).mem (perms p j) <
          ((execAnon (algo1 n d m) perms sched T).proc p).round := by
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hnd : ¬ ((algo1 n d m).decision ((execAnon (algo1 n d m) perms sched T).proc p)).isSome := by
      have h := (Finset.mem_filter.mp hp).2; simpa using h
    have hnot_done : ((execAnon (algo1 n d m) perms sched T).proc p).phase ≠ .leader ∧
        ((execAnon (algo1 n d m) perms sched T).proc p).phase ≠ .notLeader := by
      have hiff := algo1_decision_isSome n d m ((execAnon (algo1 n d m) perms sched T).proc p)
      exact ⟨fun h => hnd (hiff.mpr (Or.inl h)), fun h => hnd (hiff.mpr (Or.inr h))⟩
    obtain ⟨t₁, ht₁_ge, hst₁, hun₁⟩ := exists_next_step_of_fair hfair hpP T
    set s := (execAnon (algo1 n d m) perms sched T).proc p
    have hpeq₁ : (execAnon (algo1 n d m) perms sched t₁).proc p = s :=
      execAnon_proc_eq_of_unscheduled (algo1 n d m) perms sched p ht₁_ge hun₁
    have hprog₁ := hproc_eq_of_stab t₁ ht₁_ge
    rw [execAnon_succ, hst₁, stepAnonCfg_eq] at hprog₁
    have hinv₁ := algo1Inv_exec hd hdn perms sched t₁
    have hmem₁ := hmem_frozen t₁ ht₁_ge
    rw [hpeq₁] at hprog₁
    cases hph : s.phase with
    | leader => exact False.elim (hnot_done.1 hph)
    | notLeader => exact False.elim (hnot_done.2 hph)
    | inc =>
        exfalso
        simp only [algo1, algo1Step, hph, Function.update_self,
          algo1ProcProgress, algo1PhaseRank] at hprog₁
        have : (s.round + 1) * (4 * m + 6) + 0 = s.round * (4 * m + 6) + (4 * m + 6) := by ring
        omega
    | writeOwned j =>
        exfalso
        have hjle := (hinv₁.proc_inv p).phase_j_le.1 j (by rw [hpeq₁, hph])
        simp only [algo1, algo1Step, hph] at hprog₁
        by_cases hj : j < m
        · simp only [hj, dite_true] at hprog₁
          cases hmy : s.myview ⟨j, hj⟩ <;>
            simp only [hmy, Bool.false_eq_true, ite_true, ite_false, applyRMW, Function.update_self,
              algo1ProcProgress, hph, algo1PhaseRank] at hprog₁ <;> omega
        · simp only [hj, dite_false, Function.update_self, algo1ProcProgress,
            hph, algo1PhaseRank] at hprog₁; omega
    | check =>
        exfalso
        simp only [algo1, algo1Step, hph] at hprog₁
        split_ifs at hprog₁ <;>
          simp only [Function.update_self, algo1ProcProgress, hph, algo1PhaseRank] at hprog₁ <;>
          omega
    | freeOwned j =>
        exfalso
        have hjle := (hinv₁.proc_inv p).phase_j_le.2.2.2 j (by rw [hpeq₁, hph])
        simp only [algo1, algo1Step, hph] at hprog₁
        by_cases hj : j < m
        · simp only [hj, dite_true] at hprog₁
          cases hmy : s.myview ⟨j, hj⟩ <;>
            simp only [hmy, Bool.false_eq_true, ite_true, ite_false, applyRMW, Function.update_self,
              algo1ProcProgress, hph, algo1PhaseRank] at hprog₁ <;> omega
        · simp only [hj, dite_false, Function.update_self, algo1ProcProgress,
            hph, algo1PhaseRank] at hprog₁; omega
    | scanRead j =>
        have hjle := (hinv₁.proc_inv p).phase_j_le.2.1 j (by rw [hpeq₁, hph])
        by_cases hj : j < m
        · by_cases hlt : (execAnon (algo1 n d m) perms sched t₁).mem (perms p ⟨j, hj⟩) < s.round
          · have hst_next : (execAnon (algo1 n d m) perms sched (t₁ + 1)).proc p =
                { s with phase := .scanCas j } := by
              rw [execAnon_succ, hst₁, stepAnonCfg_eq, hpeq₁]
              simp only [algo1_step_eq, algo1Step, hph, hj, dite_true, applyRMW, hlt, ite_true,
                Function.update_self]
            obtain ⟨t₂, ht₂_ge, hst₂, hun₂⟩ := exists_next_step_of_fair hfair hpP (t₁ + 1)
            have hpeq₂ := execAnon_proc_eq_of_unscheduled (algo1 n d m) perms sched p ht₂_ge hun₂
            rw [hst_next] at hpeq₂
            have hprog₂ := hproc_eq_of_stab t₂ (by omega)
            rw [execAnon_succ, hst₂, stepAnonCfg_eq, hpeq₂] at hprog₂
            have hmem₂ := hmem_frozen t₂ (by omega)
            have hnz : (execAnon (algo1 n d m) perms sched T).mem (perms p ⟨j, hj⟩) ≠ 0 := by
              intro hz
              have hz₂ : (execAnon (algo1 n d m) perms sched t₂).mem (perms p ⟨j, hj⟩) = 0 := by
                rw [hmem₂, hz]
              simp only [algo1_step_eq, algo1Step, hj, dite_true, applyRMW, hz₂, ite_true,
                Function.update_self, algo1ProcProgress, algo1PhaseRank] at hprog₂
              omega
            exact ⟨⟨j, hj⟩, Or.inl rfl, by omega, by rwa [hmem₁] at hlt⟩
          · exfalso
            simp only [algo1_step_eq, algo1Step, hph, hj, dite_true, applyRMW, hlt, ite_false,
              Function.update_self, algo1ProcProgress, algo1PhaseRank] at hprog₁
            omega
        · exfalso
          simp only [algo1_step_eq, algo1Step, hph, hj, dite_false, Function.update_self,
            algo1ProcProgress, algo1PhaseRank] at hprog₁
          omega
    | scanCas j =>
        have hj := (hinv₁.proc_inv p).phase_j_le.2.2.1 j (by rw [hpeq₁, hph])
        have hnz : (execAnon (algo1 n d m) perms sched T).mem (perms p ⟨j, hj⟩) ≠ 0 := by
          intro hz
          have hz₁ : (execAnon (algo1 n d m) perms sched t₁).mem (perms p ⟨j, hj⟩) = 0 := by
            rw [hmem₁, hz]
          simp only [algo1_step_eq, algo1Step, hph, hj, dite_true, applyRMW, hz₁, ite_true,
            Function.update_self, algo1ProcProgress, algo1PhaseRank] at hprog₁
          omega
        have hst_next : (execAnon (algo1 n d m) perms sched (t₁ + 1)).proc p =
            { s with phase := .scanRead j } := by
          have hnz₁ : (execAnon (algo1 n d m) perms sched t₁).mem (perms p ⟨j, hj⟩) ≠ 0 := by
            rwa [hmem₁]
          rw [execAnon_succ, hst₁, stepAnonCfg_eq, hpeq₁]
          simp only [algo1_step_eq, algo1Step, hph, hj, dite_true, applyRMW, hnz₁, ite_false,
            Function.update_self]
        obtain ⟨t₂, ht₂_ge, hst₂, hun₂⟩ := exists_next_step_of_fair hfair hpP (t₁ + 1)
        have hpeq₂ := execAnon_proc_eq_of_unscheduled (algo1 n d m) perms sched p ht₂_ge hun₂
        rw [hst_next] at hpeq₂
        have hprog₂ := hproc_eq_of_stab t₂ (by omega)
        rw [execAnon_succ, hst₂, stepAnonCfg_eq, hpeq₂] at hprog₂
        have hmem₂ := hmem_frozen t₂ (by omega)
        have hlt : (execAnon (algo1 n d m) perms sched T).mem (perms p ⟨j, hj⟩) < s.round := by
          by_contra hge
          have hge₂ : ¬ (execAnon (algo1 n d m) perms sched t₂).mem (perms p ⟨j, hj⟩) < s.round := by
            rw [hmem₂]; exact hge
          simp only [algo1_step_eq, algo1Step, hj, dite_true, applyRMW, hge₂, ite_false,
            Function.update_self, algo1ProcProgress, algo1PhaseRank] at hprog₂
          omega
        exact ⟨⟨j, hj⟩, Or.inr rfl, by omega, hlt⟩
  obtain ⟨pMin, hpMin_mem, hpMin_le⟩ :=
    Finset.exists_min_image active
      (fun p => ((execAnon (algo1 n d m) perms sched T).proc p).round) hact_ne
  obtain ⟨jMin, _, hpos_mem, hlt_mem⟩ := hact_stuck pMin hpMin_mem
  set xMin : Fin m := perms pMin jMin
  have hinvT := algo1Inv_exec hd hdn perms sched T
  obtain ⟨qOwn, hown⟩ := (hinvT.mem_nonzero_iff xMin).mp (by omega)
  have hqOwn_P : qOwn ∈ P := by
    by_contra hnot
    have hinit := execAnon_proc_init_of_not_mem (algo1 n d m) perms hfair.1 hnot T
    rw [owns1, hinit] at hown; cases hown
  have hval := hinvT.mem_val_owned qOwn xMin hown
  by_cases hqAct : qOwn ∈ active
  · obtain ⟨_, hq_ph, _, _⟩ := hact_stuck qOwn hqAct
    have hqr_eq : (execAnon (algo1 n d m) perms sched T).mem xMin =
        ((execAnon (algo1 n d m) perms sched T).proc qOwn).round := by
      rcases hq_ph with hsr | hsc
      · rw [hsr] at hval; exact hval
      · rw [hsc] at hval; exact hval
    have hmin_le := hpMin_le qOwn hqAct
    omega
  · have hqTerm : ((algo1 n d m).decision ((execAnon (algo1 n d m) perms sched T).proc qOwn)).isSome := by
      by_contra hnt
      exact hqAct (Finset.mem_filter.mpr ⟨hqOwn_P, by simp [hnt]⟩)
    rcases (algo1_decision_isSome n d m _).mp hqTerm with hlead | hnl
    · rw [hlead] at hval
      have hlr := (hinvT.proc_inv qOwn).leader_round hlead
      have hrle := (hinvT.proc_inv pMin).round_le
      omega
    · have hfl := (hinvT.proc_inv qOwn).notLeader_empty hnl ((perms qOwn).symm xMin)
      rw [owns1, hfl] at hown; cases hown

/-- **Theorem 2 (Imbs–Raynal–Taubenfeld 2022, Algorithm 1 Correctness):**
For `1 ≤ d < n`, `1 ≤ m`, and `m ∈ M(n, d)`, Algorithm 1 solves non-mandatory `d`-election in
the fully anonymous RMW shared-memory model. -/
theorem irt22_theorem2_algo1_solves {n d m : ℕ} (hd : 1 ≤ d) (hdn : d < n) (hm : 0 < m)
    (hM : inMSet n d m) :
    AnonSolvesNonMandatoryDElection n d (algo1 n d m) := by
  intro P hPne perms sched hfair
  obtain ⟨T, hterm⟩ := algo1_fair_terminates hd hdn P perms sched hfair
  exact ⟨T, hterm,
    algo1_repaired_lemma3_at_least_one_leader hd hdn hm hM hPne perms sched hfair.1 hterm,
    algo1_lemma2_at_most_d_leaders hd hdn hM (algo1Inv_exec hd hdn perms sched T) P⟩

/-- **Exact Space Characterization for Non-Mandatory RMW `d`-Election (Table 1, Row 1):**
For `1 ≤ d < n` and `m ≥ 1`, there exists a fully anonymous RMW non-mandatory `d`-election
algorithm using `m` registers if and only if `m ∈ M(n, d)`. -/
theorem irt22_nonmandatory_delection_iff {n d m : ℕ} (hd : 1 ≤ d) (hdn : d < n) (hm : 0 < m) :
    (∃ (S V : Type) (_ : DecidableEq V) (A : AnonRMWAlgo m S V),
      AnonSolvesNonMandatoryDElection n d A) ↔ inMSet n d m := by
  constructor
  · rintro ⟨S, V, _, A, hsolves⟩
    by_contra hnotM
    exact irt22_theorem1_anon_nonmandatory_impossibility hm hnotM A hsolves
  · intro hM
    exact ⟨Algo1State m, ℕ, inferInstance, algo1 n d m,
      irt22_theorem2_algo1_solves hd hdn hm hM⟩

/-! ## Section 3: Positive Bézout Identity (Theorem 4) and Algorithm 2 (Theorems 5, 7, Cor. 1) -/

/-- Minimal strictly positive multiplier `v ≥ 1` in the Bézout identity `u * m = v * n + d`
when `gcd(m, n) ∣ d`. -/
def posBezoutV (m n d : ℕ) : ℕ :=
  let g := Nat.gcd m n
  let q : ℤ := (d / g : ℕ)
  let sv : ℤ := (m / g : ℕ)
  let v0 : ℤ := -(Nat.gcdB m n * q)
  ((v0 - 1) % sv).toNat + 1

/-- Corresponding strictly positive multiplier `u ≥ 1` satisfying `u * m = v * n + d`. -/
def posBezoutU (m n d : ℕ) : ℕ :=
  (posBezoutV m n d * n + d) / m

/-- **Theorem 4 (Constructive Minimal Positive Bézout Identity):**
For any positive integers `m, n, d` with `gcd(m, n) ∣ d`, the computable pair
`(u, v) = (posBezoutU m n d, posBezoutV m n d)` satisfies `1 ≤ u`, `1 ≤ v`, `v ≤ m / gcd(m, n)`,
and `u * m = v * n + d`. -/
theorem irt22_theorem4_positive_bezout {m n d : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hdvd : Nat.gcd m n ∣ d) :
    1 ≤ posBezoutU m n d ∧ 1 ≤ posBezoutV m n d ∧
    posBezoutV m n d ≤ m / Nat.gcd m n ∧
    posBezoutU m n d * m = posBezoutV m n d * n + d := by
  set g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hgm : (m / g) * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hgn : (n / g) * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have hgd : (d / g) * g = d := Nat.div_mul_cancel hdvd
  have hsv_pos_nat : 0 < m / g := by
    by_contra h0
    have hz : m / g = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, zero_mul] at hgm; omega
  set q : ℤ := ((d / g : ℕ) : ℤ)
  set sv : ℤ := ((m / g : ℕ) : ℤ)
  set su : ℤ := ((n / g : ℕ) : ℤ)
  set v0 : ℤ := -(Nat.gcdB m n * q)
  have hsv_pos : (0 : ℤ) < sv := Int.natCast_pos.mpr hsv_pos_nat
  have hrem_nn : 0 ≤ (v0 - 1) % sv := Int.emod_nonneg (v0 - 1) (ne_of_gt hsv_pos)
  have hrem_lt : (v0 - 1) % sv < sv := Int.emod_lt_of_pos (v0 - 1) hsv_pos
  have hv_pos : 1 ≤ posBezoutV m n d := Nat.succ_le_succ (Nat.zero_le _)
  have hv_le : posBezoutV m n d ≤ m / g := by
    unfold posBezoutV
    have hlt_nat : ((v0 - 1) % sv).toNat < m / g := (Int.toNat_lt hrem_nn).mpr hrem_lt
    exact Nat.succ_le_of_lt hlt_nat
  have hbez_z : (g : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n :=
    Nat.gcd_eq_gcd_ab m n
  have hd_z : (d : ℤ) = (m : ℤ) * (Nat.gcdA m n * q) - (n : ℤ) * v0 := by
    have hq_mul : (d : ℤ) = q * (g : ℤ) := by dsimp only [q]; exact_mod_cast hgd.symm
    rw [hq_mul, hbez_z]; dsimp only [v0]; ring
  have hv_cast : (posBezoutV m n d : ℤ) = v0 - sv * ((v0 - 1) / sv) := by
    unfold posBezoutV
    change ((((v0 - 1) % sv).toNat + 1 : ℕ) : ℤ) = v0 - sv * ((v0 - 1) / sv)
    rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hrem_nn]
    have hdm := Int.mul_ediv_add_emod (v0 - 1) sv
    linarith
  have hsv_n : sv * (n : ℤ) = (m : ℤ) * su := by
    have hnat : (m / g) * n = m * (n / g) := by
      calc (m / g) * n = (m / g) * ((n / g) * g) := by rw [hgn]
        _ = ((m / g) * g) * (n / g) := by ring
        _ = m * (n / g) := by rw [hgm]
    dsimp only [sv, su]; exact_mod_cast hnat
  have hdiv_z : (m : ℤ) ∣ ((posBezoutV m n d * n + d : ℕ) : ℤ) := by
    refine ⟨Nat.gcdA m n * q - su * ((v0 - 1) / sv), ?_⟩
    push_cast
    rw [hv_cast, hd_z]
    calc (v0 - sv * ((v0 - 1) / sv)) * (n : ℤ) + ((m : ℤ) * (Nat.gcdA m n * q) - (n : ℤ) * v0)
        = (m : ℤ) * (Nat.gcdA m n * q) - (sv * (n : ℤ)) * ((v0 - 1) / sv) := by ring
      _ = (m : ℤ) * (Nat.gcdA m n * q) - ((m : ℤ) * su) * ((v0 - 1) / sv) := by rw [hsv_n]
      _ = (m : ℤ) * (Nat.gcdA m n * q - su * ((v0 - 1) / sv)) := by ring
  have hdiv_nat : m ∣ posBezoutV m n d * n + d := Int.natCast_dvd_natCast.mp hdiv_z
  have heq : posBezoutU m n d * m = posBezoutV m n d * n + d := Nat.div_mul_cancel hdiv_nat
  have hu_pos : 1 ≤ posBezoutU m n d := by
    by_contra h0
    have huz : posBezoutU m n d = 0 := by omega
    rw [huz, zero_mul] at heq
    have hvn : 1 ≤ posBezoutV m n d * n := Nat.mul_pos hv_pos hn
    omega
  exact ⟨hu_pos, hv_pos, hv_le, heq⟩

/-- **Minimality of `(posBezoutU, posBezoutV)`:** For any positive integer solution
`(u', v') ≥ (1, 1)` to `u' * m = v' * n + d`, we have `posBezoutU ≤ u'` and `posBezoutV ≤ v'`. -/
theorem posBezout_minimal {m n d u' v' : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hdvd : Nat.gcd m n ∣ d) (hv' : 1 ≤ v') (heq' : u' * m = v' * n + d) :
    posBezoutU m n d ≤ u' ∧ posBezoutV m n d ≤ v' := by
  obtain ⟨_, _, hv_le, heq⟩ := irt22_theorem4_positive_bezout hm hn hd hdvd
  set g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hv_le_v' : posBezoutV m n d ≤ v' := by
    by_contra hlt
    have hv_gt : v' < posBezoutV m n d := by omega
    have hu_gt : u' < posBezoutU m n d := by
      have h1 : u' * m < posBezoutU m n d * m := by
        rw [heq', heq]
        have := Nat.mul_lt_mul_of_pos_right hv_gt hn
        omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hdiff : (posBezoutU m n d - u') * m = (posBezoutV m n d - v') * n := by
      have h1 : (posBezoutU m n d - u') * m + u' * m = posBezoutU m n d * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hu_gt)]
      have h2 : (posBezoutV m n d - v') * n + v' * n = posBezoutV m n d * n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hv_gt)]
      omega
    have hgm : (m / g) * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
    have hgn : (n / g) * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
    have hdiff_red : (posBezoutU m n d - u') * (m / g) = (posBezoutV m n d - v') * (n / g) := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos
      calc (posBezoutU m n d - u') * (m / g) * g
          = (posBezoutU m n d - u') * ((m / g) * g) := by ring
        _ = (posBezoutU m n d - u') * m := by rw [hgm]
        _ = (posBezoutV m n d - v') * n := hdiff
        _ = (posBezoutV m n d - v') * ((n / g) * g) := by rw [hgn]
        _ = (posBezoutV m n d - v') * (n / g) * g := by ring
    have hcop : Nat.Coprime (m / g) (n / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdvd_diff : (m / g) ∣ (posBezoutV m n d - v') :=
      hcop.dvd_of_dvd_mul_right ⟨posBezoutU m n d - u', by rw [← hdiff_red, mul_comm]⟩
    have hge_diff : m / g ≤ posBezoutV m n d - v' := Nat.le_of_dvd (by omega) hdvd_diff
    omega
  have hu_le_u' : posBezoutU m n d ≤ u' := by
    have h1 : posBezoutU m n d * m ≤ u' * m := by
      rw [heq, heq']
      have := Nat.mul_le_mul_right n hv_le_v'
      omega
    exact Nat.le_of_mul_le_mul_right h1 hm
  exact ⟨hu_le_u', hv_le_v'⟩

/-- **Reduced Bézout Equation (Section 3.2 Remark):** Dividing `u * m = v * n + d` by
`g = gcd(m, n)` yields `u * (m / g) = v * (n / g) + (d / g)`. -/
theorem posBezout_reduced_eq {m n d : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hdvd : Nat.gcd m n ∣ d) :
    posBezoutU m n d * (m / Nat.gcd m n) =
      posBezoutV m n d * (n / Nat.gcd m n) + d / Nat.gcd m n := by
  obtain ⟨_, _, _, heq⟩ := irt22_theorem4_positive_bezout hm hn hd hdvd
  set g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  apply Nat.eq_of_mul_eq_mul_right hg_pos
  have hgm : (m / g) * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hgn : (n / g) * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have hgd : (d / g) * g = d := Nat.div_mul_cancel hdvd
  calc posBezoutU m n d * (m / g) * g
      = posBezoutU m n d * ((m / g) * g) := by ring
    _ = posBezoutU m n d * m := by rw [hgm]
    _ = posBezoutV m n d * n + d := heq
    _ = posBezoutV m n d * ((n / g) * g) + (d / g) * g := by rw [hgn, hgd]
    _ = (posBezoutV m n d * (n / g) + d / g) * g := by ring

/-- Deterministic scan helper finding the first local register index `x : Fin m` with
`view x < u`. -/
def firstLtUAux (m u : ℕ) (view : Fin m → ℕ) : ∀ k : ℕ, k ≤ m → Option (Fin m)
  | k, hk =>
      if hlt : k < m then
        if view ⟨k, hlt⟩ < u then some ⟨k, hlt⟩
        else firstLtUAux m u view (k + 1) (by omega)
      else none
termination_by k => m - k

/-- `firstLtUAux` returns `some x` only when `view x < u`. -/
theorem firstLtUAux_some_lt (m u : ℕ) (view : Fin m → ℕ) (k : ℕ) (hk : k ≤ m) {x : Fin m}
    (hs : firstLtUAux m u view k hk = some x) : view x < u := by
  unfold firstLtUAux at hs
  by_cases hlt : k < m
  · simp only [hlt, dite_true] at hs
    by_cases hv : view ⟨k, hlt⟩ < u
    · simp only [hv, ite_true, Option.some.injEq] at hs
      subst hs; exact hv
    · simp only [hv, ite_false] at hs
      exact firstLtUAux_some_lt m u view (k + 1) (by omega) hs
  · simp [hlt] at hs
termination_by m - k

/-- `firstLtUAux` returns `none` iff every index `i ≥ k` has `u ≤ view i`. -/
theorem firstLtUAux_none_ge (m u : ℕ) (view : Fin m → ℕ) (k : ℕ) (hk : k ≤ m)
    (hn : firstLtUAux m u view k hk = none) : ∀ i : Fin m, k ≤ i.val → u ≤ view i := by
  unfold firstLtUAux at hn
  by_cases hlt : k < m
  · simp only [hlt, dite_true] at hn
    by_cases hv : view ⟨k, hlt⟩ < u
    · simp [hv] at hn
    · simp only [hv, ite_false] at hn
      intro i hi
      by_cases heq : i.val = k
      · have hfin : i = ⟨k, hlt⟩ := Fin.ext heq
        subst hfin; omega
      · exact firstLtUAux_none_ge m u view (k + 1) (by omega) hn i (by omega)
  · intro i hi; have := i.isLt; omega
termination_by m - k

/-- First local register index `x : Fin m` satisfying `view x < u`, if any exists. -/
def firstLtU (m u : ℕ) (view : Fin m → ℕ) : Option (Fin m) :=
  firstLtUAux m u view 0 (Nat.zero_le m)

/-- Control-flow phases of Algorithm 2 (Figure 3). -/
inductive Algo2Phase (m : ℕ)
  | scan (j : ℕ)
  | casPhase1 (x : Fin m)
  | casPhase2 (x : Fin m)
  | leader
  | notLeader
  deriving DecidableEq

/-- Local state of an anonymous process executing Algorithm 2 over `m` registers. -/
structure Algo2State (m : ℕ) where
  -- Current control-flow phase.
  phase : Algo2Phase m
  -- Number of Phase-1 squares captured so far (`won_i ∈ {0, ..., v}`).
  won : ℕ
  -- Non-atomic local snapshot `myview_i : Fin m → ℕ`.
  myview : Fin m → ℕ
  -- Running sum of `myview_i` entries read in the current scan (`sum_i`).
  seenSum : ℕ

/-- Initial local state of every process in Algorithm 2. -/
def algo2Init (m : ℕ) : Algo2State m :=
  ⟨.scan 0, 0, fun _ => 0, 0⟩

/-- Single atomic action of Algorithm 2 parameterized by `(n, m, u, v)`. -/
def algo2Step (n m u v : ℕ) (s : Algo2State m) : RMWAction m (Algo2State m) ℕ :=
  match s.phase with
  | .leader => .done .leader
  | .notLeader => .done .notLeader
  | .scan j =>
      if hj : j < m then
        .memOp ⟨j, hj⟩ .read (fun out =>
          match out with
          | .readVal val =>
              { s with
                phase := .scan (j + 1)
                myview := Function.update s.myview ⟨j, hj⟩ val
                seenSum := s.seenSum + val }
          | _ => s)
      else
        match firstLtU m u s.myview with
        | none => .localStep { s with phase := .notLeader }
        | some x =>
            if s.won < v then
              .localStep { s with phase := .casPhase1 x }
            else if v * n ≤ s.seenSum then
              .localStep { s with phase := .casPhase2 x }
            else
              .localStep { s with phase := .scan 0, seenSum := 0 }
  | .casPhase1 x =>
      .memOp x (.cas (s.myview x) (s.myview x + 1)) (fun out =>
        let newWon := match out with | .casRes true => s.won + 1 | _ => s.won
        if v * n ≤ s.seenSum then
          { s with won := newWon, phase := .casPhase2 x }
        else
          { s with won := newWon, phase := .scan 0, seenSum := 0 })
  | .casPhase2 x =>
      .memOp x (.cas (s.myview x) (s.myview x + 1)) (fun out =>
        match out with
        | .casRes true => { s with phase := .leader }
        | _ => { s with phase := .scan 0, seenSum := 0 })

/-- Algorithm 2 packaged as a fully anonymous RMW algorithm using the minimal positive Bézout
multipliers `(posBezoutU m n d, posBezoutV m n d)`. -/
def algo2 (n m d : ℕ) : AnonRMWAlgo m (Algo2State m) ℕ where
  initState := algo2Init m
  initVal := 0
  step := algo2Step n m (posBezoutU m n d) (posBezoutV m n d)

/-- Decision characterization for Algorithm 2. -/
theorem algo2_decision_eq_leader (n m d : ℕ) (s : Algo2State m) :
    (algo2 n m d).decision s = some .leader ↔ s.phase = .leader := by
  unfold AnonRMWAlgo.decision algo2 algo2Step
  cases hph : s.phase with
  | leader => simp [hph, RMWAction.decision?]
  | notLeader => simp [hph, RMWAction.decision?]
  | casPhase1 _ => simp [hph, RMWAction.decision?]
  | casPhase2 _ => simp [hph, RMWAction.decision?]
  | scan j =>
      by_cases hj : j < m
      · simp [hph, hj, RMWAction.decision?]
      · simp only [hph, hj, dite_false]
        cases firstLtU m (posBezoutU m n d) s.myview with
        | none => simp [RMWAction.decision?]
        | some _ => split_ifs <;> simp [RMWAction.decision?]

/-- Termination characterization for Algorithm 2. -/
theorem algo2_decision_isSome (n m d : ℕ) (s : Algo2State m) :
    ((algo2 n m d).decision s).isSome ↔ s.phase = .leader ∨ s.phase = .notLeader := by
  unfold AnonRMWAlgo.decision algo2 algo2Step
  cases hph : s.phase with
  | leader => simp [hph, RMWAction.decision?]
  | notLeader => simp [hph, RMWAction.decision?]
  | casPhase1 _ => simp [hph, RMWAction.decision?]
  | casPhase2 _ => simp [hph, RMWAction.decision?]
  | scan j =>
      by_cases hj : j < m
      · simp [hph, hj, RMWAction.decision?]
      · simp only [hph, hj, dite_false]
        cases firstLtU m (posBezoutU m n d) s.myview with
        | none => simp [RMWAction.decision?]
        | some _ => split_ifs <;> simp [RMWAction.decision?]

/-- Complete inductive invariant for Algorithm 2 under non-atomic scans and atomic CAS. -/
structure Algo2Inv {n m : ℕ} (d : ℕ) (perms : MemPerms n m)
    (cfg : SysCfg n m (Algo2State m) ℕ) : Prop where
  -- Every register holds at most `u`.
  mem_le : ∀ x : Fin m, cfg.mem x ≤ posBezoutU m n d
  -- Every process has captured at most `v` Phase-1 squares.
  won_le : ∀ p : Fin n, (cfg.proc p).won ≤ posBezoutV m n d
  -- Exact global square conservation: `∑ R[x] = ∑ won_p + #leaders`.
  conserve : ∑ x : Fin m, cfg.mem x =
    (∑ p : Fin n, (cfg.proc p).won) + electedCount Finset.univ (algo2 n m d).decision cfg
  -- Scan index bound.
  scan_j_le : ∀ p j, (cfg.proc p).phase = .scan j → j ≤ m
  -- Non-atomic scan snapshot lies componentwise below current physical memory.
  scan_view : ∀ p j, (cfg.proc p).phase = .scan j →
    (∀ i : Fin m, i.val < j → (cfg.proc p).myview i ≤ cfg.mem (perms p i)) ∧
    (cfg.proc p).seenSum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j), (cfg.proc p).myview i
  -- Snapshot and target-register bounds in `casPhase1` and `casPhase2`.
  cas_view : ∀ p x, ((cfg.proc p).phase = .casPhase1 x ∨ (cfg.proc p).phase = .casPhase2 x) →
    (∀ i : Fin m, (cfg.proc p).myview i ≤ cfg.mem (perms p i)) ∧
    (cfg.proc p).seenSum = ∑ i : Fin m, (cfg.proc p).myview i ∧
    (cfg.proc p).myview x < posBezoutU m n d
  -- `casPhase1` is only entered with `won < v` and `seenSum < v * n`.
  cas1_guard : ∀ p x, (cfg.proc p).phase = .casPhase1 x →
    (cfg.proc p).won < posBezoutV m n d ∧ (cfg.proc p).seenSum < posBezoutV m n d * n
  -- Phase barrier: once any process enters `casPhase2` or `leader`, EVERY process has `won = v`.
  phase_barrier : (∀ p, (cfg.proc p).phase = .leader → ∀ q, (cfg.proc q).won = posBezoutV m n d) ∧
    (∀ p x, (cfg.proc p).phase = .casPhase2 x → ∀ q, (cfg.proc q).won = posBezoutV m n d)
  -- A process enters `notLeader` only after all `u * m` squares are captured.
  notLeader_full : ∀ p, (cfg.proc p).phase = .notLeader →
    ∑ x : Fin m, cfg.mem x = posBezoutU m n d * m

/-- Key non-atomic phase-barrier lemma: in any configuration satisfying `Algo2Inv`, if a
process's non-atomic scan snapshot sums to at least `v * n`, then every process already has
`won = v`. -/
theorem algo2_phase_barrier_of_seenSum {n m d : ℕ} {perms : MemPerms n m}
    {cfg : SysCfg n m (Algo2State m) ℕ} (hinv : Algo2Inv d perms cfg)
    {p : Fin n} {view : Fin m → ℕ} (hle : ∀ i : Fin m, view i ≤ cfg.mem (perms p i))
    (hge : posBezoutV m n d * n ≤ ∑ i : Fin m, view i) :
    ∀ q : Fin n, (cfg.proc q).won = posBezoutV m n d := by
  have hsum_le : ∑ i : Fin m, view i ≤ ∑ x : Fin m, cfg.mem x := by
    calc ∑ i : Fin m, view i
        ≤ ∑ i : Fin m, cfg.mem (perms p i) := Finset.sum_le_sum (fun i _ => hle i)
      _ = ∑ x : Fin m, cfg.mem x := Equiv.sum_comp (perms p) cfg.mem
  by_cases hL : electedCount Finset.univ (algo2 n m d).decision cfg = 0
  · have hwon_sum : ∑ q : Fin n, (cfg.proc q).won = posBezoutV m n d * n := by
      have hcon := hinv.conserve
      rw [hL, add_zero] at hcon
      have hub : ∑ q : Fin n, (cfg.proc q).won ≤ posBezoutV m n d * n := by
        calc ∑ q : Fin n, (cfg.proc q).won
            ≤ ∑ _q : Fin n, posBezoutV m n d := Finset.sum_le_sum (fun q _ => hinv.won_le q)
          _ = n * posBezoutV m n d := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ = posBezoutV m n d * n := mul_comm _ _
      omega
    intro q
    by_contra hne
    have hlt : (cfg.proc q).won < posBezoutV m n d := by have := hinv.won_le q; omega
    have hsum_lt := Finset.sum_lt_sum (fun r _ => hinv.won_le r) ⟨q, Finset.mem_univ q, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum_lt
    omega
  · obtain ⟨pL, hpL⟩ := Finset.card_pos.mp
      (by omega : 0 < electedCount Finset.univ (algo2 n m d).decision cfg)
    have hph := (algo2_decision_eq_leader n m d _).mp (Finset.mem_filter.mp hpL).2
    exact hinv.phase_barrier.1 pL hph

/-- Initial configuration of Algorithm 2 satisfies `Algo2Inv`. -/
theorem algo2Inv_init {n m d : ℕ} (perms : MemPerms n m) :
    Algo2Inv d perms (initAnonCfg n (algo2 n m d)) := by
  refine
    { mem_le := fun _ => Nat.zero_le _
      won_le := fun _ => Nat.zero_le _
      conserve := by
        have hL : electedCount Finset.univ (algo2 n m d).decision
            (initAnonCfg n (algo2 n m d)) = 0 := by
          unfold electedCount electedSet
          have hempty : Finset.univ.filter (fun p : Fin n =>
              (algo2 n m d).decision ((initAnonCfg n (algo2 n m d)).proc p) = some .leader) = ∅ := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, algo2_decision_eq_leader]
            simp [initAnonCfg, algo2, algo2Init]
          rw [hempty, Finset.card_empty]
        rw [hL]; simp [initAnonCfg, algo2, algo2Init]
      scan_j_le := fun _ j hj => by
        simp only [initAnonCfg, algo2, algo2Init, Algo2Phase.scan.injEq] at hj; omega
      scan_view := fun _ j hj => by
        simp only [initAnonCfg, algo2, algo2Init, Algo2Phase.scan.injEq] at hj
        subst hj; simp [initAnonCfg, algo2, algo2Init]
      cas_view := fun _ _ h => by
        rcases h with h | h <;> simp [initAnonCfg, algo2, algo2Init] at h
      cas1_guard := fun _ _ h => by simp [initAnonCfg, algo2, algo2Init] at h
      phase_barrier := ⟨fun _ h => by simp [initAnonCfg, algo2, algo2Init] at h,
        fun _ _ h => by simp [initAnonCfg, algo2, algo2Init] at h⟩
      notLeader_full := fun _ h => by simp [initAnonCfg, algo2, algo2Init] at h }

/-- Helper: updating one process's state without changing whether it is `.leader` preserves
`electedCount`. -/
private theorem algo2_electedCount_update_nonleader {n m d : ℕ}
    (cfg : SysCfg n m (Algo2State m) ℕ) (p : Fin n) (s' : Algo2State m)
    (h1 : (cfg.proc p).phase ≠ .leader) (h2 : s'.phase ≠ .leader) (mem' : Fin m → ℕ) :
    electedCount Finset.univ (algo2 n m d).decision ⟨mem', Function.update cfg.proc p s'⟩ =
      electedCount Finset.univ (algo2 n m d).decision cfg := by
  unfold electedCount electedSet
  congr 1; ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, algo2_decision_eq_leader]
  by_cases hqp : q = p
  · subst hqp; simp [Function.update, h1, h2]
  · simp [Function.update, hqp]

/-- Helper: promoting a non-leader process `p` to `.leader` increases `electedCount` by `1`. -/
private theorem algo2_electedCount_update_leader {n m d : ℕ}
    (cfg : SysCfg n m (Algo2State m) ℕ) (p : Fin n) (s' : Algo2State m)
    (h1 : (cfg.proc p).phase ≠ .leader) (h2 : s'.phase = .leader) (mem' : Fin m → ℕ) :
    electedCount Finset.univ (algo2 n m d).decision ⟨mem', Function.update cfg.proc p s'⟩ =
      electedCount Finset.univ (algo2 n m d).decision cfg + 1 := by
  unfold electedCount electedSet
  have hset : Finset.univ.filter (fun q : Fin n =>
        (algo2 n m d).decision (Function.update cfg.proc p s' q) = some .leader) =
      insert p (Finset.univ.filter (fun q : Fin n =>
        (algo2 n m d).decision (cfg.proc q) = some .leader)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      algo2_decision_eq_leader]
    by_cases hqp : q = p
    · subst hqp; simp [Function.update, h2]
    · simp [Function.update, hqp]
  have hnotmem : p ∉ Finset.univ.filter (fun q : Fin n =>
      (algo2 n m d).decision (cfg.proc q) = some .leader) := by
    simp [algo2_decision_eq_leader, h1]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- Helper: incrementing one entry `f x` by `1` increases `∑ i, f i` by `1`. -/
private theorem sum_update_add_one {m : ℕ} (f : Fin m → ℕ) (x : Fin m) :
    ∑ i : Fin m, Function.update f x (f x + 1) i = (∑ i : Fin m, f i) + 1 := by
  have h1 := (Finset.add_sum_erase Finset.univ (Function.update f x (f x + 1)) (Finset.mem_univ x)).symm
  have h2 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ x)).symm
  have hcongr : ∑ i ∈ Finset.univ.erase x, Function.update f x (f x + 1) i =
      ∑ i ∈ Finset.univ.erase x, f i :=
    Finset.sum_congr rfl (fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _)
  rw [h1, h2, Function.update_self, hcongr]; omega

/-- Factored invariant preservation for Algorithm 2 transitions that update only `cfg.proc p`
without changing `cfg.mem`, `(cfg.proc p).won`, or `.leader` status. -/
private theorem algo2Inv_update_local {n m d : ℕ} {perms : MemPerms n m}
    {cfg : SysCfg n m (Algo2State m) ℕ} (hinv : Algo2Inv d perms cfg)
    (p : Fin n) (s' : Algo2State m)
    (hwon : s'.won = (cfg.proc p).won)
    (hnotL_old : (cfg.proc p).phase ≠ .leader)
    (hnotL_new : s'.phase ≠ .leader)
    (hscan_j : ∀ j, s'.phase = .scan j → j ≤ m)
    (hscan_v : ∀ j, s'.phase = .scan j →
      (∀ i : Fin m, i.val < j → s'.myview i ≤ cfg.mem (perms p i)) ∧
      s'.seenSum = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j), s'.myview i)
    (hcas_v : ∀ x, s'.phase = .casPhase1 x ∨ s'.phase = .casPhase2 x →
      (∀ i : Fin m, s'.myview i ≤ cfg.mem (perms p i)) ∧
      s'.seenSum = ∑ i : Fin m, s'.myview i ∧ s'.myview x < posBezoutU m n d)
    (hcas1 : ∀ x, s'.phase = .casPhase1 x →
      s'.won < posBezoutV m n d ∧ s'.seenSum < posBezoutV m n d * n)
    (hcas2 : ∀ x, s'.phase = .casPhase2 x → ∀ q, (cfg.proc q).won = posBezoutV m n d)
    (hnl : s'.phase = .notLeader → ∑ x : Fin m, cfg.mem x = posBezoutU m n d * m) :
    Algo2Inv d perms ⟨cfg.mem, Function.update cfg.proc p s'⟩ := by
  have hwon_q : ∀ q, (Function.update cfg.proc p s' q).won = (cfg.proc q).won := by
    intro q
    by_cases hqp : q = p
    · subst hqp; simp [Function.update, hwon]
    · simp [Function.update, hqp]
  have hwon_eq : ∑ q : Fin n, (Function.update cfg.proc p s' q).won =
      ∑ q : Fin n, (cfg.proc q).won := Finset.sum_congr rfl (fun q _ => hwon_q q)
  have hL_eq := algo2_electedCount_update_nonleader (d := d) cfg p s' hnotL_old hnotL_new cfg.mem
  refine
    { mem_le := hinv.mem_le
      won_le := fun q => by rw [hwon_q q]; exact hinv.won_le q
      conserve := by rw [hwon_eq, hL_eq]; exact hinv.conserve
      scan_j_le := fun q k hk => by
        by_cases hqp : q = p
        · subst hqp; exact hscan_j k (by simpa [Function.update] using hk)
        · exact hinv.scan_j_le q k (by simpa [Function.update, hqp] using hk)
      scan_view := fun q k hk => by
        by_cases hqp : q = p
        · subst hqp; simpa [Function.update] using hscan_v k (by simpa [Function.update] using hk)
        · simpa [Function.update, hqp] using hinv.scan_view q k (by simpa [Function.update, hqp] using hk)
      cas_view := fun q x hq => by
        by_cases hqp : q = p
        · subst hqp; simpa [Function.update] using hcas_v x (by simpa [Function.update] using hq)
        · simpa [Function.update, hqp] using hinv.cas_view q x (by simpa [Function.update, hqp] using hq)
      cas1_guard := fun q x hq => by
        by_cases hqp : q = p
        · subst hqp; simpa [Function.update] using hcas1 x (by simpa [Function.update] using hq)
        · simpa [Function.update, hqp] using hinv.cas1_guard q x (by simpa [Function.update, hqp] using hq)
      phase_barrier := ⟨fun q hq r => by
          have hq' : q ≠ p := fun h => by subst h; exact hnotL_new (by simpa [Function.update] using hq)
          rw [hwon_q r]
          exact hinv.phase_barrier.1 q (by simpa [Function.update, hq'] using hq) r,
        fun q x hq r => by
          rw [hwon_q r]
          by_cases hqp : q = p
          · subst hqp; exact hcas2 x (by simpa [Function.update] using hq) r
          · exact hinv.phase_barrier.2 q x (by simpa [Function.update, hqp] using hq) r⟩
      notLeader_full := fun q hq => by
        by_cases hqp : q = p
        · subst hqp; exact hnl (by simpa [Function.update] using hq)
        · exact hinv.notLeader_full q (by simpa [Function.update, hqp] using hq) }

/-- Definitional step accessor for Algorithm 2 (avoids unfolding `algo2` inside `execAnon`). -/
private theorem algo2_step_eq (n m d : ℕ) :
    (algo2 n m d).step = algo2Step n m (posBezoutU m n d) (posBezoutV m n d) := rfl

/-- Helper: constant sum over `Fin k`. -/
private theorem sum_const_fin (k c : ℕ) : (∑ _i : Fin k, c) = c * k := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Every atomic step of Algorithm 2 preserves `Algo2Inv`. -/
theorem algo2Inv_step {n m d : ℕ} (perms : MemPerms n m)
    {cfg : SysCfg n m (Algo2State m) ℕ} (hinv : Algo2Inv d perms cfg) (p : Fin n) :
    Algo2Inv d perms (stepAnonCfg (algo2 n m d) perms cfg p) := by
  rw [stepAnonCfg_eq]
  simp only [algo2_step_eq]
  cases hph : (cfg.proc p).phase with
  | leader => simpa [algo2Step, hph] using hinv
  | notLeader => simpa [algo2Step, hph] using hinv
  | scan j =>
      simp only [algo2Step, hph]
      have hjle := hinv.scan_j_le p j hph
      have ⟨hview_le, hview_sum⟩ := hinv.scan_view p j hph
      by_cases hj : j < m
      · simp only [hj, dite_true, applyRMW, Function.update_eq_self]
        refine algo2Inv_update_local hinv p _ rfl (fun h => by rw [hph] at h; cases h)
          (fun h => by cases h) (fun _ hk => by cases hk; omega) ?_
          (fun _ h => by rcases h with h | h <;> cases h) (fun _ h => by cases h)
          (fun _ h => by cases h) (fun h => by cases h)
        intro k hk
        cases hk
        refine ⟨fun i hi => ?_, ?_⟩
        · dsimp only
          by_cases hij : i = ⟨j, hj⟩
          · subst hij; simp [Function.update]
          · have hne : i.val ≠ j := fun h => hij (Fin.ext h)
            rw [Function.update_of_ne hij]
            exact hview_le i (by omega)
        · have hfilt : Finset.univ.filter (fun i : Fin m => i.val < j + 1) =
              insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin m => i.val < j)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hlt
              by_cases heq : i.val = j
              · exact Or.inl (Fin.ext heq)
              · exact Or.inr (by omega)
            · rintro (rfl | hlt)
              · simp
              · omega
          have hnotm : (⟨j, hj⟩ : Fin m) ∉
              Finset.univ.filter (fun i : Fin m => i.val < j) := by simp
          dsimp only
          rw [hfilt, Finset.sum_insert hnotm, Function.update_self]
          have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j),
                Function.update (cfg.proc p).myview ⟨j, hj⟩ (cfg.mem (perms p ⟨j, hj⟩)) i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j), (cfg.proc p).myview i :=
            Finset.sum_congr rfl (fun i hi => by
              have hlt : i.val < j := (Finset.mem_filter.mp hi).2
              exact Function.update_of_ne (fun h => by
                have hv := congrArg Fin.val h; dsimp only at hv; omega) _ _)
          rw [hcongr, hview_sum, add_comm]
      · simp only [hj, dite_false]
        have hjm : j = m := by omega
        have hall_view_le : ∀ i : Fin m, (cfg.proc p).myview i ≤ cfg.mem (perms p i) :=
          fun i => hview_le i (by have := i.isLt; omega)
        have hall_sum : (cfg.proc p).seenSum = ∑ i : Fin m, (cfg.proc p).myview i := by
          rw [hview_sum]; congr 1; ext i; simp [hjm]
        cases hfind : firstLtU m (posBezoutU m n d) (cfg.proc p).myview with
        | none =>
            have hall_ge_u := fun i => firstLtUAux_none_ge m (posBezoutU m n d)
              (cfg.proc p).myview 0 (Nat.zero_le m) hfind i (Nat.zero_le _)
            have hmem_full : ∑ x : Fin m, cfg.mem x = posBezoutU m n d * m := by
              have hge : posBezoutU m n d * m ≤ ∑ x : Fin m, cfg.mem x := by
                calc posBezoutU m n d * m = ∑ _i : Fin m, posBezoutU m n d := (sum_const_fin m _).symm
                  _ ≤ ∑ i : Fin m, (cfg.proc p).myview i := Finset.sum_le_sum (fun i _ => hall_ge_u i)
                  _ ≤ ∑ i : Fin m, cfg.mem (perms p i) := Finset.sum_le_sum (fun i _ => hall_view_le i)
                  _ = ∑ x : Fin m, cfg.mem x := Equiv.sum_comp (perms p) cfg.mem
              have hle : ∑ x : Fin m, cfg.mem x ≤ posBezoutU m n d * m :=
                (Finset.sum_le_sum (fun x _ => hinv.mem_le x)).trans_eq (sum_const_fin m _)
              omega
            refine algo2Inv_update_local hinv p _ rfl (fun h => by rw [hph] at h; cases h)
              (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
              (fun _ h => by rcases h with h | h <;> cases h)
              (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => hmem_full)
        | some x =>
            have hx_lt := firstLtUAux_some_lt m (posBezoutU m n d) (cfg.proc p).myview 0
              (Nat.zero_le m) hfind
            by_cases hwon : (cfg.proc p).won < posBezoutV m n d
            · simp only [hwon, ite_true]
              have hsum_lt : (cfg.proc p).seenSum < posBezoutV m n d * n := by
                by_contra hge
                have := algo2_phase_barrier_of_seenSum hinv hall_view_le
                  (by rw [← hall_sum]; omega) p
                omega
              refine algo2Inv_update_local hinv p _ rfl (fun h => by rw [hph] at h; cases h)
                (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
                (fun y h => by rcases h with h | h <;> cases h; exact ⟨hall_view_le, hall_sum, hx_lt⟩)
                (fun _ _ => ⟨hwon, hsum_lt⟩) (fun _ h => by cases h) (fun h => by cases h)
            · simp only [hwon, ite_false]
              by_cases hge : posBezoutV m n d * n ≤ (cfg.proc p).seenSum
              · simp only [hge, ite_true]
                have hall_v := algo2_phase_barrier_of_seenSum hinv hall_view_le
                  (by rw [← hall_sum]; exact hge)
                refine algo2Inv_update_local hinv p _ rfl (fun h => by rw [hph] at h; cases h)
                  (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
                  (fun y h => by rcases h with h | h <;> cases h; exact ⟨hall_view_le, hall_sum, hx_lt⟩)
                  (fun _ h => by cases h) (fun _ _ => hall_v) (fun h => by cases h)
              · simp only [hge, ite_false]
                refine algo2Inv_update_local hinv p _ rfl (fun h => by rw [hph] at h; cases h)
                  (fun h => by cases h) (fun _ h => by cases h; omega)
                  (fun _ h => by cases h; exact ⟨fun _ hi => by omega, by simp⟩)
                  (fun _ h => by rcases h with h | h <;> cases h)
                  (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
  | casPhase1 x =>
      have ⟨hwon_lt, hsum_lt⟩ := hinv.cas1_guard p x hph
      have ⟨_, _, hx_lt⟩ := hinv.cas_view p x (Or.inl hph)
      have hnot_ge : ¬ posBezoutV m n d * n ≤ (cfg.proc p).seenSum := by omega
      simp only [algo2Step, hph, applyRMW]
      set phys : Fin m := perms p x
      by_cases hcas : cfg.mem phys = (cfg.proc p).myview x
      · simp only [hcas, ite_true, hnot_ge, ite_false]
        let mem' := Function.update cfg.mem phys ((cfg.proc p).myview x + 1)
        let s' : Algo2State m := { cfg.proc p with won := (cfg.proc p).won + 1, phase := .scan 0, seenSum := 0 }
        have hmem_ge : ∀ y : Fin m, cfg.mem y ≤ mem' y := fun y => by
          by_cases hyp : y = phys
          · subst hyp; simp [mem', hcas]
          · simp [mem', hyp]
        have hmem_sum : ∑ y : Fin m, mem' y = (∑ y : Fin m, cfg.mem y) + 1 := by
          have hEq : mem' = Function.update cfg.mem phys (cfg.mem phys + 1) := by simp [mem', hcas]
          rw [hEq]; exact sum_update_add_one cfg.mem phys
        have hwon_sum : ∑ q : Fin n, (Function.update cfg.proc p s' q).won =
            (∑ q : Fin n, (cfg.proc q).won) + 1 := by
          have h1 : ∑ q : Fin n, (Function.update cfg.proc p s' q).won =
              ∑ q : Fin n, Function.update (fun r => (cfg.proc r).won) p ((cfg.proc p).won + 1) q :=
            Finset.sum_congr rfl (fun q _ => by by_cases hqp : q = p <;> simp [Function.update, hqp, s'])
          rw [h1]; exact sum_update_add_one (fun r => (cfg.proc r).won) p
        have hL_eq := algo2_electedCount_update_nonleader (d := d) cfg p s'
          (fun h => by rw [hph] at h; cases h) (by simp [s']) mem'
        have hno_lead : ∀ q, (cfg.proc q).phase ≠ .leader := fun q hq => by
          have := hinv.phase_barrier.1 q hq p; omega
        have hno_cas2 : ∀ q y, (cfg.proc q).phase ≠ .casPhase2 y := fun q y hq => by
          have := hinv.phase_barrier.2 q y hq p; omega
        refine
          { mem_le := fun y => by
              by_cases hyp : y = phys
              · subst hyp; simp only [Function.update_self]; omega
              · simpa [mem', Function.update, hyp] using hinv.mem_le y
            won_le := fun q => by
              by_cases hqp : q = p
              · subst hqp; simp only [Function.update_self]; omega
              · simpa [Function.update, hqp] using hinv.won_le q
            conserve := by
              change ∑ y : Fin m, mem' y = _
              rw [hmem_sum, hwon_sum, hL_eq, hinv.conserve]; omega
            scan_j_le := fun q k hk => by
              by_cases hqp : q = p
              · subst hqp; simp only [Function.update_self, Algo2Phase.scan.injEq] at hk; omega
              · exact hinv.scan_j_le q k (by simpa [Function.update, hqp] using hk)
            scan_view := fun q k hk => by
              by_cases hqp : q = p
              · subst hqp
                simp only [Function.update_self, Algo2Phase.scan.injEq] at hk
                subst hk; simp [Function.update]
              · obtain ⟨h1, h2⟩ := hinv.scan_view q k (by simpa [Function.update, hqp] using hk)
                exact ⟨fun i hi => by
                    simpa [mem', Function.update, hqp] using le_trans (h1 i hi) (hmem_ge _),
                  by simpa [Function.update, hqp] using h2⟩
            cas_view := fun q y hq => by
              by_cases hqp : q = p
              · subst hqp; rcases hq with h | h <;> simp [Function.update] at h
              · obtain ⟨h1, h2, h3⟩ := hinv.cas_view q y (by simpa [Function.update, hqp] using hq)
                exact ⟨fun i => by
                    simpa [mem', Function.update, hqp] using le_trans (h1 i) (hmem_ge _),
                  by simpa [Function.update, hqp] using h2, by simpa [Function.update, hqp] using h3⟩
            cas1_guard := fun q y hq => by
              by_cases hqp : q = p
              · subst hqp; simp [Function.update] at hq
              · simpa [Function.update, hqp] using hinv.cas1_guard q y (by simpa [Function.update, hqp] using hq)
            phase_barrier := ⟨fun q hq _ => by
                have hqp : q ≠ p := fun h => by subst h; simp [Function.update] at hq
                exact False.elim (hno_lead q (by simpa [Function.update, hqp] using hq)),
              fun q y hq _ => by
                have hqp : q ≠ p := fun h => by subst h; simp [Function.update] at hq
                exact False.elim (hno_cas2 q y (by simpa [Function.update, hqp] using hq))⟩
            notLeader_full := fun q hq => by
              have hqp : q ≠ p := fun h => by subst h; simp [Function.update] at hq
              have hfull := hinv.notLeader_full q (by simpa [Function.update, hqp] using hq)
              exfalso
              have hlt_sum := Finset.sum_lt_sum (fun y _ => hinv.mem_le y) ⟨phys, Finset.mem_univ _, by omega⟩
              rw [sum_const_fin] at hlt_sum; omega }
      · simp only [hcas, ite_false, hnot_ge, Function.update_eq_self]
        refine algo2Inv_update_local hinv p _ rfl (fun h => by rw [hph] at h; cases h)
          (fun h => by cases h) (fun _ h => by cases h; omega)
          (fun _ h => by cases h; exact ⟨fun _ hi => by omega, by simp⟩)
          (fun _ h => by rcases h with h | h <;> cases h)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
  | casPhase2 x =>
      have ⟨_, _, hx_lt⟩ := hinv.cas_view p x (Or.inr hph)
      have hall_v : ∀ q, (cfg.proc q).won = posBezoutV m n d := hinv.phase_barrier.2 p x hph
      simp only [algo2Step, hph, applyRMW]
      set phys : Fin m := perms p x
      by_cases hcas : cfg.mem phys = (cfg.proc p).myview x
      · simp only [hcas, ite_true]
        let mem' := Function.update cfg.mem phys ((cfg.proc p).myview x + 1)
        let s' : Algo2State m := { cfg.proc p with phase := .leader }
        have hmem_ge : ∀ y : Fin m, cfg.mem y ≤ mem' y := fun y => by
          by_cases hyp : y = phys
          · subst hyp; simp [mem', hcas]
          · simp [mem', hyp]
        have hmem_sum : ∑ y : Fin m, mem' y = (∑ y : Fin m, cfg.mem y) + 1 := by
          have hEq : mem' = Function.update cfg.mem phys (cfg.mem phys + 1) := by simp [mem', hcas]
          rw [hEq]; exact sum_update_add_one cfg.mem phys
        have hwon_eq : ∑ q : Fin n, (Function.update cfg.proc p s' q).won =
            ∑ q : Fin n, (cfg.proc q).won :=
          Finset.sum_congr rfl (fun q _ => by by_cases hqp : q = p <;> simp [Function.update, hqp, s'])
        have hL_eq := algo2_electedCount_update_leader (d := d) cfg p s'
          (fun h => by rw [hph] at h; cases h) (by simp [s']) mem'
        refine
          { mem_le := fun y => by
              by_cases hyp : y = phys
              · subst hyp; simp only [Function.update_self]; omega
              · simpa [mem', Function.update, hyp] using hinv.mem_le y
            won_le := fun q => by
              by_cases hqp : q = p <;> simpa [Function.update, hqp, s'] using hinv.won_le q
            conserve := by
              change ∑ y : Fin m, mem' y = _
              rw [hmem_sum, hwon_eq, hL_eq, hinv.conserve]; omega
            scan_j_le := fun q k hk => by
              by_cases hqp : q = p
              · subst hqp; simp [Function.update] at hk
              · exact hinv.scan_j_le q k (by simpa [Function.update, hqp] using hk)
            scan_view := fun q k hk => by
              by_cases hqp : q = p
              · subst hqp; simp [Function.update] at hk
              · obtain ⟨h1, h2⟩ := hinv.scan_view q k (by simpa [Function.update, hqp] using hk)
                exact ⟨fun i hi => by
                    simpa [mem', Function.update, hqp] using le_trans (h1 i hi) (hmem_ge _),
                  by simpa [Function.update, hqp] using h2⟩
            cas_view := fun q y hq => by
              by_cases hqp : q = p
              · subst hqp; rcases hq with h | h <;> simp [Function.update] at h
              · obtain ⟨h1, h2, h3⟩ := hinv.cas_view q y (by simpa [Function.update, hqp] using hq)
                exact ⟨fun i => by
                    simpa [mem', Function.update, hqp] using le_trans (h1 i) (hmem_ge _),
                  by simpa [Function.update, hqp] using h2, by simpa [Function.update, hqp] using h3⟩
            cas1_guard := fun q y hq => by
              by_cases hqp : q = p
              · subst hqp; simp [Function.update] at hq
              · simpa [Function.update, hqp] using hinv.cas1_guard q y (by simpa [Function.update, hqp] using hq)
            phase_barrier := ⟨fun _ _ r => by
                by_cases hrp : r = p <;> simpa [Function.update, hrp, s'] using hall_v r,
              fun _ _ _ r => by
                by_cases hrp : r = p <;> simpa [Function.update, hrp, s'] using hall_v r⟩
            notLeader_full := fun q hq => by
              have hqp : q ≠ p := fun h => by subst h; simp [Function.update] at hq
              have hfull := hinv.notLeader_full q (by simpa [Function.update, hqp] using hq)
              exfalso
              have hlt_sum := Finset.sum_lt_sum (fun y _ => hinv.mem_le y) ⟨phys, Finset.mem_univ _, by omega⟩
              rw [sum_const_fin] at hlt_sum; omega }
      · simp only [hcas, ite_false, Function.update_eq_self]
        refine algo2Inv_update_local hinv p _ rfl (fun h => by rw [hph] at h; cases h)
          (fun h => by cases h) (fun _ h => by cases h; omega)
          (fun _ h => by cases h; exact ⟨fun _ hi => by omega, by simp⟩)
          (fun _ h => by rcases h with h | h <;> cases h)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)

/-- `Algo2Inv` holds at every step `t` of any asynchronous execution of Algorithm 2. -/
theorem algo2Inv_exec {n m d : ℕ} (perms : MemPerms n m) (sched : ℕ → Fin n) (t : ℕ) :
    Algo2Inv d perms (execAnon (algo2 n m d) perms sched t) := by
  induction t with
  | zero => exact algo2Inv_init perms
  | succ t ih => exact algo2Inv_step perms ih (sched t)

/-- Exact leader count at termination of Algorithm 2: for `0 < m`, `0 < n`, `1 ≤ d ≤ n`, and
`gcd(m, n) ∣ d`, any terminated configuration has `electedCount = d`. -/
theorem algo2_electedCount_eq_d {n m d : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : 1 ≤ d)
    (hdn : d ≤ n) (hdvd : Nat.gcd m n ∣ d) {perms : MemPerms n m}
    {cfg : SysCfg n m (Algo2State m) ℕ} (hinv : Algo2Inv d perms cfg)
    (hterm : TerminatedOn Finset.univ (algo2 n m d).decision cfg) :
    electedCount Finset.univ (algo2 n m d).decision cfg = d := by
  obtain ⟨_, _, _, hbez⟩ := irt22_theorem4_positive_bezout hm hn hd hdvd
  have hmem_ub : ∑ x : Fin m, cfg.mem x ≤ posBezoutU m n d * m :=
    (Finset.sum_le_sum (fun x _ => hinv.mem_le x)).trans_eq (sum_const_fin m _)
  have hL_le_d : electedCount Finset.univ (algo2 n m d).decision cfg ≤ d := by
    by_cases hL0 : electedCount Finset.univ (algo2 n m d).decision cfg = 0
    · omega
    · obtain ⟨pL, hpL⟩ := Finset.card_pos.mp
        (by omega : 0 < electedCount Finset.univ (algo2 n m d).decision cfg)
      have hph := (algo2_decision_eq_leader n m d _).mp (Finset.mem_filter.mp hpL).2
      have hall_v : ∑ q : Fin n, (cfg.proc q).won = posBezoutV m n d * n :=
        (Finset.sum_congr rfl (fun q _ => hinv.phase_barrier.1 pL hph q)).trans (sum_const_fin n _)
      have hcon := hinv.conserve; rw [hall_v] at hcon; omega
  by_cases hnotL : ∃ p : Fin n, (cfg.proc p).phase = .notLeader
  · obtain ⟨pNL, hpNL⟩ := hnotL
    have hcon := hinv.conserve
    rw [hinv.notLeader_full pNL hpNL, hbez] at hcon
    have hwon_le : ∑ q : Fin n, (cfg.proc q).won ≤ posBezoutV m n d * n :=
      (Finset.sum_le_sum (fun q _ => hinv.won_le q)).trans_eq (sum_const_fin n _)
    obtain ⟨pL, hpL⟩ := Finset.card_pos.mp
      (by omega : 0 < electedCount Finset.univ (algo2 n m d).decision cfg)
    have hph := (algo2_decision_eq_leader n m d _).mp (Finset.mem_filter.mp hpL).2
    have hall_v : ∑ q : Fin n, (cfg.proc q).won = posBezoutV m n d * n :=
      (Finset.sum_congr rfl (fun q _ => hinv.phase_barrier.1 pL hph q)).trans (sum_const_fin n _)
    rw [hall_v] at hcon; omega
  · push Not at hnotL
    have hall_lead : electedSet Finset.univ (algo2 n m d).decision cfg = Finset.univ := by
      ext p
      simp only [electedSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        algo2_decision_eq_leader]
      rcases (algo2_decision_isSome n m d _).mp (hterm p (Finset.mem_univ p)) with h1 | h2
      · exact h1
      · exact False.elim (hnotL p h2)
    have hL_eq_n : electedCount Finset.univ (algo2 n m d).decision cfg = n := by
      unfold electedCount; rw [hall_lead, Finset.card_univ, Fintype.card_fin]
    omega

/-- Helper: under frozen memory `mem_t = mem_T` (`∀ t ≥ T`), stepping a process `p` from
`.scan 0` through `m` fair steps completes an exact snapshot `myview = mem_T ∘ perms p`. -/
private theorem algo2_frozen_full_scan {n m d : ℕ} (perms : MemPerms n m)
    {sched : ℕ → Fin n} (hfair : IsFairSchedule (Finset.univ : Finset (Fin n)) sched)
    {T : ℕ} (hmem : ∀ t ≥ T,
      (execAnon (algo2 n m d) perms sched t).mem = (execAnon (algo2 n m d) perms sched T).mem)
    (p : Fin n) :
    ∀ (k : ℕ), k ≤ m → ∀ t₀ ≥ T,
      ((execAnon (algo2 n m d) perms sched t₀).proc p).phase = .scan 0 →
      ∃ t ≥ t₀,
        ((execAnon (algo2 n m d) perms sched t).proc p).phase = .scan k ∧
        (∀ i : Fin m, i.val < k →
          ((execAnon (algo2 n m d) perms sched t).proc p).myview i =
            (execAnon (algo2 n m d) perms sched T).mem (perms p i)) := by
  intro k hk t₀ ht₀ hph0
  induction k with
  | zero => exact ⟨t₀, le_refl _, hph0, fun _ hi => by omega⟩
  | succ k ih =>
      obtain ⟨t₁, ht₁, hph₁, hview₁⟩ := ih (by omega)
      obtain ⟨t₂, ht₂, hst₂, hun₂⟩ := exists_next_step_of_fair hfair (Finset.mem_univ p) t₁
      have hpeq := execAnon_proc_eq_of_unscheduled (algo2 n m d) perms sched p ht₂ hun₂
      have hm₂ := hmem t₂ (by omega)
      have hstep : execAnon (algo2 n m d) perms sched (t₂ + 1) =
          stepAnonCfg (algo2 n m d) perms (execAnon (algo2 n m d) perms sched t₂) p := by
        rw [execAnon_succ, hst₂]
      refine ⟨t₂ + 1, by omega, ?_, ?_⟩
      · rw [hstep, stepAnonCfg_eq, hpeq]
        simp only [algo2_step_eq, algo2Step, hph₁, show k < m by omega, dite_true, applyRMW,
          Function.update_self]
      · intro i hi
        rw [hstep, stepAnonCfg_eq, hpeq]
        simp only [algo2_step_eq, algo2Step, hph₁, show k < m by omega, dite_true, applyRMW,
          Function.update_self]
        by_cases hik : i = ⟨k, by omega⟩
        · rw [hik, Function.update_self, hm₂]
        · have hne : i.val ≠ k := fun h => hik (Fin.ext h)
          rw [Function.update_of_ne hik]
          exact hview₁ i (by omega)

/-- **Fair-Schedule Termination of Algorithm 2:** For `0 < m`, `0 < n`, `1 ≤ d ≤ n`, and
`gcd(m, n) ∣ d`, every fair full-participation execution of Algorithm 2 terminates in finitely
many steps. -/
theorem algo2_fair_terminates {n m d : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : 1 ≤ d)
    (hdn : d ≤ n) (hdvd : Nat.gcd m n ∣ d) (perms : MemPerms n m) (sched : ℕ → Fin n)
    (hfair : IsFairSchedule (Finset.univ : Finset (Fin n)) sched) :
    ∃ T : ℕ, TerminatedOn Finset.univ (algo2 n m d).decision
      (execAnon (algo2 n m d) perms sched T) := by
  classical
  obtain ⟨_, _, _, hbez⟩ := irt22_theorem4_positive_bezout hm hn hd hdvd
  have hmem_mono : ∀ t x,
      (execAnon (algo2 n m d) perms sched t).mem x ≤
        (execAnon (algo2 n m d) perms sched (t + 1)).mem x := by
    intro t x
    rw [execAnon_succ, stepAnonCfg_eq]
    set p := sched t
    set cfg := execAnon (algo2 n m d) perms sched t
    cases hph : (cfg.proc p).phase with
    | leader => simp [algo2_step_eq, algo2Step, hph]
    | notLeader => simp [algo2_step_eq, algo2Step, hph]
    | scan j =>
        simp only [algo2_step_eq, algo2Step, hph]
        by_cases hj : j < m
        · simp [hj, applyRMW, Function.update_eq_self]
        · simp only [hj, dite_false]
          cases firstLtU m (posBezoutU m n d) (cfg.proc p).myview with
          | none => exact le_refl _
          | some _ => split_ifs <;> exact le_refl _
    | casPhase1 y =>
        simp only [algo2_step_eq, algo2Step, hph, applyRMW]
        by_cases hcas : cfg.mem (perms p y) = (cfg.proc p).myview y
        · simp only [hcas, ite_true]
          by_cases hxy : x = perms p y
          · subst hxy; simp [Function.update, hcas]
          · simp [Function.update, hxy]
        · simp [hcas, Function.update_eq_self]
    | casPhase2 y =>
        simp only [algo2_step_eq, algo2Step, hph, applyRMW]
        by_cases hcas : cfg.mem (perms p y) = (cfg.proc p).myview y
        · simp only [hcas, ite_true]
          by_cases hxy : x = perms p y
          · subst hxy; simp [Function.update, hcas]
          · simp [Function.update, hxy]
        · simp [hcas, Function.update_eq_self]
  have hsum_le : ∀ t, ∑ x : Fin m, (execAnon (algo2 n m d) perms sched t).mem x ≤
      posBezoutU m n d * m := fun t =>
    (Finset.sum_le_sum (fun x _ => (algo2Inv_exec (d := d) perms sched t).mem_le x)).trans_eq
      (sum_const_fin m _)
  obtain ⟨T, hstab⟩ := exists_stabilize_of_monotone_le (posBezoutU m n d * m)
    (fun t => ∑ x : Fin m, (execAnon (algo2 n m d) perms sched t).mem x)
    (fun t => Finset.sum_le_sum (fun x _ => hmem_mono t x)) hsum_le
  have hmem_frozen : ∀ t ≥ T,
      (execAnon (algo2 n m d) perms sched t).mem = (execAnon (algo2 n m d) perms sched T).mem := by
    intro t ht
    induction t with
    | zero =>
        have h0 : T = 0 := by omega
        subst h0; rfl
    | succ t ih =>
        by_cases hEq : T = t + 1
        · subst hEq; rfl
        · rw [← ih (by omega)]
          have hse : ∑ x : Fin m, (execAnon (algo2 n m d) perms sched (t + 1)).mem x =
              ∑ x : Fin m, (execAnon (algo2 n m d) perms sched t).mem x := by
            rw [hstab (t + 1) (by omega), hstab t (by omega)]
          funext x
          by_contra hne
          have hlt : (execAnon (algo2 n m d) perms sched t).mem x <
              (execAnon (algo2 n m d) perms sched (t + 1)).mem x := by
            have := hmem_mono t x; omega
          have := Finset.sum_lt_sum (fun y _ => hmem_mono t y) ⟨x, Finset.mem_univ x, hlt⟩
          omega
  have hreach_fresh_scan : ∀ (p : Fin n) (t₀ : ℕ), T ≤ t₀ →
      ∃ t ≥ t₀,
        ((algo2 n m d).decision ((execAnon (algo2 n m d) perms sched t).proc p)).isSome ∨
        ((execAnon (algo2 n m d) perms sched t).proc p).phase = .scan 0 := by
    intro p t₀ ht₀
    have hinv₀ := algo2Inv_exec (d := d) perms sched t₀
    cases hph : ((execAnon (algo2 n m d) perms sched t₀).proc p).phase with
    | leader => exact ⟨t₀, le_refl _, Or.inl ((algo2_decision_isSome n m d _).mpr (Or.inl hph))⟩
    | notLeader => exact ⟨t₀, le_refl _, Or.inl ((algo2_decision_isSome n m d _).mpr (Or.inr hph))⟩
    | casPhase1 x =>
        have hguard := hinv₀.cas1_guard p x hph
        obtain ⟨t₁, ht₁, hst₁, hun₁⟩ := exists_next_step_of_fair hfair (Finset.mem_univ p) t₀
        have hpeq := execAnon_proc_eq_of_unscheduled (algo2 n m d) perms sched p ht₁ hun₁
        refine ⟨t₁ + 1, by omega, Or.inr ?_⟩
        rw [execAnon_succ, hst₁, stepAnonCfg_eq, hpeq]
        have hng : ¬ posBezoutV m n d * n ≤
            ((execAnon (algo2 n m d) perms sched t₀).proc p).seenSum := by omega
        simp only [algo2_step_eq, algo2Step, hph, applyRMW, hng, ite_false]
        split_ifs <;> simp
    | casPhase2 x =>
        obtain ⟨t₁, ht₁, hst₁, hun₁⟩ := exists_next_step_of_fair hfair (Finset.mem_univ p) t₀
        have hpeq := execAnon_proc_eq_of_unscheduled (algo2 n m d) perms sched p ht₁ hun₁
        refine ⟨t₁ + 1, by omega, ?_⟩
        rw [execAnon_succ, hst₁, stepAnonCfg_eq, hpeq]
        simp only [algo2_step_eq, algo2Step, hph, applyRMW]
        by_cases hcas : (execAnon (algo2 n m d) perms sched t₁).mem (perms p x) =
            ((execAnon (algo2 n m d) perms sched t₀).proc p).myview x
        · left; rw [algo2_decision_isSome]; left; simp [hcas, Function.update]
        · right; simp [hcas, Function.update]
    | scan j =>
        have hjle := hinv₀.scan_j_le p j hph
        have hto_m : ∀ (rem j' : ℕ), j' + rem = m → ∀ t_cur ≥ t₀,
            ((execAnon (algo2 n m d) perms sched t_cur).proc p).phase = .scan j' →
            ∃ t ≥ t_cur, ((execAnon (algo2 n m d) perms sched t).proc p).phase = .scan m := by
          intro rem
          induction rem with
          | zero =>
              intro j' hEq t_cur _ hpc
              exact ⟨t_cur, le_refl _, by rwa [show j' = m by omega] at hpc⟩
          | succ rem ih =>
              intro j' hEq t_cur ht_cur hpc
              obtain ⟨t₁, ht₁, hst₁, hun₁⟩ := exists_next_step_of_fair hfair (Finset.mem_univ p) t_cur
              have hpeq := execAnon_proc_eq_of_unscheduled (algo2 n m d) perms sched p ht₁ hun₁
              have hnext : ((execAnon (algo2 n m d) perms sched (t₁ + 1)).proc p).phase =
                  .scan (j' + 1) := by
                rw [execAnon_succ, hst₁, stepAnonCfg_eq, hpeq]
                simp only [algo2_step_eq, algo2Step, hpc, show j' < m by omega, dite_true, applyRMW,
                  Function.update_self]
              obtain ⟨te, hte, hpe⟩ := ih (j' + 1) (by omega) (t₁ + 1) (by omega) hnext
              exact ⟨te, by omega, hpe⟩
        obtain ⟨tm, htm, hphm⟩ := hto_m (m - j) j (by omega) t₀ (le_refl _) hph
        obtain ⟨t₁, ht₁, hst₁, hun₁⟩ := exists_next_step_of_fair hfair (Finset.mem_univ p) tm
        have hpeq := execAnon_proc_eq_of_unscheduled (algo2 n m d) perms sched p ht₁ hun₁
        cases hfind : firstLtU m (posBezoutU m n d) ((execAnon (algo2 n m d) perms sched tm).proc p).myview with
        | none =>
            refine ⟨t₁ + 1, by omega, Or.inl ?_⟩
            rw [algo2_decision_isSome, execAnon_succ, hst₁, stepAnonCfg_eq, hpeq]
            right
            simp only [algo2_step_eq, algo2Step, hphm, lt_irrefl, dite_false, hfind,
              Function.update_self]
        | some x =>
            by_cases hwon : ((execAnon (algo2 n m d) perms sched tm).proc p).won < posBezoutV m n d
            · have hph1 : ((execAnon (algo2 n m d) perms sched (t₁ + 1)).proc p).phase =
                  .casPhase1 x := by
                rw [execAnon_succ, hst₁, stepAnonCfg_eq, hpeq]
                simp only [algo2_step_eq, algo2Step, hphm, lt_irrefl, dite_false, hfind, hwon,
                  ite_true, Function.update_self]
              have hguard := (algo2Inv_exec (d := d) perms sched (t₁ + 1)).cas1_guard p x hph1
              obtain ⟨t₂, ht₂, hst₂, hun₂⟩ := exists_next_step_of_fair hfair (Finset.mem_univ p) (t₁ + 1)
              have hpeq₂ := execAnon_proc_eq_of_unscheduled (algo2 n m d) perms sched p ht₂ hun₂
              refine ⟨t₂ + 1, by omega, Or.inr ?_⟩
              rw [execAnon_succ, hst₂, stepAnonCfg_eq, hpeq₂]
              have hng : ¬ posBezoutV m n d * n ≤
                  ((execAnon (algo2 n m d) perms sched (t₁ + 1)).proc p).seenSum := by omega
              simp only [algo2_step_eq, algo2Step, hph1, applyRMW, hng, ite_false]
              split_ifs <;> simp
            · by_cases hge : posBezoutV m n d * n ≤ ((execAnon (algo2 n m d) perms sched tm).proc p).seenSum
              · have hph2 : ((execAnon (algo2 n m d) perms sched (t₁ + 1)).proc p).phase =
                    .casPhase2 x := by
                  rw [execAnon_succ, hst₁, stepAnonCfg_eq, hpeq]
                  simp only [algo2_step_eq, algo2Step, hphm, lt_irrefl, dite_false, hfind, hwon,
                    ite_false, hge, ite_true, Function.update_self]
                obtain ⟨t₂, ht₂, hst₂, hun₂⟩ := exists_next_step_of_fair hfair (Finset.mem_univ p) (t₁ + 1)
                have hpeq₂ := execAnon_proc_eq_of_unscheduled (algo2 n m d) perms sched p ht₂ hun₂
                refine ⟨t₂ + 1, by omega, ?_⟩
                rw [execAnon_succ, hst₂, stepAnonCfg_eq, hpeq₂]
                simp only [algo2_step_eq, algo2Step, hph2, applyRMW]
                by_cases hcas : (execAnon (algo2 n m d) perms sched t₂).mem (perms p x) =
                    ((execAnon (algo2 n m d) perms sched (t₁ + 1)).proc p).myview x
                · left; rw [algo2_decision_isSome]; left; simp [hcas, Function.update]
                · right; simp [hcas, Function.update]
              · refine ⟨t₁ + 1, by omega, Or.inr ?_⟩
                rw [execAnon_succ, hst₁, stepAnonCfg_eq, hpeq]
                simp only [algo2_step_eq, algo2Step, hphm, lt_irrefl, dite_false, hfind, hwon,
                  ite_false, hge, Function.update_self]
  by_cases hfull : ∑ x : Fin m, (execAnon (algo2 n m d) perms sched T).mem x = posBezoutU m n d * m
  · have hterm_each : ∀ p : Fin n, ∃ t ≥ T,
        ((algo2 n m d).decision ((execAnon (algo2 n m d) perms sched t).proc p)).isSome := by
      intro p
      obtain ⟨t₁, ht₁, hdone | hph0⟩ := hreach_fresh_scan p T (le_refl T)
      · exact ⟨t₁, ht₁, hdone⟩
      · obtain ⟨tm, htm, hphm, hviewm⟩ := algo2_frozen_full_scan perms hfair hmem_frozen p m
          (le_refl m) t₁ ht₁ hph0
        have hall_u : ∀ i : Fin m, ((execAnon (algo2 n m d) perms sched tm).proc p).myview i =
            posBezoutU m n d := by
          intro i
          rw [hviewm i i.isLt]
          have hinvT := algo2Inv_exec (d := d) perms sched T
          by_contra hne
          have hlt : (execAnon (algo2 n m d) perms sched T).mem (perms p i) < posBezoutU m n d := by
            have := hinvT.mem_le (perms p i); omega
          have hlt_sum := Finset.sum_lt_sum (fun x _ => hinvT.mem_le x) ⟨perms p i, Finset.mem_univ _, hlt⟩
          rw [sum_const_fin] at hlt_sum; omega
        have hnone : firstLtU m (posBezoutU m n d)
            ((execAnon (algo2 n m d) perms sched tm).proc p).myview = none := by
          cases hf : firstLtU m (posBezoutU m n d)
              ((execAnon (algo2 n m d) perms sched tm).proc p).myview with
          | none => rfl
          | some x =>
              have hlt := firstLtUAux_some_lt m (posBezoutU m n d) _ 0 (Nat.zero_le m) hf
              rw [hall_u x] at hlt; omega
        obtain ⟨t₂, ht₂, hst₂, hun₂⟩ := exists_next_step_of_fair hfair (Finset.mem_univ p) tm
        have hpeq := execAnon_proc_eq_of_unscheduled (algo2 n m d) perms sched p ht₂ hun₂
        refine ⟨t₂ + 1, by omega, ?_⟩
        rw [algo2_decision_isSome, execAnon_succ, hst₂, stepAnonCfg_eq, hpeq]
        right
        simp only [algo2_step_eq, algo2Step, hphm, lt_irrefl, dite_false, hnone,
          Function.update_self]
    choose f _ hf_done using hterm_each
    let Tmax := Finset.univ.sup f
    refine ⟨Tmax, fun p _ => ?_⟩
    have hstab_p := execSym_proc_stable_of_terminated ((algo2 n m d).toSymRMWAlgo n) perms sched {p}
      (Finset.le_sup (Finset.mem_univ p) : f p ≤ Tmax)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hf_done p)
      p (Finset.mem_singleton_self p)
    change ((algo2 n m d).decision ((execSym ((algo2 n m d).toSymRMWAlgo n) perms sched Tmax).proc p)).isSome
    rw [hstab_p]; exact hf_done p
  · exfalso
    have hinvT := algo2Inv_exec (d := d) perms sched T
    have hmem_lt_full : ∑ x : Fin m, (execAnon (algo2 n m d) perms sched T).mem x <
        posBezoutU m n d * m := by
      have := hsum_le T; omega
    have hex_lt_u : ∃ x : Fin m,
        (execAnon (algo2 n m d) perms sched T).mem x < posBezoutU m n d := by
      by_contra hnone; push Not at hnone
      have hge : posBezoutU m n d * m ≤
          ∑ x : Fin m, (execAnon (algo2 n m d) perms sched T).mem x :=
        (sum_const_fin m _).symm.trans_le (Finset.sum_le_sum (fun x _ => hnone x))
      omega
    have hno_nl : ∀ t ≥ T, ∀ q : Fin n,
        ((execAnon (algo2 n m d) perms sched t).proc q).phase ≠ .notLeader := by
      intro t ht q hnl
      have hfull_t := (algo2Inv_exec (d := d) perms sched t).notLeader_full q hnl
      rw [hmem_frozen t ht] at hfull_t; exact hfull hfull_t
    have hno_lead_after : ∀ t ≥ T,
        electedCount Finset.univ (algo2 n m d).decision (execAnon (algo2 n m d) perms sched t) =
        electedCount Finset.univ (algo2 n m d).decision (execAnon (algo2 n m d) perms sched T) ∧
        ∀ q, ((execAnon (algo2 n m d) perms sched t).proc q).won =
          ((execAnon (algo2 n m d) perms sched T).proc q).won := by
      intro t ht
      induction t with
      | zero =>
          have h0 : T = 0 := by omega
          subst h0; exact ⟨rfl, fun _ => rfl⟩
      | succ t ih =>
          by_cases hEq : T = t + 1
          · subst hEq; exact ⟨rfl, fun _ => rfl⟩
          · obtain ⟨hL_ih, hwon_ih⟩ := ih (by omega)
            have hinv_t := algo2Inv_exec (d := d) perms sched t
            have hinv_t1 := algo2Inv_exec (d := d) perms sched (t + 1)
            have hwon_mono : ∀ q, ((execAnon (algo2 n m d) perms sched t).proc q).won ≤
                ((execAnon (algo2 n m d) perms sched (t + 1)).proc q).won := by
              intro q
              by_cases hqp : q = sched t
              · subst hqp
                rw [execAnon_succ, stepAnonCfg_eq]
                set p := sched t
                set cfg := execAnon (algo2 n m d) perms sched t
                cases hph : (cfg.proc p).phase with
                | leader => simp [algo2_step_eq, algo2Step, hph]
                | notLeader => simp [algo2_step_eq, algo2Step, hph]
                | scan j =>
                    simp only [algo2_step_eq, algo2Step, hph]
                    by_cases hj : j < m
                    · simp [hj, applyRMW, Function.update]
                    · simp only [hj, dite_false]
                      cases firstLtU m (posBezoutU m n d) (cfg.proc p).myview with
                      | none => simp [Function.update]
                      | some _ => split_ifs <;> simp [Function.update]
                | casPhase1 _ =>
                    simp only [algo2_step_eq, algo2Step, hph, applyRMW]
                    split_ifs <;> simp [Function.update]
                | casPhase2 _ =>
                    simp only [algo2_step_eq, algo2Step, hph, applyRMW]
                    split_ifs <;> simp [Function.update]
              · rw [execAnon_proc_ne (algo2 n m d) perms sched t hqp]
            have hL_mono : electedCount Finset.univ (algo2 n m d).decision
                  (execAnon (algo2 n m d) perms sched t) ≤
                electedCount Finset.univ (algo2 n m d).decision
                  (execAnon (algo2 n m d) perms sched (t + 1)) := by
              unfold electedCount
              apply Finset.card_le_card
              intro q hq
              have hdec := (Finset.mem_filter.mp hq).2
              have hstab_q := stepSymCfg_proc_of_done ((algo2 n m d).toSymRMWAlgo n) perms
                (execAnon (algo2 n m d) perms sched t) (sched t) q hdec
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, by
                change ((algo2 n m d).toSymRMWAlgo n).decision
                  ((stepSymCfg ((algo2 n m d).toSymRMWAlgo n) perms
                    (execAnon (algo2 n m d) perms sched t) (sched t)).proc q) = some .leader
                rw [hstab_q]; exact hdec⟩
            have hsum_same : ∑ x : Fin m, (execAnon (algo2 n m d) perms sched (t + 1)).mem x =
                ∑ x : Fin m, (execAnon (algo2 n m d) perms sched t).mem x := by
              rw [hmem_frozen (t + 1) (by omega), hmem_frozen t (by omega)]
            have hwon_sum_le := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => hwon_mono q)
            have hcon_t := hinv_t.conserve
            have hcon_t1 := hinv_t1.conserve
            have hL_eq : electedCount Finset.univ (algo2 n m d).decision
                  (execAnon (algo2 n m d) perms sched (t + 1)) =
                electedCount Finset.univ (algo2 n m d).decision
                  (execAnon (algo2 n m d) perms sched t) := by omega
            have hwon_sum_eq : ∑ q : Fin n, ((execAnon (algo2 n m d) perms sched (t + 1)).proc q).won =
                ∑ q : Fin n, ((execAnon (algo2 n m d) perms sched t).proc q).won := by omega
            refine ⟨hL_eq.trans hL_ih, fun q => ?_⟩
            have hq_eq : ((execAnon (algo2 n m d) perms sched (t + 1)).proc q).won =
                ((execAnon (algo2 n m d) perms sched t).proc q).won := by
              by_contra hne
              have hlt : ((execAnon (algo2 n m d) perms sched t).proc q).won <
                  ((execAnon (algo2 n m d) perms sched (t + 1)).proc q).won := by
                have := hwon_mono q; omega
              have := Finset.sum_lt_sum (fun r _ => hwon_mono r) ⟨q, Finset.mem_univ q, hlt⟩
              omega
            exact hq_eq.trans (hwon_ih q)
    have hex_act : ∃ p : Fin n,
        ((execAnon (algo2 n m d) perms sched T).proc p).phase ≠ .leader ∧
        (((execAnon (algo2 n m d) perms sched T).proc p).won < posBezoutV m n d ∨
         posBezoutV m n d * n ≤ ∑ x : Fin m, (execAnon (algo2 n m d) perms sched T).mem x) := by
      by_cases hge : posBezoutV m n d * n ≤ ∑ x : Fin m, (execAnon (algo2 n m d) perms sched T).mem x
      · have hL_lt : electedCount Finset.univ (algo2 n m d).decision
            (execAnon (algo2 n m d) perms sched T) < n := by
          by_cases hL0 : electedCount Finset.univ (algo2 n m d).decision
              (execAnon (algo2 n m d) perms sched T) = 0
          · omega
          · obtain ⟨pL, hpL⟩ := Finset.card_pos.mp
              (by omega : 0 < electedCount Finset.univ (algo2 n m d).decision
                (execAnon (algo2 n m d) perms sched T))
            have hphL := (algo2_decision_eq_leader n m d _).mp (Finset.mem_filter.mp hpL).2
            have hall_v : ∑ q : Fin n, ((execAnon (algo2 n m d) perms sched T).proc q).won =
                posBezoutV m n d * n :=
              (Finset.sum_congr rfl (fun q _ => hinvT.phase_barrier.1 pL hphL q)).trans
                (sum_const_fin n _)
            have hcon := hinvT.conserve; rw [hall_v] at hcon; omega
        have hex_notL : ∃ p : Fin n, ((execAnon (algo2 n m d) perms sched T).proc p).phase ≠ .leader := by
          by_contra hall; push Not at hall
          have huniv : electedSet Finset.univ (algo2 n m d).decision
              (execAnon (algo2 n m d) perms sched T) = Finset.univ := by
            ext p; simp [electedSet, algo2_decision_eq_leader, hall p]
          unfold electedCount at hL_lt; rw [huniv, Finset.card_univ, Fintype.card_fin] at hL_lt; omega
        obtain ⟨p, hp⟩ := hex_notL
        exact ⟨p, hp, Or.inr hge⟩
      · have hnoL_T : ∀ p : Fin n, ((execAnon (algo2 n m d) perms sched T).proc p).phase ≠ .leader := by
          intro p hp
          have hall_v : ∑ q : Fin n, ((execAnon (algo2 n m d) perms sched T).proc q).won =
              posBezoutV m n d * n :=
            (Finset.sum_congr rfl (fun q _ => hinvT.phase_barrier.1 p hp q)).trans
              (sum_const_fin n _)
          have hcon := hinvT.conserve; rw [hall_v] at hcon; omega
        have hex_won : ∃ p : Fin n,
            ((execAnon (algo2 n m d) perms sched T).proc p).won < posBezoutV m n d := by
          by_contra hall; push Not at hall
          have hge_won : posBezoutV m n d * n ≤
              ∑ q : Fin n, ((execAnon (algo2 n m d) perms sched T).proc q).won :=
            (sum_const_fin n _).symm.trans_le
              (Finset.sum_le_sum (fun q _ => by have := hall q; omega))
          have hcon := hinvT.conserve; omega
        obtain ⟨p, hpw⟩ := hex_won
        exact ⟨p, hnoL_T p, Or.inl hpw⟩
    obtain ⟨pAct, hpAct_notL, hpAct_cond⟩ := hex_act
    have hpAct_never_done : ∀ t ≥ T,
        ¬ ((algo2 n m d).decision ((execAnon (algo2 n m d) perms sched t).proc pAct)).isSome := by
      intro t ht hdone
      rcases (algo2_decision_isSome n m d _).mp hdone with hlead | hnl
      · have hL_same := (hno_lead_after t ht).1
        have hsub : electedSet Finset.univ (algo2 n m d).decision
            (execAnon (algo2 n m d) perms sched T) ⊆
          (electedSet Finset.univ (algo2 n m d).decision
            (execAnon (algo2 n m d) perms sched t)).erase pAct := by
          intro q hq
          have hqL := (Finset.mem_filter.mp hq).2
          have hqp : q ≠ pAct := fun h => by
            subst h; exact hpAct_notL ((algo2_decision_eq_leader n m d _).mp hqL)
          have hstab_q := execSym_proc_stable_of_terminated ((algo2 n m d).toSymRMWAlgo n) perms
            sched {q} ht (fun r hr => by
              rw [Finset.mem_singleton.mp hr]
              change ((algo2 n m d).decision ((execAnon (algo2 n m d) perms sched T).proc q)).isSome
              simp [hqL])
            q (Finset.mem_singleton_self q)
          exact Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨Finset.mem_univ q, by
            simpa [execAnon, hstab_q] using hqL⟩⟩
        have hmem_t : pAct ∈ electedSet Finset.univ (algo2 n m d).decision
            (execAnon (algo2 n m d) perms sched t) := by
          simp [electedSet, algo2_decision_eq_leader, hlead]
        have hlt := Finset.card_erase_lt_of_mem hmem_t
        have hle := Finset.card_le_card hsub
        unfold electedCount at hL_same; omega
      · exact hno_nl t ht pAct hnl
    obtain ⟨t₁, ht₁, hdone | hph0⟩ := hreach_fresh_scan pAct T (le_refl T)
    · exact hpAct_never_done t₁ ht₁ hdone
    · obtain ⟨tm, htm, hphm, hviewm⟩ := algo2_frozen_full_scan perms hfair hmem_frozen pAct m
        (le_refl m) t₁ ht₁ hph0
      have hsome : ∃ x : Fin m,
          firstLtU m (posBezoutU m n d) ((execAnon (algo2 n m d) perms sched tm).proc pAct).myview =
            some x := by
        cases hf : firstLtU m (posBezoutU m n d)
            ((execAnon (algo2 n m d) perms sched tm).proc pAct).myview with
        | some x => exact ⟨x, rfl⟩
        | none =>
            exfalso
            obtain ⟨x₀, hx₀⟩ := hex_lt_u
            have hge := firstLtUAux_none_ge m (posBezoutU m n d) _ 0 (Nat.zero_le m) hf
              ((perms pAct).symm x₀) (Nat.zero_le _)
            rw [hviewm ((perms pAct).symm x₀) ((perms pAct).symm x₀).isLt] at hge
            simp only [Equiv.apply_symm_apply] at hge; omega
      obtain ⟨x, hfind⟩ := hsome
      have hwon_m := (hno_lead_after tm (by omega)).2 pAct
      have hseen_m : ((execAnon (algo2 n m d) perms sched tm).proc pAct).seenSum =
          ∑ y : Fin m, (execAnon (algo2 n m d) perms sched T).mem y := by
        have hsum := ((algo2Inv_exec (d := d) perms sched tm).scan_view pAct m hphm).2
        have hfilt : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by
          ext i; simp
        rw [hfilt] at hsum; rw [hsum]
        calc ∑ i : Fin m, ((execAnon (algo2 n m d) perms sched tm).proc pAct).myview i
            = ∑ i : Fin m, (execAnon (algo2 n m d) perms sched T).mem (perms pAct i) :=
              Finset.sum_congr rfl (fun i _ => hviewm i i.isLt)
          _ = ∑ y : Fin m, (execAnon (algo2 n m d) perms sched T).mem y :=
              Equiv.sum_comp (perms pAct) _
      obtain ⟨t₂, ht₂, hst₂, hun₂⟩ := exists_next_step_of_fair hfair (Finset.mem_univ pAct) tm
      have hpeq₂ := execAnon_proc_eq_of_unscheduled (algo2 n m d) perms sched pAct ht₂ hun₂
      have hcas_contra : ∀ (t_c : ℕ), T ≤ t_c →
          (((execAnon (algo2 n m d) perms sched t_c).proc pAct).phase = .casPhase1 x ∨
           ((execAnon (algo2 n m d) perms sched t_c).proc pAct).phase = .casPhase2 x) →
          ((execAnon (algo2 n m d) perms sched t_c).proc pAct).myview x =
            (execAnon (algo2 n m d) perms sched T).mem (perms pAct x) → False := by
        intro t_c htc hphc hvc
        obtain ⟨t₃, ht₃, hst₃, hun₃⟩ := exists_next_step_of_fair hfair (Finset.mem_univ pAct) t_c
        have hpeq₃ := execAnon_proc_eq_of_unscheduled (algo2 n m d) perms sched pAct ht₃ hun₃
        have hm₃ := hmem_frozen t₃ (by omega)
        have hm₃' := hmem_frozen (t₃ + 1) (by omega)
        have hcas_eq : (execAnon (algo2 n m d) perms sched t₃).mem (perms pAct x) =
            ((execAnon (algo2 n m d) perms sched t_c).proc pAct).myview x := by rw [hm₃, hvc]
        have hmem_inc : (execAnon (algo2 n m d) perms sched (t₃ + 1)).mem (perms pAct x) =
            (execAnon (algo2 n m d) perms sched T).mem (perms pAct x) + 1 := by
          rw [execAnon_succ, hst₃, stepAnonCfg_eq, hpeq₃]
          rcases hphc with h1 | h2
          · simp only [algo2_step_eq, algo2Step, h1, applyRMW, hcas_eq, ite_true,
              Function.update_self, hvc]
          · simp only [algo2_step_eq, algo2Step, h2, applyRMW, hcas_eq, ite_true,
              Function.update_self, hvc]
        rw [hm₃'] at hmem_inc; omega
      by_cases hwon_lt : ((execAnon (algo2 n m d) perms sched tm).proc pAct).won < posBezoutV m n d
      · apply hcas_contra (t₂ + 1) (by omega)
        · left; rw [execAnon_succ, hst₂, stepAnonCfg_eq, hpeq₂]
          simp only [algo2_step_eq, algo2Step, hphm, lt_irrefl, dite_false, hfind, hwon_lt,
            ite_true, Function.update_self]
        · rw [execAnon_succ, hst₂, stepAnonCfg_eq, hpeq₂]
          simp only [algo2_step_eq, algo2Step, hphm, lt_irrefl, dite_false, hfind, hwon_lt,
            ite_true, Function.update_self, hviewm x x.isLt]
      · have hge_sum : posBezoutV m n d * n ≤
            ((execAnon (algo2 n m d) perms sched tm).proc pAct).seenSum := by
          rw [hseen_m]
          rcases hpAct_cond with hlt | hge
          · omega
          · exact hge
        apply hcas_contra (t₂ + 1) (by omega)
        · right; rw [execAnon_succ, hst₂, stepAnonCfg_eq, hpeq₂]
          simp only [algo2_step_eq, algo2Step, hphm, lt_irrefl, dite_false, hfind, hwon_lt,
            ite_false, hge_sum, ite_true, Function.update_self]
        · rw [execAnon_succ, hst₂, stepAnonCfg_eq, hpeq₂]
          simp only [algo2_step_eq, algo2Step, hphm, lt_irrefl, dite_false, hfind, hwon_lt,
            ite_false, hge_sum, ite_true, Function.update_self, hviewm x x.isLt]

/-- **Theorem 5 (Imbs–Raynal–Taubenfeld 2022, Algorithm 2 Correctness):**
For `0 < m`, `0 < n`, `1 ≤ d ≤ n`, and `gcd(m, n) ∣ d`, Algorithm 2 solves mandatory exact
`d`-election in the fully anonymous RMW shared-memory model. -/
theorem irt22_theorem5_algo2_solves {n m d : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : 1 ≤ d)
    (hdn : d ≤ n) (hdvd : Nat.gcd m n ∣ d) :
    AnonSolvesMandatoryExactDElection n d (algo2 n m d) := by
  intro perms sched hfair
  obtain ⟨T, hterm⟩ := algo2_fair_terminates hm hn hd hdn hdvd perms sched hfair
  exact ⟨T, hterm, algo2_electedCount_eq_d hm hn hd hdn hdvd (algo2Inv_exec perms sched T) hterm⟩

/-- **Exact Space Characterization for Mandatory Exact `d`-Election (Table 1, Row 2):**
For `0 < n`, `0 < m`, and `1 ≤ d ≤ n`, there exists a fully anonymous RMW mandatory exact
`d`-election algorithm using `m` registers if and only if `gcd(m, n) ∣ d`. -/
theorem irt22_mandatory_exact_delection_iff {n m d : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : 1 ≤ d)
    (hdn : d ≤ n) :
    (∃ (S V : Type) (_ : DecidableEq V) (A : AnonRMWAlgo m S V),
      AnonSolvesMandatoryExactDElection n d A) ↔ Nat.gcd m n ∣ d := by
  constructor
  · rintro ⟨S, V, _, A, hsolves⟩
    by_contra hndvd
    exact irt22_theorem3_anon_mandatory_exact_impossibility hn hm hndvd A hsolves
  · intro hdvd
    exact ⟨Algo2State m, ℕ, inferInstance, algo2 n m d,
      irt22_theorem5_algo2_solves hm hn hd hdn hdvd⟩

/-- **Corollary 1 (Unconditional Exact `gcd(m, n)`-Election):**
For every pair `n ≥ 1, m ≥ 1`, Algorithm 2 with `d = gcd(m, n)` solves mandatory exact
`gcd(m, n)`-election in the fully anonymous RMW shared-memory model. -/
theorem irt22_corollary1_exact_gcd_election {n m : ℕ} (hm : 0 < m) (hn : 0 < n) :
    AnonSolvesMandatoryExactDElection n (Nat.gcd m n) (algo2 n m (Nat.gcd m n)) :=
  irt22_theorem5_algo2_solves hm hn (Nat.gcd_pos_of_pos_left n hm)
    (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) (dvd_refl _)

/-- **Theorem 7 (Exact Space Characterization for Mandatory `d`-Election, Table 1, Row 3):**
For `0 < n`, `0 < m`, and `1 ≤ d`, there exists a fully anonymous RMW mandatory `d`-election
algorithm using `m` registers if and only if `gcd(m, n) ≤ d`. -/
theorem irt22_theorem7_mandatory_delection_iff {n m d : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hd : 1 ≤ d) :
    (∃ (S V : Type) (_ : DecidableEq V) (A : AnonRMWAlgo m S V),
      AnonSolvesMandatoryDElection n d A) ↔ Nat.gcd m n ≤ d := by
  have _ := hd
  constructor
  · rintro ⟨S, V, _, A, hsolves⟩
    by_contra hgt
    exact irt22_theorem6_anon_mandatory_impossibility hn hm (by omega) A hsolves
  · intro hle
    refine ⟨Algo2State m, ℕ, inferInstance, algo2 n m (Nat.gcd m n), ?_⟩
    intro perms sched hfair
    obtain ⟨T, hterm, heq⟩ := irt22_corollary1_exact_gcd_election hm hn perms sched hfair
    have hpos : 1 ≤ Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    exact ⟨T, hterm, by omega, by omega⟩

end PNP.IRT22RMWAlgorithmsAndBezoutTheorem
