/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.OoshitaKE25RingModelCore
import PNP.OoshitaKE25FaultTolerantExplorationCore
import PNP.OoshitaKE25FaultTolerantExplorationTheorem
import PNP.OoshitaKE25MultiRobotBoundsTheorem
import PNP.OoshitaKE25LowerBoundsAndRingLiftTheorem

/-!
# Crash-Tolerant Ring Exploration: Unified Theorem Atlas and Concrete Witnesses

This module assembles the complete formalization of:
- Fukuhito Ooshita, Naoki Kitamura, Ryota Eguchi, Michiko Inoue, Hirotsugu Kakugawa, Sayaka Kamei,
  Masahiro Shibata, and Yuichi Sudo, *"Crash-Tolerant Perpetual Exploration with Myopic Luminous
  Robots on Rings"*, *OPODIS 2024*, LIPIcs Vol. 324, Art. 12, pp. 12:1-12:16
  (`doi:10.4230/LIPIcs.OPODIS.2024.12`).

## Contents

1. **Unified Atlas (`Section 1`):**
   - `OoshitaKE25Atlas` and `ooshitaKE25_atlas` bundle every positive upper bound (`Theorem 10`,
     `Theorem 11`) and recovery lemma (`Lemma 5`, `Corollary 6`, `Lemmas 7-9`) together with all
     line and ring impossibility lower bounds (`Theorem 2`, `Lemmas 12-13`, `Claim 15`,
     `Theorem 14`, `ring_impossibility_of_line_bound`, `Corollaries 16-17`).
2. **Algorithm 1 Sharpness at `n = 3, f = 1` (`Section 2`):**
   - `LivePerpetualExploration` and `alg1_n3_f1_fails`: constructive `FairFsyncExec` witness on
     the `3`-node ring where `B_0` crashes on `0` and all live robots (`F_0`, `S_0`) oscillate
     forever between `1` and `2`, never returning to node `0`.
3. **Lemma 7 Case 3-2 Recovery Witness at `n = 5, f = 3` (`Section 3`):**
   - `lem7_case3_2_witness`: concrete two-step `FsyncCycleStep` execution from `Gamma_0^b` in
     which `F_0` writes `B_1` and crashes before Move while spare `S_1` computes `m = 1` and
     promotes directly to `F_2` (`Gamma_2^b`, not `Gamma_1^b`), followed by `GammaSafeLive`
     recovery via `lem7_gammaB_recovers`.
4. **Theorem 14 Base-Case Separation and `5`-Node Trace (`Section 4`):**
   - `thm14_propB_i0_false`: constructive refutation of the naive `m_0 = n_{k-1}` base case at
     `k = 1, x = 2, phi = 2` (`Not (ExactRobotLineBound .ssync 2 2 1 2)`).
   - `thm14_five_node_trace`: explicit `1`-crash `FairSsyncExec` visiting all `5` distinct nodes
     `{-2, -1, 0, 1, 2}`.
5. **`2r2c` `n = 4` Symmetry Trap and Positive Step Checks (`Section 5`):**
   - `base2r2c_n4_sym_hit`: antipodal symmetry trap showing `2r2c` fails on `n = 4, phi = 2` in
     `FSYNC`, `SSYNC`, and `ASYNC`.
   - `alg1_n4_f1_step_and_solves`, `base3r2c_n3_step_and_solves`, `base2r2c_n5_step_and_solves`:
     concrete single-step checks paired with `SolvesFrom` theorem instantiations.
-/

set_option autoImplicit false

namespace PNP.OoshitaKE25

/-! ## Section 1: Unified Theorem Atlas -/

/-- Master theorem bundle covering all crash-tolerant ring exploration lower and upper bounds in
`FSYNC`, `SSYNC`, and `ASYNC` across `OoshitaKE25`. -/
structure OoshitaKE25Atlas : Prop where
  -- Theorem 2: FSYNC impossibility for `< f + 2` robots.
  thm2_fsync_lb : forall (n phi R f : Nat) (hn : 3 <= n),
    1 <= phi -> (f + 1) * (2 * phi + 3) <= n -> R < f + 2 ->
    forall {Col : Type} [DecidableEq Col] (alg : Algo Col phi)
      (cfg0 : Config (ringTrack n (by omega)) Col phi R),
      Not (SolvesFrom (ringTrack n (by omega)) .fsync alg f cfg0)
  -- Lemma 5: Safe-mode step preservation when neither `F_m` nor `B_m` crashes.
  lem5_safe : forall {n f : Nat} {hn : 4 <= n} {m : Nat}
      {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)},
    GammaSafeLive n f hn m cfg ->
    FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg' ->
    (forall r (hm : m <= f),
      (cfg.col r = .F (Fin.mk m (Nat.lt_succ_of_le hm)) \/
       cfg.col r = .B (Fin.mk m (Nat.lt_succ_of_le hm))) -> cfg'.crashed r = false) ->
    GammaSafeLive n f hn m cfg' /\
    exists (hm : m <= f) (rF rB : Fin (f + 2)) (d : Bool),
      let mf : Fin (f + 1) := Fin.mk m (Nat.lt_succ_of_le hm)
      cfg.col rF = .F mf /\ cfg.col rB = .B mf /\
      cfg.pos rB = walk (ringTrack n (by omega)) (cfg.pos rF) d 1 /\
      forall r, cfg'.crashed r = false -> cfg'.pos r = walk (ringTrack n (by omega)) (cfg.pos r) (!d) 1
  -- Corollary 6: Existence of an uncrashed spare `S_i` throughout any fair execution from `Def 4`.
  cor6_spare : forall {n f : Nat} {hn : 4 <= n} {m : Nat}
      {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)},
    (GammaF n f hn m cfg \/ GammaB n f hn m cfg \/ GammaFB n f hn m cfg) ->
    forall (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f cfg),
    exists r : Fin (f + 2),
      cfg.crashed r = false /\ (exists i : Fin f, cfg.col r = .S i) /\
      forall t, (e.cfg t).crashed r = false
  -- Lemma 7: Recovery from `Gamma_m^b` to `Gamma_{m'}^{safe}` with `m < m'`.
  lem7_recover : forall {n f : Nat} {hn : 4 <= n} {m : Nat}
      {cfg0 : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
      (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f cfg0) (t0 : Nat),
    GammaB n f hn m (e.cfg t0) ->
    exists t m', t0 <= t /\ m < m' /\ GammaSafeLive n f hn m' (e.cfg t)
  -- Lemma 8: Recovery from `Gamma_m^f` to `Gamma_{m'}^{safe}` with `m < m'`.
  lem8_recover : forall {n f : Nat} {hn : 4 <= n} {m : Nat}
      {cfg0 : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
      (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f cfg0) (t0 : Nat),
    GammaF n f hn m (e.cfg t0) ->
    exists t m', t0 <= t /\ m < m' /\ GammaSafeLive n f hn m' (e.cfg t)
  -- Lemma 9: Recovery from `Gamma_m^{fb}` to `Gamma_{m'}^{safe}` with `m < m'`.
  lem9_recover : forall {n f : Nat} {hn : 4 <= n} {m : Nat}
      {cfg0 : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
      (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f cfg0) (t0 : Nat),
    GammaFB n f hn m (e.cfg t0) ->
    exists t m', t0 <= t /\ m < m' /\ GammaSafeLive n f hn m' (e.cfg t)
  -- Theorem 10 (cycle form): Perpetual exploration of Algorithm 1 on `n >= 4` rings.
  thm10_cycle : forall (n f : Nat) (hn : 4 <= n) (w : Fin n) (d0 : Bool)
      (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f (alg1InitCfg n f hn w d0)),
    PerpetualExploration (fun t => (e.cfg t).pos)
  -- Theorem 10 (`SolvesFrom` form): `alg1` solves crash-tolerant exploration on `n >= 4`.
  thm10_solves : forall (n f : Nat) (hn : 4 <= n) (w : Fin n) (d0 : Bool),
    SolvesFrom (ringTrack n (by omega)) .fsync (alg1 f) f (alg1InitCfg n f hn w d0)
  -- Theorem 11 (`phi = 1`, `ASYNC`): `3f + 3` robots and `2f + 2` colors on `n >= 3`.
  thm11_phi1_async_ub : forall (n f : Nat) (hn : 3 <= n) (w : Fin n) (d0 : Bool),
    SolvesFrom (ringTrack n (by omega)) .async (groupAlgo f base3r2c base3r2c_sym_stay) f
      (groupInitCfg f (by omega) (base3r2cInitCfg n hn w d0))
  -- Theorem 11 (`phi = 1`, `SSYNC`): `3f + 3` robots and `2f + 2` colors on `n >= 3`.
  thm11_phi1_ssync_ub : forall (n f : Nat) (hn : 3 <= n) (w : Fin n) (d0 : Bool),
    SolvesFrom (ringTrack n (by omega)) .ssync (groupAlgo f base3r2c base3r2c_sym_stay) f
      (groupInitCfg f (by omega) (base3r2cInitCfg n hn w d0))
  -- Theorem 11 (`phi >= 2`, `ASYNC`): `2f + 2` robots and `2f + 2` colors on `n >= 5`.
  thm11_phi_ge2_async_ub : forall (n f phi : Nat) (hn : 5 <= n) (hphi : 2 <= phi) (w : Fin n) (d0 : Bool),
    SolvesFrom (ringTrack n (by omega)) .async
      (groupAlgo f (base2r2c phi hphi) (base2r2c_sym_stay phi hphi)) f
      (groupInitCfg f (by omega) (base2r2cInitCfg n phi hn w d0))
  -- Theorem 11 (`phi >= 2`, `SSYNC`): `2f + 2` robots and `2f + 2` colors on `n >= 5`.
  thm11_phi_ge2_ssync_ub : forall (n f phi : Nat) (hn : 5 <= n) (hphi : 2 <= phi) (w : Fin n) (d0 : Bool),
    SolvesFrom (ringTrack n (by omega)) .ssync
      (groupAlgo f (base2r2c phi hphi) (base2r2c_sym_stay phi hphi)) f
      (groupInitCfg f (by omega) (base2r2cInitCfg n phi hn w d0))
  -- Lemma 12: One crash-free robot on the line visits at most `2` nodes.
  lem12_line : forall (phi : Nat) (m : ExecModel) {Col : Type} [DecidableEq Col]
      (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi 1),
    (forall r, cfg0.crashed r = false) -> (forall r, cfg0.phase r = .look) ->
    exists posAt, FairModelExec lineTrack m alg 0 cfg0 posAt /\ BoundedVisitedLine 2 posAt
  -- Lemma 13: Two crash-free robots with `phi = 1` on the line visit at most `5` nodes.
  lem13_line : forall (m : ExecModel), (m = .ssync \/ m = .async) ->
    forall {Col : Type} [DecidableEq Col] (alg : Algo Col 1) (cfg0 : Config lineTrack Col 1 2),
    (forall r, cfg0.crashed r = false) -> (forall r, cfg0.phase r = .look) ->
    exists posAt, FairModelExec lineTrack m alg 0 cfg0 posAt /\ BoundedVisitedLine 5 posAt
  -- Claim 15: Constructive line hole-split bound step.
  clm15_step : forall (m : ExecModel), (m = .ssync \/ m = .async) -> forall (phi x k l M : Nat),
    2 <= x -> 1 <= k -> l < x ->
    (forall k', k' < k -> LineCrashBound m phi x k' M) ->
    (forall l', l' < l -> ExactRobotLineBound m phi (k * x + l') k M) ->
    ExactRobotLineBound m phi (k * x + l) k (clm15StepBound phi (k * x + l) M)
  -- Theorem 14 (constructive): Full inductive line bound under `<= f` crashes.
  thm14_bound : forall (m : ExecModel), (m = .ssync \/ m = .async) -> forall (phi x f M0 : Nat),
    2 <= x -> LineCrashBound m phi x 0 M0 -> LineCrashBound m phi x f (thm14Bound phi x M0 f)
  -- Theorem 14 (existential): Line impossibility statement.
  thm14_exists : forall (m : ExecModel), (m = .ssync \/ m = .async) -> forall (phi x f M0 : Nat),
    2 <= x -> LineCrashBound m phi x 0 M0 -> exists B : Nat, LineCrashBound m phi x f B
  -- Ring-to-Line Lift: Line bound `B` yields ring impossibility for `n >= R * (2 * B + phi + 1)`.
  ring_lift : forall (m : ExecModel) (n phi R f B : Nat) (hn : 0 < n),
    R * (2 * B + phi + 1) <= n -> ExactRobotLineBound m phi R f B ->
    forall {Col : Type} [DecidableEq Col] (alg : Algo Col phi)
      (cfg0 : Config (ringTrack n hn) Col phi R),
      Not (SolvesFrom (ringTrack n hn) m alg f cfg0)
  -- Corollary 16: `< 2f + 2` robots cannot explore large rings in `SSYNC` or `ASYNC`.
  cor16_lb : forall (m : ExecModel), (m = .ssync \/ m = .async) ->
    forall (n phi R f : Nat) (hn : 0 < n),
    (2 * f + 1) * (2 * thm14Bound phi 2 2 f + phi + 1) <= n -> R < 2 * f + 2 ->
    forall {Col : Type} [DecidableEq Col] (alg : Algo Col phi)
      (cfg0 : Config (ringTrack n hn) Col phi R),
      Not (SolvesFrom (ringTrack n hn) m alg f cfg0)
  -- Corollary 17: `< 3f + 3` robots with `phi = 1` cannot explore large rings in `SSYNC`/`ASYNC`.
  cor17_phi1_lb : forall (m : ExecModel), (m = .ssync \/ m = .async) ->
    forall (n R f : Nat) (hn : 0 < n),
    (3 * f + 2) * (2 * thm14Bound 1 3 5 f + 2) <= n -> R < 3 * f + 3 ->
    forall {Col : Type} [DecidableEq Col] (alg : Algo Col 1)
      (cfg0 : Config (ringTrack n hn) Col 1 R),
      Not (SolvesFrom (ringTrack n hn) m alg f cfg0)

/-- Instantiated theorem atlas bundling all core formal statements of `OoshitaKE25`. -/
theorem ooshitaKE25_atlas : OoshitaKE25Atlas where
  thm2_fsync_lb := thm2_fsync_impossibility
  lem5_safe := @lem5_safe_step
  cor6_spare := @cor6_live_spare
  lem7_recover := @lem7_gammaB_recovers
  lem8_recover := @lem8_gammaF_recovers
  lem9_recover := @lem9_gammaFB_recovers
  thm10_cycle := thm10_alg1_cycle_perpetual
  thm10_solves := thm10_alg1_solves
  thm11_phi1_async_ub := thm11_phi1_async
  thm11_phi1_ssync_ub := thm11_phi1_ssync
  thm11_phi_ge2_async_ub := thm11_phi_ge2_async
  thm11_phi_ge2_ssync_ub := thm11_phi_ge2_ssync
  lem12_line := @lem12_one_robot_line
  lem13_line := @lem13_two_robots_phi1_line
  clm15_step := clm15_line_step
  thm14_bound := thm14_line_bound
  thm14_exists := thm14_line_impossibility
  ring_lift := ring_impossibility_of_line_bound
  cor16_lb := cor16_ssync_async_impossibility
  cor17_phi1_lb := cor17_phi1_ssync_async_impossibility

-- Helper combinators for small finite case splits without verbose boilerplate.

private theorem fin2_cases (r : Fin 2) : r = 0 \/ r = 1 := by
  cases r with | mk v hv =>
  match v with | 0 => exact Or.inl rfl | 1 => exact Or.inr rfl | n + 2 => omega

private theorem fin3_cases (r : Fin 3) : r = 0 \/ r = 1 \/ r = 2 := by
  cases r with | mk v hv =>
  match v with
  | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl) | 2 => exact Or.inr (Or.inr rfl) | n + 3 => omega

private theorem fin5_cases (r : Fin 5) : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 := by
  cases r with | mk v hv =>
  match v with
  | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl) | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | n + 5 => omega

private theorem moveOutcome_stay {T : Track} {Col : Type} {phi : Nat}
    {p p' : T.Pos} {dir : Bool} {v : View Col phi} {m : MoveDir}
    (hm : m = .stay) (hp : p' = p) : MoveOutcome T p dir v m p' := by
  subst hm; exact hp

/-! ## Section 2: Sharpness of `n >= 4` for Algorithm 1 (`n = 3, f = 1`) -/

/-- Strict live-robot perpetual exploration: every track position is visited infinitely often
by uncrashed robots. -/
def LivePerpetualExploration {T : Track} {Col : Type} {phi R : Nat}
    (cfgAt : Nat -> Config T Col phi R) : Prop :=
  forall (v : T.Pos) (t0 : Nat),
    exists t, t >= t0 /\ exists r : Fin R, (cfgAt t).crashed r = false /\ (cfgAt t).pos r = v

/-- Uncrashed `3`-node initial configuration for Algorithm 1 (`f = 1`): `F_0, S_0` on `1`, `B_0` on `0`. -/
def alg1N3InitCfg : Config (ringTrack 3 (by omega)) (Alg1Col 1) 1 3 where
  pos := fun r => if r.val = 1 then 0 else 1
  col := fun r => match r.val with
    | 0 => .F (Fin.mk 0 (by omega))
    | 1 => .B (Fin.mk 0 (by omega))
    | _ => .S (Fin.mk 0 (by omega))
  crashed := fun _ => false
  phase := fun _ => .look
  snapDir := fun _ => true
  snapView := fun _ => { selfCol := .F 0, here := fun _ => 0, left := fun _ _ => 0, right := fun _ _ => 0 }
  nextCol := fun _ => .F 0
  nextMove := fun _ => .stay

/-- First trap state on the `3`-node ring: `B_0` crashed on `0`, `F_0, S_0` at `2`. -/
def alg1N3TrapA : Config (ringTrack 3 (by omega)) (Alg1Col 1) 1 3 :=
  { alg1N3InitCfg with
    pos := fun r => if r.val = 1 then 0 else 2
    crashed := fun r => decide (r.val = 1) }

/-- Second trap state on the `3`-node ring: `B_0` crashed on `0`, `F_0, S_0` at `1`. -/
def alg1N3TrapB : Config (ringTrack 3 (by omega)) (Alg1Col 1) 1 3 :=
  { alg1N3InitCfg with crashed := fun r => decide (r.val = 1) }

private theorem alg1N3_init_to_A :
    FsyncStep (ringTrack 3 (by omega)) (alg1 1) 1 alg1N3InitCfg alg1N3TrapA := by
  refine SsyncStep.mk (fun _ => And.intro rfl rfl) (fun _ h => by cases h)
    (by decide) (fun _ => Exists.intro 0 (And.intro rfl rfl)) (fun r => ?_)
  rcases fin3_cases r with rfl | rfl | rfl
  . have hkeep : Not (alg1N3TrapA.crashed 0 = true \/ true = false) := fun h => by
      cases h with | inl hc => cases hc | inr ha => cases ha
    rw [ite_eq_right hkeep]; refine Exists.intro true (And.intro (by decide) ?_)
    right; refine And.intro ?_ (by decide)
    intro h; exact absurd (congrFun (congrFun h 0) (.B 0)) (by decide)
  . have hskip : alg1N3TrapA.crashed 1 = true \/ true = false := Or.inl rfl
    rw [ite_eq_left hskip]; exact And.intro rfl rfl
  . have hkeep : Not (alg1N3TrapA.crashed 2 = true \/ true = false) := fun h => by
      cases h with | inl hc => cases hc | inr ha => cases ha
    rw [ite_eq_right hkeep]; refine Exists.intro true (And.intro (by decide) ?_)
    right; refine And.intro ?_ (by decide)
    intro h; exact absurd (congrFun (congrFun h 0) (.B 0)) (by decide)

private theorem alg1N3_A_to_B :
    FsyncStep (ringTrack 3 (by omega)) (alg1 1) 1 alg1N3TrapA alg1N3TrapB := by
  refine SsyncStep.mk (fun _ => And.intro rfl rfl) (fun r hr => hr)
    (by decide) (fun _ => Exists.intro 0 (And.intro rfl rfl)) (fun r => ?_)
  rcases fin3_cases r with rfl | rfl | rfl
  . have hkeep : Not (alg1N3TrapB.crashed 0 = true \/ true = false) := fun h => by
      cases h with | inl hc => cases hc | inr ha => cases ha
    rw [ite_eq_right hkeep]; refine Exists.intro true (And.intro (by decide) ?_)
    right; refine And.intro ?_ (by decide)
    intro h; exact absurd (congrFun (congrFun h 0) (.B 0)) (by decide)
  . have hskip : alg1N3TrapB.crashed 1 = true \/ true = false := Or.inl rfl
    rw [ite_eq_left hskip]; exact And.intro rfl rfl
  . have hkeep : Not (alg1N3TrapB.crashed 2 = true \/ true = false) := fun h => by
      cases h with | inl hc => cases hc | inr ha => cases ha
    rw [ite_eq_right hkeep]; refine Exists.intro true (And.intro (by decide) ?_)
    right; refine And.intro ?_ (by decide)
    intro h; exact absurd (congrFun (congrFun h 0) (.B 0)) (by decide)

private theorem alg1N3_B_to_A :
    FsyncStep (ringTrack 3 (by omega)) (alg1 1) 1 alg1N3TrapB alg1N3TrapA := by
  refine SsyncStep.mk (fun _ => And.intro rfl rfl) (fun r hr => hr)
    (by decide) (fun _ => Exists.intro 0 (And.intro rfl rfl)) (fun r => ?_)
  rcases fin3_cases r with rfl | rfl | rfl
  . have hkeep : Not (alg1N3TrapA.crashed 0 = true \/ true = false) := fun h => by
      cases h with | inl hc => cases hc | inr ha => cases ha
    rw [ite_eq_right hkeep]; refine Exists.intro true (And.intro (by decide) ?_)
    right; refine And.intro ?_ (by decide)
    intro h; exact absurd (congrFun (congrFun h 0) (.B 0)) (by decide)
  . have hskip : alg1N3TrapA.crashed 1 = true \/ true = false := Or.inl rfl
    rw [ite_eq_left hskip]; exact And.intro rfl rfl
  . have hkeep : Not (alg1N3TrapA.crashed 2 = true \/ true = false) := fun h => by
      cases h with | inl hc => cases hc | inr ha => cases ha
    rw [ite_eq_right hkeep]; refine Exists.intro true (And.intro (by decide) ?_)
    right; refine And.intro ?_ (by decide)
    intro h; exact absurd (congrFun (congrFun h 0) (.B 0)) (by decide)

/-- **Sharpness of `n >= 4` for Algorithm 1:** On `n = 3` nodes with `f = 1`, there exists a fair
`FSYNC` execution from uncrashed `alg1N3InitCfg` in which `B_0` crashes on node `0` at step `0` and
all live robots (`F_0`, `S_0`) oscillate between `{1, 2}` forever, failing `LivePerpetualExploration`. -/
theorem alg1_n3_f1_fails :
    exists e : FairFsyncExec (ringTrack 3 (by omega)) (alg1 1) 1 alg1N3InitCfg,
      (forall t, 1 <= t -> forall r, (e.cfg t).crashed r = false ->
        (e.cfg t).pos r = 1 \/ (e.cfg t).pos r = 2) /\
      Not (LivePerpetualExploration e.cfg) := by
  let cfgs : Nat -> Config (ringTrack 3 (by omega)) (Alg1Col 1) 1 3
    | 0 => alg1N3InitCfg
    | t + 1 => if t % 2 = 0 then alg1N3TrapA else alg1N3TrapB
  have hsteps : forall t, FsyncStep (ringTrack 3 (by omega)) (alg1 1) 1 (cfgs t) (cfgs (t + 1)) := by
    intro t; cases t with
    | zero => exact alg1N3_init_to_A
    | succ t =>
      dsimp only [cfgs]
      by_cases hp : t % 2 = 0
      . rw [ite_eq_left hp, ite_eq_right (by omega : Not ((t + 1) % 2 = 0))]; exact alg1N3_A_to_B
      . rw [ite_eq_right hp, ite_eq_left (by omega : (t + 1) % 2 = 0)]; exact alg1N3_B_to_A
  let e : FairFsyncExec (ringTrack 3 (by omega)) (alg1 1) 1 alg1N3InitCfg :=
    { cfg := cfgs, init := rfl, steps := hsteps }
  refine Exists.intro e (And.intro ?_ ?_)
  . intro t ht r hnc; cases t with
    | zero => omega
    | succ t =>
      dsimp only [e, cfgs] at hnc |-
      by_cases hp : t % 2 = 0
      . rw [ite_eq_left hp] at hnc |-
        rcases fin3_cases r with rfl | rfl | rfl
        . exact Or.inr rfl
        . exact absurd hnc (by decide)
        . exact Or.inr rfl
      . rw [ite_eq_right hp] at hnc |-
        rcases fin3_cases r with rfl | rfl | rfl
        . exact Or.inl rfl
        . exact absurd hnc (by decide)
        . exact Or.inl rfl
  . intro hlive; cases hlive 0 1 with | intro t ht => cases ht.2 with | intro r hr =>
    cases t with
    | zero => exact absurd ht.1 (by omega)
    | succ t =>
      dsimp only [e, cfgs] at hr
      by_cases hp : t % 2 = 0
      . rw [ite_eq_left hp] at hr
        rcases fin3_cases r with rfl | rfl | rfl <;> revert hr <;> decide
      . rw [ite_eq_right hp] at hr
        rcases fin3_cases r with rfl | rfl | rfl <;> revert hr <;> decide

/-! ## Section 3: Repaired Lemma 7 Case 3-2 Witness (`n = 5, f = 3`) -/

/-- `n = 5, f = 3` initial `Gamma_0^b` configuration for the `Lemma 7 Case 3-2` witness:
`B_0` crashed on `0`, `S_1` crashed on `1`, and live `F_0, S_2, S_3` on `2`. -/
def lem7Case32Cfg0 : Config (ringTrack 5 (by omega)) (Alg1Col 3) 1 5 where
  pos := fun r => match r.val with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 2
  col := fun r => match r.val with
    | 0 => .F 0 | 1 => .B 0 | 2 => .S 0 | 3 => .S 1 | _ => .S 2
  crashed := fun r => match r.val with | 1 => true | 2 => true | _ => false
  phase := fun _ => .look
  snapDir := fun _ => true
  snapView := fun _ => { selfCol := .F 0, here := fun _ => 0, left := fun _ _ => 0, right := fun _ _ => 0 }
  nextCol := fun _ => .F 0
  nextMove := fun _ => .stay

/-- Post-step `1` configuration where `F_0` becomes `B_1` and crashes before Move on `2`, while
`S_2 -> S_1` and `S_3 -> S_2` shift on `2`. -/
def lem7Case32Cfg1 : Config (ringTrack 5 (by omega)) (Alg1Col 3) 1 5 :=
  { lem7Case32Cfg0 with
    col := fun r => match r.val with
      | 0 => .B 1 | 1 => .B 0 | 2 => .S 0 | 3 => .S 0 | _ => .S 1
    crashed := fun r => match r.val with | 0 => true | 1 => true | 2 => true | _ => false }

/-- Post-step `2` configuration where `S_1` observes `m = 1` (`B_1`) and promotes directly to
`F_2` (`Gamma_2^b`), while `S_2 -> S_1` stays on `2`. -/
def lem7Case32Cfg2 : Config (ringTrack 5 (by omega)) (Alg1Col 3) 1 5 :=
  { lem7Case32Cfg1 with
    col := fun r => match r.val with
      | 0 => .B 1 | 1 => .B 0 | 2 => .S 0 | 3 => .F 2 | _ => .S 0 }

private theorem lem7Case32_cfg0_legit : Legitimate 5 3 (by omega) lem7Case32Cfg0 := by
  refine Exists.intro (by decide) ?_
  refine And.intro (by decide) (And.intro ?_ (And.intro (Exists.intro 2 (Exists.intro true ?_))
    (And.intro ?_ (And.intro (Exists.intro 2 (And.intro ?_ ?_)) (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (by decide)))))))))
  . intro r i hcr hcol
    rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;> first | decide | (exfalso; revert hcr hcol; decide)
  . intro r hcr; rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hcr; decide) | exact Or.inl rfl
  . intro r hcr; rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hcr; decide) | exact Or.inr (Or.inl (by decide)) |
      exact Or.inl (Exists.intro 1 rfl) | exact Or.inl (Exists.intro 2 rfl)
  . intro r i hcr hcol
    rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;> first | decide | (exfalso; revert hcr hcol; decide)
  . intro r1 r2 i h1 h2 hc1 hc2
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin5_cases r1 with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert h1 hc1; decide) |
      (rcases fin5_cases r2 with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; revert h2 hc2; decide))
  . intro r1 r2 hc1 hc2
    rcases fin5_cases r1 with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hc1; decide) |
      (rcases fin5_cases r2 with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; revert hc2; decide))
  . intro r1 r2 hc1 hc2
    rcases fin5_cases r1 with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hc1; decide) |
      (rcases fin5_cases r2 with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; revert hc2; decide))
  . intro rF rS i hF hcF hS hcS
    rcases fin5_cases rF with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hF hcF; decide) |
      (rcases fin5_cases rS with rfl | rfl | rfl | rfl | rfl <;>
       rcases fin3_cases i with rfl | rfl | rfl <;> first | rfl | (exfalso; revert hS hcS; decide))
  . intro rB _ _ hB hcB _; rcases fin5_cases rB with rfl | rfl | rfl | rfl | rfl <;>
    exfalso <;> revert hB hcB <;> decide

private theorem lem7Case32_cfg2_legit : Legitimate 5 3 (by omega) lem7Case32Cfg2 := by
  refine Exists.intro (by decide) ?_
  refine And.intro (by decide) (And.intro ?_ (And.intro (Exists.intro 2 (Exists.intro true ?_))
    (And.intro ?_ (And.intro (Exists.intro 2 (And.intro ?_ ?_)) (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (by decide)))))))))
  . intro r i hcr hcol
    rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;> first | decide | (exfalso; revert hcr hcol; decide)
  . intro r hcr; rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hcr; decide) | exact Or.inl rfl
  . intro r hcr; rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hcr; decide) | exact Or.inr (Or.inl (by decide)) | exact Or.inl (Exists.intro 0 rfl)
  . intro r i hcr hcol
    rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;> first | decide | (exfalso; revert hcr hcol; decide)
  . intro r1 r2 i h1 h2 hc1 hc2
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin5_cases r1 with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert h1 hc1; decide) |
      (rcases fin5_cases r2 with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; revert h2 hc2; decide))
  . intro r1 r2 hc1 hc2
    rcases fin5_cases r1 with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hc1; decide) |
      (rcases fin5_cases r2 with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; revert hc2; decide))
  . intro r1 _ hc1 _; rcases fin5_cases r1 with rfl | rfl | rfl | rfl | rfl <;> exfalso <;> revert hc1 <;> decide
  . intro rF rS i hF hcF hS hcS
    rcases fin5_cases rF with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hF hcF; decide) |
      (rcases fin5_cases rS with rfl | rfl | rfl | rfl | rfl <;>
       rcases fin3_cases i with rfl | rfl | rfl <;> first | rfl | (exfalso; revert hS hcS; decide))
  . intro rB _ _ _ hcB; rcases fin5_cases rB with rfl | rfl | rfl | rfl | rfl <;> exfalso <;> revert hcB <;> decide

/-- **Lemma 7 Case 3-2 Witness (`n = 5, f = 3`):**
Exhibits the two-step `FsyncCycleStep` trace `lem7Case32Cfg0 -> lem7Case32Cfg1 -> lem7Case32Cfg2`:
1. `lem7Case32Cfg0` lies in `Gamma_0^b` (`GammaB 5 3 _ 0`).
2. After `F_0` writes `B_1` and crashes pre-Move while spares shift (`lem7Case32Cfg1`), spare `S_1`
   writes `F_2` (`lem7Case32Cfg2`), landing in `Gamma_2^b` (`GammaB 5 3 _ 2`) rather than
   `Gamma_1^b` (`Not (GammaB 5 3 _ 1)`).
3. Any `FairFsyncCycleExec` continuing from `lem7Case32Cfg2` recovers `Gamma_{m'}^{safe}` (`2 < m'`)
   by `lem7_gammaB_recovers`. -/
theorem lem7_case3_2_witness :
    GammaB 5 3 (by omega) 0 lem7Case32Cfg0 /\
    FsyncCycleStep (ringTrack 5 (by omega)) (alg1 3) 3 lem7Case32Cfg0 lem7Case32Cfg1 /\
    FsyncCycleStep (ringTrack 5 (by omega)) (alg1 3) 3 lem7Case32Cfg1 lem7Case32Cfg2 /\
    GammaB 5 3 (by omega) 2 lem7Case32Cfg2 /\
    Not (GammaB 5 3 (by omega) 1 lem7Case32Cfg2) /\
    forall {cfg0 : Config (ringTrack 5 (by omega)) (Alg1Col 3) 1 5}
        (e : FairFsyncCycleExec (ringTrack 5 (by omega)) (alg1 3) 3 cfg0) (t0 : Nat),
      e.cfg t0 = lem7Case32Cfg2 ->
      exists t m', t0 <= t /\ 2 < m' /\ GammaSafeLive 5 3 (by omega) m' (e.cfg t) := by
  have hgB0 : GammaB 5 3 (by omega) 0 lem7Case32Cfg0 := by
    refine And.intro lem7Case32_cfg0_legit (And.intro (by decide) (Exists.intro (by omega) (Exists.intro 0
      (And.intro rfl (And.intro rfl (And.intro ?_ (And.intro ?_ ?_)))))))
    . intro r i hcr hcol; rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin3_cases i with rfl | rfl | rfl <;> first | rfl | (revert hcr hcol; decide)
    . intro rB hcB; rcases fin5_cases rB with rfl | rfl | rfl | rfl | rfl <;>
      first | (revert hcB; decide) | exact And.intro rfl (fun d => by cases d <;> decide)
    . intro hno; exfalso; exact hno 1 rfl
  have hs01 : FsyncCycleStep (ringTrack 5 (by omega)) (alg1 3) 3 lem7Case32Cfg0 lem7Case32Cfg1 := by
    refine FsyncCycleStep.mk (fun _ => And.intro rfl rfl) ?_ (by decide) (fun r => ?_)
    . intro r hr; rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;> revert hr <;> decide
    . rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl
      . refine Exists.intro true (And.intro rfl (Or.inr (by decide)))
      . exact And.intro rfl rfl
      . exact And.intro rfl rfl
      . refine Exists.intro true (And.intro (by decide) ?_); refine moveOutcome_stay ?_ rfl; decide
      . refine Exists.intro true (And.intro (by decide) ?_); refine moveOutcome_stay ?_ rfl; decide
  have hs12 : FsyncCycleStep (ringTrack 5 (by omega)) (alg1 3) 3 lem7Case32Cfg1 lem7Case32Cfg2 := by
    refine FsyncCycleStep.mk (fun _ => And.intro rfl rfl) ?_ (by decide) (fun r => ?_)
    . intro r hr; rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;> revert hr <;> decide
    . rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl
      . exact And.intro rfl rfl
      . exact And.intro rfl rfl
      . exact And.intro rfl rfl
      . refine Exists.intro true (And.intro (by decide) ?_); refine moveOutcome_stay ?_ rfl; decide
      . refine Exists.intro true (And.intro (by decide) ?_); refine moveOutcome_stay ?_ rfl; decide
  have hgB2 : GammaB 5 3 (by omega) 2 lem7Case32Cfg2 := by
    refine And.intro lem7Case32_cfg2_legit (And.intro (by decide) (Exists.intro (by omega) (Exists.intro 3
      (And.intro rfl (And.intro rfl (And.intro ?_ (And.intro ?_ ?_)))))))
    . intro r i hcr hcol; rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin3_cases i with rfl | rfl | rfl <;> first | rfl | (revert hcr hcol; decide)
    . intro rB hcB; rcases fin5_cases rB with rfl | rfl | rfl | rfl | rfl <;> revert hcB <;> decide
    . intro _; decide
  have hnot1 : Not (GammaB 5 3 (by omega) 1 lem7Case32Cfg2) := by
    intro h; have heq := h.2.1; simp only [show globalM 3 5 lem7Case32Cfg2.col = 2 by decide] at heq; omega
  refine And.intro hgB0 (And.intro hs01 (And.intro hs12 (And.intro hgB2 (And.intro hnot1 ?_))))
  intro cfg0 e t0 heq; exact lem7_gammaB_recovers e t0 (by rw [heq]; exact hgB2)

/-! ## Section 4: Falsification of Naive `Theorem 14` Base Case (`k = 1, x = 2, phi = 2`) -/

private def bagHasAnyBool (b : ColorBag Bool) : Bool :=
  decide (0 < b false || 0 < b true)

private theorem bagHasAnyBool_iff (pos : Fin 2 -> Int) (col : Fin 2 -> Bool) (q : Int) :
    bagHasAnyBool (countAt 2 pos col q) = true <-> pos 0 = q \/ pos 1 = q := by
  simp only [bagHasAnyBool, decide_eq_true_eq, Bool.or_eq_true]
  rw [countAt_pos_iff, countAt_pos_iff]
  constructor
  . intro h; cases h with
    | inl hm => cases hm with | intro r hr =>
      rcases fin2_cases r with rfl | rfl; exact Or.inl hr.1; exact Or.inr hr.1
    | inr hm => cases hm with | intro r hr =>
      rcases fin2_cases r with rfl | rfl; exact Or.inl hr.1; exact Or.inr hr.1
  . intro h; rcases h with h0 | h1
    . cases hc : col 0
      . exact Or.inl (Exists.intro 0 (And.intro h0 hc))
      . exact Or.inr (Exists.intro 0 (And.intro h0 hc))
    . cases hc : col 1
      . exact Or.inl (Exists.intro 1 (And.intro h1 hc))
      . exact Or.inr (Exists.intro 1 (And.intro h1 hc))

private theorem bagHasAnyBool_eq_true {pos : Fin 2 -> Int} {col : Fin 2 -> Bool} {q : Int}
    (h : pos 0 = q \/ pos 1 = q) : bagHasAnyBool (countAt 2 pos col q) = true :=
  (bagHasAnyBool_iff pos col q).mpr h

private theorem bagHasAnyBool_eq_false {pos : Fin 2 -> Int} {col : Fin 2 -> Bool} {q : Int}
    (h : Not (pos 0 = q) /\ Not (pos 1 = q)) : bagHasAnyBool (countAt 2 pos col q) = false := by
  cases hb : bagHasAnyBool (countAt 2 pos col q)
  . rfl
  . exfalso; cases (bagHasAnyBool_iff pos col q).mp hb with | inl h0 => exact h.1 h0 | inr h1 => exact h.2 h1

/-- Equivariant `2`-robot, `phi = 2` line counterexample rule: move directly away from any visible
neighbor within distance `2`. -/
def moveAwayDecide (v : View Bool 2) : Prod Bool MoveDir :=
  let sawL := bagHasAnyBool (v.left 0) || bagHasAnyBool (v.left 1)
  let sawR := bagHasAnyBool (v.right 0) || bagHasAnyBool (v.right 1)
  (v.selfCol, if sawL && !sawR then .fwd else if sawR && !sawL then .bwd else .stay)

/-- Equivariant `Algo Bool 2` built from `moveAwayDecide`. -/
def moveAwayAlgo : Algo Bool 2 where
  decide := moveAwayDecide
  equivariant v := by
    dsimp only [moveAwayDecide, View.rev]
    refine And.intro rfl (fun _ => ?_)
    cases bagHasAnyBool (v.left 0) || bagHasAnyBool (v.left 1) <;>
    cases bagHasAnyBool (v.right 0) || bagHasAnyBool (v.right 1) <;> rfl

/-- Initial `2`-robot line configuration `(pos = (0, 1), col = (false, true))` with `phi = 2`. -/
def moveAwayInitCfg : Config lineTrack Bool 2 2 where
  pos := fun r => if r.val = 0 then 0 else 1
  col := fun r => decide (r.val != 0)
  crashed := fun _ => false
  phase := fun _ => .look
  snapDir := fun _ => true
  snapView := fun _ => { selfCol := false, here := fun _ => 0, left := fun _ _ => 0, right := fun _ _ => 0 }
  nextCol := fun _ => false
  nextMove := fun _ => .stay

private theorem countAt_01_zero (col : Fin 2 -> Bool) (q : Int) (hq0 : Not ((0 : Int) = q))
    (hq1 : Not ((1 : Int) = q)) (c : Bool) :
    countAt 2 (fun i : Fin 2 => if i.val = 0 then (0 : Int) else 1) col q c = 0 := by
  cases h : countAt 2 (fun i : Fin 2 => if i.val = 0 then (0 : Int) else 1) col q c with
  | zero => rfl
  | succ k =>
    exfalso
    have hp := (countAt_pos_iff _ _ _ _ _).mp (by rw [h]; exact Nat.zero_lt_succ k)
    cases hp with | intro j hj =>
    rcases fin2_cases j with rfl | rfl
    . exact hq0 hj.1
    . exact hq1 hj.1

private theorem moveAway_view_01 (col : Fin 2 -> Bool) (r : Fin 2) (d : Bool) :
    let pos0 : Fin 2 -> Int := fun i => if i.val = 0 then 0 else 1
    let v := viewAt lineTrack 2 2 pos0 col r d
    Not (v.left = v.right) /\
    ((r = 0 /\ d = true -> (moveAwayAlgo.decide v).2 = .bwd) /\
     (r = 0 /\ d = false -> (moveAwayAlgo.decide v).2 = .fwd) /\
     (r = 1 /\ d = true -> (moveAwayAlgo.decide v).2 = .fwd) /\
     (r = 1 /\ d = false -> (moveAwayAlgo.decide v).2 = .bwd)) := by
  intro pos0 v
  have hpos0 : pos0 0 = 0 := rfl
  have hpos1 : pos0 1 = 1 := rfl
  have hne : Not (v.left = v.right) := by
    intro heq
    have hc0 := congrFun (congrFun heq 0) (col (if r = 0 then 1 else 0))
    rcases fin2_cases r with rfl | rfl <;> cases d <;> simp only [v, viewAt, walk, lineTrack, lineMove] at hc0
    . have hpos : 0 < countAt 2 pos0 col 1 (col 1) :=
        (countAt_pos_iff _ _ _ _ _).mpr (Exists.intro 1 (And.intro hpos1 rfl))
      have hzero : countAt 2 pos0 col (-1) (col 1) = 0 := countAt_01_zero col (-1) (by omega) (by omega) (col 1)
      change countAt 2 pos0 col 1 (col 1) = countAt 2 pos0 col (-1) (col 1) at hc0
      rw [hzero] at hc0; omega
    . have hpos : 0 < countAt 2 pos0 col 1 (col 1) :=
        (countAt_pos_iff _ _ _ _ _).mpr (Exists.intro 1 (And.intro hpos1 rfl))
      have hzero : countAt 2 pos0 col (-1) (col 1) = 0 := countAt_01_zero col (-1) (by omega) (by omega) (col 1)
      change countAt 2 pos0 col (-1) (col 1) = countAt 2 pos0 col 1 (col 1) at hc0
      rw [hzero] at hc0; omega
    . have hpos : 0 < countAt 2 pos0 col 0 (col 0) :=
        (countAt_pos_iff _ _ _ _ _).mpr (Exists.intro 0 (And.intro hpos0 rfl))
      have hzero : countAt 2 pos0 col 2 (col 0) = 0 := countAt_01_zero col 2 (by omega) (by omega) (col 0)
      change countAt 2 pos0 col 2 (col 0) = countAt 2 pos0 col 0 (col 0) at hc0
      rw [hzero] at hc0; omega
    . have hpos : 0 < countAt 2 pos0 col 0 (col 0) :=
        (countAt_pos_iff _ _ _ _ _).mpr (Exists.intro 0 (And.intro hpos0 rfl))
      have hzero : countAt 2 pos0 col 2 (col 0) = 0 := countAt_01_zero col 2 (by omega) (by omega) (col 0)
      change countAt 2 pos0 col 0 (col 0) = countAt 2 pos0 col 2 (col 0) at hc0
      rw [hzero] at hc0; omega
  refine And.intro hne (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . intro h; dsimp only [v]; rw [h.1, h.2]
    simp only [moveAwayAlgo, moveAwayDecide, viewAt, walk, lineTrack, lineMove]
    have hL0 : bagHasAnyBool (countAt 2 pos0 col (-1)) = false := by
      exact bagHasAnyBool_eq_false (by simp [pos0])
    have hL1 : bagHasAnyBool (countAt 2 pos0 col (-2)) = false := by
      exact bagHasAnyBool_eq_false (by simp [pos0])
    have hR0 : bagHasAnyBool (countAt 2 pos0 col 1) = true := bagHasAnyBool_eq_true (Or.inr hpos1)
    change (if ((bagHasAnyBool (countAt 2 pos0 col (0 - 1)) || bagHasAnyBool (countAt 2 pos0 col (0 - 1 - 1))) &&
      !(bagHasAnyBool (countAt 2 pos0 col (0 + 1)) || bagHasAnyBool (countAt 2 pos0 col (0 + 1 + 1)))) then _
      else if ((bagHasAnyBool (countAt 2 pos0 col (0 + 1)) || bagHasAnyBool (countAt 2 pos0 col (0 + 1 + 1))) &&
      !(bagHasAnyBool (countAt 2 pos0 col (0 - 1)) || bagHasAnyBool (countAt 2 pos0 col (0 - 1 - 1)))) then _
      else _) = _
    rw [show (0 - 1 : Int) = -1 by rfl, show (-1 - 1 : Int) = -2 by rfl, show (0 + 1 : Int) = 1 by rfl]
    rw [hL0, hL1, hR0]; rfl
  . intro h; dsimp only [v]; rw [h.1, h.2]
    simp only [moveAwayAlgo, moveAwayDecide, viewAt, walk, lineTrack, lineMove]
    have hR0 : bagHasAnyBool (countAt 2 pos0 col 1) = true := bagHasAnyBool_eq_true (Or.inr hpos1)
    have hL0 : bagHasAnyBool (countAt 2 pos0 col (-1)) = false := bagHasAnyBool_eq_false (by simp [pos0])
    have hL1 : bagHasAnyBool (countAt 2 pos0 col (-2)) = false := bagHasAnyBool_eq_false (by simp [pos0])
    change (if ((bagHasAnyBool (countAt 2 pos0 col (0 + 1)) || bagHasAnyBool (countAt 2 pos0 col (0 + 1 + 1))) &&
      !(bagHasAnyBool (countAt 2 pos0 col (0 - 1)) || bagHasAnyBool (countAt 2 pos0 col (0 - 1 - 1)))) then _
      else _) = _
    rw [show (0 + 1 : Int) = 1 by rfl, show (0 - 1 : Int) = -1 by rfl, show (-1 - 1 : Int) = -2 by rfl]
    rw [hR0, hL0, hL1]; rfl
  . intro h; dsimp only [v]; rw [h.1, h.2]
    simp only [moveAwayAlgo, moveAwayDecide, viewAt, walk, lineTrack, lineMove]
    have hL0 : bagHasAnyBool (countAt 2 pos0 col 0) = true := bagHasAnyBool_eq_true (Or.inl hpos0)
    have hR0 : bagHasAnyBool (countAt 2 pos0 col 2) = false := bagHasAnyBool_eq_false (by simp [pos0])
    have hR1 : bagHasAnyBool (countAt 2 pos0 col 3) = false := bagHasAnyBool_eq_false (by simp [pos0])
    change (if ((bagHasAnyBool (countAt 2 pos0 col (1 - 1)) || bagHasAnyBool (countAt 2 pos0 col (1 - 1 - 1))) &&
      !(bagHasAnyBool (countAt 2 pos0 col (1 + 1)) || bagHasAnyBool (countAt 2 pos0 col (1 + 1 + 1)))) then _
      else _) = _
    rw [show (1 - 1 : Int) = 0 by rfl, show (1 + 1 : Int) = 2 by rfl, show (2 + 1 : Int) = 3 by rfl]
    rw [hL0, hR0, hR1]; rfl
  . intro h; dsimp only [v]; rw [h.1, h.2]
    simp only [moveAwayAlgo, moveAwayDecide, viewAt, walk, lineTrack, lineMove]
    have hR0 : bagHasAnyBool (countAt 2 pos0 col 0) = true := bagHasAnyBool_eq_true (Or.inl hpos0)
    have hL0 : bagHasAnyBool (countAt 2 pos0 col 2) = false := bagHasAnyBool_eq_false (by simp [pos0])
    have hL1 : bagHasAnyBool (countAt 2 pos0 col 3) = false := bagHasAnyBool_eq_false (by simp [pos0])
    change (if ((bagHasAnyBool (countAt 2 pos0 col (1 + 1)) || bagHasAnyBool (countAt 2 pos0 col (1 + 1 + 1))) &&
      !(bagHasAnyBool (countAt 2 pos0 col (1 - 1)) || bagHasAnyBool (countAt 2 pos0 col (1 - 1 - 1)))) then _
      else if ((bagHasAnyBool (countAt 2 pos0 col (1 - 1)) || bagHasAnyBool (countAt 2 pos0 col (1 - 1 - 1))) &&
      !(bagHasAnyBool (countAt 2 pos0 col (1 + 1)) || bagHasAnyBool (countAt 2 pos0 col (1 + 1 + 1)))) then _
      else _) = _
    rw [show (1 + 1 : Int) = 2 by rfl, show (2 + 1 : Int) = 3 by rfl, show (1 - 1 : Int) = 0 by rfl]
    rw [hL0, hL1, hR0]; rfl

/-- **Falsification of `Theorem 14` Proposition B Base Case (`m_0 = n_{k-1}`):**
At `k = 1, x = 2, phi = 2` (`Lemma 12` gives `n_0 = 2`), `ExactRobotLineBound .ssync 2 2 1 2` is
false: `moveAwayAlgo` from `moveAwayInitCfg` forces every fair `1`-crash `SSYNC` execution to visit
more than `2` line nodes (`Not (ExactRobotLineBound .ssync 2 2 1 2)`). -/
theorem thm14_propB_i0_false : Not (ExactRobotLineBound .ssync 2 2 1 2) := by
  intro hb
  cases hb moveAwayAlgo moveAwayInitCfg (fun _ => rfl) (fun _ => rfl) with | intro posAt hp =>
  cases hp.1 with | intro e he => cases hp.2 with | intro nodes hnds =>
  have hmem01 : forall t (r : Fin 2), (e.cfg t).pos r = 0 \/ (e.cfg t).pos r = 1 := by
    have hm0 : MemL (0 : Int) nodes := by have hm := hnds.2 0 0; rw [he 0, e.init] at hm; exact hm
    have hm1 : MemL (1 : Int) nodes := by have hm := hnds.2 0 1; rw [he 0, e.init] at hm; exact hm
    have hnd2 : NoDup [(0 : Int), 1] :=
      NoDup.cons (fun h => by simp at h) (NoDup.cons (fun h => by cases h) NoDup.nil)
    intro t r
    have hmz : MemL ((e.cfg t).pos r) nodes := by rw [<- he t]; exact hnds.2 t r
    by_cases hz01 : (e.cfg t).pos r = 0 \/ (e.cfg t).pos r = 1
    . exact hz01
    . exfalso
      have hnd3 : NoDup [(e.cfg t).pos r, 0, 1] := NoDup.cons (fun h => by
        rcases List.mem_cons.mp h with heq | h'
        . exact hz01 (Or.inl heq)
        . exact hz01 (Or.inr (List.mem_singleton.mp h'))) hnd2
      have hsub3 : forall w : Int, MemL w [(e.cfg t).pos r, 0, 1] -> MemL w nodes := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw'
        . exact hmz
        . rcases List.mem_cons.mp hw' with rfl | hw''
          . exact hm0
          . rw [List.mem_singleton.mp hw'']; exact hm1
      have hlen := noDup_length_le [(e.cfg t).pos r, 0, 1] nodes hnd3 hsub3
      simp at hlen; omega
  have hpos_fix : forall t : Nat, (e.cfg t).pos 0 = 0 /\ (e.cfg t).pos 1 = 1 := by
    intro t; induction t with
    | zero => rw [e.init]; exact And.intro rfl rfl
    | succ t ih =>
      have hs := e.steps t
      have hstep_stay : forall r : Fin 2, (e.cfg (t + 1)).pos r = (e.cfg t).pos r := by
        intro r; have hr := hs.step_rule r
        by_cases hskip : (e.cfg (t + 1)).crashed r = true \/ e.act t r = false
        . rw [ite_eq_left hskip] at hr; exact hr.1
        . exfalso; rw [ite_eq_right hskip] at hr; cases hr with | intro d hd =>
          have hp_eq : (e.cfg t).pos = fun i : Fin 2 => if i.val = 0 then (0 : Int) else 1 := funext fun i => by
            rcases fin2_cases i with rfl | rfl; exact ih.1; exact ih.2
          have hmv := hd.2; rw [hp_eq] at hmv
          have hvw := moveAway_view_01 (e.cfg t).col r d
          rcases fin2_cases r with rfl | rfl
          . cases d
            . rw [hvw.2.2.1 (And.intro rfl rfl)] at hmv; rcases hmv with hsym | hmov
              . exact hvw.1 hsym.1
              . have hbad : (e.cfg (t + 1)).pos 0 = (-1 : Int) := hmov.2
                rcases hmem01 (t + 1) 0 with h0 | h0 <;> rw [hbad] at h0 <;> cases h0
            . rw [hvw.2.1 (And.intro rfl rfl)] at hmv; rcases hmv with hsym | hmov
              . exact hvw.1 hsym.1
              . have hbad : (e.cfg (t + 1)).pos 0 = (-1 : Int) := hmov.2
                rcases hmem01 (t + 1) 0 with h0 | h0 <;> rw [hbad] at h0 <;> cases h0
          . cases d
            . rw [hvw.2.2.2.2 (And.intro rfl rfl)] at hmv; rcases hmv with hsym | hmov
              . exact hvw.1 hsym.1
              . have hbad : (e.cfg (t + 1)).pos 1 = (2 : Int) := hmov.2
                rcases hmem01 (t + 1) 1 with h0 | h0 <;> rw [hbad] at h0 <;> cases h0
            . rw [hvw.2.2.2.1 (And.intro rfl rfl)] at hmv; rcases hmv with hsym | hmov
              . exact hvw.1 hsym.1
              . have hbad : (e.cfg (t + 1)).pos 1 = (2 : Int) := hmov.2
                rcases hmem01 (t + 1) 1 with h0 | h0 <;> rw [hbad] at h0 <;> cases h0
      exact And.intro ((hstep_stay 0).trans ih.1) ((hstep_stay 1).trans ih.2)
  have hex_live : exists r : Fin 2, forall t, (e.cfg t).crashed r = false := by
    by_cases hc0 : exists t0, (e.cfg t0).crashed 0 = true
    . cases hc0 with | intro t0 ht0 =>
      refine Exists.intro 1 (fun t1 => ?_)
      cases h1 : (e.cfg t1).crashed 1
      . exact rfl
      . exfalso
        have hcrashed_mono : forall a b, a <= b -> forall r, (e.cfg a).crashed r = true ->
            (e.cfg b).crashed r = true := by
          intro a b hab r ha; induction hab with
          | refl => exact ha
          | step _ ih => exact (e.steps _).crashed_mono r ih
        have hb0 : (e.cfg (t0 + t1 + 1)).crashed (Fin.mk 0 (by omega)) = true :=
          hcrashed_mono t0 (t0 + t1 + 1) (by omega) 0 ht0
        have hb1 : (e.cfg (t0 + t1 + 1)).crashed (Fin.mk 1 (by omega)) = true :=
          hcrashed_mono t1 (t0 + t1 + 1) (by omega) 1 h1
        have hbd := (e.steps (t0 + t1)).crashed_bound
        dsimp only [numCrashed, numCrashedAux] at hbd; rw [hb0, hb1] at hbd; simp at hbd
    . refine Exists.intro 0 (fun t => ?_)
      cases h : (e.cfg t).crashed 0
      . rfl
      . exact absurd (Exists.intro t h) hc0
  cases hex_live with | intro r hlive =>
  cases e.fair r 0 with | intro t ht =>
  have hact : e.act t r = true := by
    cases ht.2 with | inl ha => exact ha | inr hc => rw [hlive (t + 1)] at hc; cases hc
  have hkeep : Not ((e.cfg (t + 1)).crashed r = true \/ e.act t r = false) := fun hor =>
    match hor with | Or.inl hc => by rw [hlive (t + 1)] at hc; cases hc | Or.inr ha => by rw [hact] at ha; cases ha
  have hs := (e.steps t).step_rule r; rw [ite_eq_right hkeep] at hs
  cases hs with | intro d hd =>
  have hp_eq : (e.cfg t).pos = fun i : Fin 2 => if i.val = 0 then (0 : Int) else 1 := funext fun i => by
    rcases fin2_cases i with rfl | rfl; exact (hpos_fix t).1; exact (hpos_fix t).2
  have hmv := hd.2; rw [hp_eq] at hmv
  have hvw := moveAway_view_01 (e.cfg t).col r d
  rcases fin2_cases r with rfl | rfl
  . cases d
    . rw [hvw.2.2.1 (And.intro rfl rfl)] at hmv; rcases hmv with hsym | hmov
      . exact hvw.1 hsym.1
      . have hbad : (e.cfg (t + 1)).pos 0 = (-1 : Int) := hmov.2
        rcases hmem01 (t + 1) 0 with h0 | h0 <;> rw [hbad] at h0 <;> cases h0
    . rw [hvw.2.1 (And.intro rfl rfl)] at hmv; rcases hmv with hsym | hmov
      . exact hvw.1 hsym.1
      . have hbad : (e.cfg (t + 1)).pos 0 = (-1 : Int) := hmov.2
        rcases hmem01 (t + 1) 0 with h0 | h0 <;> rw [hbad] at h0 <;> cases h0
  . cases d
    . rw [hvw.2.2.2.2 (And.intro rfl rfl)] at hmv; rcases hmv with hsym | hmov
      . exact hvw.1 hsym.1
      . have hbad : (e.cfg (t + 1)).pos 1 = (2 : Int) := hmov.2
        rcases hmem01 (t + 1) 1 with h0 | h0 <;> rw [hbad] at h0 <;> cases h0
    . rw [hvw.2.2.2.1 (And.intro rfl rfl)] at hmv; rcases hmv with hsym | hmov
      . exact hvw.1 hsym.1
      . have hbad : (e.cfg (t + 1)).pos 1 = (2 : Int) := hmov.2
        rcases hmem01 (t + 1) 1 with h0 | h0 <;> rw [hbad] at h0 <;> cases h0

/-- Explicit `5`-node (`{-2, -1, 0, 1, 2}`) `1`-crash `FairSsyncExec` trace for `moveAwayAlgo`. -/
theorem thm14_five_node_trace :
    exists e : FairSsyncExec lineTrack moveAwayAlgo 1 moveAwayInitCfg,
      (e.cfg 0).pos 0 = 0 /\ (e.cfg 0).pos 1 = 1 /\
      (e.cfg 1).pos 0 = -1 /\ (e.cfg 2).pos 0 = -2 /\ (e.cfg 2).pos 1 = 2 := by
  let cfg1 : Config lineTrack Bool 2 2 :=
    { moveAwayInitCfg with pos := fun r => if r.val = 0 then -1 else 1 }
  let cfg2 : Config lineTrack Bool 2 2 :=
    { moveAwayInitCfg with pos := fun r => if r.val = 0 then -2 else 2 }
  let cfg3 : Config lineTrack Bool 2 2 :=
    { cfg2 with crashed := fun r => decide (r.val = 0) }
  let cfgs : Nat -> Config lineTrack Bool 2 2
    | 0 => moveAwayInitCfg | 1 => cfg1 | 2 => cfg2 | _ => cfg3
  let acts : Nat -> Fin 2 -> Bool
    | 0 => fun r => decide (r.val = 0)
    | 1 => fun _ => true
    | _ => fun r => decide (r.val = 1)
  have hs01 : SsyncStep lineTrack moveAwayAlgo 1 (acts 0) moveAwayInitCfg cfg1 := by
    refine SsyncStep.mk (fun _ => And.intro rfl rfl) (fun _ h => by cases h)
      (by decide) (fun _ => Exists.intro 0 (And.intro rfl rfl)) (fun r => ?_)
    rcases fin2_cases r with rfl | rfl
    . rw [ite_eq_right (fun h => by cases h with | inl hc => cases hc | inr ha => cases ha)]
      refine Exists.intro true (And.intro rfl ?_)
      have hvw := moveAway_view_01 moveAwayInitCfg.col 0 true
      have hpeq : moveAwayInitCfg.pos = fun i : Fin 2 => if i.val = 0 then (0 : Int) else 1 := rfl
      rw [hpeq]
      change MoveOutcome lineTrack 0 true (viewAt lineTrack 2 2 (fun i : Fin 2 => if i.val = 0 then (0 : Int) else 1)
        moveAwayInitCfg.col 0 true) _ (-1)
      rw [hvw.2.1 (And.intro rfl rfl)]; exact Or.inr (And.intro hvw.1 rfl)
    . have hskip : cfg1.crashed 1 = true \/ acts 0 1 = false := Or.inr rfl
      rw [ite_eq_left hskip]; exact And.intro rfl rfl
  have hs12 : SsyncStep lineTrack moveAwayAlgo 1 (acts 1) cfg1 cfg2 := by
    refine SsyncStep.mk (fun _ => And.intro rfl rfl) (fun _ h => by cases h)
      (by decide) (fun _ => Exists.intro 0 (And.intro rfl rfl)) (fun r => ?_)
    rcases fin2_cases r with rfl | rfl
    . rw [ite_eq_right (fun h => by cases h with | inl hc => cases hc | inr ha => cases ha)]
      refine Exists.intro true (And.intro rfl ?_)
      have hnd : Not ((viewAt lineTrack 2 2 cfg1.pos cfg1.col 0 true).left =
          (viewAt lineTrack 2 2 cfg1.pos cfg1.col 0 true).right) := by
        intro h; have hc := congrFun (congrFun h 1) true
        simp only [viewAt, walk, lineTrack, lineMove] at hc
        have hp : 0 < countAt 2 cfg1.pos cfg1.col 1 true :=
          (countAt_pos_iff _ _ _ _ _).mpr (Exists.intro 1 (And.intro rfl rfl))
        have hz : countAt 2 cfg1.pos cfg1.col (-3) true = 0 := by
          cases h0 : countAt 2 cfg1.pos cfg1.col (-3) true; rfl
          have hq := (countAt_pos_iff _ _ _ _ _).mp (by rw [h0]; exact Nat.zero_lt_succ _)
          cases hq with | intro j hj => rcases fin2_cases j with rfl | rfl <;> simp [cfg1] at hj
        change countAt 2 cfg1.pos cfg1.col (-3) true = countAt 2 cfg1.pos cfg1.col 1 true at hc
        rw [hz] at hc; omega
      have hdec : (moveAwayAlgo.decide (viewAt lineTrack 2 2 cfg1.pos cfg1.col 0 true)).2 = .bwd := by
        simp only [moveAwayAlgo, moveAwayDecide, viewAt, walk, lineTrack, lineMove]
        have hf1 : bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (-2)) = false := by
          exact bagHasAnyBool_eq_false (by simp [cfg1])
        have hf2 : bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (-3)) = false := by
          exact bagHasAnyBool_eq_false (by simp [cfg1])
        have hf3 : bagHasAnyBool (countAt 2 cfg1.pos cfg1.col 0) = false := by
          exact bagHasAnyBool_eq_false (by simp [cfg1])
        have ht : bagHasAnyBool (countAt 2 cfg1.pos cfg1.col 1) = true := bagHasAnyBool_eq_true (Or.inr rfl)
        change (if ((bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (-1 - 1)) ||
          bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (-1 - 1 - 1))) &&
          !(bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (-1 + 1)) ||
            bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (-1 + 1 + 1)))) then _
          else if ((bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (-1 + 1)) ||
            bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (-1 + 1 + 1))) &&
            !(bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (-1 - 1)) ||
              bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (-1 - 1 - 1)))) then _ else _) = _
        rw [show (-1 - 1 : Int) = -2 by rfl, show (-2 - 1 : Int) = -3 by rfl,
            show (-1 + 1 : Int) = 0 by rfl, show (0 + 1 : Int) = 1 by rfl]
        rw [hf1, hf2, hf3, ht]; rfl
      rw [hdec]; exact Or.inr (And.intro hnd rfl)
    . rw [ite_eq_right (fun h => by cases h with | inl hc => cases hc | inr ha => cases ha)]
      refine Exists.intro true (And.intro rfl ?_)
      have hnd : Not ((viewAt lineTrack 2 2 cfg1.pos cfg1.col 1 true).left =
          (viewAt lineTrack 2 2 cfg1.pos cfg1.col 1 true).right) := by
        intro h; have hc := congrFun (congrFun h 1) false
        simp only [viewAt, walk, lineTrack, lineMove] at hc
        have hp : 0 < countAt 2 cfg1.pos cfg1.col (-1) false :=
          (countAt_pos_iff _ _ _ _ _).mpr (Exists.intro 0 (And.intro rfl rfl))
        have hz : countAt 2 cfg1.pos cfg1.col 3 false = 0 := by
          cases h0 : countAt 2 cfg1.pos cfg1.col 3 false; rfl
          have hq := (countAt_pos_iff _ _ _ _ _).mp (by rw [h0]; exact Nat.zero_lt_succ _)
          cases hq with | intro j hj => rcases fin2_cases j with rfl | rfl <;> simp [cfg1] at hj
        change countAt 2 cfg1.pos cfg1.col (-1) false = countAt 2 cfg1.pos cfg1.col 3 false at hc
        rw [hz] at hc; omega
      have hdec : (moveAwayAlgo.decide (viewAt lineTrack 2 2 cfg1.pos cfg1.col 1 true)).2 = .fwd := by
        simp only [moveAwayAlgo, moveAwayDecide, viewAt, walk, lineTrack, lineMove]
        have hf1 : bagHasAnyBool (countAt 2 cfg1.pos cfg1.col 0) = false := bagHasAnyBool_eq_false (by simp [cfg1])
        have ht : bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (-1)) = true := bagHasAnyBool_eq_true (Or.inl rfl)
        have hf2 : bagHasAnyBool (countAt 2 cfg1.pos cfg1.col 2) = false := bagHasAnyBool_eq_false (by simp [cfg1])
        have hf3 : bagHasAnyBool (countAt 2 cfg1.pos cfg1.col 3) = false := bagHasAnyBool_eq_false (by simp [cfg1])
        change (if ((bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (1 - 1)) ||
          bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (1 - 1 - 1))) &&
          !(bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (1 + 1)) ||
            bagHasAnyBool (countAt 2 cfg1.pos cfg1.col (1 + 1 + 1)))) then _ else _) = _
        rw [show (1 - 1 : Int) = 0 by rfl, show (0 - 1 : Int) = -1 by rfl,
            show (1 + 1 : Int) = 2 by rfl, show (2 + 1 : Int) = 3 by rfl]
        rw [hf1, ht, hf2, hf3]; rfl
      rw [hdec]; exact Or.inr (And.intro hnd rfl)
  have hs_stay : forall c : Config lineTrack Bool 2 2,
      c.pos = cfg2.pos -> c.col = cfg2.col -> (forall r, c.phase r = .look) ->
      (forall r, c.crashed r = true -> cfg3.crashed r = true) ->
      SsyncStep lineTrack moveAwayAlgo 1 (acts 2) c cfg3 := by
    intro c hpos hcol hph hcr
    refine SsyncStep.mk (fun r => And.intro (hph r) rfl) hcr (by decide)
      (fun _ => Exists.intro 1 (And.intro rfl rfl)) (fun r => ?_)
    rcases fin2_cases r with rfl | rfl
    . have hskip : cfg3.crashed 0 = true \/ acts 2 0 = false := Or.inl rfl
      rw [ite_eq_left hskip]; exact And.intro (by rw [hpos]) (by rw [hcol])
    . rw [ite_eq_right (fun h => by cases h with | inl hc => cases hc | inr ha => cases ha)]
      refine Exists.intro true ?_
      have hp1 : c.pos 1 = 2 := by rw [hpos]; rfl
      have hc1 : c.col 1 = true := by rw [hcol]; rfl
      have hdec : moveAwayAlgo.decide (viewAt lineTrack 2 2 c.pos c.col 1 true) = (true, .stay) := by
        simp only [moveAwayAlgo, moveAwayDecide, viewAt, walk, lineTrack, lineMove]
        rw [hp1, hc1, hpos]
        have hf0 : bagHasAnyBool (countAt 2 cfg2.pos c.col 1) = false := bagHasAnyBool_eq_false (by simp [cfg2])
        have hf1 : bagHasAnyBool (countAt 2 cfg2.pos c.col 0) = false := bagHasAnyBool_eq_false (by simp [cfg2])
        have hf2 : bagHasAnyBool (countAt 2 cfg2.pos c.col 3) = false := bagHasAnyBool_eq_false (by simp [cfg2])
        have hf3 : bagHasAnyBool (countAt 2 cfg2.pos c.col 4) = false := bagHasAnyBool_eq_false (by simp [cfg2])
        change (_, if ((bagHasAnyBool (countAt 2 cfg2.pos c.col (2 - 1)) ||
          bagHasAnyBool (countAt 2 cfg2.pos c.col (2 - 1 - 1))) &&
          !(bagHasAnyBool (countAt 2 cfg2.pos c.col (2 + 1)) ||
            bagHasAnyBool (countAt 2 cfg2.pos c.col (2 + 1 + 1)))) then _
          else if ((bagHasAnyBool (countAt 2 cfg2.pos c.col (2 + 1)) ||
            bagHasAnyBool (countAt 2 cfg2.pos c.col (2 + 1 + 1))) &&
            !(bagHasAnyBool (countAt 2 cfg2.pos c.col (2 - 1)) ||
              bagHasAnyBool (countAt 2 cfg2.pos c.col (2 - 1 - 1)))) then _ else _) = _
        rw [show (2 - 1 : Int) = 1 by rfl, show (1 - 1 : Int) = 0 by rfl,
            show (2 + 1 : Int) = 3 by rfl, show (3 + 1 : Int) = 4 by rfl]
        rw [hf0, hf1, hf2, hf3]; rfl
      refine And.intro (by rw [hdec]; rfl) (by rw [hdec]; exact hp1.symm)
  have hsteps : forall t, SsyncStep lineTrack moveAwayAlgo 1 (acts t) (cfgs t) (cfgs (t + 1)) := by
    intro t; match t with
    | 0 => exact hs01
    | 1 => exact hs12
    | 2 => exact hs_stay cfg2 rfl rfl (fun _ => rfl) (fun _ h => by cases h)
    | k + 3 => exact hs_stay cfg3 rfl rfl (fun _ => rfl) (fun _ h => h)
  have hfair : forall r t0, exists t, t >= t0 /\ (acts t r = true \/ (cfgs (t + 1)).crashed r = true) := by
    intro r t0; refine Exists.intro (t0 + 2) (And.intro (by omega) ?_)
    rcases fin2_cases r with rfl | rfl
    . right; rfl
    . left; exact rfl
  exact Exists.intro (FairSsyncExec.mk cfgs acts rfl hsteps hfair) (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl rfl))))

/-! ## Section 5: `2r2c` `n = 4` Symmetry Trap and Positive Step Checks -/

/-- `n = 4, phi = 2` initial configuration for `base2r2c`: robot `0` (`false`) at `0`, robot `1` (`true`) at `1`. -/
def base2r2cN4Cfg0 : Config (ringTrack 4 (by omega)) Bool 2 2 where
  pos := fun r => if r.val = 0 then 0 else 1
  col := fun r => decide (r.val != 0)
  crashed := fun _ => false
  phase := fun _ => .look
  snapDir := fun _ => true
  snapView := fun _ => { selfCol := false, here := fun _ => 0, left := fun _ _ => 0, right := fun _ _ => 0 }
  nextCol := fun _ => false
  nextMove := fun _ => .stay

/-- Antipodal symmetry-trap configuration on `n = 4`: `r_0` at `0`, `r_1` at `2`. -/
def base2r2cN4Cfg1 : Config (ringTrack 4 (by omega)) Bool 2 2 :=
  { base2r2cN4Cfg0 with pos := fun r => if r.val = 0 then 0 else 2 }

private theorem base2r2cN4_step_0_1 :
    FsyncStep (ringTrack 4 (by omega)) (base2r2c 2 (by omega)) 0 base2r2cN4Cfg0 base2r2cN4Cfg1 := by
  refine SsyncStep.mk (fun _ => And.intro rfl rfl) (fun _ h => by cases h)
    (by decide) (fun _ => Exists.intro 0 (And.intro rfl rfl)) (fun r => ?_)
  rcases fin2_cases r with rfl | rfl
  . rw [ite_eq_right (fun h => by cases h with | inl hc => cases hc | inr ha => cases ha)]
    refine Exists.intro true (And.intro (by decide) ?_); refine moveOutcome_stay ?_ rfl; decide
  . rw [ite_eq_right (fun h => by cases h with | inl hc => cases hc | inr ha => cases ha)]
    refine Exists.intro true (And.intro (by decide) ?_)
    right; refine And.intro ?_ (by decide)
    intro h; exact absurd (congrFun (congrFun h 0) false) (by decide)

private theorem base2r2cN4_step_1_1 :
    FsyncStep (ringTrack 4 (by omega)) (base2r2c 2 (by omega)) 0 base2r2cN4Cfg1 base2r2cN4Cfg1 := by
  refine SsyncStep.mk (fun _ => And.intro rfl rfl) (fun _ h => by cases h)
    (by decide) (fun _ => Exists.intro 0 (And.intro rfl rfl)) (fun r => ?_)
  rcases fin2_cases r with rfl | rfl <;>
  . rw [ite_eq_right (fun h => by cases h with | inl hc => cases hc | inr ha => cases ha)]
    refine Exists.intro true (And.intro (by decide) ?_); refine moveOutcome_stay ?_ rfl; decide

/-- **Sharpness of `n >= 5` for `2r2c`:** On `n = 4` with `phi = 2`, `base2r2c` moves `r_1` to `2` in
step `0`, hitting the antipodal configuration `(0, 2)` where both views are symmetric forever and
node `3` is never visited (failing `SolvesFrom` in `FSYNC`, `SSYNC`, and `ASYNC`). -/
theorem base2r2c_n4_sym_hit :
    Not (SolvesFrom (ringTrack 4 (by omega)) .fsync (base2r2c 2 (by omega)) 0 base2r2cN4Cfg0) /\
    Not (SolvesFrom (ringTrack 4 (by omega)) .ssync (base2r2c 2 (by omega)) 0 base2r2cN4Cfg0) /\
    Not (SolvesFrom (ringTrack 4 (by omega)) .async (base2r2c 2 (by omega)) 0 base2r2cN4Cfg0) := by
  let cfgs : Nat -> Config (ringTrack 4 (by omega)) Bool 2 2 :=
    fun t => if t = 0 then base2r2cN4Cfg0 else base2r2cN4Cfg1
  have hsteps : forall t, FsyncStep (ringTrack 4 (by omega)) (base2r2c 2 (by omega)) 0 (cfgs t) (cfgs (t + 1)) := by
    intro t; cases t with
    | zero => exact base2r2cN4_step_0_1
    | succ k => simp only [cfgs, Nat.succ_ne_zero, ite_false]; exact base2r2cN4_step_1_1
  let ef : FairFsyncExec (ringTrack 4 (by omega)) (base2r2c 2 (by omega)) 0 base2r2cN4Cfg0 :=
    { cfg := cfgs, init := rfl, steps := hsteps }
  let es : FairSsyncExec (ringTrack 4 (by omega)) (base2r2c 2 (by omega)) 0 base2r2cN4Cfg0 :=
    { cfg := cfgs, act := fun _ _ => true, init := rfl, steps := hsteps,
      fair := fun r t0 => Exists.intro t0 (And.intro (Nat.le_refl t0) (Or.inl rfl)) }
  have hno3 : forall t r, Not ((cfgs t).pos r = (3 : Fin 4)) := by
    intro t r; cases t with
    | zero => dsimp only [cfgs]; rcases fin2_cases r with rfl | rfl <;> decide
    | succ k => simp only [cfgs, Nat.succ_ne_zero, ite_false]; rcases fin2_cases r with rfl | rfl <;> decide
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro hf; cases hf.2.2 _ (Exists.intro ef (fun _ => rfl)) 3 0 with | intro t ht =>
    cases ht.2 with | intro r hr => exact hno3 t r hr
  . intro hs; cases hs.2.2 _ (Exists.intro es (fun _ => rfl)) 3 0 with | intro t ht =>
    cases ht.2 with | intro r hr => exact hno3 t r hr
  . intro ha; cases fairSsync_to_fairAsync es with | intro ea hea =>
    cases ha.2.2 _ (Exists.intro ea (fun _ => rfl)) 3 0 with | intro s hs =>
    cases hs.2 with | intro r hr =>
    dsimp only at hr
    have hrem : s = 3 * (s / 3) \/ s = 3 * (s / 3) + 1 \/ s = 3 * (s / 3) + 2 := by omega
    rcases hrem with h0 | h1 | h2
    . rw [h0, (hea (s / 3)).1] at hr; exact hno3 (s / 3) r hr
    . rw [h1, (hea (s / 3)).2.1] at hr; exact hno3 (s / 3) r hr
    . rw [h2, (hea (s / 3)).2.2] at hr; exact hno3 (s / 3) r hr

/-- Concrete `alg1` `n = 4, f = 1` first step check paired with `thm10_alg1_solves`. -/
theorem alg1_n4_f1_step_and_solves :
    let cfg0 := alg1InitCfg 4 1 (by omega) 0 true
    let cfg1 : Config (ringTrack 4 (by omega)) (Alg1Col 1) 1 3 :=
      { cfg0 with pos := fun r => match r.val with | 0 => 3 | 1 => 0 | _ => 3 }
    FsyncCycleStep (ringTrack 4 (by omega)) (alg1 1) 1 cfg0 cfg1 /\
    SolvesFrom (ringTrack 4 (by omega)) .fsync (alg1 1) 1 cfg0 := by
  intro cfg0 cfg1
  refine And.intro ?_ (thm10_alg1_solves 4 1 (by omega) 0 true)
  refine FsyncCycleStep.mk (fun _ => And.intro rfl rfl) (fun _ h => by cases h) (by decide) (fun r => ?_)
  rcases fin3_cases r with rfl | rfl | rfl
  . refine Exists.intro true (And.intro (by decide) ?_)
    rw [show ((alg1 1).decide (viewAt (ringTrack 4 (by omega)) 1 3 cfg0.pos cfg0.col 0 true)).2 = .bwd by decide]
    right; refine And.intro ?_ (by decide)
    intro h; exact absurd (congrFun (congrFun h 0) (.B 0)) (by decide)
  . refine Exists.intro true (And.intro (by decide) ?_)
    rw [show ((alg1 1).decide (viewAt (ringTrack 4 (by omega)) 1 3 cfg0.pos cfg0.col 1 true)).2 = .bwd by decide]
    right; refine And.intro ?_ (by decide)
    intro h; exact absurd (congrFun (congrFun h 0) (.F 0)) (by decide)
  . refine Exists.intro true (And.intro (by decide) ?_)
    rw [show ((alg1 1).decide (viewAt (ringTrack 4 (by omega)) 1 3 cfg0.pos cfg0.col 2 true)).2 = .bwd by decide]
    right; refine And.intro ?_ (by decide)
    intro h; exact absurd (congrFun (congrFun h 0) (.B 0)) (by decide)

/-- Concrete `base3r2c` `n = 3` first step check paired with `thm11_phi1_async`. -/
theorem base3r2c_n3_step_and_solves :
    let cfg0 := base3r2cInitCfg 3 (by omega) 0 true
    let cfg1 : Config (ringTrack 3 (by omega)) Bool 1 3 :=
      { cfg0 with
        pos := fun r => if r.val = 0 then 1 else if r.val = 1 then 0 else 1
        col := fun r => if r.val = 0 then true else if r.val = 1 then true else false }
    FsyncStep (ringTrack 3 (by omega)) base3r2c 0 cfg0 cfg1 /\
    SolvesFrom (ringTrack 3 (by omega)) .async (groupAlgo 0 base3r2c base3r2c_sym_stay) 0
      (groupInitCfg 0 (by omega) cfg0) := by
  intro cfg0 cfg1
  refine And.intro ?_ (thm11_phi1_async 3 0 (by omega) 0 true)
  refine SsyncStep.mk (fun _ => And.intro rfl rfl) (fun _ h => by cases h)
    (by decide) (fun _ => Exists.intro 0 (And.intro rfl rfl)) (fun r => ?_)
  rcases fin3_cases r with rfl | rfl | rfl
  . rw [ite_eq_right (fun h => by cases h with | inl hc => cases hc | inr ha => cases ha)]
    refine Exists.intro true (And.intro (by decide) ?_)
    right; refine And.intro ?_ (by decide)
    intro h; exact absurd (congrFun (congrFun h 0) false) (by decide)
  . rw [ite_eq_right (fun h => by cases h with | inl hc => cases hc | inr ha => cases ha)]
    refine Exists.intro true (And.intro (by decide) ?_); refine moveOutcome_stay ?_ rfl; decide
  . rw [ite_eq_right (fun h => by cases h with | inl hc => cases hc | inr ha => cases ha)]
    refine Exists.intro true (And.intro (by decide) ?_); refine moveOutcome_stay ?_ rfl; decide

/-- Concrete `base2r2c` `n = 5, phi = 2` first step check paired with `thm11_phi_ge2_async`. -/
theorem base2r2c_n5_step_and_solves :
    let cfg0 := base2r2cInitCfg 5 2 (by omega) 0 true
    let cfg1 : Config (ringTrack 5 (by omega)) Bool 2 2 :=
      { cfg0 with pos := fun r => if r.val = 0 then 0 else 2 }
    FsyncStep (ringTrack 5 (by omega)) (base2r2c 2 (by omega)) 0 cfg0 cfg1 /\
    SolvesFrom (ringTrack 5 (by omega)) .async
      (groupAlgo 0 (base2r2c 2 (by omega)) (base2r2c_sym_stay 2 (by omega))) 0
      (groupInitCfg 0 (by omega) cfg0) := by
  intro cfg0 cfg1
  refine And.intro ?_ (thm11_phi_ge2_async 5 0 2 (by omega) (by omega) 0 true)
  refine SsyncStep.mk (fun _ => And.intro rfl rfl) (fun _ h => by cases h)
    (by decide) (fun _ => Exists.intro 0 (And.intro rfl rfl)) (fun r => ?_)
  rcases fin2_cases r with rfl | rfl
  . rw [ite_eq_right (fun h => by cases h with | inl hc => cases hc | inr ha => cases ha)]
    refine Exists.intro true (And.intro (by decide) ?_); refine moveOutcome_stay ?_ rfl; decide
  . rw [ite_eq_right (fun h => by cases h with | inl hc => cases hc | inr ha => cases ha)]
    refine Exists.intro true (And.intro (by decide) ?_)
    rw [show ((base2r2c 2 (by omega)).decide (viewAt (ringTrack 5 (by omega)) 2 2 cfg0.pos cfg0.col 1 true)).2 =
      .fwd by decide]
    right; refine And.intro ?_ (by decide)
    intro h; exact absurd (congrFun (congrFun h 0) false) (by decide)

end PNP.OoshitaKE25
