/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.OoshitaKE25FaultTolerantExplorationCore

/-!
# Crash-Tolerant Ring Exploration: Preservation, Recovery, and Theorem 10

This module completes the FSYNC verification of Algorithm 1 on `4 <= n` ring nodes with `f + 2`
robots (`<= f` crashes), building on `PNP.OoshitaKE25FaultTolerantExplorationCore`:

1. **Transition Evaluators and Spare-Slot Budget Maintenance:**
   - Evaluators `eval_F1`, `eval_F2`, `eval_B1`, `eval_B2`, `eval_B_idle`, budget preservation
     `budget_stay` and `budget_shift`, and initial-configuration proof `alg1_init_inv`.
2. **Closed 10-Mode Invariant Preservation and Recovery Lemmas (`Lemma 5`, `7`, `8`, `9`):**
   - `lem5_safe_step` (0-crash exploration step in `GammaSafeLive`), full `alg1_step_preserves`,
     `lem7_gammaB_recovers` (including repaired `Case 1-2` and `Case 3-2` -> `Gamma_{m+2}^b`),
     `lem8_gammaF_recovers` (including `Case 1-2` induction and `Case 2-1`), and
     `lem9_gammaFB_recovers`.
3. **Theorem 10 (`SolvesFrom`):**
   - `thm10_alg1_cycle_perpetual` for `FairFsyncCycleExec` and `thm10_alg1_solves` for
     `SolvesFrom (ringTrack n hn) .fsync (alg1 f) f (alg1InitCfg n f hn w d0)`.
-/

set_option autoImplicit false

namespace PNP.OoshitaKE25

/-! ## Section 1: Active Robot Evaluators, Budget Transfer, and Initial Invariant -/

private theorem ring_walk_cancel {n : Nat} (hn : 4 <= n) (u : Fin n) (d : Bool) :
    walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) u d 1) (!d) 1 = u := by
  cases d
  . exact (ringTrack n (by omega)).move_false_true u
  . exact (ringTrack n (by omega)).move_true_false u

private theorem walk_two_ne_self {n : Nat} (hn : 4 <= n) (u : Fin n) (d : Bool) :
    Not (walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) u d 1) d 1 = u) := by
  have h1 := (notNear_opp n hn (walk (ringTrack n (by omega)) u d 1) (!d)).1
  rw [Bool.not_not, ring_walk_cancel hn u d] at h1
  exact h1

/-- Evaluates Rule F1 for live `F_m` at `u` when `B_m` occupies `walk u d 1`. -/
private theorem eval_F1 {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hB : exists rB, cfg.col rB = .B m /\ cfg.pos rB = walk (ringTrack n (by omega)) u d 1)
    {r : Fin (f + 2)} (hcr : cfg.crashed r = false) (hcol : cfg.col r = .F m) (hpu : cfg.pos r = u) :
    cfg'.col r = .F m /\
    (if cfg'.crashed r = true then cfg'.pos r = u
     else cfg'.pos r = walk (ringTrack n (by omega)) u (!d) 1) := by
  have hor := step_orient_rule hstep hcr d
  let v := viewAt (ringTrack n (by omega)) 1 (f + 2) cfg.pos cfg.col r d
  have hm := mLocal_eq_global hinv r hcr d
  have hBR : bagHas (v.right 0) (.B m) = true := by
    rw [view_bagHas_right_iff]; cases hB with
    | intro rB hrB => exact Exists.intro rB (And.intro (by rw [hpu, hrB.2]) hrB.1)
  have hBL : bagHas (v.left 0) (.B m) = false := by
    apply Bool.eq_false_iff.mpr; intro h
    cases (view_bagHas_left_iff cfg.pos cfg.col r d (.B m)).mp h with | intro r1 hr1 =>
    cases hB with | intro rB hrB =>
    rw [hinv.uniq_Bm r1 rB hr1.2 hrB.1, hpu] at hr1
    have hne : Not (walk (ringTrack n (by omega)) u (!d) 1 = walk (ringTrack n (by omega)) u d 1) := by
      cases d
      . exact ringMove_true_ne_false n hn u
      . exact fun he => ringMove_true_ne_false n hn u he.symm
    exact hne (hr1.1.symm.trans hrB.2)
  have hdec : alg1Decide f v = (.F m, .bwd) := by
    have hsc : v.selfCol = .F m := hcol
    dsimp only [alg1Decide]; rw [hm]; dsimp only; rw [hsc]; dsimp only
    rw [ite_eq_left rfl, hBL, hBR]; rfl
  change if cfg'.crashed r = true then
      cfg'.pos r = cfg.pos r /\ (cfg'.col r = cfg.col r \/ cfg'.col r = (alg1Decide f v).1)
    else cfg'.col r = (alg1Decide f v).1 /\
      MoveOutcome (ringTrack n (by omega)) (cfg.pos r) d v (alg1Decide f v).2 (cfg'.pos r) at hor
  rw [hdec] at hor; dsimp only at hor
  by_cases hcr' : cfg'.crashed r = true
  . rw [ite_eq_left hcr'] at hor |-
    refine And.intro ?_ (hor.1.trans hpu)
    rcases hor.2 with h1 | h2 <;> first | exact h1.trans hcol | exact h2
  . rw [ite_eq_right hcr'] at hor |-
    have hasym := asym_of_bagHas_diff (Or.inl (And.intro hBL hBR))
    have hmv := moveOutcome_dir_of_asym hasym hor.2
    dsimp only at hmv
    refine And.intro hor.1 (hmv.trans (by rw [hpu]; rfl))

/-- Evaluates Rule F2 for live `F_m` at `u` when no `B_m` occupies either neighbor of `u`. -/
private theorem eval_F2 {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hm_lt : m.val < f)
    (hnoB : forall rB b, Not (cfg.col rB = .B m /\ cfg.pos rB = walk (ringTrack n (by omega)) u b 1))
    {r : Fin (f + 2)} (hcr : cfg.crashed r = false) (hcol : cfg.col r = .F m) (hpu : cfg.pos r = u) :
    if cfg'.crashed r = true then
      cfg'.pos r = u /\ (cfg'.col r = .F m \/ cfg'.col r = .B (Fin.mk (m.val + 1) (by omega)))
    else
      cfg'.col r = .B (Fin.mk (m.val + 1) (by omega)) /\
      exists b : Bool, cfg'.pos r = walk (ringTrack n (by omega)) u b 1 := by
  have hor := step_orient_rule hstep hcr d
  let v := viewAt (ringTrack n (by omega)) 1 (f + 2) cfg.pos cfg.col r d
  have hm := mLocal_eq_global hinv r hcr d
  have hBL : bagHas (v.left 0) (.B m) = false := Bool.eq_false_iff.mpr fun h => by
    cases (view_bagHas_left_iff cfg.pos cfg.col r d (.B m)).mp h with | intro rB hrB =>
    exact hnoB rB (!d) (And.intro hrB.2 (by rw [<- hpu]; exact hrB.1))
  have hBR : bagHas (v.right 0) (.B m) = false := Bool.eq_false_iff.mpr fun h => by
    cases (view_bagHas_right_iff cfg.pos cfg.col r d (.B m)).mp h with | intro rB hrB =>
    exact hnoB rB d (And.intro hrB.2 (by rw [<- hpu]; exact hrB.1))
  have hdec1 : (alg1Decide f v).1 = .B (Fin.mk (m.val + 1) (by omega)) := by
    have hsc : v.selfCol = .F m := hcol
    dsimp only [alg1Decide]; rw [hm]; dsimp only
    rw [hsc]; dsimp only; rw [ite_eq_left rfl, hBL, hBR]; simp [hm_lt]
  have hdec2 : (alg1Decide f v).2 = .fwd \/ (alg1Decide f v).2 = .bwd := by
    have hsc : v.selfCol = .F m := hcol
    dsimp only [alg1Decide]; rw [hm]; dsimp only; rw [hsc]; dsimp only
    rw [ite_eq_left rfl, hBL, hBR]
    cases bagCmp f (v.left 0) (v.right 0)
    . exact Or.inl rfl
    . exact Or.inl rfl
    . exact Or.inr rfl
  change if cfg'.crashed r = true then
      cfg'.pos r = cfg.pos r /\ (cfg'.col r = cfg.col r \/ cfg'.col r = (alg1Decide f v).1)
    else cfg'.col r = (alg1Decide f v).1 /\
      MoveOutcome (ringTrack n (by omega)) (cfg.pos r) d v (alg1Decide f v).2 (cfg'.pos r) at hor
  by_cases hcr' : cfg'.crashed r = true
  . rw [ite_eq_left hcr'] at hor |-
    refine And.intro (hor.1.trans hpu) ?_
    rw [hcol, hdec1] at hor; exact hor.2
  . rw [ite_eq_right hcr'] at hor |-
    rw [hdec1] at hor
    refine And.intro hor.1 ?_
    cases moveOutcome_nbr_of_nonstay hdec2 hor.2 with | intro b hb =>
    exact Exists.intro b (hb.trans (by rw [hpu]; rfl))

/-- Evaluates Rule B1 for live `B_m` at `walk u d 1` when `F_m` occupies `u`. -/
private theorem eval_B1 {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hF : exists rF, cfg.col rF = .F m /\ cfg.pos rF = u)
    {r : Fin (f + 2)} (hcr : cfg.crashed r = false) (hcol : cfg.col r = .B m)
    (hpb : cfg.pos r = walk (ringTrack n (by omega)) u d 1) :
    cfg'.col r = .B m /\
    (if cfg'.crashed r = true then cfg'.pos r = walk (ringTrack n (by omega)) u d 1
     else cfg'.pos r = u) := by
  have hor := step_orient_rule hstep hcr d
  let v := viewAt (ringTrack n (by omega)) 1 (f + 2) cfg.pos cfg.col r d
  have hm := mLocal_eq_global hinv r hcr d
  have hFL : bagHas (v.left 0) (.F m) = true := by
    rw [view_bagHas_left_iff]; cases hF with | intro rF hrF =>
    refine Exists.intro rF (And.intro ?_ hrF.1)
    rw [hpb, ring_walk_cancel hn u d, hrF.2]
  have hFR : bagHas (v.right 0) (.F m) = false := by
    apply Bool.eq_false_iff.mpr; intro h
    cases (view_bagHas_right_iff cfg.pos cfg.col r d (.F m)).mp h with | intro r1 hr1 =>
    cases hF with | intro rF hrF =>
    rw [hinv.uniq_Fm r1 rF hr1.2 hrF.1, hpb] at hr1
    exact walk_two_ne_self hn u d (hr1.1.symm.trans hrF.2)
  have hdec : alg1Decide f v = (.B m, .bwd) := by
    have hsc : v.selfCol = .B m := hcol
    dsimp only [alg1Decide]; rw [hm]; dsimp only; rw [hsc]; dsimp only
    rw [ite_eq_left rfl, hFL, hFR]; rfl
  change if cfg'.crashed r = true then
      cfg'.pos r = cfg.pos r /\ (cfg'.col r = cfg.col r \/ cfg'.col r = (alg1Decide f v).1)
    else cfg'.col r = (alg1Decide f v).1 /\
      MoveOutcome (ringTrack n (by omega)) (cfg.pos r) d v (alg1Decide f v).2 (cfg'.pos r) at hor
  rw [hdec] at hor; dsimp only at hor
  by_cases hcr' : cfg'.crashed r = true
  . rw [ite_eq_left hcr'] at hor |-
    refine And.intro ?_ (hor.1.trans hpb)
    rcases hor.2 with h1 | h2 <;> first | exact h1.trans hcol | exact h2
  . rw [ite_eq_right hcr'] at hor |-
    have hasym := asym_of_bagHas_diff (Or.inr (And.intro hFL hFR))
    have hmv := moveOutcome_dir_of_asym hasym hor.2
    dsimp only at hmv
    refine And.intro hor.1 (hmv.trans ?_)
    change walk (ringTrack n (by omega)) (cfg.pos r) (!d) 1 = u
    rw [hpb, ring_walk_cancel hn u d]

/-- Evaluates Rule B2 for live `B_m` co-located with crashed `F_m` at `walk u d 1`. -/
private theorem eval_B2 {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hm_lt : m.val < f)
    (hF : exists rF, cfg.col rF = .F m /\ cfg.pos rF = walk (ringTrack n (by omega)) u d 1)
    {r : Fin (f + 2)} (hcr : cfg.crashed r = false) (hcol : cfg.col r = .B m)
    (hpb : cfg.pos r = walk (ringTrack n (by omega)) u d 1) :
    cfg'.pos r = walk (ringTrack n (by omega)) u d 1 /\
    (cfg'.crashed r = false -> cfg'.col r = .B (Fin.mk (m.val + 1) (by omega))) /\
    (cfg'.crashed r = true -> cfg'.col r = .B m \/ cfg'.col r = .B (Fin.mk (m.val + 1) (by omega))) := by
  have hor := step_orient_rule hstep hcr d
  let v := viewAt (ringTrack n (by omega)) 1 (f + 2) cfg.pos cfg.col r d
  have hm := mLocal_eq_global hinv r hcr d
  have hF0 : bagHas v.here (.F m) = true := by
    rw [view_bagHas_here_iff]; cases hF with
    | intro rF hrF => exact Exists.intro rF (And.intro (by rw [hpb, hrF.2]) hrF.1)
  have hFL : bagHas (v.left 0) (.F m) = false := Bool.eq_false_iff.mpr fun h => by
    cases (view_bagHas_left_iff cfg.pos cfg.col r d (.F m)).mp h with | intro r1 hr1 =>
    cases hF with | intro rF hrF =>
    rw [hinv.uniq_Fm r1 rF hr1.2 hrF.1, hpb] at hr1
    exact ringMove_ne_self n hn _ (!d) (hr1.1.symm.trans hrF.2)
  have hFR : bagHas (v.right 0) (.F m) = false := Bool.eq_false_iff.mpr fun h => by
    cases (view_bagHas_right_iff cfg.pos cfg.col r d (.F m)).mp h with | intro r1 hr1 =>
    cases hF with | intro rF hrF =>
    rw [hinv.uniq_Fm r1 rF hr1.2 hrF.1, hpb] at hr1
    exact ringMove_ne_self n hn _ d (hr1.1.symm.trans hrF.2)
  have hdec : alg1Decide f v = (.B (Fin.mk (m.val + 1) (by omega)), .stay) := by
    have hsc : v.selfCol = .B m := hcol
    dsimp only [alg1Decide]; rw [hm]; dsimp only
    rw [hsc]; dsimp only; rw [ite_eq_left rfl, hFL, hFR, hF0]; simp [hm_lt]
  change if cfg'.crashed r = true then
      cfg'.pos r = cfg.pos r /\ (cfg'.col r = cfg.col r \/ cfg'.col r = (alg1Decide f v).1)
    else cfg'.col r = (alg1Decide f v).1 /\
      MoveOutcome (ringTrack n (by omega)) (cfg.pos r) d v (alg1Decide f v).2 (cfg'.pos r) at hor
  rw [hdec] at hor; dsimp only at hor
  by_cases hcr' : cfg'.crashed r = true
  . rw [ite_eq_left hcr'] at hor
    refine And.intro (hor.1.trans hpb) (And.intro (fun hf => absurd hcr' (by rw [hf]; decide)) ?_)
    intro _; rw [hcol] at hor; exact hor.2
  . rw [ite_eq_right hcr'] at hor
    refine And.intro (hor.2.trans hpb) (And.intro (fun _ => hor.1) (fun ht => absurd ht hcr'))

/-- Evaluates idle stay for live `B_m` at `walk u d 1` when `F_m` is absent. -/
private theorem eval_B_idle {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hnoF : forall rF, Not (cfg.col rF = .F m))
    {r : Fin (f + 2)} (hcr : cfg.crashed r = false) (hcol : cfg.col r = .B m)
    (hpb : cfg.pos r = walk (ringTrack n (by omega)) u d 1) :
    cfg'.pos r = walk (ringTrack n (by omega)) u d 1 /\ cfg'.col r = .B m := by
  have hor := step_orient_rule hstep hcr d
  let v := viewAt (ringTrack n (by omega)) 1 (f + 2) cfg.pos cfg.col r d
  have hm := mLocal_eq_global hinv r hcr d
  have hF0 : bagHas v.here (.F m) = false := Bool.eq_false_iff.mpr fun h =>
    let hr := (view_bagHas_here_iff cfg.pos cfg.col r d (.F m)).mp h; hnoF hr.choose hr.choose_spec.2
  have hFL : bagHas (v.left 0) (.F m) = false := Bool.eq_false_iff.mpr fun h =>
    let hr := (view_bagHas_left_iff cfg.pos cfg.col r d (.F m)).mp h; hnoF hr.choose hr.choose_spec.2
  have hFR : bagHas (v.right 0) (.F m) = false := Bool.eq_false_iff.mpr fun h =>
    let hr := (view_bagHas_right_iff cfg.pos cfg.col r d (.F m)).mp h; hnoF hr.choose hr.choose_spec.2
  have hdec : alg1Decide f v = (.B m, .stay) := by
    have hsc : v.selfCol = .B m := hcol
    dsimp only [alg1Decide]; rw [hm]; dsimp only; rw [hsc]; dsimp only
    rw [ite_eq_left rfl, hFL, hFR, hF0]; rfl
  change if cfg'.crashed r = true then
      cfg'.pos r = cfg.pos r /\ (cfg'.col r = cfg.col r \/ cfg'.col r = (alg1Decide f v).1)
    else cfg'.col r = (alg1Decide f v).1 /\
      MoveOutcome (ringTrack n (by omega)) (cfg.pos r) d v (alg1Decide f v).2 (cfg'.pos r) at hor
  rw [hdec] at hor; dsimp only at hor
  by_cases hcr' : cfg'.crashed r = true
  . rw [ite_eq_left hcr'] at hor
    refine And.intro (hor.1.trans hpb) ?_
    rcases hor.2 with h1 | h2 <;> first | exact h1.trans hcol | exact h2
  . rw [ite_eq_right hcr'] at hor; exact And.intro (hor.2.trans hpb) hor.1

/-- Boolean indicator of a robot newly crashed in `cfg'` whose final color is not `F_{m'}`
or `B_{m'}`. -/
private def newCrashNotFB {T : Track} {f R : Nat} (cfg cfg' : Config T (Alg1Col f) 1 R)
    (m' : Fin (f + 1)) (r : Fin R) : Bool :=
  cfg'.crashed r && !cfg.crashed r && decide (Not (cfg'.col r = .F m') /\ Not (cfg'.col r = .B m'))

private theorem fPrime_step_ge {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m m' : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hm_step : m'.val = m.val \/ m'.val = m.val + 1) :
    fPrime cfg m +
      (if m'.val = m.val then 0 else
        countFin (f + 2) (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m))) +
      countFin (f + 2) (newCrashNotFB cfg cfg' m') <= fPrime cfg' m' := by
  let p' (r : Fin (f + 2)) : Bool :=
    cfg'.crashed r && decide (Not (cfg'.col r = .F m') /\ Not (cfg'.col r = .B m'))
  have hsp := countFin_split p' cfg.crashed
  have h2 : countFin (f + 2) (fun r => p' r && !cfg.crashed r) =
      countFin (f + 2) (newCrashNotFB cfg cfg' m') := by
    congr 1; funext r; dsimp only [p', newCrashNotFB]
    cases cfg'.crashed r <;> cases cfg.crashed r <;>
    cases decide (Not (cfg'.col r = .F m') /\ Not (cfg'.col r = .B m')) <;> rfl
  have hm_ge : m.val <= m'.val := by omega
  have hold : fPrime cfg m +
      (if m'.val = m.val then 0 else
        countFin (f + 2) (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m))) <=
      countFin (f + 2) (fun r => p' r && cfg.crashed r) := by
    by_cases heq : m'.val = m.val
    . rw [ite_eq_left heq, Nat.add_zero]
      have hmf : m' = m := Fin.ext heq
      apply countFin_mono; intro r hr
      have ha := Bool.and_eq_true_iff.mp hr
      have hne := decide_eq_true_iff.mp ha.2
      have hcr' := hstep.crashed_mono r ha.1
      have hcol' : cfg'.col r = cfg.col r := by
        have hsr := hstep.step_rule r; rw [ite_eq_left ha.1] at hsr; exact hsr.2
      dsimp only [p']; rw [hmf, hcr', hcol', ha.1]
      exact Bool.and_eq_true_iff.mpr (And.intro (Bool.and_eq_true_iff.mpr
        (And.intro rfl (decide_eq_true hne))) rfl)
    . rw [ite_eq_right heq]
      have hm_lt : m.val < m'.val := by omega
      have hsplit0 := countFin_split cfg.crashed (fun r => decide (cfg.col r = .F m \/ cfg.col r = .B m))
      have ha0 : countFin (f + 2) (fun r => cfg.crashed r && !decide (cfg.col r = .F m \/ cfg.col r = .B m)) =
          fPrime cfg m := by
        congr 1; funext r; cases hc : cfg.crashed r
        . rfl
        . by_cases h1 : cfg.col r = .F m <;> by_cases h2 : cfg.col r = .B m <;> simp [h1, h2]
      have hsub : countFin (f + 2) cfg.crashed <= countFin (f + 2) (fun r => p' r && cfg.crashed r) := by
        apply countFin_mono; intro r hr
        have hcr' := hstep.crashed_mono r hr
        have hcol' : cfg'.col r = cfg.col r := by
          have hsr := hstep.step_rule r; rw [ite_eq_left hr] at hsr; exact hsr.2
        have hneF : Not (cfg'.col r = .F m') := fun hf => by
          rw [hcol'] at hf; exact absurd (hinv.all_FB_le_m r m' (Or.inl hf)) (by omega)
        have hneB : Not (cfg'.col r = .B m') := fun hb => by
          rw [hcol'] at hb; exact absurd (hinv.all_FB_le_m r m' (Or.inr hb)) (by omega)
        dsimp only [p']
        rw [hcr', hr]; exact Bool.and_eq_true_iff.mpr (And.intro (Bool.and_eq_true_iff.mpr
          (And.intro rfl (decide_eq_true (And.intro hneF hneB)))) rfl)
      omega
  change fPrime cfg' m' = _ at hsp
  omega

/-- Budget maintenance on stay (`S1`-like) steps where spares preserve index and `m' = m`. -/
private theorem budget_stay {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hnp_le : needsPlusOne cfg' m <= needsPlusOne cfg m)
    (hsp_stay : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> cfg'.col r = .S i)
    (hback : forall r (i : Fin f), cfg'.crashed r = false -> cfg'.col r = .S i ->
      cfg.crashed r = false /\ cfg.col r = .S i) :
    m.val + needsPlusOne cfg' m <= fPrime cfg' m /\
    forall r (i : Fin f), cfg'.crashed r = false -> cfg'.col r = .S i ->
      m.val + needsPlusOne cfg' m + missingBelow cfg' i.val <= fPrime cfg' m := by
  have hfp := fPrime_step_ge hinv hstep (Or.inl rfl)
  rw [ite_eq_left rfl, Nat.add_zero] at hfp
  have hbase : m.val + needsPlusOne cfg' m <= fPrime cfg' m := by
    have hb := hinv.budget_base; omega
  refine And.intro hbase ?_
  intro r i hcr' hcol'
  have hb := hback r i hcr' hcol'
  have hmiss : missingBelow cfg' i.val <= missingBelow cfg i.val +
      countFin (f + 2) (newCrashNotFB cfg cfg' m) := by
    have hsplit_nat := countNat_le_add (fun k => !hasLiveSpare cfg' k)
      (fun k => !hasLiveSpare cfg k) (fun k => hasLiveSpare cfg k && !hasLiveSpare cfg' k) i.val
      (fun k _ hk => by
        cases hc : hasLiveSpare cfg k
        . exact Or.inl rfl
        . exact Or.inr (Bool.and_eq_true_iff.mpr (And.intro rfl hk)))
    have hwit : countNat (fun k => hasLiveSpare cfg k && !hasLiveSpare cfg' k) i.val <=
        countFin (f + 2) (newCrashNotFB cfg cfg' m) := by
      apply countNat_le_countFin_of_witness i.val
        (fun k => hasLiveSpare cfg k && !hasLiveSpare cfg' k)
        (newCrashNotFB cfg cfg' m) (fun rs => (spareIdx? (cfg.col rs)).getD 0)
      intro k hk hboth
      have ha := Bool.and_eq_true_iff.mp hboth
      cases (hasLiveSpare_iff cfg k).mp ha.1 with | intro rs hrs =>
      cases hsc : cfg.col rs with
      | F _ => rw [hsc] at hrs; cases hrs.2
      | B _ => rw [hsc] at hrs; cases hrs.2
      | S j =>
        rw [hsc] at hrs; simp only [spareIdx?] at hrs
        have hjk : j.val = k := Option.some.inj hrs.2
        have hc' := hsp_stay rs j hrs.1 hsc
        have hcr_rs' : cfg'.crashed rs = true := by
          cases hcs : cfg'.crashed rs with
          | true => rfl
          | false =>
            exfalso
            have hl' : hasLiveSpare cfg' k = true := (hasLiveSpare_iff cfg' k).mpr
              (Exists.intro rs (And.intro hcs (by rw [hc']; simp only [spareIdx?, hjk])))
            rw [hl'] at ha; cases ha.2
        have hnew : newCrashNotFB cfg cfg' m rs = true := by
          dsimp only [newCrashNotFB]
          exact Bool.and_eq_true_iff.mpr (And.intro
            (Bool.and_eq_true_iff.mpr (And.intro hcr_rs' (by rw [hrs.1]; rfl)))
            (by rw [hc']; exact decide_eq_true (And.intro (fun he => by cases he) (fun he => by cases he))))
        refine Exists.intro rs (And.intro hnew ?_)
        rw [hsc]; exact hjk
    dsimp only [missingBelow]; omega
  have hsp := hinv.budget_spares r i hb.1 hb.2
  omega

/-- General budget maintenance on spare-shift steps (`S_0 -> F_{m'}`, `S_{i+1} -> S_i`). -/
private theorem budget_shift {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg) (hmode : Not (mode = .safeLive))
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (m' : Fin (f + 1)) (hm_step : m'.val = m.val \/ m'.val = m.val + 1)
    (hsp_shift : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> 0 < i.val ->
      (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
      (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))))
    (hback : forall r (i : Fin f), cfg'.crashed r = false -> cfg'.col r = .S i ->
      cfg.crashed r = false /\ exists k : Fin f, k.val = i.val + 1 /\ cfg.col r = .S k)
    (hslack : m'.val + needsPlusOne cfg' m' <= m.val + needsPlusOne cfg m +
      (if m'.val = m.val then 0 else
        countFin (f + 2) (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m))) +
      countFin (f + 2) (fun r => newCrashNotFB cfg cfg' m' r &&
        !decide (exists k : Fin f, cfg.col r = .S k /\ 1 <= k.val)) +
      (if hasLiveSpare cfg 0 then 0 else 1)) :
    m'.val + needsPlusOne cfg' m' <= fPrime cfg' m' /\
    forall r (i : Fin f), cfg'.crashed r = false -> cfg'.col r = .S i ->
      m'.val + needsPlusOne cfg' m' + missingBelow cfg' i.val <= fPrime cfg' m' := by
  let isHi (r : Fin (f + 2)) : Bool := decide (exists k : Fin f, cfg.col r = .S k /\ 1 <= k.val)
  have hfp := fPrime_step_ge hinv hstep hm_step
  have hsplit := countFin_split (newCrashNotFB cfg cfg' m') isHi
  rw [hsplit] at hfp
  have hbase_pre : m.val + needsPlusOne cfg m + (if hasLiveSpare cfg 0 then 0 else 1) <= fPrime cfg m := by
    by_cases h0 : hasLiveSpare cfg 0 = true
    . rw [ite_eq_left h0, Nat.add_zero]; exact hinv.budget_base
    . rw [ite_eq_right h0]
      cases alg1Inv_exists_live_spare hinv hmode with | intro rsp hrsp =>
      cases hrsp.2 with | intro isp hisp =>
      have hipos : 0 < isp.val := by
        by_cases hpos : 0 < isp.val
        . exact hpos
        . exfalso
          have hi0 : isp.val = 0 := by omega
          have hl0 : hasLiveSpare cfg 0 = true := (hasLiveSpare_iff cfg 0).mpr
            (Exists.intro rsp (And.intro hrsp.1 (by rw [hisp]; simp only [spareIdx?, hi0])))
          exact h0 hl0
      have hsp0 : 1 <= missingBelow cfg isp.val := by
        have hpos_m : 0 < countNat (fun k => !hasLiveSpare cfg k) isp.val := by
          have hs := countNat_succ_shift (fun k => !hasLiveSpare cfg k) (isp.val - 1)
          rw [show (isp.val - 1) + 1 = isp.val from by omega] at hs
          have h0f : hasLiveSpare cfg 0 = false := Bool.eq_false_iff.mpr h0
          rw [h0f] at hs; simp only [Bool.not_false, ite_true] at hs; omega
        exact hpos_m
      have hbsp := hinv.budget_spares rsp isp hrsp.1 hisp
      omega
  have hbase : m'.val + needsPlusOne cfg' m' <= fPrime cfg' m' := by dsimp only [isHi] at hfp; omega
  refine And.intro hbase ?_
  intro r i hcr' hcol'
  have hb := hback r i hcr' hcol'
  cases hb.2 with | intro k hk =>
  have hmiss_shift : missingBelow cfg' i.val <=
      countNat (fun j => !hasLiveSpare cfg (j + 1)) i.val +
      countFin (f + 2) (fun r => newCrashNotFB cfg cfg' m' r && isHi r) := by
    have hsplit_nat := countNat_le_add (fun j => !hasLiveSpare cfg' j)
      (fun j => !hasLiveSpare cfg (j + 1))
      (fun j => hasLiveSpare cfg (j + 1) && !hasLiveSpare cfg' j) i.val
      (fun j _ hj => by
        cases hc : hasLiveSpare cfg (j + 1)
        . exact Or.inl rfl
        . exact Or.inr (Bool.and_eq_true_iff.mpr (And.intro rfl hj)))
    have hwit : countNat (fun j => hasLiveSpare cfg (j + 1) && !hasLiveSpare cfg' j) i.val <=
        countFin (f + 2) (fun r => newCrashNotFB cfg cfg' m' r && isHi r) := by
      apply countNat_le_countFin_of_witness i.val
        (fun j => hasLiveSpare cfg (j + 1) && !hasLiveSpare cfg' j)
        (fun r => newCrashNotFB cfg cfg' m' r && isHi r)
        (fun rs => (spareIdx? (cfg.col rs)).getD 0 - 1)
      intro j hj hboth
      have ha := Bool.and_eq_true_iff.mp hboth
      cases (hasLiveSpare_iff cfg (j + 1)).mp ha.1 with | intro rs hrs =>
      cases hsc : cfg.col rs with
      | F _ => rw [hsc] at hrs; cases hrs.2
      | B _ => rw [hsc] at hrs; cases hrs.2
      | S sj =>
        rw [hsc] at hrs; simp only [spareIdx?] at hrs
        have hsj : sj.val = j + 1 := Option.some.inj hrs.2
        have hsh := hsp_shift rs sj hrs.1 hsc (by omega)
        have hcr_rs' : cfg'.crashed rs = true := by
          cases hcs : cfg'.crashed rs with
          | true => rfl
          | false =>
            exfalso
            have hc' := hsh.1 hcs
            have hl' : hasLiveSpare cfg' j = true := (hasLiveSpare_iff cfg' j).mpr
              (Exists.intro rs (And.intro hcs (by rw [hc']; simp [spareIdx?, hsj])))
            rw [hl'] at ha; cases ha.2
        have hnew : newCrashNotFB cfg cfg' m' rs = true := by
          dsimp only [newCrashNotFB]
          refine Bool.and_eq_true_iff.mpr (And.intro
            (Bool.and_eq_true_iff.mpr (And.intro hcr_rs' (by rw [hrs.1]; rfl))) ?_)
          cases hsh.2 hcr_rs' with
          | inl hc1 =>
            rw [hc1]; exact decide_eq_true (And.intro (fun he => by cases he) (fun he => by cases he))
          | inr hc2 =>
            rw [hc2]; exact decide_eq_true (And.intro (fun he => by cases he) (fun he => by cases he))
        have hhi : isHi rs = true := decide_eq_true (Exists.intro sj (And.intro hsc (by omega)))
        refine Exists.intro rs (And.intro (Bool.and_eq_true_iff.mpr (And.intro hnew hhi)) ?_)
        rw [hsc]; simp [spareIdx?, hsj]
    dsimp only [missingBelow]; omega
  have hshift_eq := countNat_succ_shift (fun j => !hasLiveSpare cfg j) i.val
  rw [<- hk.1] at hshift_eq
  change missingBelow cfg k.val = _ at hshift_eq
  have h0eq : (if (!hasLiveSpare cfg 0) = true then 1 else 0) =
      if hasLiveSpare cfg 0 = true then 0 else 1 := by
    cases hasLiveSpare cfg 0 <;> rfl
  rw [h0eq] at hshift_eq
  have hbsp := hinv.budget_spares r k hb.1 hk.2
  dsimp only [isHi] at hfp hmiss_shift
  omega

/-- Initial configuration `alg1InitCfg` satisfies `Alg1Inv` in mode `.safeLive` with `m = 0`. -/
theorem alg1_init_inv (n f : Nat) (hn : 4 <= n) (w : Fin n) (d0 : Bool) :
    Alg1Inv n f hn .safeLive (Fin.mk 0 (Nat.zero_lt_succ f)) w d0 (alg1InitCfg n f hn w d0) := by
  let cfg := alg1InitCfg n f hn w d0
  have hnc0 : numCrashed cfg = 0 := by
    dsimp only [numCrashed]
    rw [<- countFin_eq_numCrashedAux cfg.crashed (f + 2) (Nat.le_refl (f + 2))]
    exact countFin_eq_zero cfg.crashed (fun _ => rfl)
  have hfp0 : fPrime cfg (Fin.mk 0 (Nat.zero_lt_succ f)) = 0 := by
    have hle := fPrime_le_numCrashed cfg (Fin.mk 0 (Nat.zero_lt_succ f)); omega
  have hr0 : cfg.col (Fin.mk 0 (by omega)) = .F (Fin.mk 0 (Nat.zero_lt_succ f)) := rfl
  have hr1 : cfg.col (Fin.mk 1 (by omega)) = .B (Fin.mk 0 (Nat.zero_lt_succ f)) := rfl
  have hmiss0 : forall j, j <= f -> missingBelow cfg j = 0 := by
    intro j hj; induction j with
    | zero => rfl
    | succ j ih =>
      simp only [missingBelow, countNat]
      have hlive : hasLiveSpare cfg j = true := (hasLiveSpare_iff cfg j).mpr (by
        refine Exists.intro (Fin.mk (j + 2) (by omega)) (And.intro rfl ?_)
        dsimp only [cfg, alg1InitCfg, spareIdx?]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        exact congrArg some (by dsimp only; omega))
      rw [ite_eq_right (by rw [hlive]; decide)]
      dsimp only [missingBelow] at ih
      rw [ih (Nat.le_of_succ_le hj)]
  refine Alg1Inv.mk (fun _ => rfl) (by rw [hnc0]; exact Nat.zero_le f)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  . intro r i _ hcol; dsimp only [cfg, alg1InitCfg] at hcol |-
    by_cases h0 : r.val = 0
    . rw [dite_eq_left h0] at hcol; cases hcol
    . rw [dite_eq_right h0] at hcol
      by_cases h1 : r.val = 1
      . rw [dite_eq_left h1] at hcol; cases hcol
      . rw [ite_eq_right h1]
  . intro r1 r2 i _ _ hc1 hc2; dsimp only [cfg, alg1InitCfg] at hc1 hc2
    have g : forall r, cfg.col r = .S i -> r.val = i.val + 2 := by
      intro r hr; dsimp only [cfg, alg1InitCfg] at hr
      by_cases h0 : r.val = 0
      . rw [dite_eq_left h0] at hr; cases hr
      . rw [dite_eq_right h0] at hr
        by_cases h1 : r.val = 1
        . rw [dite_eq_left h1] at hr; cases hr
        . rw [dite_eq_right h1] at hr
          have hi := Alg1Col.S.inj hr
          have hv : r.val - 2 = i.val := congrArg Fin.val hi
          omega
    exact Fin.ext ((g r1 hc1).trans (g r2 hc2).symm)
  . intro r k _ hc; dsimp only [cfg, alg1InitCfg] at hc
    by_cases h0 : r.val = 0
    . rw [dite_eq_left h0] at hc; rcases hc with hc | hc
      . exact (Alg1Col.F.inj hc).symm
      . cases hc
    . rw [dite_eq_right h0] at hc
      by_cases h1 : r.val = 1
      . rw [dite_eq_left h1] at hc; rcases hc with hc | hc
        . cases hc
        . exact (Alg1Col.B.inj hc).symm
      . rw [dite_eq_right h1] at hc; rcases hc with hc | hc <;> cases hc
  . intro r k hc; dsimp only [cfg, alg1InitCfg] at hc
    by_cases h0 : r.val = 0
    . rw [dite_eq_left h0] at hc; rcases hc with hc | hc
      . have he := congrArg Fin.val (Alg1Col.F.inj hc); rw [<- he]; exact Nat.le_refl 0
      . cases hc
    . rw [dite_eq_right h0] at hc
      by_cases h1 : r.val = 1
      . rw [dite_eq_left h1] at hc; rcases hc with hc | hc
        . cases hc
        . have he := congrArg Fin.val (Alg1Col.B.inj hc); rw [<- he]; exact Nat.le_refl 0
      . rw [dite_eq_right h1] at hc; rcases hc with hc | hc <;> cases hc
  . intro r1 r2 hc1 hc2
    have g : forall r, cfg.col r = .F (Fin.mk 0 (Nat.zero_lt_succ f)) -> r.val = 0 := by
      intro r hr; dsimp only [cfg, alg1InitCfg] at hr
      by_cases h0 : r.val = 0
      . exact h0
      . rw [dite_eq_right h0] at hr; by_cases h1 : r.val = 1
        . rw [dite_eq_left h1] at hr; cases hr
        . rw [dite_eq_right h1] at hr; cases hr
    exact Fin.ext ((g r1 hc1).trans (g r2 hc2).symm)
  . intro r1 r2 hc1 hc2
    have g : forall r, cfg.col r = .B (Fin.mk 0 (Nat.zero_lt_succ f)) -> r.val = 1 := by
      intro r hr; dsimp only [cfg, alg1InitCfg] at hr
      by_cases h0 : r.val = 0
      . rw [dite_eq_left h0] at hr; cases hr
      . rw [dite_eq_right h0] at hr; by_cases h1 : r.val = 1
        . exact h1
        . rw [dite_eq_right h1] at hr; cases hr
    exact Fin.ext ((g r1 hc1).trans (g r2 hc2).symm)
  . have hF := (hasColor_iff cfg (.F (Fin.mk 0 (Nat.zero_lt_succ f)))).mpr (Exists.intro _ hr0)
    have hB := (hasColor_iff cfg (.B (Fin.mk 0 (Nat.zero_lt_succ f)))).mpr (Exists.intro _ hr1)
    change 0 + needsPlusOne cfg (Fin.mk 0 (Nat.zero_lt_succ f)) <= fPrime cfg _
    rw [needsPlusOne, hF, hB]; exact Nat.zero_le _
  . intro r i _ _; rw [hmiss0 i.val (Nat.le_of_lt i.isLt)]
    have hF := (hasColor_iff cfg (.F (Fin.mk 0 (Nat.zero_lt_succ f)))).mpr (Exists.intro _ hr0)
    have hB := (hasColor_iff cfg (.B (Fin.mk 0 (Nat.zero_lt_succ f)))).mpr (Exists.intro _ hr1)
    change 0 + needsPlusOne cfg (Fin.mk 0 (Nat.zero_lt_succ f)) + 0 <= fPrime cfg _
    rw [needsPlusOne, hF, hB]; exact Nat.zero_le _
  . exact Exists.intro (Fin.mk 0 (by omega)) (And.intro hr0 (And.intro rfl rfl))
  . exact Exists.intro (Fin.mk 1 (by omega)) (And.intro hr1 (And.intro rfl rfl))

private theorem numCrashed_mono {T : Track} {Col : Type} [DecidableEq Col] {phi R f : Nat}
    {alg : Algo Col phi} {cfg cfg' : Config T Col phi R} (hstep : FsyncCycleStep T alg f cfg cfg') :
    numCrashed cfg <= numCrashed cfg' := by
  dsimp only [numCrashed]
  rw [<- countFin_eq_numCrashedAux cfg.crashed R (Nat.le_refl R),
      <- countFin_eq_numCrashedAux cfg'.crashed R (Nat.le_refl R)]
  exact countFin_mono cfg.crashed cfg'.crashed hstep.crashed_mono

private theorem numCrashed_strict_of_crash {T : Track} {Col : Type} [DecidableEq Col] {phi R f : Nat}
    {alg : Algo Col phi} {cfg cfg' : Config T Col phi R} (hstep : FsyncCycleStep T alg f cfg cfg')
    {r0 : Fin R} (h0 : cfg.crashed r0 = false) (h0' : cfg'.crashed r0 = true) :
    numCrashed cfg + 1 <= numCrashed cfg' := by
  dsimp only [numCrashed]
  rw [<- countFin_eq_numCrashedAux cfg.crashed R (Nat.le_refl R),
      <- countFin_eq_numCrashedAux cfg'.crashed R (Nat.le_refl R)]
  exact countFin_strict_of_witness cfg.crashed cfg'.crashed hstep.crashed_mono r0 h0 h0'

/-- Unified `Alg1Inv` preservation on `S1`-type steps (`.safeLive`, `.safeBDead`, `.gammaFCrashedSame`). -/
private theorem step_stay_inv {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hmode : mode = .safeLive \/ mode = .safeBDead \/ mode = .gammaFCrashedSame)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg') :
    let u' := walk (ringTrack n (by omega)) u (!d) 1
    exists mode', Alg1Inv n f hn mode' m u' d cfg' /\
      (mode = .safeLive -> numCrashed cfg' = numCrashed cfg -> mode' = .safeLive) /\
      (Not (mode' = .safeLive) ->
        (mode = .safeLive -> numCrashed cfg < numCrashed cfg' /\
          exists r, (cfg.col r = .F m \/ cfg.col r = .B m) /\ cfg'.crashed r = true) /\
        (mode = .safeBDead -> phaseRank mode' < phaseRank .safeBDead \/ numCrashed cfg < numCrashed cfg') /\
        (mode = .gammaFCrashedSame -> phaseRank mode' < phaseRank .gammaFCrashedSame)) := by
  intro u'
  have hF : exists rF, cfg.col rF = .F m /\ cfg.pos rF = u /\
      (mode = .gammaFCrashedSame -> cfg.crashed rF = true) /\
      (Not (mode = .gammaFCrashedSame) -> cfg.crashed rF = false) := by
    have hf := hinv.f_spec
    rcases hmode with rfl | rfl | rfl <;> cases hf with
    | intro rF hrF =>
      exact Exists.intro rF (And.intro hrF.1 (And.intro hrF.2.2
        (And.intro (fun h => by first | exact hrF.2.1 | cases h)
                   (fun h => by first | exact hrF.2.1 | exact absurd rfl h))))
  have hB : exists rB, cfg.col rB = .B m /\ cfg.pos rB = walk (ringTrack n (by omega)) u d 1 /\
      (mode = .safeLive -> cfg.crashed rB = false) /\
      (mode = .safeBDead -> cfg.crashed rB = true) := by
    have hb := hinv.b_spec
    rcases hmode with rfl | rfl | rfl <;> cases hb with
    | intro rB hrB =>
      first
      | exact Exists.intro rB (And.intro hrB.1 (And.intro hrB.2.2
          (And.intro (fun _ => hrB.2.1) (fun h => by cases h))))
      | exact Exists.intro rB (And.intro hrB.1 (And.intro hrB.2.2
          (And.intro (fun h => by cases h) (fun _ => hrB.2.1))))
      | exact Exists.intro rB (And.intro hrB.1 (And.intro hrB.2
          (And.intro (fun h => by cases h) (fun h => by cases h))))
  cases hF with | intro rF hrF => cases hB with | intro rB hrB =>
  have hsame_col : forall r, cfg'.col r = cfg.col r := by
    intro r; by_cases hcr : cfg.crashed r = true
    . have hsr := hstep.step_rule r; rw [ite_eq_left hcr] at hsr; exact hsr.2
    . have hcrf : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
      cases hcol : cfg.col r with
      | S i =>
        exact (eval_S1 hinv hstep (Exists.intro rF (And.intro hrF.1 hrF.2.1))
          (Exists.intro rB (And.intro hrB.1 hrB.2.1)) hcrf hcol).1
      | F k =>
        have hk := hinv.live_FB_eq_m r k hcrf (Or.inl hcol); rw [hk] at hcol
        have hcol0 : cfg.col r = .F m := hcol
        have hrr := hinv.uniq_Fm r rF hcol0 hrF.1
        have hpu : cfg.pos r = u := by rw [hrr]; exact hrF.2.1
        rw [hk]
        exact (eval_F1 hinv hstep (Exists.intro rB (And.intro hrB.1 hrB.2.1)) hcrf hcol0 hpu).1
      | B k =>
        have hk := hinv.live_FB_eq_m r k hcrf (Or.inr hcol); rw [hk] at hcol
        have hcol0 : cfg.col r = .B m := hcol
        have hrr := hinv.uniq_Bm r rB hcol0 hrB.1
        have hpb : cfg.pos r = walk (ringTrack n (by omega)) u d 1 := by rw [hrr]; exact hrB.2.1
        rw [hk]
        exact (eval_B1 hinv hstep (Exists.intro rF (And.intro hrF.1 hrF.2.1)) hcrf hcol0 hpb).1
  have hall_look' : forall r, cfg'.phase r = .look := fun r => (hstep.all_look r).2
  have hsp_stay : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> cfg'.col r = .S i :=
    fun r _ _ h => (hsame_col r).trans h
  have hback : forall r (i : Fin f), cfg'.crashed r = false -> cfg'.col r = .S i ->
      cfg.crashed r = false /\ cfg.col r = .S i := by
    intro r i hcr' hcol'; rw [hsame_col r] at hcol'
    have hcr : cfg.crashed r = false := Bool.eq_false_iff.mpr fun ht => by
      rw [hstep.crashed_mono r ht] at hcr'; cases hcr'
    exact And.intro hcr hcol'
  have hlive_sp_u' : forall r (i : Fin f), cfg'.crashed r = false -> cfg'.col r = .S i -> cfg'.pos r = u' := by
    intro r i hcr' hcol'; have hb := hback r i hcr' hcol'
    have hev := (eval_S1 hinv hstep (Exists.intro rF (And.intro hrF.1 hrF.2.1))
      (Exists.intro rB (And.intro hrB.1 hrB.2.1)) hb.1 hb.2).2
    rw [ite_eq_right (by rw [hcr']; decide)] at hev; exact hev
  have hlive_sp_uniq' : forall r1 r2 (i : Fin f), cfg'.crashed r1 = false -> cfg'.crashed r2 = false ->
      cfg'.col r1 = .S i -> cfg'.col r2 = .S i -> r1 = r2 := by
    intro r1 r2 i h1 h2 hc1 hc2
    have b1 := hback r1 i h1 hc1; have b2 := hback r2 i h2 hc2
    exact hinv.live_spares_uniq r1 r2 i b1.1 b2.1 b1.2 b2.2
  have hlive_FB' : forall r (k : Fin (f + 1)), cfg'.crashed r = false ->
      (cfg'.col r = .F k \/ cfg'.col r = .B k) -> k = m := by
    intro r k hcr' hc; rw [hsame_col r] at hc
    have hcr : cfg.crashed r = false := Bool.eq_false_iff.mpr fun ht => by
      rw [hstep.crashed_mono r ht] at hcr'; cases hcr'
    exact hinv.live_FB_eq_m r k hcr hc
  have hall_FB' : forall r (k : Fin (f + 1)), (cfg'.col r = .F k \/ cfg'.col r = .B k) -> k.val <= m.val :=
    fun r k hc => hinv.all_FB_le_m r k (by rw [<- hsame_col r]; exact hc)
  have huniq_F' : forall r1 r2, cfg'.col r1 = .F m -> cfg'.col r2 = .F m -> r1 = r2 :=
    fun r1 r2 h1 h2 => hinv.uniq_Fm r1 r2 ((hsame_col r1).symm.trans h1) ((hsame_col r2).symm.trans h2)
  have huniq_B' : forall r1 r2, cfg'.col r1 = .B m -> cfg'.col r2 = .B m -> r1 = r2 :=
    fun r1 r2 h1 h2 => hinv.uniq_Bm r1 r2 ((hsame_col r1).symm.trans h1) ((hsame_col r2).symm.trans h2)
  have hnp_le : needsPlusOne cfg' m <= needsPlusOne cfg m := by
    have heq : hasColor cfg' (.F m) = hasColor cfg (.F m) /\
               hasColor cfg' (.B m) = hasColor cfg (.B m) := by
      constructor <;> apply Bool.eq_iff_iff.mpr <;>
        exact Iff.intro
          (fun h => let hw := (hasColor_iff cfg' _).mp h
            (hasColor_iff cfg _).mpr (Exists.intro hw.choose ((hsame_col hw.choose).symm.trans hw.choose_spec)))
          (fun h => let hw := (hasColor_iff cfg _).mp h
            (hasColor_iff cfg' _).mpr (Exists.intro hw.choose ((hsame_col hw.choose).trans hw.choose_spec)))
    dsimp only [needsPlusOne]; rw [heq.1, heq.2]; exact Nat.le_refl _
  have hbud := budget_stay hinv hstep hnp_le hsp_stay hback
  have hrF_spec : (cfg'.crashed rF = false -> cfg'.pos rF = u' /\ Not (mode = .gammaFCrashedSame)) /\
      (cfg'.crashed rF = true -> cfg'.pos rF = u /\
        ((mode = .safeLive \/ mode = .safeBDead) -> cfg.crashed rF = false)) := by
    by_cases hcrF : cfg.crashed rF = true
    . have hsr := hstep.step_rule rF; rw [ite_eq_left hcrF] at hsr
      have hcrF' := hstep.crashed_mono rF hcrF
      refine And.intro (fun hf => absurd hcrF' (by rw [hf]; decide))
        (fun _ => And.intro (hsr.1.trans hrF.2.1) (fun hm => by
          rcases hm with rfl | rfl <;> exact absurd (hrF.2.2.2 (by decide)) (by rw [hcrF]; decide)))
    . have hcrf0 : cfg.crashed rF = false := Bool.eq_false_iff.mpr hcrF
      have hev := (eval_F1 hinv hstep (Exists.intro rB (And.intro hrB.1 hrB.2.1)) hcrf0 hrF.1 hrF.2.1).2
      refine And.intro (fun hcr' => And.intro (by rw [ite_eq_right (by rw [hcr']; decide)] at hev; exact hev) ?_) ?_
      . intro hm; have hmf := hrF.2.2.1 hm
        have hcr'm := hstep.crashed_mono rF hmf
        rw [hcr'm] at hcr'; cases hcr'
      . intro hcr'; rw [ite_eq_left hcr'] at hev
        exact And.intro hev (fun _ => hcrf0)
  have hrB_spec : (cfg'.crashed rB = false -> cfg'.pos rB = u) /\
      (cfg'.crashed rB = true -> cfg'.pos rB = walk (ringTrack n (by omega)) u d 1) := by
    by_cases hcrB : cfg.crashed rB = true
    . have hsr := hstep.step_rule rB; rw [ite_eq_left hcrB] at hsr
      have hcrB' := hstep.crashed_mono rB hcrB
      exact And.intro (fun hf => absurd hcrB' (by rw [hf]; decide)) (fun _ => hsr.1.trans hrB.2.1)
    . have hcrb0 : cfg.crashed rB = false := Bool.eq_false_iff.mpr hcrB
      have hev := (eval_B1 hinv hstep (Exists.intro rF (And.intro hrF.1 hrF.2.1)) hcrb0 hrB.1 hrB.2.1).2
      refine And.intro (fun hcr' => by rw [ite_eq_right (by rw [hcr']; decide)] at hev; exact hev)
        (fun hcr' => by rw [ite_eq_left hcr'] at hev; exact hev)
  have hnot_near : cfg'.crashed rB = true ->
      forall rB1, cfg'.col rB1 = .B m -> cfg'.crashed rB1 = true /\
        forall b : Bool, Not (cfg'.pos rB1 = walk (ringTrack n (by omega)) u' b 1) := by
    intro hcrB' rB1 hc1
    have heqr := huniq_B' rB1 rB hc1 ((hsame_col rB).trans hrB.1)
    rw [heqr]; refine And.intro hcrB' ?_
    have hpB := hrB_spec.2 hcrB'; rw [hpB]
    have hnn := (notNear_opp n hn u (!d)).2
    rw [Bool.not_not] at hnn
    intro b he; exact hnn b he
  have hu_nbr : u = walk (ringTrack n (by omega)) u' d 1 :=
    (ring_walk_cancel hn u (!d)).symm.trans (by rw [Bool.not_not])
  by_cases hFcr : cfg'.crashed rF = true <;> by_cases hBcr : cfg'.crashed rB = true
  . have hnnB := hnot_near hBcr rB ((hsame_col rB).trans hrB.1)
    have hinv' : Alg1Inv n f hn .gammaFB m u' d cfg' := Alg1Inv.mk hall_look' hstep.crashed_bound
      hlive_sp_u' hlive_sp_uniq' hlive_FB' hall_FB' huniq_F' huniq_B' hbud.1 hbud.2
      (Exists.intro rF (And.intro ((hsame_col rF).trans hrF.1)
        (And.intro hFcr (by rw [(hrF_spec.2 hFcr).1, <- hu_nbr]))))
      (Exists.intro rB (And.intro ((hsame_col rB).trans hrB.1) (And.intro hBcr hnnB.2)))
    refine Exists.intro .gammaFB (And.intro hinv'
      (And.intro (fun hs he => by
        exfalso; have hcrF0 := (hrF_spec.2 hFcr).2 (Or.inl hs)
        have := numCrashed_strict_of_crash hstep hcrF0 hFcr; omega)
        (fun _ => And.intro
          (fun hs => And.intro
            (numCrashed_strict_of_crash hstep ((hrF_spec.2 hFcr).2 (Or.inl hs)) hFcr)
            (Exists.intro rF (And.intro (Or.inl hrF.1) hFcr)))
          (And.intro (fun hs => Or.inr (numCrashed_strict_of_crash hstep ((hrF_spec.2 hFcr).2 (Or.inr hs)) hFcr))
            (fun _ => by dsimp only [phaseRank]; omega)))))
  . have hBnc : cfg'.crashed rB = false := Bool.eq_false_iff.mpr hBcr
    have hinv' : Alg1Inv n f hn .gammaF m u' d cfg' := Alg1Inv.mk hall_look' hstep.crashed_bound
      hlive_sp_u' hlive_sp_uniq' hlive_FB' hall_FB' huniq_F' huniq_B' hbud.1 hbud.2
      (Exists.intro rF (And.intro ((hsame_col rF).trans hrF.1)
        (And.intro hFcr (by rw [(hrF_spec.2 hFcr).1, <- hu_nbr]))))
      (Exists.intro rB (And.intro ((hsame_col rB).trans hrB.1)
        (And.intro hBnc (by rw [hrB_spec.1 hBnc, <- hu_nbr]))))
    refine Exists.intro .gammaF (And.intro hinv'
      (And.intro (fun hs he => by
        exfalso; have hcrF0 := (hrF_spec.2 hFcr).2 (Or.inl hs)
        have := numCrashed_strict_of_crash hstep hcrF0 hFcr; omega)
        (fun _ => And.intro
          (fun hs => And.intro
            (numCrashed_strict_of_crash hstep ((hrF_spec.2 hFcr).2 (Or.inl hs)) hFcr)
            (Exists.intro rF (And.intro (Or.inl hrF.1) hFcr)))
          (And.intro (fun hs => Or.inr (numCrashed_strict_of_crash hstep ((hrF_spec.2 hFcr).2 (Or.inr hs)) hFcr))
            (fun _ => by dsimp only [phaseRank]; omega)))))
  . have hFnc : cfg'.crashed rF = false := Bool.eq_false_iff.mpr hFcr
    have hinv' : Alg1Inv n f hn .gammaB m u' d cfg' := Alg1Inv.mk hall_look' hstep.crashed_bound
      hlive_sp_u' hlive_sp_uniq' hlive_FB' hall_FB' huniq_F' huniq_B' hbud.1 hbud.2
      (Exists.intro rF (And.intro ((hsame_col rF).trans hrF.1) (And.intro hFnc (hrF_spec.1 hFnc).1)))
      (hnot_near hBcr)
    refine Exists.intro .gammaB (And.intro hinv'
      (And.intro (fun hs he => by
        exfalso; have hcrB0 := hrB.2.2.1 hs
        have := numCrashed_strict_of_crash hstep hcrB0 hBcr; omega)
        (fun _ => And.intro
          (fun hs => And.intro
            (numCrashed_strict_of_crash hstep (hrB.2.2.1 hs) hBcr)
            (Exists.intro rB (And.intro (Or.inr hrB.1) hBcr)))
          (And.intro (fun _ => Or.inl (by dsimp only [phaseRank]; omega))
            (fun hgam => absurd hgam (hrF_spec.1 hFnc).2)))))
  . have hFnc : cfg'.crashed rF = false := Bool.eq_false_iff.mpr hFcr
    have hBnc : cfg'.crashed rB = false := Bool.eq_false_iff.mpr hBcr
    have hinv' : Alg1Inv n f hn .safeLive m u' d cfg' := Alg1Inv.mk hall_look' hstep.crashed_bound
      hlive_sp_u' hlive_sp_uniq' hlive_FB' hall_FB' huniq_F' huniq_B' hbud.1 hbud.2
      (Exists.intro rF (And.intro ((hsame_col rF).trans hrF.1) (And.intro hFnc (hrF_spec.1 hFnc).1)))
      (Exists.intro rB (And.intro ((hsame_col rB).trans hrB.1)
        (And.intro hBnc (by rw [hrB_spec.1 hBnc, <- hu_nbr]))))
    exact Exists.intro .safeLive (And.intro hinv'
      (And.intro (fun _ _ => rfl) (fun hne => absurd rfl hne)))

/-- Shared invariant constructor and `minLiveSpare` drop helper for spare-shift transitions. -/
private theorem minLiveSpare_shift {n f : Nat} {hn : 4 <= n}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hno0 : Not (hasLiveSpare cfg 0 = true))
    (hex : exists r, cfg.crashed r = false /\ exists i : Fin f, cfg.col r = .S i)
    (hnc_eq : numCrashed cfg' = numCrashed cfg)
    (hsp_shift : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> 0 < i.val ->
      (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
      (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .S (Fin.mk (i.val - 1) (by omega)))) :
    minLiveSpare cfg' < minLiveSpare cfg := by
  have hm_spec := minLiveSpare_spec cfg
  cases hex with | intro rsp hrsp => cases hrsp.2 with | intro isp hisp =>
  have hle_f : minLiveSpare cfg < f := Nat.lt_of_le_of_lt
    (hm_spec.2.2.2 isp.val ((hasLiveSpare_iff cfg isp.val).mpr
      (Exists.intro rsp (And.intro hrsp.1 (by rw [hisp]; rfl))))) isp.isLt
  have hpos0 : 0 < minLiveSpare cfg := by
    by_cases hp : 0 < minLiveSpare cfg
    . exact hp
    . have hm0 : minLiveSpare cfg = 0 := by omega
      have hhl := hm_spec.2.2.1 hle_f; rw [hm0] at hhl; exact absurd hhl hno0
  cases (hasLiveSpare_iff cfg (minLiveSpare cfg)).mp (hm_spec.2.2.1 hle_f) with | intro rmin hrm =>
  cases hsc : cfg.col rmin with
  | F _ => rw [hsc] at hrm; cases hrm.2
  | B _ => rw [hsc] at hrm; cases hrm.2
  | S imin =>
    rw [hsc] at hrm; simp only [spareIdx?] at hrm
    have him : imin.val = minLiveSpare cfg := Option.some.inj hrm.2
    have hcr'_min : cfg'.crashed rmin = false := by
      by_cases hc : cfg'.crashed rmin = true
      . have hlt := numCrashed_strict_of_crash hstep hrm.1 hc; omega
      . exact Bool.eq_false_iff.mpr hc
    have hc'_min := (hsp_shift rmin imin hrm.1 hsc (by omega)).1 hcr'_min
    have hl' : hasLiveSpare cfg' (minLiveSpare cfg - 1) = true := (hasLiveSpare_iff cfg' _).mpr
      (Exists.intro rmin (And.intro hcr'_min (by rw [hc'_min]; simp only [spareIdx?, him])))
    have hle' := (minLiveSpare_spec cfg').2.2.2 _ hl'
    omega

private def alg1FSpec (n f : Nat) (hn : 4 <= n) (mode : Alg1Mode)
    (m : Fin (f + 1)) (u : Fin n) (d : Bool)
    (cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)) : Prop :=
  match mode with
  | .safeLive | .safeBDead | .gammaB =>
    exists rF, cfg.col rF = .F m /\ cfg.crashed rF = false /\ cfg.pos rF = u
  | .gammaF | .gammaFDeadB | .gammaFB =>
    exists rF, cfg.col rF = .F m /\ cfg.crashed rF = true /\
      cfg.pos rF = walk (ringTrack n (by omega)) u d 1
  | .gammaCrashF | .gammaFCrashedSame =>
    exists rF, cfg.col rF = .F m /\ cfg.crashed rF = true /\ cfg.pos rF = u
  | .gammaWaitB | .gammaCrashB => forall r, Not (cfg.col r = .F m)

private def alg1BSpec (n f : Nat) (hn : 4 <= n) (mode : Alg1Mode)
    (m : Fin (f + 1)) (u : Fin n) (d : Bool)
    (cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)) : Prop :=
  match mode with
  | .safeLive | .gammaF =>
    exists rB, cfg.col rB = .B m /\ cfg.crashed rB = false /\
      cfg.pos rB = walk (ringTrack n (by omega)) u d 1
  | .safeBDead | .gammaFDeadB =>
    exists rB, cfg.col rB = .B m /\ cfg.crashed rB = true /\
      cfg.pos rB = walk (ringTrack n (by omega)) u d 1
  | .gammaWaitB | .gammaFCrashedSame =>
    exists rB, cfg.col rB = .B m /\ cfg.pos rB = walk (ringTrack n (by omega)) u d 1
  | .gammaFB =>
    exists rB, cfg.col rB = .B m /\ cfg.crashed rB = true /\
      forall b : Bool, Not (cfg.pos rB = walk (ringTrack n (by omega)) u b 1)
  | .gammaB | .gammaCrashF =>
    forall rB, cfg.col rB = .B m -> cfg.crashed rB = true /\
      forall b : Bool, Not (cfg.pos rB = walk (ringTrack n (by omega)) u b 1)
  | .gammaCrashB =>
    exists rB, cfg.col rB = .B m /\ cfg.crashed rB = true /\ cfg.pos rB = u

/-- Common invariant builder for all spare-shift steps keeping `u` unchanged. -/
private theorem shift_mode_common {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg) (hmode : Not (mode = .safeLive))
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (m' : Fin (f + 1)) (hm_step : m'.val = m.val \/ m'.val = m.val + 1)
    (hsp_all : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      cfg'.pos r = u /\
      (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F m') /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F m')) /\
      (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/
                      cfg'.col r = .S (Fin.mk (i.val - 1) (by omega)))))
    (hFB_no_S : forall r, cfg.crashed r = false ->
      Not (exists i : Fin f, cfg.col r = .S i) -> Not (exists i : Fin f, cfg'.col r = .S i))
    (hFB_live : forall r (k : Fin (f + 1)), cfg'.crashed r = false ->
      (cfg'.col r = .F k \/ cfg'.col r = .B k) -> k = m')
    (hFB_all : forall r (k : Fin (f + 1)), (cfg'.col r = .F k \/ cfg'.col r = .B k) -> k.val <= m'.val)
    (huniqF' : forall r1 r2, cfg'.col r1 = .F m' -> cfg'.col r2 = .F m' -> r1 = r2)
    (huniqB' : forall r1 r2, cfg'.col r1 = .B m' -> cfg'.col r2 = .B m' -> r1 = r2)
    (hslack : m'.val + needsPlusOne cfg' m' <= m.val + needsPlusOne cfg m +
      (if m'.val = m.val then 0 else
        countFin (f + 2) (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m))) +
      countFin (f + 2) (fun r => newCrashNotFB cfg cfg' m' r &&
        !decide (exists k : Fin f, cfg.col r = .S k /\ 1 <= k.val)) +
      (if hasLiveSpare cfg 0 then 0 else 1))
    (mode' : Alg1Mode) (d' : Bool)
    (hf_spec' : alg1FSpec n f hn mode' m' u d' cfg')
    (hb_spec' : alg1BSpec n f hn mode' m' u d' cfg') :
    Alg1Inv n f hn mode' m' u d' cfg' := by
  have hsp_shift : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> 0 < i.val ->
      (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
      (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) :=
    fun r i hcr hc hp => (hsp_all r i hcr hc).2.2 hp
  have hback : forall r (i : Fin f), cfg'.crashed r = false -> cfg'.col r = .S i ->
      cfg.crashed r = false /\ exists k : Fin f, k.val = i.val + 1 /\ cfg.col r = .S k := by
    intro r i hcr' hcol'
    have hcr : cfg.crashed r = false := Bool.eq_false_iff.mpr fun ht => by
      rw [hstep.crashed_mono r ht] at hcr'; cases hcr'
    cases hc0 : cfg.col r with
    | F _ =>
      exfalso; exact hFB_no_S r hcr (fun h => by cases h with | intro j hj => rw [hc0] at hj; cases hj)
        (Exists.intro i hcol')
    | B _ =>
      exfalso; exact hFB_no_S r hcr (fun h => by cases h with | intro j hj => rw [hc0] at hj; cases hj)
        (Exists.intro i hcol')
    | S j =>
      have hs := hsp_all r j hcr hc0
      by_cases hj0 : j.val = 0
      . exfalso; have hc' := (hs.2.1 hj0).1 hcr'; rw [hcol'] at hc'; cases hc'
      . have hc' := (hs.2.2 (by omega)).1 hcr'; rw [hcol'] at hc'
        have hv := congrArg Fin.val (Alg1Col.S.inj hc')
        dsimp only at hv
        exact And.intro hcr (Exists.intro j (And.intro (by omega) rfl))
  have hlive_sp_u' : forall r (i : Fin f), cfg'.crashed r = false -> cfg'.col r = .S i -> cfg'.pos r = u := by
    intro r i hcr' hcol'; have hb := hback r i hcr' hcol'
    cases hb.2 with | intro k hk => exact (hsp_all r k hb.1 hk.2).1
  have hlive_sp_uniq' : forall r1 r2 (i : Fin f), cfg'.crashed r1 = false -> cfg'.crashed r2 = false ->
      cfg'.col r1 = .S i -> cfg'.col r2 = .S i -> r1 = r2 := by
    intro r1 r2 i h1 h2 hc1 hc2
    have b1 := hback r1 i h1 hc1; have b2 := hback r2 i h2 hc2
    cases b1.2 with | intro k1 hk1 => cases b2.2 with | intro k2 hk2 =>
    have hkeq : k1 = k2 := Fin.ext (hk1.1.trans hk2.1.symm)
    rw [hkeq] at hk1
    exact hinv.live_spares_uniq r1 r2 k2 b1.1 b2.1 hk1.2 hk2.2
  have hbud := budget_shift hinv hmode hstep m' hm_step hsp_shift hback hslack
  refine Alg1Inv.mk (fun r => (hstep.all_look r).2) hstep.crashed_bound hlive_sp_u'
    hlive_sp_uniq' hFB_live hFB_all huniqF' huniqB' hbud.1 hbud.2 ?_ ?_
  . cases mode' <;> exact hf_spec'
  . cases mode' <;> exact hb_spec'

/-- Postcondition shape for `alg1_step_preserves` and recovery measure termination. -/
private def StepRel {n f : Nat} {hn : 4 <= n}
    (cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2))
    (mode mode' : Alg1Mode) (m m' : Fin (f + 1)) : Prop :=
  (mode = .safeLive -> m.val <= m'.val /\ (numCrashed cfg' = numCrashed cfg -> mode' = .safeLive)) /\
  (Not (mode = .safeLive) -> Not (mode' = .safeLive) ->
    numCrashed cfg < numCrashed cfg' \/
    (numCrashed cfg' = numCrashed cfg /\ m.val < m'.val) \/
    (numCrashed cfg' = numCrashed cfg /\ m' = m /\ phaseRank mode' < phaseRank mode) \/
    (numCrashed cfg' = numCrashed cfg /\ m' = m /\ mode' = mode /\ minLiveSpare cfg' < minLiveSpare cfg))

private theorem countFin_pos {R : Nat} (p : Fin R -> Bool) (r : Fin R) (h : p r = true) :
    1 <= countFin R p := by
  have hs := countFin_strict_of_witness (fun _ => false) p (fun _ hf => by cases hf) r rfl h
  rw [countFin_eq_zero (fun _ => false) (fun _ => rfl)] at hs; exact hs

private theorem lowCr_of_witness {T : Track} {f R : Nat}
    {cfg cfg' : Config T (Alg1Col f) 1 R} {m' : Fin (f + 1)} {r0 : Fin R}
    (hcr0 : cfg.crashed r0 = false) (hcr0' : cfg'.crashed r0 = true)
    (hneF : Not (cfg'.col r0 = .F m')) (hneB : Not (cfg'.col r0 = .B m'))
    (hnoHi : Not (exists k : Fin f, cfg.col r0 = .S k /\ 1 <= k.val)) :
    1 <= countFin R (fun r => newCrashNotFB cfg cfg' m' r &&
      !decide (exists k : Fin f, cfg.col r = .S k /\ 1 <= k.val)) := by
  have h1 : (newCrashNotFB cfg cfg' m' r0 &&
      !decide (exists k : Fin f, cfg.col r0 = .S k /\ 1 <= k.val)) = true := by
    refine Bool.and_eq_true_iff.mpr (And.intro ?_ (by rw [decide_eq_false hnoHi]; rfl))
    dsimp only [newCrashNotFB]
    exact Bool.and_eq_true_iff.mpr (And.intro
      (Bool.and_eq_true_iff.mpr (And.intro hcr0' (by rw [hcr0]; rfl)))
      (decide_eq_true (And.intro hneF hneB)))
  exact countFin_pos (fun r => newCrashNotFB cfg cfg' m' r &&
    !decide (exists k : Fin f, cfg.col r = .S k /\ 1 <= k.val)) r0 h1

private theorem spare_0_trichotomy {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (mSucc : Fin (f + 1))
    (hsp : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      cfg'.pos r = u /\
      (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F mSucc) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F mSucc)) /\
      (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/
                      cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))))) :
    (exists r0, cfg.crashed r0 = false /\ spareIdx? (cfg.col r0) = some 0 /\
      cfg'.crashed r0 = false /\ cfg'.col r0 = .F mSucc /\ cfg'.pos r0 = u /\
      (forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
        i.val = 0 -> r = r0)) \/
    (exists r0, cfg.crashed r0 = false /\ spareIdx? (cfg.col r0) = some 0 /\
      cfg'.crashed r0 = true /\ cfg'.col r0 = .F mSucc /\ cfg'.pos r0 = u /\
      numCrashed cfg < numCrashed cfg' /\
      (forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
        i.val = 0 -> r = r0)) \/
    ((forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
        Not (cfg'.col r = .F mSucc) /\ forall k : Fin (f + 1), Not (cfg'.col r = .B k)) /\
     ((exists r0, cfg.crashed r0 = false /\ exists j0 : Fin f, j0.val = 0 /\ cfg.col r0 = .S j0 /\
        cfg'.crashed r0 = true /\ cfg'.col r0 = .S j0 /\ numCrashed cfg < numCrashed cfg') \/
      (Not (hasLiveSpare cfg 0 = true)))) := by
  have noF_of_no0 : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      0 < i.val -> Not (cfg'.col r = .F mSucc) := by
    intro r i hcr hcol hp hf
    cases hcr' : cfg'.crashed r with
    | false => rw [(hsp r i hcr hcol).2.2 hp |>.1 hcr'] at hf; cases hf
    | true => cases (hsp r i hcr hcol).2.2 hp |>.2 hcr' with
      | inl h => rw [h] at hf; cases hf
      | inr h => rw [h] at hf; cases hf
  have noB_all : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      forall k : Fin (f + 1), Not (cfg'.col r = .B k) := by
    intro r i hcr hcol k hb
    by_cases hi0 : i.val = 0
    . cases hcr' : cfg'.crashed r with
      | false => rw [(hsp r i hcr hcol).2.1 hi0 |>.1 hcr'] at hb; cases hb
      | true => cases (hsp r i hcr hcol).2.1 hi0 |>.2 hcr' with
        | inl h => rw [h] at hb; cases hb
        | inr h => rw [h] at hb; cases hb
    . cases hcr' : cfg'.crashed r with
      | false => rw [(hsp r i hcr hcol).2.2 (by omega) |>.1 hcr'] at hb; cases hb
      | true => cases (hsp r i hcr hcol).2.2 (by omega) |>.2 hcr' with
        | inl h => rw [h] at hb; cases hb
        | inr h => rw [h] at hb; cases hb
  by_cases h0 : hasLiveSpare cfg 0 = true
  . cases (hasLiveSpare_iff cfg 0).mp h0 with | intro r0 hr0 =>
    cases hc0 : cfg.col r0 with
    | F _ => rw [hc0] at hr0; cases hr0.2
    | B _ => rw [hc0] at hr0; cases hr0.2
    | S j0 =>
      rw [hc0] at hr0; simp only [spareIdx?] at hr0
      have hj0 : j0.val = 0 := Option.some.inj hr0.2
      have huniq0 : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
          i.val = 0 -> r = r0 := by
        intro r i hcr hcol hi0
        have heqi : i = j0 := Fin.ext (hi0.trans hj0.symm)
        rw [heqi] at hcol
        exact hinv.live_spares_uniq r r0 j0 hcr hr0.1 hcol hc0
      have hev := (hsp r0 j0 hr0.1 hc0).2.1 hj0
      have hpos0 := (hsp r0 j0 hr0.1 hc0).1
      by_cases hcr0' : cfg'.crashed r0 = true
      . have hlt := numCrashed_strict_of_crash hstep hr0.1 hcr0'
        cases hev.2 hcr0' with
        | inl hstay =>
          right; right; constructor
          . intro r i hcr hcol; refine And.intro ?_ (noB_all r i hcr hcol)
            by_cases hi0 : i.val = 0
            . rw [huniq0 r i hcr hcol hi0, hstay]; intro hf; cases hf
            . exact noF_of_no0 r i hcr hcol (by omega)
          . exact Or.inl (Exists.intro r0 (And.intro hr0.1 (Exists.intro j0
              (And.intro hj0 (And.intro hc0 (And.intro hcr0' (And.intro hstay hlt)))))))
        | inr hF =>
          right; left
          refine Exists.intro r0 (And.intro hr0.1 (And.intro (by rw [hc0]; simp only [spareIdx?, hj0])
            (And.intro hcr0' (And.intro hF (And.intro hpos0 (And.intro hlt huniq0))))))
      . have hnc' : cfg'.crashed r0 = false := Bool.eq_false_iff.mpr hcr0'
        left
        refine Exists.intro r0 (And.intro hr0.1 (And.intro (by rw [hc0]; simp only [spareIdx?, hj0])
          (And.intro hnc' (And.intro (hev.1 hnc') (And.intro hpos0 huniq0)))))
  . right; right; constructor
    . intro r i hcr hcol
      have hne0 : Not (i.val = 0) := fun hi0 => h0 ((hasLiveSpare_iff cfg 0).mpr
        (Exists.intro r (And.intro hcr (by rw [hcol]; simp only [spareIdx?, hi0]))))
      exact And.intro (noF_of_no0 r i hcr hcol (by omega)) (noB_all r i hcr hcol)
    . exact Or.inr h0


private theorem spare_shift_FB_char {T : Track} {f R : Nat} {mSucc : Fin (f + 1)} {u : T.Pos}
    {cfg cfg' : Config T (Alg1Col f) 1 R}
    (hsp : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      cfg'.pos r = u /\
      (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F mSucc) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F mSucc)) /\
      (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/
                      cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))))) :
    forall r (i : Fin f) (k : Fin (f + 1)), cfg.crashed r = false -> cfg.col r = .S i ->
      (cfg'.col r = .F k -> k = mSucc /\ i.val = 0) /\ Not (cfg'.col r = .B k) := by
  intro r i k hcr hcol; have hs := hsp r i hcr hcol
  by_cases hi0 : i.val = 0
  . cases hcr' : cfg'.crashed r with
    | false =>
      have hc := (hs.2.1 hi0).1 hcr'
      exact And.intro (fun hf => by rw [hc] at hf; exact And.intro (Alg1Col.F.inj hf).symm hi0)
        (fun hb => by rw [hc] at hb; cases hb)
    | true => cases (hs.2.1 hi0).2 hcr' with
      | inl h0 => exact And.intro (fun hf => by rw [h0] at hf; cases hf) (fun hb => by rw [h0] at hb; cases hb)
      | inr h1 =>
        exact And.intro (fun hf => by rw [h1] at hf; exact And.intro (Alg1Col.F.inj hf).symm hi0)
          (fun hb => by rw [h1] at hb; cases hb)
  . cases hcr' : cfg'.crashed r with
    | false =>
      have hc := (hs.2.2 (by omega)).1 hcr'
      exact And.intro (fun hf => by rw [hc] at hf; cases hf) (fun hb => by rw [hc] at hb; cases hb)
    | true => cases (hs.2.2 (by omega)).2 hcr' with
      | inl h0 => exact And.intro (fun hf => by rw [h0] at hf; cases hf) (fun hb => by rw [h0] at hb; cases hb)
      | inr h1 => exact And.intro (fun hf => by rw [h1] at hf; cases hf) (fun hb => by rw [h1] at hb; cases hb)

private theorem shift_FB_props {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m mSucc m' : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hm_ge : m.val <= m'.val)
    (hsp : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      cfg'.pos r = u /\
      (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F mSucc) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F mSucc)) /\
      (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/
                      cfg'.col r = .S (Fin.mk (i.val - 1) (by omega)))))
    (hsp_allow : m' = mSucc \/
      forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> Not (cfg'.col r = .F mSucc))
    (hnonsp : forall r (k : Fin (f + 1)), cfg.crashed r = false ->
      Not (exists i : Fin f, cfg.col r = .S i) ->
      (cfg'.col r = .F k \/ cfg'.col r = .B k) -> k.val <= m'.val /\ (cfg'.crashed r = false -> k = m')) :
    (forall r (k : Fin (f + 1)), (cfg'.col r = .F k \/ cfg'.col r = .B k) -> k.val <= m'.val) /\
    (forall r (k : Fin (f + 1)), cfg'.crashed r = false -> (cfg'.col r = .F k \/ cfg'.col r = .B k) -> k = m') := by
  have hchar := spare_shift_FB_char hsp
  constructor
  . intro r k hc; by_cases hcr : cfg.crashed r = true
    . have hsr := hstep.step_rule r; rw [ite_eq_left hcr] at hsr
      rw [hsr.2] at hc; exact Nat.le_trans (hinv.all_FB_le_m r k hc) hm_ge
    . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
      by_cases hns : exists i : Fin f, cfg.col r = .S i
      . cases hns with | intro i hi =>
        cases hc with
        | inl hf =>
          have hkm := ((hchar r i k hcr0 hi).1 hf).1
          cases hsp_allow with
          | inl hm => rw [hkm, hm]; exact Nat.le_refl _
          | inr hno => rw [hkm] at hf; exact absurd hf (hno r i hcr0 hi)
        | inr hb => exact absurd hb (hchar r i k hcr0 hi).2
      . exact (hnonsp r k hcr0 hns hc).1
  . intro r k hcr' hc
    have hcr : cfg.crashed r = false := Bool.eq_false_iff.mpr fun ht => by
      rw [hstep.crashed_mono r ht] at hcr'; cases hcr'
    by_cases hns : exists i : Fin f, cfg.col r = .S i
    . cases hns with | intro i hi =>
      cases hc with
      | inl hf =>
        have hkm := ((hchar r i k hcr hi).1 hf).1
        cases hsp_allow with
        | inl hm => rw [hkm, hm]
        | inr hno => rw [hkm] at hf; exact absurd hf (hno r i hcr hi)
      | inr hb => exact absurd hb (hchar r i k hcr hi).2
    . exact (hnonsp r k hcr hns hc).2 hcr'

private theorem shift_uniq_F_of_r0 {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m mSucc : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hm_lt : m.val < mSucc.val)
    (hsp : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      cfg'.pos r = u /\
      (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F mSucc) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F mSucc)) /\
      (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/
                      cfg'.col r = .S (Fin.mk (i.val - 1) (by omega)))))
    (r0 : Fin (f + 2))
    (hu0 : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> i.val = 0 -> r = r0)
    (hnonsp : forall r, cfg.crashed r = false -> Not (exists i : Fin f, cfg.col r = .S i) ->
      Not (cfg'.col r = .F mSucc)) :
    forall r1 r2, cfg'.col r1 = .F mSucc -> cfg'.col r2 = .F mSucc -> r1 = r2 := by
  have hchar := spare_shift_FB_char hsp
  have aux : forall r, cfg'.col r = .F mSucc -> r = r0 := by
    intro r hr; by_cases hcr : cfg.crashed r = true
    . have hsr := hstep.step_rule r; rw [ite_eq_left hcr] at hsr
      rw [hsr.2] at hr; exact absurd (hinv.all_FB_le_m r mSucc (Or.inl hr)) (by omega)
    . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
      by_cases hns : exists i : Fin f, cfg.col r = .S i
      . cases hns with | intro i hi =>
        exact hu0 r i hcr0 hi ((hchar r i mSucc hcr0 hi).1 hr).2
      . exact absurd hr (hnonsp r hcr0 hns)
  intro r1 r2 h1 h2; exact (aux r1 h1).trans (aux r2 h2).symm

private theorem shift_uniq_B_of_rMain {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m mSucc : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hm_lt : m.val < mSucc.val)
    (hsp : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      cfg'.pos r = u /\
      (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F mSucc) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F mSucc)) /\
      (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/
                      cfg'.col r = .S (Fin.mk (i.val - 1) (by omega)))))
    (rMain : Fin (f + 2))
    (hnonsp : forall r, cfg.crashed r = false -> Not (exists i : Fin f, cfg.col r = .S i) -> r = rMain) :
    forall r1 r2, cfg'.col r1 = .B mSucc -> cfg'.col r2 = .B mSucc -> r1 = r2 := by
  have hchar := spare_shift_FB_char hsp
  have aux : forall r, cfg'.col r = .B mSucc -> r = rMain := by
    intro r hr; by_cases hcr : cfg.crashed r = true
    . have hsr := hstep.step_rule r; rw [ite_eq_left hcr] at hsr
      rw [hsr.2] at hr; exact absurd (hinv.all_FB_le_m r mSucc (Or.inr hr)) (by omega)
    . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
      by_cases hns : exists i : Fin f, cfg.col r = .S i
      . exact absurd hr (hchar r hns.choose mSucc hcr0 hns.choose_spec).2
      . exact hnonsp r hcr0 hns
  intro r1 r2 h1 h2; exact (aux r1 h1).trans (aux r2 h2).symm

private theorem shift_same_spares {T : Track} {f R : Nat} {m mSucc : Fin (f + 1)} {u : T.Pos}
    {cfg cfg' : Config T (Alg1Col f) 1 R}
    (hm_lt : m.val < mSucc.val)
    (hsp : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      cfg'.pos r = u /\
      (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F mSucc) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F mSucc)) /\
      (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/
                      cfg'.col r = .S (Fin.mk (i.val - 1) (by omega)))))
    (hnoF : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> Not (cfg'.col r = .F mSucc)) :
    (forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      cfg'.pos r = u /\
      (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F m) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F m)) /\
      (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/
                      cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))))) /\
    (forall r (i : Fin f) (c : Alg1Col f), cfg.crashed r = false -> cfg.col r = .S i ->
      (c = .F m \/ c = .B m) -> Not (cfg'.col r = c)) := by
  have hchar := spare_shift_FB_char hsp
  refine And.intro ?_ ?_
  . intro r i hcr hcol; have hs := hsp r i hcr hcol
    refine And.intro hs.1 (And.intro (fun hi0 => And.intro ?_ ?_) hs.2.2)
    . intro hnc'; exact absurd ((hs.2.1 hi0).1 hnc') (hnoF r i hcr hcol)
    . intro hcr'; cases (hs.2.1 hi0).2 hcr' with
      | inl h0 => exact Or.inl h0
      | inr h1 => exact absurd h1 (hnoF r i hcr hcol)
  . intro r i c hcr hcol hcm hc
    rcases hcm with rfl | rfl
    . have hm := ((hchar r i m hcr hcol).1 hc).1; exact absurd (congrArg Fin.val hm) (by omega)
    . exact absurd hc (hchar r i m hcr hcol).2

/-- Invariant preservation for all 4 modes where `F_m` and `B_m` have no live robots
(`.gammaFDeadB`, `.gammaFB`, `.gammaCrashF`, `.gammaCrashB`). -/
private theorem step_allDeadFB_shift {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hmode : mode = .gammaFDeadB \/ mode = .gammaFB \/ mode = .gammaCrashF \/ mode = .gammaCrashB)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg') :
    exists mode' m', Alg1Inv n f hn mode' m' u d cfg' /\ Not (mode' = .safeLive) /\
      (numCrashed cfg < numCrashed cfg' \/
       (numCrashed cfg' = numCrashed cfg /\ m.val < m'.val) \/
       (numCrashed cfg' = numCrashed cfg /\ m' = m /\ mode' = mode /\ minLiveSpare cfg' < minLiveSpare cfg)) := by
  have hnot_safe : Not (mode = .safeLive) := by rcases hmode with rfl | rfl | rfl | rfl <;> decide
  have hm_lt := alg1Inv_m_lt_f hinv hnot_safe
  let mSucc : Fin (f + 1) := Fin.mk (m.val + 1) (by omega)
  have hmv : mSucc.val = m.val + 1 := rfl
  have hall_dead_FB : forall r (k : Fin (f + 1)), cfg.crashed r = false ->
      Not (cfg.col r = .F k \/ cfg.col r = .B k) := by
    intro r k hcr hfb; have hk := hinv.live_FB_eq_m r k hcr hfb; rw [hk] at hfb
    have hf := hinv.f_spec; have hb := hinv.b_spec
    rcases hmode with rfl | rfl | rfl | rfl <;> simp only at hf hb <;> cases hfb with
    | inl h1 =>
      first
      | exact hf r h1
      | (cases hf with | intro rf hrf => rw [hinv.uniq_Fm r rf h1 hrf.1, hrf.2.1] at hcr; cases hcr)
    | inr h2 =>
      first
      | exact absurd (hb r h2).1 (by rw [hcr]; decide)
      | (cases hb with | intro rb hrb => rw [hinv.uniq_Bm r rb h2 hrb.1, hrb.2.1] at hcr; cases hcr)
  have hcr_keep : forall r, cfg.crashed r = true -> cfg'.crashed r = true /\ cfg'.col r = cfg.col r /\
      cfg'.pos r = cfg.pos r := by
    intro r hcr; have hsr := hstep.step_rule r; rw [ite_eq_left hcr] at hsr
    exact And.intro (hstep.crashed_mono r hcr) (And.intro hsr.2 hsr.1)
  have hcond : (Not (exists rF, cfg.col rF = .F m /\ cfg.pos rF = u) \/
        forall rB b, Not (cfg.col rB = .B m /\ cfg.pos rB = walk (ringTrack n (by omega)) u b 1)) /\
      (forall rB b, cfg.col rB = .B m -> cfg.pos rB = walk (ringTrack n (by omega)) u b 1 ->
        exists rF, cfg.col rF = .F m /\ cfg.pos rF = walk (ringTrack n (by omega)) u b 1) := by
    have hf := hinv.f_spec; have hb := hinv.b_spec
    rcases hmode with rfl | rfl | rfl | rfl <;> simp only at hf hb
    . refine And.intro (Or.inl fun hrf => ?_) (fun rB b hc hp => ?_)
      . cases hrf with | intro rf' hrf' => cases hf with | intro rF h =>
        rw [hinv.uniq_Fm rf' rF hrf'.1 h.1, h.2.2] at hrf'; exact ringMove_ne_self n hn u d hrf'.2
      . cases hb with | intro rB0 hB0 => cases hf with | intro rF hF =>
        rw [hinv.uniq_Bm rB rB0 hc hB0.1, hB0.2.2] at hp
        have hbd : b = d := by
          cases b <;> cases d <;> first | rfl | exact absurd hp (ringMove_true_ne_false n hn u) |
            exact absurd hp.symm (ringMove_true_ne_false n hn u)
        rw [hbd]; exact Exists.intro rF (And.intro hF.1 hF.2.2)
    . refine And.intro (Or.inr fun rB b hcp => ?_) (fun rB b hc hp => ?_)
      . cases hb with | intro rB0 h => rw [hinv.uniq_Bm rB rB0 hcp.1 h.1] at hcp; exact h.2.2 b hcp.2
      . cases hb with | intro rB0 h => rw [hinv.uniq_Bm rB rB0 hc h.1] at hp; exact absurd hp (h.2.2 b)
    . refine And.intro (Or.inr fun rB b hcp => (hb rB hcp.1).2 b hcp.2)
        (fun rB b hc hp => absurd hp ((hb rB hc).2 b))
    . refine And.intro (Or.inr fun rB b hcp => ?_) (fun rB b hc hp => ?_)
      . cases hb with | intro rB0 h =>
        rw [hinv.uniq_Bm rB rB0 hcp.1 h.1, h.2.2] at hcp; exact ringMove_ne_self n hn u b hcp.2.symm
      . cases hb with | intro rB0 h =>
        rw [hinv.uniq_Bm rB rB0 hc h.1, h.2.2] at hp; exact absurd hp.symm (ringMove_ne_self n hn u b)
  have hsp : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      cfg'.pos r = u /\
      (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F mSucc) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F mSucc)) /\
      (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/
                      cfg'.col r = .S (Fin.mk (i.val - 1) (by omega)))) := by
    intro r i hcr hcol
    have hev := eval_S_shift hinv hstep hm_lt false (by dsimp only; exact hcond) hcr hcol
    dsimp only at hev; rw [ite_eq_right (by decide)] at hev; exact hev
  have hnonsp_false : forall r, cfg.crashed r = false -> Not (exists i : Fin f, cfg.col r = .S i) -> False := by
    intro r hcr hns; cases hcol : cfg.col r with
    | S i => exact hns (Exists.intro i hcol)
    | F k => exact hall_dead_FB r k hcr (Or.inl hcol)
    | B k => exact hall_dead_FB r k hcr (Or.inr hcol)
  have hold2 : 2 <= needsPlusOne cfg m +
      countFin (f + 2) (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m)) := by
    have cw : forall r, cfg.crashed r = true -> (cfg.col r = .F m \/ cfg.col r = .B m) ->
        1 <= countFin (f + 2) (fun x => cfg.crashed x && decide (cfg.col x = .F m \/ cfg.col x = .B m)) :=
      fun r hc hfb => countFin_pos _ r (Bool.and_eq_true_iff.mpr (And.intro hc (decide_eq_true hfb)))
    have cw2 : forall r1 r2, Not (r1 = r2) -> cfg.crashed r1 = true -> cfg.crashed r2 = true ->
        cfg.col r1 = .F m -> cfg.col r2 = .B m ->
        2 <= countFin (f + 2) (fun x => cfg.crashed x && decide (cfg.col x = .F m \/ cfg.col x = .B m)) := by
      intro r1 r2 hne h1 h2 hc1 hc2
      let p2 (x : Fin (f + 2)) := cfg.crashed x && decide (cfg.col x = .F m \/ cfg.col x = .B m)
      have h1_le := countFin_strict_of_witness (fun x => decide (x = r1) && p2 x) p2
        (fun x h => (Bool.and_eq_true_iff.mp h).2) r2
        (Bool.and_eq_false_iff.mpr (Or.inl (decide_eq_false (fun he => hne he.symm))))
        (Bool.and_eq_true_iff.mpr (And.intro h2 (decide_eq_true (Or.inr hc2))))
      have h0_pos : 1 <= countFin (f + 2) (fun x => decide (x = r1) && p2 x) :=
        countFin_pos _ r1 (Bool.and_eq_true_iff.mpr (And.intro (decide_eq_true rfl)
          (Bool.and_eq_true_iff.mpr (And.intro h1 (decide_eq_true (Or.inl hc1))))))
      dsimp only [p2] at h1_le h0_pos; omega
    have hf := hinv.f_spec; have hb := hinv.b_spec
    rcases hmode with rfl | rfl | rfl | rfl <;> simp only at hf hb
    . cases hf with | intro rf hrf => cases hb with | intro rb hrb =>
      have h := cw2 rf rb (fun he => by rw [he, hrb.1] at hrf; cases hrf.1) hrf.2.1 hrb.2.1 hrf.1 hrb.1; omega
    . cases hf with | intro rf hrf => cases hb with | intro rb hrb =>
      have h := cw2 rf rb (fun he => by rw [he, hrb.1] at hrf; cases hrf.1) hrf.2.1 hrb.2.1 hrf.1 hrb.1; omega
    . cases hf with | intro rf hrf =>
      by_cases hcb : hasColor cfg (.B m) = true
      . cases (hasColor_iff cfg (.B m)).mp hcb with | intro rb hrb =>
        have h := cw2 rf rb (fun he => by rw [he, hrb] at hrf; cases hrf.1) hrf.2.1 (hb rb hrb).1 hrf.1 hrb; omega
      . have hcf : hasColor cfg (.B m) = false := Bool.eq_false_iff.mpr hcb
        have hnp : needsPlusOne cfg m = 1 := by dsimp only [needsPlusOne]; rw [hcf]; cases hasColor cfg (.F m) <;> rfl
        have := cw rf hrf.2.1 (Or.inl hrf.1); omega
    . cases hb with | intro rb hrb =>
      have hff : hasColor cfg (.F m) = false := Bool.eq_false_iff.mpr fun h =>
        let hw := (hasColor_iff cfg (.F m)).mp h; hf hw.choose hw.choose_spec
      have hnp : needsPlusOne cfg m = 1 := by dsimp only [needsPlusOne]; rw [hff]; rfl
      have := cw rb hrb.2.1 (Or.inr hrb.1); omega
  have hchar := spare_shift_FB_char hsp
  have hno_B_succ : forall r, Not (cfg'.col r = .B mSucc) := by
    intro r hb; by_cases hcr : cfg.crashed r = true
    . rw [(hcr_keep r hcr).2.1] at hb; exact absurd (hinv.all_FB_le_m r mSucc (Or.inr hb)) (by omega)
    . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
      by_cases hns : exists i : Fin f, cfg.col r = .S i
      . exact (hchar r hns.choose mSucc hcr0 hns.choose_spec).2 hb
      . exact hnonsp_false r hcr0 hns
  have hFB_succ := shift_FB_props hinv hstep (by omega : m.val <= mSucc.val) hsp (Or.inl rfl)
    (fun r _ hcr hns _ => absurd hns (fun h => hnonsp_false r hcr h))
  have huniqB_succ : forall r1 r2, cfg'.col r1 = .B mSucc -> cfg'.col r2 = .B mSucc -> r1 = r2 :=
    fun r1 _ h1 _ => absurd h1 (hno_B_succ r1)
  have hnp_succ_le : needsPlusOne cfg' mSucc <= 1 := by
    dsimp only [needsPlusOne]; cases hasColor cfg' (.F mSucc) && hasColor cfg' (.B mSucc) <;> decide
  rcases spare_0_trichotomy hinv hstep mSucc hsp with htri | htri | htri
  . cases htri with | intro r0 hr0 =>
    have huniqF := shift_uniq_F_of_r0 hinv hstep (by omega : m.val < mSucc.val) hsp r0
      hr0.2.2.2.2.2 (fun r hcr hns _ => hnonsp_false r hcr hns)
    have hinv' := shift_mode_common hinv hnot_safe hstep mSucc (Or.inr rfl) hsp
      (fun r hcr hns _ => hnonsp_false r hcr hns) hFB_succ.2 hFB_succ.1 huniqF huniqB_succ
      (by rw [hmv, ite_eq_right (by omega)]; omega) .gammaB d
      (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
      (fun rB hb => absurd hb (hno_B_succ rB))
    refine Exists.intro .gammaB (Exists.intro mSucc (And.intro hinv' (And.intro (by decide) ?_)))
    by_cases hcr_eq : numCrashed cfg' = numCrashed cfg
    . exact Or.inr (Or.inl (And.intro hcr_eq (by omega)))
    . exact Or.inl (by have hm := numCrashed_mono hstep; omega)
  . cases htri with | intro r0 hr0 =>
    have huniqF := shift_uniq_F_of_r0 hinv hstep (by omega : m.val < mSucc.val) hsp r0
      hr0.2.2.2.2.2.2 (fun r hcr hns _ => hnonsp_false r hcr hns)
    have hinv' := shift_mode_common hinv hnot_safe hstep mSucc (Or.inr rfl) hsp
      (fun r hcr hns _ => hnonsp_false r hcr hns) hFB_succ.2 hFB_succ.1 huniqF huniqB_succ
      (by rw [hmv, ite_eq_right (by omega)]; omega) .gammaCrashF d
      (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
      (fun rB hb => absurd hb (hno_B_succ rB))
    exact Exists.intro .gammaCrashF (Exists.intro mSucc (And.intro hinv'
      (And.intro (by decide) (Or.inl hr0.2.2.2.2.2.1))))
  . cases htri with | intro hnoF_sp hwit =>
    have hs_m := shift_same_spares (by omega : m.val < mSucc.val) hsp
      (fun r i hcr hc => (hnoF_sp r i hcr hc).1)
    have hFB_m := shift_FB_props hinv hstep (Nat.le_refl m.val) hsp
      (Or.inr fun r i hcr hcol => (hnoF_sp r i hcr hcol).1)
      (fun r _ hcr hns _ => absurd hns (fun h => hnonsp_false r hcr h))
    have heqFB : forall r (c : Alg1Col f), (c = .F m \/ c = .B m) -> (cfg'.col r = c <-> cfg.col r = c) := by
      intro r c hcm; constructor
      . intro hc'; by_cases hcr : cfg.crashed r = true
        . rw [(hcr_keep r hcr).2.1] at hc'; exact hc'
        . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
          by_cases hns : exists i : Fin f, cfg.col r = .S i
          . exact absurd hc' (hs_m.2 r hns.choose c hcr0 hns.choose_spec hcm)
          . exact absurd hns (fun h => hnonsp_false r hcr0 h)
      . intro hc; have hcr : cfg.crashed r = true := by
          cases hcr0 : cfg.crashed r with
          | true => rfl
          | false =>
            exact absurd (Or.elim hcm (fun h => Or.inl (hc.trans h)) (fun h => Or.inr (hc.trans h)))
              (hall_dead_FB r m hcr0)
        exact (hcr_keep r hcr).2.1.trans hc
    have huniqF : forall r1 r2, cfg'.col r1 = .F m -> cfg'.col r2 = .F m -> r1 = r2 :=
      fun r1 r2 h1 h2 => hinv.uniq_Fm r1 r2 ((heqFB r1 (.F m) (Or.inl rfl)).mp h1)
        ((heqFB r2 (.F m) (Or.inl rfl)).mp h2)
    have huniqB : forall r1 r2, cfg'.col r1 = .B m -> cfg'.col r2 = .B m -> r1 = r2 :=
      fun r1 r2 h1 h2 => hinv.uniq_Bm r1 r2 ((heqFB r1 (.B m) (Or.inr rfl)).mp h1)
        ((heqFB r2 (.B m) (Or.inr rfl)).mp h2)
    have hnp_eq : needsPlusOne cfg' m = needsPlusOne cfg m := by
      have f1 : hasColor cfg' (.F m) = hasColor cfg (.F m) := Bool.eq_iff_iff.mpr
        (Iff.intro
          (fun h => let w := (hasColor_iff cfg' _).mp h
            (hasColor_iff cfg _).mpr
              (Exists.intro w.choose ((heqFB w.choose (.F m) (Or.inl rfl)).mp w.choose_spec)))
          (fun h => let w := (hasColor_iff cfg _).mp h
            (hasColor_iff cfg' _).mpr
              (Exists.intro w.choose ((heqFB w.choose (.F m) (Or.inl rfl)).mpr w.choose_spec))))
      have b1 : hasColor cfg' (.B m) = hasColor cfg (.B m) := Bool.eq_iff_iff.mpr
        (Iff.intro
          (fun h => let w := (hasColor_iff cfg' _).mp h
            (hasColor_iff cfg _).mpr
              (Exists.intro w.choose ((heqFB w.choose (.B m) (Or.inr rfl)).mp w.choose_spec)))
          (fun h => let w := (hasColor_iff cfg _).mp h
            (hasColor_iff cfg' _).mpr
              (Exists.intro w.choose ((heqFB w.choose (.B m) (Or.inr rfl)).mpr w.choose_spec))))
      dsimp only [needsPlusOne]; rw [f1, b1]
    have hf_same : alg1FSpec n f hn mode m u d cfg' := by
      have hf := hinv.f_spec
      rcases hmode with rfl | rfl | rfl | rfl <;> simp only [alg1FSpec] at hf |-
      . cases hf with | intro rF h =>
        have hk := hcr_keep rF h.2.1
        exact Exists.intro rF (And.intro (hk.2.1.trans h.1) (And.intro hk.1 (hk.2.2.trans h.2.2)))
      . cases hf with | intro rF h =>
        have hk := hcr_keep rF h.2.1
        exact Exists.intro rF (And.intro (hk.2.1.trans h.1) (And.intro hk.1 (hk.2.2.trans h.2.2)))
      . cases hf with | intro rF h =>
        have hk := hcr_keep rF h.2.1
        exact Exists.intro rF (And.intro (hk.2.1.trans h.1) (And.intro hk.1 (hk.2.2.trans h.2.2)))
      . exact fun r hr => hf r ((heqFB r (.F m) (Or.inl rfl)).mp hr)
    have hb_same : alg1BSpec n f hn mode m u d cfg' := by
      have hb := hinv.b_spec
      rcases hmode with rfl | rfl | rfl | rfl <;> simp only [alg1BSpec] at hb |-
      . cases hb with | intro rB h =>
        have hk := hcr_keep rB h.2.1
        exact Exists.intro rB (And.intro (hk.2.1.trans h.1) (And.intro hk.1 (hk.2.2.trans h.2.2)))
      . cases hb with | intro rB h =>
        have hk := hcr_keep rB h.2.1
        exact Exists.intro rB (And.intro (hk.2.1.trans h.1) (And.intro hk.1 (by rw [hk.2.2]; exact h.2.2)))
      . intro rB hr; have hk := hb rB ((heqFB rB (.B m) (Or.inr rfl)).mp hr)
        have hkeep := hcr_keep rB hk.1; exact And.intro hkeep.1 (by rw [hkeep.2.2]; exact hk.2)
      . cases hb with | intro rB h =>
        have hk := hcr_keep rB h.2.1
        exact Exists.intro rB (And.intro (hk.2.1.trans h.1) (And.intro hk.1 (hk.2.2.trans h.2.2)))
    have hinv' := shift_mode_common hinv hnot_safe hstep m (Or.inl rfl) hs_m.1
      (fun r hcr hns _ => hnonsp_false r hcr hns) hFB_m.2 hFB_m.1 huniqF huniqB
      (by rw [hnp_eq]; omega) mode d hf_same hb_same
    refine Exists.intro mode (Exists.intro m (And.intro hinv' (And.intro hnot_safe ?_)))
    cases hwit with
    | inl hc0 => cases hc0 with | intro _ hr0 => cases hr0.2 with | intro _ hj0 => exact Or.inl hj0.2.2.2.2
    | inr hno0 =>
      by_cases hcr_eq : numCrashed cfg' = numCrashed cfg
      . right; right; exact And.intro hcr_eq (And.intro rfl (And.intro rfl
          (minLiveSpare_shift (hn := hn) hstep hno0 (alg1Inv_exists_live_spare hinv hnot_safe) hcr_eq
            (fun r i hcr hc hp => (hsp r i hcr hc).2.2 hp))))
      . left; have hm := numCrashed_mono hstep; omega

/-- Invariant preservation from `.gammaWaitB` under `FsyncCycleStep`. -/
private theorem step_gammaWaitB {n f : Nat} {hn : 4 <= n}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn .gammaWaitB m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg') :
    exists mode', Alg1Inv n f hn mode' m u d cfg' /\
      (Not (mode' = .safeLive) ->
        numCrashed cfg < numCrashed cfg' \/
        (numCrashed cfg' = numCrashed cfg /\ phaseRank mode' < phaseRank .gammaWaitB) \/
        (numCrashed cfg' = numCrashed cfg /\ mode' = .gammaWaitB /\
          minLiveSpare cfg' < minLiveSpare cfg)) := by
  have hm_lt := alg1Inv_m_lt_f hinv (by decide : Not (Alg1Mode.gammaWaitB = .safeLive))
  have hf0 : forall r, Not (cfg.col r = .F m) := hinv.f_spec
  cases hinv.b_spec with | intro rB hrB =>
  have hB_keep : cfg'.pos rB = walk (ringTrack n (by omega)) u d 1 /\ cfg'.col rB = .B m := by
    by_cases hcrB : cfg.crashed rB = true
    . have hsr := hstep.step_rule rB; rw [ite_eq_left hcrB] at hsr
      exact And.intro (hsr.1.trans hrB.2) (hsr.2.trans hrB.1)
    . exact eval_B_idle hinv hstep hf0 (Bool.eq_false_iff.mpr hcrB) hrB.1 hrB.2
  have hcr_keep : forall r, cfg.crashed r = true -> cfg'.crashed r = true /\ cfg'.col r = cfg.col r := by
    intro r hcr; have hsr := hstep.step_rule r; rw [ite_eq_left hcr] at hsr
    exact And.intro (hstep.crashed_mono r hcr) hsr.2
  have hnonsp_keep : forall r, cfg.crashed r = false -> Not (exists i : Fin f, cfg.col r = .S i) ->
      cfg'.col r = .B m /\ r = rB := by
    intro r hcr hns; cases hc : cfg.col r with
    | S i => exact absurd (Exists.intro i hc) hns
    | F k => have hk := hinv.live_FB_eq_m r k hcr (Or.inl hc); rw [hk] at hc; exact absurd hc (hf0 r)
    | B k =>
      have hk := hinv.live_FB_eq_m r k hcr (Or.inr hc); rw [hk] at hc
      have hrr := hinv.uniq_Bm r rB hc hrB.1; rw [hrr]; exact And.intro hB_keep.2 rfl
  have hsp : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      cfg'.pos r = u /\
      (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F m) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F m)) /\
      (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/
                      cfg'.col r = .S (Fin.mk (i.val - 1) (by omega)))) := by
    intro r i hcr hcol
    have hev := eval_S_shift hinv hstep hm_lt true
      (by dsimp only; exact And.intro hf0 (Exists.intro rB hrB)) hcr hcol
    dsimp only at hev; rw [ite_eq_left rfl] at hev; exact hev
  have hFB_no_S : forall r, cfg.crashed r = false ->
      Not (exists i : Fin f, cfg.col r = .S i) -> Not (exists i : Fin f, cfg'.col r = .S i) := by
    intro r hcr hns hs; rw [(hnonsp_keep r hcr hns).1] at hs; cases hs with | intro _ hi => cases hi
  have hFB := shift_FB_props hinv hstep (Nat.le_refl m.val) hsp (Or.inl rfl)
    (fun r k hcr hns hc => by
      have hk := (hnonsp_keep r hcr hns).1
      cases hc with
      | inl h => rw [hk] at h; cases h
      | inr h =>
        rw [hk] at h; have he := (Alg1Col.B.inj h).symm
        rw [he]; exact And.intro (Nat.le_refl _) (fun _ => rfl))
  have hchar := spare_shift_FB_char hsp
  have hB_iff : forall r, cfg'.col r = .B m <-> cfg.col r = .B m := by
    intro r; constructor
    . intro hb; by_cases hcr : cfg.crashed r = true
      . rw [(hcr_keep r hcr).2] at hb; exact hb
      . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
        by_cases hns : exists i : Fin f, cfg.col r = .S i
        . exact absurd hb (hchar r hns.choose m hcr0 hns.choose_spec).2
        . rw [(hnonsp_keep r hcr0 hns).2]; exact hrB.1
    . intro hb; by_cases hcr : cfg.crashed r = true
      . exact (hcr_keep r hcr).2.trans hb
      . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
        exact (hnonsp_keep r hcr0 (fun h => by cases h with | intro _ hi => rw [hb] at hi; cases hi)).1
  have huniqB : forall r1 r2, cfg'.col r1 = .B m -> cfg'.col r2 = .B m -> r1 = r2 :=
    fun r1 r2 h1 h2 => hinv.uniq_Bm r1 r2 ((hB_iff r1).mp h1) ((hB_iff r2).mp h2)
  have hnp_pre : needsPlusOne cfg m = 1 := by
    have hff : hasColor cfg (.F m) = false := Bool.eq_false_iff.mpr fun h =>
      let hw := (hasColor_iff cfg (.F m)).mp h; hf0 hw.choose hw.choose_spec
    dsimp only [needsPlusOne]; rw [hff]; rfl
  rcases spare_0_trichotomy hinv hstep m hsp with htri | htri | htri
  . cases htri with | intro r0 hr0 =>
    have huniqF : forall r1 r2, cfg'.col r1 = .F m -> cfg'.col r2 = .F m -> r1 = r2 := by
      have aux : forall r, cfg'.col r = .F m -> r = r0 := by
        intro r hr; by_cases hcr : cfg.crashed r = true
        . rw [(hcr_keep r hcr).2] at hr; exact absurd hr (hf0 r)
        . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
          by_cases hns : exists i : Fin f, cfg.col r = .S i
          . exact hr0.2.2.2.2.2 r hns.choose hcr0 hns.choose_spec ((hchar r hns.choose m hcr0 hns.choose_spec).1 hr).2
          . rw [(hnonsp_keep r hcr0 hns).1] at hr; cases hr
      intro r1 r2 h1 h2; exact (aux r1 h1).trans (aux r2 h2).symm
    have hnp0 : needsPlusOne cfg' m = 0 := by
      have hft := (hasColor_iff cfg' (.F m)).mpr (Exists.intro r0 hr0.2.2.2.1)
      have hbt := (hasColor_iff cfg' (.B m)).mpr (Exists.intro rB hB_keep.2)
      dsimp only [needsPlusOne]; rw [hft, hbt]; rfl
    by_cases hcrB' : cfg'.crashed rB = true
    . have hinv' := shift_mode_common hinv (by decide) hstep m (Or.inl rfl) hsp hFB_no_S
        hFB.2 hFB.1 huniqF huniqB (by rw [hnp0, hnp_pre]; omega) .safeBDead d
        (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
        (Exists.intro rB (And.intro hB_keep.2 (And.intro hcrB' hB_keep.1)))
      refine Exists.intro .safeBDead (And.intro hinv' (fun _ => ?_))
      by_cases hcr_eq : numCrashed cfg' = numCrashed cfg
      . right; left; exact And.intro hcr_eq (by dsimp only [phaseRank]; omega)
      . left; have hm := numCrashed_mono hstep; omega
    . have hBnc : cfg'.crashed rB = false := Bool.eq_false_iff.mpr hcrB'
      have hinv' := shift_mode_common hinv (by decide) hstep m (Or.inl rfl) hsp hFB_no_S
        hFB.2 hFB.1 huniqF huniqB (by rw [hnp0, hnp_pre]; omega) .safeLive d
        (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
        (Exists.intro rB (And.intro hB_keep.2 (And.intro hBnc hB_keep.1)))
      exact Exists.intro .safeLive (And.intro hinv' (fun h => absurd rfl h))
  . cases htri with | intro r0 hr0 =>
    have huniqF : forall r1 r2, cfg'.col r1 = .F m -> cfg'.col r2 = .F m -> r1 = r2 := by
      have aux : forall r, cfg'.col r = .F m -> r = r0 := by
        intro r hr; by_cases hcr : cfg.crashed r = true
        . rw [(hcr_keep r hcr).2] at hr; exact absurd hr (hf0 r)
        . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
          by_cases hns : exists i : Fin f, cfg.col r = .S i
          . exact hr0.2.2.2.2.2.2 r hns.choose hcr0 hns.choose_spec
              ((hchar r hns.choose m hcr0 hns.choose_spec).1 hr).2
          . rw [(hnonsp_keep r hcr0 hns).1] at hr; cases hr
      intro r1 r2 h1 h2; exact (aux r1 h1).trans (aux r2 h2).symm
    have hnp0 : needsPlusOne cfg' m = 0 := by
      have hft := (hasColor_iff cfg' (.F m)).mpr (Exists.intro r0 hr0.2.2.2.1)
      have hbt := (hasColor_iff cfg' (.B m)).mpr (Exists.intro rB hB_keep.2)
      dsimp only [needsPlusOne]; rw [hft, hbt]; rfl
    have hinv' := shift_mode_common hinv (by decide) hstep m (Or.inl rfl) hsp hFB_no_S
      hFB.2 hFB.1 huniqF huniqB (by rw [hnp0, hnp_pre]; omega) .gammaFCrashedSame d
      (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
      (Exists.intro rB (And.intro hB_keep.2 hB_keep.1))
    exact Exists.intro .gammaFCrashedSame (And.intro hinv' (fun _ => Or.inl hr0.2.2.2.2.2.1))
  . cases htri with | intro hnoF_sp hwit =>
    have hnoF' : forall r, Not (cfg'.col r = .F m) := fun r hf => by
      by_cases hcr : cfg.crashed r = true
      . rw [(hcr_keep r hcr).2] at hf; exact hf0 r hf
      . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
        by_cases hns : exists i : Fin f, cfg.col r = .S i
        . exact (hnoF_sp r hns.choose hcr0 hns.choose_spec).1 hf
        . rw [(hnonsp_keep r hcr0 hns).1] at hf; cases hf
    have huniqF : forall r1 r2, cfg'.col r1 = .F m -> cfg'.col r2 = .F m -> r1 = r2 :=
      fun r1 _ h1 _ => absurd h1 (hnoF' r1)
    have hnp' : needsPlusOne cfg' m = 1 := by
      have hff : hasColor cfg' (.F m) = false := Bool.eq_false_iff.mpr fun h =>
        let hw := (hasColor_iff cfg' (.F m)).mp h; hnoF' hw.choose hw.choose_spec
      dsimp only [needsPlusOne]; rw [hff]; rfl
    have hinv' := shift_mode_common hinv (by decide) hstep m (Or.inl rfl) hsp hFB_no_S
      hFB.2 hFB.1 huniqF huniqB (by rw [hnp', hnp_pre]; omega) .gammaWaitB d hnoF'
      (Exists.intro rB (And.intro hB_keep.2 hB_keep.1))
    refine Exists.intro .gammaWaitB (And.intro hinv' (fun _ => ?_))
    cases hwit with
    | inl hc0 => cases hc0 with | intro _ hr0 => cases hr0.2 with | intro _ hj0 => exact Or.inl hj0.2.2.2.2
    | inr hno0 =>
      by_cases hcr_eq : numCrashed cfg' = numCrashed cfg
      . right; right; exact And.intro hcr_eq (And.intro rfl
          (minLiveSpare_shift (hn := hn) hstep hno0 (alg1Inv_exists_live_spare hinv (by decide)) hcr_eq
            (fun r i hcr hc hp => (hsp r i hcr hc).2.2 hp)))
      . left; have hm := numCrashed_mono hstep; omega

/-- Shared completion when the active non-spare robot promotes to `B_{m+1}` at `walk u d' 1`. -/
private theorem step_promB_split {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m mSucc : Fin (f + 1)} {u : Fin n} {d d' : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg) (hmode : Not (mode = .safeLive))
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hmv : mSucc.val = m.val + 1)
    (hsp : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      cfg'.pos r = u /\
      (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F mSucc) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F mSucc)) /\
      (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/
                      cfg'.col r = .S (Fin.mk (i.val - 1) (by omega)))))
    (rMain : Fin (f + 2))
    (hnonsp : forall r, cfg.crashed r = false -> Not (exists i : Fin f, cfg.col r = .S i) -> r = rMain)
    (hB_col : cfg'.col rMain = .B mSucc)
    (hB_pos : cfg'.pos rMain = walk (ringTrack n (by omega)) u d' 1)
    (hold1 : 1 <= needsPlusOne cfg m +
      countFin (f + 2) (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m)))
    (hcr_dead : cfg'.crashed rMain = true -> numCrashed cfg < numCrashed cfg') :
    exists mode', Alg1Inv n f hn mode' mSucc u d' cfg' /\
      (Not (mode' = .safeLive) ->
        numCrashed cfg < numCrashed cfg' \/
        (numCrashed cfg' = numCrashed cfg /\ m.val < mSucc.val)) := by
  have hm_lt : m.val < mSucc.val := by omega
  have hFB_no_S : forall r, cfg.crashed r = false ->
      Not (exists i : Fin f, cfg.col r = .S i) -> Not (exists i : Fin f, cfg'.col r = .S i) := by
    intro r hcr hns hs; rw [hnonsp r hcr hns, hB_col] at hs; cases hs with | intro _ hi => cases hi
  have hnonsp_noF : forall r, cfg.crashed r = false ->
      Not (exists i : Fin f, cfg.col r = .S i) -> Not (cfg'.col r = .F mSucc) := by
    intro r hcr hns hf; rw [hnonsp r hcr hns, hB_col] at hf; cases hf
  have hFB := shift_FB_props hinv hstep (by omega : m.val <= mSucc.val) hsp (Or.inl rfl)
    (fun r k hcr hns hc => by
      rw [hnonsp r hcr hns, hB_col] at hc; cases hc with
      | inl h => cases h
      | inr h => have he := (Alg1Col.B.inj h).symm; rw [he]; exact And.intro (Nat.le_refl _) (fun _ => rfl))
  have huniqB := shift_uniq_B_of_rMain hinv hstep hm_lt hsp rMain hnonsp
  rcases spare_0_trichotomy hinv hstep mSucc hsp with htri | htri | htri
  . cases htri with | intro r0 hr0 =>
    have huniqF := shift_uniq_F_of_r0 hinv hstep hm_lt hsp r0 hr0.2.2.2.2.2 hnonsp_noF
    have hnp0 : needsPlusOne cfg' mSucc = 0 := by
      have hft := (hasColor_iff cfg' (.F mSucc)).mpr (Exists.intro r0 hr0.2.2.2.1)
      have hbt := (hasColor_iff cfg' (.B mSucc)).mpr (Exists.intro rMain hB_col)
      dsimp only [needsPlusOne]; rw [hft, hbt]; rfl
    have hslack : mSucc.val + needsPlusOne cfg' mSucc <= m.val + needsPlusOne cfg m +
        (if mSucc.val = m.val then 0 else
          countFin (f + 2) (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m))) +
        countFin (f + 2) (fun r => newCrashNotFB cfg cfg' mSucc r &&
          !decide (exists k : Fin f, cfg.col r = .S k /\ 1 <= k.val)) +
        (if hasLiveSpare cfg 0 then 0 else 1) := by
      rw [hmv, ite_eq_right (by omega), hnp0]; omega
    by_cases hcrM' : cfg'.crashed rMain = true
    . have hinv' := shift_mode_common hinv hmode hstep mSucc (Or.inr hmv) hsp hFB_no_S
        hFB.2 hFB.1 huniqF huniqB hslack .safeBDead d'
        (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
        (Exists.intro rMain (And.intro hB_col (And.intro hcrM' hB_pos)))
      exact Exists.intro .safeBDead (And.intro hinv' (fun _ => Or.inl (hcr_dead hcrM')))
    . have hMnc : cfg'.crashed rMain = false := Bool.eq_false_iff.mpr hcrM'
      have hinv' := shift_mode_common hinv hmode hstep mSucc (Or.inr hmv) hsp hFB_no_S
        hFB.2 hFB.1 huniqF huniqB hslack .safeLive d'
        (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
        (Exists.intro rMain (And.intro hB_col (And.intro hMnc hB_pos)))
      exact Exists.intro .safeLive (And.intro hinv' (fun h => absurd rfl h))
  . cases htri with | intro r0 hr0 =>
    have huniqF := shift_uniq_F_of_r0 hinv hstep hm_lt hsp r0 hr0.2.2.2.2.2.2 hnonsp_noF
    have hnp0 : needsPlusOne cfg' mSucc = 0 := by
      have hft := (hasColor_iff cfg' (.F mSucc)).mpr (Exists.intro r0 hr0.2.2.2.1)
      have hbt := (hasColor_iff cfg' (.B mSucc)).mpr (Exists.intro rMain hB_col)
      dsimp only [needsPlusOne]; rw [hft, hbt]; rfl
    have hslack : mSucc.val + needsPlusOne cfg' mSucc <= m.val + needsPlusOne cfg m +
        (if mSucc.val = m.val then 0 else
          countFin (f + 2) (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m))) +
        countFin (f + 2) (fun r => newCrashNotFB cfg cfg' mSucc r &&
          !decide (exists k : Fin f, cfg.col r = .S k /\ 1 <= k.val)) +
        (if hasLiveSpare cfg 0 then 0 else 1) := by
      rw [hmv, ite_eq_right (by omega), hnp0]; omega
    have hinv' := shift_mode_common hinv hmode hstep mSucc (Or.inr hmv) hsp hFB_no_S
      hFB.2 hFB.1 huniqF huniqB hslack .gammaFCrashedSame d'
      (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
      (Exists.intro rMain (And.intro hB_col hB_pos))
    exact Exists.intro .gammaFCrashedSame (And.intro hinv' (fun _ => Or.inl hr0.2.2.2.2.2.1))
  . cases htri with | intro hnoF_sp hwit =>
    have hnoF' : forall r, Not (cfg'.col r = .F mSucc) := fun r hf => by
      by_cases hcr : cfg.crashed r = true
      . have hsr := hstep.step_rule r; rw [ite_eq_left hcr] at hsr
        rw [hsr.2] at hf; exact absurd (hinv.all_FB_le_m r mSucc (Or.inl hf)) (by omega)
      . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
        by_cases hns : exists i : Fin f, cfg.col r = .S i
        . exact (hnoF_sp r hns.choose hcr0 hns.choose_spec).1 hf
        . exact hnonsp_noF r hcr0 hns hf
    have huniqF : forall r1 r2, cfg'.col r1 = .F mSucc -> cfg'.col r2 = .F mSucc -> r1 = r2 :=
      fun r1 _ h1 _ => absurd h1 (hnoF' r1)
    have hnp1 : needsPlusOne cfg' mSucc = 1 := by
      have hff : hasColor cfg' (.F mSucc) = false := Bool.eq_false_iff.mpr fun h =>
        let hw := (hasColor_iff cfg' (.F mSucc)).mp h; hnoF' hw.choose hw.choose_spec
      dsimp only [needsPlusOne]; rw [hff]; rfl
    have hslack : mSucc.val + needsPlusOne cfg' mSucc <= m.val + needsPlusOne cfg m +
        (if mSucc.val = m.val then 0 else
          countFin (f + 2) (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m))) +
        countFin (f + 2) (fun r => newCrashNotFB cfg cfg' mSucc r &&
          !decide (exists k : Fin f, cfg.col r = .S k /\ 1 <= k.val)) +
        (if hasLiveSpare cfg 0 then 0 else 1) := by
      rw [hmv, ite_eq_right (by omega), hnp1]
      cases hwit with
      | inl hc0 =>
        cases hc0 with | intro r0 hr0 => cases hr0.2 with | intro j0 hj0 =>
        have hl0 := lowCr_of_witness (m' := mSucc) hr0.1 hj0.2.2.1
          (by rw [hj0.2.2.2.1]; intro h; cases h) (by rw [hj0.2.2.2.1]; intro h; cases h)
          (fun h => by
            cases h with | intro k hk => rw [hj0.2.1] at hk; have := congrArg Fin.val (Alg1Col.S.inj hk.1); omega)
        omega
      | inr hno0 => rw [ite_eq_right hno0]; omega
    have hinv' := shift_mode_common hinv hmode hstep mSucc (Or.inr hmv) hsp hFB_no_S
      hFB.2 hFB.1 huniqF huniqB hslack .gammaWaitB d' hnoF' (Exists.intro rMain (And.intro hB_col hB_pos))
    refine Exists.intro .gammaWaitB (And.intro hinv' (fun _ => ?_))
    by_cases hcr_eq : numCrashed cfg' = numCrashed cfg
    . exact Or.inr (And.intro hcr_eq hm_lt)
    . exact Or.inl (by have hm := numCrashed_mono hstep; omega)

/-- Invariant preservation from `.gammaF` under `FsyncCycleStep`. -/
private theorem step_gammaF {n f : Nat} {hn : 4 <= n}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn .gammaF m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg') :
    exists mode' m', Alg1Inv n f hn mode' m' u d cfg' /\
      (Not (mode' = .safeLive) ->
        numCrashed cfg < numCrashed cfg' \/
        (numCrashed cfg' = numCrashed cfg /\ m.val < m'.val)) := by
  have hnot_safe : Not (Alg1Mode.gammaF = .safeLive) := by decide
  have hm_lt := alg1Inv_m_lt_f hinv hnot_safe
  let mSucc : Fin (f + 1) := Fin.mk (m.val + 1) (by omega)
  have hmv : mSucc.val = m.val + 1 := rfl
  cases hinv.f_spec with | intro rF hrF => cases hinv.b_spec with | intro rB hrB =>
  have hcr_keep : forall r, cfg.crashed r = true -> cfg'.crashed r = true /\ cfg'.col r = cfg.col r /\
      cfg'.pos r = cfg.pos r := by
    intro r hcr; have hsr := hstep.step_rule r; rw [ite_eq_left hcr] at hsr
    exact And.intro (hstep.crashed_mono r hcr) (And.intro hsr.2 hsr.1)
  have hevB := eval_B2 hinv hstep hm_lt (Exists.intro rF (And.intro hrF.1 hrF.2.2))
    hrB.2.1 hrB.1 hrB.2.2
  have hcond : (Not (exists rF0, cfg.col rF0 = .F m /\ cfg.pos rF0 = u) \/
        forall rB b, Not (cfg.col rB = .B m /\ cfg.pos rB = walk (ringTrack n (by omega)) u b 1)) /\
      (forall rB0 b, cfg.col rB0 = .B m -> cfg.pos rB0 = walk (ringTrack n (by omega)) u b 1 ->
        exists rF0, cfg.col rF0 = .F m /\ cfg.pos rF0 = walk (ringTrack n (by omega)) u b 1) := by
    refine And.intro (Or.inl fun hr => ?_) (fun rB0 b hc hp => ?_)
    . cases hr with | intro rf0 hrf0 =>
      rw [hinv.uniq_Fm rf0 rF hrf0.1 hrF.1, hrF.2.2] at hrf0
      exact ringMove_ne_self n hn u d hrf0.2
    . rw [hinv.uniq_Bm rB0 rB hc hrB.1, hrB.2.2] at hp
      have hbd : b = d := by
        cases b <;> cases d <;> first | rfl | exact absurd hp (ringMove_true_ne_false n hn u) |
          exact absurd hp.symm (ringMove_true_ne_false n hn u)
      rw [hbd]; exact Exists.intro rF (And.intro hrF.1 hrF.2.2)
  have hsp : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      cfg'.pos r = u /\
      (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F mSucc) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F mSucc)) /\
      (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/
                      cfg'.col r = .S (Fin.mk (i.val - 1) (by omega)))) := by
    intro r i hcr hcol
    have hev := eval_S_shift hinv hstep hm_lt false (by dsimp only; exact hcond) hcr hcol
    dsimp only at hev; rw [ite_eq_right (by decide)] at hev; exact hev
  have hnonsp_rB : forall r, cfg.crashed r = false -> Not (exists i : Fin f, cfg.col r = .S i) ->
      r = rB := by
    intro r hcr hns; cases hc : cfg.col r with
    | S i => exact absurd (Exists.intro i hc) hns
    | F k =>
      have hk := hinv.live_FB_eq_m r k hcr (Or.inl hc); rw [hk] at hc
      rw [hinv.uniq_Fm r rF hc hrF.1, hrF.2.1] at hcr; cases hcr
    | B k =>
      have hk := hinv.live_FB_eq_m r k hcr (Or.inr hc); rw [hk] at hc
      exact hinv.uniq_Bm r rB hc hrB.1
  have hold_rF : 1 <= needsPlusOne cfg m +
      countFin (f + 2) (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m)) := by
    have h1 := countFin_pos (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m)) rF
      (Bool.and_eq_true_iff.mpr (And.intro hrF.2.1 (decide_eq_true (Or.inl hrF.1))))
    omega
  by_cases hcrB' : cfg'.crashed rB = true
  . cases hevB.2.2 hcrB' with
    | inl hBstay =>
      have hcr_gt := numCrashed_strict_of_crash hstep hrB.2.1 hcrB'
      have hFB_no_S : forall r, cfg.crashed r = false ->
          Not (exists i : Fin f, cfg.col r = .S i) -> Not (exists i : Fin f, cfg'.col r = .S i) := by
        intro r hcr hns hs; rw [hnonsp_rB r hcr hns, hBstay] at hs; cases hs with | intro _ hi => cases hi
      have hB_succ_none : forall r, Not (cfg'.col r = .B mSucc) := by
        intro r hb; by_cases hcr : cfg.crashed r = true
        . rw [(hcr_keep r hcr).2.1] at hb; exact absurd (hinv.all_FB_le_m r mSucc (Or.inr hb)) (by omega)
        . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
          by_cases hns : exists i : Fin f, cfg.col r = .S i
          . exact ((spare_shift_FB_char hsp) r hns.choose mSucc hcr0 hns.choose_spec).2 hb
          . rw [hnonsp_rB r hcr0 hns, hBstay] at hb
            exact absurd (congrArg Fin.val (Alg1Col.B.inj hb)) (by omega)
      have huniqB_succ : forall r1 r2, cfg'.col r1 = .B mSucc -> cfg'.col r2 = .B mSucc -> r1 = r2 :=
        fun r1 _ h1 _ => absurd h1 (hB_succ_none r1)
      have hFB_succ := shift_FB_props hinv hstep (by omega : m.val <= mSucc.val) hsp (Or.inl rfl)
        (fun r k hcr hns hc => by
          rw [hnonsp_rB r hcr hns, hBstay] at hc; cases hc with
          | inl h => cases h
          | inr h =>
            have he := (Alg1Col.B.inj h).symm; rw [he]
            exact And.intro (by omega) (fun ht => by
              rw [hnonsp_rB r hcr hns] at ht; rw [ht] at hcrB'; cases hcrB'))
      have hlow_rB : 1 <= countFin (f + 2) (fun r => newCrashNotFB cfg cfg' mSucc r &&
          !decide (exists k : Fin f, cfg.col r = .S k /\ 1 <= k.val)) :=
        lowCr_of_witness hrB.2.1 hcrB' (by rw [hBstay]; intro h; cases h)
          (by rw [hBstay]; intro h; exact absurd (congrArg Fin.val (Alg1Col.B.inj h)) (by omega))
          (fun h => by cases h with | intro k hk => rw [hrB.1] at hk; cases hk.1)
      have hnonsp_noF : forall r, cfg.crashed r = false ->
          Not (exists i : Fin f, cfg.col r = .S i) -> Not (cfg'.col r = .F mSucc) := by
        intro r hcr hns hf; rw [hnonsp_rB r hcr hns, hBstay] at hf; cases hf
      rcases spare_0_trichotomy hinv hstep mSucc hsp with htri | htri | htri
      . cases htri with | intro r0 hr0 =>
        have huniqF := shift_uniq_F_of_r0 hinv hstep (by omega : m.val < mSucc.val) hsp r0
          hr0.2.2.2.2.2 hnonsp_noF
        have hnp0 : needsPlusOne cfg' mSucc = 1 := by
          have hbf : hasColor cfg' (.B mSucc) = false := Bool.eq_false_iff.mpr fun h =>
            let w := (hasColor_iff cfg' (.B mSucc)).mp h; hB_succ_none w.choose w.choose_spec
          dsimp only [needsPlusOne]; rw [hbf]; cases hasColor cfg' (.F mSucc) <;> rfl
        have hinv' := shift_mode_common hinv hnot_safe hstep mSucc (Or.inr hmv) hsp hFB_no_S
          hFB_succ.2 hFB_succ.1 huniqF huniqB_succ (by rw [hmv, ite_eq_right (by omega), hnp0]; omega)
          .gammaB d (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
          (fun r hb => absurd hb (hB_succ_none r))
        exact Exists.intro .gammaB (Exists.intro mSucc (And.intro hinv' (fun _ => Or.inl hcr_gt)))
      . cases htri with | intro r0 hr0 =>
        have huniqF := shift_uniq_F_of_r0 hinv hstep (by omega : m.val < mSucc.val) hsp r0
          hr0.2.2.2.2.2.2 hnonsp_noF
        have hnp0 : needsPlusOne cfg' mSucc = 1 := by
          have hbf : hasColor cfg' (.B mSucc) = false := Bool.eq_false_iff.mpr fun h =>
            let w := (hasColor_iff cfg' (.B mSucc)).mp h; hB_succ_none w.choose w.choose_spec
          dsimp only [needsPlusOne]; rw [hbf]; cases hasColor cfg' (.F mSucc) <;> rfl
        have hinv' := shift_mode_common hinv hnot_safe hstep mSucc (Or.inr hmv) hsp hFB_no_S
          hFB_succ.2 hFB_succ.1 huniqF huniqB_succ (by rw [hmv, ite_eq_right (by omega), hnp0]; omega)
          .gammaCrashF d (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
          (fun r hb => absurd hb (hB_succ_none r))
        exact Exists.intro .gammaCrashF (Exists.intro mSucc (And.intro hinv' (fun _ => Or.inl hcr_gt)))
      . cases htri with | intro hnoF_sp hwit =>
        have hs_m := shift_same_spares (by omega : m.val < mSucc.val) hsp
          (fun r i hcr hc => (hnoF_sp r i hcr hc).1)
        have hFB_m := shift_FB_props hinv hstep (Nat.le_refl m.val) hsp
          (Or.inr fun r i hcr hc => (hnoF_sp r i hcr hc).1)
          (fun r k hcr hns hc => by
            rw [hnonsp_rB r hcr hns, hBstay] at hc; cases hc with
            | inl h => cases h
            | inr h =>
              have he := (Alg1Col.B.inj h).symm; rw [he]
              exact And.intro (Nat.le_refl _) (fun _ => rfl))
        have heqF : forall r, cfg'.col r = .F m <-> cfg.col r = .F m := by
          intro r; constructor
          . intro hf; by_cases hcr : cfg.crashed r = true
            . rw [(hcr_keep r hcr).2.1] at hf; exact hf
            . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
              by_cases hns : exists i : Fin f, cfg.col r = .S i
              . exact absurd hf (hs_m.2 r hns.choose (.F m) hcr0 hns.choose_spec (Or.inl rfl))
              . rw [hnonsp_rB r hcr0 hns, hBstay] at hf; cases hf
          . intro hf; have hcr : cfg.crashed r = true := by
              cases h0 : cfg.crashed r with
              | true => rfl
              | false => rw [hnonsp_rB r h0 (fun h => by cases h with | intro _ hi => rw [hf] at hi; cases hi)] at hf
                         rw [hf] at hrB; cases hrB.1
            exact (hcr_keep r hcr).2.1.trans hf
        have heqB : forall r, cfg'.col r = .B m <-> cfg.col r = .B m := by
          intro r; constructor
          . intro hb; by_cases hcr : cfg.crashed r = true
            . rw [(hcr_keep r hcr).2.1] at hb; exact hb
            . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
              by_cases hns : exists i : Fin f, cfg.col r = .S i
              . exact absurd hb (hs_m.2 r hns.choose (.B m) hcr0 hns.choose_spec (Or.inr rfl))
              . rw [hnonsp_rB r hcr0 hns]; exact hrB.1
          . intro hb; by_cases hcr : cfg.crashed r = true
            . exact (hcr_keep r hcr).2.1.trans hb
            . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
              rw [hnonsp_rB r hcr0 (fun h => by cases h with | intro _ hi => rw [hb] at hi; cases hi), hBstay]
        have huniqF : forall r1 r2, cfg'.col r1 = .F m -> cfg'.col r2 = .F m -> r1 = r2 :=
          fun r1 r2 h1 h2 => hinv.uniq_Fm r1 r2 ((heqF r1).mp h1) ((heqF r2).mp h2)
        have huniqB : forall r1 r2, cfg'.col r1 = .B m -> cfg'.col r2 = .B m -> r1 = r2 :=
          fun r1 r2 h1 h2 => hinv.uniq_Bm r1 r2 ((heqB r1).mp h1) ((heqB r2).mp h2)
        have hnp0 : needsPlusOne cfg' m = 0 := by
          have hft := (hasColor_iff cfg' (.F m)).mpr (Exists.intro rF ((heqF rF).mpr hrF.1))
          have hbt := (hasColor_iff cfg' (.B m)).mpr (Exists.intro rB hBstay)
          dsimp only [needsPlusOne]; rw [hft, hbt]; rfl
        have hkF := hcr_keep rF hrF.2.1
        have hinv' := shift_mode_common hinv hnot_safe hstep m (Or.inl rfl) hs_m.1 hFB_no_S
          hFB_m.2 hFB_m.1 huniqF huniqB (by rw [ite_eq_left rfl, hnp0]; omega) .gammaFDeadB d
          (Exists.intro rF (And.intro (hkF.2.1.trans hrF.1) (And.intro hkF.1 (hkF.2.2.trans hrF.2.2))))
          (Exists.intro rB (And.intro hBstay (And.intro hcrB' hevB.1)))
        exact Exists.intro .gammaFDeadB (Exists.intro m (And.intro hinv' (fun _ => Or.inl hcr_gt)))
    | inr hBprom =>
      cases step_promB_split hinv hnot_safe hstep hmv hsp rB hnonsp_rB hBprom hevB.1 hold_rF
        (fun h => numCrashed_strict_of_crash hstep hrB.2.1 h) with
      | intro mode' hm' => exact Exists.intro mode' (Exists.intro mSucc hm')
  . have hBnc : cfg'.crashed rB = false := Bool.eq_false_iff.mpr hcrB'
    cases step_promB_split hinv hnot_safe hstep hmv hsp rB hnonsp_rB (hevB.2.1 hBnc) hevB.1 hold_rF
      (fun h => numCrashed_strict_of_crash hstep hrB.2.1 h) with
    | intro mode' hm' => exact Exists.intro mode' (Exists.intro mSucc hm')

/-- Invariant preservation from `.gammaB` under `FsyncCycleStep`, including `Case 3-2`
(where `F_m` crashes after Compute as `B_{m+1}` at `u`, entering `Gamma_{m+1}^b`). -/
private theorem step_gammaB {n f : Nat} {hn : 4 <= n}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn .gammaB m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg') :
    exists mode' m' d', Alg1Inv n f hn mode' m' u d' cfg' /\
      (Not (mode' = .safeLive) ->
        numCrashed cfg < numCrashed cfg' \/
        (numCrashed cfg' = numCrashed cfg /\ m.val < m'.val)) := by
  have hnot_safe : Not (Alg1Mode.gammaB = .safeLive) := by decide
  have hm_lt := alg1Inv_m_lt_f hinv hnot_safe
  let mSucc : Fin (f + 1) := Fin.mk (m.val + 1) (by omega)
  have hmv : mSucc.val = m.val + 1 := rfl
  cases hinv.f_spec with | intro rF hrF =>
  have hb := hinv.b_spec
  have hcr_keep : forall r, cfg.crashed r = true -> cfg'.crashed r = true /\ cfg'.col r = cfg.col r /\
      cfg'.pos r = cfg.pos r := by
    intro r hcr; have hsr := hstep.step_rule r; rw [ite_eq_left hcr] at hsr
    exact And.intro (hstep.crashed_mono r hcr) (And.intro hsr.2 hsr.1)
  have hnoB_nbr : forall rB b, Not (cfg.col rB = .B m /\ cfg.pos rB = walk (ringTrack n (by omega)) u b 1) :=
    fun rB b h => (hb rB h.1).2 b h.2
  have hevF := eval_F2 hinv hstep hm_lt hnoB_nbr hrF.2.1 hrF.1 hrF.2.2
  have hcond : (Not (exists rF0, cfg.col rF0 = .F m /\ cfg.pos rF0 = u) \/
        forall rB b, Not (cfg.col rB = .B m /\ cfg.pos rB = walk (ringTrack n (by omega)) u b 1)) /\
      (forall rB0 b, cfg.col rB0 = .B m -> cfg.pos rB0 = walk (ringTrack n (by omega)) u b 1 ->
        exists rF0, cfg.col rF0 = .F m /\ cfg.pos rF0 = walk (ringTrack n (by omega)) u b 1) :=
    And.intro (Or.inr hnoB_nbr) (fun rB b hc hp => absurd (And.intro hc hp) (hnoB_nbr rB b))
  have hsp : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      cfg'.pos r = u /\
      (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F mSucc) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F mSucc)) /\
      (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                    (cfg'.crashed r = true -> cfg'.col r = .S i \/
                      cfg'.col r = .S (Fin.mk (i.val - 1) (by omega)))) := by
    intro r i hcr hcol
    have hev := eval_S_shift hinv hstep hm_lt false (by dsimp only; exact hcond) hcr hcol
    dsimp only at hev; rw [ite_eq_right (by decide)] at hev; exact hev
  have hnonsp_rF : forall r, cfg.crashed r = false -> Not (exists i : Fin f, cfg.col r = .S i) ->
      r = rF := by
    intro r hcr hns; cases hc : cfg.col r with
    | S i => exact absurd (Exists.intro i hc) hns
    | F k =>
      have hk := hinv.live_FB_eq_m r k hcr (Or.inl hc); rw [hk] at hc
      exact hinv.uniq_Fm r rF hc hrF.1
    | B k =>
      have hk := hinv.live_FB_eq_m r k hcr (Or.inr hc); rw [hk] at hc
      rw [(hb r hc).1] at hcr; cases hcr
  have hold1 : 1 <= needsPlusOne cfg m +
      countFin (f + 2) (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m)) := by
    by_cases hcb : hasColor cfg (.B m) = true
    . cases (hasColor_iff cfg (.B m)).mp hcb with | intro rB hrB =>
      have h1 := countFin_pos (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m)) rB
        (Bool.and_eq_true_iff.mpr (And.intro (hb rB hrB).1 (decide_eq_true (Or.inr hrB))))
      omega
    . have hbf : hasColor cfg (.B m) = false := Bool.eq_false_iff.mpr hcb
      have hnp : needsPlusOne cfg m = 1 := by
        dsimp only [needsPlusOne]; rw [hbf]; cases hasColor cfg (.F m) <;> rfl
      omega
  by_cases hcrF' : cfg'.crashed rF = true
  . rw [ite_eq_left hcrF'] at hevF
    cases hevF.2 with
    | inl hFstay =>
      have hcr_gt := numCrashed_strict_of_crash hstep hrF.2.1 hcrF'
      have hFB_no_S : forall r, cfg.crashed r = false ->
          Not (exists i : Fin f, cfg.col r = .S i) -> Not (exists i : Fin f, cfg'.col r = .S i) := by
        intro r hcr hns hs; rw [hnonsp_rF r hcr hns, hFstay] at hs; cases hs with | intro _ hi => cases hi
      have hB_succ_none : forall r, Not (cfg'.col r = .B mSucc) := by
        intro r hb0; by_cases hcr : cfg.crashed r = true
        . rw [(hcr_keep r hcr).2.1] at hb0; exact absurd (hinv.all_FB_le_m r mSucc (Or.inr hb0)) (by omega)
        . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
          by_cases hns : exists i : Fin f, cfg.col r = .S i
          . exact ((spare_shift_FB_char hsp) r hns.choose mSucc hcr0 hns.choose_spec).2 hb0
          . rw [hnonsp_rF r hcr0 hns, hFstay] at hb0; cases hb0
      have huniqB_succ : forall r1 r2, cfg'.col r1 = .B mSucc -> cfg'.col r2 = .B mSucc -> r1 = r2 :=
        fun r1 _ h1 _ => absurd h1 (hB_succ_none r1)
      have hFB_succ := shift_FB_props hinv hstep (by omega : m.val <= mSucc.val) hsp (Or.inl rfl)
        (fun r k hcr hns hc => by
          rw [hnonsp_rF r hcr hns, hFstay] at hc; cases hc with
          | inl h =>
            have he := (Alg1Col.F.inj h).symm; rw [he]
            exact And.intro (by omega) (fun ht => by
              rw [hnonsp_rF r hcr hns] at ht; rw [ht] at hcrF'; cases hcrF')
          | inr h => cases h)
      have hlow_rF : 1 <= countFin (f + 2) (fun r => newCrashNotFB cfg cfg' mSucc r &&
          !decide (exists k : Fin f, cfg.col r = .S k /\ 1 <= k.val)) :=
        lowCr_of_witness hrF.2.1 hcrF'
          (by rw [hFstay]; intro h; exact absurd (congrArg Fin.val (Alg1Col.F.inj h)) (by omega))
          (by rw [hFstay]; intro h; cases h)
          (fun h => by cases h with | intro k hk => rw [hrF.1] at hk; cases hk.1)
      have hnonsp_noF : forall r, cfg.crashed r = false ->
          Not (exists i : Fin f, cfg.col r = .S i) -> Not (cfg'.col r = .F mSucc) := by
        intro r hcr hns hf; rw [hnonsp_rF r hcr hns, hFstay] at hf
        exact absurd (congrArg Fin.val (Alg1Col.F.inj hf)) (by omega)
      rcases spare_0_trichotomy hinv hstep mSucc hsp with htri | htri | htri
      . cases htri with | intro r0 hr0 =>
        have huniqF := shift_uniq_F_of_r0 hinv hstep (by omega : m.val < mSucc.val) hsp r0
          hr0.2.2.2.2.2 hnonsp_noF
        have hnp1 : needsPlusOne cfg' mSucc = 1 := by
          have hbf : hasColor cfg' (.B mSucc) = false := Bool.eq_false_iff.mpr fun h =>
            let w := (hasColor_iff cfg' (.B mSucc)).mp h; hB_succ_none w.choose w.choose_spec
          dsimp only [needsPlusOne]; rw [hbf]; cases hasColor cfg' (.F mSucc) <;> rfl
        have hinv' := shift_mode_common hinv hnot_safe hstep mSucc (Or.inr hmv) hsp hFB_no_S
          hFB_succ.2 hFB_succ.1 huniqF huniqB_succ (by rw [hmv, ite_eq_right (by omega), hnp1]; omega)
          .gammaB d (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
          (fun r hb0 => absurd hb0 (hB_succ_none r))
        exact Exists.intro .gammaB (Exists.intro mSucc (Exists.intro d (And.intro hinv' (fun _ => Or.inl hcr_gt))))
      . cases htri with | intro r0 hr0 =>
        have huniqF := shift_uniq_F_of_r0 hinv hstep (by omega : m.val < mSucc.val) hsp r0
          hr0.2.2.2.2.2.2 hnonsp_noF
        have hnp1 : needsPlusOne cfg' mSucc = 1 := by
          have hbf : hasColor cfg' (.B mSucc) = false := Bool.eq_false_iff.mpr fun h =>
            let w := (hasColor_iff cfg' (.B mSucc)).mp h; hB_succ_none w.choose w.choose_spec
          dsimp only [needsPlusOne]; rw [hbf]; cases hasColor cfg' (.F mSucc) <;> rfl
        have hinv' := shift_mode_common hinv hnot_safe hstep mSucc (Or.inr hmv) hsp hFB_no_S
          hFB_succ.2 hFB_succ.1 huniqF huniqB_succ (by rw [hmv, ite_eq_right (by omega), hnp1]; omega)
          .gammaCrashF d (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
          (fun r hb0 => absurd hb0 (hB_succ_none r))
        exact Exists.intro .gammaCrashF (Exists.intro mSucc (Exists.intro d (And.intro hinv' (fun _ => Or.inl hcr_gt))))
      . cases htri with | intro hnoF_sp hwit =>
        have hs_m := shift_same_spares (by omega : m.val < mSucc.val) hsp
          (fun r i hcr hc => (hnoF_sp r i hcr hc).1)
        have hFB_m := shift_FB_props hinv hstep (Nat.le_refl m.val) hsp
          (Or.inr fun r i hcr hc => (hnoF_sp r i hcr hc).1)
          (fun r k hcr hns hc => by
            rw [hnonsp_rF r hcr hns, hFstay] at hc; cases hc with
            | inl h =>
              have he := (Alg1Col.F.inj h).symm; rw [he]
              exact And.intro (Nat.le_refl _) (fun _ => rfl)
            | inr h => cases h)
        have heqFB : forall r (c : Alg1Col f), (c = .F m \/ c = .B m) -> (cfg'.col r = c <-> cfg.col r = c) := by
          intro r c hcm; constructor
          . intro hc'; by_cases hcr : cfg.crashed r = true
            . rw [(hcr_keep r hcr).2.1] at hc'; exact hc'
            . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
              by_cases hns : exists i : Fin f, cfg.col r = .S i
              . exact absurd hc' (hs_m.2 r hns.choose c hcr0 hns.choose_spec hcm)
              . rw [hnonsp_rF r hcr0 hns, hFstay] at hc'; rw [hnonsp_rF r hcr0 hns, hrF.1]; exact hc'
          . intro hc; by_cases hcr : cfg.crashed r = true
            . exact (hcr_keep r hcr).2.1.trans hc
            . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
              rw [hnonsp_rF r hcr0 (fun h => by
                cases h with | intro _ hi => rcases hcm with rfl | rfl <;> (rw [hc] at hi; cases hi)), hFstay]
              rw [hnonsp_rF r hcr0 (fun h => by
                cases h with | intro _ hi => rcases hcm with rfl | rfl <;> (rw [hc] at hi; cases hi)), hrF.1] at hc
              exact hc
        have huniqF : forall r1 r2, cfg'.col r1 = .F m -> cfg'.col r2 = .F m -> r1 = r2 :=
          fun r1 r2 h1 h2 => hinv.uniq_Fm r1 r2 ((heqFB r1 (.F m) (Or.inl rfl)).mp h1)
            ((heqFB r2 (.F m) (Or.inl rfl)).mp h2)
        have huniqB : forall r1 r2, cfg'.col r1 = .B m -> cfg'.col r2 = .B m -> r1 = r2 :=
          fun r1 r2 h1 h2 => hinv.uniq_Bm r1 r2 ((heqFB r1 (.B m) (Or.inr rfl)).mp h1)
            ((heqFB r2 (.B m) (Or.inr rfl)).mp h2)
        have hnp_eq : needsPlusOne cfg' m = needsPlusOne cfg m := by
          have f1 : hasColor cfg' (.F m) = hasColor cfg (.F m) := Bool.eq_iff_iff.mpr
            (Iff.intro
              (fun h => let w := (hasColor_iff cfg' _).mp h
                (hasColor_iff cfg _).mpr
                  (Exists.intro w.choose ((heqFB w.choose (.F m) (Or.inl rfl)).mp w.choose_spec)))
              (fun h => let w := (hasColor_iff cfg _).mp h
                (hasColor_iff cfg' _).mpr
                  (Exists.intro w.choose ((heqFB w.choose (.F m) (Or.inl rfl)).mpr w.choose_spec))))
          have b1 : hasColor cfg' (.B m) = hasColor cfg (.B m) := Bool.eq_iff_iff.mpr
            (Iff.intro
              (fun h => let w := (hasColor_iff cfg' _).mp h
                (hasColor_iff cfg _).mpr
                  (Exists.intro w.choose ((heqFB w.choose (.B m) (Or.inr rfl)).mp w.choose_spec)))
              (fun h => let w := (hasColor_iff cfg _).mp h
                (hasColor_iff cfg' _).mpr
                  (Exists.intro w.choose ((heqFB w.choose (.B m) (Or.inr rfl)).mpr w.choose_spec))))
          dsimp only [needsPlusOne]; rw [f1, b1]
        have hb' : forall rB, cfg'.col rB = .B m -> cfg'.crashed rB = true /\
            forall b : Bool, Not (cfg'.pos rB = walk (ringTrack n (by omega)) u b 1) := by
          intro rB hrB; have hrB0 := (heqFB rB (.B m) (Or.inr rfl)).mp hrB
          have hk := hcr_keep rB (hb rB hrB0).1
          exact And.intro hk.1 (by rw [hk.2.2]; exact (hb rB hrB0).2)
        have hinv' := shift_mode_common hinv hnot_safe hstep m (Or.inl rfl) hs_m.1 hFB_no_S
          hFB_m.2 hFB_m.1 huniqF huniqB (by rw [ite_eq_left rfl, hnp_eq]; omega) .gammaCrashF d
          (Exists.intro rF (And.intro hFstay (And.intro hcrF' hevF.1))) hb'
        exact Exists.intro .gammaCrashF (Exists.intro m (Exists.intro d (And.intro hinv' (fun _ => Or.inl hcr_gt))))
    | inr hBpost =>
      have hcr_gt := numCrashed_strict_of_crash hstep hrF.2.1 hcrF'
      have hFB_no_S : forall r, cfg.crashed r = false ->
          Not (exists i : Fin f, cfg.col r = .S i) -> Not (exists i : Fin f, cfg'.col r = .S i) := by
        intro r hcr hns hs; rw [hnonsp_rF r hcr hns, hBpost] at hs; cases hs with | intro _ hi => cases hi
      have huniqB := shift_uniq_B_of_rMain hinv hstep (by omega : m.val < mSucc.val) hsp rF hnonsp_rF
      have hFB_succ := shift_FB_props hinv hstep (by omega : m.val <= mSucc.val) hsp (Or.inl rfl)
        (fun r k hcr hns hc => by
          rw [hnonsp_rF r hcr hns, hBpost] at hc; cases hc with
          | inl h => cases h
          | inr h =>
            have he := (Alg1Col.B.inj h).symm; rw [he]
            exact And.intro (by omega) (fun _ => rfl))
      have hnonsp_noF : forall r, cfg.crashed r = false ->
          Not (exists i : Fin f, cfg.col r = .S i) -> Not (cfg'.col r = .F mSucc) := by
        intro r hcr hns hf; rw [hnonsp_rF r hcr hns, hBpost] at hf; cases hf
      have hb_not_nbr : forall rB, cfg'.col rB = .B mSucc -> cfg'.crashed rB = true /\
          forall b : Bool, Not (cfg'.pos rB = walk (ringTrack n (by omega)) u b 1) := by
        intro rB hcB; have heqr := huniqB rB rF hcB hBpost
        rw [heqr, hevF.1]; refine And.intro hcrF' (fun b he => ringMove_ne_self n hn u b he.symm)
      rcases spare_0_trichotomy hinv hstep mSucc hsp with htri | htri | htri
      . cases htri with | intro r0 hr0 =>
        have huniqF := shift_uniq_F_of_r0 hinv hstep (by omega : m.val < mSucc.val) hsp r0
          hr0.2.2.2.2.2 hnonsp_noF
        have hnp0 : needsPlusOne cfg' mSucc = 0 := by
          have hft := (hasColor_iff cfg' (.F mSucc)).mpr (Exists.intro r0 hr0.2.2.2.1)
          have hbt := (hasColor_iff cfg' (.B mSucc)).mpr (Exists.intro rF hBpost)
          dsimp only [needsPlusOne]; rw [hft, hbt]; rfl
        have hinv' := shift_mode_common hinv hnot_safe hstep mSucc (Or.inr hmv) hsp hFB_no_S
          hFB_succ.2 hFB_succ.1 huniqF huniqB (by rw [hmv, ite_eq_right (by omega), hnp0]; omega)
          .gammaB d (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
          hb_not_nbr
        exact Exists.intro .gammaB (Exists.intro mSucc (Exists.intro d (And.intro hinv' (fun _ => Or.inl hcr_gt))))
      . cases htri with | intro r0 hr0 =>
        have huniqF := shift_uniq_F_of_r0 hinv hstep (by omega : m.val < mSucc.val) hsp r0
          hr0.2.2.2.2.2.2 hnonsp_noF
        have hnp0 : needsPlusOne cfg' mSucc = 0 := by
          have hft := (hasColor_iff cfg' (.F mSucc)).mpr (Exists.intro r0 hr0.2.2.2.1)
          have hbt := (hasColor_iff cfg' (.B mSucc)).mpr (Exists.intro rF hBpost)
          dsimp only [needsPlusOne]; rw [hft, hbt]; rfl
        have hinv' := shift_mode_common hinv hnot_safe hstep mSucc (Or.inr hmv) hsp hFB_no_S
          hFB_succ.2 hFB_succ.1 huniqF huniqB (by rw [hmv, ite_eq_right (by omega), hnp0]; omega)
          .gammaCrashF d (Exists.intro r0 (And.intro hr0.2.2.2.1 (And.intro hr0.2.2.1 hr0.2.2.2.2.1)))
          hb_not_nbr
        exact Exists.intro .gammaCrashF (Exists.intro mSucc (Exists.intro d (And.intro hinv' (fun _ => Or.inl hcr_gt))))
      . cases htri with | intro hnoF_sp hwit =>
        have hnoF' : forall r, Not (cfg'.col r = .F mSucc) := fun r hf => by
          by_cases hcr : cfg.crashed r = true
          . rw [(hcr_keep r hcr).2.1] at hf; exact absurd (hinv.all_FB_le_m r mSucc (Or.inl hf)) (by omega)
          . have hcr0 : cfg.crashed r = false := Bool.eq_false_iff.mpr hcr
            by_cases hns : exists i : Fin f, cfg.col r = .S i
            . exact (hnoF_sp r hns.choose hcr0 hns.choose_spec).1 hf
            . exact hnonsp_noF r hcr0 hns hf
        have huniqF : forall r1 r2, cfg'.col r1 = .F mSucc -> cfg'.col r2 = .F mSucc -> r1 = r2 :=
          fun r1 _ h1 _ => absurd h1 (hnoF' r1)
        have hnp1 : needsPlusOne cfg' mSucc = 1 := by
          have hff : hasColor cfg' (.F mSucc) = false := Bool.eq_false_iff.mpr fun h =>
            let hw := (hasColor_iff cfg' (.F mSucc)).mp h; hnoF' hw.choose hw.choose_spec
          dsimp only [needsPlusOne]; rw [hff]; rfl
        have hslack : mSucc.val + needsPlusOne cfg' mSucc <= m.val + needsPlusOne cfg m +
            (if mSucc.val = m.val then 0 else
              countFin (f + 2) (fun r => cfg.crashed r && decide (cfg.col r = .F m \/ cfg.col r = .B m))) +
            countFin (f + 2) (fun r => newCrashNotFB cfg cfg' mSucc r &&
              !decide (exists k : Fin f, cfg.col r = .S k /\ 1 <= k.val)) +
            (if hasLiveSpare cfg 0 then 0 else 1) := by
          rw [hmv, ite_eq_right (by omega), hnp1]
          cases hwit with
          | inl hc0 =>
            cases hc0 with | intro r0 hr0 => cases hr0.2 with | intro j0 hj0 =>
            have hl0 := lowCr_of_witness (m' := mSucc) hr0.1 hj0.2.2.1
              (by rw [hj0.2.2.2.1]; intro h; cases h) (by rw [hj0.2.2.2.1]; intro h; cases h)
              (fun h => by
                cases h with | intro k hk => rw [hj0.2.1] at hk; have := congrArg Fin.val (Alg1Col.S.inj hk.1); omega)
            omega
          | inr hno0 => rw [ite_eq_right hno0]; omega
        have hinv' := shift_mode_common hinv hnot_safe hstep mSucc (Or.inr hmv) hsp hFB_no_S
          hFB_succ.2 hFB_succ.1 huniqF huniqB hslack .gammaCrashB d hnoF'
          (Exists.intro rF (And.intro hBpost (And.intro hcrF' hevF.1)))
        exact Exists.intro .gammaCrashB (Exists.intro mSucc (Exists.intro d (And.intro hinv' (fun _ => Or.inl hcr_gt))))
  . rw [ite_eq_right hcrF'] at hevF
    cases hevF.2 with | intro b hb_pos =>
    cases step_promB_split hinv hnot_safe hstep hmv hsp rF hnonsp_rF hevF.1 hb_pos hold1
      (fun h => numCrashed_strict_of_crash hstep hrF.2.1 h) with
    | intro mode' hm' => exact Exists.intro mode' (Exists.intro mSucc (Exists.intro b hm'))

/-! ## Section 2: Unified Step Preservation, Rank Decrease, and Safe-Mode Steps -/

/-- Closed step preservation across all 10 modes of `Alg1Inv`. -/
theorem alg1_step_preserves {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg') :
    exists mode' m' u' d', Alg1Inv n f hn mode' m' u' d' cfg' /\
      (mode = .safeLive -> numCrashed cfg' = numCrashed cfg ->
        mode' = .safeLive /\ m' = m /\ d' = d /\
        u' = walk (ringTrack n (by omega)) u (!d) 1) /\
      (Not (mode' = .safeLive) ->
        numCrashed cfg < numCrashed cfg' \/
        (numCrashed cfg' = numCrashed cfg /\ m.val < m'.val) \/
        (numCrashed cfg' = numCrashed cfg /\ m' = m /\ phaseRank mode' < phaseRank mode) \/
        (numCrashed cfg' = numCrashed cfg /\ m' = m /\ mode' = mode /\
          minLiveSpare cfg' < minLiveSpare cfg)) := by
  have hcm := numCrashed_mono hstep
  have doShift (hm : mode = .gammaFDeadB \/ mode = .gammaFB \/ mode = .gammaCrashF \/ mode = .gammaCrashB) :
      exists mode' m' u' d', Alg1Inv n f hn mode' m' u' d' cfg' /\
        (mode = .safeLive -> numCrashed cfg' = numCrashed cfg ->
          mode' = .safeLive /\ m' = m /\ d' = d /\
          u' = walk (ringTrack n (by omega)) u (!d) 1) /\
        (Not (mode' = .safeLive) ->
          numCrashed cfg < numCrashed cfg' \/
          (numCrashed cfg' = numCrashed cfg /\ m.val < m'.val) \/
          (numCrashed cfg' = numCrashed cfg /\ m' = m /\ phaseRank mode' < phaseRank mode) \/
          (numCrashed cfg' = numCrashed cfg /\ m' = m /\ mode' = mode /\
            minLiveSpare cfg' < minLiveSpare cfg)) := by
    cases step_allDeadFB_shift hinv hm hstep with | intro mode' hw =>
    cases hw with | intro m' hm' =>
    refine Exists.intro mode' (Exists.intro m' (Exists.intro u (Exists.intro d
      (And.intro hm'.1 (And.intro (fun h => by rcases hm with rfl | rfl | rfl | rfl <;> cases h) fun _ => ?_)))))
    rcases hm'.2.2 with hcr | hm | hsp
    . exact Or.inl hcr
    . exact Or.inr (Or.inl hm)
    . exact Or.inr (Or.inr (Or.inr hsp))
  cases mode with
  | safeLive =>
    cases step_stay_inv hinv (Or.inl rfl) hstep with | intro mode' hm' =>
    exact Exists.intro mode' (Exists.intro m (Exists.intro (walk (ringTrack n (by omega)) u (!d) 1)
      (Exists.intro d (And.intro hm'.1 (And.intro (fun _ hnc => And.intro (hm'.2.1 rfl hnc)
        (And.intro rfl (And.intro rfl rfl))) fun hns => Or.inl ((hm'.2.2 hns).1 rfl).1)))))
  | safeBDead =>
    cases step_stay_inv hinv (Or.inr (Or.inl rfl)) hstep with | intro mode' hm' =>
    refine Exists.intro mode' (Exists.intro m (Exists.intro (walk (ringTrack n (by omega)) u (!d) 1)
      (Exists.intro d (And.intro hm'.1 (And.intro (fun h => by cases h) fun hns => ?_)))))
    rcases (hm'.2.2 hns).2.1 rfl with hpr | hlt
    . by_cases hcr : numCrashed cfg < numCrashed cfg'
      . exact Or.inl hcr
      . exact Or.inr (Or.inr (Or.inl (And.intro (by omega) (And.intro rfl hpr))))
    . exact Or.inl hlt
  | gammaFCrashedSame =>
    cases step_stay_inv hinv (Or.inr (Or.inr rfl)) hstep with | intro mode' hm' =>
    refine Exists.intro mode' (Exists.intro m (Exists.intro (walk (ringTrack n (by omega)) u (!d) 1)
      (Exists.intro d (And.intro hm'.1 (And.intro (fun h => by cases h) fun hns => ?_)))))
    by_cases hcr : numCrashed cfg < numCrashed cfg'
    . exact Or.inl hcr
    . exact Or.inr (Or.inr (Or.inl (And.intro (by omega) (And.intro rfl ((hm'.2.2 hns).2.2 rfl)))))
  | gammaFDeadB => exact doShift (Or.inl rfl)
  | gammaFB => exact doShift (Or.inr (Or.inl rfl))
  | gammaCrashF => exact doShift (Or.inr (Or.inr (Or.inl rfl)))
  | gammaCrashB => exact doShift (Or.inr (Or.inr (Or.inr rfl)))
  | gammaWaitB =>
    cases step_gammaWaitB hinv hstep with | intro mode' hm' =>
    refine Exists.intro mode' (Exists.intro m (Exists.intro u (Exists.intro d
      (And.intro hm'.1 (And.intro (fun h => by cases h) fun hns => ?_)))))
    rcases hm'.2 hns with hcr | hpr | hsp
    . exact Or.inl hcr
    . exact Or.inr (Or.inr (Or.inl (And.intro hpr.1 (And.intro rfl hpr.2))))
    . exact Or.inr (Or.inr (Or.inr (And.intro hsp.1 (And.intro rfl (And.intro hsp.2.1 hsp.2.2)))))
  | gammaF =>
    cases step_gammaF hinv hstep with | intro mode' hw => cases hw with | intro m' hm' =>
    exact Exists.intro mode' (Exists.intro m' (Exists.intro u (Exists.intro d
      (And.intro hm'.1 (And.intro (fun h => by cases h) fun hns =>
        Or.elim (hm'.2 hns) Or.inl (fun h => Or.inr (Or.inl h)))))))
  | gammaB =>
    cases step_gammaB hinv hstep with | intro mode' hw => cases hw with | intro m' hw2 =>
    cases hw2 with | intro d' hm' =>
    exact Exists.intro mode' (Exists.intro m' (Exists.intro u (Exists.intro d'
      (And.intro hm'.1 (And.intro (fun h => by cases h) fun hns =>
        Or.elim (hm'.2 hns) Or.inl (fun h => Or.inr (Or.inl h)))))))

private theorem step_m_mono {n f : Nat} {hn : 4 <= n} {mode mode' : Alg1Mode}
    {m m' : Fin (f + 1)} {u u' : Fin n} {d d' : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg) (hinv' : Alg1Inv n f hn mode' m' u' d' cfg')
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg') : m.val <= m'.val := by
  have keepCol : forall r (k : Fin (f + 1)), cfg.crashed r = true ->
      (cfg.col r = .F k \/ cfg.col r = .B k) -> k.val <= m'.val := fun r k hcr hfb => by
    have hsr := hstep.step_rule r; rw [ite_eq_left hcr] at hsr
    exact hinv'.all_FB_le_m r k (by rw [hsr.2]; exact hfb)
  cases mode with
  | safeLive | safeBDead =>
    have hf := hinv.f_spec; have hb := hinv.b_spec; dsimp only at hf hb
    cases hf with | intro rF hrF => cases hb with | intro rB hrB =>
    exact hinv'.all_FB_le_m rF m (Or.inl (eval_F1 hinv hstep
      (Exists.intro rB (And.intro hrB.1 hrB.2.2)) hrF.2.1 hrF.1 hrF.2.2).1)
  | gammaB =>
    have hm_lt := alg1Inv_m_lt_f hinv (by decide : Not (Alg1Mode.gammaB = .safeLive))
    have hf := hinv.f_spec; have hb := hinv.b_spec; dsimp only at hf hb
    cases hf with | intro rF hrF =>
    have hev := eval_F2 hinv hstep hm_lt (fun rB b h => (hb rB h.1).2 b h.2) hrF.2.1 hrF.1 hrF.2.2
    by_cases hcr' : cfg'.crashed rF = true
    . rw [ite_eq_left hcr'] at hev
      cases hev.2 with
      | inl hF => exact hinv'.all_FB_le_m rF m (Or.inl hF)
      | inr hB => have := hinv'.all_FB_le_m rF (Fin.mk (m.val + 1) (by omega)) (Or.inr hB); dsimp only at this; omega
    . rw [ite_eq_right hcr'] at hev
      have := hinv'.all_FB_le_m rF (Fin.mk (m.val + 1) (by omega)) (Or.inr hev.1); dsimp only at this; omega
  | gammaF | gammaFDeadB | gammaFB | gammaCrashF | gammaFCrashedSame =>
    have hf := hinv.f_spec; dsimp only at hf
    cases hf with | intro rF hrF => exact keepCol rF m hrF.2.1 (Or.inl hrF.1)
  | gammaCrashB =>
    have hb := hinv.b_spec; dsimp only at hb
    cases hb with | intro rB hrB => exact keepCol rB m hrB.2.1 (Or.inr hrB.1)
  | gammaWaitB =>
    have hf := hinv.f_spec; have hb := hinv.b_spec; dsimp only at hf hb
    cases hb with | intro rB hrB =>
    by_cases hcrB : cfg.crashed rB = true
    . exact keepCol rB m hcrB (Or.inr hrB.1)
    . exact hinv'.all_FB_le_m rB m (Or.inr (eval_B_idle hinv hstep hf (Bool.eq_false_iff.mpr hcrB) hrB.1 hrB.2).2)

private def NoSameMSafe : Alg1Mode -> Prop
  | .gammaF | .gammaFDeadB | .gammaFB | .gammaCrashF | .gammaCrashB | .gammaFCrashedSame | .gammaB => True
  | _ => False

private theorem live_S_or_B_not_Fm {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    {r : Fin (f + 2)} (hcr : cfg.crashed r = false)
    (hcol : (exists i : Fin f, cfg.col r = .S i) \/ cfg.col r = .B m)
    (hnoB_if_S : (exists i : Fin f, cfg.col r = .S i) ->
      forall rB b, Not (cfg.col rB = .B m /\
        cfg.pos rB = walk (ringTrack n (by omega)) (cfg.pos r) b 1)) :
    Not (cfg'.col r = .F m) := by
  intro hc'
  have hor := step_orient_rule hstep hcr true
  let v := viewAt (ringTrack n (by omega)) 1 (f + 2) cfg.pos cfg.col r true
  have hm := mLocal_eq_global hinv r hcr true
  have hnot_dec : Not ((alg1Decide f v).1 = .F m) := by
    cases hcol with
    | inl hi =>
      cases hi with | intro i hi =>
      have hnoB := hnoB_if_S (Exists.intro i hi)
      have hBL : bagHas (v.left 0) (.B m) = false := Bool.eq_false_iff.mpr fun h => by
        cases (view_bagHas_left_iff cfg.pos cfg.col r true (.B m)).mp h with | intro rB hrB =>
        exact hnoB rB false (And.intro hrB.2 hrB.1)
      have hBR : bagHas (v.right 0) (.B m) = false := Bool.eq_false_iff.mpr fun h => by
        cases (view_bagHas_right_iff cfg.pos cfg.col r true (.B m)).mp h with | intro rB hrB =>
        exact hnoB rB true (And.intro hrB.2 hrB.1)
      have hsc : v.selfCol = .S i := hi
      dsimp only [alg1Decide]; rw [hm]; dsimp only; rw [hsc]; dsimp only
      rw [hBL, hBR, Bool.or_self, Bool.and_false, ite_eq_right (by decide)]
      simp only [Bool.false_and, Bool.false_or]; rw [ite_eq_right (by decide)]
      by_cases hi0 : i.val = 0
      . rw [dite_eq_left hi0]; by_cases hm_lt : m.val < f
        . rw [dite_eq_left hm_lt]; intro heq
          have hv := congrArg Fin.val (Alg1Col.F.inj heq); dsimp only at hv; omega
        . rw [dite_eq_right hm_lt]; intro heq; cases heq
      . rw [dite_eq_right hi0]; intro heq; cases heq
    | inr hB =>
      have hsc : v.selfCol = .B m := hB
      dsimp only [alg1Decide]; rw [hm]; dsimp only; rw [hsc]; dsimp only
      rw [ite_eq_left rfl]
      by_cases hF : bagHas (v.left 0) (.F m) = true \/ bagHas (v.right 0) (.F m) = true
      . rw [ite_eq_left (by cases hF with | inl h1 => simp [h1] | inr h2 => simp [h2])]; intro heq; cases heq
      . have hfl : bagHas (v.left 0) (.F m) = false := Bool.eq_false_iff.mpr fun h => hF (Or.inl h)
        have hfr : bagHas (v.right 0) (.F m) = false := Bool.eq_false_iff.mpr fun h => hF (Or.inr h)
        rw [hfl, hfr, Bool.or_self, ite_eq_right (by decide)]
        by_cases hF0 : bagHas v.here (.F m) = true
        . rw [ite_eq_left hF0]; by_cases hm_lt : m.val < f
          . rw [dite_eq_left hm_lt]; intro heq; cases heq
          . rw [dite_eq_right hm_lt]; intro heq; cases heq
        . rw [ite_eq_right hF0]; intro heq; cases heq
  change if cfg'.crashed r = true then
      cfg'.pos r = cfg.pos r /\ (cfg'.col r = cfg.col r \/ cfg'.col r = (alg1Decide f v).1)
    else cfg'.col r = (alg1Decide f v).1 /\
      MoveOutcome (ringTrack n (by omega)) (cfg.pos r) true v (alg1Decide f v).2 (cfg'.pos r) at hor
  by_cases hcr' : cfg'.crashed r = true
  . rw [ite_eq_left hcr'] at hor
    cases hor.2 with
    | inl he => rw [he] at hc'; cases hcol with
      | inl hi => cases hi with | intro i hi => rw [hc'] at hi; cases hi
      | inr hB => rw [hc'] at hB; cases hB
    | inr he => exact hnot_dec (he.symm.trans hc')
  . rw [ite_eq_right hcr'] at hor; exact hnot_dec (hor.1.symm.trans hc')

private theorem step_noSameMSafe {n f : Nat} {hn : 4 <= n} {mode mode' : Alg1Mode}
    {m m' : Fin (f + 1)} {u u' : Fin n} {d d' : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg) (hns : NoSameMSafe mode)
    (hinv' : Alg1Inv n f hn mode' m' u' d' cfg')
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg') (hmeq : m' = m) :
    NoSameMSafe mode' := by
  subst m'
  by_cases hres : NoSameMSafe mode'
  . exact hres
  . exfalso
    have hbad : mode' = .safeLive \/ mode' = .safeBDead \/ mode' = .gammaWaitB := by
      cases mode' <;> simp only [NoSameMSafe] at hres <;>
        first | exact absurd trivial hres | exact Or.inl rfl |
          exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    have hdead_safe (hno : forall r, Not (cfg'.col r = .F m /\ cfg'.crashed r = false))
        (hm' : mode' = .safeLive \/ mode' = .safeBDead) : False := by
      rcases hm' with rfl | rfl <;> (have hf' := hinv'.f_spec; dsimp only at hf'; cases hf' with
        | intro rF' hrF' => exact hno rF' (And.intro hrF'.1 hrF'.2.1))
    have noFm'_of_noB :
        (forall rB b, Not (cfg.col rB = .B m /\ cfg.pos rB = walk (ringTrack n (by omega)) u b 1)) ->
        (forall r, cfg.col r = .F m -> Not (cfg'.col r = .F m /\ cfg'.crashed r = false)) ->
        forall r, Not (cfg'.col r = .F m /\ cfg'.crashed r = false) := by
      intro hnoB hnoFm r hc'
      have hcr : cfg.crashed r = false := Bool.eq_false_iff.mpr fun ht => by
        have := hstep.crashed_mono r ht; rw [this] at hc'; cases hc'.2
      cases hc0 : cfg.col r with
      | F k => have hk := hinv.live_FB_eq_m r k hcr (Or.inl hc0); rw [hk] at hc0; exact hnoFm r hc0 hc'
      | B k =>
        have hk := hinv.live_FB_eq_m r k hcr (Or.inr hc0); rw [hk] at hc0
        exact live_S_or_B_not_Fm hinv hstep hcr (Or.inr hc0)
          (fun h => by cases h with | intro i hi => rw [hc0] at hi; cases hi) hc'.1
      | S i =>
        exact live_S_or_B_not_Fm hinv hstep hcr (Or.inl (Exists.intro i hc0))
          (fun _ => by rw [hinv.live_spares_u r i hcr hc0]; exact hnoB) hc'.1
    cases mode with
    | safeLive | safeBDead | gammaWaitB => simp only [NoSameMSafe] at hns
    | gammaF | gammaFDeadB | gammaFB | gammaCrashF | gammaFCrashedSame =>
      have hf := hinv.f_spec; dsimp only at hf
      cases hf with | intro rF hrF =>
      have hsr := hstep.step_rule rF; rw [ite_eq_left hrF.2.1] at hsr
      have hcol' : cfg'.col rF = .F m := hsr.2.trans hrF.1
      have hcr' : cfg'.crashed rF = true := hstep.crashed_mono rF hrF.2.1
      rcases hbad with rfl | rfl | rfl
      . exact hdead_safe (fun r hc => by rw [hinv'.uniq_Fm r rF hc.1 hcol', hcr'] at hc; cases hc.2) (Or.inl rfl)
      . exact hdead_safe (fun r hc => by rw [hinv'.uniq_Fm r rF hc.1 hcol', hcr'] at hc; cases hc.2) (Or.inr rfl)
      . exact hinv'.f_spec rF hcol'
    | gammaB =>
      have hm_lt := alg1Inv_m_lt_f hinv (by decide : Not (Alg1Mode.gammaB = .safeLive))
      have hf := hinv.f_spec; have hb := hinv.b_spec; dsimp only at hf hb
      cases hf with | intro rF hrF =>
      have hnoB : forall rB b, Not (cfg.col rB = .B m /\
          cfg.pos rB = walk (ringTrack n (by omega)) u b 1) := fun rB b h => (hb rB h.1).2 b h.2
      have hev := eval_F2 hinv hstep hm_lt hnoB hrF.2.1 hrF.1 hrF.2.2
      have hnoFm := noFm'_of_noB hnoB fun r hcol hc' => by
        rw [hinv.uniq_Fm r rF hcol hrF.1] at hc'
        rw [ite_eq_right (by rw [hc'.2]; decide)] at hev
        rw [hev.1] at hc'; cases hc'.1
      rcases hbad with rfl | rfl | rfl
      . exact hdead_safe hnoFm (Or.inl rfl)
      . exact hdead_safe hnoFm (Or.inr rfl)
      . by_cases hcrF' : cfg'.crashed rF = true
        . rw [ite_eq_left hcrF'] at hev
          cases hev.2 with
          | inl hF => exact hinv'.f_spec rF hF
          | inr hB =>
            have := hinv'.all_FB_le_m rF (Fin.mk (m.val + 1) (by omega)) (Or.inr hB); dsimp only at this; omega
        . rw [ite_eq_right hcrF'] at hev
          have := hinv'.all_FB_le_m rF (Fin.mk (m.val + 1) (by omega)) (Or.inr hev.1); dsimp only at this; omega
    | gammaCrashB =>
      have hf := hinv.f_spec; have hb := hinv.b_spec; dsimp only at hf hb
      cases hb with | intro rB hrB =>
      have hnoB : forall rB1 b, Not (cfg.col rB1 = .B m /\ cfg.pos rB1 = walk (ringTrack n (by omega)) u b 1) :=
        fun rB1 b h => by rw [hinv.uniq_Bm rB1 rB h.1 hrB.1, hrB.2.2] at h; exact ringMove_ne_self n hn u b h.2.symm
      have hnoFm := noFm'_of_noB hnoB (fun r hc => absurd hc (hf r))
      rcases hbad with rfl | rfl | rfl
      . exact hdead_safe hnoFm (Or.inl rfl)
      . exact hdead_safe hnoFm (Or.inr rfl)
      . cases alg1Inv_exists_live_spare hinv' (by decide : Not (Alg1Mode.gammaWaitB = .safeLive)) with | intro rS hrS =>
        cases hrS.2 with | intro i hi =>
        have hcrS : cfg.crashed rS = false := Bool.eq_false_iff.mpr fun ht => by
          have := hstep.crashed_mono rS ht; rw [this] at hrS; cases hrS.1
        have hS_col : exists j : Fin f, cfg.col rS = .S j := by
          cases hc0 : cfg.col rS with
          | S j => exact Exists.intro j rfl
          | F k => have hk := hinv.live_FB_eq_m rS k hcrS (Or.inl hc0); rw [hk] at hc0; exact absurd hc0 (hf rS)
          | B k =>
            have hk := hinv.live_FB_eq_m rS k hcrS (Or.inr hc0); rw [hk] at hc0
            rw [hinv.uniq_Bm rS rB hc0 hrB.1, hrB.2.1] at hcrS; cases hcrS
        cases hS_col with | intro j hj =>
        have hpu := hinv.live_spares_u rS j hcrS hj
        have hposS' : cfg'.pos rS = u := by
          have hor := step_orient_rule hstep hcrS true
          let v := viewAt (ringTrack n (by omega)) 1 (f + 2) cfg.pos cfg.col rS true
          have hm := mLocal_eq_global hinv rS hcrS true
          have hBL : bagHas (v.left 0) (.B m) = false := Bool.eq_false_iff.mpr fun h => by
            cases (view_bagHas_left_iff cfg.pos cfg.col rS true (.B m)).mp h with | intro r1 hr1 =>
            exact hnoB r1 false (And.intro hr1.2 (by rw [<- hpu]; exact hr1.1))
          have hBR : bagHas (v.right 0) (.B m) = false := Bool.eq_false_iff.mpr fun h => by
            cases (view_bagHas_right_iff cfg.pos cfg.col rS true (.B m)).mp h with | intro r1 hr1 =>
            exact hnoB r1 true (And.intro hr1.2 (by rw [<- hpu]; exact hr1.1))
          have hdir : (alg1Decide f v).2 = .stay := by
            have hsc : v.selfCol = .S j := hj
            dsimp only [alg1Decide]; rw [hm]; dsimp only; rw [hsc]; dsimp only
            rw [hBL, hBR, Bool.or_self, Bool.and_false, ite_eq_right (by decide)]
            simp only [Bool.false_and, Bool.false_or]; rw [ite_eq_right (by decide)]
          change if cfg'.crashed rS = true then _ else cfg'.col rS = (alg1Decide f v).1 /\
            MoveOutcome (ringTrack n (by omega)) (cfg.pos rS) true v (alg1Decide f v).2 (cfg'.pos rS) at hor
          rw [ite_eq_right (by rw [hrS.1]; decide), hdir] at hor
          exact hor.2.trans hpu
        have hu' : u = u' := hposS'.symm.trans (hinv'.live_spares_u rS i hrS.1 hi)
        have hsrB := hstep.step_rule rB; rw [ite_eq_left hrB.2.1] at hsrB
        have hb' := hinv'.b_spec; dsimp only at hb'
        cases hb' with | intro rB' hrB' =>
        rw [hinv'.uniq_Bm rB' rB hrB'.1 (hsrB.2.trans hrB.1), hsrB.1, hrB.2.2, hu'] at hrB'
        exact ringMove_ne_self n hn u' d' hrB'.2.symm

private theorem alg1Inv_of_legit_base {n f : Nat} {hn : 4 <= n} {m : Nat}
    {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hleg : Legitimate n f hn cfg) (hgm : globalM f (f + 2) cfg.col = m) (hm : m <= f) :
    let mf : Fin (f + 1) := Fin.mk m (Nat.lt_succ_of_le hm)
    numCrashed cfg <= f /\
    (forall r1 r2 (i : Fin f), cfg.crashed r1 = false -> cfg.crashed r2 = false ->
      cfg.col r1 = .S i -> cfg.col r2 = .S i -> r1 = r2) /\
    (forall r (k : Fin (f + 1)), cfg.crashed r = false -> (cfg.col r = .F k \/ cfg.col r = .B k) -> k = mf) /\
    (forall r (k : Fin (f + 1)), (cfg.col r = .F k \/ cfg.col r = .B k) -> k.val <= mf.val) /\
    (forall r1 r2, cfg.col r1 = .F mf -> cfg.col r2 = .F mf -> r1 = r2) /\
    (forall r1 r2, cfg.col r1 = .B mf -> cfg.col r2 = .B mf -> r1 = r2) /\
    mf.val + needsPlusOne cfg mf <= fPrime cfg mf /\
    (forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      mf.val + needsPlusOne cfg mf + missingBelow cfg i.val <= fPrime cfg mf) /\
    (forall r, cfg.crashed r = false ->
      (exists i : Fin f, cfg.col r = .S i) \/ cfg.col r = .F mf \/ cfg.col r = .B mf) := by
  cases hleg with | intro hmL hleg =>
  cases hleg with | intro hb_base hleg => cases hleg with | intro hb_sp hleg =>
  cases hleg with | intro _ hleg => cases hleg with | intro hlive_cols hleg =>
  cases hleg with | intro hus hleg => cases hus with | intro _ hsp_u =>
  cases hleg with | intro huniqF hleg => cases hleg with | intro huniqB hleg =>
  cases hleg with | intro _ hleg => cases hleg with | intro _ hcr_b =>
  have hmL_eq : Fin.mk (globalM f (f + 2) cfg.col) (Nat.lt_succ_of_le hmL) =
      Fin.mk m (Nat.lt_succ_of_le hm) := Fin.ext hgm
  refine And.intro hcr_b (And.intro hsp_u.2 (And.intro ?_
    (And.intro (fun r k hfb => Nat.le_trans (le_globalM_of_FB cfg.col r k hfb) (Nat.le_of_eq hgm))
      (And.intro (by rw [<- hmL_eq]; exact huniqF) (And.intro (by rw [<- hmL_eq]; exact huniqB)
        (And.intro (by rw [<- hmL_eq]; exact hb_base)
          (And.intro (by rw [<- hmL_eq]; exact hb_sp) (fun r hcr => by rw [<- hmL_eq]; exact hlive_cols r hcr))))))))
  intro r k hcr hfb; cases hlive_cols r hcr with
  | inl hs => cases hs with | intro i hi =>
    cases hfb with | inl h => rw [hi] at h; cases h | inr h => rw [hi] at h; cases h
  | inr h => cases h with
    | inl hfk => rw [hmL_eq] at hfk; cases hfb with
      | inl hf => exact Alg1Col.F.inj (hf.symm.trans hfk)
      | inr hb => rw [hfk] at hb; cases hb
    | inr hbk => rw [hmL_eq] at hbk; cases hfb with
      | inl hf => rw [hbk] at hf; cases hf
      | inr hb => exact Alg1Col.B.inj (hb.symm.trans hbk)

/-- **Lemma 5 (`Gamma_m^{safe}` single-step exploration):** from `GammaSafeLive`, if neither `F_m`
nor `B_m` crashes in a `FsyncCycleStep`, `cfg'` stays in `GammaSafeLive` and every surviving
robot moves in the direction `!d` from `B_m` to `F_m`. -/
theorem lem5_safe_step {n f : Nat} {hn : 4 <= n} {m : Nat}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hsafe : GammaSafeLive n f hn m cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hno_FB_crash : forall r (hm : m <= f),
      (cfg.col r = .F (Fin.mk m (Nat.lt_succ_of_le hm)) \/
       cfg.col r = .B (Fin.mk m (Nat.lt_succ_of_le hm))) -> cfg'.crashed r = false) :
    GammaSafeLive n f hn m cfg' /\
    exists (hm : m <= f) (rF rB : Fin (f + 2)) (d : Bool),
      let mf : Fin (f + 1) := Fin.mk m (Nat.lt_succ_of_le hm)
      cfg.col rF = .F mf /\ cfg.col rB = .B mf /\
      cfg.pos rB = walk (ringTrack n (by omega)) (cfg.pos rF) d 1 /\
      forall r, cfg'.crashed r = false -> cfg'.pos r = walk (ringTrack n (by omega)) (cfg.pos r) (!d) 1 := by
  cases hsafe.1.2.2 with | intro hm hs1 => cases hs1 with | intro rF hs1 =>
  cases hs1 with | intro rB hs1 => cases hs1 with | intro d hs1 =>
  cases hs1 with | intro hF_col hs1 => cases hs1 with | intro hF_live hs1 =>
  cases hs1 with | intro hB_col hs1 => cases hs1 with | intro hB_pos hsp_u =>
  cases hsafe.2 with | intro hm2 hs2 => cases hs2 with | intro rB2 hs2 =>
  cases hs2 with | intro hB2_col hB2_live =>
  have hbase := alg1Inv_of_legit_base hsafe.1.1 hsafe.1.2.1 hm
  rw [hbase.2.2.2.2.2.1 rB2 rB hB2_col hB_col] at hB2_live
  have hinv : Alg1Inv n f hn .safeLive (Fin.mk m (Nat.lt_succ_of_le hm)) (cfg.pos rF) d cfg :=
    Alg1Inv.mk (fun r => (hstep.all_look r).1) hbase.1 hsp_u hbase.2.1
      hbase.2.2.1 hbase.2.2.2.1 hbase.2.2.2.2.1 hbase.2.2.2.2.2.1
      hbase.2.2.2.2.2.2.1 hbase.2.2.2.2.2.2.2.1
      (Exists.intro rF (And.intro hF_col (And.intro hF_live rfl)))
      (Exists.intro rB (And.intro hB_col (And.intro hB2_live hB_pos)))
  cases step_stay_inv hinv (Or.inl rfl) hstep with | intro mode' hm' =>
  have hmode' : mode' = .safeLive := by
    by_cases h : mode' = .safeLive
    . exact h
    . exfalso; cases ((hm'.2.2 h).1 rfl).2 with | intro r hr =>
      exact absurd (hno_FB_crash r hm hr.1) (by rw [hr.2]; decide)
  rw [hmode'] at hm'
  refine And.intro (alg1Inv_safeLive_to_gammaSafe hm'.1)
    (Exists.intro hm (Exists.intro rF (Exists.intro rB (Exists.intro d
      (And.intro hF_col (And.intro hB_col (And.intro hB_pos fun r hcr' => ?_)))))))
  have hcr : cfg.crashed r = false := Bool.eq_false_iff.mpr fun ht => by
    rw [hstep.crashed_mono r ht] at hcr'; cases hcr'
  cases hbase.2.2.2.2.2.2.2.2 r hcr with
  | inl hs =>
    cases hs with | intro i hi =>
    have hev := (eval_S1 hinv hstep (Exists.intro rF (And.intro hF_col rfl))
      (Exists.intro rB (And.intro hB_col hB_pos)) hcr hi).2
    rw [ite_eq_right (by rw [hcr']; decide)] at hev; rw [hsp_u r i hcr hi]; exact hev
  | inr hfb => cases hfb with
    | inl hfk =>
      have hr := hbase.2.2.2.2.1 r rF hfk hF_col
      have hev := (eval_F1 hinv hstep (Exists.intro rB (And.intro hB_col hB_pos)) hcr hfk (by rw [hr])).2
      rw [ite_eq_right (by rw [hcr']; decide)] at hev; rw [hr] at hev; rw [hr]; exact hev
    | inr hbk =>
      have hr := hbase.2.2.2.2.2.1 r rB hbk hB_col
      have hev := (eval_B1 hinv hstep (Exists.intro rF (And.intro hF_col rfl)) hcr hbk
        (by rw [hr]; exact hB_pos)).2
      rw [ite_eq_right (by rw [hcr']; decide)] at hev
      rw [hr] at hev; rw [hr, hB_pos]; exact hev.trans (ring_walk_cancel hn (cfg.pos rF) d).symm

private def alg1Rank (n f : Nat) (hn : 4 <= n) (mode : Alg1Mode) (m : Fin (f + 1))
    (cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)) : Nat :=
  let w4 := f + 1; let w3 := 4 * w4
  (f - numCrashed cfg) * ((f + 1) * w3) + (f - m.val) * w3 + phaseRank mode * w4 + minLiveSpare cfg

private theorem alg1Rank_lt {n f : Nat} {hn : 4 <= n} {mode mode' : Alg1Mode}
    {m m' : Fin (f + 1)} {u u' : Fin n} {d d' : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (_hinv : Alg1Inv n f hn mode m u d cfg) (hinv' : Alg1Inv n f hn mode' m' u' d' cfg')
    (hdec :
      numCrashed cfg < numCrashed cfg' \/ (numCrashed cfg' = numCrashed cfg /\ m.val < m'.val) \/
      (numCrashed cfg' = numCrashed cfg /\ m' = m /\ phaseRank mode' < phaseRank mode) \/
      (numCrashed cfg' = numCrashed cfg /\ m' = m /\ mode' = mode /\ minLiveSpare cfg' < minLiveSpare cfg)) :
    alg1Rank n f hn mode' m' cfg' < alg1Rank n f hn mode m cfg := by
  dsimp only [alg1Rank]
  have hsp' := (minLiveSpare_spec cfg').1; have hcr' := hinv'.crashed_bound; have hm' := Nat.le_of_lt_succ m'.isLt
  have hpr' : phaseRank mode' <= 3 := by cases mode' <;> simp [phaseRank]
  have h4eq : 4 * (f + 1) = 3 * (f + 1) + (f + 1) := Nat.succ_mul 3 _
  have htail : phaseRank mode' * (f + 1) + minLiveSpare cfg' < 4 * (f + 1) := by
    have hp := Nat.mul_le_mul_right (f + 1) hpr'; rw [h4eq]; omega
  rcases hdec with hlt | hlt | hlt | hlt
  . have h2 := Nat.mul_le_mul_right ((f + 1) * (4 * (f + 1))) (by omega : f - numCrashed cfg' + 1 <= f - numCrashed cfg)
    have hb := Nat.mul_le_mul_right (4 * (f + 1)) (by omega : f - m'.val <= f)
    have he : f * (4 * (f + 1)) + 4 * (f + 1) = (f + 1) * (4 * (f + 1)) := (Nat.succ_mul f _).symm
    rw [Nat.succ_mul] at h2; omega
  . have h3 := Nat.mul_le_mul_right (4 * (f + 1)) (by omega : f - m'.val + 1 <= f - m.val)
    rw [show f - numCrashed cfg' = f - numCrashed cfg by omega]; rw [Nat.succ_mul] at h3; omega
  . have h3 := Nat.mul_le_mul_right (f + 1) hlt.2.2
    rw [show f - numCrashed cfg' = f - numCrashed cfg by omega, show f - m'.val = f - m.val by rw [hlt.2.1]]
    rw [Nat.succ_mul] at h3; omega
  . rw [show f - numCrashed cfg' = f - numCrashed cfg by omega, show f - m'.val = f - m.val by rw [hlt.2.1],
      show phaseRank mode' = phaseRank mode by rw [hlt.2.2.1]]; omega

private theorem alg1_reaches_safeLive {n f : Nat} {hn : 4 <= n}
    {cfg0 : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f cfg0) :
    forall (k t0 : Nat) (mode : Alg1Mode) (m : Fin (f + 1)) (u : Fin n) (d : Bool),
      Alg1Inv n f hn mode m u d (e.cfg t0) -> alg1Rank n f hn mode m (e.cfg t0) <= k ->
      exists t m' u' d', t0 <= t /\ Alg1Inv n f hn .safeLive m' u' d' (e.cfg t) /\
        m.val <= m'.val /\ (NoSameMSafe mode -> m.val < m'.val) := by
  intro k; induction k with
  | zero =>
    intro t0 mode m u d hinv hrk
    by_cases hsafe : mode = .safeLive
    . rw [hsafe] at hinv |-
      exact Exists.intro t0 (Exists.intro m (Exists.intro u (Exists.intro d
        (And.intro (Nat.le_refl _) (And.intro hinv (And.intro (Nat.le_refl _)
          (fun h => by simp [NoSameMSafe] at h)))))))
    . exfalso; have hm_lt := alg1Inv_m_lt_f hinv hsafe; dsimp only [alg1Rank] at hrk
      have hpos : 0 < (f - m.val) * (4 * (f + 1)) := Nat.mul_pos (by omega) (by omega); omega
  | succ k ih =>
    intro t0 mode m u d hinv hrk
    by_cases hsafe : mode = .safeLive
    . rw [hsafe] at hinv |-
      exact Exists.intro t0 (Exists.intro m (Exists.intro u (Exists.intro d
        (And.intro (Nat.le_refl _) (And.intro hinv (And.intro (Nat.le_refl _)
          (fun h => by simp [NoSameMSafe] at h)))))))
    . cases alg1_step_preserves hinv (e.steps t0) with | intro mode1 hw1 =>
      cases hw1 with | intro m1 hw2 => cases hw2 with | intro u1 hw3 => cases hw3 with | intro d1 hm1 =>
      have hm_le1 := step_m_mono hinv hm1.1 (e.steps t0)
      by_cases hs1 : mode1 = .safeLive
      . rw [hs1] at hm1
        refine Exists.intro (t0 + 1) (Exists.intro m1 (Exists.intro u1 (Exists.intro d1
          (And.intro (Nat.le_succ t0) (And.intro hm1.1 (And.intro hm_le1 fun hns => ?_))))))
        by_cases hlt : m.val < m1.val
        . exact hlt
        . exfalso; exact step_noSameMSafe hinv hns hm1.1 (e.steps t0) (Fin.ext (by omega))
      . have hlt := alg1Rank_lt hinv hm1.1 (hm1.2.2 hs1)
        cases ih (t0 + 1) mode1 m1 u1 d1 hm1.1 (by omega) with | intro t hw =>
        cases hw with | intro m' hw => cases hw with | intro u' hw => cases hw with | intro d' hw =>
        refine Exists.intro t (Exists.intro m' (Exists.intro u' (Exists.intro d'
          (And.intro (Nat.le_trans (Nat.le_succ t0) hw.1)
            (And.intro hw.2.1 (And.intro (Nat.le_trans hm_le1 hw.2.2.1) fun hns => ?_))))))
        by_cases hmlt : m.val < m1.val
        . exact Nat.lt_of_lt_of_le hmlt hw.2.2.1
        . have heq : m1 = m := Fin.ext (by omega)
          have h := hw.2.2.2 (step_noSameMSafe hinv hns hm1.1 (e.steps t0) heq); rw [heq] at h; exact h

/-! ## Section 3: Lemmas 7, 8, 9 and Theorem 10 -/

private theorem gammaRecovers_of_alg1Inv {n f : Nat} {hn : 4 <= n} {m : Nat} {mode : Alg1Mode}
    {cfg0 : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f cfg0) (t0 : Nat)
    (hm : m <= f) {u : Fin n} {d : Bool}
    (hinv : Alg1Inv n f hn mode (Fin.mk m (Nat.lt_succ_of_le hm)) u d (e.cfg t0))
    (hns : NoSameMSafe mode) :
    exists t m', t0 <= t /\ m < m' /\ GammaSafeLive n f hn m' (e.cfg t) := by
  let mf : Fin (f + 1) := Fin.mk m (Nat.lt_succ_of_le hm)
  cases alg1_reaches_safeLive e (alg1Rank n f hn mode mf (e.cfg t0)) t0 mode mf u d hinv
    (Nat.le_refl _) with | intro t hw =>
  cases hw with | intro m' hw => cases hw with | intro _ hw => cases hw with | intro _ hw =>
  exact Exists.intro t (Exists.intro m'.val (And.intro hw.1 (And.intro (hw.2.2.2 hns)
    (alg1Inv_safeLive_to_gammaSafe hw.2.1))))

/-- **Lemma 7 (`Gamma_m^b` -> `Gamma_{m'}^{safe}`):** starting from a look-boundary configuration
in `GammaB n f hn m`, a `FairFsyncCycleExec` eventually reaches `GammaSafeLive n f hn m'` with `m < m'`. -/
theorem lem7_gammaB_recovers {n f : Nat} {hn : 4 <= n} {m : Nat}
    {cfg0 : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f cfg0)
    (t0 : Nat) (hgb : GammaB n f hn m (e.cfg t0)) :
    exists t m', t0 <= t /\ m < m' /\ GammaSafeLive n f hn m' (e.cfg t) := by
  cases hgb with | intro hleg hg => cases hg with | intro hgm hg =>
  cases hg with | intro hm hg => cases hg with | intro rF hg =>
  cases hg with | intro hFc hg => cases hg with | intro hFl hg =>
  cases hg with | intro hsp hg =>
  have hb := alg1Inv_of_legit_base hleg hgm hm
  have hinv : Alg1Inv n f hn .gammaB (Fin.mk m (Nat.lt_succ_of_le hm)) ((e.cfg t0).pos rF) true (e.cfg t0) :=
    Alg1Inv.mk (fun r => ((e.steps t0).all_look r).1)
      hb.1 (fun r i h c => hsp r i h c) hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
      hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1 (Exists.intro rF (And.intro hFc (And.intro hFl rfl))) hg.1
  exact gammaRecovers_of_alg1Inv e t0 hm hinv trivial

/-- **Lemma 8 (`Gamma_m^f` -> `Gamma_{m'}^{safe}`):** starting from a look-boundary configuration
in `GammaF n f hn m`, a `FairFsyncCycleExec` eventually reaches `GammaSafeLive n f hn m'` with `m < m'`. -/
theorem lem8_gammaF_recovers {n f : Nat} {hn : 4 <= n} {m : Nat}
    {cfg0 : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f cfg0)
    (t0 : Nat) (hgf : GammaF n f hn m (e.cfg t0)) :
    exists t m', t0 <= t /\ m < m' /\ GammaSafeLive n f hn m' (e.cfg t) := by
  cases hgf with | intro hleg hg => cases hg with | intro hgm hg =>
  cases hg with | intro hm hg => cases hg with | intro rF hg => cases hg with | intro rB hg =>
  cases hg with | intro u hg => cases hg with | intro d hg =>
  cases hg with | intro hFc hg => cases hg with | intro hFcr hg => cases hg with | intro hFp hg =>
  cases hg with | intro hBc hg => cases hg with | intro hBl hg =>
  have hb := alg1Inv_of_legit_base hleg hgm hm
  have hinv : Alg1Inv n f hn .gammaF (Fin.mk m (Nat.lt_succ_of_le hm)) u d (e.cfg t0) :=
    Alg1Inv.mk (fun r => ((e.steps t0).all_look r).1)
      hb.1 hg.2 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
      hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1
      (Exists.intro rF (And.intro hFc (And.intro hFcr hFp))) (Exists.intro rB (And.intro hBc (And.intro hBl hg.1)))
  exact gammaRecovers_of_alg1Inv e t0 hm hinv trivial

/-- **Lemma 9 (`Gamma_m^{fb}` -> `Gamma_{m'}^{safe}`):** starting from a look-boundary configuration
in `GammaFB n f hn m`, a `FairFsyncCycleExec` eventually reaches `GammaSafeLive n f hn m'` with `m < m'`. -/
theorem lem9_gammaFB_recovers {n f : Nat} {hn : 4 <= n} {m : Nat}
    {cfg0 : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f cfg0)
    (t0 : Nat) (hgfb : GammaFB n f hn m (e.cfg t0)) :
    exists t m', t0 <= t /\ m < m' /\ GammaSafeLive n f hn m' (e.cfg t) := by
  cases hgfb with | intro hleg hg => cases hg with | intro hgm hg =>
  cases hg with | intro hm hg => cases hg with | intro rF hg => cases hg with | intro rB hg =>
  cases hg with | intro u hg => cases hg with | intro d hg =>
  cases hg with | intro hFc hg => cases hg with | intro hFcr hg => cases hg with | intro hFp hg =>
  cases hg with | intro hBc hg => cases hg with | intro hBcr hg =>
  have hb := alg1Inv_of_legit_base hleg hgm hm
  have hinv : Alg1Inv n f hn .gammaFB (Fin.mk m (Nat.lt_succ_of_le hm)) u d (e.cfg t0) :=
    Alg1Inv.mk (fun r => ((e.steps t0).all_look r).1)
      hb.1 hg.2 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
      hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1
      (Exists.intro rF (And.intro hFc (And.intro hFcr hFp))) (Exists.intro rB (And.intro hBc (And.intro hBcr hg.1)))
  exact gammaRecovers_of_alg1Inv e t0 hm hinv trivial

private theorem alg1_exec_inv {n f : Nat} {hn : 4 <= n} (w : Fin n) (d0 : Bool)
    (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f (alg1InitCfg n f hn w d0)) :
    forall t, exists mode m u d, Alg1Inv n f hn mode m u d (e.cfg t) := by
  intro t; induction t with
  | zero =>
    rw [e.init]; exact Exists.intro .safeLive (Exists.intro (Fin.mk 0 (Nat.zero_lt_succ f))
      (Exists.intro w (Exists.intro d0 (alg1_init_inv n f hn w d0))))
  | succ t ih =>
    cases ih with | intro mode hw => cases hw with | intro m hw =>
    cases hw with | intro u hw => cases hw with | intro d hinv =>
    cases alg1_step_preserves hinv (e.steps t) with | intro mode' hw =>
    cases hw with | intro m' hw => cases hw with | intro u' hw => cases hw with | intro d' hw =>
    exact Exists.intro mode' (Exists.intro m' (Exists.intro u' (Exists.intro d' hw.1)))

private theorem numCrashed_exec_le {T : Track} {Col : Type} [DecidableEq Col] {phi R f : Nat}
    {alg : Algo Col phi} {cfg0 : Config T Col phi R}
    (e : FairFsyncCycleExec T alg f cfg0) (a : Nat) :
    forall b, a <= b -> numCrashed (e.cfg a) <= numCrashed (e.cfg b) := by
  intro b hab
  have hplus : forall k, numCrashed (e.cfg a) <= numCrashed (e.cfg (a + k)) := by
    intro k; induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans ih (numCrashed_mono (e.steps (a + k)))
  rw [show b = a + (b - a) by omega]; exact hplus (b - a)

private theorem alg1_visit_from {n f : Nat} {hn : 4 <= n} (w : Fin n) (d0 : Bool)
    (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f (alg1InitCfg n f hn w d0))
    (v : Fin n) :
    forall (c t0 : Nat), f - numCrashed (e.cfg t0) <= c -> exists t r, t0 <= t /\ (e.cfg t).pos r = v := by
  intro c; induction c with
  | zero =>
    intro t0 hc
    cases alg1_exec_inv w d0 e t0 with | intro mode hw => cases hw with | intro m hw =>
    cases hw with | intro u hw => cases hw with | intro d hinv =>
    cases alg1_reaches_safeLive e (alg1Rank n f hn mode m (e.cfg t0)) t0 mode m u d hinv
      (Nat.le_refl _) with | intro t1 hw1 =>
    cases hw1 with | intro m1 hw1 => cases hw1 with | intro u1 hw1 => cases hw1 with | intro d1 hw1 =>
    cases ringReachable_all n (by omega) u1 (!d1) v 0 with | intro k hk =>
    have hrun : forall j, j <= k ->
        Alg1Inv n f hn .safeLive m1 (walk (ringTrack n (by omega)) u1 (!d1) j) d1 (e.cfg (t1 + j)) := by
      intro j hj; induction j with
      | zero => exact hw1.2.1
      | succ j ihj =>
        have hinvj := ihj (Nat.le_of_succ_le hj)
        have hm_j := numCrashed_mono (e.steps (t1 + j))
        have h1 := numCrashed_exec_le e t0 t1 hw1.1
        have h2 := numCrashed_exec_le e t1 (t1 + j) (Nat.le_add_right t1 j)
        have hb := (alg1_exec_inv w d0 e (t1 + j + 1)).choose_spec.choose_spec.choose_spec.choose_spec.crashed_bound
        cases alg1_step_preserves hinvj (e.steps (t1 + j)) with | intro _ hw =>
        cases hw with | intro _ hw => cases hw with | intro _ hw => cases hw with | intro _ hw =>
        cases hw.2.1 rfl (by omega) with | intro a b => cases b with | intro b c =>
        cases c with | intro c e1 =>
        rw [a, b, c, e1, <- walk_add] at hw; exact hw.1
    have hinvk := hrun k (Nat.le_refl _); rw [hk.2] at hinvk
    cases hinvk.f_spec with | intro rF hrF =>
    exact Exists.intro (t1 + k) (Exists.intro rF (And.intro (by omega) hrF.2.2))
  | succ c ih =>
    intro t0 hc
    cases alg1_exec_inv w d0 e t0 with | intro mode hw => cases hw with | intro m hw =>
    cases hw with | intro u hw => cases hw with | intro d hinv =>
    cases alg1_reaches_safeLive e (alg1Rank n f hn mode m (e.cfg t0)) t0 mode m u d hinv
      (Nat.le_refl _) with | intro t1 hw1 =>
    cases hw1 with | intro m1 hw1 => cases hw1 with | intro u1 hw1 => cases hw1 with | intro d1 hw1 =>
    cases ringReachable_all n (by omega) u1 (!d1) v 0 with | intro k hk =>
    have hsplit : forall j,
        (exists s, s < j /\ numCrashed (e.cfg (t1 + s)) < numCrashed (e.cfg (t1 + s + 1))) \/
        Alg1Inv n f hn .safeLive m1 (walk (ringTrack n (by omega)) u1 (!d1) j) d1 (e.cfg (t1 + j)) := by
      intro j; induction j with
      | zero => exact Or.inr hw1.2.1
      | succ j ihj =>
        cases ihj with
        | inl hs => cases hs with | intro s hs =>
          exact Or.inl (Exists.intro s (And.intro (Nat.lt_trans hs.1 (Nat.lt_succ_self j)) hs.2))
        | inr hinvj =>
          by_cases hnc : numCrashed (e.cfg (t1 + j + 1)) = numCrashed (e.cfg (t1 + j))
          . cases alg1_step_preserves hinvj (e.steps (t1 + j)) with | intro _ hw =>
            cases hw with | intro _ hw => cases hw with | intro _ hw => cases hw with | intro _ hw =>
            cases hw.2.1 rfl hnc with | intro a b => cases b with | intro b d2 =>
            cases d2 with | intro c e1 => rw [a, b, c, e1, <- walk_add] at hw; exact Or.inr hw.1
          . have hcm := numCrashed_mono (e.steps (t1 + j))
            exact Or.inl (Exists.intro j (And.intro (Nat.lt_succ_self j) (by omega)))
    cases hsplit k with
    | inl hs => cases hs with | intro s hs =>
      have hle_s := numCrashed_exec_le e t0 (t1 + s) (by omega)
      cases ih (t1 + s + 1) (by omega) with | intro t ht => cases ht with | intro r hr =>
      exact Exists.intro t (Exists.intro r (And.intro (by omega) hr.2))
    | inr hinvk =>
      rw [hk.2] at hinvk
      cases hinvk.f_spec with | intro rF hrF =>
      exact Exists.intro (t1 + k) (Exists.intro rF (And.intro (by omega) hrF.2.2))

/-- **Theorem 10 (Cycle Form):** Algorithm 1 achieves perpetual exploration on every ring of size
`4 <= n` under any full-cycle `FSYNC` execution from `alg1InitCfg` with at most `f` crashes. -/
theorem thm10_alg1_cycle_perpetual (n f : Nat) (hn : 4 <= n) (w : Fin n) (d0 : Bool)
    (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f (alg1InitCfg n f hn w d0)) :
    PerpetualExploration (fun t => (e.cfg t).pos) := fun v t0 => by
  cases alg1_visit_from w d0 e v (f - numCrashed (e.cfg t0)) t0 (Nat.le_refl _) with | intro t hw =>
  cases hw with | intro r hr => exact Exists.intro t (And.intro hr.1 (Exists.intro r hr.2))

/-- **Theorem 10 (`SolvesFrom`):** Algorithm 1 solves perpetual crash-tolerant ring exploration on
`n >= 4` nodes under `FSYNC` (`ExecModel.fsync`) with `f + 2` robots and `3 * f + 2` colors. -/
theorem thm10_alg1_solves (n f : Nat) (hn : 4 <= n) (w : Fin n) (d0 : Bool) :
    SolvesFrom (ringTrack n (by omega)) .fsync (alg1 f) f (alg1InitCfg n f hn w d0) :=
  And.intro (fun _ => rfl) (And.intro (fun _ => rfl) fun posAt hfair v t0 => by
    cases hfair with | intro e he =>
    cases thm10_alg1_cycle_perpetual n f hn w d0 (fairFsyncExec_to_cycle e) v t0 with | intro t ht =>
    cases ht.2 with | intro r hr => exact Exists.intro t (And.intro ht.1 (Exists.intro r (by rw [he t]; exact hr))))

end PNP.OoshitaKE25
