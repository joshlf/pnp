/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.OoshitaKE25MultiRobotBoundsTheorem

/-!
# Crash-Tolerant Ring Exploration: Inductive Line Lower Bounds and Ring Lifting

This module completes the inductive line lower bounds and ring-to-line impossibility lifts in
`SSYNC` and `ASYNC` for:
- Fukuhito Ooshita, Naoki Kitamura, Ryota Eguchi, Michiko Inoue, Hirotsugu Kakugawa, Sayaka Kamei,
  Masahiro Shibata, and Yuichi Sudo, *"Crash-Tolerant Perpetual Exploration with Myopic Luminous
  Robots on Rings"*, *OPODIS 2024*, LIPIcs Vol. 324, Art. 12, pp. 12:1-12:16
  (`doi:10.4230/LIPIcs.OPODIS.2024.12`).

## Main Contents

1. **Line Hole Containment, Wait Prefixes, and Crash-Budget Monotonicity (Section 1):**
   - `noHole_interval_bound`: any line configuration without a `D`-node hole around a reference
     robot fits inside `[pos r0 - (R - 1) * D, pos r0 + (R - 1) * D]`.
   - `waitSsyncCfg` and `fairCrashZeroOfWait`: delaying robot `0` forever without crashing yields
     a valid `1`-crash fair execution whenever no large hole opens.
   - `fairModelExec_mono_f` and `exactRobotLineBound_mono`: monotonicity in crash budget and
     node bound.
2. **Partitioned Lockstep Line Composition (Section 2):**
   - `lockstep_line_compose`: composes two independent line executions separated by a hole of size
     at least `MA + MB + phi` (`MA + MB + phi + 1` coordinate distance) into a single fair line
     execution in `SSYNC` or `ASYNC`.
3. **Constructive `Claim 15` and `Theorem 14` (Section 3):**
   - `clm15StepBound` and `clm15_line_step`: constructive uniform bound proving
     `ExactRobotLineBound m phi (k * x + l) k (clm15StepBound phi (k * x + l) M)` uniformly across
     both `l = 0` and `1 <= l < x` (`2 <= x`, `1 <= k`).
   - `thm14Bound`, `thm14_line_bound`, and `thm14_line_impossibility`: full inductive line
     impossibility theorem from a crash-free base bound (`f = 0`).
4. **Ring-to-Line Lifting and `Corollaries 16 & 17` (Section 4):**
   - `ring_impossibility_of_line_bound`: pigeonhole empty-arc extraction and wrap-free projection
     from `lineTrack` to `ringTrack n` for `n >= R * (2 * B + phi + 1)`.
   - `cor16_ssync_async_impossibility`: `< 2 * f + 2` robots cannot achieve perpetual exploration
     in `SSYNC` or `ASYNC` for any `phi >= 0` on sufficiently large rings.
   - `cor17_phi1_ssync_async_impossibility`: `< 3 * f + 3` robots cannot achieve perpetual
     exploration in `SSYNC` or `ASYNC` when `phi = 1` on sufficiently large rings.
-/

set_option autoImplicit false

namespace PNP.OoshitaKE25

/-! ## Section 1: Line Hole Containment, Wait Prefixes, and Monotonicity -/

private theorem noDup_allFin' (N : Nat) : NoDup (allFin N) := by
  have hlt : forall (j : Nat) (hj : j <= N) (x : Fin N),
      MemL x (allFinAux j N hj) -> x.val < j := by
    intro j; induction j with
    | zero => intro _ x hx; cases hx
    | succ j ih =>
      intro hj x hx; simp only [allFinAux] at hx
      cases List.mem_cons.mp hx with
      | inl heq => rw [heq]; exact Nat.lt_succ_self j
      | inr hxs => exact Nat.lt_trans (ih (Nat.le_of_succ_le hj) x hxs) (Nat.lt_succ_self j)
  have hnd : forall (m : Nat) (hm : m <= N), NoDup (allFinAux m N hm) := by
    intro m; induction m with
    | zero => intro _; exact NoDup.nil
    | succ m ih =>
      intro hm; refine NoDup.cons (fun hm' => ?_) (ih (Nat.le_of_succ_le hm))
      exact Nat.lt_irrefl m (hlt m (Nat.le_of_succ_le hm) (Fin.mk m hm) hm')
  exact hnd N (Nat.le_refl _)

private theorem noDup_filter {alpha : Type} (p : alpha -> Bool) :
    forall {xs : List alpha}, NoDup xs -> NoDup (xs.filter p) := by
  intro xs hnd; induction hnd with
  | nil => exact NoDup.nil
  | @cons x xs hnot _ ih =>
    simp only [List.filter]
    cases p x with
    | false => exact ih
    | true => exact NoDup.cons (fun hm => hnot (List.mem_filter.mp hm).1) ih

private theorem noDup_map_inj {alpha beta : Type} (xs : List alpha) (f : alpha -> beta)
    (hnd : NoDup xs) (hinj : forall x y, MemL x xs -> MemL y xs -> f x = f y -> x = y) :
    NoDup (xs.map f) := by
  induction hnd with
  | nil => exact NoDup.nil
  | @cons x xs hnot _ ih =>
    refine NoDup.cons ?_ (ih fun a b ha hb =>
      hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))
    intro hm; cases List.mem_map.mp hm with | intro y hy =>
    have heq := hinj y x (List.mem_cons_of_mem x hy.1) List.mem_cons_self hy.2
    rw [heq] at hy; exact hnot hy.1

private theorem noDup_length_lt_of_ssub {alpha : Type} [DecidableEq alpha]
    {xs ys : List alpha} {w : alpha}
    (hndX : NoDup xs) (hsub : forall z, MemL z xs -> MemL z ys)
    (hwY : MemL w ys) (hwNotX : Not (MemL w xs)) : xs.length + 1 <= ys.length := by
  have hndW : NoDup (w :: xs) := NoDup.cons hwNotX hndX
  have hsubW : forall z, MemL z (w :: xs) -> MemL z ys := fun z hz =>
    match List.mem_cons.mp hz with | Or.inl heq => (by rw [heq]; exact hwY) | Or.inr h => hsub z h
  exact noDup_length_le (w :: xs) ys hndW hsubW

private theorem hasHole_neg {D R : Nat} {pos : Fin R -> Int}
    (h : HasHole D R (fun r => - pos r)) : HasHole D R pos := by
  cases h with | intro cut' hc => cases hc.1 with | intro r1 hr1 => cases hc.2.1 with | intro r2 hr2 =>
  dsimp only at hr1 hr2
  refine Exists.intro (- cut' - (D : Int) - 1) (And.intro (Exists.intro r2 (by omega))
    (And.intro (Exists.intro r1 (by omega)) fun r => ?_))
  cases hc.2.2 r with | inl h1 => dsimp only at h1; right; omega | inr h2 => dsimp only at h2; left; omega

private theorem noHole_upper_bound {D R : Nat} {pos : Fin R -> Int}
    (hno : Not (HasHole D R pos)) (r0 : Fin R) :
    forall r : Fin R, pos r <= pos r0 + ((R - 1 : Nat) : Int) * (D : Int) := by
  let S : Nat -> List (Fin R) := fun k =>
    filterFinList R (fun r => decide (pos r <= pos r0 + (k : Int) * (D : Int)))
  have hS_mono : forall (k : Nat) (z : Fin R), MemL z (S k) -> MemL z (S (k + 1)) := fun k z hz => by
    have h := List.mem_filter.mp hz
    have hle := of_decide_eq_true h.2
    exact List.mem_filter.mpr (And.intro h.1 (decide_eq_true (by
      have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      have hD : (0 : Int) <= (D : Int) := Int.natCast_nonneg D
      rw [hk1, Int.add_mul, Int.one_mul]; omega)))
  have hS_step : forall k : Nat, Nat.min (k + 1) R <= (S k).length := by
    intro k; induction k with
    | zero =>
      have hr0 : MemL r0 (S 0) :=
        List.mem_filter.mpr (And.intro (mem_allFin r0) (decide_eq_true (by simp)))
      have aux : forall (alpha : Type) (w : alpha) (xs : List alpha), MemL w xs -> 1 <= xs.length := by
        intro _ w xs h; cases h with | head => exact Nat.le_add_left 1 _ | tail => exact Nat.le_add_left 1 _
      exact Nat.le_trans (Nat.min_le_left 1 R) (aux (Fin R) r0 (S 0) hr0)
    | succ k ih =>
      by_cases hfull : (S k).length = R
      . have hsub_le := noDup_length_le (S k) (S (k + 1))
          (noDup_filter _ (noDup_allFin' R)) (hS_mono k)
        exact Nat.le_trans (Nat.min_le_right (k + 2) R) (Nat.le_trans (Nat.le_of_eq hfull.symm) hsub_le)
      . have hle_R : (S k).length <= R := by
          have h := noDup_length_le (S k) (allFin R)
            (noDup_filter _ (noDup_allFin' R)) (fun z hz => (List.mem_filter.mp hz).1)
          rw [length_allFin R] at h; exact h
        have hex_out : exists r : Fin R, Not (MemL r (S k)) := by
          by_cases hex : exists r : Fin R, Not (MemL r (S k))
          . exact hex
          . exfalso
            have hall : forall r : Fin R, MemL r (S k) := fun r =>
              Classical.byContradiction fun hn => hex (Exists.intro r hn)
            have hle := noDup_length_le (allFin R) (S k) (noDup_allFin' R) (fun z _ => hall z)
            rw [length_allFin R] at hle; omega
        cases hex_out with | intro r_out h_out =>
        have hgt : pos r0 + (k : Int) * (D : Int) < pos r_out := by
          by_cases hle : pos r_out <= pos r0 + (k : Int) * (D : Int)
          . exact absurd (List.mem_filter.mpr (And.intro (mem_allFin r_out) (decide_eq_true hle))) h_out
          . omega
        by_cases hmid : exists r_mid : Fin R,
            pos r0 + (k : Int) * (D : Int) < pos r_mid /\
            pos r_mid <= pos r0 + ((k + 1 : Nat) : Int) * (D : Int)
        . cases hmid with | intro r_mid hrm =>
          have hmem : MemL r_mid (S (k + 1)) :=
            List.mem_filter.mpr (And.intro (mem_allFin r_mid) (decide_eq_true hrm.2))
          have hnmem : Not (MemL r_mid (S k)) := fun hm => by
            have hle := of_decide_eq_true (List.mem_filter.mp hm).2; omega
          have hstep_len := noDup_length_lt_of_ssub
            (noDup_filter _ (noDup_allFin' R)) (hS_mono k) hmem hnmem
          have hk1_lt : k + 1 < R := by
            by_cases hkr : R <= k + 1
            . have hmr : Nat.min (k + 1) R = R := Nat.min_eq_right hkr
              rw [hmr] at ih; omega
            . omega
          have hmin1 : Nat.min (k + 1) R = k + 1 := Nat.min_eq_left (by omega)
          have hmin2 : Nat.min (k + 2) R = k + 2 := Nat.min_eq_left (by omega)
          rw [hmin2]; rw [hmin1] at ih
          exact Nat.le_trans (Nat.succ_le_succ ih) hstep_len
        . exfalso; apply hno
          have hmul_nn : (0 : Int) <= (k : Int) * (D : Int) :=
            Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg D)
          refine Exists.intro (pos r0 + (k : Int) * (D : Int))
            (And.intro (Exists.intro r0 (by omega)) (And.intro ?_ ?_))
          . by_cases hbig : pos r0 + (k : Int) * (D : Int) + (D : Int) < pos r_out
            . exact Exists.intro r_out hbig
            . exfalso; apply hmid; refine Exists.intro r_out (And.intro hgt ?_)
              have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
              rw [hk1, Int.add_mul, Int.one_mul]; omega
          . intro r; by_cases hle : pos r <= pos r0 + (k : Int) * (D : Int)
            . left; exact hle
            . right; by_cases hle2 : pos r0 + (k : Int) * (D : Int) + (D : Int) < pos r
              . exact hle2
              . exfalso; apply hmid; refine Exists.intro r (And.intro (by omega) ?_)
                have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
                rw [hk1, Int.add_mul, Int.one_mul]; omega
  have hR_pos : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le r0.val) r0.isLt
  have hfull_fin : R <= (S (R - 1)).length := by
    have h1 := hS_step (R - 1)
    rw [show R - 1 + 1 = R by omega] at h1
    exact Nat.le_trans (Nat.le_min.mpr (And.intro (Nat.le_refl R) (Nat.le_refl R))) h1
  intro r
  by_cases hm : MemL r (S (R - 1))
  . exact of_decide_eq_true (List.mem_filter.mp hm).2
  . exfalso
    have hnd := noDup_filter (fun z : Fin R => decide (pos z <= pos r0 + ((R - 1 : Nat) : Int) * (D : Int)))
      (noDup_allFin' R)
    have hlt := noDup_length_lt_of_ssub hnd (fun z hz => (List.mem_filter.mp hz).1) (mem_allFin r) hm
    dsimp only [S, filterFinList] at hfull_fin
    rw [length_allFin] at hlt; omega

private theorem noHole_interval_bound {D R : Nat} {pos : Fin R -> Int}
    (hno : Not (HasHole D R pos)) (r0 : Fin R) :
    forall r : Fin R,
      pos r0 - ((R - 1 : Nat) : Int) * (D : Int) <= pos r /\
      pos r <= pos r0 + ((R - 1 : Nat) : Int) * (D : Int) := by
  have hup := noHole_upper_bound hno r0
  have hnoNeg : Not (HasHole D R (fun r => - pos r)) := fun h => hno (hasHole_neg h)
  have hlo := noHole_upper_bound hnoNeg r0
  intro r; have hlor := hlo r; exact And.intro (by omega) (hup r)

private def waitSsyncCfgAux {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look) :
    Nat -> { cfg : Config lineTrack Col phi R //
      (forall r, cfg.crashed r = false) /\ (forall r, cfg.phase r = .look) }
  | 0 => Subtype.mk cfg0 (And.intro hnc hph)
  | t + 1 =>
    let cur := waitSsyncCfgAux hR alg cfg0 hnc hph t
    let res := buildSyncStep alg 0 cur.1 (fun _ => false) (fun r => decide (r.val != 0))
      (fun _ => true) cur.2.2 (fun r hr => by rw [cur.2.1 r] at hr; cases hr)
      (by rw [numCrashedAux_zero _ (fun _ => rfl)]; exact Nat.le_refl 0)
      (fun _ => Exists.intro (Fin.mk 1 (by omega)) (And.intro rfl (by simp)))
    Subtype.mk res.1 (And.intro (fun r => by rw [res.2.2.1]) res.2.2.2)

private def waitSsyncCfg {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look)
    (t : Nat) : Config lineTrack Col phi R :=
  (waitSsyncCfgAux hR alg cfg0 hnc hph t).1

private theorem waitSsyncCfg_step {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look)
    (t : Nat) :
    SsyncStep lineTrack alg 0 (fun r => decide (r.val != 0))
      (waitSsyncCfg hR alg cfg0 hnc hph t) (waitSsyncCfg hR alg cfg0 hnc hph (t + 1)) := by
  dsimp only [waitSsyncCfg, waitSsyncCfgAux]
  exact (buildSyncStep alg 0 (waitSsyncCfgAux hR alg cfg0 hnc hph t).1 _ _ _ _ _ _ _).2.1

private theorem waitSsyncCfg_nc {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look)
    (t : Nat) (r : Fin R) : (waitSsyncCfg hR alg cfg0 hnc hph t).crashed r = false :=
  (waitSsyncCfgAux hR alg cfg0 hnc hph t).2.1 r

private theorem waitSsyncCfg_ph {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look)
    (t : Nat) (r : Fin R) : (waitSsyncCfg hR alg cfg0 hnc hph t).phase r = .look :=
  (waitSsyncCfgAux hR alg cfg0 hnc hph t).2.2 r

private theorem waitSsyncCfg_pos_zero {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look)
    (t : Nat) : (waitSsyncCfg hR alg cfg0 hnc hph t).pos (Fin.mk 0 (by omega)) =
      cfg0.pos (Fin.mk 0 (by omega)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hw := (waitSsyncCfg_step hR alg cfg0 hnc hph t).step_rule (Fin.mk 0 (by omega))
    have hskip : (waitSsyncCfg hR alg cfg0 hnc hph (t + 1)).crashed (Fin.mk 0 (by omega)) = true \/
        decide ((Fin.mk 0 (by omega) : Fin R).val != 0) = false := Or.inr (by simp)
    rw [ite_eq_left hskip] at hw
    exact hw.1.trans ih

private theorem fairCrashZeroOfWait {Col : Type} [DecidableEq Col] {phi R k : Nat}
    (hR : 2 <= R) (hk : 1 <= k) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look) :
    exists e : FairSsyncExec lineTrack alg k cfg0,
      forall t, (e.cfg t).pos = (waitSsyncCfg hR alg cfg0 hnc hph t).pos := by
  let cr1 : Fin R -> Bool := fun r => decide (r.val = 0)
  have hcr1_bd : numCrashedAux cr1 R (Nat.le_refl R) <= k := by
    have aux : forall m (hm : m <= R), numCrashedAux cr1 m hm <= 1 := by
      intro m; induction m with
      | zero => intro _; exact Nat.zero_le 1
      | succ m ih =>
        intro hm; simp only [numCrashedAux]
        by_cases h0 : m = 0
        . subst h0; simp only [numCrashedAux]
          rw [ite_eq_left (by simp [cr1] : cr1 (Fin.mk 0 hm) = true)]
          exact Nat.le_refl 1
        . have hnf : Not (cr1 (Fin.mk m hm) = true) := fun h => by simp [cr1] at h; exact h0 h
          rw [ite_eq_right hnf]; exact ih (Nat.le_of_succ_le hm)
    exact Nat.le_trans (aux R (Nat.le_refl R)) hk
  let cfgs : Nat -> Config lineTrack Col phi R := fun t =>
    let w := waitSsyncCfg hR alg cfg0 hnc hph t
    { pos := w.pos, col := w.col, crashed := if t = 0 then cfg0.crashed else cr1,
      phase := w.phase, snapDir := w.snapDir, snapView := w.snapView,
      nextCol := w.nextCol, nextMove := w.nextMove }
  refine Exists.intro (FairSsyncExec.mk cfgs (fun _ r => decide (r.val != 0)) ?_ ?_ ?_) (fun _ => rfl)
  . dsimp only [cfgs, waitSsyncCfg, waitSsyncCfgAux]; rw [ite_eq_left (rfl : (0 : Nat) = 0)]
  . intro t
    have hw := waitSsyncCfg_step hR alg cfg0 hnc hph t
    refine SsyncStep.mk (fun r => hw.all_look r) ?_ ?_ ?_ ?_
    . intro r hr; cases t
      . dsimp only [cfgs] at hr; rw [ite_eq_left (rfl : (0 : Nat) = 0)] at hr; rw [hnc r] at hr; cases hr
      . dsimp only [cfgs] at hr |-; rw [ite_eq_right (Nat.succ_ne_zero _)] at hr |-; exact hr
    . change numCrashedAux (if t + 1 = 0 then cfg0.crashed else cr1) R (Nat.le_refl R) <= k
      rw [ite_eq_right (Nat.succ_ne_zero t)]; exact hcr1_bd
    . intro _; refine Exists.intro (Fin.mk 1 (by omega)) (And.intro ?_ (by simp))
      dsimp only [cfgs]; rw [ite_eq_right (Nat.succ_ne_zero t)]
      dsimp only [cr1]; exact decide_eq_false (by omega)
    . intro r
      have hr := hw.step_rule r
      by_cases hr0 : r.val = 0
      . have hskip1 : (cfgs (t + 1)).crashed r = true \/ decide (r.val != 0) = false :=
          Or.inr (by simp [hr0])
        have hskip0 : (waitSsyncCfg hR alg cfg0 hnc hph (t + 1)).crashed r = true \/
            decide (r.val != 0) = false := Or.inr (by simp [hr0])
        rw [ite_eq_left hskip1]; rw [ite_eq_left hskip0] at hr; exact hr
      . have hkeep1 : Not ((cfgs (t + 1)).crashed r = true \/ decide (r.val != 0) = false) := fun hor =>
          match hor with
          | Or.inl hc => by
            dsimp only [cfgs] at hc; rw [ite_eq_right (Nat.succ_ne_zero t)] at hc; simp [cr1, hr0] at hc
          | Or.inr ha => by simp [hr0] at ha
        have hkeep0 : Not ((waitSsyncCfg hR alg cfg0 hnc hph (t + 1)).crashed r = true \/
            decide (r.val != 0) = false) := fun hor =>
          match hor with
          | Or.inl hc => by rw [waitSsyncCfg_nc] at hc; cases hc
          | Or.inr ha => by simp [hr0] at ha
        rw [ite_eq_right hkeep1]; rw [ite_eq_right hkeep0] at hr; exact hr
  . intro r t0; refine Exists.intro t0 (And.intro (Nat.le_refl t0) ?_)
    by_cases hr0 : r.val = 0
    . right; dsimp only [cfgs]; rw [ite_eq_right (Nat.succ_ne_zero t0)]; simp [cr1, hr0]
    . left; simp [hr0]

private theorem ssyncStep_mono_f {T : Track} {Col : Type} [DecidableEq Col] {phi R f1 f2 : Nat}
    {alg : Algo Col phi} {act : Fin R -> Bool} {c c' : Config T Col phi R}
    (hle : f1 <= f2) (h : SsyncStep T alg f1 act c c') : SsyncStep T alg f2 act c c' :=
  SsyncStep.mk h.all_look h.crashed_mono (Nat.le_trans h.crashed_bound hle) h.act_nonempty h.step_rule

private theorem asyncStep_mono_f {T : Track} {Col : Type} [DecidableEq Col] {phi R f1 f2 : Nat}
    {alg : Algo Col phi} {act : Fin R -> Bool} {c c' : Config T Col phi R}
    (hle : f1 <= f2) (h : AsyncStep T alg f1 act c c') : AsyncStep T alg f2 act c c' :=
  AsyncStep.mk h.crashed_mono (Nat.le_trans h.crashed_bound hle) h.act_nonempty h.step_rule

private theorem fairModelExec_mono_f {T : Track} {Col : Type} [DecidableEq Col] {phi R f1 f2 : Nat}
    {m : ExecModel} {alg : Algo Col phi} {cfg0 : Config T Col phi R} {posAt : Nat -> Fin R -> T.Pos}
    (hle : f1 <= f2) (h : FairModelExec T m alg f1 cfg0 posAt) :
    FairModelExec T m alg f2 cfg0 posAt := by
  cases m with
  | fsync =>
    cases h with | intro e he =>
    exact Exists.intro (FairFsyncExec.mk e.cfg e.init fun t => ssyncStep_mono_f hle (e.steps t)) he
  | ssync =>
    cases h with | intro e he =>
    exact Exists.intro (FairSsyncExec.mk e.cfg e.act e.init (fun t => ssyncStep_mono_f hle (e.steps t)) e.fair) he
  | async =>
    cases h with | intro e he =>
    exact Exists.intro (FairAsyncExec.mk e.cfg e.act e.init (fun t => asyncStep_mono_f hle (e.steps t)) e.fair) he

private theorem exactRobotLineBound_mono {m : ExecModel} {phi R f1 f2 B1 B2 : Nat}
    (hf : f1 <= f2) (hB : B1 <= B2) (h : ExactRobotLineBound m phi R f1 B1) :
    ExactRobotLineBound m phi R f2 B2 := by
  intro Col _ alg cfg0 hnc hph
  cases h alg cfg0 hnc hph with | intro posAt hp =>
  exact Exists.intro posAt (And.intro (fairModelExec_mono_f hf hp.1) (boundedVisitedLine_mono hp.2 hB))

private theorem line_interval_nodes_len (x0 : Int) (span : Nat) :
    ((allFin (2 * span + 1)).map (fun i => x0 - (span : Int) + (i.val : Int))).length = 2 * span + 1 := by
  rw [List.length_map, length_allFin]

private theorem mem_line_interval_nodes {x0 z : Int} {span : Nat}
    (hlo : x0 - (span : Int) <= z) (hhi : z <= x0 + (span : Int)) :
    MemL z ((allFin (2 * span + 1)).map (fun i => x0 - (span : Int) + (i.val : Int))) := by
  let idx : Nat := Int.toNat (z - (x0 - (span : Int)))
  have hlt : idx < 2 * span + 1 := by dsimp only [idx]; omega
  refine List.mem_map.mpr (Exists.intro (Fin.mk idx hlt) (And.intro (mem_allFin _) ?_))
  dsimp only [idx]; omega

/-! ## Section 2: Partitioned Lockstep Composition on the Infinite Line -/

private def negPred {R : Nat} (p : Fin R -> Bool) (r : Fin R) : Bool := !(p r)

private def listIndexNat {alpha : Type} [DecidableEq alpha] (xs : List alpha) (r : alpha) : Nat :=
  match xs with | [] => 0 | x :: xs => if x = r then 0 else listIndexNat xs r + 1

private theorem listIndexNat_lt {alpha : Type} [DecidableEq alpha] :
    forall {xs : List alpha} {r : alpha}, MemL r xs -> listIndexNat xs r < xs.length
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, r, h => by
    simp only [listIndexNat, List.length_cons]
    by_cases hxr : x = r
    . rw [ite_eq_left hxr]; exact Nat.zero_lt_succ _
    . rw [ite_eq_right hxr]
      have ht : MemL r xs := match List.mem_cons.mp h with
        | Or.inl heq => absurd heq.symm hxr | Or.inr hm => hm
      exact Nat.succ_lt_succ (listIndexNat_lt ht)

private theorem list_getElem_congr {alpha : Type} {xs : List alpha} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (heq : i = j) : xs[i]'hi = xs[j]'hj := by
  subst heq; rfl

private theorem list_getElem_indexNat {alpha : Type} [DecidableEq alpha] :
    forall (xs : List alpha) (r : alpha) (h : MemL r xs),
      xs[listIndexNat xs r]'(listIndexNat_lt h) = r
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, r, h => by
    by_cases hxr : x = r
    . have h0 : listIndexNat (x :: xs) r = 0 := by simp only [listIndexNat]; rw [ite_eq_left hxr]
      rw [list_getElem_congr (listIndexNat_lt h) (Nat.zero_lt_succ xs.length) h0]; exact hxr
    . have ht : MemL r xs := match List.mem_cons.mp h with
        | Or.inl heq => absurd heq.symm hxr | Or.inr hm => hm
      have hlt := listIndexNat_lt ht
      have hs : listIndexNat (x :: xs) r = listIndexNat xs r + 1 := by
        simp only [listIndexNat]; rw [ite_eq_right hxr]
      rw [list_getElem_congr (listIndexNat_lt h) (Nat.succ_lt_succ hlt) hs, List.getElem_cons_succ]
      exact list_getElem_indexNat xs r ht

private theorem list_indexNat_getElem {alpha : Type} [DecidableEq alpha] :
    forall (xs : List alpha), NoDup xs -> forall (i : Nat) (hi : i < xs.length),
      listIndexNat xs (xs[i]'hi) = i
  | [], _, i, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, hnd, i, hi => by
    cases hnd with | @cons _ _ hnot hnd_xs =>
    cases i with
    | zero => simp only [List.getElem_cons_zero, listIndexNat, ite_true]
    | succ k =>
      have hk : k < xs.length := by simp only [List.length_cons] at hi; omega
      have hne : Not (x = xs[k]'hk) := fun heq => hnot (by rw [heq]; exact List.getElem_mem hk)
      simp only [List.getElem_cons_succ, listIndexNat]
      rw [ite_eq_right hne, list_indexNat_getElem xs hnd_xs k hk]

private theorem noDup_getElem_inj {alpha : Type} {xs : List alpha} (hnd : NoDup xs)
    {i j : Fin xs.length} (heq : xs[i.val] = xs[j.val]) : i = j := by
  induction hnd with
  | nil => exact absurd i.isLt (Nat.not_lt_zero _)
  | @cons x xs hnot _ ih =>
    cases hi : i.val with
    | zero =>
      cases hj : j.val with
      | zero => exact Fin.ext (by omega)
      | succ b =>
        exfalso; apply hnot
        have hb : b < xs.length := by have h := j.isLt; simp only [List.length_cons] at h; omega
        have h1 : (x :: xs)[i.val] = x := by simp [hi]
        have h2 : (x :: xs)[j.val] = xs[b] := by simp [hj]
        rw [h1, h2] at heq; rw [heq]; exact List.getElem_mem hb
    | succ a =>
      cases hj : j.val with
      | zero =>
        exfalso; apply hnot
        have ha : a < xs.length := by have h := i.isLt; simp only [List.length_cons] at h; omega
        have h1 : (x :: xs)[i.val] = xs[a] := by simp [hi]
        have h2 : (x :: xs)[j.val] = x := by simp [hj]
        rw [h1, h2] at heq; rw [<- heq]; exact List.getElem_mem ha
      | succ b =>
        have ha : a < xs.length := by have h := i.isLt; simp only [List.length_cons] at h; omega
        have hb : b < xs.length := by have h := j.isLt; simp only [List.length_cons] at h; omega
        have h1 : (x :: xs)[i.val] = xs[a] := by simp [hi]
        have h2 : (x :: xs)[j.val] = xs[b] := by simp [hj]
        have heq' : xs[a] = xs[b] := by rw [<- h1, <- h2]; exact heq
        have hsub := congrArg Fin.val (ih (i := Fin.mk a ha) (j := Fin.mk b hb) heq')
        exact Fin.ext (by rw [hi, hj]; dsimp only at hsub; omega)

private theorem countFin_filter_sub_eq {R nX : Nat} (q : Fin R -> Bool)
    (toX : Fin nX -> Fin R) (hinj : forall a b, toX a = toX b -> a = b)
    (pX : Fin nX -> Bool) (hpX : forall i, pX i = q (toX i))
    (hcover : forall r : Fin R, q r = true -> exists i : Fin nX, toX i = r) :
    countFin R q = countFin nX pX := by
  let lhs := filterFinList R q; let rhs := filterFinList nX pX
  have hndL : NoDup lhs := noDup_filter _ (noDup_allFin' R)
  have hndR : NoDup (rhs.map toX) :=
    noDup_map_inj rhs toX (noDup_filter _ (noDup_allFin' nX)) (fun _ _ _ _ => hinj _ _)
  have hle1 : lhs.length <= (rhs.map toX).length := by
    refine noDup_length_le lhs _ hndL (fun r hr => ?_)
    have hqr := (List.mem_filter.mp hr).2
    cases hcover r hqr with | intro i hi =>
    refine List.mem_map.mpr (Exists.intro i (And.intro ?_ hi))
    exact List.mem_filter.mpr (And.intro (mem_allFin i) (by rw [hpX, hi]; exact hqr))
  have hle2 : (rhs.map toX).length <= lhs.length := by
    refine noDup_length_le _ lhs hndR (fun r hr => ?_)
    cases List.mem_map.mp hr with | intro i hi =>
    have hpi := (List.mem_filter.mp hi.1).2
    rw [hpX] at hpi; rw [<- hi.2]
    exact List.mem_filter.mpr (And.intro (mem_allFin _) hpi)
  rw [length_filterFinList, List.length_map, length_filterFinList] at hle1 hle2; omega

private theorem countAtAux_sub_eq {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    {R nX : Nat} (toX : Fin nX -> Fin R) (hinj : forall i1 i2, toX i1 = toX i2 -> i1 = i2)
    (pos : Fin R -> Pos) (col : Fin R -> Col) (q : Pos) (c : Col)
    (hcover : forall r : Fin R, pos r = q -> col r = c -> exists i : Fin nX, toX i = r) :
    countAt R pos col q c =
      countAt nX (fun i => pos (toX i)) (fun i => col (toX i)) q c := by
  have aux : forall {M : Nat} (pos' : Fin M -> Pos) (col' : Fin M -> Col) (k : Nat) (hk : k <= M),
      countAtAux M pos' col' q c k hk =
        countFinAux (fun r => decide (pos' r = q /\ col' r = c)) k hk := by
    intro M pos' col' k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; simp only [countAtAux, countFinAux]
      by_cases hp : pos' (Fin.mk k hk) = q /\ col' (Fin.mk k hk) = c
      . rw [ite_eq_left hp, ite_eq_left (decide_eq_true hp), ih (Nat.le_of_succ_le hk)]
      . rw [ite_eq_right hp, ite_eq_right (by rw [decide_eq_false hp]; decide), ih (Nat.le_of_succ_le hk)]
  change countAtAux R pos col q c R (Nat.le_refl R) =
    countAtAux nX (fun i => pos (toX i)) (fun i => col (toX i)) q c nX (Nat.le_refl nX)
  rw [aux, aux]
  exact countFin_filter_sub_eq _ toX hinj _ (fun _ => rfl) fun r hr =>
    let hp := of_decide_eq_true hr; hcover r hp.1 hp.2

private theorem length_filterFinList_add_neg (R : Nat) (p : Fin R -> Bool) :
    (filterFinList R p).length + (filterFinList R (negPred p)).length = R := by
  rw [length_filterFinList, length_filterFinList]; exact countFin_add_not R p

private theorem numCrashed_partition {T : Track} {Col : Type} {phi R : Nat}
    (inA : Fin R -> Bool) (cfg : Config T Col phi R)
    (cfgA : Config T Col phi (filterFinList R inA).length)
    (cfgB : Config T Col phi (filterFinList R (negPred inA)).length)
    (hcrA : forall i : Fin (filterFinList R inA).length,
      cfg.crashed ((filterFinList R inA)[i.val]'i.isLt) = cfgA.crashed i)
    (hcrB : forall j : Fin (filterFinList R (negPred inA)).length,
      cfg.crashed ((filterFinList R (negPred inA))[j.val]'j.isLt) = cfgB.crashed j) :
    numCrashed cfg = numCrashed cfgA + numCrashed cfgB := by
  let lA := filterFinList R inA; let lB := filterFinList R (negPred inA)
  have hndA : NoDup lA := noDup_filter _ (noDup_allFin' R)
  have hndB : NoDup lB := noDup_filter _ (noDup_allFin' R)
  have hA : countFin R (fun r => cfg.crashed r && inA r) = countFin lA.length cfgA.crashed := by
    refine countFin_filter_sub_eq _ (fun i : Fin lA.length => lA[i.val]'i.isLt)
      (fun _ _ => noDup_getElem_inj hndA) cfgA.crashed (fun i => by
        rw [<- hcrA i]; have ha := (List.mem_filter.mp (List.getElem_mem i.isLt)).2
        dsimp only [lA] at ha |-; rw [ha, Bool.and_true]) (fun r hr => ?_)
    have ha : inA r = true := (Bool.and_eq_true _ _ |>.mp hr).2
    have hm : MemL r lA := List.mem_filter.mpr (And.intro (mem_allFin r) ha)
    exact Exists.intro (Fin.mk (listIndexNat lA r) (listIndexNat_lt hm)) (list_getElem_indexNat lA r hm)
  have hB : countFin R (fun r => cfg.crashed r && !inA r) = countFin lB.length cfgB.crashed := by
    refine countFin_filter_sub_eq _ (fun j : Fin lB.length => lB[j.val]'j.isLt)
      (fun _ _ => noDup_getElem_inj hndB) cfgB.crashed (fun j => by
        rw [<- hcrB j]; have hb := (List.mem_filter.mp (List.getElem_mem j.isLt)).2
        change negPred inA (lB[j.val]'j.isLt) = true at hb
        dsimp only [negPred] at hb; dsimp only [lB]; rw [hb, Bool.and_true]) (fun r hr => ?_)
    have hb : negPred inA r = true := (Bool.and_eq_true _ _ |>.mp hr).2
    have hm : MemL r lB := List.mem_filter.mpr (And.intro (mem_allFin r) hb)
    exact Exists.intro (Fin.mk (listIndexNat lB r) (listIndexNat_lt hm)) (list_getElem_indexNat lB r hm)
  dsimp only [numCrashed]
  rw [<- countFin_eq_numCrashedAux cfg.crashed R (Nat.le_refl R),
    <- countFin_eq_numCrashedAux cfgA.crashed lA.length (Nat.le_refl _),
    <- countFin_eq_numCrashedAux cfgB.crashed lB.length (Nat.le_refl _)]
  change countFin R cfg.crashed = countFin lA.length cfgA.crashed + countFin lB.length cfgB.crashed
  rw [countFin_split cfg.crashed inA, hA, hB]

private theorem line_walk_dist_le (p : Int) (d : Bool) (k : Nat) :
    lineDist p (walk lineTrack p d k) = k := by
  cases d <;> simp only [lineDist]
  . rw [lineWalk_false]; omega
  . rw [lineWalk_true]; omega

private theorem lineDist_symm (a b : Int) : lineDist a b = lineDist b a := by
  dsimp only [lineDist]; rw [show a - b = -(b - a) by omega, Int.natAbs_neg]

private theorem lineDist_tri (a b c : Int) : lineDist a c <= lineDist a b + lineDist b c := by
  dsimp only [lineDist]; rw [show a - c = (a - b) + (b - c) by omega]; exact Int.natAbs_add_le _ _

private theorem viewAt_sub_eq {Col : Type} [DecidableEq Col] {phi R nX : Nat}
    (toX : Fin nX -> Fin R) (hinj : forall a b, toX a = toX b -> a = b)
    (pos : Fin R -> Int) (col : Fin R -> Col) (i : Fin nX) (d : Bool)
    (hcov : forall q : Int, lineDist (pos (toX i)) q <= phi ->
      forall r, pos r = q -> exists a : Fin nX, toX a = r) :
    viewAt lineTrack phi R pos col (toX i) d =
      viewAt lineTrack phi nX (fun a => pos (toX a)) (fun a => col (toX a)) i d := by
  dsimp only [viewAt]
  have hh : countAt R pos col (pos (toX i)) =
      countAt nX (fun a => pos (toX a)) (fun a => col (toX a)) (pos (toX i)) :=
    funext fun c => countAtAux_sub_eq toX hinj pos col _ c
      (fun r hpr _ => hcov (pos (toX i)) (by dsimp only [lineDist]; omega) r hpr)
  have hl : (fun (k : Fin phi) => countAt R pos col (walk lineTrack (pos (toX i)) (!d) (k.val + 1))) =
      fun (k : Fin phi) => countAt nX (fun a => pos (toX a)) (fun a => col (toX a))
        (walk lineTrack (pos (toX i)) (!d) (k.val + 1)) :=
    funext fun k => funext fun c => countAtAux_sub_eq toX hinj pos col _ c
      (fun r hpr _ => hcov (walk lineTrack (pos (toX i)) (!d) (k.val + 1))
        (by rw [line_walk_dist_le]; exact k.isLt) r hpr)
  have hr : (fun (k : Fin phi) => countAt R pos col (walk lineTrack (pos (toX i)) d (k.val + 1))) =
      fun (k : Fin phi) => countAt nX (fun a => pos (toX a)) (fun a => col (toX a))
        (walk lineTrack (pos (toX i)) d (k.val + 1)) :=
    funext fun k => funext fun c => countAtAux_sub_eq toX hinj pos col _ c
      (fun r hpr _ => hcov (walk lineTrack (pos (toX i)) d (k.val + 1))
        (by rw [line_walk_dist_le]; exact k.isLt) r hpr)
  rw [hh, hl, hr]

private theorem viewAt_line_half {Col : Type} [DecidableEq Col] {phi R : Nat}
    (p q : Fin R -> Bool) (hpq : forall r, p r = true \/ q r = true)
    (pos : Fin R -> Int) (col : Fin R -> Col)
    (hsep : forall (i : Fin (filterFinList R p).length) (j : Fin (filterFinList R q).length),
      phi + 1 <= lineDist (pos ((filterFinList R p)[i.val]'i.isLt))
        (pos ((filterFinList R q)[j.val]'j.isLt)))
    (i : Fin (filterFinList R p).length) (d : Bool) :
    viewAt lineTrack phi R pos col ((filterFinList R p)[i.val]'i.isLt) d =
    viewAt lineTrack phi (filterFinList R p).length
      (fun a => pos ((filterFinList R p)[a.val]'a.isLt))
      (fun a => col ((filterFinList R p)[a.val]'a.isLt)) i d := by
  let lP := filterFinList R p; let lQ := filterFinList R q
  have hndP := noDup_filter p (noDup_allFin' R)
  refine viewAt_sub_eq (fun a : Fin lP.length => lP[a.val]'a.isLt) (fun _ _ => noDup_getElem_inj hndP)
    pos col i d (fun z hzd r hpr => ?_)
  by_cases hp : p r = true
  . have hm : MemL r lP := List.mem_filter.mpr (And.intro (mem_allFin r) hp)
    exact Exists.intro (Fin.mk (listIndexNat lP r) (listIndexNat_lt hm)) (list_getElem_indexNat lP r hm)
  . exfalso
    have hq : q r = true := match hpq r with | Or.inl h => absurd h hp | Or.inr h => h
    have hm : MemL r lQ := List.mem_filter.mpr (And.intro (mem_allFin r) hq)
    let j : Fin lQ.length := Fin.mk (listIndexNat lQ r) (listIndexNat_lt hm)
    have hs := hsep i j; dsimp only [j, lQ, lP] at hs hzd |-
    rw [list_getElem_indexNat (filterFinList R q) r hm, hpr] at hs; omega

private def combSide {R : Nat} (inA : Fin R -> Bool) (r : Fin R) :
    Sum (Fin (filterFinList R inA).length) (Fin (filterFinList R (negPred inA)).length) :=
  if ha : inA r = true then
    let lA := filterFinList R inA
    Sum.inl (Fin.mk (listIndexNat lA r) (listIndexNat_lt (List.mem_filter.mpr (And.intro (mem_allFin r) ha))))
  else
    let lB := filterFinList R (negPred inA)
    have hb : negPred inA r = true := by dsimp only [negPred]; cases h : inA r; rfl; exact absurd h ha
    Sum.inr (Fin.mk (listIndexNat lB r) (listIndexNat_lt (List.mem_filter.mpr (And.intro (mem_allFin r) hb))))

private theorem combSide_toA {R : Nat} (inA : Fin R -> Bool) (i : Fin (filterFinList R inA).length) :
    combSide inA ((filterFinList R inA)[i.val]'i.isLt) = Sum.inl i := by
  let lA := filterFinList R inA
  have ha : inA (lA[i.val]'i.isLt) = true := (List.mem_filter.mp (List.getElem_mem i.isLt)).2
  dsimp only [combSide]; rw [dite_eq_left ha]
  exact congrArg Sum.inl (Fin.ext (list_indexNat_getElem lA (noDup_filter _ (noDup_allFin' R)) i.val i.isLt))

private theorem combSide_toB {R : Nat} (inA : Fin R -> Bool)
    (j : Fin (filterFinList R (negPred inA)).length) :
    combSide inA ((filterFinList R (negPred inA))[j.val]'j.isLt) = Sum.inr j := by
  let lB := filterFinList R (negPred inA)
  have hb : negPred inA (lB[j.val]'j.isLt) = true := (List.mem_filter.mp (List.getElem_mem j.isLt)).2
  have hna : Not (inA (lB[j.val]'j.isLt) = true) := fun ha => by
    dsimp only [negPred] at hb; rw [ha] at hb; cases hb
  dsimp only [combSide]; rw [dite_eq_right hna]
  exact congrArg Sum.inr (Fin.ext (list_indexNat_getElem lB (noDup_filter _ (noDup_allFin' R)) j.val j.isLt))

private theorem combSide_split {R : Nat} (inA : Fin R -> Bool) (r : Fin R) :
    (exists i : Fin (filterFinList R inA).length,
      combSide inA r = Sum.inl i /\ r = (filterFinList R inA)[i.val]'i.isLt) \/
    (exists j : Fin (filterFinList R (negPred inA)).length,
      combSide inA r = Sum.inr j /\ r = (filterFinList R (negPred inA))[j.val]'j.isLt) := by
  dsimp only [combSide]
  by_cases ha : inA r = true
  . have hm : MemL r (filterFinList R inA) := List.mem_filter.mpr (And.intro (mem_allFin r) ha)
    exact Or.inl (Exists.intro (Fin.mk (listIndexNat _ r) (listIndexNat_lt hm))
      (And.intro (dite_eq_left ha) (list_getElem_indexNat _ r hm).symm))
  . have hb : negPred inA r = true := by dsimp only [negPred]; cases h : inA r; rfl; exact absurd h ha
    have hm : MemL r (filterFinList R (negPred inA)) := List.mem_filter.mpr (And.intro (mem_allFin r) hb)
    exact Or.inr (Exists.intro (Fin.mk (listIndexNat _ r) (listIndexNat_lt hm))
      (And.intro (dite_eq_right ha) (list_getElem_indexNat _ r hm).symm))

private def combCfg {Col : Type} {phi R : Nat} (inA : Fin R -> Bool)
    (cfgA : Config lineTrack Col phi (filterFinList R inA).length)
    (cfgB : Config lineTrack Col phi (filterFinList R (negPred inA)).length) :
    Config lineTrack Col phi R :=
  { pos := fun r => match combSide inA r with | Sum.inl i => cfgA.pos i | Sum.inr j => cfgB.pos j,
    col := fun r => match combSide inA r with | Sum.inl i => cfgA.col i | Sum.inr j => cfgB.col j,
    crashed := fun r => match combSide inA r with | Sum.inl i => cfgA.crashed i | Sum.inr j => cfgB.crashed j,
    phase := fun r => match combSide inA r with | Sum.inl i => cfgA.phase i | Sum.inr j => cfgB.phase j,
    snapDir := fun r => match combSide inA r with | Sum.inl i => cfgA.snapDir i | Sum.inr j => cfgB.snapDir j,
    snapView := fun r => match combSide inA r with
      | Sum.inl i => cfgA.snapView i | Sum.inr j => cfgB.snapView j,
    nextCol := fun r => match combSide inA r with | Sum.inl i => cfgA.nextCol i | Sum.inr j => cfgB.nextCol j,
    nextMove := fun r => match combSide inA r with
      | Sum.inl i => cfgA.nextMove i | Sum.inr j => cfgB.nextMove j }

private def restrictCfg {Col : Type} {phi R nX : Nat} (toX : Fin nX -> Fin R)
    (cfg : Config lineTrack Col phi R) : Config lineTrack Col phi nX :=
  { pos := fun i => cfg.pos (toX i), col := fun i => cfg.col (toX i),
    crashed := fun i => cfg.crashed (toX i), phase := fun i => cfg.phase (toX i),
    snapDir := fun i => cfg.snapDir (toX i), snapView := fun i => cfg.snapView (toX i),
    nextCol := fun i => cfg.nextCol (toX i), nextMove := fun i => cfg.nextMove (toX i) }

private theorem combCfg_restrict {Col : Type} {phi R : Nat} (inA : Fin R -> Bool)
    (cfg : Config lineTrack Col phi R) :
    combCfg inA (restrictCfg (fun i => (filterFinList R inA)[i.val]'i.isLt) cfg)
      (restrictCfg (fun j => (filterFinList R (negPred inA))[j.val]'j.isLt) cfg) = cfg := by
  let lA := filterFinList R inA; let lB := filterFinList R (negPred inA)
  have hl : forall (alpha : Type) (f : Fin R -> alpha), (fun r => match combSide inA r with
      | Sum.inl i => f (lA[i.val]'i.isLt) | Sum.inr j => f (lB[j.val]'j.isLt)) = f := by
    intro _ f; funext r; dsimp only [combSide]
    by_cases ha : inA r = true
    . rw [dite_eq_left ha]
      exact congrArg f (list_getElem_indexNat lA r (List.mem_filter.mpr (And.intro (mem_allFin r) ha)))
    . rw [dite_eq_right ha]
      have hb : negPred inA r = true := by dsimp only [negPred]; cases h : inA r; rfl; exact absurd h ha
      exact congrArg f (list_getElem_indexNat lB r (List.mem_filter.mpr (And.intro (mem_allFin r) hb)))
  cases cfg with | mk p c cr ph sd sv nc nm =>
  dsimp only [combCfg, restrictCfg]; rw [hl _ p, hl _ c, hl _ cr, hl _ ph, hl _ sd, hl _ sv, hl _ nc, hl _ nm]

private theorem lockstep_view_at {Col : Type} [DecidableEq Col] {phi R MA MB : Nat}
    (inA : Fin R -> Bool)
    (cfgA0 : Config lineTrack Col phi (filterFinList R inA).length)
    (cfgB0 : Config lineTrack Col phi (filterFinList R (negPred inA)).length)
    (hsep0 : forall i j, MA + MB + phi + 1 <= lineDist (cfgA0.pos i) (cfgB0.pos j))
    (cA : Config lineTrack Col phi (filterFinList R inA).length)
    (cB : Config lineTrack Col phi (filterFinList R (negPred inA)).length)
    (hdA : forall i, lineDist (cA.pos i) (cfgA0.pos i) < MA)
    (hdB : forall j, lineDist (cB.pos j) (cfgB0.pos j) < MB) :
    (forall i d, viewAt lineTrack phi R (combCfg inA cA cB).pos (combCfg inA cA cB).col
        ((filterFinList R inA)[i.val]'i.isLt) d =
      viewAt lineTrack phi (filterFinList R inA).length cA.pos cA.col i d) /\
    (forall j d, viewAt lineTrack phi R (combCfg inA cA cB).pos (combCfg inA cA cB).col
        ((filterFinList R (negPred inA))[j.val]'j.isLt) d =
      viewAt lineTrack phi (filterFinList R (negPred inA)).length cB.pos cB.col j d) := by
  let lA := filterFinList R inA; let lB := filterFinList R (negPred inA)
  have hsep : forall (i : Fin lA.length) (j : Fin lB.length), phi + 1 <=
      lineDist ((combCfg inA cA cB).pos (lA[i.val]'i.isLt)) ((combCfg inA cA cB).pos (lB[j.val]'j.isLt)) := by
    intro i j
    dsimp only [combCfg]; rw [combSide_toA, combSide_toB]; dsimp only
    have hs := hsep0 i j; have ha := hdA i; have hb := hdB j
    have ht1 := lineDist_tri (cfgA0.pos i) (cA.pos i) (cfgB0.pos j)
    have ht2 := lineDist_tri (cA.pos i) (cB.pos j) (cfgB0.pos j)
    rw [lineDist_symm (cfgA0.pos i) (cA.pos i)] at ht1
    have hch1 := Nat.le_trans ht1 (Nat.add_le_add_left ht2 _)
    have hch2 := Nat.add_lt_add_of_lt_of_le ha
      (Nat.add_le_add_left (Nat.le_of_lt hb) (lineDist (cA.pos i) (cB.pos j)))
    have hlt := Nat.lt_of_le_of_lt (Nat.le_trans hs hch1) hch2
    clear hs ha hb ht1 ht2 hch1 hch2; omega
  have hpq : forall r, inA r = true \/ negPred inA r = true := fun r => by
    dsimp only [negPred]; cases h : inA r; exact Or.inr rfl; exact Or.inl rfl
  have hL := viewAt_line_half inA (negPred inA) hpq (combCfg inA cA cB).pos (combCfg inA cA cB).col hsep
  have hR := viewAt_line_half (negPred inA) inA (fun r => (hpq r).symm)
    (combCfg inA cA cB).pos (combCfg inA cA cB).col (fun j i => by rw [lineDist_symm]; exact hsep i j)
  have hpA : (fun a : Fin lA.length => (combCfg inA cA cB).pos (lA[a.val]'a.isLt)) = cA.pos :=
    funext fun a => by dsimp only [combCfg]; rw [combSide_toA]
  have hcA : (fun a : Fin lA.length => (combCfg inA cA cB).col (lA[a.val]'a.isLt)) = cA.col :=
    funext fun a => by dsimp only [combCfg]; rw [combSide_toA]
  have hpB : (fun b : Fin lB.length => (combCfg inA cA cB).pos (lB[b.val]'b.isLt)) = cB.pos :=
    funext fun b => by dsimp only [combCfg]; rw [combSide_toB]
  have hcB : (fun b : Fin lB.length => (combCfg inA cA cB).col (lB[b.val]'b.isLt)) = cB.col :=
    funext fun b => by dsimp only [combCfg]; rw [combSide_toB]
  rw [hpA, hcA] at hL; rw [hpB, hcB] at hR; exact And.intro hL hR

private theorem lockstep_line_compose (m : ExecModel) (hm : m = .ssync \/ m = .async)
    {Col : Type} [DecidableEq Col] {phi R fA fB MA MB : Nat}
    (alg : Algo Col phi) (inA : Fin R -> Bool) (cfg : Config lineTrack Col phi R)
    (hnc : forall r, cfg.crashed r = false) (hph : forall r, cfg.phase r = .look)
    (hA : ExactRobotLineBound m phi (filterFinList R inA).length fA MA)
    (hB : ExactRobotLineBound m phi (filterFinList R (negPred inA)).length fB MB)
    (hsep : forall (i : Fin (filterFinList R inA).length)
        (j : Fin (filterFinList R (negPred inA)).length),
      MA + MB + phi + 1 <= lineDist (cfg.pos ((filterFinList R inA)[i.val]'i.isLt))
        (cfg.pos ((filterFinList R (negPred inA))[j.val]'j.isLt))) :
    exists posAt, FairModelExec lineTrack m alg (fA + fB) cfg posAt /\
      BoundedVisitedLine (MA + MB) posAt := by
  let lA := filterFinList R inA; let lB := filterFinList R (negPred inA)
  let cfgA0 := restrictCfg (fun i => lA[i.val]'i.isLt) cfg
  let cfgB0 := restrictCfg (fun j => lB[j.val]'j.isLt) cfg
  cases hA alg cfgA0 (fun i => hnc _) (fun i => hph _) with | intro posA hpA =>
  cases hB alg cfgB0 (fun j => hnc _) (fun j => hph _) with | intro posB hpB =>
  have hdistA := boundedVisitedLine_dist m hpA.1 hpA.2
  have hdistB := boundedVisitedLine_dist m hpB.1 hpB.2
  cases hpA.2 with | intro nodesA hndA => cases hpB.2 with | intro nodesB hndB =>
  have hvis_fn : forall (cA : Nat -> Config lineTrack Col phi lA.length)
      (cB : Nat -> Config lineTrack Col phi lB.length),
      (forall t, (cA t).pos = posA t) -> (forall t, (cB t).pos = posB t) ->
      BoundedVisitedLine (MA + MB) (fun t => (combCfg inA (cA t) (cB t)).pos) := by
    intro cA cB hpAc hpBc
    refine Exists.intro (nodesA ++ nodesB) (And.intro (by rw [List.length_append]; omega) ?_)
    intro t r; apply List.mem_append.mpr; dsimp only [combCfg]
    cases combSide inA r with
    | inl i => left; rw [hpAc t]; exact hndA.2 t i | inr j => right; rw [hpBc t]; exact hndB.2 t j
  have hcr_bd : forall (cA : Config lineTrack Col phi lA.length)
      (cB : Config lineTrack Col phi lB.length),
      numCrashed cA <= fA -> numCrashed cB <= fB ->
      numCrashed (combCfg inA cA cB) <= fA + fB := fun cA cB h1 h2 => by
    rw [numCrashed_partition inA (combCfg inA cA cB) cA cB
      (fun i => by dsimp only [combCfg]; rw [combSide_toA])
      (fun j => by dsimp only [combCfg]; rw [combSide_toB])]
    exact Nat.add_le_add h1 h2
  have hne_fn : forall (cA : Config lineTrack Col phi lA.length)
      (cB : Config lineTrack Col phi lB.length)
      (aA : Fin lA.length -> Bool) (aB : Fin lB.length -> Bool),
      ((exists i, cA.crashed i = false) -> exists i, cA.crashed i = false /\ aA i = true) ->
      ((exists j, cB.crashed j = false) -> exists j, cB.crashed j = false /\ aB j = true) ->
      (exists r, (combCfg inA cA cB).crashed r = false) ->
      exists r, (combCfg inA cA cB).crashed r = false /\
        (match combSide inA r with | Sum.inl i => aA i | Sum.inr j => aB j) = true := by
    intro cA cB aA aB hnA hnB hex; cases hex with | intro r hr =>
    dsimp only [combCfg] at hr; cases combSide_split inA r with
    | inl hi =>
      cases hi with | intro i hi =>
      rw [hi.1] at hr; cases hnA (Exists.intro i hr) with | intro i' hi' =>
      refine Exists.intro (lA[i'.val]'i'.isLt) (And.intro ?_ ?_)
      . dsimp only [combCfg]; rw [combSide_toA]; exact hi'.1
      . rw [combSide_toA]; exact hi'.2
    | inr hj =>
      cases hj with | intro j hj =>
      rw [hj.1] at hr; cases hnB (Exists.intro j hr) with | intro j' hj' =>
      refine Exists.intro (lB[j'.val]'j'.isLt) (And.intro ?_ ?_)
      . dsimp only [combCfg]; rw [combSide_toB]; exact hj'.1
      . rw [combSide_toB]; exact hj'.2
  cases m with
  | fsync => cases hm with | inl h => cases h | inr h => cases h
  | ssync =>
    cases hpA.1 with | intro eA heA => cases hpB.1 with | intro eB heB =>
    let cfgs := fun t => combCfg inA (eA.cfg t) (eB.cfg t)
    let acts := fun t r => match combSide inA r with | Sum.inl i => eA.act t i | Sum.inr j => eB.act t j
    have hview := fun t => lockstep_view_at inA cfgA0 cfgB0 hsep (eA.cfg t) (eB.cfg t)
      (fun i => by have h0 : cfgA0.pos i = posA 0 i := by rw [heA 0, eA.init]
                   rw [<- heA t, h0]; exact hdistA t i)
      (fun j => by have h0 : cfgB0.pos j = posB 0 j := by rw [heB 0, eB.init]
                   rw [<- heB t, h0]; exact hdistB t j)
    refine Exists.intro (fun t => (cfgs t).pos)
      (And.intro (Exists.intro (FairSsyncExec.mk cfgs acts ?_ ?_ ?_) (fun _ => rfl))
        (hvis_fn eA.cfg eB.cfg (fun t => (heA t).symm) (fun t => (heB t).symm)))
    . dsimp only [cfgs]; rw [eA.init, eB.init]; exact combCfg_restrict inA cfg
    . intro t; have hsA := eA.steps t; have hsB := eB.steps t
      refine SsyncStep.mk
        (fun r => by cases combSide_split inA r with
          | inl hi => cases hi with | intro i hi =>
            dsimp only [cfgs, combCfg]; simp only [hi.1]; exact hsA.all_look i
          | inr hj => cases hj with | intro j hj =>
            dsimp only [cfgs, combCfg]; simp only [hj.1]; exact hsB.all_look j)
        (fun r hr => by cases combSide_split inA r with
          | inl hi => cases hi with | intro i hi =>
            dsimp only [cfgs, combCfg] at hr |-; simp only [hi.1] at hr |-; exact hsA.crashed_mono i hr
          | inr hj => cases hj with | intro j hj =>
            dsimp only [cfgs, combCfg] at hr |-; simp only [hj.1] at hr |-; exact hsB.crashed_mono j hr)
        (hcr_bd _ _ hsA.crashed_bound hsB.crashed_bound) (hne_fn _ _ _ _ hsA.act_nonempty hsB.act_nonempty)
        (fun r => by cases combSide_split inA r with
          | inl hi => cases hi with | intro i hi =>
            dsimp only [cfgs, combCfg, acts]; simp only [hi.1]; have hr := hsA.step_rule i
            by_cases hk : (eA.cfg (t + 1)).crashed i = true \/ eA.act t i = false
            . rw [ite_eq_left hk] at hr |-; exact hr
            . rw [ite_eq_right hk] at hr |-; cases hr with | intro d hd =>
              refine Exists.intro d ?_; have hv := (hview t).1 i d; dsimp only [combCfg] at hv
              rw [<- hi.2] at hv; rw [hv]; exact hd
          | inr hj => cases hj with | intro j hj =>
            dsimp only [cfgs, combCfg, acts]; simp only [hj.1]; have hr := hsB.step_rule j
            by_cases hk : (eB.cfg (t + 1)).crashed j = true \/ eB.act t j = false
            . rw [ite_eq_left hk] at hr |-; exact hr
            . rw [ite_eq_right hk] at hr |-; cases hr with | intro d hd =>
              refine Exists.intro d ?_; have hv := (hview t).2 j d; dsimp only [combCfg] at hv
              rw [<- hj.2] at hv; rw [hv]; exact hd)
    . intro r t0; cases combSide_split inA r with
      | inl hi => cases hi with | intro i hi =>
        cases eA.fair i t0 with | intro t ht =>
        refine Exists.intro t (And.intro ht.1 ?_); dsimp only [acts, cfgs, combCfg]; rw [hi.1]; exact ht.2
      | inr hj => cases hj with | intro j hj =>
        cases eB.fair j t0 with | intro t ht =>
        refine Exists.intro t (And.intro ht.1 ?_); dsimp only [acts, cfgs, combCfg]; rw [hj.1]; exact ht.2
  | async =>
    cases hpA.1 with | intro eA heA => cases hpB.1 with | intro eB heB =>
    let cfgs := fun t => combCfg inA (eA.cfg t) (eB.cfg t)
    let acts := fun t r => match combSide inA r with | Sum.inl i => eA.act t i | Sum.inr j => eB.act t j
    have hview := fun t => lockstep_view_at inA cfgA0 cfgB0 hsep (eA.cfg t) (eB.cfg t)
      (fun i => by have h0 : cfgA0.pos i = posA 0 i := by rw [heA 0, eA.init]
                   rw [<- heA t, h0]; exact hdistA t i)
      (fun j => by have h0 : cfgB0.pos j = posB 0 j := by rw [heB 0, eB.init]
                   rw [<- heB t, h0]; exact hdistB t j)
    refine Exists.intro (fun t => (cfgs t).pos)
      (And.intro (Exists.intro (FairAsyncExec.mk cfgs acts ?_ ?_ ?_) (fun _ => rfl))
        (hvis_fn eA.cfg eB.cfg (fun t => (heA t).symm) (fun t => (heB t).symm)))
    . dsimp only [cfgs]; rw [eA.init, eB.init]; exact combCfg_restrict inA cfg
    . intro t; have hsA := eA.steps t; have hsB := eB.steps t
      refine AsyncStep.mk
        (fun r hr => by cases combSide_split inA r with
          | inl hi => cases hi with | intro i hi =>
            dsimp only [cfgs, combCfg] at hr |-; simp only [hi.1] at hr |-; exact hsA.crashed_mono i hr
          | inr hj => cases hj with | intro j hj =>
            dsimp only [cfgs, combCfg] at hr |-; simp only [hj.1] at hr |-; exact hsB.crashed_mono j hr)
        (hcr_bd _ _ hsA.crashed_bound hsB.crashed_bound) (hne_fn _ _ _ _ hsA.act_nonempty hsB.act_nonempty)
        (fun r => by cases combSide_split inA r with
          | inl hi => cases hi with | intro i hi =>
            dsimp only [cfgs, combCfg, acts]; simp only [hi.1]; have hr := hsA.step_rule i
            by_cases hk : (eA.cfg (t + 1)).crashed i = true \/ eA.act t i = false
            . rw [ite_eq_left hk] at hr |-; exact hr
            . rw [ite_eq_right hk] at hr |-; cases hphA : (eA.cfg t).phase i with
              | look =>
                rw [hphA] at hr; dsimp only
                have hv := (hview t).1 i ((eA.cfg (t + 1)).snapDir i); dsimp only [combCfg] at hv
                rw [<- hi.2] at hv; rw [hv]; exact hr
              | compute => rw [hphA] at hr; exact hr
              | move => rw [hphA] at hr; exact hr
          | inr hj => cases hj with | intro j hj =>
            dsimp only [cfgs, combCfg, acts]; simp only [hj.1]; have hr := hsB.step_rule j
            by_cases hk : (eB.cfg (t + 1)).crashed j = true \/ eB.act t j = false
            . rw [ite_eq_left hk] at hr |-; exact hr
            . rw [ite_eq_right hk] at hr |-; cases hphB : (eB.cfg t).phase j with
              | look =>
                rw [hphB] at hr; dsimp only
                have hv := (hview t).2 j ((eB.cfg (t + 1)).snapDir j); dsimp only [combCfg] at hv
                rw [<- hj.2] at hv; rw [hv]; exact hr
              | compute => rw [hphB] at hr; exact hr
              | move => rw [hphB] at hr; exact hr)
    . intro r t0; cases combSide_split inA r with
      | inl hi => cases hi with | intro i hi =>
        cases eA.fair i t0 with | intro t ht =>
        refine Exists.intro t (And.intro ht.1 ?_); dsimp only [acts, cfgs, combCfg]; rw [hi.1]; exact ht.2
      | inr hj => cases hj with | intro j hj =>
        cases eB.fair j t0 with | intro t ht =>
        refine Exists.intro t (And.intro ht.1 ?_); dsimp only [acts, cfgs, combCfg]; rw [hj.1]; exact ht.2

/-! ## Section 3: Inductive Line Lower Bounds (`Claim 15`, `Theorem 14`) -/

private theorem exists_least_nat (P : Nat -> Prop) (h : exists t, P t) :
    exists t0, P t0 /\ forall s, s < t0 -> Not (P s) := by
  have aux : forall n, P n -> exists t0, P t0 /\ forall s, s < t0 -> Not (P s) := by
    intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro hn
    by_cases hex : exists s, s < n /\ P s
    . cases hex with | intro s hs => exact ih s hs.1 hs.2
    . exact Exists.intro n (And.intro hn (fun s hsn hps => hex (Exists.intro s (And.intro hsn hps))))
  cases h with | intro t ht => exact aux t ht

private structure WaitAsyncBlock (k : Nat) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look) (t : Nat) where
  s0 : Config lineTrack Col phi R
  s1 : Config lineTrack Col phi R
  s2 : Config lineTrack Col phi R
  s3 : Config lineTrack Col phi R
  hs0_pos : s0.pos = (waitSsyncCfg hR alg cfg0 hnc hph t).pos
  hs0_col : s0.col = (waitSsyncCfg hR alg cfg0 hnc hph t).col
  hs0_cr : s0.crashed = (waitSsyncCfg hR alg cfg0 hnc hph t).crashed
  hs0_ph : forall r, s0.phase r = .look
  step1 : AsyncStep lineTrack alg k (fun r => decide (r.val != 0)) s0 s1
  step2 : AsyncStep lineTrack alg k (fun r => decide (r.val != 0)) s1 s2
  step3 : AsyncStep lineTrack alg k (fun r => decide (r.val != 0)) s2 s3
  hs1_pos : s1.pos = (waitSsyncCfg hR alg cfg0 hnc hph t).pos
  hs2_pos : s2.pos = (waitSsyncCfg hR alg cfg0 hnc hph t).pos
  hs3_pos : s3.pos = (waitSsyncCfg hR alg cfg0 hnc hph (t + 1)).pos
  hs3_col : s3.col = (waitSsyncCfg hR alg cfg0 hnc hph (t + 1)).col
  hs3_cr : s3.crashed = (waitSsyncCfg hR alg cfg0 hnc hph (t + 1)).crashed
  hs3_ph : forall r, s3.phase r = .look

private noncomputable def buildWaitBlock (k : Nat) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look)
    (t : Nat) (cur : Config lineTrack Col phi R)
    (hpos : cur.pos = (waitSsyncCfg hR alg cfg0 hnc hph t).pos)
    (hcol : cur.col = (waitSsyncCfg hR alg cfg0 hnc hph t).col)
    (hcr : cur.crashed = (waitSsyncCfg hR alg cfg0 hnc hph t).crashed)
    (hphp : forall r, cur.phase r = .look) : WaitAsyncBlock k hR alg cfg0 hnc hph t :=
  let hs_orig := waitSsyncCfg_step hR alg cfg0 hnc hph t
  let hs : SsyncStep lineTrack alg k (fun r => decide (r.val != 0)) cur
      (waitSsyncCfg hR alg cfg0 hnc hph (t + 1)) := by
    refine SsyncStep.mk (fun r => And.intro (hphp r) (hs_orig.all_look r).2)
      (fun r hr => by rw [hcr] at hr; exact hs_orig.crashed_mono r hr)
      (Nat.le_trans hs_orig.crashed_bound (Nat.zero_le k)) hs_orig.act_nonempty ?_
    intro r; rw [hpos, hcol]; exact hs_orig.step_rule r
  let hex := ssync_to_async hs
  let c1 := Classical.choose hex; let h1 := Classical.choose_spec hex
  let c2 := Classical.choose h1; let h2 := Classical.choose_spec h1
  let c3 := Classical.choose h2; let h3 := Classical.choose_spec h2
  { s0 := cur, s1 := c1, s2 := c2, s3 := c3, hs0_pos := hpos, hs0_col := hcol, hs0_cr := hcr,
    hs0_ph := hphp, step1 := h3.1, step2 := h3.2.1, step3 := h3.2.2.1,
    hs1_pos := h3.2.2.2.1.trans hpos, hs2_pos := h3.2.2.2.2.1.trans hpos,
    hs3_pos := h3.2.2.2.2.2.1, hs3_col := h3.2.2.2.2.2.2.1,
    hs3_cr := h3.2.2.2.2.2.2.2.1, hs3_ph := h3.2.2.2.2.2.2.2.2 }

private noncomputable def waitAsyncBlockSeq (k : Nat) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look) :
    (t : Nat) -> WaitAsyncBlock k hR alg cfg0 hnc hph t
  | 0 => buildWaitBlock k hR alg cfg0 hnc hph 0 cfg0 rfl rfl rfl hph
  | t + 1 =>
    let prev := waitAsyncBlockSeq k hR alg cfg0 hnc hph t
    buildWaitBlock k hR alg cfg0 hnc hph (t + 1) prev.s3 prev.hs3_pos prev.hs3_col prev.hs3_cr prev.hs3_ph

private noncomputable def waitAsyncCfg (k : Nat) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look)
    (s : Nat) : Config lineTrack Col phi R :=
  match s % 3 with
  | 0 => (waitAsyncBlockSeq k hR alg cfg0 hnc hph (s / 3)).s0
  | 1 => (waitAsyncBlockSeq k hR alg cfg0 hnc hph (s / 3)).s1
  | _ => (waitAsyncBlockSeq k hR alg cfg0 hnc hph (s / 3)).s2

private theorem waitAsyncCfg_zero (k : Nat) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look) :
    waitAsyncCfg k hR alg cfg0 hnc hph 0 = cfg0 := by
  simp [waitAsyncCfg, waitAsyncBlockSeq, buildWaitBlock]

private theorem waitAsyncCfg_step (k : Nat) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look) (s : Nat) :
    AsyncStep lineTrack alg k (fun r => decide (r.val != 0))
      (waitAsyncCfg k hR alg cfg0 hnc hph s) (waitAsyncCfg k hR alg cfg0 hnc hph (s + 1)) := by
  have hrem : s % 3 = 0 \/ s % 3 = 1 \/ s % 3 = 2 := by omega
  rcases hrem with h0 | h1 | h2
  . simp only [waitAsyncCfg]; rw [h0, show (s + 1) / 3 = s / 3 by omega, show (s + 1) % 3 = 1 by omega]
    exact (waitAsyncBlockSeq k hR alg cfg0 hnc hph (s / 3)).step1
  . simp only [waitAsyncCfg]; rw [h1, show (s + 1) / 3 = s / 3 by omega, show (s + 1) % 3 = 2 by omega]
    exact (waitAsyncBlockSeq k hR alg cfg0 hnc hph (s / 3)).step2
  . simp only [waitAsyncCfg]; rw [h2, show (s + 1) / 3 = s / 3 + 1 by omega, show (s + 1) % 3 = 0 by omega]
    exact (waitAsyncBlockSeq k hR alg cfg0 hnc hph (s / 3)).step3

private theorem waitAsyncCfg_pos (k : Nat) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look) (s : Nat) :
    (waitAsyncCfg k hR alg cfg0 hnc hph s).pos = (waitSsyncCfg hR alg cfg0 hnc hph (s / 3)).pos := by
  have hrem : s % 3 = 0 \/ s % 3 = 1 \/ s % 3 = 2 := by omega
  rcases hrem with h0 | h1 | h2
  . simp only [waitAsyncCfg, h0]; exact (waitAsyncBlockSeq k hR alg cfg0 hnc hph (s / 3)).hs0_pos
  . simp only [waitAsyncCfg, h1]; exact (waitAsyncBlockSeq k hR alg cfg0 hnc hph (s / 3)).hs1_pos
  . simp only [waitAsyncCfg, h2]; exact (waitAsyncBlockSeq k hR alg cfg0 hnc hph (s / 3)).hs2_pos

private theorem waitAsyncCfg_mul3_look (k : Nat) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (hR : 2 <= R) (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look) (t : Nat) :
    (waitAsyncCfg k hR alg cfg0 hnc hph (3 * t)).crashed = (waitSsyncCfg hR alg cfg0 hnc hph t).crashed /\
    (forall r, (waitAsyncCfg k hR alg cfg0 hnc hph (3 * t)).phase r = .look) := by
  have hm : (3 * t) % 3 = 0 := by omega
  have hd : (3 * t) / 3 = t := by omega
  simp only [waitAsyncCfg]; rw [hm, hd]
  exact And.intro (waitAsyncBlockSeq k hR alg cfg0 hnc hph t).hs0_cr
    (waitAsyncBlockSeq k hR alg cfg0 hnc hph t).hs0_ph

private theorem splice_fair_ssync {Col : Type} [DecidableEq Col] {phi R f K : Nat}
    {alg : Algo Col phi} {cfg0 : Config lineTrack Col phi R}
    (p : Nat -> Config lineTrack Col phi R) (actP : Nat -> Fin R -> Bool) (hp0 : p 0 = cfg0)
    (hsteps : forall t, t < K -> SsyncStep lineTrack alg f (actP t) (p t) (p (t + 1)))
    (eTail : FairSsyncExec lineTrack alg f (p K)) :
    exists e : FairSsyncExec lineTrack alg f cfg0,
      (forall t, t < K -> e.cfg t = p t) /\ (forall t, K <= t -> e.cfg t = eTail.cfg (t - K)) := by
  let cfgs := fun t => if t < K then p t else eTail.cfg (t - K)
  let acts := fun t => if t < K then actP t else eTail.act (t - K)
  refine Exists.intro (FairSsyncExec.mk cfgs acts ?_ ?_ ?_) (And.intro ?_ ?_)
  . dsimp only [cfgs]; by_cases h0 : 0 < K
    . rw [ite_eq_left h0, hp0]
    . have hK0 : K = 0 := by omega
      subst hK0; rw [ite_eq_right h0, eTail.init, hp0]
  . intro t; by_cases ht : t < K
    . have hnext : cfgs (t + 1) = p (t + 1) := by
        dsimp only [cfgs]; by_cases ht1 : t + 1 < K
        . rw [ite_eq_left ht1]
        . rw [ite_eq_right ht1, show t + 1 = K by omega, Nat.sub_self, eTail.init]
      rw [hnext]; dsimp only [cfgs, acts]; rw [ite_eq_left ht, ite_eq_left ht]; exact hsteps t ht
    . have ht1 : Not (t + 1 < K) := by omega
      dsimp only [cfgs, acts]; rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht1]
      rw [show t + 1 - K = (t - K) + 1 by omega]; exact eTail.steps (t - K)
  . intro r t0; cases eTail.fair r t0 with | intro u hu =>
    refine Exists.intro (K + u) (And.intro (by omega) ?_)
    have hnk : Not (K + u < K) := by omega
    have hnk1 : Not (K + u + 1 < K) := by omega
    dsimp only [acts, cfgs]
    rw [ite_eq_right hnk, ite_eq_right hnk1, show K + u - K = u by omega, show K + u + 1 - K = u + 1 by omega]
    exact hu.2
  . intro t ht; dsimp only [cfgs]; rw [ite_eq_left ht]
  . intro t ht; dsimp only [cfgs]; rw [ite_eq_right (by omega : Not (t < K))]

private theorem splice_fair_async {Col : Type} [DecidableEq Col] {phi R f K : Nat}
    {alg : Algo Col phi} {cfg0 : Config lineTrack Col phi R}
    (p : Nat -> Config lineTrack Col phi R) (actP : Nat -> Fin R -> Bool) (hp0 : p 0 = cfg0)
    (hsteps : forall t, t < K -> AsyncStep lineTrack alg f (actP t) (p t) (p (t + 1)))
    (eTail : FairAsyncExec lineTrack alg f (p K)) :
    exists e : FairAsyncExec lineTrack alg f cfg0,
      (forall t, t < K -> e.cfg t = p t) /\ (forall t, K <= t -> e.cfg t = eTail.cfg (t - K)) := by
  let cfgs := fun t => if t < K then p t else eTail.cfg (t - K)
  let acts := fun t => if t < K then actP t else eTail.act (t - K)
  refine Exists.intro (FairAsyncExec.mk cfgs acts ?_ ?_ ?_) (And.intro ?_ ?_)
  . dsimp only [cfgs]; by_cases h0 : 0 < K
    . rw [ite_eq_left h0, hp0]
    . have hK0 : K = 0 := by omega
      subst hK0; rw [ite_eq_right h0, eTail.init, hp0]
  . intro t; by_cases ht : t < K
    . have hnext : cfgs (t + 1) = p (t + 1) := by
        dsimp only [cfgs]; by_cases ht1 : t + 1 < K
        . rw [ite_eq_left ht1]
        . rw [ite_eq_right ht1, show t + 1 = K by omega, Nat.sub_self, eTail.init]
      rw [hnext]; dsimp only [cfgs, acts]; rw [ite_eq_left ht, ite_eq_left ht]; exact hsteps t ht
    . have ht1 : Not (t + 1 < K) := by omega
      dsimp only [cfgs, acts]; rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht1]
      rw [show t + 1 - K = (t - K) + 1 by omega]; exact eTail.steps (t - K)
  . intro r t0; cases eTail.fair r t0 with | intro u hu =>
    refine Exists.intro (K + u) (And.intro (by omega) ?_)
    have hnk : Not (K + u < K) := by omega
    have hnk1 : Not (K + u + 1 < K) := by omega
    dsimp only [acts, cfgs]
    rw [ite_eq_right hnk, ite_eq_right hnk1, show K + u - K = u by omega, show K + u + 1 - K = u + 1 by omega]
    exact hu.2
  . intro t ht; dsimp only [cfgs]; rw [ite_eq_left ht]
  . intro t ht; dsimp only [cfgs]; rw [ite_eq_right (by omega : Not (t < K))]

/-- Constructive uniform node bound for one inductive step of Claim 15. -/
def clm15StepBound (phi R M : Nat) : Nat :=
  2 * (R - 1) * (2 * M + phi) + 1 + 2 * M

private theorem le_clm15StepBound (phi R M : Nat) : M <= clm15StepBound phi R M := by
  dsimp only [clm15StepBound]; omega

private theorem clm15_split_arith {m : ExecModel} {phi x k l M nA nB : Nat}
    (hx : 2 <= x) (hk : 1 <= k) (hl : l < x) (hsum : nA + nB = k * x + l)
    (hnA_pos : 1 <= nA) (hnAB : nA <= nB)
    (hprev : forall k', k' < k -> LineCrashBound m phi x k' M)
    (hcurr : forall l', l' < l -> ExactRobotLineBound m phi (k * x + l') k M) :
    (ExactRobotLineBound m phi nA 0 M /\ ExactRobotLineBound m phi nB k M) \/
    exists fA fB, fA < k /\ fB < k /\ fA + fB <= k /\
      ExactRobotLineBound m phi nA fA M /\ ExactRobotLineBound m phi nB fB M := by
  by_cases hlA : nA <= l
  . left
    have hA0 : ExactRobotLineBound m phi nA 0 M := hprev 0 hk nA (by omega)
    have hnB_val : nB = k * x + (l - nA) := by omega
    have hB0 : ExactRobotLineBound m phi nB k M := by rw [hnB_val]; exact hcurr (l - nA) (by omega)
    exact And.intro hA0 hB0
  . right
    let a := nA / x; let b := nA % x
    have hdiv : nA = a * x + b := by
      have h1 := Nat.div_add_mod nA x; rw [Nat.mul_comm x a] at h1; exact h1.symm
    have hb_lt : b < x := Nat.mod_lt nA (by omega)
    have hax_succ : (a + 1) * x = a * x + x := Nat.succ_mul a x
    by_cases hb : b <= l
    . have ha_pos : 1 <= a := Nat.pos_of_ne_zero fun ha0 => by
        rw [ha0, Nat.zero_mul, Nat.zero_add] at hdiv; omega
      have h2a_le : 2 * a <= k := by
        by_cases hgt : k + 1 <= 2 * a
        . have hmul := Nat.mul_le_mul_right x hgt
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hmul; omega
        . omega
      have ha_lt : a < k := by omega
      have hka_lt : k - a < k := by omega
      have hka_succ : (k - a + 1) * x = (k - a) * x + x := Nat.succ_mul (k - a) x
      have hka : (k - a) * x + a * x = k * x := by rw [<- Nat.add_mul]; congr 1; omega
      refine Exists.intro a (Exists.intro (k - a) (And.intro ha_lt (And.intro hka_lt
        (And.intro (by omega) (And.intro ?_ ?_)))))
      . exact fun {Col} _ alg cfg0 hnc hph => hprev a ha_lt nA (by omega) alg cfg0 hnc hph
      . exact fun {Col} _ alg cfg0 hnc hph => hprev (k - a) hka_lt nB (by omega) alg cfg0 hnc hph
    . have h2a_lt : 2 * a < k := by
        by_cases hge : k <= 2 * a
        . have hmul := Nat.mul_le_mul_right x hge; rw [Nat.mul_assoc] at hmul; omega
        . omega
      have ha_lt : a < k := by omega
      have hka1_lt : k - a - 1 < k := by omega
      have hka_succ : (k - a - 1 + 1) * x = (k - a - 1) * x + x := Nat.succ_mul (k - a - 1) x
      have hka : (k - a - 1) * x + a * x + x = k * x := by
        have h1 : (k - a - 1) * x + a * x = (k - 1) * x := by rw [<- Nat.add_mul]; congr 1; omega
        rw [h1, <- Nat.succ_mul]; congr 1; omega
      refine Exists.intro a (Exists.intro (k - a - 1) (And.intro ha_lt (And.intro hka1_lt
        (And.intro (by omega) (And.intro ?_ ?_)))))
      . exact fun {Col} _ alg cfg0 hnc hph => hprev a ha_lt nA (by omega) alg cfg0 hnc hph
      . exact fun {Col} _ alg cfg0 hnc hph => hprev (k - a - 1) hka1_lt nB (by omega) alg cfg0 hnc hph

/-- **Claim 15 (Constructive Unified Form):** Given `LineCrashBound m phi x k' M` for all
`k' < k` and `ExactRobotLineBound m phi (k * x + l') k M` for all `l' < l` (`2 <= x`, `1 <= k`,
`l < x`), every fair execution of `k * x + l` robots in `m = .ssync` or `.async` with at most `k`
crashes admits a fair execution visiting at most `clm15StepBound phi (k * x + l) M` nodes. This
single constructive step discharges both the `l = 0` base case and `1 <= l < x` transitions. -/
theorem clm15_line_step (m : ExecModel) (hm : m = .ssync \/ m = .async)
    (phi x k l M : Nat) (hx : 2 <= x) (hk : 1 <= k) (hl : l < x)
    (hprev : forall k', k' < k -> LineCrashBound m phi x k' M)
    (hcurr : forall l', l' < l -> ExactRobotLineBound m phi (k * x + l') k M) :
    ExactRobotLineBound m phi (k * x + l) k (clm15StepBound phi (k * x + l) M) := by
  intro Col _ alg cfg0 hnc hph
  let R := k * x + l
  have hR : 2 <= R := by dsimp only [R]; exact Nat.le_trans hx (Nat.le_add_right_of_le (Nat.le_mul_of_pos_left x hk))
  let D := 2 * M + phi; let span := (R - 1) * D
  let x0 := cfg0.pos (Fin.mk 0 (by omega))
  let nodesPre := (allFin (2 * span + 1)).map (fun i => x0 - (span : Int) + (i.val : Int))
  have hpre_len : nodesPre.length = 2 * span + 1 := line_interval_nodes_len x0 span
  have hlen_bd : nodesPre.length + (M + M) <= clm15StepBound phi R M := by
    rw [hpre_len]; dsimp only [clm15StepBound, span, D]; rw [<- Nat.mul_assoc]; omega
  have hpre_bound : forall t, Not (HasHole D R (waitSsyncCfg hR alg cfg0 hnc hph t).pos) ->
      forall r, MemL ((waitSsyncCfg hR alg cfg0 hnc hph t).pos r) nodesPre := by
    intro t hno r; have hbd := noHole_interval_bound hno (Fin.mk 0 (by omega)) r
    rw [waitSsyncCfg_pos_zero] at hbd
    refine mem_line_interval_nodes (x0 := x0) (span := span) ?_ ?_
    . dsimp only [span, x0]; rw [Int.natCast_mul]; omega
    . dsimp only [span, x0]; rw [Int.natCast_mul]; omega
  by_cases hhole : exists t : Nat, HasHole D R (waitSsyncCfg hR alg cfg0 hnc hph t).pos
  . cases exists_least_nat _ hhole with | intro tHole htHole =>
    cases htHole.1 with | intro cut hcut =>
    let inA0 : Fin R -> Bool := fun r => decide ((waitSsyncCfg hR alg cfg0 hnc hph tHole).pos r <= cut)
    have hsum0 : (filterFinList R inA0).length + (filterFinList R (negPred inA0)).length = R :=
      length_filterFinList_add_neg R inA0
    have hposA0 : 1 <= (filterFinList R inA0).length := by
      cases hcut.1 with | intro r1 hr1 =>
      have hm1 : MemL r1 (filterFinList R inA0) := List.mem_filter.mpr (And.intro (mem_allFin r1) (decide_eq_true hr1))
      cases lA0 : filterFinList R inA0 with
      | nil => rw [lA0] at hm1; cases hm1
      | cons _ _ => simp
    have hposB0 : 1 <= (filterFinList R (negPred inA0)).length := by
      cases hcut.2.1 with | intro r2 hr2 =>
      have hnot2 : Not ((waitSsyncCfg hR alg cfg0 hnc hph tHole).pos r2 <= cut) := fun hle =>
        absurd (Int.lt_of_le_of_lt (Int.le_add_of_nonneg_right (Int.natCast_nonneg D)) hr2) (Int.not_lt.mpr hle)
      have hb : negPred inA0 r2 = true := by dsimp only [negPred, inA0]; rw [decide_eq_false hnot2]; rfl
      have hm2 : MemL r2 (filterFinList R (negPred inA0)) := List.mem_filter.mpr (And.intro (mem_allFin r2) hb)
      cases lB0 : filterFinList R (negPred inA0) with
      | nil => rw [lB0] at hm2; cases hm2 | cons _ _ => simp
    let inA : Fin R -> Bool :=
      if (filterFinList R inA0).length <= (filterFinList R (negPred inA0)).length then inA0 else negPred inA0
    have hneg_neg : negPred (negPred inA0) = inA0 := funext fun r => by dsimp only [negPred]; cases inA0 r <;> rfl
    have hAB_props : (filterFinList R inA).length + (filterFinList R (negPred inA)).length = R /\
        1 <= (filterFinList R inA).length /\
        (filterFinList R inA).length <= (filterFinList R (negPred inA)).length := by
      dsimp only [inA]; by_cases hle0 : (filterFinList R inA0).length <= (filterFinList R (negPred inA0)).length
      . rw [ite_eq_left hle0]; exact And.intro hsum0 (And.intro hposA0 hle0)
      . rw [ite_eq_right hle0, hneg_neg]; exact And.intro (by omega) (And.intro hposB0 (by omega))
    have hsplit_bounds :
        (ExactRobotLineBound m phi (filterFinList R inA).length 0 M /\
          ExactRobotLineBound m phi (filterFinList R (negPred inA)).length k M) \/
        exists fA fB, fA < k /\ fB < k /\ fA + fB <= k /\
          ExactRobotLineBound m phi (filterFinList R inA).length fA M /\
          ExactRobotLineBound m phi (filterFinList R (negPred inA)).length fB M :=
      clm15_split_arith hx hk hl hAB_props.1 hAB_props.2.1 hAB_props.2.2 hprev hcurr
    have hsep_cfg : forall (c : Config lineTrack Col phi R),
        c.pos = (waitSsyncCfg hR alg cfg0 hnc hph tHole).pos ->
        forall (i : Fin (filterFinList R inA).length) (j : Fin (filterFinList R (negPred inA)).length),
          M + M + phi + 1 <= lineDist (c.pos ((filterFinList R inA)[i.val]'i.isLt))
            (c.pos ((filterFinList R (negPred inA))[j.val]'j.isLt)) := by
      intro c hcpos i j; rw [hcpos]
      let rA := (filterFinList R inA)[i.val]'i.isLt; let rB := (filterFinList R (negPred inA))[j.val]'j.isLt
      have hAi : inA rA = true := (List.mem_filter.mp (List.getElem_mem i.isLt)).2
      have hBj : negPred inA rB = true := (List.mem_filter.mp (List.getElem_mem j.isLt)).2
      dsimp only [negPred] at hBj
      have hA0 : inA0 rA = true \/ inA0 rB = true := by
        dsimp only [inA] at hAi hBj
        by_cases hle0 : (filterFinList R inA0).length <= (filterFinList R (negPred inA0)).length
        . rw [ite_eq_left hle0] at hAi; exact Or.inl hAi
        . rw [ite_eq_right hle0, negPred] at hBj; cases h0 : inA0 rB; rw [h0] at hBj; cases hBj; exact Or.inr rfl
      have hB0 : inA0 rA = false \/ inA0 rB = false := by
        dsimp only [inA] at hAi hBj
        by_cases hle0 : (filterFinList R inA0).length <= (filterFinList R (negPred inA0)).length
        . rw [ite_eq_left hle0] at hBj; right; cases h0 : inA0 rB; rfl; rw [h0] at hBj; cases hBj
        . rw [ite_eq_right hle0, negPred] at hAi; left; cases h0 : inA0 rA; rfl; rw [h0] at hAi; cases hAi
      dsimp only [lineDist, inA0] at hA0 hB0 |-
      cases hA0 with
      | inl ha =>
        have h1 := of_decide_eq_true ha
        have h2 : cut + (D : Int) < (waitSsyncCfg hR alg cfg0 hnc hph tHole).pos rB := by
          cases hcut.2.2 rB with
          | inl hc => cases hB0 with
            | inl hfa => rw [decide_eq_true h1] at hfa; cases hfa
            | inr hfb => rw [decide_eq_true hc] at hfb; cases hfb
          | inr hc => exact hc
        have h1' : ((waitSsyncCfg hR alg cfg0 hnc hph tHole).pos rA : Int) <= cut := h1
        have h2' : cut + ((2 * M + phi : Nat) : Int) <
            ((waitSsyncCfg hR alg cfg0 hnc hph tHole).pos rB : Int) := h2
        change _ <= (((waitSsyncCfg hR alg cfg0 hnc hph tHole).pos rA : Int) -
          ((waitSsyncCfg hR alg cfg0 hnc hph tHole).pos rB : Int)).natAbs
        omega
      | inr hb =>
        have h1 := of_decide_eq_true hb
        have h2 : cut + (D : Int) < (waitSsyncCfg hR alg cfg0 hnc hph tHole).pos rA := by
          cases hcut.2.2 rA with
          | inl hc => cases hB0 with
            | inl hfa => rw [decide_eq_true hc] at hfa; cases hfa
            | inr hfb => rw [decide_eq_true h1] at hfb; cases hfb
          | inr hc => exact hc
        have h1' : ((waitSsyncCfg hR alg cfg0 hnc hph tHole).pos rB : Int) <= cut := h1
        have h2' : cut + ((2 * M + phi : Nat) : Int) <
            ((waitSsyncCfg hR alg cfg0 hnc hph tHole).pos rA : Int) := h2
        change _ <= (((waitSsyncCfg hR alg cfg0 hnc hph tHole).pos rA : Int) -
          ((waitSsyncCfg hR alg cfg0 hnc hph tHole).pos rB : Int)).natAbs
        omega
    have hcomp_at : forall (c : Config lineTrack Col phi R),
        (forall r, c.crashed r = false) -> (forall r, c.phase r = .look) ->
        c.pos = (waitSsyncCfg hR alg cfg0 hnc hph tHole).pos ->
        exists posTail, FairModelExec lineTrack m alg k c posTail /\ BoundedVisitedLine (M + M) posTail := by
      intro c hc_nc hc_ph hc_pos; rcases hsplit_bounds with h1 | h2
      . cases lockstep_line_compose m hm alg inA c hc_nc hc_ph h1.1 h1.2 (hsep_cfg c hc_pos) with | intro pt hpt =>
        exact Exists.intro pt (And.intro (fairModelExec_mono_f (by omega : 0 + k <= k) hpt.1) hpt.2)
      . cases h2 with | intro fA hf => cases hf with | intro fB hAB =>
        cases lockstep_line_compose m hm alg inA c hc_nc hc_ph hAB.2.2.2.1 hAB.2.2.2.2 (hsep_cfg c hc_pos) with
        | intro pt hpt => exact Exists.intro pt (And.intro (fairModelExec_mono_f hAB.2.2.1 hpt.1) hpt.2)
    rcases hm with rfl | rfl
    . let cHole := waitSsyncCfg hR alg cfg0 hnc hph tHole
      cases hcomp_at cHole (waitSsyncCfg_nc hR alg cfg0 hnc hph tHole)
        (waitSsyncCfg_ph hR alg cfg0 hnc hph tHole) rfl with | intro posTail htail =>
      cases htail.1 with | intro eTail heTail => cases htail.2 with | intro nodesTail hnt =>
      cases splice_fair_ssync (waitSsyncCfg hR alg cfg0 hnc hph) (fun _ r => decide (r.val != 0))
        rfl (fun t _ => ssyncStep_mono_f (Nat.zero_le k) (waitSsyncCfg_step hR alg cfg0 hnc hph t))
        eTail with | intro eFull heFull =>
      refine Exists.intro (fun t => (eFull.cfg t).pos)
        (And.intro (Exists.intro eFull (fun _ => rfl))
          (Exists.intro (nodesPre ++ nodesTail) (And.intro ?_ ?_)))
      . rw [List.length_append]; exact Nat.le_trans (Nat.add_le_add_left hnt.1 _) hlen_bd
      . intro t r; dsimp only; apply List.mem_append.mpr
        by_cases ht : t < tHole
        . left; rw [heFull.1 t ht]; exact hpre_bound t (htHole.2 t ht) r
        . right; rw [heFull.2 t (by omega), <- heTail (t - tHole)]; exact hnt.2 (t - tHole) r
    . let p := waitAsyncCfg k hR alg cfg0 hnc hph; let cHole := p (3 * tHole)
      have hmul := waitAsyncCfg_mul3_look k hR alg cfg0 hnc hph tHole
      have hcHole_nc : forall r, cHole.crashed r = false := fun r => by
        dsimp only [cHole, p]; rw [hmul.1, waitSsyncCfg_nc]
      have hcHole_pos : cHole.pos = (waitSsyncCfg hR alg cfg0 hnc hph tHole).pos := by
        dsimp only [cHole, p]; rw [waitAsyncCfg_pos, show (3 * tHole) / 3 = tHole by omega]
      cases hcomp_at cHole hcHole_nc hmul.2 hcHole_pos with | intro posTail htail =>
      cases htail.1 with | intro eTail heTail => cases htail.2 with | intro nodesTail hnt =>
      cases splice_fair_async p (fun _ r => decide (r.val != 0))
        (waitAsyncCfg_zero k hR alg cfg0 hnc hph)
        (fun s _ => waitAsyncCfg_step k hR alg cfg0 hnc hph s) eTail with | intro eFull heFull =>
      refine Exists.intro (fun s => (eFull.cfg s).pos)
        (And.intro (Exists.intro eFull (fun _ => rfl))
          (Exists.intro (nodesPre ++ nodesTail) (And.intro ?_ ?_)))
      . rw [List.length_append]; exact Nat.le_trans (Nat.add_le_add_left hnt.1 _) hlen_bd
      . intro s r; dsimp only; apply List.mem_append.mpr
        by_cases hs : s < 3 * tHole
        . left; rw [heFull.1 s hs, waitAsyncCfg_pos]; exact hpre_bound (s / 3) (htHole.2 (s / 3) (by omega)) r
        . right; rw [heFull.2 s (by omega), <- heTail (s - 3 * tHole)]; exact hnt.2 (s - 3 * tHole) r
  . cases fairCrashZeroOfWait hR hk alg cfg0 hnc hph with | intro es hes =>
    have hpre_len' : nodesPre.length <= clm15StepBound phi R M := Nat.le_trans (Nat.le_add_right _ _) hlen_bd
    have hvis : BoundedVisitedLine (clm15StepBound phi R M) (fun t => (es.cfg t).pos) :=
      Exists.intro nodesPre (And.intro hpre_len' fun t r => by
        dsimp only; rw [hes t]; exact hpre_bound t (fun h => hhole (Exists.intro t h)) r)
    rcases hm with rfl | rfl
    . exact Exists.intro (fun t => (es.cfg t).pos) (And.intro (Exists.intro es (fun _ => rfl)) hvis)
    . cases fairSsync_to_fairAsync es with | intro ea hea =>
      refine Exists.intro (fun t => (ea.cfg t).pos)
        (And.intro (Exists.intro ea (fun _ => rfl)) (Exists.intro nodesPre (And.intro hpre_len' ?_)))
      intro s r; dsimp only
      have hrem : s = 3 * (s / 3) \/ s = 3 * (s / 3) + 1 \/ s = 3 * (s / 3) + 2 := by omega
      have hb := hpre_bound (s / 3) (fun h => hhole (Exists.intro (s / 3) h)) r
      rw [<- hes (s / 3)] at hb
      rcases hrem with h0 | h1 | h2
      . rw [h0, (hea (s / 3)).1]; exact hb
      . rw [h1, (hea (s / 3)).2.1]; exact hb
      . rw [h2, (hea (s / 3)).2.2]; exact hb

/-- Inner cumulative bound over `0 .. j` robots past `k * x` at crash level `k`. -/
def rowBound (phi x k M : Nat) : Nat -> Nat
  | 0 => M
  | j + 1 => clm15StepBound phi (k * x + j) (rowBound phi x k M j)

private theorem rowBound_mono (phi x k M j : Nat) :
    rowBound phi x k M j <= rowBound phi x k M (j + 1) :=
  le_clm15StepBound phi (k * x + j) (rowBound phi x k M j)

private theorem le_rowBound (phi x k M : Nat) :
    forall j, M <= rowBound phi x k M j
  | 0 => Nat.le_refl M
  | j + 1 => Nat.le_trans (le_rowBound phi x k M j) (rowBound_mono phi x k M j)

/-- Constructive uniform node bound for `Theorem 14` at crash budget `f` from crash-free base `M0`. -/
def thm14Bound (phi x M0 : Nat) : Nat -> Nat
  | 0 => M0
  | k + 1 => rowBound phi x (k + 1) (thm14Bound phi x M0 k) x

private theorem thm14Bound_mono (phi x M0 k : Nat) :
    thm14Bound phi x M0 k <= thm14Bound phi x M0 (k + 1) :=
  le_rowBound phi x (k + 1) (thm14Bound phi x M0 k) x

private theorem thm14Bound_mono_le (phi x M0 : Nat) :
    forall {k1 k2 : Nat}, k1 <= k2 -> thm14Bound phi x M0 k1 <= thm14Bound phi x M0 k2 := by
  intro k1 k2 hle
  induction k2 with
  | zero => rw [Nat.le_zero.mp hle]; exact Nat.le_refl _
  | succ k2 ih =>
    by_cases h : k1 <= k2
    . exact Nat.le_trans (ih h) (thm14Bound_mono phi x M0 k2)
    . have heq : k1 = k2 + 1 := by omega
      rw [heq]; exact Nat.le_refl _

/-- **Theorem 14 (Constructive Bound):** If `< x` (`2 <= x`) crash-free robots visit `<= M0` line
nodes in `m = .ssync` or `.async`, then `< (f + 1) * x` robots with `<= f` crashes visit at most
`thm14Bound phi x M0 f` line nodes. -/
theorem thm14_line_bound (m : ExecModel) (hm : m = .ssync \/ m = .async)
    (phi x f M0 : Nat) (hx : 2 <= x) (h0 : LineCrashBound m phi x 0 M0) :
    LineCrashBound m phi x f (thm14Bound phi x M0 f) := by
  have hstrong : forall f', f' <= f -> LineCrashBound m phi x f' (thm14Bound phi x M0 f') := by
    induction f with
    | zero => intro f' hf'; rw [Nat.le_zero.mp hf']; exact h0
    | succ k ih =>
      let M := thm14Bound phi x M0 k
      have hprev_all : forall k', k' < k + 1 -> LineCrashBound m phi x k' M := by
        intro k' hk' R hR
        exact exactRobotLineBound_mono (Nat.le_refl k') (thm14Bound_mono_le phi x M0 (by omega))
          (ih k' (by omega) R hR)
      have inner : forall j, j <= x ->
          forall R, R < (k + 1) * x + j ->
            ExactRobotLineBound m phi R (k + 1) (rowBound phi x (k + 1) M j) := by
        intro j; induction j with
        | zero =>
          intro _ R hR Col _ alg cfg0 hnc hph
          exact exactRobotLineBound_mono (by omega : k <= k + 1) (Nat.le_refl M)
            (ih k (Nat.le_refl k) R hR) alg cfg0 hnc hph
        | succ j ihj =>
          intro hj R hR Col _ alg cfg0 hnc hph
          have ihj' := ihj (Nat.le_of_succ_le hj)
          by_cases hlt : R < (k + 1) * x + j
          . exact exactRobotLineBound_mono (Nat.le_refl _) (rowBound_mono phi x (k + 1) M j)
              (ihj' R hlt) alg cfg0 hnc hph
          . have heq : R = (k + 1) * x + j := by omega
            subst heq
            let Mj := rowBound phi x (k + 1) M j
            have hMj : M <= Mj := le_rowBound phi x (k + 1) M j
            exact (clm15_line_step m hm phi x (k + 1) j Mj hx (by omega) (by omega)
              (fun k' hk' R' hR' => exactRobotLineBound_mono (Nat.le_refl k') hMj (hprev_all k' hk' R' hR'))
              (fun l' hl' => ihj' ((k + 1) * x + l') (by omega))) alg cfg0 hnc hph
      intro f' hf'
      by_cases hfk : f' <= k
      . exact ih f' hfk
      . have hfeq : f' = k + 1 := by omega
        rw [hfeq]; intro R hR Col _ alg cfg0 hnc hph
        have hsucc : ((k + 1) + 1) * x = (k + 1) * x + x := Nat.succ_mul (k + 1) x
        rw [hsucc] at hR; exact inner x (Nat.le_refl x) R hR alg cfg0 hnc hph
  exact hstrong f (Nat.le_refl f)

/-- **Theorem 14 (Existential Statement):** In `SSYNC` or `ASYNC`, if fewer than `x` (`2 <= x`)
crash-free robots visit at most `M0` line nodes, then for any crash bound `f` there exists `B`
such that fewer than `(f + 1) * x` robots with at most `f` crashes visit at most `B` line nodes. -/
theorem thm14_line_impossibility (m : ExecModel) (hm : m = .ssync \/ m = .async)
    (phi x f M0 : Nat) (hx : 2 <= x) (h0 : LineCrashBound m phi x 0 M0) :
    exists B : Nat, LineCrashBound m phi x f B :=
  Exists.intro (thm14Bound phi x M0 f) (thm14_line_bound m hm phi x f M0 hx h0)

/-! ## Section 4: Ring-to-Line Lifting and `Corollaries 16 & 17` -/

private def insertSorted (x : Nat) : List Nat -> List Nat
  | [] => [x]
  | y :: ys => if x <= y then x :: y :: ys else y :: insertSorted x ys

private def sortNat : List Nat -> List Nat
  | [] => []
  | x :: xs => insertSorted x (sortNat xs)

private def isSorted : List Nat -> Prop
  | [] => True
  | [_] => True
  | x :: y :: ys => x <= y /\ isSorted (y :: ys)

private theorem mem_insertSorted (x z : Nat) (xs : List Nat) :
    MemL z (insertSorted x xs) <-> z = x \/ MemL z xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    by_cases hxy : x <= y
    . rw [ite_eq_left hxy]; simp [List.mem_cons]
    . rw [ite_eq_right hxy]; simp only [List.mem_cons, ih]
      exact Iff.intro
        (fun | Or.inl h => Or.inr (Or.inl h) | Or.inr (Or.inl h) => Or.inl h | Or.inr (Or.inr h) => Or.inr (Or.inr h))
        (fun | Or.inl h => Or.inr (Or.inl h) | Or.inr (Or.inl h) => Or.inl h | Or.inr (Or.inr h) => Or.inr (Or.inr h))

private theorem mem_sortNat (xs : List Nat) (z : Nat) : MemL z (sortNat xs) <-> MemL z xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons x xs ih => simp only [sortNat, mem_insertSorted, List.mem_cons, ih]

private theorem length_insertSorted (x : Nat) (xs : List Nat) :
    (insertSorted x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertSorted]
    by_cases hxy : x <= y
    . rw [ite_eq_left hxy]; rfl
    . rw [ite_eq_right hxy]; simp only [List.length_cons, ih]

private theorem length_sortNat (xs : List Nat) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sortNat, length_insertSorted, List.length_cons, ih]

private theorem isSorted_insertSorted (x : Nat) :
    forall xs, isSorted xs -> isSorted (insertSorted x xs)
  | [], _ => trivial
  | [y], _ => by
    simp only [insertSorted]; by_cases hxy : x <= y
    . rw [ite_eq_left hxy]; exact And.intro hxy trivial
    . rw [ite_eq_right hxy]; exact And.intro (by omega) trivial
  | y :: z :: zs, hs => by
    simp only [insertSorted]; by_cases hxy : x <= y
    . rw [ite_eq_left hxy]; exact And.intro hxy hs
    . rw [ite_eq_right hxy]
      have hrec := isSorted_insertSorted x (z :: zs) hs.2
      simp only [insertSorted] at hrec |-
      by_cases hxz : x <= z
      . rw [ite_eq_left hxz] at hrec |-; exact And.intro (by omega) hrec
      . rw [ite_eq_right hxz] at hrec |-; exact And.intro hs.1 hrec

private theorem isSorted_sortNat (xs : List Nat) : isSorted (sortNat xs) := by
  induction xs with
  | nil => exact trivial
  | cons x xs ih => exact isSorted_insertSorted x (sortNat xs) ih

private theorem isSorted_head_le :
    forall (a : Nat) (xs : List Nat), isSorted (a :: xs) -> forall z, MemL z (a :: xs) -> a <= z
  | a, [], _, z, hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; omega
  | a, b :: bs, hs, z, hz => by
    cases List.mem_cons.mp hz with
    | inl h => omega
    | inr hm => exact Nat.le_trans hs.1 (isSorted_head_le b bs hs.2 z hm)

private def gapsAux (n : Nat) : List Nat -> List Nat
  | [] => []
  | [a] => [n - a]
  | a :: b :: rest => (b - a) :: gapsAux n (b :: rest)

private theorem gapsAux_length (n : Nat) : forall xs, (gapsAux n xs).length = xs.length
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by simp only [gapsAux, List.length_cons, gapsAux_length n (b :: rest)]

private theorem gapsAux_sum (n : Nat) :
    forall a xs, isSorted (a :: xs) -> (forall z, MemL z (a :: xs) -> z <= n) ->
      sumList (gapsAux n (a :: xs)) = n - a
  | a, [], _, hle => by simp [gapsAux, sumList]
  | a, b :: rest, hs, hle => by
    simp only [gapsAux, sumList]
    rw [gapsAux_sum n b rest hs.2 (fun z hz => hle z (List.mem_cons_of_mem a hz))]
    have hab := hs.1; have hbn := hle b (List.mem_cons_of_mem a List.mem_cons_self); omega

private theorem gapsAux_mem_spec (n : Nat) :
    forall a xs, isSorted (a :: xs) -> (forall z, MemL z (a :: xs) -> z <= n) ->
      forall g, MemL g (gapsAux n (a :: xs)) ->
        exists u, a <= u /\ u + g <= n /\ (forall z, MemL z (a :: xs) -> z <= u \/ u + g <= z)
  | a, [], _, hle, g, hg => by
    simp only [gapsAux, List.mem_cons, List.not_mem_nil, or_false] at hg
    have han := hle a List.mem_cons_self
    refine Exists.intro a (And.intro (Nat.le_refl a) (And.intro (by omega) (fun z hz => ?_)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; omega
  | a, b :: rest, hs, hle, g, hg => by
    simp only [gapsAux, List.mem_cons] at hg
    cases hg with
    | inl hga =>
      have hab := hs.1; have hbn := hle b (List.mem_cons_of_mem a List.mem_cons_self)
      refine Exists.intro a (And.intro (Nat.le_refl a) (And.intro (by omega) (fun z hz => ?_)))
      cases List.mem_cons.mp hz with
      | inl hza => left; omega
      | inr hm => right; have hbz := isSorted_head_le b rest hs.2 z hm; omega
    | inr hrest =>
      cases gapsAux_mem_spec n b rest hs.2 (fun z hz => hle z (List.mem_cons_of_mem a hz)) g hrest with
      | intro u hu =>
        refine Exists.intro u (And.intro (Nat.le_trans hs.1 hu.1) (And.intro hu.2.1 (fun z hz => ?_)))
        cases List.mem_cons.mp hz with
        | inl hza => left; have hau := Nat.le_trans hs.1 hu.1; omega
        | inr hm => exact hu.2.2 z hm

private theorem mod_shift_ring (n p0 p x : Nat) (hn : 0 < n) (hp0 : p0 < n) (hp : p < n) (hx : x <= n) :
    (p + n - (p0 + x) % n) % n = ((p + n - p0) % n + n - x) % n := by
  by_cases hsum : p0 + x < n
  . rw [Nat.mod_eq_of_lt hsum]
    by_cases hpp0 : p0 <= p
    . rw [show p + n - p0 = n + (p - p0) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : p - p0 < n)]
      by_cases hpx : p0 + x <= p
      . rw [show p + n - (p0 + x) = n + (p - (p0 + x)) by omega,
          show p - p0 + n - x = n + (p - (p0 + x)) by omega]
      . rw [show p + n - (p0 + x) = p - p0 + n - x by omega]
    . rw [Nat.mod_eq_of_lt (by omega : p + n - p0 < n)]
      rw [<- Nat.add_mod_right (p + n - (p0 + x)) n, show p + n - (p0 + x) + n = p + n - p0 + n - x by omega]
  . rw [show p0 + x = n + (p0 + x - n) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : p0 + x - n < n)]
    by_cases hpp0 : p0 <= p
    . rw [show p + n - p0 = n + (p - p0) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : p - p0 < n)]
      rw [show p + n - (p0 + x - n) = n + (p - p0 + n - x) by omega, Nat.add_mod_left]
    . rw [Nat.mod_eq_of_lt (by omega : p + n - p0 < n)]
      by_cases hsub : p0 + x - n <= p
      . rw [show p + n - (p0 + x - n) = n + (p - (p0 + x - n)) by omega,
          show p + n - p0 + n - x = n + (p - (p0 + x - n)) by omega]
      . rw [show p + n - (p0 + x - n) = p + n - p0 + n - x by omega]

private theorem exists_ring_gap {n R G : Nat} (hn : 0 < n) (hR : 1 <= R) (hG : 1 <= G) (hbig : R * G <= n)
    (pos : Fin R -> Fin n) :
    exists base : Fin n, exists g : Nat,
      G <= g /\ g <= n /\ forall r : Fin R, ((pos r).val + n - base.val) % n <= n - g := by
  let r0 : Fin R := Fin.mk 0 hR; let p0 : Fin n := pos r0
  let off : Fin R -> Nat := fun r => ((pos r).val + n - p0.val) % n
  have hoff0 : off r0 = 0 := by
    dsimp only [off, r0, p0]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
  let sorted := sortNat ((allFin R).map off)
  have hlen_s : sorted.length = R := by dsimp only [sorted]; rw [length_sortNat, List.length_map, length_allFin]
  have hmem0 : MemL 0 sorted := by
    rw [<- hoff0]; dsimp only [sorted]; rw [mem_sortNat]
    exact List.mem_map.mpr (Exists.intro r0 (And.intro (mem_allFin r0) rfl))
  have hle_n : forall z, MemL z sorted -> z <= n := by
    intro z hz; dsimp only [sorted] at hz; rw [mem_sortNat] at hz
    cases List.mem_map.mp hz with | intro r hr => rw [<- hr.2]; exact Nat.le_of_lt (Nat.mod_lt _ hn)
  cases hs_cons : sorted with
  | nil => rw [hs_cons] at hlen_s; simp at hlen_s; omega
  | cons a rest =>
    have hsort : isSorted (a :: rest) := by rw [<- hs_cons]; exact isSorted_sortNat _
    have hle_cons : forall z, MemL z (a :: rest) -> z <= n := fun z hz => hle_n z (by rw [hs_cons]; exact hz)
    have ha0 : a = 0 := by rw [hs_cons] at hmem0; have := isSorted_head_le a rest hsort 0 hmem0; omega
    let gaps := gapsAux n (a :: rest)
    have hgaps_len : gaps.length = R := by dsimp only [gaps]; rw [gapsAux_length, <- hs_cons, hlen_s]
    have hgaps_sum : sumList gaps = n := by
      dsimp only [gaps]; rw [gapsAux_sum n a rest hsort hle_cons, ha0, Nat.sub_zero]
    cases exists_ge_of_sumList_ge G gaps (by omega) (by rw [hgaps_len, hgaps_sum]; exact hbig) with | intro g hg =>
    cases gapsAux_mem_spec n a rest hsort hle_cons g hg.1 with | intro u hu =>
    let base : Fin n := Fin.mk ((p0.val + u + g) % n) (Nat.mod_lt _ hn)
    refine Exists.intro base (Exists.intro g (And.intro hg.2 (And.intro (by omega) (fun r => ?_))))
    have hr_mem : MemL (off r) (a :: rest) := by
      rw [<- hs_cons]; dsimp only [sorted]; rw [mem_sortNat]
      exact List.mem_map.mpr (Exists.intro r (And.intro (mem_allFin r) rfl))
    have hsplit := hu.2.2 (off r) hr_mem; have hoff_lt : off r < n := Nat.mod_lt _ hn
    have hmod_eq : ((pos r).val + n - base.val) % n = (off r + n - (u + g)) % n := by
      dsimp only [base, off]; rw [show p0.val + u + g = p0.val + (u + g) by omega]
      exact mod_shift_ring n p0.val (pos r).val (u + g) hn p0.isLt (pos r).isLt hu.2.1
    rw [hmod_eq]; rcases hsplit with hlo | hhi
    . rw [Nat.mod_eq_of_lt (by omega : off r + n - (u + g) < n)]; omega
    . have heq1 : off r + n - (u + g) = n + (off r - (u + g)) := by omega
      rw [heq1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : off r - (u + g) < n)]; omega

private def ringProj (n : Nat) (hn : 0 < n) (base : Fin n) (z : Int) : Fin n :=
  Fin.mk (Int.toNat (((base.val : Int) + z) % (n : Int))) (by
    have hnn := Int.emod_nonneg ((base.val : Int) + z) (by omega : Not ((n : Int) = 0))
    have hlt := Int.emod_lt_of_pos ((base.val : Int) + z) (by omega : (0 : Int) < (n : Int))
    omega)

private theorem ringProj_move (n : Nat) (hn : 0 < n) (base : Fin n) (z : Int) (b : Bool) :
    (ringTrack n hn).move (ringProj n hn base z) b = ringProj n hn base (lineTrack.move z b) := by
  apply Fin.ext
  have hn0 : Not ((n : Int) = 0) := by omega
  have hnn := Int.emod_nonneg ((base.val : Int) + z) hn0
  have hlt := Int.emod_lt_of_pos ((base.val : Int) + z) (by omega : (0 : Int) < (n : Int))
  cases b
  . change ((Int.toNat (((base.val : Int) + z) % (n : Int)) + n - 1) % n) =
      Int.toNat (((base.val : Int) + (z - 1)) % (n : Int))
    have hm1 : (((base.val : Int) + z) % (n : Int) + (n - 1 : Int)) % (n : Int) =
        ((base.val : Int) + (z - 1)) % (n : Int) := by
      rw [Int.add_emod, Int.emod_emod, <- Int.add_emod]
      rw [show (base.val : Int) + z + (n - 1 : Int) = (base.val : Int) + (z - 1) + 1 * (n : Int) by omega]
      rw [Int.add_mul_emod_self_right]
    have hcast : ((((Int.toNat (((base.val : Int) + z) % (n : Int)) + n - 1) % n : Nat) : Int)) =
        ((base.val : Int) + (z - 1)) % (n : Int) := by
      rw [Int.natCast_emod, show ((((Int.toNat (((base.val : Int) + z) % (n : Int)) + n - 1 : Nat) : Int))) =
        ((base.val : Int) + z) % (n : Int) + (n - 1 : Int) by omega]; exact hm1
    exact congrArg Int.toNat hcast
  . change ((Int.toNat (((base.val : Int) + z) % (n : Int)) + 1) % n) =
      Int.toNat (((base.val : Int) + (z + 1)) % (n : Int))
    have hm1 : (((base.val : Int) + z) % (n : Int) + 1) % (n : Int) =
        ((base.val : Int) + (z + 1)) % (n : Int) := by
      rw [Int.add_emod, Int.emod_emod, <- Int.add_emod]
      rw [show (base.val : Int) + z + 1 = (base.val : Int) + (z + 1) by omega]
    have hcast : ((((Int.toNat (((base.val : Int) + z) % (n : Int)) + 1) % n : Nat) : Int)) =
        ((base.val : Int) + (z + 1)) % (n : Int) := by
      rw [Int.natCast_emod, show ((((Int.toNat (((base.val : Int) + z) % (n : Int)) + 1 : Nat) : Int))) =
        ((base.val : Int) + z) % (n : Int) + 1 by omega]; exact hm1
    exact congrArg Int.toNat hcast

private theorem ringProj_walk (n : Nat) (hn : 0 < n) (base : Fin n) (z : Int) (d : Bool) :
    forall k : Nat, walk (ringTrack n hn) (ringProj n hn base z) d k =
      ringProj n hn base (walk lineTrack z d k)
  | 0 => rfl
  | k + 1 => by
    change (ringTrack n hn).move (walk (ringTrack n hn) (ringProj n hn base z) d k) d =
      ringProj n hn base (lineTrack.move (walk lineTrack z d k) d)
    rw [ringProj_walk n hn base z d k, ringProj_move]

private theorem ringProj_eq_iff (n : Nat) (hn : 0 < n) (base : Fin n) (x y : Int)
    (hlo : -(n : Int) < x - y) (hhi : x - y < (n : Int)) :
    ringProj n hn base x = ringProj n hn base y <-> x = y := by
  constructor
  . intro heq; have hv := congrArg Fin.val heq
    change Int.toNat (((base.val : Int) + x) % (n : Int)) =
      Int.toNat (((base.val : Int) + y) % (n : Int)) at hv
    have hnnX := Int.emod_nonneg ((base.val : Int) + x) (by omega : Not ((n : Int) = 0))
    have hnnY := Int.emod_nonneg ((base.val : Int) + y) (by omega : Not ((n : Int) = 0))
    have hmod : ((base.val : Int) + x) % (n : Int) = ((base.val : Int) + y) % (n : Int) := by omega
    let q1 := ((base.val : Int) + x) / (n : Int); let q2 := ((base.val : Int) + y) / (n : Int)
    have hd1 := Int.mul_ediv_add_emod ((base.val : Int) + x) (n : Int)
    have hd2 := Int.mul_ediv_add_emod ((base.val : Int) + y) (n : Int)
    change (n : Int) * q1 + ((base.val : Int) + x) % (n : Int) = (base.val : Int) + x at hd1
    change (n : Int) * q2 + ((base.val : Int) + y) % (n : Int) = (base.val : Int) + y at hd2
    have hdiff : x - y = (n : Int) * (q1 - q2) := by rw [Int.mul_sub]; omega
    by_cases hq : q1 = q2
    . rw [hq, Int.sub_self, Int.mul_zero] at hdiff; omega
    . by_cases hlt : q1 < q2
      . have h1 := Int.mul_le_mul_of_nonneg_left (by omega : 1 <= q2 - q1) (by omega : (0 : Int) <= (n : Int))
        rw [Int.mul_sub] at h1; omega
      . have h1 := Int.mul_le_mul_of_nonneg_left (by omega : 1 <= q1 - q2) (by omega : (0 : Int) <= (n : Int))
        omega
  . intro heq; rw [heq]

private theorem ringProj_of_off (n : Nat) (hn : 0 < n) (base p : Fin n) :
    ringProj n hn base (((p.val + n - base.val) % n : Nat) : Int) = p := by
  apply Fin.ext
  have hnn := Int.emod_nonneg ((base.val : Int) + (((p.val + n - base.val) % n : Nat) : Int))
    (by omega : Not ((n : Int) = 0))
  change Int.toNat (((base.val : Int) + (((p.val + n - base.val) % n : Nat) : Int)) % (n : Int)) = p.val
  have heq : (((base.val : Int) + (((p.val + n - base.val) % n : Nat) : Int)) % (n : Int)) = (p.val : Int) := by
    rw [show (base.val : Int) + (((p.val + n - base.val) % n : Nat) : Int) =
      ((base.val + (p.val + n - base.val) % n : Nat) : Int) by omega]
    rw [<- Int.natCast_emod, Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
    have hb := base.isLt
    rw [show base.val + (p.val + n - base.val) = p.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  rw [heq]; simp

private theorem viewAt_ringProj_eq {Col : Type} [DecidableEq Col] {n phi R B g : Nat}
    (hn : 0 < n) (base : Fin n) (hB : 1 <= B) (hgap : 2 * B + phi <= g)
    (pos : Fin R -> Int) (col : Fin R -> Col)
    (hlo : forall i, -((B - 1 : Nat) : Int) <= pos i)
    (hhi : forall i, pos i <= (n : Int) - (g : Int) + ((B - 1 : Nat) : Int))
    (r : Fin R) (d : Bool) :
    viewAt (ringTrack n hn) phi R (fun i => ringProj n hn base (pos i)) col r d =
      viewAt lineTrack phi R pos col r d := by
  have hcount : forall z : Int,
      (forall i, -(n : Int) < pos i - z /\ pos i - z < (n : Int)) ->
      countAt R (fun i => ringProj n hn base (pos i)) col (ringProj n hn base z) =
        countAt R pos col z := by
    intro z hz; funext c
    suffices h : forall (k : Nat) (hk : k <= R),
        countAtAux R (fun i => ringProj n hn base (pos i)) col (ringProj n hn base z) c k hk =
          countAtAux R pos col z c k hk from h R (Nat.le_refl R)
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; simp only [countAtAux]; rw [ih (Nat.le_of_succ_le hk)]
      have hiff := ringProj_eq_iff n hn base (pos (Fin.mk k hk)) z (hz _).1 (hz _).2
      by_cases hp : pos (Fin.mk k hk) = z /\ col (Fin.mk k hk) = c
      . rw [ite_eq_left hp, ite_eq_left (And.intro (hiff.mpr hp.1) hp.2)]
      . rw [ite_eq_right hp, ite_eq_right (fun h => hp (And.intro (hiff.mp h.1) h.2))]
  have hnbr : forall (dir : Bool) (k : Fin phi),
      countAt R (fun i => ringProj n hn base (pos i)) col
        (walk (ringTrack n hn) (ringProj n hn base (pos r)) dir (k.val + 1)) =
      countAt R pos col (walk lineTrack (pos r) dir (k.val + 1)) := by
    intro dir k; rw [ringProj_walk]
    refine hcount _ (fun i => ?_)
    have h1 : -((B - 1 : Nat) : Int) <= (pos i : Int) := hlo i
    have h2 : (pos i : Int) <= (n : Int) - (g : Int) + ((B - 1 : Nat) : Int) := hhi i
    have h3 : -((B - 1 : Nat) : Int) <= (pos r : Int) := hlo r
    have h4 : (pos r : Int) <= (n : Int) - (g : Int) + ((B - 1 : Nat) : Int) := hhi r
    have hk_le : (k.val : Int) + 1 <= (phi : Int) := by have := k.isLt; omega
    cases dir
    . rw [lineWalk_false]; omega
    . rw [lineWalk_true]; omega
  dsimp only [viewAt]
  have hh : countAt R (fun i => ringProj n hn base (pos i)) col (ringProj n hn base (pos r)) =
      countAt R pos col (pos r) :=
    hcount (pos r) (fun i => by have h1 := hlo i; have h2 := hhi i; have h3 := hlo r; have h4 := hhi r; omega)
  rw [hh]; congr 1
  . funext k; exact hnbr (!d) k
  . funext k; exact hnbr d k

private theorem moveOutcome_ringProj {n : Nat} (hn : 0 < n) (base : Fin n) {Col : Type} {phi : Nat}
    {p p' : Int} {dir : Bool} {v : View Col phi} {mv : MoveDir}
    (hm : MoveOutcome lineTrack p dir v mv p') :
    MoveOutcome (ringTrack n hn) (ringProj n hn base p) dir v mv (ringProj n hn base p') := by
  cases mv with
  | stay => rw [MoveOutcome] at hm |-; rw [hm]
  | fwd =>
    cases hm with
    | inl hl => cases hl.2 with | intro b hb => left; refine And.intro hl.1 (Exists.intro b ?_); rw [hb, ringProj_move]
    | inr hr => right; refine And.intro hr.1 ?_; rw [hr.2, ringProj_move]
  | bwd =>
    cases hm with
    | inl hl => cases hl.2 with | intro b hb => left; refine And.intro hl.1 (Exists.intro b ?_); rw [hb, ringProj_move]
    | inr hr => right; refine And.intro hr.1 ?_; rw [hr.2, ringProj_move]

/-- **Ring-to-Line Lifting:** If `R` robots with visibility `phi` under model `m` and at most `f`
crashes satisfy an `ExactRobotLineBound` of at most `B` visited line nodes, then on any ring of size
`n >= R * (2 * B + phi + 1)` (`0 < n`), no algorithm can solve perpetual exploration from all
initial configurations. -/
theorem ring_impossibility_of_line_bound (m : ExecModel) (n phi R f B : Nat)
    (hn : 0 < n) (hbig : R * (2 * B + phi + 1) <= n)
    (hbound : ExactRobotLineBound m phi R f B)
    {Col : Type} [DecidableEq Col] (alg : Algo Col phi)
    (cfg0 : Config (ringTrack n hn) Col phi R) :
    Not (SolvesFrom (ringTrack n hn) m alg f cfg0) := by
  intro hsol; have hnc0 := hsol.1; have hph0 := hsol.2.1; have hperp := hsol.2.2
  by_cases hR0 : R = 0
  . subst hR0
    have hfair0 : FairModelExec (ringTrack n hn) m alg f cfg0 (fun _ => cfg0.pos) := by
      have hcb : numCrashed cfg0 <= f := by simp [numCrashed, numCrashedAux]
      cases m with
      | fsync => exact Exists.intro (FairFsyncExec.mk (fun _ => cfg0) rfl fun _ =>
          SsyncStep.mk (fun r => r.elim0) (fun r => r.elim0) hcb
            (fun h => h.choose.elim0) (fun r => r.elim0)) (fun _ => rfl)
      | ssync => exact Exists.intro (FairSsyncExec.mk (fun _ => cfg0) (fun _ r => r.elim0) rfl (fun _ =>
          SsyncStep.mk (fun r => r.elim0) (fun r => r.elim0) hcb
            (fun h => h.choose.elim0) (fun r => r.elim0)) (fun r => r.elim0)) (fun _ => rfl)
      | async => exact Exists.intro (FairAsyncExec.mk (fun _ => cfg0) (fun _ r => r.elim0) rfl (fun _ =>
          AsyncStep.mk (fun r => r.elim0) hcb (fun h => h.choose.elim0) (fun r => r.elim0))
          (fun r => r.elim0)) (fun _ => rfl)
    cases hperp _ hfair0 (Fin.mk 0 hn) 0 with | intro _ ht => exact ht.2.choose.elim0
  . have hRpos : 1 <= R := by omega
    cases exists_ring_gap hn hRpos (by omega) hbig cfg0.pos with | intro base hbg =>
    cases hbg with | intro g hg =>
    let pos0L : Fin R -> Int := fun r => (((cfg0.pos r).val + n - base.val) % n : Nat)
    let cfgL0 : Config lineTrack Col phi R :=
      { pos := pos0L, col := cfg0.col, crashed := cfg0.crashed, phase := cfg0.phase,
        snapDir := cfg0.snapDir, snapView := cfg0.snapView, nextCol := cfg0.nextCol, nextMove := cfg0.nextMove }
    cases hbound alg cfgL0 hnc0 hph0 with | intro posAt hline =>
    have hdist := boundedVisitedLine_dist m hline.1 hline.2
    have hB : 1 <= B := by
      cases hline.2 with | intro nodes hnds =>
      have hm := hnds.2 0 (Fin.mk 0 hRpos)
      cases nodes with | nil => cases hm | cons _ _ => simp only [List.length_cons] at hnds; omega
    have h0_eq : forall r, posAt 0 r = pos0L r := fun r => by
      cases m <;> cases hline.1 with | intro e he => rw [he 0, e.init]
    have hlo : forall t r, -(B : Int) + 1 <= (posAt t r : Int) := fun t r => by
      have hd := hdist t r; dsimp only [lineDist] at hd; rw [h0_eq r] at hd
      have hp0 : (0 : Int) <= pos0L r := Int.natCast_nonneg _; omega
    have hhi : forall t r, (posAt t r : Int) <= (n : Int) - (g : Int) + (B : Int) - 1 := fun t r => by
      have hd := hdist t r; dsimp only [lineDist] at hd; rw [h0_eq r] at hd
      have hle : (((cfg0.pos r).val + n - base.val) % n : Nat) <= n - g := hg.2.2 r
      have hg_le : g <= n := hg.2.1
      have hp_ub : pos0L r <= (n : Int) - (g : Int) := by
        dsimp only [pos0L]; rw [<- Int.natCast_sub hg_le]; exact Int.ofNat_le.mpr hle
      have hp0 : (posAt t r : Int) <= pos0L r + (B : Int) - 1 := Int.sub_nonneg.mp (by omega)
      exact Int.le_trans hp0 (Int.sub_le_sub_right (Int.add_le_add_right hp_ub (B : Int)) 1)
    let projCfg (c : Config lineTrack Col phi R) : Config (ringTrack n hn) Col phi R :=
      { pos := fun r => ringProj n hn base (c.pos r), col := c.col, crashed := c.crashed,
        phase := c.phase, snapDir := c.snapDir, snapView := c.snapView,
        nextCol := c.nextCol, nextMove := c.nextMove }
    have hproj0 : projCfg cfgL0 = cfg0 := by
      cases cfg0 with | mk p c cr ph sd sv nc nm =>
      dsimp only [projCfg, cfgL0]; congr 1; funext r; exact ringProj_of_off n hn base (p r)
    have hfair_ring : FairModelExec (ringTrack n hn) m alg f cfg0
        (fun t r => ringProj n hn base (posAt t r)) := by
      have hlo' : forall t r, -((B - 1 : Nat) : Int) <= (posAt t r : Int) := fun t r => by have := hlo t r; omega
      have hhi' : forall t r, (posAt t r : Int) <= (n : Int) - (g : Int) + ((B - 1 : Nat) : Int) := fun t r =>
        Int.le_trans (hhi t r) (by
          rw [Int.add_sub_assoc]; exact Int.add_le_add_left (by omega : (B : Int) - 1 <= ((B - 1 : Nat) : Int)) _)
      cases m with
      | fsync =>
        cases hline.1 with | intro e he =>
        refine Exists.intro (FairFsyncExec.mk (fun t => projCfg (e.cfg t))
          (by rw [e.init, hproj0]) (fun t => ?_)) (fun t => funext fun r => by dsimp only; rw [he t])
        have hs := e.steps t
        refine SsyncStep.mk hs.all_look hs.crashed_mono hs.crashed_bound hs.act_nonempty (fun r => ?_)
        have hr := hs.step_rule r
        by_cases hskip : (e.cfg (t + 1)).crashed r = true \/ (fun _ : Fin R => true) r = false
        . rw [ite_eq_left hskip] at hr |-; exact And.intro (congrArg (ringProj n hn base) hr.1) hr.2
        . rw [ite_eq_right hskip] at hr |-; cases hr with | intro d hd =>
          refine Exists.intro d ?_
          rw [viewAt_ringProj_eq (B := B) (g := g) hn base hB (by omega) _ _
            (fun i => by rw [<- he t]; exact hlo' t i) (fun i => by rw [<- he t]; exact hhi' t i) r d]
          exact And.intro hd.1 (moveOutcome_ringProj hn base hd.2)
      | ssync =>
        cases hline.1 with | intro e he =>
        refine Exists.intro (FairSsyncExec.mk (fun t => projCfg (e.cfg t)) e.act
          (by rw [e.init, hproj0]) (fun t => ?_) e.fair)
          (fun t => funext fun r => by dsimp only; rw [he t])
        have hs := e.steps t
        refine SsyncStep.mk hs.all_look hs.crashed_mono hs.crashed_bound hs.act_nonempty (fun r => ?_)
        have hr := hs.step_rule r
        by_cases hskip : (e.cfg (t + 1)).crashed r = true \/ e.act t r = false
        . rw [ite_eq_left hskip] at hr |-; exact And.intro (congrArg (ringProj n hn base) hr.1) hr.2
        . rw [ite_eq_right hskip] at hr |-; cases hr with | intro d hd =>
          refine Exists.intro d ?_
          rw [viewAt_ringProj_eq (B := B) (g := g) hn base hB (by omega) _ _
            (fun i => by rw [<- he t]; exact hlo' t i) (fun i => by rw [<- he t]; exact hhi' t i) r d]
          exact And.intro hd.1 (moveOutcome_ringProj hn base hd.2)
      | async =>
        cases hline.1 with | intro e he =>
        refine Exists.intro (FairAsyncExec.mk (fun t => projCfg (e.cfg t)) e.act
          (by rw [e.init, hproj0]) (fun t => ?_) e.fair)
          (fun t => funext fun r => by dsimp only; rw [he t])
        have hs := e.steps t
        refine AsyncStep.mk hs.crashed_mono hs.crashed_bound hs.act_nonempty (fun r => ?_)
        have hr := hs.step_rule r
        by_cases hskip : (e.cfg (t + 1)).crashed r = true \/ e.act t r = false
        . rw [ite_eq_left hskip] at hr |-; exact And.intro (congrArg (ringProj n hn base) hr.1) hr.2
        . rw [ite_eq_right hskip] at hr |-
          cases hph : (e.cfg t).phase r with
          | look =>
            rw [hph] at hr; dsimp only at hr |-
            rw [viewAt_ringProj_eq (B := B) (g := g) hn base hB (by omega) _ _
              (fun i => by rw [<- he t]; exact hlo' t i) (fun i => by rw [<- he t]; exact hhi' t i) r _]
            exact And.intro (congrArg (ringProj n hn base) hr.1) hr.2
          | compute => rw [hph] at hr; dsimp only at hr |-; exact And.intro (congrArg (ringProj n hn base) hr.1) hr.2
          | move => rw [hph] at hr; dsimp only at hr |-; exact And.intro (moveOutcome_ringProj hn base hr.1) hr.2
    cases hperp _ hfair_ring (ringProj n hn base (- (B : Int))) 0 with | intro t ht =>
    cases ht.2 with | intro r hr =>
    have hlo_t := hlo t r
    have hhi_int : (0 : Int) <= (n : Int) - (g : Int) + (B : Int) - 1 - posAt t r := Int.sub_nonneg.mpr (hhi t r)
    have hg_ge : 2 * B + phi + 1 <= g := hg.1; have hg_le : g <= n := hg.2.1
    have hneg : (posAt t r : Int) - (-(B : Int)) = (B : Int) + (posAt t r : Int) := by
      rw [Int.sub_neg, Int.add_comm]
    have h1 : -(n : Int) < (B : Int) + (posAt t r : Int) := by omega
    have h2 : (B : Int) + (posAt t r : Int) < (n : Int) := by omega
    have hlt_n : -(n : Int) < (posAt t r : Int) - (-(B : Int)) /\
        (posAt t r : Int) - (-(B : Int)) < (n : Int) := by rw [hneg]; exact And.intro h1 h2
    have heq : (posAt t r : Int) = -(B : Int) :=
      (ringProj_eq_iff n hn base (posAt t r) (-(B : Int)) hlt_n.1 hlt_n.2).mp hr
    rw [heq] at hlo_t; omega

/-- **Corollary 16:** In `SSYNC` and `ASYNC`, for any visibility `phi` and crash budget `f`,
fewer than `2 * f + 2` robots cannot achieve perpetual exploration on sufficiently large rings
(`(2 * f + 1) * (2 * thm14Bound phi 2 2 f + phi + 1) <= n`). -/
theorem cor16_ssync_async_impossibility (m : ExecModel) (hm : m = .ssync \/ m = .async)
    (n phi R f : Nat) (hn : 0 < n)
    (hbig : (2 * f + 1) * (2 * thm14Bound phi 2 2 f + phi + 1) <= n)
    (hR : R < 2 * f + 2)
    {Col : Type} [DecidableEq Col] (alg : Algo Col phi)
    (cfg0 : Config (ringTrack n hn) Col phi R) :
    Not (SolvesFrom (ringTrack n hn) m alg f cfg0) := by
  have h0 : LineCrashBound m phi 2 0 2 := by
    intro R0 hR0; by_cases hz : R0 = 0
    . subst hz; exact exactRobotLineBound_mono (Nat.le_refl 0) (Nat.zero_le 2) (exactLineBound_zero m phi 0)
    . have h1 : R0 = 1 := by omega
      subst h1; exact exactLineBound_of_lem12 phi m
  exact ring_impossibility_of_line_bound m n phi R f (thm14Bound phi 2 2 f) hn
    (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : R <= 2 * f + 1)) hbig)
    (thm14_line_bound m hm phi 2 f 2 (Nat.le_refl 2) h0 R (by omega)) alg cfg0

/-- **Corollary 17:** In `SSYNC` and `ASYNC` with visibility `phi = 1`, fewer than `3 * f + 3`
robots cannot achieve perpetual exploration on sufficiently large rings
(`(3 * f + 2) * (2 * thm14Bound 1 3 5 f + 2) <= n`). -/
theorem cor17_phi1_ssync_async_impossibility (m : ExecModel) (hm : m = .ssync \/ m = .async)
    (n R f : Nat) (hn : 0 < n)
    (hbig : (3 * f + 2) * (2 * thm14Bound 1 3 5 f + 2) <= n)
    (hR : R < 3 * f + 3)
    {Col : Type} [DecidableEq Col] (alg : Algo Col 1)
    (cfg0 : Config (ringTrack n hn) Col 1 R) :
    Not (SolvesFrom (ringTrack n hn) m alg f cfg0) := by
  have h0 : LineCrashBound m 1 3 0 5 := by
    intro R0 hR0; by_cases hz : R0 = 0
    . subst hz; exact exactRobotLineBound_mono (Nat.le_refl 0) (Nat.zero_le 5) (exactLineBound_zero m 1 0)
    . by_cases h1 : R0 = 1
      . subst h1; exact exactRobotLineBound_mono (Nat.le_refl 0) (by omega : 2 <= 5) (exactLineBound_of_lem12 1 m)
      . have h2 : R0 = 2 := by omega
        subst h2; exact exactLineBound_of_lem13 m hm
  exact ring_impossibility_of_line_bound m n 1 R f (thm14Bound 1 3 5 f) hn
    (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : R <= 3 * f + 2)) hbig)
    (thm14_line_bound m hm 1 3 f 5 (by omega) h0 R (by omega)) alg cfg0

end PNP.OoshitaKE25
