/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.OoshitaKE25RingModelCore
import PNP.OoshitaKE25FaultTolerantExplorationTheorem

/-!
# Crash-Tolerant Ring Exploration: Tight Multi-Robot Bounds in `SSYNC` and `ASYNC`

This module proves the tight multi-robot possibility and impossibility bounds in `SSYNC` and `ASYNC`
for:
- Fukuhito Ooshita, Naoki Kitamura, Ryota Eguchi, Michiko Inoue, Hirotsugu Kakugawa, Sayaka Kamei,
  Masahiro Shibata, and Yuichi Sudo, *"Crash-Tolerant Perpetual Exploration with Myopic Luminous
  Robots on Rings"*, *OPODIS 2024*, LIPIcs Vol. 324, Art. 12, pp. 12:1-12:16
  (`doi:10.4230/LIPIcs.OPODIS.2024.12`).

## Main Contents

1. **Asynchronous Stage Machinery and Group Lifting (Section 1):**
   - Ring walk distinctness lemmas for `3 <= n`, `4 <= n`, and `5 <= n`, `Fin 2` / `Fin 3` multiset
     counting utilities, the five-phase asynchronous single-mover progress framework (`IdleOk`,
     `ActiveStage`, `fair_wait_act`), and the self-contained group-partitioning lift
     `groupLift_async` over `Prod (Fin (f + 1)) ColA`.
2. **Self-Contained `Theorem 11` in `ASYNC` and `SSYNC` (Section 2):**
   - `base3r2c`: a 3-robot, 2-color algorithm for `phi = 1` and `3 <= n`, verified directly across
     all asynchronous Look/Compute/Move interleavings (`base3r2c_solves_async`).
   - `base2r2c`: a 2-robot, 2-color algorithm for `2 <= phi` and `5 <= n`, verified directly across
     all asynchronous Look/Compute/Move interleavings (`base2r2c_solves_async`).
   - `thm11_phi1_async` / `thm11_phi1_ssync` (`3 * f + 3` robots, `2 * f + 2` colors) and
     `thm11_phi_ge2_async` / `thm11_phi_ge2_ssync` (`2 * f + 2` robots, `2 * f + 2` colors).
-/

set_option autoImplicit false

namespace PNP.OoshitaKE25

/-! ## Section 1: Asynchronous Helper Infrastructure and Group Lifting -/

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

private theorem noDup_filter' {alpha : Type} (q : alpha -> Bool) (xs : List alpha)
    (hnd : NoDup xs) : NoDup (xs.filter q) := by
  induction hnd with
  | nil => exact NoDup.nil
  | @cons x xs hnot _ ih =>
    simp only [List.filter_cons]
    cases q x with
    | true => exact NoDup.cons (fun hm => hnot (List.mem_filter.mp hm).1) ih
    | false => exact ih

private theorem ringWalk_true_inj_lt (n : Nat) (hn : 0 < n) (p : Fin n) (a b : Nat)
    (ha : a < n) (hb : b < n) :
    walk (ringTrack n hn) p true a = walk (ringTrack n hn) p true b -> a = b := by
  intro heq
  have hv := congrArg Fin.val heq
  change (walk (ringTrack n hn) p true a).val = (walk (ringTrack n hn) p true b).val at hv
  rw [ringWalk_true n hn, ringWalk_true n hn] at hv
  have hp := p.isLt
  by_cases h1 : p.val + a < n <;> by_cases h2 : p.val + b < n
  . rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  . have hsub : p.val + b = n + (p.val + b - n) := by omega
    rw [Nat.mod_eq_of_lt h1, hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  . have hsub : p.val + a = n + (p.val + a - n) := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
  . have hsub1 : p.val + a = n + (p.val + a - n) := by omega
    have hsub2 : p.val + b = n + (p.val + b - n) := by omega
    rw [hsub1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
      hsub2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega

private theorem ringWalk_false_eq_true (n : Nat) (hn : 0 < n) (p : Fin n) (k : Nat) (hk : k <= n) :
    walk (ringTrack n hn) p false k = walk (ringTrack n hn) p true (n - k) := by
  apply Fin.ext
  change (walk (ringTrack n hn) p false k).val = (walk (ringTrack n hn) p true (n - k)).val
  rw [ringWalk_false n hn, ringWalk_true n hn]
  by_cases hk0 : k = 0
  . subst hk0; simp
  . by_cases hkn : k = n
    . subst hkn; simp
    . rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne hk hkn)]

private theorem ringWalk_ne_self_3 {n : Nat} (hn : 3 <= n) (p : Fin n) (d : Bool) :
    Not (walk (ringTrack n (by omega)) p d 1 = p) := by
  intro h; cases d
  . rw [ringWalk_false_eq_true n (by omega) p 1 (by omega)] at h
    have heq := ringWalk_true_inj_lt n (by omega) p (n - 1) 0 (by omega) (by omega) h; omega
  . have heq := ringWalk_true_inj_lt n (by omega) p 1 0 (by omega) (by omega) h; omega

private theorem ringWalk_true_ne_false_3 {n : Nat} (hn : 3 <= n) (p : Fin n) (d : Bool) :
    Not (walk (ringTrack n (by omega)) p d 1 = walk (ringTrack n (by omega)) p (!d) 1) := by
  intro h; cases d
  . rw [Bool.not_false, ringWalk_false_eq_true n (by omega) p 1 (by omega)] at h
    have heq := ringWalk_true_inj_lt n (by omega) p (n - 1) 1 (by omega) (by omega) h; omega
  . rw [Bool.not_true, ringWalk_false_eq_true n (by omega) p 1 (by omega)] at h
    have heq := ringWalk_true_inj_lt n (by omega) p 1 (n - 1) (by omega) (by omega) h; omega

private theorem ringWalk_two_ne_self_3 {n : Nat} (hn : 3 <= n) (p : Fin n) (d : Bool) :
    Not (walk (ringTrack n (by omega)) p d 2 = p) := by
  intro h; cases d
  . rw [ringWalk_false_eq_true n (by omega) p 2 (by omega)] at h
    have heq := ringWalk_true_inj_lt n (by omega) p (n - 2) 0 (by omega) (by omega) h; omega
  . have heq := ringWalk_true_inj_lt n (by omega) p 2 0 (by omega) (by omega) h; omega

private theorem ringWalk_two_ne_one_3 {n : Nat} (hn : 3 <= n) (p : Fin n) (d : Bool) :
    Not (walk (ringTrack n (by omega)) p d 2 = walk (ringTrack n (by omega)) p d 1) := by
  intro h; cases d
  . rw [ringWalk_false_eq_true n (by omega) p 2 (by omega),
      ringWalk_false_eq_true n (by omega) p 1 (by omega)] at h
    have heq := ringWalk_true_inj_lt n (by omega) p (n - 2) (n - 1) (by omega) (by omega) h; omega
  . have heq := ringWalk_true_inj_lt n (by omega) p 2 1 (by omega) (by omega) h; omega

private theorem ringWalk_two_eq_opp_n3 (p : Fin 3) (d : Bool) :
    walk (ringTrack 3 (by omega)) p d 2 = walk (ringTrack 3 (by omega)) p (!d) 1 := by
  cases d
  . rw [Bool.not_false, ringWalk_false_eq_true 3 (by omega) p 2 (by omega)]
  . rw [Bool.not_true, ringWalk_false_eq_true 3 (by omega) p 1 (by omega)]

private theorem ringWalk_two_ne_opp_4 {n : Nat} (hn : 4 <= n) (p : Fin n) (d : Bool) :
    Not (walk (ringTrack n (by omega)) p d 2 = walk (ringTrack n (by omega)) p (!d) 1) := by
  intro h; cases d
  . rw [Bool.not_false, ringWalk_false_eq_true n (by omega) p 2 (by omega)] at h
    have heq := ringWalk_true_inj_lt n (by omega) p (n - 2) 1 (by omega) (by omega) h; omega
  . rw [Bool.not_true, ringWalk_false_eq_true n (by omega) p 1 (by omega)] at h
    have heq := ringWalk_true_inj_lt n (by omega) p 2 (n - 1) (by omega) (by omega) h; omega

private theorem ringWalk_two_ne_opp2_5 {n : Nat} (hn : 5 <= n) (p : Fin n) (d : Bool) :
    Not (walk (ringTrack n (by omega)) p d 2 = walk (ringTrack n (by omega)) p (!d) 2) := by
  intro h; cases d
  . rw [Bool.not_false, ringWalk_false_eq_true n (by omega) p 2 (by omega)] at h
    have heq := ringWalk_true_inj_lt n (by omega) p (n - 2) 2 (by omega) (by omega) h; omega
  . rw [Bool.not_true, ringWalk_false_eq_true n (by omega) p 2 (by omega)] at h
    have heq := ringWalk_true_inj_lt n (by omega) p 2 (n - 2) (by omega) (by omega) h; omega

private theorem ringWalk_three_ne_self_5 {n : Nat} (hn : 5 <= n) (p : Fin n) (d : Bool) :
    Not (walk (ringTrack n (by omega)) p d 3 = p) := by
  intro h; cases d
  . rw [ringWalk_false_eq_true n (by omega) p 3 (by omega)] at h
    have heq := ringWalk_true_inj_lt n (by omega) p (n - 3) 0 (by omega) (by omega) h; omega
  . have heq := ringWalk_true_inj_lt n (by omega) p 3 0 (by omega) (by omega) h; omega

private theorem ringWalk_cancel_step {n : Nat} (hn : 0 < n) (p : Fin n) (d : Bool) :
    walk (ringTrack n hn) (walk (ringTrack n hn) p d 1) (!d) 1 = p := by
  cases d
  . exact (ringTrack n hn).move_false_true p
  . exact (ringTrack n hn).move_true_false p

private theorem algo_decide_rev_stay {Col : Type} {phi : Nat} (alg : Algo Col phi)
    (v : View Col phi) (c : Col) (hstay : alg.decide v = (c, .stay)) :
    alg.decide v.rev = (c, .stay) := by
  by_cases hsym : v.left = v.right
  . have hrev : v.rev = v := by
      cases v with | mk sc he le ri => simp only [View.rev]; simp only at hsym; rw [hsym]
    rw [hrev]; exact hstay
  . have heq := alg.equivariant v
    exact Prod.ext (by rw [<- heq.1, hstay]) (by rw [heq.2 hsym, hstay, MoveDir.flip])

private theorem eval_active_both {Col : Type} [DecidableEq Col] {phi R : Nat}
    (T : Track) (alg : Algo Col phi) (pos : Fin R -> T.Pos) (col : Fin R -> Col)
    (r : Fin R) (d : Bool) (pDst : T.Pos) (cDst : Col)
    (hd : let v := viewAt T phi R pos col r d
      (alg.decide v).1 = cDst /\ forall p', MoveOutcome T (pos r) d v (alg.decide v).2 p' -> p' = pDst) :
    forall dir : Bool,
      let v := viewAt T phi R pos col r dir
      (alg.decide v).1 = cDst /\ forall p', MoveOutcome T (pos r) dir v (alg.decide v).2 p' -> p' = pDst := by
  intro dir
  by_cases hdir : dir = d
  . subst hdir; exact hd
  . have hnd : dir = !d := by cases dir <;> cases d <;> simp_all
    subst hnd
    have hrev := viewAt_rev T phi R pos col r d
    refine And.intro (by rw [<- hrev, <- (alg.equivariant (viewAt T phi R pos col r d)).1]; exact hd.1) ?_
    intro p' hm; rw [<- hrev] at hm
    exact hd.2 p' (moveOutcome_rev alg (pos r) d (viewAt T phi R pos col r d) p' hm)

private theorem eval_idle_both {Col : Type} [DecidableEq Col] {phi R : Nat}
    (T : Track) (alg : Algo Col phi) (pos : Fin R -> T.Pos) (col : Fin R -> Col)
    (r : Fin R) (d : Bool) (cExp : Col)
    (hd : alg.decide (viewAt T phi R pos col r d) = (cExp, .stay)) :
    forall dir : Bool, alg.decide (viewAt T phi R pos col r dir) = (cExp, .stay) := by
  intro dir
  by_cases hdir : dir = d
  . subst hdir; exact hd
  . have hnd : dir = !d := by cases dir <;> cases d <;> simp_all
    subst hnd; rw [<- viewAt_rev]; exact algo_decide_rev_stay alg _ cExp hd

private theorem countAt_fin2 {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    (pos : Fin 2 -> Pos) (col : Fin 2 -> Col) (q : Pos) (c : Col) :
    countAt 2 pos col q c =
      (if pos 0 = q /\ col 0 = c then 1 else 0) +
      (if pos 1 = q /\ col 1 = c then 1 else 0) := by
  by_cases h0 : pos 0 = q /\ col 0 = c <;> by_cases h1 : pos 1 = q /\ col 1 = c <;>
    simp [countAt, countAtAux, h0, h1]

private theorem countAt_fin3 {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    (pos : Fin 3 -> Pos) (col : Fin 3 -> Col) (q : Pos) (c : Col) :
    countAt 3 pos col q c =
      (if pos 0 = q /\ col 0 = c then 1 else 0) +
      (if pos 1 = q /\ col 1 = c then 1 else 0) +
      (if pos 2 = q /\ col 2 = c then 1 else 0) := by
  by_cases h0 : pos 0 = q /\ col 0 = c <;> by_cases h1 : pos 1 = q /\ col 1 = c <;>
    by_cases h2 : pos 2 = q /\ col 2 = c <;> simp [countAt, countAtAux, h0, h1, h2]

private theorem countAt_fin3_perm {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    (a b c : Fin 3) (hab : Not (a = b)) (hac : Not (a = c)) (hbc : Not (b = c))
    (pos : Fin 3 -> Pos) (col : Fin 3 -> Col) (q : Pos) (x : Col) :
    countAt 3 pos col q x =
      (if pos a = q /\ col a = x then 1 else 0) +
      (if pos b = q /\ col b = x then 1 else 0) +
      (if pos c = q /\ col c = x then 1 else 0) := by
  rw [countAt_fin3]
  have hpart : forall r : Fin 3, r = a \/ r = b \/ r = c := fun r => by omega
  rcases hpart 0 with h0 | h0 | h0 <;> rcases hpart 1 with h1 | h1 | h1 <;>
    rcases hpart 2 with h2 | h2 | h2 <;>
    first | (exfalso; have e : (0 : Fin 3) = 1 := h0.trans h1.symm; cases e) |
            (exfalso; have e : (0 : Fin 3) = 2 := h0.trans h2.symm; cases e) |
            (exfalso; have e : (1 : Fin 3) = 2 := h1.trans h2.symm; cases e) |
            (exfalso; apply hab; exact h0.symm.trans h1) |
            (exfalso; apply hab; exact h1.symm.trans h0) |
            (exfalso; apply hab; exact h0.symm.trans h2) |
            (exfalso; apply hab; exact h2.symm.trans h0) |
            (exfalso; apply hab; exact h1.symm.trans h2) |
            (exfalso; apply hab; exact h2.symm.trans h1) |
            (exfalso; apply hac; exact h0.symm.trans h1) |
            (exfalso; apply hac; exact h1.symm.trans h0) |
            (exfalso; apply hac; exact h0.symm.trans h2) |
            (exfalso; apply hac; exact h2.symm.trans h0) |
            (exfalso; apply hac; exact h1.symm.trans h2) |
            (exfalso; apply hac; exact h2.symm.trans h1) |
            (exfalso; apply hbc; exact h0.symm.trans h1) |
            (exfalso; apply hbc; exact h1.symm.trans h0) |
            (exfalso; apply hbc; exact h0.symm.trans h2) |
            (exfalso; apply hbc; exact h2.symm.trans h0) |
            (exfalso; apply hbc; exact h1.symm.trans h2) |
            (exfalso; apply hbc; exact h2.symm.trans h1) |
            (rw [h0, h1, h2]; try simp [Nat.add_left_comm, Nat.add_comm])

/-- Asynchronous invariant for an idle robot `q` whose queued color and motion (if any) stay at
`(expCol, MoveDir.stay)`. -/
def IdleOk {T : Track} {Col : Type} {phi R : Nat} (alg : Algo Col phi)
    (cfg : Config T Col phi R) (q : Fin R) (expCol : Col) : Prop :=
  cfg.col q = expCol /\
  match cfg.phase q with
  | .look => True
  | .compute => alg.decide (cfg.snapView q) = (expCol, .stay)
  | .move => cfg.nextCol q = expCol /\ cfg.nextMove q = .stay

private theorem idleOk_step {T : Track} {Col : Type} [DecidableEq Col] {phi R f : Nat}
    {alg : Algo Col phi} {act : Fin R -> Bool} {cfg cfg' : Config T Col phi R}
    {q : Fin R} {expCol : Col}
    (hidle : IdleOk alg cfg q expCol) (hstep : AsyncStep T alg f act cfg cfg')
    (hstay : forall d : Bool, alg.decide (viewAt T phi R cfg.pos cfg.col q d) = (expCol, .stay)) :
    IdleOk alg cfg' q expCol /\ cfg'.pos q = cfg.pos q := by
  have hrule := hstep.step_rule q
  by_cases hskip : cfg'.crashed q = true \/ act q = false
  . rw [ite_eq_left hskip] at hrule
    refine And.intro (And.intro (hrule.2.1.trans hidle.1) ?_) hrule.1
    rw [hrule.2.2.1, hrule.2.2.2.2.1, hrule.2.2.2.2.2.1, hrule.2.2.2.2.2.2]; exact hidle.2
  . rw [ite_eq_right hskip] at hrule
    cases hqph : cfg.phase q with
    | look =>
      rw [hqph] at hrule
      refine And.intro (And.intro (hrule.2.1.trans hidle.1) ?_) hrule.1
      rw [hrule.2.2.1, hrule.2.2.2.1]; exact hstay (cfg'.snapDir q)
    | compute =>
      rw [hqph] at hrule
      have hd := hidle.2; rw [hqph] at hd
      have hres1 : (alg.decide (cfg.snapView q)).1 = expCol := by rw [hd]
      have hres2 : (alg.decide (cfg.snapView q)).2 = .stay := by rw [hd]
      refine And.intro (And.intro (hrule.2.1.trans hres1) ?_) hrule.1
      rw [hrule.2.2.1]
      exact And.intro (hrule.2.2.2.2.2.1.trans hres1) (hrule.2.2.2.2.2.2.trans hres2)
    | move =>
      rw [hqph] at hrule
      have hd := hidle.2; rw [hqph] at hd
      have hmv := hrule.1; rw [hd.2, MoveOutcome] at hmv
      refine And.intro (And.intro (hrule.2.1.trans hidle.1) ?_) hmv
      rw [hrule.2.2.1]; trivial

/-- Five-step asynchronous execution stage (`0 <= k <= 4`) for a single active robot `a`
draining any prior `.stay` cycle (`k = 4, 3`), capturing its move snapshot (`k = 2 -> 1`),
updating color to `cDst` (`k = 1 -> 0`), and completing its move to `pDst` (`k = 0`). -/
def ActiveStage {T : Track} {Col : Type} {phi R : Nat} (alg : Algo Col phi)
    (cfg : Config T Col phi R) (a : Fin R)
    (pSrc pDst : T.Pos) (cSrc cDst : Col) (k : Nat) : Prop :=
  cfg.pos a = pSrc /\
  match k with
  | 0 => cfg.phase a = .move /\ cfg.col a = cDst /\ cfg.nextCol a = cDst /\
         forall p', MoveOutcome T pSrc (cfg.snapDir a) (cfg.snapView a) (cfg.nextMove a) p' -> p' = pDst
  | 1 => cfg.phase a = .compute /\ cfg.col a = cSrc /\
         (alg.decide (cfg.snapView a)).1 = cDst /\
         forall p', MoveOutcome T pSrc (cfg.snapDir a) (cfg.snapView a)
           (alg.decide (cfg.snapView a)).2 p' -> p' = pDst
  | 2 => cfg.phase a = .look /\ cfg.col a = cSrc
  | 3 => cfg.phase a = .move /\ cfg.col a = cSrc /\ cfg.nextCol a = cSrc /\ cfg.nextMove a = .stay
  | 4 => cfg.phase a = .compute /\ cfg.col a = cSrc /\ alg.decide (cfg.snapView a) = (cSrc, .stay)
  | _ + 5 => False

private theorem activeStage_of_idleOk {T : Track} {Col : Type} {phi R : Nat} {alg : Algo Col phi}
    {cfg : Config T Col phi R} {a : Fin R} {pSrc pDst : T.Pos} {cSrc cDst : Col}
    (hpos : cfg.pos a = pSrc) (hidle : IdleOk alg cfg a cSrc) :
    exists k, k <= 4 /\ ActiveStage alg cfg a pSrc pDst cSrc cDst k := by
  have hd := hidle.2
  cases hph : cfg.phase a with
  | look => exact Exists.intro 2 (And.intro (by omega) (And.intro hpos (And.intro hph hidle.1)))
  | compute =>
    rw [hph] at hd
    exact Exists.intro 4 (And.intro (by omega) (And.intro hpos (And.intro hph (And.intro hidle.1 hd))))
  | move =>
    rw [hph] at hd
    exact Exists.intro 3 (And.intro (by omega) (And.intro hpos (And.intro hph (And.intro hidle.1 hd))))

private theorem activeStage_col_le4 {T : Track} {Col : Type} {phi R : Nat} {alg : Algo Col phi}
    {cfg : Config T Col phi R} {a : Fin R} {pSrc pDst : T.Pos} {cSrc cDst : Col} {k : Nat}
    (hst : ActiveStage alg cfg a pSrc pDst cSrc cDst k) :
    k <= 4 /\ (1 <= k -> cfg.col a = cSrc) /\ (k = 0 -> cfg.col a = cDst) := by
  cases hst with | intro _ hbody =>
  match k with
  | 0 => exact And.intro (by omega) (And.intro (fun h => by omega) (fun _ => hbody.2.1))
  | 1 => exact And.intro (by omega) (And.intro (fun _ => hbody.2.1) (fun h => by cases h))
  | 2 => exact And.intro (by omega) (And.intro (fun _ => hbody.2) (fun h => by cases h))
  | 3 => exact And.intro (by omega) (And.intro (fun _ => hbody.2.1) (fun h => by cases h))
  | 4 => exact And.intro (by omega) (And.intro (fun _ => hbody.2.1) (fun h => by cases h))
  | _ + 5 => exact False.elim hbody

private theorem activeStage_step {T : Track} {Col : Type} [DecidableEq Col] {phi R f : Nat}
    {alg : Algo Col phi} {act : Fin R -> Bool} {cfg cfg' : Config T Col phi R}
    {a : Fin R} {pSrc pDst : T.Pos} {cSrc cDst : Col} {k : Nat}
    (hst : ActiveStage alg cfg a pSrc pDst cSrc cDst k)
    (hstep : AsyncStep T alg f act cfg cfg') (hnc : cfg'.crashed a = false)
    (hfire : k = 2 -> forall d : Bool,
      let v := viewAt T phi R cfg.pos cfg.col a d
      (alg.decide v).1 = cDst /\
      forall p', MoveOutcome T pSrc d v (alg.decide v).2 p' -> p' = pDst) :
    (act a = false -> ActiveStage alg cfg' a pSrc pDst cSrc cDst k) /\
    (act a = true -> match k with
      | 0 => cfg'.pos a = pDst /\ cfg'.col a = cDst /\ cfg'.phase a = .look
      | k' + 1 => ActiveStage alg cfg' a pSrc pDst cSrc cDst k') := by
  have hrule := hstep.step_rule a
  constructor
  . intro hna
    rw [ite_eq_left (Or.inr hna)] at hrule
    cases hst with | intro hpa hbody =>
    refine And.intro (hrule.1.trans hpa) ?_
    match k with
    | 0 => rw [hrule.2.2.1, hrule.2.1, hrule.2.2.2.2.2.1, hrule.2.2.2.1, hrule.2.2.2.2.1,
        hrule.2.2.2.2.2.2]; exact hbody
    | 1 => rw [hrule.2.2.1, hrule.2.1, hrule.2.2.2.1, hrule.2.2.2.2.1]; exact hbody
    | 2 => rw [hrule.2.2.1, hrule.2.1]; exact hbody
    | 3 => rw [hrule.2.2.1, hrule.2.1, hrule.2.2.2.2.2.1, hrule.2.2.2.2.2.2]; exact hbody
    | 4 => rw [hrule.2.2.1, hrule.2.1, hrule.2.2.2.2.1]; exact hbody
    | _ + 5 => exact False.elim hbody
  . intro ha
    have hkeep : Not (cfg'.crashed a = true \/ act a = false) := fun hor =>
      match hor with
      | Or.inl hc => by rw [hc] at hnc; cases hnc
      | Or.inr hna => by rw [hna] at ha; cases ha
    rw [ite_eq_right hkeep] at hrule
    cases hst with | intro hpa hbody =>
    match k with
    | 0 =>
      rw [hbody.1] at hrule
      have hmv := hrule.1; rw [hpa] at hmv
      exact And.intro (hbody.2.2.2 (cfg'.pos a) hmv) (And.intro (hrule.2.1.trans hbody.2.1) hrule.2.2.1)
    | 1 =>
      rw [hbody.1] at hrule
      refine And.intro (hrule.1.trans hpa) (And.intro hrule.2.2.1
        (And.intro (hrule.2.1.trans hbody.2.2.1) (And.intro (hrule.2.2.2.2.2.1.trans hbody.2.2.1) ?_)))
      rw [hrule.2.2.2.1, hrule.2.2.2.2.1, hrule.2.2.2.2.2.2]; exact hbody.2.2.2
    | 2 =>
      rw [hbody.1] at hrule
      refine And.intro (hrule.1.trans hpa) (And.intro hrule.2.2.1 (And.intro (hrule.2.1.trans hbody.2) ?_))
      rw [hrule.2.2.2.1]; exact hfire rfl (cfg'.snapDir a)
    | 3 =>
      rw [hbody.1] at hrule
      have hmv := hrule.1; rw [hbody.2.2.2, MoveOutcome] at hmv
      exact And.intro (hmv.trans hpa) (And.intro hrule.2.2.1 (hrule.2.1.trans hbody.2.1))
    | 4 =>
      rw [hbody.1] at hrule
      have h1 : (alg.decide (cfg.snapView a)).1 = cSrc := by rw [hbody.2.2]
      have h2 : (alg.decide (cfg.snapView a)).2 = .stay := by rw [hbody.2.2]
      exact And.intro (hrule.1.trans hpa) (And.intro hrule.2.2.1
        (And.intro (hrule.2.1.trans h1) (And.intro (hrule.2.2.2.2.2.1.trans h1)
          (hrule.2.2.2.2.2.2.trans h2))))
    | _ + 5 => exact False.elim hbody

private theorem async_zero_crashed {T : Track} {Col : Type} [DecidableEq Col] {phi R : Nat}
    {alg : Algo Col phi} {act : Fin R -> Bool} {cfg cfg' : Config T Col phi R}
    (hstep : AsyncStep T alg 0 act cfg cfg') : forall r, cfg'.crashed r = false := by
  intro r
  have hbd := hstep.crashed_bound
  by_cases hct : cfg'.crashed r = true
  . exfalso
    have aux : forall (m : Nat) (hm : m <= R), r.val < m -> 1 <= numCrashedAux cfg'.crashed m hm := by
      intro m; induction m with
      | zero => intro _ h; omega
      | succ m ih =>
        intro hm hrm; simp only [numCrashedAux]
        by_cases heq : m = r.val
        . have hmr : Fin.mk m hm = r := Fin.ext heq
          have hcr : cfg'.crashed (Fin.mk m hm) = true := by rw [hmr]; exact hct
          rw [ite_eq_left hcr]; omega
        . have h1 := ih (Nat.le_of_succ_le hm) (by omega)
          by_cases hm2 : cfg'.crashed (Fin.mk m hm) = true
          . rw [ite_eq_left hm2]; omega
          . rw [ite_eq_right hm2]; exact h1
    have hge := aux R (Nat.le_refl R) r.isLt
    change numCrashedAux cfg'.crashed R (Nat.le_refl R) <= 0 at hbd
    omega
  . cases hb : cfg'.crashed r
    . rfl
    . exact absurd hb hct

private theorem fair_wait_act {T : Track} {Col : Type} [DecidableEq Col] {phi R : Nat}
    {alg : Algo Col phi} {cfg0 : Config T Col phi R}
    (e : FairAsyncExec T alg 0 cfg0) (r : Fin R)
    (P : Nat -> Config T Col phi R -> Prop) (Done : Config T Col phi R -> Prop)
    (hstep0 : forall t, P 0 (e.cfg t) ->
      (e.act t r = false -> P 0 (e.cfg (t + 1))) /\ (e.act t r = true -> Done (e.cfg (t + 1))))
    (hstepS : forall k t, P (k + 1) (e.cfg t) ->
      (e.act t r = false -> P (k + 1) (e.cfg (t + 1))) /\
      (e.act t r = true -> P k (e.cfg (t + 1)))) :
    forall k t0, P k (e.cfg t0) -> exists t1, t0 <= t1 /\ Done (e.cfg t1) := by
  have hfair : forall t0, exists t, t0 <= t /\ e.act t r = true := fun t0 => by
    cases e.fair r t0 with | intro t ht =>
    cases ht.2 with
    | inl ha => exact Exists.intro t (And.intro ht.1 ha)
    | inr hc => rw [async_zero_crashed (e.steps t) r] at hc; cases hc
  have wait1 : forall (Q Next : Config T Col phi R -> Prop)
      (hs : forall t, Q (e.cfg t) ->
        (e.act t r = false -> Q (e.cfg (t + 1))) /\ (e.act t r = true -> Next (e.cfg (t + 1))))
      (t0 : Nat), Q (e.cfg t0) -> exists t1, t0 <= t1 /\ Next (e.cfg t1) := by
    intro Q Next hs t0 hq
    let bound := Classical.choose (hfair t0)
    have hbound := Classical.choose_spec (hfair t0)
    let rec go (d t : Nat) (ht : t0 <= t) (hqt : Q (e.cfg t)) (hd : t + d = bound) :
        exists t1, t0 <= t1 /\ Next (e.cfg t1) :=
      if ha : e.act t r = true then
        Exists.intro (t + 1) (And.intro (by omega) ((hs t hqt).2 ha))
      else
        have hna : e.act t r = false := by
          cases hb : e.act t r
          . rfl
          . exact absurd hb ha
        match d with
        | 0 => False.elim (ha (by rw [show t = bound by omega]; exact hbound.2))
        | d' + 1 => go d' (t + 1) (by omega) ((hs t hqt).1 hna) (by omega)
    exact go (bound - t0) t0 (Nat.le_refl _) hq (by omega)
  intro k; induction k with
  | zero => intro t0 hp; exact wait1 (P 0) Done hstep0 t0 hp
  | succ k ih =>
    intro t0 hp
    cases wait1 (P (k + 1)) (P k) (hstepS k) t0 hp with | intro t' ht' =>
    cases ih t' ht'.2 with | intro t1 ht1 =>
    exact Exists.intro t1 (And.intro (Nat.le_trans ht'.1 ht1.1) ht1.2)

/-- Enumerates the `2 * f + 2` group-tagged colors in `Prod (Fin (f + 1)) Bool`. -/
def allGroupCols (f : Nat) : List (Prod (Fin (f + 1)) Bool) :=
  (allFin (f + 1)).flatMap fun g => [(g, false), (g, true)]

/-- Every color `(g, b)` in `Prod (Fin (f + 1)) Bool` appears in `allGroupCols f`. -/
theorem mem_allGroupCols (f : Nat) (c : Prod (Fin (f + 1)) Bool) :
    MemL c (allGroupCols f) := by
  dsimp only [allGroupCols]
  refine List.mem_flatMap.mpr (Exists.intro c.1 (And.intro (mem_allFin c.1) ?_))
  cases hb : c.2
  . exact List.mem_cons.mpr (Or.inl (Prod.ext rfl hb))
  . exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Prod.ext rfl hb))))

/-- `allGroupCols f` is duplicate-free. -/
theorem noDup_allGroupCols (f : Nat) : NoDup (allGroupCols f) := by
  dsimp only [allGroupCols]
  have aux : forall xs : List (Fin (f + 1)), NoDup xs ->
      NoDup (xs.flatMap fun g => [(g, false), (g, true)]) := by
    intro xs hnd; induction hnd with
    | nil => exact NoDup.nil
    | @cons g xs hnot _ ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      refine NoDup.cons ?_ (NoDup.cons ?_ ih)
      . intro hm; cases List.mem_cons.mp hm with
        | inl h => cases h
        | inr hm2 =>
          cases List.mem_flatMap.mp hm2 with | intro g' hg =>
          have hg_eq : g' = g := by
            cases List.mem_cons.mp hg.2 with
            | inl h1 => exact (congrArg Prod.fst h1).symm
            | inr h2 => cases List.mem_cons.mp h2 with
              | inl h1 => exact (congrArg Prod.fst h1).symm | inr h3 => cases h3
          rw [hg_eq] at hg; exact hnot hg.1
      . intro hm; cases List.mem_flatMap.mp hm with | intro g' hg =>
        have hg_eq : g' = g := by
          cases List.mem_cons.mp hg.2 with
          | inl h1 => exact (congrArg Prod.fst h1).symm
          | inr h2 => cases List.mem_cons.mp h2 with
            | inl h1 => exact (congrArg Prod.fst h1).symm | inr h3 => cases h3
        rw [hg_eq] at hg; exact hnot hg.1
  exact aux (allFin (f + 1)) (noDup_allFin' (f + 1))

/-- `allGroupCols f` has length `2 * f + 2`. -/
theorem length_allGroupCols (f : Nat) : (allGroupCols f).length = 2 * f + 2 := by
  dsimp only [allGroupCols]
  have aux : forall xs : List (Fin (f + 1)),
      (xs.flatMap fun g => [(g, false), (g, true)]).length = 2 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]; omega
  rw [aux, length_allFin]; omega

/-- Projects a group-tagged `View` onto group `g`. -/
def projectView {Col : Type} {f phi : Nat} (g : Fin (f + 1))
    (v : View (Prod (Fin (f + 1)) Col) phi) : View Col phi :=
  { selfCol := v.selfCol.2, here := fun c => v.here (g, c),
    left := fun k c => v.left k (g, c), right := fun k c => v.right k (g, c) }

/-- Lifts a base `View` into group `g` with zero multiplicities for other groups. -/
def liftView {Col : Type} {f phi : Nat} (g : Fin (f + 1)) (v : View Col phi) :
    View (Prod (Fin (f + 1)) Col) phi :=
  { selfCol := (g, v.selfCol), here := fun p => if p.1 = g then v.here p.2 else 0,
    left := fun k p => if p.1 = g then v.left k p.2 else 0,
    right := fun k p => if p.1 = g then v.right k p.2 else 0 }

private theorem projectView_liftView {Col : Type} {f phi : Nat} (g : Fin (f + 1))
    (v : View Col phi) : projectView g (liftView g v) = v := by
  cases v; simp [projectView, liftView]

private theorem projectView_rev {Col : Type} {f phi : Nat} (g : Fin (f + 1))
    (v : View (Prod (Fin (f + 1)) Col) phi) :
    projectView g v.rev = (projectView g v).rev := by
  cases v; rfl

/-- Lifts any base algorithm `baseAlg` whose symmetric views return `.stay` to `f + 1`
color-isolated groups in `Prod (Fin (f + 1)) Col`. -/
def groupAlgo {Col : Type} {phi : Nat} (f : Nat) (baseAlg : Algo Col phi)
    (hsym_stay : forall v, v.left = v.right -> (baseAlg.decide v).2 = .stay) :
    Algo (Prod (Fin (f + 1)) Col) phi where
  decide v :=
    let g := v.selfCol.1
    let res := baseAlg.decide (projectView g v)
    ((g, res.1), res.2)
  equivariant v := by
    dsimp only
    change ((v.selfCol.1, (baseAlg.decide (projectView v.selfCol.1 v)).1),
        (baseAlg.decide (projectView v.selfCol.1 v)).2).1 =
      ((v.rev.selfCol.1, (baseAlg.decide (projectView v.rev.selfCol.1 v.rev)).1),
        (baseAlg.decide (projectView v.rev.selfCol.1 v.rev)).2).1 /\ _
    have hs1 : v.rev.selfCol.1 = v.selfCol.1 := rfl
    rw [hs1, projectView_rev]
    constructor
    . exact congrArg (Prod.mk v.selfCol.1) (baseAlg.equivariant (projectView v.selfCol.1 v)).1
    . intro _
      by_cases hsub : (projectView v.selfCol.1 v).left = (projectView v.selfCol.1 v).right
      . have hrev : (projectView v.selfCol.1 v).rev = projectView v.selfCol.1 v := by
          cases hpv : projectView v.selfCol.1 v with
          | mk _ _ _ _ => simp only [View.rev]; simp only [hpv] at hsub; rw [hsub]
        rw [hrev, hsym_stay (projectView v.selfCol.1 v) hsub, MoveDir.flip]
      . exact (baseAlg.equivariant (projectView v.selfCol.1 v)).2 hsub

private theorem div_lt_of_lt_mul_comm {a b c : Nat} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

private def groupRobot (f Rg : Nat) (g : Fin (f + 1)) (j : Fin Rg) : Fin ((f + 1) * Rg) :=
  Fin.mk (g.val * Rg + j.val) (by
    have h1 := Nat.mul_le_mul_right Rg g.isLt; rw [Nat.succ_mul] at h1; omega)

private theorem groupRobot_inj {f Rg : Nat} (g1 g2 : Fin (f + 1)) (j1 j2 : Fin Rg) :
    groupRobot f Rg g1 j1 = groupRobot f Rg g2 j2 -> g1 = g2 /\ j1 = j2 := by
  intro h
  have hv := congrArg Fin.val h; change g1.val * Rg + j1.val = g2.val * Rg + j2.val at hv
  have hj1 := j1.isLt; have hj2 := j2.isLt
  have hg12 : g1.val = g2.val := by
    have hlt : Not (g1.val < g2.val) := fun hlt => by
      have hmul := Nat.mul_le_mul_right Rg hlt; rw [Nat.succ_mul] at hmul; omega
    have hgt : Not (g2.val < g1.val) := fun hgt => by
      have hmul := Nat.mul_le_mul_right Rg hgt; rw [Nat.succ_mul] at hmul; omega
    omega
  rw [hg12] at hv; exact And.intro (Fin.ext hg12) (Fin.ext (by omega))

private theorem groupRobot_split (f Rg : Nat) (hRg : 0 < Rg) (r : Fin ((f + 1) * Rg)) :
    exists g : Fin (f + 1), exists j : Fin Rg, r = groupRobot f Rg g j := by
  refine Exists.intro (Fin.mk (r.val / Rg) (div_lt_of_lt_mul_comm r.isLt))
    (Exists.intro (Fin.mk (r.val % Rg) (Nat.mod_lt r.val hRg)) (Fin.ext ?_))
  change r.val = (r.val / Rg) * Rg + r.val % Rg
  rw [Nat.mul_comm (r.val / Rg) Rg, Nat.div_add_mod]

/-- Replicates `cfg0` across all `f + 1` groups `0 .. f` with disjoint group tags. -/
def groupInitCfg {T : Track} {Col : Type} {phi Rg : Nat} (f : Nat) (hRg : 0 < Rg)
    (cfg0 : Config T Col phi Rg) : Config T (Prod (Fin (f + 1)) Col) phi ((f + 1) * Rg) :=
  let gOf : Fin ((f + 1) * Rg) -> Fin (f + 1) := fun r =>
    Fin.mk (r.val / Rg) (div_lt_of_lt_mul_comm r.isLt)
  let jOf : Fin ((f + 1) * Rg) -> Fin Rg := fun r => Fin.mk (r.val % Rg) (Nat.mod_lt r.val hRg)
  { pos := fun r => cfg0.pos (jOf r), col := fun r => (gOf r, cfg0.col (jOf r)),
    crashed := fun r => cfg0.crashed (jOf r), phase := fun r => cfg0.phase (jOf r),
    snapDir := fun r => cfg0.snapDir (jOf r),
    snapView := fun r => liftView (gOf r) (cfg0.snapView (jOf r)),
    nextCol := fun r => (gOf r, cfg0.nextCol (jOf r)), nextMove := fun r => cfg0.nextMove (jOf r) }

private def projectCfg {T : Track} {Col : Type} {phi Rg : Nat} (f : Nat) (g : Fin (f + 1))
    (cfg : Config T (Prod (Fin (f + 1)) Col) phi ((f + 1) * Rg)) : Config T Col phi Rg :=
  { pos := fun j => cfg.pos (groupRobot f Rg g j),
    col := fun j => (cfg.col (groupRobot f Rg g j)).2,
    crashed := fun j => cfg.crashed (groupRobot f Rg g j),
    phase := fun j => cfg.phase (groupRobot f Rg g j),
    snapDir := fun j => cfg.snapDir (groupRobot f Rg g j),
    snapView := fun j => projectView g (cfg.snapView (groupRobot f Rg g j)),
    nextCol := fun j => (cfg.nextCol (groupRobot f Rg g j)).2,
    nextMove := fun j => cfg.nextMove (groupRobot f Rg g j) }

private theorem projectCfg_groupInitCfg {T : Track} {Col : Type} {phi Rg : Nat}
    (f : Nat) (hRg : 0 < Rg) (g : Fin (f + 1)) (cfg0 : Config T Col phi Rg) :
    projectCfg f g (groupInitCfg f hRg cfg0) = cfg0 := by
  have hgOf : forall j : Fin Rg, (groupRobot f Rg g j).val / Rg = g.val := fun j => by
    change (g.val * Rg + j.val) / Rg = g.val
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hRg,
      Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hjOf : forall j : Fin Rg, (groupRobot f Rg g j).val % Rg = j.val := fun j => by
    change (g.val * Rg + j.val) % Rg = j.val
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  cases cfg0 with
  | mk pos col cr ph sd sv nc nm =>
    simp only [projectCfg, groupInitCfg]
    have hs : (fun j : Fin Rg => projectView g (liftView
        (Fin.mk ((groupRobot f Rg g j).val / Rg) (div_lt_of_lt_mul_comm (groupRobot f Rg g j).isLt))
        (sv (Fin.mk ((groupRobot f Rg g j).val % Rg) (Nat.mod_lt (groupRobot f Rg g j).val hRg))))) = sv := by
      funext j
      rw [show Fin.mk ((groupRobot f Rg g j).val / Rg)
            (div_lt_of_lt_mul_comm (groupRobot f Rg g j).isLt) = g from Fin.ext (hgOf j),
          show Fin.mk ((groupRobot f Rg g j).val % Rg)
            (Nat.mod_lt (groupRobot f Rg g j).val hRg) = j from Fin.ext (hjOf j),
          projectView_liftView]
    rw [hs]
    congr 1 <;> (funext j; congr 1; exact Fin.ext (hjOf j))

private theorem exec_surviving_group {T : Track} {Col : Type} [DecidableEq Col] {phi Rg f : Nat}
    {alg : Algo (Prod (Fin (f + 1)) Col) phi}
    {cfg0 : Config T (Prod (Fin (f + 1)) Col) phi ((f + 1) * Rg)}
    (e : FairAsyncExec T alg f cfg0) :
    exists g : Fin (f + 1), forall t (j : Fin Rg), (e.cfg t).crashed (groupRobot f Rg g j) = false := by
  have hmono : forall a b r, a <= b -> (e.cfg a).crashed r = true -> (e.cfg b).crashed r = true := by
    intro a b r hab hc
    have aux : forall k, (e.cfg (a + k)).crashed r = true := fun k => by
      induction k with | zero => exact hc | succ k ih => exact (e.steps (a + k)).crashed_mono r ih
    rw [show b = a + (b - a) by omega]; exact aux (b - a)
  by_cases hex : exists g : Fin (f + 1),
      forall t (j : Fin Rg), (e.cfg t).crashed (groupRobot f Rg g j) = false
  . exact hex
  . exfalso
    have hfail : forall g : Fin (f + 1),
        exists p : Prod Nat (Fin Rg), (e.cfg p.1).crashed (groupRobot f Rg g p.2) = true := by
      intro g; by_cases hp : exists p : Prod Nat (Fin Rg),
          (e.cfg p.1).crashed (groupRobot f Rg g p.2) = true
      . exact hp
      . exfalso; apply hex; refine Exists.intro g (fun t j => ?_)
        cases hc : (e.cfg t).crashed (groupRobot f Rg g j)
        . rfl
        . exact absurd (Exists.intro (t, j) hc) hp
    let Tmax := listMax ((allFin (f + 1)).map fun g => (Classical.choose (hfail g)).1)
    have hTmax : forall g : Fin (f + 1),
        (e.cfg Tmax).crashed (groupRobot f Rg g (Classical.choose (hfail g)).2) = true := fun g =>
      hmono _ _ _ (le_listMax (List.mem_map_of_mem (mem_allFin g))) (Classical.choose_spec (hfail g))
    have hbound : numCrashed (e.cfg Tmax) <= f := by
      cases htm : Tmax with
      | zero =>
        have aux2 : forall (k : Nat) (hk : k <= (f + 1) * Rg),
            numCrashedAux (e.cfg 0).crashed k hk <= numCrashedAux (e.cfg 1).crashed k hk := by
          intro k; induction k with
          | zero => intro _; exact Nat.le_refl 0
          | succ k ih =>
            intro hk; simp only [numCrashedAux]
            by_cases h0 : (e.cfg 0).crashed (Fin.mk k hk) = true
            . rw [ite_eq_left h0, ite_eq_left ((e.steps 0).crashed_mono (Fin.mk k hk) h0)]
              exact Nat.succ_le_succ (ih _)
            . rw [ite_eq_right h0]
              by_cases h1 : (e.cfg 1).crashed (Fin.mk k hk) = true
              . rw [ite_eq_left h1]; exact Nat.le_trans (ih _) (Nat.le_succ _)
              . rw [ite_eq_right h1]; exact ih _
        exact Nat.le_trans (aux2 _ (Nat.le_refl _)) (e.steps 0).crashed_bound
      | succ t' => exact (e.steps t').crashed_bound
    let witnesses := (allFin (f + 1)).map fun g => groupRobot f Rg g (Classical.choose (hfail g)).2
    have hnd : NoDup witnesses := by
      have aux : forall xs : List (Fin (f + 1)), NoDup xs ->
          NoDup (xs.map fun g => groupRobot f Rg g (Classical.choose (hfail g)).2) := by
        intro xs hxs; induction hxs with
        | nil => exact NoDup.nil
        | @cons g xs hnot _ ih =>
          simp only [List.map_cons]; refine NoDup.cons (fun hm => ?_) ih
          cases List.mem_map.mp hm with | intro g' hg =>
          rw [(groupRobot_inj g' g _ _ hg.2).1] at hg; exact hnot hg.1
      exact aux (allFin (f + 1)) (noDup_allFin' (f + 1))
    let crashedList := filterFinList ((f + 1) * Rg) (e.cfg Tmax).crashed
    have hsub : forall r, MemL r witnesses -> MemL r crashedList := fun r hr => by
      cases List.mem_map.mp hr with | intro g hg =>
      rw [<- hg.2]; exact List.mem_filter.mpr (And.intro (mem_allFin _) (hTmax g))
    have hle := noDup_length_le witnesses crashedList hnd hsub
    dsimp only [witnesses, crashedList] at hle
    rw [List.length_map, length_allFin, length_filterFinList] at hle
    change f + 1 <= countFin ((f + 1) * Rg) (e.cfg Tmax).crashed at hle
    dsimp only [countFin] at hle
    rw [countFin_eq_numCrashedAux (e.cfg Tmax).crashed ((f + 1) * Rg) (Nat.le_refl _)] at hle
    change f + 1 <= numCrashed (e.cfg Tmax) at hle; omega

private theorem countAtAux_group_eq {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    (f Rg : Nat) (hRg : 0 < Rg) (pos : Fin ((f + 1) * Rg) -> Pos)
    (col : Fin ((f + 1) * Rg) -> Prod (Fin (f + 1)) Col)
    (htag : forall g' j', (col (groupRobot f Rg g' j')).1 = g')
    (g : Fin (f + 1)) (p : Pos) (c : Col) :
    countAt ((f + 1) * Rg) pos col p (g, c) =
      countAt Rg (fun j => pos (groupRobot f Rg g j)) (fun j => (col (groupRobot f Rg g j)).2) p c := by
  let lhs := filterFinList ((f + 1) * Rg) fun r => decide (pos r = p /\ col r = (g, c))
  let rhs := filterFinList Rg fun j =>
    decide (pos (groupRobot f Rg g j) = p /\ (col (groupRobot f Rg g j)).2 = c)
  have hcount_lhs : countAt ((f + 1) * Rg) pos col p (g, c) = lhs.length := by
    rw [length_filterFinList, countAt, countFin]
    have h1 : forall k hk, countAtAux ((f + 1) * Rg) pos col p (g, c) k hk =
        countFinAux (fun r => decide (pos r = p /\ col r = (g, c))) k hk := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk; simp only [countAtAux, countFinAux]
        by_cases hhit : pos (Fin.mk k hk) = p /\ col (Fin.mk k hk) = (g, c)
        . rw [ite_eq_left hhit, ite_eq_left (decide_eq_true hhit), ih]
        . rw [ite_eq_right hhit, ite_eq_right (fun hd => hhit (of_decide_eq_true hd)), ih]
    exact h1 _ (Nat.le_refl _)
  have hcount_rhs : countAt Rg (fun j => pos (groupRobot f Rg g j))
      (fun j => (col (groupRobot f Rg g j)).2) p c = rhs.length := by
    rw [length_filterFinList, countAt, countFin]
    have h1 : forall k hk, countAtAux Rg (fun j => pos (groupRobot f Rg g j))
        (fun j => (col (groupRobot f Rg g j)).2) p c k hk =
        countFinAux (fun j => decide (pos (groupRobot f Rg g j) = p /\
          (col (groupRobot f Rg g j)).2 = c)) k hk := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk; simp only [countAtAux, countFinAux]
        by_cases hhit : pos (groupRobot f Rg g (Fin.mk k hk)) = p /\
            (col (groupRobot f Rg g (Fin.mk k hk))).2 = c
        . rw [ite_eq_left hhit, ite_eq_left (decide_eq_true hhit), ih]
        . rw [ite_eq_right hhit, ite_eq_right (fun hd => hhit (of_decide_eq_true hd)), ih]
    exact h1 _ (Nat.le_refl _)
  rw [hcount_lhs, hcount_rhs]
  have hnd_lhs : NoDup lhs := noDup_filter' _ _ (noDup_allFin' _)
  have hnd_rhs : NoDup rhs := noDup_filter' _ _ (noDup_allFin' _)
  let mapped := rhs.map (groupRobot f Rg g)
  have hnd_map : NoDup mapped := by
    have aux : forall xs : List (Fin Rg), NoDup xs -> NoDup (xs.map (groupRobot f Rg g)) := by
      intro xs hxs; induction hxs with
      | nil => exact NoDup.nil
      | @cons j xs hnot _ ih =>
        simp only [List.map_cons]; refine NoDup.cons (fun hm => ?_) ih
        cases List.mem_map.mp hm with | intro j' hj =>
        rw [(groupRobot_inj g g j' j hj.2).2] at hj; exact hnot hj.1
    exact aux rhs hnd_rhs
  have h1 : lhs.length <= mapped.length := by
    refine noDup_length_le lhs mapped hnd_lhs (fun r hr => ?_)
    have hcond := of_decide_eq_true (List.mem_filter.mp hr).2
    cases groupRobot_split f Rg hRg r with | intro g' hg' => cases hg' with | intro j' hr_eq =>
    subst hr_eq; have hg_eq : g' = g := (htag g' j').symm.trans (congrArg Prod.fst hcond.2)
    subst hg_eq
    exact List.mem_map_of_mem (List.mem_filter.mpr (And.intro (mem_allFin j')
      (decide_eq_true (And.intro hcond.1 (congrArg Prod.snd hcond.2)))))
  have h2 : mapped.length <= lhs.length := by
    refine noDup_length_le mapped lhs hnd_map (fun r hr => ?_)
    cases List.mem_map.mp hr with | intro j hj =>
    rw [<- hj.2]; have hj' := of_decide_eq_true (List.mem_filter.mp hj.1).2
    exact List.mem_filter.mpr (And.intro (mem_allFin _)
      (decide_eq_true (And.intro hj'.1 (Prod.ext (htag g j) hj'.2))))
  rw [List.length_map] at h1 h2; omega

private theorem projectView_group {T : Track} {Col : Type} [DecidableEq Col] {phi Rg f : Nat}
    (hRg : 0 < Rg) (pos : Fin ((f + 1) * Rg) -> T.Pos)
    (col : Fin ((f + 1) * Rg) -> Prod (Fin (f + 1)) Col)
    (htag : forall g' j', (col (groupRobot f Rg g' j')).1 = g')
    (g : Fin (f + 1)) (j : Fin Rg) (d : Bool) :
    projectView g (viewAt T phi ((f + 1) * Rg) pos col (groupRobot f Rg g j) d) =
      viewAt T phi Rg (fun i => pos (groupRobot f Rg g i))
        (fun i => (col (groupRobot f Rg g i)).2) j d := by
  have h_here : (fun c => countAt ((f + 1) * Rg) pos col (pos (groupRobot f Rg g j)) (g, c)) =
      countAt Rg (fun i => pos (groupRobot f Rg g i)) (fun i => (col (groupRobot f Rg g i)).2)
        (pos (groupRobot f Rg g j)) :=
    funext fun c => countAtAux_group_eq f Rg hRg pos col htag g _ c
  have h_left : (fun (k : Fin phi) c => countAt ((f + 1) * Rg) pos col
        (walk T (pos (groupRobot f Rg g j)) (!d) (k.val + 1)) (g, c)) =
      fun (k : Fin phi) => countAt Rg (fun i => pos (groupRobot f Rg g i)) (fun i => (col (groupRobot f Rg g i)).2)
        (walk T (pos (groupRobot f Rg g j)) (!d) (k.val + 1)) :=
    funext fun _ => funext fun c => countAtAux_group_eq f Rg hRg pos col htag g _ c
  have h_right : (fun (k : Fin phi) c => countAt ((f + 1) * Rg) pos col
        (walk T (pos (groupRobot f Rg g j)) d (k.val + 1)) (g, c)) =
      fun (k : Fin phi) => countAt Rg (fun i => pos (groupRobot f Rg g i)) (fun i => (col (groupRobot f Rg g i)).2)
        (walk T (pos (groupRobot f Rg g j)) d (k.val + 1)) :=
    funext fun _ => funext fun c => countAtAux_group_eq f Rg hRg pos col htag g _ c
  dsimp only [projectView, viewAt]
  rw [h_here, h_left, h_right]

private noncomputable def nextActiveStep {T : Track} {Col : Type} [DecidableEq Col] {phi Rg f : Nat}
    {alg : Algo (Prod (Fin (f + 1)) Col) phi}
    {cfg0 : Config T (Prod (Fin (f + 1)) Col) phi ((f + 1) * Rg)}
    (e : FairAsyncExec T alg f cfg0) (g : Fin (f + 1)) (hRg : 0 < Rg)
    (hg_live : forall t (j : Fin Rg), (e.cfg t).crashed (groupRobot f Rg g j) = false)
    (t0 : Nat) :
    { t : Nat // t0 <= t /\ (exists j : Fin Rg, e.act t (groupRobot f Rg g j) = true) /\
      (forall s, t0 <= s -> s < t -> forall j : Fin Rg, e.act s (groupRobot f Rg g j) = false) } :=
  let j0 : Fin Rg := Fin.mk 0 hRg
  have hex : exists t, t0 <= t /\ exists j : Fin Rg, e.act t (groupRobot f Rg g j) = true := by
    cases e.fair (groupRobot f Rg g j0) t0 with | intro t ht =>
    cases ht.2 with
    | inl ha => exact Exists.intro t (And.intro ht.1 (Exists.intro j0 ha))
    | inr hc => rw [hg_live (t + 1) j0] at hc; cases hc
  let bound := Classical.choose hex
  have hbound := Classical.choose_spec hex
  let rec search (s d : Nat) (hs : t0 <= s)
      (hall : forall u, t0 <= u -> u < s -> forall j : Fin Rg, e.act u (groupRobot f Rg g j) = false)
      (hrem : s + d = bound) :
      { t : Nat // t0 <= t /\ (exists j : Fin Rg, e.act t (groupRobot f Rg g j) = true) /\
        (forall u, t0 <= u -> u < t -> forall j : Fin Rg, e.act u (groupRobot f Rg g j) = false) } :=
    if hact : exists j : Fin Rg, e.act s (groupRobot f Rg g j) = true then
      Subtype.mk s (And.intro hs (And.intro hact hall))
    else match d with
      | 0 => False.elim (hact (by rw [show s = bound by omega]; exact hbound.2))
      | d' + 1 =>
        have hnone : forall j : Fin Rg, e.act s (groupRobot f Rg g j) = false := fun j => by
          cases hb : e.act s (groupRobot f Rg g j)
          . rfl
          . exfalso; exact hact (Exists.intro j hb)
        search (s + 1) d' (by omega) (fun u hu1 hu2 j =>
          if heq : u = s then by rw [heq]; exact hnone j else hall u hu1 (by omega) j) (by omega)
  search t0 (bound - t0) (Nat.le_refl _) (fun _ _ _ => False.elim (by omega)) (by omega)

/-- **Group-Lifting Lemma (`Theorem 11` core):** if `baseAlg` solves perpetual exploration on
`ringTrack n hn` in `ASYNC` with `Rg` robots (`0` crashes) and returns `.stay` on symmetric views,
then `groupAlgo f baseAlg` solves perpetual exploration in `ASYNC` with `(f + 1) * Rg` robots
and `<= f` crashes. -/
theorem groupLift_async {n f phi Rg : Nat} (hn : 0 < n) (hRg : 0 < Rg)
    {Col : Type} [DecidableEq Col] (baseAlg : Algo Col phi)
    (hsym_stay : forall v, v.left = v.right -> (baseAlg.decide v).2 = .stay)
    (cfg0 : Config (ringTrack n hn) Col phi Rg)
    (hsolve : SolvesFrom (ringTrack n hn) .async baseAlg 0 cfg0) :
    SolvesFrom (ringTrack n hn) .async (groupAlgo f baseAlg hsym_stay) f
      (groupInitCfg f hRg cfg0) := by
  let T := ringTrack n hn
  let alg' := groupAlgo f baseAlg hsym_stay
  let cfg0' := groupInitCfg f hRg cfg0
  refine And.intro (fun _ => hsolve.1 _) (And.intro (fun _ => hsolve.2.1 _) fun posAt hfair => ?_)
  cases hfair with | intro e hposAt =>
  have htags : forall t g' j',
      ((e.cfg t).col (groupRobot f Rg g' j')).1 = g' /\
      ((e.cfg t).snapView (groupRobot f Rg g' j')).selfCol.1 = g' /\
      ((e.cfg t).nextCol (groupRobot f Rg g' j')).1 = g' := by
    intro t; induction t with
    | zero =>
      intro g' j'; rw [e.init]
      have hg_eq : Fin.mk ((groupRobot f Rg g' j').val / Rg)
          (div_lt_of_lt_mul_comm (groupRobot f Rg g' j').isLt) = g' := Fin.ext (by
        change (g'.val * Rg + j'.val) / Rg = g'.val
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hRg,
          Nat.div_eq_of_lt j'.isLt, Nat.zero_add])
      refine And.intro (by simp [groupInitCfg, hg_eq])
        (And.intro (by simp [groupInitCfg, liftView, hg_eq]) (by simp [groupInitCfg, hg_eq]))
    | succ t ih =>
      intro g' j'
      let r := groupRobot f Rg g' j'
      have hrule := (e.steps t).step_rule r
      by_cases hskip : (e.cfg (t + 1)).crashed r = true \/ e.act t r = false
      . rw [ite_eq_left hskip] at hrule
        exact And.intro ((congrArg Prod.fst hrule.2.1).trans (ih g' j').1)
          (And.intro (by rw [hrule.2.2.2.2.1]; exact (ih g' j').2.1)
            ((congrArg Prod.fst hrule.2.2.2.2.2.1).trans (ih g' j').2.2))
      . rw [ite_eq_right hskip] at hrule
        cases hph : (e.cfg t).phase r with
        | look =>
          rw [hph] at hrule
          refine And.intro ((congrArg Prod.fst hrule.2.1).trans (ih g' j').1)
            (And.intro ?_ ((congrArg Prod.fst hrule.2.2.2.2.1).trans (ih g' j').2.2))
          rw [hrule.2.2.2.1]; simp [viewAt]; exact (ih g' j').1
        | compute =>
          rw [hph] at hrule
          have hself : ((e.cfg t).snapView r).selfCol.1 = g' := (ih g' j').2.1
          have hdec : (alg'.decide ((e.cfg t).snapView r)).1.1 = g' := by
            change ((e.cfg t).snapView r).selfCol.1 = g'; exact hself
          exact And.intro ((congrArg Prod.fst hrule.2.1).trans hdec)
            (And.intro (by rw [hrule.2.2.2.2.1]; exact hself)
              ((congrArg Prod.fst hrule.2.2.2.2.2.1).trans hdec))
        | move =>
          rw [hph] at hrule
          exact And.intro ((congrArg Prod.fst hrule.2.1).trans (ih g' j').1)
            (And.intro (by rw [hrule.2.2.2.2.1]; exact (ih g' j').2.1)
              ((congrArg Prod.fst hrule.2.2.2.2.2.1).trans (ih g' j').2.2))
  cases exec_surviving_group e with | intro g hg_live =>
  let nextRec : Nat -> { p : Prod Nat Nat // p.1 <= p.2 /\
      (forall s, p.1 <= s -> s < p.2 -> forall j : Fin Rg, e.act s (groupRobot f Rg g j) = false) /\
      (exists j : Fin Rg, e.act p.2 (groupRobot f Rg g j) = true) } :=
    Nat.rec
      (let na := nextActiveStep e g hRg hg_live 0
       Subtype.mk (0, na.1) (And.intro na.2.1 (And.intro na.2.2.2 na.2.2.1)))
      (fun _ prev =>
        let na := nextActiveStep e g hRg hg_live (prev.1.2 + 1)
        Subtype.mk (prev.1.2 + 1, na.1) (And.intro na.2.1 (And.intro na.2.2.2 na.2.2.1)))
  let idx : Nat -> Nat := fun k => (nextRec k).1.1
  let actTime : Nat -> Nat := fun k => (nextRec k).1.2
  have hidx_le : forall k, k <= idx k := fun k => by
    induction k with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      have h1 := (nextRec k).2.1
      change k + 1 <= actTime k + 1
      change k <= idx k at ih; change idx k <= actTime k at h1; omega
  have hidx_mono : forall a b, a <= b -> idx a <= idx b := fun a b hab => by
    have aux : forall d, idx a <= idx (a + d) := fun d => by
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        have h1 := (nextRec (a + d)).2.1
        change idx a <= actTime (a + d) + 1
        change idx (a + d) <= actTime (a + d) at h1; omega
    rw [show b = a + (b - a) by omega]; exact aux (b - a)
  have hidle_eq : forall t1 t2, t1 <= t2 ->
      (forall s, t1 <= s -> s < t2 -> forall j : Fin Rg, e.act s (groupRobot f Rg g j) = false) ->
      projectCfg f g (e.cfg t2) = projectCfg f g (e.cfg t1) := by
    intro t1 t2 _ hno
    have aux : forall d,
        (forall s, t1 <= s -> s < t1 + d -> forall j : Fin Rg, e.act s (groupRobot f Rg g j) = false) ->
        projectCfg f g (e.cfg (t1 + d)) = projectCfg f g (e.cfg t1) := fun d => by
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hno'
        have hprev := ih (fun s hs1 hs2 => hno' s hs1 (by omega))
        have hlast := hno' (t1 + d) (by omega) (by omega)
        have hfx : forall j : Fin Rg,
            let r := groupRobot f Rg g j
            (e.cfg (t1 + d + 1)).pos r = (e.cfg (t1 + d)).pos r /\
            (e.cfg (t1 + d + 1)).col r = (e.cfg (t1 + d)).col r /\
            (e.cfg (t1 + d + 1)).crashed r = (e.cfg (t1 + d)).crashed r /\
            (e.cfg (t1 + d + 1)).phase r = (e.cfg (t1 + d)).phase r /\
            (e.cfg (t1 + d + 1)).snapDir r = (e.cfg (t1 + d)).snapDir r /\
            (e.cfg (t1 + d + 1)).snapView r = (e.cfg (t1 + d)).snapView r /\
            (e.cfg (t1 + d + 1)).nextCol r = (e.cfg (t1 + d)).nextCol r /\
            (e.cfg (t1 + d + 1)).nextMove r = (e.cfg (t1 + d)).nextMove r := fun j => by
          have hr := (e.steps (t1 + d)).step_rule (groupRobot f Rg g j)
          rw [ite_eq_left (Or.inr (hlast j))] at hr
          exact And.intro hr.1 (And.intro hr.2.1 (And.intro
            ((hg_live (t1 + d + 1) j).trans (hg_live (t1 + d) j).symm) hr.2.2))
        have hstep_eq : projectCfg f g (e.cfg (t1 + d + 1)) = projectCfg f g (e.cfg (t1 + d)) := by
          simp only [projectCfg]; congr 1
          . funext j; exact (hfx j).1
          . funext j; exact congrArg Prod.snd (hfx j).2.1
          . funext j; exact (hfx j).2.2.1
          . funext j; exact (hfx j).2.2.2.1
          . funext j; exact (hfx j).2.2.2.2.1
          . funext j; exact congrArg (projectView g) (hfx j).2.2.2.2.2.1
          . funext j; exact congrArg Prod.snd (hfx j).2.2.2.2.2.2.1
          . funext j; exact (hfx j).2.2.2.2.2.2.2
        exact hstep_eq.trans hprev
    rw [show t2 = t1 + (t2 - t1) by omega]
    exact aux (t2 - t1) (fun s hs1 hs2 => hno s hs1 (by omega))
  have hact_cover : forall t j, e.act t (groupRobot f Rg g j) = true -> exists k, actTime k = t := by
    intro t j hact
    have haux : forall k, (exists m, m < k /\ actTime m = t) \/ idx k <= t := fun k => by
      induction k with
      | zero => right; exact Nat.zero_le t
      | succ k ih =>
        cases ih with
        | inl hm => cases hm with | intro m hm =>
          exact Or.inl (Exists.intro m (And.intro (Nat.lt_trans hm.1 (Nat.lt_succ_self k)) hm.2))
        | inr hle =>
          by_cases hlt : t < actTime k
          . exfalso; have hno := (nextRec k).2.2.1 t hle hlt j; rw [hact] at hno; cases hno
          . by_cases heq : t = actTime k
            . left; exact Exists.intro k (And.intro (Nat.lt_succ_self k) heq.symm)
            . right; change actTime k + 1 <= t; omega
    cases haux (t + 1) with
    | inl hm => cases hm with | intro m hm => exact Exists.intro m hm.2
    | inr hle => exfalso; have h1 := hidx_le (t + 1); omega
  let eBase : FairAsyncExec T baseAlg 0 cfg0 :=
    { cfg := fun k => projectCfg f g (e.cfg (idx k)),
      act := fun k j => e.act (actTime k) (groupRobot f Rg g j),
      init := by change projectCfg f g (e.cfg 0) = cfg0; rw [e.init]; exact projectCfg_groupInitCfg f hRg g cfg0,
      steps := fun k => by
        let t1 := actTime k
        have heq_idle : projectCfg f g (e.cfg t1) = projectCfg f g (e.cfg (idx k)) :=
          hidle_eq (idx k) t1 (nextRec k).2.1 (nextRec k).2.2.1
        change AsyncStep T baseAlg 0 _ (projectCfg f g (e.cfg (idx k))) (projectCfg f g (e.cfg (t1 + 1)))
        rw [<- heq_idle]
        have hstep := e.steps t1
        refine AsyncStep.mk ?_ ?_ ?_ ?_
        . intro j hj; change (e.cfg t1).crashed (groupRobot f Rg g j) = true at hj
          rw [hg_live t1 j] at hj; cases hj
        . change numCrashedAux (projectCfg f g (e.cfg (t1 + 1))).crashed Rg (Nat.le_refl Rg) <= 0
          rw [numCrashedAux_zero (projectCfg f g (e.cfg (t1 + 1))).crashed (fun j => hg_live (t1 + 1) j)]
          exact Nat.le_refl 0
        . intro _; cases (nextRec k).2.2.2 with | intro j hj =>
          exact Exists.intro j (And.intro (hg_live (t1 + 1) j) hj)
        . intro j
          let r := groupRobot f Rg g j
          have hrule := hstep.step_rule r
          have hcr_f := hg_live (t1 + 1) j
          by_cases hna : e.act t1 r = false
          . rw [ite_eq_left (Or.inr hna : (projectCfg f g (e.cfg (t1 + 1))).crashed j = true \/ e.act t1 r = false)]
            rw [ite_eq_left (Or.inr hna)] at hrule
            exact And.intro hrule.1 (And.intro (congrArg Prod.snd hrule.2.1) (And.intro hrule.2.2.1
              (And.intro hrule.2.2.2.1 (And.intro (congrArg (projectView g) hrule.2.2.2.2.1)
                (And.intro (congrArg Prod.snd hrule.2.2.2.2.2.1) hrule.2.2.2.2.2.2)))))
          . have ha : e.act t1 r = true := by
              cases hb : e.act t1 r
              . exact absurd hb hna
              . rfl
            have hkeep : Not ((e.cfg (t1 + 1)).crashed r = true \/ e.act t1 r = false) := fun hor =>
              match hor with | Or.inl hc => by rw [hc] at hcr_f; cases hcr_f | Or.inr h => hna h
            have hkeep_proj : Not ((projectCfg f g (e.cfg (t1 + 1))).crashed j = true \/ e.act t1 r = false) := hkeep
            rw [ite_eq_right hkeep_proj]
            rw [ite_eq_right hkeep] at hrule
            cases hph : (e.cfg t1).phase r with
            | look =>
              rw [hph] at hrule
              rw [show (projectCfg f g (e.cfg t1)).phase j = .look from hph]
              refine And.intro hrule.1 (And.intro (congrArg Prod.snd hrule.2.1)
                (And.intro hrule.2.2.1 (And.intro ?_
                  (And.intro (congrArg Prod.snd hrule.2.2.2.2.1) hrule.2.2.2.2.2))))
              change projectView g ((e.cfg (t1 + 1)).snapView r) = _
              rw [hrule.2.2.2.1]
              exact projectView_group hRg (e.cfg t1).pos (e.cfg t1).col
                (fun g' j' => (htags t1 g' j').1) g j _
            | compute =>
              rw [hph] at hrule
              rw [show (projectCfg f g (e.cfg t1)).phase j = .compute from hph]
              have hself : ((e.cfg t1).snapView r).selfCol.1 = g := (htags t1 g j).2.1
              have hdec1 : (alg'.decide ((e.cfg t1).snapView r)).1.2 =
                  (baseAlg.decide (projectView g ((e.cfg t1).snapView r))).1 := by
                change (g, (baseAlg.decide (projectView ((e.cfg t1).snapView r).selfCol.1
                  ((e.cfg t1).snapView r))).1).2 = _
                rw [hself]
              have hdec2 : (alg'.decide ((e.cfg t1).snapView r)).2 =
                  (baseAlg.decide (projectView g ((e.cfg t1).snapView r))).2 := by
                change (baseAlg.decide (projectView ((e.cfg t1).snapView r).selfCol.1
                  ((e.cfg t1).snapView r))).2 = _
                rw [hself]
              exact And.intro hrule.1 (And.intro ((congrArg Prod.snd hrule.2.1).trans hdec1)
                (And.intro hrule.2.2.1 (And.intro hrule.2.2.2.1
                  (And.intro (congrArg (projectView g) hrule.2.2.2.2.1)
                    (And.intro ((congrArg Prod.snd hrule.2.2.2.2.2.1).trans hdec1)
                      (hrule.2.2.2.2.2.2.trans hdec2))))))
            | move =>
              rw [hph] at hrule
              rw [show (projectCfg f g (e.cfg t1)).phase j = .move from hph]
              refine And.intro ?_ (And.intro (congrArg Prod.snd hrule.2.1)
                (And.intro hrule.2.2.1 (And.intro hrule.2.2.2.1
                  (And.intro (congrArg (projectView g) hrule.2.2.2.2.1)
                    (And.intro (congrArg Prod.snd hrule.2.2.2.2.2.1) hrule.2.2.2.2.2.2)))))
              let sv := (e.cfg t1).snapView r
              let p0 := (e.cfg t1).pos r; let p1 := (e.cfg (t1 + 1)).pos r
              let d0 := (e.cfg t1).snapDir r; let mv := (e.cfg t1).nextMove r
              have hmv : MoveOutcome T p0 d0 sv mv p1 := hrule.1
              change MoveOutcome T p0 d0 (projectView g sv) mv p1
              cases hmv_case : mv with
              | stay => rw [hmv_case] at hmv; exact hmv
              | fwd =>
                rw [hmv_case] at hmv
                by_cases hsym_sub : (projectView g sv).left = (projectView g sv).right
                . cases hmv with
                  | inl hl => exact Or.inl (And.intro hsym_sub hl.2)
                  | inr hr => exact Or.inl (And.intro hsym_sub (Exists.intro d0 hr.2))
                . have hnsym : Not (sv.left = sv.right) := fun heq => hsym_sub (by
                    simp only [projectView, heq])
                  cases hmv with | inl hl => exact absurd hl.1 hnsym | inr hr => exact Or.inr (And.intro hsym_sub hr.2)
              | bwd =>
                rw [hmv_case] at hmv
                by_cases hsym_sub : (projectView g sv).left = (projectView g sv).right
                . cases hmv with
                  | inl hl => exact Or.inl (And.intro hsym_sub hl.2)
                  | inr hr => exact Or.inl (And.intro hsym_sub (Exists.intro (!d0) hr.2))
                . have hnsym : Not (sv.left = sv.right) := fun heq => hsym_sub (by
                    simp only [projectView, heq])
                  cases hmv with | inl hl => exact absurd hl.1 hnsym | inr hr => exact Or.inr (And.intro hsym_sub hr.2)
      fair := fun j k0 => by
        cases e.fair (groupRobot f Rg g j) (idx k0) with | intro t ht =>
        cases ht.2 with
        | inl ha =>
          cases hact_cover t j ha with | intro k hk =>
          have hk_ge : k0 <= k := by
            by_cases hlt : k < k0
            . have h1 := (nextRec k).2.1
              have h2 := hidx_mono (k + 1) k0 (by omega)
              have h3 : idx (k + 1) = actTime k + 1 := rfl
              omega
            . omega
          exact Exists.intro k (And.intro hk_ge (Or.inl (by rw [hk]; exact ha)))
        | inr hc => rw [hg_live (t + 1) j] at hc; cases hc }
  have hperpBase := hsolve.2.2 (fun k => (eBase.cfg k).pos) (Exists.intro eBase (fun _ => rfl))
  intro v t0
  cases hperpBase v t0 with | intro k hk => cases hk.2 with | intro j hj =>
  exact Exists.intro (idx k) (And.intro (Nat.le_trans hk.1 (hidx_le k))
    (Exists.intro (groupRobot f Rg g j) (by rw [hposAt (idx k)]; exact hj)))

/-! ## Section 2: Self-Contained `Theorem 11` in `ASYNC` and `SSYNC` (`3r2c` and `2r2c`) -/

private def base3r2cEval (sc : Bool) (h0 h1 l0 l1 r0 r1 : Nat) : Prod Bool MoveDir :=
  if sc = false then
    if h0 = 1 /\ h1 = 1 then
      if l0 = 0 /\ l1 = 0 /\ r0 = 1 /\ r1 = 0 then (true, .fwd)
      else if r0 = 0 /\ r1 = 0 /\ l0 = 1 /\ l1 = 0 then (true, .bwd)
      else (false, .stay)
    else (false, .stay)
  else
    if h0 = 1 /\ h1 = 1 then
      if l0 = 0 /\ l1 = 0 /\ r0 = 0 /\ r1 = 1 then (false, .bwd)
      else if r0 = 0 /\ r1 = 0 /\ l0 = 0 /\ l1 = 1 then (false, .fwd)
      else (true, .stay)
    else if h0 = 0 /\ h1 = 1 then
      if l0 = 0 /\ l1 = 0 /\ r0 = 1 /\ r1 = 0 then (true, .fwd)
      else if r0 = 0 /\ r1 = 0 /\ l0 = 1 /\ l1 = 0 then (true, .bwd)
      else (true, .stay)
    else (true, .stay)

/-- Exact multiset rule table for the 3-robot, 2-color `phi = 1` base algorithm (`3r2c`). -/
def base3r2cDecide (v : View Bool 1) : Prod Bool MoveDir :=
  base3r2cEval v.selfCol (v.here false) (v.here true) (v.left 0 false) (v.left 0 true)
    (v.right 0 false) (v.right 0 true)

private theorem base3r2cEval_sym_stay (sc : Bool) (h0 h1 r0 r1 : Nat) :
    (base3r2cEval sc h0 h1 r0 r1 r0 r1).2 = .stay := by
  cases sc <;> dsimp only [base3r2cEval]
  . by_cases hh : h0 = 1 /\ h1 = 1
    . rw [ite_eq_left (rfl : false = false), ite_eq_left hh]
      by_cases h1 : r0 = 0 /\ r1 = 0 /\ r0 = 1 /\ r1 = 0
      . omega
      . by_cases h2 : r0 = 0 /\ r1 = 0 /\ r0 = 1 /\ r1 = 0
        . omega
        . rw [ite_eq_right h1, ite_eq_right h2]
    . rw [ite_eq_left (rfl : false = false), ite_eq_right hh]
  . by_cases hh : h0 = 1 /\ h1 = 1
    . rw [ite_eq_right (by decide : Not (true = false)), ite_eq_left hh]
      by_cases h1 : r0 = 0 /\ r1 = 0 /\ r0 = 0 /\ r1 = 1
      . omega
      . by_cases h2 : r0 = 0 /\ r1 = 0 /\ r0 = 0 /\ r1 = 1
        . omega
        . rw [ite_eq_right h1, ite_eq_right h2]
    . rw [ite_eq_right (by decide : Not (true = false)), ite_eq_right hh]
      by_cases hh2 : h0 = 0 /\ h1 = 1
      . rw [ite_eq_left hh2]
        by_cases h1 : r0 = 0 /\ r1 = 0 /\ r0 = 1 /\ r1 = 0
        . omega
        . by_cases h2 : r0 = 0 /\ r1 = 0 /\ r0 = 1 /\ r1 = 0
          . omega
          . rw [ite_eq_right h1, ite_eq_right h2]
      . rw [ite_eq_right hh2]

/-- `base3r2cDecide` returns `.stay` on every symmetric view. -/
theorem base3r2c_sym_stay (v : View Bool 1) (hsym : v.left = v.right) :
    (base3r2cDecide v).2 = .stay := by
  have hl0 := congrFun (congrFun hsym 0) false
  have hl1 := congrFun (congrFun hsym 0) true
  change (base3r2cEval v.selfCol (v.here false) (v.here true)
    (v.left 0 false) (v.left 0 true) (v.right 0 false) (v.right 0 true)).2 = .stay
  rw [hl0, hl1]
  exact base3r2cEval_sym_stay v.selfCol (v.here false) (v.here true) (v.right 0 false) (v.right 0 true)

private theorem base3r2cEval_rev (sc : Bool) (h0 h1 l0 l1 r0 r1 : Nat) :
    (base3r2cEval sc h0 h1 r0 r1 l0 l1).1 = (base3r2cEval sc h0 h1 l0 l1 r0 r1).1 /\
    (base3r2cEval sc h0 h1 r0 r1 l0 l1).2 = (base3r2cEval sc h0 h1 l0 l1 r0 r1).2.flip := by
  dsimp only [base3r2cEval]
  cases sc
  . by_cases hh : h0 = 1 /\ h1 = 1
    . by_cases hA : l0 = 0 /\ l1 = 0 /\ r0 = 1 /\ r1 = 0
      . by_cases hB : r0 = 0 /\ r1 = 0 /\ l0 = 1 /\ l1 = 0
        . omega
        . simp [hh, hA]; rfl
      . by_cases hB : r0 = 0 /\ r1 = 0 /\ l0 = 1 /\ l1 = 0
        . simp [hh, hB]; rfl
        . simp [hh, hA, hB]; rfl
    . simp [hh]; rfl
  . by_cases hh : h0 = 1 /\ h1 = 1
    . by_cases hA : l0 = 0 /\ l1 = 0 /\ r0 = 0 /\ r1 = 1
      . by_cases hB : r0 = 0 /\ r1 = 0 /\ l0 = 0 /\ l1 = 1
        . omega
        . simp [hh, hA]; rfl
      . by_cases hB : r0 = 0 /\ r1 = 0 /\ l0 = 0 /\ l1 = 1
        . simp [hh, hB]; rfl
        . simp [hh, hA, hB]; rfl
    . by_cases hh2 : h0 = 0 /\ h1 = 1
      . by_cases hA : l0 = 0 /\ l1 = 0 /\ r0 = 1 /\ r1 = 0
        . by_cases hB : r0 = 0 /\ r1 = 0 /\ l0 = 1 /\ l1 = 0
          . omega
          . simp [hh2, hA]; rfl
        . by_cases hB : r0 = 0 /\ r1 = 0 /\ l0 = 1 /\ l1 = 0
          . simp [hh2, hB]; rfl
          . simp [hh2, hA, hB]; rfl
      . simp [hh, hh2]; rfl

/-- The 3-robot, 2-color `phi = 1` base algorithm (`3r2c`). -/
def base3r2c : Algo Bool 1 where
  decide := base3r2cDecide
  equivariant v := by
    dsimp only [base3r2cDecide, View.rev]
    have h := base3r2cEval_rev v.selfCol (v.here false) (v.here true)
      (v.left 0 false) (v.left 0 true) (v.right 0 false) (v.right 0 true)
    exact And.intro h.1.symm (fun _ => h.2)

/-- Initial configuration for `base3r2c` on `ringTrack n hn`: robots `0` (`false`) and `1`
(`true`) at `w`, robot `2` (`false`) at `walk w d0 1`. -/
def base3r2cInitCfg (n : Nat) (hn : 3 <= n) (w : Fin n) (d0 : Bool) :
    Config (ringTrack n (by omega)) Bool 1 3 :=
  let T := ringTrack n (by omega)
  { pos := fun r => match r.val with | 0 => w | 1 => w | _ => walk T w d0 1,
    col := fun r => match r.val with | 0 => false | 1 => true | _ => false,
    crashed := fun _ => false, phase := fun _ => .look, snapDir := fun _ => true,
    snapView := fun r =>
      { selfCol := match r.val with | 0 => false | 1 => true | _ => false,
        here := emptyBag, left := fun _ => emptyBag, right := fun _ => emptyBag },
    nextCol := fun r => match r.val with | 0 => false | 1 => true | _ => false,
    nextMove := fun _ => .stay }

private def Inv3r2c (n : Nat) (hn : 3 <= n) (a b c : Fin 3) (p : Fin n) (d : Bool)
    (st : Fin 3) (k : Nat) (cfg : Config (ringTrack n (by omega)) Bool 1 3) : Prop :=
  let T := ringTrack n (by omega)
  Not (a = b) /\ Not (a = c) /\ Not (b = c) /\ (forall r, cfg.crashed r = false) /\
  match st.val with
  | 0 => ActiveStage base3r2c cfg a p (walk T p d 1) false true k /\
         IdleOk base3r2c cfg b true /\ cfg.pos b = p /\
         IdleOk base3r2c cfg c false /\ cfg.pos c = walk T p d 1
  | 1 => ActiveStage base3r2c cfg a (walk T p d 1) (walk T p d 2) true false k /\
         IdleOk base3r2c cfg b true /\ cfg.pos b = p /\
         IdleOk base3r2c cfg c false /\ cfg.pos c = walk T p d 1
  | _ => if 4 <= n then
           ActiveStage base3r2c cfg b p (walk T p d 1) true true k /\
           IdleOk base3r2c cfg c false /\ cfg.pos c = walk T p d 1 /\
           IdleOk base3r2c cfg a false /\ cfg.pos a = walk T p d 2
         else
           IdleOk base3r2c cfg b true /\ cfg.pos b = p /\
           IdleOk base3r2c cfg c false /\ cfg.pos c = walk T p d 1 /\
           IdleOk base3r2c cfg a false /\ cfg.pos a = walk T p d 2

private structure State3r2c (n : Nat) (hn : 3 <= n) (d0 : Bool)
    (cfg : Config (ringTrack n (by omega)) Bool 1 3) where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  p : Fin n
  st : Fin 3
  k : Nat
  hk : k <= 4
  hinv : Inv3r2c n hn a b c p d0 st k cfg

private theorem base3r2c_eval_stage0 {n : Nat} (hn : 3 <= n) (a b c : Fin 3)
    (hab : Not (a = b)) (hac : Not (a = c)) (hbc : Not (b = c))
    (p : Fin n) (d : Bool) (pos : Fin 3 -> Fin n) (col : Fin 3 -> Bool)
    (hpa : pos a = p) (hpb : pos b = p) (hpc : pos c = walk (ringTrack n (by omega)) p d 1)
    (hcb : col b = true) (hcc : col c = false) :
    (col a = false -> forall dir : Bool,
      let v := viewAt (ringTrack n (by omega)) 1 3 pos col a dir
      (base3r2c.decide v).1 = true /\
      forall p', MoveOutcome (ringTrack n (by omega)) p dir v (base3r2c.decide v).2 p' ->
        p' = walk (ringTrack n (by omega)) p d 1) /\
    (forall dir : Bool, base3r2c.decide (viewAt (ringTrack n (by omega)) 1 3 pos col b dir) = (true, .stay)) /\
    (forall dir : Bool, base3r2c.decide (viewAt (ringTrack n (by omega)) 1 3 pos col c dir) = (false, .stay)) := by
  let T := ringTrack n (by omega)
  have hv0 : ((0 : Fin 1).val + 1) = 1 := rfl
  have h1 := ringWalk_ne_self_3 hn p d
  have h1s := Ne.symm h1
  have h2 := ringWalk_ne_self_3 hn p (!d)
  have h2s := Ne.symm h2
  have h3 := ringWalk_true_ne_false_3 hn p d
  have h3s := Ne.symm h3
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro hca
    have hact := eval_active_both T base3r2c pos col a d (walk T p d 1) true (by
      let v := viewAt T 1 3 pos col a d
      have hdec : base3r2c.decide v = (true, .fwd) := by
        change base3r2cEval v.selfCol (v.here false) (v.here true) (v.left 0 false) (v.left 0 true)
          (v.right 0 false) (v.right 0 true) = (true, .fwd)
        dsimp only [v, viewAt, T]
        simp only [countAt_fin3_perm a b c hab hac hbc, hv0]
        simp [*]; rfl
      have hnsym : Not (v.left = v.right) := fun h => by
        have h0 := congrFun (congrFun h 0) false
        dsimp only [v, viewAt, T] at h0
        simp only [countAt_fin3_perm a b c hab hac hbc, hv0] at h0
        simp [*] at h0
      refine And.intro (by rw [hdec]) (fun p' hm => ?_)
      rw [hdec] at hm; cases hm with | inl hl => exact absurd hl.1 hnsym | inr hr => rw [hpa] at hr; exact hr.2)
    rw [hpa] at hact; exact hact
  . apply eval_idle_both T base3r2c pos col b d true
    cases hca : col a
    . change base3r2cEval _ _ _ _ _ _ _ = (true, .stay); dsimp only [viewAt, T]
      simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl
    . change base3r2cEval _ _ _ _ _ _ _ = (true, .stay); dsimp only [viewAt, T]
      simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl
  . apply eval_idle_both T base3r2c pos col c d false
    change base3r2cEval _ _ _ _ _ _ _ = (false, .stay); dsimp only [viewAt, T]
    simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl

private theorem base3r2c_eval_stage1 {n : Nat} (hn : 3 <= n) (a b c : Fin 3)
    (hab : Not (a = b)) (hac : Not (a = c)) (hbc : Not (b = c))
    (p : Fin n) (d : Bool) (pos : Fin 3 -> Fin n) (col : Fin 3 -> Bool)
    (hpa : pos a = walk (ringTrack n (by omega)) p d 1)
    (hpb : pos b = p) (hpc : pos c = walk (ringTrack n (by omega)) p d 1)
    (hcb : col b = true) (hcc : col c = false) :
    (col a = true -> forall dir : Bool,
      let v := viewAt (ringTrack n (by omega)) 1 3 pos col a dir
      (base3r2c.decide v).1 = false /\
      forall p', MoveOutcome (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 1)
        dir v (base3r2c.decide v).2 p' -> p' = walk (ringTrack n (by omega)) p d 2) /\
    (forall dir : Bool, base3r2c.decide (viewAt (ringTrack n (by omega)) 1 3 pos col b dir) = (true, .stay)) /\
    (forall dir : Bool, base3r2c.decide (viewAt (ringTrack n (by omega)) 1 3 pos col c dir) = (false, .stay)) := by
  let T := ringTrack n (by omega)
  have hv0 : ((0 : Fin 1).val + 1) = 1 := rfl
  have h1 := ringWalk_ne_self_3 hn p d
  have h1s := Ne.symm h1
  have h2 := ringWalk_ne_self_3 hn p (!d)
  have h2s := Ne.symm h2
  have h3 := ringWalk_true_ne_false_3 hn p d
  have h3s := Ne.symm h3
  have h4 := ringWalk_two_ne_self_3 hn p d
  have h4s := Ne.symm h4
  have h5 := ringWalk_two_ne_one_3 hn p d
  have h5s := Ne.symm h5
  have hcan : walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 1) (!d) 1 = p :=
    ringWalk_cancel_step (by omega) p d
  have hw2 : walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 1) d 1 =
      walk (ringTrack n (by omega)) p d 2 := (walk_add (ringTrack n (by omega)) p d 1 1).symm
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro hca
    have hact := eval_active_both T base3r2c pos col a d (walk T p d 2) false (by
      let v := viewAt T 1 3 pos col a d
      have hdec : base3r2c.decide v = (false, .fwd) := by
        change base3r2cEval v.selfCol (v.here false) (v.here true) (v.left 0 false) (v.left 0 true)
          (v.right 0 false) (v.right 0 true) = (false, .fwd)
        dsimp only [v, viewAt, T]
        simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl
      have hnsym : Not (v.left = v.right) := fun h => by
        have h0 := congrFun (congrFun h 0) true
        dsimp only [v, viewAt, T] at h0
        simp only [countAt_fin3_perm a b c hab hac hbc, hv0] at h0
        simp [*] at h0
      refine And.intro (by rw [hdec]) (fun p' hm => ?_)
      rw [hdec] at hm; cases hm with
      | inl hl => exact absurd hl.1 hnsym | inr hr => rw [hpa] at hr; exact hr.2.trans hw2)
    rw [hpa] at hact; exact hact
  . apply eval_idle_both T base3r2c pos col b d true
    cases hca : col a
    . change base3r2cEval _ _ _ _ _ _ _ = (true, .stay); dsimp only [viewAt, T]
      simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl
    . change base3r2cEval _ _ _ _ _ _ _ = (true, .stay); dsimp only [viewAt, T]
      simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl
  . apply eval_idle_both T base3r2c pos col c d false
    cases hca : col a
    . change base3r2cEval _ _ _ _ _ _ _ = (false, .stay); dsimp only [viewAt, T]
      simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl
    . change base3r2cEval _ _ _ _ _ _ _ = (false, .stay); dsimp only [viewAt, T]
      simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl

private theorem base3r2c_eval_stage2_n4 {n : Nat} (hn : 4 <= n) (a b c : Fin 3)
    (hab : Not (a = b)) (hac : Not (a = c)) (hbc : Not (b = c))
    (p : Fin n) (d : Bool) (pos : Fin 3 -> Fin n) (col : Fin 3 -> Bool)
    (hpb : pos b = p) (hpc : pos c = walk (ringTrack n (by omega)) p d 1)
    (hpa : pos a = walk (ringTrack n (by omega)) p d 2)
    (hcb : col b = true) (hcc : col c = false) (hca : col a = false) :
    (forall dir : Bool,
      let v := viewAt (ringTrack n (by omega)) 1 3 pos col b dir
      (base3r2c.decide v).1 = true /\
      forall p', MoveOutcome (ringTrack n (by omega)) p dir v (base3r2c.decide v).2 p' ->
        p' = walk (ringTrack n (by omega)) p d 1) /\
    (forall dir : Bool, base3r2c.decide (viewAt (ringTrack n (by omega)) 1 3 pos col c dir) = (false, .stay)) /\
    (forall dir : Bool, base3r2c.decide (viewAt (ringTrack n (by omega)) 1 3 pos col a dir) = (false, .stay)) := by
  let T := ringTrack n (by omega)
  have hv0 : ((0 : Fin 1).val + 1) = 1 := rfl
  have h1 := ringWalk_ne_self_3 (by omega) p d; have h1s := Ne.symm h1
  have h2 := ringWalk_ne_self_3 (by omega) p (!d); have h2s := Ne.symm h2
  have h3 := ringWalk_true_ne_false_3 (by omega) p d; have h3s := Ne.symm h3
  have h4 := ringWalk_two_ne_self_3 (by omega) p d; have h4s := Ne.symm h4
  have h5 := ringWalk_two_ne_one_3 (by omega) p d; have h5s := Ne.symm h5
  have h6 := ringWalk_two_ne_opp_4 hn p d; have h6s := Ne.symm h6
  have hcan : walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 1) (!d) 1 = p :=
    ringWalk_cancel_step (by omega) p d
  have hw2 : walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 1) d 1 =
      walk (ringTrack n (by omega)) p d 2 := (walk_add (ringTrack n (by omega)) p d 1 1).symm
  have hw3ne1 : Not (walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 2) d 1 =
      walk (ringTrack n (by omega)) p d 1) := by
    intro h
    rw [<- walk_add (ringTrack n (by omega)) p d 2 1,
      Nat.add_comm 2 1, walk_add (ringTrack n (by omega)) p d 1 2] at h
    exact ringWalk_two_ne_self_3 (by omega) (walk (ringTrack n (by omega)) p d 1) d h
  have hw3ne1s := Ne.symm hw3ne1
  have hw3nep : Not (walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 2) d 1 = p) := by
    rw [<- walk_add (ringTrack n (by omega)) p d 2 1]
    intro h; cases d
    . rw [ringWalk_false_eq_true n (by omega) p 3 (by omega)] at h
      have heq := ringWalk_true_inj_lt n (by omega) p (n - 3) 0 (by omega) (by omega) h; omega
    . have heq := ringWalk_true_inj_lt n (by omega) p 3 0 (by omega) (by omega) h; omega
  refine And.intro ?_ (And.intro ?_ ?_)
  . have hact := eval_active_both T base3r2c pos col b d (walk T p d 1) true (by
      let v := viewAt T 1 3 pos col b d
      have hdec : base3r2c.decide v = (true, .fwd) := by
        change base3r2cEval v.selfCol (v.here false) (v.here true) (v.left 0 false) (v.left 0 true)
          (v.right 0 false) (v.right 0 true) = (true, .fwd)
        dsimp only [v, viewAt, T]
        simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl
      have hnsym : Not (v.left = v.right) := fun h => by
        have h0 := congrFun (congrFun h 0) false
        dsimp only [v, viewAt, T] at h0
        simp only [countAt_fin3_perm a b c hab hac hbc, hv0] at h0
        simp [*] at h0
      refine And.intro (by rw [hdec]) (fun p' hm => ?_)
      rw [hdec] at hm; cases hm with | inl hl => exact absurd hl.1 hnsym | inr hr => rw [hpb] at hr; exact hr.2)
    rw [hpb] at hact; exact hact
  . apply eval_idle_both T base3r2c pos col c d false
    change base3r2cEval _ _ _ _ _ _ _ = (false, .stay); dsimp only [viewAt, T]
    simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl
  . apply eval_idle_both T base3r2c pos col a d false
    change base3r2cEval _ _ _ _ _ _ _ = (false, .stay); dsimp only [viewAt, T]
    simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl

private theorem base3r2c_eval_stage2_n3 (a b c : Fin 3)
    (hab : Not (a = b)) (hac : Not (a = c)) (hbc : Not (b = c))
    (p : Fin 3) (d : Bool) (pos : Fin 3 -> Fin 3) (col : Fin 3 -> Bool)
    (hpb : pos b = p) (hpc : pos c = walk (ringTrack 3 (by omega)) p d 1)
    (hpa : pos a = walk (ringTrack 3 (by omega)) p d 2)
    (hcb : col b = true) (hcc : col c = false) (hca : col a = false) :
    (forall dir : Bool, base3r2c.decide (viewAt (ringTrack 3 (by omega)) 1 3 pos col b dir) = (true, .stay)) /\
    (forall dir : Bool, base3r2c.decide (viewAt (ringTrack 3 (by omega)) 1 3 pos col c dir) = (false, .stay)) /\
    (forall dir : Bool, base3r2c.decide (viewAt (ringTrack 3 (by omega)) 1 3 pos col a dir) = (false, .stay)) := by
  let T := ringTrack 3 (by omega)
  have hv0 : ((0 : Fin 1).val + 1) = 1 := rfl
  have h1 := ringWalk_ne_self_3 (by omega) p d; have h1s := Ne.symm h1
  have h2 := ringWalk_ne_self_3 (by omega) p (!d); have h2s := Ne.symm h2
  have h3 := ringWalk_true_ne_false_3 (by omega) p d; have h3s := Ne.symm h3
  have h4 := ringWalk_two_ne_self_3 (by omega) p d; have h4s := Ne.symm h4
  have h5 := ringWalk_two_ne_one_3 (by omega) p d; have h5s := Ne.symm h5
  have hcan := ringWalk_cancel_step (by omega) p d
  have hw2 : walk T (walk T p d 1) d 1 = walk T p d 2 := (walk_add T p d 1 1).symm
  have h2opp := ringWalk_two_eq_opp_n3 p d
  refine And.intro ?_ (And.intro ?_ ?_)
  . apply eval_idle_both T base3r2c pos col b d true
    change base3r2cEval _ _ _ _ _ _ _ = (true, .stay); dsimp only [viewAt, T]
    simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl
  . apply eval_idle_both T base3r2c pos col c d false
    change base3r2cEval _ _ _ _ _ _ _ = (false, .stay); dsimp only [viewAt, T]
    simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl
  . apply eval_idle_both T base3r2c pos col a d false
    change base3r2cEval _ _ _ _ _ _ _ = (false, .stay); dsimp only [viewAt, T]
    simp only [countAt_fin3_perm a b c hab hac hbc, hv0]; simp [*]; rfl

private theorem inv3r2c_step {n : Nat} {hn : 3 <= n} {a b c : Fin 3} {p : Fin n} {d : Bool}
    {st : Fin 3} {k : Nat} {act : Fin 3 -> Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) Bool 1 3}
    (hinv : Inv3r2c n hn a b c p d st k cfg)
    (hstep : AsyncStep (ringTrack n (by omega)) base3r2c 0 act cfg cfg') :
    (st = 0 -> (act a = false -> Inv3r2c n hn a b c p d 0 k cfg') /\
      (act a = true -> match k with
        | 0 => Inv3r2c n hn a b c p d 1 2 cfg'
        | k' + 1 => Inv3r2c n hn a b c p d 0 k' cfg')) /\
    (st = 1 -> (act a = false -> Inv3r2c n hn a b c p d 1 k cfg') /\
      (act a = true -> match k with
        | 0 => exists k2, k2 <= 4 /\ Inv3r2c n hn a b c p d 2 k2 cfg'
        | k' + 1 => Inv3r2c n hn a b c p d 1 k' cfg')) /\
    (st = 2 ->
      if _hn4 : 4 <= n then
        (act b = false -> Inv3r2c n hn a b c p d 2 k cfg') /\
        (act b = true -> match k with
          | 0 => exists k0, k0 <= 4 /\ Inv3r2c n hn c b a (walk (ringTrack n (by omega)) p d 1) d 0 k0 cfg'
          | k' + 1 => Inv3r2c n hn a b c p d 2 k' cfg')
      else Inv3r2c n hn a b c p d 2 k cfg') := by
  let T := ringTrack n (by omega)
  have hab := hinv.1; have hac := hinv.2.1; have hbc := hinv.2.2.1
  have hnc' := async_zero_crashed hstep; have hbody := hinv.2.2.2.2
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro hst0; rw [congrArg Fin.val hst0] at hbody
    have hact_a := hbody.1; have hid_b := hbody.2.1; have hpb := hbody.2.2.1
    have hid_c := hbody.2.2.2.1; have hpc := hbody.2.2.2.2
    have hcol_le := activeStage_col_le4 hact_a
    have hev := base3r2c_eval_stage0 hn a b c hab hac hbc p d cfg.pos cfg.col hact_a.1 hpb hpc hid_b.1 hid_c.1
    have hst_b := idleOk_step hid_b hstep hev.2.1; have hst_c := idleOk_step hid_c hstep hev.2.2
    have ha_step := activeStage_step hact_a hstep (hnc' a) (fun hk2 => hev.1 (hcol_le.2.1 (by rw [hk2]; omega)))
    constructor
    . intro hna; refine And.intro hab (And.intro hac (And.intro hbc (And.intro hnc' ?_)))
      exact And.intro (ha_step.1 hna) (And.intro hst_b.1 (And.intro (hst_b.2.trans hpb)
        (And.intro hst_c.1 (hst_c.2.trans hpc))))
    . intro ha; have ha' := ha_step.2 ha
      cases k with
      | zero =>
        refine And.intro hab (And.intro hac (And.intro hbc (And.intro hnc' ?_)))
        exact And.intro (And.intro ha'.1 (And.intro ha'.2.2 ha'.2.1))
          (And.intro hst_b.1 (And.intro (hst_b.2.trans hpb) (And.intro hst_c.1 (hst_c.2.trans hpc))))
      | succ k' =>
        refine And.intro hab (And.intro hac (And.intro hbc (And.intro hnc' ?_)))
        exact And.intro ha' (And.intro hst_b.1 (And.intro (hst_b.2.trans hpb)
          (And.intro hst_c.1 (hst_c.2.trans hpc))))
  . intro hst1; rw [congrArg Fin.val hst1] at hbody
    have hact_a := hbody.1; have hid_b := hbody.2.1; have hpb := hbody.2.2.1
    have hid_c := hbody.2.2.2.1; have hpc := hbody.2.2.2.2
    have hcol_le := activeStage_col_le4 hact_a
    have hev := base3r2c_eval_stage1 hn a b c hab hac hbc p d cfg.pos cfg.col hact_a.1 hpb hpc hid_b.1 hid_c.1
    have hst_b := idleOk_step hid_b hstep hev.2.1; have hst_c := idleOk_step hid_c hstep hev.2.2
    have ha_step := activeStage_step hact_a hstep (hnc' a) (fun hk2 => hev.1 (hcol_le.2.1 (by rw [hk2]; omega)))
    constructor
    . intro hna; refine And.intro hab (And.intro hac (And.intro hbc (And.intro hnc' ?_)))
      exact And.intro (ha_step.1 hna) (And.intro hst_b.1 (And.intro (hst_b.2.trans hpb)
        (And.intro hst_c.1 (hst_c.2.trans hpc))))
    . intro ha; have ha' := ha_step.2 ha
      cases k with
      | zero =>
        have hid_a : IdleOk base3r2c cfg' a false := And.intro ha'.2.1 (by rw [ha'.2.2]; trivial)
        by_cases hn4 : 4 <= n
        . cases activeStage_of_idleOk (hst_b.2.trans hpb) hst_b.1
              (pDst := walk T p d 1) (cDst := true) with | intro k2 hk2 =>
          refine Exists.intro k2 (And.intro hk2.1 (And.intro hab (And.intro hac (And.intro hbc (And.intro hnc' ?_)))))
          change if 4 <= n then _ else _; rw [ite_eq_left hn4]
          exact And.intro hk2.2 (And.intro hst_c.1 (And.intro (hst_c.2.trans hpc) (And.intro hid_a ha'.1)))
        . refine Exists.intro 0 (And.intro (Nat.zero_le 4)
            (And.intro hab (And.intro hac (And.intro hbc (And.intro hnc' ?_)))))
          change if 4 <= n then _ else _; rw [ite_eq_right hn4]
          exact And.intro hst_b.1 (And.intro (hst_b.2.trans hpb)
            (And.intro hst_c.1 (And.intro (hst_c.2.trans hpc) (And.intro hid_a ha'.1))))
      | succ k' =>
        refine And.intro hab (And.intro hac (And.intro hbc (And.intro hnc' ?_)))
        exact And.intro ha' (And.intro hst_b.1 (And.intro (hst_b.2.trans hpb)
          (And.intro hst_c.1 (hst_c.2.trans hpc))))
  . intro hst2; rw [congrArg Fin.val hst2] at hbody
    by_cases hn4 : 4 <= n
    . rw [dite_eq_left hn4]
      change if 4 <= n then _ else _ at hbody; rw [ite_eq_left hn4] at hbody
      have hact_b := hbody.1; have hid_c := hbody.2.1; have hpc := hbody.2.2.1
      have hid_a := hbody.2.2.2.1; have hpa := hbody.2.2.2.2
      have hcb : cfg.col b = true := by
        have hcol_b := activeStage_col_le4 hact_b
        cases hk : k
        . rw [hk] at hcol_b; exact hcol_b.2.2 rfl
        . rw [hk] at hcol_b; exact hcol_b.2.1 (by omega)
      have hev := base3r2c_eval_stage2_n4 hn4 a b c hab hac hbc p d cfg.pos cfg.col
        hact_b.1 hpc hpa hcb hid_c.1 hid_a.1
      have hst_c := idleOk_step hid_c hstep hev.2.1; have hst_a := idleOk_step hid_a hstep hev.2.2
      have hb_step := activeStage_step hact_b hstep (hnc' b) (fun _ => hev.1)
      constructor
      . intro hnb; refine And.intro hab (And.intro hac (And.intro hbc (And.intro hnc' ?_)))
        change if 4 <= n then _ else _; rw [ite_eq_left hn4]
        exact And.intro (hb_step.1 hnb) (And.intro hst_c.1 (And.intro (hst_c.2.trans hpc)
          (And.intro hst_a.1 (hst_a.2.trans hpa))))
      . intro hb; have hb' := hb_step.2 hb
        cases k with
        | zero =>
          have hid_b : IdleOk base3r2c cfg' b true := And.intro hb'.2.1 (by rw [hb'.2.2]; trivial)
          have hwalk2 : walk T (walk T p d 1) d 1 = walk T p d 2 := (walk_add T p d 1 1).symm
          cases activeStage_of_idleOk (hst_c.2.trans hpc) hst_c.1
              (pDst := walk T (walk T p d 1) d 1) (cDst := true) with | intro k0 hk0 =>
          refine Exists.intro k0 (And.intro hk0.1
            (And.intro (Ne.symm hbc) (And.intro (Ne.symm hac) (And.intro (Ne.symm hab) (And.intro hnc' ?_)))))
          exact And.intro hk0.2 (And.intro hid_b (And.intro hb'.1
            (And.intro hst_a.1 ((hst_a.2.trans hpa).trans hwalk2.symm))))
        | succ k' =>
          refine And.intro hab (And.intro hac (And.intro hbc (And.intro hnc' ?_)))
          change if 4 <= n then _ else _; rw [ite_eq_left hn4]
          exact And.intro hb' (And.intro hst_c.1 (And.intro (hst_c.2.trans hpc)
            (And.intro hst_a.1 (hst_a.2.trans hpa))))
    . rw [dite_eq_right hn4]
      have hn3 : n = 3 := by omega
      subst hn3
      change if 4 <= 3 then _ else _ at hbody; rw [ite_eq_right (by omega : Not (4 <= 3))] at hbody
      have hev := base3r2c_eval_stage2_n3 a b c hab hac hbc p d cfg.pos cfg.col
        hbody.2.1 hbody.2.2.2.1 hbody.2.2.2.2.2 hbody.1.1 hbody.2.2.1.1 hbody.2.2.2.2.1.1
      have hst_b := idleOk_step hbody.1 hstep hev.1
      have hst_c := idleOk_step hbody.2.2.1 hstep hev.2.1
      have hst_a := idleOk_step hbody.2.2.2.2.1 hstep hev.2.2
      refine And.intro hab (And.intro hac (And.intro hbc (And.intro hnc' ?_)))
      change if 4 <= 3 then _ else _; rw [ite_eq_right (by omega : Not (4 <= 3))]
      exact And.intro hst_b.1 (And.intro (hst_b.2.trans hbody.2.1)
        (And.intro hst_c.1 (And.intro (hst_c.2.trans hbody.2.2.2.1)
          (And.intro hst_a.1 (hst_a.2.trans hbody.2.2.2.2.2)))))

/-- **Theorem 11 (`phi = 1`, crash-free base):** `base3r2c` solves perpetual exploration in `ASYNC`
for `3 <= n` with `3` robots and `2` colors (`0` crashes). -/
theorem base3r2c_solves_async (n : Nat) (hn : 3 <= n) (w : Fin n) (d0 : Bool) :
    SolvesFrom (ringTrack n (by omega)) .async base3r2c 0 (base3r2cInitCfg n hn w d0) := by
  let T := ringTrack n (by omega)
  refine And.intro (fun _ => rfl) (And.intro (fun _ => rfl) fun posAt hfair => ?_)
  cases hfair with | intro e hposAt =>
  have hst_case : forall st : Fin 3, st = 0 \/ st = 1 \/ st = 2 := fun st => by
    have h := st.isLt
    by_cases h0 : st.val = 0
    . left; exact Fin.ext h0
    . by_cases h1 : st.val = 1
      . right; left; exact Fin.ext h1
      . right; right; exact Fin.ext (by omega)
  have hinv_init : State3r2c n hn d0 (e.cfg 0) :=
    { a := 0, b := 1, c := 2, p := w, st := 0, k := 2, hk := by omega,
      hinv := by rw [e.init]; exact And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
        (And.intro (fun _ => rfl) (And.intro (And.intro rfl (And.intro rfl rfl))
          (And.intro (And.intro rfl trivial) (And.intro rfl (And.intro (And.intro rfl trivial) rfl))))))) }
  let stateAll : forall t, State3r2c n hn d0 (e.cfg t) := Nat.rec hinv_init (fun t s =>
    let hs := inv3r2c_step s.hinv (e.steps t)
    if hst0 : s.st.val = 0 then
      let hst : s.st = 0 := Fin.ext hst0
      if ha : e.act t s.a = true then
        match hk : s.k, s.hk, (hs.1 hst).2 ha with
        | 0, _, h => State3r2c.mk s.a s.b s.c s.p 1 2 (by omega) h
        | k' + 1, hk', h => State3r2c.mk s.a s.b s.c s.p 0 k' (by omega) h
      else
        State3r2c.mk s.a s.b s.c s.p 0 s.k s.hk
          ((hs.1 hst).1 (by cases hb : e.act t s.a; rfl; exact absurd hb ha))
    else if hst1 : s.st.val = 1 then
      let hst : s.st = 1 := Fin.ext hst1
      if ha : e.act t s.a = true then
        match hk : s.k, s.hk, (hs.2.1 hst).2 ha with
        | 0, _, h => State3r2c.mk s.a s.b s.c s.p 2 (Classical.choose h)
            (Classical.choose_spec h).1 (Classical.choose_spec h).2
        | k' + 1, hk', h => State3r2c.mk s.a s.b s.c s.p 1 k' (by omega) h
      else
        State3r2c.mk s.a s.b s.c s.p 1 s.k s.hk
          ((hs.2.1 hst).1 (by cases hb : e.act t s.a; rfl; exact absurd hb ha))
    else
      let hst : s.st = 2 := by have hl := s.st.isLt; exact Fin.ext (by omega)
      if hn4 : 4 <= n then
        have hv := hs.2.2 hst
        let hs2_act : (e.act t s.b = false -> Inv3r2c n hn s.a s.b s.c s.p d0 2 s.k (e.cfg (t + 1))) /\
            (e.act t s.b = true -> match s.k with
              | 0 => exists k0, k0 <= 4 /\ Inv3r2c n hn s.c s.b s.a (walk T s.p d0 1) d0 0 k0 (e.cfg (t + 1))
              | k' + 1 => Inv3r2c n hn s.a s.b s.c s.p d0 2 k' (e.cfg (t + 1))) := by
          rw [dite_eq_left hn4] at hv; exact hv
        if hb : e.act t s.b = true then
          match hk : s.k, s.hk, hs2_act.2 hb with
          | 0, _, h => State3r2c.mk s.c s.b s.a (walk T s.p d0 1) 0
              (Classical.choose h) (Classical.choose_spec h).1 (Classical.choose_spec h).2
          | k' + 1, hk', h => State3r2c.mk s.a s.b s.c s.p 2 k' (by omega) h
        else
          State3r2c.mk s.a s.b s.c s.p 2 s.k s.hk
            (hs2_act.1 (by cases hbv : e.act t s.b; rfl; exact absurd hbv hb))
      else
        State3r2c.mk s.a s.b s.c s.p 2 s.k s.hk
          (by have hv := hs.2.2 hst; rw [dite_eq_right hn4] at hv; exact hv))
  have adv0 : forall k t0 a b c p, k <= 4 -> Inv3r2c n hn a b c p d0 0 k (e.cfg t0) ->
      exists t1, t0 <= t1 /\ Inv3r2c n hn a b c p d0 1 2 (e.cfg t1) := fun k t0 a b c p _ =>
    fair_wait_act e a (fun j c' => Inv3r2c n hn a b c p d0 0 j c')
      (fun c' => Inv3r2c n hn a b c p d0 1 2 c')
      (fun t ht => (inv3r2c_step ht (e.steps t)).1 rfl) (fun _ t ht => (inv3r2c_step ht (e.steps t)).1 rfl) k t0
  have adv1 : forall k t0 a b c p, k <= 4 -> Inv3r2c n hn a b c p d0 1 k (e.cfg t0) ->
      exists t2, t0 <= t2 /\ exists k2, k2 <= 4 /\ Inv3r2c n hn a b c p d0 2 k2 (e.cfg t2) :=
    fun k t0 a b c p _ =>
    fair_wait_act e a (fun j c' => Inv3r2c n hn a b c p d0 1 j c')
      (fun c' => exists k2, k2 <= 4 /\ Inv3r2c n hn a b c p d0 2 k2 c')
      (fun t ht => (inv3r2c_step ht (e.steps t)).2.1 rfl) (fun _ t ht => (inv3r2c_step ht (e.steps t)).2.1 rfl) k t0
  by_cases hn4 : 4 <= n
  . have adv2 : forall k t0 a b c p, k <= 4 -> Inv3r2c n hn a b c p d0 2 k (e.cfg t0) ->
        exists t3, t0 <= t3 /\ exists k0, k0 <= 4 /\
          Inv3r2c n hn c b a (walk T p d0 1) d0 0 k0 (e.cfg t3) := fun k t0 a b c p _ =>
      fair_wait_act e b (fun j c' => Inv3r2c n hn a b c p d0 2 j c')
        (fun c' => exists k0, k0 <= 4 /\ Inv3r2c n hn c b a (walk T p d0 1) d0 0 k0 c')
        (fun t ht => by have hs2 := (inv3r2c_step ht (e.steps t)).2.2 rfl; rw [dite_eq_left hn4] at hs2; exact hs2)
        (fun _ t ht => by
          have hs2 := (inv3r2c_step ht (e.steps t)).2.2 rfl; rw [dite_eq_left hn4] at hs2; exact hs2) k t0
    have shift0 : forall (m t0 : Nat) (a b c : Fin 3) (p : Fin n) (k : Nat),
        k <= 4 -> Inv3r2c n hn a b c p d0 0 k (e.cfg t0) ->
        exists t a' b' c' k', t0 <= t /\ k' <= 4 /\
          Inv3r2c n hn a' b' c' (walk T p d0 m) d0 0 k' (e.cfg t) := by
      intro m; induction m with
      | zero => intro t0 a b c p k hk hinv; exact Exists.intro t0 (Exists.intro a (Exists.intro b
          (Exists.intro c (Exists.intro k (And.intro (Nat.le_refl _) (And.intro hk hinv))))))
      | succ m ih =>
        intro t0 a b c p k hk hinv
        cases adv0 k t0 a b c p hk hinv with | intro t1 ht1 =>
        cases adv1 2 t1 a b c p (by omega) ht1.2 with | intro t2 ht2 => cases ht2.2 with | intro k2 hk2 =>
        cases adv2 k2 t2 a b c p hk2.1 hk2.2 with | intro t3 ht3 => cases ht3.2 with | intro k0 hk0 =>
        cases ih t3 c b a (walk T p d0 1) k0 hk0.1 hk0.2 with | intro t' hw =>
        cases hw with | intro a' hw => cases hw with | intro b' hw =>
        cases hw with | intro c' hw => cases hw with | intro k' hw =>
        rw [show walk T (walk T p d0 1) d0 m = walk T p d0 (m + 1) by rw [<- walk_add, Nat.add_comm]] at hw
        exact Exists.intro t' (Exists.intro a' (Exists.intro b' (Exists.intro c' (Exists.intro k'
          (And.intro (Nat.le_trans ht1.1 (Nat.le_trans ht2.1 (Nat.le_trans ht3.1 hw.1))) hw.2)))))
    intro v t0
    let s := stateAll t0
    have reach0 : exists t1 a1 b1 c1 p1 k1, t0 <= t1 /\ k1 <= 4 /\
        Inv3r2c n hn a1 b1 c1 p1 d0 0 k1 (e.cfg t1) := by
      cases hst_case s.st with
      | inl h0 => exact Exists.intro t0 (Exists.intro s.a (Exists.intro s.b (Exists.intro s.c
          (Exists.intro s.p (Exists.intro s.k (And.intro (Nat.le_refl _)
            (And.intro s.hk (by rw [<- h0]; exact s.hinv))))))))
      | inr h12 => cases h12 with
        | inl h1 =>
          cases adv1 s.k t0 s.a s.b s.c s.p s.hk (by rw [<- h1]; exact s.hinv) with | intro t2 ht2 =>
          cases ht2.2 with | intro k2 hk2 =>
          cases adv2 k2 t2 s.a s.b s.c s.p hk2.1 hk2.2 with | intro t3 ht3 => cases ht3.2 with | intro k0 hk0 =>
          exact Exists.intro t3 (Exists.intro s.c (Exists.intro s.b (Exists.intro s.a
            (Exists.intro (walk T s.p d0 1) (Exists.intro k0 (And.intro (Nat.le_trans ht2.1 ht3.1) hk0))))))
        | inr h2 =>
          cases adv2 s.k t0 s.a s.b s.c s.p s.hk (by rw [<- h2]; exact s.hinv) with | intro t3 ht3 =>
          cases ht3.2 with | intro k0 hk0 =>
          exact Exists.intro t3 (Exists.intro s.c (Exists.intro s.b (Exists.intro s.a
            (Exists.intro (walk T s.p d0 1) (Exists.intro k0 (And.intro ht3.1 hk0))))))
    cases reach0 with | intro t1 h1 => cases h1 with | intro a1 h1 =>
    cases h1 with | intro b1 h1 => cases h1 with | intro c1 h1 =>
    cases h1 with | intro p1 h1 => cases h1 with | intro k1 h1 =>
    cases ringReachable_all n (by omega) p1 d0 v 0 with | intro m hm =>
    cases shift0 m t1 a1 b1 c1 p1 k1 h1.2.1 h1.2.2 with | intro tf hf =>
    cases hf with | intro af hf => cases hf with | intro bf hf =>
    cases hf with | intro cf hf => cases hf with | intro kf hf =>
    exact Exists.intro tf (And.intro (Nat.le_trans h1.1 hf.1) (Exists.intro af
      (by rw [hposAt tf, <- hm.2]; exact hf.2.2.2.2.2.2.1.1)))
  . have hn3 : n = 3 := by omega
    subst hn3
    intro v t0
    let s := stateAll t0
    have reach2 : exists t2 a2 b2 c2 p2 k2, t0 <= t2 /\ Inv3r2c 3 hn a2 b2 c2 p2 d0 2 k2 (e.cfg t2) := by
      cases hst_case s.st with
      | inl h0 =>
        cases adv0 s.k t0 s.a s.b s.c s.p s.hk (by rw [<- h0]; exact s.hinv) with | intro t1 ht1 =>
        cases adv1 2 t1 s.a s.b s.c s.p (by omega) ht1.2 with | intro t2 ht2 => cases ht2.2 with | intro k2 hk2 =>
        exact Exists.intro t2 (Exists.intro s.a (Exists.intro s.b (Exists.intro s.c
          (Exists.intro s.p (Exists.intro k2 (And.intro (Nat.le_trans ht1.1 ht2.1) hk2.2))))))
      | inr h12 => cases h12 with
        | inl h1 =>
          cases adv1 s.k t0 s.a s.b s.c s.p s.hk (by rw [<- h1]; exact s.hinv) with | intro t2 ht2 =>
          cases ht2.2 with | intro k2 hk2 =>
          exact Exists.intro t2 (Exists.intro s.a (Exists.intro s.b (Exists.intro s.c
            (Exists.intro s.p (Exists.intro k2 (And.intro ht2.1 hk2.2))))))
        | inr h2 => exact Exists.intro t0 (Exists.intro s.a (Exists.intro s.b (Exists.intro s.c
            (Exists.intro s.p (Exists.intro s.k (And.intro (Nat.le_refl _) (by rw [<- h2]; exact s.hinv)))))))
    cases reach2 with | intro t2 ht2 => cases ht2 with | intro a2 ht2 =>
    cases ht2 with | intro b2 ht2 => cases ht2 with | intro c2 ht2 =>
    cases ht2 with | intro p2 ht2 => cases ht2 with | intro k2 ht2 =>
    have hbody := ht2.2.2.2.2.2
    dsimp only at hbody
    rw [ite_eq_right (by omega : Not (4 <= 3))] at hbody
    have hne1 : Not (p2.val = (walk (ringTrack 3 (by omega)) p2 d0 1).val) :=
      fun h => ringWalk_ne_self_3 hn p2 d0 (Fin.ext h).symm
    have hne2 : Not ((walk (ringTrack 3 (by omega)) p2 d0 2).val = p2.val) :=
      fun h => ringWalk_two_ne_self_3 hn p2 d0 (Fin.ext h)
    have hne3 : Not ((walk (ringTrack 3 (by omega)) p2 d0 2).val =
        (walk (ringTrack 3 (by omega)) p2 d0 1).val) :=
      fun h => ringWalk_two_ne_one_3 hn p2 d0 (Fin.ext h)
    have hpv := p2.isLt; have hvv := v.isLt
    have hv1 := (walk (ringTrack 3 (by omega)) p2 d0 1).isLt
    have hv2 := (walk (ringTrack 3 (by omega)) p2 d0 2).isLt
    refine Exists.intro t2 (And.intro ht2.1 ?_)
    by_cases hvp : v.val = p2.val
    . exact Exists.intro b2 (by rw [hposAt t2, hbody.2.1]; exact (Fin.ext hvp).symm)
    . by_cases hv1' : v.val = (walk (ringTrack 3 (by omega)) p2 d0 1).val
      . exact Exists.intro c2 (by rw [hposAt t2, hbody.2.2.2.1]; exact (Fin.ext hv1').symm)
      . exact Exists.intro a2 (by rw [hposAt t2, hbody.2.2.2.2.2]; exact Fin.ext (by omega))

private def base2r2cEval (sc : Bool) (l1f r1f l2t r2t : Nat) : Prod Bool MoveDir :=
  if sc = true then
    if 0 < l1f /\ r1f = 0 then (true, .fwd)
    else if 0 < r1f /\ l1f = 0 then (true, .bwd)
    else (true, .stay)
  else
    if 0 < l2t /\ r2t = 0 then (false, .bwd)
    else if 0 < r2t /\ l2t = 0 then (false, .fwd)
    else (false, .stay)

/-- Exact multiset rule table for the 2-robot, 2-color `2 <= phi` base algorithm (`2r2c`). -/
def base2r2cDecide (phi : Nat) (hphi : 2 <= phi) (v : View Bool phi) : Prod Bool MoveDir :=
  let d1 : Fin phi := Fin.mk 0 (by omega); let d2 : Fin phi := Fin.mk 1 (by omega)
  base2r2cEval v.selfCol (v.left d1 false) (v.right d1 false) (v.left d2 true) (v.right d2 true)

private theorem base2r2cEval_sym_stay (sc : Bool) (r1f r2t : Nat) :
    (base2r2cEval sc r1f r1f r2t r2t).2 = .stay := by
  cases sc <;> dsimp only [base2r2cEval]
  . rw [ite_eq_right (by decide : Not (false = true))]
    by_cases h1 : 0 < r2t /\ r2t = 0
    . omega
    . by_cases h2 : 0 < r2t /\ r2t = 0
      . omega
      . rw [ite_eq_right h1, ite_eq_right h2]
  . rw [ite_eq_left (rfl : true = true)]
    by_cases h1 : 0 < r1f /\ r1f = 0
    . omega
    . by_cases h2 : 0 < r1f /\ r1f = 0
      . omega
      . rw [ite_eq_right h1, ite_eq_right h2]

/-- `base2r2cDecide` returns `.stay` on every symmetric view. -/
theorem base2r2c_sym_stay (phi : Nat) (hphi : 2 <= phi) (v : View Bool phi)
    (hsym : v.left = v.right) : (base2r2cDecide phi hphi v).2 = .stay := by
  have hl0 := congrFun (congrFun hsym (Fin.mk 0 (by omega))) false
  have hl1 := congrFun (congrFun hsym (Fin.mk 1 (by omega))) true
  change (base2r2cEval v.selfCol (v.left (Fin.mk 0 (by omega)) false)
    (v.right (Fin.mk 0 (by omega)) false) (v.left (Fin.mk 1 (by omega)) true)
    (v.right (Fin.mk 1 (by omega)) true)).2 = .stay
  rw [hl0, hl1]
  exact base2r2cEval_sym_stay v.selfCol (v.right (Fin.mk 0 (by omega)) false)
    (v.right (Fin.mk 1 (by omega)) true)

private theorem base2r2cEval_rev (sc : Bool) (l1f r1f l2t r2t : Nat) :
    (base2r2cEval sc r1f l1f r2t l2t).1 = (base2r2cEval sc l1f r1f l2t r2t).1 /\
    (base2r2cEval sc r1f l1f r2t l2t).2 = (base2r2cEval sc l1f r1f l2t r2t).2.flip := by
  dsimp only [base2r2cEval]
  cases sc
  . by_cases hA : 0 < l2t /\ r2t = 0
    . by_cases hB : 0 < r2t /\ l2t = 0
      . omega
      . simp [hA]; rfl
    . by_cases hB : 0 < r2t /\ l2t = 0
      . simp [hB]; rfl
      . simp [hA, hB]; rfl
  . by_cases hA : 0 < l1f /\ r1f = 0
    . by_cases hB : 0 < r1f /\ l1f = 0
      . omega
      . simp [hA]; rfl
    . by_cases hB : 0 < r1f /\ l1f = 0
      . simp [hB]; rfl
      . simp [hA, hB]; rfl

/-- The 2-robot, 2-color `2 <= phi` base algorithm (`2r2c`). -/
def base2r2c (phi : Nat) (hphi : 2 <= phi) : Algo Bool phi where
  decide := base2r2cDecide phi hphi
  equivariant v := by
    dsimp only [base2r2cDecide, View.rev]
    have h := base2r2cEval_rev v.selfCol (v.left (Fin.mk 0 (by omega)) false)
      (v.right (Fin.mk 0 (by omega)) false) (v.left (Fin.mk 1 (by omega)) true)
      (v.right (Fin.mk 1 (by omega)) true)
    exact And.intro h.1.symm (fun _ => h.2)

/-- Initial configuration for `base2r2c` on `ringTrack n hn`: robot `0` (`false`) at `w` and
robot `1` (`true`) at `walk w d0 1`. -/
def base2r2cInitCfg (n phi : Nat) (hn : 5 <= n) (w : Fin n) (d0 : Bool) :
    Config (ringTrack n (by omega)) Bool phi 2 :=
  let T := ringTrack n (by omega)
  { pos := fun r => match r.val with | 0 => w | _ => walk T w d0 1,
    col := fun r => match r.val with | 0 => false | _ => true,
    crashed := fun _ => false, phase := fun _ => .look, snapDir := fun _ => true,
    snapView := fun r =>
      { selfCol := match r.val with | 0 => false | _ => true,
        here := emptyBag, left := fun _ => emptyBag, right := fun _ => emptyBag },
    nextCol := fun r => match r.val with | 0 => false | _ => true, nextMove := fun _ => .stay }

private def Inv2r2c (n phi : Nat) (hn : 5 <= n) (hphi : 2 <= phi) (p : Fin n) (d : Bool)
    (st : Bool) (k : Nat) (cfg : Config (ringTrack n (by omega)) Bool phi 2) : Prop :=
  let T := ringTrack n (by omega)
  (forall r, cfg.crashed r = false) /\
  if st then
    ActiveStage (base2r2c phi hphi) cfg 0 p (walk T p d 1) false false k /\
    IdleOk (base2r2c phi hphi) cfg 1 true /\ cfg.pos 1 = walk T p d 2
  else
    ActiveStage (base2r2c phi hphi) cfg 1 (walk T p d 1) (walk T p d 2) true true k /\
    IdleOk (base2r2c phi hphi) cfg 0 false /\ cfg.pos 0 = p

private structure State2r2c (n phi : Nat) (hn : 5 <= n) (hphi : 2 <= phi) (d0 : Bool)
    (cfg : Config (ringTrack n (by omega)) Bool phi 2) where
  p : Fin n
  st : Bool
  k : Nat
  hk : k <= 4
  hinv : Inv2r2c n phi hn hphi p d0 st k cfg

private theorem base2r2c_eval_phase0 {n phi : Nat} (hn : 5 <= n) (hphi : 2 <= phi)
    (p : Fin n) (d : Bool) (pos : Fin 2 -> Fin n) (col : Fin 2 -> Bool)
    (hp0 : pos 0 = p) (hp1 : pos 1 = walk (ringTrack n (by omega)) p d 1)
    (hc0 : col 0 = false) (hc1 : col 1 = true) :
    (forall dir : Bool,
      let v := viewAt (ringTrack n (by omega)) phi 2 pos col 1 dir
      ((base2r2c phi hphi).decide v).1 = true /\
      forall p', MoveOutcome (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 1)
        dir v ((base2r2c phi hphi).decide v).2 p' -> p' = walk (ringTrack n (by omega)) p d 2) /\
    (forall dir : Bool,
      (base2r2c phi hphi).decide (viewAt (ringTrack n (by omega)) phi 2 pos col 0 dir) = (false, .stay)) := by
  let T := ringTrack n (by omega)
  have h1 := ringWalk_ne_self_3 (by omega) p d; have h1s := Ne.symm h1
  have h2 := ringWalk_ne_self_3 (by omega) p (!d); have h2s := Ne.symm h2
  have h3 := ringWalk_true_ne_false_3 (by omega) p d; have h3s := Ne.symm h3
  have h4 := ringWalk_two_ne_self_3 (by omega) p d; have h4s := Ne.symm h4
  have h5 := ringWalk_two_ne_one_3 (by omega) p d; have h5s := Ne.symm h5
  have hm2 := ringWalk_two_ne_self_3 (by omega) p (!d)
  have h1m2 : Not (walk (ringTrack n (by omega)) p d 1 = walk (ringTrack n (by omega)) p (!d) 2) :=
    fun h => ringWalk_two_ne_opp_4 (by omega) p (!d) (by rw [Bool.not_not]; exact h.symm)
  have hcan : walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 1) (!d) 1 = p :=
    ringWalk_cancel_step (by omega) p d
  have hw2 : walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 1) d 1 =
      walk (ringTrack n (by omega)) p d 2 := (walk_add (ringTrack n (by omega)) p d 1 1).symm
  have h_1m2 : walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 1) (!d) 2 =
      walk (ringTrack n (by omega)) p (!d) 1 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, walk_add (ringTrack n (by omega)) _ (!d) 1 1, hcan]
  refine And.intro ?_ ?_
  . have hact := eval_active_both T (base2r2c phi hphi) pos col 1 d (walk T p d 2) true (by
      let v := viewAt T phi 2 pos col 1 d
      have hdec : (base2r2c phi hphi).decide v = (true, .fwd) := by
        change base2r2cEval v.selfCol (v.left (Fin.mk 0 (by omega)) false)
          (v.right (Fin.mk 0 (by omega)) false) (v.left (Fin.mk 1 (by omega)) true)
          (v.right (Fin.mk 1 (by omega)) true) = (true, .fwd)
        dsimp only [v, viewAt, T]; simp only [countAt_fin2]; simp [*]; rfl
      have hnsym : Not (v.left = v.right) := fun h => by
        have h0 := congrFun (congrFun h (Fin.mk 0 (by omega))) false
        dsimp only [v, viewAt, T] at h0; simp only [countAt_fin2] at h0; simp [*] at h0
      refine And.intro (by rw [hdec]) (fun p' hm => ?_)
      rw [hdec] at hm; cases hm with | inl h => exact absurd h.1 hnsym | inr h => rw [hp1] at h; exact h.2.trans hw2)
    rw [hp1] at hact; exact hact
  . apply eval_idle_both T (base2r2c phi hphi) pos col 0 d false
    change base2r2cEval _ _ _ _ _ = (false, .stay)
    dsimp only [viewAt, T]; simp only [countAt_fin2]; simp [*]; rfl

private theorem base2r2c_eval_phase1 {n phi : Nat} (hn : 5 <= n) (hphi : 2 <= phi)
    (p : Fin n) (d : Bool) (pos : Fin 2 -> Fin n) (col : Fin 2 -> Bool)
    (hp0 : pos 0 = p) (hp1 : pos 1 = walk (ringTrack n (by omega)) p d 2)
    (hc0 : col 0 = false) (hc1 : col 1 = true) :
    (forall dir : Bool,
      let v := viewAt (ringTrack n (by omega)) phi 2 pos col 0 dir
      ((base2r2c phi hphi).decide v).1 = false /\
      forall p', MoveOutcome (ringTrack n (by omega)) p dir v ((base2r2c phi hphi).decide v).2 p' ->
        p' = walk (ringTrack n (by omega)) p d 1) /\
    (forall dir : Bool,
      (base2r2c phi hphi).decide (viewAt (ringTrack n (by omega)) phi 2 pos col 1 dir) = (true, .stay)) := by
  let T := ringTrack n (by omega)
  have h1 := ringWalk_ne_self_3 (by omega) p d; have h1s := Ne.symm h1
  have h4 := ringWalk_two_ne_self_3 (by omega) p d; have h4s := Ne.symm h4
  have h5 := ringWalk_two_ne_one_3 (by omega) p d; have h5s := Ne.symm h5
  have hm2 := ringWalk_two_ne_self_3 (by omega) p (!d)
  have h2m2 := ringWalk_two_ne_opp2_5 hn p d
  have h3 := ringWalk_three_ne_self_5 hn p d; have h3s := Ne.symm h3
  have hw3 : walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 2) d 1 =
      walk (ringTrack n (by omega)) p d 3 := (walk_add (ringTrack n (by omega)) p d 2 1).symm
  have hw1 : walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 2) (!d) 1 =
      walk (ringTrack n (by omega)) p d 1 := by
    rw [show walk (ringTrack n (by omega)) p d 2 =
        walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 1) d 1
      from (walk_add (ringTrack n (by omega)) p d 1 1).symm, ringWalk_cancel_step (by omega)]
  have h1w2 := ringWalk_two_ne_self_3 (by omega) (walk (ringTrack n (by omega)) p d 2) d
  have h1wm2 : walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 2) (!d) 2 = p := by
    rw [walk_add (ringTrack n (by omega)) (walk (ringTrack n (by omega)) p d 2) (!d) 1 1,
      hw1, ringWalk_cancel_step (by omega)]
  refine And.intro ?_ ?_
  . have hact := eval_active_both T (base2r2c phi hphi) pos col 0 d (walk T p d 1) false (by
      let v := viewAt T phi 2 pos col 0 d
      have hdec : (base2r2c phi hphi).decide v = (false, .fwd) := by
        change base2r2cEval v.selfCol (v.left (Fin.mk 0 (by omega)) false)
          (v.right (Fin.mk 0 (by omega)) false) (v.left (Fin.mk 1 (by omega)) true)
          (v.right (Fin.mk 1 (by omega)) true) = (false, .fwd)
        dsimp only [v, viewAt, T]; simp only [countAt_fin2]; simp [*]; rfl
      have hnsym : Not (v.left = v.right) := fun h => by
        have h0 := congrFun (congrFun h (Fin.mk 1 (by omega))) true
        dsimp only [v, viewAt, T] at h0; simp only [countAt_fin2] at h0; simp [*] at h0
      refine And.intro (by rw [hdec]) (fun p' hm => ?_)
      rw [hdec] at hm; cases hm with | inl h => exact absurd h.1 hnsym | inr h => rw [hp0] at h; exact h.2)
    rw [hp0] at hact; exact hact
  . apply eval_idle_both T (base2r2c phi hphi) pos col 1 d true
    change base2r2cEval _ _ _ _ _ = (true, .stay)
    dsimp only [viewAt, T]; simp only [countAt_fin2]; simp [*]; rfl

private theorem inv2r2c_step {n phi : Nat} {hn : 5 <= n} {hphi : 2 <= phi} {p : Fin n} {d : Bool}
    {st : Bool} {k : Nat} {act : Fin 2 -> Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) Bool phi 2}
    (hinv : Inv2r2c n phi hn hphi p d st k cfg)
    (hstep : AsyncStep (ringTrack n (by omega)) (base2r2c phi hphi) 0 act cfg cfg') :
    (st = false -> (act 1 = false -> Inv2r2c n phi hn hphi p d false k cfg') /\
      (act 1 = true -> match k with
        | 0 => exists k1, k1 <= 4 /\ Inv2r2c n phi hn hphi p d true k1 cfg'
        | k' + 1 => Inv2r2c n phi hn hphi p d false k' cfg')) /\
    (st = true -> (act 0 = false -> Inv2r2c n phi hn hphi p d true k cfg') /\
      (act 0 = true -> match k with
        | 0 => exists k0, k0 <= 4 /\ Inv2r2c n phi hn hphi (walk (ringTrack n (by omega)) p d 1) d false k0 cfg'
        | k' + 1 => Inv2r2c n phi hn hphi p d true k' cfg')) := by
  let T := ringTrack n (by omega)
  have hnc' := async_zero_crashed hstep; have hbody := hinv.2
  refine And.intro ?_ ?_
  . intro hst0; rw [hst0] at hbody
    change ActiveStage _ cfg 1 (walk T p d 1) (walk T p d 2) true true k /\ _ at hbody
    have hev := base2r2c_eval_phase0 hn hphi p d cfg.pos cfg.col hbody.2.2 hbody.1.1 hbody.2.1.1
      (by have hcl := activeStage_col_le4 hbody.1
          cases hk : k
          . rw [hk] at hcl; exact hcl.2.2 rfl
          . rw [hk] at hcl; exact hcl.2.1 (by omega))
    have hst0' := idleOk_step hbody.2.1 hstep hev.2
    have h1' := activeStage_step hbody.1 hstep (hnc' 1) (fun _ => hev.1)
    constructor
    . intro hna; refine And.intro hnc' ?_; change ActiveStage _ cfg' 1 (walk T p d 1) (walk T p d 2) true true k /\ _
      exact And.intro (h1'.1 hna) (And.intro hst0'.1 (hst0'.2.trans hbody.2.2))
    . intro ha; have ha' := h1'.2 ha
      cases k with
      | zero =>
        have hid1 : IdleOk (base2r2c phi hphi) cfg' 1 true := And.intro ha'.2.1 (by rw [ha'.2.2]; trivial)
        cases activeStage_of_idleOk (hst0'.2.trans hbody.2.2) hst0'.1
            (pDst := walk T p d 1) (cDst := false) with | intro k1 hk1 =>
        exact Exists.intro k1 (And.intro hk1.1 (And.intro hnc' (And.intro hk1.2 (And.intro hid1 ha'.1))))
      | succ k' =>
        refine And.intro hnc' ?_; change ActiveStage _ cfg' 1 (walk T p d 1) (walk T p d 2) true true _ /\ _
        exact And.intro ha' (And.intro hst0'.1 (hst0'.2.trans hbody.2.2))
  . intro hst1; rw [hst1] at hbody
    change ActiveStage _ cfg 0 p (walk T p d 1) false false k /\ _ at hbody
    have hev := base2r2c_eval_phase1 hn hphi p d cfg.pos cfg.col hbody.1.1 hbody.2.2
      (by have hcl := activeStage_col_le4 hbody.1
          cases hk : k
          . rw [hk] at hcl; exact hcl.2.2 rfl
          . rw [hk] at hcl; exact hcl.2.1 (by omega))
      hbody.2.1.1
    have hst1' := idleOk_step hbody.2.1 hstep hev.2
    have h0' := activeStage_step hbody.1 hstep (hnc' 0) (fun _ => hev.1)
    constructor
    . intro hna; refine And.intro hnc' ?_; change ActiveStage _ cfg' 0 p (walk T p d 1) false false k /\ _
      exact And.intro (h0'.1 hna) (And.intro hst1'.1 (hst1'.2.trans hbody.2.2))
    . intro ha; have ha' := h0'.2 ha
      cases k with
      | zero =>
        have hid0 : IdleOk (base2r2c phi hphi) cfg' 0 false := And.intro ha'.2.1 (by rw [ha'.2.2]; trivial)
        have hwalk2 : walk T (walk T p d 1) d 1 = walk T p d 2 := (walk_add T p d 1 1).symm
        cases activeStage_of_idleOk (hst1'.2.trans hbody.2.2) hst1'.1
            (pDst := walk T (walk T p d 1) d 2) (cDst := true) with | intro k0 hk0 =>
        have hk0_rw : ActiveStage (base2r2c phi hphi) cfg' 1
            (walk T (walk T p d 1) d 1) (walk T (walk T p d 1) d 2) true true k0 := by
          rw [hwalk2]; exact hk0.2
        exact Exists.intro k0 (And.intro hk0.1 (And.intro hnc'
          (And.intro hk0_rw (And.intro hid0 ha'.1))))
      | succ k' =>
        refine And.intro hnc' ?_; change ActiveStage _ cfg' 0 p (walk T p d 1) false false _ /\ _
        exact And.intro ha' (And.intro hst1'.1 (hst1'.2.trans hbody.2.2))

/-- **Theorem 11 (`2 <= phi`, crash-free base):** `base2r2c` solves perpetual exploration in
`ASYNC` for `5 <= n` with `2` robots and `2` colors (`0` crashes). -/
theorem base2r2c_solves_async (n phi : Nat) (hn : 5 <= n) (hphi : 2 <= phi)
    (w : Fin n) (d0 : Bool) :
    SolvesFrom (ringTrack n (by omega)) .async (base2r2c phi hphi) 0
      (base2r2cInitCfg n phi hn w d0) := by
  let T := ringTrack n (by omega)
  refine And.intro (fun _ => rfl) (And.intro (fun _ => rfl) fun posAt hfair => ?_)
  cases hfair with | intro e hposAt =>
  have hinv_init : State2r2c n phi hn hphi d0 (e.cfg 0) :=
    State2r2c.mk w false 2 (by omega) (by
      rw [e.init]
      exact And.intro (fun _ => rfl)
        (And.intro (And.intro rfl (And.intro rfl rfl)) (And.intro (And.intro rfl trivial) rfl)))
  let stateAll : forall t, State2r2c n phi hn hphi d0 (e.cfg t) := Nat.rec hinv_init (fun t s =>
    let hs := inv2r2c_step s.hinv (e.steps t)
    match hst : s.st with
    | false => if ha : e.act t 1 = true then
        match hk : s.k, s.hk, (hs.1 hst).2 ha with
        | 0, _, h => State2r2c.mk s.p true (Classical.choose h)
            (Classical.choose_spec h).1 (Classical.choose_spec h).2
        | k' + 1, hk', h => State2r2c.mk s.p false k' (by omega) h
      else
        State2r2c.mk s.p false s.k s.hk
          ((hs.1 hst).1 (by cases hb : e.act t 1; rfl; exact absurd hb ha))
    | true => if ha : e.act t 0 = true then
        match hk : s.k, s.hk, (hs.2 hst).2 ha with
        | 0, _, h => State2r2c.mk (walk T s.p d0 1) false (Classical.choose h)
            (Classical.choose_spec h).1 (Classical.choose_spec h).2
        | k' + 1, hk', h => State2r2c.mk s.p true k' (by omega) h
      else
        State2r2c.mk s.p true s.k s.hk
          ((hs.2 hst).1 (by cases hb : e.act t 0; rfl; exact absurd hb ha)))
  have adv0 : forall k t0 p, k <= 4 -> Inv2r2c n phi hn hphi p d0 false k (e.cfg t0) ->
      exists t1, t0 <= t1 /\ exists k1, k1 <= 4 /\ Inv2r2c n phi hn hphi p d0 true k1 (e.cfg t1) :=
    fun k t0 p _ =>
    fair_wait_act e 1 (fun j c' => Inv2r2c n phi hn hphi p d0 false j c')
      (fun c' => exists k1, k1 <= 4 /\ Inv2r2c n phi hn hphi p d0 true k1 c')
      (fun t ht => (inv2r2c_step ht (e.steps t)).1 rfl) (fun _ t ht => (inv2r2c_step ht (e.steps t)).1 rfl) k t0
  have adv1 : forall k t0 p, k <= 4 -> Inv2r2c n phi hn hphi p d0 true k (e.cfg t0) ->
      exists t2, t0 <= t2 /\ exists k0, k0 <= 4 /\
        Inv2r2c n phi hn hphi (walk T p d0 1) d0 false k0 (e.cfg t2) := fun k t0 p _ =>
    fair_wait_act e 0 (fun j c' => Inv2r2c n phi hn hphi p d0 true j c')
      (fun c' => exists k0, k0 <= 4 /\ Inv2r2c n phi hn hphi (walk T p d0 1) d0 false k0 c')
      (fun t ht => (inv2r2c_step ht (e.steps t)).2 rfl) (fun _ t ht => (inv2r2c_step ht (e.steps t)).2 rfl) k t0
  have shift0 : forall (m t0 : Nat) (p : Fin n) (k : Nat),
      k <= 4 -> Inv2r2c n phi hn hphi p d0 false k (e.cfg t0) ->
      exists t k', t0 <= t /\ k' <= 4 /\ Inv2r2c n phi hn hphi (walk T p d0 m) d0 false k' (e.cfg t) := by
    intro m; induction m with
    | zero =>
      intro t0 p k hk hinv; exact Exists.intro t0 (Exists.intro k (And.intro (Nat.le_refl _) (And.intro hk hinv)))
    | succ m ih =>
      intro t0 p k hk hinv
      cases adv0 k t0 p hk hinv with | intro t1 ht1 => cases ht1.2 with | intro k1 hk1 =>
      cases adv1 k1 t1 p hk1.1 hk1.2 with | intro t2 ht2 => cases ht2.2 with | intro k0 hk0 =>
      cases ih t2 (walk T p d0 1) k0 hk0.1 hk0.2 with | intro t' ht' => cases ht' with | intro k' hk' =>
      rw [show walk T (walk T p d0 1) d0 m = walk T p d0 (m + 1) by rw [<- walk_add, Nat.add_comm]] at hk'
      exact Exists.intro t' (Exists.intro k' (And.intro (Nat.le_trans ht1.1 (Nat.le_trans ht2.1 hk'.1)) hk'.2))
  intro v t0
  let s := stateAll t0
  have reach0 : exists t1 p1 k1, t0 <= t1 /\ k1 <= 4 /\ Inv2r2c n phi hn hphi p1 d0 false k1 (e.cfg t1) := by
    cases hst : s.st
    . exact Exists.intro t0 (Exists.intro s.p (Exists.intro s.k
        (And.intro (Nat.le_refl _) (And.intro s.hk (by rw [<- hst]; exact s.hinv)))))
    . cases adv1 s.k t0 s.p s.hk (by rw [<- hst]; exact s.hinv) with | intro t2 ht2 =>
      cases ht2.2 with | intro k0 hk0 =>
      exact Exists.intro t2 (Exists.intro (walk T s.p d0 1) (Exists.intro k0 (And.intro ht2.1 hk0)))
  cases reach0 with | intro t1 h1 => cases h1 with | intro p1 h1 => cases h1 with | intro k1 h1 =>
  cases ringReachable_all n (by omega) p1 d0 v 0 with | intro m hm =>
  cases shift0 m t1 p1 k1 h1.2.1 h1.2.2 with | intro tf hf => cases hf with | intro kf hf =>
  exact Exists.intro tf (And.intro (Nat.le_trans h1.1 hf.1) (Exists.intro 0
    (by rw [hposAt tf, <- hm.2]; exact hf.2.2.2.2.2)))

private theorem solves_ssync_of_async {T : Track} {Col : Type} [DecidableEq Col] {phi R f : Nat}
    {alg : Algo Col phi} {cfg0 : Config T Col phi R}
    (hasync : SolvesFrom T .async alg f cfg0) : SolvesFrom T .ssync alg f cfg0 := by
  refine And.intro hasync.1 (And.intro hasync.2.1 fun posAt hfair => ?_)
  cases hfair with | intro es hes =>
  cases fairSsync_to_fairAsync es with | intro ea hea =>
  have hperp := hasync.2.2 (fun k => (ea.cfg k).pos) (Exists.intro ea (fun _ => rfl))
  intro v t0
  cases hperp v (3 * t0) with | intro k hk => cases hk.2 with | intro r hr =>
  refine Exists.intro (k / 3) (And.intro (by omega) (Exists.intro r ?_))
  rw [hes (k / 3)]
  have hmod : k = 3 * (k / 3) \/ k = 3 * (k / 3) + 1 \/ k = 3 * (k / 3) + 2 := by omega
  rcases hmod with h0 | h1 | h2
  . rw [<- (hea (k / 3)).1, <- h0]; exact hr
  . rw [<- (hea (k / 3)).2.1, <- h1]; exact hr
  . rw [<- (hea (k / 3)).2.2, <- h2]; exact hr

/-- **Theorem 11 (`phi = 1`, `ASYNC`):** `(f + 1) * 3 = 3 * f + 3` robots with `2 * f + 2` colors
achieve perpetual exploration on rings of size `3 <= n` under `<= f` crashes in `ASYNC`. -/
theorem thm11_phi1_async (n f : Nat) (hn : 3 <= n) (w : Fin n) (d0 : Bool) :
    SolvesFrom (ringTrack n (by omega)) .async (groupAlgo f base3r2c base3r2c_sym_stay) f
      (groupInitCfg f (by omega) (base3r2cInitCfg n hn w d0)) :=
  groupLift_async (by omega) (by omega) base3r2c base3r2c_sym_stay
    (base3r2cInitCfg n hn w d0) (base3r2c_solves_async n hn w d0)

/-- **Theorem 11 (`phi = 1`, `SSYNC`):** `3 * f + 3` robots with `2 * f + 2` colors achieve
perpetual exploration on rings of size `3 <= n` under `<= f` crashes in `SSYNC`. -/
theorem thm11_phi1_ssync (n f : Nat) (hn : 3 <= n) (w : Fin n) (d0 : Bool) :
    SolvesFrom (ringTrack n (by omega)) .ssync (groupAlgo f base3r2c base3r2c_sym_stay) f
      (groupInitCfg f (by omega) (base3r2cInitCfg n hn w d0)) :=
  solves_ssync_of_async (thm11_phi1_async n f hn w d0)

/-- **Theorem 11 (`2 <= phi`, `ASYNC`):** `(f + 1) * 2 = 2 * f + 2` robots with `2 * f + 2` colors
achieve perpetual exploration on rings of size `5 <= n` under `<= f` crashes in `ASYNC`. -/
theorem thm11_phi_ge2_async (n f phi : Nat) (hn : 5 <= n) (hphi : 2 <= phi)
    (w : Fin n) (d0 : Bool) :
    SolvesFrom (ringTrack n (by omega)) .async
      (groupAlgo f (base2r2c phi hphi) (base2r2c_sym_stay phi hphi)) f
      (groupInitCfg f (by omega) (base2r2cInitCfg n phi hn w d0)) :=
  groupLift_async (by omega) (by omega) (base2r2c phi hphi) (base2r2c_sym_stay phi hphi)
    (base2r2cInitCfg n phi hn w d0) (base2r2c_solves_async n phi hn hphi w d0)

/-- **Theorem 11 (`2 <= phi`, `SSYNC`):** `2 * f + 2` robots with `2 * f + 2` colors achieve
perpetual exploration on rings of size `5 <= n` under `<= f` crashes in `SSYNC`. -/
theorem thm11_phi_ge2_ssync (n f phi : Nat) (hn : 5 <= n) (hphi : 2 <= phi)
    (w : Fin n) (d0 : Bool) :
    SolvesFrom (ringTrack n (by omega)) .ssync
      (groupAlgo f (base2r2c phi hphi) (base2r2c_sym_stay phi hphi)) f
      (groupInitCfg f (by omega) (base2r2cInitCfg n phi hn w d0)) :=
  solves_ssync_of_async (thm11_phi_ge2_async n f phi hn hphi w d0)

/-! ## Section 3: Line Crash Bounds (`Theorem 14`, `Claim 15`) and Ring Impossibility -/

/-- Exact predicate witnessing an empty gap ("hole") of integer span strictly greater than `D`
between two non-empty subsets of robots at positions `pos : Fin R -> Int`. -/
def HasHole (D R : Nat) (pos : Fin R -> Int) : Prop :=
  exists cut : Int,
    (exists r : Fin R, pos r <= cut) /\
    (exists r : Fin R, cut + (D : Int) < pos r) /\
    (forall r : Fin R, pos r <= cut \/ cut + (D : Int) < pos r)

private theorem hasHole_neg {D R : Nat} {pos : Fin R -> Int}
    (h : HasHole D R (fun r => - pos r)) : HasHole D R pos := by
  cases h with | intro cut' hc =>
  cases hc.1 with | intro r1 hr1 =>
  cases hc.2.1 with | intro r2 hr2 =>
  dsimp only at hr1 hr2
  refine Exists.intro (- cut' - (D : Int) - 1) (And.intro ?_ (And.intro ?_ ?_))
  . exact Exists.intro r2 (by omega)
  . exact Exists.intro r1 (by omega)
  . intro r; cases hc.2.2 r with
    | inl h1 => dsimp only at h1; right; omega
    | inr h2 => dsimp only at h2; left; omega

private theorem noDup_filter {alpha : Type} (p : alpha -> Bool) :
    forall {xs : List alpha}, NoDup xs -> NoDup (xs.filter p) := by
  intro xs hnd; induction hnd with
  | nil => exact NoDup.nil
  | @cons x xs hnot _ ih =>
    simp only [List.filter]
    cases hp : p x
    . exact ih
    . exact NoDup.cons (fun hm => hnot (List.mem_filter.mp hm).1) ih

private theorem noDup_map_inj {alpha beta : Type} (xs : List alpha) (f : alpha -> beta)
    (hnd : NoDup xs) (hinj : forall x y, MemL x xs -> MemL y xs -> f x = f y -> x = y) :
    NoDup (xs.map f) := by
  induction hnd with
  | nil => exact NoDup.nil
  | @cons x xs hnot _ ih =>
    refine NoDup.cons ?_ (ih fun a b ha hb => hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))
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

private theorem all_of_filterFinList_length_ge {R : Nat} (p : Fin R -> Bool)
    (hlen : R <= (filterFinList R p).length) (r : Fin R) : p r = true := by
  by_cases hp : p r = true
  . exact hp
  . have hndF := noDup_filter p (noDup_allFin' R)
    have hsub : forall z : Fin R, MemL z (filterFinList R p) -> MemL z (allFin R) := fun z hz =>
      (List.mem_filter.mp hz).1
    have hrAll : MemL r (allFin R) := mem_allFin r
    have hrNotF : Not (MemL r (filterFinList R p)) := fun hm =>
      hp (List.mem_filter.mp hm).2
    have hlt := noDup_length_lt_of_ssub hndF hsub hrAll hrNotF
    dsimp only [filterFinList] at hlen
    rw [length_allFin R] at hlt; omega

private theorem exists_not_of_filterFinList_lt {R : Nat} (p : Fin R -> Bool)
    (hlen : (filterFinList R p).length < R) : exists r : Fin R, p r = false := by
  by_cases hex : exists r : Fin R, p r = false
  . exact hex
  . exfalso
    have hall : forall r : Fin R, p r = true := fun r => by
      cases hb : p r
      . exact False.elim (hex (Exists.intro r hb))
      . rfl
    have hndA : NoDup (allFin R) := noDup_allFin' R
    have hle := noDup_length_le (allFin R) (filterFinList R p) hndA
      (fun z hz => List.mem_filter.mpr (And.intro hz (hall z)))
    rw [length_allFin R] at hle; omega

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
      have h1 : 1 <= (S 0).length := aux (Fin R) r0 (S 0) hr0
      have hm : Nat.min 1 R <= 1 := Nat.min_le_left 1 R
      exact Nat.le_trans hm h1
    | succ k ih =>
      by_cases hfull : (S k).length = R
      . have hsub_le := noDup_length_le (S k) (S (k + 1))
          (noDup_filter _ (noDup_allFin' R)) (hS_mono k)
        exact Nat.le_trans (Nat.min_le_right (k + 2) R) (Nat.le_trans (Nat.le_of_eq hfull.symm) hsub_le)
      . have hle_R : (S k).length <= R := by
          have h := noDup_length_le (S k) (allFin R)
            (noDup_filter _ (noDup_allFin' R)) (fun z hz => (List.mem_filter.mp hz).1)
          rw [length_allFin R] at h; exact h
        have hlt_R : (S k).length < R := by omega
        cases exists_not_of_filterFinList_lt _ hlt_R with | intro r_out h_out =>
        have hgt : pos r0 + (k : Int) * (D : Int) < pos r_out := by
          by_cases hle : pos r_out <= pos r0 + (k : Int) * (D : Int)
          . rw [decide_eq_true hle] at h_out; cases h_out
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
            . have hmin_eq : Nat.min (k + 1) R = R := Nat.min_eq_right hkr
              rw [hmin_eq] at ih; omega
            . omega
          have hmin_le : Nat.min (k + 2) R = k + 2 := Nat.min_eq_left (by omega)
          have hmin1_eq : Nat.min (k + 1) R = k + 1 := Nat.min_eq_left (by omega)
          rw [hmin_le]; rw [hmin1_eq] at ih; exact Nat.le_trans (Nat.succ_le_succ ih) hstep_len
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
          . intro r
            by_cases hle : pos r <= pos r0 + (k : Int) * (D : Int)
            . left; exact hle
            . right
              by_cases hle2 : pos r0 + (k : Int) * (D : Int) + (D : Int) < pos r
              . exact hle2
              . exfalso; apply hmid; refine Exists.intro r (And.intro (by omega) ?_)
                have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
                rw [hk1, Int.add_mul, Int.one_mul]; omega
  have hR_pos : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le r0.val) r0.isLt
  have hfull_fin : R <= (S (R - 1)).length := by
    have h1 := hS_step (R - 1)
    have h2 : R - 1 + 1 = R := by omega
    rw [h2] at h1; exact Nat.le_trans (Nat.le_min.mpr (And.intro (Nat.le_refl R) (Nat.le_refl R))) h1
  intro r
  exact of_decide_eq_true (all_of_filterFinList_length_ge _ hfull_fin r)

private theorem noHole_interval_bound {D R : Nat} {pos : Fin R -> Int}
    (hno : Not (HasHole D R pos)) (r0 : Fin R) :
    forall r : Fin R,
      pos r0 - ((R - 1 : Nat) : Int) * (D : Int) <= pos r /\
      pos r <= pos r0 + ((R - 1 : Nat) : Int) * (D : Int) := by
  have hup := noHole_upper_bound hno r0
  have hnoNeg : Not (HasHole D R (fun r => - pos r)) := fun h => hno (hasHole_neg h)
  have hlo := noHole_upper_bound hnoNeg r0
  intro r; have hlor := hlo r; exact And.intro (by omega) (hup r)

private theorem line_step_dist_le_one {Col : Type} {phi : Nat}
    {p p' : Int} {dir : Bool} {v : View Col phi} {mv : MoveDir}
    (hm : MoveOutcome lineTrack p dir v mv p') : Int.natAbs (p' - p) <= 1 := by
  cases mv with
  | stay => rw [MoveOutcome] at hm; rw [hm]; omega
  | fwd =>
    cases hm with
    | inl hl => cases hl.2 with | intro b hb =>
      change p' = lineMove p b at hb; rw [hb]; cases b <;> dsimp only [lineMove] <;> omega
    | inr hr =>
      have hp := hr.2; change p' = lineMove p dir at hp; rw [hp]; cases dir <;> dsimp only [lineMove] <;> omega
  | bwd =>
    cases hm with
    | inl hl => cases hl.2 with | intro b hb =>
      change p' = lineMove p b at hb; rw [hb]; cases b <;> dsimp only [lineMove] <;> omega
    | inr hr =>
      have hp := hr.2; change p' = lineMove p (!dir) at hp; rw [hp]; cases dir <;> simp [lineMove] <;> omega

private theorem fairModelExec_line_step_le_one (m : ExecModel) {Col : Type} [DecidableEq Col]
    {phi R f : Nat} {alg : Algo Col phi} {cfg0 : Config lineTrack Col phi R}
    {posAt : Nat -> Fin R -> Int} (hfair : FairModelExec lineTrack m alg f cfg0 posAt) :
    forall t r, Int.natAbs (posAt (t + 1) r - posAt t r) <= 1 := by
  intro t r
  cases m with
  | fsync =>
    cases hfair with | intro e he =>
    rw [he t, he (t + 1)]
    have hrule := (e.steps t).step_rule r
    by_cases hskip : (e.cfg (t + 1)).crashed r = true \/ (fun _ : Fin R => true) r = false
    . rw [ite_eq_left hskip] at hrule; rw [hrule.1]; omega
    . rw [ite_eq_right hskip] at hrule; cases hrule with | intro d hd =>
      exact line_step_dist_le_one hd.2
  | ssync =>
    cases hfair with | intro e he =>
    rw [he t, he (t + 1)]
    have hrule := (e.steps t).step_rule r
    by_cases hskip : (e.cfg (t + 1)).crashed r = true \/ e.act t r = false
    . rw [ite_eq_left hskip] at hrule; rw [hrule.1]; omega
    . rw [ite_eq_right hskip] at hrule; cases hrule with | intro d hd =>
      exact line_step_dist_le_one hd.2
  | async =>
    cases hfair with | intro e he =>
    rw [he t, he (t + 1)]
    have hrule := (e.steps t).step_rule r
    by_cases hskip : (e.cfg (t + 1)).crashed r = true \/ e.act t r = false
    . rw [ite_eq_left hskip] at hrule; rw [hrule.1]; omega
    . rw [ite_eq_right hskip] at hrule
      cases hph : (e.cfg t).phase r with
      | look => rw [hph] at hrule; rw [hrule.1]; omega
      | compute => rw [hph] at hrule; rw [hrule.1]; omega
      | move => rw [hph] at hrule; exact line_step_dist_le_one hrule.1

private theorem discrete_ivt {g : Nat -> Int}
    (hstep : forall t, Int.natAbs (g (t + 1) - g t) <= 1) :
    forall (t : Nat) (z : Int), ((g 0 <= z /\ z <= g t) \/ (g t <= z /\ z <= g 0)) ->
      exists s : Nat, s <= t /\ g s = z := by
  intro t; induction t with
  | zero => intro z hz; exact Exists.intro 0 (And.intro (Nat.le_refl 0) (by omega))
  | succ t ih =>
    intro z hz
    by_cases htop : g (t + 1) = z
    . exact Exists.intro (t + 1) (And.intro (Nat.le_refl _) htop)
    . have hs := hstep t
      have hz_prev : (g 0 <= z /\ z <= g t) \/ (g t <= z /\ z <= g 0) := by omega
      cases ih z hz_prev with | intro s hs_hit =>
      exact Exists.intro s (And.intro (Nat.le_succ_of_le hs_hit.1) hs_hit.2)

/-- **Line-Walk Containment:** any fair line execution satisfying `BoundedVisitedLine B` keeps every
robot strictly within distance `B` of its starting node (`lineDist (posAt t r) (posAt 0 r) < B`). -/
theorem boundedVisitedLine_dist (m : ExecModel) {Col : Type} [DecidableEq Col] {phi R f B : Nat}
    {alg : Algo Col phi} {cfg0 : Config lineTrack Col phi R} {posAt : Nat -> Fin R -> Int}
    (hfair : FairModelExec lineTrack m alg f cfg0 posAt)
    (hbd : BoundedVisitedLine B posAt) :
    forall t r, lineDist (posAt t r) (posAt 0 r) < B := by
  intro t r
  by_cases hlt : lineDist (posAt t r) (posAt 0 r) < B
  . exact hlt
  . exfalso
    cases hbd with | intro nodes hnodes =>
    have hstep := fairModelExec_line_step_le_one m hfair (r := r)
    have hge : B <= Int.natAbs (posAt t r - posAt 0 r) := by change B <= lineDist _ _; omega
    let seg : List Int := if posAt 0 r <= posAt t r then
        (allFin (B + 1)).map (fun i => posAt 0 r + (i.val : Int))
      else (allFin (B + 1)).map (fun i => posAt 0 r - (i.val : Int))
    have hnd_seg : NoDup seg := by
      dsimp only [seg]
      by_cases hdir : posAt 0 r <= posAt t r
      . rw [ite_eq_left hdir]
        exact noDup_map_inj (allFin (B + 1)) _ (noDup_allFin' (B + 1))
          (fun _ _ _ _ h => Fin.ext (by omega))
      . rw [ite_eq_right hdir]
        exact noDup_map_inj (allFin (B + 1)) _ (noDup_allFin' (B + 1))
          (fun _ _ _ _ h => Fin.ext (by omega))
    have hsub_seg : forall z : Int, MemL z seg -> MemL z nodes := by
      intro z hz
      dsimp only [seg] at hz
      by_cases hdir : posAt 0 r <= posAt t r
      . rw [ite_eq_left hdir] at hz
        cases List.mem_map.mp hz with | intro i hi =>
        rw [<- hi.2]
        have hz_bt : (posAt 0 r <= posAt 0 r + (i.val : Int) /\
            posAt 0 r + (i.val : Int) <= posAt t r) \/
            (posAt t r <= posAt 0 r + (i.val : Int) /\
            posAt 0 r + (i.val : Int) <= posAt 0 r) := by
          left; have hi_lt := i.isLt; omega
        cases discrete_ivt (g := fun s => posAt s r) hstep t _ hz_bt with | intro s hs =>
        rw [<- hs.2]; exact hnodes.2 s r
      . rw [ite_eq_right hdir] at hz
        cases List.mem_map.mp hz with | intro i hi =>
        rw [<- hi.2]
        have hz_bt : (posAt 0 r <= posAt 0 r - (i.val : Int) /\
            posAt 0 r - (i.val : Int) <= posAt t r) \/
            (posAt t r <= posAt 0 r - (i.val : Int) /\
            posAt 0 r - (i.val : Int) <= posAt 0 r) := by
          right; have hi_lt := i.isLt; omega
        cases discrete_ivt (g := fun s => posAt s r) hstep t _ hz_bt with | intro s hs =>
        rw [<- hs.2]; exact hnodes.2 s r
    have hlen := noDup_length_le seg nodes hnd_seg hsub_seg
    have hseg_len : seg.length = B + 1 := by
      dsimp only [seg]; by_cases hdir : posAt 0 r <= posAt t r
      . rw [ite_eq_left hdir, List.length_map, length_allFin]
      . rw [ite_eq_right hdir, List.length_map, length_allFin]
    omega

/-- Exact-robot visited-node bound on `lineTrack`: every fair execution of `R` robots with
`<= f` crashes in model `m` admits a fair execution visiting `<= B` distinct line nodes. -/
def ExactRobotLineBound (m : ExecModel) (phi R f B : Nat) : Prop :=
  forall {Col : Type} [DecidableEq Col] (alg : Algo Col phi) (cfg0 : Config lineTrack Col phi R),
    (forall r, cfg0.crashed r = false) ->
    (forall r, cfg0.phase r = .look) ->
    exists posAt, FairModelExec lineTrack m alg f cfg0 posAt /\ BoundedVisitedLine B posAt

/-- Multi-robot line-crash bound (`< (f + 1) * x` robots visit `<= B` line nodes under `<= f`
crashes in model `m`). -/
def LineCrashBound (m : ExecModel) (phi x f B : Nat) : Prop :=
  forall R : Nat, R < (f + 1) * x -> ExactRobotLineBound m phi R f B

/-- Monotonicity of `BoundedVisitedLine` in the node-count bound. -/
theorem boundedVisitedLine_mono {R B B' : Nat} {posAt : Nat -> Fin R -> Int}
    (h : BoundedVisitedLine B posAt) (hle : B <= B') : BoundedVisitedLine B' posAt := by
  cases h with | intro nodes hn =>
  exact Exists.intro nodes (And.intro (Nat.le_trans hn.1 hle) hn.2)

/-- Zero robots visit `0` line nodes in any model. -/
theorem exactLineBound_zero (m : ExecModel) (phi f : Nat) :
    ExactRobotLineBound m phi 0 f 0 := by
  intro Col _ alg cfg0 hnc hph
  let posAt : Nat -> Fin 0 -> Int := fun _ r => r.elim0
  refine Exists.intro posAt (And.intro ?_ (Exists.intro [] (And.intro (Nat.le_refl 0) fun _ r => r.elim0)))
  cases m with
  | fsync =>
    refine Exists.intro (FairFsyncExec.mk (fun _ => cfg0) rfl (fun _ => ?_))
      (fun _ => funext fun r => r.elim0)
    exact SsyncStep.mk (fun r => r.elim0) (fun r => r.elim0)
      (by change numCrashedAux cfg0.crashed 0 (Nat.le_refl 0) <= f; simp [numCrashedAux])
      (fun h => by cases h with | intro r _ => exact r.elim0) (fun r => r.elim0)
  | ssync =>
    refine Exists.intro (FairSsyncExec.mk (fun _ => cfg0) (fun _ r => r.elim0) rfl
      (fun _ => ?_) (fun r => r.elim0)) (fun _ => funext fun r => r.elim0)
    exact SsyncStep.mk (fun r => r.elim0) (fun r => r.elim0)
      (by change numCrashedAux cfg0.crashed 0 (Nat.le_refl 0) <= f; simp [numCrashedAux])
      (fun h => by cases h with | intro r _ => exact r.elim0) (fun r => r.elim0)
  | async =>
    refine Exists.intro (FairAsyncExec.mk (fun _ => cfg0) (fun _ r => r.elim0) rfl
      (fun _ => ?_) (fun r => r.elim0)) (fun _ => funext fun r => r.elim0)
    exact AsyncStep.mk (fun r => r.elim0)
      (by change numCrashedAux cfg0.crashed 0 (Nat.le_refl 0) <= f; simp [numCrashedAux])
      (fun h => by cases h with | intro r _ => exact r.elim0) (fun r => r.elim0)

/-- When `R <= f`, crashing all `R` robots at the first transition keeps them at their `R` initial
line positions forever. -/
theorem exactLineBound_crash_all (m : ExecModel) (phi R f : Nat) (hRf : R <= f) :
    ExactRobotLineBound m phi R f R := by
  intro Col _ alg cfg0 hnc hph
  let cfgCr : Config lineTrack Col phi R :=
    { pos := cfg0.pos, col := cfg0.col, crashed := fun _ => true, phase := cfg0.phase,
      snapDir := cfg0.snapDir, snapView := cfg0.snapView,
      nextCol := cfg0.nextCol, nextMove := cfg0.nextMove }
  let cfgs : Nat -> Config lineTrack Col phi R := fun t => match t with | 0 => cfg0 | _ + 1 => cfgCr
  have hpos_eq : forall t, (cfgs t).pos = cfg0.pos := fun t => by cases t <;> rfl
  have hbd_cr : numCrashed cfgCr <= f :=
    Nat.le_trans (numCrashedAux_le cfgCr.crashed R (Nat.le_refl R)) hRf
  have hssync_step : forall t, SsyncStep lineTrack alg f (fun _ => false) (cfgs t) (cfgs (t + 1)) := by
    intro t
    refine SsyncStep.mk (fun r => And.intro (by cases t <;> exact hph r) (hph r))
      (fun _ _ => rfl) hbd_cr (fun hex => by cases hex with | intro r hr => cases hr) ?_
    intro r; rw [ite_eq_left (Or.inl rfl)]
    cases t <;> exact And.intro rfl rfl
  have hasync_step : forall t, AsyncStep lineTrack alg f (fun _ => false) (cfgs t) (cfgs (t + 1)) := by
    intro t
    refine AsyncStep.mk (fun _ _ => rfl) hbd_cr
      (fun hex => by cases hex with | intro r hr => cases hr) ?_
    intro r; rw [ite_eq_left (Or.inl rfl)]
    cases t <;> exact And.intro rfl (And.intro rfl (And.intro rfl
      (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))
  have hvis : BoundedVisitedLine R (fun t => (cfgs t).pos) := by
    refine Exists.intro ((allFin R).map cfg0.pos) (And.intro ?_ ?_)
    . rw [List.length_map, length_allFin]; exact Nat.le_refl R
    . intro t r; dsimp only; rw [hpos_eq t]
      exact List.mem_map.mpr (Exists.intro r (And.intro (mem_allFin r) rfl))
  cases m with
  | fsync =>
    refine Exists.intro (fun t => (cfgs t).pos) (And.intro ?_ hvis)
    refine Exists.intro (FairFsyncExec.mk cfgs rfl (fun t => ?_)) (fun _ => rfl)
    refine SsyncStep.mk (fun r => And.intro (by cases t <;> exact hph r) (hph r))
      (fun _ _ => rfl) hbd_cr (fun hex => by cases hex with | intro r hr => cases hr) ?_
    intro r; rw [ite_eq_left (Or.inl rfl)]; cases t <;> exact And.intro rfl rfl
  | ssync =>
    refine Exists.intro (fun t => (cfgs t).pos) (And.intro ?_ hvis)
    exact Exists.intro (FairSsyncExec.mk cfgs (fun _ _ => false) rfl hssync_step
      (fun r t0 => Exists.intro t0 (And.intro (Nat.le_refl _) (Or.inr rfl)))) (fun _ => rfl)
  | async =>
    refine Exists.intro (fun t => (cfgs t).pos) (And.intro ?_ hvis)
    exact Exists.intro (FairAsyncExec.mk cfgs (fun _ _ => false) rfl hasync_step
      (fun r t0 => Exists.intro t0 (And.intro (Nat.le_refl _) (Or.inr rfl)))) (fun _ => rfl)

/-- **Lemma 12 Base Wrapper:** `1` crash-free robot on `lineTrack` visits `<= 2` nodes. -/
theorem exactLineBound_of_lem12 (phi : Nat) (m : ExecModel) :
    ExactRobotLineBound m phi 1 0 2 := fun {_} _ alg cfg0 => lem12_one_robot_line phi m alg cfg0

/-- **Lemma 13 Base Wrapper:** `2` crash-free robots on `lineTrack` with `phi = 1` visit `<= 5`
nodes in `SSYNC` and `ASYNC`. -/
theorem exactLineBound_of_lem13 (m : ExecModel) (hm : m = .ssync \/ m = .async) :
    ExactRobotLineBound m 1 2 0 5 := fun {_} _ alg cfg0 => lem13_two_robots_phi1_line m hm alg cfg0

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
        . have hnf : Not (cr1 (Fin.mk m hm) = true) := fun h => by
            simp [cr1] at h; exact h0 h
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

private def negPred {R : Nat} (p : Fin R -> Bool) (r : Fin R) : Bool := !(p r)

private def listIndexNat {alpha : Type} [DecidableEq alpha] (xs : List alpha) (r : alpha) : Nat :=
  match xs with
  | [] => 0
  | x :: xs => if x = r then 0 else listIndexNat xs r + 1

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
      rw [list_getElem_congr (listIndexNat_lt h) (Nat.zero_lt_succ xs.length) h0]
      exact hxr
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
        have heq' : xs[a] = xs[b] := by
          have h1 : (x :: xs)[i.val] = xs[a] := by simp [hi]
          have h2 : (x :: xs)[j.val] = xs[b] := by simp [hj]
          rw [<- h1, <- h2]; exact heq
        have hsub := congrArg Fin.val (ih (i := Fin.mk a ha) (j := Fin.mk b hb) heq')
        exact Fin.ext (by rw [hi, hj]; dsimp only at hsub; omega)

private theorem countAtAux_sub_eq {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    {R nX : Nat} (toX : Fin nX -> Fin R) (hinj : forall i1 i2, toX i1 = toX i2 -> i1 = i2)
    (pos : Fin R -> Pos) (col : Fin R -> Col) (q : Pos) (c : Col)
    (hcover : forall r : Fin R, pos r = q -> col r = c -> exists i : Fin nX, toX i = r) :
    countAt R pos col q c =
      countAt nX (fun i => pos (toX i)) (fun i => col (toX i)) q c := by
  let lhs := (allFin R).filter (fun r => decide (pos r = q /\ col r = c))
  let rhs := (allFin nX).filter (fun i => decide (pos (toX i) = q /\ col (toX i) = c))
  have aux : forall {M : Nat} (pos' : Fin M -> Pos) (col' : Fin M -> Col) (k : Nat) (hk : k <= M),
      countAtAux M pos' col' q c k hk =
        ((allFinAux k M hk).filter (fun r => decide (pos' r = q /\ col' r = c))).length := by
    intro M pos' col' k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; simp only [countAtAux, allFinAux, List.filter]
      by_cases hp : pos' (Fin.mk k hk) = q /\ col' (Fin.mk k hk) = c
      . have hd : decide (pos' (Fin.mk k hk) = q /\ col' (Fin.mk k hk) = c) = true := decide_eq_true hp
        rw [ite_eq_left hp, hd]; simp only [List.length_cons, ih (Nat.le_of_succ_le hk)]
      . have hd : decide (pos' (Fin.mk k hk) = q /\ col' (Fin.mk k hk) = c) = false :=
          decide_eq_false hp
        rw [ite_eq_right hp, hd]; simp only [ih (Nat.le_of_succ_le hk)]
  have h1 : countAt R pos col q c = lhs.length := aux pos col R (Nat.le_refl R)
  have h2 : countAt nX (fun i => pos (toX i)) (fun i => col (toX i)) q c = rhs.length :=
    aux _ _ nX (Nat.le_refl nX)
  have hndL : NoDup lhs := noDup_filter _ (noDup_allFin' R)
  have hndM : NoDup (rhs.map toX) :=
    noDup_map_inj rhs toX (noDup_filter _ (noDup_allFin' nX)) (fun _ _ _ _ => hinj _ _)
  have hle1 : lhs.length <= (rhs.map toX).length := by
    refine noDup_length_le lhs (rhs.map toX) hndL (fun r hr => ?_)
    have hpr := of_decide_eq_true (List.mem_filter.mp hr).2
    cases hcover r hpr.1 hpr.2 with | intro i hi =>
    refine List.mem_map.mpr (Exists.intro i (And.intro ?_ hi))
    exact List.mem_filter.mpr (And.intro (mem_allFin i)
      (decide_eq_true (And.intro (by rw [hi]; exact hpr.1) (by rw [hi]; exact hpr.2))))
  have hle2 : (rhs.map toX).length <= lhs.length := by
    refine noDup_length_le (rhs.map toX) lhs hndM (fun r hr => ?_)
    cases List.mem_map.mp hr with | intro i hi =>
    have hpi := of_decide_eq_true (List.mem_filter.mp hi.1).2
    rw [<- hi.2]
    exact List.mem_filter.mpr (And.intro (mem_allFin _) (decide_eq_true hpi))
  rw [List.length_map] at hle1 hle2; rw [h1, h2]; omega

private theorem numCrashedAux_eq_length_filter {R : Nat} (cr : Fin R -> Bool)
    (k : Nat) (hk : k <= R) :
    numCrashedAux cr k hk = ((allFinAux k R hk).filter cr).length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [numCrashedAux, allFinAux, List.filter]
    cases hc : cr (Fin.mk k hk)
    . rw [ite_eq_right (by decide : Not (false = true))]; exact ih (Nat.le_of_succ_le hk)
    . rw [ite_eq_left rfl, List.length_cons, ih (Nat.le_of_succ_le hk)]

private theorem length_filterFinList_add_neg (R : Nat) (p : Fin R -> Bool) :
    (filterFinList R p).length + (filterFinList R (negPred p)).length = R := by
  dsimp only [filterFinList]
  have aux : forall xs : List (Fin R),
      (xs.filter p).length + (xs.filter (negPred p)).length = xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter]
      cases hp : p x
      . have hn : negPred p x = true := by dsimp only [negPred]; rw [hp]; rfl
        rw [hn]; simp only [List.length_cons]; omega
      . have hn : negPred p x = false := by dsimp only [negPred]; rw [hp]; rfl
        rw [hn]; simp only [List.length_cons]; omega
  rw [aux, length_allFin]

private theorem numCrashed_partition {T : Track} {Col : Type} {phi R : Nat}
    (inA : Fin R -> Bool) (cfg : Config T Col phi R)
    (cfgA : Config T Col phi (filterFinList R inA).length)
    (cfgB : Config T Col phi (filterFinList R (negPred inA)).length)
    (hcrA : forall i : Fin (filterFinList R inA).length,
      cfg.crashed ((filterFinList R inA)[i.val]'i.isLt) = cfgA.crashed i)
    (hcrB : forall j : Fin (filterFinList R (negPred inA)).length,
      cfg.crashed ((filterFinList R (negPred inA))[j.val]'j.isLt) = cfgB.crashed j) :
    numCrashed cfg = numCrashed cfgA + numCrashed cfgB := by
  let lA := filterFinList R inA
  let lB := filterFinList R (negPred inA)
  have hndA : NoDup lA := noDup_filter _ (noDup_allFin' R)
  have hndB : NoDup lB := noDup_filter _ (noDup_allFin' R)
  let cR := filterFinList R cfg.crashed
  let cA := (filterFinList lA.length cfgA.crashed).map (fun i => lA[i.val]'i.isLt)
  let cB := (filterFinList lB.length cfgB.crashed).map (fun j => lB[j.val]'j.isLt)
  have hdisj : forall r, MemL r cA -> Not (MemL r cB) := by
    intro r hmA hmB
    cases List.mem_map.mp hmA with | intro i hi =>
    cases List.mem_map.mp hmB with | intro j hj =>
    have ha : inA r = true := by rw [<- hi.2]; exact (List.mem_filter.mp (List.getElem_mem i.isLt)).2
    have hb : negPred inA r = true := by rw [<- hj.2]; exact (List.mem_filter.mp (List.getElem_mem j.isLt)).2
    dsimp only [negPred] at hb; rw [ha] at hb; cases hb
  have hnd_concat : NoDup (cA ++ cB) := by
    have hnd1 := noDup_map_inj (filterFinList lA.length cfgA.crashed) (fun i => lA[i.val]'i.isLt)
      (noDup_filter cfgA.crashed (noDup_allFin' lA.length)) (fun _ _ _ _ h => noDup_getElem_inj hndA h)
    have hnd2 := noDup_map_inj (filterFinList lB.length cfgB.crashed) (fun j => lB[j.val]'j.isLt)
      (noDup_filter cfgB.crashed (noDup_allFin' lB.length)) (fun _ _ _ _ h => noDup_getElem_inj hndB h)
    have aux : forall xs ys : List (Fin R), NoDup xs -> NoDup ys ->
        (forall r, MemL r xs -> Not (MemL r ys)) -> NoDup (xs ++ ys) := by
      intro xs ys h1 h2 hd; induction h1 with
      | nil => exact h2
      | @cons x xs hx _ ih =>
        refine NoDup.cons ?_ (ih fun r hr => hd r (List.mem_cons_of_mem x hr))
        intro hm; cases List.mem_append.mp hm with | inl hl => exact hx hl | inr hr => exact hd x List.mem_cons_self hr
    exact aux cA cB hnd1 hnd2 hdisj
  have hle1 : (cA ++ cB).length <= cR.length := by
    refine noDup_length_le (cA ++ cB) cR hnd_concat (fun r hr => ?_)
    cases List.mem_append.mp hr with
    | inl hmA =>
      cases List.mem_map.mp hmA with | intro i hi =>
      have hcf := (List.mem_filter.mp hi.1).2; rw [<- hcrA i, hi.2] at hcf
      exact List.mem_filter.mpr (And.intro (mem_allFin r) hcf)
    | inr hmB =>
      cases List.mem_map.mp hmB with | intro j hj =>
      have hcf := (List.mem_filter.mp hj.1).2; rw [<- hcrB j, hj.2] at hcf
      exact List.mem_filter.mpr (And.intro (mem_allFin r) hcf)
  have hle2 : cR.length <= (cA ++ cB).length := by
    refine noDup_length_le cR (cA ++ cB) (noDup_filter _ (noDup_allFin' R)) (fun r hr => ?_)
    have hcr := (List.mem_filter.mp hr).2; apply List.mem_append.mpr
    by_cases ha : inA r = true
    . left; have hmA : MemL r lA := List.mem_filter.mpr (And.intro (mem_allFin r) ha)
      let i : Fin lA.length := Fin.mk (listIndexNat lA r) (listIndexNat_lt hmA)
      refine List.mem_map.mpr (Exists.intro i (And.intro ?_ (list_getElem_indexNat lA r hmA)))
      exact List.mem_filter.mpr (And.intro (mem_allFin i)
        (by rw [<- hcrA i, list_getElem_indexNat lA r hmA]; exact hcr))
    . right; have hb : negPred inA r = true := by dsimp only [negPred]; cases hva : inA r; rfl; exact absurd hva ha
      have hmB : MemL r lB := List.mem_filter.mpr (And.intro (mem_allFin r) hb)
      let j : Fin lB.length := Fin.mk (listIndexNat lB r) (listIndexNat_lt hmB)
      refine List.mem_map.mpr (Exists.intro j (And.intro ?_ (list_getElem_indexNat lB r hmB)))
      exact List.mem_filter.mpr (And.intro (mem_allFin j)
        (by rw [<- hcrB j, list_getElem_indexNat lB r hmB]; exact hcr))
  have h1 : numCrashed cfg = cR.length := numCrashedAux_eq_length_filter cfg.crashed R (Nat.le_refl R)
  have h2 : numCrashed cfgA = (filterFinList lA.length cfgA.crashed).length :=
    numCrashedAux_eq_length_filter cfgA.crashed lA.length (Nat.le_refl _)
  have h3 : numCrashed cfgB = (filterFinList lB.length cfgB.crashed).length :=
    numCrashedAux_eq_length_filter cfgB.crashed lB.length (Nat.le_refl _)
  dsimp only [cA, cB] at hle1 hle2; simp only [List.length_append, List.length_map] at hle1 hle2
  rw [h1, h2, h3]; omega

private theorem line_walk_dist_le (p : Int) (d : Bool) (k : Nat) :
    lineDist p (walk lineTrack p d k) = k := by
  cases d <;> simp only [lineDist]
  . rw [lineWalk_false]; omega
  . rw [lineWalk_true]; omega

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

private theorem lineDist_symm (a b : Int) : lineDist a b = lineDist b a := by
  dsimp only [lineDist]; rw [show a - b = -(b - a) by omega, Int.natAbs_neg]

private theorem lineDist_tri (a b c : Int) : lineDist a c <= lineDist a b + lineDist b c := by
  dsimp only [lineDist]; rw [show a - c = (a - b) + (b - c) by omega]; exact Int.natAbs_add_le _ _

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

private theorem viewAt_line_part {Col : Type} [DecidableEq Col] {phi R : Nat}
    (inA : Fin R -> Bool) (pos : Fin R -> Int) (col : Fin R -> Col)
    (hsep : forall (i : Fin (filterFinList R inA).length)
        (j : Fin (filterFinList R (negPred inA)).length),
      phi + 1 <= lineDist (pos ((filterFinList R inA)[i.val]'i.isLt))
        (pos ((filterFinList R (negPred inA))[j.val]'j.isLt))) :
    (forall i : Fin (filterFinList R inA).length, forall d : Bool,
      viewAt lineTrack phi R pos col ((filterFinList R inA)[i.val]'i.isLt) d =
      viewAt lineTrack phi (filterFinList R inA).length
        (fun a => pos ((filterFinList R inA)[a.val]'a.isLt))
        (fun a => col ((filterFinList R inA)[a.val]'a.isLt)) i d) /\
    (forall j : Fin (filterFinList R (negPred inA)).length, forall d : Bool,
      viewAt lineTrack phi R pos col ((filterFinList R (negPred inA))[j.val]'j.isLt) d =
      viewAt lineTrack phi (filterFinList R (negPred inA)).length
        (fun b => pos ((filterFinList R (negPred inA))[b.val]'b.isLt))
        (fun b => col ((filterFinList R (negPred inA))[b.val]'b.isLt)) j d) := by
  have hpq : forall r, inA r = true \/ negPred inA r = true := fun r => by
    dsimp only [negPred]; cases h : inA r; exact Or.inr rfl; exact Or.inl rfl
  refine And.intro (viewAt_line_half inA (negPred inA) hpq pos col hsep) ?_
  exact viewAt_line_half (negPred inA) inA (fun r => (hpq r).symm) pos col
    (fun j i => by rw [lineDist_symm]; exact hsep i j)

private def combSide {R : Nat} (inA : Fin R -> Bool) (r : Fin R) :
    Sum (Fin (filterFinList R inA).length) (Fin (filterFinList R (negPred inA)).length) :=
  if ha : inA r = true then
    let lA := filterFinList R inA
    let hm : MemL r lA := List.mem_filter.mpr (And.intro (mem_allFin r) ha)
    Sum.inl (Fin.mk (listIndexNat lA r) (listIndexNat_lt hm))
  else
    let lB := filterFinList R (negPred inA)
    have hb : negPred inA r = true := by dsimp only [negPred]; cases h : inA r; rfl; exact absurd h ha
    let hm : MemL r lB := List.mem_filter.mpr (And.intro (mem_allFin r) hb)
    Sum.inr (Fin.mk (listIndexNat lB r) (listIndexNat_lt hm))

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
  dsimp only [combCfg, restrictCfg]
  rw [hl _ p, hl _ c, hl _ cr, hl _ ph, hl _ sd, hl _ sv, hl _ nc, hl _ nm]

private theorem lockstep_view_at {Col : Type} [DecidableEq Col] {phi R MA MB : Nat}
    (inA : Fin R -> Bool)
    (cfgA0 : Config lineTrack Col phi (filterFinList R inA).length)
    (cfgB0 : Config lineTrack Col phi (filterFinList R (negPred inA)).length)
    (hsep0 : forall i j, 2 * (MA + MB + phi) + 2 <= lineDist (cfgA0.pos i) (cfgB0.pos j))
    (cA : Config lineTrack Col phi (filterFinList R inA).length)
    (cB : Config lineTrack Col phi (filterFinList R (negPred inA)).length)
    (hdA : forall i, lineDist (cA.pos i) (cfgA0.pos i) < MA)
    (hdB : forall j, lineDist (cB.pos j) (cfgB0.pos j) < MB) :
    let comb := combCfg inA cA cB
    (forall i d, viewAt lineTrack phi R comb.pos comb.col ((filterFinList R inA)[i.val]'i.isLt) d =
      viewAt lineTrack phi (filterFinList R inA).length cA.pos cA.col i d) /\
    (forall j d, viewAt lineTrack phi R comb.pos comb.col ((filterFinList R (negPred inA))[j.val]'j.isLt) d =
      viewAt lineTrack phi (filterFinList R (negPred inA)).length cB.pos cB.col j d) := by
  let lA := filterFinList R inA; let lB := filterFinList R (negPred inA)
  have hvw := viewAt_line_part inA (combCfg inA cA cB).pos (combCfg inA cA cB).col (fun i j => by
    dsimp only [combCfg]; rw [combSide_toA, combSide_toB]; dsimp only
    have hs := hsep0 i j; have ha := hdA i; have hb := hdB j
    have ht1 := lineDist_tri (cfgA0.pos i) (cA.pos i) (cfgB0.pos j)
    have ht2 := lineDist_tri (cA.pos i) (cB.pos j) (cfgB0.pos j)
    rw [lineDist_symm (cfgA0.pos i) (cA.pos i)] at ht1
    have hch1 : lineDist (cfgA0.pos i) (cfgB0.pos j) <=
        lineDist (cA.pos i) (cfgA0.pos i) +
          (lineDist (cA.pos i) (cB.pos j) + lineDist (cB.pos j) (cfgB0.pos j)) :=
      Nat.le_trans ht1 (Nat.add_le_add_left ht2 _)
    have hch2 : lineDist (cA.pos i) (cfgA0.pos i) +
        (lineDist (cA.pos i) (cB.pos j) + lineDist (cB.pos j) (cfgB0.pos j)) <
        MA + (lineDist (cA.pos i) (cB.pos j) + MB) :=
      Nat.add_lt_add_of_lt_of_le ha (Nat.add_le_add_left (Nat.le_of_lt hb) _)
    have h1 := Nat.lt_of_le_of_lt (Nat.le_trans hs hch1) hch2
    have hfin : phi + 1 <= lineDist (cA.pos i) (cB.pos j) := by
      clear hs ha hb ht1 ht2 hch1 hch2; omega
    exact hfin)
  have hpA : (fun a : Fin lA.length => (combCfg inA cA cB).pos (lA[a.val]'a.isLt)) = cA.pos :=
    funext fun a => by dsimp only [combCfg]; rw [combSide_toA]
  have hcA : (fun a : Fin lA.length => (combCfg inA cA cB).col (lA[a.val]'a.isLt)) = cA.col :=
    funext fun a => by dsimp only [combCfg]; rw [combSide_toA]
  have hpB : (fun b : Fin lB.length => (combCfg inA cA cB).pos (lB[b.val]'b.isLt)) = cB.pos :=
    funext fun b => by dsimp only [combCfg]; rw [combSide_toB]
  have hcB : (fun b : Fin lB.length => (combCfg inA cA cB).col (lB[b.val]'b.isLt)) = cB.col :=
    funext fun b => by dsimp only [combCfg]; rw [combSide_toB]
  rw [hpA, hcA, hpB, hcB] at hvw; exact hvw

private theorem lockstep_line_compose (m : ExecModel) (hm : m = .ssync \/ m = .async)
    {Col : Type} [DecidableEq Col] {phi R fA fB MA MB : Nat}
    (alg : Algo Col phi) (inA : Fin R -> Bool) (cfg : Config lineTrack Col phi R)
    (hnc : forall r, cfg.crashed r = false) (hph : forall r, cfg.phase r = .look)
    (hA : ExactRobotLineBound m phi (filterFinList R inA).length fA MA)
    (hB : ExactRobotLineBound m phi (filterFinList R (negPred inA)).length fB MB)
    (hsep : forall (i : Fin (filterFinList R inA).length)
        (j : Fin (filterFinList R (negPred inA)).length),
      2 * (MA + MB + phi) + 2 <= lineDist (cfg.pos ((filterFinList R inA)[i.val]'i.isLt))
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
    have hview : forall t, _ /\ _ := fun t => lockstep_view_at inA cfgA0 cfgB0 hsep
      (eA.cfg t) (eB.cfg t)
      (fun i => by
        have h0 : cfgA0.pos i = posA 0 i := by rw [heA 0, eA.init]
        rw [<- heA t, h0]; exact hdistA t i)
      (fun j => by
        have h0 : cfgB0.pos j = posB 0 j := by rw [heB 0, eB.init]
        rw [<- heB t, h0]; exact hdistB t j)
    refine Exists.intro (fun t => (cfgs t).pos)
      (And.intro (Exists.intro (FairSsyncExec.mk cfgs acts ?_ ?_ ?_) (fun _ => rfl))
        (hvis_fn eA.cfg eB.cfg (fun t => (heA t).symm) (fun t => (heB t).symm)))
    . dsimp only [cfgs]; rw [eA.init, eB.init]; exact combCfg_restrict inA cfg
    . intro t; have hsA := eA.steps t; have hsB := eB.steps t
      refine SsyncStep.mk
        (fun r => by
          cases combSide_split inA r with
          | inl hi => cases hi with | intro i hi =>
            dsimp only [cfgs, combCfg]; simp only [hi.1]; exact hsA.all_look i
          | inr hj => cases hj with | intro j hj =>
            dsimp only [cfgs, combCfg]; simp only [hj.1]; exact hsB.all_look j)
        (fun r hr => by
          cases combSide_split inA r with
          | inl hi => cases hi with | intro i hi =>
            dsimp only [cfgs, combCfg] at hr |-; simp only [hi.1] at hr |-; exact hsA.crashed_mono i hr
          | inr hj => cases hj with | intro j hj =>
            dsimp only [cfgs, combCfg] at hr |-; simp only [hj.1] at hr |-; exact hsB.crashed_mono j hr)
        (hcr_bd _ _ hsA.crashed_bound hsB.crashed_bound)
        (hne_fn _ _ _ _ hsA.act_nonempty hsB.act_nonempty) (fun r => by
          cases combSide_split inA r with
          | inl hi => cases hi with | intro i hi =>
            dsimp only [cfgs, combCfg, acts]; simp only [hi.1]
            have hr := hsA.step_rule i
            by_cases hk : (eA.cfg (t + 1)).crashed i = true \/ eA.act t i = false
            . rw [ite_eq_left hk] at hr |-; exact hr
            . rw [ite_eq_right hk] at hr |-; cases hr with | intro d hd =>
              refine Exists.intro d ?_
              have hv := (hview t).1 i d; dsimp only [combCfg] at hv
              rw [<- hi.2] at hv; rw [hv]; exact hd
          | inr hj => cases hj with | intro j hj =>
            dsimp only [cfgs, combCfg, acts]; simp only [hj.1]
            have hr := hsB.step_rule j
            by_cases hk : (eB.cfg (t + 1)).crashed j = true \/ eB.act t j = false
            . rw [ite_eq_left hk] at hr |-; exact hr
            . rw [ite_eq_right hk] at hr |-; cases hr with | intro d hd =>
              refine Exists.intro d ?_
              have hv := (hview t).2 j d; dsimp only [combCfg] at hv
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
    have hview : forall t, _ /\ _ := fun t => lockstep_view_at inA cfgA0 cfgB0 hsep
      (eA.cfg t) (eB.cfg t)
      (fun i => by
        have h0 : cfgA0.pos i = posA 0 i := by rw [heA 0, eA.init]
        rw [<- heA t, h0]; exact hdistA t i)
      (fun j => by
        have h0 : cfgB0.pos j = posB 0 j := by rw [heB 0, eB.init]
        rw [<- heB t, h0]; exact hdistB t j)
    refine Exists.intro (fun t => (cfgs t).pos)
      (And.intro (Exists.intro (FairAsyncExec.mk cfgs acts ?_ ?_ ?_) (fun _ => rfl))
        (hvis_fn eA.cfg eB.cfg (fun t => (heA t).symm) (fun t => (heB t).symm)))
    . dsimp only [cfgs]; rw [eA.init, eB.init]; exact combCfg_restrict inA cfg
    . intro t; have hsA := eA.steps t; have hsB := eB.steps t
      refine AsyncStep.mk
        (fun r hr => by
          cases combSide_split inA r with
          | inl hi => cases hi with | intro i hi =>
            dsimp only [cfgs, combCfg] at hr |-; simp only [hi.1] at hr |-; exact hsA.crashed_mono i hr
          | inr hj => cases hj with | intro j hj =>
            dsimp only [cfgs, combCfg] at hr |-; simp only [hj.1] at hr |-; exact hsB.crashed_mono j hr)
        (hcr_bd _ _ hsA.crashed_bound hsB.crashed_bound)
        (hne_fn _ _ _ _ hsA.act_nonempty hsB.act_nonempty) (fun r => by
          cases combSide_split inA r with
          | inl hi => cases hi with | intro i hi =>
            dsimp only [cfgs, combCfg, acts]; simp only [hi.1]
            have hr := hsA.step_rule i
            by_cases hk : (eA.cfg (t + 1)).crashed i = true \/ eA.act t i = false
            . rw [ite_eq_left hk] at hr |-; exact hr
            . rw [ite_eq_right hk] at hr |-; cases hphA : (eA.cfg t).phase i with
              | look =>
                rw [hphA] at hr; dsimp only
                have hv := (hview t).1 i ((eA.cfg (t + 1)).snapDir i); dsimp only [combCfg] at hv
                rw [<- hi.2] at hv; rw [hv]; exact hr
              | compute => rw [hphA] at hr; dsimp only; exact hr
              | move => rw [hphA] at hr; dsimp only; exact hr
          | inr hj => cases hj with | intro j hj =>
            dsimp only [cfgs, combCfg, acts]; simp only [hj.1]
            have hr := hsB.step_rule j
            by_cases hk : (eB.cfg (t + 1)).crashed j = true \/ eB.act t j = false
            . rw [ite_eq_left hk] at hr |-; exact hr
            . rw [ite_eq_right hk] at hr |-; cases hphB : (eB.cfg t).phase j with
              | look =>
                rw [hphB] at hr; dsimp only
                have hv := (hview t).2 j ((eB.cfg (t + 1)).snapDir j); dsimp only [combCfg] at hv
                rw [<- hj.2] at hv; rw [hv]; exact hr
              | compute => rw [hphB] at hr; dsimp only; exact hr
              | move => rw [hphB] at hr; dsimp only; exact hr)
    . intro r t0; cases combSide_split inA r with
      | inl hi => cases hi with | intro i hi =>
        cases eA.fair i t0 with | intro t ht =>
        refine Exists.intro t (And.intro ht.1 ?_); dsimp only [acts, cfgs, combCfg]; rw [hi.1]; exact ht.2
      | inr hj => cases hj with | intro j hj =>
        cases eB.fair j t0 with | intro t ht =>
        refine Exists.intro t (And.intro ht.1 ?_); dsimp only [acts, cfgs, combCfg]; rw [hj.1]; exact ht.2

end PNP.OoshitaKE25
