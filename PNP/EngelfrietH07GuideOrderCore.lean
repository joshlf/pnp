/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EngelfrietH07TreeAndLogicCore
import PNP.EngelfrietH07PebbleBlockCore
import PNP.EngelfrietH07StratificationCore
import PNP.EngelfrietH07SearchableGraphCore
import PNP.EngelfrietH07SearchableFamiliesCore
import PNP.EngelfrietH07GraphBlockCore

/-!
# Guide-Induced Node Orders, Graph Order Toolkits, and Stratified Guide Execution Engine

This module builds the guide-order theory, abstract `GraphOrderToolkit` interface, and universal
stratified guide execution engine supporting Section 7 (Theorems 7.3 and 7.4) of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Main Components

1. **Guide-Induced Total Node Orders and Polymorphic Sipser DFS:**
   - Deterministic trace `guideRun`, halting time `guideHaltTime`, strict-prefix configuration
     injectivity `guideRun_strict_prefix_inj`, `firstVisitStep` injectivity (`firstVisitStep_inj`),
     abstract `NodeOrder`, `guideNodeOrder`, lexicographical `k`-tuple ranking (`tupleRankOrd`,
     `tupleLexSuccOrd`), and polymorphic repaired Sipser backward DFS `sipser_dfs_ranked`.
2. **Unified `GraphOrderToolkit` Interface and Derived `k`-Tuple Combinators:**
   - `GraphOrderToolkit F k noJumpsReq` packaging `moveHeadToOrigin`, `moveHeadToPebble`, and
     `moveHeadGuideSucc` above arbitrary frozen bases, plus derived parametric primitives
     `tkMoveAllHeadsToOrigin`, `tkMoveTupleToPebbles`, `tkMoveTupleToLexSucc`, `tkLexSearch`,
     and `tkWithSavedTuple`.
3. **Stratified Guide Simulation Engine (`gStratStepSpec`, `gRunGuide`, `embed1Head`):**
   - Canonical key-list invariants (`canonKeys`, `gStratify_noJumps`, `gStratify_isGuideOn`,
     `gStratify_reachable_canon`, `gStack_eq_of_canonKeys`, `gUnwindCanon`).
   - Deterministic per-state compiler `gStratStepSpec`, universal `4 * Q`-slot `gRunGuide`
     combinator (handling both check-first and step-first guide simulations), and single-head
     embedding `embed1Head`.
-/

set_option autoImplicit false

open PNP.EngelfrietH07TreeAndLogicCore
open PNP.EngelfrietH07PebbleBlockCore
open PNP.EngelfrietH07StratificationCore
open PNP.EngelfrietH07SearchableGraphCore
open PNP.EngelfrietH07SearchableFamiliesCore
open PNP.EngelfrietH07GraphBlockCore

namespace PNP.EngelfrietH07GuideOrderCore

/-! ## Section 1: Guide-Induced Total Node Orders and Polymorphic Sipser DFS -/

/-- Deterministic one-step advance of a `GNPWA` configuration (stationary at halting states). -/
noncomputable def gDetNext {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (c : GConfig M g) : GConfig M g :=
  @dite _ (Exists fun c' => GStep M g c c') (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => c)

/-- Deterministic step trace of a guide `G` on `g` starting from `gInitConfig G g origin`. -/
noncomputable def guideRun {numSyms k : Nat} (G : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (origin : Fin g.numNodes) : Nat -> GConfig G g
  | 0 => gInitConfig G g origin
  | t + 1 => gDetNext G g (guideRun G g origin t)

/-- If `G` is deterministic and `c` steps to `c'`, then `gDetNext G g c = c'`. -/
theorem gDetNext_of_step {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (g : LabeledGraph numSyms) {c c' : GConfig G g} (hst : GStep G g c c') :
    gDetNext G g c = c' := by
  unfold gDetNext
  have hex : Exists fun x => GStep G g c x := Exists.intro c' hst
  simp only [hex, dite_true]
  exact gStep_deterministic hdet g (Classical.choose_spec hex) hst

/-- At any halting configuration, `gDetNext G g c = c`. -/
theorem gDetNext_of_halting {numSyms k : Nat} (G : GNPWA numSyms k) (g : LabeledGraph numSyms)
    {c : GConfig G g} (hh : GIsHalting G g c) : gDetNext G g c = c := by
  unfold gDetNext
  have hno : Not (Exists fun x => GStep G g c x) := fun hex => by
    cases hex with | intro x hx => exact hh x hx
  simp only [hno, dite_false]

/-- Whenever `guideRun G g origin t` is not halting, it steps to `guideRun G g origin (t + 1)`. -/
theorem guideRun_step_of_not_halting {numSyms k : Nat} (G : GNPWA numSyms k)
    (g : LabeledGraph numSyms) (origin : Fin g.numNodes) (t : Nat)
    (hnh : Not (GIsHalting G g (guideRun G g origin t))) :
    GStep G g (guideRun G g origin t) (guideRun G g origin (t + 1)) := by
  have hex : Exists fun x => GStep G g (guideRun G g origin t) x :=
    Classical.byContradiction fun hno => hnh fun x hx => hno (Exists.intro x hx)
  dsimp only [guideRun, gDetNext]
  simp only [hex, dite_true]
  exact Classical.choose_spec hex

/-- Every step of `guideRun` is reachable from `gInitConfig G g origin`. -/
theorem guideRun_reach {numSyms k : Nat} (G : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (origin : Fin g.numNodes) :
    forall t : Nat, GReach G g (gInitConfig G g origin) (guideRun G g origin t)
  | 0 => RTC.refl _
  | t + 1 => by
    cases Classical.em (GIsHalting G g (guideRun G g origin t)) with
    | inl hh =>
      have heq : guideRun G g origin (t + 1) = guideRun G g origin t :=
        gDetNext_of_halting G g hh
      rw [heq]
      exact guideRun_reach G g origin t
    | inr hnh =>
      exact RTC.step_right (guideRun_reach G g origin t)
        (guideRun_step_of_not_halting G g origin t hnh)

/-- Every `GReachN` run of a deterministic `G` starting at `guideRun t` lands at `guideRun (t + n)`. -/
theorem guideRun_of_gReachN {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (g : LabeledGraph numSyms) (origin : Fin g.numNodes) :
    forall (n t : Nat) {c : GConfig G g},
      GReachN G g n (guideRun G g origin t) c -> guideRun G g origin (t + n) = c
  | 0, t, c, hr => by
    cases hr with | zero => simp only [Nat.add_zero]
  | n + 1, t, c, hr => by
    generalize hc1 : guideRun G g origin t = c1 at hr
    cases hr with
    | @succ _ _ cMid _ hst hrTail =>
      subst hc1
      have hmid : guideRun G g origin (t + 1) = cMid := gDetNext_of_step hdet g hst
      rw [<- hmid] at hrTail
      have hrec := guideRun_of_gReachN hdet g origin n (t + 1) hrTail
      have hidx : t + (n + 1) = t + 1 + n := by omega
      rw [hidx]
      exact hrec

/-- Every configuration reachable by a deterministic `G` from `gInitConfig` occurs in `guideRun`. -/
theorem guideRun_of_gReach {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (g : LabeledGraph numSyms) (origin : Fin g.numNodes) {c : GConfig G g}
    (hr : GReach G g (gInitConfig G g origin) c) :
    Exists fun t : Nat => guideRun G g origin t = c := by
  cases gReachN_of_gReach hr with | intro n hn =>
    have h := guideRun_of_gReachN hdet g origin n 0 hn
    simp only [Nat.zero_add] at h
    exact Exists.intro n h

/-- Once `guideRun` reaches a halting configuration at `t0`, it remains constant for all `t >= t0`. -/
theorem guideRun_halting_eq {numSyms k : Nat} (G : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (origin : Fin g.numNodes) {t0 : Nat} (hh : GIsHalting G g (guideRun G g origin t0)) :
    forall t : Nat, t0 <= t -> guideRun G g origin t = guideRun G g origin t0 := by
  suffices forall d : Nat, guideRun G g origin (t0 + d) = guideRun G g origin t0 from fun t hle => by
    have heq : t = t0 + (t - t0) := by omega
    rw [heq]
    exact this (t - t0)
  intro d
  induction d with
  | zero => simp only [Nat.add_zero]
  | succ d' ih =>
    have heq : t0 + (d' + 1) = (t0 + d') + 1 := by omega
    rw [heq]
    dsimp only [guideRun]
    rw [ih]
    exact gDetNext_of_halting G g hh

/-- Least halting time of a halting deterministic guide run. -/
noncomputable def guideHaltTime {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (g : LabeledGraph numSyms) (origin : Fin g.numNodes)
    (hhalt : Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ GIsHalting G g c) : Nat :=
  Classical.choose (nat_exists_min (fun t => GIsHalting G g (guideRun G g origin t))
    (Classical.choose (guideRun_of_gReach hdet g origin (Classical.choose_spec hhalt).1))
    (by
      rw [Classical.choose_spec (guideRun_of_gReach hdet g origin (Classical.choose_spec hhalt).1)]
      exact (Classical.choose_spec hhalt).2))

/-- Exact specification of `guideHaltTime`: halting at `T` and non-halting for all `t < T`. -/
theorem guideHaltTime_spec {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (g : LabeledGraph numSyms) (origin : Fin g.numNodes)
    (hhalt : Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ GIsHalting G g c) :
    GIsHalting G g (guideRun G g origin (guideHaltTime hdet g origin hhalt)) /\
    forall t : Nat, t < guideHaltTime hdet g origin hhalt ->
      Not (GIsHalting G g (guideRun G g origin t)) :=
  Classical.choose_spec (nat_exists_min (fun t => GIsHalting G g (guideRun G g origin t))
    (Classical.choose (guideRun_of_gReach hdet g origin (Classical.choose_spec hhalt).1))
    (by
      rw [Classical.choose_spec (guideRun_of_gReach hdet g origin (Classical.choose_spec hhalt).1)]
      exact (Classical.choose_spec hhalt).2))

/-- Strict-prefix configuration injectivity (Section 7, p. 22): a halting deterministic guide
cannot repeat any configuration before halting. -/
theorem guideRun_strict_prefix_inj {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (g : LabeledGraph numSyms) (origin : Fin g.numNodes)
    (hhalt : Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ GIsHalting G g c)
    {t1 t2 : Nat} (hlt : t1 < t2) (hle : t2 <= guideHaltTime hdet g origin hhalt) :
    Not (guideRun G g origin t1 = guideRun G g origin t2) := by
  intro heq
  have hper : forall m : Nat, guideRun G g origin (t1 + m) = guideRun G g origin (t2 + m) := by
    intro m
    induction m with
    | zero => simp only [Nat.add_zero]; exact heq
    | succ m' ih =>
      have e1 : t1 + (m' + 1) = (t1 + m') + 1 := by omega
      have e2 : t2 + (m' + 1) = (t2 + m') + 1 := by omega
      rw [e1, e2]
      dsimp only [guideRun]
      rw [ih]
  let d := t2 - t1
  have hdPos : 0 < d := by omega
  have hred : forall n : Nat, Exists fun r : Nat =>
      r < d /\ guideRun G g origin (t1 + n) = guideRun G g origin (t1 + r) := by
    intro n
    have haux : forall b m : Nat, m <= b ->
        Exists fun r : Nat => r < d /\ guideRun G g origin (t1 + m) = guideRun G g origin (t1 + r) := by
      intro b
      induction b with
      | zero =>
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0
        exact Exists.intro 0 (And.intro hdPos rfl)
      | succ b' ih =>
        intro m hm
        cases Nat.lt_or_ge m d with
        | inl hltD => exact Exists.intro m (And.intro hltD rfl)
        | inr hgeD =>
          have hstep : guideRun G g origin (t1 + m) = guideRun G g origin (t1 + (m - d)) := by
            have hmEq : t1 + m = t2 + (m - d) := by omega
            rw [hmEq]
            exact (hper (m - d)).symm
          cases ih (m - d) (by omega) with | intro r hr =>
            exact Exists.intro r (And.intro hr.1 (hstep.trans hr.2))
    exact haux n n (Nat.le_refl n)
  let T := guideHaltTime hdet g origin hhalt
  cases hred (T - t1) with | intro r hr =>
    have hEqT : t1 + (T - t1) = T := by omega
    have hspec := guideHaltTime_spec hdet g origin hhalt
    have hhaltR : GIsHalting G g (guideRun G g origin (t1 + r)) := by
      rw [<- hr.2, hEqT]
      exact hspec.1
    exact hspec.2 (t1 + r) (by omega) hhaltR

/-- First step at which any head of `guideRun G g origin` visits node `w`. -/
noncomputable def firstVisitStep {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (g : LabeledGraph numSyms) (origin : Fin g.numNodes)
    (hvis : forall w : Fin g.numNodes, Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ Exists fun j : Fin k => c.heads j = w)
    (w : Fin g.numNodes) : Nat :=
  Classical.choose (nat_exists_min
    (fun t => Exists fun j : Fin k => (guideRun G g origin t).heads j = w)
    (Classical.choose (guideRun_of_gReach hdet g origin (Classical.choose_spec (hvis w)).1))
    (by
      rw [Classical.choose_spec (guideRun_of_gReach hdet g origin (Classical.choose_spec (hvis w)).1)]
      exact (Classical.choose_spec (hvis w)).2))

/-- Exact specification of `firstVisitStep`: visits `w` at `t`, and no earlier step visits `w`. -/
theorem firstVisitStep_spec {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (g : LabeledGraph numSyms) (origin : Fin g.numNodes)
    (hvis : forall w : Fin g.numNodes, Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ Exists fun j : Fin k => c.heads j = w)
    (w : Fin g.numNodes) :
    (Exists fun j : Fin k =>
      (guideRun G g origin (firstVisitStep hdet g origin hvis w)).heads j = w) /\
    (forall t : Nat, t < firstVisitStep hdet g origin hvis w ->
      forall j : Fin k, Not ((guideRun G g origin t).heads j = w)) := by
  have h := Classical.choose_spec (nat_exists_min
    (fun t => Exists fun j : Fin k => (guideRun G g origin t).heads j = w)
    (Classical.choose (guideRun_of_gReach hdet g origin (Classical.choose_spec (hvis w)).1))
    (by
      rw [Classical.choose_spec (guideRun_of_gReach hdet g origin (Classical.choose_spec (hvis w)).1)]
      exact (Classical.choose_spec (hvis w)).2))
  exact And.intro h.1 (fun t hlt j hj => h.2 t hlt (Exists.intro j hj))

/-- `firstVisitStep w <= t` whenever some head of `guideRun t` is at `w`. -/
theorem firstVisitStep_le_of_visit {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (g : LabeledGraph numSyms) (origin : Fin g.numNodes)
    (hvis : forall w : Fin g.numNodes, Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ Exists fun j : Fin k => c.heads j = w)
    {t : Nat} {j : Fin k} {w : Fin g.numNodes}
    (hv : (guideRun G g origin t).heads j = w) :
    firstVisitStep hdet g origin hvis w <= t := by
  cases Nat.lt_or_ge t (firstVisitStep hdet g origin hvis w) with
  | inl hlt => exact False.elim ((firstVisitStep_spec hdet g origin hvis w).2 t hlt j hv)
  | inr hle => exact hle

/-- `firstVisitStep w = 0` iff `w = origin` (when `1 <= k`). -/
theorem firstVisitStep_eq_zero_iff {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (hk : 1 <= k) (g : LabeledGraph numSyms) (origin : Fin g.numNodes)
    (hvis : forall w : Fin g.numNodes, Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ Exists fun j : Fin k => c.heads j = w)
    (w : Fin g.numNodes) :
    firstVisitStep hdet g origin hvis w = 0 <-> w = origin := by
  constructor
  . intro h0
    cases (firstVisitStep_spec hdet g origin hvis w).1 with | intro j hj =>
      rw [h0] at hj
      exact hj.symm
  . intro hw
    rw [hw]
    have hsp := firstVisitStep_spec hdet g origin hvis origin
    cases Nat.eq_zero_or_pos (firstVisitStep hdet g origin hvis origin) with
    | inl hz => exact hz
    | inr hpos =>
      exact False.elim (hsp.2 0 hpos (Fin.mk 0 hk) rfl)

/-- Every `firstVisitStep w` is at most `guideHaltTime`. -/
theorem firstVisitStep_le_haltTime {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (g : LabeledGraph numSyms) (origin : Fin g.numNodes)
    (hhalt : Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ GIsHalting G g c)
    (hvis : forall w : Fin g.numNodes, Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ Exists fun j : Fin k => c.heads j = w)
    (w : Fin g.numNodes) :
    firstVisitStep hdet g origin hvis w <= guideHaltTime hdet g origin hhalt := by
  cases Nat.lt_or_ge (guideHaltTime hdet g origin hhalt) (firstVisitStep hdet g origin hvis w) with
  | inl hlt =>
    have hsp := firstVisitStep_spec hdet g origin hvis w
    have hT := (guideHaltTime_spec hdet g origin hhalt).1
    have heq := guideRun_halting_eq G g origin hT (firstVisitStep hdet g origin hvis w) (by omega)
    cases hsp.1 with | intro j hj =>
      rw [heq] at hj
      exact False.elim (hsp.2 (guideHaltTime hdet g origin hhalt) hlt j hj)
  | inr hle => exact hle

/-- Injectivity of `firstVisitStep` (Section 7, p. 22): because each step of `G` moves at most one
head (`gStep_changes_at_most_one_head`), at most one node is visited for the first time per step. -/
theorem firstVisitStep_inj {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (hk : 1 <= k) (g : LabeledGraph numSyms) (origin : Fin g.numNodes)
    (hvis : forall w : Fin g.numNodes, Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ Exists fun j : Fin k => c.heads j = w)
    {u v : Fin g.numNodes}
    (heq : firstVisitStep hdet g origin hvis u = firstVisitStep hdet g origin hvis v) :
    u = v := by
  cases ht : firstVisitStep hdet g origin hvis u with
  | zero =>
    have hu := (firstVisitStep_eq_zero_iff hdet hk g origin hvis u).mp ht
    have hv := (firstVisitStep_eq_zero_iff hdet hk g origin hvis v).mp (heq.symm.trans ht)
    rw [hu, hv]
  | succ t' =>
    have hsu := firstVisitStep_spec hdet g origin hvis u
    have hsv := firstVisitStep_spec hdet g origin hvis v
    cases hsu.1 with | intro ju hju =>
    cases hsv.1 with | intro jv hjv =>
      rw [ht] at hju
      rw [<- heq, ht] at hjv
      have hnu : Not ((guideRun G g origin t').heads ju = u) := hsu.2 t' (by omega) ju
      have hnv : Not ((guideRun G g origin t').heads jv = v) := hsv.2 t' (by omega) jv
      have hnh : Not (GIsHalting G g (guideRun G g origin t')) := fun hh => by
        have hst := gDetNext_of_halting G g hh
        change guideRun G g origin (t' + 1) = guideRun G g origin t' at hst
        rw [hst] at hju
        exact hnu hju
      have hstep := guideRun_step_of_not_halting G g origin t' hnh
      cases gStep_changes_at_most_one_head G g hstep with
      | inl hsame => rw [hsame] at hju; exact False.elim (hnu hju)
      | inr hex =>
        cases hex with | intro i hi =>
          have hjuEq : ju = i := Classical.byContradiction fun hne => by
            have := hi ju hne
            rw [this] at hju
            exact hnu hju
          have hjvEq : jv = i := Classical.byContradiction fun hne => by
            have := hi jv hne
            rw [this] at hjv
            exact hnv hjv
          subst hjuEq
          subst hjvEq
          exact hju.symm.trans hjv

/-- Abstract strict total order on `Fin N` with minimum node, bijective rank, and successor. -/
structure NodeOrder (N : Nat) where
  -- Nonemptiness witness (`0 < N`).
  pos : 0 < N
  -- Minimum node (rank `0`).
  minNode : Fin N
  -- Order-preserving rank bijection into `[0, N)`.
  rank : Fin N -> Nat
  -- Immediate successor in the order (`none` iff maximum).
  succ : Fin N -> Option (Fin N)
  -- Every rank lies strictly below `N`.
  rank_lt : forall u : Fin N, rank u < N
  -- Distinct nodes have distinct ranks.
  rank_inj : forall {u v : Fin N}, rank u = rank v -> u = v
  -- `minNode` has rank `0`.
  rank_min : rank minNode = 0
  -- Characterization of `succ u = some v`.
  succ_some_iff : forall u v : Fin N, succ u = some v <-> rank v = rank u + 1
  -- Characterization of `succ u = none`.
  succ_none_iff : forall u : Fin N, succ u = none <-> rank u + 1 = N

/-- Strict subset length inequality for duplicate-free lists of `Fin N`. -/
theorem nodup_length_lt_of_ssubset {N : Nat} :
    forall (L1 L2 : List (Fin N)), L1.Nodup -> L2.Nodup ->
      (forall x, Membership.mem L1 x -> Membership.mem L2 x) ->
      (Exists fun a : Fin N => Membership.mem L2 a /\ Not (Membership.mem L1 a)) ->
      L1.length < L2.length := by
  have hle : forall (L1 L2 : List (Fin N)), L1.Nodup ->
      (forall x, Membership.mem L1 x -> Membership.mem L2 x) -> L1.length <= L2.length := by
    intro L1 L2 hnd1 hsub
    induction L1 generalizing L2 with
    | nil => exact Nat.zero_le _
    | cons a tl ih =>
      simp only [List.nodup_cons] at hnd1
      have ha2 : Membership.mem L2 a := hsub a (List.Mem.head _)
      let L2' := L2.filter (fun y => decide (Not (y = a)))
      have hsub' : forall x, Membership.mem tl x -> Membership.mem L2' x := fun x hx => by
        refine List.mem_filter.mpr (And.intro (hsub x (List.Mem.tail _ hx)) ?_)
        exact decide_eq_true (fun he => hnd1.1 (by rw [<- he]; exact hx))
      have hrec := ih L2' hnd1.2 hsub'
      have hflt : L2'.length < L2.length := by
        have haux : forall (xs : List (Fin N)), Membership.mem xs a ->
            (xs.filter (fun y => decide (Not (y = a)))).length < xs.length := by
          intro xs
          induction xs with
          | nil => intro hm; cases hm
          | cons b bs ihb =>
            intro hm
            by_cases hba : b = a
            . subst hba
              have hd : decide (Not (b = b)) = false := decide_eq_false (fun h => h rfl)
              rw [List.filter_cons, hd]
              simp only [Bool.false_eq_true, ite_false, List.length_cons]
              exact Nat.lt_succ_of_le (List.length_filter_le _ _)
            . have hd : decide (Not (b = a)) = true := decide_eq_true hba
              rw [List.filter_cons, hd]
              simp only [ite_true, List.length_cons]
              cases List.mem_cons.mp hm with
              | inl he => exact absurd he.symm hba
              | inr ht => exact Nat.succ_lt_succ (ihb ht)
        exact haux L2 ha2
      simp only [List.length_cons]
      omega
  intro L1 L2 hnd1 _ hsub hex
  cases hex with | intro a ha =>
    have hndA : (a :: L1).Nodup := List.nodup_cons.mpr (And.intro ha.2 hnd1)
    have hsubA : forall x, Membership.mem (a :: L1) x -> Membership.mem L2 x := fun x hx => by
      cases List.mem_cons.mp hx with | inl he => rw [he]; exact ha.1 | inr ht => exact hsub x ht
    have h := hle (a :: L1) L2 hndA hsubA
    simp only [List.length_cons] at h
    omega

/-- Rank of `w : Fin N` induced by an injective valuation `f : Fin N -> Nat`. -/
def rankOfInj {N : Nat} (f : Fin N -> Nat) (w : Fin N) : Nat :=
  ((List.finRange N).filter (fun u => decide (f u < f w))).length

/-- Strict monotonicity of `rankOfInj` whenever `f u < f v`. -/
theorem rankOfInj_lt_of_lt {N : Nat} (f : Fin N -> Nat) {u v : Fin N} (hlt : f u < f v) :
    rankOfInj f u < rankOfInj f v := by
  unfold rankOfInj
  refine nodup_length_lt_of_ssubset _ _ (List.Pairwise.filter _ (List.nodup_finRange N))
    (List.Pairwise.filter _ (List.nodup_finRange N)) (fun x hx => ?_) ?_
  . have hp := List.mem_filter.mp hx
    exact List.mem_filter.mpr
      (And.intro hp.1 (decide_eq_true (Nat.lt_trans (of_decide_eq_true hp.2) hlt)))
  . refine Exists.intro u (And.intro
      (List.mem_filter.mpr (And.intro (List.mem_finRange u) (decide_eq_true hlt))) (fun hm => ?_))
    exact Nat.lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp hm).2)

/-- Upper bound `rankOfInj f w < N`. -/
theorem rankOfInj_lt {N : Nat} (f : Fin N -> Nat) (w : Fin N) : rankOfInj f w < N := by
  have hlt : ((List.finRange N).filter (fun u => decide (f u < f w))).length <
      (List.finRange N).length := by
    refine nodup_length_lt_of_ssubset _ _ (List.Pairwise.filter _ (List.nodup_finRange N))
      (List.nodup_finRange N) (fun x hx => (List.mem_filter.mp hx).1)
      (Exists.intro w (And.intro (List.mem_finRange w) (fun hm =>
        Nat.lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp hm).2))))
  rw [List.length_finRange] at hlt
  exact hlt

/-- Exact order equivalence `rankOfInj f u < rankOfInj f v <-> f u < f v` for injective `f`. -/
theorem rankOfInj_lt_iff {N : Nat} {f : Fin N -> Nat}
    (hinj : forall u v : Fin N, f u = f v -> u = v) (u v : Fin N) :
    rankOfInj f u < rankOfInj f v <-> f u < f v := by
  constructor
  . intro hlt
    cases Nat.lt_or_ge (f u) (f v) with
    | inl h => exact h
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl heq =>
        rw [hinj u v heq.symm] at hlt
        exact False.elim (Nat.lt_irrefl _ hlt)
      | inr hgt => exact False.elim (Nat.lt_asymm hlt (rankOfInj_lt_of_lt f hgt))
  . exact rankOfInj_lt_of_lt f

/-- Injectivity of `rankOfInj f` when `f` is injective. -/
theorem rankOfInj_inj {N : Nat} {f : Fin N -> Nat}
    (hinj : forall u v : Fin N, f u = f v -> u = v) {u v : Fin N}
    (heq : rankOfInj f u = rankOfInj f v) : u = v := by
  cases Nat.lt_or_ge (f u) (f v) with
  | inl hlt =>
    have := rankOfInj_lt_of_lt f hlt
    omega
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl hfeq => exact hinj u v hfeq.symm
    | inr hgt =>
      have := rankOfInj_lt_of_lt f hgt
      omega

/-- Surjectivity of `rankOfInj f` onto `[0, N)` when `f` is injective. -/
theorem rankOfInj_surj {N : Nat} {f : Fin N -> Nat}
    (hinj : forall u v : Fin N, f u = f v -> u = v) (r : Fin N) :
    Exists fun w : Fin N => rankOfInj f w = r.val := by
  let rkFin : Fin N -> Fin N := fun u => Fin.mk (rankOfInj f u) (rankOfInj_lt f u)
  let L : List (Fin N) := (List.finRange N).map rkFin
  have hlen : L.length = N := by simp [L]
  have hnd : L.Nodup := by
    have hmap : forall (xs : List (Fin N)), xs.Nodup -> (xs.map rkFin).Nodup := by
      intro xs
      induction xs with
      | nil => intro _; exact List.nodup_nil
      | cons a tl ih =>
        intro h
        simp only [List.nodup_cons, List.map_cons] at h |-
        refine And.intro (fun hm => ?_) (ih h.2)
        cases List.mem_map.mp hm with | intro b hb =>
          have hab : b = a := rankOfInj_inj hinj (congrArg Fin.val hb.2)
          rw [hab] at hb
          exact h.1 hb.1
    exact hmap (List.finRange N) (List.nodup_finRange N)
  have hmem : Membership.mem L r := Classical.byContradiction fun hnot => by
    have hnd2 : (r :: L).Nodup := List.nodup_cons.mpr (And.intro hnot hnd)
    have hle := nodup_fin_length_le N (r :: L) hnd2
    simp only [List.length_cons, hlen] at hle
    omega
  cases List.mem_map.mp hmem with | intro w hw =>
    exact Exists.intro w (congrArg Fin.val hw.2)

/-- `rankOfInj f u = 0` when `f u = 0`. -/
theorem rankOfInj_eq_zero_of_zero {N : Nat} (f : Fin N -> Nat) {u : Fin N} (h0 : f u = 0) :
    rankOfInj f u = 0 := by
  unfold rankOfInj
  have hnil : (List.finRange N).filter (fun x => decide (f x < f u)) = [] := by
    rw [h0]
    exact List.filter_eq_nil_iff.mpr (fun x _ h => Nat.not_lt_zero _ (of_decide_eq_true h))
  rw [hnil]
  rfl

/-- Construct a `NodeOrder N` from any injective valuation `f : Fin N -> Nat` with `f minNode = 0`. -/
noncomputable def nodeOrderOfInj {N : Nat} (hN : 0 < N) (minNode : Fin N)
    (f : Fin N -> Nat) (hinj : forall u v : Fin N, f u = f v -> u = v)
    (hmin : f minNode = 0) : NodeOrder N where
  pos := hN
  minNode := minNode
  rank := rankOfInj f
  succ := fun u =>
    if h : rankOfInj f u + 1 < N then
      some (Classical.choose (rankOfInj_surj hinj (Fin.mk (rankOfInj f u + 1) h)))
    else none
  rank_lt := rankOfInj_lt f
  rank_inj := rankOfInj_inj hinj
  rank_min := rankOfInj_eq_zero_of_zero f hmin
  succ_some_iff := fun u v => by
    dsimp only
    by_cases h : rankOfInj f u + 1 < N
    . simp only [h, dite_true, Option.some.injEq]
      have hspec := Classical.choose_spec (rankOfInj_surj hinj (Fin.mk (rankOfInj f u + 1) h))
      constructor
      . intro heq; rw [<- heq]; exact hspec
      . intro hrk; exact rankOfInj_inj hinj (hspec.trans hrk.symm)
    . simp only [h, dite_false]
      constructor
      . intro hc; cases hc
      . intro hrk; have := rankOfInj_lt f v; omega
  succ_none_iff := fun u => by
    dsimp only
    by_cases h : rankOfInj f u + 1 < N
    . simp only [h, dite_true]
      constructor
      . intro hc; cases hc
      . intro heq; omega
    . simp only [h, dite_false]
      have := rankOfInj_lt f u
      exact Iff.intro (fun _ => by omega) (fun _ => trivial)

/-- Total node order on `Fin g.numNodes` induced by a deterministic guide `G` starting at `origin`. -/
noncomputable def guideNodeOrder {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (hk : 1 <= k) (g : LabeledGraph numSyms) (origin : Fin g.numNodes)
    (hvis : forall w : Fin g.numNodes, Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ Exists fun j : Fin k => c.heads j = w) :
    NodeOrder g.numNodes :=
  nodeOrderOfInj g.numNodes_pos origin (firstVisitStep hdet g origin hvis)
    (fun _ _ h => firstVisitStep_inj hdet hk g origin hvis h)
    ((firstVisitStep_eq_zero_iff hdet hk g origin hvis origin).mpr rfl)

/-- `guideNodeOrder` has `minNode = origin`. -/
theorem guideNodeOrder_min {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (hk : 1 <= k) (g : LabeledGraph numSyms) (origin : Fin g.numNodes)
    (hvis : forall w : Fin g.numNodes, Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ Exists fun j : Fin k => c.heads j = w) :
    (guideNodeOrder hdet hk g origin hvis).minNode = origin := rfl

/-- Characterization of `(guideNodeOrder ...).succ u = some v` as the least `firstVisitStep > u`. -/
theorem guideSucc_eq_some_iff_fvs {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (hk : 1 <= k) (g : LabeledGraph numSyms) (origin : Fin g.numNodes)
    (hvis : forall w : Fin g.numNodes, Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ Exists fun j : Fin k => c.heads j = w)
    (u v : Fin g.numNodes) :
    (guideNodeOrder hdet hk g origin hvis).succ u = some v <->
      firstVisitStep hdet g origin hvis u < firstVisitStep hdet g origin hvis v /\
      forall w : Fin g.numNodes,
        firstVisitStep hdet g origin hvis u < firstVisitStep hdet g origin hvis w ->
        firstVisitStep hdet g origin hvis v <= firstVisitStep hdet g origin hvis w := by
  let f := firstVisitStep hdet g origin hvis
  have hinj : forall a b : Fin g.numNodes, f a = f b -> a = b :=
    fun _ _ h => firstVisitStep_inj hdet hk g origin hvis h
  rw [(guideNodeOrder hdet hk g origin hvis).succ_some_iff]
  change rankOfInj f v = rankOfInj f u + 1 <-> f u < f v /\ forall w, f u < f w -> f v <= f w
  constructor
  . intro hrk
    refine And.intro ((rankOfInj_lt_iff hinj u v).mp (by omega)) (fun w hlt => ?_)
    have hrw := (rankOfInj_lt_iff hinj u w).mpr hlt
    cases Nat.lt_or_ge (f w) (f v) with
    | inl hlt2 =>
      have := (rankOfInj_lt_iff hinj w v).mpr hlt2
      omega
    | inr hge => exact hge
  . intro h
    have hlt := (rankOfInj_lt_iff hinj u v).mpr h.1
    have hltN : rankOfInj f u + 1 < g.numNodes := Nat.lt_of_le_of_lt (by omega) (rankOfInj_lt f v)
    cases rankOfInj_surj hinj (Fin.mk (rankOfInj f u + 1) hltN) with | intro w hw =>
      dsimp only at hw
      have hfuw : f u < f w := (rankOfInj_lt_iff hinj u w).mp (by omega)
      have hfvw : f v <= f w := h.2 w hfuw
      cases Nat.eq_or_lt_of_le hfvw with
      | inl heq => rw [hinj v w heq]; exact hw
      | inr hgt =>
        have := (rankOfInj_lt_iff hinj v w).mpr hgt
        omega

/-- Characterization of `(guideNodeOrder ...).succ u = none` as maximum `firstVisitStep`. -/
theorem guideSucc_eq_none_iff_fvs {numSyms k : Nat} {G : GNPWA numSyms k} (hdet : G.IsDet)
    (hk : 1 <= k) (g : LabeledGraph numSyms) (origin : Fin g.numNodes)
    (hvis : forall w : Fin g.numNodes, Exists fun c : GConfig G g =>
      GReach G g (gInitConfig G g origin) c /\ Exists fun j : Fin k => c.heads j = w)
    (u : Fin g.numNodes) :
    (guideNodeOrder hdet hk g origin hvis).succ u = none <->
      forall w : Fin g.numNodes,
        firstVisitStep hdet g origin hvis w <= firstVisitStep hdet g origin hvis u := by
  let f := firstVisitStep hdet g origin hvis
  have hinj : forall a b : Fin g.numNodes, f a = f b -> a = b :=
    fun _ _ h => firstVisitStep_inj hdet hk g origin hvis h
  rw [(guideNodeOrder hdet hk g origin hvis).succ_none_iff]
  change rankOfInj f u + 1 = g.numNodes <-> forall w, f w <= f u
  constructor
  . intro hmax w
    cases Nat.lt_or_ge (f u) (f w) with
    | inl hlt =>
      have hrw := (rankOfInj_lt_iff hinj u w).mpr hlt
      have hltN := rankOfInj_lt f w
      omega
    | inr hle => exact hle
  . intro hall
    have hltN := rankOfInj_lt f u
    cases Nat.lt_or_ge (rankOfInj f u + 1) g.numNodes with
    | inl hlt =>
      cases rankOfInj_surj hinj (Fin.mk (rankOfInj f u + 1) hlt) with | intro w hw =>
        dsimp only at hw
        have hfuw : f u < f w := (rankOfInj_lt_iff hinj u w).mp (by omega)
        have := hall w
        omega
    | inr hge => omega

/-! ### Lexicographical `k`-Tuple Ordering and Polymorphic Repaired Sipser DFS -/

/-- Base-`N` lexicographical rank of the first `m` coordinates of `u : Fin k -> Fin N`. -/
def tupleRankOrdAux {N k : Nat} (ord : NodeOrder N) (u : Fin k -> Fin N) :
    (m : Nat) -> m <= k -> Nat
  | 0, _ => 0
  | m + 1, hm =>
    tupleRankOrdAux ord u m (Nat.le_of_succ_le hm) * N + ord.rank (u (Fin.mk m hm))

/-- Full base-`N` lexicographical rank of `u : Fin k -> Fin N` under `ord`. -/
def tupleRankOrd {N k : Nat} (ord : NodeOrder N) (u : Fin k -> Fin N) : Nat :=
  tupleRankOrdAux ord u k (Nat.le_refl k)

/-- `tupleRankOrdAux` depends only on coordinates `< m`. -/
theorem tupleRankOrdAux_congr {N k : Nat} (ord : NodeOrder N) :
    forall (m : Nat) (hm : m <= k) (u1 u2 : Fin k -> Fin N),
      (forall j : Fin k, j.val < m -> u1 j = u2 j) ->
      tupleRankOrdAux ord u1 m hm = tupleRankOrdAux ord u2 m hm
  | 0, _, _, _, _ => rfl
  | m + 1, hm, u1, u2, hagree => by
    unfold tupleRankOrdAux
    rw [tupleRankOrdAux_congr ord m (Nat.le_of_succ_le hm) u1 u2
      (fun j hj => hagree j (Nat.lt_succ_of_lt hj)),
      hagree (Fin.mk m hm) (Nat.lt_succ_self m)]

/-- Upper bound `tupleRankOrdAux ord u m hm < N ^ m`. -/
theorem tupleRankOrdAux_lt {N k : Nat} (ord : NodeOrder N) (u : Fin k -> Fin N) :
    forall (m : Nat) (hm : m <= k), tupleRankOrdAux ord u m hm < N ^ m
  | 0, _ => Nat.zero_lt_one
  | m + 1, hm => by
    unfold tupleRankOrdAux
    have ih := tupleRankOrdAux_lt ord u m (Nat.le_of_succ_le hm)
    have hr := ord.rank_lt (u (Fin.mk m hm))
    have hmul : (tupleRankOrdAux ord u m (Nat.le_of_succ_le hm) + 1) * N <= N ^ m * N :=
      Nat.mul_le_mul_right N ih
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.pow_succ]
    omega

/-- Upper bound `tupleRankOrd ord u < N ^ k`. -/
theorem tupleRankOrd_lt {N k : Nat} (ord : NodeOrder N) (u : Fin k -> Fin N) :
    tupleRankOrd ord u < N ^ k :=
  tupleRankOrdAux_lt ord u k (Nat.le_refl k)

/-- Injectivity of `tupleRankOrdAux` on coordinates `< m`. -/
theorem tupleRankOrdAux_inj {N k : Nat} (ord : NodeOrder N) :
    forall (m : Nat) (hm : m <= k) {u v : Fin k -> Fin N},
      tupleRankOrdAux ord u m hm = tupleRankOrdAux ord v m hm ->
      forall j : Fin k, j.val < m -> u j = v j
  | 0, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, hm, u, v, heq, j, hj => by
    unfold tupleRankOrdAux at heq
    have hru := ord.rank_lt (u (Fin.mk m hm))
    have hrv := ord.rank_lt (v (Fin.mk m hm))
    have hpair := mul_add_inj hru hrv heq
    by_cases hjm : j.val < m
    . exact tupleRankOrdAux_inj ord m (Nat.le_of_succ_le hm) hpair.1 j hjm
    . have hje : j = Fin.mk m hm := by
        apply Fin.ext
        dsimp only
        omega
      rw [hje]
      exact ord.rank_inj hpair.2

/-- Injectivity of `tupleRankOrd`. -/
theorem tupleRankOrd_inj {N k : Nat} (ord : NodeOrder N) {u v : Fin k -> Fin N}
    (heq : tupleRankOrd ord u = tupleRankOrd ord v) : u = v :=
  funext fun j => tupleRankOrdAux_inj ord k (Nat.le_refl k) heq j j.isLt

/-- The all-`minNode` tuple has rank `0`. -/
theorem tupleRankOrdAux_const_min {N k : Nat} (ord : NodeOrder N) :
    forall (m : Nat) (hm : m <= k), tupleRankOrdAux ord (fun _ => ord.minNode) m hm = 0
  | 0, _ => rfl
  | m + 1, hm => by
    unfold tupleRankOrdAux
    rw [tupleRankOrdAux_const_min ord m (Nat.le_of_succ_le hm), ord.rank_min]
    simp

/-- `tupleRankOrd ord (fun _ => ord.minNode) = 0`. -/
theorem tupleRankOrd_const_min {N k : Nat} (ord : NodeOrder N) :
    tupleRankOrd (k := k) ord (fun _ => ord.minNode) = 0 :=
  tupleRankOrdAux_const_min ord k (Nat.le_refl k)

/-- Carry-propagating lexicographical successor on the first `m` coordinates under `ord`. -/
def tupleLexSuccOrdAux {N k : Nat} (ord : NodeOrder N) (u : Fin k -> Fin N) :
    (m : Nat) -> m <= k -> Option (Fin k -> Fin N)
  | 0, _ => none
  | m + 1, hm =>
    match ord.succ (u (Fin.mk m hm)) with
    | some w =>
      some (fun j : Fin k => if j.val < m then u j else if j.val = m then w else ord.minNode)
    | none => tupleLexSuccOrdAux ord u m (Nat.le_of_succ_le hm)

/-- Full lexicographical `k`-tuple successor under `ord`. -/
def tupleLexSuccOrd {N k : Nat} (ord : NodeOrder N) (u : Fin k -> Fin N) : Option (Fin k -> Fin N) :=
  tupleLexSuccOrdAux ord u k (Nat.le_refl k)

/-- `tupleLexSuccOrdAux` depends only on coordinates `< m`. -/
theorem tupleLexSuccOrdAux_congr {N k : Nat} (ord : NodeOrder N) :
    forall (m : Nat) (hm : m <= k) (u1 u2 : Fin k -> Fin N),
      (forall j : Fin k, j.val < m -> u1 j = u2 j) ->
      tupleLexSuccOrdAux ord u1 m hm = tupleLexSuccOrdAux ord u2 m hm
  | 0, _, _, _, _ => rfl
  | m + 1, hm, u1, u2, hagree => by
    unfold tupleLexSuccOrdAux
    rw [hagree (Fin.mk m hm) (Nat.lt_succ_self m)]
    cases ord.succ (u2 (Fin.mk m hm)) with
    | some w =>
      apply congrArg some
      funext j
      by_cases hj : j.val < m
      . simp only [hj, ite_true]; exact hagree j (Nat.lt_succ_of_lt hj)
      . simp only [hj, ite_false]
    | none =>
      exact tupleLexSuccOrdAux_congr ord m (Nat.le_of_succ_le hm) u1 u2
        (fun j hj => hagree j (Nat.lt_succ_of_lt hj))

/-- Exact rank increment for `tupleLexSuccOrdAux` when returning `some v`. -/
theorem tupleLexSuccOrdAux_rank {N k : Nat} (ord : NodeOrder N) :
    forall (m : Nat) (hm : m <= k) {u v : Fin k -> Fin N},
      tupleLexSuccOrdAux ord u m hm = some v ->
      tupleRankOrdAux ord v m hm = tupleRankOrdAux ord u m hm + 1 /\
      (forall j : Fin k, m <= j.val -> v j = ord.minNode)
  | 0, _, _, _, hs => by cases hs
  | m + 1, hm, u, v, hs => by
    unfold tupleLexSuccOrdAux at hs
    cases hsu : ord.succ (u (Fin.mk m hm)) with
    | some w =>
      rw [hsu] at hs
      simp only [Option.some.injEq] at hs
      subst hs
      have hpre : tupleRankOrdAux ord
          (fun j : Fin k => if j.val < m then u j else if j.val = m then w else ord.minNode)
          m (Nat.le_of_succ_le hm) = tupleRankOrdAux ord u m (Nat.le_of_succ_le hm) :=
        tupleRankOrdAux_congr ord m (Nat.le_of_succ_le hm) _ u
          (fun j hj => by simp only [hj, ite_true])
      have hlast : (if m < m then u (Fin.mk m hm) else if m = m then w else ord.minNode) = w := by
        simp only [Nat.lt_irrefl, ite_false, ite_true]
      have hrw := (ord.succ_some_iff (u (Fin.mk m hm)) w).mp hsu
      constructor
      . unfold tupleRankOrdAux
        dsimp only
        rw [hpre, hlast, hrw]
        omega
      . intro j hj
        have h1 : Not (j.val < m) := by omega
        have h2 : Not (j.val = m) := by omega
        simp only [h1, h2, ite_false]
    | none =>
      rw [hsu] at hs
      have ih := tupleLexSuccOrdAux_rank ord m (Nat.le_of_succ_le hm) hs
      have hmax := (ord.succ_none_iff (u (Fin.mk m hm))).mp hsu
      have hvm : v (Fin.mk m hm) = ord.minNode := ih.2 (Fin.mk m hm) (Nat.le_refl m)
      constructor
      . unfold tupleRankOrdAux
        rw [ih.1, hvm, ord.rank_min, Nat.add_mul, Nat.one_mul]
        omega
      . intro j hj; exact ih.2 j (by omega)

/-- Exact rank increment for `tupleLexSuccOrd`. -/
theorem tupleLexSuccOrd_rank {N k : Nat} (ord : NodeOrder N) {u v : Fin k -> Fin N}
    (hs : tupleLexSuccOrd ord u = some v) : tupleRankOrd ord v = tupleRankOrd ord u + 1 :=
  (tupleLexSuccOrdAux_rank ord k (Nat.le_refl k) hs).1

/-- Exact maximum-rank characterization for `tupleLexSuccOrdAux = none`. -/
theorem tupleLexSuccOrdAux_none {N k : Nat} (ord : NodeOrder N) :
    forall (m : Nat) (hm : m <= k) {u : Fin k -> Fin N},
      tupleLexSuccOrdAux ord u m hm = none -> tupleRankOrdAux ord u m hm + 1 = N ^ m
  | 0, _, _, _ => by unfold tupleRankOrdAux; simp
  | m + 1, hm, u, hn => by
    unfold tupleLexSuccOrdAux at hn
    cases hsu : ord.succ (u (Fin.mk m hm)) with
    | some _ => rw [hsu] at hn; cases hn
    | none =>
      rw [hsu] at hn
      have ih := tupleLexSuccOrdAux_none ord m (Nat.le_of_succ_le hm) hn
      have hmax := (ord.succ_none_iff (u (Fin.mk m hm))).mp hsu
      unfold tupleRankOrdAux
      rw [Nat.pow_succ, <- ih, Nat.add_mul, Nat.one_mul]
      omega

/-- Exact maximum-rank characterization for `tupleLexSuccOrd = none`. -/
theorem tupleLexSuccOrd_none {N k : Nat} (ord : NodeOrder N) {u : Fin k -> Fin N}
    (hn : tupleLexSuccOrd ord u = none) : tupleRankOrd ord u + 1 = N ^ k :=
  tupleLexSuccOrdAux_none ord k (Nat.le_refl k) hn

/-- Whenever `tupleRankOrd ord u < tupleRankOrd ord w`, `tupleLexSuccOrd ord u` exists and has
rank `<= tupleRankOrd ord w`. -/
theorem tupleLexSuccOrd_minimal {N k : Nat} (ord : NodeOrder N) {u w : Fin k -> Fin N}
    (hlt : tupleRankOrd ord u < tupleRankOrd ord w) :
    Exists fun v : Fin k -> Fin N =>
      tupleLexSuccOrd ord u = some v /\ tupleRankOrd ord v <= tupleRankOrd ord w := by
  cases hs : tupleLexSuccOrd ord u with
  | none =>
    have hmax := tupleLexSuccOrd_none ord hs
    have hltW := tupleRankOrd_lt ord w
    omega
  | some v =>
    have hr := tupleLexSuccOrd_rank ord hs
    exact Exists.intro v (And.intro rfl (by omega))

/-- Well-ordering helper on any finite ranked carrier `(alpha, bound, rk)`. -/
theorem exists_min_ranked {alpha : Type} (bound : Nat) (rk : alpha -> Nat)
    (hrk_lt : forall x : alpha, rk x < bound) (P : alpha -> Prop) (minRank : Nat)
    (hex : Exists fun w : alpha => minRank <= rk w /\ P w) :
    Exists fun w : alpha => minRank <= rk w /\ P w /\
      forall w' : alpha, minRank <= rk w' -> rk w' < rk w -> Not (P w') := by
  suffices forall (n : Nat),
      (Exists fun w : alpha => minRank <= rk w /\ rk w < n /\ P w) ->
      Exists fun w : alpha => minRank <= rk w /\ P w /\
        forall w' : alpha, minRank <= rk w' -> rk w' < rk w -> Not (P w') by
    cases hex with | intro w hw =>
      exact this bound (Exists.intro w (And.intro hw.1 (And.intro (hrk_lt w) hw.2)))
  intro n
  induction n with
  | zero => intro h; cases h with | intro _ hw => exact absurd hw.2.1 (Nat.not_lt_zero _)
  | succ n' ih =>
    intro h
    by_cases hprev : Exists fun w : alpha => minRank <= rk w /\ rk w < n' /\ P w
    . exact ih hprev
    . cases h with | intro w hw =>
        refine Exists.intro w (And.intro hw.1 (And.intro hw.2.2 fun w' h1 h2 hp' => ?_))
        have hlt : rk w' < n' := by omega
        exact hprev (Exists.intro w' (And.intro h1 (And.intro hlt hp')))

/-- Every vertex in a functional Sipser tree `t_k(v)` over a finite ranked carrier has distance
strictly below `bound`. -/
theorem sipserDist_lt_bound {alpha : Type} (bound : Nat) (rk : alpha -> Nat)
    (hrk_lt : forall x : alpha, rk x < bound) (hrk_inj : forall {x y : alpha}, rk x = rk y -> x = y)
    {R : alpha -> alpha -> Prop} (hfunc : forall a b1 b2, R a b1 -> R a b2 -> b1 = b2)
    {v u : alpha} {d : Nat} (hd : SipserDist R v u d) : d < bound := by
  have hlist : forall {w : alpha} {m : Nat}, SipserDist R v w m ->
      Exists fun L : List Nat => L.length = m + 1 /\ L.Nodup /\
        (forall r : Nat, Membership.mem L r ->
          Exists fun x : alpha => Exists fun dx : Nat =>
            dx <= m /\ SipserDist R v x dx /\ rk x = r) := by
    intro w m hdm
    induction hdm with
    | zero =>
      refine Exists.intro [rk v] (And.intro rfl (And.intro (by simp) fun r hr => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      exact Exists.intro v
        (Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro SipserDist.zero hr.symm)))
    | @succ a b dm hne hab hdb ih =>
      cases ih with | intro L hL =>
        refine Exists.intro (rk a :: L) (And.intro (by simp [hL.1]) (And.intro ?_ ?_))
        . rw [List.nodup_cons]
          refine And.intro (fun hm => ?_) hL.2.1
          cases hL.2.2 (rk a) hm with | intro x hx => cases hx with | intro dx hdx =>
            have hxa : x = a := hrk_inj hdx.2.2
            subst hxa
            have hdeq := sipserDist_unique hfunc hdx.2.1 (SipserDist.succ hne hab hdb)
            omega
        . intro r hr
          cases List.mem_cons.mp hr with
          | inl hh =>
            exact Exists.intro a (Exists.intro (dm + 1)
              (And.intro (Nat.le_refl _) (And.intro (SipserDist.succ hne hab hdb) hh.symm)))
          | inr ht =>
            cases hL.2.2 r ht with | intro x hx => cases hx with | intro dx hdx =>
              exact Exists.intro x (Exists.intro dx (And.intro (Nat.le_succ_of_le hdx.1) hdx.2))
  cases hlist hd with | intro L hL =>
    have hlt : forall r : Nat, Membership.mem L r -> r < bound := fun r hr => by
      cases hL.2.2 r hr with | intro x hx => cases hx with | intro _ hdx =>
        rw [<- hdx.2.2]
        exact hrk_lt x
    have hle := nodup_lt_length_le bound L hL.2.1 hlt
    omega

/-- Polymorphic repaired Sipser `t_k(v)` backward DFS theorem over any finite ranked carrier
`(alpha, bound, rk)`: any transition system implementing the 6 descend/ascend transitions
(enforcing `z' > x' /\ z' != v` on right-sibling search) decides `RTC R target v` in finite steps. -/
theorem sipser_dfs_ranked {alpha : Type} (bound : Nat) (rk : alpha -> Nat)
    (hrk_lt : forall x : alpha, rk x < bound) (hrk_inj : forall {x y : alpha}, rk x = rk y -> x = y)
    {State : Type} (StepS : State -> State -> Prop)
    (descState ascState : alpha -> State) (accState rejState : State)
    (R : alpha -> alpha -> Prop) (hfunc : forall a b1 b2, R a b1 -> R a b2 -> b1 = b2)
    (target v : alpha)
    (hDescAcc : forall u, u = target -> StepS (descState u) accState)
    (hDescChild : forall u c, Not (u = target) -> Not (c = v) -> R c u ->
      (forall w', rk w' < rk c -> Not (Not (w' = v) /\ R w' u)) ->
      StepS (descState u) (descState c))
    (hDescNoChild : forall u, Not (u = target) ->
      (forall w, Not (Not (w = v) /\ R w u)) -> StepS (descState u) (ascState u))
    (hAscRej : StepS (ascState v) rejState)
    (hAscSib : forall u par s, Not (u = v) -> R u par ->
      rk u < rk s -> Not (s = v) -> R s par ->
      (forall w', rk u < rk w' -> rk w' < rk s -> Not (Not (w' = v) /\ R w' par)) ->
      StepS (ascState u) (descState s))
    (hAscPar : forall u par, Not (u = v) -> R u par ->
      (forall w, rk u < rk w -> Not (Not (w = v) /\ R w par)) ->
      StepS (ascState u) (ascState par)) :
    (RTC R target v -> RTC StepS (descState v) accState) /\
    (Not (RTC R target v) -> RTC StepS (descState v) rejState) := by
  have hsub : forall (rem : Nat) (cur : alpha) (d : Nat),
      SipserDist R v cur d -> bound - d = rem ->
      (RTC (SipserEdge R v) target cur -> RTC StepS (descState cur) accState) /\
      (Not (RTC (SipserEdge R v) target cur) -> RTC StepS (descState cur) (ascState cur)) := by
    intro rem
    induction rem with
    | zero =>
      intro cur d hd hrem
      have := sipserDist_lt_bound bound rk hrk_lt hrk_inj hfunc hd
      omega
    | succ rem' ih =>
      intro cur d hd hrem
      have htail : forall (rrem : Nat) (prev : alpha),
          Not (prev = v) -> R prev cur -> bound - (rk prev + 1) <= rrem ->
          ((Exists fun c => rk prev < rk c /\ Not (c = v) /\ R c cur /\
              RTC (SipserEdge R v) target c) ->
            RTC StepS (ascState prev) accState) /\
          ((forall c, rk prev < rk c -> Not (c = v) -> R c cur ->
              Not (RTC (SipserEdge R v) target c)) ->
            RTC StepS (ascState prev) (ascState cur)) := by
        intro rrem
        induction rrem with
        | zero =>
          intro prev hneP hRp hrrem
          have hno : forall w, rk prev < rk w -> Not (Not (w = v) /\ R w cur) := fun w hlt _ => by
            have := hrk_lt w
            omega
          refine And.intro (fun hex => ?_) (fun _ => RTC.of_rel (hAscPar prev cur hneP hRp hno))
          cases hex with | intro c hc => exact False.elim (hno c hc.1 (And.intro hc.2.1 hc.2.2.1))
        | succ rrem' ihr =>
          intro prev hneP hRp hrrem
          by_cases hexSib : Exists fun w => rk prev + 1 <= rk w /\ (Not (w = v) /\ R w cur)
          . cases exists_min_ranked bound rk hrk_lt (fun w => Not (w = v) /\ R w cur)
                (rk prev + 1) hexSib with | intro s hs =>
              have hstepS : StepS (ascState prev) (descState s) :=
                hAscSib prev cur s hneP hRp (by omega) hs.2.1.1 hs.2.1.2
                  (fun w' h1 h2 => hs.2.2 w' (by omega) h2)
              have hsDist : SipserDist R v s (d + 1) := SipserDist.succ hs.2.1.1 hs.2.1.2 hd
              have hsSub := ih s (d + 1) hsDist
                (by have := sipserDist_lt_bound bound rk hrk_lt hrk_inj hfunc hsDist; omega)
              have hltS := hrk_lt s
              have hNext := ihr s hs.2.1.1 hs.2.1.2 (by omega)
              constructor
              . intro hexT
                by_cases hinS : RTC (SipserEdge R v) target s
                . exact RTC.step hstepS (hsSub.1 hinS)
                . have hexAfter : Exists fun c => rk s < rk c /\ Not (c = v) /\ R c cur /\
                      RTC (SipserEdge R v) target c := by
                    cases hexT with | intro c hc =>
                      cases Nat.lt_or_ge (rk c) (rk s) with
                      | inl hlt =>
                        exact False.elim (hs.2.2 c (by omega) hlt (And.intro hc.2.1 hc.2.2.1))
                      | inr hge =>
                        cases Nat.eq_or_lt_of_le hge with
                        | inl heq =>
                          have hcs : c = s := hrk_inj heq.symm
                          subst hcs
                          exact False.elim (hinS hc.2.2.2)
                        | inr hgt => exact Exists.intro c (And.intro hgt hc.2)
                  exact RTC.step hstepS (RTC.trans (hsSub.2 hinS) (hNext.1 hexAfter))
              . intro hnoT
                have hnoS : Not (RTC (SipserEdge R v) target s) :=
                  hnoT s (by omega) hs.2.1.1 hs.2.1.2
                exact RTC.step hstepS (RTC.trans (hsSub.2 hnoS)
                  (hNext.2 (fun c hgt hnv hrc => hnoT c (by omega) hnv hrc)))
          . have hno : forall w, rk prev < rk w -> Not (Not (w = v) /\ R w cur) := fun w hlt hw =>
              hexSib (Exists.intro w (And.intro (by omega) hw))
            refine And.intro (fun hex => ?_) (fun _ => RTC.of_rel (hAscPar prev cur hneP hRp hno))
            cases hex with | intro c hc => exact False.elim (hno c hc.1 (And.intro hc.2.1 hc.2.2.1))
      by_cases hEq : cur = target
      . refine And.intro (fun _ => RTC.of_rel (hDescAcc cur hEq))
          (fun hnot => False.elim (hnot (by rw [hEq]; exact RTC.refl target)))
      . by_cases hexCh : Exists fun w => 0 <= rk w /\ (Not (w = v) /\ R w cur)
        . cases exists_min_ranked bound rk hrk_lt (fun w => Not (w = v) /\ R w cur) 0 hexCh with
          | intro c hc =>
            have hstepC : StepS (descState cur) (descState c) :=
              hDescChild cur c hEq hc.2.1.1 hc.2.1.2 (fun w' hlt => hc.2.2 w' (Nat.zero_le _) hlt)
            have hcDist : SipserDist R v c (d + 1) := SipserDist.succ hc.2.1.1 hc.2.1.2 hd
            have hcSub := ih c (d + 1) hcDist
              (by have := sipserDist_lt_bound bound rk hrk_lt hrk_inj hfunc hcDist; omega)
            have hTail := htail (bound - (rk c + 1)) c hc.2.1.1 hc.2.1.2 (Nat.le_refl _)
            constructor
            . intro hin
              by_cases hinC : RTC (SipserEdge R v) target c
              . exact RTC.step hstepC (hcSub.1 hinC)
              . have hexAfter : Exists fun c2 => rk c < rk c2 /\ Not (c2 = v) /\ R c2 cur /\
                    RTC (SipserEdge R v) target c2 := by
                  cases sipser_subtree_split.mp hin with
                  | inl hte => exact absurd hte.symm hEq
                  | inr hex =>
                    cases hex with | intro c2 hc2 =>
                      cases Nat.lt_or_ge (rk c2) (rk c) with
                      | inl hlt =>
                        exact False.elim (hc.2.2 c2 (Nat.zero_le _) hlt (And.intro hc2.1 hc2.2.1))
                      | inr hge =>
                        cases Nat.eq_or_lt_of_le hge with
                        | inl heq =>
                          have hcc : c2 = c := hrk_inj heq.symm
                          subst hcc
                          exact False.elim (hinC hc2.2.2)
                        | inr hgt => exact Exists.intro c2 (And.intro hgt hc2)
                exact RTC.step hstepC (RTC.trans (hcSub.2 hinC) (hTail.1 hexAfter))
            . intro hnot
              have hnotC : Not (RTC (SipserEdge R v) target c) := fun hinC =>
                hnot (sipser_subtree_split.mpr (Or.inr
                  (Exists.intro c (And.intro hc.2.1.1 (And.intro hc.2.1.2 hinC)))))
              exact RTC.step hstepC (RTC.trans (hcSub.2 hnotC) (hTail.2 (fun c2 _ hnv hrc hin2 =>
                hnot (sipser_subtree_split.mpr (Or.inr
                  (Exists.intro c2 (And.intro hnv (And.intro hrc hin2))))))))
        . have hnoCh : forall w, Not (Not (w = v) /\ R w cur) := fun w hw =>
            hexCh (Exists.intro w (And.intro (Nat.zero_le _) hw))
          refine And.intro (fun hin => ?_) (fun _ => RTC.of_rel (hDescNoChild cur hEq hnoCh))
          cases sipser_subtree_split.mp hin with
          | inl hte => exact absurd hte.symm hEq
          | inr hex => cases hex with | intro c hc => exact False.elim (hnoCh c (And.intro hc.1 hc.2.1))
  have hroot := hsub (bound - 0) v 0 SipserDist.zero rfl
  constructor
  . intro hr; exact hroot.1 ((rtc_iff_rtc_sipserEdge R v target).mp hr)
  . intro hnr
    have hnotE : Not (RTC (SipserEdge R v) target v) := fun he =>
      hnr ((rtc_iff_rtc_sipserEdge R v target).mpr he)
    exact RTC.step_right (hroot.2 hnotE) hAscRej

/-! ## Section 2: Unified `GraphOrderToolkit` Interface and Derived `k`-Tuple Combinators -/

/-- Unified graph-navigation toolkit providing an origin-anchored `NodeOrder` together with
deterministic, stack-preserving `moveHeadToOrigin`, `moveHeadToPebble`, and `moveHeadGuideSucc`
blocks above any frozen base `base >= 1` (with `origin` stored at pebble `0`). -/
structure GraphOrderToolkit {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (noJumpsReq : Bool) where
  -- Number of scratch pebbles required strictly above `base`.
  extraPebbles : Nat
  -- Total node order anchored at `origin` for every graph `g` in `F`.
  nodeOrder : forall g : LabeledGraph numSyms, F g -> Fin g.numNodes -> NodeOrder g.numNodes
  -- `origin` is always the minimum node of `nodeOrder`.
  nodeOrder_min : forall g (hg : F g) (origin : Fin g.numNodes),
    (nodeOrder g hg origin).minNode = origin
  -- Move head `i` to the origin node marked by pebble `0`.
  moveHeadToOrigin : forall (P base : Nat), 1 <= base -> base + extraPebbles <= P ->
    Fin k -> GBlock numSyms k P
  -- Deterministic well-formedness of `moveHeadToOrigin` above `base`.
  moveHeadToOrigin_detWF : forall (P base : Nat) (hb : 1 <= base) (hP : base + extraPebbles <= P)
    (i : Fin k), (moveHeadToOrigin P base hb hP i).DetWF base
  -- `NoJumps` guarantee for `moveHeadToOrigin` when `noJumpsReq = true`.
  moveHeadToOrigin_noJumps : noJumpsReq = true ->
    forall (P base : Nat) (hb : 1 <= base) (hP : base + extraPebbles <= P) (i : Fin k),
      (moveHeadToOrigin P base hb hP i).NoJumps
  -- Exact reachability specification for `moveHeadToOrigin`.
  moveHeadToOrigin_reach : forall (P base : Nat) (hb : 1 <= base) (hP : base + extraPebbles <= P)
    (i : Fin k) (g : LabeledGraph numSyms), F g -> forall (origin : Fin g.numNodes)
    (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P),
    GStackNodup alpha -> GStackBounded base alpha ->
    Membership.mem alpha (Prod.mk (Fin.mk 0 (by omega)) origin) ->
    GReach (moveHeadToOrigin P base hb hP i).toGNPWA g
      (GConfig.mk (moveHeadToOrigin P base hb hP i).entry u alpha)
      (GConfig.mk (moveHeadToOrigin P base hb hP i).exitT (gUpdateHead u i origin) alpha)
  -- Move head `i` to the node marked by frozen pebble `p` (`p.val < base`).
  moveHeadToPebble : forall (P base : Nat), 1 <= base -> base + extraPebbles <= P ->
    Fin k -> (p : Fin P) -> p.val < base -> GBlock numSyms k P
  -- Deterministic well-formedness of `moveHeadToPebble` above `base`.
  moveHeadToPebble_detWF : forall (P base : Nat) (hb : 1 <= base) (hP : base + extraPebbles <= P)
    (i : Fin k) (p : Fin P) (hp : p.val < base),
    (moveHeadToPebble P base hb hP i p hp).DetWF base
  -- `NoJumps` guarantee for `moveHeadToPebble` when `noJumpsReq = true`.
  moveHeadToPebble_noJumps : noJumpsReq = true ->
    forall (P base : Nat) (hb : 1 <= base) (hP : base + extraPebbles <= P)
      (i : Fin k) (p : Fin P) (hp : p.val < base),
      (moveHeadToPebble P base hb hP i p hp).NoJumps
  -- Exact reachability specification for `moveHeadToPebble`.
  moveHeadToPebble_reach : forall (P base : Nat) (hb : 1 <= base) (hP : base + extraPebbles <= P)
    (i : Fin k) (p : Fin P) (hp : p.val < base) (g : LabeledGraph numSyms), F g ->
    forall (origin target : Fin g.numNodes) (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P),
    GStackNodup alpha -> GStackBounded base alpha ->
    Membership.mem alpha (Prod.mk (Fin.mk 0 (by omega)) origin) ->
    Membership.mem alpha (Prod.mk p target) ->
    GReach (moveHeadToPebble P base hb hP i p hp).toGNPWA g
      (GConfig.mk (moveHeadToPebble P base hb hP i p hp).entry u alpha)
      (GConfig.mk (moveHeadToPebble P base hb hP i p hp).exitT (gUpdateHead u i target) alpha)
  -- Advance head `i` to its successor in `nodeOrder` (`exitT` on `some v`, `exitF` at `origin` on `none`).
  moveHeadGuideSucc : forall (P base : Nat), 1 <= base -> base + extraPebbles <= P ->
    Fin k -> GBlock numSyms k P
  -- Deterministic well-formedness of `moveHeadGuideSucc` above `base`.
  moveHeadGuideSucc_detWF : forall (P base : Nat) (hb : 1 <= base) (hP : base + extraPebbles <= P)
    (i : Fin k), (moveHeadGuideSucc P base hb hP i).DetWF base
  -- `NoJumps` guarantee for `moveHeadGuideSucc` when `noJumpsReq = true`.
  moveHeadGuideSucc_noJumps : noJumpsReq = true ->
    forall (P base : Nat) (hb : 1 <= base) (hP : base + extraPebbles <= P) (i : Fin k),
      (moveHeadGuideSucc P base hb hP i).NoJumps
  -- Exact reachability specification for `moveHeadGuideSucc`.
  moveHeadGuideSucc_reach : forall (P base : Nat) (hb : 1 <= base) (hP : base + extraPebbles <= P)
    (i : Fin k) (g : LabeledGraph numSyms) (hg : F g) (origin : Fin g.numNodes)
    (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P),
    GStackNodup alpha -> GStackBounded base alpha ->
    Membership.mem alpha (Prod.mk (Fin.mk 0 (by omega)) origin) ->
    (forall v : Fin g.numNodes, (nodeOrder g hg origin).succ (u i) = some v ->
      GReach (moveHeadGuideSucc P base hb hP i).toGNPWA g
        (GConfig.mk (moveHeadGuideSucc P base hb hP i).entry u alpha)
        (GConfig.mk (moveHeadGuideSucc P base hb hP i).exitT (gUpdateHead u i v) alpha)) /\
    ((nodeOrder g hg origin).succ (u i) = none ->
      GReach (moveHeadGuideSucc P base hb hP i).toGNPWA g
        (GConfig.mk (moveHeadGuideSucc P base hb hP i).entry u alpha)
        (GConfig.mk (moveHeadGuideSucc P base hb hP i).exitF (gUpdateHead u i origin) alpha))

/-- Sequentially move each head `0, ..., k - 1` using a per-head movement block `moveHead`. -/
def gMoveTupleVia {numSyms k P : Nat} (moveHead : Fin k -> GBlock numSyms k P) :
    GBlock numSyms k P :=
  gBlockSeqRange k (fun i hi => moveHead (Fin.mk i hi)) 0 k (by omega)

/-- Execution specification of `gMoveTupleVia`. -/
theorem gMoveTupleVia_reach {numSyms k P : Nat} (moveHead : Fin k -> GBlock numSyms k P)
    (g : LabeledGraph numSyms) (u target : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hmove : forall (i : Fin k) (v : Fin k -> Fin g.numNodes),
      GReach (moveHead i).toGNPWA g (GConfig.mk (moveHead i).entry v alpha)
        (GConfig.mk (moveHead i).exitT (gUpdateHead v i (target i)) alpha)) :
    GReach (gMoveTupleVia moveHead).toGNPWA g (GConfig.mk (gMoveTupleVia moveHead).entry u alpha)
      (GConfig.mk (gMoveTupleVia moveHead).exitT target alpha) := by
  let st : Nat -> Prod (Fin k -> Fin g.numNodes) (GPebStack g P) :=
    fun r => Prod.mk (fun j => if j.val < r then target j else u j) alpha
  have hr := gBlockSeqRange_reach_allT k (fun i hi => moveHead (Fin.mk i hi)) g st
    (fun i hi => by
      dsimp only [st]
      have hupd : gUpdateHead (fun j : Fin k => if j.val < i then target j else u j)
          (Fin.mk i hi) (target (Fin.mk i hi)) =
          (fun j : Fin k => if j.val < i + 1 then target j else u j) := by
        funext j
        unfold gUpdateHead
        by_cases hj : j = Fin.mk i hi
        . subst hj
          simp only [ite_true, Nat.lt_succ_self]
        . have hne : Not (j.val = i) := fun hv => hj (Fin.ext hv)
          simp only [hj, ite_false]
          by_cases hlt : j.val < i
          . have hlt1 : j.val < i + 1 := Nat.lt_succ_of_lt hlt
            simp only [hlt, hlt1, ite_true]
          . have hlt1 : Not (j.val < i + 1) := by omega
            simp only [hlt, hlt1, ite_false]
      rw [<- hupd]
      exact hmove (Fin.mk i hi) _) 0 k (by omega)
  have hst0 : (st 0).1 = u := funext fun j => by
    dsimp only [st]
    simp only [Nat.not_lt_zero, ite_false]
  have hstk : (st (0 + k)).1 = target := funext fun j => by
    dsimp only [st]
    simp only [Nat.zero_add, j.isLt, ite_true]
  rw [hst0, hstk] at hr
  exact hr

/-- Move all `k` heads to `origin` using `tk.moveHeadToOrigin`. -/
def tkMoveAllHeadsToOrigin {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P) :
    GBlock numSyms k P :=
  gMoveTupleVia (tk.moveHeadToOrigin P base hb hP)

/-- `tkMoveAllHeadsToOrigin` is `DetWF base`. -/
theorem tkMoveAllHeadsToOrigin_detWF {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P) :
    (tkMoveAllHeadsToOrigin tk hb hP).DetWF base :=
  gBlockSeqRange_detWF k _ base
    (fun i hi => tk.moveHeadToOrigin_detWF P base hb hP (Fin.mk i hi)) 0 k (by omega)

/-- `tkMoveAllHeadsToOrigin` preserves `NoJumps` when `nj = true`. -/
theorem tkMoveAllHeadsToOrigin_noJumps {numSyms k P base : Nat} {F : GraphFamily numSyms}
    {nj : Bool} (tk : GraphOrderToolkit F k nj) (hnj : nj = true)
    (hb : 1 <= base) (hP : base + tk.extraPebbles <= P) :
    (tkMoveAllHeadsToOrigin tk hb hP).NoJumps :=
  gBlockSeqRange_noJumps k _
    (fun i hi => tk.moveHeadToOrigin_noJumps hnj P base hb hP (Fin.mk i hi)) 0 k (by omega)

/-- Execution specification of `tkMoveAllHeadsToOrigin`. -/
theorem tkMoveAllHeadsToOrigin_reach {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P)
    (g : LabeledGraph numSyms) (hg : F g) (origin : Fin g.numNodes)
    (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha) (hbnd : GStackBounded base alpha)
    (horig : Membership.mem alpha (Prod.mk (Fin.mk 0 (by omega)) origin)) :
    GReach (tkMoveAllHeadsToOrigin tk hb hP).toGNPWA g
      (GConfig.mk (tkMoveAllHeadsToOrigin tk hb hP).entry u alpha)
      (GConfig.mk (tkMoveAllHeadsToOrigin tk hb hP).exitT (constTuple k origin) alpha) :=
  gMoveTupleVia_reach (tk.moveHeadToOrigin P base hb hP) g u (constTuple k origin) alpha
    (fun i v => tk.moveHeadToOrigin_reach P base hb hP i g hg origin v alpha hnd hbnd horig)

/-- Move all `k` heads to pebbles `xs 0, ..., xs (k - 1)` below `base`. -/
def tkMoveTupleToPebbles {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P)
    (xs : Fin k -> Fin P) (hxs : forall i : Fin k, (xs i).val < base) : GBlock numSyms k P :=
  gMoveTupleVia (fun i => tk.moveHeadToPebble P base hb hP i (xs i) (hxs i))

/-- `tkMoveTupleToPebbles` is `DetWF base`. -/
theorem tkMoveTupleToPebbles_detWF {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P)
    (xs : Fin k -> Fin P) (hxs : forall i : Fin k, (xs i).val < base) :
    (tkMoveTupleToPebbles tk hb hP xs hxs).DetWF base :=
  gBlockSeqRange_detWF k _ base
    (fun i hi => tk.moveHeadToPebble_detWF P base hb hP (Fin.mk i hi) (xs (Fin.mk i hi)) (hxs _))
    0 k (by omega)

/-- `tkMoveTupleToPebbles` preserves `NoJumps` when `nj = true`. -/
theorem tkMoveTupleToPebbles_noJumps {numSyms k P base : Nat} {F : GraphFamily numSyms}
    {nj : Bool} (tk : GraphOrderToolkit F k nj) (hnj : nj = true)
    (hb : 1 <= base) (hP : base + tk.extraPebbles <= P)
    (xs : Fin k -> Fin P) (hxs : forall i : Fin k, (xs i).val < base) :
    (tkMoveTupleToPebbles tk hb hP xs hxs).NoJumps :=
  gBlockSeqRange_noJumps k _
    (fun i hi => tk.moveHeadToPebble_noJumps hnj P base hb hP
      (Fin.mk i hi) (xs (Fin.mk i hi)) (hxs _)) 0 k (by omega)

/-- Execution specification of `tkMoveTupleToPebbles`. -/
theorem tkMoveTupleToPebbles_reach {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P)
    (xs : Fin k -> Fin P) (hxs : forall i : Fin k, (xs i).val < base)
    (g : LabeledGraph numSyms) (hg : F g) (origin : Fin g.numNodes)
    (u target : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha) (hbnd : GStackBounded base alpha)
    (horig : Membership.mem alpha (Prod.mk (Fin.mk 0 (by omega)) origin))
    (hmem : forall i : Fin k, Membership.mem alpha (Prod.mk (xs i) (target i))) :
    GReach (tkMoveTupleToPebbles tk hb hP xs hxs).toGNPWA g
      (GConfig.mk (tkMoveTupleToPebbles tk hb hP xs hxs).entry u alpha)
      (GConfig.mk (tkMoveTupleToPebbles tk hb hP xs hxs).exitT target alpha) :=
  gMoveTupleVia_reach _ g u target alpha (fun i v =>
    tk.moveHeadToPebble_reach P base hb hP i (xs i) (hxs i) g hg origin (target i) v alpha
      hnd hbnd horig (hmem i))

/-- Carry-propagating prefix helper matching `tupleLexSuccOrdAux`. -/
def tkMoveTupleToLexSuccAux {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P) :
    (m : Nat) -> m <= k -> GBlock numSyms k P
  | 0, _ => gBlockConst false
  | m + 1, hm =>
    gBlockBranch (tk.moveHeadGuideSucc P base hb hP (Fin.mk m hm)) (gBlockConst true)
      (tkMoveTupleToLexSuccAux tk hb hP m (Nat.le_of_succ_le hm))

/-- Advance the `k`-head tuple to `tupleLexSuccOrd` (`exitT` on `some`, `exitF` at `origin^k` on `none`). -/
def tkMoveTupleToLexSucc {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P) :
    GBlock numSyms k P :=
  tkMoveTupleToLexSuccAux tk hb hP k (Nat.le_refl k)

/-- `tkMoveTupleToLexSuccAux` is `DetWF base`. -/
theorem tkMoveTupleToLexSuccAux_detWF {numSyms k P base : Nat} {F : GraphFamily numSyms}
    {nj : Bool} (tk : GraphOrderToolkit F k nj) (hb : 1 <= base)
    (hP : base + tk.extraPebbles <= P) :
    forall (m : Nat) (hm : m <= k), (tkMoveTupleToLexSuccAux tk hb hP m hm).DetWF base
  | 0, _ => gBlockConst_detWF false base
  | m + 1, hm =>
    gBlockBranch_detWF (tk.moveHeadGuideSucc_detWF P base hb hP (Fin.mk m hm))
      (gBlockConst_detWF true base)
      (tkMoveTupleToLexSuccAux_detWF tk hb hP m (Nat.le_of_succ_le hm))

/-- `tkMoveTupleToLexSucc` is `DetWF base`. -/
theorem tkMoveTupleToLexSucc_detWF {numSyms k P base : Nat} {F : GraphFamily numSyms}
    {nj : Bool} (tk : GraphOrderToolkit F k nj) (hb : 1 <= base)
    (hP : base + tk.extraPebbles <= P) :
    (tkMoveTupleToLexSucc tk hb hP).DetWF base :=
  tkMoveTupleToLexSuccAux_detWF tk hb hP k (Nat.le_refl k)

/-- `tkMoveTupleToLexSuccAux` preserves `NoJumps` when `nj = true`. -/
theorem tkMoveTupleToLexSuccAux_noJumps {numSyms k P base : Nat} {F : GraphFamily numSyms}
    {nj : Bool} (tk : GraphOrderToolkit F k nj) (hnj : nj = true)
    (hb : 1 <= base) (hP : base + tk.extraPebbles <= P) :
    forall (m : Nat) (hm : m <= k), (tkMoveTupleToLexSuccAux tk hb hP m hm).NoJumps
  | 0, _ => gBlockConst_noJumps false
  | m + 1, hm =>
    gBlockBranch_noJumps (tk.moveHeadGuideSucc_noJumps hnj P base hb hP (Fin.mk m hm))
      (gBlockConst_noJumps true)
      (tkMoveTupleToLexSuccAux_noJumps tk hnj hb hP m (Nat.le_of_succ_le hm))

/-- `tkMoveTupleToLexSucc` preserves `NoJumps` when `nj = true`. -/
theorem tkMoveTupleToLexSucc_noJumps {numSyms k P base : Nat} {F : GraphFamily numSyms}
    {nj : Bool} (tk : GraphOrderToolkit F k nj) (hnj : nj = true)
    (hb : 1 <= base) (hP : base + tk.extraPebbles <= P) :
    (tkMoveTupleToLexSucc tk hb hP).NoJumps :=
  tkMoveTupleToLexSuccAux_noJumps tk hnj hb hP k (Nat.le_refl k)

/-- Execution specification of `tkMoveTupleToLexSuccAux`. -/
theorem tkMoveTupleToLexSuccAux_reach {numSyms k P base : Nat} {F : GraphFamily numSyms}
    {nj : Bool} (tk : GraphOrderToolkit F k nj) (hb : 1 <= base)
    (hP : base + tk.extraPebbles <= P) (g : LabeledGraph numSyms) (hg : F g)
    (origin : Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha) (hbnd : GStackBounded base alpha)
    (horig : Membership.mem alpha (Prod.mk (Fin.mk 0 (by omega)) origin)) :
    forall (m : Nat) (hm : m <= k) (u : Fin k -> Fin g.numNodes),
      (forall j : Fin k, m <= j.val -> u j = origin) ->
      (forall v : Fin k -> Fin g.numNodes,
        tupleLexSuccOrdAux (tk.nodeOrder g hg origin) u m hm = some v ->
        GReach (tkMoveTupleToLexSuccAux tk hb hP m hm).toGNPWA g
          (GConfig.mk (tkMoveTupleToLexSuccAux tk hb hP m hm).entry u alpha)
          (GConfig.mk (tkMoveTupleToLexSuccAux tk hb hP m hm).exitT v alpha)) /\
      (tupleLexSuccOrdAux (tk.nodeOrder g hg origin) u m hm = none ->
        GReach (tkMoveTupleToLexSuccAux tk hb hP m hm).toGNPWA g
          (GConfig.mk (tkMoveTupleToLexSuccAux tk hb hP m hm).entry u alpha)
          (GConfig.mk (tkMoveTupleToLexSuccAux tk hb hP m hm).exitF (constTuple k origin) alpha))
  | 0, _, u, hall =>
    And.intro (fun _ hv => by simp [tupleLexSuccOrdAux] at hv)
      (fun _ => by
        rw [show u = constTuple k origin from funext fun j => hall j (Nat.zero_le _)]
        exact RTC.refl _)
  | m + 1, hm, u, hall => by
    have hmin : (tk.nodeOrder g hg origin).minNode = origin := tk.nodeOrder_min g hg origin
    have hstep := tk.moveHeadGuideSucc_reach P base hb hP (Fin.mk m hm) g hg origin u alpha
      hnd hbnd horig
    cases hs : (tk.nodeOrder g hg origin).succ (u (Fin.mk m hm)) with
    | some w =>
      have hupd : gUpdateHead u (Fin.mk m hm) w =
          (fun j : Fin k => if j.val < m then u j else if j.val = m then w
            else (tk.nodeOrder g hg origin).minNode) := by
        funext j
        unfold gUpdateHead
        by_cases hjlt : j.val < m
        . have hne : Not (j = Fin.mk m hm) := fun he => by
            have hv := congrArg Fin.val he
            dsimp only at hv
            omega
          simp [hne, hjlt]
        . by_cases hjeq : j.val = m
          . simp [show j = Fin.mk m hm from Fin.ext hjeq]
          . simp [show Not (j = Fin.mk m hm) from fun he => hjeq (congrArg Fin.val he),
              hjlt, hjeq, hmin, hall j (by omega)]
      refine And.intro (fun v hv => ?_) (fun hn => by simp [tupleLexSuccOrdAux, hs] at hn)
      simp only [tupleLexSuccOrdAux, hs, Option.some.injEq] at hv
      subst hv
      have hr1 := hstep.1 w hs
      rw [hupd] at hr1
      exact gBlockBranch_reach_true (res := true) g hr1 (RTC.refl _)
    | none =>
      let u' := gUpdateHead u (Fin.mk m hm) origin
      have hall' : forall j : Fin k, m <= j.val -> u' j = origin := fun j hj => by
        unfold u' gUpdateHead
        by_cases hjeq : j.val = m
        . simp [show j = Fin.mk m hm from Fin.ext hjeq]
        . simp [show Not (j = Fin.mk m hm) from fun he => hjeq (congrArg Fin.val he),
            hall j (by omega)]
      have hcongr := tupleLexSuccOrdAux_congr (tk.nodeOrder g hg origin) m
        (Nat.le_of_succ_le hm) u u' (fun j hj => by
        unfold u' gUpdateHead
        have hne : Not (j = Fin.mk m hm) := fun he => by
          have hv := congrArg Fin.val he
          dsimp only at hv
          omega
        simp [hne])
      have ih := tkMoveTupleToLexSuccAux_reach tk hb hP g hg origin alpha hnd hbnd horig
        m (Nat.le_of_succ_le hm) u' hall'
      constructor
      . intro v hv
        simp only [tupleLexSuccOrdAux, hs] at hv
        rw [hcongr] at hv
        exact gBlockBranch_reach_false (res := true) g (hstep.2 hs) (ih.1 v hv)
      . intro hn
        simp only [tupleLexSuccOrdAux, hs] at hn
        rw [hcongr] at hn
        exact gBlockBranch_reach_false (res := false) g (hstep.2 hs) (ih.2 hn)

/-- Execution specification of `tkMoveTupleToLexSucc`. -/
theorem tkMoveTupleToLexSucc_reach {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P)
    (g : LabeledGraph numSyms) (hg : F g) (origin : Fin g.numNodes)
    (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha) (hbnd : GStackBounded base alpha)
    (horig : Membership.mem alpha (Prod.mk (Fin.mk 0 (by omega)) origin)) :
    (forall v : Fin k -> Fin g.numNodes,
      tupleLexSuccOrd (tk.nodeOrder g hg origin) u = some v ->
      GReach (tkMoveTupleToLexSucc tk hb hP).toGNPWA g
        (GConfig.mk (tkMoveTupleToLexSucc tk hb hP).entry u alpha)
        (GConfig.mk (tkMoveTupleToLexSucc tk hb hP).exitT v alpha)) /\
    (tupleLexSuccOrd (tk.nodeOrder g hg origin) u = none ->
      GReach (tkMoveTupleToLexSucc tk hb hP).toGNPWA g
        (GConfig.mk (tkMoveTupleToLexSucc tk hb hP).entry u alpha)
        (GConfig.mk (tkMoveTupleToLexSucc tk hb hP).exitF (constTuple k origin) alpha)) :=
  tkMoveTupleToLexSuccAux_reach tk hb hP g hg origin alpha hnd hbnd horig k (Nat.le_refl k) u
    (fun j hj => absurd hj (Nat.not_le_of_lt j.isLt))

/-- Generic lexicographical `k`-tuple search block over `GraphOrderToolkit`. -/
def tkLexSearch {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P)
    (Bpred : GBlock numSyms k P) : GBlock numSyms k P :=
  gBlockLoop2 Bpred (tkMoveTupleToLexSucc tk hb hP)

/-- `tkLexSearch` is `DetWF base`. -/
theorem tkLexSearch_detWF {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P)
    {Bpred : GBlock numSyms k P} (h : Bpred.DetWF base) :
    (tkLexSearch tk hb hP Bpred).DetWF base :=
  gBlockLoop2_detWF h (tkMoveTupleToLexSucc_detWF tk hb hP)

/-- `tkLexSearch` preserves `NoJumps` when `nj = true`. -/
theorem tkLexSearch_noJumps {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hnj : nj = true)
    (hb : 1 <= base) (hP : base + tk.extraPebbles <= P)
    {Bpred : GBlock numSyms k P} (h : Bpred.NoJumps) :
    (tkLexSearch tk hb hP Bpred).NoJumps :=
  gBlockLoop2_noJumps h (tkMoveTupleToLexSucc_noJumps tk hnj hb hP)

/-- Execution specification of `tkLexSearch` for any predicate `Pred` on `k`-tuples. -/
theorem tkLexSearch_reach {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P)
    {Bpred : GBlock numSyms k P} (g : LabeledGraph numSyms) (hg : F g) (origin : Fin g.numNodes)
    (alpha : GPebStack g P) (hnd : GStackNodup alpha) (hbnd : GStackBounded base alpha)
    (horig : Membership.mem alpha (Prod.mk (Fin.mk 0 (by omega)) origin))
    (Pred : (Fin k -> Fin g.numNodes) -> Prop)
    (hpred : forall u : Fin k -> Fin g.numNodes,
      (Pred u -> GReach Bpred.toGNPWA g (GConfig.mk Bpred.entry u alpha)
        (GConfig.mk Bpred.exitT u alpha)) /\
      (Not (Pred u) -> GReach Bpred.toGNPWA g (GConfig.mk Bpred.entry u alpha)
        (GConfig.mk Bpred.exitF u alpha))) :
    let ord := tk.nodeOrder g hg origin
    forall (u0 : Fin k -> Fin g.numNodes),
      (forall w : Fin k -> Fin g.numNodes, tupleRankOrd ord u0 <= tupleRankOrd ord w -> Pred w ->
        (forall w' : Fin k -> Fin g.numNodes,
          tupleRankOrd ord u0 <= tupleRankOrd ord w' ->
          tupleRankOrd ord w' < tupleRankOrd ord w -> Not (Pred w')) ->
        GReach (tkLexSearch tk hb hP Bpred).toGNPWA g
          (GConfig.mk (tkLexSearch tk hb hP Bpred).entry u0 alpha)
          (GConfig.mk (tkLexSearch tk hb hP Bpred).exitT w alpha)) /\
      ((forall w : Fin k -> Fin g.numNodes,
          tupleRankOrd ord u0 <= tupleRankOrd ord w -> Not (Pred w)) ->
        GReach (tkLexSearch tk hb hP Bpred).toGNPWA g
          (GConfig.mk (tkLexSearch tk hb hP Bpred).entry u0 alpha)
          (GConfig.mk (tkLexSearch tk hb hP Bpred).exitF (constTuple k origin) alpha)) := by
  let ord := tk.nodeOrder g hg origin
  suffices forall (rem : Nat) (u0 : Fin k -> Fin g.numNodes),
      g.numNodes ^ k - tupleRankOrd ord u0 = rem ->
      (forall w : Fin k -> Fin g.numNodes, tupleRankOrd ord u0 <= tupleRankOrd ord w -> Pred w ->
        (forall w' : Fin k -> Fin g.numNodes,
          tupleRankOrd ord u0 <= tupleRankOrd ord w' ->
          tupleRankOrd ord w' < tupleRankOrd ord w -> Not (Pred w')) ->
        GReach (tkLexSearch tk hb hP Bpred).toGNPWA g
          (GConfig.mk (tkLexSearch tk hb hP Bpred).entry u0 alpha)
          (GConfig.mk (tkLexSearch tk hb hP Bpred).exitT w alpha)) /\
      ((forall w : Fin k -> Fin g.numNodes,
          tupleRankOrd ord u0 <= tupleRankOrd ord w -> Not (Pred w)) ->
        GReach (tkLexSearch tk hb hP Bpred).toGNPWA g
          (GConfig.mk (tkLexSearch tk hb hP Bpred).entry u0 alpha)
          (GConfig.mk (tkLexSearch tk hb hP Bpred).exitF (constTuple k origin) alpha)) from
    fun u0 => this (g.numNodes ^ k - tupleRankOrd ord u0) u0 rfl
  intro rem
  induction rem with
  | zero =>
    intro u0 hrem
    have := tupleRankOrd_lt ord u0
    omega
  | succ rem' ih =>
    intro u0 hrem
    have hsucc := tkMoveTupleToLexSucc_reach tk hb hP g hg origin u0 alpha hnd hbnd horig
    constructor
    . intro w hle hw hmin
      by_cases heq : u0 = w
      . subst heq
        exact (gBlockLoop2_steps g (u2 := u0) (a2 := alpha)).1 ((hpred u0).1 hw)
      . have hneRank : Not (tupleRankOrd ord u0 = tupleRankOrd ord w) :=
          fun hr => heq (tupleRankOrd_inj ord hr)
        have hltRank : tupleRankOrd ord u0 < tupleRankOrd ord w := by omega
        cases tupleLexSuccOrd_minimal ord hltRank with | intro u1 hu1 =>
          have hr1 := tupleLexSuccOrd_rank ord hu1.1
          exact RTC.trans ((gBlockLoop2_steps g).2.1
            ((hpred u0).2 (hmin u0 (Nat.le_refl _) hltRank)) (hsucc.1 u1 hu1.1))
            ((ih u1 (by omega)).1 w (by omega) hw (fun w' h1 h2 => hmin w' (by omega) h2))
    . intro hnone
      cases hs : tupleLexSuccOrd ord u0 with
      | none =>
        exact (gBlockLoop2_steps g).2.2 ((hpred u0).2 (hnone u0 (Nat.le_refl _))) (hsucc.2 hs)
      | some u1 =>
        have hr1 := tupleLexSuccOrd_rank ord hs
        exact RTC.trans ((gBlockLoop2_steps g).2.1
          ((hpred u0).2 (hnone u0 (Nat.le_refl _))) (hsucc.1 u1 hs))
          ((ih u1 (by omega)).2 (fun w hw => hnone w (by omega)))

/-- Save the current `k`-head tuple on fresh pebbles `xs` (with `xs i < base2`), move all heads
to `origin`, run `Bbody`, restore heads to `xs`, and retrieve `xs` preserving `Bbody`'s exit. -/
def tkWithSavedTuple {numSyms k P base2 : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb2 : 1 <= base2) (hP2 : base2 + tk.extraPebbles <= P)
    (xs : Fin k -> Fin P) (hxs : forall i : Fin k, (xs i).val < base2)
    (Bbody : GBlock numSyms k P) : GBlock numSyms k P :=
  let restore := gBlockAnd (tkMoveTupleToPebbles tk hb2 hP2 xs hxs) (gRetrieveTuple xs)
  gBlockAnd (gDropTuple xs)
    (gBlockAnd (tkMoveAllHeadsToOrigin tk hb2 hP2)
      (gBlockBranch Bbody restore (gBlockNeg restore)))

/-- `tkWithSavedTuple` is `DetWF base1` when `base1 <= base2`, `xs >= base1`, and `Bbody` is `DetWF base1`. -/
theorem tkWithSavedTuple_detWF {numSyms k P base1 base2 : Nat} {F : GraphFamily numSyms}
    {nj : Bool} (tk : GraphOrderToolkit F k nj) (hb2 : 1 <= base2)
    (hP2 : base2 + tk.extraPebbles <= P) (hle : base1 <= base2)
    {xs : Fin k -> Fin P} (hxsLt : forall i : Fin k, (xs i).val < base2)
    (hxsGe : forall i : Fin k, base1 <= (xs i).val)
    {Bbody : GBlock numSyms k P} (hbody : Bbody.DetWF base1) :
    (tkWithSavedTuple tk hb2 hP2 xs hxsLt Bbody).DetWF base1 := by
  have hres := gBlockAnd_detWF
    (GBlock.detWF_mono hle (tkMoveTupleToPebbles_detWF tk hb2 hP2 xs hxsLt))
    (gRetrieveTuple_detWF hxsGe)
  exact gBlockAnd_detWF (gDropTuple_detWF hxsGe)
    (gBlockAnd_detWF (GBlock.detWF_mono hle (tkMoveAllHeadsToOrigin_detWF tk hb2 hP2))
      (gBlockBranch_detWF hbody hres (gBlockNeg_detWF hres)))

/-- `tkWithSavedTuple` preserves `NoJumps` when `nj = true`. -/
theorem tkWithSavedTuple_noJumps {numSyms k P base2 : Nat} {F : GraphFamily numSyms}
    {nj : Bool} (tk : GraphOrderToolkit F k nj) (hnj : nj = true)
    (hb2 : 1 <= base2) (hP2 : base2 + tk.extraPebbles <= P)
    (xs : Fin k -> Fin P) (hxsLt : forall i : Fin k, (xs i).val < base2)
    {Bbody : GBlock numSyms k P} (hbody : Bbody.NoJumps) :
    (tkWithSavedTuple tk hb2 hP2 xs hxsLt Bbody).NoJumps := by
  have hres := gBlockAnd_noJumps
    (tkMoveTupleToPebbles_noJumps tk hnj hb2 hP2 xs hxsLt) (gRetrieveTuple_noJumps xs)
  exact gBlockAnd_noJumps (gDropTuple_noJumps xs)
    (gBlockAnd_noJumps (tkMoveAllHeadsToOrigin_noJumps tk hnj hb2 hP2)
      (gBlockBranch_noJumps hbody hres (gBlockNeg_noJumps hres)))

/-- Execution specification of `tkWithSavedTuple`. -/
theorem tkWithSavedTuple_reach {numSyms k P base2 : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb2 : 1 <= base2) (hP2 : base2 + tk.extraPebbles <= P)
    {xs : Fin k -> Fin P} (hinj : forall i j, xs i = xs j -> i = j)
    (hxsLt : forall i : Fin k, (xs i).val < base2) {Bbody : GBlock numSyms k P}
    (g : LabeledGraph numSyms) (hg : F g) (origin : Fin g.numNodes)
    (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha) (hbnd : GStackBounded base2 alpha)
    (horig : Membership.mem alpha (Prod.mk (Fin.mk 0 (by omega)) origin))
    (hdisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xs i)))
    (res : Bool)
    (hbody : GReach Bbody.toGNPWA g
      (GConfig.mk Bbody.entry (constTuple k origin) (gPushTuple u xs alpha))
      (GConfig.mk (if res then Bbody.exitT else Bbody.exitF)
        (constTuple k origin) (gPushTuple u xs alpha))) :
    GReach (tkWithSavedTuple tk hb2 hP2 xs hxsLt Bbody).toGNPWA g
      (GConfig.mk (tkWithSavedTuple tk hb2 hP2 xs hxsLt Bbody).entry u alpha)
      (GConfig.mk (if res then (tkWithSavedTuple tk hb2 hP2 xs hxsLt Bbody).exitT
        else (tkWithSavedTuple tk hb2 hP2 xs hxsLt Bbody).exitF) u alpha) := by
  have hnd1 := gStackNodup_pushTuple u hinj hnd hdisj
  have hbnd1 := gStackBounded_pushTuple u hxsLt hbnd
  have horig1 : Membership.mem (gPushTuple u xs alpha) (Prod.mk (Fin.mk 0 (by omega)) origin) :=
    (mem_gPushTuple_iff u xs alpha _ _).mpr (Or.inr horig)
  have hxsMem : forall i : Fin k, Membership.mem (gPushTuple u xs alpha) (Prod.mk (xs i) (u i)) :=
    fun i => (mem_gPushTuple_iff u xs alpha (xs i) (u i)).mpr
      (Or.inl (Exists.intro i (And.intro rfl rfl)))
  let Bres := gBlockAnd (tkMoveTupleToPebbles tk hb2 hP2 xs hxsLt) (gRetrieveTuple xs)
  have hrestore : GReach Bres.toGNPWA g
      (GConfig.mk Bres.entry (constTuple k origin) (gPushTuple u xs alpha))
      (GConfig.mk Bres.exitT u alpha) :=
    gBlockBranch_reach_true (res := true) g
      (tkMoveTupleToPebbles_reach tk hb2 hP2 xs hxsLt g hg origin (constTuple k origin) u _
        hnd1 hbnd1 horig1 hxsMem)
      (gRetrieveTuple_reach xs g u u alpha)
  let Bbr := gBlockBranch Bbody Bres (gBlockNeg Bres)
  have hbr : GReach Bbr.toGNPWA g
      (GConfig.mk Bbr.entry (constTuple k origin) (gPushTuple u xs alpha))
      (GConfig.mk (if res then Bbr.exitT else Bbr.exitF) u alpha) := by
    cases res with
    | true => exact gBlockBranch_reach_true (res := true) g hbody hrestore
    | false => exact gBlockBranch_reach_false (res := false) g hbody (gBlockNeg_reach g hrestore)
  exact gBlockBranch_reach_true (res := res) g (gDropTuple_reach hinj g u alpha hdisj)
    (gBlockBranch_reach_true (res := res) g
      (tkMoveAllHeadsToOrigin_reach tk hb2 hP2 g hg origin u _ hnd1 hbnd1 horig1) hbr)

/-! ## Section 3: Stratified Guide Simulation Engine (`gStratStepSpec`, `gRunGuide`, `embed1Head`) -/

/-- Canonical top-first key list `[d - 1, ..., 0]` of length `d <= P` for stratified stacks. -/
def canonKeys (P : Nat) : (d : Nat) -> d <= P -> List (Fin P)
  | 0, _ => []
  | d + 1, hd => Fin.mk d hd :: canonKeys P d (Nat.le_of_succ_le hd)

/-- Membership characterization of `canonKeys P d hd`. -/
theorem mem_canonKeys_iff (P : Nat) :
    forall (d : Nat) (hd : d <= P) (x : Fin P),
      Membership.mem (canonKeys P d hd) x <-> x.val < d
  | 0, _, _ => Iff.intro (fun h => by cases h) (fun h => absurd h (Nat.not_lt_zero _))
  | d + 1, hd, x => by
    unfold canonKeys
    rw [List.mem_cons, mem_canonKeys_iff P d (Nat.le_of_succ_le hd)]
    constructor
    . intro h
      cases h with
      | inl he => rw [he]; exact Nat.lt_succ_self d
      | inr hlt => exact Nat.lt_succ_of_lt hlt
    . intro hlt
      by_cases he : x.val = d
      . exact Or.inl (Fin.ext he)
      . exact Or.inr (by omega)

/-- `canonKeys P d hd` is duplicate-free. -/
theorem canonKeys_nodup (P : Nat) :
    forall (d : Nat) (hd : d <= P), (canonKeys P d hd).Nodup
  | 0, _ => List.nodup_nil
  | d + 1, hd => by
    unfold canonKeys
    refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (canonKeys_nodup P d (Nat.le_of_succ_le hd)))
    have hlt := (mem_canonKeys_iff P d (Nat.le_of_succ_le hd) (Fin.mk d hd)).mp hm
    exact Nat.lt_irrefl d hlt

/-- Under `GStackMatch s alpha beta`, `s.length <= P`. -/
theorem gStackMatch_len_le {numSyms P : Nat} {g : LabeledGraph numSyms}
    {s : List (Fin P)} {alpha beta : GPebStack g P} (h : GStackMatch s alpha beta) :
    s.length <= P := by
  induction h with
  | nil => exact Nat.zero_le P
  | cons hlt _ _ => simp only [List.length_cons]; exact hlt

/-- Under `GStackMatch s alpha beta`, the keys of `beta` equal `canonKeys P s.length`. -/
theorem gStackMatch_beta_keys {numSyms P : Nat} {g : LabeledGraph numSyms}
    {s : List (Fin P)} {alpha beta : GPebStack g P} (h : GStackMatch s alpha beta) :
    beta.map Prod.fst = canonKeys P s.length (gStackMatch_len_le h) := by
  induction h with
  | nil => rfl
  | cons hlt h' ih =>
    simp only [List.map_cons, List.length_cons, canonKeys]
    exact congrArg (List.cons _) ih

/-- Two canonical stacks of depth `d` that agree on the node at every slot `r < d` are equal. -/
theorem gStack_eq_of_canonKeys {numSyms P : Nat} {g : LabeledGraph numSyms} :
    forall (d : Nat) (hd : d <= P) (beta1 beta2 : GPebStack g P),
      beta1.map Prod.fst = canonKeys P d hd ->
      beta2.map Prod.fst = canonKeys P d hd ->
      (forall (r : Nat) (hr : r < d), Exists fun w : Fin g.numNodes =>
        Membership.mem beta1 (Prod.mk (Fin.mk r (Nat.lt_of_lt_of_le hr hd)) w) /\
        Membership.mem beta2 (Prod.mk (Fin.mk r (Nat.lt_of_lt_of_le hr hd)) w)) ->
      beta1 = beta2
  | 0, _, beta1, beta2, hk1, hk2, _ => by
    cases beta1 with
    | nil => cases beta2 with | nil => rfl | cons _ _ => simp [canonKeys] at hk2
    | cons _ _ => simp [canonKeys] at hk1
  | d + 1, hd, beta1, beta2, hk1, hk2, hmem => by
    cases beta1 with
    | nil => simp [canonKeys] at hk1
    | cons p1 rest1 =>
      cases beta2 with
      | nil => simp [canonKeys] at hk2
      | cons p2 rest2 =>
        simp only [List.map_cons, canonKeys, List.cons.injEq] at hk1 hk2
        have hnd1 : GStackNodup (p1 :: rest1) := by
          unfold GStackNodup
          rw [List.map_cons, hk1.1, hk1.2]
          exact canonKeys_nodup P (d + 1) hd
        have hnd2 : GStackNodup (p2 :: rest2) := by
          unfold GStackNodup
          rw [List.map_cons, hk2.1, hk2.2]
          exact canonKeys_nodup P (d + 1) hd
        cases hmem d (Nat.lt_succ_self d) with | intro w hw =>
          have h1 : w = p1.2 :=
            (mem_gStack_iff_eq hnd1 (by rw [<- hk1.1]; exact List.Mem.head _)).mp hw.1
          have h2 : w = p2.2 :=
            (mem_gStack_iff_eq hnd2 (by rw [<- hk2.1]; exact List.Mem.head _)).mp hw.2
          have hpEq : p1 = p2 := Prod.ext (hk1.1.trans hk2.1.symm) (h1.symm.trans h2)
          have hrestEq : rest1 = rest2 :=
            gStack_eq_of_canonKeys d (Nat.le_of_succ_le hd) rest1 rest2 hk1.2 hk2.2 (fun r hr => by
              cases hmem r (Nat.lt_succ_of_lt hr) with | intro wr hwr =>
                have hne1 : Not (Fin.mk r (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hr) hd) = p1.1) := by
                  rw [hk1.1]
                  intro he
                  have := congrArg Fin.val he
                  dsimp only at this
                  omega
                have hne2 : Not (Fin.mk r (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hr) hd) = p2.1) := by
                  rw [hk2.1]
                  intro he
                  have := congrArg Fin.val he
                  dsimp only at this
                  omega
                refine Exists.intro wr (And.intro ?_ ?_)
                . cases List.mem_cons.mp hwr.1 with
                  | inl hh => exact False.elim (hne1 (congrArg Prod.fst hh))
                  | inr ht => exact ht
                . cases List.mem_cons.mp hwr.2 with
                  | inl hh => exact False.elim (hne2 (congrArg Prod.fst hh))
                  | inr ht => exact ht)
          rw [hpEq, hrestEq]

/-- Every canonical stack of depth `d` has a unique node at every slot `r < d`. -/
theorem gStack_mem_of_canonKeys {numSyms P : Nat} {g : LabeledGraph numSyms} :
    forall (d : Nat) (hd : d <= P) (beta : GPebStack g P),
      beta.map Prod.fst = canonKeys P d hd ->
      forall (r : Nat) (hr : r < d),
        Exists fun w : Fin g.numNodes =>
          Membership.mem beta (Prod.mk (Fin.mk r (Nat.lt_of_lt_of_le hr hd)) w) := by
  intro d hd beta hkeys r hr
  have hmemFst : Membership.mem (beta.map Prod.fst) (Fin.mk r (Nat.lt_of_lt_of_le hr hd)) := by
    rw [hkeys]
    exact (mem_canonKeys_iff P d hd _).mpr hr
  cases List.mem_map.mp hmemFst with | intro pr hpr =>
    refine Exists.intro pr.2 ?_
    cases pr with | mk x w =>
      dsimp only at hpr
      rw [<- hpr.2]
      exact hpr.1

/-- `gStratify` preserves `NoJumps`. -/
theorem gStratify_noJumps {numSyms k : Nat} {M : GNPWA numSyms k} (hnj : M.NoJumps) :
    (gStratify M).NoJumps := by
  intro ins hm
  dsimp only [gStratify] at hm
  cases List.mem_append.mp hm with
  | inl hstay =>
    unfold gStratStayInstrs at hstay
    cases List.mem_flatMap.mp hstay with | intro q hq =>
    cases List.mem_map.mp hq.2 with | intro si hsi =>
    rw [<- hsi.2]
    trivial
  | inr htr =>
    cases List.mem_flatMap.mp htr with | intro si hsi =>
    cases List.mem_flatMap.mp hsi.2 with | intro orig horig =>
    have hoNj := hnj orig horig.1
    have htrM := horig.2
    unfold gStratTranslateInstr at htrM
    cases hlbl : orig.lbl with
    | op o =>
      rw [hlbl] at htrM hoNj
      dsimp only at htrM
      cases o with
      | stay | inmove _ _ | outmove _ _ =>
        rw [List.mem_singleton.mp htrM]; trivial
      | drop _ x =>
        by_cases hx : Membership.mem (stackOfIdx M.numPebbles si) x
        . simp only [hx, dite_true] at htrM; cases htrM
        . simp only [hx, dite_false] at htrM; rw [List.mem_singleton.mp htrM]; trivial
      | retrieve x =>
        cases (mem_gStratRetrieveInstr_iff orig.src orig.dst si x _ _ ins).mp htrM with
        | intro s' hs' =>
          cases hs'.2 with | intro _ h1 => cases h1 with | intro _ he =>
            rw [he]; trivial
      | jump _ _ => exact False.elim hoNj
    | posTest _ | negTest _ =>
      rw [hlbl] at htrM
      dsimp only at htrM
      rw [List.mem_singleton.mp htrM]
      trivial

/-- `gStratify` preserves `IsGuideOn`. -/
theorem gStratify_isGuideOn {numSyms k : Nat} {G : GNPWA numSyms k} {F : GraphFamily numSyms}
    (hG : IsGuideOn G F) : IsGuideOn (gStratify G) F := by
  refine And.intro (gStratify_isDet hG.1) (fun g hg u => ?_)
  let si0 := idxOfStack G.numPebbles [] List.nodup_nil
  have hm0 : GStackMatch (stackOfIdx G.numPebbles si0) ([] : GPebStack g G.numPebbles) [] := by
    rw [stackOfIdx_idxOfStack]
    exact GStackMatch.nil
  have hgu := hG.2 g hg u
  constructor
  . cases hgu.1 with | intro c hc =>
      cases gStratify_reach_fwd G g hc.1 si0 hm0 with | intro si' h1 =>
      cases h1 with | intro beta' h2 =>
      exact Exists.intro _ (And.intro h2.2
        ((gStratify_halting_iff G g c.state si' c.heads h2.1).mpr hc.2))
  . intro w
    cases hgu.2 w with | intro c hc =>
      cases gStratify_reach_fwd G g hc.1 si0 hm0 with | intro si' h1 =>
      cases h1 with | intro beta' h2 =>
      exact Exists.intro _ (And.intro h2.2 hc.2)

/-- Every `jump` instruction in `gStratify M` references a canonical pebble strictly below
`gStratDepth` of its source state. -/
theorem gStratify_jump_lt_depth {numSyms k : Nat} (M : GNPWA numSyms k)
    (ins' : GPebInstr numSyms k (gStratify M).numStates (gStratify M).numPebbles)
    (hm : Membership.mem (gStratify M).instrs ins')
    {i : Fin k} {x : Fin (gStratify M).numPebbles} (hl : ins'.lbl = .op (.jump i x)) :
    x.val < gStratDepth M.numStates M.numPebbles ins'.src := by
  have hm0 : Membership.mem (gStratify M).instrs ins' := hm
  dsimp only [gStratify] at hm0
  cases List.mem_append.mp hm0 with
  | inl hstay =>
    unfold gStratStayInstrs at hstay
    cases List.mem_flatMap.mp hstay with | intro q0 hq0 =>
    cases List.mem_map.mp hq0.2 with | intro si0 hsi0 =>
    rw [<- hsi0.2] at hl
    cases hl
  | inr htr =>
    cases List.mem_flatMap.mp htr with | intro si0 hsi0 =>
    cases List.mem_flatMap.mp hsi0.2 with | intro orig horig =>
    have htrM := horig.2
    unfold gStratTranslateInstr at htrM
    cases hlbl : orig.lbl with
    | op o =>
      rw [hlbl] at htrM
      dsimp only at htrM
      cases o with
      | stay | inmove _ _ | outmove _ _ =>
        rw [List.mem_singleton.mp htrM] at hl; cases hl
      | drop _ y =>
        by_cases hy : Membership.mem (stackOfIdx M.numPebbles si0) y
        . simp only [hy, dite_true] at htrM; cases htrM
        . simp only [hy, dite_false] at htrM; rw [List.mem_singleton.mp htrM] at hl; cases hl
      | retrieve y =>
        cases (mem_gStratRetrieveInstr_iff orig.src orig.dst si0 y _ _ ins').mp htrM with
        | intro s' hs' =>
          cases hs'.2 with | intro _ h1 => cases h1 with | intro _ he =>
            rw [he] at hl; cases hl
      | jump j y =>
        by_cases hy : Membership.mem (stackOfIdx M.numPebbles si0) y
        . simp only [hy, ite_true] at htrM
          have heq := List.mem_singleton.mp htrM
          rw [heq] at hl |-
          dsimp only at hl |-
          rw [gStratDepth_enc]
          have hxe : x = remapPebId M.numPebbles (stackOfIdx M.numPebbles si0)
              (stackOfIdx_nodup M.numPebbles si0) y := by
            cases hl; rfl
          rw [hxe]
          unfold remapPebId
          simp only [hy, dite_true]
          have hlt := findIdxOf_lt y (stackOfIdx M.numPebbles si0) hy
          omega
        . simp only [hy, ite_false] at htrM; cases htrM
    | posTest _ | negTest _ =>
      rw [hlbl] at htrM
      dsimp only at htrM
      rw [List.mem_singleton.mp htrM] at hl
      cases hl

/-- `canonKeys` is invariant under propositional equality of the depth `d`. -/
theorem canonKeys_eq_of_eq (P : Nat) {d1 d2 : Nat} (h1 : d1 <= P) (h2 : d2 <= P) (heq : d1 = d2) :
    canonKeys P d1 h1 = canonKeys P d2 h2 := by
  subst heq
  rfl

/-- Length of `canonKeys P d hd` equals `d`. -/
theorem canonKeys_length (P : Nat) :
    forall (d : Nat) (hd : d <= P), (canonKeys P d hd).length = d
  | 0, _ => rfl
  | d + 1, hd => by
    unfold canonKeys
    simp [canonKeys_length P d (Nat.le_of_succ_le hd)]

/-- Every configuration reachable from `gInitConfig (gStratify M) g u` has canonical stack keys
`canonKeys M.numPebbles (gStratDepth M.numStates M.numPebbles c.state)`. -/
theorem gStratify_reachable_canon {numSyms k : Nat} (M : GNPWA numSyms k)
    (g : LabeledGraph numSyms) (u : Fin g.numNodes) {c : GConfig (gStratify M) g}
    (hr : GReach (gStratify M) g (gInitConfig (gStratify M) g u) c) :
    c.stack.map Prod.fst = canonKeys M.numPebbles
      (gStratDepth M.numStates M.numPebbles c.state) (gStratDepth_le M.numStates M.numPebbles c.state) := by
  let si0 := idxOfStack M.numPebbles [] List.nodup_nil
  have hm0 : GStackMatch (stackOfIdx M.numPebbles si0) ([] : GPebStack g M.numPebbles) [] := by
    rw [stackOfIdx_idxOfStack]
    exact GStackMatch.nil
  cases gStratify_reach_bwd M g hr M.init si0 false [] rfl hm0 with | intro q2 r1 =>
  cases r1 with | intro si2 r2 => cases r2 with | intro ph2 r3 => cases r3 with | intro alpha2 r4 =>
    have hkeys := gStackMatch_beta_keys r4.2.1
    have hdep : gStratDepth M.numStates M.numPebbles c.state = (stackOfIdx M.numPebbles si2).length := by
      rw [r4.1, gStratDepth_enc]
    rw [canonKeys_eq_of_eq M.numPebbles (gStratDepth_le M.numStates M.numPebbles c.state)
      (gStackMatch_len_le r4.2.1) hdep]
    exact hkeys

/-- Unwind canonical pebbles `0 .. d - 1` (mapped via `pebMap`) in reverse LIFO order. -/
def gUnwindCanon {numSyms k P_M P : Nat} (pebMap : Fin P_M -> Fin P) :
    (d : Nat) -> d <= P_M -> GBlock numSyms k P
  | 0, _ => gBlockConst true
  | d + 1, hd =>
    gBlockAnd (gBlockOp (.retrieve (pebMap (Fin.mk d hd))))
      (gUnwindCanon pebMap d (Nat.le_of_succ_le hd))

/-- `gUnwindCanon` is `DetWF base` whenever `pebMap` lands at or above `base`. -/
theorem gUnwindCanon_detWF {numSyms k P_M P : Nat} {pebMap : Fin P_M -> Fin P} {base : Nat}
    (hge : forall x : Fin P_M, base <= (pebMap x).val) :
    forall (d : Nat) (hd : d <= P_M), (gUnwindCanon (numSyms := numSyms) (k := k) pebMap d hd).DetWF base
  | 0, _ => gBlockConst_detWF true base
  | d + 1, hd =>
    gBlockAnd_detWF (gBlockOp_detWF (.retrieve (pebMap (Fin.mk d hd))) base (hge _))
      (gUnwindCanon_detWF hge d (Nat.le_of_succ_le hd))

/-- `gUnwindCanon` uses no jumps. -/
theorem gUnwindCanon_noJumps {numSyms k P_M P : Nat} (pebMap : Fin P_M -> Fin P) :
    forall (d : Nat) (hd : d <= P_M), (gUnwindCanon (numSyms := numSyms) (k := k) pebMap d hd).NoJumps
  | 0, _ => gBlockConst_noJumps true
  | d + 1, hd =>
    gBlockAnd_noJumps (gBlockOp_noJumps (o := .retrieve (pebMap (Fin.mk d hd))) trivial)
      (gUnwindCanon_noJumps pebMap d (Nat.le_of_succ_le hd))

/-- Execution specification of `gUnwindCanon`: pops any canonical stack `beta` of depth `d` mapped
via `pebMap` off ambient stack `alpha`. -/
theorem gUnwindCanon_reach {numSyms k P_M P : Nat} (pebMap : Fin P_M -> Fin P)
    (g : LabeledGraph numSyms) (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P) :
    forall (d : Nat) (hd : d <= P_M) (beta : GPebStack g P_M),
      beta.map Prod.fst = canonKeys P_M d hd ->
      GReach (gUnwindCanon (numSyms := numSyms) (k := k) pebMap d hd).toGNPWA g
        (GConfig.mk (gUnwindCanon pebMap d hd).entry u (gMapStackPeb pebMap beta ++ alpha))
        (GConfig.mk (gUnwindCanon pebMap d hd).exitT u alpha)
  | 0, _, beta, hk => by
    cases beta with
    | nil => exact RTC.refl _
    | cons _ _ => simp [canonKeys] at hk
  | d + 1, hd, beta, hk => by
    cases beta with
    | nil => simp [canonKeys] at hk
    | cons pr rest =>
      simp only [List.map_cons, canonKeys, List.cons.injEq] at hk
      dsimp only [gUnwindCanon]
      unfold gMapStackPeb
      simp only [List.map_cons, List.cons_append, hk.1]
      exact gBlockBranch_reach_true (res := true) g
        (gBlockOp_reach_retrieve (pebMap (Fin.mk d hd)) g u pr.2 (gMapStackPeb pebMap rest ++ alpha))
        (gUnwindCanon_reach pebMap g u alpha d (Nat.le_of_succ_le hd) rest hk.2)

/-- Readiness precondition for simulating a single step of `M` from `(q, beta)`: every outgoing
`drop`, `retrieve`, or `jump` instruction from `q` is stack-enabled on `beta`. -/
def GStratOpsReady {numSyms k : Nat} (M : GNPWA numSyms k) {g : LabeledGraph numSyms}
    (q : Fin M.numStates) (beta : GPebStack g M.numPebbles) : Prop :=
  forall ins, Membership.mem M.instrs ins -> ins.src = q ->
    match ins.lbl with
    | .op (.drop _ x) => Not (Membership.mem (beta.map Prod.fst) x)
    | .op (.retrieve x) => Exists fun w => Exists fun rest => beta = Prod.mk x w :: rest
    | .op (.jump _ x) => Exists fun w => gStackLookup beta x = some w
    | _ => True

/-- Every canonical stack of depth `gStratDepth q` satisfies `GStratOpsReady (gStratify M) q beta`. -/
theorem gStratify_opsReady_of_canon {numSyms k : Nat} (M : GNPWA numSyms k)
    {g : LabeledGraph numSyms} (q : Fin (gStratify M).numStates)
    (beta : GPebStack g (gStratify M).numPebbles)
    (hkeys : beta.map Prod.fst = canonKeys M.numPebbles
      (gStratDepth M.numStates M.numPebbles q) (gStratDepth_le M.numStates M.numPebbles q)) :
    GStratOpsReady (gStratify M) q beta := by
  intro ins hm hsrc
  have hpr := gStratify_instr_props M ins hm
  cases hlbl : ins.lbl with
  | posTest _ | negTest _ => trivial
  | op o =>
    rw [hlbl] at hpr
    cases o with
    | stay | inmove _ _ | outmove _ _ => trivial
    | drop _ x =>
      intro hmem
      have hx : x.val = gStratDepth M.numStates M.numPebbles q := by
        rw [<- hsrc]; exact hpr.1.symm
      rw [hkeys] at hmem
      have hlt := (mem_canonKeys_iff M.numPebbles _ _ x).mp hmem
      omega
    | retrieve x =>
      have hdep : gStratDepth M.numStates M.numPebbles q = x.val + 1 := by
        rw [<- hsrc]; exact hpr.1
      cases beta with
      | nil =>
        have hlen := congrArg List.length hkeys
        rw [List.map_nil, List.length_nil] at hlen
        have hckL : (canonKeys M.numPebbles (gStratDepth M.numStates M.numPebbles q)
            (gStratDepth_le M.numStates M.numPebbles q)).length =
            gStratDepth M.numStates M.numPebbles q :=
          canonKeys_length M.numPebbles _ _
        have h0 : 0 = gStratDepth M.numStates M.numPebbles q := hlen.trans hckL
        omega
      | cons pr rest =>
        cases pr with | mk y w =>
        have hck : canonKeys M.numPebbles (gStratDepth M.numStates M.numPebbles q)
            (gStratDepth_le M.numStates M.numPebbles q) =
            x :: canonKeys M.numPebbles x.val (Nat.le_of_lt x.isLt) :=
          canonKeys_eq_of_eq M.numPebbles (gStratDepth_le M.numStates M.numPebbles q)
            (Nat.succ_le_of_lt x.isLt) hdep
        rw [hck, List.map_cons] at hkeys
        have hyx : y = x := (List.cons.inj hkeys).1
        subst hyx
        exact Exists.intro w (Exists.intro rest rfl)
    | jump i x =>
      have hlt := gStratify_jump_lt_depth M ins hm hlbl
      rw [hsrc] at hlt
      have hnd : (beta.map Prod.fst).Nodup := by
        rw [hkeys]; exact canonKeys_nodup M.numPebbles _ _
      cases gStack_mem_of_canonKeys _ _ beta hkeys x.val hlt with | intro w hw =>
        exact Exists.intro w ((gStackLookup_eq_some_iff_mem beta hnd x w).mpr hw)

/-- Compiled two-exit block for a single state `q` of a deterministic `GNPWA`: `dstT`/`dstF` record
the target state (`some q'`) or halting (`none`) for each exit. -/
structure GStepBlock (numSyms k Q P : Nat) where
  -- Deterministic two-exit block implementing one transition out of `q`.
  blk : GBlock numSyms k P
  -- Next state on `blk.exitT` (`none` means halted).
  dstT : Option (Fin Q)
  -- Next state on `blk.exitF` (`none` means halted).
  dstF : Option (Fin Q)

/-- Deduplicated list of instructions in `M` with source state `q`. -/
def gInstrsFrom {numSyms k : Nat} (M : GNPWA numSyms k) (q : Fin M.numStates) :
    List (GPebInstr numSyms k M.numStates M.numPebbles) :=
  (dedupList M.instrs).filter (fun ins => decide (ins.src = q))

/-- Exact membership characterization of `gInstrsFrom M q`. -/
theorem mem_gInstrsFrom_iff {numSyms k : Nat} (M : GNPWA numSyms k) (q : Fin M.numStates)
    (ins : GPebInstr numSyms k M.numStates M.numPebbles) :
    Membership.mem (gInstrsFrom M q) ins <-> Membership.mem M.instrs ins /\ ins.src = q := by
  unfold gInstrsFrom
  rw [List.mem_filter, mem_dedupList_iff]
  simp only [decide_eq_true_eq]

/-- `gInstrsFrom M q` is duplicate-free. -/
theorem gInstrsFrom_nodup {numSyms k : Nat} (M : GNPWA numSyms k) (q : Fin M.numStates) :
    (gInstrsFrom M q).Nodup :=
  List.Pairwise.filter _ (nodup_dedupList M.instrs)

/-- Under `M.IsDet`, `gInstrsFrom M q` has length at most `2`. -/
theorem gDet_gInstrsFrom_length_le_two {numSyms k : Nat} {M : GNPWA numSyms k} (hdet : M.IsDet)
    (q : Fin M.numStates) : (gInstrsFrom M q).length <= 2 := by
  have hnd := gInstrsFrom_nodup M q
  cases hL : gInstrsFrom M q with
  | nil => exact Nat.zero_le 2
  | cons i1 r1 =>
    cases r1 with
    | nil => exact Nat.le_succ 1
    | cons i2 r2 =>
      cases r2 with
      | nil => exact Nat.le_refl 2
      | cons i3 r3 =>
        rw [hL] at hnd
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
        have hm1 := (mem_gInstrsFrom_iff M q i1).mp (by rw [hL]; exact List.Mem.head _)
        have hm2 := (mem_gInstrsFrom_iff M q i2).mp
          (by rw [hL]; exact List.Mem.tail _ (List.Mem.head _))
        have hm3 := (mem_gInstrsFrom_iff M q i3).mp
          (by rw [hL]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        have hc12 := hdet i1 i2 hm1.1 hm2.1 (hm1.2.trans hm2.2.symm) hnd.1.1
        have hc13 := hdet i1 i3 hm1.1 hm3.1 (hm1.2.trans hm3.2.symm) hnd.1.2.1
        have hc23 := hdet i2 i3 hm2.1 hm3.1 (hm2.2.trans hm3.2.symm) hnd.2.1.1
        cases hl1 : i1.lbl <;> cases hl2 : i2.lbl <;> cases hl3 : i3.lbl <;>
          simp only [hl1, hl2, hl3, GPebLabel.IsComplement] at hc12 hc13 hc23

/-- Compile one state `q` of a deterministic `GNPWA` into a two-exit `GStepBlock`, mapping pebbles
through `pebMap`. -/
def gStratStepSpec {numSyms k P : Nat} (M : GNPWA numSyms k)
    (pebMap : Fin M.numPebbles -> Fin P) (q : Fin M.numStates) :
    GStepBlock numSyms k M.numStates P :=
  match gInstrsFrom M q with
  | [] => GStepBlock.mk (gBlockConst false) none none
  | [ins] =>
    match ins.lbl with
    | .op .stay => GStepBlock.mk (gBlockOp .stay) (some ins.dst) none
    | .op (.inmove j s) =>
      GStepBlock.mk (gBlockBranch (gBlockTest (.inedge j s)) (gBlockOp (.inmove j s))
        (gBlockConst false)) (some ins.dst) none
    | .op (.outmove j s) =>
      GStepBlock.mk (gBlockBranch (gBlockTest (.outedge j s)) (gBlockOp (.outmove j s))
        (gBlockConst false)) (some ins.dst) none
    | .op (.drop j x) => GStepBlock.mk (gBlockOp (.drop j (pebMap x))) (some ins.dst) none
    | .op (.retrieve x) => GStepBlock.mk (gBlockOp (.retrieve (pebMap x))) (some ins.dst) none
    | .op (.jump j x) => GStepBlock.mk (gBlockOp (.jump j (pebMap x))) (some ins.dst) none
    | .posTest tst => GStepBlock.mk (gBlockTest (gMapPebTest pebMap tst)) (some ins.dst) none
    | .negTest tst => GStepBlock.mk (gBlockNeg (gBlockTest (gMapPebTest pebMap tst)))
        (some ins.dst) none
  | [ins1, ins2] =>
    match ins1.lbl with
    | .posTest tst =>
      GStepBlock.mk (gBlockTest (gMapPebTest pebMap tst)) (some ins1.dst) (some ins2.dst)
    | .negTest tst =>
      GStepBlock.mk (gBlockTest (gMapPebTest pebMap tst)) (some ins2.dst) (some ins1.dst)
    | .op _ => GStepBlock.mk (gBlockConst false) none none
  | _ :: _ :: _ :: _ => GStepBlock.mk (gBlockConst false) none none

/-- `(gStratStepSpec M pebMap q).blk` is `DetWF base` whenever `pebMap` maps into `>= base`. -/
theorem gStratStepSpec_detWF {numSyms k P : Nat} (M : GNPWA numSyms k)
    {pebMap : Fin M.numPebbles -> Fin P} {base : Nat}
    (hge : forall x : Fin M.numPebbles, base <= (pebMap x).val) (q : Fin M.numStates) :
    (gStratStepSpec M pebMap q).blk.DetWF base := by
  unfold gStratStepSpec
  cases gInstrsFrom M q with
  | nil => exact gBlockConst_detWF false base
  | cons i1 r1 =>
    cases r1 with
    | nil =>
      dsimp only
      cases i1.lbl with
      | op o =>
        cases o with
        | stay => exact gBlockOp_detWF .stay base trivial
        | inmove j s =>
          exact gBlockBranch_detWF (gBlockTest_detWF _ base)
            (gBlockOp_detWF (.inmove j s) base trivial) (gBlockConst_detWF false base)
        | outmove j s =>
          exact gBlockBranch_detWF (gBlockTest_detWF _ base)
            (gBlockOp_detWF (.outmove j s) base trivial) (gBlockConst_detWF false base)
        | drop j x => exact gBlockOp_detWF (.drop j (pebMap x)) base (hge x)
        | retrieve x => exact gBlockOp_detWF (.retrieve (pebMap x)) base (hge x)
        | jump j x => exact gBlockOp_detWF (.jump j (pebMap x)) base trivial
      | posTest tst => exact gBlockTest_detWF _ base
      | negTest tst => exact gBlockNeg_detWF (gBlockTest_detWF _ base)
    | cons i2 r2 =>
      cases r2 with
      | nil =>
        dsimp only
        cases i1.lbl with
        | posTest _ | negTest _ => exact gBlockTest_detWF _ base
        | op _ => exact gBlockConst_detWF false base
      | cons _ _ => exact gBlockConst_detWF false base

/-- `(gStratStepSpec M pebMap q).blk` is `NoJumps` whenever `M.NoJumps`. -/
theorem gStratStepSpec_noJumps {numSyms k P : Nat} {M : GNPWA numSyms k} (hnj : M.NoJumps)
    (pebMap : Fin M.numPebbles -> Fin P) (q : Fin M.numStates) :
    (gStratStepSpec M pebMap q).blk.NoJumps := by
  unfold gStratStepSpec
  cases hL : gInstrsFrom M q with
  | nil => dsimp only; exact gBlockConst_noJumps false
  | cons i1 r1 =>
    cases r1 with
    | nil =>
      dsimp only
      have hm1 := ((mem_gInstrsFrom_iff M q i1).mp (by rw [hL]; exact List.Mem.head _)).1
      have hnj1 := hnj i1 hm1
      cases hlbl : i1.lbl with
      | op o =>
        rw [hlbl] at hnj1
        cases o with
        | stay => exact gBlockOp_noJumps (o := .stay) trivial
        | inmove j s =>
          exact gBlockBranch_noJumps (gBlockTest_noJumps _)
            (gBlockOp_noJumps (o := .inmove j s) trivial) (gBlockConst_noJumps false)
        | outmove j s =>
          exact gBlockBranch_noJumps (gBlockTest_noJumps _)
            (gBlockOp_noJumps (o := .outmove j s) trivial) (gBlockConst_noJumps false)
        | drop j x => exact gBlockOp_noJumps (o := .drop j (pebMap x)) trivial
        | retrieve x => exact gBlockOp_noJumps (o := .retrieve (pebMap x)) trivial
        | jump _ _ => exact False.elim hnj1
      | posTest _ => dsimp only; exact gBlockTest_noJumps _
      | negTest _ => dsimp only; exact gBlockNeg_noJumps (gBlockTest_noJumps _)
    | cons i2 r2 =>
      cases r2 with
      | nil =>
        dsimp only
        cases i1.lbl with
        | posTest _ | negTest _ => exact gBlockTest_noJumps _
        | op _ => exact gBlockConst_noJumps false
      | cons _ _ => dsimp only; exact gBlockConst_noJumps false

/-- Evaluation equivalence for `gMapPebTest pebMap` on `gMapStackPeb pebMap beta ++ alpha`. -/
theorem gEvalTest_mapStack_append {numSyms k P1 P2 : Nat} {base : Nat}
    {pebMap : Fin P1 -> Fin P2} (hinj : forall x y, pebMap x = pebMap y -> x = y)
    (hge : forall x : Fin P1, base <= (pebMap x).val) {g : LabeledGraph numSyms}
    {alpha : GPebStack g P2} (hbnd : GStackBounded base alpha)
    (u : Fin k -> Fin g.numNodes) (beta : GPebStack g P1) (tst : GPebTest numSyms k P1) :
    gEvalTest g u (gMapStackPeb pebMap beta ++ alpha) (gMapPebTest pebMap tst) <->
      gEvalTest g u beta tst := by
  cases tst with
  | lab _ _ | inedge _ _ | outedge _ _ => exact Iff.rfl
  | peb i x =>
    simp only [gMapPebTest, gEvalTest, List.mem_append, gMapStackPeb, List.mem_map]
    constructor
    . intro h
      cases h with
      | inl hm =>
        cases hm with | intro pr hpr =>
          have h1 := hinj _ _ (Prod.mk.inj hpr.2).1
          have h2 := (Prod.mk.inj hpr.2).2
          cases pr with | mk y w =>
            dsimp only at h1 h2
            subst h1; subst h2
            exact hpr.1
      | inr ha =>
        have hlt := hbnd (pebMap x) (u i) ha
        have hgx := hge x
        omega
    . intro hb
      exact Or.inl (Exists.intro (Prod.mk x (u i)) (And.intro hb rfl))

/-- Lookup equivalence for `pebMap` on `gMapStackPeb pebMap beta ++ alpha`. -/
theorem gStackLookup_mapStack_append {numSyms P1 P2 : Nat} {base : Nat}
    {pebMap : Fin P1 -> Fin P2} (hinj : forall x y, pebMap x = pebMap y -> x = y)
    (hge : forall x : Fin P1, base <= (pebMap x).val) {g : LabeledGraph numSyms}
    {alpha : GPebStack g P2} (hbnd : GStackBounded base alpha)
    (beta : GPebStack g P1) (x : Fin P1) :
    gStackLookup (gMapStackPeb pebMap beta ++ alpha) (pebMap x) = gStackLookup beta x := by
  induction beta with
  | nil =>
    simp only [gMapStackPeb, List.map_nil, List.nil_append, gStackLookup]
    cases h : gStackLookup alpha (pebMap x) with
    | none => rfl
    | some w =>
      have hlt := hbnd (pebMap x) w (gStackLookup_mem alpha (pebMap x) w h)
      have hgx := hge x
      omega
  | cons pr rest ih =>
    cases pr with | mk y w =>
    unfold gMapStackPeb
    simp only [List.map_cons, List.cons_append, gStackLookup]
    by_cases hyx : y = x
    . subst hyx; simp only [ite_true]
    . have hfyx : Not (pebMap y = pebMap x) := fun h => hyx (hinj y x h)
      simp only [hyx, hfyx, ite_false]
      exact ih

/-- Key-absence equivalence for `pebMap` on `gMapStackPeb pebMap beta ++ alpha`. -/
theorem not_mem_fst_mapStack_append {numSyms P1 P2 : Nat} {base : Nat}
    {pebMap : Fin P1 -> Fin P2} (hinj : forall x y, pebMap x = pebMap y -> x = y)
    (hge : forall x : Fin P1, base <= (pebMap x).val) {g : LabeledGraph numSyms}
    {alpha : GPebStack g P2} (hbnd : GStackBounded base alpha)
    {beta : GPebStack g P1} {x : Fin P1} (hnot : Not (Membership.mem (beta.map Prod.fst) x)) :
    Not (Membership.mem ((gMapStackPeb pebMap beta ++ alpha).map Prod.fst) (pebMap x)) := by
  intro hm
  rw [List.map_append] at hm
  cases List.mem_append.mp hm with
  | inl hb =>
    cases List.mem_map.mp hb with | intro pr hpr =>
      cases List.mem_map.mp hpr.1 with | intro q hq =>
        have hqx : q.1 = x := hinj _ _ (by rw [<- hq.2] at hpr; exact hpr.2)
        exact hnot (List.mem_map.mpr (Exists.intro q (And.intro hq.1 hqx)))
  | inr ha =>
    exact not_mem_fst_of_gStackBounded hbnd (hge x) ha

/-- Exact single-step and halting simulation of `gStratStepSpec` on `gMapStackPeb pebMap beta ++ alpha`. -/
theorem gStratStepSpec_reach {numSyms k P : Nat} {M : GNPWA numSyms k} (hdet : M.IsDet)
    {base : Nat} {pebMap : Fin M.numPebbles -> Fin P}
    (hinj : forall x y, pebMap x = pebMap y -> x = y)
    (hge : forall x : Fin M.numPebbles, base <= (pebMap x).val)
    (g : LabeledGraph numSyms) (q : Fin M.numStates) (u : Fin k -> Fin g.numNodes)
    (beta : GPebStack g M.numPebbles) (alpha : GPebStack g P)
    (hbnd : GStackBounded base alpha) (hready : GStratOpsReady M q beta) :
    let sb := gStratStepSpec M pebMap q
    (forall q' u' beta', GStep M g (GConfig.mk q u beta) (GConfig.mk q' u' beta') ->
      Exists fun b : Bool => (if b then sb.dstT else sb.dstF) = some q' /\
        GReach sb.blk.toGNPWA g
          (GConfig.mk sb.blk.entry u (gMapStackPeb pebMap beta ++ alpha))
          (GConfig.mk (if b then sb.blk.exitT else sb.blk.exitF) u'
            (gMapStackPeb pebMap beta' ++ alpha))) /\
    (GIsHalting M g (GConfig.mk q u beta) ->
      Exists fun b : Bool => (if b then sb.dstT else sb.dstF) = none /\
        GReach sb.blk.toGNPWA g
          (GConfig.mk sb.blk.entry u (gMapStackPeb pebMap beta ++ alpha))
          (GConfig.mk (if b then sb.blk.exitT else sb.blk.exitF) u
            (gMapStackPeb pebMap beta ++ alpha))) := by
  have hlen := gDet_gInstrsFrom_length_le_two hdet q
  have hnd := gInstrsFrom_nodup M q
  dsimp only [gStratStepSpec]
  cases hL : gInstrsFrom M q with
  | nil =>
    dsimp only
    constructor
    . intro q' u' beta' hst
      cases hst with | intro ins hi =>
        have hm := (mem_gInstrsFrom_iff M q ins).mpr (And.intro hi.1 hi.2.1.symm)
        rw [hL] at hm
        cases hm
    . intro _
      exact Exists.intro false (And.intro rfl (RTC.refl _))
  | cons i1 r1 =>
    cases r1 with
    | nil =>
      dsimp only
      have hm1 := (mem_gInstrsFrom_iff M q i1).mp (by rw [hL]; exact List.Mem.head _)
      have huniq : forall ins, Membership.mem M.instrs ins -> ins.src = q -> ins = i1 :=
        fun ins h1 h2 => by
          have hm := (mem_gInstrsFrom_iff M q ins).mpr (And.intro h1 h2)
          rw [hL] at hm
          exact List.mem_singleton.mp hm
      have hr1 := hready i1 hm1.1 hm1.2
      cases hlbl : i1.lbl with
      | op o =>
        rw [hlbl] at hr1
        cases o with
        | stay =>
          dsimp only
          constructor
          . intro q' u' beta' hst
            cases hst with | intro ins hi =>
              have hie := huniq ins hi.1 hi.2.1.symm
              rw [hie] at hi
              have hdst : q' = i1.dst := hi.2.2.1
              have hb := hi.2.2.2
              rw [hlbl] at hb
              dsimp only at hb
              subst hdst
              rw [hb.1, hb.2]
              exact Exists.intro true (And.intro rfl (gBlockOp_reach_stay g u _))
          . intro hh
            exact False.elim (hh (GConfig.mk i1.dst u beta)
              (Exists.intro i1 (And.intro hm1.1 (And.intro hm1.2.symm
                (And.intro rfl (by rw [hlbl]; exact And.intro rfl rfl))))))
        | inmove j s =>
          dsimp only
          constructor
          . intro q' u' beta' hst
            cases hst with | intro ins hi =>
              have hie := huniq ins hi.1 hi.2.1.symm
              rw [hie] at hi
              have hdst : q' = i1.dst := hi.2.2.1
              have hb := hi.2.2.2
              rw [hlbl] at hb
              dsimp only at hb
              subst hdst
              have huEq : u' = gUpdateHead u j (u' j) := funext fun h => by
                unfold gUpdateHead
                by_cases hhj : h = j
                . subst hhj; simp only [ite_true]
                . simp only [hhj, ite_false]; exact hb.2.1 h hhj
              rw [huEq, hb.2.2]
              refine Exists.intro true (And.intro rfl
                (gBlockBranch_reach_true (res := true) g
                  (gBlockTest_reach_true (.inedge j s) g u _ (by dsimp [gEvalTest]; rw [hb.1]; rfl))
                  (gBlockOp_reach_inmove j s g u _ hb.1)))
          . intro hh
            have hnone : g.inEdge s (u j) = none := by
              cases he : g.inEdge s (u j) with
              | none => rfl
              | some w =>
                exact False.elim (hh (GConfig.mk i1.dst (gUpdateHead u j w) beta)
                  (Exists.intro i1 (And.intro hm1.1 (And.intro hm1.2.symm (And.intro rfl
                    (by
                      rw [hlbl]
                      exact And.intro (by dsimp only; rw [gUpdateHead_self]; exact he)
                        (And.intro (fun h hne => gUpdateHead_other u hne w) rfl)))))))
            exact Exists.intro false (And.intro rfl
              (gBlockBranch_reach_false (res := false) g
                (gBlockTest_reach_false (.inedge j s) g u _ (by dsimp [gEvalTest]; rw [hnone]; intro hc; cases hc))
                (RTC.refl _)))
        | outmove j s =>
          dsimp only
          constructor
          . intro q' u' beta' hst
            cases hst with | intro ins hi =>
              have hie := huniq ins hi.1 hi.2.1.symm
              rw [hie] at hi
              have hdst : q' = i1.dst := hi.2.2.1
              have hb := hi.2.2.2
              rw [hlbl] at hb
              dsimp only at hb
              subst hdst
              have huEq : u' = gUpdateHead u j (u' j) := funext fun h => by
                unfold gUpdateHead
                by_cases hhj : h = j
                . subst hhj; simp only [ite_true]
                . simp only [hhj, ite_false]; exact hb.2.1 h hhj
              rw [huEq, hb.2.2]
              refine Exists.intro true (And.intro rfl
                (gBlockBranch_reach_true (res := true) g
                  (gBlockTest_reach_true (.outedge j s) g u _ (by dsimp [gEvalTest]; rw [hb.1]; rfl))
                  (gBlockOp_reach_outmove j s g u _ hb.1)))
          . intro hh
            have hnone : g.outEdge s (u j) = none := by
              cases he : g.outEdge s (u j) with
              | none => rfl
              | some w =>
                exact False.elim (hh (GConfig.mk i1.dst (gUpdateHead u j w) beta)
                  (Exists.intro i1 (And.intro hm1.1 (And.intro hm1.2.symm (And.intro rfl
                    (by
                      rw [hlbl]
                      exact And.intro (by dsimp only; rw [gUpdateHead_self]; exact he)
                        (And.intro (fun h hne => gUpdateHead_other u hne w) rfl)))))))
            exact Exists.intro false (And.intro rfl
              (gBlockBranch_reach_false (res := false) g
                (gBlockTest_reach_false (.outedge j s) g u _ (by dsimp [gEvalTest]; rw [hnone]; intro hc; cases hc))
                (RTC.refl _)))
        | drop j x =>
          dsimp only
          constructor
          . intro q' u' beta' hst
            cases hst with | intro ins hi =>
              have hie := huniq ins hi.1 hi.2.1.symm
              rw [hie] at hi
              have hdst : q' = i1.dst := hi.2.2.1
              have hb := hi.2.2.2
              rw [hlbl] at hb
              dsimp only at hb
              subst hdst
              rw [hb.2.1, hb.2.2]
              exact Exists.intro true (And.intro rfl
                (gBlockOp_reach_drop j (pebMap x) g u _
                  (not_mem_fst_mapStack_append hinj hge hbnd hr1)))
          . intro hh
            exact False.elim (hh (GConfig.mk i1.dst u (Prod.mk x (u j) :: beta))
              (Exists.intro i1 (And.intro hm1.1 (And.intro hm1.2.symm
                (And.intro rfl (by rw [hlbl]; exact And.intro hr1 (And.intro rfl rfl)))))))
        | retrieve x =>
          dsimp only
          cases hr1 with | intro w hw => cases hw with | intro rest hrest =>
          constructor
          . intro q' u' beta' hst
            cases hst with | intro ins hi =>
              have hie := huniq ins hi.1 hi.2.1.symm
              rw [hie] at hi
              have hdst : q' = i1.dst := hi.2.2.1
              have hb := hi.2.2.2
              rw [hlbl] at hb
              dsimp only at hb
              subst hdst
              cases hb.2 with | intro w0 hw0 =>
                have hrestEq : beta' = rest := (List.cons.inj (hw0.symm.trans hrest)).2
                subst beta'
                rw [hb.1, hrest]
                exact Exists.intro true (And.intro rfl
                  (gBlockOp_reach_retrieve (pebMap x) g u w (gMapStackPeb pebMap rest ++ alpha)))
          . intro hh
            exact False.elim (hh (GConfig.mk i1.dst u rest)
              (Exists.intro i1 (And.intro hm1.1 (And.intro hm1.2.symm
                (And.intro rfl (by rw [hlbl]; exact And.intro rfl (Exists.intro w hrest)))))))
        | jump j x =>
          dsimp only
          cases hr1 with | intro w hw =>
          constructor
          . intro q' u' beta' hst
            cases hst with | intro ins hi =>
              have hie := huniq ins hi.1 hi.2.1.symm
              rw [hie] at hi
              have hdst : q' = i1.dst := hi.2.2.1
              have hb := hi.2.2.2
              rw [hlbl] at hb
              dsimp only at hb
              subst hdst
              have huEq : u' = gUpdateHead u j (u' j) := funext fun h => by
                unfold gUpdateHead
                by_cases hhj : h = j
                . subst hhj; simp only [ite_true]
                . simp only [hhj, ite_false]; exact hb.2.1 h hhj
              rw [huEq, hb.2.2]
              have hlk : gStackLookup (gMapStackPeb pebMap beta ++ alpha) (pebMap x) = some (u' j) := by
                rw [gStackLookup_mapStack_append hinj hge hbnd beta x]
                exact hb.1
              exact Exists.intro true (And.intro rfl
                (gBlockOp_reach_jump j (pebMap x) g u _ hlk))
          . intro hh
            exact False.elim (hh (GConfig.mk i1.dst (gUpdateHead u j w) beta)
              (Exists.intro i1 (And.intro hm1.1 (And.intro hm1.2.symm (And.intro rfl
                (by
                  rw [hlbl]
                  exact And.intro (by dsimp only; rw [gUpdateHead_self]; exact hw)
                    (And.intro (fun h hne => gUpdateHead_other u hne w) rfl)))))))
      | posTest tst =>
        dsimp only
        constructor
        . intro q' u' beta' hst
          cases hst with | intro ins hi =>
            have hie := huniq ins hi.1 hi.2.1.symm
            rw [hie] at hi
            have hdst : q' = i1.dst := hi.2.2.1
            have hb := hi.2.2.2
            rw [hlbl] at hb; dsimp only at hb
            subst hdst; rw [hb.2.1, hb.2.2]
            exact Exists.intro true (And.intro rfl
              (gBlockTest_reach_true (gMapPebTest pebMap tst) g u _
                ((gEvalTest_mapStack_append hinj hge hbnd u beta tst).mpr hb.1)))
        . intro hh
          have hnt : Not (gEvalTest g u beta tst) := fun ht =>
            hh (GConfig.mk i1.dst u beta)
              (Exists.intro i1 (And.intro hm1.1 (And.intro hm1.2.symm
                (And.intro rfl (by rw [hlbl]; exact And.intro ht (And.intro rfl rfl))))))
          exact Exists.intro false (And.intro rfl
            (gBlockTest_reach_false (gMapPebTest pebMap tst) g u _
              (fun h => hnt ((gEvalTest_mapStack_append hinj hge hbnd u beta tst).mp h))))
      | negTest tst =>
        dsimp only
        constructor
        . intro q' u' beta' hst
          cases hst with | intro ins hi =>
            have hie := huniq ins hi.1 hi.2.1.symm
            rw [hie] at hi
            have hdst : q' = i1.dst := hi.2.2.1
            have hb := hi.2.2.2
            rw [hlbl] at hb; dsimp only at hb
            subst hdst; rw [hb.2.1, hb.2.2]
            exact Exists.intro true (And.intro rfl
              (gBlockNeg_reach g (gBlockTest_reach_false (gMapPebTest pebMap tst) g u _
                (fun h => hb.1 ((gEvalTest_mapStack_append hinj hge hbnd u beta tst).mp h)))))
        . intro hh
          have ht : gEvalTest g u beta tst := Classical.byContradiction fun hnt =>
            hh (GConfig.mk i1.dst u beta)
              (Exists.intro i1 (And.intro hm1.1 (And.intro hm1.2.symm
                (And.intro rfl (by rw [hlbl]; exact And.intro hnt (And.intro rfl rfl))))))
          exact Exists.intro false (And.intro rfl
            (gBlockNeg_reach g (gBlockTest_reach_true (gMapPebTest pebMap tst) g u _
              ((gEvalTest_mapStack_append hinj hge hbnd u beta tst).mpr ht))))
    | cons i2 r2 =>
      cases r2 with
      | cons _ _ => rw [hL] at hlen; simp at hlen
      | nil =>
        dsimp only
        rw [hL] at hnd
        simp only [List.nodup_cons, List.mem_singleton] at hnd
        have hm1 := (mem_gInstrsFrom_iff M q i1).mp (by rw [hL]; exact List.Mem.head _)
        have hm2 := (mem_gInstrsFrom_iff M q i2).mp
          (by rw [hL]; exact List.Mem.tail _ (List.Mem.head _))
        have hcomp := hdet i1 i2 hm1.1 hm2.1 (hm1.2.trans hm2.2.symm) hnd.1
        have hmem2 : forall ins, Membership.mem M.instrs ins -> ins.src = q ->
            ins = i1 \/ ins = i2 := fun ins h1 h2 => by
          have hm := (mem_gInstrsFrom_iff M q ins).mpr (And.intro h1 h2)
          rw [hL] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          exact hm
        cases hl1 : i1.lbl with
        | op _ =>
          rw [hl1] at hcomp
          cases i2.lbl <;> exact False.elim hcomp
        | posTest tst =>
          rw [hl1] at hcomp
          dsimp only
          cases hl2 : i2.lbl with
          | op _ | posTest _ => rw [hl2] at hcomp; exact False.elim hcomp
          | negTest tst2 =>
            rw [hl2] at hcomp
            subst hcomp
            constructor
            . intro q' u' beta' hst
              cases hst with | intro ins hi =>
                cases hmem2 ins hi.1 hi.2.1.symm with
                | inl he =>
                  rw [he] at hi
                  have hdst : q' = i1.dst := hi.2.2.1
                  have hb := hi.2.2.2
                  rw [hl1] at hb; dsimp only at hb
                  subst hdst; rw [hb.2.1, hb.2.2]
                  exact Exists.intro true (And.intro rfl
                    (gBlockTest_reach_true (gMapPebTest pebMap tst) g u _
                      ((gEvalTest_mapStack_append hinj hge hbnd u beta tst).mpr hb.1)))
                | inr he =>
                  rw [he] at hi
                  have hdst : q' = i2.dst := hi.2.2.1
                  have hb := hi.2.2.2
                  rw [hl2] at hb; dsimp only at hb
                  subst hdst; rw [hb.2.1, hb.2.2]
                  exact Exists.intro false (And.intro rfl
                    (gBlockTest_reach_false (gMapPebTest pebMap tst) g u _
                      (fun h => hb.1 ((gEvalTest_mapStack_append hinj hge hbnd u beta tst).mp h))))
            . intro hh
              cases Classical.em (gEvalTest g u beta tst) with
              | inl ht =>
                exact False.elim (hh (GConfig.mk i1.dst u beta)
                  (Exists.intro i1 (And.intro hm1.1 (And.intro hm1.2.symm
                    (And.intro rfl (by rw [hl1]; exact And.intro ht (And.intro rfl rfl)))))))
              | inr hnt =>
                exact False.elim (hh (GConfig.mk i2.dst u beta)
                  (Exists.intro i2 (And.intro hm2.1 (And.intro hm2.2.symm
                    (And.intro rfl (by rw [hl2]; exact And.intro hnt (And.intro rfl rfl)))))))
        | negTest tst =>
          rw [hl1] at hcomp
          dsimp only
          cases hl2 : i2.lbl with
          | op _ | negTest _ => rw [hl2] at hcomp; exact False.elim hcomp
          | posTest tst2 =>
            rw [hl2] at hcomp
            subst hcomp
            constructor
            . intro q' u' beta' hst
              cases hst with | intro ins hi =>
                cases hmem2 ins hi.1 hi.2.1.symm with
                | inl he =>
                  rw [he] at hi
                  have hdst : q' = i1.dst := hi.2.2.1
                  have hb := hi.2.2.2
                  rw [hl1] at hb; dsimp only at hb
                  subst hdst; rw [hb.2.1, hb.2.2]
                  exact Exists.intro false (And.intro rfl
                    (gBlockTest_reach_false (gMapPebTest pebMap tst) g u _
                      (fun h => hb.1 ((gEvalTest_mapStack_append hinj hge hbnd u beta tst).mp h))))
                | inr he =>
                  rw [he] at hi
                  have hdst : q' = i2.dst := hi.2.2.1
                  have hb := hi.2.2.2
                  rw [hl2] at hb; dsimp only at hb
                  subst hdst; rw [hb.2.1, hb.2.2]
                  exact Exists.intro true (And.intro rfl
                    (gBlockTest_reach_true (gMapPebTest pebMap tst) g u _
                      ((gEvalTest_mapStack_append hinj hge hbnd u beta tst).mpr hb.1)))
            . intro hh
              cases Classical.em (gEvalTest g u beta tst) with
              | inl ht =>
                exact False.elim (hh (GConfig.mk i2.dst u beta)
                  (Exists.intro i2 (And.intro hm2.1 (And.intro hm2.2.symm
                    (And.intro rfl (by rw [hl2]; exact And.intro ht (And.intro rfl rfl)))))))
              | inr hnt =>
                exact False.elim (hh (GConfig.mk i1.dst u beta)
                  (Exists.intro i1 (And.intro hm1.1 (And.intro hm1.2.symm
                    (And.intro rfl (by rw [hl1]; exact And.intro hnt (And.intro rfl rfl)))))))

/-! ### Universal `4 * Q`-Slot Guide Runner (`gRunGuide`) -/

/-- Slot `0 * Q + q` in `gRunGuide`: `Bcheck q`. -/
def gRunSlotCheck {Q : Nat} (q : Fin Q) : Fin (4 * Q) :=
  Fin.mk q.val (by have := q.isLt; omega)

/-- Slot `1 * Q + q` in `gRunGuide`: `(gStratStepSpec M pebMap q).blk`. -/
def gRunSlotStep {Q : Nat} (q : Fin Q) : Fin (4 * Q) :=
  Fin.mk (Q + q.val) (by have := q.isLt; omega)

/-- Slot `2 * Q + q` in `gRunGuide`: `onHit q`. -/
def gRunSlotHit {Q : Nat} (q : Fin Q) : Fin (4 * Q) :=
  Fin.mk (2 * Q + q.val) (by have := q.isLt; omega)

/-- Slot `3 * Q + q` in `gRunGuide`: `onHalt q`. -/
def gRunSlotHalt {Q : Nat} (q : Fin Q) : Fin (4 * Q) :=
  Fin.mk (3 * Q + q.val) (by have := q.isLt; omega)

/-- Sub-block array of `gRunGuide` across the `4 * M.numStates` slots. -/
def gRunGuideBlocks {numSyms k P : Nat} (M : GNPWA numSyms k)
    (pebMap : Fin M.numPebbles -> Fin P)
    (Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P)
    (r : Fin (4 * M.numStates)) : GBlock numSyms k P :=
  let Q := M.numStates
  if h1 : r.val < Q then Bcheck (Fin.mk r.val h1)
  else if h2 : r.val < 2 * Q then (gStratStepSpec M pebMap (Fin.mk (r.val - Q) (by omega))).blk
  else if h3 : r.val < 3 * Q then onHit (Fin.mk (r.val - 2 * Q) (by omega))
  else onHalt (Fin.mk (r.val - 3 * Q) (by omega))

/-- Per-state outgoing wires of `gRunGuide` for a state `q : Fin M.numStates`. -/
def gRunGuideStateWires {numSyms k P : Nat} (M : GNPWA numSyms k)
    (pebMap : Fin M.numPebbles -> Fin P) (q : Fin M.numStates) :
    List (Prod (WireSrc (4 * M.numStates)) (WireDst (4 * M.numStates))) :=
  let sb := gStratStepSpec M pebMap q
  let dstOf : Option (Fin M.numStates) -> WireDst (4 * M.numStates) := fun o =>
    match o with
    | some q' => .subEntry (gRunSlotCheck q')
    | none => .subEntry (gRunSlotHalt q)
  [Prod.mk (.subExit (gRunSlotCheck q) true) (.subEntry (gRunSlotHit q)),
   Prod.mk (.subExit (gRunSlotCheck q) false) (.subEntry (gRunSlotStep q)),
   Prod.mk (.subExit (gRunSlotStep q) true) (dstOf sb.dstT),
   Prod.mk (.subExit (gRunSlotStep q) false) (dstOf sb.dstF),
   Prod.mk (.subExit (gRunSlotHit q) true) (.outExit true),
   Prod.mk (.subExit (gRunSlotHit q) false) (.outExit false),
   Prod.mk (.subExit (gRunSlotHalt q) true) (.outExit true),
   Prod.mk (.subExit (gRunSlotHalt q) false) (.outExit false)]

/-- Full wire table of `gRunGuide`. -/
def gRunGuideWires {numSyms k P : Nat} (M : GNPWA numSyms k)
    (pebMap : Fin M.numPebbles -> Fin P) (startInStep : Bool) (qStart : Fin M.numStates) :
    List (Prod (WireSrc (4 * M.numStates)) (WireDst (4 * M.numStates))) :=
  Prod.mk .entryNode
    (.subEntry (if startInStep then gRunSlotStep qStart else gRunSlotCheck qStart)) ::
  (List.finRange M.numStates).flatMap (gRunGuideStateWires M pebMap)

/-- Universal guide simulation combinator over `gWireBlocks (4 * M.numStates)`.
Starts at `Bcheck qStart` (`startInStep = false`) or `(gStratStepSpec qStart).blk`
(`startInStep = true`), looping check -> step until `Bcheck q` exits `T` (calling `onHit q`)
or `M` halts at `q` (calling `onHalt q`). -/
def gRunGuide {numSyms k P : Nat} (M : GNPWA numSyms k)
    (pebMap : Fin M.numPebbles -> Fin P) (startInStep : Bool) (qStart : Fin M.numStates)
    (Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P) : GBlock numSyms k P :=
  gWireBlocks (4 * M.numStates) (gRunGuideBlocks M pebMap Bcheck onHit onHalt)
    (gRunGuideWires M pebMap startInStep qStart)

/-- Wire sources of `gRunGuideWires` are duplicate-free. -/
theorem gRunGuideWires_nodup {numSyms k P : Nat} (M : GNPWA numSyms k)
    (pebMap : Fin M.numPebbles -> Fin P) (startInStep : Bool) (qStart : Fin M.numStates) :
    ((gRunGuideWires M pebMap startInStep qStart).map Prod.fst).Nodup := by
  let Q := M.numStates
  let keyOf : WireSrc (4 * Q) -> Nat := fun s =>
    match s with
    | .entryNode => 8 * Q
    | .subExit r b => r.val * 2 + cond b 1 0
  have hmodQ : forall (q : Fin Q) (e : Prod (WireSrc (4 * Q)) (WireDst (4 * Q))),
      Membership.mem (gRunGuideStateWires M pebMap q) e ->
      Exists fun r : Fin (4 * Q) => Exists fun b : Bool =>
        e.1 = .subExit r b /\ r.val % Q = q.val := by
    intro q e hm
    have hq := q.isLt
    unfold gRunGuideStateWires at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h
    . exact Exists.intro (gRunSlotCheck q) (Exists.intro true (And.intro (by rw [h]) (Nat.mod_eq_of_lt hq)))
    . exact Exists.intro (gRunSlotCheck q) (Exists.intro false (And.intro (by rw [h]) (Nat.mod_eq_of_lt hq)))
    . refine Exists.intro (gRunSlotStep q) (Exists.intro true (And.intro (by rw [h]) ?_))
      dsimp only [gRunSlotStep]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt hq]
    . refine Exists.intro (gRunSlotStep q) (Exists.intro false (And.intro (by rw [h]) ?_))
      dsimp only [gRunSlotStep]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt hq]
    . refine Exists.intro (gRunSlotHit q) (Exists.intro true (And.intro (by rw [h]) ?_))
      dsimp only [gRunSlotHit]
      rw [show 2 * Q + q.val = q.val + 2 * Q by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
    . refine Exists.intro (gRunSlotHit q) (Exists.intro false (And.intro (by rw [h]) ?_))
      dsimp only [gRunSlotHit]
      rw [show 2 * Q + q.val = q.val + 2 * Q by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
    . refine Exists.intro (gRunSlotHalt q) (Exists.intro true (And.intro (by rw [h]) ?_))
      dsimp only [gRunSlotHalt]
      rw [show 3 * Q + q.val = q.val + 3 * Q by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
    . refine Exists.intro (gRunSlotHalt q) (Exists.intro false (And.intro (by rw [h]) ?_))
      dsimp only [gRunSlotHalt]
      rw [show 3 * Q + q.val = q.val + 3 * Q by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have hloc : forall q : Fin Q, ((gRunGuideStateWires M pebMap q).map Prod.fst).Nodup := by
    intro q
    have hq := q.isLt
    unfold gRunGuideStateWires
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, or_false, not_or, not_false_eq_true, and_true]
    repeat (any_goals apply And.intro)
    all_goals
      intro h
      have hk := congrArg keyOf h
      dsimp only [keyOf, gRunSlotCheck, gRunSlotStep, gRunSlotHit, gRunSlotHalt, cond] at hk
      omega
  have hflat : forall (qs : List (Fin Q)), qs.Nodup ->
      ((qs.flatMap (gRunGuideStateWires M pebMap)).map Prod.fst).Nodup := by
    intro qs
    induction qs with
    | nil => intro _; exact List.nodup_nil
    | cons q tl ih =>
      intro hnd
      simp only [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.map_append]
      refine List.nodup_append.mpr
        (And.intro (hloc q) (And.intro (ih hnd.2) (fun s1 hs1 s2 hs2 hEq => ?_)))
      cases List.mem_map.mp hs1 with | intro e1 he1 =>
      cases List.mem_map.mp hs2 with | intro e2 he2 =>
      cases List.mem_flatMap.mp he2.1 with | intro q2 hq2 =>
      cases hmodQ q e1 he1.1 with | intro r1 hr1 => cases hr1 with | intro b1 hb1 =>
      cases hmodQ q2 e2 hq2.2 with | intro r2 hr2 => cases hr2 with | intro b2 hb2 =>
        have hsr : WireSrc.subExit r1 b1 = WireSrc.subExit r2 b2 :=
          hb1.1.symm.trans (he1.2.trans (hEq.trans (he2.2.symm.trans hb2.1)))
        have hrEq : r1 = r2 := by cases hsr; rfl
        have hqEq : q = q2 := Fin.ext (hb1.2.symm.trans (by rw [hrEq]; exact hb2.2))
        subst hqEq
        exact hnd.1 hq2.1
  unfold gRunGuideWires
  rw [List.map_cons, List.nodup_cons]
  refine And.intro (fun hm => ?_) (hflat (List.finRange M.numStates) (List.nodup_finRange _))
  cases List.mem_map.mp hm with | intro e he =>
  cases List.mem_flatMap.mp he.1 with | intro q hq =>
  cases hmodQ q e hq.2 with | intro r hr => cases hr with | intro b hb =>
    have hcontra : WireSrc.entryNode = WireSrc.subExit r b := he.2.symm.trans hb.1
    cases hcontra

/-- `gRunGuide` is `DetWF base`. -/
theorem gRunGuide_detWF {numSyms k P : Nat} (M : GNPWA numSyms k)
    {pebMap : Fin M.numPebbles -> Fin P} {base : Nat}
    (hge : forall x : Fin M.numPebbles, base <= (pebMap x).val)
    (startInStep : Bool) (qStart : Fin M.numStates)
    {Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P}
    (hchk : forall q, (Bcheck q).DetWF base)
    (hhit : forall q, (onHit q).DetWF base)
    (hhalt : forall q, (onHalt q).DetWF base) :
    (gRunGuide M pebMap startInStep qStart Bcheck onHit onHalt).DetWF base := by
  refine gWireBlocks_detWF (fun r => ?_) (gRunGuideWires_nodup M pebMap startInStep qStart)
  unfold gRunGuideBlocks
  dsimp only
  by_cases h1 : r.val < M.numStates
  . simp only [h1, dite_true]; exact hchk _
  . by_cases h2 : r.val < 2 * M.numStates
    . simp only [h1, h2, dite_false, dite_true]; exact gStratStepSpec_detWF M hge _
    . by_cases h3 : r.val < 3 * M.numStates
      . simp only [h1, h2, h3, dite_false, dite_true]; exact hhit _
      . simp only [h1, h2, h3, dite_false]; exact hhalt _

/-- `gRunGuide` preserves `NoJumps`. -/
theorem gRunGuide_noJumps {numSyms k P : Nat} {M : GNPWA numSyms k} (hnj : M.NoJumps)
    (pebMap : Fin M.numPebbles -> Fin P) (startInStep : Bool) (qStart : Fin M.numStates)
    {Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P}
    (hchk : forall q, (Bcheck q).NoJumps)
    (hhit : forall q, (onHit q).NoJumps)
    (hhalt : forall q, (onHalt q).NoJumps) :
    (gRunGuide M pebMap startInStep qStart Bcheck onHit onHalt).NoJumps := by
  refine gWireBlocks_noJumps (fun r => ?_)
  unfold gRunGuideBlocks
  dsimp only
  by_cases h1 : r.val < M.numStates
  . simp only [h1, dite_true]; exact hchk _
  . by_cases h2 : r.val < 2 * M.numStates
    . simp only [h1, h2, dite_false, dite_true]; exact gStratStepSpec_noJumps hnj pebMap _
    . by_cases h3 : r.val < 3 * M.numStates
      . simp only [h1, h2, h3, dite_false, dite_true]; exact hhit _
      . simp only [h1, h2, h3, dite_false]; exact hhalt _

/-- Helper: lift a `GReach` run inside slot `r` when `Bs r = B` definitionally/propositionally. -/
theorem gWireBlocks_embed_eq {numSyms k P m : Nat} (Bs : Fin m -> GBlock numSyms k P)
    (wires : List (Prod (WireSrc m) (WireDst m))) (r : Fin m) (B : GBlock numSyms k P)
    (heq : Bs r = B) (g : LabeledGraph numSyms)
    {u1 u2 : Fin k -> Fin g.numNodes} {a1 a2 : GPebStack g P} {res : Bool}
    (hr : GReach B.toGNPWA g (GConfig.mk B.entry u1 a1)
      (GConfig.mk (if res then B.exitT else B.exitF) u2 a2)) :
    GReach (gWireBlocks m Bs wires).toGNPWA g
      (GConfig.mk (gWireDstState Bs (.subEntry r)) u1 a1)
      (GConfig.mk (gWireSrcState Bs (.subExit r res)) u2 a2) := by
  subst heq
  cases res with
  | true => exact gWireBlocks_embed Bs wires r g hr
  | false => exact gWireBlocks_embed Bs wires r g hr

/-- Sub-block reduction for `gRunSlotCheck`. -/
theorem gRunGuideBlocks_check {numSyms k P : Nat} (M : GNPWA numSyms k)
    (pebMap : Fin M.numPebbles -> Fin P)
    (Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P) (q : Fin M.numStates) :
    gRunGuideBlocks M pebMap Bcheck onHit onHalt (gRunSlotCheck q) = Bcheck q := by
  unfold gRunGuideBlocks gRunSlotCheck
  simp only [q.isLt, dite_true]

/-- Sub-block reduction for `gRunSlotStep`. -/
theorem gRunGuideBlocks_step {numSyms k P : Nat} (M : GNPWA numSyms k)
    (pebMap : Fin M.numPebbles -> Fin P)
    (Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P) (q : Fin M.numStates) :
    gRunGuideBlocks M pebMap Bcheck onHit onHalt (gRunSlotStep q) =
      (gStratStepSpec M pebMap q).blk := by
  unfold gRunGuideBlocks gRunSlotStep
  have h1 : Not (M.numStates + q.val < M.numStates) := by omega
  have h2 : M.numStates + q.val < 2 * M.numStates := by have := q.isLt; omega
  dsimp only
  simp only [h1, h2, dite_false, dite_true]
  have hq : Fin.mk (M.numStates + q.val - M.numStates) (by omega) = q := by
    apply Fin.ext; dsimp only; omega
  rw [hq]

/-- Sub-block reduction for `gRunSlotHit`. -/
theorem gRunGuideBlocks_hit {numSyms k P : Nat} (M : GNPWA numSyms k)
    (pebMap : Fin M.numPebbles -> Fin P)
    (Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P) (q : Fin M.numStates) :
    gRunGuideBlocks M pebMap Bcheck onHit onHalt (gRunSlotHit q) = onHit q := by
  unfold gRunGuideBlocks gRunSlotHit
  have h1 : Not (2 * M.numStates + q.val < M.numStates) := by omega
  have h2 : Not (2 * M.numStates + q.val < 2 * M.numStates) := by omega
  have h3 : 2 * M.numStates + q.val < 3 * M.numStates := by have := q.isLt; omega
  dsimp only
  simp only [h1, h2, h3, dite_false, dite_true]
  have hq : Fin.mk (2 * M.numStates + q.val - 2 * M.numStates) (by omega) = q := by
    apply Fin.ext; dsimp only; omega
  rw [hq]

/-- Sub-block reduction for `gRunSlotHalt`. -/
theorem gRunGuideBlocks_halt {numSyms k P : Nat} (M : GNPWA numSyms k)
    (pebMap : Fin M.numPebbles -> Fin P)
    (Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P) (q : Fin M.numStates) :
    gRunGuideBlocks M pebMap Bcheck onHit onHalt (gRunSlotHalt q) = onHalt q := by
  unfold gRunGuideBlocks gRunSlotHalt
  have h1 : Not (3 * M.numStates + q.val < M.numStates) := by omega
  have h2 : Not (3 * M.numStates + q.val < 2 * M.numStates) := by omega
  have h3 : Not (3 * M.numStates + q.val < 3 * M.numStates) := by omega
  dsimp only
  simp only [h1, h2, h3, dite_false]
  have hq : Fin.mk (3 * M.numStates + q.val - 3 * M.numStates) (by omega) = q := by
    apply Fin.ext; dsimp only; omega
  rw [hq]

/-- Membership of any wire from `gRunGuideStateWires M pebMap q` in `gRunGuideWires`. -/
theorem mem_gRunGuideWires_of_state {numSyms k P : Nat} (M : GNPWA numSyms k)
    (pebMap : Fin M.numPebbles -> Fin P) (startInStep : Bool) (qStart q : Fin M.numStates)
    (e : Prod (WireSrc (4 * M.numStates)) (WireDst (4 * M.numStates)))
    (hm : Membership.mem (gRunGuideStateWires M pebMap q) e) :
    Membership.mem (gRunGuideWires M pebMap startInStep qStart) e :=
  List.Mem.tail _ (List.mem_flatMap.mpr (Exists.intro q (And.intro (List.mem_finRange q) hm)))

/-- Single-step helper inside `gRunGuide`: execute `gRunSlotStep c1.state` and wire to `gRunSlotCheck c2.state`. -/
theorem gRunGuide_step_advance {numSyms k P : Nat} {M : GNPWA numSyms k} (hdet : M.IsDet)
    {base : Nat} {pebMap : Fin M.numPebbles -> Fin P}
    (hinj : forall x y, pebMap x = pebMap y -> x = y)
    (hge : forall x : Fin M.numPebbles, base <= (pebMap x).val)
    (startInStep : Bool) (qStart : Fin M.numStates)
    (Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P)
    (g : LabeledGraph numSyms) (alpha : GPebStack g P) (hbnd : GStackBounded base alpha)
    {c1 c2 : GConfig M g} (hst : GStep M g c1 c2) (hready : GStratOpsReady M c1.state c1.stack) :
    let Bs := gRunGuideBlocks M pebMap Bcheck onHit onHalt
    let GBlk := gRunGuide M pebMap startInStep qStart Bcheck onHit onHalt
    GReach GBlk.toGNPWA g
      (GConfig.mk (gWireDstState Bs (.subEntry (gRunSlotStep c1.state)))
        c1.heads (gMapStackPeb pebMap c1.stack ++ alpha))
      (GConfig.mk (gWireDstState Bs (.subEntry (gRunSlotCheck c2.state)))
        c2.heads (gMapStackPeb pebMap c2.stack ++ alpha)) := by
  let Bs := gRunGuideBlocks M pebMap Bcheck onHit onHalt
  let W := gRunGuideWires M pebMap startInStep qStart
  cases (gStratStepSpec_reach hdet hinj hge g c1.state c1.heads c1.stack alpha hbnd hready).1
      c2.state c2.heads c2.stack hst with | intro b hb =>
    have hstp := gWireBlocks_embed_eq Bs W (gRunSlotStep c1.state)
      (gStratStepSpec M pebMap c1.state).blk
      (gRunGuideBlocks_step M pebMap Bcheck onHit onHalt c1.state) g (res := b) hb.2
    cases b with
    | true =>
      simp only [ite_true] at hb
      exact RTC.step_right hstp (gWireBlocks_wireStep Bs W (.subExit (gRunSlotStep c1.state) true)
        (.subEntry (gRunSlotCheck c2.state))
        (mem_gRunGuideWires_of_state M pebMap startInStep qStart c1.state _
          (by unfold gRunGuideStateWires; dsimp only; rw [hb.1]; simp))
        g c2.heads (gMapStackPeb pebMap c2.stack ++ alpha))
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hb
      exact RTC.step_right hstp (gWireBlocks_wireStep Bs W (.subExit (gRunSlotStep c1.state) false)
        (.subEntry (gRunSlotCheck c2.state))
        (mem_gRunGuideWires_of_state M pebMap startInStep qStart c1.state _
          (by unfold gRunGuideStateWires; dsimp only; rw [hb.1]; simp))
        g c2.heads (gMapStackPeb pebMap c2.stack ++ alpha))

/-- Halting-step helper inside `gRunGuide`: execute `gRunSlotStep c.state` on a halting config `c`,
wire to `onHalt c.state`, and exit `gRunGuide`. -/
theorem gRunGuide_step_halt_exit {numSyms k P : Nat} {M : GNPWA numSyms k} (hdet : M.IsDet)
    {base : Nat} {pebMap : Fin M.numPebbles -> Fin P}
    (hinj : forall x y, pebMap x = pebMap y -> x = y)
    (hge : forall x : Fin M.numPebbles, base <= (pebMap x).val)
    (startInStep : Bool) (qStart : Fin M.numStates)
    (Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P)
    (g : LabeledGraph numSyms) (alpha : GPebStack g P) (hbnd : GStackBounded base alpha)
    {c : GConfig M g} (hhalt : GIsHalting M g c) (hready : GStratOpsReady M c.state c.stack)
    {uOut : Fin k -> Fin g.numNodes} {alphaOut : GPebStack g P} {res : Bool}
    (honHalt : GReach (onHalt c.state).toGNPWA g
      (GConfig.mk (onHalt c.state).entry c.heads (gMapStackPeb pebMap c.stack ++ alpha))
      (GConfig.mk (if res then (onHalt c.state).exitT else (onHalt c.state).exitF) uOut alphaOut)) :
    let Bs := gRunGuideBlocks M pebMap Bcheck onHit onHalt
    let GBlk := gRunGuide M pebMap startInStep qStart Bcheck onHit onHalt
    GReach GBlk.toGNPWA g
      (GConfig.mk (gWireDstState Bs (.subEntry (gRunSlotStep c.state)))
        c.heads (gMapStackPeb pebMap c.stack ++ alpha))
      (GConfig.mk (if res then GBlk.exitT else GBlk.exitF) uOut alphaOut) := by
  let Bs := gRunGuideBlocks M pebMap Bcheck onHit onHalt
  let W := gRunGuideWires M pebMap startInStep qStart
  let GBlk := gRunGuide M pebMap startInStep qStart Bcheck onHit onHalt
  cases (gStratStepSpec_reach hdet hinj hge g c.state c.heads c.stack alpha hbnd hready).2 hhalt with
  | intro b hb =>
    have hstp := gWireBlocks_embed_eq Bs W (gRunSlotStep c.state)
      (gStratStepSpec M pebMap c.state).blk
      (gRunGuideBlocks_step M pebMap Bcheck onHit onHalt c.state) g (res := b) hb.2
    have hwStp : GStep GBlk.toGNPWA g
        (GConfig.mk (gWireSrcState Bs (.subExit (gRunSlotStep c.state) b))
          c.heads (gMapStackPeb pebMap c.stack ++ alpha))
        (GConfig.mk (gWireDstState Bs (.subEntry (gRunSlotHalt c.state)))
          c.heads (gMapStackPeb pebMap c.stack ++ alpha)) := by
      cases b with
      | true =>
        simp only [ite_true] at hb
        exact gWireBlocks_wireStep Bs W (.subExit (gRunSlotStep c.state) true)
          (.subEntry (gRunSlotHalt c.state))
          (mem_gRunGuideWires_of_state M pebMap startInStep qStart c.state _
            (by unfold gRunGuideStateWires; dsimp only; rw [hb.1]; simp))
          g c.heads (gMapStackPeb pebMap c.stack ++ alpha)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hb
        exact gWireBlocks_wireStep Bs W (.subExit (gRunSlotStep c.state) false)
          (.subEntry (gRunSlotHalt c.state))
          (mem_gRunGuideWires_of_state M pebMap startInStep qStart c.state _
            (by unfold gRunGuideStateWires; dsimp only; rw [hb.1]; simp))
          g c.heads (gMapStackPeb pebMap c.stack ++ alpha)
    have hh2 := gWireBlocks_embed_eq Bs W (gRunSlotHalt c.state) (onHalt c.state)
      (gRunGuideBlocks_halt M pebMap Bcheck onHit onHalt c.state) g (res := res) honHalt
    have hwOut : GStep GBlk.toGNPWA g
        (GConfig.mk (gWireSrcState Bs (.subExit (gRunSlotHalt c.state) res)) uOut alphaOut)
        (GConfig.mk (if res then GBlk.exitT else GBlk.exitF) uOut alphaOut) := by
      cases res with
      | true =>
        exact gWireBlocks_wireStep Bs W (.subExit (gRunSlotHalt c.state) true) (.outExit true)
          (mem_gRunGuideWires_of_state M pebMap startInStep qStart c.state _
            (by unfold gRunGuideStateWires; simp)) g uOut alphaOut
      | false =>
        exact gWireBlocks_wireStep Bs W (.subExit (gRunSlotHalt c.state) false) (.outExit false)
          (mem_gRunGuideWires_of_state M pebMap startInStep qStart c.state _
            (by unfold gRunGuideStateWires; simp)) g uOut alphaOut
    exact RTC.trans hstp (RTC.step hwStp (RTC.step_right hh2 hwOut))

/-- Core trace loop invariant for `gRunGuide` when a deterministic trace `tr : Nat -> GConfig M g`
hits `Bcheck` at step `tHit` (from `t0 <= tHit`), dispatching to `onHit (tr tHit).state`. -/
theorem gRunGuide_trace_hit {numSyms k P : Nat} {M : GNPWA numSyms k} (hdet : M.IsDet)
    {base : Nat} {pebMap : Fin M.numPebbles -> Fin P}
    (hinj : forall x y, pebMap x = pebMap y -> x = y)
    (hge : forall x : Fin M.numPebbles, base <= (pebMap x).val)
    (startInStep : Bool) (qStart : Fin M.numStates)
    (Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P)
    (g : LabeledGraph numSyms) (alpha : GPebStack g P) (hbnd : GStackBounded base alpha)
    (tr : Nat -> GConfig M g) (t0 tHit : Nat) (hle : t0 <= tHit)
    (hsteps : forall t, t0 <= t -> t < tHit -> GStep M g (tr t) (tr (t + 1)))
    (hready : forall t, t0 <= t -> t < tHit -> GStratOpsReady M (tr t).state (tr t).stack)
    (hmiss : forall t, t0 <= t -> t < tHit ->
      GReach (Bcheck (tr t).state).toGNPWA g
        (GConfig.mk (Bcheck (tr t).state).entry (tr t).heads
          (gMapStackPeb pebMap (tr t).stack ++ alpha))
        (GConfig.mk (Bcheck (tr t).state).exitF (tr t).heads
          (gMapStackPeb pebMap (tr t).stack ++ alpha)))
    {uHit uOut : Fin k -> Fin g.numNodes} {alphaOut : GPebStack g P} {res : Bool}
    (hhit : GReach (Bcheck (tr tHit).state).toGNPWA g
      (GConfig.mk (Bcheck (tr tHit).state).entry (tr tHit).heads
        (gMapStackPeb pebMap (tr tHit).stack ++ alpha))
      (GConfig.mk (Bcheck (tr tHit).state).exitT uHit
        (gMapStackPeb pebMap (tr tHit).stack ++ alpha)))
    (honHit : GReach (onHit (tr tHit).state).toGNPWA g
      (GConfig.mk (onHit (tr tHit).state).entry uHit
        (gMapStackPeb pebMap (tr tHit).stack ++ alpha))
      (GConfig.mk (if res then (onHit (tr tHit).state).exitT else (onHit (tr tHit).state).exitF)
        uOut alphaOut)) :
    let Bs := gRunGuideBlocks M pebMap Bcheck onHit onHalt
    let GBlk := gRunGuide M pebMap startInStep qStart Bcheck onHit onHalt
    GReach GBlk.toGNPWA g
      (GConfig.mk (gWireDstState Bs (.subEntry (gRunSlotCheck (tr t0).state)))
        (tr t0).heads (gMapStackPeb pebMap (tr t0).stack ++ alpha))
      (GConfig.mk (if res then GBlk.exitT else GBlk.exitF) uOut alphaOut) := by
  let Bs := gRunGuideBlocks M pebMap Bcheck onHit onHalt
  let W := gRunGuideWires M pebMap startInStep qStart
  let GBlk := gRunGuide M pebMap startInStep qStart Bcheck onHit onHalt
  suffices forall (rem t : Nat), tHit - t = rem -> t0 <= t -> t <= tHit ->
      GReach GBlk.toGNPWA g
        (GConfig.mk (gWireDstState Bs (.subEntry (gRunSlotCheck (tr t).state)))
          (tr t).heads (gMapStackPeb pebMap (tr t).stack ++ alpha))
        (GConfig.mk (if res then GBlk.exitT else GBlk.exitF) uOut alphaOut) from
    this (tHit - t0) t0 rfl (Nat.le_refl t0) hle
  intro rem
  induction rem with
  | zero =>
    intro t hrem _ hlt
    have heq : t = tHit := by omega
    subst t
    have h1 := gWireBlocks_embed_eq Bs W (gRunSlotCheck (tr tHit).state) (Bcheck (tr tHit).state)
      (gRunGuideBlocks_check M pebMap Bcheck onHit onHalt (tr tHit).state) g (res := true) hhit
    have hw1 := gWireBlocks_wireStep Bs W (.subExit (gRunSlotCheck (tr tHit).state) true)
      (.subEntry (gRunSlotHit (tr tHit).state))
      (mem_gRunGuideWires_of_state M pebMap startInStep qStart (tr tHit).state _
        (by unfold gRunGuideStateWires; exact List.Mem.head _))
      g uHit (gMapStackPeb pebMap (tr tHit).stack ++ alpha)
    have h2 := gWireBlocks_embed_eq Bs W (gRunSlotHit (tr tHit).state) (onHit (tr tHit).state)
      (gRunGuideBlocks_hit M pebMap Bcheck onHit onHalt (tr tHit).state) g (res := res) honHit
    have hw2 : GStep GBlk.toGNPWA g
        (GConfig.mk (gWireSrcState Bs (.subExit (gRunSlotHit (tr tHit).state) res)) uOut alphaOut)
        (GConfig.mk (if res then GBlk.exitT else GBlk.exitF) uOut alphaOut) := by
      cases res with
      | true =>
        exact gWireBlocks_wireStep Bs W (.subExit (gRunSlotHit (tr tHit).state) true) (.outExit true)
          (mem_gRunGuideWires_of_state M pebMap startInStep qStart (tr tHit).state _
            (by unfold gRunGuideStateWires; simp)) g uOut alphaOut
      | false =>
        exact gWireBlocks_wireStep Bs W (.subExit (gRunSlotHit (tr tHit).state) false) (.outExit false)
          (mem_gRunGuideWires_of_state M pebMap startInStep qStart (tr tHit).state _
            (by unfold gRunGuideStateWires; simp)) g uOut alphaOut
    exact RTC.trans h1 (RTC.step hw1 (RTC.step_right h2 hw2))
  | succ rem' ih =>
    intro t hrem hge0 hleHit
    have hltHit : t < tHit := by omega
    have hchk := gWireBlocks_embed_eq Bs W (gRunSlotCheck (tr t).state) (Bcheck (tr t).state)
      (gRunGuideBlocks_check M pebMap Bcheck onHit onHalt (tr t).state) g (res := false)
      (hmiss t hge0 hltHit)
    have hwChk := gWireBlocks_wireStep Bs W (.subExit (gRunSlotCheck (tr t).state) false)
      (.subEntry (gRunSlotStep (tr t).state))
      (mem_gRunGuideWires_of_state M pebMap startInStep qStart (tr t).state _
        (by unfold gRunGuideStateWires; simp))
      g (tr t).heads (gMapStackPeb pebMap (tr t).stack ++ alpha)
    exact RTC.trans hchk (RTC.step hwChk (RTC.trans
      (gRunGuide_step_advance hdet hinj hge startInStep qStart Bcheck onHit onHalt g alpha hbnd
        (hsteps t hge0 hltHit) (hready t hge0 hltHit))
      (ih (t + 1) (by omega) (by omega) (by omega))))

/-- Core trace loop invariant for `gRunGuide` when a deterministic trace `tr` misses `Bcheck`
through `tHalt` and halts at `tHalt`, dispatching to `onHalt (tr tHalt).state`. -/
theorem gRunGuide_trace_halt {numSyms k P : Nat} {M : GNPWA numSyms k} (hdet : M.IsDet)
    {base : Nat} {pebMap : Fin M.numPebbles -> Fin P}
    (hinj : forall x y, pebMap x = pebMap y -> x = y)
    (hge : forall x : Fin M.numPebbles, base <= (pebMap x).val)
    (startInStep : Bool) (qStart : Fin M.numStates)
    (Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P)
    (g : LabeledGraph numSyms) (alpha : GPebStack g P) (hbnd : GStackBounded base alpha)
    (tr : Nat -> GConfig M g) (t0 tHalt : Nat) (hle : t0 <= tHalt)
    (hsteps : forall t, t0 <= t -> t < tHalt -> GStep M g (tr t) (tr (t + 1)))
    (hready : forall t, t0 <= t -> t <= tHalt -> GStratOpsReady M (tr t).state (tr t).stack)
    (hmiss : forall t, t0 <= t -> t <= tHalt ->
      GReach (Bcheck (tr t).state).toGNPWA g
        (GConfig.mk (Bcheck (tr t).state).entry (tr t).heads
          (gMapStackPeb pebMap (tr t).stack ++ alpha))
        (GConfig.mk (Bcheck (tr t).state).exitF (tr t).heads
          (gMapStackPeb pebMap (tr t).stack ++ alpha)))
    (hhalt : GIsHalting M g (tr tHalt))
    {uOut : Fin k -> Fin g.numNodes} {alphaOut : GPebStack g P} {res : Bool}
    (honHalt : GReach (onHalt (tr tHalt).state).toGNPWA g
      (GConfig.mk (onHalt (tr tHalt).state).entry (tr tHalt).heads
        (gMapStackPeb pebMap (tr tHalt).stack ++ alpha))
      (GConfig.mk (if res then (onHalt (tr tHalt).state).exitT else (onHalt (tr tHalt).state).exitF)
        uOut alphaOut)) :
    let Bs := gRunGuideBlocks M pebMap Bcheck onHit onHalt
    let GBlk := gRunGuide M pebMap startInStep qStart Bcheck onHit onHalt
    GReach GBlk.toGNPWA g
      (GConfig.mk (gWireDstState Bs (.subEntry (gRunSlotCheck (tr t0).state)))
        (tr t0).heads (gMapStackPeb pebMap (tr t0).stack ++ alpha))
      (GConfig.mk (if res then GBlk.exitT else GBlk.exitF) uOut alphaOut) := by
  let Bs := gRunGuideBlocks M pebMap Bcheck onHit onHalt
  let W := gRunGuideWires M pebMap startInStep qStart
  let GBlk := gRunGuide M pebMap startInStep qStart Bcheck onHit onHalt
  suffices forall (rem t : Nat), tHalt - t = rem -> t0 <= t -> t <= tHalt ->
      GReach GBlk.toGNPWA g
        (GConfig.mk (gWireDstState Bs (.subEntry (gRunSlotCheck (tr t).state)))
          (tr t).heads (gMapStackPeb pebMap (tr t).stack ++ alpha))
        (GConfig.mk (if res then GBlk.exitT else GBlk.exitF) uOut alphaOut) from
    this (tHalt - t0) t0 rfl (Nat.le_refl t0) hle
  intro rem
  induction rem with
  | zero =>
    intro t hrem hge0 _
    have heq : t = tHalt := by omega
    subst t
    have hchk := gWireBlocks_embed_eq Bs W (gRunSlotCheck (tr tHalt).state) (Bcheck (tr tHalt).state)
      (gRunGuideBlocks_check M pebMap Bcheck onHit onHalt (tr tHalt).state) g (res := false)
      (hmiss tHalt hge0 (Nat.le_refl tHalt))
    have hwChk := gWireBlocks_wireStep Bs W (.subExit (gRunSlotCheck (tr tHalt).state) false)
      (.subEntry (gRunSlotStep (tr tHalt).state))
      (mem_gRunGuideWires_of_state M pebMap startInStep qStart (tr tHalt).state _
        (by unfold gRunGuideStateWires; simp))
      g (tr tHalt).heads (gMapStackPeb pebMap (tr tHalt).stack ++ alpha)
    exact RTC.trans hchk (RTC.step hwChk (gRunGuide_step_halt_exit hdet hinj hge startInStep qStart
      Bcheck onHit onHalt g alpha hbnd hhalt (hready tHalt hge0 (Nat.le_refl tHalt)) honHalt))
  | succ rem' ih =>
    intro t hrem hge0 hleHalt
    have hltHalt : t < tHalt := by omega
    have hchk := gWireBlocks_embed_eq Bs W (gRunSlotCheck (tr t).state) (Bcheck (tr t).state)
      (gRunGuideBlocks_check M pebMap Bcheck onHit onHalt (tr t).state) g (res := false)
      (hmiss t hge0 hleHalt)
    have hwChk := gWireBlocks_wireStep Bs W (.subExit (gRunSlotCheck (tr t).state) false)
      (.subEntry (gRunSlotStep (tr t).state))
      (mem_gRunGuideWires_of_state M pebMap startInStep qStart (tr t).state _
        (by unfold gRunGuideStateWires; simp))
      g (tr t).heads (gMapStackPeb pebMap (tr t).stack ++ alpha)
    exact RTC.trans hchk (RTC.step hwChk (RTC.trans
      (gRunGuide_step_advance hdet hinj hge startInStep qStart Bcheck onHit onHalt g alpha hbnd
        (hsteps t hge0 hltHalt) (hready t hge0 hleHalt))
      (ih (t + 1) (by omega) (by omega) (by omega))))

/-- Check-first entry wrapper (`startInStep = false`) for `gRunGuide` hitting at `tHit >= t0`. -/
theorem gRunGuide_reach_check_hit {numSyms k P : Nat} {M : GNPWA numSyms k} (hdet : M.IsDet)
    {base : Nat} {pebMap : Fin M.numPebbles -> Fin P}
    (hinj : forall x y, pebMap x = pebMap y -> x = y)
    (hge : forall x : Fin M.numPebbles, base <= (pebMap x).val)
    (Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P)
    (g : LabeledGraph numSyms) (alpha : GPebStack g P) (hbnd : GStackBounded base alpha)
    (tr : Nat -> GConfig M g) (t0 tHit : Nat) (hle : t0 <= tHit)
    (hsteps : forall t, t0 <= t -> t < tHit -> GStep M g (tr t) (tr (t + 1)))
    (hready : forall t, t0 <= t -> t < tHit -> GStratOpsReady M (tr t).state (tr t).stack)
    (hmiss : forall t, t0 <= t -> t < tHit ->
      GReach (Bcheck (tr t).state).toGNPWA g
        (GConfig.mk (Bcheck (tr t).state).entry (tr t).heads
          (gMapStackPeb pebMap (tr t).stack ++ alpha))
        (GConfig.mk (Bcheck (tr t).state).exitF (tr t).heads
          (gMapStackPeb pebMap (tr t).stack ++ alpha)))
    {uHit uOut : Fin k -> Fin g.numNodes} {alphaOut : GPebStack g P} {res : Bool}
    (hhit : GReach (Bcheck (tr tHit).state).toGNPWA g
      (GConfig.mk (Bcheck (tr tHit).state).entry (tr tHit).heads
        (gMapStackPeb pebMap (tr tHit).stack ++ alpha))
      (GConfig.mk (Bcheck (tr tHit).state).exitT uHit
        (gMapStackPeb pebMap (tr tHit).stack ++ alpha)))
    (honHit : GReach (onHit (tr tHit).state).toGNPWA g
      (GConfig.mk (onHit (tr tHit).state).entry uHit
        (gMapStackPeb pebMap (tr tHit).stack ++ alpha))
      (GConfig.mk (if res then (onHit (tr tHit).state).exitT else (onHit (tr tHit).state).exitF)
        uOut alphaOut)) :
    let GBlk := gRunGuide M pebMap false (tr t0).state Bcheck onHit onHalt
    GReach GBlk.toGNPWA g
      (GConfig.mk GBlk.entry (tr t0).heads (gMapStackPeb pebMap (tr t0).stack ++ alpha))
      (GConfig.mk (if res then GBlk.exitT else GBlk.exitF) uOut alphaOut) :=
  RTC.step (gWireBlocks_wireStep (gRunGuideBlocks M pebMap Bcheck onHit onHalt)
    (gRunGuideWires M pebMap false (tr t0).state) .entryNode
    (.subEntry (gRunSlotCheck (tr t0).state)) (by unfold gRunGuideWires; exact List.Mem.head _)
    g (tr t0).heads (gMapStackPeb pebMap (tr t0).stack ++ alpha))
    (gRunGuide_trace_hit hdet hinj hge false (tr t0).state Bcheck onHit onHalt
      g alpha hbnd tr t0 tHit hle hsteps hready hmiss hhit honHit)

/-- Step-first entry wrapper (`startInStep = true`) for `gRunGuide` hitting at `tHit > t0`. -/
theorem gRunGuide_reach_step_hit {numSyms k P : Nat} {M : GNPWA numSyms k} (hdet : M.IsDet)
    {base : Nat} {pebMap : Fin M.numPebbles -> Fin P}
    (hinj : forall x y, pebMap x = pebMap y -> x = y)
    (hge : forall x : Fin M.numPebbles, base <= (pebMap x).val)
    (Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P)
    (g : LabeledGraph numSyms) (alpha : GPebStack g P) (hbnd : GStackBounded base alpha)
    (tr : Nat -> GConfig M g) (t0 tHit : Nat) (hlt : t0 < tHit)
    (hsteps : forall t, t0 <= t -> t < tHit -> GStep M g (tr t) (tr (t + 1)))
    (hready : forall t, t0 <= t -> t < tHit -> GStratOpsReady M (tr t).state (tr t).stack)
    (hmiss : forall t, t0 < t -> t < tHit ->
      GReach (Bcheck (tr t).state).toGNPWA g
        (GConfig.mk (Bcheck (tr t).state).entry (tr t).heads
          (gMapStackPeb pebMap (tr t).stack ++ alpha))
        (GConfig.mk (Bcheck (tr t).state).exitF (tr t).heads
          (gMapStackPeb pebMap (tr t).stack ++ alpha)))
    {uHit uOut : Fin k -> Fin g.numNodes} {alphaOut : GPebStack g P} {res : Bool}
    (hhit : GReach (Bcheck (tr tHit).state).toGNPWA g
      (GConfig.mk (Bcheck (tr tHit).state).entry (tr tHit).heads
        (gMapStackPeb pebMap (tr tHit).stack ++ alpha))
      (GConfig.mk (Bcheck (tr tHit).state).exitT uHit
        (gMapStackPeb pebMap (tr tHit).stack ++ alpha)))
    (honHit : GReach (onHit (tr tHit).state).toGNPWA g
      (GConfig.mk (onHit (tr tHit).state).entry uHit
        (gMapStackPeb pebMap (tr tHit).stack ++ alpha))
      (GConfig.mk (if res then (onHit (tr tHit).state).exitT else (onHit (tr tHit).state).exitF)
        uOut alphaOut)) :
    let GBlk := gRunGuide M pebMap true (tr t0).state Bcheck onHit onHalt
    GReach GBlk.toGNPWA g
      (GConfig.mk GBlk.entry (tr t0).heads (gMapStackPeb pebMap (tr t0).stack ++ alpha))
      (GConfig.mk (if res then GBlk.exitT else GBlk.exitF) uOut alphaOut) :=
  RTC.step (gWireBlocks_wireStep (gRunGuideBlocks M pebMap Bcheck onHit onHalt)
    (gRunGuideWires M pebMap true (tr t0).state) .entryNode
    (.subEntry (gRunSlotStep (tr t0).state)) (by unfold gRunGuideWires; exact List.Mem.head _)
    g (tr t0).heads (gMapStackPeb pebMap (tr t0).stack ++ alpha))
    (RTC.trans (gRunGuide_step_advance hdet hinj hge true (tr t0).state Bcheck onHit onHalt
      g alpha hbnd (hsteps t0 (Nat.le_refl t0) hlt) (hready t0 (Nat.le_refl t0) hlt))
      (gRunGuide_trace_hit hdet hinj hge true (tr t0).state Bcheck onHit onHalt g alpha hbnd
        tr (t0 + 1) tHit hlt (fun t h1 h2 => hsteps t (by omega) h2)
        (fun t h1 h2 => hready t (by omega) h2) (fun t h1 h2 => hmiss t (by omega) h2)
        hhit honHit))

/-- Step-first entry wrapper (`startInStep = true`) for `gRunGuide` halting at `tHalt >= t0`
without hitting `Bcheck` at any `t` in `(t0, tHalt]`. -/
theorem gRunGuide_reach_step_halt {numSyms k P : Nat} {M : GNPWA numSyms k} (hdet : M.IsDet)
    {base : Nat} {pebMap : Fin M.numPebbles -> Fin P}
    (hinj : forall x y, pebMap x = pebMap y -> x = y)
    (hge : forall x : Fin M.numPebbles, base <= (pebMap x).val)
    (Bcheck onHit onHalt : Fin M.numStates -> GBlock numSyms k P)
    (g : LabeledGraph numSyms) (alpha : GPebStack g P) (hbnd : GStackBounded base alpha)
    (tr : Nat -> GConfig M g) (t0 tHalt : Nat) (hle : t0 <= tHalt)
    (hsteps : forall t, t0 <= t -> t < tHalt -> GStep M g (tr t) (tr (t + 1)))
    (hready : forall t, t0 <= t -> t <= tHalt -> GStratOpsReady M (tr t).state (tr t).stack)
    (hmiss : forall t, t0 < t -> t <= tHalt ->
      GReach (Bcheck (tr t).state).toGNPWA g
        (GConfig.mk (Bcheck (tr t).state).entry (tr t).heads
          (gMapStackPeb pebMap (tr t).stack ++ alpha))
        (GConfig.mk (Bcheck (tr t).state).exitF (tr t).heads
          (gMapStackPeb pebMap (tr t).stack ++ alpha)))
    (hhalt : GIsHalting M g (tr tHalt))
    {uOut : Fin k -> Fin g.numNodes} {alphaOut : GPebStack g P} {res : Bool}
    (honHalt : GReach (onHalt (tr tHalt).state).toGNPWA g
      (GConfig.mk (onHalt (tr tHalt).state).entry (tr tHalt).heads
        (gMapStackPeb pebMap (tr tHalt).stack ++ alpha))
      (GConfig.mk (if res then (onHalt (tr tHalt).state).exitT else (onHalt (tr tHalt).state).exitF)
        uOut alphaOut)) :
    let GBlk := gRunGuide M pebMap true (tr t0).state Bcheck onHit onHalt
    GReach GBlk.toGNPWA g
      (GConfig.mk GBlk.entry (tr t0).heads (gMapStackPeb pebMap (tr t0).stack ++ alpha))
      (GConfig.mk (if res then GBlk.exitT else GBlk.exitF) uOut alphaOut) := by
  have hw0 := gWireBlocks_wireStep (gRunGuideBlocks M pebMap Bcheck onHit onHalt)
    (gRunGuideWires M pebMap true (tr t0).state) .entryNode
    (.subEntry (gRunSlotStep (tr t0).state)) (by unfold gRunGuideWires; exact List.Mem.head _)
    g (tr t0).heads (gMapStackPeb pebMap (tr t0).stack ++ alpha)
  cases Nat.eq_or_lt_of_le hle with
  | inl heq =>
    subst heq
    exact RTC.step hw0 (gRunGuide_step_halt_exit hdet hinj hge true (tr t0).state Bcheck onHit onHalt
      g alpha hbnd hhalt (hready t0 (Nat.le_refl t0) (Nat.le_refl t0)) honHalt)
  | inr hlt =>
    exact RTC.step hw0 (RTC.trans (gRunGuide_step_advance hdet hinj hge true (tr t0).state
      Bcheck onHit onHalt g alpha hbnd (hsteps t0 (Nat.le_refl t0) hlt)
      (hready t0 (Nat.le_refl t0) hle))
      (gRunGuide_trace_halt hdet hinj hge true (tr t0).state Bcheck onHit onHalt g alpha hbnd
        tr (t0 + 1) tHalt hlt (fun t h1 h2 => hsteps t (by omega) h2)
        (fun t h1 h2 => hready t (by omega) h2) (fun t h1 h2 => hmiss t (by omega) h2)
        hhalt honHalt))

/-! ### Single-Head Embedding (`embed1Head`) -/

/-- Map a `1`-head test onto head `i : Fin k`. -/
def embed1Test {numSyms k P : Nat} (i : Fin k) : GPebTest numSyms 1 P -> GPebTest numSyms k P
  | .lab _ s => .lab i s
  | .inedge _ s => .inedge i s
  | .outedge _ s => .outedge i s
  | .peb _ x => .peb i x

/-- Map a `1`-head operation onto head `i : Fin k`. -/
def embed1Op {numSyms k P : Nat} (i : Fin k) : GPebOp numSyms 1 P -> GPebOp numSyms k P
  | .stay => .stay
  | .inmove _ s => .inmove i s
  | .outmove _ s => .outmove i s
  | .drop _ x => .drop i x
  | .retrieve x => .retrieve x
  | .jump _ x => .jump i x

/-- Map a `1`-head instruction label onto head `i : Fin k`. -/
def embed1Label {numSyms k P : Nat} (i : Fin k) : GPebLabel numSyms 1 P -> GPebLabel numSyms k P
  | .op o => .op (embed1Op i o)
  | .posTest t => .posTest (embed1Test i t)
  | .negTest t => .negTest (embed1Test i t)

/-- Map a `1`-head instruction onto head `i : Fin k`. -/
def embed1Instr {numSyms k Q P : Nat} (i : Fin k)
    (ins : GPebInstr numSyms 1 Q P) : GPebInstr numSyms k Q P :=
  GPebInstr.mk ins.src (embed1Label i ins.lbl) ins.dst

/-- Embed a `1`-head `GNPWA` onto head `i : Fin k`, leaving all heads `h != i` untouched. -/
def embed1Head {numSyms k : Nat} (i : Fin k) (G : GNPWA numSyms 1) : GNPWA numSyms k where
  numStates := G.numStates
  numPebbles := G.numPebbles
  init := G.init
  acc := G.acc
  instrs := G.instrs.map (embed1Instr i)

/-- Embed a `1`-head configuration onto head `i : Fin k` over background heads `uBg`. -/
def embed1Config {numSyms k : Nat} (i : Fin k) {G : GNPWA numSyms 1} {g : LabeledGraph numSyms}
    (uBg : Fin k -> Fin g.numNodes) (c : GConfig G g) : GConfig (embed1Head i G) g :=
  GConfig.mk c.state (gUpdateHead uBg i (c.heads (Fin.mk 0 (by decide)))) c.stack

/-- Injectivity of `embed1Test`. -/
theorem embed1Test_inj {numSyms k P : Nat} (i : Fin k) {t1 t2 : GPebTest numSyms 1 P}
    (h : embed1Test i t1 = embed1Test i t2) : t1 = t2 := by
  cases t1 <;> cases t2 <;> simp only [embed1Test] at h <;> try cases h
  all_goals congr 1; exact (fin1_eq_zero _).trans (fin1_eq_zero _).symm

/-- Injectivity of `embed1Op`. -/
theorem embed1Op_inj {numSyms k P : Nat} (i : Fin k) {o1 o2 : GPebOp numSyms 1 P}
    (h : embed1Op i o1 = embed1Op i o2) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp only [embed1Op] at h <;> try cases h
  all_goals first | rfl | (congr 1; exact (fin1_eq_zero _).trans (fin1_eq_zero _).symm)

/-- Injectivity of `embed1Instr`. -/
theorem embed1Instr_inj {numSyms k Q P : Nat} (i : Fin k)
    {i1 i2 : GPebInstr numSyms 1 Q P} (h : embed1Instr i i1 = embed1Instr i i2) : i1 = i2 := by
  cases i1 with | mk s1 l1 d1 =>
  cases i2 with | mk s2 l2 d2 =>
  simp only [embed1Instr, GPebInstr.mk.injEq] at h
  cases h with | intro hs h2 => cases h2 with | intro hl hd =>
  subst hs; subst hd
  congr 1
  cases l1 <;> cases l2 <;> simp only [embed1Label] at hl <;> try cases hl
  . exact congrArg GPebLabel.op (embed1Op_inj i (GPebLabel.op.inj hl))
  . exact congrArg GPebLabel.posTest (embed1Test_inj i (GPebLabel.posTest.inj hl))
  . exact congrArg GPebLabel.negTest (embed1Test_inj i (GPebLabel.negTest.inj hl))

/-- `embed1Head` preserves `IsDet`. -/
theorem embed1Head_isDet {numSyms k : Nat} (i : Fin k) {G : GNPWA numSyms 1} (hdet : G.IsDet) :
    (embed1Head i G).IsDet := by
  intro i1 i2 hm1 hm2 hsrc hne
  cases List.mem_map.mp hm1 with | intro a1 ha1 =>
  cases List.mem_map.mp hm2 with | intro a2 ha2 =>
  rw [<- ha1.2, <- ha2.2] at hsrc hne |-
  have hne' : Not (a1 = a2) := fun he => hne (congrArg (embed1Instr i) he)
  have hcomp := hdet a1 a2 ha1.1 ha2.1 hsrc hne'
  dsimp only [embed1Instr]
  cases hl1 : a1.lbl <;> cases hl2 : a2.lbl <;>
    simp only [hl1, hl2, GPebLabel.IsComplement, embed1Label] at hcomp |-
  . exact congrArg (embed1Test i) hcomp
  . exact congrArg (embed1Test i) hcomp

/-- `embed1Head` preserves `NoJumps`. -/
theorem embed1Head_noJumps {numSyms k : Nat} (i : Fin k) {G : GNPWA numSyms 1} (hnj : G.NoJumps) :
    (embed1Head i G).NoJumps := by
  intro ins hm
  cases List.mem_map.mp hm with | intro a ha =>
  rw [<- ha.2]
  have ha' := hnj a ha.1
  dsimp only [embed1Instr]
  cases hlbl : a.lbl with
  | op o =>
    rw [hlbl] at ha'
    cases o <;> simp [embed1Label, embed1Op, GPebLabel.IsNoJump, GPebOp.IsNoJump] at ha' |-
  | posTest _ | negTest _ => trivial

/-- `embed1Head` preserves `GStratOpsReady`. -/
theorem embed1Head_opsReady {numSyms k : Nat} (i : Fin k) {G : GNPWA numSyms 1}
    {g : LabeledGraph numSyms} {q : Fin G.numStates} {beta : GPebStack g G.numPebbles}
    (hr : GStratOpsReady G q beta) : GStratOpsReady (embed1Head i G) q beta := by
  intro ins hm hsrc
  cases List.mem_map.mp hm with | intro a ha =>
  rw [<- ha.2] at hsrc |-
  have hra := hr a ha.1 hsrc
  dsimp only [embed1Instr]
  cases hlbl : a.lbl with
  | op o =>
    rw [hlbl] at hra
    cases o <;> exact hra
  | posTest _ | negTest _ => trivial

/-- Evaluation equivalence for `embed1Test` over `gUpdateHead`. -/
theorem embed1Test_eval {numSyms k P : Nat} (i : Fin k) (g : LabeledGraph numSyms)
    (uBg : Fin k -> Fin g.numNodes) (u1 : Fin 1 -> Fin g.numNodes) (beta : GPebStack g P)
    (tst : GPebTest numSyms 1 P) :
    gEvalTest g (gUpdateHead uBg i (u1 (Fin.mk 0 (by decide)))) beta (embed1Test i tst) <->
      gEvalTest g u1 beta tst := by
  cases tst with
  | lab j s | inedge j s | outedge j s | peb j x =>
    rw [fin1_eq_zero j]
    dsimp only [embed1Test, gEvalTest]
    rw [gUpdateHead_self]

/-- Forward step lockstep for `embed1Head`: any `GStep` of `G` lifts over arbitrary background heads `uBg`. -/
theorem embed1Head_step_fwd {numSyms k : Nat} (i : Fin k) {G : GNPWA numSyms 1}
    (g : LabeledGraph numSyms) (uBg : Fin k -> Fin g.numNodes) {c1 c2 : GConfig G g}
    (hst : GStep G g c1 c2) :
    GStep (embed1Head i G) g (embed1Config i uBg c1) (embed1Config i uBg c2) := by
  cases hst with | intro a ha =>
  refine Exists.intro (embed1Instr i a)
    (And.intro (List.mem_map.mpr (Exists.intro a (And.intro ha.1 rfl)))
      (And.intro ha.2.1 (And.intro ha.2.2.1 ?_)))
  have hb := ha.2.2.2
  dsimp only [embed1Instr, embed1Config]
  cases hlbl : a.lbl with
  | op o =>
    rw [hlbl] at hb
    cases o with
    | stay => exact And.intro (by rw [hb.1]) hb.2
    | inmove j s =>
      rw [fin1_eq_zero j] at hb
      refine And.intro (by rw [gUpdateHead_self, gUpdateHead_self]; exact hb.1)
        (And.intro (fun h hne => by rw [gUpdateHead_other _ hne, gUpdateHead_other _ hne]) hb.2.2)
    | outmove j s =>
      rw [fin1_eq_zero j] at hb
      refine And.intro (by rw [gUpdateHead_self, gUpdateHead_self]; exact hb.1)
        (And.intro (fun h hne => by rw [gUpdateHead_other _ hne, gUpdateHead_other _ hne]) hb.2.2)
    | drop j x =>
      rw [fin1_eq_zero j] at hb
      refine And.intro hb.1 (And.intro (by rw [hb.2.1]) ?_)
      rw [gUpdateHead_self]
      exact hb.2.2
    | retrieve x => exact And.intro (by rw [hb.1]) hb.2
    | jump j x =>
      rw [fin1_eq_zero j] at hb
      refine And.intro (by rw [gUpdateHead_self]; exact hb.1)
        (And.intro (fun h hne => by rw [gUpdateHead_other _ hne, gUpdateHead_other _ hne]) hb.2.2)
  | posTest tst =>
    rw [hlbl] at hb
    exact And.intro ((embed1Test_eval i g uBg c1.heads c1.stack tst).mpr hb.1)
      (And.intro (by rw [hb.2.1]) hb.2.2)
  | negTest tst =>
    rw [hlbl] at hb
    exact And.intro (fun h => hb.1 ((embed1Test_eval i g uBg c1.heads c1.stack tst).mp h))
      (And.intro (by rw [hb.2.1]) hb.2.2)

/-- Halting lockstep for `embed1Head`: `GIsHalting G g c` implies
`GIsHalting (embed1Head i G) g (embed1Config i uBg c)`. -/
theorem embed1Head_halting_fwd {numSyms k : Nat} (i : Fin k) {G : GNPWA numSyms 1}
    (g : LabeledGraph numSyms) (uBg : Fin k -> Fin g.numNodes) {c : GConfig G g}
    (hh : GIsHalting G g c) : GIsHalting (embed1Head i G) g (embed1Config i uBg c) := by
  intro c2 hst
  cases hst with | intro ins hi =>
  cases List.mem_map.mp hi.1 with | intro a ha =>
  rw [<- ha.2] at hi
  have h1 : GStep G g c (GConfig.mk c2.state (fun _ => c2.heads i) c2.stack) := by
    refine Exists.intro a (And.intro ha.1 (And.intro hi.2.1 (And.intro hi.2.2.1 ?_)))
    have hb := hi.2.2.2
    dsimp only [embed1Instr, embed1Config] at hb
    have hHeadEq : c2.heads = gUpdateHead uBg i (c.heads (Fin.mk 0 (by decide))) ->
        (fun _ : Fin 1 => c2.heads i) = c.heads := fun h => funext fun j => by
      rw [fin1_eq_zero j]
      have hhi := congrFun h i
      rw [gUpdateHead_self] at hhi
      exact hhi
    cases hlbl : a.lbl with
    | op o =>
      rw [hlbl] at hb
      cases o with
      | stay => exact And.intro (hHeadEq hb.1) hb.2
      | inmove j s =>
        rw [fin1_eq_zero j]
        dsimp only [embed1Label, embed1Op] at hb
        rw [gUpdateHead_self] at hb
        exact And.intro hb.1 (And.intro (fun h hne => absurd (fin1_eq_zero h) hne) hb.2.2)
      | outmove j s =>
        rw [fin1_eq_zero j]
        dsimp only [embed1Label, embed1Op] at hb
        rw [gUpdateHead_self] at hb
        exact And.intro hb.1 (And.intro (fun h hne => absurd (fin1_eq_zero h) hne) hb.2.2)
      | drop j x =>
        rw [fin1_eq_zero j]
        dsimp only [embed1Label, embed1Op] at hb
        rw [gUpdateHead_self] at hb
        exact And.intro hb.1 (And.intro (hHeadEq hb.2.1) hb.2.2)
      | retrieve x => exact And.intro (hHeadEq hb.1) hb.2
      | jump j x =>
        rw [fin1_eq_zero j]
        dsimp only [embed1Label, embed1Op] at hb
        exact And.intro hb.1 (And.intro (fun h hne => absurd (fin1_eq_zero h) hne) hb.2.2)
    | posTest tst =>
      rw [hlbl] at hb
      exact And.intro ((embed1Test_eval i g uBg c.heads c.stack tst).mp hb.1)
        (And.intro (hHeadEq hb.2.1) hb.2.2)
    | negTest tst =>
      rw [hlbl] at hb
      exact And.intro (fun h => hb.1 ((embed1Test_eval i g uBg c.heads c.stack tst).mpr h))
        (And.intro (hHeadEq hb.2.1) hb.2.2)
  exact hh _ h1

end PNP.EngelfrietH07GuideOrderCore
