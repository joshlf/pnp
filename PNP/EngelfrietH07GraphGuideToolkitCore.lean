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
import PNP.EngelfrietH07GuideOrderCore

/-!
# Concrete Graph-Guide Order Toolkits for Searchable and `k`-Searchable Families

This module constructs the two concrete `GraphOrderToolkit` instances needed for Section 7
(Theorems 7.3 and 7.4) of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Main Components

1. **Shared Stack and Stratified-Guide Trace Helpers:**
   - Stack preservation lemmas (`gStackBounded_mono`, `gStackNodup_cons_of_bounded`,
     `gStackNodup_mapStack_append`, `gStackBounded_mapStack_append`) and lockstep trace
     properties for `gStratify` and `embed1Head`.
2. **No-Jump Searchable Toolkit (`searchableToolkit`, Theorem 7.3):**
   - Given any deterministic `1`-head `NoJumps` guide `G` on a graph family `F`, constructs
     `GraphOrderToolkit F k true` using `3 * G.numPebbles + 2` scratch pebbles: `gFindToPebble`
     (re-running `embed1Head i (gStratify G)` from the current head to locate any marked node),
     and two-phase `gSearchMoveHeadGuideSucc` computing the exact first-visit successor without
     head jumps.
3. **`k`-Searchable Jump Toolkit (`kSearchableJumpToolkit`, Theorem 7.4):**
   - Given any deterministic `k`-head guide `G` on `F` (`1 <= k`), constructs
     `GraphOrderToolkit F k false` using `2 * k + 2 * G.numPebbles` scratch pebbles: single-step
     `jump` primitives for `moveHeadToOrigin` / `moveHeadToPebble`, and two-phase
     `gJumpMoveHeadGuideSucc` detecting the unique next first-visited node across all `k` heads.
-/

set_option autoImplicit false

open PNP.EngelfrietH07TreeAndLogicCore
open PNP.EngelfrietH07PebbleBlockCore
open PNP.EngelfrietH07StratificationCore
open PNP.EngelfrietH07SearchableGraphCore
open PNP.EngelfrietH07SearchableFamiliesCore
open PNP.EngelfrietH07GraphBlockCore
open PNP.EngelfrietH07GuideOrderCore

namespace PNP.EngelfrietH07GraphGuideToolkitCore

/-! ## Section 1: Shared Stack and Stratified-Guide Trace Helpers -/

/-- Monotonicity of `GStackBounded` when enlarging the pebble bound. -/
theorem gStackBounded_mono {numSyms P : Nat} {g : LabeledGraph numSyms} {b1 b2 : Nat}
    (hle : b1 <= b2) {alpha : GPebStack g P} (hb : GStackBounded b1 alpha) :
    GStackBounded b2 alpha := fun p w hm =>
  Nat.lt_of_lt_of_le (hb p w hm) hle

/-- Pushing a pebble at or above `bound` onto a duplicate-free `bound`-bounded stack keeps `GStackNodup`. -/
theorem gStackNodup_cons_of_bounded {numSyms P : Nat} {g : LabeledGraph numSyms} {bound : Nat}
    {alpha : GPebStack g P} (hnd : GStackNodup alpha) (hb : GStackBounded bound alpha)
    {p : Fin P} (hp : bound <= p.val) (w : Fin g.numNodes) :
    GStackNodup (Prod.mk p w :: alpha) := by
  unfold GStackNodup
  simp only [List.map_cons, List.nodup_cons]
  exact And.intro (not_mem_fst_of_gStackBounded hb hp) hnd

/-- Pushing a pebble `< bound2` onto a `bound`-bounded stack (`bound <= bound2`) stays `bound2`-bounded. -/
theorem gStackBounded_cons {numSyms P : Nat} {g : LabeledGraph numSyms} {bound bound2 : Nat}
    (hle : bound <= bound2) {alpha : GPebStack g P} (hb : GStackBounded bound alpha)
    {p : Fin P} (hp : p.val < bound2) (w : Fin g.numNodes) :
    GStackBounded bound2 (Prod.mk p w :: alpha) := fun q v hm => by
  cases List.mem_cons.mp hm with
  | inl hh =>
    have hqp : q = p := (Prod.mk.inj hh).1
    rw [hqp]
    exact hp
  | inr ht => exact Nat.lt_of_lt_of_le (hb q v ht) hle

/-- `GStackNodup` preservation when prepending an injectively mapped stack above `bound`. -/
theorem gStackNodup_mapStack_append {numSyms P1 P2 : Nat} {g : LabeledGraph numSyms} {bound : Nat}
    {pebMap : Fin P1 -> Fin P2} (hinj : forall x y, pebMap x = pebMap y -> x = y)
    (hge : forall x : Fin P1, bound <= (pebMap x).val)
    {beta : GPebStack g P1} (hndB : GStackNodup beta)
    {alpha : GPebStack g P2} (hndA : GStackNodup alpha) (hbA : GStackBounded bound alpha) :
    GStackNodup (gMapStackPeb pebMap beta ++ alpha) := by
  induction beta with
  | nil => exact hndA
  | cons pr rest ih =>
    cases pr with | mk x w =>
    unfold GStackNodup at hndB |-
    simp only [List.map_cons, List.nodup_cons] at hndB
    unfold gMapStackPeb
    simp only [List.map_cons, List.cons_append, List.nodup_cons]
    refine And.intro (fun hm => ?_) (ih hndB.2)
    rw [List.map_append] at hm
    cases List.mem_append.mp hm with
    | inl hL =>
      cases List.mem_map.mp hL with | intro pr2 hpr2 =>
      cases List.mem_map.mp hpr2.1 with | intro pr3 hpr3 =>
      have hxEq : pr3.1 = x := hinj _ _ (by rw [<- hpr3.2] at hpr2; exact hpr2.2)
      exact hndB.1 (List.mem_map.mpr (Exists.intro pr3 (And.intro hpr3.1 hxEq)))
    | inr hR => exact not_mem_fst_of_gStackBounded hbA (hge x) hR

/-- `GStackBounded` preservation for `gMapStackPeb pebMap beta ++ alpha`. -/
theorem gStackBounded_mapStack_append {numSyms P1 P2 : Nat} {g : LabeledGraph numSyms} {bound2 : Nat}
    {pebMap : Fin P1 -> Fin P2} (hlt : forall x : Fin P1, (pebMap x).val < bound2)
    (beta : GPebStack g P1) {alpha : GPebStack g P2} (hbA : GStackBounded bound2 alpha) :
    GStackBounded bound2 (gMapStackPeb pebMap beta ++ alpha) := fun p w hm => by
  cases List.mem_append.mp hm with
  | inl hL =>
    cases List.mem_map.mp hL with | intro pr hpr =>
    have hp : p = pebMap pr.1 := (Prod.mk.inj hpr.2).1.symm
    rw [hp]
    exact hlt pr.1
  | inr hR => exact hbA p w hR

/-- Left membership lift into `gMapStackPeb pebMap beta ++ alpha`. -/
theorem mem_gMapStackPeb_append_left {numSyms P1 P2 : Nat} {g : LabeledGraph numSyms}
    (pebMap : Fin P1 -> Fin P2) {beta : GPebStack g P1} (alpha : GPebStack g P2)
    {x : Fin P1} {w : Fin g.numNodes} (hm : Membership.mem beta (Prod.mk x w)) :
    Membership.mem (gMapStackPeb pebMap beta ++ alpha) (Prod.mk (pebMap x) w) :=
  List.mem_append.mpr (Or.inl (List.mem_map.mpr (Exists.intro (Prod.mk x w) (And.intro hm rfl))))

/-- Right membership lift into `gMapStackPeb pebMap beta ++ alpha`. -/
theorem mem_gMapStackPeb_append_right {numSyms P1 P2 : Nat} {g : LabeledGraph numSyms}
    (pebMap : Fin P1 -> Fin P2) (beta : GPebStack g P1) {alpha : GPebStack g P2}
    {pr : Prod (Fin P2) (Fin g.numNodes)} (hm : Membership.mem alpha pr) :
    Membership.mem (gMapStackPeb pebMap beta ++ alpha) pr :=
  List.mem_append.mpr (Or.inr hm)

/-- Extensional equality of two `GConfig` values from equal fields. -/
theorem gConfig_ext {numSyms k : Nat} {M : GNPWA numSyms k} {g : LabeledGraph numSyms}
    {c1 c2 : GConfig M g} (hs : c1.state = c2.state) (hh : c1.heads = c2.heads)
    (hk : c1.stack = c2.stack) : c1 = c2 := by
  cases c1; cases c2
  dsimp only at hs hh hk
  subst hs; subst hh; subst hk
  rfl

/-- Canonical key list, `GStackNodup`, and `GStratOpsReady` hold at every step of `guideRun (gStratify M)`. -/
theorem stratGuideRun_invariants {numSyms k : Nat} (M : GNPWA numSyms k)
    (g : LabeledGraph numSyms) (origin : Fin g.numNodes) (t : Nat) :
    let c := guideRun (gStratify M) g origin t
    c.stack.map Prod.fst = canonKeys M.numPebbles
      (gStratDepth M.numStates M.numPebbles c.state) (gStratDepth_le M.numStates M.numPebbles c.state) /\
    GStackNodup c.stack /\
    GStratOpsReady (gStratify M) c.state c.stack := by
  have hk := gStratify_reachable_canon M g origin (guideRun_reach (gStratify M) g origin t)
  refine And.intro hk (And.intro ?_ (gStratify_opsReady_of_canon M _ _ hk))
  unfold GStackNodup
  rw [hk]
  exact canonKeys_nodup M.numPebbles _ _

/-- Lockstep trace invariants for `embed1Config i uBg (guideRun (gStratify G) g startNode t)`. -/
theorem embed1_stratGuideRun_props {numSyms k : Nat} (G : GNPWA numSyms 1) (i : Fin k)
    (g : LabeledGraph numSyms) (uBg : Fin k -> Fin g.numNodes) (startNode : Fin g.numNodes) :
    let S := gStratify G
    let E := embed1Head i S
    let tr1 := guideRun S g startNode
    let tr := fun t => embed1Config i uBg (tr1 t)
    (tr 0).state = S.init /\
    (tr 0).heads = gUpdateHead uBg i startNode /\
    (tr 0).stack = [] /\
    (forall t, Not (GIsHalting S g (tr1 t)) -> GStep E g (tr t) (tr (t + 1))) /\
    (forall t, GIsHalting S g (tr1 t) -> GIsHalting E g (tr t)) /\
    (forall t, GStratOpsReady E (tr t).state (tr t).stack) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ (And.intro ?_ ?_))))
  . intro t hnh
    exact embed1Head_step_fwd i g uBg (guideRun_step_of_not_halting (gStratify G) g startNode t hnh)
  . intro t hh
    exact embed1Head_halting_fwd i g uBg hh
  . intro t
    exact embed1Head_opsReady i (stratGuideRun_invariants G g startNode t).2.2

/-- If two canonical stacks of depth `d` are distinct, some slot `r < d` carries distinct nodes. -/
theorem exists_diff_of_canonKeys_ne {numSyms P : Nat} {g : LabeledGraph numSyms}
    {d : Nat} (hd : d <= P) {beta1 beta2 : GPebStack g P}
    (hk1 : beta1.map Prod.fst = canonKeys P d hd)
    (hk2 : beta2.map Prod.fst = canonKeys P d hd) (hne : Not (beta1 = beta2)) :
    Exists fun r : Nat => Exists fun hr : r < d =>
      Exists fun w1 : Fin g.numNodes => Exists fun w2 : Fin g.numNodes =>
        Membership.mem beta1 (Prod.mk (Fin.mk r (Nat.lt_of_lt_of_le hr hd)) w1) /\
        Membership.mem beta2 (Prod.mk (Fin.mk r (Nat.lt_of_lt_of_le hr hd)) w2) /\
        Not (w1 = w2) := by
  have hnd1 : GStackNodup beta1 := by unfold GStackNodup; rw [hk1]; exact canonKeys_nodup P d hd
  have hnd2 : GStackNodup beta2 := by unfold GStackNodup; rw [hk2]; exact canonKeys_nodup P d hd
  exact Classical.byContradiction fun hno =>
    hne (gStack_eq_of_canonKeys d hd beta1 beta2 hk1 hk2 (fun r hr => by
      cases gStack_mem_of_canonKeys d hd beta1 hk1 r hr with | intro w1 hw1 =>
      cases gStack_mem_of_canonKeys d hd beta2 hk2 r hr with | intro w2 hw2 =>
      have heq : w1 = w2 := Classical.byContradiction fun hneW =>
        hno (Exists.intro r (Exists.intro hr (Exists.intro w1 (Exists.intro w2
          (And.intro hw1 (And.intro hw2 hneW))))))
      rw [<- heq] at hw2
      exact Exists.intro w1 (And.intro hw1 hw2)))

/-- Test `.peb i targetPeb` on `gMapStackPeb pebMap beta ++ alpha` evaluates to `u i = w` when
`alpha` is duplicate-free, bounded by `bound`, `pebMap >= bound`, and `(targetPeb, w) in alpha`. -/
theorem gEvalTest_peb_append_iff {numSyms k P1 P2 : Nat} {g : LabeledGraph numSyms} {bound : Nat}
    {pebMap : Fin P1 -> Fin P2} (hge : forall x : Fin P1, bound <= (pebMap x).val)
    (beta : GPebStack g P1) {alpha : GPebStack g P2} (hnd : GStackNodup alpha)
    (hbnd : GStackBounded bound alpha) {targetPeb : Fin P2} {w : Fin g.numNodes}
    (ht : Membership.mem alpha (Prod.mk targetPeb w)) (u : Fin k -> Fin g.numNodes) (i : Fin k) :
    gEvalTest g u (gMapStackPeb pebMap beta ++ alpha) (.peb i targetPeb) <-> u i = w := by
  dsimp only [gEvalTest]
  rw [List.mem_append]
  constructor
  . intro h
    cases h with
    | inl hL =>
      cases List.mem_map.mp hL with | intro pr hpr =>
      have hp : targetPeb = pebMap pr.1 := (Prod.mk.inj hpr.2).1.symm
      have hlt := hbnd targetPeb w ht
      have hge' := hge pr.1
      rw [hp] at hlt
      omega
    | inr hR => exact (mem_gStack_iff_eq hnd ht).mp hR
  . intro heq
    rw [heq]
    exact Or.inr ht

/-- Execution of `gBlockAnd B0 B1` when `B0` exits `T` and `B1` exits `res`. -/
theorem gBlockAnd_reach_true {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) {u0 u1 u2 : Fin k -> Fin g.numNodes}
    {a0 a1 a2 : GPebStack g P} {res : Bool}
    (hr0 : GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitT u1 a1))
    (hr1 : GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1)
      (GConfig.mk (if res then B1.exitT else B1.exitF) u2 a2)) :
    GReach (gBlockAnd B0 B1).toGNPWA g (GConfig.mk (gBlockAnd B0 B1).entry u0 a0)
      (GConfig.mk (if res then (gBlockAnd B0 B1).exitT
        else (gBlockAnd B0 B1).exitF) u2 a2) :=
  gBlockBranch_reach_true (B2 := gBlockConst false) g hr0 hr1

/-- Execution of `gBlockAnd B0 B1` when `B0` exits `F`. -/
theorem gBlockAnd_reach_false {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) {u0 u1 : Fin k -> Fin g.numNodes}
    {a0 a1 : GPebStack g P}
    (hr0 : GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitF u1 a1)) :
    GReach (gBlockAnd B0 B1).toGNPWA g (GConfig.mk (gBlockAnd B0 B1).entry u0 a0)
      (GConfig.mk (gBlockAnd B0 B1).exitF u1 a1) :=
  gBlockBranch_reach_false (B1 := B1) (B2 := gBlockConst false) (res := false) g hr0 (RTC.refl _)

/-! ## Section 2: No-Jump Searchable Toolkit (`searchableToolkit`, Theorem 7.3) -/

/-- Move head `i` to the node marked by `targetPeb` by running `embed1Head i (gStratify G)` from
the current position of head `i` (using scratch pebbles `findPeb`), then unwinding `findPeb`. -/
def gFindToPebble {numSyms k P : Nat} (G : GNPWA numSyms 1) (i : Fin k)
    (findPeb : Fin G.numPebbles -> Fin P) (targetPeb : Fin P) : GBlock numSyms k P :=
  let S := gStratify G
  let E := embed1Head i S
  gRunGuide E findPeb false S.init
    (fun _ => gBlockTest (.peb i targetPeb))
    (fun q => gUnwindCanon findPeb (gStratDepth G.numStates G.numPebbles q)
      (gStratDepth_le G.numStates G.numPebbles q))
    (fun _ => gBlockConst false)

/-- `gFindToPebble` is `DetWF base` whenever `findPeb` lands at or above `base`. -/
theorem gFindToPebble_detWF {numSyms k P : Nat} (G : GNPWA numSyms 1) (i : Fin k)
    {findPeb : Fin G.numPebbles -> Fin P} {base : Nat}
    (hge : forall x : Fin G.numPebbles, base <= (findPeb x).val) (targetPeb : Fin P) :
    (gFindToPebble G i findPeb targetPeb).DetWF base :=
  gRunGuide_detWF (embed1Head i (gStratify G)) hge false (gStratify G).init
    (fun _ => gBlockTest_detWF (.peb i targetPeb) base)
    (fun _ => gUnwindCanon_detWF hge _ _)
    (fun _ => gBlockConst_detWF false base)

/-- `gFindToPebble` preserves `NoJumps` whenever `G.NoJumps`. -/
theorem gFindToPebble_noJumps {numSyms k P : Nat} {G : GNPWA numSyms 1} (hnj : G.NoJumps)
    (i : Fin k) (findPeb : Fin G.numPebbles -> Fin P) (targetPeb : Fin P) :
    (gFindToPebble G i findPeb targetPeb).NoJumps :=
  gRunGuide_noJumps (embed1Head_noJumps i (gStratify_noJumps hnj)) findPeb false (gStratify G).init
    (fun _ => gBlockTest_noJumps _)
    (fun _ => gUnwindCanon_noJumps findPeb _ _)
    (fun _ => gBlockConst_noJumps false)

/-- Execution specification of `gFindToPebble`: from any head tuple `u` and duplicate-free stack
`alpha` bounded below `findPeb` containing `(targetPeb, w)`, moves head `i` to `w` preserving
all other heads and `alpha`. -/
theorem gFindToPebble_reach {numSyms k P : Nat} {F : GraphFamily numSyms} {G : GNPWA numSyms 1}
    (hguide : IsGuideOn G F) (i : Fin k) {findBase : Nat}
    {findPeb : Fin G.numPebbles -> Fin P}
    (hinj : forall x y, findPeb x = findPeb y -> x = y)
    (hge : forall x : Fin G.numPebbles, findBase <= (findPeb x).val)
    (targetPeb : Fin P) {g : LabeledGraph numSyms} (hg : F g)
    (u : Fin k -> Fin g.numNodes) (w : Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha) (hbnd : GStackBounded findBase alpha)
    (ht : Membership.mem alpha (Prod.mk targetPeb w)) :
    GReach (gFindToPebble G i findPeb targetPeb).toGNPWA g
      (GConfig.mk (gFindToPebble G i findPeb targetPeb).entry u alpha)
      (GConfig.mk (gFindToPebble G i findPeb targetPeb).exitT (gUpdateHead u i w) alpha) := by
  let S := gStratify G
  let E := embed1Head i S
  have hSguide : IsGuideOn S F := gStratify_isGuideOn hguide
  have hSdet : S.IsDet := hSguide.1
  have hEdet : E.IsDet := embed1Head_isDet i hSdet
  have hgu := hSguide.2 g hg (u i)
  let tr1 := guideRun S g (u i)
  let tr := fun t => embed1Config i u (tr1 t)
  have hprops := embed1_stratGuideRun_props G i g u (u i)
  let tHit := firstVisitStep hSdet g (u i) hgu.2 w
  have htSpec := firstVisitStep_spec hSdet g (u i) hgu.2 w
  have htLeT : tHit <= guideHaltTime hSdet g (u i) hgu.1 :=
    firstVisitStep_le_haltTime hSdet g (u i) hgu.1 hgu.2 w
  have hTspec := guideHaltTime_spec hSdet g (u i) hgu.1
  have hhitHead : (tr1 tHit).heads (Fin.mk 0 (by decide)) = w := by
    cases htSpec.1 with | intro j hj =>
      rw [fin1_eq_zero j] at hj
      exact hj
  have hrun := gRunGuide_reach_check_hit (M := embed1Head i (gStratify G)) hEdet
    (base := findBase) (pebMap := findPeb)
    hinj hge (fun _ => gBlockTest (.peb i targetPeb))
    (fun q => gUnwindCanon findPeb (gStratDepth G.numStates G.numPebbles q)
      (gStratDepth_le G.numStates G.numPebbles q))
    (fun _ => gBlockConst false) g alpha hbnd tr 0 tHit (Nat.zero_le tHit)
    (fun t _ hlt => hprops.2.2.2.1 t (hTspec.2 t (Nat.lt_of_lt_of_le hlt htLeT)))
    (fun t _ _ => hprops.2.2.2.2.2 t)
    (fun t _ hlt => gBlockTest_reach_false (.peb i targetPeb) g (tr t).heads _ (fun hev => by
      have hEq := (gEvalTest_peb_append_iff hge (tr t).stack hnd hbnd ht (tr t).heads i).mp hev
      dsimp only [tr, embed1Config] at hEq
      rw [gUpdateHead_self] at hEq
      exact htSpec.2 t hlt (Fin.mk 0 (by decide)) hEq))
    (uHit := (tr tHit).heads) (uOut := gUpdateHead u i w) (alphaOut := alpha) (res := true)
    (gBlockTest_reach_true (.peb i targetPeb) g (tr tHit).heads _
      ((gEvalTest_peb_append_iff hge (tr tHit).stack hnd hbnd ht (tr tHit).heads i).mpr (by
        dsimp only [tr, embed1Config]
        rw [gUpdateHead_self]
        exact hhitHead)))
    (by
      have hhd : (tr tHit).heads = gUpdateHead u i w := by
        dsimp only [tr, embed1Config]
        rw [hhitHead]
      rw [hhd]
      exact gUnwindCanon_reach findPeb g (gUpdateHead u i w) alpha
        (gStratDepth G.numStates G.numPebbles (tr tHit).state)
        (gStratDepth_le G.numStates G.numPebbles (tr tHit).state)
        (tr tHit).stack (stratGuideRun_invariants G g (u i) tHit).1)
  have htr0H : (tr 0).heads = u := by
    rw [hprops.2.1]
    exact gUpdateHead_id u i
  dsimp only at hrun
  rw [htr0H] at hrun
  exact hrun

/-- Check whether `copyPeb r` coincides with `origPeb r` for every `r < d` (moving only head `i`
via `gFindToPebble`). -/
def gSearchCheckStackEq {numSyms k P : Nat} (G : GNPWA numSyms 1) (i : Fin k)
    (origPeb copyPeb findPeb : Fin G.numPebbles -> Fin P) :
    (d : Nat) -> d <= G.numPebbles -> GBlock numSyms k P
  | 0, _ => gBlockConst true
  | d + 1, hd =>
    let idx : Fin G.numPebbles := Fin.mk d hd
    gBlockAnd
      (gBlockAnd (gFindToPebble G i findPeb (copyPeb idx)) (gBlockTest (.peb i (origPeb idx))))
      (gSearchCheckStackEq G i origPeb copyPeb findPeb d (Nat.le_of_succ_le hd))

/-- `gSearchCheckStackEq` is `DetWF base` when `findPeb >= base`. -/
theorem gSearchCheckStackEq_detWF {numSyms k P : Nat} (G : GNPWA numSyms 1) (i : Fin k)
    (origPeb copyPeb : Fin G.numPebbles -> Fin P) {findPeb : Fin G.numPebbles -> Fin P}
    {base : Nat} (hge : forall x : Fin G.numPebbles, base <= (findPeb x).val) :
    forall (d : Nat) (hd : d <= G.numPebbles),
      (gSearchCheckStackEq G i origPeb copyPeb findPeb d hd).DetWF base
  | 0, _ => gBlockConst_detWF true base
  | d + 1, hd =>
    gBlockAnd_detWF
      (gBlockAnd_detWF (gFindToPebble_detWF G i hge _) (gBlockTest_detWF _ base))
      (gSearchCheckStackEq_detWF G i origPeb copyPeb hge d (Nat.le_of_succ_le hd))

/-- `gSearchCheckStackEq` preserves `NoJumps` whenever `G.NoJumps`. -/
theorem gSearchCheckStackEq_noJumps {numSyms k P : Nat} {G : GNPWA numSyms 1} (hnj : G.NoJumps)
    (i : Fin k) (origPeb copyPeb findPeb : Fin G.numPebbles -> Fin P) :
    forall (d : Nat) (hd : d <= G.numPebbles),
      (gSearchCheckStackEq G i origPeb copyPeb findPeb d hd).NoJumps
  | 0, _ => gBlockConst_noJumps true
  | d + 1, hd =>
    gBlockAnd_noJumps
      (gBlockAnd_noJumps (gFindToPebble_noJumps hnj i findPeb _) (gBlockTest_noJumps _))
      (gSearchCheckStackEq_noJumps hnj i origPeb copyPeb findPeb d (Nat.le_of_succ_le hd))

/-- Execution of `gSearchCheckStackEq` when all slots `r < d` agree between `copyPeb` and `origPeb`. -/
theorem gSearchCheckStackEq_reach_eq {numSyms k P : Nat} {F : GraphFamily numSyms}
    {G : GNPWA numSyms 1} (hguide : IsGuideOn G F) (i : Fin k) {findBase : Nat}
    (origPeb copyPeb : Fin G.numPebbles -> Fin P) {findPeb : Fin G.numPebbles -> Fin P}
    (hinjF : forall x y, findPeb x = findPeb y -> x = y)
    (hgeF : forall x : Fin G.numPebbles, findBase <= (findPeb x).val)
    {g : LabeledGraph numSyms} (hg : F g) (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha) (hbnd : GStackBounded findBase alpha) :
    forall (d : Nat) (hd : d <= G.numPebbles),
      (forall (r : Nat) (hr : r < d), Exists fun w : Fin g.numNodes =>
        Membership.mem alpha (Prod.mk (copyPeb (Fin.mk r (Nat.lt_of_lt_of_le hr hd))) w) /\
        Membership.mem alpha (Prod.mk (origPeb (Fin.mk r (Nat.lt_of_lt_of_le hr hd))) w)) ->
      forall wCur : Fin g.numNodes, Exists fun wOut : Fin g.numNodes =>
        GReach (gSearchCheckStackEq G i origPeb copyPeb findPeb d hd).toGNPWA g
          (GConfig.mk (gSearchCheckStackEq G i origPeb copyPeb findPeb d hd).entry
            (gUpdateHead u i wCur) alpha)
          (GConfig.mk (gSearchCheckStackEq G i origPeb copyPeb findPeb d hd).exitT
            (gUpdateHead u i wOut) alpha)
  | 0, _, _, wCur => Exists.intro wCur (RTC.refl _)
  | d + 1, hd, hall, wCur => by
    cases hall d (Nat.lt_succ_self d) with | intro wd hwd =>
    have hfind := gFindToPebble_reach hguide i hinjF hgeF (copyPeb (Fin.mk d hd)) hg
      (gUpdateHead u i wCur) wd alpha hnd hbnd hwd.1
    rw [gUpdateHead_twice] at hfind
    have htst := gBlockTest_reach_true (.peb i (origPeb (Fin.mk d hd))) g (gUpdateHead u i wd) alpha
      (by dsimp only [gEvalTest]; rw [gUpdateHead_self]; exact hwd.2)
    have hstep := gBlockAnd_reach_true (res := true) g hfind htst
    cases gSearchCheckStackEq_reach_eq hguide i origPeb copyPeb hinjF hgeF hg u alpha hnd hbnd
        d (Nat.le_of_succ_le hd) (fun r hr => hall r (Nat.lt_succ_of_lt hr)) wd with
    | intro wOut hwOut =>
      exact Exists.intro wOut (gBlockAnd_reach_true (res := true) g hstep hwOut)

/-- Execution of `gSearchCheckStackEq` when some slot `r < d` disagrees between `copyPeb` and `origPeb`. -/
theorem gSearchCheckStackEq_reach_ne {numSyms k P : Nat} {F : GraphFamily numSyms}
    {G : GNPWA numSyms 1} (hguide : IsGuideOn G F) (i : Fin k) {findBase : Nat}
    (origPeb copyPeb : Fin G.numPebbles -> Fin P) {findPeb : Fin G.numPebbles -> Fin P}
    (hinjF : forall x y, findPeb x = findPeb y -> x = y)
    (hgeF : forall x : Fin G.numPebbles, findBase <= (findPeb x).val)
    {g : LabeledGraph numSyms} (hg : F g) (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha) (hbnd : GStackBounded findBase alpha) :
    forall (d : Nat) (hd : d <= G.numPebbles),
      (forall (r : Nat) (hr : r < d),
        (Exists fun w1 => Membership.mem alpha (Prod.mk (copyPeb (Fin.mk r (Nat.lt_of_lt_of_le hr hd))) w1)) /\
        (Exists fun w2 => Membership.mem alpha (Prod.mk (origPeb (Fin.mk r (Nat.lt_of_lt_of_le hr hd))) w2))) ->
      (Exists fun r : Nat => Exists fun hr : r < d =>
        Exists fun w1 : Fin g.numNodes => Exists fun w2 : Fin g.numNodes =>
          Membership.mem alpha (Prod.mk (copyPeb (Fin.mk r (Nat.lt_of_lt_of_le hr hd))) w1) /\
          Membership.mem alpha (Prod.mk (origPeb (Fin.mk r (Nat.lt_of_lt_of_le hr hd))) w2) /\
          Not (w1 = w2)) ->
      forall wCur : Fin g.numNodes, Exists fun wOut : Fin g.numNodes =>
        GReach (gSearchCheckStackEq G i origPeb copyPeb findPeb d hd).toGNPWA g
          (GConfig.mk (gSearchCheckStackEq G i origPeb copyPeb findPeb d hd).entry
            (gUpdateHead u i wCur) alpha)
          (GConfig.mk (gSearchCheckStackEq G i origPeb copyPeb findPeb d hd).exitF
            (gUpdateHead u i wOut) alpha)
  | 0, _, _, hex, _ => by
    cases hex with | intro r hr => cases hr with | intro hlt _ => exact absurd hlt (Nat.not_lt_zero _)
  | d + 1, hd, hpres, hex, wCur => by
    cases (hpres d (Nat.lt_succ_self d)).1 with | intro wd1 hwd1 =>
    cases (hpres d (Nat.lt_succ_self d)).2 with | intro wd2 hwd2 =>
    have hfind := gFindToPebble_reach hguide i hinjF hgeF (copyPeb (Fin.mk d hd)) hg
      (gUpdateHead u i wCur) wd1 alpha hnd hbnd hwd1
    rw [gUpdateHead_twice] at hfind
    by_cases hEq : wd1 = wd2
    . subst hEq
      have htst := gBlockTest_reach_true (.peb i (origPeb (Fin.mk d hd))) g (gUpdateHead u i wd1) alpha
        (by dsimp only [gEvalTest]; rw [gUpdateHead_self]; exact hwd2)
      have hstep := gBlockAnd_reach_true (res := true) g hfind htst
      have hex' : Exists fun r : Nat => Exists fun hr : r < d =>
          Exists fun w1 : Fin g.numNodes => Exists fun w2 : Fin g.numNodes =>
            Membership.mem alpha (Prod.mk (copyPeb (Fin.mk r (Nat.lt_of_lt_of_le hr (Nat.le_of_succ_le hd)))) w1) /\
            Membership.mem alpha (Prod.mk (origPeb (Fin.mk r (Nat.lt_of_lt_of_le hr (Nat.le_of_succ_le hd)))) w2) /\
            Not (w1 = w2) := by
        cases hex with | intro r hr => cases hr with | intro hlt hw =>
        cases hw with | intro w1 hw1 => cases hw1 with | intro w2 hw2 =>
        by_cases hrd : r = d
        . subst hrd
          have h1 : w1 = wd1 := (mem_gStack_iff_eq hnd hwd1).mp hw2.1
          have h2 : w2 = wd1 := (mem_gStack_iff_eq hnd hwd2).mp hw2.2.1
          exact False.elim (hw2.2.2 (h1.trans h2.symm))
        . exact Exists.intro r (Exists.intro (by omega) (Exists.intro w1 (Exists.intro w2 hw2)))
      cases gSearchCheckStackEq_reach_ne hguide i origPeb copyPeb hinjF hgeF hg u alpha hnd hbnd
          d (Nat.le_of_succ_le hd) (fun r hr => hpres r (Nat.lt_succ_of_lt hr)) hex' wd1 with
      | intro wOut hwOut =>
        exact Exists.intro wOut (gBlockAnd_reach_true (res := false) g hstep hwOut)
    . have htst := gBlockTest_reach_false (.peb i (origPeb (Fin.mk d hd))) g (gUpdateHead u i wd1) alpha
        (fun hm => by
          dsimp only [gEvalTest] at hm
          rw [gUpdateHead_self] at hm
          exact hEq ((mem_gStack_iff_eq hnd hwd2).mp hm))
      have hstep := gBlockAnd_reach_true (res := false) g hfind htst
      exact Exists.intro wd1 (gBlockAnd_reach_false g hstep)

/-- Handler run when the copy guide `G_copy` reaches `candMark` at state `q2` while checking
whether the primary guide's current state `qTarget` is the first visit to `candMark`. -/
def gSearchCopyOnHit {numSyms k P : Nat} (G : GNPWA numSyms 1) (i : Fin k)
    (origPeb copyPeb findPeb : Fin G.numPebbles -> Fin P) (candMark : Fin P)
    (qTarget q2 : Fin (gStratify G).numStates) : GBlock numSyms k P :=
  let d2 := gStratDepth G.numStates G.numPebbles q2
  let hd2 := gStratDepth_le G.numStates G.numPebbles q2
  let unwindAndPop := gBlockAnd (gUnwindCanon copyPeb d2 hd2) (gBlockOp (.retrieve candMark))
  let cleanup := gBlockAnd (gFindToPebble G i findPeb candMark) unwindAndPop
  match q2.val == qTarget.val with
  | true =>
    gBlockBranch (gSearchCheckStackEq G i origPeb copyPeb findPeb d2 hd2) cleanup (gBlockNeg cleanup)
  | false =>
    gBlockNeg unwindAndPop

/-- `gSearchCopyOnHit` is `DetWF base`. -/
theorem gSearchCopyOnHit_detWF {numSyms k P : Nat} (G : GNPWA numSyms 1) (i : Fin k)
    (origPeb : Fin G.numPebbles -> Fin P) {copyPeb findPeb : Fin G.numPebbles -> Fin P}
    {candMark : Fin P} {base : Nat}
    (hgeC : forall x : Fin G.numPebbles, base <= (copyPeb x).val)
    (hgeF : forall x : Fin G.numPebbles, base <= (findPeb x).val)
    (hgeM : base <= candMark.val)
    (qTarget q2 : Fin (gStratify G).numStates) :
    (gSearchCopyOnHit G i origPeb copyPeb findPeb candMark qTarget q2).DetWF base := by
  unfold gSearchCopyOnHit
  dsimp only
  cases (q2.val == qTarget.val) with
  | true =>
    have huw : (gBlockAnd (gUnwindCanon (numSyms := numSyms) (k := k) copyPeb
        (gStratDepth G.numStates G.numPebbles q2) (gStratDepth_le G.numStates G.numPebbles q2))
        (gBlockOp (.retrieve candMark))).DetWF base :=
      gBlockAnd_detWF (gUnwindCanon_detWF hgeC _ _) (gBlockOp_detWF (.retrieve candMark) base hgeM)
    have hcl := gBlockAnd_detWF (gFindToPebble_detWF G i hgeF candMark) huw
    exact gBlockBranch_detWF (gSearchCheckStackEq_detWF G i origPeb copyPeb hgeF _ _) hcl
      (gBlockNeg_detWF hcl)
  | false =>
    exact gBlockNeg_detWF (gBlockAnd_detWF (gUnwindCanon_detWF hgeC _ _)
      (gBlockOp_detWF (.retrieve candMark) base hgeM))

/-- `gSearchCopyOnHit` preserves `NoJumps`. -/
theorem gSearchCopyOnHit_noJumps {numSyms k P : Nat} {G : GNPWA numSyms 1} (hnj : G.NoJumps)
    (i : Fin k) (origPeb copyPeb findPeb : Fin G.numPebbles -> Fin P) (candMark : Fin P)
    (qTarget q2 : Fin (gStratify G).numStates) :
    (gSearchCopyOnHit G i origPeb copyPeb findPeb candMark qTarget q2).NoJumps := by
  unfold gSearchCopyOnHit
  dsimp only
  cases (q2.val == qTarget.val) with
  | true =>
    have huw : (gBlockAnd (gUnwindCanon (numSyms := numSyms) (k := k) copyPeb
        (gStratDepth G.numStates G.numPebbles q2) (gStratDepth_le G.numStates G.numPebbles q2))
        (gBlockOp (.retrieve candMark))).NoJumps :=
      gBlockAnd_noJumps (gUnwindCanon_noJumps copyPeb _ _) (gBlockOp_noJumps (o := .retrieve candMark) trivial)
    have hcl := gBlockAnd_noJumps (gFindToPebble_noJumps hnj i findPeb candMark) huw
    exact gBlockBranch_noJumps (gSearchCheckStackEq_noJumps hnj i origPeb copyPeb findPeb _ _) hcl
      (gBlockNeg_noJumps hcl)
  | false =>
    exact gBlockNeg_noJumps (gBlockAnd_noJumps (gUnwindCanon_noJumps copyPeb _ _)
      (gBlockOp_noJumps (o := .retrieve candMark) trivial))

/-- First-visit predicate block `Bcheck2` for Phase 2 of `searchableToolkit`: tests whether the
current step `(qTarget, v, betaOrig)` of `G_orig` is the first visit to `v`, restoring `(u', alphaOrig)`. -/
def gSearchFirstVisitCheck {numSyms k P : Nat} (G : GNPWA numSyms 1) (i : Fin k)
    (originPeb candMark : Fin P) (origPeb copyPeb findPeb : Fin G.numPebbles -> Fin P)
    (qTarget : Fin (gStratify G).numStates) : GBlock numSyms k P :=
  let S := gStratify G
  let E := embed1Head i S
  gBlockAnd (gBlockOp (.drop i candMark))
    (gBlockAnd (gFindToPebble G i findPeb originPeb)
      (gRunGuide E copyPeb false S.init
        (fun _ => gBlockTest (.peb i candMark))
        (gSearchCopyOnHit G i origPeb copyPeb findPeb candMark qTarget)
        (fun _ => gBlockConst false)))

/-- `gSearchFirstVisitCheck` is `DetWF base`. -/
theorem gSearchFirstVisitCheck_detWF {numSyms k P : Nat} (G : GNPWA numSyms 1) (i : Fin k)
    (originPeb : Fin P) {candMark : Fin P} (origPeb : Fin G.numPebbles -> Fin P)
    {copyPeb findPeb : Fin G.numPebbles -> Fin P} {base : Nat}
    (hgeM : base <= candMark.val)
    (hgeC : forall x : Fin G.numPebbles, base <= (copyPeb x).val)
    (hgeF : forall x : Fin G.numPebbles, base <= (findPeb x).val)
    (qTarget : Fin (gStratify G).numStates) :
    (gSearchFirstVisitCheck G i originPeb candMark origPeb copyPeb findPeb qTarget).DetWF base :=
  gBlockAnd_detWF (gBlockOp_detWF (.drop i candMark) base hgeM)
    (gBlockAnd_detWF (gFindToPebble_detWF G i hgeF originPeb)
      (gRunGuide_detWF (embed1Head i (gStratify G)) hgeC false (gStratify G).init
        (fun _ => gBlockTest_detWF (.peb i candMark) base)
        (fun q2 => gSearchCopyOnHit_detWF G i origPeb hgeC hgeF hgeM qTarget q2)
        (fun _ => gBlockConst_detWF false base)))

/-- `gSearchFirstVisitCheck` preserves `NoJumps`. -/
theorem gSearchFirstVisitCheck_noJumps {numSyms k P : Nat} {G : GNPWA numSyms 1} (hnj : G.NoJumps)
    (i : Fin k) (originPeb candMark : Fin P) (origPeb copyPeb findPeb : Fin G.numPebbles -> Fin P)
    (qTarget : Fin (gStratify G).numStates) :
    (gSearchFirstVisitCheck G i originPeb candMark origPeb copyPeb findPeb qTarget).NoJumps :=
  gBlockAnd_noJumps (gBlockOp_noJumps (o := .drop i candMark) trivial)
    (gBlockAnd_noJumps (gFindToPebble_noJumps hnj i findPeb originPeb)
      (gRunGuide_noJumps (embed1Head_noJumps i (gStratify_noJumps hnj)) copyPeb false (gStratify G).init
        (fun _ => gBlockTest_noJumps _)
        (fun q2 => gSearchCopyOnHit_noJumps hnj i origPeb copyPeb findPeb candMark qTarget q2)
        (fun _ => gBlockConst_noJumps false)))

/-- Exact specification of `gSearchFirstVisitCheck` at any step `t' <= guideHaltTime` of
`guideRun (gStratify G) g origin`: exits `T` iff `t' = firstVisitStep v`, restoring `(u', alphaOrig)`. -/
theorem gSearchFirstVisitCheck_reach {numSyms k P : Nat} {F : GraphFamily numSyms}
    {G : GNPWA numSyms 1} (hguide : IsGuideOn G F) (i : Fin k)
    {bOrig bCand bFind : Nat} (hbCF : bCand <= bFind)
    (originPeb candMark : Fin P)
    (origPeb copyPeb findPeb : Fin G.numPebbles -> Fin P)
    (hinjO : forall x y, origPeb x = origPeb y -> x = y)
    (hinjC : forall x y, copyPeb x = copyPeb y -> x = y)
    (hinjF : forall x y, findPeb x = findPeb y -> x = y)
    (hgeO : forall x : Fin G.numPebbles, bOrig <= (origPeb x).val)
    (hltO : forall x : Fin G.numPebbles, (origPeb x).val < candMark.val)
    (hleCM : bOrig <= candMark.val) (hltCM : candMark.val < bCand)
    (hgeC : forall x : Fin G.numPebbles, bCand <= (copyPeb x).val)
    (hltC : forall x : Fin G.numPebbles, (copyPeb x).val < bFind)
    (hgeF : forall x : Fin G.numPebbles, bFind <= (findPeb x).val)
    {g : LabeledGraph numSyms} (hg : F g) (origin : Fin g.numNodes)
    (u : Fin k -> Fin g.numNodes) (alpha1 : GPebStack g P)
    (hnd1 : GStackNodup alpha1) (hbnd1 : GStackBounded bOrig alpha1)
    (horig : Membership.mem alpha1 (Prod.mk originPeb origin))
    (t' : Nat)
    (hleT : t' <= guideHaltTime (gStratify_isGuideOn hguide).1 g origin
      ((gStratify_isGuideOn hguide).2 g hg origin).1) :
    let S := gStratify G
    let hSguide := gStratify_isGuideOn hguide
    let tr1 := guideRun S g origin
    let tr := fun t => embed1Config i u (tr1 t)
    let v := (tr1 t').heads (Fin.mk 0 (by decide))
    let fvs := firstVisitStep hSguide.1 g origin (hSguide.2 g hg origin).2 v
    let B := gSearchFirstVisitCheck G i originPeb candMark origPeb copyPeb findPeb (tr1 t').state
    let alphaOrig := gMapStackPeb origPeb (tr1 t').stack ++ alpha1
    (t' = fvs ->
      GReach B.toGNPWA g (GConfig.mk B.entry (tr t').heads alphaOrig)
        (GConfig.mk B.exitT (tr t').heads alphaOrig)) /\
    (Not (t' = fvs) ->
      GReach B.toGNPWA g (GConfig.mk B.entry (tr t').heads alphaOrig)
        (GConfig.mk B.exitF (tr t').heads alphaOrig)) := by
  let S := gStratify G
  let E := embed1Head i S
  have hSguide : IsGuideOn S F := gStratify_isGuideOn hguide
  have hSdet : S.IsDet := hSguide.1
  have hEdet : E.IsDet := embed1Head_isDet i hSdet
  have hgo := hSguide.2 g hg origin
  let tr1 := guideRun S g origin
  let tr := fun t => embed1Config i u (tr1 t)
  have hprops := embed1_stratGuideRun_props G i g u origin
  have hinv' := stratGuideRun_invariants G g origin t'
  let v := (tr1 t').heads (Fin.mk 0 (by decide))
  let t2 := firstVisitStep hSdet g origin hgo.2 v
  have ht2Spec := firstVisitStep_spec hSdet g origin hgo.2 v
  have ht2LeT : t2 <= guideHaltTime hSdet g origin hgo.1 :=
    firstVisitStep_le_haltTime hSdet g origin hgo.1 hgo.2 v
  have hTspec := guideHaltTime_spec hSdet g origin hgo.1
  have ht2Head : (tr1 t2).heads (Fin.mk 0 (by decide)) = v := by
    cases ht2Spec.1 with | intro j hj =>
      rw [fin1_eq_zero j] at hj
      exact hj
  have hinv2 := stratGuideRun_invariants G g origin t2
  let alphaOrig := gMapStackPeb origPeb (tr1 t').stack ++ alpha1
  have hndOrig : GStackNodup alphaOrig :=
    gStackNodup_mapStack_append hinjO hgeO hinv'.2.1 hnd1 hbnd1
  have hbndOrigM : GStackBounded candMark.val alphaOrig :=
    gStackBounded_mapStack_append hltO (tr1 t').stack (gStackBounded_mono hleCM hbnd1)
  let alphaCand := Prod.mk candMark v :: alphaOrig
  have hndCand : GStackNodup alphaCand :=
    gStackNodup_cons_of_bounded hndOrig hbndOrigM (Nat.le_refl _) v
  have hbndCand : GStackBounded bCand alphaCand :=
    gStackBounded_cons (Nat.le_of_lt hltCM) hbndOrigM hltCM v
  have htrHead : (tr t').heads = gUpdateHead u i v := rfl
  have hdrop : GReach (gBlockOp (numSyms := numSyms) (.drop i candMark)).toGNPWA g
      (GConfig.mk (gBlockOp (numSyms := numSyms) (.drop i candMark)).entry (tr t').heads alphaOrig)
      (GConfig.mk (gBlockOp (numSyms := numSyms) (.drop i candMark)).exitT (tr t').heads alphaCand) := by
    have h := gBlockOp_reach_drop i candMark g (tr t').heads alphaOrig
      (not_mem_fst_of_gStackBounded hbndOrigM (Nat.le_refl _))
    dsimp only [tr, embed1Config] at h |-
    rw [gUpdateHead_self] at h
    exact h
  have hfindOrig : GReach (gFindToPebble G i findPeb originPeb).toGNPWA g
      (GConfig.mk (gFindToPebble G i findPeb originPeb).entry (tr t').heads alphaCand)
      (GConfig.mk (gFindToPebble G i findPeb originPeb).exitT (tr 0).heads alphaCand) := by
    have h := gFindToPebble_reach hguide i hinjF hgeF originPeb hg (tr t').heads origin alphaCand
      hndCand (gStackBounded_mono hbCF hbndCand)
      (List.Mem.tail _ (mem_gMapStackPeb_append_right origPeb _ horig))
    have hEq : gUpdateHead (tr t').heads i origin = (tr 0).heads := by
      dsimp only [tr, embed1Config]
      exact gUpdateHead_twice u i v origin
    rw [hEq] at h
    exact h
  let alphaCopy := gMapStackPeb copyPeb (tr1 t2).stack ++ alphaCand
  have hndCopy : GStackNodup alphaCopy :=
    gStackNodup_mapStack_append hinjC hgeC hinv2.2.1 hndCand hbndCand
  have hbndCopy : GStackBounded bFind alphaCopy :=
    gStackBounded_mapStack_append hltC (tr1 t2).stack (gStackBounded_mono hbCF hbndCand)
  have htr2Eq : (tr t2).heads = (tr t').heads := by
    dsimp only [tr, embed1Config]
    rw [ht2Head]
  have hcopyRun : forall (res : Bool),
      GReach (gSearchCopyOnHit G i origPeb copyPeb findPeb candMark (tr1 t').state (tr1 t2).state).toGNPWA g
        (GConfig.mk (gSearchCopyOnHit G i origPeb copyPeb findPeb candMark (tr1 t').state (tr1 t2).state).entry
          (tr t').heads alphaCopy)
        (GConfig.mk (if res then
            (gSearchCopyOnHit G i origPeb copyPeb findPeb candMark (tr1 t').state (tr1 t2).state).exitT
          else
            (gSearchCopyOnHit G i origPeb copyPeb findPeb candMark (tr1 t').state (tr1 t2).state).exitF)
          (tr t').heads alphaOrig) ->
      GReach (gSearchFirstVisitCheck G i originPeb candMark origPeb copyPeb findPeb (tr1 t').state).toGNPWA g
        (GConfig.mk (gSearchFirstVisitCheck G i originPeb candMark origPeb copyPeb findPeb (tr1 t').state).entry
          (tr t').heads alphaOrig)
        (GConfig.mk (if res then
            (gSearchFirstVisitCheck G i originPeb candMark origPeb copyPeb findPeb (tr1 t').state).exitT
          else
            (gSearchFirstVisitCheck G i originPeb candMark origPeb copyPeb findPeb (tr1 t').state).exitF)
          (tr t').heads alphaOrig) := fun res honHit => by
    have hgr := gRunGuide_reach_check_hit (M := embed1Head i (gStratify G)) hEdet
      (base := bCand) (pebMap := copyPeb)
      hinjC hgeC (fun _ => gBlockTest (.peb i candMark))
      (gSearchCopyOnHit G i origPeb copyPeb findPeb candMark (tr1 t').state)
      (fun _ => gBlockConst false) g alphaCand hbndCand tr 0 t2 (Nat.zero_le t2)
      (fun t _ hlt => hprops.2.2.2.1 t (hTspec.2 t (Nat.lt_of_lt_of_le hlt ht2LeT)))
      (fun t _ _ => hprops.2.2.2.2.2 t)
      (fun t _ hlt => gBlockTest_reach_false (.peb i candMark) g (tr t).heads _ (fun hev => by
        have hEq := (gEvalTest_peb_append_iff hgeC (tr t).stack hndCand hbndCand
          (List.Mem.head _) (tr t).heads i).mp hev
        dsimp only [tr, embed1Config] at hEq
        rw [gUpdateHead_self] at hEq
        exact ht2Spec.2 t hlt (Fin.mk 0 (by decide)) hEq))
      (uHit := (tr t').heads) (uOut := (tr t').heads) (alphaOut := alphaOrig) (res := res)
      (by
        rw [<- htr2Eq]
        exact gBlockTest_reach_true (.peb i candMark) g (tr t2).heads _
          ((gEvalTest_peb_append_iff hgeC (tr t2).stack hndCand hbndCand
            (List.Mem.head _) (tr t2).heads i).mpr (by
            dsimp only [tr, embed1Config]
            rw [gUpdateHead_self]
            exact ht2Head)))
      honHit
    dsimp only at hgr
    exact gBlockAnd_reach_true (res := res) g hdrop
      (gBlockAnd_reach_true (res := res) g hfindOrig hgr)
  have hcleanup : forall wOut : Fin g.numNodes,
      let d2 := gStratDepth G.numStates G.numPebbles (tr1 t2).state
      let hd2 := gStratDepth_le G.numStates G.numPebbles (tr1 t2).state
      let unwindAndPop := gBlockAnd (gUnwindCanon (numSyms := numSyms) (k := k) copyPeb d2 hd2)
        (gBlockOp (.retrieve candMark))
      let cleanup := gBlockAnd (gFindToPebble G i findPeb candMark) unwindAndPop
      GReach cleanup.toGNPWA g (GConfig.mk cleanup.entry (gUpdateHead u i wOut) alphaCopy)
        (GConfig.mk cleanup.exitT (tr t').heads alphaOrig) := fun wOut => by
    have hfc := gFindToPebble_reach hguide i hinjF hgeF candMark hg (gUpdateHead u i wOut) v alphaCopy
      hndCopy hbndCopy (mem_gMapStackPeb_append_right copyPeb _ (List.Mem.head _))
    rw [gUpdateHead_twice] at hfc
    have huw := gUnwindCanon_reach copyPeb g (gUpdateHead u i v) alphaCand
      (gStratDepth G.numStates G.numPebbles (tr1 t2).state)
      (gStratDepth_le G.numStates G.numPebbles (tr1 t2).state) (tr1 t2).stack hinv2.1
    have hpop := gBlockOp_reach_retrieve candMark g (gUpdateHead u i v) v alphaOrig
    exact gBlockAnd_reach_true (res := true) g hfc
      (gBlockAnd_reach_true (res := true) g huw hpop)
  constructor
  . intro heq
    have hcfg : tr1 t2 = tr1 t' := congrArg tr1 heq.symm
    have hqEq : (tr1 t2).state = (tr1 t').state := congrArg GConfig.state hcfg
    have hstkEq : (tr1 t2).stack = (tr1 t').stack := congrArg GConfig.stack hcfg
    refine hcopyRun true ?_
    unfold gSearchCopyOnHit
    dsimp only
    have hbeq : ((tr1 t2).state.val == (tr1 t').state.val) = true :=
      beq_iff_eq.mpr (congrArg Fin.val hqEq)
    rw [hbeq]
    dsimp only
    have hall : forall (r : Nat) (hr : r < gStratDepth G.numStates G.numPebbles (tr1 t').state),
        Exists fun w : Fin g.numNodes =>
          Membership.mem alphaCopy (Prod.mk (copyPeb (Fin.mk r
            (Nat.lt_of_lt_of_le hr (gStratDepth_le G.numStates G.numPebbles (tr1 t').state)))) w) /\
          Membership.mem alphaCopy (Prod.mk (origPeb (Fin.mk r
            (Nat.lt_of_lt_of_le hr (gStratDepth_le G.numStates G.numPebbles (tr1 t').state)))) w) := by
      intro r hr
      cases gStack_mem_of_canonKeys _ _ (tr1 t').stack hinv'.1 r hr with | intro w hw =>
      refine Exists.intro w (And.intro ?_ ?_)
      . exact mem_gMapStackPeb_append_left copyPeb alphaCand (by rw [hstkEq]; exact hw)
      . exact mem_gMapStackPeb_append_right copyPeb _
          (List.Mem.tail _ (mem_gMapStackPeb_append_left origPeb alpha1 hw))
    cases gSearchCheckStackEq_reach_eq hguide i origPeb copyPeb hinjF hgeF hg u alphaCopy
        hndCopy hbndCopy (gStratDepth G.numStates G.numPebbles (tr1 t').state)
        (gStratDepth_le G.numStates G.numPebbles (tr1 t').state) hall v with
    | intro wOut hwOut =>
      have hcl := hcleanup wOut
      rw [<- hqEq] at hwOut
      exact gBlockBranch_reach_true (res := true) g hwOut hcl
  . intro hne
    have ht2Le : t2 <= t' := firstVisitStep_le_of_visit hSdet g origin hgo.2 (j := Fin.mk 0 (by decide)) rfl
    have ht2Lt : t2 < t' := by
      dsimp only [t2, v, tr1, S] at hne ht2Le |-
      omega
    have hcfgNe : Not (tr1 t2 = tr1 t') := guideRun_strict_prefix_inj hSdet g origin hgo.1 ht2Lt hleT
    refine hcopyRun false ?_
    unfold gSearchCopyOnHit
    dsimp only
    by_cases hqEq : (tr1 t2).state = (tr1 t').state
    . have hbeq : ((tr1 t2).state.val == (tr1 t').state.val) = true :=
        beq_iff_eq.mpr (congrArg Fin.val hqEq)
      rw [hbeq]
      dsimp only
      have hstkNe : Not ((tr1 t2).stack = (tr1 t').stack) := fun hs =>
        hcfgNe (gConfig_ext hqEq
          (funext fun j => by rw [fin1_eq_zero j]; exact ht2Head) hs)
      have hk2 : (tr1 t2).stack.map Prod.fst = canonKeys G.numPebbles
          (gStratDepth G.numStates G.numPebbles (tr1 t').state)
          (gStratDepth_le G.numStates G.numPebbles (tr1 t').state) := by
        rw [<- hqEq]
        exact hinv2.1
      have hpres : forall (r : Nat) (hr : r < gStratDepth G.numStates G.numPebbles (tr1 t').state),
          (Exists fun w1 => Membership.mem alphaCopy (Prod.mk (copyPeb (Fin.mk r
            (Nat.lt_of_lt_of_le hr (gStratDepth_le G.numStates G.numPebbles (tr1 t').state)))) w1)) /\
          (Exists fun w2 => Membership.mem alphaCopy (Prod.mk (origPeb (Fin.mk r
            (Nat.lt_of_lt_of_le hr (gStratDepth_le G.numStates G.numPebbles (tr1 t').state)))) w2)) := by
        intro r hr
        constructor
        . cases gStack_mem_of_canonKeys _ _ (tr1 t2).stack hk2 r hr with | intro w1 hw1 =>
          exact Exists.intro w1 (mem_gMapStackPeb_append_left copyPeb alphaCand hw1)
        . cases gStack_mem_of_canonKeys _ _ (tr1 t').stack hinv'.1 r hr with | intro w2 hw2 =>
          exact Exists.intro w2 (mem_gMapStackPeb_append_right copyPeb _
            (List.Mem.tail _ (mem_gMapStackPeb_append_left origPeb alpha1 hw2)))
      have hexDiff : Exists fun r : Nat => Exists fun hr : r < gStratDepth G.numStates G.numPebbles (tr1 t').state =>
          Exists fun w1 : Fin g.numNodes => Exists fun w2 : Fin g.numNodes =>
            Membership.mem alphaCopy (Prod.mk (copyPeb (Fin.mk r
              (Nat.lt_of_lt_of_le hr (gStratDepth_le G.numStates G.numPebbles (tr1 t').state)))) w1) /\
            Membership.mem alphaCopy (Prod.mk (origPeb (Fin.mk r
              (Nat.lt_of_lt_of_le hr (gStratDepth_le G.numStates G.numPebbles (tr1 t').state)))) w2) /\
            Not (w1 = w2) := by
        cases exists_diff_of_canonKeys_ne (gStratDepth_le G.numStates G.numPebbles (tr1 t').state)
            hk2 hinv'.1 hstkNe with | intro r hr =>
        cases hr with | intro hlt hw => cases hw with | intro w1 hw1 => cases hw1 with | intro w2 hw2 =>
          exact Exists.intro r (Exists.intro hlt (Exists.intro w1 (Exists.intro w2
            (And.intro (mem_gMapStackPeb_append_left copyPeb alphaCand hw2.1)
              (And.intro (mem_gMapStackPeb_append_right copyPeb _
                (List.Mem.tail _ (mem_gMapStackPeb_append_left origPeb alpha1 hw2.2.1))) hw2.2.2)))))
      cases gSearchCheckStackEq_reach_ne hguide i origPeb copyPeb hinjF hgeF hg u alphaCopy
          hndCopy hbndCopy (gStratDepth G.numStates G.numPebbles (tr1 t').state)
          (gStratDepth_le G.numStates G.numPebbles (tr1 t').state) hpres hexDiff v with
      | intro wOut hwOut =>
        have hcl := hcleanup wOut
        rw [<- hqEq] at hwOut
        exact gBlockBranch_reach_false (res := false) g hwOut (gBlockNeg_reach g hcl)
    . have hbeq : ((tr1 t2).state.val == (tr1 t').state.val) = false :=
        beq_false_of_ne (fun hv => hqEq (Fin.ext hv))
      rw [hbeq]
      dsimp only
      have huw := gUnwindCanon_reach copyPeb g (tr t').heads alphaCand
        (gStratDepth G.numStates G.numPebbles (tr1 t2).state)
        (gStratDepth_le G.numStates G.numPebbles (tr1 t2).state) (tr1 t2).stack hinv2.1
      have hpop := gBlockOp_reach_retrieve candMark g (tr t').heads v alphaOrig
      exact gBlockNeg_reach g (gBlockAnd_reach_true (res := true) g huw hpop)

/-- Phase 2 of `searchableToolkit`'s `moveHeadGuideSucc`: advance `G_orig` from state `q1` until
hitting the next first-visited node (`exitT` at `v`) or halting (`exitF` at `origin`). -/
def gSearchPhase2 {numSyms k P : Nat} (G : GNPWA numSyms 1) (i : Fin k)
    (originPeb targetMark candMark : Fin P) (origPeb copyPeb findPeb : Fin G.numPebbles -> Fin P)
    (q1 : Fin (gStratify G).numStates) : GBlock numSyms k P :=
  let S := gStratify G
  let E := embed1Head i S
  gRunGuide E origPeb true q1
    (gSearchFirstVisitCheck G i originPeb candMark origPeb copyPeb findPeb)
    (fun q' => gBlockAnd (gUnwindCanon origPeb (gStratDepth G.numStates G.numPebbles q')
        (gStratDepth_le G.numStates G.numPebbles q'))
      (gBlockOp (.retrieve targetMark)))
    (fun qH => gBlockNeg (gBlockAnd (gUnwindCanon origPeb (gStratDepth G.numStates G.numPebbles qH)
        (gStratDepth_le G.numStates G.numPebbles qH))
      (gBlockAnd (gBlockOp (.retrieve targetMark)) (gFindToPebble G i findPeb originPeb))))

/-- Complete `moveHeadGuideSucc` block for `searchableToolkit` (`NoJumps`). -/
def gSearchMoveHeadGuideSucc {numSyms k P : Nat} (G : GNPWA numSyms 1) (i : Fin k)
    (originPeb targetMark candMark : Fin P)
    (origPeb copyPeb findPeb : Fin G.numPebbles -> Fin P) : GBlock numSyms k P :=
  let S := gStratify G
  let E := embed1Head i S
  gBlockAnd (gBlockOp (.drop i targetMark))
    (gBlockAnd (gFindToPebble G i findPeb originPeb)
      (gRunGuide E origPeb false S.init
        (fun _ => gBlockTest (.peb i targetMark))
        (gSearchPhase2 G i originPeb targetMark candMark origPeb copyPeb findPeb)
        (fun _ => gBlockConst false)))

/-- `gSearchMoveHeadGuideSucc` is `DetWF base`. -/
theorem gSearchMoveHeadGuideSucc_detWF {numSyms k P : Nat} (G : GNPWA numSyms 1) (i : Fin k)
    (originPeb : Fin P) {targetMark candMark : Fin P}
    {origPeb copyPeb findPeb : Fin G.numPebbles -> Fin P} {base : Nat}
    (hgeT : base <= targetMark.val) (hgeO : forall x : Fin G.numPebbles, base <= (origPeb x).val)
    (hgeM : base <= candMark.val) (hgeC : forall x : Fin G.numPebbles, base <= (copyPeb x).val)
    (hgeF : forall x : Fin G.numPebbles, base <= (findPeb x).val) :
    (gSearchMoveHeadGuideSucc G i originPeb targetMark candMark origPeb copyPeb findPeb).DetWF base :=
  gBlockAnd_detWF (gBlockOp_detWF (.drop i targetMark) base hgeT)
    (gBlockAnd_detWF (gFindToPebble_detWF G i hgeF originPeb)
      (gRunGuide_detWF (embed1Head i (gStratify G)) hgeO false (gStratify G).init
        (fun _ => gBlockTest_detWF (.peb i targetMark) base)
        (fun q1 => gRunGuide_detWF (embed1Head i (gStratify G)) hgeO true q1
          (fun q' => gSearchFirstVisitCheck_detWF G i originPeb origPeb hgeM hgeC hgeF q')
          (fun _ => gBlockAnd_detWF (gUnwindCanon_detWF hgeO _ _)
            (gBlockOp_detWF (.retrieve targetMark) base hgeT))
          (fun _ => gBlockNeg_detWF (gBlockAnd_detWF (gUnwindCanon_detWF hgeO _ _)
            (gBlockAnd_detWF (gBlockOp_detWF (.retrieve targetMark) base hgeT)
              (gFindToPebble_detWF G i hgeF originPeb)))))
        (fun _ => gBlockConst_detWF false base)))

/-- `gSearchMoveHeadGuideSucc` preserves `NoJumps`. -/
theorem gSearchMoveHeadGuideSucc_noJumps {numSyms k P : Nat} {G : GNPWA numSyms 1} (hnj : G.NoJumps)
    (i : Fin k) (originPeb targetMark candMark : Fin P)
    (origPeb copyPeb findPeb : Fin G.numPebbles -> Fin P) :
    (gSearchMoveHeadGuideSucc G i originPeb targetMark candMark origPeb copyPeb findPeb).NoJumps :=
  gBlockAnd_noJumps (gBlockOp_noJumps (o := .drop i targetMark) trivial)
    (gBlockAnd_noJumps (gFindToPebble_noJumps hnj i findPeb originPeb)
      (gRunGuide_noJumps (embed1Head_noJumps i (gStratify_noJumps hnj)) origPeb false (gStratify G).init
        (fun _ => gBlockTest_noJumps _)
        (fun q1 => gRunGuide_noJumps (embed1Head_noJumps i (gStratify_noJumps hnj)) origPeb true q1
          (fun q' => gSearchFirstVisitCheck_noJumps hnj i originPeb candMark origPeb copyPeb findPeb q')
          (fun _ => gBlockAnd_noJumps (gUnwindCanon_noJumps origPeb _ _)
            (gBlockOp_noJumps (o := .retrieve targetMark) trivial))
          (fun _ => gBlockNeg_noJumps (gBlockAnd_noJumps (gUnwindCanon_noJumps origPeb _ _)
            (gBlockAnd_noJumps (gBlockOp_noJumps (o := .retrieve targetMark) trivial)
              (gFindToPebble_noJumps hnj i findPeb originPeb)))))
        (fun _ => gBlockConst_noJumps false)))

/-- Execution specification of `gSearchMoveHeadGuideSucc`. -/
theorem gSearchMoveHeadGuideSucc_reach {numSyms k P : Nat} {F : GraphFamily numSyms}
    {G : GNPWA numSyms 1} (hguide : IsGuideOn G F) (i : Fin k)
    {base bOrig bCand bFind : Nat} (hbBO : base <= bOrig) (hbOC : bOrig <= bCand) (hbCF : bCand <= bFind)
    (originPeb targetMark candMark : Fin P)
    (origPeb copyPeb findPeb : Fin G.numPebbles -> Fin P)
    (hinjO : forall x y, origPeb x = origPeb y -> x = y)
    (hinjC : forall x y, copyPeb x = copyPeb y -> x = y)
    (hinjF : forall x y, findPeb x = findPeb y -> x = y)
    (hgeTM : base <= targetMark.val) (hltTM : targetMark.val < bOrig)
    (hgeO : forall x : Fin G.numPebbles, bOrig <= (origPeb x).val)
    (hltO : forall x : Fin G.numPebbles, (origPeb x).val < candMark.val)
    (hleCM : bOrig <= candMark.val) (hltCM : candMark.val < bCand)
    (hgeC : forall x : Fin G.numPebbles, bCand <= (copyPeb x).val)
    (hltC : forall x : Fin G.numPebbles, (copyPeb x).val < bFind)
    (hgeF : forall x : Fin G.numPebbles, bFind <= (findPeb x).val)
    {g : LabeledGraph numSyms} (hg : F g) (origin : Fin g.numNodes)
    (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha) (hbnd : GStackBounded base alpha)
    (horig : Membership.mem alpha (Prod.mk originPeb origin)) :
    let hSguide := gStratify_isGuideOn hguide
    let ord := guideNodeOrder hSguide.1 (by decide) g origin (hSguide.2 g hg origin).2
    let B := gSearchMoveHeadGuideSucc G i originPeb targetMark candMark origPeb copyPeb findPeb
    (forall v : Fin g.numNodes, ord.succ (u i) = some v ->
      GReach B.toGNPWA g (GConfig.mk B.entry u alpha)
        (GConfig.mk B.exitT (gUpdateHead u i v) alpha)) /\
    (ord.succ (u i) = none ->
      GReach B.toGNPWA g (GConfig.mk B.entry u alpha)
        (GConfig.mk B.exitF (gUpdateHead u i origin) alpha)) := by
  let S := gStratify G
  let E := embed1Head i S
  have hSguide : IsGuideOn S F := gStratify_isGuideOn hguide
  have hSdet : S.IsDet := hSguide.1
  have hEdet : E.IsDet := embed1Head_isDet i hSdet
  have hgo := hSguide.2 g hg origin
  let tr1 := guideRun S g origin
  let tr := fun t => embed1Config i u (tr1 t)
  have hprops := embed1_stratGuideRun_props G i g u origin
  let T := guideHaltTime hSdet g origin hgo.1
  have hTspec := guideHaltTime_spec hSdet g origin hgo.1
  let t1 := firstVisitStep hSdet g origin hgo.2 (u i)
  have ht1Spec := firstVisitStep_spec hSdet g origin hgo.2 (u i)
  have ht1LeT : t1 <= T := firstVisitStep_le_haltTime hSdet g origin hgo.1 hgo.2 (u i)
  have ht1Head : (tr1 t1).heads (Fin.mk 0 (by decide)) = u i := by
    cases ht1Spec.1 with | intro j hj =>
      rw [fin1_eq_zero j] at hj
      exact hj
  let alpha1 := Prod.mk targetMark (u i) :: alpha
  have hnd1 : GStackNodup alpha1 := gStackNodup_cons_of_bounded hnd hbnd hgeTM (u i)
  have hbnd1 : GStackBounded bOrig alpha1 := gStackBounded_cons hbBO hbnd hltTM (u i)
  have horig1 : Membership.mem alpha1 (Prod.mk originPeb origin) := List.Mem.tail _ horig
  have hdrop : GReach (gBlockOp (numSyms := numSyms) (.drop i targetMark)).toGNPWA g
      (GConfig.mk (gBlockOp (numSyms := numSyms) (.drop i targetMark)).entry u alpha)
      (GConfig.mk (gBlockOp (numSyms := numSyms) (.drop i targetMark)).exitT u alpha1) :=
    gBlockOp_reach_drop i targetMark g u alpha (not_mem_fst_of_gStackBounded hbnd hgeTM)
  have hfindOrig : GReach (gFindToPebble G i findPeb originPeb).toGNPWA g
      (GConfig.mk (gFindToPebble G i findPeb originPeb).entry u alpha1)
      (GConfig.mk (gFindToPebble G i findPeb originPeb).exitT (tr 0).heads alpha1) :=
    gFindToPebble_reach hguide i hinjF hgeF originPeb hg u origin alpha1 hnd1
      (gStackBounded_mono (Nat.le_trans hbOC hbCF) hbnd1) horig1
  have hphase1 : forall (res : Bool) (uOut : Fin k -> Fin g.numNodes),
      GReach (gSearchPhase2 G i originPeb targetMark candMark origPeb copyPeb findPeb (tr1 t1).state).toGNPWA g
        (GConfig.mk (gSearchPhase2 G i originPeb targetMark candMark origPeb copyPeb findPeb (tr1 t1).state).entry
          (tr t1).heads (gMapStackPeb origPeb (tr1 t1).stack ++ alpha1))
        (GConfig.mk (if res then
            (gSearchPhase2 G i originPeb targetMark candMark origPeb copyPeb findPeb (tr1 t1).state).exitT
          else
            (gSearchPhase2 G i originPeb targetMark candMark origPeb copyPeb findPeb (tr1 t1).state).exitF)
          uOut alpha) ->
      GReach (gSearchMoveHeadGuideSucc G i originPeb targetMark candMark origPeb copyPeb findPeb).toGNPWA g
        (GConfig.mk (gSearchMoveHeadGuideSucc G i originPeb targetMark candMark origPeb copyPeb findPeb).entry
          u alpha)
        (GConfig.mk (if res then
            (gSearchMoveHeadGuideSucc G i originPeb targetMark candMark origPeb copyPeb findPeb).exitT
          else
            (gSearchMoveHeadGuideSucc G i originPeb targetMark candMark origPeb copyPeb findPeb).exitF)
          uOut alpha) := fun res uOut hp2 => by
    have hgr1 := gRunGuide_reach_check_hit (M := embed1Head i (gStratify G)) hEdet
      (base := bOrig) (pebMap := origPeb)
      hinjO hgeO (fun _ => gBlockTest (.peb i targetMark))
      (gSearchPhase2 G i originPeb targetMark candMark origPeb copyPeb findPeb)
      (fun _ => gBlockConst false) g alpha1 hbnd1 tr 0 t1 (Nat.zero_le t1)
      (fun t _ hlt => hprops.2.2.2.1 t (hTspec.2 t (Nat.lt_of_lt_of_le hlt ht1LeT)))
      (fun t _ _ => hprops.2.2.2.2.2 t)
      (fun t _ hlt => gBlockTest_reach_false (.peb i targetMark) g (tr t).heads _ (fun hev => by
        have hEq := (gEvalTest_peb_append_iff hgeO (tr t).stack hnd1 hbnd1
          (List.Mem.head _) (tr t).heads i).mp hev
        dsimp only [tr, embed1Config] at hEq
        rw [gUpdateHead_self] at hEq
        exact ht1Spec.2 t hlt (Fin.mk 0 (by decide)) hEq))
      (uHit := (tr t1).heads) (uOut := uOut) (alphaOut := alpha) (res := res)
      (gBlockTest_reach_true (.peb i targetMark) g (tr t1).heads _
        ((gEvalTest_peb_append_iff hgeO (tr t1).stack hnd1 hbnd1
          (List.Mem.head _) (tr t1).heads i).mpr (by
          dsimp only [tr, embed1Config]
          rw [gUpdateHead_self]
          exact ht1Head)))
      hp2
    dsimp only at hgr1
    exact gBlockAnd_reach_true (res := res) g hdrop
      (gBlockAnd_reach_true (res := res) g hfindOrig hgr1)
  constructor
  . intro v hsucc
    have hfv := (guideSucc_eq_some_iff_fvs hSdet (by decide) g origin hgo.2 (u i) v).mp hsucc
    let tHit := firstVisitStep hSdet g origin hgo.2 v
    have htHitSpec := firstVisitStep_spec hSdet g origin hgo.2 v
    have htHitLeT : tHit <= T := firstVisitStep_le_haltTime hSdet g origin hgo.1 hgo.2 v
    have htHitHead : (tr1 tHit).heads (Fin.mk 0 (by decide)) = v := by
      cases htHitSpec.1 with | intro j hj =>
        rw [fin1_eq_zero j] at hj
        exact hj
    refine hphase1 true (gUpdateHead u i v) ?_
    exact gRunGuide_reach_step_hit (M := embed1Head i (gStratify G)) hEdet
      (base := bOrig) (pebMap := origPeb)
      hinjO hgeO (gSearchFirstVisitCheck G i originPeb candMark origPeb copyPeb findPeb)
      (fun q' => gBlockAnd (gUnwindCanon origPeb (gStratDepth G.numStates G.numPebbles q')
          (gStratDepth_le G.numStates G.numPebbles q'))
        (gBlockOp (.retrieve targetMark)))
      (fun qH => gBlockNeg (gBlockAnd (gUnwindCanon origPeb (gStratDepth G.numStates G.numPebbles qH)
          (gStratDepth_le G.numStates G.numPebbles qH))
        (gBlockAnd (gBlockOp (.retrieve targetMark)) (gFindToPebble G i findPeb originPeb))))
      g alpha1 hbnd1 tr t1 tHit hfv.1
      (fun t _ hlt => hprops.2.2.2.1 t (hTspec.2 t (Nat.lt_of_lt_of_le hlt htHitLeT)))
      (fun t _ _ => hprops.2.2.2.2.2 t)
      (fun t hgt hlt => (gSearchFirstVisitCheck_reach hguide i hbCF originPeb candMark
          origPeb copyPeb findPeb hinjO hinjC hinjF hgeO hltO hleCM hltCM hgeC hltC hgeF
          hg origin u alpha1 hnd1 hbnd1 horig1 t (Nat.le_trans (Nat.le_of_lt hlt) htHitLeT)).2
        (fun hEq => by
          dsimp only [t1, tHit] at hgt hlt
          rw [hEq] at hgt hlt
          have hle := hfv.2 _ hgt
          omega))
      (uHit := (tr tHit).heads) (uOut := gUpdateHead u i v) (alphaOut := alpha) (res := true)
      ((gSearchFirstVisitCheck_reach hguide i hbCF originPeb candMark
          origPeb copyPeb findPeb hinjO hinjC hinjF hgeO hltO hleCM hltCM hgeC hltC hgeF
          hg origin u alpha1 hnd1 hbnd1 horig1 tHit htHitLeT).1 (by rw [htHitHead]))
      (by
        have hhd : (tr tHit).heads = gUpdateHead u i v := by
          dsimp only [tr, embed1Config]
          rw [htHitHead]
        rw [hhd]
        exact gBlockAnd_reach_true (res := true) g
          (gUnwindCanon_reach origPeb g (gUpdateHead u i v) alpha1 _ _ (tr1 tHit).stack
            (stratGuideRun_invariants G g origin tHit).1)
          (gBlockOp_reach_retrieve targetMark g (gUpdateHead u i v) (u i) alpha))
  . intro hnone
    have hmax := (guideSucc_eq_none_iff_fvs hSdet (by decide) g origin hgo.2 (u i)).mp hnone
    refine hphase1 false (gUpdateHead u i origin) ?_
    exact gRunGuide_reach_step_halt (M := embed1Head i (gStratify G)) hEdet
      (base := bOrig) (pebMap := origPeb)
      hinjO hgeO (gSearchFirstVisitCheck G i originPeb candMark origPeb copyPeb findPeb)
      (fun q' => gBlockAnd (gUnwindCanon origPeb (gStratDepth G.numStates G.numPebbles q')
          (gStratDepth_le G.numStates G.numPebbles q'))
        (gBlockOp (.retrieve targetMark)))
      (fun qH => gBlockNeg (gBlockAnd (gUnwindCanon origPeb (gStratDepth G.numStates G.numPebbles qH)
          (gStratDepth_le G.numStates G.numPebbles qH))
        (gBlockAnd (gBlockOp (.retrieve targetMark)) (gFindToPebble G i findPeb originPeb))))
      g alpha1 hbnd1 tr t1 T ht1LeT
      (fun t _ hlt => hprops.2.2.2.1 t (hTspec.2 t hlt))
      (fun t _ _ => hprops.2.2.2.2.2 t)
      (fun t hgt hle => (gSearchFirstVisitCheck_reach hguide i hbCF originPeb candMark
          origPeb copyPeb findPeb hinjO hinjC hinjF hgeO hltO hleCM hltCM hgeC hltC hgeF
          hg origin u alpha1 hnd1 hbnd1 horig1 t hle).2
        (fun hEq => by
          dsimp only [t1] at hgt
          rw [hEq] at hgt
          have hleMax := hmax ((guideRun (gStratify G) g origin t).heads (Fin.mk 0 (by decide)))
          omega))
      (hprops.2.2.2.2.1 T hTspec.1)
      (uOut := gUpdateHead u i origin) (alphaOut := alpha) (res := false)
      (by
        have huw := gUnwindCanon_reach origPeb g (tr T).heads alpha1 _ _ (tr1 T).stack
          (stratGuideRun_invariants G g origin T).1
        have hpop := gBlockOp_reach_retrieve targetMark g (tr T).heads (u i) alpha
        have hfo := gFindToPebble_reach hguide i hinjF hgeF originPeb hg (tr T).heads origin alpha
          hnd (gStackBounded_mono (Nat.le_trans hbBO (Nat.le_trans hbOC hbCF)) hbnd) horig
        have hEq : gUpdateHead (tr T).heads i origin = gUpdateHead u i origin := by
          dsimp only [tr, embed1Config]
          exact gUpdateHead_twice u i _ origin
        rw [hEq] at hfo
        exact gBlockNeg_reach g (gBlockAnd_reach_true (res := true) g huw
          (gBlockAnd_reach_true (res := true) g hpop hfo)))

/-- Concrete `NoJumps` `GraphOrderToolkit F k true` built from any `1`-head `NoJumps` guide `G`
on `F` (Theorem 7.3), requiring `3 * G.numPebbles + 2` scratch pebbles above `base`. -/
noncomputable def searchableToolkit {numSyms k : Nat} {F : GraphFamily numSyms}
    (G : GNPWA numSyms 1) (hnj : G.NoJumps) (hguide : IsGuideOn G F) :
    GraphOrderToolkit F k true where
  extraPebbles := 3 * G.numPebbles + 2
  nodeOrder := fun g hg origin =>
    guideNodeOrder (gStratify_isGuideOn hguide).1 (by decide) g origin
      ((gStratify_isGuideOn hguide).2 g hg origin).2
  nodeOrder_min := fun _ _ _ => rfl
  moveHeadToOrigin := fun P base hb hP i =>
    let findPeb : Fin G.numPebbles -> Fin P :=
      fun x => Fin.mk (base + 2 + 2 * G.numPebbles + x.val) (by have := x.isLt; omega)
    gFindToPebble G i findPeb (Fin.mk 0 (by omega))
  moveHeadToOrigin_detWF := fun P base hb hP i =>
    gFindToPebble_detWF G i (fun x => by dsimp only; omega) (Fin.mk 0 (by omega))
  moveHeadToOrigin_noJumps := fun _ P base hb hP i =>
    gFindToPebble_noJumps hnj i _ (Fin.mk 0 (by omega))
  moveHeadToOrigin_reach := fun P base hb hP i g hg origin u alpha hnd hbnd horig =>
    gFindToPebble_reach hguide i (findBase := base + 2 + 2 * G.numPebbles)
      (fun x y h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun x => by dsimp only; omega) (Fin.mk 0 (by omega)) hg u origin alpha hnd
      (gStackBounded_mono (by omega) hbnd) horig
  moveHeadToPebble := fun P base hb hP i p _ =>
    let findPeb : Fin G.numPebbles -> Fin P :=
      fun x => Fin.mk (base + 2 + 2 * G.numPebbles + x.val) (by have := x.isLt; omega)
    gFindToPebble G i findPeb p
  moveHeadToPebble_detWF := fun P base hb hP i p _ =>
    gFindToPebble_detWF G i (fun x => by dsimp only; omega) p
  moveHeadToPebble_noJumps := fun _ P base hb hP i p _ =>
    gFindToPebble_noJumps hnj i _ p
  moveHeadToPebble_reach := fun P base hb hP i p _ g hg _ target u alpha hnd hbnd _ ht =>
    gFindToPebble_reach hguide i (findBase := base + 2 + 2 * G.numPebbles)
      (fun x y h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun x => by dsimp only; omega) p hg u target alpha hnd
      (gStackBounded_mono (by omega) hbnd) ht
  moveHeadGuideSucc := fun P base hb hP i =>
    let originPeb : Fin P := Fin.mk 0 (by omega)
    let targetMark : Fin P := Fin.mk base (by omega)
    let origPeb : Fin G.numPebbles -> Fin P :=
      fun x => Fin.mk (base + 1 + x.val) (by have := x.isLt; omega)
    let candMark : Fin P := Fin.mk (base + 1 + G.numPebbles) (by omega)
    let copyPeb : Fin G.numPebbles -> Fin P :=
      fun x => Fin.mk (base + 2 + G.numPebbles + x.val) (by have := x.isLt; omega)
    let findPeb : Fin G.numPebbles -> Fin P :=
      fun x => Fin.mk (base + 2 + 2 * G.numPebbles + x.val) (by have := x.isLt; omega)
    gSearchMoveHeadGuideSucc G i originPeb targetMark candMark origPeb copyPeb findPeb
  moveHeadGuideSucc_detWF := fun P base hb hP i =>
    gSearchMoveHeadGuideSucc_detWF G i (Fin.mk 0 (by omega)) (by dsimp only; omega)
      (fun x => by dsimp only; omega) (by dsimp only; omega)
      (fun x => by dsimp only; omega) (fun x => by dsimp only; omega)
  moveHeadGuideSucc_noJumps := fun _ P base hb hP i =>
    gSearchMoveHeadGuideSucc_noJumps hnj i _ _ _ _ _ _
  moveHeadGuideSucc_reach := fun P base hb hP i g hg origin u alpha hnd hbnd horig =>
    gSearchMoveHeadGuideSucc_reach hguide i
      (bOrig := base + 1) (bCand := base + 2 + G.numPebbles) (bFind := base + 2 + 2 * G.numPebbles)
      (by omega) (by omega) (by omega)
      (Fin.mk 0 (by omega)) (Fin.mk base (by omega)) (Fin.mk (base + 1 + G.numPebbles) (by omega))
      (fun x => Fin.mk (base + 1 + x.val) (by have := x.isLt; omega))
      (fun x => Fin.mk (base + 2 + G.numPebbles + x.val) (by have := x.isLt; omega))
      (fun x => Fin.mk (base + 2 + 2 * G.numPebbles + x.val) (by have := x.isLt; omega))
      (fun x y h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun x y h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun x y h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (by dsimp only; omega) (by dsimp only; omega)
      (fun x => by dsimp only; omega) (fun x => by dsimp only; have := x.isLt; omega)
      (by dsimp only; omega) (by dsimp only; omega)
      (fun x => by dsimp only; omega) (fun x => by dsimp only; have := x.isLt; omega)
      (fun x => by dsimp only; omega)
      hg origin u alpha hnd hbnd horig

/-! ## Section 3: `k`-Searchable Jump Toolkit (`kSearchableJumpToolkit`, Theorem 7.4) -/

/-- Jump all `k` heads onto the node marked by pebble `p`. -/
def gJumpAllToPebble {numSyms k P : Nat} (p : Fin P) : GBlock numSyms k P :=
  gMoveTupleVia (fun r => gBlockOp (.jump r p))

/-- `gJumpAllToPebble` is `DetWF base`. -/
theorem gJumpAllToPebble_detWF {numSyms k P : Nat} (p : Fin P) (base : Nat) :
    (gJumpAllToPebble (numSyms := numSyms) (k := k) p).DetWF base :=
  gBlockSeqRange_detWF k _ base (fun _ _ => gBlockOp_detWF _ base trivial) 0 k (by omega)

/-- Execution specification of `gJumpAllToPebble`. -/
theorem gJumpAllToPebble_reach {numSyms k P : Nat} (p : Fin P) (g : LabeledGraph numSyms)
    (u : Fin k -> Fin g.numNodes) (w : Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha) (hm : Membership.mem alpha (Prod.mk p w)) :
    GReach (gJumpAllToPebble p).toGNPWA g (GConfig.mk (gJumpAllToPebble p).entry u alpha)
      (GConfig.mk (gJumpAllToPebble p).exitT (constTuple k w) alpha) :=
  gMoveTupleVia_reach _ g u (constTuple k w) alpha (fun r v =>
    gBlockOp_reach_jump r p g v alpha ((gStackLookup_eq_some_iff_mem alpha hnd p w).mpr hm))

/-- Jump each head `r : Fin k` to the node marked by `xs r`. -/
def gJumpTupleToPebbles {numSyms k P : Nat} (xs : Fin k -> Fin P) : GBlock numSyms k P :=
  gMoveTupleVia (fun r => gBlockOp (.jump r (xs r)))

/-- `gJumpTupleToPebbles` is `DetWF base`. -/
theorem gJumpTupleToPebbles_detWF {numSyms k P : Nat} (xs : Fin k -> Fin P) (base : Nat) :
    (gJumpTupleToPebbles (numSyms := numSyms) xs).DetWF base :=
  gBlockSeqRange_detWF k _ base (fun _ _ => gBlockOp_detWF _ base trivial) 0 k (by omega)

/-- Execution specification of `gJumpTupleToPebbles`. -/
theorem gJumpTupleToPebbles_reach {numSyms k P : Nat} (xs : Fin k -> Fin P)
    (g : LabeledGraph numSyms) (u target : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha)
    (hm : forall r : Fin k, Membership.mem alpha (Prod.mk (xs r) (target r))) :
    GReach (gJumpTupleToPebbles xs).toGNPWA g (GConfig.mk (gJumpTupleToPebbles xs).entry u alpha)
      (GConfig.mk (gJumpTupleToPebbles xs).exitT target alpha) :=
  gMoveTupleVia_reach _ g u target alpha (fun r v =>
    gBlockOp_reach_jump r (xs r) g v alpha
      ((gStackLookup_eq_some_iff_mem alpha hnd (xs r) (target r)).mpr (hm r)))

/-- Jump head `i` to `targetPeb` and every head `r != i` to `bgPebs r`. -/
def gJumpUpdateHead {numSyms k P : Nat} (i : Fin k) (targetPeb : Fin P)
    (bgPebs : Fin k -> Fin P) : GBlock numSyms k P :=
  gMoveTupleVia (fun r => gBlockOp (.jump r (if r = i then targetPeb else bgPebs r)))

/-- `gJumpUpdateHead` is `DetWF base`. -/
theorem gJumpUpdateHead_detWF {numSyms k P : Nat} (i : Fin k) (targetPeb : Fin P)
    (bgPebs : Fin k -> Fin P) (base : Nat) :
    (gJumpUpdateHead (numSyms := numSyms) i targetPeb bgPebs).DetWF base :=
  gBlockSeqRange_detWF k _ base (fun _ _ => gBlockOp_detWF _ base trivial) 0 k (by omega)

/-- Execution specification of `gJumpUpdateHead`. -/
theorem gJumpUpdateHead_reach {numSyms k P : Nat} (i : Fin k) (targetPeb : Fin P)
    (bgPebs : Fin k -> Fin P) (g : LabeledGraph numSyms)
    (uCur uBg : Fin k -> Fin g.numNodes) (v : Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha) (ht : Membership.mem alpha (Prod.mk targetPeb v))
    (hbg : forall r : Fin k, Membership.mem alpha (Prod.mk (bgPebs r) (uBg r))) :
    GReach (gJumpUpdateHead i targetPeb bgPebs).toGNPWA g
      (GConfig.mk (gJumpUpdateHead i targetPeb bgPebs).entry uCur alpha)
      (GConfig.mk (gJumpUpdateHead i targetPeb bgPebs).exitT (gUpdateHead uBg i v) alpha) :=
  gMoveTupleVia_reach _ g uCur (gUpdateHead uBg i v) alpha (fun r cur => by
    by_cases hri : r = i
    . have hcond : (if r = i then targetPeb else bgPebs r) = targetPeb := by simp [hri]
      have hu : gUpdateHead uBg i v r = v := by rw [hri, gUpdateHead_self]
      rw [hcond, hu]
      exact gBlockOp_reach_jump r targetPeb g cur alpha
        ((gStackLookup_eq_some_iff_mem alpha hnd targetPeb v).mpr ht)
    . have hcond : (if r = i then targetPeb else bgPebs r) = bgPebs r := by simp [hri]
      have hu : gUpdateHead uBg i v r = uBg r := gUpdateHead_other uBg hri v
      rw [hcond, hu]
      exact gBlockOp_reach_jump r (bgPebs r) g cur alpha
        ((gStackLookup_eq_some_iff_mem alpha hnd (bgPebs r) (uBg r)).mpr (hbg r)))

/-- Test whether at least one of the `k` heads currently sits on pebble `p`. -/
def gSomeHeadOnPebble {numSyms k P : Nat} (p : Fin P) : GBlock numSyms k P :=
  gBlockFindRange k (fun r hr => gBlockTest (.peb (Fin.mk r hr) p))
    (fun _ _ => gBlockConst true) (gBlockConst false) 0 k (by omega)

/-- `gSomeHeadOnPebble` is `DetWF base`. -/
theorem gSomeHeadOnPebble_detWF {numSyms k P : Nat} (p : Fin P) (base : Nat) :
    (gSomeHeadOnPebble (numSyms := numSyms) (k := k) p).DetWF base :=
  gBlockFindRange_detWF k _ _ _ base (fun _ _ => gBlockTest_detWF _ base)
    (fun _ _ => gBlockConst_detWF true base) (gBlockConst_detWF false base) 0 k (by omega)

/-- Execution specification of `gSomeHeadOnPebble`. -/
theorem gSomeHeadOnPebble_reach {numSyms k P : Nat} (p : Fin P) (g : LabeledGraph numSyms)
    (u : Fin k -> Fin g.numNodes) (w : Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha) (hm : Membership.mem alpha (Prod.mk p w)) :
    ((Exists fun r : Fin k => u r = w) ->
      GReach (gSomeHeadOnPebble p).toGNPWA g (GConfig.mk (gSomeHeadOnPebble p).entry u alpha)
        (GConfig.mk (gSomeHeadOnPebble p).exitT u alpha)) /\
    ((forall r : Fin k, Not (u r = w)) ->
      GReach (gSomeHeadOnPebble p).toGNPWA g (GConfig.mk (gSomeHeadOnPebble p).entry u alpha)
        (GConfig.mk (gSomeHeadOnPebble p).exitF u alpha)) := by
  constructor
  . intro hex
    cases hex with | intro r0 hr0 =>
    let Q : Nat -> Prop := fun n => Exists fun h : n < k => u (Fin.mk n h) = w
    cases nat_exists_min Q r0.val (Exists.intro r0.isLt hr0) with | intro idx hidx =>
    cases hidx.1 with | intro hltK hEq =>
    exact gBlockFindRange_reach_hit k
      (fun r hr => gBlockTest (.peb (Fin.mk r hr) p))
      (fun _ _ => gBlockConst true) (gBlockConst false) g u u alpha alpha true idx hltK
      (fun j hj hlt => gBlockTest_reach_false (.peb (Fin.mk j hj) p) g u alpha (fun hev =>
        hidx.2 j hlt (Exists.intro hj ((mem_gStack_iff_eq hnd hm).mp hev))))
      (gBlockTest_reach_true (.peb (Fin.mk idx hltK) p) g u alpha
        (by dsimp only [gEvalTest]; rw [hEq]; exact hm))
      (RTC.refl _) 0 k (by omega) (Nat.zero_le idx) (by omega)
  . intro hnone
    exact gBlockFindRange_reach_none k
      (fun r hr => gBlockTest (.peb (Fin.mk r hr) p))
      (fun _ _ => gBlockConst true) (gBlockConst false) g u u alpha alpha false
      (fun j hj => gBlockTest_reach_false (.peb (Fin.mk j hj) p) g u alpha (fun hev =>
        hnone (Fin.mk j hj) ((mem_gStack_iff_eq hnd hm).mp hev)))
      (RTC.refl _) 0 k (by omega)

/-- Check whether `copyPeb r` coincides with `origPeb r` for every `r < d` by jumping head `0`. -/
def gJumpCheckStackEq {numSyms k P_G P : Nat} (hk : 1 <= k)
    (origPeb copyPeb : Fin P_G -> Fin P) : (d : Nat) -> d <= P_G -> GBlock numSyms k P
  | 0, _ => gBlockConst true
  | d + 1, hd =>
    let h0 : Fin k := Fin.mk 0 hk
    let idx : Fin P_G := Fin.mk d hd
    gBlockAnd
      (gBlockAnd (gBlockOp (.jump h0 (copyPeb idx))) (gBlockTest (.peb h0 (origPeb idx))))
      (gJumpCheckStackEq hk origPeb copyPeb d (Nat.le_of_succ_le hd))

/-- `gJumpCheckStackEq` is `DetWF base`. -/
theorem gJumpCheckStackEq_detWF {numSyms k P_G P : Nat} (hk : 1 <= k)
    (origPeb copyPeb : Fin P_G -> Fin P) (base : Nat) :
    forall (d : Nat) (hd : d <= P_G),
      (gJumpCheckStackEq (numSyms := numSyms) hk origPeb copyPeb d hd).DetWF base
  | 0, _ => gBlockConst_detWF true base
  | d + 1, hd =>
    gBlockAnd_detWF
      (gBlockAnd_detWF (gBlockOp_detWF _ base trivial) (gBlockTest_detWF _ base))
      (gJumpCheckStackEq_detWF hk origPeb copyPeb base d (Nat.le_of_succ_le hd))

/-- Execution of `gJumpCheckStackEq` when all slots `r < d` agree between `copyPeb` and `origPeb`. -/
theorem gJumpCheckStackEq_reach_eq {numSyms k P_G P : Nat} (hk : 1 <= k)
    (origPeb copyPeb : Fin P_G -> Fin P) {g : LabeledGraph numSyms}
    (alpha : GPebStack g P) (hnd : GStackNodup alpha) :
    forall (d : Nat) (hd : d <= P_G),
      (forall (r : Nat) (hr : r < d), Exists fun w : Fin g.numNodes =>
        Membership.mem alpha (Prod.mk (copyPeb (Fin.mk r (Nat.lt_of_lt_of_le hr hd))) w) /\
        Membership.mem alpha (Prod.mk (origPeb (Fin.mk r (Nat.lt_of_lt_of_le hr hd))) w)) ->
      forall uCur : Fin k -> Fin g.numNodes, Exists fun uOut : Fin k -> Fin g.numNodes =>
        GReach (gJumpCheckStackEq hk origPeb copyPeb d hd).toGNPWA g
          (GConfig.mk (gJumpCheckStackEq hk origPeb copyPeb d hd).entry uCur alpha)
          (GConfig.mk (gJumpCheckStackEq hk origPeb copyPeb d hd).exitT uOut alpha)
  | 0, _, _, uCur => Exists.intro uCur (RTC.refl _)
  | d + 1, hd, hall, uCur => by
    let h0 : Fin k := Fin.mk 0 hk
    cases hall d (Nat.lt_succ_self d) with | intro wd hwd =>
    have hjmp := gBlockOp_reach_jump h0 (copyPeb (Fin.mk d hd)) g uCur alpha
      ((gStackLookup_eq_some_iff_mem alpha hnd _ wd).mpr hwd.1)
    have htst := gBlockTest_reach_true (.peb h0 (origPeb (Fin.mk d hd))) g
      (gUpdateHead uCur h0 wd) alpha
      (by dsimp only [gEvalTest]; rw [gUpdateHead_self]; exact hwd.2)
    have hstep := gBlockAnd_reach_true (res := true) g hjmp htst
    cases gJumpCheckStackEq_reach_eq hk origPeb copyPeb alpha hnd d (Nat.le_of_succ_le hd)
        (fun r hr => hall r (Nat.lt_succ_of_lt hr)) (gUpdateHead uCur h0 wd) with
    | intro uOut huOut =>
      exact Exists.intro uOut (gBlockAnd_reach_true (res := true) g hstep huOut)

/-- Execution of `gJumpCheckStackEq` when some slot `r < d` disagrees between `copyPeb` and `origPeb`. -/
theorem gJumpCheckStackEq_reach_ne {numSyms k P_G P : Nat} (hk : 1 <= k)
    (origPeb copyPeb : Fin P_G -> Fin P) {g : LabeledGraph numSyms}
    (alpha : GPebStack g P) (hnd : GStackNodup alpha) :
    forall (d : Nat) (hd : d <= P_G),
      (forall (r : Nat) (hr : r < d),
        (Exists fun w1 => Membership.mem alpha (Prod.mk (copyPeb (Fin.mk r (Nat.lt_of_lt_of_le hr hd))) w1)) /\
        (Exists fun w2 => Membership.mem alpha (Prod.mk (origPeb (Fin.mk r (Nat.lt_of_lt_of_le hr hd))) w2))) ->
      (Exists fun r : Nat => Exists fun hr : r < d =>
        Exists fun w1 : Fin g.numNodes => Exists fun w2 : Fin g.numNodes =>
          Membership.mem alpha (Prod.mk (copyPeb (Fin.mk r (Nat.lt_of_lt_of_le hr hd))) w1) /\
          Membership.mem alpha (Prod.mk (origPeb (Fin.mk r (Nat.lt_of_lt_of_le hr hd))) w2) /\
          Not (w1 = w2)) ->
      forall uCur : Fin k -> Fin g.numNodes, Exists fun uOut : Fin k -> Fin g.numNodes =>
        GReach (gJumpCheckStackEq hk origPeb copyPeb d hd).toGNPWA g
          (GConfig.mk (gJumpCheckStackEq hk origPeb copyPeb d hd).entry uCur alpha)
          (GConfig.mk (gJumpCheckStackEq hk origPeb copyPeb d hd).exitF uOut alpha)
  | 0, _, _, hex, _ => by
    cases hex with | intro r hr => cases hr with | intro hlt _ => exact absurd hlt (Nat.not_lt_zero _)
  | d + 1, hd, hpres, hex, uCur => by
    let h0 : Fin k := Fin.mk 0 hk
    cases (hpres d (Nat.lt_succ_self d)).1 with | intro wd1 hwd1 =>
    cases (hpres d (Nat.lt_succ_self d)).2 with | intro wd2 hwd2 =>
    have hjmp := gBlockOp_reach_jump h0 (copyPeb (Fin.mk d hd)) g uCur alpha
      ((gStackLookup_eq_some_iff_mem alpha hnd _ wd1).mpr hwd1)
    by_cases hEq : wd1 = wd2
    . subst hEq
      have htst := gBlockTest_reach_true (.peb h0 (origPeb (Fin.mk d hd))) g
        (gUpdateHead uCur h0 wd1) alpha
        (by dsimp only [gEvalTest]; rw [gUpdateHead_self]; exact hwd2)
      have hstep := gBlockAnd_reach_true (res := true) g hjmp htst
      have hex' : Exists fun r : Nat => Exists fun hr : r < d =>
          Exists fun w1 : Fin g.numNodes => Exists fun w2 : Fin g.numNodes =>
            Membership.mem alpha (Prod.mk (copyPeb (Fin.mk r (Nat.lt_of_lt_of_le hr (Nat.le_of_succ_le hd)))) w1) /\
            Membership.mem alpha (Prod.mk (origPeb (Fin.mk r (Nat.lt_of_lt_of_le hr (Nat.le_of_succ_le hd)))) w2) /\
            Not (w1 = w2) := by
        cases hex with | intro r hr => cases hr with | intro hlt hw =>
        cases hw with | intro w1 hw1 => cases hw1 with | intro w2 hw2 =>
        by_cases hrd : r = d
        . subst hrd
          have h1 : w1 = wd1 := (mem_gStack_iff_eq hnd hwd1).mp hw2.1
          have h2 : w2 = wd1 := (mem_gStack_iff_eq hnd hwd2).mp hw2.2.1
          exact False.elim (hw2.2.2 (h1.trans h2.symm))
        . exact Exists.intro r (Exists.intro (by omega) (Exists.intro w1 (Exists.intro w2 hw2)))
      cases gJumpCheckStackEq_reach_ne hk origPeb copyPeb alpha hnd d (Nat.le_of_succ_le hd)
          (fun r hr => hpres r (Nat.lt_succ_of_lt hr)) hex' (gUpdateHead uCur h0 wd1) with
      | intro uOut huOut =>
        exact Exists.intro uOut (gBlockAnd_reach_true (res := false) g hstep huOut)
    . have htst := gBlockTest_reach_false (.peb h0 (origPeb (Fin.mk d hd))) g
        (gUpdateHead uCur h0 wd1) alpha (fun hm => by
          dsimp only [gEvalTest] at hm
          rw [gUpdateHead_self] at hm
          exact hEq ((mem_gStack_iff_eq hnd hwd2).mp hm))
      have hstep := gBlockAnd_reach_true (res := false) g hjmp htst
      exact Exists.intro (gUpdateHead uCur h0 wd1) (gBlockAnd_reach_false g hstep)

/-- Handler run when the copy guide `G_copy` reaches `origHead j` at state `q2` in
`kSearchableJumpToolkit`: tests full configuration equality `(q2, u2, beta2) = (qTarget, u1, beta1)`
and unwinds `copyPeb`. -/
def gJumpCopyOnHit {numSyms k P : Nat} (G : GNPWA numSyms k) (hk : 1 <= k)
    (origPeb copyPeb : Fin G.numPebbles -> Fin P) (origHead : Fin k -> Fin P)
    (qTarget q2 : Fin (gStratify G).numStates) : GBlock numSyms k P :=
  let d2 := gStratDepth G.numStates G.numPebbles q2
  let hd2 := gStratDepth_le G.numStates G.numPebbles q2
  let unwind := gUnwindCanon (numSyms := numSyms) (k := k) copyPeb d2 hd2
  match q2.val == qTarget.val with
  | true =>
    let checkAll := gBlockAnd (gCheckTupleEqPebbles origHead)
      (gJumpCheckStackEq hk origPeb copyPeb d2 hd2)
    gBlockBranch checkAll unwind (gBlockNeg unwind)
  | false =>
    gBlockNeg unwind

/-- `gJumpCopyOnHit` is `DetWF base`. -/
theorem gJumpCopyOnHit_detWF {numSyms k P : Nat} (G : GNPWA numSyms k) (hk : 1 <= k)
    (origPeb : Fin G.numPebbles -> Fin P) {copyPeb : Fin G.numPebbles -> Fin P}
    (origHead : Fin k -> Fin P) {base : Nat}
    (hgeC : forall x : Fin G.numPebbles, base <= (copyPeb x).val)
    (qTarget q2 : Fin (gStratify G).numStates) :
    (gJumpCopyOnHit G hk origPeb copyPeb origHead qTarget q2).DetWF base := by
  unfold gJumpCopyOnHit
  dsimp only
  cases (q2.val == qTarget.val) with
  | true =>
    have huw : (gUnwindCanon (numSyms := numSyms) (k := k) copyPeb
        (gStratDepth G.numStates G.numPebbles q2) (gStratDepth_le G.numStates G.numPebbles q2)).DetWF base :=
      gUnwindCanon_detWF hgeC _ _
    exact gBlockBranch_detWF
      (gBlockAnd_detWF (gCheckTupleEqPebbles_detWF origHead base)
        (gJumpCheckStackEq_detWF hk origPeb copyPeb base _ _))
      huw (gBlockNeg_detWF huw)
  | false =>
    exact gBlockNeg_detWF (gUnwindCanon_detWF hgeC _ _)

/-- Test whether step `t'` (whose heads are saved in `origHead` and state is `qTarget`) is the
first visit to the node saved in `origHead j`, leaving stack `alphaOH` intact. -/
def gJumpTestHeadFirstVisit {numSyms k P : Nat} (G : GNPWA numSyms k) (hk : 1 <= k)
    (originPeb : Fin P) (origPeb copyPeb : Fin G.numPebbles -> Fin P)
    (origHead : Fin k -> Fin P) (qTarget : Fin (gStratify G).numStates) (j : Fin k) :
    GBlock numSyms k P :=
  let S := gStratify G
  gBlockAnd (gJumpAllToPebble originPeb)
    (gRunGuide S copyPeb false S.init
      (fun _ => gSomeHeadOnPebble (origHead j))
      (gJumpCopyOnHit G hk origPeb copyPeb origHead qTarget)
      (fun _ => gBlockConst false))

/-- `gJumpTestHeadFirstVisit` is `DetWF base`. -/
theorem gJumpTestHeadFirstVisit_detWF {numSyms k P : Nat} (G : GNPWA numSyms k) (hk : 1 <= k)
    (originPeb : Fin P) (origPeb : Fin G.numPebbles -> Fin P)
    {copyPeb : Fin G.numPebbles -> Fin P} (origHead : Fin k -> Fin P) {base : Nat}
    (hgeC : forall x : Fin G.numPebbles, base <= (copyPeb x).val)
    (qTarget : Fin (gStratify G).numStates) (j : Fin k) :
    (gJumpTestHeadFirstVisit G hk originPeb origPeb copyPeb origHead qTarget j).DetWF base :=
  gBlockAnd_detWF (gJumpAllToPebble_detWF originPeb base)
    (gRunGuide_detWF (gStratify G) hgeC false (gStratify G).init
      (fun _ => gSomeHeadOnPebble_detWF (origHead j) base)
      (fun q2 => gJumpCopyOnHit_detWF G hk origPeb origHead hgeC qTarget q2)
      (fun _ => gBlockConst_detWF false base))

/-- Execution specification of `gJumpTestHeadFirstVisit` from any current head tuple `uCur`:
exits `T` iff `t' = firstVisitStep ((tr t').heads j)`, restoring stack `alphaOH`. -/
theorem gJumpTestHeadFirstVisit_reach {numSyms k P : Nat} {F : GraphFamily numSyms}
    {G : GNPWA numSyms k} (hguide : IsGuideOn G F) (hk : 1 <= k)
    {bCopy : Nat} (originPeb : Fin P) (origPeb copyPeb : Fin G.numPebbles -> Fin P)
    (origHead : Fin k -> Fin P)
    (hinjC : forall x y, copyPeb x = copyPeb y -> x = y)
    (hgeC : forall x : Fin G.numPebbles, bCopy <= (copyPeb x).val)
    {g : LabeledGraph numSyms} (hg : F g) (origin : Fin g.numNodes)
    (t' : Nat)
    (hleT : t' <= guideHaltTime (gStratify_isGuideOn hguide).1 g origin
      ((gStratify_isGuideOn hguide).2 g hg origin).1)
    (alphaOH : GPebStack g P) (hndOH : GStackNodup alphaOH) (hbndOH : GStackBounded bCopy alphaOH)
    (horigOH : Membership.mem alphaOH (Prod.mk originPeb origin))
    (hOHheads : forall r : Fin k,
      Membership.mem alphaOH (Prod.mk (origHead r) ((guideRun (gStratify G) g origin t').heads r)))
    (hOHorigPeb : forall (x : Fin G.numPebbles) (w : Fin g.numNodes),
      Membership.mem (guideRun (gStratify G) g origin t').stack (Prod.mk x w) ->
      Membership.mem alphaOH (Prod.mk (origPeb x) w))
    (j : Fin k) (uCur : Fin k -> Fin g.numNodes) :
    let hSguide := gStratify_isGuideOn hguide
    let tr := guideRun (gStratify G) g origin
    let fvs := firstVisitStep hSguide.1 g origin (hSguide.2 g hg origin).2 ((tr t').heads j)
    let B := gJumpTestHeadFirstVisit G hk originPeb origPeb copyPeb origHead (tr t').state j
    (t' = fvs -> Exists fun uOut : Fin k -> Fin g.numNodes =>
      GReach B.toGNPWA g (GConfig.mk B.entry uCur alphaOH) (GConfig.mk B.exitT uOut alphaOH)) /\
    (Not (t' = fvs) -> Exists fun uOut : Fin k -> Fin g.numNodes =>
      GReach B.toGNPWA g (GConfig.mk B.entry uCur alphaOH) (GConfig.mk B.exitF uOut alphaOH)) := by
  let S := gStratify G
  have hSguide : IsGuideOn S F := gStratify_isGuideOn hguide
  have hSdet : S.IsDet := hSguide.1
  have hgo := hSguide.2 g hg origin
  let tr := guideRun S g origin
  have hinv' := stratGuideRun_invariants G g origin t'
  let wj := (tr t').heads j
  let t2 := firstVisitStep hSdet g origin hgo.2 wj
  have ht2Spec := firstVisitStep_spec hSdet g origin hgo.2 wj
  have ht2LeT : t2 <= guideHaltTime hSdet g origin hgo.1 :=
    firstVisitStep_le_haltTime hSdet g origin hgo.1 hgo.2 wj
  have hTspec := guideHaltTime_spec hSdet g origin hgo.1
  have hinv2 := stratGuideRun_invariants G g origin t2
  let alphaCopy := gMapStackPeb copyPeb (tr t2).stack ++ alphaOH
  have hndCopy : GStackNodup alphaCopy :=
    gStackNodup_mapStack_append hinjC hgeC hinv2.2.1 hndOH hbndOH
  have hjmpOrig := gJumpAllToPebble_reach originPeb g uCur origin alphaOH hndOH horigOH
  have hrunCopy : forall (res : Bool) (uOut : Fin k -> Fin g.numNodes),
      GReach (gJumpCopyOnHit G hk origPeb copyPeb origHead (tr t').state (tr t2).state).toGNPWA g
        (GConfig.mk (gJumpCopyOnHit G hk origPeb copyPeb origHead (tr t').state (tr t2).state).entry
          (tr t2).heads alphaCopy)
        (GConfig.mk (if res then
            (gJumpCopyOnHit G hk origPeb copyPeb origHead (tr t').state (tr t2).state).exitT
          else
            (gJumpCopyOnHit G hk origPeb copyPeb origHead (tr t').state (tr t2).state).exitF)
          uOut alphaOH) ->
      GReach (gJumpTestHeadFirstVisit G hk originPeb origPeb copyPeb origHead (tr t').state j).toGNPWA g
        (GConfig.mk (gJumpTestHeadFirstVisit G hk originPeb origPeb copyPeb origHead (tr t').state j).entry
          uCur alphaOH)
        (GConfig.mk (if res then
            (gJumpTestHeadFirstVisit G hk originPeb origPeb copyPeb origHead (tr t').state j).exitT
          else
            (gJumpTestHeadFirstVisit G hk originPeb origPeb copyPeb origHead (tr t').state j).exitF)
          uOut alphaOH) := fun res uOut honHit => by
    have hgr := gRunGuide_reach_check_hit (M := gStratify G) hSdet
      (base := bCopy) (pebMap := copyPeb)
      hinjC hgeC (fun _ => gSomeHeadOnPebble (origHead j))
      (gJumpCopyOnHit G hk origPeb copyPeb origHead (tr t').state)
      (fun _ => gBlockConst false) g alphaOH hbndOH tr 0 t2 (Nat.zero_le t2)
      (fun t _ hlt => guideRun_step_of_not_halting S g origin t
        (hTspec.2 t (Nat.lt_of_lt_of_le hlt ht2LeT)))
      (fun t _ _ => (stratGuideRun_invariants G g origin t).2.2)
      (fun t _ hlt =>
        have hinvT := stratGuideRun_invariants G g origin t
        have hndT : GStackNodup (gMapStackPeb copyPeb (tr t).stack ++ alphaOH) :=
          gStackNodup_mapStack_append hinjC hgeC hinvT.2.1 hndOH hbndOH
        (gSomeHeadOnPebble_reach (origHead j) g (tr t).heads wj _ hndT
          (mem_gMapStackPeb_append_right copyPeb _ (hOHheads j))).2 (ht2Spec.2 t hlt))
      (uHit := (tr t2).heads) (uOut := uOut) (alphaOut := alphaOH) (res := res)
      ((gSomeHeadOnPebble_reach (origHead j) g (tr t2).heads wj alphaCopy hndCopy
        (mem_gMapStackPeb_append_right copyPeb _ (hOHheads j))).1 ht2Spec.1)
      honHit
    dsimp only at hgr
    exact gBlockAnd_reach_true (res := res) g hjmpOrig hgr
  constructor
  . intro heq
    have hcfg : tr t2 = tr t' := congrArg tr heq.symm
    have hqEq : (tr t2).state = (tr t').state := congrArg GConfig.state hcfg
    have hhEq : (tr t2).heads = (tr t').heads := congrArg GConfig.heads hcfg
    have hsEq : (tr t2).stack = (tr t').stack := congrArg GConfig.stack hcfg
    have hall : forall (r : Nat) (hr : r < gStratDepth G.numStates G.numPebbles (tr t').state),
        Exists fun w : Fin g.numNodes =>
          Membership.mem alphaCopy (Prod.mk (copyPeb (Fin.mk r
            (Nat.lt_of_lt_of_le hr (gStratDepth_le G.numStates G.numPebbles (tr t').state)))) w) /\
          Membership.mem alphaCopy (Prod.mk (origPeb (Fin.mk r
            (Nat.lt_of_lt_of_le hr (gStratDepth_le G.numStates G.numPebbles (tr t').state)))) w) := by
      intro r hr
      cases gStack_mem_of_canonKeys _ _ (tr t').stack hinv'.1 r hr with | intro w hw =>
      exact Exists.intro w (And.intro
        (mem_gMapStackPeb_append_left copyPeb alphaOH (by rw [hsEq]; exact hw))
        (mem_gMapStackPeb_append_right copyPeb _ (hOHorigPeb _ w hw)))
    cases gJumpCheckStackEq_reach_eq hk origPeb copyPeb alphaCopy hndCopy
        (gStratDepth G.numStates G.numPebbles (tr t').state)
        (gStratDepth_le G.numStates G.numPebbles (tr t').state) hall (tr t2).heads with
    | intro uOut huOut =>
      refine Exists.intro uOut (hrunCopy true uOut ?_)
      unfold gJumpCopyOnHit
      dsimp only
      have hbeq : ((tr t2).state.val == (tr t').state.val) = true :=
        beq_iff_eq.mpr (congrArg Fin.val hqEq)
      rw [hbeq]
      dsimp only
      have hchkH := (gCheckTupleEqPebbles_reach origHead g (tr t2).heads (tr t').heads alphaCopy
        hndCopy (fun r => mem_gMapStackPeb_append_right copyPeb _ (hOHheads r))).1 hhEq
      have huw := gUnwindCanon_reach copyPeb g uOut alphaOH
        (gStratDepth G.numStates G.numPebbles (tr t2).state)
        (gStratDepth_le G.numStates G.numPebbles (tr t2).state) (tr t2).stack hinv2.1
      rw [<- hqEq] at huOut
      exact gBlockBranch_reach_true (res := true) g
        (gBlockAnd_reach_true (res := true) g hchkH huOut) huw
  . intro hne
    have ht2Le : t2 <= t' := firstVisitStep_le_of_visit hSdet g origin hgo.2 (j := j) rfl
    have ht2Lt : t2 < t' := by
      dsimp only [t2, wj, tr, S] at hne ht2Le |-
      omega
    have hcfgNe : Not (tr t2 = tr t') := guideRun_strict_prefix_inj hSdet g origin hgo.1 ht2Lt hleT
    by_cases hqEq : (tr t2).state = (tr t').state
    . have hbeq : ((tr t2).state.val == (tr t').state.val) = true :=
        beq_iff_eq.mpr (congrArg Fin.val hqEq)
      by_cases hhEq : (tr t2).heads = (tr t').heads
      . have hsNe : Not ((tr t2).stack = (tr t').stack) := fun hs =>
          hcfgNe (gConfig_ext hqEq hhEq hs)
        have hk2 : (tr t2).stack.map Prod.fst = canonKeys G.numPebbles
            (gStratDepth G.numStates G.numPebbles (tr t').state)
            (gStratDepth_le G.numStates G.numPebbles (tr t').state) := by
          rw [<- hqEq]; exact hinv2.1
        have hpres : forall (r : Nat) (hr : r < gStratDepth G.numStates G.numPebbles (tr t').state),
            (Exists fun w1 => Membership.mem alphaCopy (Prod.mk (copyPeb (Fin.mk r
              (Nat.lt_of_lt_of_le hr (gStratDepth_le G.numStates G.numPebbles (tr t').state)))) w1)) /\
            (Exists fun w2 => Membership.mem alphaCopy (Prod.mk (origPeb (Fin.mk r
              (Nat.lt_of_lt_of_le hr (gStratDepth_le G.numStates G.numPebbles (tr t').state)))) w2)) := by
          intro r hr
          constructor
          . cases gStack_mem_of_canonKeys _ _ (tr t2).stack hk2 r hr with | intro w1 hw1 =>
            exact Exists.intro w1 (mem_gMapStackPeb_append_left copyPeb alphaOH hw1)
          . cases gStack_mem_of_canonKeys _ _ (tr t').stack hinv'.1 r hr with | intro w2 hw2 =>
            exact Exists.intro w2 (mem_gMapStackPeb_append_right copyPeb _ (hOHorigPeb _ w2 hw2))
        have hexDiff : Exists fun r : Nat => Exists fun hr : r < gStratDepth G.numStates G.numPebbles (tr t').state =>
            Exists fun w1 : Fin g.numNodes => Exists fun w2 : Fin g.numNodes =>
              Membership.mem alphaCopy (Prod.mk (copyPeb (Fin.mk r
                (Nat.lt_of_lt_of_le hr (gStratDepth_le G.numStates G.numPebbles (tr t').state)))) w1) /\
              Membership.mem alphaCopy (Prod.mk (origPeb (Fin.mk r
                (Nat.lt_of_lt_of_le hr (gStratDepth_le G.numStates G.numPebbles (tr t').state)))) w2) /\
              Not (w1 = w2) := by
          cases exists_diff_of_canonKeys_ne (gStratDepth_le G.numStates G.numPebbles (tr t').state)
              hk2 hinv'.1 hsNe with | intro r hr =>
          cases hr with | intro hlt hw => cases hw with | intro w1 hw1 => cases hw1 with | intro w2 hw2 =>
            exact Exists.intro r (Exists.intro hlt (Exists.intro w1 (Exists.intro w2
              (And.intro (mem_gMapStackPeb_append_left copyPeb alphaOH hw2.1)
                (And.intro (mem_gMapStackPeb_append_right copyPeb _ (hOHorigPeb _ w2 hw2.2.1))
                  hw2.2.2)))))
        cases gJumpCheckStackEq_reach_ne hk origPeb copyPeb alphaCopy hndCopy
            (gStratDepth G.numStates G.numPebbles (tr t').state)
            (gStratDepth_le G.numStates G.numPebbles (tr t').state) hpres hexDiff (tr t2).heads with
        | intro uOut huOut =>
          refine Exists.intro uOut (hrunCopy false uOut ?_)
          unfold gJumpCopyOnHit
          dsimp only
          rw [hbeq]
          dsimp only
          have hchkH := (gCheckTupleEqPebbles_reach origHead g (tr t2).heads (tr t').heads alphaCopy
            hndCopy (fun r => mem_gMapStackPeb_append_right copyPeb _ (hOHheads r))).1 hhEq
          have huw := gUnwindCanon_reach copyPeb g uOut alphaOH
            (gStratDepth G.numStates G.numPebbles (tr t2).state)
            (gStratDepth_le G.numStates G.numPebbles (tr t2).state) (tr t2).stack hinv2.1
          rw [<- hqEq] at huOut
          exact gBlockBranch_reach_false (res := false) g
            (gBlockAnd_reach_true (res := false) g hchkH huOut) (gBlockNeg_reach g huw)
      . refine Exists.intro (tr t2).heads (hrunCopy false (tr t2).heads ?_)
        unfold gJumpCopyOnHit
        dsimp only
        rw [hbeq]
        dsimp only
        have hchkH := (gCheckTupleEqPebbles_reach origHead g (tr t2).heads (tr t').heads alphaCopy
          hndCopy (fun r => mem_gMapStackPeb_append_right copyPeb _ (hOHheads r))).2 hhEq
        have huw := gUnwindCanon_reach copyPeb g (tr t2).heads alphaOH
          (gStratDepth G.numStates G.numPebbles (tr t2).state)
          (gStratDepth_le G.numStates G.numPebbles (tr t2).state) (tr t2).stack hinv2.1
        exact gBlockBranch_reach_false (res := false) g
          (gBlockAnd_reach_false g hchkH) (gBlockNeg_reach g huw)
    . refine Exists.intro (tr t2).heads (hrunCopy false (tr t2).heads ?_)
      unfold gJumpCopyOnHit
      dsimp only
      have hbeq : ((tr t2).state.val == (tr t').state.val) = false :=
        beq_false_of_ne (fun hv => hqEq (Fin.ext hv))
      rw [hbeq]
      dsimp only
      have huw := gUnwindCanon_reach copyPeb g (tr t2).heads alphaOH
        (gStratDepth G.numStates G.numPebbles (tr t2).state)
        (gStratDepth_le G.numStates G.numPebbles (tr t2).state) (tr t2).stack hinv2.1
      exact gBlockNeg_reach g huw

/-- Phase 2 step check `Bcheck2` for `kSearchableJumpToolkit`: saves `G_orig`'s heads in `origHead`,
scans `j = 0 .. k - 1` for a first-visited node, and either exits `T` at `gUpdateHead u i v` or
restores `(tr t').heads` and exits `F`. -/
def gJumpStepCheck {numSyms k P : Nat} (G : GNPWA numSyms k) (hk : 1 <= k) (i : Fin k)
    (originPeb : Fin P) (saveHead origHead : Fin k -> Fin P)
    (origPeb copyPeb : Fin G.numPebbles -> Fin P)
    (qTarget : Fin (gStratify G).numStates) : GBlock numSyms k P :=
  gBlockAnd (gDropTuple origHead)
    (gBlockFindRange k
      (fun j hj => gJumpTestHeadFirstVisit G hk originPeb origPeb copyPeb origHead qTarget (Fin.mk j hj))
      (fun j hj => gBlockAnd (gJumpUpdateHead i (origHead (Fin.mk j hj)) saveHead)
        (gRetrieveTuple origHead))
      (gBlockNeg (gBlockAnd (gJumpTupleToPebbles origHead) (gRetrieveTuple origHead)))
      0 k (by omega))

/-- `gJumpStepCheck` is `DetWF base`. -/
theorem gJumpStepCheck_detWF {numSyms k P : Nat} (G : GNPWA numSyms k) (hk : 1 <= k) (i : Fin k)
    (originPeb : Fin P) (saveHead : Fin k -> Fin P) {origHead : Fin k -> Fin P}
    (origPeb : Fin G.numPebbles -> Fin P) {copyPeb : Fin G.numPebbles -> Fin P} {base : Nat}
    (hgeOH : forall r : Fin k, base <= (origHead r).val)
    (hgeC : forall x : Fin G.numPebbles, base <= (copyPeb x).val)
    (qTarget : Fin (gStratify G).numStates) :
    (gJumpStepCheck G hk i originPeb saveHead origHead origPeb copyPeb qTarget).DetWF base :=
  gBlockAnd_detWF (gDropTuple_detWF hgeOH)
    (gBlockFindRange_detWF k _ _ _ base
      (fun j hj => gJumpTestHeadFirstVisit_detWF G hk originPeb origPeb origHead hgeC qTarget (Fin.mk j hj))
      (fun j hj => gBlockAnd_detWF (gJumpUpdateHead_detWF i _ saveHead base)
        (gRetrieveTuple_detWF hgeOH))
      (gBlockNeg_detWF (gBlockAnd_detWF (gJumpTupleToPebbles_detWF origHead base)
        (gRetrieveTuple_detWF hgeOH)))
      0 k (by omega))

/-- Execution specification of `gJumpStepCheck` at step `t' <= guideHaltTime`. -/
theorem gJumpStepCheck_reach {numSyms k P : Nat} {F : GraphFamily numSyms}
    {G : GNPWA numSyms k} (hguide : IsGuideOn G F) (hk : 1 <= k) (i : Fin k)
    {bOrig bOH bCopy : Nat} (hbOC : bOrig <= bOH) (hbCC : bOH <= bCopy)
    (originPeb : Fin P) (saveHead origHead : Fin k -> Fin P)
    (origPeb copyPeb : Fin G.numPebbles -> Fin P)
    (hinjO : forall x y, origPeb x = origPeb y -> x = y)
    (hinjOH : forall r1 r2, origHead r1 = origHead r2 -> r1 = r2)
    (hinjC : forall x y, copyPeb x = copyPeb y -> x = y)
    (hgeO : forall x : Fin G.numPebbles, bOrig <= (origPeb x).val)
    (hltO : forall x : Fin G.numPebbles, (origPeb x).val < bOH)
    (hgeOH : forall r : Fin k, bOH <= (origHead r).val)
    (hltOH : forall r : Fin k, (origHead r).val < bCopy)
    (hgeC : forall x : Fin G.numPebbles, bCopy <= (copyPeb x).val)
    {g : LabeledGraph numSyms} (hg : F g) (origin : Fin g.numNodes)
    (uBg : Fin k -> Fin g.numNodes) (alpha1 : GPebStack g P)
    (hnd1 : GStackNodup alpha1) (hbnd1 : GStackBounded bOrig alpha1)
    (horig1 : Membership.mem alpha1 (Prod.mk originPeb origin))
    (hsave1 : forall r : Fin k, Membership.mem alpha1 (Prod.mk (saveHead r) (uBg r)))
    (t' : Nat)
    (hleT : t' <= guideHaltTime (gStratify_isGuideOn hguide).1 g origin
      ((gStratify_isGuideOn hguide).2 g hg origin).1) :
    let hSguide := gStratify_isGuideOn hguide
    let tr := guideRun (gStratify G) g origin
    let fvs := firstVisitStep hSguide.1 g origin (hSguide.2 g hg origin).2
    let B := gJumpStepCheck G hk i originPeb saveHead origHead origPeb copyPeb (tr t').state
    let alphaOrig := gMapStackPeb origPeb (tr t').stack ++ alpha1
    (forall v : Fin g.numNodes, t' = fvs v ->
      GReach B.toGNPWA g (GConfig.mk B.entry (tr t').heads alphaOrig)
        (GConfig.mk B.exitT (gUpdateHead uBg i v) alphaOrig)) /\
    ((forall j : Fin k, Not (t' = fvs ((tr t').heads j))) ->
      GReach B.toGNPWA g (GConfig.mk B.entry (tr t').heads alphaOrig)
        (GConfig.mk B.exitF (tr t').heads alphaOrig)) := by
  let S := gStratify G
  have hSguide : IsGuideOn S F := gStratify_isGuideOn hguide
  have hSdet : S.IsDet := hSguide.1
  have hgo := hSguide.2 g hg origin
  let tr := guideRun S g origin
  have hinv' := stratGuideRun_invariants G g origin t'
  let alphaOrig := gMapStackPeb origPeb (tr t').stack ++ alpha1
  have hndOrig : GStackNodup alphaOrig :=
    gStackNodup_mapStack_append hinjO hgeO hinv'.2.1 hnd1 hbnd1
  have hbndOrig : GStackBounded bOH alphaOrig :=
    gStackBounded_mapStack_append hltO (tr t').stack (gStackBounded_mono hbOC hbnd1)
  let alphaOH := gPushTuple (tr t').heads origHead alphaOrig
  have hdisjOH : forall r : Fin k, Not (Membership.mem (alphaOrig.map Prod.fst) (origHead r)) :=
    fun r => not_mem_fst_of_gStackBounded hbndOrig (hgeOH r)
  have hdrop := gDropTuple_reach hinjOH g (tr t').heads alphaOrig hdisjOH
  have hndOH : GStackNodup alphaOH := gStackNodup_pushTuple (tr t').heads hinjOH hndOrig hdisjOH
  have hbndOH : GStackBounded bCopy alphaOH :=
    gStackBounded_pushTuple (tr t').heads hltOH (gStackBounded_mono hbCC hbndOrig)
  have horigOH : Membership.mem alphaOH (Prod.mk originPeb origin) :=
    (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr (mem_gMapStackPeb_append_right origPeb _ horig1))
  have hsaveOH : forall r : Fin k, Membership.mem alphaOH (Prod.mk (saveHead r) (uBg r)) := fun r =>
    (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr (mem_gMapStackPeb_append_right origPeb _ (hsave1 r)))
  have hOHheads : forall r : Fin k, Membership.mem alphaOH (Prod.mk (origHead r) ((tr t').heads r)) :=
    fun r => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro r (And.intro rfl rfl)))
  have hOHorigPeb : forall (x : Fin G.numPebbles) (w : Fin g.numNodes),
      Membership.mem (tr t').stack (Prod.mk x w) ->
      Membership.mem alphaOH (Prod.mk (origPeb x) w) := fun x w hm =>
    (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr (mem_gMapStackPeb_append_left origPeb alpha1 hm))
  constructor
  . intro v hfv
    cases (firstVisitStep_spec hSdet g origin hgo.2 v).1 with | intro j0 hj0 =>
    rw [<- hfv] at hj0
    let Q : Nat -> Prop := fun n => Exists fun h : n < k =>
      t' = firstVisitStep hSdet g origin hgo.2 ((tr t').heads (Fin.mk n h))
    cases nat_exists_min Q j0.val (Exists.intro j0.isLt (by rw [hj0]; exact hfv)) with | intro idx hidx =>
    cases hidx.1 with | intro hltK hEqIdx =>
    have hHeadEq : (tr t').heads (Fin.mk idx hltK) = v :=
      firstVisitStep_inj hSdet hk g origin hgo.2 (hEqIdx.symm.trans hfv)
    have hfind := gBlockFindRange_reach_hit_anyHead k
      (fun j hj => gJumpTestHeadFirstVisit G hk originPeb origPeb copyPeb origHead (tr t').state (Fin.mk j hj))
      (fun j hj => gBlockAnd (gJumpUpdateHead i (origHead (Fin.mk j hj)) saveHead)
        (gRetrieveTuple origHead))
      (gBlockNeg (gBlockAnd (gJumpTupleToPebbles origHead) (gRetrieveTuple origHead)))
      g (gUpdateHead uBg i v) alphaOH alphaOrig true idx hltK
      (fun j hj hlt uCur =>
        (gJumpTestHeadFirstVisit_reach hguide hk originPeb origPeb copyPeb origHead hinjC hgeC
          hg origin t' hleT alphaOH hndOH hbndOH horigOH hOHheads hOHorigPeb (Fin.mk j hj) uCur).2
          (fun hEq => hidx.2 j hlt (Exists.intro hj hEq)))
      (fun uCur => by
        cases (gJumpTestHeadFirstVisit_reach hguide hk originPeb origPeb copyPeb origHead hinjC hgeC
            hg origin t' hleT alphaOH hndOH hbndOH horigOH hOHheads hOHorigPeb (Fin.mk idx hltK) uCur).1
            hEqIdx with | intro u1 hu1 =>
        refine Exists.intro u1 (And.intro hu1 ?_)
        have hjmp := gJumpUpdateHead_reach i (origHead (Fin.mk idx hltK)) saveHead g u1 uBg v alphaOH
          hndOH (by rw [<- hHeadEq]; exact hOHheads (Fin.mk idx hltK)) hsaveOH
        have hret := gRetrieveTuple_reach origHead g (gUpdateHead uBg i v) (tr t').heads alphaOrig
        exact gBlockAnd_reach_true (res := true) g hjmp hret)
      0 k (by omega) (Nat.zero_le idx) (by omega) (tr t').heads
    exact gBlockAnd_reach_true (res := true) g hdrop hfind
  . intro hnone
    have hfind := gBlockFindRange_reach_none_anyHead k
      (fun j hj => gJumpTestHeadFirstVisit G hk originPeb origPeb copyPeb origHead (tr t').state (Fin.mk j hj))
      (fun j hj => gBlockAnd (gJumpUpdateHead i (origHead (Fin.mk j hj)) saveHead)
        (gRetrieveTuple origHead))
      (gBlockNeg (gBlockAnd (gJumpTupleToPebbles origHead) (gRetrieveTuple origHead)))
      g (tr t').heads alphaOH alphaOrig false
      (fun j hj uCur =>
        (gJumpTestHeadFirstVisit_reach hguide hk originPeb origPeb copyPeb origHead hinjC hgeC
          hg origin t' hleT alphaOH hndOH hbndOH horigOH hOHheads hOHorigPeb (Fin.mk j hj) uCur).2
          (hnone (Fin.mk j hj)))
      (fun uCur => by
        have hjmp := gJumpTupleToPebbles_reach origHead g uCur (tr t').heads alphaOH hndOH hOHheads
        have hret := gRetrieveTuple_reach origHead g (tr t').heads (tr t').heads alphaOrig
        exact gBlockNeg_reach g (gBlockAnd_reach_true (res := true) g hjmp hret))
      0 k (by omega) (tr t').heads
    exact gBlockAnd_reach_true (res := false) g hdrop hfind

/-- Phase 2 of `kSearchableJumpToolkit`'s `moveHeadGuideSucc`: advance `G_orig` from state `q1`
until hitting the next first-visited node (`exitT` at `gUpdateHead u i v`) or halting (`exitF` at
`gUpdateHead u i origin`). -/
def gJumpPhase2 {numSyms k P : Nat} (G : GNPWA numSyms k) (hk : 1 <= k) (i : Fin k)
    (originPeb : Fin P) (saveHead origHead : Fin k -> Fin P)
    (origPeb copyPeb : Fin G.numPebbles -> Fin P)
    (q1 : Fin (gStratify G).numStates) : GBlock numSyms k P :=
  let S := gStratify G
  gRunGuide S origPeb true q1
    (gJumpStepCheck G hk i originPeb saveHead origHead origPeb copyPeb)
    (fun q' => gBlockAnd (gUnwindCanon origPeb (gStratDepth G.numStates G.numPebbles q')
        (gStratDepth_le G.numStates G.numPebbles q'))
      (gRetrieveTuple saveHead))
    (fun qH => gBlockNeg (gBlockAnd (gUnwindCanon origPeb (gStratDepth G.numStates G.numPebbles qH)
        (gStratDepth_le G.numStates G.numPebbles qH))
      (gBlockAnd (gJumpUpdateHead i originPeb saveHead) (gRetrieveTuple saveHead))))

/-- Complete `moveHeadGuideSucc` block for `kSearchableJumpToolkit`. -/
def gJumpMoveHeadGuideSucc {numSyms k P : Nat} (G : GNPWA numSyms k) (hk : 1 <= k) (i : Fin k)
    (originPeb : Fin P) (saveHead origHead : Fin k -> Fin P)
    (origPeb copyPeb : Fin G.numPebbles -> Fin P) : GBlock numSyms k P :=
  let S := gStratify G
  gBlockAnd (gDropTuple saveHead)
    (gBlockAnd (gJumpAllToPebble originPeb)
      (gRunGuide S origPeb false S.init
        (fun _ => gSomeHeadOnPebble (saveHead i))
        (gJumpPhase2 G hk i originPeb saveHead origHead origPeb copyPeb)
        (fun _ => gBlockConst false)))

/-- `gJumpMoveHeadGuideSucc` is `DetWF base`. -/
theorem gJumpMoveHeadGuideSucc_detWF {numSyms k P : Nat} (G : GNPWA numSyms k) (hk : 1 <= k)
    (i : Fin k) (originPeb : Fin P) {saveHead origHead : Fin k -> Fin P}
    {origPeb copyPeb : Fin G.numPebbles -> Fin P} {base : Nat}
    (hgeS : forall r : Fin k, base <= (saveHead r).val)
    (hgeO : forall x : Fin G.numPebbles, base <= (origPeb x).val)
    (hgeOH : forall r : Fin k, base <= (origHead r).val)
    (hgeC : forall x : Fin G.numPebbles, base <= (copyPeb x).val) :
    (gJumpMoveHeadGuideSucc G hk i originPeb saveHead origHead origPeb copyPeb).DetWF base :=
  gBlockAnd_detWF (gDropTuple_detWF hgeS)
    (gBlockAnd_detWF (gJumpAllToPebble_detWF originPeb base)
      (gRunGuide_detWF (gStratify G) hgeO false (gStratify G).init
        (fun _ => gSomeHeadOnPebble_detWF (saveHead i) base)
        (fun q1 => gRunGuide_detWF (gStratify G) hgeO true q1
          (fun q' => gJumpStepCheck_detWF G hk i originPeb saveHead origPeb hgeOH hgeC q')
          (fun _ => gBlockAnd_detWF (gUnwindCanon_detWF hgeO _ _) (gRetrieveTuple_detWF hgeS))
          (fun _ => gBlockNeg_detWF (gBlockAnd_detWF (gUnwindCanon_detWF hgeO _ _)
            (gBlockAnd_detWF (gJumpUpdateHead_detWF i originPeb saveHead base)
              (gRetrieveTuple_detWF hgeS)))))
        (fun _ => gBlockConst_detWF false base)))

/-- Execution specification of `gJumpMoveHeadGuideSucc`. -/
theorem gJumpMoveHeadGuideSucc_reach {numSyms k P : Nat} {F : GraphFamily numSyms}
    {G : GNPWA numSyms k} (hguide : IsGuideOn G F) (hk : 1 <= k) (i : Fin k)
    {base bOrig bOH bCopy : Nat} (hbBO : base <= bOrig) (hbOC : bOrig <= bOH) (hbCC : bOH <= bCopy)
    (originPeb : Fin P) (saveHead origHead : Fin k -> Fin P)
    (origPeb copyPeb : Fin G.numPebbles -> Fin P)
    (hinjS : forall r1 r2, saveHead r1 = saveHead r2 -> r1 = r2)
    (hinjO : forall x y, origPeb x = origPeb y -> x = y)
    (hinjOH : forall r1 r2, origHead r1 = origHead r2 -> r1 = r2)
    (hinjC : forall x y, copyPeb x = copyPeb y -> x = y)
    (hgeS : forall r : Fin k, base <= (saveHead r).val)
    (hltS : forall r : Fin k, (saveHead r).val < bOrig)
    (hgeO : forall x : Fin G.numPebbles, bOrig <= (origPeb x).val)
    (hltO : forall x : Fin G.numPebbles, (origPeb x).val < bOH)
    (hgeOH : forall r : Fin k, bOH <= (origHead r).val)
    (hltOH : forall r : Fin k, (origHead r).val < bCopy)
    (hgeC : forall x : Fin G.numPebbles, bCopy <= (copyPeb x).val)
    {g : LabeledGraph numSyms} (hg : F g) (origin : Fin g.numNodes)
    (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha) (hbnd : GStackBounded base alpha)
    (horig : Membership.mem alpha (Prod.mk originPeb origin)) :
    let hSguide := gStratify_isGuideOn hguide
    let ord := guideNodeOrder hSguide.1 hk g origin (hSguide.2 g hg origin).2
    let B := gJumpMoveHeadGuideSucc G hk i originPeb saveHead origHead origPeb copyPeb
    (forall v : Fin g.numNodes, ord.succ (u i) = some v ->
      GReach B.toGNPWA g (GConfig.mk B.entry u alpha)
        (GConfig.mk B.exitT (gUpdateHead u i v) alpha)) /\
    (ord.succ (u i) = none ->
      GReach B.toGNPWA g (GConfig.mk B.entry u alpha)
        (GConfig.mk B.exitF (gUpdateHead u i origin) alpha)) := by
  let S := gStratify G
  have hSguide : IsGuideOn S F := gStratify_isGuideOn hguide
  have hSdet : S.IsDet := hSguide.1
  have hgo := hSguide.2 g hg origin
  let tr := guideRun S g origin
  let T := guideHaltTime hSdet g origin hgo.1
  have hTspec := guideHaltTime_spec hSdet g origin hgo.1
  let t1 := firstVisitStep hSdet g origin hgo.2 (u i)
  have ht1Spec := firstVisitStep_spec hSdet g origin hgo.2 (u i)
  have ht1LeT : t1 <= T := firstVisitStep_le_haltTime hSdet g origin hgo.1 hgo.2 (u i)
  let alpha1 := gPushTuple u saveHead alpha
  have hdisjS : forall r : Fin k, Not (Membership.mem (alpha.map Prod.fst) (saveHead r)) :=
    fun r => not_mem_fst_of_gStackBounded hbnd (hgeS r)
  have hdrop := gDropTuple_reach hinjS g u alpha hdisjS
  have hnd1 : GStackNodup alpha1 := gStackNodup_pushTuple u hinjS hnd hdisjS
  have hbnd1 : GStackBounded bOrig alpha1 :=
    gStackBounded_pushTuple u hltS (gStackBounded_mono hbBO hbnd)
  have horig1 : Membership.mem alpha1 (Prod.mk originPeb origin) :=
    (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr horig)
  have hsave1 : forall r : Fin k, Membership.mem alpha1 (Prod.mk (saveHead r) (u r)) := fun r =>
    (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro r (And.intro rfl rfl)))
  have hjmpOrig := gJumpAllToPebble_reach originPeb g u origin alpha1 hnd1 horig1
  have hphase1 : forall (res : Bool) (uOut : Fin k -> Fin g.numNodes),
      GReach (gJumpPhase2 G hk i originPeb saveHead origHead origPeb copyPeb (tr t1).state).toGNPWA g
        (GConfig.mk (gJumpPhase2 G hk i originPeb saveHead origHead origPeb copyPeb (tr t1).state).entry
          (tr t1).heads (gMapStackPeb origPeb (tr t1).stack ++ alpha1))
        (GConfig.mk (if res then
            (gJumpPhase2 G hk i originPeb saveHead origHead origPeb copyPeb (tr t1).state).exitT
          else
            (gJumpPhase2 G hk i originPeb saveHead origHead origPeb copyPeb (tr t1).state).exitF)
          uOut alpha) ->
      GReach (gJumpMoveHeadGuideSucc G hk i originPeb saveHead origHead origPeb copyPeb).toGNPWA g
        (GConfig.mk (gJumpMoveHeadGuideSucc G hk i originPeb saveHead origHead origPeb copyPeb).entry
          u alpha)
        (GConfig.mk (if res then
            (gJumpMoveHeadGuideSucc G hk i originPeb saveHead origHead origPeb copyPeb).exitT
          else
            (gJumpMoveHeadGuideSucc G hk i originPeb saveHead origHead origPeb copyPeb).exitF)
          uOut alpha) := fun res uOut hp2 => by
    have hgr1 := gRunGuide_reach_check_hit (M := gStratify G) hSdet
      (base := bOrig) (pebMap := origPeb)
      hinjO hgeO (fun _ => gSomeHeadOnPebble (saveHead i))
      (gJumpPhase2 G hk i originPeb saveHead origHead origPeb copyPeb)
      (fun _ => gBlockConst false) g alpha1 hbnd1 tr 0 t1 (Nat.zero_le t1)
      (fun t _ hlt => guideRun_step_of_not_halting S g origin t
        (hTspec.2 t (Nat.lt_of_lt_of_le hlt ht1LeT)))
      (fun t _ _ => (stratGuideRun_invariants G g origin t).2.2)
      (fun t _ hlt =>
        have hinvT := stratGuideRun_invariants G g origin t
        have hndT : GStackNodup (gMapStackPeb origPeb (tr t).stack ++ alpha1) :=
          gStackNodup_mapStack_append hinjO hgeO hinvT.2.1 hnd1 hbnd1
        (gSomeHeadOnPebble_reach (saveHead i) g (tr t).heads (u i) _ hndT
          (mem_gMapStackPeb_append_right origPeb _ (hsave1 i))).2 (ht1Spec.2 t hlt))
      (uHit := (tr t1).heads) (uOut := uOut) (alphaOut := alpha) (res := res)
      (have hinv1 := stratGuideRun_invariants G g origin t1
       have hndT1 : GStackNodup (gMapStackPeb origPeb (tr t1).stack ++ alpha1) :=
         gStackNodup_mapStack_append hinjO hgeO hinv1.2.1 hnd1 hbnd1
       (gSomeHeadOnPebble_reach (saveHead i) g (tr t1).heads (u i) _ hndT1
         (mem_gMapStackPeb_append_right origPeb _ (hsave1 i))).1 ht1Spec.1)
      hp2
    dsimp only at hgr1
    exact gBlockAnd_reach_true (res := res) g hdrop
      (gBlockAnd_reach_true (res := res) g hjmpOrig hgr1)
  constructor
  . intro v hsucc
    have hfv := (guideSucc_eq_some_iff_fvs hSdet hk g origin hgo.2 (u i) v).mp hsucc
    let tHit := firstVisitStep hSdet g origin hgo.2 v
    have htHitLeT : tHit <= T := firstVisitStep_le_haltTime hSdet g origin hgo.1 hgo.2 v
    refine hphase1 true (gUpdateHead u i v) ?_
    exact gRunGuide_reach_step_hit (M := gStratify G) hSdet
      (base := bOrig) (pebMap := origPeb)
      hinjO hgeO (gJumpStepCheck G hk i originPeb saveHead origHead origPeb copyPeb)
      (fun q' => gBlockAnd (gUnwindCanon origPeb (gStratDepth G.numStates G.numPebbles q')
          (gStratDepth_le G.numStates G.numPebbles q'))
        (gRetrieveTuple saveHead))
      (fun qH => gBlockNeg (gBlockAnd (gUnwindCanon origPeb (gStratDepth G.numStates G.numPebbles qH)
          (gStratDepth_le G.numStates G.numPebbles qH))
        (gBlockAnd (gJumpUpdateHead i originPeb saveHead) (gRetrieveTuple saveHead))))
      g alpha1 hbnd1 tr t1 tHit hfv.1
      (fun t _ hlt => guideRun_step_of_not_halting S g origin t
        (hTspec.2 t (Nat.lt_of_lt_of_le hlt htHitLeT)))
      (fun t _ _ => (stratGuideRun_invariants G g origin t).2.2)
      (fun t hgt hlt => (gJumpStepCheck_reach hguide hk i hbOC hbCC originPeb saveHead origHead
          origPeb copyPeb hinjO hinjOH hinjC hgeO hltO hgeOH hltOH hgeC hg origin u alpha1
          hnd1 hbnd1 horig1 hsave1 t (Nat.le_trans (Nat.le_of_lt hlt) htHitLeT)).2
        (fun j hEq => by
          dsimp only [t1, tHit] at hgt hlt
          rw [hEq] at hgt hlt
          have hle := hfv.2 _ hgt
          omega))
      (uHit := gUpdateHead u i v) (uOut := gUpdateHead u i v) (alphaOut := alpha) (res := true)
      ((gJumpStepCheck_reach hguide hk i hbOC hbCC originPeb saveHead origHead
          origPeb copyPeb hinjO hinjOH hinjC hgeO hltO hgeOH hltOH hgeC hg origin u alpha1
          hnd1 hbnd1 horig1 hsave1 tHit htHitLeT).1 v rfl)
      (gBlockAnd_reach_true (res := true) g
        (gUnwindCanon_reach origPeb g (gUpdateHead u i v) alpha1 _ _ (tr tHit).stack
          (stratGuideRun_invariants G g origin tHit).1)
        (gRetrieveTuple_reach saveHead g (gUpdateHead u i v) u alpha))
  . intro hnone
    have hmax := (guideSucc_eq_none_iff_fvs hSdet hk g origin hgo.2 (u i)).mp hnone
    refine hphase1 false (gUpdateHead u i origin) ?_
    exact gRunGuide_reach_step_halt (M := gStratify G) hSdet
      (base := bOrig) (pebMap := origPeb)
      hinjO hgeO (gJumpStepCheck G hk i originPeb saveHead origHead origPeb copyPeb)
      (fun q' => gBlockAnd (gUnwindCanon origPeb (gStratDepth G.numStates G.numPebbles q')
          (gStratDepth_le G.numStates G.numPebbles q'))
        (gRetrieveTuple saveHead))
      (fun qH => gBlockNeg (gBlockAnd (gUnwindCanon origPeb (gStratDepth G.numStates G.numPebbles qH)
          (gStratDepth_le G.numStates G.numPebbles qH))
        (gBlockAnd (gJumpUpdateHead i originPeb saveHead) (gRetrieveTuple saveHead))))
      g alpha1 hbnd1 tr t1 T ht1LeT
      (fun t _ hlt => guideRun_step_of_not_halting S g origin t (hTspec.2 t hlt))
      (fun t _ _ => (stratGuideRun_invariants G g origin t).2.2)
      (fun t hgt hle => (gJumpStepCheck_reach hguide hk i hbOC hbCC originPeb saveHead origHead
          origPeb copyPeb hinjO hinjOH hinjC hgeO hltO hgeOH hltOH hgeC hg origin u alpha1
          hnd1 hbnd1 horig1 hsave1 t hle).2
        (fun j hEq => by
          dsimp only [t1] at hgt
          rw [hEq] at hgt
          have hleMax := hmax ((guideRun (gStratify G) g origin t).heads j)
          omega))
      hTspec.1
      (uOut := gUpdateHead u i origin) (alphaOut := alpha) (res := false)
      (by
        have huw := gUnwindCanon_reach origPeb g (tr T).heads alpha1 _ _ (tr T).stack
          (stratGuideRun_invariants G g origin T).1
        have hjmp := gJumpUpdateHead_reach i originPeb saveHead g (tr T).heads u origin alpha1
          hnd1 horig1 hsave1
        have hret := gRetrieveTuple_reach saveHead g (gUpdateHead u i origin) u alpha
        exact gBlockNeg_reach g (gBlockAnd_reach_true (res := true) g huw
          (gBlockAnd_reach_true (res := true) g hjmp hret)))

/-- Concrete jump-enabled `GraphOrderToolkit F k false` built from any `k`-head guide `G` on `F`
(`1 <= k`, Theorem 7.4), requiring `2 * k + 2 * G.numPebbles` scratch pebbles above `base`. -/
noncomputable def kSearchableJumpToolkit {numSyms k : Nat} {F : GraphFamily numSyms}
    (G : GNPWA numSyms k) (hguide : IsGuideOn G F) (hk : 1 <= k) :
    GraphOrderToolkit F k false where
  extraPebbles := 2 * k + 2 * G.numPebbles
  nodeOrder := fun g hg origin =>
    guideNodeOrder (gStratify_isGuideOn hguide).1 hk g origin
      ((gStratify_isGuideOn hguide).2 g hg origin).2
  nodeOrder_min := fun _ _ _ => rfl
  moveHeadToOrigin := fun P base hb hP i => gBlockOp (.jump i (Fin.mk 0 (by omega)))
  moveHeadToOrigin_detWF := fun P base hb hP i =>
    gBlockOp_detWF (.jump i (Fin.mk 0 (by omega))) base trivial
  moveHeadToOrigin_noJumps := fun h => by cases h
  moveHeadToOrigin_reach := fun P base hb hP i g _ origin u alpha hnd _ horig =>
    gBlockOp_reach_jump i (Fin.mk 0 (by omega)) g u alpha
      ((gStackLookup_eq_some_iff_mem alpha hnd (Fin.mk 0 (by omega)) origin).mpr horig)
  moveHeadToPebble := fun P base hb hP i p _ => gBlockOp (.jump i p)
  moveHeadToPebble_detWF := fun P base hb hP i p _ => gBlockOp_detWF (.jump i p) base trivial
  moveHeadToPebble_noJumps := fun h => by cases h
  moveHeadToPebble_reach := fun P base hb hP i p _ g _ _ target u alpha hnd _ _ ht =>
    gBlockOp_reach_jump i p g u alpha ((gStackLookup_eq_some_iff_mem alpha hnd p target).mpr ht)
  moveHeadGuideSucc := fun P base hb hP i =>
    let originPeb : Fin P := Fin.mk 0 (by omega)
    let saveHead : Fin k -> Fin P :=
      fun r => Fin.mk (base + r.val) (by have := r.isLt; omega)
    let origPeb : Fin G.numPebbles -> Fin P :=
      fun x => Fin.mk (base + k + x.val) (by have := x.isLt; omega)
    let origHead : Fin k -> Fin P :=
      fun r => Fin.mk (base + k + G.numPebbles + r.val) (by have := r.isLt; omega)
    let copyPeb : Fin G.numPebbles -> Fin P :=
      fun x => Fin.mk (base + 2 * k + G.numPebbles + x.val) (by have := x.isLt; omega)
    gJumpMoveHeadGuideSucc G hk i originPeb saveHead origHead origPeb copyPeb
  moveHeadGuideSucc_detWF := fun P base hb hP i =>
    gJumpMoveHeadGuideSucc_detWF G hk i (Fin.mk 0 (by omega))
      (fun r => by dsimp only; omega) (fun x => by dsimp only; omega)
      (fun r => by dsimp only; omega) (fun x => by dsimp only; omega)
  moveHeadGuideSucc_noJumps := fun h => by cases h
  moveHeadGuideSucc_reach := fun P base hb hP i g hg origin u alpha hnd hbnd horig =>
    gJumpMoveHeadGuideSucc_reach hguide hk i
      (bOrig := base + k) (bOH := base + k + G.numPebbles) (bCopy := base + 2 * k + G.numPebbles)
      (by omega) (by omega) (by omega)
      (Fin.mk 0 (by omega))
      (fun r => Fin.mk (base + r.val) (by have := r.isLt; omega))
      (fun r => Fin.mk (base + k + G.numPebbles + r.val) (by have := r.isLt; omega))
      (fun x => Fin.mk (base + k + x.val) (by have := x.isLt; omega))
      (fun x => Fin.mk (base + 2 * k + G.numPebbles + x.val) (by have := x.isLt; omega))
      (fun r1 r2 h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun x y h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun r1 r2 h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun x y h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun r => by dsimp only; omega) (fun r => by dsimp only; have := r.isLt; omega)
      (fun x => by dsimp only; omega) (fun x => by dsimp only; have := x.isLt; omega)
      (fun r => by dsimp only; omega) (fun r => by dsimp only; have := r.isLt; omega)
      (fun x => by dsimp only; omega)
      hg origin u alpha hnd hbnd horig

end PNP.EngelfrietH07GraphGuideToolkitCore
