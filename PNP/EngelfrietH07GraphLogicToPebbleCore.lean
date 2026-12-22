/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EngelfrietH07TreeAndLogicCore
import PNP.EngelfrietH07PebbleBlockCore
import PNP.EngelfrietH07StratificationCore
import PNP.EngelfrietH07SearchableGraphCore
import PNP.EngelfrietH07SearchableFamiliesCore
import PNP.EngelfrietH07GraphLemma71Core
import PNP.EngelfrietH07GraphBlockCore
import PNP.EngelfrietH07GuideOrderCore
import PNP.EngelfrietH07GraphGuideToolkitCore

/-!
# Logic to Graph-Walking Pebble Automata over `GraphOrderToolkit` (Engelfriet-Hoogeboom 2007, Section 7)

This module constructs the parametric logic-to-automata compilers over `GraphOrderToolkit`
underlying Theorems 7.3 and 7.4 (Section 7, pp. 21-23) of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Main Components

1. **Parametric Deterministic Compiler (`FO+DTC^k <= DPW_k A` over `GraphOrderToolkit`):**
   - Inductive compilation `compileGFODTC` of all `GIsDTCOn F` graph formulas (atoms `lab`, `edg`,
     `eq`, Booleans, quantifiers, and repaired `3k`-pebble Sipser `t_k(v)` backward DFS over
     `GraphOrderToolkit`), wrapped via `gDetAutToSentenceBlock` into always-halting,
     start-independent sentence automata (`tk_foDTC_alwaysHalts`) preserving `NoJumps` whenever
     `noJumpsReq = true`.
2. **Parametric Positive Nondeterministic Compiler (`FO+posTC^k <= NPW_k A`):**
   - Inductive compilation `compileGNNFPosTC` of all `GIsNNFPosTC` graph formulas using forward
     `2k`-pebble path guessing (`compileGTCPos`), composed with `toGNNFPosTC` and wrapped into
     start-independent sentence automata (`tk_foPosTC_subseteq_npwkA`) preserving `NoJumps`.
-/

set_option autoImplicit false

open PNP.EngelfrietH07TreeAndLogicCore
open PNP.EngelfrietH07PebbleBlockCore
open PNP.EngelfrietH07StratificationCore
open PNP.EngelfrietH07SearchableGraphCore
open PNP.EngelfrietH07SearchableFamiliesCore
open PNP.EngelfrietH07GraphLemma71Core
open PNP.EngelfrietH07GraphBlockCore
open PNP.EngelfrietH07GuideOrderCore
open PNP.EngelfrietH07GraphGuideToolkitCore

namespace PNP.EngelfrietH07GraphLogicToPebbleCore

/-! ## Section 1: Parametric `FO+DTC^k` Compiler over `GraphOrderToolkit` -/

/-- Value-preserving pebble index lift `Fin P1 -> Fin P2` when `P1 <= P2`. -/
def gFinLift {P1 P2 : Nat} (h : P1 <= P2) (x : Fin P1) : Fin P2 :=
  Fin.mk x.val (Nat.lt_of_lt_of_le x.isLt h)

/-- `gFinLift` is injective. -/
theorem gFinLift_inj {P1 P2 : Nat} (h : P1 <= P2) (x y : Fin P1)
    (heq : gFinLift h x = gFinLift h y) : x = y :=
  Fin.ext (by have hv := congrArg Fin.val heq; dsimp only [gFinLift] at hv; exact hv)

/-- Stack `alpha` stores `origin` at pebble `0` and `env 0, ..., env (n - 1)` at pebbles `1..n`
below frozen base `n + 1`. -/
def GStackEnv {numSyms n P : Nat} {g : LabeledGraph numSyms}
    (hle : n + 1 <= P) (origin : Fin g.numNodes) (env : Fin n -> Fin g.numNodes)
    (alpha : GPebStack g P) : Prop :=
  GStackNodup alpha /\ GStackBounded (n + 1) alpha /\
  Membership.mem alpha (Prod.mk (Fin.mk 0 (by omega)) origin) /\
  forall i : Fin n,
    Membership.mem alpha (Prod.mk (Fin.mk (i.val + 1) (by have := i.isLt; omega)) (env i))

/-- Canonical stack storing `origin` at pebble `0` and `env 0, ..., env (r - 1)` at pebbles `1..r`. -/
def gEnvStackAux {numSyms n P : Nat} {g : LabeledGraph numSyms}
    (hle : n + 1 <= P) (origin : Fin g.numNodes) (env : Fin n -> Fin g.numNodes) :
    (r : Nat) -> r <= n -> GPebStack g P
  | 0, _ => [Prod.mk (Fin.mk 0 (by omega)) origin]
  | r + 1, hr =>
    Prod.mk (Fin.mk (r + 1) (by omega)) (env (Fin.mk r hr)) ::
      gEnvStackAux hle origin env r (Nat.le_of_succ_le hr)

/-- Canonical duplicate-free pebble stack representing `(origin, env)`. -/
def gEnvStack {numSyms n P : Nat} {g : LabeledGraph numSyms}
    (hle : n + 1 <= P) (origin : Fin g.numNodes) (env : Fin n -> Fin g.numNodes) :
    GPebStack g P :=
  gEnvStackAux hle origin env n (Nat.le_refl n)

/-- Membership characterization of `gEnvStackAux`. -/
theorem mem_gEnvStackAux_iff {numSyms n P : Nat} {g : LabeledGraph numSyms}
    (hle : n + 1 <= P) (origin : Fin g.numNodes) (env : Fin n -> Fin g.numNodes) :
    forall (r : Nat) (hr : r <= n) (x : Fin P) (w : Fin g.numNodes),
      Membership.mem (gEnvStackAux hle origin env r hr) (Prod.mk x w) <->
        (x.val = 0 /\ w = origin) \/
        (Exists fun h1 : 1 <= x.val => Exists fun h2 : x.val <= r =>
          w = env (Fin.mk (x.val - 1) (by omega)))
  | 0, _, x, w => by
    unfold gEnvStackAux
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    . intro h
      exact Or.inl (And.intro (congrArg Fin.val h.1) h.2)
    . intro h
      cases h with
      | inl h0 => exact And.intro (Fin.ext h0.1) h0.2
      | inr hpos =>
        cases hpos with | intro h1 h2 => cases h2 with | intro hle0 _ => omega
  | r + 1, hr, x, w => by
    unfold gEnvStackAux
    rw [List.mem_cons, Prod.mk.injEq,
      mem_gEnvStackAux_iff hle origin env r (Nat.le_of_succ_le hr)]
    constructor
    . intro h
      cases h with
      | inl hh =>
        have hxv : x.val = r + 1 := congrArg Fin.val hh.1
        refine Or.inr (Exists.intro (by omega) (Exists.intro (by omega) ?_))
        have hfe : Fin.mk (x.val - 1) (by omega) = Fin.mk r hr := Fin.ext (by dsimp only; omega)
        rw [hfe]
        exact hh.2
      | inr ht =>
        cases ht with
        | inl h0 => exact Or.inl h0
        | inr hpos =>
          cases hpos with | intro h1 h2 => cases h2 with | intro hler hw =>
            exact Or.inr (Exists.intro h1 (Exists.intro (Nat.le_succ_of_le hler) hw))
    . intro h
      cases h with
      | inl h0 => exact Or.inr (Or.inl h0)
      | inr hpos =>
        cases hpos with | intro h1 h2 => cases h2 with | intro hler hw =>
          by_cases hxr : x.val = r + 1
          . refine Or.inl (And.intro (Fin.ext hxr) ?_)
            have hfe : Fin.mk (x.val - 1) (by omega) = Fin.mk r hr := Fin.ext (by dsimp only; omega)
            rw [<- hfe]
            exact hw
          . exact Or.inr (Or.inr (Exists.intro h1 (Exists.intro (by omega) hw)))

/-- `gEnvStackAux` satisfies `GStackNodup`. -/
theorem gStackNodup_gEnvStackAux {numSyms n P : Nat} {g : LabeledGraph numSyms}
    (hle : n + 1 <= P) (origin : Fin g.numNodes) (env : Fin n -> Fin g.numNodes) :
    forall (r : Nat) (hr : r <= n), GStackNodup (gEnvStackAux hle origin env r hr)
  | 0, _ => by unfold gEnvStackAux GStackNodup; simp
  | r + 1, hr => by
    unfold gEnvStackAux GStackNodup
    simp only [List.map_cons, List.nodup_cons]
    refine And.intro (fun hm => ?_)
      (gStackNodup_gEnvStackAux hle origin env r (Nat.le_of_succ_le hr))
    cases List.mem_map.mp hm with | intro pr hpr =>
      have hv := congrArg Fin.val hpr.2
      dsimp only at hv
      cases (mem_gEnvStackAux_iff hle origin env r (Nat.le_of_succ_le hr) pr.1 pr.2).mp hpr.1 with
      | inl h0 => omega
      | inr hpos =>
        cases hpos with | intro _ h2 => cases h2 with | intro hler _ => omega

/-- `gEnvStack` satisfies `GStackEnv`. -/
theorem gStackEnv_gEnvStack {numSyms n P : Nat} {g : LabeledGraph numSyms}
    (hle : n + 1 <= P) (origin : Fin g.numNodes) (env : Fin n -> Fin g.numNodes) :
    GStackEnv hle origin env (gEnvStack hle origin env) := by
  refine And.intro (gStackNodup_gEnvStackAux hle origin env n (Nat.le_refl n))
    (And.intro ?_ (And.intro ?_ ?_))
  . intro p w hm
    cases (mem_gEnvStackAux_iff hle origin env n (Nat.le_refl n) p w).mp hm with
    | inl h0 => omega
    | inr hpos => cases hpos with | intro _ h2 => cases h2 with | intro hlen _ => omega
  . exact (mem_gEnvStackAux_iff hle origin env n (Nat.le_refl n) _ _).mpr (Or.inl (And.intro rfl rfl))
  . intro i
    refine (mem_gEnvStackAux_iff hle origin env n (Nat.le_refl n) _ _).mpr
      (Or.inr (Exists.intro (by dsimp only; omega) (Exists.intro (by dsimp only; have := i.isLt; omega) ?_)))
    have hfe : Fin.mk (i.val + 1 - 1) (by have := i.isLt; omega) = i := Fin.ext (by dsimp only; omega)
    rw [hfe]

/-- Build `GStackCompat` from `gEnvStack` into any duplicate-free ambient stack `beta`. -/
theorem gStackCompat_of_gEnvStack {numSyms n1 P1 P2 : Nat} {g : LabeledGraph numSyms}
    (hle1 : n1 + 1 <= P1) (f : Fin P1 -> Fin P2) (hinj : forall x y, f x = f y -> x = y)
    (origin : Fin g.numNodes) (env1 : Fin n1 -> Fin g.numNodes)
    {beta : GPebStack g P2} (hnd : GStackNodup beta)
    (horig : Membership.mem beta (Prod.mk (f (Fin.mk 0 (by omega))) origin))
    (hmem : forall i : Fin n1,
      Membership.mem beta (Prod.mk (f (Fin.mk (i.val + 1) (by have := i.isLt; omega))) (env1 i)))
    (hfree : forall x : Fin P1, n1 + 1 <= x.val -> Not (Membership.mem (beta.map Prod.fst) (f x))) :
    GStackCompat (n1 + 1) f (gEnvStack hle1 origin env1) beta := by
  have hse := gStackEnv_gEnvStack hle1 origin env1
  refine gStackCompat_of_nodup (n1 + 1) f hinj hse.1 hnd hse.2.1 (fun x hx w => ?_) hfree
  unfold gEnvStack
  rw [mem_gEnvStackAux_iff]
  by_cases hx0 : x.val = 0
  . have hfx : f (Fin.mk 0 (by omega)) = f x := congrArg f (Fin.ext hx0.symm)
    rw [hfx] at horig
    constructor
    . intro h
      cases h with
      | inl h0 => rw [h0.2]; exact horig
      | inr hpos => cases hpos with | intro h1 _ => omega
    . intro hb
      exact Or.inl (And.intro hx0 ((mem_gStack_iff_eq hnd horig).mp hb))
  . have hiLt : x.val - 1 < n1 := by omega
    have hfx : f (Fin.mk (x.val - 1 + 1) (by omega)) = f x := congrArg f (Fin.ext (by dsimp only; omega))
    have hm := hmem (Fin.mk (x.val - 1) hiLt)
    rw [hfx] at hm
    constructor
    . intro h
      cases h with
      | inl h0 => exact absurd h0.1 hx0
      | inr hpos =>
        cases hpos with | intro _ h2 => cases h2 with | intro _ hw =>
          rw [hw]
          exact hm
    . intro hb
      refine Or.inr (Exists.intro (by omega) (Exists.intro (by omega) ?_))
      exact (mem_gStack_iff_eq hnd hm).mp hb

/-- Resetting head `i` of `gUpdateHead (constTuple k origin) i w` back to `origin` recovers
`constTuple k origin`. -/
theorem gUpdateHead_constTuple_reset {numSyms k : Nat} {g : LabeledGraph numSyms}
    (origin : Fin g.numNodes) (i : Fin k) (w : Fin g.numNodes) :
    gUpdateHead (gUpdateHead (constTuple k origin) i w) i origin = constTuple k origin := by
  rw [gUpdateHead_twice]
  funext h
  unfold gUpdateHead constTuple
  by_cases hh : h = i
  . simp only [hh, ite_true]
  . simp only [hh, ite_false]

/-- Setting head `i` of `constTuple k origin` to `origin` leaves it unchanged. -/
theorem gUpdateHead_constTuple_self {numSyms k : Nat} {g : LabeledGraph numSyms}
    (origin : Fin g.numNodes) (i : Fin k) :
    gUpdateHead (constTuple k origin) i origin = constTuple k origin := by
  funext h
  unfold gUpdateHead constTuple
  by_cases hh : h = i
  . simp only [hh, ite_true]
  . simp only [hh, ite_false]

/-- Extend `GStackEnv` by pushing bound variable `n` (at pebble `n + 1`) mapped to `w`. -/
theorem gStackEnv_snoc {numSyms n P : Nat} {g : LabeledGraph numSyms}
    {hle : n + 2 <= P} {origin : Fin g.numNodes} {env : Fin n -> Fin g.numNodes}
    {alpha : GPebStack g P}
    (hse : GStackEnv (Nat.le_trans (Nat.le_succ (n + 1)) hle) origin env alpha)
    (w : Fin g.numNodes) :
    GStackEnv hle origin (snocEnv env w) (Prod.mk (Fin.mk (n + 1) hle) w :: alpha) := by
  refine And.intro (gStackNodup_cons_of_bounded hse.1 hse.2.1 (Nat.le_refl (n + 1)) w)
    (And.intro (gStackBounded_cons (Nat.le_succ (n + 1)) hse.2.1 (Nat.lt_succ_self (n + 1)) w)
      (And.intro (List.Mem.tail _ hse.2.2.1) (fun i => ?_)))
  unfold snocEnv
  by_cases hi : i.val < n
  . simp only [hi, dite_true]
    exact List.Mem.tail _ (hse.2.2.2 (Fin.mk i.val hi))
  . simp only [hi, dite_false]
    have hpe : Fin.mk (i.val + 1) (by have := i.isLt; omega) = Fin.mk (n + 1) hle :=
      Fin.ext (by dsimp only; have := i.isLt; omega)
    rw [hpe]
    exact List.Mem.head _

/-- Execution of `gBlockOr B0 B1` when `B0` exits `T`. -/
theorem gBlockOr_reach_true {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) {u0 u1 : Fin k -> Fin g.numNodes}
    {a0 a1 : GPebStack g P}
    (hr0 : GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitT u1 a1)) :
    GReach (gBlockOr B0 B1).toGNPWA g (GConfig.mk (gBlockOr B0 B1).entry u0 a0)
      (GConfig.mk (gBlockOr B0 B1).exitT u1 a1) :=
  gBlockBranch_reach_true (B1 := gBlockConst true) (B2 := B1) (res := true) g hr0 (RTC.refl _)

/-- Execution of `gBlockOr B0 B1` when `B0` exits `F` and `B1` exits `res`. -/
theorem gBlockOr_reach_false {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) {u0 u1 u2 : Fin k -> Fin g.numNodes}
    {a0 a1 a2 : GPebStack g P} {res : Bool}
    (hr0 : GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitF u1 a1))
    (hr1 : GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1)
      (GConfig.mk (if res then B1.exitT else B1.exitF) u2 a2)) :
    GReach (gBlockOr B0 B1).toGNPWA g (GConfig.mk (gBlockOr B0 B1).entry u0 a0)
      (GConfig.mk (if res then (gBlockOr B0 B1).exitT
        else (gBlockOr B0 B1).exitF) u2 a2) :=
  gBlockBranch_reach_false (B1 := gBlockConst true) g hr0 hr1

/-- Always-halting deterministic formula block realizing `phi : GFormula numSyms k n` over
a `GraphOrderToolkit F k nj`. -/
structure GDetFormulaAut {numSyms k n : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (phi : GFormula numSyms k n) where
  -- Number of pebbles used by the deterministic block.
  numPebbles : Nat
  -- Pebble `0` (`origin`) and free-variable pebbles `1..n` fit inside `numPebbles`.
  hle : n + 1 <= numPebbles
  -- Deterministic two-exit graph block deciding `phi`.
  blk : GBlock numSyms k numPebbles
  -- Deterministic well-formedness above frozen base `n + 1`.
  detWF : blk.DetWF (n + 1)
  -- `NoJumps` guarantee whenever `nj = true`.
  noJumps : nj = true -> blk.NoJumps
  -- Always-halting head- and stack-preserving correctness specification on `F`.
  spec : forall (g : LabeledGraph numSyms), F g -> forall (origin : Fin g.numNodes)
      (env : Fin n -> Fin g.numNodes) (alpha : GPebStack g numPebbles),
    GStackEnv hle origin env alpha ->
    (evalGFormula g phi env ->
      GReach blk.toGNPWA g (GConfig.mk blk.entry (constTuple k origin) alpha)
        (GConfig.mk blk.exitT (constTuple k origin) alpha)) /\
    (Not (evalGFormula g phi env) ->
      GReach blk.toGNPWA g (GConfig.mk blk.entry (constTuple k origin) alpha)
        (GConfig.mk blk.exitF (constTuple k origin) alpha))

/-- Lift a `GDetFormulaAut` to a larger pebble count `P' >= D.numPebbles`. -/
def liftGDetAut {numSyms k n : Nat} {F : GraphFamily numSyms} {nj : Bool}
    {tk : GraphOrderToolkit F k nj} {phi : GFormula numSyms k n}
    (D : GDetFormulaAut tk phi) (P' : Nat) (hP : D.numPebbles <= P') :
    GDetFormulaAut tk phi where
  numPebbles := P'
  hle := Nat.le_trans D.hle hP
  blk := gRemapPebbles (gFinLift hP) D.blk
  detWF := gRemapPebbles_detWF (f := gFinLift hP) (fun _ hx => hx) D.detWF
  noJumps := fun hnj => gRemapPebbles_noJumps (gFinLift hP) (D.noJumps hnj)
  spec := fun g hg origin env alpha hse => by
    have hcmp : GStackCompat (n + 1) (gFinLift hP) (gEnvStack D.hle origin env) alpha :=
      gStackCompat_of_gEnvStack D.hle (gFinLift hP) (gFinLift_inj hP) origin env hse.1
        hse.2.2.1 (fun i => hse.2.2.2 i) (fun x hx => not_mem_fst_of_gStackBounded hse.2.1 hx)
    have hs := D.spec g hg origin env (gEnvStack D.hle origin env)
      (gStackEnv_gEnvStack D.hle origin env)
    exact And.intro
      (fun hp => gRemapPebbles_reach D.detWF.1.2.2.2 g hcmp (hs.1 hp))
      (fun hnp => gRemapPebbles_reach D.detWF.1.2.2.2 g hcmp (hs.2 hnp))

/-- Guide-order existential scan over `B1` using bound pebble `n + 1` on head `0`. -/
def gExScanBlock {numSyms k n P : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hk : 1 <= k)
    (hP : n + 2 + tk.extraPebbles <= P) (B1 : GBlock numSyms k P) : GBlock numSyms k P :=
  let h0 : Fin k := Fin.mk 0 hk
  let xn : Fin P := Fin.mk (n + 1) (by omega)
  let toOrig := tk.moveHeadToOrigin P (n + 2) (by omega) hP h0
  let restore := gBlockAnd (tk.moveHeadToPebble P (n + 2) (by omega) hP h0 xn (Nat.lt_succ_self _))
    (gBlockOp (.retrieve xn))
  let body := gBlockAnd (gBlockOp (.drop h0 xn))
    (gBlockAnd toOrig (gBlockBranch B1 restore (gBlockNeg restore)))
  let loop := gBlockLoop2 body (tk.moveHeadGuideSucc P (n + 2) (by omega) hP h0)
  gBlockBranch loop toOrig (gBlockNeg toOrig)

/-- `gExScanBlock` preserves `DetWF (n + 1)` when `B1` is `DetWF (n + 2)`. -/
theorem gExScanBlock_detWF {numSyms k n P : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hk : 1 <= k)
    (hP : n + 2 + tk.extraPebbles <= P) {B1 : GBlock numSyms k P} (h1 : B1.DetWF (n + 2)) :
    (gExScanBlock tk hk hP B1).DetWF (n + 1) := by
  have h1' : B1.DetWF (n + 1) := GBlock.detWF_mono (Nat.le_succ (n + 1)) h1
  have hto := GBlock.detWF_mono (Nat.le_succ (n + 1))
    (tk.moveHeadToOrigin_detWF P (n + 2) (by omega) hP (Fin.mk 0 hk))
  have hres := gBlockAnd_detWF
    (GBlock.detWF_mono (Nat.le_succ (n + 1))
      (tk.moveHeadToPebble_detWF P (n + 2) (by omega) hP (Fin.mk 0 hk)
        (Fin.mk (n + 1) (by omega)) (Nat.lt_succ_self _)))
    (gBlockOp_detWF (.retrieve (Fin.mk (n + 1) (by omega))) (n + 1) (Nat.le_refl _))
  have hbody := gBlockAnd_detWF
    (gBlockOp_detWF (.drop (Fin.mk 0 hk) (Fin.mk (n + 1) (by omega))) (n + 1) (Nat.le_refl _))
    (gBlockAnd_detWF hto (gBlockBranch_detWF h1' hres (gBlockNeg_detWF hres)))
  have hsucc := GBlock.detWF_mono (Nat.le_succ (n + 1))
    (tk.moveHeadGuideSucc_detWF P (n + 2) (by omega) hP (Fin.mk 0 hk))
  exact gBlockBranch_detWF (gBlockLoop2_detWF hbody hsucc) hto (gBlockNeg_detWF hto)

/-- `gExScanBlock` preserves `NoJumps` when `nj = true` and `B1.NoJumps`. -/
theorem gExScanBlock_noJumps {numSyms k n P : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hnj : nj = true) (hk : 1 <= k)
    (hP : n + 2 + tk.extraPebbles <= P) {B1 : GBlock numSyms k P} (h1 : B1.NoJumps) :
    (gExScanBlock tk hk hP B1).NoJumps := by
  have hto := tk.moveHeadToOrigin_noJumps hnj P (n + 2) (by omega) hP (Fin.mk 0 hk)
  have hres := gBlockAnd_noJumps
    (tk.moveHeadToPebble_noJumps hnj P (n + 2) (by omega) hP (Fin.mk 0 hk)
      (Fin.mk (n + 1) (by omega)) (Nat.lt_succ_self _))
    (gBlockOp_noJumps (o := .retrieve (Fin.mk (n + 1) (by omega))) trivial)
  have hbody := gBlockAnd_noJumps
    (gBlockOp_noJumps (o := .drop (Fin.mk 0 hk) (Fin.mk (n + 1) (by omega))) trivial)
    (gBlockAnd_noJumps hto (gBlockBranch_noJumps h1 hres (gBlockNeg_noJumps hres)))
  have hsucc := tk.moveHeadGuideSucc_noJumps hnj P (n + 2) (by omega) hP (Fin.mk 0 hk)
  exact gBlockBranch_noJumps (gBlockLoop2_noJumps hbody hsucc) hto (gBlockNeg_noJumps hto)

/-- Execution specification of `gExScanBlock` for any node predicate `Q`. -/
theorem gExScanBlock_reach {numSyms k n P : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hk : 1 <= k)
    (hP : n + 2 + tk.extraPebbles <= P) {B1 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) (hg : F g) (origin : Fin g.numNodes)
    (env : Fin n -> Fin g.numNodes) (alpha : GPebStack g P)
    (hse : GStackEnv (by omega : n + 1 <= P) origin env alpha)
    (Q : Fin g.numNodes -> Prop)
    (hB1 : forall w : Fin g.numNodes,
      let alpha' := Prod.mk (Fin.mk (n + 1) (by omega)) w :: alpha
      (Q w -> GReach B1.toGNPWA g (GConfig.mk B1.entry (constTuple k origin) alpha')
        (GConfig.mk B1.exitT (constTuple k origin) alpha')) /\
      (Not (Q w) -> GReach B1.toGNPWA g (GConfig.mk B1.entry (constTuple k origin) alpha')
        (GConfig.mk B1.exitF (constTuple k origin) alpha'))) :
    ((Exists fun w : Fin g.numNodes => Q w) ->
      GReach (gExScanBlock tk hk hP B1).toGNPWA g
        (GConfig.mk (gExScanBlock tk hk hP B1).entry (constTuple k origin) alpha)
        (GConfig.mk (gExScanBlock tk hk hP B1).exitT (constTuple k origin) alpha)) /\
    ((forall w : Fin g.numNodes, Not (Q w)) ->
      GReach (gExScanBlock tk hk hP B1).toGNPWA g
        (GConfig.mk (gExScanBlock tk hk hP B1).entry (constTuple k origin) alpha)
        (GConfig.mk (gExScanBlock tk hk hP B1).exitF (constTuple k origin) alpha)) := by
  let h0 : Fin k := Fin.mk 0 hk
  let xn : Fin P := Fin.mk (n + 1) (by omega)
  let toOrig := tk.moveHeadToOrigin P (n + 2) (by omega) hP h0
  let restore := gBlockAnd (tk.moveHeadToPebble P (n + 2) (by omega) hP h0 xn (Nat.lt_succ_self _))
    (gBlockOp (.retrieve xn))
  let body := gBlockAnd (gBlockOp (.drop h0 xn))
    (gBlockAnd toOrig (gBlockBranch B1 restore (gBlockNeg restore)))
  let loop := gBlockLoop2 body (tk.moveHeadGuideSucc P (n + 2) (by omega) hP h0)
  let ord := tk.nodeOrder g hg origin
  have hbnd2 : GStackBounded (n + 2) alpha := gStackBounded_mono (Nat.le_succ (n + 1)) hse.2.1
  have hbody : forall w : Fin g.numNodes,
      (Q w -> GReach body.toGNPWA g (GConfig.mk body.entry (gUpdateHead (constTuple k origin) h0 w) alpha)
        (GConfig.mk body.exitT (gUpdateHead (constTuple k origin) h0 w) alpha)) /\
      (Not (Q w) -> GReach body.toGNPWA g
        (GConfig.mk body.entry (gUpdateHead (constTuple k origin) h0 w) alpha)
        (GConfig.mk body.exitF (gUpdateHead (constTuple k origin) h0 w) alpha)) := by
    intro w
    have hnot : Not (Membership.mem (alpha.map Prod.fst) xn) :=
      not_mem_fst_of_gStackBounded hse.2.1 (Nat.le_refl (n + 1))
    have hnd' : GStackNodup (Prod.mk xn w :: alpha) :=
      gStackNodup_cons_of_bounded hse.1 hse.2.1 (Nat.le_refl (n + 1)) w
    have hbnd' : GStackBounded (n + 2) (Prod.mk xn w :: alpha) :=
      gStackBounded_cons (Nat.le_succ (n + 1)) hse.2.1 (Nat.lt_succ_self (n + 1)) w
    have horig' : Membership.mem (Prod.mk xn w :: alpha) (Prod.mk (Fin.mk 0 (by omega)) origin) :=
      List.Mem.tail _ hse.2.2.1
    have hdrop := gBlockOp_reach_drop h0 xn g (gUpdateHead (constTuple k origin) h0 w) alpha hnot
    rw [gUpdateHead_self] at hdrop
    have hto := tk.moveHeadToOrigin_reach P (n + 2) (by omega) hP h0 g hg origin
      (gUpdateHead (constTuple k origin) h0 w) (Prod.mk xn w :: alpha) hnd' hbnd' horig'
    rw [gUpdateHead_constTuple_reset] at hto
    have hres : GReach restore.toGNPWA g
        (GConfig.mk restore.entry (constTuple k origin) (Prod.mk xn w :: alpha))
        (GConfig.mk restore.exitT (gUpdateHead (constTuple k origin) h0 w) alpha) :=
      gBlockAnd_reach_true (res := true) g
        (tk.moveHeadToPebble_reach P (n + 2) (by omega) hP h0 xn (Nat.lt_succ_self _) g hg origin w
          (constTuple k origin) _ hnd' hbnd' horig' (List.Mem.head _))
        (gBlockOp_reach_retrieve xn g _ w alpha)
    constructor
    . intro hq
      exact gBlockAnd_reach_true (res := true) g hdrop
        (gBlockAnd_reach_true (res := true) g hto
          (gBlockBranch_reach_true (res := true) g ((hB1 w).1 hq) hres))
    . intro hnq
      exact gBlockAnd_reach_true (res := false) g hdrop
        (gBlockAnd_reach_true (res := false) g hto
          (gBlockBranch_reach_false (res := false) g ((hB1 w).2 hnq) (gBlockNeg_reach g hres)))
  have hloop : forall (rem : Nat) (w : Fin g.numNodes), g.numNodes - ord.rank w = rem ->
      ((Exists fun w' : Fin g.numNodes => ord.rank w <= ord.rank w' /\ Q w') ->
        Exists fun wHit : Fin g.numNodes =>
          GReach loop.toGNPWA g (GConfig.mk loop.entry (gUpdateHead (constTuple k origin) h0 w) alpha)
            (GConfig.mk loop.exitT (gUpdateHead (constTuple k origin) h0 wHit) alpha)) /\
      ((forall w' : Fin g.numNodes, ord.rank w <= ord.rank w' -> Not (Q w')) ->
        GReach loop.toGNPWA g (GConfig.mk loop.entry (gUpdateHead (constTuple k origin) h0 w) alpha)
          (GConfig.mk loop.exitF (constTuple k origin) alpha)) := by
    intro rem
    induction rem with
    | zero =>
      intro w hrem
      have := ord.rank_lt w
      omega
    | succ rem' ih =>
      intro w hrem
      have hsucc := tk.moveHeadGuideSucc_reach P (n + 2) (by omega) hP h0 g hg origin
        (gUpdateHead (constTuple k origin) h0 w) alpha hse.1 hbnd2 hse.2.2.1
      rw [gUpdateHead_self] at hsucc
      constructor
      . intro hex
        by_cases hqw : Q w
        . exact Exists.intro w
            ((gBlockLoop2_steps g (u2 := gUpdateHead (constTuple k origin) h0 w) (a2 := alpha)).1
              ((hbody w).1 hqw))
        . cases hs : ord.succ w with
          | none =>
            have hlast := (ord.succ_none_iff w).mp hs
            cases hex with | intro w' hw' =>
              have hlt' := ord.rank_lt w'
              have heq : w = w' := ord.rank_inj (by omega)
              rw [heq] at hqw
              exact False.elim (hqw hw'.2)
          | some w1 =>
            have h1idx := (ord.succ_some_iff w w1).mp hs
            have hmv := hsucc.1 w1 hs
            rw [gUpdateHead_twice] at hmv
            have hex1 : Exists fun w' : Fin g.numNodes => ord.rank w1 <= ord.rank w' /\ Q w' := by
              cases hex with | intro w' hw' =>
                by_cases heq : ord.rank w' = ord.rank w
                . rw [ord.rank_inj heq] at hw'
                  exact False.elim (hqw hw'.2)
                . exact Exists.intro w' (And.intro (by omega) hw'.2)
            cases (ih w1 (by omega)).1 hex1 with | intro wHit hhit =>
              exact Exists.intro wHit
                (RTC.trans ((gBlockLoop2_steps g).2.1 ((hbody w).2 hqw) hmv) hhit)
      . intro hall
        have hnqw : Not (Q w) := hall w (Nat.le_refl _)
        cases hs : ord.succ w with
        | none =>
          have hmv := hsucc.2 hs
          rw [gUpdateHead_constTuple_reset] at hmv
          exact (gBlockLoop2_steps g).2.2 ((hbody w).2 hnqw) hmv
        | some w1 =>
          have h1idx := (ord.succ_some_iff w w1).mp hs
          have hmv := hsucc.1 w1 hs
          rw [gUpdateHead_twice] at hmv
          exact RTC.trans ((gBlockLoop2_steps g).2.1 ((hbody w).2 hnqw) hmv)
            ((ih w1 (by omega)).2 (fun w' hw' => hall w' (by omega)))
  have hloop0 := hloop (g.numNodes - ord.rank origin) origin rfl
  have hrtIdx : ord.rank origin = 0 := by
    have hmin : ord.minNode = origin := tk.nodeOrder_min g hg origin
    rw [<- hmin]
    exact ord.rank_min
  constructor
  . intro hex
    have hex0 : Exists fun w' : Fin g.numNodes => ord.rank origin <= ord.rank w' /\ Q w' := by
      cases hex with | intro w hw =>
        exact Exists.intro w (And.intro (by rw [hrtIdx]; exact Nat.zero_le _) hw)
    cases hloop0.1 hex0 with | intro wHit hhit =>
      rw [gUpdateHead_constTuple_self] at hhit
      have hrt := tk.moveHeadToOrigin_reach P (n + 2) (by omega) hP h0 g hg origin
        (gUpdateHead (constTuple k origin) h0 wHit) alpha hse.1 hbnd2 hse.2.2.1
      rw [gUpdateHead_constTuple_reset] at hrt
      exact gBlockBranch_reach_true (res := true) g hhit hrt
  . intro hall
    have hf := hloop0.2 (fun w' _ => hall w')
    rw [gUpdateHead_constTuple_self] at hf
    have hrt := tk.moveHeadToOrigin_reach P (n + 2) (by omega) hP h0 g hg origin
      (constTuple k origin) alpha hse.1 hbnd2 hse.2.2.1
    rw [gUpdateHead_constTuple_self] at hrt
    exact gBlockBranch_reach_false (res := false) g hf (gBlockNeg_reach g hrt)

/-- Pebble map `(origin, env, x', y', scratch) -> (origin, env, x', y', [skip z'], scratch)`. -/
def gTcMapXY {n k P1 P : Nat} (hP : P1 + k <= P) (x : Fin P1) : Fin P :=
  if hx : x.val < n + 1 + 2 * k then Fin.mk x.val (by omega) else Fin.mk (x.val + k) (by omega)

/-- Pebble map `(origin, env, x', y', scratch) -> (origin, env, z', y', scratch)`. -/
def gTcMapZY {n k P1 P : Nat} (h1 : n + 1 + 2 * k <= P1) (hP : P1 + k <= P) (x : Fin P1) : Fin P :=
  if hx1 : x.val < n + 1 then Fin.mk x.val (by omega)
  else if hx2 : x.val < n + 1 + k then Fin.mk (x.val + 2 * k) (by omega)
  else if hx3 : x.val < n + 1 + 2 * k then Fin.mk x.val (by omega)
  else Fin.mk (x.val + k) (by omega)

/-- `gTcMapXY` is injective. -/
theorem gTcMapXY_inj {n k P1 P : Nat} (hP : P1 + k <= P) (x y : Fin P1)
    (h : gTcMapXY (n := n) (k := k) hP x = gTcMapXY (n := n) (k := k) hP y) : x = y := by
  have hv := congrArg Fin.val h
  unfold gTcMapXY at hv
  by_cases hx : x.val < n + 1 + 2 * k <;> by_cases hy : y.val < n + 1 + 2 * k <;>
    simp only [hx, hy, dite_true, dite_false] at hv <;> exact Fin.ext (by omega)

/-- `gTcMapZY` is injective. -/
theorem gTcMapZY_inj {n k P1 P : Nat} (h1 : n + 1 + 2 * k <= P1) (hP : P1 + k <= P) (x y : Fin P1)
    (h : gTcMapZY h1 hP x = gTcMapZY h1 hP y) : x = y := by
  have hv := congrArg Fin.val h
  unfold gTcMapZY at hv
  by_cases hx1 : x.val < n + 1 <;> by_cases hx2 : x.val < n + 1 + k <;>
    by_cases hx3 : x.val < n + 1 + 2 * k <;> by_cases hy1 : y.val < n + 1 <;>
    by_cases hy2 : y.val < n + 1 + k <;> by_cases hy3 : y.val < n + 1 + 2 * k <;>
    simp only [hx1, hx2, hx3, hy1, hy2, hy3, dite_true, dite_false] at hv <;> exact Fin.ext (by omega)

/-- Repaired `3k`-pebble Sipser `t_k(v)` compilation for `GFormula.tc phi u v` over
`GraphOrderToolkit`. -/
def compileGTCDet {numSyms k n : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) {phi : GFormula numSyms k (n + 2 * k)}
    (D1 : GDetFormulaAut tk phi) (hfunc : GIsFunctionalOn F phi)
    (u v : Fin k -> Fin n) : GDetFormulaAut tk (GFormula.tc phi u v) := by
  let P1 := D1.numPebbles
  let b2 := n + 1 + 3 * k
  let P := Nat.max (P1 + k) (b2 + tk.extraPebbles)
  have h1 : n + 1 + 2 * k <= P1 := by have := D1.hle; omega
  have hP1k : P1 + k <= P := Nat.le_max_left _ _
  have hPb2 : b2 + tk.extraPebbles <= P := Nat.le_max_right _ _
  have hb2 : 1 <= b2 := by dsimp only [b2]; omega
  let uPeb : Fin k -> Fin P := fun i => Fin.mk ((u i).val + 1) (by have := (u i).isLt; omega)
  let vPeb : Fin k -> Fin P := fun i => Fin.mk ((v i).val + 1) (by have := (v i).isLt; omega)
  let xPeb : Fin k -> Fin P := fun i => Fin.mk (n + 1 + i.val) (by have := i.isLt; omega)
  let yPeb : Fin k -> Fin P := fun i => Fin.mk (n + 1 + k + i.val) (by have := i.isLt; omega)
  let zPeb : Fin k -> Fin P := fun i => Fin.mk (n + 1 + 2 * k + i.val) (by have := i.isLt; omega)
  have huLt : forall i : Fin k, (uPeb i).val < b2 := fun i => by dsimp only [uPeb, b2]; have := (u i).isLt; omega
  have hvLt : forall i : Fin k, (vPeb i).val < b2 := fun i => by dsimp only [vPeb, b2]; have := (v i).isLt; omega
  have hxLt : forall i : Fin k, (xPeb i).val < b2 := fun i => by dsimp only [xPeb, b2]; have := i.isLt; omega
  have hyLt : forall i : Fin k, (yPeb i).val < b2 := fun i => by dsimp only [yPeb, b2]; have := i.isLt; omega
  have hzLt : forall i : Fin k, (zPeb i).val < b2 := fun i => by dsimp only [zPeb, b2]; have := i.isLt; omega
  have hxGe : forall i : Fin k, n + 1 <= (xPeb i).val := fun i => by dsimp only [xPeb]; omega
  have hyGe : forall i : Fin k, n + 1 <= (yPeb i).val := fun i => by dsimp only [yPeb]; omega
  have hzGe : forall i : Fin k, n + 1 <= (zPeb i).val := fun i => by dsimp only [zPeb]; omega
  let Mxy : GBlock numSyms k P := gRemapPebbles (gTcMapXY (n := n) (k := k) hP1k) D1.blk
  let Mzy : GBlock numSyms k P := gRemapPebbles (gTcMapZY h1 hP1k) D1.blk
  let BcheckU := gCheckTupleEqPebbles (numSyms := numSyms) uPeb
  let BcheckV := gCheckTupleEqPebbles (numSyms := numSyms) vPeb
  let predChild := gBlockAnd (gBlockNeg BcheckV) (tkWithSavedTuple tk hb2 hPb2 xPeb hxLt Mxy)
  let BfirstChild := gBlockAnd (gDropTuple yPeb)
    (gBlockAnd (tkMoveAllHeadsToOrigin tk hb2 hPb2)
      (gBlockBranch (tkLexSearch tk hb2 hPb2 predChild)
        (gRetrieveTuple yPeb)
        (gBlockNeg (gBlockAnd (tkMoveTupleToPebbles tk hb2 hPb2 yPeb hyLt) (gRetrieveTuple yPeb)))))
  let popYX : GBlock numSyms k P := gBlockAnd (gRetrieveTuple yPeb) (gRetrieveTuple xPeb)
  let ascendPar := gBlockAnd (tkMoveTupleToPebbles tk hb2 hPb2 yPeb hyLt) popYX
  let predSib := gBlockAnd (gBlockNeg BcheckV) (tkWithSavedTuple tk hb2 hPb2 zPeb hzLt Mzy)
  let searchSib := gBlockBranch (tkMoveTupleToLexSucc tk hb2 hPb2)
    (gBlockBranch (tkLexSearch tk hb2 hPb2 predSib) popYX (gBlockNeg ascendPar))
    (gBlockNeg ascendPar)
  let afterPar := gBlockAnd (gDropTuple yPeb)
    (gBlockAnd (tkMoveTupleToPebbles tk hb2 hPb2 xPeb hxLt) searchSib)
  let BrightSib := gBlockAnd (gDropTuple xPeb)
    (gBlockAnd (tkMoveAllHeadsToOrigin tk hb2 hPb2)
      (gBlockAnd (tkLexSearch tk hb2 hPb2 (tkWithSavedTuple tk hb2 hPb2 yPeb hyLt Mxy)) afterPar))
  let loop := gBlockSipserLoop BcheckU BfirstChild BcheckV BrightSib
  let toOrig := tkMoveAllHeadsToOrigin tk hb2 hPb2
  let B := gBlockAnd (tkMoveTupleToPebbles tk hb2 hPb2 vPeb hvLt)
    (gBlockBranch loop toOrig (gBlockNeg toOrig))
  have hMxyWF : Mxy.DetWF (n + 1) := GBlock.detWF_mono (by dsimp only [b2]; omega : n + 1 <= b2)
    (gRemapPebbles_detWF (f := gTcMapXY (n := n) (k := k) hP1k) (fun x hx => by
      unfold gTcMapXY
      simp only [show Not (x.val < n + 1 + 2 * k) by omega, dite_false]
      dsimp only [b2]
      omega) (GBlock.detWF_mono (by omega : n + 1 + 2 * k <= n + 2 * k + 1) D1.detWF))
  have hMzyWF : Mzy.DetWF (n + 1) := GBlock.detWF_mono (by dsimp only [b2]; omega : n + 1 <= b2)
    (gRemapPebbles_detWF (f := gTcMapZY h1 hP1k) (fun x hx => by
      unfold gTcMapZY
      simp only [show Not (x.val < n + 1) by omega, show Not (x.val < n + 1 + k) by omega,
        show Not (x.val < n + 1 + 2 * k) by omega, dite_false]
      dsimp only [b2]
      omega) (GBlock.detWF_mono (by omega : n + 1 + 2 * k <= n + 2 * k + 1) D1.detWF))
  have hWF : B.DetWF (n + 1) := by
    have hleB : n + 1 <= b2 := by dsimp only [b2]; omega
    have hCU := gCheckTupleEqPebbles_detWF (numSyms := numSyms) uPeb (n + 1)
    have hCV := gCheckTupleEqPebbles_detWF (numSyms := numSyms) vPeb (n + 1)
    have hToO := GBlock.detWF_mono hleB (tkMoveAllHeadsToOrigin_detWF tk hb2 hPb2)
    have hToY := GBlock.detWF_mono hleB (tkMoveTupleToPebbles_detWF tk hb2 hPb2 yPeb hyLt)
    have hToX := GBlock.detWF_mono hleB (tkMoveTupleToPebbles_detWF tk hb2 hPb2 xPeb hxLt)
    have hToV := GBlock.detWF_mono hleB (tkMoveTupleToPebbles_detWF tk hb2 hPb2 vPeb hvLt)
    have hLexS := GBlock.detWF_mono hleB (tkMoveTupleToLexSucc_detWF tk hb2 hPb2)
    have hFC : BfirstChild.DetWF (n + 1) :=
      gBlockAnd_detWF (gDropTuple_detWF hyGe)
        (gBlockAnd_detWF hToO
          (gBlockBranch_detWF
            (gBlockLoop2_detWF
              (gBlockAnd_detWF (gBlockNeg_detWF hCV)
                (tkWithSavedTuple_detWF tk hb2 hPb2 hleB hxLt hxGe hMxyWF)) hLexS)
            (gRetrieveTuple_detWF hyGe)
            (gBlockNeg_detWF (gBlockAnd_detWF hToY (gRetrieveTuple_detWF hyGe)))))
    have hpop : popYX.DetWF (n + 1) :=
      gBlockAnd_detWF (gRetrieveTuple_detWF hyGe) (gRetrieveTuple_detWF hxGe)
    have hasc : ascendPar.DetWF (n + 1) := gBlockAnd_detWF hToY hpop
    have hSS : searchSib.DetWF (n + 1) :=
      gBlockBranch_detWF hLexS
        (gBlockBranch_detWF
          (gBlockLoop2_detWF
            (gBlockAnd_detWF (gBlockNeg_detWF hCV)
              (tkWithSavedTuple_detWF tk hb2 hPb2 hleB hzLt hzGe hMzyWF)) hLexS)
          hpop (gBlockNeg_detWF hasc))
        (gBlockNeg_detWF hasc)
    have hRS : BrightSib.DetWF (n + 1) :=
      gBlockAnd_detWF (gDropTuple_detWF hxGe)
        (gBlockAnd_detWF hToO
          (gBlockAnd_detWF
            (gBlockLoop2_detWF (tkWithSavedTuple_detWF tk hb2 hPb2 hleB hyLt hyGe hMxyWF) hLexS)
            (gBlockAnd_detWF (gDropTuple_detWF hyGe) (gBlockAnd_detWF hToX hSS))))
    exact gBlockAnd_detWF hToV
      (gBlockBranch_detWF (gBlockSipserLoop_detWF hCU hFC hCV hRS) hToO (gBlockNeg_detWF hToO))
  have hNJ : nj = true -> B.NoJumps := fun hnj => by
    have hMxyNJ : Mxy.NoJumps := gRemapPebbles_noJumps _ (D1.noJumps hnj)
    have hMzyNJ : Mzy.NoJumps := gRemapPebbles_noJumps _ (D1.noJumps hnj)
    have hCU := gCheckTupleEqPebbles_noJumps (numSyms := numSyms) uPeb
    have hCV := gCheckTupleEqPebbles_noJumps (numSyms := numSyms) vPeb
    have hToO := tkMoveAllHeadsToOrigin_noJumps tk hnj hb2 hPb2
    have hToY := tkMoveTupleToPebbles_noJumps tk hnj hb2 hPb2 yPeb hyLt
    have hToX := tkMoveTupleToPebbles_noJumps tk hnj hb2 hPb2 xPeb hxLt
    have hToV := tkMoveTupleToPebbles_noJumps tk hnj hb2 hPb2 vPeb hvLt
    have hLexS := tkMoveTupleToLexSucc_noJumps tk hnj hb2 hPb2
    have hFC : BfirstChild.NoJumps :=
      gBlockAnd_noJumps (gDropTuple_noJumps yPeb)
        (gBlockAnd_noJumps hToO
          (gBlockBranch_noJumps
            (tkLexSearch_noJumps tk hnj hb2 hPb2
              (gBlockAnd_noJumps (gBlockNeg_noJumps hCV)
                (tkWithSavedTuple_noJumps tk hnj hb2 hPb2 xPeb hxLt hMxyNJ)))
            (gRetrieveTuple_noJumps yPeb)
            (gBlockNeg_noJumps (gBlockAnd_noJumps hToY (gRetrieveTuple_noJumps yPeb)))))
    have hpop : popYX.NoJumps :=
      gBlockAnd_noJumps (gRetrieveTuple_noJumps yPeb) (gRetrieveTuple_noJumps xPeb)
    have hasc : ascendPar.NoJumps := gBlockAnd_noJumps hToY hpop
    have hSS : searchSib.NoJumps :=
      gBlockBranch_noJumps hLexS
        (gBlockBranch_noJumps
          (tkLexSearch_noJumps tk hnj hb2 hPb2
            (gBlockAnd_noJumps (gBlockNeg_noJumps hCV)
              (tkWithSavedTuple_noJumps tk hnj hb2 hPb2 zPeb hzLt hMzyNJ)))
          hpop (gBlockNeg_noJumps hasc))
        (gBlockNeg_noJumps hasc)
    have hRS : BrightSib.NoJumps :=
      gBlockAnd_noJumps (gDropTuple_noJumps xPeb)
        (gBlockAnd_noJumps hToO
          (gBlockAnd_noJumps
            (tkLexSearch_noJumps tk hnj hb2 hPb2
              (tkWithSavedTuple_noJumps tk hnj hb2 hPb2 yPeb hyLt hMxyNJ))
            (gBlockAnd_noJumps (gDropTuple_noJumps yPeb) (gBlockAnd_noJumps hToX hSS))))
    exact gBlockAnd_noJumps hToV
      (gBlockBranch_noJumps (gBlockSipserLoop_noJumps hCU hFC hCV hRS) hToO (gBlockNeg_noJumps hToO))
  refine GDetFormulaAut.mk P (by omega) B hWF hNJ (fun g hg origin env alpha hse => ?_)
  let ord := tk.nodeOrder g hg origin
  let R : (Fin k -> Fin g.numNodes) -> (Fin k -> Fin g.numNodes) -> Prop :=
    fun a b => evalGFormula g phi (append2k env a b)
  let uVal : Fin k -> Fin g.numNodes := fun i => env (u i)
  let vVal : Fin k -> Fin g.numNodes := fun i => env (v i)
  have hminOrd : ord.minNode = origin := tk.nodeOrder_min g hg origin
  have hr0 : tupleRankOrd ord (constTuple k origin) = 0 := by
    have hEq : constTuple k origin = (fun _ : Fin k => ord.minNode) := funext fun _ => hminOrd.symm
    rw [hEq]
    exact tupleRankOrd_const_min ord
  have hxInj : forall i j : Fin k, xPeb i = xPeb j -> i = j :=
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp only [xPeb] at this; omega)
  have hyInj : forall i j : Fin k, yPeb i = yPeb j -> i = j :=
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp only [yPeb] at this; omega)
  have hzInj : forall i j : Fin k, zPeb i = zPeb j -> i = j :=
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp only [zPeb] at this; omega)
  have hMxy : forall (a b : Fin k -> Fin g.numNodes) (beta : GPebStack g P),
      GStackNodup beta -> GStackBounded b2 beta ->
      Membership.mem beta (Prod.mk (Fin.mk 0 (by omega)) origin) ->
      (forall i : Fin n, Membership.mem beta (Prod.mk (Fin.mk (i.val + 1) (by have := i.isLt; omega)) (env i))) ->
      (forall i : Fin k, Membership.mem beta (Prod.mk (xPeb i) (a i))) ->
      (forall i : Fin k, Membership.mem beta (Prod.mk (yPeb i) (b i))) ->
      (R a b -> GReach Mxy.toGNPWA g (GConfig.mk Mxy.entry (constTuple k origin) beta)
        (GConfig.mk Mxy.exitT (constTuple k origin) beta)) /\
      (Not (R a b) -> GReach Mxy.toGNPWA g (GConfig.mk Mxy.entry (constTuple k origin) beta)
        (GConfig.mk Mxy.exitF (constTuple k origin) beta)) := by
    intro a b beta hndB hbdB hO hE hX hY
    have hcmp : GStackCompat (n + 2 * k + 1) (gTcMapXY (n := n) (k := k) hP1k)
        (gEnvStack D1.hle origin (append2k env a b)) beta := by
      refine gStackCompat_of_gEnvStack D1.hle (gTcMapXY (n := n) (k := k) hP1k) (gTcMapXY_inj hP1k)
        origin (append2k env a b) hndB ?_ ?_ ?_
      . unfold gTcMapXY
        simp only [show (0 : Nat) < n + 1 + 2 * k by omega, dite_true]
        exact hO
      . intro i
        unfold gTcMapXY append2k
        simp only [show i.val + 1 < n + 1 + 2 * k by have := i.isLt; omega, dite_true]
        by_cases h1i : i.val < n
        . simp only [h1i, dite_true]
          exact hE (Fin.mk i.val h1i)
        . by_cases h2i : i.val < n + k
          . simp only [h1i, h2i, dite_false, dite_true]
            have hm := hX (Fin.mk (i.val - n) (by omega))
            have hpe : xPeb (Fin.mk (i.val - n) (by omega)) = Fin.mk (i.val + 1) (by have := i.isLt; omega) :=
              Fin.ext (by dsimp only [xPeb]; omega)
            rw [hpe] at hm
            exact hm
          . simp only [h1i, h2i, dite_false]
            have hm := hY (Fin.mk (i.val - (n + k)) (by omega))
            have hpe : yPeb (Fin.mk (i.val - (n + k)) (by omega)) = Fin.mk (i.val + 1) (by have := i.isLt; omega) :=
              Fin.ext (by dsimp only [yPeb]; omega)
            rw [hpe] at hm
            exact hm
      . intro x hx
        refine not_mem_fst_of_gStackBounded hbdB ?_
        unfold gTcMapXY
        simp only [show Not (x.val < n + 1 + 2 * k) by omega, dite_false]
        dsimp only [b2]
        omega
    have hs := D1.spec g hg origin (append2k env a b)
      (gEnvStack D1.hle origin (append2k env a b)) (gStackEnv_gEnvStack D1.hle origin _)
    exact And.intro (fun hr => gRemapPebbles_reach D1.detWF.1.2.2.2 g hcmp (hs.1 hr))
      (fun hnr => gRemapPebbles_reach D1.detWF.1.2.2.2 g hcmp (hs.2 hnr))
  have hMzy : forall (z b : Fin k -> Fin g.numNodes) (beta : GPebStack g P),
      GStackNodup beta -> GStackBounded b2 beta ->
      Membership.mem beta (Prod.mk (Fin.mk 0 (by omega)) origin) ->
      (forall i : Fin n, Membership.mem beta (Prod.mk (Fin.mk (i.val + 1) (by have := i.isLt; omega)) (env i))) ->
      (forall i : Fin k, Membership.mem beta (Prod.mk (zPeb i) (z i))) ->
      (forall i : Fin k, Membership.mem beta (Prod.mk (yPeb i) (b i))) ->
      (R z b -> GReach Mzy.toGNPWA g (GConfig.mk Mzy.entry (constTuple k origin) beta)
        (GConfig.mk Mzy.exitT (constTuple k origin) beta)) /\
      (Not (R z b) -> GReach Mzy.toGNPWA g (GConfig.mk Mzy.entry (constTuple k origin) beta)
        (GConfig.mk Mzy.exitF (constTuple k origin) beta)) := by
    intro z b beta hndB hbdB hO hE hZ hY
    have hcmp : GStackCompat (n + 2 * k + 1) (gTcMapZY h1 hP1k)
        (gEnvStack D1.hle origin (append2k env z b)) beta := by
      refine gStackCompat_of_gEnvStack D1.hle (gTcMapZY h1 hP1k) (gTcMapZY_inj h1 hP1k)
        origin (append2k env z b) hndB ?_ ?_ ?_
      . unfold gTcMapZY
        simp only [show (0 : Nat) < n + 1 by omega, dite_true]
        exact hO
      . intro i
        unfold gTcMapZY append2k
        by_cases h1i : i.val < n
        . simp only [h1i, show i.val + 1 < n + 1 by omega, dite_true]
          exact hE (Fin.mk i.val h1i)
        . by_cases h2i : i.val < n + k
          . simp only [h1i, h2i, show Not (i.val + 1 < n + 1) by omega,
              show i.val + 1 < n + 1 + k by omega, dite_false, dite_true]
            have hm := hZ (Fin.mk (i.val - n) (by omega))
            have hpe : zPeb (Fin.mk (i.val - n) (by omega)) = Fin.mk (i.val + 1 + 2 * k) (by omega) :=
              Fin.ext (by dsimp only [zPeb]; omega)
            rw [hpe] at hm
            exact hm
          . simp only [h1i, h2i, show Not (i.val + 1 < n + 1) by omega,
              show Not (i.val + 1 < n + 1 + k) by omega,
              show i.val + 1 < n + 1 + 2 * k by have := i.isLt; omega, dite_false, dite_true]
            have hm := hY (Fin.mk (i.val - (n + k)) (by omega))
            have hpe : yPeb (Fin.mk (i.val - (n + k)) (by omega)) = Fin.mk (i.val + 1) (by omega) :=
              Fin.ext (by dsimp only [yPeb]; omega)
            rw [hpe] at hm
            exact hm
      . intro x hx
        refine not_mem_fst_of_gStackBounded hbdB ?_
        unfold gTcMapZY
        simp only [show Not (x.val < n + 1) by omega, show Not (x.val < n + 1 + k) by omega,
          show Not (x.val < n + 1 + 2 * k) by omega, dite_false]
        dsimp only [b2]
        omega
    have hs := D1.spec g hg origin (append2k env z b)
      (gEnvStack D1.hle origin (append2k env z b)) (gStackEnv_gEnvStack D1.hle origin _)
    exact And.intro (fun hr => gRemapPebbles_reach D1.detWF.1.2.2.2 g hcmp (hs.1 hr))
      (fun hnr => gRemapPebbles_reach D1.detWF.1.2.2.2 g hcmp (hs.2 hnr))
  have hFC_spec : forall (cur : Fin k -> Fin g.numNodes),
      (forall c : Fin k -> Fin g.numNodes, Not (c = vVal) -> R c cur ->
        (forall w', tupleRankOrd ord w' < tupleRankOrd ord c -> Not (Not (w' = vVal) /\ R w' cur)) ->
        GReach BfirstChild.toGNPWA g (GConfig.mk BfirstChild.entry cur alpha)
          (GConfig.mk BfirstChild.exitT c alpha)) /\
      ((forall w : Fin k -> Fin g.numNodes, Not (Not (w = vVal) /\ R w cur)) ->
        GReach BfirstChild.toGNPWA g (GConfig.mk BfirstChild.entry cur alpha)
          (GConfig.mk BfirstChild.exitF cur alpha)) := by
    intro cur
    have hyDisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (yPeb i)) :=
      fun i => not_mem_fst_of_gStackBounded hse.2.1 (hyGe i)
    let alphaY := gPushTuple cur yPeb alpha
    have hndY := gStackNodup_pushTuple cur hyInj hse.1 hyDisj
    have hbdY : GStackBounded b2 alphaY :=
      gStackBounded_pushTuple cur hyLt (gStackBounded_mono (by dsimp only [b2]; omega) hse.2.1)
    have horigY : Membership.mem alphaY (Prod.mk (Fin.mk 0 (by omega)) origin) :=
      (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr hse.2.2.1)
    have hdropY := gDropTuple_reach (numSyms := numSyms) hyInj g cur alpha hyDisj
    have hpredC : forall w : Fin k -> Fin g.numNodes,
        ((Not (w = vVal) /\ R w cur) ->
          GReach predChild.toGNPWA g (GConfig.mk predChild.entry w alphaY)
            (GConfig.mk predChild.exitT w alphaY)) /\
        (Not (Not (w = vVal) /\ R w cur) ->
          GReach predChild.toGNPWA g (GConfig.mk predChild.entry w alphaY)
            (GConfig.mk predChild.exitF w alphaY)) := by
      intro w
      have hchkV := gCheckTupleEqPebbles_reach (numSyms := numSyms) vPeb g w vVal alphaY hndY
        (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr (hse.2.2.2 (v i))))
      have hxDisjY : forall i : Fin k, Not (Membership.mem (alphaY.map Prod.fst) (xPeb i)) := fun i hm => by
        cases List.mem_map.mp hm with | intro pr hpr =>
          cases (mem_gPushTuple_iff cur yPeb alpha pr.1 pr.2).mp hpr.1 with
          | inl hex =>
            cases hex with | intro j hj =>
              have := congrArg Fin.val (hj.1.symm.trans hpr.2)
              dsimp only [yPeb, xPeb] at this
              omega
          | inr ha =>
            have := hse.2.1 pr.1 pr.2 ha
            rw [hpr.2] at this
            dsimp only [xPeb] at this
            omega
      let alphaXY := gPushTuple w xPeb alphaY
      have hndXY := gStackNodup_pushTuple w hxInj hndY hxDisjY
      have hbdXY : GStackBounded b2 alphaXY := gStackBounded_pushTuple w hxLt hbdY
      have hxy := hMxy w cur alphaXY hndXY hbdXY
        ((mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr horigY))
        (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr
          (Or.inr ((mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr (hse.2.2.2 i)))))
        (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))
        (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr
          ((mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))))
      constructor
      . intro hp
        exact gBlockAnd_reach_true (res := true) g (gBlockNeg_reach g (hchkV.2 hp.1))
          (tkWithSavedTuple_reach tk hb2 hPb2 hxInj hxLt g hg origin w alphaY hndY hbdY horigY
            hxDisjY true (hxy.1 hp.2))
      . intro hnp
        by_cases hwv : w = vVal
        . exact gBlockAnd_reach_false g (gBlockNeg_reach g (hchkV.1 hwv))
        . have hnr : Not (R w cur) := fun hr => hnp (And.intro hwv hr)
          exact gBlockAnd_reach_true (res := false) g (gBlockNeg_reach g (hchkV.2 hwv))
            (tkWithSavedTuple_reach tk hb2 hPb2 hxInj hxLt g hg origin w alphaY hndY hbdY horigY
              hxDisjY false (hxy.2 hnr))
    have hlex := tkLexSearch_reach tk hb2 hPb2 g hg origin alphaY hndY hbdY horigY
      (fun w => Not (w = vVal) /\ R w cur) hpredC (constTuple k origin)
    constructor
    . intro c hnv hrc hmin
      have hsrch := hlex.1 c (by rw [hr0]; exact Nat.zero_le _) (And.intro hnv hrc)
        (fun w' _ hlt => hmin w' hlt)
      exact gBlockAnd_reach_true (res := true) g hdropY
        (gBlockAnd_reach_true (res := true) g
          (tkMoveAllHeadsToOrigin_reach tk hb2 hPb2 g hg origin cur alphaY hndY hbdY horigY)
          (gBlockBranch_reach_true (res := true) g hsrch (gRetrieveTuple_reach yPeb g c cur alpha)))
    . intro hno
      have hsrch := hlex.2 (fun w _ => hno w)
      have hrest := gBlockAnd_reach_true (res := true) g
        (tkMoveTupleToPebbles_reach tk hb2 hPb2 yPeb hyLt g hg origin (constTuple k origin) cur
          alphaY hndY hbdY horigY
          (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl)))))
        (gRetrieveTuple_reach yPeb g cur cur alpha)
      exact gBlockAnd_reach_true (res := false) g hdropY
        (gBlockAnd_reach_true (res := false) g
          (tkMoveAllHeadsToOrigin_reach tk hb2 hPb2 g hg origin cur alphaY hndY hbdY horigY)
          (gBlockBranch_reach_false (res := false) g hsrch (gBlockNeg_reach g hrest)))
  have hRS_spec : forall (cur par : Fin k -> Fin g.numNodes), R cur par ->
      (forall s : Fin k -> Fin g.numNodes,
        tupleRankOrd ord cur < tupleRankOrd ord s -> Not (s = vVal) -> R s par ->
        (forall w', tupleRankOrd ord cur < tupleRankOrd ord w' ->
          tupleRankOrd ord w' < tupleRankOrd ord s -> Not (Not (w' = vVal) /\ R w' par)) ->
        GReach BrightSib.toGNPWA g (GConfig.mk BrightSib.entry cur alpha)
          (GConfig.mk BrightSib.exitT s alpha)) /\
      ((forall w : Fin k -> Fin g.numNodes,
          tupleRankOrd ord cur < tupleRankOrd ord w -> Not (Not (w = vVal) /\ R w par)) ->
        GReach BrightSib.toGNPWA g (GConfig.mk BrightSib.entry cur alpha)
          (GConfig.mk BrightSib.exitF par alpha)) := by
    intro cur par hRcp
    have hxDisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xPeb i)) :=
      fun i => not_mem_fst_of_gStackBounded hse.2.1 (hxGe i)
    let alphaX := gPushTuple cur xPeb alpha
    have hndX := gStackNodup_pushTuple cur hxInj hse.1 hxDisj
    have hbdX1 : GStackBounded (n + 1 + k) alphaX :=
      gStackBounded_pushTuple cur (fun i => by dsimp only [xPeb]; have := i.isLt; omega)
        (gStackBounded_mono (by omega) hse.2.1)
    have hbdX : GStackBounded b2 alphaX := gStackBounded_mono (by dsimp only [b2]; omega) hbdX1
    have horigX : Membership.mem alphaX (Prod.mk (Fin.mk 0 (by omega)) origin) :=
      (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr hse.2.2.1)
    have hyDisjX : forall i : Fin k, Not (Membership.mem (alphaX.map Prod.fst) (yPeb i)) :=
      fun i => not_mem_fst_of_gStackBounded hbdX1 (by dsimp only [yPeb]; omega)
    let alphaXY := gPushTuple par yPeb alphaX
    have hndXY := gStackNodup_pushTuple par hyInj hndX hyDisjX
    have hbdXY1 : GStackBounded (n + 1 + 2 * k) alphaXY :=
      gStackBounded_pushTuple par (fun i => by dsimp only [yPeb]; have := i.isLt; omega)
        (gStackBounded_mono (by omega) hbdX1)
    have hbdXY : GStackBounded b2 alphaXY := gStackBounded_mono (by dsimp only [b2]; omega) hbdXY1
    have horigXY : Membership.mem alphaXY (Prod.mk (Fin.mk 0 (by omega)) origin) :=
      (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr horigX)
    have hParPred : forall w : Fin k -> Fin g.numNodes,
        (R cur w -> GReach (tkWithSavedTuple tk hb2 hPb2 yPeb hyLt Mxy).toGNPWA g
          (GConfig.mk (tkWithSavedTuple tk hb2 hPb2 yPeb hyLt Mxy).entry w alphaX)
          (GConfig.mk (tkWithSavedTuple tk hb2 hPb2 yPeb hyLt Mxy).exitT w alphaX)) /\
        (Not (R cur w) -> GReach (tkWithSavedTuple tk hb2 hPb2 yPeb hyLt Mxy).toGNPWA g
          (GConfig.mk (tkWithSavedTuple tk hb2 hPb2 yPeb hyLt Mxy).entry w alphaX)
          (GConfig.mk (tkWithSavedTuple tk hb2 hPb2 yPeb hyLt Mxy).exitF w alphaX)) := by
      intro w
      let s := gPushTuple w yPeb alphaX
      have hndS := gStackNodup_pushTuple w hyInj hndX hyDisjX
      have hbdS : GStackBounded b2 s := gStackBounded_pushTuple w hyLt hbdX
      have hxy := hMxy cur w s hndS hbdS
        ((mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr horigX))
        (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr
          (Or.inr ((mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr (hse.2.2.2 i)))))
        (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr
          ((mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))))
        (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))
      exact And.intro
        (fun hr => tkWithSavedTuple_reach tk hb2 hPb2 hyInj hyLt g hg origin w alphaX hndX hbdX
          horigX hyDisjX true (hxy.1 hr))
        (fun hnr => tkWithSavedTuple_reach tk hb2 hPb2 hyInj hyLt g hg origin w alphaX hndX hbdX
          horigX hyDisjX false (hxy.2 hnr))
    have hFindPar := (tkLexSearch_reach tk hb2 hPb2 g hg origin alphaX hndX hbdX horigX
      (fun w => R cur w) hParPred (constTuple k origin)).1
      par (by rw [hr0]; exact Nat.zero_le _) hRcp
      (fun w' _ hlt hrc => by
        have := hfunc g hg env cur w' par hrc hRcp
        subst this
        exact Nat.lt_irrefl _ hlt)
    have hAscPar : forall u0 : Fin k -> Fin g.numNodes,
        GReach ascendPar.toGNPWA g (GConfig.mk ascendPar.entry u0 alphaXY)
          (GConfig.mk ascendPar.exitT par alpha) := fun u0 =>
      gBlockAnd_reach_true (res := true) g
        (tkMoveTupleToPebbles_reach tk hb2 hPb2 yPeb hyLt g hg origin u0 par alphaXY hndXY hbdXY
          horigXY (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl)))))
        (gBlockAnd_reach_true (res := true) g
          (gRetrieveTuple_reach yPeb g par par alphaX)
          (gRetrieveTuple_reach xPeb g par cur alpha))
    have hPop : forall s : Fin k -> Fin g.numNodes,
        GReach popYX.toGNPWA g (GConfig.mk popYX.entry s alphaXY) (GConfig.mk popYX.exitT s alpha) :=
      fun s => gBlockAnd_reach_true (res := true) g
        (gRetrieveTuple_reach yPeb g s par alphaX)
        (gRetrieveTuple_reach xPeb g s cur alpha)
    have hPredSib : forall w : Fin k -> Fin g.numNodes,
        ((Not (w = vVal) /\ R w par) ->
          GReach predSib.toGNPWA g (GConfig.mk predSib.entry w alphaXY)
            (GConfig.mk predSib.exitT w alphaXY)) /\
        (Not (Not (w = vVal) /\ R w par) ->
          GReach predSib.toGNPWA g (GConfig.mk predSib.entry w alphaXY)
            (GConfig.mk predSib.exitF w alphaXY)) := by
      intro w
      have hchkV := gCheckTupleEqPebbles_reach (numSyms := numSyms) vPeb g w vVal alphaXY hndXY
        (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr
          ((mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr (hse.2.2.2 (v i))))))
      have hzDisj : forall i : Fin k, Not (Membership.mem (alphaXY.map Prod.fst) (zPeb i)) :=
        fun i => not_mem_fst_of_gStackBounded hbdXY1 (by dsimp only [zPeb]; omega)
      let alphaXYZ := gPushTuple w zPeb alphaXY
      have hndXYZ := gStackNodup_pushTuple w hzInj hndXY hzDisj
      have hbdXYZ : GStackBounded b2 alphaXYZ := gStackBounded_pushTuple w hzLt hbdXY
      have hzy := hMzy w par alphaXYZ hndXYZ hbdXYZ
        ((mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr horigXY))
        (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr ((mem_gPushTuple_iff _ _ _ _ _).mpr
          (Or.inr ((mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr (hse.2.2.2 i)))))))
        (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))
        (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr
          ((mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))))
      constructor
      . intro hp
        exact gBlockAnd_reach_true (res := true) g (gBlockNeg_reach g (hchkV.2 hp.1))
          (tkWithSavedTuple_reach tk hb2 hPb2 hzInj hzLt g hg origin w alphaXY hndXY hbdXY horigXY
            hzDisj true (hzy.1 hp.2))
      . intro hnp
        by_cases hwv : w = vVal
        . exact gBlockAnd_reach_false g (gBlockNeg_reach g (hchkV.1 hwv))
        . have hnr : Not (R w par) := fun hr => hnp (And.intro hwv hr)
          exact gBlockAnd_reach_true (res := false) g (gBlockNeg_reach g (hchkV.2 hwv))
            (tkWithSavedTuple_reach tk hb2 hPb2 hzInj hzLt g hg origin w alphaXY hndXY hbdXY horigXY
              hzDisj false (hzy.2 hnr))
    have hToCur := tkMoveTupleToPebbles_reach tk hb2 hPb2 xPeb hxLt g hg origin par cur alphaXY
      hndXY hbdXY horigXY
      (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr
        ((mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))))
    have hWrap : forall (res : Bool) (uOut : Fin k -> Fin g.numNodes),
        GReach searchSib.toGNPWA g (GConfig.mk searchSib.entry cur alphaXY)
          (GConfig.mk (if res then searchSib.exitT else searchSib.exitF) uOut alpha) ->
        GReach BrightSib.toGNPWA g (GConfig.mk BrightSib.entry cur alpha)
          (GConfig.mk (if res then BrightSib.exitT else BrightSib.exitF) uOut alpha) :=
      fun res uOut hsr =>
        gBlockAnd_reach_true (res := res) g (gDropTuple_reach hxInj g cur alpha hxDisj)
          (gBlockAnd_reach_true (res := res) g
            (tkMoveAllHeadsToOrigin_reach tk hb2 hPb2 g hg origin cur alphaX hndX hbdX horigX)
            (gBlockAnd_reach_true (res := res) g hFindPar
              (gBlockAnd_reach_true (res := res) g (gDropTuple_reach hyInj g par alphaX hyDisjX)
                (gBlockAnd_reach_true (res := res) g hToCur hsr))))
    constructor
    . intro s hlt hnv hrs hmin
      cases tupleLexSuccOrd_minimal ord hlt with | intro u1 hu1 =>
        have hr1 := tupleLexSuccOrd_rank ord hu1.1
        have hlex := (tkLexSearch_reach tk hb2 hPb2 g hg origin alphaXY hndXY hbdXY horigXY
          (fun w => Not (w = vVal) /\ R w par) hPredSib u1).1
          s (by dsimp only [ord] at *; omega) (And.intro hnv hrs)
          (fun w' h1' h2' => hmin w' (by dsimp only [ord] at *; omega) h2')
        exact hWrap true s (gBlockBranch_reach_true (res := true) g
          ((tkMoveTupleToLexSucc_reach tk hb2 hPb2 g hg origin cur alphaXY hndXY hbdXY horigXY).1 u1 hu1.1)
          (gBlockBranch_reach_true (res := true) g hlex (hPop s)))
    . intro hno
      cases hs : tupleLexSuccOrd ord cur with
      | none =>
        exact hWrap false par (gBlockBranch_reach_false (res := false) g
          ((tkMoveTupleToLexSucc_reach tk hb2 hPb2 g hg origin cur alphaXY hndXY hbdXY horigXY).2 hs)
          (gBlockNeg_reach g (hAscPar (constTuple k origin))))
      | some u1 =>
        have hr1 := tupleLexSuccOrd_rank ord hs
        have hlex := (tkLexSearch_reach tk hb2 hPb2 g hg origin alphaXY hndXY hbdXY horigXY
          (fun w => Not (w = vVal) /\ R w par) hPredSib u1).2
          (fun w hw => hno w (by dsimp only [ord] at *; omega))
        exact hWrap false par (gBlockBranch_reach_true (res := false) g
          ((tkMoveTupleToLexSucc_reach tk hb2 hPb2 g hg origin cur alphaXY hndXY hbdXY horigXY).1 u1 hs)
          (gBlockBranch_reach_false (res := false) g hlex (gBlockNeg_reach g (hAscPar (constTuple k origin)))))
  have hDFS := sipser_dfs_ranked (g.numNodes ^ k) (tupleRankOrd ord)
    (tupleRankOrd_lt ord) (tupleRankOrd_inj ord)
    (GReach loop.toGNPWA g)
    (fun w => GConfig.mk loop.entry w alpha)
    (fun w => GConfig.mk (gBlockSipserLoop_ascendState BcheckU BfirstChild BcheckV BrightSib) w alpha)
    (GConfig.mk loop.exitT uVal alpha) (GConfig.mk loop.exitF vVal alpha)
    R (fun a b1 b2 h1' h2' => hfunc g hg env a b1 b2 h1' h2') uVal vVal
    (fun cur heq => by
      subst heq
      exact (gBlockSipserLoop_descend_steps g (u2 := uVal) (a2 := alpha)).1
        ((gCheckTupleEqPebbles_reach (numSyms := numSyms) uPeb g uVal uVal alpha hse.1
          (fun i => hse.2.2.2 (u i))).1 rfl))
    (fun cur c hne hnv hrc hmin =>
      (gBlockSipserLoop_descend_steps g).2.1
        ((gCheckTupleEqPebbles_reach (numSyms := numSyms) uPeb g cur uVal alpha hse.1
          (fun i => hse.2.2.2 (u i))).2 hne)
        ((hFC_spec cur).1 c hnv hrc hmin))
    (fun cur hne hno =>
      (gBlockSipserLoop_descend_steps g).2.2
        ((gCheckTupleEqPebbles_reach (numSyms := numSyms) uPeb g cur uVal alpha hse.1
          (fun i => hse.2.2.2 (u i))).2 hne)
        ((hFC_spec cur).2 hno))
    ((gBlockSipserLoop_ascend_steps g (u2 := vVal) (a2 := alpha)).1
      ((gCheckTupleEqPebbles_reach (numSyms := numSyms) vPeb g vVal vVal alpha hse.1
        (fun i => hse.2.2.2 (v i))).1 rfl))
    (fun cur par s hnv hrcp hlt hsv hrsp hmin =>
      (gBlockSipserLoop_ascend_steps g).2.1
        ((gCheckTupleEqPebbles_reach (numSyms := numSyms) vPeb g cur vVal alpha hse.1
          (fun i => hse.2.2.2 (v i))).2 hnv)
        ((hRS_spec cur par hrcp).1 s hlt hsv hrsp hmin))
    (fun cur par hnv hrcp hno =>
      (gBlockSipserLoop_ascend_steps g).2.2
        ((gCheckTupleEqPebbles_reach (numSyms := numSyms) vPeb g cur vVal alpha hse.1
          (fun i => hse.2.2.2 (v i))).2 hnv)
        ((hRS_spec cur par hrcp).2 hno))
  have hbndB2 : GStackBounded b2 alpha := gStackBounded_mono (by dsimp only [b2]; omega) hse.2.1
  have hInit := tkMoveTupleToPebbles_reach tk hb2 hPb2 vPeb hvLt g hg origin
    (constTuple k origin) vVal alpha hse.1 hbndB2 hse.2.2.1 (fun i => hse.2.2.2 (v i))
  constructor
  . intro hrtc
    exact gBlockAnd_reach_true (res := true) g hInit
      (gBlockBranch_reach_true (res := true) g (rtc_gReach_to_gReach (hDFS.1 hrtc))
        (tkMoveAllHeadsToOrigin_reach tk hb2 hPb2 g hg origin uVal alpha hse.1 hbndB2 hse.2.2.1))
  . intro hnrtc
    exact gBlockAnd_reach_true (res := false) g hInit
      (gBlockBranch_reach_false (res := false) g (rtc_gReach_to_gReach (hDFS.2 hnrtc))
        (gBlockNeg_reach g
          (tkMoveAllHeadsToOrigin_reach tk hb2 hPb2 g hg origin vVal alpha hse.1 hbndB2 hse.2.2.1)))

/-- Inductive compilation of every `GIsDTCOn F` formula into a deterministic always-halting
`GDetFormulaAut` over any `GraphOrderToolkit F k nj` (`k >= 1`). -/
def compileGFODTC {numSyms k : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hk : 1 <= k) :
    forall {n : Nat} (phi : GFormula numSyms k n), GIsDTCOn F phi -> GDetFormulaAut tk phi
  | n, .ff, _ =>
    GDetFormulaAut.mk (n + 1) (Nat.le_refl _) (gBlockConst false) (gBlockConst_detWF false _)
      (fun _ => gBlockConst_noJumps false) (fun _ _ _ _ _ _ => And.intro False.elim (fun _ => RTC.refl _))
  | n, .tt, _ =>
    GDetFormulaAut.mk (n + 1) (Nat.le_refl _) (gBlockConst true) (gBlockConst_detWF true _)
      (fun _ => gBlockConst_noJumps true)
      (fun _ _ _ _ _ _ => And.intro (fun _ => RTC.refl _) (fun h => absurd trivial h))
  | n, .lab s x, _ =>
    let P := n + 1 + tk.extraPebbles
    let h0 : Fin k := Fin.mk 0 hk
    let px : Fin P := Fin.mk (x.val + 1) (by have := x.isLt; omega)
    let hpx : px.val < n + 1 := by dsimp only [px]; have := x.isLt; omega
    let toOrig := tk.moveHeadToOrigin P (n + 1) (by omega) (Nat.le_refl P) h0
    let B := gBlockAnd (tk.moveHeadToPebble P (n + 1) (by omega) (Nat.le_refl P) h0 px hpx)
      (gBlockBranch (gBlockTest (.lab h0 s)) toOrig (gBlockNeg toOrig))
    GDetFormulaAut.mk P (by omega) B
      (gBlockAnd_detWF (tk.moveHeadToPebble_detWF P (n + 1) (by omega) (Nat.le_refl P) h0 px hpx)
        (gBlockBranch_detWF (gBlockTest_detWF _ _)
          (tk.moveHeadToOrigin_detWF P (n + 1) (by omega) (Nat.le_refl P) h0)
          (gBlockNeg_detWF (tk.moveHeadToOrigin_detWF P (n + 1) (by omega) (Nat.le_refl P) h0))))
      (fun hnj => gBlockAnd_noJumps
        (tk.moveHeadToPebble_noJumps hnj P (n + 1) (by omega) (Nat.le_refl P) h0 px hpx)
        (gBlockBranch_noJumps (gBlockTest_noJumps _)
          (tk.moveHeadToOrigin_noJumps hnj P (n + 1) (by omega) (Nat.le_refl P) h0)
          (gBlockNeg_noJumps (tk.moveHeadToOrigin_noJumps hnj P (n + 1) (by omega) (Nat.le_refl P) h0))))
      (fun g hg origin env alpha hse => by
        have hmv := tk.moveHeadToPebble_reach P (n + 1) (by omega) (Nat.le_refl P) h0 px hpx
          g hg origin (env x) (constTuple k origin) alpha hse.1 hse.2.1 hse.2.2.1 (hse.2.2.2 x)
        have hrt := tk.moveHeadToOrigin_reach P (n + 1) (by omega) (Nat.le_refl P) h0 g hg origin
          (gUpdateHead (constTuple k origin) h0 (env x)) alpha hse.1 hse.2.1 hse.2.2.1
        rw [gUpdateHead_constTuple_reset] at hrt
        constructor
        . intro hl
          exact gBlockAnd_reach_true (res := true) g hmv
            (gBlockBranch_reach_true (res := true) g
              (gBlockTest_reach_true (.lab h0 s) g _ alpha (by
                dsimp only [gEvalTest]; rw [gUpdateHead_self]; exact hl)) hrt)
        . intro hnl
          exact gBlockAnd_reach_true (res := false) g hmv
            (gBlockBranch_reach_false (res := false) g
              (gBlockTest_reach_false (.lab h0 s) g _ alpha (by
                dsimp only [gEvalTest]; rw [gUpdateHead_self]; exact hnl))
              (gBlockNeg_reach g hrt)))
  | n, .eq x y, _ =>
    let P := n + 1 + tk.extraPebbles
    let h0 : Fin k := Fin.mk 0 hk
    let px : Fin P := Fin.mk (x.val + 1) (by have := x.isLt; omega)
    let py : Fin P := Fin.mk (y.val + 1) (by have := y.isLt; omega)
    let hpx : px.val < n + 1 := by dsimp only [px]; have := x.isLt; omega
    let toOrig := tk.moveHeadToOrigin P (n + 1) (by omega) (Nat.le_refl P) h0
    let B := gBlockAnd (tk.moveHeadToPebble P (n + 1) (by omega) (Nat.le_refl P) h0 px hpx)
      (gBlockBranch (gBlockTest (.peb h0 py)) toOrig (gBlockNeg toOrig))
    GDetFormulaAut.mk P (by omega) B
      (gBlockAnd_detWF (tk.moveHeadToPebble_detWF P (n + 1) (by omega) (Nat.le_refl P) h0 px hpx)
        (gBlockBranch_detWF (gBlockTest_detWF _ _)
          (tk.moveHeadToOrigin_detWF P (n + 1) (by omega) (Nat.le_refl P) h0)
          (gBlockNeg_detWF (tk.moveHeadToOrigin_detWF P (n + 1) (by omega) (Nat.le_refl P) h0))))
      (fun hnj => gBlockAnd_noJumps
        (tk.moveHeadToPebble_noJumps hnj P (n + 1) (by omega) (Nat.le_refl P) h0 px hpx)
        (gBlockBranch_noJumps (gBlockTest_noJumps _)
          (tk.moveHeadToOrigin_noJumps hnj P (n + 1) (by omega) (Nat.le_refl P) h0)
          (gBlockNeg_noJumps (tk.moveHeadToOrigin_noJumps hnj P (n + 1) (by omega) (Nat.le_refl P) h0))))
      (fun g hg origin env alpha hse => by
        have hmv := tk.moveHeadToPebble_reach P (n + 1) (by omega) (Nat.le_refl P) h0 px hpx
          g hg origin (env x) (constTuple k origin) alpha hse.1 hse.2.1 hse.2.2.1 (hse.2.2.2 x)
        have hrt := tk.moveHeadToOrigin_reach P (n + 1) (by omega) (Nat.le_refl P) h0 g hg origin
          (gUpdateHead (constTuple k origin) h0 (env x)) alpha hse.1 hse.2.1 hse.2.2.1
        rw [gUpdateHead_constTuple_reset] at hrt
        constructor
        . intro heq
          have heq' : env x = env y := heq
          exact gBlockAnd_reach_true (res := true) g hmv
            (gBlockBranch_reach_true (res := true) g
              (gBlockTest_reach_true (.peb h0 py) g _ alpha (by
                dsimp only [gEvalTest]; rw [gUpdateHead_self, heq']; exact hse.2.2.2 y)) hrt)
        . intro hne
          exact gBlockAnd_reach_true (res := false) g hmv
            (gBlockBranch_reach_false (res := false) g
              (gBlockTest_reach_false (.peb h0 py) g _ alpha (fun hm => by
                dsimp only [gEvalTest] at hm
                rw [gUpdateHead_self] at hm
                exact hne ((mem_gStack_iff_eq hse.1 (hse.2.2.2 y)).mp hm)))
              (gBlockNeg_reach g hrt)))
  | n, .edg s x y, _ =>
    let P := n + 1 + tk.extraPebbles
    let h0 : Fin k := Fin.mk 0 hk
    let px : Fin P := Fin.mk (x.val + 1) (by have := x.isLt; omega)
    let py : Fin P := Fin.mk (y.val + 1) (by have := y.isLt; omega)
    let hpx : px.val < n + 1 := by dsimp only [px]; have := x.isLt; omega
    let toOrig := tk.moveHeadToOrigin P (n + 1) (by omega) (Nat.le_refl P) h0
    let stepS := gBlockAnd (gBlockTest (.outedge h0 s))
      (gBlockAnd (gBlockOp (.outmove h0 s)) (gBlockTest (.peb h0 py)))
    let B := gBlockAnd (tk.moveHeadToPebble P (n + 1) (by omega) (Nat.le_refl P) h0 px hpx)
      (gBlockBranch stepS toOrig (gBlockNeg toOrig))
    GDetFormulaAut.mk P (by omega) B
      (gBlockAnd_detWF (tk.moveHeadToPebble_detWF P (n + 1) (by omega) (Nat.le_refl P) h0 px hpx)
        (gBlockBranch_detWF
          (gBlockAnd_detWF (gBlockTest_detWF _ _)
            (gBlockAnd_detWF (gBlockOp_detWF (.outmove h0 s) _ trivial) (gBlockTest_detWF _ _)))
          (tk.moveHeadToOrigin_detWF P (n + 1) (by omega) (Nat.le_refl P) h0)
          (gBlockNeg_detWF (tk.moveHeadToOrigin_detWF P (n + 1) (by omega) (Nat.le_refl P) h0))))
      (fun hnj => gBlockAnd_noJumps
        (tk.moveHeadToPebble_noJumps hnj P (n + 1) (by omega) (Nat.le_refl P) h0 px hpx)
        (gBlockBranch_noJumps
          (gBlockAnd_noJumps (gBlockTest_noJumps _)
            (gBlockAnd_noJumps (gBlockOp_noJumps (o := .outmove h0 s) trivial) (gBlockTest_noJumps _)))
          (tk.moveHeadToOrigin_noJumps hnj P (n + 1) (by omega) (Nat.le_refl P) h0)
          (gBlockNeg_noJumps (tk.moveHeadToOrigin_noJumps hnj P (n + 1) (by omega) (Nat.le_refl P) h0))))
      (fun g hg origin env alpha hse => by
        have hmv := tk.moveHeadToPebble_reach P (n + 1) (by omega) (Nat.le_refl P) h0 px hpx
          g hg origin (env x) (constTuple k origin) alpha hse.1 hse.2.1 hse.2.2.1 (hse.2.2.2 x)
        let uX := gUpdateHead (constTuple k origin) h0 (env x)
        constructor
        . intro hedg
          have hout : g.outEdge s (env x) = some (env y) := hedg
          have hstep1 := gBlockTest_reach_true (.outedge h0 s) g uX alpha (by
            dsimp only [gEvalTest, uX]; rw [gUpdateHead_self, hout]; rfl)
          have hstep2 := gBlockOp_reach_outmove h0 s g uX alpha (w := env y) (by
            dsimp only [uX]; rw [gUpdateHead_self]; exact hout)
          rw [gUpdateHead_twice] at hstep2
          have hstep3 := gBlockTest_reach_true (.peb h0 py) g
            (gUpdateHead (constTuple k origin) h0 (env y)) alpha (by
              dsimp only [gEvalTest]; rw [gUpdateHead_self]; exact hse.2.2.2 y)
          have hrt := tk.moveHeadToOrigin_reach P (n + 1) (by omega) (Nat.le_refl P) h0 g hg origin
            (gUpdateHead (constTuple k origin) h0 (env y)) alpha hse.1 hse.2.1 hse.2.2.1
          rw [gUpdateHead_constTuple_reset] at hrt
          exact gBlockAnd_reach_true (res := true) g hmv
            (gBlockBranch_reach_true (res := true) g
              (gBlockAnd_reach_true (res := true) g hstep1
                (gBlockAnd_reach_true (res := true) g hstep2 hstep3)) hrt)
        . intro hnedg
          cases ho : g.outEdge s (env x) with
          | none =>
            have hstepF := gBlockAnd_reach_false (B1 := gBlockAnd (gBlockOp (.outmove h0 s))
                (gBlockTest (.peb h0 py))) g
              (gBlockTest_reach_false (.outedge h0 s) g uX alpha (fun h => by
                dsimp only [gEvalTest, uX] at h
                rw [gUpdateHead_self, ho] at h
                cases h))
            have hrt := tk.moveHeadToOrigin_reach P (n + 1) (by omega) (Nat.le_refl P) h0 g hg origin
              uX alpha hse.1 hse.2.1 hse.2.2.1
            rw [gUpdateHead_constTuple_reset] at hrt
            exact gBlockAnd_reach_true (res := false) g hmv
              (gBlockBranch_reach_false (res := false) g hstepF (gBlockNeg_reach g hrt))
          | some w =>
            have hne : Not (w = env y) := fun he => by
              subst he; exact hnedg ho
            have hstep1 := gBlockTest_reach_true (.outedge h0 s) g uX alpha (by
              dsimp only [gEvalTest, uX]; rw [gUpdateHead_self, ho]; rfl)
            have hstep2 := gBlockOp_reach_outmove h0 s g uX alpha (w := w) (by
              dsimp only [uX]; rw [gUpdateHead_self]; exact ho)
            rw [gUpdateHead_twice] at hstep2
            have hstep3 := gBlockTest_reach_false (.peb h0 py) g
              (gUpdateHead (constTuple k origin) h0 w) alpha (fun hm => by
                dsimp only [gEvalTest] at hm
                rw [gUpdateHead_self] at hm
                exact hne ((mem_gStack_iff_eq hse.1 (hse.2.2.2 y)).mp hm))
            have hrt := tk.moveHeadToOrigin_reach P (n + 1) (by omega) (Nat.le_refl P) h0 g hg origin
              (gUpdateHead (constTuple k origin) h0 w) alpha hse.1 hse.2.1 hse.2.2.1
            rw [gUpdateHead_constTuple_reset] at hrt
            exact gBlockAnd_reach_true (res := false) g hmv
              (gBlockBranch_reach_false (res := false) g
                (gBlockAnd_reach_true (res := false) g hstep1
                  (gBlockAnd_reach_true (res := false) g hstep2 hstep3))
                (gBlockNeg_reach g hrt)))
  | _, .neg phi, hdtc =>
    let D1 := compileGFODTC tk hk phi hdtc
    GDetFormulaAut.mk D1.numPebbles D1.hle (gBlockNeg D1.blk) (gBlockNeg_detWF D1.detWF)
      (fun hnj => gBlockNeg_noJumps (D1.noJumps hnj))
      (fun g hg origin env alpha hse =>
        let hs := D1.spec g hg origin env alpha hse
        And.intro (fun hnp => gBlockNeg_reach g (hs.2 hnp))
          (fun hnnp => gBlockNeg_reach g (hs.1 (Classical.byContradiction hnnp))))
  | _, .conj phi psi, hdtc =>
    let D1 := compileGFODTC tk hk phi hdtc.1
    let D2 := compileGFODTC tk hk psi hdtc.2
    let P := Nat.max D1.numPebbles D2.numPebbles
    let L1 := liftGDetAut D1 P (Nat.le_max_left _ _)
    let L2 := liftGDetAut D2 P (Nat.le_max_right _ _)
    GDetFormulaAut.mk P L1.hle (gBlockAnd L1.blk L2.blk) (gBlockAnd_detWF L1.detWF L2.detWF)
      (fun hnj => gBlockAnd_noJumps (L1.noJumps hnj) (L2.noJumps hnj))
      (fun g hg origin env alpha hse => by
        have h1 := L1.spec g hg origin env alpha hse
        have h2 := L2.spec g hg origin env alpha hse
        constructor
        . intro hp; exact gBlockAnd_reach_true (res := true) g (h1.1 hp.1) (h2.1 hp.2)
        . intro hnp
          by_cases hp1 : evalGFormula g phi env
          . exact gBlockAnd_reach_true (res := false) g (h1.1 hp1) (h2.2 (fun hp2 => hnp (And.intro hp1 hp2)))
          . exact gBlockAnd_reach_false g (h1.2 hp1))
  | _, .disj phi psi, hdtc =>
    let D1 := compileGFODTC tk hk phi hdtc.1
    let D2 := compileGFODTC tk hk psi hdtc.2
    let P := Nat.max D1.numPebbles D2.numPebbles
    let L1 := liftGDetAut D1 P (Nat.le_max_left _ _)
    let L2 := liftGDetAut D2 P (Nat.le_max_right _ _)
    GDetFormulaAut.mk P L1.hle (gBlockOr L1.blk L2.blk) (gBlockOr_detWF L1.detWF L2.detWF)
      (fun hnj => gBlockOr_noJumps (L1.noJumps hnj) (L2.noJumps hnj))
      (fun g hg origin env alpha hse => by
        have h1 := L1.spec g hg origin env alpha hse
        have h2 := L2.spec g hg origin env alpha hse
        constructor
        . intro hp
          cases hp with
          | inl hp1 => exact gBlockOr_reach_true g (h1.1 hp1)
          | inr hp2 =>
            by_cases h1t : evalGFormula g phi env
            . exact gBlockOr_reach_true g (h1.1 h1t)
            . exact gBlockOr_reach_false (res := true) g (h1.2 h1t) (h2.1 hp2)
        . intro hnp
          exact gBlockOr_reach_false (res := false) g
            (h1.2 (fun h => hnp (Or.inl h))) (h2.2 (fun h => hnp (Or.inr h))))
  | n, .ex phi, hdtc =>
    let D1 := compileGFODTC tk hk phi hdtc
    let P := Nat.max D1.numPebbles (n + 2 + tk.extraPebbles)
    let L1 := liftGDetAut D1 P (Nat.le_max_left _ _)
    let hP : n + 2 + tk.extraPebbles <= P := Nat.le_max_right _ _
    GDetFormulaAut.mk P (by omega) (gExScanBlock tk hk hP L1.blk)
      (gExScanBlock_detWF tk hk hP L1.detWF)
      (fun hnj => gExScanBlock_noJumps tk hnj hk hP (L1.noJumps hnj))
      (fun g hg origin env alpha hse => by
        have hscan := gExScanBlock_reach tk hk hP g hg origin env alpha hse
          (fun w => evalGFormula g phi (snocEnv env w))
          (fun w => L1.spec g hg origin (snocEnv env w) _ (gStackEnv_snoc hse w))
        exact And.intro hscan.1 (fun hnex => hscan.2 (fun w hw => hnex (Exists.intro w hw))))
  | n, .all phi, hdtc =>
    let D1 := compileGFODTC tk hk phi hdtc
    let P := Nat.max D1.numPebbles (n + 2 + tk.extraPebbles)
    let L1 := liftGDetAut D1 P (Nat.le_max_left _ _)
    let hP : n + 2 + tk.extraPebbles <= P := Nat.le_max_right _ _
    GDetFormulaAut.mk P (by omega) (gBlockNeg (gExScanBlock tk hk hP (gBlockNeg L1.blk)))
      (gBlockNeg_detWF (gExScanBlock_detWF tk hk hP (gBlockNeg_detWF L1.detWF)))
      (fun hnj => gBlockNeg_noJumps (gExScanBlock_noJumps tk hnj hk hP (gBlockNeg_noJumps (L1.noJumps hnj))))
      (fun g hg origin env alpha hse => by
        have hscan := gExScanBlock_reach tk hk hP g hg origin env alpha hse
          (fun w => Not (evalGFormula g phi (snocEnv env w))) (fun w => by
            have hs := L1.spec g hg origin (snocEnv env w) _ (gStackEnv_snoc hse w)
            exact And.intro (fun hnp => gBlockNeg_reach g (hs.2 hnp))
              (fun hnnp => gBlockNeg_reach g (hs.1 (Classical.byContradiction hnnp))))
        constructor
        . intro hall; exact gBlockNeg_reach g (hscan.2 (fun w hn => hn (hall w)))
        . intro hnall
          have hex : Exists fun w : Fin g.numNodes => Not (evalGFormula g phi (snocEnv env w)) :=
            Classical.byContradiction fun hne =>
              hnall fun w => Classical.byContradiction fun hnw => hne (Exists.intro w hnw)
          exact gBlockNeg_reach g (hscan.1 hex))
  | _, .tc phi u v, hdtc =>
    compileGTCDet tk (compileGFODTC tk hk phi hdtc.1) hdtc.2 u v

/-- Wrap a closed `GDetFormulaAut` into an always-halting, start-independent sentence `GNPWA` by
dropping origin pebble `0` at the starting node, running `D.blk`, and retrieving pebble `0`. -/
def gDetAutToSentenceBlock {numSyms k : Nat} {F : GraphFamily numSyms} {nj : Bool}
    {tk : GraphOrderToolkit F k nj} (hk : 1 <= k) {phi : GFormula numSyms k 0}
    (D : GDetFormulaAut tk phi) : GBlock numSyms k D.numPebbles :=
  let h0 : Fin k := Fin.mk 0 hk
  let origPeb : Fin D.numPebbles := Fin.mk 0 D.hle
  let retOrig : GBlock numSyms k D.numPebbles := gBlockOp (.retrieve origPeb)
  gBlockAnd (gBlockOp (.drop h0 origPeb)) (gBlockBranch D.blk retOrig (gBlockNeg retOrig))

/-- Parametric deterministic compilation theorem: over any `GraphOrderToolkit F k nj` (`k >= 1`),
every closed `GIsDTCOn F` sentence is decided by a deterministic, always-halting,
start-independent `GNPWA` preserving `NoJumps` whenever `nj = true`. -/
theorem tk_foDTC_alwaysHalts {numSyms k : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hk : 1 <= k)
    (phi : GFormula numSyms k 0) (hdtc : GIsDTCOn F phi) :
    Exists fun M : GNPWA numSyms k =>
      M.IsDet /\ (nj = true -> M.NoJumps) /\ GAlwaysHaltsOn M F /\ StartIndependentOn M F /\
        forall g, F g -> (GAcceptsAll M g <-> GFormulaLang phi g) := by
  let D := compileGFODTC tk hk phi hdtc
  let Bsent := gDetAutToSentenceBlock hk D
  let h0 : Fin k := Fin.mk 0 hk
  let origPeb : Fin D.numPebbles := Fin.mk 0 D.hle
  let retOrig : GBlock numSyms k D.numPebbles := gBlockOp (.retrieve origPeb)
  have hWF : Bsent.DetWF 0 :=
    gBlockAnd_detWF (gBlockOp_detWF (.drop h0 origPeb) 0 (Nat.zero_le _))
      (gBlockBranch_detWF (GBlock.detWF_mono (Nat.zero_le 1) D.detWF)
        (gBlockOp_detWF (.retrieve origPeb) 0 (Nat.zero_le _))
        (gBlockNeg_detWF (gBlockOp_detWF (.retrieve origPeb) 0 (Nat.zero_le _))))
  have hNJ : nj = true -> Bsent.NoJumps := fun hnj =>
    gBlockAnd_noJumps (gBlockOp_noJumps (o := .drop h0 origPeb) trivial)
      (gBlockBranch_noJumps (D.noJumps hnj)
        (gBlockOp_noJumps (o := .retrieve origPeb) trivial)
        (gBlockNeg_noJumps (gBlockOp_noJumps (o := .retrieve origPeb) trivial)))
  have hRun : forall g (hg : F g) (origin : Fin g.numNodes),
      (GFormulaLang phi g ->
        GReach Bsent.toGNPWA g (gInitConfig Bsent.toGNPWA g origin)
          (GConfig.mk Bsent.exitT (constTuple k origin) [])) /\
      (Not (GFormulaLang phi g) ->
        GReach Bsent.toGNPWA g (gInitConfig Bsent.toGNPWA g origin)
          (GConfig.mk Bsent.exitF (constTuple k origin) [])) := by
    intro g hg origin
    have hse0 : GStackEnv D.hle origin (emptyEnv : Fin 0 -> Fin g.numNodes)
        [Prod.mk origPeb origin] :=
      And.intro (by unfold GStackNodup; simp)
        (And.intro (fun p w hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
          rw [hm.1]; exact Nat.zero_lt_one)
          (And.intro (List.Mem.head _) (fun i => Fin.elim0 i)))
    have hdrop := gBlockOp_reach_drop h0 origPeb g (constTuple k origin) [] (fun hm => by cases hm)
    have hs := D.spec g hg origin emptyEnv [Prod.mk origPeb origin] hse0
    have hret := gBlockOp_reach_retrieve origPeb g (constTuple k origin) origin []
    constructor
    . intro hp
      exact gBlockAnd_reach_true (res := true) g hdrop
        (gBlockBranch_reach_true (res := true) g (hs.1 hp) hret)
    . intro hnp
      exact gBlockAnd_reach_true (res := false) g hdrop
        (gBlockBranch_reach_false (res := false) g (hs.2 hnp) (gBlockNeg_reach g hret))
  have hAccFrom : forall g (hg : F g) (origin : Fin g.numNodes),
      GAcceptsFrom Bsent.toGNPWA g origin <-> GFormulaLang phi g := by
    intro g hg origin
    have hr := hRun g hg origin
    constructor
    . intro hacc
      cases hacc with | intro c hc =>
      cases Classical.em (GFormulaLang phi g) with
      | inl hp => exact hp
      | inr hnp =>
        have hcf := gReach_halting_unique (M := Bsent.toGNPWA) hWF.2 g hc.1 hc.2.1 (hr.2 hnp)
          (GBlock.isHalting_of_noOutgoing g hWF.1.2.2.1)
        have haccEq := hc.2.2.2
        rw [hcf] at haccEq
        have heq : Bsent.exitF = Bsent.exitT := of_decide_eq_true haccEq
        exact False.elim (hWF.1.1 heq.symm)
    . intro hp
      exact Exists.intro (GConfig.mk Bsent.exitT (constTuple k origin) [])
        (And.intro (hr.1 hp) (And.intro (GBlock.isHalting_of_noOutgoing g hWF.1.2.1)
          (And.intro rfl (decide_eq_true rfl))))
  refine Exists.intro Bsent.toGNPWA (And.intro hWF.2 (And.intro hNJ (And.intro ?_ (And.intro ?_ ?_))))
  . intro g hg origin
    cases Classical.em (GFormulaLang phi g) with
    | inl hp =>
      exact Exists.intro (GConfig.mk Bsent.exitT (constTuple k origin) [])
        (And.intro ((hRun g hg origin).1 hp)
          (And.intro (GBlock.isHalting_of_noOutgoing g hWF.1.2.1) rfl))
    | inr hnp =>
      exact Exists.intro (GConfig.mk Bsent.exitF (constTuple k origin) [])
        (And.intro ((hRun g hg origin).2 hnp)
          (And.intro (GBlock.isHalting_of_noOutgoing g hWF.1.2.2.1) rfl))
  . intro g hg u1 u2 hu1
    exact (hAccFrom g hg u2).mpr ((hAccFrom g hg u1).mp hu1)
  . intro g hg
    constructor
    . intro hall; exact (hAccFrom g hg (Fin.mk 0 g.numNodes_pos)).mp (hall (Fin.mk 0 g.numNodes_pos))
    . intro hp u; exact (hAccFrom g hg u).mpr hp

/-! ## Section 2: Parametric Positive Nondeterministic Compiler (`FO+posTC^k <= NPW_k A`) -/

/-- Nondeterministic formula block realizing a positive NNF graph formula `phi` over
`GraphOrderToolkit F k nj`. -/
structure GPosFormulaAut {numSyms k n : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (phi : GFormula numSyms k n) where
  -- Number of pebbles available to the nondeterministic block.
  numPebbles : Nat
  -- Pebble `0` (`origin`) and free variables `1..n` fit inside `numPebbles`.
  hle : n + 1 <= numPebbles
  -- Underlying nondeterministic two-exit graph block.
  blk : GBlock numSyms k numPebbles
  -- Structural well-formedness above frozen base `n + 1`.
  wf : blk.WF (n + 1)
  -- `NoJumps` guarantee whenever `nj = true`.
  noJumps : nj = true -> blk.NoJumps
  -- Completeness: if `phi` holds, `blk` can reach `exitT` restoring heads and stack.
  fwd : forall (g : LabeledGraph numSyms), F g -> forall (origin : Fin g.numNodes)
      (env : Fin n -> Fin g.numNodes) (alpha : GPebStack g numPebbles),
    GStackEnv hle origin env alpha -> evalGFormula g phi env ->
    GReach blk.toGNPWA g (GConfig.mk blk.entry (constTuple k origin) alpha)
      (GConfig.mk blk.exitT (constTuple k origin) alpha)
  -- Soundness: any run reaching `exitT` restores heads and stack and witnesses `phi`.
  bwd : forall (g : LabeledGraph numSyms), F g -> forall (origin : Fin g.numNodes)
      (env : Fin n -> Fin g.numNodes) (alpha alpha' : GPebStack g numPebbles)
      (u' : Fin k -> Fin g.numNodes),
    GStackEnv hle origin env alpha ->
    GReach blk.toGNPWA g (GConfig.mk blk.entry (constTuple k origin) alpha)
      (GConfig.mk blk.exitT u' alpha') ->
    u' = constTuple k origin /\ alpha' = alpha /\ evalGFormula g phi env

/-- Convert any deterministic `GDetFormulaAut` into a `GPosFormulaAut`. -/
def gDetToPosAut {numSyms k n : Nat} {F : GraphFamily numSyms} {nj : Bool}
    {tk : GraphOrderToolkit F k nj} {phi : GFormula numSyms k n}
    (D : GDetFormulaAut tk phi) : GPosFormulaAut tk phi where
  numPebbles := D.numPebbles
  hle := D.hle
  blk := D.blk
  wf := D.detWF.1
  noJumps := D.noJumps
  fwd := fun g hg origin env alpha hse hp => (D.spec g hg origin env alpha hse).1 hp
  bwd := fun g hg origin env alpha alpha' u' hse hr => by
    have hs := D.spec g hg origin env alpha hse
    cases Classical.em (evalGFormula g phi env) with
    | inl hp =>
      have hEq := gDet_reach_exit_unique D.detWF g hr (Or.inl rfl) (hs.1 hp) (Or.inl rfl)
      exact And.intro (gConfig_heads_eq hEq) (And.intro (gConfig_stack_eq hEq) hp)
    | inr hnp =>
      have hEq := gDet_reach_exit_unique D.detWF g hr (Or.inl rfl) (hs.2 hnp) (Or.inr rfl)
      exact False.elim (D.detWF.1.1 (congrArg GConfig.state hEq))

/-- Lift a `GPosFormulaAut` to a larger pebble count `P' >= PA.numPebbles`. -/
def liftGPosAut {numSyms k n : Nat} {F : GraphFamily numSyms} {nj : Bool}
    {tk : GraphOrderToolkit F k nj} {phi : GFormula numSyms k n}
    (PA : GPosFormulaAut tk phi) (P' : Nat) (hP : PA.numPebbles <= P') :
    GPosFormulaAut tk phi where
  numPebbles := P'
  hle := Nat.le_trans PA.hle hP
  blk := gRemapPebbles (gFinLift hP) PA.blk
  wf := gRemapPebbles_wf (f := gFinLift hP) (fun _ hx => hx) PA.wf
  noJumps := fun hnj => gRemapPebbles_noJumps (gFinLift hP) (PA.noJumps hnj)
  fwd := fun g hg origin env alpha hse hp => by
    have hcmp : GStackCompat (n + 1) (gFinLift hP) (gEnvStack PA.hle origin env) alpha :=
      gStackCompat_of_gEnvStack PA.hle (gFinLift hP) (gFinLift_inj hP) origin env hse.1
        hse.2.2.1 (fun i => hse.2.2.2 i) (fun x hx => not_mem_fst_of_gStackBounded hse.2.1 hx)
    exact gRemapPebbles_reach PA.wf.2.2.2 g hcmp
      (PA.fwd g hg origin env (gEnvStack PA.hle origin env) (gStackEnv_gEnvStack PA.hle origin env) hp)
  bwd := fun g hg origin env alpha alpha' u' hse hr => by
    have hcmp : GStackCompat (n + 1) (gFinLift hP) (gEnvStack PA.hle origin env) alpha :=
      gStackCompat_of_gEnvStack PA.hle (gFinLift hP) (gFinLift_inj hP) origin env hse.1
        hse.2.2.1 (fun i => hse.2.2.2 i) (fun x hx => not_mem_fst_of_gStackBounded hse.2.1 hx)
    cases gRemapPebbles_reach_inv PA.wf.2.2.2 g hcmp hr with | intro g2 hg2 =>
      have hb := PA.bwd g hg origin env (gEnvStack PA.hle origin env)
        (g2 ++ gEnvStack PA.hle origin env) u' (gStackEnv_gEnvStack PA.hle origin env) hg2.2
      have hg2Nil : g2 = [] := by
        cases g2 with
        | nil => rfl
        | cons _ _ =>
          have hl := congrArg List.length hb.2.1
          simp only [List.length_cons, List.length_append] at hl
          omega
      rw [hg2Nil] at hg2
      exact And.intro hb.1 (And.intro hg2.1 hb.2.2)

/-- Every atomic graph formula satisfies `GIsDTCOn F`. -/
theorem gIsDTCOn_of_gIsAtom {numSyms k n : Nat} {F : GraphFamily numSyms}
    (phi : GFormula numSyms k n) (ha : GIsAtom phi) : GIsDTCOn F phi := by
  cases phi with
  | ff | tt | lab _ _ | edg _ _ _ | eq _ _ => trivial
  | neg _ | conj _ _ | disj _ _ | ex _ | all _ | tc _ _ _ => exact False.elim ha

/-- Nondeterministically guess an arbitrary node on head `0` starting from `constTuple k origin`. -/
def tkGuessNodeBlock {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P)
    (hk : 1 <= k) : GBlock numSyms k P :=
  gBlockNDetLoop (tk.moveHeadGuideSucc P base hb hP (Fin.mk 0 hk)) (gBlockConst true)

/-- Forward and backward specification of `tkGuessNodeBlock`. -/
theorem tkGuessNodeBlock_spec {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P)
    (hk : 1 <= k) (g : LabeledGraph numSyms) (hg : F g) (origin : Fin g.numNodes)
    (alpha : GPebStack g P) (hnd : GStackNodup alpha) (hbnd : GStackBounded base alpha)
    (horig : Membership.mem alpha (Prod.mk (Fin.mk 0 (by omega)) origin)) :
    let h0 : Fin k := Fin.mk 0 hk
    (forall w : Fin g.numNodes,
      GReach (tkGuessNodeBlock tk hb hP hk).toGNPWA g
        (GConfig.mk (tkGuessNodeBlock tk hb hP hk).entry (constTuple k origin) alpha)
        (GConfig.mk (tkGuessNodeBlock tk hb hP hk).exitT (gUpdateHead (constTuple k origin) h0 w) alpha)) /\
    (forall (u' : Fin k -> Fin g.numNodes) (alpha' : GPebStack g P),
      GReach (tkGuessNodeBlock tk hb hP hk).toGNPWA g
        (GConfig.mk (tkGuessNodeBlock tk hb hP hk).entry (constTuple k origin) alpha)
        (GConfig.mk (tkGuessNodeBlock tk hb hP hk).exitT u' alpha') ->
      alpha' = alpha /\ Exists fun w : Fin g.numNodes => u' = gUpdateHead (constTuple k origin) h0 w) := by
  let h0 : Fin k := Fin.mk 0 hk
  let ord := tk.nodeOrder g hg origin
  have hminOrd : ord.minNode = origin := tk.nodeOrder_min g hg origin
  have hr0 : ord.rank origin = 0 := by rw [<- hminOrd]; exact ord.rank_min
  constructor
  . intro w
    suffices forall (rem : Nat) (v : Fin g.numNodes),
        ord.rank w - ord.rank v = rem -> ord.rank v <= ord.rank w ->
        GReach (tkGuessNodeBlock tk hb hP hk).toGNPWA g
          (GConfig.mk (tkGuessNodeBlock tk hb hP hk).entry (gUpdateHead (constTuple k origin) h0 v) alpha)
          (GConfig.mk (tkGuessNodeBlock tk hb hP hk).exitT (gUpdateHead (constTuple k origin) h0 w) alpha) by
      have h0r := this (ord.rank w) origin (by rw [hr0]; omega) (by rw [hr0]; exact Nat.zero_le _)
      rw [gUpdateHead_constTuple_self] at h0r
      exact h0r
    intro rem
    induction rem with
    | zero =>
      intro v hrem hle
      have heq : v = w := ord.rank_inj (by omega)
      subst heq
      exact (gBlockNDetLoop_fwd g (u2 := gUpdateHead (constTuple k origin) h0 v) (a2 := alpha)).1 (RTC.refl _)
    | succ rem' ih =>
      intro v hrem hle
      cases hs : ord.succ v with
      | none =>
        have hlast := (ord.succ_none_iff v).mp hs
        have hltW := ord.rank_lt w
        omega
      | some v1 =>
        have h1idx := (ord.succ_some_iff v v1).mp hs
        have hmv := (tk.moveHeadGuideSucc_reach P base hb hP h0 g hg origin
          (gUpdateHead (constTuple k origin) h0 v) alpha hnd hbnd horig).1 v1
          (by rw [gUpdateHead_self]; exact hs)
        rw [gUpdateHead_twice] at hmv
        exact (gBlockNDetLoop_fwd g).2 hmv (ih v1 (by omega) (by omega))
  . intro u' alpha' hr
    have hsuccWF := tk.moveHeadGuideSucc_detWF P base hb hP h0
    cases gBlockNDetLoop_bwd hsuccWF.1 (gBlockConst_detWF true base).1 hr with
    | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
      have hconst := gDet_reach_exit_unique (gBlockConst_detWF true base) g ha1.2 (Or.inl rfl)
        (RTC.refl _) (Or.inl rfl)
      rw [gConfig_heads_eq hconst, gConfig_stack_eq hconst]
      have hinv : forall p q : Prod (Fin k -> Fin g.numNodes) (GPebStack g P),
          RTC (fun x y : Prod (Fin k -> Fin g.numNodes) (GPebStack g P) =>
            GReach (tk.moveHeadGuideSucc P base hb hP h0).toGNPWA g
              (GConfig.mk (tk.moveHeadGuideSucc P base hb hP h0).entry x.1 x.2)
              (GConfig.mk (tk.moveHeadGuideSucc P base hb hP h0).exitT y.1 y.2)) p q ->
          p.2 = alpha -> (Exists fun v : Fin g.numNodes => p.1 = gUpdateHead (constTuple k origin) h0 v) ->
          q.2 = alpha /\ Exists fun w : Fin g.numNodes => q.1 = gUpdateHead (constTuple k origin) h0 w := by
        intro p q hrtc
        induction hrtc with
        | refl _ => intro hp1 hp2; exact And.intro hp1 hp2
        | @step p1 p2 _ hst _ ih =>
          intro hp1 hp2
          cases hp2 with | intro v hv =>
            rw [hp1, hv] at hst
            cases hs : ord.succ v with
            | none =>
              have hmv := (tk.moveHeadGuideSucc_reach P base hb hP h0 g hg origin
                (gUpdateHead (constTuple k origin) h0 v) alpha hnd hbnd horig).2
                (by rw [gUpdateHead_self]; exact hs)
              have hEq := gDet_reach_exit_unique hsuccWF g hst (Or.inl rfl) hmv (Or.inr rfl)
              exact False.elim (hsuccWF.1.1 (congrArg GConfig.state hEq))
            | some v1 =>
              have hmv := (tk.moveHeadGuideSucc_reach P base hb hP h0 g hg origin
                (gUpdateHead (constTuple k origin) h0 v) alpha hnd hbnd horig).1 v1
                (by rw [gUpdateHead_self]; exact hs)
              rw [gUpdateHead_twice] at hmv
              have hEq := gDet_reach_exit_unique hsuccWF g hst (Or.inl rfl) hmv (Or.inl rfl)
              exact ih (gConfig_stack_eq hEq) (Exists.intro v1 (gConfig_heads_eq hEq))
      exact hinv _ _ ha1.1 rfl (Exists.intro origin (gUpdateHead_constTuple_self origin h0).symm)

/-- Nondeterministically guess an arbitrary `k`-tuple of graph nodes starting from `constTuple k origin`. -/
def tkGuessTupleBlock {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P) :
    GBlock numSyms k P :=
  gBlockNDetLoop (tkMoveTupleToLexSucc tk hb hP) (gBlockConst true)

/-- Forward and backward specification of `tkGuessTupleBlock`. -/
theorem tkGuessTupleBlock_spec {numSyms k P base : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hb : 1 <= base) (hP : base + tk.extraPebbles <= P)
    (g : LabeledGraph numSyms) (hg : F g) (origin : Fin g.numNodes)
    (alpha : GPebStack g P) (hnd : GStackNodup alpha) (hbnd : GStackBounded base alpha)
    (horig : Membership.mem alpha (Prod.mk (Fin.mk 0 (by omega)) origin)) :
    (forall w : Fin k -> Fin g.numNodes,
      GReach (tkGuessTupleBlock tk hb hP).toGNPWA g
        (GConfig.mk (tkGuessTupleBlock tk hb hP).entry (constTuple k origin) alpha)
        (GConfig.mk (tkGuessTupleBlock tk hb hP).exitT w alpha)) /\
    (forall (u' : Fin k -> Fin g.numNodes) (alpha' : GPebStack g P),
      GReach (tkGuessTupleBlock tk hb hP).toGNPWA g
        (GConfig.mk (tkGuessTupleBlock tk hb hP).entry (constTuple k origin) alpha)
        (GConfig.mk (tkGuessTupleBlock tk hb hP).exitT u' alpha') ->
      alpha' = alpha) := by
  let ord := tk.nodeOrder g hg origin
  have hminOrd : ord.minNode = origin := tk.nodeOrder_min g hg origin
  have hr0 : tupleRankOrd ord (constTuple k origin) = 0 := by
    have hEq : constTuple k origin = (fun _ : Fin k => ord.minNode) := funext fun _ => hminOrd.symm
    rw [hEq]
    exact tupleRankOrd_const_min ord
  constructor
  . intro w
    suffices forall (rem : Nat) (v : Fin k -> Fin g.numNodes),
        tupleRankOrd ord w - tupleRankOrd ord v = rem -> tupleRankOrd ord v <= tupleRankOrd ord w ->
        GReach (tkGuessTupleBlock tk hb hP).toGNPWA g
          (GConfig.mk (tkGuessTupleBlock tk hb hP).entry v alpha)
          (GConfig.mk (tkGuessTupleBlock tk hb hP).exitT w alpha) from
      this (tupleRankOrd ord w) (constTuple k origin)
        (by rw [hr0]; omega) (by rw [hr0]; exact Nat.zero_le _)
    intro rem
    induction rem with
    | zero =>
      intro v hrem hle
      have heq : v = w := tupleRankOrd_inj ord (by omega)
      subst heq
      exact (gBlockNDetLoop_fwd g (u2 := v) (a2 := alpha)).1 (RTC.refl _)
    | succ rem' ih =>
      intro v hrem hle
      cases tupleLexSuccOrd_minimal ord (by omega : tupleRankOrd ord v < tupleRankOrd ord w) with
      | intro v1 hv1 =>
        have hr1 := tupleLexSuccOrd_rank ord hv1.1
        exact (gBlockNDetLoop_fwd g).2
          ((tkMoveTupleToLexSucc_reach tk hb hP g hg origin v alpha hnd hbnd horig).1 v1 hv1.1)
          (ih v1 (by omega) (by omega))
  . intro u' alpha' hr
    have hlexWF := tkMoveTupleToLexSucc_detWF tk hb hP
    cases gBlockNDetLoop_bwd hlexWF.1 (gBlockConst_detWF true base).1 hr with
    | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
      have hconst := gDet_reach_exit_unique (gBlockConst_detWF true base) g ha1.2 (Or.inl rfl)
        (RTC.refl _) (Or.inl rfl)
      rw [gConfig_stack_eq hconst]
      have hinv : forall p q : Prod (Fin k -> Fin g.numNodes) (GPebStack g P),
          RTC (fun x y : Prod (Fin k -> Fin g.numNodes) (GPebStack g P) =>
            GReach (tkMoveTupleToLexSucc tk hb hP).toGNPWA g
              (GConfig.mk (tkMoveTupleToLexSucc tk hb hP).entry x.1 x.2)
              (GConfig.mk (tkMoveTupleToLexSucc tk hb hP).exitT y.1 y.2)) p q ->
          p.2 = alpha -> q.2 = alpha := by
        intro p q hrtc
        induction hrtc with
        | refl _ => intro hp; exact hp
        | @step p1 p2 _ hst _ ih =>
          intro hp1
          rw [hp1] at hst
          cases hs : tupleLexSuccOrd ord p1.1 with
          | none =>
            have hEq := gDet_reach_exit_unique hlexWF g hst (Or.inl rfl)
              ((tkMoveTupleToLexSucc_reach tk hb hP g hg origin p1.1 alpha hnd hbnd horig).2 hs)
              (Or.inr rfl)
            exact False.elim (hlexWF.1.1 (congrArg GConfig.state hEq))
          | some v1 =>
            have hEq := gDet_reach_exit_unique hlexWF g hst (Or.inl rfl)
              ((tkMoveTupleToLexSucc_reach tk hb hP g hg origin p1.1 alpha hnd hbnd horig).1 v1 hs)
              (Or.inl rfl)
            exact ih (gConfig_stack_eq hEq)
      exact hinv _ _ ha1.1 rfl

/-- Nondeterministic existential compilation helper for `compileGNNFPosTC`. -/
def compileGExPos {numSyms k n : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hk : 1 <= k)
    {phi : GFormula numSyms k (n + 1)} (P1 : GPosFormulaAut tk phi) :
    GPosFormulaAut tk (GFormula.ex phi) := by
  let P := Nat.max P1.numPebbles (n + 2 + tk.extraPebbles)
  let L1 := liftGPosAut P1 P (Nat.le_max_left _ _)
  have hP : n + 2 + tk.extraPebbles <= P := Nat.le_max_right _ _
  let h0 : Fin k := Fin.mk 0 hk
  let xn : Fin P := Fin.mk (n + 1) (by omega)
  let Bguess := tkGuessNodeBlock tk (by omega : 1 <= n + 2) hP hk
  let toOrig := tk.moveHeadToOrigin P (n + 2) (by omega) hP h0
  let Bstep1 := gBlockSeqTOnly Bguess (gBlockOp (.drop h0 xn))
  let Bstep2 := gBlockSeqTOnly toOrig (gBlockSeqTOnly L1.blk (gBlockOp (.retrieve xn)))
  let B := gBlockSeqTOnly Bstep1 Bstep2
  have hWFg : Bguess.WF (n + 1) := gBlockNDetLoop_wf
    (GBlock.wf_mono (Nat.le_succ (n + 1)) (tk.moveHeadGuideSucc_detWF P (n + 2) (by omega) hP h0).1)
    (gBlockConst_detWF true (n + 1)).1
  have hWF1 : Bstep1.WF (n + 1) := gBlockSeqTOnly_wf hWFg
    (gBlockOp_detWF (.drop h0 xn) (n + 1) (Nat.le_refl _)).1
  have hWFto : toOrig.DetWF (n + 1) :=
    GBlock.detWF_mono (Nat.le_succ (n + 1)) (tk.moveHeadToOrigin_detWF P (n + 2) (by omega) hP h0)
  have hWF2 : Bstep2.WF (n + 1) := gBlockSeqTOnly_wf hWFto.1
    (gBlockSeqTOnly_wf (GBlock.wf_mono (Nat.le_succ (n + 1)) L1.wf)
      (gBlockOp_detWF (.retrieve xn) (n + 1) (Nat.le_refl _)).1)
  have hNJ : nj = true -> B.NoJumps := fun hnj =>
    gBlockSeqTOnly_noJumps
      (gBlockSeqTOnly_noJumps
        (gBlockNDetLoop_noJumps (tk.moveHeadGuideSucc_noJumps hnj P (n + 2) (by omega) hP h0)
          (gBlockConst_noJumps true))
        (gBlockOp_noJumps (o := .drop h0 xn) trivial))
      (gBlockSeqTOnly_noJumps (tk.moveHeadToOrigin_noJumps hnj P (n + 2) (by omega) hP h0)
        (gBlockSeqTOnly_noJumps (L1.noJumps hnj) (gBlockOp_noJumps (o := .retrieve xn) trivial)))
  refine GPosFormulaAut.mk P (by omega) B (gBlockSeqTOnly_wf hWF1 hWF2) hNJ ?_ ?_
  . intro g hg origin env alpha hse hex
    cases hex with | intro w hw =>
      have hbnd2 : GStackBounded (n + 2) alpha := gStackBounded_mono (Nat.le_succ (n + 1)) hse.2.1
      have hnot := not_mem_fst_of_gStackBounded hse.2.1 (x := xn) (Nat.le_refl (n + 1))
      have hse' := gStackEnv_snoc (hle := by omega) hse w
      have hdrop := gBlockOp_reach_drop h0 xn g (gUpdateHead (constTuple k origin) h0 w) alpha hnot
      rw [gUpdateHead_self] at hdrop
      have hrt := tk.moveHeadToOrigin_reach P (n + 2) (by omega) hP h0 g hg origin
        (gUpdateHead (constTuple k origin) h0 w) (Prod.mk xn w :: alpha) hse'.1 hse'.2.1 hse'.2.2.1
      rw [gUpdateHead_constTuple_reset] at hrt
      exact gBlockSeqTOnly_fwd g
        (gBlockSeqTOnly_fwd g
          ((tkGuessNodeBlock_spec tk (by omega) hP hk g hg origin alpha hse.1 hbnd2 hse.2.2.1).1 w) hdrop)
        (gBlockSeqTOnly_fwd g hrt
          (gBlockSeqTOnly_fwd g (L1.fwd g hg origin (snocEnv env w) _ hse' hw)
            (gBlockOp_reach_retrieve xn g (constTuple k origin) w alpha)))
  . intro g hg origin env alpha alpha' u' hse hr
    have hbnd2 : GStackBounded (n + 2) alpha := gStackBounded_mono (Nat.le_succ (n + 1)) hse.2.1
    have hnot := not_mem_fst_of_gStackBounded hse.2.1 (x := xn) (Nat.le_refl (n + 1))
    cases gBlockSeqTOnly_bwd hWF1 hWF2 hr with | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
      cases gBlockSeqTOnly_bwd hWFg (gBlockOp_detWF (.drop h0 xn) (n + 1) (Nat.le_refl _)).1 ha1.1 with
      | intro uG huG => cases huG with | intro aG haG =>
        have hgG := (tkGuessNodeBlock_spec tk (by omega) hP hk g hg origin alpha hse.1 hbnd2 hse.2.2.1).2
          uG aG haG.1
        cases hgG.2 with | intro w hw =>
          rw [hgG.1, hw] at haG
          have hse' := gStackEnv_snoc (hle := by omega) hse w
          have hdrop := gBlockOp_reach_drop h0 xn g (gUpdateHead (constTuple k origin) h0 w) alpha hnot
          rw [gUpdateHead_self] at hdrop
          have hEqD := gDet_reach_exit_unique (gBlockOp_detWF (.drop h0 xn) (n + 1) (Nat.le_refl _))
            g haG.2 (Or.inl rfl) hdrop (Or.inl rfl)
          rw [gConfig_heads_eq hEqD, gConfig_stack_eq hEqD] at ha1
          cases gBlockSeqTOnly_bwd hWFto.1
              (gBlockSeqTOnly_wf (GBlock.wf_mono (Nat.le_succ (n + 1)) L1.wf)
                (gBlockOp_detWF (.retrieve xn) (n + 1) (Nat.le_refl _)).1) ha1.2 with
          | intro uR huR => cases huR with | intro aR haR =>
            have hrt := tk.moveHeadToOrigin_reach P (n + 2) (by omega) hP h0 g hg origin
              (gUpdateHead (constTuple k origin) h0 w) (Prod.mk xn w :: alpha) hse'.1 hse'.2.1 hse'.2.2.1
            rw [gUpdateHead_constTuple_reset] at hrt
            have hEqR := gDet_reach_exit_unique hWFto g haR.1 (Or.inl rfl) hrt (Or.inl rfl)
            rw [gConfig_heads_eq hEqR, gConfig_stack_eq hEqR] at haR
            cases gBlockSeqTOnly_bwd (GBlock.wf_mono (Nat.le_succ (n + 1)) L1.wf)
                (gBlockOp_detWF (.retrieve xn) (n + 1) (Nat.le_refl _)).1 haR.2 with
            | intro uP huP => cases huP with | intro aP haP =>
              have hP1 := L1.bwd g hg origin (snocEnv env w) _ aP uP hse' haP.1
              rw [hP1.1, hP1.2.1] at haP
              have hEqRet := gDet_reach_exit_unique
                (gBlockOp_detWF (.retrieve xn) (n + 1) (Nat.le_refl _))
                g haP.2 (Or.inl rfl) (gBlockOp_reach_retrieve xn g (constTuple k origin) w alpha) (Or.inl rfl)
              exact And.intro (gConfig_heads_eq hEqRet)
                (And.intro (gConfig_stack_eq hEqRet) (Exists.intro w hP1.2.2))

/-- Nondeterministic universal compilation helper for `compileGNNFPosTC`. -/
def compileGAllPos {numSyms k n : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hk : 1 <= k)
    {phi : GFormula numSyms k (n + 1)} (P1 : GPosFormulaAut tk phi) :
    GPosFormulaAut tk (GFormula.all phi) := by
  let P := Nat.max P1.numPebbles (n + 2 + tk.extraPebbles)
  let L1 := liftGPosAut P1 P (Nat.le_max_left _ _)
  have hP : n + 2 + tk.extraPebbles <= P := Nat.le_max_right _ _
  let h0 : Fin k := Fin.mk 0 hk
  let xn : Fin P := Fin.mk (n + 1) (by omega)
  let toOrig := tk.moveHeadToOrigin P (n + 2) (by omega) hP h0
  let toXn := tk.moveHeadToPebble P (n + 2) (by omega) hP h0 xn (Nat.lt_succ_self _)
  let adv := tk.moveHeadGuideSucc P (n + 2) (by omega) hP h0
  let Bpre := gBlockSeqTOnly (gBlockOp (.drop h0 xn)) toOrig
  let Bpost := gBlockSeqTOnly toXn (gBlockOp (.retrieve xn))
  let Bchk := gBlockSeqTOnly Bpre (gBlockSeqTOnly L1.blk Bpost)
  let B := gBlockAllScan Bchk adv
  have hWFto : toOrig.DetWF (n + 1) :=
    GBlock.detWF_mono (Nat.le_succ (n + 1)) (tk.moveHeadToOrigin_detWF P (n + 2) (by omega) hP h0)
  have hWFtoXn : toXn.DetWF (n + 1) :=
    GBlock.detWF_mono (Nat.le_succ (n + 1))
      (tk.moveHeadToPebble_detWF P (n + 2) (by omega) hP h0 xn (Nat.lt_succ_self _))
  have hWFadv : adv.DetWF (n + 1) :=
    GBlock.detWF_mono (Nat.le_succ (n + 1)) (tk.moveHeadGuideSucc_detWF P (n + 2) (by omega) hP h0)
  have hWFpre : Bpre.WF (n + 1) := gBlockSeqTOnly_wf
    (gBlockOp_detWF (.drop h0 xn) (n + 1) (Nat.le_refl _)).1 hWFto.1
  have hWFpost : Bpost.WF (n + 1) := gBlockSeqTOnly_wf hWFtoXn.1
    (gBlockOp_detWF (.retrieve xn) (n + 1) (Nat.le_refl _)).1
  have hWFchk : Bchk.WF (n + 1) := gBlockSeqTOnly_wf hWFpre
    (gBlockSeqTOnly_wf (GBlock.wf_mono (Nat.le_succ (n + 1)) L1.wf) hWFpost)
  have hWF : B.WF (n + 1) := gBlockAllScan_wf hWFchk hWFadv.1
  have hNJ : nj = true -> B.NoJumps := fun hnj =>
    gBlockAllScan_noJumps
      (gBlockSeqTOnly_noJumps
        (gBlockSeqTOnly_noJumps (gBlockOp_noJumps (o := .drop h0 xn) trivial)
          (tk.moveHeadToOrigin_noJumps hnj P (n + 2) (by omega) hP h0))
        (gBlockSeqTOnly_noJumps (L1.noJumps hnj)
          (gBlockSeqTOnly_noJumps
            (tk.moveHeadToPebble_noJumps hnj P (n + 2) (by omega) hP h0 xn (Nat.lt_succ_self _))
            (gBlockOp_noJumps (o := .retrieve xn) trivial))))
      (tk.moveHeadGuideSucc_noJumps hnj P (n + 2) (by omega) hP h0)
  refine GPosFormulaAut.mk P (by omega) B hWF hNJ ?_ ?_
  . intro g hg origin env alpha hse hall
    let ord := tk.nodeOrder g hg origin
    have hminOrd : ord.minNode = origin := tk.nodeOrder_min g hg origin
    have hbnd2 : GStackBounded (n + 2) alpha := gStackBounded_mono (Nat.le_succ (n + 1)) hse.2.1
    have hnot := not_mem_fst_of_gStackBounded hse.2.1 (x := xn) (Nat.le_refl (n + 1))
    have hChk : forall w : Fin g.numNodes,
        GReach Bchk.toGNPWA g (GConfig.mk Bchk.entry (gUpdateHead (constTuple k origin) h0 w) alpha)
          (GConfig.mk Bchk.exitT (gUpdateHead (constTuple k origin) h0 w) alpha) := fun w => by
      have hse' := gStackEnv_snoc (hle := by omega) hse w
      have hdrop := gBlockOp_reach_drop h0 xn g (gUpdateHead (constTuple k origin) h0 w) alpha hnot
      rw [gUpdateHead_self] at hdrop
      have hrt := tk.moveHeadToOrigin_reach P (n + 2) (by omega) hP h0 g hg origin
        (gUpdateHead (constTuple k origin) h0 w) (Prod.mk xn w :: alpha) hse'.1 hse'.2.1 hse'.2.2.1
      rw [gUpdateHead_constTuple_reset] at hrt
      exact gBlockSeqTOnly_fwd g (gBlockSeqTOnly_fwd g hdrop hrt)
        (gBlockSeqTOnly_fwd g (L1.fwd g hg origin (snocEnv env w) _ hse' (hall w))
          (gBlockSeqTOnly_fwd g
            (tk.moveHeadToPebble_reach P (n + 2) (by omega) hP h0 xn (Nat.lt_succ_self _) g hg origin w
              (constTuple k origin) _ hse'.1 hse'.2.1 hse'.2.2.1 (List.Mem.head _))
            (gBlockOp_reach_retrieve xn g _ w alpha)))
    suffices forall (rem : Nat) (w : Fin g.numNodes), g.numNodes - ord.rank w = rem ->
        GReach B.toGNPWA g (GConfig.mk B.entry (gUpdateHead (constTuple k origin) h0 w) alpha)
          (GConfig.mk B.exitT (constTuple k origin) alpha) by
      have h0r := this (g.numNodes - ord.rank origin) origin rfl
      rw [gUpdateHead_constTuple_self] at h0r
      exact h0r
    intro rem
    induction rem with
    | zero => intro w hrem; have := ord.rank_lt w; omega
    | succ rem' ih =>
      intro w hrem
      have hsucc := tk.moveHeadGuideSucc_reach P (n + 2) (by omega) hP h0 g hg origin
        (gUpdateHead (constTuple k origin) h0 w) alpha hse.1 hbnd2 hse.2.2.1
      rw [gUpdateHead_self] at hsucc
      cases hs : ord.succ w with
      | none =>
        have hmv := hsucc.2 hs
        rw [gUpdateHead_constTuple_reset] at hmv
        exact (gBlockAllScan_fwd g (u3 := constTuple k origin) (a3 := alpha)).1 (hChk w) hmv
      | some w1 =>
        have h1idx := (ord.succ_some_iff w w1).mp hs
        have hmv := hsucc.1 w1 hs
        rw [gUpdateHead_twice] at hmv
        exact (gBlockAllScan_fwd g).2 (hChk w) hmv (ih w1 (by omega))
  . intro g hg origin env alpha alpha' u' hse hr
    let ord := tk.nodeOrder g hg origin
    have hminOrd : ord.minNode = origin := tk.nodeOrder_min g hg origin
    have hbnd2 : GStackBounded (n + 2) alpha := gStackBounded_mono (Nat.le_succ (n + 1)) hse.2.1
    have hnot := not_mem_fst_of_gStackBounded hse.2.1 (x := xn) (Nat.le_refl (n + 1))
    have hChkBwd : forall (w : Fin g.numNodes) uM aM,
        GReach Bchk.toGNPWA g (GConfig.mk Bchk.entry (gUpdateHead (constTuple k origin) h0 w) alpha)
          (GConfig.mk Bchk.exitT uM aM) ->
        uM = gUpdateHead (constTuple k origin) h0 w /\ aM = alpha /\
          evalGFormula g phi (snocEnv env w) := by
      intro w uM aM hrc
      have hse' := gStackEnv_snoc (hle := by omega) hse w
      cases gBlockSeqTOnly_bwd hWFpre
          (gBlockSeqTOnly_wf (GBlock.wf_mono (Nat.le_succ (n + 1)) L1.wf) hWFpost) hrc with
      | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
        cases gBlockSeqTOnly_bwd (gBlockOp_detWF (.drop h0 xn) (n + 1) (Nat.le_refl _)).1 hWFto.1 ha1.1 with
        | intro uD huD => cases huD with | intro aD haD =>
          have hdrop := gBlockOp_reach_drop h0 xn g (gUpdateHead (constTuple k origin) h0 w) alpha hnot
          rw [gUpdateHead_self] at hdrop
          have hEqD := gDet_reach_exit_unique (gBlockOp_detWF (.drop h0 xn) (n + 1) (Nat.le_refl _))
            g haD.1 (Or.inl rfl) hdrop (Or.inl rfl)
          rw [gConfig_heads_eq hEqD, gConfig_stack_eq hEqD] at haD
          have hrt := tk.moveHeadToOrigin_reach P (n + 2) (by omega) hP h0 g hg origin
            (gUpdateHead (constTuple k origin) h0 w) (Prod.mk xn w :: alpha) hse'.1 hse'.2.1 hse'.2.2.1
          rw [gUpdateHead_constTuple_reset] at hrt
          have hEqR := gDet_reach_exit_unique hWFto g haD.2 (Or.inl rfl) hrt (Or.inl rfl)
          rw [gConfig_heads_eq hEqR, gConfig_stack_eq hEqR] at ha1
          cases gBlockSeqTOnly_bwd (GBlock.wf_mono (Nat.le_succ (n + 1)) L1.wf) hWFpost ha1.2 with
          | intro uP huP => cases huP with | intro aP haP =>
            have hP1 := L1.bwd g hg origin (snocEnv env w) _ aP uP hse' haP.1
            rw [hP1.1, hP1.2.1] at haP
            cases gBlockSeqTOnly_bwd hWFtoXn.1
                (gBlockOp_detWF (.retrieve xn) (n + 1) (Nat.le_refl _)).1 haP.2 with
            | intro uT huT => cases huT with | intro aT haT =>
              have hEqT := gDet_reach_exit_unique hWFtoXn g haT.1 (Or.inl rfl)
                (tk.moveHeadToPebble_reach P (n + 2) (by omega) hP h0 xn (Nat.lt_succ_self _) g hg origin w
                  (constTuple k origin) _ hse'.1 hse'.2.1 hse'.2.2.1 (List.Mem.head _)) (Or.inl rfl)
              rw [gConfig_heads_eq hEqT, gConfig_stack_eq hEqT] at haT
              have hEqRet := gDet_reach_exit_unique
                (gBlockOp_detWF (.retrieve xn) (n + 1) (Nat.le_refl _))
                g haT.2 (Or.inl rfl) (gBlockOp_reach_retrieve xn g _ w alpha) (Or.inl rfl)
              exact And.intro (gConfig_heads_eq hEqRet) (And.intro (gConfig_stack_eq hEqRet) hP1.2.2)
    suffices forall (bound nSteps : Nat) (w : Fin g.numNodes), nSteps <= bound ->
        GReachN B.toGNPWA g nSteps (GConfig.mk B.entry (gUpdateHead (constTuple k origin) h0 w) alpha)
          (GConfig.mk B.exitT u' alpha') ->
        u' = constTuple k origin /\ alpha' = alpha /\
          forall w' : Fin g.numNodes, ord.rank w <= ord.rank w' -> evalGFormula g phi (snocEnv env w') by
      cases gReachN_of_gReach hr with | intro ns hns =>
        rw [<- gUpdateHead_constTuple_self origin h0] at hns
        have hres := this ns ns origin (Nat.le_refl ns) hns
        have hr0 : ord.rank origin = 0 := by rw [<- hminOrd]; exact ord.rank_min
        exact And.intro hres.1 (And.intro hres.2.1
          (fun w' => hres.2.2 w' (by rw [hr0]; exact Nat.zero_le _)))
    intro bound
    induction bound with
    | zero =>
      intro ns w hle hns
      cases gBlockAllScan_reachN_inv hWFchk hWFadv.1 hns with
      | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
        have hc := hChkBwd w u1 a1 ha1.1
        rw [hc.1, hc.2.1] at ha1
        cases ha1.2 with
        | inl hfin =>
          cases hs : ord.succ w with
          | none =>
            have hmv := (tk.moveHeadGuideSucc_reach P (n + 2) (by omega) hP h0 g hg origin
              (gUpdateHead (constTuple k origin) h0 w) alpha hse.1 hbnd2 hse.2.2.1).2
              (by rw [gUpdateHead_self]; exact hs)
            rw [gUpdateHead_constTuple_reset] at hmv
            have hEq := gDet_reach_exit_unique hWFadv g hfin (Or.inr rfl) hmv (Or.inr rfl)
            have hlast := (ord.succ_none_iff w).mp hs
            refine And.intro (gConfig_heads_eq hEq) (And.intro (gConfig_stack_eq hEq) (fun w' hw' => ?_))
            have hlt' := ord.rank_lt w'
            rw [ord.rank_inj (by omega : ord.rank w' = ord.rank w)]
            exact hc.2.2
          | some w1 =>
            have hmv := (tk.moveHeadGuideSucc_reach P (n + 2) (by omega) hP h0 g hg origin
              (gUpdateHead (constTuple k origin) h0 w) alpha hse.1 hbnd2 hse.2.2.1).1 w1
              (by rw [gUpdateHead_self]; exact hs)
            have hEq := gDet_reach_exit_unique hWFadv g hfin (Or.inr rfl) hmv (Or.inl rfl)
            exact False.elim (hWFadv.1.1 (congrArg GConfig.state hEq).symm)
        | inr hcont =>
          cases hcont with | intro _ h1 => cases h1 with | intro _ h2 =>
            cases h2 with | intro n2 hn2 => omega
    | succ b' ih =>
      intro ns w hle hns
      cases gBlockAllScan_reachN_inv hWFchk hWFadv.1 hns with
      | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
        have hc := hChkBwd w u1 a1 ha1.1
        rw [hc.1, hc.2.1] at ha1
        cases hs : ord.succ w with
        | none =>
          have hmv := (tk.moveHeadGuideSucc_reach P (n + 2) (by omega) hP h0 g hg origin
            (gUpdateHead (constTuple k origin) h0 w) alpha hse.1 hbnd2 hse.2.2.1).2
            (by rw [gUpdateHead_self]; exact hs)
          rw [gUpdateHead_constTuple_reset] at hmv
          cases ha1.2 with
          | inl hfin =>
            have hEq := gDet_reach_exit_unique hWFadv g hfin (Or.inr rfl) hmv (Or.inr rfl)
            have hlast := (ord.succ_none_iff w).mp hs
            refine And.intro (gConfig_heads_eq hEq) (And.intro (gConfig_stack_eq hEq) (fun w' hw' => ?_))
            have hlt' := ord.rank_lt w'
            rw [ord.rank_inj (by omega : ord.rank w' = ord.rank w)]
            exact hc.2.2
          | inr hcont =>
            cases hcont with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ hn2 =>
              have hEq := gDet_reach_exit_unique hWFadv g hn2.2.1 (Or.inl rfl) hmv (Or.inr rfl)
              exact False.elim (hWFadv.1.1 (congrArg GConfig.state hEq))
        | some w1 =>
          have h1idx := (ord.succ_some_iff w w1).mp hs
          have hmv := (tk.moveHeadGuideSucc_reach P (n + 2) (by omega) hP h0 g hg origin
            (gUpdateHead (constTuple k origin) h0 w) alpha hse.1 hbnd2 hse.2.2.1).1 w1
            (by rw [gUpdateHead_self]; exact hs)
          rw [gUpdateHead_twice] at hmv
          cases ha1.2 with
          | inl hfin =>
            have hEq := gDet_reach_exit_unique hWFadv g hfin (Or.inr rfl) hmv (Or.inl rfl)
            exact False.elim (hWFadv.1.1 (congrArg GConfig.state hEq).symm)
          | inr hcont =>
            cases hcont with | intro u2 h1 => cases h1 with | intro a2 h2 => cases h2 with | intro n2 hn2 =>
              have hEq := gDet_reach_exit_unique hWFadv g hn2.2.1 (Or.inl rfl) hmv (Or.inl rfl)
              have hnext := hn2.2.2
              rw [gConfig_heads_eq hEq, gConfig_stack_eq hEq] at hnext
              have hrec := ih n2 w1 (by omega) hnext
              refine And.intro hrec.1 (And.intro hrec.2.1 (fun w' hw' => ?_))
              by_cases heq : ord.rank w' = ord.rank w
              . rw [ord.rank_inj heq]; exact hc.2.2
              . exact hrec.2.2 w' (by omega)

/-- Nondeterministic `2k`-pebble forward path-guessing compilation for `GFormula.tc`. -/
def compileGTCPos {numSyms k n : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) {phi : GFormula numSyms k (n + 2 * k)}
    (P1 : GPosFormulaAut tk phi) (u v : Fin k -> Fin n) :
    GPosFormulaAut tk (GFormula.tc phi u v) := by
  let b2 := n + 1 + 2 * k
  let P := Nat.max P1.numPebbles (b2 + tk.extraPebbles)
  let L1 := liftGPosAut P1 P (Nat.le_max_left _ _)
  have hPb2 : b2 + tk.extraPebbles <= P := Nat.le_max_right _ _
  have hb2 : 1 <= b2 := by dsimp only [b2]; omega
  have h1 : n + 2 * k + 1 <= P := L1.hle
  let uPeb : Fin k -> Fin P := fun i => Fin.mk ((u i).val + 1) (by have := (u i).isLt; omega)
  let vPeb : Fin k -> Fin P := fun i => Fin.mk ((v i).val + 1) (by have := (v i).isLt; omega)
  let xPeb : Fin k -> Fin P := fun i => Fin.mk (n + 1 + i.val) (by have := i.isLt; omega)
  let yPeb : Fin k -> Fin P := fun i => Fin.mk (n + 1 + k + i.val) (by have := i.isLt; omega)
  have huLt : forall i : Fin k, (uPeb i).val < b2 := fun i => by dsimp only [uPeb, b2]; have := (u i).isLt; omega
  have hxLt : forall i : Fin k, (xPeb i).val < b2 := fun i => by dsimp only [xPeb, b2]; have := i.isLt; omega
  have hyLt : forall i : Fin k, (yPeb i).val < b2 := fun i => by dsimp only [yPeb, b2]; have := i.isLt; omega
  have hxGe : forall i : Fin k, n + 1 <= (xPeb i).val := fun i => by dsimp only [xPeb]; omega
  have hyGe : forall i : Fin k, n + 1 <= (yPeb i).val := fun i => by dsimp only [yPeb]; omega
  let toOrig := tkMoveAllHeadsToOrigin tk hb2 hPb2
  let toU := tkMoveTupleToPebbles tk hb2 hPb2 uPeb huLt
  let toY := tkMoveTupleToPebbles tk hb2 hPb2 yPeb hyLt
  let Bguess := tkGuessTupleBlock tk hb2 hPb2
  let Bdone := gBlockSeqTOnly (gCheckTupleEqPebbles vPeb) toOrig
  let Bpre1 := gBlockSeqTOnly (gDropTuple xPeb) toOrig
  let Bpre2 := gBlockSeqTOnly Bguess (gBlockSeqTOnly (gDropTuple yPeb) toOrig)
  let Bpost := gBlockSeqTOnly toY (gBlockSeqTOnly (gRetrieveTuple yPeb) (gRetrieveTuple xPeb))
  let Bstep := gBlockSeqTOnly (gBlockSeqTOnly Bpre1 Bpre2) (gBlockSeqTOnly L1.blk Bpost)
  let B := gBlockSeqTOnly toU (gBlockNDetLoop Bstep Bdone)
  have hleB : n + 1 <= b2 := by dsimp only [b2]; omega
  have hWFtoO : toOrig.DetWF (n + 1) := GBlock.detWF_mono hleB (tkMoveAllHeadsToOrigin_detWF tk hb2 hPb2)
  have hWFtoU : toU.DetWF (n + 1) := GBlock.detWF_mono hleB (tkMoveTupleToPebbles_detWF tk hb2 hPb2 uPeb huLt)
  have hWFtoY : toY.DetWF (n + 1) := GBlock.detWF_mono hleB (tkMoveTupleToPebbles_detWF tk hb2 hPb2 yPeb hyLt)
  have hWFdone : Bdone.WF (n + 1) :=
    gBlockSeqTOnly_wf (gCheckTupleEqPebbles_detWF vPeb (n + 1)).1 hWFtoO.1
  have hWFpre1 : Bpre1.WF (n + 1) := gBlockSeqTOnly_wf (gDropTuple_detWF hxGe).1 hWFtoO.1
  have hWFguess : Bguess.WF (n + 1) := gBlockNDetLoop_wf
    (GBlock.wf_mono hleB (tkMoveTupleToLexSucc_detWF tk hb2 hPb2).1)
    (gBlockConst_detWF true (n + 1)).1
  have hWFpre2 : Bpre2.WF (n + 1) := gBlockSeqTOnly_wf hWFguess
    (gBlockSeqTOnly_wf (gDropTuple_detWF hyGe).1 hWFtoO.1)
  have hWFpost : Bpost.WF (n + 1) := gBlockSeqTOnly_wf hWFtoY.1
    (gBlockSeqTOnly_wf (gRetrieveTuple_detWF hyGe).1 (gRetrieveTuple_detWF hxGe).1)
  have hWFstep : Bstep.WF (n + 1) := gBlockSeqTOnly_wf (gBlockSeqTOnly_wf hWFpre1 hWFpre2)
    (gBlockSeqTOnly_wf (GBlock.wf_mono (by omega : n + 1 <= n + 2 * k + 1) L1.wf) hWFpost)
  have hWF : B.WF (n + 1) := gBlockSeqTOnly_wf hWFtoU.1 (gBlockNDetLoop_wf hWFstep hWFdone)
  have hNJ : nj = true -> B.NoJumps := fun hnj =>
    gBlockSeqTOnly_noJumps (tkMoveTupleToPebbles_noJumps tk hnj hb2 hPb2 uPeb huLt)
      (gBlockNDetLoop_noJumps
        (gBlockSeqTOnly_noJumps
          (gBlockSeqTOnly_noJumps
            (gBlockSeqTOnly_noJumps (gDropTuple_noJumps xPeb) (tkMoveAllHeadsToOrigin_noJumps tk hnj hb2 hPb2))
            (gBlockSeqTOnly_noJumps
              (gBlockNDetLoop_noJumps (tkMoveTupleToLexSucc_noJumps tk hnj hb2 hPb2)
                (gBlockConst_noJumps true))
              (gBlockSeqTOnly_noJumps (gDropTuple_noJumps yPeb)
                (tkMoveAllHeadsToOrigin_noJumps tk hnj hb2 hPb2))))
          (gBlockSeqTOnly_noJumps (L1.noJumps hnj)
            (gBlockSeqTOnly_noJumps (tkMoveTupleToPebbles_noJumps tk hnj hb2 hPb2 yPeb hyLt)
              (gBlockSeqTOnly_noJumps (gRetrieveTuple_noJumps yPeb) (gRetrieveTuple_noJumps xPeb)))))
        (gBlockSeqTOnly_noJumps (gCheckTupleEqPebbles_noJumps vPeb)
          (tkMoveAllHeadsToOrigin_noJumps tk hnj hb2 hPb2)))
  have hxInj : forall i j : Fin k, xPeb i = xPeb j -> i = j :=
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp only [xPeb] at this; omega)
  have hyInj : forall i j : Fin k, yPeb i = yPeb j -> i = j :=
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp only [yPeb] at this; omega)
  have hStackXY : forall {g : LabeledGraph numSyms} (origin : Fin g.numNodes)
      (env : Fin n -> Fin g.numNodes) (alpha : GPebStack g P)
      (hse : GStackEnv (by omega : n + 1 <= P) origin env alpha) (a b : Fin k -> Fin g.numNodes),
      GStackEnv h1 origin (append2k env a b) (gPushTuple b yPeb (gPushTuple a xPeb alpha)) := by
    intro g origin env alpha hse a b
    have hxDisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xPeb i)) :=
      fun i => not_mem_fst_of_gStackBounded hse.2.1 (hxGe i)
    have hndX := gStackNodup_pushTuple a hxInj hse.1 hxDisj
    have hbdX : GStackBounded (n + 1 + k) (gPushTuple a xPeb alpha) :=
      gStackBounded_pushTuple a (fun i => by dsimp only [xPeb]; have := i.isLt; omega)
        (gStackBounded_mono (by omega) hse.2.1)
    have hyDisj : forall i : Fin k, Not (Membership.mem ((gPushTuple a xPeb alpha).map Prod.fst) (yPeb i)) :=
      fun i => not_mem_fst_of_gStackBounded hbdX (by dsimp only [yPeb]; omega)
    refine And.intro (gStackNodup_pushTuple b hyInj hndX hyDisj)
      (And.intro (gStackBounded_pushTuple b (fun i => by dsimp only [yPeb]; have := i.isLt; omega)
        (gStackBounded_mono (by omega) hbdX))
        (And.intro ((mem_gPushTuple_iff _ _ _ _ _).mpr
          (Or.inr ((mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr hse.2.2.1)))) (fun i => ?_)))
    unfold append2k
    by_cases h1i : i.val < n
    . simp only [h1i, dite_true]
      exact (mem_gPushTuple_iff _ _ _ _ _).mpr
        (Or.inr ((mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr (hse.2.2.2 (Fin.mk i.val h1i)))))
    . by_cases h2i : i.val < n + k
      . simp only [h1i, h2i, dite_false, dite_true]
        have hpe : Fin.mk (i.val + 1) (by have := i.isLt; omega) = xPeb (Fin.mk (i.val - n) (by omega)) :=
          Fin.ext (by dsimp only [xPeb]; omega)
        rw [hpe]
        exact (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr ((mem_gPushTuple_iff _ _ _ _ _).mpr
          (Or.inl (Exists.intro (Fin.mk (i.val - n) (by omega)) (And.intro rfl rfl)))))
      . simp only [h1i, h2i, dite_false]
        have hpe : Fin.mk (i.val + 1) (by have := i.isLt; omega) = yPeb (Fin.mk (i.val - (n + k)) (by omega)) :=
          Fin.ext (by dsimp only [yPeb]; omega)
        rw [hpe]
        exact (mem_gPushTuple_iff _ _ _ _ _).mpr
          (Or.inl (Exists.intro (Fin.mk (i.val - (n + k)) (by omega)) (And.intro rfl rfl)))
  refine GPosFormulaAut.mk P (by omega) B hWF hNJ ?_ ?_
  . intro g hg origin env alpha hse hrtc
    have hbndB2 : GStackBounded b2 alpha := gStackBounded_mono hleB hse.2.1
    have hStepFwd : forall a b : Fin k -> Fin g.numNodes, evalGFormula g phi (append2k env a b) ->
        GReach Bstep.toGNPWA g (GConfig.mk Bstep.entry a alpha) (GConfig.mk Bstep.exitT b alpha) :=
      fun a b hab => by
        have hxDisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xPeb i)) :=
          fun i => not_mem_fst_of_gStackBounded hse.2.1 (hxGe i)
        have hndX := gStackNodup_pushTuple a hxInj hse.1 hxDisj
        have hbdX1 : GStackBounded (n + 1 + k) (gPushTuple a xPeb alpha) :=
          gStackBounded_pushTuple a (fun i => by dsimp only [xPeb]; have := i.isLt; omega)
            (gStackBounded_mono (by omega) hse.2.1)
        have hbdX : GStackBounded b2 (gPushTuple a xPeb alpha) := gStackBounded_mono (by dsimp only [b2]; omega) hbdX1
        have horigX : Membership.mem (gPushTuple a xPeb alpha) (Prod.mk (Fin.mk 0 (by omega)) origin) :=
          (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr hse.2.2.1)
        have hyDisj : forall i : Fin k, Not (Membership.mem ((gPushTuple a xPeb alpha).map Prod.fst) (yPeb i)) :=
          fun i => not_mem_fst_of_gStackBounded hbdX1 (by dsimp only [yPeb]; omega)
        have hseXY := hStackXY origin env alpha hse a b
        have hbdXY : GStackBounded b2 (gPushTuple b yPeb (gPushTuple a xPeb alpha)) :=
          gStackBounded_mono (by dsimp only [b2]; omega) hseXY.2.1
        exact gBlockSeqTOnly_fwd g
          (gBlockSeqTOnly_fwd g
            (gBlockSeqTOnly_fwd g (gDropTuple_reach hxInj g a alpha hxDisj)
              (tkMoveAllHeadsToOrigin_reach tk hb2 hPb2 g hg origin a _ hndX hbdX horigX))
            (gBlockSeqTOnly_fwd g
              ((tkGuessTupleBlock_spec tk hb2 hPb2 g hg origin _ hndX hbdX horigX).1 b)
              (gBlockSeqTOnly_fwd g (gDropTuple_reach hyInj g b _ hyDisj)
                (tkMoveAllHeadsToOrigin_reach tk hb2 hPb2 g hg origin b _ hseXY.1 hbdXY hseXY.2.2.1))))
          (gBlockSeqTOnly_fwd g (L1.fwd g hg origin (append2k env a b) _ hseXY hab)
            (gBlockSeqTOnly_fwd g
              (tkMoveTupleToPebbles_reach tk hb2 hPb2 yPeb hyLt g hg origin (constTuple k origin) b _
                hseXY.1 hbdXY hseXY.2.2.1
                (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl)))))
              (gBlockSeqTOnly_fwd g (gRetrieveTuple_reach yPeb g b b _)
                (gRetrieveTuple_reach xPeb g b a alpha))))
    have hLoop : forall a b : Fin k -> Fin g.numNodes,
        RTC (fun x y => evalGFormula g phi (append2k env x y)) a b -> b = (fun i => env (v i)) ->
        GReach (gBlockNDetLoop Bstep Bdone).toGNPWA g
          (GConfig.mk (gBlockNDetLoop Bstep Bdone).entry a alpha)
          (GConfig.mk (gBlockNDetLoop Bstep Bdone).exitT (constTuple k origin) alpha) := by
      intro a b hr
      induction hr with
      | refl x =>
        intro hxv
        rw [hxv]
        exact (gBlockNDetLoop_fwd g (u2 := constTuple k origin) (a2 := alpha)).1
          (gBlockSeqTOnly_fwd g
            ((gCheckTupleEqPebbles_reach (numSyms := numSyms) vPeb g (fun i => env (v i))
              (fun i => env (v i)) alpha hse.1 (fun i => hse.2.2.2 (v i))).1 rfl)
            (tkMoveAllHeadsToOrigin_reach tk hb2 hPb2 g hg origin _ alpha hse.1 hbndB2 hse.2.2.1))
      | step hab _ ih =>
        intro hcv
        exact (gBlockNDetLoop_fwd g).2 (hStepFwd _ _ hab) (ih hcv)
    exact gBlockSeqTOnly_fwd g
      (tkMoveTupleToPebbles_reach tk hb2 hPb2 uPeb huLt g hg origin (constTuple k origin)
        (fun i => env (u i)) alpha hse.1 hbndB2 hse.2.2.1 (fun i => hse.2.2.2 (u i)))
      (hLoop _ _ hrtc rfl)
  . intro g hg origin env alpha alpha' u' hse hr
    have hbndB2 : GStackBounded b2 alpha := gStackBounded_mono hleB hse.2.1
    cases gBlockSeqTOnly_bwd hWFtoU.1 (gBlockNDetLoop_wf hWFstep hWFdone) hr with
    | intro u0 hu0 => cases hu0 with | intro a0 ha0 =>
      have hEqU := gDet_reach_exit_unique hWFtoU g ha0.1 (Or.inl rfl)
        (tkMoveTupleToPebbles_reach tk hb2 hPb2 uPeb huLt g hg origin (constTuple k origin)
          (fun i => env (u i)) alpha hse.1 hbndB2 hse.2.2.1 (fun i => hse.2.2.2 (u i))) (Or.inl rfl)
      rw [gConfig_heads_eq hEqU, gConfig_stack_eq hEqU] at ha0
      cases gBlockNDetLoop_bwd hWFstep hWFdone ha0.2 with | intro uEnd huEnd =>
        cases huEnd with | intro aEnd haEnd =>
          have hStepBwd : forall p q : Prod (Fin k -> Fin g.numNodes) (GPebStack g P),
              p.2 = alpha ->
              GReach Bstep.toGNPWA g (GConfig.mk Bstep.entry p.1 p.2) (GConfig.mk Bstep.exitT q.1 q.2) ->
              q.2 = alpha /\ evalGFormula g phi (append2k env p.1 q.1) := by
            intro p q hp hst
            rw [hp] at hst
            have hxDisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xPeb i)) :=
              fun i => not_mem_fst_of_gStackBounded hse.2.1 (hxGe i)
            have hndX := gStackNodup_pushTuple p.1 hxInj hse.1 hxDisj
            have hbdX1 : GStackBounded (n + 1 + k) (gPushTuple p.1 xPeb alpha) :=
              gStackBounded_pushTuple p.1 (fun i => by dsimp only [xPeb]; have := i.isLt; omega)
                (gStackBounded_mono (by omega) hse.2.1)
            have hbdX : GStackBounded b2 (gPushTuple p.1 xPeb alpha) :=
              gStackBounded_mono (by dsimp only [b2]; omega) hbdX1
            have horigX : Membership.mem (gPushTuple p.1 xPeb alpha) (Prod.mk (Fin.mk 0 (by omega)) origin) :=
              (mem_gPushTuple_iff _ _ _ _ _).mpr (Or.inr hse.2.2.1)
            have hyDisj : forall i : Fin k,
                Not (Membership.mem ((gPushTuple p.1 xPeb alpha).map Prod.fst) (yPeb i)) :=
              fun i => not_mem_fst_of_gStackBounded hbdX1 (by dsimp only [yPeb]; omega)
            cases gBlockSeqTOnly_bwd (gBlockSeqTOnly_wf hWFpre1 hWFpre2)
                (gBlockSeqTOnly_wf (GBlock.wf_mono (by omega : n + 1 <= n + 2 * k + 1) L1.wf) hWFpost)
                hst with | intro uMid huMid => cases huMid with | intro aMid haMid =>
              cases gBlockSeqTOnly_bwd hWFpre1 hWFpre2 haMid.1 with | intro u1 hu1 =>
                cases hu1 with | intro a1 ha1 =>
                  cases gBlockSeqTOnly_bwd (gDropTuple_detWF hxGe).1 hWFtoO.1 ha1.1 with
                  | intro uD1 huD1 => cases huD1 with | intro aD1 haD1 =>
                    have hEqD1 := gDet_reach_exit_unique (gDropTuple_detWF hxGe) g haD1.1 (Or.inl rfl)
                      (gDropTuple_reach hxInj g p.1 alpha hxDisj) (Or.inl rfl)
                    rw [gConfig_heads_eq hEqD1, gConfig_stack_eq hEqD1] at haD1
                    have hEqR1 := gDet_reach_exit_unique hWFtoO g haD1.2 (Or.inl rfl)
                      (tkMoveAllHeadsToOrigin_reach tk hb2 hPb2 g hg origin p.1 _ hndX hbdX horigX)
                      (Or.inl rfl)
                    rw [gConfig_heads_eq hEqR1, gConfig_stack_eq hEqR1] at ha1
                    cases gBlockSeqTOnly_bwd hWFguess
                        (gBlockSeqTOnly_wf (gDropTuple_detWF hyGe).1 hWFtoO.1) ha1.2 with
                    | intro uG huG => cases huG with | intro aG haG =>
                      have haGEq := (tkGuessTupleBlock_spec tk hb2 hPb2 g hg origin _ hndX hbdX horigX).2
                        uG aG haG.1
                      rw [haGEq] at haG
                      have hseXY := hStackXY origin env alpha hse p.1 uG
                      have hbdXY : GStackBounded b2 (gPushTuple uG yPeb (gPushTuple p.1 xPeb alpha)) :=
                        gStackBounded_mono (by dsimp only [b2]; omega) hseXY.2.1
                      cases gBlockSeqTOnly_bwd (gDropTuple_detWF hyGe).1 hWFtoO.1 haG.2 with
                      | intro uD2 huD2 => cases huD2 with | intro aD2 haD2 =>
                        have hEqD2 := gDet_reach_exit_unique (gDropTuple_detWF hyGe) g haD2.1 (Or.inl rfl)
                          (gDropTuple_reach hyInj g uG _ hyDisj) (Or.inl rfl)
                        rw [gConfig_heads_eq hEqD2, gConfig_stack_eq hEqD2] at haD2
                        have hEqR2 := gDet_reach_exit_unique hWFtoO g haD2.2 (Or.inl rfl)
                          (tkMoveAllHeadsToOrigin_reach tk hb2 hPb2 g hg origin uG _ hseXY.1 hbdXY hseXY.2.2.1)
                          (Or.inl rfl)
                        rw [gConfig_heads_eq hEqR2, gConfig_stack_eq hEqR2] at haMid
                        cases gBlockSeqTOnly_bwd
                            (GBlock.wf_mono (by omega : n + 1 <= n + 2 * k + 1) L1.wf) hWFpost haMid.2 with
                        | intro uP huP => cases huP with | intro aP haP =>
                          have hP1 := L1.bwd g hg origin (append2k env p.1 uG) _ aP uP hseXY haP.1
                          rw [hP1.1, hP1.2.1] at haP
                          cases gBlockSeqTOnly_bwd hWFtoY.1
                              (gBlockSeqTOnly_wf (gRetrieveTuple_detWF hyGe).1 (gRetrieveTuple_detWF hxGe).1)
                              haP.2 with
                          | intro uT huT => cases huT with | intro aT haT =>
                            have hEqT := gDet_reach_exit_unique hWFtoY g haT.1 (Or.inl rfl)
                              (tkMoveTupleToPebbles_reach tk hb2 hPb2 yPeb hyLt g hg origin
                                (constTuple k origin) uG _ hseXY.1 hbdXY hseXY.2.2.1
                                (fun i => (mem_gPushTuple_iff _ _ _ _ _).mpr
                                  (Or.inl (Exists.intro i (And.intro rfl rfl))))) (Or.inl rfl)
                            rw [gConfig_heads_eq hEqT, gConfig_stack_eq hEqT] at haT
                            cases gBlockSeqTOnly_bwd (gRetrieveTuple_detWF hyGe).1
                                (gRetrieveTuple_detWF hxGe).1 haT.2 with
                            | intro uRy huRy => cases huRy with | intro aRy haRy =>
                              have hEqRy := gDet_reach_exit_unique (gRetrieveTuple_detWF hyGe) g
                                haRy.1 (Or.inl rfl) (gRetrieveTuple_reach yPeb g uG uG _) (Or.inl rfl)
                              rw [gConfig_heads_eq hEqRy, gConfig_stack_eq hEqRy] at haRy
                              have hEqRx := gDet_reach_exit_unique (gRetrieveTuple_detWF hxGe) g
                                haRy.2 (Or.inl rfl) (gRetrieveTuple_reach xPeb g uG p.1 alpha) (Or.inl rfl)
                              have hq1 : q.1 = uG := gConfig_heads_eq hEqRx
                              have hq2 : q.2 = alpha := gConfig_stack_eq hEqRx
                              rw [hq1]
                              exact And.intro hq2 hP1.2.2
          have hLift : forall p q : Prod (Fin k -> Fin g.numNodes) (GPebStack g P),
              RTC (fun x y : Prod (Fin k -> Fin g.numNodes) (GPebStack g P) =>
                GReach Bstep.toGNPWA g (GConfig.mk Bstep.entry x.1 x.2) (GConfig.mk Bstep.exitT y.1 y.2)) p q ->
              p.2 = alpha ->
              q.2 = alpha /\ RTC (fun a b => evalGFormula g phi (append2k env a b)) p.1 q.1 := by
            intro p q hrtc
            induction hrtc with
            | refl _ => intro hp; exact And.intro hp (RTC.refl _)
            | step hst _ ih =>
              intro hp
              have hs := hStepBwd _ _ hp hst
              have hrest := ih hs.1
              exact And.intro hrest.1 (RTC.step hs.2 hrest.2)
          have hPath := hLift _ _ haEnd.1 rfl
          have haEndEq : aEnd = alpha := hPath.1
          rw [haEndEq] at haEnd
          cases gBlockSeqTOnly_bwd (gCheckTupleEqPebbles_detWF vPeb (n + 1)).1 hWFtoO.1 haEnd.2 with
          | intro uC huC => cases huC with | intro aC haC =>
            by_cases heqv : uEnd = (fun i => env (v i))
            . have hEqC := gDet_reach_exit_unique (gCheckTupleEqPebbles_detWF vPeb (n + 1)) g
                haC.1 (Or.inl rfl)
                ((gCheckTupleEqPebbles_reach (numSyms := numSyms) vPeb g uEnd (fun i => env (v i)) alpha
                  hse.1 (fun i => hse.2.2.2 (v i))).1 heqv) (Or.inl rfl)
              rw [gConfig_heads_eq hEqC, gConfig_stack_eq hEqC] at haC
              have hEqR := gDet_reach_exit_unique hWFtoO g haC.2 (Or.inl rfl)
                (tkMoveAllHeadsToOrigin_reach tk hb2 hPb2 g hg origin uEnd alpha hse.1 hbndB2 hse.2.2.1)
                (Or.inl rfl)
              rw [heqv] at hPath
              exact And.intro (gConfig_heads_eq hEqR) (And.intro (gConfig_stack_eq hEqR) hPath.2)
            . have hEqC := gDet_reach_exit_unique (gCheckTupleEqPebbles_detWF vPeb (n + 1)) g
                haC.1 (Or.inl rfl)
                ((gCheckTupleEqPebbles_reach (numSyms := numSyms) vPeb g uEnd (fun i => env (v i)) alpha
                  hse.1 (fun i => hse.2.2.2 (v i))).2 heqv) (Or.inr rfl)
              exact False.elim ((gCheckTupleEqPebbles_detWF vPeb (n + 1)).1.1 (congrArg GConfig.state hEqC))

/-- Inductive compilation of every `GIsNNFPosTC` formula into a `GPosFormulaAut` over any
`GraphOrderToolkit F k nj` (`k >= 1`). -/
def compileGNNFPosTC {numSyms k : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hk : 1 <= k) :
    forall {n : Nat} (phi : GFormula numSyms k n), GIsNNFPosTC phi -> GPosFormulaAut tk phi
  | _, .ff, _ => gDetToPosAut (compileGFODTC tk hk .ff trivial)
  | _, .tt, _ => gDetToPosAut (compileGFODTC tk hk .tt trivial)
  | _, .lab s x, _ => gDetToPosAut (compileGFODTC tk hk (.lab s x) trivial)
  | _, .edg s x y, _ => gDetToPosAut (compileGFODTC tk hk (.edg s x y) trivial)
  | _, .eq x y, _ => gDetToPosAut (compileGFODTC tk hk (.eq x y) trivial)
  | _, .neg psi, hat => gDetToPosAut (compileGFODTC tk hk (.neg psi) (gIsDTCOn_of_gIsAtom psi hat))
  | _, .conj phi psi, hnnf =>
    let P1 := compileGNNFPosTC tk hk phi hnnf.1
    let P2 := compileGNNFPosTC tk hk psi hnnf.2
    let P := Nat.max P1.numPebbles P2.numPebbles
    let L1 := liftGPosAut P1 P (Nat.le_max_left _ _)
    let L2 := liftGPosAut P2 P (Nat.le_max_right _ _)
    GPosFormulaAut.mk P L1.hle (gBlockSeqTOnly L1.blk L2.blk) (gBlockSeqTOnly_wf L1.wf L2.wf)
      (fun hnj => gBlockSeqTOnly_noJumps (L1.noJumps hnj) (L2.noJumps hnj))
      (fun g hg origin env alpha hse hp =>
        gBlockSeqTOnly_fwd g (L1.fwd g hg origin env alpha hse hp.1) (L2.fwd g hg origin env alpha hse hp.2))
      (fun g hg origin env alpha alpha' u' hse hr => by
        cases gBlockSeqTOnly_bwd L1.wf L2.wf hr with | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
          have h1 := L1.bwd g hg origin env alpha a1 u1 hse ha1.1
          rw [h1.1, h1.2.1] at ha1
          have h2 := L2.bwd g hg origin env alpha alpha' u' hse ha1.2
          exact And.intro h2.1 (And.intro h2.2.1 (And.intro h1.2.2 h2.2.2)))
  | _, .disj phi psi, hnnf =>
    let P1 := compileGNNFPosTC tk hk phi hnnf.1
    let P2 := compileGNNFPosTC tk hk psi hnnf.2
    let P := Nat.max P1.numPebbles P2.numPebbles
    let L1 := liftGPosAut P1 P (Nat.le_max_left _ _)
    let L2 := liftGPosAut P2 P (Nat.le_max_right _ _)
    GPosFormulaAut.mk P L1.hle (gBlockNDetOr L1.blk L2.blk) (gBlockNDetOr_wf L1.wf L2.wf)
      (fun hnj => gBlockNDetOr_noJumps (L1.noJumps hnj) (L2.noJumps hnj))
      (fun g hg origin env alpha hse hp => by
        cases hp with
        | inl h1 => exact (gBlockNDetOr_fwd g).1 (L1.fwd g hg origin env alpha hse h1)
        | inr h2 => exact (gBlockNDetOr_fwd g).2 (L2.fwd g hg origin env alpha hse h2))
      (fun g hg origin env alpha alpha' u' hse hr => by
        cases gBlockNDetOr_bwd L1.wf L2.wf hr with
        | inl h1 =>
          have hb := L1.bwd g hg origin env alpha alpha' u' hse h1
          exact And.intro hb.1 (And.intro hb.2.1 (Or.inl hb.2.2))
        | inr h2 =>
          have hb := L2.bwd g hg origin env alpha alpha' u' hse h2
          exact And.intro hb.1 (And.intro hb.2.1 (Or.inr hb.2.2)))
  | _, .ex phi, hnnf => compileGExPos tk hk (compileGNNFPosTC tk hk phi hnnf)
  | _, .all phi, hnnf => compileGAllPos tk hk (compileGNNFPosTC tk hk phi hnnf)
  | _, .tc phi u v, hnnf => compileGTCPos tk (compileGNNFPosTC tk hk phi hnnf) u v

/-- Parametric positive nondeterministic compilation theorem: over any `GraphOrderToolkit F k nj`
(`k >= 1`), every `InGFOposTCOn F k` language is recognized by a start-independent `GNPWA`
preserving `NoJumps` whenever `nj = true`. -/
theorem tk_foPosTC_subseteq_npwkA {numSyms k : Nat} {F : GraphFamily numSyms} {nj : Bool}
    (tk : GraphOrderToolkit F k nj) (hk : 1 <= k) {L : LabeledGraph numSyms -> Prop}
    (hL : InGFOposTCOn F k L) :
    Exists fun M : GNPWA numSyms k =>
      (nj = true -> M.NoJumps) /\ StartIndependentOn M F /\
        forall g, F g -> (GAcceptsAll M g <-> L g) := by
  cases hL with | intro phi hphi =>
    let psi := toGNNFPosTC true phi
    let PA := compileGNNFPosTC tk hk psi (toGNNFPosTC_isNNF true phi)
    let h0 : Fin k := Fin.mk 0 hk
    let origPeb : Fin PA.numPebbles := Fin.mk 0 PA.hle
    let Bdrop : GBlock numSyms k PA.numPebbles := gBlockOp (.drop h0 origPeb)
    let Bret : GBlock numSyms k PA.numPebbles := gBlockOp (.retrieve origPeb)
    let Bsent := gBlockSeqTOnly Bdrop (gBlockSeqTOnly PA.blk Bret)
    have hWFdrop : Bdrop.DetWF 0 := gBlockOp_detWF (.drop h0 origPeb) 0 (Nat.zero_le _)
    have hWFret : Bret.DetWF 0 := gBlockOp_detWF (.retrieve origPeb) 0 (Nat.zero_le _)
    have hWFtail : (gBlockSeqTOnly PA.blk Bret).WF 0 :=
      gBlockSeqTOnly_wf (GBlock.wf_mono (Nat.zero_le 1) PA.wf) hWFret.1
    have hWFsent : Bsent.WF 0 := gBlockSeqTOnly_wf hWFdrop.1 hWFtail
    have hNJ : nj = true -> Bsent.NoJumps := fun hnj =>
      gBlockSeqTOnly_noJumps (gBlockOp_noJumps (o := .drop h0 origPeb) trivial)
        (gBlockSeqTOnly_noJumps (PA.noJumps hnj) (gBlockOp_noJumps (o := .retrieve origPeb) trivial))
    have hAccFrom : forall g (hg : F g) (origin : Fin g.numNodes),
        GAcceptsFrom Bsent.toGNPWA g origin <-> GFormulaLang phi g := by
      intro g hg origin
      have hse0 : GStackEnv PA.hle origin (emptyEnv : Fin 0 -> Fin g.numNodes)
          [Prod.mk origPeb origin] :=
        And.intro (by unfold GStackNodup; simp)
          (And.intro (fun p w hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
            rw [hm.1]; exact Nat.zero_lt_one)
            (And.intro (List.Mem.head _) (fun i => Fin.elim0 i)))
      have heqNNF : evalGFormula g psi emptyEnv <-> GFormulaLang phi g := by
        have h1 := evalGFormula_toGNNFPosTC g true phi hphi.1 emptyEnv
        simp only [ite_true] at h1
        exact h1
      constructor
      . intro hacc
        cases hacc with | intro c hc =>
        cases c with | mk cs ch cst =>
          have hst : cs = Bsent.exitT := of_decide_eq_true hc.2.2.2
          subst hst
          cases gBlockSeqTOnly_bwd hWFdrop.1 hWFtail hc.1 with | intro u1 hu1 =>
            cases hu1 with | intro a1 ha1 =>
              have hdrop := gBlockOp_reach_drop h0 origPeb g (constTuple k origin) []
                (fun hm => by cases hm)
              have hEqD := gDet_reach_exit_unique hWFdrop g ha1.1 (Or.inl rfl) hdrop (Or.inl rfl)
              rw [gConfig_heads_eq hEqD, gConfig_stack_eq hEqD] at ha1
              cases gBlockSeqTOnly_bwd (GBlock.wf_mono (Nat.zero_le 1) PA.wf) hWFret.1 ha1.2 with
              | intro u2 hu2 => cases hu2 with | intro a2 ha2 =>
                have hb := PA.bwd g hg origin emptyEnv [Prod.mk origPeb origin] a2 u2 hse0 ha2.1
                exact heqNNF.mp hb.2.2
      . intro hp
        have hpsi : evalGFormula g psi emptyEnv := heqNNF.mpr hp
        have hdrop := gBlockOp_reach_drop h0 origPeb g (constTuple k origin) []
          (fun hm => by cases hm)
        have hret := gBlockOp_reach_retrieve origPeb g (constTuple k origin) origin []
        exact Exists.intro (GConfig.mk Bsent.exitT (constTuple k origin) [])
          (And.intro (gBlockSeqTOnly_fwd g hdrop
              (gBlockSeqTOnly_fwd g (PA.fwd g hg origin emptyEnv _ hse0 hpsi) hret))
            (And.intro (GBlock.isHalting_of_noOutgoing g hWFsent.2.1)
              (And.intro rfl (decide_eq_true rfl))))
    refine Exists.intro Bsent.toGNPWA (And.intro hNJ (And.intro ?_ ?_))
    . intro g hg u1 u2 hu1
      exact (hAccFrom g hg u2).mpr ((hAccFrom g hg u1).mp hu1)
    . intro g hg
      constructor
      . intro hall
        exact (hphi.2 g hg).mp ((hAccFrom g hg (Fin.mk 0 g.numNodes_pos)).mp
          (hall (Fin.mk 0 g.numNodes_pos)))
      . intro hl u
        exact (hAccFrom g hg u).mpr ((hphi.2 g hg).mpr hl)

end PNP.EngelfrietH07GraphLogicToPebbleCore
