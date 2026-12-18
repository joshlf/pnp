/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PlyukhinAgha22DRLModelCore

/-!
# DRL Lifecycle Preservation Core (Plyukhin and Agha 2022)

Defines the full inductive invariant `FullCfgInv` extending `CfgInv` and proves single-step
preservation across initial configurations, external rules (`inMsg`, `outMsg`, `releaseOut`,
`infoOut`), `idle`, `compaction`, `snapshot`, `spawn`, `send`, `sendInfo`, and `sendRelease`,
along with generic internal cons/erase preservation helpers.

## Main Contents

1. **Extended Structural Invariant (`Section 1`):**
   - List/multiset counting helpers and `FullCfgInv` augmenting `CfgInv` with fresh-refob zero
     counters, unique release/info/created-using lifecycle invariants, pending `app` invariants,
     and deactivated-unreleased `release` invariants.
2. **Outbound and Creation Rule Preservation (`Section 2`):**
   - `init_fullCfgInv`, `idle`, `compaction`, `snapshot`, `ext_erase`, `releaseOut`, `infoOut`,
     `outMsg`, `inMsg`, `spawn`, `internal_cons_preserves_fullCfgInv`, `send`, `sendInfo`,
     `sendRelease`, and `internal_erase_preserves_fullCfgInv`.
-/

set_option autoImplicit false

namespace PNP.PlyukhinAgha22

open PNP.GayMP24CAMPBroadcastCore
open PNP.Waldburger23SharedMemoryCore

/-! ## Section 1: List Helpers and Extended Structural Invariant -/

section ExtendedInvariant

/-- Consing `a != b` onto `l` preserves `List.count b`. -/
theorem count_cons_ne {alpha : Type} [DecidableEq alpha] {a b : alpha} (l : List alpha)
    (hne : Not (a = b)) : (a :: l).count b = l.count b := by
  rw [List.count_cons]
  have hbeq : (a == b) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Membership implies positive `List.count`. -/
theorem mem_imp_count_pos {alpha : Type} [DecidableEq alpha] {x : alpha} {l : List alpha}
    (hx : LMem x l) : 0 < l.count x :=
  List.count_pos_iff.2 hx

/-- If `l.count x = 1`, then `x` does not occur in `l.erase x`. -/
theorem not_mem_erase_of_count_eq_one {alpha : Type} [DecidableEq alpha] {x : alpha}
    {l : List alpha} (hcnt : l.count x = 1) : Not (LMem x (l.erase x)) := by
  intro hmem
  have hpos : 0 < (l.erase x).count x := mem_imp_count_pos hmem
  rw [List.count_erase_self] at hpos
  omega

/-- Erasing `y != x` preserves `List.count x`. -/
theorem count_erase_of_ne {alpha : Type} [DecidableEq alpha] {x y : alpha} (l : List alpha)
    (hne : Not (x = y)) : (l.erase y).count x = l.count x := by
  have hbeq : Not ((y == x) = true) := fun h => hne (beq_iff_eq.1 h).symm
  rw [List.count_erase]
  simp [hbeq]

/-- Erasing `y != x` preserves membership in a list. -/
theorem mem_erase_of_ne {alpha : Type} [DecidableEq alpha] {x y : alpha} {l : List alpha}
    (hmem : LMem x l) (hne : Not (x = y)) : LMem x (l.erase y) := by
  have hpos : 0 < (l.erase y).count x := by rw [count_erase_of_ne l hne]; exact mem_imp_count_pos hmem
  exact List.count_pos_iff.1 hpos

/-- Membership in `(xs.zip ys)` from an element in `ys` when lengths match. -/
theorem mem_zip_snd_of_eq_len {alpha beta : Type} {xs : List alpha} {ys : List beta}
    (hlen : xs.length = ys.length) {b : beta} (hb : LMem b ys) :
    Exists fun a => LMem (a, b) (xs.zip ys) := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => cases hb | cons _ _ => cases hlen
  | cons a as ih =>
    cases ys with
    | nil => cases hlen
    | cons b0 bs =>
      simp only [List.zip_cons_cons, List.mem_cons]
      cases hb with
      | head => exact Exists.intro a (Or.inl rfl)
      | tail _ hb' =>
        cases ih (Nat.succ.inj hlen) hb' with
        | intro a' ha' => exact Exists.intro a' (Or.inr ha')

/-- Uniqueness of first coordinate in `xs.zip ys` when `ys.Nodup`. -/
theorem zip_fst_unique_of_nodup_snd {alpha beta : Type} {xs : List alpha} {ys : List beta}
    (hn : ys.Nodup) {a1 a2 : alpha} {b : beta}
    (h1 : LMem (a1, b) (xs.zip ys)) (h2 : LMem (a2, b) (xs.zip ys)) : a1 = a2 := by
  induction xs generalizing ys with
  | nil => cases h1
  | cons x xs' ih =>
    cases ys with
    | nil => cases h1
    | cons y ys' =>
      rw [List.nodup_cons] at hn
      simp only [List.zip_cons_cons, List.mem_cons] at h1 h2
      cases h1 with
      | inl h10 =>
        have ha1 : a1 = x := (Prod.mk.inj h10).1
        have hb1 : b = y := (Prod.mk.inj h10).2
        subst ha1 hb1
        cases h2 with
        | inl h20 => exact (Prod.mk.inj h20).1.symm
        | inr h21 => exact absurd (List.of_mem_zip h21).2 hn.1
      | inr h11 =>
        cases h2 with
        | inl h20 =>
          have hb2 : b = y := (Prod.mk.inj h20).2
          subst hb2
          exact absurd (List.of_mem_zip h11).2 hn.1
        | inr h21 => exact ih hn.2 h11 h21

/-- Facts other than `Fact.sent x _` are unchanged by `incSent x`. -/
theorem mem_incSent_non_sent {x : Refob} {Phi : KnowledgeSet} (hf : FunctionalSent Phi)
    {f : Fact} (hns : forall n, Not (f = Fact.sent x n)) :
    LMem f (incSent x Phi) <-> LMem f Phi := by
  rw [mem_incSent_iff hf]
  exact Iff.intro (fun h => h.2 hns)
    (fun h => And.intro (fun n heq => absurd heq (hns n)) (fun _ => h))

/-- Facts other than `Fact.received x _` are unchanged by `incRecv x`. -/
theorem mem_incRecv_non_recv {x : Refob} {Phi : KnowledgeSet} (hf : FunctionalRecv Phi)
    {f : Fact} (hns : forall n, Not (f = Fact.received x n)) :
    LMem f (incRecv x Phi) <-> LMem f Phi := by
  rw [mem_incRecv_iff hf]
  exact Iff.intro (fun h => h.2 hns)
    (fun h => And.intro (fun n heq => absurd heq (hns n)) (fun _ => h))

/-- `Derives _ (Fact.sent w n)` depends only on `LMem (Fact.sent w _)` membership. -/
theorem derives_sent_eq_of_mem_iff {Phi Psi : KnowledgeSet} {w : Refob}
    (hmem : forall m, LMem (Fact.sent w m) Phi <-> LMem (Fact.sent w m) Psi) (n : Nat) :
    Derives Phi (Fact.sent w n) <-> Derives Psi (Fact.sent w n) := by
  have hnone : hasAnySentB Phi w = false <-> hasAnySentB Psi w = false := by
    rw [hasAnySentB_eq_false_iff, hasAnySentB_eq_false_iff]
    constructor
    . intro h m hm; exact h m ((hmem m).2 hm)
    . intro h m hm; exact h m ((hmem m).1 hm)
  constructor
  . intro h
    cases h with
    | inl hm => exact Or.inl ((hmem n).1 hm)
    | inr hz => exact Or.inr (And.intro hz.1 (hnone.1 hz.2))
  . intro h
    cases h with
    | inl hm => exact Or.inl ((hmem n).2 hm)
    | inr hz => exact Or.inr (And.intro hz.1 (hnone.2 hz.2))

/-- `Derives _ (Fact.received w n)` depends only on `LMem (Fact.received w _)` membership. -/
theorem derives_recv_eq_of_mem_iff {Phi Psi : KnowledgeSet} {w : Refob}
    (hmem : forall m, LMem (Fact.received w m) Phi <-> LMem (Fact.received w m) Psi) (n : Nat) :
    Derives Phi (Fact.received w n) <-> Derives Psi (Fact.received w n) := by
  have hnone : hasAnyRecvB Phi w = false <-> hasAnyRecvB Psi w = false := by
    rw [hasAnyRecvB_eq_false_iff, hasAnyRecvB_eq_false_iff]
    constructor
    . intro h m hm; exact h m ((hmem m).2 hm)
    . intro h m hm; exact h m ((hmem m).1 hm)
  constructor
  . intro h
    cases h with
    | inl hm => exact Or.inl ((hmem n).1 hm)
    | inr hz => exact Or.inr (And.intro hz.1 (hnone.1 hz.2))
  . intro h
    cases h with
    | inl hm => exact Or.inl ((hmem n).2 hm)
    | inr hz => exact Or.inr (And.intro hz.1 (hnone.2 hz.2))

/-- Prepending `Fact.createdUsing` facts preserves `Derives _ (Fact.sent _ _)`. -/
theorem derives_sent_append_createdUsing {psi : List Fact}
    (hcu : forall f, LMem f psi -> Exists fun y => Exists fun z => f = Fact.createdUsing y z)
    {Phi : KnowledgeSet} {w : Refob} (n : Nat) :
    Derives (psi ++ Phi) (Fact.sent w n) <-> Derives Phi (Fact.sent w n) :=
  derives_sent_eq_of_mem_iff (fun m => by
    simp only [LMem, List.mem_append]
    exact Iff.intro (fun h => Or.elim h (fun hl => by
      cases hcu _ hl with | intro _ h1 => cases h1 with | intro _ h2 => cases h2) (fun hr => hr)) Or.inr) n

/-- Prepending `Fact.createdUsing` facts preserves `Derives _ (Fact.received _ _)`. -/
theorem derives_recv_append_createdUsing {psi : List Fact}
    (hcu : forall f, LMem f psi -> Exists fun y => Exists fun z => f = Fact.createdUsing y z)
    {Phi : KnowledgeSet} {w : Refob} (n : Nat) :
    Derives (psi ++ Phi) (Fact.received w n) <-> Derives Phi (Fact.received w n) :=
  derives_recv_eq_of_mem_iff (fun m => by
    simp only [LMem, List.mem_append]
    exact Iff.intro (fun h => Or.elim h (fun hl => by
      cases hcu _ hl with | intro _ h1 => cases h1 with | intro _ h2 => cases h2) (fun hr => hr)) Or.inr) n

/-- Prepending `Fact.active` facts preserves `Derives _ (Fact.sent _ _)`. -/
theorem derives_sent_append_active {refs : List Refob} {Phi : KnowledgeSet} {w : Refob} (n : Nat) :
    Derives (refs.map Fact.active ++ Phi) (Fact.sent w n) <-> Derives Phi (Fact.sent w n) :=
  derives_sent_eq_of_mem_iff (fun m => by
    simp only [LMem, List.mem_append, List.mem_map]
    exact Iff.intro (fun h => Or.elim h (fun hl => by cases hl with | intro _ h1 => cases h1.2)
      (fun hr => hr)) Or.inr) n

/-- Prepending `Fact.active` facts preserves `Derives _ (Fact.received _ _)`. -/
theorem derives_recv_append_active {refs : List Refob} {Phi : KnowledgeSet} {w : Refob} (n : Nat) :
    Derives (refs.map Fact.active ++ Phi) (Fact.received w n) <-> Derives Phi (Fact.received w n) :=
  derives_recv_eq_of_mem_iff (fun m => by
    simp only [LMem, List.mem_append, List.mem_map]
    exact Iff.intro (fun h => Or.elim h (fun hl => by cases hl with | intro _ h1 => cases h1.2)
      (fun hr => hr)) Or.inr) n

/-- Derived `Sent` count for a refob with zero stored `Sent` facts equals `0`. -/
theorem derives_sent_zero_of_no_mem {Phi : KnowledgeSet} {w : Refob}
    (hno : forall m, Not (LMem (Fact.sent w m) Phi)) (n : Nat) :
    Derives Phi (Fact.sent w n) <-> n = 0 := by
  have hnone : hasAnySentB Phi w = false := (hasAnySentB_eq_false_iff Phi w).2 hno
  constructor
  . intro h; cases h with | inl hm => exact absurd hm (hno n) | inr hz => exact hz.1
  . intro hn; rw [hn]; exact Or.inr (And.intro rfl hnone)

/-- Derived `Received` count for a refob with zero stored `Received` facts equals `0`. -/
theorem derives_recv_zero_of_no_mem {Phi : KnowledgeSet} {w : Refob}
    (hno : forall m, Not (LMem (Fact.received w m) Phi)) (n : Nat) :
    Derives Phi (Fact.received w n) <-> n = 0 := by
  have hnone : hasAnyRecvB Phi w = false := (hasAnyRecvB_eq_false_iff Phi w).2 hno
  constructor
  . intro h; cases h with | inl hm => exact absurd hm (hno n) | inr hz => exact hz.1
  . intro hn; rw [hn]; exact Or.inr (And.intro rfl hnone)

/-- Uncreated refobs have `countAlong z (cfg.msgs B) = 0` under `CfgInv`. -/
theorem countAlong_fresh_eq_zero {cfg : Config} (hinv : CfgInv cfg) {z : Refob}
    (hnz : Not (LMem z cfg.createdRefs)) (B : ActorId) : countAlong z (cfg.msgs B) = 0 := by
  cases hc : countAlong z (cfg.msgs B) with
  | zero => rfl
  | succ k =>
    exfalso
    have hpos : 0 < countAlong z (cfg.msgs B) := by rw [hc]; exact Nat.succ_pos k
    unfold countAlong at hpos
    cases hm : (cfg.msgs B).filter (isAppOrInfoAlongB z) with
    | nil => rw [hm] at hpos; cases hpos
    | cons m _ =>
      have hmem : LMem m ((cfg.msgs B).filter (isAppOrInfoAlongB z)) := by
        rw [hm]; exact List.Mem.head _
      rw [LMem, List.mem_filter] at hmem
      cases m with
      | app s rs =>
        cases s with
        | none => simp [isAppOrInfoAlongB] at hmem
        | some w =>
          have hwz : w = z := beq_iff_eq.1 hmem.2
          subst hwz; exact hnz (hinv.msgs_app B (some w) rs hmem.1).2.1.1
      | info y w =>
        have hyz : y = z := beq_iff_eq.1 hmem.2
        subst hyz; exact hnz (hinv.msgs_info B y w hmem.1).2.1
      | release _ _ => simp [isAppOrInfoAlongB] at hmem

/-- Full inductive configuration invariant extending `CfgInv` with zero fresh counts,
    unique release/info/createdUsing tracking, pending `app`, and unreleased `release` messages. -/
structure FullCfgInv (cfg : Config) : Prop where
  -- Base structural invariant from the DRL core model.
  cfgInv : CfgInv cfg
  -- Uncreated refobs have zero cumulative send and receive counters.
  fresh_counts : forall x, Not (LMem x cfg.createdRefs) ->
    cfg.sentCnt x = 0 /\ cfg.recvCnt x = 0
  -- Each refob has at most one release message in transit across all mailboxes.
  unique_release : forall B x m, LMem (Msg.release x m) (cfg.msgs B) ->
    (cfg.msgs B).count (Msg.release x m) = 1 /\
    (forall B' m', LMem (Msg.release x m') (cfg.msgs B') -> B' = B /\ m' = m)
  -- Active `CreatedUsing(y, z)` precedes `Created(z)`, `info(_, z)`, and compaction of `z`.
  createdUsing_lifecycle : forall A st y z, cfg.actors A = some st ->
    LMem (Fact.createdUsing y z) st.ks ->
    (forall st', cfg.actors z.target = some st' -> Not (LMem (Fact.created z) st'.ks)) /\
    (forall C y', Not (LMem (Msg.info y' z) (cfg.msgs C))) /\
    (forall st', cfg.actors z.target = some st' -> LMem z cfg.releasedRefs ->
      LMem (Fact.released z) st'.ks) /\
    (forall A' st' y', cfg.actors A' = some st' -> LMem (Fact.createdUsing y' z) st'.ks ->
      A' = A /\ y' = y)
  -- In-transit `info(y, z)` is unique and precedes `Created(z)` and compaction of `z`.
  info_lifecycle : forall C y z, LMem (Msg.info y z) (cfg.msgs C) ->
    (cfg.msgs C).count (Msg.info y z) = 1 /\
    (forall st', cfg.actors z.target = some st' -> Not (LMem (Fact.created z) st'.ks)) /\
    (forall st', cfg.actors z.target = some st' -> LMem z cfg.releasedRefs ->
      LMem (Fact.released z) st'.ks) /\
    (forall C' y', LMem (Msg.info y' z) (cfg.msgs C') -> C' = C /\ y' = y)
  -- Pending internal refobs not yet marked `Active` sit in an undelivered `app` message.
  pending_has_app : forall x stA, LMem x cfg.createdRefs -> Not (LMem x cfg.deactivatedRefs) ->
    cfg.actors x.owner = some stA -> Not (LMem (Fact.active x) stA.ks) ->
    Exists fun src => Exists fun refs =>
      LMem (Msg.app src refs) (cfg.msgs x.owner) /\ LMem x refs
  -- Deactivated internal-target refobs not yet released have an undelivered `release` message.
  deact_unrel_has_release : forall x, LMem x cfg.deactivatedRefs ->
    Not (LMem x cfg.releasedRefs) -> (cfg.actors x.target).isSome = true ->
    Exists fun n => LMem (Msg.release x n) (cfg.msgs x.target)

/-- Every valid initial configuration satisfies `FullCfgInv`. -/
theorem init_fullCfgInv {cfg : Config} (hinit : IsInitConfig cfg) : FullCfgInv cfg := by
  have hinv : CfgInv cfg := init_cfgInv hinit
  cases hinit with | intro root hinit1 =>
  cases hinit1 with | intro ext hinit2 =>
  cases hinit2 with | intro xTok hinit3 =>
  cases hinit3 with | intro yTok hinit4 =>
  cases hinit4 with | intro hne hinit5 =>
  cases hinit5 with | intro htok heq =>
  subst heq
  refine
    { cfgInv := hinv
      fresh_counts := fun _ _ => And.intro rfl rfl
      unique_release := fun _ _ _ hm => by cases hm
      createdUsing_lifecycle := fun A st y z hA hyz => by
        by_cases har : A = root
        . subst har
          simp only [initConfig, fnUpdate_same, Option.some.injEq] at hA
          subst hA; simp [LMem] at hyz
        . simp only [initConfig] at hA; rw [fnUpdate_ne _ har] at hA; cases hA
      info_lifecycle := fun _ _ _ hm => by cases hm
      pending_has_app := fun x stA hx _ hA hna => by
        by_cases har : x.owner = root
        . simp only [initConfig, har, fnUpdate_same, Option.some.injEq] at hA
          subst hA
          simp only [initConfig, List.mem_cons, List.not_mem_nil, or_false] at hx
          cases hx with
          | inl hx0 => exfalso; apply hna; rw [hx0]; exact List.Mem.head _
          | inr hy0 => exfalso; apply hna; rw [hy0]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        . simp only [initConfig] at hA; rw [fnUpdate_ne _ har] at hA; cases hA
      deact_unrel_has_release := fun _ hx => by cases hx }

end ExtendedInvariant

/-! ## Section 2: Full `14`-Rule Preservation and Monotonicity -/

section FullPreservation

/-- `Idle` transition preserves `FullCfgInv`. -/
theorem idle_preserves_fullCfgInv {cfg : Config} {actor : ActorId} {Phi : KnowledgeSet}
    (hfull : FullCfgInv cfg)
    (hact : cfg.actors actor = some (ActorState.mk ActorMode.busy Phi)) :
    FullCfgInv (idleCfg cfg actor Phi) := by
  have hinv := idle_preserves_cfgInv hfull.cfgInv hact
  have hsome : (cfg.actors actor).isSome = true := by rw [hact]; rfl
  have hdom : forall A, ((idleCfg cfg actor Phi).actors A).isSome = true <->
      (cfg.actors A).isSome = true :=
    fun A => isSome_fnUpdate_of_isSome cfg.actors hsome (ActorState.mk ActorMode.idle Phi) A
  have actor_ks : forall A st, (idleCfg cfg actor Phi).actors A = some st ->
      Exists fun st0 => cfg.actors A = some st0 /\ st0.ks = st.ks := by
    intro A st hA
    by_cases har : A = actor
    . subst har; dsimp only [idleCfg] at hA; rw [fnUpdate_same] at hA
      exact Exists.intro _ (And.intro hact (by rw [<- Option.some.inj hA]))
    . dsimp only [idleCfg] at hA; rw [fnUpdate_ne _ har] at hA
      exact Exists.intro st (And.intro hA rfl)
  refine
    { cfgInv := hinv
      fresh_counts := hfull.fresh_counts
      unique_release := hfull.unique_release
      createdUsing_lifecycle := fun A st y z hA hyz => by
        cases actor_ks A st hA with | intro st0 hst0 =>
        have hlife := hfull.createdUsing_lifecycle A st0 y z hst0.1 (by rw [hst0.2]; exact hyz)
        refine And.intro ?_ (And.intro hlife.2.1 (And.intro ?_ ?_))
        . intro st' hst' hcre
          cases actor_ks z.target st' hst' with | intro st0' hst0' =>
          exact hlife.1 st0' hst0'.1 (by rw [hst0'.2]; exact hcre)
        . intro st' hst' hrel
          cases actor_ks z.target st' hst' with | intro st0' hst0' =>
          rw [<- hst0'.2]; exact hlife.2.2.1 st0' hst0'.1 hrel
        . intro A' st' y' hA' hyz'
          cases actor_ks A' st' hA' with | intro st0' hst0' =>
          exact hlife.2.2.2 A' st0' y' hst0'.1 (by rw [hst0'.2]; exact hyz')
      info_lifecycle := fun C y z hm => by
        have hlife := hfull.info_lifecycle C y z hm
        refine And.intro hlife.1 (And.intro ?_ (And.intro ?_ hlife.2.2.2))
        . intro st' hst' hcre
          cases actor_ks z.target st' hst' with | intro st0' hst0' =>
          exact hlife.2.1 st0' hst0'.1 (by rw [hst0'.2]; exact hcre)
        . intro st' hst' hrel
          cases actor_ks z.target st' hst' with | intro st0' hst0' =>
          rw [<- hst0'.2]; exact hlife.2.2.1 st0' hst0'.1 hrel
      pending_has_app := fun x stA hx hnd hA hna => by
        cases actor_ks x.owner stA hA with | intro st0 hst0 =>
        exact hfull.pending_has_app x st0 hx hnd hst0.1 (by rw [hst0.2]; exact hna)
      deact_unrel_has_release := fun x hd hr ht =>
        hfull.deact_unrel_has_release x hd hr ((hdom x.target).1 ht) }

/-- `Compaction` transition preserves `FullCfgInv`. -/
theorem compaction_preserves_fullCfgInv {cfg : Config} {x : Refob} {target : ActorId}
    {Phi : KnowledgeSet} (hfull : FullCfgInv cfg)
    (hact : cfg.actors target = some (ActorState.mk ActorMode.idle Phi))
    (hcre : LMem (Fact.created x) Phi) (hrel : LMem (Fact.released x) Phi) :
    FullCfgInv (compactionCfg cfg x target Phi) := by
  have hinv := compaction_preserves_cfgInv hfull.cfgInv hact hrel
  have hsome : (cfg.actors target).isSome = true := by rw [hact]; rfl
  have hxt : x.target = target := (hfull.cfgInv.facts_created target _ x hact hcre).2
  have hdom : forall A, ((compactionCfg cfg x target Phi).actors A).isSome = true <->
      (cfg.actors A).isSome = true :=
    fun A => isSome_fnUpdate_of_isSome cfg.actors hsome
      (ActorState.mk ActorMode.idle (stripCompacted x Phi)) A
  have actor_sub : forall A st, (compactionCfg cfg x target Phi).actors A = some st ->
      Exists fun st0 => cfg.actors A = some st0 /\
        (forall f, LMem f st.ks -> LMem f st0.ks) /\
        (forall w, LMem (Fact.active w) st0.ks -> LMem (Fact.active w) st.ks) /\
        (forall w, Not (w = x) -> LMem (Fact.released w) st0.ks -> LMem (Fact.released w) st.ks) := by
    intro A st hA
    by_cases har : A = target
    . subst har; dsimp only [compactionCfg] at hA; rw [fnUpdate_same] at hA
      refine Exists.intro (ActorState.mk ActorMode.idle Phi) (And.intro hact
        (And.intro ?_ (And.intro ?_ ?_)))
      . intro f hf; rw [<- Option.some.inj hA, mem_stripCompacted_iff] at hf; exact hf.1
      . intro w hw; rw [<- Option.some.inj hA, mem_stripCompacted_iff]
        exact And.intro hw (And.intro (fun h => by cases h)
          (And.intro (fun h => by cases h) (fun _ h => by cases h)))
      . intro w hne hw; rw [<- Option.some.inj hA, mem_stripCompacted_iff]
        exact And.intro hw (And.intro (fun h => by cases h)
          (And.intro (fun h => hne (Fact.released.inj h)) (fun _ h => by cases h)))
    . dsimp only [compactionCfg] at hA; rw [fnUpdate_ne _ har] at hA
      exact Exists.intro st (And.intro hA (And.intro (fun _ h => h)
        (And.intro (fun _ h => h) (fun _ _ h => h))))
  refine
    { cfgInv := hinv
      fresh_counts := hfull.fresh_counts
      unique_release := hfull.unique_release
      createdUsing_lifecycle := fun A st y z hA hyz => by
        cases actor_sub A st hA with | intro st0 hst0 =>
        have hlife := hfull.createdUsing_lifecycle A st0 y z hst0.1 (hst0.2.1 _ hyz)
        have hzx : Not (z = x) := fun heq => by
          subst heq; exact hlife.1 _ (by rw [hxt]; exact hact) hcre
        refine And.intro ?_ (And.intro hlife.2.1 (And.intro ?_ ?_))
        . intro st' hst' hcrez
          cases actor_sub z.target st' hst' with | intro st0' hst0' =>
          exact hlife.1 st0' hst0'.1 (hst0'.2.1 _ hcrez)
        . intro st' hst' hrelz
          cases actor_sub z.target st' hst' with | intro st0' hst0' =>
          exact hst0'.2.2.2 z hzx (hlife.2.2.1 st0' hst0'.1 hrelz)
        . intro A' st' y' hA' hyz'
          cases actor_sub A' st' hA' with | intro st0' hst0' =>
          exact hlife.2.2.2 A' st0' y' hst0'.1 (hst0'.2.1 _ hyz')
      info_lifecycle := fun C y z hm => by
        have hlife := hfull.info_lifecycle C y z hm
        have hzx : Not (z = x) := fun heq => by
          subst heq; exact hlife.2.1 _ (by rw [hxt]; exact hact) hcre
        refine And.intro hlife.1 (And.intro ?_ (And.intro ?_ hlife.2.2.2))
        . intro st' hst' hcrez
          cases actor_sub z.target st' hst' with | intro st0' hst0' =>
          exact hlife.2.1 st0' hst0'.1 (hst0'.2.1 _ hcrez)
        . intro st' hst' hrelz
          cases actor_sub z.target st' hst' with | intro st0' hst0' =>
          exact hst0'.2.2.2 z hzx (hlife.2.2.1 st0' hst0'.1 hrelz)
      pending_has_app := fun w stA hw hnd hA hna => by
        cases actor_sub w.owner stA hA with | intro st0 hst0 =>
        exact hfull.pending_has_app w st0 hw hnd hst0.1 (fun ha => hna (hst0.2.2.1 w ha))
      deact_unrel_has_release := fun w hd hr ht =>
        hfull.deact_unrel_has_release w hd hr ((hdom w.target).1 ht) }

/-- `Snapshot` transition preserves `FullCfgInv`. -/
theorem snapshot_preserves_fullCfgInv {cfg : Config} (hfull : FullCfgInv cfg) :
    FullCfgInv cfg := hfull

/-- Shared preservation lemma for external mailbox-erasure rules (`ReleaseOut`, `InfoOut`, `Out`). -/
private theorem ext_erase_preserves_fullCfgInv {cfg : Config} (hfull : FullCfgInv cfg)
    {extTarget : ActorId} (hext : LMem extTarget cfg.chi) (m : Msg) (newRho : List ActorId)
    (hrho : forall c, LMem c newRho -> (cfg.actors c).isSome = true) :
    FullCfgInv { cfg with
      msgs := fnUpdate cfg.msgs extTarget ((cfg.msgs extTarget).erase m)
      rho := newRho ++ cfg.rho } := by
  have hinv := hfull.cfgInv
  let cfg' : Config :=
    { cfg with
      msgs := fnUpdate cfg.msgs extTarget ((cfg.msgs extTarget).erase m)
      rho := newRho ++ cfg.rho }
  have hmsgs_sub : forall B m', LMem m' (cfg'.msgs B) -> LMem m' (cfg.msgs B) := by
    intro B m' hm'
    by_cases hbe : B = extTarget
    . subst hbe; simp only [cfg', fnUpdate_same] at hm'; exact erase_mem_of_ne hm'
    . simp only [cfg'] at hm'; rw [fnUpdate_ne _ hbe] at hm'; exact hm'
  have hmsgs_internal : forall B, (cfg.actors B).isSome = true -> cfg'.msgs B = cfg.msgs B := by
    intro B hB
    have hne : Not (B = extTarget) := fun heq => by
      rw [heq] at hB; exact hinv.disjoint_chi extTarget hB hext
    change fnUpdate cfg.msgs extTarget ((cfg.msgs extTarget).erase m) B = cfg.msgs B
    rw [fnUpdate_ne _ hne]
  have hinv' : CfgInv cfg' :=
    { actors_used := hinv.actors_used
      chi_used := hinv.chi_used
      rho_internal := fun A hA => by
        simp only [cfg', LMem, List.mem_append] at hA
        exact Or.elim hA (hrho A) (hinv.rho_internal A)
      disjoint_chi := hinv.disjoint_chi
      refs_endpoints := hinv.refs_endpoints
      tok_unique := hinv.tok_unique
      deact_subset := hinv.deact_subset
      deact_internal_owner := hinv.deact_internal_owner
      rel_subset_deact := hinv.rel_subset_deact
      rel_internal_target := hinv.rel_internal_target
      facts_active := hinv.facts_active
      facts_created := hinv.facts_created
      facts_released := hinv.facts_released
      facts_createdUsing := hinv.facts_createdUsing
      facts_sent := hinv.facts_sent
      facts_recv := hinv.facts_recv
      func_sent := hinv.func_sent
      func_recv := hinv.func_recv
      no_stored_unrel := hinv.no_stored_unrel
      sent_eq_cnt := hinv.sent_eq_cnt
      recv_eq_cnt := hinv.recv_eq_cnt
      count_balance := fun x hc ho ht => by
        rw [hmsgs_internal x.target ht]; exact hinv.count_balance x hc ho ht
      msgs_app := fun B src refs hm' => by
        have hma := hinv.msgs_app B src refs (hmsgs_sub B _ hm')
        refine And.intro hma.1 (And.intro ?_ (fun z hz => ?_))
        . cases src with
          | none => simp only [cfg', LMem, List.mem_append]; exact Or.inr hma.2.1
          | some _ => exact hma.2.1
        . have hzm := hma.2.2 z hz
          refine And.intro hzm.1 (And.intro hzm.2.1 (And.intro hzm.2.2.1
            (And.intro hzm.2.2.2.1 (And.intro ?_ ?_))))
          . by_cases hbe : B = extTarget
            . subst hbe; simp only [cfg', fnUpdate_same] at hm'; simp only [cfg', fnUpdate_same]
              have hne : Not (Msg.app src refs = m) := fun heq => by
                rw [<- heq] at hm'; exact not_mem_erase_of_count_eq_one hzm.2.2.2.2.1 hm'
              rw [count_erase_of_ne _ hne]; exact hzm.2.2.2.2.1
            . simp only [cfg']; rw [fnUpdate_ne _ hbe]; exact hzm.2.2.2.2.1
          . intro A' src' refs' hm'' hz'; exact hzm.2.2.2.2.2 A' src' refs' (hmsgs_sub A' _ hm'') hz'
      msgs_info := fun C y z hm' => hinv.msgs_info C y z (hmsgs_sub C _ hm')
      msgs_release := fun B x n hm' => hinv.msgs_release B x n (hmsgs_sub B _ hm') }
  refine
    { cfgInv := hinv'
      fresh_counts := hfull.fresh_counts
      unique_release := fun B x n hm' => by
        have hu := hfull.unique_release B x n (hmsgs_sub B _ hm')
        refine And.intro ?_ (fun B' m' hm'' => hu.2 B' m' (hmsgs_sub B' _ hm''))
        by_cases hbe : B = extTarget
        . subst hbe; simp only [fnUpdate_same] at hm'; simp only [fnUpdate_same]
          have hne : Not (Msg.release x n = m) := fun heq => by
            rw [<- heq] at hm'; exact not_mem_erase_of_count_eq_one hu.1 hm'
          rw [count_erase_of_ne _ hne]; exact hu.1
        . change (fnUpdate cfg.msgs extTarget ((cfg.msgs extTarget).erase m) B).count (Msg.release x n) = 1
          rw [fnUpdate_ne _ hbe]; exact hu.1
      createdUsing_lifecycle := fun A st y z hA hyz => by
        have hl := hfull.createdUsing_lifecycle A st y z hA hyz
        exact And.intro hl.1 (And.intro (fun C y' hm' => hl.2.1 C y' (hmsgs_sub C _ hm')) hl.2.2)
      info_lifecycle := fun C y z hm' => by
        have hl := hfull.info_lifecycle C y z (hmsgs_sub C _ hm')
        refine And.intro ?_ (And.intro hl.2.1 (And.intro hl.2.2.1
          (fun C' y' hm'' => hl.2.2.2 C' y' (hmsgs_sub C' _ hm''))))
        by_cases hce : C = extTarget
        . subst hce; simp only [fnUpdate_same] at hm'; simp only [fnUpdate_same]
          have hne : Not (Msg.info y z = m) := fun heq => by
            rw [<- heq] at hm'; exact not_mem_erase_of_count_eq_one hl.1 hm'
          rw [count_erase_of_ne _ hne]; exact hl.1
        . change (fnUpdate cfg.msgs extTarget ((cfg.msgs extTarget).erase m) C).count (Msg.info y z) = 1
          rw [fnUpdate_ne _ hce]; exact hl.1
      pending_has_app := fun x stA hx hnd hA hna => by
        cases hfull.pending_has_app x stA hx hnd hA hna with | intro src hs =>
        cases hs with | intro refs hr =>
        have hsome : (cfg.actors x.owner).isSome = true := by rw [hA]; rfl
        exact Exists.intro src (Exists.intro refs (And.intro (by rw [hmsgs_internal x.owner hsome]; exact hr.1) hr.2))
      deact_unrel_has_release := fun x hd hr ht => by
        cases hfull.deact_unrel_has_release x hd hr ht with | intro n hn =>
        exact Exists.intro n (by rw [hmsgs_internal x.target ht]; exact hn) }

/-- `ReleaseOut` transition preserves `FullCfgInv`. -/
theorem releaseOut_preserves_fullCfgInv {cfg : Config} {x : Refob} {extTarget : ActorId}
    {n : Nat} (hfull : FullCfgInv cfg) (hext : LMem extTarget cfg.chi) :
    FullCfgInv { cfg with
      msgs := fnUpdate cfg.msgs extTarget ((cfg.msgs extTarget).erase (Msg.release x n)) } :=
  ext_erase_preserves_fullCfgInv hfull hext (Msg.release x n) [] (fun _ h => by cases h)

/-- `InfoOut` transition preserves `FullCfgInv`. -/
theorem infoOut_preserves_fullCfgInv {cfg : Config} {y z : Refob} {extTarget : ActorId}
    (hfull : FullCfgInv cfg) (hext : LMem extTarget cfg.chi) :
    FullCfgInv { cfg with
      msgs := fnUpdate cfg.msgs extTarget ((cfg.msgs extTarget).erase (Msg.info y z)) } :=
  ext_erase_preserves_fullCfgInv hfull hext (Msg.info y z) [] (fun _ h => by cases h)

/-- `Out` transition preserves `FullCfgInv`. -/
theorem outMsg_preserves_fullCfgInv {cfg : Config} {src : Option Refob} {extTarget : ActorId}
    {refs : List Refob} (hfull : FullCfgInv cfg) (hext : LMem extTarget cfg.chi) :
    FullCfgInv (outMsgCfg cfg src extTarget refs) :=
  ext_erase_preserves_fullCfgInv hfull hext (Msg.app src refs)
    ((refs.map Refob.target).filter (fun c => (cfg.actors c).isSome && !(cfg.rho.contains c)))
    (fun c hc => by simp only [LMem, List.mem_filter, Bool.and_eq_true] at hc; exact hc.2.1)

/-- `In` transition preserves `FullCfgInv`. -/
theorem inMsg_preserves_fullCfgInv {cfg : Config} {src : Option Refob} {target : ActorId}
    {zToks : List Token} {bs : List ActorId} (hfull : FullCfgInv cfg)
    (hrho : LMem target cfg.rho)
    (hsrc : src = none \/ Exists fun x => src = some x /\ LMem x cfg.createdRefs /\
      LMem x.owner cfg.chi /\ x.target = target)
    (hlen : zToks.length = bs.length) (hnodup : zToks.Nodup)
    (hfresh : forall t, LMem t zToks -> Not (LMem t (cfg.createdRefs.map Refob.tok))) :
    FullCfgInv (inMsgCfg cfg src target zToks bs) := by
  have hinv := hfull.cfgInv
  let refs : List Refob := (zToks.zip bs).map (fun tb => Refob.mk tb.1 target tb.2)
  let newExt : List ActorId := bs.filter (fun b => !(cfg.actors b).isSome && !(cfg.chi.contains b))
  have hrf : forall z, LMem z refs -> Not (LMem z cfg.createdRefs) := fun z hz hc =>
    tok_not_mem_createdRefs_of_not_map (hfresh z.tok (zip_refob_mem_toks hlen hz).1) hc rfl
  have hti : (cfg.actors target).isSome = true := hinv.rho_internal target hrho
  have hnec : forall A, LMem A newExt -> (cfg.actors A).isSome = false /\ Not (LMem A cfg.chi) := by
    intro A hA; simp only [newExt, LMem, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hA
    exact And.intro hA.2.1 (fun hm => by have h := List.contains_iff_mem.2 hm; rw [hA.2.2] at h; cases h)
  have hss : forall x, src = some x ->
      LMem x cfg.createdRefs /\ Not (LMem x cfg.releasedRefs) /\ x.target = target := by
    intro x hsx; cases hsrc with
    | inl h => rw [h] at hsx; cases hsx
    | inr hex => cases hex with | intro y hy =>
      rw [hy.1] at hsx; rw [<- Option.some.inj hsx]
      exact And.intro hy.2.1 (And.intro (fun hr =>
        hinv.disjoint_chi y.owner (hinv.deact_internal_owner y (hinv.rel_subset_deact y hr)) hy.2.2.1) hy.2.2.2)
  have hsni : forall x, src = some x -> Not ((cfg.actors x.owner).isSome = true) := by
    intro x hsx hs; cases hsrc with
    | inl h => rw [h] at hsx; cases hsx
    | inr hex => cases hex with | intro y hy =>
      rw [hy.1] at hsx; rw [<- Option.some.inj hsx] at hs; exact hinv.disjoint_chi y.owner hs hy.2.2.1
  have hmk : forall B m', Not (m' = Msg.app src refs) ->
      (LMem m' ((inMsgCfg cfg src target zToks bs).msgs B) <-> LMem m' (cfg.msgs B)) := by
    intro B m' hne; by_cases hbt : B = target
    . subst B; simp only [inMsgCfg, fnUpdate_same, LMem, List.mem_cons]
      exact Iff.intro (fun h => Or.elim h (fun he => absurd he hne) id) Or.inr
    . simp only [inMsgCfg]; rw [fnUpdate_ne _ hbt]
  have appL : forall {alpha : Type} {a : alpha} {l1 l2 : List alpha}, LMem a l2 -> LMem a (l1 ++ l2) :=
    fun h => List.mem_append.2 (Or.inr h)
  have hinv' : CfgInv (inMsgCfg cfg src target zToks bs) :=
    { actors_used := fun A st hA => appL (hinv.actors_used A st hA)
      chi_used := fun A hA => by
        simp only [inMsgCfg, LMem, List.mem_append] at hA
        exact Or.elim hA (fun h => List.mem_append.2 (Or.inl h))
          (fun h => List.mem_append.2 (Or.inr (hinv.chi_used A h)))
      rho_internal := hinv.rho_internal
      disjoint_chi := fun A hA hc => by simp only [inMsgCfg, LMem, List.mem_append] at hc; cases hc with
        | inl hn => change (cfg.actors A).isSome = true at hA; rw [(hnec A hn).1] at hA; cases hA
        | inr ho => exact hinv.disjoint_chi A hA ho
      refs_endpoints := fun z hz => by simp only [inMsgCfg, LMem, List.mem_append] at hz; cases hz with
        | inl hzn =>
          refine And.intro (Or.inl (by rw [(zip_refob_mem_toks hlen hzn).2.1]; exact hti)) ?_
          by_cases hs : (cfg.actors z.target).isSome = true
          . exact Or.inl hs
          . by_cases hc : LMem z.target cfg.chi
            . exact Or.inr (appL hc)
            . apply Or.inr
              simp only [inMsgCfg, LMem, List.mem_append, List.mem_filter, Bool.and_eq_true,
                Bool.not_eq_true']
              exact Or.inl (And.intro (zip_refob_mem_toks hlen hzn).2.2 (And.intro (Bool.eq_false_iff.2 hs)
                (Bool.eq_false_iff.2 (fun hm => hc (List.contains_iff_mem.1 hm)))))
        | inr hzo =>
          have h := hinv.refs_endpoints z hzo
          exact And.intro (Or.elim h.1 Or.inl (fun hc => Or.inr (appL hc)))
            (Or.elim h.2 Or.inl (fun hc => Or.inr (appL hc)))
      tok_unique := fun x y hx hy htok => by
        simp only [inMsgCfg, LMem, List.mem_append] at hx hy; cases hx with
        | inl hxn => cases hy with
          | inl hyn => exact zip_refob_tok_inj hlen hnodup hxn hyn htok
          | inr hyo =>
            exact absurd htok.symm
              (tok_not_mem_createdRefs_of_not_map (hfresh x.tok (zip_refob_mem_toks hlen hxn).1) hyo)
        | inr hxo => cases hy with
          | inl hyn =>
            exact absurd htok
              (tok_not_mem_createdRefs_of_not_map (hfresh y.tok (zip_refob_mem_toks hlen hyn).1) hxo)
          | inr hyo => exact hinv.tok_unique x y hxo hyo htok
      deact_subset := fun x hx => appL (hinv.deact_subset x hx)
      deact_internal_owner := hinv.deact_internal_owner
      rel_subset_deact := hinv.rel_subset_deact
      rel_internal_target := hinv.rel_internal_target
      facts_active := fun A st x hA hx => have h := hinv.facts_active A st x hA hx; And.intro (appL h.1) h.2
      facts_created := fun A st x hA hx => have h := hinv.facts_created A st x hA hx; And.intro (appL h.1) h.2
      facts_released := hinv.facts_released
      facts_createdUsing := fun A st y z hA hyz =>
        have h := hinv.facts_createdUsing A st y z hA hyz; And.intro (appL h.1) (And.intro (appL h.2.1) h.2.2)
      facts_sent := fun A st x n hA hx => have h := hinv.facts_sent A st x n hA hx; And.intro (appL h.1) h.2
      facts_recv := fun A st x n hA hx => have h := hinv.facts_recv A st x n hA hx; And.intro (appL h.1) h.2
      func_sent := hinv.func_sent
      func_recv := hinv.func_recv
      no_stored_unrel := hinv.no_stored_unrel
      sent_eq_cnt := fun A st x hA hc ho hd n => by
        simp only [inMsgCfg, LMem, List.mem_append] at hc; cases hc with
        | inl hxn =>
          have hnz := hrf x hxn; dsimp only [inMsgCfg]; rw [(hfull.fresh_counts x hnz).1]
          exact derives_sent_zero_of_no_mem (fun m hm => hnz (hinv.facts_sent A st x m hA hm).1) n
        | inr hxo => exact hinv.sent_eq_cnt A st x hA hxo ho hd n
      recv_eq_cnt := fun B st x hB hc ht hr n => by
        simp only [inMsgCfg, LMem, List.mem_append] at hc; cases hc with
        | inl hxn =>
          have hnz := hrf x hxn; dsimp only [inMsgCfg]; rw [(hfull.fresh_counts x hnz).2]
          exact derives_recv_zero_of_no_mem (fun m hm => hnz (hinv.facts_recv B st x m hB hm).1) n
        | inr hxo => exact hinv.recv_eq_cnt B st x hB hxo ht hr n
      count_balance := fun x hc ho ht => by
        have hna : isAppOrInfoAlongB x (Msg.app src refs) = false := by
          cases hsq : src with
          | none => simp [isAppOrInfoAlongB]
          | some w =>
            have hwn : Not (w = x) := fun heq => by rw [heq] at hsq; exact hsni x hsq ho
            simp [isAppOrInfoAlongB, beq_false_of_ne hwn]
        have hm_eq : countAlong x ((inMsgCfg cfg src target zToks bs).msgs x.target) =
            countAlong x (cfg.msgs x.target) := by
          by_cases hxt : x.target = target
          . rw [hxt]; dsimp only [inMsgCfg]; rw [fnUpdate_same, countAlong_cons, hna]; simp
          . dsimp only [inMsgCfg]; rw [fnUpdate_ne _ hxt]
        rw [hm_eq]; simp only [inMsgCfg, LMem, List.mem_append] at hc; cases hc with
        | inl hxn => have hnz := hrf x hxn; have hc0 := hfull.fresh_counts x hnz
                     change countAlong x (cfg.msgs x.target) + cfg.recvCnt x = cfg.sentCnt x
                     rw [hc0.1, hc0.2, countAlong_fresh_eq_zero hinv hnz x.target]
        | inr hxo => exact hinv.count_balance x hxo ho ht
      msgs_app := fun B src' refs' hm' => by
        have hcase : (B = target /\ Msg.app src' refs' = Msg.app src refs) \/
            LMem (Msg.app src' refs') (cfg.msgs B) := by
          by_cases hbt : B = target
          . subst B; simp only [inMsgCfg, fnUpdate_same, LMem, List.mem_cons] at hm'
            exact Or.elim hm' (fun he => Or.inl (And.intro rfl he)) Or.inr
          . simp only [inMsgCfg] at hm'; rw [fnUpdate_ne _ hbt] at hm'; exact Or.inr hm'
        cases hcase with
        | inl hnew =>
          have hB := hnew.1; have hs := (Msg.app.inj hnew.2).1; have hr := (Msg.app.inj hnew.2).2; subst B src' refs'
          refine And.intro (Or.inl hti) (And.intro ?_ (fun z hz => ?_))
          . cases hsq : src with
            | none => exact hrho
            | some x => have hx := hss x hsq; exact And.intro (appL hx.1) hx.2
          . have hnz := hrf z hz
            have hcnt1 : ((inMsgCfg cfg src target zToks bs).msgs target).count (Msg.app src refs) = 1 := by
              dsimp only [inMsgCfg]; rw [fnUpdate_same]; change (Msg.app src refs :: cfg.msgs target).count _ = 1
              rw [List.count_cons_self,
                List.count_eq_zero.2 (fun hm0 => hnz ((hinv.msgs_app target src refs hm0).2.2 z hz).1)]
            refine And.intro (by simp only [inMsgCfg, LMem, List.mem_append]; exact Or.inl hz)
              (And.intro (zip_refob_mem_toks hlen hz).2.1 (And.intro (fun hd => hnz (hinv.deact_subset z hd))
                (And.intro (fun st hst ha => hnz (hinv.facts_active target st z hst ha).1) (And.intro hcnt1 ?_))))
            intro A'' s'' r'' hm'' hz''; by_cases ha'' : A'' = target
            . subst A''; simp only [inMsgCfg, fnUpdate_same, LMem, List.mem_cons] at hm''
              cases hm'' with
              | inl heq => exact And.intro rfl (And.intro (Msg.app.inj heq).1 (Msg.app.inj heq).2)
              | inr hold => exact absurd ((hinv.msgs_app target s'' r'' hold).2.2 z hz'').1 hnz
            . simp only [inMsgCfg] at hm''; rw [fnUpdate_ne _ ha''] at hm''
              exact absurd ((hinv.msgs_app A'' s'' r'' hm'').2.2 z hz'').1 hnz
        | inr hold =>
          have hma := hinv.msgs_app B src' refs' hold
          refine And.intro (Or.elim hma.1 Or.inl (fun hc => Or.inr (appL hc))) (And.intro ?_ (fun z hz => ?_))
          . cases hsq : src' with
            | none => have h := hma.2.1; rw [hsq] at h; exact h
            | some x => have h := hma.2.1; rw [hsq] at h; exact And.intro (appL h.1) h.2
          . have hzm := hma.2.2 z hz
            have hne : Not (Msg.app src' refs' = Msg.app src refs) := fun heq => by
              rw [(Msg.app.inj heq).2] at hz; exact hrf z hz hzm.1
            have hcnt1 : ((inMsgCfg cfg src target zToks bs).msgs B).count (Msg.app src' refs') = 1 := by
              by_cases hbt : B = target
              . subst B; simp only [inMsgCfg, fnUpdate_same]
                rw [count_cons_ne _ (fun h => hne h.symm)]; exact hzm.2.2.2.2.1
              . dsimp only [inMsgCfg]; rw [fnUpdate_ne _ hbt]; exact hzm.2.2.2.2.1
            refine And.intro (appL hzm.1) (And.intro hzm.2.1 (And.intro hzm.2.2.1
              (And.intro hzm.2.2.2.1 (And.intro hcnt1 ?_))))
            intro A'' s'' r'' hm'' hz''; by_cases ha'' : A'' = target
            . subst A''; simp only [inMsgCfg, fnUpdate_same, LMem, List.mem_cons] at hm''
              cases hm'' with
              | inl heq => rw [(Msg.app.inj heq).2] at hz''; exact absurd hzm.1 (hrf z hz'')
              | inr hold'' => exact hzm.2.2.2.2.2 target s'' r'' hold'' hz''
            . simp only [inMsgCfg] at hm''; rw [fnUpdate_ne _ ha''] at hm''; exact hzm.2.2.2.2.2 A'' s'' r'' hm'' hz''
      msgs_info := fun C y z hm' => have hi := hinv.msgs_info C y z ((hmk C _ (fun h => by cases h)).1 hm')
        And.intro (Or.elim hi.1 Or.inl (fun hc => Or.inr (appL hc)))
          (And.intro (appL hi.2.1) (And.intro (appL hi.2.2.1) hi.2.2.2))
      msgs_release := fun B x n hm' => have hr := hinv.msgs_release B x n ((hmk B _ (fun h => by cases h)).1 hm')
        And.intro (Or.elim hr.1 Or.inl (fun hc => Or.inr (appL hc))) (And.intro (appL hr.2.1) hr.2.2) }
  refine
    { cfgInv := hinv'
      fresh_counts := fun x hnx => hfull.fresh_counts x (fun hx => hnx (appL hx))
      unique_release := fun B x m hm' => by
        have hu := hfull.unique_release B x m ((hmk B _ (fun h => by cases h)).1 hm')
        refine And.intro ?_ (fun B' m' hm'' => hu.2 B' m' ((hmk B' _ (fun h => by cases h)).1 hm''))
        by_cases hbt : B = target
        . subst B; simp only [inMsgCfg, fnUpdate_same]; rw [count_cons_ne _ (fun h => by cases h)]; exact hu.1
        . dsimp only [inMsgCfg]; rw [fnUpdate_ne _ hbt]; exact hu.1
      createdUsing_lifecycle := fun A st y z hA hyz =>
        have hl := hfull.createdUsing_lifecycle A st y z hA hyz
        And.intro hl.1 (And.intro (fun C y' hm' => hl.2.1 C y' ((hmk C _ (fun h => by cases h)).1 hm')) hl.2.2)
      info_lifecycle := fun C y z hm' => by
        have hl := hfull.info_lifecycle C y z ((hmk C _ (fun h => by cases h)).1 hm')
        refine And.intro ?_ (And.intro hl.2.1 (And.intro hl.2.2.1 (fun C' y' hm'' =>
          hl.2.2.2 C' y' ((hmk C' _ (fun h => by cases h)).1 hm''))))
        by_cases hct : C = target
        . subst C; simp only [inMsgCfg, fnUpdate_same]; rw [count_cons_ne _ (fun h => by cases h)]; exact hl.1
        . dsimp only [inMsgCfg]; rw [fnUpdate_ne _ hct]; exact hl.1
      pending_has_app := fun x stA hx hnd hA hna => by
        simp only [inMsgCfg, LMem, List.mem_append] at hx; cases hx with
        | inl hxn =>
          refine Exists.intro src (Exists.intro refs (And.intro ?_ hxn))
          rw [(zip_refob_mem_toks hlen hxn).2.1]
          simp only [inMsgCfg, fnUpdate_same, LMem]; exact List.Mem.head _
        | inr hxo =>
          cases hfull.pending_has_app x stA hxo hnd hA hna with | intro s hs =>
          cases hs with | intro rs hrs =>
          exact Exists.intro s (Exists.intro rs (And.intro ((hmk x.owner _ (fun heq => by
            rw [(Msg.app.inj heq).2] at hrs; exact hrf x hrs.2 hxo)).2 hrs.1) hrs.2))
      deact_unrel_has_release := fun x hd hr ht => by
        cases hfull.deact_unrel_has_release x hd hr ht with | intro n hn =>
        exact Exists.intro n ((hmk x.target _ (fun h => by cases h)).2 hn) }

/-- `Spawn` transition preserves `FullCfgInv`. -/
theorem spawn_preserves_fullCfgInv {cfg : Config} {xTok yTok : Token} {parent child : ActorId}
    {Phi : KnowledgeSet} (hfull : FullCfgInv cfg)
    (hact : cfg.actors parent = some (ActorState.mk ActorMode.busy Phi))
    (hchild : Not (LMem child cfg.usedActors))
    (hxTok : Not (LMem xTok (cfg.createdRefs.map Refob.tok)))
    (hyTok : Not (LMem yTok (cfg.createdRefs.map Refob.tok)))
    (hxy : Not (xTok = yTok)) :
    FullCfgInv (spawnCfg cfg xTok yTok parent child Phi) := by
  have hinv := hfull.cfgInv; let x : Refob := Refob.mk xTok parent child; let y : Refob := Refob.mk yTok child child
  have hca : cfg.actors child = none := by
    cases hc : cfg.actors child with | none => rfl | some st => exact absurd (hinv.actors_used child st hc) hchild
  have hcns : (cfg.actors child).isSome = false := by rw [hca]; rfl
  have hcnp : Not (child = parent) := fun h => by rw [h, hact] at hca; cases hca
  have hcnc : Not (LMem child cfg.chi) := fun hc => hchild (hinv.chi_used child hc)
  have hcm0 : cfg.msgs child = [] := by
    cases hm : cfg.msgs child with
    | nil => rfl
    | cons m _ =>
      have hmem : LMem m (cfg.msgs child) := by rw [hm]; exact List.Mem.head _
      exfalso; cases m with
      | app s rs => cases (hinv.msgs_app child s rs hmem).1 with
        | inl h1 => rw [hcns] at h1; cases h1
        | inr h2 => exact hcnc h2
      | info a b => cases (hinv.msgs_info child a b hmem).1 with
        | inl h1 => rw [hcns] at h1; cases h1
        | inr h2 => exact hcnc h2
      | release a n => cases (hinv.msgs_release child a n hmem).1 with
        | inl h1 => rw [hcns] at h1; cases h1
        | inr h2 => exact hcnc h2
  have hcnr : forall w, LMem w cfg.createdRefs -> Not (w.owner = child) /\ Not (w.target = child) := fun w hw => by
    have hep := hinv.refs_endpoints w hw; exact And.intro
      (fun ho => by rw [ho] at hep; cases hep.1 with | inl h1 => rw [hcns] at h1; cases h1 | inr h2 => exact hcnc h2)
      (fun ht => by rw [ht] at hep; cases hep.2 with | inl h1 => rw [hcns] at h1; cases h1 | inr h2 => exact hcnc h2)
  have hxf : Not (LMem x cfg.createdRefs) := fun h => tok_not_mem_createdRefs_of_not_map hxTok h rfl
  have hyf : Not (LMem y cfg.createdRefs) := fun h => tok_not_mem_createdRefs_of_not_map hyTok h rfl
  have hsp : (cfg.actors parent).isSome = true := by rw [hact]; rfl
  have hdom : forall A, ((spawnCfg cfg xTok yTok parent child Phi).actors A).isSome = true <->
      (A = child \/ (cfg.actors A).isSome = true) := fun A => by
    dsimp only [spawnCfg]; rw [isSome_fnUpdate_same, isSome_fnUpdate_of_isSome cfg.actors hsp]
  have hac : forall A st, (spawnCfg cfg xTok yTok parent child Phi).actors A = some st ->
      (A = child /\ st.ks = [Fact.created x, Fact.created y, Fact.active y]) \/
      (A = parent /\ st.ks = Fact.active x :: Phi) \/
      (Not (A = child) /\ Not (A = parent) /\ cfg.actors A = some st) := by
    intro A st hA; by_cases h1 : A = child
    . subst h1; dsimp only [spawnCfg] at hA; rw [fnUpdate_same] at hA
      exact Or.inl (And.intro rfl (congrArg ActorState.ks (Option.some.inj hA)).symm)
    . dsimp only [spawnCfg] at hA; rw [fnUpdate_ne _ h1] at hA; by_cases h2 : A = parent
      . subst h2; rw [fnUpdate_same] at hA
        exact Or.inr (Or.inl (And.intro rfl (congrArg ActorState.ks (Option.some.inj hA)).symm))
      . rw [fnUpdate_ne _ h2] at hA; exact Or.inr (Or.inr (And.intro h1 (And.intro h2 hA)))
  have hcr : forall w, LMem w (spawnCfg cfg xTok yTok parent child Phi).createdRefs ->
      w = x \/ w = y \/ LMem w cfg.createdRefs := fun w hw => by
    simp only [spawnCfg, LMem, List.mem_cons] at hw; exact hw
  have hsub : forall A st, (spawnCfg cfg xTok yTok parent child Phi).actors A = some st ->
      (A = child /\ st.ks = [Fact.created x, Fact.created y, Fact.active y]) \/
      (Exists fun st0 => cfg.actors A = some st0 /\
        (forall y' z', LMem (Fact.createdUsing y' z') st.ks -> LMem (Fact.createdUsing y' z') st0.ks) /\
        (forall w, LMem (Fact.created w) st.ks -> LMem (Fact.created w) st0.ks) /\
        (forall w, LMem (Fact.released w) st0.ks -> LMem (Fact.released w) st.ks) /\
        (forall w, LMem (Fact.active w) st0.ks -> LMem (Fact.active w) st.ks)) := by
    intro A st hA; cases hac A st hA with
    | inl hc => exact Or.inl hc
    | inr hr => cases hr with
      | inl hp =>
        refine Or.inr (Exists.intro _ (And.intro (by rw [hp.1]; exact hact) (And.intro
          (fun _ _ h => by rw [hp.2] at h; cases h with | tail _ ht => exact ht)
          (And.intro (fun _ h => by rw [hp.2] at h; cases h with | tail _ ht => exact ht)
            (And.intro (fun _ h => by rw [hp.2]; exact List.Mem.tail _ h)
              (fun _ h => by rw [hp.2]; exact List.Mem.tail _ h))))))
      | inr ho => exact Or.inr (Exists.intro st (And.intro ho.2.2
          (And.intro (fun _ _ h => h) (And.intro (fun _ h => h) (And.intro (fun _ h => h) (fun _ h => h))))))
  have hinv' : CfgInv (spawnCfg cfg xTok yTok parent child Phi) :=
    { actors_used := fun A st hA => by cases hac A st hA with
        | inl hc => rw [hc.1]; exact List.Mem.head _
        | inr hr => cases hr with
          | inl hp => rw [hp.1]; exact List.Mem.tail _ (hinv.actors_used parent _ hact)
          | inr ho => exact List.Mem.tail _ (hinv.actors_used A st ho.2.2)
      chi_used := fun A hA => List.Mem.tail _ (hinv.chi_used A hA)
      rho_internal := fun A hA => (hdom A).2 (Or.inr (hinv.rho_internal A hA))
      disjoint_chi := fun A hA hc => by
        cases (hdom A).1 hA with
        | inl h => subst h; exact hcnc hc
        | inr h => exact hinv.disjoint_chi A h hc
      refs_endpoints := fun w hw => by
        rcases hcr w hw with rfl | rfl | ho
        . exact And.intro (Or.inl ((hdom parent).2 (Or.inr hsp))) (Or.inl ((hdom child).2 (Or.inl rfl)))
        . exact And.intro (Or.inl ((hdom child).2 (Or.inl rfl))) (Or.inl ((hdom child).2 (Or.inl rfl)))
        . have h := hinv.refs_endpoints w ho; exact And.intro
            (Or.elim h.1 (fun h1 => Or.inl ((hdom w.owner).2 (Or.inr h1))) Or.inr)
            (Or.elim h.2 (fun h2 => Or.inl ((hdom w.target).2 (Or.inr h2))) Or.inr)
      tok_unique := fun a b ha hb htok => by
        rcases hcr a ha with rfl | rfl | ha0 <;> rcases hcr b hb with rfl | rfl | hb0
        all_goals first | rfl | exact absurd htok hxy | exact absurd htok.symm hxy |
          exact absurd htok.symm (tok_not_mem_createdRefs_of_not_map hxTok hb0) |
          exact absurd htok.symm (tok_not_mem_createdRefs_of_not_map hyTok hb0) |
          exact absurd htok (tok_not_mem_createdRefs_of_not_map hxTok ha0) |
          exact absurd htok (tok_not_mem_createdRefs_of_not_map hyTok ha0) | exact hinv.tok_unique a b ha0 hb0 htok
      deact_subset := fun w hw => List.Mem.tail _ (List.Mem.tail _ (hinv.deact_subset w hw))
      deact_internal_owner := fun w hw => (hdom w.owner).2 (Or.inr (hinv.deact_internal_owner w hw))
      rel_subset_deact := hinv.rel_subset_deact
      rel_internal_target := fun w hw => (hdom w.target).2 (Or.inr (hinv.rel_internal_target w hw))
      facts_active := fun A st w hA hw => by cases hac A st hA with
        | inl hc => rw [hc.2] at hw; simp only [LMem, List.mem_cons, List.not_mem_nil, or_false] at hw; cases hw with
          | inl h => cases h | inr h2 => cases h2 with | inl h => cases h | inr h4 =>
            rw [Fact.active.inj h4, hc.1]
            exact And.intro (List.Mem.tail _ (List.Mem.head _)) (And.intro (fun hd => hyf (hinv.deact_subset y hd)) rfl)
        | inr hr => cases hr with
          | inl hp => rw [hp.2] at hw; cases hw with
            | head =>
              rw [hp.1]
              exact And.intro (List.Mem.head _) (And.intro (fun hd => hxf (hinv.deact_subset x hd)) rfl)
            | tail _ hw' =>
              have h := hinv.facts_active A _ w (by rw [hp.1]; exact hact) hw'
              exact And.intro (List.Mem.tail _ (List.Mem.tail _ h.1)) h.2
          | inr ho =>
            have h := hinv.facts_active A st w ho.2.2 hw
            exact And.intro (List.Mem.tail _ (List.Mem.tail _ h.1)) h.2
      facts_created := fun A st w hA hw => by cases hsub A st hA with
        | inl hc => rw [hc.2] at hw; simp only [LMem, List.mem_cons, List.not_mem_nil, or_false] at hw; cases hw with
          | inl h1 => rw [Fact.created.inj h1, hc.1]; exact And.intro (List.Mem.head _) rfl
          | inr h2 => cases h2 with
            | inl h3 => rw [Fact.created.inj h3, hc.1]; exact And.intro (List.Mem.tail _ (List.Mem.head _)) rfl
            | inr h => cases h
        | inr ho => cases ho with | intro st0 h0 =>
          have h := hinv.facts_created A st0 w h0.1 (h0.2.2.1 w hw)
          exact And.intro (List.Mem.tail _ (List.Mem.tail _ h.1)) h.2
      facts_released := fun A st w hA hw => by cases hac A st hA with
        | inl hc => rw [hc.2] at hw; simp [LMem] at hw
        | inr hr => cases hr with
          | inl hp =>
            rw [hp.2] at hw
            cases hw with | tail _ hw' => exact hinv.facts_released A _ w (by rw [hp.1]; exact hact) hw'
          | inr ho => exact hinv.facts_released A st w ho.2.2 hw
      facts_createdUsing := fun A st a b hA hab => by cases hsub A st hA with
        | inl hc => rw [hc.2] at hab; simp [LMem] at hab
        | inr ho => cases ho with | intro st0 h0 =>
          have h := hinv.facts_createdUsing A st0 a b h0.1 (h0.2.1 a b hab)
          exact And.intro (List.Mem.tail _ (List.Mem.tail _ h.1)) (And.intro (List.Mem.tail _ (List.Mem.tail _ h.2.1))
            (And.intro h.2.2.1 (And.intro h.2.2.2.1 (h0.2.2.2.2 a h.2.2.2.2))))
      facts_sent := fun A st w n hA hw => by cases hac A st hA with
        | inl hc => rw [hc.2] at hw; simp [LMem] at hw
        | inr hr => cases hr with
          | inl hp => rw [hp.2] at hw; cases hw with | tail _ hw' =>
            have h := hinv.facts_sent A _ w n (by rw [hp.1]; exact hact) hw'
            exact And.intro (List.Mem.tail _ (List.Mem.tail _ h.1))
              (And.intro h.2.1 (by rw [hp.2]; exact List.Mem.tail _ h.2.2))
          | inr ho =>
            have h := hinv.facts_sent A st w n ho.2.2 hw
            exact And.intro (List.Mem.tail _ (List.Mem.tail _ h.1)) h.2
      facts_recv := fun A st w n hA hw => by cases hac A st hA with
        | inl hc => rw [hc.2] at hw; simp [LMem] at hw
        | inr hr => cases hr with
          | inl hp => rw [hp.2] at hw; cases hw with | tail _ hw' =>
            have h := hinv.facts_recv A _ w n (by rw [hp.1]; exact hact) hw'
            exact And.intro (List.Mem.tail _ (List.Mem.tail _ h.1)) h.2
          | inr ho =>
            have h := hinv.facts_recv A st w n ho.2.2 hw
            exact And.intro (List.Mem.tail _ (List.Mem.tail _ h.1)) h.2
      func_sent := fun A st hA w n1 n2 h1 h2 => by cases hac A st hA with
        | inl hc => rw [hc.2] at h1; simp [LMem] at h1
        | inr hr => cases hr with
          | inl hp => rw [hp.2] at h1 h2; cases h1 with | tail _ h1' => cases h2 with | tail _ h2' =>
            exact hinv.func_sent A _ (by rw [hp.1]; exact hact) w n1 n2 h1' h2'
          | inr ho => exact hinv.func_sent A st ho.2.2 w n1 n2 h1 h2
      func_recv := fun A st hA w n1 n2 h1 h2 => by cases hac A st hA with
        | inl hc => rw [hc.2] at h1; simp [LMem] at h1
        | inr hr => cases hr with
          | inl hp => rw [hp.2] at h1 h2; cases h1 with | tail _ h1' => cases h2 with | tail _ h2' =>
            exact hinv.func_recv A _ (by rw [hp.1]; exact hact) w n1 n2 h1' h2'
          | inr ho => exact hinv.func_recv A st ho.2.2 w n1 n2 h1 h2
      no_stored_unrel := fun A st w hA hw => by cases hac A st hA with
        | inl hc => rw [hc.2] at hw; simp [LMem] at hw
        | inr hr => cases hr with
          | inl hp =>
            rw [hp.2] at hw
            cases hw with | tail _ hw' => exact hinv.no_stored_unrel A _ w (by rw [hp.1]; exact hact) hw'
          | inr ho => exact hinv.no_stored_unrel A st w ho.2.2 hw
      sent_eq_cnt := fun A st w hA hc ho hd n => by
        cases hac A st hA with
        | inl hcA =>
          rw [hcA.2]
          change Derives [Fact.created x, Fact.created y, Fact.active y] (Fact.sent w n) <-> n = cfg.sentCnt w
          rw [(hfull.fresh_counts w (fun hwo => (hcnr w hwo).1 (by rw [<- hcA.1]; exact ho))).1]
          exact derives_sent_zero_of_no_mem (fun m hm => by simp [LMem] at hm) n
        | inr hr => cases hr with
          | inl hpA =>
            rw [hpA.2]; change Derives (Fact.active x :: Phi) (Fact.sent w n) <-> n = cfg.sentCnt w
            rw [derives_sent_eq_of_mem_iff (fun m => by
              simp only [LMem, List.mem_cons]
              exact Iff.intro (fun h => Or.elim h (fun h0 => by cases h0) id) Or.inr) n]
            rcases hcr w hc with rfl | rfl | hc'
            . rw [(hfull.fresh_counts x hxf).1]
              exact derives_sent_zero_of_no_mem (fun m hm => hxf (hinv.facts_sent parent _ x m hact hm).1) n
            . exact absurd (by rw [hpA.1] at ho; exact ho) hcnp
            . exact hinv.sent_eq_cnt A _ w (by rw [hpA.1]; exact hact) hc' ho hd n
          | inr hoA =>
            have hc' : LMem w cfg.createdRefs := by
              rcases hcr w hc with rfl | rfl | ho'
              . exact absurd ho.symm hoA.2.1
              . exact absurd ho.symm hoA.1
              . exact ho'
            exact hinv.sent_eq_cnt A st w hoA.2.2 hc' ho hd n
      recv_eq_cnt := fun B st w hB hc ht hr n => by
        cases hac B st hB with
        | inl hcB =>
          rw [hcB.2]
          change Derives [Fact.created x, Fact.created y, Fact.active y] (Fact.received w n) <-> n = cfg.recvCnt w
          rw [(hfull.fresh_counts w (fun hwo => (hcnr w hwo).2 (by rw [<- hcB.1]; exact ht))).2]
          exact derives_recv_zero_of_no_mem (fun m hm => by simp [LMem] at hm) n
        | inr hr' => cases hr' with
          | inl hpB =>
            have hc' : LMem w cfg.createdRefs := by
              rcases hcr w hc with rfl | rfl | ho'
              . exact absurd (by rw [hpB.1] at ht; exact ht) hcnp
              . exact absurd (by rw [hpB.1] at ht; exact ht) hcnp
              . exact ho'
            rw [hpB.2]; change Derives (Fact.active x :: Phi) (Fact.received w n) <-> n = cfg.recvCnt w
            rw [derives_recv_eq_of_mem_iff (fun m => by
              simp only [LMem, List.mem_cons]
              exact Iff.intro (fun h => Or.elim h (fun h0 => by cases h0) id) Or.inr) n]
            exact hinv.recv_eq_cnt B _ w (by rw [hpB.1]; exact hact) hc' ht hr n
          | inr hoB =>
            have hc' : LMem w cfg.createdRefs := by
              rcases hcr w hc with rfl | rfl | ho'
              . exact absurd ht.symm hoB.1
              . exact absurd ht.symm hoB.1
              . exact ho'
            exact hinv.recv_eq_cnt B st w hoB.2.2 hc' ht hr n
      count_balance := fun w hc ho ht => by
        rcases hcr w hc with rfl | rfl | ho'
        . have hc0 := hfull.fresh_counts x hxf
          simp only [spawnCfg, x, hcm0, countAlong, List.filter_nil, List.length_nil, hc0.1, hc0.2]
        . have hc0 := hfull.fresh_counts y hyf
          simp only [spawnCfg, y, hcm0, countAlong, List.filter_nil, List.length_nil, hc0.1, hc0.2]
        . exact hinv.count_balance w ho'
            (Or.elim ((hdom w.owner).1 ho) (fun h => absurd h (hcnr w ho').1) id)
            (Or.elim ((hdom w.target).1 ht) (fun h => absurd h (hcnr w ho').2) id)
      msgs_app := fun B s rs hm => by
        change LMem (Msg.app s rs) (cfg.msgs B) at hm; have hma := hinv.msgs_app B s rs hm
        refine And.intro (Or.elim hma.1 (fun h1 => Or.inl ((hdom B).2 (Or.inr h1))) Or.inr)
          (And.intro ?_ (fun z hz => ?_))
        . cases s with
          | none => exact hma.2.1
          | some w => exact And.intro (List.Mem.tail _ (List.Mem.tail _ hma.2.1.1)) hma.2.1.2
        . have hzm := hma.2.2 z hz
          refine And.intro (List.Mem.tail _ (List.Mem.tail _ hzm.1)) (And.intro hzm.2.1
            (And.intro hzm.2.2.1 (And.intro ?_ hzm.2.2.2.2)))
          intro st hst ha; cases hac B st hst with
          | inl hc => rw [hc.1, hcm0] at hm; cases hm
          | inr hr => cases hr with
            | inl hp =>
              rw [hp.2] at ha
              cases ha with
              | head => exact hxf hzm.1
              | tail _ ha' => exact hzm.2.2.2.1 _ (by rw [hp.1]; exact hact) ha'
            | inr ho => exact hzm.2.2.2.1 st ho.2.2 ha
      msgs_info := fun C a b hm =>
        have hi := hinv.msgs_info C a b hm
        And.intro (Or.elim hi.1 (fun h1 => Or.inl ((hdom C).2 (Or.inr h1))) Or.inr)
          (And.intro (List.Mem.tail _ (List.Mem.tail _ hi.2.1))
            (And.intro (List.Mem.tail _ (List.Mem.tail _ hi.2.2.1)) hi.2.2.2))
      msgs_release := fun B w n hm =>
        have hr := hinv.msgs_release B w n hm
        And.intro (Or.elim hr.1 (fun h1 => Or.inl ((hdom B).2 (Or.inr h1))) Or.inr)
          (And.intro (List.Mem.tail _ (List.Mem.tail _ hr.2.1)) (And.intro hr.2.2.1 (And.intro hr.2.2.2.1
            (And.intro hr.2.2.2.2.1 (And.intro ((hdom w.owner).2 (Or.inr hr.2.2.2.2.2.1)) hr.2.2.2.2.2.2))))) }
  refine
    { cfgInv := hinv'
      fresh_counts := fun w hnw => hfull.fresh_counts w (fun hw => hnw (List.Mem.tail _ (List.Mem.tail _ hw)))
      unique_release := hfull.unique_release
      createdUsing_lifecycle := fun A st a b hA hab => by
        cases hsub A st hA with
        | inl hc => exfalso; rw [hc.2] at hab; simp [LMem] at hab
        | inr ho => cases ho with | intro st0 h0 =>
          have hl := hfull.createdUsing_lifecycle A st0 a b h0.1 (h0.2.1 a b hab)
          have hbz := (hinv.facts_createdUsing A st0 a b h0.1 (h0.2.1 a b hab)).2.1
          refine And.intro ?_ (And.intro hl.2.1 (And.intro ?_ ?_))
          . intro st' hst' hc; cases hsub b.target st' hst' with
            | inl hbc =>
              rw [hbc.2] at hc
              simp only [LMem, List.mem_cons, List.not_mem_nil, or_false] at hc; cases hc with
              | inl h1 => rw [Fact.created.inj h1] at hbz; exact hxf hbz
              | inr h2 => cases h2 with | inl h3 => rw [Fact.created.inj h3] at hbz; exact hyf hbz | inr h => cases h
            | inr hbo => cases hbo with | intro st0' h0' => exact hl.1 st0' h0'.1 (h0'.2.2.1 b hc)
          . intro st' hst' hrel; cases hsub b.target st' hst' with
            | inl hbc => exact absurd hbc.1 (hcnr b hbz).2
            | inr hbo => cases hbo with | intro st0' h0' => exact h0'.2.2.2.1 b (hl.2.2.1 st0' h0'.1 hrel)
          . intro A' st' a' hA' hab'; cases hsub A' st' hA' with
            | inl hc => exfalso; rw [hc.2] at hab'; simp [LMem] at hab'
            | inr hbo => cases hbo with | intro st0' h0' => exact hl.2.2.2 A' st0' a' h0'.1 (h0'.2.1 a' b hab')
      info_lifecycle := fun C a b hm => by
        have hl := hfull.info_lifecycle C a b hm; have hbz := (hinv.msgs_info C a b hm).2.2.1
        refine And.intro hl.1 (And.intro ?_ (And.intro ?_ hl.2.2.2))
        . intro st' hst' hc; cases hsub b.target st' hst' with
          | inl hbc =>
            rw [hbc.2] at hc
            simp only [LMem, List.mem_cons, List.not_mem_nil, or_false] at hc; cases hc with
            | inl h1 => rw [Fact.created.inj h1] at hbz; exact hxf hbz
            | inr h2 => cases h2 with | inl h3 => rw [Fact.created.inj h3] at hbz; exact hyf hbz | inr h => cases h
          | inr hbo => cases hbo with | intro st0' h0' => exact hl.2.1 st0' h0'.1 (h0'.2.2.1 b hc)
        . intro st' hst' hrel; cases hsub b.target st' hst' with
          | inl hbc => exact absurd hbc.1 (hcnr b hbz).2
          | inr hbo => cases hbo with | intro st0' h0' => exact h0'.2.2.2.1 b (hl.2.2.1 st0' h0'.1 hrel)
      pending_has_app := fun w stA hw hnd hA hna => by cases hw with
        | head =>
          exfalso; apply hna; dsimp only [spawnCfg] at hA
          rw [fnUpdate_ne _ (fun h => hcnp h.symm), fnUpdate_same] at hA
          rw [<- Option.some.inj hA]; exact List.Mem.head _
        | tail _ hr => cases hr with
          | head =>
            exfalso; apply hna; dsimp only [spawnCfg] at hA; rw [fnUpdate_same] at hA
            rw [<- Option.some.inj hA]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          | tail _ ho => cases hsub w.owner stA hA with
            | inl hc => exact absurd hc.1 (hcnr w ho).1
            | inr hbo => cases hbo with | intro st0 h0 =>
              exact hfull.pending_has_app w st0 ho hnd h0.1 (fun ha => hna (h0.2.2.2.2 w ha))
      deact_unrel_has_release := fun w hd hr ht => hfull.deact_unrel_has_release w hd hr
        (Or.elim ((hdom w.target).1 ht) (fun h => absurd h (hcnr w (hinv.deact_subset w hd)).2) id) }


/-- Shared preservation helper for internal busy rules prepending `mNew` at `target`. -/
private theorem internal_cons_preserves_fullCfgInv {cfg : Config} (hfull : FullCfgInv cfg)
    {sender target : ActorId} {Phi phi' : KnowledgeSet}
    (hact : cfg.actors sender = some (ActorState.mk ActorMode.busy Phi))
    (mNew : Msg) (newRefs deact' : List Refob) (sCnt' : Refob -> Nat)
    (hrefs_ep : forall w, LMem w newRefs ->
      ((cfg.actors w.owner).isSome = true \/ LMem w.owner cfg.chi) /\
      ((cfg.actors w.target).isSome = true \/ LMem w.target cfg.chi))
    (htok_new : forall a b, LMem a newRefs -> LMem b (newRefs ++ cfg.createdRefs) -> a.tok = b.tok -> a = b)
    (hnew_fresh : forall w, LMem w newRefs -> Not (LMem w cfg.createdRefs))
    (hdeact_mono : forall w, LMem w cfg.deactivatedRefs -> LMem w deact')
    (hdeact_other : forall w, LMem w deact' -> Not (w.owner = sender) -> LMem w cfg.deactivatedRefs)
    (hdeact_sub : forall w, LMem w deact' -> LMem w (newRefs ++ cfg.createdRefs) /\ (cfg.actors w.owner).isSome = true)
    (hfa : forall w, LMem (Fact.active w) phi' ->
      LMem w (newRefs ++ cfg.createdRefs) /\ Not (LMem w deact') /\ w.owner = sender)
    (hfc : forall w, LMem (Fact.created w) phi' -> LMem (Fact.created w) Phi)
    (hfr : forall w, LMem (Fact.released w) phi' -> LMem (Fact.released w) Phi)
    (hfr_lift : forall w, LMem (Fact.released w) Phi -> LMem (Fact.released w) phi')
    (hfcu : forall y z, LMem (Fact.createdUsing y z) phi' ->
      LMem y (newRefs ++ cfg.createdRefs) /\ LMem z (newRefs ++ cfg.createdRefs) /\
      y.owner = sender /\ y.target = z.target /\ LMem (Fact.active y) phi')
    (hfs : forall w n, LMem (Fact.sent w n) phi' ->
      LMem w (newRefs ++ cfg.createdRefs) /\ w.owner = sender /\ LMem (Fact.active w) phi')
    (hfunS : FunctionalSent phi')
    (hfrcv_iff : forall w n, LMem (Fact.received w n) phi' <-> LMem (Fact.received w n) Phi)
    (hnunrel : forall w, Not (LMem (Fact.unreleased w) phi'))
    (hsent_eq_A : forall w, LMem w (newRefs ++ cfg.createdRefs) -> w.owner = sender -> Not (LMem w deact') ->
      forall n, Derives phi' (Fact.sent w n) <-> n = sCnt' w)
    (hsent_other : forall A w, Not (A = sender) -> LMem w cfg.createdRefs -> w.owner = A ->
      Not (LMem w deact') -> sCnt' w = cfg.sentCnt w)
    (hsent_fresh_other : forall A w, Not (A = sender) -> LMem w newRefs -> w.owner = A ->
      Not (LMem w deact') -> sCnt' w = 0)
    (hfresh_s : forall w, Not (LMem w (newRefs ++ cfg.createdRefs)) -> sCnt' w = 0)
    (hcount_bal : forall w, LMem w (newRefs ++ cfg.createdRefs) -> (cfg.actors w.owner).isSome = true ->
      (cfg.actors w.target).isSome = true ->
      countAlong w (fnUpdate cfg.msgs target (mNew :: cfg.msgs target) w.target) + cfg.recvCnt w = sCnt' w)
    (happ_new : forall src refs, mNew = Msg.app src refs ->
      ((cfg.actors target).isSome = true \/ LMem target cfg.chi) /\
      (match src with
       | some x => LMem x (newRefs ++ cfg.createdRefs) /\ Not (LMem x cfg.releasedRefs) /\ x.target = target
       | none => LMem target cfg.rho) /\
      (forall z, LMem z refs -> LMem z (newRefs ++ cfg.createdRefs) /\ z.owner = target /\
        Not (LMem z deact') /\ (target = sender -> Not (LMem (Fact.active z) phi')) /\
        (Not (target = sender) -> forall st, cfg.actors target = some st -> Not (LMem (Fact.active z) st.ks)) /\
        Not (LMem (Msg.app src refs) (cfg.msgs target)) /\
        (forall A' src' refs', LMem (Msg.app src' refs') (cfg.msgs A') -> Not (LMem z refs'))))
    (happ_old : forall C src refs z, LMem (Msg.app src refs) (cfg.msgs C) -> LMem z refs ->
      Not (LMem z deact') /\ (C = sender -> Not (LMem (Fact.active z) phi')) /\ Not (Msg.app src refs = mNew))
    (hinfo_new : forall y z, mNew = Msg.info y z ->
      ((cfg.actors target).isSome = true \/ LMem target cfg.chi) /\
      LMem y (newRefs ++ cfg.createdRefs) /\ LMem z (newRefs ++ cfg.createdRefs) /\
      y.target = target /\ z.target = target /\ Not (LMem y cfg.releasedRefs) /\
      (forall C' y', Not (LMem (Msg.info y' z) (cfg.msgs C'))) /\
      (forall st', cfg.actors z.target = some st' -> Not (LMem (Fact.created z) st'.ks)) /\
      (forall st', cfg.actors z.target = some st' -> LMem z cfg.releasedRefs -> LMem (Fact.released z) st'.ks))
    (hinfo_old : forall C y z, LMem (Msg.info y z) (cfg.msgs C) ->
      (C = target -> Not (Msg.info y z = mNew)) /\ (forall y', Not (mNew = Msg.info y' z)))
    (hrel_new : forall x n, mNew = Msg.release x n ->
      ((cfg.actors target).isSome = true \/ LMem target cfg.chi) /\
      LMem x (newRefs ++ cfg.createdRefs) /\ x.target = target /\ LMem x deact' /\
      Not (LMem x cfg.releasedRefs) /\ (cfg.actors x.owner).isSome = true /\ n = sCnt' x /\
      (forall B' m', Not (LMem (Msg.release x m') (cfg.msgs B'))))
    (hrel_old : forall B x n, LMem (Msg.release x n) (cfg.msgs B) ->
      (B = target -> Not (Msg.release x n = mNew)) /\ (forall m', Not (mNew = Msg.release x m')) /\
      sCnt' x = cfg.sentCnt x)
    (hcu_life : forall A st y z, (A = sender /\ st.ks = phi' \/ Not (A = sender) /\ cfg.actors A = some st) ->
      LMem (Fact.createdUsing y z) st.ks ->
      (forall st', cfg.actors z.target = some st' -> Not (LMem (Fact.created z) st'.ks)) /\
      (forall C y', Not (LMem (Msg.info y' z) (fnUpdate cfg.msgs target (mNew :: cfg.msgs target) C))) /\
      (forall st', cfg.actors z.target = some st' -> LMem z cfg.releasedRefs -> LMem (Fact.released z) st'.ks) /\
      (forall A' st' y', (A' = sender /\ st'.ks = phi' \/ Not (A' = sender) /\ cfg.actors A' = some st') ->
        LMem (Fact.createdUsing y' z) st'.ks -> A' = A /\ y' = y))
    (hpend : forall w, LMem w (newRefs ++ cfg.createdRefs) -> Not (LMem w deact') ->
      (cfg.actors w.owner).isSome = true ->
      (w.owner = sender -> Not (LMem (Fact.active w) phi')) ->
      (Not (w.owner = sender) -> forall st, cfg.actors w.owner = some st -> Not (LMem (Fact.active w) st.ks)) ->
      Exists fun s => Exists fun rs =>
        LMem (Msg.app s rs) (fnUpdate cfg.msgs target (mNew :: cfg.msgs target) w.owner) /\ LMem w rs)
    (hdeact_has_rel : forall w, LMem w deact' -> Not (LMem w cfg.releasedRefs) ->
      (cfg.actors w.target).isSome = true ->
      Exists fun n => LMem (Msg.release w n) (fnUpdate cfg.msgs target (mNew :: cfg.msgs target) w.target)) :
    FullCfgInv
      { cfg with
        actors := fnUpdate cfg.actors sender (some (ActorState.mk ActorMode.busy phi'))
        msgs := fnUpdate cfg.msgs target (mNew :: cfg.msgs target)
        createdRefs := newRefs ++ cfg.createdRefs
        deactivatedRefs := deact'
        sentCnt := sCnt' } := by
  have hinv := hfull.cfgInv
  let cfg' : Config :=
    { cfg with
      actors := fnUpdate cfg.actors sender (some (ActorState.mk ActorMode.busy phi'))
      msgs := fnUpdate cfg.msgs target (mNew :: cfg.msgs target)
      createdRefs := newRefs ++ cfg.createdRefs
      deactivatedRefs := deact'
      sentCnt := sCnt' }
  have hsome_s : (cfg.actors sender).isSome = true := by rw [hact]; rfl
  have hdom : forall A, (cfg'.actors A).isSome = true <-> (cfg.actors A).isSome = true := fun A =>
    isSome_fnUpdate_of_isSome cfg.actors hsome_s _ A
  have hactor_cases : forall A st, cfg'.actors A = some st ->
      (A = sender /\ st.ks = phi') \/ (Not (A = sender) /\ cfg.actors A = some st) := by
    intro A st hA; by_cases has : A = sender
    . subst has; dsimp only [cfg'] at hA; rw [fnUpdate_same] at hA
      exact Or.inl (And.intro rfl (congrArg ActorState.ks (Option.some.inj hA)).symm)
    . dsimp only [cfg'] at hA; rw [fnUpdate_ne _ has] at hA; exact Or.inr (And.intro has hA)
  have hmsgs_cases : forall C m, LMem m (cfg'.msgs C) -> (C = target /\ m = mNew) \/ LMem m (cfg.msgs C) := by
    intro C m hm; by_cases hct : C = target
    . subst C; dsimp only [cfg'] at hm; rw [fnUpdate_same] at hm
      cases hm with | head => exact Or.inl (And.intro rfl rfl) | tail _ ht => exact Or.inr ht
    . dsimp only [cfg'] at hm; rw [fnUpdate_ne _ hct] at hm; exact Or.inr hm
  have hinv' : CfgInv cfg' :=
    { actors_used := fun A st hA => by cases hactor_cases A st hA with
        | inl hs => rw [hs.1]; exact hinv.actors_used sender _ hact | inr ho => exact hinv.actors_used A st ho.2
      chi_used := hinv.chi_used
      rho_internal := fun A hA => (hdom A).2 (hinv.rho_internal A hA)
      disjoint_chi := fun A hA => hinv.disjoint_chi A ((hdom A).1 hA)
      refs_endpoints := fun w hw => by
        simp only [cfg', LMem, List.mem_append] at hw
        have h := Or.elim hw (hrefs_ep w) (hinv.refs_endpoints w)
        exact And.intro (Or.elim h.1 (fun h1 => Or.inl ((hdom w.owner).2 h1)) Or.inr)
          (Or.elim h.2 (fun h1 => Or.inl ((hdom w.target).2 h1)) Or.inr)
      tok_unique := fun a b ha hb htok => by
        simp only [cfg', LMem, List.mem_append] at ha hb
        cases ha with
        | inl han => exact htok_new a b han (by simp only [LMem, List.mem_append]; exact hb) htok
        | inr hao => cases hb with
          | inl hbn => exact (htok_new b a hbn (by simp only [LMem, List.mem_append]; exact Or.inr hao) htok.symm).symm
          | inr hbo => exact hinv.tok_unique a b hao hbo htok
      deact_subset := fun w hw => (hdeact_sub w hw).1
      deact_internal_owner := fun w hw => (hdom w.owner).2 (hdeact_sub w hw).2
      rel_subset_deact := fun w hw => hdeact_mono w (hinv.rel_subset_deact w hw)
      rel_internal_target := fun w hw => (hdom w.target).2 (hinv.rel_internal_target w hw)
      facts_active := fun A st w hA hw => by cases hactor_cases A st hA with
        | inl hs => rw [hs.1]; exact hfa w (by rw [<- hs.2]; exact hw)
        | inr ho =>
          have h := hinv.facts_active A st w ho.2 hw
          exact And.intro (by simp only [cfg', LMem, List.mem_append]; exact Or.inr h.1)
            (And.intro (fun hd => h.2.1 (hdeact_other w hd (fun he => ho.1 (h.2.2.symm.trans he)))) h.2.2)
      facts_created := fun A st w hA hw => by cases hactor_cases A st hA with
        | inl hs =>
          have h := hinv.facts_created A _ w (by rw [hs.1]; exact hact) (hfc w (by rw [<- hs.2]; exact hw))
          exact And.intro (by simp only [cfg', LMem, List.mem_append]; exact Or.inr h.1) h.2
        | inr ho =>
          have h := hinv.facts_created A st w ho.2 hw
          exact And.intro (by simp only [cfg', LMem, List.mem_append]; exact Or.inr h.1) h.2
      facts_released := fun A st w hA hw => by cases hactor_cases A st hA with
        | inl hs => exact hinv.facts_released A _ w (by rw [hs.1]; exact hact) (hfr w (by rw [<- hs.2]; exact hw))
        | inr ho => exact hinv.facts_released A st w ho.2 hw
      facts_createdUsing := fun A st y z hA hyz => by cases hactor_cases A st hA with
        | inl hs => rw [hs.2] at hyz; rw [hs.1, hs.2]; exact hfcu y z hyz
        | inr ho =>
          have h := hinv.facts_createdUsing A st y z ho.2 hyz
          exact And.intro (by simp only [cfg', LMem, List.mem_append]; exact Or.inr h.1)
            (And.intro (by simp only [cfg', LMem, List.mem_append]; exact Or.inr h.2.1) h.2.2)
      facts_sent := fun A st w n hA hw => by cases hactor_cases A st hA with
        | inl hs => rw [hs.2] at hw; rw [hs.1, hs.2]; exact hfs w n hw
        | inr ho =>
          have h := hinv.facts_sent A st w n ho.2 hw
          exact And.intro (by simp only [cfg', LMem, List.mem_append]; exact Or.inr h.1) h.2
      facts_recv := fun B st w n hB hw => by cases hactor_cases B st hB with
        | inl hs =>
          have h := hinv.facts_recv B _ w n (by rw [hs.1]; exact hact)
            ((hfrcv_iff w n).1 (by rw [<- hs.2]; exact hw))
          exact And.intro (by simp only [cfg', LMem, List.mem_append]; exact Or.inr h.1) h.2
        | inr ho =>
          have h := hinv.facts_recv B st w n ho.2 hw
          exact And.intro (by simp only [cfg', LMem, List.mem_append]; exact Or.inr h.1) h.2
      func_sent := fun A st hA w n1 n2 h1 h2 => by cases hactor_cases A st hA with
        | inl hs => exact hfunS w n1 n2 (by rw [<- hs.2]; exact h1) (by rw [<- hs.2]; exact h2)
        | inr ho => exact hinv.func_sent A st ho.2 w n1 n2 h1 h2
      func_recv := fun A st hA w n1 n2 h1 h2 => by cases hactor_cases A st hA with
        | inl hs =>
          exact hinv.func_recv A _ (by rw [hs.1]; exact hact) w n1 n2
            ((hfrcv_iff w n1).1 (by rw [<- hs.2]; exact h1)) ((hfrcv_iff w n2).1 (by rw [<- hs.2]; exact h2))
        | inr ho => exact hinv.func_recv A st ho.2 w n1 n2 h1 h2
      no_stored_unrel := fun A st w hA hw => by cases hactor_cases A st hA with
        | inl hs => exact hnunrel w (by rw [<- hs.2]; exact hw)
        | inr ho => exact hinv.no_stored_unrel A st w ho.2 hw
      sent_eq_cnt := fun A st w hA hc ho hd n => by cases hactor_cases A st hA with
        | inl hs => rw [hs.2]; exact hsent_eq_A w hc (by rw [<- hs.1]; exact ho) hd n
        | inr hoA =>
          simp only [cfg', LMem, List.mem_append] at hc; cases hc with
          | inl hwn =>
            have hnw0 := hnew_fresh w hwn
            dsimp only [cfg']; rw [hsent_fresh_other A w hoA.1 hwn ho hd]
            exact derives_sent_zero_of_no_mem (fun m hm => hnw0 (hinv.facts_sent A st w m hoA.2 hm).1) n
          | inr hwo =>
            dsimp only [cfg']; rw [hsent_other A w hoA.1 hwo ho hd]
            exact hinv.sent_eq_cnt A st w hoA.2 hwo ho (fun hd0 => hd (hdeact_mono w hd0)) n
      recv_eq_cnt := fun B st w hB hc ht hr n => by
        have hcr : LMem w cfg.createdRefs \/ LMem w newRefs := by
          simp only [cfg', LMem, List.mem_append] at hc; exact Or.symm hc
        cases hactor_cases B st hB with
        | inl hs =>
          rw [hs.2, derives_recv_eq_of_mem_iff (fun m => hfrcv_iff w m) n]
          cases hcr with
          | inl hwo => exact hinv.recv_eq_cnt B _ w (by rw [hs.1]; exact hact) hwo ht hr n
          | inr hwn =>
            have hnw0 := hnew_fresh w hwn
            dsimp only [cfg']; rw [(hfull.fresh_counts w hnw0).2]
            exact derives_recv_zero_of_no_mem
              (fun m hm => hnw0 (hinv.facts_recv B _ w m (by rw [hs.1]; exact hact) hm).1) n
        | inr hoB =>
          cases hcr with
          | inl hwo => exact hinv.recv_eq_cnt B st w hoB.2 hwo ht hr n
          | inr hwn =>
            have hnw0 := hnew_fresh w hwn
            dsimp only [cfg']; rw [(hfull.fresh_counts w hnw0).2]
            exact derives_recv_zero_of_no_mem (fun m hm => hnw0 (hinv.facts_recv B st w m hoB.2 hm).1) n
      count_balance := fun w hc ho ht => hcount_bal w hc ((hdom w.owner).1 ho) ((hdom w.target).1 ht)
      msgs_app := fun C src refs hm' => by
        cases hmsgs_cases C (Msg.app src refs) hm' with
        | inl hnew =>
          have hC := hnew.1; have heq := hnew.2; subst C
          have ha := happ_new src refs heq.symm
          refine And.intro (Or.elim ha.1 (fun h1 => Or.inl ((hdom target).2 h1)) Or.inr)
            (And.intro (by
              cases hsq : src with
              | none =>
                have h := ha.2.1; rw [hsq] at h; exact h
              | some x =>
                have h := ha.2.1; rw [hsq] at h; exact h)
              (fun z hz => by
                have hzm := ha.2.2 z hz
                have hcnt1 : (cfg'.msgs target).count (Msg.app src refs) = 1 := by
                  dsimp only [cfg']; rw [fnUpdate_same, <- heq, List.count_cons_self]
                  rw [List.count_eq_zero.2 hzm.2.2.2.2.2.1]
                refine And.intro hzm.1 (And.intro hzm.2.1 (And.intro hzm.2.2.1 (And.intro ?_ (And.intro hcnt1 ?_))))
                . intro st hst hb; cases hactor_cases target st hst with
                  | inl hs => rw [hs.2] at hb; exact hzm.2.2.2.1 hs.1 hb
                  | inr ho => exact hzm.2.2.2.2.1 ho.1 st ho.2 hb
                . intro A' src' refs' hm'' hz'; cases hmsgs_cases A' (Msg.app src' refs') hm'' with
                  | inl h2 => have hm := Msg.app.inj (h2.2.trans heq.symm); exact And.intro h2.1 (And.intro hm.1 hm.2)
                  | inr h2 => exact absurd hz' (hzm.2.2.2.2.2.2 A' src' refs' h2)))
        | inr hold =>
          have hma := hinv.msgs_app C src refs hold
          refine And.intro (Or.elim hma.1 (fun h1 => Or.inl ((hdom C).2 h1)) Or.inr)
            (And.intro (by
              cases hsq : src with
              | none =>
                have h := hma.2.1; rw [hsq] at h; exact h
              | some x =>
                have h := hma.2.1; rw [hsq] at h
                exact And.intro (by simp only [cfg', LMem, List.mem_append]; exact Or.inr h.1) h.2)
              (fun z hz => by
                have hzm := hma.2.2 z hz; have hao := happ_old C src refs z hold hz
                have hcnt1 : (cfg'.msgs C).count (Msg.app src refs) = 1 := by
                  by_cases hct : C = target
                  . subst C; dsimp only [cfg']; rw [fnUpdate_same, count_cons_ne _ (fun h => hao.2.2 h.symm)]
                    exact hzm.2.2.2.2.1
                  . dsimp only [cfg']; rw [fnUpdate_ne _ hct]; exact hzm.2.2.2.2.1
                refine And.intro (by simp only [cfg', LMem, List.mem_append]; exact Or.inr hzm.1)
                  (And.intro hzm.2.1 (And.intro hao.1 (And.intro ?_ (And.intro hcnt1 ?_))))
                . intro st hst hb; cases hactor_cases C st hst with
                  | inl hs => rw [hs.2] at hb; exact hao.2.1 hs.1 hb
                  | inr ho => exact hzm.2.2.2.1 st ho.2 hb
                . intro A' src' refs' hm'' hz'; cases hmsgs_cases A' (Msg.app src' refs') hm'' with
                  | inl h2 => exact absurd hz (((happ_new src' refs' h2.2.symm).2.2 z hz').2.2.2.2.2.2 C src refs hold)
                  | inr h2 => exact hzm.2.2.2.2.2 A' src' refs' h2 hz'))
      msgs_info := fun C y z hm' => by
        cases hmsgs_cases C (Msg.info y z) hm' with
        | inl hnew =>
          have hC := hnew.1; subst C; have hi := hinfo_new y z hnew.2.symm
          exact And.intro (Or.elim hi.1 (fun h1 => Or.inl ((hdom target).2 h1)) Or.inr)
            (And.intro hi.2.1 (And.intro hi.2.2.1 (And.intro hi.2.2.2.1 (And.intro hi.2.2.2.2.1 hi.2.2.2.2.2.1))))
        | inr hold =>
          have hi := hinv.msgs_info C y z hold
          exact And.intro (Or.elim hi.1 (fun h1 => Or.inl ((hdom C).2 h1)) Or.inr)
            (And.intro (by simp only [cfg', LMem, List.mem_append]; exact Or.inr hi.2.1)
              (And.intro (by simp only [cfg', LMem, List.mem_append]; exact Or.inr hi.2.2.1) hi.2.2.2))
      msgs_release := fun B x n hm' => by
        cases hmsgs_cases B (Msg.release x n) hm' with
        | inl hnew =>
          have hB := hnew.1; subst B; have hr := hrel_new x n hnew.2.symm
          exact And.intro (Or.elim hr.1 (fun h1 => Or.inl ((hdom target).2 h1)) Or.inr)
            (And.intro hr.2.1 (And.intro hr.2.2.1 (And.intro hr.2.2.2.1 (And.intro hr.2.2.2.2.1
              (And.intro ((hdom x.owner).2 hr.2.2.2.2.2.1) hr.2.2.2.2.2.2.1)))))
        | inr hold =>
          have hr := hinv.msgs_release B x n hold; have hro := hrel_old B x n hold
          exact And.intro (Or.elim hr.1 (fun h1 => Or.inl ((hdom B).2 h1)) Or.inr)
            (And.intro (by simp only [cfg', LMem, List.mem_append]; exact Or.inr hr.2.1)
              (And.intro hr.2.2.1 (And.intro (hdeact_mono x hr.2.2.2.1) (And.intro hr.2.2.2.2.1
                (And.intro ((hdom x.owner).2 hr.2.2.2.2.2.1)
                  (by dsimp only [cfg']; rw [hro.2.2]; exact hr.2.2.2.2.2.2)))))) }
  refine
    { cfgInv := hinv'
      fresh_counts := fun w hnw => by
        have hnw0 : Not (LMem w cfg.createdRefs) :=
          fun hw => hnw (by simp only [LMem, List.mem_append]; exact Or.inr hw)
        exact And.intro (hfresh_s w hnw) (hfull.fresh_counts w hnw0).2
      unique_release := fun B w m hm' => by
        cases hmsgs_cases B (Msg.release w m) hm' with
        | inl hnew =>
          have hB := hnew.1; have heq := hnew.2; subst B; have hr := hrel_new w m heq.symm
          have hcnt1 : (cfg'.msgs target).count (Msg.release w m) = 1 := by
            dsimp only [cfg']; rw [fnUpdate_same, <- heq, List.count_cons_self]
            rw [List.count_eq_zero.2 (fun h => hr.2.2.2.2.2.2.2 target m h)]
          refine And.intro hcnt1 (fun B' m' hm'' => by cases hmsgs_cases B' (Msg.release w m') hm'' with
            | inl h2 => have heq' := Msg.release.inj (h2.2.trans heq.symm); exact And.intro h2.1 heq'.2
            | inr h2 => exact absurd h2 (hr.2.2.2.2.2.2.2 B' m'))
        | inr hold =>
          have hu := hfull.unique_release B w m hold; have hro := hrel_old B w m hold
          refine And.intro ?_ (fun B' m' hm'' => by cases hmsgs_cases B' (Msg.release w m') hm'' with
            | inl h2 => exact absurd h2.2.symm (hro.2.1 m')
            | inr h2 => exact hu.2 B' m' h2)
          by_cases hbt : B = target
          . subst B; dsimp only [cfg']; rw [fnUpdate_same, count_cons_ne _ (fun h => hro.1 rfl h.symm)]; exact hu.1
          . dsimp only [cfg']; rw [fnUpdate_ne _ hbt]; exact hu.1
      createdUsing_lifecycle := fun A st y z hA hyz => by
        have hc := hcu_life A st y z (hactor_cases A st hA) hyz
        refine And.intro ?_ (And.intro hc.2.1 (And.intro ?_
          (fun A' st' y' hA' hyz' => hc.2.2.2 A' st' y' (hactor_cases A' st' hA') hyz')))
        . intro st' hst' hcre; cases hactor_cases z.target st' hst' with
          | inl hs => exact hc.1 _ (by rw [hs.1]; exact hact) (hfc z (by rw [<- hs.2]; exact hcre))
          | inr ho => exact hc.1 st' ho.2 hcre
        . intro st' hst' hrelz; cases hactor_cases z.target st' hst' with
          | inl hs => rw [hs.2]; exact hfr_lift z (hc.2.2.1 _ (by rw [hs.1]; exact hact) hrelz)
          | inr ho => exact hc.2.2.1 st' ho.2 hrelz
      info_lifecycle := fun C y z hm' => by
        cases hmsgs_cases C (Msg.info y z) hm' with
        | inl hnew =>
          have hC := hnew.1; have heq := hnew.2; subst C; have hi := hinfo_new y z heq.symm
          have hcnt1 : (cfg'.msgs target).count (Msg.info y z) = 1 := by
            dsimp only [cfg']; rw [fnUpdate_same, <- heq, List.count_cons_self]
            rw [List.count_eq_zero.2 (fun h => hi.2.2.2.2.2.2.1 target y h)]
          refine And.intro hcnt1 (And.intro ?_ (And.intro ?_ ?_))
          . intro st' hst' hcre; cases hactor_cases z.target st' hst' with
            | inl hs => exact hi.2.2.2.2.2.2.2.1 _ (by rw [hs.1]; exact hact) (hfc z (by rw [<- hs.2]; exact hcre))
            | inr ho => exact hi.2.2.2.2.2.2.2.1 st' ho.2 hcre
          . intro st' hst' hrelz; cases hactor_cases z.target st' hst' with
            | inl hs => rw [hs.2]; exact hfr_lift z (hi.2.2.2.2.2.2.2.2 _ (by rw [hs.1]; exact hact) hrelz)
            | inr ho => exact hi.2.2.2.2.2.2.2.2 st' ho.2 hrelz
          . intro C' y' hm''; cases hmsgs_cases C' (Msg.info y' z) hm'' with
            | inl h2 => have heq' := Msg.info.inj (h2.2.trans heq.symm); exact And.intro h2.1 heq'.1
            | inr h2 => exact absurd h2 (hi.2.2.2.2.2.2.1 C' y')
        | inr hold =>
          have hl := hfull.info_lifecycle C y z hold; have hio := hinfo_old C y z hold
          have hcnt1 : (cfg'.msgs C).count (Msg.info y z) = 1 := by
            by_cases hct : C = target
            . subst C; dsimp only [cfg']; rw [fnUpdate_same, count_cons_ne _ (fun h => hio.1 rfl h.symm)]; exact hl.1
            . dsimp only [cfg']; rw [fnUpdate_ne _ hct]; exact hl.1
          refine And.intro hcnt1 (And.intro ?_ (And.intro ?_ ?_))
          . intro st' hst' hcre; cases hactor_cases z.target st' hst' with
            | inl hs => exact hl.2.1 _ (by rw [hs.1]; exact hact) (hfc z (by rw [<- hs.2]; exact hcre))
            | inr ho => exact hl.2.1 st' ho.2 hcre
          . intro st' hst' hrelz; cases hactor_cases z.target st' hst' with
            | inl hs => rw [hs.2]; exact hfr_lift z (hl.2.2.1 _ (by rw [hs.1]; exact hact) hrelz)
            | inr ho => exact hl.2.2.1 st' ho.2 hrelz
          . intro C' y' hm''; cases hmsgs_cases C' (Msg.info y' z) hm'' with
            | inl h2 => exact absurd h2.2.symm (hio.2 y')
            | inr h2 => exact hl.2.2.2 C' y' h2
      pending_has_app := fun w stA hw hnd hA hna => by
        refine hpend w hw hnd ((hdom w.owner).1 (by rw [hA]; rfl)) (fun hs => ?_) (fun hne st hst => ?_)
        . cases hactor_cases w.owner stA hA with
          | inl h1 => rw [<- h1.2]; exact hna
          | inr h2 => exact absurd hs h2.1
        . cases hactor_cases w.owner stA hA with
          | inl h1 => exact absurd h1.1 hne
          | inr h2 => rw [h2.2] at hst; rw [<- Option.some.inj hst]; exact hna
      deact_unrel_has_release := fun w hd hr ht => hdeact_has_rel w hd hr ((hdom w.target).1 ht) }

/-- `Send` transition preserves `FullCfgInv`. -/
theorem send_preserves_fullCfgInv {cfg : Config} {x : Refob} {ys : List Refob}
    {zToks : List Token} {sender target : ActorId} {cs : List ActorId} {Phi : KnowledgeSet}
    (hfull : FullCfgInv cfg)
    (hact : cfg.actors sender = some (ActorState.mk ActorMode.busy Phi))
    (hxo : x.owner = sender) (hxt : x.target = target) (hxact : Derives Phi (Fact.active x))
    (hlen1 : ys.length = zToks.length) (hlen2 : zToks.length = cs.length) (hnodup : zToks.Nodup)
    (hfresh : forall t, LMem t zToks -> Not (LMem t (cfg.createdRefs.map Refob.tok)))
    (hp : forall p, LMem p (ys.zip cs) ->
      p.1.owner = sender /\ p.1.target = p.2 /\ Derives Phi (Fact.active p.1)) :
    FullCfgInv (sendCfg cfg x ys zToks sender target cs Phi) := by
  have hinv := hfull.cfgInv
  let zs : List Refob := (zToks.zip cs).map (fun tc => Refob.mk tc.1 target tc.2)
  let psi : List Fact := (ys.zip zs).map (fun yz => Fact.createdUsing yz.1 yz.2)
  let phi' : KnowledgeSet := psi ++ incSent x Phi
  have hzs_nd : zs.Nodup := by
    have hnd_gen : forall (ts : List Token) (cs0 : List ActorId), ts.Nodup ->
        ((ts.zip cs0).map (fun tc => Refob.mk tc.1 target tc.2)).Nodup := by
      intro ts; induction ts with
      | nil => intro cs0 _; simp
      | cons t ts' ih =>
        intro cs0 hnt; cases cs0 with
        | nil => simp
        | cons c cs' =>
          rw [List.nodup_cons] at hnt
          simp only [List.zip_cons_cons, List.map_cons, List.nodup_cons]
          refine And.intro ?_ (ih cs' hnt.2)
          intro hm; rw [List.mem_map] at hm; cases hm with | intro p hp =>
          exact hnt.1 (by rw [<- (Refob.mk.inj hp.2).1]; exact (List.of_mem_zip hp.1).1)
    exact hnd_gen zToks cs hnodup
  have hzs_fresh : forall z, LMem z zs -> Not (LMem z cfg.createdRefs) := fun z hz hcre => by
    have hzt := zip_refob_mem_toks hlen2 hz
    exact hfresh z.tok hzt.1 (List.mem_map.2 (Exists.intro z (And.intro hcre rfl)))
  have hzs_tok : forall a b, LMem a zs -> LMem b (zs ++ cfg.createdRefs) -> a.tok = b.tok -> a = b := by
    intro a b ha hb htok; simp only [LMem, List.mem_append] at hb; cases hb with
    | inl hbz => exact zip_refob_tok_inj hlen2 hnodup ha hbz htok
    | inr hbo =>
      exact absurd htok.symm
        (tok_not_mem_createdRefs_of_not_map (hfresh a.tok (zip_refob_mem_toks hlen2 ha).1) hbo)
  have hx_info := hinv.facts_active sender _ x hact hxact
  have hx_nr : Not (LMem x cfg.releasedRefs) := fun hr => hx_info.2.1 (hinv.rel_subset_deact x hr)
  have hfuncS := hinv.func_sent sender _ hact
  have hpsi_cu : forall f, LMem f psi -> Exists fun y => Exists fun z => f = Fact.createdUsing y z := fun f hf => by
    simp only [psi, LMem, List.mem_map] at hf; cases hf with | intro yz hyz =>
    exact Exists.intro yz.1 (Exists.intro yz.2 hyz.2.symm)
  have hpsi_uniq : forall y1 y2 z, LMem (Fact.createdUsing y1 z) psi ->
      LMem (Fact.createdUsing y2 z) psi -> y1 = y2 := fun y1 y2 z h1 h2 => by
    simp only [psi, LMem, List.mem_map] at h1 h2
    cases h1 with | intro p1 hp1 => cases h2 with | intro p2 hp2 =>
    have he1 := Fact.createdUsing.inj hp1.2; have he2 := Fact.createdUsing.inj hp2.2
    have h1' : LMem (y1, z) (ys.zip zs) := by rw [<- he1.1, <- he1.2]; exact hp1.1
    have h2' : LMem (y2, z) (ys.zip zs) := by rw [<- he2.1, <- he2.2]; exact hp2.1
    exact zip_fst_unique_of_nodup_snd hzs_nd h1' h2'
  have hphi'_ns : forall f, (forall n, Not (f = Fact.sent x n)) ->
      (forall y z, Not (f = Fact.createdUsing y z)) -> (LMem f phi' <-> LMem f Phi) := by
    intro f hns hncu; simp only [phi', LMem, List.mem_append]; exact Iff.intro
      (fun h => Or.elim h
        (fun hl => by cases hpsi_cu f hl with | intro a ha => cases ha with | intro b hb => exact absurd hb (hncu a b))
        (fun hr => (mem_incSent_non_sent hfuncS hns).1 hr))
      (fun h => Or.inr ((mem_incSent_non_sent hfuncS hns).2 h))
  have hsome_s : (cfg.actors sender).isSome = true := by rw [hact]; rfl
  have htarget_ep : (cfg.actors target).isSome = true \/ LMem target cfg.chi := by
    rw [<- hxt]; exact (hinv.refs_endpoints x hx_info.1).2
  have hcs_ep : forall c, LMem c cs -> (cfg.actors c).isSome = true \/ LMem c cfg.chi := by
    intro c hc; cases mem_zip_snd_of_eq_len (hlen1.trans hlen2) hc with | intro y hy =>
    have hyc := hp (y, c) hy
    have hyt : y.target = c := hyc.2.1
    rw [<- hyt]; exact (hinv.refs_endpoints y (hinv.facts_active sender _ y hact hyc.2.2).1).2
  refine internal_cons_preserves_fullCfgInv hfull hact (Msg.app (some x) zs) zs cfg.deactivatedRefs
    (msAdd cfg.sentCnt x) ?_ hzs_tok hzs_fresh (fun _ h => h) (fun _ h _ => h)
    (fun w hw => And.intro (List.mem_append.2 (Or.inr (hinv.deact_subset w hw)))
      (hinv.deact_internal_owner w hw))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  . intro w hw; have hzt := zip_refob_mem_toks hlen2 hw
    have hown : (cfg.actors w.owner).isSome = true \/ LMem w.owner cfg.chi := by rw [hzt.2.1]; exact htarget_ep
    have htgt : (cfg.actors w.target).isSome = true \/ LMem w.target cfg.chi := hcs_ep w.target hzt.2.2
    exact And.intro hown htgt
  . intro w hw; have h0 := hinv.facts_active sender _ w hact
      ((hphi'_ns _ (fun _ h => by cases h) (fun _ _ h => by cases h)).1 hw)
    exact And.intro (List.mem_append.2 (Or.inr h0.1)) h0.2
  . intro w hw; exact (hphi'_ns _ (fun _ h => by cases h) (fun _ _ h => by cases h)).1 hw
  . intro w hw; exact (hphi'_ns _ (fun _ h => by cases h) (fun _ _ h => by cases h)).1 hw
  . intro w hw; exact (hphi'_ns _ (fun _ h => by cases h) (fun _ _ h => by cases h)).2 hw
  . intro y z hyz; simp only [LMem, List.mem_append] at hyz; cases hyz with
    | inl hl =>
      have hm := mem_zip_createdUsing_spec hlen1 hlen2 hl
      cases hm with | intro c hc =>
      have hyp := hp (y, c) hc.1
      have hy0 := hinv.facts_active sender _ y hact hyp.2.2
      have hz_t := zip_refob_mem_toks hlen2 hc.2.1
      refine And.intro (List.mem_append.2 (Or.inr hy0.1)) (And.intro (List.mem_append.2 (Or.inl hc.2.1))
        (And.intro hyp.1 (And.intro ?_ ?_)))
      . rw [hyp.2.1, hc.2.2]
      . exact (hphi'_ns _ (fun _ h => by cases h) (fun _ _ h => by cases h)).2 hyp.2.2
    | inr hr =>
      have hr0 := (mem_incSent_non_sent hfuncS (fun _ h => by cases h)).1 hr
      have h0 := hinv.facts_createdUsing sender _ y z hact hr0
      refine And.intro (List.mem_append.2 (Or.inr h0.1)) (And.intro (List.mem_append.2 (Or.inr h0.2.1))
        (And.intro h0.2.2.1 (And.intro h0.2.2.2.1
          ((hphi'_ns _ (fun _ h => by cases h) (fun _ _ h => by cases h)).2 h0.2.2.2.2))))
  . intro w n hw; simp only [LMem, List.mem_append] at hw
    have hw' : LMem (Fact.sent w n) (incSent x Phi) := Or.elim hw (fun hl => by
      cases hpsi_cu _ hl with | intro _ h1 => cases h1 with | intro _ h2 => cases h2) id
    rw [mem_incSent_iff hfuncS] at hw'; by_cases hwx : w = x
    . subst hwx; refine And.intro (List.mem_append.2 (Or.inr hx_info.1)) (And.intro hxo ?_)
      exact (hphi'_ns _ (fun _ h => by cases h) (fun _ _ h => by cases h)).2 hxact
    . have h0 := hinv.facts_sent sender _ w n hact (hw'.2 (fun _ heq => hwx (Fact.sent.inj heq).1))
      refine And.intro (List.mem_append.2 (Or.inr h0.1)) (And.intro h0.2.1
        ((hphi'_ns _ (fun _ h => by cases h) (fun _ _ h => by cases h)).2 h0.2.2))
  . intro w n1 n2 h1 h2; simp only [LMem, List.mem_append] at h1 h2
    have h1' : LMem (Fact.sent w n1) (incSent x Phi) := Or.elim h1 (fun hl => by
      cases hpsi_cu _ hl with | intro _ h => cases h with | intro _ h0 => cases h0) id
    have h2' : LMem (Fact.sent w n2) (incSent x Phi) := Or.elim h2 (fun hl => by
      cases hpsi_cu _ hl with | intro _ h => cases h with | intro _ h0 => cases h0) id
    exact incSent_functionalSent hfuncS w n1 n2 h1' h2'
  . intro w n; exact hphi'_ns _ (fun _ h => by cases h) (fun _ _ h => by cases h)
  . intro w hw; exact hinv.no_stored_unrel sender _ w hact
      ((hphi'_ns _ (fun _ h => by cases h) (fun _ _ h => by cases h)).1 hw)
  . intro w hc ho hd n; change Derives (psi ++ incSent x Phi) (Fact.sent w n) <-> n = msAdd cfg.sentCnt x w
    rw [derives_sent_append_createdUsing hpsi_cu]
    simp only [LMem, List.mem_append] at hc; cases hc with
    | inl hwz =>
      have hnw := hzs_fresh w hwz; have hne : Not (w = x) := fun heq => by rw [heq] at hnw; exact hnw hx_info.1
      have hder0 := (derives_sent_zero_of_no_mem (fun m hm => hnw (hinv.facts_sent sender _ w m hact hm).1) 0).2 rfl
      have hinc := @derives_sent_of_incSent x w Phi hfuncS 0 hder0 n
      dsimp only [msAdd]; simp only [hne, ite_false] at hinc
      simp only [hne, ite_false, (hfull.fresh_counts w hnw).1]; exact hinc
    | inr hwo =>
      have hcnt := (hinv.sent_eq_cnt sender _ w hact hwo ho hd (cfg.sentCnt w)).2 rfl
      exact @derives_sent_of_incSent x w Phi hfuncS (cfg.sentCnt w) hcnt n
  . intro A w has _ ho _; have hne : Not (w = x) := fun h => by rw [h, hxo] at ho; exact has ho.symm
    dsimp only [msAdd]; simp only [hne, ite_false]
  . intro A w has hwz ho _
    have hnw := hzs_fresh w hwz; have hne : Not (w = x) := fun h => by rw [h] at hnw; exact hnw hx_info.1
    dsimp only [msAdd]; simp only [hne, ite_false, (hfull.fresh_counts w hnw).1]
  . intro w hnw; have hnw0 : Not (LMem w cfg.createdRefs) := fun h => hnw (List.mem_append.2 (Or.inr h))
    have hne : Not (w = x) := fun h => by rw [h] at hnw0; exact hnw0 hx_info.1
    dsimp only [msAdd]; simp only [hne, ite_false, (hfull.fresh_counts w hnw0).1]
  . intro w hc ho ht; simp only [LMem, List.mem_append] at hc; cases hc with
    | inl hwz =>
      have hnw := hzs_fresh w hwz; have hne : Not (w = x) := fun h => by rw [h] at hnw; exact hnw hx_info.1
      have hcnt := hfull.fresh_counts w hnw; have hbal0 := countAlong_fresh_eq_zero hinv hnw w.target
      dsimp only [msAdd]; simp only [hne, ite_false, hcnt.1, hcnt.2]
      by_cases hwt : w.target = target
      . rw [hwt, fnUpdate_same, countAlong_cons]
        have hf : isAppOrInfoAlongB w (Msg.app (some x) zs) = false := by
          simp [isAppOrInfoAlongB, beq_false_of_ne (fun h => hne h.symm)]
        rw [hf]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; rw [<- hwt, hbal0]
      . rw [fnUpdate_ne _ hwt, hbal0]
    | inr hwo =>
      have hbal := hinv.count_balance w hwo ho ht; dsimp only [msAdd]; by_cases hwx : w = x
      . subst hwx; rw [hxt] at hbal; rw [hxt, fnUpdate_same, countAlong_cons]; simp only [ite_true]
        have ht1 : isAppOrInfoAlongB w (Msg.app (some w) zs) = true := by simp [isAppOrInfoAlongB]
        rw [ht1]; simp only [ite_true]; omega
      . simp only [hwx, ite_false]; by_cases hwt : w.target = target
        . rw [hwt] at hbal; rw [hwt, fnUpdate_same, countAlong_cons]
          have hf : isAppOrInfoAlongB w (Msg.app (some x) zs) = false := by
            simp [isAppOrInfoAlongB, beq_false_of_ne (fun h => hwx h.symm)]
          rw [hf]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; omega
        . rw [fnUpdate_ne _ hwt]; exact hbal
  . intro s rs hm; have heq := Msg.app.inj hm.symm; rw [heq.1, heq.2]
    refine And.intro htarget_ep (And.intro (And.intro (List.mem_append.2 (Or.inr hx_info.1))
      (And.intro hx_nr hxt)) (fun z hz => ?_))
    have hnz := hzs_fresh z hz
    refine And.intro (List.mem_append.2 (Or.inl hz)) (And.intro (zip_refob_mem_toks hlen2 hz).2.1
      (And.intro (fun hd => hnz (hinv.deact_subset z hd))
        (And.intro (fun _ ha => hnz (hinv.facts_active sender _ z hact
          ((hphi'_ns _ (fun _ h => by cases h) (fun _ _ h => by cases h)).1 ha)).1)
          (And.intro (fun _ st hst ha => hnz (hinv.facts_active target st z hst ha).1)
            (And.intro (fun hm0 => hnz ((hinv.msgs_app target (some x) zs hm0).2.2 z hz).1)
              (fun A' s' rs' hm' hz' => hnz ((hinv.msgs_app A' s' rs' hm').2.2 z hz').1))))))
  . intro C s rs z hm hz; have hzm := (hinv.msgs_app C s rs hm).2.2 z hz
    refine And.intro hzm.2.2.1 (And.intro (fun hcs ha => hzm.2.2.2.1 _ (by rw [hcs]; exact hact)
      ((hphi'_ns _ (fun _ h => by cases h) (fun _ _ h => by cases h)).1 ha)) (fun heq => by
        rw [(Msg.app.inj heq).2] at hz; exact hzs_fresh z hz hzm.1))
  . intro _ _ h; cases h
  . intro C a b hm; exact And.intro (fun _ h => by cases h) (fun _ h => by cases h)
  . intro _ _ h; cases h
  . intro B w m hm; have hr := hinv.msgs_release B w m hm
    have hne : Not (w = x) := fun h => by rw [h] at hr; exact hx_info.2.1 hr.2.2.2.1
    refine And.intro (fun _ h => by cases h) (And.intro (fun _ h => by cases h) ?_)
    dsimp only [msAdd]; simp only [hne, ite_false]
  . intro A st y z hA hyz
    have hcu : (A = sender /\ LMem (Fact.createdUsing y z) psi) \/
        (Exists fun st0 => cfg.actors A = some st0 /\ LMem (Fact.createdUsing y z) st0.ks) := by
      cases hA with
      | inl hs => rw [hs.2] at hyz; simp only [LMem, List.mem_append] at hyz; cases hyz with
        | inl hpsi => exact Or.inl (And.intro hs.1 hpsi)
        | inr hold => exact Or.inr (Exists.intro _ (And.intro (by rw [hs.1]; exact hact)
            ((mem_incSent_non_sent hfuncS (fun _ h => by cases h)).1 hold)))
      | inr ho => exact Or.inr (Exists.intro st (And.intro ho.2 hyz))
    have hmsgs_nf : forall C a b,
        LMem (Msg.info a b) (fnUpdate cfg.msgs target (Msg.app (some x) zs :: cfg.msgs target) C) ->
        LMem (Msg.info a b) (cfg.msgs C) := by
      intro C a b hm'; by_cases hct : C = target
      . subst C; rw [fnUpdate_same] at hm'; cases hm' with | tail _ ht => exact ht
      . rw [fnUpdate_ne _ hct] at hm'; exact hm'
    cases hcu with
    | inl hnew =>
      have hzm : LMem z zs := by cases mem_zip_createdUsing_spec hlen1 hlen2 hnew.2 with | intro _ hc => exact hc.2.1
      have hnz := hzs_fresh z hzm
      refine And.intro (fun st' hst' hc => hnz (hinv.facts_created z.target st' z hst' hc).1)
        (And.intro (fun C y' hm' => hnz (hinv.msgs_info C y' z (hmsgs_nf C y' z hm')).2.2.1)
          (And.intro (fun _ _ hr => absurd (hinv.rel_subset_deact z hr) (fun hd => hnz (hinv.deact_subset z hd)))
            (fun A' st' y' hA' hyz' => by cases hA' with
              | inl hs => rw [hs.2] at hyz'; simp only [LMem, List.mem_append] at hyz'; cases hyz' with
                | inl hpsi' => exact And.intro (hs.1.trans hnew.1.symm) (hpsi_uniq y' y z hpsi' hnew.2)
                | inr hold' => exact absurd (hinv.facts_createdUsing sender _ y' z hact
                    ((mem_incSent_non_sent hfuncS (fun _ h => by cases h)).1 hold')).2.1 hnz
              | inr ho => exact absurd (hinv.facts_createdUsing A' st' y' z ho.2 hyz').2.1 hnz)))
    | inr hold =>
      cases hold with | intro st0 hst0 =>
      have hl := hfull.createdUsing_lifecycle A st0 y z hst0.1 hst0.2
      have hzc := (hinv.facts_createdUsing A st0 y z hst0.1 hst0.2).2.1
      refine And.intro hl.1 (And.intro (fun C y' hm' => hl.2.1 C y' (hmsgs_nf C y' z hm'))
        (And.intro hl.2.2.1 (fun A' st' y' hA' hyz' => by cases hA' with
          | inl hs => rw [hs.2] at hyz'; simp only [LMem, List.mem_append] at hyz'; cases hyz' with
            | inl hpsi' =>
              have hzm : LMem z zs := by
                cases mem_zip_createdUsing_spec hlen1 hlen2 hpsi' with | intro _ hc => exact hc.2.1
              exact absurd hzc (hzs_fresh z hzm)
            | inr hold' =>
              exact hl.2.2.2 A' _ y' (by rw [hs.1]; exact hact)
                ((mem_incSent_non_sent hfuncS (fun _ h => by cases h)).1 hold')
          | inr ho => exact hl.2.2.2 A' st' y' ho.2 hyz')))
  . intro w hw hnd ho hna1 hna2; simp only [LMem, List.mem_append] at hw; cases hw with
    | inl hwz =>
      refine Exists.intro (some x) (Exists.intro zs (And.intro ?_ hwz))
      rw [(zip_refob_mem_toks hlen2 hwz).2.1, fnUpdate_same]; exact List.Mem.head _
    | inr hwo =>
      have hna0 : Exists fun st0 => cfg.actors w.owner = some st0 /\ Not (LMem (Fact.active w) st0.ks) := by
        by_cases hws : w.owner = sender
        . exact Exists.intro _ (And.intro (by rw [hws]; exact hact) (fun ha => hna1 hws
            ((hphi'_ns _ (fun _ h => by cases h) (fun _ _ h => by cases h)).2 ha)))
        . cases hst : cfg.actors w.owner with
          | none => simp [hst] at ho
          | some st0 => exact Exists.intro st0 (And.intro rfl (hna2 hws st0 hst))
      cases hna0 with | intro st0 hst0 =>
      cases hfull.pending_has_app w st0 hwo hnd hst0.1 hst0.2 with | intro s hs => cases hs with | intro rs hrs =>
      refine Exists.intro s (Exists.intro rs (And.intro ?_ hrs.2))
      by_cases hwt : w.owner = target
      . rw [hwt, fnUpdate_same]; exact List.Mem.tail _ (by rw [<- hwt]; exact hrs.1)
      . rw [fnUpdate_ne _ hwt]; exact hrs.1
  . intro w hd hr ht; cases hfull.deact_unrel_has_release w hd hr ht with | intro n hn =>
    refine Exists.intro n ?_
    by_cases hwt : w.target = target
    . rw [hwt, fnUpdate_same]; exact List.Mem.tail _ (by rw [<- hwt]; exact hn)
    . rw [fnUpdate_ne _ hwt]; exact hn

/-- `SendInfo` transition preserves `FullCfgInv`. -/
theorem sendInfo_preserves_fullCfgInv {cfg : Config} (hfull : FullCfgInv cfg)
    {y z : Refob} {sender target : ActorId} {Phi : KnowledgeSet}
    (hact : cfg.actors sender = some (ActorState.mk ActorMode.busy Phi))
    (hyo : y.owner = sender) (hyt : y.target = target) (hzt : z.target = target)
    (hcu : LMem (Fact.createdUsing y z) Phi) :
    FullCfgInv (sendInfoCfg cfg y z sender target Phi) := by
  have hinv := hfull.cfgInv; have hcu_info := hinv.facts_createdUsing sender _ y z hact hcu
  have hy_act := hinv.facts_active sender _ y hact hcu_info.2.2.2.2
  have hy_nr : Not (LMem y cfg.releasedRefs) := fun hr => hy_act.2.1 (hinv.rel_subset_deact y hr)
  have hcul := hfull.createdUsing_lifecycle sender _ y z hact hcu
  have hfuncS_st : FunctionalSent (stripCreatedUsing y z Phi) := fun w n1 n2 h1 h2 =>
    hinv.func_sent sender _ hact w n1 n2 (mem_stripCreatedUsing_iff.1 h1).1 (mem_stripCreatedUsing_iff.1 h2).1
  have hphi'_ns : forall f, (forall n, Not (f = Fact.sent y n)) -> Not (f = Fact.createdUsing y z) ->
      (LMem f (incSent y (stripCreatedUsing y z Phi)) <-> LMem f Phi) := fun f hns hncu =>
    (mem_incSent_non_sent hfuncS_st hns).trans
      (Iff.intro (fun h => (mem_stripCreatedUsing_iff.1 h).1) (fun h => mem_stripCreatedUsing_iff.2 (And.intro h hncu)))
  have hmsgs_nf : forall C a b, LMem (Msg.info a b) (cfg.msgs C) -> Not (b = z) := fun C a b hm hbz => by
    subst hbz; exact hcul.2.1 C a hm
  refine internal_cons_preserves_fullCfgInv hfull hact (Msg.info y z) [] cfg.deactivatedRefs
    (msAdd cfg.sentCnt y) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => h) (fun _ h _ => h) (fun w hw => And.intro (hinv.deact_subset w hw) (hinv.deact_internal_owner w hw))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ h => by cases h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  . intro w hw; exact hinv.facts_active sender _ w hact
      ((hphi'_ns _ (fun _ h => by cases h) (fun h => by cases h)).1 hw)
  . intro w hw; exact (hphi'_ns _ (fun _ h => by cases h) (fun h => by cases h)).1 hw
  . intro w hw; exact (hphi'_ns _ (fun _ h => by cases h) (fun h => by cases h)).1 hw
  . intro w hw; exact (hphi'_ns _ (fun _ h => by cases h) (fun h => by cases h)).2 hw
  . intro a b hab
    have h0 := hinv.facts_createdUsing sender _ a b hact
      (mem_stripCreatedUsing_iff.1 ((mem_incSent_non_sent hfuncS_st (fun _ h => by cases h)).1 hab)).1
    exact And.intro h0.1 (And.intro h0.2.1 (And.intro h0.2.2.1 (And.intro h0.2.2.2.1
      ((hphi'_ns _ (fun _ h => by cases h) (fun h => by cases h)).2 h0.2.2.2.2))))
  . intro w n hw; rw [mem_incSent_iff hfuncS_st] at hw; by_cases hwy : w = y
    . subst hwy; refine And.intro hcu_info.1 (And.intro hyo ?_)
      exact (hphi'_ns _ (fun _ h => by cases h) (fun h => by cases h)).2 hcu_info.2.2.2.2
    . have h0 := hinv.facts_sent sender _ w n hact
        (mem_stripCreatedUsing_iff.1 (hw.2 (fun _ h => hwy (Fact.sent.inj h).1))).1
      exact And.intro h0.1 (And.intro h0.2.1 ((hphi'_ns _ (fun _ h => by cases h) (fun h => by cases h)).2 h0.2.2))
  . exact incSent_functionalSent hfuncS_st
  . intro w n; exact hphi'_ns _ (fun _ h => by cases h) (fun h => by cases h)
  . intro w hw; exact hinv.no_stored_unrel sender _ w hact
      ((hphi'_ns _ (fun _ h => by cases h) (fun h => by cases h)).1 hw)
  . intro w hc ho hd n
    have hst : Derives (stripCreatedUsing y z Phi) (Fact.sent w (cfg.sentCnt w)) :=
      (derives_sent_eq_of_mem_iff (fun m => Iff.intro (fun h => (mem_stripCreatedUsing_iff.1 h).1)
        (fun h => mem_stripCreatedUsing_iff.2 (And.intro h (fun h0 => by cases h0)))) _).2
        ((hinv.sent_eq_cnt sender _ w hact hc ho hd (cfg.sentCnt w)).2 rfl)
    exact @derives_sent_of_incSent y w (stripCreatedUsing y z Phi) hfuncS_st (cfg.sentCnt w) hst n
  . intro A w has _ ho _; have hne : Not (w = y) := fun h => by rw [h, hyo] at ho; exact has ho.symm
    dsimp only [msAdd]; simp only [hne, ite_false]
  . intro w hnw; have hne : Not (w = y) := fun h => by rw [h] at hnw; exact hnw hcu_info.1
    dsimp only [msAdd]; simp only [hne, ite_false, (hfull.fresh_counts w hnw).1]
  . intro w hc ho ht; have hbal := hinv.count_balance w hc ho ht; dsimp only [msAdd]
    by_cases hwy : w = y
    . subst hwy; rw [hyt] at hbal; rw [hyt, fnUpdate_same, countAlong_cons]; simp only [ite_true]
      have ht1 : isAppOrInfoAlongB w (Msg.info w z) = true := by simp [isAppOrInfoAlongB]
      rw [ht1]; simp only [ite_true]; omega
    . simp only [hwy, ite_false]; by_cases hwt : w.target = target
      . rw [hwt] at hbal; rw [hwt, fnUpdate_same, countAlong_cons]
        have hf : isAppOrInfoAlongB w (Msg.info y z) = false := by
          simp [isAppOrInfoAlongB, beq_false_of_ne (fun h => hwy h.symm)]
        rw [hf]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; omega
      . rw [fnUpdate_ne _ hwt]; exact hbal
  . intro _ _ h; cases h
  . intro C s rs w hm hw; have hzm := (hinv.msgs_app C s rs hm).2.2 w hw
    exact And.intro hzm.2.2.1 (And.intro (fun hcs ha => hzm.2.2.2.1 _ (by rw [hcs]; exact hact)
      ((hphi'_ns _ (fun _ h => by cases h) (fun h => by cases h)).1 ha)) (fun h => by cases h))
  . intro a b hm; have heq := Msg.info.inj hm.symm; rw [heq.1, heq.2]
    have htep : (cfg.actors target).isSome = true \/ LMem target cfg.chi := by
      rw [<- hyt]; exact (hinv.refs_endpoints y hcu_info.1).2
    refine And.intro htep (And.intro hcu_info.1 (And.intro hcu_info.2.1 (And.intro hyt
      (And.intro hzt (And.intro hy_nr (And.intro hcul.2.1 (And.intro hcul.1 hcul.2.2.1)))))))
  . intro C a b hm; have hnb := hmsgs_nf C a b hm
    exact And.intro (fun _ h => hnb (Msg.info.inj h).2) (fun _ h => hnb (Msg.info.inj h).2.symm)
  . intro _ _ h; cases h
  . intro B w m hm; have hr := hinv.msgs_release B w m hm
    have hne : Not (w = y) := fun h => by rw [h] at hr; exact hy_act.2.1 hr.2.2.2.1
    refine And.intro (fun _ h => by cases h) (And.intro (fun _ h => by cases h) ?_)
    dsimp only [msAdd]; simp only [hne, ite_false]
  . intro A st a b hA hab
    have hne : Not (a = y /\ b = z) \/ Not (A = sender) := by cases hA with
      | inl hs =>
        rw [hs.2] at hab
        have h := (mem_stripCreatedUsing_iff.1 ((mem_incSent_non_sent hfuncS_st (fun _ h => by cases h)).1 hab)).2
        exact Or.inl (fun hp => h (by rw [hp.1, hp.2]))
      | inr ho => exact Or.inr ho.1
    have h0 : Exists fun st0 => cfg.actors A = some st0 /\ LMem (Fact.createdUsing a b) st0.ks := by
      cases hA with
      | inl hs => rw [hs.2] at hab; exact Exists.intro _ (And.intro (by rw [hs.1]; exact hact)
          (mem_stripCreatedUsing_iff.1 ((mem_incSent_non_sent hfuncS_st (fun _ h => by cases h)).1 hab)).1)
      | inr ho => exact Exists.intro st (And.intro ho.2 hab)
    cases h0 with | intro st0 hst0 =>
    have hl := hfull.createdUsing_lifecycle A st0 a b hst0.1 hst0.2
    have hbz : Not (b = z) := fun heq => by
      subst heq; have he := hl.2.2.2 sender _ y hact hcu
      cases hne with | inl h1 => exact h1 (And.intro he.2.symm rfl) | inr h2 => exact h2 he.1.symm
    refine And.intro hl.1 (And.intro (fun C y' hm' => ?_) (And.intro hl.2.2.1 (fun A' st' a' hA' hab' => by
      cases hA' with
      | inl hs =>
        rw [hs.2] at hab'; exact hl.2.2.2 A' _ a' (by rw [hs.1]; exact hact)
          (mem_stripCreatedUsing_iff.1 ((mem_incSent_non_sent hfuncS_st (fun _ h => by cases h)).1 hab')).1
      | inr ho => exact hl.2.2.2 A' st' a' ho.2 hab')))
    by_cases hct : C = target
    . subst C; rw [fnUpdate_same] at hm'; cases hm' with
      | head => exact absurd rfl hbz
      | tail _ ht => exact hl.2.1 target y' ht
    . rw [fnUpdate_ne _ hct] at hm'; exact hl.2.1 C y' hm'
  . intro w hw hnd ho hna1 hna2
    have hna0 : Exists fun st0 => cfg.actors w.owner = some st0 /\ Not (LMem (Fact.active w) st0.ks) := by
      by_cases hws : w.owner = sender
      . exact Exists.intro _ (And.intro (by rw [hws]; exact hact) (fun ha => hna1 hws
          ((hphi'_ns _ (fun _ h => by cases h) (fun h => by cases h)).2 ha)))
      . cases hst : cfg.actors w.owner with
        | none => simp [hst] at ho
        | some st0 => exact Exists.intro st0 (And.intro rfl (hna2 hws st0 hst))
    cases hna0 with | intro st0 hst0 =>
    cases hfull.pending_has_app w st0 hw hnd hst0.1 hst0.2 with | intro s hs => cases hs with | intro rs hrs =>
    refine Exists.intro s (Exists.intro rs (And.intro ?_ hrs.2))
    by_cases hwt : w.owner = target
    . rw [hwt, fnUpdate_same]; exact List.Mem.tail _ (by rw [<- hwt]; exact hrs.1)
    . rw [fnUpdate_ne _ hwt]; exact hrs.1
  . intro w hd hr ht; cases hfull.deact_unrel_has_release w hd hr ht with | intro n hn =>
    refine Exists.intro n ?_
    by_cases hwt : w.target = target
    . rw [hwt, fnUpdate_same]; exact List.Mem.tail _ (by rw [<- hwt]; exact hn)
    . rw [fnUpdate_ne _ hwt]; exact hn

/-- `SendRelease` transition preserves `FullCfgInv`. -/
theorem sendRelease_preserves_fullCfgInv {cfg : Config} (hfull : FullCfgInv cfg)
    {x : Refob} {sender target : ActorId} {n : Nat} {Phi : KnowledgeSet}
    (hact : cfg.actors sender = some (ActorState.mk ActorMode.busy Phi))
    (hxo : x.owner = sender) (hxt : x.target = target)
    (hxact : LMem (Fact.active x) Phi) (hxsent : Derives Phi (Fact.sent x n))
    (hnocu : forall y, Not (LMem (Fact.createdUsing x y) Phi)) :
    FullCfgInv (sendReleaseCfg cfg x sender target n Phi) := by
  have hinv := hfull.cfgInv; have hx_info := hinv.facts_active sender _ x hact hxact
  have hx_nr : Not (LMem x cfg.releasedRefs) := fun hr => hx_info.2.1 (hinv.rel_subset_deact x hr)
  have hn_eq : n = cfg.sentCnt x := (hinv.sent_eq_cnt sender _ x hact hx_info.1 hxo hx_info.2.1 n).1 hxsent
  have hno_rel : forall B m, Not (LMem (Msg.release x m) (cfg.msgs B)) := fun B m hm =>
    hx_info.2.1 (hinv.msgs_release B x m hm).2.2.2.1
  have hphi'_ns : forall f, Not (f = Fact.active x) -> (forall m, Not (f = Fact.sent x m)) ->
      (LMem f (stripActiveAndSent x Phi) <-> LMem f Phi) := fun f hna hns =>
    mem_stripActiveAndSent_iff.trans (Iff.intro (fun h => h.1) (fun h => And.intro h (And.intro hna hns)))
  refine internal_cons_preserves_fullCfgInv hfull hact (Msg.release x n) [] (x :: cfg.deactivatedRefs) cfg.sentCnt
    (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => List.Mem.tail _ h)
    (fun w hw hne => by cases hw with | head => exact absurd hxo hne | tail _ ht => exact ht)
    (fun w hw => by cases hw with
      | head => exact And.intro hx_info.1 (by rw [hxo, hact]; rfl)
      | tail _ ht => exact And.intro (hinv.deact_subset w ht) (hinv.deact_internal_owner w ht))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ h => by cases h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  . intro w hw; rw [mem_stripActiveAndSent_iff] at hw
    have h0 := hinv.facts_active sender _ w hact hw.1
    have hne : Not (w = x) := fun h => hw.2.1 (by rw [h])
    exact And.intro h0.1 (And.intro
      (fun hd => by cases hd with | head => exact hne rfl | tail _ ht => exact h0.2.1 ht) h0.2.2)
  . intro w hw; exact (hphi'_ns _ (fun h => by cases h) (fun _ h => by cases h)).1 hw
  . intro w hw; exact (hphi'_ns _ (fun h => by cases h) (fun _ h => by cases h)).1 hw
  . intro w hw; exact (hphi'_ns _ (fun h => by cases h) (fun _ h => by cases h)).2 hw
  . intro a b hab; rw [mem_stripActiveAndSent_iff] at hab
    have h0 := hinv.facts_createdUsing sender _ a b hact hab.1
    have hne : Not (a = x) := fun h => hnocu b (by rw [<- h]; exact hab.1)
    exact And.intro h0.1 (And.intro h0.2.1 (And.intro h0.2.2.1 (And.intro h0.2.2.2.1
      (mem_stripActiveAndSent_iff.2 (And.intro h0.2.2.2.2
        (And.intro (fun h => hne (Fact.active.inj h)) (fun _ h => by cases h)))))))
  . intro w m hw; rw [mem_stripActiveAndSent_iff] at hw
    have h0 := hinv.facts_sent sender _ w m hact hw.1
    have hne : Not (w = x) := fun h => hw.2.2 m (by rw [h])
    exact And.intro h0.1 (And.intro h0.2.1 (mem_stripActiveAndSent_iff.2 (And.intro h0.2.2
      (And.intro (fun h => hne (Fact.active.inj h)) (fun _ h => by cases h)))))
  . intro w n1 n2 h1 h2; rw [mem_stripActiveAndSent_iff] at h1 h2
    exact hinv.func_sent sender _ hact w n1 n2 h1.1 h2.1
  . intro w m; exact hphi'_ns _ (fun h => by cases h) (fun _ h => by cases h)
  . intro w hw
    exact hinv.no_stored_unrel sender _ w hact
      ((hphi'_ns _ (fun h => by cases h) (fun _ h => by cases h)).1 hw)
  . intro w hc ho hd m
    have hne : Not (w = x) := fun h => hd (by rw [h]; exact List.Mem.head _)
    have hnw : Not (LMem w cfg.deactivatedRefs) := fun h => hd (List.Mem.tail _ h)
    rw [derives_sent_eq_of_mem_iff (fun k =>
      hphi'_ns (Fact.sent w k) (fun h => by cases h) (fun _ h => hne (Fact.sent.inj h).1)) m]
    exact hinv.sent_eq_cnt sender _ w hact hc ho hnw m
  . intro _ _ _ _ _ _; rfl
  . intro w hnw; exact (hfull.fresh_counts w hnw).1
  . intro w hc ho ht; have hbal := hinv.count_balance w hc ho ht
    by_cases hwt : w.target = target
    . rw [hwt] at hbal; rw [hwt, fnUpdate_same, countAlong_cons]
      have hf : isAppOrInfoAlongB w (Msg.release x n) = false := by simp [isAppOrInfoAlongB]
      rw [hf]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact hbal
    . rw [fnUpdate_ne _ hwt]; exact hbal
  . intro _ _ h; cases h
  . intro C s rs w hm hw; have hzm := (hinv.msgs_app C s rs hm).2.2 w hw
    have hne : Not (w = x) := fun h => by subst h; exact hzm.2.2.2.1 _ (by rw [<- hzm.2.1, hxo]; exact hact) hxact
    refine And.intro (fun hd => by cases hd with | head => exact hne rfl | tail _ ht => exact hzm.2.2.1 ht)
      (And.intro (fun hcs ha => hzm.2.2.2.1 _ (by rw [hcs]; exact hact) (mem_stripActiveAndSent_iff.1 ha).1)
        (fun h => by cases h))
  . intro _ _ h; cases h
  . intro C a b hm; exact And.intro (fun _ h => by cases h) (fun _ h => by cases h)
  . intro w m hm; have heq := Msg.release.inj hm.symm; rw [heq.1, heq.2]
    have htep : (cfg.actors target).isSome = true \/ LMem target cfg.chi := by
      rw [<- hxt]; exact (hinv.refs_endpoints x hx_info.1).2
    exact And.intro htep (And.intro hx_info.1 (And.intro hxt (And.intro (List.Mem.head _)
      (And.intro hx_nr (And.intro (by rw [hxo, hact]; rfl) (And.intro hn_eq hno_rel))))))
  . intro B w m hm; exact And.intro (fun _ h => hno_rel B m (by rw [<- (Msg.release.inj h).1]; exact hm))
      (And.intro (fun _ h => hno_rel B m (by rw [(Msg.release.inj h).1]; exact hm)) rfl)
  . intro A st a b hA hab
    have h0 : Exists fun st0 => cfg.actors A = some st0 /\ LMem (Fact.createdUsing a b) st0.ks := by
      cases hA with
      | inl hs => rw [hs.2] at hab; exact Exists.intro _ (And.intro (by rw [hs.1]; exact hact)
          (mem_stripActiveAndSent_iff.1 hab).1)
      | inr ho => exact Exists.intro st (And.intro ho.2 hab)
    cases h0 with | intro st0 hst0 =>
    have hl := hfull.createdUsing_lifecycle A st0 a b hst0.1 hst0.2
    have hmsgs_nf : forall C a' b', LMem (Msg.info a' b')
        (fnUpdate cfg.msgs target (Msg.release x n :: cfg.msgs target) C) -> LMem (Msg.info a' b') (cfg.msgs C) := by
      intro C a' b' hm'; by_cases hct : C = target
      . subst C; rw [fnUpdate_same] at hm'; cases hm' with | tail _ ht => exact ht
      . rw [fnUpdate_ne _ hct] at hm'; exact hm'
    refine And.intro hl.1 (And.intro (fun C y' hm' => hl.2.1 C y' (hmsgs_nf C y' b hm'))
      (And.intro hl.2.2.1 (fun A' st' a' hA' hab' => by cases hA' with
        | inl hs =>
          rw [hs.2] at hab'; exact hl.2.2.2 A' _ a' (by rw [hs.1]; exact hact)
            (mem_stripActiveAndSent_iff.1 hab').1
        | inr ho => exact hl.2.2.2 A' st' a' ho.2 hab')))
  . intro w hw hnd ho hna1 hna2
    have hne : Not (w = x) := fun h => hnd (by rw [h]; exact List.Mem.head _)
    have hnw : Not (LMem w cfg.deactivatedRefs) := fun h => hnd (List.Mem.tail _ h)
    have hna0 : Exists fun st0 => cfg.actors w.owner = some st0 /\ Not (LMem (Fact.active w) st0.ks) := by
      by_cases hws : w.owner = sender
      . exact Exists.intro _ (And.intro (by rw [hws]; exact hact) (fun ha => hna1 hws
          (mem_stripActiveAndSent_iff.2 (And.intro ha (And.intro (fun h => hne (Fact.active.inj h))
            (fun _ h => by cases h))))))
      . cases hst : cfg.actors w.owner with
        | none => simp [hst] at ho
        | some st0 => exact Exists.intro st0 (And.intro rfl (hna2 hws st0 hst))
    cases hna0 with | intro st0 hst0 =>
    cases hfull.pending_has_app w st0 hw hnw hst0.1 hst0.2 with | intro s hs => cases hs with | intro rs hrs =>
    refine Exists.intro s (Exists.intro rs (And.intro ?_ hrs.2))
    by_cases hwt : w.owner = target
    . rw [hwt, fnUpdate_same]; exact List.Mem.tail _ (by rw [<- hwt]; exact hrs.1)
    . rw [fnUpdate_ne _ hwt]; exact hrs.1
  . intro w hd hr ht; cases hd with
    | head => refine Exists.intro n ?_; rw [hxt, fnUpdate_same]; exact List.Mem.head _
    | tail _ hdt =>
      cases hfull.deact_unrel_has_release w hdt hr ht with | intro m hm =>
      refine Exists.intro m ?_
      by_cases hwt : w.target = target
      . rw [hwt, fnUpdate_same]; exact List.Mem.tail _ (by rw [<- hwt]; exact hm)
      . rw [fnUpdate_ne _ hwt]; exact hm

/-- Shared preservation helper for internal transitions erasing `m` at `A`. -/
theorem internal_erase_preserves_fullCfgInv {cfg : Config} (hfull : FullCfgInv cfg)
    {A : ActorId} {m0 m' : ActorMode} {Phi phi' : KnowledgeSet}
    (hact : cfg.actors A = some (ActorState.mk m0 Phi)) (m : Msg)
    (rel' : List Refob) (rCnt' : Refob -> Nat)
    (hrel_sub : forall w, LMem w rel' -> LMem w cfg.deactivatedRefs /\ (cfg.actors w.target).isSome = true)
    (hrel_mono : forall w, LMem w cfg.releasedRefs -> LMem w rel')
    (hrel_other : forall w, LMem w rel' -> Not (w.target = A) -> LMem w cfg.releasedRefs)
    (hfa : forall w, LMem (Fact.active w) phi' ->
      LMem w cfg.createdRefs /\ Not (LMem w cfg.deactivatedRefs) /\ w.owner = A)
    (hfc : forall w, LMem (Fact.created w) phi' -> LMem w cfg.createdRefs /\ w.target = A)
    (hfr : forall w, LMem (Fact.released w) phi' -> LMem w rel' /\ w.target = A)
    (hact_lift : forall w, LMem (Fact.active w) Phi -> LMem (Fact.active w) phi')
    (hcu_iff : forall y z, LMem (Fact.createdUsing y z) phi' <-> LMem (Fact.createdUsing y z) Phi)
    (hsent_iff : forall w n, LMem (Fact.sent w n) phi' <-> LMem (Fact.sent w n) Phi)
    (hfrcv : forall w n, LMem (Fact.received w n) phi' -> LMem w cfg.createdRefs /\ w.target = A)
    (hfunR : FunctionalRecv phi') (hnunrel : forall w, Not (LMem (Fact.unreleased w) phi'))
    (hrecv_eq_A : forall w, LMem w cfg.createdRefs -> w.target = A -> Not (LMem w rel') ->
      forall n, Derives phi' (Fact.received w n) <-> n = rCnt' w)
    (hrecv_other : forall B w, Not (B = A) -> LMem w cfg.createdRefs -> w.target = B ->
      Not (LMem w rel') -> rCnt' w = cfg.recvCnt w)
    (hfresh_r : forall w, Not (LMem w cfg.createdRefs) -> rCnt' w = 0)
    (hcount_bal : forall w, LMem w cfg.createdRefs -> (cfg.actors w.owner).isSome = true ->
      (cfg.actors w.target).isSome = true ->
      countAlong w (fnUpdate cfg.msgs A ((cfg.msgs A).erase m) w.target) + rCnt' w = cfg.sentCnt w)
    (hrel_app : forall C src refs x, LMem (Msg.app src refs) (fnUpdate cfg.msgs A ((cfg.msgs A).erase m) C) ->
      src = some x -> Not (LMem x rel'))
    (hrel_info : forall C y z, LMem (Msg.info y z) (fnUpdate cfg.msgs A ((cfg.msgs A).erase m) C) -> Not (LMem y rel'))
    (hrel_rel : forall B x n,
      LMem (Msg.release x n) (fnUpdate cfg.msgs A ((cfg.msgs A).erase m) B) -> Not (LMem x rel'))
    (hrel_cu : forall B st y z, cfg.actors B = some st -> LMem (Fact.createdUsing y z) st.ks ->
      LMem z rel' -> z.target = A -> LMem (Fact.released z) phi')
    (hrel_il : forall C y z, LMem (Msg.info y z) (fnUpdate cfg.msgs A ((cfg.msgs A).erase m) C) ->
      LMem z rel' -> z.target = A -> LMem (Fact.released z) phi')
    (hdeact_rel : forall w, LMem w cfg.deactivatedRefs -> Not (LMem w rel') -> (cfg.actors w.target).isSome = true ->
      Exists fun n => LMem (Msg.release w n) (fnUpdate cfg.msgs A ((cfg.msgs A).erase m) w.target))
    (happ_na : forall src refs z, LMem (Msg.app src refs) ((cfg.msgs A).erase m) -> LMem z refs ->
      Not (LMem (Fact.active z) phi'))
    (happ_pend : forall w, LMem w cfg.createdRefs -> Not (LMem w cfg.deactivatedRefs) -> w.owner = A ->
      Not (LMem (Fact.active w) phi') ->
      Exists fun s => Exists fun rs => LMem (Msg.app s rs) ((cfg.msgs A).erase m) /\ LMem w rs)
    (hcre_safe : forall z, LMem (Fact.created z) phi' ->
      (forall B st y, cfg.actors B = some st -> Not (LMem (Fact.createdUsing y z) st.ks)) /\
      (forall C y, Not (LMem (Msg.info y z) (fnUpdate cfg.msgs A ((cfg.msgs A).erase m) C)))) :
    FullCfgInv
      { cfg with
        actors := fnUpdate cfg.actors A (some (ActorState.mk m' phi'))
        msgs := fnUpdate cfg.msgs A ((cfg.msgs A).erase m)
        releasedRefs := rel'
        recvCnt := rCnt' } := by
  have hinv := hfull.cfgInv
  let cfg' : Config :=
    { cfg with
      actors := fnUpdate cfg.actors A (some (ActorState.mk m' phi'))
      msgs := fnUpdate cfg.msgs A ((cfg.msgs A).erase m)
      releasedRefs := rel'
      recvCnt := rCnt' }
  have hsome_A : (cfg.actors A).isSome = true := by rw [hact]; rfl
  have hdom : forall C, (cfg'.actors C).isSome = true <-> (cfg.actors C).isSome = true := fun C =>
    isSome_fnUpdate_of_isSome cfg.actors hsome_A _ C
  have hactor_cases : forall C st, cfg'.actors C = some st ->
      (C = A /\ st.ks = phi') \/ (Not (C = A) /\ cfg.actors C = some st) := by
    intro C st hC; by_cases hca : C = A
    . subst hca; dsimp only [cfg'] at hC; rw [fnUpdate_same] at hC
      exact Or.inl (And.intro rfl (congrArg ActorState.ks (Option.some.inj hC)).symm)
    . dsimp only [cfg'] at hC; rw [fnUpdate_ne _ hca] at hC; exact Or.inr (And.intro hca hC)
  have hmsgs_sub : forall C m1, LMem m1 (cfg'.msgs C) -> LMem m1 (cfg.msgs C) := by
    intro C m1 hm1; by_cases hca : C = A
    . subst C; dsimp only [cfg'] at hm1; rw [fnUpdate_same] at hm1; exact erase_mem_of_ne hm1
    . dsimp only [cfg'] at hm1; rw [fnUpdate_ne _ hca] at hm1; exact hm1
  have hinv' : CfgInv cfg' :=
    { actors_used := fun C st hC => by cases hactor_cases C st hC with
        | inl hs => rw [hs.1]; exact hinv.actors_used A _ hact
        | inr ho => exact hinv.actors_used C st ho.2
      chi_used := hinv.chi_used
      rho_internal := fun C hC => (hdom C).2 (hinv.rho_internal C hC)
      disjoint_chi := fun C hC => hinv.disjoint_chi C ((hdom C).1 hC)
      refs_endpoints := fun w hw => have h := hinv.refs_endpoints w hw; And.intro
        (Or.elim h.1 (fun h1 => Or.inl ((hdom w.owner).2 h1)) Or.inr)
        (Or.elim h.2 (fun h1 => Or.inl ((hdom w.target).2 h1)) Or.inr)
      tok_unique := hinv.tok_unique
      deact_subset := hinv.deact_subset
      deact_internal_owner := fun w hw => (hdom w.owner).2 (hinv.deact_internal_owner w hw)
      rel_subset_deact := fun w hw => (hrel_sub w hw).1
      rel_internal_target := fun w hw => (hdom w.target).2 (hrel_sub w hw).2
      facts_active := fun C st w hC hw => by cases hactor_cases C st hC with
        | inl hs => rw [hs.1]; exact hfa w (by rw [<- hs.2]; exact hw)
        | inr ho => exact hinv.facts_active C st w ho.2 hw
      facts_created := fun C st w hC hw => by cases hactor_cases C st hC with
        | inl hs => rw [hs.1]; exact hfc w (by rw [<- hs.2]; exact hw)
        | inr ho => exact hinv.facts_created C st w ho.2 hw
      facts_released := fun C st w hC hw => by cases hactor_cases C st hC with
        | inl hs => rw [hs.1]; exact hfr w (by rw [<- hs.2]; exact hw)
        | inr ho =>
          have h := hinv.facts_released C st w ho.2 hw
          exact And.intro (hrel_mono w h.1) h.2
      facts_createdUsing := fun C st y z hC hyz => by cases hactor_cases C st hC with
        | inl hs =>
          have h0 := hinv.facts_createdUsing C _ y z (by rw [hs.1]; exact hact)
            ((hcu_iff y z).1 (by rw [<- hs.2]; exact hyz))
          exact And.intro h0.1 (And.intro h0.2.1 (And.intro h0.2.2.1 (And.intro h0.2.2.2.1
            (by rw [hs.2]; exact hact_lift y h0.2.2.2.2))))
        | inr ho => exact hinv.facts_createdUsing C st y z ho.2 hyz
      facts_sent := fun C st w n hC hw => by cases hactor_cases C st hC with
        | inl hs =>
          have h0 := hinv.facts_sent C _ w n (by rw [hs.1]; exact hact)
            ((hsent_iff w n).1 (by rw [<- hs.2]; exact hw))
          exact And.intro h0.1 (And.intro h0.2.1 (by rw [hs.2]; exact hact_lift w h0.2.2))
        | inr ho => exact hinv.facts_sent C st w n ho.2 hw
      facts_recv := fun C st w n hC hw => by cases hactor_cases C st hC with
        | inl hs => rw [hs.1]; exact hfrcv w n (by rw [<- hs.2]; exact hw)
        | inr ho => exact hinv.facts_recv C st w n ho.2 hw
      func_sent := fun C st hC w n1 n2 h1 h2 => by cases hactor_cases C st hC with
        | inl hs =>
          exact hinv.func_sent C _ (by rw [hs.1]; exact hact) w n1 n2
            ((hsent_iff w n1).1 (by rw [<- hs.2]; exact h1)) ((hsent_iff w n2).1 (by rw [<- hs.2]; exact h2))
        | inr ho => exact hinv.func_sent C st ho.2 w n1 n2 h1 h2
      func_recv := fun C st hC w n1 n2 h1 h2 => by cases hactor_cases C st hC with
        | inl hs => exact hfunR w n1 n2 (by rw [<- hs.2]; exact h1) (by rw [<- hs.2]; exact h2)
        | inr ho => exact hinv.func_recv C st ho.2 w n1 n2 h1 h2
      no_stored_unrel := fun C st w hC hw => by cases hactor_cases C st hC with
        | inl hs => exact hnunrel w (by rw [<- hs.2]; exact hw)
        | inr ho => exact hinv.no_stored_unrel C st w ho.2 hw
      sent_eq_cnt := fun C st w hC hc ho hd n => by cases hactor_cases C st hC with
        | inl hs =>
          rw [hs.2, derives_sent_eq_of_mem_iff (fun k => hsent_iff w k) n]
          exact hinv.sent_eq_cnt C _ w (by rw [hs.1]; exact hact) hc ho hd n
        | inr hoA => exact hinv.sent_eq_cnt C st w hoA.2 hc ho hd n
      recv_eq_cnt := fun C st w hC hc ht hr n => by cases hactor_cases C st hC with
        | inl hs => rw [hs.2]; exact hrecv_eq_A w hc (by rw [<- hs.1]; exact ht) hr n
        | inr hoC =>
          have hr0 : Not (LMem w cfg.releasedRefs) := fun h => hr (hrel_mono w h)
          dsimp only [cfg']; rw [hrecv_other C w hoC.1 hc ht hr]; exact hinv.recv_eq_cnt C st w hoC.2 hc ht hr0 n
      count_balance := fun w hc ho ht => hcount_bal w hc ((hdom w.owner).1 ho) ((hdom w.target).1 ht)
      msgs_app := fun C src refs hm' => by
        have hma := hinv.msgs_app C src refs (hmsgs_sub C _ hm')
        refine And.intro (Or.elim hma.1 (fun h1 => Or.inl ((hdom C).2 h1)) Or.inr) (And.intro ?_ (fun z hz => ?_))
        . cases hsq : src with
          | none => have h := hma.2.1; rw [hsq] at h; exact h
          | some x =>
            have h := hma.2.1; rw [hsq] at h
            exact And.intro h.1 (And.intro (hrel_app C src refs x hm' hsq) h.2.2)
        . have hzm := hma.2.2 z hz
          have hcnt1 : (cfg'.msgs C).count (Msg.app src refs) = 1 := by
            by_cases hca : C = A
            . subst C; dsimp only [cfg'] at hm'; dsimp only [cfg']
              rw [fnUpdate_same] at hm'; rw [fnUpdate_same]
              have hne : Not (Msg.app src refs = m) := fun heq => by
                rw [<- heq] at hm'; exact not_mem_erase_of_count_eq_one hzm.2.2.2.2.1 hm'
              rw [count_erase_of_ne _ hne]; exact hzm.2.2.2.2.1
            . dsimp only [cfg']; rw [fnUpdate_ne _ hca]; exact hzm.2.2.2.2.1
          refine And.intro hzm.1 (And.intro hzm.2.1 (And.intro hzm.2.2.1 (And.intro ?_ (And.intro hcnt1 ?_))))
          . intro st hst ha; cases hactor_cases C st hst with
            | inl hs =>
              have hca := hs.1; rw [hca] at hm'; dsimp only [cfg'] at hm'; rw [fnUpdate_same] at hm'
              exact happ_na src refs z hm' hz (by rw [<- hs.2]; exact ha)
            | inr ho => exact hzm.2.2.2.1 st ho.2 ha
          . intro A' src' refs' hm'' hz'; exact hzm.2.2.2.2.2 A' src' refs' (hmsgs_sub A' _ hm'') hz'
      msgs_info := fun C y z hm' => by
        have hi := hinv.msgs_info C y z (hmsgs_sub C _ hm')
        exact And.intro (Or.elim hi.1 (fun h1 => Or.inl ((hdom C).2 h1)) Or.inr)
          (And.intro hi.2.1 (And.intro hi.2.2.1 (And.intro hi.2.2.2.1 (And.intro hi.2.2.2.2.1 (hrel_info C y z hm')))))
      msgs_release := fun B x n hm' => by
        have hr := hinv.msgs_release B x n (hmsgs_sub B _ hm')
        exact And.intro (Or.elim hr.1 (fun h1 => Or.inl ((hdom B).2 h1)) Or.inr)
          (And.intro hr.2.1 (And.intro hr.2.2.1 (And.intro hr.2.2.2.1 (And.intro (hrel_rel B x n hm')
            (And.intro ((hdom x.owner).2 hr.2.2.2.2.2.1) hr.2.2.2.2.2.2))))) }
  refine
    { cfgInv := hinv'
      fresh_counts := fun w hnw => And.intro (hfull.fresh_counts w hnw).1 (hfresh_r w hnw)
      unique_release := fun B w n hm' => by
        have hu := hfull.unique_release B w n (hmsgs_sub B _ hm')
        refine And.intro ?_ (fun B' n' hm'' => hu.2 B' n' (hmsgs_sub B' _ hm''))
        by_cases hba : B = A
        . subst B; dsimp only [cfg'] at hm'; dsimp only [cfg']; rw [fnUpdate_same] at hm'; rw [fnUpdate_same]
          have hne : Not (Msg.release w n = m) := fun heq => by
            rw [<- heq] at hm'; exact not_mem_erase_of_count_eq_one hu.1 hm'
          rw [count_erase_of_ne _ hne]; exact hu.1
        . dsimp only [cfg']; rw [fnUpdate_ne _ hba]; exact hu.1
      createdUsing_lifecycle := fun C st y z hC hyz => by
        have h0 : Exists fun st0 => cfg.actors C = some st0 /\ LMem (Fact.createdUsing y z) st0.ks := by
          cases hactor_cases C st hC with
          | inl hs =>
            exact Exists.intro _ (And.intro (by rw [hs.1]; exact hact)
              ((hcu_iff y z).1 (by rw [<- hs.2]; exact hyz)))
          | inr ho => exact Exists.intro st (And.intro ho.2 hyz)
        cases h0 with | intro st0 hst0 =>
        have hl := hfull.createdUsing_lifecycle C st0 y z hst0.1 hst0.2
        refine And.intro ?_ (And.intro (fun D y' hm' => hl.2.1 D y' (hmsgs_sub D _ hm')) (And.intro ?_ ?_))
        . intro st' hst' hcre; cases hactor_cases z.target st' hst' with
          | inl hs => exact (hcre_safe z (by rw [<- hs.2]; exact hcre)).1 C st0 y hst0.1 hst0.2
          | inr ho => exact hl.1 st' ho.2 hcre
        . intro st' hst' hrelz; cases hactor_cases z.target st' hst' with
          | inl hs => rw [hs.2]; exact hrel_cu C st0 y z hst0.1 hst0.2 hrelz hs.1
          | inr ho => exact hl.2.2.1 st' ho.2 (hrel_other z hrelz ho.1)
        . intro C' st' y' hC' hyz'; cases hactor_cases C' st' hC' with
          | inl hs => exact hl.2.2.2 C' _ y' (by rw [hs.1]; exact hact) ((hcu_iff y' z).1 (by rw [<- hs.2]; exact hyz'))
          | inr ho => exact hl.2.2.2 C' st' y' ho.2 hyz'
      info_lifecycle := fun C y z hm' => by
        have hl := hfull.info_lifecycle C y z (hmsgs_sub C _ hm')
        have hcnt1 : (cfg'.msgs C).count (Msg.info y z) = 1 := by
          by_cases hca : C = A
          . subst C; dsimp only [cfg'] at hm'; dsimp only [cfg']; rw [fnUpdate_same] at hm'; rw [fnUpdate_same]
            have hne : Not (Msg.info y z = m) := fun heq => by
              rw [<- heq] at hm'; exact not_mem_erase_of_count_eq_one hl.1 hm'
            rw [count_erase_of_ne _ hne]; exact hl.1
          . dsimp only [cfg']; rw [fnUpdate_ne _ hca]; exact hl.1
        refine And.intro hcnt1 (And.intro ?_ (And.intro ?_ (fun C' y' hm'' => hl.2.2.2 C' y' (hmsgs_sub C' _ hm''))))
        . intro st' hst' hcre; cases hactor_cases z.target st' hst' with
          | inl hs => exact (hcre_safe z (by rw [<- hs.2]; exact hcre)).2 C y hm'
          | inr ho => exact hl.2.1 st' ho.2 hcre
        . intro st' hst' hrelz; cases hactor_cases z.target st' hst' with
          | inl hs => rw [hs.2]; exact hrel_il C y z hm' hrelz hs.1
          | inr ho => exact hl.2.2.1 st' ho.2 (hrel_other z hrelz ho.1)
      pending_has_app := fun w stA hw hnd hA hna => by
        cases hactor_cases w.owner stA hA with
        | inl hs =>
          rw [hs.1]; dsimp only [cfg']; rw [fnUpdate_same]
          exact happ_pend w hw hnd hs.1 (fun ha => hna (by rw [hs.2]; exact ha))
        | inr ho =>
          cases hfull.pending_has_app w stA hw hnd ho.2 hna with | intro s h =>
          cases h with | intro rs hrs =>
          exact Exists.intro s (Exists.intro rs (And.intro
            (by dsimp only [cfg']; rw [fnUpdate_ne _ ho.1]; exact hrs.1) hrs.2))
      deact_unrel_has_release := fun w hd hr ht => hdeact_rel w hd hr ((hdom w.target).1 ht) }


end FullPreservation
