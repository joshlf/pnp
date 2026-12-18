/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24CAMPBroadcastCore
import PNP.Waldburger23SharedMemoryCore

/-!
# Decentralized Actor Termination Detection: DRL Operational Model and Chain Lemma (Plyukhin and Agha 2022)

Formalizes the Deferred Reference Listing (DRL) operational model, 14-rule actor transition system,
refob lifecycle invariants, basic message-count properties (`Lemmas 4.1-4.3`), operational actor
termination characterization, Chain Lemma (`Lemma 5.2`), and repaired simple-garbage criterion
(`Theorem 5.3`) from:
- Dan Plyukhin and Gul Agha, *"A Scalable Algorithm for Decentralized Actor Termination Detection"*,
  *Logical Methods in Computer Science (LMCS)*, Vol. 18, Issue 1, Art. 39, pp. 39:1-39:35, 2022
  (`doi:10.46298/lmcs-18(1:39)2022`, `arXiv:2104.05128v4`).

## Main Contents

1. **Refobs, Facts, Knowledge Sets, Deduction, and Compaction (`Section 1`):**
   - `ActorId`, `Token`, `Refob`, `Fact`, `KnowledgeSet`, deduction relation `Derives` (with default
     zero message counts, `CreatedUsing -> Created`, and `Unreleased`), decidable checker
     `derivesB`, and `CompactionStep` / `AgreeModCompaction`.
2. **Configurations, 14-Rule DRL LTS, and Time-Indexed Executions (`Section 2`):**
   - Initial configuration (`Section 4.2`), all `14` transition rules (`Figures 4-6`), and
     time-indexed executions `Exec`.
3. **Lifecycle Invariants and Basic Properties (`Section 3`):**
   - Disjointness of internal and external actors, unique refob tokens, functional send/receive
     counts, exact message-in-flight accounting, `Lemma 4.1` (null-receptionist guarded),
     `Lemma 4.2`, and `Lemma 4.3`.
4. **Termination, Chain Lemma (`Lemma 5.2`), and Simple Garbage (`Theorem 5.3`) (`Section 4`):**
   - `PotentialAcq`, `PotReachable`, `Blocked`, `RootSet`, `ClosedBlocked`, `OperTerminated`,
     chain preservation (`Lemma 5.2`), and repaired simple-garbage detection (`Theorem 5.3`).
-/

set_option autoImplicit false

namespace PNP.PlyukhinAgha22

open PNP.GayMP24CAMPBroadcastCore
open PNP.Waldburger23SharedMemoryCore

/-! ## Section 1: Refobs, Facts, Knowledge Sets, Deduction, and Compaction -/

section FactsAndKnowledge

/-- Pure-ASCII list membership abbreviation matching `Membership.mem`. -/
abbrev LMem {alpha : Type} (x : alpha) (xs : List alpha) : Prop := Membership.mem xs x

/-- Unique actor address identifier. -/
abbrev ActorId : Type := Nat

/-- Globally unique refob token identifier. -/
abbrev Token : Type := Nat

/-- Reference object (`x : A -> B`) pairing a token with owner and target actor addresses. -/
structure Refob where
  -- Unique identifying token.
  tok : Token
  -- Actor owning this reference object.
  owner : ActorId
  -- Actor targeted by messages sent along this reference object.
  target : ActorId
  deriving DecidableEq, Repr

/-- Atomic fact stored in or derived from an actor knowledge set. -/
inductive Fact where
  -- Target record stating that refob `x` was created.
  | created (x : Refob)
  -- Target record stating that refob `x` has been released.
  | released (x : Refob)
  -- Contact-tracing fact stating refob `y` was created using `x`.
  | createdUsing (x y : Refob)
  -- Owner record stating refob `x` is currently active.
  | active (x : Refob)
  -- Derived fact stating refob `x` has been created and not released.
  | unreleased (x : Refob)
  -- Owner send counter stating `n` messages have been sent along `x`.
  | sent (x : Refob) (n : Nat)
  -- Target receive counter stating `n` messages have been received along `x`.
  | received (x : Refob) (n : Nat)
  deriving DecidableEq, Repr

/-- Finite list of explicitly stored facts representing an actor's local knowledge set. -/
abbrev KnowledgeSet : Type := List Fact

/-- True iff `Phi` stores at least one explicit `Sent(x, n)` fact for refob `x`. -/
def hasAnySentB (Phi : KnowledgeSet) (x : Refob) : Bool :=
  Phi.any (fun f => match f with | .sent y _ => y == x | _ => false)

/-- True iff `Phi` stores at least one explicit `Received(x, n)` fact for refob `x`. -/
def hasAnyRecvB (Phi : KnowledgeSet) (x : Refob) : Bool :=
  Phi.any (fun f => match f with | .received y _ => y == x | _ => false)

/-- Characterization of `hasAnySentB Phi x = false` as absence of stored `Sent(x, n)` facts. -/
theorem hasAnySentB_eq_false_iff (Phi : KnowledgeSet) (x : Refob) :
    hasAnySentB Phi x = false <-> forall n : Nat, Not (LMem (Fact.sent x n) Phi) := by
  unfold hasAnySentB
  rw [List.any_eq_false]
  constructor
  . intro h n hmem
    have hfalse := h (Fact.sent x n) hmem
    simp at hfalse
  . intro h f hmem
    cases f with
    | sent y m =>
      have hne : Not (y = x) := by
        intro heq
        subst heq
        exact h m hmem
      simp [beq_false_of_ne hne]
    | created _ | released _ | createdUsing _ _ | active _ | unreleased _ | received _ _ => simp

/-- Characterization of `hasAnyRecvB Phi x = false` as absence of stored `Received(x, n)` facts. -/
theorem hasAnyRecvB_eq_false_iff (Phi : KnowledgeSet) (x : Refob) :
    hasAnyRecvB Phi x = false <-> forall n : Nat, Not (LMem (Fact.received x n) Phi) := by
  unfold hasAnyRecvB
  rw [List.any_eq_false]
  constructor
  . intro h n hmem
    have hfalse := h (Fact.received x n) hmem
    simp at hfalse
  . intro h f hmem
    cases f with
    | received y m =>
      have hne : Not (y = x) := by
        intro heq
        subst heq
        exact h m hmem
      simp [beq_false_of_ne hne]
    | created _ | released _ | createdUsing _ _ | active _ | unreleased _ | sent _ _ => simp

/-- Deduction relation `Phi |- phi` over a single knowledge set `Phi` (Section 4.1). -/
def Derives (Phi : KnowledgeSet) : Fact -> Prop
  | .created x => LMem (Fact.created x) Phi \/ Exists fun z => LMem (Fact.createdUsing z x) Phi
  | .released x => LMem (Fact.released x) Phi
  | .createdUsing x y => LMem (Fact.createdUsing x y) Phi
  | .active x => LMem (Fact.active x) Phi
  | .unreleased x =>
      (LMem (Fact.created x) Phi \/ Exists fun z => LMem (Fact.createdUsing z x) Phi) /\
        Not (LMem (Fact.released x) Phi)
  | .sent x n => LMem (Fact.sent x n) Phi \/ (n = 0 /\ hasAnySentB Phi x = false)
  | .received x n => LMem (Fact.received x n) Phi \/ (n = 0 /\ hasAnyRecvB Phi x = false)

/-- Boolean decision procedure matching `Derives Phi f`. -/
def derivesB (Phi : KnowledgeSet) : Fact -> Bool
  | .created x =>
      Phi.contains (.created x) ||
        Phi.any (fun f => match f with | .createdUsing _ y => y == x | _ => false)
  | .released x => Phi.contains (.released x)
  | .createdUsing x y => Phi.contains (.createdUsing x y)
  | .active x => Phi.contains (.active x)
  | .unreleased x =>
      (Phi.contains (.created x) ||
        Phi.any (fun f => match f with | .createdUsing _ y => y == x | _ => false)) &&
        !Phi.contains (.released x)
  | .sent x n => Phi.contains (.sent x n) || (n == 0 && !hasAnySentB Phi x)
  | .received x n => Phi.contains (.received x n) || (n == 0 && !hasAnyRecvB Phi x)

private theorem any_createdUsing_eq_true_iff (Phi : KnowledgeSet) (x : Refob) :
    Phi.any (fun f => match f with | .createdUsing _ y => y == x | _ => false) = true <->
      Exists fun z => LMem (Fact.createdUsing z x) Phi := by
  rw [List.any_eq_true]
  constructor
  . intro h
    cases h with
    | intro f hf =>
      cases hf with
      | intro hmem hf =>
        cases f with
        | createdUsing a b =>
          have hbeq : b = x := beq_iff_eq.1 hf
          subst hbeq
          exact Exists.intro a hmem
        | created _ => cases hf
        | released _ => cases hf
        | active _ => cases hf
        | unreleased _ => cases hf
        | sent _ _ => cases hf
        | received _ _ => cases hf
  . intro h
    cases h with
    | intro z hmem =>
      refine Exists.intro (Fact.createdUsing z x) (And.intro hmem ?_)
      simp

/-- Soundness and completeness of `derivesB` with respect to `Derives`. -/
theorem derivesB_eq_true_iff (Phi : KnowledgeSet) (f : Fact) :
    derivesB Phi f = true <-> Derives Phi f := by
  cases f with
  | created x =>
    simp only [derivesB, Derives, List.contains_iff_mem, Bool.or_eq_true,
      any_createdUsing_eq_true_iff]
  | released x =>
    simp only [derivesB, Derives, List.contains_iff_mem]
  | createdUsing x y =>
    simp only [derivesB, Derives, List.contains_iff_mem]
  | active x =>
    simp only [derivesB, Derives, List.contains_iff_mem]
  | unreleased x =>
    simp only [derivesB, Derives, Bool.and_eq_true, Bool.or_eq_true,
      any_createdUsing_eq_true_iff, Bool.not_eq_true', List.contains_iff_mem,
      <- Bool.not_eq_true]
  | sent x n =>
    simp only [derivesB, Derives, List.contains_iff_mem, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true']
  | received x n =>
    simp only [derivesB, Derives, List.contains_iff_mem, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true']

/-- Decidable instance for `Derives Phi f`. -/
instance instDecidableDerives (Phi : KnowledgeSet) (f : Fact) : Decidable (Derives Phi f) :=
  decidable_of_iff (derivesB Phi f = true) (derivesB_eq_true_iff Phi f)

/-- Look up the stored send count for `x` in `Phi`, if any. -/
def lookupSent? (x : Refob) : KnowledgeSet -> Option Nat
  | [] => none
  | .sent y n :: rest => if y == x then some n else lookupSent? x rest
  | _ :: rest => lookupSent? x rest

/-- Remove all stored `Sent(x, _)` facts from `Phi`. -/
def stripSent (x : Refob) (Phi : KnowledgeSet) : KnowledgeSet :=
  Phi.filter (fun f => match f with | .sent y _ => !(y == x) | _ => true)

/-- Increment the stored send count for `x` in `Phi` (adding `Sent(x, 1)` when absent). -/
def incSent (x : Refob) (Phi : KnowledgeSet) : KnowledgeSet :=
  match lookupSent? x Phi with
  | some n => .sent x (n + 1) :: stripSent x Phi
  | none => .sent x 1 :: Phi

/-- Look up the stored receive count for `x` in `Phi`, if any. -/
def lookupRecv? (x : Refob) : KnowledgeSet -> Option Nat
  | [] => none
  | .received y n :: rest => if y == x then some n else lookupRecv? x rest
  | _ :: rest => lookupRecv? x rest

/-- Remove all stored `Received(x, _)` facts from `Phi`. -/
def stripRecv (x : Refob) (Phi : KnowledgeSet) : KnowledgeSet :=
  Phi.filter (fun f => match f with | .received y _ => !(y == x) | _ => true)

/-- Increment the stored receive count for `x` in `Phi` (adding `Received(x, 1)` when absent). -/
def incRecv (x : Refob) (Phi : KnowledgeSet) : KnowledgeSet :=
  match lookupRecv? x Phi with
  | some n => .received x (n + 1) :: stripRecv x Phi
  | none => .received x 1 :: Phi

/-- Remove all occurrences of `CreatedUsing(y, z)` from `Phi`. -/
def stripCreatedUsing (y z : Refob) (Phi : KnowledgeSet) : KnowledgeSet :=
  Phi.filter (fun f => !(f == Fact.createdUsing y z))

/-- Remove `Active(x)` and any stored `Sent(x, _)` facts from `Phi` upon deactivation. -/
def stripActiveAndSent (x : Refob) (Phi : KnowledgeSet) : KnowledgeSet :=
  Phi.filter (fun f =>
    match f with
    | .active y => !(y == x)
    | .sent y _ => !(y == x)
    | _ => true)

/-- Remove `Created(x)`, `Released(x)`, and any stored `Received(x, _)` facts upon compaction. -/
def stripCompacted (x : Refob) (Phi : KnowledgeSet) : KnowledgeSet :=
  Phi.filter (fun f =>
    match f with
    | .created y => !(y == x)
    | .released y => !(y == x)
    | .received y _ => !(y == x)
    | _ => true)

/-- Single-step compaction relation on a knowledge set `Phi` removing an already-released refob. -/
inductive CompactionStep : KnowledgeSet -> KnowledgeSet -> Prop where
  | compact (x : Refob) (Phi : KnowledgeSet) :
      LMem (Fact.created x) Phi -> LMem (Fact.released x) Phi ->
      CompactionStep Phi (stripCompacted x Phi)

/-- Reflexive transitive closure of `CompactionStep`. -/
inductive CompactionStar : KnowledgeSet -> KnowledgeSet -> Prop where
  | refl (Phi : KnowledgeSet) : CompactionStar Phi Phi
  | tail {Phi Psi Chi : KnowledgeSet} :
      CompactionStar Phi Psi -> CompactionStep Psi Chi -> CompactionStar Phi Chi

/-- Two knowledge sets agree modulo compaction when every `Active`, `CreatedUsing`, `Sent`, and
    every un-released `Created` / `Released` / `Received` fact coincides. -/
def AgreeModCompaction (Phi Psi : KnowledgeSet) : Prop :=
  (forall x, LMem (Fact.active x) Phi <-> LMem (Fact.active x) Psi) /\
  (forall x y, LMem (Fact.createdUsing x y) Phi <-> LMem (Fact.createdUsing x y) Psi) /\
  (forall x n, LMem (Fact.sent x n) Phi <-> LMem (Fact.sent x n) Psi) /\
  (forall x, Not (LMem (Fact.released x) Phi) -> Not (LMem (Fact.released x) Psi) ->
    (LMem (Fact.created x) Phi <-> LMem (Fact.created x) Psi) /\
    (forall n, LMem (Fact.received x n) Phi <-> LMem (Fact.received x n) Psi))

end FactsAndKnowledge

section KnowledgeLemmas

/-- Membership characterization for `stripSent`. -/
theorem mem_stripSent_iff {x : Refob} {Phi : KnowledgeSet} {f : Fact} :
    LMem f (stripSent x Phi) <->
      LMem f Phi /\ (forall n, f = Fact.sent x n -> False) := by
  unfold stripSent LMem
  rw [List.mem_filter]
  constructor
  . intro h
    cases h with
    | intro hmem hpred =>
      refine And.intro hmem ?_
      intro n heq
      subst heq
      simp at hpred
  . intro h
    cases h with
    | intro hmem hne =>
      refine And.intro hmem ?_
      cases f with
      | sent y m =>
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro heq
        subst heq
        exact hne m rfl
      | created _ | released _ | createdUsing _ _ | active _ | unreleased _ | received _ _ => rfl

/-- Membership characterization for `stripRecv`. -/
theorem mem_stripRecv_iff {x : Refob} {Phi : KnowledgeSet} {f : Fact} :
    LMem f (stripRecv x Phi) <->
      LMem f Phi /\ (forall n, f = Fact.received x n -> False) := by
  unfold stripRecv LMem
  rw [List.mem_filter]
  constructor
  . intro h
    cases h with
    | intro hmem hpred =>
      refine And.intro hmem ?_
      intro n heq
      subst heq
      simp at hpred
  . intro h
    cases h with
    | intro hmem hne =>
      refine And.intro hmem ?_
      cases f with
      | received y m =>
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro heq
        subst heq
        exact hne m rfl
      | created _ | released _ | createdUsing _ _ | active _ | unreleased _ | sent _ _ => rfl

/-- If `lookupSent? x Phi = some n`, then `Fact.sent x n` is explicitly in `Phi`. -/
theorem lookupSent?_eq_some_mem {x : Refob} {Phi : KnowledgeSet} {n : Nat}
    (h : lookupSent? x Phi = some n) : LMem (Fact.sent x n) Phi := by
  induction Phi with
  | nil => cases h
  | cons f fs ih =>
    cases f with
    | sent y m =>
      unfold lookupSent? at h
      cases hy : (y == x)
      . rw [hy] at h
        exact List.Mem.tail _ (ih h)
      . rw [hy] at h
        have hyx : y = x := beq_iff_eq.1 hy
        have hmn : m = n := Option.some.inj h
        subst hyx hmn
        exact List.Mem.head _
    | created _ | released _ | createdUsing _ _ | active _ | unreleased _ | received _ _ =>
      unfold lookupSent? at h
      exact List.Mem.tail _ (ih h)

/-- `lookupSent? x Phi = none` iff no `Fact.sent x n` belongs to `Phi`. -/
theorem lookupSent?_eq_none_iff {x : Refob} {Phi : KnowledgeSet} :
    lookupSent? x Phi = none <-> forall n : Nat, Not (LMem (Fact.sent x n) Phi) := by
  unfold LMem
  induction Phi with
  | nil =>
    simp [lookupSent?]
  | cons f fs ih =>
    cases f with
    | sent y m =>
      unfold lookupSent?
      cases hy : (y == x)
      . have hyne : Not (y = x) := fun heq => by subst heq; simp at hy
        simp only [List.mem_cons]
        constructor
        . intro h n hmem
          cases hmem with
          | inl heq => exact hyne (Fact.sent.inj heq).1.symm
          | inr htail => exact (ih.1 h n) htail
        . intro h
          exact ih.2 (fun n hmem => h n (Or.inr hmem))
      . have hyx : y = x := beq_iff_eq.1 hy
        subst hyx
        simp only [ite_true, Option.some_ne_none, false_iff]
        intro h
        exact h m (List.Mem.head _)
    | created _ | released _ | createdUsing _ _ | active _ | unreleased _ | received _ _ =>
      unfold lookupSent?
      simp only [List.mem_cons]
      constructor
      . intro h n hmem
        cases hmem with
        | inl heq => cases heq
        | inr htail => exact (ih.1 h n) htail
      . intro h
        exact ih.2 (fun n hmem => h n (Or.inr hmem))

/-- If `lookupRecv? x Phi = some n`, then `Fact.received x n` is explicitly in `Phi`. -/
theorem lookupRecv?_eq_some_mem {x : Refob} {Phi : KnowledgeSet} {n : Nat}
    (h : lookupRecv? x Phi = some n) : LMem (Fact.received x n) Phi := by
  induction Phi with
  | nil => cases h
  | cons f fs ih =>
    cases f with
    | received y m =>
      unfold lookupRecv? at h
      cases hy : (y == x)
      . rw [hy] at h
        exact List.Mem.tail _ (ih h)
      . rw [hy] at h
        have hyx : y = x := beq_iff_eq.1 hy
        have hmn : m = n := Option.some.inj h
        subst hyx hmn
        exact List.Mem.head _
    | created _ | released _ | createdUsing _ _ | active _ | unreleased _ | sent _ _ =>
      unfold lookupRecv? at h
      exact List.Mem.tail _ (ih h)

/-- `lookupRecv? x Phi = none` iff no `Fact.received x n` belongs to `Phi`. -/
theorem lookupRecv?_eq_none_iff {x : Refob} {Phi : KnowledgeSet} :
    lookupRecv? x Phi = none <-> forall n : Nat, Not (LMem (Fact.received x n) Phi) := by
  unfold LMem
  induction Phi with
  | nil =>
    simp [lookupRecv?]
  | cons f fs ih =>
    cases f with
    | received y m =>
      unfold lookupRecv?
      cases hy : (y == x)
      . have hyne : Not (y = x) := fun heq => by subst heq; simp at hy
        simp only [List.mem_cons]
        constructor
        . intro h n hmem
          cases hmem with
          | inl heq => exact hyne (Fact.received.inj heq).1.symm
          | inr htail => exact (ih.1 h n) htail
        . intro h
          exact ih.2 (fun n hmem => h n (Or.inr hmem))
      . have hyx : y = x := beq_iff_eq.1 hy
        subst hyx
        simp only [ite_true, Option.some_ne_none, false_iff]
        intro h
        exact h m (List.Mem.head _)
    | created _ | released _ | createdUsing _ _ | active _ | unreleased _ | sent _ _ =>
      unfold lookupRecv?
      simp only [List.mem_cons]
      constructor
      . intro h n hmem
        cases hmem with
        | inl heq => cases heq
        | inr htail => exact (ih.1 h n) htail
      . intro h
        exact ih.2 (fun n hmem => h n (Or.inr hmem))

/-- Membership characterization for `stripCreatedUsing`. -/
theorem mem_stripCreatedUsing_iff {y z : Refob} {Phi : KnowledgeSet} {f : Fact} :
    LMem f (stripCreatedUsing y z Phi) <-> LMem f Phi /\ Not (f = Fact.createdUsing y z) := by
  unfold stripCreatedUsing LMem
  rw [List.mem_filter]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]

/-- Membership characterization for `stripActiveAndSent`. -/
theorem mem_stripActiveAndSent_iff {x : Refob} {Phi : KnowledgeSet} {f : Fact} :
    LMem f (stripActiveAndSent x Phi) <->
      LMem f Phi /\ Not (f = Fact.active x) /\ (forall n, f = Fact.sent x n -> False) := by
  unfold stripActiveAndSent LMem
  rw [List.mem_filter]
  constructor
  . intro h
    cases h with
    | intro hmem hpred =>
      refine And.intro hmem (And.intro ?_ ?_)
      . intro heq; subst heq; simp at hpred
      . intro n heq; subst heq; simp at hpred
  . intro h
    cases h with
    | intro hmem hrest =>
      cases hrest with
      | intro hna hns =>
        refine And.intro hmem ?_
        cases f with
        | active y =>
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
          intro heq; subst heq; exact hna rfl
        | sent y m =>
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
          intro heq; subst heq; exact hns m rfl
        | created _ | released _ | createdUsing _ _ | unreleased _ | received _ _ => rfl

/-- Membership characterization for `stripCompacted`. -/
theorem mem_stripCompacted_iff {x : Refob} {Phi : KnowledgeSet} {f : Fact} :
    LMem f (stripCompacted x Phi) <->
      LMem f Phi /\ Not (f = Fact.created x) /\ Not (f = Fact.released x) /\
        (forall n, f = Fact.received x n -> False) := by
  unfold stripCompacted LMem
  rw [List.mem_filter]
  constructor
  . intro h
    cases h with
    | intro hmem hpred =>
      refine And.intro hmem (And.intro ?_ (And.intro ?_ ?_))
      . intro heq; subst heq; simp at hpred
      . intro heq; subst heq; simp at hpred
      . intro n heq; subst heq; simp at hpred
  . intro h
    cases h with
    | intro hmem hrest =>
      cases hrest with
      | intro hnc hrest2 =>
        cases hrest2 with
        | intro hnr hnv =>
          refine And.intro hmem ?_
          cases f with
          | created y =>
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
            intro heq; subst heq; exact hnc rfl
          | released y =>
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
            intro heq; subst heq; exact hnr rfl
          | received y m =>
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
            intro heq; subst heq; exact hnv m rfl
          | createdUsing _ _ | active _ | unreleased _ | sent _ _ => rfl

/-- Compaction never introduces new facts: every fact remaining in `Psi` was in `Phi`. -/
theorem compactionStar_mem_subset {Phi Psi : KnowledgeSet}
    (h : CompactionStar Phi Psi) : forall {f : Fact}, LMem f Psi -> LMem f Phi := by
  induction h with
  | refl => intro f hf; exact hf
  | tail _ hstep ih =>
    intro f hf
    cases hstep with
    | compact x mid _ _ =>
      rw [mem_stripCompacted_iff] at hf
      exact ih hf.1

/-- `CompactionStar` preserves `Active`, `CreatedUsing`, `Sent`, and un-released `Created`/`Received`. -/
theorem compactionStar_agreeModCompaction {Phi Psi : KnowledgeSet}
    (h : CompactionStar Phi Psi) : AgreeModCompaction Phi Psi := by
  induction h with
  | refl =>
    exact And.intro (fun _ => Iff.rfl) (And.intro (fun _ _ => Iff.rfl)
      (And.intro (fun _ _ => Iff.rfl) (fun _ _ _ => And.intro Iff.rfl (fun _ => Iff.rfl))))
  | tail hpre hstep ih =>
    cases hstep with
    | compact x mid hcre hrel =>
      cases ih with
      | intro ha ih1 =>
      cases ih1 with
      | intro hcu ih2 =>
      cases ih2 with
      | intro hs hur =>
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
      . intro y
        rw [mem_stripCompacted_iff]
        constructor
        . intro hy
          exact And.intro ((ha y).1 hy) (And.intro (fun heq => by cases heq)
            (And.intro (fun heq => by cases heq) (fun _ heq => by cases heq)))
        . intro hy
          exact (ha y).2 hy.1
      . intro y z
        rw [mem_stripCompacted_iff]
        constructor
        . intro hy
          exact And.intro ((hcu y z).1 hy) (And.intro (fun heq => by cases heq)
            (And.intro (fun heq => by cases heq) (fun _ heq => by cases heq)))
        . intro hy
          exact (hcu y z).2 hy.1
      . intro y n
        rw [mem_stripCompacted_iff]
        constructor
        . intro hy
          exact And.intro ((hs y n).1 hy) (And.intro (fun heq => by cases heq)
            (And.intro (fun heq => by cases heq) (fun _ heq => by cases heq)))
        . intro hy
          exact (hs y n).2 hy.1
      . intro y hnrPhi hnrStrip
        have hne : Not (y = x) := by
          intro heq
          subst heq
          exact hnrPhi (compactionStar_mem_subset hpre hrel)
        have hnrMid := hur y hnrPhi (fun hmem => hnrStrip (by
          rw [mem_stripCompacted_iff]
          exact And.intro hmem (And.intro (fun heq => by cases heq)
            (And.intro (fun heq => hne (Fact.released.inj heq)) (fun _ heq => by cases heq)))))
        cases hnrMid with
        | intro hcr hrv =>
        refine And.intro ?_ ?_
        . rw [hcr, mem_stripCompacted_iff]
          constructor
          . intro hm
            exact And.intro hm (And.intro (fun heq => hne (Fact.created.inj heq))
              (And.intro (fun heq => by cases heq) (fun _ heq => by cases heq)))
          . intro hm
            exact hm.1
        . intro n
          rw [hrv n, mem_stripCompacted_iff]
          constructor
          . intro hm
            exact And.intro hm (And.intro (fun heq => by cases heq)
              (And.intro (fun heq => by cases heq) (fun _ heq => hne (Fact.received.inj heq).1)))
          . intro hm
            exact hm.1

end KnowledgeLemmas

/-! ## Section 2: Configurations, 14-Rule DRL LTS, and Time-Indexed Executions -/

section OperationalSemantics

/-- Execution mode of an internal actor (`idle` waiting for messages, or `busy` executing). -/
inductive ActorMode where
  -- Actor is idle and may receive a message, compact facts, or take a snapshot.
  | idle
  -- Actor is busy and may spawn, send messages, send info/release, or go idle.
  | busy
  deriving DecidableEq, Repr

/-- Local runtime state of an internal actor. -/
structure ActorState where
  -- Current execution mode.
  mode : ActorMode
  -- Current local knowledge set.
  ks : KnowledgeSet
  deriving DecidableEq, Repr

/-- Asynchronous system or application message in transit. -/
inductive Msg where
  -- Application message carrying optional sender refob (`none` = external `null`) and refob payload.
  | app (src : Option Refob) (refs : List Refob)
  -- System `info(y, z, B)` message informing `z.target` that `z` was created using `y`.
  | info (viaRef : Refob) (newRef : Refob)
  -- System `release(x, n)` message announcing deactivation of `x` after `n` sent messages.
  | release (ref : Refob) (sentCount : Nat)
  deriving DecidableEq, Repr

/-- Global system configuration `(alpha, mu, rho, chi)` together with monotonic creation/release logs. -/
structure Config where
  -- Partial map from actor addresses to internal actor states.
  actors : ActorId -> Option ActorState
  -- Per-actor multiset (as list) of undelivered messages.
  msgs : ActorId -> List Msg
  -- Set of receptionist addresses exposed to external actors.
  rho : List ActorId
  -- Set of external actor addresses.
  chi : List ActorId
  -- Monotonic log of all internal and external actor addresses introduced so far.
  usedActors : List ActorId
  -- Monotonic log of all refobs created so far (for global token freshness and lifecycle).
  createdRefs : List Refob
  -- Monotonic log of all refobs whose `SendRelease` deactivation event has occurred.
  deactivatedRefs : List Refob
  -- Monotonic log of all refobs whose `Release` event has occurred.
  releasedRefs : List Refob
  -- Cumulative count of `app`/`info` messages sent along each refob.
  sentCnt : Refob -> Nat
  -- Cumulative count of `app`/`info` messages received along each refob.
  recvCnt : Refob -> Nat

/-- Initial configuration `hh [Phi]_A | empty ii_{empty, {E}}` with root actor and external actor
    (Section 4.2). -/
def initConfig (root ext : ActorId) (xTok yTok : Token) : Config :=
  let x : Refob := Refob.mk xTok root ext
  let y : Refob := Refob.mk yTok root root
  let phi0 : KnowledgeSet := [Fact.active x, Fact.created y, Fact.active y]
  { actors := fnUpdate (fun _ => none) root (some (ActorState.mk ActorMode.busy phi0))
    msgs := fun _ => []
    rho := []
    chi := [ext]
    usedActors := [root, ext]
    createdRefs := [x, y]
    deactivatedRefs := []
    releasedRefs := []
    sentCnt := fun _ => 0
    recvCnt := fun _ => 0 }

/-- Validity predicate for initial configurations (`root != ext` and `xTok != yTok`). -/
def IsInitConfig (cfg : Config) : Prop :=
  Exists fun root => Exists fun ext => Exists fun xTok => Exists fun yTok =>
    Not (root = ext) /\ Not (xTok = yTok) /\ cfg = initConfig root ext xTok yTok

/-- Transition event labels for all `14` DRL protocol rules (Figures 4-6). -/
inductive Event where
  -- `Spawn(x, A, B)`: busy `parent` spawns fresh `child` with refobs `xTok` and `yTok`.
  | spawn (xTok yTok : Token) (parent child : ActorId)
  -- `Send(x, ys, zs, A, B, Cs)`: busy `sender` sends `app(x, zs)` to `target`.
  | send (x : Refob) (ys : List Refob) (zToks : List Token) (sender target : ActorId) (cs : List ActorId)
  -- `Receive(x, B, R)`: idle `actor` consumes `app(src, refs)` and becomes busy.
  | receive (src : Option Refob) (actor : ActorId) (refs : List Refob)
  -- `Idle(A)`: busy `actor` becomes idle.
  | idle (actor : ActorId)
  -- `SendInfo(y, z, A, B, C)`: busy `sender` sends `info(y, z)` to `target` and drops `CreatedUsing`.
  | sendInfo (y z : Refob) (sender owner target : ActorId)
  -- `Info(y, z, B, C)`: idle `target` delivers `info(y, z)` and records `Created(z)`.
  | info (y z : Refob) (owner target : ActorId)
  -- `SendRelease(x, A, B)`: busy `sender` deactivates `x` and sends `release(x, n)` to `target`.
  | sendRelease (x : Refob) (sender target : ActorId) (n : Nat)
  -- `Release(x, A, B)`: idle `target` delivers `release(x, n)` once `Received(x, n)` holds.
  | release (x : Refob) (owner target : ActorId) (n : Nat)
  -- `Compaction(x, B, C)`: idle `target` deletes compacted facts for already-released `x`.
  | compaction (x : Refob) (owner target : ActorId)
  -- `Snapshot(A, Phi)`: idle `actor` emits local knowledge-set snapshot `Phi`.
  | snapshot (actor : ActorId) (Phi : KnowledgeSet)
  -- `In(x, A, R)`: external actor sends `app(src, refs)` to receptionist `target`.
  | inMsg (src : Option Refob) (target : ActorId) (zToks : List Token) (bs : List ActorId)
  -- `Out(x, B, R)`: delivers `app(src, refs)` to external `extTarget`, exposing targets as receptionists.
  | outMsg (src : Option Refob) (extTarget : ActorId) (refs : List Refob)
  -- `ReleaseOut(x, B)`: drops `release(x, n)` addressed to external `extTarget`.
  | releaseOut (x : Refob) (extTarget : ActorId) (n : Nat)
  -- `InfoOut(y, z, A, B, C)`: drops `info(y, z)` addressed to external `extTarget`.
  | infoOut (y z : Refob) (extTarget : ActorId)
  deriving DecidableEq, Repr

/-- Post-configuration for `Spawn`. -/
def spawnCfg (cfg : Config) (xTok yTok : Token) (parent child : ActorId)
    (Phi : KnowledgeSet) : Config :=
  let x : Refob := Refob.mk xTok parent child
  let y : Refob := Refob.mk yTok child child
  let phi' : KnowledgeSet := Fact.active x :: Phi
  let psi : KnowledgeSet := [Fact.created x, Fact.created y, Fact.active y]
  { cfg with
    actors := fnUpdate (fnUpdate cfg.actors parent (some (ActorState.mk ActorMode.busy phi')))
      child (some (ActorState.mk ActorMode.busy psi))
    usedActors := child :: cfg.usedActors
    createdRefs := x :: y :: cfg.createdRefs }

/-- Post-configuration for `Send`. -/
def sendCfg (cfg : Config) (x : Refob) (ys : List Refob) (zToks : List Token)
    (sender target : ActorId) (cs : List ActorId) (Phi : KnowledgeSet) : Config :=
  let zs : List Refob := (zToks.zip cs).map (fun tc => Refob.mk tc.1 target tc.2)
  let psi : List Fact := (ys.zip zs).map (fun yz => Fact.createdUsing yz.1 yz.2)
  let phi' : KnowledgeSet := psi ++ incSent x Phi
  { cfg with
    actors := fnUpdate cfg.actors sender (some (ActorState.mk ActorMode.busy phi'))
    msgs := fnUpdate cfg.msgs target (Msg.app (some x) zs :: cfg.msgs target)
    createdRefs := zs ++ cfg.createdRefs
    sentCnt := msAdd cfg.sentCnt x }

/-- Post-configuration for `Receive`. -/
def receiveCfg (cfg : Config) (src : Option Refob) (actor : ActorId) (refs : List Refob)
    (Phi : KnowledgeSet) : Config :=
  let activePsi : List Fact := refs.map Fact.active
  let phi' : KnowledgeSet :=
    activePsi ++ (match src with | some x => incRecv x Phi | none => Phi)
  { cfg with
    actors := fnUpdate cfg.actors actor (some (ActorState.mk ActorMode.busy phi'))
    msgs := fnUpdate cfg.msgs actor ((cfg.msgs actor).erase (Msg.app src refs))
    recvCnt := match src with | some x => msAdd cfg.recvCnt x | none => cfg.recvCnt }

/-- Post-configuration for `Idle`. -/
def idleCfg (cfg : Config) (actor : ActorId) (Phi : KnowledgeSet) : Config :=
  { cfg with actors := fnUpdate cfg.actors actor (some (ActorState.mk ActorMode.idle Phi)) }

/-- Post-configuration for `SendInfo`. -/
def sendInfoCfg (cfg : Config) (y z : Refob) (sender target : ActorId)
    (Phi : KnowledgeSet) : Config :=
  let phi' : KnowledgeSet := incSent y (stripCreatedUsing y z Phi)
  { cfg with
    actors := fnUpdate cfg.actors sender (some (ActorState.mk ActorMode.busy phi'))
    msgs := fnUpdate cfg.msgs target (Msg.info y z :: cfg.msgs target)
    sentCnt := msAdd cfg.sentCnt y }

/-- Post-configuration for `Info`. -/
def infoCfg (cfg : Config) (y z : Refob) (target : ActorId) (Phi : KnowledgeSet) : Config :=
  let phi' : KnowledgeSet := Fact.created z :: incRecv y Phi
  { cfg with
    actors := fnUpdate cfg.actors target (some (ActorState.mk ActorMode.idle phi'))
    msgs := fnUpdate cfg.msgs target ((cfg.msgs target).erase (Msg.info y z))
    recvCnt := msAdd cfg.recvCnt y }

/-- Post-configuration for `SendRelease`. -/
def sendReleaseCfg (cfg : Config) (x : Refob) (sender target : ActorId) (n : Nat)
    (Phi : KnowledgeSet) : Config :=
  let phi' : KnowledgeSet := stripActiveAndSent x Phi
  { cfg with
    actors := fnUpdate cfg.actors sender (some (ActorState.mk ActorMode.busy phi'))
    msgs := fnUpdate cfg.msgs target (Msg.release x n :: cfg.msgs target)
    deactivatedRefs := x :: cfg.deactivatedRefs }

/-- Post-configuration for `Release`. -/
def releaseCfg (cfg : Config) (x : Refob) (target : ActorId) (n : Nat)
    (Phi : KnowledgeSet) : Config :=
  let phi' : KnowledgeSet := Fact.released x :: Phi
  { cfg with
    actors := fnUpdate cfg.actors target (some (ActorState.mk ActorMode.idle phi'))
    msgs := fnUpdate cfg.msgs target ((cfg.msgs target).erase (Msg.release x n))
    releasedRefs := x :: cfg.releasedRefs }

/-- Post-configuration for `Compaction`. -/
def compactionCfg (cfg : Config) (x : Refob) (target : ActorId) (Phi : KnowledgeSet) : Config :=
  let phi' : KnowledgeSet := stripCompacted x Phi
  { cfg with
    actors := fnUpdate cfg.actors target (some (ActorState.mk ActorMode.idle phi')) }

/-- Post-configuration for `In`. -/
def inMsgCfg (cfg : Config) (src : Option Refob) (target : ActorId)
    (zToks : List Token) (bs : List ActorId) : Config :=
  let refs : List Refob := (zToks.zip bs).map (fun tb => Refob.mk tb.1 target tb.2)
  let newExt : List ActorId :=
    bs.filter (fun b => !(cfg.actors b).isSome && !(cfg.chi.contains b))
  { cfg with
    msgs := fnUpdate cfg.msgs target (Msg.app src refs :: cfg.msgs target)
    chi := newExt ++ cfg.chi
    usedActors := newExt ++ cfg.usedActors
    createdRefs := refs ++ cfg.createdRefs }

/-- Post-configuration for `Out`. -/
def outMsgCfg (cfg : Config) (src : Option Refob) (extTarget : ActorId)
    (refs : List Refob) : Config :=
  let newRho : List ActorId :=
    (refs.map Refob.target).filter (fun c => (cfg.actors c).isSome && !(cfg.rho.contains c))
  { cfg with
    msgs := fnUpdate cfg.msgs extTarget ((cfg.msgs extTarget).erase (Msg.app src refs))
    rho := newRho ++ cfg.rho }

/-- Single-step DRL transition relation `cfg ->^{ev} cfg'` covering all `14` rules (Figures 4-6). -/
inductive Step : Config -> Event -> Config -> Prop where
  | spawn {cfg : Config} {xTok yTok : Token} {parent child : ActorId} {Phi : KnowledgeSet} :
      cfg.actors parent = some (ActorState.mk ActorMode.busy Phi) ->
      Not (LMem child cfg.usedActors) ->
      Not (LMem xTok (cfg.createdRefs.map Refob.tok)) ->
      Not (LMem yTok (cfg.createdRefs.map Refob.tok)) ->
      Not (xTok = yTok) ->
      Step cfg (Event.spawn xTok yTok parent child) (spawnCfg cfg xTok yTok parent child Phi)
  | send {cfg : Config} {x : Refob} {ys : List Refob} {zToks : List Token}
      {sender target : ActorId} {cs : List ActorId} {Phi : KnowledgeSet} :
      cfg.actors sender = some (ActorState.mk ActorMode.busy Phi) ->
      x.owner = sender ->
      x.target = target ->
      Derives Phi (Fact.active x) ->
      ys.length = zToks.length ->
      zToks.length = cs.length ->
      zToks.Nodup ->
      (forall t, LMem t zToks -> Not (LMem t (cfg.createdRefs.map Refob.tok))) ->
      (forall p, LMem p (ys.zip cs) ->
        p.1.owner = sender /\ p.1.target = p.2 /\ Derives Phi (Fact.active p.1)) ->
      Step cfg (Event.send x ys zToks sender target cs)
        (sendCfg cfg x ys zToks sender target cs Phi)
  | receive {cfg : Config} {src : Option Refob} {actor : ActorId} {refs : List Refob}
      {Phi : KnowledgeSet} :
      cfg.actors actor = some (ActorState.mk ActorMode.idle Phi) ->
      LMem (Msg.app src refs) (cfg.msgs actor) ->
      Step cfg (Event.receive src actor refs) (receiveCfg cfg src actor refs Phi)
  | idle {cfg : Config} {actor : ActorId} {Phi : KnowledgeSet} :
      cfg.actors actor = some (ActorState.mk ActorMode.busy Phi) ->
      Step cfg (Event.idle actor) (idleCfg cfg actor Phi)
  | sendInfo {cfg : Config} {y z : Refob} {sender owner target : ActorId} {Phi : KnowledgeSet} :
      cfg.actors sender = some (ActorState.mk ActorMode.busy Phi) ->
      y.owner = sender ->
      y.target = target ->
      z.owner = owner ->
      z.target = target ->
      LMem (Fact.createdUsing y z) Phi ->
      Step cfg (Event.sendInfo y z sender owner target) (sendInfoCfg cfg y z sender target Phi)
  | info {cfg : Config} {y z : Refob} {owner target : ActorId} {Phi : KnowledgeSet} :
      cfg.actors target = some (ActorState.mk ActorMode.idle Phi) ->
      y.target = target ->
      z.owner = owner ->
      z.target = target ->
      LMem (Msg.info y z) (cfg.msgs target) ->
      Step cfg (Event.info y z owner target) (infoCfg cfg y z target Phi)
  | sendRelease {cfg : Config} {x : Refob} {sender target : ActorId} {n : Nat}
      {Phi : KnowledgeSet} :
      cfg.actors sender = some (ActorState.mk ActorMode.busy Phi) ->
      x.owner = sender ->
      x.target = target ->
      LMem (Fact.active x) Phi ->
      Derives Phi (Fact.sent x n) ->
      (forall y, Not (LMem (Fact.createdUsing x y) Phi)) ->
      Step cfg (Event.sendRelease x sender target n) (sendReleaseCfg cfg x sender target n Phi)
  | release {cfg : Config} {x : Refob} {owner target : ActorId} {n : Nat}
      {Phi : KnowledgeSet} :
      cfg.actors target = some (ActorState.mk ActorMode.idle Phi) ->
      x.owner = owner ->
      x.target = target ->
      LMem (Msg.release x n) (cfg.msgs target) ->
      Derives Phi (Fact.received x n) ->
      Step cfg (Event.release x owner target n) (releaseCfg cfg x target n Phi)
  | compaction {cfg : Config} {x : Refob} {owner target : ActorId} {Phi : KnowledgeSet} :
      cfg.actors target = some (ActorState.mk ActorMode.idle Phi) ->
      x.owner = owner ->
      x.target = target ->
      LMem (Fact.created x) Phi ->
      LMem (Fact.released x) Phi ->
      Step cfg (Event.compaction x owner target) (compactionCfg cfg x target Phi)
  | snapshot {cfg : Config} {actor : ActorId} {Phi : KnowledgeSet} :
      cfg.actors actor = some (ActorState.mk ActorMode.idle Phi) ->
      Step cfg (Event.snapshot actor Phi) cfg
  | inMsg {cfg : Config} {src : Option Refob} {target : ActorId}
      {zToks : List Token} {bs : List ActorId} :
      LMem target cfg.rho ->
      (src = none \/ Exists fun x => src = some x /\ LMem x cfg.createdRefs /\
        LMem x.owner cfg.chi /\ x.target = target) ->
      zToks.length = bs.length ->
      zToks.Nodup ->
      (forall t, LMem t zToks -> Not (LMem t (cfg.createdRefs.map Refob.tok))) ->
      (forall b, LMem b bs -> (cfg.actors b).isSome = true -> LMem b cfg.rho) ->
      Step cfg (Event.inMsg src target zToks bs) (inMsgCfg cfg src target zToks bs)
  | outMsg {cfg : Config} {src : Option Refob} {extTarget : ActorId} {refs : List Refob} :
      LMem extTarget cfg.chi ->
      LMem (Msg.app src refs) (cfg.msgs extTarget) ->
      Step cfg (Event.outMsg src extTarget refs) (outMsgCfg cfg src extTarget refs)
  | releaseOut {cfg : Config} {x : Refob} {extTarget : ActorId} {n : Nat} :
      LMem extTarget cfg.chi ->
      LMem (Msg.release x n) (cfg.msgs extTarget) ->
      Step cfg (Event.releaseOut x extTarget n)
        { cfg with
          msgs := fnUpdate cfg.msgs extTarget ((cfg.msgs extTarget).erase (Msg.release x n)) }
  | infoOut {cfg : Config} {y z : Refob} {extTarget : ActorId} :
      LMem extTarget cfg.chi ->
      LMem (Msg.info y z) (cfg.msgs extTarget) ->
      Step cfg (Event.infoOut y z extTarget)
        { cfg with
          msgs := fnUpdate cfg.msgs extTarget ((cfg.msgs extTarget).erase (Msg.info y z)) }

/-- Multi-step derivation relation `StepStar cfg1 cfg2` from an arbitrary configuration. -/
inductive StepStar : Config -> Config -> Prop where
  | refl (cfg : Config) : StepStar cfg cfg
  | tail {cfg1 cfg2 cfg3 : Config} {ev : Event} :
      StepStar cfg1 cfg2 -> Step cfg2 ev cfg3 -> StepStar cfg1 cfg3

/-- A configuration is reachable if it is derivable from a valid initial configuration. -/
def Reachable (cfg : Config) : Prop :=
  Exists fun cfg0 => IsInitConfig cfg0 /\ StepStar cfg0 cfg

/-- Time-indexed finite execution trace `kappa_0 ->^{e_0} kappa_1 -> ... ->^{e_{len-1}} kappa_{len}`
    starting from a valid initial configuration (Section 4.1). -/
structure Exec where
  -- Length (number of transitions) of the execution.
  len : Nat
  -- Configuration at time `t <= len`.
  cfgAt : Nat -> Config
  -- Transition event executed at step `t < len`.
  evAt : Nat -> Event
  -- Time `0` starts in a valid initial configuration.
  init_ok : IsInitConfig (cfgAt 0)
  -- Each step `t < len` advances from `cfgAt t` to `cfgAt (t + 1)` via `evAt t`.
  step_ok : forall t : Nat, t < len -> Step (cfgAt t) (evAt t) (cfgAt (t + 1))

/-- Convert a `StepStar` derivation from an initial configuration into a time-indexed `Exec`. -/
theorem reachable_to_exec {cfg : Config} (hreach : Reachable cfg) :
    Exists fun E : Exec => E.cfgAt E.len = cfg := by
  cases hreach with
  | intro cfg0 h0 =>
    cases h0 with
    | intro hinit hstar =>
      induction hstar with
      | refl =>
        refine Exists.intro
          { len := 0
            cfgAt := fun _ => cfg0
            evAt := fun _ => Event.idle 0
            init_ok := hinit
            step_ok := fun t ht => absurd ht (Nat.not_lt_zero t) } rfl
      | tail _ hstep ih =>
        rename_i post evStep _
        cases ih with
        | intro E hE =>
          refine Exists.intro
            { len := E.len + 1
              cfgAt := fun t => if t <= E.len then E.cfgAt t else post
              evAt := fun t => if t < E.len then E.evAt t else evStep
              init_ok := by
                have h0le : 0 <= E.len := Nat.zero_le E.len
                simp [h0le, E.init_ok]
              step_ok := fun t ht => by
                have htle : t <= E.len := Nat.lt_succ_iff.1 ht
                simp only [htle]
                cases Nat.lt_or_eq_of_le htle with
                | inl hlt =>
                  have ht1 : t + 1 <= E.len := hlt
                  simp only [hlt, ht1]
                  exact E.step_ok t hlt
                | inr heq =>
                  subst heq
                  have hnotlt : Not (E.len < E.len) := Nat.lt_irrefl E.len
                  have hnotle : Not (E.len + 1 <= E.len) := Nat.not_succ_le_self E.len
                  simp only [hnotlt, hnotle]
                  rw [hE]
                  exact hstep } ?_
          have hnotle : Not (E.len + 1 <= E.len) := Nat.not_succ_le_self E.len
          simp [hnotle]

/-- Convert a time-indexed `Exec` prefix `t <= E.len` back into `Reachable (E.cfgAt t)`. -/
theorem exec_cfgAt_reachable (E : Exec) {t : Nat} (ht : t <= E.len) : Reachable (E.cfgAt t) := by
  refine Exists.intro (E.cfgAt 0) (And.intro E.init_ok ?_)
  induction t with
  | zero => exact StepStar.refl (E.cfgAt 0)
  | succ k ih =>
    have hk : k < E.len := ht
    have hkle : k <= E.len := Nat.le_of_lt hk
    exact StepStar.tail (ih hkle) (E.step_ok k hk)

end OperationalSemantics

/-! ## Section 3: Lifecycle Invariants and Basic Properties (`Lemmas 4.1-4.3`) -/

section InvariantsAndBasicProperties

/-- Uniqueness invariant for stored `Sent(x, n)` facts in a knowledge set. -/
def FunctionalSent (Phi : KnowledgeSet) : Prop :=
  forall x n1 n2, LMem (Fact.sent x n1) Phi -> LMem (Fact.sent x n2) Phi -> n1 = n2

/-- Uniqueness invariant for stored `Received(x, n)` facts in a knowledge set. -/
def FunctionalRecv (Phi : KnowledgeSet) : Prop :=
  forall x n1 n2, LMem (Fact.received x n1) Phi -> LMem (Fact.received x n2) Phi -> n1 = n2

/-- Uniqueness of derived `Sent(x, n)` under `FunctionalSent`. -/
theorem derives_sent_unique {Phi : KnowledgeSet} (hf : FunctionalSent Phi) {x : Refob}
    {n1 n2 : Nat} (h1 : Derives Phi (Fact.sent x n1)) (h2 : Derives Phi (Fact.sent x n2)) :
    n1 = n2 := by
  cases h1 with
  | inl hm1 =>
    cases h2 with
    | inl hm2 => exact hf x n1 n2 hm1 hm2
    | inr hz2 =>
      exact absurd hm1 ((hasAnySentB_eq_false_iff Phi x).1 hz2.2 n1)
  | inr hz1 =>
    cases h2 with
    | inl hm2 =>
      exact absurd hm2 ((hasAnySentB_eq_false_iff Phi x).1 hz1.2 n2)
    | inr hz2 =>
      rw [hz1.1, hz2.1]

/-- Uniqueness of derived `Received(x, n)` under `FunctionalRecv`. -/
theorem derives_recv_unique {Phi : KnowledgeSet} (hf : FunctionalRecv Phi) {x : Refob}
    {n1 n2 : Nat} (h1 : Derives Phi (Fact.received x n1))
    (h2 : Derives Phi (Fact.received x n2)) : n1 = n2 := by
  cases h1 with
  | inl hm1 =>
    cases h2 with
    | inl hm2 => exact hf x n1 n2 hm1 hm2
    | inr hz2 =>
      exact absurd hm1 ((hasAnyRecvB_eq_false_iff Phi x).1 hz2.2 n1)
  | inr hz1 =>
    cases h2 with
    | inl hm2 =>
      exact absurd hm2 ((hasAnyRecvB_eq_false_iff Phi x).1 hz1.2 n2)
    | inr hz2 =>
      rw [hz1.1, hz2.1]

/-- Membership characterization for `incSent` under `FunctionalSent`. -/
theorem mem_incSent_iff {x : Refob} {Phi : KnowledgeSet} (hf : FunctionalSent Phi) {f : Fact} :
    LMem f (incSent x Phi) <->
      (forall n, f = Fact.sent x n ->
        Exists fun k => Derives Phi (Fact.sent x k) /\ n = k + 1) /\
      ((forall n, Not (f = Fact.sent x n)) -> LMem f Phi) := by
  unfold incSent
  cases hl : lookupSent? x Phi with
  | none =>
    have hnone := (lookupSent?_eq_none_iff (x := x) (Phi := Phi)).1 hl
    have hzero : Derives Phi (Fact.sent x 0) :=
      Or.inr (And.intro rfl ((hasAnySentB_eq_false_iff Phi x).2 hnone))
    simp only [List.mem_cons]
    constructor
    . intro hmem
      cases hmem with
      | inl heq =>
        subst heq
        refine And.intro ?_ (fun hne => absurd rfl (hne 1))
        intro n heqn
        have hn1 : n = 1 := (Fact.sent.inj heqn).2.symm
        exact Exists.intro 0 (And.intro hzero hn1)
      | inr htail =>
        refine And.intro ?_ (fun _ => htail)
        intro n heqn
        subst heqn
        exact absurd htail (hnone n)
    . intro h
      cases h with
      | intro hsent hother =>
        cases f with
        | sent y n =>
          cases hxy : (y == x)
          . exact Or.inr (hother (fun m heq => by
              have hyx : y = x := (Fact.sent.inj heq).1
              subst hyx
              simp at hxy))
          . have hyx : y = x := beq_iff_eq.1 hxy
            subst hyx
            cases hsent n rfl with
            | intro k hk =>
              have hk0 : k = 0 := derives_sent_unique hf hk.1 hzero
              rw [hk.2, hk0]
              exact Or.inl rfl
        | created _ | released _ | createdUsing _ _ | active _ | unreleased _ | received _ _ =>
          exact Or.inr (hother (fun _ heq => by cases heq))
  | some m =>
    have hm : LMem (Fact.sent x m) Phi := lookupSent?_eq_some_mem hl
    have hder : Derives Phi (Fact.sent x m) := Or.inl hm
    simp only [List.mem_cons]
    constructor
    . intro hmem
      cases hmem with
      | inl heq =>
        subst heq
        refine And.intro ?_ (fun hne => absurd rfl (hne (m + 1)))
        intro n heqn
        exact Exists.intro m (And.intro hder (Fact.sent.inj heqn).2.symm)
      | inr htail =>
        change LMem f (stripSent x Phi) at htail
        rw [mem_stripSent_iff] at htail
        refine And.intro ?_ (fun _ => htail.1)
        intro n heqn
        exact absurd heqn (htail.2 n)
    . intro h
      cases h with
      | intro hsent hother =>
        cases f with
        | sent y n =>
          cases hxy : (y == x)
          . have hyne : Not (y = x) := fun heq => by subst heq; simp at hxy
            have hmem := hother (fun k heq => hyne (Fact.sent.inj heq).1)
            exact Or.inr (mem_stripSent_iff.2 (And.intro hmem (fun k heq => hyne (Fact.sent.inj heq).1)))
          . have hyx : y = x := beq_iff_eq.1 hxy
            subst hyx
            cases hsent n rfl with
            | intro k hk =>
              have hkm : k = m := derives_sent_unique hf hk.1 hder
              rw [hk.2, hkm]
              exact Or.inl rfl
        | created _ | released _ | createdUsing _ _ | active _ | unreleased _ | received _ _ =>
          have hmem := hother (fun _ heq => by cases heq)
          exact Or.inr (mem_stripSent_iff.2 (And.intro hmem (fun _ heq => by cases heq)))

/-- `incSent` preserves `FunctionalSent`. -/
theorem incSent_functionalSent {x : Refob} {Phi : KnowledgeSet} (hf : FunctionalSent Phi) :
    FunctionalSent (incSent x Phi) := by
  intro y n1 n2 h1 h2
  rw [mem_incSent_iff hf] at h1 h2
  cases hyx : (y == x)
  . have hyne : Not (y = x) := fun heq => by subst heq; simp at hyx
    exact hf y n1 n2
      (h1.2 (fun _ heq => hyne (Fact.sent.inj heq).1))
      (h2.2 (fun _ heq => hyne (Fact.sent.inj heq).1))
  . have hyx' : y = x := beq_iff_eq.1 hyx
    subst hyx'
    cases h1.1 n1 rfl with
    | intro k1 hk1 =>
      cases h2.1 n2 rfl with
      | intro k2 hk2 =>
        have hk : k1 = k2 := derives_sent_unique hf hk1.1 hk2.1
        rw [hk1.2, hk2.2, hk]

/-- Membership characterization for `incRecv` under `FunctionalRecv`. -/
theorem mem_incRecv_iff {x : Refob} {Phi : KnowledgeSet} (hf : FunctionalRecv Phi) {f : Fact} :
    LMem f (incRecv x Phi) <->
      (forall n, f = Fact.received x n ->
        Exists fun k => Derives Phi (Fact.received x k) /\ n = k + 1) /\
      ((forall n, Not (f = Fact.received x n)) -> LMem f Phi) := by
  unfold incRecv
  cases hl : lookupRecv? x Phi with
  | none =>
    have hnone := (lookupRecv?_eq_none_iff (x := x) (Phi := Phi)).1 hl
    have hzero : Derives Phi (Fact.received x 0) :=
      Or.inr (And.intro rfl ((hasAnyRecvB_eq_false_iff Phi x).2 hnone))
    simp only [List.mem_cons]
    constructor
    . intro hmem
      cases hmem with
      | inl heq =>
        subst heq
        refine And.intro ?_ (fun hne => absurd rfl (hne 1))
        intro n heqn
        have hn1 : n = 1 := (Fact.received.inj heqn).2.symm
        exact Exists.intro 0 (And.intro hzero hn1)
      | inr htail =>
        refine And.intro ?_ (fun _ => htail)
        intro n heqn
        subst heqn
        exact absurd htail (hnone n)
    . intro h
      cases h with
      | intro hrecv hother =>
        cases f with
        | received y n =>
          cases hxy : (y == x)
          . exact Or.inr (hother (fun m heq => by
              have hyx : y = x := (Fact.received.inj heq).1
              subst hyx
              simp at hxy))
          . have hyx : y = x := beq_iff_eq.1 hxy
            subst hyx
            cases hrecv n rfl with
            | intro k hk =>
              have hk0 : k = 0 := derives_recv_unique hf hk.1 hzero
              rw [hk.2, hk0]
              exact Or.inl rfl
        | created _ | released _ | createdUsing _ _ | active _ | unreleased _ | sent _ _ =>
          exact Or.inr (hother (fun _ heq => by cases heq))
  | some m =>
    have hm : LMem (Fact.received x m) Phi := lookupRecv?_eq_some_mem hl
    have hder : Derives Phi (Fact.received x m) := Or.inl hm
    simp only [List.mem_cons]
    constructor
    . intro hmem
      cases hmem with
      | inl heq =>
        subst heq
        refine And.intro ?_ (fun hne => absurd rfl (hne (m + 1)))
        intro n heqn
        exact Exists.intro m (And.intro hder (Fact.received.inj heqn).2.symm)
      | inr htail =>
        change LMem f (stripRecv x Phi) at htail
        rw [mem_stripRecv_iff] at htail
        refine And.intro ?_ (fun _ => htail.1)
        intro n heqn
        exact absurd heqn (htail.2 n)
    . intro h
      cases h with
      | intro hrecv hother =>
        cases f with
        | received y n =>
          cases hxy : (y == x)
          . have hyne : Not (y = x) := fun heq => by subst heq; simp at hxy
            have hmem := hother (fun k heq => hyne (Fact.received.inj heq).1)
            exact Or.inr (mem_stripRecv_iff.2 (And.intro hmem (fun k heq => hyne (Fact.received.inj heq).1)))
          . have hyx : y = x := beq_iff_eq.1 hxy
            subst hyx
            cases hrecv n rfl with
            | intro k hk =>
              have hkm : k = m := derives_recv_unique hf hk.1 hder
              rw [hk.2, hkm]
              exact Or.inl rfl
        | created _ | released _ | createdUsing _ _ | active _ | unreleased _ | sent _ _ =>
          have hmem := hother (fun _ heq => by cases heq)
          exact Or.inr (mem_stripRecv_iff.2 (And.intro hmem (fun _ heq => by cases heq)))

/-- `incRecv` preserves `FunctionalRecv`. -/
theorem incRecv_functionalRecv {x : Refob} {Phi : KnowledgeSet} (hf : FunctionalRecv Phi) :
    FunctionalRecv (incRecv x Phi) := by
  intro y n1 n2 h1 h2
  rw [mem_incRecv_iff hf] at h1 h2
  cases hyx : (y == x)
  . have hyne : Not (y = x) := fun heq => by subst heq; simp at hyx
    exact hf y n1 n2
      (h1.2 (fun _ heq => hyne (Fact.received.inj heq).1))
      (h2.2 (fun _ heq => hyne (Fact.received.inj heq).1))
  . have hyx' : y = x := beq_iff_eq.1 hyx
    subst hyx'
    cases h1.1 n1 rfl with
    | intro k1 hk1 =>
      cases h2.1 n2 rfl with
      | intro k2 hk2 =>
        have hk : k1 = k2 := derives_recv_unique hf hk1.1 hk2.1
        rw [hk1.2, hk2.2, hk]

/-- Predicate picking out `app(some x, _)` and `info x _` messages along refob `x`. -/
def isAppOrInfoAlongB (x : Refob) : Msg -> Bool
  | .app (some y) _ => y == x
  | .info y _ => y == x
  | _ => false

/-- Number of `app`/`info` messages along `x` present in message list `ms`. -/
def countAlong (x : Refob) (ms : List Msg) : Nat :=
  (ms.filter (isAppOrInfoAlongB x)).length

/-- Removing an element from a list decreases its filtered length by `1` iff the predicate holds. -/
theorem length_filter_erase {alpha : Type} [DecidableEq alpha] (p : alpha -> Bool)
    {x : alpha} {l : List alpha} (hx : LMem x l) :
    ((l.erase x).filter p).length + (if p x then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hyx : y = x
    . subst hyx
      rw [List.erase_cons_head, List.filter_cons]
      cases hp : p y
      . simp
      . simp
    . have hne : Not ((y == x) = true) := fun h => hyx (beq_iff_eq.1 h)
      have hx' : LMem x ys := by
        cases hx with
        | head => exact absurd rfl hyx
        | tail _ hm => exact hm
      rw [List.erase_cons_tail hne, List.filter_cons, List.filter_cons]
      have hrec := ih hx'
      cases hp : p y
      . simp [hrec]
      . simp; omega

/-- `countAlong` increases by `1` on `cons` iff `isAppOrInfoAlongB x m = true`. -/
theorem countAlong_cons (x : Refob) (m : Msg) (ms : List Msg) :
    countAlong x (m :: ms) = countAlong x ms + (if isAppOrInfoAlongB x m then 1 else 0) := by
  unfold countAlong
  rw [List.filter_cons]
  cases hm : isAppOrInfoAlongB x m
  . simp
  . simp

/-- `countAlong` drops by `1` on `erase` when `m in ms`. -/
theorem countAlong_erase (x : Refob) {m : Msg} {ms : List Msg} (hm : LMem m ms) :
    countAlong x (ms.erase m) + (if isAppOrInfoAlongB x m then 1 else 0) = countAlong x ms :=
  length_filter_erase (isAppOrInfoAlongB x) hm

/-- If `m in ms` is an `app`/`info` message along `x`, then `0 < countAlong x ms`. -/
theorem countAlong_pos_of_mem {x : Refob} {m : Msg} {ms : List Msg}
    (hm : LMem m ms) (ha : isAppOrInfoAlongB x m = true) : 0 < countAlong x ms := by
  have h := countAlong_erase x hm
  rw [ha] at h
  simp only [ite_true] at h
  omega

/-- Refob `x` is unreleased in configuration `cfg` iff it has been created and not released. -/
def UnreleasedInCfg (cfg : Config) (x : Refob) : Prop :=
  LMem x cfg.createdRefs /\ Not (LMem x cfg.releasedRefs)

/-- Global structural invariant preserved by every DRL transition from `initConfig`. -/
structure CfgInv (cfg : Config) : Prop where
  actors_used : forall A st, cfg.actors A = some st -> LMem A cfg.usedActors
  chi_used : forall A, LMem A cfg.chi -> LMem A cfg.usedActors
  rho_internal : forall A, LMem A cfg.rho -> (cfg.actors A).isSome = true
  disjoint_chi : forall A, (cfg.actors A).isSome = true -> Not (LMem A cfg.chi)
  refs_endpoints : forall x, LMem x cfg.createdRefs ->
    ((cfg.actors x.owner).isSome = true \/ LMem x.owner cfg.chi) /\
    ((cfg.actors x.target).isSome = true \/ LMem x.target cfg.chi)
  tok_unique : forall x y, LMem x cfg.createdRefs -> LMem y cfg.createdRefs ->
    x.tok = y.tok -> x = y
  deact_subset : forall x, LMem x cfg.deactivatedRefs -> LMem x cfg.createdRefs
  deact_internal_owner : forall x, LMem x cfg.deactivatedRefs -> (cfg.actors x.owner).isSome = true
  rel_subset_deact : forall x, LMem x cfg.releasedRefs -> LMem x cfg.deactivatedRefs
  rel_internal_target : forall x, LMem x cfg.releasedRefs -> (cfg.actors x.target).isSome = true
  facts_active : forall A st x, cfg.actors A = some st -> LMem (Fact.active x) st.ks ->
    LMem x cfg.createdRefs /\ Not (LMem x cfg.deactivatedRefs) /\ x.owner = A
  facts_created : forall A st x, cfg.actors A = some st -> LMem (Fact.created x) st.ks ->
    LMem x cfg.createdRefs /\ x.target = A
  facts_released : forall A st x, cfg.actors A = some st -> LMem (Fact.released x) st.ks ->
    LMem x cfg.releasedRefs /\ x.target = A
  facts_createdUsing : forall A st y z, cfg.actors A = some st ->
    LMem (Fact.createdUsing y z) st.ks ->
    LMem y cfg.createdRefs /\ LMem z cfg.createdRefs /\ y.owner = A /\
      y.target = z.target /\ LMem (Fact.active y) st.ks
  facts_sent : forall A st x n, cfg.actors A = some st -> LMem (Fact.sent x n) st.ks ->
    LMem x cfg.createdRefs /\ x.owner = A /\ LMem (Fact.active x) st.ks
  facts_recv : forall A st x n, cfg.actors A = some st -> LMem (Fact.received x n) st.ks ->
    LMem x cfg.createdRefs /\ x.target = A
  func_sent : forall A st, cfg.actors A = some st -> FunctionalSent st.ks
  func_recv : forall A st, cfg.actors A = some st -> FunctionalRecv st.ks
  no_stored_unrel : forall A st x, cfg.actors A = some st -> Not (LMem (Fact.unreleased x) st.ks)
  sent_eq_cnt : forall A st x, cfg.actors A = some st ->
    LMem x cfg.createdRefs -> x.owner = A -> Not (LMem x cfg.deactivatedRefs) ->
    forall n, Derives st.ks (Fact.sent x n) <-> n = cfg.sentCnt x
  recv_eq_cnt : forall B st x, cfg.actors B = some st ->
    LMem x cfg.createdRefs -> x.target = B -> Not (LMem x cfg.releasedRefs) ->
    forall n, Derives st.ks (Fact.received x n) <-> n = cfg.recvCnt x
  count_balance : forall x, LMem x cfg.createdRefs ->
    (cfg.actors x.owner).isSome = true -> (cfg.actors x.target).isSome = true ->
    countAlong x (cfg.msgs x.target) + cfg.recvCnt x = cfg.sentCnt x
  msgs_app : forall B src refs, LMem (Msg.app src refs) (cfg.msgs B) ->
    ((cfg.actors B).isSome = true \/ LMem B cfg.chi) /\
    (match src with
     | some x => LMem x cfg.createdRefs /\ Not (LMem x cfg.releasedRefs) /\ x.target = B
     | none => LMem B cfg.rho) /\
    (forall z, LMem z refs -> LMem z cfg.createdRefs /\ z.owner = B /\
      Not (LMem z cfg.deactivatedRefs) /\
      (forall st, cfg.actors B = some st -> Not (LMem (Fact.active z) st.ks)) /\
      (cfg.msgs B).count (Msg.app src refs) = 1 /\
      (forall A' src' refs', LMem (Msg.app src' refs') (cfg.msgs A') ->
        LMem z refs' -> A' = B /\ src' = src /\ refs' = refs))
  msgs_info : forall C y z, LMem (Msg.info y z) (cfg.msgs C) ->
    ((cfg.actors C).isSome = true \/ LMem C cfg.chi) /\
    LMem y cfg.createdRefs /\ LMem z cfg.createdRefs /\ y.target = C /\ z.target = C /\
    Not (LMem y cfg.releasedRefs)
  msgs_release : forall B x n, LMem (Msg.release x n) (cfg.msgs B) ->
    ((cfg.actors B).isSome = true \/ LMem B cfg.chi) /\
    LMem x cfg.createdRefs /\ x.target = B /\ LMem x cfg.deactivatedRefs /\
    Not (LMem x cfg.releasedRefs) /\ (cfg.actors x.owner).isSome = true /\
    n = cfg.sentCnt x

end InvariantsAndBasicProperties

section InvariantHelpers

/-- Helper: a token absent from `refs.map Refob.tok` cannot equal `x.tok` for any `x` in `refs`. -/
theorem tok_not_mem_createdRefs_of_not_map {tok : Token} {refs : List Refob}
    (h : Not (LMem tok (refs.map Refob.tok))) {x : Refob} (hx : LMem x refs) :
    Not (x.tok = tok) := by
  intro heq
  apply h
  rw [<- heq]
  exact List.mem_map.2 (Exists.intro x (And.intro hx rfl))

/-- Helper: characterize membership in `(zToks.zip cs).map (fun tc => Refob.mk tc.1 owner tc.2)`. -/
theorem zip_refob_mem_toks {zToks : List Token} {cs : List ActorId} {owner : ActorId}
    (hlen : zToks.length = cs.length) {z : Refob}
    (hz : LMem z ((zToks.zip cs).map (fun tc => Refob.mk tc.1 owner tc.2))) :
    LMem z.tok zToks /\ z.owner = owner /\ LMem z.target cs := by
  induction zToks generalizing cs with
  | nil =>
    cases cs with
    | nil => cases hz
    | cons _ _ => cases hlen
  | cons t ts ih =>
    cases cs with
    | nil => cases hlen
    | cons c cs' =>
      simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hz
      cases hz with
      | inl heq =>
        rw [heq]
        exact And.intro (List.Mem.head _) (And.intro rfl (List.Mem.head _))
      | inr htail =>
        have hrec := ih (Nat.succ.inj hlen) htail
        exact And.intro (List.Mem.tail _ hrec.1) (And.intro hrec.2.1 (List.Mem.tail _ hrec.2.2))

/-- Helper: distinctness of tokens in `zToks` forces unique `Refob`s in `(zToks.zip cs).map ...`. -/
theorem zip_refob_tok_inj {zToks : List Token} {cs : List ActorId} {owner : ActorId}
    (hlen : zToks.length = cs.length) (hnodup : zToks.Nodup) {a b : Refob}
    (ha : LMem a ((zToks.zip cs).map (fun tc => Refob.mk tc.1 owner tc.2)))
    (hb : LMem b ((zToks.zip cs).map (fun tc => Refob.mk tc.1 owner tc.2)))
    (htok : a.tok = b.tok) : a = b := by
  induction zToks generalizing cs with
  | nil =>
    cases cs with
    | nil => cases ha
    | cons _ _ => cases hlen
  | cons t ts ih =>
    cases cs with
    | nil => cases hlen
    | cons c cs' =>
      rw [List.nodup_cons] at hnodup
      simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at ha hb
      cases ha with
      | inl ha0 =>
        cases hb with
        | inl hb0 => rw [ha0, hb0]
        | inr hb1 =>
          have hbt := (zip_refob_mem_toks (Nat.succ.inj hlen) hb1).1
          rw [ha0] at htok
          rw [<- htok] at hbt
          exact absurd hbt hnodup.1
      | inr ha1 =>
        cases hb with
        | inl hb0 =>
          have hat := (zip_refob_mem_toks (Nat.succ.inj hlen) ha1).1
          rw [hb0] at htok
          rw [htok] at hat
          exact absurd hat hnodup.1
        | inr hb1 => exact ih (Nat.succ.inj hlen) hnodup.2 ha1 hb1

/-- Helper: match created `CreatedUsing(y, z)` facts back to paired `(ys, cs)` entries in `Send`. -/
theorem mem_zip_createdUsing_spec {ys : List Refob} {zToks : List Token}
    {cs : List ActorId} {target : ActorId}
    (h1 : ys.length = zToks.length) (h2 : zToks.length = cs.length)
    {y z : Refob}
    (hmem : LMem (Fact.createdUsing y z)
      ((ys.zip ((zToks.zip cs).map (fun tc => Refob.mk tc.1 target tc.2))).map
        (fun yz => Fact.createdUsing yz.1 yz.2))) :
    Exists fun c => LMem (y, c) (ys.zip cs) /\
      LMem z ((zToks.zip cs).map (fun tc => Refob.mk tc.1 target tc.2)) /\ z.target = c := by
  induction ys generalizing zToks cs with
  | nil => cases hmem
  | cons yh yts ih =>
    cases zToks with
    | nil => cases h1
    | cons th tts =>
      cases cs with
      | nil => cases h2
      | cons ch cts =>
        simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hmem
        cases hmem with
        | inl heq =>
          have hy := (Fact.createdUsing.inj heq).1
          have hz := (Fact.createdUsing.inj heq).2
          subst hy hz
          exact Exists.intro ch (And.intro (List.Mem.head _) (And.intro (List.Mem.head _) rfl))
        | inr htail =>
          have hrec := ih (Nat.succ.inj h1) (Nat.succ.inj h2) htail
          cases hrec with
          | intro c hc =>
            exact Exists.intro c (And.intro (List.Mem.tail _ hc.1)
              (And.intro (List.Mem.tail _ hc.2.1) hc.2.2))

/-- Helper: derived `Sent(y, n)` counts after `incSent x Phi`. -/
theorem derives_sent_of_incSent {x y : Refob} {Phi : KnowledgeSet}
    (hf : FunctionalSent Phi) (k : Nat) (hder : Derives Phi (Fact.sent y k)) :
    forall n, Derives (incSent x Phi) (Fact.sent y n) <->
      n = (if y = x then k + 1 else k) := by
  intro n
  by_cases hyx : y = x
  . subst hyx
    simp only [ite_true]
    constructor
    . intro hn
      cases hn with
      | inl hmem =>
        rw [mem_incSent_iff hf] at hmem
        cases hmem.1 n rfl with
        | intro k' hk' =>
          have heq := derives_sent_unique hf hk'.1 hder
          rw [hk'.2, heq]
      | inr hzero =>
        exfalso
        have hnot := (hasAnySentB_eq_false_iff (incSent y Phi) y).1 hzero.2
        have hex : Exists fun m => LMem (Fact.sent y m) (incSent y Phi) := by
          unfold incSent
          cases hl : lookupSent? y Phi with
          | none => exact Exists.intro 1 (List.Mem.head _)
          | some m => exact Exists.intro (m + 1) (List.Mem.head _)
        cases hex with
        | intro m hm => exact hnot m hm
    . intro heq
      subst heq
      apply Or.inl
      rw [mem_incSent_iff hf]
      exact And.intro (fun m hm => Exists.intro k (And.intro hder (Fact.sent.inj hm).2.symm))
        (fun hno => absurd rfl (hno (k + 1)))
  . simp only [hyx, ite_false]
    have hmem_iff : forall m, LMem (Fact.sent y m) (incSent x Phi) <-> LMem (Fact.sent y m) Phi := by
      intro m
      rw [mem_incSent_iff hf]
      constructor
      . intro h; exact h.2 (fun _ heq => hyx (Fact.sent.inj heq).1)
      . intro h; exact And.intro (fun _ heq => absurd (Fact.sent.inj heq).1 hyx) (fun _ => h)
    have hnone_iff : hasAnySentB (incSent x Phi) y = false <-> hasAnySentB Phi y = false := by
      rw [hasAnySentB_eq_false_iff, hasAnySentB_eq_false_iff]
      constructor
      . intro h m hm; exact h m ((hmem_iff m).2 hm)
      . intro h m hm; exact h m ((hmem_iff m).1 hm)
    constructor
    . intro hn
      have hn' : Derives Phi (Fact.sent y n) := by
        cases hn with
        | inl hm => exact Or.inl ((hmem_iff n).1 hm)
        | inr hz => exact Or.inr (And.intro hz.1 (hnone_iff.1 hz.2))
      exact derives_sent_unique hf hn' hder
    . intro heq
      subst heq
      cases hder with
      | inl hm => exact Or.inl ((hmem_iff n).2 hm)
      | inr hz => exact Or.inr (And.intro hz.1 (hnone_iff.2 hz.2))

/-- Helper: derived `Received(y, n)` counts after `incRecv x Phi`. -/
theorem derives_recv_of_incRecv {x y : Refob} {Phi : KnowledgeSet}
    (hf : FunctionalRecv Phi) (k : Nat) (hder : Derives Phi (Fact.received y k)) :
    forall n, Derives (incRecv x Phi) (Fact.received y n) <->
      n = (if y = x then k + 1 else k) := by
  intro n
  by_cases hyx : y = x
  . subst hyx
    simp only [ite_true]
    constructor
    . intro hn
      cases hn with
      | inl hmem =>
        rw [mem_incRecv_iff hf] at hmem
        cases hmem.1 n rfl with
        | intro k' hk' =>
          have heq := derives_recv_unique hf hk'.1 hder
          rw [hk'.2, heq]
      | inr hzero =>
        exfalso
        have hnot := (hasAnyRecvB_eq_false_iff (incRecv y Phi) y).1 hzero.2
        have hex : Exists fun m => LMem (Fact.received y m) (incRecv y Phi) := by
          unfold incRecv
          cases hl : lookupRecv? y Phi with
          | none => exact Exists.intro 1 (List.Mem.head _)
          | some m => exact Exists.intro (m + 1) (List.Mem.head _)
        cases hex with
        | intro m hm => exact hnot m hm
    . intro heq
      subst heq
      apply Or.inl
      rw [mem_incRecv_iff hf]
      exact And.intro (fun m hm => Exists.intro k (And.intro hder (Fact.received.inj hm).2.symm))
        (fun hno => absurd rfl (hno (k + 1)))
  . simp only [hyx, ite_false]
    have hmem_iff : forall m, LMem (Fact.received y m) (incRecv x Phi) <-> LMem (Fact.received y m) Phi := by
      intro m
      rw [mem_incRecv_iff hf]
      constructor
      . intro h; exact h.2 (fun _ heq => hyx (Fact.received.inj heq).1)
      . intro h; exact And.intro (fun _ heq => absurd (Fact.received.inj heq).1 hyx) (fun _ => h)
    have hnone_iff : hasAnyRecvB (incRecv x Phi) y = false <-> hasAnyRecvB Phi y = false := by
      rw [hasAnyRecvB_eq_false_iff, hasAnyRecvB_eq_false_iff]
      constructor
      . intro h m hm; exact h m ((hmem_iff m).2 hm)
      . intro h m hm; exact h m ((hmem_iff m).1 hm)
    constructor
    . intro hn
      have hn' : Derives Phi (Fact.received y n) := by
        cases hn with
        | inl hm => exact Or.inl ((hmem_iff n).1 hm)
        | inr hz => exact Or.inr (And.intro hz.1 (hnone_iff.1 hz.2))
      exact derives_recv_unique hf hn' hder
    . intro heq
      subst heq
      cases hder with
      | inl hm => exact Or.inl ((hmem_iff n).2 hm)
      | inr hz => exact Or.inr (And.intro hz.1 (hnone_iff.2 hz.2))

/-- Every valid initial configuration satisfies `CfgInv`. -/
theorem init_cfgInv {cfg : Config} (hinit : IsInitConfig cfg) : CfgInv cfg := by
  cases hinit with | intro root hinit1 =>
  cases hinit1 with | intro ext hinit2 =>
  cases hinit2 with | intro xTok hinit3 =>
  cases hinit3 with | intro yTok hinit4 =>
  cases hinit4 with | intro hne hinit5 =>
  cases hinit5 with | intro htok heqcfg =>
  subst heqcfg
  refine
    { actors_used := fun A st hA => by
        by_cases har : A = root
        . subst har; exact List.Mem.head _
        . simp only [initConfig] at hA; rw [fnUpdate_ne _ har] at hA; cases hA
      chi_used := fun A hA => by
        simp only [initConfig, List.mem_cons, List.not_mem_nil, or_false] at hA
        rw [hA]; exact List.Mem.tail _ (List.Mem.head _)
      rho_internal := fun A hA => by cases hA
      disjoint_chi := fun A hA hchi => by
        simp only [initConfig, List.mem_cons, List.not_mem_nil, or_false] at hchi
        subst hchi
        simp only [initConfig] at hA
        rw [fnUpdate_ne _ (Ne.symm hne)] at hA
        cases hA
      refs_endpoints := fun x hx => by
        simp only [initConfig, List.mem_cons, List.not_mem_nil, or_false] at hx
        cases hx with
        | inl hx1 =>
          rw [hx1]
          exact And.intro (Or.inl (by simp [initConfig, fnUpdate_same]))
            (Or.inr (List.Mem.head _))
        | inr hy1 =>
          rw [hy1]
          exact And.intro (Or.inl (by simp [initConfig, fnUpdate_same]))
            (Or.inl (by simp [initConfig, fnUpdate_same]))
      tok_unique := fun x y hx hy heq => by
        simp only [initConfig, List.mem_cons, List.not_mem_nil, or_false] at hx hy
        cases hx with
        | inl hx1 =>
          cases hy with
          | inl hy1 => rw [hx1, hy1]
          | inr hy1 => rw [hx1, hy1] at heq; exact absurd heq htok
        | inr hx1 =>
          cases hy with
          | inl hy1 => rw [hx1, hy1] at heq; exact absurd heq.symm htok
          | inr hy1 => rw [hx1, hy1]
      deact_subset := fun _ hx => by cases hx
      deact_internal_owner := fun _ hx => by cases hx
      rel_subset_deact := fun _ hx => by cases hx
      rel_internal_target := fun _ hx => by cases hx
      facts_active := fun A st x hA hx => by
        by_cases har : A = root
        . subst har
          simp only [initConfig, fnUpdate_same, Option.some.injEq] at hA
          subst hA
          simp only [LMem, List.mem_cons, List.not_mem_nil, or_false] at hx
          cases hx with
          | inl h1 =>
            rw [Fact.active.inj h1]
            exact And.intro (List.Mem.head _) (And.intro (by intro h; cases h) rfl)
          | inr h2 =>
            cases h2 with
            | inl h3 => cases h3
            | inr h3 =>
              rw [Fact.active.inj h3]
              exact And.intro (List.Mem.tail _ (List.Mem.head _))
                (And.intro (by intro h; cases h) rfl)
        . simp only [initConfig] at hA; rw [fnUpdate_ne _ har] at hA; cases hA
      facts_created := fun A st x hA hx => by
        by_cases har : A = root
        . subst har
          simp only [initConfig, fnUpdate_same, Option.some.injEq] at hA
          subst hA
          simp only [LMem, List.mem_cons, List.not_mem_nil, or_false] at hx
          cases hx with
          | inl h1 => cases h1
          | inr h2 =>
            cases h2 with
            | inl h3 => rw [Fact.created.inj h3]; exact And.intro (List.Mem.tail _ (List.Mem.head _)) rfl
            | inr h3 => cases h3
        . simp only [initConfig] at hA; rw [fnUpdate_ne _ har] at hA; cases hA
      facts_released := fun A st x hA hx => by
        by_cases har : A = root
        . subst har
          simp only [initConfig, fnUpdate_same, Option.some.injEq] at hA
          subst hA
          simp [LMem] at hx
        . simp only [initConfig] at hA; rw [fnUpdate_ne _ har] at hA; cases hA
      facts_createdUsing := fun A st y z hA hyz => by
        by_cases har : A = root
        . subst har
          simp only [initConfig, fnUpdate_same, Option.some.injEq] at hA
          subst hA
          simp [LMem] at hyz
        . simp only [initConfig] at hA; rw [fnUpdate_ne _ har] at hA; cases hA
      facts_sent := fun A st x n hA hx => by
        by_cases har : A = root
        . subst har
          simp only [initConfig, fnUpdate_same, Option.some.injEq] at hA
          subst hA
          simp [LMem] at hx
        . simp only [initConfig] at hA; rw [fnUpdate_ne _ har] at hA; cases hA
      facts_recv := fun A st x n hA hx => by
        by_cases har : A = root
        . subst har
          simp only [initConfig, fnUpdate_same, Option.some.injEq] at hA
          subst hA
          simp [LMem] at hx
        . simp only [initConfig] at hA; rw [fnUpdate_ne _ har] at hA; cases hA
      func_sent := fun A st hA x n1 n2 h1 h2 => by
        by_cases har : A = root
        . subst har
          simp only [initConfig, fnUpdate_same, Option.some.injEq] at hA
          subst hA
          simp [LMem] at h1
        . simp only [initConfig] at hA; rw [fnUpdate_ne _ har] at hA; cases hA
      func_recv := fun A st hA x n1 n2 h1 h2 => by
        by_cases har : A = root
        . subst har
          simp only [initConfig, fnUpdate_same, Option.some.injEq] at hA
          subst hA
          simp [LMem] at h1
        . simp only [initConfig] at hA; rw [fnUpdate_ne _ har] at hA; cases hA
      no_stored_unrel := fun A st x hA hx => by
        by_cases har : A = root
        . subst har
          simp only [initConfig, fnUpdate_same, Option.some.injEq] at hA
          subst hA
          simp [LMem] at hx
        . simp only [initConfig] at hA; rw [fnUpdate_ne _ har] at hA; cases hA
      sent_eq_cnt := fun A st x hA _ _ _ n => by
        by_cases har : A = root
        . subst har
          simp only [initConfig, fnUpdate_same, Option.some.injEq] at hA
          subst hA
          constructor
          . intro hder
            cases hder with
            | inl hm => simp [LMem] at hm
            | inr hz => exact hz.1
          . intro hn; rw [hn]; exact Or.inr (And.intro rfl rfl)
        . simp only [initConfig] at hA; rw [fnUpdate_ne _ har] at hA; cases hA
      recv_eq_cnt := fun B st x hB _ _ _ n => by
        by_cases har : B = root
        . subst har
          simp only [initConfig, fnUpdate_same, Option.some.injEq] at hB
          subst hB
          constructor
          . intro hder
            cases hder with
            | inl hm => simp [LMem] at hm
            | inr hz => exact hz.1
          . intro hn; rw [hn]; exact Or.inr (And.intro rfl rfl)
        . simp only [initConfig] at hB; rw [fnUpdate_ne _ har] at hB; cases hB
      count_balance := fun x _ _ _ => by simp [initConfig, countAlong]
      msgs_app := fun B src refs hm => by cases hm
      msgs_info := fun C y z hm => by cases hm
      msgs_release := fun B x n hm => by cases hm }

end InvariantHelpers

section PreservationProofs

/-- Helper: any element remaining in `l.erase y` belonged to `l`. -/
theorem erase_mem_of_ne {alpha : Type} [DecidableEq alpha] {x y : alpha} {l : List alpha}
    (hmem : LMem x (l.erase y)) : LMem x l :=
  List.mem_of_mem_erase hmem

/-- Helper: erasing `y` preserves membership of every `x != y`. -/
theorem erase_other_mem {alpha : Type} [DecidableEq alpha] {x y : alpha} {l : List alpha}
    (hne : Not (x = y)) (hx : LMem x l) : LMem x (l.erase y) := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    by_cases hzy : z = y
    . subst hzy
      rw [List.erase_cons_head]
      cases hx with
      | head => exact absurd rfl hne
      | tail _ htail => exact htail
    . have hnz : Not ((z == y) = true) := fun h => hzy (beq_iff_eq.1 h)
      rw [List.erase_cons_tail hnz]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ htail => exact List.Mem.tail _ (ih htail)

/-- Helper: domain characterization of `fnUpdate f k (some v)`. -/
theorem isSome_fnUpdate_same {alpha beta : Type} [DecidableEq alpha]
    (f : alpha -> Option beta) (k : alpha) (v : beta) (x : alpha) :
    (fnUpdate f k (some v) x).isSome = true <-> (x = k \/ (f x).isSome = true) := by
  by_cases hxk : x = k
  . subst hxk; simp [fnUpdate_same]
  . simp [fnUpdate_ne _ hxk, hxk]

/-- Helper: `fnUpdate f k (some v)` preserves domain whenever `k` is already in domain. -/
theorem isSome_fnUpdate_of_isSome {alpha beta : Type} [DecidableEq alpha]
    (f : alpha -> Option beta) {k : alpha} (hk : (f k).isSome = true) (v : beta) (x : alpha) :
    (fnUpdate f k (some v) x).isSome = true <-> (f x).isSome = true := by
  rw [isSome_fnUpdate_same]
  constructor
  . intro h
    cases h with
    | inl heq => subst heq; exact hk
    | inr hfx => exact hfx
  . intro hfx; exact Or.inr hfx

/-- `Idle` transition preserves `CfgInv`. -/
theorem idle_preserves_cfgInv {cfg : Config} {actor : ActorId} {Phi : KnowledgeSet}
    (hinv : CfgInv cfg)
    (hact : cfg.actors actor = some (ActorState.mk ActorMode.busy Phi)) :
    CfgInv (idleCfg cfg actor Phi) := by
  have hsome : (cfg.actors actor).isSome = true := by rw [hact]; rfl
  have hdom : forall A, ((idleCfg cfg actor Phi).actors A).isSome = true <->
      (cfg.actors A).isSome = true :=
    fun A => isSome_fnUpdate_of_isSome cfg.actors hsome (ActorState.mk ActorMode.idle Phi) A
  refine
    { actors_used := fun A st hA => by
        by_cases har : A = actor
        . subst har; exact hinv.actors_used A _ hact
        . simp only [idleCfg] at hA; rw [fnUpdate_ne _ har] at hA; exact hinv.actors_used A st hA
      chi_used := hinv.chi_used
      rho_internal := fun A hA => (hdom A).2 (hinv.rho_internal A hA)
      disjoint_chi := fun A hA => hinv.disjoint_chi A ((hdom A).1 hA)
      refs_endpoints := fun x hx => by
        have h := hinv.refs_endpoints x hx
        exact And.intro
          (Or.elim h.1 (fun h1 => Or.inl ((hdom x.owner).2 h1)) Or.inr)
          (Or.elim h.2 (fun h2 => Or.inl ((hdom x.target).2 h2)) Or.inr)
      tok_unique := hinv.tok_unique
      deact_subset := hinv.deact_subset
      deact_internal_owner := fun x hx => (hdom x.owner).2 (hinv.deact_internal_owner x hx)
      rel_subset_deact := hinv.rel_subset_deact
      rel_internal_target := fun x hx => (hdom x.target).2 (hinv.rel_internal_target x hx)
      facts_active := fun A st x hA hx => by
        by_cases har : A = actor
        . subst har
          simp only [idleCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at hx; exact hinv.facts_active A _ x hact hx
        . simp only [idleCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.facts_active A st x hA hx
      facts_created := fun A st x hA hx => by
        by_cases har : A = actor
        . subst har
          simp only [idleCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at hx; exact hinv.facts_created A _ x hact hx
        . simp only [idleCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.facts_created A st x hA hx
      facts_released := fun A st x hA hx => by
        by_cases har : A = actor
        . subst har
          simp only [idleCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at hx; exact hinv.facts_released A _ x hact hx
        . simp only [idleCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.facts_released A st x hA hx
      facts_createdUsing := fun A st y z hA hyz => by
        by_cases har : A = actor
        . subst har
          simp only [idleCfg, fnUpdate_same, Option.some.injEq] at hA
          subst hA; exact hinv.facts_createdUsing A (ActorState.mk ActorMode.busy Phi) y z hact hyz
        . simp only [idleCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.facts_createdUsing A st y z hA hyz
      facts_sent := fun A st x n hA hx => by
        by_cases har : A = actor
        . subst har
          simp only [idleCfg, fnUpdate_same, Option.some.injEq] at hA
          subst hA; exact hinv.facts_sent A (ActorState.mk ActorMode.busy Phi) x n hact hx
        . simp only [idleCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.facts_sent A st x n hA hx
      facts_recv := fun A st x n hA hx => by
        by_cases har : A = actor
        . subst har
          simp only [idleCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at hx; exact hinv.facts_recv A _ x n hact hx
        . simp only [idleCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.facts_recv A st x n hA hx
      func_sent := fun A st hA => by
        by_cases har : A = actor
        . subst har
          simp only [idleCfg, fnUpdate_same, Option.some.injEq] at hA
          subst hA; exact hinv.func_sent A (ActorState.mk ActorMode.busy Phi) hact
        . simp only [idleCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.func_sent A st hA
      func_recv := fun A st hA => by
        by_cases har : A = actor
        . subst har
          simp only [idleCfg, fnUpdate_same, Option.some.injEq] at hA
          subst hA; exact hinv.func_recv A (ActorState.mk ActorMode.busy Phi) hact
        . simp only [idleCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.func_recv A st hA
      no_stored_unrel := fun A st x hA hx => by
        by_cases har : A = actor
        . subst har
          simp only [idleCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at hx; exact hinv.no_stored_unrel A _ x hact hx
        . simp only [idleCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.no_stored_unrel A st x hA hx
      sent_eq_cnt := fun A st x hA hc ho hd n => by
        by_cases har : A = actor
        . subst har
          simp only [idleCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA]; exact hinv.sent_eq_cnt A _ x hact hc ho hd n
        . simp only [idleCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.sent_eq_cnt A st x hA hc ho hd n
      recv_eq_cnt := fun B st x hB hc ht hr n => by
        by_cases har : B = actor
        . subst har
          simp only [idleCfg, fnUpdate_same, Option.some.injEq] at hB
          rw [<- hB]; exact hinv.recv_eq_cnt B _ x hact hc ht hr n
        . simp only [idleCfg] at hB; rw [fnUpdate_ne _ har] at hB
          exact hinv.recv_eq_cnt B st x hB hc ht hr n
      count_balance := fun x hc ho ht =>
        hinv.count_balance x hc ((hdom x.owner).1 ho) ((hdom x.target).1 ht)
      msgs_app := fun B src refs hm => by
        have h := hinv.msgs_app B src refs hm
        refine And.intro (Or.elim h.1 (fun h1 => Or.inl ((hdom B).2 h1)) Or.inr)
          (And.intro h.2.1 (fun z hz => ?_))
        have hzm := h.2.2 z hz
        refine And.intro hzm.1 (And.intro hzm.2.1 (And.intro hzm.2.2.1 (And.intro ?_ hzm.2.2.2.2)))
        intro st hst
        by_cases har : B = actor
        . subst har
          simp only [idleCfg, fnUpdate_same, Option.some.injEq] at hst
          subst hst; exact hzm.2.2.2.1 (ActorState.mk ActorMode.busy Phi) hact
        . simp only [idleCfg] at hst; rw [fnUpdate_ne _ har] at hst
          exact hzm.2.2.2.1 st hst
      msgs_info := fun C y z hm => by
        have h := hinv.msgs_info C y z hm
        exact And.intro (Or.elim h.1 (fun h1 => Or.inl ((hdom C).2 h1)) Or.inr) h.2
      msgs_release := fun B x n hm => by
        have h := hinv.msgs_release B x n hm
        exact And.intro (Or.elim h.1 (fun h1 => Or.inl ((hdom B).2 h1)) Or.inr)
          (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1
            (And.intro h.2.2.2.2.1 (And.intro ((hdom x.owner).2 h.2.2.2.2.2.1)
              h.2.2.2.2.2.2))))) }

/-- `Compaction` transition preserves `CfgInv`. -/
theorem compaction_preserves_cfgInv {cfg : Config} {x : Refob} {target : ActorId}
    {Phi : KnowledgeSet} (hinv : CfgInv cfg)
    (hact : cfg.actors target = some (ActorState.mk ActorMode.idle Phi))
    (hrel : LMem (Fact.released x) Phi) :
    CfgInv (compactionCfg cfg x target Phi) := by
  have hsome : (cfg.actors target).isSome = true := by rw [hact]; rfl
  have hxrel : LMem x cfg.releasedRefs := (hinv.facts_released target _ x hact hrel).1
  have hdom : forall A, ((compactionCfg cfg x target Phi).actors A).isSome = true <->
      (cfg.actors A).isSome = true :=
    fun A => isSome_fnUpdate_of_isSome cfg.actors hsome
      (ActorState.mk ActorMode.idle (stripCompacted x Phi)) A
  refine
    { actors_used := fun A st hA => by
        by_cases har : A = target
        . subst har; exact hinv.actors_used A _ hact
        . simp only [compactionCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.actors_used A st hA
      chi_used := hinv.chi_used
      rho_internal := fun A hA => (hdom A).2 (hinv.rho_internal A hA)
      disjoint_chi := fun A hA => hinv.disjoint_chi A ((hdom A).1 hA)
      refs_endpoints := fun y hy => by
        have h := hinv.refs_endpoints y hy
        exact And.intro
          (Or.elim h.1 (fun h1 => Or.inl ((hdom y.owner).2 h1)) Or.inr)
          (Or.elim h.2 (fun h2 => Or.inl ((hdom y.target).2 h2)) Or.inr)
      tok_unique := hinv.tok_unique
      deact_subset := hinv.deact_subset
      deact_internal_owner := fun y hy => (hdom y.owner).2 (hinv.deact_internal_owner y hy)
      rel_subset_deact := hinv.rel_subset_deact
      rel_internal_target := fun y hy => (hdom y.target).2 (hinv.rel_internal_target y hy)
      facts_active := fun A st y hA hy => by
        by_cases har : A = target
        . subst har
          simp only [compactionCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at hy; rw [mem_stripCompacted_iff] at hy
          exact hinv.facts_active A _ y hact hy.1
        . simp only [compactionCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.facts_active A st y hA hy
      facts_created := fun A st y hA hy => by
        by_cases har : A = target
        . subst har
          simp only [compactionCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at hy; rw [mem_stripCompacted_iff] at hy
          exact hinv.facts_created A _ y hact hy.1
        . simp only [compactionCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.facts_created A st y hA hy
      facts_released := fun A st y hA hy => by
        by_cases har : A = target
        . subst har
          simp only [compactionCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at hy; rw [mem_stripCompacted_iff] at hy
          exact hinv.facts_released A _ y hact hy.1
        . simp only [compactionCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.facts_released A st y hA hy
      facts_createdUsing := fun A st y z hA hyz => by
        by_cases har : A = target
        . subst har
          simp only [compactionCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at hyz; rw [mem_stripCompacted_iff] at hyz
          have hcu := hinv.facts_createdUsing A _ y z hact hyz.1
          refine And.intro hcu.1 (And.intro hcu.2.1 (And.intro hcu.2.2.1
            (And.intro hcu.2.2.2.1 ?_)))
          rw [<- hA, mem_stripCompacted_iff]
          exact And.intro hcu.2.2.2.2 (And.intro (fun heq => by cases heq)
            (And.intro (fun heq => by cases heq) (fun _ heq => by cases heq)))
        . simp only [compactionCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.facts_createdUsing A st y z hA hyz
      facts_sent := fun A st y n hA hy => by
        by_cases har : A = target
        . subst har
          simp only [compactionCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at hy; rw [mem_stripCompacted_iff] at hy
          have hs := hinv.facts_sent A _ y n hact hy.1
          refine And.intro hs.1 (And.intro hs.2.1 ?_)
          rw [<- hA, mem_stripCompacted_iff]
          exact And.intro hs.2.2 (And.intro (fun heq => by cases heq)
            (And.intro (fun heq => by cases heq) (fun _ heq => by cases heq)))
        . simp only [compactionCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.facts_sent A st y n hA hy
      facts_recv := fun A st y n hA hy => by
        by_cases har : A = target
        . subst har
          simp only [compactionCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at hy; rw [mem_stripCompacted_iff] at hy
          exact hinv.facts_recv A _ y n hact hy.1
        . simp only [compactionCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.facts_recv A st y n hA hy
      func_sent := fun A st hA y n1 n2 h1 h2 => by
        by_cases har : A = target
        . subst har
          simp only [compactionCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at h1 h2
          rw [mem_stripCompacted_iff] at h1 h2
          exact hinv.func_sent A _ hact y n1 n2 h1.1 h2.1
        . simp only [compactionCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.func_sent A st hA y n1 n2 h1 h2
      func_recv := fun A st hA y n1 n2 h1 h2 => by
        by_cases har : A = target
        . subst har
          simp only [compactionCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at h1 h2
          rw [mem_stripCompacted_iff] at h1 h2
          exact hinv.func_recv A _ hact y n1 n2 h1.1 h2.1
        . simp only [compactionCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.func_recv A st hA y n1 n2 h1 h2
      no_stored_unrel := fun A st y hA hy => by
        by_cases har : A = target
        . subst har
          simp only [compactionCfg, fnUpdate_same, Option.some.injEq] at hA
          rw [<- hA] at hy; rw [mem_stripCompacted_iff] at hy
          exact hinv.no_stored_unrel A _ y hact hy.1
        . simp only [compactionCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.no_stored_unrel A st y hA hy
      sent_eq_cnt := fun A st y hA hc ho hd n => by
        by_cases har : A = target
        . subst har
          simp only [compactionCfg, fnUpdate_same, Option.some.injEq] at hA
          subst hA
          have hsent_iff : forall m, LMem (Fact.sent y m) (stripCompacted x Phi) <->
              LMem (Fact.sent y m) Phi := fun m => by
            rw [mem_stripCompacted_iff]
            constructor
            . intro h; exact h.1
            . intro h; exact And.intro h (And.intro (fun heq => by cases heq)
                (And.intro (fun heq => by cases heq) (fun _ heq => by cases heq)))
          have hnone_iff : hasAnySentB (stripCompacted x Phi) y = false <->
              hasAnySentB Phi y = false := by
            rw [hasAnySentB_eq_false_iff, hasAnySentB_eq_false_iff]
            constructor
            . intro h m hm; exact h m ((hsent_iff m).2 hm)
            . intro h m hm; exact h m ((hsent_iff m).1 hm)
          dsimp only [compactionCfg]
          rw [<- hinv.sent_eq_cnt A (ActorState.mk ActorMode.idle Phi) y hact hc ho hd n]
          constructor
          . intro hder
            cases hder with
            | inl hm => exact Or.inl ((hsent_iff n).1 hm)
            | inr hz => exact Or.inr (And.intro hz.1 (hnone_iff.1 hz.2))
          . intro hder
            cases hder with
            | inl hm => exact Or.inl ((hsent_iff n).2 hm)
            | inr hz => exact Or.inr (And.intro hz.1 (hnone_iff.2 hz.2))
        . simp only [compactionCfg] at hA; rw [fnUpdate_ne _ har] at hA
          exact hinv.sent_eq_cnt A st y hA hc ho hd n
      recv_eq_cnt := fun B st y hB hc ht hr n => by
        by_cases har : B = target
        . subst har
          simp only [compactionCfg, fnUpdate_same, Option.some.injEq] at hB
          subst hB
          have hne : Not (y = x) := fun heq => by subst heq; exact hr hxrel
          have hrecv_iff : forall m, LMem (Fact.received y m) (stripCompacted x Phi) <->
              LMem (Fact.received y m) Phi := fun m => by
            rw [mem_stripCompacted_iff]
            constructor
            . intro h; exact h.1
            . intro h; exact And.intro h (And.intro (fun heq => by cases heq)
                (And.intro (fun heq => by cases heq) (fun _ heq => hne (Fact.received.inj heq).1)))
          have hnone_iff : hasAnyRecvB (stripCompacted x Phi) y = false <->
              hasAnyRecvB Phi y = false := by
            rw [hasAnyRecvB_eq_false_iff, hasAnyRecvB_eq_false_iff]
            constructor
            . intro h m hm; exact h m ((hrecv_iff m).2 hm)
            . intro h m hm; exact h m ((hrecv_iff m).1 hm)
          dsimp only [compactionCfg]
          rw [<- hinv.recv_eq_cnt B (ActorState.mk ActorMode.idle Phi) y hact hc ht hr n]
          constructor
          . intro hder
            cases hder with
            | inl hm => exact Or.inl ((hrecv_iff n).1 hm)
            | inr hz => exact Or.inr (And.intro hz.1 (hnone_iff.1 hz.2))
          . intro hder
            cases hder with
            | inl hm => exact Or.inl ((hrecv_iff n).2 hm)
            | inr hz => exact Or.inr (And.intro hz.1 (hnone_iff.2 hz.2))
        . simp only [compactionCfg] at hB; rw [fnUpdate_ne _ har] at hB
          exact hinv.recv_eq_cnt B st y hB hc ht hr n
      count_balance := fun y hc ho ht =>
        hinv.count_balance y hc ((hdom y.owner).1 ho) ((hdom y.target).1 ht)
      msgs_app := fun B src refs hm => by
        have h := hinv.msgs_app B src refs hm
        refine And.intro (Or.elim h.1 (fun h1 => Or.inl ((hdom B).2 h1)) Or.inr)
          (And.intro h.2.1 (fun z hz => ?_))
        have hzm := h.2.2 z hz
        refine And.intro hzm.1 (And.intro hzm.2.1 (And.intro hzm.2.2.1 (And.intro ?_ hzm.2.2.2.2)))
        intro st hst hactz
        by_cases har : B = target
        . subst har
          simp only [compactionCfg, fnUpdate_same, Option.some.injEq] at hst
          rw [<- hst, mem_stripCompacted_iff] at hactz
          exact hzm.2.2.2.1 _ hact hactz.1
        . simp only [compactionCfg] at hst; rw [fnUpdate_ne _ har] at hst
          exact hzm.2.2.2.1 st hst hactz
      msgs_info := fun C y z hm => by
        have h := hinv.msgs_info C y z hm
        exact And.intro (Or.elim h.1 (fun h1 => Or.inl ((hdom C).2 h1)) Or.inr) h.2
      msgs_release := fun B y n hm => by
        have h := hinv.msgs_release B y n hm
        exact And.intro (Or.elim h.1 (fun h1 => Or.inl ((hdom B).2 h1)) Or.inr)
          (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1
            (And.intro h.2.2.2.2.1 (And.intro ((hdom y.owner).2 h.2.2.2.2.2.1)
              h.2.2.2.2.2.2))))) }

end PreservationProofs
