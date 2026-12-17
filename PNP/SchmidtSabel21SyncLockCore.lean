/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore

/-!
# Schmidt-Schauss and Sabel (2021): SYNCSIMPLE, LOCKSIMPLE, and Convergence Core

This module formalizes the foundational process calculi and observational equivalence
notions from:
- Manfred Schmidt-Schauss and David Sabel,
  *"Minimal Translations from Synchronous Communication to Synchronizing Locks"*,
  *EXPRESS/SOS 2021*, EPTCS Vol. 339, pp. 59-75 (`doi:10.4204/EPTCS.339.7`,
  `arXiv:2108.11226v1`; Extended Version `arXiv:2107.14651v2`), Sections 2.1-2.3.

## Main Contents

1. **Abstract Convergence & Finite-Step Equivalence (`MayConv`, `MustConv`, `Noetherian`):**
   - May-convergence, must-convergence, must-divergence (fail), and may-divergence for
     arbitrary `ARS` from `PNP.Huet80AbstractRewritingCore`.
   - Equivalence between should/must-convergence and universal normal-form success for
     terminating (`Noetherian`) relations preserving success (`mustConv_iff_all_normalForms_succ`).
2. **`SYNCSIMPLE` (`Definitions 2.1, 2.2, 2.4`):**
   - `SyncSubproc`, `SyncProc`, single-step communication `SyncStep : ARS SyncProc`,
     termination (`syncStep_noetherian`), multiset/`0` congruence (`SyncProcCongr`),
     and send/receive duality (`flipSyncProc`).
3. **`LOCKSIMPLE_{k,IS}` (`Definitions 2.5, 2.6, 2.7`):**
   - `LockOp k`, `Terminal`, `LockSubproc k`, `LockProc k`, `Store k`, `LockStep k`,
     termination (`lockStep_noetherian`), and the unified tail-attachment replay lemma
     (`lockRedStar_zipWith_attachTail`) plus the put/take balance invariant.
4. **Compositional Translations (`Definition 2.8`):**
   - `LockTranslation k`, compositional map equivalence (`compositional_map_eq_pair`),
     `CorrectTranslation`, and symmetry preservation under lock swapping and `!`/`?` duality.

All code uses pure Lean 4 core (`ml = 0`, `R = 0`, zero Mathlib imports).
-/

set_option autoImplicit false

namespace PNP.SchmidtSabel21

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Abstract Convergence and Finite-Step Equivalence -/

/-- A state `x` is may-convergent under `R` with success predicate `IsSucc` if some
reduct of `x` is successful (`x ->* y` with `IsSucc y`). -/
def MayConv {alpha : Type} (R : ARS alpha) (IsSucc : alpha -> Prop) (x : alpha) : Prop :=
  Exists fun y => RedStar R x y /\ IsSucc y

/-- A state `x` is must-convergent (should-convergent) under `R` if every reduct `y`
reachable from `x` remains may-convergent. -/
def MustConv {alpha : Type} (R : ARS alpha) (IsSucc : alpha -> Prop) (x : alpha) : Prop :=
  forall y, RedStar R x y -> MayConv R IsSucc y

/-- A state `x` is must-divergent (a fail) if it is not may-convergent. -/
def MustDiv {alpha : Type} (R : ARS alpha) (IsSucc : alpha -> Prop) (x : alpha) : Prop :=
  Not (MayConv R IsSucc x)

/-- A state `x` is may-divergent if it can reach a must-divergent state `y`. -/
def MayDiv {alpha : Type} (R : ARS alpha) (IsSucc : alpha -> Prop) (x : alpha) : Prop :=
  Exists fun y => RedStar R x y /\ MustDiv R IsSucc y

/-- Any successful state is immediately may-convergent. -/
theorem mayConv_of_isSucc {alpha : Type} {R : ARS alpha} {IsSucc : alpha -> Prop} {x : alpha}
    (hx : IsSucc x) : MayConv R IsSucc x :=
  Exists.intro x (And.intro (RedStar.refl x) hx)

/-- Forward monotonicity of `MayConv` backwards along `RedStar`. -/
theorem mayConv_of_redStar {alpha : Type} {R : ARS alpha} {IsSucc : alpha -> Prop} {x y : alpha}
    (hxy : RedStar R x y) (hy : MayConv R IsSucc y) : MayConv R IsSucc x := by
  match hy with
  | Exists.intro z (And.intro hyz hz) =>
    exact Exists.intro z (And.intro (RedStar.trans hxy hyz) hz)

/-- Forward preservation of `MustConv` along `RedStar`. -/
theorem mustConv_of_redStar {alpha : Type} {R : ARS alpha} {IsSucc : alpha -> Prop} {x y : alpha}
    (hx : MustConv R IsSucc x) (hxy : RedStar R x y) : MustConv R IsSucc y :=
  fun z hyz => hx z (RedStar.trans hxy hyz)

/-- Every must-convergent state is may-convergent. -/
theorem mustConv_implies_mayConv {alpha : Type} {R : ARS alpha} {IsSucc : alpha -> Prop} {x : alpha}
    (hx : MustConv R IsSucc x) : MayConv R IsSucc x :=
  hx x (RedStar.refl x)

/-- A state is may-divergent if and only if it is not must-convergent. -/
theorem mayDiv_iff_not_mustConv {alpha : Type} {R : ARS alpha} {IsSucc : alpha -> Prop} {x : alpha} :
    MayDiv R IsSucc x <-> Not (MustConv R IsSucc x) := by
  constructor
  . intro h hmust
    match h with
    | Exists.intro y (And.intro hxy hy) =>
      exact hy (hmust y hxy)
  . intro hnot
    exact Classical.byContradiction fun hno =>
      hnot fun y hxy => Classical.byContradiction fun hfail =>
        hno (Exists.intro y (And.intro hxy hfail))

/-- Reaching a deadlocked (normal-form) non-successful state refutes `MustConv`. -/
theorem deadlock_not_mustConv {alpha : Type} {R : ARS alpha} {IsSucc : alpha -> Prop} {x y : alpha}
    (hxy : RedStar R x y) (hnf : IsNormalForm R y) (hns : Not (IsSucc y)) :
    Not (MustConv R IsSucc x) := by
  intro hmust
  match hmust y hxy with
  | Exists.intro z (And.intro hyz hz) =>
    have heq : y = z := IsNormalForm.redStar_eq hnf hyz
    rw [<- heq] at hz
    exact hns hz

/-- For any `Noetherian` ARS where `IsSucc` is preserved by reduction steps, `MustConv`
coincides with all reachable normal forms being successful (Section 2.1 equivalence between
should-convergence and must-convergence). -/
theorem mustConv_iff_all_normalForms_succ {alpha : Type} {R : ARS alpha} {IsSucc : alpha -> Prop}
    (hNoeth : Noetherian R)
    (hpres : forall a b, R a b -> IsSucc a -> IsSucc b)
    (x : alpha) :
    MustConv R IsSucc x <-> (forall y, HasNormalForm R x y -> IsSucc y) := by
  have hpresStar : forall a b, RedStar R a b -> IsSucc a -> IsSucc b := by
    intro a b hab
    induction hab with
    | refl => intro ha; exact ha
    | tail _ hstep ih => intro ha; exact hpres _ _ hstep (ih ha)
  constructor
  . intro hmust y hynf
    match hynf with
    | And.intro hxy hnf =>
      match hmust y hxy with
      | Exists.intro z (And.intro hyz hz) =>
        have heq : y = z := IsNormalForm.redStar_eq hnf hyz
        rw [heq]
        exact hz
  . intro hall y hxy
    match noetherian_exists_normalForm hNoeth y with
    | Exists.intro nf (And.intro hynf hnf) =>
      have hxn : HasNormalForm R x nf := And.intro (RedStar.trans hxy hynf) hnf
      exact Exists.intro nf (And.intro hynf (hall nf hxn))

/-! ## Section 2: The Calculus SYNCSIMPLE (Definitions 2.1, 2.2, 2.4) -/

/-- A subprocess in `SYNCSIMPLE` (`Definition 2.1`): silent `0`, success, send `!U`, or
receive `?U`. -/
inductive SyncSubproc : Type where
  | zero : SyncSubproc
  | succ : SyncSubproc
  | send : SyncSubproc -> SyncSubproc
  | recv : SyncSubproc -> SyncSubproc
  deriving DecidableEq, Repr

/-- Parallel compositions of `SYNCSIMPLE` subprocesses, representing a finite multiset
modulo `0 | P = P`. -/
abbrev SyncProc : Type := List SyncSubproc

/-- Number of synchronous communication prefixes (`!` and `?`) in a subprocess. -/
def SyncSubproc.commSize : SyncSubproc -> Nat
  | .zero => 0
  | .succ => 0
  | .send u => u.commSize + 1
  | .recv u => u.commSize + 1

/-- Total number of `!` and `?` prefixes across a `SYNCSIMPLE` process. -/
def syncProcCommSize : SyncProc -> Nat
  | [] => 0
  | u :: rest => u.commSize + syncProcCommSize rest

/-- `syncProcCommSize` distributes over list append. -/
theorem syncProcCommSize_append (P Q : SyncProc) :
    syncProcCommSize (P ++ Q) = syncProcCommSize P + syncProcCommSize Q := by
  induction P with
  | nil => simp [syncProcCommSize]
  | cons u P ih =>
    simp [syncProcCommSize, ih, Nat.add_assoc]

/-- Boolean check whether a `SYNCSIMPLE` process contains top-level success. -/
def isSuccSyncBool (P : SyncProc) : Bool :=
  P.any (fun u => u == .succ)

/-- A `SYNCSIMPLE` process is successful iff it has a top-level success subprocess. -/
def IsSuccSync (P : SyncProc) : Prop :=
  Membership.mem P SyncSubproc.succ

/-- Equivalence between `isSuccSyncBool P = true` and `IsSuccSync P`. -/
theorem isSuccSyncBool_eq_true_iff (P : SyncProc) :
    isSuccSyncBool P = true <-> IsSuccSync P := by
  induction P with
  | nil =>
    simp [isSuccSyncBool, IsSuccSync]
  | cons u P ih =>
    cases u with
    | zero => simp [isSuccSyncBool, IsSuccSync]
    | succ => simp [isSuccSyncBool, IsSuccSync]
    | send u => simp [isSuccSyncBool, IsSuccSync]
    | recv u => simp [isSuccSyncBool, IsSuccSync]

/-- Single-step operational semantics `SyncStep` of `SYNCSIMPLE` (`Definition 2.2`):
an output `!U1` and an input `?U2` at distinct positions synchronize atomically into
`U1` and `U2`. -/
inductive SyncStep : ARS SyncProc where
  | comm (pre mid post : SyncProc) (u1 u2 : SyncSubproc) :
      SyncStep (pre ++ [.send u1] ++ mid ++ [.recv u2] ++ post)
               (pre ++ [u1] ++ mid ++ [u2] ++ post)
  | commSym (pre mid post : SyncProc) (u1 u2 : SyncSubproc) :
      SyncStep (pre ++ [.recv u2] ++ mid ++ [.send u1] ++ post)
               (pre ++ [u2] ++ mid ++ [u1] ++ post)

/-- May-convergence in `SYNCSIMPLE` (`Definition 2.4`). -/
abbrev SyncMayConv (P : SyncProc) : Prop :=
  MayConv SyncStep IsSuccSync P

/-- Must-convergence in `SYNCSIMPLE` (`Definition 2.4`). -/
abbrev SyncMustConv (P : SyncProc) : Prop :=
  MustConv SyncStep IsSuccSync P

/-- Must-divergence in `SYNCSIMPLE` (`Definition 2.4`). -/
abbrev SyncMustDiv (P : SyncProc) : Prop :=
  MustDiv SyncStep IsSuccSync P

/-- Every `SyncStep` preserves top-level success. -/
theorem syncStep_preserves_succ (P Q : SyncProc) (h : SyncStep P Q) :
    IsSuccSync P -> IsSuccSync Q := by
  intro hp
  cases h with
  | comm pre mid post u1 u2 =>
    simp only [IsSuccSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp |-
    rcases hp with (((hpre | hs1) | hmid) | hs2) | hpost
    . exact Or.inl (Or.inl (Or.inl (Or.inl hpre)))
    . cases hs1
    . exact Or.inl (Or.inl (Or.inr hmid))
    . cases hs2
    . exact Or.inr hpost
  | commSym pre mid post u1 u2 =>
    simp only [IsSuccSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp |-
    rcases hp with (((hpre | hs1) | hmid) | hs2) | hpost
    . exact Or.inl (Or.inl (Or.inl (Or.inl hpre)))
    . cases hs1
    . exact Or.inl (Or.inl (Or.inr hmid))
    . cases hs2
    . exact Or.inr hpost

/-- Every `SyncStep` strictly decreases `syncProcCommSize` by 2. -/
theorem syncStep_commSize_lt (P Q : SyncProc) (h : SyncStep P Q) :
    syncProcCommSize Q < syncProcCommSize P := by
  cases h with
  | comm pre mid post u1 u2 =>
    simp only [syncProcCommSize_append, syncProcCommSize, SyncSubproc.commSize, Nat.add_zero]
    omega
  | commSym pre mid post u1 u2 =>
    simp only [syncProcCommSize_append, syncProcCommSize, SyncSubproc.commSize, Nat.add_zero]
    omega

/-- `SyncStep` is `Noetherian` (every execution terminates). -/
theorem syncStep_noetherian : Noetherian SyncStep :=
  noetherian_of_measure syncProcCommSize syncStep_commSize_lt

/-- Finite-step equivalence for `SYNCSIMPLE`: `P` is must-convergent iff every normal
form reachable from `P` is successful. -/
theorem syncMustConv_iff_all_nf_succ (P : SyncProc) :
    SyncMustConv P <-> (forall Q, HasNormalForm SyncStep P Q -> IsSuccSync Q) :=
  mustConv_iff_all_normalForms_succ syncStep_noetherian syncStep_preserves_succ P

/-- Reachability of a deadlocked non-successful process refutes `SyncMustConv`. -/
theorem syncDeadlock_not_mustConv {P Q : SyncProc}
    (hPQ : RedStar SyncStep P Q) (hnf : IsNormalForm SyncStep Q)
    (hns : Not (IsSuccSync Q)) : Not (SyncMustConv P) :=
  deadlock_not_mustConv hPQ hnf hns

/-- Send/receive duality map on `SYNCSIMPLE` subprocesses swapping `!` and `?`. -/
def flipSyncSub : SyncSubproc -> SyncSubproc
  | .zero => .zero
  | .succ => .succ
  | .send u => .recv (flipSyncSub u)
  | .recv u => .send (flipSyncSub u)

/-- Send/receive duality is an involution on `SyncSubproc`. -/
theorem flipSyncSub_involutive (u : SyncSubproc) : flipSyncSub (flipSyncSub u) = u := by
  induction u with
  | zero => rfl
  | succ => rfl
  | send u ih => simp [flipSyncSub, ih]
  | recv u ih => simp [flipSyncSub, ih]

/-- Send/receive duality map on `SYNCSIMPLE` processes. -/
def flipSyncProc (P : SyncProc) : SyncProc :=
  P.map flipSyncSub

/-- `flipSyncProc` is an involution on `SyncProc`. -/
theorem flipSyncProc_involutive (P : SyncProc) : flipSyncProc (flipSyncProc P) = P := by
  induction P with
  | nil => rfl
  | cons u P ih => simp [flipSyncProc, flipSyncSub_involutive] at ih |-; exact ih

/-- `flipSyncProc` preserves `IsSuccSync`. -/
theorem isSuccSync_flip_iff (P : SyncProc) :
    IsSuccSync (flipSyncProc P) <-> IsSuccSync P := by
  induction P with
  | nil => simp [flipSyncProc, IsSuccSync]
  | cons u P ih =>
    cases u with
    | zero => simp [flipSyncProc, flipSyncSub, IsSuccSync] at *; exact ih
    | succ => simp [flipSyncProc, flipSyncSub, IsSuccSync]
    | send u => simp [flipSyncProc, flipSyncSub, IsSuccSync] at *; exact ih
    | recv u => simp [flipSyncProc, flipSyncSub, IsSuccSync] at *; exact ih

/-- `flipSyncProc` preserves single `SyncStep` reductions. -/
theorem syncStep_flip (P Q : SyncProc) (h : SyncStep P Q) :
    SyncStep (flipSyncProc P) (flipSyncProc Q) := by
  cases h with
  | comm pre mid post u1 u2 =>
    simp only [flipSyncProc, List.map_append, List.map_cons, List.map_nil, flipSyncSub]
    exact SyncStep.commSym (pre.map flipSyncSub) (mid.map flipSyncSub) (post.map flipSyncSub)
      (flipSyncSub u2) (flipSyncSub u1)
  | commSym pre mid post u1 u2 =>
    simp only [flipSyncProc, List.map_append, List.map_cons, List.map_nil, flipSyncSub]
    exact SyncStep.comm (pre.map flipSyncSub) (mid.map flipSyncSub) (post.map flipSyncSub)
      (flipSyncSub u2) (flipSyncSub u1)

private theorem syncRedStar_flip (P Q : SyncProc) (h : RedStar SyncStep P Q) :
    RedStar SyncStep (flipSyncProc P) (flipSyncProc Q) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (syncStep_flip _ _ hstep)

/-- `flipSyncProc` preserves and reflects `RedStar SyncStep`. -/
theorem syncRedStar_flip_iff (P Q : SyncProc) :
    RedStar SyncStep (flipSyncProc P) (flipSyncProc Q) <-> RedStar SyncStep P Q := by
  constructor
  . intro h
    have h2 := syncRedStar_flip (flipSyncProc P) (flipSyncProc Q) h
    rw [flipSyncProc_involutive P, flipSyncProc_involutive Q] at h2
    exact h2
  . exact syncRedStar_flip P Q

/-- `flipSyncProc` preserves `SyncMayConv` and `SyncMustConv`. -/
theorem syncConv_flip_iff (P : SyncProc) :
    (SyncMayConv (flipSyncProc P) <-> SyncMayConv P) /\
    (SyncMustConv (flipSyncProc P) <-> SyncMustConv P) := by
  have hmay : forall X : SyncProc, SyncMayConv (flipSyncProc X) <-> SyncMayConv X := by
    intro X
    constructor
    . intro hex
      match hex with
      | Exists.intro Y (And.intro hXY hY) =>
        refine Exists.intro (flipSyncProc Y) (And.intro ?_ ((isSuccSync_flip_iff Y).mpr hY))
        have h2 := syncRedStar_flip (flipSyncProc X) Y hXY
        rw [flipSyncProc_involutive X] at h2
        exact h2
    . intro hex
      match hex with
      | Exists.intro Y (And.intro hXY hY) =>
        exact Exists.intro (flipSyncProc Y)
          (And.intro (syncRedStar_flip X Y hXY) ((isSuccSync_flip_iff Y).mpr hY))
  refine And.intro (hmay P) ?_
  constructor
  . intro h Q hPQ
    have h1 := h (flipSyncProc Q) (syncRedStar_flip P Q hPQ)
    exact (hmay Q).mp h1
  . intro h Q hPQ
    have hPQ' : RedStar SyncStep P (flipSyncProc Q) := by
      have h2 := syncRedStar_flip (flipSyncProc P) Q hPQ
      rw [flipSyncProc_involutive P] at h2
      exact h2
    have h1 := h (flipSyncProc Q) hPQ'
    exact (hmay Q).mp h1

private theorem perm_two_middle {alpha : Type} (pre mid post : List alpha) (a b : alpha) :
    (pre ++ [a] ++ mid ++ [b] ++ post).Perm (a :: b :: (pre ++ mid ++ post)) := by
  have hp1 := @List.perm_middle alpha a pre (mid ++ [b] ++ post)
  have hp2 := @List.perm_middle alpha b (pre ++ mid) post
  have hp2' : (pre ++ mid ++ [b] ++ post).Perm (b :: (pre ++ mid ++ post)) := by
    simpa [List.append_assoc] using hp2
  have hp1' : (pre ++ [a] ++ mid ++ [b] ++ post).Perm (a :: (pre ++ mid ++ [b] ++ post)) := by
    simp only [List.append_assoc] at hp1 |-
    exact hp1
  exact hp1'.trans (List.Perm.cons a hp2')

private theorem list_perm_split_two {alpha : Type} {a b : alpha} {pre mid post ys : List alpha}
    (hperm : (pre ++ [a] ++ mid ++ [b] ++ post).Perm ys) :
    Exists fun pre' : List alpha => Exists fun mid' : List alpha => Exists fun post' : List alpha =>
      ((ys = pre' ++ [a] ++ mid' ++ [b] ++ post' \/
        ys = pre' ++ [b] ++ mid' ++ [a] ++ post') /\
       (pre ++ mid ++ post).Perm (pre' ++ mid' ++ post')) := by
  have ha_mem : Membership.mem ys a := hperm.subset (by simp)
  match List.append_of_mem ha_mem with
  | Exists.intro p1 (Exists.intro p2 hp12) =>
    subst hp12
    have h1 := perm_two_middle pre mid post a b
    have h2 : (p1 ++ a :: p2).Perm (a :: (p1 ++ p2)) := @List.perm_middle alpha a p1 p2
    have hrest : (b :: (pre ++ mid ++ post)).Perm (p1 ++ p2) :=
      List.Perm.cons_inv ((h1.symm.trans hperm).trans h2)
    have hb_mem : Membership.mem (p1 ++ p2) b := hrest.subset (by simp)
    rcases List.mem_append.mp hb_mem with hb1 | hb2
    . match List.append_of_mem hb1 with
      | Exists.intro q1 (Exists.intro q2 hq12) =>
        subst hq12
        refine Exists.intro q1 (Exists.intro q2 (Exists.intro p2 (And.intro (Or.inr ?_) ?_)))
        . simp [List.append_assoc]
        . have hR : ((q1 ++ b :: q2) ++ p2).Perm (b :: (q1 ++ q2 ++ p2)) := by
            have hm := @List.perm_middle alpha b q1 (q2 ++ p2)
            simp only [List.append_assoc] at hm |-
            exact hm
          exact List.Perm.cons_inv (hrest.trans hR)
    . match List.append_of_mem hb2 with
      | Exists.intro q1 (Exists.intro q2 hq12) =>
        subst hq12
        refine Exists.intro p1 (Exists.intro q1 (Exists.intro q2 (And.intro (Or.inl ?_) ?_)))
        . simp [List.append_assoc]
        . have hR : (p1 ++ (q1 ++ b :: q2)).Perm (b :: (p1 ++ q1 ++ q2)) := by
            simpa [List.append_assoc] using @List.perm_middle alpha b (p1 ++ q1) q2
          exact List.Perm.cons_inv (hrest.trans hR)

/-- Multiset/`0`-eliminating structural congruence on `SYNCSIMPLE` processes (`0 | P = P`
and commutativity/associativity of `|`). -/
def SyncProcCongr (P Q : SyncProc) : Prop :=
  (P.filter (fun u => u != .zero)).Perm (Q.filter (fun u => u != .zero))

/-- `SyncStep` respects `List.Perm` up to permutation of the result. -/
theorem syncStep_perm {P P' Q : SyncProc} (hperm : P.Perm P') (hstep : SyncStep P Q) :
    Exists fun Q' => Q.Perm Q' /\ SyncStep P' Q' := by
  cases hstep with
  | comm pre mid post u1 u2 =>
    match list_perm_split_two hperm with
    | Exists.intro pre' (Exists.intro mid' (Exists.intro post' (And.intro hsplit hrest))) =>
      rcases hsplit with rfl | rfl
      . refine Exists.intro (pre' ++ [u1] ++ mid' ++ [u2] ++ post') (And.intro ?_ ?_)
        . exact (perm_two_middle pre mid post u1 u2).trans
            ((List.Perm.cons u1 (List.Perm.cons u2 hrest)).trans
              (perm_two_middle pre' mid' post' u1 u2).symm)
        . exact SyncStep.comm pre' mid' post' u1 u2
      . refine Exists.intro (pre' ++ [u2] ++ mid' ++ [u1] ++ post') (And.intro ?_ ?_)
        . have hs := (perm_two_middle pre' mid' post' u2 u1).trans (List.Perm.swap u1 u2 _)
          exact (perm_two_middle pre mid post u1 u2).trans
            ((List.Perm.cons u1 (List.Perm.cons u2 hrest)).trans hs.symm)
        . exact SyncStep.commSym pre' mid' post' u1 u2
  | commSym pre mid post u1 u2 =>
    match list_perm_split_two hperm with
    | Exists.intro pre' (Exists.intro mid' (Exists.intro post' (And.intro hsplit hrest))) =>
      rcases hsplit with rfl | rfl
      . refine Exists.intro (pre' ++ [u2] ++ mid' ++ [u1] ++ post') (And.intro ?_ ?_)
        . exact (perm_two_middle pre mid post u2 u1).trans
            ((List.Perm.cons u2 (List.Perm.cons u1 hrest)).trans
              (perm_two_middle pre' mid' post' u2 u1).symm)
        . exact SyncStep.commSym pre' mid' post' u1 u2
      . refine Exists.intro (pre' ++ [u1] ++ mid' ++ [u2] ++ post') (And.intro ?_ ?_)
        . have hs := (perm_two_middle pre' mid' post' u1 u2).trans (List.Perm.swap u2 u1 _)
          exact (perm_two_middle pre mid post u2 u1).trans
            ((List.Perm.cons u2 (List.Perm.cons u1 hrest)).trans hs.symm)
        . exact SyncStep.comm pre' mid' post' u1 u2

/-- `RedStar SyncStep` respects `List.Perm` up to permutation of the final process. -/
theorem syncRedStar_perm {P P' Q : SyncProc} (hperm : P.Perm P') (hred : RedStar SyncStep P Q) :
    Exists fun Q' => Q.Perm Q' /\ RedStar SyncStep P' Q' := by
  induction hred generalizing P' with
  | refl => exact Exists.intro P' (And.intro hperm (RedStar.refl P'))
  | tail _ hstep ih =>
    match ih hperm with
    | Exists.intro M' (And.intro hMM' hPM') =>
      match syncStep_perm hMM' hstep with
      | Exists.intro Q' (And.intro hQQ' hMQ') =>
        exact Exists.intro Q' (And.intro hQQ' (RedStar.tail hPM' hMQ'))

/-- Adding a silent `0` subprocess preserves `SyncStep` reductions cleanly. -/
theorem syncStep_cons_zero_iff (P Q : SyncProc) :
    SyncStep (.zero :: P) Q <->
      Exists fun P' => Q = .zero :: P' /\ SyncStep P P' := by
  constructor
  . intro h
    suffices hgen : forall A B : SyncProc, SyncStep A B ->
        forall P0 : SyncProc, A = .zero :: P0 ->
        Exists fun P' => B = .zero :: P' /\ SyncStep P0 P' from
      hgen (.zero :: P) Q h P rfl
    intro A B hstep P0 hA
    cases hstep with
    | comm pre mid post u1 u2 =>
      cases pre with
      | nil => simp [List.append_assoc] at hA
      | cons x pre' =>
        simp only [List.cons_append, List.cons.injEq] at hA
        match hA with
        | And.intro h1 h2 =>
          subst h1; subst h2
          exact Exists.intro (pre' ++ [u1] ++ mid ++ [u2] ++ post)
            (And.intro rfl (SyncStep.comm pre' mid post u1 u2))
    | commSym pre mid post u1 u2 =>
      cases pre with
      | nil => simp [List.append_assoc] at hA
      | cons x pre' =>
        simp only [List.cons_append, List.cons.injEq] at hA
        match hA with
        | And.intro h1 h2 =>
          subst h1; subst h2
          exact Exists.intro (pre' ++ [u2] ++ mid ++ [u1] ++ post)
            (And.intro rfl (SyncStep.commSym pre' mid post u1 u2))
  . intro hex
    match hex with
    | Exists.intro P' (And.intro hEq hstep) =>
      subst hEq
      cases hstep with
      | comm pre mid post u1 u2 =>
        exact SyncStep.comm (.zero :: pre) mid post u1 u2
      | commSym pre mid post u1 u2 =>
        exact SyncStep.commSym (.zero :: pre) mid post u1 u2

/-- Adding a silent `0` subprocess preserves `RedStar SyncStep`. -/
theorem syncRedStar_cons_zero_iff (P Q : SyncProc) :
    RedStar SyncStep (.zero :: P) Q <->
      Exists fun P' => Q = .zero :: P' /\ RedStar SyncStep P P' := by
  constructor
  . intro h
    suffices hgen : forall A B : SyncProc, RedStar SyncStep A B ->
        forall P0 : SyncProc, A = .zero :: P0 ->
        Exists fun P' => B = .zero :: P' /\ RedStar SyncStep P0 P' from
      hgen (.zero :: P) Q h P rfl
    intro A B hred P0 hA
    induction hred generalizing P0 with
    | refl => exact Exists.intro P0 (And.intro hA (RedStar.refl P0))
    | tail _ hstep ih =>
      match ih P0 hA with
      | Exists.intro M' (And.intro hEq1 hPM') =>
        subst hEq1
        match (syncStep_cons_zero_iff M' _).mp hstep with
        | Exists.intro N' (And.intro hEq2 hMN') =>
          subst hEq2
          exact Exists.intro N' (And.intro rfl (RedStar.tail hPM' hMN'))
  . intro hex
    match hex with
    | Exists.intro P' (And.intro hEq hred) =>
      subst hEq
      have hadd : forall Q' : SyncProc, RedStar SyncStep P Q' ->
          RedStar SyncStep (.zero :: P) (.zero :: Q') := by
        intro Q' hPQ'
        induction hPQ' with
        | refl => exact RedStar.refl _
        | tail _ hstep ih =>
          exact RedStar.tail ih ((syncStep_cons_zero_iff _ _).mpr (Exists.intro _ (And.intro rfl hstep)))
      exact hadd P' hred

/-- Adding a silent `0` subprocess preserves both `SyncMayConv` and `SyncMustConv`. -/
theorem syncConv_cons_zero (P : SyncProc) :
    (SyncMayConv (.zero :: P) <-> SyncMayConv P) /\
    (SyncMustConv (.zero :: P) <-> SyncMustConv P) := by
  have hmay : forall X : SyncProc, SyncMayConv (.zero :: X) <-> SyncMayConv X := by
    intro X
    constructor
    . intro hex
      match hex with
      | Exists.intro Q (And.intro hXQ hQ) =>
        match (syncRedStar_cons_zero_iff X Q).mp hXQ with
        | Exists.intro P' (And.intro hEq hXP') =>
          subst hEq
          simp only [IsSuccSync, List.mem_cons] at hQ
          rcases hQ with hzero | hP'
          . cases hzero
          . exact Exists.intro P' (And.intro hXP' hP')
    . intro hex
      match hex with
      | Exists.intro P' (And.intro hXP' hP') =>
        refine Exists.intro (.zero :: P') (And.intro ?_ ?_)
        . exact (syncRedStar_cons_zero_iff X (.zero :: P')).mpr
            (Exists.intro P' (And.intro rfl hXP'))
        . simp only [IsSuccSync, List.mem_cons]; exact Or.inr hP'
  refine And.intro (hmay P) ?_
  constructor
  . intro h Q hPQ
    have h1 := h (.zero :: Q)
      ((syncRedStar_cons_zero_iff P (.zero :: Q)).mpr (Exists.intro Q (And.intro rfl hPQ)))
    exact (hmay Q).mp h1
  . intro h Q hPQ
    match (syncRedStar_cons_zero_iff P Q).mp hPQ with
    | Exists.intro Q' (And.intro hEq hPQ') =>
      subst hEq
      exact (hmay Q').mpr (h Q' hPQ')

private theorem syncConv_perm_iff {P P' : SyncProc} (hperm : P.Perm P') :
    (SyncMayConv P <-> SyncMayConv P') /\ (SyncMustConv P <-> SyncMustConv P') := by
  have hmay : forall A B : SyncProc, A.Perm B -> (SyncMayConv A <-> SyncMayConv B) := by
    intro A B hAB
    constructor
    . intro hex
      match hex with
      | Exists.intro Q (And.intro hAQ hQ) =>
        match syncRedStar_perm hAB hAQ with
        | Exists.intro Q' (And.intro hQQ' hBQ') =>
          exact Exists.intro Q' (And.intro hBQ' (hQQ'.subset hQ))
    . intro hex
      match hex with
      | Exists.intro Q' (And.intro hBQ' hQ') =>
        match syncRedStar_perm hAB.symm hBQ' with
        | Exists.intro Q (And.intro hQQ' hAQ) =>
          exact Exists.intro Q (And.intro hAQ (hQQ'.subset hQ'))
  refine And.intro (hmay P P' hperm) ?_
  constructor
  . intro h Q hPQ
    match syncRedStar_perm hperm.symm hPQ with
    | Exists.intro Q0 (And.intro hQQ0 hPQ0) =>
      exact (hmay Q0 Q hQQ0.symm).mp (h Q0 hPQ0)
  . intro h Q hPQ
    match syncRedStar_perm hperm hPQ with
    | Exists.intro Q' (And.intro hQQ' hPQ') =>
      exact (hmay Q' Q hQQ'.symm).mp (h Q' hPQ')

private theorem perm_filter_nonZero_cons_zeros (P : SyncProc) :
    Exists fun k : Nat => P.Perm ((List.replicate k .zero) ++ P.filter (fun u => u != .zero)) := by
  induction P with
  | nil => exact Exists.intro 0 (by simp)
  | cons u P ih =>
    match ih with
    | Exists.intro k hk =>
      cases u with
      | zero =>
        refine Exists.intro (k + 1) ?_
        simpa [List.replicate_succ] using List.Perm.cons .zero hk
      | succ =>
        refine Exists.intro k ?_
        have h1 := List.Perm.cons .succ hk
        exact h1.trans (@List.perm_middle SyncSubproc .succ (List.replicate k .zero)
          (P.filter (fun u => u != .zero))).symm
      | send u =>
        refine Exists.intro k ?_
        have h1 := List.Perm.cons (.send u) hk
        exact h1.trans (@List.perm_middle SyncSubproc (.send u) (List.replicate k .zero)
          (P.filter (fun u => u != .zero))).symm
      | recv u =>
        refine Exists.intro k ?_
        have h1 := List.Perm.cons (.recv u) hk
        exact h1.trans (@List.perm_middle SyncSubproc (.recv u) (List.replicate k .zero)
          (P.filter (fun u => u != .zero))).symm

private theorem syncConv_replicate_zero (k : Nat) (P : SyncProc) :
    (SyncMayConv (List.replicate k .zero ++ P) <-> SyncMayConv P) /\
    (SyncMustConv (List.replicate k .zero ++ P) <-> SyncMustConv P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    have hc := syncConv_cons_zero (List.replicate k .zero ++ P)
    exact And.intro (hc.1.trans ih.1) (hc.2.trans ih.2)

/-- Structural congruence `SyncProcCongr` (commutativity/associativity of `|` and `0 | P = P`)
preserves both `SyncMayConv` and `SyncMustConv`. -/
theorem syncConv_congr {P Q : SyncProc} (hcongr : SyncProcCongr P Q) :
    (SyncMayConv P <-> SyncMayConv Q) /\ (SyncMustConv P <-> SyncMustConv Q) := by
  match perm_filter_nonZero_cons_zeros P with
  | Exists.intro kp hp =>
    match perm_filter_nonZero_cons_zeros Q with
    | Exists.intro kq hq =>
      have cP := syncConv_perm_iff hp
      have rP := syncConv_replicate_zero kp (P.filter (fun u => u != .zero))
      have cQ := syncConv_perm_iff hq
      have rQ := syncConv_replicate_zero kq (Q.filter (fun u => u != .zero))
      have cF := syncConv_perm_iff hcongr
      exact And.intro
        (cP.1.trans (rP.1.trans (cF.1.trans (rQ.1.symm.trans cQ.1.symm))))
        (cP.2.trans (rP.2.trans (cF.2.trans (rQ.2.symm.trans cQ.2.symm))))

/-! ## Section 3: The Calculus LOCKSIMPLE_{k,IS} (Definitions 2.5, 2.6, 2.7) -/

/-- Terminal symbol of a `LOCKSIMPLE` subprocess (`0` silent, or `succ` success). -/
inductive Terminal : Type where
  | zero : Terminal
  | succ : Terminal
  deriving DecidableEq, Repr

/-- Lock operation on `k` shared binary locks (`put i` or `take i`). -/
inductive LockOp (k : Nat) : Type where
  | put : Fin k -> LockOp k
  | take : Fin k -> LockOp k
  deriving DecidableEq, Repr

/-- A `LOCKSIMPLE_{k,IS}` subprocess (`Definition 2.5`): a sequence of lock operations
terminated by either `0` or `succ`. -/
structure LockSubproc (k : Nat) : Type where
  -- Sequence of lock operations executed left-to-right.
  ops : List (LockOp k)
  -- Terminal symbol reached once `ops` is empty.
  term : Terminal
  deriving DecidableEq, Repr

/-- A `LOCKSIMPLE_{k,IS}` process (parallel multiset of subprocesses). -/
abbrev LockProc (k : Nat) : Type := List (LockSubproc k)

/-- Store over `k` binary locks: `false` denotes empty (`[]`) and `true` denotes full. -/
abbrev Store (k : Nat) : Type := Fin k -> Bool

/-- Pointwise store update `C[i |-> b]`. -/
def Store.set {k : Nat} (C : Store k) (i : Fin k) (b : Bool) : Store k :=
  fun j => if j == i then b else C j

/-- Updating lock `i` sets cell `i` to `b`. -/
theorem Store.set_self {k : Nat} (C : Store k) (i : Fin k) (b : Bool) :
    Store.set C i b i = b := by
  simp [Store.set]

/-- Updating lock `i` leaves every other lock `j != i` unchanged. -/
theorem Store.set_ne {k : Nat} (C : Store k) {i j : Fin k} (hne : Not (j = i)) (b : Bool) :
    Store.set C i b j = C j := by
  simp [Store.set, hne]

/-- Runtime state `(P, C)` in `LOCKSIMPLE_{k,IS}` (`Definition 2.6`). -/
abbrev LockConfig (k : Nat) : Type := Prod (LockProc k) (Store k)

/-- Total number of remaining lock operations in a `LOCKSIMPLE` process. -/
def lockProcOpsLen {k : Nat} : LockProc k -> Nat
  | [] => 0
  | u :: P => u.ops.length + lockProcOpsLen P

/-- `lockProcOpsLen` distributes over list append. -/
theorem lockProcOpsLen_append {k : Nat} (P Q : LockProc k) :
    lockProcOpsLen (P ++ Q) = lockProcOpsLen P + lockProcOpsLen Q := by
  induction P with
  | nil => simp [lockProcOpsLen]
  | cons u P ih => simp [lockProcOpsLen, ih, Nat.add_assoc]

/-- Boolean check whether a `LOCKSIMPLE` process has a top-level success subprocess. -/
def isSuccLockBool {k : Nat} (P : LockProc k) : Bool :=
  P.any (fun u => u.ops.isEmpty && (u.term == .succ))

/-- A `LOCKSIMPLE` process is successful iff `{ ops := [], term := .succ }` is present
(`Definition 2.7`). -/
def IsSuccLock {k : Nat} (P : LockProc k) : Prop :=
  Membership.mem P { ops := [], term := .succ }

/-- Equivalence between `isSuccLockBool` and `IsSuccLock`. -/
theorem isSuccLockBool_eq_true_iff {k : Nat} (P : LockProc k) :
    isSuccLockBool P = true <-> IsSuccLock P := by
  simp only [isSuccLockBool, List.any_eq_true, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq,
    IsSuccLock]
  constructor
  . intro hex
    match hex with
    | Exists.intro u (And.intro hu (And.intro hops hterm)) =>
      cases u with
      | mk ops term =>
        subst hops; subst hterm
        exact hu
  . intro hmem
    exact Exists.intro { ops := [], term := .succ } (And.intro hmem (And.intro rfl rfl))

/-- Success predicate on `LOCKSIMPLE` configurations `(P, C)`. -/
def IsSuccLockCfg {k : Nat} (cfg : LockConfig k) : Prop :=
  IsSuccLock cfg.1

/-- Small-step operational semantics `LockStep k` of `LOCKSIMPLE_{k,IS}` (`Definition 2.6`):
`put i` sets `C i` from `false` to `true` (blocking when `C i = true`), while `take i`
always sets `C i` to `false`. -/
inductive LockStep (k : Nat) : ARS (LockConfig k) where
  | putStep (pre post : LockProc k) (i : Fin k) (rest : List (LockOp k))
      (t : Terminal) (C : Store k) (hempty : C i = false) :
      LockStep k
        (pre ++ [{ ops := .put i :: rest, term := t }] ++ post, C)
        (pre ++ [{ ops := rest, term := t }] ++ post, Store.set C i true)
  | takeStep (pre post : LockProc k) (i : Fin k) (rest : List (LockOp k))
      (t : Terminal) (C : Store k) :
      LockStep k
        (pre ++ [{ ops := .take i :: rest, term := t }] ++ post, C)
        (pre ++ [{ ops := rest, term := t }] ++ post, Store.set C i false)

/-- May-convergence in `LOCKSIMPLE_{k,IS}` (`Definition 2.7`). -/
abbrev LockMayConv (k : Nat) (cfg : LockConfig k) : Prop :=
  MayConv (LockStep k) IsSuccLockCfg cfg

/-- Must-convergence in `LOCKSIMPLE_{k,IS}` (`Definition 2.7`). -/
abbrev LockMustConv (k : Nat) (cfg : LockConfig k) : Prop :=
  MustConv (LockStep k) IsSuccLockCfg cfg

/-- Must-divergence in `LOCKSIMPLE_{k,IS}` (`Definition 2.7`). -/
abbrev LockMustDiv (k : Nat) (cfg : LockConfig k) : Prop :=
  MustDiv (LockStep k) IsSuccLockCfg cfg

/-- Every `LockStep k` preserves top-level success. -/
theorem lockStep_preserves_succ {k : Nat} (c1 c2 : LockConfig k) (h : LockStep k c1 c2) :
    IsSuccLockCfg c1 -> IsSuccLockCfg c2 := by
  intro hc
  cases h with
  | putStep pre post i rest t C _ =>
    simp only [IsSuccLockCfg, IsSuccLock, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hc |-
    rcases hc with (hpre | hmid) | hpost
    . exact Or.inl (Or.inl hpre)
    . cases hmid
    . exact Or.inr hpost
  | takeStep pre post i rest t C =>
    simp only [IsSuccLockCfg, IsSuccLock, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hc |-
    rcases hc with (hpre | hmid) | hpost
    . exact Or.inl (Or.inl hpre)
    . cases hmid
    . exact Or.inr hpost

/-- Every `LockStep k` strictly decreases total remaining operation count. -/
theorem lockStep_opsLen_lt {k : Nat} (c1 c2 : LockConfig k) (h : LockStep k c1 c2) :
    lockProcOpsLen c2.1 < lockProcOpsLen c1.1 := by
  cases h with
  | putStep pre post i rest t C _ =>
    simp only [lockProcOpsLen_append, lockProcOpsLen, Nat.add_zero, List.length_cons]
    omega
  | takeStep pre post i rest t C =>
    simp only [lockProcOpsLen_append, lockProcOpsLen, Nat.add_zero, List.length_cons]
    omega

/-- `LockStep k` is `Noetherian` (every execution terminates). -/
theorem lockStep_noetherian (k : Nat) : Noetherian (LockStep k) :=
  noetherian_of_measure (fun c : LockConfig k => lockProcOpsLen c.1) lockStep_opsLen_lt

/-- Finite-step equivalence for `LOCKSIMPLE_{k,IS}`: a configuration is must-convergent
iff every reachable normal form is successful. -/
theorem lockMustConv_iff_all_nf_succ {k : Nat} (cfg : LockConfig k) :
    LockMustConv k cfg <-> (forall nf, HasNormalForm (LockStep k) cfg nf -> IsSuccLockCfg nf) :=
  mustConv_iff_all_normalForms_succ (lockStep_noetherian k) lockStep_preserves_succ cfg

/-- Reachability of a deadlocked non-successful configuration refutes `LockMustConv`. -/
theorem lockDeadlock_not_mustConv {k : Nat} {cfg nf : LockConfig k}
    (hred : RedStar (LockStep k) cfg nf) (hnf : IsNormalForm (LockStep k) nf)
    (hns : Not (IsSuccLockCfg nf)) : Not (LockMustConv k cfg) :=
  deadlock_not_mustConv hred hnf hns

/-- Left-framing a `LockStep` reduction by an inert/parallel process `R`. -/
theorem lockStep_frame_left {k : Nat} (R : LockProc k) {P P' : LockProc k} {C C' : Store k}
    (h : LockStep k (P, C) (P', C')) : LockStep k (R ++ P, C) (R ++ P', C') := by
  cases h with
  | putStep pre post i rest t C hempty =>
    have h1 := LockStep.putStep (R ++ pre) post i rest t C hempty
    simpa [List.append_assoc] using h1
  | takeStep pre post i rest t C =>
    have h1 := LockStep.takeStep (R ++ pre) post i rest t C
    simpa [List.append_assoc] using h1

/-- Right-framing a `LockStep` reduction by a parallel process `R`. -/
theorem lockStep_frame_right {k : Nat} (R : LockProc k) {P P' : LockProc k} {C C' : Store k}
    (h : LockStep k (P, C) (P', C')) : LockStep k (P ++ R, C) (P' ++ R, C') := by
  cases h with
  | putStep pre post i rest t C hempty =>
    have h1 := LockStep.putStep pre (post ++ R) i rest t C hempty
    simpa [List.append_assoc] using h1
  | takeStep pre post i rest t C =>
    have h1 := LockStep.takeStep pre (post ++ R) i rest t C
    simpa [List.append_assoc] using h1

/-- Lifting `lockStep_frame_left` to `RedStar (LockStep k)`. -/
theorem lockRedStar_frame_left {k : Nat} (R : LockProc k) {P P' : LockProc k} {C C' : Store k}
    (h : RedStar (LockStep k) (P, C) (P', C')) :
    RedStar (LockStep k) (R ++ P, C) (R ++ P', C') := by
  suffices hgen : forall c1 c2 : LockConfig k, RedStar (LockStep k) c1 c2 ->
      RedStar (LockStep k) (R ++ c1.1, c1.2) (R ++ c2.1, c2.2) from
    hgen (P, C) (P', C') h
  intro c1 c2 hred
  induction hred with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (lockStep_frame_left R hstep)

/-- Lifting `lockStep_frame_right` to `RedStar (LockStep k)`. -/
theorem lockRedStar_frame_right {k : Nat} (R : LockProc k) {P P' : LockProc k} {C C' : Store k}
    (h : RedStar (LockStep k) (P, C) (P', C')) :
    RedStar (LockStep k) (P ++ R, C) (P' ++ R, C') := by
  suffices hgen : forall c1 c2 : LockConfig k, RedStar (LockStep k) c1 c2 ->
      RedStar (LockStep k) (c1.1 ++ R, c1.2) (c2.1 ++ R, c2.2) from
    hgen (P, C) (P', C') h
  intro c1 c2 hred
  induction hred with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (lockStep_frame_right R hstep)

/-- Helper appending a dormant tail subprocess `(dormant.ops, dormant.term)` onto an
active prefix subprocess `active`. -/
def attachTail {k : Nat} (active dormant : LockSubproc k) : LockSubproc k :=
  { ops := active.ops ++ dormant.ops, term := dormant.term }

private theorem split_list_by_lengths {alpha : Type} (xs : List alpha) (n m : Nat)
    (hlen : xs.length = n + 1 + m) :
    Exists fun dpre : List alpha => Exists fun du : alpha => Exists fun dpost : List alpha =>
      xs = dpre ++ [du] ++ dpost /\ n = dpre.length /\ m = dpost.length := by
  have hd_drop := List.take_append_drop n xs
  have hrem_len : (xs.drop n).length = m + 1 := by
    simp only [List.length_drop, hlen]
    omega
  cases hdrop : xs.drop n with
  | nil =>
    simp [hdrop] at hrem_len
  | cons du dpost =>
    refine Exists.intro (xs.take n) (Exists.intro du (Exists.intro dpost ?_))
    have h2 : dpost.length + 1 = m + 1 := by
      rw [<- hrem_len, hdrop, List.length_cons]
    refine And.intro ?_ (And.intro ?_ ?_)
    . calc xs = xs.take n ++ xs.drop n := hd_drop.symm
        _ = xs.take n ++ [du] ++ dpost := by rw [hdrop]; simp
    . simp only [List.length_take, hlen]; omega
    . omega

private theorem zipWith_attachTail_step {k : Nat}
    {actives actives' dormants : LockProc k} {C C' : Store k}
    (hlen : actives.length = dormants.length)
    (hstep : LockStep k (actives, C) (actives', C')) :
    LockStep k (List.zipWith attachTail actives dormants, C)
      (List.zipWith attachTail actives' dormants, C') /\
      actives'.length = dormants.length := by
  have hsplit_and_zip : forall (pre post : LockProc k) (op : LockOp k) (rest : List (LockOp k))
      (t : Terminal),
      (pre ++ [LockSubproc.mk (op :: rest) t] ++ post).length = dormants.length ->
      Exists fun dpre : LockProc k => Exists fun du : LockSubproc k =>
        Exists fun dpost : LockProc k =>
          dormants = dpre ++ [du] ++ dpost /\
          List.zipWith attachTail (pre ++ [LockSubproc.mk (op :: rest) t] ++ post) dormants =
            List.zipWith attachTail pre dpre ++
              [LockSubproc.mk (op :: (rest ++ du.ops)) du.term] ++
              List.zipWith attachTail post dpost /\
          List.zipWith attachTail (pre ++ [LockSubproc.mk rest t] ++ post) dormants =
            List.zipWith attachTail pre dpre ++
              [LockSubproc.mk (rest ++ du.ops) du.term] ++
              List.zipWith attachTail post dpost /\
          (pre ++ [LockSubproc.mk rest t] ++ post).length = dormants.length := by
    intro pre post op rest t hl
    have hlen_eq : dormants.length = pre.length + 1 + post.length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      omega
    match split_list_by_lengths dormants pre.length post.length hlen_eq with
    | Exists.intro dpre (Exists.intro du (Exists.intro dpost (And.intro hdeq (And.intro hp1 hp2)))) =>
      subst hdeq
      refine Exists.intro dpre (Exists.intro du (Exists.intro dpost ?_))
      have hlen_out : (pre ++ [LockSubproc.mk rest t] ++ post).length =
          (dpre ++ [du] ++ dpost).length := by
        simp [List.length_append, hp1, hp2]
      have hzip1 : List.zipWith attachTail
          (pre ++ [LockSubproc.mk (op :: rest) t] ++ post) (dpre ++ [du] ++ dpost) =
          List.zipWith attachTail pre dpre ++
            [LockSubproc.mk (op :: (rest ++ du.ops)) du.term] ++
            List.zipWith attachTail post dpost := by
        rw [List.append_assoc, List.append_assoc, List.zipWith_append hp1]
        simp [List.zipWith_cons_cons, attachTail, List.append_assoc]
      have hzip2 : List.zipWith attachTail
          (pre ++ [LockSubproc.mk rest t] ++ post) (dpre ++ [du] ++ dpost) =
          List.zipWith attachTail pre dpre ++
            [LockSubproc.mk (rest ++ du.ops) du.term] ++
            List.zipWith attachTail post dpost := by
        rw [List.append_assoc, List.append_assoc, List.zipWith_append hp1]
        simp [List.zipWith_cons_cons, attachTail, List.append_assoc]
      exact And.intro rfl (And.intro hzip1 (And.intro hzip2 hlen_out))
  cases hstep with
  | putStep pre post i rest t C hempty =>
    match hsplit_and_zip pre post (.put i) rest t hlen with
    | Exists.intro _ (Exists.intro du (Exists.intro _
        (And.intro _ (And.intro hzip1 (And.intro hzip2 hlen_out))))) =>
      refine And.intro ?_ hlen_out
      rw [hzip1, hzip2]
      exact LockStep.putStep _ _ i (rest ++ du.ops) du.term C hempty
  | takeStep pre post i rest t C =>
    match hsplit_and_zip pre post (.take i) rest t hlen with
    | Exists.intro _ (Exists.intro du (Exists.intro _
        (And.intro _ (And.intro hzip1 (And.intro hzip2 hlen_out))))) =>
      refine And.intro ?_ hlen_out
      rw [hzip1, hzip2]
      exact LockStep.takeStep _ _ i (rest ++ du.ops) du.term C

/-- Unified tail-attachment replay lemma for `RedStar (LockStep k)`: any reduction on
prefix subprocesses `actives` replays identically when dormant tails and terminals are
attached via `attachTail` (subsuming both terminal substitution and prefix execution). -/
theorem lockRedStar_zipWith_attachTail {k : Nat}
    {actives actives' dormants : LockProc k} {C C' : Store k}
    (hlen : actives.length = dormants.length)
    (hred : RedStar (LockStep k) (actives, C) (actives', C')) :
    RedStar (LockStep k) (List.zipWith attachTail actives dormants, C)
      (List.zipWith attachTail actives' dormants, C') := by
  suffices hgen : forall c1 c2 : LockConfig k, RedStar (LockStep k) c1 c2 ->
      c1.1.length = dormants.length ->
      RedStar (LockStep k) (List.zipWith attachTail c1.1 dormants, c1.2)
        (List.zipWith attachTail c2.1 dormants, c2.2) /\ c2.1.length = dormants.length from
    (hgen (actives, C) (actives', C') hred hlen).1
  intro c1 c2 h
  induction h with
  | refl => intro h1; exact And.intro (RedStar.refl _) h1
  | tail _ hstep ih =>
    intro h1
    match ih h1 with
    | And.intro hprefix hm =>
      match zipWith_attachTail_step hm hstep with
      | And.intro hlast hlen2 =>
        exact And.intro (RedStar.tail hprefix hlast) hlen2

private theorem lockStep_perm_aux {k : Nat} {pre post P' : LockProc k}
    {u u' : LockSubproc k}
    (hperm : (pre ++ [u] ++ post).Perm P') :
    Exists fun pre' : LockProc k => Exists fun post' : LockProc k =>
      P' = pre' ++ [u] ++ post' /\
      (pre ++ [u'] ++ post).Perm (pre' ++ [u'] ++ post') := by
  have hmem : Membership.mem P' u := hperm.subset (by simp)
  match List.append_of_mem hmem with
  | Exists.intro pre' (Exists.intro post' hpeq) =>
    subst hpeq
    have h1 := @List.perm_middle (LockSubproc k) u pre post
    have h2 := @List.perm_middle (LockSubproc k) u pre' post'
    have hperm' : (pre ++ u :: post).Perm (pre' ++ u :: post') := by
      simpa [List.append_assoc] using hperm
    have hrest : (pre ++ post).Perm (pre' ++ post') :=
      List.Perm.cons_inv ((h1.symm.trans hperm').trans h2)
    have hq1 := @List.perm_middle (LockSubproc k) u' pre post
    have hq2 := @List.perm_middle (LockSubproc k) u' pre' post'
    refine Exists.intro pre' (Exists.intro post' (And.intro ?_ ?_))
    . simp [List.append_assoc]
    . simpa [List.append_assoc] using (hq1.trans (List.Perm.cons u' hrest)).trans hq2.symm

/-- `LockStep k` respects `List.Perm` up to permutation of the resulting process. -/
theorem lockStep_perm {k : Nat} {P P' Q : LockProc k} {C C' : Store k}
    (hperm : P.Perm P') (hstep : LockStep k (P, C) (Q, C')) :
    Exists fun Q' => Q.Perm Q' /\ LockStep k (P', C) (Q', C') := by
  cases hstep with
  | putStep pre post i rest t C hempty =>
    match lockStep_perm_aux (u' := LockSubproc.mk rest t) hperm with
    | Exists.intro pre' (Exists.intro post' (And.intro hpeq hqperm)) =>
      subst hpeq
      exact Exists.intro (pre' ++ [LockSubproc.mk rest t] ++ post')
        (And.intro hqperm (LockStep.putStep pre' post' i rest t C hempty))
  | takeStep pre post i rest t C =>
    match lockStep_perm_aux (u' := LockSubproc.mk rest t) hperm with
    | Exists.intro pre' (Exists.intro post' (And.intro hpeq hqperm)) =>
      subst hpeq
      exact Exists.intro (pre' ++ [LockSubproc.mk rest t] ++ post')
        (And.intro hqperm (LockStep.takeStep pre' post' i rest t C))

/-- `RedStar (LockStep k)` respects `List.Perm` up to permutation of the resulting process. -/
theorem lockRedStar_perm {k : Nat} {P P' Q : LockProc k} {C C' : Store k}
    (hperm : P.Perm P') (hred : RedStar (LockStep k) (P, C) (Q, C')) :
    Exists fun Q' => Q.Perm Q' /\ RedStar (LockStep k) (P', C) (Q', C') := by
  suffices hgen : forall c1 c2 : LockConfig k, RedStar (LockStep k) c1 c2 ->
      forall P1 : LockProc k, c1.1.Perm P1 ->
      Exists fun Q1 => c2.1.Perm Q1 /\ RedStar (LockStep k) (P1, c1.2) (Q1, c2.2) from
    hgen (P, C) (Q, C') hred P' hperm
  intro c1 c2 h
  induction h with
  | refl => intro P1 hp; exact Exists.intro P1 (And.intro hp (RedStar.refl _))
  | tail _ hstep ih =>
    intro P1 hp
    match ih P1 hp with
    | Exists.intro M1 (And.intro hMM1 hPM1) =>
      match lockStep_perm hMM1 hstep with
      | Exists.intro Q1 (And.intro hQQ1 hMQ1) =>
        exact Exists.intro Q1 (And.intro hQQ1 (RedStar.tail hPM1 hMQ1))

/-- Permutation of a `LOCKSIMPLE` process preserves `LockMayConv` and `LockMustConv`. -/
theorem lockConv_perm_iff {k : Nat} {P P' : LockProc k} (hperm : P.Perm P') (C : Store k) :
    (LockMayConv k (P, C) <-> LockMayConv k (P', C)) /\
    (LockMustConv k (P, C) <-> LockMustConv k (P', C)) := by
  have hmay : forall A B : LockProc k, forall D : Store k,
      A.Perm B -> (LockMayConv k (A, D) <-> LockMayConv k (B, D)) := by
    intro A B D hAB
    constructor
    . intro hex
      match hex with
      | Exists.intro (Q, E) (And.intro hAQ hQ) =>
        match lockRedStar_perm hAB hAQ with
        | Exists.intro Q' (And.intro hQQ' hBQ') =>
          exact Exists.intro (Q', E) (And.intro hBQ' (hQQ'.subset hQ))
    . intro hex
      match hex with
      | Exists.intro (Q', E) (And.intro hBQ' hQ') =>
        match lockRedStar_perm hAB.symm hBQ' with
        | Exists.intro Q (And.intro hQQ' hAQ) =>
          exact Exists.intro (Q, E) (And.intro hAQ (hQQ'.subset hQ'))
  refine And.intro (hmay P P' C hperm) ?_
  constructor
  . intro h qe hPQ
    match qe with
    | (Q, E) =>
      match lockRedStar_perm hperm.symm hPQ with
      | Exists.intro Q0 (And.intro hQQ0 hPQ0) =>
        exact (hmay Q0 Q E hQQ0.symm).mp (h (Q0, E) hPQ0)
  . intro h qe hPQ'
    match qe with
    | (Q', E) =>
      match lockRedStar_perm hperm hPQ' with
      | Exists.intro Q (And.intro hQQ' hPQ) =>
        exact (hmay Q Q' E hQQ'.symm).mp (h (Q, E) hPQ)

/-- Count of `put i` operations in an op sequence. -/
def countPutOp {k : Nat} (i : Fin k) : List (LockOp k) -> Nat
  | [] => 0
  | .put j :: rest => (if j == i then 1 else 0) + countPutOp i rest
  | .take _ :: rest => countPutOp i rest

/-- Count of `take i` operations in an op sequence. -/
def countTakeOp {k : Nat} (i : Fin k) : List (LockOp k) -> Nat
  | [] => 0
  | .put _ :: rest => countTakeOp i rest
  | .take j :: rest => (if j == i then 1 else 0) + countTakeOp i rest

/-- Total `put i` count across a `LockProc`. -/
def countPutProc {k : Nat} (i : Fin k) : LockProc k -> Nat
  | [] => 0
  | u :: P => countPutOp i u.ops + countPutProc i P

/-- Total `take i` count across a `LockProc`. -/
def countTakeProc {k : Nat} (i : Fin k) : LockProc k -> Nat
  | [] => 0
  | u :: P => countTakeOp i u.ops + countTakeProc i P

private theorem countPutProc_append {k : Nat} (i : Fin k) (P Q : LockProc k) :
    countPutProc i (P ++ Q) = countPutProc i P + countPutProc i Q := by
  induction P with
  | nil => simp [countPutProc]
  | cons u P ih => simp [countPutProc, ih, Nat.add_assoc]

private theorem countTakeProc_append {k : Nat} (i : Fin k) (P Q : LockProc k) :
    countTakeProc i (P ++ Q) = countTakeProc i P + countTakeProc i Q := by
  induction P with
  | nil => simp [countTakeProc]
  | cons u P ih => simp [countTakeProc, ih, Nat.add_assoc]

/-- Boolean indicator `1` if `true`, `0` if `false`. -/
def boolNat (b : Bool) : Nat := if b then 1 else 0

private theorem lockStep_put_take_balance {k : Nat} (i : Fin k) {c1 c2 : LockConfig k}
    (hstep : LockStep k c1 c2) :
    boolNat (c2.2 i) + countTakeProc i c1.1 + countPutProc i c2.1 >=
      boolNat (c1.2 i) + countPutProc i c1.1 + countTakeProc i c2.1 := by
  cases hstep with
  | putStep pre post j rest t D hempty =>
    simp only [countPutProc_append, countTakeProc_append, countPutProc, countTakeProc,
      countPutOp, countTakeOp]
    by_cases hji : j = i
    . subst hji
      simp [Store.set_self, hempty, boolNat]
      omega
    . have hne : (i == j) = false := beq_false_of_ne (Ne.symm hji)
      have hji_b : (j == i) = false := beq_false_of_ne hji
      simp [Store.set, hne, hji_b]
      omega
  | takeStep pre post j rest t D =>
    simp only [countPutProc_append, countTakeProc_append, countPutProc, countTakeProc,
      countPutOp, countTakeOp]
    by_cases hji : j = i
    . subst hji
      simp only [beq_self_eq_true, ite_true, Store.set_self, boolNat]
      cases hD : D j <;> simp <;> omega
    . have hne : (i == j) = false := beq_false_of_ne (Ne.symm hji)
      have hji_b : (j == i) = false := beq_false_of_ne hji
      simp [Store.set, hne, hji_b]
      omega

/-- Net put/take balance invariant along any `RedStar (LockStep k)` execution (used in
Proposition 4.2): the store value on lock `i` plus remaining `put i` minus consumed
`take i` cannot decrease below its final value. -/
theorem lockRedStar_put_take_balance {k : Nat} (i : Fin k) {P P' : LockProc k}
    {C C' : Store k} (h : RedStar (LockStep k) (P, C) (P', C')) :
    boolNat (C' i) + countTakeProc i P + countPutProc i P' >=
      boolNat (C i) + countPutProc i P + countTakeProc i P' := by
  suffices hgen : forall c1 c2 : LockConfig k, RedStar (LockStep k) c1 c2 ->
      boolNat (c2.2 i) + countTakeProc i c1.1 + countPutProc i c2.1 >=
        boolNat (c1.2 i) + countPutProc i c1.1 + countTakeProc i c2.1 from
    hgen (P, C) (P', C') h
  intro c1 c2 hred
  induction hred with
  | refl => omega
  | tail _ hstep ih =>
    have hs := lockStep_put_take_balance i hstep
    omega

/-! ## Section 4: Compositional Translations (Definition 2.8) and Symmetries -/

/-- A compositional translation `SYNCSIMPLE -> LOCKSIMPLE_{k,IS}` (`Definition 2.8`),
determined by the lock-operation sequences `(bang, ques)` translating `!` and `?`. -/
structure LockTranslation (k : Nat) : Type where
  -- Sequence of lock operations translating `!`.
  bang : List (LockOp k)
  -- Sequence of lock operations translating `?`.
  ques : List (LockOp k)
  deriving DecidableEq, Repr

/-- Compositional translation of a single `SYNCSIMPLE` subprocess. -/
def LockTranslation.transSub {k : Nat} (tau : LockTranslation k) :
    SyncSubproc -> LockSubproc k
  | .zero => { ops := [], term := .zero }
  | .succ => { ops := [], term := .succ }
  | .send u =>
    let sub := tau.transSub u
    { ops := tau.bang ++ sub.ops, term := sub.term }
  | .recv u =>
    let sub := tau.transSub u
    { ops := tau.ques ++ sub.ops, term := sub.term }

/-- Compositional translation of a `SYNCSIMPLE` process (`Definition 2.8`). -/
def LockTranslation.transProc {k : Nat} (tau : LockTranslation k) (P : SyncProc) : LockProc k :=
  P.map tau.transSub

/-- `transProc` distributes over parallel composition `++`. -/
theorem LockTranslation.transProc_append {k : Nat} (tau : LockTranslation k)
    (P Q : SyncProc) : tau.transProc (P ++ Q) = tau.transProc P ++ tau.transProc Q :=
  List.map_append

/-- Any mapping `(f, F)` satisfying the compositional equations of `Definition 2.8`
coincides with `LockTranslation.transProc (LockTranslation.mk b q)`. -/
theorem compositional_map_eq_pair {k : Nat}
    (b q : List (LockOp k))
    (f : SyncSubproc -> LockSubproc k) (F : SyncProc -> LockProc k)
    (hf0 : f .zero = { ops := [], term := .zero })
    (hfs : f .succ = { ops := [], term := .succ })
    (hfb : forall u, f (.send u) = { ops := b ++ (f u).ops, term := (f u).term })
    (hfq : forall u, f (.recv u) = { ops := q ++ (f u).ops, term := (f u).term })
    (hFnil : F [] = [])
    (hFsing : forall u, F [u] = [f u])
    (hFapp : forall P1 P2, F (P1 ++ P2) = F P1 ++ F P2)
    (P : SyncProc) :
    F P = LockTranslation.transProc (LockTranslation.mk b q) P := by
  have hf_eq : forall u, f u = LockTranslation.transSub (LockTranslation.mk b q) u := by
    intro u
    induction u with
    | zero => exact hf0
    | succ => exact hfs
    | send u ih => rw [hfb u, ih]; rfl
    | recv u ih => rw [hfq u, ih]; rfl
  induction P with
  | nil => exact hFnil
  | cons u P ih =>
    change F ([u] ++ P) = _
    rw [hFapp [u] P, hFsing u, hf_eq u, ih]
    rfl

/-- Correctness of a translation `tau` into `LOCKSIMPLE_{k,IS}` (`Definition 2.8`):
`tau` preserves and reflects both may-convergence and must-convergence on every
`SYNCSIMPLE` process. -/
def CorrectTranslation (k : Nat) (IS : Store k) (tau : LockTranslation k) : Prop :=
  forall P : SyncProc,
    (SyncMayConv P <-> LockMayConv k (tau.transProc P, IS)) /\
    (SyncMustConv P <-> LockMustConv k (tau.transProc P, IS))

/-- Swapping `!` and `?` in a `LockTranslation`. -/
def LockTranslation.flipBangQues {k : Nat} (tau : LockTranslation k) : LockTranslation k :=
  LockTranslation.mk tau.ques tau.bang

/-- Swapping `!` and `?` commutes with `flipSyncSub`. -/
theorem LockTranslation.flipBangQues_transSub {k : Nat} (tau : LockTranslation k)
    (u : SyncSubproc) :
    tau.flipBangQues.transSub u = tau.transSub (flipSyncSub u) := by
  induction u with
  | zero => rfl
  | succ => rfl
  | send u ih =>
    dsimp only [LockTranslation.flipBangQues] at ih
    simp only [LockTranslation.transSub, LockTranslation.flipBangQues, flipSyncSub]
    rw [ih]
  | recv u ih =>
    dsimp only [LockTranslation.flipBangQues] at ih
    simp only [LockTranslation.transSub, LockTranslation.flipBangQues, flipSyncSub]
    rw [ih]

/-- Swapping `!` and `?` preserves correctness of a translation (`!`/`?` duality). -/
theorem correctTranslation_flipBangQues {k : Nat} {IS : Store k} {tau : LockTranslation k}
    (hcorr : CorrectTranslation k IS tau) :
    CorrectTranslation k IS tau.flipBangQues := by
  intro P
  have htr : tau.flipBangQues.transProc P = tau.transProc (flipSyncProc P) := by
    induction P with
    | nil => rfl
    | cons u P ih =>
      simp only [LockTranslation.transProc, flipSyncProc, List.map_cons] at ih |-
      rw [LockTranslation.flipBangQues_transSub, ih]
  rw [htr]
  have hfc := syncConv_flip_iff P
  have hcf := hcorr (flipSyncProc P)
  exact And.intro (hfc.1.symm.trans hcf.1) (hfc.2.symm.trans hcf.2)

/-- Swap index `0 <-> 1` on `Fin 2`. -/
def swapFin2 (i : Fin 2) : Fin 2 :=
  if i.1 == 0 then 1 else 0

/-- `swapFin2` is an involution on `Fin 2`. -/
theorem swapFin2_involutive (i : Fin 2) : swapFin2 (swapFin2 i) = i := by
  cases i with
  | mk v hv =>
    match v with
    | 0 => rfl
    | 1 => rfl

/-- Swap locks `0 <-> 1` on a `LockOp 2`. -/
def swapLockOp2 : LockOp 2 -> LockOp 2
  | .put i => .put (swapFin2 i)
  | .take i => .take (swapFin2 i)

/-- Swap locks `0 <-> 1` on a `LockSubproc 2`. -/
def swapLockSub2 (u : LockSubproc 2) : LockSubproc 2 :=
  { ops := u.ops.map swapLockOp2, term := u.term }

/-- Swap locks `0 <-> 1` on a `LockProc 2`. -/
def swapLockProc2 (P : LockProc 2) : LockProc 2 :=
  P.map swapLockSub2

/-- Swap locks `0 <-> 1` on a `Store 2`. -/
def swapStore2 (C : Store 2) : Store 2 :=
  fun i => C (swapFin2 i)

/-- Swap locks `0 <-> 1` on a `LockTranslation 2`. -/
def LockTranslation.swapLocks2 (tau : LockTranslation 2) : LockTranslation 2 :=
  LockTranslation.mk (tau.bang.map swapLockOp2) (tau.ques.map swapLockOp2)

private theorem swapLockOp2_involutive (op : LockOp 2) :
    swapLockOp2 (swapLockOp2 op) = op := by
  cases op with
  | put i => simp [swapLockOp2, swapFin2_involutive]
  | take i => simp [swapLockOp2, swapFin2_involutive]

/-- `swapLockSub2` is an involution. -/
theorem swapLockSub2_involutive (u : LockSubproc 2) : swapLockSub2 (swapLockSub2 u) = u := by
  cases u with
  | mk ops term =>
    simp only [swapLockSub2]
    congr
    induction ops with
    | nil => rfl
    | cons op rest ih => simp [swapLockOp2_involutive, ih]

/-- `swapLockProc2` is an involution. -/
theorem swapLockProc2_involutive (P : LockProc 2) : swapLockProc2 (swapLockProc2 P) = P := by
  induction P with
  | nil => rfl
  | cons u P ih => simp [swapLockProc2, swapLockSub2_involutive] at ih |-; exact ih

/-- `swapStore2` is an involution. -/
theorem swapStore2_involutive (C : Store 2) : swapStore2 (swapStore2 C) = C := by
  funext i
  simp [swapStore2, swapFin2_involutive]

private theorem swapStore2_set (C : Store 2) (i : Fin 2) (b : Bool) :
    swapStore2 (Store.set C i b) = Store.set (swapStore2 C) (swapFin2 i) b := by
  funext j
  simp only [swapStore2, Store.set]
  have hiff : (swapFin2 j == i) = (j == swapFin2 i) := by
    cases i with
    | mk vi hvi =>
      cases j with
      | mk vj hvj =>
        match vi, vj with
        | 0, 0 => rfl
        | 0, 1 => rfl
        | 1, 0 => rfl
        | 1, 1 => rfl
  rw [hiff]

/-- Swapping locks `0 <-> 1` preserves `LockStep 2`. -/
theorem lockStep_swap2 {c1 c2 : LockConfig 2} (h : LockStep 2 c1 c2) :
    LockStep 2 (swapLockProc2 c1.1, swapStore2 c1.2) (swapLockProc2 c2.1, swapStore2 c2.2) := by
  cases h with
  | putStep pre post i rest t C hempty =>
    simp only [swapLockProc2, List.map_append, List.map_cons, List.map_nil, swapLockSub2]
    rw [swapStore2_set]
    have hempty' : swapStore2 C (swapFin2 i) = false := by
      simp [swapStore2, swapFin2_involutive, hempty]
    exact LockStep.putStep (pre.map swapLockSub2) (post.map swapLockSub2) (swapFin2 i)
      (rest.map swapLockOp2) t (swapStore2 C) hempty'
  | takeStep pre post i rest t C =>
    simp only [swapLockProc2, List.map_append, List.map_cons, List.map_nil, swapLockSub2]
    rw [swapStore2_set]
    exact LockStep.takeStep (pre.map swapLockSub2) (post.map swapLockSub2) (swapFin2 i)
      (rest.map swapLockOp2) t (swapStore2 C)

private theorem lockRedStar_swap2 {P Q : LockProc 2} {C D : Store 2}
    (h : RedStar (LockStep 2) (P, C) (Q, D)) :
    RedStar (LockStep 2) (swapLockProc2 P, swapStore2 C) (swapLockProc2 Q, swapStore2 D) := by
  suffices hgen : forall c1 c2 : LockConfig 2, RedStar (LockStep 2) c1 c2 ->
      RedStar (LockStep 2) (swapLockProc2 c1.1, swapStore2 c1.2)
        (swapLockProc2 c2.1, swapStore2 c2.2) from
    hgen (P, C) (Q, D) h
  intro c1 c2 hred
  induction hred with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (lockStep_swap2 hstep)

/-- `swapLockProc2` / `swapStore2` preserves and reflects `LockMayConv` and `LockMustConv`. -/
theorem lockConv_swap2_iff (P : LockProc 2) (C : Store 2) :
    (LockMayConv 2 (swapLockProc2 P, swapStore2 C) <-> LockMayConv 2 (P, C)) /\
    (LockMustConv 2 (swapLockProc2 P, swapStore2 C) <-> LockMustConv 2 (P, C)) := by
  have hsucc : forall X : LockProc 2, IsSuccLock (swapLockProc2 X) <-> IsSuccLock X := by
    intro X
    constructor
    . intro hx
      simp only [IsSuccLock, swapLockProc2, List.mem_map] at hx
      match hx with
      | Exists.intro u (And.intro hu heq) =>
        cases u with
        | mk ops term =>
          simp only [swapLockSub2, LockSubproc.mk.injEq] at heq
          match heq with
          | And.intro hops hterm =>
            subst hterm
            cases ops with
            | nil => exact hu
            | cons _ _ => cases hops
    . intro hx
      simp only [IsSuccLock, swapLockProc2, List.mem_map]
      exact Exists.intro { ops := [], term := .succ } (And.intro hx rfl)
  have hmay : forall X : LockProc 2, forall D : Store 2,
      LockMayConv 2 (swapLockProc2 X, swapStore2 D) <-> LockMayConv 2 (X, D) := by
    intro X D
    constructor
    . intro hex
      match hex with
      | Exists.intro (Y, E) (And.intro hXY hY) =>
        refine Exists.intro (swapLockProc2 Y, swapStore2 E) (And.intro ?_ ((hsucc Y).mpr hY))
        have h2 := lockRedStar_swap2 hXY
        rw [swapLockProc2_involutive X, swapStore2_involutive D] at h2
        exact h2
    . intro hex
      match hex with
      | Exists.intro (Y, E) (And.intro hXY hY) =>
        exact Exists.intro (swapLockProc2 Y, swapStore2 E)
          (And.intro (lockRedStar_swap2 hXY) ((hsucc Y).mpr hY))
  refine And.intro (hmay P C) ?_
  constructor
  . intro h qd hPQ
    match qd with
    | (Q, D) =>
      exact (hmay Q D).mp (h (swapLockProc2 Q, swapStore2 D) (lockRedStar_swap2 hPQ))
  . intro h qd hPQ
    match qd with
    | (Q, D) =>
      have hPQ' : RedStar (LockStep 2) (P, C) (swapLockProc2 Q, swapStore2 D) := by
        have h2 := lockRedStar_swap2 hPQ
        rw [swapLockProc2_involutive P, swapStore2_involutive C] at h2
        exact h2
      exact (hmay Q D).mp (h (swapLockProc2 Q, swapStore2 D) hPQ')

/-- Swapping locks `0 <-> 1` preserves `CorrectTranslation` on `k = 2`. -/
theorem correctTranslation_swapLocks2 {IS : Store 2} {tau : LockTranslation 2}
    (hcorr : CorrectTranslation 2 IS tau) :
    CorrectTranslation 2 (swapStore2 IS) tau.swapLocks2 := by
  intro P
  have htr : tau.swapLocks2.transProc P = swapLockProc2 (tau.transProc P) := by
    have hsub : forall u, tau.swapLocks2.transSub u = swapLockSub2 (tau.transSub u) := by
      intro u
      induction u with
      | zero => rfl
      | succ => rfl
      | send u ih =>
        simp only [LockTranslation.transSub, LockTranslation.swapLocks2, swapLockSub2,
          List.map_append] at ih |-
        rw [ih]
      | recv u ih =>
        simp only [LockTranslation.transSub, LockTranslation.swapLocks2, swapLockSub2,
          List.map_append] at ih |-
        rw [ih]
    induction P with
    | nil => rfl
    | cons u P ih =>
      simp only [LockTranslation.transProc, swapLockProc2, List.map_cons] at ih |-
      rw [hsub u, ih]
  rw [htr]
  have hsw := lockConv_swap2_iff (tau.transProc P) IS
  have hcf := hcorr P
  exact And.intro (hcf.1.trans hsw.1.symm) (hcf.2.trans hsw.2.symm)

end PNP.SchmidtSabel21
